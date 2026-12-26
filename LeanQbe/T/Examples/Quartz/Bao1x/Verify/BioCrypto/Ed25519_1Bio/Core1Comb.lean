/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1CombA

/-!
# Full `ed25519_1core.bin` Main Program Proof (`Ed25519_1Bio.Core1Comb`)

Verifies the complete instruction-by-instruction execution of `ed25519_1core.bin` (`0x000..0x708`):
1. Tail instruction certificates (`_start`, SafeGCD setup `0x614..0x658`, epilogue `0x6cc..0x708`).
2. Scalar preparation (`0x4ee..0x554`): odd-adjust `r ↦ edOddAdjust r`, 1-bit shift to `edCombKey
r`,
   and interleaved push `[k7, k5, k3, k1, k6, k4, k2, k0]` into FIFO0.
3. Direct `j = 31` comb initialization (`0x554..0x590`) and 32-round `2×4` comb loop
(`0x592..0x5f6`)
   computing a valid extended point equivalent to `edScalarmultBase (limbs32Val r)`.
4. Post-comb drain/freeze/stash (`0x5f6..0x614`), SafeGCD setup (`0x614..0x658`), 20-round SafeGCD
   (`core1_safegcd_spec`), affine point encoding `x_sign || y`, FIFO2/FIFO3 output, and final
   `core1_full_exec_spec` from `0x000` to `0x708` (`c.unimp`) with closed secret-independent PC
   trace.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
  (edZMul edZMul_valid extPointEquiv_trans extPointEquiv_refl extPointEquiv_symm
   edPointAdd_congr edPointAdd_valid edPointDouble_valid
   edScalarmult_valid edPointEncode_congr
   extPointEquiv_iff_aff aff_edPointDouble)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val words32ToBytes SafeGcd590Assumptions inv2_590)

@[expose] public section

theorem bv32_sp984_32 : BitVec.ofNat 32 (4 * 984) + 0x20#32 = BitVec.ofNat 32 (4 * 992) := by decide
theorem bv32_sp984_64 : BitVec.ofNat 32 (4 * 984) + 0x40#32 = BitVec.ofNat 32 (4 * 1000) := by
    decide
theorem bv32_sp984_96 : BitVec.ofNat 32 (4 * 984) + 0x60#32 = BitVec.ofNat 32 (4 * 1008) := by
    decide
theorem bv32_sp984_128 : BitVec.ofNat 32 (4 * 984) + 0x80#32 = BitVec.ofNat 32 (4 * 1016) := by
    decide

private def combW (k j t : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (k / 2 ^ (32 * j)) <<< t

private theorem combW_shl1 (k j t : Nat) : combW k j t <<< 1 = combW k j (t + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [combW, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_succ]

private theorem combW_top_bit (k j t : Nat) (ht : t < 32) :
    (combW k j t).toNat / 2 ^ 31 = (k / 2 ^ (32 * j + (31 - t))) % 2 := by
  simp only [combW, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1 : (k / 2 ^ (32 * j)) % 2 ^ 32 * 2 ^ t % 2 ^ 32 / 2 ^ 31 =
      (k / 2 ^ (32 * j)) / 2 ^ (31 - t) % 2 := by
    have hpow : 2 ^ 32 = 2 ^ (32 - t) * 2 ^ t := by
      rw [← Nat.pow_add, show 32 - t + t = 32 by omega]
    have hpow2 : 2 ^ 31 = 2 ^ (31 - t) * 2 ^ t := by
      rw [← Nat.pow_add, show 31 - t + t = 31 by omega]
    have hdiv2 : ∀ a b : Nat, 0 < b → a % (2 * b) / b = a / b % 2 := by
      intro a b hb
      have h1 := Nat.div_add_mod a (2 * b)
      have h2 := Nat.div_add_mod (a % (2 * b)) b
      have hlt1 := Nat.mod_lt a (by omega : 0 < 2 * b)
      have hlt2 := Nat.mod_lt (a % (2 * b)) hb
      have hq : a / b = 2 * (a / (2 * b)) + a % (2 * b) / b := by
        have ha : a = b * (2 * (a / (2 * b)) + a % (2 * b) / b) + a % (2 * b) % b := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.add_assoc, h2, h1]
        conv => lhs; rw [ha]
        rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hlt2, Nat.add_zero]
      rw [hq, Nat.mul_add_mod]
      exact (Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega : a % (2 * b) < b * 2))).symm
    have hmulMod : ∀ x : Nat, (x * 2 ^ t) % 2 ^ 32 = (x % 2 ^ (32 - t)) * 2 ^ t := fun x => by
      rw [hpow, Nat.mul_mod_mul_right]
    rw [hmulMod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
      hpow2, Nat.mul_div_mul_right _ _ (Nat.pow_pos (by omega)),
      show 2 ^ (32 - t) = 2 * 2 ^ (31 - t) by rw [show 32 - t = 1 + (31 - t) by omega, Nat.pow_add,
        Nat.pow_one],
      hdiv2 _ _ (Nat.pow_pos (by omega))]
  rw [h1, Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem combDigit_of_combW (k t : Nat) (c : Fin 2) (ht : t < 32) :
    ((combW k (6 + c.val) t).toNat / 2 ^ 31) * 8 +
    ((combW k (4 + c.val) t).toNat / 2 ^ 31) * 4 +
    ((combW k (2 + c.val) t).toNat / 2 ^ 31) * 2 +
    ((combW k c.val t).toNat / 2 ^ 31) = combDigit k c (31 - t) := by
  rw [combW_top_bit k (6 + c.val) t ht, combW_top_bit k (4 + c.val) t ht,
    combW_top_bit k (2 + c.val) t ht, combW_top_bit k c.val t ht]
  dsimp only [combDigit]
  rw [show 32 * (6 + c.val) + (31 - t) = 192 + (32 * c.val + (31 - t)) by omega,
    show 32 * (4 + c.val) + (31 - t) = 128 + (32 * c.val + (31 - t)) by omega,
    show 32 * (2 + c.val) + (31 - t) = 64 + (32 * c.val + (31 - t)) by omega]

private noncomputable def core1J31InitP1Pcs : List (BitVec 32) :=
  [0x00000554#32] ++ popCombBitsPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x556 7) ++ ([0x0000056c#32] ++ feSubPcs) ++
  [0x0000056e#32] ++ ([0x00000570#32] ++ feAddPcs)

private theorem core1_j31_init_part1 (cid : CoreId) (fs : FastState) (k : Nat)
    (hkHi : 2 ^ 255 ≤ k) (hkLt : k < 2 ^ 256)
    (him : Core1ImemOk fs)
    (hpc : fs.pc = 0x00000554#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hf0 : fs.f0.entries = [combW k 7 0, combW k 5 0, combW k 3 0, combW k 1 0,
      combW k 6 0, combW k 4 0, combW k 2 0, combW k 0 0])
    (_hf1 : fs.f1.entries = []) (hf2 : fs.f2.entries = []) :
    let d := combDigit k ⟨1, by decide⟩ 31
    ∃ (idx : Fin 8) (s4 : FastState),
      combStepScalar ⟨1, by decide⟩ d = edCombCoeffInt ⟨1, by decide⟩ idx ∧
      Core1Pure cid core1J31InitP1Pcs fs s4 ∧
      s4.pc = 0x00000572#32 ∧ s4.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      memVal8 s4 1008 % p25519 = feSub (combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx)
        (combRodataFe ⟨1, by decide⟩ ⟨0, by decide⟩ idx) ∧
      memVal8 s4 1016 % p25519 = feAdd (combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx)
        (combRodataFe ⟨1, by decide⟩ ⟨0, by decide⟩ idx) ∧
      Core1ImemOk s4 ∧
      s4.f0.entries = [combW k 6 0, combW k 4 0, combW k 2 0, combW k 0 0,
        combW k 7 1, combW k 5 1, combW k 3 1, combW k 1 1] ∧
      s4.f1 = fs.f1 ∧ s4.f2.entries = [] ∧ s4.f3 = fs.f3 := by
  let d := combDigit k ⟨1, by decide⟩ 31
  have hdTop : (k / 2 ^ 255) % 2 = 1 := by
    have : k / 2 ^ 255 = 1 := by omega
    rw [this]
  have hdGe8 : 8 ≤ d ∧ d < 16 := by
    dsimp only [d, combDigit]
    rw [show 192 + (32 * 1 + 31) = 255 by decide, hdTop]
    omega
  let idx : Fin 8 := ⟨d - 8, by omega⟩
  have hStepSc : combStepScalar ⟨1, by decide⟩ d = edCombCoeffInt ⟨1, by decide⟩ idx := by
    dsimp only [combStepScalar]
    simp only [show ¬ (d < 8) by omega, ↓reduceIte, idx, Nat.mod_eq_of_lt (by omega : d - 8 < 8)]
  -- 1. `0x554`: `jal pop_comb_bits`
  have hJ0 :=
    core1_single_op_step cid 51 (by decide) 0x554 (.jal .x1 0xfffffec0#32) 2 fs rfl hpc rfl trivial
  obtain ⟨s0, hs0⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0xfffffec0#32) 2 fs := ⟨_, rfl⟩
  replace hJ0 := hs0 ▸ hJ0
  have ⟨s1, hPcb, h1pc, h1x13, h1f0, h1sp, _, _, _, _, _, _, h1f1, h1f2, h1f3, h1m⟩ :=
    core1_pop_comb_bits_spec cid s0 (combW k 7 0) (combW k 5 0) (combW k 3 0) (combW k 1 0)
      [combW k 6 0, combW k 4 0, combW k 2 0, combW k 0 0] 0x00000556#32
      (by rw [hs0]; dsimp only [execFastOp]; rw [hpc]; decide)
      (by rw [hs0]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
        hpc]; decide)
      (by decide)
      (by rw [hs0]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hf0])
      (by simp only [List.length_cons, List.length_nil]; decide)
  have h1d : s1.getR .x13 = BitVec.ofNat 32 d := by
    rw [h1x13]
    have hcb := combDigit_of_combW k 0 ⟨1, by decide⟩ (by decide)
    simpa only [Nat.sub_zero] using congrArg (BitVec.ofNat 32) hcb
  have h1sp' : s1.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [h1sp, hs0]
    dsimp only [execFastOp]
    rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hsp]
  have h1m' : s1.mem = fs.mem := by
    rw [h1m, hs0]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have h1f0' : s1.f0.entries = [combW k 6 0, combW k 4 0, combW k 2 0, combW k 0 0,
      combW k 7 1, combW k 5 1, combW k 3 1, combW k 1 1] := by
    rw [h1f0, combW_shl1, combW_shl1, combW_shl1, combW_shl1]; rfl
  have h1f1' : s1.f1 = fs.f1 := by rw [h1f1, hs0]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR]
  have h1f2' : s1.f2.entries = [] := by
    rw [h1f2, hs0]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hf2]
  have h1f3' : s1.f3 = fs.f3 := by rw [h1f3, hs0]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR]
  -- 2. Block 27 (`0x556..0x56c`): table pointers + `fe_sub` (`x2` -> 1008) + `fe_add` (`y2` ->
  -- 1016)
  have hC27 := cert_ed_blk 27 (by decide) _ _ _ _ rfl
  have hB27 := Core1Pure.of_straight cid _ 0x556 0x56c _ s1 hC27.1 hC27.2.1 hC27.2.2 h1pc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨s2a, hs2a⟩ : ∃ x, x = execOpsPure [.andi .x13 .x13 7#32, .slli .x13 .x13 5,
      .lui .x14 1#32, .addi .x14 .x14 0xfffffc18#32, .add .x12 .x14 .x13,
      .addi .x11 .x12 0x100#32, .addi .x10 .x2 0x60#32] s1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ x, x = { s2a with pc := 0x0000056c#32 } := ⟨_, rfl⟩
  replace hB27 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x556 7)) s1 s2 := by
    rw [hs2, hs2a]; exact hB27
  let wYmx : Nat := 774 + idx.val * 8
  let wYpx : Nat := wYmx + 64
  have hOps27 : ([.andi .x13 .x13 7#32, .slli .x13 .x13 5, .lui .x14 1#32,
      .addi .x14 .x14 0xfffffc18#32, .add .x12 .x14 .x13, .addi .x11 .x12 0x100#32,
      .addi .x10 .x2 0x60#32] : List FastOp) =
      [.andi .x13 .x13 7#32, .slli .x13 .x13 5, .lui .x14 1#32, .addi .x14 .x14 0xfffffc18#32] ++
      [.add .x12 .x14 .x13, .addi .x11 .x12 0x100#32, .addi .x10 .x2 0x60#32] := rfl
  obtain ⟨p2, hp2⟩ : ∃ x, x = execOpsPure [.andi .x13 .x13 7#32, .slli .x13 .x13 5,
      .lui .x14 1#32, .addi .x14 .x14 0xfffffc18#32] s1 := ⟨_, rfl⟩
  have hs2split : s2a = execOpsPure [.add .x12 .x14 .x13, .addi .x11 .x12 0x100#32,
      .addi .x10 .x2 0x60#32] p2 := by rw [hs2a, hOps27, execOpsPure_append, ← hp2]
  have hand7 : (BitVec.ofNat 32 d &&& 7#32) <<< 5 = BitVec.ofNat 32 (4 * (idx.val * 8)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h7 : d % 2 ^ 32 &&& 7 = d - 8 := by
      have : d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
      rcases this with hd | hd | hd | hd | hd | hd | hd | hd <;> rw [hd] <;> decide
    rw [h7]; dsimp only [idx]; omega
  have hp2' : p2 = (((s1.setR .x13 (BitVec.ofNat 32 d &&& 7#32)).setR .x13
      (BitVec.ofNat 32 (4 *
        (idx.val * 8)))).setR .x14 (1#32 <<< 12)).setR .x14 (BitVec.ofNat 32 (4 * 774)) := by
    rw [hp2]; dsimp only [execOpsPure, execOpPure]
    rw [h1d, getR_setR_same _ _ _ (by decide), hand7, getR_setR_same _ _ _ (by decide),
      show (1#32 <<< 12) + 0xfffffc18#32 = BitVec.ofNat 32 (4 * 774) by decide]
  have hs2a' : s2a = ((p2.setR .x12 (BitVec.ofNat 32 (4 * wYmx))).setR .x11
      (BitVec.ofNat 32 (4 * wYpx))).setR .x10 (BitVec.ofNat 32 (4 * 1008)) := by
    rw [hs2split]; dsimp only [execOpsPure, execOpPure]
    have hp2x14 : p2.getR .x14 = BitVec.ofNat 32 (4 * 774) := by
      rw [hp2', getR_setR_same _ _ _ (by decide)]
    have hp2x13 : p2.getR .x13 = BitVec.ofNat 32 (4 * (idx.val * 8)) := by
      rw [hp2', getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_same _ _ _ (by decide)]
    have hp2x2 : p2.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
      rw [hp2', getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), h1sp']
    have hw1 : BitVec.ofNat 32 (4 * 774) + BitVec.ofNat 32 (4 * (idx.val * 8)) =
      BitVec.ofNat 32 (4 * wYmx) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, wYmx]; omega
    have hw2 : BitVec.ofNat 32 (4 * wYmx) + 0x100#32 = BitVec.ofNat 32 (4 * wYpx) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, wYpx, wYmx]
      have := idx.isLt
      omega
    rw [hp2x14, hp2x13, hw1, getR_setR_same _ _ _ (by decide), hw2,
      getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), hp2x2, bv32_sp984_96]
  have hs2m : s2.mem = fs.mem := by
    rw [hs2, mem_with_pc, hs2a', mem_setR, mem_setR, mem_setR, hp2', mem_setR, mem_setR, mem_setR,
      mem_setR, h1m']
  have hs2f : s2.f0 = s1.f0 ∧ s2.f1 = fs.f1 ∧ s2.f2.entries = [] ∧ s2.f3 = fs.f3 := by
    rw [hs2, f0_with_pc, f1_with_pc, f2_with_pc, f3_with_pc, hs2a']
    exact ⟨by rw [f0_setR, f0_setR, f0_setR, hp2', f0_setR, f0_setR, f0_setR, f0_setR],
      by rw [f1_setR, f1_setR, f1_setR, hp2', f1_setR, f1_setR, f1_setR, f1_setR, h1f1'],
      by rw [f2_setR, f2_setR, f2_setR, hp2', f2_setR, f2_setR, f2_setR, f2_setR, h1f2'],
      by rw [f3_setR, f3_setR, f3_setR, hp2', f3_setR, f3_setR, f3_setR, f3_setR, h1f3']⟩
  have hs2R : s2.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ s2.getR .x10 = BitVec.ofNat 32 (4 * 1008) ∧
      s2.getR .x11 = BitVec.ofNat 32 (4 * wYpx) ∧ s2.getR .x12 = BitVec.ofNat 32 (4 * wYmx) := by
    simp only [hs2, getR_with_pc, hs2a']
    exact ⟨by rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
               getR_setR_ne _ _ _ _ (by decide), hp2', getR_setR_ne _ _ _ _ (by decide),
               getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
               getR_setR_ne _ _ _ _ (by decide), h1sp'],
      by rw [getR_setR_same _ _ _ (by decide)],
      by rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide)],
      by rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_same _ _ _ (by decide)]⟩
  have hYmxVal : memVal8 s2 wYmx = combRodataFe ⟨1, by decide⟩ ⟨0, by decide⟩ idx := by
    have h := core1Imem_combFe (fs := s2) (fun w hw => by
      rw [hs2m]; exact him w hw) ⟨1, by decide⟩ ⟨0, by decide⟩ idx
    rwa [show 582 + (1 * 24 + 0 * 8 + idx.val) * 8 = wYmx by dsimp only [wYmx]; omega] at h
  have hYpxVal : memVal8 s2 wYpx = combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx := by
    have h := core1Imem_combFe (fs := s2) (fun w hw => by
      rw [hs2m]; exact him w hw) ⟨1, by decide⟩ ⟨1, by decide⟩ idx
    rwa [show 582 + (1 * 24 + 1 * 8 + idx.val) * 8 = wYpx by dsimp only [wYpx, wYmx]; omega] at h
  have hIdxLt := idx.isLt
  have ⟨s3, hSub, h3pc, h3v, h3fm, h3sp, _, h3a1, h3a2, h3f0, h3f1, h3f2, h3f3⟩ :=
    ed_call_fe_sub cid 52 (by decide) 0x56c 0xfffffb08#32 0x56e#32 s2 1008 wYpx wYmx
      rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by dsimp only [wYpx, wYmx]; omega) (by dsimp only [wYpx, wYmx]; omega)
      (by dsimp only [wYmx]; omega) (by dsimp only [wYmx]; omega)
      (Or.inr (Or.inr (by dsimp only [wYpx, wYmx]; omega)))
      (Or.inr (Or.inr (by dsimp only [wYmx]; omega)))
      (by rw [hs2]) hs2R.2.1 hs2R.2.2.1 hs2R.2.2.2
  rw [hYpxVal, hYmxVal] at h3v
  -- 3. `0x56e`: `addi a0, sp, 128` + `0x570`: `jal fe_add` (`y2` -> 1016)
  have hA3 :=
    core1_single_op_step cid 53 (by decide) 0x56e (.addi .x10 .x2 0x80#32) 2 s3 rfl h3pc rfl trivial
  obtain ⟨s3a, hs3a⟩ : ∃ x, x = execFastOp cid {} (.addi .x10 .x2 0x80#32) 2 s3 := ⟨_, rfl⟩
  replace hA3 := hs3a ▸ hA3
  have h3sp' : s3.getR .x2 = BitVec.ofNat 32 (4 * 984) := h3sp.trans hs2R.1
  have ⟨s4, hAdd, h4pc, h4v, h4fm, h4sp, _, _, _, h4f0, h4f1, h4f2, h4f3⟩ :=
    ed_call_fe_add cid 54 (by decide) 0x570 0xfffffa98#32 0x572#32 s3a 1016 wYpx wYmx
      rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by dsimp only [wYpx, wYmx]; omega) (by dsimp only [wYpx, wYmx]; omega)
      (by dsimp only [wYmx]; omega) (by dsimp only [wYmx]; omega)
      (Or.inr (Or.inr (by dsimp only [wYpx, wYmx]; omega)))
      (Or.inr (Or.inr (by dsimp only [wYmx]; omega)))
      (by rw [hs3a]; dsimp only [execFastOp]; rw [h3pc]; decide)
      (by rw [hs3a]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
        h3sp', bv32_sp984_128])
      (by rw [hs3a]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
        h3a1, hs2R.2.2.1])
      (by rw [hs3a]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
        h3a2, hs2R.2.2.2])
  have hs3am : s3a.mem = s3.mem := by rw [hs3a]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have h4y2 : memVal8 s4 1016 % p25519 =
      feAdd (combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx) (combRodataFe ⟨1, by decide⟩ ⟨0,
        by decide⟩ idx) := by
    rw [h4v, memVal8_eq_of_mem_eq hs3am, memVal8_eq_of_mem_eq hs3am,
      @memVal8_frame s3 s2 wYpx 1008 1016 (by dsimp only [wYpx, wYmx]; omega)
        (by dsimp only [wYpx, wYmx]; omega) h3fm,
      @memVal8_frame s3 s2 wYmx 1008 1016 (by dsimp only [wYmx]; omega)
        (by dsimp only [wYmx]; omega) h3fm,
      hYpxVal, hYmxVal]
  have h4sp' : s4.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [h4sp, hs3a]
    dsimp only [execFastOp]
    rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), h3sp']
  have h4x2 : memVal8 s4 1008 = memVal8 s3 1008 :=
    (@memVal8_frame s4 s3a 1008 1016 1024 (by decide)
      (by decide) h4fm).trans (memVal8_eq_of_mem_eq hs3am 1008)
  have h4im : Core1ImemOk s4 := by
    intro w hw
    have hwlt : (BitVec.ofNat 10 w).toNat = w := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 1024)]
    rw [h4fm _ (Or.inl (by omega)), hs3am, h3fm _ (Or.inl (by omega)), hs2m]
    exact him w hw
  have hPcs1 : ((((([0x00000554#32] ++ popCombBitsPcs) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x556 7)) ++ ([0x0000056c#32] ++ feSubPcs)) ++
      [0x0000056e#32]) ++ ([0x00000570#32] ++ feAddPcs)) = core1J31InitP1Pcs := rfl
  refine ⟨idx, s4, hStepSc, hPcs1 ▸ (((((hJ0.trans hPcb).trans hB27).trans hSub).trans
    hA3).trans hAdd), h4pc, h4sp', by rw [h4x2]; exact h3v, h4y2, h4im, ?_, ?_, ?_, ?_⟩
  · rw [h4f0, hs3a]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, h3f0, hs2f.1, h1f0']
  · rw [h4f1, hs3a]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, h3f1, hs2f.2.1]
  · rw [h4f2, hs3a]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, h3f2, hs2f.2.2.1]
  · rw [h4f3, hs3a]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, h3f3, hs2f.2.2.2]

private theorem core1_j31_init_spec (cid : CoreId) (fs : FastState) (k : Nat)
    (hkHi : 2 ^ 255 ≤ k) (hkLt : k < 2 ^ 256)
    (him : Core1ImemOk fs)
    (hpc : fs.pc = 0x00000554#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hf0 : fs.f0.entries = [combW k 7 0, combW k 5 0, combW k 3 0, combW k 1 0,
      combW k 6 0, combW k 4 0, combW k 2 0, combW k 0 0])
    (hf1 : fs.f1.entries = []) (hf2 : fs.f2.entries = []) :
    ∃ fs', Core1Pure cid core1J31InitPcs fs fs' ∧
      fs'.pc = 0x000005e8#32 ∧ fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      (ExtPoint.mk (memVal8 fs' 984 % p25519) (memVal8 fs' 992 % p25519)
        (memVal8 fs' 1000 % p25519) (memVal8 fs' 1008 % p25519)).Valid ∧
      (ExtPoint.mk (memVal8 fs' 984 % p25519) (memVal8 fs' 992 % p25519)
        (memVal8 fs' 1000 % p25519) (memVal8 fs' 1008 % p25519)).Equiv
        (edZMul (combStepScalar ⟨1, by decide⟩ (combDigit k ⟨1, by decide⟩ 31)) edPointBase) ∧
      Core1ImemOk fs' ∧
      fs'.f0.entries = [combW k 6 0, combW k 4 0, combW k 2 0, combW k 0 0,
        combW k 7 1, combW k 5 1, combW k 3 1, combW k 1 1] ∧
      fs'.f1.entries = [0xffffffe0#32] ∧ fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  let d := combDigit k ⟨1, by decide⟩ 31
  have ⟨idx, s4, hStepSc, hP1, h4pc, h4sp', h3v, h4y2, h4im, h4f0e, h4f1', h4f2e, h4f3'⟩ :=
    core1_j31_init_part1 cid fs k hkHi hkLt him hpc hsp hf0 hf1 hf2
  -- 4. `0x572..0x576` + `fe_dbl` (`X` -> 984), `0x578..0x57c` + `fe_dbl` (`Y` -> 992)
  have hC28 := cert_ed_blk 28 (by decide) _ _ _ _ rfl
  have hB28 :=
    Core1Pure.of_straight cid _ 0x572 0x576 _ s4 hC28.1 hC28.2.1 hC28.2.2 h4pc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨s4a, hs4a⟩ : ∃ x, x = execOpsPure [.add .x10 .x0 .x2, .addi .x11 .x2 0x60#32] s4 :=
    ⟨_, rfl⟩
  obtain ⟨s4b, hs4b⟩ : ∃ x, x = { s4a with pc := 0x00000576#32 } := ⟨_, rfl⟩
  replace hB28 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x572 2)) s4 s4b := by
    rw [hs4b, hs4a]; exact hB28
  have ⟨s5, hDblX, h5pc, h5v, h5fm, h5sp, _, _, h5f0, h5f1, h5f2, h5f3⟩ :=
    ed_call_fe_dbl cid 55 (by decide) 0x576 0xfffffa90#32 0x578#32 s4b 984 1008
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inr (Or.inl (by decide))) (by rw [hs4b])
      (by rw [hs4b, getR_with_pc, hs4a]; dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide), core1_getR_x0,
            BitVec.zero_add, h4sp'])
      (by rw [hs4b, getR_with_pc, hs4a]; dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), h4sp',
            bv32_sp984_96])
  have h4bm : s4b.mem = s4.mem := by
    rw [hs4b, mem_with_pc, hs4a]; dsimp only [execOpsPure, execOpPure]; rw [mem_setR, mem_setR]
  have h5sp' : s5.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [h5sp, hs4b, getR_with_pc, hs4a]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), h4sp']
  have hC29 := cert_ed_blk 29 (by decide) _ _ _ _ rfl
  have hB29 :=
    Core1Pure.of_straight cid _ 0x578 0x57c _ s5 hC29.1 hC29.2.1 hC29.2.2 h5pc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨s5a, hs5a⟩ : ∃ x, x = execOpsPure [.addi .x10 .x2 0x20#32, .addi .x11 .x2 0x80#32] s5 :=
    ⟨_, rfl⟩
  obtain ⟨s5b, hs5b⟩ : ∃ x, x = { s5a with pc := 0x0000057c#32 } := ⟨_, rfl⟩
  replace hB29 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x578 2)) s5 s5b := by
    rw [hs5b, hs5a]; exact hB29
  have ⟨s6, hDblY, h6pc, h6v, h6fm, h6sp, _, _, h6f0, h6f1, h6f2, h6f3⟩ :=
    ed_call_fe_dbl cid 56 (by decide) 0x57c 0xfffffa8a#32 0x57e#32 s5b 992 1016
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inr (Or.inl (by decide))) (by rw [hs5b])
      (by rw [hs5b, getR_with_pc, hs5a]; dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide), h5sp',
            bv32_sp984_32])
      (by rw [hs5b, getR_with_pc, hs5a]; dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), h5sp',
            bv32_sp984_128])
  have h5bm : s5b.mem = s5.mem := by
    rw [hs5b, mem_with_pc, hs5a]; dsimp only [execOpsPure, execOpPure]; rw [mem_setR, mem_setR]
  have h6sp' : s6.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [h6sp, hs5b, getR_with_pc, hs5a]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), h5sp']
  -- 5. `0x57e..0x580` `zero_w8(Z)` + `0x582..0x58a` (`Z=4`, `T` args) + `fe_mul_ip` (`T=x2*y2`) +
  -- `cnt=-32` + `j 0x5e8`
  have hA6 :=
    core1_single_op_step cid 57 (by decide) 0x57e (.addi .x10 .x2 0x40#32) 2 s6 rfl h6pc rfl trivial
  obtain ⟨s6a, hs6a⟩ : ∃ x, x = execFastOp cid {} (.addi .x10 .x2 0x40#32) 2 s6 := ⟨_, rfl⟩
  replace hA6 := hs6a ▸ hA6
  have hJ6 := core1_single_op_step cid 58 (by decide) 0x580 (.jal .x1 0xfffffeac#32) 2 s6a rfl
    (by rw [hs6a]; dsimp only [execFastOp]; rw [h6pc]; decide) rfl trivial
  obtain ⟨s6b, hs6b⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0xfffffeac#32) 2 s6a := ⟨_, rfl⟩
  replace hJ6 := hs6b ▸ hJ6
  have ⟨s7, hZ8, h7pc, h7z, h7fm, h7sp, _, _, _, _, _, h7f0, h7f1, h7f2, h7f3⟩ :=
    core1_zero_w8_spec cid s6b 1000 0x00000582#32 (by decide) (by decide)
      (by rw [hs6b]; dsimp only [execFastOp]; rw [hs6a]; dsimp only [execFastOp]; rw [h6pc]; decide)
      (by rw [hs6b]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
        hs6a]
          dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_same _ _ _ (by decide), h6sp', bv32_sp984_64])
      (by rw [hs6b]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
        hs6a]
          dsimp only [execFastOp]; rw [h6pc]; decide) (by decide)
  have h6bm : s6b.mem = s6.mem := by
    rw [hs6b]
    dsimp only [execFastOp]
    rw [mem_with_pc, mem_setR, hs6a]
    dsimp only [execFastOp]
    rw [mem_with_pc, mem_setR]
  have h7sp' : s7.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [h7sp, hs6b]
    dsimp only [execFastOp]
    rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs6a]
    dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), h6sp']
  have hC30 := cert_ed_blk 30 (by decide) _ _ _ _ rfl
  have hsw64 : ed25519_1core.imageBytes ≤ (s7.getR .x2 + 0x40#32).toNat ∧
      (s7.getR .x2 + 0x40#32).toNat < 0x1000 ∧ (s7.getR .x2 + 0x40#32).extractLsb' 0 2 = 0#2 := by
    rw [h7sp']; exact bv32_sw_ready 984 64 (by rw [core1_imageBytes_eq]; decide) (by decide) rfl
  have hB30 := Core1Pure.of_straight cid _ 0x582 0x58a _ s7 hC30.1 hC30.2.1 hC30.2.2 h7pc
    (by simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte]
        exact ⟨trivial, hsw64, trivial, trivial, trivial⟩)
  obtain ⟨s7a, hs7a⟩ : ∃ x, x = execOpsPure [.addi .x13 .x0 4#32, .sw .x13 .x2 0x40#32,
      .addi .x10 .x2 0x60#32, .addi .x12 .x2 0x80#32] s7 := ⟨_, rfl⟩
  obtain ⟨s7b, hs7b⟩ : ∃ x, x = { s7a with pc := 0x0000058a#32 } := ⟨_, rfl⟩
  replace hB30 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x582 4)) s7 s7b := by
    rw [hs7b, hs7a]; exact hB30
  have hIdx64 : (s7.getR .x2 + 0x40#32).extractLsb' 2 10 = BitVec.ofNat 10 1000 := by
    rw [h7sp']; exact extractWordIdx_add 984 16 (by decide)
  have hs7a' : s7a = (((s7.setR .x13 4#32).writeMem (BitVec.ofNat 10 1000) 4#32).setR
      .x10 (BitVec.ofNat 32 (4 * 1008))).setR .x12 (BitVec.ofNat 32 (4 * 1016)) := by
    rw [hs7a]; dsimp only [execOpsPure, execOpPure]
    rw [core1_getR_x0, BitVec.zero_add, getR_setR_ne _ _ _ _ (by decide), hIdx64,
      getR_setR_same _ _ _ (by decide), getR_writeMem, getR_setR_ne _ _ _ _ (by decide), h7sp',
      bv32_sp984_96, getR_setR_ne _ _ _ _ (by decide), getR_writeMem,
      getR_setR_ne _ _ _ _ (by decide), h7sp', bv32_sp984_128]
  have h7bf2 : s7b.f2.entries = [] := by
    rw [hs7b, f2_with_pc, hs7a', f2_setR, f2_setR, f2_writeMem, f2_setR, h7f2, hs6b]
    dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hs6a]; dsimp only [execFastOp]
    rw [f2_with_pc, f2_setR, h6f2, hs5b, f2_with_pc, hs5a]; dsimp only [execOpsPure, execOpPure]
    rw [f2_setR, f2_setR, h5f2, hs4b, f2_with_pc, hs4a]; dsimp only [execOpsPure, execOpPure]
    rw [f2_setR, f2_setR, h4f2e]
  have ⟨s8, hMulT, h8pc, h8v, h8fm, h8sp, _, h8f0, h8f1, h8f2, h8f3⟩ :=
    ed_call_fe_mul_ip cid 59 (by decide) 0x58a 0xfffffb60#32 0x58c#32 s7b 1008 1016
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hs7b])
      (by rw [hs7b, getR_with_pc, hs7a', getR_setR_ne _ _ _ _ (by decide),
        getR_setR_ne _ _ _ _ (by decide),
            getR_writeMem, getR_setR_ne _ _ _ _ (by decide), h7sp'])
      (by rw [hs7b, getR_with_pc, hs7a', getR_setR_ne _ _ _ _ (by decide),
        getR_setR_same _ _ _ (by decide)])
      (by rw [hs7b, getR_with_pc, hs7a', getR_setR_same _ _ _ (by decide)]) h7bf2
  -- Block 31 (`0x58c..0x590`) + `j 0x5e8` (ctrl 60)
  have hC31 := cert_ed_blk 31 (by decide) _ _ _ _ rfl
  have h8f1' : s8.f1 = fs.f1 := by
    rw [h8f1, hs7b, f1_with_pc, hs7a', f1_setR, f1_setR, f1_writeMem, f1_setR, h7f1, hs6b]
    dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hs6a]; dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, h6f1, hs5b, f1_with_pc, hs5a]; dsimp only [execOpsPure, execOpPure]
    rw [f1_setR, f1_setR, h5f1, hs4b, f1_with_pc, hs4a]; dsimp only [execOpsPure, execOpPure]
    rw [f1_setR, f1_setR, h4f1']
  have hB31 := Core1Pure.of_straight cid _ 0x58c 0x590 _ s8 hC31.1 hC31.2.1 hC31.2.2 h8pc
    (by simp only [opsReady, execOpPure, fastOpReady, f1_setR, getFifo_1, h8f1']
        exact ⟨trivial, bioFifo_writable_of_lt (by rw [hf1]; decide), trivial⟩)
  obtain ⟨s9a, hs9a⟩ : ∃ x, x = execOpsPure [.addi .x13 .x0 0xffffffe0#32, .fifoPush 1 .x13] s8 :=
    ⟨_, rfl⟩
  obtain ⟨s9, hs9⟩ : ∃ x, x = { s9a with pc := 0x00000590#32 } := ⟨_, rfl⟩
  replace hB31 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x58c 2)) s8 s9 := by
    rw [hs9, hs9a]; exact hB31
  have hJEnd :=
    core1_single_op_step cid 60 (by decide) 0x590 (.jal .x0 0x58#32) 2 s9 rfl
    (by rw [hs9]) rfl trivial
  obtain ⟨fs', hfs'⟩ : ∃ x, x = execFastOp cid {} (.jal .x0 0x58#32) 2 s9 := ⟨_, rfl⟩
  replace hJEnd := hfs' ▸ hJEnd
  have hs9a' : s9a = (s8.setR .x13 0xffffffe0#32).setFifo 1 (fs.f1.push 0xffffffe0#32) := by
    rw [hs9a]; dsimp only [execOpsPure, execOpPure]
    rw [core1_getR_x0, BitVec.zero_add, getR_setR_same _ _ _ (by decide), getFifo_1, f1_setR, h8f1']
  have h'm : fs'.mem = s8.mem := by
    rw [hfs']
    dsimp only [execFastOp]
    rw [mem_with_pc, mem_setR, hs9, mem_with_pc, hs9a', mem_setFifo, mem_setR]
  have h7bm : ∀ a : BitVec 10, a ≠ BitVec.ofNat 10 1000 → s7b.mem a = s7.mem a := fun a ha => by
    rw [hs7b, mem_with_pc, hs7a', mem_setR, mem_setR, core1_mem_writeMem_ite]
    simp only [ha, ↓reduceIte, mem_setR]
  have h7bm_slot : ∀ baseW, (baseW + 8 ≤ 1000 ∨ 1001 ≤ baseW) → baseW + 8 ≤ 1024 →
      memVal8 s7b baseW = memVal8 s7 baseW := by
    intro baseW hd hb
    unfold memVal8
    apply congrArg limbs32Val
    have hEq : ∀ j < 8,
      s7b.mem (BitVec.ofNat 10 (baseW + j)) = s7.mem (BitVec.ofNat 10 (baseW + j)) := by
      intro j hj; apply h7bm
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : baseW + j < 1024)] at this; omega
    have h0 := hEq 0 (by decide)
    rw [Nat.add_zero] at h0
    simp only [memSlice8, h0, hEq 1 (by decide), hEq 2 (by decide), hEq 3 (by decide),
      hEq 4 (by decide), hEq 5 (by decide), hEq 6 (by decide), hEq 7 (by decide)]
  have h7Z4 : memVal8 s7b 1000 = 4 := by
    have h0 : s7b.mem (BitVec.ofNat 10 1000) = 4#32 := by
      rw [hs7b, mem_with_pc, hs7a', mem_setR, mem_setR, core1_mem_writeMem_ite]
      simp only [↓reduceIte]
    have hnz : ∀ j, 1 ≤ j → j < 8 → s7b.mem (BitVec.ofNat 10 (1000 + j)) = 0#32 := by
      intro j hj1 hj2
      have hne : BitVec.ofNat 10 (1000 + j) ≠ BitVec.ofNat 10 1000 := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1000 + j < 1024)] at this; omega
      rw [h7bm _ hne]; exact h7z j hj2
    simp only [memVal8, memSlice8, limbs32Val, h0, hnz 1 (by decide) (by decide),
      hnz 2 (by decide) (by decide), hnz 3 (by decide) (by decide), hnz 4 (by decide) (by decide),
      hnz 5 (by decide) (by decide), hnz 6 (by decide) (by decide), hnz 7 (by decide) (by decide)]
    decide
  have h4x2 : memVal8 s4 1008 = memVal8 s4 1008 := rfl
  have hfeAddMod : ∀ a b : Nat, feAdd a b = feAdd (a % p25519) (b % p25519) := fun a b => by
    simp only [feAdd, Nat.add_mod, Nat.mod_mod]
  have hfeMulMod : ∀ a b : Nat, feMul a b = feMul (a % p25519) (b % p25519) := fun a b => by
    simp only [feMul, Nat.mul_mod, Nat.mod_mod]
  have hXeq : memVal8 fs' 984 % p25519 =
      feAdd (feSub (combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx) (combRodataFe ⟨1, by decide⟩ ⟨0,
        by decide⟩ idx))
            (feSub (combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx) (combRodataFe ⟨1, by decide⟩ ⟨0,
              by decide⟩ idx)) := by
    rw [memVal8_eq_of_mem_eq h'm,
      @memVal8_keep_mul s8 s7b 984 1008 (by decide) (by decide) (by decide) h8fm,
      h7bm_slot 984 (Or.inl (by decide)) (by decide),
      @memVal8_frame s7 s6b 984 1000 1008 (by decide) (by decide) h7fm, memVal8_eq_of_mem_eq h6bm,
      @memVal8_frame s6 s5b 984 992 1000 (by decide) (by decide) h6fm, memVal8_eq_of_mem_eq h5bm,
      h5v, memVal8_eq_of_mem_eq h4bm, h4x2, hfeAddMod (memVal8 s4 1008), h3v]
  have hYeq : memVal8 fs' 992 % p25519 =
      feAdd (feAdd (combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx) (combRodataFe ⟨1, by decide⟩ ⟨0,
        by decide⟩ idx))
            (feAdd (combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx) (combRodataFe ⟨1, by decide⟩ ⟨0,
              by decide⟩ idx)) := by
    rw [memVal8_eq_of_mem_eq h'm,
      @memVal8_keep_mul s8 s7b 992 1008 (by decide) (by decide) (by decide) h8fm,
      h7bm_slot 992 (Or.inl (by decide)) (by decide),
      @memVal8_frame s7 s6b 992 1000 1008 (by decide) (by decide) h7fm, memVal8_eq_of_mem_eq h6bm,
      h6v, memVal8_eq_of_mem_eq h5bm,
      @memVal8_frame s5 s4b 1016 984 992 (by decide) (by decide) h5fm, memVal8_eq_of_mem_eq h4bm,
      hfeAddMod (memVal8 s4 1016), h4y2]
  have hZeq : memVal8 fs' 1000 % p25519 = 4 := by
    rw [memVal8_eq_of_mem_eq h'm,
      @memVal8_keep_mul s8 s7b 1000 1008 (by decide) (by decide) (by decide) h8fm, h7Z4]; decide
  have hTeq : memVal8 fs' 1008 % p25519 =
      feMul (feSub (combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx) (combRodataFe ⟨1, by decide⟩ ⟨0,
        by decide⟩ idx))
            (feAdd (combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx) (combRodataFe ⟨1, by decide⟩ ⟨0,
              by decide⟩ idx)) := by
    rw [memVal8_eq_of_mem_eq h'm, h8v,
      h7bm_slot 1008 (Or.inr (by decide)) (by decide),
      h7bm_slot 1016 (Or.inr (by decide)) (by decide),
      @memVal8_frame s7 s6b 1008 1000 1008 (by decide) (by decide) h7fm,
      @memVal8_frame s7 s6b 1016 1000 1008 (by decide) (by decide) h7fm,
      memVal8_eq_of_mem_eq h6bm, memVal8_eq_of_mem_eq h6bm,
      @memVal8_frame s6 s5b 1008 992 1000 (by decide) (by decide) h6fm,
      @memVal8_frame s6 s5b 1016 992 1000 (by decide) (by decide) h6fm,
      memVal8_eq_of_mem_eq h5bm, memVal8_eq_of_mem_eq h5bm,
      @memVal8_frame s5 s4b 1008 984 992 (by decide) (by decide) h5fm,
      @memVal8_frame s5 s4b 1016 984 992 (by decide) (by decide) h5fm,
      memVal8_eq_of_mem_eq h4bm, memVal8_eq_of_mem_eq h4bm, h4x2,
      hfeMulMod (memVal8 s4 1008) (memVal8 s4 1016), h3v, h4y2]
  have hCert := ed25519_1core_comb_rodata_cert ⟨1, by decide⟩ idx
  have ⟨hQV, hQEq⟩ := edCombPoint_valid_equiv ⟨1, by decide⟩ idx
  have ⟨hPV, hPEqQ⟩ :=
    edCombInit_valid_equiv hQV hCert.2.2.2.2.1 hCert.2.2.2.2.2.1 hXeq hYeq hZeq hTeq
  have hPEq : (ExtPoint.mk (memVal8 fs' 984 % p25519) (memVal8 fs' 992 % p25519)
      (memVal8 fs' 1000 % p25519) (memVal8 fs' 1008 % p25519)).Equiv
      (edZMul (combStepScalar ⟨1, by decide⟩ d) edPointBase) := by
    rw [hStepSc]; exact extPointEquiv_trans hQV hPEqQ hQEq
  have hIm' : Core1ImemOk fs' := by
    intro w hw
    have hwlt : (BitVec.ofNat 10 w).toNat = w := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 1024)]
    have hne1000 : BitVec.ofNat 10 w ≠ BitVec.ofNat 10 1000 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [hwlt] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [h'm, h8fm _ (Or.inl (by omega)) (Or.inl (by omega)), h7bm _ hne1000,
      h7fm _ (Or.inl (by omega)), h6bm, h6fm _ (Or.inl (by omega)),
      h5bm, h5fm _ (Or.inl (by omega)), h4bm]
    exact h4im w hw
  have hPcs : core1J31InitP1Pcs ++
      fastBlockPcs (decodeRangeTree core1Tree 0x572 2) ++ ([0x00000576#32] ++ feDblPcs) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x578 2) ++ ([0x0000057c#32] ++ feDblPcs) ++
      [0x0000057e#32] ++ [0x00000580#32] ++ zeroW8Pcs ++
      fastBlockPcs (decodeRangeTree core1Tree 0x582 4) ++ ([0x0000058a#32] ++ feMulIpPcs) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x58c 2) ++ [0x00000590#32] = core1J31InitPcs := by
    dsimp only [core1J31InitPcs, core1J31InitP1Pcs]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hChain := ((((((((((hP1.trans hB28).trans hDblX).trans hB29).trans hDblY).trans
    hA6).trans hJ6).trans hZ8).trans hB30).trans hMulT).trans hB31).trans hJEnd
  refine ⟨fs', hPcs ▸ hChain,
    by rw [hfs']; dsimp only [execFastOp]; rw [hs9]; dsimp only; decide,
    by rw [hfs']; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs9,
         getR_with_pc, hs9a', getR_setFifo, getR_setR_ne _ _ _ _ (by decide), h8sp],
    hPV, hPEq, hIm', ?_, ?_, ?_, ?_⟩
  · rw [hfs']
    dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, hs9, f0_with_pc, hs9a', f0_setFifo_1,
      f0_setR, h8f0, hs7b, f0_with_pc, hs7a', f0_setR, f0_setR, f0_writeMem, f0_setR, h7f0, hs6b]
    dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hs6a]; dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, h6f0, hs5b, f0_with_pc, hs5a]; dsimp only [execOpsPure, execOpPure]
    rw [f0_setR, f0_setR, h5f0, hs4b, f0_with_pc, hs4a]; dsimp only [execOpsPure, execOpPure]
    rw [f0_setR, f0_setR, h4f0e]
  · rw [hfs']
    dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, hs9, f1_with_pc, hs9a', f1_setFifo_1]
    rw [bioFifo_push_entries_ed (bioFifo_writable_of_lt (by rw [hf1]; decide)), hf1]; rfl
  · rw [hfs']
    dsimp only [execFastOp]
    rw [f2_with_pc, f2_setR, hs9, f2_with_pc, hs9a', f2_setFifo_1,
      f2_setR, h8f2]
  · rw [hfs']
    dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, hs9, f3_with_pc, hs9a', f3_setFifo_1,
      f3_setR, h8f3, hs7b, f3_with_pc, hs7a', f3_setR, f3_setR, f3_writeMem, f3_setR, h7f3, hs6b]
    dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hs6a]; dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, h6f3, hs5b, f3_with_pc, hs5a]; dsimp only [execOpsPure, execOpPure]
    rw [f3_setR, f3_setR, h5f3, hs4b, f3_with_pc, hs4a]; dsimp only [execOpsPure, execOpPure]
    rw [f3_setR, f3_setR, h4f3']
private theorem edPointDouble_congr_pub {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid)
    (h : P.Equiv Q) :
    (edPointDouble P).Equiv (edPointDouble Q) := by
  rw [extPointEquiv_iff_aff (edPointDouble_valid hP) (edPointDouble_valid hQ),
    aff_edPointDouble hP, aff_edPointDouble hQ, (extPointEquiv_iff_aff hP hQ).mp h]

private theorem core1_comb_tail_spec (cid : CoreId) (fs : FastState) (k t : Nat) (acc : Int)
    (ht : t < 32)
    (him : Core1ImemOk fs)
    (hpc : fs.pc = 0x000005e8#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hf0 : fs.f0.entries = [combW k 6 t, combW k 4 t, combW k 2 t, combW k 0 t,
      combW k 7 (t + 1), combW k 5 (t + 1), combW k 3 (t + 1), combW k 1 (t + 1)])
    (hf1 : fs.f1.entries = [BitVec.ofInt 32 (-(32 - t : Int))])
    (hf2 : fs.f2.entries = [])
    (hPV : (ExtPoint.mk (memVal8 fs 984 % p25519) (memVal8 fs 992 % p25519)
      (memVal8 fs 1000 % p25519) (memVal8 fs 1008 % p25519)).Valid)
    (hPEq : (ExtPoint.mk (memVal8 fs 984 % p25519) (memVal8 fs 992 % p25519)
      (memVal8 fs 1000 % p25519) (memVal8 fs 1008 % p25519)).Equiv (edZMul acc edPointBase)) :
    let d0 := combDigit k ⟨0, by decide⟩ (31 - t)
    ∃ fs' : FastState, ∃ T' : Nat, Core1Pure cid (core1CombTailPcs (decide (t = 31))) fs fs' ∧
      fs'.pc = (if t = 31 then 0x000005f6#32 else 0x00000592#32) ∧
      fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      (ExtPoint.mk (memVal8 fs' 984 % p25519) (memVal8 fs' 992 % p25519)
        (memVal8 fs' 1000 % p25519) T').Valid ∧
      (ExtPoint.mk (memVal8 fs' 984 % p25519) (memVal8 fs' 992 % p25519)
        (memVal8 fs' 1000 % p25519) T').Equiv
        (edZMul (acc + combStepScalar ⟨0, by decide⟩ d0) edPointBase) ∧
      Core1ImemOk fs' ∧
      fs'.f0.entries = [combW k 7 (t + 1), combW k 5 (t + 1), combW k 3 (t + 1), combW k 1 (t + 1),
        combW k 6 (t + 1), combW k 4 (t + 1), combW k 2 (t + 1), combW k 0 (t + 1)] ∧
      fs'.f1.entries = (if t = 31 then [] else [BitVec.ofInt 32 (-(32 - (t + 1) : Int))]) ∧
      fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  -- 1. `0x5e8`: `li a0, 0` + `0x5ea`: `jal ext_madd`
  have h1 :=
    core1_single_op_step cid 63 (by decide) 0x5e8 (.addi .x10 .x0 0#32) 2 fs rfl hpc rfl trivial
  obtain ⟨s1, hs1⟩ : ∃ x, x = execFastOp cid {} (.addi .x10 .x0 0#32) 2 fs := ⟨_, rfl⟩
  replace h1 := hs1 ▸ h1
  have h2 := core1_single_op_step cid 64 (by decide) 0x5ea (.jal .x1 0xfffffe50#32) 2 s1 rfl
    (by rw [hs1]; dsimp only [execFastOp]; rw [hpc]; decide) rfl trivial
  obtain ⟨s2, hs2⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0xfffffe50#32) 2 s1 := ⟨_, rfl⟩
  replace h2 := hs2 ▸ h2
  have hs2m : s2.mem = fs.mem := by
    rw [hs2]
    dsimp only [execFastOp]
    rw [mem_with_pc, mem_setR, hs1]
    dsimp only [execFastOp]
    rw [mem_with_pc, mem_setR]
  have hs2f0 : s2.f0 = fs.f0 := by
    rw [hs2]
    dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, hs1]
    dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR]
  have hs2f1 : s2.f1 = fs.f1 := by
    rw [hs2]
    dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, hs1]
    dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR]
  have hs2f2 : s2.f2 = fs.f2 := by
    rw [hs2]
    dsimp only [execFastOp]
    rw [f2_with_pc, f2_setR, hs1]
    dsimp only [execFastOp]
    rw [f2_with_pc, f2_setR]
  have hs2f3 : s2.f3 = fs.f3 := by
    rw [hs2]
    dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, hs1]
    dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR]
  have ⟨s3, T', hMadd, h3pc, h3sp, _, h3V, h3Eq, h3im, h3f0, h3f1, h3f2, h3f3⟩ :=
    core1_ext_madd_spec cid s2 ⟨0,
      by decide⟩ (combW k 6 t) (combW k 4 t) (combW k 2 t) (combW k 0 t)
      [combW k 7 (t + 1), combW k 5 (t + 1), combW k 3 (t + 1), combW k 1 (t + 1)]
      (BitVec.ofInt 32 (-(32 - t : Int))) 0x000005ec#32
      (by simp only [List.length_cons, List.length_nil]; decide) (by decide)
      (fun w hw => by rw [hs2m]; exact him w hw)
      (by rw [hs2]; dsimp only [execFastOp]; rw [hs1]; dsimp only [execFastOp]; rw [hpc]; decide)
      (by rw [hs2]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
        hs1]
          dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hsp])
      (by rw [hs2]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
        hs1]
          dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_same _ _ _ (by decide), core1_getR_x0]
          decide)
      (by rw [hs2]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
        hs1]
          dsimp only [execFastOp]; rw [hpc]; decide)
      (by rw [hs2f0, hf0]) (by rw [hs2f1, hf1]) (by rw [hs2f2, hf2])
      (by simp only [memVal8_eq_of_mem_eq hs2m]; exact hPV)
  have h3d0 : ((combW k 6 t).toNat / 2 ^ 31) * 8 + ((combW k 4 t).toNat / 2 ^ 31) * 4 +
      ((combW k 2 t).toNat / 2 ^ 31) * 2 + ((combW k 0 t).toNat / 2 ^ 31) = combDigit k ⟨0,
        by decide⟩ (31 - t) := by
    exact combDigit_of_combW k t ⟨0, by decide⟩ ht
  rw [h3d0] at h3Eq
  simp only [memVal8_eq_of_mem_eq hs2m] at h3Eq
  have h3EqZ : (ExtPoint.mk (memVal8 s3 984 % p25519) (memVal8 s3 992 % p25519)
      (memVal8 s3 1000 % p25519) T').Equiv
      (edZMul (acc + combStepScalar ⟨0,
        by decide⟩ (combDigit k ⟨0, by decide⟩ (31 - t))) edPointBase) := by
    have hZ1 := edZMul_valid edPointBase_valid acc
    have hZ2 :=
      edZMul_valid edPointBase_valid (combStepScalar ⟨0,
      by decide⟩ (combDigit k ⟨0, by decide⟩ (31 - t)))
    have hAddC := edPointAdd_congr hPV hZ1 hZ2 hZ2 hPEq (extPointEquiv_refl _)
    have hStep1 := extPointEquiv_trans (edPointAdd_valid hPV hZ2) h3Eq hAddC
    exact extPointEquiv_trans (edPointAdd_valid hZ1 hZ2) hStep1
      (extPointEquiv_symm (edZMul_add_pub edPointBase_valid acc _))
  have h3f0' : s3.f0.entries = [combW k 7 (t + 1), combW k 5 (t + 1), combW k 3 (t + 1),
    combW k 1 (t + 1),
      combW k 6 (t + 1), combW k 4 (t + 1), combW k 2 (t + 1), combW k 0 (t + 1)] := by
    rw [h3f0, combW_shl1, combW_shl1, combW_shl1, combW_shl1]; rfl
  -- 2. Block 32 (`0x5ec..0x5f0`): `fifoPop x13 1; addi x13, x13, 1` + `0x5f0`: `beqz x13, 0x5f6`
  have hC32 := cert_ed_blk 32 (by decide) _ _ _ _ rfl
  have hB32 := Core1Pure.of_straight cid _ 0x5ec 0x5f0 _ s3 hC32.1 hC32.2.1 hC32.2.2 h3pc
    (by simp only [opsReady, fastOpReady, getFifo_1, BioFifo.readable, h3f1]; exact ⟨rfl, trivial,
      trivial⟩)
  obtain ⟨s4a, hs4a⟩ : ∃ x, x = execOpsPure [.fifoPop .x13 1, .addi .x13 .x13 1#32] s3 := ⟨_, rfl⟩
  obtain ⟨s4, hs4⟩ : ∃ x, x = { s4a with pc := 0x000005f0#32 } := ⟨_, rfl⟩
  replace hB32 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x5ec 2)) s3 s4 := by
    rw [hs4, hs4a]; exact hB32
  have hCntNext : BitVec.ofInt 32 (-(32 - t : Int)) + 1#32 =
    BitVec.ofInt 32 (-(32 - (t + 1) : Int)) := by
    rw [show (1#32 : BitVec 32) = BitVec.ofInt 32 1 from rfl, ← BitVec.ofInt_add]
    congr 1; omega
  have hs4a' : s4a =
      ((s3.setFifo 1 { entries := [], lastRead := BitVec.ofInt 32 (-(32 - t : Int)) }).setR
      .x13 (BitVec.ofInt 32 (-(32 - t : Int)))).setR .x13 (BitVec.ofInt 32 (-(32 - (t +
        1) : Int))) := by
    rw [hs4a]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_same _ _ _ (by decide), getFifo_1]
    simp only [BioFifo.pop, h3f1, hCntNext]
  have hs4x13 : s4.getR .x13 = BitVec.ofInt 32 (-(32 - (t + 1) : Int)) := by
    rw [hs4, getR_with_pc, hs4a', getR_setR_same _ _ _ (by decide)]
  have hs4x2 : s4.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [hs4, getR_with_pc, hs4a', getR_setR_ne _ _ _ _ (by decide),
      getR_setR_ne _ _ _ _ (by decide),
      getR_setFifo, h3sp]
  have hs4m : s4.mem = s3.mem := by rw [hs4, mem_with_pc, hs4a', mem_setR, mem_setR, mem_setFifo]
  have hs4f : s4.f0 = s3.f0 ∧ s4.f1.entries = [] ∧ s4.f2 = s3.f2 ∧ s4.f3 = fs.f3 := by
    rw [hs4, f0_with_pc, f1_with_pc, f2_with_pc, f3_with_pc, hs4a']
    exact ⟨by rw [f0_setR, f0_setR, f0_setFifo_1], by rw [f1_setR, f1_setR, f1_setFifo_1],
      by rw [f2_setR, f2_setR, f2_setFifo_1], by rw [f3_setR, f3_setR, f3_setFifo_1, h3f3, hs2f3]⟩
  have hBr :=
    core1_single_op_step cid 65 (by decide) 0x5f0 (.beq .x13 .x0 6#32) 2 s4 rfl
    (by rw [hs4]) rfl trivial
  obtain ⟨s5, hs5⟩ : ∃ x, x = execFastOp cid {} (.beq .x13 .x0 6#32) 2 s4 := ⟨_, rfl⟩
  replace hBr := hs5 ▸ hBr
  by_cases h31 : t = 31
  · have hEq0 : (s4.getR .x13 == 0#32) = true := by rw [hs4x13, h31]; rfl
    have hPcs : (((([0x000005e8#32] ++ [0x000005ea#32]) ++ extMaddPcs false) ++
        fastBlockPcs (decodeRangeTree core1Tree 0x5ec 2)) ++ [0x000005f0#32]) =
        core1CombTailPcs (decide (t = 31)) := by
      simp only [core1CombTailPcs, h31, decide_true, ↓reduceIte, List.append_nil,
        List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨s5, T', hPcs ▸ ((((h1.trans h2).trans hMadd).trans hB32).trans hBr),
      by rw [hs5]; dsimp only [execFastOp]; rw [core1_getR_x0, hEq0, hs4]; dsimp only
         simp only [h31, ↓reduceIte]; decide,
      by rw [hs5]; exact hs4x2,
      by rw [hs5]; simp only [execFastOp, memVal8_with_pc, memVal8_eq_of_mem_eq hs4m]; exact h3V,
      by rw [hs5]; simp only [execFastOp, memVal8_with_pc, memVal8_eq_of_mem_eq hs4m]; exact h3EqZ,
      fun w hw => by rw [hs5]; dsimp only [execFastOp]; rw [hs4m]; exact h3im w hw,
      by rw [hs5]; dsimp only [execFastOp]; rw [hs4f.1, h3f0'],
      by rw [hs5]; dsimp only [execFastOp]; simp only [h31, ↓reduceIte, hs4f.2.1],
      by rw [hs5]; dsimp only [execFastOp]; rw [hs4f.2.2.1, h3f2],
      by rw [hs5]; dsimp only [execFastOp]; exact hs4f.2.2.2⟩
  · have hNe0 : (s4.getR .x13 == 0#32) = false := by
      rw [hs4x13, beq_eq_false_iff_ne]
      intro heq; have h1 := congrArg BitVec.toInt heq
      rw [bv32_ofInt_toInt_exact (by omega) (by omega), BitVec.toInt_zero] at h1; omega
    have hs5pc : s5.pc = 0x000005f2#32 := by
      rw [hs5]; dsimp only [execFastOp]; rw [core1_getR_x0, hNe0, hs4]; dsimp only; decide
    have hPush :=
      core1_single_op_step cid 66 (by decide) 0x5f2 (.fifoPush 1 .x13) 2 s5 rfl hs5pc rfl
      (by simp only [fastOpReady, hs5, execFastOp, getFifo_1, BioFifo.writable, bioFifoDepth,
        hs4f.2.1]; decide)
    obtain ⟨s6, hs6⟩ : ∃ x, x = execFastOp cid {} (.fifoPush 1 .x13) 2 s5 := ⟨_, rfl⟩
    replace hPush := hs6 ▸ hPush
    have hs6pc : s6.pc = 0x000005f4#32 := by rw [hs6]; dsimp only [execFastOp]; rw [hs5pc]; decide
    have hJmp := core1_single_op_step cid 67 (by decide) 0x5f4 (.jal .x0 0xffffff9e#32) 2 s6 rfl
      hs6pc rfl trivial
    have hJmpEq : execFastOp cid {} (.jal .x0 0xffffff9e#32) 2 s6 =
        { s6 with pc := 0x00000592#32 } := by
      dsimp only [execFastOp, FastState.setR]; rw [hs6pc]; congr 1
    rw [hJmpEq] at hJmp
    have hPcs : (((((([0x000005e8#32] ++ [0x000005ea#32]) ++ extMaddPcs false) ++
        fastBlockPcs (decodeRangeTree core1Tree 0x5ec 2)) ++ [0x000005f0#32]) ++ [0x000005f2#32]) ++
        [0x000005f4#32]) = core1CombTailPcs (decide (t = 31)) := by
      simp only [core1CombTailPcs, h31, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.append_assoc, List.cons_append, List.nil_append]
    have hs6m : s6.mem = s3.mem := by
      rw [hs6]; dsimp only [execFastOp]
      rw [mem_with_pc, mem_setFifo, hs5]; dsimp only [execFastOp]; exact hs4m
    refine ⟨{ s6 with pc := 0x00000592#32 }, T',
      hPcs ▸ ((((((h1.trans h2).trans hMadd).trans hB32).trans hBr).trans hPush).trans hJmp),
      by simp only [h31, ↓reduceIte],
      by rw [getR_with_pc, hs6]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setFifo, hs5]
         exact hs4x2,
      by simp only [memVal8_with_pc, memVal8_eq_of_mem_eq hs6m]; exact h3V,
      by simp only [memVal8_with_pc, memVal8_eq_of_mem_eq hs6m]; exact h3EqZ,
      fun w hw => by rw [mem_with_pc, hs6m]; exact h3im w hw,
      by rw [f0_with_pc, hs6]; dsimp only [execFastOp]
         rw [f0_with_pc, f0_setFifo_1, hs5]; dsimp only [execFastOp]; rw [hs4f.1, h3f0'],
      by rw [f1_with_pc, hs6]; dsimp only [execFastOp]
         rw [f1_with_pc, f1_setFifo_1, getFifo_1, hs5]; dsimp only [execFastOp]
         rw [bioFifo_push_entries_ed (bioFifo_writable_of_lt (by rw [hs4f.2.1]; decide)), hs4f.2.1,
           getR_with_pc, hs4x13]; simp only [h31, ↓reduceIte, List.nil_append],
      by rw [f2_with_pc, hs6]; dsimp only [execFastOp]
         rw [f2_with_pc, f2_setFifo_1, hs5]; dsimp only [execFastOp]; rw [hs4f.2.2.1, h3f2],
      by rw [f3_with_pc, hs6]; dsimp only [execFastOp]
         rw [f3_with_pc, f3_setFifo_1, hs5]; dsimp only [execFastOp]; exact hs4f.2.2.2⟩

private theorem core1_comb_round_spec (cid : CoreId) (fs : FastState) (k t : Nat) (Tghost : Nat)
    (_htLo : 1 ≤ t) (ht : t < 32)
    (him : Core1ImemOk fs)
    (hpc : fs.pc = 0x00000592#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hf0 : fs.f0.entries = [combW k 7 t, combW k 5 t, combW k 3 t, combW k 1 t,
      combW k 6 t, combW k 4 t, combW k 2 t, combW k 0 t])
    (hf1 : fs.f1.entries = [BitVec.ofInt 32 (-(32 - t : Int))])
    (hf2 : fs.f2.entries = [])
    (hPV : (ExtPoint.mk (memVal8 fs 984 % p25519) (memVal8 fs 992 % p25519)
      (memVal8 fs 1000 % p25519) Tghost).Valid)
    (hPEq : (ExtPoint.mk (memVal8 fs 984 % p25519) (memVal8 fs 992 % p25519)
      (memVal8 fs 1000 % p25519) Tghost).Equiv (edZMul (combScalarAccum k t) edPointBase)) :
    ∃ fs' : FastState, ∃ T' : Nat, Core1Pure cid (core1CombRoundPcs (decide (t = 31))) fs fs' ∧
      fs'.pc = (if t = 31 then 0x000005f6#32 else 0x00000592#32) ∧
      fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      (ExtPoint.mk (memVal8 fs' 984 % p25519) (memVal8 fs' 992 % p25519)
        (memVal8 fs' 1000 % p25519) T').Valid ∧
      (ExtPoint.mk (memVal8 fs' 984 % p25519) (memVal8 fs' 992 % p25519)
        (memVal8 fs' 1000 % p25519) T').Equiv (edZMul (combScalarAccum k (t + 1)) edPointBase) ∧
      Core1ImemOk fs' ∧
      fs'.f0.entries = [combW k 7 (t + 1), combW k 5 (t + 1), combW k 3 (t + 1), combW k 1 (t + 1),
        combW k 6 (t + 1), combW k 4 (t + 1), combW k 2 (t + 1), combW k 0 (t + 1)] ∧
      fs'.f1.entries = (if t = 31 then [] else [BitVec.ofInt 32 (-(32 - (t + 1) : Int))]) ∧
      fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  have ⟨s1, hDbl, h1pc, h1sp, h1Pt, h1im, h1f0, h1f1, h1f2, h1f3⟩ :=
    core1_ed_dbl_spec cid fs Tghost him hpc hsp hf2
  have h1V : (ExtPoint.mk (memVal8 s1 984 % p25519) (memVal8 s1 992 % p25519)
      (memVal8 s1 1000 % p25519) (memVal8 s1 1008 % p25519)).Valid := by
    rw [h1Pt]; exact edPointDouble_valid hPV
  have h1Eq : (ExtPoint.mk (memVal8 s1 984 % p25519) (memVal8 s1 992 % p25519)
      (memVal8 s1 1000 % p25519) (memVal8 s1 1008 % p25519)).Equiv
      (edZMul (2 * combScalarAccum k t) edPointBase) := by
    rw [h1Pt]
    exact extPointEquiv_trans (edPointDouble_valid (edZMul_valid edPointBase_valid _))
      (edPointDouble_congr_pub hPV (edZMul_valid edPointBase_valid _) hPEq)
      (edZMul_double_pub edPointBase_valid _)
  -- `0x5e2`: `li a0, 768` + `0x5e6`: `jal ext_madd` (comb 1)
  have hLi :=
    core1_single_op_step cid 61 (by decide) 0x5e2
    (.addi .x10 .x0 0x300#32) 4 s1 rfl h1pc rfl trivial
  obtain ⟨s2, hs2⟩ : ∃ x, x = execFastOp cid {} (.addi .x10 .x0 0x300#32) 4 s1 := ⟨_, rfl⟩
  replace hLi := hs2 ▸ hLi
  have hJm := core1_single_op_step cid 62 (by decide) 0x5e6 (.jal .x1 0xfffffe54#32) 2 s2 rfl
    (by rw [hs2]; dsimp only [execFastOp]; rw [h1pc]; decide) rfl trivial
  obtain ⟨s3, hs3⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0xfffffe54#32) 2 s2 := ⟨_, rfl⟩
  replace hJm := hs3 ▸ hJm
  have hs3m : s3.mem = s1.mem := by
    rw [hs3]
    dsimp only [execFastOp]
    rw [mem_with_pc, mem_setR, hs2]
    dsimp only [execFastOp]
    rw [mem_with_pc, mem_setR]
  have hs3f0 : s3.f0 = fs.f0 := by
    rw [hs3]
    dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, hs2]
    dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, h1f0]
  have hs3f1 : s3.f1 = fs.f1 := by
    rw [hs3]
    dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, hs2]
    dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, h1f1]
  have hs3f2 : s3.f2.entries = [] := by
    rw [hs3]
    dsimp only [execFastOp]
    rw [f2_with_pc, f2_setR, hs2]
    dsimp only [execFastOp]
    rw [f2_with_pc, f2_setR, h1f2]
  have hs3f3 : s3.f3 = fs.f3 := by
    rw [hs3]
    dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, hs2]
    dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, h1f3]
  have ⟨s4, T4, hM1, h4pc, h4sp, h4T, h4V, h4Eq, h4im, h4f0, h4f1, h4f2, h4f3⟩ :=
    core1_ext_madd_spec cid s3 ⟨1,
      by decide⟩ (combW k 7 t) (combW k 5 t) (combW k 3 t) (combW k 1 t)
      [combW k 6 t, combW k 4 t, combW k 2 t, combW k 0 t]
      (BitVec.ofInt 32 (-(32 - t : Int))) 0x000005e8#32
      (by simp only [List.length_cons, List.length_nil]; decide) (by decide)
      (fun w hw => by rw [hs3m]; exact h1im w hw)
      (by rw [hs3]; dsimp only [execFastOp]; rw [hs2]; dsimp only [execFastOp]; rw [h1pc]; decide)
      (by rw [hs3]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
        hs2]
          dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), h1sp])
      (by rw [hs3]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
        hs2]
          dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_same _ _ _ (by decide), core1_getR_x0]
          decide)
      (by rw [hs3]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
        hs2]
          dsimp only [execFastOp]; rw [h1pc]; decide)
      (by rw [hs3f0, hf0]) (by rw [hs3f1, hf1]) hs3f2
      (by simp only [memVal8_eq_of_mem_eq hs3m]; exact h1V)
  have h4Teq : T4 = memVal8 s4 1008 % p25519 := h4T rfl
  rw [h4Teq] at h4V h4Eq
  have h4d1 : ((combW k 7 t).toNat / 2 ^ 31) * 8 + ((combW k 5 t).toNat / 2 ^ 31) * 4 +
      ((combW k 3 t).toNat / 2 ^ 31) * 2 + ((combW k 1 t).toNat / 2 ^ 31) = combDigit k ⟨1,
        by decide⟩ (31 - t) :=
    combDigit_of_combW k t ⟨1, by decide⟩ ht
  rw [h4d1] at h4Eq
  simp only [memVal8_eq_of_mem_eq hs3m] at h4Eq
  have h4EqZ : (ExtPoint.mk (memVal8 s4 984 % p25519) (memVal8 s4 992 % p25519)
      (memVal8 s4 1000 % p25519) (memVal8 s4 1008 % p25519)).Equiv
      (edZMul (2 * combScalarAccum k t + combStepScalar ⟨1,
        by decide⟩ (combDigit k ⟨1, by decide⟩ (31 - t))) edPointBase) := by
    have hZ1 := edZMul_valid edPointBase_valid (2 * combScalarAccum k t)
    have hZ2 :=
      edZMul_valid edPointBase_valid (combStepScalar ⟨1,
      by decide⟩ (combDigit k ⟨1, by decide⟩ (31 - t)))
    have hAddC := edPointAdd_congr h1V hZ1 hZ2 hZ2 h1Eq (extPointEquiv_refl _)
    exact extPointEquiv_trans (edPointAdd_valid hZ1 hZ2)
      (extPointEquiv_trans (edPointAdd_valid h1V hZ2) h4Eq hAddC)
      (extPointEquiv_symm (edZMul_add_pub edPointBase_valid _ _))
  have h4f0' : s4.f0.entries = [combW k 6 t, combW k 4 t, combW k 2 t, combW k 0 t,
      combW k 7 (t + 1), combW k 5 (t + 1), combW k 3 (t + 1), combW k 1 (t + 1)] := by
    rw [h4f0, combW_shl1, combW_shl1, combW_shl1, combW_shl1]; rfl
  have ⟨fs', T', hTail, h'pc, h'sp, h'V, h'Eq, h'im, h'f0, h'f1, h'f2, h'f3⟩ :=
    core1_comb_tail_spec cid s4 k t
      (2 * combScalarAccum k t + combStepScalar ⟨1,
        by decide⟩ (combDigit k ⟨1, by decide⟩ (31 - t)))
      ht h4im h4pc h4sp h4f0' h4f1 h4f2 h4V h4EqZ
  have hPcs : (((edDblPcs ++ [0x000005e2#32]) ++ [0x000005e6#32]) ++ extMaddPcs true) ++
      core1CombTailPcs (decide (t = 31)) = core1CombRoundPcs (decide (t = 31)) := by
    dsimp only [core1CombRoundPcs]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  exact ⟨fs', T', hPcs ▸ ((((hDbl.trans hLi).trans hJm).trans hM1).trans hTail),
    h'pc, h'sp, h'V, h'Eq, h'im, h'f0, h'f1, h'f2, h'f3.trans (h4f3.trans hs3f3)⟩

private theorem core1_post_comb_spec (cid : CoreId) (fs : FastState)
    (Xwords Ywords : List (BitVec 32))
    (him : Core1ImemOk fs)
    (hpc : fs.pc = 0x000005f6#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hf0Len : fs.f0.entries.length = 8)
    (hf1 : fs.f1.entries = []) (hf2 : fs.f2.entries = [])
    (hX : memSlice8 fs 984 = Xwords) (hY : memSlice8 fs 992 = Ywords) :
    ∃ fs', Core1Pure cid core1PostCombPcs fs fs' ∧
      fs'.pc = 0x00000614#32 ∧ fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      memVal8 fs' 1000 = memVal8 fs 1000 % p25519 ∧
      memVal8 fs' 1000 < p25519 ∧
      fs'.f0.entries = Xwords ∧ fs'.f1.entries = Ywords ∧
      fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 ∧ Core1ImemOk fs' := by
  -- 1. `drain_k` (`0x5f6..0x5fe`)
  have hLi8 :=
    core1_single_op_step cid 68 (by decide) 0x5f6 (.addi .x9 .x0 8#32) 2 fs rfl hpc rfl trivial
  obtain ⟨s0, hs0⟩ : ∃ x, x = execFastOp cid {} (.addi .x9 .x0 8#32) 2 fs := ⟨_, rfl⟩
  replace hLi8 := hs0 ▸ hLi8
  have hC33 := cert_ed_blk 33 (by decide) _ _ _ _ rfl
  let DInv (i : Nat) (s : FastState) : Prop :=
    s.pc = (if i < 8 then 0x000005f8#32 else 0x000005fe#32) ∧
    s.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ s.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
    s.f0.entries = fs.f0.entries.drop i ∧
    s.mem = fs.mem ∧ s.f1 = fs.f1 ∧ s.f2 = fs.f2 ∧ s.f3 = fs.f3
  have hDStep : ∀ i < 8, ∀ s, DInv i s → ∃ s',
    Core1Pure cid core1DrainStepPcs s s' ∧ DInv (i + 1) s' := by
    intro i hi s ⟨hpcI, hspI, hx9I, hf0I, hmI, hf1I, hf2I, hf3I⟩
    have hpc0 : s.pc = 0x000005f8#32 := by simpa [hi] using hpcI
    have hdrop : fs.f0.entries.drop i = fs.f0.entries.getD i 0#32 :: fs.f0.entries.drop (i + 1) :=
      by
      rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hB33 := Core1Pure.of_straight cid _ 0x5f8 0x5fc _ s hC33.1 hC33.2.1 hC33.2.2 hpc0
      (by simp only [opsReady, fastOpReady, getFifo_0, BioFifo.readable, hf0I, hdrop]; exact ⟨rfl,
        trivial, trivial⟩)
    obtain ⟨t1a, ht1a⟩ : ∃ x, x = execOpsPure [.fifoPop .x13 0, .addi .x9 .x9 0xffffffff#32] s :=
      ⟨_, rfl⟩
    obtain ⟨t1, ht1⟩ : ∃ x, x = { t1a with pc := 0x000005fc#32 } := ⟨_, rfl⟩
    replace hB33 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x5f8 2)) s t1 := by
      rw [ht1, ht1a]; exact hB33
    have hBr := core1_single_op_step cid 69 (by decide) 0x5fc (.bne .x9 .x0 0xfffffffc#32) 2 t1 rfl
      (by rw [ht1]) rfl trivial
    obtain ⟨s', hs'⟩ : ∃ x, x = execFastOp cid {} (.bne .x9 .x0 0xfffffffc#32) 2 t1 := ⟨_, rfl⟩
    replace hBr := hs' ▸ hBr
    have ht1a' : t1a =
        ((s.setFifo 0 (BioFifo.mk (fs.f0.entries.drop (i + 1)) (fs.f0.entries.getD i 0#32))).setR
        .x13 (fs.f0.entries.getD i 0#32)).setR .x9 (BitVec.ofNat 32 (8 - (i + 1))) := by
      rw [ht1a]; dsimp only [execOpsPure, execOpPure]
      rw [getFifo_0, getR_setR_ne _ _ _ _ (by decide), getR_setFifo, hx9I]
      simp only [BioFifo.pop, hf0I, hdrop]
      rw [show BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) by
        rw [show 8 - (i + 1) = 8 - i - 1 by omega]; exact bv32_dec_ofNat 8 i hi (by decide)]
    have ht1x9 : t1.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) := by
      rw [ht1, getR_with_pc, ht1a', getR_setR_same _ _ _ (by decide)]
    refine ⟨s', hB33.trans hBr, ?_,
      by rw [hs']; dsimp only [execFastOp]; rw [getR_with_pc, ht1, getR_with_pc, ht1a',
           getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), getR_setFifo, hspI],
      by rw [hs']; dsimp only [execFastOp]; rw [getR_with_pc, ht1x9],
      by rw [hs']; dsimp only [execFastOp]; rw [ht1, f0_with_pc, ht1a', f0_setR, f0_setR,
        f0_setFifo_0],
      by rw [hs']; dsimp only [execFastOp]; rw [ht1, mem_with_pc, ht1a', mem_setR, mem_setR,
        mem_setFifo, hmI],
      by rw [hs']; dsimp only [execFastOp]; rw [ht1, f1_with_pc, ht1a', f1_setR, f1_setR,
        f1_setFifo_0, hf1I],
      by rw [hs']; dsimp only [execFastOp]; rw [ht1, f2_with_pc, ht1a', f2_setR, f2_setR,
        f2_setFifo_0, hf2I],
      by rw [hs']; dsimp only [execFastOp]; rw [ht1, f3_with_pc, ht1a', f3_setR, f3_setR,
        f3_setFifo_0, hf3I]⟩
    rw [hs']; dsimp only [execFastOp]; rw [ht1x9, core1_getR_x0, ht1]; dsimp only
    by_cases hlt : i + 1 < 8
    · have hne : (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = true := by
        rw [bne_iff_ne]; exact bv32_ofNat_ne_zero (8 - (i + 1)) (by omega) (by omega)
      simp only [hlt, hne, ↓reduceIte]; decide
    · have heq : (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = false := by
        rw [show 8 - (i + 1) = 0 by omega]; rfl
      simp only [hlt, heq, ↓reduceIte]; decide
  have hDLoop : ∀ k ≤ 8, ∃ s',
    Core1Pure cid (List.replicate k core1DrainStepPcs).flatten s0 s' ∧ DInv k s' := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨s0, Core1Pure.refl cid s0, by rw [hs0]; dsimp only [execFastOp]; rw [hpc]; decide,
        by rw [hs0]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
          hsp],
        by rw [hs0]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
          core1_getR_x0]; decide,
        by rw [hs0]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR]; rfl,
        by rw [hs0]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR],
        by rw [hs0]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR],
        by rw [hs0]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR],
        by rw [hs0]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR]⟩
    | succ k ih =>
      intro hk
      have ⟨sA, hEA, hIA⟩ := ih (by omega)
      have ⟨sB, hEB, hIB⟩ := hDStep k (by omega) sA hIA
      refine ⟨sB, ?_, hIB⟩
      rw [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      exact hEA.trans hEB
  have ⟨s1, hDrain, h1pc, h1sp, _, h1f0, h1m, h1f1, h1f2, h1f3⟩ := hDLoop 8 (Nat.le_refl 8)
  have h1f0' : s1.f0.entries = [] := by rw [h1f0, List.drop_eq_nil_iff.mpr (by omega)]
  -- 2. `0x5fe..0x600`: `fe_freeze Z` (slot 1000)
  have hAz :=
    core1_single_op_step cid 70 (by decide) 0x5fe (.addi .x10 .x2 0x40#32) 2 s1 rfl
    (by simpa using h1pc) rfl trivial
  obtain ⟨s2a, hs2a⟩ : ∃ x, x = execFastOp cid {} (.addi .x10 .x2 0x40#32) 2 s1 := ⟨_, rfl⟩
  replace hAz := hs2a ▸ hAz
  have hJz := core1_single_op_step cid 71 (by decide) 0x600 (.jal .x1 0x10a#32) 2 s2a rfl
    (by rw [hs2a]; dsimp only [execFastOp]; rw [show s1.pc =
      0x5fe#32 by simpa using h1pc]; decide) rfl trivial
  obtain ⟨s2b, hs2b⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0x10a#32) 2 s2a := ⟨_, rfl⟩
  replace hJz := hs2b ▸ hJz
  have hs2bm : s2b.mem = fs.mem := by
    rw [hs2b]
    dsimp only [execFastOp]
    rw [mem_with_pc, mem_setR, hs2a]
    dsimp only [execFastOp]
    rw [mem_with_pc, mem_setR, h1m]
  have hs2bsp : s2b.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [hs2b]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs2a]
    dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), h1sp]
  have ⟨s3, hFrz, h3pc, h3val, h3lt, _, h3f2, h3fm, h3sp, _, _, h3f0, h3f1, h3f3⟩ :=
    core1_fe_freeze_spec cid s2b 1000 0x00000602#32 (by decide) (by decide)
      (by rw [hs2b]; dsimp only [execFastOp]; rw [hs2a]; dsimp only [execFastOp]
          rw [show s1.pc = 0x5fe#32 by simpa using h1pc]; decide)
      (by rw [hs2b]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
        hs2a]
          dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_same _ _ _ (by decide), h1sp, bv32_sp984_64])
      (by rw [hs2b]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR,
        hs2a]; dsimp only [execFastOp]
          rw [f2_with_pc, f2_setR, h1f2, hf2])
      (by rw [hs2b]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
        hs2a]
          dsimp only [execFastOp]
          rw [show s1.pc = 0x5fe#32 by simpa using h1pc]
          decide) (by decide)
  rw [memVal8_eq_of_mem_eq hs2bm] at h3val
  have h3sp' : s3.getR .x2 = BitVec.ofNat 32 (4 * 984) := h3sp.trans hs2bsp
  have h3f0' : s3.f0.entries = [] := by
    rw [h3f0, hs2b]
    dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, hs2a]
    dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, h1f0']
  have h3f1' : s3.f1.entries = [] := by
    rw [h3f1, hs2b]
    dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, hs2a]
    dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, h1f1, hf1]
  have h3f3' : s3.f3 = fs.f3 := by
    rw [h3f3, hs2b]
    dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, hs2a]
    dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, h1f3]
  -- 3. `stash_xy` (`0x602..0x614`)
  have hC34 := cert_ed_blk 34 (by decide) _ _ _ _ rfl
  have hC35 := cert_ed_blk 35 (by decide) _ _ _ _ rfl
  have hB34 :=
    Core1Pure.of_straight cid _ 0x602 0x606 _ s3 hC34.1 hC34.2.1 hC34.2.2 h3pc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨s4a, hs4a⟩ : ∃ x, x = execOpsPure [.add .x10 .x0 .x2, .addi .x9 .x0 8#32] s3 := ⟨_, rfl⟩
  obtain ⟨s4, hs4⟩ : ∃ x, x = { s4a with pc := 0x00000606#32 } := ⟨_, rfl⟩
  replace hB34 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x602 2)) s3 s4 := by
    rw [hs4, hs4a]; exact hB34
  let SInv (i : Nat) (s : FastState) : Prop :=
    s.pc = (if i < 8 then 0x00000606#32 else 0x00000614#32) ∧
    s.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
    s.getR .x10 = BitVec.ofNat 32 (4 * (984 + i)) ∧ s.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
    s.f0.entries = (List.range i).map (fun j => s3.mem (BitVec.ofNat 10 (984 + j))) ∧
    s.f1.entries = (List.range i).map (fun j => s3.mem (BitVec.ofNat 10 (992 + j))) ∧
    s.mem = s3.mem ∧ s.f2.entries = [] ∧ s.f3 = fs.f3
  have hSStep : ∀ i < 8, ∀ s, SInv i s → ∃ s',
    Core1Pure cid core1StashStepPcs s s' ∧ SInv (i + 1) s' := by
    intro i hi s ⟨hpcI, hspI, hx10I, hx9I, hf0I, hf1I, hmI, hf2I, hf3I⟩
    have hpc0 : s.pc = 0x00000606#32 := by simpa [hi] using hpcI
    have hlw0 : (s.getR .x10 + 0#32).toNat < 0x1000 ∧ (s.getR .x10 + 0#32).extractLsb' 0 2 = 0#2 :=
      by
      rw [hx10I]; exact bv32_lw_ready (984 + i) 0 (by omega) rfl
    have hlw32 : (s.getR .x10 + 0x20#32).toNat < 0x1000 ∧
      (s.getR .x10 + 0x20#32).extractLsb' 0 2 = 0#2 := by
      rw [hx10I]; exact bv32_lw_ready (984 + i) 32 (by omega) rfl
    have hI0 : (s.getR .x10 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (984 + i) := by
      rw [hx10I, extractWordIdx_add (984 + i) 0 (by omega), Nat.add_zero]
    have hI32 : (s.getR .x10 + 0x20#32).extractLsb' 2 10 = BitVec.ofNat 10 (992 + i) := by
      rw [hx10I, extractWordIdx_add (984 + i) 8 (by omega), show 984 + i + 8 = 992 + i by omega]
    have hf0W : s.f0.writable = true :=
      bioFifo_writable_of_lt (by rw [hf0I, List.length_map, List.length_range]; omega)
    have hf1W : s.f1.writable = true :=
      bioFifo_writable_of_lt (by rw [hf1I, List.length_map, List.length_range]; omega)
    have hOps35 : ([.lw .x13 .x10 0#32, .fifoPush 0 .x13, .lw .x14 .x10 0x20#32, .fifoPush 1 .x14,
        .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32] : List FastOp) =
        [.lw .x13 .x10 0#32, .fifoPush 0 .x13, .lw .x14 .x10 0x20#32] ++
        [.fifoPush 1 .x14, .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32] := rfl
    obtain ⟨q1, hq1⟩ : ∃ x,
      x = execOpsPure [.lw .x13 .x10 0#32, .fifoPush 0 .x13, .lw .x14 .x10 0x20#32] s := ⟨_, rfl⟩
    obtain ⟨q2, hq2⟩ : ∃ x,
      x = execOpsPure [.fifoPush 1 .x14, .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32] q1 :=
      ⟨_, rfl⟩
    have hq1' : q1 = ((s.setR .x13 (s3.mem (BitVec.ofNat 10 (984 + i)))).setFifo 0
        (s.f0.push (s3.mem (BitVec.ofNat 10 (984 + i))))).setR .x14 (s3.mem (BitVec.ofNat 10 (992 +
          i))) := by
      rw [hq1]; dsimp only [execOpsPure, execOpPure]
      rw [hI0, hmI, getR_setR_same _ _ _ (by decide), getFifo_0, f0_setR,
        getR_setFifo, getR_setR_ne _ _ _ _ (by decide), hI32, mem_setFifo, mem_setR, hmI]
    have hq2' : q2 = ((q1.setFifo 1 (s.f1.push (s3.mem (BitVec.ofNat 10 (992 + i))))).setR
        .x10 (BitVec.ofNat 32 (4 * (984 + (i + 1))))).setR .x9 (BitVec.ofNat 32 (8 - (i + 1))) := by
      rw [hq2]; dsimp only [execOpsPure, execOpPure]
      have hq1x14 : q1.getR .x14 = s3.mem (BitVec.ofNat 10 (992 + i)) := by
        rw [hq1', getR_setR_same _ _ _ (by decide)]
      have hq1f1 : q1.f1 = s.f1 := by rw [hq1', f1_setR, f1_setFifo_0, f1_setR]
      have hq1x10 : q1.getR .x10 = BitVec.ofNat 32 (4 * (984 + i)) := by
        rw [hq1', getR_setR_ne _ _ _ _ (by decide), getR_setFifo, getR_setR_ne _ _ _ _ (by decide),
          hx10I]
      have hq1x9 : q1.getR .x9 = BitVec.ofNat 32 (8 - i) := by
        rw [hq1', getR_setR_ne _ _ _ _ (by decide), getR_setFifo, getR_setR_ne _ _ _ _ (by decide),
          hx9I]
      rw [getFifo_1, hq1f1, hq1x14, getR_setFifo, hq1x10,
        show BitVec.ofNat 32 (4 * (984 + i)) + 4#32 = BitVec.ofNat 32 (4 * (984 + (i + 1))) by
          rw [show 984 + (i + 1) =
            (984 + i) + 1 by omega]; exact bv32_ptr_add (984 + i) 1 (by omega),
        getR_setR_ne _ _ _ _ (by decide), getR_setFifo, hq1x9,
        show BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) by
          rw [show 8 - (i + 1) = 8 - i - 1 by omega]; exact bv32_dec_ofNat 8 i hi (by decide)]
    have hReady35 : opsReady ed25519_1core.imageBytes
        [.lw .x13 .x10 0#32, .fifoPush 0 .x13, .lw .x14 .x10 0x20#32, .fifoPush 1 .x14,
         .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32] s := by
      rw [hOps35, opsReady_append, ← hq1]
      refine ⟨?_, ?_⟩
      · simp only [opsReady, execOpPure, fastOpReady, f0_setR, getFifo_0, getR_setFifo,
          core1_getR_setR_ite, reduceCtorEq, ↓reduceIte]
        exact ⟨hlw0, hf0W, hlw32, trivial⟩
      · simp only [opsReady, fastOpReady, getFifo_1, hq1', f1_setR, f1_setFifo_0]
        exact ⟨hf1W, trivial, trivial, trivial⟩
    have hB35 := Core1Pure.of_straight cid _ 0x606 0x612 _ s hC35.1 hC35.2.1 hC35.2.2 hpc0 hReady35
    obtain ⟨t1, ht1⟩ : ∃ x, x = { q2 with pc := 0x00000612#32 } := ⟨_, rfl⟩
    have ht1eq : execOpsPure [.lw .x13 .x10 0#32, .fifoPush 0 .x13, .lw .x14 .x10 0x20#32,
      .fifoPush 1 .x14,
        .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32] s = q2 := by
          rw [hOps35, execOpsPure_append, ← hq1, ← hq2]
    replace hB35 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x606 6)) s t1 := by
      rw [ht1, ← ht1eq]; exact hB35
    have hBr :=
      core1_single_op_step cid 72 (by decide) 0x612 (.bne .x9 .x0 0xfffffff4#32) 2 t1 rfl
      (by rw [ht1]) rfl trivial
    obtain ⟨s', hs'⟩ : ∃ x, x = execFastOp cid {} (.bne .x9 .x0 0xfffffff4#32) 2 t1 := ⟨_, rfl⟩
    replace hBr := hs' ▸ hBr
    have ht1x9 : t1.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) := by
      rw [ht1, getR_with_pc, hq2', getR_setR_same _ _ _ (by decide)]
    refine ⟨s', hB35.trans hBr, ?_,
      by rw [hs']; dsimp only [execFastOp]; rw [getR_with_pc, ht1, getR_with_pc, hq2',
           getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), getR_setFifo, hq1',
           getR_setR_ne _ _ _ _ (by decide), getR_setFifo, getR_setR_ne _ _ _ _ (by decide), hspI],
      by rw [hs']; dsimp only [execFastOp]; rw [getR_with_pc, ht1, getR_with_pc, hq2',
           getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide)],
      by rw [hs']; dsimp only [execFastOp]; rw [getR_with_pc, ht1x9],
      by rw [hs']; dsimp only [execFastOp]; rw [ht1, f0_with_pc, hq2', f0_setR, f0_setR,
        f0_setFifo_1, hq1',
           f0_setR, f0_setFifo_0, bioFifo_push_entries_ed hf0W, hf0I, List.range_succ,
             List.map_append,
           List.map_cons, List.map_nil],
      by rw [hs']; dsimp only [execFastOp]; rw [ht1, f1_with_pc, hq2', f1_setR, f1_setR,
        f1_setFifo_1,
           bioFifo_push_entries_ed hf1W, hf1I, List.range_succ, List.map_append, List.map_cons,
             List.map_nil],
      by rw [hs']; dsimp only [execFastOp]; rw [ht1, mem_with_pc, hq2', mem_setR, mem_setR,
        mem_setFifo, hq1',
           mem_setR, mem_setFifo, mem_setR, hmI],
      by rw [hs']; dsimp only [execFastOp]; rw [ht1, f2_with_pc, hq2', f2_setR, f2_setR,
        f2_setFifo_1, hq1',
           f2_setR, f2_setFifo_0, f2_setR, hf2I],
      by rw [hs']; dsimp only [execFastOp]; rw [ht1, f3_with_pc, hq2', f3_setR, f3_setR,
        f3_setFifo_1, hq1',
           f3_setR, f3_setFifo_0, f3_setR, hf3I]⟩
    rw [hs']; dsimp only [execFastOp]; rw [ht1x9, core1_getR_x0, ht1]; dsimp only
    by_cases hlt : i + 1 < 8
    · have hne : (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = true := by
        rw [bne_iff_ne]; exact bv32_ofNat_ne_zero (8 - (i + 1)) (by omega) (by omega)
      simp only [hlt, hne, ↓reduceIte]; decide
    · have heq : (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = false := by
        rw [show 8 - (i + 1) = 0 by omega]; rfl
      simp only [hlt, heq, ↓reduceIte]; decide
  have hSLoop : ∀ k ≤ 8, ∃ s',
    Core1Pure cid (List.replicate k core1StashStepPcs).flatten s4 s' ∧ SInv k s' := by
    intro k; induction k with
    | zero =>
      intro _
      have hs4a' : s4a = (s3.setR .x10 (BitVec.ofNat 32 (4 * 984))).setR .x9 8#32 := by
        rw [hs4a]; dsimp only [execOpsPure, execOpPure]
        rw [core1_getR_x0, BitVec.zero_add, h3sp', core1_getR_x0, BitVec.zero_add]
      refine ⟨s4, Core1Pure.refl cid s4, by rw [hs4]; rfl,
        by rw [hs4, getR_with_pc, hs4a', getR_setR_ne _ _ _ _ (by decide),
          getR_setR_ne _ _ _ _ (by decide), h3sp'],
        by rw [hs4, getR_with_pc, hs4a', getR_setR_ne _ _ _ _ (by decide),
          getR_setR_same _ _ _ (by decide)],
        by rw [hs4, getR_with_pc, hs4a', getR_setR_same _ _ _ (by decide)],
        by rw [hs4, f0_with_pc, hs4a', f0_setR, f0_setR, h3f0']; rfl,
        by rw [hs4, f1_with_pc, hs4a', f1_setR, f1_setR, h3f1']; rfl,
        by rw [hs4, mem_with_pc, hs4a', mem_setR, mem_setR],
        by rw [hs4, f2_with_pc, hs4a', f2_setR, f2_setR, h3f2],
        by rw [hs4, f3_with_pc, hs4a', f3_setR, f3_setR, h3f3']⟩
    | succ k ih =>
      intro hk
      have ⟨sA, hEA, hIA⟩ := ih (by omega)
      have ⟨sB, hEB, hIB⟩ := hSStep k (by omega) sA hIA
      refine ⟨sB, ?_, hIB⟩
      rw [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      exact hEA.trans hEB
  have ⟨fs', hStash, h'pc, h'sp, _, _, h'f0, h'f1, h'm, h'f2, h'f3⟩ := hSLoop 8 (Nat.le_refl 8)
  have hXeq : fs'.f0.entries = Xwords := by
    rw [h'f0, ← hX]
    have hSl : (List.range 8).map (fun j =>
      s3.mem (BitVec.ofNat 10 (984 + j))) = memSlice8 s3 984 := rfl
    rw [hSl]; simp only [memSlice8]; repeat rw [h3fm _ (Or.inl (by decide)), hs2bm]
  have hYeq : fs'.f1.entries = Ywords := by
    rw [h'f1, ← hY]
    have hSl : (List.range 8).map (fun j =>
      s3.mem (BitVec.ofNat 10 (992 + j))) = memSlice8 s3 992 := rfl
    rw [hSl]; simp only [memSlice8]; repeat rw [h3fm _ (Or.inl (by decide)), hs2bm]
  have hPcs : (((((([0x000005f6#32] ++ (List.replicate 8 core1DrainStepPcs).flatten) ++
      [0x000005fe#32]) ++ [0x00000600#32]) ++ feFreezePcs) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x602 2)) ++
      (List.replicate 8 core1StashStepPcs).flatten) = core1PostCombPcs := by
    dsimp only [core1PostCombPcs]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  exact ⟨fs',
    hPcs ▸ ((((((hLi8.trans hDrain).trans hAz).trans hJz).trans hFrz).trans hB34).trans hStash),
    by simpa using h'pc, h'sp, by rw [memVal8_eq_of_mem_eq h'm]; exact h3val,
    by rw [memVal8_eq_of_mem_eq h'm]; exact h3lt, hXeq, hYeq, h'f2, h'f3,
    core1ImemOk_of_slot (lo := 1000) (fun w hw => by rw [hs2bm]; exact him w hw) (by decide)
      (fun a ha => by rw [h'm]; exact h3fm a ha)⟩

/-- **Complete Comb Phase Specification (`0x4ee..0x614`):**
From entry at `0x4ee` with `sp = 4*984`, `a3 = r[0]`, `f0 = r[1..7]`, `f1 = []`, `f2 = []`,
computes `Z % p25519` (frozen, nonzero) in slot `1000` and stashes `X` into `f0` and `Y` into `f1`
such that `(X, Y, Z)` represents `edScalarmultBase (limbs32Val r)`. -/
theorem core1_comb_phase_spec (cid : CoreId) (fs : FastState) (r : List (BitVec 32))
    (hrL : r.length = 8) (hValid : ValidCombScalar (limbs32Val r))
    (him : Core1ImemOk fs) (hpc : fs.pc = 0x000004ee#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hx13 : fs.getR .x13 = r.getD 0 0#32)
    (hf0 : fs.f0.entries = r.drop 1)
    (hf1 : fs.f1.entries = []) (hf2 : fs.f2.entries = []) :
    let pcs := core1OddAdjPcs ++ core1KShrPcs ++ core1PushKPcs ++ core1J31InitPcs ++
      core1CombLoopPcs ++ core1PostCombPcs
    ∃ fs' : FastState, ∃ Tghost : Nat, Core1Pure cid pcs fs fs' ∧
      fs'.pc = 0x00000614#32 ∧ fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      memVal8 fs' 1000 < p25519 ∧ memVal8 fs' 1000 ≠ 0 ∧
      fs'.f0.entries.length = 8 ∧ fs'.f1.entries.length = 8 ∧
      (ExtPoint.mk (limbs32Val fs'.f0.entries % p25519) (limbs32Val fs'.f1.entries % p25519)
        (memVal8 fs' 1000) Tghost).Valid ∧
      (ExtPoint.mk (limbs32Val fs'.f0.entries % p25519) (limbs32Val fs'.f1.entries % p25519)
        (memVal8 fs' 1000) Tghost).Equiv (edScalarmultBase (limbs32Val r)) ∧
      Core1ImemOk fs' ∧ fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  let rv := limbs32Val r
  let k := edCombKey rv
  have ⟨hkLt, _, hkEq⟩ := edCombKey_props hValid
  have hkHi : 2 ^ 255 ≤ k := by dsimp only [k, rv]; omega
  have ⟨s1, h1, h1pc, h1sp, h1Adj, _, h1im, h1f0, h1f1, h1f2, h1f3⟩ :=
    core1_odd_adj_spec cid fs r hrL hValid him hpc hsp hx13 hf0
  have ⟨s2, h2, h2pc, h2sp, h2Mem, h2Fm, h2f0, h2f1, h2f2, h2f3⟩ :=
    core1_k_shr_spec cid s1 rv hValid h1pc h1sp h1Adj
  have ⟨s3, h3, h3pc, h3sp, h3f0, h3m, h3f1, h3f2, h3f3⟩ :=
    core1_push_k_spec cid s2 k h2pc h2sp h2Mem (by rw [h2f0, h1f0])
  have h3im : Core1ImemOk s3 := fun w hw => by
    rw [h3m,
      h2Fm _ (Or.inl (by simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : w < 1024)]; omega))]
    exact h1im w hw
  have h3f0' : s3.f0.entries = [combW k 7 0, combW k 5 0, combW k 3 0, combW k 1 0,
      combW k 6 0, combW k 4 0, combW k 2 0, combW k 0 0] := by
    simpa [combW] using h3f0
  have ⟨s4, h4, h4pc, h4sp, h4V, h4Eq, h4im, h4f0, h4f1, h4f2, h4f3⟩ :=
    core1_j31_init_spec cid s3 k hkHi hkLt h3im h3pc h3sp h3f0'
      (by rw [h3f1, h2f1, h1f1, hf1]) (by rw [h3f2, h2f2, h1f2, hf2])
  -- Round 0 tail (`0x5e8 -> 0x592`)
  have ⟨s5, T5, h5, h5pc, h5sp, h5V, h5Eq, h5im, h5f0, h5f1, h5f2, h5f3⟩ :=
    core1_comb_tail_spec cid s4 k 0
      (combStepScalar ⟨1, by decide⟩ (combDigit k ⟨1, by decide⟩ 31))
      (by decide) h4im h4pc h4sp h4f0 h4f1 h4f2 h4V h4Eq
  have h5Eq1 : (ExtPoint.mk (memVal8 s5 984 % p25519) (memVal8 s5 992 % p25519)
      (memVal8 s5 1000 % p25519) T5).Equiv (edZMul (combScalarAccum k 1) edPointBase) := by
    simpa only [combScalarAccum, Int.mul_zero, Int.zero_add, Nat.sub_zero] using h5Eq
  -- Rounds `1..30` (`30` iterations via `List.replicate 30`)
  have hLoop30 : ∀ m ≤ 30,
      ∃ sm : FastState, ∃ Tm : Nat,
        Core1Pure cid (List.replicate m (core1CombRoundPcs false)).flatten s5 sm ∧
        sm.pc = 0x00000592#32 ∧ sm.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
        (ExtPoint.mk (memVal8 sm 984 % p25519) (memVal8 sm 992 % p25519)
          (memVal8 sm 1000 % p25519) Tm).Valid ∧
        (ExtPoint.mk (memVal8 sm 984 % p25519) (memVal8 sm 992 % p25519)
          (memVal8 sm 1000 % p25519) Tm).Equiv (edZMul (combScalarAccum k (1 + m)) edPointBase) ∧
        Core1ImemOk sm ∧
        sm.f0.entries = [combW k 7 (1 + m), combW k 5 (1 + m), combW k 3 (1 + m), combW k 1 (1 + m),
          combW k 6 (1 + m), combW k 4 (1 + m), combW k 2 (1 + m), combW k 0 (1 + m)] ∧
        sm.f1.entries = [BitVec.ofInt 32 (-(32 - (1 + m) : Int))] ∧
        sm.f2.entries = [] ∧ sm.f3 = fs.f3 := by
    intro m; induction m with
    | zero =>
      intro _
      exact ⟨s5, T5, Core1Pure.refl cid s5, by simpa using h5pc, h5sp, h5V, h5Eq1, h5im, h5f0,
        by simpa using h5f1, h5f2, h5f3.trans (h4f3.trans (h3f3.trans (h2f3.trans h1f3)))⟩
    | succ m ih =>
      intro hm
      have ⟨sA, TA, hEA, hApc, hAsp, hAV, hAEq, hAim, hAf0, hAf1, hAf2, hAf3⟩ := ih (by omega)
      have ⟨sB, TB, hEB, hBpc, hBsp, hBV, hBEq, hBim, hBf0, hBf1, hBf2, hBf3⟩ :=
        core1_comb_round_spec cid sA k (1 +
          m) TA (by omega) (by omega) hAim hApc hAsp hAf0 hAf1 hAf2 hAV hAEq
      have hne31 : ¬ (1 + m = 31) := by omega
      have hDecF : decide (1 + m = 31) = false := decide_eq_false hne31
      rw [hDecF] at hEB
      refine ⟨sB, TB, ?_, by simpa [hne31] using hBpc, hBsp, hBV,
        by rw [show 1 + (m + 1) = 1 + m + 1 by omega]; exact hBEq, hBim,
        by rw [show 1 + (m + 1) = 1 + m + 1 by omega]; exact hBf0,
        by rw [show (1 + ((m + 1 : Nat) : Int)) = ((1 + m : Nat) : Int) + 1 by omega]
           simpa [hne31] using hBf1, hBf2, hBf3.trans hAf3⟩
      rw [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      exact hEA.trans hEB
  have ⟨s6, T6, h6, h6pc, h6sp, h6V, h6Eq, h6im, h6f0, h6f1, h6f2, h6f3⟩ :=
    hLoop30 30 (Nat.le_refl 30)
  -- Final round `t = 31` (`0x592 -> 0x5f6`)
  have ⟨s7, T7, h7, h7pc, h7sp, h7V, h7Eq, h7im, h7f0, h7f1, h7f2, h7f3⟩ :=
    core1_comb_round_spec cid s6 k 31 T6 (by decide)
      (by decide) h6im h6pc h6sp h6f0 h6f1 h6f2 h6V h6Eq
  -- Post-comb drain/freeze/stash (`0x5f6 -> 0x614`)
  have ⟨fs', h8, h'pc, h'sp, h'Zval, h'Zlt, h'f0, h'f1, h'f2, h'f3, h'im⟩ :=
    core1_post_comb_spec cid s7 (memSlice8 s7 984) (memSlice8 s7 992) h7im
      (by simpa using h7pc) h7sp (by rw [h7f0]; simp) (by simpa using h7f1) h7f2 rfl rfl
  have hPtEq : ExtPoint.mk (limbs32Val fs'.f0.entries % p25519) (limbs32Val fs'.f1.entries % p25519)
      (memVal8 fs' 1000) T7 =
      ExtPoint.mk (memVal8 s7 984 % p25519) (memVal8 s7 992 % p25519)
        (memVal8 s7 1000 % p25519) T7 := by
    rw [h'f0, h'f1, h'Zval]; rfl
  have hFinalEq : (ExtPoint.mk (limbs32Val fs'.f0.entries % p25519)
    (limbs32Val fs'.f1.entries % p25519)
      (memVal8 fs' 1000) T7).Equiv (edScalarmultBase rv) := by
    rw [hPtEq]
    have h32 : combScalarAccum k 32 = (edOddAdjust rv : Int) := combScalarAccum_32_eq hValid
    rw [h32] at h7Eq
    exact extPointEquiv_trans (edZMul_valid edPointBase_valid _) h7Eq
      (edZMul_edOddAdjust_equiv_edScalarmultBase hValid)
  have hZne0 : memVal8 fs' 1000 ≠ 0 := by
    rw [h'Zval]; exact h7V.2
  have hPcs : ((((((core1OddAdjPcs ++ core1KShrPcs) ++ core1PushKPcs) ++ core1J31InitPcs) ++
      ((core1CombTailPcs false ++ (List.replicate 30 (core1CombRoundPcs false)).flatten) ++
       core1CombRoundPcs true)) ++ core1PostCombPcs)) =
      core1OddAdjPcs ++ core1KShrPcs ++ core1PushKPcs ++ core1J31InitPcs ++
      core1CombLoopPcs ++ core1PostCombPcs := rfl
  exact ⟨fs', T7,
    hPcs ▸ (((((h1.trans h2).trans h3).trans h4).trans ((h5.trans h6).trans h7)).trans h8),
    h'pc, h'sp, h'Zlt, hZne0, by rw [h'f0]; rfl, by rw [h'f1]; rfl,
    by rw [hPtEq]; exact h7V, hFinalEq, h'im, h'f2, h'f3.trans (h7f3.trans h6f3)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
