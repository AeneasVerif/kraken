/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1SafeGcdLoop

/-!
# Assembly-Level 20-Round SafeGCD Loop & Epilogue (`Ed25519_1Bio.Core1SafeGcdRun`)

Completes the full SafeGCD verification (`0x658..0x6ca`) in `ed25519_1core.bin`:
1. `sg_round_first_half` (`0x658..0x690`): round header, `divsteps_n`, `lim` calculation,
   `sg_update_fg` (`f_new`), `sg_update_de` (`d_new`), FIFO2 pop, and exit branch to `.Lsg_done`.
2. `sg_round_second_half` (`0x694..0x6ae`): `sg_update_fg` (`g_new`), `sg_update_de` (`e_new`),
   `copy_w` (`f_new → f`), `copy_w8` (`d_new → d`), and loop-back jump to `0x658`.
3. `sg_done_spec` (`0x6b0..0x6ca`): `fe_freeze`, `init_p`, `fe_sub`, `push8_x18`, `f_new[2]` sign
   mask, `frz_cmov`, and `addi sp, sp, 48`.
4. `core1_safegcd_spec` (`0x658..0x6ca`): top-level 20-round (590-step) SafeGCD inversion theorem
   producing `memVal8 fs' 1016 % p25519 = feInvChain z` with closed secret-independent PC trace
   `safeGcdPcs`, parameterized solely by `SafeGcd590Assumptions`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Crypto.X25519 (feInvChain)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val divstep2Spec divstep2MatStep divstep2Iter DivstepMat safeGcdSteps590 inv2_590
   safeGcdInv590 safeGcdInvGen safeGcdInv590_eq_feInvChain SafeGcd590Assumptions modP
   divstep2_iter_invariant)

@[expose] public section

/-! ## 1. Helper Lemmas for SafeGCD Loop & Sign Word -/

private theorem int_pow2_mono {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ 2 ^ b := by
  exact_mod_cast Nat.pow_le_pow_right (by omega) h

private theorem memSignedVal_congr_base {fs1 fs2 : FastState} {b1 b2 k : Nat}
    (h : ∀ j < k + 1, fs1.mem (BitVec.ofNat 10 (b1 + j)) = fs2.mem (BitVec.ofNat 10 (b2 + j))) :
    memSignedVal fs1 b1 (k + 1) = memSignedVal fs2 b2 (k + 1) := by
  induction k generalizing b1 b2 with
  | zero =>
    simp only [memSignedVal]
    rw [show b1 = b1 + 0 from rfl, show b2 = b2 + 0 from rfl, h 0 (by omega)]
  | succ k ih =>
    simp only [memSignedVal]
    rw [show b1 = b1 + 0 from rfl, show b2 = b2 + 0 from rfl, h 0 (by omega)]
    have hrec := ih (b1 := b1 + 1) (b2 := b2 + 1) (fun j hj => by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h (j + 1) (by omega))
    rw [hrec]

private theorem bv32_ofInt_memSignedVal (fs : FastState) (baseW L : Nat) (hL : 2 ≤ L) :
    BitVec.ofInt 32 (memSignedVal fs baseW L) = fs.mem (BitVec.ofNat 10 baseW) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  rw [memSignedVal]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have hw := (fs.mem (BitVec.ofNat 10 baseW)).isLt
  have hmod : (((fs.mem (BitVec.ofNat 10 baseW)).toNat : Int) +
      2 ^ 32 * memSignedVal fs (baseW + 1) (k + 1)) % (2 ^ 32 : Nat) =
      (fs.mem (BitVec.ofNat 10 baseW)).toNat := by
    have hp : ((2 ^ 32 : Nat) : Int) = (2 : Int) ^ 32 := rfl
    rw [hp, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
  rw [hmod]
  rfl

private theorem memSignedVal3_top_sign (fs : FastState) (baseW : Nat) (v : Int)
    (hEq : memSignedVal fs baseW 3 = v) (hv : v = 0 ∨ v = -1) :
    (fs.mem (BitVec.ofNat 10 (baseW + 2))).sshiftRight 31 =
      if v < 0 then 0xffffffff#32 else 0#32 := by
  have hsplit : memSignedVal fs baseW 3 =
      (fs.mem (BitVec.ofNat 10 baseW)).toNat +
      2 ^ 32 * (fs.mem (BitVec.ofNat 10 (baseW + 1))).toNat +
      2 ^ 64 * (fs.mem (BitVec.ofNat 10 (baseW + 2))).toInt := by
    simp only [memSignedVal]
    have hp : (2 : Int) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    grind
  rw [hsplit] at hEq
  have hw0 := (fs.mem (BitVec.ofNat 10 baseW)).isLt
  have hw1 := (fs.mem (BitVec.ofNat 10 (baseW + 1))).isLt
  have hlo : 0 ≤ ((fs.mem (BitVec.ofNat 10 baseW)).toNat : Int) +
      2 ^ 32 * (fs.mem (BitVec.ofNat 10 (baseW + 1))).toNat ∧
      ((fs.mem (BitVec.ofNat 10 baseW)).toNat : Int) +
      2 ^ 32 * (fs.mem (BitVec.ofNat 10 (baseW + 1))).toNat < 2 ^ 64 := by
    have hmul : (2 : Int) ^ 32 * (fs.mem (BitVec.ofNat 10 (baseW + 1))).toNat ≤
        2 ^ 32 * (2 ^ 32 - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
    omega
  rw [bv32_mask_sign]
  rcases hv with rfl | rfl
  · have htop : (fs.mem (BitVec.ofNat 10 (baseW + 2))).toInt = 0 := by omega
    simp [htop]
  · have htop : (fs.mem (BitVec.ofNat 10 (baseW + 2))).toInt = -1 := by omega
    simp [htop]

private theorem memVal8_eq_of_memSlice8 (s1 s2 : FastState) (w1 w2 : Nat)
    (h : memSlice8 s1 w1 = memSlice8 s2 w2) : memVal8 s1 w1 = memVal8 s2 w2 := by
  simp only [memVal8, h]

private theorem divstep2Iter_mod_de (p : Int) (u v q r d0 e0 : Int)
    (m : DivstepMat) (invE : Int)
    (hd : d0 % p = (m.v * invE) % p) (he : e0 % p = (m.r * invE) % p) :
    (u * d0 + v * e0) % p = ((u * m.v + v * m.r) * invE) % p ∧
    (q * d0 + r * e0) % p = ((q * m.v + r * m.r) * invE) % p := by
  have hStep : ∀ a b : Int, (a * d0 + b * e0) % p = ((a * m.v + b * m.r) * invE) % p := by
    intro a b
    calc (a * d0 + b * e0) % p
        = ((a * d0) % p + (b * e0) % p) % p := Int.add_emod _ _ _
      _ = (((a % p) * (d0 % p)) % p + ((b % p) * (e0 % p)) % p) % p := by
          rw [Int.mul_emod a d0, Int.mul_emod b e0]
      _ = (((a % p) * ((m.v * invE) % p)) % p + ((b % p) * ((m.r * invE) % p)) % p) % p := by
          rw [hd, he]
      _ = ((a * (m.v * invE)) % p + (b * (m.r * invE)) % p) % p := by
          rw [← Int.mul_emod a (m.v * invE), ← Int.mul_emod b (m.r * invE)]
      _ = (a * (m.v * invE) + b * (m.r * invE)) % p := (Int.add_emod _ _ _).symm
      _ = ((a * m.v + b * m.r) * invE) % p := by congr 1; grind
  exact ⟨hStep u v, hStep q r⟩

private theorem sg_round_lim_bits (s10' : Nat) (h19 : s10' ≤ 19) :
    ((BitVec.ofNat 32 s10') >>> 1) + 2#32 = BitVec.ofNat 32 (s10' / 2 + 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

/-- Loop invariant at entry (`0x658`) to round `i` (`0 ≤ i < 20`). -/
structure SgLoopInv (fs0 : FastState) (z : Nat) (i : Nat) (s : FastState) : Prop where
  inv : ∀ di fi gi mi, divstep2Iter (30 * i) 1 p25519 (z : Int) = (di, fi, gi, mi) →
    let L := min ((19 - i) / 2 + 2) 8 + 1
    s.pc = 0x00000658#32 ∧
    s.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
    s.getR .x26 = BitVec.ofNat 32 (20 - i) ∧
    s.mem (BitVec.ofNat 10 999) = BitVec.ofInt 32 (-(di + 1) / 2) ∧
    memSignedVal s 990 L = fi ∧
    memSignedVal s 972 L = gi ∧
    (memVal8 s 1000 : Int) % p25519 = (mi.v * (inv2_590 : Int)) % p25519 ∧
    memVal8 s 1000 < 7 * 2 ^ 253 ∧
    (memVal8 s 1008 : Int) % p25519 = (mi.r * (inv2_590 : Int)) % p25519 ∧
    memVal8 s 1008 < 7 * 2 ^ 253 ∧
    (∀ a : BitVec 10, a.toNat < 972 → s.mem a = fs0.mem a) ∧
    s.f0 = fs0.f0 ∧ s.f1 = fs0.f1 ∧ s.f2.entries = [] ∧ s.f3 = fs0.f3

/-! ## 2. First Half of Round `i` (`0x658..0x690`) -/

private theorem sg_round_head (cid : CoreId) (s : FastState) (i : Nat)
    (hi : i < 20) (hpc : s.pc = 0x00000658#32)
    (hx26 : s.getR .x26 = BitVec.ofNat 32 (20 - i))
    (hsp : s.getR .x2 = BitVec.ofNat 32 (4 * 972)) :
    let n := if i < 19 then 30 else 20
    ∃ s', Core1Pure cid
        (fastBlockPcs (decodeRangeTree core1Tree 0x658 2) ++ [0x0000065c#32] ++
         (if i < 19 then [] else [0x00000660#32]) ++
         fastBlockPcs (decodeRangeTree core1Tree 0x662 3) ++ [0x00000668#32]) s s' ∧
      s'.pc = 0x0000083c#32 ∧
      s'.getR .x1 = 0x0000066a#32 ∧
      s'.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
      s'.getR .x26 = BitVec.ofNat 32 (19 - i) ∧
      s'.getR .x7 = BitVec.ofNat 32 n ∧
      s'.getR .x10 = s.mem (BitVec.ofNat 10 999) ∧
      s'.getR .x11 = s.mem (BitVec.ofNat 10 990) ∧
      s'.getR .x12 = s.mem (BitVec.ofNat 10 972) ∧
      s'.mem = s.mem ∧ s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
  intro n
  have hC17 := cert_sg_blk 17 (by decide) _ _ _ _ rfl
  have hC18 := cert_sg_blk 18 (by decide) _ _ _ _ rfl
  have hB17 := Core1Pure.of_straight cid _ 0x658 0x65c _ s hC17.1 hC17.2.1 hC17.2.2 hpc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨s1, hs1eq⟩ : ∃ x, x = { execOpsPure [.addi .x26 .x26 0xffffffff#32,
      .addi .x7 .x0 30#32] s with pc := 0x0000065c#32 } := ⟨_, rfl⟩
  replace hB17 := hs1eq ▸ hB17
  have hs1_26 : s1.getR .x26 = BitVec.ofNat 32 (19 - i) := by
    rw [hs1eq, getR_with_pc]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide), hx26]
    have hdec := bv32_dec_ofNat (20 - i) 0 (by omega) (by omega)
    simpa [show 20 - i - 1 = 19 - i by omega] using hdec
  have hs1_7 : s1.getR .x7 = 30#32 := by
    rw [hs1eq, getR_with_pc]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_same _ _ _ (by decide), core1_getR_x0, BitVec.zero_add]
  have hs1_2 : s1.getR .x2 = BitVec.ofNat 32 (4 * 972) := by
    rw [hs1eq, getR_with_pc]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), hsp]
  have hs1m : s1.mem = s.mem := by
    rw [hs1eq, mem_with_pc]
    dsimp only [execOpsPure, execOpPure]
    rw [mem_setR, mem_setR]
  have hs1f0 : s1.f0 = s.f0 := by
    rw [hs1eq, f0_with_pc]; dsimp only [execOpsPure, execOpPure]; rw [f0_setR, f0_setR]
  have hs1f1 : s1.f1 = s.f1 := by
    rw [hs1eq, f1_with_pc]; dsimp only [execOpsPure, execOpPure]; rw [f1_setR, f1_setR]
  have hs1f2 : s1.f2 = s.f2 := by
    rw [hs1eq, f2_with_pc]; dsimp only [execOpsPure, execOpPure]; rw [f2_setR, f2_setR]
  have hs1f3 : s1.f3 = s.f3 := by
    rw [hs1eq, f3_with_pc]; dsimp only [execOpsPure, execOpPure]; rw [f3_setR, f3_setR]
  have hBr := sg_ctrl_step cid 15 (by decide) 0x65c (.bne .x26 .x0 6#32) 4 s1 rfl rfl
    (by rw [hs1eq]) trivial
  obtain ⟨s2, hs2eq⟩ : ∃ x, x = execFastOp cid {} (.bne .x26 .x0 6#32) 4 s1 := ⟨_, rfl⟩
  replace hBr := hs2eq ▸ hBr
  have hs2R : ∀ r, s2.getR r = s1.getR r := fun r => by rw [hs2eq]; dsimp only [execFastOp]; rfl
  have hs2m : s2.mem = s.mem := by rw [hs2eq]; dsimp only [execFastOp]; exact hs1m
  have hs2f : s2.f0 = s.f0 ∧ s2.f1 = s.f1 ∧ s2.f2 = s.f2 ∧ s2.f3 = s.f3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs2eq]; dsimp only [execFastOp]; exact hs1f0
    · rw [hs2eq]; dsimp only [execFastOp]; exact hs1f1
    · rw [hs2eq]; dsimp only [execFastOp]; exact hs1f2
    · rw [hs2eq]; dsimp only [execFastOp]; exact hs1f3
  -- Branch: if `i < 19`, jump to `0x662` with `x7 = 30`; else fall through to `0x660` (`li t2, 20`)
  have ⟨s3, hMid, hs3pc, hs3_2, hs3_26, hs3_7, hs3m, hs3f0, hs3f1, hs3f2, hs3f3⟩ :
      ∃ s3, Core1Pure cid (if i < 19 then [] else [0x00000660#32]) s2 s3 ∧
        s3.pc = 0x00000662#32 ∧ s3.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
        s3.getR .x26 = BitVec.ofNat 32 (19 - i) ∧ s3.getR .x7 = BitVec.ofNat 32 n ∧
        s3.mem = s.mem ∧ s3.f0 = s.f0 ∧ s3.f1 = s.f1 ∧ s3.f2 = s.f2 ∧ s3.f3 = s.f3 := by
    by_cases hlt : i < 19
    · have hne : (BitVec.ofNat 32 (19 - i) != 0#32) = true := by
        rw [bne_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 19 - i < 2 ^ 32)] at this
        omega
      have hs2pc : s2.pc = 0x00000662#32 := by
        rw [hs2eq]; dsimp only [execFastOp]; rw [hs1_26, core1_getR_x0, hs1eq]
        simp only [hne, ↓reduceIte]; decide
      refine ⟨s2, by simp only [hlt, ↓reduceIte]; exact Core1Pure.refl cid s2, hs2pc,
        (hs2R .x2).trans hs1_2, (hs2R .x26).trans hs1_26,
        by simp only [n, hlt, ↓reduceIte]; exact (hs2R .x7).trans hs1_7,
        hs2m, hs2f.1, hs2f.2.1, hs2f.2.2.1, hs2f.2.2.2⟩
    · have hi19 : i = 19 := by omega
      have heq0 : (BitVec.ofNat 32 (19 - i) != 0#32) = false := by
        rw [show 19 - i = 0 by omega]; rfl
      have hs2pc : s2.pc = 0x00000660#32 := by
        rw [hs2eq]; dsimp only [execFastOp]; rw [hs1_26, core1_getR_x0, hs1eq]
        simp only [heq0]; decide
      have hLi := sg_ctrl_step cid 16 (by decide) 0x660 (.addi .x7 .x0 20#32) 2 s2 rfl rfl
        hs2pc trivial
      obtain ⟨s3, hs3eq⟩ : ∃ x, x = execFastOp cid {} (.addi .x7 .x0 20#32) 2 s2 := ⟨_, rfl⟩
      replace hLi := hs3eq ▸ hLi
      refine ⟨s3, by simp only [hlt, ↓reduceIte]; exact hLi,
        by rw [hs3eq]; dsimp only [execFastOp]; rw [hs2pc]; decide,
        by rw [hs3eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
           hs2R .x2, hs1_2],
        by rw [hs3eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
           hs2R .x26, hs1_26],
        by simp only [n, hlt, ↓reduceIte]; rw [hs3eq]; dsimp only [execFastOp]
           rw [getR_with_pc, getR_setR_same _ _ _ (by decide), core1_getR_x0, BitVec.zero_add],
        by rw [hs3eq]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, hs2m],
        by rw [hs3eq]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hs2f.1],
        by rw [hs3eq]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hs2f.2.1],
        by rw [hs3eq]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hs2f.2.2.1],
        by rw [hs3eq]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hs2f.2.2.2]⟩
  -- Block 18 (`0x662..0x668`): `lw a0, 108(sp); lw a1, 72(sp); lw a2, 0(sp)`
  have hlw1 : (s3.getR .x2 + 0x6c#32).toNat < 0x1000 ∧
      (s3.getR .x2 + 0x6c#32).extractLsb' 0 2 = 0#2 := by
    rw [hs3_2]; exact bv32_lw_ready 972 108 (by decide) rfl
  have hlw2 : (s3.getR .x2 + 0x48#32).toNat < 0x1000 ∧
      (s3.getR .x2 + 0x48#32).extractLsb' 0 2 = 0#2 := by
    rw [hs3_2]; exact bv32_lw_ready 972 72 (by decide) rfl
  have hlw3 : (s3.getR .x2 + 0#32).toNat < 0x1000 ∧
      (s3.getR .x2 + 0#32).extractLsb' 0 2 = 0#2 := by
    rw [hs3_2]; exact bv32_lw_ready 972 0 (by decide) rfl
  have hB18 := Core1Pure.of_straight cid _ 0x662 0x668 _ s3 hC18.1 hC18.2.1 hC18.2.2 hs3pc
    (by simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte]
        exact ⟨hlw1, hlw2, hlw3, trivial⟩)
  obtain ⟨s4a, hs4aeq⟩ : ∃ x, x = execOpsPure [.lw .x10 .x2 0x6c#32, .lw .x11 .x2 0x48#32,
      .lw .x12 .x2 0#32] s3 := ⟨_, rfl⟩
  obtain ⟨s4, hs4eq⟩ : ∃ x, x = { s4a with pc := 0x00000668#32 } := ⟨_, rfl⟩
  replace hB18 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x662 3)) s3 s4 := by
    rw [hs4eq, hs4aeq]; exact hB18
  have hJ := sg_ctrl_step cid 17 (by decide) 0x668 (.jal .x1 0x1d4#32) 2 s4 rfl rfl
    (by rw [hs4eq]) trivial
  obtain ⟨s', hs'eq⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0x1d4#32) 2 s4 := ⟨_, rfl⟩
  replace hJ := hs'eq ▸ hJ
  have hIdx1 : (s3.getR .x2 + 0x6c#32).extractLsb' 2 10 = BitVec.ofNat 10 999 := by
    rw [hs3_2]; exact extractWordIdx_add 972 27 (by decide)
  have hIdx2 : (s3.getR .x2 + 0x48#32).extractLsb' 2 10 = BitVec.ofNat 10 990 := by
    rw [hs3_2]; exact extractWordIdx_add 972 18 (by decide)
  have hIdx3 : (s3.getR .x2 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 972 := by
    rw [hs3_2]; exact extractWordIdx_add 972 0 (by decide)
  have hs4R : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → s4.getR r = s3.getR r := fun r ha hb hc => by
    rw [hs4eq, getR_with_pc, hs4aeq]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm hc), getR_setR_ne _ _ _ _ (Ne.symm hb),
      getR_setR_ne _ _ _ _ (Ne.symm ha)]
  refine ⟨s', (((hB17.trans hBr).trans hMid).trans hB18).trans hJ,
    by rw [hs'eq]; dsimp only [execFastOp]; rw [hs4eq]; dsimp only; decide,
    by rw [hs'eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
      hs4eq]; dsimp only; decide,
    by rw [hs'eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
       hs4R .x2 (by decide) (by decide) (by decide), hs3_2],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
       hs4R .x26 (by decide) (by decide) (by decide), hs3_26],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
       hs4R .x7 (by decide) (by decide) (by decide), hs3_7],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
       hs4eq, getR_with_pc, hs4aeq]; dsimp only [execOpsPure, execOpPure]
       rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
         getR_setR_same _ _ _ (by decide), hIdx1, hs3m],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
       hs4eq, getR_with_pc, hs4aeq]; dsimp only [execOpsPure, execOpPure]
       rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
         getR_setR_ne _ _ _ _ (by decide), mem_setR, hIdx2, hs3m],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
       hs4eq, getR_with_pc, hs4aeq]; dsimp only [execOpsPure, execOpPure]
       rw [getR_setR_same _ _ _ (by decide), mem_setR, mem_setR,
         getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), hIdx3, hs3m],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, hs4eq, mem_with_pc, hs4aeq]
       dsimp only [execOpsPure, execOpPure]; rw [mem_setR, mem_setR, mem_setR, hs3m],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hs4eq, f0_with_pc, hs4aeq]
       dsimp only [execOpsPure, execOpPure]; rw [f0_setR, f0_setR, f0_setR, hs3f0],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hs4eq, f1_with_pc, hs4aeq]
       dsimp only [execOpsPure, execOpPure]; rw [f1_setR, f1_setR, f1_setR, hs3f1],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hs4eq, f2_with_pc, hs4aeq]
       dsimp only [execOpsPure, execOpPure]; rw [f2_setR, f2_setR, f2_setR, hs3f2],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hs4eq, f3_with_pc, hs4aeq]
       dsimp only [execOpsPure, execOpPure]; rw [f3_setR, f3_setR, f3_setR, hs3f3]⟩

private theorem sg_round_lim_push (cid : CoreId) (s : FastState) (i : Nat)
    (hi : i < 20) (hpc : s.pc = 0x0000066a#32)
    (hsp : s.getR .x2 = BitVec.ofNat 32 (4 * 972))
    (hx26 : s.getR .x26 = BitVec.ofNat 32 (19 - i))
    (hf2 : s.f2.entries = []) :
    let s10' := 19 - i
    let lim := min (s10' / 2 + 2) 8
    ∃ s', Core1Pure cid
        (fastBlockPcs (decodeRangeTree core1Tree 0x66a 4) ++ [0x00000674#32] ++
         (if s10' / 2 + 2 < 8 then [] else [0x00000678#32]) ++
         fastBlockPcs (decodeRangeTree core1Tree 0x67a 5) ++ [0x00000684#32]) s s' ∧
      s'.pc = 0x000008a6#32 ∧
      s'.getR .x1 = 0x00000686#32 ∧
      s'.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
      s'.getR .x26 = BitVec.ofNat 32 (19 - i) ∧
      s'.getR .x6 = BitVec.ofNat 32 lim ∧
      s'.getR .x8 = s.getR .x8 ∧ s'.getR .x9 = s.getR .x9 ∧
      s'.getR .x10 = BitVec.ofNat 32 (4 * 981) ∧
      s'.mem = (s.writeMem (BitVec.ofNat 10 999) (s.getR .x10)).mem ∧
      s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧
      s'.f2.entries = [BitVec.ofNat 32 lim, s.getR .x5, s.getR .x6] ∧
      s'.f3 = s.f3 := by
  intro s10' lim
  have hC19 := cert_sg_blk 19 (by decide) _ _ _ _ rfl
  have hC20 := cert_sg_blk 20 (by decide) _ _ _ _ rfl
  have hB19 := Core1Pure.of_straight cid _ 0x66a 0x674 _ s hC19.1 hC19.2.1 hC19.2.2 hpc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨a1, ha1eq⟩ : ∃ x, x = execOpsPure [.add .x13 .x0 .x6, .srli .x6 .x26 1] s := ⟨_, rfl⟩
  obtain ⟨a2, ha2eq⟩ : ∃ x, x = execOpsPure [.addi .x6 .x6 2#32, .addi .x14 .x0 8#32] a1 := ⟨_, rfl⟩
  obtain ⟨s1, hs1eq⟩ : ∃ x, x = { a2 with pc := 0x00000674#32 } := ⟨_, rfl⟩
  have hsp19 : execOpsPure [.add .x13 .x0 .x6, .srli .x6 .x26 1, .addi .x6 .x6 2#32,
      .addi .x14 .x0 8#32] s = a2 := by
    rw [show ([.add .x13 .x0 .x6, .srli .x6 .x26 1, .addi .x6 .x6 2#32,
        .addi .x14 .x0 8#32] : List FastOp) =
      [.add .x13 .x0 .x6, .srli .x6 .x26 1] ++ [.addi .x6 .x6 2#32, .addi .x14 .x0 8#32] from rfl,
      execOpsPure_append, ← ha1eq, ← ha2eq]
  replace hB19 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x66a 4)) s s1 := by
    rw [hs1eq, ← hsp19]
    exact hB19
  have ha1 : a1.getR .x13 = s.getR .x6 ∧ a1.getR .x6 = (BitVec.ofNat 32 s10') >>> 1 ∧
      (∀ r, r ≠ .x13 → r ≠ .x6 → a1.getR r = s.getR r) ∧
      a1.mem = s.mem ∧ a1.f0 = s.f0 ∧ a1.f1 = s.f1 ∧ a1.f2 = s.f2 ∧ a1.f3 = s.f3 := by
    rw [ha1eq]
    dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, fun r ha hb => by
        rw [getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by rw [mem_setR, mem_setR], by rw [f0_setR, f0_setR], by rw [f1_setR, f1_setR],
      by rw [f2_setR, f2_setR], by rw [f3_setR, f3_setR]⟩
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide), core1_getR_x0,
        BitVec.zero_add]
    · rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), hx26]
  have hs1R : ∀ r, r ≠ .x13 → r ≠ .x6 → r ≠ .x14 → s1.getR r = s.getR r := fun r ha hb hc => by
    rw [hs1eq, getR_with_pc, ha2eq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm hc), getR_setR_ne _ _ _ _ (Ne.symm hb), ha1.2.2.1 r ha hb]
  have hs1_13 : s1.getR .x13 = s.getR .x6 := by
    rw [hs1eq, getR_with_pc, ha2eq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), ha1.1]
  have hs1_6 : s1.getR .x6 = BitVec.ofNat 32 (s10' / 2 + 2) := by
    rw [hs1eq, getR_with_pc, ha2eq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide), ha1.2.1]
    exact sg_round_lim_bits s10' (by omega)
  have hs1_14 : s1.getR .x14 = 8#32 := by
    rw [hs1eq, getR_with_pc, ha2eq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_same _ _ _ (by decide), core1_getR_x0, BitVec.zero_add]
  have hs1m : s1.mem = s.mem := by
    rw [hs1eq, mem_with_pc, ha2eq]; dsimp only [execOpsPure, execOpPure]
    rw [mem_setR, mem_setR, ha1.2.2.2.1]
  have hs1f : s1.f0 = s.f0 ∧ s1.f1 = s.f1 ∧ s1.f2 = s.f2 ∧ s1.f3 = s.f3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs1eq, f0_with_pc, ha2eq]; dsimp only [execOpsPure, execOpPure]
      rw [f0_setR, f0_setR, ha1.2.2.2.2.1]
    · rw [hs1eq, f1_with_pc, ha2eq]; dsimp only [execOpsPure, execOpPure]
      rw [f1_setR, f1_setR, ha1.2.2.2.2.2.1]
    · rw [hs1eq, f2_with_pc, ha2eq]; dsimp only [execOpsPure, execOpPure]
      rw [f2_setR, f2_setR, ha1.2.2.2.2.2.2.1]
    · rw [hs1eq, f3_with_pc, ha2eq]; dsimp only [execOpsPure, execOpPure]
      rw [f3_setR, f3_setR, ha1.2.2.2.2.2.2.2]
  have hBr := sg_ctrl_step cid 18 (by decide) 0x674 (.bltu .x6 .x14 6#32) 4 s1 rfl rfl
    (by rw [hs1eq]) trivial
  obtain ⟨s2, hs2eq⟩ : ∃ x, x = execFastOp cid {} (.bltu .x6 .x14 6#32) 4 s1 := ⟨_, rfl⟩
  replace hBr := hs2eq ▸ hBr
  have hs2R : ∀ r, s2.getR r = s1.getR r := fun r => by rw [hs2eq]; dsimp only [execFastOp]; rfl
  have hs2m : s2.mem = s.mem := by rw [hs2eq]; dsimp only [execFastOp]; exact hs1m
  have ⟨s3, hMid, hs3pc, hs3_6, hs3R, hs3m, hs3f0, hs3f1, hs3f2, hs3f3⟩ :
      ∃ s3, Core1Pure cid (if s10' / 2 + 2 < 8 then [] else [0x00000678#32]) s2 s3 ∧
        s3.pc = 0x0000067a#32 ∧ s3.getR .x6 = BitVec.ofNat 32 lim ∧
        (∀ r, r ≠ .x6 → s3.getR r = s1.getR r) ∧
        s3.mem = s.mem ∧ s3.f0 = s.f0 ∧ s3.f1 = s.f1 ∧ s3.f2 = s.f2 ∧ s3.f3 = s.f3 := by
    by_cases hlt : s10' / 2 + 2 < 8
    · have hblt : (BitVec.ofNat 32 (s10' / 2 + 2)).toNat < (8#32 : BitVec 32).toNat := by
        simp only [BitVec.toNat_ofNat]
        omega
      have hs2pc : s2.pc = 0x0000067a#32 := by
        rw [hs2eq]; dsimp only [execFastOp]; rw [hs1_6, hs1_14, hs1eq]
        have hltB : BitVec.ofNat 32 (s10' / 2 + 2) < 8#32 := hblt
        simp only [hltB, ↓reduceIte]; decide
      refine ⟨s2, by simp only [hlt, ↓reduceIte]; exact Core1Pure.refl cid s2, hs2pc,
        by rw [hs2R .x6, hs1_6, show lim = s10' / 2 + 2 by omega],
        fun r _ => hs2R r, hs2m,
        by rw [hs2eq]; dsimp only [execFastOp]; exact hs1f.1,
        by rw [hs2eq]; dsimp only [execFastOp]; exact hs1f.2.1,
        by rw [hs2eq]; dsimp only [execFastOp]; exact hs1f.2.2.1,
        by rw [hs2eq]; dsimp only [execFastOp]; exact hs1f.2.2.2⟩
    · have hge : ¬ ((BitVec.ofNat 32 (s10' / 2 + 2)).toNat < (8#32 : BitVec 32).toNat) := by
        simp only [BitVec.toNat_ofNat]
        omega
      have hs2pc : s2.pc = 0x00000678#32 := by
        rw [hs2eq]; dsimp only [execFastOp]; rw [hs1_6, hs1_14, hs1eq]
        have hltB : ¬ (BitVec.ofNat 32 (s10' / 2 + 2) < 8#32) := hge
        simp only [hltB, ↓reduceIte]; decide
      have hLi := sg_ctrl_step cid 19 (by decide) 0x678 (.addi .x6 .x0 8#32) 2 s2 rfl rfl
        hs2pc trivial
      obtain ⟨s3, hs3eq⟩ : ∃ x, x = execFastOp cid {} (.addi .x6 .x0 8#32) 2 s2 := ⟨_, rfl⟩
      replace hLi := hs3eq ▸ hLi
      refine ⟨s3, by simp only [hlt, ↓reduceIte]; exact hLi,
        by rw [hs3eq]; dsimp only [execFastOp]; rw [hs2pc]; decide,
        by rw [hs3eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
           core1_getR_x0, BitVec.zero_add, show lim = 8 by omega],
        fun r hr => by
          rw [hs3eq]; dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_ne _ _ _ _ (Ne.symm hr), hs2R r],
        by rw [hs3eq]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, hs2m],
        by rw [hs3eq]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hs2eq]
           dsimp only [execFastOp]; exact hs1f.1,
        by rw [hs3eq]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hs2eq]
           dsimp only [execFastOp]; exact hs1f.2.1,
        by rw [hs3eq]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hs2eq]
           dsimp only [execFastOp]; exact hs1f.2.2.1,
        by rw [hs3eq]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hs2eq]
           dsimp only [execFastOp]; exact hs1f.2.2.2⟩
  -- Block 20 (`0x67a..0x684`): `sw a0, 108(sp); fifoPush 2 t1; fifoPush 2 t0; fifoPush 2 a3; addi
  -- a0, sp, 36`
  have hs3_2 : s3.getR .x2 = BitVec.ofNat 32 (4 * 972) :=
    (hs3R .x2 (by decide)).trans ((hs1R .x2 (by decide) (by decide) (by decide)).trans hsp)
  have hs3_10 : s3.getR .x10 = s.getR .x10 :=
    (hs3R .x10 (by decide)).trans (hs1R .x10 (by decide) (by decide) (by decide))
  have hs3_5 : s3.getR .x5 = s.getR .x5 :=
    (hs3R .x5 (by decide)).trans (hs1R .x5 (by decide) (by decide) (by decide))
  have hs3_13 : s3.getR .x13 = s.getR .x6 := (hs3R .x13 (by decide)).trans hs1_13
  have hOps20 : ([.sw .x10 .x2 0x6c#32, .fifoPush 2 .x6, .fifoPush 2 .x5,
      .fifoPush 2 .x13, .addi .x10 .x2 0x24#32] : List FastOp) =
      [.sw .x10 .x2 0x6c#32, .fifoPush 2 .x6] ++
      ([.fifoPush 2 .x5, .fifoPush 2 .x13] ++ [.addi .x10 .x2 0x24#32]) := rfl
  obtain ⟨b1, hb1eq⟩ : ∃ x, x = execOpsPure [.sw .x10 .x2 0x6c#32, .fifoPush 2 .x6] s3 := ⟨_, rfl⟩
  obtain ⟨b2, hb2eq⟩ : ∃ x, x = execOpsPure [.fifoPush 2 .x5, .fifoPush 2 .x13] b1 := ⟨_, rfl⟩
  obtain ⟨b3, hb3eq⟩ : ∃ x, x = execOpsPure [.addi .x10 .x2 0x24#32] b2 := ⟨_, rfl⟩
  have hIdx108 : (s3.getR .x2 + 0x6c#32).extractLsb' 2 10 = BitVec.ofNat 10 999 := by
    rw [hs3_2]; exact extractWordIdx_add 972 27 (by decide)
  have hb1 : (∀ r, b1.getR r = s3.getR r) ∧
      b1.mem = (s.writeMem (BitVec.ofNat 10 999) (s.getR .x10)).mem ∧
      b1.f0 = s.f0 ∧ b1.f1 = s.f1 ∧ b1.f2.entries = [BitVec.ofNat 32 lim] ∧ b1.f3 = s.f3 := by
    rw [hb1eq]
    dsimp only [execOpsPure, execOpPure]
    refine ⟨fun r => by rw [getR_setFifo, getR_writeMem], ?_,
      by rw [f0_setFifo_2, f0_writeMem, hs3f0], by rw [f1_setFifo_2, f1_writeMem, hs3f1], ?_,
      by rw [f3_setFifo_2, f3_writeMem, hs3f3]⟩
    · rw [mem_setFifo, hIdx108, hs3_10]
      funext a
      rw [core1_mem_writeMem_ite, core1_mem_writeMem_ite, hs3m]
    · simp only [f2_setFifo_2, getFifo_2, f2_writeMem, hs3f2, getR_writeMem, hs3_6, BioFifo.push,
        BioFifo.writable, bioFifoDepth, hf2]
      rfl
  have hb2 : (∀ r, b2.getR r = s3.getR r) ∧ b2.mem = b1.mem ∧
      b2.f0 = s.f0 ∧ b2.f1 = s.f1 ∧
      b2.f2.entries = [BitVec.ofNat 32 lim, s.getR .x5, s.getR .x6] ∧ b2.f3 = s.f3 := by
    rw [hb2eq]
    dsimp only [execOpsPure, execOpPure]
    refine ⟨fun r => by rw [getR_setFifo, getR_setFifo, hb1.1 r],
      by rw [mem_setFifo, mem_setFifo],
      by rw [f0_setFifo_2, f0_setFifo_2, hb1.2.2.1],
      by rw [f1_setFifo_2, f1_setFifo_2, hb1.2.2.2.1], ?_,
      by rw [f3_setFifo_2, f3_setFifo_2, hb1.2.2.2.2.2]⟩
    simp only [f2_setFifo_2, getFifo_2, getR_setFifo, hb1.1 .x5, hb1.1 .x13, hs3_5, hs3_13,
      BioFifo.push, BioFifo.writable, bioFifoDepth, hb1.2.2.2.2.1]
    rfl
  have hReady20 : opsReady ed25519_1core.imageBytes
      [.sw .x10 .x2 0x6c#32, .fifoPush 2 .x6, .fifoPush 2 .x5,
       .fifoPush 2 .x13, .addi .x10 .x2 0x24#32] s3 := by
    rw [hOps20, opsReady_append, ← hb1eq, opsReady_append, ← hb2eq]
    refine ⟨?_, ?_, opsReady_of_alu _ _ _ rfl⟩
    · dsimp only [opsReady, execOpPure, fastOpReady]
      refine ⟨?_, ?_, trivial⟩
      · rw [hs3_2]
        exact bv32_sw_ready 972 108 (by rw [core1_imageBytes_eq]; decide) (by decide) rfl
      · simp only [getFifo_2, f2_writeMem, hs3f2, BioFifo.writable, bioFifoDepth, hf2]
        decide
    · dsimp only [opsReady, execOpPure, fastOpReady]
      refine ⟨by simp only [getFifo_2, BioFifo.writable, bioFifoDepth, hb1.2.2.2.2.1,
             List.length_cons, List.length_nil]; decide,
        by simp only [getFifo_2, f2_setFifo_2, BioFifo.push, BioFifo.writable, bioFifoDepth,
             hb1.2.2.2.2.1, List.length_cons, List.length_nil,
             show decide (0 + 1 < 9) = true from rfl, ↓reduceIte, List.length_append]
           decide,
        trivial⟩
  have hB20 := Core1Pure.of_straight cid _ 0x67a 0x684 _ s3 hC20.1 hC20.2.1 hC20.2.2 hs3pc hReady20
  obtain ⟨s4, hs4eq⟩ : ∃ x, x = { b3 with pc := 0x00000684#32 } := ⟨_, rfl⟩
  have hsp20 : execOpsPure [.sw .x10 .x2 0x6c#32, .fifoPush 2 .x6, .fifoPush 2 .x5,
      .fifoPush 2 .x13, .addi .x10 .x2 0x24#32] s3 = b3 := by
    rw [hOps20, execOpsPure_append, ← hb1eq, execOpsPure_append, ← hb2eq, ← hb3eq]
  replace hB20 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x67a 5)) s3 s4 := by
    rw [hs4eq, ← hsp20]; exact hB20
  have hJ := sg_ctrl_step cid 20 (by decide) 0x684 (.jal .x1 0x222#32) 2 s4 rfl rfl
    (by rw [hs4eq]) trivial
  obtain ⟨s', hs'eq⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0x222#32) 2 s4 := ⟨_, rfl⟩
  replace hJ := hs'eq ▸ hJ
  have hs4R : ∀ r, r ≠ .x10 → s4.getR r = s3.getR r := fun r hr => by
    rw [hs4eq, getR_with_pc, hb3eq]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm hr), hb2.1 r]
  refine ⟨s', (((hB19.trans hBr).trans hMid).trans hB20).trans hJ,
    by rw [hs'eq]; dsimp only [execFastOp]; rw [hs4eq]; dsimp only; decide,
    by rw [hs'eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
      hs4eq]; dsimp only; decide,
    by rw [hs'eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
       hs4R .x2 (by decide), hs3_2],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
       hs4R .x26 (by decide), hs3R .x26 (by decide), hs1R .x26 (by decide) (by decide) (by decide),
         hx26],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
       hs4R .x6 (by decide), hs3_6],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
       hs4R .x8 (by decide), hs3R .x8 (by decide), hs1R .x8 (by decide) (by decide) (by decide)],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
       hs4R .x9 (by decide), hs3R .x9 (by decide), hs1R .x9 (by decide) (by decide) (by decide)],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
       hs4eq, getR_with_pc, hb3eq]; dsimp only [execOpsPure, execOpPure]
       rw [getR_setR_same _ _ _ (by decide), hb2.1 .x2, hs3_2]
       exact bv32_ptr_add 972 9 (by decide),
    by rw [hs'eq]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, hs4eq, mem_with_pc, hb3eq]
       dsimp only [execOpsPure, execOpPure]; rw [mem_setR, hb2.2.1, hb1.2.1],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hs4eq, f0_with_pc, hb3eq]
       dsimp only [execOpsPure, execOpPure]; rw [f0_setR, hb2.2.2.1],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hs4eq, f1_with_pc, hb3eq]
       dsimp only [execOpsPure, execOpPure]; rw [f1_setR, hb2.2.2.2.1],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hs4eq, f2_with_pc, hb3eq]
       dsimp only [execOpsPure, execOpPure]; rw [f2_setR, hb2.2.2.2.2.1],
    by rw [hs'eq]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hs4eq, f3_with_pc, hb3eq]
       dsimp only [execOpsPure, execOpPure]; rw [f3_setR, hb2.2.2.2.2.2]⟩

private theorem sg_round_pop_branch (cid : CoreId) (s : FastState) (i lim : Nat)
    (q r : BitVec 32) (hi : i < 20) (hpc : s.pc = 0x0000068a#32)
    (hsp : s.getR .x2 = BitVec.ofNat 32 (4 * 972))
    (hx26 : s.getR .x26 = BitVec.ofNat 32 (19 - i))
    (hf2 : s.f2.entries = [BitVec.ofNat 32 lim, q, r]) :
    ∃ s', Core1Pure cid
        (fastBlockPcs (decodeRangeTree core1Tree 0x68a 3) ++ [0x00000690#32]) s s' ∧
      s'.pc = (if i < 19 then 0x00000694#32 else 0x000006b0#32) ∧
      s'.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
      s'.getR .x26 = BitVec.ofNat 32 (19 - i) ∧
      s'.getR .x6 = BitVec.ofNat 32 lim ∧
      s'.getR .x8 = q ∧ s'.getR .x9 = r ∧
      s'.mem = s.mem ∧ s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2.entries = [] ∧ s'.f3 = s.f3 := by
  have hC21 := cert_sg_blk 21 (by decide) _ _ _ _ rfl
  obtain ⟨p1, hp1eq⟩ : ∃ x, x = execOpsPure [.fifoPop .x6 2] s := ⟨_, rfl⟩
  obtain ⟨p2, hp2eq⟩ : ∃ x, x = execOpsPure [.fifoPop .x8 2] p1 := ⟨_, rfl⟩
  obtain ⟨p3, hp3eq⟩ : ∃ x, x = execOpsPure [.fifoPop .x9 2] p2 := ⟨_, rfl⟩
  have hOps21 : ([.fifoPop .x6 2, .fifoPop .x8 2, .fifoPop .x9 2] : List FastOp) =
      [.fifoPop .x6 2] ++ ([.fifoPop .x8 2] ++ [.fifoPop .x9 2]) := rfl
  have hp1 : p1.getR .x6 = BitVec.ofNat 32 lim ∧ (∀ rg, rg ≠ .x6 → p1.getR rg = s.getR rg) ∧
      p1.mem = s.mem ∧ p1.f0 = s.f0 ∧ p1.f1 = s.f1 ∧ p1.f2.entries = [q, r] ∧ p1.f3 = s.f3 := by
    rw [hp1eq]
    dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, fun rg hrg => by rw [getR_setR_ne _ _ _ _ (Ne.symm hrg), getR_setFifo],
      by rw [mem_setR, mem_setFifo], by rw [f0_setR, f0_setFifo_2],
      by rw [f1_setR, f1_setFifo_2], ?_, by rw [f3_setR, f3_setFifo_2]⟩
    · rw [getR_setR_same _ _ _ (by decide)]
      simp only [getFifo_2, BioFifo.pop, hf2]
    · simp only [f2_setR, f2_setFifo_2, getFifo_2, BioFifo.pop, hf2]
  have hp2 : p2.getR .x8 = q ∧ p2.getR .x6 = BitVec.ofNat 32 lim ∧
      (∀ rg, rg ≠ .x6 → rg ≠ .x8 → p2.getR rg = s.getR rg) ∧
      p2.mem = s.mem ∧ p2.f0 = s.f0 ∧ p2.f1 = s.f1 ∧ p2.f2.entries = [r] ∧ p2.f3 = s.f3 := by
    rw [hp2eq]
    dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, fun rg ha hb => by
        rw [getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setFifo, hp1.2.1 rg ha],
      by rw [mem_setR, mem_setFifo, hp1.2.2.1], by rw [f0_setR, f0_setFifo_2, hp1.2.2.2.1],
      by rw [f1_setR, f1_setFifo_2, hp1.2.2.2.2.1], ?_,
      by rw [f3_setR, f3_setFifo_2, hp1.2.2.2.2.2.2]⟩
    · rw [getR_setR_same _ _ _ (by decide)]
      simp only [getFifo_2, BioFifo.pop, hp1.2.2.2.2.2.1]
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_setFifo, hp1.1]
    · simp only [f2_setR, f2_setFifo_2, getFifo_2, BioFifo.pop, hp1.2.2.2.2.2.1]
  have hReady21 : opsReady ed25519_1core.imageBytes
      [.fifoPop .x6 2, .fifoPop .x8 2, .fifoPop .x9 2] s := by
    rw [hOps21, opsReady_append, ← hp1eq, opsReady_append, ← hp2eq]
    refine ⟨?_, ?_, ?_⟩
    · simp only [opsReady, fastOpReady, getFifo_2, BioFifo.readable, hf2]; exact ⟨rfl, trivial⟩
    · simp only [opsReady, fastOpReady, getFifo_2, BioFifo.readable, hp1.2.2.2.2.2.1]
      exact ⟨rfl, trivial⟩
    · simp only [opsReady, fastOpReady, getFifo_2, BioFifo.readable, hp2.2.2.2.2.2.2.1]
      exact ⟨rfl, trivial⟩
  have hB21 := Core1Pure.of_straight cid _ 0x68a 0x690 _ s hC21.1 hC21.2.1 hC21.2.2 hpc hReady21
  obtain ⟨s1, hs1eq⟩ : ∃ x, x = { p3 with pc := 0x00000690#32 } := ⟨_, rfl⟩
  have hsp21 : execOpsPure [.fifoPop .x6 2, .fifoPop .x8 2, .fifoPop .x9 2] s = p3 := by
    rw [hOps21, execOpsPure_append, ← hp1eq, execOpsPure_append, ← hp2eq, ← hp3eq]
  replace hB21 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x68a 3)) s s1 := by
    rw [hs1eq, ← hsp21]
    exact hB21
  have hs1R : ∀ rg, rg ≠ .x6 → rg ≠ .x8 → rg ≠ .x9 → s1.getR rg = s.getR rg := fun rg ha hb hc => by
    rw [hs1eq, getR_with_pc, hp3eq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm hc), getR_setFifo, hp2.2.2.1 rg ha hb]
  have hs1_26 : s1.getR .x26 = BitVec.ofNat 32 (19 - i) :=
    (hs1R .x26 (by decide) (by decide) (by decide)).trans hx26
  have hBr := sg_ctrl_step cid 23 (by decide) 0x690 (.beq .x26 .x0 0x20#32) 4 s1 rfl rfl
    (by rw [hs1eq]) trivial
  obtain ⟨s', hs'eq⟩ : ∃ x, x = execFastOp cid {} (.beq .x26 .x0 0x20#32) 4 s1 := ⟨_, rfl⟩
  replace hBr := hs'eq ▸ hBr
  have hs'pc : s'.pc = (if i < 19 then 0x00000694#32 else 0x000006b0#32) := by
    rw [hs'eq]
    dsimp only [execFastOp]
    rw [hs1_26, core1_getR_x0, hs1eq]
    by_cases hlt : i < 19
    · have hne : (BitVec.ofNat 32 (19 - i) == 0#32) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 19 - i < 2 ^ 32)] at this
        omega
      simp only [hlt, hne, ↓reduceIte]
      decide
    · have heq : (BitVec.ofNat 32 (19 - i) == 0#32) = true := by
        rw [show 19 - i = 0 by omega]
        rfl
      simp only [hlt, heq, ↓reduceIte]
      decide
  have hs'R : ∀ rg, s'.getR rg = s1.getR rg := fun rg => by
    rw [hs'eq]; rfl
  have hs'm : s'.mem = s1.mem := by rw [hs'eq]; rfl
  have hs'f : s'.f0 = s1.f0 ∧ s'.f1 = s1.f1 ∧ s'.f2 = s1.f2 ∧ s'.f3 = s1.f3 := by
    rw [hs'eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨s', hB21.trans hBr, hs'pc,
    (hs'R .x2).trans ((hs1R .x2 (by decide) (by decide) (by decide)).trans hsp),
    (hs'R .x26).trans hs1_26,
    by rw [hs'R, hs1eq, getR_with_pc, hp3eq]
       dsimp only [execOpsPure, execOpPure]
       rw [getR_setR_ne _ _ _ _ (by decide), getR_setFifo, hp2.2.1],
    by rw [hs'R, hs1eq, getR_with_pc, hp3eq]
       dsimp only [execOpsPure, execOpPure]
       rw [getR_setR_ne _ _ _ _ (by decide), getR_setFifo, hp2.1],
    by rw [hs'R, hs1eq, getR_with_pc, hp3eq]
       dsimp only [execOpsPure, execOpPure]
       rw [getR_setR_same _ _ _ (by decide)]
       simp only [getFifo_2, BioFifo.pop, hp2.2.2.2.2.2.2.1],
    by rw [hs'm, hs1eq, mem_with_pc, hp3eq]
       dsimp only [execOpsPure, execOpPure]; rw [mem_setR, mem_setFifo, hp2.2.2.2.1],
    by rw [hs'f.1, hs1eq, f0_with_pc, hp3eq]
       dsimp only [execOpsPure, execOpPure]; rw [f0_setR, f0_setFifo_2, hp2.2.2.2.2.1],
    by rw [hs'f.2.1, hs1eq, f1_with_pc, hp3eq]
       dsimp only [execOpsPure, execOpPure]; rw [f1_setR, f1_setFifo_2, hp2.2.2.2.2.2.1],
    by rw [hs'f.2.2.1, hs1eq, f2_with_pc, hp3eq]
       dsimp only [execOpsPure, execOpPure]
       simp only [f2_setR, f2_setFifo_2, getFifo_2, BioFifo.pop, hp2.2.2.2.2.2.2.1],
    by rw [hs'f.2.2.2, hs1eq, f3_with_pc, hp3eq]
       dsimp only [execOpsPure, execOpPure]; rw [f3_setR, f3_setFifo_2, hp2.2.2.2.2.2.2.2]⟩

private theorem sg_round_second_half_upd (cid : CoreId) (s : FastState) (lim : Nat)
    (q r : Int) (hlimLo : 2 ≤ lim) (hlimHi : lim ≤ 8)
    (hqr : iabs q + iabs r ≤ 2 ^ 30)
    (houtG :
      iabs ((q * memSignedVal s 990 (lim + 1) + r * memSignedVal s 972 (lim + 1)) / 2 ^ 30) <
        2 ^ (32 * (lim + 1) - 1))
    (hdB : memVal8 s 1000 < 7 * 2 ^ 253) (heB : memVal8 s 1008 < 7 * 2 ^ 253)
    (hpc : s.pc = 0x00000694#32)
    (hsp : s.getR .x2 = BitVec.ofNat 32 (4 * 972))
    (hx6 : s.getR .x6 = BitVec.ofNat 32 lim)
    (hx8 : s.getR .x8 = BitVec.ofInt 32 q) (hx9 : s.getR .x9 = BitVec.ofInt 32 r)
    (hf2 : s.f2.entries = []) :
    ∃ s6, Core1Pure cid
        (fastBlockPcs (decodeRangeTree core1Tree 0x694 2) ++ [0x00000698#32] ++
         sgUpdateFgPcs lim ++ [0x0000069a#32, 0x0000069c#32] ++ sgUpdateDePcs) s s6 ∧
      s6.pc = 0x0000069e#32 ∧
      s6.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
      s6.getR .x26 = s.getR .x26 ∧
      memSignedVal s6 972 (lim + 1) =
        (q * memSignedVal s 990 (lim + 1) + r * memSignedVal s 972 (lim + 1)) / 2 ^ 30 ∧
      (memVal8 s6 1008 : Int) % p25519 =
        (q * (memVal8 s 1000 : Int) + r * (memVal8 s 1008 : Int)) % p25519 ∧
      memVal8 s6 1008 < 7 * 2 ^ 253 ∧
      (∀ a : BitVec 10,
        (a.toNat < 972 ∨ 972 + (lim + 1) ≤ a.toNat) →
        (a.toNat < 1008 ∨ 1016 ≤ a.toNat) → s6.mem a = s.mem a) ∧
      s6.f0 = s.f0 ∧ s6.f1 = s.f1 ∧
      s6.f2.entries = [BitVec.ofNat 32 lim] ∧ s6.f3 = s.f3 := by
  have hC22 := cert_sg_blk 22 (by decide) _ _ _ _ rfl
  have hReady22 : opsReady ed25519_1core.imageBytes [.fifoPush 2 .x6, .add .x10 .x0 .x2] s := by
    simp only [opsReady, fastOpReady, getFifo_2, BioFifo.writable, bioFifoDepth, hf2]
    decide
  have hB22 := Core1Pure.of_straight cid _ 0x694 0x698 _ s hC22.1 hC22.2.1 hC22.2.2 hpc hReady22
  obtain ⟨s1a, hs1aeq⟩ : ∃ x, x = execOpsPure [.fifoPush 2 .x6, .add .x10 .x0 .x2] s := ⟨_, rfl⟩
  obtain ⟨s1, hs1eq⟩ : ∃ x, x = { s1a with pc := 0x00000698#32 } := ⟨_, rfl⟩
  replace hB22 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x694 2)) s s1 := by
    rw [hs1eq, hs1aeq]; exact hB22
  have hJfg := sg_ctrl_step cid 24 (by decide) 0x698 (.jal .x1 0x20e#32) 2 s1 rfl rfl
    (by rw [hs1eq]) trivial
  obtain ⟨s2, hs2eq⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0x20e#32) 2 s1 := ⟨_, rfl⟩
  replace hJfg := hs2eq ▸ hJfg
  have hs2R : ∀ rg, rg ≠ .x1 → rg ≠ .x10 → s2.getR rg = s.getR rg := fun rg ha hb => by
    rw [hs2eq]; dsimp only [execFastOp]
    rw [getR_with_pc, getR_setR_ne _ _ _ _ (Ne.symm ha), hs1eq, getR_with_pc, hs1aeq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setFifo]
  have hs2m : s2.mem = s.mem := by
    rw [hs2eq]; dsimp only [execFastOp]
    rw [mem_with_pc, mem_setR, hs1eq, mem_with_pc, hs1aeq]
    dsimp only [execOpsPure, execOpPure]; rw [mem_setR, mem_setFifo]
  have hs2f2 : s2.f2.entries = [BitVec.ofNat 32 lim] := by
    rw [hs2eq]; dsimp only [execFastOp]
    rw [f2_with_pc, f2_setR, hs1eq, f2_with_pc, hs1aeq]
    dsimp only [execOpsPure, execOpPure]
    simp only [f2_setR, f2_setFifo_2, getFifo_2, BioFifo.push, BioFifo.writable, bioFifoDepth,
      hf2, hx6]
    rfl
  have hs2F : memSignedVal s2 990 (lim + 1) = memSignedVal s 990 (lim + 1) :=
    memSignedVal_congr (fun _ _ => congrFun hs2m _)
  have hs2G : memSignedVal s2 972 (lim + 1) = memSignedVal s 972 (lim + 1) :=
    memSignedVal_congr (fun _ _ => congrFun hs2m _)
  have ⟨s3, hFg, h3pc, h3g, h3Fm, h3sp, h3x8, h3x9, h3x26, h3f0, h3f1, h3f2, h3f3⟩ :=
    core1_sg_update_fg_spec cid s2 972 lim q r 0x0000069a#32 (Or.inl rfl) hlimLo hlimHi hqr
      (by rw [hs2F, hs2G]; exact houtG) (by decide)
      (by rw [hs2eq]; dsimp only [execFastOp]; rw [hs1eq]; dsimp only; decide)
      (by rw [hs2eq]; dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_same _ _ _ (by decide), hs1eq]; dsimp only; decide)
      ((hs2R .x2 (by decide) (by decide)).trans hsp)
      (by rw [hs2eq]; dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs1eq, getR_with_pc, hs1aeq]
          dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_same _ _ _ (by decide), getR_setFifo, getR_setFifo, core1_getR_x0,
            BitVec.zero_add, hsp])
      ((hs2R .x6 (by decide) (by decide)).trans hx6)
      ((hs2R .x8 (by decide) (by decide)).trans hx8)
      ((hs2R .x9 (by decide) (by decide)).trans hx9)
  rw [hs2F, hs2G] at h3g
  have hA144 := sg_ctrl_step cid 25 (by decide) 0x69a (.addi .x10 .x2 0x90#32) 2 s3 rfl rfl h3pc
    trivial
  obtain ⟨s4, hs4eq⟩ : ∃ x, x = execFastOp cid {} (.addi .x10 .x2 0x90#32) 2 s3 := ⟨_, rfl⟩
  replace hA144 := hs4eq ▸ hA144
  have hJde := sg_ctrl_step cid 26 (by decide) 0x69c (.jal .x1 0x10a#32) 2 s4 rfl rfl
    (by rw [hs4eq]; dsimp only [execFastOp]; rw [h3pc]; decide) trivial
  obtain ⟨s5, hs5eq⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0x10a#32) 2 s4 := ⟨_, rfl⟩
  replace hJde := hs5eq ▸ hJde
  have hs5m : s5.mem = s3.mem := by
    rw [hs5eq]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, hs4eq]
    dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have hs5_d : memVal8 s5 1000 = memVal8 s 1000 := by
    apply memVal8_eq_of_memSlice8
    simp only [memSlice8, hs5m]
    repeat (rw [h3Fm _ (by simp only [BitVec.toNat_ofNat]; omega), hs2m])
  have hs5_e : memVal8 s5 1008 = memVal8 s 1008 := by
    apply memVal8_eq_of_memSlice8
    simp only [memSlice8, hs5m]
    repeat (rw [h3Fm _ (by simp only [BitVec.toNat_ofNat]; omega), hs2m])
  have ⟨s6, hDe, h6pc, h6eMod, h6eB, h6Fm, h6sp, _, _, h6x26, h6f0, h6f1, h6f2, h6f3⟩ :=
    core1_sg_update_de_spec cid s5 1008 q r 0x0000069e#32 (Or.inl rfl) hqr
      (by rw [hs5_d]; exact hdB) (by rw [hs5_e]; exact heB) (by decide)
      (by rw [hs5eq]; dsimp only [execFastOp]; rw [hs4eq]; dsimp only [execFastOp]; rw [h3pc]
          decide)
      (by rw [hs5eq]; dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_same _ _ _ (by decide), hs4eq]
          dsimp only [execFastOp]; rw [h3pc]; decide)
      (by rw [hs5eq]; dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs4eq]
          dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), h3sp])
      (by rw [hs5eq]; dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs4eq]
          dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide), h3sp]
          exact bv32_ptr_add 972 36 (by decide))
      (by rw [hs5eq]; dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs4eq]
          dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), h3x8])
      (by rw [hs5eq]; dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs4eq]
          dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), h3x9])
  rw [hs5_d, hs5_e] at h6eMod
  have hPcs1 :
      ((((fastBlockPcs (decodeRangeTree core1Tree 0x694 2) ++ [0x00000698#32]) ++
        sgUpdateFgPcs lim) ++ [0x0000069a#32]) ++ [0x0000069c#32]) ++ sgUpdateDePcs =
      fastBlockPcs (decodeRangeTree core1Tree 0x694 2) ++ [0x00000698#32] ++
        sgUpdateFgPcs lim ++ [0x0000069a#32, 0x0000069c#32] ++ sgUpdateDePcs := by
    simp only [List.append_assoc, List.singleton_append]
  have h6G : memSignedVal s6 972 (lim + 1) = memSignedVal s3 972 (lim + 1) :=
    memSignedVal_congr fun k hk => by
      rw [h6Fm _ (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 972 + k < 1024)]
                     omega), hs5m]
  refine ⟨s6, hPcs1 ▸ ((((hB22.trans hJfg).trans hFg).trans hA144).trans hJde).trans hDe,
    h6pc, h6sp, ?_, h6G.trans h3g, h6eMod, h6eB,
    fun a hG hE => by rw [h6Fm a hE, hs5m, h3Fm a hG, hs2m], ?_, ?_, ?_, ?_⟩
  · rw [h6x26, hs5eq]; dsimp only [execFastOp]
    rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs4eq]; dsimp only [execFastOp]
    rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), h3x26]
    exact hs2R .x26 (by decide) (by decide)
  · rw [h6f0, hs5eq]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hs4eq]
    dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, h3f0, hs2eq]; dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, hs1eq, f0_with_pc, hs1aeq]; dsimp only [execOpsPure, execOpPure]
    rw [f0_setR, f0_setFifo_2]
  · rw [h6f1, hs5eq]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hs4eq]
    dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, h3f1, hs2eq]; dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, hs1eq, f1_with_pc, hs1aeq]; dsimp only [execOpsPure, execOpPure]
    rw [f1_setR, f1_setFifo_2]
  · rw [h6f2, hs5eq]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hs4eq]
    dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, h3f2, hs2f2]
  · rw [h6f3, hs5eq]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hs4eq]
    dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, h3f3, hs2eq]; dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, hs1eq, f3_with_pc, hs1aeq]; dsimp only [execOpsPure, execOpPure]
    rw [f3_setR, f3_setFifo_2]

private theorem sg_round_second_half_copy_w (cid : CoreId) (s6 : FastState) (lim : Nat)
    (hlimLo : 2 ≤ lim) (hlimHi : lim ≤ 8)
    (h6pc : s6.pc = 0x0000069e#32)
    (h6sp : s6.getR .x2 = BitVec.ofNat 32 (4 * 972))
    (h6f2e : s6.f2.entries = [BitVec.ofNat 32 lim]) :
    ∃ s9, Core1Pure cid
        (fastBlockPcs (decodeRangeTree core1Tree 0x69e 4) ++ [0x000006a6#32] ++
         copyWPcs (lim + 1)) s6 s9 ∧
      s9.pc = 0x000006a8#32 ∧
      s9.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
      s9.getR .x26 = s6.getR .x26 ∧
      (∀ k, k < lim + 1 →
        s9.mem (BitVec.ofNat 10 (990 + k)) = s6.mem (BitVec.ofNat 10 (981 + k))) ∧
      (∀ a : BitVec 10, a.toNat < 990 ∨ 990 + (lim + 1) ≤ a.toNat → s9.mem a = s6.mem a) ∧
      s9.f0 = s6.f0 ∧ s9.f1 = s6.f1 ∧ s9.f2.entries = [] ∧ s9.f3 = s6.f3 := by
  have hC23 := cert_sg_blk 23 (by decide) _ _ _ _ rfl
  obtain ⟨c1, hc1eq⟩ : ∃ x, x = execOpsPure [.addi .x10 .x2 0x24#32, .addi .x11 .x2 0x48#32] s6 :=
    ⟨_, rfl⟩
  obtain ⟨c2, hc2eq⟩ : ∃ x, x = execOpsPure [.fifoPop .x12 2, .addi .x12 .x12 1#32] c1 := ⟨_, rfl⟩
  have hOps23 : ([.addi .x10 .x2 0x24#32, .addi .x11 .x2 0x48#32, .fifoPop .x12 2,
      .addi .x12 .x12 1#32] : List FastOp) =
      [.addi .x10 .x2 0x24#32, .addi .x11 .x2 0x48#32] ++ [.fifoPop .x12 2, .addi .x12 .x12 1#32] :=
    rfl
  have hc1f2 : c1.f2.entries = [BitVec.ofNat 32 lim] := by
    rw [hc1eq]; dsimp only [execOpsPure, execOpPure]; rw [f2_setR, f2_setR, h6f2e]
  have hReady23 : opsReady ed25519_1core.imageBytes
      [.addi .x10 .x2 0x24#32, .addi .x11 .x2 0x48#32, .fifoPop .x12 2,
       .addi .x12 .x12 1#32] s6 := by
    rw [hOps23, opsReady_append, ← hc1eq]
    refine ⟨opsReady_of_alu _ _ _ rfl, ?_⟩
    simp only [opsReady, fastOpReady, getFifo_2, BioFifo.readable, hc1f2]
    exact ⟨rfl, trivial, trivial⟩
  have hB23 := Core1Pure.of_straight cid _ 0x69e 0x6a6 _ s6 hC23.1 hC23.2.1 hC23.2.2 h6pc hReady23
  obtain ⟨s7, hs7eq⟩ : ∃ x, x = { c2 with pc := 0x000006a6#32 } := ⟨_, rfl⟩
  have hsp23 : execOpsPure [.addi .x10 .x2 0x24#32, .addi .x11 .x2 0x48#32, .fifoPop .x12 2,
      .addi .x12 .x12 1#32] s6 = c2 := by
    rw [hOps23, execOpsPure_append, ← hc1eq, ← hc2eq]
  replace hB23 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x69e 4)) s6 s7 := by
    rw [hs7eq, ← hsp23]; exact hB23
  have hJcw := sg_ctrl_step cid 27 (by decide) 0x6a6 (.jal .x1 0x188#32) 2 s7 rfl rfl
    (by rw [hs7eq]) trivial
  obtain ⟨s8, hs8eq⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0x188#32) 2 s7 := ⟨_, rfl⟩
  replace hJcw := hs8eq ▸ hJcw
  have hs8R : ∀ rg, rg ≠ .x1 → rg ≠ .x10 → rg ≠ .x11 → rg ≠ .x12 → s8.getR rg = s6.getR rg :=
    fun rg h1 h10 h11 h12 => by
      rw [hs8eq]; dsimp only [execFastOp]
      rw [getR_with_pc, getR_setR_ne _ _ _ _ (Ne.symm h1), hs7eq, getR_with_pc, hc2eq]
      dsimp only [execOpsPure, execOpPure]
      rw [getR_setR_ne _ _ _ _ (Ne.symm h12), getR_setR_ne _ _ _ _ (Ne.symm h12), getR_setFifo,
        hc1eq]
      dsimp only [execOpsPure, execOpPure]
      rw [getR_setR_ne _ _ _ _ (Ne.symm h11), getR_setR_ne _ _ _ _ (Ne.symm h10)]
  have hs8m : s8.mem = s6.mem := by
    rw [hs8eq]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, hs7eq, mem_with_pc, hc2eq]
    dsimp only [execOpsPure, execOpPure]; rw [mem_setR, mem_setR, mem_setFifo, hc1eq]
    dsimp only [execOpsPure, execOpPure]; rw [mem_setR, mem_setR]
  have hs8f2 : s8.f2.entries = [] := by
    rw [hs8eq]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hs7eq, f2_with_pc, hc2eq]
    dsimp only [execOpsPure, execOpPure]
    simp only [f2_setR, f2_setFifo_2, getFifo_2, BioFifo.pop, hc1f2]
  have ⟨s9, hCw, h9pc, h9cp, h9Fm, h9sp, _, h9x26, _, h9f0, h9f1, h9f2, h9f3⟩ :=
    core1_copy_w_spec cid s8 981 990 (lim + 1) 0x000006a8#32 (by omega) (by omega) (by decide)
      (by omega) (Or.inl (by omega))
      (by rw [hs8eq]; dsimp only [execFastOp]; rw [hs7eq]; dsimp only; decide)
      (by rw [hs8eq]; dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs7eq, getR_with_pc, hc2eq]
          dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), getR_setFifo,
            hc1eq]
          dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide), h6sp]
          exact bv32_ptr_add 972 9 (by decide))
      (by rw [hs8eq]; dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs7eq, getR_with_pc, hc2eq]
          dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), getR_setFifo,
            hc1eq]
          dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), h6sp]
          exact bv32_ptr_add 972 18 (by decide))
      (by rw [hs8eq]; dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs7eq, getR_with_pc, hc2eq]
          dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_same _ _ _ (by decide), getR_setR_same _ _ _ (by decide)]
          simp only [getFifo_2, BioFifo.pop, hc1f2]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by rw [hs8eq]; dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_same _ _ _ (by decide), hs7eq]; dsimp only; decide)
      (by decide)
  refine ⟨s9, (List.append_assoc _ _ _).symm ▸ (hB23.trans hJcw).trans hCw, h9pc,
    h9sp.trans ((hs8R .x2 (by decide) (by decide) (by decide) (by decide)).trans h6sp),
    h9x26.trans (hs8R .x26 (by decide) (by decide) (by decide) (by decide)),
    fun k hk => by rw [h9cp k hk, hs8m],
    fun a ha => by rw [h9Fm a ha, hs8m], ?_, ?_, by rw [h9f2, hs8f2], ?_⟩
  · rw [h9f0, hs8eq]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hs7eq, f0_with_pc, hc2eq]
    dsimp only [execOpsPure, execOpPure]; rw [f0_setR, f0_setR, f0_setFifo_2, hc1eq]
    dsimp only [execOpsPure, execOpPure]; rw [f0_setR, f0_setR]
  · rw [h9f1, hs8eq]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hs7eq, f1_with_pc, hc2eq]
    dsimp only [execOpsPure, execOpPure]; rw [f1_setR, f1_setR, f1_setFifo_2, hc1eq]
    dsimp only [execOpsPure, execOpPure]; rw [f1_setR, f1_setR]
  · rw [h9f3, hs8eq]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hs7eq, f3_with_pc, hc2eq]
    dsimp only [execOpsPure, execOpPure]; rw [f3_setR, f3_setR, f3_setFifo_2, hc1eq]
    dsimp only [execOpsPure, execOpPure]; rw [f3_setR, f3_setR]

private theorem sg_round_second_half_copy_w8 (cid : CoreId) (s9 : FastState)
    (h9pc : s9.pc = 0x000006a8#32)
    (h9sp : s9.getR .x2 = BitVec.ofNat 32 (4 * 972)) :
    ∃ s', Core1Pure cid
        (fastBlockPcs (decodeRangeTree core1Tree 0x6a8 2) ++
         [0x000006ac#32] ++ copyW8Pcs ++ [0x000006ae#32]) s9 s' ∧
      s'.pc = 0x00000658#32 ∧
      s'.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
      s'.getR .x26 = s9.getR .x26 ∧
      memSlice8 s' 1000 = memSlice8 s9 1016 ∧
      (∀ a : BitVec 10, a.toNat < 1000 ∨ 1008 ≤ a.toNat → s'.mem a = s9.mem a) ∧
      s'.f0 = s9.f0 ∧ s'.f1 = s9.f1 ∧ s'.f2 = s9.f2 ∧ s'.f3 = s9.f3 := by
  have hC24 := cert_sg_blk 24 (by decide) _ _ _ _ rfl
  have hB24 := Core1Pure.of_straight cid _ 0x6a8 0x6ac _ s9 hC24.1 hC24.2.1 hC24.2.2 h9pc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨s10a, hs10aeq⟩ : ∃ x,
    x = execOpsPure [.addi .x10 .x2 0xb0#32, .addi .x11 .x2 0x70#32] s9 :=
    ⟨_, rfl⟩
  obtain ⟨s10, hs10eq⟩ : ∃ x, x = { s10a with pc := 0x000006ac#32 } := ⟨_, rfl⟩
  replace hB24 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x6a8 2)) s9 s10 := by
    rw [hs10eq, hs10aeq]; exact hB24
  have hJcw8 := sg_ctrl_step cid 28 (by decide) 0x6ac (.jal .x1 0x180#32) 2 s10 rfl rfl
    (by rw [hs10eq]) trivial
  obtain ⟨s11, hs11eq⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0x180#32) 2 s10 := ⟨_, rfl⟩
  replace hJcw8 := hs11eq ▸ hJcw8
  have hs11m : s11.mem = s9.mem := by
    rw [hs11eq]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, hs10eq, mem_with_pc, hs10aeq]
    dsimp only [execOpsPure, execOpPure]; rw [mem_setR, mem_setR]
  have ⟨s12, hCw8, h12pc, h12cp, h12Fm, h12sp, _, h12x26, _, h12f0, h12f1, h12f2, h12f3⟩ :=
    core1_copy_w8_spec cid s11 1016 1000 0x000006ae#32 (by decide) (by decide) (by decide)
      (Or.inr (by decide))
      (by rw [hs11eq]; dsimp only [execFastOp]; rw [hs10eq]; dsimp only; decide)
      (by rw [hs11eq]; dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs10eq, getR_with_pc, hs10aeq]
          dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide), h9sp]
          exact bv32_ptr_add 972 44 (by decide))
      (by rw [hs11eq]; dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs10eq, getR_with_pc, hs10aeq]
          dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), h9sp]
          exact bv32_ptr_add 972 28 (by decide))
      (by rw [hs11eq]; dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_same _ _ _ (by decide), hs10eq]; dsimp only; decide)
      (by decide)
  have hJback := sg_ctrl_step cid 29 (by decide) 0x6ae (.jal .x0 0xffffffaa#32) 2 s12 rfl rfl h12pc
    trivial
  have hJbackEq : execFastOp cid {} (.jal .x0 0xffffffaa#32) 2 s12 =
      { s12 with pc := 0x00000658#32 } := by
    dsimp only [execFastOp, FastState.setR]
    rw [h12pc]; congr 1
  rw [hJbackEq] at hJback
  refine ⟨{ s12 with pc := 0x00000658#32 },
    hB24.trans (hJcw8.trans (hCw8.trans hJback)), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [getR_with_pc, h12sp, hs11eq]; dsimp only [execFastOp]
    rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs10eq, getR_with_pc, hs10aeq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), h9sp]
  · rw [getR_with_pc, h12x26, hs11eq]; dsimp only [execFastOp]
    rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs10eq, getR_with_pc, hs10aeq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide)]
  · simp only [memSlice8]; rw [← hs11m]; exact h12cp
  · intro a ha; exact (h12Fm a ha).trans (congrFun hs11m a)
  · rw [f0_with_pc, h12f0, hs11eq]; dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, hs10eq, f0_with_pc, hs10aeq]
    dsimp only [execOpsPure, execOpPure]; rw [f0_setR, f0_setR]
  · rw [f1_with_pc, h12f1, hs11eq]; dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, hs10eq, f1_with_pc, hs10aeq]
    dsimp only [execOpsPure, execOpPure]; rw [f1_setR, f1_setR]
  · rw [f2_with_pc, h12f2, hs11eq]; dsimp only [execFastOp]
    rw [f2_with_pc, f2_setR, hs10eq, f2_with_pc, hs10aeq]
    dsimp only [execOpsPure, execOpPure]; rw [f2_setR, f2_setR]
  · rw [f3_with_pc, h12f3, hs11eq]; dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, hs10eq, f3_with_pc, hs10aeq]
    dsimp only [execOpsPure, execOpPure]; rw [f3_setR, f3_setR]

private theorem sg_round_second_half_copy (cid : CoreId) (s6 : FastState) (lim : Nat)
    (hlimLo : 2 ≤ lim) (hlimHi : lim ≤ 8)
    (h6pc : s6.pc = 0x0000069e#32)
    (h6sp : s6.getR .x2 = BitVec.ofNat 32 (4 * 972))
    (h6f2e : s6.f2.entries = [BitVec.ofNat 32 lim]) :
    ∃ s', Core1Pure cid
        (fastBlockPcs (decodeRangeTree core1Tree 0x69e 4) ++ [0x000006a6#32] ++
         copyWPcs (lim + 1) ++ fastBlockPcs (decodeRangeTree core1Tree 0x6a8 2) ++
         [0x000006ac#32] ++ copyW8Pcs ++ [0x000006ae#32]) s6 s' ∧
      s'.pc = 0x00000658#32 ∧
      s'.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
      s'.getR .x26 = s6.getR .x26 ∧
      memSignedVal s' 990 (lim + 1) = memSignedVal s6 981 (lim + 1) ∧
      memVal8 s' 1000 = memVal8 s6 1016 ∧
      (∀ a : BitVec 10,
        (a.toNat < 990 ∨ 990 + (lim + 1) ≤ a.toNat) →
        (a.toNat < 1000 ∨ 1008 ≤ a.toNat) → s'.mem a = s6.mem a) ∧
      s'.f0 = s6.f0 ∧ s'.f1 = s6.f1 ∧ s'.f2.entries = [] ∧ s'.f3 = s6.f3 := by
  have ⟨s9, h1, h9pc, h9sp, h9x26, h9cp, h9Fm, h9f0, h9f1, h9f2, h9f3⟩ :=
    sg_round_second_half_copy_w cid s6 lim hlimLo hlimHi h6pc h6sp h6f2e
  have ⟨s', h2, hpc', hsp', hx26', hcp', hFm', hf0', hf1', hf2', hf3'⟩ :=
    sg_round_second_half_copy_w8 cid s9 h9pc h9sp
  have hPcs :
      (fastBlockPcs (decodeRangeTree core1Tree 0x69e 4) ++ [0x000006a6#32] ++
        copyWPcs (lim + 1)) ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x6a8 2) ++
        [0x000006ac#32] ++ copyW8Pcs ++ [0x000006ae#32]) =
      fastBlockPcs (decodeRangeTree core1Tree 0x69e 4) ++ [0x000006a6#32] ++
        copyWPcs (lim + 1) ++ fastBlockPcs (decodeRangeTree core1Tree 0x6a8 2) ++
        [0x000006ac#32] ++ copyW8Pcs ++ [0x000006ae#32] := by
    simp only [List.append_assoc]
  have hMemF : ∀ k < lim + 1,
      s'.mem (BitVec.ofNat 10 (990 + k)) = s6.mem (BitVec.ofNat 10 (981 + k)) := fun k hk => by
    rw [hFm' _ (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 990 + k < 1024)]
                   omega), h9cp k hk]
  have hMemD : memSlice8 s' 1000 = memSlice8 s6 1016 := by
    rw [hcp']; simp only [memSlice8]
    repeat (rw [h9Fm _ (by simp only [BitVec.toNat_ofNat]; omega)])
  refine ⟨s', hPcs ▸ h1.trans h2, hpc', hsp', hx26'.trans h9x26,
    memSignedVal_congr_base hMemF, memVal8_eq_of_memSlice8 _ _ _ _ hMemD,
    fun a hF hD => (hFm' a hD).trans (h9Fm a hF),
    hf0'.trans h9f0, hf1'.trans h9f1, by rw [hf2', h9f2], hf3'.trans h9f3⟩

private theorem sg_round_second_half (cid : CoreId) (s : FastState) (lim : Nat)
    (q r : Int) (hlimLo : 2 ≤ lim) (hlimHi : lim ≤ 8)
    (hqr : iabs q + iabs r ≤ 2 ^ 30)
    (houtG :
      iabs ((q * memSignedVal s 990 (lim + 1) + r * memSignedVal s 972 (lim + 1)) / 2 ^ 30) <
        2 ^ (32 * (lim + 1) - 1))
    (hdB : memVal8 s 1000 < 7 * 2 ^ 253) (heB : memVal8 s 1008 < 7 * 2 ^ 253)
    (hpc : s.pc = 0x00000694#32)
    (hsp : s.getR .x2 = BitVec.ofNat 32 (4 * 972))
    (hx6 : s.getR .x6 = BitVec.ofNat 32 lim)
    (hx8 : s.getR .x8 = BitVec.ofInt 32 q) (hx9 : s.getR .x9 = BitVec.ofInt 32 r)
    (hf2 : s.f2.entries = []) :
    ∃ s', Core1Pure cid
        (fastBlockPcs (decodeRangeTree core1Tree 0x694 2) ++ [0x00000698#32] ++
         sgUpdateFgPcs lim ++ [0x0000069a#32, 0x0000069c#32] ++ sgUpdateDePcs ++
         fastBlockPcs (decodeRangeTree core1Tree 0x69e 4) ++ [0x000006a6#32] ++
         copyWPcs (lim + 1) ++ fastBlockPcs (decodeRangeTree core1Tree 0x6a8 2) ++
         [0x000006ac#32] ++ copyW8Pcs ++ [0x000006ae#32]) s s' ∧
      s'.pc = 0x00000658#32 ∧
      s'.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
      s'.getR .x26 = s.getR .x26 ∧
      memSignedVal s' 972 (lim + 1) =
        (q * memSignedVal s 990 (lim + 1) + r * memSignedVal s 972 (lim + 1)) / 2 ^ 30 ∧
      memSignedVal s' 990 (lim + 1) = memSignedVal s 981 (lim + 1) ∧
      s'.mem (BitVec.ofNat 10 999) = s.mem (BitVec.ofNat 10 999) ∧
      memVal8 s' 1000 = memVal8 s 1016 ∧
      (memVal8 s' 1008 : Int) % p25519 =
        (q * (memVal8 s 1000 : Int) + r * (memVal8 s 1008 : Int)) % p25519 ∧
      memVal8 s' 1008 < 7 * 2 ^ 253 ∧
      (∀ a : BitVec 10, a.toNat < 972 → s'.mem a = s.mem a) ∧
      s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2.entries = [] ∧ s'.f3 = s.f3 := by
  have ⟨s6, h1, h6pc, h6sp, h6x26, h6g, h6eMod, h6eB, h6Fm, h6f0, h6f1, h6f2, h6f3⟩ :=
    sg_round_second_half_upd cid s lim q r hlimLo hlimHi hqr houtG hdB heB hpc hsp hx6 hx8 hx9 hf2
  have ⟨s', h2, hpc', hsp', hx26', hF', hD', hFm', hf0', hf1', hf2', hf3'⟩ :=
    sg_round_second_half_copy cid s6 lim hlimLo hlimHi h6pc h6sp h6f2
  have hPcs :
      (fastBlockPcs (decodeRangeTree core1Tree 0x694 2) ++ [0x00000698#32] ++
        sgUpdateFgPcs lim ++ [0x0000069a#32, 0x0000069c#32] ++ sgUpdateDePcs) ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x69e 4) ++ [0x000006a6#32] ++
        copyWPcs (lim + 1) ++ fastBlockPcs (decodeRangeTree core1Tree 0x6a8 2) ++
        [0x000006ac#32] ++ copyW8Pcs ++ [0x000006ae#32]) =
      fastBlockPcs (decodeRangeTree core1Tree 0x694 2) ++ [0x00000698#32] ++
        sgUpdateFgPcs lim ++ [0x0000069a#32, 0x0000069c#32] ++ sgUpdateDePcs ++
        fastBlockPcs (decodeRangeTree core1Tree 0x69e 4) ++ [0x000006a6#32] ++
        copyWPcs (lim + 1) ++ fastBlockPcs (decodeRangeTree core1Tree 0x6a8 2) ++
        [0x000006ac#32] ++ copyW8Pcs ++ [0x000006ae#32] := by
    simp only [List.append_assoc]
  have hG' : memSignedVal s' 972 (lim + 1) = memSignedVal s6 972 (lim + 1) :=
    memSignedVal_congr fun k hk =>
      hFm' _ (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 972 + k < 1024)]
                 omega)
             (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 972 + k < 1024)]
                 omega)
  have hF6 : memSignedVal s6 981 (lim + 1) = memSignedVal s 981 (lim + 1) :=
    memSignedVal_congr fun k hk =>
      h6Fm _ (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 981 + k < 1024)]
                 omega)
             (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 981 + k < 1024)]
                 omega)
  have hD6 : memSlice8 s6 1016 = memSlice8 s 1016 := by
    simp only [memSlice8]
    repeat (rw [h6Fm _ (by simp only [BitVec.toNat_ofNat]; omega) (by decide)])
  have hE' : memSlice8 s' 1008 = memSlice8 s6 1008 := by
    simp only [memSlice8]
    repeat (rw [hFm' _ (by simp only [BitVec.toNat_ofNat]; omega) (by decide)])
  refine ⟨s', hPcs ▸ h1.trans h2, hpc', hsp', hx26'.trans h6x26,
    hG'.trans h6g, hF'.trans hF6,
    by rw [hFm' _ (by simp only [BitVec.toNat_ofNat]; omega) (by decide),
           h6Fm _ (by simp only [BitVec.toNat_ofNat]; omega) (by decide)],
    hD'.trans (memVal8_eq_of_memSlice8 _ _ _ _ hD6),
    by rw [memVal8_eq_of_memSlice8 _ _ _ _ hE']; exact h6eMod,
    by rw [memVal8_eq_of_memSlice8 _ _ _ _ hE']; exact h6eB,
    fun a ha => (hFm' a (Or.inl (by omega)) (Or.inl (by omega))).trans
      (h6Fm a (Or.inl ha) (Or.inl (by omega))),
    hf0'.trans h6f0, hf1'.trans h6f1, hf2', hf3'.trans h6f3⟩

private theorem sg_loop_round (cid : CoreId) (hSG : SafeGcd590Assumptions)
    (fs0 s : FastState) (z i : Nat)
    (hzLt : z < p25519) (hz0 : z ≠ 0) (hi : i < 20) (hInv : SgLoopInv fs0 z i s) :
    if i < 19 then
      ∃ s', Core1Pure cid (sgRoundPcs i) s s' ∧ SgLoopInv fs0 z (i + 1) s'
    else
      ∀ d590 f590 g590 m590,
        divstep2Iter safeGcdSteps590 1 p25519 (z : Int) = (d590, f590, g590, m590) →
        ∃ s', Core1Pure cid (sgRoundPcs i) s s' ∧
          s'.pc = 0x000006b0#32 ∧
          s'.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
          (memVal8 s' 1016 : Int) % p25519 = (m590.v * (inv2_590 : Int)) % p25519 ∧
          memSignedVal s' 981 3 = (if f590 < 0 then -1 else 0) ∧
          (f590 = 1 ∨ f590 = -1) ∧
          (∀ a : BitVec 10, a.toNat < 972 → s'.mem a = fs0.mem a) ∧
          s'.f0 = fs0.f0 ∧ s'.f1 = fs0.f1 ∧ s'.f2.entries = [] ∧ s'.f3 = fs0.f3 := by
  have hzMod : z % p25519 = z := Nat.mod_eq_of_lt hzLt
  have hzModNe : z % p25519 ≠ 0 := by rw [hzMod]; exact hz0
  let n := if i < 19 then 30 else 20
  let s10' := 19 - i
  let lim := min (s10' / 2 + 2) 8
  have hlimLo : 2 ≤ lim := by dsimp only [lim]; omega
  have hlimHi : lim ≤ 8 := by dsimp only [lim]; omega
  rcases hItI : divstep2Iter (30 * i) 1 p25519 (z : Int) with ⟨di, fi, gi, mi⟩
  rcases hInv.inv di fi gi mi hItI with
    ⟨hpc, hsp, hx26, hdel, hF, hG, hDmod, hDb, hEmod, hEb, hLow, hf0, hf1, hf2, hf3⟩
  have hPrI := divstep2Iter_props (30 * i) 1 p25519 (z : Int) rfl (by decide)
  rw [hItI] at hPrI
  rcases hItS : divstep2Iter n di fi gi with ⟨dN, fN, gN, mS⟩
  have hPrS := divstep2Iter_props n di fi gi hPrI.1 hPrI.2.2.1
  rw [hItS] at hPrS
  have hInvS := divstep2_iter_invariant n di fi gi hPrI.2.2.1
  rw [hItS] at hInvS
  have hMatF : mS.u * fi + mS.v * gi = 2 ^ n * fN := by
    have h := congrArg Prod.fst hInvS.2.2; simpa [DivstepMat.apply] using h
  have hMatG : mS.q * fi + mS.r * gi = 2 ^ n * gN := by
    have h := congrArg Prod.snd hInvS.2.2; simpa [DivstepMat.apply] using h
  have hAdd := divstep2Iter_add (30 * i) n 1 p25519 (z : Int)
  rw [hItI] at hAdd; dsimp only at hAdd; rw [hItS] at hAdd; dsimp only at hAdd
  -- 1. Head + `divsteps_n`
  have ⟨sH, hHead, hHpc, hHra, hHsp, hHx26, hHx7, hHx10, hHx11, hHx12, hHm, hHf0, hHf1, hHf2,
    hHf3⟩ :=
    sg_round_head cid s i hi hpc hx26 hsp
  have hDelB : iabs di + 2 * (n : Int) < 2 ^ 30 := by
    have := hPrI.2.1
    have h1 : iabs 1 = 1 := rfl
    dsimp only [n]
    split <;> omega
  have hA1 : sH.getR .x11 = BitVec.ofInt 32 fi := by
    rw [hHx11, ← hF]
    exact (bv32_ofInt_memSignedVal s 990 (lim + 1) (by omega)).symm
  have hA2 : sH.getR .x12 = BitVec.ofInt 32 gi := by
    rw [hHx12, ← hG]
    exact (bv32_ofInt_memSignedVal s 972 (lim + 1) (by omega)).symm
  have hDiv := core1_divsteps_n_spec cid sH di fi gi n 0x0000066a#32
    (by dsimp only [n]; split <;> omega) (by dsimp only [n]; split <;> omega)
    hPrI.1 hPrI.2.2.1 hDelB (by decide) hHpc hHra (hHx10.trans hdel) hA1 hA2 hHx7
  rw [hItS] at hDiv
  rcases hDiv with ⟨sD, hDivExec, hDpc, hDx10, hDx8, hDx9, hDx5, hDx6, hDsp, hDx26,
    hDm, hDf0, hDf1, hDf2, hDf3⟩
  -- 2. `lim` calc + push `[lim, q, r]` + `jal sg_update_fg` (`f_new`)
  have ⟨sL, hLim, hLpc, hLra, hLsp, hLx26, hLx6, hLx8, hLx9, hLx10, hLm, hLf0, hLf1, hLf2, hLf3⟩ :=
    sg_round_lim_push cid sD i hi hDpc (hDsp.trans hHsp) (hDx26.trans hHx26)
      (by rw [hDf2, hHf2]; exact hf2)
  have hLmF : memSignedVal sL 990 (lim + 1) = fi :=
    (memSignedVal_congr fun k hk => by
      rw [hLm, core1_mem_writeMem_ite]
      have hne : BitVec.ofNat 10 (990 + k) ≠ BitVec.ofNat 10 999 := by
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 990 + k < 1024)] at this
        omega
      simp only [hne, ↓reduceIte, hDm, hHm]).trans hF
  have hLmG : memSignedVal sL 972 (lim + 1) = gi :=
    (memSignedVal_congr fun k hk => by
      rw [hLm, core1_mem_writeMem_ite]
      have hne : BitVec.ofNat 10 (972 + k) ≠ BitVec.ofNat 10 999 := by
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 972 + k < 1024)] at this
        omega
      simp only [hne, ↓reduceIte, hDm, hHm]).trans hG
  have huvB : iabs mS.u + iabs mS.v ≤ 2 ^ 30 := by
    have h1 := hPrS.2.2.2.2.2.1
    have h2 : (2 : Int) ^ n ≤ 2 ^ 30 := int_pow2_mono (by dsimp only [n]; split <;> omega)
    omega
  have hqrB : iabs mS.q + iabs mS.r ≤ 2 ^ 30 := by
    have h1 := hPrS.2.2.2.2.2.2
    have h2 : (2 : Int) ^ n ≤ 2 ^ 30 := int_pow2_mono (by dsimp only [n]; split <;> omega)
    omega
  have hFnewEq : (mS.u * fi + mS.v * gi) / 2 ^ 30 =
    if i < 19 then fN else (if fN < 0 then -1 else 0) := by
    by_cases hlt : i < 19
    · have hn30 : n = 30 := by simp [n, hlt]
      rw [hn30] at hMatF
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), hMatF, Int.mul_ediv_cancel_left _ (by decide)]
    · have hi19 : i = 19 := by omega
      have hn20 : n = 20 := by simp [n, hlt]
      rw [hn20] at hMatF
      have h590 : 30 * i + n = safeGcdSteps590 := by unfold safeGcdSteps590; omega
      rw [h590] at hAdd
      have hconv := hSG.converges z hzModNe dN fN gN (mS.mul mi) (by rw [hzMod]; exact hAdd)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), hMatF]
      rcases hconv.1 with hf1 | hf1 <;> rw [hf1] <;> decide
  have houtF : iabs ((mS.u * memSignedVal sL 990 (lim + 1) +
    mS.v * memSignedVal sL 972 (lim + 1)) / 2 ^ 30) <
      2 ^ (32 * (lim + 1) - 1) := by
    rw [hLmF, hLmG, hFnewEq]
    by_cases hlt : i < 19
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      obtain ⟨j, hj⟩ : ∃ j, j = i + 1 := ⟨_, rfl⟩
      have hBnd := divstep2_round_limb_bound hSG hzModNe j (by omega)
      have h30 : 30 * j = 30 * i + n := by simp [n, hlt]; omega
      rw [hzMod, h30, hAdd] at hBnd
      have hpow : (2 : Int) ^ (32 * (min ((19 - j) / 2 + 2) 8 + 1) - 1) ≤
          2 ^ (32 * (lim + 1) - 1) := int_pow2_mono (by dsimp only [lim, s10']; omega)
      exact Int.lt_of_lt_of_le hBnd.1 hpow
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      have hpow : (2 : Int) ^ (32 * (lim + 1) - 1) ≥ 2 ^ 95 := int_pow2_mono (by omega)
      have h1 : (2 : Int) < 2 ^ 95 := by decide
      split <;> unfold iabs <;> omega
  -- 3. `sg_update_fg` (`f_new` at `981`)
  have ⟨sF, hFgF, hFpc, hFval, hFFm, hFsp, hFx8, hFx9, hFx26, hFf0, hFf1, hFf2, hFf3⟩ :=
    core1_sg_update_fg_spec cid sL 981 lim mS.u mS.v 0x00000686#32 (Or.inr rfl) hlimLo hlimHi
      huvB houtF (by decide) hLpc hLra hLsp hLx10 hLx6 (hLx8.trans hDx8) (hLx9.trans hDx9)
  rw [hLmF, hLmG, hFnewEq] at hFval
  -- 4. `addi a0, sp, 176` (`0x686`) + `jal sg_update_de` (`0x688`) + `sg_update_de` (`d_new` at
  -- `1016`)
  have hA176 := sg_ctrl_step cid 21 (by decide) 0x686 (.addi .x10 .x2 0xb0#32) 2 sF rfl rfl hFpc
    trivial
  obtain ⟨sA1, hsA1eq⟩ : ∃ x, x = execFastOp cid {} (.addi .x10 .x2 0xb0#32) 2 sF := ⟨_, rfl⟩
  replace hA176 := hsA1eq ▸ hA176
  have hJde := sg_ctrl_step cid 22 (by decide) 0x688 (.jal .x1 0x11e#32) 2 sA1 rfl rfl
    (by rw [hsA1eq]; dsimp only [execFastOp]; rw [hFpc]; decide) trivial
  obtain ⟨sJ1, hsJ1eq⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0x11e#32) 2 sA1 := ⟨_, rfl⟩
  replace hJde := hsJ1eq ▸ hJde
  have hsJ1m : sJ1.mem = sF.mem := by
    rw [hsJ1eq]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, hsA1eq]
    dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have hsJ1_de : ∀ a : Nat, 1000 ≤ a → a < 1016 →
      sJ1.mem (BitVec.ofNat 10 a) = s.mem (BitVec.ofNat 10 a) := by
    intro a ha1 ha2
    rw [hsJ1m,
      hFFm _ (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 1024)]; omega),
      hLm, core1_mem_writeMem_ite]
    have hne : BitVec.ofNat 10 a ≠ BitVec.ofNat 10 999 := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 1024)] at this
      omega
    simp only [hne, ↓reduceIte, hDm, hHm]
  have hsJ1_d : memVal8 sJ1 1000 = memVal8 s 1000 := by
    apply memVal8_eq_of_memSlice8
    simp only [memSlice8]
    repeat rw [hsJ1_de _ (by decide) (by decide)]
  have hsJ1_e : memVal8 sJ1 1008 = memVal8 s 1008 := by
    apply memVal8_eq_of_memSlice8
    simp only [memSlice8]
    repeat rw [hsJ1_de _ (by decide) (by decide)]
  have ⟨sDe, hDeF, hDepc, hDeMod, hDeB, hDeFm, hDesp, _, _, hDex26, hDef0, hDef1, hDef2, hDef3⟩ :=
    core1_sg_update_de_spec cid sJ1 1016 mS.u mS.v 0x0000068a#32 (Or.inr rfl) huvB
      (by rw [hsJ1_d]; exact hDb) (by rw [hsJ1_e]; exact hEb) (by decide)
      (by rw [hsJ1eq]; dsimp only [execFastOp]; rw [hsA1eq]; dsimp only [execFastOp]; rw
        [hFpc]; decide)
      (by rw [hsJ1eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
            hsA1eq]; dsimp only [execFastOp]; rw [hFpc]; decide)
      (by rw [hsJ1eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
            hsA1eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
              hFsp])
      (by rw [hsJ1eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
            hsA1eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
              hFsp]
          exact bv32_ptr_add 972 44 (by decide))
      (by rw [hsJ1eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
            hsA1eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
              hFx8])
      (by rw [hsJ1eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
            hsA1eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
              hFx9])
  rw [hsJ1_d, hsJ1_e] at hDeMod
  have hModPair := divstep2Iter_mod_de p25519 mS.u mS.v mS.q mS.r (memVal8 s 1000) (memVal8 s 1008)
    mi (inv2_590 : Int) hDmod hEmod
  rw [hModPair.1] at hDeMod
  -- 5. Pop `[lim, q, r]` + `beqz s10, .Lsg_done`
  have hDef2e : sDe.f2.entries = [BitVec.ofNat 32 lim, BitVec.ofInt 32 mS.q,
    BitVec.ofInt 32 mS.r] := by
    rw [hDef2, hsJ1eq]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hsA1eq]
    dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hFf2, hLf2, hDx5, hDx6]
  have hDex26' : sDe.getR .x26 = BitVec.ofNat 32 (19 - i) := by
    rw [hDex26, hsJ1eq]
    dsimp only [execFastOp]
    rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
      hsA1eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hFx26,
        hLx26]
  have ⟨sP, hPop, hPpc, hPsp, hPx26, hPx6, hPx8, hPx9, hPm, hPf0, hPf1, hPf2, hPf3⟩ :=
    sg_round_pop_branch cid sDe i lim (BitVec.ofInt 32 mS.q) (BitVec.ofInt 32 mS.r) hi hDepc
      hDesp hDex26' hDef2e
  have hFirst :=
    ((((((hHead.trans hDivExec).trans hLim).trans hFgF).trans hA176).trans hJde).trans hDeF).trans
    hPop
  have hPf0' : sP.f0 = fs0.f0 := by
    rw [hPf0, hDef0, hsJ1eq]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hsA1eq]
    dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hFf0, hLf0, hDf0, hHf0, hf0]
  have hPf1' : sP.f1 = fs0.f1 := by
    rw [hPf1, hDef1, hsJ1eq]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hsA1eq]
    dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hFf1, hLf1, hDf1, hHf1, hf1]
  have hPf3' : sP.f3 = fs0.f3 := by
    rw [hPf3, hDef3, hsJ1eq]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hsA1eq]
    dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hFf3, hLf3, hDf3, hHf3, hf3]
  have hPLow : ∀ a : BitVec 10, a.toNat < 972 → sP.mem a = fs0.mem a := fun a ha => by
    rw [hPm, hDeFm a (by omega), hsJ1m, hFFm a (by omega), hLm, core1_mem_writeMem_ite]
    have hne : a ≠ BitVec.ofNat 10 999 := by
      intro heq; rw [heq, BitVec.toNat_ofNat] at ha; omega
    simp only [hne, ↓reduceIte, hDm, hHm, hLow a ha]
  have hPFnew : memSignedVal sP 981 (lim + 1) = if i < 19 then fN else (if fN < 0 then -1 else 0) :=
    (memSignedVal_congr fun k hk => by
      rw [hPm,
        hDeFm _ (by simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 981 + k < 1024)]; omega),
        hsJ1m]).trans hFval
  -- Branch on `i < 19` vs `i = 19`
  by_cases hlt : i < 19
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have h30 : 30 * (i + 1) = 30 * i + n := by simp [n, hlt]; omega
    have hPF : memSignedVal sP 990 (lim + 1) = fi :=
      (memSignedVal_congr fun k hk => by
        rw [hPm,
          hDeFm _ (by simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 990 + k < 1024)]; omega),
          hsJ1m,
            hFFm _ (by simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 990 + k < 1024)]; omega)]).trans hLmF
    have hPG : memSignedVal sP 972 (lim + 1) = gi :=
      (memSignedVal_congr fun k hk => by
        rw [hPm,
          hDeFm _ (by simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 972 + k < 1024)]; omega),
          hsJ1m,
            hFFm _ (by simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 972 + k < 1024)]; omega)]).trans hLmG
    have hGnewEq : (mS.q * fi + mS.r * gi) / 2 ^ 30 = gN := by
      have hn30 : n = 30 := by simp [n, hlt]
      rw [hn30] at hMatG
      rw [hMatG, Int.mul_ediv_cancel_left _ (by decide)]
    obtain ⟨j, hj⟩ : ∃ j, j = i + 1 := ⟨_, rfl⟩
    have hBndNext := divstep2_round_limb_bound hSG hzModNe j (by omega)
    have h30j : 30 * j = 30 * i + n := by omega
    rw [hzMod, h30j, hAdd] at hBndNext
    have houtG : iabs ((mS.q * memSignedVal sP 990 (lim + 1) +
      mS.r * memSignedVal sP 972 (lim + 1)) / 2 ^ 30) <
        2 ^ (32 * (lim + 1) - 1) := by
      rw [hPF, hPG, hGnewEq]
      have hpow : (2 : Int) ^ (32 * (min ((19 - j) / 2 + 2) 8 + 1) - 1) ≤
          2 ^ (32 * (lim + 1) - 1) := int_pow2_mono (by dsimp only [lim, s10']; omega)
      exact Int.lt_of_lt_of_le hBndNext.2 hpow
    have hPd : memVal8 sP 1000 = memVal8 s 1000 := by
      rw [← hsJ1_d]; apply memVal8_eq_of_memSlice8; simp only [memSlice8, hPm]
      repeat rw [hDeFm _ (by decide)]
    have hPe : memVal8 sP 1008 = memVal8 s 1008 := by
      rw [← hsJ1_e]; apply memVal8_eq_of_memSlice8; simp only [memSlice8, hPm]
      repeat rw [hDeFm _ (by decide)]
    have ⟨s', hSec, h'pc, h'sp, h'x26, h'G, h'F, h'del, h'D, h'Emod, h'Eb, h'Low, h'f0, h'f1, h'f2,
      h'f3⟩ :=
      sg_round_second_half cid sP lim mS.q mS.r hlimLo hlimHi hqrB houtG
        (by rw [hPd]; exact hDb) (by rw [hPe]; exact hEb)
        (by simpa [hlt] using hPpc) hPsp hPx6 hPx8 hPx9 hPf2
    have hTotPcs :
        ((((((((fastBlockPcs (decodeRangeTree core1Tree 0x658 2) ++ [0x0000065c#32] ++
            (if i < 19 then [] else [0x00000660#32]) ++
            fastBlockPcs (decodeRangeTree core1Tree 0x662 3) ++ [0x00000668#32]) ++
           divstepsNPcs n) ++
          (fastBlockPcs (decodeRangeTree core1Tree 0x66a 4) ++ [0x00000674#32] ++
            (if s10' / 2 + 2 < 8 then [] else [0x00000678#32]) ++
            fastBlockPcs (decodeRangeTree core1Tree 0x67a 5) ++ [0x00000684#32])) ++
          sgUpdateFgPcs lim) ++ [0x00000686#32]) ++ [0x00000688#32]) ++ sgUpdateDePcs) ++
         (fastBlockPcs (decodeRangeTree core1Tree 0x68a 3) ++ [0x00000690#32])) ++
        (fastBlockPcs (decodeRangeTree core1Tree 0x694 2) ++ [0x00000698#32] ++
          sgUpdateFgPcs lim ++ [0x0000069a#32, 0x0000069c#32] ++ sgUpdateDePcs ++
          fastBlockPcs (decodeRangeTree core1Tree 0x69e 4) ++ [0x000006a6#32] ++
          copyWPcs (lim + 1) ++ fastBlockPcs (decodeRangeTree core1Tree 0x6a8 2) ++
          [0x000006ac#32] ++ copyW8Pcs ++ [0x000006ae#32]) = sgRoundPcs i := by
      simp only [sgRoundPcs, n, s10', lim, hlt, ↓reduceIte, List.append_assoc,
        List.cons_append, List.nil_append]
    refine ⟨s', hTotPcs ▸ (hFirst.trans hSec), ⟨?_⟩⟩
    intro d' f' g' m' hNext
    rw [← hj, h30j, hAdd] at hNext
    cases hNext
    let L' := min ((19 - (i + 1)) / 2 + 2) 8 + 1
    have hL'eq : L' = min ((19 - j) / 2 + 2) 8 + 1 := by simp [L', hj]
    have hL'le : L' ≤ lim + 1 := by dsimp only [L', lim, s10']; omega
    have hL'pos : 1 ≤ L' := by dsimp only [L']; omega
    have hFshr : memSignedVal s' 990 L' = fN := by
      have h1 : memSignedVal s' 990 (lim + 1) = fN := by
        rw [h'F, hPFnew, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      rw [← h1]
      exact memSignedVal_shrink hL'pos hL'le (by rw [h1, hL'eq]; exact hBndNext.1)
    have hGshr : memSignedVal s' 972 L' = gN := by
      have h1 : memSignedVal s' 972 (lim + 1) = gN := by rw [h'G, hPF, hPG, hGnewEq]
      rw [← h1]
      exact memSignedVal_shrink hL'pos hL'le (by rw [h1, hL'eq]; exact hBndNext.2)
    have h'del' : s'.mem (BitVec.ofNat 10 999) = BitVec.ofInt 32 (-(dN + 1) / 2) := by
      rw [h'del, hPm, hDeFm _ (by decide), hsJ1m, hFFm _ (by simp only [BitVec.toNat_ofNat]; omega),
        hLm, core1_mem_writeMem_ite]
      simp only [↓reduceIte, hDx10]
    have h'Dval : memVal8 s' 1000 = memVal8 sDe 1016 := by
      rw [h'D]; apply memVal8_eq_of_memSlice8; simp only [memSlice8, hPm]
    refine ⟨h'pc, h'sp, by rw [h'x26, hPx26, show 20 - (i + 1) = 19 - i by omega], h'del',
      hFshr, hGshr, by rw [h'Dval]; exact hDeMod, by rw [h'Dval]; exact hDeB,
      by rw [h'Emod, hPd, hPe]; exact hModPair.2, h'Eb,
      fun a ha => (h'Low a ha).trans (hPLow a ha),
      h'f0.trans hPf0', h'f1.trans hPf1', h'f2, h'f3.trans hPf3'⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
    intro d590 f590 g590 m590 h590Eq
    have h590 : 30 * i + n = safeGcdSteps590 := by
      dsimp only [n]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      unfold safeGcdSteps590
      omega
    rw [h590] at hAdd
    have hPair : (d590, f590, g590, m590) = (dN, fN, gN, mS.mul mi) := h590Eq.symm.trans hAdd
    cases hPair
    have hconv := hSG.converges z hzModNe dN fN gN (mS.mul mi) (by rw [hzMod]; exact hAdd)
    have hTotPcs :
        (((((((fastBlockPcs (decodeRangeTree core1Tree 0x658 2) ++ [0x0000065c#32] ++
            (if i < 19 then [] else [0x00000660#32]) ++
            fastBlockPcs (decodeRangeTree core1Tree 0x662 3) ++ [0x00000668#32]) ++
           divstepsNPcs n) ++
          (fastBlockPcs (decodeRangeTree core1Tree 0x66a 4) ++ [0x00000674#32] ++
            (if s10' / 2 + 2 < 8 then [] else [0x00000678#32]) ++
            fastBlockPcs (decodeRangeTree core1Tree 0x67a 5) ++ [0x00000684#32])) ++
          sgUpdateFgPcs lim) ++ [0x00000686#32]) ++ [0x00000688#32]) ++ sgUpdateDePcs) ++
         (fastBlockPcs (decodeRangeTree core1Tree 0x68a 3) ++ [0x00000690#32]) = sgRoundPcs i := by
      simp only [sgRoundPcs, n, s10', lim, hlt, ↓reduceIte, List.append_assoc,
        List.cons_append, List.nil_append]
    have hlim2 : lim + 1 = 3 := by dsimp only [lim, s10']; omega
    have hPD : memVal8 sP 1016 = memVal8 sDe 1016 := by
      apply memVal8_eq_of_memSlice8; simp only [memSlice8, hPm]
    refine ⟨sP, hTotPcs ▸ hFirst, by simpa [hlt] using hPpc, hPsp,
      by rw [hPD]; exact hDeMod,
      by rw [← hlim2, hPFnew, ite_eq_right_of_eq_false _ _ (eq_false hlt)],
      hconv.1, hPLow, hPf0', hPf1', hPf2, hPf3'⟩

/-! ## 3. `.Lsg_done` Epilogue (`0x6b0..0x6ca`) & Full `core1_safegcd_spec` -/

private theorem sg_done_spec (cid : CoreId) (s : FastState) (f590 mv : Int)
    (hf590 : f590 = 1 ∨ f590 = -1)
    (hpc : s.pc = 0x000006b0#32)
    (hsp : s.getR .x2 = BitVec.ofNat 32 (4 * 972))
    (hDmod : (memVal8 s 1016 : Int) % p25519 = (mv * (inv2_590 : Int)) % p25519)
    (hFsign : memSignedVal s 981 3 = if f590 < 0 then -1 else 0)
    (hf2 : s.f2.entries = []) :
    ∃ s', Core1Pure cid sgDonePcs s s' ∧
      s'.pc = 0x000006cc#32 ∧
      s'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      memVal8 s' 1016 % p25519 = modP ((if f590 < 0 then -1 else 1) * mv * (inv2_590 : Int)) ∧
      (∀ a : BitVec 10, a.toNat < 972 → s'.mem a = s.mem a) ∧
      s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2.entries = [] ∧ s'.f3 = s.f3 := by
  -- 1. `addi a0, sp, 176` (`0x6b0`) + `jal fe_freeze` (`0x6b2`)
  have h1 := sg_ctrl_step cid 30 (by decide) 0x6b0 (.addi .x10 .x2 0xb0#32) 2 s rfl rfl hpc trivial
  obtain ⟨s1, hs1eq⟩ : ∃ x, x = execFastOp cid {} (.addi .x10 .x2 0xb0#32) 2 s := ⟨_, rfl⟩
  replace h1 := hs1eq ▸ h1
  have h2 := sg_ctrl_step cid 31 (by decide) 0x6b2 (.jal .x1 0x58#32) 2 s1 rfl rfl
    (by rw [hs1eq]; dsimp only [execFastOp]; rw [hpc]; decide) trivial
  obtain ⟨s2, hs2eq⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0x58#32) 2 s1 := ⟨_, rfl⟩
  replace h2 := hs2eq ▸ h2
  have hs2m : s2.mem = s.mem := by
    rw [hs2eq]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, hs1eq]
    dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have hs2sp : s2.getR .x2 = BitVec.ofNat 32 (4 * 972) := by
    rw [hs2eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs1eq]
    dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hsp]
  have ⟨s3, hFrz, h3pc, h3val, h3lt, _, h3f2, h3Fm, h3sp, _, _, h3f0, h3f1, h3f3⟩ :=
    core1_fe_freeze_spec cid s2 1016 0x000006b4#32 (by decide) (by decide)
      (by rw [hs2eq]; dsimp only [execFastOp]; rw [hs1eq]; dsimp only [execFastOp]; rw
        [hpc]; decide)
      (by rw [hs2eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
            hs1eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
              hsp]
          exact bv32_ptr_add 972 44 (by decide))
      (by rw [hs2eq]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hs1eq]
          dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hf2])
      (by rw [hs2eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
            hs1eq]; dsimp only [execFastOp]; rw [hpc]; decide) (by decide)
  rw [show memVal8 s2 1016 = memVal8 s 1016 by
    apply memVal8_eq_of_memSlice8; simp only [memSlice8, hs2m]] at h3val
  -- 2. `addi a0, sp, 72` (`0x6b4`) + `jal init_p` (`0x6b6`)
  have h4 :=
    sg_ctrl_step cid 32 (by decide) 0x6b4 (.addi .x10 .x2 0x48#32) 2 s3 rfl rfl h3pc trivial
  obtain ⟨s4, hs4eq⟩ : ∃ x, x = execFastOp cid {} (.addi .x10 .x2 0x48#32) 2 s3 := ⟨_, rfl⟩
  replace h4 := hs4eq ▸ h4
  have h5 := sg_ctrl_step cid 33 (by decide) 0x6b6 (.jal .x1 0x160#32) 2 s4 rfl rfl
    (by rw [hs4eq]; dsimp only [execFastOp]; rw [h3pc]; decide) trivial
  obtain ⟨s5, hs5eq⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0x160#32) 2 s4 := ⟨_, rfl⟩
  replace h5 := hs5eq ▸ h5
  have hs5m : s5.mem = s3.mem := by
    rw [hs5eq]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, hs4eq]
    dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have hs5sp : s5.getR .x2 = BitVec.ofNat 32 (4 * 972) := by
    rw [hs5eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs4eq]
    dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), h3sp, hs2sp]
  have ⟨s6, hInitP, h6pc, _, h6p, h6Fm, h6sp, _, _, _, h6f0, h6f1, h6f2, h6f3⟩ :=
    core1_init_p_spec cid s5 990 0x000006b8#32 (by decide) (by decide)
      (by rw [hs5eq]; dsimp only [execFastOp]; rw [hs4eq]; dsimp only [execFastOp]; rw
        [h3pc]; decide)
      (by rw [hs5eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
            hs4eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
            h3sp, hs2sp]; exact bv32_ptr_add 972 18 (by decide))
      (by rw [hs5eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
            hs4eq]; dsimp only [execFastOp]; rw [h3pc]; decide) (by decide)
  -- 3. Block 25 (`0x6b8..0x6be`): `addi a0, sp, 112; addi a1, sp, 72; addi a2, sp, 176` + `jal
  -- fe_sub`
  have hC25 := cert_sg_blk 25 (by decide) _ _ _ _ rfl
  have hB25 := Core1Pure.of_straight cid _ 0x6b8 0x6be _ s6 hC25.1 hC25.2.1 hC25.2.2 h6pc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨s7a, hs7aeq⟩ : ∃ x, x = execOpsPure [.addi .x10 .x2 0x70#32, .addi .x11 .x2 0x48#32,
      .addi .x12 .x2 0xb0#32] s6 := ⟨_, rfl⟩
  obtain ⟨s7, hs7eq⟩ : ∃ x, x = { s7a with pc := 0x000006be#32 } := ⟨_, rfl⟩
  replace hB25 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x6b8 3)) s6 s7 := by
    rw [hs7eq, hs7aeq]; exact hB25
  have h8 := sg_ctrl_step cid 34 (by decide) 0x6be (.jal .x1 0xfffff9b6#32) 2 s7 rfl rfl
    (by rw [hs7eq]) trivial
  obtain ⟨s8, hs8eq⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0xfffff9b6#32) 2 s7 := ⟨_, rfl⟩
  replace h8 := hs8eq ▸ h8
  have hs8m : s8.mem = s6.mem := by
    rw [hs8eq]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, hs7eq, mem_with_pc, hs7aeq]
    dsimp only [execOpsPure, execOpPure]; rw [mem_setR, mem_setR, mem_setR]
  have hs6sp' : s6.getR .x2 = BitVec.ofNat 32 (4 * 972) := h6sp.trans hs5sp
  have ⟨s9, hSub, h9pc, h9sub, h9Fm, h9sp, _, h9x10, _, h9x12, _, _, h9f0, h9f1, h9f2, h9f3⟩ :=
    core1_fe_sub_spec cid s8 1000 990 1016 0x000006c0#32 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inr (by decide)))
        (Or.inr (Or.inl (by decide)))
      (by rw [hs8eq]; dsimp only [execFastOp]; rw [hs7eq]; dsimp only; decide)
      (by rw [hs8eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
            hs7eq, getR_with_pc, hs7aeq]; dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
            getR_setR_same _ _ _ (by decide), hs6sp']; exact bv32_ptr_add 972 28 (by decide))
      (by rw [hs8eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
            hs7eq, getR_with_pc, hs7aeq]; dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
            getR_setR_ne _ _ _ _ (by decide), hs6sp']; exact bv32_ptr_add 972 18 (by decide))
      (by rw [hs8eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
            hs7eq, getR_with_pc, hs7aeq]; dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
            getR_setR_ne _ _ _ _ (by decide), hs6sp']; exact bv32_ptr_add 972 44 (by decide))
      (by rw [hs8eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
            hs7eq]; dsimp only; decide) (by decide)
  -- 4. `jal push8_x18` (`0x6c0`) + Block 26 (`0x6c2..0x6c8`) + `jal frz_cmov` (`0x6c8`) + `addi sp,
  -- 48` (`0x6ca`)
  have h10 :=
    sg_ctrl_step cid 35 (by decide) 0x6c0 (.jal .x1 0xfffffa1a#32) 2 s9 rfl rfl h9pc trivial
  obtain ⟨s10, hs10eq⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0xfffffa1a#32) 2 s9 := ⟨_, rfl⟩
  replace h10 := hs10eq ▸ h10
  have hs10m : s10.mem = s9.mem := by
    rw [hs10eq]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have hs9sp' : s9.getR .x2 = BitVec.ofNat 32 (4 * 972) := by
    rw [h9sp, hs8eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
      hs7eq, getR_with_pc, hs7aeq]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
      getR_setR_ne _ _ _ _ (by decide), hs6sp']
  have hs9x10' : s9.getR .x10 = BitVec.ofNat 32 (4 * 1000) := by
    rw [h9x10, hs8eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
      hs7eq, getR_with_pc, hs7aeq]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
      getR_setR_same _ _ _ (by decide), hs6sp']; exact bv32_ptr_add 972 28 (by decide)
  have hs9x12' : s9.getR .x12 = BitVec.ofNat 32 (4 * 1016) := by
    rw [h9x12, hs8eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
      hs7eq, getR_with_pc, hs7aeq]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
      getR_setR_ne _ _ _ _ (by decide), hs6sp']; exact bv32_ptr_add 972 44 (by decide)
  have hs10f2 : s10.f2.entries = [] := by
    rw [hs10eq]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, h9f2, hs8eq]
    dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hs7eq, f2_with_pc, hs7aeq]
    dsimp only [execOpsPure, execOpPure]; rw [f2_setR, f2_setR, f2_setR, h6f2, hs5eq]
    dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hs4eq]; dsimp only [execFastOp]
    rw [f2_with_pc, f2_setR, h3f2]
  have ⟨s11, hPush, h11pc, h11f2, h11sp, _, _, _, h11x12, _, _, h11f0, h11f1, h11f3, h11m⟩ :=
    core1_push8_x18_spec cid s10 1000 0x000006c2#32
      (by rw [hs10eq]; dsimp only [execFastOp]; rw [h9pc]; decide)
      (by rw [hs10eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
        hs9x10'])
      (by rw [hs10eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
        h9pc]; decide)
      (by decide) (by decide) hs10f2
  have hs11sp' : s11.getR .x2 = BitVec.ofNat 32 (4 * 972) := by
    rw [h11sp, hs10eq]
    dsimp only [execFastOp]
    rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs9sp']
  have hs11x12' : s11.getR .x12 = BitVec.ofNat 32 (4 * 1016) := by
    rw [h11x12, hs10eq]
    dsimp only [execFastOp]
    rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs9x12']
  have hC26 := cert_sg_blk 26 (by decide) _ _ _ _ rfl
  have hlw44 : (s11.getR .x2 + 0x2c#32).toNat < 0x1000 ∧
      (s11.getR .x2 + 0x2c#32).extractLsb' 0 2 = 0#2 := by
    rw [hs11sp']; exact bv32_lw_ready 972 44 (by decide) rfl
  have hB26 := Core1Pure.of_straight cid _ 0x6c2 0x6c8 _ s11 hC26.1 hC26.2.1 hC26.2.2 h11pc
    (by simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte]
        exact ⟨trivial, hlw44, trivial, trivial⟩)
  obtain ⟨s12a, hs12aeq⟩ : ∃ x, x = execOpsPure [.add .x10 .x0 .x12, .lw .x8 .x2 0x2c#32,
      .srai .x8 .x8 31] s11 := ⟨_, rfl⟩
  obtain ⟨s12, hs12eq⟩ : ∃ x, x = { s12a with pc := 0x000006c8#32 } := ⟨_, rfl⟩
  replace hB26 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x6c2 3)) s11 s12 := by
    rw [hs12eq, hs12aeq]; exact hB26
  have h13 := sg_ctrl_step cid 36 (by decide) 0x6c8 (.jal .x1 0x94#32) 2 s12 rfl rfl
    (by rw [hs12eq]) trivial
  obtain ⟨s13, hs13eq⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0x94#32) 2 s12 := ⟨_, rfl⟩
  replace h13 := hs13eq ▸ h13
  let mask : BitVec 32 := if f590 < 0 then 0xffffffff#32 else 0#32
  have hIdx44 : (s11.getR .x2 + 0x2c#32).extractLsb' 2 10 = BitVec.ofNat 10 983 := by
    rw [hs11sp']; exact extractWordIdx_add 972 11 (by decide)
  have hWord983 : s11.mem (BitVec.ofNat 10 983) = s.mem (BitVec.ofNat 10 983) := by
    rw [h11m, hs10m, h9Fm _ (by decide), hs8m, h6Fm _ (by decide), hs5m, h3Fm _ (by decide), hs2m]
  have hMaskEq : (s11.mem (BitVec.ofNat 10 983)).sshiftRight 31 = mask := by
    rw [hWord983]
    have h1 := memSignedVal3_top_sign s 981 (if f590 < 0 then -1 else 0) hFsign
      (by rcases hf590 with rfl | rfl <;> decide)
    rcases hf590 with rfl | rfl <;> simpa [mask] using h1
  have hs13m : s13.mem = s11.mem := by
    rw [hs13eq]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, hs12eq, mem_with_pc, hs12aeq]
    dsimp only [execOpsPure, execOpPure]; rw [mem_setR, mem_setR, mem_setR]
  have hs13sp : s13.getR .x2 = BitVec.ofNat 32 (4 * 972) := by
    rw [hs13eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
      hs12eq, getR_with_pc, hs12aeq]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
      getR_setR_ne _ _ _ _ (by decide), hs11sp']
  have ⟨s14, hCmov, h14pc, h14sl, _, _, h14f2, h14Fm, h14sp, _, _, _, h14f0, h14f1, h14f3⟩ :=
    core1_frz_cmov_spec cid s13 1016 (memSlice8 s10 1000) mask 0x000006ca#32 (by decide) (by decide)
      (by simp [memSlice8]) (by dsimp only [mask]; split <;> simp)
      (by rw [hs13eq]; dsimp only [execFastOp]; rw [hs12eq]; dsimp only; decide)
      (by rw [hs13eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
            hs12eq, getR_with_pc, hs12aeq]; dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
            getR_setR_same _ _ _ (by decide), core1_getR_x0, BitVec.zero_add, hs11x12'])
      (by rw [hs13eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
            hs12eq, getR_with_pc, hs12aeq]; dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_same _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
            getR_setR_ne _ _ _ _ (by decide), mem_setR, hIdx44, hMaskEq])
      (by rw [hs13eq]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hs12eq, f2_with_pc,
        hs12aeq]
          dsimp only [execOpsPure, execOpPure]; rw [f2_setR, f2_setR, f2_setR, h11f2])
      (by rw [hs13eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
            hs12eq]; dsimp only; decide) (by decide)
  have h15 := sg_ctrl_step cid 37 (by decide) 0x6ca (.addi .x2 .x2 0x30#32) 2 s14 rfl rfl h14pc
    trivial
  obtain ⟨s', hs'eq⟩ : ∃ x, x = execFastOp cid {} (.addi .x2 .x2 0x30#32) 2 s14 := ⟨_, rfl⟩
  replace h15 := hs'eq ▸ h15
  have hs'm : s'.mem = s14.mem := by
    rw [hs'eq]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  -- Algebraic result: `memVal8 s' 1016 % p25519 = modP ((if f590 < 0 then -1 else 1) * mv *
  -- inv2_590)`
  have hValRes : memVal8 s' 1016 % p25519 =
      modP ((if f590 < 0 then -1 else 1) * mv * (inv2_590 : Int)) := by
    have hpEq : LeanQbe.T.Examples.Crypto.Ed25519.p25519 = p25519 := rfl
    rw [hpEq] at h3val h3lt h6p h9sub
    have hSl' : memSlice8 s' 1016 = if mask =
      0#32 then memSlice8 s13 1016 else memSlice8 s10 1000 := by
      simp only [memSlice8, hs'm]; exact h14sl
    have h13eq3 : memVal8 s13 1016 = memVal8 s3 1016 := by
      apply memVal8_eq_of_memSlice8; simp only [memSlice8, hs13m, h11m, hs10m]
      repeat (rw [h9Fm _ (by decide), hs8m, h6Fm _ (by decide), hs5m])
    have h8eq3 : memVal8 s8 1016 = memVal8 s3 1016 := by
      apply memVal8_eq_of_memSlice8; simp only [memSlice8, hs8m]
      repeat (rw [h6Fm _ (by decide), hs5m])
    have h8eqP : memVal8 s8 990 = p25519 := by
      rw [← h6p]; apply memVal8_eq_of_memSlice8; simp only [memSlice8, hs8m]
    have h10eq9 : memVal8 s10 1000 = memVal8 s9 1000 := by
      apply memVal8_eq_of_memSlice8; simp only [memSlice8, hs10m]
    have hS3mod : (memVal8 s3 1016 : Int) = (mv * (inv2_590 : Int)) % p25519 := by
      have h1 : (memVal8 s 1016 : Int) % p25519 = ((memVal8 s 1016 % p25519 : Nat) : Int) := by
        exact (Int.natCast_emod (memVal8 s 1016) p25519).symm
      rw [h3val, ← h1, hDmod]
    rcases hf590 with rfl | rfl
    · have hm0 : mask = 0#32 := by decide
      rw [hm0, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hSl'
      have hv : memVal8 s' 1016 = memVal8 s3 1016 :=
        (memVal8_eq_of_memSlice8 _ _ _ _ hSl').trans h13eq3
      rw [hv, Nat.mod_eq_of_lt h3lt]
      simp only [show ¬ ((1 : Int) < 0) by decide, ↓reduceIte, Int.one_mul, modP]
      omega
    · have hm1 : mask ≠ 0#32 := by decide
      rw [ite_eq_right_of_eq_false _ _ (eq_false hm1)] at hSl'
      have hv : memVal8 s' 1016 = memVal8 s9 1000 :=
        (memVal8_eq_of_memSlice8 _ _ _ _ hSl').trans h10eq9
      rw [hv, h9sub, h8eqP, h8eq3]
      simp only [show (-1 : Int) < 0 by decide, ↓reduceIte, modP,
        LeanQbe.T.Examples.Crypto.Ed25519.feSub, hpEq]
      have h2 : (((p25519 + p25519 - memVal8 s3 1016 % p25519) % p25519 : Nat) : Int) =
          ((-1 * mv * (inv2_590 : Int)) % (p25519 : Int)) := by
        rw [Nat.mod_eq_of_lt h3lt]
        have hneg : ((-1 * mv * (inv2_590 : Int)) % (p25519 : Int)) =
            (-(mv * (inv2_590 : Int) % (p25519 : Int))) % (p25519 : Int) := by
          have h1 : (-1 * mv * (inv2_590 : Int)) = -(mv * (inv2_590 : Int)) := by grind
          rw [h1]
          have hq := Int.emod_add_mul_ediv (mv * (inv2_590 : Int)) (p25519 : Int)
          have hdiff : -(mv * (inv2_590 : Int)) =
              -(mv * (inv2_590 : Int) % (p25519 : Int)) +
                (p25519 : Int) * (-(mv * (inv2_590 : Int) / (p25519 : Int))) := by
            grind
          rw [hdiff, Int.add_mul_emod_self_left]
        rw [hneg, ← hS3mod]
        have hSubEq : (p25519 + p25519 - memVal8 s3 1016) % p25519 =
            (p25519 - memVal8 s3 1016) % p25519 := by
          rw [show p25519 + p25519 - memVal8 s3 1016 = p25519 + (p25519 - memVal8 s3 1016) by omega,
            Nat.add_mod_left]
        rw [hSubEq]
        by_cases h0 : memVal8 s3 1016 = 0
        · simp [h0]
        · have hlt2 : p25519 - memVal8 s3 1016 < p25519 := by omega
          rw [Nat.mod_eq_of_lt hlt2]
          have hadd : (-(memVal8 s3 1016 : Int)) % (p25519 : Int) =
              ((p25519 : Int) - memVal8 s3 1016) % (p25519 : Int) := by
            rw [show (p25519 : Int) - memVal8 s3 1016 = -(memVal8 s3 1016 : Int) + p25519 by omega,
              Int.add_emod_right]
          rw [hadd, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
      omega
  have hPcsEq :
      (((((((((((((([0x000006b0#32] ++ [0x000006b2#32]) ++ feFreezePcs) ++ [0x000006b4#32]) ++
        [0x000006b6#32]) ++ initPPcs) ++ fastBlockPcs (decodeRangeTree core1Tree 0x6b8 3)) ++
        [0x000006be#32]) ++ feSubPcs) ++ [0x000006c0#32]) ++ push8Pcs) ++
        fastBlockPcs (decodeRangeTree core1Tree 0x6c2 3)) ++ [0x000006c8#32]) ++ frzCmovPcs) ++
       [0x000006ca#32]) = sgDonePcs := by
    dsimp only [sgDonePcs]
    simp only [List.append_assoc, List.singleton_append]
  refine ⟨s', hPcsEq ▸ (((((((((((((h1.trans h2).trans hFrz).trans h4).trans h5).trans hInitP).trans
      hB25).trans h8).trans hSub).trans h10).trans hPush).trans hB26).trans h13).trans hCmov).trans
        h15,
    by rw [hs'eq]; dsimp only [execFastOp]; rw [h14pc]; decide,
    by rw [hs'eq]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
         h14sp, hs13sp]; exact bv32_ptr_add 972 12 (by decide),
    hValRes,
    fun a ha => by
      rw [hs'm, h14Fm a (by omega), hs13m, h11m, hs10m, h9Fm a (by omega), hs8m,
        h6Fm a (by omega), hs5m, h3Fm a (by omega), hs2m],
    ?_, ?_, ?_, ?_⟩
  · rw [hs'eq]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, h14f0, hs13eq]
    dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hs12eq, f0_with_pc, hs12aeq]
    dsimp only [execOpsPure, execOpPure]; rw [f0_setR, f0_setR, f0_setR, h11f0, hs10eq]
    dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, h9f0, hs8eq]; dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, hs7eq, f0_with_pc, hs7aeq]; dsimp only [execOpsPure, execOpPure]
    rw [f0_setR, f0_setR, f0_setR, h6f0, hs5eq]; dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, hs4eq]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, h3f0, hs2eq]
    dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hs1eq]; dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR]
  · rw [hs'eq]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, h14f1, hs13eq]
    dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hs12eq, f1_with_pc, hs12aeq]
    dsimp only [execOpsPure, execOpPure]; rw [f1_setR, f1_setR, f1_setR, h11f1, hs10eq]
    dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, h9f1, hs8eq]; dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, hs7eq, f1_with_pc, hs7aeq]; dsimp only [execOpsPure, execOpPure]
    rw [f1_setR, f1_setR, f1_setR, h6f1, hs5eq]; dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, hs4eq]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, h3f1, hs2eq]
    dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hs1eq]; dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR]
  · rw [hs'eq]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, h14f2]
  · rw [hs'eq]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, h14f3, hs13eq]
    dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hs12eq, f3_with_pc, hs12aeq]
    dsimp only [execOpsPure, execOpPure]; rw [f3_setR, f3_setR, f3_setR, h11f3, hs10eq]
    dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, h9f3, hs8eq]; dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, hs7eq, f3_with_pc, hs7aeq]; dsimp only [execOpsPure, execOpPure]
    rw [f3_setR, f3_setR, f3_setR, h6f3, hs5eq]; dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, hs4eq]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, h3f3, hs2eq]
    dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hs1eq]; dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR]

/-- **Complete 20-Round 590-Step SafeGCD Inversion Specification (`0x658..0x6ca`):**
Starting at `.Lsg_loop` with `sp = 4 * 972`, `s10 = 20`, `108(sp) = -1`, `g = z` (`0 < z < p25519`),
`f = p25519`, `d = 0`, `e = inv2_590`, and `f2 = []`, computes `feInvChain z` in slot `1016`
(`128(sp)` after restoring `sp = 4 * 984`), parameterized solely by `SafeGcd590Assumptions`, with
closed secret-independent PC trace `safeGcdPcs`. -/
theorem core1_safegcd_spec (cid : CoreId) (hSG : SafeGcd590Assumptions)
    (fs : FastState) (z : Nat)
    (hzLt : z < p25519) (hz0 : z ≠ 0)
    (hpc : fs.pc = 0x00000658#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 972))
    (hx26 : fs.getR .x26 = 20#32)
    (hdel : fs.mem (BitVec.ofNat 10 999) = 0xffffffff#32)
    (hF : memVal8 fs 990 = p25519) (hFtop : fs.mem (BitVec.ofNat 10 998) = 0#32)
    (hG : memVal8 fs 972 = z) (hGtop : fs.mem (BitVec.ofNat 10 980) = 0#32)
    (hD : memVal8 fs 1000 = 0) (hE : memVal8 fs 1008 = inv2_590)
    (hf2 : fs.f2.entries = []) :
    ∃ fs', Core1Pure cid safeGcdPcs fs fs' ∧
      fs'.pc = 0x000006cc#32 ∧
      fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      memVal8 fs' 1016 % p25519 = feInvChain z ∧
      (∀ a : BitVec 10, a.toNat < 972 → fs'.mem a = fs.mem a) ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  have hSigned9 : ∀ baseW, fs.mem (BitVec.ofNat 10 (baseW + 8)) = 0#32 →
      memSignedVal fs baseW 9 = (memVal8 fs baseW : Int) := by
    intro baseW htop
    simp only [memSignedVal, memVal8, memSlice8, limbs32Val, Int.natCast_add, Int.natCast_mul,
      Int.natCast_pow, Int.natCast_zero, Int.mul_zero, Int.add_zero]
    rw [show baseW + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = baseW + 8 by omega, htop, BitVec.toInt_zero]
    grind
  have hInv0 : SgLoopInv fs z 0 fs := ⟨by
    intro d0 f0 g0 m0 h0
    simp only [divstep2Iter] at h0
    cases h0
    refine ⟨hpc, hsp, hx26, hdel.trans bv32_ofInt_neg1.symm,
      (hSigned9 990 hFtop).trans (by rw [hF]), (hSigned9 972 hGtop).trans (by rw [hG]),
      by simp [hD, DivstepMat.id], by rw [hD]; decide, by simp [hE, DivstepMat.id],
      by rw [hE]; decide, fun _ _ => rfl, rfl, rfl, hf2, rfl⟩⟩
  have h19 : ∀ k, k ≤ 19 →
      ∃ s', Core1Pure cid ((List.range k).flatMap sgRoundPcs) fs s' ∧ SgLoopInv fs z k s' := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fs, Core1Pure.refl cid fs, hInv0⟩
    | succ k ih =>
      intro hk
      have ⟨s1, hex1, hI1⟩ := ih (by omega)
      have hStep := sg_loop_round cid hSG fs s1 z k hzLt hz0 (by omega) hI1
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : k < 19))] at hStep
      rcases hStep with ⟨s2, hex2, hI2⟩
      refine ⟨s2, ?_, hI2⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hex1.trans hex2
  have ⟨s19, hExec19, hInv19⟩ := h19 19 (Nat.le_refl 19)
  have hLast := sg_loop_round cid hSG fs s19 z 19 hzLt hz0 (by decide) hInv19
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.lt_irrefl 19))] at hLast
  rcases h590 : divstep2Iter safeGcdSteps590 1 p25519 (z : Int) with ⟨d590, f590, g590, m590⟩
  rcases hLast d590 f590 g590 m590 h590 with
    ⟨s20, hExec20, h20pc, h20sp, h20D, h20F, h20f, h20Low, h20f0, h20f1, h20f2, h20f3⟩
  have ⟨fs', hDone, h'pc, h'sp, h'val, h'Low, h'f0, h'f1, h'f2, h'f3⟩ :=
    sg_done_spec cid s20 f590 m590.v h20f h20pc h20sp h20D h20F h20f2
  have hInvEq : modP ((if f590 < 0 then -1 else 1) * m590.v * (inv2_590 : Int)) = feInvChain z := by
    have hEq := safeGcdInv590_eq_feInvChain (hSG.converges z) (hSG.fermat z)
    rw [← hEq, safeGcdInv590, safeGcdInvGen, Nat.mod_eq_of_lt hzLt, h590]
  have hPcsEq : (((List.range 19).flatMap sgRoundPcs) ++ sgRoundPcs 19) ++ sgDonePcs = safeGcdPcs :=
    by
    dsimp only [safeGcdPcs]
    rw [show List.range 20 = List.range 19 ++ [19] from List.range_succ, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact ⟨fs', hPcsEq ▸ ((hExec19.trans hExec20).trans hDone), h'pc, h'sp,
    h'val.trans hInvEq, fun a ha => (h'Low a ha).trans (h20Low a ha),
    h'f0.trans h20f0, h'f1.trans h20f1, h'f2, h'f3.trans h20f3⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
