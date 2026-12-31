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

local syntax "fstep" : tactic
local macro_rules
  | `(tactic| fstep) =>
    `(tactic| (
      try dsimp only [execFastOp]
      simp only [execOpsPure, execOpPure, ↓getR_with_pc, ↓mem_with_pc,
        ↓f0_with_pc, ↓f1_with_pc, ↓f2_with_pc, ↓f3_with_pc, core1_getR_setR_ite,
        core1_getR_x0, getR_setFifo, getR_writeMem, mem_setR, mem_setFifo,
        f0_setR, f1_setR, f2_setR, f3_setR, f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem,
        f0_setFifo_2, f1_setFifo_2, f2_setFifo_2, f3_setFifo_2, getFifo_2,
        BitVec.zero_add, eq_self, reduceCtorEq, ↓reduceIte, ite_true, ite_false]))

private theorem int_pow2_mono {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ 2 ^ b := by
  exact_mod_cast Nat.pow_le_pow_right (by omega) h

private theorem memSignedVal_congr_base {fs1 fs2 : FastState} {b1 b2 k : Nat}
    (h : ∀ j < k + 1, fs1.mem (a10 (b1 + j)) = fs2.mem (a10 (b2 + j))) :
    memSignedVal fs1 b1 (k + 1) = memSignedVal fs2 b2 (k + 1) := by
  induction k generalizing b1 b2 with
  | zero =>
    simp only [memSignedVal]
    exact congrArg BitVec.toInt (h 0 (by omega))
  | succ k ih =>
    simp only [memSignedVal]
    rw [show b1 = b1 + 0 from rfl, show b2 = b2 + 0 from rfl, h 0 (by omega),
      ih (b1 := b1 + 1) (b2 := b2 + 1) (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h (j + 1) (by omega))]

private theorem memSignedVal_frame {fs1 fs2 : FastState} {b k lo hi : Nat}
    (hb : b + (k + 1) ≤ 1024) (hdj : b + (k + 1) ≤ lo ∨ hi ≤ b)
    (h : ∀ a : BitVec 10, a.toNat < lo ∨ hi ≤ a.toNat → fs1.mem a = fs2.mem a) :
    memSignedVal fs1 b (k + 1) = memSignedVal fs2 b (k + 1) :=
  memSignedVal_congr fun j hj =>
    h (a10 (b + j)) (by
      simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b + j < 1024)]
      omega)

private theorem bv32_ofInt_memSignedVal (fs : FastState) (baseW L : Nat) (hL : 2 ≤ L) :
    BitVec.ofInt 32 (memSignedVal fs baseW L) = fs.mem (a10 baseW) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  rw [memSignedVal]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have hw := (fs.mem (a10 baseW)).isLt
  have hp : ((2 ^ 32 : Nat) : Int) = (2 : Int) ^ 32 := rfl
  rw [hp, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
  rfl

private theorem memSignedVal3_top_sign (fs : FastState) (baseW : Nat) (v : Int)
    (hEq : memSignedVal fs baseW 3 = v) (hv : v = 0 ∨ v = -1) :
    (fs.mem (a10 (baseW + 2))).sshiftRight 31 = if v < 0 then 0xffffffff#32 else 0#32 := by
  simp only [memSignedVal] at hEq
  have hw0 := (fs.mem (a10 baseW)).isLt
  have hw1 := (fs.mem (a10 (baseW + 1))).isLt
  rw [bv32_mask_sign]
  rcases hv with rfl | rfl
  · have htop : (fs.mem (a10 (baseW + 2))).toInt = 0 := by grind
    simp [htop]
  · have htop : (fs.mem (a10 (baseW + 2))).toInt = -1 := by grind
    simp [htop]

private theorem memVal8_eq_of_memSlice8 (s1 s2 : FastState) (w1 w2 : Nat)
    (h : memSlice8 s1 w1 = memSlice8 s2 w2) : memVal8 s1 w1 = memVal8 s2 w2 := by
  simp only [memVal8, h]

private theorem sg_blk (cid : CoreId) (k : Nat) (hk : k < sgBlkSpecs.length)
    (off len endOff : Nat) (ops : List FastOp) (s : FastState)
    (hget : sgBlkSpecs[k]'hk = (off, len, endOff, ops))
    (hpc : s.pc = BitVec.ofNat 32 off)
    (hr : opsReady ed25519_1core.imageBytes ops s) :
    ∃ s', Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree off len)) s s' ∧
      s'.pc = BitVec.ofNat 32 endOff ∧
      (∀ r, s'.getR r = (execOpsPure ops s).getR r) ∧
      s'.mem = (execOpsPure ops s).mem ∧
      FifosEq s' (execOpsPure ops s) := by
  have hC := cert_sg_blk k hk off len endOff ops hget
  exact ⟨_, Core1Pure.of_straight cid _ off endOff ops s hC.1 hC.2.1 hC.2.2 hpc hr,
    rfl, fun _ => rfl, rfl, FifosEq.refl _⟩

private theorem sg_step (cid : CoreId) (k : Nat) (hk : k < sgCtrlSpecs.length)
    (off : Nat) (op : FastOp) (sz : Nat) (s : FastState)
    (hget : sgCtrlSpecs[k]'hk = (off, op, sz))
    (hcf : op.isClockFree = true) (hpc : s.pc = BitVec.ofNat 32 off)
    (hr : fastOpReady ed25519_1core.imageBytes op s) :
    ∃ s', Core1Pure cid [BitVec.ofNat 32 off] s s' ∧ s' = execFastOp cid {} op sz s :=
  ⟨_, sg_ctrl_step cid k hk off op sz s hget hcf hpc hr, rfl⟩

private theorem sg_step_jal (cid : CoreId) (k : Nat) (hk : k < sgCtrlSpecs.length)
    (off : Nat) (joff tgt ret : BitVec 32) (s : FastState)
    (hget : sgCtrlSpecs[k]'hk = (off, .jal .x1 joff, 2))
    (hpc : s.pc = BitVec.ofNat 32 off)
    (htgt : (BitVec.ofNat 32 off + joff) &&& ~~~1#32 = tgt)
    (hret : (BitVec.ofNat 32 off + BitVec.ofNat 32 2) &&& ~~~1#32 = ret) :
    ∃ s', Core1Pure cid [BitVec.ofNat 32 off] s s' ∧
      s'.pc = tgt ∧ s'.getR .x1 = ret ∧ RegsFrame [.x1] s' s ∧ s'.mem = s.mem ∧ FifosEq s' s :=
  ⟨_, sg_ctrl_step cid k hk off (.jal .x1 joff) 2 s hget rfl hpc trivial,
    by
      dsimp only [execFastOp]
      rw [hpc, htgt],
    by
      fstep
      rw [hpc, hret],
    fun r hr => execFastOp_getR_of_ne _ _ _ _ _ r (by
        simp [FastOp.dstReg?] at hr ⊢
        exact Ne.symm hr),
    by fstep, ⟨by fstep, by fstep, by fstep, by fstep⟩⟩

private theorem sg_addi_jal (cid : CoreId) (k1 k2 : Nat)
    (hk1 : k1 < sgCtrlSpecs.length) (hk2 : k2 < sgCtrlSpecs.length)
    (off : Nat) (imm joff tgt ret : BitVec 32) (s : FastState)
    (h1 : sgCtrlSpecs[k1]'hk1 = (off, .addi .x10 .x2 imm, 2))
    (h2 : sgCtrlSpecs[k2]'hk2 = (off + 2, .jal .x1 joff, 2))
    (hpc : s.pc = BitVec.ofNat 32 off)
    (hnext : (BitVec.ofNat 32 off + BitVec.ofNat 32 2) &&& ~~~1#32 = BitVec.ofNat 32 (off + 2))
    (htgt : (BitVec.ofNat 32 (off + 2) + joff) &&& ~~~1#32 = tgt)
    (hret : (BitVec.ofNat 32 (off + 2) + BitVec.ofNat 32 2) &&& ~~~1#32 = ret) :
    ∃ s', Core1Pure cid [BitVec.ofNat 32 off, BitVec.ofNat 32 (off + 2)] s s' ∧
      s'.pc = tgt ∧ s'.getR .x1 = ret ∧ s'.getR .x10 = s.getR .x2 + imm ∧
      RegsFrame [.x1, .x10] s' s ∧ s'.mem = s.mem ∧ FifosEq s' s := by
  have ha := sg_ctrl_step cid k1 hk1 off (.addi .x10 .x2 imm) 2 s h1 rfl hpc trivial
  have hpc1 : (execFastOp cid {} (.addi .x10 .x2 imm) 2 s).pc = BitVec.ofNat 32 (off + 2) := by
    dsimp only [execFastOp]
    rw [hpc, hnext]
  have ⟨s', hj, hpc', hra', hR', hm', hf'⟩ :=
    sg_step_jal cid k2 hk2 (off + 2) joff tgt ret _ h2 hpc1 htgt hret
  refine ⟨s', ha.trans hj, hpc', hra', by
      rw [hR' .x10 (by decide)]
      fstep,
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hR' r (by simp [hr.1]),
        execFastOp_getR_of_ne _ _ _ _ _ r (by simp [FastOp.dstReg?, Ne.symm hr.2])],
    hm'.trans (by fstep), hf'.trans ⟨by fstep, by fstep, by fstep, by fstep⟩⟩

private theorem divstep2Iter_mod_de (p : Int) (u v q r d0 e0 : Int)
    (m : DivstepMat) (invE : Int)
    (hd : d0 % p = (m.v * invE) % p) (he : e0 % p = (m.r * invE) % p) :
    (u * d0 + v * e0) % p = ((u * m.v + v * m.r) * invE) % p ∧
    (q * d0 + r * e0) % p = ((q * m.v + r * m.r) * invE) % p := by
  have hStep : ∀ a b : Int, (a * d0 + b * e0) % p = ((a * m.v + b * m.r) * invE) % p := fun a b =>
    by
    rw [Int.add_emod, Int.mul_emod a d0, Int.mul_emod b e0, hd, he,
      ← Int.mul_emod a (m.v * invE), ← Int.mul_emod b (m.r * invE), ← Int.add_emod]
    congr 1
    grind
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
    (hsp : s.getR .x2 = w32 972) :
    let n := if i < 19 then 30 else 20
    ∃ s', Core1Pure cid
        (fastBlockPcs (decodeRangeTree core1Tree 0x658 2) ++ [0x0000065c#32] ++
         (if i < 19 then [] else [0x00000660#32]) ++
         fastBlockPcs (decodeRangeTree core1Tree 0x662 3) ++ [0x00000668#32]) s s' ∧
      s'.pc = 0x0000083c#32 ∧ s'.getR .x1 = 0x0000066a#32 ∧
      s'.getR .x2 = w32 972 ∧ s'.getR .x26 = BitVec.ofNat 32 (19 - i) ∧
      s'.getR .x7 = BitVec.ofNat 32 n ∧ s'.getR .x10 = s.mem (a10 999) ∧
      s'.getR .x11 = s.mem (a10 990) ∧ s'.getR .x12 = s.mem (a10 972) ∧
      s'.mem = s.mem ∧ FifosEq s' s := by
  intro n
  have ⟨s1, hB17, hs1pc, hs1R, hs1m0, hs1f0⟩ := sg_blk cid 17 (by decide) 0x658 2 0x65c _ s rfl hpc
    (opsReady_of_alu _ _ _ rfl)
  have hs1_26 : s1.getR .x26 = BitVec.ofNat 32 (19 - i) := by
    rw [hs1R]
    fstep
    rw [hx26]
    simpa [show 20 - i - 1 = 19 - i by omega] using bv32_dec_ofNat (20 - i) 0 (by omega) (by omega)
  have hs1_2 : s1.getR .x2 = w32 972 := by rw [hs1R, execOpsPure_getR_of_noWrite _ s _ rfl, hsp]
  have hs1_7 : s1.getR .x7 = 30#32 := by
    rw [hs1R]
    fstep
  have hs1m : s1.mem = s.mem := hs1m0.trans (execOpsPure_mem_of_noMem _ s rfl)
  have hs1f : FifosEq s1 s := hs1f0.trans (execOpsPure_fifos_of_noFifo _ s rfl)
  have ⟨s2, hBr, hs2⟩ :=
    sg_step cid 15 (by decide) 0x65c (.bne .x26 .x0 6#32) 4 s1 rfl rfl hs1pc trivial
  have hs2R : ∀ r, s2.getR r = s1.getR r := fun r => by
    rw [hs2]
    rfl
  have hs2m : s2.mem = s.mem := by rw [hs2, execFastOp_mem_of_noMem _ _ _ _ _ rfl, hs1m]
  have hs2f : FifosEq s2 s :=
    (hs2.symm ▸ execFastOp_fifos_of_noFifo cid {} (.bne .x26 .x0 6#32) 4 s1 rfl).trans hs1f
  have ⟨s3, hMid, hs3pc, hs3_2, hs3_26, hs3_7, hs3m, hs3f⟩ :
      ∃ s3, Core1Pure cid (if i < 19 then [] else [0x00000660#32]) s2 s3 ∧
        s3.pc = 0x00000662#32 ∧ s3.getR .x2 = w32 972 ∧
        s3.getR .x26 = BitVec.ofNat 32 (19 - i) ∧ s3.getR .x7 = BitVec.ofNat 32 n ∧
        s3.mem = s.mem ∧ FifosEq s3 s := by
    by_cases hlt : i < 19
    · have hne : (BitVec.ofNat 32 (19 - i) != 0#32) = true := by
        rw [bne_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 19 - i < 2 ^ 32)] at this
        omega
      refine ⟨s2, by
          simp only [hlt, ↓reduceIte]
          exact Core1Pure.refl cid s2,
        by
          rw [hs2]
          dsimp only [execFastOp]
          rw [hs1_26, core1_getR_x0, hne, hs1pc]
          decide,
        (hs2R .x2).trans hs1_2, (hs2R .x26).trans hs1_26,
        by
          simp only [n, hlt, ↓reduceIte]
          exact (hs2R .x7).trans hs1_7,
        hs2m,
        hs2f⟩
    · have hs2pc : s2.pc = 0x00000660#32 := by
        rw [hs2]
        dsimp only [execFastOp]
        rw [hs1_26, core1_getR_x0, show 19 - i = 0 by omega, hs1pc]
        decide
      have ⟨s3, hLi, hs3⟩ := sg_step cid 16 (by decide) 0x660 (.addi .x7 .x0 20#32) 2 s2 rfl rfl
        hs2pc trivial
      refine ⟨s3, by
          simp only [hlt, ↓reduceIte]
          exact hLi,
        by
          rw [hs3]
          dsimp only [execFastOp]
          rw [hs2pc]
          decide,
        by
          rw [hs3]
          fstep
          exact (hs2R .x2).trans hs1_2,
        by
          rw [hs3]
          fstep
          exact (hs2R .x26).trans hs1_26,
        by
          simp only [n, hlt, ↓reduceIte]
          rw [hs3]
          fstep,
        by rw [hs3, execFastOp_mem_of_noMem _ _ _ _ _ rfl, hs2m],
        (hs3.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 s2 rfl).trans hs2f⟩
  have ⟨s4, hB18, hs4pc, hs4R, hs4m0, hs4f0⟩ :=
    sg_blk cid 18 (by decide) 0x662 3 0x668 _ s3 rfl hs3pc (by
    simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      hs3_2]
    exact ⟨bv32_lw_ready 972 108 (by decide) rfl, bv32_lw_ready 972 72 (by decide) rfl,
      bv32_lw_ready 972 0 (by decide) rfl, trivial⟩)
  have ⟨s', hJ, hpc', hra', hR', hm', hf'⟩ :=
    sg_step_jal cid 17 (by decide) 0x668 0x1d4#32 0x0000083c#32 0x0000066a#32 s4 rfl hs4pc
      (by decide) (by decide)
  refine ⟨s', (((hB17.trans hBr).trans hMid).trans hB18).trans hJ, hpc', hra',
    by rw [hR' .x2 (by decide), hs4R, execOpsPure_getR_of_noWrite _ s3 _ rfl, hs3_2],
    by rw [hR' .x26 (by decide), hs4R, execOpsPure_getR_of_noWrite _ s3 _ rfl, hs3_26],
    by rw [hR' .x7 (by decide), hs4R, execOpsPure_getR_of_noWrite _ s3 _ rfl, hs3_7],
    by
      rw [hR' .x10 (by decide), hs4R]
      fstep
      rw [hs3_2, hs3m, extractWordIdx_add 972 27 (by decide)],
    by
      rw [hR' .x11 (by decide), hs4R]
      fstep
      rw [hs3_2, hs3m, extractWordIdx_add 972 18 (by decide)],
    by
      rw [hR' .x12 (by decide), hs4R]
      fstep
      rw [hs3_2, hs3m, extractWordIdx_add 972 0 (by decide)],
    hm'.trans (hs4m0.trans ((execOpsPure_mem_of_noMem _ s3 rfl).trans hs3m)),
    hf'.trans (hs4f0.trans ((execOpsPure_fifos_of_noFifo _ s3 rfl).trans hs3f))⟩

private theorem sg_round_lim_push (cid : CoreId) (s : FastState) (i : Nat)
    (hi : i < 20) (hpc : s.pc = 0x0000066a#32)
    (hsp : s.getR .x2 = w32 972)
    (hx26 : s.getR .x26 = BitVec.ofNat 32 (19 - i))
    (hf2 : s.f2.entries = []) :
    let s10' := 19 - i
    let lim := min (s10' / 2 + 2) 8
    ∃ s', Core1Pure cid
        (fastBlockPcs (decodeRangeTree core1Tree 0x66a 4) ++ [0x00000674#32] ++
         (if s10' / 2 + 2 < 8 then [] else [0x00000678#32]) ++
         fastBlockPcs (decodeRangeTree core1Tree 0x67a 5) ++ [0x00000684#32]) s s' ∧
      s'.pc = 0x000008a6#32 ∧ s'.getR .x1 = 0x00000686#32 ∧
      s'.getR .x2 = w32 972 ∧ s'.getR .x26 = BitVec.ofNat 32 (19 - i) ∧
      s'.getR .x6 = BitVec.ofNat 32 lim ∧
      s'.getR .x8 = s.getR .x8 ∧ s'.getR .x9 = s.getR .x9 ∧
      s'.getR .x10 = w32 981 ∧
      s'.mem = (s.writeMem (a10 999) (s.getR .x10)).mem ∧
      s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧
      s'.f2.entries = [BitVec.ofNat 32 lim, s.getR .x5, s.getR .x6] ∧
      s'.f3 = s.f3 := by
  intro s10' lim
  have ⟨s1, hB19, hs1pc, hs1R0, hs1m0, hs1f0⟩ := sg_blk cid 19 (by decide) 0x66a 4 0x674 _ s rfl hpc
    (opsReady_of_alu _ _ _ rfl)
  have hs1_6 : s1.getR .x6 = BitVec.ofNat 32 (s10' / 2 + 2) := by
    rw [hs1R0]
    fstep
    rw [hx26]
    exact sg_round_lim_bits s10' (by omega)
  have hs1_14 : s1.getR .x14 = 8#32 := by
    rw [hs1R0]
    fstep
  have hs1R : RegsFrame [.x13, .x6, .x14] s1 s := fun r hr =>
    (hs1R0 r).trans (execOpsPure_getR_frame _ s [.x13, .x6, .x14] rfl r hr)
  have hs1_13 : s1.getR .x13 = s.getR .x6 := by
    rw [hs1R0]
    fstep
  have hs1m : s1.mem = s.mem := hs1m0.trans (execOpsPure_mem_of_noMem _ s rfl)
  have hs1f : FifosEq s1 s := hs1f0.trans (execOpsPure_fifos_of_noFifo _ s rfl)
  have ⟨s2, hBr, hs2⟩ :=
    sg_step cid 18 (by decide) 0x674 (.bltu .x6 .x14 6#32) 4 s1 rfl rfl hs1pc trivial
  have hs2R : ∀ r, s2.getR r = s1.getR r := fun r => by
    rw [hs2]
    rfl
  have hs2m : s2.mem = s.mem := by rw [hs2, execFastOp_mem_of_noMem _ _ _ _ _ rfl, hs1m]
  have hs2f : FifosEq s2 s :=
    (hs2.symm ▸ execFastOp_fifos_of_noFifo cid {} (.bltu .x6 .x14 6#32) 4 s1 rfl).trans hs1f
  have ⟨s3, hMid, hs3pc, hs3_6, hs3R, hs3m, hs3f⟩ :
      ∃ s3, Core1Pure cid (if s10' / 2 + 2 < 8 then [] else [0x00000678#32]) s2 s3 ∧
        s3.pc = 0x0000067a#32 ∧ s3.getR .x6 = BitVec.ofNat 32 lim ∧
        (∀ r, r ≠ .x6 → s3.getR r = s1.getR r) ∧ s3.mem = s.mem ∧ FifosEq s3 s := by
    by_cases hlt : s10' / 2 + 2 < 8
    · have hltB : BitVec.ofNat 32 (s10' / 2 + 2) < 8#32 := by
        show (BitVec.ofNat 32 _).toNat < (8#32 : BitVec 32).toNat
        simp only [BitVec.toNat_ofNat]
        omega
      refine ⟨s2, by
          simp only [hlt, ↓reduceIte]
          exact Core1Pure.refl cid s2,
        by
          rw [hs2]
          dsimp only [execFastOp]
          rw [hs1_6, hs1_14, hs1pc]
          simp only [hltB, ↓reduceIte]
          decide,
        by rw [hs2R, hs1_6, show lim = s10' / 2 + 2 by omega], fun r _ => hs2R r, hs2m, hs2f⟩
    · have hltB : ¬ (BitVec.ofNat 32 (s10' / 2 + 2) < 8#32) := by
        show ¬ ((BitVec.ofNat 32 _).toNat < (8#32 : BitVec 32).toNat)
        simp only [BitVec.toNat_ofNat]
        omega
      have hs2pc : s2.pc = 0x00000678#32 := by
        rw [hs2]
        dsimp only [execFastOp]
        rw [hs1_6, hs1_14, hs1pc]
        simp only [hltB, ↓reduceIte]
        decide
      have ⟨s3, hLi, hs3⟩ := sg_step cid 19 (by decide) 0x678 (.addi .x6 .x0 8#32) 2 s2 rfl rfl
        hs2pc trivial
      refine ⟨s3, by
          simp only [hlt, ↓reduceIte]
          exact hLi,
        by
          rw [hs3]
          dsimp only [execFastOp]
          rw [hs2pc]
          decide,
        by
          rw [hs3]
          fstep
          rw [show lim = 8 by omega],
        fun r hr => by
          rw [hs3, execFastOp_getR_of_ne _ _ _ _ _ r (by simp [FastOp.dstReg?, Ne.symm hr]), hs2R],
        by rw [hs3, execFastOp_mem_of_noMem _ _ _ _ _ rfl, hs2m],
        (hs3.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 s2 rfl).trans hs2f⟩
  have hs3_2 : s3.getR .x2 = w32 972 :=
    (hs3R .x2 (by decide)).trans ((hs1R .x2 (by decide)).trans hsp)
  have hs3_10 : s3.getR .x10 = s.getR .x10 := (hs3R .x10 (by decide)).trans (hs1R .x10 (by decide))
  have hs3_5 : s3.getR .x5 = s.getR .x5 := (hs3R .x5 (by decide)).trans (hs1R .x5 (by decide))
  have hs3_13 : s3.getR .x13 = s.getR .x6 := (hs3R .x13 (by decide)).trans hs1_13
  have ⟨s4, hB20, hs4pc, hs4R, hs4m0, hs4f0⟩ :=
    sg_blk cid 20 (by decide) 0x67a 5 0x684 _ s3 rfl hs3pc (by
    simp only [opsReady, fastOpReady, execOpPure, getFifo_2, f2_writeMem, f2_setFifo_2,
      BioFifo.writable, BioFifo.push, bioFifoDepth, hs3f.2.2.1, hf2, hs3_2]
    exact ⟨bv32_sw_ready 972 108 (by
        rw [core1_imageBytes_eq]
        decide) (by decide) rfl,
      rfl, rfl, rfl, trivial, trivial⟩)
  have ⟨s', hJ, hpc', hra', hR', hm', hf'⟩ :=
    sg_step_jal cid 20 (by decide) 0x684 0x222#32 0x000008a6#32 0x00000686#32 s4 rfl hs4pc
      (by decide) (by decide)
  have hs'_013 : F013Eq s' s :=
    hf'.f013.trans (hs4f0.f013.trans ((execOpsPure_f013_of_noFifo013 _ s3 rfl).trans hs3f.f013))
  refine ⟨s', (((hB19.trans hBr).trans hMid).trans hB20).trans hJ, hpc', hra',
    by rw [hR' .x2 (by decide), hs4R, execOpsPure_getR_of_noWrite _ s3 _ rfl, hs3_2],
    by rw [hR' .x26 (by decide), hs4R, execOpsPure_getR_of_noWrite _ s3 _ rfl,
      hs3R .x26 (by decide), hs1R .x26 (by decide), hx26],
    by rw [hR' .x6 (by decide), hs4R, execOpsPure_getR_of_noWrite _ s3 _ rfl, hs3_6],
    by rw [hR' .x8 (by decide), hs4R, execOpsPure_getR_of_noWrite _ s3 _ rfl,
      hs3R .x8 (by decide), hs1R .x8 (by decide)],
    by rw [hR' .x9 (by decide), hs4R, execOpsPure_getR_of_noWrite _ s3 _ rfl,
      hs3R .x9 (by decide), hs1R .x9 (by decide)],
    by
      rw [hR' .x10 (by decide), hs4R]
      fstep
      rw [hs3_2]
      exact bv32_ptr_add 972 9 (by decide),
    by
      rw [hm', hs4m0]
      fstep
      rw [hs3_2, hs3_10, extractWordIdx_add 972 27 (by decide)]
      funext a
      rw [core1_mem_writeMem_ite, core1_mem_writeMem_ite, hs3m],
    hs'_013.1, hs'_013.2.1,
    by
      rw [hf'.2.2.1, hs4f0.2.2.1]
      fstep
      simp only [BioFifo.push, BioFifo.writable, bioFifoDepth, hs3f.2.2.1, hf2, hs3_6, hs3_5,
        hs3_13]
      rfl,
    hs'_013.2.2⟩

private theorem sg_round_pop_branch (cid : CoreId) (s : FastState) (i lim : Nat)
    (q r : BitVec 32) (hi : i < 20) (hpc : s.pc = 0x0000068a#32)
    (hsp : s.getR .x2 = w32 972)
    (hx26 : s.getR .x26 = BitVec.ofNat 32 (19 - i))
    (hf2 : s.f2.entries = [BitVec.ofNat 32 lim, q, r]) :
    ∃ s', Core1Pure cid
        (fastBlockPcs (decodeRangeTree core1Tree 0x68a 3) ++ [0x00000690#32]) s s' ∧
      s'.pc = (if i < 19 then 0x00000694#32 else 0x000006b0#32) ∧
      s'.getR .x2 = w32 972 ∧ s'.getR .x26 = BitVec.ofNat 32 (19 - i) ∧
      s'.getR .x6 = BitVec.ofNat 32 lim ∧ s'.getR .x8 = q ∧ s'.getR .x9 = r ∧
      s'.mem = s.mem ∧ s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2.entries = [] ∧ s'.f3 = s.f3 := by
  have ⟨s1, hB21, hs1pc, hs1R, hs1m0, hs1f0⟩ :=
    sg_blk cid 21 (by decide) 0x68a 3 0x690 _ s rfl hpc (by
    simp only [opsReady, fastOpReady, execOpPure, getFifo_2, f2_setR, f2_setFifo_2,
      BioFifo.readable, BioFifo.pop, hf2]
    exact ⟨rfl, rfl, rfl, trivial⟩)
  have ⟨s', hBr, hs'⟩ :=
    sg_step cid 23 (by decide) 0x690 (.beq .x26 .x0 0x20#32) 4 s1 rfl rfl hs1pc trivial
  have hs1_26 : s1.getR .x26 = BitVec.ofNat 32 (19 - i) := by
    rw [hs1R, execOpsPure_getR_of_noWrite _ s _ rfl, hx26]
  have hs'_013 : F013Eq s' s :=
    (hs'.symm ▸ execFastOp_f013_of_noFifo013 cid {} _ 4 s1 rfl).trans
      (hs1f0.f013.trans (execOpsPure_f013_of_noFifo013 _ s rfl))
  refine ⟨s', hB21.trans hBr, ?_,
    by rw [hs', execFastOp_getR_of_ne _ _ _ _ _ _ rfl, hs1R, execOpsPure_getR_of_noWrite _ s _ rfl,
      hsp],
    by rw [hs', execFastOp_getR_of_ne _ _ _ _ _ _ rfl, hs1_26],
    by
      rw [hs', execFastOp_getR_of_ne _ _ _ _ _ _ rfl, hs1R]
      fstep
      simp only [BioFifo.pop, hf2],
    by
      rw [hs', execFastOp_getR_of_ne _ _ _ _ _ _ rfl, hs1R]
      fstep
      simp only [BioFifo.pop, hf2],
    by
      rw [hs', execFastOp_getR_of_ne _ _ _ _ _ _ rfl, hs1R]
      fstep
      simp only [BioFifo.pop, hf2],
    by rw [hs', execFastOp_mem_of_noMem _ _ _ _ _ rfl, hs1m0, execOpsPure_mem_of_noMem _ s rfl],
    hs'_013.1, hs'_013.2.1,
    by
      rw [hs', (execFastOp_fifos_of_noFifo cid {} _ 4 s1 rfl).2.2.1, hs1f0.2.2.1]
      fstep
      simp only [BioFifo.pop, hf2],
    hs'_013.2.2⟩
  rw [hs']
  dsimp only [execFastOp]
  rw [hs1_26, core1_getR_x0, hs1pc]
  by_cases hlt : i < 19
  · have hne : (BitVec.ofNat 32 (19 - i) == 0#32) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 19 - i < 2 ^ 32)] at this
      omega
    simp only [hlt, hne, ↓reduceIte]
    decide
  · rw [show 19 - i = 0 by omega]
    simp only [hlt, ↓reduceIte]
    decide

private theorem sg_round_second_half_upd (cid : CoreId) (s : FastState) (lim : Nat)
    (q r : Int) (hlimLo : 2 ≤ lim) (hlimHi : lim ≤ 8)
    (hqr : iabs q + iabs r ≤ 2 ^ 30)
    (houtG :
      iabs ((q * memSignedVal s 990 (lim + 1) + r * memSignedVal s 972 (lim + 1)) / 2 ^ 30) <
        2 ^ (32 * (lim + 1) - 1))
    (hdB : memVal8 s 1000 < 7 * 2 ^ 253) (heB : memVal8 s 1008 < 7 * 2 ^ 253)
    (hpc : s.pc = 0x00000694#32)
    (hsp : s.getR .x2 = w32 972)
    (hx6 : s.getR .x6 = BitVec.ofNat 32 lim)
    (hx8 : s.getR .x8 = BitVec.ofInt 32 q) (hx9 : s.getR .x9 = BitVec.ofInt 32 r)
    (hf2 : s.f2.entries = []) :
    ∃ s6, Core1Pure cid
        (fastBlockPcs (decodeRangeTree core1Tree 0x694 2) ++ [0x00000698#32] ++
         sgUpdateFgPcs lim ++ [0x0000069a#32, 0x0000069c#32] ++ sgUpdateDePcs) s s6 ∧
      s6.pc = 0x0000069e#32 ∧ s6.getR .x2 = w32 972 ∧ s6.getR .x26 = s.getR .x26 ∧
      memSignedVal s6 972 (lim + 1) =
        (q * memSignedVal s 990 (lim + 1) + r * memSignedVal s 972 (lim + 1)) / 2 ^ 30 ∧
      (memVal8 s6 1008 : Int) % p25519 =
        (q * (memVal8 s 1000 : Int) + r * (memVal8 s 1008 : Int)) % p25519 ∧
      memVal8 s6 1008 < 7 * 2 ^ 253 ∧
      (∀ a : BitVec 10, (a.toNat < 972 ∨ 972 + (lim + 1) ≤ a.toNat) →
        (a.toNat < 1008 ∨ 1016 ≤ a.toNat) → s6.mem a = s.mem a) ∧
      s6.f0 = s.f0 ∧ s6.f1 = s.f1 ∧ s6.f2.entries = [BitVec.ofNat 32 lim] ∧ s6.f3 = s.f3 := by
  have ⟨s1, hB22, hs1pc, hs1R, hs1m0, hs1f0⟩ :=
    sg_blk cid 22 (by decide) 0x694 2 0x698 _ s rfl hpc (by
    simp only [opsReady, fastOpReady, getFifo_2, BioFifo.writable, bioFifoDepth, hf2]
    decide)
  have ⟨s2, hJfg, hs2pc, hs2ra, hs2R0, hs2m0, hs2f0⟩ :=
    sg_step_jal cid 24 (by decide) 0x698 0x20e#32 0x000008a6#32 0x0000069a#32 s1 rfl hs1pc
      (by decide) (by decide)
  have hs2m : s2.mem = s.mem := hs2m0.trans (hs1m0.trans (execOpsPure_mem_of_noMem _ s rfl))
  have hs2_013 : F013Eq s2 s :=
    hs2f0.f013.trans (hs1f0.f013.trans (execOpsPure_f013_of_noFifo013 _ s rfl))
  have hs2R : RegsFrame [.x1, .x10] s2 s := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hs2R0 r (by simp [hr.1]), hs1R, execOpsPure_getR_frame _ s [.x10] rfl r (by simp [hr.2])]
  have hs2F : memSignedVal s2 990 (lim + 1) = memSignedVal s 990 (lim + 1) :=
    memSignedVal_congr fun _ _ => congrFun hs2m _
  have hs2G : memSignedVal s2 972 (lim + 1) = memSignedVal s 972 (lim + 1) :=
    memSignedVal_congr fun _ _ => congrFun hs2m _
  have ⟨s3, hFg, h3pc, h3g, h3Fm, h3sp, h3x8, h3x9, h3x26, h3f0, h3f1, h3f2, h3f3⟩ :=
    core1_sg_update_fg_spec cid s2 972 lim q r 0x0000069a#32 (Or.inl rfl) hlimLo hlimHi hqr
      (by rwa [hs2F, hs2G]) (by decide) hs2pc hs2ra
      ((hs2R .x2 (by decide)).trans hsp)
      (by
        rw [hs2R0 .x10 (by decide), hs1R]
        fstep
        exact hsp)
      ((hs2R .x6 (by decide)).trans hx6)
      ((hs2R .x8 (by decide)).trans hx8)
      ((hs2R .x9 (by decide)).trans hx9)
  rw [hs2F, hs2G] at h3g
  have ⟨s5, hAJ, h5pc, h5ra, h5a0, h5R, h5m, h5f⟩ :=
    sg_addi_jal cid 25 26 (by decide) (by decide) 0x69a 0x90#32 0x10a#32 0x000007a6#32 0x0000069e#32
      s3 rfl rfl h3pc (by decide) (by decide) (by decide)
  have hs5_d : memVal8 s5 1000 = memVal8 s 1000 :=
    memVal8_frame (lo := 972) (hi := 972 + (lim + 1)) (by decide) (by omega) fun a ha => by
      rw [h5m, h3Fm a ha, hs2m]
  have hs5_e : memVal8 s5 1008 = memVal8 s 1008 :=
    memVal8_frame (lo := 972) (hi := 972 + (lim + 1)) (by decide) (by omega) fun a ha => by
      rw [h5m, h3Fm a ha, hs2m]
  have ⟨s6, hDe, h6pc, h6eMod, h6eB, h6Fm, h6sp, _, _, h6x26, h6f0, h6f1, h6f2, h6f3⟩ :=
    core1_sg_update_de_spec cid s5 1008 q r 0x0000069e#32 (Or.inl rfl) hqr
      (hs5_d ▸ hdB) (hs5_e ▸ heB) (by decide) h5pc h5ra
      ((h5R .x2 (by decide)).trans h3sp)
      (by
        rw [h5a0, h3sp]
        exact bv32_ptr_add 972 36 (by decide))
      ((h5R .x8 (by decide)).trans h3x8)
      ((h5R .x9 (by decide)).trans h3x9)
  rw [hs5_d, hs5_e] at h6eMod
  have h6G : memSignedVal s6 972 (lim + 1) = memSignedVal s3 972 (lim + 1) :=
    memSignedVal_frame (lo := 1008) (hi := 1016) (by omega) (by omega) fun a ha => by
      rw [h6Fm a ha, h5m]
  refine ⟨s6, by simpa only [List.append_assoc, List.singleton_append] using
      (((hB22.trans hJfg).trans hFg).trans hAJ).trans hDe,
    h6pc, h6sp, h6x26.trans ((h5R .x26 (by decide)).trans (h3x26.trans (hs2R .x26 (by decide)))),
    h6G.trans h3g, h6eMod, h6eB,
    fun a hG hE => by rw [h6Fm a hE, h5m, h3Fm a hG, hs2m],
    h6f0.trans (h5f.1.trans (h3f0.trans hs2_013.1)),
    h6f1.trans (h5f.2.1.trans (h3f1.trans hs2_013.2.1)),
    by rw [h6f2, h5f.2.2.1, h3f2, hs2f0.2.2.1, hs1f0.2.2.1]
       fstep
       simp only [BioFifo.push, BioFifo.writable, bioFifoDepth, hf2, hx6]
       rfl,
    h6f3.trans (h5f.2.2.2.trans (h3f3.trans hs2_013.2.2))⟩

private theorem sg_round_second_half_copy (cid : CoreId) (s6 : FastState) (lim : Nat)
    (hlimLo : 2 ≤ lim) (hlimHi : lim ≤ 8)
    (h6pc : s6.pc = 0x0000069e#32)
    (h6sp : s6.getR .x2 = w32 972)
    (h6f2e : s6.f2.entries = [BitVec.ofNat 32 lim]) :
    ∃ s', Core1Pure cid
        (fastBlockPcs (decodeRangeTree core1Tree 0x69e 4) ++ [0x000006a6#32] ++
         copyWPcs (lim + 1) ++ fastBlockPcs (decodeRangeTree core1Tree 0x6a8 2) ++
         [0x000006ac#32] ++ copyW8Pcs ++ [0x000006ae#32]) s6 s' ∧
      s'.pc = 0x00000658#32 ∧ s'.getR .x2 = w32 972 ∧ s'.getR .x26 = s6.getR .x26 ∧
      memSignedVal s' 990 (lim + 1) = memSignedVal s6 981 (lim + 1) ∧
      memVal8 s' 1000 = memVal8 s6 1016 ∧
      (∀ a : BitVec 10, (a.toNat < 990 ∨ 990 + (lim + 1) ≤ a.toNat) →
        (a.toNat < 1000 ∨ 1008 ≤ a.toNat) → s'.mem a = s6.mem a) ∧
      s'.f0 = s6.f0 ∧ s'.f1 = s6.f1 ∧ s'.f2.entries = [] ∧ s'.f3 = s6.f3 := by
  have ⟨s7, hB23, hs7pc, hs7R, hs7m0, hs7f0⟩ :=
    sg_blk cid 23 (by decide) 0x69e 4 0x6a6 _ s6 rfl h6pc (by
    simp only [opsReady, fastOpReady, execOpPure, getFifo_2, f2_setR, BioFifo.readable, h6f2e]
    exact ⟨trivial, trivial, rfl, trivial, trivial⟩)
  have ⟨s8, hJcw, hs8pc, hs8ra, hs8R0, hs8m0, hs8f0⟩ :=
    sg_step_jal cid 27 (by decide) 0x6a6 0x188#32 0x0000082e#32 0x000006a8#32 s7 rfl hs7pc
      (by decide) (by decide)
  have hs8m : s8.mem = s6.mem := hs8m0.trans (hs7m0.trans (execOpsPure_mem_of_noMem _ s6 rfl))
  have hs8_013 : F013Eq s8 s6 :=
    hs8f0.f013.trans (hs7f0.f013.trans (execOpsPure_f013_of_noFifo013 _ s6 rfl))
  have hs8R : RegsFrame [.x1, .x10, .x11, .x12] s8 s6 := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hs8R0 r (by simp [hr.1]), hs7R,
      execOpsPure_getR_frame _ s6 [.x10, .x11, .x12] rfl r (by simp [hr.2])]
  have ⟨s9, hCw, h9pc, h9cp, h9Fm, h9sp, _, h9x26, _, h9f0, h9f1, h9f2, h9f3⟩ :=
    core1_copy_w_spec cid s8 981 990 (lim + 1) 0x000006a8#32 (by omega) (by omega) (by decide)
      (by omega) (Or.inl (by omega)) hs8pc
      (by
        rw [hs8R0 .x10 (by decide), hs7R]
        fstep
        rw [h6sp]
        exact bv32_ptr_add 972 9 (by decide))
      (by
        rw [hs8R0 .x11 (by decide), hs7R]
        fstep
        rw [h6sp]
        exact bv32_ptr_add 972 18 (by decide))
      (by
          rw [hs8R0 .x12 (by decide), hs7R]
          fstep
          simp only [BioFifo.pop, h6f2e]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega)
      hs8ra (by decide)
  have h9sp' : s9.getR .x2 = w32 972 := h9sp.trans ((hs8R .x2 (by decide)).trans h6sp)
  have ⟨s10, hB24, hs10pc, hs10R, hs10m0, hs10f0⟩ :=
    sg_blk cid 24 (by decide) 0x6a8 2 0x6ac _ s9 rfl h9pc
    (opsReady_of_alu _ _ _ rfl)
  have ⟨s11, hJcw8, hs11pc, hs11ra, hs11R0, hs11m0, hs11f0⟩ :=
    sg_step_jal cid 28 (by decide) 0x6ac 0x180#32 0x0000082c#32 0x000006ae#32 s10 rfl hs10pc
      (by decide) (by decide)
  have hs11m : s11.mem = s9.mem := hs11m0.trans (hs10m0.trans (execOpsPure_mem_of_noMem _ s9 rfl))
  have hs11f : FifosEq s11 s9 := hs11f0.trans (hs10f0.trans (execOpsPure_fifos_of_noFifo _ s9 rfl))
  have hs11R : RegsFrame [.x1, .x10, .x11] s11 s9 := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hs11R0 r (by simp [hr.1]), hs10R,
      execOpsPure_getR_frame _ s9 [.x10, .x11] rfl r (by simp [hr.2])]
  have ⟨s12, hCw8, h12pc, h12cp, h12Fm, h12sp, _, h12x26, _, h12f0, h12f1, h12f2, h12f3⟩ :=
    core1_copy_w8_spec cid s11 1016 1000 0x000006ae#32 (by decide) (by decide) (by decide)
      (Or.inr (by decide)) hs11pc
      (by
        rw [hs11R0 .x10 (by decide), hs10R]
        fstep
        rw [h9sp']
        exact bv32_ptr_add 972 44 (by decide))
      (by
        rw [hs11R0 .x11 (by decide), hs10R]
        fstep
        rw [h9sp']
        exact bv32_ptr_add 972 28 (by decide))
      hs11ra (by decide)
  have hJback := sg_ctrl_step cid 29 (by decide) 0x6ae (.jal .x0 0xffffffaa#32) 2 s12 rfl rfl h12pc
    trivial
  have hJbackEq : execFastOp cid {} (.jal .x0 0xffffffaa#32) 2 s12 =
      { s12 with pc := 0x00000658#32 } := by
    dsimp only [execFastOp, FastState.setR]
    rw [h12pc]
    congr 1
  rw [hJbackEq] at hJback
  refine ⟨{ s12 with pc := 0x00000658#32 },
    by simpa only [List.append_assoc] using
      ((((hB23.trans hJcw).trans hCw).trans hB24).trans hJcw8).trans (hCw8.trans hJback),
    rfl,
    (getR_with_pc ..).trans (h12sp.trans ((hs11R .x2 (by decide)).trans h9sp')),
    (getR_with_pc ..).trans (h12x26.trans ((hs11R .x26 (by decide)).trans
      (h9x26.trans (hs8R .x26 (by decide))))),
    memSignedVal_congr_base fun k hk => by
      rw [mem_with_pc, h12Fm _ (by
        simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 990 + k < 1024)]
        omega),
        hs11m, h9cp k hk, hs8m],
    by rw [memVal8_with_pc, memVal8, h12cp]
       exact memVal8_frame (lo := 990) (hi := 990 + (lim + 1)) (by decide) (by omega) fun a ha => by
         rw [hs11m, h9Fm a ha, hs8m],
    fun a hF hD => by rw [mem_with_pc, h12Fm a hD, hs11m, h9Fm a hF, hs8m],
    (f0_with_pc ..).trans (h12f0.trans (hs11f.1.trans (h9f0.trans hs8_013.1))),
    (f1_with_pc ..).trans (h12f1.trans (hs11f.2.1.trans (h9f1.trans hs8_013.2.1))),
    by rw [f2_with_pc, h12f2, hs11f.2.2.1, h9f2, hs8f0.2.2.1, hs7f0.2.2.1]
       fstep
       simp only [BioFifo.pop, h6f2e],
    (f3_with_pc ..).trans (h12f3.trans (hs11f.2.2.2.trans (h9f3.trans hs8_013.2.2)))⟩

private theorem sg_round_second_half (cid : CoreId) (s : FastState) (lim : Nat)
    (q r : Int) (hlimLo : 2 ≤ lim) (hlimHi : lim ≤ 8)
    (hqr : iabs q + iabs r ≤ 2 ^ 30)
    (houtG :
      iabs ((q * memSignedVal s 990 (lim + 1) + r * memSignedVal s 972 (lim + 1)) / 2 ^ 30) <
        2 ^ (32 * (lim + 1) - 1))
    (hdB : memVal8 s 1000 < 7 * 2 ^ 253) (heB : memVal8 s 1008 < 7 * 2 ^ 253)
    (hpc : s.pc = 0x00000694#32)
    (hsp : s.getR .x2 = w32 972)
    (hx6 : s.getR .x6 = BitVec.ofNat 32 lim)
    (hx8 : s.getR .x8 = BitVec.ofInt 32 q) (hx9 : s.getR .x9 = BitVec.ofInt 32 r)
    (hf2 : s.f2.entries = []) :
    ∃ s', Core1Pure cid
        (fastBlockPcs (decodeRangeTree core1Tree 0x694 2) ++ [0x00000698#32] ++
         sgUpdateFgPcs lim ++ [0x0000069a#32, 0x0000069c#32] ++ sgUpdateDePcs ++
         fastBlockPcs (decodeRangeTree core1Tree 0x69e 4) ++ [0x000006a6#32] ++
         copyWPcs (lim + 1) ++ fastBlockPcs (decodeRangeTree core1Tree 0x6a8 2) ++
         [0x000006ac#32] ++ copyW8Pcs ++ [0x000006ae#32]) s s' ∧
      s'.pc = 0x00000658#32 ∧ s'.getR .x2 = w32 972 ∧ s'.getR .x26 = s.getR .x26 ∧
      memSignedVal s' 972 (lim + 1) =
        (q * memSignedVal s 990 (lim + 1) + r * memSignedVal s 972 (lim + 1)) / 2 ^ 30 ∧
      memSignedVal s' 990 (lim + 1) = memSignedVal s 981 (lim + 1) ∧
      s'.mem (a10 999) = s.mem (a10 999) ∧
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
  have hE' : memVal8 s' 1008 = memVal8 s6 1008 :=
    memVal8_frame (lo := 990) (hi := 1008) (by decide) (by omega) fun a ha =>
      hFm' a (by omega) (by omega)
  refine ⟨s', by simpa only [List.append_assoc] using h1.trans h2, hpc', hsp', hx26'.trans h6x26,
    (memSignedVal_frame (lo := 990) (hi := 1008) (by omega) (by omega) fun a ha =>
      hFm' a (by omega) (by omega)).trans h6g,
    hF'.trans (memSignedVal_congr fun k hk => by
      have hlt : 981 + k < 1024 := by omega
      exact h6Fm _ (by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          omega)
        (by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          omega)),
    by rw [hFm' _ (by
        simp only [a10, BitVec.toNat_ofNat]
        omega) (by decide),
           h6Fm _ (by
               simp only [a10, BitVec.toNat_ofNat]
               omega) (by decide)],
    hD'.trans (memVal8_frame (lo := 972) (hi := 1016) (by decide) (by omega) fun a ha =>
      h6Fm a (by omega) (by omega)),
    hE'.symm ▸ h6eMod, hE'.symm ▸ h6eB,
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
  have hzModNe : z % p25519 ≠ 0 := by
    rw [hzMod]
    exact hz0
  let n := if i < 19 then 30 else 20
  let s10' := 19 - i
  let lim := min (s10' / 2 + 2) 8
  have hlimLo : 2 ≤ lim := by
    dsimp only [lim]
    omega
  have hlimHi : lim ≤ 8 := by
    dsimp only [lim]
    omega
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
    have h := congrArg Prod.fst hInvS.2.2
    simpa [DivstepMat.apply] using h
  have hMatG : mS.q * fi + mS.r * gi = 2 ^ n * gN := by
    have h := congrArg Prod.snd hInvS.2.2
    simpa [DivstepMat.apply] using h
  have hAdd := divstep2Iter_add (30 * i) n 1 p25519 (z : Int)
  rw [hItI] at hAdd
  dsimp only at hAdd
  rw [hItS] at hAdd
  dsimp only at hAdd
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
    (by
      dsimp only [n]
      split <;> omega) (by
        dsimp only [n]
        split <;> omega)
    hPrI.1 hPrI.2.2.1 hDelB (by decide) hHpc hHra (hHx10.trans hdel) hA1 hA2 hHx7
  rw [hItS] at hDiv
  rcases hDiv with ⟨sD, hDivExec, hDpc, hDx10, hDx8, hDx9, hDx5, hDx6, hDsp, hDx26,
    hDm, hDf0, hDf1, hDf2, hDf3⟩
  -- 2. `lim` calc + push `[lim, q, r]` + `jal sg_update_fg` (`f_new`)
  have ⟨sL, hLim, hLpc, hLra, hLsp, hLx26, hLx6, hLx8, hLx9, hLx10, hLm, hLf0, hLf1, hLf2, hLf3⟩ :=
    sg_round_lim_push cid sD i hi hDpc (hDsp.trans hHsp) (hDx26.trans hHx26)
      (by
        rw [hDf2, hHf2]
        exact hf2)
  have hLmF : memSignedVal sL 990 (lim + 1) = fi :=
    (memSignedVal_congr fun k hk => by
      rw [hLm, core1_mem_writeMem_ite,
        ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by decide) (by omega))),
        hDm, hHm]).trans hF
  have hLmG : memSignedVal sL 972 (lim + 1) = gi :=
    (memSignedVal_congr fun k hk => by
      rw [hLm, core1_mem_writeMem_ite,
        ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by decide) (by omega))),
        hDm, hHm]).trans hG
  have huvB : iabs mS.u + iabs mS.v ≤ 2 ^ 30 := by
    have h1 := hPrS.2.2.2.2.2.1
    have h2 : (2 : Int) ^ n ≤ 2 ^ 30 := int_pow2_mono (by
      dsimp only [n]
      split <;> omega)
    omega
  have hqrB : iabs mS.q + iabs mS.r ≤ 2 ^ 30 := by
    have h1 := hPrS.2.2.2.2.2.2
    have h2 : (2 : Int) ^ n ≤ 2 ^ 30 := int_pow2_mono (by
      dsimp only [n]
      split <;> omega)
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
      have h590 : 30 * i + n = safeGcdSteps590 := by
        unfold safeGcdSteps590
        omega
      rw [h590] at hAdd
      have hconv := hSG.converges z hzModNe dN fN gN (mS.mul mi) (by
        rw [hzMod]
        exact hAdd)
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
      have h30 : 30 * j = 30 * i + n := by
        simp [n, hlt]
        omega
      rw [hzMod, h30, hAdd] at hBnd
      have hpow : (2 : Int) ^ (32 * (min ((19 - j) / 2 + 2) 8 + 1) - 1) ≤
          2 ^ (32 * (lim + 1) - 1) := int_pow2_mono (by
            dsimp only [lim, s10']
            omega)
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
  have ⟨sJ1, hAJ, hJ1pc, hJ1ra, hJ1a0, hJ1R, hJ1m, hJ1f⟩ :=
    sg_addi_jal cid 21 22 (by decide) (by decide) 0x686 0xb0#32 0x11e#32 0x000007a6#32 0x0000068a#32
      sF rfl rfl hFpc (by decide) (by decide) (by decide)
  have hsJ1_de : ∀ a : BitVec 10, 1000 ≤ a.toNat → a.toNat < 1016 → sJ1.mem a = s.mem a :=
    fun a h1 h2 => by
      rw [hJ1m, hFFm a (by omega), hLm, core1_mem_writeMem_ite]
      have hne : a ≠ a10 999 := fun he => by
        rw [he] at h1
        simp [a10] at h1
      simp only [hne, ↓reduceIte, hDm, hHm]
  have hsJ1_d : memVal8 sJ1 1000 = memVal8 s 1000 :=
    congrArg limbs32Val <| memSlice8_congr fun k hk => hsJ1_de _
      (by
        simp only [BitVec.toNat_ofNat]
        omega) (by
            simp only [BitVec.toNat_ofNat]
            omega)
  have hsJ1_e : memVal8 sJ1 1008 = memVal8 s 1008 :=
    congrArg limbs32Val <| memSlice8_congr fun k hk => hsJ1_de _
      (by
        simp only [BitVec.toNat_ofNat]
        omega) (by
            simp only [BitVec.toNat_ofNat]
            omega)
  have ⟨sDe, hDeF, hDepc, hDeMod, hDeB, hDeFm, hDesp, _, _, hDex26, hDef0, hDef1, hDef2, hDef3⟩ :=
    core1_sg_update_de_spec cid sJ1 1016 mS.u mS.v 0x0000068a#32 (Or.inr rfl) huvB
      (hsJ1_d ▸ hDb) (hsJ1_e ▸ hEb) (by decide) hJ1pc hJ1ra
      ((hJ1R .x2 (by decide)).trans hFsp)
      (by
        rw [hJ1a0, hFsp]
        exact bv32_ptr_add 972 44 (by decide))
      ((hJ1R .x8 (by decide)).trans hFx8)
      ((hJ1R .x9 (by decide)).trans hFx9)
  rw [hsJ1_d, hsJ1_e] at hDeMod
  have hModPair := divstep2Iter_mod_de p25519 mS.u mS.v mS.q mS.r (memVal8 s 1000) (memVal8 s 1008)
    mi (inv2_590 : Int) hDmod hEmod
  rw [hModPair.1] at hDeMod
  -- 5. Pop `[lim, q, r]` + `beqz s10, .Lsg_done`
  have hDef2e : sDe.f2.entries = [BitVec.ofNat 32 lim, BitVec.ofInt 32 mS.q,
    BitVec.ofInt 32 mS.r] := by rw [hDef2, hJ1f.2.2.1, hFf2, hLf2, hDx5, hDx6]
  have hDex26' : sDe.getR .x26 = BitVec.ofNat 32 (19 - i) :=
    hDex26.trans ((hJ1R .x26 (by decide)).trans (hFx26.trans hLx26))
  have ⟨sP, hPop, hPpc, hPsp, hPx26, hPx6, hPx8, hPx9, hPm, hPf0, hPf1, hPf2, hPf3⟩ :=
    sg_round_pop_branch cid sDe i lim (BitVec.ofInt 32 mS.q) (BitVec.ofInt 32 mS.r) hi hDepc
      hDesp hDex26' hDef2e
  have hFirst :=
    (((((hHead.trans hDivExec).trans hLim).trans hFgF).trans hAJ).trans hDeF).trans hPop
  have hPf0' : sP.f0 = fs0.f0 := by rw [hPf0, hDef0, hJ1f.1, hFf0, hLf0, hDf0, hHf0, hf0]
  have hPf1' : sP.f1 = fs0.f1 := by rw [hPf1, hDef1, hJ1f.2.1, hFf1, hLf1, hDf1, hHf1, hf1]
  have hPf3' : sP.f3 = fs0.f3 := by rw [hPf3, hDef3, hJ1f.2.2.2, hFf3, hLf3, hDf3, hHf3, hf3]
  have hPLow : ∀ a : BitVec 10, a.toNat < 972 → sP.mem a = fs0.mem a := fun a ha => by
    rw [hPm, hDeFm a (by omega), hJ1m, hFFm a (by omega), hLm, core1_mem_writeMem_ite]
    have hne : a ≠ a10 999 := fun heq => by
      rw [heq, a10, BitVec.toNat_ofNat] at ha
      omega
    simp only [hne, ↓reduceIte, hDm, hHm, hLow a ha]
  have hPFnew : memSignedVal sP 981 (lim + 1) = if i < 19 then fN else (if fN < 0 then -1 else 0) :=
    (memSignedVal_frame (lo := 1016) (hi := 1024) (by omega) (by omega) fun a ha => by
      rw [hPm, hDeFm a ha, hJ1m]).trans hFval
  -- Branch on `i < 19` vs `i = 19`
  by_cases hlt : i < 19
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hPF : memSignedVal sP 990 (lim + 1) = fi :=
      (memSignedVal_congr fun k hk => by
        have hlt1 : 990 + k < 1024 := by omega
        rw [hPm, hDeFm _ (by
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
            omega),
          hJ1m, hFFm _ (by
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
              omega)]).trans hLmF
    have hPG : memSignedVal sP 972 (lim + 1) = gi :=
      (memSignedVal_congr fun k hk => by
        have hlt1 : 972 + k < 1024 := by omega
        rw [hPm, hDeFm _ (by
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
            omega),
          hJ1m, hFFm _ (by
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
              omega)]).trans hLmG
    have hGnewEq : (mS.q * fi + mS.r * gi) / 2 ^ 30 = gN := by
      have hn30 : n = 30 := by simp [n, hlt]
      rw [hn30] at hMatG
      rw [hMatG, Int.mul_ediv_cancel_left _ (by decide)]
    obtain ⟨j, hj⟩ : ∃ j, j = i + 1 := ⟨_, rfl⟩
    have hBndNext := divstep2_round_limb_bound hSG hzModNe j (by omega)
    have h30j : 30 * j = 30 * i + n := by
      simp [n, hlt]
      omega
    rw [hzMod, h30j, hAdd] at hBndNext
    have houtG : iabs ((mS.q * memSignedVal sP 990 (lim + 1) +
      mS.r * memSignedVal sP 972 (lim + 1)) / 2 ^ 30) < 2 ^ (32 * (lim + 1) - 1) := by
      rw [hPF, hPG, hGnewEq]
      exact Int.lt_of_lt_of_le hBndNext.2 (int_pow2_mono (by
          dsimp only [lim, s10']
          omega))
    have hPd : memVal8 sP 1000 = memVal8 s 1000 :=
      (memVal8_frame (lo := 1016) (hi := 1024) (by decide) (by decide) fun a ha => by
        rw [hPm, hDeFm a ha]).trans hsJ1_d
    have hPe : memVal8 sP 1008 = memVal8 s 1008 :=
      (memVal8_frame (lo := 1016) (hi := 1024) (by decide) (by decide) fun a ha => by
        rw [hPm, hDeFm a ha]).trans hsJ1_e
    have ⟨s', hSec, h'pc, h'sp, h'x26, h'G, h'F, h'del, h'D, h'Emod, h'Eb, h'Low, h'f0, h'f1, h'f2,
      h'f3⟩ :=
      sg_round_second_half cid sP lim mS.q mS.r hlimLo hlimHi hqrB houtG
        (hPd ▸ hDb) (hPe ▸ hEb) (by simpa [hlt] using hPpc) hPsp hPx6 hPx8 hPx9 hPf2
    refine ⟨s', by simpa only [sgRoundPcs, n, s10', lim, hlt, ↓reduceIte, List.append_assoc,
        List.cons_append, List.nil_append] using hFirst.trans hSec, ⟨?_⟩⟩
    intro d' f' g' m' hNext
    rw [← hj, h30j, hAdd] at hNext
    cases hNext
    let L' := min ((19 - (i + 1)) / 2 + 2) 8 + 1
    have hL'eq : L' = min ((19 - j) / 2 + 2) 8 + 1 := by simp [L', hj]
    have hL'le : L' ≤ lim + 1 := by
      dsimp only [L', lim, s10']
      omega
    have hL'pos : 1 ≤ L' := by
      dsimp only [L']
      omega
    have hF1 : memSignedVal s' 990 (lim + 1) = fN := by
      rw [h'F, hPFnew, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hG1 : memSignedVal s' 972 (lim + 1) = gN := by rw [h'G, hPF, hPG, hGnewEq]
    have h'del' : s'.mem (a10 999) = BitVec.ofInt 32 (-(dN + 1) / 2) := by
      rw [h'del, hPm, hDeFm _ (by decide), hJ1m, hFFm _ (by
          simp only [a10, BitVec.toNat_ofNat]
          omega),
        hLm, core1_mem_writeMem_ite]
      simp only [↓reduceIte, hDx10]
    have h'Dval : memVal8 s' 1000 = memVal8 sDe 1016 := by
      rw [h'D]
      exact memVal8_eq_of_memSlice8 _ _ _ _ (by simp only [memSlice8, hPm])
    refine ⟨h'pc, h'sp, by rw [h'x26, hPx26, show 20 - (i + 1) = 19 - i by omega], h'del',
      hF1 ▸ memSignedVal_shrink hL'pos hL'le (by
          rw [hF1, ← hj]
          exact hBndNext.1),
      hG1 ▸ memSignedVal_shrink hL'pos hL'le (by
          rw [hG1, ← hj]
          exact hBndNext.2),
      h'Dval.symm ▸ hDeMod, h'Dval.symm ▸ hDeB,
      by
        rw [h'Emod, hPd, hPe]
        exact hModPair.2,
      h'Eb,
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
    have hconv := hSG.converges z hzModNe dN fN gN (mS.mul mi) (by
        rw [hzMod]
        exact hAdd)
    have hlim2 : lim + 1 = 3 := by
      dsimp only [lim, s10']
      omega
    have hPD : memVal8 sP 1016 = memVal8 sDe 1016 :=
      memVal8_eq_of_memSlice8 _ _ _ _ (by simp only [memSlice8, hPm])
    refine ⟨sP, by simpa only [sgRoundPcs, n, s10', lim, hlt, ↓reduceIte, List.append_assoc,
        List.cons_append, List.nil_append] using hFirst,
      by simpa [hlt] using hPpc, hPsp, hPD.symm ▸ hDeMod,
      by rw [← hlim2, hPFnew, ite_eq_right_of_eq_false _ _ (eq_false hlt)],
      hconv.1, hPLow, hPf0', hPf1', hPf2, hPf3'⟩

/-! ## 3. `.Lsg_done` Epilogue (`0x6b0..0x6ca`) & Full `core1_safegcd_spec` -/

private theorem sg_done_spec (cid : CoreId) (s : FastState) (f590 mv : Int)
    (hf590 : f590 = 1 ∨ f590 = -1)
    (hpc : s.pc = 0x000006b0#32)
    (hsp : s.getR .x2 = w32 972)
    (hDmod : (memVal8 s 1016 : Int) % p25519 = (mv * (inv2_590 : Int)) % p25519)
    (hFsign : memSignedVal s 981 3 = if f590 < 0 then -1 else 0)
    (hf2 : s.f2.entries = []) :
    ∃ s', Core1Pure cid sgDonePcs s s' ∧
      s'.pc = 0x000006cc#32 ∧ s'.getR .x2 = w32 984 ∧
      memVal8 s' 1016 % p25519 = modP ((if f590 < 0 then -1 else 1) * mv * (inv2_590 : Int)) ∧
      (∀ a : BitVec 10, a.toNat < 972 → s'.mem a = s.mem a) ∧
      s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2.entries = [] ∧ s'.f3 = s.f3 := by
  -- 1. `0x6b0..0x6b2`: `fe_freeze` (`1016`)
  have ⟨s2, hAJ1, h2pc, h2ra, h2a0, h2R, h2m, h2f⟩ :=
    sg_addi_jal cid 30 31 (by decide) (by decide) 0x6b0 0xb0#32 0x58#32 0x0000070a#32 0x000006b4#32
      s rfl rfl hpc (by decide) (by decide) (by decide)
  have hs2sp : s2.getR .x2 = w32 972 := (h2R .x2 (by decide)).trans hsp
  have ⟨s3, hFrz, h3pc, h3val, h3lt, _, h3f2, h3Fm, h3sp, _, _, h3f0, h3f1, h3f3⟩ :=
    core1_fe_freeze_spec cid s2 1016 0x000006b4#32 (by decide) (by decide) h2pc
      (by
        rw [h2a0, hsp]
        exact bv32_ptr_add 972 44 (by decide))
      (by rw [h2f.2.2.1, hf2]) h2ra (by decide)
  rw [show memVal8 s2 1016 = memVal8 s 1016 from
    memVal8_eq_of_memSlice8 _ _ _ _ (by simp only [memSlice8, h2m])] at h3val
  -- 2. `0x6b4..0x6b6`: `init_p` (`990`)
  have ⟨s5, hAJ2, h5pc, h5ra, h5a0, h5R, h5m, h5f⟩ :=
    sg_addi_jal cid 32 33 (by decide) (by decide) 0x6b4 0x48#32 0x160#32 0x00000816#32 0x000006b8#32
      s3 rfl rfl h3pc (by decide) (by decide) (by decide)
  have hs5sp : s5.getR .x2 = w32 972 := (h5R .x2 (by decide)).trans (h3sp.trans hs2sp)
  have ⟨s6, hInitP, h6pc, _, h6p, h6Fm, h6sp, _, _, _, h6f0, h6f1, h6f2, h6f3⟩ :=
    core1_init_p_spec cid s5 990 0x000006b8#32 (by decide) (by decide) h5pc
      (by
        rw [h5a0, h3sp, hs2sp]
        exact bv32_ptr_add 972 18 (by decide)) h5ra (by decide)
  have hs6sp' : s6.getR .x2 = w32 972 := h6sp.trans hs5sp
  -- 3. `0x6b8..0x6be`: `fe_sub` (`1000 := 990 - 1016`)
  have ⟨s7, hB25, hs7pc, hs7R, hs7m0, hs7f0⟩ := sg_blk cid 25 (by decide) 0x6b8 3 0x6be _ s6 rfl
    h6pc (opsReady_of_alu _ _ _ rfl)
  have ⟨s8, h8, hs8pc, hs8ra, hs8R0, hs8m0, hs8f0⟩ :=
    sg_step_jal cid 34 (by decide) 0x6be 0xfffff9b6#32 0x00000074#32 0x000006c0#32 s7 rfl hs7pc
      (by decide) (by decide)
  have hs8m : s8.mem = s6.mem := hs8m0.trans (hs7m0.trans (execOpsPure_mem_of_noMem _ s6 rfl))
  have hs8f : FifosEq s8 s6 := hs8f0.trans (hs7f0.trans (execOpsPure_fifos_of_noFifo _ s6 rfl))
  have hs8sp : s8.getR .x2 = w32 972 := by
    rw [hs8R0 .x2 (by decide), hs7R, execOpsPure_getR_of_noWrite _ s6 _ rfl, hs6sp']
  have hs8a0 : s8.getR .x10 = w32 1000 := by
    rw [hs8R0 .x10 (by decide), hs7R]
    fstep
    rw [hs6sp']
    exact bv32_ptr_add 972 28 (by decide)
  have hs8a2 : s8.getR .x12 = w32 1016 := by
    rw [hs8R0 .x12 (by decide), hs7R]
    fstep
    rw [hs6sp']
    exact bv32_ptr_add 972 44 (by decide)
  have ⟨s9, hSub, h9pc, h9sub, h9Fm, h9sp, _, h9x10, _, h9x12, _, _, h9f0, h9f1, h9f2, h9f3⟩ :=
    core1_fe_sub_spec cid s8 1000 990 1016 0x000006c0#32 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (Or.inr (by decide)))
        (Or.inr (Or.inl (by decide)))
      hs8pc hs8a0
      (by
        rw [hs8R0 .x11 (by decide), hs7R]
        fstep
        rw [hs6sp']
        exact bv32_ptr_add 972 18 (by decide))
      hs8a2 hs8ra (by decide)
  -- 4. `0x6c0`: `push8_x18` + `0x6c2..0x6c8`: mask + `frz_cmov` + `0x6ca`: `addi sp, 48`
  have ⟨s10, h10, hs10pc, hs10ra, hs10R, hs10m, hs10f⟩ :=
    sg_step_jal cid 35 (by decide) 0x6c0 0xfffffa1a#32 0x000000da#32 0x000006c2#32 s9 rfl h9pc
      (by decide) (by decide)
  have ⟨s11, hPush, h11pc, h11f2, h11sp, _, _, _, h11x12, _, _, h11f0, h11f1, h11f3, h11m⟩ :=
    core1_push8_x18_spec cid s10 1000 0x000006c2#32 hs10pc
      ((hs10R .x10 (by decide)).trans (h9x10.trans hs8a0)) hs10ra (by decide) (by decide)
      (by rw [hs10f.2.2.1, h9f2, hs8f.2.2.1, h6f2, h5f.2.2.1, h3f2])
  have hs11sp' : s11.getR .x2 = w32 972 :=
    h11sp.trans ((hs10R .x2 (by decide)).trans (h9sp.trans hs8sp))
  have hs11x12' : s11.getR .x12 = w32 1016 :=
    h11x12.trans ((hs10R .x12 (by decide)).trans (h9x12.trans hs8a2))
  have ⟨s12, hB26, hs12pc, hs12R, hs12m0, hs12f0⟩ := sg_blk cid 26 (by decide) 0x6c2 3 0x6c8 _ s11
    rfl h11pc (by
      simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
        hs11sp']
      exact ⟨trivial, bv32_lw_ready 972 44 (by decide) rfl, trivial, trivial⟩)
  have ⟨s13, h13, hs13pc, hs13ra, hs13R0, hs13m0, hs13f0⟩ :=
    sg_step_jal cid 36 (by decide) 0x6c8 0x94#32 0x0000075c#32 0x000006ca#32 s12 rfl hs12pc
      (by decide) (by decide)
  have hs13m : s13.mem = s11.mem := hs13m0.trans (hs12m0.trans (execOpsPure_mem_of_noMem _ s11 rfl))
  have hs13f : FifosEq s13 s11 :=
    hs13f0.trans (hs12f0.trans (execOpsPure_fifos_of_noFifo _ s11 rfl))
  let mask : BitVec 32 := if f590 < 0 then 0xffffffff#32 else 0#32
  have hMaskEq : (s11.mem (a10 983)).sshiftRight 31 = mask := by
    rw [h11m, hs10m, h9Fm _ (by decide), hs8m, h6Fm _ (by decide), h5m, h3Fm _ (by decide), h2m]
    have h1 := memSignedVal3_top_sign s 981 (if f590 < 0 then -1 else 0) hFsign
      (by rcases hf590 with rfl | rfl <;> decide)
    rcases hf590 with rfl | rfl <;> simpa [mask] using h1
  have hs13sp : s13.getR .x2 = w32 972 := by
    rw [hs13R0 .x2 (by decide), hs12R, execOpsPure_getR_of_noWrite _ s11 _ rfl, hs11sp']
  have ⟨s14, hCmov, h14pc, h14sl, _, _, h14f2, h14Fm, h14sp, _, _, _, h14f0, h14f1, h14f3⟩ :=
    core1_frz_cmov_spec cid s13 1016 (memSlice8 s10 1000) mask 0x000006ca#32 (by decide) (by decide)
      (by simp [memSlice8]) (by
          dsimp only [mask]
          split <;> simp) hs13pc
      (by
        rw [hs13R0 .x10 (by decide), hs12R]
        fstep
        exact hs11x12')
      (by
        rw [hs13R0 .x8 (by decide), hs12R]
        fstep
        rw [hs11sp', extractWordIdx_add 972 11 (by decide), hMaskEq])
      (by rw [hs13f.2.2.1, h11f2]) hs13ra (by decide)
  have ⟨s', h15, hs'⟩ := sg_step cid 37 (by decide) 0x6ca (.addi .x2 .x2 0x30#32) 2 s14 rfl rfl
    h14pc trivial
  have hs'm : s'.mem = s14.mem := by rw [hs', execFastOp_mem_of_noMem _ _ _ _ _ rfl]
  have hs'f : FifosEq s' s14 := hs'.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 s14 rfl
  -- Algebraic result
  have hValRes : memVal8 s' 1016 % p25519 =
      modP ((if f590 < 0 then -1 else 1) * mv * (inv2_590 : Int)) := by
    have hpEq : LeanQbe.T.Examples.Crypto.Ed25519.p25519 = p25519 := rfl
    rw [hpEq] at h3val h3lt h6p h9sub
    have hSl' : memSlice8 s' 1016 = if mask =
      0#32 then memSlice8 s13 1016 else memSlice8 s10 1000 := by
      simp only [memSlice8, hs'm]
      exact h14sl
    have h13eq3 : memVal8 s13 1016 = memVal8 s3 1016 :=
      memVal8_frame (lo := 990) (hi := 1008) (by decide) (by decide) fun a ha => by
        rw [hs13m, h11m, hs10m, h9Fm a (by omega), hs8m, h6Fm a (by omega), h5m]
    have h8eq3 : memVal8 s8 1016 = memVal8 s3 1016 :=
      memVal8_frame (lo := 990) (hi := 998) (by decide) (by decide) fun a ha => by
        rw [hs8m, h6Fm a ha, h5m]
    have h8eqP : memVal8 s8 990 = p25519 := by
      rw [← h6p]
      exact memVal8_eq_of_memSlice8 _ _ _ _ (by simp only [memSlice8, hs8m])
    have h10eq9 : memVal8 s10 1000 = memVal8 s9 1000 :=
      memVal8_eq_of_memSlice8 _ _ _ _ (by simp only [memSlice8, hs10m])
    have hS3mod : (memVal8 s3 1016 : Int) = (mv * (inv2_590 : Int)) % p25519 := by
      rw [h3val, Int.natCast_emod, hDmod]
    rcases hf590 with rfl | rfl
    · have hm0 : mask = 0#32 := by decide
      rw [hm0, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hSl'
      rw [(memVal8_eq_of_memSlice8 _ _ _ _ hSl').trans h13eq3, Nat.mod_eq_of_lt h3lt]
      simp only [show ¬ ((1 : Int) < 0) by decide, ↓reduceIte, Int.one_mul, modP]
      omega
    · have hm1 : mask ≠ 0#32 := by decide
      rw [ite_eq_right_of_eq_false _ _ (eq_false hm1)] at hSl'
      rw [(memVal8_eq_of_memSlice8 _ _ _ _ hSl').trans h10eq9, h9sub, h8eqP, h8eq3]
      simp only [show (-1 : Int) < 0 by decide, ↓reduceIte, modP,
        LeanQbe.T.Examples.Crypto.Ed25519.feSub, hpEq]
      have h2 : (((p25519 + p25519 - memVal8 s3 1016 % p25519) % p25519 : Nat) : Int) =
          ((-1 * mv * (inv2_590 : Int)) % (p25519 : Int)) := by
        rw [Nat.mod_eq_of_lt h3lt]
        have hneg : ((-1 * mv * (inv2_590 : Int)) % (p25519 : Int)) =
            (-(mv * (inv2_590 : Int) % (p25519 : Int))) % (p25519 : Int) := by
          have hq := Int.emod_add_mul_ediv (mv * (inv2_590 : Int)) (p25519 : Int)
          rw [show (-1 * mv * (inv2_590 : Int)) =
            -(mv * (inv2_590 : Int) % (p25519 : Int)) +
              (p25519 : Int) * (-(mv * (inv2_590 : Int) / (p25519 : Int))) by grind,
            Int.add_mul_emod_self_left]
        rw [hneg, ← hS3mod,
          show p25519 + p25519 - memVal8 s3 1016 = p25519 + (p25519 - memVal8 s3 1016) by omega,
          Nat.add_mod_left]
        by_cases h0 : memVal8 s3 1016 = 0
        · simp [h0]
        · rw [Nat.mod_eq_of_lt (by omega : p25519 - memVal8 s3 1016 < p25519),
            show (-(memVal8 s3 1016 : Int)) % (p25519 : Int) =
              ((p25519 : Int) - memVal8 s3 1016) % (p25519 : Int) by
              rw [show (p25519 : Int) - memVal8 s3 1016 = -(memVal8 s3 1016 : Int) + p25519 by
                omega,
                Int.add_emod_right],
            Int.emod_eq_of_lt (by omega) (by omega)]
          omega
      omega
  refine ⟨s', by simpa only [sgDonePcs, List.append_assoc, List.singleton_append] using
      (((((((((((hAJ1.trans hFrz).trans hAJ2).trans hInitP).trans hB25).trans h8).trans hSub).trans
        h10).trans hPush).trans hB26).trans h13).trans hCmov).trans h15,
    by
      rw [hs']
      dsimp only [execFastOp]
      rw [h14pc]
      decide,
    by
      rw [hs']
      fstep
      rw [h14sp, hs13sp]
      exact bv32_ptr_add 972 12 (by decide),
    hValRes,
    fun a ha => by
      rw [hs'm, h14Fm a (by omega), hs13m, h11m, hs10m, h9Fm a (by omega), hs8m,
        h6Fm a (by omega), h5m, h3Fm a (by omega), h2m],
    by rw [hs'f.1, h14f0, hs13f.1, h11f0, hs10f.1, h9f0, hs8f.1, h6f0, h5f.1, h3f0, h2f.1],
    by rw [hs'f.2.1, h14f1, hs13f.2.1, h11f1, hs10f.2.1, h9f1, hs8f.2.1, h6f1, h5f.2.1, h3f1,
      h2f.2.1],
    by rw [hs'f.2.2.1, h14f2],
    by rw [hs'f.2.2.2, h14f3, hs13f.2.2.2, h11f3, hs10f.2.2.2, h9f3, hs8f.2.2.2, h6f3, h5f.2.2.2,
      h3f3, h2f.2.2.2]⟩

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
      by simp [hD, DivstepMat.id], hD.symm ▸ by decide, by simp [hE, DivstepMat.id],
      hE.symm ▸ by decide, fun _ _ => rfl, rfl, rfl, hf2, rfl⟩⟩
  have h19 : ∀ k, k ≤ 19 →
      ∃ s', Core1Pure cid ((List.range k).flatMap sgRoundPcs) fs s' ∧ SgLoopInv fs z k s' := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fs, Core1Pure.refl cid fs, hInv0⟩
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
