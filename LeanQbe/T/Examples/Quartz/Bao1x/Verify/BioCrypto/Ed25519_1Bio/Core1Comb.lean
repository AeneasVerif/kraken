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
  have h1 : ∀ x, x * 2 ^ t % 2 ^ 32 = x % 2 ^ (32 - t) * 2 ^ t := fun x => by
    rw [show 2 ^ 32 = 2 ^ (32 - t) * 2 ^ t by rw [← Nat.pow_add, show 32 - t + t = 32 by omega],
      Nat.mul_mod_mul_right]
  have h2 : 2 ^ 31 = 2 ^ (31 - t) * 2 ^ t := by rw [← Nat.pow_add, show 31 - t + t = 31 by omega]
  have h3 : 2 ^ (32 - t) = 2 ^ (31 - t) * 2 := by
    rw [show 32 - t = (31 - t) + 1 by omega, Nat.pow_succ]
  have hb : 0 < 2 ^ (31 - t) := Nat.pow_pos (by omega)
  rw [h1, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
    h2, Nat.mul_div_mul_right _ _ (Nat.pow_pos (by omega)), h3, Nat.mod_mul,
    Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (Nat.mod_lt _ hb), Nat.zero_add,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]

local syntax "fstep" : tactic
local macro_rules
  | `(tactic| fstep) =>
    `(tactic| (
      try dsimp only [execFastOp]
      simp only [execOpsPure, execOpPure, ↓getR_with_pc, ↓mem_with_pc,
        ↓f0_with_pc, ↓f1_with_pc, ↓f2_with_pc, ↓f3_with_pc, core1_getR_setR_ite,
        core1_getR_x0, getR_setFifo, getR_writeMem, mem_setR, mem_setFifo,
        f0_setR, f1_setR, f2_setR, f3_setR, f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem,
        f0_setFifo_0, f1_setFifo_0, f2_setFifo_0, f3_setFifo_0,
        f0_setFifo_1, f1_setFifo_1, f2_setFifo_1, f3_setFifo_1,
        f0_setFifo_2, f1_setFifo_2, f2_setFifo_2, f3_setFifo_2,
        getFifo_0, getFifo_1, getFifo_2,
        BitVec.zero_add, eq_self, reduceCtorEq, ↓reduceIte, ite_true, ite_false]))

private theorem ed_blk (cid : CoreId) (k : Nat) (hk : k < core1EdBlockSpecs.length)
    (off len endOff : Nat) (ops : List FastOp) (s : FastState)
    (hget : core1EdBlockSpecs[k]'hk = (off, len, endOff, ops))
    (hpc : s.pc = BitVec.ofNat 32 off)
    (hr : opsReady ed25519_1core.imageBytes ops s) :
    ∃ s', Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree off len)) s s' ∧
      s'.pc = BitVec.ofNat 32 endOff ∧ (∀ r, s'.getR r = (execOpsPure ops s).getR r) ∧
      s'.mem = (execOpsPure ops s).mem ∧ FifosEq s' (execOpsPure ops s) := by
  have hC := cert_ed_blk k hk off len endOff ops hget
  exact ⟨_, Core1Pure.of_straight cid _ off endOff ops s hC.1 hC.2.1 hC.2.2 hpc hr,
    rfl, fun _ => rfl, rfl, FifosEq.refl _⟩

private theorem ed_step (cid : CoreId) (k : Nat) (hk : k < core1EdCtrlSpecs.length)
    (off : Nat) (op : FastOp) (sz : Nat) (s : FastState)
    (hget : core1EdCtrlSpecs[k]'hk = (off, op, sz))
    (hpc : s.pc = BitVec.ofNat 32 off) (hcf : op.isClockFree = true)
    (hr : fastOpReady ed25519_1core.imageBytes op s) :
    ∃ s', Core1Pure cid [BitVec.ofNat 32 off] s s' ∧ s' = execFastOp cid {} op sz s :=
  ⟨_, core1_single_op_step cid k hk off op sz s hget hpc hcf hr, rfl⟩

private theorem ed_jal (cid : CoreId) (k : Nat) (hk : k < core1EdCtrlSpecs.length)
    (off : Nat) (joff tgt ret : BitVec 32) (s : FastState)
    (hget : core1EdCtrlSpecs[k]'hk = (off, .jal .x1 joff, 2))
    (hpc : s.pc = BitVec.ofNat 32 off)
    (htgt : (BitVec.ofNat 32 off + joff) &&& ~~~1#32 = tgt)
    (hret : (BitVec.ofNat 32 off + BitVec.ofNat 32 2) &&& ~~~1#32 = ret) :
    ∃ s', Core1Pure cid [BitVec.ofNat 32 off] s s' ∧
      s'.pc = tgt ∧ s'.getR .x1 = ret ∧ RegsFrame [.x1] s' s ∧ s'.mem = s.mem ∧ FifosEq s' s :=
  ⟨_, core1_single_op_step cid k hk off (.jal .x1 joff) 2 s hget hpc rfl trivial,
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

private theorem core1_rep_loop (cid : CoreId) (stepPcs : List (BitVec 32))
    (Inv : Nat → FastState → Prop) (n : Nat) (s0 : FastState) (h0 : Inv 0 s0)
    (hStep : ∀ i < n, ∀ s, Inv i s → ∃ s', Core1Pure cid stepPcs s s' ∧ Inv (i + 1) s') :
    ∃ s', Core1Pure cid (List.replicate n stepPcs).flatten s0 s' ∧ Inv n s' := by
  suffices ∀ k ≤ n, ∃ s', Core1Pure cid (List.replicate k stepPcs).flatten s0 s' ∧ Inv k s' from
    this n (Nat.le_refl n)
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨s0, Core1Pure.refl cid s0, h0⟩
  | succ k ih =>
    intro hk
    have ⟨sA, hEA, hIA⟩ := ih (by omega)
    have ⟨sB, hEB, hIB⟩ := hStep k (by omega) sA hIA
    refine ⟨sB, ?_, hIB⟩
    rw [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    exact hEA.trans hEB

private theorem edZMul_add_step {P Q : ExtPoint} {a b : Int}
    (hP : P.Valid) (hPEq : P.Equiv (edZMul a edPointBase))
    (hQEq : Q.Equiv (edPointAdd P (edZMul b edPointBase))) :
    Q.Equiv (edZMul (a + b) edPointBase) := by
  have hZ1 := edZMul_valid edPointBase_valid a
  have hZ2 := edZMul_valid edPointBase_valid b
  exact extPointEquiv_trans (edPointAdd_valid hZ1 hZ2)
    (extPointEquiv_trans (edPointAdd_valid hP hZ2) hQEq
      (edPointAdd_congr hP hZ1 hZ2 hZ2 hPEq (extPointEquiv_refl _)))
    (extPointEquiv_symm (edZMul_add_pub edPointBase_valid a b))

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
  have hdGe8 : 8 ≤ d ∧ d < 16 := by
    have hdTop : (k / 2 ^ 255) % 2 = 1 := by rw [show k / 2 ^ 255 = 1 by omega]
    dsimp only [d, combDigit]
    rw [show 192 + (32 * 1 + 31) = 255 by decide, hdTop]
    omega
  let idx : Fin 8 := ⟨d - 8, by omega⟩
  have hStepSc : combStepScalar ⟨1, by decide⟩ d = edCombCoeffInt ⟨1, by decide⟩ idx := by
    dsimp only [combStepScalar]
    simp only [show ¬ (d < 8) by omega, ↓reduceIte, idx, Nat.mod_eq_of_lt (by omega : d - 8 < 8)]
  -- 1. `0x554`: `jal pop_comb_bits`
  have ⟨s0, hJ0, hs0pc, hs0ra, hs0R, hs0m, hs0f⟩ :=
    ed_jal cid 51 (by decide) 0x554 0xfffffec0#32 0x00000414#32 0x00000556#32 fs rfl hpc
      (by decide) (by decide)
  have ⟨s1, hPcb, h1pc, h1x13, h1f0, h1sp, _, _, _, _, _, _, h1f1, h1f2, h1f3, h1m⟩ :=
    core1_pop_comb_bits_spec cid s0 (combW k 7 0) (combW k 5 0) (combW k 3 0) (combW k 1 0)
      [combW k 6 0, combW k 4 0, combW k 2 0, combW k 0 0] 0x00000556#32
      hs0pc hs0ra (by decide) (by rw [hs0f.1, hf0]) (Nat.le_refl 4)
  have h1d : s1.getR .x13 = BitVec.ofNat 32 d := by
    rw [h1x13]
    simpa only [Nat.sub_zero] using congrArg (BitVec.ofNat 32)
      (combDigit_of_combW k 0 ⟨1, by decide⟩ (by decide))
  have h1sp' : s1.getR .x2 = w32 984 := h1sp.trans ((hs0R .x2 (by decide)).trans hsp)
  have h1m' : s1.mem = fs.mem := h1m.trans hs0m
  have h1f0' : s1.f0.entries = [combW k 6 0, combW k 4 0, combW k 2 0, combW k 0 0,
      combW k 7 1, combW k 5 1, combW k 3 1, combW k 1 1] := by
    rw [h1f0, combW_shl1, combW_shl1, combW_shl1, combW_shl1]
    rfl
  -- 2. Block 27 (`0x556..0x56c`) + `fe_sub` (`x2` -> 1008) + `fe_add` (`y2` -> 1016)
  have ⟨s2, hB27, hs2pc, hs2R, hs2m0, hs2f0⟩ := ed_blk cid 27 (by decide) 0x556 7 0x56c _ s1 rfl
    h1pc (opsReady_of_alu _ _ _ rfl)
  let wYmx : Nat := 774 + idx.val * 8
  let wYpx : Nat := wYmx + 64
  have hIdxLt := idx.isLt
  have hand7 : (BitVec.ofNat 32 d &&& 7#32) <<< 5 = w32 (idx.val * 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [w32, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h7 : d % 2 ^ 32 &&& 7 = d - 8 := by
      have : d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
      rcases this with hd | hd | hd | hd | hd | hd | hd | hd <;> rw [hd] <;> decide
    rw [h7]
    dsimp only [idx]
    omega
  have hw1 : ((1#32 <<< 12) + 0xfffffc18#32) + w32 (idx.val * 8) = w32 wYmx := by
    apply BitVec.eq_of_toNat_eq
    simp only [w32, show (1#32 <<< 12) + 0xfffffc18#32 = w32 774 by decide, BitVec.toNat_add,
      BitVec.toNat_ofNat, wYmx]
    omega
  have hw2 : w32 wYmx + 0x100#32 = w32 wYpx := by
    apply BitVec.eq_of_toNat_eq
    simp only [w32, BitVec.toNat_add, BitVec.toNat_ofNat, wYpx, wYmx]
    omega
  have hs2m : s2.mem = fs.mem := hs2m0.trans ((execOpsPure_mem_of_noMem _ s1 rfl).trans h1m')
  have hs2f : FifosEq s2 s1 := hs2f0.trans (execOpsPure_fifos_of_noFifo _ s1 rfl)
  have hs2a1 : s2.getR .x11 = w32 wYpx := by
    rw [hs2R]
    fstep
    rw [h1d, hand7, hw1, hw2]
  have hs2a2 : s2.getR .x12 = w32 wYmx := by
    rw [hs2R]
    fstep
    rw [h1d, hand7, hw1]
  have hs2sp : s2.getR .x2 = w32 984 := by rw [hs2R, execOpsPure_getR_of_noWrite _ s1 _ rfl, h1sp']
  have hYmxVal : memVal8 s2 wYmx = combRodataFe ⟨1, by decide⟩ ⟨0, by decide⟩ idx := by
    have h :=
      core1Imem_combFe (fs := s2) (fun w hw => hs2m.symm ▸ him w hw) ⟨1, by decide⟩
        ⟨0, by decide⟩ idx
    rwa [show 582 + (1 * 24 + 0 * 8 + idx.val) * 8 = wYmx by omega] at h
  have hYpxVal : memVal8 s2 wYpx = combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx := by
    have h :=
      core1Imem_combFe (fs := s2) (fun w hw => hs2m.symm ▸ him w hw) ⟨1, by decide⟩
        ⟨1, by decide⟩ idx
    rwa [show 582 + (1 * 24 + 1 * 8 + idx.val) * 8 = wYpx by omega] at h
  have ⟨s3, hSub, h3pc, h3v, h3fm, h3sp, _, h3a1, h3a2, h3f0, h3f1, h3f2, h3f3⟩ :=
    ed_call_fe_sub cid 52 (by decide) 0x56c 0xfffffb08#32 0x56e#32 s2 1008 wYpx wYmx
      rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
      (Or.inr (Or.inr (by omega))) (Or.inr (Or.inr (by omega))) hs2pc
      (by
        rw [hs2R]
        fstep
        rw [h1sp', bv32_sp984_96]) hs2a1 hs2a2
  rw [hYpxVal, hYmxVal] at h3v
  -- 3. `0x56e`: `addi a0, sp, 128` + `0x570`: `jal fe_add` (`y2` -> 1016)
  have ⟨s3a, hA3, hs3a⟩ :=
    ed_step cid 53 (by decide) 0x56e (.addi .x10 .x2 0x80#32) 2 s3 rfl h3pc rfl trivial
  have h3sp' : s3.getR .x2 = w32 984 := h3sp.trans hs2sp
  have ⟨s4, hAdd, h4pc, h4v, h4fm, h4sp, _, _, _, h4f0, h4f1, h4f2, h4f3⟩ :=
    ed_call_fe_add cid 54 (by decide) 0x570 0xfffffa98#32 0x572#32 s3a 1016 wYpx wYmx
      rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
      (Or.inr (Or.inr (by omega))) (Or.inr (Or.inr (by omega)))
      (by
        rw [hs3a]
        dsimp only [execFastOp]
        rw [h3pc]
        decide)
      (by
        rw [hs3a]
        fstep
        rw [h3sp', bv32_sp984_128])
      (by
        rw [hs3a]
        fstep
        exact h3a1.trans hs2a1)
      (by
        rw [hs3a]
        fstep
        exact h3a2.trans hs2a2)
  have hs3am : s3a.mem = s3.mem := hs3a.symm ▸ execFastOp_mem_of_noMem cid {} _ 2 s3 rfl
  have hs3af : FifosEq s3a s3 := hs3a.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 s3 rfl
  have h4y2 : memVal8 s4 1016 % p25519 =
      feAdd (combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx)
        (combRodataFe ⟨1, by decide⟩ ⟨0, by decide⟩ idx) := by
    rw [h4v, memVal8_eq_of_mem_eq hs3am, memVal8_eq_of_mem_eq hs3am,
      @memVal8_frame s3 s2 wYpx 1008 1016 (by
          dsimp only [wYpx, wYmx]
          omega) (by
              dsimp only [wYpx, wYmx]
              omega) h3fm,
      @memVal8_frame s3 s2 wYmx 1008 1016 (by
          dsimp only [wYmx]
          omega) (by
              dsimp only [wYmx]
              omega) h3fm,
      hYpxVal, hYmxVal]
  have h4x2 : memVal8 s4 1008 = memVal8 s3 1008 :=
    (@memVal8_frame s4 s3a 1008 1016 1024 (by decide) (by decide) h4fm).trans
      (memVal8_eq_of_mem_eq hs3am 1008)
  have h4f : FifosEq s4 s1 :=
    (FifosEq.trans ⟨h4f0, h4f1, h4f2, h4f3⟩ hs3af).trans
      ((FifosEq.trans ⟨h3f0, h3f1, h3f2, h3f3⟩ hs2f))
  refine ⟨idx, s4, hStepSc, (((((hJ0.trans hPcb).trans hB27).trans hSub).trans hA3).trans hAdd),
    h4pc,
    by
      rw [h4sp, hs3a]
      fstep
      exact h3sp',
    h4x2.symm ▸ h3v,
    h4y2,
    fun w hw => by
      have hwlt : (BitVec.ofNat 10 w).toNat = w := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 1024)]
      rw [h4fm _ (Or.inl (by omega)), hs3am, h3fm _ (Or.inl (by omega)), hs2m]
      exact him w hw,
    by rw [h4f.1, h1f0'], h4f.2.1.trans (h1f1.trans hs0f.2.1),
    by rw [h4f.2.2.1, h1f2, hs0f.2.2.1, hf2], h4f.2.2.2.trans (h1f3.trans hs0f.2.2.2)⟩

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
  -- 4. `0x572..0x57c`: `fe_dbl` (`X` -> 984), `fe_dbl` (`Y` -> 992)
  have ⟨s4b, hB28, hs4bpc, hs4bR, hs4bm0, hs4bf0⟩ := ed_blk cid 28 (by decide) 0x572 2 0x576 _ s4
    rfl h4pc (opsReady_of_alu _ _ _ rfl)
  have hs4bm : s4b.mem = s4.mem := hs4bm0.trans (execOpsPure_mem_of_noMem _ s4 rfl)
  have hs4bf : FifosEq s4b s4 := hs4bf0.trans (execOpsPure_fifos_of_noFifo _ s4 rfl)
  have ⟨s5, hDblX, h5pc, h5v, h5fm, h5sp, _, _, h5f0, h5f1, h5f2, h5f3⟩ :=
    ed_call_fe_dbl cid 55 (by decide) 0x576 0xfffffa90#32 0x578#32 s4b 984 1008
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inr (Or.inl (by decide))) hs4bpc
      (by
        rw [hs4bR]
        fstep
        exact h4sp')
      (by
        rw [hs4bR]
        fstep
        rw [h4sp', bv32_sp984_96])
  have h5sp' : s5.getR .x2 = w32 984 :=
    h5sp.trans (by rw [hs4bR, execOpsPure_getR_of_noWrite _ s4 _ rfl, h4sp'])
  have h5f : FifosEq s5 s4 := FifosEq.trans ⟨h5f0, h5f1, h5f2, h5f3⟩ hs4bf
  have ⟨s5b, hB29, hs5bpc, hs5bR, hs5bm0, hs5bf0⟩ := ed_blk cid 29 (by decide) 0x578 2 0x57c _ s5
    rfl h5pc (opsReady_of_alu _ _ _ rfl)
  have hs5bm : s5b.mem = s5.mem := hs5bm0.trans (execOpsPure_mem_of_noMem _ s5 rfl)
  have hs5bf : FifosEq s5b s4 := (hs5bf0.trans (execOpsPure_fifos_of_noFifo _ s5 rfl)).trans h5f
  have ⟨s6, hDblY, h6pc, h6v, h6fm, h6sp, _, _, h6f0, h6f1, h6f2, h6f3⟩ :=
    ed_call_fe_dbl cid 56 (by decide) 0x57c 0xfffffa8a#32 0x57e#32 s5b 992 1016
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inr (Or.inl (by decide))) hs5bpc
      (by
        rw [hs5bR]
        fstep
        rw [h5sp', bv32_sp984_32])
      (by
        rw [hs5bR]
        fstep
        rw [h5sp', bv32_sp984_128])
  have h6sp' : s6.getR .x2 = w32 984 :=
    h6sp.trans (by rw [hs5bR, execOpsPure_getR_of_noWrite _ s5 _ rfl, h5sp'])
  have h6f : FifosEq s6 s4 := FifosEq.trans ⟨h6f0, h6f1, h6f2, h6f3⟩ hs5bf
  -- 5. `0x57e..0x580`: `zero_w8(Z)` + `0x582..0x58a`: `Z=4`, `fe_mul_ip(T)` + `cnt=-32` + `j 0x5e8`
  have ⟨s6a, hA6, hs6a⟩ :=
    ed_step cid 57 (by decide) 0x57e (.addi .x10 .x2 0x40#32) 2 s6 rfl h6pc rfl trivial
  have hs6apc : s6a.pc = 0x00000580#32 := by
    rw [hs6a]
    dsimp only [execFastOp]
    rw [h6pc]
    decide
  have ⟨s6b, hJ6, hs6bpc, hs6bra, hs6bR, hs6bm0, hs6bf0⟩ :=
    ed_jal cid 58 (by decide) 0x580 0xfffffeac#32 0x0000042c#32 0x00000582#32 s6a rfl hs6apc
      (by decide) (by decide)
  have h6bm : s6b.mem = s6.mem := hs6bm0.trans (hs6a.symm ▸ execFastOp_mem_of_noMem _ _ _ _ _ rfl)
  have h6bf : FifosEq s6b s4 :=
    (hs6bf0.trans (hs6a.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 s6 rfl)).trans h6f
  have hs6bsp : s6b.getR .x2 = w32 984 := by
    rw [hs6bR .x2 (by decide), hs6a]
    fstep
    exact h6sp'
  have ⟨s7, hZ8, h7pc, h7z, h7fm, h7sp, _, _, _, _, _, h7f0, h7f1, h7f2, h7f3⟩ :=
    core1_zero_w8_spec cid s6b 1000 0x00000582#32 (by decide) (by decide) hs6bpc
      (by
        rw [hs6bR .x10 (by decide), hs6a]
        fstep
        rw [h6sp', bv32_sp984_64]) hs6bra (by decide)
  have h7sp' : s7.getR .x2 = w32 984 := h7sp.trans hs6bsp
  have h7f : FifosEq s7 s4 := FifosEq.trans ⟨h7f0, h7f1, h7f2, h7f3⟩ h6bf
  have ⟨s7b, hB30, hs7bpc, hs7bR, hs7bm0, hs7bf0⟩ :=
    ed_blk cid 30 (by decide) 0x582 4 0x58a _ s7 rfl h7pc
    (by simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq,
      ↓reduceIte, h7sp']
        exact ⟨trivial, bv32_sw_ready 984 64 (core1_imageBytes_eq ▸ by decide) (by decide) rfl,
          trivial, trivial, trivial⟩)
  have h7bF : FifosEq s7b s4 := (hs7bf0.trans (execOpsPure_fifos_of_noFifo _ s7 rfl)).trans h7f
  have h7bm : ∀ a : BitVec 10, s7b.mem a = if a = a10 1000 then 4#32 else s7.mem a := fun a => by
    rw [hs7bm0]
    fstep
    rw [h7sp', extractWordIdx_add 984 16 (by decide), core1_mem_writeMem_ite, mem_setR]
  have ⟨s8, hMulT, h8pc, h8v, h8fm, h8sp, _, h8f0, h8f1, h8f2, h8f3⟩ :=
    ed_call_fe_mul_ip cid 59 (by decide) 0x58a 0xfffffb60#32 0x58c#32 s7b 1008 1016
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs7bpc
      (by rw [hs7bR, execOpsPure_getR_of_noWrite _ s7 _ rfl, h7sp'])
      (by
        rw [hs7bR]
        fstep
        rw [h7sp', bv32_sp984_96])
      (by
        rw [hs7bR]
        fstep
        rw [h7sp', bv32_sp984_128])
      (by rw [h7bF.2.2.1, h4f2e])
  have h8f1' : s8.f1 = fs.f1 := by rw [h8f1, h7bF.2.1, h4f1']
  have ⟨s9, hB31, hs9pc, hs9R, hs9m0, hs9f0⟩ :=
    ed_blk cid 31 (by decide) 0x58c 2 0x590 _ s8 rfl h8pc
    (by simp only [opsReady, execOpPure, fastOpReady, f1_setR, getFifo_1, h8f1']
        exact ⟨trivial, bioFifo_writable_of_lt (by
            rw [hf1]
            decide), trivial⟩)
  have ⟨fs', hJEnd, hfs'⟩ :=
    ed_step cid 60 (by decide) 0x590 (.jal .x0 0x58#32) 2 s9 rfl hs9pc rfl trivial
  have h'm : fs'.mem = s8.mem := by
    rw [hfs', execFastOp_mem_of_noMem _ _ _ _ _ rfl, hs9m0, execOpsPure_mem_of_noMem _ s8 rfl]
  have h'f : FifosEq fs' s9 := hfs'.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 s9 rfl
  have h7bm_slot : ∀ baseW, (baseW + 8 ≤ 1000 ∨ 1001 ≤ baseW) → baseW + 8 ≤ 1024 →
      memVal8 s7b baseW = memVal8 s7 baseW := fun baseW hd hb =>
    memVal8_frame (lo := 1000) (hi := 1001) hb hd fun a ha => by
      have hne : a ≠ a10 1000 := fun h => by
        rw [h, a10, BitVec.toNat_ofNat] at ha
        omega
      rw [h7bm, ite_eq_right_of_eq_false _ _ (eq_false hne)]
  have h7Z4 : memVal8 s7b 1000 = 4 := by
    have hnz (j : Nat) (hj1 : 1 ≤ j) (hj2 : j < 8) : s7b.mem (a10 (1000 + j)) = 0#32 := by
      rw [h7bm, ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by decide) (by omega)))]
      exact h7z j hj2
    have h0 : s7b.mem (a10 1000) = 4#32 := by
      rw [h7bm]
      rfl
    simp only [memVal8, memSlice8, limbs32Val, a10] at h0 hnz ⊢
    simp only [h0, hnz 1 (by decide) (by decide), hnz 2 (by decide) (by decide),
      hnz 3 (by decide) (by decide), hnz 4 (by decide) (by decide), hnz 5 (by decide) (by decide),
      hnz 6 (by decide) (by decide),
      hnz 7 (by decide) (by decide)]
    decide
  have hfeAddMod (a b : Nat) : feAdd a b = feAdd (a % p25519) (b % p25519) := by
    simp only [feAdd, Nat.add_mod, Nat.mod_mod]
  have hfeMulMod (a b : Nat) : feMul a b = feMul (a % p25519) (b % p25519) := by
    simp only [feMul, Nat.mul_mod, Nat.mod_mod]
  have hXeq : memVal8 fs' 984 % p25519 =
      feAdd (feSub (combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx) (combRodataFe ⟨1, by
        decide⟩ ⟨0, by decide⟩ idx))
            (feSub (combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx) (combRodataFe ⟨1, by
              decide⟩ ⟨0, by decide⟩ idx)) := by
    rw [memVal8_eq_of_mem_eq h'm,
      @memVal8_keep_mul s8 s7b 984 1008 (by decide) (by decide) (by decide) h8fm,
      h7bm_slot 984 (Or.inl (by decide)) (by decide),
      @memVal8_frame s7 s6b 984 1000 1008 (by decide) (by decide) h7fm, memVal8_eq_of_mem_eq h6bm,
      @memVal8_frame s6 s5b 984 992 1000 (by decide) (by decide) h6fm, memVal8_eq_of_mem_eq hs5bm,
      h5v, memVal8_eq_of_mem_eq hs4bm, hfeAddMod (memVal8 s4 1008), h3v]
  have hYeq : memVal8 fs' 992 % p25519 =
      feAdd (feAdd (combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx) (combRodataFe ⟨1, by
        decide⟩ ⟨0, by decide⟩ idx))
            (feAdd (combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx) (combRodataFe ⟨1, by
              decide⟩ ⟨0, by decide⟩ idx)) := by
    rw [memVal8_eq_of_mem_eq h'm,
      @memVal8_keep_mul s8 s7b 992 1008 (by decide) (by decide) (by decide) h8fm,
      h7bm_slot 992 (Or.inl (by decide)) (by decide),
      @memVal8_frame s7 s6b 992 1000 1008 (by decide) (by decide) h7fm, memVal8_eq_of_mem_eq h6bm,
      h6v, memVal8_eq_of_mem_eq hs5bm,
      @memVal8_frame s5 s4b 1016 984 992 (by decide) (by decide) h5fm, memVal8_eq_of_mem_eq hs4bm,
      hfeAddMod (memVal8 s4 1016), h4y2]
  have hZeq : memVal8 fs' 1000 % p25519 = 4 := by
    rw [memVal8_eq_of_mem_eq h'm,
      @memVal8_keep_mul s8 s7b 1000 1008 (by decide) (by decide) (by decide) h8fm, h7Z4]
    decide
  have hTeq : memVal8 fs' 1008 % p25519 =
      feMul (feSub (combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx) (combRodataFe ⟨1, by
        decide⟩ ⟨0, by decide⟩ idx))
            (feAdd (combRodataFe ⟨1, by decide⟩ ⟨1, by decide⟩ idx) (combRodataFe ⟨1, by
              decide⟩ ⟨0, by decide⟩ idx)) := by
    rw [memVal8_eq_of_mem_eq h'm, h8v,
      h7bm_slot 1008 (Or.inr (by decide)) (by decide),
        h7bm_slot 1016 (Or.inr (by decide)) (by decide),
      @memVal8_frame s7 s6b 1008 1000 1008 (by decide) (by decide) h7fm,
      @memVal8_frame s7 s6b 1016 1000 1008 (by decide) (by decide) h7fm,
      memVal8_eq_of_mem_eq h6bm, memVal8_eq_of_mem_eq h6bm,
      @memVal8_frame s6 s5b 1008 992 1000 (by decide) (by decide) h6fm,
      @memVal8_frame s6 s5b 1016 992 1000 (by decide) (by decide) h6fm,
      memVal8_eq_of_mem_eq hs5bm, memVal8_eq_of_mem_eq hs5bm,
      @memVal8_frame s5 s4b 1008 984 992 (by decide) (by decide) h5fm,
      @memVal8_frame s5 s4b 1016 984 992 (by decide) (by decide) h5fm,
      memVal8_eq_of_mem_eq hs4bm, memVal8_eq_of_mem_eq hs4bm,
      hfeMulMod (memVal8 s4 1008) (memVal8 s4 1016), h3v, h4y2]
  have hCert := ed25519_1core_comb_rodata_cert ⟨1, by decide⟩ idx
  have ⟨hQV, hQEq⟩ := edCombPoint_valid_equiv ⟨1, by decide⟩ idx
  have ⟨hPV, hPEqQ⟩ :=
    edCombInit_valid_equiv hQV hCert.2.2.2.2.1 hCert.2.2.2.2.2.1 hXeq hYeq hZeq hTeq
  refine ⟨fs', by simpa only [core1J31InitPcs, core1J31InitP1Pcs, List.append_assoc,
    List.cons_append,
      List.nil_append] using ((((((((((hP1.trans hB28).trans hDblX).trans hB29).trans hDblY).trans
        hA6).trans hJ6).trans hZ8).trans hB30).trans hMulT).trans hB31).trans hJEnd,
    by
      rw [hfs']
      dsimp only [execFastOp]
      rw [hs9pc]
      decide,
    by rw [hfs', execFastOp_getR_of_ne _ _ _ _ _ _ rfl, hs9R,
      execOpsPure_getR_of_noWrite _ s8 _ rfl, h8sp],
    hPV,
    by
      rw [hStepSc]
      exact extPointEquiv_trans hQV hPEqQ hQEq,
    fun w hw => by
      have hwlt : (BitVec.ofNat 10 w).toNat = w := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 1024)]
      rw [h'm, h8fm _ (Or.inl (by omega)) (Or.inl (by omega)), h7bm,
        ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by decide) (by omega))),
        h7fm _ (Or.inl (by omega)), h6bm, h6fm _ (Or.inl (by omega)), hs5bm,
        h5fm _ (Or.inl (by omega)), hs4bm]
      exact h4im w hw,
    by
      rw [h'f.1, hs9f0.1]
      fstep
      rw [h8f0, h7bF.1, h4f0e],
    by
      rw [h'f.2.1, hs9f0.2.1]
      fstep
      rw [h8f1', bioFifo_push_entries_ed (bioFifo_writable_of_lt (by
          rw [hf1]
          decide)), hf1]
      rfl,
    by
      rw [h'f.2.2.1, hs9f0.2.2.1]
      fstep
      exact h8f2,
    by
      rw [h'f.2.2.2, hs9f0.2.2.2]
      fstep
      rw [h8f3, h7bF.2.2.2, h4f3']⟩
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
  have ⟨s1, h1, hs1⟩ :=
    ed_step cid 63 (by decide) 0x5e8 (.addi .x10 .x0 0#32) 2 fs rfl hpc rfl trivial
  have hs1pc : s1.pc = 0x000005ea#32 := by
    rw [hs1]
    dsimp only [execFastOp]
    rw [hpc]
    decide
  have ⟨s2, h2, hs2pc, hs2ra, hs2R, hs2m0, hs2f0⟩ :=
    ed_jal cid 64 (by decide) 0x5ea 0xfffffe50#32 0x0000043a#32 0x000005ec#32 s1 rfl hs1pc
      (by decide) (by decide)
  have hs2m : s2.mem = fs.mem := hs2m0.trans (hs1.symm ▸ execFastOp_mem_of_noMem _ _ _ _ _ rfl)
  have hs2f : FifosEq s2 fs := hs2f0.trans (hs1.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 fs rfl)
  have ⟨s3, T', hMadd, h3pc, h3sp, _, h3V, h3Eq, h3im, h3f0, h3f1, h3f2, h3f3⟩ :=
    core1_ext_madd_spec cid s2 ⟨0, by decide⟩ (combW k 6 t) (combW k 4 t) (combW k 2 t)
      (combW k 0 t)
      [combW k 7 (t + 1), combW k 5 (t + 1), combW k 3 (t + 1), combW k 1 (t + 1)]
      (BitVec.ofInt 32 (-(32 - t : Int))) 0x000005ec#32 (Nat.le_refl 4) (by decide)
      (fun w hw => hs2m.symm ▸ him w hw) hs2pc
      (by
        rw [hs2R .x2 (by decide), hs1]
        fstep
        exact hsp)
      (by
        rw [hs2R .x10 (by decide), hs1]
        fstep)
      hs2ra (by rw [hs2f.1, hf0]) (by rw [hs2f.2.1, hf1]) (by rw [hs2f.2.2.1, hf2])
      (by
        simp only [memVal8_eq_of_mem_eq hs2m]
        exact hPV)
  rw [show ((combW k 6 t).toNat / 2 ^ 31) * 8 + ((combW k 4 t).toNat / 2 ^ 31) * 4 +
      ((combW k 2 t).toNat / 2 ^ 31) * 2 + ((combW k 0 t).toNat / 2 ^ 31) =
      combDigit k ⟨0, by decide⟩ (31 - t) from combDigit_of_combW k t ⟨0, by decide⟩ ht] at h3Eq
  simp only [memVal8_eq_of_mem_eq hs2m] at h3Eq
  have h3EqZ : (ExtPoint.mk (memVal8 s3 984 % p25519) (memVal8 s3 992 % p25519)
      (memVal8 s3 1000 % p25519) T').Equiv
      (edZMul (acc + combStepScalar ⟨0, by
        decide⟩ (combDigit k ⟨0, by decide⟩ (31 - t))) edPointBase) :=
    edZMul_add_step hPV hPEq h3Eq
  have h3f0' : s3.f0.entries = [combW k 7 (t + 1), combW k 5 (t + 1), combW k 3 (t + 1),
      combW k 1 (t + 1), combW k 6 (t + 1), combW k 4 (t + 1), combW k 2 (t + 1),
        combW k 0 (t + 1)] := by
    rw [h3f0, combW_shl1, combW_shl1, combW_shl1, combW_shl1]
    rfl
  -- 2. Block 32 (`0x5ec..0x5f0`): `fifoPop x13 1; addi x13, x13, 1` + `0x5f0`: `beqz x13, 0x5f6`
  have ⟨s4, hB32, hs4pc, hs4R, hs4m0, hs4f0⟩ :=
    ed_blk cid 32 (by decide) 0x5ec 2 0x5f0 _ s3 rfl h3pc
    (by
      simp only [opsReady, fastOpReady, getFifo_1, BioFifo.readable, h3f1]
      exact ⟨rfl, trivial, trivial⟩)
  have hCntNext : BitVec.ofInt 32 (-(32 - t : Int)) + 1#32 =
    BitVec.ofInt 32 (-(32 - (t + 1) : Int)) := by
    rw [show (1#32 : BitVec 32) = BitVec.ofInt 32 1 from rfl, ← BitVec.ofInt_add]
    congr 1
    omega
  have hs4x13 : s4.getR .x13 = BitVec.ofInt 32 (-(32 - (t + 1) : Int)) := by
    rw [hs4R]
    fstep
    simp only [BioFifo.pop, h3f1, hCntNext]
  have hs4x2 : s4.getR .x2 = w32 984 := by rw [hs4R, execOpsPure_getR_of_noWrite _ s3 _ rfl, h3sp]
  have hs4m : s4.mem = s3.mem := hs4m0.trans (execOpsPure_mem_of_noMem _ s3 rfl)
  have hs4f0e : s4.f0.entries = [combW k 7 (t + 1), combW k 5 (t + 1), combW k 3 (t + 1),
      combW k 1 (t + 1), combW k 6 (t + 1), combW k 4 (t + 1), combW k 2 (t + 1),
        combW k 0 (t + 1)] := by
    rw [hs4f0.1]
    fstep
    exact h3f0'
  have hs4f1e : s4.f1.entries = [] := by
    rw [hs4f0.2.1]
    fstep
    simp only [BioFifo.pop, h3f1]
  have hs4f2e : s4.f2.entries = [] := by
    rw [hs4f0.2.2.1]
    fstep
    exact h3f2
  have hs4f3 : s4.f3 = fs.f3 := by
    rw [hs4f0.2.2.2]
    fstep
    exact h3f3.trans hs2f.2.2.2
  have ⟨s5, hBr, hs5⟩ :=
    ed_step cid 65 (by decide) 0x5f0 (.beq .x13 .x0 6#32) 2 s4 rfl hs4pc rfl trivial
  have hs5m : s5.mem = s3.mem := by rw [hs5, execFastOp_mem_of_noMem _ _ _ _ _ rfl, hs4m]
  have hs5f : FifosEq s5 s4 := hs5.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 s4 rfl
  by_cases h31 : t = 31
  · have hEq0 : (s4.getR .x13 == 0#32) = true := by
      rw [hs4x13, h31]
      rfl
    refine ⟨s5, T', by simpa only [core1CombTailPcs, h31, decide_true, ↓reduceIte, List.append_nil,
        List.append_assoc, List.cons_append, List.nil_append, show (0 == 1) = false from rfl] using
        ((((h1.trans h2).trans hMadd).trans hB32).trans hBr),
      by
        rw [hs5]
        dsimp only [execFastOp]
        rw [core1_getR_x0, hEq0, hs4pc]
        simp only [h31, ↓reduceIte]
        decide,
      by
        rw [hs5]
        exact hs4x2,
      by
        simp only [memVal8_eq_of_mem_eq hs5m]
        exact h3V,
      by
        simp only [memVal8_eq_of_mem_eq hs5m]
        exact h3EqZ,
      fun w hw => hs5m.symm ▸ h3im w hw,
      by rw [hs5f.1, hs4f0e], by simp only [h31, ↓reduceIte, hs5f.2.1, hs4f1e],
      by rw [hs5f.2.2.1, hs4f2e], hs5f.2.2.2.trans hs4f3⟩
  · have hNe0 : (s4.getR .x13 == 0#32) = false := by
      rw [hs4x13, beq_eq_false_iff_ne]
      intro heq
      have h1 := congrArg BitVec.toInt heq
      rw [bv32_ofInt_toInt_exact (by omega) (by omega), BitVec.toInt_zero] at h1
      omega
    have hs5pc : s5.pc = 0x000005f2#32 := by
      rw [hs5]
      dsimp only [execFastOp]
      rw [core1_getR_x0, hNe0, hs4pc]
      decide
    have ⟨s6, hPush, hs6⟩ := ed_step cid 66 (by decide) 0x5f2 (.fifoPush 1 .x13) 2 s5 rfl hs5pc rfl
      (by
        simp only [fastOpReady, getFifo_1, hs5f.2.1, BioFifo.writable, bioFifoDepth, hs4f1e]
        decide)
    have hs6pc : s6.pc = 0x000005f4#32 := by
      rw [hs6]
      dsimp only [execFastOp]
      rw [hs5pc]
      decide
    have ⟨s7, hJmp, hs7⟩ :=
      ed_step cid 67 (by decide) 0x5f4 (.jal .x0 0xffffff9e#32) 2 s6 rfl hs6pc rfl trivial
    have hs7m : s7.mem = s3.mem := by
      rw [hs7, execFastOp_mem_of_noMem _ _ _ _ _ rfl, hs6, execFastOp_mem_of_noMem _ _ _ _ _ rfl,
        hs5m]
    have hs7f : FifosEq s7 s6 := hs7.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 s6 rfl
    refine ⟨s7,
      T', by simpa only [core1CombTailPcs, h31, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.append_assoc, List.cons_append, List.nil_append, show (0 == 1) = false from rfl] using
        ((((((h1.trans h2).trans hMadd).trans hB32).trans hBr).trans hPush).trans hJmp),
      by
        rw [hs7]
        dsimp only [execFastOp]
        rw [hs6pc]
        simp only [h31, ↓reduceIte]
        decide,
      by
        rw [hs7, execFastOp_getR_of_ne _ _ _ _ _ _ rfl, hs6, execFastOp_getR_of_ne _ _ _ _ _ _ rfl,
          hs5]
        exact hs4x2,
      by
        simp only [memVal8_eq_of_mem_eq hs7m]
        exact h3V,
      by
        simp only [memVal8_eq_of_mem_eq hs7m]
        exact h3EqZ,
      fun w hw => hs7m.symm ▸ h3im w hw,
      by
        rw [hs7f.1, hs6]
        fstep
        rw [hs5f.1, hs4f0e],
      by
        rw [hs7f.2.1, hs6]
        fstep
        rw [hs5f.2.1, bioFifo_push_entries_ed (bioFifo_writable_of_lt (by
            rw [hs4f1e]
            decide)), hs4f1e,
          show s5.getR .x13 = s4.getR .x13 by
            rw [hs5]
            rfl,
          hs4x13]
        simp only [h31, ↓reduceIte, List.nil_append],
      by
        rw [hs7f.2.2.1, hs6]
        fstep
        rw [hs5f.2.2.1, hs4f2e],
      by
        rw [hs7f.2.2.2, hs6]
        fstep
        exact hs5f.2.2.2.trans hs4f3⟩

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
    rw [h1Pt]
    exact edPointDouble_valid hPV
  have h1Eq : (ExtPoint.mk (memVal8 s1 984 % p25519) (memVal8 s1 992 % p25519)
      (memVal8 s1 1000 % p25519) (memVal8 s1 1008 % p25519)).Equiv
      (edZMul (2 * combScalarAccum k t) edPointBase) := by
    rw [h1Pt]
    exact extPointEquiv_trans (edPointDouble_valid (edZMul_valid edPointBase_valid _))
      (edPointDouble_congr_pub hPV (edZMul_valid edPointBase_valid _) hPEq)
      (edZMul_double_pub edPointBase_valid _)
  -- `0x5e2`: `li a0, 768` + `0x5e6`: `jal ext_madd` (comb 1)
  have ⟨s2, hLi, hs2⟩ :=
    ed_step cid 61 (by decide) 0x5e2 (.addi .x10 .x0 0x300#32) 4 s1 rfl h1pc rfl trivial
  have hs2pc : s2.pc = 0x000005e6#32 := by
    rw [hs2]
    dsimp only [execFastOp]
    rw [h1pc]
    decide
  have ⟨s3, hJm, hs3pc, hs3ra, hs3R, hs3m0, hs3f0⟩ :=
    ed_jal cid 62 (by decide) 0x5e6 0xfffffe54#32 0x0000043a#32 0x000005e8#32 s2 rfl hs2pc
      (by decide) (by decide)
  have hs3m : s3.mem = s1.mem := hs3m0.trans (hs2.symm ▸ execFastOp_mem_of_noMem _ _ _ _ _ rfl)
  have hs3f : FifosEq s3 s1 := hs3f0.trans (hs2.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 4 s1 rfl)
  have ⟨s4, T4, hM1, h4pc, h4sp, h4T, h4V, h4Eq, h4im, h4f0, h4f1, h4f2, h4f3⟩ :=
    core1_ext_madd_spec cid s3 ⟨1, by decide⟩ (combW k 7 t) (combW k 5 t) (combW k 3 t)
      (combW k 1 t)
      [combW k 6 t, combW k 4 t, combW k 2 t, combW k 0 t]
      (BitVec.ofInt 32 (-(32 - t : Int))) 0x000005e8#32 (Nat.le_refl 4) (by decide)
      (fun w hw => hs3m.symm ▸ h1im w hw) hs3pc
      (by
        rw [hs3R .x2 (by decide), hs2]
        fstep
        exact h1sp)
      (by
        rw [hs3R .x10 (by decide), hs2]
        fstep)
      hs3ra (by rw [hs3f.1, h1f0, hf0]) (by rw [hs3f.2.1, h1f1, hf1]) (by rw [hs3f.2.2.1, h1f2])
      (by
        simp only [memVal8_eq_of_mem_eq hs3m]
        exact h1V)
  rw [h4T rfl] at h4V h4Eq
  rw [show ((combW k 7 t).toNat / 2 ^ 31) * 8 + ((combW k 5 t).toNat / 2 ^ 31) * 4 +
      ((combW k 3 t).toNat / 2 ^ 31) * 2 + ((combW k 1 t).toNat / 2 ^ 31) =
      combDigit k ⟨1, by decide⟩ (31 - t) from combDigit_of_combW k t ⟨1, by decide⟩ ht] at h4Eq
  simp only [memVal8_eq_of_mem_eq hs3m] at h4Eq
  have h4EqZ : (ExtPoint.mk (memVal8 s4 984 % p25519) (memVal8 s4 992 % p25519)
      (memVal8 s4 1000 % p25519) (memVal8 s4 1008 % p25519)).Equiv
      (edZMul (2 * combScalarAccum k t + combStepScalar ⟨1, by
        decide⟩ (combDigit k ⟨1, by decide⟩ (31 - t))) edPointBase) :=
    edZMul_add_step h1V h1Eq h4Eq
  have h4f0' : s4.f0.entries = [combW k 6 t, combW k 4 t, combW k 2 t, combW k 0 t,
      combW k 7 (t + 1), combW k 5 (t + 1), combW k 3 (t + 1), combW k 1 (t + 1)] := by
    rw [h4f0, combW_shl1, combW_shl1, combW_shl1, combW_shl1]
    rfl
  have ⟨fs', T', hTail, h'pc, h'sp, h'V, h'Eq, h'im, h'f0, h'f1, h'f2, h'f3⟩ :=
    core1_comb_tail_spec cid s4 k t
      (2 * combScalarAccum k t + combStepScalar ⟨1, by
        decide⟩ (combDigit k ⟨1, by decide⟩ (31 - t)))
      ht h4im h4pc h4sp h4f0' h4f1 h4f2 h4V h4EqZ
  exact ⟨fs',
    T', by simpa only [core1CombRoundPcs, List.append_assoc, List.cons_append, List.nil_append,
      show (1 == 1) = true from rfl]
      using ((((hDbl.trans hLi).trans hJm).trans hM1).trans hTail),
    h'pc, h'sp, h'V, h'Eq, h'im, h'f0, h'f1, h'f2, h'f3.trans (h4f3.trans (hs3f.2.2.2.trans h1f3))⟩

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
  have ⟨s0, hLi8, hs0⟩ :=
    ed_step cid 68 (by decide) 0x5f6 (.addi .x9 .x0 8#32) 2 fs rfl hpc rfl trivial
  let DInv (i : Nat) (s : FastState) : Prop :=
    s.pc = (if i < 8 then 0x000005f8#32 else 0x000005fe#32) ∧
    s.getR .x2 = w32 984 ∧ s.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
    s.f0.entries = fs.f0.entries.drop i ∧
    s.mem = fs.mem ∧ s.f1 = fs.f1 ∧ s.f2 = fs.f2 ∧ s.f3 = fs.f3
  have hDStep : ∀ i < 8, ∀ s, DInv i s → ∃ s',
    Core1Pure cid core1DrainStepPcs s s' ∧ DInv (i + 1) s' := by
    intro i hi s ⟨hpcI, hspI, hx9I, hf0I, hmI, hf1I, hf2I, hf3I⟩
    have hdrop : fs.f0.entries.drop i =
      fs.f0.entries.getD i 0#32 :: fs.f0.entries.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    have ⟨t1, hB33, ht1pc, ht1R, ht1m, ht1f⟩ := ed_blk cid 33 (by decide) 0x5f8 2 0x5fc _ s rfl
      (by simpa [hi] using hpcI) (by
        simp only [opsReady, fastOpReady, getFifo_0, BioFifo.readable, hf0I, hdrop]
        exact ⟨rfl, trivial, trivial⟩)
    have ⟨s', hBr, hs'⟩ :=
      ed_step cid 69 (by decide) 0x5fc (.bne .x9 .x0 0xfffffffc#32) 2 t1 rfl ht1pc rfl trivial
    have ht1x9 : t1.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) := by
      rw [ht1R]
      fstep
      rw [hx9I, show 8 - (i + 1) = 8 - i - 1 by omega]
      exact bv32_dec_ofNat 8 i hi (by decide)
    have hs'f : FifosEq s' t1 := hs'.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 t1 rfl
    refine ⟨s', hB33.trans hBr, ?_,
      by rw [hs', execFastOp_getR_of_ne _ _ _ _ _ _ rfl, ht1R,
        execOpsPure_getR_of_noWrite _ s _ rfl, hspI],
      by rw [hs', execFastOp_getR_of_ne _ _ _ _ _ _ rfl, ht1x9],
      by
        rw [hs'f.1, ht1f.1]
        fstep
        simp only [BioFifo.pop, hf0I, hdrop],
      by rw [hs', execFastOp_mem_of_noMem _ _ _ _ _ rfl, ht1m, execOpsPure_mem_of_noMem _ s rfl,
        hmI],
      by
        rw [hs'f.2.1, ht1f.2.1]
        fstep
        exact hf1I,
      by
        rw [hs'f.2.2.1, ht1f.2.2.1]
        fstep
        exact hf2I,
      by
        rw [hs'f.2.2.2, ht1f.2.2.2]
        fstep
        exact hf3I⟩
    rw [hs']
    dsimp only [execFastOp]
    rw [ht1x9, core1_getR_x0, ht1pc]
    by_cases hlt : i + 1 < 8
    · have hne : (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = true :=
        bne_iff_ne.mpr (bv32_ofNat_ne_zero (8 - (i + 1)) (by omega) (by omega))
      simp only [hlt, hne, ↓reduceIte]
      decide
    · rw [show 8 - (i + 1) = 0 by omega]
      simp only [hlt, ↓reduceIte]
      decide
  have hs0f : FifosEq s0 fs := hs0.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 fs rfl
  have ⟨s1, hDrain, h1pc, h1sp, _, h1f0, h1m, h1f1, h1f2, h1f3⟩ :=
    core1_rep_loop cid core1DrainStepPcs DInv 8 s0
      ⟨by
          rw [hs0]
          dsimp only [execFastOp]
          rw [hpc]
          decide,
       by
         rw [hs0]
         fstep
         exact hsp,
       by
         rw [hs0]
         fstep,
       by
         rw [hs0f.1]
         rfl,
       hs0.symm ▸ execFastOp_mem_of_noMem _ _ _ _ _ rfl,
       hs0f.2.1, hs0f.2.2.1, hs0f.2.2.2⟩ hDStep
  have h1pc' : s1.pc = 0x000005fe#32 := by simpa using h1pc
  have h1f0' : s1.f0.entries = [] := by rw [h1f0, List.drop_eq_nil_iff.mpr (by omega)]
  -- 2. `0x5fe..0x600`: `fe_freeze Z` (slot 1000)
  have ⟨s2a, hAz, hs2a⟩ :=
    ed_step cid 70 (by decide) 0x5fe (.addi .x10 .x2 0x40#32) 2 s1 rfl h1pc' rfl trivial
  have hs2apc : s2a.pc = 0x00000600#32 := by
    rw [hs2a]
    dsimp only [execFastOp]
    rw [h1pc']
    decide
  have ⟨s2b, hJz, hs2bpc, hs2bra, hs2bR, hs2bm0, hs2bf0⟩ :=
    ed_jal cid 71 (by decide) 0x600 0x10a#32 0x0000070a#32 0x00000602#32 s2a rfl hs2apc
      (by decide) (by decide)
  have hs2bm : s2b.mem = fs.mem :=
    hs2bm0.trans ((hs2a.symm ▸ execFastOp_mem_of_noMem _ _ _ _ _ rfl).trans h1m)
  have hs2bf : FifosEq s2b s1 :=
    hs2bf0.trans (hs2a.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 s1 rfl)
  have hs2bsp : s2b.getR .x2 = w32 984 := by
    rw [hs2bR .x2 (by decide), hs2a]
    fstep
    exact h1sp
  have ⟨s3, hFrz, h3pc, h3val, h3lt, _, h3f2, h3fm, h3sp, _, _, h3f0, h3f1, h3f3⟩ :=
    core1_fe_freeze_spec cid s2b 1000 0x00000602#32 (by decide) (by decide) hs2bpc
      (by
        rw [hs2bR .x10 (by decide), hs2a]
        fstep
        rw [h1sp, bv32_sp984_64])
      (by rw [hs2bf.2.2.1, h1f2, hf2]) hs2bra (by decide)
  rw [memVal8_eq_of_mem_eq hs2bm] at h3val
  have h3sp' : s3.getR .x2 = w32 984 := h3sp.trans hs2bsp
  have h3f0' : s3.f0.entries = [] := by rw [h3f0, hs2bf.1, h1f0']
  have h3f1' : s3.f1.entries = [] := by rw [h3f1, hs2bf.2.1, h1f1, hf1]
  have h3f3' : s3.f3 = fs.f3 := h3f3.trans (hs2bf.2.2.2.trans h1f3)
  -- 3. `stash_xy` (`0x602..0x614`)
  have ⟨s4, hB34, hs4pc, hs4R, hs4m, hs4f⟩ := ed_blk cid 34 (by decide) 0x602 2 0x606 _ s3 rfl h3pc
    (opsReady_of_alu _ _ _ rfl)
  let SInv (i : Nat) (s : FastState) : Prop :=
    s.pc = (if i < 8 then 0x00000606#32 else 0x00000614#32) ∧ s.getR .x2 = w32 984 ∧
    s.getR .x10 = w32 (984 + i) ∧ s.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
    s.f0.entries = (List.range i).map (fun j => s3.mem (a10 (984 + j))) ∧
    s.f1.entries = (List.range i).map (fun j => s3.mem (a10 (992 + j))) ∧
    s.mem = s3.mem ∧ s.f2.entries = [] ∧ s.f3 = fs.f3
  have hSStep : ∀ i < 8, ∀ s, SInv i s → ∃ s',
    Core1Pure cid core1StashStepPcs s s' ∧ SInv (i + 1) s' := by
    intro i hi s ⟨hpcI, hspI, hx10I, hx9I, hf0I, hf1I, hmI, hf2I, hf3I⟩
    have hf0W : s.f0.writable = true :=
      bioFifo_writable_of_lt (by
          rw [hf0I, List.length_map, List.length_range]
          omega)
    have hf1W : s.f1.writable = true :=
      bioFifo_writable_of_lt (by
          rw [hf1I, List.length_map, List.length_range]
          omega)
    have hI0 : (w32 (984 + i) + 0#32).extractLsb' 2 10 = a10 (984 + i) := by
      rw [extractWordIdx_add (984 + i) 0 (by omega), Nat.add_zero]
    have hI32 : (w32 (984 + i) + 0x20#32).extractLsb' 2 10 = a10 (992 + i) := by
      rw [extractWordIdx_add (984 + i) 8 (by omega), show 984 + i + 8 = 992 + i by omega]
    have ⟨t1, hB35, ht1pc, ht1R, ht1m, ht1f⟩ := ed_blk cid 35 (by decide) 0x606 6 0x612 _ s rfl
      (by simpa [hi] using hpcI) (by
        simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, getR_setFifo,
          getFifo_0, getFifo_1, f0_setR, f1_setR, f1_setFifo_0, hx10I, reduceCtorEq, ↓reduceIte]
        exact ⟨bv32_lw_ready (984 + i) 0 (by omega) rfl, hf0W,
          bv32_lw_ready (984 + i) 32 (by omega) rfl, hf1W, trivial, trivial, trivial⟩)
    have ⟨s', hBr, hs'⟩ :=
      ed_step cid 72 (by decide) 0x612 (.bne .x9 .x0 0xfffffff4#32) 2 t1 rfl ht1pc rfl trivial
    have ht1x9 : t1.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) := by
      rw [ht1R]
      fstep
      rw [hx9I, show 8 - (i + 1) = 8 - i - 1 by omega]
      exact bv32_dec_ofNat 8 i hi (by decide)
    have hs'f : FifosEq s' t1 := hs'.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 t1 rfl
    refine ⟨s', hB35.trans hBr, ?_,
      by rw [hs', execFastOp_getR_of_ne _ _ _ _ _ _ rfl, ht1R,
        execOpsPure_getR_of_noWrite _ s _ rfl, hspI],
      by
        rw [hs', execFastOp_getR_of_ne _ _ _ _ _ _ rfl, ht1R]
        fstep
        rw [hx10I, show 984 + (i + 1) = (984 + i) + 1 by omega]
        exact bv32_ptr_add (984 + i) 1 (by omega),
      by rw [hs', execFastOp_getR_of_ne _ _ _ _ _ _ rfl, ht1x9],
      by
        rw [hs'f.1, ht1f.1]
        fstep
        rw [hx10I, hI0, hmI, bioFifo_push_entries_ed hf0W, hf0I,
           List.range_succ, List.map_append, List.map_cons, List.map_nil],
      by
        rw [hs'f.2.1, ht1f.2.1]
        fstep
        rw [hx10I, hI32, hmI, bioFifo_push_entries_ed hf1W, hf1I,
           List.range_succ, List.map_append, List.map_cons, List.map_nil],
      by rw [hs', execFastOp_mem_of_noMem _ _ _ _ _ rfl, ht1m, execOpsPure_mem_of_noMem _ s rfl,
        hmI],
      by
        rw [hs'f.2.2.1, ht1f.2.2.1]
        fstep
        exact hf2I,
      by
        rw [hs'f.2.2.2, ht1f.2.2.2]
        fstep
        exact hf3I⟩
    rw [hs']
    dsimp only [execFastOp]
    rw [ht1x9, core1_getR_x0, ht1pc]
    by_cases hlt : i + 1 < 8
    · have hne : (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = true :=
        bne_iff_ne.mpr (bv32_ofNat_ne_zero (8 - (i + 1)) (by omega) (by omega))
      simp only [hlt, hne, ↓reduceIte]
      decide
    · rw [show 8 - (i + 1) = 0 by omega]
      simp only [hlt, ↓reduceIte]
      decide
  have ⟨fs', hStash, h'pc, h'sp, _, _, h'f0, h'f1, h'm, h'f2, h'f3⟩ :=
    core1_rep_loop cid core1StashStepPcs SInv 8 s4
      ⟨hs4pc, by
          rw [hs4R]
          fstep
          exact h3sp', by
            rw [hs4R]
            fstep
            exact h3sp',
       by
         rw [hs4R]
         fstep,
       by
         rw [hs4f.1]
         fstep
         exact h3f0',
       by
         rw [hs4f.2.1]
         fstep
         exact h3f1',
       hs4m.trans (execOpsPure_mem_of_noMem _ s3 rfl),
       by
         rw [hs4f.2.2.1]
         fstep
         exact h3f2,
       by
         rw [hs4f.2.2.2]
         fstep
         exact h3f3'⟩ hSStep
  have hXeq : fs'.f0.entries = Xwords := by
    rw [h'f0, ← hX]
    exact memSlice8_frame (lo := 1000) (hi := 1008) (by decide) (by decide) fun a ha => by
      rw [h3fm a ha, hs2bm]
  have hYeq : fs'.f1.entries = Ywords := by
    rw [h'f1, ← hY]
    exact memSlice8_frame (lo := 1000) (hi := 1008) (by decide) (by decide) fun a ha => by
      rw [h3fm a ha, hs2bm]
  exact ⟨fs', by simpa only [core1PostCombPcs, List.append_assoc, List.cons_append, List.nil_append]
      using ((((((hLi8.trans hDrain).trans hAz).trans hJz).trans hFrz).trans hB34).trans hStash),
    by simpa using h'pc, h'sp,
    (memVal8_eq_of_mem_eq h'm 1000).trans h3val, (memVal8_eq_of_mem_eq h'm 1000) ▸ h3lt,
    hXeq, hYeq, h'f2, h'f3,
    core1ImemOk_of_slot (lo := 1000) (fun w hw => hs2bm.symm ▸ him w hw) (by decide)
      (fun a ha => (congrFun h'm a).trans (h3fm a ha))⟩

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
  have hkHi : 2 ^ 255 ≤ k := by
    dsimp only [k, rv]
    omega
  have ⟨s1, h1, h1pc, h1sp, h1Adj, _, h1im, h1f0, h1f1, h1f2, h1f3⟩ :=
    core1_odd_adj_spec cid fs r hrL hValid him hpc hsp hx13 hf0
  have ⟨s2, h2, h2pc, h2sp, h2Mem, h2Fm, h2f0, h2f1, h2f2, h2f3⟩ :=
    core1_k_shr_spec cid s1 rv hValid h1pc h1sp h1Adj
  have ⟨s3, h3, h3pc, h3sp, h3f0, h3m, h3f1, h3f2, h3f3⟩ :=
    core1_push_k_spec cid s2 k h2pc h2sp h2Mem (by rw [h2f0, h1f0])
  have h3im : Core1ImemOk s3 := fun w hw => by
    rw [h3m,
      h2Fm _ (Or.inl (by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 1024)]
        omega))]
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
  let RInv (m : Nat) (sm : FastState) : Prop :=
    ∃ Tm : Nat,
      sm.pc = 0x00000592#32 ∧ sm.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      (ExtPoint.mk (memVal8 sm 984 % p25519) (memVal8 sm 992 % p25519)
        (memVal8 sm 1000 % p25519) Tm).Valid ∧
      (ExtPoint.mk (memVal8 sm 984 % p25519) (memVal8 sm 992 % p25519)
        (memVal8 sm 1000 % p25519) Tm).Equiv (edZMul (combScalarAccum k (1 + m)) edPointBase) ∧
      Core1ImemOk sm ∧
      sm.f0.entries = [combW k 7 (1 + m), combW k 5 (1 + m), combW k 3 (1 + m), combW k 1 (1 + m),
        combW k 6 (1 + m), combW k 4 (1 + m), combW k 2 (1 + m), combW k 0 (1 + m)] ∧
      sm.f1.entries = [BitVec.ofInt 32 (-(32 - (1 + m) : Int))] ∧
      sm.f2.entries = [] ∧ sm.f3 = fs.f3
  have ⟨s6, h6, T6, h6pc, h6sp, h6V, h6Eq, h6im, h6f0, h6f1, h6f2, h6f3⟩ :=
    core1_rep_loop cid (core1CombRoundPcs false) RInv 30 s5
      ⟨T5, by simpa using h5pc, h5sp, h5V, h5Eq1, h5im, h5f0, by simpa using h5f1, h5f2,
        h5f3.trans (h4f3.trans (h3f3.trans (h2f3.trans h1f3)))⟩
      (fun m hm sA ⟨TA, hApc, hAsp, hAV, hAEq, hAim, hAf0, hAf1, hAf2, hAf3⟩ => by
        have ⟨sB, TB, hEB, hBpc, hBsp, hBV, hBEq, hBim, hBf0, hBf1, hBf2, hBf3⟩ :=
          core1_comb_round_spec cid sA k (1 + m) TA (by omega) (by omega)
            hAim hApc hAsp hAf0 hAf1 hAf2 hAV hAEq
        have hne31 : ¬ (1 + m = 31) := by omega
        rw [decide_eq_false hne31] at hEB
        exact ⟨sB, hEB, TB, by simpa [hne31] using hBpc, hBsp, hBV,
          by rw [show 1 + (m + 1) = 1 + m + 1 by omega]
             exact hBEq, hBim,
          by rw [show 1 + (m + 1) = 1 + m + 1 by omega]
             exact hBf0,
          by rw [show (1 + ((m + 1 : Nat) : Int)) = ((1 + m : Nat) : Int) + 1 by omega]
             simpa [hne31] using hBf1, hBf2, hBf3.trans hAf3⟩)
  -- Final round `t = 31` (`0x592 -> 0x5f6`)
  have ⟨s7, T7, h7, h7pc, h7sp, h7V, h7Eq, h7im, h7f0, h7f1, h7f2, h7f3⟩ :=
    core1_comb_round_spec cid s6 k 31 T6 (by decide)
      (by decide) h6im h6pc h6sp h6f0 h6f1 h6f2 h6V h6Eq
  -- Post-comb drain/freeze/stash (`0x5f6 -> 0x614`)
  have ⟨fs', h8, h'pc, h'sp, h'Zval, h'Zlt, h'f0, h'f1, h'f2, h'f3, h'im⟩ :=
    core1_post_comb_spec cid s7 (memSlice8 s7 984) (memSlice8 s7 992) h7im
      (by simpa using h7pc) h7sp (by
        rw [h7f0]
        simp) (by simpa using h7f1) h7f2 rfl rfl
  have hPtEq : ExtPoint.mk (limbs32Val fs'.f0.entries % p25519) (limbs32Val fs'.f1.entries % p25519)
      (memVal8 fs' 1000) T7 =
      ExtPoint.mk (memVal8 s7 984 % p25519) (memVal8 s7 992 % p25519)
        (memVal8 s7 1000 % p25519) T7 := by
    rw [h'f0, h'f1, h'Zval]
    rfl
  have hFinalEq : (ExtPoint.mk (limbs32Val fs'.f0.entries % p25519)
    (limbs32Val fs'.f1.entries % p25519)
      (memVal8 fs' 1000) T7).Equiv (edScalarmultBase rv) := by
    rw [hPtEq]
    have h32 : combScalarAccum k 32 = (edOddAdjust rv : Int) := combScalarAccum_32_eq hValid
    rw [h32] at h7Eq
    exact extPointEquiv_trans (edZMul_valid edPointBase_valid _) h7Eq
      (edZMul_edOddAdjust_equiv_edScalarmultBase hValid)
  have hZne0 : memVal8 fs' 1000 ≠ 0 := by
    rw [h'Zval]
    exact h7V.2
  have hPcs : ((((((core1OddAdjPcs ++ core1KShrPcs) ++ core1PushKPcs) ++ core1J31InitPcs) ++
      ((core1CombTailPcs false ++ (List.replicate 30 (core1CombRoundPcs false)).flatten) ++
       core1CombRoundPcs true)) ++ core1PostCombPcs)) =
      core1OddAdjPcs ++ core1KShrPcs ++ core1PushKPcs ++ core1J31InitPcs ++
      core1CombLoopPcs ++ core1PostCombPcs := rfl
  exact ⟨fs', T7,
    hPcs ▸ (((((h1.trans h2).trans h3).trans h4).trans ((h5.trans h6).trans h7)).trans h8),
    h'pc, h'sp, h'Zlt, hZne0, h'f0.symm ▸ rfl, h'f1.symm ▸ rfl,
    by rw [hPtEq]
       exact h7V, hFinalEq, h'im, h'f2, h'f3.trans (h7f3.trans h6f3)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
