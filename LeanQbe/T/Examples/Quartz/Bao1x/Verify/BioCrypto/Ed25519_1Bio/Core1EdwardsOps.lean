/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1EdwardsOpsA

/-!
# Assembly-Level `ext_madd` & `DBL` Verification (`Ed25519_1Bio.Core1EdwardsOps`)

Certifies all Edwards comb instruction blocks/control ops of `ed25519_1core.bin` (`0x43a..0x614`)
in a single `decide +kernel` check, certifies `.rodata` memory reads (`const_L`, `comb_table_0`,
`comb_table_1`), and verifies:
- `core1_ext_madd_spec` (`0x43a..0x4e6`, both `c = 1` / `want_t = 768` and `c = 0` / `want_t = 0`),
- `core1_ed_dbl_spec` (`0x592..0x5e2`, 4S + 4M twisted-Edwards doubling).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0 (edZMul)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)

@[expose] public section

private def extMaddP1Pcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x488 3) ++ [0x0000048e#32] ++ feSubPcs ++
  [0x00000490#32, 0x00000492#32] ++ feAddPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x494 2) ++ [0x00000498#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x49a 2) ++ [0x0000049e#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4a0 2) ++ [0x000004a4#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4a6 2) ++ [0x000004aa#32] ++ feDblPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4ac 3) ++ [0x000004b2#32] ++ feAddPcs ++
  [0x000004b4#32, 0x000004b6#32] ++ feSubPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4b8 3) ++ [0x000004be#32] ++ feSubPcs ++
  [0x000004c0#32, 0x000004c2#32] ++ feAddPcs

private def extMaddP2Pcs (wantT : Bool) : List (BitVec 32) :=
  [0x000004c4#32, 0x000004c6#32] ++
  (if wantT then fastBlockPcs (decodeRangeTree core1Tree 0x4c8 3) ++ [0x000004ce#32] ++
    feMulPcs else []) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4d0 2) ++ [0x000004d4#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4d6 2) ++ [0x000004da#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4dc 3) ++ [0x000004e2#32] ++ feMulPcs ++
  [0x000004e4#32, 0x000004e6#32]

private theorem bv32_sp984_add (k : Nat) (hk : 984 + k ≤ 1024) :
    BitVec.ofNat 32 (4 * 984) + BitVec.ofNat 32 (4 * k) = BitVec.ofNat 32 (4 * (984 + k)) :=
  bv32_ptr_add 984 k hk
private theorem bv32_sp984_32 : BitVec.ofNat 32 (4 * 984) + 0x20#32 = BitVec.ofNat 32 (4 * 992) :=
    by decide
private theorem bv32_sp984_64 : BitVec.ofNat 32 (4 * 984) + 0x40#32 = BitVec.ofNat 32 (4 * 1000) :=
    by decide
private theorem bv32_sp984_96 : BitVec.ofNat 32 (4 * 984) + 0x60#32 = BitVec.ofNat 32 (4 * 1008) :=
    by decide
private theorem bv32_sp984_128 : BitVec.ofNat 32 (4 * 984) + 0x80#32 = BitVec.ofNat 32 (4 * 1016) :=
    by decide

private theorem feAdd_mod_eq (a b : Nat) : feAdd (a % p25519) (b % p25519) = feAdd a b := by
  simp only [feAdd, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem feSub_mod_eq (a b : Nat) : feSub (a % p25519) (b % p25519) = feSub a b := by
  simp only [feSub, Nat.mod_mod]
  have hle : b % p25519 ≤ p25519 := Nat.le_of_lt (Nat.mod_lt b p25519_pos)
  rw [Nat.add_sub_assoc hle, Nat.add_sub_assoc hle, Nat.mod_add_mod]

private theorem feMul_mod_eq (a b : Nat) : feMul (a % p25519) (b % p25519) = feMul a b := by
  simp only [feMul, Nat.mod_mul_mod, Nat.mul_mod_mod]

private theorem feMul_mod_left (a b : Nat) : feMul (a % p25519) b = feMul a b := by
  simp only [feMul, Nat.mod_mul_mod]

private theorem feSqr_mod_eq (a : Nat) : feSqr (a % p25519) = feSqr a := by
  simp only [feSqr, Nat.mod_mul_mod, Nat.mul_mod_mod]

private noncomputable def extMaddP1aPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x488 3) ++ ([0x48e#32] ++ feSubPcs) ++
  [0x490#32] ++ ([0x492#32] ++ feAddPcs) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x494 2) ++ ([0x498#32] ++ feMulIpPcs) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x49a 2) ++ ([0x49e#32] ++ feMulIpPcs) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4a0 2) ++ ([0x4a4#32] ++ feMulIpPcs) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4a6 2) ++ ([0x4aa#32] ++ feDblPcs)

private theorem core1_ext_madd_part1a (cid : CoreId) (fs : FastState)
    (pAw pBw pCw : Nat) (restF1 : List (BitVec 32))
    (hpA : pAw + 8 ≤ 966) (hpB : pBw + 8 ≤ 966) (hpC : pCw + 8 ≤ 966)
    (him : Core1ImemOk fs)
    (hpc : fs.pc = 0x00000488#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hf1 : fs.f1.entries = BitVec.ofNat 32 (4 * pAw) :: BitVec.ofNat 32 (4 * pBw) ::
      BitVec.ofNat 32 (4 * pCw) :: restF1)
    (hf2 : fs.f2.entries = []) :
    let X0 := memVal8 fs 984; let Y0 := memVal8 fs 992
    let Z0 := memVal8 fs 1000; let T0 := memVal8 fs 1008
    let qA := memVal8 fs pAw; let qB := memVal8 fs pBw; let qC := memVal8 fs pCw
    ∃ s6, Core1Pure cid extMaddP1aPcs fs s6 ∧
      s6.pc = 0x000004ac#32 ∧
      memVal8 s6 1016 % p25519 = feMul (feSub (Y0 % p25519) (X0 % p25519)) qA ∧
      memVal8 s6 984 % p25519 = feMul (feAdd (Y0 % p25519) (X0 % p25519)) qB ∧
      memVal8 s6 1008 % p25519 = feMul (T0 % p25519) qC ∧
      memVal8 s6 1000 % p25519 = feAdd (Z0 % p25519) (Z0 % p25519) ∧
      s6.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ Core1ImemOk s6 ∧
      s6.f0 = fs.f0 ∧ s6.f1.entries = restF1 ∧ s6.f2.entries = [] ∧ s6.f3 = fs.f3 := by
  let X0 := memVal8 fs 984; let Y0 := memVal8 fs 992
  let Z0 := memVal8 fs 1000; let T0 := memVal8 fs 1008
  let qA := memVal8 fs pAw; let qB := memVal8 fs pBw; let qC := memVal8 fs pCw
  -- Step 1 (`0x488..0x490`): buf0 (1016) = Y - X
  have hC2 := cert_ed_blk 2 (by decide) _ _ _ _ rfl
  have hS1a :=
    Core1Pure.of_straight cid _ 0x488 0x48e _ fs hC2.1 hC2.2.1 hC2.2.2 hpc (by simp [opsReady,
    fastOpReady])
  obtain ⟨t1, ht1⟩ : ∃ x,
    x = execOpsPure [.addi .x10 .x2 0x80#32, .addi .x11 .x2 0x20#32, .add .x12 .x0 .x2] fs :=
    ⟨_, rfl⟩
  replace hS1a := hS1a.castPost' (by rw [← ht1])
  have ⟨s1, hS1b, h1pc, h1v, h1fm, h1x2, _, h1x11, h1x12, h1f0, h1f1, h1f2, h1f3⟩ :=
    ed_call_fe_sub cid 1 (by decide) 0x48e 0xfffffbe6#32 0x490#32
      { t1 with pc := 0x48e#32 } 1016 992 984
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      (core1_fe_slot_compat _ _ (by omega)) (core1_fe_slot_compat _ _ (by omega)) rfl
      (by
        rw [getR_with_pc, ht1]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, hsp, reduceCtorEq, ↓reduceIte, bv32_sp984_128])
      (by
        rw [getR_with_pc, ht1]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, hsp, reduceCtorEq, ↓reduceIte, bv32_sp984_32])
      (by
        rw [getR_with_pc, ht1]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, core1_getR_x0, BitVec.zero_add, hsp,
        reduceCtorEq, ↓reduceIte])
  have ht1m : t1.mem = fs.mem := by
    rw [ht1]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
  have ht1f : t1.f0 = fs.f0 ∧ t1.f1 = fs.f1 ∧ t1.f2 = fs.f2 ∧ t1.f3 = fs.f3 ∧
    t1.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [ht1]
    dsimp only [execOpsPure, execOpPure]
    simp only [f0_setR, f1_setR, f2_setR, f3_setR, core1_getR_setR_ite, hsp, reduceCtorEq,
      ↓reduceIte, and_self]
  have h1s : s1.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ s1.getR .x11 = BitVec.ofNat 32 (4 * 992) ∧
      s1.getR .x12 = BitVec.ofNat 32 (4 * 984) ∧ Core1ImemOk s1 ∧
      memVal8 s1 984 = X0 ∧ memVal8 s1 992 = Y0 ∧ memVal8 s1 1000 = Z0 ∧ memVal8 s1 1008 = T0 ∧
      memVal8 s1 1016 % p25519 = feSub Y0 X0 ∧
      s1.f0 = fs.f0 ∧ s1.f1 = fs.f1 ∧ s1.f2 = fs.f2 ∧ s1.f3 = fs.f3 := by
    refine ⟨h1x2.trans (by rw [getR_with_pc, ht1f.2.2.2.2]),
      h1x11.trans (by
        rw [getR_with_pc, ht1]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, hsp, reduceCtorEq, ↓reduceIte, bv32_sp984_32,
        bv32_sp984_128]),
      h1x12.trans (by
        rw [getR_with_pc, ht1]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, core1_getR_x0, hsp, reduceCtorEq, ↓reduceIte,
        BitVec.zero_add]),
      core1ImemOk_of_slot him (by decide) (fun a ha =>
        (h1fm a ha).trans (by rw [mem_with_pc, ht1m])),
      @memVal8_frame s1 fs 984 1016 1024 (by decide) (by omega) (fun a ha =>
        (h1fm a ha).trans (by rw [mem_with_pc, ht1m])),
      @memVal8_frame s1 fs 992 1016 1024 (by decide) (by omega) (fun a ha =>
        (h1fm a ha).trans (by rw [mem_with_pc, ht1m])),
      @memVal8_frame s1 fs 1000 1016 1024 (by decide) (by omega) (fun a ha =>
        (h1fm a ha).trans (by rw [mem_with_pc, ht1m])),
      @memVal8_frame s1 fs 1008 1016 1024 (by decide) (by omega) (fun a ha =>
        (h1fm a ha).trans (by rw [mem_with_pc, ht1m])),
      by simp only [memVal8_with_pc, memVal8_eq_of_mem_eq ht1m] at h1v; exact h1v,
      h1f0.trans ht1f.1, h1f1.trans ht1f.2.1, h1f2.trans ht1f.2.2.1, h1f3.trans ht1f.2.2.2.1⟩
  -- Step 2 (`0x490..0x494`): X (984) = Y + X
  have hS2a :=
    core1_single_op_step cid 2 (by decide) 0x490 (.add .x10 .x0 .x2) 2 s1 rfl h1pc rfl trivial
  obtain ⟨t2, ht2⟩ : ∃ x, x = execFastOp cid {} (.add .x10 .x0 .x2) 2 s1 := ⟨_, rfl⟩
  replace hS2a := hS2a.castPost' (by rw [← ht2])
  have ht2eq : t2.pc = 0x492#32 ∧ t2.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      t2.getR .x10 = BitVec.ofNat 32 (4 * 984) ∧ t2.getR .x11 = BitVec.ofNat 32 (4 * 992) ∧
      t2.getR .x12 = BitVec.ofNat 32 (4 * 984) ∧ t2.mem = s1.mem ∧
      t2.f0 = fs.f0 ∧ t2.f1 = fs.f1 ∧ t2.f2 = fs.f2 ∧ t2.f3 = fs.f3 := by
    rw [ht2]; dsimp only [execFastOp]
    refine ⟨by rw [h1pc]; decide,
      by rw [getR_with_pc, getR_setR_ne _ .x10 .x2 _ (by decide), h1s.1],
      by rw [getR_with_pc, getR_setR_same _ .x10 _ (by decide), core1_getR_x0, BitVec.zero_add,
        h1s.1],
      by rw [getR_with_pc, getR_setR_ne _ .x10 .x11 _ (by decide), h1s.2.1],
      by rw [getR_with_pc, getR_setR_ne _ .x10 .x12 _ (by decide), h1s.2.2.1],
      by rw [mem_with_pc, mem_setR],
      by rw [f0_with_pc, f0_setR, h1s.2.2.2.2.2.2.2.2.2.1],
      by rw [f1_with_pc, f1_setR, h1s.2.2.2.2.2.2.2.2.2.2.1],
      by rw [f2_with_pc, f2_setR, h1s.2.2.2.2.2.2.2.2.2.2.2.1],
      by rw [f3_with_pc, f3_setR, h1s.2.2.2.2.2.2.2.2.2.2.2.2]⟩
  have ⟨s2, hS2b, h2pc, h2v, h2fm, h2x2, _, _, _, h2f0, h2f1, h2f2, h2f3⟩ :=
    ed_call_fe_add cid 3 (by decide) 0x492 0xfffffb76#32 0x494#32 t2 984 992 984
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      (core1_fe_slot_compat _ _ (by omega)) (core1_fe_slot_compat _ _ (by omega))
      ht2eq.1 ht2eq.2.2.1 ht2eq.2.2.2.1 ht2eq.2.2.2.2.1
  have h2m_other : ∀ a : BitVec 10, a.toNat < 984 ∨ 992 ≤ a.toNat → s2.mem a = s1.mem a :=
    fun a ha => (h2fm a ha).trans (congrFun ht2eq.2.2.2.2.2.1 a)
  have h2s : s2.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ Core1ImemOk s2 ∧
      memVal8 s2 984 % p25519 = feAdd Y0 X0 ∧
      memVal8 s2 1000 = Z0 ∧ memVal8 s2 1008 = T0 ∧ memVal8 s2 1016 = memVal8 s1 1016 ∧
      s2.f0 = fs.f0 ∧ s2.f1 = fs.f1 ∧ s2.f2.entries = [] ∧ s2.f3 = fs.f3 := by
    refine ⟨h2x2.trans ht2eq.2.1, core1ImemOk_of_slot h1s.2.2.2.1 (by decide) h2m_other,
      by simp only [memVal8_eq_of_mem_eq ht2eq.2.2.2.2.2.1, h1s.2.2.2.2.1,
        h1s.2.2.2.2.2.1] at h2v; exact h2v,
      (@memVal8_frame s2 s1 1000 984 992 (by decide) (by omega) h2m_other).trans h1s.2.2.2.2.2.2.1,
      (@memVal8_frame s2 s1 1008 984 992 (by decide)
        (by omega) h2m_other).trans h1s.2.2.2.2.2.2.2.1,
      @memVal8_frame s2 s1 1016 984 992 (by decide) (by omega) h2m_other,
      h2f0.trans ht2eq.2.2.2.2.2.2.1, h2f1.trans ht2eq.2.2.2.2.2.2.2.1,
      by rw [h2f2, ht2eq.2.2.2.2.2.2.2.2.1, hf2], h2f3.trans ht2eq.2.2.2.2.2.2.2.2.2⟩
  -- Step 3 (`0x494..0x49a`): A -> buf0 (1016) = (Y - X) * qA
  have hC3 := cert_ed_blk 3 (by decide) _ _ _ _ rfl
  have ⟨hR1a, hPop1a⟩ := bioFifo_pop_of_cons (h2s.2.2.2.2.2.2.2.1.symm ▸ hf1)
  have hS3a := Core1Pure.of_straight cid _ 0x494 0x498 _ s2 hC3.1 hC3.2.1 hC3.2.2 h2pc
    (by dsimp only [opsReady, execOpPure, fastOpReady]; rw [getFifo_1, f1_setR,
      hR1a]; exact ⟨trivial, rfl, trivial⟩)
  obtain ⟨t3, ht3⟩ : ∃ x, x = execOpsPure [.addi .x10 .x2 0x80#32, .fifoPop .x12 1] s2 := ⟨_, rfl⟩
  replace hS3a := hS3a.castPost' (by rw [← ht3])
  have ⟨s3, hS3b, h3pc, h3v, h3fm, h3x2, _, h3f0, h3f1, h3f2, h3f3⟩ :=
    ed_call_fe_mul_ip cid 4 (by decide) 0x498 0xfffffc52#32 0x49a#32
      { t3 with pc := 0x498#32 } 1016 pAw
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) rfl
      (by rw [getR_with_pc, ht3]; dsimp only [execOpsPure, execOpPure]; simp only [getR_setFifo,
        core1_getR_setR_ite, h2s.1, reduceCtorEq, ↓reduceIte])
      (by rw [getR_with_pc, ht3]; dsimp only [execOpsPure, execOpPure]; simp only [getR_setFifo,
        core1_getR_setR_ite, h2s.1, reduceCtorEq, ↓reduceIte, bv32_sp984_128])
      (by
        rw [getR_with_pc, ht3]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, getFifo_1, f1_setR, hPop1a, reduceCtorEq,
        ↓reduceIte])
      (by rw [f2_with_pc, ht3]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setFifo_1,
        f2_setR, h2s.2.2.2.2.2.2.2.2.1])
  have ht3mf : t3.mem = s2.mem ∧ t3.f0 = fs.f0 ∧
      t3.f1.entries = BitVec.ofNat 32 (4 * pBw) :: BitVec.ofNat 32 (4 * pCw) :: restF1 ∧
        t3.f3 = fs.f3 := by
    rw [ht3]; dsimp only [execOpsPure, execOpPure]
    simp only [mem_setR, mem_setFifo, f0_setR, f0_setFifo_1, f1_setR, f1_setFifo_1, f3_setR,
      f3_setFifo_1,
      getFifo_1, hPop1a, h2s.2.2.2.2.2.2.1, h2s.2.2.2.2.2.2.2.2.2, and_self]
  have h3m_other : ∀ a : BitVec 10,
    (a.toNat < 972 ∨ 984 ≤ a.toNat) → (a.toNat < 1016 ∨ 1024 ≤ a.toNat) → s3.mem a = s2.mem a :=
    fun a h1 h2 => (h3fm a h1 h2).trans (by rw [mem_with_pc, ht3mf.1])
  have h3qA : memVal8 s2 pAw = qA :=
    @memVal8_frame s2 fs pAw 966 1024 (by omega) (Or.inl (by omega))
      (fun a ha => by
        have hlt : a.toNat < 966 := by rcases ha with h | h; exact h; omega
        have := h2s.2.1 a.toNat hlt; have := him a.toNat hlt
        rw [BitVec.ofNat_toNat] at *; exact ‹s2.mem a = _›.trans ‹fs.mem a = _›.symm)
  have h3A : memVal8 s3 1016 % p25519 = feMul (feSub (Y0 % p25519) (X0 % p25519)) qA := by
    have hv : memVal8 s3 1016 % p25519 = feMul (memVal8 s2 1016) (memVal8 s2 pAw) := by
      simp only [memVal8_with_pc, memVal8_eq_of_mem_eq ht3mf.1] at h3v; exact h3v
    rw [hv, h3qA, ← feMul_mod_left, h2s.2.2.2.2.2.1, h1s.2.2.2.2.2.2.2.2.1, feSub_mod_eq]
  have h3s : Core1ImemOk s3 ∧ memVal8 s3 984 = memVal8 s2 984 ∧ memVal8 s3 1000 = Z0 ∧
      memVal8 s3 1008 = T0 ∧ s3.f0 = fs.f0 ∧
      s3.f1.entries = BitVec.ofNat 32 (4 * pBw) :: BitVec.ofNat 32 (4 * pCw) :: restF1 ∧
      s3.f3 = fs.f3 :=
    ⟨core1ImemOk_of_mul h2s.2.1 (by decide) h3m_other,
     memVal8_keep_mul (by decide) (by omega) (by omega) h3m_other,
     (memVal8_keep_mul (by decide) (by omega) (by omega) h3m_other).trans h2s.2.2.2.1,
     (memVal8_keep_mul (by decide) (by omega) (by omega) h3m_other).trans h2s.2.2.2.2.1,
     h3f0.trans (by rw [f0_with_pc, ht3mf.2.1]),
     by rw [h3f1, f1_with_pc, ht3mf.2.2.1],
     h3f3.trans (by rw [f3_with_pc, ht3mf.2.2.2])⟩
  -- Step 4 (`0x49a..0x4a0`): B -> X (984) = (Y + X) * qB
  have hC4 := cert_ed_blk 4 (by decide) _ _ _ _ rfl
  have ⟨hR1b, hPop1b⟩ := bioFifo_pop_of_cons h3s.2.2.2.2.2.1
  have hS4a := Core1Pure.of_straight cid _ 0x49a 0x49e _ s3 hC4.1 hC4.2.1 hC4.2.2 h3pc
    (by dsimp only [opsReady, execOpPure, fastOpReady]; rw [getFifo_1, f1_setR,
      hR1b]; exact ⟨trivial, rfl, trivial⟩)
  obtain ⟨t4, ht4⟩ : ∃ x, x = execOpsPure [.add .x10 .x0 .x2, .fifoPop .x12 1] s3 := ⟨_, rfl⟩
  replace hS4a := hS4a.castPost' (by rw [← ht4])
  have ⟨s4, hS4b, h4pc, h4v, h4fm, h4x2, _, h4f0, h4f1, h4f2, h4f3⟩ :=
    ed_call_fe_mul_ip cid 5 (by decide) 0x49e 0xfffffc4c#32 0x4a0#32
      { t4 with pc := 0x49e#32 } 984 pBw
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) rfl
      (by rw [getR_with_pc, ht4]; dsimp only [execOpsPure, execOpPure]; simp only [getR_setFifo,
        core1_getR_setR_ite, h3x2, reduceCtorEq, ↓reduceIte])
      (by rw [getR_with_pc, ht4]; dsimp only [execOpsPure, execOpPure]; simp only [getR_setFifo,
        core1_getR_setR_ite, core1_getR_x0, h3x2, reduceCtorEq, ↓reduceIte, BitVec.zero_add])
      (by
        rw [getR_with_pc, ht4]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, getFifo_1, f1_setR, hPop1b, reduceCtorEq,
        ↓reduceIte])
      (by rw [f2_with_pc, ht4]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setFifo_1,
        f2_setR, h3f2])
  have ht4mf : t4.mem = s3.mem ∧ t4.f0 = fs.f0 ∧
      t4.f1.entries = BitVec.ofNat 32 (4 * pCw) :: restF1 ∧ t4.f3 = fs.f3 := by
    rw [ht4]; dsimp only [execOpsPure, execOpPure]
    simp only [mem_setR, mem_setFifo, f0_setR, f0_setFifo_1, f1_setR, f1_setFifo_1, f3_setR,
      f3_setFifo_1,
      getFifo_1, hPop1b, h3s.2.2.2.2.1, h3s.2.2.2.2.2.2, and_self]
  have h4m_other : ∀ a : BitVec 10,
    (a.toNat < 972 ∨ 984 ≤ a.toNat) → (a.toNat < 984 ∨ 992 ≤ a.toNat) → s4.mem a = s3.mem a :=
    fun a h1 h2 => (h4fm a h1 h2).trans (by rw [mem_with_pc, ht4mf.1])
  have h4qB : memVal8 s3 pBw = qB :=
    @memVal8_frame s3 fs pBw 966 1024 (by omega) (Or.inl (by omega))
      (fun a ha => by
        have hlt : a.toNat < 966 := by rcases ha with h | h; exact h; omega
        have := h3s.1 a.toNat hlt; have := him a.toNat hlt
        rw [BitVec.ofNat_toNat] at *; exact ‹s3.mem a = _›.trans ‹fs.mem a = _›.symm)
  have h4B : memVal8 s4 984 % p25519 = feMul (feAdd (Y0 % p25519) (X0 % p25519)) qB := by
    have hv : memVal8 s4 984 % p25519 = feMul (memVal8 s3 984) (memVal8 s3 pBw) := by
      simp only [memVal8_with_pc, memVal8_eq_of_mem_eq ht4mf.1] at h4v; exact h4v
    rw [hv, h4qB, ← feMul_mod_left, h3s.2.1, h2s.2.2.1, feAdd_mod_eq]
  have h4s : Core1ImemOk s4 ∧ memVal8 s4 1000 = Z0 ∧ memVal8 s4 1008 = T0 ∧
      memVal8 s4 1016 = memVal8 s3 1016 ∧ s4.f0 = fs.f0 ∧
      s4.f1.entries = BitVec.ofNat 32 (4 * pCw) :: restF1 ∧ s4.f3 = fs.f3 :=
    ⟨core1ImemOk_of_mul h3s.1 (by decide) h4m_other,
     (memVal8_keep_mul (by decide) (by omega) (by omega) h4m_other).trans h3s.2.2.1,
     (memVal8_keep_mul (by decide) (by omega) (by omega) h4m_other).trans h3s.2.2.2.1,
     memVal8_keep_mul (by decide) (by omega) (by omega) h4m_other,
     h4f0.trans (by rw [f0_with_pc, ht4mf.2.1]),
     by rw [h4f1, f1_with_pc, ht4mf.2.2.1],
     h4f3.trans (by rw [f3_with_pc, ht4mf.2.2.2])⟩
  -- Step 5 (`0x4a0..0x4a6`): C -> T (1008) = T0 * qC
  have hC5 := cert_ed_blk 5 (by decide) _ _ _ _ rfl
  have ⟨hR1c, hPop1c⟩ := bioFifo_pop_of_cons h4s.2.2.2.2.2.1
  have hS5a := Core1Pure.of_straight cid _ 0x4a0 0x4a4 _ s4 hC5.1 hC5.2.1 hC5.2.2 h4pc
    (by dsimp only [opsReady, execOpPure, fastOpReady]; rw [getFifo_1, f1_setR,
      hR1c]; exact ⟨trivial, rfl, trivial⟩)
  obtain ⟨t5, ht5⟩ : ∃ x, x = execOpsPure [.addi .x10 .x2 0x60#32, .fifoPop .x12 1] s4 := ⟨_, rfl⟩
  replace hS5a := hS5a.castPost' (by rw [← ht5])
  have ⟨s5, hS5b, h5pc, h5v, h5fm, h5x2, _, h5f0, h5f1, h5f2, h5f3⟩ :=
    ed_call_fe_mul_ip cid 6 (by decide) 0x4a4 0xfffffc46#32 0x4a6#32
      { t5 with pc := 0x4a4#32 } 1008 pCw
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) rfl
      (by rw [getR_with_pc, ht5]; dsimp only [execOpsPure, execOpPure]; simp only [getR_setFifo,
        core1_getR_setR_ite, h4x2, reduceCtorEq, ↓reduceIte])
      (by rw [getR_with_pc, ht5]; dsimp only [execOpsPure, execOpPure]; simp only [getR_setFifo,
        core1_getR_setR_ite, h4x2, reduceCtorEq, ↓reduceIte, bv32_sp984_96])
      (by
        rw [getR_with_pc, ht5]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, getFifo_1, f1_setR, hPop1c, reduceCtorEq,
        ↓reduceIte])
      (by rw [f2_with_pc, ht5]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setFifo_1,
        f2_setR, h4f2])
  have ht5mf : t5.mem = s4.mem ∧ t5.f0 = fs.f0 ∧ t5.f1.entries = restF1 ∧ t5.f3 = fs.f3 := by
    rw [ht5]; dsimp only [execOpsPure, execOpPure]
    simp only [mem_setR, mem_setFifo, f0_setR, f0_setFifo_1, f1_setR, f1_setFifo_1, f3_setR,
      f3_setFifo_1,
      getFifo_1, hPop1c, h4s.2.2.2.2.1, h4s.2.2.2.2.2.2, and_self]
  have h5m_other : ∀ a : BitVec 10,
    (a.toNat < 972 ∨ 984 ≤ a.toNat) → (a.toNat < 1008 ∨ 1016 ≤ a.toNat) → s5.mem a = s4.mem a :=
    fun a h1 h2 => (h5fm a h1 h2).trans (by rw [mem_with_pc, ht5mf.1])
  have h5qC : memVal8 s4 pCw = qC :=
    @memVal8_frame s4 fs pCw 966 1024 (by omega) (Or.inl (by omega))
      (fun a ha => by
        have hlt : a.toNat < 966 := by rcases ha with h | h; exact h; omega
        have := h4s.1 a.toNat hlt; have := him a.toNat hlt
        rw [BitVec.ofNat_toNat] at *; exact ‹s4.mem a = _›.trans ‹fs.mem a = _›.symm)
  have h5C : memVal8 s5 1008 % p25519 = feMul (T0 % p25519) qC := by
    have hv : memVal8 s5 1008 % p25519 = feMul (memVal8 s4 1008) (memVal8 s4 pCw) := by
      simp only [memVal8_with_pc, memVal8_eq_of_mem_eq ht5mf.1] at h5v; exact h5v
    rw [hv, h5qC, h4s.2.2.1, feMul_mod_left]
  have h5s : Core1ImemOk s5 ∧ memVal8 s5 984 = memVal8 s4 984 ∧ memVal8 s5 1000 = Z0 ∧
      memVal8 s5 1016 = memVal8 s3 1016 ∧ s5.f0 = fs.f0 ∧ s5.f1.entries = restF1 ∧ s5.f3 = fs.f3 :=
    ⟨core1ImemOk_of_mul h4s.1 (by decide) h5m_other,
     memVal8_keep_mul (by decide) (by omega) (by omega) h5m_other,
     (memVal8_keep_mul (by decide) (by omega) (by omega) h5m_other).trans h4s.2.1,
     (memVal8_keep_mul (by decide) (by omega) (by omega) h5m_other).trans h4s.2.2.2.1,
     h5f0.trans (by rw [f0_with_pc, ht5mf.2.1]),
     by rw [h5f1, f1_with_pc, ht5mf.2.2.1],
     h5f3.trans (by rw [f3_with_pc, ht5mf.2.2.2])⟩
  -- Step 6 (`0x4a6..0x4ac`): D -> Z (1000) = 2 * Z0
  have hC6 := cert_ed_blk 6 (by decide) _ _ _ _ rfl
  have hS6a :=
    Core1Pure.of_straight cid _ 0x4a6 0x4aa _ s5 hC6.1 hC6.2.1 hC6.2.2 h5pc (by simp [opsReady,
    fastOpReady])
  obtain ⟨t6, ht6⟩ : ∃ x, x = execOpsPure [.addi .x10 .x2 0x40#32, .add .x11 .x0 .x10] s5 :=
    ⟨_, rfl⟩
  replace hS6a := hS6a.castPost' (by rw [← ht6])
  have ⟨s6, hS6b, h6pc, h6v, h6fm, h6x2, _, _, h6f0, h6f1, h6f2, h6f3⟩ :=
    ed_call_fe_dbl cid 7 (by decide) 0x4aa 0xfffffb5c#32 0x4ac#32
      { t6 with pc := 0x4aa#32 } 1000 1000
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (core1_fe_slot_compat _ _ (by omega)) rfl
      (by
        rw [getR_with_pc, ht6]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h5x2, reduceCtorEq, ↓reduceIte, bv32_sp984_64])
      (by
        rw [getR_with_pc, ht6]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, core1_getR_x0, h5x2, reduceCtorEq, ↓reduceIte,
        BitVec.zero_add, bv32_sp984_64])
  have ht6m : t6.mem = s5.mem := by
    rw [ht6]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
  have ht6f : t6.f0 = s5.f0 ∧ t6.f1 = s5.f1 ∧ t6.f2 = s5.f2 ∧ t6.f3 = s5.f3 ∧
    t6.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [ht6]
    dsimp only [execOpsPure, execOpPure]
    simp only [f0_setR, f1_setR, f2_setR, f3_setR, core1_getR_setR_ite, h5x2, reduceCtorEq,
      ↓reduceIte, and_self]
  have h6m_other : ∀ a : BitVec 10, a.toNat < 1000 ∨ 1008 ≤ a.toNat → s6.mem a = s5.mem a :=
    fun a ha => (h6fm a ha).trans (by rw [mem_with_pc, ht6m])
  have h6D : memVal8 s6 1000 % p25519 = feAdd (Z0 % p25519) (Z0 % p25519) := by
    have hv : memVal8 s6 1000 % p25519 = feAdd (memVal8 s5 1000) (memVal8 s5 1000) := by
      simp only [memVal8_with_pc, memVal8_eq_of_mem_eq ht6m] at h6v; exact h6v
    rw [hv, h5s.2.2.1, feAdd_mod_eq]
  have h6s : s6.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ Core1ImemOk s6 ∧
      memVal8 s6 984 = memVal8 s4 984 ∧ memVal8 s6 1008 = memVal8 s5 1008 ∧
      memVal8 s6 1016 = memVal8 s3 1016 ∧ s6.f0 = fs.f0 ∧ s6.f1.entries = restF1 ∧
      s6.f2.entries = [] ∧ s6.f3 = fs.f3 :=
    ⟨h6x2.trans (by rw [getR_with_pc, ht6f.2.2.2.2]),
     core1ImemOk_of_slot h5s.1 (by decide) h6m_other,
     (@memVal8_frame s6 s5 984 1000 1008 (by decide) (by omega) h6m_other).trans h5s.2.1,
     @memVal8_frame s6 s5 1008 1000 1008 (by decide) (by omega) h6m_other,
     (@memVal8_frame s6 s5 1016 1000 1008 (by decide) (by omega) h6m_other).trans h5s.2.2.2.1,
     h6f0.trans (ht6f.1.trans h5s.2.2.2.2.1),
     by rw [h6f1, f1_with_pc, ht6f.2.1, h5s.2.2.2.2.2.1],
     by rw [h6f2, f2_with_pc, ht6f.2.2.1, h5f2],
     h6f3.trans (ht6f.2.2.2.1.trans h5s.2.2.2.2.2.2)⟩
  have hEq1a : ((((((((((fastBlockPcs (decodeRangeTree core1Tree 0x488 3) ++
      ([0x48e#32] ++ feSubPcs)) ++ [0x490#32]) ++ ([0x492#32] ++ feAddPcs)) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x494 2)) ++ ([0x498#32] ++ feMulIpPcs)) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x49a 2)) ++ ([0x49e#32] ++ feMulIpPcs)) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x4a0 2)) ++ ([0x4a4#32] ++ feMulIpPcs)) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x4a6 2)) ++ ([0x4aa#32] ++ feDblPcs) =
      extMaddP1aPcs := rfl
  have hCh1a :=
    ((((((((((hS1a.trans hS1b).trans hS2a).trans hS2b).trans hS3a).trans hS3b).trans
      hS4a).trans hS4b).trans hS5a).trans hS5b).trans hS6a).trans hS6b
  exact ⟨s6, hEq1a ▸ hCh1a, h6pc,
    by rw [h6s.2.2.2.2.1]; exact h3A,
    by rw [h6s.2.2.1]; exact h4B,
    by rw [h6s.2.2.2.1]; exact h5C,
    h6D, h6s.1, h6s.2.1, h6s.2.2.2.2.2.1, h6s.2.2.2.2.2.2.1,
    h6s.2.2.2.2.2.2.2.1, h6s.2.2.2.2.2.2.2.2⟩

private theorem core1_ext_madd_part1 (cid : CoreId) (fs : FastState)
    (pAw pBw pCw : Nat) (restF1 : List (BitVec 32))
    (hpA : pAw + 8 ≤ 966) (hpB : pBw + 8 ≤ 966) (hpC : pCw + 8 ≤ 966)
    (him : Core1ImemOk fs)
    (hpc : fs.pc = 0x00000488#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hf1 : fs.f1.entries = BitVec.ofNat 32 (4 * pAw) :: BitVec.ofNat 32 (4 * pBw) ::
      BitVec.ofNat 32 (4 * pCw) :: restF1)
    (hf2 : fs.f2.entries = []) :
    let X0 := memVal8 fs 984; let Y0 := memVal8 fs 992
    let Z0 := memVal8 fs 1000; let T0 := memVal8 fs 1008
    let qA := memVal8 fs pAw; let qB := memVal8 fs pBw; let qC := memVal8 fs pCw
    ∃ s, Core1Pure cid extMaddP1Pcs fs s ∧
      s.pc = 0x000004c4#32 ∧ s.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      (∃ A B C D : Nat,
        A % p25519 = feMul (feSub (Y0 % p25519) (X0 % p25519)) qA ∧
        B % p25519 = feMul (feAdd (Y0 % p25519) (X0 % p25519)) qB ∧
        C % p25519 = feMul (T0 % p25519) qC ∧
        D % p25519 = feAdd (Z0 % p25519) (Z0 % p25519) ∧
        memVal8 s 992 % p25519 = feAdd B A ∧
        memVal8 s 984 % p25519 = feSub B A ∧
        memVal8 s 1016 % p25519 = feSub D C ∧
        memVal8 s 1000 % p25519 = feAdd D C) ∧
      Core1ImemOk s ∧ s.f0 = fs.f0 ∧ s.f1.entries = restF1 ∧
      s.f2.entries = [] ∧ s.f3 = fs.f3 := by
  let X0 := memVal8 fs 984; let Y0 := memVal8 fs 992
  let Z0 := memVal8 fs 1000; let T0 := memVal8 fs 1008
  let qA := memVal8 fs pAw; let qB := memVal8 fs pBw; let qC := memVal8 fs pCw
  have ⟨s6, hP1a, h6pc, h3A, h4B, h5C, h6D, h6x2, h6im, h6f0, h6f1, h6f2, h6f3⟩ :=
    core1_ext_madd_part1a cid fs pAw pBw pCw restF1 hpA hpB hpC him hpc hsp hf1 hf2
  have h6s : s6.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ Core1ImemOk s6 ∧
      memVal8 s6 984 = memVal8 s6 984 ∧ memVal8 s6 1008 = memVal8 s6 1008 ∧
      memVal8 s6 1016 = memVal8 s6 1016 ∧ s6.f0 = fs.f0 ∧ s6.f1.entries = restF1 ∧
      s6.f2.entries = [] ∧ s6.f3 = fs.f3 :=
    ⟨h6x2, h6im, rfl, rfl, rfl, h6f0, h6f1, h6f2, h6f3⟩
  -- Step 7 (`0x4ac..0x4b4`): H -> Y (992) = B (984) + A (1016)
  have hC7 := cert_ed_blk 7 (by decide) _ _ _ _ rfl
  have hS7a :=
    Core1Pure.of_straight cid _ 0x4ac 0x4b2 _ s6 hC7.1 hC7.2.1 hC7.2.2 h6pc (by simp [opsReady,
    fastOpReady])
  obtain ⟨t7, ht7⟩ : ∃ x,
    x = execOpsPure [.addi .x10 .x2 0x20#32, .add .x11 .x0 .x2, .addi .x12 .x2 0x80#32] s6 :=
    ⟨_, rfl⟩
  replace hS7a := hS7a.castPost' (by rw [← ht7])
  have ⟨s7, hS7b, h7pc, h7v, h7fm, h7x2, _, h7x11, h7x12, h7f0, h7f1, h7f2, h7f3⟩ :=
    ed_call_fe_add cid 8 (by decide) 0x4b2 0xfffffb56#32 0x4b4#32
      { t7 with pc := 0x4b2#32 } 992 984 1016
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      (core1_fe_slot_compat _ _ (by omega)) (core1_fe_slot_compat _ _ (by omega)) rfl
      (by
        rw [getR_with_pc, ht7]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h6s.1, reduceCtorEq, ↓reduceIte, bv32_sp984_32,
        bv32_sp984_128])
      (by
        rw [getR_with_pc, ht7]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, core1_getR_x0, h6s.1, reduceCtorEq, ↓reduceIte,
        BitVec.zero_add])
      (by
        rw [getR_with_pc, ht7]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h6s.1, reduceCtorEq, ↓reduceIte, bv32_sp984_32,
        bv32_sp984_128])
  have ht7m : t7.mem = s6.mem := by
    rw [ht7]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
  have ht7f : t7.f0 = s6.f0 ∧ t7.f1 = s6.f1 ∧ t7.f2 = s6.f2 ∧ t7.f3 = s6.f3 ∧
    t7.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [ht7]
    dsimp only [execOpsPure, execOpPure]
    simp only [f0_setR, f1_setR, f2_setR, f3_setR, core1_getR_setR_ite, h6s.1, reduceCtorEq,
      ↓reduceIte, and_self]
  have h7m_other : ∀ a : BitVec 10, a.toNat < 992 ∨ 1000 ≤ a.toNat → s7.mem a = s6.mem a :=
    fun a ha => (h7fm a ha).trans (by rw [mem_with_pc, ht7m])
  have h7H : memVal8 s7 992 % p25519 = feAdd (memVal8 s6 984) (memVal8 s6 1016) := by
    simp only [memVal8_with_pc, memVal8_eq_of_mem_eq ht7m] at h7v
    exact h7v
  -- Step 8 (`0x4b4..0x4b8`): E -> X (984) = B (984) - A (1016)
  have hS8a :=
    core1_single_op_step cid 9 (by decide) 0x4b4 (.add .x10 .x0 .x2) 2 s7 rfl h7pc rfl trivial
  obtain ⟨t8, ht8⟩ : ∃ x, x = execFastOp cid {} (.add .x10 .x0 .x2) 2 s7 := ⟨_, rfl⟩
  replace hS8a := hS8a.castPost' (by rw [← ht8])
  have h7regs : s7.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ s7.getR .x11 = BitVec.ofNat 32 (4 * 984) ∧
      s7.getR .x12 = BitVec.ofNat 32 (4 * 1016) :=
    ⟨h7x2.trans (by rw [getR_with_pc, ht7f.2.2.2.2]),
     h7x11.trans (by
       rw [getR_with_pc, ht7]
       dsimp only [execOpsPure, execOpPure]
       simp only [core1_getR_setR_ite, core1_getR_x0, h6s.1, reduceCtorEq, ↓reduceIte,
       BitVec.zero_add]),
     h7x12.trans (by
       rw [getR_with_pc, ht7]
       dsimp only [execOpsPure, execOpPure]
       simp only [core1_getR_setR_ite, h6s.1, reduceCtorEq, ↓reduceIte, bv32_sp984_32,
       bv32_sp984_128])⟩
  have ⟨s8, hS8b, h8pc, h8v, h8fm, h8x2, _, _, _, h8f0, h8f1, h8f2, h8f3⟩ :=
    ed_call_fe_sub cid 10 (by decide) 0x4b6 0xfffffbbe#32 0x4b8#32 t8 984 984 1016
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      (core1_fe_slot_compat _ _ (by omega)) (core1_fe_slot_compat _ _ (by omega))
      (by rw [ht8]; dsimp only [execFastOp]; rw [h7pc]; rfl)
      (by rw [ht8]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite,
        core1_getR_x0, h7regs.1, reduceCtorEq, ↓reduceIte, BitVec.zero_add])
      (by rw [ht8]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite,
        h7regs.2.1, reduceCtorEq, ↓reduceIte])
      (by rw [ht8]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite,
        h7regs.2.2, reduceCtorEq, ↓reduceIte])
  have ht8m : t8.mem = s7.mem := by rw [ht8]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have h8m_other : ∀ a : BitVec 10, a.toNat < 984 ∨ 992 ≤ a.toNat → s8.mem a = s7.mem a :=
    fun a ha => (h8fm a ha).trans (congrFun ht8m a)
  have h8E : memVal8 s8 984 % p25519 = feSub (memVal8 s6 984) (memVal8 s6 1016) := by
    have hv : memVal8 s8 984 % p25519 = feSub (memVal8 s7 984) (memVal8 s7 1016) := by
      simp only [memVal8_eq_of_mem_eq ht8m] at h8v; exact h8v
    rw [hv, (@memVal8_frame s7 s6 984 992 1000 (by decide) (by omega) h7m_other).trans h6s.2.2.1,
      (@memVal8_frame s7 s6 1016 992 1000 (by decide) (by omega) h7m_other).trans h6s.2.2.2.2.1]
  have h8x2' : s8.getR .x2 = BitVec.ofNat 32 (4 * 984) :=
    h8x2.trans (by rw [ht8]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite,
      h7regs.1, reduceCtorEq, ↓reduceIte])
  -- Step 9 (`0x4b8..0x4c0`): F0 -> buf0 (1016) = D (1000) - C (1008)
  have hC8 := cert_ed_blk 8 (by decide) _ _ _ _ rfl
  have hS9a :=
    Core1Pure.of_straight cid _ 0x4b8 0x4be _ s8 hC8.1 hC8.2.1 hC8.2.2 h8pc (by simp [opsReady,
    fastOpReady])
  obtain ⟨t9, ht9⟩ : ∃ x,
    x = execOpsPure [.addi .x10 .x2 0x80#32, .addi .x11 .x2 0x40#32, .addi .x12 .x2 0x60#32] s8 :=
    ⟨_, rfl⟩
  replace hS9a := hS9a.castPost' (by rw [← ht9])
  have ⟨s9, hS9b, h9pc, h9v, h9fm, h9x2, _, h9x11, h9x12, h9f0, h9f1, h9f2, h9f3⟩ :=
    ed_call_fe_sub cid 11 (by decide) 0x4be 0xfffffbb6#32 0x4c0#32
      { t9 with pc := 0x4be#32 } 1016 1000 1008
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      (core1_fe_slot_compat _ _ (by omega)) (core1_fe_slot_compat _ _ (by omega)) rfl
      (by
        rw [getR_with_pc, ht9]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h8x2', reduceCtorEq, ↓reduceIte, bv32_sp984_64,
        bv32_sp984_96, bv32_sp984_128])
      (by
        rw [getR_with_pc, ht9]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h8x2', reduceCtorEq, ↓reduceIte, bv32_sp984_64,
        bv32_sp984_96, bv32_sp984_128])
      (by
        rw [getR_with_pc, ht9]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h8x2', reduceCtorEq, ↓reduceIte, bv32_sp984_64,
        bv32_sp984_96, bv32_sp984_128])
  have ht9m : t9.mem = s8.mem := by
    rw [ht9]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
  have h9m_other : ∀ a : BitVec 10, a.toNat < 1016 ∨ 1024 ≤ a.toNat → s9.mem a = s8.mem a :=
    fun a ha => (h9fm a ha).trans (by rw [mem_with_pc, ht9m])
  have h8D : memVal8 s8 1000 = memVal8 s6 1000 :=
    (@memVal8_frame s8 s7 1000 984 992 (by decide) (by omega) h8m_other).trans
      (@memVal8_frame s7 s6 1000 992 1000 (by decide) (by omega) h7m_other)
  have h8C : memVal8 s8 1008 = memVal8 s6 1008 :=
    (@memVal8_frame s8 s7 1008 984 992 (by decide) (by omega) h8m_other).trans
      ((@memVal8_frame s7 s6 1008 992 1000 (by decide) (by omega) h7m_other).trans h6s.2.2.2.1)
  have h9F0 : memVal8 s9 1016 % p25519 = feSub (memVal8 s6 1000) (memVal8 s6 1008) := by
    have hv : memVal8 s9 1016 % p25519 = feSub (memVal8 s8 1000) (memVal8 s8 1008) := by
      simp only [memVal8_with_pc, memVal8_eq_of_mem_eq ht9m] at h9v; exact h9v
    rw [hv, h8D, h8C]
  have h9regs : s9.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
    s9.getR .x11 = BitVec.ofNat 32 (4 * 1000) ∧
      s9.getR .x12 = BitVec.ofNat 32 (4 * 1008) :=
    ⟨h9x2.trans (by
      rw [getR_with_pc, ht9]
      dsimp only [execOpsPure,
        execOpPure]; simp only [core1_getR_setR_ite, h8x2', reduceCtorEq, ↓reduceIte]),
     h9x11.trans (by
       rw [getR_with_pc, ht9]
       dsimp only [execOpsPure, execOpPure]
       simp only [core1_getR_setR_ite, h8x2', reduceCtorEq, ↓reduceIte, bv32_sp984_64,
       bv32_sp984_96, bv32_sp984_128]),
     h9x12.trans (by
       rw [getR_with_pc, ht9]
       dsimp only [execOpsPure, execOpPure]
       simp only [core1_getR_setR_ite, h8x2', reduceCtorEq, ↓reduceIte, bv32_sp984_64,
       bv32_sp984_96, bv32_sp984_128])⟩
  -- Step 10 (`0x4c0..0x4c4`): G0 -> Z (1000) = D (1000) + C (1008)
  have hS10a :=
    core1_single_op_step cid 12 (by decide) 0x4c0 (.addi .x10 .x2 0x40#32) 2 s9 rfl h9pc rfl trivial
  obtain ⟨t10, ht10⟩ : ∃ x, x = execFastOp cid {} (.addi .x10 .x2 0x40#32) 2 s9 := ⟨_, rfl⟩
  replace hS10a := hS10a.castPost' (by rw [← ht10])
  have ⟨s10, hS10b, h10pc, h10v, h10fm, h10x2, _, _, _, h10f0, h10f1, h10f2, h10f3⟩ :=
    ed_call_fe_add cid 13 (by decide) 0x4c2 0xfffffb46#32 0x4c4#32 t10 1000 1000 1008
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      (core1_fe_slot_compat _ _ (by omega)) (core1_fe_slot_compat _ _ (by omega))
      (by rw [ht10]; dsimp only [execFastOp]; rw [h9pc]; rfl)
      (by rw [ht10]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite,
        h9regs.1, reduceCtorEq, ↓reduceIte, bv32_sp984_64])
      (by rw [ht10]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite,
        h9regs.2.1, reduceCtorEq, ↓reduceIte])
      (by rw [ht10]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite,
        h9regs.2.2, reduceCtorEq, ↓reduceIte])
  have ht10m : t10.mem = s9.mem := by rw [ht10]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have h10m_other : ∀ a : BitVec 10, a.toNat < 1000 ∨ 1008 ≤ a.toNat → s10.mem a = s9.mem a :=
    fun a ha => (h10fm a ha).trans (congrFun ht10m a)
  have h10G0 : memVal8 s10 1000 % p25519 = feAdd (memVal8 s6 1000) (memVal8 s6 1008) := by
    have hv : memVal8 s10 1000 % p25519 = feAdd (memVal8 s9 1000) (memVal8 s9 1008) := by
      simp only [memVal8_eq_of_mem_eq ht10m] at h10v; exact h10v
    rw [hv, (@memVal8_frame s9 s8 1000 1016 1024 (by decide) (by omega) h9m_other).trans h8D,
      (@memVal8_frame s9 s8 1008 1016 1024 (by decide) (by omega) h9m_other).trans h8C]
  have hEqPcs : (((((((extMaddP1aPcs ++
      fastBlockPcs (decodeRangeTree core1Tree 0x4ac 3)) ++ ([0x4b2#32] ++ feAddPcs)) ++
      [0x4b4#32]) ++ ([0x4b6#32] ++ feSubPcs)) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x4b8 3)) ++ ([0x4be#32] ++ feSubPcs)) ++
      [0x4c0#32]) ++ ([0x4c2#32] ++ feAddPcs) = extMaddP1Pcs := by
    dsimp only [extMaddP1Pcs, extMaddP1aPcs]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hChain :=
    (((((((hP1a.trans hS7a).trans hS7b).trans hS8a).trans hS8b).trans hS9a).trans hS9b).trans
      hS10a).trans hS10b
  have hF_all : s10.f0 = fs.f0 ∧ s10.f1.entries = restF1 ∧ s10.f2.entries = [] ∧ s10.f3 = fs.f3 :=
    by
    have h8f : s8.f0 = fs.f0 ∧ s8.f1.entries = restF1 ∧ s8.f2.entries = [] ∧ s8.f3 = fs.f3 := by
      refine ⟨h8f0.trans (by rw [ht8]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, h7f0,
        f0_with_pc, ht7f.1, h6s.2.2.2.2.2.1]),
        by rw [h8f1, ht8]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, h7f1, f1_with_pc,
          ht7f.2.1, h6s.2.2.2.2.2.2.1],
        by rw [h8f2, ht8]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, h7f2, f2_with_pc,
          ht7f.2.2.1, h6s.2.2.2.2.2.2.2.1],
        h8f3.trans (by rw [ht8]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, h7f3, f3_with_pc,
          ht7f.2.2.2.1, h6s.2.2.2.2.2.2.2.2])⟩
    have h9f : s9.f0 = fs.f0 ∧ s9.f1.entries = restF1 ∧ s9.f2.entries = [] ∧ s9.f3 = fs.f3 := by
      refine ⟨h9f0.trans (by
        rw [f0_with_pc, ht9]
        dsimp only [execOpsPure, execOpPure]; simp only [f0_setR, h8f.1]),
        by rw [h9f1, f1_with_pc, ht9]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR,
          h8f.2.1],
        by rw [h9f2, f2_with_pc, ht9]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR,
          h8f.2.2.1],
        h9f3.trans (by
          rw [f3_with_pc, ht9]
          dsimp only [execOpsPure, execOpPure]; simp only [f3_setR, h8f.2.2.2])⟩
    refine ⟨h10f0.trans (by rw [ht10]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, h9f.1]),
      by rw [h10f1, ht10]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, h9f.2.1],
      by rw [h10f2, ht10]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, h9f.2.2.1],
      h10f3.trans (by rw [ht10]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, h9f.2.2.2])⟩
  refine ⟨s10, hEqPcs ▸ hChain, h10pc,
    h10x2.trans (by rw [ht10]; dsimp only [execFastOp]; simp only [getR_with_pc,
      core1_getR_setR_ite, h9regs.1, reduceCtorEq, ↓reduceIte]),
    ⟨memVal8 s6 1016, memVal8 s6 984, memVal8 s6 1008, memVal8 s6 1000,
     h3A, h4B, h5C, h6D,
     by rw [(@memVal8_frame s10 s9 992 1000 1008 (by decide) (by omega) h10m_other),
            (@memVal8_frame s9 s8 992 1016 1024 (by decide) (by omega) h9m_other),
            (@memVal8_frame s8 s7 992 984 992 (by decide) (by omega) h8m_other)]; exact h7H,
     by rw [(@memVal8_frame s10 s9 984 1000 1008 (by decide) (by omega) h10m_other),
            (@memVal8_frame s9 s8 984 1016 1024 (by decide) (by omega) h9m_other)]; exact h8E,
     by rw [@memVal8_frame s10 s9 1016 1000 1008 (by decide) (by omega) h10m_other]; exact h9F0,
     h10G0⟩,
    core1ImemOk_of_slot (core1ImemOk_of_slot (core1ImemOk_of_slot (core1ImemOk_of_slot h6s.2.1
      (by decide) h7m_other) (by decide) h8m_other) (by decide) h9m_other) (by decide) h10m_other,
    hF_all.1, hF_all.2.1, hF_all.2.2.1, hF_all.2.2.2⟩

private theorem core1_ext_madd_part2 (cid : CoreId) (s10 : FastState)
    (wantT neg : Bool) (retPc loopCnt : BitVec 32)
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (him : Core1ImemOk s10)
    (hpc : s10.pc = 0x000004c4#32)
    (hsp : s10.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hf1 : s10.f1.entries =
      [ BitVec.ofNat 32 (if wantT then 768 else 0)
      , BitVec.ofNat 32 (4 * (if neg then 1000 else 1016))
      , BitVec.ofNat 32 (4 * (if neg then 1016 else 1000))
      , retPc, loopCnt ])
    (hf2 : s10.f2.entries = []) :
    let E := memVal8 s10 984; let H := memVal8 s10 992
    let G0 := memVal8 s10 1000; let F0 := memVal8 s10 1016
    ∃ fs', Core1Pure cid (extMaddP2Pcs wantT) s10 fs' ∧
      fs'.pc = retPc ∧ fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      memVal8 fs' 984 % p25519 = feMul E (if neg then G0 else F0) ∧
      memVal8 fs' 992 % p25519 = feMul H (if neg then F0 else G0) ∧
      memVal8 fs' 1000 % p25519 = feMul F0 G0 ∧
      (wantT = true → memVal8 fs' 1008 % p25519 = feMul E H) ∧
      Core1ImemOk fs' ∧ fs'.f0 = s10.f0 ∧ fs'.f1.entries = [loopCnt] ∧
      fs'.f2.entries = [] ∧ fs'.f3 = s10.f3 := by
  let E := memVal8 s10 984; let H := memVal8 s10 992
  let G0 := memVal8 s10 1000; let F0 := memVal8 s10 1016
  let pFw := if neg then 1000 else 1016
  let pGw := if neg then 1016 else 1000
  have hpF_bounds : 984 ≤ pFw ∧ pFw + 8 ≤ 1024 := by cases neg <;> decide
  have hpG_bounds : 984 ≤ pGw ∧ pGw + 8 ≤ 1024 := by cases neg <;> decide
  -- Pop `want_t` (`0x4c4`) + branch `beqz` (`0x4c6`)
  have ⟨hR1w, hPop1w⟩ := bioFifo_pop_of_cons hf1
  have hPopW := core1_single_op_step cid 14 (by decide) 0x4c4 (.fifoPop .x13 1) 2 s10 rfl hpc rfl
    (by dsimp only [fastOpReady]; rw [getFifo_1, hR1w])
  obtain ⟨u0, hu0⟩ : ∃ x, x = execFastOp cid {} (.fifoPop .x13 1) 2 s10 := ⟨_, rfl⟩
  replace hPopW := hPopW.castPost' (by rw [← hu0])
  have hu0p : u0.pc = 0x4c6#32 ∧ u0.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      u0.getR .x13 = BitVec.ofNat 32 (if wantT then 768 else 0) ∧ u0.mem = s10.mem ∧
      u0.f0 = s10.f0 ∧ u0.f1.entries = [BitVec.ofNat 32 (4 * pFw), BitVec.ofNat 32 (4 * pGw), retPc,
        loopCnt] ∧
      u0.f2.entries = [] ∧ u0.f3 = s10.f3 := by
    rw [hu0]; dsimp only [execFastOp]
    refine ⟨by rw [hpc]; decide,
      by rw [getR_with_pc, getR_setR_ne _ .x13 .x2 _ (by decide), getR_setFifo, hsp],
      by rw [getR_with_pc, getR_setR_same _ .x13 _ (by decide), getFifo_1, hPop1w],
      by rw [mem_with_pc, mem_setR, mem_setFifo],
      by rw [f0_with_pc, f0_setR, f0_setFifo_1],
      by rw [f1_with_pc, f1_setR, f1_setFifo_1, getFifo_1, hPop1w],
      by rw [f2_with_pc, f2_setR, f2_setFifo_1, hf2],
      by rw [f3_with_pc, f3_setR, f3_setFifo_1]⟩
  have hBrW :=
    core1_single_op_step cid 15 (by decide) 0x4c6 (.beq .x13 .x0 0xa#32) 2 u0 rfl hu0p.1 rfl trivial
  -- Optional `T3 = E * H` -> produces state `u1` at `0x4d0`
  have ⟨u1, hMid, hu1pc, hu1x2, hu1E, hu1H, hu1G0, hu1F0, hu1T3, hu1im, hu1f0, hu1f1, hu1f2,
    hu1f3⟩ :
      ∃ u1, Core1Pure cid ([0x4c4#32, 0x4c6#32] ++
        (if wantT then fastBlockPcs (decodeRangeTree core1Tree 0x4c8 3) ++ [0x4ce#32] ++
          feMulPcs else [])) s10 u1 ∧
      u1.pc = 0x4d0#32 ∧ u1.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      memVal8 u1 984 = E ∧ memVal8 u1 992 = H ∧ memVal8 u1 1000 = G0 ∧ memVal8 u1 1016 = F0 ∧
      (wantT = true → memVal8 u1 1008 % p25519 = feMul E H) ∧
      Core1ImemOk u1 ∧ u1.f0 = s10.f0 ∧
      u1.f1.entries = [BitVec.ofNat 32 (4 * pFw), BitVec.ofNat 32 (4 * pGw), retPc, loopCnt] ∧
      u1.f2.entries = [] ∧ u1.f3 = s10.f3 := by
    cases wantT
    · simp only [Bool.false_eq_true, ↓reduceIte] at hu0p ⊢
      have hBrEq : execFastOp cid {} (.beq .x13 .x0 0xa#32) 2 u0 = { u0 with pc := 0x4d0#32 } := by
        dsimp only [execFastOp]; rw [hu0p.1, hu0p.2.2.1, core1_getR_x0]; cases u0; rfl
      refine ⟨{ u0 with pc := 0x4d0#32 }, by simpa using hPopW.trans (hBrW.castPost' hBrEq), rfl,
        by rw [getR_with_pc, hu0p.2.1],
        by simp only [memVal8, memSlice8, hu0p.2.2.2.1, E],
        by simp only [memVal8, memSlice8, hu0p.2.2.2.1, H],
        by simp only [memVal8, memSlice8, hu0p.2.2.2.1, G0],
        by simp only [memVal8, memSlice8, hu0p.2.2.2.1, F0],
        (fun h => by cases h),
        by intro w hw; rw [mem_with_pc, hu0p.2.2.2.1]; exact him w hw,
        by rw [f0_with_pc, hu0p.2.2.2.2.1], by rw [f1_with_pc, hu0p.2.2.2.2.2.1],
        by rw [f2_with_pc, hu0p.2.2.2.2.2.2.1], by rw [f3_with_pc, hu0p.2.2.2.2.2.2.2]⟩
    · simp only [↓reduceIte] at hu0p ⊢
      have hBrEq : execFastOp cid {} (.beq .x13 .x0 0xa#32) 2 u0 = { u0 with pc := 0x4c8#32 } := by
        dsimp only [execFastOp]; rw [hu0p.1, hu0p.2.2.1, core1_getR_x0]; cases u0; rfl
      have hBr' := hBrW.castPost' hBrEq
      have hC9 := cert_ed_blk 9 (by decide) _ _ _ _ rfl
      have hTa :=
        Core1Pure.of_straight cid _ 0x4c8 0x4ce _
          { u0 with pc := 0x4c8#32 } hC9.1 hC9.2.1 hC9.2.2 rfl
        (by simp [opsReady, fastOpReady])
      obtain ⟨u0a, hu0a⟩ : ∃ x,
        x = execOpsPure [.addi .x10 .x2 0x60#32, .add .x11 .x0 .x2, .addi .x12 .x2 0x20#32] u0 :=
        ⟨_, rfl⟩
      replace hTa := hTa.castPost' (by rw [execOpsPure_with_pc, ← hu0a])
      have ⟨u1, hTb, hu1pc, hu1v, hu1fm, hu1x2, _, hu1f0, hu1f1, hu1f2, hu1f3⟩ :=
        ed_call_fe_mul cid 16 (by decide) 0x4ce 0xfffffc1e#32 0x4d0#32
          { u0a with pc := 0x4ce#32 } 1008 984 992
          rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) rfl
          (by
            rw [getR_with_pc, hu0a]
            dsimp only [execOpsPure,
              execOpPure]; simp only [core1_getR_setR_ite, hu0p.2.1, reduceCtorEq, ↓reduceIte])
          (by
            rw [getR_with_pc, hu0a]
            dsimp only [execOpsPure,
              execOpPure]; simp only [core1_getR_setR_ite, hu0p.2.1, reduceCtorEq, ↓reduceIte,
            bv32_sp984_32, bv32_sp984_96])
          (by
            rw [getR_with_pc, hu0a]
            dsimp only [execOpsPure,
              execOpPure]; simp only [core1_getR_setR_ite, core1_getR_x0, hu0p.2.1, reduceCtorEq,
            ↓reduceIte, BitVec.zero_add])
          (by
            rw [getR_with_pc, hu0a]
            dsimp only [execOpsPure,
              execOpPure]; simp only [core1_getR_setR_ite, hu0p.2.1, reduceCtorEq, ↓reduceIte,
            bv32_sp984_32, bv32_sp984_96])
          (by rw [f2_with_pc, hu0a]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR,
            hu0p.2.2.2.2.2.2.1])
      have hu0am : u0a.mem = s10.mem := by
        rw [hu0a]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR, hu0p.2.2.2.1]
      have hu1m_other : ∀ a : BitVec 10,
        (a.toNat < 972 ∨ 984 ≤ a.toNat) → (a.toNat < 1008 ∨
        1016 ≤ a.toNat) → u1.mem a = s10.mem a :=
        fun a h1 h2 => (hu1fm a h1 h2).trans (by rw [mem_with_pc, hu0am])
      have hEqT : (([0x4c4#32] ++ [0x4c6#32]) ++
        fastBlockPcs (decodeRangeTree core1Tree 0x4c8 3)) ++
          ([0x4ce#32] ++ feMulPcs) =
          [0x4c4#32,
            0x4c6#32] ++
            (fastBlockPcs (decodeRangeTree core1Tree 0x4c8 3) ++ [0x4ce#32] ++ feMulPcs) := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine ⟨u1, hEqT ▸ (((hPopW.trans hBr').trans hTa).trans hTb), hu1pc, hu1x2,
        memVal8_keep_mul (by decide) (by omega) (by omega) hu1m_other,
        memVal8_keep_mul (by decide) (by omega) (by omega) hu1m_other,
        memVal8_keep_mul (by decide) (by omega) (by omega) hu1m_other,
        memVal8_keep_mul (by decide) (by omega) (by omega) hu1m_other,
        fun _ => by simp only [memVal8_with_pc, memVal8_eq_of_mem_eq hu0am] at hu1v; exact hu1v,
        core1ImemOk_of_mul him (by decide) hu1m_other,
        hu1f0.trans (by
          rw [f0_with_pc, hu0a]
          dsimp only [execOpsPure, execOpPure]; simp only [f0_setR, hu0p.2.2.2.2.1]),
        by rw [hu1f1, f1_with_pc, hu0a]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR,
          hu0p.2.2.2.2.2.1],
        hu1f2,
        hu1f3.trans (by
          rw [f3_with_pc, hu0a]
          dsimp only [execOpsPure, execOpPure]; simp only [f3_setR, hu0p.2.2.2.2.2.2.2])⟩
  -- Step X3 (`0x4d0..0x4d6`): X3 (984) = E * pFw
  have hC10 := cert_ed_blk 10 (by decide) _ _ _ _ rfl
  have ⟨hR1f, hPop1f⟩ := bioFifo_pop_of_cons hu1f1
  have hXa := Core1Pure.of_straight cid _ 0x4d0 0x4d4 _ u1 hC10.1 hC10.2.1 hC10.2.2 hu1pc
    (by dsimp only [opsReady, execOpPure, fastOpReady]; rw [getFifo_1, f1_setR,
      hR1f]; exact ⟨trivial, rfl, trivial⟩)
  obtain ⟨v1, hv1⟩ : ∃ x, x = execOpsPure [.add .x10 .x0 .x2, .fifoPop .x12 1] u1 := ⟨_, rfl⟩
  replace hXa := hXa.castPost' (by rw [← hv1])
  have ⟨u2, hXb, hu2pc, hu2v, hu2fm, hu2x2, _, hu2f0, hu2f1, hu2f2, hu2f3⟩ :=
    ed_call_fe_mul_ip cid 17 (by decide) 0x4d4 0xfffffc16#32 0x4d6#32
      { v1 with pc := 0x4d4#32 } 984 pFw
      rfl (by decide) (by decide) (by decide) (by decide)
        (by decide) hpF_bounds.2 (Or.inl hpF_bounds.1) rfl
      (by rw [getR_with_pc, hv1]; dsimp only [execOpsPure, execOpPure]; simp only [getR_setFifo,
        core1_getR_setR_ite, hu1x2, reduceCtorEq, ↓reduceIte])
      (by rw [getR_with_pc, hv1]; dsimp only [execOpsPure, execOpPure]; simp only [getR_setFifo,
        core1_getR_setR_ite, core1_getR_x0, hu1x2, reduceCtorEq, ↓reduceIte, BitVec.zero_add])
      (by
        rw [getR_with_pc, hv1]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, getFifo_1, f1_setR, hPop1f, reduceCtorEq,
        ↓reduceIte])
      (by rw [f2_with_pc, hv1]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setFifo_1,
        f2_setR, hu1f2])
  have hv1mf : v1.mem = u1.mem ∧ v1.f0 = s10.f0 ∧ v1.f1.entries = [BitVec.ofNat 32 (4 * pGw), retPc,
    loopCnt] ∧ v1.f3 = s10.f3 := by
    rw [hv1]; dsimp only [execOpsPure, execOpPure]
    simp only [mem_setR, mem_setFifo, f0_setR, f0_setFifo_1, f1_setR, f1_setFifo_1, f3_setR,
      f3_setFifo_1,
      getFifo_1, hPop1f, hu1f0, hu1f3, and_self]
  have hu2m_other : ∀ a : BitVec 10,
    (a.toNat < 972 ∨ 984 ≤ a.toNat) → (a.toNat < 984 ∨ 992 ≤ a.toNat) → u2.mem a = u1.mem a :=
    fun a h1 h2 => (hu2fm a h1 h2).trans (by rw [mem_with_pc, hv1mf.1])
  have hu2X3 : memVal8 u2 984 % p25519 = feMul E (if neg then G0 else F0) := by
    have hv : memVal8 u2 984 % p25519 = feMul (memVal8 u1 984) (memVal8 u1 pFw) := by
      simp only [memVal8_with_pc, memVal8_eq_of_mem_eq hv1mf.1] at hu2v; exact hu2v
    rw [hv, hu1E]; cases neg <;> simp only [pFw, Bool.false_eq_true, ↓reduceIte, hu1F0, hu1G0]
  -- Step Y3 (`0x4d6..0x4dc`): Y3 (992) = H * pGw
  have hC11 := cert_ed_blk 11 (by decide) _ _ _ _ rfl
  have hu2f1' : u2.f1.entries = [BitVec.ofNat 32 (4 * pGw), retPc, loopCnt] := by
    rw [hu2f1, f1_with_pc, hv1mf.2.2.1]
  have ⟨hR1g, hPop1g⟩ := bioFifo_pop_of_cons hu2f1'
  have hYa := Core1Pure.of_straight cid _ 0x4d6 0x4da _ u2 hC11.1 hC11.2.1 hC11.2.2 hu2pc
    (by dsimp only [opsReady, execOpPure, fastOpReady]; rw [getFifo_1, f1_setR,
      hR1g]; exact ⟨trivial, rfl, trivial⟩)
  obtain ⟨v2, hv2⟩ : ∃ x, x = execOpsPure [.addi .x10 .x2 0x20#32, .fifoPop .x12 1] u2 := ⟨_, rfl⟩
  replace hYa := hYa.castPost' (by rw [← hv2])
  have ⟨u3, hYb, hu3pc, hu3v, hu3fm, hu3x2, _, hu3f0, hu3f1, hu3f2, hu3f3⟩ :=
    ed_call_fe_mul_ip cid 18 (by decide) 0x4da 0xfffffc10#32 0x4dc#32
      { v2 with pc := 0x4da#32 } 992 pGw
      rfl (by decide) (by decide) (by decide) (by decide)
        (by decide) hpG_bounds.2 (Or.inl hpG_bounds.1) rfl
      (by rw [getR_with_pc, hv2]; dsimp only [execOpsPure, execOpPure]; simp only [getR_setFifo,
        core1_getR_setR_ite, hu2x2, reduceCtorEq, ↓reduceIte])
      (by rw [getR_with_pc, hv2]; dsimp only [execOpsPure, execOpPure]; simp only [getR_setFifo,
        core1_getR_setR_ite, hu2x2, reduceCtorEq, ↓reduceIte, bv32_sp984_32])
      (by
        rw [getR_with_pc, hv2]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, getFifo_1, f1_setR, hPop1g, reduceCtorEq,
        ↓reduceIte])
      (by rw [f2_with_pc, hv2]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setFifo_1,
        f2_setR, hu2f2])
  have hv2mf : v2.mem = u2.mem ∧ v2.f0 = s10.f0 ∧ v2.f1.entries = [retPc,
    loopCnt] ∧ v2.f3 = s10.f3 := by
    rw [hv2]; dsimp only [execOpsPure, execOpPure]
    simp only [mem_setR, mem_setFifo, f0_setR, f0_setFifo_1, f1_setR, f1_setFifo_1, f3_setR,
      f3_setFifo_1,
      getFifo_1, hPop1g, hu2f0, hv1mf.2.1, hu2f3, hv1mf.2.2.2, and_self]
  have hu3m_other : ∀ a : BitVec 10,
    (a.toNat < 972 ∨ 984 ≤ a.toNat) → (a.toNat < 992 ∨ 1000 ≤ a.toNat) → u3.mem a = u2.mem a :=
    fun a h1 h2 => (hu3fm a h1 h2).trans (by rw [mem_with_pc, hv2mf.1])
  have hu3Y3 : memVal8 u3 992 % p25519 = feMul H (if neg then F0 else G0) := by
    have hv : memVal8 u3 992 % p25519 = feMul (memVal8 u2 992) (memVal8 u2 pGw) := by
      simp only [memVal8_with_pc, memVal8_eq_of_mem_eq hv2mf.1] at hu3v; exact hu3v
    have h2H : memVal8 u2 992 = H :=
      (memVal8_keep_mul (by decide) (by omega) (by omega) hu2m_other).trans hu1H
    have h2G : memVal8 u2 1000 = G0 :=
      (memVal8_keep_mul (by decide) (by omega) (by omega) hu2m_other).trans hu1G0
    have h2F : memVal8 u2 1016 = F0 :=
      (memVal8_keep_mul (by decide) (by omega) (by omega) hu2m_other).trans hu1F0
    rw [hv, h2H]; cases neg <;> simp only [pGw, Bool.false_eq_true, ↓reduceIte, h2F, h2G]
  -- Step Z3 (`0x4dc..0x4e4`): Z3 (1000) = F0 (1016) * G0 (1000)
  have hC12 := cert_ed_blk 12 (by decide) _ _ _ _ rfl
  have hZa :=
    Core1Pure.of_straight cid _ 0x4dc 0x4e2 _ u3 hC12.1 hC12.2.1 hC12.2.2 hu3pc (by simp [opsReady,
    fastOpReady])
  obtain ⟨v3, hv3⟩ : ∃ x,
    x = execOpsPure [.addi .x10 .x2 0x40#32, .addi .x11 .x2 0x80#32, .add .x12 .x0 .x10] u3 :=
    ⟨_, rfl⟩
  replace hZa := hZa.castPost' (by rw [← hv3])
  have ⟨u4, hZb, hu4pc, hu4v, hu4fm, hu4x2, _, hu4f0, hu4f1, hu4f2, hu4f3⟩ :=
    ed_call_fe_mul cid 19 (by decide) 0x4e2 0xfffffc0a#32 0x4e4#32
      { v3 with pc := 0x4e2#32 } 1000 1016 1000
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) rfl
      (by
        rw [getR_with_pc, hv3]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, hu3x2, reduceCtorEq, ↓reduceIte])
      (by
        rw [getR_with_pc, hv3]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, hu3x2, reduceCtorEq, ↓reduceIte, bv32_sp984_64,
        bv32_sp984_128])
      (by
        rw [getR_with_pc, hv3]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, hu3x2, reduceCtorEq, ↓reduceIte, bv32_sp984_64,
        bv32_sp984_128])
      (by
        rw [getR_with_pc, hv3]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, core1_getR_x0, hu3x2, reduceCtorEq, ↓reduceIte,
        BitVec.zero_add, bv32_sp984_64, bv32_sp984_128])
      (by rw [f2_with_pc, hv3]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR, hu3f2])
  have hv3mf : v3.mem = u3.mem ∧ v3.f0 = s10.f0 ∧ v3.f1.entries = [retPc,
    loopCnt] ∧ v3.f3 = s10.f3 := by
    rw [hv3]; dsimp only [execOpsPure, execOpPure]
    simp only [mem_setR, f0_setR, f1_setR, f3_setR, hu3f0, hv2mf.2.1,
      hu3f1, hv2mf.2.2.1, hu3f3, hv2mf.2.2.2, and_self]
  have hu4m_other : ∀ a : BitVec 10,
    (a.toNat < 972 ∨ 984 ≤ a.toNat) → (a.toNat < 1000 ∨ 1008 ≤ a.toNat) → u4.mem a = u3.mem a :=
    fun a h1 h2 => (hu4fm a h1 h2).trans (by rw [mem_with_pc, hv3mf.1])
  have hu4Z3 : memVal8 u4 1000 % p25519 = feMul F0 G0 := by
    have hv : memVal8 u4 1000 % p25519 = feMul (memVal8 u3 1016) (memVal8 u3 1000) := by
      simp only [memVal8_with_pc, memVal8_eq_of_mem_eq hv3mf.1] at hu4v; exact hu4v
    rw [hv, (memVal8_keep_mul (by decide) (by omega) (by omega) hu3m_other).trans
        ((memVal8_keep_mul (by decide) (by omega) (by omega) hu2m_other).trans hu1F0),
      (memVal8_keep_mul (by decide) (by omega) (by omega) hu3m_other).trans
        ((memVal8_keep_mul (by decide) (by omega) (by omega) hu2m_other).trans hu1G0)]
  -- Pop `ra` (`0x4e4`) + `ret` (`0x4e6`)
  have hu4f1' : u4.f1.entries = [retPc, loopCnt] := by rw [hu4f1, f1_with_pc, hv3mf.2.2.1]
  have ⟨hR1r, hPop1r⟩ := bioFifo_pop_of_cons hu4f1'
  have hPopRa := core1_single_op_step cid 20 (by decide) 0x4e4 (.fifoPop .x1 1) 2 u4 rfl hu4pc rfl
    (by dsimp only [fastOpReady]; rw [getFifo_1, hR1r])
  obtain ⟨u5, hu5⟩ : ∃ x, x = execFastOp cid {} (.fifoPop .x1 1) 2 u4 := ⟨_, rfl⟩
  replace hPopRa := hPopRa.castPost' (by rw [← hu5])
  have hu5p : u5.pc = 0x4e6#32 ∧ u5.getR .x1 = retPc ∧ u5.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      u5.mem = u4.mem ∧ u5.f0 = s10.f0 ∧ u5.f1.entries = [loopCnt] ∧ u5.f2.entries = [] ∧
        u5.f3 = s10.f3 := by
    rw [hu5]; dsimp only [execFastOp]
    refine ⟨by rw [hu4pc]; decide,
      by rw [getR_with_pc, getR_setR_same _ .x1 _ (by decide), getFifo_1, hPop1r],
      by rw [getR_with_pc, getR_setR_ne _ .x1 .x2 _ (by decide), getR_setFifo, hu4x2],
      by rw [mem_with_pc, mem_setR, mem_setFifo],
      by rw [f0_with_pc, f0_setR, f0_setFifo_1, hu4f0, f0_with_pc, hv3mf.2.1],
      by rw [f1_with_pc, f1_setR, f1_setFifo_1, getFifo_1, hPop1r],
      by rw [f2_with_pc, f2_setR, f2_setFifo_1, hu4f2],
      by rw [f3_with_pc, f3_setR, f3_setFifo_1, hu4f3, f3_with_pc, hv3mf.2.2.2]⟩
  have hRet :=
    core1_single_op_step cid 21 (by decide) 0x4e6 (.jalr .x0 .x1 0#32) 2 u5 rfl hu5p.1 rfl trivial
  have hRetEq : execFastOp cid {} (.jalr .x0 .x1 0#32) 2 u5 = { u5 with pc := retPc } := by
    dsimp only [execFastOp]; rw [hu5p.2.1, BitVec.add_zero, hretAl]; cases u5; rfl
  replace hRet := hRet.castPost' hRetEq
  have hEqP2 : (((((((([0x4c4#32, 0x4c6#32] ++
      (if wantT then fastBlockPcs (decodeRangeTree core1Tree 0x4c8 3) ++ [0x4ce#32] ++
        feMulPcs else [])) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x4d0 2)) ++ ([0x4d4#32] ++ feMulIpPcs)) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x4d6 2)) ++ ([0x4da#32] ++ feMulIpPcs)) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x4dc 3)) ++ ([0x4e2#32] ++ feMulPcs)) ++
      [0x4e4#32]) ++ [0x4e6#32] = extMaddP2Pcs wantT := by
    dsimp only [extMaddP2Pcs]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨{ u5 with pc := retPc },
    hEqP2 ▸
      ((((((((hMid.trans hXa).trans hXb).trans hYa).trans hYb).trans hZa).trans hZb).trans
      hPopRa).trans hRet),
    rfl, by rw [getR_with_pc, hu5p.2.2.1],
    by
      have hm : memVal8 { u5 with pc := retPc } 984 = memVal8 u4 984 := by
        simp only [memVal8, memSlice8, hu5p.2.2.2.1]
      rw [hm, memVal8_keep_mul (by decide) (by omega) (by omega) hu4m_other,
          memVal8_keep_mul (by decide) (by omega) (by omega) hu3m_other]; exact hu2X3,
    by
      have hm : memVal8 { u5 with pc := retPc } 992 = memVal8 u4 992 := by
        simp only [memVal8, memSlice8, hu5p.2.2.2.1]
      rw [hm, memVal8_keep_mul (by decide) (by omega) (by omega) hu4m_other]; exact hu3Y3,
    by
      have hm : memVal8 { u5 with pc := retPc } 1000 = memVal8 u4 1000 := by
        simp only [memVal8, memSlice8, hu5p.2.2.2.1]
      rw [hm]; exact hu4Z3,
    fun hw => by
      have hm : memVal8 { u5 with pc := retPc } 1008 = memVal8 u4 1008 := by
        simp only [memVal8, memSlice8, hu5p.2.2.2.1]
      rw [hm, memVal8_keep_mul (by decide) (by omega) (by omega) hu4m_other,
          memVal8_keep_mul (by decide) (by omega) (by omega) hu3m_other,
          memVal8_keep_mul (by decide) (by omega) (by omega) hu2m_other]
      exact hu1T3 hw,
    by intro w hw; rw [mem_with_pc, hu5p.2.2.2.1]
       exact core1ImemOk_of_mul
         (core1ImemOk_of_mul (core1ImemOk_of_mul hu1im (by decide) hu2m_other)
         (by decide) hu3m_other) (by decide) hu4m_other w hw,
    by rw [f0_with_pc, hu5p.2.2.2.2.1],
    by rw [f1_with_pc, hu5p.2.2.2.2.2.1],
    by rw [f2_with_pc, hu5p.2.2.2.2.2.2.1],
    by rw [f3_with_pc, hu5p.2.2.2.2.2.2.2]⟩

/-- **Complete `ext_madd` Specification (`0x43a..0x4e6`):**
Pops 4 bits from FIFO0 via `pop_comb_bits`, selects signed Niels entry `combStepScalar c d`,
adds it to the extended point `P` in `sp[0..127]` (`984..1015`), and returns a valid extended
point `P'` equivalent to `edPointAdd P (edZMul (combStepScalar c d) edPointBase)` (storing `T'`
when `c = 1`, and keeping `(X', Y', Z')` matching `P'` when `c = 0`). -/
theorem core1_ext_madd_spec (cid : CoreId) (fs : FastState)
    (c : Fin 2) (w3 w2 w1 w0 : BitVec 32) (tail : List (BitVec 32))
    (loopCnt retPc : BitVec 32) (htail : tail.length ≤ 4)
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (him : Core1ImemOk fs)
    (hpc : fs.pc = 0x0000043a#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (c.val * 768))
    (hra : fs.getR .x1 = retPc)
    (hf0 : fs.f0.entries = w3 :: w2 :: w1 :: w0 :: tail)
    (hf1 : fs.f1.entries = [loopCnt])
    (hf2 : fs.f2.entries = [])
    (hPV : (ExtPoint.mk (memVal8 fs 984 % p25519) (memVal8 fs 992 % p25519)
      (memVal8 fs 1000 % p25519) (memVal8 fs 1008 % p25519)).Valid) :
    let d := (w3.toNat / 2 ^ 31) * 8 + (w2.toNat / 2 ^ 31) * 4 +
             (w1.toNat / 2 ^ 31) * 2 + (w0.toNat / 2 ^ 31)
    let P := ExtPoint.mk (memVal8 fs 984 % p25519) (memVal8 fs 992 % p25519)
               (memVal8 fs 1000 % p25519) (memVal8 fs 1008 % p25519)
    ∃ fs' : FastState, ∃ T' : Nat, Core1Pure cid (extMaddPcs (c.val == 1)) fs fs' ∧
      fs'.pc = retPc ∧ fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      (c.val = 1 → T' = memVal8 fs' 1008 % p25519) ∧
      (ExtPoint.mk (memVal8 fs' 984 % p25519) (memVal8 fs' 992 % p25519)
        (memVal8 fs' 1000 % p25519) T').Valid ∧
      (ExtPoint.mk (memVal8 fs' 984 % p25519) (memVal8 fs' 992 % p25519)
        (memVal8 fs' 1000 % p25519) T').Equiv
        (edPointAdd P (edZMul (combStepScalar c d) edPointBase)) ∧
      Core1ImemOk fs' ∧
      fs'.f0.entries = tail ++ [w3 <<< 1, w2 <<< 1, w1 <<< 1, w0 <<< 1] ∧
      fs'.f1.entries = [loopCnt] ∧ fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  let d := (w3.toNat / 2 ^ 31) * 8 + (w2.toNat / 2 ^ 31) * 4 +
           (w1.toNat / 2 ^ 31) * 2 + (w0.toNat / 2 ^ 31)
  let negB : Bool := d < 8
  let idx : Fin 8 := ⟨(if negB then 7 - d else d - 8) % 8, Nat.mod_lt _ (by decide)⟩
  let baseW := 582 + c.val * 192 + idx.val * 8
  let pAw := baseW + (if negB then 64 else 0)
  let pBw := baseW + (if negB then 0 else 64)
  let pCw := baseW + 128
  have hCw : c.val = 0 ∨ c.val = 1 := by have := c.isLt; omega
  have hpb : pAw + 8 ≤ 966 ∧ pBw + 8 ≤ 966 ∧ pCw + 8 ≤ 966 := by
    have hi := idx.isLt; dsimp only [pAw, pBw, pCw, baseW]
    rcases hCw with hc | hc <;> cases negB <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] <;>
      omega
  have ⟨s0, hSetup, h0pc, h0sp, h0m, h0f0, h0f1, h0f2, h0f3⟩ :=
    core1_ext_madd_setup cid fs c w3 w2 w1 w0 tail loopCnt retPc htail hpc hsp ha0 hra hf0 hf1
  have h0im : Core1ImemOk s0 := fun w hw => by rw [h0m]; exact him w hw
  have ⟨s1, hP1, h1pc, h1sp, ⟨A, B, C, D, hA, hB, hC, hD, hH, hE, hF0, hG0⟩,
      h1im, h1f0, h1f1, h1f2, h1f3⟩ :=
    core1_ext_madd_part1 cid s0 pAw pBw pCw
      [BitVec.ofNat 32 (c.val * 768),
       BitVec.ofNat 32 (4 * (if negB then 1000 else 1016)),
       BitVec.ofNat 32 (4 * (if negB then 1016 else 1000)), retPc, loopCnt]
      hpb.1 hpb.2.1 hpb.2.2 h0im h0pc h0sp h0f1 (by rw [h0f2, hf2])
  have hWantEq : BitVec.ofNat 32 (c.val * 768) =
    BitVec.ofNat 32 (if (c.val == 1) then 768 else 0) := by
    rcases hCw with h | h <;> simp [h]
  rw [hWantEq] at h1f1
  have ⟨fs', hP2, h2pc, h2sp, hX3, hY3, hZ3, hT3, h2im, h2f0, h2f1, h2f2, h2f3⟩ :=
    core1_ext_madd_part2 cid s1 (c.val == 1) negB retPc loopCnt hretAl h1im h1pc h1sp h1f1 h1f2
  -- Connect rodata reads `memVal8 s0 pAw/pBw/pCw` to `combRodataNiels c idx`
  have hRod := ed25519_1core_comb_rodata_cert c idx
  have hFe0 : memVal8 s0 baseW = combRodataFe c ⟨0, by decide⟩ idx := by
    rw [show baseW = 582 + (c.val * 24 + 0 * 8 + idx.val) * 8 by dsimp only [baseW]; omega]
    exact core1Imem_combFe h0im c ⟨0, by decide⟩ idx
  have hFe1 : memVal8 s0 (baseW + 64) = combRodataFe c ⟨1, by decide⟩ idx := by
    rw [show baseW + 64 = 582 + (c.val * 24 + 1 * 8 + idx.val) * 8 by dsimp only [baseW]; omega]
    exact core1Imem_combFe h0im c ⟨1, by decide⟩ idx
  have hFe2 : memVal8 s0 (baseW + 128) = combRodataFe c ⟨2, by decide⟩ idx := by
    rw [show baseW + 128 = 582 + (c.val * 24 + 2 * 8 + idx.val) * 8 by dsimp only [baseW]; omega]
    exact core1Imem_combFe h0im c ⟨2, by decide⟩ idx
  have hqA : memVal8 s0 pAw = if negB then combRodataFe c ⟨1, by decide⟩ idx else combRodataFe c ⟨0,
    by decide⟩ idx := by
    dsimp only [pAw]
    cases negB <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hFe0, hFe1]
  have hqB : memVal8 s0 pBw = if negB then combRodataFe c ⟨0, by decide⟩ idx else combRodataFe c ⟨1,
    by decide⟩ idx := by
    dsimp only [pBw]
    cases negB <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hFe0, hFe1]
  have ⟨hQV, hQEq⟩ := edCombPoint_valid_equiv c idx
  let Tval := feMul (memVal8 s1 984) (memVal8 s1 992)
  have hMadd :=
    edExtMadd_valid_equiv (P := ExtPoint.mk (memVal8 fs 984 % p25519) (memVal8 fs 992 % p25519)
    (memVal8 fs 1000 % p25519) (memVal8 fs 1008 % p25519)) (Q := edCombPoint c idx)
    hPV hQV hRod.2.2.2.2.1 hRod.2.2.2.2.2.1 hRod.2.2.2.2.2.2 negB
    (A := A) (B := B) (C := C) (D := D) (H := memVal8 s1 992) (E := memVal8 s1 984)
    (F0 := memVal8 s1 1016) (G0 := memVal8 s1 1000)
    (X3 := memVal8 fs' 984) (Y3 := memVal8 fs' 992) (Z3 := memVal8 fs' 1000) (T3 := Tval)
    (by rw [hqA, memVal8_eq_of_mem_eq h0m, memVal8_eq_of_mem_eq h0m] at hA; exact hA)
    (by rw [hqB, memVal8_eq_of_mem_eq h0m, memVal8_eq_of_mem_eq h0m] at hB; exact hB)
    (by rw [hFe2] at hC; simp only [memVal8_eq_of_mem_eq h0m] at hC; exact hC)
    (by simp only [memVal8_eq_of_mem_eq h0m] at hD; exact hD)
    hH hE hF0 hG0 hX3 hY3 hZ3 (Nat.mod_eq_of_lt (Nat.mod_lt _ p25519_pos))
  have hQ'Eq : (if negB then Boot0.edPointNeg (edCombPoint c idx) else edCombPoint c idx).Equiv
      (edZMul (combStepScalar c d) edPointBase) := by
    dsimp only [combStepScalar]
    by_cases hlt : d < 8
    · have hnb : negB = true := decide_eq_true hlt
      simp only [hnb, hlt, ↓reduceIte]
      have hidx : (⟨(7 - d) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = idx := by
        apply Fin.ext; dsimp only [idx]; rw [hnb]; rfl
      rw [hidx]
      exact Boot0.extPointEquiv_trans
        (Boot0.edPointNeg_valid (Boot0.edZMul_valid edPointBase_valid _))
        (Boot0.edPointNeg_congr hQV (Boot0.edZMul_valid edPointBase_valid _) hQEq)
        (Boot0.extPointEquiv_symm (edZMul_neg_pub edPointBase_valid _))
    · have hnb : negB = false := decide_eq_false hlt
      simp only [hnb, hlt, Bool.false_eq_true, ↓reduceIte]
      have hidx : (⟨(d - 8) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = idx := by
        apply Fin.ext; dsimp only [idx]; rw [hnb]; rfl
      rw [hidx]; exact hQEq
  have hQ'V : (if negB then Boot0.edPointNeg (edCombPoint c idx) else edCombPoint c idx).Valid := by
    cases negB <;> simp only [Bool.false_eq_true, ↓reduceIte]
    exact hQV
    exact Boot0.edPointNeg_valid hQV
  have hFinalEq := Boot0.extPointEquiv_trans (Boot0.edPointAdd_valid hPV hQ'V) hMadd.2
    (Boot0.edPointAdd_congr hPV hPV hQ'V (Boot0.edZMul_valid edPointBase_valid _)
      (Boot0.extPointEquiv_refl _) hQ'Eq)
  have hTmod : Tval % p25519 = Tval := Nat.mod_eq_of_lt (Nat.mod_lt _ p25519_pos)
  have hEqTot : (extMaddSetupPcs ++ extMaddP1Pcs) ++
    extMaddP2Pcs (c.val == 1) = extMaddPcs (c.val == 1) := by
    dsimp only [extMaddPcs, extMaddBodyPcs, extMaddP1Pcs, extMaddP2Pcs]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨fs', Tval, hEqTot ▸ ((hSetup.trans hP1).trans hP2), h2pc, h2sp,
    fun hc1 => by rw [hT3 (by simp [hc1])],
    by have h1 := hMadd.1; rwa [hTmod] at h1,
    by rwa [hTmod] at hFinalEq,
    h2im, by rw [h2f0, h1f0, h0f0], h2f1, h2f2, by rw [h2f3, h1f3, h0f3]⟩

/-! ## 8. `4S + 4M` Point Doubling `core1_ed_dbl_spec` (`0x592..0x5e2`) -/

/-- **Complete `DBL (4S + 4M)` Specification (`0x592..0x5e2`):**
Doubles the extended point `P` stored in `984..1007` (`X, Y, Z`; independent of `T`!), writing
`edPointDouble P` into `984..1015` (`X3, Y3, Z3, T3`). -/
private noncomputable def edDblP1Pcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x592 3) ++ ([0x598#32] ++ feAddPcs) ++
  ([0x59a#32] ++ feSqrPcs) ++ [0x59c#32] ++ ([0x59e#32] ++ feSqrPcs) ++
  [0x5a0#32] ++ ([0x5a2#32] ++ feSqrPcs) ++ [0x5a4#32] ++ ([0x5a6#32] ++ feSqrPcs) ++
  [0x5a8#32] ++ ([0x5aa#32] ++ feDblPcs)

private theorem core1_ed_dbl_part1 (cid : CoreId) (fs : FastState)
    (him : Core1ImemOk fs)
    (hpc : fs.pc = 0x00000592#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hf2 : fs.f2.entries = []) :
    let X0 := memVal8 fs 984; let Y0 := memVal8 fs 992; let Z0 := memVal8 fs 1000
    ∃ s6, Core1Pure cid edDblP1Pcs fs s6 ∧
      s6.pc = 0x000005ac#32 ∧ s6.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      memVal8 s6 1008 % p25519 = feSqr (feAdd (X0 % p25519) (Y0 % p25519)) ∧
      memVal8 s6 984 % p25519 = feSqr (X0 % p25519) ∧
      memVal8 s6 992 % p25519 = feSqr (Y0 % p25519) ∧
      memVal8 s6 1000 % p25519 = feAdd (feSqr (Z0 % p25519)) (feSqr (Z0 % p25519)) ∧
      Core1ImemOk s6 ∧ s6.f0 = fs.f0 ∧ s6.f1 = fs.f1 ∧
      s6.f2.entries = [] ∧ s6.f3 = fs.f3 := by
  let X0 := memVal8 fs 984; let Y0 := memVal8 fs 992; let Z0 := memVal8 fs 1000
  -- 1 (`0x592..0x59a`): T (1008) = X + Y
  have hC13 := cert_ed_blk 13 (by decide) _ _ _ _ rfl
  have h1a :=
    Core1Pure.of_straight cid _ 0x592 0x598 _ fs hC13.1 hC13.2.1 hC13.2.2 hpc (by simp [opsReady,
    fastOpReady])
  obtain ⟨t1, ht1⟩ : ∃ x,
    x = execOpsPure [.addi .x10 .x2 0x60#32, .add .x11 .x0 .x2, .addi .x12 .x2 0x20#32] fs :=
    ⟨_, rfl⟩
  replace h1a := h1a.castPost' (by rw [← ht1])
  have ⟨s1, h1b, h1pc, h1v, h1fm, h1x2, h1x10, _, _, h1f0, h1f1, h1f2, h1f3⟩ :=
    ed_call_fe_add cid 22 (by decide) 0x598 0xfffffa70#32 0x59a#32
      { t1 with pc := 0x598#32 } 1008 984 992
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      (core1_fe_slot_compat _ _ (by omega)) (core1_fe_slot_compat _ _ (by omega)) rfl
      (by
        rw [getR_with_pc, ht1]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, hsp, reduceCtorEq, ↓reduceIte, bv32_sp984_32,
        bv32_sp984_96])
      (by
        rw [getR_with_pc, ht1]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, core1_getR_x0, hsp, reduceCtorEq, ↓reduceIte,
        BitVec.zero_add])
      (by
        rw [getR_with_pc, ht1]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, hsp, reduceCtorEq, ↓reduceIte, bv32_sp984_32,
        bv32_sp984_96])
  have ht1m : t1.mem = fs.mem := by
    rw [ht1]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
  have ht1f : t1.f0 = fs.f0 ∧ t1.f1 = fs.f1 ∧ t1.f2 = fs.f2 ∧ t1.f3 = fs.f3 ∧
    t1.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [ht1]
    dsimp only [execOpsPure, execOpPure]
    simp only [f0_setR, f1_setR, f2_setR, f3_setR, core1_getR_setR_ite, hsp, reduceCtorEq,
      ↓reduceIte, and_self]
  have h1m : ∀ a : BitVec 10, a.toNat < 1008 ∨ 1016 ≤ a.toNat → s1.mem a = fs.mem a :=
    fun a ha => (h1fm a ha).trans (by rw [mem_with_pc, ht1m])
  have h1s : s1.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ s1.getR .x10 = BitVec.ofNat 32 (4 * 1008) ∧
      memVal8 s1 1008 % p25519 = feAdd (X0 % p25519) (Y0 % p25519) ∧
      memVal8 s1 984 = X0 ∧ memVal8 s1 992 = Y0 ∧ memVal8 s1 1000 = Z0 ∧
      Core1ImemOk s1 ∧ s1.f0 = fs.f0 ∧ s1.f1 = fs.f1 ∧ s1.f2.entries = [] ∧ s1.f3 = fs.f3 :=
    ⟨h1x2.trans (by rw [getR_with_pc, ht1f.2.2.2.2]),
     h1x10.trans (by
       rw [getR_with_pc, ht1]
       dsimp only [execOpsPure,
         execOpPure]; simp only [core1_getR_setR_ite, hsp, reduceCtorEq, ↓reduceIte, bv32_sp984_32,
       bv32_sp984_96]),
     by rw [feAdd_mod_eq]; simp only [memVal8_with_pc, memVal8_eq_of_mem_eq ht1m] at h1v; exact h1v,
     @memVal8_frame s1 fs 984 1008 1016 (by decide) (by omega) h1m,
     @memVal8_frame s1 fs 992 1008 1016 (by decide) (by omega) h1m,
     @memVal8_frame s1 fs 1000 1008 1016 (by decide) (by omega) h1m,
     core1ImemOk_of_slot him (by decide) h1m,
     h1f0.trans ht1f.1, h1f1.trans ht1f.2.1, by rw [h1f2, f2_with_pc, ht1f.2.2.1, hf2],
       h1f3.trans ht1f.2.2.2.1⟩
  -- 2 (`0x59a..0x59c`): S -> T (1008) = (X + Y)^2
  have ⟨s2, h2, h2pc, h2v, h2fm, h2x2, _, h2f0, h2f1, h2f2, h2f3⟩ :=
    ed_call_fe_sqr cid 23 (by decide) 0x59a 0xfffffb4e#32 0x59c#32 s1 1008
      rfl (by decide) (by decide) (by decide) (by decide)
        (by decide) h1pc h1s.1 h1s.2.1 h1s.2.2.2.2.2.2.2.2.2.1
  have h2S : memVal8 s2 1008 % p25519 = feSqr (feAdd (X0 % p25519) (Y0 % p25519)) := by
    rw [h2v, ← feSqr_mod_eq, h1s.2.2.1]
  have h2s : Core1ImemOk s2 ∧ memVal8 s2 984 = X0 ∧ memVal8 s2 992 = Y0 ∧ memVal8 s2 1000 = Z0 :=
    ⟨core1ImemOk_of_mul h1s.2.2.2.2.2.2.1 (by decide) h2fm,
     (memVal8_keep_mul (by decide) (by omega) (by omega) h2fm).trans h1s.2.2.2.1,
     (memVal8_keep_mul (by decide) (by omega) (by omega) h2fm).trans h1s.2.2.2.2.1,
     (memVal8_keep_mul (by decide) (by omega) (by omega) h2fm).trans h1s.2.2.2.2.2.1⟩
  -- 3 (`0x59c..0x5a0`): A -> X (984) = X0^2
  have h3a :=
    core1_single_op_step cid 24 (by decide) 0x59c (.add .x10 .x0 .x2) 2 s2 rfl h2pc rfl trivial
  obtain ⟨t3, ht3⟩ : ∃ x, x = execFastOp cid {} (.add .x10 .x0 .x2) 2 s2 := ⟨_, rfl⟩
  replace h3a := h3a.castPost' (by rw [← ht3])
  have ⟨s3, h3b, h3pc, h3v, h3fm, h3x2, _, h3f0, h3f1, h3f2, h3f3⟩ :=
    ed_call_fe_sqr cid 25 (by decide) 0x59e 0xfffffb4a#32 0x5a0#32 t3 984
      rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [ht3]; dsimp only [execFastOp]; rw [h2pc]; rfl)
      (by rw [ht3]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite, h2x2,
        reduceCtorEq, ↓reduceIte])
      (by rw [ht3]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite,
        core1_getR_x0, h2x2, reduceCtorEq, ↓reduceIte, BitVec.zero_add])
      (by rw [ht3]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, h2f2])
  have ht3m : t3.mem = s2.mem := by rw [ht3]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have h3m : ∀ a : BitVec 10,
    (a.toNat < 972 ∨ 984 ≤ a.toNat) → (a.toNat < 984 ∨ 992 ≤ a.toNat) → s3.mem a = s2.mem a :=
    fun a h1 h2 => (h3fm a h1 h2).trans (congrFun ht3m a)
  have h3A : memVal8 s3 984 % p25519 = feSqr (X0 % p25519) := by
    rw [feSqr_mod_eq]; simp only [memVal8_eq_of_mem_eq ht3m, h2s.2.1] at h3v; exact h3v
  -- 4 (`0x5a0..0x5a4`): B -> Y (992) = Y0^2
  have h4a :=
    core1_single_op_step cid 26 (by decide) 0x5a0 (.addi .x10 .x2 0x20#32) 2 s3 rfl h3pc rfl trivial
  obtain ⟨t4, ht4⟩ : ∃ x, x = execFastOp cid {} (.addi .x10 .x2 0x20#32) 2 s3 := ⟨_, rfl⟩
  replace h4a := h4a.castPost' (by rw [← ht4])
  have ⟨s4, h4b, h4pc, h4v, h4fm, h4x2, _, h4f0, h4f1, h4f2, h4f3⟩ :=
    ed_call_fe_sqr cid 27 (by decide) 0x5a2 0xfffffb46#32 0x5a4#32 t4 992
      rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [ht4]; dsimp only [execFastOp]; rw [h3pc]; rfl)
      (by rw [ht4]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite, h3x2,
        reduceCtorEq, ↓reduceIte])
      (by rw [ht4]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite, h3x2,
        reduceCtorEq, ↓reduceIte, bv32_sp984_32])
      (by rw [ht4]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, h3f2])
  have ht4m : t4.mem = s3.mem := by rw [ht4]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have h4m : ∀ a : BitVec 10,
    (a.toNat < 972 ∨ 984 ≤ a.toNat) → (a.toNat < 992 ∨ 1000 ≤ a.toNat) → s4.mem a = s3.mem a :=
    fun a h1 h2 => (h4fm a h1 h2).trans (congrFun ht4m a)
  have h4B : memVal8 s4 992 % p25519 = feSqr (Y0 % p25519) := by
    rw [feSqr_mod_eq]
    simp only [memVal8_eq_of_mem_eq ht4m,
      (memVal8_keep_mul (by decide) (by omega) (by omega) h3m).trans h2s.2.2.1] at h4v
    exact h4v
  -- 5 (`0x5a4..0x5a8`): Z^2 -> Z (1000)
  have h5a :=
    core1_single_op_step cid 28 (by decide) 0x5a4 (.addi .x10 .x2 0x40#32) 2 s4 rfl h4pc rfl trivial
  obtain ⟨t5, ht5⟩ : ∃ x, x = execFastOp cid {} (.addi .x10 .x2 0x40#32) 2 s4 := ⟨_, rfl⟩
  replace h5a := h5a.castPost' (by rw [← ht5])
  have ⟨s5, h5b, h5pc, h5v, h5fm, h5x2, h5x10, h5f0, h5f1, h5f2, h5f3⟩ :=
    ed_call_fe_sqr cid 29 (by decide) 0x5a6 0xfffffb42#32 0x5a8#32 t5 1000
      rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [ht5]; dsimp only [execFastOp]; rw [h4pc]; rfl)
      (by rw [ht5]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite, h4x2,
        reduceCtorEq, ↓reduceIte])
      (by rw [ht5]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite, h4x2,
        reduceCtorEq, ↓reduceIte, bv32_sp984_64])
      (by rw [ht5]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, h4f2])
  have ht5m : t5.mem = s4.mem := by rw [ht5]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have h5m : ∀ a : BitVec 10,
    (a.toNat < 972 ∨ 984 ≤ a.toNat) → (a.toNat < 1000 ∨ 1008 ≤ a.toNat) → s5.mem a = s4.mem a :=
    fun a h1 h2 => (h5fm a h1 h2).trans (congrFun ht5m a)
  have h5Z2 : memVal8 s5 1000 % p25519 = feSqr (Z0 % p25519) := by
    rw [feSqr_mod_eq]
    simp only [memVal8_eq_of_mem_eq ht5m,
      (memVal8_keep_mul (by decide) (by omega)
      (by omega) h4m).trans ((memVal8_keep_mul (by decide) (by omega)
      (by omega) h3m).trans h2s.2.2.2)] at h5v
    exact h5v
  -- 6 (`0x5a8..0x5ac`): C -> Z (1000) = 2 * Z^2
  have h6a :=
    core1_single_op_step cid 30 (by decide) 0x5a8 (.add .x11 .x0 .x10) 2 s5 rfl h5pc rfl trivial
  obtain ⟨t6, ht6⟩ : ∃ x, x = execFastOp cid {} (.add .x11 .x0 .x10) 2 s5 := ⟨_, rfl⟩
  replace h6a := h6a.castPost' (by rw [← ht6])
  have ⟨s6, h6b, h6pc, h6v, h6fm, h6x2, _, _, h6f0, h6f1, h6f2, h6f3⟩ :=
    ed_call_fe_dbl cid 31 (by decide) 0x5aa 0xfffffa5c#32 0x5ac#32 t6 1000 1000
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (core1_fe_slot_compat _ _ (by omega))
      (by rw [ht6]; dsimp only [execFastOp]; rw [h5pc]; rfl)
      (by rw [ht6]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite, h5x10,
        reduceCtorEq, ↓reduceIte])
      (by rw [ht6]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite,
        core1_getR_x0, h5x10, reduceCtorEq, ↓reduceIte, BitVec.zero_add])
  have ht6m : t6.mem = s5.mem := by rw [ht6]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have h6m : ∀ a : BitVec 10, a.toNat < 1000 ∨ 1008 ≤ a.toNat → s6.mem a = s5.mem a :=
    fun a ha => (h6fm a ha).trans (congrFun ht6m a)
  have h6C : memVal8 s6 1000 % p25519 = feAdd (feSqr (Z0 % p25519)) (feSqr (Z0 % p25519)) := by
    have hv : memVal8 s6 1000 % p25519 = feAdd (memVal8 s5 1000) (memVal8 s5 1000) := by
      simp only [memVal8_eq_of_mem_eq ht6m] at h6v; exact h6v
    rw [hv, ← feAdd_mod_eq, h5Z2]
  have h6x2' : s6.getR .x2 = BitVec.ofNat 32 (4 * 984) :=
    h6x2.trans (by rw [ht6]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite,
      h5x2, reduceCtorEq, ↓reduceIte])
  have h6A : memVal8 s6 984 = memVal8 s3 984 :=
    (@memVal8_frame s6 s5 984 1000 1008 (by decide) (by omega) h6m).trans
      ((memVal8_keep_mul (by decide) (by omega) (by omega) h5m).trans
        (memVal8_keep_mul (by decide) (by omega) (by omega) h4m))
  have h6B : memVal8 s6 992 = memVal8 s4 992 :=
    (@memVal8_frame s6 s5 992 1000 1008 (by decide) (by omega) h6m).trans
      (memVal8_keep_mul (by decide) (by omega) (by omega) h5m)
  have h6S : memVal8 s6 1008 = memVal8 s2 1008 :=
    (@memVal8_frame s6 s5 1008 1000 1008 (by decide) (by omega) h6m).trans
      ((memVal8_keep_mul (by decide) (by omega) (by omega) h5m).trans
        ((memVal8_keep_mul (by decide) (by omega) (by omega) h4m).trans
          (memVal8_keep_mul (by decide) (by omega) (by omega) h3m)))
  have h6im : Core1ImemOk s6 :=
    core1ImemOk_of_slot (core1ImemOk_of_mul (core1ImemOk_of_mul (core1ImemOk_of_mul h2s.1
      (by decide) h3m) (by decide) h4m) (by decide) h5m) (by decide) h6m
  have h6f : s6.f0 = fs.f0 ∧ s6.f1 = fs.f1 ∧ s6.f2.entries = [] ∧ s6.f3 = fs.f3 := by
    refine ⟨h6f0.trans (by
      rw [ht6]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, h5f0, ht5]
      dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, h4f0, ht4]
      dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, h3f0, ht3]
      dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, h2f0, h1s.2.2.2.2.2.2.2.1]),
      h6f1.trans (by
        rw [ht6]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, h5f1, ht5]
        dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, h4f1, ht4]
        dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, h3f1, ht3]
        dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, h2f1, h1s.2.2.2.2.2.2.2.2.1]),
      by rw [h6f2, ht6]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, h5f2],
      h6f3.trans (by
        rw [ht6]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, h5f3, ht5]
        dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, h4f3, ht4]
        dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, h3f3, ht3]
        dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, h2f3, h1s.2.2.2.2.2.2.2.2.2.2])⟩
  have hEq1 : (((((((((fastBlockPcs (decodeRangeTree core1Tree 0x592 3) ++
      ([0x598#32] ++ feAddPcs)) ++ ([0x59a#32] ++ feSqrPcs)) ++ [0x59c#32]) ++
      ([0x59e#32] ++ feSqrPcs)) ++ [0x5a0#32]) ++ ([0x5a2#32] ++ feSqrPcs)) ++
      [0x5a4#32]) ++ ([0x5a6#32] ++ feSqrPcs)) ++ [0x5a8#32]) ++ ([0x5aa#32] ++ feDblPcs) =
      edDblP1Pcs := rfl
  have hCh1 :=
    (((((((((h1a.trans h1b).trans h2).trans h3a).trans h3b).trans h4a).trans h4b).trans
      h5a).trans h5b).trans h6a).trans h6b
  exact ⟨s6, hEq1 ▸ hCh1, h6pc, h6x2',
    by rw [h6S]; exact h2S, by rw [h6A]; exact h3A, by rw [h6B]; exact h4B,
    h6C, h6im, h6f.1, h6f.2.1, h6f.2.2.1, h6f.2.2.2⟩

theorem core1_ed_dbl_spec (cid : CoreId) (fs : FastState) (Tghost : Nat)
    (him : Core1ImemOk fs)
    (hpc : fs.pc = 0x00000592#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hf2 : fs.f2.entries = []) :
    let P := ExtPoint.mk (memVal8 fs 984 % p25519) (memVal8 fs 992 % p25519)
               (memVal8 fs 1000 % p25519) Tghost
    ∃ fs', Core1Pure cid edDblPcs fs fs' ∧
      fs'.pc = 0x000005e2#32 ∧ fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      ExtPoint.mk (memVal8 fs' 984 % p25519) (memVal8 fs' 992 % p25519)
        (memVal8 fs' 1000 % p25519) (memVal8 fs' 1008 % p25519) = edPointDouble P ∧
      Core1ImemOk fs' ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧
      fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  let X0 := memVal8 fs 984; let Y0 := memVal8 fs 992; let Z0 := memVal8 fs 1000
  have ⟨s6, hP1, h6pc, h6x2', h2S, h3A, h4B, h6C, h6im, h6f0, h6f1, h6f2, h6f3⟩ :=
    core1_ed_dbl_part1 cid fs him hpc hsp hf2
  have h6A : memVal8 s6 984 = memVal8 s6 984 := rfl
  have h6B : memVal8 s6 992 = memVal8 s6 992 := rfl
  have h6S : memVal8 s6 1008 = memVal8 s6 1008 := rfl
  have h6f : s6.f0 = fs.f0 ∧ s6.f1 = fs.f1 ∧ s6.f2.entries = [] ∧ s6.f3 = fs.f3 :=
    ⟨h6f0, h6f1, h6f2, h6f3⟩
  -- 7 (`0x5ac..0x5b4`): H' -> buf0 (1016) = A (984) + B (992)
  have hC14 := cert_ed_blk 14 (by decide) _ _ _ _ rfl
  have h7a :=
    Core1Pure.of_straight cid _ 0x5ac 0x5b2 _ s6 hC14.1 hC14.2.1 hC14.2.2 h6pc (by simp [opsReady,
    fastOpReady])
  obtain ⟨t7, ht7⟩ : ∃ x,
    x = execOpsPure [.addi .x10 .x2 0x80#32, .add .x11 .x0 .x2, .addi .x12 .x2 0x20#32] s6 :=
    ⟨_, rfl⟩
  replace h7a := h7a.castPost' (by rw [← ht7])
  have ⟨s7, h7b, h7pc, h7v, h7fm, h7x2, _, h7x11, h7x12, h7f0, h7f1, h7f2, h7f3⟩ :=
    ed_call_fe_add cid 32 (by decide) 0x5b2 0xfffffa56#32 0x5b4#32
      { t7 with pc := 0x5b2#32 } 1016 984 992
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      (core1_fe_slot_compat _ _ (by omega)) (core1_fe_slot_compat _ _ (by omega)) rfl
      (by
        rw [getR_with_pc, ht7]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h6x2', reduceCtorEq, ↓reduceIte, bv32_sp984_32,
        bv32_sp984_128])
      (by
        rw [getR_with_pc, ht7]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, core1_getR_x0, h6x2', reduceCtorEq, ↓reduceIte,
        BitVec.zero_add])
      (by
        rw [getR_with_pc, ht7]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h6x2', reduceCtorEq, ↓reduceIte, bv32_sp984_32,
        bv32_sp984_128])
  have ht7m : t7.mem = s6.mem := by
    rw [ht7]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
  have h7m : ∀ a : BitVec 10, a.toNat < 1016 ∨ 1024 ≤ a.toNat → s7.mem a = s6.mem a :=
    fun a ha => (h7fm a ha).trans (by rw [mem_with_pc, ht7m])
  have h7H' : memVal8 s7 1016 % p25519 = feAdd (memVal8 s6 984) (memVal8 s6 992) := by
    simp only [memVal8_with_pc, memVal8_eq_of_mem_eq ht7m] at h7v; exact h7v
  have h7regs : s7.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ s7.getR .x11 = BitVec.ofNat 32 (4 * 984) ∧
      s7.getR .x12 = BitVec.ofNat 32 (4 * 992) :=
    ⟨h7x2.trans (by
      rw [getR_with_pc, ht7]
      dsimp only [execOpsPure,
        execOpPure]; simp only [core1_getR_setR_ite, h6x2', reduceCtorEq, ↓reduceIte]),
     h7x11.trans (by
       rw [getR_with_pc, ht7]
       dsimp only [execOpsPure, execOpPure]
       simp only [core1_getR_setR_ite, core1_getR_x0, h6x2', reduceCtorEq, ↓reduceIte,
       BitVec.zero_add]),
     h7x12.trans (by
       rw [getR_with_pc, ht7]
       dsimp only [execOpsPure, execOpPure]
       simp only [core1_getR_setR_ite, h6x2', reduceCtorEq, ↓reduceIte, bv32_sp984_32,
       bv32_sp984_128])⟩
  -- 8 (`0x5b4..0x5b8`): G' -> Y (992) = A (984) - B (992)
  have h8a :=
    core1_single_op_step cid 33 (by decide) 0x5b4 (.addi .x10 .x2 0x20#32) 2 s7 rfl h7pc rfl trivial
  obtain ⟨t8, ht8⟩ : ∃ x, x = execFastOp cid {} (.addi .x10 .x2 0x20#32) 2 s7 := ⟨_, rfl⟩
  replace h8a := h8a.castPost' (by rw [← ht8])
  have ⟨s8, h8b, h8pc, h8v, h8fm, h8x2, _, _, _, h8f0, h8f1, h8f2, h8f3⟩ :=
    ed_call_fe_sub cid 34 (by decide) 0x5b6 0xfffffabe#32 0x5b8#32 t8 992 984 992
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      (core1_fe_slot_compat _ _ (by omega)) (core1_fe_slot_compat _ _ (by omega))
      (by rw [ht8]; dsimp only [execFastOp]; rw [h7pc]; rfl)
      (by rw [ht8]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite, h7regs.1,
        reduceCtorEq, ↓reduceIte, bv32_sp984_32])
      (by rw [ht8]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite,
        h7regs.2.1, reduceCtorEq, ↓reduceIte])
      (by rw [ht8]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite,
        h7regs.2.2, reduceCtorEq, ↓reduceIte])
  have ht8m : t8.mem = s7.mem := by rw [ht8]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have h8m : ∀ a : BitVec 10, a.toNat < 992 ∨ 1000 ≤ a.toNat → s8.mem a = s7.mem a :=
    fun a ha => (h8fm a ha).trans (congrFun ht8m a)
  have h8G' : memVal8 s8 992 % p25519 = feSub (memVal8 s6 984) (memVal8 s6 992) := by
    have hv : memVal8 s8 992 % p25519 = feSub (memVal8 s7 984) (memVal8 s7 992) := by
      simp only [memVal8_eq_of_mem_eq ht8m] at h8v; exact h8v
    rw [hv, (@memVal8_frame s7 s6 984 1016 1024 (by decide) (by omega) h7m).trans h6A,
      (@memVal8_frame s7 s6 992 1016 1024 (by decide) (by omega) h7m).trans h6B]
  have h8x2' : s8.getR .x2 = BitVec.ofNat 32 (4 * 984) :=
    h8x2.trans (by rw [ht8]; dsimp only [execFastOp]; simp only [getR_with_pc, core1_getR_setR_ite,
      h7regs.1, reduceCtorEq, ↓reduceIte])
  -- 9 (`0x5b8..0x5c0`): E' -> T (1008) = H' (1016) - S (1008)
  have hC15 := cert_ed_blk 15 (by decide) _ _ _ _ rfl
  have h9a :=
    Core1Pure.of_straight cid _ 0x5b8 0x5be _ s8 hC15.1 hC15.2.1 hC15.2.2 h8pc (by simp [opsReady,
    fastOpReady])
  obtain ⟨t9, ht9⟩ : ∃ x,
    x = execOpsPure [.addi .x10 .x2 0x60#32, .addi .x11 .x2 0x80#32, .add .x12 .x0 .x10] s8 :=
    ⟨_, rfl⟩
  replace h9a := h9a.castPost' (by rw [← ht9])
  have ⟨s9, h9b, h9pc, h9v, h9fm, h9x2, _, _, _, h9f0, h9f1, h9f2, h9f3⟩ :=
    ed_call_fe_sub cid 35 (by decide) 0x5be 0xfffffab6#32 0x5c0#32
      { t9 with pc := 0x5be#32 } 1008 1016 1008
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      (core1_fe_slot_compat _ _ (by omega)) (core1_fe_slot_compat _ _ (by omega)) rfl
      (by
        rw [getR_with_pc, ht9]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h8x2', reduceCtorEq, ↓reduceIte, bv32_sp984_96,
        bv32_sp984_128])
      (by
        rw [getR_with_pc, ht9]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h8x2', reduceCtorEq, ↓reduceIte, bv32_sp984_96,
        bv32_sp984_128])
      (by
        rw [getR_with_pc, ht9]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, core1_getR_x0, h8x2', reduceCtorEq, ↓reduceIte,
        BitVec.zero_add, bv32_sp984_96, bv32_sp984_128])
  have ht9m : t9.mem = s8.mem := by
    rw [ht9]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
  have h9m : ∀ a : BitVec 10, a.toNat < 1008 ∨ 1016 ≤ a.toNat → s9.mem a = s8.mem a :=
    fun a ha => (h9fm a ha).trans (by rw [mem_with_pc, ht9m])
  have h9E' : memVal8 s9 1008 % p25519 = feSub (memVal8 s7 1016) (memVal8 s6 1008) := by
    have hv : memVal8 s9 1008 % p25519 = feSub (memVal8 s8 1016) (memVal8 s8 1008) := by
      simp only [memVal8_with_pc, memVal8_eq_of_mem_eq ht9m] at h9v; exact h9v
    rw [hv, @memVal8_frame s8 s7 1016 992 1000 (by decide) (by omega) h8m,
      (@memVal8_frame s8 s7 1008 992 1000 (by decide) (by omega) h8m).trans
        ((@memVal8_frame s7 s6 1008 1016 1024 (by decide) (by omega) h7m).trans h6S)]
  have h9x2' : s9.getR .x2 = BitVec.ofNat 32 (4 * 984) :=
    h9x2.trans (by
      rw [getR_with_pc, ht9]
      dsimp only [execOpsPure,
        execOpPure]; simp only [core1_getR_setR_ite, h8x2', reduceCtorEq, ↓reduceIte])
  -- 10 (`0x5c0..0x5c8`): F' -> Z (1000) = G' (992) + C (1000)
  have hC16 := cert_ed_blk 16 (by decide) _ _ _ _ rfl
  have h10a :=
    Core1Pure.of_straight cid _ 0x5c0 0x5c6 _ s9 hC16.1 hC16.2.1 hC16.2.2 h9pc (by simp [opsReady,
    fastOpReady])
  obtain ⟨t10, ht10⟩ : ∃ x,
    x = execOpsPure [.addi .x10 .x2 0x40#32, .addi .x11 .x2 0x20#32, .add .x12 .x0 .x10] s9 :=
    ⟨_, rfl⟩
  replace h10a := h10a.castPost' (by rw [← ht10])
  have ⟨s10, h10b, h10pc, h10v, h10fm, h10x2, _, _, _, h10f0, h10f1, h10f2, h10f3⟩ :=
    ed_call_fe_add cid 36 (by decide) 0x5c6 0xfffffa42#32 0x5c8#32
      { t10 with pc := 0x5c6#32 } 1000 992 1000
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      (core1_fe_slot_compat _ _ (by omega)) (core1_fe_slot_compat _ _ (by omega)) rfl
      (by
        rw [getR_with_pc, ht10]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h9x2', reduceCtorEq, ↓reduceIte, bv32_sp984_32,
        bv32_sp984_64])
      (by
        rw [getR_with_pc, ht10]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h9x2', reduceCtorEq, ↓reduceIte, bv32_sp984_32,
        bv32_sp984_64])
      (by
        rw [getR_with_pc, ht10]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, core1_getR_x0, h9x2', reduceCtorEq, ↓reduceIte,
        BitVec.zero_add, bv32_sp984_32, bv32_sp984_64])
  have ht10m : t10.mem = s9.mem := by
    rw [ht10]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
  have h10m : ∀ a : BitVec 10, a.toNat < 1000 ∨ 1008 ≤ a.toNat → s10.mem a = s9.mem a :=
    fun a ha => (h10fm a ha).trans (by rw [mem_with_pc, ht10m])
  have h10F' : memVal8 s10 1000 % p25519 = feAdd (memVal8 s8 992) (memVal8 s6 1000) := by
    have hv : memVal8 s10 1000 % p25519 = feAdd (memVal8 s9 992) (memVal8 s9 1000) := by
      simp only [memVal8_with_pc, memVal8_eq_of_mem_eq ht10m] at h10v; exact h10v
    rw [hv, @memVal8_frame s9 s8 992 1008 1016 (by decide) (by omega) h9m,
      (@memVal8_frame s9 s8 1000 1008 1016 (by decide) (by omega) h9m).trans
        ((@memVal8_frame s8 s7 1000 992 1000 (by decide) (by omega) h8m).trans
          (@memVal8_frame s7 s6 1000 1016 1024 (by decide) (by omega) h7m))]
  have h10x2' : s10.getR .x2 = BitVec.ofNat 32 (4 * 984) :=
    h10x2.trans (by
      rw [getR_with_pc, ht10]
      dsimp only [execOpsPure,
        execOpPure]; simp only [core1_getR_setR_ite, h9x2', reduceCtorEq, ↓reduceIte])
  have h10slots : memVal8 s10 992 = memVal8 s8 992 ∧ memVal8 s10 1008 = memVal8 s9 1008 ∧
      memVal8 s10 1016 = memVal8 s7 1016 ∧ Core1ImemOk s10 ∧
      s10.f0 = fs.f0 ∧ s10.f1 = fs.f1 ∧ s10.f2.entries = [] ∧ s10.f3 = fs.f3 := by
    refine ⟨(@memVal8_frame s10 s9 992 1000 1008 (by decide) (by omega) h10m).trans
        (@memVal8_frame s9 s8 992 1008 1016 (by decide) (by omega) h9m),
      @memVal8_frame s10 s9 1008 1000 1008 (by decide) (by omega) h10m,
      (@memVal8_frame s10 s9 1016 1000 1008 (by decide) (by omega) h10m).trans
        ((@memVal8_frame s9 s8 1016 1008 1016 (by decide) (by omega) h9m).trans
          (@memVal8_frame s8 s7 1016 992 1000 (by decide) (by omega) h8m)),
      core1ImemOk_of_slot (core1ImemOk_of_slot (core1ImemOk_of_slot (core1ImemOk_of_slot h6im
        (by decide) h7m) (by decide) h8m) (by decide) h9m) (by decide) h10m,
      by rw [h10f0, f0_with_pc, ht10]; simp only [execOpsPure, execOpPure, execFastOp, f0_with_pc,
        f0_setR, h9f0, ht9, h8f0, ht8, h7f0, ht7, h6f.1],
      by rw [h10f1, f1_with_pc, ht10]; simp only [execOpsPure, execOpPure, execFastOp, f1_with_pc,
        f1_setR, h9f1, ht9, h8f1, ht8, h7f1, ht7, h6f.2.1],
      by rw [h10f2, f2_with_pc, ht10]; simp only [execOpsPure, execOpPure, execFastOp, f2_with_pc,
        f2_setR, h9f2, ht9, h8f2, ht8, h7f2, ht7, h6f.2.2.1],
      by rw [h10f3, f3_with_pc, ht10]; simp only [execOpsPure, execOpPure, execFastOp, f3_with_pc,
        f3_setR, h9f3, ht9, h8f3, ht8, h7f3, ht7, h6f.2.2.2]⟩
  -- 11 (`0x5c8..0x5d0`): X3 -> X (984) = E' (1008) * F' (1000)
  have hC17 := cert_ed_blk 17 (by decide) _ _ _ _ rfl
  have h11a :=
    Core1Pure.of_straight cid _ 0x5c8 0x5ce _ s10 hC17.1 hC17.2.1 hC17.2.2 h10pc (by simp [opsReady,
    fastOpReady])
  obtain ⟨t11, ht11⟩ : ∃ x,
    x = execOpsPure [.add .x10 .x0 .x2, .addi .x11 .x2 0x60#32, .addi .x12 .x2 0x40#32] s10 :=
    ⟨_, rfl⟩
  replace h11a := h11a.castPost' (by rw [← ht11])
  have ⟨s11, h11b, h11pc, h11v, h11fm, h11x2, _, h11f0, h11f1, h11f2, h11f3⟩ :=
    ed_call_fe_mul cid 37 (by decide) 0x5ce 0xfffffb1e#32 0x5d0#32
      { t11 with pc := 0x5ce#32 } 984 1008 1000
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) rfl
      (by
        rw [getR_with_pc, ht11]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, h10x2', reduceCtorEq, ↓reduceIte])
      (by
        rw [getR_with_pc, ht11]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, core1_getR_x0, h10x2', reduceCtorEq,
        ↓reduceIte, BitVec.zero_add])
      (by
        rw [getR_with_pc, ht11]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, h10x2', reduceCtorEq, ↓reduceIte,
        bv32_sp984_64, bv32_sp984_96])
      (by
        rw [getR_with_pc, ht11]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, h10x2', reduceCtorEq, ↓reduceIte,
        bv32_sp984_64, bv32_sp984_96])
      (by rw [f2_with_pc, ht11]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR,
        h10slots.2.2.2.2.2.2.1])
  have ht11m : t11.mem = s10.mem := by
    rw [ht11]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
  have h11m : ∀ a : BitVec 10,
    (a.toNat < 972 ∨ 984 ≤ a.toNat) → (a.toNat < 984 ∨ 992 ≤ a.toNat) → s11.mem a = s10.mem a :=
    fun a h1 h2 => (h11fm a h1 h2).trans (by rw [mem_with_pc, ht11m])
  have h11X3 : memVal8 s11 984 % p25519 = feMul (memVal8 s9 1008) (memVal8 s10 1000) := by
    simp only [memVal8_with_pc, memVal8_eq_of_mem_eq ht11m, h10slots.2.1] at h11v; exact h11v
  -- 12 (`0x5d0..0x5d6`): Z3 -> Z (1000) = F' (1000) * G' (992)
  have hC18 := cert_ed_blk 18 (by decide) _ _ _ _ rfl
  have h12a :=
    Core1Pure.of_straight cid _ 0x5d0 0x5d4 _ s11 hC18.1 hC18.2.1 hC18.2.2 h11pc (by simp [opsReady,
    fastOpReady])
  obtain ⟨t12, ht12⟩ : ∃ x, x = execOpsPure [.addi .x10 .x2 0x40#32, .addi .x12 .x2 0x20#32] s11 :=
    ⟨_, rfl⟩
  replace h12a := h12a.castPost' (by rw [← ht12])
  have ⟨s12, h12b, h12pc, h12v, h12fm, h12x2, _, h12f0, h12f1, h12f2, h12f3⟩ :=
    ed_call_fe_mul_ip cid 38 (by decide) 0x5d4 0xfffffb16#32 0x5d6#32
      { t12 with pc := 0x5d4#32 } 1000 992
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by
        rw [getR_with_pc, ht12]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, h11x2, reduceCtorEq, ↓reduceIte])
      (by
        rw [getR_with_pc, ht12]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h11x2, reduceCtorEq, ↓reduceIte, bv32_sp984_32,
        bv32_sp984_64])
      (by
        rw [getR_with_pc, ht12]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h11x2, reduceCtorEq, ↓reduceIte, bv32_sp984_32,
        bv32_sp984_64])
      (by rw [f2_with_pc, ht12]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR, h11f2])
  have ht12m : t12.mem = s11.mem := by
    rw [ht12]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
  have h12m : ∀ a : BitVec 10,
    (a.toNat < 972 ∨ 984 ≤ a.toNat) → (a.toNat < 1000 ∨ 1008 ≤ a.toNat) → s12.mem a = s11.mem a :=
    fun a h1 h2 => (h12fm a h1 h2).trans (by rw [mem_with_pc, ht12m])
  have h12Z3 : memVal8 s12 1000 % p25519 = feMul (memVal8 s10 1000) (memVal8 s8 992) := by
    have hv : memVal8 s12 1000 % p25519 = feMul (memVal8 s11 1000) (memVal8 s11 992) := by
      simp only [memVal8_with_pc, memVal8_eq_of_mem_eq ht12m] at h12v; exact h12v
    rw [hv, memVal8_keep_mul (by decide) (by omega) (by omega) h11m,
      (memVal8_keep_mul (by decide) (by omega) (by omega) h11m).trans h10slots.1]
  -- 13 (`0x5d6..0x5dc`): Y3 -> Y (992) = G' (992) * H' (1016)
  have hC19 := cert_ed_blk 19 (by decide) _ _ _ _ rfl
  have h13a :=
    Core1Pure.of_straight cid _ 0x5d6 0x5da _ s12 hC19.1 hC19.2.1 hC19.2.2 h12pc (by simp [opsReady,
    fastOpReady])
  obtain ⟨t13, ht13⟩ : ∃ x, x = execOpsPure [.addi .x10 .x2 0x20#32, .addi .x12 .x2 0x80#32] s12 :=
    ⟨_, rfl⟩
  replace h13a := h13a.castPost' (by rw [← ht13])
  have ⟨s13, h13b, h13pc, h13v, h13fm, h13x2, _, h13f0, h13f1, h13f2, h13f3⟩ :=
    ed_call_fe_mul_ip cid 39 (by decide) 0x5da 0xfffffb10#32 0x5dc#32
      { t13 with pc := 0x5da#32 } 992 1016
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by
        rw [getR_with_pc, ht13]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, h12x2, reduceCtorEq, ↓reduceIte])
      (by
        rw [getR_with_pc, ht13]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h12x2, reduceCtorEq, ↓reduceIte, bv32_sp984_32,
        bv32_sp984_128])
      (by
        rw [getR_with_pc, ht13]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h12x2, reduceCtorEq, ↓reduceIte, bv32_sp984_32,
        bv32_sp984_128])
      (by rw [f2_with_pc, ht13]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR, h12f2])
  have ht13m : t13.mem = s12.mem := by
    rw [ht13]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
  have h13m : ∀ a : BitVec 10,
    (a.toNat < 972 ∨ 984 ≤ a.toNat) → (a.toNat < 992 ∨ 1000 ≤ a.toNat) → s13.mem a = s12.mem a :=
    fun a h1 h2 => (h13fm a h1 h2).trans (by rw [mem_with_pc, ht13m])
  have h13Y3 : memVal8 s13 992 % p25519 = feMul (memVal8 s8 992) (memVal8 s7 1016) := by
    have hv : memVal8 s13 992 % p25519 = feMul (memVal8 s12 992) (memVal8 s12 1016) := by
      simp only [memVal8_with_pc, memVal8_eq_of_mem_eq ht13m] at h13v; exact h13v
    rw [hv, (memVal8_keep_mul (by decide) (by omega) (by omega) h12m).trans
        ((memVal8_keep_mul (by decide) (by omega) (by omega) h11m).trans h10slots.1),
      (memVal8_keep_mul (by decide) (by omega) (by omega) h12m).trans
        ((memVal8_keep_mul (by decide) (by omega) (by omega) h11m).trans h10slots.2.2.1)]
  -- 14 (`0x5dc..0x5e2`): T3 -> T (1008) = E' (1008) * H' (1016)
  have hC20 := cert_ed_blk 20 (by decide) _ _ _ _ rfl
  have h14a :=
    Core1Pure.of_straight cid _ 0x5dc 0x5e0 _ s13 hC20.1 hC20.2.1 hC20.2.2 h13pc (by simp [opsReady,
    fastOpReady])
  obtain ⟨t14, ht14⟩ : ∃ x, x = execOpsPure [.addi .x10 .x2 0x60#32, .addi .x12 .x2 0x80#32] s13 :=
    ⟨_, rfl⟩
  replace h14a := h14a.castPost' (by rw [← ht14])
  have ⟨s14, h14b, h14pc, h14v, h14fm, h14x2, _, h14f0, h14f1, h14f2, h14f3⟩ :=
    ed_call_fe_mul_ip cid 40 (by decide) 0x5e0 0xfffffb0a#32 0x5e2#32
      { t14 with pc := 0x5e0#32 } 1008 1016
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by
        rw [getR_with_pc, ht14]
        dsimp only [execOpsPure,
          execOpPure]; simp only [core1_getR_setR_ite, h13x2, reduceCtorEq, ↓reduceIte])
      (by
        rw [getR_with_pc, ht14]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h13x2, reduceCtorEq, ↓reduceIte, bv32_sp984_96,
        bv32_sp984_128])
      (by
        rw [getR_with_pc, ht14]
        dsimp only [execOpsPure, execOpPure]
        simp only [core1_getR_setR_ite, h13x2, reduceCtorEq, ↓reduceIte, bv32_sp984_96,
        bv32_sp984_128])
      (by rw [f2_with_pc, ht14]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR, h13f2])
  have ht14m : t14.mem = s13.mem := by
    rw [ht14]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
  have h14m : ∀ a : BitVec 10,
    (a.toNat < 972 ∨ 984 ≤ a.toNat) → (a.toNat < 1008 ∨ 1016 ≤ a.toNat) → s14.mem a = s13.mem a :=
    fun a h1 h2 => (h14fm a h1 h2).trans (by rw [mem_with_pc, ht14m])
  have h14T3 : memVal8 s14 1008 % p25519 = feMul (memVal8 s9 1008) (memVal8 s7 1016) := by
    have hv : memVal8 s14 1008 % p25519 = feMul (memVal8 s13 1008) (memVal8 s13 1016) := by
      simp only [memVal8_with_pc, memVal8_eq_of_mem_eq ht14m] at h14v; exact h14v
    rw [hv, (memVal8_keep_mul (by decide) (by omega) (by omega) h13m).trans
        ((memVal8_keep_mul (by decide) (by omega) (by omega) h12m).trans
          ((memVal8_keep_mul (by decide) (by omega) (by omega) h11m).trans h10slots.2.1)),
      (memVal8_keep_mul (by decide) (by omega) (by omega) h13m).trans
        ((memVal8_keep_mul (by decide) (by omega) (by omega) h12m).trans
          ((memVal8_keep_mul (by decide) (by omega) (by omega) h11m).trans h10slots.2.2.1))]
  have hDblEq :=
    edDbl4S4M_eq_edPointDouble (ExtPoint.mk (X0 % p25519) (Y0 % p25519) (Z0 % p25519) Tghost)
    (X3 := memVal8 s14 984) (Y3 := memVal8 s14 992) (Z3 := memVal8 s14 1000) (T3 :=
      memVal8 s14 1008)
    h2S h3A h4B h6C h7H' h8G' h9E' h10F'
    (by rw [@memVal8_keep_mul s14 s13 984 1008 (by decide) (by omega) (by omega) h14m,
            @memVal8_keep_mul s13 s12 984 992 (by decide) (by omega) (by omega) h13m,
            @memVal8_keep_mul s12 s11 984 1000 (by decide) (by omega) (by omega) h12m]; exact h11X3)
    (by rw [@memVal8_keep_mul s14 s13 992 1008 (by decide) (by omega) (by omega) h14m]; exact h13Y3)
    (by rw [@memVal8_keep_mul s14 s13 1000 1008 (by decide) (by omega) (by omega) h14m,
            @memVal8_keep_mul s13 s12 1000 992 (by decide) (by omega) (by omega) h13m]; exact h12Z3)
    h14T3
  have hEqPcs : (((((((((((((((edDblP1Pcs ++
      fastBlockPcs (decodeRangeTree core1Tree 0x5ac 3)) ++ ([0x5b2#32] ++ feAddPcs)) ++
      [0x5b4#32]) ++ ([0x5b6#32] ++ feSubPcs)) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x5b8 3)) ++ ([0x5be#32] ++ feSubPcs)) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x5c0 3)) ++ ([0x5c6#32] ++ feAddPcs)) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x5c8 3)) ++ ([0x5ce#32] ++ feMulPcs)) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x5d0 2)) ++ ([0x5d4#32] ++ feMulIpPcs)) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x5d6 2)) ++ ([0x5da#32] ++ feMulIpPcs)) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x5dc 2)) ++ ([0x5e0#32] ++ feMulIpPcs) =
      edDblPcs := by
    dsimp only [edDblPcs, edDblP1Pcs]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hChain :=
    (((((((((((((((hP1.trans h7a).trans h7b).trans h8a).trans h8b).trans h9a).trans h9b).trans
      h10a).trans h10b).trans h11a).trans h11b).trans h12a).trans h12b).trans h13a).trans
      h13b).trans h14a).trans h14b
  refine ⟨s14, hEqPcs ▸ hChain, h14pc, h14x2, hDblEq,
    core1ImemOk_of_mul (core1ImemOk_of_mul (core1ImemOk_of_mul (core1ImemOk_of_mul h10slots.2.2.2.1
      (by decide) h11m) (by decide) h12m) (by decide) h13m) (by decide) h14m,
    by rw [h14f0, ht14]; simp only [execOpsPure, execOpPure, f0_setR, h13f0, ht13, h12f0, ht12,
      h11f0, ht11, h10slots.2.2.2.2.1],
    by rw [h14f1, ht14]; simp only [execOpsPure, execOpPure, f1_setR, h13f1, ht13, h12f1, ht12,
      h11f1, ht11, h10slots.2.2.2.2.2.1],
    h14f2,
    by rw [h14f3, ht14]; simp only [execOpsPure, execOpPure, f3_setR, h13f3, ht13, h12f3, ht12,
      h11f3, ht11, h10slots.2.2.2.2.2.2.2]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
