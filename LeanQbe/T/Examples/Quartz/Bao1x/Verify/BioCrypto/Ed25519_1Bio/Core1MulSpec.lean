/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1MulSpecA

/-!
# Complete Assembly-Level `fe_mul` / `fe_mul_ip` / `fe_sqr` Proofs (`Ed25519_1Bio.Core1MulSpec`)

Verifies `fe_mul` (`0x0ec`), `fe_mul_ip` (`0x0ea`), and `fe_sqr` (`0x0e8`) of
`ImageDataEd25519.ed25519_1core` via `Core1Pure`:
- Unrestricted 256-bit 8-word inputs `A, B < 2^256`,
- Arbitrary aliasing among `dstW`, `src1W`, `src2W` (provided disjoint from the 48-byte
  `[spW - 12 .. spW)` stack frame),
- Exact `memVal8 fs' dstW % p25519 = feMul (memVal8 fs src1W) (memVal8 fs src2W)`,
- Closed secret-independent PC traces `feMulPcs`, `feMulIpPcs`, `feSqrPcs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)

@[expose] public section

private theorem core1_fe_mul_pass2_setup (cid : CoreId) (s1 : FastState)
    (spF dstW src1W src2W : Nat) (retPc : BitVec 32)
    (hspLo : 966 ≤ spF) (hspHi : spF + 12 ≤ 1024)
    (hs1Hi : src1W + 8 ≤ 1024) (hs1Disj : spF + 12 ≤ src1W ∨ src1W + 8 ≤ spF)
    (hs2Hi : src2W + 8 ≤ 1024) (hs2Disj : spF + 12 ≤ src2W ∨ src2W + 8 ≤ spF)
    (hpc : s1.pc = 0x000002ca#32)
    (hsp : s1.getR .x2 = BitVec.ofNat 32 (4 * spF))
    (ha1 : s1.getR .x11 = BitVec.ofNat 32 (4 * (spF + 4)))
    (ha2 : s1.getR .x12 = BitVec.ofNat 32 (4 * (src2W + 4)))
    (hf2 : s1.f2.entries = [BitVec.ofNat 32 (4 * src1W), BitVec.ofNat 32 (4 * dstW), retPc]) :
    let a (i : Nat) := s1.mem (BitVec.ofNat 10 (src1W + i))
    let b (i : Nat) := s1.mem (BitVec.ofNat 10 (src2W + i))
    let p4in := s1.mem (BitVec.ofNat 10 (spF + 4))
    ∃ sp2 : FastState,
      Core1Pure cid ([0x000002ca#32, 0x000002cc#32] ++ fastBlockPcs core1MulPass2Blk) s1
        { sp2 with pc := BitVec.ofNat 32 0x300 } ∧
      sp2.getR .x5 = rvMulhu (a 4) (b 0) + (if a 4 * b 0 + p4in < p4in then 1#32 else 0#32) ∧
      sp2.getR .x8 = a 4 ∧ sp2.getR .x9 = a 5 ∧ sp2.getR .x3 = a 6 ∧ sp2.getR .x4 = a 7 ∧
      sp2.getR .x27 = b 0 ∧ sp2.getR .x11 = BitVec.ofNat 32 (4 * (spF + 4)) ∧
      sp2.getR .x12 = BitVec.ofNat 32 (4 * src2W) ∧ sp2.getR .x2 = BitVec.ofNat 32 (4 * spF) ∧
      (∀ addr, sp2.mem addr =
        if addr = BitVec.ofNat 10 (spF + 4) then a 4 * b 0 + p4in
        else if addr = BitVec.ofNat 10 (spF + 11) then s1.getR .x26
        else if addr = BitVec.ofNat 10 (spF + 10) then s1.getR .x7
        else if addr = BitVec.ofNat 10 (spF + 9) then s1.getR .x6
        else if addr = BitVec.ofNat 10 (spF + 8) then s1.getR .x5
        else s1.mem addr) ∧
      sp2.f0 = s1.f0 ∧ sp2.f1 = s1.f1 ∧
      sp2.f2.entries = [BitVec.ofNat 32 (4 * dstW), retPc] ∧ sp2.f3 = s1.f3 := by
  let a (i : Nat) := s1.mem (BitVec.ofNat 10 (src1W + i))
  let b (i : Nat) := s1.mem (BitVec.ofNat 10 (src2W + i))
  let p4in := s1.mem (BitVec.ofNat 10 (spF + 4))
  have hMid1a := Core1Pure.of_step cid 0x2ca (.addi .x13 .x2 16#32) 2 s1
    cert_c5 rfl hpc trivial
  obtain ⟨s1m, hs1m⟩ : ∃ x, x = s1.setR .x13 (BitVec.ofNat 32 (4 * (spF + 4))) := ⟨_, rfl⟩
  have hMid1aEq : execFastOp cid {} (.addi .x13 .x2 16#32) 2 s1 =
    { s1m with pc := BitVec.ofNat 32 0x2cc } := by
    dsimp only [execFastOp]; rw [hpc, hsp, bv32_ptr_add spF 4 (by omega), hs1m]; rfl
  rw [hMid1aEq] at hMid1a
  have hMid1b := Core1Pure.of_step cid 0x2cc (.bne .x11 .x13 0x00000038#32) 4
    { s1m with pc := BitVec.ofNat 32 0x2cc } cert_c6 rfl rfl trivial
  have hMid1bEq : execFastOp cid {} (.bne .x11 .x13 0x00000038#32) 4
    { s1m with pc := BitVec.ofNat 32 0x2cc } =
      { s1m with pc := BitVec.ofNat 32 0x2d0 } := by
    have h11 : s1m.getR .x11 = BitVec.ofNat 32 (4 * (spF + 4)) := by
      rw [hs1m, getR_setR_ne _ .x13 .x11 _ (by decide), ha1]
    have h13 : s1m.getR .x13 = BitVec.ofNat 32 (4 * (spF + 4)) := by
      rw [hs1m, getR_setR_same _ .x13 _ (by decide)]
    dsimp only [execFastOp]; simp only [getR_with_pc, h11, h13, bne_self_eq_false]; cases s1m; rfl
  rw [hMid1bEq] at hMid1b
  have hf2_1 : s1m.f2.entries = [BitVec.ofNat 32 (4 * src1W), BitVec.ofNat 32 (4 * dstW), retPc] :=
    by
    rw [hs1m, f2_setR, hf2]
  have hR2_1 : s1m.f2.readable = true := by simp [BioFifo.readable, hf2_1]
  have hPop1 : s1m.f2.pop = (BitVec.ofNat 32 (4 * src1W),
      BioFifo.mk [BitVec.ofNat 32 (4 * dstW), retPc] (BitVec.ofNat 32 (4 * src1W))) := by
    simp [BioFifo.pop, hf2_1]
  have h1mSp : s1m.getR .x2 = BitVec.ofNat 32 (4 * spF) := by
    rw [hs1m, getR_setR_ne _ .x13 .x2 _ (by decide), hsp]
  have h1mA1 : s1m.getR .x11 = BitVec.ofNat 32 (4 * (spF + 4)) := by
    rw [hs1m, getR_setR_ne _ .x13 .x11 _ (by decide), ha1]
  have h1mA2 : s1m.getR .x12 = BitVec.ofNat 32 (4 * (src2W + 4)) := by
    rw [hs1m, getR_setR_ne _ .x13 .x12 _ (by decide), ha2]
  have h1mM : s1m.mem = s1.mem := by rw [hs1m, mem_setR]
  have hP2a1R : opsReady ed25519_1core.imageBytes mulPass2Ops1a s1m := by
    dsimp only [mulPass2Ops1a, opsReady, execOpPure, fastOpReady]
    have hs8 := bv32_sw_ready spF 32 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
    have hs9 := bv32_sw_ready spF 36 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
    have hs10 := bv32_sw_ready spF 40 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
    have hs11 := bv32_sw_ready spF 44 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
    simp only [getR_writeMem, h1mSp, hs8.1, hs8.2.1, hs8.2.2, hs9.1, hs9.2.1, hs9.2.2,
      hs10.1, hs10.2.1, hs10.2.2, hs11.1, hs11.2.1, hs11.2.2, and_self]
  obtain ⟨spAa, hspAa⟩ : ∃ x, x = execOpsPure mulPass2Ops1a s1m := ⟨_, rfl⟩
  have hIdxSp8 : (BitVec.ofNat 32 (4 * spF) + 32#32).extractLsb' 2 10 = BitVec.ofNat 10 (spF + 8) :=
    extractWordIdx_add spF 8 (by omega)
  have hIdxSp9 : (BitVec.ofNat 32 (4 * spF) + 36#32).extractLsb' 2 10 = BitVec.ofNat 10 (spF + 9) :=
    extractWordIdx_add spF 9 (by omega)
  have hIdxSp10 : (BitVec.ofNat 32 (4 * spF) + 40#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (spF + 10) :=
    extractWordIdx_add spF 10 (by omega)
  have hIdxSp11 : (BitVec.ofNat 32 (4 * spF) + 44#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (spF + 11) :=
    extractWordIdx_add spF 11 (by omega)
  have hspAaR : ∀ r, spAa.getR r = s1m.getR r := fun r => by
    rw [hspAa]; dsimp only [mulPass2Ops1a, execOpsPure, execOpPure]; simp only [getR_writeMem]
  have hspAaM : ∀ addr, spAa.mem addr =
      if addr = BitVec.ofNat 10 (spF + 11) then s1.getR .x26
      else if addr = BitVec.ofNat 10 (spF + 10) then s1.getR .x7
      else if addr = BitVec.ofNat 10 (spF + 9) then s1.getR .x6
      else if addr = BitVec.ofNat 10 (spF + 8) then s1.getR .x5
      else s1.mem addr := fun addr => by
    rw [hspAa]; dsimp only [mulPass2Ops1a, execOpsPure, execOpPure]
    have h1mr : s1m.getR .x5 = s1.getR .x5 ∧ s1m.getR .x6 = s1.getR .x6 ∧
        s1m.getR .x7 = s1.getR .x7 ∧ s1m.getR .x26 = s1.getR .x26 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hs1m, getR_setR_ne]
    simp only [core1_mem_writeMem_ite, getR_writeMem, h1mSp, h1mM,
      hIdxSp8, hIdxSp9, hIdxSp10, hIdxSp11, h1mr.1, h1mr.2.1, h1mr.2.2.1, h1mr.2.2.2]
  have hspAaF : spAa.f0 = s1.f0 ∧ spAa.f1 = s1.f1 ∧ spAa.f2 = s1m.f2 ∧ spAa.f3 = s1.f3 := by
    rw [hspAa]; dsimp only [mulPass2Ops1a, execOpsPure, execOpPure]
    simp only [f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem, hs1m, f0_setR, f1_setR, f3_setR,
      and_self]
  have hP2a2R : opsReady ed25519_1core.imageBytes mulPass2Ops1b spAa := by
    dsimp only [mulPass2Ops1b, opsReady, execOpPure, fastOpReady]
    have hl4 := bv32_lw_ready src1W 16 (by omega) rfl
    have hl6 := bv32_lw_ready src1W 24 (by omega) rfl
    have hl7 := bv32_lw_ready src1W 28 (by omega) rfl
    have hl5 := bv32_lw_ready src1W 20 (by omega) rfl
    simp only [core1_getR_setR_ite, getFifo_2, hspAaF.2.2.1,
      reduceCtorEq, ↓reduceIte, hR2_1, hPop1,
      hl4.1, hl4.2, hl5.1, hl5.2, hl6.1, hl6.2, hl7.1, hl7.2, and_self]
  obtain ⟨spA, hspA⟩ : ∃ x, x = execOpsPure mulPass2Ops1b spAa := ⟨_, rfl⟩
  have hIdxS1_4 : (BitVec.ofNat 32 (4 * src1W) + 16#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (src1W + 4) :=
    extractWordIdx_add src1W 4 (by omega)
  have hIdxS1_5 : (BitVec.ofNat 32 (4 * src1W) + 20#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (src1W + 5) :=
    extractWordIdx_add src1W 5 (by omega)
  have hIdxS1_6 : (BitVec.ofNat 32 (4 * src1W) + 24#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (src1W + 6) :=
    extractWordIdx_add src1W 6 (by omega)
  have hIdxS1_7 : (BitVec.ofNat 32 (4 * src1W) + 28#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (src1W + 7) :=
    extractWordIdx_add src1W 7 (by omega)
  have hspAM : ∀ addr, spA.mem addr =
      if addr = BitVec.ofNat 10 (spF + 11) then s1.getR .x26
      else if addr = BitVec.ofNat 10 (spF + 10) then s1.getR .x7
      else if addr = BitVec.ofNat 10 (spF + 9) then s1.getR .x6
      else if addr = BitVec.ofNat 10 (spF + 8) then s1.getR .x5
      else s1.mem addr := fun addr => by
    rw [hspA]; dsimp only [mulPass2Ops1b, execOpsPure, execOpPure]
    simp only [mem_setR, mem_setFifo, hspAaM]
  have hspAaS1 : ∀ i, i < 8 → spAa.mem (BitVec.ofNat 10 (src1W + i)) = a i := fun i hi => by
    rw [hspAaM]
    simp only [bv10_ne_of_ne (by omega) (by omega) (by omega : src1W + i ≠ spF + 11),
      bv10_ne_of_ne (by omega) (by omega) (by omega : src1W + i ≠ spF + 10),
      bv10_ne_of_ne (by omega) (by omega) (by omega : src1W + i ≠ spF + 9),
      bv10_ne_of_ne (by omega) (by omega) (by omega : src1W + i ≠ spF + 8), ↓reduceIte]; rfl
  have hspAR : ∀ r, spA.getR r =
      if r = .x9 then a 5 else if r = .x4 then a 7 else if r = .x3 then a 6
      else if r = .x8 then a 4 else if r = .x10 then BitVec.ofNat 32 (4 * src1W)
      else s1m.getR r := fun r => by
    rw [hspA]; dsimp only [mulPass2Ops1b, execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, getR_setFifo, getFifo_2, mem_setR, mem_setFifo,
      reduceCtorEq, ↓reduceIte, hspAaF.2.2.1, hPop1, hIdxS1_4, hIdxS1_5, hIdxS1_6, hIdxS1_7,
      hspAaS1 4 (by decide), hspAaS1 5 (by decide), hspAaS1 6 (by decide), hspAaS1 7 (by decide),
        hspAaR]
  have hspAF : spA.f0 = s1.f0 ∧ spA.f1 = s1.f1 ∧
      spA.f2.entries = [BitVec.ofNat 32 (4 * dstW), retPc] ∧ spA.f3 = s1.f3 := by
    rw [hspA]; dsimp only [mulPass2Ops1b, execOpsPure, execOpPure]
    simp only [f0_setR, f1_setR, f2_setR, f3_setR, f0_setFifo_2, f1_setFifo_2, f2_setFifo_2,
      f3_setFifo_2,
      getFifo_2, hspAaF.1, hspAaF.2.1, hspAaF.2.2.1, hspAaF.2.2.2, hPop1, and_self]
  have ha2Sub : BitVec.ofNat 32 (4 * (src2W + 4)) + 0xfffffff0#32 = BitVec.ofNat 32 (4 * src2W) :=
    by
    simpa [show src2W + 4 - 4 =
      src2W by omega] using bv32_ptr_sub (src2W + 4) 4 (by omega) (by omega)
  have hP2b1R : opsReady ed25519_1core.imageBytes mulPass2Ops2a spA := by
    dsimp only [mulPass2Ops2a, opsReady, execOpPure, fastOpReady]
    have hlb0 := bv32_lw_ready src2W 0 (by omega) rfl
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hspAR .x12, h1mA2, ha2Sub, hlb0.1,
      hlb0.2, and_self]
  obtain ⟨sp2a, hsp2a⟩ : ∃ x, x = execOpsPure mulPass2Ops2a spA := ⟨_, rfl⟩
  have hIdxS2 : (BitVec.ofNat 32 (4 * src2W) + 0#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (src2W + 0) :=
    extractWordIdx_add src2W 0 (by omega)
  have hspAS2 : spA.mem (BitVec.ofNat 10 (src2W + 0)) = b 0 := by
    rw [hspAM]; simp only [bv10_ne_of_ne (by omega) (by omega) (by omega : src2W + 0 ≠ spF + 11),
      bv10_ne_of_ne (by omega) (by omega) (by omega : src2W + 0 ≠ spF + 10),
      bv10_ne_of_ne (by omega) (by omega) (by omega : src2W + 0 ≠ spF + 9),
      bv10_ne_of_ne (by omega) (by omega) (by omega : src2W + 0 ≠ spF + 8), ↓reduceIte]; rfl
  have hsp2aR : ∀ r, sp2a.getR r =
      if r = .x5 then rvMulhu (a 4) (b 0)
      else if r = .x13 then a 4 * b 0
      else if r = .x27 then b 0
      else if r = .x12 then BitVec.ofNat 32 (4 * src2W)
      else spA.getR r := fun r => by
    rw [hsp2a]; dsimp only [mulPass2Ops2a, execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, mem_setR, reduceCtorEq, ↓reduceIte,
      hspAR .x12, hspAR .x8, h1mA2, ha2Sub, hIdxS2, hspAS2]
  have hsp2aMF : sp2a.mem = spA.mem ∧ sp2a.f0 = s1.f0 ∧ sp2a.f1 = s1.f1 ∧
      sp2a.f2.entries = [BitVec.ofNat 32 (4 * dstW), retPc] ∧ sp2a.f3 = s1.f3 := by
    rw [hsp2a]; dsimp only [mulPass2Ops2a, execOpsPure, execOpPure]
    simp only [mem_setR, f0_setR, f1_setR, f2_setR, f3_setR, hspAF.1, hspAF.2.1, hspAF.2.2.1,
      hspAF.2.2.2, and_self]
  have hP2b2R : opsReady ed25519_1core.imageBytes mulPass2Ops2b sp2a := by
    dsimp only [mulPass2Ops2b, opsReady, execOpPure, fastOpReady]
    have hlsp4 := bv32_lw_ready (spF + 4) 0 (by omega) rfl
    have hswsp4 := bv32_sw_ready (spF + 4) 0 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hsp2aR .x11, hspAR .x11, h1mA1,
      hlsp4.1, hlsp4.2, hswsp4.1, and_self]
  have hP2Blk := Core1Pure.of_straight cid core1MulPass2Blk 0x2d0 0x300
    (((mulPass2Ops1a ++ mulPass2Ops1b) ++ mulPass2Ops2a) ++ mulPass2Ops2b)
    { s1m with pc := BitVec.ofNat 32 0x2d0 } cert_pass2.1 cert_pass2.2.1 cert_pass2.2.2 rfl
    (by simp only [opsReady_with_pc, opsReady_append, execOpsPure_append, ← hspAa, ← hspA, ← hsp2a]
        exact ⟨⟨⟨hP2a1R, hP2a2R⟩, hP2b1R⟩, hP2b2R⟩)
  obtain ⟨sp2, hsp2⟩ : ∃ x, x = execOpsPure mulPass2Ops2b sp2a := ⟨_, rfl⟩
  replace hP2Blk : Core1Pure cid (fastBlockPcs core1MulPass2Blk)
    { s1m with pc := BitVec.ofNat 32 0x2d0 }
      { sp2 with pc := BitVec.ofNat 32 0x300 } :=
    hP2Blk.castPost (by rw [execOpsPure_with_pc, execOpsPure_append, execOpsPure_append,
      execOpsPure_append,
      ← hspAa, ← hspA, ← hsp2a, ← hsp2])
  have hIdxSp4 : (BitVec.ofNat 32 (4 * (spF + 4)) + 0#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (spF + 4) := by
    simpa [Nat.add_zero] using extractWordIdx_add (spF + 4) 0 (by omega)
  have hspAP4 : spA.mem (BitVec.ofNat 10 (spF + 4)) = p4in := by
    rw [hspAM]; simp only [bv10_ne_of_ne (by omega) (by omega) (by omega : spF + 4 ≠ spF + 11),
      bv10_ne_of_ne (by omega) (by omega) (by omega : spF + 4 ≠ spF + 10),
      bv10_ne_of_ne (by omega) (by omega) (by omega : spF + 4 ≠ spF + 9),
      bv10_ne_of_ne (by omega) (by omega) (by omega : spF + 4 ≠ spF + 8), ↓reduceIte]; rfl
  have hsp2R : ∀ r, sp2.getR r =
      if r = .x5 then rvMulhu (a 4) (b 0) + (if a 4 * b 0 + p4in < p4in then 1#32 else 0#32)
      else if r = .x15 then if a 4 * b 0 + p4in < p4in then 1#32 else 0#32
      else if r = .x13 then a 4 * b 0 + p4in
      else if r = .x14 then p4in
      else if r = .x27 then b 0
      else if r = .x12 then BitVec.ofNat 32 (4 * src2W)
      else spA.getR r := fun r => by
    rw [hsp2]; dsimp only [mulPass2Ops2b, execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, getR_writeMem, reduceCtorEq, ↓reduceIte,
      hsp2aMF.1, hsp2aR .x11, hsp2aR .x13, hsp2aR .x5, hspAR .x11, h1mA1, hIdxSp4, hspAP4]
    rw [hsp2aR r]; cases r <;> rfl
  have hsp2M : ∀ addr, sp2.mem addr =
      if addr = BitVec.ofNat 10 (spF + 4) then a 4 * b 0 + p4in else spA.mem addr := fun addr => by
    rw [hsp2]; dsimp only [mulPass2Ops2b, execOpsPure, execOpPure]
    simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      hsp2aMF.1, hsp2aR .x11, hsp2aR .x13, hspAR .x11, h1mA1, hIdxSp4, hspAP4]
  have hsp2F : sp2.f0 = s1.f0 ∧ sp2.f1 = s1.f1 ∧
      sp2.f2.entries = [BitVec.ofNat 32 (4 * dstW), retPc] ∧ sp2.f3 = s1.f3 := by
    rw [hsp2]; dsimp only [mulPass2Ops2b, execOpsPure, execOpPure]
    simp only [f0_setR, f1_setR, f2_setR, f3_setR, f0_writeMem, f1_writeMem, f2_writeMem,
      f3_writeMem,
      hsp2aMF.2.1, hsp2aMF.2.2.1, hsp2aMF.2.2.2.1, hsp2aMF.2.2.2.2, and_self]
  refine ⟨sp2, (hMid1a.trans hMid1b).trans hP2Blk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun addr => by rw [hsp2M, hspAM], hsp2F.1, hsp2F.2.1, hsp2F.2.2.1, hsp2F.2.2.2⟩
  · rw [hsp2R .x5]; rfl
  · simp only [hsp2R .x8, hspAR .x8, reduceCtorEq, ↓reduceIte]; rfl
  · simp only [hsp2R .x9, hspAR .x9, reduceCtorEq, ↓reduceIte]; rfl
  · simp only [hsp2R .x3, hspAR .x3, reduceCtorEq, ↓reduceIte]; rfl
  · simp only [hsp2R .x4, hspAR .x4, reduceCtorEq, ↓reduceIte]; rfl
  · simp only [hsp2R .x27, reduceCtorEq, ↓reduceIte]; rfl
  · simp only [hsp2R .x11, hspAR .x11, reduceCtorEq, ↓reduceIte, h1mA1]
  · simp only [hsp2R .x12, reduceCtorEq, ↓reduceIte]
  · simp only [hsp2R .x2, hspAR .x2, reduceCtorEq, ↓reduceIte, h1mSp]

/-- Phase 2 of `fe_mul` (`0x2ca -> 0x304`): spills `p1[8..11]` to `32..44(sp)`, pops `src1W`,
accumulates `A[4..7] * B[0..7]` into `spF[4..11]` + `(x5, x6, x7, x26)`, yielding the exact
512-bit product `A * B`. -/
private theorem core1_fe_mul_pass2 (cid : CoreId) (s1 : FastState)
    (spF dstW src1W src2W : Nat) (retPc : BitVec 32)
    (hspLo : 966 ≤ spF) (hspHi : spF + 12 ≤ 1024)
    (hs1Hi : src1W + 8 ≤ 1024) (hs1Disj : spF + 12 ≤ src1W ∨ src1W + 8 ≤ spF)
    (hs2Hi : src2W + 8 ≤ 1024) (hs2Disj : spF + 12 ≤ src2W ∨ src2W + 8 ≤ spF)
    (hpc : s1.pc = 0x000002ca#32)
    (hsp : s1.getR .x2 = BitVec.ofNat 32 (4 * spF))
    (ha1 : s1.getR .x11 = BitVec.ofNat 32 (4 * (spF + 4)))
    (ha2 : s1.getR .x12 = BitVec.ofNat 32 (4 * (src2W + 4)))
    (hf2 : s1.f2.entries = [BitVec.ofNat 32 (4 * src1W), BitVec.ofNat 32 (4 * dstW), retPc])
    (hP1 : limbs32Val [s1.mem (BitVec.ofNat 10 (spF + 0)), s1.mem (BitVec.ofNat 10 (spF + 1)),
        s1.mem (BitVec.ofNat 10 (spF + 2)), s1.mem (BitVec.ofNat 10 (spF + 3)),
        s1.mem (BitVec.ofNat 10 (spF + 4)), s1.mem (BitVec.ofNat 10 (spF + 5)),
        s1.mem (BitVec.ofNat 10 (spF + 6)), s1.mem (BitVec.ofNat 10 (spF + 7)),
        s1.getR .x5, s1.getR .x6, s1.getR .x7, s1.getR .x26] =
      limbs32Val [s1.mem (BitVec.ofNat 10 (src1W + 0)), s1.mem (BitVec.ofNat 10 (src1W + 1)),
        s1.mem (BitVec.ofNat 10 (src1W + 2)), s1.mem (BitVec.ofNat 10 (src1W + 3))] *
      memVal8 s1 src2W) :
    ∃ s2, Core1Pure cid mulPass2Pcs s1 s2 ∧
      s2.pc = 0x00000304#32 ∧
      s2.getR .x2 = BitVec.ofNat 32 (4 * spF) ∧
      limbs32Val [s2.mem (BitVec.ofNat 10 (spF + 0)), s2.mem (BitVec.ofNat 10 (spF + 1)),
        s2.mem (BitVec.ofNat 10 (spF + 2)), s2.mem (BitVec.ofNat 10 (spF + 3)),
        s2.mem (BitVec.ofNat 10 (spF + 4)), s2.mem (BitVec.ofNat 10 (spF + 5)),
        s2.mem (BitVec.ofNat 10 (spF + 6)), s2.mem (BitVec.ofNat 10 (spF + 7)),
        s2.mem (BitVec.ofNat 10 (spF + 8)), s2.mem (BitVec.ofNat 10 (spF + 9)),
        s2.mem (BitVec.ofNat 10 (spF + 10)), s2.mem (BitVec.ofNat 10 (spF + 11)),
        s2.getR .x5, s2.getR .x6, s2.getR .x7, s2.getR .x26] =
        memVal8 s1 src1W * memVal8 s1 src2W ∧
      (∀ addr : BitVec 10, addr.toNat < spF ∨ spF + 12 ≤ addr.toNat → s2.mem addr = s1.mem addr) ∧
      s2.f0 = s1.f0 ∧ s2.f1 = s1.f1 ∧
      s2.f2.entries = [BitVec.ofNat 32 (4 * dstW), retPc] ∧ s2.f3 = s1.f3 := by
  let a (i : Nat) := s1.mem (BitVec.ofNat 10 (src1W + i))
  let b (i : Nat) := s1.mem (BitVec.ofNat 10 (src2W + i))
  let p4in := s1.mem (BitVec.ofNat 10 (spF + 4))
  have ⟨sp2, hP2Setup, hsp2_x5, hsp2_x8, hsp2_x9, hsp2_x3, hsp2_x4, hsp2_x27, hsp2_x11,
      hsp2_x12, hsp2_x2, hsp2M, hsp2f0, hsp2f1, hsp2f2, hsp2f3⟩ :=
    core1_fe_mul_pass2_setup cid s1 spF dstW src1W src2W retPc hspLo hspHi hs1Hi hs1Disj hs2Hi
      hs2Disj
      hpc hsp ha1 ha2 hf2
  have hCall2 := Core1Pure.of_step cid 0x300 (.jal .x1 0x000000e0#32) 2
    { sp2 with pc := BitVec.ofNat 32 0x300 } cert_c7 rfl rfl trivial
  obtain ⟨sp2c, hsp2c⟩ : ∃ x, x = sp2.setR .x1 0x00000302#32 := ⟨_, rfl⟩
  have hCall2Eq : execFastOp cid {} (.jal .x1 0x000000e0#32) 2
    { sp2 with pc := BitVec.ofNat 32 0x300 } =
      { sp2c with pc := BitVec.ofNat 32 0x3e0 } := by
        dsimp only [execFastOp]; rw [hsp2c]; cases sp2; rfl
  rw [hCall2Eq] at hCall2
  have ⟨s2j, hJ2, h2jpc, h2jx10, h2jMath, h2jKeep, h2jm, h2jf0, h2jf1, h2jf2, h2jf3⟩ :=
    core1_mul_j0_spec cid { sp2c with pc := BitVec.ofNat 32 0x3e0 } 0x00000302#32 rfl
      (by rw [getR_with_pc, hsp2c, getR_setR_same _ .x1 _ (by decide)]) (by decide)
  have hJmp2 := Core1Pure.of_step cid 0x302 (.jal .x0 0xfffffe1e#32) 2 s2j
    cert_c8 rfl h2jpc trivial
  have hJmp2Eq : execFastOp cid {} (.jal .x0 0xfffffe1e#32) 2 s2j =
    { s2j with pc := BitVec.ofNat 32 0x120 } := by
    dsimp only [execFastOp]; rw [h2jpc]; cases s2j; rfl
  rw [hJmp2Eq] at hJmp2
  have h2jRegs : s2j.getR .x8 = a 4 ∧ s2j.getR .x9 = a 5 ∧ s2j.getR .x3 = a 6 ∧ s2j.getR .x4 = a 7 ∧
      s2j.getR .x11 = BitVec.ofNat 32 (4 * (spF + 4)) ∧
        s2j.getR .x12 = BitVec.ofNat 32 (4 * src2W) ∧
      s2j.getR .x2 = BitVec.ofNat 32 (4 * spF) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [h2jKeep _ (by simp), getR_with_pc, hsp2c, getR_setR_ne _ .x1 _ _ (by decide)]
      first | exact hsp2_x8 | exact hsp2_x9 | exact hsp2_x3 | exact hsp2_x4 | exact hsp2_x11 |
        exact hsp2_x12 | exact hsp2_x2
  have ⟨s2, hL2, h2pc, h2x11, _, h2Math, h2Frame, h2x2, h2f0, h2f1, h2f2, h2f3⟩ :=
    core1_mul_4x_loop_spec cid { s2j with pc := BitVec.ofNat 32 0x120 } (spF + 4) src2W rfl
      (by rw [getR_with_pc, h2jx10]) (by rw [getR_with_pc, h2jRegs.2.2.2.2.1])
      (by rw [getR_with_pc, h2jRegs.2.2.2.2.2.1]) (by omega) (by omega) hs2Hi (by omega)
  have hMid2a := Core1Pure.of_step cid 0x2ca (.addi .x13 .x2 16#32) 2 s2
    cert_c5 rfl h2pc trivial
  obtain ⟨s2m, hs2m⟩ : ∃ x, x = s2.setR .x13 (BitVec.ofNat 32 (4 * (spF + 4))) := ⟨_, rfl⟩
  have hMid2aEq : execFastOp cid {} (.addi .x13 .x2 16#32) 2 s2 =
    { s2m with pc := BitVec.ofNat 32 0x2cc } := by
    dsimp only [execFastOp]; rw [h2pc, h2x2, getR_with_pc, h2jRegs.2.2.2.2.2.2,
      bv32_ptr_add spF 4 (by omega), hs2m]; rfl
  rw [hMid2aEq] at hMid2a
  have hMid2b := Core1Pure.of_step cid 0x2cc (.bne .x11 .x13 0x00000038#32) 4
    { s2m with pc := BitVec.ofNat 32 0x2cc } cert_c6 rfl rfl trivial
  have hMid2bEq : execFastOp cid {} (.bne .x11 .x13 0x00000038#32) 4
    { s2m with pc := BitVec.ofNat 32 0x2cc } =
      { s2m with pc := BitVec.ofNat 32 0x304 } := by
    have h11 : s2m.getR .x11 = BitVec.ofNat 32 (4 * (spF + 4 + 4)) := by
      rw [hs2m, getR_setR_ne _ .x13 .x11 _ (by decide), h2x11]
    have h13 : s2m.getR .x13 = BitVec.ofNat 32 (4 * (spF + 4)) := by
      rw [hs2m, getR_setR_same _ .x13 _ (by decide)]
    dsimp only [execFastOp]; simp only [getR_with_pc, h11, h13]
    have hne : BitVec.ofNat 32 (4 * (spF + 4 + 4)) ≠ BitVec.ofNat 32 (4 * (spF + 4)) := fun he => by
      have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
    simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]; cases s2m; rfl
  rw [hMid2bEq] at hMid2b
  have hProd512 : limbs32Val
      [s2.mem (BitVec.ofNat 10 (spF + 0)), s2.mem (BitVec.ofNat 10 (spF + 1)),
       s2.mem (BitVec.ofNat 10 (spF + 2)), s2.mem (BitVec.ofNat 10 (spF + 3)),
       s2.mem (BitVec.ofNat 10 (spF + 4)), s2.mem (BitVec.ofNat 10 (spF + 5)),
       s2.mem (BitVec.ofNat 10 (spF + 6)), s2.mem (BitVec.ofNat 10 (spF + 7)),
       s2.mem (BitVec.ofNat 10 (spF + 8)), s2.mem (BitVec.ofNat 10 (spF + 9)),
       s2.mem (BitVec.ofNat 10 (spF + 10)), s2.mem (BitVec.ofNat 10 (spF + 11)),
       s2.getR .x5, s2.getR .x6, s2.getR .x7, s2.getR .x26] =
      memVal8 s1 src1W * memVal8 s1 src2W := by
    have hlo03 : ∀ k,
      k < 4 → s2.mem (BitVec.ofNat 10 (spF + k)) = s1.mem (BitVec.ofNat 10 (spF + k)) := by
      intro k hk
      rw [h2Frame _ (by left; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        mem_with_pc, h2jm, mem_with_pc, hsp2c, mem_setR, hsp2M,
        ite_eq_right_iff.mpr (fun h => absurd h (bv10_ne_of_ne (by omega) (by omega) (by omega)))]
      simp only [bv10_ne_of_ne (by omega) (by omega) (by omega : spF + k ≠ spF + 11),
        bv10_ne_of_ne (by omega) (by omega) (by omega : spF + k ≠ spF + 10),
        bv10_ne_of_ne (by omega) (by omega) (by omega : spF + k ≠ spF + 9),
        bv10_ne_of_ne (by omega) (by omega) (by omega : spF + k ≠ spF + 8), ↓reduceIte]
    have hm24 : s2.mem (BitVec.ofNat 10 (spF + 4)) = a 4 * b 0 + p4in := by
      rw [h2Frame _ (by left; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        mem_with_pc, h2jm, mem_with_pc, hsp2c, mem_setR, hsp2M]; simp only [↓reduceIte]; rfl
    have h0eq : (a 4 * b 0 + p4in).toNat + 2 ^ 32 * limbs32Val [s2j.getR .x6, s2j.getR .x7,
      s2j.getR .x26, s2j.getR .x5] =
        p4in.toNat + limbs32Val [a 4, a 5, a 6, a 7] * (b 0).toNat := by
      have hm := bv32_mul_mulhu (a 4) (b 0)
      have ha := bv32_add_carry (a 4 * b 0) p4in
      have hprod : (a 4).toNat * (b 0).toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
        Nat.mul_le_mul (Nat.le_sub_one_of_lt (a 4).isLt) (Nat.le_sub_one_of_lt (b 0).isLt)
      have hc : (if a 4 * b 0 + p4in < p4in then 1#32 else 0#32).toNat =
          if a 4 * b 0 + p4in < p4in then 1 else 0 := by split <;> rfl
      have hsum : (rvMulhu (a 4) (b 0) + (if a 4 * b 0 + p4in < p4in then 1#32 else 0#32)).toNat =
          (rvMulhu (a 4) (b 0)).toNat + (if a 4 * b 0 + p4in < p4in then 1 else 0) := by
        have : (if a 4 * b 0 + p4in < p4in then 1 else 0) ≤ 1 := by split <;> omega
        rw [BitVec.toNat_add, hc, Nat.mod_eq_of_lt (by omega)]
      have hj := h2jMath
      simp only [getR_with_pc, hsp2c, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
        hsp2_x5, hsp2_x9, hsp2_x3, hsp2_x4, hsp2_x27] at hj
      rw [hj, hsum]
      change (a 4 * b 0 + p4in).toNat + 2 ^ 32 * (((rvMulhu (a 4) (b 0)).toNat +
        (if a 4 * b 0 + p4in < p4in then 1 else 0)) + limbs32Val [a 5, a 6, a 7] * (b 0).toNat) =
        p4in.toNat + ((a 4).toNat + 2 ^ 32 * limbs32Val [a 5, a 6, a 7]) * (b 0).toNat
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
      generalize (rvMulhu (a 4) (b 0)).toNat = H at hm ⊢
      generalize (a 4 * b 0).toNat = L at hm ha ⊢
      generalize (a 4 * b 0 + p4in).toNat = S at ha ⊢
      generalize (if a 4 * b 0 + p4in < p4in then 1 else 0) = C at ha ⊢
      omega
    have hneSp2 : ∀ i j,
      i < 12 → j < 12 → i ≠ j → BitVec.ofNat 10 (spF + i) ≠ BitVec.ofNat 10 (spF + j) :=
      fun i j hi hj h => bv10_ne_of_ne (by omega) (by omega) (by omega)
    have hsp2_at : ∀ k, k < 12 → k ≠ 4 → s2j.mem (BitVec.ofNat 10 (spF + k)) =
        if BitVec.ofNat 10 (spF + k) = BitVec.ofNat 10 (spF + 11) then s1.getR .x26
        else if BitVec.ofNat 10 (spF + k) = BitVec.ofNat 10 (spF + 10) then s1.getR .x7
        else if BitVec.ofNat 10 (spF + k) = BitVec.ofNat 10 (spF + 9) then s1.getR .x6
        else if BitVec.ofNat 10 (spF + k) = BitVec.ofNat 10 (spF + 8) then s1.getR .x5
        else s1.mem (BitVec.ofNat 10 (spF + k)) := by
      intro k hk hne
      rw [h2jm, mem_with_pc, hsp2c, mem_setR, hsp2M,
        ite_eq_right_iff.mpr (fun h => absurd h (hneSp2 k 4 hk (by decide) hne))]
    have hm2in : s2j.mem (BitVec.ofNat 10 (spF + 5)) = s1.mem (BitVec.ofNat 10 (spF + 5)) ∧
        s2j.mem (BitVec.ofNat 10 (spF + 6)) = s1.mem (BitVec.ofNat 10 (spF + 6)) ∧
        s2j.mem (BitVec.ofNat 10 (spF + 7)) = s1.mem (BitVec.ofNat 10 (spF + 7)) ∧
        s2j.mem (BitVec.ofNat 10 (spF + 8)) = s1.getR .x5 ∧
        s2j.mem (BitVec.ofNat 10 (spF + 9)) = s1.getR .x6 ∧
        s2j.mem (BitVec.ofNat 10 (spF + 10)) = s1.getR .x7 ∧
        s2j.mem (BitVec.ofNat 10 (spF + 11)) = s1.getR .x26 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsp2_at 5 (by decide) (by decide)]
        simp only [hneSp2 5 11 (by decide) (by decide) (by decide),
          hneSp2 5 10 (by decide) (by decide) (by decide),
          hneSp2 5 9 (by decide) (by decide) (by decide),
            hneSp2 5 8 (by decide) (by decide) (by decide), ↓reduceIte]
      · rw [hsp2_at 6 (by decide) (by decide)]
        simp only [hneSp2 6 11 (by decide) (by decide) (by decide),
          hneSp2 6 10 (by decide) (by decide) (by decide),
          hneSp2 6 9 (by decide) (by decide) (by decide),
            hneSp2 6 8 (by decide) (by decide) (by decide), ↓reduceIte]
      · rw [hsp2_at 7 (by decide) (by decide)]
        simp only [hneSp2 7 11 (by decide) (by decide) (by decide),
          hneSp2 7 10 (by decide) (by decide) (by decide),
          hneSp2 7 9 (by decide) (by decide) (by decide),
            hneSp2 7 8 (by decide) (by decide) (by decide), ↓reduceIte]
      · rw [hsp2_at 8 (by decide) (by decide)]
        simp only [hneSp2 8 11 (by decide) (by decide) (by decide),
          hneSp2 8 10 (by decide) (by decide) (by decide),
          hneSp2 8 9 (by decide) (by decide) (by decide), ↓reduceIte]
      · rw [hsp2_at 9 (by decide) (by decide)]
        simp only [hneSp2 9 11 (by decide) (by decide) (by decide),
          hneSp2 9 10 (by decide) (by decide) (by decide), ↓reduceIte]
      · rw [hsp2_at 10 (by decide) (by decide)]
        simp only [hneSp2 10 11 (by decide) (by decide) (by decide), ↓reduceIte]
      · rw [hsp2_at 11 (by decide) (by decide)]; simp only [↓reduceIte]
    have hm2S : ∀ k, k < 8 → s2j.mem (BitVec.ofNat 10 (src2W + k)) = b k := fun k hk => by
      rw [h2jm, mem_with_pc, hsp2c, mem_setR, hsp2M,
        ite_eq_right_iff.mpr (fun h => absurd h (bv10_ne_of_ne (by omega) (by omega) (by omega)))]
      simp only [bv10_ne_of_ne (by omega) (by omega) (by omega : src2W + k ≠ spF + 11),
        bv10_ne_of_ne (by omega) (by omega) (by omega : src2W + k ≠ spF + 10),
        bv10_ne_of_ne (by omega) (by omega) (by omega : src2W + k ≠ spF + 9),
        bv10_ne_of_ne (by omega) (by omega) (by omega : src2W + k ≠ spF + 8), ↓reduceIte]; rfl
    simp only [getR_with_pc,
      show spF + 4 + 1 = spF + 5 by omega, show spF + 4 + 2 = spF + 6 by omega,
      show spF + 4 + 3 = spF + 7 by omega, show spF + 4 + 4 = spF + 8 by omega,
      show spF + 4 + 5 = spF + 9 by omega, show spF + 4 + 6 = spF + 10 by omega,
      show spF + 4 + 7 = spF + 11 by omega,
      hm2in.1, hm2in.2.1, hm2in.2.2.1, hm2in.2.2.2.1, hm2in.2.2.2.2.1, hm2in.2.2.2.2.2.1,
        hm2in.2.2.2.2.2.2,
      hm2S 1 (by decide), hm2S 2 (by decide), hm2S 3 (by decide), hm2S 4 (by decide),
      hm2S 5 (by decide), hm2S 6 (by decide), hm2S 7 (by decide),
      h2jRegs.1, h2jRegs.2.1, h2jRegs.2.2.1, h2jRegs.2.2.2.1] at h2Math
    have hP2Val :=
      mul_pass_val_eq (a 4) (a 5) (a 6) (a 7) (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)
      (s2.mem (BitVec.ofNat 10 (spF + 4))) (s2.mem (BitVec.ofNat 10 (spF + 5)))
      (s2.mem (BitVec.ofNat 10 (spF + 6))) (s2.mem (BitVec.ofNat 10 (spF + 7)))
      (s2.mem (BitVec.ofNat 10 (spF + 8))) (s2.mem (BitVec.ofNat 10 (spF + 9)))
      (s2.mem (BitVec.ofNat 10 (spF + 10))) (s2.mem (BitVec.ofNat 10 (spF + 11)))
      (s2.getR .x5) (s2.getR .x6) (s2.getR .x7) (s2.getR .x26)
      p4in (s1.mem (BitVec.ofNat 10 (spF + 5))) (s1.mem (BitVec.ofNat 10 (spF + 6)))
      (s1.mem (BitVec.ofNat 10 (spF + 7))) (s1.getR .x5) (s1.getR .x6) (s1.getR .x7) (s1.getR .x26)
      (s2j.getR .x6) (s2j.getR .x7) (s2j.getR .x26) (s2j.getR .x5)
      (by rw [hm24]; exact h0eq) h2Math
    have hB8 : limbs32Val [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7] = memVal8 s1 src2W := by
      simp [memVal8, memSlice8, b]
    rw [hB8] at hP2Val
    have hsp16 := limbs32Val_append
      [s2.mem (BitVec.ofNat 10 (spF + 0)), s2.mem (BitVec.ofNat 10 (spF + 1)),
       s2.mem (BitVec.ofNat 10 (spF + 2)), s2.mem (BitVec.ofNat 10 (spF + 3))]
      [s2.mem (BitVec.ofNat 10 (spF + 4)), s2.mem (BitVec.ofNat 10 (spF + 5)),
       s2.mem (BitVec.ofNat 10 (spF + 6)), s2.mem (BitVec.ofNat 10 (spF + 7)),
       s2.mem (BitVec.ofNat 10 (spF + 8)), s2.mem (BitVec.ofNat 10 (spF + 9)),
       s2.mem (BitVec.ofNat 10 (spF + 10)), s2.mem (BitVec.ofNat 10 (spF + 11)),
       s2.getR .x5, s2.getR .x6, s2.getR .x7, s2.getR .x26]
    have hsp12 := limbs32Val_append
      [s1.mem (BitVec.ofNat 10 (spF + 0)), s1.mem (BitVec.ofNat 10 (spF + 1)),
       s1.mem (BitVec.ofNat 10 (spF + 2)), s1.mem (BitVec.ofNat 10 (spF + 3))]
      [s1.mem (BitVec.ofNat 10 (spF + 4)), s1.mem (BitVec.ofNat 10 (spF + 5)),
       s1.mem (BitVec.ofNat 10 (spF + 6)), s1.mem (BitVec.ofNat 10 (spF + 7)),
       s1.getR .x5, s1.getR .x6, s1.getR .x7, s1.getR .x26]
    have hspA8 := limbs32Val_append [a 0, a 1, a 2, a 3] [a 4, a 5, a 6, a 7]
    simp only [List.cons_append, List.nil_append, List.length_cons,
      List.length_nil] at hsp16 hsp12 hspA8
    have hA8 : limbs32Val [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7] = memVal8 s1 src1W := by
      simp [memVal8, memSlice8, a]
    generalize 2 ^ (32 * (0 + 1 + 1 + 1 + 1)) = B128 at hsp16 hsp12 hspA8
    rw [hsp16, hlo03 0 (by decide), hlo03 1 (by decide), hlo03 2 (by decide), hlo03 3 (by decide),
      hP2Val, ← hA8, hspA8, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    rw [hsp12] at hP1; dsimp only [a, p4in] at *
    generalize B128 * limbs32Val [s1.mem (BitVec.ofNat 10 (spF + 4)),
      s1.mem (BitVec.ofNat 10 (spF + 5)),
      s1.mem (BitVec.ofNat 10 (spF + 6)), s1.mem (BitVec.ofNat 10 (spF + 7)),
      s1.getR .x5, s1.getR .x6, s1.getR .x7, s1.getR .x26] = T at hP1 ⊢
    omega
  refine ⟨{ s2m with pc := BitVec.ofNat 32 0x304 }, ?_, rfl,
    by rw [getR_with_pc, hs2m, getR_setR_ne _ .x13 .x2 _ (by decide), h2x2, getR_with_pc,
      h2jRegs.2.2.2.2.2.2],
    by have hm : ({ s2m with pc := BitVec.ofNat 32 0x304 }).mem = s2.mem := by
         rw [mem_with_pc, hs2m, mem_setR]
       have hr : ∀ r, .x13 ≠ r → ({ s2m with pc := BitVec.ofNat 32 0x304 }).getR r = s2.getR r :=
         fun r h => by rw [getR_with_pc, hs2m, getR_setR_ne _ .x13 r _ h]
       rw [hr .x5 (by decide), hr .x6 (by decide), hr .x7 (by decide), hr .x26 (by decide), hm]
       exact hProd512,
    fun addr ha => by
      have hne : ∀ k, k < 12 → addr ≠ BitVec.ofNat 10 (spF + k) := fun k hk he => by
        subst he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : spF + k < 1024)] at ha; omega
      rw [mem_with_pc, hs2m, mem_setR, h2Frame addr (by omega), mem_with_pc, h2jm, mem_with_pc,
        hsp2c, mem_setR, hsp2M,
        ite_eq_right_iff.mpr (fun h => absurd h (hne 4 (by decide)))]
      simp only [hne 11 (by decide), hne 10 (by decide), hne 9 (by decide), hne 8 (by decide),
        ↓reduceIte],
    by rw [f0_with_pc, hs2m, f0_setR, h2f0, f0_with_pc, h2jf0, f0_with_pc, hsp2c, f0_setR, hsp2f0],
    by rw [f1_with_pc, hs2m, f1_setR, h2f1, f1_with_pc, h2jf1, f1_with_pc, hsp2c, f1_setR, hsp2f1],
    by rw [f2_with_pc, hs2m, f2_setR, h2f2, f2_with_pc, h2jf2, f2_with_pc, hsp2c, f2_setR, hsp2f2],
    by rw [f3_with_pc, hs2m, f3_setR, h2f3, f3_with_pc, h2jf3, f3_with_pc, hsp2c, f3_setR, hsp2f3]⟩
  have hEq : ((((([0x000002ca#32,
    0x000002cc#32] ++ fastBlockPcs core1MulPass2Blk) ++ [0x00000300#32]) ++
      mulJ0Pcs) ++ [0x00000302#32]) ++ mulPassLoopPcs) ++
        ([0x000002ca#32] ++ [0x000002cc#32]) = mulPass2Pcs := by
    dsimp only [mulPass2Pcs]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  exact hEq ▸ ((((hP2Setup.trans hCall2).trans hJ2).trans hJmp2).trans hL2).trans
    (hMid2a.trans hMid2b)

private theorem feMul_red_tail_arith
    (B128 B32 B31 loOut plo phi cr1 c4 c5 c6 v4 v5 v6 rlo31 rtop p4 p5 p6 p7 p12 p13 p14 p15 P :
      Nat)
    (hsum : loOut + B128 * cr1 = plo + 38 * phi + 19 * rtop)
    (he4 : v4 + B32 * c4 = p4 + 38 * p12 + cr1)
    (he5 : v5 + B32 * c5 = p5 + 38 * p13 + c4)
    (he6 : v6 + B32 * c6 = p6 + 38 * p14 + c5)
    (he7 : p7 + 38 * p15 = rlo31 + B31 * rtop)
    (hfp : rtop * P + 19 * rtop = B128 * (B32 * (B32 * (B32 * (B31 * rtop))))) :
    (loOut + B128 * (v4 + B32 * (v5 + B32 * (v6 + B32 * (rlo31 + c6))))) + rtop * P =
    (plo + B128 * (p4 + B32 * (p5 + B32 * (p6 + B32 * p7)))) +
      38 * (phi + B128 * (p12 + B32 * (p13 + B32 * (p14 + B32 * p15)))) := by
  have h1 := congrArg (B128 * ·) he4
  have h2 := congrArg (B128 * B32 * ·) he5
  have h3 := congrArg (B128 * B32 * B32 * ·) he6
  have h4 := congrArg (B128 * B32 * B32 * B32 * ·) he7
  have h38 : ∀ k x : Nat, k * (38 * x) = 38 * (k * x) := fun k x => by ac_rfl
  simp only [Nat.mul_add] at h1 h2 h3 h4 hfp ⊢
  rw [h38 B128 p12] at h1
  rw [h38 (B128 * B32) p13] at h2
  rw [h38 (B128 * B32 * B32) p14] at h3
  rw [h38 (B128 * B32 * B32 * B32) p15] at h4
  simp only [← Nat.mul_assoc] at h1 h2 h3 h4 hfp ⊢
  omega

private theorem feMul_256_mod_p25519 : 2 ^ 256 % p25519 = 38 % p25519 := by
  have h19 : 19 ≤ 2 ^ 255 :=
    Nat.le_trans (by decide : 19 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by decide))
  have hp : p25519 + 19 = 2 ^ 255 := Nat.sub_add_cancel h19
  have h256 : 2 ^ 256 = 38 + 2 * p25519 := by
    rw [show (256 : Nat) = 255 + 1 from rfl, Nat.pow_succ, ← hp]
    generalize p25519 = P; omega
  rw [h256, Nat.add_mul_mod_self_right]

private theorem feMul_rtop_p25519 (rtop : Nat) :
    rtop * p25519 + 19 * rtop = 2 ^ 128 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 31 * rtop)))) := by
  have hpDef : p25519 = 2 ^ 255 - 19 := rfl
  have h19 : 19 ≤ 2 ^ 255 :=
    Nat.le_trans (by decide : 19 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by decide))
  have hpow : 2 ^ 128 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 2 ^ 31))) = 2 ^ 255 := by
    simp only [← Nat.pow_add]
  rw [hpDef, Nat.mul_sub, Nat.mul_comm 19 rtop, Nat.sub_add_cancel (Nat.mul_le_mul_left _ h19),
    ← hpow]
  ac_rfl

/-- Phase 3b of `fe_mul` (`0x382 -> retPc`): finishes upper 4 reduction limbs from `spF[4..7]`
and `(x3, x27, x6, x12)` into `dstW[4..7]`, restores `a0`/`sp`, and returns to `retPc`. -/
private theorem core1_fe_mul_red_tail (cid : CoreId) (r1 : FastState)
    (spF dstW : Nat) (retPc : BitVec 32) (p : Nat → BitVec 32) (rtop rlo31 : BitVec 32)
    (hspLo : 966 ≤ spF) (hspHi : spF + 12 ≤ 1024)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024) (hdDisj : spF + 12 ≤ dstW)
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (hRPF1 : rlo31.toNat < 2 ^ 31)
    (hRPF2 : (p 7).toNat + 38 * (p 15).toNat = rlo31.toNat + 2 ^ 31 * rtop.toNat)
    (h1rpc : r1.pc = 0x00000382#32)
    (h1rx10 : r1.getR .x10 = BitVec.ofNat 32 (4 * (dstW + 4)))
    (h1rx5le : (r1.getR .x5).toNat ≤ 1463)
    (h1rsum' : limbs32Val [r1.mem (BitVec.ofNat 10 (dstW + 0)), r1.mem (BitVec.ofNat 10 (dstW + 1)),
        r1.mem (BitVec.ofNat 10 (dstW + 2)), r1.mem (BitVec.ofNat 10 (dstW + 3))] +
        2 ^ 128 * (r1.getR .x5).toNat =
        limbs32Val [p 0, p 1, p 2, p 3] + 38 * limbs32Val [p 8, p 9, p 10, p 11] + 19 * rtop.toNat)
    (hspRd : ∀ t, t < 12 → r1.mem (BitVec.ofNat 10 (spF + t)) = p t)
    (h1rx2 : r1.getR .x2 = BitVec.ofNat 32 (4 * spF))
    (h1rx1 : r1.getR .x1 = retPc)
    (h1rx3 : r1.getR .x3 = p 12) (h1rx27 : r1.getR .x27 = p 13) (h1rx6 : r1.getR .x6 = p 14)
    (h1rx7 : r1.getR .x7 = 38#32) (h1rx12 : r1.getR .x12 = rlo31) :
    ∃ r2, Core1Pure cid (fastBlockPcs core1MulRedTailBlk ++ [0x000003de#32]) r1 r2 ∧
      r2.pc = retPc ∧
      memVal8 r2 dstW % p25519 =
        limbs32Val [p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 7, p 8, p 9, p 10, p 11, p 12, p 13, p 14,
          p 15] % p25519 ∧
      (∀ addr : BitVec 10,
        addr.toNat < dstW + 4 ∨ dstW + 8 ≤ addr.toNat → r2.mem addr = r1.mem addr) ∧
      r2.getR .x2 = BitVec.ofNat 32 (4 * (spF + 12)) ∧
      r2.getR .x1 = retPc ∧ r2.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧
      r2.f0 = r1.f0 ∧ r2.f1 = r1.f1 ∧ r2.f2 = r1.f2 ∧ r2.f3 = r1.f3 := by
  have hd4Lo0 : 966 ≤ dstW + 4 + 0 := by omega
  have hd4Hi0 : dstW + 4 + 0 < 1024 := by omega
  have hd4Lo1 : 966 ≤ dstW + 4 + 1 := by omega
  have hd4Hi1 : dstW + 4 + 1 < 1024 := by omega
  have hd4Lo2 : 966 ≤ dstW + 4 + 2 := by omega
  have hd4Hi2 : dstW + 4 + 2 < 1024 := by omega
  have hd7 : dstW + 7 < 1024 := by omega
  have hsp4 : spF + 4 < 1024 := by omega
  have hsp5 : spF + 5 < 1024 := by omega
  have hsp6 : spF + 6 < 1024 := by omega
  have hRT4 := execOpsPure_core1RedRegA r1 spF (dstW + 4) 4 0 .x3 (by simp) h1rx2 h1rx10 h1rx7
    h1rx5le hd4Lo0 hd4Hi0 hsp4
  obtain ⟨rt4, hrt4⟩ : ∃ x, x = execOpsPure (core1RedRegAOps 4 0 .x3) r1 := ⟨_, rfl⟩
  rw [← hrt4] at hRT4
  have hRT5 := execOpsPure_core1RedRegA rt4 spF (dstW + 4) 5 1 .x27 (by simp)
    ((hRT4.2.2.2.2.1 .x2 (by simp)).trans h1rx2) ((hRT4.2.2.2.2.1 .x10 (by simp)).trans h1rx10)
    ((hRT4.2.2.2.2.1 .x7 (by simp)).trans h1rx7)
      (Nat.le_trans hRT4.2.1 (by decide)) hd4Lo1 hd4Hi1 hsp5
  obtain ⟨rt5, hrt5⟩ : ∃ x, x = execOpsPure (core1RedRegAOps 5 1 .x27) rt4 := ⟨_, rfl⟩
  rw [← hrt5] at hRT5
  have hRT6 := execOpsPure_core1RedRegA rt5 spF (dstW + 4) 6 2 .x6 (by simp)
    ((hRT5.2.2.2.2.1 .x2 (by simp)).trans ((hRT4.2.2.2.2.1 .x2 (by simp)).trans h1rx2))
    ((hRT5.2.2.2.2.1 .x10 (by simp)).trans ((hRT4.2.2.2.2.1 .x10 (by simp)).trans h1rx10))
    ((hRT5.2.2.2.2.1 .x7 (by simp)).trans ((hRT4.2.2.2.2.1 .x7 (by simp)).trans h1rx7))
    (Nat.le_trans hRT5.2.1 (by decide)) hd4Lo2 hd4Hi2 hsp6
  obtain ⟨rt6, hrt6⟩ : ∃ x, x = execOpsPure (core1RedRegAOps 6 2 .x6) rt5 := ⟨_, rfl⟩
  rw [← hrt6] at hRT6
  have hRT6x10 : rt6.getR .x10 = BitVec.ofNat 32 (4 * (dstW + 4)) :=
    (hRT6.2.2.2.2.1 .x10 (by simp)).trans ((hRT5.2.2.2.2.1 .x10 (by simp)).trans
      ((hRT4.2.2.2.2.1 .x10 (by simp)).trans h1rx10))
  have hRT6x2 : rt6.getR .x2 = BitVec.ofNat 32 (4 * spF) :=
    (hRT6.2.2.2.2.1 .x2 (by simp)).trans ((hRT5.2.2.2.2.1 .x2 (by simp)).trans
      ((hRT4.2.2.2.2.1 .x2 (by simp)).trans h1rx2))
  have hRT6x1 : rt6.getR .x1 = retPc :=
    (hRT6.2.2.2.2.1 .x1 (by simp)).trans ((hRT5.2.2.2.2.1 .x1 (by simp)).trans
      ((hRT4.2.2.2.2.1 .x1 (by simp)).trans h1rx1))
  have hRT6x12 : rt6.getR .x12 = rlo31 :=
    (hRT6.2.2.2.2.1 .x12 (by simp)).trans ((hRT5.2.2.2.2.1 .x12 (by simp)).trans
      ((hRT4.2.2.2.2.1 .x12 (by simp)).trans h1rx12))
  have hTailR : opsReady ed25519_1core.imageBytes mulRedTailOps r1 := by
    dsimp only [mulRedTailOps]
    simp only [opsReady_append, execOpsPure_append, ← hrt4, ← hrt5, ← hrt6]
    refine ⟨⟨⟨hRT4.1, hRT5.1⟩, hRT6.1⟩, ?_⟩
    dsimp only [opsReady, execOpPure, fastOpReady]
    have hsw7 := bv32_sw_ready (dstW + 4) 12 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hRT6x10, hsw7.1, hsw7.2.1, hsw7.2.2,
      and_self]
  have hRTail := Core1Pure.of_straight cid core1MulRedTailBlk 0x382 0x3de mulRedTailOps r1
    cert_redtail.1 cert_redtail.2.1 cert_redtail.2.2 h1rpc hTailR
  obtain ⟨r2, hr2⟩ : ∃ x, x = execOpsPure
      [.add .x12 .x12 .x5, .sw .x12 .x10 12#32, .addi .x10 .x10 0xfffffff0#32,
        .addi .x2 .x2 48#32] rt6 := ⟨_, rfl⟩
  replace hRTail : Core1Pure cid (fastBlockPcs core1MulRedTailBlk) r1
    { r2 with pc := BitVec.ofNat 32 0x3de } :=
    hRTail.castPost (by
      dsimp only [mulRedTailOps]
      rw [execOpsPure_append, execOpsPure_append, execOpsPure_append, ← hrt4, ← hrt5, ← hrt6,
        ← hr2])
  have hIdxD7 : (BitVec.ofNat 32 (4 * (dstW + 4)) + 12#32).extractLsb' 2 10 =
    BitVec.ofNat 10 (dstW + 7) := by
    simpa [Nat.add_assoc] using extractWordIdx_add (dstW + 4) 3 (by omega)
  have hSubA0 : BitVec.ofNat 32 (4 * (dstW + 4)) + 0xfffffff0#32 = BitVec.ofNat 32 (4 * dstW) := by
    simpa [show dstW + 4 - 4 = dstW by omega] using bv32_ptr_sub (dstW + 4) 4 (by omega) (by omega)
  have hAddSp : BitVec.ofNat 32 (4 * spF) + 48#32 = BitVec.ofNat 32 (4 * (spF + 12)) :=
    bv32_ptr_add spF 12 hspHi
  have hr2R : ∀ r, r2.getR r =
      if r = .x2 then BitVec.ofNat 32 (4 * (spF + 12))
      else if r = .x10 then BitVec.ofNat 32 (4 * dstW)
      else if r = .x12 then rlo31 + rt6.getR .x5
      else rt6.getR r := fun r => by
    rw [hr2]; dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, getR_writeMem, reduceCtorEq, ↓reduceIte,
      hRT6x10, hRT6x2, hRT6x12, hSubA0, hAddSp]
  have hr2M : ∀ addr, r2.mem addr =
      if addr = BitVec.ofNat 10 (dstW + 7) then rlo31 + rt6.getR .x5 else rt6.mem addr :=
        fun addr => by
    rw [hr2]; dsimp only [execOpsPure, execOpPure]
    simp only [mem_setR, core1_mem_writeMem_ite, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      hRT6x10, hRT6x12, hIdxD7]
  have hRet := Core1Pure.of_step cid 0x3de (.jalr .x0 .x1 0#32) 2
    { r2 with pc := BitVec.ofNat 32 0x3de } cert_c10 rfl rfl trivial
  have hRetEq : execFastOp cid {} (.jalr .x0 .x1 0#32) 2 { r2 with pc := BitVec.ofNat 32 0x3de } =
      { r2 with pc := retPc } := by
    dsimp only [execFastOp]; rw [getR_with_pc, hr2R .x1]; simp only [reduceCtorEq, ↓reduceIte]
    rw [hRT6x1, BitVec.add_zero, hretAl]; cases r2; rfl
  rw [hRetEq] at hRet
  have hFinalMod : memVal8 r2 dstW % p25519 =
      limbs32Val [p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 7, p 8, p 9, p 10, p 11, p 12, p 13, p 14,
        p 15] % p25519 := by
    have hspRd4 : rt4.mem (BitVec.ofNat 10 (spF + 5)) = p 5 :=
      (hRT4.2.2.2.1 _ (bv10_ne_of_ne hsp5 hd4Hi0 (by omega))).trans (hspRd 5 (by decide))
    have hspRd5 : rt5.mem (BitVec.ofNat 10 (spF + 6)) = p 6 :=
      (hRT5.2.2.2.1 _ (bv10_ne_of_ne hsp6 hd4Hi1 (by omega))).trans
        ((hRT4.2.2.2.1 _ (bv10_ne_of_ne hsp6 hd4Hi0 (by omega))).trans (hspRd 6 (by decide)))
    have e4 := hRT4.2.2.1; rw [hspRd 4 (by decide), h1rx3] at e4
    have e5 := hRT5.2.2.1; rw [hspRd4, (hRT4.2.2.2.2.1 .x27 (by simp)).trans h1rx27] at e5
    have e6 := hRT6.2.2.1
    rw [hspRd5,
      (hRT5.2.2.2.2.1 .x6 (by simp)).trans ((hRT4.2.2.2.2.1 .x6 (by simp)).trans h1rx6)] at e6
    have hr2_03 : ∀ k,
      k < 4 → r2.mem (BitVec.ofNat 10 (dstW + k)) = r1.mem (BitVec.ofNat 10 (dstW + k)) := by
      intro k hk
      have hdk : dstW + k < 1024 := by omega
      rw [hr2M, ite_eq_right_iff.mpr (fun h => absurd h (bv10_ne_of_ne hdk hd7 (by omega))),
        hRT6.2.2.2.1 _ (bv10_ne_of_ne hdk hd4Hi2 (by omega)),
        hRT5.2.2.2.1 _ (bv10_ne_of_ne hdk hd4Hi1 (by omega)),
        hRT4.2.2.2.1 _ (bv10_ne_of_ne hdk hd4Hi0 (by omega))]
    have hr2_4 : r2.mem (BitVec.ofNat 10 (dstW + 4)) = rt4.mem (BitVec.ofNat 10 (dstW + 4 + 0)) :=
      by
      rw [hr2M, ite_eq_right_iff.mpr (fun h => absurd h (bv10_ne_of_ne hd4Hi0 hd7 (by omega))),
        hRT6.2.2.2.1 _ (bv10_ne_of_ne hd4Hi0 hd4Hi2 (by omega)),
        hRT5.2.2.2.1 _ (bv10_ne_of_ne hd4Hi0 hd4Hi1 (by omega)), Nat.add_zero]
    have hr2_5 : r2.mem (BitVec.ofNat 10 (dstW + 5)) = rt5.mem (BitVec.ofNat 10 (dstW + 4 + 1)) :=
      by
      rw [hr2M, ite_eq_right_iff.mpr (fun h => absurd h (bv10_ne_of_ne hd4Hi1 hd7 (by omega))),
        hRT6.2.2.2.1 _ (bv10_ne_of_ne hd4Hi1 hd4Hi2 (by omega)),
          show dstW + 5 = dstW + 4 + 1 by omega]
    have hr2_6 : r2.mem (BitVec.ofNat 10 (dstW + 6)) = rt6.mem (BitVec.ofNat 10 (dstW + 4 + 2)) :=
      by
      rw [hr2M, ite_eq_right_iff.mpr (fun h => absurd h (bv10_ne_of_ne hd4Hi2 hd7 (by omega))),
        show dstW + 6 = dstW + 4 + 2 by omega]
    have hr2_7 : (r2.mem (BitVec.ofNat 10 (dstW + 7))).toNat = rlo31.toNat + (rt6.getR .x5).toNat :=
      by
      rw [hr2M]; simp only [↓reduceIte, BitVec.toNat_add]
      have := hRT6.2.1; rw [Nat.mod_eq_of_lt (by omega)]
    have hspOut := limbs32Val_append
      [r2.mem (BitVec.ofNat 10 (dstW + 0)), r2.mem (BitVec.ofNat 10 (dstW + 1)),
       r2.mem (BitVec.ofNat 10 (dstW + 2)), r2.mem (BitVec.ofNat 10 (dstW + 3))]
      [r2.mem (BitVec.ofNat 10 (dstW + 4)), r2.mem (BitVec.ofNat 10 (dstW + 5)),
       r2.mem (BitVec.ofNat 10 (dstW + 6)), r2.mem (BitVec.ofNat 10 (dstW + 7))]
    have hspLo := limbs32Val_append [p 0, p 1, p 2, p 3] [p 4, p 5, p 6, p 7]
    have hspHi := limbs32Val_append [p 8, p 9, p 10, p 11] [p 12, p 13, p 14, p 15]
    have hspFull := limbs32Val_append
      [p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 7] [p 8, p 9, p 10, p 11, p 12, p 13, p 14, p 15]
    simp only [List.cons_append, List.nil_append, List.length_cons,
      List.length_nil] at hspOut hspLo hspHi hspFull
    have h4 : 32 * (0 + 1 + 1 + 1 + 1) = 128 := by decide
    have h8 : 32 * (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 256 := by decide
    rw [h4] at hspOut hspLo hspHi; rw [h8] at hspFull
    have hTot : memVal8 r2 dstW + rtop.toNat * p25519 =
        limbs32Val [p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 7] +
        38 * limbs32Val [p 8, p 9, p 10, p 11, p 12, p 13, p 14, p 15] := by
      have hL4 : ∀ a0 a1 a2 a3 : BitVec 32, limbs32Val [a0, a1, a2, a3] =
          a0.toNat + 2 ^ 32 * (a1.toNat + 2 ^ 32 * (a2.toNat + 2 ^ 32 * a3.toNat)) :=
            fun a0 a1 a2 a3 => by
        dsimp only [limbs32Val]; simp only [Nat.mul_zero, Nat.add_zero]
      have hOut' : memVal8 r2 dstW =
          limbs32Val [r1.mem (BitVec.ofNat 10 (dstW + 0)), r1.mem (BitVec.ofNat 10 (dstW + 1)),
            r1.mem (BitVec.ofNat 10 (dstW + 2)), r1.mem (BitVec.ofNat 10 (dstW + 3))] +
          2 ^ 128 * ((rt4.mem (BitVec.ofNat 10 (dstW + 4 + 0))).toNat +
            2 ^ 32 * ((rt5.mem (BitVec.ofNat 10 (dstW + 4 + 1))).toNat +
              2 ^ 32 * ((rt6.mem (BitVec.ofNat 10 (dstW + 4 + 2))).toNat +
                2 ^ 32 * (rlo31.toNat + (rt6.getR .x5).toNat)))) := by
        have hmv : memVal8 r2 dstW = limbs32Val
            [r2.mem (BitVec.ofNat 10 (dstW + 0)), r2.mem (BitVec.ofNat 10 (dstW + 1)),
             r2.mem (BitVec.ofNat 10 (dstW + 2)), r2.mem (BitVec.ofNat 10 (dstW + 3)),
             r2.mem (BitVec.ofNat 10 (dstW + 4)), r2.mem (BitVec.ofNat 10 (dstW + 5)),
             r2.mem (BitVec.ofNat 10 (dstW + 6)), r2.mem (BitVec.ofNat 10 (dstW + 7))] := rfl
        rw [hmv, hspOut, hr2_03 0 (by decide), hr2_03 1 (by decide), hr2_03 2 (by decide),
          hr2_03 3 (by decide), hr2_4, hr2_5, hr2_6,
            hL4 (rt4.mem _) (rt5.mem _) (rt6.mem _) (r2.mem _), hr2_7]
      have hLo' : limbs32Val [p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 7] =
          limbs32Val [p 0, p 1, p 2, p 3] +
          2 ^ 128 * ((p 4).toNat +
            2 ^ 32 * ((p 5).toNat + 2 ^ 32 * ((p 6).toNat + 2 ^ 32 * (p 7).toNat))) := by
        rw [hspLo, hL4 (p 4) (p 5) (p 6) (p 7)]
      have hHi' : limbs32Val [p 8, p 9, p 10, p 11, p 12, p 13, p 14, p 15] =
          limbs32Val [p 8, p 9, p 10, p 11] +
          2 ^ 128 * ((p 12).toNat +
            2 ^ 32 * ((p 13).toNat + 2 ^ 32 * ((p 14).toNat + 2 ^ 32 * (p 15).toNat))) := by
        rw [hspHi, hL4 (p 12) (p 13) (p 14) (p 15)]
      rw [hOut', hLo', hHi']
      exact feMul_red_tail_arith (2 ^ 128) (2 ^ 32)
        (2 ^ 31) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p25519
        h1rsum' e4 e5 e6 hRPF2 (feMul_rtop_p25519 rtop.toNat)
    have hmodEq : ∀ A B : Nat, (A + 38 * B) % p25519 = (A + 2 ^ 256 * B) % p25519 := fun A B => by
      rw [Nat.add_mod A (38 * B), Nat.add_mod A (2 ^ 256 * B), Nat.mul_mod 38,
        Nat.mul_mod (2 ^ 256),
        feMul_256_mod_p25519]
    rw [← Nat.add_mul_mod_self_right (memVal8 r2 dstW) rtop.toNat p25519, hTot, hspFull]
    exact hmodEq _ _
  refine ⟨{ r2 with pc := retPc }, hRTail.trans hRet, rfl, hFinalMod,
    fun addr ha => by
      have hne7 : addr ≠ BitVec.ofNat 10 (dstW + 7) := fun he => by
        subst he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd7] at ha; omega
      rw [mem_with_pc, hr2M]
      simp only [hne7, ↓reduceIte]
      rw [hRT6.2.2.2.1 addr (fun he => by
        subst he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd4Hi2] at ha; omega),
        hRT5.2.2.2.1 addr (fun he => by
          subst he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd4Hi1] at ha; omega),
        hRT4.2.2.2.1 addr (fun he => by
          subst he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd4Hi0] at ha; omega)],
    by rw [getR_with_pc, hr2R .x2]; rfl,
    by rw [getR_with_pc, hr2R .x1]; simp only [reduceCtorEq, ↓reduceIte, hRT6x1],
    by rw [getR_with_pc, hr2R .x10]; simp only [reduceCtorEq, ↓reduceIte],
    by rw [f0_with_pc, hr2]; dsimp only [execOpsPure, execOpPure]; simp only [f0_setR, f0_writeMem,
      hRT6.2.2.2.2.2.1, hRT5.2.2.2.2.2.1, hRT4.2.2.2.2.2.1],
    by rw [f1_with_pc, hr2]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR, f1_writeMem,
      hRT6.2.2.2.2.2.2.1, hRT5.2.2.2.2.2.2.1, hRT4.2.2.2.2.2.2.1],
    by rw [f2_with_pc, hr2]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR, f2_writeMem,
      hRT6.2.2.2.2.2.2.2.1, hRT5.2.2.2.2.2.2.2.1, hRT4.2.2.2.2.2.2.2.1],
    by rw [f3_with_pc, hr2]; dsimp only [execOpsPure, execOpPure]; simp only [f3_setR, f3_writeMem,
      hRT6.2.2.2.2.2.2.2.2, hRT5.2.2.2.2.2.2.2.2, hRT4.2.2.2.2.2.2.2.2]⟩


/-- Phase 3 of `fe_mul` (`0x304 -> retPc`): reduces the 512-bit product in `spF[0..11]` +
`(x5, x6, x7, x26)` modulo `p25519 = 2^255 - 19` into `dstW[0..7]` and restores `a0`, `sp`, `ra`. -/
private theorem core1_fe_mul_reduce (cid : CoreId) (s2 : FastState)
    (spF dstW : Nat) (retPc : BitVec 32)
    (hspLo : 966 ≤ spF) (hspHi : spF + 12 ≤ 1024)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024) (hdDisj : spF + 12 ≤ dstW)
    (hpc : s2.pc = 0x00000304#32)
    (hsp : s2.getR .x2 = BitVec.ofNat 32 (4 * spF))
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (hf2 : s2.f2.entries = [BitVec.ofNat 32 (4 * dstW), retPc]) :
    ∃ r2, Core1Pure cid mulReducePcs s2 r2 ∧
      r2.pc = retPc ∧
      memVal8 r2 dstW % p25519 =
        limbs32Val [s2.mem (BitVec.ofNat 10 (spF + 0)), s2.mem (BitVec.ofNat 10 (spF + 1)),
          s2.mem (BitVec.ofNat 10 (spF + 2)), s2.mem (BitVec.ofNat 10 (spF + 3)),
          s2.mem (BitVec.ofNat 10 (spF + 4)), s2.mem (BitVec.ofNat 10 (spF + 5)),
          s2.mem (BitVec.ofNat 10 (spF + 6)), s2.mem (BitVec.ofNat 10 (spF + 7)),
          s2.mem (BitVec.ofNat 10 (spF + 8)), s2.mem (BitVec.ofNat 10 (spF + 9)),
          s2.mem (BitVec.ofNat 10 (spF + 10)), s2.mem (BitVec.ofNat 10 (spF + 11)),
          s2.getR .x5, s2.getR .x6, s2.getR .x7, s2.getR .x26] % p25519 ∧
      (∀ addr : BitVec 10, addr.toNat < dstW ∨ dstW + 8 ≤ addr.toNat → r2.mem addr = s2.mem addr) ∧
      r2.getR .x2 = BitVec.ofNat 32 (4 * (spF + 12)) ∧
      r2.getR .x1 = retPc ∧ r2.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧
      r2.f0 = s2.f0 ∧ r2.f1 = s2.f1 ∧ r2.f2.entries = [] ∧ r2.f3 = s2.f3 := by
  let p (i : Nat) : BitVec 32 :=
    if i < 12 then s2.mem (BitVec.ofNat 10 (spF + i))
    else if i = 12 then s2.getR .x5
    else if i = 13 then s2.getR .x6
    else if i = 14 then s2.getR .x7
    else s2.getR .x26
  have hR2a : s2.f2.readable = true := by simp [BioFifo.readable, hf2]
  have hPop2a : s2.f2.pop = (BitVec.ofNat 32 (4 * dstW),
      BioFifo.mk [retPc] (BitVec.ofNat 32 (4 * dstW))) := by simp [BioFifo.pop, hf2]
  have hR2b : (BioFifo.mk [retPc] (BitVec.ofNat 32 (4 * dstW))).readable = true := by
    simp [BioFifo.readable]
  have hPop2b : (BioFifo.mk [retPc] (BitVec.ofNat 32 (4 * dstW))).pop = (retPc,
    BioFifo.mk [] retPc) := by
    simp [BioFifo.pop]
  have hRP1aR : opsReady ed25519_1core.imageBytes mulRedPreOps1a s2 := by
    dsimp only [mulRedPreOps1a, opsReady, execOpPure, fastOpReady]
    simp only [getFifo_2, f2_setR, hR2a, and_self]
  obtain ⟨r0a1, hr0a1⟩ : ∃ x, x = execOpsPure mulRedPreOps1a s2 := ⟨_, rfl⟩
  have hr0a1R : ∀ r, r0a1.getR r =
      if r = .x7 then 38#32 else if r = .x10 then BitVec.ofNat 32 (4 * dstW)
      else if r = .x6 then p 14 else if r = .x27 then p 13 else if r = .x3 then p 12
      else s2.getR r := fun r => by
    rw [hr0a1]; dsimp only [mulRedPreOps1a, execOpsPure, execOpPure, p]
    simp only [core1_getR_setR_ite, getR_setFifo, getFifo_2, f2_setR, core1_getR_x0,
      BitVec.zero_add,
      reduceCtorEq, ↓reduceIte, hPop2a]
    cases r <;> rfl
  have hr0a1F : r0a1.mem = s2.mem ∧ r0a1.f0 = s2.f0 ∧ r0a1.f1 = s2.f1 ∧
      r0a1.f2 = BioFifo.mk [retPc] (BitVec.ofNat 32 (4 * dstW)) ∧ r0a1.f3 = s2.f3 := by
    rw [hr0a1]; dsimp only [mulRedPreOps1a, execOpsPure, execOpPure]
    simp only [mem_setR, mem_setFifo, f0_setR, f1_setR, f2_setR, f3_setR,
      f0_setFifo_2, f1_setFifo_2, f2_setFifo_2, f3_setFifo_2, getFifo_2, hPop2a, and_self]
  have hRP1bR : opsReady ed25519_1core.imageBytes mulRedPreOps1b r0a1 := by
    dsimp only [mulRedPreOps1b, opsReady, execOpPure, fastOpReady]
    have hl7 := bv32_lw_ready spF 28 (by omega) rfl
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hr0a1R .x2, hsp, hl7.1, hl7.2,
      and_self]
  obtain ⟨r0a, hr0a⟩ : ∃ x, x = execOpsPure mulRedPreOps1b r0a1 := ⟨_, rfl⟩
  let p7 := p 7; let p15 := p 15
  let rlo := p15 * 38#32; let rhi := rvMulhu p15 38#32
  let rs := p7 + rlo; let rh := rhi + (if rs < rlo then 1#32 else 0#32)
  let rtop := (rh <<< 1) ||| (rs >>> 31); let rlo31 := (rs <<< 1) >>> 1
  have hRPF : rtop.toNat ≤ 77 ∧ rlo31.toNat < 2 ^ 31 ∧ (rtop * 19#32).toNat = 19 * rtop.toNat ∧
      p7.toNat + 38 * p15.toNat = rlo31.toNat + 2 ^ 31 * rtop.toNat :=
    feMul_red_prefold_exact p7 p15
  have hIdxSp7 : (BitVec.ofNat 32 (4 * spF) + 28#32).extractLsb' 2 10 = BitVec.ofNat 10 (spF + 7) :=
    extractWordIdx_add spF 7 (by omega)
  have hr0aR : ∀ r, r0a.getR r =
      if r = .x5 then rh else if r = .x8 then if rs < rlo then 1#32 else 0#32
      else if r = .x14 then rs else if r = .x15 then rlo
      else if r = .x7 then 38#32 else if r = .x10 then BitVec.ofNat 32 (4 * dstW)
      else if r = .x6 then p 14 else if r = .x27 then p 13 else if r = .x3 then p 12
      else s2.getR r := fun r => by
    rw [hr0a]; dsimp only [mulRedPreOps1b, execOpsPure, execOpPure, rlo, rhi, rs, rh, p7, p15, p]
    simp only [core1_getR_setR_ite, mem_setR, reduceCtorEq, ↓reduceIte,
      hr0a1F.1, hr0a1R .x26, hr0a1R .x7, hr0a1R .x2, hsp, hIdxSp7]
    rw [hr0a1R r]; cases r <;> rfl
  have hr0aF : r0a.mem = s2.mem ∧ r0a.f0 = s2.f0 ∧ r0a.f1 = s2.f1 ∧
      r0a.f2 = BioFifo.mk [retPc] (BitVec.ofNat 32 (4 * dstW)) ∧ r0a.f3 = s2.f3 := by
    rw [hr0a]; dsimp only [mulRedPreOps1b, execOpsPure, execOpPure]
    simp only [mem_setR, f0_setR, f1_setR, f2_setR, f3_setR,
      hr0a1F.1, hr0a1F.2.1, hr0a1F.2.2.1, hr0a1F.2.2.2.1, hr0a1F.2.2.2.2, and_self]
  have hRP2aR : opsReady ed25519_1core.imageBytes mulRedPreOps2a r0a := by
    dsimp only [mulRedPreOps2a, opsReady, execOpPure, fastOpReady]
    simp only [getFifo_2, hr0aF.2.2.2.1, hR2b, and_self]
  obtain ⟨r0b, hr0b⟩ : ∃ x, x = execOpsPure mulRedPreOps2a r0a := ⟨_, rfl⟩
  have hr0bR : ∀ r, r0b.getR r =
      if r = .x5 then rtop else if r = .x14 then rs <<< 1
      else if r = .x13 then rs >>> 31 else if r = .x1 then retPc else r0a.getR r := fun r => by
    rw [hr0b]; dsimp only [mulRedPreOps2a, execOpsPure, execOpPure, rtop]
    simp only [core1_getR_setR_ite, getR_setFifo, getFifo_2, hr0aF.2.2.2.1, hPop2b,
      reduceCtorEq, ↓reduceIte, hr0aR .x14, hr0aR .x5]
    cases r <;> rfl
  have hr0bMF : r0b.mem = s2.mem ∧ r0b.f0 = s2.f0 ∧ r0b.f1 = s2.f1 ∧ r0b.f2.entries = [] ∧
    r0b.f3 = s2.f3 := by
    rw [hr0b]; dsimp only [mulRedPreOps2a, execOpsPure, execOpPure]
    simp only [mem_setR, mem_setFifo, f0_setR, f1_setR, f2_setR, f3_setR,
      f0_setFifo_2, f1_setFifo_2, f2_setFifo_2, f3_setFifo_2, getFifo_2,
      hr0aF.1, hr0aF.2.1, hr0aF.2.2.1, hr0aF.2.2.2.1, hr0aF.2.2.2.2, hPop2b, and_self]
  have hRP2bR : opsReady ed25519_1core.imageBytes mulRedPreOps2b r0b := by
    dsimp only [mulRedPreOps2b, opsReady, execOpPure, fastOpReady]; trivial
  have hRPre := Core1Pure.of_straight cid core1MulRedPreBlk 0x304 0x33e
    (((mulRedPreOps1a ++ mulRedPreOps1b) ++ mulRedPreOps2a) ++ mulRedPreOps2b) s2
    cert_redpre.1 cert_redpre.2.1 cert_redpre.2.2 hpc
    (by simp only [opsReady_append, execOpsPure_append, ← hr0a1, ← hr0a, ← hr0b]
        exact ⟨⟨⟨hRP1aR, hRP1bR⟩, hRP2aR⟩, hRP2bR⟩)
  obtain ⟨r0, hr0⟩ : ∃ x, x = execOpsPure mulRedPreOps2b r0b := ⟨_, rfl⟩
  replace hRPre : Core1Pure cid (fastBlockPcs core1MulRedPreBlk) s2
    { r0 with pc := BitVec.ofNat 32 0x33e } :=
    hRPre.castPost (by rw [execOpsPure_append, execOpsPure_append, execOpsPure_append,
      ← hr0a1, ← hr0a, ← hr0b, ← hr0])
  have hr0R : ∀ r, r0.getR r =
      if r = .x8 then 2#32 else if r = .x12 then rlo31
      else if r = .x11 then BitVec.ofNat 32 (4 * spF)
      else if r = .x5 then rtop * 19#32 else if r = .x14 then rlo31
      else if r = .x15 then 19#32 else if r = .x13 then rs >>> 31
      else if r = .x1 then retPc else r0a.getR r := fun r => by
    rw [hr0]; dsimp only [mulRedPreOps2b, execOpsPure, execOpPure, rlo31]
    simp only [core1_getR_setR_ite, core1_getR_x0, BitVec.zero_add, reduceCtorEq, ↓reduceIte,
      hr0bR .x14, hr0bR .x5, hr0bR .x2, hr0aR .x2, hsp]
    rw [hr0bR r]; cases r <;> rfl
  have hr0MF : r0.mem = s2.mem ∧ r0.f0 = s2.f0 ∧ r0.f1 = s2.f1 ∧ r0.f2.entries = [] ∧
    r0.f3 = s2.f3 := by
    rw [hr0]; dsimp only [mulRedPreOps2b, execOpsPure, execOpPure]
    simp only [mem_setR, f0_setR, f1_setR, f2_setR, f3_setR,
      hr0bMF.1, hr0bMF.2.1, hr0bMF.2.2.1, hr0bMF.2.2.2.1, hr0bMF.2.2.2.2, and_self]
  let rPsum (m : BitVec 10 → BitVec 32) (n : Nat) : Nat :=
    limbs32Val ((List.range n).map fun i => m (BitVec.ofNat 10 (dstW + i)))
  let pLoSum (n : Nat) : Nat := limbs32Val ((List.range n).map fun i => p i)
  let pHiSum (n : Nat) : Nat := limbs32Val ((List.range n).map fun i => p (8 + i))
  let InvR : Nat → FastState → Prop := fun k s =>
    k ≤ 2 ∧
    s.pc = BitVec.ofNat 32 (if k = 2 then 0x382 else 0x33e) ∧
    s.getR .x10 = BitVec.ofNat 32 (4 * (dstW + 2 * k)) ∧
    s.getR .x11 = BitVec.ofNat 32 (4 * (spF + 2 * k)) ∧
    s.getR .x8 = BitVec.ofNat 32 (2 - k) ∧
    (s.getR .x5).toNat ≤ 1463 ∧
    rPsum s.mem (2 * k) + 2 ^ (32 * (2 * k)) * (s.getR .x5).toNat =
      pLoSum (2 * k) + 38 * pHiSum (2 * k) + 19 * rtop.toNat ∧
    (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 2 * k ≤ a.toNat → s.mem a = s2.mem a) ∧
    s.getR .x2 = BitVec.ofNat 32 (4 * spF) ∧ s.getR .x1 = retPc ∧
    s.getR .x3 = p 12 ∧ s.getR .x27 = p 13 ∧ s.getR .x6 = p 14 ∧
    s.getR .x7 = 38#32 ∧ s.getR .x12 = rlo31 ∧
    s.f0 = s2.f0 ∧ s.f1 = s2.f1 ∧ s.f2.entries = [] ∧ s.f3 = s2.f3
  have hStepR : ∀ k s, k < 2 → InvR k s →
      ∃ s',
        Core1Pure cid (fastBlockPcs core1MulRed2xBlk ++ [0x00000380#32]) s s' ∧ InvR (k + 1) s' :=
        by
    intro k s hkLt ⟨_, hspc, hs10, hs11, hs8, hs5le, hsum, hfm, hs2, hs1, hs3, hs27, hs6, hs7, hs12,
      hsf0, hsf1, hsf2, hsf3⟩
    have hpc0 : s.pc = BitVec.ofNat 32 0x33e := by simp [show k ≠ 2 by omega] at hspc; exact hspc
    have hA := execOpsPure_core1RedBA s (dstW + 2 * k) (spF + 2 * k) 0 false hs10 hs11 hs7 hs5le
      (by omega) (by omega) (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at hA
    obtain ⟨sa, hsa⟩ : ∃ x, x = execOpsPure (core1RedBOps 0) s := ⟨_, rfl⟩
    rw [← hsa] at hA
    have hB := execOpsPure_core1RedBA sa (dstW + 2 * k) (spF + 2 * k) 1 true
      ((hA.2.2.2.2.1 .x10 (by simp)).trans hs10) ((hA.2.2.2.2.1 .x11 (by simp)).trans hs11)
      ((hA.2.2.2.2.1 .x7 (by simp)).trans hs7) (by omega) (by omega) (by omega) (by omega)
    simp only [↓reduceIte] at hB
    obtain ⟨sb, hsb⟩ : ∃ x, x = execOpsPure (core1RedAOps 1) sa := ⟨_, rfl⟩
    rw [← hsb] at hB
    have hR2xReady : opsReady ed25519_1core.imageBytes mulRed2xOps s := by
      dsimp only [mulRed2xOps]; simp only [opsReady_append, execOpsPure_append, ← hsa, ← hsb]
      exact ⟨⟨hA.1, hB.1⟩, by simp [opsReady, fastOpReady]⟩
    have hExecR := Core1Pure.of_straight cid core1MulRed2xBlk 0x33e 0x380 mulRed2xOps s
      cert_red2x.1 cert_red2x.2.1 cert_red2x.2.2 hpc0 hR2xReady
    obtain ⟨sc, hsc⟩ : ∃ x,
      x = execOpsPure [.addi .x11 .x11 8#32, .addi .x10 .x10 8#32,
      .addi .x8 .x8 0xffffffff#32] sb := ⟨_, rfl⟩
    replace hExecR : Core1Pure cid (fastBlockPcs core1MulRed2xBlk) s
      { sc with pc := BitVec.ofNat 32 0x380 } :=
      hExecR.castPost (by dsimp only [mulRed2xOps]; rw [execOpsPure_append, execOpsPure_append,
        ← hsa, ← hsb, ← hsc])
    have hp10 : BitVec.ofNat 32 (4 * (dstW + 2 * k)) + 8#32 =
      BitVec.ofNat 32 (4 * (dstW + 2 * (k + 1))) := by
      simpa [show dstW + 2 * k + 2 =
        dstW + 2 * (k + 1) by omega] using bv32_ptr_add (dstW + 2 * k) 2 (by omega)
    have hp11 : BitVec.ofNat 32 (4 * (spF + 2 * k)) + 8#32 =
      BitVec.ofNat 32 (4 * (spF + 2 * (k + 1))) := by
      simpa [show spF + 2 * k + 2 =
        spF + 2 * (k + 1) by omega] using bv32_ptr_add (spF + 2 * k) 2 (by omega)
    have h8' : BitVec.ofNat 32 (2 - k) + 0xffffffff#32 = BitVec.ofNat 32 (2 - (k + 1)) :=
      bv32_dec_ofNat _ _ (by omega) (by omega)
    have hscR : ∀ r, sc.getR r =
        if r = .x8 then BitVec.ofNat 32 (2 - (k + 1))
        else if r = .x10 then BitVec.ofNat 32 (4 * (dstW + 2 * (k + 1)))
        else if r = .x11 then BitVec.ofNat 32 (4 * (spF + 2 * (k + 1)))
        else sb.getR r := fun r => by
      rw [hsc]; dsimp only [execOpsPure, execOpPure]
      have hb10 := (hB.2.2.2.2.1 .x10 (by simp)).trans ((hA.2.2.2.2.1 .x10 (by simp)).trans hs10)
      have hb11 := (hB.2.2.2.2.1 .x11 (by simp)).trans ((hA.2.2.2.2.1 .x11 (by simp)).trans hs11)
      have hb8 := (hB.2.2.2.2.1 .x8 (by simp)).trans ((hA.2.2.2.2.1 .x8 (by simp)).trans hs8)
      simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hb10, hb11, hb8, hp10, hp11, h8']
    have hscM : sc.mem = sb.mem := by
      rw [hsc]; dsimp only [execOpsPure, execOpPure]; simp only [mem_setR]
    have hBr := Core1Pure.of_step cid 0x380 (.bne .x8 .x0 0xffffffbe#32) 2
      { sc with pc := BitVec.ofNat 32 0x380 } cert_c9 rfl rfl trivial
    have hBrEq : execFastOp cid {} (.bne .x8 .x0 0xffffffbe#32) 2
      { sc with pc := BitVec.ofNat 32 0x380 } =
        { sc with pc := BitVec.ofNat 32 (if k + 1 = 2 then 0x382 else 0x33e) } := by
      dsimp only [execFastOp]; rw [getR_with_pc, getR_with_pc, hscR .x8, core1_getR_x0]
      by_cases hlast : k + 1 = 2
      · simp only [hlast, Nat.sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        cases sc
        rfl
      · have hne := bv32_ofNat_ne_zero (2 - (k + 1)) (by omega) (by omega)
        simp only [hlast, ↓reduceIte, bne_iff_ne, ne_eq, hne, not_false_eq_true]; cases sc; rfl
    rw [hBrEq] at hBr
    have hStepSum : rPsum sc.mem (2 * (k + 1)) + 2 ^ (32 * (2 * (k + 1))) * (sc.getR .x5).toNat =
        pLoSum (2 * (k + 1)) + 38 * pHiSum (2 * (k + 1)) + 19 * rtop.toNat := by
      have hrec : ∀ (f : Nat → BitVec 32) n,
          limbs32Val ((List.range (n + 1)).map f) =
            limbs32Val ((List.range n).map f) + 2 ^ (32 * n) * (f n).toNat := by
        intro f n
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, limbs32Val_append,
          List.length_map, List.length_range]; dsimp only [limbs32Val]; simp
      have hsc_lo : rPsum sc.mem (2 * k) = rPsum s.mem (2 * k) := by
        dsimp only [rPsum]
        congr 1
        apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        rw [hscM, hB.2.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega)),
          hA.2.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega))]
      have hsc_k0 : sc.mem (BitVec.ofNat 10 (dstW + 2 * k)) =
        sa.mem (BitVec.ofNat 10 (dstW + 2 * k + 0)) := by
        rw [hscM, hB.2.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega)), Nat.add_zero]
      have hsc_k1 : sc.mem (BitVec.ofNat 10 (dstW + (2 * k + 1))) =
        sb.mem (BitVec.ofNat 10 (dstW + 2 * k + 1)) := by
        rw [hscM, Nat.add_assoc]
      have hspRd : ∀ t, t < 12 → s.mem (BitVec.ofNat 10 (spF + t)) = p t := fun t ht => by
        rw [hfm _ (by left; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
        simp [p, ht]
      have hspRdA : ∀ t, t < 12 → sa.mem (BitVec.ofNat 10 (spF + t)) = p t := fun t ht =>
        (hA.2.2.2.1 _ (bv10_ne_of_ne (by omega) (by omega) (by omega))).trans (hspRd t ht)
      have eA := hA.2.2.1
      rw [show spF + 2 * k + 0 = spF + (2 * k) by omega,
        show spF + 2 * k + 8 + 0 = spF + (8 + 2 * k) by omega,
        hspRd (2 * k) (by omega), hspRd (8 + 2 * k) (by omega)] at eA
      have eB := hB.2.2.1
      rw [show spF + 2 * k + 1 = spF + (2 * k + 1) by omega,
        show spF + 2 * k + 8 + 1 = spF + (8 + (2 * k + 1)) by omega,
        hspRdA (2 * k + 1) (by omega), hspRdA (8 + (2 * k + 1)) (by omega)] at eB
      have hsc5 : sc.getR .x5 = sb.getR .x5 := by rw [hscR .x5]; rfl
      dsimp only [rPsum] at hsc_lo
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      dsimp only [rPsum, pLoSum, pHiSum]
      rw [hrec _ (2 * k + 1), hrec _ (2 * k + 1), hrec _ (2 * k + 1),
        hrec _ (2 * k), hrec _ (2 * k), hrec _ (2 * k), hsc_lo, hsc_k0, hsc_k1, hsc5]
      have hpA : 2 ^ (32 * (2 * k)) * 2 ^ 32 = 2 ^ (32 * (2 * k + 1)) := by
        rw [← Nat.pow_add]; congr 1
      have hpB : 2 ^ (32 * (2 * k + 1)) * 2 ^ 32 = 2 ^ (32 * (2 * k + 1 + 1)) := by
        rw [← Nat.pow_add]; congr 1
      have hA' := congrArg (2 ^ (32 * (2 * k)) * ·) eA
      have hB' := congrArg (2 ^ (32 * (2 * k + 1)) * ·) eB
      rw [Nat.mul_add (2 ^ _), Nat.mul_add (2 ^ _), Nat.mul_add (2 ^ _),
        ← Nat.mul_assoc (2 ^ _) (2 ^ 32), hpA] at hA'
      rw [Nat.mul_add (2 ^ _), Nat.mul_add (2 ^ _), Nat.mul_add (2 ^ _),
        ← Nat.mul_assoc (2 ^ _) (2 ^ 32), hpB] at hB'
      rw [Nat.mul_add 38, Nat.mul_add 38, Nat.mul_left_comm 38, Nat.mul_left_comm 38]
      have hsum' : limbs32Val ((List.range (2 * k)).map fun i =>
        s.mem (BitVec.ofNat 10 (dstW + i))) +
          2 ^ (32 * (2 * k)) * (s.getR .x5).toNat =
          limbs32Val ((List.range (2 * k)).map fun i => p i) +
          38 * limbs32Val ((List.range (2 * k)).map fun i => p (8 + i)) + 19 * rtop.toNat := hsum
      omega
    have hKeep : ∀ r, r ∈ [.x2, .x1, .x3, .x27, .x6, .x7, .x12] → sc.getR r = s.getR r := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (rw [hscR]; simp only [reduceCtorEq, ↓reduceIte]
         exact (hB.2.2.2.2.1 _ (by simp)).trans (hA.2.2.2.2.1 _ (by simp)))
    refine ⟨{ sc with pc := BitVec.ofNat 32 (if k + 1 = 2 then 0x382 else 0x33e) },
      hExecR.trans hBr, by omega, rfl,
      by rw [getR_with_pc, hscR .x10]; rfl, by rw [getR_with_pc, hscR .x11]; rfl,
      by rw [getR_with_pc, hscR .x8]; rfl,
      by simp only [getR_with_pc, hscR .x5, reduceCtorEq, ↓reduceIte]; have := hB.2.1; omega,
      by rw [mem_with_pc, getR_with_pc]; exact hStepSum,
      fun a ha => by
        rw [mem_with_pc, hscM, hB.2.2.2.1 a (fun he => by
          subst he
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + 2 * k + 1 < 1024)] at ha
          omega),
          hA.2.2.2.1 a (fun he => by
            subst he
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + 2 * k + 0 < 1024)] at ha
            omega)]
        exact hfm a (by omega),
      by rw [getR_with_pc, hKeep .x2 (by simp)]; exact hs2,
      by rw [getR_with_pc, hKeep .x1 (by simp)]; exact hs1,
      by rw [getR_with_pc, hKeep .x3 (by simp)]; exact hs3,
      by rw [getR_with_pc, hKeep .x27 (by simp)]; exact hs27,
      by rw [getR_with_pc, hKeep .x6 (by simp)]; exact hs6,
      by rw [getR_with_pc, hKeep .x7 (by simp)]; exact hs7,
      by rw [getR_with_pc, hKeep .x12 (by simp)]; exact hs12,
      by rw [f0_with_pc, hsc]; dsimp only [execOpsPure, execOpPure]; simp only [f0_setR,
        hB.2.2.2.2.2.1, hA.2.2.2.2.2.1, hsf0],
      by rw [f1_with_pc, hsc]; dsimp only [execOpsPure, execOpPure]; simp only [f1_setR,
        hB.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.1, hsf1],
      by rw [f2_with_pc, hsc]; dsimp only [execOpsPure, execOpPure]; simp only [f2_setR,
        hB.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1, hsf2],
      by rw [f3_with_pc, hsc]; dsimp only [execOpsPure, execOpPure]; simp only [f3_setR,
        hB.2.2.2.2.2.2.2.2, hA.2.2.2.2.2.2.2.2, hsf3]⟩
  have hInvR0 : InvR 0 { r0 with pc := BitVec.ofNat 32 0x33e } := by
    refine ⟨by decide, rfl,
      by simp only [getR_with_pc, hr0R .x10, hr0aR .x10, reduceCtorEq, ↓reduceIte, Nat.mul_zero,
        Nat.add_zero],
      by simp only [getR_with_pc, hr0R .x11, reduceCtorEq, ↓reduceIte, Nat.mul_zero, Nat.add_zero],
      by rw [getR_with_pc, hr0R .x8]; rfl,
      by simp only [getR_with_pc, hr0R .x5, reduceCtorEq, ↓reduceIte, hRPF.2.2.1]; have :=
        hRPF.1; omega,
      by dsimp only [rPsum, pLoSum, pHiSum, List.range, List.range.loop, List.map, limbs32Val]
         simp only [getR_with_pc, hr0R .x5, reduceCtorEq, ↓reduceIte, hRPF.2.2.1]; omega,
      fun _ _ => by rw [mem_with_pc, hr0MF.1],
      by simp only [getR_with_pc, hr0R .x2, hr0aR .x2, reduceCtorEq, ↓reduceIte, hsp],
      by simp only [getR_with_pc, hr0R .x1, reduceCtorEq, ↓reduceIte],
      by simp only [getR_with_pc, hr0R .x3, hr0aR .x3, reduceCtorEq, ↓reduceIte],
      by simp only [getR_with_pc, hr0R .x27, hr0aR .x27, reduceCtorEq, ↓reduceIte],
      by simp only [getR_with_pc, hr0R .x6, hr0aR .x6, reduceCtorEq, ↓reduceIte],
      by simp only [getR_with_pc, hr0R .x7, hr0aR .x7, reduceCtorEq, ↓reduceIte],
      by simp only [getR_with_pc, hr0R .x12, reduceCtorEq, ↓reduceIte],
      hr0MF.2.1, hr0MF.2.2.1, hr0MF.2.2.2.1, hr0MF.2.2.2.2⟩
  have hIterR : ∀ n, n ≤ 2 → ∃ s',
      Core1Pure cid ((List.range n).flatMap (fun _ =>
        fastBlockPcs core1MulRed2xBlk ++ [0x00000380#32]))
        { r0 with pc := BitVec.ofNat 32 0x33e } s' ∧ InvR n s' := by
    intro n hn; induction n with
    | zero => exact ⟨_, Core1Pure.refl _ _, hInvR0⟩
    | succ m ih =>
      have ⟨sm, hexm, him⟩ := ih (by omega)
      have ⟨sm1, hexm1, him1⟩ := hStepR m sm (by omega) him
      refine ⟨sm1, ?_, him1⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hexm.trans hexm1
  have ⟨r1, hLoopR, _, h1rpc, h1rx10, _, _, h1rx5le, h1rsum, h1rfm, h1rx2, h1rx1,
    h1rx3, h1rx27, h1rx6, h1rx7, h1rx12, h1rf0, h1rf1, h1rf2, h1rf3⟩ := hIterR 2 (Nat.le_refl 2)
  have h1rsum' : limbs32Val [r1.mem (BitVec.ofNat 10 (dstW + 0)),
    r1.mem (BitVec.ofNat 10 (dstW + 1)),
      r1.mem (BitVec.ofNat 10 (dstW + 2)), r1.mem (BitVec.ofNat 10 (dstW + 3))] +
      2 ^ 128 * (r1.getR .x5).toNat =
      limbs32Val [p 0, p 1, p 2, p 3] + 38 * limbs32Val [p 8, p 9, p 10, p 11] + 19 * rtop.toNat :=
        by
    rw [show 32 * (2 * 2) = 128 by decide] at h1rsum
    simpa only [rPsum, pLoSum, pHiSum, List.range, List.range.loop, List.map,
      Nat.add_zero] using h1rsum
  have hspRd : ∀ t, t < 12 → r1.mem (BitVec.ofNat 10 (spF + t)) = p t := fun t ht => by
    rw [h1rfm _ (by left; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
    simp [p, ht]
  have ⟨r2, hTail, h2pc, h2mod, h2fm, h2x2, h2x1, h2x10, h2f0, h2f1, h2f2, h2f3⟩ :=
    core1_fe_mul_red_tail cid r1 spF dstW retPc p rtop rlo31 hspLo hspHi hdLo hdHi hdDisj hretAl
      hRPF.2.1 hRPF.2.2.2 (by simpa using h1rpc) h1rx10 h1rx5le h1rsum' hspRd
      h1rx2 h1rx1 h1rx3 h1rx27 h1rx6 h1rx7 h1rx12
  refine ⟨r2, ?_, h2pc,
    by dsimp only [p] at h2mod; simpa only [Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte] using h2mod,
    fun addr ha => (h2fm addr (by omega)).trans (h1rfm addr (by omega)),
    h2x2, h2x1, h2x10, h2f0.trans h1rf0, h2f1.trans h1rf1, by rw [h2f2]; exact h1rf2,
      h2f3.trans h1rf3⟩
  have hEqPcs : (fastBlockPcs core1MulRedPreBlk ++
      (List.range 2).flatMap (fun _ => fastBlockPcs core1MulRed2xBlk ++ [0x00000380#32])) ++
      (fastBlockPcs core1MulRedTailBlk ++ [0x000003de#32]) = mulReducePcs := by
    dsimp only [mulReducePcs]; exact (List.append_assoc _ _ _).symm
  exact hEqPcs ▸ ((hRPre.trans hLoopR).trans hTail)

/-! ## 5. Top-Level `fe_mul`, `fe_mul_ip`, and `fe_sqr` Specifications -/

theorem core1_fe_mul_spec (cid : CoreId) (fs : FastState)
    (spW dstW src1W src2W : Nat) (retPc : BitVec 32)
    (hspLo : 966 + 12 ≤ spW) (hspHi : spW ≤ 1024)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024) (hdDisj : spW ≤ dstW)
    (hs1Hi : src1W + 8 ≤ 1024) (hs1Disj : spW ≤ src1W ∨ src1W + 8 ≤ spW - 12)
    (hs2Hi : src2W + 8 ≤ 1024) (hs2Disj : spW ≤ src2W ∨ src2W + 8 ≤ spW - 12)
    (hpc : fs.pc = 0x000000ec#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * spW))
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha1 : fs.getR .x11 = BitVec.ofNat 32 (4 * src1W))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * src2W))
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc)
    (hf2 : fs.f2.entries = []) :
    ∃ fs', Core1Pure cid feMulPcs fs fs' ∧
      fs'.pc = retPc ∧
      memVal8 fs' dstW % p25519 = feMul (memVal8 fs src1W) (memVal8 fs src2W) ∧
      (∀ a : BitVec 10, (a.toNat < spW - 12 ∨ spW ≤ a.toNat) →
        (a.toNat < dstW ∨ dstW + 8 ≤ a.toNat) → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x10 = fs.getR .x10 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  let spF := spW - 12
  have hspF : spF + 12 = spW := by omega
  have ⟨s1, h1, h1pc, h1sp, h1a1, h1a2, h1Val, h1Fm, h1f0, h1f1, h1f2, h1f3⟩ :=
    core1_fe_mul_pass1 cid fs spF dstW src1W src2W retPc (by omega) (by omega)
      hs1Hi (by omega) hs2Hi (by omega) hpc (by rwa [hspF]) ha0 ha1 ha2 hra hf2
  have hS1eq : memVal8 s1 src1W = memVal8 fs src1W :=
    @memVal8_frame s1 fs src1W spF (spF + 8) hs1Hi (by omega) h1Fm
  have hS2eq : memVal8 s1 src2W = memVal8 fs src2W :=
    @memVal8_frame s1 fs src2W spF (spF + 8) hs2Hi (by omega) h1Fm
  have hS1lo : ∀ k,
    k < 4 → s1.mem (BitVec.ofNat 10 (src1W + k)) = fs.mem (BitVec.ofNat 10 (src1W + k)) :=
    fun k hk => h1Fm _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have h1Val' : limbs32Val [s1.mem (BitVec.ofNat 10 (spF + 0)), s1.mem (BitVec.ofNat 10 (spF + 1)),
      s1.mem (BitVec.ofNat 10 (spF + 2)), s1.mem (BitVec.ofNat 10 (spF + 3)),
      s1.mem (BitVec.ofNat 10 (spF + 4)), s1.mem (BitVec.ofNat 10 (spF + 5)),
      s1.mem (BitVec.ofNat 10 (spF + 6)), s1.mem (BitVec.ofNat 10 (spF + 7)),
      s1.getR .x5, s1.getR .x6, s1.getR .x7, s1.getR .x26] =
      limbs32Val [s1.mem (BitVec.ofNat 10 (src1W + 0)), s1.mem (BitVec.ofNat 10 (src1W + 1)),
        s1.mem (BitVec.ofNat 10 (src1W + 2)),
          s1.mem (BitVec.ofNat 10 (src1W + 3))] * memVal8 s1 src2W := by
    rw [hS1lo 0 (by decide), hS1lo 1 (by decide), hS1lo 2 (by decide), hS1lo 3 (by decide), hS2eq]
    exact h1Val
  have ⟨s2, h2, h2pc, h2sp, h2Val, h2Fm, h2f0, h2f1, h2f2, h2f3⟩ :=
    core1_fe_mul_pass2 cid s1 spF dstW src1W src2W retPc (by omega) (by omega)
      hs1Hi (by omega) hs2Hi (by omega) h1pc h1sp h1a1 h1a2 h1f2 h1Val'
  have ⟨r2, h3, h3pc, h3Mod, h3Fm, h3sp, h3ra, h3a0, h3f0, h3f1, h3f2, h3f3⟩ :=
    core1_fe_mul_reduce cid s2 spF dstW retPc (by omega)
      (by omega) hdLo hdHi (by omega) h2pc h2sp hretAl h2f2
  refine ⟨r2, (h1.trans h2).trans h3, h3pc,
    by rw [h3Mod, h2Val, hS1eq, hS2eq]; rfl,
    fun a hspOut hdstOut => by rw [h3Fm a hdstOut, h2Fm a (by omega), h1Fm a (by omega)],
    by rw [h3sp, hspF, hsp], h3ra.trans hra.symm, h3a0.trans ha0.symm,
    h3f0.trans (h2f0.trans h1f0), h3f1.trans (h2f1.trans h1f1), h3f2, h3f3.trans (h2f3.trans h1f3)⟩

theorem core1_fe_mul_ip_spec (cid : CoreId) (fs : FastState)
    (spW dstW src2W : Nat) (retPc : BitVec 32)
    (hspLo : 966 + 12 ≤ spW) (hspHi : spW ≤ 1024)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024) (hdDisj : spW ≤ dstW)
    (hs2Hi : src2W + 8 ≤ 1024) (hs2Disj : spW ≤ src2W ∨ src2W + 8 ≤ spW - 12)
    (hpc : fs.pc = 0x000000ea#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * spW))
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * src2W))
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc)
    (hf2 : fs.f2.entries = []) :
    ∃ fs', Core1Pure cid feMulIpPcs fs fs' ∧
      fs'.pc = retPc ∧
      memVal8 fs' dstW % p25519 = feMul (memVal8 fs dstW) (memVal8 fs src2W) ∧
      (∀ a : BitVec 10, (a.toNat < spW - 12 ∨ spW ≤ a.toNat) →
        (a.toNat < dstW ∨ dstW + 8 ≤ a.toNat) → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x10 = fs.getR .x10 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  have h0 := Core1Pure.of_step cid 0x0ea (.add .x11 .x0 .x10) 2 fs
    cert_c1 rfl hpc trivial
  obtain ⟨fs1, hfs1⟩ : ∃ x, x = execFastOp cid {} (.add .x11 .x0 .x10) 2 fs := ⟨_, rfl⟩
  rw [← hfs1] at h0
  have h1R : ∀ r, fs1.getR r = if r = .x11 then fs.getR .x10 else fs.getR r := fun r => by
    rw [hfs1]; dsimp only [execFastOp]; rw [getR_with_pc, core1_getR_setR_ite]
    simp only [core1_getR_x0, BitVec.zero_add, reduceCtorEq, ↓reduceIte]
  have h1pc : fs1.pc = 0x000000ec#32 := by rw [hfs1]; dsimp only [execFastOp]; rw [hpc]; rfl
  have h1m : fs1.mem = fs.mem := by rw [hfs1]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have ⟨fs', hM, hpc', hval, hfm, hx2, hx1, hx10, hf0, hf1, hf2', hf3⟩ :=
    core1_fe_mul_spec cid fs1 spW dstW dstW src2W retPc hspLo hspHi hdLo hdHi hdDisj
      hdHi (Or.inl hdDisj) hs2Hi hs2Disj h1pc
      (by rw [h1R .x2]; exact hsp) (by rw [h1R .x10]; exact ha0) (by rw [h1R .x11]; exact ha0)
      (by rw [h1R .x12]; exact ha2) (by rw [h1R .x1]; exact hra) hretAl
      (by rw [hfs1]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hf2])
  refine ⟨fs', h0.trans hM, hpc', by simpa [memVal8, memSlice8, h1m] using hval,
    fun a h1 h2 => (hfm a h1 h2).trans (congrFun h1m a),
    hx2.trans (by rw [h1R .x2]; rfl), hx1.trans (by rw [h1R .x1]; rfl),
    hx10.trans (by rw [h1R .x10]; rfl),
    hf0.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR]),
    hf1.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR]),
    hf2',
    hf3.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR])⟩

theorem core1_fe_sqr_spec (cid : CoreId) (fs : FastState)
    (spW dstW : Nat) (retPc : BitVec 32)
    (hspLo : 966 + 12 ≤ spW) (hspHi : spW ≤ 1024)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024) (hdDisj : spW ≤ dstW)
    (hpc : fs.pc = 0x000000e8#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * spW))
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc)
    (hf2 : fs.f2.entries = []) :
    ∃ fs', Core1Pure cid feSqrPcs fs fs' ∧
      fs'.pc = retPc ∧
      memVal8 fs' dstW % p25519 = feSqr (memVal8 fs dstW) ∧
      (∀ a : BitVec 10, (a.toNat < spW - 12 ∨ spW ≤ a.toNat) →
        (a.toNat < dstW ∨ dstW + 8 ≤ a.toNat) → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x1 = fs.getR .x1 ∧
      fs'.getR .x10 = fs.getR .x10 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  have h0 := Core1Pure.of_step cid 0x0e8 (.add .x12 .x0 .x10) 2 fs
    cert_c0 rfl hpc trivial
  obtain ⟨fs1, hfs1⟩ : ∃ x, x = execFastOp cid {} (.add .x12 .x0 .x10) 2 fs := ⟨_, rfl⟩
  rw [← hfs1] at h0
  have h1R : ∀ r, fs1.getR r = if r = .x12 then fs.getR .x10 else fs.getR r := fun r => by
    rw [hfs1]; dsimp only [execFastOp]; rw [getR_with_pc, core1_getR_setR_ite]
    simp only [core1_getR_x0, BitVec.zero_add, reduceCtorEq, ↓reduceIte]
  have h1pc : fs1.pc = 0x000000ea#32 := by rw [hfs1]; dsimp only [execFastOp]; rw [hpc]; rfl
  have h1m : fs1.mem = fs.mem := by rw [hfs1]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have ⟨fs', hM, hpc', hval, hfm, hx2, hx1, hx10, hf0, hf1, hf2', hf3⟩ :=
    core1_fe_mul_ip_spec cid fs1 spW dstW dstW retPc hspLo hspHi hdLo hdHi hdDisj
      hdHi (Or.inl hdDisj) h1pc
      (by rw [h1R .x2]; exact hsp) (by rw [h1R .x10]; exact ha0) (by rw [h1R .x12]; exact ha0)
      (by rw [h1R .x1]; exact hra) hretAl
      (by rw [hfs1]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hf2])
  refine ⟨fs', h0.trans hM, hpc', by simpa [memVal8, memSlice8, h1m, feSqr, feMul] using hval,
    fun a h1 h2 => (hfm a h1 h2).trans (congrFun h1m a),
    hx2.trans (by rw [h1R .x2]; rfl), hx1.trans (by rw [h1R .x1]; rfl),
    hx10.trans (by rw [h1R .x10]; rfl),
    hf0.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR]),
    hf1.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR]),
    hf2',
    hf3.trans (by rw [hfs1]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR])⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
