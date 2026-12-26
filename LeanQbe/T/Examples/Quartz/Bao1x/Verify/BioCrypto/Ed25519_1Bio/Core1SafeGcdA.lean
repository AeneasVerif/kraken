/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1EdwardsOps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1SafeGcdMath

/-!
# Assembly-Level 20-Round 590-Step SafeGCD Verification (`Ed25519_1Bio.Core1SafeGcd`)

Certifies and verifies every instruction of the SafeGCD modular inversion engine in
`ed25519_1core.bin` (`0x658..0x6ca`, `0x774..0x814`, `0x83c..0x8f6`), parameterized solely by
`SafeGcd590Assumptions`:
1. `core1_divsteps_n_spec` (`0x83c..0x8a4`): constant-time `n`-step `divstep2` transition matrix.
2. `core1_sg_update_fg_spec` (`0x8a6..0x8f6`): signed `(lim+1)`-limb `(u*f + v*g) >> 30` (both
   out-of-place `f_new` and in-place `g_new`).
3. `core1_sg_update_de_spec` (`0x7a6..0x814`): 8-limb `u*d + v*e (mod p25519)` with bounded
   representation `< 7 * 2^253` (both out-of-place `d_new` and in-place `e_new`).
4. `core1_safegcd_spec` (`0x658..0x6ca`): full 20-round (`19 × 30 + 20 = 590` divsteps) loop plus
   final `fe_freeze` and conditional negation (`f_590 < 0`), computing `safeGcdInv590 z = feInvChain
   z`
   in slot `1016` (`128(sp)` after restoring `sp = 4 * 984`) with a closed secret-independent PC
   trace.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Crypto.X25519 (feInvChain)
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val divstep2Spec divstep2MatStep divstep2Iter DivstepMat safeGcdSteps590 inv2_590
   safeGcdInv590 safeGcdInvGen safeGcdInv590_eq_feInvChain SafeGcd590Assumptions modP)

@[expose] public section

/-! ## 1. Single-Pass Certified SafeGCD Blocks & Control Ops -/

noncomputable def sgBlkSpecs : List (Nat × Nat × Nat × List FastOp) := [
  -- 0: `.Lsg_mac_step` prefix (`0x774..0x788`, 6 ops)
  (0x774, 6, 0x788, [.lw .x13 .x11 0#32, .lw .x14 .x12 0#32, .mul .x15 .x8 .x13,
    .mulhsu .x3 .x8 .x13, .mul .x13 .x9 .x14, .mulhsu .x4 .x9 .x14]),
  -- 1: `.Lsg_mac_acc` (`0x788..0x7a4`, 11 ops)
  (0x788, 11, 0x7a4, [.add .x15 .x15 .x13, .addi .x11 .x11 4#32, .sltu .x13 .x15 .x13,
    .add .x15 .x15 .x5, .addi .x12 .x12 4#32, .sltu .x14 .x15 .x5, .srai .x5 .x5 31,
    .add .x3 .x3 .x4, .add .x5 .x5 .x3, .add .x5 .x5 .x13, .add .x5 .x5 .x14]),
  -- 2: `sg_update_de` prologue (`0x7a6..0x7b2`, 6 ops)
  (0x7a6, 6, 0x7b2, [.add .x27 .x0 .x1, .addi .x11 .x2 0x70#32, .addi .x12 .x2 0x90#32,
    .addi .x5 .x0 0#32, .addi .x6 .x0 8#32, .add .x7 .x0 .x10]),
  -- 3: `sg_update_de` post-step (`0x7b4..0x7bc`, 3 ops)
  (0x7b4, 3, 0x7bc, [.sw .x15 .x7 0#32, .addi .x7 .x7 4#32, .addi .x6 .x6 0xffffffff#32]),
  -- 4: `sg_update_de` fold part 1 (`0x7c0..0x7e0`, 11 ops)
  (0x7c0, 11, 0x7e0, [.srli .x13 .x15 31, .slli .x15 .x15 1, .slli .x5 .x5 1,
    .or_ .x5 .x5 .x13, .srli .x13 .x15 31, .xori .x13 .x13 1#32, .sub .x5 .x5 .x13,
    .srli .x15 .x15 1, .slli .x13 .x13 31, .or_ .x15 .x15 .x13, .sw .x15 .x10 0x1c#32]),
  -- 5: `sg_update_de` fold part 2 (`0x7e0..0x7f4`, 7 ops)
  (0x7e0, 7, 0x7f4, [.add .x11 .x0 .x10, .addi .x13 .x0 19#32, .mul .x14 .x5 .x13,
    .mulh .x15 .x5 .x13, .srai .x3 .x15 31, .addi .x5 .x0 0#32, .addi .x12 .x0 8#32]),
  -- 6: `sg_update_de` `.Lde_addm` body (`0x7f4..0x810`, 11 ops)
  (0x7f4, 11, 0x810, [.lw .x13 .x11 0#32, .add .x13 .x13 .x14, .sltu .x4 .x13 .x14,
    .add .x13 .x13 .x5, .sw .x13 .x11 0#32, .sltu .x6 .x13 .x5, .add .x5 .x4 .x6,
    .add .x14 .x0 .x15, .add .x15 .x0 .x3, .addi .x11 .x11 4#32, .addi .x12 .x12 0xffffffff#32]),
  -- 7: `divsteps_n` init (`0x83c..0x844`, 4 ops)
  (0x83c, 4, 0x844, [.addi .x8 .x0 1#32, .addi .x9 .x0 0#32,
    .addi .x5 .x0 0#32, .addi .x6 .x0 1#32]),
  -- 8: `divsteps_n` body 1 (`0x844..0x854`, 6 ops)
  (0x844, 6, 0x854, [.slli .x13 .x12 31, .srai .x14 .x10 31, .srai .x13 .x13 31,
    .and_ .x14 .x14 .x13, .xor_ .x10 .x10 .x14, .addi .x10 .x10 0xffffffff#32]),
  -- 9: `divsteps_n` body 2 (`0x854..0x86c`, 8 ops)
  (0x854, 8, 0x86c, [.and_ .x15 .x11 .x13, .xor_ .x15 .x15 .x14, .sub .x15 .x15 .x14,
    .xor_ .x3 .x11 .x12, .and_ .x3 .x3 .x14, .xor_ .x11 .x11 .x3,
    .add .x12 .x12 .x15, .srai .x12 .x12 1]),
  -- 10: `divsteps_n` body 3 (`0x86c..0x884`, 8 ops)
  (0x86c, 8, 0x884, [.and_ .x15 .x8 .x13, .xor_ .x15 .x15 .x14, .sub .x15 .x15 .x14,
    .xor_ .x3 .x8 .x5, .and_ .x3 .x3 .x14, .xor_ .x8 .x8 .x3,
    .add .x5 .x5 .x15, .slli .x8 .x8 1]),
  -- 11: `divsteps_n` body 4 (`0x884..0x8a0`, 9 ops)
  (0x884, 9, 0x8a0, [.and_ .x15 .x9 .x13, .xor_ .x15 .x15 .x14, .sub .x15 .x15 .x14,
    .xor_ .x3 .x9 .x6, .and_ .x3 .x3 .x14, .xor_ .x9 .x9 .x3,
    .add .x6 .x6 .x15, .slli .x9 .x9 1, .addi .x7 .x7 0xffffffff#32]),
  -- 12: `sg_update_fg` prologue (`0x8a6..0x8ae`, 4 ops)
  (0x8a6, 4, 0x8ae, [.add .x27 .x0 .x1, .addi .x11 .x2 0x48#32,
    .add .x12 .x0 .x2, .addi .x5 .x0 0#32]),
  -- 13: `sg_update_fg` after step 0 (`0x8b0..0x8b4`, 2 ops)
  (0x8b0, 2, 0x8b4, [.add .x7 .x0 .x15, .addi .x6 .x6 0xffffffff#32]),
  -- 14: `sg_update_fg` top limb mul (`0x8bc..0x8d0`, 6 ops)
  (0x8bc, 6, 0x8d0, [.lw .x13 .x11 0#32, .lw .x14 .x12 0#32, .mul .x15 .x8 .x13,
    .mulh .x3 .x8 .x13, .mul .x13 .x9 .x14, .mulh .x4 .x9 .x14]),
  -- 15: `sg_update_fg` shift-store (`0x8d2..0x8e4`, 7 ops)
  (0x8d2, 7, 0x8e4, [.addi .x6 .x6 0xffffffff#32, .srli .x13 .x7 30, .slli .x14 .x15 2,
    .or_ .x13 .x13 .x14, .sw .x13 .x10 0#32, .add .x7 .x0 .x15, .addi .x10 .x10 4#32]),
  -- 16: `sg_update_fg` epilogue (`0x8e8..0x8f6`, 5 ops)
  (0x8e8, 5, 0x8f6, [.srli .x15 .x7 30, .slli .x13 .x5 2, .or_ .x15 .x15 .x13,
    .sw .x15 .x10 0#32, .add .x1 .x0 .x27]),
  -- 17: `.Lsg_loop` head (`0x658..0x65c`, 2 ops)
  (0x658, 2, 0x65c, [.addi .x26 .x26 0xffffffff#32, .addi .x7 .x0 30#32]),
  -- 18: `.Lsg_loop` pre-divsteps (`0x662..0x668`, 3 ops)
  (0x662, 3, 0x668, [.lw .x10 .x2 0x6c#32, .lw .x11 .x2 0x48#32, .lw .x12 .x2 0#32]),
  -- 19: `.Lsg_loop` lim calc (`0x66a..0x674`, 4 ops)
  (0x66a, 4, 0x674, [.add .x13 .x0 .x6, .srli .x6 .x26 1, .addi .x6 .x6 2#32, .addi .x14 .x0 8#32]),
  -- 20: `.Lsg_loop` push + call f_new (`0x67a..0x684`, 5 ops)
  (0x67a, 5, 0x684, [.sw .x10 .x2 0x6c#32, .fifoPush 2 .x6, .fifoPush 2 .x5,
    .fifoPush 2 .x13, .addi .x10 .x2 0x24#32]),
  -- 21: `.Lsg_loop` pop t1/q/r (`0x68a..0x690`, 3 ops)
  (0x68a, 3, 0x690, [.fifoPop .x6 2, .fifoPop .x8 2, .fifoPop .x9 2]),
  -- 22: `.Lsg_loop` g_new pre (`0x694..0x698`, 2 ops)
  (0x694, 2, 0x698, [.fifoPush 2 .x6, .add .x10 .x0 .x2]),
  -- 23: `.Lsg_loop` copy f_new (`0x69e..0x6a6`, 4 ops)
  (0x69e, 4, 0x6a6, [.addi .x10 .x2 0x24#32, .addi .x11 .x2 0x48#32,
    .fifoPop .x12 2, .addi .x12 .x12 1#32]),
  -- 24: `.Lsg_loop` copy d_new (`0x6a8..0x6ac`, 2 ops)
  (0x6a8, 2, 0x6ac, [.addi .x10 .x2 0xb0#32, .addi .x11 .x2 0x70#32]),
  -- 25: `.Lsg_done` sub setup (`0x6b8..0x6be`, 3 ops)
  (0x6b8, 3, 0x6be, [.addi .x10 .x2 0x70#32, .addi .x11 .x2 0x48#32, .addi .x12 .x2 0xb0#32]),
  -- 26: `.Lsg_done` sign-mask setup (`0x6c2..0x6c8`, 3 ops)
  (0x6c2, 3, 0x6c8, [.add .x10 .x0 .x12, .lw .x8 .x2 0x2c#32, .srai .x8 .x8 31])
]

noncomputable def sgCtrlSpecs : List FastEntry := [
  (0x7a4, .jalr .x0 .x1 0#32, 2),           -- 0: mac ret
  (0x7b2, .jal .x1 0xffffffc2#32, 2),       -- 1: de call mac_step
  (0x7bc, .bne .x6 .x0 0xfffffff6#32, 4),   -- 2: de loop bne
  (0x810, .bne .x12 .x0 0xffffffe4#32, 2),  -- 3: de_addm bne
  (0x812, .add .x1 .x0 .x27, 2),            -- 4: de restore ra
  (0x814, .jalr .x0 .x1 0#32, 2),           -- 5: de ret
  (0x8a0, .bne .x7 .x0 0xffffffa4#32, 4),   -- 6: divsteps bne
  (0x8a4, .jalr .x0 .x1 0#32, 2),           -- 7: divsteps ret
  (0x8ae, .jal .x1 0xfffffec6#32, 2),       -- 8: fg call mac_step (limb 0)
  (0x8b4, .beq .x6 .x0 8#32, 4),            -- 9: fg beq to top limb
  (0x8b8, .jal .x1 0xfffffebc#32, 2),       -- 10: fg call mac_step (inner limb)
  (0x8ba, .jal .x0 0x18#32, 2),             -- 11: fg j 2f
  (0x8d0, .jal .x1 0xfffffeb8#32, 2),       -- 12: fg call mac_acc (top limb)
  (0x8e4, .bge .x6 .x0 0xffffffd0#32, 4),   -- 13: fg bgez loop
  (0x8f6, .jalr .x0 .x1 0#32, 2),           -- 14: fg ret
  (0x65c, .bne .x26 .x0 6#32, 4),           -- 15: loop bnez s10
  (0x660, .addi .x7 .x0 20#32, 2),          -- 16: loop li t2, 20
  (0x668, .jal .x1 0x1d4#32, 2),            -- 17: loop call divsteps_n
  (0x674, .bltu .x6 .x14 6#32, 4),          -- 18: loop bltu t1, 8
  (0x678, .addi .x6 .x0 8#32, 2),           -- 19: loop li t1, 8
  (0x684, .jal .x1 0x222#32, 2),            -- 20: loop call sg_update_fg (f_new)
  (0x686, .addi .x10 .x2 0xb0#32, 2),       -- 21: loop addi a0, sp, 176
  (0x688, .jal .x1 0x11e#32, 2),            -- 22: loop call sg_update_de (d_new)
  (0x690, .beq .x26 .x0 0x20#32, 4),        -- 23: loop beqz s10, .Lsg_done
  (0x698, .jal .x1 0x20e#32, 2),            -- 24: loop call sg_update_fg (g_new)
  (0x69a, .addi .x10 .x2 0x90#32, 2),       -- 25: loop addi a0, sp, 144
  (0x69c, .jal .x1 0x10a#32, 2),            -- 26: loop call sg_update_de (e_new)
  (0x6a6, .jal .x1 0x188#32, 2),            -- 27: loop call copy_w
  (0x6ac, .jal .x1 0x180#32, 2),            -- 28: loop call copy_w8
  (0x6ae, .jal .x0 0xffffffaa#32, 2),       -- 29: loop j .Lsg_loop
  (0x6b0, .addi .x10 .x2 0xb0#32, 2),       -- 30: done addi a0, sp, 176
  (0x6b2, .jal .x1 0x58#32, 2),             -- 31: done call fe_freeze
  (0x6b4, .addi .x10 .x2 0x48#32, 2),       -- 32: done addi a0, sp, 72
  (0x6b6, .jal .x1 0x160#32, 2),            -- 33: done call init_p
  (0x6be, .jal .x1 0xfffff9b6#32, 2),       -- 34: done call fe_sub
  (0x6c0, .jal .x1 0xfffffa1a#32, 2),       -- 35: done call push8_x18
  (0x6c8, .jal .x1 0x94#32, 2),             -- 36: done call .Lfrz_cmov_call
  (0x6ca, .addi .x2 .x2 0x30#32, 2)         -- 37: done addi sp, sp, 48
]

private theorem core1_sg_cert :
    (sgBlkSpecs.all fun (off, len, endOff, ops) =>
      let blk := decodeRangeTree core1Tree off len
      checkFastBlockTree core1Tree ed25519_1core.imageBytes blk &&
      checkStraightBlock blk off endOff &&
      decide (stripNops (blk.map fun e => e.2.1) = ops)) = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes sgCtrlSpecs = true := by
  decide +kernel

theorem cert_sg_blk (k : Nat) (hk : k < sgBlkSpecs.length)
    (off len endOff : Nat) (ops : List FastOp)
    (hget : sgBlkSpecs[k]'hk = (off, len, endOff, ops)) :
    let blk := decodeRangeTree core1Tree off len
    checkFastBlockTree core1Tree ed25519_1core.imageBytes blk = true ∧
    checkStraightBlock blk off endOff = true ∧
    stripNops (blk.map fun e => e.2.1) = ops := by
  have hall := List.all_eq_true.mp core1_sg_cert.1 _ (hget ▸ List.getElem_mem hk)
  simp only [Bool.and_eq_true] at hall
  exact ⟨hall.1.1, hall.1.2, of_decide_eq_true hall.2⟩

theorem sg_ctrl_step (cid : CoreId) (k : Nat) (hk : k < sgCtrlSpecs.length)
    (off : Nat) (op : FastOp) (sz : Nat) (fs : FastState)
    (hget : sgCtrlSpecs[k]'hk = (off, op, sz))
    (hcf : op.isClockFree = true) (hpc : fs.pc = BitVec.ofNat 32 off)
    (hr : fastOpReady ed25519_1core.imageBytes op fs) :
    Core1Pure cid [BitVec.ofNat 32 off] fs (execFastOp cid {} op sz fs) := by
  have htree : checkFastBlockTree core1Tree ed25519_1core.imageBytes [(off, op, sz)] = true := by
    have h1 := core1_sg_cert.2
    simp only [checkFastBlockTree, List.all_eq_true] at h1 ⊢
    intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact h1 _ (hget ▸ List.getElem_mem hk)
  exact Core1Pure.of_step cid off op sz fs htree hcf hpc hr

/-! ## 2. `divsteps_n` Verification (`0x83c..0x8a4`) -/

def divstepsStepPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x844 6) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x854 8) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x86c 8) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x884 9) ++
  [0x000008a0#32]

def divstepsNPcs (n : Nat) : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x83c 4) ++
  ((List.range n).flatMap fun _ => divstepsStepPcs) ++
  [0x000008a4#32]

private theorem bv32_mask_lsb (g : BitVec 32) :
    (g <<< 31).sshiftRight 31 = if g.toInt % 2 = 1 then 0xffffffff#32 else 0#32 := by
  rw [bv32_sshiftRight31_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hg := g.isLt
  have hint : g.toInt % 2 = 1 ↔ g.toNat % 2 = 1 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  by_cases h : g.toInt % 2 = 1
  · have h1 : g.toNat % 2 = 1 := hint.mp h
    have hlt : ¬ (g.toNat * 2 ^ 31 % 2 ^ 32 < 2 ^ 31) := by omega
    simp only [h, hlt, ↓reduceIte]
  · have h0 : g.toNat % 2 = 0 := by have := hint.mpr; omega
    have hlt : g.toNat * 2 ^ 31 % 2 ^ 32 < 2 ^ 31 := by omega
    simp only [h, hlt, ↓reduceIte]

theorem bv32_mask_sign (a : BitVec 32) :
    a.sshiftRight 31 = if a.toInt < 0 then 0xffffffff#32 else 0#32 := by
  rw [bv32_sshiftRight31_eq]
  have ha := a.isLt
  have hneg : a.toInt < 0 ↔ ¬ a.toNat < 2 ^ 31 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  by_cases h : a.toInt < 0
  · have h1 := hneg.mp h; simp only [h, h1, ↓reduceIte]
  · have h1 : a.toNat < 2 ^ 31 := by
      by_cases ht : a.toNat < 2 ^ 31; exact ht; exact False.elim (h (hneg.mpr ht))
    simp only [h, h1, ↓reduceIte]

theorem bv32_ofInt_toInt_exact {x : Int} (hlo : -(2 ^ 31 : Int) ≤ x) (hhi : x < 2 ^ 31) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv32_ofInt_add (x y : Int) :
    BitVec.ofInt 32 x + BitVec.ofInt 32 y = BitVec.ofInt 32 (x + y) :=
  (BitVec.ofInt_add (n := 32) x y).symm

private theorem bv32_ofInt_neg (x : Int) : -(BitVec.ofInt 32 x) = BitVec.ofInt 32 (-x) :=
  (BitVec.ofInt_neg (w := 32)).symm

private theorem bv32_ofInt_sub (x y : Int) :
    BitVec.ofInt 32 x - BitVec.ofInt 32 y = BitVec.ofInt 32 (x - y) := by
  rw [BitVec.sub_eq_add_neg, bv32_ofInt_neg, bv32_ofInt_add]; congr 1

private theorem bv32_ofInt_shl1 (x : Int) :
    BitVec.ofInt 32 x <<< 1 = BitVec.ofInt 32 (2 * x) := by
  have h : BitVec.ofInt 32 x <<< 1 = BitVec.ofInt 32 x + BitVec.ofInt 32 x := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
  rw [h, bv32_ofInt_add]; congr 1; omega

theorem bv32_ofInt_0 : BitVec.ofInt 32 0 = 0#32 := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]; decide

theorem bv32_ofInt_1 : BitVec.ofInt 32 1 = 1#32 := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]; decide

theorem bv32_ofInt_neg1 : BitVec.ofInt 32 (-1) = 0xffffffff#32 := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]; decide

private theorem bv32_ofInt_neg2 : BitVec.ofInt 32 (-2) = 0xfffffffe#32 := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]; decide

private theorem bv32_and_all (x : BitVec 32) : x &&& 0xffffffff#32 = x := by
  rw [show (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 by decide, BitVec.and_allOnes]

private theorem bv32_not_add_one (x : BitVec 32) : (x ^^^ 0xffffffff#32) - 0xffffffff#32 = -x := by
  have hxor : x ^^^ 0xffffffff#32 = ~~~x := by
    rw [show (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 by decide, BitVec.xor_allOnes]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_neg, hxor, BitVec.toNat_not]
  have hx := x.isLt; simp only [BitVec.toNat_ofNat]; omega

private theorem bv32_not_add_m1 (x : BitVec 32) :
    (x ^^^ 0xffffffff#32) + 0xffffffff#32 = -x + 0xfffffffe#32 := by
  have h1 := bv32_not_add_one x
  have h2 : (x ^^^ 0xffffffff#32) + 0xffffffff#32 =
      ((x ^^^ 0xffffffff#32) - 0xffffffff#32) + 0xfffffffe#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_sub]
    have := (x ^^^ 0xffffffff#32).isLt
    simp only [BitVec.toNat_ofNat]; omega
  rw [h2, h1]

private theorem int_dvd32_bmod (x : Int) : (2 : Int) ^ 32 ∣ (x.bmod (2 ^ 32) - x) := by
  have hq : x.bmod (2 ^ 32) % (2 ^ 32 : Nat) = x % (2 ^ 32 : Nat) := Int.bmod_emod
  have hq' : x.bmod (2 ^ 32) % (2 ^ 32 : Int) = x % (2 ^ 32 : Int) := by simpa using hq
  exact Int.dvd_of_emod_eq_zero (by omega)

private theorem bv32_sshiftRight1_mod {x : BitVec 32} {g : Int} {k : Nat}
    (hk : 1 ≤ k) (_hk32 : k ≤ 32) (heven : x.toInt % 2 = 0)
    (hmod : 2 ^ k ∣ (x.toInt - 2 * g)) :
    2 ^ (k - 1) ∣ ((x.sshiftRight 1).toInt - g) := by
  have hsr : (x.sshiftRight 1).toInt = x.toInt / 2 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
  rw [hsr]
  rcases hmod with ⟨q, hq⟩
  have hpow : (2 : Int) ^ k = 2 * 2 ^ (k - 1) := by
    rw [show k = (k - 1) + 1 by omega, Int.pow_succ]; grind
  rw [hpow] at hq
  refine ⟨q, ?_⟩
  have hdiv : 2 * (x.toInt / 2) = x.toInt := by omega
  have : 2 * (x.toInt / 2 - g) = 2 * (2 ^ (k - 1) * q) := by grind
  omega

theorem execOpsPure_cons (op : FastOp) (ops : List FastOp) (fs : FastState) :
    execOpsPure (op :: ops) fs = execOpsPure ops (execOpPure op fs) := rfl

theorem execOpsPure_nil (fs : FastState) : execOpsPure [] fs = fs := rfl

/-- Generic 8-op `divsteps_n` pair-update (`and_, xor_, sub, xor_, and_, xor_, add, post`) in O(1)
kernel term size (no exponential `execOpsPure` nesting). -/
theorem opsReady_of_alu (img : Nat) (ops : List FastOp) (fs : FastState)
    (h : ops.all (fun op => match op with
      | .lw .. | .sw .. | .fifoPop .. | .fifoPush .. | .pushClk .. => false
      | _ => true) = true) :
    opsReady img ops fs := by
  induction ops generalizing fs with
  | nil => trivial
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    refine ⟨?_, ih (execOpPure op fs) h.2⟩
    cases op <;> first | trivial | cases h.1

private theorem divsteps_pair_exec (rA rB : SReg) (postOp : FastOp) (s : FastState)
    (mG mS : BitVec 32)
    (h13 : s.getR .x13 = mG) (h14 : s.getR .x14 = mS)
    (hA0 : rA ≠ .x0) (hA15 : rA ≠ .x15) (hA3 : rA ≠ .x3)
    (hB0 : rB ≠ .x0) (hB15 : rB ≠ .x15) (hB3 : rB ≠ .x3)
    (hAB : rA ≠ rB) :
    ∃ s2 : FastState,
      execOpsPure [.and_ .x15 rA .x13, .xor_ .x15 .x15 .x14, .sub .x15 .x15 .x14,
        .xor_ .x3 rA rB, .and_ .x3 .x3 .x14, .xor_ rA rA .x3, .add rB rB .x15, postOp] s =
        execOpPure postOp s2 ∧
      s2.getR rA = (s.getR rA ^^^ ((s.getR rA ^^^ s.getR rB) &&& mS)) ∧
      s2.getR rB = s.getR rB + (((s.getR rA &&& mG) ^^^ mS) - mS) ∧
      (∀ r : SReg, r ≠ .x15 → r ≠ .x3 → r ≠ rA → r ≠ rB → s2.getR r = s.getR r) ∧
      s2.mem = s.mem ∧ s2.f0 = s.f0 ∧ s2.f1 = s.f1 ∧ s2.f2 = s.f2 ∧ s2.f3 = s.f3 := by
  obtain ⟨s1, hs1eq⟩ : ∃ x, x = execOpsPure [.and_ .x15 rA .x13, .xor_ .x15 .x15 .x14,
      .sub .x15 .x15 .x14] s := ⟨_, rfl⟩
  obtain ⟨s1a, hs1aeq⟩ : ∃ x, x = execOpsPure [.xor_ .x3 rA rB, .and_ .x3 .x3 .x14] s1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2eq⟩ : ∃ x, x = execOpsPure [.xor_ rA rA .x3, .add rB rB .x15] s1a := ⟨_, rfl⟩
  have hs1 : s1.getR .x15 = ((s.getR rA &&& mG) ^^^ mS) - mS ∧
      (∀ r, r ≠ .x15 → s1.getR r = s.getR r) ∧
      s1.mem = s.mem ∧ s1.f0 = s.f0 ∧ s1.f1 = s.f1 ∧ s1.f2 = s.f2 ∧ s1.f3 = s.f3 := by
    rw [hs1eq]; dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, fun r hr => by
      rw [getR_setR_ne _ _ _ _ (Ne.symm hr), getR_setR_ne _ _ _ _ (Ne.symm hr),
        getR_setR_ne _ _ _ _ (Ne.symm hr)],
      by simp [mem_setR], by simp [f0_setR], by simp [f1_setR], by simp [f2_setR],
        by simp [f3_setR]⟩
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, h13, h14]
  have hs1A : s1.getR rA = s.getR rA := hs1.2.1 rA hA15
  have hs1B : s1.getR rB = s.getR rB := hs1.2.1 rB hB15
  have hs114 : s1.getR .x14 = mS := (hs1.2.1 .x14 (by decide)).trans h14
  have hs1a : s1a.getR .x3 = (s.getR rA ^^^ s.getR rB) &&& mS ∧
      (∀ r, r ≠ .x3 → s1a.getR r = s1.getR r) ∧
      s1a.mem = s.mem ∧ s1a.f0 = s.f0 ∧ s1a.f1 = s.f1 ∧ s1a.f2 = s.f2 ∧ s1a.f3 = s.f3 := by
    rw [hs1aeq]; dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, fun r hr => by
      rw [getR_setR_ne _ _ _ _ (Ne.symm hr), getR_setR_ne _ _ _ _ (Ne.symm hr)],
      by simp [mem_setR, hs1.2.2.1], by simp [f0_setR, hs1.2.2.2.1],
        by simp [f1_setR, hs1.2.2.2.2.1],
      by simp [f2_setR, hs1.2.2.2.2.2.1], by simp [f3_setR, hs1.2.2.2.2.2.2]⟩
    rw [getR_setR_same _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
      getR_setR_ne _ _ _ _ (by decide), hs1A, hs1B, hs114]
  have hApp8 : execOpsPure [.and_ .x15 rA .x13, .xor_ .x15 .x15 .x14, .sub .x15 .x15 .x14,
      .xor_ .x3 rA rB, .and_ .x3 .x3 .x14, .xor_ rA rA .x3, .add rB rB .x15, postOp] s =
      execOpPure postOp s2 := by
    rw [show ([.and_ .x15 rA .x13, .xor_ .x15 .x15 .x14, .sub .x15 .x15 .x14,
        .xor_ .x3 rA rB, .and_ .x3 .x3 .x14, .xor_ rA rA .x3, .add rB rB .x15,
          postOp] : List FastOp) =
      [.and_ .x15 rA .x13, .xor_ .x15 .x15 .x14, .sub .x15 .x15 .x14] ++
      ([.xor_ .x3 rA rB, .and_ .x3 .x3 .x14] ++
       ([.xor_ rA rA .x3, .add rB rB .x15] ++ [postOp])) from rfl,
      execOpsPure_append, ← hs1eq, execOpsPure_append, ← hs1aeq, execOpsPure_append, ← hs2eq,
      execOpsPure_cons, execOpsPure_nil]
  have hs1aA : s1a.getR rA = s.getR rA := (hs1a.2.1 rA hA3).trans hs1A
  have hs1aB : s1a.getR rB = s.getR rB := (hs1a.2.1 rB hB3).trans hs1B
  have hs1a15 : s1a.getR .x15 = ((s.getR rA &&& mG) ^^^ mS) - mS :=
    (hs1a.2.1 .x15 (by decide)).trans hs1.1
  refine ⟨s2, hApp8, ?_, ?_, fun r h15 h3 hA hB => ?_,
    by rw [hs2eq]; dsimp only [execOpsPure, execOpPure]; simp [mem_setR, hs1a.2.2.1],
    by rw [hs2eq]; dsimp only [execOpsPure, execOpPure]; simp [f0_setR, hs1a.2.2.2.1],
    by rw [hs2eq]; dsimp only [execOpsPure, execOpPure]; simp [f1_setR, hs1a.2.2.2.2.1],
    by rw [hs2eq]; dsimp only [execOpsPure, execOpPure]; simp [f2_setR, hs1a.2.2.2.2.2.1],
    by rw [hs2eq]; dsimp only [execOpsPure, execOpPure]; simp [f3_setR, hs1a.2.2.2.2.2.2]⟩
  · rw [hs2eq]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm hAB), getR_setR_same _ _ _ hA0, hs1aA, hs1a.1]
  · rw [hs2eq]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_same _ _ _ hB0, getR_setR_ne _ _ _ _ hAB, getR_setR_ne _ _ _ _ hA15, hs1aB,
      hs1a15]
  · rw [hs2eq]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm hB), getR_setR_ne _ _ _ _ (Ne.symm hA),
      hs1a.2.1 r h3, hs1.2.1 r h15]

private theorem divsteps_blk1 (cid : CoreId) (s : FastState) (mG mS : BitVec 32)
    (hpc : s.pc = 0x00000844#32)
    (hmG : (s.getR .x12 <<< 31).sshiftRight 31 = mG)
    (hmS : (s.getR .x10).sshiftRight 31 &&& mG = mS) :
    ∃ t1 : FastState, Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x844 6)) s t1 ∧
      t1.pc = 0x00000854#32 ∧ t1.getR .x13 = mG ∧ t1.getR .x14 = mS ∧
      t1.getR .x10 = (s.getR .x10 ^^^ mS) + 0xffffffff#32 ∧
      (∀ r : SReg, r ≠ .x13 → r ≠ .x14 → r ≠ .x10 → t1.getR r = s.getR r) ∧
      t1.mem = s.mem ∧ t1.f0 = s.f0 ∧ t1.f1 = s.f1 ∧ t1.f2 = s.f2 ∧ t1.f3 = s.f3 := by
  have hC8 := cert_sg_blk 8 (by decide) _ _ _ _ rfl
  have hB1 :=
    Core1Pure.of_straight cid _ 0x844 0x854 _ s hC8.1 hC8.2.1 hC8.2.2 hpc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨t1a, ht1aeq⟩ : ∃ x,
    x = execOpsPure [.slli .x13 .x12 31, .srai .x14 .x10 31, .srai .x13 .x13 31] s := ⟨_, rfl⟩
  obtain ⟨t1b, ht1beq⟩ : ∃ x, x = execOpsPure [.and_ .x14 .x14 .x13, .xor_ .x10 .x10 .x14,
      .addi .x10 .x10 0xffffffff#32] t1a := ⟨_, rfl⟩
  have hsp : execOpsPure [.slli .x13 .x12 31, .srai .x14 .x10 31, .srai .x13 .x13 31,
      .and_ .x14 .x14 .x13, .xor_ .x10 .x10 .x14, .addi .x10 .x10 0xffffffff#32] s = t1b := by
    rw [show ([.slli .x13 .x12 31, .srai .x14 .x10 31, .srai .x13 .x13 31,
        .and_ .x14 .x14 .x13, .xor_ .x10 .x10 .x14, .addi .x10 .x10 0xffffffff#32] : List FastOp) =
      [.slli .x13 .x12 31, .srai .x14 .x10 31, .srai .x13 .x13 31] ++
      [.and_ .x14 .x14 .x13, .xor_ .x10 .x10 .x14, .addi .x10 .x10 0xffffffff#32] from rfl,
      execOpsPure_append, ← ht1aeq, ← ht1beq]
  have h1a : t1a.getR .x13 = mG ∧ t1a.getR .x14 = (s.getR .x10).sshiftRight 31 ∧
      (∀ r, r ≠ .x13 → r ≠ .x14 → t1a.getR r = s.getR r) ∧
      t1a.mem = s.mem ∧ t1a.f0 = s.f0 ∧ t1a.f1 = s.f1 ∧ t1a.f2 = s.f2 ∧ t1a.f3 = s.f3 := by
    rw [ht1aeq]; dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, fun r ha hb => by rw [getR_setR_ne _ _ _ _ (Ne.symm ha),
        getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by simp [mem_setR], by simp [f0_setR], by simp [f1_setR], by simp [f2_setR],
        by simp [f3_setR]⟩
    · rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_same _ _ _ (by decide), hmG]
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
        getR_setR_ne _ _ _ _ (by decide)]
  rw [hsp] at hB1
  refine ⟨{ t1b with pc := 0x00000854#32 }, hB1, rfl, ?_, ?_, ?_, fun r ha hb hc => ?_,
    by rw [mem_with_pc, ht1beq]; dsimp only [execOpsPure, execOpPure]; simp [mem_setR, h1a.2.2.2.1],
    by rw [f0_with_pc, ht1beq]; dsimp only [execOpsPure, execOpPure]; simp [f0_setR, h1a.2.2.2.2.1],
    by rw [f1_with_pc, ht1beq]; dsimp only [execOpsPure, execOpPure]; simp [f1_setR,
      h1a.2.2.2.2.2.1],
    by rw [f2_with_pc, ht1beq]; dsimp only [execOpsPure, execOpPure]; simp [f2_setR,
      h1a.2.2.2.2.2.2.1],
    by rw [f3_with_pc, ht1beq]; dsimp only [execOpsPure, execOpPure]; simp [f3_setR,
      h1a.2.2.2.2.2.2.2]⟩
  · rw [getR_with_pc, ht1beq]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
      getR_setR_ne _ _ _ _ (by decide), h1a.1]
  · rw [getR_with_pc, ht1beq]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
      getR_setR_same _ _ _ (by decide), h1a.2.1, h1a.1, hmS]
  · rw [getR_with_pc, ht1beq]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_same _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
      getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
      h1a.2.2.1 .x10 (by decide) (by decide), h1a.2.1, h1a.1, hmS]
  · rw [getR_with_pc, ht1beq]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm hc), getR_setR_ne _ _ _ _ (Ne.symm hc),
      getR_setR_ne _ _ _ _ (Ne.symm hb), h1a.2.2.1 r ha hb]

private theorem divsteps_blk2 (cid : CoreId) (t1 : FastState) (mG mS : BitVec 32)
    (hpc : t1.pc = 0x00000854#32) (h13 : t1.getR .x13 = mG) (h14 : t1.getR .x14 = mS) :
    ∃ t2 : FastState, Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x854 8)) t1 t2 ∧
      t2.pc = 0x0000086c#32 ∧
      t2.getR .x11 = (t1.getR .x11 ^^^ ((t1.getR .x11 ^^^ t1.getR .x12) &&& mS)) ∧
      t2.getR .x12 = (t1.getR .x12 + (((t1.getR .x11 &&& mG) ^^^ mS) - mS)).sshiftRight 1 ∧
      (∀ r : SReg, r ≠ .x15 → r ≠ .x3 → r ≠ .x11 → r ≠ .x12 → t2.getR r = t1.getR r) ∧
      t2.mem = t1.mem ∧ t2.f0 = t1.f0 ∧ t2.f1 = t1.f1 ∧ t2.f2 = t1.f2 ∧ t2.f3 = t1.f3 := by
  have hC9 := cert_sg_blk 9 (by decide) _ _ _ _ rfl
  have hB :=
    Core1Pure.of_straight cid _ 0x854 0x86c _ t1 hC9.1 hC9.2.1 hC9.2.2 hpc
    (opsReady_of_alu _ _ _ rfl)
  have ⟨p2s, hp2e, hp2A, hp2B, hp2F, hp2m, hp2f0, hp2f1, hp2f2, hp2f3⟩ :=
    divsteps_pair_exec .x11 .x12 (.srai .x12 .x12 1) t1 mG mS h13 h14
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hp2e] at hB
  refine ⟨{ execOpPure (.srai .x12 .x12 1) p2s with pc := 0x0000086c#32 }, hB, rfl, ?_, ?_,
    fun r ha hb hc hd => ?_,
    by rw [mem_with_pc]; dsimp only [execOpPure]; rw [mem_setR, hp2m],
    by rw [f0_with_pc]; dsimp only [execOpPure]; rw [f0_setR, hp2f0],
    by rw [f1_with_pc]; dsimp only [execOpPure]; rw [f1_setR, hp2f1],
    by rw [f2_with_pc]; dsimp only [execOpPure]; rw [f2_setR, hp2f2],
    by rw [f3_with_pc]; dsimp only [execOpPure]; rw [f3_setR, hp2f3]⟩
  · rw [getR_with_pc]; dsimp only [execOpPure]; rw [getR_setR_ne _ _ _ _ (by decide), hp2A]
  · rw [getR_with_pc]; dsimp only [execOpPure]; rw [getR_setR_same _ _ _ (by decide), hp2B]
  · rw [getR_with_pc]
    dsimp only [execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm hd), hp2F r ha hb hc hd]

private theorem divsteps_blk3 (cid : CoreId) (t2 : FastState) (mG mS : BitVec 32)
    (hpc : t2.pc = 0x0000086c#32) (h13 : t2.getR .x13 = mG) (h14 : t2.getR .x14 = mS) :
    ∃ t3 : FastState, Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x86c 8)) t2 t3 ∧
      t3.pc = 0x00000884#32 ∧
      t3.getR .x8 = (t2.getR .x8 ^^^ ((t2.getR .x8 ^^^ t2.getR .x5) &&& mS)) <<< 1 ∧
      t3.getR .x5 = t2.getR .x5 + (((t2.getR .x8 &&& mG) ^^^ mS) - mS) ∧
      (∀ r : SReg, r ≠ .x15 → r ≠ .x3 → r ≠ .x8 → r ≠ .x5 → t3.getR r = t2.getR r) ∧
      t3.mem = t2.mem ∧ t3.f0 = t2.f0 ∧ t3.f1 = t2.f1 ∧ t3.f2 = t2.f2 ∧ t3.f3 = t2.f3 := by
  have hC10 := cert_sg_blk 10 (by decide) _ _ _ _ rfl
  have hB :=
    Core1Pure.of_straight cid _ 0x86c 0x884 _ t2 hC10.1 hC10.2.1 hC10.2.2 hpc
    (opsReady_of_alu _ _ _ rfl)
  have ⟨p3s, hp3e, hp3A, hp3B, hp3F, hp3m, hp3f0, hp3f1, hp3f2, hp3f3⟩ :=
    divsteps_pair_exec .x8 .x5 (.slli .x8 .x8 1) t2 mG mS h13 h14
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hp3e] at hB
  refine ⟨{ execOpPure (.slli .x8 .x8 1) p3s with pc := 0x00000884#32 }, hB, rfl, ?_, ?_,
    fun r ha hb hc hd => ?_,
    by rw [mem_with_pc]; dsimp only [execOpPure]; rw [mem_setR, hp3m],
    by rw [f0_with_pc]; dsimp only [execOpPure]; rw [f0_setR, hp3f0],
    by rw [f1_with_pc]; dsimp only [execOpPure]; rw [f1_setR, hp3f1],
    by rw [f2_with_pc]; dsimp only [execOpPure]; rw [f2_setR, hp3f2],
    by rw [f3_with_pc]; dsimp only [execOpPure]; rw [f3_setR, hp3f3]⟩
  · rw [getR_with_pc]; dsimp only [execOpPure]; rw [getR_setR_same _ _ _ (by decide), hp3A]
  · rw [getR_with_pc]; dsimp only [execOpPure]; rw [getR_setR_ne _ _ _ _ (by decide), hp3B]
  · rw [getR_with_pc]
    dsimp only [execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm hc), hp3F r ha hb hc hd]

private theorem divsteps_blk4 (cid : CoreId) (t3 : FastState) (mG mS : BitVec 32)
    (hpc : t3.pc = 0x00000884#32) (h13 : t3.getR .x13 = mG) (h14 : t3.getR .x14 = mS) :
    ∃ t4 : FastState, Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x884 9)) t3 t4 ∧
      t4.pc = 0x000008a0#32 ∧
      t4.getR .x9 = (t3.getR .x9 ^^^ ((t3.getR .x9 ^^^ t3.getR .x6) &&& mS)) <<< 1 ∧
      t4.getR .x6 = t3.getR .x6 + (((t3.getR .x9 &&& mG) ^^^ mS) - mS) ∧
      t4.getR .x7 = t3.getR .x7 + 0xffffffff#32 ∧
      (∀ r : SReg, r ≠ .x15 → r ≠ .x3 → r ≠ .x9 → r ≠ .x6 → r ≠ .x7 → t4.getR r = t3.getR r) ∧
      t4.mem = t3.mem ∧ t4.f0 = t3.f0 ∧ t4.f1 = t3.f1 ∧ t4.f2 = t3.f2 ∧ t4.f3 = t3.f3 := by
  have hC11 := cert_sg_blk 11 (by decide) _ _ _ _ rfl
  have hB :=
    Core1Pure.of_straight cid _ 0x884 0x8a0 _ t3 hC11.1 hC11.2.1 hC11.2.2 hpc
    (opsReady_of_alu _ _ _ rfl)
  have ⟨p4s, hp4e, hp4A, hp4B, hp4F, hp4m, hp4f0, hp4f1, hp4f2, hp4f3⟩ :=
    divsteps_pair_exec .x9 .x6 (.slli .x9 .x9 1) t3 mG mS h13 h14
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ht4eq : execOpsPure [.and_ .x15 .x9 .x13, .xor_ .x15 .x15 .x14, .sub .x15 .x15 .x14,
      .xor_ .x3 .x9 .x6, .and_ .x3 .x3 .x14, .xor_ .x9 .x9 .x3,
      .add .x6 .x6 .x15, .slli .x9 .x9 1, .addi .x7 .x7 0xffffffff#32] t3 =
      execOpPure (.addi .x7 .x7 0xffffffff#32) (execOpPure (.slli .x9 .x9 1) p4s) := by
    rw [show ([.and_ .x15 .x9 .x13, .xor_ .x15 .x15 .x14, .sub .x15 .x15 .x14,
        .xor_ .x3 .x9 .x6, .and_ .x3 .x3 .x14, .xor_ .x9 .x9 .x3,
        .add .x6 .x6 .x15, .slli .x9 .x9 1, .addi .x7 .x7 0xffffffff#32] : List FastOp) =
      [.and_ .x15 .x9 .x13, .xor_ .x15 .x15 .x14, .sub .x15 .x15 .x14,
        .xor_ .x3 .x9 .x6, .and_ .x3 .x3 .x14, .xor_ .x9 .x9 .x3,
        .add .x6 .x6 .x15, .slli .x9 .x9 1] ++ [.addi .x7 .x7 0xffffffff#32] from rfl,
      execOpsPure_append, hp4e, execOpsPure_cons, execOpsPure_nil]
  rw [ht4eq] at hB
  refine ⟨
    { execOpPure (.addi .x7 .x7 0xffffffff#32) (execOpPure (.slli .x9 .x9 1) p4s) with
      pc := 0x000008a0#32 },
    hB, rfl, ?_, ?_, ?_, fun r ha hb hc hd he => ?_,
    by rw [mem_with_pc]; dsimp only [execOpPure]; rw [mem_setR, mem_setR, hp4m],
    by rw [f0_with_pc]; dsimp only [execOpPure]; rw [f0_setR, f0_setR, hp4f0],
    by rw [f1_with_pc]; dsimp only [execOpPure]; rw [f1_setR, f1_setR, hp4f1],
    by rw [f2_with_pc]; dsimp only [execOpPure]; rw [f2_setR, f2_setR, hp4f2],
    by rw [f3_with_pc]; dsimp only [execOpPure]; rw [f3_setR, f3_setR, hp4f3]⟩
  · rw [getR_with_pc]; dsimp only [execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide), hp4A]
  · rw [getR_with_pc]; dsimp only [execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), hp4B]
  · rw [getR_with_pc]; dsimp only [execOpPure]
    rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
      hp4F .x7 (by decide) (by decide) (by decide) (by decide)]
  · rw [getR_with_pc]; dsimp only [execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm he), getR_setR_ne _ _ _ _ (Ne.symm hc), hp4F r ha hb hc hd]

/-- Single-step register transformation of the 4 straight blocks of `divsteps_n` (`0x844..0x8a0`).
-/
private theorem divsteps_body_step (cid : CoreId) (s : FastState)
    (mG mS : BitVec 32)
    (hpc : s.pc = 0x00000844#32)
    (hmG : (s.getR .x12 <<< 31).sshiftRight 31 = mG)
    (hmS : (s.getR .x10).sshiftRight 31 &&& mG = mS) :
    ∃ t4 : FastState,
      Core1Pure cid
        (((fastBlockPcs (decodeRangeTree core1Tree 0x844 6) ++
           fastBlockPcs (decodeRangeTree core1Tree 0x854 8)) ++
          fastBlockPcs (decodeRangeTree core1Tree 0x86c 8)) ++
         fastBlockPcs (decodeRangeTree core1Tree 0x884 9)) s t4 ∧
      t4.pc = 0x000008a0#32 ∧
      t4.getR .x10 = (s.getR .x10 ^^^ mS) + 0xffffffff#32 ∧
      t4.getR .x11 = (s.getR .x11 ^^^ ((s.getR .x11 ^^^ s.getR .x12) &&& mS)) ∧
      t4.getR .x12 = (s.getR .x12 + (((s.getR .x11 &&& mG) ^^^ mS) - mS)).sshiftRight 1 ∧
      t4.getR .x8 = (s.getR .x8 ^^^ ((s.getR .x8 ^^^ s.getR .x5) &&& mS)) <<< 1 ∧
      t4.getR .x5 = s.getR .x5 + (((s.getR .x8 &&& mG) ^^^ mS) - mS) ∧
      t4.getR .x9 = (s.getR .x9 ^^^ ((s.getR .x9 ^^^ s.getR .x6) &&& mS)) <<< 1 ∧
      t4.getR .x6 = s.getR .x6 + (((s.getR .x9 &&& mG) ^^^ mS) - mS) ∧
      t4.getR .x7 = s.getR .x7 + 0xffffffff#32 ∧
      t4.getR .x1 = s.getR .x1 ∧ t4.getR .x2 = s.getR .x2 ∧ t4.getR .x26 = s.getR .x26 ∧
      t4.mem = s.mem ∧ t4.f0 = s.f0 ∧ t4.f1 = s.f1 ∧ t4.f2 = s.f2 ∧ t4.f3 = s.f3 := by
  have ⟨t1, hB1, h1pc, h1_13, h1_14, h1_10, h1F, h1m, h1f0, h1f1, h1f2, h1f3⟩ :=
    divsteps_blk1 cid s mG mS hpc hmG hmS
  have ⟨t2, hB2, h2pc, h2_11, h2_12, h2F, h2m, h2f0, h2f1, h2f2, h2f3⟩ :=
    divsteps_blk2 cid t1 mG mS h1pc h1_13 h1_14
  have h2_13 := (h2F .x13 (by decide) (by decide) (by decide) (by decide)).trans h1_13
  have h2_14 := (h2F .x14 (by decide) (by decide) (by decide) (by decide)).trans h1_14
  have ⟨t3, hB3, h3pc, h3_8, h3_5, h3F, h3m, h3f0, h3f1, h3f2, h3f3⟩ :=
    divsteps_blk3 cid t2 mG mS h2pc h2_13 h2_14
  have h3_13 := (h3F .x13 (by decide) (by decide) (by decide) (by decide)).trans h2_13
  have h3_14 := (h3F .x14 (by decide) (by decide) (by decide) (by decide)).trans h2_14
  have ⟨t4, hB4, h4pc, h4_9, h4_6, h4_7, h4F, h4m, h4f0, h4f1, h4f2, h4f3⟩ :=
    divsteps_blk4 cid t3 mG mS h3pc h3_13 h3_14
  have h1_11 := h1F .x11 (by decide) (by decide) (by decide)
  have h1_12 := h1F .x12 (by decide) (by decide) (by decide)
  have h2_8 :=
    (h2F .x8 (by decide) (by decide) (by decide) (by decide)).trans (h1F .x8 (by decide) (by decide)
    (by decide))
  have h2_5 :=
    (h2F .x5 (by decide) (by decide) (by decide) (by decide)).trans (h1F .x5 (by decide) (by decide)
    (by decide))
  have h3_9 := (h3F .x9 (by decide) (by decide) (by decide) (by decide)).trans
    ((h2F .x9 (by decide) (by decide) (by decide) (by decide)).trans (h1F .x9 (by decide)
      (by decide) (by decide)))
  have h3_6 := (h3F .x6 (by decide) (by decide) (by decide) (by decide)).trans
    ((h2F .x6 (by decide) (by decide) (by decide) (by decide)).trans (h1F .x6 (by decide)
      (by decide) (by decide)))
  have h3_7 := (h3F .x7 (by decide) (by decide) (by decide) (by decide)).trans
    ((h2F .x7 (by decide) (by decide) (by decide) (by decide)).trans (h1F .x7 (by decide)
      (by decide) (by decide)))
  rw [h1_11, h1_12] at h2_11 h2_12
  rw [h2_8, h2_5] at h3_8 h3_5
  rw [h3_9, h3_6] at h4_9 h4_6
  rw [h3_7] at h4_7
  refine ⟨t4, ((hB1.trans hB2).trans hB3).trans hB4, h4pc,
    (h4F .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((h3F .x10 (by decide) (by decide) (by decide) (by decide)).trans
        ((h2F .x10 (by decide) (by decide) (by decide) (by decide)).trans h1_10)),
    (h4F .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((h3F .x11 (by decide) (by decide) (by decide) (by decide)).trans h2_11),
    (h4F .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((h3F .x12 (by decide) (by decide) (by decide) (by decide)).trans h2_12),
    (h4F .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3_8,
    (h4F .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3_5,
    h4_9, h4_6, h4_7,
    (h4F .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((h3F .x1 (by decide) (by decide) (by decide) (by decide)).trans
        ((h2F .x1 (by decide) (by decide) (by decide) (by decide)).trans
          (h1F .x1 (by decide) (by decide) (by decide)))),
    (h4F .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((h3F .x2 (by decide) (by decide) (by decide) (by decide)).trans
        ((h2F .x2 (by decide) (by decide) (by decide) (by decide)).trans
          (h1F .x2 (by decide) (by decide) (by decide)))),
    (h4F .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((h3F .x26 (by decide) (by decide) (by decide) (by decide)).trans
        ((h2F .x26 (by decide) (by decide) (by decide) (by decide)).trans
          (h1F .x26 (by decide) (by decide) (by decide)))),
    h4m.trans (h3m.trans (h2m.trans h1m)),
    h4f0.trans (h3f0.trans (h2f0.trans h1f0)),
    h4f1.trans (h3f1.trans (h2f1.trans h1f1)),
    h4f2.trans (h3f2.trans (h2f2.trans h1f2)),
    h4f3.trans (h3f3.trans (h2f3.trans h1f3))⟩

private def DivstepsInv (fs : FastState) (d0 f0 g0 : Int) (n : Nat) (retPc : BitVec 32)
    (j : Nat) (s : FastState) : Prop :=
  j ≤ n ∧
  s.pc = (if j < n then 0x00000844#32 else 0x000008a4#32) ∧
  s.getR .x1 = retPc ∧ s.getR .x2 = fs.getR .x2 ∧ s.getR .x26 = fs.getR .x26 ∧
  s.getR .x7 = BitVec.ofNat 32 (n - j) ∧
  s.mem = fs.mem ∧ s.f0 = fs.f0 ∧ s.f1 = fs.f1 ∧ s.f2 = fs.f2 ∧ s.f3 = fs.f3 ∧
  let (dj, fj, gj, mj) := divstep2Iter j d0 f0 g0
  s.getR .x10 = BitVec.ofInt 32 (-(dj + 1) / 2) ∧
  2 ^ (n - j) ∣ ((s.getR .x11).toInt - fj) ∧
  2 ^ (n - j) ∣ ((s.getR .x12).toInt - gj) ∧
  s.getR .x8 = BitVec.ofInt 32 mj.u ∧ s.getR .x9 = BitVec.ofInt 32 mj.v ∧
  s.getR .x5 = BitVec.ofInt 32 mj.q ∧ s.getR .x6 = BitVec.ofInt 32 mj.r

private theorem divsteps_loop_step (cid : CoreId) (fs : FastState) (d0 f0 g0 : Int)
    (n : Nat) (retPc : BitVec 32) (hn30 : n ≤ 30)
    (hd0 : d0 % 2 = 1) (hf0 : f0 % 2 = 1) (hdB : iabs d0 + 2 * (n : Int) < 2 ^ 30)
    (j : Nat) (s : FastState) (hjn : j < n) (hI : DivstepsInv fs d0 f0 g0 n retPc j s) :
    ∃ s', Core1Pure cid divstepsStepPcs s s' ∧ DivstepsInv fs d0 f0 g0 n retPc (j + 1) s' := by
  rcases hI with ⟨_, hpcj, hra', hx2', hx26', hx7', hmem', hf0', hf1', hf2', hf3', hIt⟩
  have hpc844 : s.pc = 0x00000844#32 := by simpa [hjn] using hpcj
  have hpr := divstep2Iter_props j d0 f0 g0 hd0 hf0
  rcases hdj : divstep2Iter j d0 f0 g0 with ⟨dj, fj, gj, mj⟩
  simp only [hdj] at hIt hpr
  rcases hIt with ⟨hx10, hdivF, hdivG, hx8, hx9, hx5, hx6⟩
  have h2nj : 2 ∣ (2 : Int) ^ (n - j) := by
    refine ⟨2 ^ (n - j - 1), ?_⟩; rw [show n - j = (n - j - 1) + 1 by omega, Int.pow_succ]; grind
  have hgPar : (s.getR .x12).toInt % 2 = gj % 2 := by
    have hd2 := Int.dvd_trans h2nj hdivG; rcases hd2 with ⟨q, hq⟩; omega
  have hdRng : -(2 ^ 31 : Int) ≤ -(dj + 1) / 2 ∧ -(dj + 1) / 2 < 2 ^ 31 := by
    have := hpr.2.1; unfold iabs at this hdB; omega
  have hx10Int : (s.getR .x10).toInt = -(dj + 1) / 2 := by
    rw [hx10]; exact bv32_ofInt_toInt_exact hdRng.1 hdRng.2
  have hdPosIff : (s.getR .x10).toInt < 0 ↔ 0 < dj := by
    rw [hx10Int]; have := hpr.1; omega
  let mG : BitVec 32 := if gj % 2 = 1 then 0xffffffff#32 else 0#32
  let mS : BitVec 32 := if 0 < dj ∧ gj % 2 = 1 then 0xffffffff#32 else 0#32
  have hmG : ((s.getR .x12) <<< 31).sshiftRight 31 = mG := by rw [bv32_mask_lsb, hgPar]
  have hmS : (s.getR .x10).sshiftRight 31 &&& mG = mS := by
    rw [bv32_mask_sign]; dsimp only [mG, mS]
    by_cases hg : gj % 2 = 1 <;> by_cases hd : 0 < dj
    · have h1 : (s.getR .x10).toInt < 0 := hdPosIff.mpr hd
      simp [hg, hd, h1]
    · have h1 : ¬ (s.getR .x10).toInt < 0 := fun hc => hd (hdPosIff.mp hc)
      simp [hg, hd, h1]
    · simp [hg]
    · simp [hg]
  have ⟨t4, hBody, h4pc, h4x10, h4x11, h4x12, h4x8, h4x5, h4x9, h4x6, h4x7,
      h4x1, h4x2, h4x26, h4m, h4f0, h4f1, h4f2, h4f3⟩ :=
    divsteps_body_step cid s mG mS hpc844 hmG hmS
  have h4x7' : t4.getR .x7 = BitVec.ofNat 32 (n - (j + 1)) := by
    rw [h4x7, hx7']
    have hdec := bv32_dec_ofNat (n - j) 0 (by omega) (by omega)
    simpa [show n - j - 1 = n - (j + 1) by omega] using hdec
  have hBr :=
    sg_ctrl_step cid 6 (by decide) 0x8a0 (.bne .x7 .x0 0xffffffa4#32) 4 t4 rfl rfl h4pc trivial
  have hBrPc : (execFastOp cid {} (.bne .x7 .x0 0xffffffa4#32) 4 t4).pc =
      if j + 1 < n then 0x00000844#32 else 0x000008a4#32 := by
    dsimp only [execFastOp]; rw [h4x7', h4pc, core1_getR_x0]
    by_cases hlt : j + 1 < n
    · have hne := bv32_ofNat_ne_zero (n - (j + 1)) (by omega) (by omega)
      simp [hlt, hne]
    · have heq : n - (j + 1) = 0 := by omega
      simp [hlt, heq]
  have hExec : Core1Pure cid divstepsStepPcs s (execFastOp cid {}
    (.bne .x7 .x0 0xffffffa4#32) 4 t4) := by
    have heq : ((((fastBlockPcs (decodeRangeTree core1Tree 0x844 6) ++
        fastBlockPcs (decodeRangeTree core1Tree 0x854 8)) ++
        fastBlockPcs (decodeRangeTree core1Tree 0x86c 8)) ++
        fastBlockPcs (decodeRangeTree core1Tree 0x884 9)) ++ [0x000008a0#32]) = divstepsStepPcs :=
          by
      dsimp only [divstepsStepPcs]
    exact heq ▸ (hBody.trans hBr)
  refine ⟨_, hExec, by omega, hBrPc, h4x1.trans hra', h4x2.trans hx2', h4x26.trans hx26',
    h4x7', h4m.trans hmem', h4f0.trans hf0', h4f1.trans hf1', h4f2.trans hf2', h4f3.trans hf3', ?_⟩
  have hBrR : ∀ r, (execFastOp cid {} (.bne .x7 .x0 0xffffffa4#32) 4 t4).getR r = t4.getR r :=
    fun _ => rfl
  simp only [divstep2Iter, hdj, hBrR]
  have hdivF1 : (2 : Int) ^ (n - (j + 1)) ∣ ((s.getR .x11).toInt - fj) :=
    Int.dvd_trans ⟨2, by rw [show n - j = (n - (j + 1)) + 1 by omega, Int.pow_succ]⟩ hdivF
  have hdivG1 : (2 : Int) ^ (n - (j + 1)) ∣ ((s.getR .x12).toInt - gj) :=
    Int.dvd_trans ⟨2, by rw [show n - j = (n - (j + 1)) + 1 by omega, Int.pow_succ]⟩ hdivG
  have hsub1 : n - j - 1 = n - (j + 1) := by omega
  have hpow32 : (2 : Int) ^ (n - j) ∣ 2 ^ 32 :=
    ⟨2 ^ (32 - (n - j)), by rw [← Int.pow_add]; congr 1; omega⟩
  by_cases hg : gj % 2 = 1
  · by_cases hd : 0 < dj
    · have hc : 0 < dj ∧ gj % 2 = 1 := ⟨hd, hg⟩
      rw [divstep2Spec, ite_eq_left_of_eq_true _ _ (eq_true hc)]
      dsimp only [divstep2MatStep, DivstepMat.mul]
      simp only [hg, hd, ↓reduceIte, Int.zero_mul, Int.one_mul, Int.neg_mul, Int.zero_add]
      have hmGv : mG = 0xffffffff#32 := by simp [mG, hg]
      have hmSv : mS = 0xffffffff#32 := by simp [mS, hg, hd]
      have hx10' : t4.getR .x10 = BitVec.ofInt 32 (-(2 - dj + 1) / 2) := by
        rw [h4x10, hmSv, hx10, bv32_not_add_m1, bv32_ofInt_neg, ← bv32_ofInt_neg2, bv32_ofInt_add]
        congr 1; have := hpr.1; omega
      have hsubB : (s.getR .x12 + (((s.getR .x11 &&& mG) ^^^ mS) - mS)) =
        s.getR .x12 - s.getR .x11 := by
        rw [hmGv, hmSv, bv32_and_all, bv32_not_add_one]; exact (BitVec.sub_eq_add_neg _ _).symm
      have hsubDiv : (2 : Int) ^ (n - j) ∣ ((s.getR .x12 - s.getR .x11).toInt -
        2 * ((gj - fj) / 2)) := by
        have h2g : 2 * ((gj - fj) / 2) = gj - fj := by have := hpr.2.2.1; omega
        rw [h2g]
        have hbv : (2 : Int) ^ 32 ∣ ((s.getR .x12 - s.getR .x11).toInt -
          ((s.getR .x12).toInt - (s.getR .x11).toInt)) := by
          rw [BitVec.toInt_sub]; exact int_dvd32_bmod _
        have h1 := Int.dvd_trans hpow32 hbv
        have h2 : (2 : Int) ^ (n - j) ∣ (((s.getR .x12).toInt - (s.getR .x11).toInt) - (gj - fj)) :=
          by
          rcases hdivG with ⟨q1, hq1⟩; rcases hdivF with ⟨q2, hq2⟩; exact ⟨q1 - q2, by grind⟩
        rcases h1 with ⟨q1, hq1⟩; rcases h2 with ⟨q2, hq2⟩; exact ⟨q1 + q2, by grind⟩
      have hsubEv : (s.getR .x12 - s.getR .x11).toInt % 2 = 0 := by
        have h1 := Int.dvd_trans h2nj hsubDiv; rcases h1 with ⟨q, hq⟩; omega
      refine ⟨hx10', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h4x11, hmSv, bv32_and_all]
        have : s.getR .x11 ^^^ (s.getR .x11 ^^^ s.getR .x12) = s.getR .x12 := by
          rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        rw [this]; exact hdivG1
      · rw [h4x12, hsubB, ← hsub1]
        exact bv32_sshiftRight1_mod (by omega) (by omega) hsubEv hsubDiv
      · rw [h4x8, hmSv, bv32_and_all]
        have : s.getR .x8 ^^^ (s.getR .x8 ^^^ s.getR .x5) = s.getR .x5 := by
          rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        rw [this, hx5, bv32_ofInt_shl1]
      · rw [h4x9, hmSv, bv32_and_all]
        have : s.getR .x9 ^^^ (s.getR .x9 ^^^ s.getR .x6) = s.getR .x6 := by
          rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        rw [this, hx6, bv32_ofInt_shl1]
      · rw [h4x5, hmGv, hmSv, bv32_and_all, bv32_not_add_one, hx5, hx8, bv32_ofInt_neg,
          bv32_ofInt_add]
        congr 1; omega
      · rw [h4x6, hmGv, hmSv, bv32_and_all, bv32_not_add_one, hx6, hx9, bv32_ofInt_neg,
          bv32_ofInt_add]
        congr 1; omega
    · have hc : ¬ (0 < dj ∧ gj % 2 = 1) := by omega
      rw [divstep2Spec, ite_eq_right_of_eq_false _ _ (eq_false hc)]
      dsimp only [divstep2MatStep, DivstepMat.mul]
      simp only [hg, hd, ↓reduceIte, Int.zero_mul, Int.one_mul, Int.add_zero]
      have hmGv : mG = 0xffffffff#32 := by simp [mG, hg]
      have hmSv : mS = 0#32 := by simp [mS, hd]
      have hx10' : t4.getR .x10 = BitVec.ofInt 32 (-(dj + 2 + 1) / 2) := by
        rw [h4x10, hmSv, BitVec.xor_zero, hx10, ← bv32_ofInt_neg1, bv32_ofInt_add]
        congr 1; have := hpr.1; omega
      have haddB : (s.getR .x12 + (((s.getR .x11 &&& mG) ^^^ mS) - mS)) =
        s.getR .x12 + s.getR .x11 := by
        rw [hmGv, hmSv, bv32_and_all, BitVec.xor_zero, BitVec.sub_zero]
      have haddDiv : (2 : Int) ^ (n - j) ∣ ((s.getR .x12 +
        s.getR .x11).toInt - 2 * ((gj + fj) / 2)) := by
        have h2g : 2 * ((gj + fj) / 2) = gj + fj := by have := hpr.2.2.1; omega
        rw [h2g]
        have hbv : (2 : Int) ^ 32 ∣ ((s.getR .x12 + s.getR .x11).toInt - ((s.getR .x12).toInt +
          (s.getR .x11).toInt)) := by
          rw [BitVec.toInt_add]; exact int_dvd32_bmod _
        have h1 := Int.dvd_trans hpow32 hbv
        have h2 : (2 : Int) ^ (n - j) ∣ (((s.getR .x12).toInt + (s.getR .x11).toInt) - (gj + fj)) :=
          by
          rcases hdivG with ⟨q1, hq1⟩; rcases hdivF with ⟨q2, hq2⟩; exact ⟨q1 + q2, by grind⟩
        rcases h1 with ⟨q1, hq1⟩; rcases h2 with ⟨q2, hq2⟩; exact ⟨q1 + q2, by grind⟩
      have haddEv : (s.getR .x12 + s.getR .x11).toInt % 2 = 0 := by
        have h1 := Int.dvd_trans h2nj haddDiv; rcases h1 with ⟨q, hq⟩; omega
      refine ⟨hx10', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h4x11, hmSv, BitVec.and_zero, BitVec.xor_zero]; exact hdivF1
      · rw [h4x12, haddB, ← hsub1]
        exact bv32_sshiftRight1_mod (by omega) (by omega) haddEv haddDiv
      · rw [h4x8, hmSv, BitVec.and_zero, BitVec.xor_zero, hx8, bv32_ofInt_shl1]
      · rw [h4x9, hmSv, BitVec.and_zero, BitVec.xor_zero, hx9, bv32_ofInt_shl1]
      · rw [h4x5, hmGv, hmSv, bv32_and_all, BitVec.xor_zero, BitVec.sub_zero, hx5, hx8,
          bv32_ofInt_add]
        congr 1; omega
      · rw [h4x6, hmGv, hmSv, bv32_and_all, BitVec.xor_zero, BitVec.sub_zero, hx6, hx9,
          bv32_ofInt_add]
        congr 1; omega
  · have hge : gj % 2 = 0 := by omega
    have hc : ¬ (0 < dj ∧ gj % 2 = 1) := by omega
    rw [divstep2Spec, ite_eq_right_of_eq_false _ _ (eq_false hc)]
    dsimp only [divstep2MatStep, DivstepMat.mul]
    simp only [hg, ↓reduceIte, Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero]
    rw [hge, Int.zero_mul, Int.add_zero]
    have hmGv : mG = 0#32 := by simp [mG, hg]
    have hmSv : mS = 0#32 := by simp [mS, hg]
    have hx10' : t4.getR .x10 = BitVec.ofInt 32 (-(dj + 2 + 1) / 2) := by
      rw [h4x10, hmSv, BitVec.xor_zero, hx10, ← bv32_ofInt_neg1, bv32_ofInt_add]
      congr 1; have := hpr.1; omega
    have hzeroB : (s.getR .x12 + (((s.getR .x11 &&& mG) ^^^ mS) - mS)) = s.getR .x12 := by
      rw [hmGv, hmSv]; simp
    have hdiv2 : (2 : Int) ^ (n - j) ∣ ((s.getR .x12).toInt - 2 * (gj / 2)) := by
      rw [show 2 * (gj / 2) = gj by omega]; exact hdivG
    have hev : (s.getR .x12).toInt % 2 = 0 := by omega
    refine ⟨hx10', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h4x11, hmSv, BitVec.and_zero, BitVec.xor_zero]; exact hdivF1
    · rw [h4x12, hzeroB, ← hsub1]
      exact bv32_sshiftRight1_mod (by omega) (by omega) hev hdiv2
    · rw [h4x8, hmSv, BitVec.and_zero, BitVec.xor_zero, hx8, bv32_ofInt_shl1]
    · rw [h4x9, hmSv, BitVec.and_zero, BitVec.xor_zero, hx9, bv32_ofInt_shl1]
    · rw [h4x5, hmGv, hmSv]; simp [hx5]
    · rw [h4x6, hmGv, hmSv]; simp [hx6]

/-- Complete `divsteps_n` specification (`0x83c..0x8a4`): executes `n` constant-time `divstep2`
steps (`1 ≤ n ≤ 30`), returning updated `a0 = -(d_n + 1)/2` and 2×2 matrix `(s0, s1, t0, t1)`. -/
theorem core1_divsteps_n_spec (cid : CoreId) (fs : FastState)
    (d0 f0 g0 : Int) (n : Nat) (retPc : BitVec 32)
    (hn1 : 1 ≤ n) (hn30 : n ≤ 30)
    (hd0 : d0 % 2 = 1) (hf0 : f0 % 2 = 1) (hdB : iabs d0 + 2 * (n : Int) < 2 ^ 30)
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (hpc : fs.pc = 0x0000083c#32)
    (hra : fs.getR .x1 = retPc)
    (ha0 : fs.getR .x10 = BitVec.ofInt 32 (-(d0 + 1) / 2))
    (ha1 : fs.getR .x11 = BitVec.ofInt 32 f0)
    (ha2 : fs.getR .x12 = BitVec.ofInt 32 g0)
    (ht2 : fs.getR .x7 = BitVec.ofNat 32 n) :
    let (dn, _, _, m) := divstep2Iter n d0 f0 g0
    ∃ fs', Core1Pure cid (divstepsNPcs n) fs fs' ∧
      fs'.pc = retPc ∧
      fs'.getR .x10 = BitVec.ofInt 32 (-(dn + 1) / 2) ∧
      fs'.getR .x8 = BitVec.ofInt 32 m.u ∧
      fs'.getR .x9 = BitVec.ofInt 32 m.v ∧
      fs'.getR .x5 = BitVec.ofInt 32 m.q ∧
      fs'.getR .x6 = BitVec.ofInt 32 m.r ∧
      fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x26 = fs.getR .x26 ∧
      fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hC7 := cert_sg_blk 7 (by decide) _ _ _ _ rfl
  have hInit := Core1Pure.of_straight cid _ 0x83c 0x844 _ fs hC7.1 hC7.2.1 hC7.2.2 hpc
    (by simp [opsReady, fastOpReady])
  let s0 := { execOpsPure [.addi .x8 .x0 1#32, .addi .x9 .x0 0#32,
      .addi .x5 .x0 0#32, .addi .x6 .x0 1#32] fs with pc := 0x00000844#32 }
  have hInv0 : DivstepsInv fs d0 f0 g0 n retPc 0 s0 := by
    have hdiv32 : ∀ x : Int, (2 : Int) ^ n ∣ ((BitVec.ofInt 32 x).toInt - x) := by
      intro x; rw [BitVec.toInt_ofInt]
      exact Int.dvd_trans ⟨2 ^ (32 - n), by rw [← Int.pow_add]; congr 1; omega⟩ (int_dvd32_bmod x)
    refine ⟨by omega, by simp [s0, show 0 < n by omega], ?_, ?_, ?_, ?_,
      by dsimp only [s0, execOpsPure, execOpPure]; simp [mem_setR],
      by dsimp only [s0, execOpsPure, execOpPure]; simp [f0_setR],
      by dsimp only [s0, execOpsPure, execOpPure]; simp [f1_setR],
      by dsimp only [s0, execOpsPure, execOpPure]; simp [f2_setR],
      by dsimp only [s0, execOpsPure, execOpPure]; simp [f3_setR],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only [s0, execOpsPure, execOpPure, divstep2Iter, DivstepMat.id]
    all_goals simp only [getR_with_pc, core1_getR_setR_ite, core1_getR_x0, reduceCtorEq, ↓reduceIte,
      BitVec.zero_add, hra, ha0, ha1, ha2, ht2, Nat.sub_zero]
    · exact hdiv32 f0
    · exact hdiv32 g0
    · exact bv32_ofInt_1.symm
    · exact bv32_ofInt_0.symm
    · exact bv32_ofInt_0.symm
    · exact bv32_ofInt_1.symm
  have hLoopAll : ∀ k, k ≤ n →
      ∃ s', Core1Pure cid ((List.range k).flatMap fun _ => divstepsStepPcs) s0 s' ∧
        DivstepsInv fs d0 f0 g0 n retPc k s' := by
    intro k
    induction k with
    | zero => intro _; exact ⟨s0, Core1Pure.refl cid s0, hInv0⟩
    | succ k ih =>
      intro hk
      have ⟨s1, hex1, hI1⟩ := ih (by omega)
      have ⟨s2, hex2, hI2⟩ :=
        divsteps_loop_step cid fs d0 f0 g0 n retPc hn30 hd0 hf0 hdB k s1 (by omega) hI1
      refine ⟨s2, ?_, hI2⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hex1.trans hex2
  have ⟨sEnd, hLoop, hInvEnd⟩ := hLoopAll n (Nat.le_refl n)
  rcases hInvEnd with ⟨_, hpcEnd, hraEnd, hx2End, hx26End, _, hmemEnd, hf0End, hf1End, hf2End,
    hf3End, hItEnd⟩
  have hpc8a4 : sEnd.pc = 0x000008a4#32 := by simpa using hpcEnd
  have hRet :=
    sg_ctrl_step cid 7 (by decide) 0x8a4 (.jalr .x0 .x1 0#32) 2 sEnd rfl rfl hpc8a4 trivial
  have hRetPc : (execFastOp cid {} (.jalr .x0 .x1 0#32) 2 sEnd).pc = retPc := by
    dsimp only [execFastOp]; rw [hraEnd, BitVec.add_zero, hretAl]
  rcases hdn : divstep2Iter n d0 f0 g0 with ⟨dn, fn, gn, mn⟩
  simp only [hdn] at hItEnd ⊢
  refine ⟨execFastOp cid {} (.jalr .x0 .x1 0#32) 2 sEnd, ?_, hRetPc,
    hItEnd.1, hItEnd.2.2.2.1, hItEnd.2.2.2.2.1, hItEnd.2.2.2.2.2.1, hItEnd.2.2.2.2.2.2,
    hx2End, hx26End, hmemEnd, hf0End, hf1End, hf2End, hf3End⟩
  have heq : (fastBlockPcs (decodeRangeTree core1Tree 0x83c 4) ++
      ((List.range n).flatMap fun _ => divstepsStepPcs)) ++ [0x000008a4#32] = divstepsNPcs n := by
    dsimp only [divstepsNPcs]
  exact heq ▸ ((hInit.trans hLoop).trans hRet)

/-! ## 3. `.Lsg_mac_step` / `.Lsg_mac_acc` & `sg_update_fg` (`0x774..0x7a4`, `0x8a6..0x8f6`) -/

private theorem bv64_split_toInt (p : BitVec 64) :
    (p.extractLsb' 0 32).toNat + 2 ^ 32 * (p.extractLsb' 32 32).toInt = p.toInt := by
  have hp := p.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  split <;> split <;> omega

private theorem bv32_signExtend64_mod (a : BitVec 32) :
    (a.signExtend 64).toNat % 2 ^ 32 = a.toNat := by
  rw [BitVec.toNat_signExtend]; have ha := a.isLt
  cases a.msb <;> simp <;> omega

private theorem bv32_zeroExtend64_toNat (a : BitVec 32) :
    (a.zeroExtend 64).toNat = a.toNat := by
  have h : a.zeroExtend 64 = a.setWidth 64 := rfl
  rw [h, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))

theorem bv32_mul_mulhsu_exact (u x : BitVec 32) :
    ((u * x).toNat : Int) + 2 ^ 32 * (rvMulhsu u x).toInt = u.toInt * x.toNat := by
  let p : BitVec 64 := u.signExtend 64 * x.zeroExtend 64
  have hlo : p.extractLsb' 0 32 = u * x := by
    apply BitVec.eq_of_toNat_eq
    have hu := bv32_signExtend64_mod u
    have hx := bv32_zeroExtend64_toNat x
    simp only [p, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_mul, hx]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mul_mod, hu,
      Nat.mod_eq_of_lt x.isLt]
  have hhi : p.extractLsb' 32 32 = rvMulhsu u x := rfl
  have hpInt : p.toInt = u.toInt * x.toNat := by
    have huS : (u.signExtend 64).toInt = u.toInt := BitVec.toInt_signExtend_of_le (by decide)
    have hxZ : (x.zeroExtend 64).toInt = x.toNat := by
      rw [BitVec.toInt_eq_toNat_cond, bv32_zeroExtend64_toNat]
      have hx := x.isLt
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have hbnd : -(2 ^ 63 : Int) ≤ u.toInt * x.toNat ∧ u.toInt * x.toNat < 2 ^ 63 := by
      have h1 : -(2 ^ 31 : Int) ≤ u.toInt := by simpa using u.le_toInt
      have h2 : u.toInt < 2 ^ 31 := by simpa using u.toInt_lt
      have hx := x.isLt
      have h3 : (0 : Int) ≤ x.toNat ∧ (x.toNat : Int) ≤ 2 ^ 32 - 1 := by omega
      constructor
      · have ha := Int.mul_le_mul_of_nonneg_right h1 h3.1
        have hb := Int.mul_le_mul_of_nonpos_left (by decide : -(2 ^ 31 : Int) ≤ 0) h3.2
        omega
      · by_cases hu0 : 0 ≤ u.toInt
        · have := Int.mul_le_mul (by omega : u.toInt ≤ 2 ^ 31 - 1) h3.2 h3.1 (by decide)
          omega
        · have : u.toInt * x.toNat ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) h3.1
          omega
    rw [show p = u.signExtend 64 * x.zeroExtend 64 from rfl, BitVec.toInt_mul, huS, hxZ]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hsp := bv64_split_toInt p
  rw [hlo, hhi, hpInt] at hsp
  exact hsp

theorem bv32_mul_mulh_exact (u x : BitVec 32) :
    ((u * x).toNat : Int) + 2 ^ 32 * (rvMulh u x).toInt = u.toInt * x.toInt := by
  let p : BitVec 64 := u.signExtend 64 * x.signExtend 64
  have hlo : p.extractLsb' 0 32 = u * x := by
    apply BitVec.eq_of_toNat_eq
    simp only [p, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_mul]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mul_mod,
      bv32_signExtend64_mod u, bv32_signExtend64_mod x]
  have hhi : p.extractLsb' 32 32 = rvMulh u x := rfl
  have hpInt : p.toInt = u.toInt * x.toInt := by
    have huS : (u.signExtend 64).toInt = u.toInt := BitVec.toInt_signExtend_of_le (by decide)
    have hxS : (x.signExtend 64).toInt = x.toInt := BitVec.toInt_signExtend_of_le (by decide)
    have hbnd : -(2 ^ 63 : Int) ≤ u.toInt * x.toInt ∧ u.toInt * x.toInt < 2 ^ 63 := by
      have hu1 : -(2 ^ 31 : Int) ≤ u.toInt := by simpa using u.le_toInt
      have hu2 : u.toInt < 2 ^ 31 := by simpa using u.toInt_lt
      have hx1 : -(2 ^ 31 : Int) ≤ x.toInt := by simpa using x.le_toInt
      have hx2 : x.toInt < 2 ^ 31 := by simpa using x.toInt_lt
      have habs : iabs u.toInt * iabs x.toInt ≤ 2 ^ 31 * 2 ^ 31 :=
        Int.mul_le_mul (by unfold iabs; omega) (by unfold iabs; omega) (iabs_nonneg _) (by decide)
      have hmul : iabs (u.toInt * x.toInt) = iabs u.toInt * iabs x.toInt := by
        unfold iabs
        by_cases h1 : u.toInt < 0 <;> by_cases h2 : x.toInt < 0
        · have : 0 < u.toInt * x.toInt := Int.mul_pos_of_neg_of_neg h1 h2
          simp [h1, h2, show ¬ u.toInt * x.toInt < 0 by omega, Int.neg_mul_neg]
        · have hle : u.toInt * x.toInt ≤ 0 :=
            Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          by_cases h0 : u.toInt * x.toInt < 0
          · simp [h1, h2, h0, Int.neg_mul]
          · have hx0 : x.toInt = 0 := by
              rcases Int.mul_eq_zero.mp (by omega : u.toInt * x.toInt = 0) with h | h <;> omega
            simp [h1, hx0]
        · have hle : u.toInt * x.toInt ≤ 0 :=
            Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          by_cases h0 : u.toInt * x.toInt < 0
          · simp [h1, h2, h0, Int.mul_neg]
          · have hu0 : u.toInt = 0 := by
              rcases Int.mul_eq_zero.mp (by omega : u.toInt * x.toInt = 0) with h | h <;> omega
            simp [h2, hu0]
        · have : 0 ≤ u.toInt * x.toInt := Int.mul_nonneg (by omega) (by omega)
          simp [h1, h2, show ¬ u.toInt * x.toInt < 0 by omega]
      have hle : iabs (u.toInt * x.toInt) ≤ 2 ^ 31 * 2 ^ 31 := hmul ▸ habs
      unfold iabs at hle; omega
    rw [show p = u.signExtend 64 * x.signExtend 64 from rfl, BitVec.toInt_mul, huS, hxS]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hsp := bv64_split_toInt p
  rw [hlo, hhi, hpInt] at hsp
  exact hsp

theorem sg_mac_acc_arith (lo1 hi1 lo2 hi2 cin : BitVec 32)
    (hbnd : iabs hi1.toInt + iabs hi2.toInt + 4 < 2 ^ 31) :
    let s1 := lo1 + lo2
    let c1 := if s1 < lo2 then 1#32 else 0#32
    let s2 := s1 + cin
    let c2 := if s2 < cin then 1#32 else 0#32
    let hi' := cin.sshiftRight 31 + (hi1 + hi2) + c1 + c2
    (s2.toNat : Int) + 2 ^ 32 * hi'.toInt =
      ((lo1.toNat : Int) + 2 ^ 32 * hi1.toInt) +
      ((lo2.toNat : Int) + 2 ^ 32 * hi2.toInt) + cin.toInt := by
  intro s1 c1 s2 c2 hi'
  have hc1 : (lo1.toNat : Int) + lo2.toNat = s1.toNat + 2 ^ 32 * c1.toNat := by
    dsimp only [s1, c1]
    have h1 := lo1.isLt; have h2 := lo2.isLt
    by_cases hlt : lo1 + lo2 < lo2
    · simp only [hlt, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
      have hlt' : (lo1.toNat + lo2.toNat) % 2 ^ 32 < lo2.toNat := by simpa [BitVec.lt_def] using hlt
      omega
    · simp only [hlt, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
      have hge' : ¬ (lo1.toNat + lo2.toNat) % 2 ^ 32 < lo2.toNat := by
        simpa [BitVec.lt_def] using hlt
      omega
  have hc2 : (s1.toNat : Int) + cin.toNat = s2.toNat + 2 ^ 32 * c2.toNat := by
    dsimp only [s2, c2]
    have h1 := s1.isLt; have h2 := cin.isLt
    by_cases hlt : s1 + cin < cin
    · simp only [hlt, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
      have hlt' : (s1.toNat + cin.toNat) % 2 ^ 32 < cin.toNat := by simpa [BitVec.lt_def] using hlt
      omega
    · simp only [hlt, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
      have hge' : ¬ (s1.toNat + cin.toNat) % 2 ^ 32 < cin.toNat := by
        simpa [BitVec.lt_def] using hlt
      omega
  have hsr : (cin.sshiftRight 31).toInt = if cin.toInt < 0 then -1 else 0 := by
    rw [bv32_mask_sign]; by_cases h : cin.toInt < 0 <;> simp [h]
  have hcin : (cin.toNat : Int) = cin.toInt - 2 ^ 32 * (cin.sshiftRight 31).toInt := by
    rw [hsr, BitVec.toInt_eq_toNat_cond]; have := cin.isLt; split <;> omega
  have hc1n : (c1.toNat : Int) = 0 ∨ (c1.toNat : Int) = 1 := by
    dsimp only [c1]; split <;> simp
  have hc2n : (c2.toNat : Int) = 0 ∨ (c2.toNat : Int) = 1 := by
    dsimp only [c2]; split <;> simp
  have hhiInt : hi'.toInt =
    (cin.sshiftRight 31).toInt + hi1.toInt + hi2.toInt + c1.toNat + c2.toNat := by
    have hsum : hi' =
      BitVec.ofInt 32 ((cin.sshiftRight 31).toInt + hi1.toInt + hi2.toInt + c1.toNat + c2.toNat) :=
      by
      dsimp only [hi']
      rw [← @BitVec.ofInt_toInt 32 (cin.sshiftRight 31), ← @BitVec.ofInt_toInt 32 hi1,
        ← @BitVec.ofInt_toInt 32 hi2,
        show c1 = BitVec.ofInt 32 c1.toNat by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]; omega,
        show c2 = BitVec.ofInt 32 c2.toNat by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]; omega]
      repeat rw [bv32_ofInt_add]
      congr 1; grind
    rw [hsum]
    apply bv32_ofInt_toInt_exact <;> (unfold iabs at hbnd; rw [hsr]; split <;> omega)
  rw [hhiInt]
  omega

/-- Signed `L`-limb value stored at `baseW..baseW+L-1` in `fs.mem` (limbs `0..L-2` unsigned,
top limb `L-1` signed two's complement). -/
noncomputable def memSignedVal (fs : FastState) (baseW : Nat) : Nat → Int
  | 0 => 0
  | 1 => (fs.mem (BitVec.ofNat 10 baseW)).toInt
  | k + 2 => (fs.mem (BitVec.ofNat 10 baseW)).toNat + 2 ^ 32 * memSignedVal fs (baseW + 1) (k + 1)

/-- Unsigned `k`-limb prefix value stored at `baseW..baseW+k-1` in `fs.mem`. -/
def memUnsignedVal (fs : FastState) (baseW : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => (fs.mem (BitVec.ofNat 10 baseW)).toNat + 2 ^ 32 * memUnsignedVal fs (baseW + 1) k

theorem memSignedVal_eq_prefix (fs : FastState) (baseW : Nat) :
    ∀ k : Nat, memSignedVal fs baseW (k + 1) =
      memUnsignedVal fs baseW k + 2 ^ (32 * k) * (fs.mem (BitVec.ofNat 10 (baseW + k))).toInt
  | 0 => by simp [memSignedVal, memUnsignedVal]
  | k + 1 => by
    rw [memSignedVal, memUnsignedVal, memSignedVal_eq_prefix fs (baseW + 1) k]
    have hpow : (2 : Int) ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
      rw [← Int.pow_add]; congr 1; omega
    rw [hpow, show baseW + 1 + k = baseW + (k + 1) by omega]
    grind

theorem memUnsignedVal_snoc (fs : FastState) (baseW : Nat) :
    ∀ k : Nat, memUnsignedVal fs baseW (k + 1) =
      memUnsignedVal fs baseW k + 2 ^ (32 * k) * (fs.mem (BitVec.ofNat 10 (baseW + k))).toNat
  | 0 => by simp [memUnsignedVal]
  | k + 1 => by
    have h1 : memUnsignedVal fs baseW (k + 2) =
        (fs.mem (BitVec.ofNat 10 baseW)).toNat + 2 ^ 32 * memUnsignedVal fs (baseW + 1) (k + 1) :=
          rfl
    have h2 : memUnsignedVal fs baseW (k + 1) =
        (fs.mem (BitVec.ofNat 10 baseW)).toNat + 2 ^ 32 * memUnsignedVal fs (baseW + 1) k := rfl
    rw [h1, h2, memUnsignedVal_snoc fs (baseW + 1) k]
    have hpow : (2 : Int) ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
      rw [← Int.pow_add]; congr 1; omega
    rw [hpow, show baseW + 1 + k = baseW + (k + 1) by omega]
    grind

theorem memUnsignedVal_congr {fs1 fs2 : FastState} {baseW : Nat} :
    ∀ k : Nat,
      (∀ j < k, fs1.mem (BitVec.ofNat 10 (baseW + j)) = fs2.mem (BitVec.ofNat 10 (baseW + j))) →
      memUnsignedVal fs1 baseW k = memUnsignedVal fs2 baseW k
  | 0, _ => rfl
  | k + 1, h => by
    have h0 : fs1.mem (BitVec.ofNat 10 baseW) = fs2.mem (BitVec.ofNat 10 baseW) := by
      simpa using h 0 (by omega)
    have hrec :=
      memUnsignedVal_congr (fs1 := fs1) (fs2 := fs2) (baseW := baseW + 1) k (fun j hj => by
      have h1 := h (j + 1) (by omega)
      rwa [show baseW + (j + 1) = baseW + 1 + j by omega] at h1)
    rw [memUnsignedVal, memUnsignedVal, h0, hrec]

private theorem memUnsignedVal_range (fs : FastState) (baseW : Nat) :
    ∀ k : Nat, 0 ≤ memUnsignedVal fs baseW k ∧ memUnsignedVal fs baseW k < 2 ^ (32 * k)
  | 0 => by simp [memUnsignedVal]
  | j + 1 => by
    have ih := memUnsignedVal_range fs baseW j
    rw [memUnsignedVal_snoc]
    have hlt := (fs.mem (BitVec.ofNat 10 (baseW + j))).isLt
    have hpow : (2 : Int) ^ (32 * (j + 1)) = 2 ^ (32 * j) * 2 ^ 32 := by rw [← Int.pow_add]; congr 1
    have hpos : (0 : Int) < 2 ^ (32 * j) := int_pow_pos (by decide) (32 * j)
    have hm1 : 0 ≤ 2 ^ (32 * j) * ((fs.mem (BitVec.ofNat 10 (baseW + j))).toNat : Int) :=
      Int.mul_nonneg (Int.le_of_lt hpos) (by omega)
    have hm2 : 2 ^ (32 * j) * ((fs.mem (BitVec.ofNat 10 (baseW + j))).toNat : Int) ≤
        2 ^ (32 * j) * (2 ^ 32 - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hpos)
    rw [hpow]; omega

theorem memSignedVal_range (fs : FastState) (baseW k : Nat) :
    -(2 ^ (32 * (k + 1) - 1) : Int) ≤ memSignedVal fs baseW (k + 1) ∧
    memSignedVal fs baseW (k + 1) < 2 ^ (32 * (k + 1) - 1) := by
  rw [memSignedVal_eq_prefix]
  have hu := memUnsignedVal_range fs baseW k
  have ht1 : -(2 ^ 31 : Int) ≤ (fs.mem (BitVec.ofNat 10 (baseW + k))).toInt := by
    simpa using (fs.mem (BitVec.ofNat 10 (baseW + k))).le_toInt
  have ht2 : (fs.mem (BitVec.ofNat 10 (baseW + k))).toInt ≤ 2 ^ 31 - 1 := by
    have := (fs.mem (BitVec.ofNat 10 (baseW + k))).toInt_lt; simp at this; omega
  have hpow : (2 : Int) ^ (32 * (k + 1) - 1) = 2 ^ (32 * k) * 2 ^ 31 := by
    rw [← Int.pow_add]; congr 1
  have hpos : (0 : Int) < 2 ^ (32 * k) := int_pow_pos (by decide) (32 * k)
  have hm1 := Int.mul_le_mul_of_nonneg_left ht1 (Int.le_of_lt hpos)
  have hm2 := Int.mul_le_mul_of_nonneg_left ht2 (Int.le_of_lt hpos)
  rw [hpow]; omega

theorem memSignedVal_congr {fs1 fs2 : FastState} {baseW k : Nat}
    (h : ∀ j < k + 1,
      fs1.mem (BitVec.ofNat 10 (baseW + j)) = fs2.mem (BitVec.ofNat 10 (baseW + j))) :
    memSignedVal fs1 baseW (k + 1) = memSignedVal fs2 baseW (k + 1) := by
  rw [memSignedVal_eq_prefix, memSignedVal_eq_prefix,
    memUnsignedVal_congr k (fun j hj => h j (by omega)), h k (by omega)]

theorem memSignedVal_shrink {fs : FastState} {baseW L1 L2 : Nat}
    (h1 : 1 ≤ L1) (h12 : L1 ≤ L2)
    (hval : iabs (memSignedVal fs baseW L2) < 2 ^ (32 * L1 - 1)) :
    memSignedVal fs baseW L1 = memSignedVal fs baseW L2 := by
  -- Proof: `memSignedVal fs baseW L1 ≡ memSignedVal fs baseW L2 (mod 2^(32*L1))`, and both lie in
  -- `[-2^(32*L1-1), 2^(32*L1-1))`!
  have hmod : ∀ a b : Nat, 1 ≤ a → a ≤ b →
      (2 : Int) ^ (32 * a) ∣ (memSignedVal fs baseW b - memSignedVal fs baseW a) := by
    intro a b ha hab
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hpre : ∀ c d : Nat, c ≤ d →
        (2 : Int) ^ (32 * c) ∣ (memUnsignedVal fs baseW d - memUnsignedVal fs baseW c) := by
      intro c d hcd
      induction hcd with
      | refl => exact ⟨0, by omega⟩
      | @step d' h ih =>
        rw [memUnsignedVal_snoc]
        rcases ih with ⟨q, hq⟩
        have hcd' : c ≤ d' := h
        have hpow : (2 : Int) ^ (32 * d') = 2 ^ (32 * c) * 2 ^ (32 * (d' - c)) := by
          rw [← Int.pow_add]; congr 1; omega
        refine ⟨q + 2 ^ (32 * (d' - c)) * (fs.mem (BitVec.ofNat 10 (baseW + d'))).toNat, ?_⟩
        rw [hpow]; grind
    have hda : a' ≤ b' := by omega
    rw [memSignedVal_eq_prefix, memSignedVal_eq_prefix]
    by_cases heq : a' = b'
    · subst heq; exact ⟨0, by omega⟩
    · have hlt : a' + 1 ≤ b' := by omega
      have h1 := hpre (a' + 1) b' hlt
      rw [memUnsignedVal_snoc] at h1
      have htop : ((fs.mem (BitVec.ofNat 10 (baseW + a'))).toNat : Int) -
          (fs.mem (BitVec.ofNat 10 (baseW + a'))).toInt =
          2 ^ 32 * (if (fs.mem (BitVec.ofNat 10 (baseW + a'))).toInt < 0 then 1 else 0) := by
        rw [BitVec.toInt_eq_toNat_cond]; have := (fs.mem (BitVec.ofNat 10 (baseW + a'))).isLt
        split <;> omega
      have hpow1 : (2 : Int) ^ (32 * b') = 2 ^ (32 * (a' + 1)) * 2 ^ (32 * (b' - (a' + 1))) := by
        rw [← Int.pow_add]; congr 1; omega
      have hpow2 : (2 : Int) ^ (32 * (a' + 1)) = 2 ^ (32 * a') * 2 ^ 32 := by
        rw [← Int.pow_add]; congr 1
      rcases h1 with ⟨q, hq⟩
      refine ⟨q + 2 ^ (32 * (b' - (a' + 1))) * (fs.mem (BitVec.ofNat 10 (baseW + b'))).toInt +
        (if (fs.mem (BitVec.ofNat 10 (baseW + a'))).toInt < 0 then 1 else 0), ?_⟩
      rw [hpow1]
      have : memUnsignedVal fs baseW b' +
          2 ^ (32 * (a' +
            1)) * 2 ^ (32 * (b' - (a' + 1))) * (fs.mem (BitVec.ofNat 10 (baseW + b'))).toInt -
          (memUnsignedVal fs baseW a' +
            2 ^ (32 * a') * (fs.mem (BitVec.ofNat 10 (baseW + a'))).toInt) =
          (memUnsignedVal fs baseW b' - (memUnsignedVal fs baseW a' +
            2 ^ (32 * a') * (fs.mem (BitVec.ofNat 10 (baseW + a'))).toNat)) +
          2 ^ (32 * a') * ((fs.mem (BitVec.ofNat 10 (baseW +
            a'))).toNat - (fs.mem (BitVec.ofNat 10 (baseW + a'))).toInt) +
          2 ^ (32 * (a' +
            1)) * (2 ^ (32 * (b' - (a' + 1))) * (fs.mem (BitVec.ofNat 10 (baseW + b'))).toInt) := by
            grind
      rw [this, hq, htop, ← Int.mul_assoc, ← hpow2]; grind
  have hrng : -(2 ^ (32 * L1 - 1) : Int) ≤ memSignedVal fs baseW L1 ∧
      memSignedVal fs baseW L1 < 2 ^ (32 * L1 - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, L1 = k + 1 := ⟨L1 - 1, by omega⟩
    rw [memSignedVal_eq_prefix]
    have hu : 0 ≤ memUnsignedVal fs baseW k ∧ memUnsignedVal fs baseW k < 2 ^ (32 * k) := by
      clear hmod hval
      induction k with
      | zero => simp [memUnsignedVal]
      | succ j ih =>
        rw [memUnsignedVal_snoc]
        have hlt := (fs.mem (BitVec.ofNat 10 (baseW + j))).isLt
        have hpow : (2 : Int) ^ (32 * (j + 1)) = 2 ^ (32 * j) * 2 ^ 32 := by
          rw [← Int.pow_add]; congr 1
        have hpos : (0 : Int) < 2 ^ (32 * j) := int_pow_pos (by decide) (32 * j)
        have hm1 : 0 ≤ 2 ^ (32 * j) * ((fs.mem (BitVec.ofNat 10 (baseW + j))).toNat : Int) :=
          Int.mul_nonneg (Int.le_of_lt hpos) (by omega)
        have hm2 : 2 ^ (32 * j) * ((fs.mem (BitVec.ofNat 10 (baseW + j))).toNat : Int) ≤
            2 ^ (32 * j) * (2 ^ 32 - 1) :=
              Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hpos)
        rw [hpow]; grind
    have ht1 : -(2 ^ 31 : Int) ≤ (fs.mem (BitVec.ofNat 10 (baseW + k))).toInt := by
      simpa using (fs.mem (BitVec.ofNat 10 (baseW + k))).le_toInt
    have ht2 : (fs.mem (BitVec.ofNat 10 (baseW + k))).toInt ≤ 2 ^ 31 - 1 := by
      have := (fs.mem (BitVec.ofNat 10 (baseW + k))).toInt_lt; simp at this; omega
    have hpow : (2 : Int) ^ (32 * (k + 1) - 1) = 2 ^ (32 * k) * 2 ^ 31 := by
      rw [← Int.pow_add]; congr 1
    have hpos : (0 : Int) < 2 ^ (32 * k) := int_pow_pos (by decide) (32 * k)
    have hm1 := Int.mul_le_mul_of_nonneg_left ht1 (Int.le_of_lt hpos)
    have hm2 := Int.mul_le_mul_of_nonneg_left ht2 (Int.le_of_lt hpos)
    rw [hpow]; grind
  rcases hmod L1 L2 h1 h12 with ⟨q, hq⟩
  have hpow : (2 : Int) ^ (32 * L1) = 2 * 2 ^ (32 * L1 - 1) := by
    rw [show 32 * L1 = (32 * L1 - 1) + 1 by omega, Int.pow_succ]; grind
  have hpos : (0 : Int) < 2 ^ (32 * L1 - 1) := int_pow_pos (by decide) (32 * L1 - 1)
  have hdiff : iabs (memSignedVal fs baseW L2 - memSignedVal fs baseW L1) < 2 ^ (32 * L1) := by
    rw [hpow]; unfold iabs at hval ⊢; omega
  have hq0 : q = 0 := by
    rw [hq] at hdiff
    by_cases hqp : 1 ≤ q
    · have :=
        Int.mul_le_mul_of_nonneg_left hqp (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) <
        2) (32 * L1)))
      unfold iabs at hdiff; omega
    · by_cases hqn : q ≤ -1
      · have :=
          Int.mul_le_mul_of_nonneg_left hqn (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) <
          2) (32 * L1)))
        unfold iabs at hdiff; omega
      · omega
  rw [hq0, Int.mul_zero] at hq; omega


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
