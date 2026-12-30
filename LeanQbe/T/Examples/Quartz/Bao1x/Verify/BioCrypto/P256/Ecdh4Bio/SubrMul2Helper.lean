/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SLRun

/-!
# Lockstep 4×8 Streaming Multiplication Helper (`Ecdh4Bio.SubrMul2Helper`)

Zero-Kraken-signature `CoreObsIoExec` verification of `fe_mul2_helper` (`c1@0x0b9c`, `c2@0x09c0`)
plus the shared pure 4-limb schoolbook MAC specification (`wmac1`, `hStep4`, `mul2HelperWords`)
reused by `SubrMul2Master`:
- Pops 4 high limbs `a[4..7]` and 8 limbs `b[0..7]` from `m2h`.
- Streams out 12 little-endian 32-bit words `mul2HelperWords a4 a5 a6 a7 b` to `h2m` satisfying
  `evalWords32 (mul2HelperWords a4 a5 a6 a7 b) = (a4 + 2^32*a5 + 2^64*a6 + 2^96*a7) * evalWords32
  b`.
- Preserves `sp`, `ra`, `a1`, `a2` and all stack slots outside `[sp0 - 16, sp0 - 12)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio (bv32_even_and_not1)

@[expose] public section

/-! ## 1. Pure 4-Limb Schoolbook MAC Specification & Arithmetic -/

private theorem bv32_mul_mulhu_exact (a b : BitVec 32) :
    (a * b).toNat + 2 ^ 32 * (rvMulhu a b).toNat = a.toNat * b.toNat := by
  have hlo : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 32 := BitVec.toNat_mul a b
  have hhi : (rvMulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 32 := by
    unfold rvMulhu
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.toNat_setWidth,
      Nat.shiftRight_eq_div_pow]
    have ha := a.isLt; have hb := b.isLt
    have h1 : a.toNat % 2 ^ 64 = a.toNat := Nat.mod_eq_of_lt (by omega)
    have h2 : b.toNat % 2 ^ 64 = b.toNat := Nat.mod_eq_of_lt (by omega)
    have hmul : a.toNat * b.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul (by
        omega : a.toNat ≤ 2 ^ 32 -
          1) (by omega : b.toNat ≤ 2 ^ 32 - 1))
        (by decide)
    rw [h1, h2, Nat.mod_eq_of_lt hmul]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hlo, hhi]
  exact Nat.mod_add_div (a.toNat * b.toNat) (2 ^ 32)

private theorem bv32_add_carry_nat' (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (if (a + b).ult b then 1#32 else 0#32).toNat = a.toNat + b.toNat := by
  have hult : (if (a + b).ult b then 1#32 else 0#32).toNat =
      if (a + b).toNat < b.toNat then 1 else 0 := by
    unfold BitVec.ult; by_cases h : (a + b).toNat < b.toNat
    · simp only [h, decide_true, ↓reduceIte]; rfl
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [hult, BitVec.toNat_add]
  have ha := a.isLt; have hb := b.isLt
  by_cases h : a.toNat + b.toNat < 2 ^ 32
  · rw [Nat.mod_eq_of_lt h, ite_eq_right_iff.mpr (by omega)]; omega
  · have hmod : (a.toNat + b.toNat) % 2 ^ 32 = a.toNat + b.toNat - 2 ^ 32 := by omega
    rw [hmod, ite_eq_left_iff.mpr (by omega)]; omega

/-- One `H_WMAC_A0` / `M2_WMAC` step: `(wdst', cout) = wmac1 ai b wdst cin`. -/
noncomputable def wmac1 (ai b wdst cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let lo := ai * b
  let hi := rvMulhu ai b
  let s1 := lo + cin
  let w' := wdst + s1
  let c1 := if s1.ult cin then 1#32 else 0#32
  let c2 := if w'.ult s1 then 1#32 else 0#32
  (w', (hi + c1) + c2)

theorem wmac1_arith (ai b wdst cin : BitVec 32) :
    (wmac1 ai b wdst cin).1.toNat + 2 ^ 32 * (wmac1 ai b wdst cin).2.toNat =
      wdst.toNat + cin.toNat + ai.toNat * b.toNat := by
  unfold wmac1
  dsimp only
  have hm := bv32_mul_mulhu_exact ai b
  have ha1 := bv32_add_carry_nat' (ai * b) cin
  have ha2 := bv32_add_carry_nat' wdst (ai * b + cin)
  have hsum : wdst.toNat + cin.toNat + ai.toNat * b.toNat < 2 ^ 64 := by
    have ha := ai.isLt; have hb := b.isLt; have hw := wdst.isLt; have hc := cin.isLt
    have hmul : ai.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hbound : (2 ^ 32 - 1) + (2 ^ 32 - 1) + (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 64 := by decide
    omega
  have hc1 : (if (ai * b + cin).ult cin then 1#32 else 0#32).toNat ≤ 1 := by
    unfold BitVec.ult; split <;> decide
  have hc2 : (if (wdst + (ai * b + cin)).ult (ai * b + cin) then 1#32 else 0#32).toNat ≤ 1 := by
    unfold BitVec.ult; split <;> decide
  have hsumC : (rvMulhu ai b).toNat + (if (ai * b + cin).ult cin then 1#32 else 0#32).toNat +
      (if (wdst + (ai * b + cin)).ult (ai * b + cin) then 1#32 else 0#32).toNat < 2 ^ 32 := by
    have h1 : (wdst + (ai * b + cin)).toNat + 2 ^ 32 * ((rvMulhu ai b).toNat +
        (if (ai * b + cin).ult cin then 1#32 else 0#32).toNat +
        (if (wdst + (ai * b + cin)).ult (ai * b + cin) then 1#32 else 0#32).toNat) =
        wdst.toNat + cin.toNat + ai.toNat * b.toNat := by omega
    have hlt := Nat.lt_of_le_of_lt (by
      omega : 2 ^ 32 * ((rvMulhu ai b).toNat +
        (if (ai * b + cin).ult cin then 1#32 else 0#32).toNat +
        (if (wdst + (ai * b + cin)).ult (ai * b + cin) then 1#32 else 0#32).toNat) < 2 ^ 64)
      (Nat.lt_succ_self _)
    have hlt2 : 2 ^ 32 * ((rvMulhu ai b).toNat +
        (if (ai * b + cin).ult cin then 1#32 else 0#32).toNat +
        (if (wdst + (ai * b + cin)).ult (ai * b + cin) then 1#32 else 0#32).toNat) < 2 ^ 32 *
          2 ^ 32 := by
      have : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt2
  have hc12 : ((rvMulhu ai b + if (ai * b + cin).ult cin then 1#32 else 0#32) +
      if (wdst + (ai * b + cin)).ult (ai * b + cin) then 1#32 else 0#32).toNat =
      (rvMulhu ai b).toNat + (if (ai * b + cin).ult cin then 1#32 else 0#32).toNat +
      (if (wdst + (ai * b + cin)).ult (ai * b + cin) then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]
    have h1 : (rvMulhu ai b).toNat +
      (if (ai * b + cin).ult cin then 1#32 else 0#32).toNat < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt h1]
    exact Nat.mod_eq_of_lt hsumC
  rw [hc12]
  omega

/-- Pure 4-limb MAC step matching `H_STEP` / `M2_STEP_2`:
`(out, w1', w2', w3', c3) = hStep4 a0 a1 a2 a3 b w0 w1 w2 w3`. -/
noncomputable def hStep4 (a0 a1 a2 a3 b w0 w1 w2 w3 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let lo0 := a0 * b
  let hi0 := rvMulhu a0 b
  let out := lo0 + w0
  let c0 := hi0 + if out.ult w0 then 1#32 else 0#32
  let (w1', c1) := wmac1 a1 b w1 c0
  let (w2', c2) := wmac1 a2 b w2 c1
  let (w3', c3) := wmac1 a3 b w3 c2
  (out, w1', w2', w3', c3)

theorem hStep4_arith (a0 a1 a2 a3 b w0 w1 w2 w3 : BitVec 32) :
    let (out, u0, u1, u2, u3) := hStep4 a0 a1 a2 a3 b w0 w1 w2 w3
    out.toNat + 2 ^ 32 *
      (u0.toNat + 2 ^ 32 * (u1.toNat + 2 ^ 32 * (u2.toNat + 2 ^ 32 * u3.toNat))) =
      (w0.toNat + 2 ^ 32 * (w1.toNat + 2 ^ 32 * (w2.toNat + 2 ^ 32 * w3.toNat))) +
      (a0.toNat + 2 ^ 32 * (a1.toNat + 2 ^ 32 * (a2.toNat + 2 ^ 32 * a3.toNat))) * b.toNat := by
  unfold hStep4
  dsimp only
  have hm0 := bv32_mul_mulhu_exact a0 b
  have ha0 := bv32_add_carry_nat' (a0 * b) w0
  have hhi0 : (rvMulhu a0 b).toNat ≤ 2 ^ 32 - 2 := by
    have ha := a0.isLt; have hb := b.isLt
    have hmul : a0.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hbound : (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 32 * (2 ^ 32 - 1) := by decide
    have hlt := Nat.lt_of_le_of_lt (by
      omega : 2 ^ 32 * (rvMulhu a0 b).toNat ≤ (2 ^ 32 - 1) *
        (2 ^ 32 - 1)) hbound
    have hlt2 := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have hc0b : (if (a0 * b + w0).ult w0 then 1#32 else 0#32).toNat ≤ 1 := by
    unfold BitVec.ult; split <;> decide
  have hc0t : (rvMulhu a0 b + if (a0 * b + w0).ult w0 then 1#32 else 0#32).toNat =
      (rvMulhu a0 b).toNat + (if (a0 * b + w0).ult w0 then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  let c0 := rvMulhu a0 b + if (a0 * b + w0).ult w0 then 1#32 else 0#32
  have hw1 := wmac1_arith a1 b w1 c0
  have hw2 := wmac1_arith a2 b w2 (wmac1 a1 b w1 c0).2
  have hw3 := wmac1_arith a3 b w3 (wmac1 a2 b w2 (wmac1 a1 b w1 c0).2).2
  have hmulDist :
      (a0.toNat + 2 ^ 32 * (a1.toNat + 2 ^ 32 * (a2.toNat + 2 ^ 32 * a3.toNat))) * b.toNat =
      a0.toNat * b.toNat + 2 ^ 32 * (a1.toNat * b.toNat +
        2 ^ 32 * (a2.toNat * b.toNat + 2 ^ 32 * (a3.toNat * b.toNat))) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  rw [hmulDist]
  lia

/-- 4-limb × `bs` streaming product (emits `bs.length` words then final 4 accumulator words). -/
noncomputable def mul2HelperLoop (a0 a1 a2 a3 w0 w1 w2 w3 : BitVec 32) :
    List (BitVec 32) → List (BitVec 32)
  | [] => [w0, w1, w2, w3]
  | b :: rest =>
    let (out, u0, u1, u2, u3) := hStep4 a0 a1 a2 a3 b w0 w1 w2 w3
    out :: mul2HelperLoop a0 a1 a2 a3 u0 u1 u2 u3 rest

/-- The 12-word product `a[4..7] * b[0..7]` streamed by `fe_mul2_helper`. -/
noncomputable def mul2HelperWords (a4 a5 a6 a7 : BitVec 32) (bs : List (BitVec 32)) :
    List (BitVec 32) :=
  mul2HelperLoop a4 a5 a6 a7 0#32 0#32 0#32 0#32 bs

theorem mul2HelperLoop_length (a0 a1 a2 a3 w0 w1 w2 w3 : BitVec 32) (bs : List (BitVec 32)) :
    (mul2HelperLoop a0 a1 a2 a3 w0 w1 w2 w3 bs).length = bs.length + 4 := by
  induction bs generalizing w0 w1 w2 w3 with
  | nil => rfl
  | cons b rest ih =>
    unfold mul2HelperLoop
    simp only [List.length_cons, ih]

theorem evalWords32_cons (w : BitVec 32) (ws : List (BitVec 32)) :
    evalWords32 (w :: ws) = w.toNat + 2 ^ 32 * evalWords32 ws := by
  simp [evalWords32, LimbGrind.evalRadix]

theorem evalWords32_mul2HelperLoop (a0 a1 a2 a3 w0 w1 w2 w3 : BitVec 32) (bs : List (BitVec 32)) :
    evalWords32 (mul2HelperLoop a0 a1 a2 a3 w0 w1 w2 w3 bs) =
      (w0.toNat + 2 ^ 32 * (w1.toNat + 2 ^ 32 * (w2.toNat + 2 ^ 32 * w3.toNat))) +
      (a0.toNat + 2 ^ 32 * (a1.toNat + 2 ^ 32 * (a2.toNat + 2 ^ 32 * a3.toNat))) *
        evalWords32 bs := by
  induction bs generalizing w0 w1 w2 w3 with
  | nil =>
    simp only [mul2HelperLoop, evalWords32_cons, show evalWords32 [] = 0 from rfl,
      Nat.mul_zero, Nat.add_zero]
  | cons b rest ih =>
    unfold mul2HelperLoop
    dsimp only
    rw [evalWords32_cons, ih, evalWords32_cons]
    have hs := hStep4_arith a0 a1 a2 a3 b w0 w1 w2 w3
    dsimp only at hs
    have hmulA : (a0.toNat + 2 ^ 32 * (a1.toNat + 2 ^ 32 * (a2.toNat + 2 ^ 32 * a3.toNat))) *
        (b.toNat + 2 ^ 32 * evalWords32 rest) =
        (a0.toNat + 2 ^ 32 * (a1.toNat + 2 ^ 32 * (a2.toNat + 2 ^ 32 * a3.toNat))) * b.toNat +
        2 ^ 32 * ((a0.toNat + 2 ^ 32 * (a1.toNat + 2 ^ 32 * (a2.toNat + 2 ^ 32 * a3.toNat))) *
          evalWords32 rest) := by
      rw [Nat.mul_add, Nat.mul_left_comm]
    rw [hmulA, Nat.mul_add]
    lia

theorem evalWords32_mul2HelperWords (a4 a5 a6 a7 : BitVec 32) (bs : List (BitVec 32)) :
    evalWords32 (mul2HelperWords a4 a5 a6 a7 bs) =
      (a4.toNat + 2 ^ 32 * (a5.toNat + 2 ^ 32 * (a6.toNat + 2 ^ 32 * a7.toNat))) *
        evalWords32 bs := by
  unfold mul2HelperWords
  rw [evalWords32_mul2HelperLoop]
  simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero, Nat.zero_add]

/-! ## 2. Machine Blocks & Execution Proof for `fe_mul2_helper` -/

/-- Shared 8-op `H_WMAC_A0` / `M2_WMAC` block at byte offset `pc`. -/
def wmacBlock (pc : Nat) (ai wdst cin cout : Reg) : List (Nat × MiniOp4 × Nat) :=
  [(pc,      .bin .mul   .a3 ai .a0, 4),
   (pc + 4,  .bin .mulhu cout ai .a0, 4),
   (pc + 8,  .bin .add   .a3 .a3 cin, 2),
   (pc + 10, .bin .add   wdst wdst .a3, 2),
   (pc + 12, .bin .sltu  .a5 .a3 cin, 4),
   (pc + 16, .bin .sltu  .a3 wdst .a3, 4),
   (pc + 20, .bin .add   cout cout .a5, 2),
   (pc + 22, .bin .add   cout cout .a3, 2)]

/-- Pure-step trace of any 8-op `wmacBlock` (zero memory accesses, zero IO). -/
def wmacTrace (pc : Nat) : List CoreStepSpec :=
  [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
   (BitVec.ofNat 32 (pc + 8), none, .pure), (BitVec.ofNat 32 (pc + 10), none, .pure),
   (BitVec.ofNat 32 (pc + 12), none, .pure), (BitVec.ofNat 32 (pc + 16), none, .pure),
   (BitVec.ofNat 32 (pc + 20), none, .pure), (BitVec.ofNat 32 (pc + 22), none, .pure)]

/-- 7-op head of `H_STEP` (`pop b -> a0; mul; mulhu; add; push out; sltu; add`). -/
def hStepHeadBlock (pc : Nat) (m2h h2m : FifoId) (w0 : Reg) : List (Nat × MiniOp4 × Nat) :=
  [(pc,      .fifoPop .a0 m2h, 4),
   (pc + 4,  .bin .mul   .a3 .s0 .a0, 4),
   (pc + 8,  .bin .mulhu .ra .s0 .a0, 4),
   (pc + 12, .bin .add   .a3 .a3 w0, 2),
   (pc + 14, .fifoPush h2m .a3, 2),
   (pc + 16, .bin .sltu  .a5 .a3 w0, 4),
   (pc + 20, .bin .add   .ra .ra .a5, 4)]

def hStepTrace (pc : Nat) (m2h h2m : FifoId) (b out : BitVec 32) : List CoreStepSpec :=
  [(BitVec.ofNat 32 pc, none, .fifoPop m2h b),
   (BitVec.ofNat 32 (pc + 4), none, .pure),
   (BitVec.ofNat 32 (pc + 8), none, .pure),
   (BitVec.ofNat 32 (pc + 12), none, .pure),
   (BitVec.ofNat 32 (pc + 14), none, .fifoPush h2m out),
   (BitVec.ofNat 32 (pc + 16), none, .pure),
   (BitVec.ofNat 32 (pc + 20), none, .pure)] ++
  wmacTrace (pc + 24) ++ wmacTrace (pc + 48) ++ wmacTrace (pc + 72)

def mul2HelperProBlock (basePc : Nat) (m2h : FifoId) : List (Nat × MiniOp4 × Nat) :=
  [(basePc,      .imm .addi .sp .sp (-16), 2),
   (basePc + 2,  .sw .ra .sp 0, 2),
   (basePc + 4,  .fifoPop .s0 m2h, 2),
   (basePc + 6,  .fifoPop .s1 m2h, 2),
   (basePc + 8,  .fifoPop .gp m2h, 2),
   (basePc + 10, .fifoPop .tp m2h, 2),
   (basePc + 12, .imm .addi .t0 .x0 0, 2),
   (basePc + 14, .imm .addi .t1 .x0 0, 2),
   (basePc + 16, .imm .addi .t2 .x0 0, 2),
   (basePc + 18, .imm .addi .x26 .x0 0, 2),
   (basePc + 20, .imm .addi .x27 .x0 4, 2),
   (basePc + 22, .nop, 2)]

def mul2HelperRotBlock (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc + 216, .bin .add .a3 .x0 .t0, 2),
   (basePc + 218, .bin .add .t0 .x0 .t2, 2),
   (basePc + 220, .bin .add .t2 .x0 .a3, 2),
   (basePc + 222, .bin .add .a3 .x0 .t1, 2),
   (basePc + 224, .bin .add .t1 .x0 .x26, 2),
   (basePc + 226, .bin .add .x26 .x0 .a3, 2),
   (basePc + 228, .imm .addi .x27 .x27 (-1), 2)]

noncomputable def mul2HelperEpiBlock (basePc : Nat) (h2m : FifoId) : List (Nat × MiniOp4 × Nat) :=
  [(basePc + 234, .fifoPush h2m .t0, 2),
   (basePc + 236, .fifoPush h2m .t1, 2),
   (basePc + 238, .fifoPush h2m .t2, 2),
   (basePc + 240, .fifoPush h2m .x26, 2),
   (basePc + 242, .lw .ra .sp 0, 2),
   (basePc + 244, .imm .addi .sp .sp 16, 2)]

abbrev FeMul2HelperCert (cid : CoreId) (basePc : Nat) (m2h h2m : FifoId) : Prop :=
  ((decodeSLBlock4 cid basePc 12 = some (mul2HelperProBlock basePc m2h) ∧
    decodeSLBlock4 cid (basePc + 24) 7 = some (hStepHeadBlock (basePc + 24) m2h h2m .t0) ∧
    decodeSLBlock4 cid (basePc + 48) 8 = some (wmacBlock (basePc + 48) .s1 .t1 .ra .a4) ∧
    decodeSLBlock4 cid (basePc + 72) 8 = some (wmacBlock (basePc + 72) .gp .t2 .a4 .ra)) ∧
   (decodeSLBlock4 cid (basePc + 96) 8 = some (wmacBlock (basePc + 96) .tp .x26 .ra .t0) ∧
    decodeSLBlock4 cid (basePc + 120) 7 = some (hStepHeadBlock (basePc + 120) m2h h2m .t1) ∧
    decodeSLBlock4 cid (basePc + 144) 8 = some (wmacBlock (basePc + 144) .s1 .t2 .ra .a4) ∧
    decodeSLBlock4 cid (basePc + 168) 8 = some (wmacBlock (basePc + 168) .gp .x26 .a4 .ra))) ∧
  ((decodeSLBlock4 cid (basePc + 192) 8 = some (wmacBlock (basePc + 192) .tp .t0 .ra .t1) ∧
    decodeSLBlock4 cid (basePc + 216) 7 = some (mul2HelperRotBlock basePc) ∧
    checkBranchAt cid (basePc + 230) 1 .x27 .x0 (-206) 4 = true ∧
    decodeSLBlock4 cid (basePc + 234) 6 = some (mul2HelperEpiBlock basePc h2m)) ∧
   (checkRetAt cid (basePc + 246) 2 = true ∧
    basePc + 248 < 0x1000 ∧ basePc % 2 = 0))

def mul2HelperRotTrace (basePc : Nat) : List CoreStepSpec :=
  [(BitVec.ofNat 32 (basePc + 216), none, .pure),
   (BitVec.ofNat 32 (basePc + 218), none, .pure),
   (BitVec.ofNat 32 (basePc + 220), none, .pure),
   (BitVec.ofNat 32 (basePc + 222), none, .pure),
   (BitVec.ofNat 32 (basePc + 224), none, .pure),
   (BitVec.ofNat 32 (basePc + 226), none, .pure),
   (BitVec.ofNat 32 (basePc + 228), none, .pure),
   (BitVec.ofNat 32 (basePc + 230), none, .pure)]

noncomputable def mul2HelperLoopTrace (basePc : Nat) (m2h h2m : FifoId)
    (a4 a5 a6 a7 : BitVec 32) :
    Nat → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → List (BitVec 32) → List CoreStepSpec
  | 0, _, _, _, _, _ => []
  | k + 1, w0, w1, w2, w3, b0 :: b1 :: rest =>
    let (o0, u1, u2, u3, u4) := hStep4 a4 a5 a6 a7 b0 w0 w1 w2 w3
    let (o1, v2, v3, v4, v5) := hStep4 a4 a5 a6 a7 b1 u1 u2 u3 u4
    hStepTrace (basePc + 24) m2h h2m b0 o0 ++
    hStepTrace (basePc + 120) m2h h2m b1 o1 ++
    mul2HelperRotTrace basePc ++
    mul2HelperLoopTrace basePc m2h h2m a4 a5 a6 a7 k v2 v3 v4 v5 rest
  | _ + 1, _, _, _, _, _ => []

noncomputable def mul2HelperTrace (basePc : Nat) (m2h h2m : FifoId) (sp0 : BitVec 32)
    (a4 a5 a6 a7 : BitVec 32) (bs : List (BitVec 32)) : List CoreStepSpec :=
  let hs := mul2HelperWords a4 a5 a6 a7 bs
  [(BitVec.ofNat 32 basePc, none, .pure),
   (BitVec.ofNat 32 (basePc + 2), some (true, sp0 - 16#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 4), none, .fifoPop m2h a4),
   (BitVec.ofNat 32 (basePc + 6), none, .fifoPop m2h a5),
   (BitVec.ofNat 32 (basePc + 8), none, .fifoPop m2h a6),
   (BitVec.ofNat 32 (basePc + 10), none, .fifoPop m2h a7),
   (BitVec.ofNat 32 (basePc + 12), none, .pure),
   (BitVec.ofNat 32 (basePc + 14), none, .pure),
   (BitVec.ofNat 32 (basePc + 16), none, .pure),
   (BitVec.ofNat 32 (basePc + 18), none, .pure),
   (BitVec.ofNat 32 (basePc + 20), none, .pure),
   (BitVec.ofNat 32 (basePc + 22), none, .pure)] ++
  mul2HelperLoopTrace basePc m2h h2m a4 a5 a6 a7 4 0#32 0#32 0#32 0#32 bs ++
  [(BitVec.ofNat 32 (basePc + 234), none, .fifoPush h2m (hs.getD 8 0#32)),
   (BitVec.ofNat 32 (basePc + 236), none, .fifoPush h2m (hs.getD 9 0#32)),
   (BitVec.ofNat 32 (basePc + 238), none, .fifoPush h2m (hs.getD 10 0#32)),
   (BitVec.ofNat 32 (basePc + 240), none, .fifoPush h2m (hs.getD 11 0#32)),
   (BitVec.ofNat 32 (basePc + 242), some (false, sp0 - 16#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 244), none, .pure),
   (BitVec.ofNat 32 (basePc + 246), none, .pure)]

private theorem i64_neg16_w32 : (-16 : Int64).toBitVec.setWidth 32 = 0xfffffff0#32 := rfl
private theorem i64_neg1_w32h : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := rfl
private theorem i64_neg206_w32 : (-206 : Int64).toBitVec.setWidth 32 = 0xffffff32#32 := rfl

private theorem bv32_add_neg16 (p : BitVec 32) :
    p + (-16 : Int64).toBitVec.setWidth 32 = p - 16#32 := by
  rw [i64_neg16_w32]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  change (p.toNat + 4294967280) % 2 ^ 32 = (2 ^ 32 - 16 + p.toNat) % 2 ^ 32
  omega

private theorem bv32_sub16_add16 (p : BitVec 32) :
    (p - 16#32) + (16 : Int64).toBitVec.setWidth 32 = p := by
  rw [show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl, BitVec.sub_add_cancel]

private theorem bv32_succ_add_neg1h {k : Nat} (_hk : k < 2 ^ 32) :
    BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
  rw [i64_neg1_w32h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change ((k + 1) % 2 ^ 32 + 4294967295) % 2 ^ 32 = k % 2 ^ 32
  omega

private theorem bv32_add_neg206_even {basePc : Nat} (hfit : basePc + 248 < 0x1000)
    (hev : basePc % 2 = 0) :
    (BitVec.ofNat 32 (basePc + 230) + (-206 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (basePc + 24) := by
  have h1 : BitVec.ofNat 32 (basePc + 230) + (-206 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (basePc + 24) := by
    rw [i64_neg206_w32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change ((basePc + 230) % 2 ^ 32 + 4294967090) % 2 ^ 32 = (basePc + 24) % 2 ^ 32
    omega
  rw [h1]; exact bv32_even_and_not1 (by omega) (by omega)

/-- Reusable 8-op `wmacBlock` execution theorem over `SRegs` (used by BOTH helper and master!). -/
theorem wmacBlock_exec {cid : CoreId} {pc : Nat} {ai wdst cin cout : Reg}
    (hblk : decodeSLBlock4 cid pc 8 = some (wmacBlock pc ai wdst cin cout))
    (r : SRegs) (im : Imem) (hload : coreImemLoaded cid im)
    (hcfg :
      (ai = .s1 ∧ wdst = .t1 ∧ cin = .ra ∧ cout = .a4) ∨
      (ai = .gp ∧ wdst = .t2 ∧ cin = .a4 ∧ cout = .ra) ∨
      (ai = .tp ∧ wdst = .x26 ∧ cin = .ra ∧ cout = .t0) ∨
      (ai = .s1 ∧ wdst = .t2 ∧ cin = .ra ∧ cout = .a4) ∨
      (ai = .gp ∧ wdst = .x26 ∧ cin = .a4 ∧ cout = .ra) ∨
      (ai = .tp ∧ wdst = .t0 ∧ cin = .ra ∧ cout = .t1)) :
    let (w', c') := wmac1 (r.get ai) r.a0 (r.get wdst) (r.get cin)
    let s1 := r.get ai * r.a0 + r.get cin
    CoreObsIoExec cid (wmacTrace pc)
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
      (fun c0 im0 =>
        c0 = ((((r.set wdst w').set cout c').set .a3 (if w'.ult s1 then 1#32 else 0#32)).set .a5
          (if s1.ult (r.get cin) then 1#32 else 0#32)).toCore
          (BitVec.ofNat 32 (pc + 24)) ∧ im0 = im) := by
  dsimp only
  have hend : slBlockEndPc pc (wmacBlock pc ai wdst cin cout) = pc + 24 := by
    simp only [wmacBlock, slBlockEndPc]
  have hpre : SLBlock4PreS cid (wmacBlock pc ai wdst cin cout) r im [] := by
    simp only [wmacBlock, SLBlock4PreS, Mini4PreS, and_self]
  have hrun := slBlock4S_exec hblk
    (r := r) (r' := ((((r.set wdst (wmac1 (r.get ai) r.a0 (r.get wdst) (r.get cin)).1).set cout
      (wmac1 (r.get ai) r.a0 (r.get wdst) (r.get cin)).2).set .a3
      (if (wmac1 (r.get ai) r.a0 (r.get wdst) (r.get cin)).1.ult (r.get ai * r.a0 +
        r.get cin) then 1#32 else 0#32)).set .a5
      (if (r.get ai * r.a0 + r.get cin).ult (r.get cin) then 1#32 else 0#32)))
    (im := im) (im' := im) (pops := []) (pops' := []) (tr := wmacTrace pc) hload hpre
    (by
      rcases hcfg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      · dsimp only [wmacBlock, wmacTrace, wmac1, evalSLBlock4S, execMini4S, evalBinOp4,
          SRegs.get, SRegs.set]; rfl)
  rw [hend] at hrun
  exact hrun.1

/-- Execution of `H_STEP` #1 (`(t0, t1, t2, x26) -> (t0=c3, t1=w1', t2=w2', x26=w3')`). -/
private theorem hStep1_exec {cid : CoreId} {pc : Nat} {m2h h2m : FifoId}
    (hh : decodeSLBlock4 cid pc 7 = some (hStepHeadBlock pc m2h h2m .t0))
    (hw1 : decodeSLBlock4 cid (pc + 24) 8 = some (wmacBlock (pc + 24) .s1 .t1 .ra .a4))
    (hw2 : decodeSLBlock4 cid (pc + 48) 8 = some (wmacBlock (pc + 48) .gp .t2 .a4 .ra))
    (hw3 : decodeSLBlock4 cid (pc + 72) 8 = some (wmacBlock (pc + 72) .tp .x26 .ra .t0))
    (r : SRegs) (im : Imem) (b out u1 u2 u3 u4 : BitVec 32)
    (hload : coreImemLoaded cid im)
    (hstep : hStep4 r.s0 r.s1 r.gp r.tp b r.t0 r.t1 r.t2 r.x26 = (out, u1, u2, u3, u4)) :
    ∃ ra' a3' a4' a5',
      CoreObsIoExec cid (hStepTrace pc m2h h2m b out)
        (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
        (fun c0 im0 =>
          c0 = { r with ra := ra', a0 := b, a3 := a3', a4 := a4', a5 := a5',
                        t0 := u4, t1 := u1, t2 := u2, x26 := u3 }.toCore
            (BitVec.ofNat 32 (pc + 96)) ∧ im0 = im) := by
  let lo0 := r.s0 * b
  let out0 := lo0 + r.t0
  let c0 := rvMulhu r.s0 b + if out0.ult r.t0 then 1#32 else 0#32
  let r1 := { r with a0 := b, a3 := out0, a5 := if out0.ult r.t0 then 1#32 else 0#32, ra := c0 }
  have hhd := slBlock4S_exec hh (r := r) (r' := r1) (im := im) (im' := im)
    (pops := [b]) (pops' := [])
    (tr := [(BitVec.ofNat 32 pc, none, .fifoPop m2h b),
            (BitVec.ofNat 32 (pc + 4), none, .pure),
            (BitVec.ofNat 32 (pc + 8), none, .pure),
            (BitVec.ofNat 32 (pc + 12), none, .pure),
            (BitVec.ofNat 32 (pc + 14), none, .fifoPush h2m out0),
            (BitVec.ofNat 32 (pc + 16), none, .pure),
            (BitVec.ofNat 32 (pc + 20), none, .pure)]) hload
    (by
      simp only [hStepHeadBlock, SLBlock4PreS, Mini4PreS]; exact ⟨List.cons_ne_nil _ _, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial⟩)
    (by
      dsimp only [hStepHeadBlock, evalSLBlock4S, execMini4S, evalBinOp4, SRegs.get, SRegs.set,
        List.headD_cons, List.tail_cons, r1, c0, out0, lo0])
  have heh : slBlockEndPc pc (hStepHeadBlock pc m2h h2m .t0) = pc + 24 := by
    simp only [hStepHeadBlock, slBlockEndPc]
  rw [heh] at hhd
  have hm1 := wmacBlock_exec hw1 r1 im hload (.inl ⟨rfl, rfl, rfl, rfl⟩)
  dsimp only [SRegs.get, SRegs.set] at hm1
  let w1p := wmac1 r.s1 b r.t1 c0
  let s1_1 := r.s1 * b + c0
  let r2 := { r1 with
    t1 := w1p.1, a4 := w1p.2,
    a3 := if w1p.1.ult s1_1 then 1#32 else 0#32, a5 := if s1_1.ult c0 then 1#32 else 0#32 }
  have hm2 := wmacBlock_exec hw2 r2 im hload (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))
  dsimp only [SRegs.get, SRegs.set] at hm2
  let w2p := wmac1 r.gp b r.t2 w1p.2
  let s1_2 := r.gp * b + w1p.2
  let r3 := { r2 with
    t2 := w2p.1, ra := w2p.2,
    a3 := if w2p.1.ult s1_2 then 1#32 else 0#32, a5 := if s1_2.ult w1p.2 then 1#32 else 0#32 }
  have hm3 := wmacBlock_exec hw3 r3 im hload (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)))
  dsimp only [SRegs.get, SRegs.set] at hm3
  let w3p := wmac1 r.tp b r.x26 w2p.2
  let s1_3 := r.tp * b + w2p.2
  have h1 : pc + 24 + 24 = pc + 48 := by omega
  have h2 : pc + 48 + 24 = pc + 72 := by omega
  have h3 : pc + 72 + 24 = pc + 96 := by omega
  rw [h1] at hm1; rw [h2] at hm2; rw [h3] at hm3
  have hEq : (out0, w1p.1, w2p.1, w3p.1, w3p.2) = (out, u1, u2, u3, u4) := hstep
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :
      out0 = out ∧ w1p.1 = u1 ∧ w2p.1 = u2 ∧ w3p.1 = u3 ∧ w3p.2 = u4 := by
    simpa only [Prod.mk.injEq] using hEq
  refine ⟨w2p.2, if w3p.1.ult s1_3 then 1#32 else 0#32, w1p.2,
    if s1_3.ult w2p.2 then 1#32 else 0#32, ?_⟩
  have hcomb2 := ((hhd.1.trans hm1).trans hm2).trans hm3
  dsimp only [hStepTrace, r3, r2, r1, w3p, w2p, w1p, s1_3, s1_2, s1_1] at hcomb2 ⊢
  simp only [List.append_assoc] at hcomb2 ⊢
  exact hcomb2

/-- Execution of `H_STEP` #2 (`(t1, t2, x26, t0) -> (t1=c3, t2=w1', x26=w2', t0=w3')`). -/
private theorem hStep2_exec {cid : CoreId} {pc : Nat} {m2h h2m : FifoId}
    (hh : decodeSLBlock4 cid pc 7 = some (hStepHeadBlock pc m2h h2m .t1))
    (hw1 : decodeSLBlock4 cid (pc + 24) 8 = some (wmacBlock (pc + 24) .s1 .t2 .ra .a4))
    (hw2 : decodeSLBlock4 cid (pc + 48) 8 = some (wmacBlock (pc + 48) .gp .x26 .a4 .ra))
    (hw3 : decodeSLBlock4 cid (pc + 72) 8 = some (wmacBlock (pc + 72) .tp .t0 .ra .t1))
    (r : SRegs) (im : Imem) (b out u1 u2 u3 u4 : BitVec 32)
    (hload : coreImemLoaded cid im)
    (hstep : hStep4 r.s0 r.s1 r.gp r.tp b r.t1 r.t2 r.x26 r.t0 = (out, u1, u2, u3, u4)) :
    ∃ ra' a3' a4' a5',
      CoreObsIoExec cid (hStepTrace pc m2h h2m b out)
        (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
        (fun c0 im0 =>
          c0 = { r with ra := ra', a0 := b, a3 := a3', a4 := a4', a5 := a5',
                        t1 := u4, t2 := u1, x26 := u2, t0 := u3 }.toCore
            (BitVec.ofNat 32 (pc + 96)) ∧ im0 = im) := by
  let lo0 := r.s0 * b
  let out0 := lo0 + r.t1
  let c0 := rvMulhu r.s0 b + if out0.ult r.t1 then 1#32 else 0#32
  let r1 := { r with a0 := b, a3 := out0, a5 := if out0.ult r.t1 then 1#32 else 0#32, ra := c0 }
  have hhd := slBlock4S_exec hh (r := r) (r' := r1) (im := im) (im' := im)
    (pops := [b]) (pops' := [])
    (tr := [(BitVec.ofNat 32 pc, none, .fifoPop m2h b),
            (BitVec.ofNat 32 (pc + 4), none, .pure),
            (BitVec.ofNat 32 (pc + 8), none, .pure),
            (BitVec.ofNat 32 (pc + 12), none, .pure),
            (BitVec.ofNat 32 (pc + 14), none, .fifoPush h2m out0),
            (BitVec.ofNat 32 (pc + 16), none, .pure),
            (BitVec.ofNat 32 (pc + 20), none, .pure)]) hload
    (by
      simp only [hStepHeadBlock, SLBlock4PreS, Mini4PreS]; exact ⟨List.cons_ne_nil _ _, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial⟩)
    (by
      dsimp only [hStepHeadBlock, evalSLBlock4S, execMini4S, evalBinOp4, SRegs.get, SRegs.set,
        List.headD_cons, List.tail_cons, r1, c0, out0, lo0])
  have heh : slBlockEndPc pc (hStepHeadBlock pc m2h h2m .t1) = pc + 24 := by
    simp only [hStepHeadBlock, slBlockEndPc]
  rw [heh] at hhd
  have hm1 := wmacBlock_exec hw1 r1 im hload (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))))
  dsimp only [SRegs.get, SRegs.set] at hm1
  let w1p := wmac1 r.s1 b r.t2 c0
  let s1_1 := r.s1 * b + c0
  let r2 := { r1 with
    t2 := w1p.1, a4 := w1p.2,
    a3 := if w1p.1.ult s1_1 then 1#32 else 0#32, a5 := if s1_1.ult c0 then 1#32 else 0#32 }
  have hm2 := wmacBlock_exec hw2 r2 im hload (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)))))
  dsimp only [SRegs.get, SRegs.set] at hm2
  let w2p := wmac1 r.gp b r.x26 w1p.2
  let s1_2 := r.gp * b + w1p.2
  let r3 := { r2 with
    x26 := w2p.1, ra := w2p.2,
    a3 := if w2p.1.ult s1_2 then 1#32 else 0#32, a5 := if s1_2.ult w1p.2 then 1#32 else 0#32 }
  have hm3 := wmacBlock_exec hw3 r3 im hload (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩)))))
  dsimp only [SRegs.get, SRegs.set] at hm3
  let w3p := wmac1 r.tp b r.t0 w2p.2
  let s1_3 := r.tp * b + w2p.2
  have h1 : pc + 24 + 24 = pc + 48 := by omega
  have h2 : pc + 48 + 24 = pc + 72 := by omega
  have h3 : pc + 72 + 24 = pc + 96 := by omega
  rw [h1] at hm1; rw [h2] at hm2; rw [h3] at hm3
  have hEq : (out0, w1p.1, w2p.1, w3p.1, w3p.2) = (out, u1, u2, u3, u4) := hstep
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :
      out0 = out ∧ w1p.1 = u1 ∧ w2p.1 = u2 ∧ w3p.1 = u3 ∧ w3p.2 = u4 := by
    simpa only [Prod.mk.injEq] using hEq
  refine ⟨w2p.2, if w3p.1.ult s1_3 then 1#32 else 0#32, w1p.2,
    if s1_3.ult w2p.2 then 1#32 else 0#32, ?_⟩
  have hcomb2 := ((hhd.1.trans hm1).trans hm2).trans hm3
  dsimp only [hStepTrace, r3, r2, r1, w3p, w2p, w1p, s1_3, s1_2, s1_1] at hcomb2 ⊢
  simp only [List.append_assoc] at hcomb2 ⊢
  exact hcomb2

/-- Full `CoreObsIoExec` specification of `fe_mul2_helper` (`c1@0x0b9c`, `c2@0x09c0`). -/
theorem feMul2Helper_exec {cid : CoreId} {basePc : Nat} {m2h h2m : FifoId}
    (hc : FeMul2HelperCert cid basePc m2h h2m)
    {c₀ : BioCoreState} {im₀ : Imem} {sp0 ra a4 a5 a6 a7 : BitVec 32} {bs : List (BitVec 32)}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 basePc) (hsp : c₀.regs.get .sp = sp0)
    (hra : c₀.regs.get .ra = ra) (hbs : bs.length = 8)
    (hstk : isCoreStackAddr cid (sp0 - 16#32) ∧ 16 ≤ sp0.toNat) :
    CoreObsIoExec cid (mul2HelperTrace basePc m2h h2m sp0 a4 a5 a6 a7 bs)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .sp = sp0 ∧ c'.regs.get .ra = ra ∧
        c'.regs.get .a1 = c₀.regs.get .a1 ∧ c'.regs.get .a2 = c₀.regs.get .a2 ∧
        imemAgreeOutside im₀ im' ((sp0 - 16#32).toNat / 4) ((sp0 - 16#32).toNat / 4 + 1)) := by
  rcases hc with ⟨⟨⟨hpro, hh1, hw1a, hw1b⟩, ⟨hw1c, hh2, hw2a, hw2b⟩⟩,
    ⟨⟨hw2c, hrot, hbr, hepi⟩, ⟨hret, hfitPc, hevPc⟩⟩⟩
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore (BitVec.ofNat 32 basePc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hsp' : r₀.sp = sp0 := hsp
  have hra' : r₀.ra = ra := hra
  have h0s : (sp0 - 16#32) + (0 : Int64).toBitVec.setWidth 32 = sp0 - 16#32 := by
    rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  let im1 := im₀.writeWord ((sp0 - 16#32).extractLsb' 2 10) ra
  have hraRead : im1.readWord ((sp0 - 16#32).extractLsb' 2 10) = ra := by
    unfold im1; rw [imemReadWord_writeWord_same]
  have hag1 : imemAgreeOutside im₀ im1 ((sp0 - 16#32).toNat / 4) ((sp0 - 16#32).toNat / 4 + 1) :=
    imemAgreeOutside_writeWord_in hstk.1.2.1 (by omega)
  let rPro := { r₀ with
    sp := sp0 - 16#32, s0 := a4, s1 := a5, gp := a6, tp := a7,
    t0 := 0#32, t1 := 0#32, t2 := 0#32, x26 := 0#32, x27 := 4#32 }
  have hbPro := slBlock4S_exec hpro (r := r₀) (r' := rPro) (im := im₀) (im' := im1)
    (pops := [a4, a5, a6, a7]) (pops' := [])
    (tr := [(BitVec.ofNat 32 basePc, none, .pure),
            (BitVec.ofNat 32 (basePc + 2), some (true, sp0 - 16#32, 4), .pure),
            (BitVec.ofNat 32 (basePc + 4), none, .fifoPop m2h a4),
            (BitVec.ofNat 32 (basePc + 6), none, .fifoPop m2h a5),
            (BitVec.ofNat 32 (basePc + 8), none, .fifoPop m2h a6),
            (BitVec.ofNat 32 (basePc + 10), none, .fifoPop m2h a7),
            (BitVec.ofNat 32 (basePc + 12), none, .pure),
            (BitVec.ofNat 32 (basePc + 14), none, .pure),
            (BitVec.ofNat 32 (basePc + 16), none, .pure),
            (BitVec.ofNat 32 (basePc + 18), none, .pure),
            (BitVec.ofNat 32 (basePc + 20), none, .pure),
            (BitVec.ofNat 32 (basePc + 22), none, .pure)]) hload
    (by
      simp only [mul2HelperProBlock, SLBlock4PreS, Mini4PreS, execMini4S, evalImmOp4,
        SRegs.get, SRegs.set, hsp', bv32_add_neg16, h0s]
      exact ⟨trivial, hstk.1, List.cons_ne_nil _ _, List.cons_ne_nil _ _,
        List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial⟩)
    (by
      simp only [mul2HelperProBlock, evalSLBlock4S, execMini4S, evalImmOp4, SRegs.get, SRegs.set,
        hsp', hra', bv32_add_neg16, List.headD_cons, List.tail_cons,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, BitVec.zero_add, BitVec.add_zero,
          rPro, im1])
  have hePro : slBlockEndPc basePc (mul2HelperProBlock basePc m2h) = basePc + 24 := by
    simp only [mul2HelperProBlock, slBlockEndPc]
  rw [hePro] at hbPro
  -- 4-iteration loop induction
  have hloop : ∀ (k : Nat) (w0 w1 w2 w3 : BitVec 32) (xs : List (BitVec 32)) (r : SRegs),
      1 ≤ k → k ≤ 4 → xs.length = 2 * k →
      r.sp = sp0 - 16#32 → r.s0 = a4 → r.s1 = a5 → r.gp = a6 → r.tp = a7 →
      r.t0 = w0 → r.t1 = w1 → r.t2 = w2 → r.x26 = w3 → r.x27 = BitVec.ofNat 32 k →
      let outWs := mul2HelperLoop a4 a5 a6 a7 w0 w1 w2 w3 xs
      CoreObsIoExec cid (mul2HelperLoopTrace basePc m2h h2m a4 a5 a6 a7 k w0 w1 w2 w3 xs)
        (fun c1 imA => c1 = r.toCore (BitVec.ofNat 32 (basePc + 24)) ∧ imA = im1)
        (fun c' im' =>
          im' = im1 ∧ ∃ rF : SRegs,
            c' = rF.toCore (BitVec.ofNat 32 (basePc + 234)) ∧
            rF.sp = sp0 - 16#32 ∧ rF.a1 = r.a1 ∧ rF.a2 = r.a2 ∧
            rF.t0 = outWs.getD (2 * k) 0#32 ∧ rF.t1 = outWs.getD (2 * k + 1) 0#32 ∧
            rF.t2 = outWs.getD (2 * k + 2) 0#32 ∧ rF.x26 = outWs.getD (2 * k + 3) 0#32) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ h1; omega
    | succ k' ih =>
      intro w0 w1 w2 w3 xs r _ hk4 hlen hrsp hs0 hs1 hgp htp ht0 ht1 ht2 hx26 hx27
      rcases xs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
      · simp only [List.length_nil] at hlen; omega
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · have hrestLen : rest.length = 2 * k' := by simp only [List.length_cons] at hlen; omega
        obtain ⟨o1, u1a, u2a, u3a, u4a, hp1⟩ :
            ∃ o1 u1a u2a u3a u4a, hStep4 a4 a5 a6 a7 b0 w0 w1 w2 w3 = (o1, u1a, u2a, u3a, u4a) :=
          ⟨_, _, _, _, _, rfl⟩
        obtain ⟨ra1, a3_1, a4_1, a5_1,
          hsA⟩ := hStep1_exec hh1 hw1a hw1b hw1c r im1 b0 o1 u1a u2a u3a u4a
          hbPro.2 (by rw [hs0, hs1, hgp, htp, ht0, ht1, ht2, hx26]; exact hp1)
        let rA : SRegs := { r with
          ra := ra1, a0 := b0, a3 := a3_1, a4 := a4_1, a5 := a5_1,
          t0 := u4a, t1 := u1a, t2 := u2a, x26 := u3a }
        obtain ⟨o2, u1b, u2b, u3b, u4b, hp2⟩ :
            ∃ o2 u1b u2b u3b u4b,
              hStep4 a4 a5 a6 a7 b1 u1a u2a u3a u4a = (o2, u1b, u2b, u3b, u4b) :=
          ⟨_, _, _, _, _, rfl⟩
        obtain ⟨ra2, a3_2, a4_2, a5_2,
          hsB⟩ := hStep2_exec hh2 hw2a hw2b hw2c rA im1 b1 o2 u1b u2b u3b u4b
          hbPro.2 (by
            have hrAs0 : rA.s0 = a4 := hs0; have hrAs1 : rA.s1 = a5 := hs1
            have hrAgp : rA.gp = a6 := hgp; have hrAtp : rA.tp = a7 := htp
            rw [hrAs0, hrAs1, hrAgp, hrAtp]; exact hp2)
        let rB : SRegs := { rA with
          ra := ra2, a0 := b1, a3 := a3_2, a4 := a4_2, a5 := a5_2,
          t1 := u4b, t2 := u1b, x26 := u2b, t0 := u3b }
        let rC : SRegs := { rB with
          a3 := u4b, t0 := u1b, t2 := u3b,
          t1 := u2b, x26 := u4b, x27 := BitVec.ofNat 32 k' }
        have hsub1 := bv32_succ_add_neg1h (k := k') (by omega)
        have hrotE := slBlock4S_exec hrot (r := rB) (r' := rC) (im := im1) (im' := im1)
          (pops := []) (pops' := [])
          (tr := [(BitVec.ofNat 32 (basePc + 216), none, .pure),
                  (BitVec.ofNat 32 (basePc + 218), none, .pure),
                  (BitVec.ofNat 32 (basePc + 220), none, .pure),
                  (BitVec.ofNat 32 (basePc + 222), none, .pure),
                  (BitVec.ofNat 32 (basePc + 224), none, .pure),
                  (BitVec.ofNat 32 (basePc + 226), none, .pure),
                  (BitVec.ofNat 32 (basePc + 228), none, .pure)]) hbPro.2
          (by simp only [mul2HelperRotBlock, SLBlock4PreS, Mini4PreS, and_self])
          (by
            simp only [mul2HelperRotBlock, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4,
              SRegs.get, SRegs.set, rB, rA, rC, hx27, hsub1, BitVec.zero_add])
        have heRot : slBlockEndPc (basePc + 216) (mul2HelperRotBlock basePc) = basePc + 230 := by
          simp only [mul2HelperRotBlock, slBlockEndPc]
        rw [heRot] at hrotE
        have hbrStep := branchS_exec hbr rC im1 hbPro.2
          (taken := decide (k' ≠ 0))
          (nextPc := if k' = 0 then basePc + 234 else basePc + 24)
          (by
            simp only [rC, SRegs.get, evalBrCond]
            cases k' with
            | zero => decide
            | succ m =>
              rw [bne_iff_ne.mpr (fun h => by
                have h1 := congrArg BitVec.toNat h
                rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32).toNat = 0 from rfl] at h1; omega)]
              rfl)
          (by
            have htgt := bv32_add_neg206_even hfitPc hevPc
            have hfall : (BitVec.ofNat 32 (basePc + 230) + 4#32) &&& ~~~1#32 =
                BitVec.ofNat 32 (basePc + 234) := by
              rw [bv32_ofNat_add (by omega : basePc + 230 + 4 < 2 ^ 32)]
              exact bv32_even_and_not1 (by omega) (by omega)
            rw [htgt, hfall]; cases k' <;> rfl)
        have hstep1 : CoreObsIoExec cid
            (hStepTrace (basePc + 24) m2h h2m b0 o1 ++
             hStepTrace (basePc + 120) m2h h2m b1 o2 ++ mul2HelperRotTrace basePc)
            (fun c1 imA => c1 = r.toCore (BitVec.ofNat 32 (basePc + 24)) ∧ imA = im1)
            (fun c1 imA => c1 =
              rC.toCore (BitVec.ofNat 32 (if k' = 0 then basePc + 234 else basePc + 24)) ∧ imA =
                im1) := by
          have h12 : basePc + 24 + 96 = basePc + 120 := by omega
          have h23 : basePc + 120 + 96 = basePc + 216 := by omega
          rw [h12] at hsA; rw [h23] at hsB
          have hcomb := ((hsA.trans hsB).trans hrotE.1).trans hbrStep
          simpa only [mul2HelperRotTrace, List.cons_append, List.nil_append,
            List.append_assoc] using hcomb
        unfold mul2HelperLoopTrace
        rw [hp1]; dsimp only
        rw [hp2]; dsimp only
        cases k' with
        | zero =>
          cases rest with
          | nil =>
            simp only [mul2HelperLoopTrace, List.append_nil, mul2HelperLoop, hp1, hp2,
              ↓reduceIte] at hstep1 ⊢
            refine hstep1.conseq (fun _ _ h => h) fun c1 imA ⟨hc1, himA⟩ =>
              ⟨himA, rC, hc1, hrsp, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | cons _ _ => simp only [List.length_cons] at hrestLen; omega
        | succ k'' =>
          have hpcNe : (if k'' + 1 = 0 then basePc + 234 else basePc + 24) = basePc + 24 := rfl
          rw [hpcNe] at hstep1
          have hih := ih u1b u2b u3b u4b rest rC
            (by omega) (by omega) hrestLen hrsp hs0 hs1 hgp htp rfl rfl rfl rfl rfl
          have hcomb := hstep1.trans hih
          have hml : mul2HelperLoop a4 a5 a6 a7 w0 w1 w2 w3 (b0 :: b1 :: rest) =
              o1 :: o2 :: mul2HelperLoop a4 a5 a6 a7 u1b u2b u3b u4b rest := by
            have hs1' : ∀ (x0 x1 x2 x3 bb o u0 u1 u2 u3 : BitVec 32) (rs : List (BitVec 32)),
                hStep4 a4 a5 a6 a7 bb x0 x1 x2 x3 = (o, u0, u1, u2, u3) →
                mul2HelperLoop a4 a5 a6 a7 x0 x1 x2 x3 (bb :: rs) =
                o :: mul2HelperLoop a4 a5 a6 a7 u0 u1 u2 u3 rs := by
              intro x0 x1 x2 x3 bb o u0 u1 u2 u3 rs h
              unfold mul2HelperLoop; rw [h]; cases rs <;> rfl
            rw [hs1' w0 w1 w2 w3 b0 o1 u1a u2a u3a u4a (b1 :: rest) hp1,
                hs1' u1a u2a u3a u4a b1 o2 u1b u2b u3b u4b rest hp2]
          have hget : ∀ j : Nat,
              (mul2HelperLoop a4 a5 a6 a7 w0 w1 w2 w3 (b0 :: b1 :: rest)).getD (j + 2) 0#32 =
              (mul2HelperLoop a4 a5 a6 a7 u1b u2b u3b u4b rest).getD j 0#32 := by
            intro j; rw [hml]; rfl
          have hcomb' : CoreObsIoExec cid
              (hStepTrace (basePc + 24) m2h h2m b0 o1 ++
               hStepTrace (basePc + 120) m2h h2m b1 o2 ++
               mul2HelperRotTrace basePc ++
               mul2HelperLoopTrace basePc m2h h2m a4 a5 a6 a7 (k'' + 1) u1b u2b u3b u4b rest)
              (fun c1 imA => c1 = r.toCore (BitVec.ofNat 32 (basePc + 24)) ∧ imA = im1)
              (fun c' im' =>
                im' = im1 ∧ ∃ rF : SRegs,
                  c' = rF.toCore (BitVec.ofNat 32 (basePc + 234)) ∧
                  rF.sp = sp0 - 16#32 ∧ rF.a1 = r.a1 ∧ rF.a2 = r.a2 ∧
                  rF.t0 = (mul2HelperLoop a4 a5 a6 a7 w0 w1 w2 w3 (b0 :: b1 :: rest)).getD (2 *
                    (k'' + 2)) 0#32 ∧
                  rF.t1 = (mul2HelperLoop a4 a5 a6 a7 w0 w1 w2 w3 (b0 :: b1 :: rest)).getD (2 *
                    (k'' + 2) + 1) 0#32 ∧
                  rF.t2 = (mul2HelperLoop a4 a5 a6 a7 w0 w1 w2 w3 (b0 :: b1 :: rest)).getD (2 *
                    (k'' + 2) + 2) 0#32 ∧
                  rF.x26 = (mul2HelperLoop a4 a5 a6 a7 w0 w1 w2 w3 (b0 :: b1 :: rest)).getD (2 *
                    (k'' + 2) + 3) 0#32) := by
            refine hcomb.conseq (fun _ _ h => h) fun c' im' ⟨him', rF, hc', hspF, ha1F, ha2F, ht0F,
              ht1F, ht2F, hx26F⟩ => ?_
            refine ⟨him', rF, hc', hspF, ha1F, ha2F, ?_, ?_, ?_, ?_⟩
            · rw [show 2 * (k'' + 2) = 2 * (k'' + 1) + 2 by omega, hget]; exact ht0F
            · rw [show 2 * (k'' + 2) + 1 = (2 * (k'' + 1) + 1) + 2 by omega, hget]; exact ht1F
            · rw [show 2 * (k'' + 2) + 2 = (2 * (k'' + 1) + 2) + 2 by omega, hget]; exact ht2F
            · rw [show 2 * (k'' + 2) + 3 = (2 * (k'' + 1) + 3) + 2 by omega, hget]; exact hx26F
          simpa only [List.append_assoc] using hcomb'
  have hloop4 := hloop 4 0#32 0#32 0#32 0#32 bs rPro (by decide) (by decide) hbs
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hepiRun : CoreObsIoExec cid
      [(BitVec.ofNat 32 (basePc + 234), none,
        .fifoPush h2m ((mul2HelperWords a4 a5 a6 a7 bs).getD 8 0#32)),
       (BitVec.ofNat 32 (basePc + 236), none,
         .fifoPush h2m ((mul2HelperWords a4 a5 a6 a7 bs).getD 9 0#32)),
       (BitVec.ofNat 32 (basePc + 238), none,
         .fifoPush h2m ((mul2HelperWords a4 a5 a6 a7 bs).getD 10 0#32)),
       (BitVec.ofNat 32 (basePc + 240), none,
         .fifoPush h2m ((mul2HelperWords a4 a5 a6 a7 bs).getD 11 0#32)),
       (BitVec.ofNat 32 (basePc + 242), some (false, sp0 - 16#32, 4), .pure),
       (BitVec.ofNat 32 (basePc + 244), none, .pure),
       (BitVec.ofNat 32 (basePc + 246), none, .pure)]
      (fun c' im' =>
        im' = im1 ∧ ∃ rF : SRegs,
          c' = rF.toCore (BitVec.ofNat 32 (basePc + 234)) ∧
          rF.sp = sp0 - 16#32 ∧ rF.a1 = rPro.a1 ∧ rF.a2 = rPro.a2 ∧
          rF.t0 = (mul2HelperWords a4 a5 a6 a7 bs).getD 8 0#32 ∧
          rF.t1 = (mul2HelperWords a4 a5 a6 a7 bs).getD 9 0#32 ∧
          rF.t2 = (mul2HelperWords a4 a5 a6 a7 bs).getD 10 0#32 ∧
          rF.x26 = (mul2HelperWords a4 a5 a6 a7 bs).getD 11 0#32)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .sp = sp0 ∧ c'.regs.get .ra = ra ∧
        c'.regs.get .a1 = c₀.regs.get .a1 ∧ c'.regs.get .a2 = c₀.regs.get .a2 ∧
        imemAgreeOutside im₀ im' ((sp0 - 16#32).toNat / 4) ((sp0 - 16#32).toNat / 4 + 1)) := by
    refine CoreObsIoExec.bind_state fun cF imF ⟨himF, rF, hcF, hspF, ha1F, ha2F, ht0F, ht1F, ht2F,
      hx26F⟩ => ?_
    subst himF hcF
    let rEnd := { rF with ra := ra, sp := sp0 }
    have hbEpi := slBlock4S_exec hepi (r := rF) (r' := rEnd) (im := im1) (im' := im1)
      (pops := []) (pops' := [])
      (tr := [(BitVec.ofNat 32 (basePc + 234), none,
        .fifoPush h2m ((mul2HelperWords a4 a5 a6 a7 bs).getD 8 0#32)),
              (BitVec.ofNat 32 (basePc + 236), none,
                .fifoPush h2m ((mul2HelperWords a4 a5 a6 a7 bs).getD 9 0#32)),
              (BitVec.ofNat 32 (basePc + 238), none,
                .fifoPush h2m ((mul2HelperWords a4 a5 a6 a7 bs).getD 10 0#32)),
              (BitVec.ofNat 32 (basePc + 240), none,
                .fifoPush h2m ((mul2HelperWords a4 a5 a6 a7 bs).getD 11 0#32)),
              (BitVec.ofNat 32 (basePc + 242), some (false, sp0 - 16#32, 4), .pure),
              (BitVec.ofNat 32 (basePc + 244), none, .pure)]) hbPro.2
      (by
        simp only [mul2HelperEpiBlock, SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, hspF, h0s]
        exact ⟨trivial, trivial, trivial, trivial, ⟨hstk.1.2.1, hstk.1.2.2⟩, trivial, trivial⟩)
      (by
        simp only [mul2HelperEpiBlock, evalSLBlock4S, execMini4S, evalImmOp4, SRegs.get, SRegs.set,
          hspF, ht0F, ht1F, ht2F, hx26F, h0s, hraRead, bv32_sub16_add16, rEnd])
    have heEpi : slBlockEndPc (basePc + 234) (mul2HelperEpiBlock basePc h2m) = basePc + 246 := by
      simp only [mul2HelperEpiBlock, slBlockEndPc]
    rw [heEpi] at hbEpi
    have hretS := retS_exec hret rEnd im1 hbPro.2
    refine (hbEpi.1.trans hretS).conseq (fun _ _ h => h) fun c' im' ⟨hc', him'⟩ => ?_
    subst hc' him'
    exact ⟨hbPro.2, rfl, rfl, rfl, rfl, rfl, ha1F, ha2F, hag1⟩
  have hall := (hbPro.1.trans hloop4).trans hepiRun
  have htr :
      [(BitVec.ofNat 32 basePc, none, .pure),
       (BitVec.ofNat 32 (basePc + 2), some (true, sp0 - 16#32, 4), .pure),
       (BitVec.ofNat 32 (basePc + 4), none, .fifoPop m2h a4),
       (BitVec.ofNat 32 (basePc + 6), none, .fifoPop m2h a5),
       (BitVec.ofNat 32 (basePc + 8), none, .fifoPop m2h a6),
       (BitVec.ofNat 32 (basePc + 10), none, .fifoPop m2h a7),
       (BitVec.ofNat 32 (basePc + 12), none, .pure),
       (BitVec.ofNat 32 (basePc + 14), none, .pure),
       (BitVec.ofNat 32 (basePc + 16), none, .pure),
       (BitVec.ofNat 32 (basePc + 18), none, .pure),
       (BitVec.ofNat 32 (basePc + 20), none, .pure),
       (BitVec.ofNat 32 (basePc + 22), none, .pure)] ++
      mul2HelperLoopTrace basePc m2h h2m a4 a5 a6 a7 4 0#32 0#32 0#32 0#32 bs ++
      [(BitVec.ofNat 32 (basePc + 234), none,
        .fifoPush h2m ((mul2HelperWords a4 a5 a6 a7 bs).getD 8 0#32)),
       (BitVec.ofNat 32 (basePc + 236), none,
         .fifoPush h2m ((mul2HelperWords a4 a5 a6 a7 bs).getD 9 0#32)),
       (BitVec.ofNat 32 (basePc + 238), none,
         .fifoPush h2m ((mul2HelperWords a4 a5 a6 a7 bs).getD 10 0#32)),
       (BitVec.ofNat 32 (basePc + 240), none,
         .fifoPush h2m ((mul2HelperWords a4 a5 a6 a7 bs).getD 11 0#32)),
       (BitVec.ofNat 32 (basePc + 242), some (false, sp0 - 16#32, 4), .pure),
       (BitVec.ofNat 32 (basePc + 244), none, .pure),
       (BitVec.ofNat 32 (basePc + 246), none, .pure)] =
      mul2HelperTrace basePc m2h h2m sp0 a4 a5 a6 a7 bs := rfl
  rw [htr] at hall
  exact hall.conseq (fun c im ⟨hc, him⟩ => ⟨hc.trans hc0Eq.symm, him⟩) fun _ _ h => h

theorem c1_feMul2Helper_cert : FeMul2HelperCert 1 0x0b9c 0 1 :=
  ⟨⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide, by decide⟩⟩⟩

theorem c2_feMul2Helper_cert : FeMul2HelperCert 2 0x09c0 3 2 :=
  ⟨⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩,
   ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide, by decide⟩⟩⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
