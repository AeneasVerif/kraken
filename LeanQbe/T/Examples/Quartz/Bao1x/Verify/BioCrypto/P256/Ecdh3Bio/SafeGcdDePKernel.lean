/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.SafeGcdUpdateKernels

/-!
# Core-2 `sg_update_de_p` Spec (`P256.Ecdh3Bio.SafeGcdDePKernel`)

Verifies Core 2's 168-byte `sg_update_de_p` (`p256_ecdh_3core_c2@0x98c..0xa34`) over
`Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`), connecting directly to
`P256SafeGcdMath.sgUpdateDeP_spec`:
1. 8-limb signed linear combination loop (`0x06..0x42`) producing `out0 + 2^256 * q0 = u*d + v*e`
   with `q0 ∈ [-2^30, 2^30 - 1]`.
2. 2-pass index-branched constant-time fold (`0x44..0xa6`) adding `q * p256Delta` (`+q` at limbs
   `0, 7`, `-q` at limbs `3, 6`) matching `sgUpdateDe2Fold p256Delta`, yielding
   `out.val < 2^256 ∧ (out.val : Int) % p256 = (u.toInt * d.val + v.toInt * e.val) % p256`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Pure Fold Arithmetic & Leakage Trace Definitions -/

private theorem evalAluOps_append_de (rf : RegFile 32) (xs ys : List (Nat × Operation)) :
    evalAluOps rf (xs ++ ys) = evalAluOps (evalAluOps rf xs) ys := by
  induction xs generalizing rf with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem s32_neg_toInt (q : BitVec 32)
    (hq : -2 ^ 30 - 4 ≤ q.toInt ∧ q.toInt ≤ 2 ^ 30 + 4) :
    (0#32 - q).toInt = -q.toInt := by
  rw [BitVec.zero_sub, BitVec.toInt_neg]
  rw [Int.bmod_def]
  omega

private theorem evalWords32_lt_pow256 {ws : List (BitVec 32)} (h : ws.length = 8) :
    evalWords32 ws < 2 ^ 256 := by
  have hgen : ∀ (xs : List (BitVec 32)), evalWords32 xs < 2 ^ (32 * xs.length) := by
    intro xs
    induction xs with
    | nil => simp [evalWords32, LimbGrind.evalRadix]
    | cons w tl ih =>
      simp only [evalWords32] at ih
      simp only [evalWords32, LimbGrind.evalRadix, List.map, List.length_cons]
      have hw := w.isLt
      have hp : 2 ^ (32 * (tl.length + 1)) = 2 ^ 32 * 2 ^ (32 * tl.length) := by
        rw [show 32 * (tl.length + 1) = 32 + 32 * tl.length by omega, Nat.pow_add]
      omega
  have := hgen ws
  rw [h] at this
  exact this

private theorem fold_coeff_sum :
    (1 : Int) + 2 ^ (32 * 7) - 2 ^ (32 * 3) - 2 ^ (32 * 6) = (p256Delta : Int) := by
  decide

private theorem de_mul_ind_alg (A E P q1 qF t0 u v d0 e0 D E2 : Int)
    (h1 : A + 2 ^ 32 * q1 = u * d0 + v * e0 + t0)
    (h2 : E + P * qF = u * D + v * E2 + q1) :
    A + 2 ^ 32 * E + 2 ^ 32 * P * qF =
      u * (d0 + 2 ^ 32 * D) + v * (e0 + 2 ^ 32 * E2) + t0 := by
  have hm1 : u * (d0 + 2 ^ 32 * D) = u * d0 + 2 ^ 32 * (u * D) := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm u (2 ^ 32), Int.mul_assoc]
  have hm2 : v * (e0 + 2 ^ 32 * E2) = v * e0 + 2 ^ 32 * (v * E2) := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm v (2 ^ 32), Int.mul_assoc]
  have hm3 : 2 ^ 32 * P * qF = 2 ^ 32 * (P * qF) := Int.mul_assoc _ _ _
  rw [hm1, hm2, hm3]
  omega

private theorem de_fold_step_alg (a' c' a c qDelta E P cFinal X R : Int)
    (h1 : a' + 2 ^ 32 * c' = a + c + qDelta)
    (h2 : E + P * cFinal = X + c' + R) :
    a' + 2 ^ 32 * E + 2 ^ 32 * P * cFinal =
      (a + 2 ^ 32 * X) + c + (qDelta + 2 ^ 32 * R) := by
  have hm : 2 ^ 32 * P * cFinal = 2 ^ 32 * (P * cFinal) := Int.mul_assoc _ _ _
  rw [hm]
  omega

/-- Per-limb `p256Delta` coefficient: `+1` at `0, 7`, `-1` at `3, 6`, else `0`. -/
def deFoldCoeff (i : Nat) : Int :=
  if i = 0 ∨ i = 7 then 1 else if i = 3 ∨ i = 6 then -1 else 0

/-- Weighted suffix sum `∑_{j=i}^{7} deFoldCoeff j * 2^(32*(j-i))`. -/
def deFoldSuffixWeight : Nat → Int
  | 0 => 0
  | k + 1 => deFoldCoeff (8 - (k + 1)) + 2 ^ 32 * deFoldSuffixWeight k

private theorem deFoldSuffixWeight_8 : deFoldSuffixWeight 8 = (p256Delta : Int) := by decide

private theorem deFoldSuffixWeight_succ (k : Nat) :
    deFoldSuffixWeight (k + 1) = deFoldCoeff (8 - (k + 1)) + 2 ^ 32 * deFoldSuffixWeight k := rfl

/-! ## 2. Decoded ALU Blocks, Continuation Wrappers, & Leakage Traces -/

def deInitOps : List (Nat × Operation) :=
  [(2, .ADDI .t0 .x0 (.int64 0)), (2, .ADDI .t1 .x0 (.int64 8)), (2, .ADD .t2 .x0 .a0)]

def deMulA : List (Nat × Operation) :=
  [(4, .MUL .a5 .s0 .a3), (4, .MULHSU .gp .s0 .a3), (4, .MUL .a3 .s1 .a4),
   (4, .MULHSU .tp .s1 .a4), (2, .ADD .a5 .a5 .a3)]

def deMulB : List (Nat × Operation) :=
  [(2, .ADDI .a1 .a1 (.int64 4)), (4, .SLTU .a3 .a5 .a3), (2, .ADD .a5 .a5 .t0),
   (2, .ADDI .a2 .a2 (.int64 4)), (4, .SLTU .a4 .a5 .t0)]

def deMulC : List (Nat × Operation) :=
  [(4, .SRAI .t0 .t0 31), (2, .ADD .gp .gp .tp), (2, .ADD .t0 .t0 .gp),
   (2, .ADD .t0 .t0 .a3), (2, .ADD .t0 .t0 .a4)]

def deMulOps : List (Nat × Operation) := deMulA ++ deMulB ++ deMulC

def deMulPostOps : List (Nat × Operation) :=
  [(2, .ADDI .t2 .t2 (.int64 4)), (2, .ADDI .t1 .t1 (.int64 (-1)))]

def deFoldSetupOps : List (Nat × Operation) :=
  [(4, .SRAI .gp .t0 31), (4, .SUB .a5 .x0 .t0), (4, .SRAI .tp .a5 31),
   (2, .ADDI .t1 .x0 (.int64 0)), (2, .ADDI .t2 .x0 (.int64 0)), (2, .ADD .a1 .x0 .a0)]

def deFoldCarryOps : List (Nat × Operation) :=
  [(2, .ADD .a3 .a3 .t1), (4, .SLTU .a4 .a3 .t1), (4, .ADD .t1 .a2 .a4)]

def deFoldSubqOps : List (Nat × Operation) :=
  [(2, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5), (2, .ADD .t1 .t1 .tp), (2, .ADD .t1 .t1 .a4)]

def deFoldAddqOps : List (Nat × Operation) :=
  [(2, .ADD .a3 .a3 .t0), (4, .SLTU .a4 .a3 .t0), (2, .ADD .t1 .t1 .gp), (2, .ADD .t1 .t1 .a4)]

def deFoldNextOps : List (Nat × Operation) :=
  [(2, .ADDI .a1 .a1 (.int64 4)), (2, .ADDI .t2 .t2 (.int64 1)), (2, .ADDI .a2 .x0 (.int64 8))]

def deFoldPassEndOps : List (Nat × Operation) :=
  [(2, .ADD .t0 .x0 .t1), (2, .ADDI .x27 .x27 (.int64 (-1)))]

private theorem de_dec_init :
    decodeAluBlock sgUpdateDePC2Subr 0 deInitOps.length = some deInitOps :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem de_dec_lw6 :
    decodeAt sgUpdateDePC2Subr 0x06 = some (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem de_dec_lw8 :
    decodeAt sgUpdateDePC2Subr 0x08 = some (2, ⟨.LW .a4 ⟨.a2, .int64 0⟩⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem de_dec_mul :
    decodeAluBlock sgUpdateDePC2Subr 0x0a deMulOps.length = some deMulOps :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem de_dec_sw36 :
    decodeAt sgUpdateDePC2Subr 0x36 = some (4, ⟨.SW .a5 ⟨.t2, .int64 0⟩⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem de_dec_mulPost :
    decodeAluBlock sgUpdateDePC2Subr 0x3a deMulPostOps.length = some deMulPostOps :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem de_dec_bne3e :
    decodeAt sgUpdateDePC2Subr 0x3e = some (4, ⟨.BNE .t1 .x0 (.int64 (-56))⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem de_dec_li2 :
    decodeAluBlock sgUpdateDePC2Subr 0x42 1 = some [(2, .ADDI .x27 .x0 (.int64 2))] :=
  decodeAluBlock_of_hws (ops := [(2, .ADDI .x27 .x0 (.int64 2))]) (by decide) (by decide)

private theorem de_dec_foldSetup :
    decodeAluBlock sgUpdateDePC2Subr 0x44 deFoldSetupOps.length = some deFoldSetupOps :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem de_dec_srai56 :
    decodeAluBlock sgUpdateDePC2Subr 0x56 1 = some [(4, .SRAI .a2 .t1 31)] :=
  decodeAluBlock_of_hws (ops := [(4, .SRAI .a2 .t1 31)]) (by decide) (by decide)

private theorem de_dec_lw5a :
    decodeAt sgUpdateDePC2Subr 0x5a = some (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem de_dec_foldCarry :
    decodeAluBlock sgUpdateDePC2Subr 0x5c deFoldCarryOps.length = some deFoldCarryOps :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem de_dec_beq66 :
    decodeAt sgUpdateDePC2Subr 0x66 = some (4, ⟨.BEQ .t2 .x0 (.int64 34)⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem de_dec_li7 :
    decodeAluBlock sgUpdateDePC2Subr 0x6a 1 = some [(2, .ADDI .a2 .x0 (.int64 7))] :=
  decodeAluBlock_of_hws (ops := [(2, .ADDI .a2 .x0 (.int64 7))]) (by decide) (by decide)

private theorem de_dec_beq6c :
    decodeAt sgUpdateDePC2Subr 0x6c = some (4, ⟨.BEQ .t2 .a2 (.int64 28)⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem de_dec_li3 :
    decodeAluBlock sgUpdateDePC2Subr 0x70 1 = some [(2, .ADDI .a2 .x0 (.int64 3))] :=
  decodeAluBlock_of_hws (ops := [(2, .ADDI .a2 .x0 (.int64 3))]) (by decide) (by decide)

private theorem de_dec_beq72 :
    decodeAt sgUpdateDePC2Subr 0x72 = some (4, ⟨.BEQ .t2 .a2 (.int64 10)⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem de_dec_li6 :
    decodeAluBlock sgUpdateDePC2Subr 0x76 1 = some [(2, .ADDI .a2 .x0 (.int64 6))] :=
  decodeAluBlock_of_hws (ops := [(2, .ADDI .a2 .x0 (.int64 6))]) (by decide) (by decide)

private theorem de_dec_bne78 :
    decodeAt sgUpdateDePC2Subr 0x78 = some (4, ⟨.BNE .t2 .a2 (.int64 26)⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem de_dec_subq :
    decodeAluBlock sgUpdateDePC2Subr 0x7c deFoldSubqOps.length = some deFoldSubqOps :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem de_dec_j86 :
    decodeAt sgUpdateDePC2Subr 0x86 = some (2, ⟨.JAL .x0 (.int64 12)⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem de_dec_addq :
    decodeAluBlock sgUpdateDePC2Subr 0x88 deFoldAddqOps.length = some deFoldAddqOps :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem de_dec_sw92 :
    decodeAt sgUpdateDePC2Subr 0x92 = some (2, ⟨.SW .a3 ⟨.a1, .int64 0⟩⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem de_dec_foldNext :
    decodeAluBlock sgUpdateDePC2Subr 0x94 deFoldNextOps.length = some deFoldNextOps :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem de_dec_bne9a :
    decodeAt sgUpdateDePC2Subr 0x9a = some (4, ⟨.BNE .t2 .a2 (.int64 (-68))⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem de_dec_passEnd :
    decodeAluBlock sgUpdateDePC2Subr 0x9e deFoldPassEndOps.length = some deFoldPassEndOps :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem de_dec_bnea2 :
    decodeAt sgUpdateDePC2Subr 0xa2 = some (4, ⟨.BNE .x27 .x0 (.int64 (-94))⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem de_dec_ret :
    decodeAt sgUpdateDePC2Subr 0xa6 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
  decodeAt_of_hws (by decide) (by decide)

/-! ## 3. Standalone ALU Evaluation Lemmas (Zero `cases rf` Inside Big Proofs) -/

private theorem eval_deInit (rf : RegFile 32) :
    let rf' := evalAluOps rf deInitOps
    rf'.get .t0 = 0#32 ∧ rf'.get .t1 = 8#32 ∧ rf'.get .t2 = rf.get .a0 ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [deInitOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, BitVec.zero_add _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_deMulA (rf : RegFile 32) :
    let rf' := evalAluOps rf deMulA
    rf'.get .a5 = rf.get .s0 * rf.get .a3 + rf.get .s1 * rf.get .a4 ∧
    rf'.get .a3 = rf.get .s1 * rf.get .a4 ∧
    rf'.get .gp = rvMulhsu (rf.get .s0) (rf.get .a3) ∧
    rf'.get .tp = rvMulhsu (rf.get .s1) (rf.get .a4) ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧ rf'.get .t0 = rf.get .t0 ∧
    rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [deMulA, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_deMulB (rf : RegFile 32) :
    let rf' := evalAluOps rf deMulB
    let s2 := rf.get .a5 + rf.get .t0
    rf'.get .a5 = s2 ∧
    rf'.get .a3 = cond ((rf.get .a5).ult (rf.get .a3)) 1#32 0#32 ∧
    rf'.get .a4 = cond (s2.ult (rf.get .t0)) 1#32 0#32 ∧
    rf'.get .a1 = rf.get .a1 + 4#32 ∧ rf'.get .a2 = rf.get .a2 + 4#32 ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .gp = rf.get .gp ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧ rf'.get .t0 = rf.get .t0 ∧
    rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [deMulB, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_deMulC (rf : RegFile 32) :
    let rf' := evalAluOps rf deMulC
    rf'.get .t0 = (rf.get .t0).sshiftRight 31 + (rf.get .gp + rf.get .tp) +
      rf.get .a3 + rf.get .a4 ∧
    rf'.get .a5 = rf.get .a5 ∧ rf'.get .a0 = rf.get .a0 ∧
    rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [deMulC, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_deMulOps (rf : RegFile 32) :
    let rf' := evalAluOps rf deMulOps
    let s1 := rf.get .s0 * rf.get .a3 + rf.get .s1 * rf.get .a4
    let s2 := s1 + rf.get .t0
    let c' := (rf.get .t0).sshiftRight 31 +
      (rvMulhsu (rf.get .s0) (rf.get .a3) + rvMulhsu (rf.get .s1) (rf.get .a4)) +
      cond (s1.ult (rf.get .s1 * rf.get .a4)) 1#32 0#32 + cond (s2.ult (rf.get .t0)) 1#32 0#32
    rf'.get .a5 = s2 ∧ rf'.get .t0 = c' ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 + 4#32 ∧ rf'.get .a2 = rf.get .a2 + 4#32 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  dsimp only [deMulOps]
  rw [evalAluOps_append_de, evalAluOps_append_de]
  have hA := eval_deMulA rf
  generalize evalAluOps rf deMulA = r1 at hA ⊢
  have hB := eval_deMulB r1
  generalize evalAluOps r1 deMulB = r2 at hB ⊢
  have hC := eval_deMulC r2
  generalize evalAluOps r2 deMulC = r3 at hC ⊢
  dsimp only at hA hB hC ⊢
  rw [hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2,
    hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1,
    hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1,
    hA.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.1,
    hA.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_deMulPost (rf : RegFile 32) :
    let rf' := evalAluOps rf deMulPostOps
    rf'.get .t2 = rf.get .t2 + 4#32 ∧
    rf'.get .t1 = rf.get .t1 + (-1 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .a0 = rf.get .a0 ∧
    rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [deMulPostOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_deFoldSetup (rf : RegFile 32) :
    let rf' := evalAluOps rf deFoldSetupOps
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .gp = (rf.get .t0).sshiftRight 31 ∧
    rf'.get .a5 = 0#32 - rf.get .t0 ∧ rf'.get .tp = (0#32 - rf.get .t0).sshiftRight 31 ∧
    rf'.get .t1 = 0#32 ∧ rf'.get .t2 = 0#32 ∧ rf'.get .a1 = rf.get .a0 ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .x27 = rf.get .x27 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [deFoldSetupOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, BitVec.zero_add _, rfl, rfl, rfl, rfl⟩

private theorem eval_deFoldCarry (rf : RegFile 32) :
    let rf' := evalAluOps rf deFoldCarryOps
    let a' := rf.get .a3 + rf.get .t1
    rf'.get .a3 = a' ∧ rf'.get .t1 = rf.get .a2 + cond (a'.ult (rf.get .t1)) 1#32 0#32 ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .gp = rf.get .gp ∧
    rf'.get .a5 = rf.get .a5 ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .t2 = rf.get .t2 ∧ rf'.get .a1 = rf.get .a1 ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .x27 = rf.get .x27 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [deFoldCarryOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_deFoldSubq (rf : RegFile 32) :
    let rf' := evalAluOps rf deFoldSubqOps
    let a' := rf.get .a3 + rf.get .a5
    rf'.get .a3 = a' ∧
    rf'.get .t1 = rf.get .t1 + rf.get .tp + cond (a'.ult (rf.get .a5)) 1#32 0#32 ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .gp = rf.get .gp ∧
    rf'.get .a5 = rf.get .a5 ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .t2 = rf.get .t2 ∧ rf'.get .a1 = rf.get .a1 ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .x27 = rf.get .x27 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [deFoldSubqOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_deFoldAddq (rf : RegFile 32) :
    let rf' := evalAluOps rf deFoldAddqOps
    let a' := rf.get .a3 + rf.get .t0
    rf'.get .a3 = a' ∧
    rf'.get .t1 = rf.get .t1 + rf.get .gp + cond (a'.ult (rf.get .t0)) 1#32 0#32 ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .gp = rf.get .gp ∧
    rf'.get .a5 = rf.get .a5 ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .t2 = rf.get .t2 ∧ rf'.get .a1 = rf.get .a1 ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .x27 = rf.get .x27 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [deFoldAddqOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_deFoldNext (rf : RegFile 32) :
    let rf' := evalAluOps rf deFoldNextOps
    rf'.get .a1 = rf.get .a1 + 4#32 ∧ rf'.get .t2 = rf.get .t2 + 1#32 ∧
    rf'.get .a2 = 8#32 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .gp = rf.get .gp ∧
    rf'.get .a5 = rf.get .a5 ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .x27 = rf.get .x27 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [deFoldNextOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_deFoldPassEnd (rf : RegFile 32) :
    let rf' := evalAluOps rf deFoldPassEndOps
    rf'.get .t0 = rf.get .t1 ∧
    rf'.get .x27 = rf.get .x27 + (-1 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [deFoldPassEndOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨BitVec.zero_add _, rfl, rfl, rfl, rfl⟩

/-! ## 4. Leakage Trace Definitions (`sgUpdateDePC2Leak`, Secret-Independent) -/

noncomputable def deMulIterLeak (base oP dP eP : BitVec 32) (cont : Bool) : LeakTrace 32 :=
  [LeakEvent.fetch (base + 0x06#32) 2, .load dP .W32,
   .fetch (base + 0x08#32) 2, .load eP .W32] ++
  aluBlockLeak base 0x0a deMulOps ++
  [LeakEvent.fetch (base + 0x36#32) 4, .store oP .W32] ++
  aluBlockLeak base 0x3a deMulPostOps ++
  [LeakEvent.fetch (base + 0x3e#32) 4, .branch cont]

noncomputable def deMulLoopLeak (base : BitVec 32) :
    BitVec 32 → BitVec 32 → BitVec 32 → Nat → LeakTrace 32
  | _, _, _, 0 => []
  | oP, dP, eP, 1 => deMulIterLeak base oP dP eP false
  | oP, dP, eP, k + 2 =>
    deMulIterLeak base oP dP eP true ++
    deMulLoopLeak base (oP + 4#32) (dP + 4#32) (eP + 4#32) (k + 1)

noncomputable def deFoldBranchLeak (base : BitVec 32) (idx : Nat) : LeakTrace 32 :=
  if idx = 0 then
    [LeakEvent.fetch (base + 0x66#32) 4, .branch true] ++
    aluBlockLeak base 0x88 deFoldAddqOps
  else if idx = 7 then
    [LeakEvent.fetch (base + 0x66#32) 4, .branch false,
     .fetch (base + 0x6a#32) 2, .fetch (base + 0x6c#32) 4, .branch true] ++
    aluBlockLeak base 0x88 deFoldAddqOps
  else if idx = 3 then
    [LeakEvent.fetch (base + 0x66#32) 4, .branch false,
     .fetch (base + 0x6a#32) 2, .fetch (base + 0x6c#32) 4, .branch false,
     .fetch (base + 0x70#32) 2, .fetch (base + 0x72#32) 4, .branch true] ++
    aluBlockLeak base 0x7c deFoldSubqOps ++
    [LeakEvent.fetch (base + 0x86#32) 2, .jump]
  else if idx = 6 then
    [LeakEvent.fetch (base + 0x66#32) 4, .branch false,
     .fetch (base + 0x6a#32) 2, .fetch (base + 0x6c#32) 4, .branch false,
     .fetch (base + 0x70#32) 2, .fetch (base + 0x72#32) 4, .branch false,
     .fetch (base + 0x76#32) 2, .fetch (base + 0x78#32) 4, .branch false] ++
    aluBlockLeak base 0x7c deFoldSubqOps ++
    [LeakEvent.fetch (base + 0x86#32) 2, .jump]
  else
    [LeakEvent.fetch (base + 0x66#32) 4, .branch false,
     .fetch (base + 0x6a#32) 2, .fetch (base + 0x6c#32) 4, .branch false,
     .fetch (base + 0x70#32) 2, .fetch (base + 0x72#32) 4, .branch false,
     .fetch (base + 0x76#32) 2, .fetch (base + 0x78#32) 4, .branch true]

noncomputable def deFoldLimbLeak (base ptr : BitVec 32) (idx : Nat) : LeakTrace 32 :=
  [LeakEvent.fetch (base + 0x56#32) 4,
   .fetch (base + 0x5a#32) 2, .load ptr .W32] ++
  aluBlockLeak base 0x5c deFoldCarryOps ++
  deFoldBranchLeak base idx ++
  [LeakEvent.fetch (base + 0x92#32) 2, .store ptr .W32] ++
  aluBlockLeak base 0x94 deFoldNextOps ++
  [LeakEvent.fetch (base + 0x9a#32) 4, .branch (decide (idx + 1 ≠ 8))]

noncomputable def deFoldLoopLeak (base outPtr : BitVec 32) : Nat → Nat → LeakTrace 32
  | _, 0 => []
  | idx, k + 1 =>
    deFoldLimbLeak base (outPtr + BitVec.ofNat 32 (4 * idx)) idx ++
    deFoldLoopLeak base outPtr (idx + 1) k

noncomputable def deFoldPassLeak (base outPtr : BitVec 32) (cont : Bool) : LeakTrace 32 :=
  aluBlockLeak base 0x44 deFoldSetupOps ++
  deFoldLoopLeak base outPtr 0 8 ++
  aluBlockLeak base 0x9e deFoldPassEndOps ++
  [LeakEvent.fetch (base + 0xa2#32) 4, .branch cont]

noncomputable def sgUpdateDePC2Leak (base outPtr dPtr ePtr retAddr : BitVec 32) : LeakTrace 32 :=
  aluBlockLeak base 0 deInitOps ++
  deMulLoopLeak base outPtr dPtr ePtr 8 ++
  [LeakEvent.fetch (base + 0x42#32) 2] ++
  deFoldPassLeak base outPtr true ++
  deFoldPassLeak base outPtr false ++
  [LeakEvent.fetch (base + 0xa6#32) 2, .jalr (retAddr &&& ~~~1#32)]

/-! ## 5. Loop-1 (8-Limb Linear Combination) & Loop-2 (2-Pass Constant-Time Fold) Specs -/

private theorem reloc_deMul_cont {subrBase : BitVec 32} {d : MachineData 32}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgUpdateDePC2Subr.size ≤ 2 ^ 32)
    (hcont : ∀ rf1 : RegFile 32,
      (let s1 := d.regs.get .s0 * d.regs.get .a3 + d.regs.get .s1 * d.regs.get .a4
       let s2 := s1 + d.regs.get .t0
       let c' := (d.regs.get .t0).sshiftRight 31 +
         (rvMulhsu (d.regs.get .s0) (d.regs.get .a3) + rvMulhsu (d.regs.get .s1) (d.regs.get .a4)) +
         cond (s1.ult (d.regs.get .s1 * d.regs.get .a4)) 1#32 0#32 +
         cond (s2.ult (d.regs.get .t0)) 1#32 0#32
       rf1.get .a5 = s2 ∧ rf1.get .t0 = c' ∧
       rf1.get .a0 = d.regs.get .a0 ∧ rf1.get .a1 = d.regs.get .a1 + 4#32 ∧
       rf1.get .a2 = d.regs.get .a2 + 4#32 ∧ rf1.get .s0 = d.regs.get .s0 ∧
       rf1.get .s1 = d.regs.get .s1 ∧ rf1.get .t1 = d.regs.get .t1 ∧
       rf1.get .t2 = d.regs.get .t2 ∧ rf1.get .sp = d.regs.get .sp ∧
       rf1.get .ra = d.regs.get .ra) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateDePC2Subr subrBase) post
        ⟨⟨{ regs := rf1, dmem := d.dmem, csrs := d.csrs }, pcAt subrBase 0x36⟩,
         tr ++ aluBlockLeak subrBase 0x0a deMulOps⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateDePC2Subr subrBase) post
      ⟨⟨d, pcAt subrBase 0x0a⟩, tr⟩ :=
  reloc_aluBlock_step deMulOps hal hfit de_dec_mul (hcont _ (eval_deMulOps d.regs))

private theorem reloc_deMulPost_cont {subrBase : BitVec 32} {d : MachineData 32}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgUpdateDePC2Subr.size ≤ 2 ^ 32)
    (hcont : ∀ rf2 : RegFile 32,
      (rf2.get .t2 = d.regs.get .t2 + 4#32 ∧
       rf2.get .t1 = d.regs.get .t1 + (-1 : Int64).toBitVec.setWidth 32 ∧
       rf2.get .t0 = d.regs.get .t0 ∧ rf2.get .a0 = d.regs.get .a0 ∧
       rf2.get .a1 = d.regs.get .a1 ∧ rf2.get .a2 = d.regs.get .a2 ∧
       rf2.get .s0 = d.regs.get .s0 ∧ rf2.get .s1 = d.regs.get .s1 ∧
       rf2.get .sp = d.regs.get .sp ∧ rf2.get .ra = d.regs.get .ra) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateDePC2Subr subrBase) post
        ⟨⟨{ regs := rf2, dmem := d.dmem, csrs := d.csrs }, pcAt subrBase 0x3e⟩,
         tr ++ aluBlockLeak subrBase 0x3a deMulPostOps⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateDePC2Subr subrBase) post
      ⟨⟨d, pcAt subrBase 0x3a⟩, tr⟩ :=
  reloc_aluBlock_step deMulPostOps hal hfit de_dec_mulPost (hcont _ (eval_deMulPost d.regs))

private theorem deMul_iter_step {subrBase outPtr oP dP eP u v dLimb eLimb oldO : BitVec 32}
    {rem : Nat} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgUpdateDePC2Subr.size ≤ 2 ^ 32)
    (hoAl : isAligned .W32 oP = true) (hdAl : isAligned .W32 dP = true)
    (heAl : isAligned .W32 eP = true) (hrem1 : 1 ≤ rem) (hrem8 : rem ≤ 8)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hcB : -2 ^ 30 - 2 ≤ (d.regs.get .t0).toInt ∧ (d.regs.get .t0).toInt ≤ 2 ^ 30 + 2)
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = dP) (ha2 : d.regs.get .a2 = eP)
    (hs0 : d.regs.get .s0 = u) (hs1 : d.regs.get .s1 = v)
    (ht1 : d.regs.get .t1 = BitVec.ofNat 32 rem) (ht2 : d.regs.get .t2 = oP)
    (hdRead : ∃ Fd, d.dmem =⋆ Eq ((UInt32.ofBitVec dLimb).At dP) ⋆ Fd)
    (heRead : ∃ Fe, d.dmem =⋆ Eq ((UInt32.ofBitVec eLimb).At eP) ⋆ Fe)
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec oldO).At oP) ⋆ R) :
    let cont := decide (rem ≠ 1)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateDePC2Subr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (if cont then 0x06 else 0x42) ∧
        st.ms.data.regs.get .a0 = outPtr ∧ st.ms.data.regs.get .a1 = dP + 4#32 ∧
        st.ms.data.regs.get .a2 = eP + 4#32 ∧ st.ms.data.regs.get .t2 = oP + 4#32 ∧
        st.ms.data.regs.get .t1 = BitVec.ofNat 32 (rem - 1) ∧
        st.ms.data.regs.get .s0 = u ∧ st.ms.data.regs.get .s1 = v ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ w : BitVec 32,
          (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec w).At oP) ⋆ R) ∧
          (w.toNat : Int) + 2 ^ 32 * (st.ms.data.regs.get .t0).toInt =
            u.toInt * (dLimb.toNat : Int) + v.toInt * (eLimb.toNat : Int) + (d.regs.get .t0).toInt ∧
          (-2 ^ 30 - 2 ≤ (st.ms.data.regs.get .t0).toInt ∧
            (st.ms.data.regs.get .t0).toInt ≤ 2 ^ 30 + 2)) ∧
        st.leak = tr ++ deMulIterLeak subrBase oP dP eP cont)
      ⟨⟨d, pcAt subrBase 0x06⟩, tr⟩ := by
  have hsz := sgUpdateDePC2Subr_size
  obtain ⟨Fd, hFd⟩ := hdRead
  obtain ⟨Fe, hFe⟩ := heRead
  have ha2_1 : (d.regs.set .a3 dLimb).get .a2 = eP := by
    rw [RegFile.get_set_of_ne _ (by decide), ha2]
  refine reloc_lw_step (off := 0x06) (sz := 2) (rd := .a3) (rs1 := .a1) (imm := 0)
    (v := dLimb) (R := Fd) hal hfit (by omega) de_dec_lw6
    (by rw [ha1]; simpa using hFd) (by rw [ha1]; simpa using hdAl) ?_
  refine reloc_lw_step (off := 0x08) (sz := 2) (rd := .a4) (rs1 := .a2) (imm := 0)
    (v := eLimb) (R := Fe) hal hfit (by omega) de_dec_lw8
    (by rw [ha2_1]; simpa using hFe) (by rw [ha2_1]; simpa using heAl) ?_
  refine reloc_deMul_cont hal hfit fun rf1 hrf1E => ?_
  dsimp only at hrf1E
  have hSet : ∀ r, r ≠ .a3 → r ≠ .a4 →
      ((d.regs.set .a3 dLimb).set .a4 eLimb).get r = d.regs.get r :=
    fun r h3 h4 => (RegFile.get_set_of_ne _ h4.symm _).trans (RegFile.get_set_of_ne _ h3.symm _)
  have hA3 : ((d.regs.set .a3 dLimb).set .a4 eLimb).get .a3 = dLimb :=
    (RegFile.get_set_of_ne _ (by decide) _).trans (RegFile.get_set_same _ (by decide) _)
  have hA4 : ((d.regs.set .a3 dLimb).set .a4 eLimb).get .a4 = eLimb :=
    RegFile.get_set_same _ (by decide) _
  simp only [hA3, hA4, hSet .a0 (by decide) (by decide), hSet .a1 (by decide) (by decide),
    hSet .a2 (by decide) (by decide), hSet .s0 (by decide) (by decide),
    hSet .s1 (by decide) (by decide), hSet .t0 (by decide) (by decide),
    hSet .t1 (by decide) (by decide), hSet .t2 (by decide) (by decide),
    hSet .sp (by decide) (by decide), hSet .ra (by decide) (by decide),
    ha0, ha1, ha2, hs0, hs1, ht1, ht2] at hrf1E
  refine reloc_sw_step (off := 0x36) (sz := 4) (rs1 := .t2) (rs2 := .a5) (imm := 0)
    (old := oldO) (R := R) hal hfit (by omega) de_dec_sw36
    (by rw [hrf1E.2.2.2.2.2.2.2.2.1]; simpa using hmem)
    (by rw [hrf1E.2.2.2.2.2.2.2.2.1]; simpa using hoAl) fun dm1 hdm1 => ?_
  have hdm1' : dm1 =⋆ Eq ((UInt32.ofBitVec (rf1.get .a5)).At oP) ⋆ R := by
    rw [hrf1E.2.2.2.2.2.2.2.2.1] at hdm1
    simpa using hdm1
  refine reloc_deMulPost_cont hal hfit fun rf2 hrf2E => ?_
  rw [hrf1E.2.2.2.2.2.2.2.2.1, hrf1E.2.2.2.2.2.2.2.1, hrf1E.2.1, hrf1E.2.2.1,
    hrf1E.2.2.2.1, hrf1E.2.2.2.2.1, hrf1E.2.2.2.2.2.1, hrf1E.2.2.2.2.2.2.1,
    hrf1E.2.2.2.2.2.2.2.2.2.1, hrf1E.2.2.2.2.2.2.2.2.2.2] at hrf2E
  have hsub1 : BitVec.ofNat 32 rem + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (rem - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have h56 : (-56 : Int64).toInt = -56 := rfl
  refine reloc_bne_step (off := 0x3e) (sz := 4) (rs1 := .t1) (rs2 := .x0) (delta := -56)
    hal hfit (by omega) de_dec_bne3e
    (fun _ => by rw [h56]; omega) (fun _ => by rw [h56]; omega)
    (fun _ => by rw [h56]; omega) ?_
  have hbne : (rf2.get .t1 != rf2.get .x0) = decide (rem ≠ 1) := by
    rw [hrf2E.2.1, hsub1, show rf2.get .x0 = 0#32 from rfl]
    by_cases hr1 : rem = 1
    · subst hr1; rfl
    · simp only [hr1, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat] at this
      omega
  rw [hbne]
  have hpcDone : (if decide (rem ≠ 1) = true then
        pcAt subrBase (((0x3e : Nat) : Int) + (-56 : Int64).toInt).toNat
      else pcAt subrBase (0x3e + 4)) =
      pcAt subrBase (if decide (rem ≠ 1) then 0x06 else 0x42) := by
    rw [h56]; cases decide (rem ≠ 1) <;> rfl
  have hstep := s32_signed_carry_step u v (d.regs.get .t0) dLimb eLimb huv hcB
  dsimp only at hstep
  refine .done _ ⟨hpcDone, hrf2E.2.2.2.1, hrf2E.2.2.2.2.1, hrf2E.2.2.2.2.2.1,
    hrf2E.1, hrf2E.2.1.trans hsub1, hrf2E.2.2.2.2.2.2.1, hrf2E.2.2.2.2.2.2.2.1,
    hrf2E.2.2.2.2.2.2.2.2.1, hrf2E.2.2.2.2.2.2.2.2.2,
    ⟨rf1.get .a5, hdm1', by rw [hrf1E.1, hrf2E.2.2.1]; exact hstep.1,
      by rw [hrf2E.2.2.1]; exact hstep.2⟩, ?_⟩
  rw [ha1, ha2_1, hrf1E.2.2.2.2.2.2.2.2.1]
  have hz0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  simp only [deMulIterLeak, hz0, BitVec.add_zero, List.append_assoc, List.cons_append,
    List.nil_append]

private theorem deFold_limb_step {subrBase outPtr ptr q cIn wIn : BitVec 32} {idx : Nat}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgUpdateDePC2Subr.size ≤ 2 ^ 32)
    (hpAl : isAligned .W32 ptr = true) (hidx : idx < 8)
    (hqB : -2 ^ 30 - 4 ≤ q.toInt ∧ q.toInt ≤ 2 ^ 30 + 4)
    (hcB : -2 ≤ cIn.toInt ∧ cIn.toInt ≤ 2)
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = ptr)
    (ht0 : d.regs.get .t0 = q) (hgp : d.regs.get .gp = q.sshiftRight 31)
    (ha5 : d.regs.get .a5 = 0#32 - q) (htp : d.regs.get .tp = (0#32 - q).sshiftRight 31)
    (ht1 : d.regs.get .t1 = cIn) (ht2 : d.regs.get .t2 = BitVec.ofNat 32 idx)
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec wIn).At ptr) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateDePC2Subr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (if idx + 1 ≠ 8 then 0x56 else 0x9e) ∧
        st.ms.data.regs.get .a0 = outPtr ∧ st.ms.data.regs.get .a1 = ptr + 4#32 ∧
        st.ms.data.regs.get .t0 = q ∧ st.ms.data.regs.get .gp = q.sshiftRight 31 ∧
        st.ms.data.regs.get .a5 = 0#32 - q ∧
        st.ms.data.regs.get .tp = (0#32 - q).sshiftRight 31 ∧
        st.ms.data.regs.get .t2 = BitVec.ofNat 32 (idx + 1) ∧
        st.ms.data.regs.get .x27 = d.regs.get .x27 ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ wOut : BitVec 32,
          (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec wOut).At ptr) ⋆ R) ∧
          (wOut.toNat : Int) + 2 ^ 32 * (st.ms.data.regs.get .t1).toInt =
            (wIn.toNat : Int) + cIn.toInt + deFoldCoeff idx * q.toInt ∧
          (-2 ≤ (st.ms.data.regs.get .t1).toInt ∧ (st.ms.data.regs.get .t1).toInt ≤ 2)) ∧
        st.leak = tr ++ deFoldLimbLeak subrBase ptr idx)
      ⟨⟨d, pcAt subrBase 0x56⟩, tr⟩ := by
  have hsz := sgUpdateDePC2Subr_size
  -- 0x56: srai a2, t1, 31
  refine reloc_aluBlock_step [(4, .SRAI .a2 .t1 31)] hal hfit de_dec_srai56 ?_
  have h5a : 0x56 + blockByteSize [(4, .SRAI .a2 .t1 31)] = 0x5a := rfl
  rw [h5a]
  have h1a1 : (d.regs.set .a2 (cIn.sshiftRight 31)).get .a1 = ptr := by
    rw [RegFile.get_set_of_ne _ (by decide), ha1]
  have hstepC := s32_fold_add_carry wIn cIn (by omega)
  dsimp only at hstepC
  -- 0x5a: lw a3, 0(a1)
  have hsrEq : evalAluOps d.regs [(4, .SRAI .a2 .t1 31)] = d.regs.set .a2 (cIn.sshiftRight 31) := by
    dsimp only [evalAluOps, evalAluOp32]; rw [ht1]
  rw [hsrEq]
  refine reloc_lw_step (off := 0x5a) (sz := 2) (rd := .a3) (rs1 := .a1) (imm := 0)
    (v := wIn) (R := R) hal hfit (by omega) de_dec_lw5a
    (by rw [h1a1]; simpa using hmem) (by rw [h1a1]; simpa using hpAl) ?_
  -- 0x5c..0x66: deFoldCarryOps
  refine reloc_aluBlock_step deFoldCarryOps hal hfit de_dec_foldCarry ?_
  have h66 : 0x5a + 2 + blockByteSize deFoldCarryOps = 0x66 := rfl
  rw [h66]
  have hCarry : ∀ rf : RegFile 32,
      rf = evalAluOps ((d.regs.set .a2 (cIn.sshiftRight 31)).set .a3 wIn) deFoldCarryOps →
      rf.get .a3 = wIn + cIn ∧
      rf.get .t1 = cIn.sshiftRight 31 + cond ((wIn + cIn).ult cIn) 1#32 0#32 ∧
      rf.get .t0 = q ∧ rf.get .gp = q.sshiftRight 31 ∧
      rf.get .a5 = 0#32 - q ∧ rf.get .tp = (0#32 - q).sshiftRight 31 ∧
      rf.get .t2 = BitVec.ofNat 32 idx ∧ rf.get .a1 = ptr ∧ rf.get .a0 = outPtr ∧
      rf.get .x27 = d.regs.get .x27 ∧ rf.get .sp = d.regs.get .sp ∧ rf.get .ra = d.regs.get .ra :=
        by
    intro rf hrf
    have hE := eval_deFoldCarry ((d.regs.set .a2 (cIn.sshiftRight 31)).set .a3 wIn)
    dsimp only at hE
    rw [← hrf] at hE
    have hG : ∀ r, r ≠ .a2 → r ≠ .a3 →
        ((d.regs.set .a2 (cIn.sshiftRight 31)).set .a3 wIn).get r = d.regs.get r :=
      fun r h2 h3 => (RegFile.get_set_of_ne _ h3.symm _).trans (RegFile.get_set_of_ne _ h2.symm _)
    have hA2 : ((d.regs.set .a2 (cIn.sshiftRight 31)).set .a3 wIn).get .a2 = cIn.sshiftRight 31 :=
      (RegFile.get_set_of_ne _ (by decide) _).trans (RegFile.get_set_same _ (by decide) _)
    have hA3 : ((d.regs.set .a2 (cIn.sshiftRight 31)).set .a3 wIn).get .a3 = wIn :=
      RegFile.get_set_same _ (by decide) _
    simp only [hA2, hA3, hG .t1 (by decide) (by decide), hG .t0 (by decide) (by decide),
      hG .gp (by decide) (by decide), hG .a5 (by decide) (by decide),
      hG .tp (by decide) (by decide), hG .t2 (by decide) (by decide),
      hG .a1 (by decide) (by decide), hG .a0 (by decide) (by decide),
      hG .x27 (by decide) (by decide), hG .sp (by decide) (by decide),
      hG .ra (by decide) (by decide), ha0, ha1, ht0, hgp, ha5, htp, ht1, ht2] at hE
    exact hE
  generalize hrfC : evalAluOps ((d.regs.set .a2 (cIn.sshiftRight 31)).set .a3 wIn) deFoldCarryOps =
    rfC
  have hC := hCarry rfC hrfC.symm
  -- Tail helper from 0x92 (.Ldep_st_3c2) -> 0x56 or 0x9e
  have hTail : ∀ (rfS : RegFile 32) (trS : LeakTrace 32),
      rfS.get .a0 = outPtr → rfS.get .a1 = ptr → rfS.get .t0 = q →
      rfS.get .gp = q.sshiftRight 31 → rfS.get .a5 = 0#32 - q →
      rfS.get .tp = (0#32 - q).sshiftRight 31 → rfS.get .t2 = BitVec.ofNat 32 idx →
      rfS.get .x27 = d.regs.get .x27 → rfS.get .sp = d.regs.get .sp →
      rfS.get .ra = d.regs.get .ra →
      (((rfS.get .a3).toNat : Int) + 2 ^ 32 * (rfS.get .t1).toInt =
        (wIn.toNat : Int) + cIn.toInt + deFoldCoeff idx * q.toInt) →
      (-2 ≤ (rfS.get .t1).toInt ∧ (rfS.get .t1).toInt ≤ 2) →
      trS = tr ++ [LeakEvent.fetch (subrBase + 0x56#32) 4,
        .fetch (subrBase + 0x5a#32) 2, .load ptr .W32] ++
        aluBlockLeak subrBase 0x5c deFoldCarryOps ++ deFoldBranchLeak subrBase idx →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateDePC2Subr subrBase)
        (fun st =>
          st.ms.pc = pcAt subrBase (if idx + 1 ≠ 8 then 0x56 else 0x9e) ∧
          st.ms.data.regs.get .a0 = outPtr ∧ st.ms.data.regs.get .a1 = ptr + 4#32 ∧
          st.ms.data.regs.get .t0 = q ∧ st.ms.data.regs.get .gp = q.sshiftRight 31 ∧
          st.ms.data.regs.get .a5 = 0#32 - q ∧
          st.ms.data.regs.get .tp = (0#32 - q).sshiftRight 31 ∧
          st.ms.data.regs.get .t2 = BitVec.ofNat 32 (idx + 1) ∧
          st.ms.data.regs.get .x27 = d.regs.get .x27 ∧
          st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
          (∃ wOut : BitVec 32,
            (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec wOut).At ptr) ⋆ R) ∧
            (wOut.toNat : Int) + 2 ^ 32 * (st.ms.data.regs.get .t1).toInt =
              (wIn.toNat : Int) + cIn.toInt + deFoldCoeff idx * q.toInt ∧
            (-2 ≤ (st.ms.data.regs.get .t1).toInt ∧ (st.ms.data.regs.get .t1).toInt ≤ 2)) ∧
          st.leak = tr ++ deFoldLimbLeak subrBase ptr idx)
        ⟨⟨{ regs := rfS, dmem := d.dmem, csrs := d.csrs }, pcAt subrBase 0x92⟩, trS⟩ := by
    intro rfS trS sa0 sa1 st0 sgp sa5 stp st2 sx27 ssp sra sEq sB strS
    refine reloc_sw_step (off := 0x92) (sz := 2) (rs1 := .a1) (rs2 := .a3) (imm := 0)
      (old := wIn) (R := R) hal hfit (by omega) de_dec_sw92
      (by rw [sa1]; simpa using hmem) (by rw [sa1]; simpa using hpAl) fun dm1 hdm1 => ?_
    have hdm1' : dm1 =⋆ Eq ((UInt32.ofBitVec (rfS.get .a3)).At ptr) ⋆ R := by
      rw [sa1] at hdm1; simpa using hdm1
    refine reloc_aluBlock_step deFoldNextOps hal hfit de_dec_foldNext ?_
    have h9a : 0x92 + 2 + blockByteSize deFoldNextOps = 0x9a := rfl
    rw [h9a]
    have hN := eval_deFoldNext rfS
    generalize evalAluOps rfS deFoldNextOps = rfN at hN ⊢
    dsimp only at hN
    rw [sa1, st2, st0, sgp, sa5, stp, sa0, sx27, ssp, sra] at hN
    have hidx1 : BitVec.ofNat 32 idx + 1#32 = BitVec.ofNat 32 (idx + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h68 : (-68 : Int64).toInt = -68 := rfl
    refine reloc_bne_step (off := 0x9a) (sz := 4) (rs1 := .t2) (rs2 := .a2) (delta := -68)
      hal hfit (by omega) de_dec_bne9a
      (fun _ => by rw [h68]; omega) (fun _ => by rw [h68]; omega)
      (fun _ => by rw [h68]; omega) ?_
    have hbne : (rfN.get .t2 != rfN.get .a2) = decide (idx + 1 ≠ 8) := by
      rw [hN.2.1, hidx1, hN.2.2.1]
      by_cases h8 : idx + 1 = 8
      · rw [h8]; rfl
      · simp only [h8, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    rw [hbne]
    have hpcDone : (if decide (idx + 1 ≠ 8) = true then
          pcAt subrBase (((0x9a : Nat) : Int) + (-68 : Int64).toInt).toNat
        else pcAt subrBase (0x9a + 4)) =
        pcAt subrBase (if idx + 1 ≠ 8 then 0x56 else 0x9e) := by
      rw [h68]; by_cases h8 : idx + 1 = 8 <;> simp [h8]
    refine .done _ ⟨hpcDone, hN.2.2.2.2.2.2.2.2.1, hN.1, hN.2.2.2.2.1, hN.2.2.2.2.2.1,
      hN.2.2.2.2.2.2.1, hN.2.2.2.2.2.2.2.1, hN.2.1.trans hidx1, hN.2.2.2.2.2.2.2.2.2.1,
      hN.2.2.2.2.2.2.2.2.2.2.1, hN.2.2.2.2.2.2.2.2.2.2.2,
      ⟨rfS.get .a3, hdm1', by rw [hN.2.2.2.1]; exact sEq, by rw [hN.2.2.2.1]; exact sB⟩, ?_⟩
    rw [strS, sa1]
    have hz0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
    simp only [deFoldLimbLeak, hz0, BitVec.add_zero, List.append_assoc, List.cons_append,
      List.nil_append]
  -- Dispatch by exact public index `idx ∈ {0..7}`!
  have h34 : (34 : Int64).toInt = 34 := rfl
  have h28 : (28 : Int64).toInt = 28 := rfl
  have h10 : (10 : Int64).toInt = 10 := rfl
  have h26 : (26 : Int64).toInt = 26 := rfl
  have h12 : (12 : Int64).toInt = 12 := rfl
  have hNegQ : (0#32 - q).toInt = -q.toInt := s32_neg_toInt q hqB
  have hNegQB : -2 ^ 30 - 4 ≤ (0#32 - q).toInt ∧ (0#32 - q).toInt ≤ 2 ^ 30 + 4 := by omega
  have hz0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  have hBaseLk :
      tr ++ aluBlockLeak subrBase 0x56 [(4, .SRAI .a2 .t1 31)] ++
        [LeakEvent.fetch (subrBase + 0x5a#32) 2,
          .load (ptr + (0 : Int64).toBitVec.setWidth 32) .W32] ++
        aluBlockLeak subrBase 0x5c deFoldCarryOps =
      tr ++ [LeakEvent.fetch (subrBase + 0x56#32) 4, .fetch (subrBase + 0x5a#32) 2,
        .load ptr .W32] ++
        aluBlockLeak subrBase 0x5c deFoldCarryOps := by
    simp only [aluBlockLeak, hz0, BitVec.add_zero, List.append_assoc, List.cons_append,
      List.nil_append]
  refine reloc_beq_step (off := 0x66) (sz := 4) (rs1 := .t2) (rs2 := .x0) (delta := 34)
    hal hfit (by omega) de_dec_beq66
    (fun _ => by rw [h34]; omega) (fun _ => by rw [h34]; omega) (fun _ => by rw [h34]; omega) ?_
  have hbe0 : (rfC.get .t2 == rfC.get .x0) = decide (idx = 0) := by
    rw [hC.2.2.2.2.2.2.1, show rfC.get .x0 = 0#32 from rfl]
    match idx, hidx with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  rw [hbe0]
  by_cases h0 : idx = 0
  · subst h0
    simp only [decide_true, ↓reduceIte]
    have h88 : (((0x66 : Nat) : Int) + (34 : Int64).toInt).toNat = 0x88 := rfl
    rw [h88]
    refine reloc_aluBlock_step deFoldAddqOps hal hfit de_dec_addq ?_
    have h92 : 0x88 + blockByteSize deFoldAddqOps = 0x92 := rfl
    rw [h92]
    have hA := eval_deFoldAddq rfC
    generalize evalAluOps rfC deFoldAddqOps = rfA at hA ⊢
    dsimp only at hA
    rw [hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1,
      hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1,
      hC.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2] at hA
    have hQ :=
      s32_fold_add_q (wIn + cIn) (cIn.sshiftRight 31 + cond ((wIn + cIn).ult cIn) 1#32 0#32) q
      hstepC.2 hqB
    dsimp only at hQ
    refine hTail rfA _ hA.2.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.1 hA.2.2.1 hA.2.2.2.1
      hA.2.2.2.2.1 hA.2.2.2.2.2.1 hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.2.1
      hA.2.2.2.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.2.2.2
      (by rw [hA.1, hA.2.1]; simp only [deFoldCoeff, true_or, ↓reduceIte]; omega)
      (by rw [hA.2.1]; exact hQ.2) ?_
    rw [h1a1, hBaseLk]
    simp only [deFoldBranchLeak, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
  · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
    refine reloc_aluBlock_step [(2, .ADDI .a2 .x0 (.int64 7))] hal hfit de_dec_li7 ?_
    have h6c : 0x66 + 4 + blockByteSize [(2, .ADDI .a2 .x0 (.int64 7))] = 0x6c := rfl
    rw [h6c]
    have hL7 : evalAluOps rfC [(2, .ADDI .a2 .x0 (.int64 7))] = rfC.set .a2 7#32 := rfl
    rw [hL7]
    refine reloc_beq_step (off := 0x6c) (sz := 4) (rs1 := .t2) (rs2 := .a2) (delta := 28)
      hal hfit (by omega) de_dec_beq6c
      (fun _ => by rw [h28]; omega) (fun _ => by rw [h28]; omega) (fun _ => by rw [h28]; omega) ?_
    have hbe7 : ((rfC.set .a2 7#32).get .t2 == (rfC.set .a2 7#32).get .a2) = decide (idx = 7) := by
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hC.2.2.2.2.2.2.1]
      match idx, hidx with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    rw [hbe7]
    by_cases h7 : idx = 7
    · subst h7
      simp only [decide_true, ↓reduceIte]
      have h88 : (((0x6c : Nat) : Int) + (28 : Int64).toInt).toNat = 0x88 := rfl
      rw [h88]
      refine reloc_aluBlock_step deFoldAddqOps hal hfit de_dec_addq ?_
      have h92 : 0x88 + blockByteSize deFoldAddqOps = 0x92 := rfl
      rw [h92]
      have hA := eval_deFoldAddq (rfC.set .a2 7#32)
      generalize evalAluOps (rfC.set .a2 7#32) deFoldAddqOps = rfA at hA ⊢
      dsimp only at hA
      have hG7 : ∀ r, r ≠ .a2 → (rfC.set .a2 7#32).get r = rfC.get r :=
        fun r hr => RegFile.get_set_of_ne _ hr.symm _
      simp only [hG7 .a3 (by decide), hG7 .t0 (by decide), hG7 .t1 (by decide), hG7 .gp (by decide),
        hG7 .a5 (by decide), hG7 .tp (by decide), hG7 .t2 (by decide), hG7 .a1 (by decide),
        hG7 .a0 (by decide), hG7 .x27 (by decide), hG7 .sp (by decide), hG7 .ra (by decide),
        hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1,
        hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1,
        hC.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2] at hA
      have hQ :=
        s32_fold_add_q (wIn + cIn) (cIn.sshiftRight 31 + cond ((wIn + cIn).ult cIn) 1#32 0#32) q
        hstepC.2 hqB
      dsimp only at hQ
      refine hTail rfA _ hA.2.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.1 hA.2.2.1 hA.2.2.2.1
        hA.2.2.2.2.1 hA.2.2.2.2.2.1 hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.2.1
        hA.2.2.2.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.2.2.2
        (by rw [hA.1, hA.2.1]; simp only [deFoldCoeff, or_true, ↓reduceIte]; omega)
        (by rw [hA.2.1]; exact hQ.2) ?_
      rw [h1a1, hBaseLk]
      simp only [deFoldBranchLeak, aluBlockLeak, show (7 : Nat) ≠ 0 by decide, ↓reduceIte,
        List.append_assoc, List.cons_append, List.nil_append]
    · simp only [decide_eq_false h7, Bool.false_eq_true, ↓reduceIte]
      refine reloc_aluBlock_step [(2, .ADDI .a2 .x0 (.int64 3))] hal hfit de_dec_li3 ?_
      have h72 : 0x6c + 4 + blockByteSize [(2, .ADDI .a2 .x0 (.int64 3))] = 0x72 := rfl
      rw [h72]
      have hL3 : evalAluOps (rfC.set .a2 7#32) [(2, .ADDI .a2 .x0 (.int64 3))] =
          (rfC.set .a2 7#32).set .a2 3#32 := rfl
      rw [hL3]
      refine reloc_beq_step (off := 0x72) (sz := 4) (rs1 := .t2) (rs2 := .a2) (delta := 10)
        hal hfit (by omega) de_dec_beq72
        (fun _ => by rw [h10]; omega) (fun _ => by rw [h10]; omega) (fun _ => by rw [h10]; omega) ?_
      have hG3 : ∀ r, r ≠ .a2 → ((rfC.set .a2 7#32).set .a2 3#32).get r = rfC.get r :=
        fun r hr => (RegFile.get_set_of_ne _ hr.symm _).trans (RegFile.get_set_of_ne _ hr.symm _)
      have hbe3 : (((rfC.set .a2 7#32).set .a2 3#32).get .t2 ==
          ((rfC.set .a2 7#32).set .a2 3#32).get .a2) = decide (idx = 3) := by
        rw [hG3 .t2 (by decide), RegFile.get_set_same _ (by decide), hC.2.2.2.2.2.2.1]
        match idx, hidx with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      rw [hbe3]
      by_cases h3 : idx = 3
      · subst h3
        simp only [decide_true, ↓reduceIte]
        have h7c : (((0x72 : Nat) : Int) + (10 : Int64).toInt).toNat = 0x7c := rfl
        rw [h7c]
        refine reloc_aluBlock_step deFoldSubqOps hal hfit de_dec_subq ?_
        have h86 : 0x7c + blockByteSize deFoldSubqOps = 0x86 := rfl
        rw [h86]
        have hS := eval_deFoldSubq ((rfC.set .a2 7#32).set .a2 3#32)
        generalize evalAluOps ((rfC.set .a2 7#32).set .a2 3#32) deFoldSubqOps = rfS at hS ⊢
        dsimp only at hS
        simp only [hG3 .a3 (by decide), hG3 .t0 (by decide), hG3 .t1 (by decide),
          hG3 .gp (by decide),
          hG3 .a5 (by decide), hG3 .tp (by decide), hG3 .t2 (by decide), hG3 .a1 (by decide),
          hG3 .a0 (by decide), hG3 .x27 (by decide), hG3 .sp (by decide), hG3 .ra (by decide),
          hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1,
          hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1,
          hC.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2] at hS
        refine reloc_jal_step (off := 0x86) (sz := 2) (rd := .x0) (delta := 12)
          hal hfit (by omega) de_dec_j86
          (by rw [h12]; omega) (by rw [h12]; omega) (by rw [h12]; omega) ?_
        have h92 : (((0x86 : Nat) : Int) + (12 : Int64).toInt).toNat = 0x92 := rfl
        have hx0 : ∀ v, rfS.set .x0 v = rfS := fun v => by simp [RegFile.set]
        rw [h92, hx0]
        have hQ := s32_fold_add_q (wIn + cIn)
          (cIn.sshiftRight 31 + cond ((wIn + cIn).ult cIn) 1#32 0#32) (0#32 - q) hstepC.2 hNegQB
        dsimp only at hQ
        refine hTail rfS _ hS.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.1 hS.2.2.1 hS.2.2.2.1
          hS.2.2.2.2.1 hS.2.2.2.2.2.1 hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.1
          hS.2.2.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.2.2
          (by rw [hS.1, hS.2.1]; simp only [deFoldCoeff, show (3 : Nat) ≠ 0 by decide,
            show (3 : Nat) ≠ 7 by decide, or_self, ↓reduceIte, true_or]; omega)
          (by rw [hS.2.1]; exact hQ.2) ?_
        rw [h1a1, hBaseLk]
        simp only [deFoldBranchLeak, aluBlockLeak, show (3 : Nat) ≠ 0 by decide,
          show (3 : Nat) ≠ 7 by decide, ↓reduceIte, List.append_assoc, List.cons_append,
            List.nil_append]
      · simp only [decide_eq_false h3, Bool.false_eq_true, ↓reduceIte]
        refine reloc_aluBlock_step [(2, .ADDI .a2 .x0 (.int64 6))] hal hfit de_dec_li6 ?_
        have h78 : 0x72 + 4 + blockByteSize [(2, .ADDI .a2 .x0 (.int64 6))] = 0x78 := rfl
        rw [h78]
        have hL6 : evalAluOps ((rfC.set .a2 7#32).set .a2 3#32) [(2, .ADDI .a2 .x0 (.int64 6))] =
            ((rfC.set .a2 7#32).set .a2 3#32).set .a2 6#32 := rfl
        rw [hL6]
        refine reloc_bne_step (off := 0x78) (sz := 4) (rs1 := .t2) (rs2 := .a2) (delta := 26)
          hal hfit (by omega) de_dec_bne78
          (fun _ => by rw [h26]; omega) (fun _ => by rw [h26]; omega) (fun _ =>
            by rw [h26]; omega) ?_
        have hG6 : ∀ r, r ≠ .a2 →
            (((rfC.set .a2 7#32).set .a2 3#32).set .a2 6#32).get r = rfC.get r :=
          fun r hr => (RegFile.get_set_of_ne _ hr.symm _).trans (hG3 r hr)
        have hbn6 : ((((rfC.set .a2 7#32).set .a2 3#32).set .a2 6#32).get .t2 !=
            (((rfC.set .a2 7#32).set .a2 3#32).set .a2 6#32).get .a2) = decide (idx ≠ 6) := by
          rw [hG6 .t2 (by decide), RegFile.get_set_same _ (by decide), hC.2.2.2.2.2.2.1]
          match idx, hidx with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
        rw [hbn6]
        by_cases h6 : idx = 6
        · subst h6
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine reloc_aluBlock_step deFoldSubqOps hal hfit de_dec_subq ?_
          have h86 : 0x78 + 4 + blockByteSize deFoldSubqOps = 0x86 := rfl
          rw [h86]
          have hS := eval_deFoldSubq (((rfC.set .a2 7#32).set .a2 3#32).set .a2 6#32)
          generalize evalAluOps (((rfC.set .a2 7#32).set .a2 3#32).set .a2 6#32) deFoldSubqOps =
            rfS at hS ⊢
          dsimp only at hS
          simp only [hG6 .a3 (by decide), hG6 .t0 (by decide), hG6 .t1 (by decide),
            hG6 .gp (by decide),
            hG6 .a5 (by decide), hG6 .tp (by decide), hG6 .t2 (by decide), hG6 .a1 (by decide),
            hG6 .a0 (by decide), hG6 .x27 (by decide), hG6 .sp (by decide), hG6 .ra (by decide),
            hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1,
            hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1,
            hC.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2] at hS
          refine reloc_jal_step (off := 0x86) (sz := 2) (rd := .x0) (delta := 12)
            hal hfit (by omega) de_dec_j86
            (by rw [h12]; omega) (by rw [h12]; omega) (by rw [h12]; omega) ?_
          have h92 : (((0x86 : Nat) : Int) + (12 : Int64).toInt).toNat = 0x92 := rfl
          have hx0 : ∀ v, rfS.set .x0 v = rfS := fun v => by simp [RegFile.set]
          rw [h92, hx0]
          have hQ := s32_fold_add_q (wIn + cIn)
            (cIn.sshiftRight 31 + cond ((wIn + cIn).ult cIn) 1#32 0#32) (0#32 - q) hstepC.2 hNegQB
          dsimp only at hQ
          refine hTail rfS _ hS.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.1 hS.2.2.1 hS.2.2.2.1
            hS.2.2.2.2.1 hS.2.2.2.2.2.1 hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.1
            hS.2.2.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.2.2
            (by rw [hS.1, hS.2.1]; simp only [deFoldCoeff, show (6 : Nat) ≠ 0 by decide,
              show (6 : Nat) ≠ 7 by decide, or_self, ↓reduceIte, or_true]; omega)
            (by rw [hS.2.1]; exact hQ.2) ?_
          rw [h1a1, hBaseLk]
          simp only [deFoldBranchLeak, aluBlockLeak, show (6 : Nat) ≠ 0 by decide,
            show (6 : Nat) ≠ 7 by decide, show (6 : Nat) ≠ 3 by decide, ↓reduceIte,
            List.append_assoc, List.cons_append, List.nil_append]
        · simp only [ne_eq, h6, not_false_eq_true, decide_true, ↓reduceIte]
          have h92 : (((0x78 : Nat) : Int) + (26 : Int64).toInt).toNat = 0x92 := rfl
          rw [h92]
          refine hTail (((rfC.set .a2 7#32).set .a2 3#32).set .a2 6#32) _
            ((hG6 .a0 (by decide)).trans hC.2.2.2.2.2.2.2.2.1)
            ((hG6 .a1 (by decide)).trans hC.2.2.2.2.2.2.2.1)
            ((hG6 .t0 (by decide)).trans hC.2.2.1)
            ((hG6 .gp (by decide)).trans hC.2.2.2.1)
            ((hG6 .a5 (by decide)).trans hC.2.2.2.2.1)
            ((hG6 .tp (by decide)).trans hC.2.2.2.2.2.1)
            ((hG6 .t2 (by decide)).trans hC.2.2.2.2.2.2.1)
            ((hG6 .x27 (by decide)).trans hC.2.2.2.2.2.2.2.2.2.1)
            ((hG6 .sp (by decide)).trans hC.2.2.2.2.2.2.2.2.2.2.1)
            ((hG6 .ra (by decide)).trans hC.2.2.2.2.2.2.2.2.2.2.2)
            (by rw [hG6 .a3 (by decide), hG6 .t1 (by decide), hC.1, hC.2.1]
                simp only [deFoldCoeff, h0, h7, h3, h6, or_self, ↓reduceIte]; omega)
            (by rw [hG6 .t1 (by decide), hC.2.1]; omega) ?_
          rw [h1a1, hBaseLk]
          simp only [deFoldBranchLeak, aluBlockLeak, h0, h7, h3, h6, ↓reduceIte,
            List.append_assoc, List.cons_append, List.nil_append]

/-- Single complete fold pass (`0x44 -> 0x44` if `passRem = 2`, else `0xa6` if `passRem = 1`). -/
private theorem deFold_pass_step {subrBase outPtr q : BitVec 32} {buf : List (BitVec 32)}
    {passRem : Nat} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgUpdateDePC2Subr.size ≤ 2 ^ 32)
    (hoAl : isAligned .W32 outPtr = true) (hbufLen : buf.length = 8)
    (hp1 : passRem = 1 ∨ passRem = 2)
    (hqB : -2 ^ 30 - 4 ≤ q.toInt ∧ q.toInt ≤ 2 ^ 30 + 4)
    (ha0 : d.regs.get .a0 = outPtr) (ht0 : d.regs.get .t0 = q)
    (hx27 : d.regs.get .x27 = BitVec.ofNat 32 passRem)
    (hmem : d.dmem =⋆ wordsAt outPtr buf ⋆ R) :
    let cont := decide (passRem = 2)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateDePC2Subr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (if cont then 0x44 else 0xa6) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .x27 = BitVec.ofNat 32 (passRem - 1) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (-2 ≤ (st.ms.data.regs.get .t0).toInt ∧ (st.ms.data.regs.get .t0).toInt ≤ 2) ∧
        (∃ buf' : List (BitVec 32),
          buf'.length = 8 ∧
          (st.ms.data.dmem =⋆ wordsAt outPtr buf' ⋆ R) ∧
          (evalWords32 buf' : Int) + 2 ^ 256 * (st.ms.data.regs.get .t0).toInt =
            (evalWords32 buf : Int) + q.toInt * (p256Delta : Int)) ∧
        st.leak = tr ++ deFoldPassLeak subrBase outPtr cont)
      ⟨⟨d, pcAt subrBase 0x44⟩, tr⟩ := by
  have hsz := sgUpdateDePC2Subr_size
  refine reloc_aluBlock_step deFoldSetupOps hal hfit de_dec_foldSetup ?_
  have h56 : 0x44 + blockByteSize deFoldSetupOps = 0x56 := rfl
  rw [h56]
  have hS := eval_deFoldSetup d.regs
  generalize evalAluOps d.regs deFoldSetupOps = rfS at hS ⊢
  dsimp only at hS
  rw [ht0, ha0, hx27] at hS
  -- Loop induction over `k` remaining limbs (`idx = 8 - k`)
  have hLoop : ∀ (k : Nat) (hk8 : k ≤ 8) (dx : MachineData 32) (cur : List (BitVec 32))
      (trx : LeakTrace 32) (hcur : cur.length = 8),
      dx.regs.get .a0 = outPtr →
      dx.regs.get .a1 = outPtr + BitVec.ofNat 32 (4 * (8 - k)) →
      dx.regs.get .t0 = q → dx.regs.get .gp = q.sshiftRight 31 →
      dx.regs.get .a5 = 0#32 - q → dx.regs.get .tp = (0#32 - q).sshiftRight 31 →
      dx.regs.get .t2 = BitVec.ofNat 32 (8 - k) →
      dx.regs.get .x27 = BitVec.ofNat 32 passRem →
      dx.regs.get .sp = d.regs.get .sp → dx.regs.get .ra = d.regs.get .ra →
      (-2 ≤ (dx.regs.get .t1).toInt ∧ (dx.regs.get .t1).toInt ≤ 2) →
      (dx.dmem =⋆ wordsAt outPtr cur ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateDePC2Subr subrBase)
        (fun st =>
          st.ms.pc = pcAt subrBase 0x9e ∧
          st.ms.data.regs.get .a0 = outPtr ∧
          st.ms.data.regs.get .x27 = BitVec.ofNat 32 passRem ∧
          st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
          (-2 ≤ (st.ms.data.regs.get .t1).toInt ∧ (st.ms.data.regs.get .t1).toInt ≤ 2) ∧
          (∃ cur' : List (BitVec 32), ∃ hcur' : cur'.length = 8,
            (∀ (i : Nat) (hi : i < 8 - k), cur'[i]'(by omega) = cur[i]'(by omega)) ∧
            (st.ms.data.dmem =⋆ wordsAt outPtr cur' ⋆ R) ∧
            (evalWords32 (cur'.drop (8 - k)) : Int) +
              2 ^ (32 * k) * (st.ms.data.regs.get .t1).toInt =
              (evalWords32 (cur.drop (8 - k)) : Int) + (dx.regs.get .t1).toInt +
              q.toInt * deFoldSuffixWeight k) ∧
          st.leak = trx ++ deFoldLoopLeak subrBase outPtr (8 - k) k)
        ⟨⟨dx, pcAt subrBase (if k = 0 then 0x9e else 0x56)⟩, trx⟩ := by
    intro k
    induction k with
    | zero =>
      intro _ dx cur trx hcur ha0x _ _ _ _ _ _ hx27x hspx hrax hcBx hdmx
      simp only [↓reduceIte, Nat.sub_zero]
      refine .done _ ⟨rfl, ha0x, hx27x, hspx, hrax, hcBx,
        ⟨cur, hcur, fun _ _ => rfl, hdmx,
          by simp [evalWords32, deFoldSuffixWeight]⟩,
        by simp [deFoldLoopLeak]⟩
    | succ m ih =>
      intro hm8 dx cur trx hcur ha0x ha1x ht0x hgpx ha5x htpx ht2x hx27x hspx hrax hcBx hdmx
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hidx : 8 - (m + 1) < cur.length := by omega
      obtain ⟨F, hF, hFset⟩ := wordsAt_split outPtr cur (8 - (m + 1)) hidx dx.dmem R hdmx
      refine eventually_trans _ _ _ _
        (deFold_limb_step hal hfit (isAligned_add_mul4 hoAl _) (by omega) hqB hcBx
          ha0x ha1x ht0x hgpx ha5x htpx rfl ht2x hF) ?_
      rintro ⟨⟨d1, pc1⟩, tr1⟩
        ⟨hpc1, ha01, ha11, ht01, hgp1, ha51, htp1, ht21, hx271, hsp1, hra1,
         ⟨wOut, hdm1, hEq1, hc1B⟩, hlk1⟩
      dsimp only at hpc1 ha01 ha11 ht01 hgp1 ha51 htp1 ht21 hx271 hsp1 hra1 hdm1 hEq1 hc1B hlk1
      have hdm1W : d1.dmem =⋆ wordsAt outPtr (cur.set (8 - (m + 1)) wOut) ⋆ R :=
        hFset wOut d1.dmem hdm1
      have hpcM : pc1 = pcAt subrBase (if m = 0 then 0x9e else 0x56) := by
        rw [hpc1]
        by_cases hm0 : m = 0
        · simp [hm0]
        · simp [hm0, show 7 - m ≠ 7 by omega]
      subst hpcM hlk1
      have ha1N : outPtr + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
          outPtr + BitVec.ofNat 32 (4 * (8 - m)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hidxN : 8 - (m + 1) + 1 = 8 - m := by omega
      refine eventually_trans _ _ _ _
        (ih (by omega) d1 (cur.set (8 - (m + 1)) wOut) _ (by simp [hcur])
          ha01 (ha11.trans ha1N) ht01 hgp1 ha51 htp1 (by rw [ht21, hidxN])
          (hx271.trans hx27x) (hsp1.trans hspx) (hra1.trans hrax) hc1B hdm1W) ?_
      rintro st ⟨hpc2, ha02, hx272, hsp2, hra2, hc2B, ⟨cur', hcur', hpres, hdm2, hEq2⟩, hlk2⟩
      refine .done _ ⟨hpc2, ha02, hx272, hsp2, hra2, hc2B, ⟨cur', hcur',
        fun i hi => (hpres i (by omega)).trans (List.getElem_set_ne (by omega) _), hdm2, ?_⟩, ?_⟩
      · have hcurDrop : cur.drop (8 - (m + 1)) =
            cur[8 - (m + 1)]'hidx :: (cur.set (8 - (m + 1)) wOut).drop (8 - m) := by
          apply List.ext_getElem
          · simp [hcur]; omega
          · intro j hj _; cases j with
            | zero => simp [List.getElem_drop]
            | succ j' =>
              simp only [List.getElem_drop, List.getElem_cons_succ]
              rw [List.getElem_set_ne (by omega)]; congr 1; omega
        have hcur'Drop : cur'.drop (8 - (m + 1)) = wOut :: cur'.drop (8 - m) := by
          apply List.ext_getElem
          · simp [hcur']; omega
          · intro j hj _; cases j with
            | zero =>
              simp only [List.getElem_drop, Nat.add_zero, List.getElem_cons_zero]
              rw [hpres (8 - (m + 1)) (by omega)]; simp
            | succ j' =>
              simp only [List.getElem_drop, List.getElem_cons_succ]
              congr 1; omega
        have hevC : ∀ (w : BitVec 32) (tl : List (BitVec 32)),
            (evalWords32 (w :: tl) : Int) = (w.toNat : Int) + 2 ^ 32 * (evalWords32 tl : Int) := by
          intro w tl
          simp only [evalWords32, LimbGrind.evalRadix, List.map, Int.natCast_add, Int.natCast_mul]
          omega
        rw [hcurDrop, hcur'Drop, hevC, hevC]
        have hpow : (2 ^ (32 * (m + 1)) : Int) = 2 ^ 32 * 2 ^ (32 * m) := by
          rw [show 32 * (m + 1) = 32 + 32 * m by omega, Int.pow_add]
        rw [hpow, deFoldSuffixWeight_succ]
        have hqSplit : q.toInt * (deFoldCoeff (8 - (m + 1)) + 2 ^ 32 * deFoldSuffixWeight m) =
            deFoldCoeff (8 - (m + 1)) * q.toInt + 2 ^ 32 * (q.toInt * deFoldSuffixWeight m) := by
          rw [Int.mul_add, Int.mul_comm q.toInt (deFoldCoeff _), ← Int.mul_assoc,
            Int.mul_comm q.toInt (2 ^ 32), Int.mul_assoc]
        rw [hqSplit]
        exact de_fold_step_alg _ _ _ _ _ _ _ _ _ _ hEq1 hEq2
      · rw [hlk2]
        simp only [deFoldLoopLeak, hidxN, List.append_assoc]
  refine eventually_trans _ _ _ _
    (hLoop 8 (Nat.le_refl 8) { regs := rfS, dmem := d.dmem, csrs := d.csrs } buf _ hbufLen
      hS.2.2.2.2.2.2.2.1 (by simp [hS.2.2.2.2.2.2.1]) hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1
      (by simp [hS.2.2.2.2.2.1]) hS.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.1
      hS.2.2.2.2.2.2.2.2.2.2 (by rw [hS.2.2.2.2.1]; decide) hmem) ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, ha01, hx271, hsp1, hra1, hc1B, ⟨buf', hbuf'Len, _, hdm1, hEq1⟩,
    hlk1⟩
  dsimp only at hpc1 ha01 hx271 hsp1 hra1 hc1B hbuf'Len hdm1 hEq1 hlk1
  subst hpc1 hlk1
  refine reloc_aluBlock_step deFoldPassEndOps hal hfit de_dec_passEnd ?_
  have ha2 : 0x9e + blockByteSize deFoldPassEndOps = 0xa2 := rfl
  rw [ha2]
  have hE := eval_deFoldPassEnd d1.regs
  generalize evalAluOps d1.regs deFoldPassEndOps = rfE at hE ⊢
  dsimp only at hE
  rw [hx271, ha01, hsp1, hra1] at hE
  have hsub1 : BitVec.ofNat 32 passRem + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (passRem - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have h94 : (-94 : Int64).toInt = -94 := rfl
  refine reloc_bne_step (off := 0xa2) (sz := 4) (rs1 := .x27) (rs2 := .x0) (delta := -94)
    hal hfit (by omega) de_dec_bnea2
    (fun _ => by rw [h94]; omega) (fun _ => by rw [h94]; omega) (fun _ => by rw [h94]; omega) ?_
  have hbne : (rfE.get .x27 != rfE.get .x0) = decide (passRem = 2) := by
    rw [hE.2.1, hsub1, show rfE.get .x0 = 0#32 from rfl]
    rcases hp1 with rfl | rfl <;> rfl
  rw [hbne]
  have hpcDone : (if decide (passRem = 2) = true then
        pcAt subrBase (((0xa2 : Nat) : Int) + (-94 : Int64).toInt).toNat
      else pcAt subrBase (0xa2 + 4)) =
      pcAt subrBase (if decide (passRem = 2) then 0x44 else 0xa6) := by
    rw [h94]; cases decide (passRem = 2) <;> rfl
  simp only [Nat.sub_self, List.drop_zero, deFoldSuffixWeight_8, hS.2.2.2.2.1] at hEq1
  have h0int : (0#32 : BitVec 32).toInt = 0 := rfl
  rw [h0int, Int.add_zero] at hEq1
  refine .done _ ⟨hpcDone, hE.2.2.1, hE.2.1.trans hsub1, hE.2.2.2.1, hE.2.2.2.2,
    by rw [hE.1]; exact hc1B, ⟨buf', hbuf'Len, hdm1, by rw [hE.1]; exact hEq1⟩, ?_⟩
  simp only [deFoldPassLeak, List.append_assoc]

/-! ## 6. Full Core-2 `sg_update_de_p` Theorem (`c2@0x98c..0xa34`, 168 B) -/

/-- End-to-end Core-2 `sg_update_de_p` spec (`c2@0x98c..0xa34`, 168 B):
computes 8-limb `out < 2^256` with `(out : Int) % p256 = (u * d + v * e) % p256` matching
`P256SafeGcdMath.sgUpdateDeP_spec`, with secret-independent `LeakTrace`. -/
theorem sgUpdateDePC2_spec {subrBase outPtr dPtr ePtr u v : BitVec 32}
    {dWords eWords oldOut : List (BitVec 32)}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgUpdateDePC2Subr.size ≤ 2 ^ 32)
    (hoAl : isAligned .W32 outPtr = true) (hdAl : isAligned .W32 dPtr = true)
    (heAl : isAligned .W32 ePtr = true)
    (hdLen : dWords.length = 8) (heLen : eWords.length = 8) (hoLen : oldOut.length = 8)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = dPtr) (ha2 : d.regs.get .a2 = ePtr)
    (hs0 : d.regs.get .s0 = u) (hs1 : d.regs.get .s1 = v)
    (hmem : d.dmem =⋆ wordsAt outPtr oldOut ⋆ R)
    (hdeDisj : ∀ ws : List (BitVec 32), ws.length = 8 → ∀ dm, (dm =⋆ wordsAt outPtr ws ⋆ R) →
      (∀ (i : Nat) (hi : i < 8),
        ∃ Fd, dm =⋆ Eq ((UInt32.ofBitVec (dWords[i]'(by omega))).At
          (dPtr + BitVec.ofNat 32 (4 * i))) ⋆ Fd) ∧
      (∀ (i : Nat) (hi : i < 8),
        ∃ Fe, dm =⋆ Eq ((UInt32.ofBitVec (eWords[i]'(by omega))).At
          (ePtr + BitVec.ofNat 32 (4 * i))) ⋆ Fe)) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateDePC2Subr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ outWords : List (BitVec 32),
          outWords.length = 8 ∧
          evalWords32 outWords < 2 ^ 256 ∧
          (evalWords32 outWords : Int) % (p256 : Int) =
            (u.toInt * (evalWords32 dWords : Int) +
              v.toInt * (evalWords32 eWords : Int)) % (p256 : Int) ∧
          (st.ms.data.dmem =⋆ wordsAt outPtr outWords ⋆ R)) ∧
        st.leak = tr ++ sgUpdateDePC2Leak subrBase outPtr dPtr ePtr (d.regs.get .ra))
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  have hsz := sgUpdateDePC2Subr_size
  refine reloc_aluBlock_step deInitOps hal hfit de_dec_init ?_
  have h06 : 0 + blockByteSize deInitOps = 0x06 := rfl
  rw [h06]
  have hI := eval_deInit d.regs
  generalize evalAluOps d.regs deInitOps = rf0 at hI ⊢
  dsimp only at hI
  rw [ha0, ha1, ha2, hs0, hs1] at hI
  -- Loop 1 induction: k remaining limbs (1 ≤ k ≤ 8)
  have hMulLoop : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (dx : MachineData 32)
      (cur : List (BitVec 32)) (trx : LeakTrace 32) (hcur : cur.length = 8),
      dx.regs.get .a0 = outPtr →
      dx.regs.get .a1 = dPtr + BitVec.ofNat 32 (4 * (8 - k)) →
      dx.regs.get .a2 = ePtr + BitVec.ofNat 32 (4 * (8 - k)) →
      dx.regs.get .t2 = outPtr + BitVec.ofNat 32 (4 * (8 - k)) →
      dx.regs.get .t1 = BitVec.ofNat 32 k →
      dx.regs.get .s0 = u → dx.regs.get .s1 = v →
      dx.regs.get .sp = d.regs.get .sp → dx.regs.get .ra = d.regs.get .ra →
      (-2 ^ 30 - 2 ≤ (dx.regs.get .t0).toInt ∧ (dx.regs.get .t0).toInt ≤ 2 ^ 30 + 2) →
      (dx.dmem =⋆ wordsAt outPtr cur ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateDePC2Subr subrBase)
        (fun st =>
          st.ms.pc = pcAt subrBase 0x42 ∧
          st.ms.data.regs.get .a0 = outPtr ∧
          st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
          (-2 ^ 30 - 2 ≤ (st.ms.data.regs.get .t0).toInt ∧
            (st.ms.data.regs.get .t0).toInt ≤ 2 ^ 30 + 2) ∧
          (∃ cur' : List (BitVec 32), ∃ hcur' : cur'.length = 8,
            (∀ (i : Nat) (hi : i < 8 - k), cur'[i]'(by omega) = cur[i]'(by omega)) ∧
            (st.ms.data.dmem =⋆ wordsAt outPtr cur' ⋆ R) ∧
            (evalWords32 (cur'.drop (8 - k)) : Int) +
              2 ^ (32 * k) * (st.ms.data.regs.get .t0).toInt =
              u.toInt * (evalWords32 (dWords.drop (8 - k)) : Int) +
              v.toInt * (evalWords32 (eWords.drop (8 - k)) : Int) + (dx.regs.get .t0).toInt) ∧
          st.leak = trx ++ deMulLoopLeak subrBase
            (outPtr + BitVec.ofNat 32 (4 * (8 - k)))
            (dPtr + BitVec.ofNat 32 (4 * (8 - k)))
            (ePtr + BitVec.ofNat 32 (4 * (8 - k))) k)
        ⟨⟨dx, pcAt subrBase 0x06⟩, trx⟩ := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ m ih =>
      intro _ hm8 dx cur trx hcur ha0x ha1x ha2x ht2x ht1x hs0x hs1x hspx hrax hcBx hdmx
      have hidx : 8 - (m + 1) < cur.length := by omega
      obtain ⟨Fo, hFo, hFoSet⟩ := wordsAt_split outPtr cur (8 - (m + 1)) hidx dx.dmem R hdmx
      have hdeX := hdeDisj cur hcur dx.dmem hdmx
      have hdR := hdeX.1 (8 - (m + 1)) (by omega)
      have heR := hdeX.2 (8 - (m + 1)) (by omega)
      refine eventually_trans _ _ _ _
        (deMul_iter_step (rem := m + 1) hal hfit (isAligned_add_mul4 hoAl _)
          (isAligned_add_mul4 hdAl _) (isAligned_add_mul4 heAl _) (by omega) (by omega) huv hcBx
          ha0x ha1x ha2x hs0x hs1x ht1x ht2x hdR heR hFo) ?_
      rintro ⟨⟨d1, pc1⟩, tr1⟩
        ⟨hpc1, ha01, ha11, ha21, ht21, ht11, hs01, hs11, hsp1, hra1, ⟨w1, hdm1, hEq1, hc1B⟩, hlk1⟩
      dsimp only at hpc1 ha01 ha11 ha21 ht21 ht11 hs01 hs11 hsp1 hra1 hdm1 hEq1 hc1B hlk1
      have hdm1W : d1.dmem =⋆ wordsAt outPtr (cur.set (8 - (m + 1)) w1) ⋆ R :=
        hFoSet w1 d1.dmem hdm1
      cases m with
      | zero =>
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte] at hpc1 hlk1
        refine .done _ ⟨hpc1, ha01, hsp1.trans hspx, hra1.trans hrax, hc1B,
          ⟨cur.set 7 w1, by simp [hcur], fun i hi => List.getElem_set_ne (by omega) _, hdm1W, ?_⟩,
          by rw [hlk1]; simp only [deMulLoopLeak]⟩
        have hdrop7 : ∀ (xs : List (BitVec 32)) (h : xs.length = 8),
          xs.drop 7 = [xs[7]'(by omega)] := by
          intro xs h
          apply List.ext_getElem
          · simp [h]
          · intro j hj _; have hj0 : j = 0 := by simp [h] at hj; omega
            subst hj0; simp [List.getElem_drop]
        rw [hdrop7 (cur.set 7 w1) (by simp [hcur]), hdrop7 dWords hdLen, hdrop7 eWords heLen]
        simp only [List.getElem_set_self, evalWords32, LimbGrind.evalRadix, List.map,
          Nat.mul_zero, Nat.add_zero]
        exact hEq1
      | succ m' =>
        have hne1 : decide (m' + 1 + 1 ≠ 1) = true := decide_eq_true (by omega)
        simp only [hne1, ↓reduceIte] at hpc1 hlk1
        subst hpc1 hlk1
        have ha1N : dPtr + BitVec.ofNat 32 (4 * (8 - (m' + 2))) + 4#32 =
            dPtr + BitVec.ofNat 32 (4 * (8 - (m' + 1))) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have ha2N : ePtr + BitVec.ofNat 32 (4 * (8 - (m' + 2))) + 4#32 =
            ePtr + BitVec.ofNat 32 (4 * (8 - (m' + 1))) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have ht2N : outPtr + BitVec.ofNat 32 (4 * (8 - (m' + 2))) + 4#32 =
            outPtr + BitVec.ofNat 32 (4 * (8 - (m' + 1))) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        refine eventually_trans _ _ _ _
          (ih (by omega) (by omega) d1 (cur.set (8 - (m' + 2)) w1) _ (by simp [hcur])
            ha01 (ha11.trans ha1N) (ha21.trans ha2N) (ht21.trans ht2N)
            (by simpa using ht11) hs01 hs11 (hsp1.trans hspx) (hra1.trans hrax) hc1B hdm1W) ?_
        rintro st ⟨hpc2, ha02, hsp2, hra2, hc2B, ⟨cur', hcur', hpres, hdm2, hEq2⟩, hlk2⟩
        refine .done _ ⟨hpc2, ha02, hsp2, hra2, hc2B, ⟨cur', hcur',
          fun i hi => (hpres i (by omega)).trans (List.getElem_set_ne (by omega) _), hdm2, ?_⟩, ?_⟩
        · have hdropC : ∀ (xs : List (BitVec 32)) (h : xs.length = 8),
              xs.drop (8 - (m' + 2)) = xs[8 - (m' + 2)]'(by omega) :: xs.drop (8 - (m' + 1)) := by
            intro xs h
            apply List.ext_getElem
            · simp [h]; omega
            · intro j hj _; cases j with
              | zero => simp [List.getElem_drop]
              | succ j' => simp only [List.getElem_drop, List.getElem_cons_succ]; congr 1; omega
          have hevC : ∀ (w : BitVec 32) (tl : List (BitVec 32)),
              (evalWords32 (w :: tl) : Int) = (w.toNat : Int) + 2 ^ 32 * (evalWords32 tl : Int) :=
                by
            intro w tl
            simp only [evalWords32, LimbGrind.evalRadix, List.map, Int.natCast_add, Int.natCast_mul]
            omega
          rw [hdropC cur' hcur', hpres (8 - (m' + 2)) (by omega), List.getElem_set_self,
            hdropC dWords hdLen, hdropC eWords heLen, hevC, hevC, hevC]
          have hpow : (2 ^ (32 * (m' + 2)) : Int) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) := by
            rw [show 32 * (m' + 2) = 32 + 32 * (m' + 1) by omega, Int.pow_add]
          rw [hpow]
          exact de_mul_ind_alg _ _ _ _ _ _ _ _ _ _ _ _ hEq1 hEq2
        · rw [hlk2, ← ht2N, ← ha1N, ← ha2N]
          simp only [deMulLoopLeak, List.append_assoc]
  -- Run Loop 1 (8 limbs)
  refine eventually_trans _ _ _ _
    (hMulLoop 8 (by decide) (Nat.le_refl 8) { regs := rf0, dmem := d.dmem, csrs := d.csrs }
      oldOut _ hoLen hI.2.2.2.1 (by simp [hI.2.2.2.2.1]) (by simp [hI.2.2.2.2.2.1])
      (by simp [hI.2.2.1]) hI.2.1 hI.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.1
      hI.2.2.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.2.2 (by rw [hI.1]; decide) hmem) ?_
  rintro ⟨⟨dM, pcM⟩, trM⟩ ⟨hpcM, ha0M, hspM, hraM, hq0B, ⟨buf0, hbuf0Len, _, hdmM, hEqM⟩, hlkM⟩
  dsimp only at hpcM ha0M hspM hraM hq0B hbuf0Len hdmM hEqM hlkM
  subst hpcM hlkM
  simp only [Nat.sub_self, Nat.mul_zero, BitVec.add_zero, List.drop_zero, hI.1] at hEqM ⊢
  have h0int : (0#32 : BitVec 32).toInt = 0 := rfl
  rw [h0int, Int.add_zero] at hEqM
  -- 0x42: li x27, 2
  refine reloc_aluBlock_step [(2, .ADDI .x27 .x0 (.int64 2))] hal hfit de_dec_li2 ?_
  have h44 : 0x42 + blockByteSize [(2, .ADDI .x27 .x0 (.int64 2))] = 0x44 := rfl
  rw [h44]
  have hLi2 : evalAluOps dM.regs [(2, .ADDI .x27 .x0 (.int64 2))] = dM.regs.set .x27 2#32 := rfl
  rw [hLi2]
  -- Fold Pass 1 (passRem = 2 -> 0x44)
  refine eventually_trans _ _ _ _
    (deFold_pass_step (passRem := 2) (q := dM.regs.get .t0) hal hfit hoAl hbuf0Len (Or.inr rfl)
      (by omega) (by rw [RegFile.get_set_of_ne _ (by decide), ha0M])
      (by rw [RegFile.get_set_of_ne _ (by decide)])
      (by rw [RegFile.get_set_same _ (by decide)]) hdmM) ?_
  rintro ⟨⟨dF1, pcF1⟩, trF1⟩ ⟨hpcF1, ha0F1, hx27F1, hspF1, hraF1, hq1B, ⟨buf1, hbuf1Len, hdmF1,
    hEqF1⟩, hlkF1⟩
  dsimp only at hpcF1 ha0F1 hx27F1 hspF1 hraF1 hq1B hbuf1Len hdmF1 hEqF1 hlkF1
  simp only [decide_true, ↓reduceIte] at hpcF1 hlkF1
  subst hpcF1 hlkF1
  -- Fold Pass 2 (passRem = 1 -> 0xa6)
  refine eventually_trans _ _ _ _
    (deFold_pass_step (passRem := 1) (q := dF1.regs.get .t0) hal hfit hoAl hbuf1Len (Or.inl rfl)
      (by omega) ha0F1 rfl hx27F1 hdmF1) ?_
  rintro ⟨⟨dF2, pcF2⟩, trF2⟩ ⟨hpcF2, ha0F2, _, hspF2, hraF2, hq2B, ⟨buf2, hbuf2Len, hdmF2, hEqF2⟩,
    hlkF2⟩
  dsimp only at hpcF2 ha0F2 hspF2 hraF2 hq2B hbuf2Len hdmF2 hEqF2 hlkF2
  simp only [show decide ((1 : Nat) = 2) = false from rfl, Bool.false_eq_true,
    ↓reduceIte] at hpcF2 hlkF2
  subst hpcF2 hlkF2
  -- 0xa6: ret
  refine reloc_ret_step (off := 0xa6) (sz := 2) hal hfit (by omega) de_dec_ret ?_
  have hspF : dF2.regs.get .sp = d.regs.get .sp :=
    hspF2.trans (hspF1.trans ((RegFile.get_set_of_ne _ (by decide) _).trans hspM))
  have hraF : dF2.regs.get .ra = d.regs.get .ra :=
    hraF2.trans (hraF1.trans ((RegFile.get_set_of_ne _ (by decide) _).trans hraM))
  -- Connect buf2 directly to P256SafeGcdMath.sgUpdateDeP_spec!
  have hdLt : evalWords32 dWords < 2 ^ 256 := evalWords32_lt_pow256 hdLen
  have heLt : evalWords32 eWords < 2 ^ 256 := evalWords32_lt_pow256 heLen
  have hb0Lt : evalWords32 buf0 < 2 ^ 256 := evalWords32_lt_pow256 hbuf0Len
  have hb1Lt : evalWords32 buf1 < 2 ^ 256 := evalWords32_lt_pow256 hbuf1Len
  have hb2Lt : evalWords32 buf2 < 2 ^ 256 := evalWords32_lt_pow256 hbuf2Len
  have hSpec := sgUpdateDeP_spec (u := u.toInt) (v := v.toInt) hdLt heLt huv
  have hed : ∀ (l q s : Int), 0 ≤ l → l < (2 ^ 256 : Int) → l + (2 ^ 256 : Int) * q = s →
      q = s.ediv (2 ^ 256 : Int) ∧ l = s.emod (2 ^ 256 : Int) := fun l q s hl0 hl1 hsum => by
    have hsp : (2 ^ 256 : Int) * s.ediv (2 ^ 256 : Int) + s.emod (2 ^ 256 : Int) = s :=
      Int.mul_ediv_add_emod s (2 ^ 256 : Int)
    have hnn : 0 ≤ s.emod (2 ^ 256 : Int) := Int.emod_nonneg s (by decide : (2 ^ 256 : Int) ≠ 0)
    have hlt : s.emod (2 ^ 256 : Int) < (2 ^ 256 : Int) :=
      Int.emod_lt_of_pos s (by decide : (0 : Int) < 2 ^ 256)
    omega
  obtain ⟨hq0Eq, hl0Eq⟩ := hed _ _ _ (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hb0Lt) hEqM
  obtain ⟨hq1Eq, hl1Eq⟩ := hed _ _ _ (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hb1Lt) hEqF1
  have hBuf2Eq : (evalWords32 buf2 : Int) =
      sgUpdateDe2Fold p256Delta u.toInt v.toInt (evalWords32 dWords) (evalWords32 eWords) := by
    have hSpec' := hSpec
    unfold sgUpdateDe2Fold at hSpec' ⊢
    dsimp only at hSpec' ⊢
    rw [← hq0Eq, ← hl0Eq, ← hq1Eq, ← hl1Eq] at hSpec' ⊢
    omega
  refine .done _ ⟨by rw [hraF], ha0F2, hspF, hraF,
    ⟨buf2, hbuf2Len, hb2Lt, by rw [hBuf2Eq]; exact hSpec.2.2, hdmF2⟩, ?_⟩
  rw [hraF]
  have hLi2Lk : aluBlockLeak subrBase 0x42 [(2, .ADDI .x27 .x0 (.int64 2))] =
      [LeakEvent.fetch (subrBase + 0x42#32) 2] := rfl
  rw [hLi2Lk]
  simp only [sgUpdateDePC2Leak, List.append_assoc]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
