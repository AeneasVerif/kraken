/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Syntax
public import Kraken.RISCV.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.DecodeProofs

/-!
# Baochip-1x BIO PicoRV32 Compressed Instruction (RV32C) Expander Proofs
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.RvcProofs`)

Universal zero-`sorry`, zero-`native_decide`, zero-`bv_decide` (`<= std3`) proofs over all
16-bit compressed halfwords `c : BitVec 16` (`c[1:0] ≠ 3#2`) and arbitrary upper halfword
`hi : BitVec 16` on the live Quartz decoder pipeline (`DecodeProofs.decodePipe2` / `decodePipe3`):

1. **`rvc_expander_agrees_rv32`**: Whenever `Kraken.RISCV.expandRvc .RV32 c = some w32` (all 27
   RV32C integer forms, including `C.EBREAK` and RV32C HINTs), the 2-cycle live decoder output on
   `hi ++ c` agrees with the 2-cycle live decoder output on `w32` across all flow/mem/aluImm/aluReg
   flags, stage-1/2 class flags, `instrTrapLive`, and every operand register and immediate used by
   the instruction.
2. **`rvc_expander_agrees_rv32_pipe3`**: Lifts agreement through the 3rd pipeline tick
   (`decodePipe3`), proving exact equality of ALL 13 `PicoClassFlags` (including derived ALU/load
   class flags).
3. **`rvc_illegal_traps`**: Whenever `c[1:0] ≠ 3#2` and `Kraken.RISCV.rvcLegal c = false`, the
   core decodes `instrTrapLive = 1#1`, `instr_ecall_ebreak = 0#1`, and
   `PicoFastMul.decodeMulKind pcpi_insn = none`, so every illegal 16-bit encoding traps.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.RvcProofs

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.DecodeProofs
open Kraken.RISCV

public section

/-! ## 1. BitVec, Associativity & Compressed-Word Field Helpers -/

private theorem bv1_cases' (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have hlt := b.isLt
  match h : b.toNat with
  | 0 => exact Or.inl (BitVec.eq_of_toNat_eq h)
  | 1 => exact Or.inr (BitVec.eq_of_toNat_eq h)
  | n + 2 => omega

private theorem bv_append_assoc {a b c : Nat} (x : BitVec a) (y : BitVec b) (z : BitVec c) :
    ((x ++ y) ++ z : BitVec (a + b + c)) =
    (x ++ (y ++ z) : BitVec (a + (b + c))).cast (by omega) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases hc : i < c
  · simp only [hc, show i < b + c by omega, ↓reduceIte]
  · by_cases hbc : i < b + c
    · simp only [hc, hbc, show i - c < b by omega, ↓reduceIte]
    · simp only [hc, hbc, show ¬(i - c < b) by omega, show i - c - b = i - (b + c) by omega,
        ↓reduceIte]

private theorem bv_sext_append_zero4 (x : BitVec 6) :
    (x.signExtend 8 ++ 0#4 : BitVec 12) = (x ++ 0#4 : BitVec 10).signExtend 12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h4 : i < 4
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_signExtend, h4, hi,
      show i < 10 by omega, decide_true, Bool.true_and, ↓reduceIte]
  · have h8 : i - 4 < 8 := by omega
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_signExtend, h4, h8, hi,
      decide_true, Bool.true_and, ↓reduceIte]
    by_cases h6 : i - 4 < 6
    · have h10 : i < 10 := by omega
      simp only [h6, h10, ↓reduceIte]
    · have h10 : ¬(i < 10) := by omega
      simp only [h6, h10, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]
      rfl

private theorem bv_sext_idemp {w1 w2 w3 : Nat} (x : BitVec w1)
    (h1 : 0 < w1) (h12 : w1 ≤ w2) (_h23 : w2 ≤ w3) :
    (x.signExtend w2).signExtend w3 = x.signExtend w3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  by_cases hi2 : i < w2
  · simp only [hi2, ↓reduceIte, decide_true, Bool.true_and]
  · have hi1 : ¬(i < w1) := by omega
    simp only [hi2, hi1, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend,
      show w2 - 1 < w2 by omega, decide_true, Bool.true_and]
    by_cases hw : w2 - 1 < w1
    · have heq : w2 - 1 = w1 - 1 := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true hw), heq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]

private theorem bv_sext_extract_hi20 (x : BitVec 11) :
    ((x ++ 0#1 : BitVec 12).signExtend 21).extractLsb' 1 20 = x.signExtend 20 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, hi, decide_true,
    Bool.true_and, show 1 + i < 21 by omega]
  by_cases h11 : i < 11
  · have h12 : 1 + i < 12 := by omega
    simp only [h11, h12, ↓reduceIte, BitVec.getLsbD_append, show ¬(1 + i < 1) by omega,
      show 1 + i - 1 = i by omega]
  · have h12 : ¬(1 + i < 12) := by omega
    simp only [h11, h12, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]
    rfl

private theorem bv_sext12_branch (x : BitVec 8) :
    let cb := x.signExtend 12
    (cb.extractLsb' 11 1 ++ (cb.extractLsb' 10 1 ++ (cb.extractLsb' 4 6 ++
      (cb.extractLsb' 0 4 ++ 0#1)))).signExtend 32 =
    (((x ++ 0#1 : BitVec 9).signExtend 13).extractLsb' 1 12 ++ 0#1).signExtend 32 := by
  intro cb
  have hL : cb.extractLsb' 11 1 ++ (cb.extractLsb' 10 1 ++ (cb.extractLsb' 4 6 ++
      (cb.extractLsb' 0 4 ++ 0#1))) = cb ++ 0#1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hc : i = 0 ∨ (1 ≤ i ∧ i < 5) ∨ (5 ≤ i ∧ i < 11) ∨ i = 11 ∨ i = 12 := by omega
    rcases hc with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl
    · simp only [BitVec.getLsbD_append]; rfl
    · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
        show ¬(i < 1) by omega, show i < 5 by omega, show i < 11 by omega, show i < 12 by omega,
        show i - 1 < 4 by omega, ↓reduceIte, decide_true, Bool.true_and, Nat.zero_add]
    · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
        show ¬(i < 1) by omega, show ¬(i < 5) by omega, show i < 11 by omega, show i < 12 by omega,
        show i - 5 < 6 by omega, ↓reduceIte, decide_true, Bool.true_and,
        show 4 + (i - 5) = i - 1 by omega]
    · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; rfl
    · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; rfl
  have hR : ((x ++ 0#1 : BitVec 9).signExtend 13).extractLsb' 1 12 = cb := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [cb, BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, hi, decide_true,
      Bool.true_and, show 1 + i < 13 by omega]
    by_cases h8 : i < 8
    · have h9 : 1 + i < 9 := by omega
      simp only [h8, h9, ↓reduceIte, BitVec.getLsbD_append, show ¬(1 + i < 1) by omega,
        show 1 + i - 1 = i by omega]
    · have h9 : ¬(1 + i < 9) := by omega
      simp only [h8, h9, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]
      rfl
  rw [hL, hR]

private theorem bv_split_12 (x : BitVec 12) :
    x.extractLsb' 5 7 ++ x.extractLsb' 0 5 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h5 : i < 5
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h5, ↓reduceIte,
      decide_true, Bool.true_and, Nat.zero_add]
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h5, ↓reduceIte,
      show i - 5 < 7 by omega, decide_true, Bool.true_and, show 5 + (i - 5) = i by omega]

private theorem bv1_and_eq (a b : BitVec 1) :
    (a &&& b) = BitVec.ofBool ((a != 0#1) && (b != 0#1)) := by
  rcases bv1_cases' a with rfl | rfl <;> rcases bv1_cases' b with rfl | rfl <;> rfl

private theorem bv1_or_eq (a b : BitVec 1) :
    (a ||| b) = BitVec.ofBool ((a != 0#1) || (b != 0#1)) := by
  rcases bv1_cases' a with rfl | rfl <;> rcases bv1_cases' b with rfl | rfl <;> rfl

private theorem bv1_not_eq (a : BitVec 1) :
    BitVec.ofBool (a == 0#1) = BitVec.ofBool (!(a != 0#1)) := by
  rcases bv1_cases' a with rfl | rfl <;> rfl

-- Right-associated immediate bit-layout equivalence lemmas.
private theorem bv_addi16_eq (c : BitVec 16) :
    (c.extractLsb' 12 1 ++ (c.extractLsb' 3 2 ++ (c.extractLsb' 5 1 ++
      (c.extractLsb' 2 1 ++ c.extractLsb' 6 1)))).signExtend 8 ++ 0#4 =
    (c.extractLsb' 12 1 ++ (c.extractLsb' 3 2 ++ (c.extractLsb' 5 1 ++
      (c.extractLsb' 2 1 ++ (c.extractLsb' 6 1 ++ 0#4))))).signExtend 12 := by
  rw [bv_sext_append_zero4]; congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_append] <;> rfl

private theorem bv_j11_eq (c : BitVec 16) :
    ((c.extractLsb' 12 1 ++ (c.extractLsb' 8 1 ++ (c.extractLsb' 9 2 ++ (c.extractLsb' 6 1 ++
      (c.extractLsb' 7 1 ++ (c.extractLsb' 2 1 ++ (c.extractLsb' 11 1 ++
      c.extractLsb' 3 3)))))) : BitVec 11) ++ 0#1 : BitVec 12) =
    c.extractLsb' 12 1 ++ (c.extractLsb' 8 1 ++ (c.extractLsb' 9 2 ++ (c.extractLsb' 6 1 ++
      (c.extractLsb' 7 1 ++ (c.extractLsb' 2 1 ++ (c.extractLsb' 11 1 ++
      (c.extractLsb' 3 3 ++ 0#1))))))) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_append] <;> rfl

private theorem bv_b8_eq (c : BitVec 16) :
    ((c.extractLsb' 12 1 ++ (c.extractLsb' 5 2 ++ (c.extractLsb' 2 1 ++
      (c.extractLsb' 10 2 ++ c.extractLsb' 3 2))) : BitVec 8) ++ 0#1 : BitVec 9) =
    c.extractLsb' 12 1 ++ (c.extractLsb' 5 2 ++ (c.extractLsb' 2 1 ++
      (c.extractLsb' 10 2 ++ (c.extractLsb' 3 2 ++ 0#1)))) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_append] <;> rfl

private theorem c_b12_bne (c : BitVec 16) :
    (c.extractLsb' 12 1 != 0#1) = c.getLsbD 12 := by
  rcases bv1_cases' (c.extractLsb' 12 1) with h | h
  · have hb : c.getLsbD 12 = false := by
      have := congrArg (fun x => x.getLsbD 0) h
      simp only [BitVec.getLsbD_extractLsb', show 0 < 1 by omega, decide_true,
        Bool.true_and, Nat.add_zero] at this
      exact this
    rw [h, hb]; rfl
  · have hb : c.getLsbD 12 = true := by
      have := congrArg (fun x => x.getLsbD 0) h
      simp only [BitVec.getLsbD_extractLsb', show 0 < 1 by omega, decide_true,
        Bool.true_and, Nat.add_zero] at this
      exact this
    rw [h, hb]; rfl

private theorem c_immNz_eq (c : BitVec 16) :
    ((c.extractLsb' 12 1 ++ c.extractLsb' 2 5) != 0#6) =
    (c.getLsbD 12 || (c.extractLsb' 2 5 != 0#5)) := by
  rw [← c_b12_bne c]
  rcases bv1_cases' (c.extractLsb' 12 1) with h | h
  · rw [h]
    by_cases h2 : c.extractLsb' 2 5 = 0#5
    · rw [h2]; rfl
    · have h6 : (0#1 ++ c.extractLsb' 2 5 : BitVec 6) ≠ 0#6 := by
        intro heq; apply h2
        have := congrArg (BitVec.extractLsb' 0 5) heq
        rw [DecodeProofs.bv_extract_append_lo _ _ (by decide), bv_extract_self] at this
        exact this
      have h6t : ((0#1 ++ c.extractLsb' 2 5 : BitVec 6) != 0#6) = true := bne_iff_ne.mpr h6
      have h2t : (c.extractLsb' 2 5 != 0#5) = true := bne_iff_ne.mpr h2
      rw [h6t, h2t]; rfl
  · rw [h]
    have h6 : (1#1 ++ c.extractLsb' 2 5 : BitVec 6) ≠ 0#6 := by
      intro heq
      have := congrArg (BitVec.extractLsb' 5 1) heq
      rw [DecodeProofs.bv_extract_append_hi _ _ (by decide), show 5 - 5 = 0 by rfl,
        bv_extract_self] at this
      exact absurd this (by decide)
    have h6t : ((1#1 ++ c.extractLsb' 2 5 : BitVec 6) != 0#6) = true := bne_iff_ne.mpr h6
    rw [h6t]; rfl

private theorem lo2_ne_op (w : BitVec 32) (h : w.extractLsb' 0 2 ≠ 3#2) :
    (w.extractLsb' 0 7 == 0x73#7) = false ∧
    (w.extractLsb' 0 7 == 0x0f#7) = false ∧
    (w.extractLsb' 0 7 == 0x33#7) = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [beq_eq_false_iff_ne]; intro heq; apply h
    have := bv_extract_extract w (s1 := 0) (len1 := 7) (s2 := 0) (len2 := 2) (by decide)
    rw [heq] at this; exact this.symm
  · rw [beq_eq_false_iff_ne]; intro heq; apply h
    have := bv_extract_extract w (s1 := 0) (len1 := 7) (s2 := 0) (len2 := 2) (by decide)
    rw [heq] at this; exact this.symm
  · rw [beq_eq_false_iff_ne]; intro heq; apply h
    have := bv_extract_extract w (s1 := 0) (len1 := 7) (s2 := 0) (len2 := 2) (by decide)
    rw [heq] at this; exact this.symm

private theorem lo2_ne_op_of_eq {w : BitVec 32} {q : BitVec 2}
    (h : w.extractLsb' 0 2 = q) (hne : q ≠ 3#2) :
    (w.extractLsb' 0 7 == 0x73#7) = false ∧
    (w.extractLsb' 0 7 == 0x0f#7) = false ∧
    (w.extractLsb' 0 7 == 0x33#7) = false :=
  lo2_ne_op w (by rw [h]; exact hne)

private theorem mul_none_of_lo2_ne3 (w : BitVec 32) (h : w.extractLsb' 0 2 ≠ 3#2) :
    PicoFastMul.decodeMulKind w = none := by
  have h33 := (lo2_ne_op w h).2.2
  unfold PicoFastMul.decodeMulKind PicoFastMul.isPcpiMulOpcode
  simp only [h33, Bool.false_and]; rfl

private theorem lo16_ne_9002_of_lo2 (w : BitVec 32) (h : w.extractLsb' 0 2 ≠ 2#2) :
    (w.extractLsb' 0 16 == 0x9002#16) = false := by
  rw [beq_eq_false_iff_ne]; intro heq; apply h
  have := bv_extract_extract w (s1 := 0) (len1 := 16) (s2 := 0) (len2 := 2) (by decide)
  rw [heq] at this; exact this.symm

private theorem lo16_ne_9002_of_lo2_eq {w : BitVec 32} {q : BitVec 2}
    (h : w.extractLsb' 0 2 = q) (hne : q ≠ 2#2) :
    (w.extractLsb' 0 16 == 0x9002#16) = false :=
  lo16_ne_9002_of_lo2 w (by rw [h]; exact hne)

private theorem lo16_ne_9002_of_f3 (w : BitVec 32) (h : w.extractLsb' 12 3 ≠ 1#3) :
    (w.extractLsb' 0 16 == 0x9002#16) = false := by
  rw [beq_eq_false_iff_ne]; intro heq; apply h
  have := bv_extract_extract w (s1 := 0) (len1 := 16) (s2 := 12) (len2 := 3) (by decide)
  rw [heq] at this; exact this.symm

private theorem lo16_ne_9002_of_f3_eq {w : BitVec 32} {f : BitVec 3}
    (h : w.extractLsb' 12 3 = f) (hne : f ≠ 1#3) :
    (w.extractLsb' 0 16 == 0x9002#16) = false :=
  lo16_ne_9002_of_f3 w (by rw [h]; exact hne)

private theorem lo16_ne_9002_of_cF3 (w : BitVec 32) (h : w.extractLsb' 13 3 ≠ 4#3) :
    (w.extractLsb' 0 16 == 0x9002#16) = false := by
  rw [beq_eq_false_iff_ne]; intro heq; apply h
  have := bv_extract_extract w (s1 := 0) (len1 := 16) (s2 := 13) (len2 := 3) (by decide)
  rw [heq] at this; exact this.symm

private theorem lo16_ne_9002_of_bit15 (w : BitVec 32) (h : w.extractLsb' 15 1 = 0#1) :
    (w.extractLsb' 0 16 == 0x9002#16) = false := by
  rw [beq_eq_false_iff_ne]; intro heq
  have := bv_extract_extract w (s1 := 0) (len1 := 16) (s2 := 15) (len2 := 1) (by decide)
  rw [heq, h] at this; exact absurd this (by decide)

-- Right-associated field extractors for the 5 expanded `mem_rdata_q` word shapes.
private theorem mq_i_fields (imm12 : BitVec 12) (mid : BitVec 5) (f3 : BitVec 3)
    (lo12 : BitVec 12) :
    let m : BitVec 32 := imm12 ++ (mid ++ (f3 ++ lo12))
    m.extractLsb' 0 2 = lo12.extractLsb' 0 2 ∧
    m.extractLsb' 12 3 = f3 ∧
    m.extractLsb' 20 12 = imm12 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [DecodeProofs.bv_extract_append_lo _ _ (by decide),
      DecodeProofs.bv_extract_append_lo _ _ (by decide),
      DecodeProofs.bv_extract_append_lo _ _ (by decide)]
  · rw [DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_hi _ _ (by decide), show 12 - 12 = 0 by rfl, bv_extract_self]
  · rw [DecodeProofs.bv_extract_append_hi _ _ (by decide), show 20 - 20 = 0 by rfl, bv_extract_self]

private theorem mq_r_fields (f7 : BitVec 7) (mid : BitVec 10) (f3 : BitVec 3) (lo12 : BitVec 12) :
    let m : BitVec 32 := f7 ++ (mid ++ (f3 ++ lo12))
    m.extractLsb' 0 2 = lo12.extractLsb' 0 2 ∧
    m.extractLsb' 12 3 = f3 ∧
    m.extractLsb' 15 1 = mid.extractLsb' 0 1 ∧
    m.extractLsb' 25 7 = f7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [DecodeProofs.bv_extract_append_lo _ _ (by decide),
      DecodeProofs.bv_extract_append_lo _ _ (by decide),
      DecodeProofs.bv_extract_append_lo _ _ (by decide)]
  · rw [DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_hi _ _ (by decide), show 12 - 12 = 0 by rfl, bv_extract_self]
  · rw [DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_hi _ _ (by decide), show 15 - 15 = 0 by rfl]
  · rw [DecodeProofs.bv_extract_append_hi _ _ (by decide), show 25 - 25 = 0 by rfl, bv_extract_self]

private theorem mq_u_fields (imm20 : BitVec 20) (lo12 : BitVec 12) :
    let m : BitVec 32 := imm20 ++ lo12
    m.extractLsb' 0 2 = lo12.extractLsb' 0 2 ∧
    m.extractLsb' 12 20 = imm20 := by
  refine ⟨?_, ?_⟩
  · rw [DecodeProofs.bv_extract_append_lo _ _ (by decide)]
  · rw [DecodeProofs.bv_extract_append_hi _ _ (by decide), show 12 - 12 = 0 by rfl, bv_extract_self]

private theorem mq_s_fields (hi7 : BitVec 7) (mid : BitVec 10) (f3 : BitVec 3)
    (lo5 : BitVec 5) (lo7 : BitVec 7) :
    let m : BitVec 32 := hi7 ++ (mid ++ (f3 ++ (lo5 ++ lo7)))
    m.extractLsb' 0 2 = lo7.extractLsb' 0 2 ∧
    m.extractLsb' 7 5 = lo5 ∧
    m.extractLsb' 12 3 = f3 ∧
    m.extractLsb' 25 7 = hi7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [DecodeProofs.bv_extract_append_lo _ _ (by decide),
      DecodeProofs.bv_extract_append_lo _ _ (by decide),
      DecodeProofs.bv_extract_append_lo _ _ (by decide),
      DecodeProofs.bv_extract_append_lo _ _ (by decide)]
  · rw [DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_hi _ _ (by decide), show 7 - 7 = 0 by rfl, bv_extract_self]
  · rw [DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_hi _ _ (by decide), show 12 - 12 = 0 by rfl, bv_extract_self]
  · rw [DecodeProofs.bv_extract_append_hi _ _ (by decide), show 25 - 25 = 0 by rfl, bv_extract_self]

private theorem mq_br_fields (b11 : BitVec 1) (b94 : BitVec 6) (mid : BitVec 10) (f3 : BitVec 3)
    (b30 : BitVec 4) (b10 : BitVec 1) (lo7 : BitVec 7) :
    let m : BitVec 32 := b11 ++ (b94 ++ (mid ++ (f3 ++ (b30 ++ (b10 ++ lo7)))))
    m.extractLsb' 0 2 = lo7.extractLsb' 0 2 ∧
    m.extractLsb' 7 1 = b10 ∧
    m.extractLsb' 8 4 = b30 ∧
    m.extractLsb' 12 3 = f3 ∧
    m.extractLsb' 25 6 = b94 ∧
    m.extractLsb' 31 1 = b11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [DecodeProofs.bv_extract_append_lo _ _ (by decide),
      DecodeProofs.bv_extract_append_lo _ _ (by decide),
      DecodeProofs.bv_extract_append_lo _ _ (by decide),
      DecodeProofs.bv_extract_append_lo _ _ (by decide),
      DecodeProofs.bv_extract_append_lo _ _ (by decide),
      DecodeProofs.bv_extract_append_lo _ _ (by decide)]
  · rw [DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_hi _ _ (by decide), show 7 - 7 = 0 by rfl, bv_extract_self]
  · rw [DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_hi _ _ (by decide), show 8 - 8 = 0 by rfl, bv_extract_self]
  · rw [DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_hi _ _ (by decide), show 12 - 12 = 0 by rfl, bv_extract_self]
  · rw [DecodeProofs.bv_extract_append_lo_le _ _ (by decide),
      DecodeProofs.bv_extract_append_hi _ _ (by decide), show 25 - 25 = 0 by rfl, bv_extract_self]
  · rw [DecodeProofs.bv_extract_append_hi _ _ (by decide), show 31 - 31 = 0 by rfl, bv_extract_self]

/-! ## 2. RV32C ↔ RV32I Agreement Predicate & 3-Cycle Lift -/

/-- Exact decoder agreement between a compressed halfword decode `decC` and its canonical
32-bit expansion decode `dec32` after `decodePipe2`. -/
@[expose] def RvcDecAgrees (decC dec32 : PicoDecState) : Prop :=
  decC.compressed_instr = 1#1 ∧
  dec32.compressed_instr = 0#1 ∧
  decC.flow = dec32.flow ∧
  decC.mem = dec32.mem ∧
  decC.aluImm = dec32.aluImm ∧
  decC.aluReg = dec32.aluReg ∧
  decC.cls.is_lui_auipc_jal = dec32.cls.is_lui_auipc_jal ∧
  decC.cls.is_lb_lh_lw_lbu_lhu = dec32.cls.is_lb_lh_lw_lbu_lhu ∧
  decC.cls.is_slli_srli_srai = dec32.cls.is_slli_srli_srai ∧
  decC.cls.is_jalr_addi_slti_sltiu_xori_ori_andi =
    dec32.cls.is_jalr_addi_slti_sltiu_xori_ori_andi ∧
  decC.cls.is_sb_sh_sw = dec32.cls.is_sb_sh_sw ∧
  decC.cls.is_beq_bne_blt_bge_bltu_bgeu = dec32.cls.is_beq_bne_blt_bge_bltu_bgeu ∧
  decC.cls.is_alu_reg_imm = dec32.cls.is_alu_reg_imm ∧
  decC.cls.is_alu_reg_reg = dec32.cls.is_alu_reg_reg ∧
  instrTrapLive decC = instrTrapLive dec32 ∧
  ((dec32.cls.is_sb_sh_sw = 0#1 ∧ dec32.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1 ∧
    instrTrapLive dec32 = 0#1) → decC.decoded_rd = dec32.decoded_rd) ∧
  ((dec32.cls.is_lui_auipc_jal = 0#1 ∧ instrTrapLive dec32 = 0#1) →
    decC.decoded_rs1 = dec32.decoded_rs1) ∧
  ((dec32.cls.is_sb_sh_sw = 1#1 ∨ dec32.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 ∨
    dec32.cls.is_alu_reg_reg = 1#1 ∨ dec32.cls.is_slli_srli_srai = 1#1) →
    decC.decoded_rs2 = dec32.decoded_rs2) ∧
  ((dec32.cls.is_lui_auipc_jal = 1#1 ∨ dec32.cls.is_lb_lh_lw_lbu_lhu = 1#1 ∨
    dec32.cls.is_sb_sh_sw = 1#1 ∨ dec32.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 ∨
    dec32.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1) →
    decC.decoded_imm = dec32.decoded_imm) ∧
  (dec32.flow.instr_jal = 1#1 → decC.decoded_imm_j_hi = dec32.decoded_imm_j_hi)

/-- Helper: any 2-cycle `RvcDecAgrees` lifts to ALL 13 `PicoClassFlags` on `decodePipe3`. -/
theorem rvcDecAgrees_pipe3 (dec0 : PicoDecState) (pcpi0 curMq wC w32 : BitVec 32)
    (h : RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq wC).dec
                      (decodePipe2 dec0 pcpi0 curMq w32).dec) :
    let d3C := (decodePipe3 dec0 pcpi0 curMq wC).dec
    let d3I := (decodePipe3 dec0 pcpi0 curMq w32).dec
    RvcDecAgrees d3C d3I ∧ d3C.cls = d3I.cls := by
  intro d3C d3I
  have h2C := decodePipe2_eq dec0 pcpi0 curMq wC
  have h2I := decodePipe2_eq dec0 pcpi0 curMq w32
  dsimp only at h2C h2I
  have htC : (decodePipe2 dec0 pcpi0 curMq wC).dec.decoder_trigger = 0#1 := h2C.2.2.2.2.2.2.1
  have htI : (decodePipe2 dec0 pcpi0 curMq w32).dec.decoder_trigger = 0#1 := h2I.2.2.2.2.2.2.1
  have hd3C : d3C = (stepDecodeLive {
      resetn := 1#1, dec := (decodePipe2 dec0 pcpi0 curMq wC).dec,
      pcpi_insn := (decodePipe2 dec0 pcpi0 curMq wC).pcpi_insn,
      mem_rdata_q := (decodePipe2 dec0 pcpi0 curMq wC).pcpi_insn,
      mem_rdata_latched := wC,
      mem_do_rinst_done := 0#1, next_decoder_trigger := 0#1, next_decoder_pseudo := 0#1 }).dec :=
    rfl
  have hd3I : d3I = (stepDecodeLive {
      resetn := 1#1, dec := (decodePipe2 dec0 pcpi0 curMq w32).dec,
      pcpi_insn := (decodePipe2 dec0 pcpi0 curMq w32).pcpi_insn,
      mem_rdata_q := (decodePipe2 dec0 pcpi0 curMq w32).pcpi_insn,
      mem_rdata_latched := w32,
      mem_do_rinst_done := 0#1, next_decoder_trigger := 0#1, next_decoder_pseudo := 0#1 }).dec :=
    rfl
  rw [stepDecodeLive_eq] at hd3C hd3I
  dsimp only at hd3C hd3I
  rw [htC] at hd3C; rw [htI] at hd3I
  simp only [show (0#1 != 0#1) = false from rfl,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hd3C hd3I
  generalize hD2C : (decodePipe2 dec0 pcpi0 curMq wC).dec = d2C at h hd3C h2C
  generalize hD2I : (decodePipe2 dec0 pcpi0 curMq w32).dec = d2I at h hd3I h2I
  rcases h with ⟨hCmpC, hCmpI, hFl, hMem, hAi, hAr, hLaj, hLd, hSh, hJai, hSt, hBr,
    hCAi, hCAr, hTrap, hRd, hRs1, hRs2, hImm, hImmJ⟩
  have hCls : d3C.cls = d3I.cls := by
    rw [hd3C, hd3I]; dsimp only
    rw [hFl, hMem, hAi, hAr, hLd, hSh, hJai, hSt, hBr, hCAi, hCAr]
  refine ⟨?_, hCls⟩
  refine ⟨by rw [hd3C]; exact hCmpC, by rw [hd3I]; exact hCmpI,
    by rw [hd3C, hd3I]; exact hFl, by rw [hd3C, hd3I]; exact hMem,
    by rw [hd3C, hd3I]; exact hAi, by rw [hd3C, hd3I]; exact hAr,
    by rw [hCls], by rw [hCls], by rw [hCls], by rw [hCls],
    by rw [hCls], by rw [hCls], by rw [hCls], by rw [hCls],
    by rw [instrTrapLive_eq, instrTrapLive_eq, hd3C, hd3I]; dsimp only; rw [hFl, hMem, hAi, hAr],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨h1, h2, h3⟩; rw [hd3C, hd3I] at *; dsimp only at *
    exact hRd ⟨h1, h2, by rw [instrTrapLive_eq] at h3 ⊢; exact h3⟩
  · intro ⟨h1, h2⟩; rw [hd3C, hd3I] at *; dsimp only at *
    have h1' : d2I.cls.is_lui_auipc_jal = 0#1 := by
      have := h2I.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hFlI := h2I.2.2.2.2.2.2.2.2.2.1
      rw [hFlI] at h1; dsimp only at h1; rw [this]; exact h1
    exact hRs1 ⟨h1', by rw [instrTrapLive_eq] at h2 ⊢; exact h2⟩
  · intro ho; rw [hd3C, hd3I] at *; dsimp only at *; exact hRs2 ho
  · intro ho; rw [hd3C, hd3I] at *; dsimp only at *
    apply hImm
    rcases ho with h1 | h2 | h3 | h4 | h5
    · left
      have := h2I.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hFlI := h2I.2.2.2.2.2.2.2.2.2.1
      rw [hFlI] at h1; dsimp only at h1; rw [this]; exact h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  · intro hj; rw [hd3C, hd3I] at *; dsimp only at *; exact hImmJ hj

/-! ## 3. Exact Quadrant Evaluators for `expandRvcMemLive` & `decodeStage1Live` -/

private theorem hi_c_ext (hi c : BitVec 16) (s len : Nat) (h : s + len ≤ 16 := by decide) :
    (hi ++ c).extractLsb' s len = c.extractLsb' s len :=
  DecodeProofs.bv_extract_append_lo_le hi c h

private theorem expandRvc_q0 (curMq : BitVec 32) (hi c : BitVec 16)
    (hq : c.extractLsb' 0 2 = 0#2) :
    let base : BitVec 32 := hi ++ c
    let f3 := c.extractLsb' 13 3
    let addi4Imm := 0#2 ++ (c.extractLsb' 7 4 ++ (c.extractLsb' 11 2 ++
      (c.extractLsb' 5 1 ++ (c.extractLsb' 6 1 ++ 0#2))))
    let lswImm := 0#5 ++ (c.extractLsb' 5 1 ++ (c.extractLsb' 10 3 ++ (c.extractLsb' 6 1 ++ 0#2)))
    expandRvcMemLive curMq base 1#1 1#1 1#1 =
      if f3 == 0#3 then addi4Imm ++ (base.extractLsb' 15 5 ++ (0#3 ++ base.extractLsb' 0 12))
      else if f3 == 2#3 then lswImm ++ (base.extractLsb' 15 5 ++ (2#3 ++ base.extractLsb' 0 12))
      else if f3 == 6#3 then
        lswImm.extractLsb' 5 7 ++ (base.extractLsb' 15 10 ++ (2#3 ++
          (lswImm.extractLsb' 0 5 ++ base.extractLsb' 0 7)))
      else base := by
  unfold expandRvcMemLive evalQFns Decode.expandRvcMemFn Decode.expandRvcMem
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, ExpandRvcMemIn.toQ]
  simp only [hi_c_ext hi c 0 2, hi_c_ext hi c 13 3, hi_c_ext hi c 7 4, hi_c_ext hi c 11 2,
    hi_c_ext hi c 5 1, hi_c_ext hi c 6 1, hi_c_ext hi c 10 3, hq,
    bv1_and_eq, bv1_or_eq, bv1_not_eq, bv1_ofBool_bne_zero]
  rfl

private theorem expandRvc_q1 (curMq : BitVec 32) (hi c : BitVec 16)
    (hq : c.extractLsb' 0 2 = 1#2) :
    let base : BitVec 32 := hi ++ c
    let f3 := c.extractLsb' 13 3
    let ciImm := (c.extractLsb' 12 1 ++ c.extractLsb' 2 5).signExtend 12
    let addi16Imm := (c.extractLsb' 12 1 ++ (c.extractLsb' 3 2 ++ (c.extractLsb' 5 1 ++
      (c.extractLsb' 2 1 ++ (c.extractLsb' 6 1 ++ 0#4))))).signExtend 12
    let cluiImm := (c.extractLsb' 12 1 ++ c.extractLsb' 2 5).signExtend 20
    let cbImm12 := (c.extractLsb' 12 1 ++ (c.extractLsb' 5 2 ++ (c.extractLsb' 2 1 ++
      (c.extractLsb' 10 2 ++ c.extractLsb' 3 2)))).signExtend 12
    let q1AluF3 :=
      if c.extractLsb' 5 2 == 0#2 then 0#3
      else if c.extractLsb' 5 2 == 1#2 then 4#3
      else if c.extractLsb' 5 2 == 2#2 then 6#3 else 7#3
    let q1AluF7 := if c.extractLsb' 5 2 == 0#2 then 0x20#7 else 0#7
    let q1F34 :=
      if c.extractLsb' 10 2 == 0#2 then
        0#7 ++ (base.extractLsb' 15 10 ++ (5#3 ++ base.extractLsb' 0 12))
      else if c.extractLsb' 10 2 == 1#2 then
        0x20#7 ++ (base.extractLsb' 15 10 ++ (5#3 ++ base.extractLsb' 0 12))
      else if c.extractLsb' 10 2 == 2#2 then
        ciImm ++ (base.extractLsb' 15 5 ++ (7#3 ++ base.extractLsb' 0 12))
      else if c.extractLsb' 10 3 == 3#3 then
        q1AluF7 ++ (base.extractLsb' 15 10 ++ (q1AluF3 ++ base.extractLsb' 0 12))
      else base
    let q1BrF3 := if f3 == 6#3 then 0#3 else 1#3
    let q1Br :=
      cbImm12.extractLsb' 11 1 ++ (cbImm12.extractLsb' 4 6 ++ (base.extractLsb' 15 10 ++
      (q1BrF3 ++ (cbImm12.extractLsb' 0 4 ++ (cbImm12.extractLsb' 10 1 ++
        base.extractLsb' 0 7)))))
    expandRvcMemLive curMq base 1#1 1#1 1#1 =
      if (f3 == 0#3) || (f3 == 2#3) then
        ciImm ++ (base.extractLsb' 15 5 ++ (0#3 ++ base.extractLsb' 0 12))
      else if f3 == 3#3 then
        if c.extractLsb' 7 5 == 2#5 then
          addi16Imm ++ (base.extractLsb' 15 5 ++ (0#3 ++ base.extractLsb' 0 12))
        else cluiImm ++ base.extractLsb' 0 12
      else if f3 == 4#3 then q1F34
      else if (f3 == 6#3) || (f3 == 7#3) then q1Br
      else base := by
  unfold expandRvcMemLive evalQFns Decode.expandRvcMemFn Decode.expandRvcMem
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, ExpandRvcMemIn.toQ]
  simp only [hi_c_ext hi c 0 2, hi_c_ext hi c 13 3, hi_c_ext hi c 12 1, hi_c_ext hi c 2 5,
    hi_c_ext hi c 3 2, hi_c_ext hi c 5 1, hi_c_ext hi c 2 1, hi_c_ext hi c 6 1,
    hi_c_ext hi c 5 2, hi_c_ext hi c 10 2, hi_c_ext hi c 10 3, hi_c_ext hi c 7 5, hq,
    bv1_and_eq, bv1_or_eq, bv1_not_eq, bv1_ofBool_bne_zero]
  rfl

private theorem expandRvc_q2 (curMq : BitVec 32) (hi c : BitVec 16)
    (hq : c.extractLsb' 0 2 = 2#2) :
    let base : BitVec 32 := hi ++ c
    let f3 := c.extractLsb' 13 3
    let m12 := c.extractLsb' 12 1 != 0#1
    let rdZ := c.extractLsb' 7 5 == 0#5
    let rs2Z := c.extractLsb' 2 5 == 0#5
    let lwspImm := 0#4 ++ (c.extractLsb' 2 2 ++ (c.extractLsb' 12 1 ++
      (c.extractLsb' 4 3 ++ 0#2)))
    let swspImm := 0#4 ++ (c.extractLsb' 7 2 ++ (c.extractLsb' 9 4 ++ 0#2))
    let q2F34 :=
      if !m12 && rs2Z then 0#12 ++ (base.extractLsb' 15 5 ++ (0#3 ++ base.extractLsb' 0 12))
      else if !m12 && !rs2Z then 0#7 ++ (base.extractLsb' 15 10 ++ (0#3 ++ base.extractLsb' 0 12))
      else if m12 && !rdZ && rs2Z then
        0#12 ++ (base.extractLsb' 15 5 ++ (0#3 ++ base.extractLsb' 0 12))
      else if m12 && !rs2Z then 0#7 ++ (base.extractLsb' 15 10 ++ (0#3 ++ base.extractLsb' 0 12))
      else base
    expandRvcMemLive curMq base 1#1 1#1 1#1 =
      if f3 == 0#3 then 0#7 ++ (base.extractLsb' 15 10 ++ (1#3 ++ base.extractLsb' 0 12))
      else if f3 == 2#3 then lwspImm ++ (base.extractLsb' 15 5 ++ (2#3 ++ base.extractLsb' 0 12))
      else if f3 == 4#3 then q2F34
      else if f3 == 6#3 then
        swspImm.extractLsb' 5 7 ++ (base.extractLsb' 15 10 ++ (2#3 ++
          (swspImm.extractLsb' 0 5 ++ base.extractLsb' 0 7)))
      else base := by
  unfold expandRvcMemLive evalQFns Decode.expandRvcMemFn Decode.expandRvcMem
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, ExpandRvcMemIn.toQ]
  simp only [hi_c_ext hi c 0 2, hi_c_ext hi c 13 3, hi_c_ext hi c 12 1, hi_c_ext hi c 7 5,
    hi_c_ext hi c 2 5, hi_c_ext hi c 2 2, hi_c_ext hi c 4 3, hi_c_ext hi c 7 2,
    hi_c_ext hi c 9 4, hq,
    bv1_and_eq, bv1_or_eq, bv1_not_eq, bv1_ofBool_bne_zero, Bool.and_assoc]
  rfl

private theorem stage1_q0 (hi c : BitVec 16) (hq : c.extractLsb' 0 2 = 0#2) :
    let f3 := c.extractLsb' 13 3
    let r1p := 1#2 ++ c.extractLsb' 7 3
    let r2p := 1#2 ++ c.extractLsb' 2 3
    let cAddi4 := f3 == 0#3
    let cLw := f3 == 2#3
    let cSw := f3 == 6#3
    decodeStage1Live (hi ++ c) =
      { instr_lui := 0#1, instr_auipc := 0#1, instr_jal := 0#1, instr_jalr := 0#1
        is_beq_bne_blt_bge_bltu_bgeu := 0#1
        is_lb_lh_lw_lbu_lhu := BitVec.ofBool cLw
        is_sb_sh_sw := BitVec.ofBool cSw
        is_alu_reg_imm := BitVec.ofBool (cAddi4 && (c.extractLsb' 5 8 != 0#8))
        is_alu_reg_reg := 0#1
        decoded_imm_j_hi :=
          (c.extractLsb' 12 1 ++ (c.extractLsb' 8 1 ++ (c.extractLsb' 9 2 ++
           (c.extractLsb' 6 1 ++ (c.extractLsb' 7 1 ++ (c.extractLsb' 2 1 ++
           (c.extractLsb' 11 1 ++ c.extractLsb' 3 3))))))).signExtend 31
        decoded_rd := if cAddi4 || cLw then r2p else 0#5
        decoded_rs1 := if cAddi4 then 2#5 else if cLw || cSw then r1p else 0#5
        decoded_rs2 := if cSw then r2p else 0#5
        compressed_instr := 1#1 } := by
  unfold decodeStage1Live evalQFns Decode.decodeStage1Fn Decode.decodeStage1
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, QPath.upd, QType.structUpdAt, QType.default, QType.defaultStruct,
    DecodeStage1Out.qtype, DecodeStage1Out.ofQ]
  simp only [hi_c_ext hi c 0 2, hi_c_ext hi c 13 3, hi_c_ext hi c 12 1, hi_c_ext hi c 11 1,
    hi_c_ext hi c 7 5, hi_c_ext hi c 2 5, hi_c_ext hi c 7 3, hi_c_ext hi c 2 3,
    hi_c_ext hi c 8 1, hi_c_ext hi c 9 2, hi_c_ext hi c 6 1, hi_c_ext hi c 7 1,
    hi_c_ext hi c 2 1, hi_c_ext hi c 3 3, hi_c_ext hi c 10 2, hi_c_ext hi c 10 3,
    hi_c_ext hi c 5 8, hq,
    show (0#2 == 0#2) = true from rfl, show (0#2 == 1#2) = false from rfl,
    show (0#2 == 2#2) = false from rfl, show (0#2 == 3#2) = false from rfl,
    show (QExpr.bfalse : QExpr QType.interp QType.interpFn .bool).interp = 0#1 from rfl,
    bv1_and_eq, bv1_or_eq, bv1_not_eq, bv1_ofBool_bne_zero,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    Bool.false_and, Bool.true_and, Bool.or_false]
  rfl

private theorem stage1_q1 (hi c : BitVec 16) (hq : c.extractLsb' 0 2 = 1#2) :
    let f3 := c.extractLsb' 13 3
    let b12 := c.extractLsb' 12 1 != 0#1
    let rd5 := c.extractLsb' 7 5
    let rs2_5 := c.extractLsb' 2 5
    let r1p := 1#2 ++ c.extractLsb' 7 3
    let r2p := 1#2 ++ c.extractLsb' 2 3
    let cAddi := f3 == 0#3
    let cJal := f3 == 1#3
    let cLi := f3 == 2#3
    let cImmNz := b12 || (rs2_5 != 0#5)
    let cAddi16 := (f3 == 3#3) && cImmNz && (rd5 == 2#5)
    let cLui := (f3 == 3#3) && cImmNz && (rd5 != 2#5)
    let cSr := (f3 == 4#3) && !(c.extractLsb' 11 1 != 0#1) && !b12
    let cAndi := (f3 == 4#3) && (c.extractLsb' 10 2 == 2#2)
    let cAluReg := (f3 == 4#3) && (c.extractLsb' 10 3 == 3#3)
    let cJ := f3 == 5#3
    let cBr := (f3 == 6#3) || (f3 == 7#3)
    decodeStage1Live (hi ++ c) =
      { instr_lui := BitVec.ofBool cLui, instr_auipc := 0#1
        instr_jal := BitVec.ofBool (cJal || cJ), instr_jalr := 0#1
        is_beq_bne_blt_bge_bltu_bgeu := BitVec.ofBool cBr
        is_lb_lh_lw_lbu_lhu := 0#1, is_sb_sh_sw := 0#1
        is_alu_reg_imm := BitVec.ofBool (cAddi || cLi || cAddi16 || cSr || cAndi)
        is_alu_reg_reg := BitVec.ofBool cAluReg
        decoded_imm_j_hi :=
          (c.extractLsb' 12 1 ++ (c.extractLsb' 8 1 ++ (c.extractLsb' 9 2 ++
           (c.extractLsb' 6 1 ++ (c.extractLsb' 7 1 ++ (c.extractLsb' 2 1 ++
           (c.extractLsb' 11 1 ++ c.extractLsb' 3 3))))))).signExtend 31
        decoded_rd :=
          if cAddi || cLi || cAddi16 || cLui then rd5
          else if cJal then 1#5
          else if cSr || cAndi || cAluReg then r1p else 0#5
        decoded_rs1 :=
          if cSr || cAndi || cAluReg || cBr then r1p
          else if cAddi || cAddi16 then rd5 else 0#5
        decoded_rs2 := if cAluReg then r2p else if cSr then rs2_5 else 0#5
        compressed_instr := 1#1 } := by
  unfold decodeStage1Live evalQFns Decode.decodeStage1Fn Decode.decodeStage1
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, QPath.upd, QType.structUpdAt, QType.default, QType.defaultStruct,
    DecodeStage1Out.qtype, DecodeStage1Out.ofQ]
  simp only [hi_c_ext hi c 0 2, hi_c_ext hi c 13 3, hi_c_ext hi c 12 1, hi_c_ext hi c 11 1,
    hi_c_ext hi c 7 5, hi_c_ext hi c 2 5, hi_c_ext hi c 7 3, hi_c_ext hi c 2 3,
    hi_c_ext hi c 8 1, hi_c_ext hi c 9 2, hi_c_ext hi c 6 1, hi_c_ext hi c 7 1,
    hi_c_ext hi c 2 1, hi_c_ext hi c 3 3, hi_c_ext hi c 10 2, hi_c_ext hi c 10 3,
    hi_c_ext hi c 5 8, hq,
    show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
    show (1#2 == 2#2) = false from rfl, show (1#2 == 3#2) = false from rfl,
    show (QExpr.bfalse : QExpr QType.interp QType.interpFn .bool).interp = 0#1 from rfl,
    bv1_and_eq, bv1_or_eq, bv1_not_eq, bv1_ofBool_bne_zero,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false, Bool.and_assoc, Bool.or_assoc]
  rfl

private theorem stage1_q2 (hi c : BitVec 16) (hq : c.extractLsb' 0 2 = 2#2) :
    let f3 := c.extractLsb' 13 3
    let b12 := c.extractLsb' 12 1 != 0#1
    let rd5 := c.extractLsb' 7 5
    let rs2_5 := c.extractLsb' 2 5
    let cSlli := (f3 == 0#3) && !b12
    let cLwsp := (f3 == 2#3) && (rd5 != 0#5)
    let cJr := (f3 == 4#3) && !b12 && (rd5 != 0#5) && (rs2_5 == 0#5)
    let cMv := (f3 == 4#3) && !b12 && (rs2_5 != 0#5)
    let cJalr := (f3 == 4#3) && b12 && (rd5 != 0#5) && (rs2_5 == 0#5)
    let cAdd := (f3 == 4#3) && b12 && (rs2_5 != 0#5)
    let cSwsp := f3 == 6#3
    decodeStage1Live (hi ++ c) =
      { instr_lui := 0#1, instr_auipc := 0#1, instr_jal := 0#1
        instr_jalr := BitVec.ofBool (cJr || cJalr)
        is_beq_bne_blt_bge_bltu_bgeu := 0#1
        is_lb_lh_lw_lbu_lhu := BitVec.ofBool cLwsp
        is_sb_sh_sw := BitVec.ofBool cSwsp
        is_alu_reg_imm := BitVec.ofBool cSlli
        is_alu_reg_reg := BitVec.ofBool (cMv || cAdd)
        decoded_imm_j_hi :=
          (c.extractLsb' 12 1 ++ (c.extractLsb' 8 1 ++ (c.extractLsb' 9 2 ++
           (c.extractLsb' 6 1 ++ (c.extractLsb' 7 1 ++ (c.extractLsb' 2 1 ++
           (c.extractLsb' 11 1 ++ c.extractLsb' 3 3))))))).signExtend 31
        decoded_rd :=
          if cSlli || cLwsp || cMv || cAdd then rd5
          else if cJalr then 1#5 else 0#5
        decoded_rs1 :=
          if cLwsp || cSwsp then 2#5
          else if cSlli || cJr || cJalr || cAdd then rd5 else 0#5
        decoded_rs2 := if cSlli || cMv || cAdd || cSwsp then rs2_5 else 0#5
        compressed_instr := 1#1 } := by
  unfold decodeStage1Live evalQFns Decode.decodeStage1Fn Decode.decodeStage1
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, QPath.upd, QType.structUpdAt, QType.default, QType.defaultStruct,
    DecodeStage1Out.qtype, DecodeStage1Out.ofQ]
  simp only [hi_c_ext hi c 0 2, hi_c_ext hi c 13 3, hi_c_ext hi c 12 1, hi_c_ext hi c 11 1,
    hi_c_ext hi c 7 5, hi_c_ext hi c 2 5,
    hi_c_ext hi c 8 1, hi_c_ext hi c 9 2, hi_c_ext hi c 6 1, hi_c_ext hi c 7 1,
    hi_c_ext hi c 2 1, hi_c_ext hi c 3 3, hi_c_ext hi c 10 2, hi_c_ext hi c 10 3,
    hi_c_ext hi c 5 8, hq,
    show (2#2 == 0#2) = false from rfl, show (2#2 == 1#2) = false from rfl,
    show (2#2 == 2#2) = true from rfl, show (2#2 == 3#2) = false from rfl,
    show (QExpr.bfalse : QExpr QType.interp QType.interpFn .bool).interp = 0#1 from rfl,
    bv1_and_eq, bv1_or_eq, bv1_not_eq, bv1_ofBool_bne_zero,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false, Bool.and_assoc, Bool.or_assoc]
  rfl

/-! ## 4. Quadrant Agreement Proofs (`expandRvc .RV32 c = some w32`) -/

private theorem op_lo2_32 {w : BitVec 32} {op : BitVec 7}
    (hop : w.extractLsb' 0 7 = op) (hlo : op.extractLsb' 0 2 = 3#2) :
    w.extractLsb' 0 2 = 3#2 := by
  have := bv_extract_extract w (s1 := 0) (len1 := 7) (s2 := 0) (len2 := 2) (by decide)
  rw [hop, hlo] at this; exact this.symm

-- Shared `lo2` extraction for `hi ++ c` sliced to `[11:0]` or `[6:0]`.
private theorem base_lo2_12 (hi c : BitVec 16) :
    ((hi ++ c).extractLsb' 0 12).extractLsb' 0 2 = c.extractLsb' 0 2 := by
  rw [bv_extract_extract (hi ++ c) (by decide),
    DecodeProofs.bv_extract_append_lo_le hi c (by decide)]

private theorem base_lo2_7 (hi c : BitVec 16) :
    ((hi ++ c).extractLsb' 0 7).extractLsb' 0 2 = c.extractLsb' 0 2 := by
  rw [bv_extract_extract (hi ++ c) (by decide),
    DecodeProofs.bv_extract_append_lo_le hi c (by decide)]

private theorem eq_via {α : Type} (k : α) {a b : α} (ha : a = k) (hb : b = k) : a = b :=
  ha.trans hb.symm

private abbrev flZero : PicoInstrFlow :=
  ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩
private abbrev flLui : PicoInstrFlow :=
  ⟨1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩
private abbrev flJal : PicoInstrFlow :=
  ⟨0#1, 0#1, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩
private abbrev flJalr : PicoInstrFlow :=
  ⟨0#1, 0#1, 0#1, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩
private abbrev flBeq : PicoInstrFlow :=
  ⟨0#1, 0#1, 0#1, 0#1, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩
private abbrev flBne : PicoInstrFlow :=
  ⟨0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩
private abbrev memZero : PicoInstrMem := ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩
private abbrev memLw : PicoInstrMem := ⟨0#1, 0#1, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩
private abbrev memSw : PicoInstrMem := ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1⟩
private abbrev aiZero : PicoInstrAluImm := ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩
private abbrev aiAddi : PicoInstrAluImm := ⟨1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩
private abbrev aiAndi : PicoInstrAluImm := ⟨0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1, 0#1, 0#1⟩
private abbrev arZero : PicoInstrAluReg := ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩
private abbrev arAdd : PicoInstrAluReg := ⟨1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩
private abbrev aiSlli : PicoInstrAluImm := ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1, 0#1⟩
private abbrev aiSrli : PicoInstrAluImm := ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1⟩
private abbrev aiSrai : PicoInstrAluImm := ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1⟩

private def instrTrapOf (fl : PicoInstrFlow) (dm : PicoInstrMem)
    (ai : PicoInstrAluImm) (ar : PicoInstrAluReg) : BitVec 1 :=
  let anyFlow :=
    (fl.instr_lui != 0#1) || (fl.instr_auipc != 0#1) || (fl.instr_jal != 0#1) ||
    (fl.instr_jalr != 0#1) || (fl.instr_beq != 0#1) || (fl.instr_bne != 0#1) ||
    (fl.instr_blt != 0#1) || (fl.instr_bge != 0#1) || (fl.instr_bltu != 0#1) ||
    (fl.instr_bgeu != 0#1) || (fl.instr_fence != 0#1)
  let anyMem :=
    (dm.instr_lb != 0#1) || (dm.instr_lh != 0#1) || (dm.instr_lw != 0#1) ||
    (dm.instr_lbu != 0#1) || (dm.instr_lhu != 0#1) ||
    (dm.instr_sb != 0#1) || (dm.instr_sh != 0#1) || (dm.instr_sw != 0#1)
  let anyAi :=
    (ai.instr_addi != 0#1) || (ai.instr_slti != 0#1) || (ai.instr_sltiu != 0#1) ||
    (ai.instr_xori != 0#1) || (ai.instr_ori != 0#1) || (ai.instr_andi != 0#1) ||
    (ai.instr_slli != 0#1) || (ai.instr_srli != 0#1) || (ai.instr_srai != 0#1)
  let anyAr :=
    (ar.instr_add != 0#1) || (ar.instr_sub != 0#1) || (ar.instr_sll != 0#1) ||
    (ar.instr_slt != 0#1) || (ar.instr_sltu != 0#1) || (ar.instr_xor != 0#1) ||
    (ar.instr_srl != 0#1) || (ar.instr_sra != 0#1) || (ar.instr_or != 0#1) ||
    (ar.instr_and != 0#1)
  BitVec.ofBool (!(anyFlow || anyMem || anyAi || anyAr))

private theorem instrTrapLive_eq_of {d : PicoDecState}
    {fl : PicoInstrFlow} {dm : PicoInstrMem} {ai : PicoInstrAluImm} {ar : PicoInstrAluReg}
    (hFl : d.flow = fl) (hMem : d.mem = dm) (hAi : d.aluImm = ai) (hAr : d.aluReg = ar) :
    instrTrapLive d = instrTrapOf fl dm ai ar := by
  rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; rfl

private theorem rvc_agrees_of_const {decC dec32 : PicoDecState}
    (fl : PicoInstrFlow) (dm : PicoInstrMem) (ai : PicoInstrAluImm) (ar : PicoInstrAluReg)
    (laj ld sh jai st br cai car trap : BitVec 1)
    (hCCmp : decC.compressed_instr = 1#1) (h3Cmp : dec32.compressed_instr = 0#1)
    (hCFl : decC.flow = fl) (h3Fl : dec32.flow = fl)
    (hCMem : decC.mem = dm) (h3Mem : dec32.mem = dm)
    (hCAi : decC.aluImm = ai) (h3Ai : dec32.aluImm = ai)
    (hCAr : decC.aluReg = ar) (h3Ar : dec32.aluReg = ar)
    (hCLaj : decC.cls.is_lui_auipc_jal = laj) (h3Laj : dec32.cls.is_lui_auipc_jal = laj)
    (hCLd : decC.cls.is_lb_lh_lw_lbu_lhu = ld) (h3Ld : dec32.cls.is_lb_lh_lw_lbu_lhu = ld)
    (hCSh : decC.cls.is_slli_srli_srai = sh) (h3Sh : dec32.cls.is_slli_srli_srai = sh)
    (hCJai : decC.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = jai)
    (h3Jai : dec32.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = jai)
    (hCSt : decC.cls.is_sb_sh_sw = st) (h3St : dec32.cls.is_sb_sh_sw = st)
    (hCBr : decC.cls.is_beq_bne_blt_bge_bltu_bgeu = br)
    (h3Br : dec32.cls.is_beq_bne_blt_bge_bltu_bgeu = br)
    (hCCAi : decC.cls.is_alu_reg_imm = cai) (h3CAi : dec32.cls.is_alu_reg_imm = cai)
    (hCCAr : decC.cls.is_alu_reg_reg = car) (h3CAr : dec32.cls.is_alu_reg_reg = car)
    (hTrap : instrTrapOf fl dm ai ar = trap := by rfl)
    (hRd : (st = 0#1 ∧ br = 0#1 ∧ trap = 0#1) → decC.decoded_rd = dec32.decoded_rd)
    (hRs1 : (laj = 0#1 ∧ trap = 0#1) → decC.decoded_rs1 = dec32.decoded_rs1)
    (hRs2 : (st = 1#1 ∨ br = 1#1 ∨ car = 1#1 ∨ sh = 1#1) → decC.decoded_rs2 = dec32.decoded_rs2)
    (hImm : (laj = 1#1 ∨ ld = 1#1 ∨ st = 1#1 ∨ br = 1#1 ∨ jai = 1#1) →
      decC.decoded_imm = dec32.decoded_imm)
    (hImmJ : fl.instr_jal = 1#1 → decC.decoded_imm_j_hi = dec32.decoded_imm_j_hi) :
    RvcDecAgrees decC dec32 := by
  have hCTr : instrTrapLive decC = trap := (instrTrapLive_eq_of hCFl hCMem hCAi hCAr).trans hTrap
  have h3Tr : instrTrapLive dec32 = trap := (instrTrapLive_eq_of h3Fl h3Mem h3Ai h3Ar).trans hTrap
  refine ⟨hCCmp, h3Cmp, hCFl.trans h3Fl.symm, hCMem.trans h3Mem.symm, hCAi.trans h3Ai.symm,
    hCAr.trans h3Ar.symm, hCLaj.trans h3Laj.symm, hCLd.trans h3Ld.symm, hCSh.trans h3Sh.symm,
    hCJai.trans h3Jai.symm, hCSt.trans h3St.symm, hCBr.trans h3Br.symm, hCCAi.trans h3CAi.symm,
    hCCAr.trans h3CAr.symm, hCTr.trans h3Tr.symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [h3St, h3Br, h3Tr] at h; exact hRd h
  · intro h; rw [h3Laj, h3Tr] at h; exact hRs1 h
  · intro h; rw [h3St, h3Br, h3CAr, h3Sh] at h; exact hRs2 h
  · intro h; rw [h3Laj, h3Ld, h3St, h3Br, h3Jai] at h; exact hImm h
  · intro h; rw [h3Fl] at h; exact hImmJ h

private theorem mq_i_hyps (imm12 : BitVec 12) (hi c : BitVec 16) (f3 : BitVec 3)
    (hq : c.extractLsb' 0 2 ≠ 3#2) (h9 : c.extractLsb' 0 2 ≠ 2#2 ∨ f3 ≠ 1#3) :
    let mq := imm12 ++ ((hi ++ c).extractLsb' 15 5 ++ (f3 ++ (hi ++ c).extractLsb' 0 12))
    (mq.extractLsb' 0 7 == 0x73#7) = false ∧ (mq.extractLsb' 0 7 == 0x0f#7) = false ∧
    (mq.extractLsb' 0 16 == 0x9002#16) = false ∧
    mq.extractLsb' 12 3 = f3 ∧ mq.extractLsb' 20 12 = imm12 := by
  let mq := imm12 ++ ((hi ++ c).extractLsb' 15 5 ++ (f3 ++ (hi ++ c).extractLsb' 0 12))
  have ⟨hlo2, hmf3, hmimm⟩ :=
    mq_i_fields imm12 ((hi ++ c).extractLsb' 15 5) f3 ((hi ++ c).extractLsb' 0 12)
  rw [base_lo2_12] at hlo2
  have ⟨h73, h0f, _⟩ := lo2_ne_op mq (by rw [hlo2]; exact hq)
  have h9002 : (mq.extractLsb' 0 16 == 0x9002#16) = false := by
    rcases h9 with h2 | hf
    · exact lo16_ne_9002_of_lo2 mq (by rw [hlo2]; exact h2)
    · exact lo16_ne_9002_of_f3 mq (by rw [hmf3]; exact hf)
  exact ⟨h73, h0f, h9002, hmf3, hmimm⟩

private theorem mq_r_hyps (f7 : BitVec 7) (hi c : BitVec 16) (f3 : BitVec 3)
    (hq : c.extractLsb' 0 2 ≠ 3#2)
    (h9 : ((f7 ++ ((hi ++ c).extractLsb' 15 10 ++
      (f3 ++ (hi ++ c).extractLsb' 0 12))).extractLsb' 0 16 == 0x9002#16) = false) :
    let mq := f7 ++ ((hi ++ c).extractLsb' 15 10 ++ (f3 ++ (hi ++ c).extractLsb' 0 12))
    (mq.extractLsb' 0 7 == 0x73#7) = false ∧ (mq.extractLsb' 0 7 == 0x0f#7) = false ∧
    (mq.extractLsb' 0 16 == 0x9002#16) = false ∧
    mq.extractLsb' 12 3 = f3 ∧ mq.extractLsb' 25 7 = f7 := by
  let mq := f7 ++ ((hi ++ c).extractLsb' 15 10 ++ (f3 ++ (hi ++ c).extractLsb' 0 12))
  have ⟨hlo2, hmf3, _, hmf7⟩ :=
    mq_r_fields f7 ((hi ++ c).extractLsb' 15 10) f3 ((hi ++ c).extractLsb' 0 12)
  rw [base_lo2_12] at hlo2
  have ⟨h73, h0f, _⟩ := lo2_ne_op mq (by rw [hlo2]; exact hq)
  exact ⟨h73, h0f, h9, hmf3, hmf7⟩

private theorem mq_r_hyps_lo2 (f7 : BitVec 7) (hi c : BitVec 16) (f3 : BitVec 3)
    (hq : c.extractLsb' 0 2 ≠ 3#2) (hq2 : c.extractLsb' 0 2 ≠ 2#2) :
    let mq := f7 ++ ((hi ++ c).extractLsb' 15 10 ++ (f3 ++ (hi ++ c).extractLsb' 0 12))
    (mq.extractLsb' 0 7 == 0x73#7) = false ∧ (mq.extractLsb' 0 7 == 0x0f#7) = false ∧
    (mq.extractLsb' 0 16 == 0x9002#16) = false ∧
    mq.extractLsb' 12 3 = f3 ∧ mq.extractLsb' 25 7 = f7 := by
  let mq := f7 ++ ((hi ++ c).extractLsb' 15 10 ++ (f3 ++ (hi ++ c).extractLsb' 0 12))
  have hlo2 := (mq_r_fields f7 ((hi ++ c).extractLsb' 15 10) f3 ((hi ++ c).extractLsb' 0 12)).1
  rw [base_lo2_12] at hlo2
  exact mq_r_hyps f7 hi c f3 hq (lo16_ne_9002_of_lo2 mq (by rw [hlo2]; exact hq2))

private theorem mq_s_hyps (imm12 : BitVec 12) (hi c : BitVec 16)
    (hq : c.extractLsb' 0 2 ≠ 3#2) :
    let mq := imm12.extractLsb' 5 7 ++ ((hi ++ c).extractLsb' 15 10 ++
      (2#3 ++ (imm12.extractLsb' 0 5 ++ (hi ++ c).extractLsb' 0 7)))
    (mq.extractLsb' 0 7 == 0x73#7) = false ∧ (mq.extractLsb' 0 7 == 0x0f#7) = false ∧
    (mq.extractLsb' 0 16 == 0x9002#16) = false ∧
    mq.extractLsb' 12 3 = 2#3 ∧ mq.extractLsb' 25 7 ++ mq.extractLsb' 7 5 = imm12 := by
  let mq := imm12.extractLsb' 5 7 ++ ((hi ++ c).extractLsb' 15 10 ++
    (2#3 ++ (imm12.extractLsb' 0 5 ++ (hi ++ c).extractLsb' 0 7)))
  have ⟨hlo2, hm75, hmf3, hm25⟩ := mq_s_fields (imm12.extractLsb' 5 7)
    ((hi ++ c).extractLsb' 15 10) 2#3 (imm12.extractLsb' 0 5) ((hi ++ c).extractLsb' 0 7)
  rw [base_lo2_7] at hlo2
  have ⟨h73, h0f, _⟩ := lo2_ne_op mq (by rw [hlo2]; exact hq)
  have h9002 := lo16_ne_9002_of_f3_eq hmf3 (by decide)
  exact ⟨h73, h0f, h9002, hmf3, by rw [hm25, hm75, bv_split_12]⟩

private theorem rvc_agrees_aluImm (dec0 : PicoDecState) (pcpi0 curMq wC : BitVec 32)
    (rd rs1 : BitVec 5) (f3 : BitVec 3) (imm12 : BitVec 12) (hf3 : f3 = 0#3 ∨ f3 = 7#3)
    (hS1 : let s := decodeStage1Live wC
      s.compressed_instr = 1#1 ∧ s.instr_lui = 0#1 ∧ s.instr_auipc = 0#1 ∧
      s.instr_jal = 0#1 ∧ s.instr_jalr = 0#1 ∧ s.is_beq_bne_blt_bge_bltu_bgeu = 0#1 ∧
      s.is_lb_lh_lw_lbu_lhu = 0#1 ∧ s.is_sb_sh_sw = 0#1 ∧
      s.is_alu_reg_imm = 1#1 ∧ s.is_alu_reg_reg = 0#1 ∧
      s.decoded_rd = rd ∧ s.decoded_rs1 = rs1)
    (hMq : let mq := expandRvcMemLive curMq wC 1#1 1#1 1#1
      (mq.extractLsb' 0 7 == 0x73#7) = false ∧ (mq.extractLsb' 0 7 == 0x0f#7) = false ∧
      (mq.extractLsb' 0 16 == 0x9002#16) = false ∧
      mq.extractLsb' 12 3 = f3 ∧ mq.extractLsb' 20 12 = imm12) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq wC).dec
                 (decodePipe2 dec0 pcpi0 curMq (encI imm12 rs1 f3 rd opImm)).dec := by
  rcases hS1 with ⟨hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRd, hRs1⟩
  rcases hMq with ⟨h73, h0f, h9002, hmf3, hmimm⟩
  have hpC := decodePipe2_eq dec0 pcpi0 curMq wC; dsimp only at hpC
  rw [decodeStage2Live_eq] at hpC; dsimp only [mkStage1Dec] at hpC
  have ⟨hop, hrd3, hf3', hrs13, himm3, _, _⟩ := encI_fields imm12 rs1 f3 rd opImm
  have hp32 := decodePipe2_word32 dec0 pcpi0 curMq _ (op_lo2_32 hop rfl); dsimp only at hp32
  simp only [hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRd, hRs1, h73, h0f, h9002, hmf3, hmimm,
    Bool.false_and, Bool.or_false] at hpC
  simp only [hop, hrd3, hf3', hrs13, himm3] at hp32
  rcases hpC with ⟨_, hCRd, hCRs1, _, hCImm, _, _, _, hCCmp, hCFl, hCMem, hCAi, hCAr,
    hCLaj, hCLd, hCSh, hCJai, hCSt, hCBr, hCCAi, hCCAr⟩
  rcases hp32 with ⟨_, h3Rd, h3Rs1, _, h3Imm, _, h3Cmp, h3Fl, h3Mem, h3Ai, h3Ar,
    h3Laj, h3Ld, h3Sh, h3Jai, h3St, h3Br, h3CAi, h3CAr⟩
  let ai : PicoInstrAluImm := if f3 = 0#3 then aiAddi else aiAndi
  rcases hf3 with rfl | rfl <;>
    exact rvc_agrees_of_const flZero memZero ai arZero
      0#1 0#1 0#1 1#1 0#1 0#1 1#1 0#1 0#1 hCCmp h3Cmp
      (hCFl.trans rfl) (h3Fl.trans rfl) (hCMem.trans rfl) (h3Mem.trans rfl)
      (hCAi.trans rfl) (h3Ai.trans rfl) (hCAr.trans rfl) (h3Ar.trans rfl)
      (hCLaj.trans rfl) (h3Laj.trans rfl) (hCLd.trans rfl) (h3Ld.trans rfl)
      (hCSh.trans rfl) (h3Sh.trans rfl) (hCJai.trans rfl) (h3Jai.trans rfl)
      (hCSt.trans rfl) (h3St.trans rfl) (hCBr.trans rfl) (h3Br.trans rfl)
      (hCCAi.trans rfl) (h3CAi.trans rfl) (hCCAr.trans rfl) (h3CAr.trans rfl) rfl
      (fun _ => hCRd.trans h3Rd.symm) (fun _ => hCRs1.trans h3Rs1.symm)
      (fun h => by rcases h with h | h | h | h <;> cases h)
      (fun _ => eq_via (imm12.signExtend 32) (hCImm.trans rfl) (h3Imm.trans rfl))
      (fun h => by cases h)

private theorem rvc_agrees_load (dec0 : PicoDecState) (pcpi0 curMq wC : BitVec 32)
    (rd rs1 : BitVec 5) (imm12 : BitVec 12)
    (hS1 : let s := decodeStage1Live wC
      s.compressed_instr = 1#1 ∧ s.instr_lui = 0#1 ∧ s.instr_auipc = 0#1 ∧
      s.instr_jal = 0#1 ∧ s.instr_jalr = 0#1 ∧ s.is_beq_bne_blt_bge_bltu_bgeu = 0#1 ∧
      s.is_lb_lh_lw_lbu_lhu = 1#1 ∧ s.is_sb_sh_sw = 0#1 ∧
      s.is_alu_reg_imm = 0#1 ∧ s.is_alu_reg_reg = 0#1 ∧
      s.decoded_rd = rd ∧ s.decoded_rs1 = rs1)
    (hMq : let mq := expandRvcMemLive curMq wC 1#1 1#1 1#1
      (mq.extractLsb' 0 7 == 0x73#7) = false ∧ (mq.extractLsb' 0 7 == 0x0f#7) = false ∧
      (mq.extractLsb' 0 16 == 0x9002#16) = false ∧
      mq.extractLsb' 12 3 = 2#3 ∧ mq.extractLsb' 20 12 = imm12) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq wC).dec
                 (decodePipe2 dec0 pcpi0 curMq (encI imm12 rs1 2#3 rd opLoad)).dec := by
  rcases hS1 with ⟨hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRd, hRs1⟩
  rcases hMq with ⟨h73, h0f, h9002, hmf3, hmimm⟩
  have hpC := decodePipe2_eq dec0 pcpi0 curMq wC; dsimp only at hpC
  rw [decodeStage2Live_eq] at hpC; dsimp only [mkStage1Dec] at hpC
  simp only [hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRd, hRs1, h73, h0f, h9002, hmf3, hmimm,
    Bool.false_and, Bool.or_false] at hpC
  have ⟨hop, hrd3, hf3', hrs13, himm3, _, _⟩ := encI_fields imm12 rs1 2#3 rd opLoad
  have hp32 := decodePipe2_word32 dec0 pcpi0 curMq _ (op_lo2_32 hop rfl); dsimp only at hp32
  simp only [hop, hrd3, hf3', hrs13, himm3] at hp32
  rcases hpC with ⟨_, hCRd, hCRs1, _, hCImm, _, _, _, hCCmp, hCFl, hCMem, hCAi, hCAr,
    hCLaj, hCLd, hCSh, hCJai, hCSt, hCBr, hCCAi, hCCAr⟩
  rcases hp32 with ⟨_, h3Rd, h3Rs1, _, h3Imm, _, h3Cmp, h3Fl, h3Mem, h3Ai, h3Ar,
    h3Laj, h3Ld, h3Sh, h3Jai, h3St, h3Br, h3CAi, h3CAr⟩
  exact rvc_agrees_of_const flZero memLw aiZero arZero
    0#1 1#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 hCCmp h3Cmp
    (hCFl.trans rfl) (h3Fl.trans rfl) (hCMem.trans rfl) (h3Mem.trans rfl)
    (hCAi.trans rfl) (h3Ai.trans rfl) (hCAr.trans rfl) (h3Ar.trans rfl)
    (hCLaj.trans rfl) (h3Laj.trans rfl) (hCLd.trans rfl) (h3Ld.trans rfl)
    (hCSh.trans rfl) (h3Sh.trans rfl) (hCJai.trans rfl) (h3Jai.trans rfl)
    (hCSt.trans rfl) (h3St.trans rfl) (hCBr.trans rfl) (h3Br.trans rfl)
    (hCCAi.trans rfl) (h3CAi.trans rfl) (hCCAr.trans rfl) (h3CAr.trans rfl) rfl
    (fun _ => hCRd.trans h3Rd.symm) (fun _ => hCRs1.trans h3Rs1.symm)
    (fun h => by rcases h with h | h | h | h <;> cases h)
    (fun _ => eq_via (imm12.signExtend 32) (hCImm.trans rfl) (h3Imm.trans rfl))
    (fun h => by cases h)

private theorem rvc_agrees_store (dec0 : PicoDecState) (pcpi0 curMq wC : BitVec 32)
    (rs1 rs2 : BitVec 5) (imm12 : BitVec 12)
    (hS1 : let s := decodeStage1Live wC
      s.compressed_instr = 1#1 ∧ s.instr_lui = 0#1 ∧ s.instr_auipc = 0#1 ∧
      s.instr_jal = 0#1 ∧ s.instr_jalr = 0#1 ∧ s.is_beq_bne_blt_bge_bltu_bgeu = 0#1 ∧
      s.is_lb_lh_lw_lbu_lhu = 0#1 ∧ s.is_sb_sh_sw = 1#1 ∧
      s.is_alu_reg_imm = 0#1 ∧ s.is_alu_reg_reg = 0#1 ∧
      s.decoded_rs1 = rs1 ∧ s.decoded_rs2 = rs2)
    (hMq : let mq := expandRvcMemLive curMq wC 1#1 1#1 1#1
      (mq.extractLsb' 0 7 == 0x73#7) = false ∧ (mq.extractLsb' 0 7 == 0x0f#7) = false ∧
      (mq.extractLsb' 0 16 == 0x9002#16) = false ∧
      mq.extractLsb' 12 3 = 2#3 ∧ mq.extractLsb' 25 7 ++ mq.extractLsb' 7 5 = imm12) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq wC).dec
                 (decodePipe2 dec0 pcpi0 curMq (encS imm12 rs2 rs1 2#3 opStore)).dec := by
  rcases hS1 with ⟨hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRs1, hRs2⟩
  rcases hMq with ⟨h73, h0f, h9002, hmf3, hmimm⟩
  have hpC := decodePipe2_eq dec0 pcpi0 curMq wC; dsimp only at hpC
  rw [decodeStage2Live_eq] at hpC; dsimp only [mkStage1Dec] at hpC
  simp only [hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRs1, hRs2, h73, h0f, h9002, hmf3, hmimm,
    Bool.false_and, Bool.or_false] at hpC
  have ⟨hop, hf3', hrs13, hrs23, himmS⟩ := encS_fields imm12 rs2 rs1 2#3 opStore
  have hp32 := decodePipe2_word32 dec0 pcpi0 curMq _ (op_lo2_32 hop rfl); dsimp only at hp32
  simp only [hop, hf3', hrs13, hrs23, himmS] at hp32
  rcases hpC with ⟨_, _, hCRs1, hCRs2, hCImm, _, _, _, hCCmp, hCFl, hCMem, hCAi, hCAr,
    hCLaj, hCLd, hCSh, hCJai, hCSt, hCBr, hCCAi, hCCAr⟩
  rcases hp32 with ⟨_, _, h3Rs1, h3Rs2, h3Imm, _, h3Cmp, h3Fl, h3Mem, h3Ai, h3Ar,
    h3Laj, h3Ld, h3Sh, h3Jai, h3St, h3Br, h3CAi, h3CAr⟩
  exact rvc_agrees_of_const flZero memSw aiZero arZero
    0#1 0#1 0#1 0#1 1#1 0#1 0#1 0#1 0#1 hCCmp h3Cmp
    (hCFl.trans rfl) (h3Fl.trans rfl) (hCMem.trans rfl) (h3Mem.trans rfl)
    (hCAi.trans rfl) (h3Ai.trans rfl) (hCAr.trans rfl) (h3Ar.trans rfl)
    (hCLaj.trans rfl) (h3Laj.trans rfl) (hCLd.trans rfl) (h3Ld.trans rfl)
    (hCSh.trans rfl) (h3Sh.trans rfl) (hCJai.trans rfl) (h3Jai.trans rfl)
    (hCSt.trans rfl) (h3St.trans rfl) (hCBr.trans rfl) (h3Br.trans rfl)
    (hCCAi.trans rfl) (h3CAi.trans rfl) (hCCAr.trans rfl) (h3CAr.trans rfl) rfl
    (fun h => by cases h.1) (fun _ => hCRs1.trans h3Rs1.symm)
    (fun _ => hCRs2.trans h3Rs2.symm)
    (fun _ => eq_via (imm12.signExtend 32) (hCImm.trans rfl) (h3Imm.trans rfl))
    (fun h => by cases h)

private theorem rvc_agrees_lui (dec0 : PicoDecState) (pcpi0 curMq wC : BitVec 32)
    (rd : BitVec 5) (imm20 : BitVec 20)
    (hS1 : let s := decodeStage1Live wC
      s.compressed_instr = 1#1 ∧ s.instr_lui = 1#1 ∧ s.instr_auipc = 0#1 ∧
      s.instr_jal = 0#1 ∧ s.instr_jalr = 0#1 ∧ s.is_beq_bne_blt_bge_bltu_bgeu = 0#1 ∧
      s.is_lb_lh_lw_lbu_lhu = 0#1 ∧ s.is_sb_sh_sw = 0#1 ∧
      s.is_alu_reg_imm = 0#1 ∧ s.is_alu_reg_reg = 0#1 ∧ s.decoded_rd = rd)
    (hMq : let mq := expandRvcMemLive curMq wC 1#1 1#1 1#1
      (mq.extractLsb' 0 7 == 0x73#7) = false ∧ (mq.extractLsb' 0 7 == 0x0f#7) = false ∧
      (mq.extractLsb' 0 16 == 0x9002#16) = false ∧ mq.extractLsb' 12 20 = imm20) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq wC).dec
                 (decodePipe2 dec0 pcpi0 curMq (encU imm20 rd opLui)).dec := by
  rcases hS1 with ⟨hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRd⟩
  rcases hMq with ⟨h73, h0f, h9002, hmimm⟩
  have hpC := decodePipe2_eq dec0 pcpi0 curMq wC; dsimp only at hpC
  rw [decodeStage2Live_eq] at hpC; dsimp only [mkStage1Dec] at hpC
  simp only [hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRd, h73, h0f, h9002, hmimm,
    Bool.false_and, Bool.or_false] at hpC
  have ⟨hop, hrd3, himm3⟩ := encU_fields imm20 rd opLui
  have hp32 := decodePipe2_word32 dec0 pcpi0 curMq _ (op_lo2_32 hop rfl); dsimp only at hp32
  simp only [hop, hrd3, himm3] at hp32
  rcases hpC with ⟨_, hCRd, _, _, hCImm, _, _, _, hCCmp, hCFl, hCMem, hCAi, hCAr,
    hCLaj, hCLd, hCSh, hCJai, hCSt, hCBr, hCCAi, hCCAr⟩
  rcases hp32 with ⟨_, h3Rd, _, _, h3Imm, _, h3Cmp, h3Fl, h3Mem, h3Ai, h3Ar,
    h3Laj, h3Ld, h3Sh, h3Jai, h3St, h3Br, h3CAi, h3CAr⟩
  exact rvc_agrees_of_const flLui memZero aiZero arZero
    1#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 hCCmp h3Cmp
    (hCFl.trans rfl) (h3Fl.trans rfl) (hCMem.trans rfl) (h3Mem.trans rfl)
    (hCAi.trans rfl) (h3Ai.trans rfl) (hCAr.trans rfl) (h3Ar.trans rfl)
    (hCLaj.trans rfl) (h3Laj.trans rfl) (hCLd.trans rfl) (h3Ld.trans rfl)
    (hCSh.trans rfl) (h3Sh.trans rfl) (hCJai.trans rfl) (h3Jai.trans rfl)
    (hCSt.trans rfl) (h3St.trans rfl) (hCBr.trans rfl) (h3Br.trans rfl)
    (hCCAi.trans rfl) (h3CAi.trans rfl) (hCCAr.trans rfl) (h3CAr.trans rfl) rfl
    (fun _ => hCRd.trans h3Rd.symm) (fun h => by cases h.1)
    (fun h => by rcases h with h | h | h | h <;> cases h)
    (fun _ => eq_via (imm20 ++ 0#12) (hCImm.trans rfl) (h3Imm.trans rfl))
    (fun h => by cases h)

private theorem rvc_agrees_shift (dec0 : PicoDecState) (pcpi0 curMq wC : BitVec 32)
    (rd rs1 sh : BitVec 5) (f3 : BitVec 3) (f7 : BitVec 7)
    (hf : (f3 = 1#3 ∧ f7 = 0#7) ∨ (f3 = 5#3 ∧ f7 = 0#7) ∨ (f3 = 5#3 ∧ f7 = 0x20#7))
    (hS1 : let s := decodeStage1Live wC
      s.compressed_instr = 1#1 ∧ s.instr_lui = 0#1 ∧ s.instr_auipc = 0#1 ∧
      s.instr_jal = 0#1 ∧ s.instr_jalr = 0#1 ∧ s.is_beq_bne_blt_bge_bltu_bgeu = 0#1 ∧
      s.is_lb_lh_lw_lbu_lhu = 0#1 ∧ s.is_sb_sh_sw = 0#1 ∧
      s.is_alu_reg_imm = 1#1 ∧ s.is_alu_reg_reg = 0#1 ∧
      s.decoded_rd = rd ∧ s.decoded_rs1 = rs1 ∧ s.decoded_rs2 = sh)
    (hMq : let mq := expandRvcMemLive curMq wC 1#1 1#1 1#1
      (mq.extractLsb' 0 7 == 0x73#7) = false ∧ (mq.extractLsb' 0 7 == 0x0f#7) = false ∧
      (mq.extractLsb' 0 16 == 0x9002#16) = false ∧
      mq.extractLsb' 12 3 = f3 ∧ mq.extractLsb' 25 7 = f7) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq wC).dec
                 (decodePipe2 dec0 pcpi0 curMq (encI (f7 ++ sh) rs1 f3 rd opImm)).dec := by
  rcases hS1 with ⟨hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRd, hRs1, hRs2⟩
  rcases hMq with ⟨h73, h0f, h9002, hmf3, hmf7⟩
  have hpC := decodePipe2_eq dec0 pcpi0 curMq wC; dsimp only at hpC
  rw [decodeStage2Live_eq] at hpC; dsimp only [mkStage1Dec] at hpC
  have ⟨hop, hrd3, hf3', hrs13, _, hrs23, hf7'⟩ := encI_fields (f7 ++ sh) rs1 f3 rd opImm
  rw [DecodeProofs.bv_extract_append_lo _ _ (by decide), bv_extract_self] at hrs23
  rw [DecodeProofs.bv_extract_append_hi _ _ (by decide), show 5 - 5 = 0 by rfl,
    bv_extract_self] at hf7'
  have hp32 := decodePipe2_word32 dec0 pcpi0 curMq _ (op_lo2_32 hop rfl); dsimp only at hp32
  simp only [hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRd, hRs1, hRs2, h73, h0f, h9002,
    hmf3, hmf7, Bool.false_and, Bool.or_false] at hpC
  simp only [hop, hrd3, hf3', hrs13, hrs23, hf7'] at hp32
  rcases hpC with ⟨_, hCRd, hCRs1, hCRs2, _, _, _, _, hCCmp, hCFl, hCMem, hCAi, hCAr,
    hCLaj, hCLd, hCSh, hCJai, hCSt, hCBr, hCCAi, hCCAr⟩
  rcases hp32 with ⟨_, h3Rd, h3Rs1, h3Rs2, _, _, h3Cmp, h3Fl, h3Mem, h3Ai, h3Ar,
    h3Laj, h3Ld, h3Sh, h3Jai, h3St, h3Br, h3CAi, h3CAr⟩
  let ai : PicoInstrAluImm := if f3 = 1#3 then aiSlli else if f7 = 0#7 then aiSrli else aiSrai
  rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact rvc_agrees_of_const flZero memZero ai arZero
      0#1 0#1 1#1 0#1 0#1 0#1 1#1 0#1 0#1 hCCmp h3Cmp
      (hCFl.trans rfl) (h3Fl.trans rfl) (hCMem.trans rfl) (h3Mem.trans rfl)
      (hCAi.trans rfl) (h3Ai.trans rfl) (hCAr.trans rfl) (h3Ar.trans rfl)
      (hCLaj.trans rfl) (h3Laj.trans rfl) (hCLd.trans rfl) (h3Ld.trans rfl)
      (hCSh.trans rfl) (h3Sh.trans rfl) (hCJai.trans rfl) (h3Jai.trans rfl)
      (hCSt.trans rfl) (h3St.trans rfl) (hCBr.trans rfl) (h3Br.trans rfl)
      (hCCAi.trans rfl) (h3CAi.trans rfl) (hCCAr.trans rfl) (h3CAr.trans rfl) rfl
      (fun _ => hCRd.trans h3Rd.symm) (fun _ => hCRs1.trans h3Rs1.symm)
      (fun _ => hCRs2.trans h3Rs2.symm)
      (fun h => by rcases h with h | h | h | h | h <;> cases h) (fun h => by cases h)

private theorem rvc_agrees_aluReg (dec0 : PicoDecState) (pcpi0 curMq wC : BitVec 32)
    (rd rs1 rs2 : BitVec 5) (f3 : BitVec 3) (f7 : BitVec 7)
    (hf : (f3 = 0#3 ∧ f7 = 0#7) ∨ (f3 = 0#3 ∧ f7 = 0x20#7) ∨
          (f3 = 4#3 ∧ f7 = 0#7) ∨ (f3 = 6#3 ∧ f7 = 0#7) ∨ (f3 = 7#3 ∧ f7 = 0#7))
    (hS1 : let s := decodeStage1Live wC
      s.compressed_instr = 1#1 ∧ s.instr_lui = 0#1 ∧ s.instr_auipc = 0#1 ∧
      s.instr_jal = 0#1 ∧ s.instr_jalr = 0#1 ∧ s.is_beq_bne_blt_bge_bltu_bgeu = 0#1 ∧
      s.is_lb_lh_lw_lbu_lhu = 0#1 ∧ s.is_sb_sh_sw = 0#1 ∧
      s.is_alu_reg_imm = 0#1 ∧ s.is_alu_reg_reg = 1#1 ∧
      s.decoded_rd = rd ∧ s.decoded_rs1 = rs1 ∧ s.decoded_rs2 = rs2)
    (hMq : let mq := expandRvcMemLive curMq wC 1#1 1#1 1#1
      (mq.extractLsb' 0 7 == 0x73#7) = false ∧ (mq.extractLsb' 0 7 == 0x0f#7) = false ∧
      (mq.extractLsb' 0 16 == 0x9002#16) = false ∧
      mq.extractLsb' 12 3 = f3 ∧ mq.extractLsb' 25 7 = f7) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq wC).dec
                 (decodePipe2 dec0 pcpi0 curMq (encR f7 rs2 rs1 f3 rd opReg)).dec := by
  rcases hS1 with ⟨hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRd, hRs1, hRs2⟩
  rcases hMq with ⟨h73, h0f, h9002, hmf3, hmf7⟩
  have hpC := decodePipe2_eq dec0 pcpi0 curMq wC; dsimp only at hpC
  rw [decodeStage2Live_eq] at hpC; dsimp only [mkStage1Dec] at hpC
  have ⟨hop, hrd3, hf3', hrs13, hrs23, hf7'⟩ := encR_fields f7 rs2 rs1 f3 rd opReg
  have hp32 := decodePipe2_word32 dec0 pcpi0 curMq _ (op_lo2_32 hop rfl); dsimp only at hp32
  simp only [hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRd, hRs1, hRs2, h73, h0f, h9002,
    hmf3, hmf7, Bool.false_and, Bool.or_false] at hpC
  simp only [hop, hrd3, hf3', hrs13, hrs23, hf7'] at hp32
  rcases hpC with ⟨_, hCRd, hCRs1, hCRs2, _, _, _, _, hCCmp, hCFl, hCMem, hCAi, hCAr,
    hCLaj, hCLd, hCSh, hCJai, hCSt, hCBr, hCCAi, hCCAr⟩
  rcases hp32 with ⟨_, h3Rd, h3Rs1, h3Rs2, _, _, h3Cmp, h3Fl, h3Mem, h3Ai, h3Ar,
    h3Laj, h3Ld, h3Sh, h3Jai, h3St, h3Br, h3CAi, h3CAr⟩
  let ar : PicoInstrAluReg :=
    if f7 = 0x20#7 then ⟨0#1, 1#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩
    else if f3 = 0#3 then arAdd
    else if f3 = 4#3 then ⟨0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1, 0#1, 0#1, 0#1⟩
    else if f3 = 6#3 then ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1⟩
    else ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1⟩
  rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact rvc_agrees_of_const flZero memZero aiZero ar
      0#1 0#1 0#1 0#1 0#1 0#1 0#1 1#1 0#1 hCCmp h3Cmp
      (hCFl.trans rfl) (h3Fl.trans rfl) (hCMem.trans rfl) (h3Mem.trans rfl)
      (hCAi.trans rfl) (h3Ai.trans rfl) (hCAr.trans rfl) (h3Ar.trans rfl)
      (hCLaj.trans rfl) (h3Laj.trans rfl) (hCLd.trans rfl) (h3Ld.trans rfl)
      (hCSh.trans rfl) (h3Sh.trans rfl) (hCJai.trans rfl) (h3Jai.trans rfl)
      (hCSt.trans rfl) (h3St.trans rfl) (hCBr.trans rfl) (h3Br.trans rfl)
      (hCCAi.trans rfl) (h3CAi.trans rfl) (hCCAr.trans rfl) (h3CAr.trans rfl) rfl
      (fun _ => hCRd.trans h3Rd.symm) (fun _ => hCRs1.trans h3Rs1.symm)
      (fun _ => hCRs2.trans h3Rs2.symm)
      (fun h => by rcases h with h | h | h | h | h <;> cases h) (fun h => by cases h)

private theorem rvc_agrees_jal (dec0 : PicoDecState) (pcpi0 curMq wC : BitVec 32)
    (rd : BitVec 5) (j11 : BitVec 11)
    (hS1 : let s := decodeStage1Live wC
      s.compressed_instr = 1#1 ∧ s.instr_lui = 0#1 ∧ s.instr_auipc = 0#1 ∧
      s.instr_jal = 1#1 ∧ s.instr_jalr = 0#1 ∧ s.is_beq_bne_blt_bge_bltu_bgeu = 0#1 ∧
      s.is_lb_lh_lw_lbu_lhu = 0#1 ∧ s.is_sb_sh_sw = 0#1 ∧
      s.is_alu_reg_imm = 0#1 ∧ s.is_alu_reg_reg = 0#1 ∧
      s.decoded_rd = rd ∧ s.decoded_imm_j_hi = j11.signExtend 31)
    (hMq : let mq := expandRvcMemLive curMq wC 1#1 1#1 1#1
      (mq.extractLsb' 0 7 == 0x73#7) = false ∧ (mq.extractLsb' 0 7 == 0x0f#7) = false ∧
      (mq.extractLsb' 0 16 == 0x9002#16) = false) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq wC).dec
                 (decodePipe2 dec0 pcpi0 curMq
                   (encJ ((j11 ++ 0#1 : BitVec 12).signExtend 21) rd)).dec := by
  rcases hS1 with ⟨hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRd, hImmJ⟩
  rcases hMq with ⟨h73, h0f, h9002⟩
  have hpC := decodePipe2_eq dec0 pcpi0 curMq wC; dsimp only at hpC
  rw [decodeStage2Live_eq] at hpC; dsimp only [mkStage1Dec] at hpC
  simp only [hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRd, hImmJ, h73, h0f, h9002,
    Bool.false_and, Bool.or_false] at hpC
  have ⟨hop, hrd3, himmJ3⟩ := encJ_fields ((j11 ++ 0#1 : BitVec 12).signExtend 21) rd
  rw [bv_sext_extract_hi20 j11] at himmJ3
  have hp32 := decodePipe2_word32 dec0 pcpi0 curMq _ (op_lo2_32 hop rfl); dsimp only at hp32
  simp only [hop, hrd3, himmJ3] at hp32
  rw [bv_sext_idemp j11 (by decide) (by decide) (by decide)] at hp32
  rcases hpC with ⟨_, hCRd, _, _, hCImm, hCImmJ, _, _, hCCmp, hCFl, hCMem, hCAi, hCAr,
    hCLaj, hCLd, hCSh, hCJai, hCSt, hCBr, hCCAi, hCCAr⟩
  rcases hp32 with ⟨_, h3Rd, _, _, h3Imm, h3ImmJ, h3Cmp, h3Fl, h3Mem, h3Ai, h3Ar,
    h3Laj, h3Ld, h3Sh, h3Jai, h3St, h3Br, h3CAi, h3CAr⟩
  exact rvc_agrees_of_const flJal memZero aiZero arZero
    1#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 hCCmp h3Cmp
    (hCFl.trans rfl) (h3Fl.trans rfl) (hCMem.trans rfl) (h3Mem.trans rfl)
    (hCAi.trans rfl) (h3Ai.trans rfl) (hCAr.trans rfl) (h3Ar.trans rfl)
    (hCLaj.trans rfl) (h3Laj.trans rfl) (hCLd.trans rfl) (h3Ld.trans rfl)
    (hCSh.trans rfl) (h3Sh.trans rfl) (hCJai.trans rfl) (h3Jai.trans rfl)
    (hCSt.trans rfl) (h3St.trans rfl) (hCBr.trans rfl) (h3Br.trans rfl)
    (hCCAi.trans rfl) (h3CAi.trans rfl) (hCCAr.trans rfl) (h3CAr.trans rfl) rfl
    (fun _ => hCRd.trans h3Rd.symm) (fun h => by cases h.1)
    (fun h => by rcases h with h | h | h | h <;> cases h)
    (fun _ => eq_via (j11.signExtend 31 ++ 0#1) (hCImm.trans rfl) (h3Imm.trans rfl))
    (fun _ => hCImmJ.trans h3ImmJ.symm)

private theorem rvc_agrees_jalr (dec0 : PicoDecState) (pcpi0 curMq wC : BitVec 32)
    (rd rs1 : BitVec 5)
    (hS1 : let s := decodeStage1Live wC
      s.compressed_instr = 1#1 ∧ s.instr_lui = 0#1 ∧ s.instr_auipc = 0#1 ∧
      s.instr_jal = 0#1 ∧ s.instr_jalr = 1#1 ∧ s.is_beq_bne_blt_bge_bltu_bgeu = 0#1 ∧
      s.is_lb_lh_lw_lbu_lhu = 0#1 ∧ s.is_sb_sh_sw = 0#1 ∧
      s.is_alu_reg_imm = 0#1 ∧ s.is_alu_reg_reg = 0#1 ∧
      s.decoded_rd = rd ∧ s.decoded_rs1 = rs1)
    (hMq : let mq := expandRvcMemLive curMq wC 1#1 1#1 1#1
      (mq.extractLsb' 0 7 == 0x73#7) = false ∧ (mq.extractLsb' 0 7 == 0x0f#7) = false ∧
      (mq.extractLsb' 0 16 == 0x9002#16) = false ∧
      mq.extractLsb' 12 3 = 0#3 ∧ mq.extractLsb' 20 12 = 0#12) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq wC).dec
                 (decodePipe2 dec0 pcpi0 curMq (encI 0#12 rs1 0#3 rd opJalr)).dec := by
  rcases hS1 with ⟨hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRd, hRs1⟩
  rcases hMq with ⟨h73, h0f, h9002, hmf3, hmimm⟩
  have hpC := decodePipe2_eq dec0 pcpi0 curMq wC; dsimp only at hpC
  rw [decodeStage2Live_eq] at hpC; dsimp only [mkStage1Dec] at hpC
  simp only [hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRd, hRs1, h73, h0f, h9002, hmf3, hmimm,
    Bool.false_and, Bool.or_false] at hpC
  have ⟨hop, hrd3, hf3', hrs13, himm3, _, _⟩ := encI_fields 0#12 rs1 0#3 rd opJalr
  have hp32 := decodePipe2_word32 dec0 pcpi0 curMq _ (op_lo2_32 hop rfl); dsimp only at hp32
  simp only [hop, hrd3, hf3', hrs13, himm3] at hp32
  rcases hpC with ⟨_, hCRd, hCRs1, _, hCImm, _, _, _, hCCmp, hCFl, hCMem, hCAi, hCAr,
    hCLaj, hCLd, hCSh, hCJai, hCSt, hCBr, hCCAi, hCCAr⟩
  rcases hp32 with ⟨_, h3Rd, h3Rs1, _, h3Imm, _, h3Cmp, h3Fl, h3Mem, h3Ai, h3Ar,
    h3Laj, h3Ld, h3Sh, h3Jai, h3St, h3Br, h3CAi, h3CAr⟩
  exact rvc_agrees_of_const flJalr memZero aiZero arZero
    0#1 0#1 0#1 1#1 0#1 0#1 0#1 0#1 0#1 hCCmp h3Cmp
    (hCFl.trans rfl) (h3Fl.trans rfl) (hCMem.trans rfl) (h3Mem.trans rfl)
    (hCAi.trans rfl) (h3Ai.trans rfl) (hCAr.trans rfl) (h3Ar.trans rfl)
    (hCLaj.trans rfl) (h3Laj.trans rfl) (hCLd.trans rfl) (h3Ld.trans rfl)
    (hCSh.trans rfl) (h3Sh.trans rfl) (hCJai.trans rfl) (h3Jai.trans rfl)
    (hCSt.trans rfl) (h3St.trans rfl) (hCBr.trans rfl) (h3Br.trans rfl)
    (hCCAi.trans rfl) (h3CAi.trans rfl) (hCCAr.trans rfl) (h3CAr.trans rfl) rfl
    (fun _ => hCRd.trans h3Rd.symm) (fun _ => hCRs1.trans h3Rs1.symm)
    (fun h => by rcases h with h | h | h | h <;> cases h)
    (fun _ => eq_via 0#32 (hCImm.trans rfl) (h3Imm.trans rfl)) (fun h => by cases h)

private theorem rvc_agrees_br (dec0 : PicoDecState) (pcpi0 curMq wC : BitVec 32)
    (rs1 : BitVec 5) (f3 : BitVec 3) (b8 : BitVec 8) (hf3 : f3 = 0#3 ∨ f3 = 1#3)
    (hS1 : let s := decodeStage1Live wC
      s.compressed_instr = 1#1 ∧ s.instr_lui = 0#1 ∧ s.instr_auipc = 0#1 ∧
      s.instr_jal = 0#1 ∧ s.instr_jalr = 0#1 ∧ s.is_beq_bne_blt_bge_bltu_bgeu = 1#1 ∧
      s.is_lb_lh_lw_lbu_lhu = 0#1 ∧ s.is_sb_sh_sw = 0#1 ∧
      s.is_alu_reg_imm = 0#1 ∧ s.is_alu_reg_reg = 0#1 ∧
      s.decoded_rs1 = rs1 ∧ s.decoded_rs2 = 0#5)
    (hMq : let mq := expandRvcMemLive curMq wC 1#1 1#1 1#1
      let cb12 := b8.signExtend 12
      (mq.extractLsb' 0 7 == 0x73#7) = false ∧ (mq.extractLsb' 0 7 == 0x0f#7) = false ∧
      (mq.extractLsb' 0 16 == 0x9002#16) = false ∧
      mq.extractLsb' 12 3 = f3 ∧
      mq.extractLsb' 7 1 = cb12.extractLsb' 10 1 ∧ mq.extractLsb' 8 4 = cb12.extractLsb' 0 4 ∧
      mq.extractLsb' 25 6 = cb12.extractLsb' 4 6 ∧ mq.extractLsb' 31 1 = cb12.extractLsb' 11 1) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq wC).dec
                 (decodePipe2 dec0 pcpi0 curMq
                   (encB ((b8 ++ 0#1 : BitVec 9).signExtend 13) 0#5 rs1 f3)).dec := by
  rcases hS1 with ⟨hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRs1, hRs2⟩
  rcases hMq with ⟨h73, h0f, h9002, hmf3, hm7, hm8, hm25, hm31⟩
  have hpC := decodePipe2_eq dec0 pcpi0 curMq wC; dsimp only at hpC
  rw [decodeStage2Live_eq] at hpC; dsimp only [mkStage1Dec] at hpC
  have ⟨hop, hf3', hrs13, hrs23, himmB⟩ :=
    encB_fields ((b8 ++ 0#1 : BitVec 9).signExtend 13) 0#5 rs1 f3
  have hp32 := decodePipe2_word32 dec0 pcpi0 curMq _ (op_lo2_32 hop rfl); dsimp only at hp32
  simp only [hCmp, h1, h2, h3, h4, h5, h6, h7, h8, h9, hRs1, hRs2, h73, h0f, h9002, hmf3,
    hm7, hm8, hm25, hm31, Bool.false_and, Bool.or_false] at hpC
  simp only [hop, hf3', hrs13, hrs23, himmB] at hp32
  rcases hpC with ⟨_, _, hCRs1, hCRs2, hCImm, _, _, _, hCCmp, hCFl, hCMem, hCAi, hCAr,
    hCLaj, hCLd, hCSh, hCJai, hCSt, hCBr, hCCAi, hCCAr⟩
  rcases hp32 with ⟨_, _, h3Rs1, h3Rs2, h3Imm, _, h3Cmp, h3Fl, h3Mem, h3Ai, h3Ar,
    h3Laj, h3Ld, h3Sh, h3Jai, h3St, h3Br, h3CAi, h3CAr⟩
  let fl : PicoInstrFlow := if f3 = 0#3 then flBeq else flBne
  rcases hf3 with rfl | rfl <;>
    exact rvc_agrees_of_const fl memZero aiZero arZero
      0#1 0#1 0#1 0#1 0#1 1#1 0#1 0#1 0#1 hCCmp h3Cmp
      (hCFl.trans rfl) (h3Fl.trans rfl) (hCMem.trans rfl) (h3Mem.trans rfl)
      (hCAi.trans rfl) (h3Ai.trans rfl) (hCAr.trans rfl) (h3Ar.trans rfl)
      (hCLaj.trans rfl) (h3Laj.trans rfl) (hCLd.trans rfl) (h3Ld.trans rfl)
      (hCSh.trans rfl) (h3Sh.trans rfl) (hCJai.trans rfl) (h3Jai.trans rfl)
      (hCSt.trans rfl) (h3St.trans rfl) (hCBr.trans rfl) (h3Br.trans rfl)
      (hCCAi.trans rfl) (h3CAi.trans rfl) (hCCAr.trans rfl) (h3CAr.trans rfl) rfl
      (fun h => by cases h.2.1) (fun _ => hCRs1.trans h3Rs1.symm)
      (fun _ => hCRs2.trans h3Rs2.symm)
      (fun _ => by rw [hCImm, h3Imm]; exact bv_sext12_branch b8) (fun h => by cases h)

private theorem rvc_agrees_q0 (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (w32 : BitVec 32) (hq : c.extractLsb' 0 2 = 0#2)
    (hExp : Kraken.RISCV.expandRvc .RV32 c = some w32) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq w32).dec := by
  unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
  rw [hq] at hExp
  have hqNe3 : c.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  have hqNe2 : c.extractLsb' 0 2 ≠ 2#2 := by rw [hq]; decide
  rcases bv3_cases (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
  · rw [hf3] at hExp
    by_cases hnz : (c.extractLsb' 5 8 != 0#8) = true
    · simp only [hnz, show (0#2 == 0#2) = true from rfl, show (0#3 == 0#3) = true from rfl,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hExp
      subst hExp
      refine rvc_agrees_aluImm dec0 pcpi0 curMq (hi ++ c) _ 2#5 0#3 _ (Or.inl rfl) ?_ ?_
      · rw [stage1_q0 hi c hq]; dsimp only; rw [hf3, hnz]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [expandRvc_q0 curMq hi c hq]; dsimp only; rw [hf3]
        exact mq_i_hyps _ hi c 0#3 hqNe3 (Or.inl hqNe2)
    · simp only [hnz, show (0#2 == 0#2) = true from rfl, show (0#3 == 0#3) = true from rfl,
        Bool.not_false, ↓reduceIte, reduceCtorEq] at hExp
  · rw [hf3] at hExp; cases hExp
  · rw [hf3] at hExp
    simp only [show (0#2 == 0#2) = true from rfl, show (2#3 == 0#3) = false from rfl,
      show (2#3 == 2#3) = true from rfl, Bool.false_eq_true, Bool.true_or, Bool.not_true,
      ↓reduceIte, Option.some.injEq] at hExp
    subst hExp
    refine rvc_agrees_load dec0 pcpi0 curMq (hi ++ c) _ _ _ ?_ ?_
    · rw [stage1_q0 hi c hq]; dsimp only; rw [hf3]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [expandRvc_q0 curMq hi c hq]; dsimp only; rw [hf3]
      exact mq_i_hyps _ hi c 2#3 hqNe3 (Or.inl hqNe2)
  · rw [hf3] at hExp; cases hExp
  · rw [hf3] at hExp; cases hExp
  · rw [hf3] at hExp; cases hExp
  · rw [hf3] at hExp
    simp only [show (0#2 == 0#2) = true from rfl, show (6#3 == 0#3) = false from rfl,
      show (6#3 == 2#3) = false from rfl, show (6#3 == 6#3) = true from rfl,
      Bool.false_eq_true, Bool.false_or, Bool.not_true, ↓reduceIte, Option.some.injEq] at hExp
    subst hExp
    refine rvc_agrees_store dec0 pcpi0 curMq (hi ++ c) _ _ _ ?_ ?_
    · rw [stage1_q0 hi c hq]; dsimp only; rw [hf3]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [expandRvc_q0 curMq hi c hq]; dsimp only; rw [hf3]
      exact mq_s_hyps _ hi c hqNe3
  · rw [hf3] at hExp; cases hExp

-- Quadrant 1, f3 = 3: C.ADDI16SP / C.LUI.
private theorem rvc_agrees_q1_f33 (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (w32 : BitVec 32)
    (hq : c.extractLsb' 0 2 = 1#2) (hf3 : c.extractLsb' 13 3 = 3#3)
    (hExp : Kraken.RISCV.expandRvc .RV32 c = some w32) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq w32).dec := by
  unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
  rw [hq, hf3] at hExp
  have hqNe3 : c.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  have hqNe2 : c.extractLsb' 0 2 ≠ 2#2 := by rw [hq]; decide
  by_cases hnz : ((c.extractLsb' 12 1 ++ c.extractLsb' 2 5) != 0#6) = true
  · have hnz' : ((c.extractLsb' 12 1 != 0#1) || (c.extractLsb' 2 5 != 0#5)) = true := by
      rw [c_b12_bne, ← c_immNz_eq]; exact hnz
    by_cases hrd2 : (c.extractLsb' 7 5 == 2#5) = true
    · have hrd2' : c.extractLsb' 7 5 = 2#5 := eq_of_beq hrd2
      simp only [hnz, hrd2, show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
        show (3#3 == 0#3) = false from rfl, show (3#3 == 1#3) = false from rfl,
        show (3#3 == 2#3) = false from rfl, show (3#3 == 3#3) = true from rfl,
        Bool.false_eq_true, Bool.not_true, ↓reduceIte, Option.some.injEq] at hExp
      subst hExp; rw [bv_addi16_eq c]
      refine rvc_agrees_aluImm dec0 pcpi0 curMq (hi ++ c) 2#5 2#5 0#3 _ (Or.inl rfl) ?_ ?_
      · rw [stage1_q1 hi c hq]; dsimp only; rw [hf3, hnz', hrd2']
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [expandRvc_q1 curMq hi c hq]; dsimp only; rw [hf3, hrd2']
        exact mq_i_hyps _ hi c 0#3 hqNe3 (Or.inl hqNe2)
    · have hrd2f : (c.extractLsb' 7 5 == 2#5) = false := Bool.eq_false_iff.mpr hrd2
      have hrd2ne : (c.extractLsb' 7 5 != 2#5) = true := by
        simp only [bne_iff_ne, ne_eq]; exact fun h => hrd2 (beq_iff_eq.mpr h)
      simp only [hnz, hrd2f, show (1#2 == 0#2) = false from rfl,
        show (1#2 == 1#2) = true from rfl, show (3#3 == 0#3) = false from rfl,
        show (3#3 == 1#3) = false from rfl, show (3#3 == 2#3) = false from rfl,
        show (3#3 == 3#3) = true from rfl, Bool.false_eq_true, Bool.not_true,
        ↓reduceIte, Option.some.injEq] at hExp
      subst hExp
      refine rvc_agrees_lui dec0 pcpi0 curMq (hi ++ c) _ _ ?_ ?_
      · rw [stage1_q1 hi c hq]; dsimp only; rw [hf3, hnz', hrd2f, hrd2ne]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [expandRvc_q1 curMq hi c hq]; dsimp only; rw [hf3, hrd2f]
        have ⟨hlo2, hmimm⟩ := mq_u_fields ((c.extractLsb' 12 1 ++ c.extractLsb' 2 5).signExtend 20)
          ((hi ++ c).extractLsb' 0 12)
        rw [base_lo2_12, hq] at hlo2
        have ⟨h73, h0f, _⟩ := lo2_ne_op_of_eq hlo2 (by decide)
        exact ⟨h73, h0f, lo16_ne_9002_of_lo2_eq hlo2 (by decide), hmimm⟩
  · simp only [hnz, show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
      show (3#3 == 3#3) = true from rfl, Bool.false_eq_true, Bool.not_false,
      ↓reduceIte, reduceCtorEq] at hExp

-- Quadrant 1, f3 = 4: C.SRLI, C.SRAI, C.ANDI, C.SUB/XOR/OR/AND.
private theorem rvc_agrees_q1_f34 (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (w32 : BitVec 32)
    (hq : c.extractLsb' 0 2 = 1#2) (hf3 : c.extractLsb' 13 3 = 4#3)
    (hExp : Kraken.RISCV.expandRvc .RV32 c = some w32) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq w32).dec := by
  unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
  rw [hq, hf3] at hExp
  have hqNe3 : c.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  have hqNe2 : c.extractLsb' 0 2 ≠ 2#2 := by rw [hq]; decide
  have h103 : c.extractLsb' 10 3 = c.extractLsb' 12 1 ++ c.extractLsb' 10 2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    have hc : i < 2 ∨ i = 2 := by omega
    rcases hc with h2 | rfl
    · simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, h2, ↓reduceIte,
        show i < 3 by omega, decide_true, Bool.true_and]
    · simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; rfl
  rcases bv2_cases (c.extractLsb' 10 2) with hsub | hsub | hsub | hsub
  · have hb11 : c.extractLsb' 11 1 = 0#1 := by
      have := congrArg (BitVec.extractLsb' 1 1) hsub
      rw [bv_extract_extract c (by decide)] at this; exact this
    rcases bv1_cases' (c.extractLsb' 12 1) with hb12 | hb12
    · have hgb12 : c.getLsbD 12 = false := by rw [← c_b12_bne, hb12]; rfl
      simp only [hsub, hgb12, show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
        show (4#3 == 3#3) = false from rfl, show (4#3 == 4#3) = true from rfl,
        show (4#3 == 0#3) = false from rfl, show (4#3 == 1#3) = false from rfl,
        show (4#3 == 2#3) = false from rfl, show (0#2 == 2#2) = false from rfl,
        show (0#2 == 0#2) = true from rfl, Bool.false_eq_true, Bool.false_or, Bool.not_false,
        Bool.not_true, ↓reduceIte, Option.some.injEq] at hExp
      subst hExp
      refine rvc_agrees_shift dec0 pcpi0 curMq (hi ++ c) _ _ _ 5#3 0#7
        (Or.inr (Or.inl ⟨rfl, rfl⟩)) ?_ ?_
      · rw [stage1_q1 hi c hq]; dsimp only; rw [hf3, hsub, hb11, hb12, h103, hb12, hsub]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [expandRvc_q1 curMq hi c hq]; dsimp only; rw [hf3, hsub]
        exact mq_r_hyps_lo2 0#7 hi c 5#3 hqNe3 hqNe2
    · have hgb12 : c.getLsbD 12 = true := by rw [← c_b12_bne, hb12]; rfl
      simp only [hsub, hgb12] at hExp; cases hExp
  · have hb11 : c.extractLsb' 11 1 = 0#1 := by
      have := congrArg (BitVec.extractLsb' 1 1) hsub
      rw [bv_extract_extract c (by decide)] at this; exact this
    rcases bv1_cases' (c.extractLsb' 12 1) with hb12 | hb12
    · have hgb12 : c.getLsbD 12 = false := by rw [← c_b12_bne, hb12]; rfl
      simp only [hsub, hgb12, show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
        show (4#3 == 3#3) = false from rfl, show (4#3 == 4#3) = true from rfl,
        show (4#3 == 0#3) = false from rfl, show (4#3 == 1#3) = false from rfl,
        show (4#3 == 2#3) = false from rfl, show (1#2 == 2#2) = false from rfl,
        Bool.false_eq_true, Bool.false_or, Bool.not_false, Bool.not_true,
        ↓reduceIte, Option.some.injEq] at hExp
      subst hExp
      refine rvc_agrees_shift dec0 pcpi0 curMq (hi ++ c) _ _ _ 5#3 0x20#7
        (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_
      · rw [stage1_q1 hi c hq]; dsimp only; rw [hf3, hsub, hb11, hb12, h103, hb12, hsub]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [expandRvc_q1 curMq hi c hq]; dsimp only; rw [hf3, hsub]
        exact mq_r_hyps_lo2 0x20#7 hi c 5#3 hqNe3 hqNe2
    · have hgb12 : c.getLsbD 12 = true := by rw [← c_b12_bne, hb12]; rfl
      simp only [hsub, hgb12] at hExp; cases hExp
  · have hb11 : c.extractLsb' 11 1 = 1#1 := by
      have := congrArg (BitVec.extractLsb' 1 1) hsub
      rw [bv_extract_extract c (by decide)] at this; exact this
    simp only [hsub, show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
      show (4#3 == 3#3) = false from rfl, show (4#3 == 4#3) = true from rfl,
      show (4#3 == 0#3) = false from rfl, show (4#3 == 1#3) = false from rfl,
      show (4#3 == 2#3) = false from rfl, show (2#2 == 0#2) = false from rfl,
      show (2#2 == 1#2) = false from rfl, show (2#2 == 2#2) = true from rfl,
      Bool.false_eq_true, Bool.true_or, Bool.not_true, ↓reduceIte, Option.some.injEq] at hExp
    subst hExp
    have h103ne : ((c.extractLsb' 12 1 ++ 2#2 : BitVec 3) == 3#3) = false := by
      rcases bv1_cases' (c.extractLsb' 12 1) with h | h <;> (rw [h]; rfl)
    refine rvc_agrees_aluImm dec0 pcpi0 curMq (hi ++ c) _ _ 7#3 _ (Or.inr rfl) ?_ ?_
    · rw [stage1_q1 hi c hq]; dsimp only; rw [hf3, hsub, hb11, h103, hsub, h103ne]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [expandRvc_q1 curMq hi c hq]; dsimp only; rw [hf3, hsub]
      exact mq_i_hyps _ hi c 7#3 hqNe3 (Or.inl hqNe2)
  · have hb11 : c.extractLsb' 11 1 = 1#1 := by
      have := congrArg (BitVec.extractLsb' 1 1) hsub
      rw [bv_extract_extract c (by decide)] at this; exact this
    rcases bv1_cases' (c.extractLsb' 12 1) with hb12 | hb12
    · have hgb12 : c.getLsbD 12 = false := by rw [← c_b12_bne, hb12]; rfl
      simp only [hsub, hgb12, show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
        show (4#3 == 3#3) = false from rfl, show (4#3 == 4#3) = true from rfl,
        show (4#3 == 0#3) = false from rfl, show (4#3 == 1#3) = false from rfl,
        show (4#3 == 2#3) = false from rfl, show (3#2 == 0#2) = false from rfl,
        show (3#2 == 1#2) = false from rfl, show (3#2 == 2#2) = false from rfl,
        Bool.false_eq_true, Bool.false_or, Bool.not_false, Bool.not_true,
        ↓reduceIte, Option.some.injEq] at hExp
      subst hExp
      have hS1 : let s := decodeStage1Live (hi ++ c)
          s.compressed_instr = 1#1 ∧ s.instr_lui = 0#1 ∧ s.instr_auipc = 0#1 ∧
          s.instr_jal = 0#1 ∧ s.instr_jalr = 0#1 ∧ s.is_beq_bne_blt_bge_bltu_bgeu = 0#1 ∧
          s.is_lb_lh_lw_lbu_lhu = 0#1 ∧ s.is_sb_sh_sw = 0#1 ∧
          s.is_alu_reg_imm = 0#1 ∧ s.is_alu_reg_reg = 1#1 ∧
          s.decoded_rd = 1#2 ++ c.extractLsb' 7 3 ∧
          s.decoded_rs1 = 1#2 ++ c.extractLsb' 7 3 ∧
          s.decoded_rs2 = 1#2 ++ c.extractLsb' 2 3 := by
        rw [stage1_q1 hi c hq]; dsimp only; rw [hf3, hsub, hb11, hb12, h103, hb12, hsub]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rcases bv2_cases (c.extractLsb' 5 2) with h52 | h52 | h52 | h52 <;> (
        rw [h52]
        refine rvc_agrees_aluReg dec0 pcpi0 curMq (hi ++ c) _ _ _ _ _ ?_ hS1 ?_
        · first | exact Or.inr (Or.inl ⟨rfl, rfl⟩) | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
                | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
                | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        · rw [expandRvc_q1 curMq hi c hq]; dsimp only; rw [hf3, hsub, h103, hb12, hsub, h52]
          exact mq_r_hyps_lo2 _ hi c _ hqNe3 hqNe2)
    · have hgb12 : c.getLsbD 12 = true := by rw [← c_b12_bne, hb12]; rfl
      simp only [hsub, hgb12] at hExp; cases hExp

-- Quadrant 1, f3 = 1 (C.JAL) or f3 = 5 (C.J).
private theorem rvc_agrees_q1_jal (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (w32 : BitVec 32)
    (hq : c.extractLsb' 0 2 = 1#2)
    (hf3 : c.extractLsb' 13 3 = 1#3 ∨ c.extractLsb' 13 3 = 5#3)
    (hExp : Kraken.RISCV.expandRvc .RV32 c = some w32) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq w32).dec := by
  let j11 : BitVec 11 :=
    c.extractLsb' 12 1 ++ (c.extractLsb' 8 1 ++ (c.extractLsb' 9 2 ++ (c.extractLsb' 6 1 ++
    (c.extractLsb' 7 1 ++ (c.extractLsb' 2 1 ++ (c.extractLsb' 11 1 ++ c.extractLsb' 3 3))))))
  have hlo2' : (hi ++ c).extractLsb' 0 2 = 1#2 := by
    rw [DecodeProofs.bv_extract_append_lo_le hi c (by decide)]; exact hq
  have ⟨h73, h0f, _⟩ := lo2_ne_op_of_eq hlo2' (by decide)
  have h9002 := lo16_ne_9002_of_lo2_eq hlo2' (by decide)
  rcases hf3 with hf3 | hf3
  · unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
    rw [hq, hf3] at hExp
    simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
      show (1#3 == 3#3) = false from rfl, show (1#3 == 4#3) = false from rfl,
      show (1#3 == 0#3) = false from rfl, show (1#3 == 1#3) = true from rfl,
      Bool.false_eq_true, Bool.not_true, ↓reduceIte, Option.some.injEq] at hExp
    subst hExp; rw [← bv_j11_eq c]
    refine rvc_agrees_jal dec0 pcpi0 curMq (hi ++ c) 1#5 j11 ?_ ?_
    · rw [stage1_q1 hi c hq]; dsimp only; rw [hf3]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [expandRvc_q1 curMq hi c hq]; dsimp only; rw [hf3]
      exact ⟨h73, h0f, h9002⟩
  · unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
    rw [hq, hf3] at hExp
    simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
      show (5#3 == 3#3) = false from rfl, show (5#3 == 4#3) = false from rfl,
      show (5#3 == 0#3) = false from rfl, show (5#3 == 1#3) = false from rfl,
      show (5#3 == 2#3) = false from rfl, show (5#3 == 5#3) = true from rfl,
      Bool.false_eq_true, Bool.not_true, ↓reduceIte, Option.some.injEq] at hExp
    subst hExp; rw [← bv_j11_eq c]
    refine rvc_agrees_jal dec0 pcpi0 curMq (hi ++ c) 0#5 j11 ?_ ?_
    · rw [stage1_q1 hi c hq]; dsimp only; rw [hf3]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [expandRvc_q1 curMq hi c hq]; dsimp only; rw [hf3]
      exact ⟨h73, h0f, h9002⟩

-- Quadrant 1, f3 = 6 (C.BEQZ) or f3 = 7 (C.BNEZ).
private theorem rvc_agrees_q1_br (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (w32 : BitVec 32)
    (hq : c.extractLsb' 0 2 = 1#2)
    (hf3 : c.extractLsb' 13 3 = 6#3 ∨ c.extractLsb' 13 3 = 7#3)
    (hExp : Kraken.RISCV.expandRvc .RV32 c = some w32) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq w32).dec := by
  let b8 : BitVec 8 :=
    c.extractLsb' 12 1 ++ (c.extractLsb' 5 2 ++ (c.extractLsb' 2 1 ++
    (c.extractLsb' 10 2 ++ c.extractLsb' 3 2)))
  let cb12 : BitVec 12 := b8.signExtend 12
  rcases hf3 with hf3 | hf3
  · unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
    rw [hq, hf3] at hExp
    simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
      show (6#3 == 0#3) = false from rfl, show (6#3 == 1#3) = false from rfl,
      show (6#3 == 2#3) = false from rfl, show (6#3 == 3#3) = false from rfl,
      show (6#3 == 4#3) = false from rfl, show (6#3 == 5#3) = false from rfl,
      Bool.false_eq_true, Bool.not_true, ↓reduceIte, Option.some.injEq] at hExp
    subst hExp
    rw [← bv_b8_eq c, show BitVec.zeroExtend 3 ((6#3).extractLsb' 0 1) = 0#3 from rfl]
    refine rvc_agrees_br dec0 pcpi0 curMq (hi ++ c) _ 0#3 b8 (Or.inl rfl) ?_ ?_
    · rw [stage1_q1 hi c hq]; dsimp only; rw [hf3]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [expandRvc_q1 curMq hi c hq]; dsimp only; rw [hf3]
      have ⟨hlo2, hm7, hm8, hmf3, hm25, hm31⟩ := mq_br_fields
        (cb12.extractLsb' 11 1) (cb12.extractLsb' 4 6) ((hi ++ c).extractLsb' 15 10)
        0#3 (cb12.extractLsb' 0 4) (cb12.extractLsb' 10 1) ((hi ++ c).extractLsb' 0 7)
      rw [base_lo2_7, hq] at hlo2
      have ⟨h73, h0f, _⟩ := lo2_ne_op_of_eq hlo2 (by decide)
      exact ⟨h73, h0f, lo16_ne_9002_of_lo2_eq hlo2 (by decide), hmf3, hm7, hm8, hm25, hm31⟩
  · unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
    rw [hq, hf3] at hExp
    simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
      show (7#3 == 0#3) = false from rfl, show (7#3 == 1#3) = false from rfl,
      show (7#3 == 2#3) = false from rfl, show (7#3 == 3#3) = false from rfl,
      show (7#3 == 4#3) = false from rfl, show (7#3 == 5#3) = false from rfl,
      Bool.false_eq_true, Bool.not_true, ↓reduceIte, Option.some.injEq] at hExp
    subst hExp
    rw [← bv_b8_eq c, show BitVec.zeroExtend 3 ((7#3).extractLsb' 0 1) = 1#3 from rfl]
    refine rvc_agrees_br dec0 pcpi0 curMq (hi ++ c) _ 1#3 b8 (Or.inr rfl) ?_ ?_
    · rw [stage1_q1 hi c hq]; dsimp only; rw [hf3]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [expandRvc_q1 curMq hi c hq]; dsimp only; rw [hf3]
      have ⟨hlo2, hm7, hm8, hmf3, hm25, hm31⟩ := mq_br_fields
        (cb12.extractLsb' 11 1) (cb12.extractLsb' 4 6) ((hi ++ c).extractLsb' 15 10)
        1#3 (cb12.extractLsb' 0 4) (cb12.extractLsb' 10 1) ((hi ++ c).extractLsb' 0 7)
      rw [base_lo2_7, hq] at hlo2
      have ⟨h73, h0f, _⟩ := lo2_ne_op_of_eq hlo2 (by decide)
      exact ⟨h73, h0f, lo16_ne_9002_of_lo2_eq hlo2 (by decide), hmf3, hm7, hm8, hm25, hm31⟩

private theorem rvc_agrees_q1 (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (w32 : BitVec 32) (hq : c.extractLsb' 0 2 = 1#2)
    (hExp : Kraken.RISCV.expandRvc .RV32 c = some w32) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq w32).dec := by
  have hqNe3 : c.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  have hqNe2 : c.extractLsb' 0 2 ≠ 2#2 := by rw [hq]; decide
  rcases bv3_cases (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
  · unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
    rw [hq, hf3] at hExp
    simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
      show (0#3 == 3#3) = false from rfl, show (0#3 == 4#3) = false from rfl,
      show (0#3 == 0#3) = true from rfl, Bool.false_eq_true, Bool.not_true,
      ↓reduceIte, Option.some.injEq] at hExp
    subst hExp
    refine rvc_agrees_aluImm dec0 pcpi0 curMq (hi ++ c) _ _ 0#3 _ (Or.inl rfl) ?_ ?_
    · rw [stage1_q1 hi c hq]; dsimp only; rw [hf3]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [expandRvc_q1 curMq hi c hq]; dsimp only; rw [hf3]
      exact mq_i_hyps _ hi c 0#3 hqNe3 (Or.inl hqNe2)
  · exact rvc_agrees_q1_jal dec0 pcpi0 curMq hi c w32 hq (Or.inl hf3) hExp
  · unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
    rw [hq, hf3] at hExp
    simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
      show (2#3 == 3#3) = false from rfl, show (2#3 == 4#3) = false from rfl,
      show (2#3 == 0#3) = false from rfl, show (2#3 == 1#3) = false from rfl,
      show (2#3 == 2#3) = true from rfl, Bool.false_eq_true, Bool.not_true,
      ↓reduceIte, Option.some.injEq] at hExp
    subst hExp
    refine rvc_agrees_aluImm dec0 pcpi0 curMq (hi ++ c) _ 0#5 0#3 _ (Or.inl rfl) ?_ ?_
    · rw [stage1_q1 hi c hq]; dsimp only; rw [hf3]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [expandRvc_q1 curMq hi c hq]; dsimp only; rw [hf3]
      exact mq_i_hyps _ hi c 0#3 hqNe3 (Or.inl hqNe2)
  · exact rvc_agrees_q1_f33 dec0 pcpi0 curMq hi c w32 hq hf3 hExp
  · exact rvc_agrees_q1_f34 dec0 pcpi0 curMq hi c w32 hq hf3 hExp
  · exact rvc_agrees_q1_jal dec0 pcpi0 curMq hi c w32 hq (Or.inr hf3) hExp
  · exact rvc_agrees_q1_br dec0 pcpi0 curMq hi c w32 hq (Or.inl hf3) hExp
  · exact rvc_agrees_q1_br dec0 pcpi0 curMq hi c w32 hq (Or.inr hf3) hExp

-- Quadrant 2, f3 = 4: C.JR, C.MV, C.EBREAK, C.JALR, C.ADD.
private theorem rvc_agrees_q2_f34 (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (w32 : BitVec 32)
    (hq : c.extractLsb' 0 2 = 2#2) (hf3 : c.extractLsb' 13 3 = 4#3)
    (hExp : Kraken.RISCV.expandRvc .RV32 c = some w32) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq w32).dec := by
  unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
  rw [hq, hf3] at hExp
  have hqNe3 : c.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  rcases bv1_cases' (c.extractLsb' 12 1) with hb12 | hb12
  · have hgb12 : c.getLsbD 12 = false := by rw [← c_b12_bne, hb12]; rfl
    by_cases hrs2 : (c.extractLsb' 2 5 == 0#5) = true
    · have hrs2' : c.extractLsb' 2 5 = 0#5 := eq_of_beq hrs2
      by_cases hrd0 : (c.extractLsb' 7 5 == 0#5) = true
      · have hrd0' : c.extractLsb' 7 5 = 0#5 := eq_of_beq hrd0
        simp only [hgb12, hrs2', hrd0'] at hExp; cases hExp
      · have hrdNz : (c.extractLsb' 7 5 != 0#5) = true := by
          simp only [bne_iff_ne, ne_eq]; exact fun h => hrd0 (beq_iff_eq.mpr h)
        simp only [hgb12, hb12, hrs2', hrdNz, show (2#2 == 0#2) = false from rfl,
          show (2#2 == 1#2) = false from rfl, show (2#2 == 2#2) = true from rfl,
          show (4#3 == 0#3) = false from rfl, show (4#3 == 2#3) = false from rfl,
          show (4#3 == 4#3) = true from rfl, show (0#5 != 0#5) = false from rfl,
          show (0#5 == 0#5) = true from rfl, show (0#1 != 0#1) = false from rfl,
          Bool.false_eq_true, Bool.false_or, Bool.not_true, ↓reduceIte,
          Option.some.injEq] at hExp
        subst hExp
        refine rvc_agrees_jalr dec0 pcpi0 curMq (hi ++ c) 0#5 _ ?_ ?_
        · rw [stage1_q2 hi c hq]; dsimp only; rw [hf3, hb12, hrs2', hrdNz]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [expandRvc_q2 curMq hi c hq]; dsimp only; rw [hf3, hb12, hrs2']
          exact mq_i_hyps 0#12 hi c 0#3 hqNe3 (Or.inr (by decide))
    · have hrs2f : (c.extractLsb' 2 5 == 0#5) = false := Bool.eq_false_iff.mpr hrs2
      have hrs2Nz : (c.extractLsb' 2 5 != 0#5) = true := by
        simp only [bne_iff_ne, ne_eq]; exact fun h => hrs2 (beq_iff_eq.mpr h)
      simp only [hgb12, hb12, hrs2f, hrs2Nz, show (2#2 == 0#2) = false from rfl,
        show (2#2 == 1#2) = false from rfl, show (2#2 == 2#2) = true from rfl,
        show (4#3 == 0#3) = false from rfl, show (4#3 == 2#3) = false from rfl,
        show (4#3 == 4#3) = true from rfl, show (0#1 != 0#1) = false from rfl,
        Bool.false_eq_true, Bool.false_or, Bool.true_or, Bool.not_true, ↓reduceIte,
        Option.some.injEq] at hExp
      subst hExp
      refine rvc_agrees_aluReg dec0 pcpi0 curMq (hi ++ c) _ 0#5 _ 0#3 0#7 (Or.inl ⟨rfl, rfl⟩) ?_ ?_
      · rw [stage1_q2 hi c hq]; dsimp only; rw [hf3, hb12, hrs2f, hrs2Nz]
        refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩ <;>
          (simp only [Bool.and_false]; rfl)
      · rw [expandRvc_q2 curMq hi c hq]; dsimp only; rw [hf3, hb12, hrs2f]
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have hmf3 :=
          (mq_r_fields 0#7 ((hi ++ c).extractLsb' 15 10) 0#3 ((hi ++ c).extractLsb' 0 12)).2.1
        exact mq_r_hyps 0#7 hi c 0#3 hqNe3 (lo16_ne_9002_of_f3_eq hmf3 (by decide))
  · have hgb12 : c.getLsbD 12 = true := by rw [← c_b12_bne, hb12]; rfl
    by_cases hrs2 : (c.extractLsb' 2 5 == 0#5) = true
    · have hrs2' : c.extractLsb' 2 5 = 0#5 := eq_of_beq hrs2
      by_cases hrd0 : (c.extractLsb' 7 5 == 0#5) = true
      · have hrd0' : c.extractLsb' 7 5 = 0#5 := eq_of_beq hrd0
        have hc9002 : c = 0x9002#16 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi'
          have hc : i < 2 ∨ (2 ≤ i ∧ i < 7) ∨ (7 ≤ i ∧ i < 12) ∨ i = 12 ∨
            (13 ≤ i ∧ i < 16) := by omega
          rcases hc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩
          · have h0 := congrArg (fun x => x.getLsbD i) hq
            simp only [BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and,
              Nat.zero_add] at h0
            rw [h0]; have : i = 0 ∨ i = 1 := by omega
            rcases this with rfl | rfl <;> rfl
          · have h0 := congrArg (fun x => x.getLsbD (i - 2)) hrs2'
            simp only [BitVec.getLsbD_extractLsb', show i - 2 < 5 by omega, decide_true,
              Bool.true_and, show 2 + (i - 2) = i by omega] at h0
            rw [h0]; have : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
          · have h0 := congrArg (fun x => x.getLsbD (i - 7)) hrd0'
            simp only [BitVec.getLsbD_extractLsb', show i - 7 < 5 by omega, decide_true,
              Bool.true_and, show 7 + (i - 7) = i by omega] at h0
            rw [h0]; have : i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
          · exact hgb12
          · have h0 := congrArg (fun x => x.getLsbD (i - 13)) hf3
            simp only [BitVec.getLsbD_extractLsb', show i - 13 < 3 by omega, decide_true,
              Bool.true_and, show 13 + (i - 13) = i by omega] at h0
            rw [h0]; have : i = 13 ∨ i = 14 ∨ i = 15 := by omega
            rcases this with rfl | rfl | rfl <;> rfl
        subst hc9002
        change some 0x00100073#32 = some w32 at hExp
        cases hExp
        have hlo16 : (hi ++ 0x9002#16).extractLsb' 0 16 = 0x9002#16 := by
          rw [DecodeProofs.bv_extract_append_lo _ _ (by decide), bv_extract_self]
        have hlo2' : (hi ++ 0x9002#16).extractLsb' 0 2 = 2#2 := by
          rw [DecodeProofs.bv_extract_append_lo_le hi _ (by decide)]; rfl
        have ⟨h73, h0f, _⟩ := lo2_ne_op_of_eq hlo2' (by decide)
        have hpC := decodePipe2_eq dec0 pcpi0 curMq (hi ++ 0x9002#16); dsimp only at hpC
        rw [expandRvc_q2 curMq hi 0x9002#16 rfl, stage1_q2 hi 0x9002#16 rfl,
          decodeStage2Live_eq] at hpC
        dsimp only [mkStage1Dec] at hpC
        simp only [show (0x9002#16 : BitVec 16).extractLsb' 13 3 = 4#3 from rfl,
          show (0x9002#16 : BitVec 16).extractLsb' 12 1 = 1#1 from rfl,
          show (0x9002#16 : BitVec 16).extractLsb' 7 5 = 0#5 from rfl,
          show (0x9002#16 : BitVec 16).extractLsb' 2 5 = 0#5 from rfl,
          show (4#3 == 0#3) = false from rfl, show (4#3 == 2#3) = false from rfl,
          show (4#3 == 4#3) = true from rfl, show (4#3 == 6#3) = false from rfl,
          show (1#1 != 0#1) = true from rfl, show (0#5 == 0#5) = true from rfl,
          show (0#5 != 0#5) = false from rfl, Bool.not_true, Bool.true_and, Bool.false_and,
          Bool.and_false, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          hlo16, h73, h0f] at hpC
        have hp32 := decodePipe2_word32 dec0 pcpi0 curMq 0x00100073#32 rfl
        rcases hpC with ⟨_, _, _, _, _, _, _, _, hCCmp, hCFl, hCMem, hCAi, hCAr,
          hCLaj, hCLd, hCSh, hCJai, hCSt, hCBr, hCCAi, hCCAr⟩
        rcases hp32 with ⟨_, _, _, _, _, _, h3Cmp, h3Fl, h3Mem, h3Ai, h3Ar,
          h3Laj, h3Ld, h3Sh, h3Jai, h3St, h3Br, h3CAi, h3CAr⟩
        exact rvc_agrees_of_const
          ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1⟩
          memZero aiZero arZero 0#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 1#1 hCCmp h3Cmp
          (hCFl.trans rfl) (h3Fl.trans rfl) (hCMem.trans rfl) (h3Mem.trans rfl)
          (hCAi.trans rfl) (h3Ai.trans rfl) (hCAr.trans rfl) (h3Ar.trans rfl)
          (hCLaj.trans rfl) (h3Laj.trans rfl) (hCLd.trans rfl) (h3Ld.trans rfl)
          (hCSh.trans rfl) (h3Sh.trans rfl) (hCJai.trans rfl) (h3Jai.trans rfl)
          (hCSt.trans rfl) (h3St.trans rfl) (hCBr.trans rfl) (h3Br.trans rfl)
          (hCCAi.trans rfl) (h3CAi.trans rfl) (hCCAr.trans rfl) (h3CAr.trans rfl) rfl
          (fun h => by cases h.2.2) (fun h => by cases h.2)
          (fun h => by rcases h with h | h | h | h <;> cases h)
          (fun h => by rcases h with h | h | h | h | h <;> cases h) (fun h => by cases h)
      · have hrd0f : (c.extractLsb' 7 5 == 0#5) = false := Bool.eq_false_iff.mpr hrd0
        have hrdNz : (c.extractLsb' 7 5 != 0#5) = true := by
          simp only [bne_iff_ne, ne_eq]; exact fun h => hrd0 (beq_iff_eq.mpr h)
        simp only [hgb12, hb12, hrs2', hrdNz, show (2#2 == 0#2) = false from rfl,
          show (2#2 == 1#2) = false from rfl, show (2#2 == 2#2) = true from rfl,
          show (4#3 == 0#3) = false from rfl, show (4#3 == 2#3) = false from rfl,
          show (4#3 == 4#3) = true from rfl, show (0#5 == 0#5) = true from rfl,
          show (1#1 != 0#1) = true from rfl, Bool.false_eq_true, Bool.true_or, Bool.not_true,
          ↓reduceIte, Option.some.injEq] at hExp
        subst hExp
        refine rvc_agrees_jalr dec0 pcpi0 curMq (hi ++ c) 1#5 _ ?_ ?_
        · rw [stage1_q2 hi c hq]; dsimp only; rw [hf3, hb12, hrs2', hrdNz]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [expandRvc_q2 curMq hi c hq]; dsimp only; rw [hf3, hb12, hrs2', hrd0f]
          exact mq_i_hyps 0#12 hi c 0#3 hqNe3 (Or.inr (by decide))
    · have hrs2f : (c.extractLsb' 2 5 == 0#5) = false := Bool.eq_false_iff.mpr hrs2
      have hrs2Nz : (c.extractLsb' 2 5 != 0#5) = true := by
        simp only [bne_iff_ne, ne_eq]; exact fun h => hrs2 (beq_iff_eq.mpr h)
      simp only [hgb12, hb12, hrs2f, hrs2Nz, show (2#2 == 0#2) = false from rfl,
        show (2#2 == 1#2) = false from rfl, show (2#2 == 2#2) = true from rfl,
        show (4#3 == 0#3) = false from rfl, show (4#3 == 2#3) = false from rfl,
        show (4#3 == 4#3) = true from rfl, show (1#1 != 0#1) = true from rfl,
        Bool.false_eq_true, Bool.true_or, Bool.not_true, ↓reduceIte,
        Option.some.injEq] at hExp
      subst hExp
      refine rvc_agrees_aluReg dec0 pcpi0 curMq (hi ++ c) _ _ _ 0#3 0#7 (Or.inl ⟨rfl, rfl⟩) ?_ ?_
      · rw [stage1_q2 hi c hq]; dsimp only; rw [hf3, hb12, hrs2f, hrs2Nz]
        refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩ <;>
          (simp only [Bool.and_false]; rfl)
      · rw [expandRvc_q2 curMq hi c hq]; dsimp only; rw [hf3, hb12, hrs2f]
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have hmf3 :=
          (mq_r_fields 0#7 ((hi ++ c).extractLsb' 15 10) 0#3 ((hi ++ c).extractLsb' 0 12)).2.1
        exact mq_r_hyps 0#7 hi c 0#3 hqNe3 (lo16_ne_9002_of_f3_eq hmf3 (by decide))

private theorem rvc_agrees_q2 (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (w32 : BitVec 32) (hq : c.extractLsb' 0 2 = 2#2)
    (hExp : Kraken.RISCV.expandRvc .RV32 c = some w32) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq w32).dec := by
  have hqNe3 : c.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  rcases bv3_cases (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
  · unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
    rw [hq, hf3] at hExp
    rcases bv1_cases' (c.extractLsb' 12 1) with hb12 | hb12
    · have hgb12 : c.getLsbD 12 = false := by rw [← c_b12_bne, hb12]; rfl
      simp only [hgb12, show (2#2 == 0#2) = false from rfl, show (2#2 == 1#2) = false from rfl,
        show (2#2 == 2#2) = true from rfl, show (0#3 == 0#3) = true from rfl,
        Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
        Option.some.injEq] at hExp
      subst hExp
      refine rvc_agrees_shift dec0 pcpi0 curMq (hi ++ c) _ _ _ 1#3 0#7 (Or.inl ⟨rfl, rfl⟩) ?_ ?_
      · rw [stage1_q2 hi c hq]; dsimp only; rw [hf3, hb12]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [expandRvc_q2 curMq hi c hq]; dsimp only; rw [hf3]
        have hmb15 :=
          (mq_r_fields 0#7 ((hi ++ c).extractLsb' 15 10) 1#3 ((hi ++ c).extractLsb' 0 12)).2.2.1
        have hmb15' : (0#7 ++ ((hi ++ c).extractLsb' 15 10 ++ (1#3 ++
            (hi ++ c).extractLsb' 0 12))).extractLsb' 15 1 = 0#1 := by
          rw [hmb15, bv_extract_extract (hi ++ c) (by decide),
            DecodeProofs.bv_extract_append_lo_le hi c (by decide)]
          have := congrArg (BitVec.extractLsb' 2 1) hf3
          rw [bv_extract_extract c (by decide)] at this; exact this
        exact mq_r_hyps 0#7 hi c 1#3 hqNe3 (lo16_ne_9002_of_bit15 _ hmb15')
    · have hgb12 : c.getLsbD 12 = true := by rw [← c_b12_bne, hb12]; rfl
      simp only [hgb12] at hExp; cases hExp
  · unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
    rw [hq, hf3] at hExp; cases hExp
  · unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
    rw [hq, hf3] at hExp
    by_cases hrdNz : (c.extractLsb' 7 5 != 0#5) = true
    · simp only [hrdNz, show (2#2 == 0#2) = false from rfl, show (2#2 == 1#2) = false from rfl,
        show (2#2 == 2#2) = true from rfl, show (2#3 == 0#3) = false from rfl,
        show (2#3 == 2#3) = true from rfl, Bool.false_eq_true, Bool.not_true,
        ↓reduceIte, Option.some.injEq] at hExp
      subst hExp
      refine rvc_agrees_load dec0 pcpi0 curMq (hi ++ c) _ 2#5 _ ?_ ?_
      · rw [stage1_q2 hi c hq]; dsimp only; rw [hf3, hrdNz]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [expandRvc_q2 curMq hi c hq]; dsimp only; rw [hf3]
        exact mq_i_hyps _ hi c 2#3 hqNe3 (Or.inr (by decide))
    · simp only [hrdNz, show (2#2 == 0#2) = false from rfl, show (2#2 == 1#2) = false from rfl,
        show (2#2 == 2#2) = true from rfl, show (2#3 == 0#3) = false from rfl,
        show (2#3 == 2#3) = true from rfl, Bool.false_eq_true, Bool.not_false,
        ↓reduceIte, reduceCtorEq] at hExp
  · unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
    rw [hq, hf3] at hExp; cases hExp
  · exact rvc_agrees_q2_f34 dec0 pcpi0 curMq hi c w32 hq hf3 hExp
  · unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
    rw [hq, hf3] at hExp; cases hExp
  · unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
    rw [hq, hf3] at hExp
    simp only [show (2#2 == 0#2) = false from rfl, show (2#2 == 1#2) = false from rfl,
      show (2#2 == 2#2) = true from rfl, show (6#3 == 0#3) = false from rfl,
      show (6#3 == 2#3) = false from rfl, show (6#3 == 4#3) = false from rfl,
      show (6#3 == 6#3) = true from rfl, Bool.false_eq_true, Bool.not_true,
      ↓reduceIte, Option.some.injEq] at hExp
    subst hExp
    refine rvc_agrees_store dec0 pcpi0 curMq (hi ++ c) 2#5 _ _ ?_ ?_
    · rw [stage1_q2 hi c hq]; dsimp only; rw [hf3]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [expandRvc_q2 curMq hi c hq]; dsimp only; rw [hf3]
      exact mq_s_hyps _ hi c hqNe3
  · unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
    rw [hq, hf3] at hExp; cases hExp

/-- **Universal RV32C Expander Agreement (`rvc_expander_agrees_rv32`):**
For EVERY 16-bit halfword `c` accepted by `Kraken.RISCV.expandRvc .RV32 c = some w32` and
arbitrary upper halfword `hi`, the live 2-cycle PicoRV32 decoder agrees with decoding `w32`. -/
theorem rvc_expander_agrees_rv32 (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (w32 : BitVec 32)
    (hExp : Kraken.RISCV.expandRvc .RV32 c = some w32) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq w32).dec := by
  rcases bv2_cases (c.extractLsb' 0 2) with hq | hq | hq | hq
  · exact rvc_agrees_q0 dec0 pcpi0 curMq hi c w32 hq hExp
  · exact rvc_agrees_q1 dec0 pcpi0 curMq hi c w32 hq hExp
  · exact rvc_agrees_q2 dec0 pcpi0 curMq hi c w32 hq hExp
  · unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at hExp; dsimp only at hExp
    rw [hq] at hExp; cases hExp

/-- **Universal 3-Cycle RV32C Agreement (`rvc_expander_agrees_rv32_pipe3`):**
After the `cpu_state_ld_rs1` tick (`decodePipe3`), `c` and its expansion `w32` agree on all
decoded flags and ALL 13 `PicoClassFlags` (including derived ALU/load class flags). -/
theorem rvc_expander_agrees_rv32_pipe3 (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (w32 : BitVec 32)
    (hExp : Kraken.RISCV.expandRvc .RV32 c = some w32) :
    let d3C := (decodePipe3 dec0 pcpi0 curMq (hi ++ c)).dec
    let d3I := (decodePipe3 dec0 pcpi0 curMq w32).dec
    RvcDecAgrees d3C d3I ∧ d3C.cls = d3I.cls :=
  rvcDecAgrees_pipe3 dec0 pcpi0 curMq (hi ++ c) w32
    (rvc_expander_agrees_rv32 dec0 pcpi0 curMq hi c w32 hExp)

/-! ## 5. Universal Illegal RV32C Trapping Theorem (`rvc_illegal_traps`) -/

private theorem rvc_illegal_trap_core (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16)
    (hS1Zero :
      let s1 := decodeStage1Live (hi ++ c)
      s1.instr_lui = 0#1 ∧ s1.instr_auipc = 0#1 ∧ s1.instr_jal = 0#1 ∧ s1.instr_jalr = 0#1 ∧
      s1.is_beq_bne_blt_bge_bltu_bgeu = 0#1 ∧ s1.is_lb_lh_lw_lbu_lhu = 0#1 ∧
      s1.is_sb_sh_sw = 0#1 ∧ s1.is_alu_reg_imm = 0#1 ∧ s1.is_alu_reg_reg = 0#1)
    (hLo2 : (expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1).extractLsb' 0 2 ≠ 3#2)
    (hNe9002 : ((expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1).extractLsb' 0 16 == 0x9002#16) =
      false) :
    let out := decodePipe2 dec0 pcpi0 curMq (hi ++ c)
    instrTrapLive out.dec = 1#1 ∧
    out.dec.flow.instr_ecall_ebreak = 0#1 ∧
    PicoFastMul.decodeMulKind out.pcpi_insn = none := by
  intro out
  have hp := decodePipe2_eq dec0 pcpi0 curMq (hi ++ c); dsimp only at hp
  rw [decodeStage2Live_eq] at hp; dsimp only [mkStage1Dec] at hp
  rcases hS1Zero with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have ⟨h73, h0f, _⟩ := lo2_ne_op _ hLo2
  rcases hp with ⟨hPcpi, _, _, _, _, _, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h73, h0f, hNe9002,
    Bool.false_and, Bool.or_false] at hFl hMem hAi hAr
  exact ⟨by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; rfl,
    by rw [hFl]; rfl, by rw [hPcpi]; exact mul_none_of_lo2_ne3 _ hLo2⟩

private theorem rvc_illegal_q0 (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (hq : c.extractLsb' 0 2 = 0#2) (hIll : Kraken.RISCV.rvcLegal c = false) :
    let out := decodePipe2 dec0 pcpi0 curMq (hi ++ c)
    instrTrapLive out.dec = 1#1 ∧ out.dec.flow.instr_ecall_ebreak = 0#1 ∧
    PicoFastMul.decodeMulKind out.pcpi_insn = none := by
  unfold Kraken.RISCV.rvcLegal at hIll; dsimp only at hIll; rw [hq] at hIll
  have hLo2 : (expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1).extractLsb' 0 2 = 0#2 := by
    rw [expandRvc_q0 curMq hi c hq]
    rcases bv3_cases (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
    · rw [hf3]
      simp only [beq_self_eq_true, ↓reduceIte,
        (mq_i_fields _ ((hi ++ c).extractLsb' 15 5) 0#3 ((hi ++ c).extractLsb' 0 12)).1,
        base_lo2_12, hq]
    · rw [hf3]
      simp only [show (1#3 == 0#3) = false from rfl, show (1#3 == 2#3) = false from rfl,
        show (1#3 == 6#3) = false from rfl, Bool.false_eq_true, ↓reduceIte, hi_c_ext hi c 0 2, hq]
    · rw [hf3] at hIll; cases hIll
    · rw [hf3]
      simp only [show (3#3 == 0#3) = false from rfl, show (3#3 == 2#3) = false from rfl,
        show (3#3 == 6#3) = false from rfl, Bool.false_eq_true, ↓reduceIte, hi_c_ext hi c 0 2, hq]
    · rw [hf3]
      simp only [show (4#3 == 0#3) = false from rfl, show (4#3 == 2#3) = false from rfl,
        show (4#3 == 6#3) = false from rfl, Bool.false_eq_true, ↓reduceIte, hi_c_ext hi c 0 2, hq]
    · rw [hf3]
      simp only [show (5#3 == 0#3) = false from rfl, show (5#3 == 2#3) = false from rfl,
        show (5#3 == 6#3) = false from rfl, Bool.false_eq_true, ↓reduceIte, hi_c_ext hi c 0 2, hq]
    · rw [hf3] at hIll; cases hIll
    · rw [hf3]
      simp only [show (7#3 == 0#3) = false from rfl, show (7#3 == 2#3) = false from rfl,
        show (7#3 == 6#3) = false from rfl, Bool.false_eq_true, ↓reduceIte, hi_c_ext hi c 0 2, hq]
  apply rvc_illegal_trap_core dec0 pcpi0 curMq hi c _
    (by rw [hLo2]; decide) (lo16_ne_9002_of_lo2_eq hLo2 (by decide))
  rw [stage1_q0 hi c hq]; dsimp only
  rcases bv3_cases (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
  · rw [hf3] at hIll ⊢
    simp only [show (0#2 == 0#2) = true from rfl, show (0#3 == 0#3) = true from rfl,
      ↓reduceIte] at hIll
    rw [hIll]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hf3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hf3] at hIll; cases hIll
  · rw [hf3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hf3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hf3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hf3] at hIll; cases hIll
  · rw [hf3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem rvc_illegal_q1 (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (hq : c.extractLsb' 0 2 = 1#2) (hIll : Kraken.RISCV.rvcLegal c = false) :
    let out := decodePipe2 dec0 pcpi0 curMq (hi ++ c)
    instrTrapLive out.dec = 1#1 ∧ out.dec.flow.instr_ecall_ebreak = 0#1 ∧
    PicoFastMul.decodeMulKind out.pcpi_insn = none := by
  unfold Kraken.RISCV.rvcLegal at hIll; dsimp only at hIll; rw [hq] at hIll
  have hLo2 : (expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1).extractLsb' 0 2 = 1#2 := by
    rw [expandRvc_q1 curMq hi c hq]
    rcases bv3_cases (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
    · rw [hf3] at hIll; cases hIll
    · rw [hf3] at hIll; cases hIll
    · rw [hf3] at hIll; cases hIll
    · rw [hf3]
      simp only [show (3#3 == 0#3) = false from rfl, show (3#3 == 2#3) = false from rfl,
        beq_self_eq_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hrd2 : (c.extractLsb' 7 5 == 2#5) = true
      · simp only [hrd2, ↓reduceIte]
        rw [(mq_i_fields _ ((hi ++ c).extractLsb' 15 5) 0#3 ((hi ++ c).extractLsb' 0 12)).1,
          base_lo2_12, hq]
      · simp only [hrd2, Bool.false_eq_true, ↓reduceIte]
        rw [(mq_u_fields _ ((hi ++ c).extractLsb' 0 12)).1, base_lo2_12, hq]
    · rw [hf3]
      simp only [show (4#3 == 0#3) = false from rfl, show (4#3 == 2#3) = false from rfl,
        show (4#3 == 3#3) = false from rfl, beq_self_eq_true, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte]
      rcases bv2_cases (c.extractLsb' 10 2) with hs | hs | hs | hs
      · rw [hs]
        simp only [beq_self_eq_true, ↓reduceIte,
          (mq_r_fields 0#7 ((hi ++ c).extractLsb' 15 10) 5#3 ((hi ++ c).extractLsb' 0 12)).1,
          base_lo2_12, hq]
      · rw [hs]
        simp only [show (1#2 == 0#2) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, (mq_r_fields 0x20#7 ((hi ++ c).extractLsb' 15 10) 5#3
          ((hi ++ c).extractLsb' 0 12)).1, base_lo2_12, hq]
      · rw [hs, hf3] at hIll; cases hIll
      · rw [hs]
        simp only [show (3#2 == 0#2) = false from rfl, show (3#2 == 1#2) = false from rfl,
          show (3#2 == 2#2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        by_cases h103 : (c.extractLsb' 10 3 == 3#3) = true
        · simp only [h103, ↓reduceIte]
          rw [(mq_r_fields _ ((hi ++ c).extractLsb' 15 10) _ ((hi ++ c).extractLsb' 0 12)).1,
            base_lo2_12, hq]
        · simp only [h103, Bool.false_eq_true, ↓reduceIte, hi_c_ext hi c 0 2, hq]
    · rw [hf3] at hIll; cases hIll
    · rw [hf3] at hIll; cases hIll
    · rw [hf3] at hIll; cases hIll
  apply rvc_illegal_trap_core dec0 pcpi0 curMq hi c _
    (by rw [hLo2]; decide) (lo16_ne_9002_of_lo2_eq hLo2 (by decide))
  rw [stage1_q1 hi c hq]; dsimp only
  rcases bv3_cases (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
  · rw [hf3] at hIll; cases hIll
  · rw [hf3] at hIll; cases hIll
  · rw [hf3] at hIll; cases hIll
  · rw [hf3] at hIll ⊢
    simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
      show (3#3 == 3#3) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hIll
    have hnz : ((c.extractLsb' 12 1 != 0#1) || (c.extractLsb' 2 5 != 0#5)) = false := by
      rw [c_b12_bne, ← c_immNz_eq]; exact hIll
    rw [hnz]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hf3] at hIll ⊢
    simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
      show (4#3 == 3#3) = false from rfl, show (4#3 == 4#3) = true from rfl,
      Bool.false_eq_true, ↓reduceIte] at hIll
    have ⟨hsubNe, hb12T⟩ : (c.extractLsb' 10 2 == 2#2) = false ∧ c.getLsbD 12 = true := by
      cases h1 : (c.extractLsb' 10 2 == 2#2) <;> cases h2 : c.getLsbD 12 <;>
        simp only [h1, h2] at hIll <;> first | exact ⟨rfl, rfl⟩ | cases hIll
    have hb12 : c.extractLsb' 12 1 = 1#1 := by
      rcases bv1_cases' (c.extractLsb' 12 1) with h | h
      · have : c.getLsbD 12 = false := by rw [← c_b12_bne, h]; rfl
        rw [this] at hb12T; cases hb12T
      · exact h
    have h103ne : (c.extractLsb' 10 3 == 3#3) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg (BitVec.extractLsb' 2 1) heq
      rw [bv_extract_extract c (by decide), hb12] at this; exact absurd this (by decide)
    rw [hsubNe, hb12, h103ne]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
    simp only [show (4#3 == 0#3) = false from rfl, show (4#3 == 2#3) = false from rfl,
      show (4#3 == 3#3) = false from rfl, show (4#3 == 4#3) = true from rfl,
      show (1#1 != 0#1) = true from rfl, Bool.not_true, Bool.false_and, Bool.and_false,
      Bool.false_or]; rfl
  · rw [hf3] at hIll; cases hIll
  · rw [hf3] at hIll; cases hIll
  · rw [hf3] at hIll; cases hIll

private theorem rvc_illegal_q2 (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (hq : c.extractLsb' 0 2 = 2#2) (hIll : Kraken.RISCV.rvcLegal c = false) :
    let out := decodePipe2 dec0 pcpi0 curMq (hi ++ c)
    instrTrapLive out.dec = 1#1 ∧ out.dec.flow.instr_ecall_ebreak = 0#1 ∧
    PicoFastMul.decodeMulKind out.pcpi_insn = none := by
  unfold Kraken.RISCV.rvcLegal at hIll; dsimp only at hIll; rw [hq] at hIll
  rcases bv3_cases (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
  · -- f3 = 0, b12 = 1
    rw [hf3] at hIll
    simp only [show (2#2 == 0#2) = false from rfl, show (2#2 == 1#2) = false from rfl,
      show (2#2 == 2#2) = true from rfl, show (0#3 == 0#3) = true from rfl,
      Bool.false_eq_true, ↓reduceIte] at hIll
    have hb12 : c.extractLsb' 12 1 = 1#1 := by
      rcases bv1_cases' (c.extractLsb' 12 1) with h | h
      · have : c.getLsbD 12 = false := by rw [← c_b12_bne, h]; rfl
        rw [this] at hIll; cases hIll
      · exact h
    apply rvc_illegal_trap_core dec0 pcpi0 curMq hi c
    · rw [stage1_q2 hi c hq]; dsimp only; rw [hf3, hb12]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [expandRvc_q2 curMq hi c hq, hf3]
      simp only [beq_self_eq_true, ↓reduceIte,
        (mq_r_fields 0#7 ((hi ++ c).extractLsb' 15 10) 1#3 ((hi ++ c).extractLsb' 0 12)).1,
        base_lo2_12, hq]; decide
    · apply lo16_ne_9002_of_bit15
      rw [expandRvc_q2 curMq hi c hq, hf3]
      simp only [beq_self_eq_true, ↓reduceIte,
        (mq_r_fields 0#7 ((hi ++ c).extractLsb' 15 10) 1#3 ((hi ++ c).extractLsb' 0 12)).2.2.1]
      rw [bv_extract_extract (hi ++ c) (by decide), hi_c_ext hi c 15 1]
      have := congrArg (BitVec.extractLsb' 2 1) hf3
      rw [bv_extract_extract c (by decide)] at this; exact this
  · -- f3 = 1
    apply rvc_illegal_trap_core dec0 pcpi0 curMq hi c
    · rw [stage1_q2 hi c hq]; dsimp only; rw [hf3]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [expandRvc_q2 curMq hi c hq, hf3]
      simp only [show (1#3 == 0#3) = false from rfl, show (1#3 == 2#3) = false from rfl,
        show (1#3 == 4#3) = false from rfl, show (1#3 == 6#3) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hi_c_ext hi c 0 2, hq]; decide
    · apply lo16_ne_9002_of_cF3
      rw [expandRvc_q2 curMq hi c hq, hf3]
      simp only [show (1#3 == 0#3) = false from rfl, show (1#3 == 2#3) = false from rfl,
        show (1#3 == 4#3) = false from rfl, show (1#3 == 6#3) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hi_c_ext hi c 13 3, hf3]; decide
  · -- f3 = 2, rd = 0
    rw [hf3] at hIll
    simp only [show (2#2 == 0#2) = false from rfl, show (2#2 == 1#2) = false from rfl,
      show (2#2 == 2#2) = true from rfl, show (2#3 == 0#3) = false from rfl,
      show (2#3 == 2#3) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hIll
    apply rvc_illegal_trap_core dec0 pcpi0 curMq hi c
    · rw [stage1_q2 hi c hq]; dsimp only; rw [hf3, hIll]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [expandRvc_q2 curMq hi c hq, hf3]
      simp only [show (2#3 == 0#3) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte, (mq_i_fields _ ((hi ++ c).extractLsb' 15 5) 2#3
        ((hi ++ c).extractLsb' 0 12)).1, base_lo2_12, hq]; decide
    · apply lo16_ne_9002_of_f3
      rw [expandRvc_q2 curMq hi c hq, hf3]
      simp only [show (2#3 == 0#3) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte, (mq_i_fields _ ((hi ++ c).extractLsb' 15 5) 2#3
        ((hi ++ c).extractLsb' 0 12)).2.1]; decide
  · -- f3 = 3
    apply rvc_illegal_trap_core dec0 pcpi0 curMq hi c
    · rw [stage1_q2 hi c hq]; dsimp only; rw [hf3]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [expandRvc_q2 curMq hi c hq, hf3]
      simp only [show (3#3 == 0#3) = false from rfl, show (3#3 == 2#3) = false from rfl,
        show (3#3 == 4#3) = false from rfl, show (3#3 == 6#3) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hi_c_ext hi c 0 2, hq]; decide
    · apply lo16_ne_9002_of_cF3
      rw [expandRvc_q2 curMq hi c hq, hf3]
      simp only [show (3#3 == 0#3) = false from rfl, show (3#3 == 2#3) = false from rfl,
        show (3#3 == 4#3) = false from rfl, show (3#3 == 6#3) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hi_c_ext hi c 13 3, hf3]; decide
  · -- f3 = 4: b12 = 0, rs2 = 0, rd = 0 (c = 0x8002)
    rw [hf3] at hIll
    simp only [show (2#2 == 0#2) = false from rfl, show (2#2 == 1#2) = false from rfl,
      show (2#2 == 2#2) = true from rfl, show (4#3 == 0#3) = false from rfl,
      show (4#3 == 2#3) = false from rfl, show (4#3 == 4#3) = true from rfl,
      Bool.false_eq_true, ↓reduceIte] at hIll
    have ⟨hgb12, hrs2f, hrdf⟩ :
        c.getLsbD 12 = false ∧ (c.extractLsb' 2 5 != 0#5) = false ∧
        (c.extractLsb' 7 5 != 0#5) = false := by
      cases h1 : c.getLsbD 12 <;> cases h2 : (c.extractLsb' 2 5 != 0#5) <;>
        cases h3 : (c.extractLsb' 7 5 != 0#5) <;> simp only [h1, h2, h3] at hIll <;>
        first | exact ⟨rfl, rfl, rfl⟩ | cases hIll
    have hb12 : c.extractLsb' 12 1 = 0#1 := by
      rcases bv1_cases' (c.extractLsb' 12 1) with h | h
      · exact h
      · have : c.getLsbD 12 = true := by rw [← c_b12_bne, h]; rfl
        rw [this] at hgb12; cases hgb12
    have hrs2 : c.extractLsb' 2 5 = 0#5 := by
      by_cases h : c.extractLsb' 2 5 = 0#5
      · exact h
      · have : (c.extractLsb' 2 5 != 0#5) = true := bne_iff_ne.mpr h
        rw [this] at hrs2f; cases hrs2f
    apply rvc_illegal_trap_core dec0 pcpi0 curMq hi c
    · rw [stage1_q2 hi c hq]; dsimp only; rw [hf3, hb12, hrs2, hrdf]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [expandRvc_q2 curMq hi c hq, hf3, hb12, hrs2]
      simp only [show (4#3 == 0#3) = false from rfl, show (4#3 == 2#3) = false from rfl,
        show (0#1 != 0#1) = false from rfl, beq_self_eq_true, Bool.not_false, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte,
        (mq_i_fields 0#12 ((hi ++ c).extractLsb' 15 5) 0#3 ((hi ++ c).extractLsb' 0 12)).1,
        base_lo2_12, hq]; decide
    · apply lo16_ne_9002_of_f3
      rw [expandRvc_q2 curMq hi c hq, hf3, hb12, hrs2]
      simp only [show (4#3 == 0#3) = false from rfl, show (4#3 == 2#3) = false from rfl,
        show (0#1 != 0#1) = false from rfl, beq_self_eq_true, Bool.not_false, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte,
        (mq_i_fields 0#12 ((hi ++ c).extractLsb' 15 5) 0#3 ((hi ++ c).extractLsb' 0 12)).2.1]
      decide
  · -- f3 = 5
    apply rvc_illegal_trap_core dec0 pcpi0 curMq hi c
    · rw [stage1_q2 hi c hq]; dsimp only; rw [hf3]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [expandRvc_q2 curMq hi c hq, hf3]
      simp only [show (5#3 == 0#3) = false from rfl, show (5#3 == 2#3) = false from rfl,
        show (5#3 == 4#3) = false from rfl, show (5#3 == 6#3) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hi_c_ext hi c 0 2, hq]; decide
    · apply lo16_ne_9002_of_cF3
      rw [expandRvc_q2 curMq hi c hq, hf3]
      simp only [show (5#3 == 0#3) = false from rfl, show (5#3 == 2#3) = false from rfl,
        show (5#3 == 4#3) = false from rfl, show (5#3 == 6#3) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hi_c_ext hi c 13 3, hf3]; decide
  · rw [hf3] at hIll; cases hIll
  · -- f3 = 7
    apply rvc_illegal_trap_core dec0 pcpi0 curMq hi c
    · rw [stage1_q2 hi c hq]; dsimp only; rw [hf3]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [expandRvc_q2 curMq hi c hq, hf3]
      simp only [show (7#3 == 0#3) = false from rfl, show (7#3 == 2#3) = false from rfl,
        show (7#3 == 4#3) = false from rfl, show (7#3 == 6#3) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hi_c_ext hi c 0 2, hq]; decide
    · apply lo16_ne_9002_of_cF3
      rw [expandRvc_q2 curMq hi c hq, hf3]
      simp only [show (7#3 == 0#3) = false from rfl, show (7#3 == 2#3) = false from rfl,
        show (7#3 == 4#3) = false from rfl, show (7#3 == 6#3) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hi_c_ext hi c 13 3, hf3]; decide

/-- **Universal Illegal RV32C Trap Theorem (`rvc_illegal_traps`):**
Every 16-bit compressed halfword (`c[1:0] ≠ 3#2`) rejected by `Kraken.RISCV.rvcLegal c = false`
decodes with `instrTrapLive = 1#1`, `instr_ecall_ebreak = 0#1`, and
`PicoFastMul.decodeMulKind pcpi_insn = none` (for arbitrary upper halfword `hi`). -/
theorem rvc_illegal_traps (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (hC : c.extractLsb' 0 2 ≠ 3#2)
    (hIll : Kraken.RISCV.rvcLegal c = false) :
    let out := decodePipe2 dec0 pcpi0 curMq (hi ++ c)
    instrTrapLive out.dec = 1#1 ∧
    out.dec.flow.instr_ecall_ebreak = 0#1 ∧
    PicoFastMul.decodeMulKind out.pcpi_insn = none := by
  rcases bv2_cases (c.extractLsb' 0 2) with hq | hq | hq | hq
  · exact rvc_illegal_q0 dec0 pcpi0 curMq hi c hq hIll
  · exact rvc_illegal_q1 dec0 pcpi0 curMq hi c hq hIll
  · exact rvc_illegal_q2 dec0 pcpi0 curMq hi c hq hIll
  · exact absurd hq hC

/-! ## 6. R96 Compressed-Register Regression Theorems (`picorv32.v` L950-1049) -/

/-- **Illegal `C.SLLI` Regression (`decode_illegal_cslli_clears_regs`):**
When `c[1:0] = 2#2`, `c[15:13] = 0#3`, and `c[12] = 1#1` (illegal `C.SLLI`, e.g. `rs2 = 20`),
`picorv32.v:950-952,1042-1049` and silicon `picorv32_..._120..123` keep `decoded_rd/rs1/rs2 = 0`
(so `cpuregs.raddr2 = 0`, NOT `20`, and `quanta_halt` is not asserted) and trap on `decodePipe2`. -/
theorem decode_illegal_cslli_clears_regs (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (hq : c.extractLsb' 0 2 = 2#2)
    (hf3 : c.extractLsb' 13 3 = 0#3) (hb12 : c.extractLsb' 12 1 = 1#1) :
    let s1 := decodeStage1Live (hi ++ c)
    let out := decodePipe2 dec0 pcpi0 curMq (hi ++ c)
    s1.decoded_rd = 0#5 ∧ s1.decoded_rs1 = 0#5 ∧ s1.decoded_rs2 = 0#5 ∧
    s1.is_alu_reg_imm = 0#1 ∧ s1.compressed_instr = 1#1 ∧
    out.dec.decoded_rs2 = 0#5 ∧ instrTrapLive out.dec = 1#1 := by
  have hs1 : decodeStage1Live (hi ++ c) =
      { instr_lui := 0#1, instr_auipc := 0#1, instr_jal := 0#1, instr_jalr := 0#1
        is_beq_bne_blt_bge_bltu_bgeu := 0#1, is_lb_lh_lw_lbu_lhu := 0#1, is_sb_sh_sw := 0#1
        is_alu_reg_imm := 0#1, is_alu_reg_reg := 0#1
        decoded_imm_j_hi :=
          (c.extractLsb' 12 1 ++ (c.extractLsb' 8 1 ++ (c.extractLsb' 9 2 ++
           (c.extractLsb' 6 1 ++ (c.extractLsb' 7 1 ++ (c.extractLsb' 2 1 ++
           (c.extractLsb' 11 1 ++ c.extractLsb' 3 3))))))).signExtend 31
        decoded_rd := 0#5, decoded_rs1 := 0#5, decoded_rs2 := 0#5, compressed_instr := 1#1 } := by
    rw [stage1_q2 hi c hq, hf3, hb12]; rfl
  have hIll : Kraken.RISCV.rvcLegal c = false := by
    unfold Kraken.RISCV.rvcLegal
    rw [hq, hf3, show c.getLsbD 12 = true by rw [← c_b12_bne, hb12]; rfl]; rfl
  have hTr := (rvc_illegal_traps dec0 pcpi0 curMq hi c (by rw [hq]; decide) hIll).1
  have hRs2 : (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec.decoded_rs2 = 0#5 := by
    have h2 := (decodePipe2_eq dec0 pcpi0 curMq (hi ++ c)).2.2.2.1
    rw [hs1] at h2; exact h2
  dsimp only; rw [hs1]
  exact ⟨rfl, rfl, rfl, rfl, rfl, hRs2, hTr⟩

/-- **Legal `C.SLLI` Phantom-`rs2` Regression (`decode_legal_cslli_phantom_rs2`):**
When `c[12] = 0#1` (legal `C.SLLI`), `decodeStage1Live` drives `decoded_rs2 = c[6:2]` (E2). -/
theorem decode_legal_cslli_phantom_rs2 (hi c : BitVec 16) (hq : c.extractLsb' 0 2 = 2#2)
    (hf3 : c.extractLsb' 13 3 = 0#3) (hb12 : c.extractLsb' 12 1 = 0#1) :
    let s1 := decodeStage1Live (hi ++ c)
    s1.is_alu_reg_imm = 1#1 ∧ s1.decoded_rd = c.extractLsb' 7 5 ∧
    s1.decoded_rs1 = c.extractLsb' 7 5 ∧ s1.decoded_rs2 = c.extractLsb' 2 5 := by
  dsimp only; rw [stage1_q2 hi c hq, hf3, hb12]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Illegal `C.ADDI4SPN` Ungated-Register Regression (`decode_illegal_caddi4spn_sets_regs`):**
When `c[1:0] = 0#2`, `c[15:13] = 0#3`, `c[12:5] = 0#8`, `picorv32.v:960-964` and silicon clear
`is_alu_reg_imm = 0` (trapping) while setting `decoded_rs1 = 2` and `decoded_rd = 8 + c[4:2]`. -/
theorem decode_illegal_caddi4spn_sets_regs (hi c : BitVec 16) (hq : c.extractLsb' 0 2 = 0#2)
    (hf3 : c.extractLsb' 13 3 = 0#3) (hz : c.extractLsb' 5 8 = 0#8) :
    let s1 := decodeStage1Live (hi ++ c)
    s1.is_alu_reg_imm = 0#1 ∧ s1.decoded_rs1 = 2#5 ∧
    s1.decoded_rd = 1#2 ++ c.extractLsb' 2 3 ∧ s1.decoded_rs2 = 0#5 := by
  dsimp only; rw [stage1_q0 hi c hq, hf3, hz]; exact ⟨rfl, rfl, rfl, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.RvcProofs
