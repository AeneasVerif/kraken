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
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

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
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (bv1_and_eq_ofBool bv1_cases bv1_not_eq_ofBool
  bv1_or_eq_ofBool extract_append_eq)

public section

/-! ## 1. BitVec, Associativity & Compressed-Word Field Helpers -/

private theorem bv_app_r {a b c : Nat} (x : BitVec a) (y : BitVec b) (z : BitVec c)
    (h : a + (b + c) = a + b + c := by rfl) :
    ((x ++ y) ++ z : BitVec (a + b + c)) = h ▸ (x ++ (y ++ z)) := by
  have hcast : ∀ {m n : Nat} (e : m = n) (v : BitVec m), e ▸ v = v.cast e := fun e v => by
    cases e; rfl
  rw [hcast h]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases hc : i < c
  · have hbc : i < b + c := Nat.lt_of_lt_of_le hc (Nat.le_add_left c b)
    simp only [hc, hbc, ↓reduceIte]
  · have hge := Nat.le_of_not_lt hc
    by_cases hbc : i < b + c
    · have hlt : i - c < b := (Nat.sub_lt_iff_lt_add hge).mpr hbc
      simp only [hc, hbc, hlt, ↓reduceIte]
    · have hge2 := Nat.le_of_not_lt hbc
      have hnlt : ¬(i - c < b) := Nat.not_lt.mpr ((Nat.le_sub_iff_add_le hge).mpr hge2)
      have hsub : i - c - b = i - (b + c) := by rw [Nat.sub_sub, Nat.add_comm]
      simp only [hc, hbc, hnlt, hsub, ↓reduceIte]

private theorem bv_sext_append_zero4 (x : BitVec 6) :
    (x.signExtend 8 ++ 0#4 : BitVec 12) = (x ++ 0#4 : BitVec 10).signExtend 12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h4 : i < 4
  · have h10 : i < 10 := Nat.lt_trans h4 (by decide)
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_signExtend, h4, hi, h10,
      decide_true, Bool.true_and, ↓reduceIte]
  · have hge4 := Nat.le_of_not_lt h4
    have h8 : i - 4 < 8 := (Nat.sub_lt_iff_lt_add hge4).mpr hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_signExtend, h4, h8, hi,
      decide_true, Bool.true_and, ↓reduceIte]
    by_cases h6 : i - 4 < 6
    · have h10 : i < 10 := (Nat.sub_lt_iff_lt_add hge4).mp h6
      simp only [h6, h10, ↓reduceIte]
    · have h10 : ¬(i < 10) := fun h => h6 ((Nat.sub_lt_iff_lt_add hge4).mpr h)
      simp only [h6, h10, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]
      rfl

private theorem bv_sext_idemp {w1 w2 w3 : Nat} (x : BitVec w1)
    (h1 : 0 < w1) (h12 : w1 ≤ w2) :
    (x.signExtend w2).signExtend w3 = x.signExtend w3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  by_cases hi2 : i < w2
  · simp only [hi2, ↓reduceIte, decide_true, Bool.true_and]
  · have hi1 : ¬(i < w1) := fun h => hi2 (Nat.lt_of_lt_of_le h h12)
    have hw2 : w2 - 1 < w2 := Nat.sub_lt (Nat.lt_of_lt_of_le h1 h12) Nat.zero_lt_one
    simp only [hi2, hi1, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend,
      hw2, decide_true, Bool.true_and]
    by_cases hw : w2 - 1 < w1
    · have heq : w2 - 1 = w1 - 1 :=
        Nat.le_antisymm (Nat.le_sub_one_of_lt hw) (Nat.sub_le_sub_right h12 1)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hw), heq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]

private theorem bv_sext_append_zero1_extract {n m : Nat} (x : BitVec n) (hn : 0 < n) :
    ((x ++ 0#1 : BitVec (n + 1)).signExtend (m + 1)).extractLsb' 1 m = x.signExtend m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm1 : 1 + i < m + 1 := Nat.add_comm 1 m ▸ Nat.add_lt_add_left hi 1
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, hi, hm1, decide_true,
    Bool.true_and]
  by_cases h : i < n
  · have h1 : 1 + i < n + 1 := Nat.add_comm 1 n ▸ Nat.add_lt_add_left h 1
    have hge : ¬(1 + i < 1) := Nat.not_lt.mpr (Nat.le_add_right 1 i)
    simp only [h, h1, hge, ↓reduceIte, BitVec.getLsbD_append, Nat.add_sub_cancel_left]
  · have h1 : ¬(1 + i < n + 1) := fun ht => h (Nat.lt_of_add_lt_add_left (Nat.add_comm n 1 ▸ ht))
    have hge : ¬(n < 1) := Nat.not_lt.mpr hn
    simp only [h, h1, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append,
      Nat.add_sub_cancel, hge]

private theorem bv_sext12_branch (x : BitVec 8) :
    let cb := x.signExtend 12
    (cb.extractLsb' 11 1 ++ (cb.extractLsb' 10 1 ++ (cb.extractLsb' 4 6 ++
      (cb.extractLsb' 0 4 ++ 0#1)))).signExtend 32 =
    (((x ++ 0#1 : BitVec 9).signExtend 13).extractLsb' 1 12 ++ 0#1).signExtend 32 := by
  intro cb
  have h12 : cb.extractLsb' 11 1 ++ (cb.extractLsb' 10 1 ++
      (cb.extractLsb' 4 6 ++ cb.extractLsb' 0 4)) = cb := by
    rw [extract_append_eq cb (s := 0) (a := 6) (b := 4),
      extract_append_eq cb (s := 0) (a := 1) (b := 10),
      extract_append_eq cb (s := 0) (a := 1) (b := 11), bv_extract_self]
  have hL : cb.extractLsb' 11 1 ++ (cb.extractLsb' 10 1 ++
      (cb.extractLsb' 4 6 ++ (cb.extractLsb' 0 4 ++ 0#1))) = cb ++ 0#1 :=
    (show (cb.extractLsb' 11 1 ++ (cb.extractLsb' 10 1 ++
        (cb.extractLsb' 4 6 ++ cb.extractLsb' 0 4))) ++ 0#1 =
        cb.extractLsb' 11 1 ++ (cb.extractLsb' 10 1 ++
        (cb.extractLsb' 4 6 ++ (cb.extractLsb' 0 4 ++ 0#1))) by
      rw [bv_app_r, bv_app_r, bv_app_r]).symm.trans (congrArg (· ++ 0#1) h12)
  rw [hL, bv_sext_append_zero1_extract x (by decide)]

private theorem bv_split_12 (x : BitVec 12) :
    x.extractLsb' 5 7 ++ x.extractLsb' 0 5 = x := by
  rw [extract_append_eq x (s := 0) (a := 7) (b := 5), bv_extract_self]

private theorem bv_addi16_eq (c : BitVec 16) :
    (c.extractLsb' 12 1 ++ (c.extractLsb' 3 2 ++ (c.extractLsb' 5 1 ++
      (c.extractLsb' 2 1 ++ c.extractLsb' 6 1)))).signExtend 8 ++ 0#4 =
    (c.extractLsb' 12 1 ++ (c.extractLsb' 3 2 ++ (c.extractLsb' 5 1 ++
      (c.extractLsb' 2 1 ++ (c.extractLsb' 6 1 ++ 0#4))))).signExtend 12 := by
  rw [bv_sext_append_zero4]; congr 1
  rw [bv_app_r, bv_app_r, bv_app_r, bv_app_r]

private theorem bv_j11_eq (c : BitVec 16) :
    ((c.extractLsb' 12 1 ++ (c.extractLsb' 8 1 ++ (c.extractLsb' 9 2 ++ (c.extractLsb' 6 1 ++
      (c.extractLsb' 7 1 ++ (c.extractLsb' 2 1 ++ (c.extractLsb' 11 1 ++
      c.extractLsb' 3 3)))))) : BitVec 11) ++ 0#1 : BitVec 12) =
    c.extractLsb' 12 1 ++ (c.extractLsb' 8 1 ++ (c.extractLsb' 9 2 ++ (c.extractLsb' 6 1 ++
      (c.extractLsb' 7 1 ++ (c.extractLsb' 2 1 ++ (c.extractLsb' 11 1 ++
      (c.extractLsb' 3 3 ++ 0#1))))))) := by
  rw [bv_app_r, bv_app_r, bv_app_r, bv_app_r, bv_app_r, bv_app_r, bv_app_r]

private theorem bv_b8_eq (c : BitVec 16) :
    ((c.extractLsb' 12 1 ++ (c.extractLsb' 5 2 ++ (c.extractLsb' 2 1 ++
      (c.extractLsb' 10 2 ++ c.extractLsb' 3 2))) : BitVec 8) ++ 0#1 : BitVec 9) =
    c.extractLsb' 12 1 ++ (c.extractLsb' 5 2 ++ (c.extractLsb' 2 1 ++
      (c.extractLsb' 10 2 ++ (c.extractLsb' 3 2 ++ 0#1)))) := by
  rw [bv_app_r, bv_app_r, bv_app_r, bv_app_r]

private theorem c_b12_bne (c : BitVec 16) :
    (c.extractLsb' 12 1 != 0#1) = c.getLsbD 12 := by
  rcases bv1_cases (c.extractLsb' 12 1) with h | h
  · have hb : c.getLsbD 12 = false := by
      have := congrArg (fun x => x.getLsbD 0) h
      simp only [BitVec.getLsbD_extractLsb', show 0 < 1 by decide, decide_true,
        Bool.true_and, Nat.add_zero] at this
      exact this
    rw [h, hb]; rfl
  · have hb : c.getLsbD 12 = true := by
      have := congrArg (fun x => x.getLsbD 0) h
      simp only [BitVec.getLsbD_extractLsb', show 0 < 1 by decide, decide_true,
        Bool.true_and, Nat.add_zero] at this
      exact this
    rw [h, hb]; rfl

private theorem c_immNz_eq (c : BitVec 16) :
    ((c.extractLsb' 12 1 ++ c.extractLsb' 2 5) != 0#6) =
    (c.getLsbD 12 || (c.extractLsb' 2 5 != 0#5)) := by
  rw [← c_b12_bne c]
  rcases bv1_cases (c.extractLsb' 12 1) with h | h
  · rw [h]
    by_cases h2 : c.extractLsb' 2 5 = 0#5
    · rw [h2]; rfl
    · have h6 : (0#1 ++ c.extractLsb' 2 5 : BitVec 6) ≠ 0#6 := fun heq => h2 <| by
        have := congrArg (BitVec.extractLsb' 0 5) heq
        rw [DecodeProofs.bv_extract_append_lo _ _ (by decide), bv_extract_self] at this
        exact this
      rw [bne_iff_ne.mpr h6, bne_iff_ne.mpr h2]; rfl
  · rw [h]
    have h6 : (1#1 ++ c.extractLsb' 2 5 : BitVec 6) ≠ 0#6 := fun heq => by
      have := congrArg (BitVec.extractLsb' 5 1) heq
      rw [DecodeProofs.bv_extract_append_hi _ _ (by decide), show 5 - 5 = 0 by rfl,
        bv_extract_self] at this
      exact absurd this (by decide)
    rw [bne_iff_ne.mpr h6]; rfl

private theorem lo2_ne_op (w : BitVec 32) (h : w.extractLsb' 0 2 ≠ 3#2) :
    (w.extractLsb' 0 7 == 0x73#7) = false ∧
    (w.extractLsb' 0 7 == 0x0f#7) = false ∧
    (w.extractLsb' 0 7 == 0x33#7) = false := by
  have sub : ∀ (k : BitVec 7), k.extractLsb' 0 2 = 3#2 → (w.extractLsb' 0 7 == k) = false := by
    intro k hk; rw [beq_eq_false_iff_ne]; intro heq; apply h
    have := bv_extract_extract w (s1 := 0) (len1 := 7) (s2 := 0) (len2 := 2) (by decide)
    rw [heq, hk] at this; exact this.symm
  exact ⟨sub 0x73#7 rfl, sub 0x0f#7 rfl, sub 0x33#7 rfl⟩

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

private theorem lo16_ne_9002_of_slice {w : BitVec 32} {s len : Nat} (hle : s + len ≤ 16)
    (h : w.extractLsb' s len ≠ (0x9002#16 : BitVec 16).extractLsb' s len) :
    (w.extractLsb' 0 16 == 0x9002#16) = false := by
  rw [beq_eq_false_iff_ne]; intro heq; apply h
  have := bv_extract_extract w (s1 := 0) (len1 := 16) (s2 := s) (len2 := len) hle
  rw [heq, Nat.zero_add] at this; exact this.symm

private theorem lo16_ne_9002_of_lo2 (w : BitVec 32) (h : w.extractLsb' 0 2 ≠ 2#2) :
    (w.extractLsb' 0 16 == 0x9002#16) = false :=
  lo16_ne_9002_of_slice (s := 0) (len := 2) (by decide) h

private theorem lo16_ne_9002_of_f3 (w : BitVec 32) (h : w.extractLsb' 12 3 ≠ 1#3) :
    (w.extractLsb' 0 16 == 0x9002#16) = false :=
  lo16_ne_9002_of_slice (s := 12) (len := 3) (by decide) h

private theorem lo16_ne_9002_of_cF3 (w : BitVec 32) (h : w.extractLsb' 13 3 ≠ 4#3) :
    (w.extractLsb' 0 16 == 0x9002#16) = false :=
  lo16_ne_9002_of_slice (s := 13) (len := 3) (by decide) h

private theorem lo16_ne_9002_of_bit15 (w : BitVec 32) (h : w.extractLsb' 15 1 = 0#1) :
    (w.extractLsb' 0 16 == 0x9002#16) = false :=
  lo16_ne_9002_of_slice (s := 15) (len := 1) (by decide) (by rw [h]; decide)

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

private abbrev idleStepDec (d : PicoDecState) : PicoDecState :=
  { d with
    decoder_trigger := 0#1, decoder_pseudo_trigger := 0#1,
    cls := { d.cls with
      is_lui_auipc_jal :=
        d.flow.instr_lui ||| (d.flow.instr_auipc ||| d.flow.instr_jal)
      is_lui_auipc_jal_jalr_addi_add_sub :=
        d.flow.instr_lui ||| (d.flow.instr_auipc ||| (d.flow.instr_jal |||
        (d.flow.instr_jalr ||| (d.aluImm.instr_addi |||
          (d.aluReg.instr_add ||| d.aluReg.instr_sub)))))
      is_slti_blt_slt :=
        d.aluImm.instr_slti ||| (d.flow.instr_blt ||| d.aluReg.instr_slt)
      is_sltiu_bltu_sltu :=
        d.aluImm.instr_sltiu ||| (d.flow.instr_bltu ||| d.aluReg.instr_sltu)
      is_lbu_lhu_lw :=
        d.mem.instr_lbu ||| (d.mem.instr_lhu ||| d.mem.instr_lw)
      is_compare :=
        d.cls.is_beq_bne_blt_bge_bltu_bgeu |||
        (d.aluImm.instr_slti ||| (d.aluReg.instr_slt |||
          (d.aluImm.instr_sltiu ||| d.aluReg.instr_sltu))) } }

private theorem stepDecodeLive_idle (d : PicoDecState) (pcpi w : BitVec 32)
    (ht : d.decoder_trigger = 0#1) :
    (stepDecodeLive {
      resetn := 1#1, dec := d, pcpi_insn := pcpi, mem_rdata_q := pcpi,
      mem_rdata_latched := w, mem_do_rinst_done := 0#1,
      next_decoder_trigger := 0#1, next_decoder_pseudo := 0#1 }).dec = idleStepDec d := by
  rw [stepDecodeLive_eq]; dsimp only; rw [ht]
  simp only [show (0#1 != 0#1) = false from rfl, show (1#1 != 0#1) = true from rfl,
    Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem rvcDecAgrees_idle_step {d2C d2I d3C d3I : PicoDecState}
    (h : RvcDecAgrees d2C d2I) (hd3C : d3C = idleStepDec d2C) (hd3I : d3I = idleStepDec d2I)
    (hLajEq : d2I.cls.is_lui_auipc_jal =
      d2I.flow.instr_lui ||| (d2I.flow.instr_auipc ||| d2I.flow.instr_jal)) :
    RvcDecAgrees d3C d3I ∧ d3C.cls = d3I.cls := by
  subst hd3C hd3I
  rcases h with ⟨hCmpC, hCmpI, hFl, hMem, hAi, hAr, _, hLd, hSh, hJai, hSt, hBr,
    hCAi, hCAr, _, hRd, hRs1, hRs2, hImm, hImmJ⟩
  have hCls : (idleStepDec d2C).cls = (idleStepDec d2I).cls := by
    dsimp only [idleStepDec]; rw [hFl, hMem, hAi, hAr, hLd, hSh, hJai, hSt, hBr, hCAi, hCAr]
  have hTrC : instrTrapLive (idleStepDec d2C) = instrTrapLive d2C := by
    rw [instrTrapLive_eq, instrTrapLive_eq]
  have hTrI : instrTrapLive (idleStepDec d2I) = instrTrapLive d2I := by
    rw [instrTrapLive_eq, instrTrapLive_eq]
  refine ⟨⟨hCmpC, hCmpI, hFl, hMem, hAi, hAr,
    by rw [hCls], by rw [hCls], by rw [hCls], by rw [hCls],
    by rw [hCls], by rw [hCls], by rw [hCls], by rw [hCls],
    by rw [hTrC, hTrI, instrTrapLive_eq, instrTrapLive_eq, hFl, hMem, hAi, hAr],
    fun ⟨h1, h2, h3⟩ => hRd ⟨h1, h2, hTrI ▸ h3⟩,
    fun ⟨h1, h2⟩ => hRs1 ⟨hLajEq.trans h1, hTrI ▸ h2⟩,
    fun ho => hRs2 ho,
    fun ho => hImm (by
      rcases ho with h1 | h2 | h3 | h4 | h5
      · exact Or.inl (hLajEq.trans h1)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))),
    fun hj => hImmJ hj⟩, hCls⟩

private theorem decodePipe3_dec_eq (dec0 : PicoDecState) (pcpi0 curMq w : BitVec 32) :
    (decodePipe3 dec0 pcpi0 curMq w).dec = idleStepDec (decodePipe2 dec0 pcpi0 curMq w).dec := by
  unfold decodePipe3; dsimp only
  have h2 := decodePipe2_eq dec0 pcpi0 curMq w; dsimp only at h2
  rcases h2 with ⟨_, _, _, _, _, _, ht, _⟩
  exact stepDecodeLive_idle _ _ w ht

private theorem decodePipe2_laj_eq (dec0 : PicoDecState) (pcpi0 curMq w : BitVec 32) :
    let d := (decodePipe2 dec0 pcpi0 curMq w).dec
    d.cls.is_lui_auipc_jal = d.flow.instr_lui ||| (d.flow.instr_auipc ||| d.flow.instr_jal) := by
  have h2 := decodePipe2_eq dec0 pcpi0 curMq w; dsimp only at h2
  rcases h2 with ⟨_, _, _, _, _, _, _, _, _, hFl, _, _, _, hLaj, _⟩
  dsimp only; rw [hFl]; dsimp only; exact hLaj

/-- Helper: any 2-cycle `RvcDecAgrees` lifts to ALL 13 `PicoClassFlags` on `decodePipe3`. -/
theorem rvcDecAgrees_pipe3 (dec0 : PicoDecState) (pcpi0 curMq wC w32 : BitVec 32)
    (h : RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq wC).dec
                      (decodePipe2 dec0 pcpi0 curMq w32).dec) :
    let d3C := (decodePipe3 dec0 pcpi0 curMq wC).dec
    let d3I := (decodePipe3 dec0 pcpi0 curMq w32).dec
    RvcDecAgrees d3C d3I ∧ d3C.cls = d3I.cls :=
  rvcDecAgrees_idle_step h (decodePipe3_dec_eq dec0 pcpi0 curMq wC)
    (decodePipe3_dec_eq dec0 pcpi0 curMq w32) (decodePipe2_laj_eq dec0 pcpi0 curMq w32)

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
    bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_not_eq_ofBool, bv1_ofBool_bne_zero]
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
    bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_not_eq_ofBool, bv1_ofBool_bne_zero]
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
    bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_not_eq_ofBool, bv1_ofBool_bne_zero, Bool.and_assoc]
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
    bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_not_eq_ofBool, bv1_ofBool_bne_zero,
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
    bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_not_eq_ofBool, bv1_ofBool_bne_zero,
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
    bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_not_eq_ofBool, bv1_ofBool_bne_zero,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false, Bool.and_assoc, Bool.or_assoc]
  rfl


/-! ## 4. Unified Stage-2 Equality & Core RV32C ↔ RV32I Agreement Engine -/

private theorem op_lo2_32 {w : BitVec 32} {op : BitVec 7}
    (hop : w.extractLsb' 0 7 = op) (hlo : op.extractLsb' 0 2 = 3#2) :
    w.extractLsb' 0 2 = 3#2 := by
  have := bv_extract_extract w (s1 := 0) (len1 := 7) (s2 := 0) (len2 := 2) (by decide)
  rw [hop, hlo] at this; exact this.symm

private theorem base_lo2_12 (hi c : BitVec 16) :
    ((hi ++ c).extractLsb' 0 12).extractLsb' 0 2 = c.extractLsb' 0 2 := by
  rw [bv_extract_extract (hi ++ c) (by decide),
    DecodeProofs.bv_extract_append_lo_le hi c (by decide)]

private theorem base_lo2_7 (hi c : BitVec 16) :
    ((hi ++ c).extractLsb' 0 7).extractLsb' 0 2 = c.extractLsb' 0 2 := by
  rw [bv_extract_extract (hi ++ c) (by decide),
    DecodeProofs.bv_extract_append_lo_le hi c (by decide)]

private theorem bool_and_congr_r {a : Bool} {b c : Bool} (h : a = true → b = c) :
    (a && b) = (a && c) := by
  cases a with | false => rfl | true => exact h rfl

private def stage2IsEcall (mq : BitVec 32) : Bool :=
  ((mq.extractLsb' 0 7 == 0x73#7) && (mq.extractLsb' 21 11 == 0#11) &&
   (mq.extractLsb' 7 13 == 0#13)) || (mq.extractLsb' 0 16 == 0x9002#16)

private theorem stage2IsEcall_false {mq : BitVec 32}
    (h73 : (mq.extractLsb' 0 7 == 0x73#7) = false)
    (h9 : (mq.extractLsb' 0 16 == 0x9002#16) = false) :
    stage2IsEcall mq = false := by
  unfold stage2IsEcall; rw [h73, h9]; rfl

private def stage2NeedImm (s1 : DecodeStage1Out) (mq : BitVec 32) : Prop :=
  (s1.instr_lui ||| (s1.instr_auipc ||| s1.instr_jal)) = 1#1 ∨
  s1.is_lb_lh_lw_lbu_lhu = 1#1 ∨ s1.is_sb_sh_sw = 1#1 ∨
  s1.is_beq_bne_blt_bge_bltu_bgeu = 1#1 ∨
  BitVec.ofBool ((s1.instr_jalr != 0#1) || ((s1.is_alu_reg_imm != 0#1) &&
    ((mq.extractLsb' 12 3 == 0#3) || (mq.extractLsb' 12 3 == 2#3) ||
     (mq.extractLsb' 12 3 == 3#3) || (mq.extractLsb' 12 3 == 4#3) ||
     (mq.extractLsb' 12 3 == 6#3) || (mq.extractLsb' 12 3 == 7#3)))) = 1#1

private def stage2ImmVal (s1 : DecodeStage1Out) (immJHi : BitVec 31) (mq : BitVec 32) :
    BitVec 32 :=
  if s1.instr_jal != 0#1 then immJHi ++ 0#1
  else if (s1.instr_lui != 0#1) || (s1.instr_auipc != 0#1) then mq.extractLsb' 12 20 ++ 0#12
  else if (s1.instr_jalr != 0#1) || (s1.is_lb_lh_lw_lbu_lhu != 0#1) ||
      (s1.is_alu_reg_imm != 0#1) then (mq.extractLsb' 20 12).signExtend 32
  else if s1.is_beq_bne_blt_bge_bltu_bgeu != 0#1 then
    (mq.extractLsb' 31 1 ++ (mq.extractLsb' 7 1 ++ (mq.extractLsb' 25 6 ++
      (mq.extractLsb' 8 4 ++ 0#1)))).signExtend 32
  else if s1.is_sb_sh_sw != 0#1 then (mq.extractLsb' 25 7 ++ mq.extractLsb' 7 5).signExtend 32
  else 0#32

private def stage1CtrlEq (a b : DecodeStage1Out) : Prop :=
  a.instr_lui = b.instr_lui ∧ a.instr_auipc = b.instr_auipc ∧
  a.instr_jal = b.instr_jal ∧ a.instr_jalr = b.instr_jalr ∧
  a.is_beq_bne_blt_bge_bltu_bgeu = b.is_beq_bne_blt_bge_bltu_bgeu ∧
  a.is_lb_lh_lw_lbu_lhu = b.is_lb_lh_lw_lbu_lhu ∧
  a.is_sb_sh_sw = b.is_sb_sh_sw ∧
  a.is_alu_reg_imm = b.is_alu_reg_imm ∧
  a.is_alu_reg_reg = b.is_alu_reg_reg

private theorem stage2_eq_of_inputs (s1C s1I : DecodeStage1Out) (mqC mqI : BitVec 32)
    (hCtrl : stage1CtrlEq s1C s1I)
    (hEc : stage2IsEcall mqC = stage2IsEcall mqI)
    (hFnC : (mqC.extractLsb' 0 7 == 0x0f#7) = false)
    (hFnI : (mqI.extractLsb' 0 7 == 0x0f#7) = false)
    (hF3 : (s1I.is_beq_bne_blt_bge_bltu_bgeu != 0#1) = true ∨
           (s1I.is_lb_lh_lw_lbu_lhu != 0#1) = true ∨
           (s1I.is_sb_sh_sw != 0#1) = true ∨
           (s1I.is_alu_reg_imm != 0#1) = true ∨
           (s1I.is_alu_reg_reg != 0#1) = true →
           mqC.extractLsb' 12 3 = mqI.extractLsb' 12 3)
    (hF7 : ((s1I.is_alu_reg_imm != 0#1) = true ∧
            (mqI.extractLsb' 12 3 = 1#3 ∨ mqI.extractLsb' 12 3 = 5#3)) ∨
           (s1I.is_alu_reg_reg != 0#1) = true →
           mqC.extractLsb' 25 7 = mqI.extractLsb' 25 7)
    (hImm : stage2NeedImm s1I mqI →
      stage2ImmVal s1I s1C.decoded_imm_j_hi mqC = stage2ImmVal s1I s1I.decoded_imm_j_hi mqI) :
    let s2C := decodeStage2Live (mkStage1Dec s1C) mqC
    let s2I := decodeStage2Live (mkStage1Dec s1I) mqI
    s2C.instr_beq = s2I.instr_beq ∧ s2C.instr_bne = s2I.instr_bne ∧
    s2C.instr_blt = s2I.instr_blt ∧ s2C.instr_bge = s2I.instr_bge ∧
    s2C.instr_bltu = s2I.instr_bltu ∧ s2C.instr_bgeu = s2I.instr_bgeu ∧
    s2C.instr_ecall_ebreak = s2I.instr_ecall_ebreak ∧ s2C.instr_fence = s2I.instr_fence ∧
    s2C.mem = s2I.mem ∧ s2C.aluImm = s2I.aluImm ∧ s2C.aluReg = s2I.aluReg ∧
    s2C.is_slli_srli_srai = s2I.is_slli_srli_srai ∧
    s2C.is_jalr_addi_slti_sltiu_xori_ori_andi = s2I.is_jalr_addi_slti_sltiu_xori_ori_andi ∧
    ((s1I.instr_lui ||| (s1I.instr_auipc ||| s1I.instr_jal)) = 1#1 ∨
      s1I.is_lb_lh_lw_lbu_lhu = 1#1 ∨ s1I.is_sb_sh_sw = 1#1 ∨
      s1I.is_beq_bne_blt_bge_bltu_bgeu = 1#1 ∨
      s2I.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1 →
      s2C.decoded_imm = s2I.decoded_imm) := by
  rcases hCtrl with ⟨hLui, hAui, hJal, hJalr, hBr, hLd, hSt, hAi, hAr⟩
  rcases s1C with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, cJ, cRd, cRs1, cRs2, cCmp⟩
  rcases s1I with ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, iJ, iRd, iRs1, iRs2, iCmp⟩
  dsimp only at *
  subst hLui hAui hJal hJalr hBr hLd hSt hAi hAr
  have hBrK : ∀ k : BitVec 3,
      ((c5 != 0#1) && (mqC.extractLsb' 12 3 == k)) =
      ((c5 != 0#1) && (mqI.extractLsb' 12 3 == k)) := fun k =>
    bool_and_congr_r fun h => by rw [hF3 (Or.inl h)]
  have hLdK : ∀ k : BitVec 3,
      ((c6 != 0#1) && (mqC.extractLsb' 12 3 == k)) =
      ((c6 != 0#1) && (mqI.extractLsb' 12 3 == k)) := fun k =>
    bool_and_congr_r fun h => by rw [hF3 (Or.inr (Or.inl h))]
  have hStK : ∀ k : BitVec 3,
      ((c7 != 0#1) && (mqC.extractLsb' 12 3 == k)) =
      ((c7 != 0#1) && (mqI.extractLsb' 12 3 == k)) := fun k =>
    bool_and_congr_r fun h => by rw [hF3 (Or.inr (Or.inr (Or.inl h)))]
  have hAiK : ∀ k : BitVec 3,
      ((c8 != 0#1) && (mqC.extractLsb' 12 3 == k)) =
      ((c8 != 0#1) && (mqI.extractLsb' 12 3 == k)) := fun k =>
    bool_and_congr_r fun h => by rw [hF3 (Or.inr (Or.inr (Or.inr (Or.inl h))))]
  have hShK : ∀ (k : BitVec 3) (fk : BitVec 7), (k = 1#3 ∨ k = 5#3) →
      ((c8 != 0#1) && (mqC.extractLsb' 12 3 == k) && (mqC.extractLsb' 25 7 == fk)) =
      ((c8 != 0#1) && (mqI.extractLsb' 12 3 == k) && (mqI.extractLsb' 25 7 == fk)) :=
    fun k fk hk => by
    rw [hAiK k]
    exact bool_and_congr_r fun h => by
      have ⟨hai, hf⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [hF7 (Or.inl ⟨hai, (eq_of_beq hf) ▸ hk⟩)]
  have hArK : ∀ (k : BitVec 3) (fk : BitVec 7),
      ((c9 != 0#1) && (mqC.extractLsb' 12 3 == k) && (mqC.extractLsb' 25 7 == fk)) =
      ((c9 != 0#1) && (mqI.extractLsb' 12 3 == k) && (mqI.extractLsb' 25 7 == fk)) := fun k fk => by
    have hf3 : ((c9 != 0#1) && (mqC.extractLsb' 12 3 == k)) =
        ((c9 != 0#1) && (mqI.extractLsb' 12 3 == k)) :=
      bool_and_congr_r fun h => by rw [hF3 (Or.inr (Or.inr (Or.inr (Or.inr h))))]
    rw [hf3]
    exact bool_and_congr_r fun h => by
      rw [hF7 (Or.inr (Bool.and_eq_true _ _ |>.mp h).1)]
  have hSlli := hShK 1#3 0#7 (Or.inl rfl)
  have hSrli := hShK 5#3 0#7 (Or.inr rfl)
  have hSrai := hShK 5#3 0x20#7 (Or.inr rfl)
  have hJai :
      ((c8 != 0#1) && ((mqC.extractLsb' 12 3 == 0#3) ||
        (mqC.extractLsb' 12 3 == 2#3) || (mqC.extractLsb' 12 3 == 3#3) ||
        (mqC.extractLsb' 12 3 == 4#3) || (mqC.extractLsb' 12 3 == 6#3) ||
        (mqC.extractLsb' 12 3 == 7#3))) =
      ((c8 != 0#1) && ((mqI.extractLsb' 12 3 == 0#3) ||
        (mqI.extractLsb' 12 3 == 2#3) || (mqI.extractLsb' 12 3 == 3#3) ||
        (mqI.extractLsb' 12 3 == 4#3) || (mqI.extractLsb' 12 3 == 6#3) ||
        (mqI.extractLsb' 12 3 == 7#3))) :=
    bool_and_congr_r fun h => by rw [hF3 (Or.inr (Or.inr (Or.inr (Or.inl h))))]
  unfold stage2IsEcall at hEc
  rw [decodeStage2Live_eq, decodeStage2Live_eq]
  dsimp only [mkStage1Dec]
  rw [hEc, hFnC, hFnI]
  exact ⟨congrArg BitVec.ofBool (hBrK 0#3), congrArg BitVec.ofBool (hBrK 1#3),
    congrArg BitVec.ofBool (hBrK 4#3), congrArg BitVec.ofBool (hBrK 5#3),
    congrArg BitVec.ofBool (hBrK 6#3), congrArg BitVec.ofBool (hBrK 7#3),
    rfl, rfl,
    by rw [hLdK 0#3, hLdK 1#3, hLdK 2#3, hLdK 4#3, hLdK 5#3, hStK 0#3, hStK 1#3, hStK 2#3],
    by rw [hSlli, hSrli, hSrai, hAiK 0#3, hAiK 2#3, hAiK 3#3, hAiK 4#3, hAiK 6#3, hAiK 7#3],
    by rw [hArK 0#3 0#7, hArK 0#3 0x20#7, hArK 1#3 0#7, hArK 2#3 0#7, hArK 3#3 0#7,
           hArK 4#3 0#7, hArK 5#3 0#7, hArK 5#3 0x20#7, hArK 6#3 0#7, hArK 7#3 0#7],
    by rw [hSlli, hSrli, hSrai],
    by rw [hJai], hImm⟩

private abbrev mkS1 (lui aui jal jalr br ld st ai ar : BitVec 1)
    (rd rs1 rs2 : BitVec 5) (immJ : BitVec 31) : DecodeStage1Out :=
  { instr_lui := lui, instr_auipc := aui, instr_jal := jal, instr_jalr := jalr
    is_beq_bne_blt_bge_bltu_bgeu := br, is_lb_lh_lw_lbu_lhu := ld, is_sb_sh_sw := st
    is_alu_reg_imm := ai, is_alu_reg_reg := ar, decoded_imm_j_hi := immJ
    decoded_rd := rd, decoded_rs1 := rs1, decoded_rs2 := rs2, compressed_instr := 1#1 }

private abbrev mkS1_32 (lui aui jal jalr br ld st ai ar : BitVec 1)
    (rd rs1 rs2 : BitVec 5) (immJ : BitVec 31) : DecodeStage1Out :=
  { instr_lui := lui, instr_auipc := aui, instr_jal := jal, instr_jalr := jalr
    is_beq_bne_blt_bge_bltu_bgeu := br, is_lb_lh_lw_lbu_lhu := ld, is_sb_sh_sw := st
    is_alu_reg_imm := ai, is_alu_reg_reg := ar, decoded_imm_j_hi := immJ
    decoded_rd := rd, decoded_rs1 := rs1, decoded_rs2 := rs2, compressed_instr := 0#1 }

private theorem rvc_agrees_mkS1 (dec0 : PicoDecState) (pcpi0 curMq wC w32 mqC : BitVec 32)
    (lui aui jal jalr br ld st ai ar : BitVec 1)
    (rdC rs1C rs2C rdI rs1I rs2I : BitVec 5) (immJC immJI : BitVec 31)
    (h32 : w32.extractLsb' 0 2 = 3#2)
    (hS1C : decodeStage1Live wC = mkS1 lui aui jal jalr br ld st ai ar rdC rs1C rs2C immJC)
    (hS1I : decodeStage1Live w32 = mkS1_32 lui aui jal jalr br ld st ai ar rdI rs1I rs2I immJI)
    (hMqC : expandRvcMemLive curMq wC 1#1 1#1 1#1 = mqC)
    (hEc : stage2IsEcall mqC = stage2IsEcall w32)
    (hFnC : (mqC.extractLsb' 0 7 == 0x0f#7) = false)
    (hFnI : (w32.extractLsb' 0 7 == 0x0f#7) = false)
    (hF3 : (br != 0#1) = true ∨ (ld != 0#1) = true ∨ (st != 0#1) = true ∨
      (ai != 0#1) = true ∨ (ar != 0#1) = true →
      mqC.extractLsb' 12 3 = w32.extractLsb' 12 3)
    (hF7 : ((ai != 0#1) = true ∧ (w32.extractLsb' 12 3 = 1#3 ∨ w32.extractLsb' 12 3 = 5#3)) ∨
      (ar != 0#1) = true → mqC.extractLsb' 25 7 = w32.extractLsb' 25 7)
    (hRd : st = 0#1 ∧ br = 0#1 ∧ instrTrapLive (decodePipe2 dec0 pcpi0 curMq w32).dec = 0#1 →
      rdC = rdI)
    (hRs1 : (lui ||| (aui ||| jal)) = 0#1 ∧
      instrTrapLive (decodePipe2 dec0 pcpi0 curMq w32).dec = 0#1 → rs1C = rs1I)
    (hRs2 : st = 1#1 ∨ br = 1#1 ∨ ar = 1#1 ∨
      (ai = 1#1 ∧ (w32.extractLsb' 12 3 = 1#3 ∨ w32.extractLsb' 12 3 = 5#3)) → rs2C = rs2I)
    (hImm : stage2NeedImm (mkS1_32 lui aui jal jalr br ld st ai ar rdI rs1I rs2I immJI) w32 →
      stage2ImmVal (mkS1_32 lui aui jal jalr br ld st ai ar rdI rs1I rs2I immJI) immJC mqC =
      stage2ImmVal (mkS1_32 lui aui jal jalr br ld st ai ar rdI rs1I rs2I immJI) immJI w32)
    (hImmJ : jal = 1#1 → immJC = immJI) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq wC).dec
                 (decodePipe2 dec0 pcpi0 curMq w32).dec := by
  have hExp32 : expandRvcMemLive curMq w32 1#1 1#1 1#1 = w32 :=
    expandRvcMemLive_word32 curMq w32 1#1 1#1 h32
  have hpC := decodePipe2_eq dec0 pcpi0 curMq wC
  have hpI := decodePipe2_eq dec0 pcpi0 curMq w32
  dsimp only at hpC hpI
  rw [hS1C, hMqC] at hpC; rw [hS1I, hExp32] at hpI
  have hS2 := stage2_eq_of_inputs
    (mkS1 lui aui jal jalr br ld st ai ar rdC rs1C rs2C immJC)
    (mkS1_32 lui aui jal jalr br ld st ai ar rdI rs1I rs2I immJI) mqC w32
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hEc hFnC hFnI hF3 hF7 hImm
  have hShImp :
      (decodeStage2Live (mkStage1Dec (mkS1_32 lui aui jal jalr br ld st ai ar rdI rs1I rs2I immJI))
        w32).is_slli_srli_srai = 1#1 →
      ai = 1#1 ∧ (w32.extractLsb' 12 3 = 1#3 ∨ w32.extractLsb' 12 3 = 5#3) := by
    rw [decodeStage2Live_eq]; dsimp only [mkStage1Dec]; intro hs
    rcases bv1_cases ai with rfl | rfl
    · cases hs
    · refine ⟨rfl, ?_⟩
      cases hf1 : (w32.extractLsb' 12 3 == 1#3)
      · cases hf5 : (w32.extractLsb' 12 3 == 5#3)
        · rw [hf1, hf5] at hs; cases hs
        · exact Or.inr (eq_of_beq hf5)
      · exact Or.inl (eq_of_beq hf1)
  rcases hpC with ⟨_, hCRd, hCRs1, hCRs2, hCImm, hCImmJ, _, _, hCCmp, hCFl, hCMem, hCAi, hCAr,
    hCLaj, hCLd, hCSh, hCJai, hCSt, hCBr, hCCAi, hCCAr⟩
  rcases hpI with ⟨_, hIRd, hIRs1, hIRs2, hIImm, hIImmJ, _, _, hICmp, hIFl, hIMem, hIAi, hIAr,
    hILaj, hILd, hISh, hIJai, hISt, hIBr, hICAi, hICAr⟩
  rcases hS2 with ⟨hBeq, hBne, hBlt, hBge, hBltu, hBgeu, hEcb, hFnc, hMem, hAi2, hAr2,
    hSh2, hJai2, hImm2⟩
  have hFlEq : (decodePipe2 dec0 pcpi0 curMq wC).dec.flow =
      (decodePipe2 dec0 pcpi0 curMq w32).dec.flow := by
    rw [hCFl, hIFl, hBeq, hBne, hBlt, hBge, hBltu, hBgeu, hEcb, hFnc]
  have hMemEq : (decodePipe2 dec0 pcpi0 curMq wC).dec.mem =
      (decodePipe2 dec0 pcpi0 curMq w32).dec.mem := by rw [hCMem, hIMem, hMem]
  have hAiEq : (decodePipe2 dec0 pcpi0 curMq wC).dec.aluImm =
      (decodePipe2 dec0 pcpi0 curMq w32).dec.aluImm := by rw [hCAi, hIAi, hAi2]
  have hArEq : (decodePipe2 dec0 pcpi0 curMq wC).dec.aluReg =
      (decodePipe2 dec0 pcpi0 curMq w32).dec.aluReg := by rw [hCAr, hIAr, hAr2]
  refine ⟨hCCmp, hICmp, hFlEq, hMemEq, hAiEq, hArEq,
    by rw [hCLaj, hILaj], by rw [hCLd, hILd], by rw [hCSh, hISh, hSh2],
    by rw [hCJai, hIJai, hJai2], by rw [hCSt, hISt], by rw [hCBr, hIBr],
    by rw [hCCAi, hICAi], by rw [hCCAr, hICAr],
    by rw [instrTrapLive_eq, instrTrapLive_eq, hFlEq, hMemEq, hAiEq, hArEq],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨h1, h2, h3⟩; rw [hISt] at h1; rw [hIBr] at h2
    rw [hCRd, hIRd]; exact hRd ⟨h1, h2, h3⟩
  · intro ⟨h1, h2⟩; rw [hILaj] at h1; rw [hCRs1, hIRs1]; exact hRs1 ⟨h1, h2⟩
  · intro ho; rw [hISt, hIBr, hICAr, hISh] at ho; rw [hCRs2, hIRs2]
    rcases ho with h | h | h | h
    · exact hRs2 (Or.inl h)
    · exact hRs2 (Or.inr (Or.inl h))
    · exact hRs2 (Or.inr (Or.inr (Or.inl h)))
    · exact hRs2 (Or.inr (Or.inr (Or.inr (hShImp h))))
  · intro ho; rw [hILaj, hILd, hISt, hIBr, hIJai] at ho
    rw [hCImm, hIImm]; exact hImm2 ho
  · intro hj; rw [hIFl] at hj; rw [hCImmJ, hIImmJ]; exact hImmJ hj

private theorem stage1_word32_mkS1 {w : BitVec 32} {op : BitVec 7}
    {rd rs1 rs2 : BitVec 5} {immJ : BitVec 31}
    (hop : w.extractLsb' 0 7 = op) (hlo : op.extractLsb' 0 2 = 3#2)
    (hf3 : op = 0x67#7 → w.extractLsb' 12 3 = 0#3)
    (hrd : w.extractLsb' 7 5 = rd) (hrs1 : w.extractLsb' 15 5 = rs1)
    (hrs2 : w.extractLsb' 20 5 = rs2)
    (himmJ : (w.extractLsb' 31 1 ++ (w.extractLsb' 12 8 ++
      (w.extractLsb' 20 1 ++ w.extractLsb' 21 10))).signExtend 31 = immJ) :
    decodeStage1Live w =
      mkS1_32 (BitVec.ofBool (op == 0x37#7)) (BitVec.ofBool (op == 0x17#7))
        (BitVec.ofBool (op == 0x6f#7)) (BitVec.ofBool (op == 0x67#7))
        (BitVec.ofBool (op == 0x63#7)) (BitVec.ofBool (op == 0x03#7))
        (BitVec.ofBool (op == 0x23#7)) (BitVec.ofBool (op == 0x13#7))
        (BitVec.ofBool (op == 0x33#7)) rd rs1 rs2 immJ := by
  have h32 := op_lo2_32 hop hlo
  rw [decodeStage1Live_word32 w h32]; dsimp only; rw [hop, hrd, hrs1, hrs2, himmJ]
  cases heq : (op == 0x67#7)
  · rfl
  · rw [hf3 (eq_of_beq heq)]; rfl

private theorem stage2ImmVal_jal {s1 : DecodeStage1Out} {immJHi : BitVec 31} {mq : BitVec 32}
    (hJ : s1.instr_jal = 1#1) : stage2ImmVal s1 immJHi mq = immJHi ++ 0#1 := by
  unfold stage2ImmVal; rw [hJ]; rfl

private theorem stage2ImmVal_lui {s1 : DecodeStage1Out} {immJHi : BitVec 31} {mq : BitVec 32}
    (hJ : s1.instr_jal = 0#1) (hL : s1.instr_lui = 1#1) :
    stage2ImmVal s1 immJHi mq = mq.extractLsb' 12 20 ++ 0#12 := by
  unfold stage2ImmVal; rw [hJ, hL]; rfl

private theorem stage2ImmVal_i {s1 : DecodeStage1Out} {immJHi : BitVec 31} {mq : BitVec 32}
    (hJ : s1.instr_jal = 0#1) (hL : s1.instr_lui = 0#1) (hA : s1.instr_auipc = 0#1)
    (hI : ((s1.instr_jalr != 0#1) || (s1.is_lb_lh_lw_lbu_lhu != 0#1) ||
      (s1.is_alu_reg_imm != 0#1)) = true) :
    stage2ImmVal s1 immJHi mq = (mq.extractLsb' 20 12).signExtend 32 := by
  unfold stage2ImmVal; rw [hJ, hL, hA, hI]; rfl

private theorem stage2ImmVal_br {s1 : DecodeStage1Out} {immJHi : BitVec 31} {mq : BitVec 32}
    (hJ : s1.instr_jal = 0#1) (hL : s1.instr_lui = 0#1) (hA : s1.instr_auipc = 0#1)
    (hJr : s1.instr_jalr = 0#1) (hLd : s1.is_lb_lh_lw_lbu_lhu = 0#1)
    (hAi : s1.is_alu_reg_imm = 0#1) (hBr : s1.is_beq_bne_blt_bge_bltu_bgeu = 1#1) :
    stage2ImmVal s1 immJHi mq =
      (mq.extractLsb' 31 1 ++ (mq.extractLsb' 7 1 ++ (mq.extractLsb' 25 6 ++
        (mq.extractLsb' 8 4 ++ 0#1)))).signExtend 32 := by
  unfold stage2ImmVal; rw [hJ, hL, hA, hJr, hLd, hAi, hBr]; rfl

private theorem stage2ImmVal_st {s1 : DecodeStage1Out} {immJHi : BitVec 31} {mq : BitVec 32}
    (hJ : s1.instr_jal = 0#1) (hL : s1.instr_lui = 0#1) (hA : s1.instr_auipc = 0#1)
    (hJr : s1.instr_jalr = 0#1) (hLd : s1.is_lb_lh_lw_lbu_lhu = 0#1)
    (hAi : s1.is_alu_reg_imm = 0#1) (hBr : s1.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
    (hSt : s1.is_sb_sh_sw = 1#1) :
    stage2ImmVal s1 immJHi mq = (mq.extractLsb' 25 7 ++ mq.extractLsb' 7 5).signExtend 32 := by
  unfold stage2ImmVal; rw [hJ, hL, hA, hJr, hLd, hAi, hBr, hSt]; rfl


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

private theorem mq_r_ne9002_lo2 (f7 : BitVec 7) (hi c : BitVec 16) (f3 : BitVec 3)
    (hq2 : c.extractLsb' 0 2 ≠ 2#2) :
    ((f7 ++ ((hi ++ c).extractLsb' 15 10 ++
      (f3 ++ (hi ++ c).extractLsb' 0 12))).extractLsb' 0 16 == 0x9002#16) = false := by
  let mq := f7 ++ ((hi ++ c).extractLsb' 15 10 ++ (f3 ++ (hi ++ c).extractLsb' 0 12))
  have hlo2 := (mq_r_fields f7 ((hi ++ c).extractLsb' 15 10) f3 ((hi ++ c).extractLsb' 0 12)).1
  rw [base_lo2_12] at hlo2
  exact lo16_ne_9002_of_lo2 mq (by rw [hlo2]; exact hq2)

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
  have h9002 := lo16_ne_9002_of_f3 mq (by rw [hmf3]; decide)
  exact ⟨h73, h0f, h9002, hmf3, by rw [hm25, hm75, bv_split_12]⟩

private theorem rvc_agrees_aluImm (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (rd rs1 rs2 : BitVec 5) (immJ : BitVec 31)
    (f3 : BitVec 3) (imm12 : BitVec 12) (hf3 : f3 = 0#3 ∨ f3 = 7#3)
    (hS1 : decodeStage1Live (hi ++ c) = mkS1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 1#1 0#1 rd rs1 rs2 immJ)
    (hMq : expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1 =
      imm12 ++ ((hi ++ c).extractLsb' 15 5 ++ (f3 ++ (hi ++ c).extractLsb' 0 12)))
    (hq3 : c.extractLsb' 0 2 ≠ 3#2) (h9 : c.extractLsb' 0 2 ≠ 2#2 ∨ f3 ≠ 1#3) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq (encI imm12 rs1 f3 rd opImm)).dec := by
  have ⟨h73, h0f, h9002, hmf3, hmimm⟩ := mq_i_hyps imm12 hi c f3 hq3 h9
  have ⟨hop, hrd3, hf3', hrs13, himm3, _, _⟩ := encI_fields imm12 rs1 f3 rd opImm
  have h32 := op_lo2_32 hop rfl
  have h9I := lo16_ne_9002_of_lo2 _ (by rw [h32]; decide)
  exact rvc_agrees_mkS1 dec0 pcpi0 curMq (hi ++ c) _ _
    0#1 0#1 0#1 0#1 0#1 0#1 0#1 1#1 0#1 rd rs1 rs2 rd rs1 _ immJ _ h32 hS1
    (stage1_word32_mkS1 hop rfl (fun h => nomatch h) hrd3 hrs13 rfl rfl) hMq
    ((stage2IsEcall_false h73 h9002).trans (stage2IsEcall_false (by rw [hop]; rfl) h9I).symm)
    h0f (by rw [hop]; rfl) (fun _ => hmf3.trans hf3'.symm)
    (fun h => by
      rw [hf3'] at h
      rcases h with ⟨_, h1 | h5⟩ | hAr
      · rcases hf3 with rfl | rfl <;> cases h1
      · rcases hf3 with rfl | rfl <;> cases h5
      · cases hAr)
    (fun _ => rfl) (fun _ => rfl)
    (fun h => by
      rw [hf3'] at h
      rcases h with h | h | h | ⟨_, h | h⟩
      · cases h
      · cases h
      · cases h
      · rcases hf3 with rfl | rfl <;> cases h
      · rcases hf3 with rfl | rfl <;> cases h)
    (fun _ => by rw [stage2ImmVal_i rfl rfl rfl rfl, stage2ImmVal_i rfl rfl rfl rfl, hmimm, himm3])
    (fun h => nomatch h)

private theorem rvc_agrees_load (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (rd rs1 rs2 : BitVec 5) (immJ : BitVec 31) (imm12 : BitVec 12)
    (hS1 : decodeStage1Live (hi ++ c) = mkS1 0#1 0#1 0#1 0#1 0#1 1#1 0#1 0#1 0#1 rd rs1 rs2 immJ)
    (hMq : expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1 =
      imm12 ++ ((hi ++ c).extractLsb' 15 5 ++ (2#3 ++ (hi ++ c).extractLsb' 0 12)))
    (hq3 : c.extractLsb' 0 2 ≠ 3#2) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq (encI imm12 rs1 2#3 rd opLoad)).dec := by
  have ⟨h73, h0f, h9002, hmf3, hmimm⟩ := mq_i_hyps imm12 hi c 2#3 hq3 (Or.inr (by decide))
  have ⟨hop, hrd3, hf3', hrs13, himm3, _, _⟩ := encI_fields imm12 rs1 2#3 rd opLoad
  have h32 := op_lo2_32 hop rfl
  have h9I := lo16_ne_9002_of_lo2 _ (by rw [h32]; decide)
  exact rvc_agrees_mkS1 dec0 pcpi0 curMq (hi ++ c) _ _
    0#1 0#1 0#1 0#1 0#1 1#1 0#1 0#1 0#1 rd rs1 rs2 rd rs1 _ immJ _ h32 hS1
    (stage1_word32_mkS1 hop rfl (fun h => nomatch h) hrd3 hrs13 rfl rfl) hMq
    ((stage2IsEcall_false h73 h9002).trans (stage2IsEcall_false (by rw [hop]; rfl) h9I).symm)
    h0f (by rw [hop]; rfl) (fun _ => hmf3.trans hf3'.symm)
    (fun h => by rcases h with ⟨h, _⟩ | h <;> cases h)
    (fun _ => rfl) (fun _ => rfl)
    (fun h => by rcases h with h | h | h | ⟨h, _⟩ <;> cases h)
    (fun _ => by rw [stage2ImmVal_i rfl rfl rfl rfl, stage2ImmVal_i rfl rfl rfl rfl, hmimm, himm3])
    (fun h => nomatch h)

private theorem rvc_agrees_store (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (rd rs1 rs2 : BitVec 5) (immJ : BitVec 31) (imm12 : BitVec 12)
    (hS1 : decodeStage1Live (hi ++ c) = mkS1 0#1 0#1 0#1 0#1 0#1 0#1 1#1 0#1 0#1 rd rs1 rs2 immJ)
    (hMq : expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1 =
      imm12.extractLsb' 5 7 ++ ((hi ++ c).extractLsb' 15 10 ++
        (2#3 ++ (imm12.extractLsb' 0 5 ++ (hi ++ c).extractLsb' 0 7))))
    (hq3 : c.extractLsb' 0 2 ≠ 3#2) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq (encS imm12 rs2 rs1 2#3 opStore)).dec := by
  have ⟨h73, h0f, h9002, hmf3, hmimm⟩ := mq_s_hyps imm12 hi c hq3
  have ⟨hop, hf3', hrs13, hrs23, himmS⟩ := encS_fields imm12 rs2 rs1 2#3 opStore
  have h32 := op_lo2_32 hop rfl
  have h9I := lo16_ne_9002_of_lo2 _ (by rw [h32]; decide)
  exact rvc_agrees_mkS1 dec0 pcpi0 curMq (hi ++ c) _ _
    0#1 0#1 0#1 0#1 0#1 0#1 1#1 0#1 0#1 rd rs1 rs2 _ rs1 rs2 immJ _ h32 hS1
    (stage1_word32_mkS1 hop rfl (fun h => nomatch h) rfl hrs13 hrs23 rfl) hMq
    ((stage2IsEcall_false h73 h9002).trans (stage2IsEcall_false (by rw [hop]; rfl) h9I).symm)
    h0f (by rw [hop]; rfl) (fun _ => hmf3.trans hf3'.symm)
    (fun h => by rcases h with ⟨h, _⟩ | h <;> cases h)
    (fun h => nomatch h.1) (fun _ => rfl) (fun _ => rfl)
    (fun _ => by
      rw [stage2ImmVal_st rfl rfl rfl rfl rfl rfl rfl rfl,
        stage2ImmVal_st rfl rfl rfl rfl rfl rfl rfl rfl, hmimm, himmS])
    (fun h => nomatch h)

private theorem rvc_agrees_lui (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (rd rs1 rs2 : BitVec 5) (immJ : BitVec 31) (imm20 : BitVec 20)
    (hS1 : decodeStage1Live (hi ++ c) = mkS1 1#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 rd rs1 rs2 immJ)
    (hMq : expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1 = imm20 ++ (hi ++ c).extractLsb' 0 12)
    (hq : c.extractLsb' 0 2 = 1#2) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq (encU imm20 rd opLui)).dec := by
  have ⟨hlo2, hmimm⟩ := mq_u_fields imm20 ((hi ++ c).extractLsb' 0 12)
  rw [base_lo2_12, hq] at hlo2
  have ⟨h73, h0f, _⟩ := lo2_ne_op_of_eq hlo2 (by decide)
  have h9002 := lo16_ne_9002_of_lo2 (imm20 ++ (hi ++ c).extractLsb' 0 12) (by rw [hlo2]; decide)
  have ⟨hop, hrd3, himm3⟩ := encU_fields imm20 rd opLui
  have h32 := op_lo2_32 hop rfl
  have h9I := lo16_ne_9002_of_lo2 _ (by rw [h32]; decide)
  exact rvc_agrees_mkS1 dec0 pcpi0 curMq (hi ++ c) _ _
    1#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 rd rs1 rs2 rd _ _ immJ _ h32 hS1
    (stage1_word32_mkS1 hop rfl (fun h => nomatch h) hrd3 rfl rfl rfl) hMq
    ((stage2IsEcall_false h73 h9002).trans (stage2IsEcall_false (by rw [hop]; rfl) h9I).symm)
    h0f (by rw [hop]; rfl)
    (fun h => by rcases h with h | h | h | h | h <;> cases h)
    (fun h => by rcases h with ⟨h, _⟩ | h <;> cases h)
    (fun _ => rfl) (fun h => nomatch h.1)
    (fun h => by rcases h with h | h | h | ⟨h, _⟩ <;> cases h)
    (fun _ => by rw [stage2ImmVal_lui rfl rfl, stage2ImmVal_lui rfl rfl, hmimm, himm3])
    (fun h => nomatch h)

private theorem rvc_agrees_shift (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (rd rs1 sh : BitVec 5) (immJ : BitVec 31)
    (f3 : BitVec 3) (f7 : BitVec 7) (hf3 : f3 = 1#3 ∨ f3 = 5#3)
    (hS1 : decodeStage1Live (hi ++ c) = mkS1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 1#1 0#1 rd rs1 sh immJ)
    (hMq : expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1 =
      f7 ++ ((hi ++ c).extractLsb' 15 10 ++ (f3 ++ (hi ++ c).extractLsb' 0 12)))
    (hq3 : c.extractLsb' 0 2 ≠ 3#2)
    (h9 : ((f7 ++ ((hi ++ c).extractLsb' 15 10 ++
      (f3 ++ (hi ++ c).extractLsb' 0 12))).extractLsb' 0 16 == 0x9002#16) = false) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq (encI (f7 ++ sh) rs1 f3 rd opImm)).dec := by
  have ⟨h73, h0f, h9002, hmf3, hmf7⟩ := mq_r_hyps f7 hi c f3 hq3 h9
  have ⟨hop, hrd3, hf3', hrs13, _, hrs23, hf7'⟩ := encI_fields (f7 ++ sh) rs1 f3 rd opImm
  rw [DecodeProofs.bv_extract_append_lo _ _ (by decide), bv_extract_self] at hrs23
  rw [DecodeProofs.bv_extract_append_hi _ _ (by decide), show 5 - 5 = 0 by rfl,
    bv_extract_self] at hf7'
  have h32 := op_lo2_32 hop rfl
  have h9I := lo16_ne_9002_of_lo2 _ (by rw [h32]; decide)
  exact rvc_agrees_mkS1 dec0 pcpi0 curMq (hi ++ c) _ _
    0#1 0#1 0#1 0#1 0#1 0#1 0#1 1#1 0#1 rd rs1 sh rd rs1 sh immJ _ h32 hS1
    (stage1_word32_mkS1 hop rfl (fun h => nomatch h) hrd3 hrs13 hrs23 rfl) hMq
    ((stage2IsEcall_false h73 h9002).trans (stage2IsEcall_false (by rw [hop]; rfl) h9I).symm)
    h0f (by rw [hop]; rfl) (fun _ => hmf3.trans hf3'.symm) (fun _ => hmf7.trans hf7'.symm)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun h => by
      unfold stage2NeedImm at h; dsimp only [mkS1_32] at h; rw [hf3'] at h
      rcases h with h | h | h | h | h
      · cases h
      · cases h
      · cases h
      · cases h
      · rcases hf3 with rfl | rfl <;> cases h)
    (fun h => nomatch h)

private theorem rvc_agrees_aluReg (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (rd rs1 rs2 : BitVec 5) (immJ : BitVec 31)
    (f3 : BitVec 3) (f7 : BitVec 7)
    (hS1 : decodeStage1Live (hi ++ c) = mkS1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 1#1 rd rs1 rs2 immJ)
    (hMq : expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1 =
      f7 ++ ((hi ++ c).extractLsb' 15 10 ++ (f3 ++ (hi ++ c).extractLsb' 0 12)))
    (hq3 : c.extractLsb' 0 2 ≠ 3#2)
    (h9 : ((f7 ++ ((hi ++ c).extractLsb' 15 10 ++
      (f3 ++ (hi ++ c).extractLsb' 0 12))).extractLsb' 0 16 == 0x9002#16) = false) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq (encR f7 rs2 rs1 f3 rd opReg)).dec := by
  have ⟨h73, h0f, h9002, hmf3, hmf7⟩ := mq_r_hyps f7 hi c f3 hq3 h9
  have ⟨hop, hrd3, hf3', hrs13, hrs23, hf7'⟩ := encR_fields f7 rs2 rs1 f3 rd opReg
  have h32 := op_lo2_32 hop rfl
  have h9I := lo16_ne_9002_of_lo2 _ (by rw [h32]; decide)
  exact rvc_agrees_mkS1 dec0 pcpi0 curMq (hi ++ c) _ _
    0#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 1#1 rd rs1 rs2 rd rs1 rs2 immJ _ h32 hS1
    (stage1_word32_mkS1 hop rfl (fun h => nomatch h) hrd3 hrs13 hrs23 rfl) hMq
    ((stage2IsEcall_false h73 h9002).trans (stage2IsEcall_false (by rw [hop]; rfl) h9I).symm)
    h0f (by rw [hop]; rfl) (fun _ => hmf3.trans hf3'.symm) (fun _ => hmf7.trans hf7'.symm)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun h => by
      unfold stage2NeedImm at h; dsimp only [mkS1_32] at h
      rcases h with h | h | h | h | h <;> cases h)
    (fun h => nomatch h)

private theorem rvc_agrees_jal (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (rd rs1 rs2 : BitVec 5) (j11 : BitVec 11)
    (hS1 : decodeStage1Live (hi ++ c) =
      mkS1 0#1 0#1 1#1 0#1 0#1 0#1 0#1 0#1 0#1 rd rs1 rs2 (j11.signExtend 31))
    (hMq : expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1 = hi ++ c)
    (hq : c.extractLsb' 0 2 = 1#2) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq
                   (encJ ((j11 ++ 0#1 : BitVec 12).signExtend 21) rd)).dec := by
  have hlo2' : (hi ++ c).extractLsb' 0 2 = 1#2 := (hi_c_ext hi c 0 2).trans hq
  have ⟨h73, h0f, _⟩ := lo2_ne_op_of_eq hlo2' (by decide)
  have h9002 := lo16_ne_9002_of_lo2 (hi ++ c) (by rw [hlo2']; decide)
  have ⟨hop, hrd3, himmJ3⟩ := encJ_fields ((j11 ++ 0#1 : BitVec 12).signExtend 21) rd
  rw [bv_sext_append_zero1_extract j11 (by decide)] at himmJ3
  have h32 := op_lo2_32 hop rfl
  have h9I := lo16_ne_9002_of_lo2 _ (by rw [h32]; decide)
  exact rvc_agrees_mkS1 dec0 pcpi0 curMq (hi ++ c) _ _
    0#1 0#1 1#1 0#1 0#1 0#1 0#1 0#1 0#1 rd rs1 rs2 rd _ _ (j11.signExtend 31) (j11.signExtend 31)
    h32 hS1
    (stage1_word32_mkS1 hop rfl (fun h => nomatch h) hrd3 rfl rfl
      (by rw [himmJ3, bv_sext_idemp j11 (by decide) (by decide)])) hMq
    ((stage2IsEcall_false h73 h9002).trans (stage2IsEcall_false (by rw [hop]; rfl) h9I).symm)
    h0f (by rw [hop]; rfl)
    (fun h => by rcases h with h | h | h | h | h <;> cases h)
    (fun h => by rcases h with ⟨h, _⟩ | h <;> cases h)
    (fun _ => rfl) (fun h => nomatch h.1)
    (fun h => by rcases h with h | h | h | ⟨h, _⟩ <;> cases h)
    (fun _ => by rw [stage2ImmVal_jal rfl, stage2ImmVal_jal rfl])
    (fun _ => rfl)

private theorem rvc_agrees_jalr (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (rd rs1 rs2 : BitVec 5) (immJ : BitVec 31)
    (hS1 : decodeStage1Live (hi ++ c) = mkS1 0#1 0#1 0#1 1#1 0#1 0#1 0#1 0#1 0#1 rd rs1 rs2 immJ)
    (hMq : expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1 =
      0#12 ++ ((hi ++ c).extractLsb' 15 5 ++ (0#3 ++ (hi ++ c).extractLsb' 0 12)))
    (hq3 : c.extractLsb' 0 2 ≠ 3#2) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq (encI 0#12 rs1 0#3 rd opJalr)).dec := by
  have ⟨h73, h0f, h9002, _, hmimm⟩ := mq_i_hyps 0#12 hi c 0#3 hq3 (Or.inr (by decide))
  have ⟨hop, hrd3, hf3', hrs13, himm3, _, _⟩ := encI_fields 0#12 rs1 0#3 rd opJalr
  have h32 := op_lo2_32 hop rfl
  have h9I := lo16_ne_9002_of_lo2 _ (by rw [h32]; decide)
  exact rvc_agrees_mkS1 dec0 pcpi0 curMq (hi ++ c) _ _
    0#1 0#1 0#1 1#1 0#1 0#1 0#1 0#1 0#1 rd rs1 rs2 rd rs1 _ immJ _ h32 hS1
    (stage1_word32_mkS1 hop rfl (fun _ => hf3') hrd3 hrs13 rfl rfl) hMq
    ((stage2IsEcall_false h73 h9002).trans (stage2IsEcall_false (by rw [hop]; rfl) h9I).symm)
    h0f (by rw [hop]; rfl)
    (fun h => by rcases h with h | h | h | h | h <;> cases h)
    (fun h => by rcases h with ⟨h, _⟩ | h <;> cases h)
    (fun _ => rfl) (fun _ => rfl)
    (fun h => by rcases h with h | h | h | ⟨h, _⟩ <;> cases h)
    (fun _ => by rw [stage2ImmVal_i rfl rfl rfl rfl, stage2ImmVal_i rfl rfl rfl rfl, hmimm, himm3])
    (fun h => nomatch h)

private theorem rvc_agrees_br (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (rd rs1 : BitVec 5) (immJ : BitVec 31) (f3 : BitVec 3) (b8 : BitVec 8)
    (hS1 : decodeStage1Live (hi ++ c) = mkS1 0#1 0#1 0#1 0#1 1#1 0#1 0#1 0#1 0#1 rd rs1 0#5 immJ)
    (hMq :
      let cb12 := b8.signExtend 12
      expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1 =
        cb12.extractLsb' 11 1 ++ (cb12.extractLsb' 4 6 ++ ((hi ++ c).extractLsb' 15 10 ++
          (f3 ++ (cb12.extractLsb' 0 4 ++ (cb12.extractLsb' 10 1 ++
            (hi ++ c).extractLsb' 0 7))))))
    (hq : c.extractLsb' 0 2 = 1#2) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq
                   (encB ((b8 ++ 0#1 : BitVec 9).signExtend 13) 0#5 rs1 f3)).dec := by
  let cb12 := b8.signExtend 12
  let mq := cb12.extractLsb' 11 1 ++ (cb12.extractLsb' 4 6 ++ ((hi ++ c).extractLsb' 15 10 ++
    (f3 ++ (cb12.extractLsb' 0 4 ++ (cb12.extractLsb' 10 1 ++ (hi ++ c).extractLsb' 0 7)))))
  have ⟨hlo2, hm7, hm8, hmf3, hm25, hm31⟩ := mq_br_fields
    (cb12.extractLsb' 11 1) (cb12.extractLsb' 4 6) ((hi ++ c).extractLsb' 15 10)
    f3 (cb12.extractLsb' 0 4) (cb12.extractLsb' 10 1) ((hi ++ c).extractLsb' 0 7)
  rw [base_lo2_7, hq] at hlo2
  have ⟨h73, h0f, _⟩ := lo2_ne_op_of_eq hlo2 (by decide)
  have h9002 := lo16_ne_9002_of_lo2 mq (by rw [hlo2]; decide)
  have ⟨hop, hf3', hrs13, hrs23, himmB⟩ :=
    encB_fields ((b8 ++ 0#1 : BitVec 9).signExtend 13) 0#5 rs1 f3
  have h32 := op_lo2_32 hop rfl
  have h9I := lo16_ne_9002_of_lo2 _ (by rw [h32]; decide)
  exact rvc_agrees_mkS1 dec0 pcpi0 curMq (hi ++ c) _ mq
    0#1 0#1 0#1 0#1 1#1 0#1 0#1 0#1 0#1 rd rs1 0#5 _ rs1 0#5 immJ _ h32 hS1
    (stage1_word32_mkS1 hop rfl (fun h => nomatch h) rfl hrs13 hrs23 rfl) hMq
    ((stage2IsEcall_false h73 h9002).trans (stage2IsEcall_false (by rw [hop]; rfl) h9I).symm)
    h0f (by rw [hop]; rfl) (fun _ => hmf3.trans hf3'.symm)
    (fun h => by rcases h with ⟨h, _⟩ | h <;> cases h)
    (fun h => nomatch h.2.1) (fun _ => rfl) (fun _ => rfl)
    (fun _ => by
      rw [stage2ImmVal_br rfl rfl rfl rfl rfl rfl rfl,
        stage2ImmVal_br rfl rfl rfl rfl rfl rfl rfl, hm31, hm7, hm25, hm8, himmB]
      exact bv_sext12_branch b8)
    (fun h => nomatch h)

private theorem rvcLegal_q0 (c : BitVec 16) (hq : c.extractLsb' 0 2 = 0#2) :
    rvcLegal c = if c.extractLsb' 13 3 == 0#3 then c.extractLsb' 5 8 != 0#8
      else c.extractLsb' 13 3 == 2#3 || c.extractLsb' 13 3 == 6#3 := by
  unfold rvcLegal; dsimp only; rw [hq]; rfl

private theorem rvcLegal_q1 (c : BitVec 16) (hq : c.extractLsb' 0 2 = 1#2) :
    rvcLegal c = if c.extractLsb' 13 3 == 3#3 then c.extractLsb' 12 1 ++ c.extractLsb' 2 5 != 0#6
      else if c.extractLsb' 13 3 == 4#3 then (c.extractLsb' 10 2 == 2#2) || !c.getLsbD 12
      else true := by
  unfold rvcLegal; dsimp only; rw [hq]; rfl

private theorem rvcLegal_q2 (c : BitVec 16) (hq : c.extractLsb' 0 2 = 2#2) :
    rvcLegal c = if c.extractLsb' 13 3 == 0#3 then !c.getLsbD 12
      else if c.extractLsb' 13 3 == 2#3 then c.extractLsb' 7 5 != 0#5
      else if c.extractLsb' 13 3 == 4#3 then
        c.getLsbD 12 || (c.extractLsb' 2 5 != 0#5) || (c.extractLsb' 7 5 != 0#5)
      else c.extractLsb' 13 3 == 6#3 := by
  unfold rvcLegal; dsimp only; rw [hq]; rfl

private theorem expandRvc_q0_some {c : BitVec 16} {w32 : BitVec 32}
    (hq : c.extractLsb' 0 2 = 0#2) (h : expandRvc .RV32 c = some w32) :
    rvcLegal c = true ∧
    let f3 := c.extractLsb' 13 3
    let rs1p := 1#2 ++ c.extractLsb' 7 3
    let rs2p := 1#2 ++ c.extractLsb' 2 3
    let addi4 := 0#2 ++ (c.extractLsb' 7 4 ++ (c.extractLsb' 11 2 ++
      (c.extractLsb' 5 1 ++ (c.extractLsb' 6 1 ++ 0#2))))
    let lw := 0#5 ++ (c.extractLsb' 5 1 ++ (c.extractLsb' 10 3 ++ (c.extractLsb' 6 1 ++ 0#2)))
    w32 = if f3 == 0#3 then encI addi4 2#5 0#3 rs2p opImm
          else if f3 == 2#3 then encI lw rs1p 2#3 rs2p opLoad
          else encS lw rs2p rs1p 2#3 opStore := by
  unfold expandRvc at h; dsimp only at h
  cases hl : rvcLegal c with
  | false => rw [hl] at h; cases h
  | true => rw [hl, hq] at h; cases h; exact ⟨rfl, rfl⟩

private theorem expandRvc_q1_some {c : BitVec 16} {w32 : BitVec 32}
    (hq : c.extractLsb' 0 2 = 1#2) (h : expandRvc .RV32 c = some w32) :
    rvcLegal c = true ∧
    let f3 := c.extractLsb' 13 3
    let b12 := c.extractLsb' 12 1
    let rd := c.extractLsb' 7 5; let rs2 := c.extractLsb' 2 5
    let rs1p := 1#2 ++ c.extractLsb' 7 3; let rs2p := 1#2 ++ c.extractLsb' 2 3
    let ciImm := BitVec.signExtend 12 (b12 ++ rs2)
    let jImm21 := BitVec.signExtend 21
      (b12 ++ (c.extractLsb' 8 1 ++ (c.extractLsb' 9 2 ++ (c.extractLsb' 6 1 ++
       (c.extractLsb' 7 1 ++ (c.extractLsb' 2 1 ++ (c.extractLsb' 11 1 ++
       (c.extractLsb' 3 3 ++ 0#1))))))))
    let addi16 := BitVec.signExtend 8
      (b12 ++ (c.extractLsb' 3 2 ++ (c.extractLsb' 5 1 ++ (c.extractLsb' 2 1 ++
        c.extractLsb' 6 1)))) ++ 0#4
    let bImm13 := BitVec.signExtend 13
      (b12 ++ (c.extractLsb' 5 2 ++ (c.extractLsb' 2 1 ++ (c.extractLsb' 10 2 ++
        (c.extractLsb' 3 2 ++ 0#1)))))
    let sub := c.extractLsb' 10 2
    let c65 := c.extractLsb' 5 2
    let caF7 : BitVec 7 := if c65 == 0#2 then 0x20#7 else 0#7
    let caF3 : BitVec 3 :=
      if c65 == 0#2 then 0#3 else if c65 == 1#2 then 4#3 else if c65 == 2#2 then 6#3 else 7#3
    w32 = if f3 == 0#3 then encI ciImm rd 0#3 rd opImm
          else if f3 == 1#3 then encJ jImm21 1#5
          else if f3 == 2#3 then encI ciImm 0#5 0#3 rd opImm
          else if f3 == 3#3 then
            if rd == 2#5 then encI addi16 2#5 0#3 2#5 opImm
            else encU (BitVec.signExtend 20 (b12 ++ rs2)) rd opLui
          else if f3 == 4#3 then
            if sub == 0#2 then encI (0#7 ++ rs2) rs1p 5#3 rs1p opImm
            else if sub == 1#2 then encI (0x20#7 ++ rs2) rs1p 5#3 rs1p opImm
            else if sub == 2#2 then encI ciImm rs1p 7#3 rs1p opImm
            else encR caF7 rs2p rs1p caF3 rs1p opReg
          else if f3 == 5#3 then encJ jImm21 0#5
          else encB bImm13 0#5 rs1p (BitVec.zeroExtend 3 (f3.extractLsb' 0 1)) := by
  unfold expandRvc at h; dsimp only at h
  cases hl : rvcLegal c with
  | false => rw [hl] at h; cases h
  | true => rw [hl, hq] at h; cases h; exact ⟨rfl, rfl⟩

private theorem expandRvc_q2_some {c : BitVec 16} {w32 : BitVec 32}
    (hq : c.extractLsb' 0 2 = 2#2) (h : expandRvc .RV32 c = some w32) :
    rvcLegal c = true ∧
    let f3 := c.extractLsb' 13 3
    let b12 := c.extractLsb' 12 1
    let rd := c.extractLsb' 7 5; let rs2 := c.extractLsb' 2 5
    let lwsp := 0#4 ++ (c.extractLsb' 2 2 ++ (b12 ++ (c.extractLsb' 4 3 ++ 0#2)))
    let swsp := 0#4 ++ (c.extractLsb' 7 2 ++ (c.extractLsb' 9 4 ++ 0#2))
    w32 = if f3 == 0#3 then encI (0#7 ++ rs2) rd 1#3 rd opImm
          else if f3 == 2#3 then encI lwsp 2#5 2#3 rd opLoad
          else if f3 == 4#3 then
            if rs2 == 0#5 then
              if b12 != 0#1 then
                if rd != 0#5 then encI 0#12 rd 0#3 1#5 opJalr else 0x00100073#32
              else encI 0#12 rd 0#3 0#5 opJalr
            else encR 0#7 rs2 (if b12 != 0#1 then rd else 0#5) 0#3 rd opReg
          else encS swsp rs2 2#5 2#3 opStore := by
  unfold expandRvc at h; dsimp only at h
  cases hl : rvcLegal c with
  | false => rw [hl] at h; cases h
  | true => rw [hl, hq] at h; cases h; exact ⟨rfl, rfl⟩

private theorem rvc_agrees_q0 (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (w32 : BitVec 32) (hq : c.extractLsb' 0 2 = 0#2)
    (hExp : Kraken.RISCV.expandRvc .RV32 c = some w32) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq w32).dec := by
  have ⟨hLeg, hw⟩ := expandRvc_q0_some hq hExp
  rw [rvcLegal_q0 c hq] at hLeg
  have hqNe3 : c.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  have hqNe2 : c.extractLsb' 0 2 ≠ 2#2 := by rw [hq]; decide
  rcases bv3_cases (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
  · rw [hf3] at hLeg hw; change (c.extractLsb' 5 8 != 0#8) = true at hLeg; subst hw
    exact rvc_agrees_aluImm dec0 pcpi0 curMq hi c _ 2#5 0#5 _ 0#3 _ (Or.inl rfl)
      (by rw [stage1_q0 hi c hq, hf3, hLeg]; rfl)
      (by rw [expandRvc_q0 curMq hi c hq, hf3]; rfl) hqNe3 (Or.inl hqNe2)
  · rw [hf3] at hLeg; cases hLeg
  · rw [hf3] at hw; subst hw
    exact rvc_agrees_load dec0 pcpi0 curMq hi c _ _ 0#5 _ _
      (by rw [stage1_q0 hi c hq, hf3]; rfl)
      (by rw [expandRvc_q0 curMq hi c hq, hf3]; rfl) hqNe3
  · rw [hf3] at hLeg; cases hLeg
  · rw [hf3] at hLeg; cases hLeg
  · rw [hf3] at hLeg; cases hLeg
  · rw [hf3] at hw; subst hw
    exact rvc_agrees_store dec0 pcpi0 curMq hi c 0#5 _ _ _ _
      (by rw [stage1_q0 hi c hq, hf3]; rfl)
      (by rw [expandRvc_q0 curMq hi c hq, hf3]; rfl) hqNe3
  · rw [hf3] at hLeg; cases hLeg

private theorem rvc_agrees_q1 (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (w32 : BitVec 32) (hq : c.extractLsb' 0 2 = 1#2)
    (hExp : Kraken.RISCV.expandRvc .RV32 c = some w32) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq w32).dec := by
  have ⟨hLeg, hw⟩ := expandRvc_q1_some hq hExp
  rw [rvcLegal_q1 c hq] at hLeg
  have hqNe3 : c.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  have hqNe2 : c.extractLsb' 0 2 ≠ 2#2 := by rw [hq]; decide
  rcases bv3_cases (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
  · rw [hf3] at hw; subst hw
    exact rvc_agrees_aluImm dec0 pcpi0 curMq hi c _ _ 0#5 _ 0#3 _ (Or.inl rfl)
      (by rw [stage1_q1 hi c hq, hf3]; rfl)
      (by rw [expandRvc_q1 curMq hi c hq, hf3]; rfl) hqNe3 (Or.inl hqNe2)
  · rw [hf3] at hw; subst hw; rw [← bv_j11_eq c]
    exact rvc_agrees_jal dec0 pcpi0 curMq hi c 1#5 0#5 0#5 _
      (by rw [stage1_q1 hi c hq, hf3]; rfl)
      (by rw [expandRvc_q1 curMq hi c hq, hf3]; rfl) hq
  · rw [hf3] at hw; subst hw
    exact rvc_agrees_aluImm dec0 pcpi0 curMq hi c _ 0#5 0#5 _ 0#3 _ (Or.inl rfl)
      (by rw [stage1_q1 hi c hq, hf3]; rfl)
      (by rw [expandRvc_q1 curMq hi c hq, hf3]; rfl) hqNe3 (Or.inl hqNe2)
  · rw [hf3] at hLeg hw; dsimp only at hw
    have hnz' : ((c.extractLsb' 12 1 != 0#1) || (c.extractLsb' 2 5 != 0#5)) = true := by
      rw [c_b12_bne, ← c_immNz_eq]; exact hLeg
    cases hrd2 : (c.extractLsb' 7 5 == 2#5) with
    | true =>
      have hrd2' : c.extractLsb' 7 5 = 2#5 := eq_of_beq hrd2
      rw [hrd2] at hw; subst hw; rw [bv_addi16_eq c]
      exact rvc_agrees_aluImm dec0 pcpi0 curMq hi c 2#5 2#5 0#5 _ 0#3 _ (Or.inl rfl)
        (by rw [stage1_q1 hi c hq, hf3, hnz', hrd2']; rfl)
        (by rw [expandRvc_q1 curMq hi c hq, hf3, hrd2']; rfl) hqNe3 (Or.inl hqNe2)
    | false =>
      have hrd2ne : (c.extractLsb' 7 5 != 2#5) = true := by
        show (!(c.extractLsb' 7 5 == 2#5)) = true; rw [hrd2]; rfl
      rw [hrd2] at hw; subst hw
      exact rvc_agrees_lui dec0 pcpi0 curMq hi c _ 0#5 0#5 _ _
        (by rw [stage1_q1 hi c hq, hf3, hnz', hrd2, hrd2ne]; rfl)
        (by rw [expandRvc_q1 curMq hi c hq, hf3, hrd2]; rfl) hq
  · rw [hf3] at hLeg hw
    have h103 : c.extractLsb' 10 3 = c.extractLsb' 12 1 ++ c.extractLsb' 10 2 :=
      (extract_append_eq c (s := 10) (a := 1) (b := 2)).symm
    rcases bv2_cases (c.extractLsb' 10 2) with hsub | hsub | hsub | hsub
    · have hb11 : c.extractLsb' 11 1 = 0#1 := by
        have := congrArg (BitVec.extractLsb' 1 1) hsub
        rw [bv_extract_extract c (by decide)] at this; exact this
      rcases bv1_cases (c.extractLsb' 12 1) with hb12 | hb12
      · rw [hsub] at hw; subst hw
        exact rvc_agrees_shift dec0 pcpi0 curMq hi c _ _ _ _ 5#3 0#7 (Or.inr rfl)
          (by rw [stage1_q1 hi c hq, hf3, hsub, hb11, hb12, h103, hb12, hsub]; rfl)
          (by rw [expandRvc_q1 curMq hi c hq, hf3, hsub]; rfl)
          hqNe3 (mq_r_ne9002_lo2 0#7 hi c 5#3 hqNe2)
      · have hgb12 : c.getLsbD 12 = true := by rw [← c_b12_bne, hb12]; rfl
        rw [hsub, hgb12] at hLeg; cases hLeg
    · have hb11 : c.extractLsb' 11 1 = 0#1 := by
        have := congrArg (BitVec.extractLsb' 1 1) hsub
        rw [bv_extract_extract c (by decide)] at this; exact this
      rcases bv1_cases (c.extractLsb' 12 1) with hb12 | hb12
      · rw [hsub] at hw; subst hw
        exact rvc_agrees_shift dec0 pcpi0 curMq hi c _ _ _ _ 5#3 0x20#7 (Or.inr rfl)
          (by rw [stage1_q1 hi c hq, hf3, hsub, hb11, hb12, h103, hb12, hsub]; rfl)
          (by rw [expandRvc_q1 curMq hi c hq, hf3, hsub]; rfl)
          hqNe3 (mq_r_ne9002_lo2 0x20#7 hi c 5#3 hqNe2)
      · have hgb12 : c.getLsbD 12 = true := by rw [← c_b12_bne, hb12]; rfl
        rw [hsub, hgb12] at hLeg; cases hLeg
    · have hb11 : c.extractLsb' 11 1 = 1#1 := by
        have := congrArg (BitVec.extractLsb' 1 1) hsub
        rw [bv_extract_extract c (by decide)] at this; exact this
      rw [hsub] at hw; subst hw
      have h103ne : ((c.extractLsb' 12 1 ++ 2#2 : BitVec 3) == 3#3) = false := by
        rcases bv1_cases (c.extractLsb' 12 1) with h | h <;> (rw [h]; rfl)
      exact rvc_agrees_aluImm dec0 pcpi0 curMq hi c _ _ 0#5 _ 7#3 _ (Or.inr rfl)
        (by rw [stage1_q1 hi c hq, hf3, hsub, hb11, h103, hsub, h103ne]; rfl)
        (by rw [expandRvc_q1 curMq hi c hq, hf3, hsub]; rfl) hqNe3 (Or.inl hqNe2)
    · have hb11 : c.extractLsb' 11 1 = 1#1 := by
        have := congrArg (BitVec.extractLsb' 1 1) hsub
        rw [bv_extract_extract c (by decide)] at this; exact this
      rcases bv1_cases (c.extractLsb' 12 1) with hb12 | hb12
      · rw [hsub] at hw; subst hw
        exact rvc_agrees_aluReg dec0 pcpi0 curMq hi c _ _ _ _ _ _
          (by rw [stage1_q1 hi c hq, hf3, hsub, hb11, hb12, h103, hb12, hsub]; rfl)
          (by rw [expandRvc_q1 curMq hi c hq, hf3, hsub, h103, hb12, hsub]; rfl)
          hqNe3 (mq_r_ne9002_lo2 _ hi c _ hqNe2)
      · have hgb12 : c.getLsbD 12 = true := by rw [← c_b12_bne, hb12]; rfl
        rw [hsub, hgb12] at hLeg; cases hLeg
  · rw [hf3] at hw; subst hw; rw [← bv_j11_eq c]
    exact rvc_agrees_jal dec0 pcpi0 curMq hi c 0#5 0#5 0#5 _
      (by rw [stage1_q1 hi c hq, hf3]; rfl)
      (by rw [expandRvc_q1 curMq hi c hq, hf3]; rfl) hq
  · rw [hf3] at hw; subst hw
    rw [← bv_b8_eq c, show BitVec.zeroExtend 3 ((6#3).extractLsb' 0 1) = 0#3 from rfl]
    exact rvc_agrees_br dec0 pcpi0 curMq hi c 0#5 _ _ 0#3 _
      (by rw [stage1_q1 hi c hq, hf3]; rfl)
      (by rw [expandRvc_q1 curMq hi c hq]; dsimp only; rw [hf3]; rfl) hq
  · rw [hf3] at hw; subst hw
    rw [← bv_b8_eq c, show BitVec.zeroExtend 3 ((7#3).extractLsb' 0 1) = 1#3 from rfl]
    exact rvc_agrees_br dec0 pcpi0 curMq hi c 0#5 _ _ 1#3 _
      (by rw [stage1_q1 hi c hq, hf3]; rfl)
      (by rw [expandRvc_q1 curMq hi c hq]; dsimp only; rw [hf3]; rfl) hq

private theorem rvc_agrees_ebreak (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi : BitVec 16) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ 0x9002#16)).dec
                 (decodePipe2 dec0 pcpi0 curMq 0x00100073#32).dec := by
  have hS1C : decodeStage1Live (hi ++ 0x9002#16) =
      mkS1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 0#5 0#5 0#5
        (((0x9002#16 : BitVec 16).extractLsb' 12 1 ++
          ((0x9002#16 : BitVec 16).extractLsb' 8 1 ++ ((0x9002#16 : BitVec 16).extractLsb' 9 2 ++
          ((0x9002#16 : BitVec 16).extractLsb' 6 1 ++ ((0x9002#16 : BitVec 16).extractLsb' 7 1 ++
          ((0x9002#16 : BitVec 16).extractLsb' 2 1 ++ ((0x9002#16 : BitVec 16).extractLsb' 11 1 ++
          (0x9002#16 : BitVec 16).extractLsb' 3 3))))))).signExtend 31) := by
    rw [stage1_q2 hi 0x9002#16 rfl]; rfl
  have hMqC : expandRvcMemLive curMq (hi ++ 0x9002#16) 1#1 1#1 1#1 = hi ++ 0x9002#16 := by
    rw [expandRvc_q2 curMq hi 0x9002#16 rfl]; rfl
  have hs1I : decodeStage1Live 0x00100073#32 =
      { instr_lui := 0#1, instr_auipc := 0#1, instr_jal := 0#1, instr_jalr := 0#1
        is_beq_bne_blt_bge_bltu_bgeu := 0#1, is_lb_lh_lw_lbu_lhu := 0#1, is_sb_sh_sw := 0#1
        is_alu_reg_imm := 0#1, is_alu_reg_reg := 0#1
        decoded_imm_j_hi := ((0x00100073#32 : BitVec 32).extractLsb' 31 1 ++
          ((0x00100073#32 : BitVec 32).extractLsb' 12 8 ++
          ((0x00100073#32 : BitVec 32).extractLsb' 20 1 ++
          (0x00100073#32 : BitVec 32).extractLsb' 21 10))).signExtend 31
        decoded_rd := 0#5, decoded_rs1 := 0#5, decoded_rs2 := 1#5, compressed_instr := 0#1 } := by
    rw [decodeStage1Live_word32 0x00100073#32 rfl]; rfl
  have hlo16 : (hi ++ 0x9002#16).extractLsb' 0 16 = 0x9002#16 := by
    rw [DecodeProofs.bv_extract_append_lo _ _ (by decide), bv_extract_self]
  have hlo2' : (hi ++ 0x9002#16).extractLsb' 0 2 = 2#2 := by
    rw [DecodeProofs.bv_extract_append_lo_le hi _ (by decide)]; rfl
  have ⟨_, h0f, _⟩ := lo2_ne_op_of_eq hlo2' (by decide)
  exact rvc_agrees_mkS1 dec0 pcpi0 curMq (hi ++ 0x9002#16) 0x00100073#32 (hi ++ 0x9002#16)
    0#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 0#5 0#5 0#5 0#5 0#5 1#5 _ _ rfl hS1C hs1I hMqC
    (by unfold stage2IsEcall; rw [hlo16]; simp only [beq_self_eq_true, Bool.or_true]; rfl)
    h0f rfl
    (fun h => by rcases h with h | h | h | h | h <;> cases h)
    (fun h => by rcases h with ⟨h, _⟩ | h <;> cases h)
    (fun _ => rfl) (fun _ => rfl)
    (fun h => by rcases h with h | h | h | ⟨h, _⟩ <;> cases h)
    (fun h => by
      unfold stage2NeedImm at h; dsimp only [mkS1_32] at h
      rcases h with h | h | h | h | h <;> cases h)
    (fun h => nomatch h)

private theorem rvc_agrees_q2 (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (w32 : BitVec 32) (hq : c.extractLsb' 0 2 = 2#2)
    (hExp : Kraken.RISCV.expandRvc .RV32 c = some w32) :
    RvcDecAgrees (decodePipe2 dec0 pcpi0 curMq (hi ++ c)).dec
                 (decodePipe2 dec0 pcpi0 curMq w32).dec := by
  have ⟨hLeg, hw⟩ := expandRvc_q2_some hq hExp
  rw [rvcLegal_q2 c hq] at hLeg
  have hqNe3 : c.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  rcases bv3_cases (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
  · rw [hf3] at hLeg hw
    rcases bv1_cases (c.extractLsb' 12 1) with hb12 | hb12
    · subst hw
      have hmb15 :=
        (mq_r_fields 0#7 ((hi ++ c).extractLsb' 15 10) 1#3 ((hi ++ c).extractLsb' 0 12)).2.2.1
      have hmb15' : (0#7 ++ ((hi ++ c).extractLsb' 15 10 ++ (1#3 ++
          (hi ++ c).extractLsb' 0 12))).extractLsb' 15 1 = 0#1 := by
        rw [hmb15, bv_extract_extract (hi ++ c) (by decide), hi_c_ext hi c 15 1]
        have := congrArg (BitVec.extractLsb' 2 1) hf3
        rw [bv_extract_extract c (by decide)] at this; exact this
      exact rvc_agrees_shift dec0 pcpi0 curMq hi c _ _ _ _ 1#3 0#7 (Or.inl rfl)
        (by rw [stage1_q2 hi c hq, hf3, hb12]; rfl)
        (by rw [expandRvc_q2 curMq hi c hq, hf3]; rfl)
        hqNe3 (lo16_ne_9002_of_bit15 _ hmb15')
    · have hgb12 : c.getLsbD 12 = true := by rw [← c_b12_bne, hb12]; rfl
      rw [hgb12] at hLeg; cases hLeg
  · rw [hf3] at hLeg; cases hLeg
  · rw [hf3] at hLeg hw; change (c.extractLsb' 7 5 != 0#5) = true at hLeg; subst hw
    exact rvc_agrees_load dec0 pcpi0 curMq hi c _ 2#5 0#5 _ _
      (by rw [stage1_q2 hi c hq, hf3, hLeg]; rfl)
      (by rw [expandRvc_q2 curMq hi c hq, hf3]; rfl) hqNe3
  · rw [hf3] at hLeg; cases hLeg
  · rw [hf3] at hLeg hw; dsimp only at hw
    rcases bv1_cases (c.extractLsb' 12 1) with hb12 | hb12
    · have hgb12 : c.getLsbD 12 = false := by rw [← c_b12_bne, hb12]; rfl
      cases hrs2 : (c.extractLsb' 2 5 == 0#5) with
      | true =>
        have hrs2' : c.extractLsb' 2 5 = 0#5 := eq_of_beq hrs2
        rw [hgb12, hrs2'] at hLeg; change (c.extractLsb' 7 5 != 0#5) = true at hLeg
        rw [hrs2', hb12] at hw; subst hw
        exact rvc_agrees_jalr dec0 pcpi0 curMq hi c 0#5 _ 0#5 _
          (by rw [stage1_q2 hi c hq, hf3, hb12, hrs2', hLeg]; rfl)
          (by rw [expandRvc_q2 curMq hi c hq, hf3, hb12, hrs2']; rfl) hqNe3
      | false =>
        have hrs2Nz : (c.extractLsb' 2 5 != 0#5) = true := by
          show (!(c.extractLsb' 2 5 == 0#5)) = true; rw [hrs2]; rfl
        rw [hrs2, hb12] at hw; subst hw
        have hmf3 :=
          (mq_r_fields 0#7 ((hi ++ c).extractLsb' 15 10) 0#3 ((hi ++ c).extractLsb' 0 12)).2.1
        exact rvc_agrees_aluReg dec0 pcpi0 curMq hi c _ 0#5 _ _ 0#3 0#7
          (by rw [stage1_q2 hi c hq, hf3, hb12, hrs2, hrs2Nz]
              simp only [Bool.and_false]; rfl)
          (by rw [expandRvc_q2 curMq hi c hq, hf3, hb12, hrs2]
              simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl)
          hqNe3 (lo16_ne_9002_of_f3 _ (by rw [hmf3]; decide))
    · cases hrs2 : (c.extractLsb' 2 5 == 0#5) with
      | true =>
        have hrs2' : c.extractLsb' 2 5 = 0#5 := eq_of_beq hrs2
        cases hrd0 : (c.extractLsb' 7 5 == 0#5) with
        | true =>
          have hrd0' : c.extractLsb' 7 5 = 0#5 := eq_of_beq hrd0
          have hc9002 : c = 0x9002#16 := by
            rw [← bv_extract_self c,
              ← extract_append_eq c (s := 0) (a := 14) (b := 2),
              ← extract_append_eq c (s := 2) (a := 9) (b := 5),
              ← extract_append_eq c (s := 7) (a := 4) (b := 5),
              ← extract_append_eq c (s := 12) (a := 3) (b := 1),
              hf3, hb12, hrd0', hrs2', hq]; rfl
          rw [hrs2', hb12, hrd0'] at hw; subst hw; rw [hc9002]
          exact rvc_agrees_ebreak dec0 pcpi0 curMq hi
        | false =>
          have hrdNz : (c.extractLsb' 7 5 != 0#5) = true := by
            show (!(c.extractLsb' 7 5 == 0#5)) = true; rw [hrd0]; rfl
          rw [hrs2', hb12, hrdNz] at hw; subst hw
          exact rvc_agrees_jalr dec0 pcpi0 curMq hi c 1#5 _ 0#5 _
            (by rw [stage1_q2 hi c hq, hf3, hb12, hrs2', hrdNz]; rfl)
            (by rw [expandRvc_q2 curMq hi c hq, hf3, hb12, hrs2', hrd0]; rfl) hqNe3
      | false =>
        have hrs2Nz : (c.extractLsb' 2 5 != 0#5) = true := by
          show (!(c.extractLsb' 2 5 == 0#5)) = true; rw [hrs2]; rfl
        rw [hrs2, hb12] at hw; subst hw
        have hmf3 :=
          (mq_r_fields 0#7 ((hi ++ c).extractLsb' 15 10) 0#3 ((hi ++ c).extractLsb' 0 12)).2.1
        exact rvc_agrees_aluReg dec0 pcpi0 curMq hi c _ _ _ _ 0#3 0#7
          (by rw [stage1_q2 hi c hq, hf3, hb12, hrs2, hrs2Nz]
              simp only [Bool.and_false]; rfl)
          (by rw [expandRvc_q2 curMq hi c hq, hf3, hb12, hrs2]
              simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl)
          hqNe3 (lo16_ne_9002_of_f3 _ (by rw [hmf3]; decide))
  · rw [hf3] at hLeg; cases hLeg
  · rw [hf3] at hw; subst hw
    exact rvc_agrees_store dec0 pcpi0 curMq hi c 0#5 2#5 _ _ _
      (by rw [stage1_q2 hi c hq, hf3]; rfl)
      (by rw [expandRvc_q2 curMq hi c hq, hf3]; rfl) hqNe3
  · rw [hf3] at hLeg; cases hLeg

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

private theorem ite_ext_eq {p : Prop} [d : Decidable p] {a b : BitVec 32}
    {s len : Nat} {r : BitVec len}
    (ha : a.extractLsb' s len = r) (hb : b.extractLsb' s len = r) :
    (if p then a else b).extractLsb' s len = r := by
  cases d with | isTrue _ => exact ha | isFalse _ => exact hb

private theorem expandRvc_lo2_eq (curMq : BitVec 32) (hi c : BitVec 16)
    (hC : c.extractLsb' 0 2 ≠ 3#2) :
    (expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1).extractLsb' 0 2 = c.extractLsb' 0 2 := by
  have hB : (hi ++ c).extractLsb' 0 2 = c.extractLsb' 0 2 := hi_c_ext hi c 0 2
  have hI : ∀ (imm12 : BitVec 12) (f3 : BitVec 3),
      (imm12 ++ ((hi ++ c).extractLsb' 15 5 ++ (f3 ++ (hi ++ c).extractLsb' 0 12))).extractLsb'
        0 2 = c.extractLsb' 0 2 := fun imm12 f3 =>
    (mq_i_fields imm12 _ f3 _).1.trans (base_lo2_12 hi c)
  have hR : ∀ (f7 : BitVec 7) (f3 : BitVec 3),
      (f7 ++ ((hi ++ c).extractLsb' 15 10 ++ (f3 ++ (hi ++ c).extractLsb' 0 12))).extractLsb' 0 2 =
      c.extractLsb' 0 2 := fun f7 f3 =>
    (mq_r_fields f7 _ f3 _).1.trans (base_lo2_12 hi c)
  have hU : ∀ (imm20 : BitVec 20), (imm20 ++ (hi ++ c).extractLsb' 0 12).extractLsb' 0 2 =
      c.extractLsb' 0 2 := fun imm20 =>
    (mq_u_fields imm20 _).1.trans (base_lo2_12 hi c)
  have hS : ∀ (hi7 : BitVec 7) (f3 : BitVec 3) (lo5 : BitVec 5),
      (hi7 ++ ((hi ++ c).extractLsb' 15 10 ++ (f3 ++
        (lo5 ++ (hi ++ c).extractLsb' 0 7)))).extractLsb' 0 2 = c.extractLsb' 0 2 :=
    fun hi7 f3 lo5 =>
    (mq_s_fields hi7 _ f3 lo5 _).1.trans (base_lo2_7 hi c)
  have hBr : ∀ (b11 : BitVec 1) (b94 : BitVec 6) (f3 : BitVec 3) (b30 : BitVec 4) (b10 : BitVec 1),
      (b11 ++ (b94 ++ ((hi ++ c).extractLsb' 15 10 ++ (f3 ++ (b30 ++ (b10 ++
        (hi ++ c).extractLsb' 0 7)))))).extractLsb' 0 2 = c.extractLsb' 0 2 := fun _ _ _ _ _ =>
    (mq_br_fields _ _ _ _ _ _ _).1.trans (base_lo2_7 hi c)
  rcases bv2_cases (c.extractLsb' 0 2) with hq | hq | hq | hq
  · rw [expandRvc_q0 curMq hi c hq]
    exact ite_ext_eq (hI _ _) (ite_ext_eq (hI _ _) (ite_ext_eq (hS _ _ _) hB))
  · rw [expandRvc_q1 curMq hi c hq]
    exact ite_ext_eq (hI _ _)
      (ite_ext_eq (ite_ext_eq (hI _ _) (hU _))
        (ite_ext_eq
          (ite_ext_eq (hR _ _) (ite_ext_eq (hR _ _) (ite_ext_eq (hI _ _) (ite_ext_eq (hR _ _) hB))))
          (ite_ext_eq (hBr _ _ _ _ _) hB)))
  · rw [expandRvc_q2 curMq hi c hq]
    exact ite_ext_eq (hR _ _)
      (ite_ext_eq (hI _ _)
        (ite_ext_eq
          (ite_ext_eq (hI _ _) (ite_ext_eq (hR _ _) (ite_ext_eq (hI _ _) (ite_ext_eq (hR _ _) hB))))
          (ite_ext_eq (hS _ _ _) hB)))
  · exact absurd hq hC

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
  rcases hS1Zero with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have ⟨h73, h0f, _⟩ := lo2_ne_op _ hLo2
  rcases hp with ⟨hPcpi, _, _, _, _, _, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
  have hS2 :
      let s2 := decodeStage2Live (mkStage1Dec (decodeStage1Live (hi ++ c)))
        (expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1)
      s2.instr_beq = 0#1 ∧ s2.instr_bne = 0#1 ∧ s2.instr_blt = 0#1 ∧ s2.instr_bge = 0#1 ∧
      s2.instr_bltu = 0#1 ∧ s2.instr_bgeu = 0#1 ∧ s2.instr_ecall_ebreak = 0#1 ∧
      s2.instr_fence = 0#1 ∧
      s2.mem = ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩ ∧
      s2.aluImm = ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩ ∧
      s2.aluReg = ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩ := by
    dsimp only; rw [decodeStage2Live_eq]; dsimp only [mkStage1Dec]
    rw [h5, h6, h7, h8, h9, h73, h0f, hNe9002]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hS2 with ⟨b1, b2, b3, b4, b5, b6, b7, b8, bm, ba, br⟩
  rw [h1, h2, h3, h4, b1, b2, b3, b4, b5, b6, b7, b8] at hFl
  rw [bm] at hMem; rw [ba] at hAi; rw [br] at hAr
  exact ⟨by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; rfl,
    by rw [hFl], by rw [hPcpi]; exact mul_none_of_lo2_ne3 _ hLo2⟩

private theorem rvc_illegal_q0 (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (hq : c.extractLsb' 0 2 = 0#2) (hIll : Kraken.RISCV.rvcLegal c = false) :
    let out := decodePipe2 dec0 pcpi0 curMq (hi ++ c)
    instrTrapLive out.dec = 1#1 ∧ out.dec.flow.instr_ecall_ebreak = 0#1 ∧
    PicoFastMul.decodeMulKind out.pcpi_insn = none := by
  rw [rvcLegal_q0 c hq] at hIll
  have hLo2 : (expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1).extractLsb' 0 2 = 0#2 :=
    (expandRvc_lo2_eq curMq hi c (by rw [hq]; decide)).trans hq
  apply rvc_illegal_trap_core dec0 pcpi0 curMq hi c _
    (by rw [hLo2]; decide) (lo16_ne_9002_of_lo2 _ (by rw [hLo2]; decide))
  rw [stage1_q0 hi c hq]; dsimp only
  rcases bv3_cases (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
  · rw [hf3] at hIll ⊢; change (c.extractLsb' 5 8 != 0#8) = false at hIll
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
  rw [rvcLegal_q1 c hq] at hIll
  have hLo2 : (expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1).extractLsb' 0 2 = 1#2 :=
    (expandRvc_lo2_eq curMq hi c (by rw [hq]; decide)).trans hq
  apply rvc_illegal_trap_core dec0 pcpi0 curMq hi c _
    (by rw [hLo2]; decide) (lo16_ne_9002_of_lo2 _ (by rw [hLo2]; decide))
  rw [stage1_q1 hi c hq]; dsimp only
  rcases bv3_cases (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
  · rw [hf3] at hIll; cases hIll
  · rw [hf3] at hIll; cases hIll
  · rw [hf3] at hIll; cases hIll
  · rw [hf3] at hIll ⊢
    have hnz : ((c.extractLsb' 12 1 != 0#1) || (c.extractLsb' 2 5 != 0#5)) = false := by
      rw [c_b12_bne, ← c_immNz_eq]; exact hIll
    rw [hnz]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hf3] at hIll ⊢
    have ⟨hsubNe, hb12T⟩ : (c.extractLsb' 10 2 == 2#2) = false ∧ c.getLsbD 12 = true := by
      cases h1 : (c.extractLsb' 10 2 == 2#2) <;> cases h2 : c.getLsbD 12 <;>
        rw [h1, h2] at hIll <;> first | exact ⟨rfl, rfl⟩ | cases hIll
    have hb12 : c.extractLsb' 12 1 = 1#1 := by
      rcases bv1_cases (c.extractLsb' 12 1) with h | h
      · have : c.getLsbD 12 = false := by rw [← c_b12_bne, h]; rfl
        rw [this] at hb12T; cases hb12T
      · exact h
    have h103ne : (c.extractLsb' 10 3 == 3#3) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg (BitVec.extractLsb' 2 1) heq
      rw [bv_extract_extract c (by decide), hb12] at this; exact absurd this (by decide)
    rw [hsubNe, hb12, h103ne]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
    change BitVec.ofBool (false || false || false ||
      (true && !(c.extractLsb' 11 1 != 0#1) && false) || false) = 0#1
    simp only [Bool.and_false]; rfl
  · rw [hf3] at hIll; cases hIll
  · rw [hf3] at hIll; cases hIll
  · rw [hf3] at hIll; cases hIll

private theorem rvc_illegal_q2_odd (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (hq : c.extractLsb' 0 2 = 2#2)
    (hf3 : c.extractLsb' 13 3 = 1#3 ∨ c.extractLsb' 13 3 = 3#3 ∨
           c.extractLsb' 13 3 = 5#3 ∨ c.extractLsb' 13 3 = 7#3) :
    let out := decodePipe2 dec0 pcpi0 curMq (hi ++ c)
    instrTrapLive out.dec = 1#1 ∧ out.dec.flow.instr_ecall_ebreak = 0#1 ∧
    PicoFastMul.decodeMulKind out.pcpi_insn = none := by
  have hLo2 : (expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1).extractLsb' 0 2 = 2#2 :=
    (expandRvc_lo2_eq curMq hi c (by rw [hq]; decide)).trans hq
  apply rvc_illegal_trap_core dec0 pcpi0 curMq hi c _ (by rw [hLo2]; decide)
  · apply lo16_ne_9002_of_cF3
    rw [expandRvc_q2 curMq hi c hq]
    rcases hf3 with h | h | h | h <;> (
      rw [h]; change (hi ++ c).extractLsb' 13 3 ≠ 4#3; rw [hi_c_ext hi c 13 3, h]; decide)
  · rw [stage1_q2 hi c hq]; dsimp only
    rcases hf3 with h | h | h | h <;> (rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

private theorem rvc_illegal_q2 (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (hi c : BitVec 16) (hq : c.extractLsb' 0 2 = 2#2) (hIll : Kraken.RISCV.rvcLegal c = false) :
    let out := decodePipe2 dec0 pcpi0 curMq (hi ++ c)
    instrTrapLive out.dec = 1#1 ∧ out.dec.flow.instr_ecall_ebreak = 0#1 ∧
    PicoFastMul.decodeMulKind out.pcpi_insn = none := by
  rw [rvcLegal_q2 c hq] at hIll
  have hLo2 : (expandRvcMemLive curMq (hi ++ c) 1#1 1#1 1#1).extractLsb' 0 2 ≠ 3#2 := by
    rw [expandRvc_lo2_eq curMq hi c (by rw [hq]; decide), hq]; decide
  rcases bv3_cases (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
  · rw [hf3] at hIll
    have hb12 : c.extractLsb' 12 1 = 1#1 := by
      rcases bv1_cases (c.extractLsb' 12 1) with h | h
      · have : c.getLsbD 12 = false := by rw [← c_b12_bne, h]; rfl
        rw [this] at hIll; cases hIll
      · exact h
    apply rvc_illegal_trap_core dec0 pcpi0 curMq hi c _ hLo2
    · apply lo16_ne_9002_of_bit15
      rw [expandRvc_q2 curMq hi c hq, hf3]
      change (0#7 ++ ((hi ++ c).extractLsb' 15 10 ++ (1#3 ++
        (hi ++ c).extractLsb' 0 12))).extractLsb' 15 1 = 0#1
      rw [(mq_r_fields 0#7 ((hi ++ c).extractLsb' 15 10) 1#3 ((hi ++ c).extractLsb' 0 12)).2.2.1,
        bv_extract_extract (hi ++ c) (by decide), hi_c_ext hi c 15 1]
      have := congrArg (BitVec.extractLsb' 2 1) hf3
      rw [bv_extract_extract c (by decide)] at this; exact this
    · rw [stage1_q2 hi c hq]; dsimp only; rw [hf3, hb12]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact rvc_illegal_q2_odd dec0 pcpi0 curMq hi c hq (Or.inl hf3)
  · rw [hf3] at hIll; change (c.extractLsb' 7 5 != 0#5) = false at hIll
    apply rvc_illegal_trap_core dec0 pcpi0 curMq hi c _ hLo2
    · apply lo16_ne_9002_of_f3
      rw [expandRvc_q2 curMq hi c hq, hf3]
      change ((_ : BitVec 12) ++ ((hi ++ c).extractLsb' 15 5 ++ (2#3 ++
        (hi ++ c).extractLsb' 0 12))).extractLsb' 12 3 ≠ 1#3
      rw [(mq_i_fields _ ((hi ++ c).extractLsb' 15 5) 2#3 ((hi ++ c).extractLsb' 0 12)).2.1]; decide
    · rw [stage1_q2 hi c hq]; dsimp only; rw [hf3, hIll]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact rvc_illegal_q2_odd dec0 pcpi0 curMq hi c hq (Or.inr (Or.inl hf3))
  · rw [hf3] at hIll
    have ⟨hgb12, hrs2f, hrdf⟩ :
        c.getLsbD 12 = false ∧ (c.extractLsb' 2 5 != 0#5) = false ∧
        (c.extractLsb' 7 5 != 0#5) = false := by
      cases h1 : c.getLsbD 12 <;> cases h2 : (c.extractLsb' 2 5 != 0#5) <;>
        cases h3 : (c.extractLsb' 7 5 != 0#5) <;> rw [h1, h2, h3] at hIll <;>
        first | exact ⟨rfl, rfl, rfl⟩ | cases hIll
    have hb12 : c.extractLsb' 12 1 = 0#1 := by
      rcases bv1_cases (c.extractLsb' 12 1) with h | h
      · exact h
      · have : c.getLsbD 12 = true := by rw [← c_b12_bne, h]; rfl
        rw [this] at hgb12; cases hgb12
    have hrs2 : c.extractLsb' 2 5 = 0#5 := by
      by_cases h : c.extractLsb' 2 5 = 0#5
      · exact h
      · rw [bne_iff_ne.mpr h] at hrs2f; cases hrs2f
    apply rvc_illegal_trap_core dec0 pcpi0 curMq hi c _ hLo2
    · apply lo16_ne_9002_of_f3
      rw [expandRvc_q2 curMq hi c hq, hf3, hb12, hrs2]
      change (0#12 ++ ((hi ++ c).extractLsb' 15 5 ++ (0#3 ++
        (hi ++ c).extractLsb' 0 12))).extractLsb' 12 3 ≠ 1#3
      rw [(mq_i_fields 0#12 ((hi ++ c).extractLsb' 15 5) 0#3 ((hi ++ c).extractLsb' 0 12)).2.1]
      decide
    · rw [stage1_q2 hi c hq]; dsimp only; rw [hf3, hb12, hrs2, hrdf]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact rvc_illegal_q2_odd dec0 pcpi0 curMq hi c hq (Or.inr (Or.inr (Or.inl hf3)))
  · rw [hf3] at hIll; cases hIll
  · exact rvc_illegal_q2_odd dec0 pcpi0 curMq hi c hq (Or.inr (Or.inr (Or.inr hf3)))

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
    rw [rvcLegal_q2 c hq, hf3, show c.getLsbD 12 = true by rw [← c_b12_bne, hb12]; rfl]; rfl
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
