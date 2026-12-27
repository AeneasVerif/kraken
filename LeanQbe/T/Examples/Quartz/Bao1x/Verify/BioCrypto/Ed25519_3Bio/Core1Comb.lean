/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFieldMulSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.RodataCert
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Core 1 Scalar Odd-Adjust & 2×6 Comb Command Extractor (`Ed25519_3Bio.Core1Comb`)

Zero-Kraken-TCB `CoreIoExec` verification of Core 1's pure scalar preprocessing and comb-digit
extraction routines (`ed25519_3core_c1.S`):
1. `readWords_rodata8`: generic `.rodata` 8-word loader from `coreImemLoaded c im`.
2. `.Lc1_odd` (`0x0586..0x05d2`): constant-time odd-adjust `k = r + ((r & 1) - 1) & L` fused
   with `>> 1` and top sentinel `b[8] = 128`, producing exact 9-word `combBits 264 (oddAdjustL r)`.
3. `c1_get_both_cmds` (`0x052a..0x057e`): extracts 6-bit comb slices for `h ∈ {1, 0}` at column
   `j < 22`, encoding `(neg, idx)` into 32-bit command words `combCmdWord h b j`.

Both routines have 100% secret-independent, purely `.pure` PC traces.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_getElem imemAgreeOutside imemAgreeOutside_writeWord
   bv32_even_and_not1 bv32_add_carry_eq)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)
open LeanQbe.T.Examples.Crypto.Ed25519 (edL)

@[expose] public section

/-! ## 1. Generic `.rodata` Slice Loader, Pure Command-Word Spec, & Exact PC Traces -/

/-- Any 8-word slice at word offset `off` inside `.rodata` of core `c` reads directly from `im`. -/
theorem readWords_rodata8 (c : Fin 3) (im : Imem) (off : Nat)
    (hload : coreImemLoaded c im) (hlt : off + 8 ≤ coreRodataLen c) :
    readWords im (BitVec.ofNat 32 (coreRodataBase c + 4 * off)) 8 =
      ((imgOfCore c).rodataWords.drop off).take 8 := by
  have hBaseLt : coreRodataBase c + 4 * (off + 8) ≤ 0x1000 := by
    have h1 := coreImageWords_le_stackWord c
    have h2 := coreStackWord_lt_1024 c
    unfold coreRodataBase coreImageWords at *
    omega
  have hLenR : (imgOfCore c).rodataWords.length = coreRodataLen c := coreRodataLen_exact c
  apply List.ext_getElem
  · simp [readWords_length, hLenR]
    omega
  · intro k hk1 hk2
    have hk : k < 8 := by
      rw [readWords_length] at hk1
      exact hk1
    rw [readWords_getElem im _ 8 k hk (by simp only [BitVec.toNat_ofNat]; omega)]
    have hIdx : ((BitVec.ofNat 32 (coreRodataBase c + 4 * off) +
        BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        BitVec.ofNat 10 (coreRodataWord c + (off + k)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow, coreRodataBase]
      omega
    rw [hIdx, hload.2 (off + k) (by omega), List.getElem_take, List.getElem_drop]

/-- Exact 32-bit command word emitted by `c1_get_both_cmds` for half `h : Fin 2`, comb bits `b`,
and column `j`: low 11 bits = `32 * idx + 1024 * h.val`, bit 31 = `neg`. -/
def combCmdWord (h : Fin 2) (b j : Nat) : BitVec 32 :=
  let (neg, idx) := combDecodeCmd 6 (combExtractBits 6 22 b h.val j)
  BitVec.ofNat 32 (32 * idx + 1024 * h.val) ||| (if neg then 0x80000000#32 else 0#32)

theorem combCmdWord_off (h : Fin 2) (b j : Nat) :
    let (_, idx) := combDecodeCmd 6 (combExtractBits 6 22 b h.val j)
    (combCmdWord h b j &&& 0x7ff#32).toNat = 32 * idx + 1024 * h.val ∧ idx < 32 := by
  dsimp only [combCmdWord, combDecodeCmd]
  simp only [Nat.reduceSub, Nat.reducePow]
  have hlo : combExtractBits 6 22 b h.val j % 32 < 32 := Nat.mod_lt _ (by decide)
  by_cases hneg : combExtractBits 6 22 b h.val j / 32 = 0
  · simp only [hneg, beq_self_eq_true, ↓reduceIte]
    have hlt : 32 * (31 - combExtractBits 6 22 b h.val j % 32) + 1024 * h.val < 2048 := by
      have := h.isLt
      omega
    refine ⟨?_, by omega⟩
    simp only [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt
        (by omega : 32 * (31 - combExtractBits 6 22 b h.val j % 32) + 1024 * h.val < 2 ^ 32)]
    rw [Nat.and_or_distrib_right, show 0x80000000 % 2 ^ 32 &&& 0x7ff % 2 ^ 32 = 0 by decide,
      Nat.or_zero, show (0x7ff : Nat) % 2 ^ 32 = 2 ^ 11 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  · simp only [beq_eq_false_iff_ne.mpr hneg, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero]
    have hlt : 32 * (combExtractBits 6 22 b h.val j % 32) + 1024 * h.val < 2048 := by
      have := h.isLt
      omega
    refine ⟨?_, hlo⟩
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt
        (by omega : 32 * (combExtractBits 6 22 b h.val j % 32) + 1024 * h.val < 2 ^ 32),
      show (0x7ff : Nat) % 2 ^ 32 = 2 ^ 11 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hlt]

theorem combCmdWord_neg (h : Fin 2) (b j : Nat) :
    let (neg, _) := combDecodeCmd 6 (combExtractBits 6 22 b h.val j)
    (combCmdWord h b j).slt 0#32 = neg := by
  dsimp only [combCmdWord, combDecodeCmd]
  simp only [Nat.reduceSub, Nat.reducePow]
  have hlo : combExtractBits 6 22 b h.val j % 32 < 32 := Nat.mod_lt _ (by decide)
  by_cases hneg : combExtractBits 6 22 b h.val j / 32 = 0
  · simp only [hneg, beq_self_eq_true, ↓reduceIte, BitVec.slt, BitVec.toInt]
    have hlt : 32 * (31 - combExtractBits 6 22 b h.val j % 32) + 1024 * h.val < 2048 := by
      have := h.isLt
      omega
    have hOr : (BitVec.ofNat 32 (32 * (31 - combExtractBits 6 22 b h.val j % 32) + 1024 * h.val) |||
        0x80000000#32).toNat ≥ 2 ^ 31 := by
      simp only [BitVec.toNat_or, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt
          (by omega : 32 * (31 - combExtractBits 6 22 b h.val j % 32) + 1024 * h.val < 2 ^ 32)]
      have htest := Nat.testBit_or (32 * (31 - combExtractBits 6 22 b h.val j % 32) + 1024 * h.val)
        (0x80000000 % 2 ^ 32) 31
      have h1 : (0x80000000 % 2 ^ 32 : Nat).testBit 31 = true := by decide
      rw [h1, Bool.or_true] at htest
      exact Nat.ge_two_pow_of_testBit htest
    have hLt32 :=
      (BitVec.ofNat 32 (32 * (31 - combExtractBits 6 22 b h.val j % 32) + 1024 * h.val) |||
      0x80000000#32).isLt
    have hZ : (0#32 : BitVec 32).toNat = 0 := rfl
    simp only [hZ]
    split
    · omega
    · simp only [decide_eq_true_eq]
      omega
  · simp only [beq_eq_false_iff_ne.mpr hneg, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero,
      BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat]
    have hlt : 32 * (combExtractBits 6 22 b h.val j % 32) + 1024 * h.val < 2048 := by
      have := h.isLt
      omega
    split <;> simp <;> omega

/-- Pure PC trace of one `.Lcmd_bit` iteration (`0x0540..0x0558`). -/
noncomputable def c1CmdBitOffs : List Nat :=
  [0x0540, 0x0544, 0x0546, 0x0548, 0x054a, 0x054c, 0x0550, 0x0552, 0x0554, 0x0556, 0x0558]

/-- Pure PC trace of `.Lcmd_bit` decode tail (`0x055a..0x0570`). -/
noncomputable def c1CmdDecodeOffs : List Nat :=
  [0x055a, 0x055e, 0x0560, 0x0562, 0x0564, 0x0566, 0x056a, 0x056c, 0x056e, 0x0570]

/-- Exact 100%-pure, secret-independent PC trace of `c1_get_both_cmds` (`0x052a..0x057c`). -/
noncomputable def c1GetBothCmdsTrace : List (BitVec 32 × BioIoOp) :=
  pureOffsTrace 0 (
    [0x052a, 0x052c, 0x0530, 0x0532, 0x0534, 0x0538, 0x053c, 0x053e] ++
    c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++
    c1CmdDecodeOffs ++ [0x0572, 0x0574, 0x0576] ++
    [0x0530, 0x0532, 0x0538, 0x053c, 0x053e] ++
    c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++
    c1CmdDecodeOffs ++ [0x0578, 0x057a, 0x057c])

/-- Pure PC trace of one `.Lc1_odd` loop iteration (`0x0598..0x05c2`). -/
noncomputable def c1OddIterOffs : List Nat :=
  [0x0598, 0x059a, 0x059c, 0x059e, 0x05a0, 0x05a4, 0x05a6, 0x05aa,
   0x05ac, 0x05b0, 0x05b4, 0x05b8, 0x05bc, 0x05be, 0x05c0, 0x05c2]

/-- Exact 100%-pure, secret-independent PC trace of Core 1 scalar odd-adjust (`0x0586..0x05d2`). -/
noncomputable def c1OddAdjustTrace : List (BitVec 32 × BioIoOp) :=
  pureOffsTrace 0 (
    [0x0586, 0x0588, 0x058a, 0x058c, 0x0590, 0x0594, 0x0596] ++
    c1OddIterOffs ++ c1OddIterOffs ++ c1OddIterOffs ++ c1OddIterOffs ++
    c1OddIterOffs ++ c1OddIterOffs ++ c1OddIterOffs ++ c1OddIterOffs ++
    [0x05c4, 0x05c6, 0x05ca, 0x05cc, 0x05d0])

end

/-! ## 2. Arithmetic & Bit-Extraction Helpers -/

private theorem bv32_add_k_toNat' {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem nat_or_pow2_eq_add (x k : Nat) (hx : x < 2 ^ k) : x ||| 2 ^ k = x + 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : i < k
  · have hne : k ≠ i := by omega
    simp only [decide_eq_false hne, Bool.or_false]
    have hdiv : (x + 2 ^ k) / 2 ^ i = x / 2 ^ i + 2 ^ (k - i) := by
      have : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [this, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
    have hpow2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      rw [← Nat.pow_succ']
      exact congrArg (2 ^ ·) (by omega)
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, hpow2, Nat.one_and_eq_mod_two,
      Nat.add_mul_mod_self_left]
  · by_cases heq : i = k
    · subst heq
      simp only [decide_true, Bool.or_true, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.one_and_eq_mod_two]
      rw [Nat.add_div_right _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hx]
      decide
    · have hne : k ≠ i := by omega
      have hgt : k < i := by omega
      have hlt2 : x + 2 ^ k < 2 ^ i := by
        have h1 : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.pow_succ] at h1
        omega
      simp only [decide_eq_false hne, Bool.or_false, Nat.testBit_lt_two_pow (by omega : x < 2 ^ i),
        Nat.testBit_lt_two_pow hlt2]

private theorem nat_mul2_or_bit (x b : Nat) (hb : b < 2) : (x * 2) ||| b = x * 2 + b := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · simp
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit, Nat.one_and_eq_mod_two]
    | succ i =>
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, Nat.pow_succ']
      rw [show (1 : Nat) / (2 * 2 ^ i) = 0 by
        exact Nat.div_eq_of_lt (by have := Nat.one_le_pow i 2 (by decide); omega)]
      simp only [Nat.zero_mod, bne_self_eq_false, Bool.or_false]
      rw [Nat.mul_comm x 2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.mul_add_div (by decide), show (1 : Nat) / 2 = 0 from rfl, Nat.add_zero,
        Nat.mul_div_right x (by decide)]

private theorem limbs32Val_natBit (ws : List (BitVec 32)) (i : Nat) (hi : i / 32 < ws.length) :
    natBit (limbs32Val ws) i = ((ws.getD (i / 32) 0#32).toNat / 2 ^ (i % 32)) % 2 := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w rest ih =>
    by_cases h0 : i < 32
    · have hdiv : i / 32 = 0 := Nat.div_eq_of_lt h0
      have hmod : i % 32 = i := Nat.mod_eq_of_lt h0
      simp only [natBit, limbs32Val, hdiv, hmod, List.getD_cons_zero]
      have hpow : 2 ^ 32 = 2 ^ i * 2 ^ (32 - i) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
      have hpow2 : 2 ^ (32 - i) = 2 * 2 ^ (31 - i) := by
        rw [show 32 - i = (31 - i) + 1 by omega, Nat.pow_succ']
      rw [hpow2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    · have hdiv : i / 32 = (i - 32) / 32 + 1 := by omega
      have hmod : i % 32 = (i - 32) % 32 := by omega
      simp only [hdiv, hmod, List.getD_cons_succ]
      rw [← ih (i - 32) (by simp at hi; omega)]
      simp only [natBit, limbs32Val]
      have hpow : 2 ^ i = 2 ^ 32 * 2 ^ (i - 32) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt w.isLt, Nat.zero_add]

private theorem combBits_msb_eq (b h j : Nat) :
    combExtractBits 6 22 b h j =
      ((((((0 * 2 + natBit b (132 * h + 110 + j)) * 2 + natBit b (132 * h + 88 + j)) * 2 +
        natBit b (132 * h + 66 + j)) * 2 + natBit b (132 * h + 44 + j)) * 2 +
        natBit b (132 * h + 22 + j)) * 2 + natBit b (132 * h + j)) := by
  dsimp only [combExtractBits, combExtractBitsAux]
  simp only [show 6 * 22 * h = 132 * h by omega,
    show 132 * h + 22 * 0 + j = 132 * h + j by omega,
    show 132 * h + 22 * 1 + j = 132 * h + 22 + j by omega,
    show 132 * h + 22 * 2 + j = 132 * h + 44 + j by omega,
    show 132 * h + 22 * 3 + j = 132 * h + 66 + j by omega,
    show 132 * h + 22 * 4 + j = 132 * h + 88 + j by omega,
    show 132 * h + 22 * 5 + j = 132 * h + 110 + j by omega]
  omega

private theorem bv32_ushiftRight_toNat (x : BitVec 32) (n : Nat) :
    (x.ushiftRight n).toNat = x.toNat / 2 ^ n := by
  change (x >>> n).toNat = x.toNat / 2 ^ n
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem cmdDecode_bv_eq (bits : Nat) (hbits : bits < 64) (h : Fin 2) :
    let a0 := BitVec.ofNat 32 bits
    let a3 := a0.ushiftRight 5 + (-1 : Int64).toBitVec.setWidth 32
    let out := ((((a0 ^^^ a3) &&& 31#32) <<< 5) ||| (BitVec.ofNat 32 h.val <<< 10)) ||| (a3 <<< 31)
    out = BitVec.ofNat 32 (32 * (combDecodeCmd 6 bits).2 + 1024 * h.val) |||
      (if (combDecodeCmd 6 bits).1 then 0x80000000#32 else 0#32) := by
  dsimp only [combDecodeCmd]
  simp only [Nat.reduceSub, Nat.reducePow]
  have h10 : BitVec.ofNat 32 h.val <<< 10 = BitVec.ofNat 32 (1024 * h.val) := by
    rcases h with ⟨hv, hlt⟩
    match hv, hlt with
    | 0, _ =>
      dsimp only
      decide
    | 1, _ =>
      dsimp only
      decide
  rw [h10]
  have htop : (BitVec.ofNat 32 bits).ushiftRight 5 = BitVec.ofNat 32 (bits / 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv32_ushiftRight_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : bits < 2 ^ 32), Nat.mod_eq_of_lt (by omega : bits / 32 < 2 ^ 32)]
  rw [htop]
  have hdisj : ∀ idx : Nat, idx < 32 →
      (BitVec.ofNat 32 idx <<< 5) ||| BitVec.ofNat 32 (1024 * h.val) =
      BitVec.ofNat 32 (32 * idx + 1024 * h.val) := by
    intro idx hidx
    apply BitVec.eq_of_toNat_eq
    have hsh : (BitVec.ofNat 32 idx <<< 5).toNat = 32 * idx := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), show idx * 2 ^ 5 = 32 * idx by omega,
        Nat.mod_eq_of_lt (by omega : 32 * idx < 2 ^ 32)]
    have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · rw [BitVec.toNat_or, hsh, show (BitVec.ofNat 32 (1024 * (0 : Fin 2).val)).toNat = 0 from rfl,
        Nat.or_zero, BitVec.toNat_ofNat, show (0 : Fin 2).val = 0 from rfl, Nat.mul_zero,
          Nat.add_zero,
        Nat.mod_eq_of_lt (by omega : 32 * idx < 2 ^ 32)]
    · rw [BitVec.toNat_or, hsh, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (1 : Fin 2).val = 1 from rfl, Nat.mul_one,
        Nat.mod_eq_of_lt (by omega : 1024 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 32 * idx + 1024 < 2 ^ 32)]
      exact nat_or_pow2_eq_add (32 * idx) 10 (by omega)
  by_cases hlt32 : bits < 32
  · have hdiv0 : bits / 32 = 0 := Nat.div_eq_of_lt hlt32
    have hmod : bits % 32 = bits := Nat.mod_eq_of_lt hlt32
    simp only [hdiv0, hmod, beq_self_eq_true, ↓reduceIte]
    have ha3 : BitVec.ofNat 32 0 + (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    have hsh31 : (0xffffffff#32 : BitVec 32) <<< 31 = 0x80000000#32 := by decide
    rw [ha3, hsh31]
    have hxor : (BitVec.ofNat 32 bits ^^^ 0xffffffff#32) &&& 31#32 = BitVec.ofNat 32 (31 - bits) :=
      by
      apply BitVec.eq_of_toNat_eq
      have hnot : (BitVec.ofNat 32 bits ^^^ 0xffffffff#32) = ~~~(BitVec.ofNat 32 bits) := by
        rw [show (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.xor_allOnes]
      rw [hnot, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bits < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 31 - bits < 2 ^ 32),
        show (31 : Nat) % 2 ^ 32 = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      have : 2 ^ 32 - 1 - bits = (2 ^ 27 - 1) * 32 + (31 - bits) := by omega
      rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hxor, hdisj (31 - bits) (by omega)]
  · have hdiv1 : bits / 32 = 1 := by omega
    have hmod : bits % 32 = bits - 32 := by omega
    simp only [hdiv1, hmod, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
      BitVec.or_zero]
    have ha3 : BitVec.ofNat 32 1 + (-1 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hsh31 : (0#32 : BitVec 32) <<< 31 = 0#32 := by decide
    rw [ha3, hsh31, BitVec.xor_zero, BitVec.or_zero]
    have hand : BitVec.ofNat 32 bits &&& 31#32 = BitVec.ofNat 32 (bits - 32) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : bits < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : bits - 32 < 2 ^ 32),
        show (31 : Nat) % 2 ^ 32 = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      omega
    rw [hand, hdisj (bits - 32) (by omega)]

/-! ## 3. `c1_get_both_cmds` Execution Proof (`0x052a..0x057e`) -/

private noncomputable def c1CmdBitOps : List (Nat × MiniOp × Nat) :=
  [(0x0540, .imm .srli .x13 .x12 (Int64.ofNat 5), 4),
   (0x0544, .imm .slli .x13 .x13 (Int64.ofNat 2), 2),
   (0x0546, .bin .add .x13 .x13 .x4, 2),
   (0x0548, .lw .x14 .x13 0, 2),
   (0x054a, .imm .slli .x10 .x10 (Int64.ofNat 1), 2),
   (0x054c, .bin .srl .x14 .x14 .x12, 4),
   (0x0550, .imm .andi .x14 .x14 1, 2),
   (0x0552, .bin .or .x10 .x10 .x14, 2),
   (0x0554, .imm .addi .x12 .x12 (-22), 2),
   (0x0556, .imm .addi .x15 .x15 (-1), 2)]

private theorem dec_c1CmdBit : decodeSLBlock 1 0x0540 10 = some c1CmdBitOps := by decide +kernel
private theorem chk_c1CmdBitBr : checkBranchAt 1 0x0558 1 .x15 .x0 (-24) 2 = true := by
  decide +kernel

private theorem c1CmdBitStep_exec (st : BioCoreState) (im : Imem) (sp : BitVec 32)
    (bs : List (BitVec 32)) (pos cnt acc : Nat)
    (hsp : isCoreStackRange 1 sp 36) (hbsLen : bs.length = 9)
    (hbs : readWords im (sp + 96#32) 9 = bs)
    (hpos : pos < 264) (hcnt : 0 < cnt ∧ cnt ≤ 6) (hacc : acc < 32)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 0x0540)
    (hx2 : st.regs.X2 = sp) (hx4 : st.regs.X4 = sp + 96#32)
    (hx10 : st.regs.X10 = BitVec.ofNat 32 acc)
    (hx12 : st.regs.X12 = BitVec.ofNat 32 pos)
    (hx15 : st.regs.X15 = BitVec.ofNat 32 cnt) :
    CoreIoExec (activeCoreId 1) (pureOffsTrace 0 c1CmdBitOffs)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (if cnt = 1 then 0x055a else 0x0540) ∧
        s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = sp ∧ s.regs.X4 = sp + 96#32 ∧
        s.regs.X11 = st.regs.X11 ∧
        s.regs.X10 = BitVec.ofNat 32 (acc * 2 + natBit (limbs32Val bs) pos) ∧
        (22 ≤ pos → s.regs.X12 = BitVec.ofNat 32 (pos - 22)) ∧
        s.regs.X15 = BitVec.ofNat 32 (cnt - 1)) := by
  rcases hsp with ⟨hspLo, hspAl, hspLt⟩
  have hsp96 := bv32_add_k_toNat' (a := sp) (k := 96) (by omega)
  have hwIdx : pos / 32 < 9 := by omega
  have hSh : ((BitVec.ofNat 32 pos).ushiftRight (Int64.ofNat 5).toBitVec.toNat) <<<
      (Int64.ofNat 2).toBitVec.toNat = BitVec.ofNat 32 (4 * (pos / 32)) := by
    apply BitVec.eq_of_toNat_eq
    have h5 : (Int64.ofNat 5).toBitVec.toNat = 5 := rfl
    have h2 : (Int64.ofNat 2).toBitVec.toNat = 2 := rfl
    rw [h5, h2, BitVec.toNat_shiftLeft, bv32_ushiftRight_toNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 32), Nat.shiftLeft_eq]
    have h1 : pos / 2 ^ 5 * 2 ^ 2 = 4 * (pos / 32) := by omega
    rw [h1]
  have hAddr : BitVec.ofNat 32 (4 * (pos / 32)) + (sp + 96#32) =
      (sp + 96#32) + BitVec.ofNat 32 (4 * (pos / 32)) := BitVec.add_comm _ _
  have hLoc : isLocalWordAddr
    (BitVec.ofNat 32 (4 * (pos / 32)) + (sp + 96#32) + (0 : Int64).toBitVec.setWidth 32) := by
    rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, hAddr]
    have := bv32_add_k_toNat' (a := sp + 96#32) (k := 4 * (pos / 32)) (by omega)
    exact ⟨by omega, by omega⟩
  have hRdW : im.readWord (((sp + 96#32) + BitVec.ofNat 32 (4 * (pos / 32))).extractLsb' 2 10) =
      bs.getD (pos / 32) 0#32 := by
    have h1 := readWords_getElem im (sp + 96#32) 9 (pos / 32) hwIdx (by omega)
    rw [List.getD_eq_getElem?_getD, ← hbs,
      List.getElem?_eq_getElem (by rw [readWords_length]; omega), Option.getD_some, h1]
  have hBit : ((bs.getD (pos / 32) 0#32).ushiftRight ((BitVec.ofNat 32 pos).toNat % 32) &&&
      (1 : Int64).toBitVec.setWidth 32) = BitVec.ofNat 32 (natBit (limbs32Val bs) pos) := by
    rw [limbs32Val_natBit bs pos (by omega)]
    apply BitVec.eq_of_toNat_eq
    have h1 : ((1 : Int64).toBitVec.setWidth 32).toNat = 1 := rfl
    rw [BitVec.toNat_and, bv32_ushiftRight_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1,
      Nat.mod_eq_of_lt (by omega : pos < 2 ^ 32),
      show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega : ((bs.getD (pos / 32) 0#32).toNat / 2 ^ (pos % 32)) % 2 < 2 ^ 32)]
  have hAcc : (BitVec.ofNat 32 acc <<< (Int64.ofNat 1).toBitVec.toNat) |||
      BitVec.ofNat 32 (natBit (limbs32Val bs) pos) =
      BitVec.ofNat 32 (acc * 2 + natBit (limbs32Val bs) pos) := by
    have hnb : natBit (limbs32Val bs) pos < 2 := Nat.mod_lt _ (by decide)
    apply BitVec.eq_of_toNat_eq
    have h1 : (Int64.ofNat 1).toBitVec.toNat = 1 := rfl
    rw [h1, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : acc < 2 ^ 32), Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mod_eq_of_lt (by omega : acc * 2 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : natBit (limbs32Val bs) pos < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : acc * 2 + natBit (limbs32Val bs) pos < 2 ^ 32)]
    exact nat_mul2_or_bit acc (natBit (limbs32Val bs) pos) hnb
  have hCntDec : BitVec.ofNat 32 cnt +
    (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (cnt - 1) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : cnt < 2 ^ 32),
      show cnt + (2 ^ 32 - 1) = 2 ^ 32 + (cnt - 1) by omega, Nat.add_mod_left]
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2 hx4 hx10 hx12 hx15
  subst tr
  subst pwb
  subst hpc
  subst r2
  subst hx4
  subst hx10
  subst hx12
  subst hx15
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 0x0540,
     ⟨r1, sp, r3, sp + 96#32, r5, r6, r7, r8, r9, BitVec.ofNat 32 acc, r11,
      BitVec.ofNat 32 pos, r13, r14, BitVec.ofNat 32 cnt⟩,
     r26, r27, false, none⟩
  have hBlk := coreIoExec_of_slBlock 1 0x0540 10 c1CmdBitOps st0 im [] dec_c1CmdBit
    hload rfl rfl rfl (by
      dsimp only [st0, c1CmdBitOps, SLBlockPre, MiniPre, execMini, evalBinOp3, evalImmOp3,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      rw [hSh]
      exact ⟨trivial, trivial, trivial, hLoc, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial⟩)
  dsimp only [st0, c1CmdBitOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hBlk
  rw [hSh, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, hAddr, hRdW,
    hBit, hAcc, hCntDec] at hBlk
  have hTr : pureOffsTrace 0 c1CmdBitOffs =
      [(BitVec.ofNat 32 0x0540, .pure), (BitVec.ofNat 32 0x0544, .pure),
       (BitVec.ofNat 32 0x0546, .pure), (BitVec.ofNat 32 0x0548, .pure),
       (BitVec.ofNat 32 0x054a, .pure), (BitVec.ofNat 32 0x054c, .pure),
       (BitVec.ofNat 32 0x0550, .pure), (BitVec.ofNat 32 0x0552, .pure),
       (BitVec.ofNat 32 0x0554, .pure), (BitVec.ofNat 32 0x0556, .pure)] ++
      [(BitVec.ofNat 32 0x0558, .pure)] := by decide
  rw [hTr]
  refine hBlk.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hBr := coreIoExec_branch 1 0x0558 1 .x15 .x0 (-24) 2 (BitVec.ofNat 32 0x0540)
    (BitVec.ofNat 32 0x055a) s1 im chk_c1CmdBitBr (by decide) (by decide) hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; decide)
  refine hBr.conseq (fun _ _ h => h) fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
  rw [hs1] at hs2
  subst hs2
  subst hm2
  refine ⟨rfl, hld2, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
    rcases (by omega : cnt = 1 ∨ (cnt ≠ 1 ∧ 0 < cnt - 1)) with rfl | ⟨hne, hgt⟩
    · decide
    · have hne0 : (BitVec.ofNat 32 (cnt - 1) != 0#32) = true := by
        simp only [bne_iff_ne]
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega
      simp [hne, hne0]
  · intro hge
    apply BitVec.eq_of_toNat_eq
    have h22 : ((-22 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 22 := by decide
    rw [BitVec.toNat_add, h22, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pos < 2 ^ 32),
      show pos + (2 ^ 32 - 22) = 2 ^ 32 + (pos - 22) by omega, Nat.add_mod_left]

private theorem c1CmdHalf_exec (st : BioCoreState) (im : Imem) (sp : BitVec 32)
    (bs : List (BitVec 32)) (h : Fin 2) (j : Nat)
    (hsp : isCoreStackRange 1 sp 36) (hbsLen : bs.length = 9)
    (hbs : readWords im (sp + 96#32) 9 = bs)
    (hjRd : im.readWord ((sp + 132#32).extractLsb' 2 10) = BitVec.ofNat 32 j) (hjLt : j < 22)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 0x0530)
    (hx2 : st.regs.X2 = sp) (hx4 : st.regs.X4 = sp + 96#32)
    (hx11 : st.regs.X11 = BitVec.ofNat 32 h.val) :
    CoreIoExec (activeCoreId 1)
      (pureOffsTrace 0 (
        (if h.val = 1 then [0x0530, 0x0532, 0x0534, 0x0538, 0x053c, 0x053e]
         else [0x0530, 0x0532, 0x0538, 0x053c, 0x053e]) ++
        c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++
          c1CmdBitOffs ++
        c1CmdDecodeOffs))
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (if h.val = 1 then 0x0572 else 0x0578) ∧
        s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = sp ∧ s.regs.X4 = sp + 96#32 ∧
        s.regs.X10 = combCmdWord h (limbs32Val bs) j) := by
  rcases hsp with ⟨hspLo, hspAl, hspLt⟩
  have hLoc132 : isLocalWordAddr (sp + (132 : Int64).toBitVec.setWidth 32) := by
    rw [show (132 : Int64).toBitVec.setWidth 32 = 132#32 from rfl]
    have := bv32_add_k_toNat' (a := sp) (k := 132) (by omega)
    exact ⟨by omega, by omega⟩
  have hPre : CoreIoExec (activeCoreId 1)
      (pureOffsTrace 0 (if h.val = 1 then [0x0530, 0x0532, 0x0534, 0x0538, 0x053c, 0x053e]
        else [0x0530, 0x0532, 0x0538, 0x053c, 0x053e]))
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 0x0540 ∧ s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = sp ∧
        s.regs.X4 = sp + 96#32 ∧ s.regs.X10 = 0#32 ∧ s.regs.X11 = BitVec.ofNat 32 h.val ∧
        s.regs.X12 = BitVec.ofNat 32 (132 * h.val + 110 + j) ∧ s.regs.X15 = 6#32) := by
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, tr, pwb⟩
    dsimp only at hnt hnp hpc hx2 hx4 hx11
    subst tr
    subst pwb
    subst hpc
    subst r2
    subst hx4
    subst hx11
    let st0 : BioCoreState :=
      ⟨BitVec.ofNat 32 0x0530,
       ⟨r1, sp, r3, sp + 96#32, r5, r6, r7, r8, r9, r10, BitVec.ofNat 32 h.val, r12, r13, r14, r15⟩,
       r26, r27, false, none⟩
    have hL0 := coreIoExec_of_slBlock 1 0x0530 1 [(0x0530, .lw .x12 .x2 132, 2)] st0 im []
      (by decide +kernel) hload rfl rfl rfl
      (by dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        BioRegs.get]; exact ⟨hLoc132, trivial⟩)
    dsimp only [st0, evalSLBlock, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get,
      BioRegs.set] at hL0
    rw [show (132 : Int64).toBitVec.setWidth 32 = 132#32 from rfl, hjRd] at hL0
    rcases h with ⟨hv, hlt⟩
    match hv, hlt with
    | 1, _ =>
      have hT : pureOffsTrace 0 [0x0530, 0x0532, 0x0534, 0x0538, 0x053c, 0x053e] =
          [(BitVec.ofNat 32 0x0530, .pure)] ++
          ([(BitVec.ofNat 32 0x0532, .pure)] ++
            [(BitVec.ofNat 32 0x0534, .pure), (BitVec.ofNat 32 0x0538, .pure),
             (BitVec.ofNat 32 0x053c, .pure), (BitVec.ofNat 32 0x053e, .pure)]) := by decide
      simp only [↓reduceIte]
      rw [hT]
      refine hL0.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
      subst m1
      have hBr := coreIoExec_branch 1 0x0532 0 .x11 .x0 6 2 (BitVec.ofNat 32 0x0538)
        (BitVec.ofNat 32 0x0534) s1 im (by decide +kernel) (by decide) (by decide) hld1 hnt1 hnp1
        (by rw [hs1]; dsimp only; decide)
      refine hBr.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
      rw [hs1] at hs2
      subst m2
      have hs2Eq : s2 = ⟨BitVec.ofNat 32 0x0534,
          ⟨r1, sp, r3, sp + 96#32, r5, r6, r7, r8, r9, r10, 1#32, BitVec.ofNat 32 j, r13, r14, r15⟩,
          r26, r27, false, none⟩ := by
        rw [hs2]
        simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
        rfl
      have hB := coreIoExec_of_slBlock 1 0x0534 4
        [(0x0534, .imm .addi .x12 .x12 132, 4), (0x0538, .imm .addi .x12 .x12 110, 4),
         (0x053c, .imm .addi .x10 .x0 0, 2), (0x053e, .imm .addi .x15 .x0 6, 2)]
        s2 im [] (by decide +kernel) hld2 hnt2 hnp2 (by rw [hs2Eq])
        (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial, trivial,
          trivial⟩)
      dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set] at hB
      refine hB.conseq (fun _ _ h => h) fun s3 m3 ⟨hs3, hm3, hld3, _, _⟩ => ?_
      rw [hs2Eq] at hs3
      subst hs3
      subst hm3
      refine ⟨rfl, hld3, rfl, rfl, by dsimp only; decide, rfl, rfl, rfl, by dsimp only; decide, rfl,
        ?_, by dsimp only; decide⟩
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [show ((132 : Int64).toBitVec.setWidth 32).toNat = 132 from rfl,
        show ((110 : Int64).toBitVec.setWidth 32).toNat = 110 from rfl]; omega
    | 0, _ =>
      have hT : pureOffsTrace 0 [0x0530, 0x0532, 0x0538, 0x053c, 0x053e] =
          [(BitVec.ofNat 32 0x0530, .pure)] ++
          ([(BitVec.ofNat 32 0x0532, .pure)] ++
            [(BitVec.ofNat 32 0x0538, .pure), (BitVec.ofNat 32 0x053c, .pure),
             (BitVec.ofNat 32 0x053e, .pure)]) := by decide
      simp only [show (0 = 1) = False by decide, ↓reduceIte]
      rw [hT]
      refine hL0.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
      subst m1
      have hBr := coreIoExec_branch 1 0x0532 0 .x11 .x0 6 2 (BitVec.ofNat 32 0x0538)
        (BitVec.ofNat 32 0x0534) s1 im (by decide +kernel) (by decide) (by decide) hld1 hnt1 hnp1
        (by rw [hs1]; dsimp only; decide)
      refine hBr.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
      rw [hs1] at hs2
      subst m2
      have hs2Eq : s2 = ⟨BitVec.ofNat 32 0x0538,
          ⟨r1, sp, r3, sp + 96#32, r5, r6, r7, r8, r9, r10, 0#32, BitVec.ofNat 32 j, r13, r14, r15⟩,
          r26, r27, false, none⟩ := by
        rw [hs2]
        simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
        rfl
      have hB := coreIoExec_of_slBlock 1 0x0538 3
        [(0x0538, .imm .addi .x12 .x12 110, 4),
         (0x053c, .imm .addi .x10 .x0 0, 2), (0x053e, .imm .addi .x15 .x0 6, 2)]
        s2 im [] (by decide +kernel) hld2 hnt2 hnp2 (by rw [hs2Eq])
        (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial, trivial⟩)
      dsimp only [evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
        BioRegs.get, BioRegs.set] at hB
      refine hB.conseq (fun _ _ h => h) fun s3 m3 ⟨hs3, hm3, hld3, _, _⟩ => ?_
      rw [hs2Eq] at hs3
      subst hs3
      subst hm3
      refine ⟨rfl, hld3, rfl, rfl, by dsimp only; decide, rfl, rfl, rfl, by dsimp only; decide, rfl,
        ?_, by dsimp only; decide⟩
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [show ((110 : Int64).toBitVec.setWidth 32).toNat = 110 from rfl]
      omega
  have hTrAll : pureOffsTrace 0 (
      (if h.val = 1 then [0x0530, 0x0532, 0x0534, 0x0538, 0x053c, 0x053e]
       else [0x0530, 0x0532, 0x0538, 0x053c, 0x053e]) ++
      c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++
        c1CmdBitOffs ++
      c1CmdDecodeOffs) =
      pureOffsTrace 0 (if h.val = 1 then [0x0530, 0x0532, 0x0534, 0x0538, 0x053c, 0x053e]
        else [0x0530, 0x0532, 0x0538, 0x053c, 0x053e]) ++
      (pureOffsTrace 0 c1CmdBitOffs ++ (pureOffsTrace 0 c1CmdBitOffs ++
        (pureOffsTrace 0 c1CmdBitOffs ++ (pureOffsTrace 0 c1CmdBitOffs ++
          (pureOffsTrace 0 c1CmdBitOffs ++ (pureOffsTrace 0 c1CmdBitOffs ++
            pureOffsTrace 0 c1CmdDecodeOffs)))))) := by
    simp only [pureOffsTrace, List.map_append, List.append_assoc]
  rw [hTrAll]
  refine hPre.bind fun s0 m0 ⟨hm0, hld0, hnt0, hnp0, hpc0, hx1_0, hx2_0, hx4_0, hx10_0, hx11_0,
      hx12_0, hx15_0⟩ => ?_
  subst m0
  have hb5 : natBit (limbs32Val bs) (132 * h.val + 110 + j) < 2 := Nat.mod_lt _ (by decide)
  have hb4 : natBit (limbs32Val bs) (132 * h.val + 88 + j) < 2 := Nat.mod_lt _ (by decide)
  have hb3 : natBit (limbs32Val bs) (132 * h.val + 66 + j) < 2 := Nat.mod_lt _ (by decide)
  have hb2 : natBit (limbs32Val bs) (132 * h.val + 44 + j) < 2 := Nat.mod_lt _ (by decide)
  have hb1 : natBit (limbs32Val bs) (132 * h.val + 22 + j) < 2 := Nat.mod_lt _ (by decide)
  have hb0 : natBit (limbs32Val bs) (132 * h.val + j) < 2 := Nat.mod_lt _ (by decide)
  have hS5 := c1CmdBitStep_exec s0 im sp bs (132 * h.val + 110 + j) 6 0
    ⟨hspLo, hspAl, hspLt⟩ hbsLen hbs (by have := h.isLt; omega) (by decide) (by decide)
    hld0 hnt0 hnp0 hpc0 hx2_0 hx4_0 hx10_0 hx12_0 hx15_0
  refine hS5.bind fun s1 m1 ⟨hm1, hld1, hnt1, hnp1, hpc1, hx1_1, hx2_1, hx4_1, hx11_1, hx10_1,
      hx12_1, hx15_1⟩ => ?_
  subst m1
  have hS4 := c1CmdBitStep_exec s1 im sp bs (132 * h.val + 88 + j) 5 _
    ⟨hspLo, hspAl, hspLt⟩ hbsLen hbs (by have := h.isLt; omega) (by decide) (by omega)
    hld1 hnt1 hnp1 hpc1 hx2_1 hx4_1 hx10_1
      (by
        simpa [show 132 * h.val + 110 + j - 22 = 132 * h.val + 88 + j by omega]
          using hx12_1 (by omega)) hx15_1
  refine hS4.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hx1_2, hx2_2, hx4_2, hx11_2, hx10_2,
      hx12_2, hx15_2⟩ => ?_
  subst m2
  have hS3 := c1CmdBitStep_exec s2 im sp bs (132 * h.val + 66 + j) 4 _
    ⟨hspLo, hspAl, hspLt⟩ hbsLen hbs (by have := h.isLt; omega) (by decide) (by omega)
    hld2 hnt2 hnp2 hpc2 hx2_2 hx4_2 hx10_2
      (by
        simpa [show 132 * h.val + 88 + j - 22 = 132 * h.val + 66 + j by omega]
          using hx12_2 (by omega)) hx15_2
  refine hS3.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx1_3, hx2_3, hx4_3, hx11_3, hx10_3,
      hx12_3, hx15_3⟩ => ?_
  subst m3
  have hS2 := c1CmdBitStep_exec s3 im sp bs (132 * h.val + 44 + j) 3 _
    ⟨hspLo, hspAl, hspLt⟩ hbsLen hbs (by have := h.isLt; omega) (by decide) (by omega)
    hld3 hnt3 hnp3 hpc3 hx2_3 hx4_3 hx10_3
      (by
        simpa [show 132 * h.val + 66 + j - 22 = 132 * h.val + 44 + j by omega]
          using hx12_3 (by omega)) hx15_3
  refine hS2.bind fun s4 m4 ⟨hm4, hld4, hnt4, hnp4, hpc4, hx1_4, hx2_4, hx4_4, hx11_4, hx10_4,
      hx12_4, hx15_4⟩ => ?_
  subst m4
  have hS1 := c1CmdBitStep_exec s4 im sp bs (132 * h.val + 22 + j) 2 _
    ⟨hspLo, hspAl, hspLt⟩ hbsLen hbs (by have := h.isLt; omega) (by decide) (by omega)
    hld4 hnt4 hnp4 hpc4 hx2_4 hx4_4 hx10_4
      (by
        simpa [show 132 * h.val + 44 + j - 22 = 132 * h.val + 22 + j by omega]
          using hx12_4 (by omega)) hx15_4
  refine hS1.bind fun s5 m5 ⟨hm5, hld5, hnt5, hnp5, hpc5, hx1_5, hx2_5, hx4_5, hx11_5, hx10_5,
      hx12_5, hx15_5⟩ => ?_
  subst m5
  have hS0 := c1CmdBitStep_exec s5 im sp bs (132 * h.val + j) 1 _
    ⟨hspLo, hspAl, hspLt⟩ hbsLen hbs (by have := h.isLt; omega) (by decide) (by omega)
    hld5 hnt5 hnp5 hpc5 hx2_5 hx4_5 hx10_5
      (by
        simpa [show 132 * h.val + 22 + j - 22 = 132 * h.val + j by omega]
          using hx12_5 (by omega)) hx15_5
  refine hS0.bind fun s6 m6 ⟨hm6, hld6, hnt6, hnp6, hpc6, hx1_6, hx2_6, hx4_6, hx11_6, hx10_6,
      _, _⟩ => ?_
  subst m6
  rw [← combBits_msb_eq (limbs32Val bs) h.val j] at hx10_6
  let bits := combExtractBits 6 22 (limbs32Val bs) h.val j
  have hbitsLt : bits < 64 := by
    have := combBits_msb_eq (limbs32Val bs) h.val j
    omega
  have hDecTr : pureOffsTrace 0 c1CmdDecodeOffs =
      [(BitVec.ofNat 32 0x055a, .pure), (BitVec.ofNat 32 0x055e, .pure),
       (BitVec.ofNat 32 0x0560, .pure), (BitVec.ofNat 32 0x0562, .pure),
       (BitVec.ofNat 32 0x0564, .pure), (BitVec.ofNat 32 0x0566, .pure),
       (BitVec.ofNat 32 0x056a, .pure), (BitVec.ofNat 32 0x056c, .pure),
       (BitVec.ofNat 32 0x056e, .pure)] ++ [(BitVec.ofNat 32 0x0570, .pure)] := by decide
  rw [hDecTr]
  have hx1_all : s6.regs.X1 = st.regs.X1 :=
    hx1_6.trans (hx1_5.trans (hx1_4.trans (hx1_3.trans (hx1_2.trans (hx1_1.trans hx1_0)))))
  have hx11_all : s6.regs.X11 = BitVec.ofNat 32 h.val :=
    hx11_6.trans (hx11_5.trans (hx11_4.trans (hx11_3.trans (hx11_2.trans (hx11_1.trans hx11_0)))))
  rcases s6 with ⟨pc6, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt6 hnp6 hpc6 hx1_all hx2_6 hx4_6 hx10_6 hx11_all
  subst tr
  subst pwb
  subst hpc6
  subst r1
  subst r2
  subst hx4_6
  subst hx10_6
  subst hx11_all
  let st6 : BioCoreState :=
    ⟨BitVec.ofNat 32 0x055a,
     ⟨st.regs.X1, sp, r3, sp + 96#32, r5, r6, r7, r8, r9, BitVec.ofNat 32 bits,
      BitVec.ofNat 32 h.val, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hDec := coreIoExec_of_slBlock 1 0x055a 9
    [(0x055a, .imm .srli .x13 .x10 (Int64.ofNat 5), 4),
     (0x055e, .imm .addi .x13 .x13 (-1), 2),
     (0x0560, .bin .xor .x10 .x10 .x13, 2),
     (0x0562, .imm .andi .x10 .x10 31, 2),
     (0x0564, .imm .slli .x10 .x10 (Int64.ofNat 5), 2),
     (0x0566, .imm .slli .x12 .x11 (Int64.ofNat 10), 4),
     (0x056a, .bin .or .x10 .x10 .x12, 2),
     (0x056c, .imm .slli .x13 .x13 (Int64.ofNat 31), 2),
     (0x056e, .bin .or .x10 .x10 .x13, 2)]
    st6 im [] (by decide +kernel) hld6 rfl rfl rfl
    (by dsimp only [st6, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st6, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hDec
  refine hDec.bind fun s7 m7 ⟨hs7, hm7, hld7, hnt7, hnp7⟩ => ?_
  subst m7
  have hBr := coreIoExec_branch 1 0x0570 0 .x11 .x0 8 2 (BitVec.ofNat 32 0x0578)
    (BitVec.ofNat 32 0x0572) s7 im (by decide +kernel) (by decide) (by decide) hld7 hnt7 hnp7
    (by rw [hs7]; dsimp only; decide)
  refine hBr.conseq (fun _ _ h => h) fun s8 m8 ⟨hs8, hm8, hld8, _, _⟩ => ?_
  rw [hs7] at hs8
  subst hs8
  subst hm8
  have hCmd := cmdDecode_bv_eq bits hbitsLt h
  dsimp only [combCmdWord] at hCmd ⊢
  refine ⟨rfl, hld8, rfl, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · have hcases : h = 0 ∨ h = 1 := by omega
    rcases hcases with rfl | rfl
    · simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
      rfl
    · simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
      rfl
  · rw [show (Int64.ofNat 5).toBitVec.toNat = 5 from rfl,
      show (Int64.ofNat 10).toBitVec.toNat = 10 from rfl,
      show (Int64.ofNat 31).toBitVec.toNat = 31 from rfl,
      show (31 : Int64).toBitVec.setWidth 32 = 31#32 from rfl]
    exact hCmd

@[expose] public section

/-- Full `CoreIoExec` specification for `c1_get_both_cmds` (`0x052a..0x057e` on Core 1).
100% pure, secret-independent PC trace
stores `cmd_hi` at `136(sp)` and `cmd_lo` at `140(sp)`,
returning `a4 = cmd_hi`, `a0 = cmd_lo`. -/
theorem c1_get_both_cmds_exec (st : BioCoreState) (im : Imem) (sp retPc : BitVec 32)
    (bs : List (BitVec 32)) (j : Nat)
    (hsp : isCoreStackRange 1 sp 36) (hbsLen : bs.length = 9)
    (hbs : readWords im (sp + 96#32) 9 = bs)
    (hjRd : im.readWord ((sp + 132#32).extractLsb' 2 10) = BitVec.ofNat 32 j) (hjLt : j < 22)
    (hretEven : retPc.toNat % 2 = 0)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 0x052a) (hx1 : st.regs.X1 = retPc) (hx2 : st.regs.X2 = sp) :
    let cmdHi := combCmdWord ⟨1, by decide⟩ (limbs32Val bs) j
    let cmdLo := combCmdWord ⟨0, by decide⟩ (limbs32Val bs) j
    CoreIoExec (activeCoreId 1) c1GetBothCmdsTrace
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = writeWords im (sp + 136#32) [cmdHi, cmdLo] ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = sp ∧ s.regs.X14 = cmdHi ∧ s.regs.X10 = cmdLo) := by
  rcases hsp with ⟨hspLo, hspAl, hspLt⟩
  have h136 := bv32_add_k_toNat' (a := sp) (k := 136) (by omega)
  have h140 := bv32_add_k_toNat' (a := sp) (k := 140) (by omega)
  have hStk136 : isCoreStackAddr 1 (sp + (136 : Int64).toBitVec.setWidth 32) := by
    rw [show (136 : Int64).toBitVec.setWidth 32 = 136#32 from rfl]
    exact ⟨by omega, by omega, by omega⟩
  have hStk140 : isCoreStackAddr 1 (sp + (140 : Int64).toBitVec.setWidth 32) := by
    rw [show (140 : Int64).toBitVec.setWidth 32 = 140#32 from rfl]
    exact ⟨by omega, by omega, by omega⟩
  have hLoc136 : isLocalWordAddr (sp + (136 : Int64).toBitVec.setWidth 32) :=
    ⟨hStk136.2.1, hStk136.2.2⟩
  have hTr : c1GetBothCmdsTrace =
      [(BitVec.ofNat 32 0x052a, .pure), (BitVec.ofNat 32 0x052c, .pure)] ++
      (pureOffsTrace 0 (
        (if (⟨1, by decide⟩ : Fin 2).val = 1 then [0x0530, 0x0532, 0x0534, 0x0538, 0x053c, 0x053e]
         else [0x0530, 0x0532, 0x0538, 0x053c, 0x053e]) ++
        c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++
          c1CmdBitOffs ++
        c1CmdDecodeOffs) ++
      ([(BitVec.ofNat 32 0x0572, .pure), (BitVec.ofNat 32 0x0574, .pure)] ++
      ([(BitVec.ofNat 32 0x0576, .pure)] ++
      (pureOffsTrace 0 (
        (if (⟨0, by decide⟩ : Fin 2).val = 1 then [0x0530, 0x0532, 0x0534, 0x0538, 0x053c, 0x053e]
         else [0x0530, 0x0532, 0x0538, 0x053c, 0x053e]) ++
        c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++ c1CmdBitOffs ++
          c1CmdBitOffs ++
        c1CmdDecodeOffs) ++
      ([(BitVec.ofNat 32 0x0578, .pure), (BitVec.ofNat 32 0x057a, .pure)] ++
        [(BitVec.ofNat 32 0x057c, .pure)]))))) := by
    simp only [c1GetBothCmdsTrace, pureOffsTrace, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_assoc, Nat.zero_add, ↓reduceIte,
      show (0 = 1) = False by decide]
  rw [hTr]
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx1 hx2
  subst tr
  subst pwb
  subst hpc
  subst r1
  subst r2
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 0x052a, ⟨retPc, sp, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hInit := coreIoExec_of_slBlock 1 0x052a 2
    [(0x052a, .imm .addi .x11 .x0 1, 2), (0x052c, .imm .addi .x4 .x2 96, 4)]
    st0 im [] (by decide +kernel) hload rfl rfl rfl
    (by dsimp only [st0, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hInit
  refine hInit.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hH1 := c1CmdHalf_exec s1 im sp bs ⟨1, by decide⟩ j ⟨hspLo, hspAl, hspLt⟩ hbsLen hbs hjRd hjLt
    hld1 hnt1 hnp1 (by rw [hs1]; dsimp only; decide) (by rw [hs1]) (by rw [hs1]; rfl)
    (by rw [hs1]; dsimp only; decide)
  refine hH1.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hx1_2, hx2_2, hx4_2, hx10_2⟩ => ?_
  subst m2
  rw [hs1] at hx1_2
  dsimp only at hx1_2
  have hMid := coreIoExec_of_slBlock 1 0x0572 2
    [(0x0572, .sw .x10 .x2 136, 2), (0x0574, .imm .addi .x11 .x0 0, 2)]
    s2 im [] (by decide +kernel) hld2 hnt2 hnp2 hpc2 (by
      dsimp only [SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      rw [hx2_2]; exact ⟨hStk136, trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hMid
  refine hMid.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  have hJ := coreIoExec_jal 1 0x0576 .x0 (-70) 2 (BitVec.ofNat 32 0x0578) (BitVec.ofNat 32 0x0530)
    s3 m3 (by decide +kernel) (by decide) (by decide) hld3 hnt3 hnp3
    (by rw [hs3]; dsimp only; rw [hpc2]; decide)
  refine hJ.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  subst m4
  have hm3eq : m3 = im.writeWord ((sp + 136#32).extractLsb' 2 10)
    (combCmdWord ⟨1, by decide⟩ (limbs32Val bs) j) := by
    rw [hm3, hx2_2, hx10_2]
    rfl
  have hm3Ag : imemAgreeOutside im m3 (sp.toNat / 4 + 34) (sp.toNat / 4 + 35) := by
    rw [hm3eq]
    have hidx : ((sp + 136#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 34 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hbs3 : readWords m3 (sp + 96#32) 9 = bs := by
    have h96 := bv32_add_k_toNat' (a := sp) (k := 96) (by omega)
    rw [X25519_1Bio.readWords_eq_of_agreeOutside hm3Ag (by omega) (by omega) (.inl (by omega)), hbs]
  have hjRd3 : m3.readWord ((sp + 132#32).extractLsb' 2 10) = BitVec.ofNat 32 j := by
    have h132 := bv32_add_k_toNat' (a := sp) (k := 132) (by omega)
    have hidx : ((sp + 132#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 33 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    rw [hm3Ag _ (.inl (by omega)), hjRd]
  have hs4r : s4.regs.X1 = retPc ∧ s4.regs.X2 = sp ∧ s4.regs.X4 = sp + 96#32 ∧
    s4.regs.X11 = 0#32 := by
    rw [hs4, hs3]
    dsimp only [X25519_1Bio.setSReg, BioRegs.set]
    exact ⟨hx1_2, hx2_2, hx4_2, by decide⟩
  have hH0 :=
    c1CmdHalf_exec s4 m3 sp bs ⟨0, by decide⟩ j ⟨hspLo, hspAl, hspLt⟩ hbsLen hbs3 hjRd3 hjLt
    hld4 hnt4 hnp4 (by rw [hs4]) hs4r.2.1 hs4r.2.2.1 hs4r.2.2.2
  refine hH0.bind fun s5 m5 ⟨hm5, hld5, hnt5, hnp5, hpc5, hx1_5, hx2_5, _, hx10_5⟩ => ?_
  subst m5
  have hEnd := coreIoExec_of_slBlock 1 0x0578 2
    [(0x0578, .sw .x10 .x2 140, 2), (0x057a, .lw .x14 .x2 136, 2)]
    s5 m3 [] (by decide +kernel) hld5 hnt5 hnp5 hpc5 (by
      dsimp only [SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      rw [hx2_5]; exact ⟨hStk140, hLoc136, trivial⟩)
  dsimp only [evalSLBlock, execMini, X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get,
    BioRegs.set] at hEnd
  refine hEnd.bind fun s6 m6 ⟨hs6, hm6, hld6, hnt6, hnp6⟩ => ?_
  have hRet := coreIoExec_ret 1 0x057c s6 m6 (by decide +kernel) hld6 hnt6 hnp6
    (by rw [hs6]; dsimp only; rw [hpc5]; decide)
  refine hRet.conseq (fun _ _ h => h) fun s7 m7 ⟨hs7, hm7, hld7, hnt7, hnp7⟩ => ?_
  subst hs7
  subst m7
  have h136ne140 : ((sp + 140#32).extractLsb' 2 10) ≠ ((sp + 136#32).extractLsb' 2 10) := by
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at this
    omega
  have hRdHi : m6.readWord ((sp + 136#32).extractLsb' 2 10) = combCmdWord ⟨1, by decide⟩
    (limbs32Val bs) j := by
    rw [hm6, hx2_5, hm3eq, show (140 : Int64).toBitVec.setWidth 32 = 140#32 from rfl,
      WordMem.readWord_writeWord_ne (hne := h136ne140), WordMem.readWord_writeWord_same]
  refine ⟨?_, hld7, hnt7, hnp7, ?_, ?_, ?_, ?_⟩
  · rw [hm6, hx2_5, hx10_5, hm3eq]
    dsimp only [writeWords]
    rw [show (140 : Int64).toBitVec.setWidth 32 = 140#32 from rfl,
      show sp + 136#32 + 4#32 = sp + 140#32 by rw [BitVec.add_assoc]; rfl]
  · dsimp only
    rw [hs6]
    dsimp only
    rw [hx1_5, hs4r.1]
    simpa [BitVec.ofNat_toNat] using bv32_even_and_not1 hretEven retPc.isLt
  · rw [hs6]
    exact hx2_5
  · rw [hs6]
    dsimp only
    rw [hx2_5, show (136 : Int64).toBitVec.setWidth 32 = 136#32 from rfl]
    have : (m3.writeWord ((sp + (140 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) s5.regs.X10) =
      m6 := by
      rw [hm6, hx2_5]
    rw [this, hRdHi]
  · rw [hs6]
    exact hx10_5

end

/-! ## 4. Core 1 Scalar Odd-Adjust & `>> 1` Loop (`.Lc1_odd`, `0x0586..0x05d2`) -/

private noncomputable def c1OddIterOps : List (Nat × MiniOp × Nat) :=
  [(0x0598, .lw .x13 .x10 0, 2), (0x059a, .lw .x14 .x11 0, 2),
   (0x059c, .bin .and .x14 .x14 .x8, 2), (0x059e, .bin .add .x13 .x13 .x14, 2),
   (0x05a0, .bin .sltu .x9 .x13 .x14, 4), (0x05a4, .bin .add .x13 .x13 .x5, 2),
   (0x05a6, .bin .sltu .x5 .x13 .x5, 4), (0x05aa, .bin .add .x5 .x5 .x9, 2),
   (0x05ac, .imm .slli .x14 .x13 (Int64.ofNat 31), 4), (0x05b0, .bin .or .x3 .x3 .x14, 4),
   (0x05b4, .sw .x3 .x10 (-4), 4), (0x05b8, .imm .srli .x3 .x13 (Int64.ofNat 1), 4),
   (0x05bc, .imm .addi .x10 .x10 4, 2), (0x05be, .imm .addi .x11 .x11 4, 2),
   (0x05c0, .imm .addi .x12 .x12 (-1), 2)]

private theorem dec_c1OddIter : decodeSLBlock 1 0x0598 15 = some c1OddIterOps := by decide +kernel
private theorem chk_c1OddBr : checkBranchAt 1 0x05c2 1 .x12 .x0 (-42) 2 = true := by decide +kernel

private theorem add_carry_step_exact (r l cin : BitVec 32) (hcin : cin.toNat ≤ 1) :
    let s1 := r + l
    let c1 : BitVec 32 := if s1.ult l then 1#32 else 0#32
    let s2 := s1 + cin
    let c2 : BitVec 32 := if s2.ult cin then 1#32 else 0#32
    let cout := c2 + c1
    cout.toNat ≤ 1 ∧ s2.toNat + 2 ^ 32 * cout.toNat = r.toNat + l.toNat + cin.toNat := by
  dsimp only
  have h1 := bv32_add_carry_eq r l
  have h2 := bv32_add_carry_eq (r + l) cin
  have hr := r.isLt
  have hl := l.isLt
  have hb1 : (if (r + l).ult l then (1#32 : BitVec 32) else 0#32).toNat =
      if (r + l).ult l then 1 else 0 := by split <;> rfl
  have hb2 : (if (r + l + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
      if (r + l + cin).ult cin then 1 else 0 := by split <;> rfl
  have hsum : (if (r + l + cin).ult cin then 1 else 0) + (if (r + l).ult l then 1 else 0) ≤ 1 := by
    omega
  have hco : ((if (r + l + cin).ult cin then (1#32 : BitVec 32) else 0#32) +
      (if (r + l).ult l then 1#32 else 0#32)).toNat =
      (if (r + l + cin).ult cin then 1 else 0) + (if (r + l).ult l then 1 else 0) := by
    rw [BitVec.toNat_add, hb1, hb2, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem half_pack_exact (hi31 loWord : BitVec 32) (hhi : hi31.toNat < 2 ^ 31) :
    (hi31 ||| (loWord <<< 31)).toNat = hi31.toNat + 2 ^ 31 * (loWord.toNat % 2) ∧
    (loWord.ushiftRight 1).toNat = loWord.toNat / 2 ∧
    (loWord.ushiftRight 1).toNat < 2 ^ 31 := by
  have hlo := loWord.isLt
  have hsh : (loWord <<< 31).toNat = 2 ^ 31 * (loWord.toNat % 2) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hdiv : loWord.toNat = 2 * (loWord.toNat / 2) + loWord.toNat % 2 :=
      (Nat.div_add_mod _ 2).symm
    have hmod : loWord.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    have h1 : loWord.toNat * 2 ^ 31 = (loWord.toNat / 2) * 2 ^ 32 + 2 ^ 31 * (loWord.toNat % 2) :=
      by
      omega
    rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hush : (loWord.ushiftRight 1).toNat = loWord.toNat / 2 := by
    rw [bv32_ushiftRight_toNat, Nat.pow_one]
  refine ⟨?_, hush, by omega⟩
  rw [BitVec.toNat_or, hsh]
  rcases (by omega : loWord.toNat % 2 = 0 ∨ loWord.toNat % 2 = 1) with h0 | h1
  · rw [h0]
    simp
  · rw [h1, Nat.mul_one]
    exact nat_or_pow2_eq_add hi31.toNat 31 hhi

/-- Pure functional model of the `.Lc1_odd` loop producing `(out0..out7, lastCarry, lastGp)`. -/
def oddShiftLoop (mask : BitVec 32) :
    List (BitVec 32) → List (BitVec 32) → BitVec 32 → BitVec 32 →
    List (BitVec 32) × BitVec 32 × BitVec 32
  | r :: rs, l :: ls, cin, gp =>
    let lm := l &&& mask
    let s1 := r + lm
    let c1 : BitVec 32 := if s1.ult lm then 1#32 else 0#32
    let s2 := s1 + cin
    let c2 : BitVec 32 := if s2.ult cin then 1#32 else 0#32
    let cout := c2 + c1
    let w := gp ||| (s2 <<< 31)
    let gp' := s2.ushiftRight 1
    let (rest, cOut, gpOut) := oddShiftLoop mask rs ls cout gp'
    (w :: rest, cOut, gpOut)
  | _, _, cin, gp => ([], cin, gp)

private theorem oddShiftLoop_length (mask : BitVec 32) :
    ∀ (rs ls : List (BitVec 32)) (cin gp : BitVec 32), rs.length = ls.length →
      (oddShiftLoop mask rs ls cin gp).1.length = rs.length
  | [], [], _, _, _ => rfl
  | r :: rs, l :: ls, cin, gp, hlen => by
    dsimp only [oddShiftLoop]
    rw [List.length_cons, oddShiftLoop_length mask rs ls _ _ (by simpa using hlen),
      List.length_cons]
  | _ :: _, [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h

private theorem oddShiftLoop_arith (mask : BitVec 32) (hmask : mask = 0#32 ∨ mask = 0xffffffff#32) :
    ∀ (rs ls : List (BitVec 32)) (cin gp : BitVec 32),
      rs.length = ls.length → cin.toNat ≤ 1 → gp.toNat < 2 ^ 31 →
      let (ws, cout, gpOut) := oddShiftLoop mask rs ls cin gp
      ws.length = rs.length ∧ cout.toNat ≤ 1 ∧ gpOut.toNat < 2 ^ 31 ∧
      2 * (limbs32Val (ws.tail ++ [gpOut ||| (cout <<< 31)])) + (ws.headD 0#32).toNat / 2 ^ 31 =
        (if rs = [] then 2 * (gp.toNat + 2 ^ 31 * cin.toNat)
         else (limbs32Val rs + (if mask = 0#32 then 0 else limbs32Val ls) + cin.toNat)) := by
  intro rs
  induction rs with
  | nil =>
    intro ls cin gp hlen hcin hgp
    cases ls with
    | nil =>
      dsimp only [oddShiftLoop, List.tail, List.nil_append, List.headD, limbs32Val]
      have hp := half_pack_exact gp cin hgp
      have hcm : cin.toNat % 2 = cin.toNat := Nat.mod_eq_of_lt (by omega)
      refine ⟨rfl, hcin, hgp, ?_⟩
      simp [hp.1, hcm]
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    intro ls cin gp hlen hcin hgp
    cases ls with
    | nil => simp at hlen
    | cons l ls =>
      dsimp only [oddShiftLoop]
      have hlm : (l &&& mask).toNat = if mask = 0#32 then 0 else l.toNat := by
        rcases hmask with rfl | rfl
        · simp
        · have hall : l &&& 0xffffffff#32 = l := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_and, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 by decide,
              Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt l.isLt]
          simp only [show (0xffffffff#32 = 0#32) = False by decide, ↓reduceIte, hall]
      let lm := l &&& mask
      let s1 := r + lm
      let c1 : BitVec 32 := if s1.ult lm then 1#32 else 0#32
      let s2 := s1 + cin
      let c2 : BitVec 32 := if s2.ult cin then 1#32 else 0#32
      let cout := c2 + c1
      have hst := add_carry_step_exact r lm cin hcin
      have hpk := half_pack_exact gp s2 hgp
      have hrec := ih ls cout (s2.ushiftRight 1) (by simpa using hlen) hst.1 hpk.2.2
      rcases hL : oddShiftLoop mask rs ls cout (s2.ushiftRight 1) with ⟨ws', cOut, gpOut⟩
      rw [hL] at hrec
      dsimp only at hrec
      have hpk1 := hpk.1
      have hpk2 := hpk.2.1
      have hpk3 := hpk.2.2
      have hwHead : (gp ||| (s2 <<< 31)).toNat / 2 ^ 31 = s2.toNat % 2 := by
        rw [hpk1]
        omega
      refine ⟨by simp [hrec.1], hrec.2.1, hrec.2.2.1, ?_⟩
      simp only [List.tail_cons, List.headD_cons, List.cons_ne_nil, ↓reduceIte]
      rw [hwHead]
      have hs2Div : 2 * (s2.toNat / 2) + s2.toNat % 2 = s2.toNat := Nat.div_add_mod _ 2
      have hst1 : cout.toNat ≤ 1 := hst.1
      have hst2 : s2.toNat + 2 ^ 32 * cout.toNat = r.toNat + lm.toNat + cin.toNat := hst.2
      cases rs with
      | nil =>
        cases ls with
        | nil =>
          dsimp only [oddShiftLoop] at hL
          injection hL with h1 h2
          injection h2 with h3 h4
          subst h1
          subst h3
          subst h4
          have hpk2' := half_pack_exact (s2.ushiftRight 1) cout hpk3
          have hcm : cout.toNat % 2 = cout.toNat := Nat.mod_eq_of_lt (by omega)
          simp only [List.nil_append, limbs32Val, hpk2'.1, hcm, hpk2]
          rcases hmask with rfl | rfl
          · simp only [↓reduceIte] at hlm ⊢
            have hlm' : lm.toNat = 0 := hlm
            omega
          · simp only [show (0xffffffff#32 = 0#32) = False by decide, ↓reduceIte] at hlm ⊢
            have hlm' : lm.toNat = l.toNat := hlm
            omega
        | cons _ _ => simp at hlen
      | cons r' rs' =>
        cases ws' with
        | nil => simp at hrec
        | cons w' ws'' =>
          dsimp only [List.cons_append, List.tail_cons, List.headD_cons, limbs32Val] at hrec ⊢
          have hloW : w'.toNat = (s2.ushiftRight 1).toNat + 2 ^ 31 * (w'.toNat / 2 ^ 31) := by
            cases ls with
            | nil => simp at hlen
            | cons l' ls' =>
              dsimp only [oddShiftLoop] at hL
              rcases hL2 : oddShiftLoop mask rs' ls' _ _ with ⟨_, _, _⟩
              rw [hL2] at hL
              injection hL with hwCons _
              injection hwCons with hwEq _
              have hpk' := half_pack_exact (s2.ushiftRight 1) (r' + (l' &&& mask) + cout) hpk3
              rw [← hwEq, hpk'.1]
              omega
          have hrecEq := hrec.2.2.2
          simp only [List.cons_ne_nil, ↓reduceIte] at hrecEq
          rcases hmask with rfl | rfl
          · simp only [↓reduceIte] at hlm hrecEq ⊢
            have hlm' : lm.toNat = 0 := hlm
            omega
          · simp only [show (0xffffffff#32 = 0#32) = False by decide, ↓reduceIte] at hlm hrecEq ⊢
            have hlm' : lm.toNat = l.toNat := hlm
            omega

private theorem c1OddLoop_exec :
    ∀ (n : Nat) (_hn : 0 < n) (_hnLt : n ≤ 8) (rs ls : List (BitVec 32))
      (st : BioCoreState) (im : Imem) (pPtr lPtr mask cin gp : BitVec 32),
      isCoreStackRange 1 (pPtr + (-4 : Int64).toBitVec.setWidth 32) (n + 1) →
      isLocalWordRange lPtr n →
      rangesDisjoint (pPtr + (-4 : Int64).toBitVec.setWidth 32) (4 * (n + 1)) lPtr (4 * n) →
      readWords im pPtr n = rs → readWords im lPtr n = ls →
      coreImemLoaded 1 im → st.trapped = false → st.pendingWb = none →
      st.pc = BitVec.ofNat 32 0x0598 →
      st.regs.X3 = gp → st.regs.X5 = cin → st.regs.X8 = mask →
      st.regs.X10 = pPtr → st.regs.X11 = lPtr → st.regs.X12 = BitVec.ofNat 32 n →
      let (ws, cout, gpOut) := oddShiftLoop mask rs ls cin gp
      CoreIoExec (activeCoreId 1) (pureOffsTrace 0 (List.replicate n c1OddIterOffs).flatten)
        (fun s m => s = st ∧ m = im)
        (fun s m => m = writeWords im (pPtr + (-4 : Int64).toBitVec.setWidth 32) ws ∧
          coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = BitVec.ofNat 32 0x05c4 ∧ s.regs.X2 = st.regs.X2 ∧
          s.regs.X3 = gpOut ∧ s.regs.X5 = cout) := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ k ih =>
    intro _ hnLt rs ls st im pPtr lPtr mask cin gp hp hl hdisj hrs hls
      hload hnt hnp hpc hx3 hx5 hx8 hx10 hx11 hx12
    have hrsLen : rs.length = k + 1 := by rw [← hrs, readWords_length]
    have hlsLen : ls.length = k + 1 := by rw [← hls, readWords_length]
    match rs, hrsLen, ls, hlsLen with
    | r0 :: rs', hrsLen', l0 :: ls', hlsLen' =>
      rcases hp with ⟨hpLo, hpAl, hpLt⟩
      rcases hl with ⟨hlAl, hlLt⟩
      have hpm4 : pPtr + (-4 : Int64).toBitVec.setWidth 32 + 4#32 = pPtr := by
        have h4 : (-4 : Int64).toBitVec.setWidth 32 = (-4#32 : BitVec 32) := by decide
        rw [h4]
        grind
      have hpNat : pPtr.toNat = (pPtr + (-4 : Int64).toBitVec.setWidth 32).toNat + 4 := by
        have := bv32_add_k_toNat' (a := pPtr + (-4 : Int64).toBitVec.setWidth 32) (k := 4)
          (by omega)
        rw [hpm4] at this
        exact this
      dsimp only [readWords] at hrs hls
      have hr0 : im.readWord (pPtr.extractLsb' 2 10) = r0 := (List.cons.inj hrs).1
      have hrestR : readWords im (pPtr + 4#32) k = rs' := (List.cons.inj hrs).2
      have hl0 : im.readWord (lPtr.extractLsb' 2 10) = l0 := (List.cons.inj hls).1
      have hrestL : readWords im (lPtr + 4#32) k = ls' := (List.cons.inj hls).2
      have hLocP : isLocalWordAddr (pPtr + (0 : Int64).toBitVec.setWidth 32) := by
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        exact ⟨by omega, by omega⟩
      have hLocL : isLocalWordAddr (lPtr + (0 : Int64).toBitVec.setWidth 32) := by
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        exact ⟨by omega, hlAl⟩
      have hStkM4 : isCoreStackAddr 1 (pPtr + (-4 : Int64).toBitVec.setWidth 32) :=
        ⟨hpLo, by omega, hpAl⟩
      rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
        r26, r27, tr, pwb⟩
      dsimp only at hnt hnp hpc hx3 hx5 hx8 hx10 hx11 hx12
      subst tr
      subst pwb
      subst hpc
      subst r3
      subst r5
      subst r8
      subst r10
      subst r11
      subst hx12
      let st0 : BioCoreState :=
        ⟨BitVec.ofNat 32 0x0598,
         ⟨r1, r2, gp, r4, cin, r6, r7, mask, r9, pPtr, lPtr, BitVec.ofNat 32 (k + 1), r13, r14,
           r15⟩,
         r26, r27, false, none⟩
      have hBlk := coreIoExec_of_slBlock 1 0x0598 15 c1OddIterOps st0 im [] dec_c1OddIter
        hload rfl rfl rfl (by
          dsimp only [st0, c1OddIterOps, SLBlockPre, MiniPre, execMini, evalBinOp3, evalImmOp3,
            X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
          exact ⟨hLocP, hLocL, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            trivial, hStkM4, trivial, trivial, trivial, trivial, trivial⟩)
      dsimp only [st0, c1OddIterOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hBlk
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, BitVec.add_zero,
        hr0, hl0, show (Int64.ofNat 31).toBitVec.toNat = 31 from rfl,
        show (Int64.ofNat 1).toBitVec.toNat = 1 from rfl,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl] at hBlk
      have hTr : pureOffsTrace 0 (List.replicate (k + 1) c1OddIterOffs).flatten =
          [(BitVec.ofNat 32 0x0598, .pure), (BitVec.ofNat 32 0x059a, .pure),
           (BitVec.ofNat 32 0x059c, .pure), (BitVec.ofNat 32 0x059e, .pure),
           (BitVec.ofNat 32 0x05a0, .pure), (BitVec.ofNat 32 0x05a4, .pure),
           (BitVec.ofNat 32 0x05a6, .pure), (BitVec.ofNat 32 0x05aa, .pure),
           (BitVec.ofNat 32 0x05ac, .pure), (BitVec.ofNat 32 0x05b0, .pure),
           (BitVec.ofNat 32 0x05b4, .pure), (BitVec.ofNat 32 0x05b8, .pure),
           (BitVec.ofNat 32 0x05bc, .pure), (BitVec.ofNat 32 0x05be, .pure),
           (BitVec.ofNat 32 0x05c0, .pure)] ++
          ([(BitVec.ofNat 32 0x05c2, .pure)] ++
            pureOffsTrace 0 (List.replicate k c1OddIterOffs).flatten) := by
        simp only [List.replicate_succ, List.flatten_cons, pureOffsTrace,
          c1OddIterOffs, List.map_cons, List.cons_append, List.nil_append, Nat.zero_add]
      rw [hTr]
      refine hBlk.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
      have hdec1 : BitVec.ofNat 32 (k + 1) +
        (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
        apply BitVec.eq_of_toNat_eq
        have h1 : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
        rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 32),
          show k + 1 + (2 ^ 32 - 1) = 2 ^ 32 + k by omega, Nat.add_mod_left]
      rw [hdec1] at hs1
      have hBr := coreIoExec_branch 1 0x05c2 1 .x12 .x0 (-42) 2 (BitVec.ofNat 32 0x0598)
        (BitVec.ofNat 32 0x05c4) s1 m1 chk_c1OddBr (by decide) (by decide) hld1 hnt1 hnp1
        (by rw [hs1]; dsimp only; decide)
      refine hBr.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
      rw [hs1] at hs2
      subst m2
      dsimp only [oddShiftLoop]
      cases k with
      | zero =>
        cases rs' with
        | nil =>
          cases ls' with
          | nil =>
            dsimp only [List.replicate, List.flatten, pureOffsTrace, List.map, oddShiftLoop]
            have hs2Pc : s2.pc = BitVec.ofNat 32 0x05c4 := by
              rw [hs2]
              simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
              rfl
            exact CoreIoExec.nil fun s m ⟨hs, hm⟩ => by
              subst hs
              subst hm
              rw [hs2, hm1]
              exact ⟨rfl, by rw [← hm1]; exact hld2, rfl, rfl, by rw [← hs2]; exact hs2Pc, rfl, rfl,
                rfl⟩
          | cons _ _ => simp at hlsLen'
        | cons _ _ => simp at hrsLen'
      | succ k' =>
        have hNe0 : (BitVec.ofNat 32 (k' + 1) != 0#32) = true := by
          simp only [bne_iff_ne]
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        have hs2Pc : s2.pc = BitVec.ofNat 32 0x0598 := by
          rw [hs2]
          simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get, hNe0]
          rfl
        have hm1Ag : imemAgreeOutside im m1
            ((pPtr + (-4 : Int64).toBitVec.setWidth 32).toNat / 4)
            ((pPtr + (-4 : Int64).toBitVec.setWidth 32).toNat / 4 + 1) := by
          rw [hm1]
          have hidx : ((pPtr + (-4 : Int64).toBitVec.setWidth 32).extractLsb' 2 10).toNat =
              (pPtr + (-4 : Int64).toBitVec.setWidth 32).toNat / 4 := by
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
            omega
          exact imemAgreeOutside_writeWord (by omega) (by omega) _
        have hp4 := bv32_add_k_toNat' (a := pPtr) (k := 4) (by omega)
        have hl4 := bv32_add_k_toNat' (a := lPtr) (k := 4) (by omega)
        have hp4m4 : pPtr + 4#32 + (-4 : Int64).toBitVec.setWidth 32 = pPtr := by
          have h4 : (-4 : Int64).toBitVec.setWidth 32 = (-4#32 : BitVec 32) := by decide
          rw [h4]
          grind
        have hrs1 : readWords m1 (pPtr + 4#32) (k' + 1) = rs' := by
          rw [X25519_1Bio.readWords_eq_of_agreeOutside hm1Ag (by omega) (by omega)
            (.inr (by omega)), hrestR]
        have hls1 : readWords m1 (lPtr + 4#32) (k' + 1) = ls' := by
          rw [X25519_1Bio.readWords_eq_of_agreeOutside hm1Ag (by omega) (by omega)
            (hdisj.elim (fun h => .inr (by omega)) (fun h => .inl (by omega))), hrestL]
        have hRec := ih (by omega) (by omega) rs' ls' s2 m1 (pPtr + 4#32) (lPtr + 4#32) mask
          _ _ (by rw [hp4m4]; exact ⟨by omega, by omega, by omega⟩) ⟨by omega, by omega⟩
          (by rw [hp4m4]; exact hdisj.elim (fun h => .inl (by omega)) (fun h => .inr (by omega)))
          hrs1 hls1 hld2 hnt2 hnp2 hs2Pc (by rw [hs2]) (by rw [hs2]) (by rw [hs2]) (by rw [hs2])
          (by rw [hs2]) (by rw [hs2])
        rcases hL : oddShiftLoop mask rs' ls' _ _ with ⟨ws', cOut, gpOut⟩
        rw [hL] at hRec
        refine hRec.conseq
          (fun _ _ h => h) fun sE mE ⟨hmE, hldE, hntE, hnpE, hpcE, hx2E, hx3E, hx5E⟩ => ?_
        have hx2' : s2.regs.X2 = r2 := by rw [hs2]
        refine ⟨?_, hldE, hntE, hnpE, hpcE, hx2E.trans hx2', hx3E, hx5E⟩
        rw [hmE, hp4m4, hm1]
        dsimp only [writeWords]
        rw [hpm4]

@[expose] public section

/-- Full `CoreIoExec` specification for Core 1's scalar odd-adjust & `>> 1` (`0x0586..0x05d2`).
Produces 9 words `bs` at `sp +
  96#32` (`0x0fd0`) with `limbs32Val bs = combBits 264 (oddAdjustL (limbs32Val rs))`
and modifies ONLY `[sp + 92, sp + 132)`. -/
theorem c1_odd_adjust_exec (st : BioCoreState) (im : Imem) (rs : List (BitVec 32))
    (hsp : st.regs.X2 = 0x0f70#32) (ha0 : st.regs.X10 = 0x0fd0#32)
    (hrs : readWords im 0x0fd0#32 8 = rs)
    (hload : coreImemLoaded 1 im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 0x0586) :
    CoreIoExec (activeCoreId 1) c1OddAdjustTrace
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        limbs32Val (readWords m 0x0fd0#32 9) = combBits 264 (oddAdjustL (limbs32Val rs)) ∧
        imemAgreeOutside im m (0x0fcc / 4) (0x0ff4 / 4) ∧
        coreImemLoaded 1 m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 0x05d2 ∧ s.regs.X2 = 0x0f70#32) := by
  have hrsLen : rs.length = 8 := by rw [← hrs, readWords_length]
  have hConstL : readWords im 0x0f00#32 8 = c1ConstLWords :=
    readWords_rodata8 1 im 512 hload (by decide)
  have hLval : limbs32Val c1ConstLWords = edL := c1ConstLWords_eq_edL
  have hTr : c1OddAdjustTrace =
      [(BitVec.ofNat 32 0x0586, .pure), (BitVec.ofNat 32 0x0588, .pure),
       (BitVec.ofNat 32 0x058a, .pure), (BitVec.ofNat 32 0x058c, .pure),
       (BitVec.ofNat 32 0x0590, .pure), (BitVec.ofNat 32 0x0594, .pure),
       (BitVec.ofNat 32 0x0596, .pure)] ++
      (pureOffsTrace 0 (List.replicate 8 c1OddIterOffs).flatten ++
        [(BitVec.ofNat 32 0x05c4, .pure), (BitVec.ofNat 32 0x05c6, .pure),
         (BitVec.ofNat 32 0x05ca, .pure), (BitVec.ofNat 32 0x05cc, .pure),
         (BitVec.ofNat 32 0x05d0, .pure)]) := by
    simp only [c1OddAdjustTrace, pureOffsTrace, List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc,
        Nat.zero_add]
  rw [hTr]
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hsp ha0 hnt hnp hpc
  subst tr
  subst pwb
  subst hpc
  subst hsp
  subst ha0
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 0x0586,
     ⟨r1, 0x0f70#32, r3, r4, r5, r6, r7, r8, r9, 0x0fd0#32, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hPre := coreIoExec_of_slBlock 1 0x0586 7
    [(0x0586, .lw .x8 .x2 96, 2), (0x0588, .imm .andi .x8 .x8 1, 2),
     (0x058a, .imm .addi .x8 .x8 (-1), 2), (0x058c, .imm .lui .x11 .x0 1, 4),
     (0x0590, .imm .addi .x11 .x11 (-256), 4), (0x0594, .imm .addi .x5 .x0 0, 2),
     (0x0596, .imm .addi .x12 .x0 8, 2)]
    st0 im [] (by decide +kernel) hload rfl rfl rfl (by
      dsimp only [st0, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg, BioRegs.get]
      exact ⟨⟨by decide, by decide⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st0, evalSLBlock, execMini, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hPre
  refine hPre.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hr0Eq : im.readWord ((0x0f70#32 + (96 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) =
      rs.getD 0 0#32 := by
    have h1 := congrArg (fun l => l.getD 0 0#32) hrs
    simpa only [readWords, List.getD_cons_zero,
      show 0x0f70#32 + (96 : Int64).toBitVec.setWidth 32 = 0x0fd0#32 by decide] using h1
  let mask := ((rs.getD 0 0#32) &&& (1 : Int64).toBitVec.setWidth 32) +
    (-1 : Int64).toBitVec.setWidth 32
  have hmaskCases : (limbs32Val rs % 2 = 1 ∧ mask = 0#32) ∨
    (limbs32Val rs % 2 = 0 ∧ mask = 0xffffffff#32) := by
    match hrl : rs, hrsLen with
    | r0 :: rs', _ =>
      subst hrl
      have hmod : limbs32Val (r0 :: rs') % 2 = r0.toNat % 2 := by
        rw [limbs32Val, show (2 ^ 32 : Nat) = 2 * 2 ^ 31 from rfl, Nat.mul_assoc,
          Nat.add_mul_mod_self_left]
      have h1 : (r0 &&& (1 : Int64).toBitVec.setWidth 32) = BitVec.ofNat 32 (r0.toNat % 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat,
          show ((1 : Int64).toBitVec.setWidth 32).toNat = 1 from rfl,
          show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt (by omega : r0.toNat % 2 < 2 ^ 32)]
      dsimp only [mask]
      rw [List.getD_cons_zero, h1, hmod]
      rcases (by omega : r0.toNat % 2 = 0 ∨ r0.toNat % 2 = 1) with h0 | h1'
      · right
        rw [h0]
        exact ⟨rfl, by decide⟩
      · left
        rw [h1']
        exact ⟨rfl, by decide⟩
  have hLoop := c1OddLoop_exec 8 (by decide) (by decide) rs c1ConstLWords s1 im 0x0fd0#32 0x0f00#32
    mask 0#32 r3 ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide⟩ (.inr (by decide))
    hrs hConstL hld1 hnt1 hnp1
    (by rw [hs1]; dsimp only; decide) (by rw [hs1]) (by rw [hs1]; dsimp only; decide)
    (by rw [hs1]; dsimp only; rw [hr0Eq]) (by rw [hs1]) (by rw [hs1]; dsimp only; decide)
    (by rw [hs1]; dsimp only; decide)
  rcases hL : oddShiftLoop mask rs c1ConstLWords 0#32 r3 with ⟨ws, cout, gpOut⟩
  rw [hL] at hLoop
  refine hLoop.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hx2_2, hx3_2, hx5_2⟩ => ?_
  have hx2_val : s2.regs.X2 = 0x0f70#32 := by rw [hx2_2, hs1]
  rcases s2 with ⟨pc2, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, tr2, pwb2⟩
  dsimp only at hnt2 hnp2 hpc2 hx2_val hx3_2 hx5_2
  subst tr2
  subst pwb2
  subst hpc2
  subst hx2_val
  subst q3
  subst q5
  let st2 : BioCoreState :=
    ⟨BitVec.ofNat 32 0x05c4,
     ⟨q1, 0x0f70#32, gpOut, q4, cout, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
     q26, q27, false, none⟩
  have hEpi := coreIoExec_of_slBlock 1 0x05c4 5
    [(0x05c4, .imm .slli .x5 .x5 (Int64.ofNat 31), 2),
     (0x05c6, .bin .or .x3 .x3 .x5, 4),
     (0x05ca, .sw .x3 .x2 124, 2),
     (0x05cc, .imm .addi .x13 .x0 128, 4),
     (0x05d0, .sw .x13 .x2 128, 2)]
    st2 m2 [] (by decide +kernel) hld2 rfl rfl rfl (by
      dsimp only [st2, SLBlockPre, MiniPre, execMini, evalBinOp3, evalImmOp3,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      exact ⟨trivial, trivial, ⟨by decide, by decide, by decide⟩, trivial,
        ⟨by decide, by decide, by decide⟩, trivial⟩)
  dsimp only [st2, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hEpi
  refine hEpi.conseq (fun _ _ h => h) fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  have hcLLen : c1ConstLWords.length = 8 := by rw [← hConstL, readWords_length]
  have hAr := oddShiftLoop_arith mask
    (hmaskCases.elim (fun h => .inl h.2) (fun h => .inr h.2))
    rs c1ConstLWords 0#32 (r3 &&& 0x7fffffff#32) (by rw [hrsLen, hcLLen]) (by decide)
    (by
      rw [BitVec.toNat_and, show (0x7fffffff#32 : BitVec 32).toNat = 2 ^ 31 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide))
  have hcLCons : ∃ l0 ls', c1ConstLWords = l0 :: ls' := by
    cases hcl : c1ConstLWords with
    | nil =>
      rw [hcl] at hcLLen
      simp at hcLLen
    | cons l0 ls' => exact ⟨l0, ls', rfl⟩
  rcases hcLCons with ⟨l0, ls', hlEq⟩
  have hTailIndep : ∀ (g1 g2 : BitVec 32),
      (oddShiftLoop mask rs c1ConstLWords 0#32 g1).1.tail =
      (oddShiftLoop mask rs c1ConstLWords 0#32 g2).1.tail ∧
      (oddShiftLoop mask rs c1ConstLWords 0#32 g1).2 =
      (oddShiftLoop mask rs c1ConstLWords 0#32 g2).2 := by
    intro g1 g2
    rw [hlEq]
    match rs, hrsLen with
    | r0 :: rs', _ =>
      dsimp only [oddShiftLoop]
      exact ⟨rfl, rfl⟩
  have hTI := hTailIndep r3 (r3 &&& 0x7fffffff#32)
  rw [hL] at hTI
  rcases hL' : oddShiftLoop mask rs c1ConstLWords 0#32
    (r3 &&& 0x7fffffff#32) with ⟨ws', cout', gpOut'⟩
  rw [hL'] at hAr hTI
  dsimp only at hAr hTI
  have hEqC : cout = cout' := congrArg Prod.fst hTI.2
  have hEqG : gpOut = gpOut' := congrArg Prod.snd hTI.2
  have hWsLen : ws.length = 8 := by
    have h1 := oddShiftLoop_length mask rs c1ConstLWords 0#32 r3 (by rw [hrsLen, hcLLen])
    rw [hL, hrsLen] at h1
    exact h1
  have hm3eq : m3 = writeWords im 0x0fcc#32 (ws ++ [gpOut ||| (cout <<< 31), 128#32]) := by
    rw [hm3, hm2,
      show 0x0fd0#32 + (-4 : Int64).toBitVec.setWidth 32 = 0x0fcc#32 by decide,
      show (Int64.ofNat 31).toBitVec.toNat = 31 from rfl,
      show 0x0f70#32 + (124 : Int64).toBitVec.setWidth 32 = 0x0fec#32 by decide,
      show 0x0f70#32 + (128 : Int64).toBitVec.setWidth 32 = 0x0ff0#32 by decide,
      show (0#32 : BitVec 32) + (128 : Int64).toBitVec.setWidth 32 = 128#32 by decide]
    rw [writeWords_append, hWsLen]
    dsimp only [writeWords]
    rw [show 0x0fcc#32 + BitVec.ofNat 32 (4 * 8) = 0x0fec#32 by decide,
      show 0x0fec#32 + 4#32 = 0x0ff0#32 by decide]
  have hRd9 : readWords m3 0x0fd0#32 9 = ws.tail ++ [gpOut ||| (cout <<< 31), 128#32] := by
    have hFull := readWords_writeWords_same im 0x0fcc#32 (ws ++ [gpOut ||| (cout <<< 31), 128#32])
      (by decide) (by simp [hWsLen])
    rw [← hm3eq,
      show (ws ++ [gpOut ||| (cout <<< 31), 128#32]).length = 10 by simp [hWsLen]] at hFull
    have hCons : readWords m3 0x0fcc#32 10 =
        m3.readWord ((0x0fcc#32 : BitVec 32).extractLsb' 2 10) :: readWords m3 0x0fd0#32 9 := by
      dsimp only [readWords]
      rw [show (0x0fcc#32 : BitVec 32) + 4#32 = 0x0fd0#32 by decide]
    rw [hCons] at hFull
    have htl := congrArg List.tail hFull
    cases ws with
    | nil => simp at hWsLen
    | cons w0 wt => simpa using htl
  have hOddVal : limbs32Val (ws.tail ++ [gpOut ||| (cout <<< 31)]) =
      oddAdjustL (limbs32Val rs) / 2 := by
    have h1 := hAr.2.2.2
    have hRsNe : rs ≠ [] := by
      intro h
      rw [h] at hrsLen
      simp at hrsLen
    simp only [hRsNe, ↓reduceIte] at h1
    rw [← hTI.1, ← hEqC, ← hEqG] at h1
    have hHeadLt : (ws'.headD 0#32).toNat / 2 ^ 31 < 2 := by
      have := (ws'.headD 0#32).isLt
      omega
    have hHeadOdd : (ws'.headD 0#32).toNat / 2 ^ 31 = 1 := by
      have h2 := h1
      have hPar : oddAdjustL (limbs32Val rs) % 2 = 1 := oddAdjustL_odd _
      dsimp only [oddAdjustL] at hPar
      rcases hmaskCases with ⟨hrOdd, hm0⟩ | ⟨hrEv, hm1⟩
      · simp only [hm0, ↓reduceIte, Nat.add_zero, show (0#32 : BitVec 32).toNat = 0 from rfl] at h2
        omega
      · simp only [hm1, show (0xffffffff#32 = 0#32) = False by decide, ↓reduceIte, hLval,
          show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] at h2
        have hLed : edL % 2 = 1 := by decide
        omega
    rw [hHeadOdd] at h1
    dsimp only [oddAdjustL]
    rcases hmaskCases with ⟨hrOdd, hm0⟩ | ⟨hrEv, hm1⟩
    · simp only [hrOdd, ↓reduceIte, hm0, Nat.add_zero,
        show (0#32 : BitVec 32).toNat = 0 from rfl] at h1 ⊢
      omega
    · simp only [hrEv, show (0 = 1) = False by decide, ↓reduceIte, hm1,
        show (0xffffffff#32 = 0#32) = False by decide, hLval,
        show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] at h1 ⊢
      omega
  refine ⟨?_, ?_, hld3, hnt3, hnp3, ?_, ?_⟩
  · rw [hRd9, show ws.tail ++ [gpOut ||| (cout <<< 31), 128#32] =
        (ws.tail ++ [gpOut ||| (cout <<< 31)]) ++ [128#32] by simp [List.append_assoc],
      X25519_1Bio.limbs32Val_append, hOddVal]
    have hL8 : (ws.tail ++ [gpOut ||| (cout <<< 31)]).length = 8 := by simp [hWsLen]
    rw [hL8, show limbs32Val [128#32] = 2 ^ 7 from rfl, ← Nat.pow_add]
    unfold combBits
    exact congrArg (oddAdjustL (limbs32Val rs) / 2 + 2 ^ ·) (by decide)
  · rw [hm3eq]
    exact imemAgreeOutside_writeWords (by decide) (by decide) (by simp [hWsLen]) (by simp [hWsLen])
  · rw [hs3]
    dsimp only
    decide
  · rw [hs3]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
