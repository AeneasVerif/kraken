/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.SafeGcdMac
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.FieldFreeze

/-!
# Verified Mod-`n` CIOS Montgomery MAC `fe_mac_mod_n` (`0x09b8..0x0a6a`)

Exact `XyzzRun` specification for:
1. `.Lmn_mac8` (`0x09b8..0x09ea`, `123` steps): 8-limb unsigned `acc += m * y` with exact carry.
2. `copy_w8` forward overlapping shift (`0x0156..0x0164`, `50` steps): shifts `acc[1..8] →
acc[0..7]`.
3. `fe_mac_mod_n(a0 = dst, a1 = a_ptr, a2 = b_ptr, a3 = c_ptr)` (`0x09ec..0x0a6a`,
   `2,860` steps when `c_ptr ≠ 0` and `2,843` steps when `c_ptr = 0`, `sp = 0x0f58#32`):
   computes canonical `out < n256` with
   `(2 ^ 256 * out) % n256 = (cVal + aVal * bVal) % n256`,
   preserving `ra`, `sp`, `f0.entries = []`, `F123Eq`, and all memory outside `[966, 982) ∪ [dstW,
   dstW + 8)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Unsigned 64-Bit MAC & CIOS Mod-`n` Arithmetic -/

private theorem bv32_carry_nat (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (if BitVec.ult (a + b) b then (1#32 : BitVec 32) else 0#32).toNat =
      a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hadd : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 32 := BitVec.toNat_add a b
  by_cases hov : a.toNat + b.toNat < 2 ^ 32
  · have hult : BitVec.ult (a + b) b = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not, hadd, Nat.mod_eq_of_lt hov]
      omega
    simp only [hult, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
    rw [hadd, Nat.mod_eq_of_lt hov]
    omega
  · have hult : BitVec.ult (a + b) b = true := by
      simp only [BitVec.ult, decide_eq_true_eq, hadd]
      omega
    simp only [hult, ↓reduceIte, BitVec.toNat_ofNat]
    rw [hadd]
    omega

private theorem mul_mulhu_exact (a b : BitVec 32) :
    (a * b).toNat +
      2 ^ 32 * (BitVec.extractLsb' 32 32 (a.zeroExtend 64 * b.zeroExtend 64)).toNat =
    a.toNat * b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hza : (a.zeroExtend 64).toNat = a.toNat := by
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64)]
  have hzb : (b.zeroExtend 64).toNat = b.toNat := by
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]
  have hprod : (a.zeroExtend 64 * b.zeroExtend 64).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, hza, hzb, Nat.mod_eq_of_lt]
    have h1 := Nat.mul_le_mul (show a.toNat ≤ 2 ^ 32 - 1 by omega)
      (show b.toNat ≤ 2 ^ 32 - 1 by omega)
    omega
  have hlo : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 32 := BitVec.toNat_mul a b
  have hhi : (BitVec.extractLsb' 32 32 (a.zeroExtend 64 * b.zeroExtend 64)).toNat =
      (a.toNat * b.toNat) / 2 ^ 32 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hprod]
    exact Nat.mod_eq_of_lt (by
      have h1 := Nat.mul_le_mul (show a.toNat ≤ 2 ^ 32 - 1 by omega)
        (show b.toNat ≤ 2 ^ 32 - 1 by omega)
      omega)
  rw [hlo, hhi]
  omega

private theorem mnMac_step_exact (acc m y c : BitVec 32) :
    let pLo := m * y
    let pHi := BitVec.extractLsb' 32 32 (m.zeroExtend 64 * y.zeroExtend 64)
    let x1 := acc + pLo
    let k1 : BitVec 32 := if BitVec.ult x1 pLo then 1#32 else 0#32
    let x2 := x1 + c
    let k2 : BitVec 32 := if BitVec.ult x2 c then 1#32 else 0#32
    let c' := pHi + k1 + k2
    x2.toNat + 2 ^ 32 * c'.toNat = acc.toNat + m.toNat * y.toNat + c.toNat := by
  dsimp only
  let pLo := m * y
  let pHi := BitVec.extractLsb' 32 32 (m.zeroExtend 64 * y.zeroExtend 64)
  let x1 := acc + pLo
  let k1 : BitVec 32 := if BitVec.ult x1 pLo then 1#32 else 0#32
  let x2 := x1 + c
  let k2 : BitVec 32 := if BitVec.ult x2 c then 1#32 else 0#32
  have hm := mul_mulhu_exact m y
  have h1 := bv32_carry_nat acc pLo
  have h2 := bv32_carry_nat x1 c
  have hacc := acc.isLt
  have hml := m.isLt
  have hyl := y.isLt
  have hcl := c.isLt
  have hprodLt : m.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hq : acc.toNat + m.toNat * y.toNat + c.toNat =
      x2.toNat + 2 ^ 32 * (pHi.toNat + k1.toNat + k2.toNat) := by
    dsimp only [x2, k2, x1, k1, pLo, pHi] at hm h1 h2 ⊢
    omega
  have hqLt : pHi.toNat + k1.toNat + k2.toNat < 2 ^ 32 := by omega
  have hc' : (pHi + k1 + k2).toNat = pHi.toNat + k1.toNat + k2.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]
    have hk1 : k1.toNat ≤ 1 := by dsimp only [k1]; split <;> decide
    have hk2 : k2.toNat ≤ 1 := by dsimp only [k2]; split <;> decide
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hc', hq]

private theorem n256_mont_inv32 :
    (1 + n256 * (0xee00bc4f#32 : BitVec 32).toNat) % 2 ^ 32 = 0 := by
  decide

private theorem n256_cios_final_lt {cVal aVal bVal qVal : Nat}
    (hc : cVal < 2 ^ 256) (ha : aVal < n256) (hb : bVal < n256) (hq : qVal < 2 ^ 256) :
    (cVal + aVal * bVal + qVal * n256) / 2 ^ 256 < 2 * n256 := by
  have h1 : aVal * bVal ≤ (n256 - 1) * (n256 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : qVal * n256 ≤ (2 ^ 256 - 1) * n256 := Nat.mul_le_mul_right n256 (by omega)
  have h3 : 2 ^ 256 + (n256 - 1) * (n256 - 1) + (2 ^ 256 - 1) * n256 < 2 * n256 * 2 ^ 256 := by
    decide
  omega

private theorem memReadWords_succ_mn (m : BitVec 10 → BitVec 32) (base n : Nat) :
    xyzzWordsVal (memReadWords m base (n + 1)) =
      xyzzWordsVal (memReadWords m base n) +
        2 ^ (32 * n) * (m (BitVec.ofNat 10 (base + n))).toNat := by
  induction n generalizing base with
  | zero => simp [memReadWords, xyzzWordsVal]
  | succ k ih =>
    have h1 : xyzzWordsVal (memReadWords m base (k + 2)) =
        (m (BitVec.ofNat 10 base)).toNat + 2 ^ 32 * xyzzWordsVal (memReadWords m (base + 1) (k +
          1)) := rfl
    have h2 : xyzzWordsVal (memReadWords m base (k + 1)) =
        (m (BitVec.ofNat 10 base)).toNat + 2 ^ 32 * xyzzWordsVal (memReadWords m (base + 1) k) :=
          rfl
    rw [h1, h2, ih (base + 1), Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.pow_add,
      show 32 + 32 * k = 32 * (k + 1) by omega, show base + 1 + k = base + (k + 1) by omega]

private theorem memReadWords_congr_mn {m₁ m₂ : BitVec 10 → BitVec 32} {b l : Nat}
    (h : ∀ k < l, m₁ (BitVec.ofNat 10 (b + k)) = m₂ (BitVec.ofNat 10 (b + k))) :
    memReadWords m₁ b l = memReadWords m₂ b l := by
  induction l generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [memReadWords]
    congr 1
    · exact h 0 (by omega)
    · exact ih fun j hj => by
        rw [show b + 1 + j = b + (j + 1) by omega]
        exact h (j + 1) (by omega)

/-! ## 2. Instruction Sequence (`0x09b8..0x0a6a`), Static Certificates & Traces -/

noncomputable def mnMac8PreSteps : List (Nat × XyzzFastOp) :=
  [(2, .addi .x5 .x0 0#32), (2, .addi .x27 .x0 8#32)]

noncomputable def mnMac8ASteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x13 .x12 0#32), (4, .mul .x14 .x8 .x13), (4, .mulhu .x15 .x8 .x13)
  , (4, .lw .x3 .x10 0#32), (2, .add .x3 .x3 .x14), (4, .sltu .x4 .x3 .x14)
  , (2, .add .x3 .x3 .x5), (4, .sltu .x13 .x3 .x5) ]

noncomputable def mnMac8BSteps : List (Nat × XyzzFastOp) :=
  [ (4, .sw .x3 .x10 0#32), (4, .add .x5 .x15 .x4), (2, .add .x5 .x5 .x13)
  , (2, .addi .x10 .x10 4#32), (2, .addi .x12 .x12 4#32), (2, .addi .x27 .x27 0xffffffff#32) ]

noncomputable def mnPreSteps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x2 .x2 0xffffffc0#32), (2, .sw .x10 .x2 0x24#32), (2, .sw .x12 .x2 0x28#32)
  , (2, .sw .x1 .x2 0x2c#32), (4, .lui .x14 0xee00c#32), (4, .addi .x14 .x14 0xfffffc4f#32)
  , (2, .sw .x14 .x2 0x30#32), (2, .sw .x11 .x2 0x3c#32), (2, .add .x10 .x0 .x2) ]

noncomputable def mnLoopInitSteps : List (Nat × XyzzFastOp) :=
  [(2, .sw .x0 .x2 0x20#32), (2, .addi .x9 .x0 8#32)]

noncomputable def mnOutS1Steps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x11 .x2 0x3c#32), (2, .lw .x8 .x11 0#32), (2, .addi .x11 .x11 4#32)
  , (2, .sw .x11 .x2 0x3c#32), (2, .lw .x12 .x2 0x28#32), (2, .add .x10 .x0 .x2) ]

noncomputable def mnOutMidASteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x3 .x2 0x20#32), (2, .add .x3 .x3 .x5)
  , (4, .sltu .x7 .x3 .x5), (2, .sw .x3 .x2 0x20#32) ]

noncomputable def mnOutMidBSteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x13 .x2 0#32), (2, .lw .x14 .x2 0x30#32), (4, .mul .x8 .x13 .x14)
  , (4, .lui .x12 1#32), (4, .addi .x12 .x12 0xfffffa8c#32), (2, .add .x10 .x0 .x2) ]

noncomputable def mnOutPostSteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x3 .x2 0x20#32), (2, .add .x3 .x3 .x5), (4, .sltu .x13 .x3 .x5)
  , (2, .add .x7 .x7 .x13), (2, .sw .x3 .x2 0x20#32), (2, .add .x10 .x0 .x2)
  , (2, .addi .x11 .x2 4#32) ]

noncomputable def mnOutTailSteps : List (Nat × XyzzFastOp) :=
  [(2, .sw .x7 .x2 0x20#32), (2, .addi .x9 .x9 0xffffffff#32)]

noncomputable def mnEpilPreSteps : List (Nat × XyzzFastOp) :=
  [(2, .lw .x10 .x2 0x24#32), (2, .add .x11 .x0 .x2), (2, .lw .x14 .x2 0x20#32)]

noncomputable def mnEpilPostSteps : List (Nat × XyzzFastOp) :=
  [(2, .lw .x1 .x2 0x2c#32), (2, .addi .x2 .x2 0x40#32)]

noncomputable def modNMacSeq : List (Nat × XyzzFastOp) :=
  mnMac8PreSteps ++ mnMac8ASteps ++ mnMac8BSteps ++
  [(4, .bne .x27 .x0 0xffffffd6#32), (2, .jalr .x0 .x26 0#32)] ++
  mnPreSteps ++
  [(2, .beq .x13 .x0 0xa#32), (2, .add .x11 .x0 .x13), (4, .jal .x1 0xfffff750#32),
   (2, .jal .x0 0x6#32), (4, .jal .x1 0xfffff75a#32)] ++
  mnLoopInitSteps ++ mnOutS1Steps ++ [(4, .jal .x26 0xffffff98#32)] ++
  mnOutMidASteps ++ mnOutMidBSteps ++ [(4, .jal .x26 0xffffff78#32)] ++
  mnOutPostSteps ++ [(4, .jal .x1 0xfffff702#32)] ++ mnOutTailSteps ++
  [(2, .bne .x9 .x0 0xffffffb8#32)] ++ mnEpilPreSteps ++ [(2, .jal .x1 0xfffffae0#32)] ++
  mnEpilPostSteps ++ [(2, .jalr .x0 .x1 0#32)]

private theorem modNMacSeq_chk : checkXyzzSeq 0x09b8 modNMacSeq = true := by decide +kernel

noncomputable def copyW8ShiftSeq : List (Nat × XyzzFastOp) :=
  [(2, .addi .x12 .x0 8#32)] ++ copyWBodySteps ++
  [(2, .bne .x12 .x0 0xfffffff6#32), (2, .jalr .x0 .x1 0#32)]

private theorem copyW8ShiftSeq_chk : checkXyzzSeq 0x0156 copyW8ShiftSeq = true := by
  decide +kernel

private theorem copyW8Shift_certs :
    checkXyzzStep 0x0156 2 (.addi .x12 .x0 8#32) = true ∧
    checkXyzzBlock 0x0158 copyWBodySteps = true ∧
    checkXyzzStep 0x0162 2 (.bne .x12 .x0 0xfffffff6#32) = true ∧
    checkXyzzStep 0x0164 2 (.jalr .x0 .x1 0#32) = true := by
  have h0 : checkXyzzSeq 0x0156 (copyW8ShiftSeq.drop 0) = true := copyW8ShiftSeq_chk
  have ⟨sLi, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .addi .x12 .x0 8#32) (pc' :=
    0x0158) h0 rfl rfl
  have ⟨bBd, r⟩ := checkXyzzSeq_split_drop (n := 5) (pc' := 0x0162) r rfl
  have ⟨sBne, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .bne .x12 .x0 0xfffffff6#32) (pc' :=
    0x0164) r rfl rfl
  have ⟨sRt, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jalr .x0 .x1 0#32) (pc' :=
    0x0166) r rfl rfl
  exact ⟨sLi, checkXyzzBlock_of_seq bBd (by decide), sBne, sRt⟩

private theorem modNMac_certs :
    checkXyzzBlock 0x09b8 mnMac8PreSteps = true ∧
    checkXyzzBlock 0x09bc mnMac8ASteps = true ∧
    checkXyzzBlock 0x09d6 mnMac8BSteps = true ∧
    checkXyzzStep 0x09e6 4 (.bne .x27 .x0 0xffffffd6#32) = true ∧
    checkXyzzStep 0x09ea 2 (.jalr .x0 .x26 0#32) = true ∧
    checkXyzzBlock 0x09ec mnPreSteps = true ∧
    checkXyzzStep 0x0a02 2 (.beq .x13 .x0 0xa#32) = true ∧
    checkXyzzStep 0x0a04 2 (.add .x11 .x0 .x13) = true ∧
    checkXyzzStep 0x0a06 4 (.jal .x1 0xfffff750#32) = true ∧
    checkXyzzStep 0x0a0a 2 (.jal .x0 0x6#32) = true ∧
    checkXyzzStep 0x0a0c 4 (.jal .x1 0xfffff75a#32) = true ∧
    checkXyzzBlock 0x0a10 mnLoopInitSteps = true ∧
    checkXyzzBlock 0x0a14 mnOutS1Steps = true ∧
    checkXyzzStep 0x0a20 4 (.jal .x26 0xffffff98#32) = true ∧
    checkXyzzBlock 0x0a24 mnOutMidASteps = true ∧
    checkXyzzBlock 0x0a2e mnOutMidBSteps = true ∧
    checkXyzzStep 0x0a40 4 (.jal .x26 0xffffff78#32) = true ∧
    checkXyzzBlock 0x0a44 mnOutPostSteps = true ∧
    checkXyzzStep 0x0a54 4 (.jal .x1 0xfffff702#32) = true ∧
    checkXyzzBlock 0x0a58 mnOutTailSteps = true ∧
    checkXyzzStep 0x0a5c 2 (.bne .x9 .x0 0xffffffb8#32) = true ∧
    checkXyzzBlock 0x0a5e mnEpilPreSteps = true ∧
    checkXyzzStep 0x0a64 2 (.jal .x1 0xfffffae0#32) = true ∧
    checkXyzzBlock 0x0a66 mnEpilPostSteps = true ∧
    checkXyzzStep 0x0a6a 2 (.jalr .x0 .x1 0#32) = true := by
  have h0 : checkXyzzSeq 0x09b8 (modNMacSeq.drop 0) = true := modNMacSeq_chk
  have ⟨bMPre, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x09bc) h0 rfl
  have ⟨bMA, r⟩ := checkXyzzSeq_split_drop (n := 8) (pc' := 0x09d6) r rfl
  have ⟨bMB, r⟩ := checkXyzzSeq_split_drop (n := 6) (pc' := 0x09e6) r rfl
  have ⟨sMBne, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .bne .x27 .x0 0xffffffd6#32) (pc' :=
    0x09ea) r rfl rfl
  have ⟨sMRt, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jalr .x0 .x26 0#32) (pc' :=
    0x09ec) r rfl rfl
  have ⟨bPre, r⟩ := checkXyzzSeq_split_drop (n := 9) (pc' := 0x0a02) r rfl
  have ⟨sBeq, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .beq .x13 .x0 0xa#32) (pc' :=
    0x0a04) r rfl rfl
  have ⟨sMv, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .add .x11 .x0 .x13) (pc' :=
    0x0a06) r rfl rfl
  have ⟨sJCp, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .jal .x1 0xfffff750#32) (pc' :=
    0x0a0a) r rfl rfl
  have ⟨sJSk, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x0 0x6#32) (pc' :=
    0x0a0c) r rfl rfl
  have ⟨sJZr, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .jal .x1 0xfffff75a#32) (pc' :=
    0x0a10) r rfl rfl
  have ⟨bLI, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0a14) r rfl
  have ⟨bS1, r⟩ := checkXyzzSeq_split_drop (n := 6) (pc' := 0x0a20) r rfl
  have ⟨sJM1, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .jal .x26 0xffffff98#32) (pc' :=
    0x0a24) r rfl rfl
  have ⟨bMA2, r⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x0a2e) r rfl
  have ⟨bMB2, r⟩ := checkXyzzSeq_split_drop (n := 6) (pc' := 0x0a40) r rfl
  have ⟨sJM2, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .jal .x26 0xffffff78#32) (pc' :=
    0x0a44) r rfl rfl
  have ⟨bPst, r⟩ := checkXyzzSeq_split_drop (n := 7) (pc' := 0x0a54) r rfl
  have ⟨sJSh, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .jal .x1 0xfffff702#32) (pc' :=
    0x0a58) r rfl rfl
  have ⟨bTl, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0a5c) r rfl
  have ⟨sOBne, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .bne .x9 .x0 0xffffffb8#32) (pc' :=
    0x0a5e) r rfl rfl
  have ⟨bEPr, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x0a64) r rfl
  have ⟨sJCs, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffae0#32) (pc' :=
    0x0a66) r rfl rfl
  have ⟨bEPo, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0a6a) r rfl
  have ⟨sRet, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jalr .x0 .x1 0#32) (pc' :=
    0x0a6c) r rfl rfl
  exact ⟨checkXyzzBlock_of_seq bMPre (by decide), checkXyzzBlock_of_seq bMA (by decide),
    checkXyzzBlock_of_seq bMB (by decide), sMBne, sMRt,
    checkXyzzBlock_of_seq bPre (by decide), sBeq, sMv, sJCp, sJSk, sJZr,
    checkXyzzBlock_of_seq bLI (by decide), checkXyzzBlock_of_seq bS1 (by decide), sJM1,
    checkXyzzBlock_of_seq bMA2 (by decide), checkXyzzBlock_of_seq bMB2 (by decide), sJM2,
    checkXyzzBlock_of_seq bPst (by decide), sJSh, checkXyzzBlock_of_seq bTl (by decide), sOBne,
    checkXyzzBlock_of_seq bEPr (by decide), sJCs, checkXyzzBlock_of_seq bEPo (by decide), sRet⟩

private theorem mnRetPcs_ok :
    checkValidRetPcs [0x0a0a, 0x0a10, 0x0a24, 0x0a44, 0x0a58, 0x0a66] = true := by
  decide +kernel

noncomputable def mnNsObs (pc : BitVec 32) : XyzzObsStepClass :=
  { pc := pc, memClass := .none, status := some .stepped }

noncomputable def mnLdObs (pc addr : BitVec 32) : XyzzObsStepClass :=
  { pc := pc, memClass := classifyXyzzMemAccess (some (false, addr, 4)), status := some .stepped }

noncomputable def mnStObs (pc addr : BitVec 32) : XyzzObsStepClass :=
  { pc := pc, memClass := .exact true addr 4, status := some .stepped }

noncomputable def mnMac8IterPcs : List (BitVec 32) :=
  blockPcs 0x09bc mnMac8ASteps ++ blockPcs 0x09d6 mnMac8BSteps ++ [0x09e6#32]

noncomputable def mnMac8Pcs : List (BitVec 32) :=
  blockPcs 0x09b8 mnMac8PreSteps ++ (List.range 8).flatMap (fun _ => mnMac8IterPcs) ++ [0x09ea#32]

noncomputable def mnMac8IterObs (acc y : BitVec 32) (i : Nat) : List XyzzObsStepClass :=
  [ mnLdObs 0x09bc#32 (y + BitVec.ofNat 32 (4 * i)), mnNsObs 0x09be#32, mnNsObs 0x09c2#32
  , mnLdObs 0x09c6#32 (acc + BitVec.ofNat 32 (4 * i)), mnNsObs 0x09ca#32, mnNsObs 0x09cc#32
  , mnNsObs 0x09d0#32, mnNsObs 0x09d2#32
  , mnStObs 0x09d6#32 (acc + BitVec.ofNat 32 (4 * i)), mnNsObs 0x09da#32, mnNsObs 0x09de#32
  , mnNsObs 0x09e0#32, mnNsObs 0x09e2#32, mnNsObs 0x09e4#32, mnNsObs 0x09e6#32 ]

noncomputable def mnMac8Obs (acc y : BitVec 32) : List XyzzObsStepClass :=
  [mnNsObs 0x09b8#32, mnNsObs 0x09ba#32] ++
  (List.range 8).flatMap (mnMac8IterObs acc y) ++ [mnNsObs 0x09ea#32]

noncomputable def mnOutIterPcs : List (BitVec 32) :=
  blockPcs 0x0a14 mnOutS1Steps ++ [0x0a20#32] ++ mnMac8Pcs ++
  blockPcs 0x0a24 mnOutMidASteps ++ blockPcs 0x0a2e mnOutMidBSteps ++ [0x0a40#32] ++ mnMac8Pcs ++
  blockPcs 0x0a44 mnOutPostSteps ++ [0x0a54#32] ++ copyW8Pcs ++
  blockPcs 0x0a58 mnOutTailSteps ++ [0x0a5c#32]

noncomputable def mnOutIterObs (sp a b : BitVec 32) (i : Nat) : List XyzzObsStepClass :=
  [ mnLdObs 0x0a14#32 (sp + 60#32), mnLdObs 0x0a16#32 (a + BitVec.ofNat 32 (4 * i))
  , mnNsObs 0x0a18#32, mnStObs 0x0a1a#32 (sp + 60#32), mnLdObs 0x0a1c#32 (sp + 40#32)
  , mnNsObs 0x0a1e#32, mnNsObs 0x0a20#32 ] ++ mnMac8Obs sp b ++
  [ mnLdObs 0x0a24#32 (sp + 32#32), mnNsObs 0x0a26#32, mnNsObs 0x0a28#32
  , mnStObs 0x0a2c#32 (sp + 32#32), mnLdObs 0x0a2e#32 sp, mnLdObs 0x0a30#32 (sp + 48#32)
  , mnNsObs 0x0a32#32, mnNsObs 0x0a36#32, mnNsObs 0x0a3a#32, mnNsObs 0x0a3e#32
  , mnNsObs 0x0a40#32 ] ++ mnMac8Obs sp 0x0a8c#32 ++
  [ mnLdObs 0x0a44#32 (sp + 32#32), mnNsObs 0x0a46#32, mnNsObs 0x0a48#32, mnNsObs 0x0a4c#32
  , mnStObs 0x0a4e#32 (sp + 32#32), mnNsObs 0x0a50#32, mnNsObs 0x0a52#32, mnNsObs 0x0a54#32 ] ++
  copyW8Obs sp (sp + 4#32) ++
  [ mnStObs 0x0a58#32 (sp + 32#32), mnNsObs 0x0a5a#32, mnNsObs 0x0a5c#32 ]

/-- Exact constant-time PC trace of `fe_mac_mod_n` (`useC = true`: `2,860`, `false`: `2,843`). -/
noncomputable def feMacModNPcs (useC : Bool) : List (BitVec 32) :=
  blockPcs 0x09ec mnPreSteps ++ [0x0a02#32] ++
  (if useC then [0x0a04#32, 0x0a06#32] ++ copyW8Pcs ++ [0x0a0a#32]
   else [0x0a0c#32] ++ zeroW8Pcs) ++
  blockPcs 0x0a10 mnLoopInitSteps ++
  (List.range 8).flatMap (fun _ => mnOutIterPcs) ++
  blockPcs 0x0a5e mnEpilPreSteps ++ [0x0a64#32] ++ csubNPcs ++
  blockPcs 0x0a66 mnEpilPostSteps ++ [0x0a6a#32]

/-- Exact constant-time observation trace of `fe_mac_mod_n`. -/
noncomputable def feMacModNObs (spIn dst a b c : BitVec 32) (useC : Bool) :
    List XyzzObsStepClass :=
  let sp := spIn + 0xffffffc0#32
  [ mnNsObs 0x09ec#32, mnStObs 0x09ee#32 (sp + 36#32), mnStObs 0x09f0#32 (sp + 40#32)
  , mnStObs 0x09f2#32 (sp + 44#32), mnNsObs 0x09f4#32, mnNsObs 0x09f8#32
  , mnStObs 0x09fc#32 (sp + 48#32), mnStObs 0x09fe#32 (sp + 60#32), mnNsObs 0x0a00#32
  , mnNsObs 0x0a02#32 ] ++
  (if useC then [mnNsObs 0x0a04#32, mnNsObs 0x0a06#32] ++ copyW8Obs sp c ++ [mnNsObs 0x0a0a#32]
   else [mnNsObs 0x0a0c#32] ++ zeroW8Obs sp) ++
  [ mnStObs 0x0a10#32 (sp + 32#32), mnNsObs 0x0a12#32 ] ++
  (List.range 8).flatMap (mnOutIterObs sp a b) ++
  [ mnLdObs 0x0a5e#32 (sp + 36#32), mnNsObs 0x0a60#32, mnLdObs 0x0a62#32 (sp + 32#32)
  , mnNsObs 0x0a64#32 ] ++ csubNObs dst sp ++
  [ mnLdObs 0x0a66#32 (sp + 44#32), mnNsObs 0x0a68#32, mnNsObs 0x0a6a#32 ]

/-! ## 3. `.Lmn_mac8` (`123` steps) & Forward-Shift `copy_w8` (`50` steps) -/

private theorem mn_mac8_iter {fs : XyzzFastState} {m c yBase : BitVec 32} {i : Nat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x09bc#32)
    (hx8 : fs.getR .x8 = m) (hx5 : fs.getR .x5 = c) (hx27 : fs.getR .x27 = BitVec.ofNat 32 (8 - i))
    (hx10 : fs.getR .x10 = 0x0f18#32 + BitVec.ofNat 32 (4 * i))
    (hx12 : fs.getR .x12 = yBase + BitVec.ofNat 32 (4 * i))
    (hi : i < 8) (hyAl : yBase.toNat % 4 = 0) (hyHi : yBase.toNat + 32 ≤ 0x1000)
    (_hyDisj : yBase.toNat + 32 ≤ 0x0f18 ∨ 0x0f38 ≤ yBase.toNat)
    (hclks : clks.length = 15) :
    ∃ (fs' : XyzzFastState) (c' : BitVec 32),
      XyzzRun mnMac8IterPcs (mnMac8IterObs 0x0f18#32 yBase i) fs clks fs' ∧
      fs'.pc = (if i + 1 = 8 then 0x09ea#32 else 0x09bc#32) ∧
      fs'.getR .x8 = m ∧ fs'.getR .x5 = c' ∧
      fs'.getR .x27 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      fs'.getR .x10 = 0x0f18#32 + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x12 = yBase + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x7 = fs.getR .x7 ∧ fs'.getR .x9 = fs.getR .x9 ∧
      fs'.getR .x26 = fs.getR .x26 ∧
      (fs'.mem (BitVec.ofNat 10 (966 + i))).toNat + 2 ^ 32 * c'.toNat =
        (fs.mem (BitVec.ofNat 10 (966 + i))).toNat +
          m.toNat * (fs.mem (BitVec.ofNat 10 (yBase.toNat / 4 + i))).toNat + c.toNat ∧
      FifosEq fs' fs ∧
      (∀ a : BitVec 10, a ≠ BitVec.ofNat 10 (966 + i) → fs'.mem a = fs.mem a) := by
  let cA := clks.take 8
  let cB := (clks.drop 8).take 6
  let cBr := clks[14]'(by omega)
  have hSplit : clks = cA ++ cB ++ [cBr] := by
    calc clks = cA ++ clks.drop 8 := (List.take_append_drop 8 clks).symm
      _ = cA ++ cB ++ clks.drop 14 := by rw [xyzz_drop_cut clks 8 6]; simp [cB]
      _ = _ := by
          rw [xyzz_drop_split1 clks 14 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have hC := modNMac_certs
  have haNat : (0x0f18#32 + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat = 4 * (966 + i) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hyNat : (yBase + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat = yBase.toNat + 4 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hExA := bv32_aligned_extract
    (show (0x0f18#32 + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat % 4 = 0 by rw [haNat]; omega)
    (off := 0) (by decide) (by rw [haNat]; omega)
  have hExY := bv32_aligned_extract
    (show (yBase + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat % 4 = 0 by rw [hyNat]; omega)
    (off := 0) (by decide) (by rw [hyNat]; omega)
  simp only [BitVec.add_zero] at hExA hExY
  have rA := xyzzRun_block_anyClks 0x09bc mnMac8ASteps cA fs hpc
    (by simp [cA, mnMac8ASteps, hclks]) rfl hC.2.1 (by
      rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10 hx12
      simp only [blockReady0, blockReady, mnMac8ASteps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        SReg.toReg, BioRegs.get, BioRegs.set, hx10, hx12, BitVec.add_zero]
      exact ⟨⟨hExY.1, hExY.2.1⟩, trivial, trivial, ⟨hExA.1, hExA.2.1⟩, trivial, trivial,
        trivial, trivial, trivial⟩)
  obtain ⟨fA, hfAEq⟩ : ∃ s, execXyzzBlock0 mnMac8ASteps fs = s := ⟨_, rfl⟩
  rw [hfAEq] at rA
  have pcA : fA.pc = 0x09d6#32 := by
    rw [← hfAEq]; exact execXyzzBlock0_pc mnMac8ASteps 0x09bc fs hpc (by decide) (by decide)
  have hObsA : blockObs0 0x09bc mnMac8ASteps fs = (mnMac8IterObs 0x0f18#32 yBase i).take 8 := by
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10 hx12
    simp only [blockObs0, blockObs, mnMac8IterObs, mnMac8ASteps, List.length_cons, List.length_nil,
      List.replicate, List.take_succ_cons, List.take_zero, execXyzzOp, fastOpObs,
      XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set, hx10, hx12,
      BitVec.add_zero, mnLdObs, mnNsObs, mnStObs]
  let y := fs.mem (BitVec.ofNat 10 (yBase.toNat / 4 + i))
  let acc := fs.mem (BitVec.ofNat 10 (966 + i))
  let pLo := m * y
  let pHi := BitVec.extractLsb' 32 32 (m.zeroExtend 64 * y.zeroExtend 64)
  let x1 := acc + pLo
  let k1 : BitVec 32 := if BitVec.ult x1 pLo then 1#32 else 0#32
  let x2 := x1 + c
  let k2 : BitVec 32 := if BitVec.ult x2 c then 1#32 else 0#32
  let c' := pHi + k1 + k2
  have hidxA : (0x0f18#32 + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat / 4 = 966 + i := by
    rw [haNat]; omega
  have hidxY : (yBase + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat / 4 = yBase.toNat / 4 + i := by
    rw [hyNat]; omega
  have hfA : fA.getR .x3 = x2 ∧ fA.getR .x15 = pHi ∧ fA.getR .x4 = k1 ∧ fA.getR .x13 = k2 ∧
      fA.getR .x8 = m ∧ fA.getR .x27 = BitVec.ofNat 32 (8 - i) ∧
      fA.getR .x10 = 0x0f18#32 + BitVec.ofNat 32 (4 * i) ∧
      fA.getR .x12 = yBase + BitVec.ofNat 32 (4 * i) ∧
      fA.getR .x1 = fs.getR .x1 ∧ fA.getR .x2 = fs.getR .x2 ∧
      fA.getR .x7 = fs.getR .x7 ∧ fA.getR .x9 = fs.getR .x9 ∧ fA.getR .x26 = fs.getR .x26 ∧
      FifosEq fA fs ∧ fA.mem = fs.mem := by
    rw [← hfAEq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx8 hx5 hx27 hx10 hx12
    simp only [execXyzzBlock0, execXyzzBlock, mnMac8ASteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx8, hx5, hx27, hx10, hx12, BitVec.add_zero, hExA.2.2, hExY.2.2, hidxA, hidxY,
      Nat.zero_div, Nat.add_zero, BitVec.ult_iff_lt, FifosEq, x2, x1, acc, pLo, pHi, k1, k2, y]
    exact ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfAEq
  rcases hfA with ⟨x3_A, x15_A, x4_A, x13_A, x8_A, x27_A, x10_A, x12_A, x1_A, x2_A, x7_A, x9_A,
    x26_A, ffA, mA⟩
  have rB := xyzzRun_block_anyClks 0x09d6 mnMac8BSteps cB fA pcA
    (by simp [cB, mnMac8BSteps, hclks]) rfl hC.2.2.1 (by
      rcases fA with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10_A
      simp only [blockReady0, blockReady, mnMac8BSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, x10_A,
        BitVec.add_zero]
      exact ⟨⟨by rw [haNat]; omega, hExA.1, hExA.2.1⟩, trivial, trivial, trivial, trivial,
        trivial, trivial⟩)
  obtain ⟨fB, hfBEq⟩ : ∃ s, execXyzzBlock0 mnMac8BSteps fA = s := ⟨_, rfl⟩
  rw [hfBEq] at rB
  have pcB : fB.pc = 0x09e6#32 := by
    rw [← hfBEq]; exact execXyzzBlock0_pc mnMac8BSteps 0x09d6 fA pcA (by decide) (by decide)
  have hObsB : blockObs0 0x09d6 mnMac8BSteps fA =
      ((mnMac8IterObs 0x0f18#32 yBase i).drop 8).take 6 := by
    rcases fA with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10_A
    simp only [blockObs0, blockObs, mnMac8IterObs, mnMac8BSteps, List.length_cons, List.length_nil,
      List.replicate, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get, x10_A, BitVec.add_zero, mnLdObs,
      mnNsObs, mnStObs]
  have hdec : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
    rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have haNxt : 0x0f18#32 + BitVec.ofNat 32 (4 * i) + 4#32 =
      0x0f18#32 + BitVec.ofNat 32 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, haNat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hyNxt : yBase + BitVec.ofNat 32 (4 * i) + 4#32 = yBase + BitVec.ofNat 32 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hyNat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      BitVec.toNat_ofNat]; omega
  have hfB : fB.getR .x8 = m ∧ fB.getR .x5 = c' ∧
      fB.getR .x27 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      fB.getR .x10 = 0x0f18#32 + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fB.getR .x12 = yBase + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fB.getR .x1 = fs.getR .x1 ∧ fB.getR .x2 = fs.getR .x2 ∧
      fB.getR .x7 = fs.getR .x7 ∧ fB.getR .x9 = fs.getR .x9 ∧ fB.getR .x26 = fs.getR .x26 ∧
      FifosEq fB fA ∧
      fB.mem = fun a => if a == BitVec.ofNat 10 (966 + i) then x2 else fs.mem a := by
    rw [← hfBEq]
    rcases fA with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at mA
    simp only [XyzzFastState.getR, SReg.toReg,
      BioRegs.get] at x3_A x15_A x4_A x13_A x8_A x27_A x10_A x12_A x1_A x2_A x7_A x9_A x26_A
    simp only [execXyzzBlock0, execXyzzBlock, mnMac8BSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, x3_A, x15_A, x4_A, x13_A, x8_A, x27_A, x10_A, x12_A,
      x1_A, x2_A, x7_A, x9_A, x26_A, BitVec.add_zero, hExA.2.2, hidxA, Nat.zero_div, Nat.add_zero,
      hdec, haNxt, hyNxt, mA, FifosEq, c']
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfBEq
  rcases hfB with ⟨x8_B, x5_B, x27_B, x10_B, x12_B, x1_B, x2_B, x7_B, x9_B, x26_B, ffB, mB⟩
  have rBr := xyzzRun_step1 0x09e6 4 (.bne .x27 .x0 0xffffffd6#32) cBr fB pcB
    hC.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have hBrEq : execXyzzOp cBr (.bne .x27 .x0 0xffffffd6#32) 4 fB =
      { fB with pc := if i + 1 = 8 then 0x09ea#32 else 0x09bc#32 } := by
    have hx27' : fB.x27 = BitVec.ofNat 32 (8 - (i + 1)) := x27_B
    simp only [execXyzzOp, pcB, hx27', XyzzFastState.getR, SReg.toReg, BioRegs.get]
    by_cases h8 : i + 1 = 8
    · simp [h8]
    · have hne : BitVec.ofNat 32 (7 - i) ≠ 0#32 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      simp [h8, hne]
  rw [hBrEq] at rBr
  have hfull : XyzzRun mnMac8IterPcs (mnMac8IterObs 0x0f18#32 yBase i) fs clks
      { fB with pc := if i + 1 = 8 then 0x09ea#32 else 0x09bc#32 } :=
    xyzzRun_cast ((rA.trans rB).trans rBr)
      (by simp only [mnMac8IterPcs, List.append_assoc])
      (by rw [hObsA, hObsB]; simp only [mnMac8IterObs, fastOpObs, mnLdObs, mnNsObs, mnStObs,
            List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
            List.cons_append, List.nil_append])
      hSplit.symm
  refine ⟨{ fB with pc := if i + 1 = 8 then 0x09ea#32 else 0x09bc#32 }, c', hfull, rfl,
    x8_B, x5_B, x27_B, x10_B, x12_B, x1_B, x2_B, x7_B, x9_B, x26_B, ?_,
    ⟨ffB.1.trans ffA.1, ffB.2.1.trans ffA.2.1, ffB.2.2.1.trans ffA.2.2.1,
     ffB.2.2.2.trans ffA.2.2.2⟩,
    fun a hne => by change fB.mem a = fs.mem a; rw [mB]; simp [beq_false_of_ne hne]⟩
  change (fB.mem (BitVec.ofNat 10 (966 + i))).toNat + 2 ^ 32 * c'.toNat = _
  rw [mB]
  simp only [beq_self_eq_true, ↓reduceIte]
  exact mnMac_step_exact acc m y c

private theorem mn_mac8_loop {yBase : BitVec 32} (hyAl : yBase.toNat % 4 = 0)
    (hyHi : yBase.toNat + 32 ≤ 0x1000)
    (hyDisj : yBase.toNat + 32 ≤ 0x0f18 ∨ 0x0f38 ≤ yBase.toNat) :
    ∀ k : Nat, k ≤ 8 →
    ∀ {fs : XyzzFastState} {m : BitVec 32} {clks : List (BitVec 30)},
      fs.pc = 0x09bc#32 → fs.getR .x8 = m → fs.getR .x5 = 0#32 → fs.getR .x27 = 8#32 →
      fs.getR .x10 = 0x0f18#32 → fs.getR .x12 = yBase →
      clks.length = 15 * k →
      ∃ (fs' : XyzzFastState) (c' : BitVec 32),
        XyzzRun ((List.range k).flatMap fun _ => mnMac8IterPcs)
          ((List.range k).flatMap (mnMac8IterObs 0x0f18#32 yBase)) fs clks fs' ∧
        fs'.pc = (if k = 8 then 0x09ea#32 else 0x09bc#32) ∧
        fs'.getR .x8 = m ∧ fs'.getR .x5 = c' ∧ fs'.getR .x27 = BitVec.ofNat 32 (8 - k) ∧
        fs'.getR .x10 = 0x0f18#32 + BitVec.ofNat 32 (4 * k) ∧
        fs'.getR .x12 = yBase + BitVec.ofNat 32 (4 * k) ∧
        fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
        fs'.getR .x7 = fs.getR .x7 ∧ fs'.getR .x9 = fs.getR .x9 ∧
        fs'.getR .x26 = fs.getR .x26 ∧
        xyzzWordsVal (memReadWords fs'.mem 966 k) + 2 ^ (32 * k) * c'.toNat =
          xyzzWordsVal (memReadWords fs.mem 966 k) +
            m.toNat * xyzzWordsVal (memReadWords fs.mem (yBase.toNat / 4) k) ∧
        FifosEq fs' fs ∧ MemPresOutside 966 (966 + k) fs'.mem fs.mem := by
  intro k hk
  induction k with
  | zero =>
    intro fs m clks hpc hx8 hx5 hx27 hx10 hx12 hclks
    cases clks with
    | cons _ _ => simp at hclks
    | nil =>
      refine ⟨fs, 0#32, XyzzRun.refl fs, by simpa using hpc, hx8, hx5, hx27,
        by simpa using hx10, by simpa using hx12, rfl, rfl, rfl, rfl, rfl,
        by simp [memReadWords, xyzzWordsVal],
        ⟨rfl, rfl, rfl, rfl⟩, MemPresOutside.refl _ _ _⟩
  | succ k ih =>
    intro fs m clks hpc hx8 hx5 hx27 hx10 hx12 hclks
    let c0 := clks.take (15 * k)
    let c1 := clks.drop (15 * k)
    have hSplit : clks = c0 ++ c1 := (List.take_append_drop (15 * k) clks).symm
    obtain ⟨f1, c1v, r0, pc1, x8_1, x5_1, x27_1, x10_1, x12_1, x1_1, x2_1, x7_1, x9_1, x26_1,
      hInv1, ff1, hpr1⟩ :=
      ih (by omega) (clks := c0) hpc hx8 hx5 hx27 hx10 hx12
        (by dsimp only [c0]; rw [List.length_take, hclks]; omega)
    have hk8 : k ≠ 8 := by omega
    simp only [hk8, ↓reduceIte] at pc1
    obtain ⟨f2, c2v, r1, pc2, x8_2, x5_2, x27_2, x10_2, x12_2, x1_2, x2_2, x7_2, x9_2, x26_2,
      hSt, ff2, hm2⟩ :=
      mn_mac8_iter (fs := f1) (i := k) (clks := c1) pc1 x8_1 x5_1 x27_1 x10_1 x12_1
        (by omega) hyAl hyHi hyDisj (by dsimp only [c1]; rw [List.length_drop, hclks]; omega)
    have hfull : XyzzRun ((List.range (k + 1)).flatMap fun _ => mnMac8IterPcs)
        ((List.range (k + 1)).flatMap (mnMac8IterObs 0x0f18#32 yBase)) fs clks f2 :=
      xyzzRun_cast (r0.trans r1)
        (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil])
        (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil])
        hSplit.symm
    have hInv2 : xyzzWordsVal (memReadWords f2.mem 966 (k + 1)) + 2 ^ (32 * (k + 1)) * c2v.toNat =
        xyzzWordsVal (memReadWords fs.mem 966 (k + 1)) +
          m.toNat * xyzzWordsVal (memReadWords fs.mem (yBase.toNat / 4) (k + 1)) := by
      have hPreEq : memReadWords f2.mem 966 k = memReadWords f1.mem 966 k :=
        memReadWords_congr_mn fun j hj => hm2 _ (by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega)
      have hA1 : f1.mem (BitVec.ofNat 10 (966 + k)) = fs.mem (BitVec.ofNat 10 (966 + k)) :=
        hpr1 _ (by rw [BitVec.toNat_ofNat]; omega)
      have hY1 : f1.mem (BitVec.ofNat 10 (yBase.toNat / 4 + k)) =
          fs.mem (BitVec.ofNat 10 (yBase.toNat / 4 + k)) :=
        hpr1 _ (by rw [BitVec.toNat_ofNat]; omega)
      rw [memReadWords_succ_mn, hPreEq, memReadWords_succ_mn fs.mem 966 k,
        memReadWords_succ_mn fs.mem (yBase.toNat / 4) k]
      rw [hA1, hY1] at hSt
      have hpow : 2 ^ (32 * (k + 1)) = 2 ^ (32 * k) * 2 ^ 32 := by
        rw [show 32 * (k + 1) = 32 * k + 32 by omega, Nat.pow_add]
      rw [hpow, Nat.mul_add, Nat.mul_left_comm m.toNat (2 ^ (32 * k))]
      calc xyzzWordsVal (memReadWords f1.mem 966 k) +
            2 ^ (32 * k) * (f2.mem (BitVec.ofNat 10 (966 + k))).toNat +
            2 ^ (32 * k) * 2 ^ 32 * c2v.toNat
          = xyzzWordsVal (memReadWords f1.mem 966 k) +
            2 ^ (32 * k) * ((f2.mem (BitVec.ofNat 10 (966 + k))).toNat + 2 ^ 32 * c2v.toNat) := by
              grind
        _ = xyzzWordsVal (memReadWords f1.mem 966 k) + 2 ^ (32 * k) * c1v.toNat +
            2 ^ (32 * k) * (fs.mem (BitVec.ofNat 10 (966 + k))).toNat +
            2 ^ (32 * k) * (m.toNat * (fs.mem (BitVec.ofNat 10 (yBase.toNat / 4 + k))).toNat) := by
              rw [hSt]; grind
        _ = _ := by rw [hInv1]; grind
    refine ⟨f2, c2v, hfull, pc2, x8_2, x5_2, x27_2, x10_2, x12_2, x1_2.trans x1_1,
      x2_2.trans x2_1, x7_2.trans x7_1, x9_2.trans x9_1, x26_2.trans x26_1, hInv2,
      ⟨ff2.1.trans ff1.1, ff2.2.1.trans ff1.2.1, ff2.2.2.1.trans ff1.2.2.1,
       ff2.2.2.2.trans ff1.2.2.2⟩, fun a ha => ?_⟩
    have hne : a ≠ BitVec.ofNat 10 (966 + k) := by
      intro h; subst h; rw [BitVec.toNat_ofNat] at ha; omega
    exact (hm2 a hne).trans (hpr1 a (by omega))

private theorem xyzz_mn_mac8_spec {fs : XyzzFastState} {m yBase tgt : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x09b8#32)
    (hx10 : fs.getR .x10 = 0x0f18#32) (hx12 : fs.getR .x12 = yBase)
    (hx8 : fs.getR .x8 = m) (hx26 : fs.getR .x26 = tgt)
    (hyAl : yBase.toNat % 4 = 0) (hyHi : yBase.toNat + 32 ≤ 0x1000)
    (hyDisj : yBase.toNat + 32 ≤ 0x0f18 ∨ 0x0f38 ≤ yBase.toNat)
    (hret : ValidRetPc tgt) (hclks : clks.length = 123) :
    ∃ (fs' : XyzzFastState) (c' : BitVec 32),
      XyzzRun mnMac8Pcs (mnMac8Obs 0x0f18#32 yBase) fs clks fs' ∧
      fs'.pc = tgt ∧ fs'.getR .x5 = c' ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x7 = fs.getR .x7 ∧ fs'.getR .x9 = fs.getR .x9 ∧
      xyzzWordsVal (memReadWords fs'.mem 966 8) + 2 ^ 256 * c'.toNat =
        xyzzWordsVal (memReadWords fs.mem 966 8) +
          m.toNat * xyzzWordsVal (memReadWords fs.mem (yBase.toNat / 4) 8) ∧
      FifosEq fs' fs ∧ MemPresOutside 966 974 fs'.mem fs.mem := by
  let cPre := clks.take 2
  let cLp := (clks.drop 2).take 120
  let cRt := clks[122]'(by omega)
  have hSplit : clks = cPre ++ cLp ++ [cRt] := by
    calc clks = cPre ++ clks.drop 2 := (List.take_append_drop 2 clks).symm
      _ = cPre ++ cLp ++ clks.drop 122 := by rw [xyzz_drop_cut clks 2 120]; simp [cLp]
      _ = _ := by
          rw [xyzz_drop_split1 clks 122 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have hC := modNMac_certs
  have rPre := xyzzRun_block_anyClks 0x09b8 mnMac8PreSteps cPre fs hpc
    (by simp [cPre, mnMac8PreSteps, hclks]) rfl hC.1
    (by simp [blockReady0, blockReady, mnMac8PreSteps, fastOpReady])
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 mnMac8PreSteps fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rPre
  have pc1 : f1.pc = 0x09bc#32 := by
    rw [← hf1Eq]; exact execXyzzBlock0_pc mnMac8PreSteps 0x09b8 fs hpc (by decide) (by decide)
  have hObsPre : blockObs0 0x09b8 mnMac8PreSteps fs = [mnNsObs 0x09b8#32, mnNsObs 0x09ba#32] := by
    simp only [blockObs0, blockObs, mnMac8PreSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, mnNsObs]
  have hf1 : f1.getR .x8 = m ∧ f1.getR .x5 = 0#32 ∧ f1.getR .x27 = 8#32 ∧
      f1.getR .x10 = 0x0f18#32 ∧ f1.getR .x12 = yBase ∧ f1.getR .x1 = fs.getR .x1 ∧
      f1.getR .x2 = fs.getR .x2 ∧ f1.getR .x7 = fs.getR .x7 ∧ f1.getR .x9 = fs.getR .x9 ∧
      f1.getR .x26 = tgt ∧ FifosEq f1 fs ∧ f1.mem = fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10 hx12 hx8 hx26
    simp only [execXyzzBlock0, execXyzzBlock, mnMac8PreSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx10, hx12, hx8, hx26, FifosEq]
    exact ⟨trivial, by decide, by decide, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  rcases hf1 with ⟨x8_1, x5_1, x27_1, x10_1, x12_1, x1_1, x2_1, x7_1, x9_1, x26_1, ff1, m1⟩
  obtain ⟨f2, c', rLp, pc2, _, x5_2, _, _, _, x1_2, x2_2, x7_2, x9_2, x26_2, hInv, ff2, hpr⟩ :=
    mn_mac8_loop hyAl hyHi hyDisj 8 (by decide) (fs := f1) (clks := cLp)
      pc1 x8_1 x5_1 x27_1 x10_1 x12_1 (by simp [cLp, hclks])
  simp only [↓reduceIte] at pc2
  have rRt := xyzzRun_jr_eq (r := .x26) (tgt := tgt) (clk := cRt) pc2 (x26_2.trans x26_1) hret
    hC.2.2.2.2.1
  have hfull : XyzzRun mnMac8Pcs (mnMac8Obs 0x0f18#32 yBase) fs clks { f2 with pc := tgt } :=
    xyzzRun_cast ((rPre.trans rLp).trans rRt)
      (by simp only [mnMac8Pcs, List.append_assoc])
      (by rw [hObsPre]; simp only [mnMac8Obs, mnNsObs, List.cons_append, List.nil_append])
      hSplit.symm
  rw [m1] at hInv hpr
  exact ⟨{ f2 with pc := tgt }, c', hfull, rfl, x5_2, x1_2.trans x1_1, x2_2.trans x2_1,
    x7_2.trans x7_1, x9_2.trans x9_1, hInv,
    ⟨ff2.1.trans ff1.1, ff2.2.1.trans ff1.2.1, ff2.2.2.1.trans ff1.2.2.1,
     ff2.2.2.2.trans ff1.2.2.2⟩, hpr⟩

/-- Forward overlapping 1-word shift via `copy_w8(0x0f18, 0x0f1c)` (`50` steps):
copies `mem[967..974] → mem[966..973]`, preserving `x1, x2, x7, x9`, all FIFOs, and all memory
outside `[966, 974)`. -/
private theorem xyzz_copy_w8_shift_spec {fs : XyzzFastState} {ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0156#32)
    (hx10 : fs.getR .x10 = 0x0f18#32) (hx11 : fs.getR .x11 = 0x0f1c#32) (hra : fs.getR .x1 = ra)
    (hret : ValidRetPc ra) (hclks : clks.length = 50) :
    ∃ fs' : XyzzFastState,
      XyzzRun copyW8Pcs (copyW8Obs 0x0f18#32 0x0f1c#32) fs clks fs' ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x7 = fs.getR .x7 ∧ fs'.getR .x9 = fs.getR .x9 ∧
      memReadWords fs'.mem 966 8 = memReadWords fs.mem 967 8 ∧
      FifosEq fs' fs ∧ MemPresOutside 966 974 fs'.mem fs.mem := by
  cases clks with
  | nil => simp at hclks
  | cons c0 cs =>
    simp only [List.length_cons] at hclks
    have hC := copyW8Shift_certs
    have rLi := xyzzRun_step1 0x0156 2 (.addi .x12 .x0 8#32) c0 fs hpc hC.1
      (fun _ _ _ h => by cases h) trivial
    obtain ⟨f0, hf0Eq⟩ : ∃ s, execXyzzOp c0 (.addi .x12 .x0 8#32) 2 fs = s := ⟨_, rfl⟩
    rw [hf0Eq] at rLi
    have hf0 : f0.pc = 0x0158#32 ∧ f0.getR .x10 = 0x0f18#32 ∧ f0.getR .x11 = 0x0f1c#32 ∧
        f0.getR .x12 = 8#32 ∧ f0.getR .x1 = ra ∧ f0.getR .x2 = fs.getR .x2 ∧
        f0.getR .x7 = fs.getR .x7 ∧ f0.getR .x9 = fs.getR .x9 ∧
        FifosEq f0 fs ∧ f0.mem = fs.mem := by
      rw [← hf0Eq]
      rcases fs with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10 hx11 hra
      dsimp only at hpc; subst pc_
      simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
        BioRegs.set, hx10, hx11, hra, FifosEq]
      exact ⟨by decide, trivial, trivial, by decide, trivial, trivial, trivial, trivial,
        ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
    clear hf0Eq
    rcases hf0 with ⟨pc0, x10_0, x11_0, x12_0, x1_0, x2_0, x7_0, x9_0, ff0, m0⟩
    have hLoop : ∀ k : Nat, k ≤ 8 →
        ∀ {csK : List (BitVec 30)}, csK.length = 6 * k →
        ∃ fk : XyzzFastState,
          XyzzRun ((List.range k).flatMap fun _ =>
              [0x0158#32, 0x015a#32, 0x015c#32, 0x015e#32, 0x0160#32, 0x0162#32])
            ((List.range k).flatMap fun i =>
              [ { pc := 0x0158#32
                  memClass :=
                    classifyXyzzMemAccess (some (false, 0x0f1c#32 + BitVec.ofNat 32 (4 * i), 4))
                  status := some .stepped }
              , { pc := 0x015a#32
                  memClass := .exact true (0x0f18#32 + BitVec.ofNat 32 (4 * i)) 4
                  status := some .stepped }
              , mnNsObs 0x015c#32, mnNsObs 0x015e#32, mnNsObs 0x0160#32, mnNsObs 0x0162#32 ])
            f0 csK fk ∧
          fk.pc = (if k = 8 then 0x0164#32 else 0x0158#32) ∧
          fk.getR .x10 = 0x0f18#32 + BitVec.ofNat 32 (4 * k) ∧
          fk.getR .x11 = 0x0f1c#32 + BitVec.ofNat 32 (4 * k) ∧
          fk.getR .x12 = BitVec.ofNat 32 (8 - k) ∧
          fk.getR .x1 = ra ∧ fk.getR .x2 = fs.getR .x2 ∧
          fk.getR .x7 = fs.getR .x7 ∧ fk.getR .x9 = fs.getR .x9 ∧
          memReadWords fk.mem 966 k = memReadWords fs.mem 967 k ∧
          FifosEq fk f0 ∧ MemPresOutside 966 (966 + k) fk.mem fs.mem := by
      intro k hk
      induction k with
      | zero =>
        intro csK hL
        cases csK with
        | cons _ _ => simp at hL
        | nil =>
          exact ⟨f0, XyzzRun.refl f0, by simpa using pc0, by simpa using x10_0,
            by simpa using x11_0, x12_0, x1_0, x2_0, x7_0, x9_0, rfl,
            ⟨rfl, rfl, rfl, rfl⟩, m0 ▸ MemPresOutside.refl _ _ _⟩
      | succ k ih =>
        intro csK hL
        let cPre := csK.take (6 * k)
        let cBody := (csK.drop (6 * k)).take 5
        let cBr := csK[6 * k + 5]'(by omega)
        have hSp : csK = cPre ++ cBody ++ [cBr] := by
          calc csK = cPre ++ csK.drop (6 * k) := (List.take_append_drop (6 * k) csK).symm
            _ = cPre ++ cBody ++ csK.drop (6 * k + 5) := by
                rw [xyzz_drop_cut csK (6 * k) 5]; simp [cBody]
            _ = _ := by
                rw [xyzz_drop_split1 csK (6 * k + 5) (by omega),
                  List.drop_eq_nil_of_le (by omega), List.append_nil]
        obtain ⟨fk, rk, pck, x10k, x11k, x12k, x1k, x2k, x7k, x9k, hRdK, ffk, hprK⟩ :=
          ih (by omega) (csK := cPre) (by dsimp only [cPre]; rw [List.length_take, hL]; omega)
        have hk8 : k ≠ 8 := by omega
        simp only [hk8, ↓reduceIte] at pck
        have hdN : (0x0f18#32 + BitVec.ofNat 32 (4 * k) : BitVec 32).toNat = 4 * (966 + k) := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have hsN : (0x0f1c#32 + BitVec.ofNat 32 (4 * k) : BitVec 32).toNat = 4 * (967 + k) := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have hExD := bv32_aligned_extract
          (show (0x0f18#32 + BitVec.ofNat 32 (4 * k) : BitVec 32).toNat % 4 = 0 by rw [hdN]; omega)
          (off := 0) (by decide) (by rw [hdN]; omega)
        have hExS := bv32_aligned_extract
          (show (0x0f1c#32 + BitVec.ofNat 32 (4 * k) : BitVec 32).toNat % 4 = 0 by rw [hsN]; omega)
          (off := 0) (by decide) (by rw [hsN]; omega)
        simp only [BitVec.add_zero] at hExD hExS
        have rBd := xyzzRun_block_anyClks 0x0158 copyWBodySteps cBody fk pck
          (by
            dsimp only [cBody]; rw [List.length_take, List.length_drop, hL]; simp [copyWBodySteps]
            omega)
          rfl hC.2.1 (by
            rcases fk with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
            simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10k x11k
            simp only [blockReady0, blockReady, copyWBodySteps, List.length_cons, List.length_nil,
              List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
              SReg.toReg, BioRegs.get, BioRegs.set, x10k, x11k, BitVec.add_zero]
            exact ⟨⟨hExS.1, hExS.2.1⟩, ⟨by rw [hdN]; omega, hExD.1, hExD.2.1⟩,
              trivial, trivial, trivial, trivial⟩)
        obtain ⟨fb, hfbEq⟩ : ∃ s, execXyzzBlock0 copyWBodySteps fk = s := ⟨_, rfl⟩
        rw [hfbEq] at rBd
        have pcb : fb.pc = 0x0162#32 := by
          rw [← hfbEq]; exact execXyzzBlock0_pc copyWBodySteps 0x0158 fk pck (by decide) (by decide)
        have hObsBd : blockObs0 0x0158 copyWBodySteps fk =
            [ { pc := 0x0158#32
                memClass :=
                  classifyXyzzMemAccess (some (false, 0x0f1c#32 + BitVec.ofNat 32 (4 * k), 4))
                status := some .stepped }
            , { pc := 0x015a#32
                memClass := .exact true (0x0f18#32 + BitVec.ofNat 32 (4 * k)) 4
                status := some .stepped }
            , mnNsObs 0x015c#32, mnNsObs 0x015e#32, mnNsObs 0x0160#32 ] := by
          rcases fk with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
          simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10k x11k
          simp only [blockObs0, blockObs, copyWBodySteps, List.length_cons, List.length_nil,
            List.replicate, execXyzzOp, fastOpObs, XyzzFastState.getR, XyzzFastState.setR,
            SReg.toReg, BioRegs.get, BioRegs.set, x10k, x11k, BitVec.add_zero, mnNsObs]
        have hdec : BitVec.ofNat 32 (8 - k) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (k + 1)) := by
          apply BitVec.eq_of_toNat_eq
          have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
          rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have hdNxt : 0x0f18#32 + BitVec.ofNat 32 (4 * k) + 4#32 =
            0x0f18#32 + BitVec.ofNat 32 (4 * (k + 1)) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hdN, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have hsNxt : 0x0f1c#32 + BitVec.ofNat 32 (4 * k) + 4#32 =
            0x0f1c#32 + BitVec.ofNat 32 (4 * (k + 1)) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hsN, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have hidxD : (0x0f18#32 + BitVec.ofNat 32 (4 * k) : BitVec 32).toNat / 4 = 966 + k := by
          rw [hdN]; omega
        have hidxS : (0x0f1c#32 + BitVec.ofNat 32 (4 * k) : BitVec 32).toNat / 4 = 967 + k := by
          rw [hsN]; omega
        have hSrcRead : fk.mem (BitVec.ofNat 10 (967 + k)) = fs.mem (BitVec.ofNat 10 (967 + k)) :=
          hprK _ (by rw [BitVec.toNat_ofNat]; omega)
        have hfb : fb.getR .x10 = 0x0f18#32 + BitVec.ofNat 32 (4 * (k + 1)) ∧
            fb.getR .x11 = 0x0f1c#32 + BitVec.ofNat 32 (4 * (k + 1)) ∧
            fb.getR .x12 = BitVec.ofNat 32 (8 - (k + 1)) ∧
            fb.getR .x1 = ra ∧ fb.getR .x2 = fs.getR .x2 ∧
            fb.getR .x7 = fs.getR .x7 ∧ fb.getR .x9 = fs.getR .x9 ∧
            FifosEq fb fk ∧
            fb.mem = fun a => if a == BitVec.ofNat 10 (966 + k) then
              fs.mem (BitVec.ofNat 10 (967 + k)) else fk.mem a := by
          rw [← hfbEq]
          rcases fk with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
          dsimp only at hSrcRead
          simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10k x11k x12k x1k x2k x7k x9k
          simp only [execXyzzBlock0, execXyzzBlock, copyWBodySteps, List.length_cons,
            List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
            XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, x10k, x11k, x12k, x1k,
            x2k, x7k, x9k, BitVec.add_zero, hExD.2.2, hExS.2.2, hidxD, hidxS, Nat.zero_div,
            Nat.add_zero, hSrcRead, hdec, hdNxt, hsNxt, FifosEq]
          exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
        clear hfbEq
        rcases hfb with ⟨x10b, x11b, x12b, x1b, x2b, x7b, x9b, ffb, mb⟩
        have rBr := xyzzRun_step1 0x0162 2 (.bne .x12 .x0 0xfffffff6#32) cBr fb pcb
          hC.2.2.1 (fun _ _ _ h => by cases h) trivial
        have hBrEq : execXyzzOp cBr (.bne .x12 .x0 0xfffffff6#32) 2 fb =
            { fb with pc := if k + 1 = 8 then 0x0164#32 else 0x0158#32 } := by
          have hx12' : fb.regs.X12 = BitVec.ofNat 32 (8 - (k + 1)) := x12b
          simp only [execXyzzOp, pcb, hx12', XyzzFastState.getR, SReg.toReg, BioRegs.get]
          by_cases h8 : k + 1 = 8
          · simp [h8]
          · have hne : BitVec.ofNat 32 (7 - k) ≠ 0#32 := by
              intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
              omega
            simp [h8, hne]
        rw [hBrEq] at rBr
        have hRdNext : memReadWords fb.mem 966 (k + 1) = memReadWords fs.mem 967 (k + 1) := by
          have hApp : ∀ (m : BitVec 10 → BitVec 32) (b l : Nat),
              memReadWords m b (l + 1) = memReadWords m b l ++ [m (BitVec.ofNat 10 (b + l))] := by
            intro m b l
            induction l generalizing b with
            | zero => rfl
            | succ j ihj =>
              have h1 : memReadWords m b (j + 2) = m (BitVec.ofNat 10 b) :: memReadWords m (b +
                1) (j + 1) := rfl
              have h2 : memReadWords m b (j + 1) = m (BitVec.ofNat 10 b) :: memReadWords m (b +
                1) j := rfl
              rw [h1, h2, ihj (b + 1), List.cons_append, show b + 1 + j = b + (j + 1) by omega]
          rw [hApp fb.mem 966 k, hApp fs.mem 967 k]
          congr 1
          · rw [← hRdK]
            exact memReadWords_congr_mn fun j hj => by
              rw [mb]
              have hne : BitVec.ofNat 10 (966 + j) ≠ BitVec.ofNat 10 (966 + k) := by
                intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
                omega
              simp [beq_false_of_ne hne]
          · rw [mb]; simp
        have hrun : XyzzRun ((List.range (k + 1)).flatMap fun _ =>
              [0x0158#32, 0x015a#32, 0x015c#32, 0x015e#32, 0x0160#32, 0x0162#32])
            ((List.range (k + 1)).flatMap fun i =>
              [ { pc := 0x0158#32
                  memClass :=
                    classifyXyzzMemAccess (some (false, 0x0f1c#32 + BitVec.ofNat 32 (4 * i), 4))
                  status := some .stepped }
              , { pc := 0x015a#32
                  memClass := .exact true (0x0f18#32 + BitVec.ofNat 32 (4 * i)) 4
                  status := some .stepped }
              , mnNsObs 0x015c#32, mnNsObs 0x015e#32, mnNsObs 0x0160#32, mnNsObs 0x0162#32 ])
            f0 csK { fb with pc := if k + 1 = 8 then 0x0164#32 else 0x0158#32 } :=
          xyzzRun_cast ((rk.trans rBd).trans rBr)
            (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                  List.append_nil]
                simp only [blockPcs, copyWBodySteps, List.append_assoc, List.cons_append,
                  List.nil_append])
            (by rw [hObsBd, List.range_succ, List.flatMap_append, List.flatMap_cons,
                  List.flatMap_nil, List.append_nil]
                simp only [fastOpObs, mnNsObs, List.append_assoc, List.cons_append,
                  List.nil_append])
            hSp.symm
        refine ⟨{ fb with pc := if k + 1 = 8 then 0x0164#32 else 0x0158#32 }, hrun, rfl,
          x10b, x11b, x12b, x1b, x2b, x7b, x9b, hRdNext,
          ⟨ffb.1.trans ffk.1, ffb.2.1.trans ffk.2.1, ffb.2.2.1.trans ffk.2.2.1,
           ffb.2.2.2.trans ffk.2.2.2⟩, fun a ha => ?_⟩
        have hne : a ≠ BitVec.ofNat 10 (966 + k) := by
          intro h; subst h; rw [BitVec.toNat_ofNat] at ha; omega
        change fb.mem a = fs.mem a
        rw [mb]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact hprK a (by omega)
    have hcsLen : cs.length = 49 := by omega
    let cLp := cs.take 48
    let cRt := cs[48]'(by omega)
    have hSp : cs = cLp ++ [cRt] := by
      rw [← List.take_append_drop 48 cs, xyzz_drop_split1 cs 48 (by omega),
        List.drop_eq_nil_of_le (by omega), List.append_nil]
    obtain ⟨f8, rLp, pc8, _, _, _, x1_8, x2_8, x7_8, x9_8, hRd8, ff8, hpr8⟩ :=
      hLoop 8 (by decide) (csK := cLp) (by dsimp only [cLp]; rw [List.length_take, hcsLen]; omega)
    simp only [↓reduceIte] at pc8
    have rRt := xyzzRun_jr_eq (r := .x1) (tgt := ra) (clk := cRt) pc8 x1_8 hret hC.2.2.2
    have hfull : XyzzRun copyW8Pcs (copyW8Obs 0x0f18#32 0x0f1c#32) fs (c0 :: cs)
        { f8 with pc := ra } :=
      xyzzRun_cast (rLi.trans (rLp.trans rRt))
        (by simp only [copyW8Pcs, copyWPcs, List.cons_append, List.nil_append])
        (by simp only [copyW8Obs, copyWObs, fastOpObs, mnNsObs, List.cons_append, List.nil_append])
        (by rw [hSp]; rfl)
    exact ⟨{ f8 with pc := ra }, hfull, rfl, x1_8, x2_8, x7_8, x9_8, hRd8,
      ⟨ff8.1.trans ff0.1, ff8.2.1.trans ff0.2.1, ff8.2.2.1.trans ff0.2.2.1,
       ff8.2.2.2.trans ff0.2.2.2⟩, hpr8⟩

/-! ## 4. Outer CIOS Loop & Complete `fe_mac_mod_n` Contract -/

private theorem mn_outer_iter_half1 {fs : XyzzFastState} {aPtr bPtr raSaved : BitVec 32}
    {i : Nat} {m0 : BitVec 10 → BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0a14#32) (hsp : fs.getR .x2 = 0x0f18#32)
    (hx9 : fs.getR .x9 = BitVec.ofNat 32 (8 - i))
    (hm60 : fs.mem 981#10 = aPtr + BitVec.ofNat 32 (4 * i))
    (hm40 : fs.mem 976#10 = bPtr) (hm48 : fs.mem 978#10 = 0xee00bc4f#32)
    (hm44 : fs.mem 977#10 = raSaved) (hi : i < 8)
    (haAl : aPtr.toNat % 4 = 0) (haLo : 0x0f58 ≤ aPtr.toNat) (haHi : aPtr.toNat + 32 ≤ 0x1000)
    (hbAl : bPtr.toNat % 4 = 0) (hbLo : 0x0f58 ≤ bPtr.toNat) (hbHi : bPtr.toNat + 32 ≤ 0x1000)
    (hpres : MemPresOutside 966 982 fs.mem m0)
    (hclks : clks.length = 141) :
    let ai := m0 (BitVec.ofNat 10 (aPtr.toNat / 4 + i))
    let top0 := fs.mem 974#10
    ∃ (fJM2 : XyzzFastState) (c1v top1 ov1 qWord : BitVec 32),
      XyzzRun (blockPcs 0x0a14 mnOutS1Steps ++ [0x0a20#32] ++ mnMac8Pcs ++
          blockPcs 0x0a24 mnOutMidASteps ++ blockPcs 0x0a2e mnOutMidBSteps ++ [0x0a40#32])
        ([ mnLdObs 0x0a14#32 (0x0f18#32 + 60#32), mnLdObs 0x0a16#32 (aPtr + BitVec.ofNat 32 (4 * i))
         , mnNsObs 0x0a18#32, mnStObs 0x0a1a#32 (0x0f18#32 + 60#32)
         , mnLdObs 0x0a1c#32 (0x0f18#32 + 40#32), mnNsObs 0x0a1e#32, mnNsObs 0x0a20#32 ] ++
          mnMac8Obs 0x0f18#32 bPtr ++
          [ mnLdObs 0x0a24#32 (0x0f18#32 + 32#32), mnNsObs 0x0a26#32, mnNsObs 0x0a28#32
          , mnStObs 0x0a2c#32 (0x0f18#32 + 32#32), mnLdObs 0x0a2e#32 0x0f18#32
          , mnLdObs 0x0a30#32 (0x0f18#32 + 48#32), mnNsObs 0x0a32#32, mnNsObs 0x0a36#32
          , mnNsObs 0x0a3a#32, mnNsObs 0x0a3e#32, mnNsObs 0x0a40#32 ]) fs clks fJM2 ∧
      fJM2.pc = 0x09b8#32 ∧ fJM2.getR .x26 = 0x0a44#32 ∧ fJM2.getR .x2 = 0x0f18#32 ∧
      fJM2.getR .x9 = BitVec.ofNat 32 (8 - i) ∧ fJM2.getR .x7 = ov1 ∧
      fJM2.getR .x8 = qWord ∧ fJM2.getR .x10 = 0x0f18#32 ∧ fJM2.getR .x12 = 0x0a8c#32 ∧
      top1 = top0 + c1v ∧ ov1 = (if BitVec.ult top1 c1v then 1#32 else 0#32) ∧
      qWord = fJM2.mem 966#10 * 0xee00bc4f#32 ∧ fJM2.mem 974#10 = top1 ∧
      fJM2.mem 981#10 = aPtr + BitVec.ofNat 32 (4 * (i + 1)) ∧
      xyzzWordsVal (memReadWords fJM2.mem 966 8) + 2 ^ 256 * c1v.toNat =
        xyzzWordsVal (memReadWords fs.mem 966 8) +
          ai.toNat * xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8) ∧
      FifosEq fJM2 fs ∧
      (∀ a : BitVec 10, a.toNat < 966 ∨ (975 ≤ a.toNat ∧ a ≠ 981#10) → fJM2.mem a = fs.mem a) := by
  intro ai top0
  let cS1 := clks.take 6
  let cJM1 := clks[6]'(by omega)
  let cM1 := (clks.drop 7).take 123
  let cMA := (clks.drop 130).take 4
  let cMB := (clks.drop 134).take 6
  let cJM2 := clks[140]'(by omega)
  have hSplit : clks = cS1 ++ [cJM1] ++ cM1 ++ cMA ++ cMB ++ [cJM2] := by
    calc clks = cS1 ++ clks.drop 6 := (List.take_append_drop 6 clks).symm
      _ = cS1 ++ [cJM1] ++ clks.drop 7 := by rw [xyzz_drop_split1 clks 6 (by omega)]; simp [cJM1]
      _ = cS1 ++ [cJM1] ++ cM1 ++ clks.drop 130 := by rw [xyzz_drop_cut clks 7 123]; simp [cM1]
      _ = cS1 ++ [cJM1] ++ cM1 ++ cMA ++ clks.drop 134 := by
          rw [xyzz_drop_cut clks 130 4]; simp [cMA]
      _ = cS1 ++ [cJM1] ++ cM1 ++ cMA ++ cMB ++ clks.drop 140 := by
          rw [xyzz_drop_cut clks 134 6]; simp [cMB]
      _ = _ := by
          rw [xyzz_drop_split1 clks 140 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have hC := modNMac_certs
  have haNat : (aPtr + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat = aPtr.toNat + 4 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hExA := bv32_aligned_extract
    (show (aPtr + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat % 4 = 0 by rw [haNat]; omega)
    (off := 0) (by decide) (by rw [haNat]; omega)
  simp only [BitVec.add_zero] at hExA
  have hEx60 : (0x0f18#32 + 0x3c#32 : BitVec 32).toNat < 0x1000 ∧
      0x0edc ≤ (0x0f18#32 + 0x3c#32 : BitVec 32).toNat ∧
      (0x0f18#32 + 0x3c#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
      (0x0f18#32 + 0x3c#32 : BitVec 32).extractLsb' 2 10 = 981#10 := by decide +kernel
  have hEx40 : (0x0f18#32 + 0x28#32 : BitVec 32).toNat < 0x1000 ∧
      (0x0f18#32 + 0x28#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
      (0x0f18#32 + 0x28#32 : BitVec 32).extractLsb' 2 10 = 976#10 := by decide +kernel
  have hEx32 : (0x0f18#32 + 0x20#32 : BitVec 32).toNat < 0x1000 ∧
      0x0edc ≤ (0x0f18#32 + 0x20#32 : BitVec 32).toNat ∧
      (0x0f18#32 + 0x20#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
      (0x0f18#32 + 0x20#32 : BitVec 32).extractLsb' 2 10 = 974#10 := by decide +kernel
  have hEx48 : (0x0f18#32 + 0x30#32 : BitVec 32).toNat < 0x1000 ∧
      (0x0f18#32 + 0x30#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
      (0x0f18#32 + 0x30#32 : BitVec 32).extractLsb' 2 10 = 978#10 := by decide +kernel
  have hEx0 : (0x0f18#32 : BitVec 32).toNat < 0x1000 ∧
      (0x0f18#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
      (0x0f18#32 : BitVec 32).extractLsb' 2 10 = 966#10 := by decide +kernel
  -- 1. Setup1 + jal mn_mac8 (add a[i] * b)
  have rS1 := xyzzRun_block_anyClks 0x0a14 mnOutS1Steps cS1 fs hpc
    (by simp [cS1, mnOutS1Steps, hclks]) rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
      rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      dsimp only at hm60
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
      simp only [blockReady0, blockReady, mnOutS1Steps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        SReg.toReg, BioRegs.get, BioRegs.set, hsp, hEx60.2.2.2, hm60, BitVec.add_zero]
      exact ⟨⟨hEx60.1, hEx60.2.2.1⟩, ⟨hExA.1, hExA.2.1⟩, trivial,
        ⟨hEx60.2.1, hEx60.1, hEx60.2.2.1⟩, ⟨hEx40.1, hEx40.2.1⟩, trivial, trivial⟩)
  obtain ⟨fS1, hfS1Eq⟩ : ∃ s, execXyzzBlock0 mnOutS1Steps fs = s := ⟨_, rfl⟩
  rw [hfS1Eq] at rS1
  have pcS1 : fS1.pc = 0x0a20#32 := by
    rw [← hfS1Eq]; exact execXyzzBlock0_pc mnOutS1Steps 0x0a14 fs hpc (by decide) (by decide)
  have hObsS1 : blockObs0 0x0a14 mnOutS1Steps fs =
      [ mnLdObs 0x0a14#32 (0x0f18#32 + 60#32), mnLdObs 0x0a16#32 (aPtr + BitVec.ofNat 32 (4 * i))
      , mnNsObs 0x0a18#32, mnStObs 0x0a1a#32 (0x0f18#32 + 60#32)
      , mnLdObs 0x0a1c#32 (0x0f18#32 + 40#32), mnNsObs 0x0a1e#32 ] := by
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at hm60
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    simp only [blockObs0, blockObs, mnOutS1Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, fastOpObs, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg,
      BioRegs.get, BioRegs.set, hsp, hEx60.2.2.2, hm60, BitVec.add_zero, mnLdObs, mnNsObs, mnStObs]
    rfl
  have haNxt : aPtr + BitVec.ofNat 32 (4 * i) + 4#32 = aPtr + BitVec.ofNat 32 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, haNat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      BitVec.toNat_ofNat]; omega
  have hidxA : (aPtr + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat / 4 = aPtr.toNat / 4 + i := by
    rw [haNat]; omega
  have haVal : fs.mem (BitVec.ofNat 10 (aPtr.toNat / 4 + i)) =
      m0 (BitVec.ofNat 10 (aPtr.toNat / 4 + i)) :=
    hpres _ (by rw [BitVec.toNat_ofNat]; omega)
  let ai := m0 (BitVec.ofNat 10 (aPtr.toNat / 4 + i))
  have hfS1 : fS1.getR .x2 = 0x0f18#32 ∧ fS1.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
      fS1.getR .x8 = ai ∧ fS1.getR .x10 = 0x0f18#32 ∧ fS1.getR .x12 = bPtr ∧
      FifosEq fS1 fs ∧
      fS1.mem = fun a => if a == 981#10 then aPtr + BitVec.ofNat 32 (4 * (i + 1)) else fs.mem a :=
        by
    rw [← hfS1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at hm60 hm40 haVal
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp hx9
    simp only [execXyzzBlock0, execXyzzBlock, mnOutS1Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, hsp, hx9, hEx60.2.2.2, hEx40.2.2, hExA.2.2, hidxA,
      Nat.zero_div, Nat.add_zero, hm60, hm40, haVal, haNxt, BitVec.add_zero, BitVec.zero_add,
      show (976#10 == 981#10) = false by decide, Bool.false_eq_true, ↓reduceIte, FifosEq, ai]
    exact ⟨trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩,
      trivial⟩
  clear hfS1Eq
  rcases hfS1 with ⟨x2_S1, x9_S1, x8_S1, x10_S1, x12_S1, ffS1, mS1⟩
  have rJM1 := xyzzRun_step1 0x0a20 4 (.jal .x26 0xffffff98#32) cJM1 fS1 pcS1
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fJM1, hfJM1Eq⟩ : ∃ s, execXyzzOp cJM1 (.jal .x26 0xffffff98#32) 4 fS1 = s := ⟨_, rfl⟩
  rw [hfJM1Eq] at rJM1
  have hfJM1 : fJM1.pc = 0x09b8#32 ∧ fJM1.getR .x26 = 0x0a24#32 ∧ fJM1.getR .x2 = 0x0f18#32 ∧
      fJM1.getR .x9 = BitVec.ofNat 32 (8 - i) ∧ fJM1.getR .x8 = ai ∧ fJM1.getR .x10 = 0x0f18#32 ∧
      fJM1.getR .x12 = bPtr ∧ FifosEq fJM1 fS1 ∧ fJM1.mem = fS1.mem := by
    rw [← hfJM1Eq]
    rcases fS1 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_S1 x9_S1 x8_S1 x10_S1 x12_S1
    dsimp only at pcS1; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      x2_S1, x9_S1, x8_S1, x10_S1, x12_S1, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfJM1Eq
  rcases hfJM1 with ⟨pcJM1, x26_JM1, x2_JM1, x9_JM1, x8_JM1, x10_JM1, x12_JM1, ffJM1, mJM1⟩
  obtain ⟨fM1, c1v, rM1, pcM1, x5_M1, _, x2_M1, _, x9_M1, hMac1, ffM1, hprM1⟩ :=
    xyzz_mn_mac8_spec (fs := fJM1) (clks := cM1) pcJM1 x10_JM1 x12_JM1 x8_JM1 x26_JM1
      hbAl hbHi (Or.inr (by omega)) (validRetPc_of_check mnRetPcs_ok (by simp)) (by simp [cM1,
        hclks])
  -- 2. MidA + MidB + jal mn_mac8 (add q * N)
  have rMA := xyzzRun_block_anyClks 0x0a24 mnOutMidASteps cMA fM1 pcM1
    (by simp [cMA, mnOutMidASteps, hclks]) rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
      have hsp1 := x2_M1.trans x2_JM1
      rcases fM1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp1
      simp only [blockReady0, blockReady, mnOutMidASteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, hsp1]
      exact ⟨⟨hEx32.1, hEx32.2.2.1⟩, trivial, trivial, ⟨hEx32.2.1, hEx32.1, hEx32.2.2.1⟩, trivial⟩)
  obtain ⟨fMA, hfMAEq⟩ : ∃ s, execXyzzBlock0 mnOutMidASteps fM1 = s := ⟨_, rfl⟩
  rw [hfMAEq] at rMA
  have pcMA : fMA.pc = 0x0a2e#32 := by
    rw [← hfMAEq]; exact execXyzzBlock0_pc mnOutMidASteps 0x0a24 fM1 pcM1 (by decide) (by decide)
  have hObsMA : blockObs0 0x0a24 mnOutMidASteps fM1 =
      [ mnLdObs 0x0a24#32 (0x0f18#32 + 32#32), mnNsObs 0x0a26#32, mnNsObs 0x0a28#32
      , mnStObs 0x0a2c#32 (0x0f18#32 + 32#32) ] := by
    have hsp1 := x2_M1.trans x2_JM1
    rcases fM1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp1
    simp only [blockObs0, blockObs, mnOutMidASteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get,
      hsp1, mnLdObs, mnNsObs, mnStObs]
    rfl
  let top0 := fs.mem 974#10
  let top1 := top0 + c1v
  let ov1 : BitVec 32 := if BitVec.ult top1 c1v then 1#32 else 0#32
  have hm974_M1 : fM1.mem 974#10 = top0 := by
    rw [hprM1 974#10 (by decide), mJM1, mS1]; simp [top0]
  have hfMA : fMA.getR .x2 = 0x0f18#32 ∧ fMA.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
      fMA.getR .x7 = ov1 ∧ FifosEq fMA fM1 ∧
      fMA.mem = fun a => if a == 974#10 then top1 else fM1.mem a := by
    rw [← hfMAEq]
    have hsp1 := x2_M1.trans x2_JM1
    have hx9_1 := x9_M1.trans x9_JM1
    rcases fM1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at hm974_M1
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp1 hx9_1 x5_M1
    simp only [execXyzzBlock0, execXyzzBlock, mnOutMidASteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, hsp1, hx9_1, x5_M1, hEx32.2.2.2, hm974_M1,
      BitVec.ult_iff_lt, FifosEq, top1, ov1]
    exact ⟨trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfMAEq
  rcases hfMA with ⟨x2_MA, x9_MA, x7_MA, ffMA, mMA⟩
  have rMB := xyzzRun_block_anyClks 0x0a2e mnOutMidBSteps cMB fMA pcMA
    (by simp [cMB, mnOutMidBSteps, hclks]) rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
      rcases fMA with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_MA
      simp only [blockReady0, blockReady, mnOutMidBSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, x2_MA,
        BitVec.add_zero]
      exact ⟨⟨hEx0.1, hEx0.2.1⟩, ⟨hEx48.1, hEx48.2.1⟩, trivial, trivial, trivial, trivial, trivial⟩)
  obtain ⟨fMB, hfMBEq⟩ : ∃ s, execXyzzBlock0 mnOutMidBSteps fMA = s := ⟨_, rfl⟩
  rw [hfMBEq] at rMB
  have pcMB : fMB.pc = 0x0a40#32 := by
    rw [← hfMBEq]; exact execXyzzBlock0_pc mnOutMidBSteps 0x0a2e fMA pcMA (by decide) (by decide)
  have hObsMB : blockObs0 0x0a2e mnOutMidBSteps fMA =
      [ mnLdObs 0x0a2e#32 0x0f18#32, mnLdObs 0x0a30#32 (0x0f18#32 + 48#32), mnNsObs 0x0a32#32
      , mnNsObs 0x0a36#32, mnNsObs 0x0a3a#32, mnNsObs 0x0a3e#32 ] := by
    rcases fMA with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_MA
    simp only [blockObs0, blockObs, mnOutMidBSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get,
      x2_MA, BitVec.add_zero, mnLdObs, mnNsObs]
    rfl
  have hm978_MA : fMA.mem 978#10 = 0xee00bc4f#32 := by
    rw [mMA]; simp only [show (978#10 == 974#10) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [hprM1 978#10 (by decide), mJM1, mS1]
    simp only [show (978#10 == 981#10) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact hm48
  let qWord := fM1.mem 966#10 * 0xee00bc4f#32
  have hm966_MA : fMA.mem 966#10 = fM1.mem 966#10 := by
    rw [mMA]; simp
  have hfMB : fMB.getR .x2 = 0x0f18#32 ∧ fMB.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
      fMB.getR .x7 = ov1 ∧ fMB.getR .x8 = qWord ∧ fMB.getR .x10 = 0x0f18#32 ∧
      fMB.getR .x12 = 0x0a8c#32 ∧ FifosEq fMB fMA ∧ fMB.mem = fMA.mem := by
    rw [← hfMBEq]
    rcases fMA with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at hm978_MA hm966_MA
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_MA x9_MA x7_MA
    simp only [execXyzzBlock0, execXyzzBlock, mnOutMidBSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_MA, x9_MA, x7_MA, BitVec.add_zero, BitVec.zero_add, hEx0.2.2, hEx48.2.2,
      hm966_MA, hm978_MA, FifosEq, qWord]
    exact ⟨trivial, trivial, trivial, trivial, trivial, by decide +kernel,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfMBEq
  rcases hfMB with ⟨x2_MB, x9_MB, x7_MB, x8_MB, x10_MB, x12_MB, ffMB, mMB⟩
  have rJM2 := xyzzRun_step1 0x0a40 4 (.jal .x26 0xffffff78#32) cJM2 fMB pcMB
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fJM2, hfJM2Eq⟩ : ∃ s, execXyzzOp cJM2 (.jal .x26 0xffffff78#32) 4 fMB = s := ⟨_, rfl⟩
  rw [hfJM2Eq] at rJM2
  have hfJM2 : fJM2.pc = 0x09b8#32 ∧ fJM2.getR .x26 = 0x0a44#32 ∧ fJM2.getR .x2 = 0x0f18#32 ∧
      fJM2.getR .x9 = BitVec.ofNat 32 (8 - i) ∧ fJM2.getR .x7 = ov1 ∧ fJM2.getR .x8 = qWord ∧
      fJM2.getR .x10 = 0x0f18#32 ∧ fJM2.getR .x12 = 0x0a8c#32 ∧
      FifosEq fJM2 fMB ∧ fJM2.mem = fMB.mem := by
    rw [← hfJM2Eq]
    rcases fMB with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_MB x9_MB x7_MB x8_MB x10_MB x12_MB
    dsimp only at pcMB; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      x2_MB, x9_MB, x7_MB, x8_MB, x10_MB, x12_MB, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial, trivial,
      trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfJM2Eq
  rcases hfJM2 with ⟨pcJM2, x26_JM2, x2_JM2, x9_JM2, x7_JM2, x8_JM2, x10_JM2, x12_JM2, ffJM2, mJM2⟩
  have hRun1 : XyzzRun (blockPcs 0x0a14 mnOutS1Steps ++ [0x0a20#32] ++ mnMac8Pcs ++
        blockPcs 0x0a24 mnOutMidASteps ++ blockPcs 0x0a2e mnOutMidBSteps ++ [0x0a40#32])
      ([ mnLdObs 0x0a14#32 (0x0f18#32 + 60#32), mnLdObs 0x0a16#32 (aPtr + BitVec.ofNat 32 (4 * i))
       , mnNsObs 0x0a18#32, mnStObs 0x0a1a#32 (0x0f18#32 + 60#32)
       , mnLdObs 0x0a1c#32 (0x0f18#32 + 40#32), mnNsObs 0x0a1e#32, mnNsObs 0x0a20#32 ] ++
        mnMac8Obs 0x0f18#32 bPtr ++
        [ mnLdObs 0x0a24#32 (0x0f18#32 + 32#32), mnNsObs 0x0a26#32, mnNsObs 0x0a28#32
        , mnStObs 0x0a2c#32 (0x0f18#32 + 32#32), mnLdObs 0x0a2e#32 0x0f18#32
        , mnLdObs 0x0a30#32 (0x0f18#32 + 48#32), mnNsObs 0x0a32#32, mnNsObs 0x0a36#32
        , mnNsObs 0x0a3a#32, mnNsObs 0x0a3e#32, mnNsObs 0x0a40#32 ]) fs clks fJM2 :=
    xyzzRun_cast (((((rS1.trans rJM1).trans rM1).trans rMA).trans rMB).trans rJM2)
      (by simp only [List.append_assoc])
      (by rw [hObsS1, hObsMA, hObsMB]
          simp only [fastOpObs, mnLdObs, mnNsObs, mnStObs, List.append_assoc, List.cons_append,
            List.nil_append])
      hSplit.symm
  have hBMem : memReadWords fJM1.mem (bPtr.toNat / 4) 8 = memReadWords m0 (bPtr.toNat / 4) 8 :=
    memReadWords_congr_mn fun j hj => by
      rw [mJM1, mS1]
      have hne : BitVec.ofNat 10 (bPtr.toNat / 4 + j) ≠ 981#10 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact hpres _ (by rw [BitVec.toNat_ofNat]; omega)
  have hAcc0Mem : memReadWords fJM1.mem 966 8 = memReadWords fs.mem 966 8 :=
    memReadWords_congr_mn fun j hj => by
      rw [mJM1, mS1]
      have hne : BitVec.ofNat 10 (966 + j) ≠ 981#10 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      simp [beq_false_of_ne hne]
  have hAcc1Mem : memReadWords fJM2.mem 966 8 = memReadWords fM1.mem 966 8 :=
    memReadWords_congr_mn fun j hj => by
      rw [mJM2, mMB, mMA]
      have hne : BitVec.ofNat 10 (966 + j) ≠ 974#10 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      simp [beq_false_of_ne hne]
  rw [hAcc0Mem, hBMem, ← hAcc1Mem] at hMac1
  refine ⟨fJM2, c1v, top1, ov1, qWord, hRun1, pcJM2, x26_JM2, x2_JM2, x9_JM2, x7_JM2, x8_JM2,
    x10_JM2, x12_JM2, rfl, rfl,
    by rw [mJM2, mMB, mMA]; simp [qWord], by rw [mJM2, mMB, mMA]; simp,
    by rw [mJM2, mMB, mMA]
       simp only [show (981#10 == 974#10) = false by decide, Bool.false_eq_true, ↓reduceIte]
       rw [hprM1 981#10 (by decide), mJM1, mS1]; simp,
    hMac1,
    ⟨ffJM2.1.trans (ffMB.1.trans (ffMA.1.trans (ffM1.1.trans (ffJM1.1.trans ffS1.1)))),
     ffJM2.2.1.trans (ffMB.2.1.trans (ffMA.2.1.trans (ffM1.2.1.trans (ffJM1.2.1.trans ffS1.2.1)))),
     ffJM2.2.2.1.trans (ffMB.2.2.1.trans (ffMA.2.2.1.trans (ffM1.2.2.1.trans
       (ffJM1.2.2.1.trans ffS1.2.2.1)))),
     ffJM2.2.2.2.trans (ffMB.2.2.2.trans (ffMA.2.2.2.trans (ffM1.2.2.2.trans
       (ffJM1.2.2.2.trans ffS1.2.2.2))))⟩,
    fun a ha => by
      have hne974 : a ≠ 974#10 := by intro h; subst h; rcases ha with h | ⟨h, _⟩ <;> simp at h
      have hne981 : a ≠ 981#10 := by
        rcases ha with h | ⟨_, h⟩
        · intro he; subst he; simp at h
        · exact h
      have hOut : a.toNat < 966 ∨ 974 ≤ a.toNat := by rcases ha with h | ⟨h, _⟩ <;> omega
      rw [mJM2, mMB, mMA]; simp only [beq_false_of_ne hne974, Bool.false_eq_true, ↓reduceIte]
      rw [hprM1 a hOut, mJM1, mS1]; simp [beq_false_of_ne hne981]⟩

private theorem mn_outer_iter {fs : XyzzFastState} {aPtr bPtr raSaved : BitVec 32}
    {i : Nat} {m0 : BitVec 10 → BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0a14#32) (hsp : fs.getR .x2 = 0x0f18#32)
    (hx9 : fs.getR .x9 = BitVec.ofNat 32 (8 - i))
    (hm60 : fs.mem 981#10 = aPtr + BitVec.ofNat 32 (4 * i))
    (hm40 : fs.mem 976#10 = bPtr) (hm48 : fs.mem 978#10 = 0xee00bc4f#32)
    (hm44 : fs.mem 977#10 = raSaved) (_htop : (fs.mem 974#10).toNat ≤ 1) (hi : i < 8)
    (haAl : aPtr.toNat % 4 = 0) (haLo : 0x0f58 ≤ aPtr.toNat) (haHi : aPtr.toNat + 32 ≤ 0x1000)
    (hbAl : bPtr.toNat % 4 = 0) (hbLo : 0x0f58 ≤ bPtr.toNat) (hbHi : bPtr.toNat + 32 ≤ 0x1000)
    (hconstN : fsReadWords fs 675 8 = roConstNWords)
    (hpres : MemPresOutside 966 982 fs.mem m0)
    (hcVal : ∃ (cVal qPrev : Nat), cVal < 2 ^ 256 ∧ qPrev < 2 ^ (32 * i) ∧
      2 ^ (32 * i) * (xyzzWordsVal (memReadWords fs.mem 966 8) + 2 ^ 256 * (fs.mem 974#10).toNat) =
        cVal + xyzzWordsVal (memReadWords m0 (aPtr.toNat / 4) i) *
                 xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8) + qPrev * n256)
    (hbLt : xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8) < n256)
    (hclks : clks.length = 325) :
    ∃ fs' : XyzzFastState,
      XyzzRun mnOutIterPcs (mnOutIterObs 0x0f18#32 aPtr bPtr i) fs clks fs' ∧
      fs'.pc = (if i + 1 = 8 then 0x0a5e#32 else 0x0a14#32) ∧
      fs'.getR .x2 = 0x0f18#32 ∧ fs'.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      fs'.mem 981#10 = aPtr + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.mem 976#10 = bPtr ∧ fs'.mem 978#10 = 0xee00bc4f#32 ∧
      fs'.mem 977#10 = raSaved ∧ fs'.mem 975#10 = fs.mem 975#10 ∧
      (fs'.mem 974#10).toNat ≤ 1 ∧
      (∃ (cVal qNext : Nat), cVal < 2 ^ 256 ∧ qNext < 2 ^ (32 * (i + 1)) ∧
        2 ^ (32 * (i + 1)) * (xyzzWordsVal (memReadWords fs'.mem 966 8) +
            2 ^ 256 * (fs'.mem 974#10).toNat) =
          cVal + xyzzWordsVal (memReadWords m0 (aPtr.toNat / 4) (i + 1)) *
                   xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8) + qNext * n256 ∧
        (∀ c0 q0,
          2 ^ (32 * i) * (xyzzWordsVal (memReadWords fs.mem 966 8) +
              2 ^ 256 * (fs.mem 974#10).toNat) =
            c0 + xyzzWordsVal (memReadWords m0 (aPtr.toNat / 4) i) *
                   xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8) + q0 * n256 →
          2 ^ (32 * (i + 1)) * (xyzzWordsVal (memReadWords fs'.mem 966 8) +
              2 ^ 256 * (fs'.mem 974#10).toNat) =
            c0 + xyzzWordsVal (memReadWords m0 (aPtr.toNat / 4) (i + 1)) *
                   xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8) +
                   (q0 + 2 ^ (32 * i) * ((fs.mem 966#10 +
                     (m0 (BitVec.ofNat 10 (aPtr.toNat / 4 + i))) *
                     m0 (BitVec.ofNat 10 (bPtr.toNat / 4))) * 0xee00bc4f#32).toNat) * n256)) ∧
      FifosEq fs' fs ∧ MemPresOutside 966 982 fs'.mem m0 := by
  let cH1 := clks.take 141
  let cM2 := (clks.drop 141).take 123
  let cPst := (clks.drop 264).take 7
  let cJSh := clks[271]'(by omega)
  let cSh := (clks.drop 272).take 50
  let cTl := (clks.drop 322).take 2
  let cBr := clks[324]'(by omega)
  have hSplit : clks = cH1 ++ cM2 ++ cPst ++ [cJSh] ++ cSh ++ cTl ++ [cBr] := by
    calc clks = cH1 ++ clks.drop 141 := (List.take_append_drop 141 clks).symm
      _ = cH1 ++ cM2 ++ clks.drop 264 := by rw [xyzz_drop_cut clks 141 123]; simp [cM2]
      _ = cH1 ++ cM2 ++ cPst ++ clks.drop 271 := by rw [xyzz_drop_cut clks 264 7]; simp [cPst]
      _ = cH1 ++ cM2 ++ cPst ++ [cJSh] ++ clks.drop 272 := by
          rw [xyzz_drop_split1 clks 271 (by omega)]; simp [cJSh]
      _ = cH1 ++ cM2 ++ cPst ++ [cJSh] ++ cSh ++ clks.drop 322 := by
          rw [xyzz_drop_cut clks 272 50]; simp [cSh]
      _ = cH1 ++ cM2 ++ cPst ++ [cJSh] ++ cSh ++ cTl ++ clks.drop 324 := by
          rw [xyzz_drop_cut clks 322 2]; simp [cTl]
      _ = _ := by
          rw [xyzz_drop_split1 clks 324 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have hC := modNMac_certs
  have hEx32 : (0x0f18#32 + 0x20#32 : BitVec 32).toNat < 0x1000 ∧
      0x0edc ≤ (0x0f18#32 + 0x20#32 : BitVec 32).toNat ∧
      (0x0f18#32 + 0x20#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
      (0x0f18#32 + 0x20#32 : BitVec 32).extractLsb' 2 10 = 974#10 := by decide +kernel
  let ai := m0 (BitVec.ofNat 10 (aPtr.toNat / 4 + i))
  let top0 := fs.mem 974#10
  obtain ⟨fJM2, c1v, top1, ov1, qWord, rH1, pcJM2, x26_JM2, x2_JM2, x9_JM2, x7_JM2, x8_JM2,
      x10_JM2, x12_JM2, htop1Eq, hov1Eq, hqWordDef, hm974_JM2, hm981_JM2, hMac1, ffH1, hprH1⟩ :=
    mn_outer_iter_half1 (clks := cH1) hpc hsp hx9 hm60 hm40 hm48 hm44 hi haAl haLo haHi hbAl
      hbLo hbHi hpres (by dsimp only [cH1]; rw [List.length_take, hclks]; decide)
  obtain ⟨fM2, c2v, rM2, pcM2, x5_M2, _, x2_M2, x7_M2, x9_M2, hMac2, ffM2, hprM2⟩ :=
    xyzz_mn_mac8_spec (fs := fJM2) (clks := cM2) pcJM2 x10_JM2 x12_JM2 x8_JM2 x26_JM2
      (by decide) (by decide) (Or.inl (by decide))
      (validRetPc_of_check mnRetPcs_ok (by simp)) (by simp [cM2, hclks])
  -- 3. Post + jal copy_w8 shift + Tail + bne
  have rPst := xyzzRun_block_anyClks 0x0a44 mnOutPostSteps cPst fM2 pcM2
    (by simp [cPst, mnOutPostSteps, hclks]) rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
      have hsp2 := x2_M2.trans x2_JM2
      rcases fM2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp2
      simp only [blockReady0, blockReady, mnOutPostSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, hsp2]
      exact ⟨⟨hEx32.1, hEx32.2.2.1⟩, trivial, trivial, trivial,
        ⟨hEx32.2.1, hEx32.1, hEx32.2.2.1⟩, trivial, trivial, trivial⟩)
  obtain ⟨fPst, hfPstEq⟩ : ∃ s, execXyzzBlock0 mnOutPostSteps fM2 = s := ⟨_, rfl⟩
  rw [hfPstEq] at rPst
  have pcPst : fPst.pc = 0x0a54#32 := by
    rw [← hfPstEq]; exact execXyzzBlock0_pc mnOutPostSteps 0x0a44 fM2 pcM2 (by decide) (by decide)
  have hObsPst : blockObs0 0x0a44 mnOutPostSteps fM2 =
      [ mnLdObs 0x0a44#32 (0x0f18#32 + 32#32), mnNsObs 0x0a46#32, mnNsObs 0x0a48#32
      , mnNsObs 0x0a4c#32, mnStObs 0x0a4e#32 (0x0f18#32 + 32#32), mnNsObs 0x0a50#32
      , mnNsObs 0x0a52#32 ] := by
    have hsp2 := x2_M2.trans x2_JM2
    rcases fM2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp2
    simp only [blockObs0, blockObs, mnOutPostSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get,
      hsp2, mnLdObs, mnNsObs, mnStObs]
    rfl
  have hm974_M2 : fM2.mem 974#10 = top1 := by
    rw [hprM2 974#10 (by decide), hm974_JM2]
  let top2 := top1 + c2v
  let ov2 : BitVec 32 := if BitVec.ult top2 c2v then 1#32 else 0#32
  let t2v := ov1 + ov2
  have hfPst : fPst.getR .x2 = 0x0f18#32 ∧ fPst.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
      fPst.getR .x7 = t2v ∧ fPst.getR .x10 = 0x0f18#32 ∧ fPst.getR .x11 = 0x0f1c#32 ∧
      FifosEq fPst fM2 ∧
      fPst.mem = fun a => if a == 974#10 then top2 else fM2.mem a := by
    rw [← hfPstEq]
    have hsp2 := x2_M2.trans x2_JM2
    have hx9_2 := x9_M2.trans x9_JM2
    have hx7_2 := x7_M2.trans x7_JM2
    rcases fM2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at hm974_M2
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp2 hx9_2 hx7_2 x5_M2
    simp only [execXyzzBlock0, execXyzzBlock, mnOutPostSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, hsp2, hx9_2, hx7_2, x5_M2, hEx32.2.2.2, hm974_M2,
      BitVec.zero_add, BitVec.ult_iff_lt, FifosEq, top2, ov2, t2v]
    exact ⟨trivial, trivial, trivial, trivial, by decide +kernel, ⟨trivial, trivial, trivial,
      trivial⟩,
      trivial⟩
  clear hfPstEq
  rcases hfPst with ⟨x2_P, x9_P, x7_P, x10_P, x11_P, ffP, mP⟩
  have rJSh := xyzzRun_step1 0x0a54 4 (.jal .x1 0xfffff702#32) cJSh fPst pcPst
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fJSh, hfJShEq⟩ : ∃ s, execXyzzOp cJSh (.jal .x1 0xfffff702#32) 4 fPst = s := ⟨_, rfl⟩
  rw [hfJShEq] at rJSh
  have hfJSh : fJSh.pc = 0x0156#32 ∧ fJSh.getR .x1 = 0x0a58#32 ∧ fJSh.getR .x2 = 0x0f18#32 ∧
      fJSh.getR .x9 = BitVec.ofNat 32 (8 - i) ∧ fJSh.getR .x7 = t2v ∧
      fJSh.getR .x10 = 0x0f18#32 ∧ fJSh.getR .x11 = 0x0f1c#32 ∧
      FifosEq fJSh fPst ∧ fJSh.mem = fPst.mem := by
    rw [← hfJShEq]
    rcases fPst with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_P x9_P x7_P x10_P x11_P
    dsimp only at pcPst; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_P, x9_P, x7_P, x10_P, x11_P, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfJShEq
  rcases hfJSh with ⟨pcJSh, x1_JSh, x2_JSh, x9_JSh, x7_JSh, x10_JSh, x11_JSh, ffJSh, mJSh⟩
  obtain ⟨fSh, rSh, pcSh, _, x2_Sh, x7_Sh, x9_Sh, hShRd, ffSh, hprSh⟩ :=
    xyzz_copy_w8_shift_spec (fs := fJSh) (clks := cSh) pcJSh x10_JSh x11_JSh x1_JSh
      (validRetPc_of_check mnRetPcs_ok (by simp)) (by simp [cSh, hclks])
  have rTl := xyzzRun_block_anyClks 0x0a58 mnOutTailSteps cTl fSh pcSh
    (by simp [cTl, mnOutTailSteps, hclks]) rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
      have hsp3 := x2_Sh.trans x2_JSh
      rcases fSh with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp3
      simp only [blockReady0, blockReady, mnOutTailSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, hsp3]
      exact ⟨⟨hEx32.2.1, hEx32.1, hEx32.2.2.1⟩, trivial, trivial⟩)
  obtain ⟨fTl, hfTlEq⟩ : ∃ s, execXyzzBlock0 mnOutTailSteps fSh = s := ⟨_, rfl⟩
  rw [hfTlEq] at rTl
  have pcTl : fTl.pc = 0x0a5c#32 := by
    rw [← hfTlEq]; exact execXyzzBlock0_pc mnOutTailSteps 0x0a58 fSh pcSh (by decide) (by decide)
  have hObsTl : blockObs0 0x0a58 mnOutTailSteps fSh =
      [mnStObs 0x0a58#32 (0x0f18#32 + 32#32), mnNsObs 0x0a5a#32] := by
    have hsp3 := x2_Sh.trans x2_JSh
    rcases fSh with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp3
    simp only [blockObs0, blockObs, mnOutTailSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get,
      hsp3, mnStObs, mnNsObs]
  have hdec9 : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
    rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hfTl : fTl.getR .x2 = 0x0f18#32 ∧ fTl.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      FifosEq fTl fSh ∧
      fTl.mem = fun a => if a == 974#10 then t2v else fSh.mem a := by
    rw [← hfTlEq]
    have hsp3 := x2_Sh.trans x2_JSh
    have hx7_3 := x7_Sh.trans x7_JSh
    have hx9_3 := x9_Sh.trans x9_JSh
    rcases fSh with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp3 hx7_3 hx9_3
    simp only [execXyzzBlock0, execXyzzBlock, mnOutTailSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, hsp3, hx7_3, hx9_3, hEx32.2.2.2, hdec9, FifosEq]
    exact ⟨trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfTlEq
  rcases hfTl with ⟨x2_Tl, x9_Tl, ffTl, mTl⟩
  have rBr := xyzzRun_step1 0x0a5c 2 (.bne .x9 .x0 0xffffffb8#32) cBr fTl pcTl
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have hBrEq : execXyzzOp cBr (.bne .x9 .x0 0xffffffb8#32) 2 fTl =
      { fTl with pc := if i + 1 = 8 then 0x0a5e#32 else 0x0a14#32 } := by
    have hx9' : fTl.regs.X9 = BitVec.ofNat 32 (8 - (i + 1)) := x9_Tl
    simp only [execXyzzOp, pcTl, hx9', XyzzFastState.getR, SReg.toReg, BioRegs.get]
    by_cases h8 : i + 1 = 8
    · simp [h8]
    · have hne : BitVec.ofNat 32 (7 - i) ≠ 0#32 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      simp [h8, hne]
  rw [hBrEq] at rBr
  have hfull : XyzzRun mnOutIterPcs (mnOutIterObs 0x0f18#32 aPtr bPtr i) fs clks
      { fTl with pc := if i + 1 = 8 then 0x0a5e#32 else 0x0a14#32 } :=
    xyzzRun_cast ((((((rH1.trans rM2).trans rPst).trans rJSh).trans rSh).trans rTl).trans rBr)
      (by simp only [mnOutIterPcs, List.append_assoc])
      (by rw [hObsPst, hObsTl]
          have h0f1c : (0x0f18#32 + 4#32 : BitVec 32) = 0x0f1c#32 := by decide
          simp only [mnOutIterObs, h0f1c, fastOpObs, mnLdObs, mnNsObs, mnStObs,
            List.append_assoc, List.cons_append, List.nil_append])
      hSplit.symm
  -- Exact CIOS arithmetic step!
  have hNMem : memReadWords fJM2.mem ((0x0a8c#32 : BitVec 32).toNat / 4) 8 = roConstNWords := by
    have h675 : (0x0a8c#32 : BitVec 32).toNat / 4 = 675 := by decide
    rw [h675, ← hconstN, ← memReadWords_eq_fsReadWords]
    exact memReadWords_congr_mn fun j hj => hprH1 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega))
  rw [hNMem, roConst_values_cert.2.1] at hMac2
  have hOv1 : top1.toNat + 2 ^ 32 * ov1.toNat = top0.toNat + c1v.toNat := by
    rw [hov1Eq, htop1Eq]; exact bv32_carry_nat top0 c1v
  have hOv2 : top2.toNat + 2 ^ 32 * ov2.toNat = top1.toNat + c2v.toNat := bv32_carry_nat top1 c2v
  have hOvB : ov1.toNat ≤ 1 ∧ ov2.toNat ≤ 1 := by
    constructor
    · rw [hov1Eq]; split <;> decide
    · dsimp only [ov2]; split <;> decide
  have ht2Nat : t2v.toNat = ov1.toNat + ov2.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hAcc2Split : xyzzWordsVal (memReadWords fM2.mem 966 8) =
      (fM2.mem 966#10).toNat + 2 ^ 32 * xyzzWordsVal (memReadWords fM2.mem 967 7) := rfl
  have hZeroLo : (fM2.mem 966#10).toNat = 0 := by
    have hmod : (xyzzWordsVal (memReadWords fM2.mem 966 8) + 2 ^ 256 * c2v.toNat) % 2 ^ 32 =
        (fM2.mem 966#10).toNat := by
      rw [hAcc2Split, Nat.add_assoc, show 2 ^ 256 * c2v.toNat = 2 ^ 32 * (2 ^ 224 * c2v.toNat) by
        rw [← Nat.mul_assoc], ← Nat.mul_add, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (fM2.mem 966#10).isLt]
    have hmod1 : xyzzWordsVal (memReadWords fJM2.mem 966 8) % 2 ^ 32 = (fJM2.mem 966#10).toNat := by
      have hsp : xyzzWordsVal (memReadWords fJM2.mem 966 8) =
          (fJM2.mem 966#10).toNat + 2 ^ 32 * xyzzWordsVal (memReadWords fJM2.mem 967 7) := rfl
      rw [hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (fJM2.mem 966#10).isLt]
    have hqNat : qWord.toNat =
        ((fJM2.mem 966#10).toNat * (0xee00bc4f#32 : BitVec 32).toNat) % 2 ^ 32 := by
      rw [hqWordDef]; exact BitVec.toNat_mul _ _
    have hmul : (qWord.toNat * n256) % 2 ^ 32 =
        ((fJM2.mem 966#10).toNat * ((0xee00bc4f#32 : BitVec 32).toNat * n256)) % 2 ^ 32 := by
      rw [hqNat, Nat.mod_mul_mod, Nat.mul_assoc]
    rw [← hmod, hMac2, Nat.add_mod, hmod1, hmul, Nat.add_mod_mod,
      show (fJM2.mem 966#10).toNat + (fJM2.mem 966#10).toNat *
        ((0xee00bc4f#32 : BitVec 32).toNat * n256) =
        (fJM2.mem 966#10).toNat * (1 + n256 * (0xee00bc4f#32 : BitVec 32).toNat) by grind,
      Nat.mul_mod, n256_mont_inv32, Nat.mul_zero, Nat.zero_mod]
  have hShEq : memReadWords fTl.mem 966 8 = memReadWords fM2.mem 967 7 ++ [top2] := by
    have h1 : memReadWords fTl.mem 966 8 = memReadWords fSh.mem 966 8 :=
      memReadWords_congr_mn fun j hj => by
        rw [mTl]
        have hne : BitVec.ofNat 10 (966 + j) ≠ 974#10 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        simp [beq_false_of_ne hne]
    rw [h1, hShRd, mJSh]
    have hApp : memReadWords fPst.mem 967 8 = memReadWords fPst.mem 967 7 ++ [fPst.mem 974#10] := by
      simp [memReadWords]
    rw [hApp, mP]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact congrArg (· ++ [top2]) (memReadWords_congr_mn fun j hj => by
      have hne : BitVec.ofNat 10 (967 + j) ≠ 974#10 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      simp [beq_false_of_ne hne])
  have hShiftEq : 2 ^ 32 * (xyzzWordsVal (memReadWords fTl.mem 966 8) + 2 ^ 256 * t2v.toNat) =
      (xyzzWordsVal (memReadWords fs.mem 966 8) + 2 ^ 256 * top0.toNat) +
        ai.toNat * xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8) + qWord.toNat * n256 := by
    rw [hShEq, xyzzWordsVal_append, memReadWords_length]
    simp only [xyzzWordsVal, Nat.mul_zero, Nat.add_zero]
    rw [hAcc2Split, hZeroLo, Nat.zero_add] at hMac2
    have h256 : 2 ^ 256 = 2 ^ 32 * 2 ^ (32 * 7) := by decide
    have h288 : 2 ^ 32 * 2 ^ 256 = 2 ^ 256 * 2 ^ 32 := by decide
    have h224 : 2 ^ 32 * (2 ^ (32 * 7) * top2.toNat) = 2 ^ 256 * top2.toNat := by
      rw [← Nat.mul_assoc, ← h256]
    calc 2 ^ 32 * (xyzzWordsVal (memReadWords fM2.mem 967 7) + 2 ^ (32 * 7) * top2.toNat +
            2 ^ 256 * t2v.toNat)
        = 2 ^ 32 * xyzzWordsVal (memReadWords fM2.mem 967 7) + 2 ^ 256 * top2.toNat +
            2 ^ 256 * (2 ^ 32 * (ov1.toNat + ov2.toNat)) := by
              rw [Nat.mul_add, Nat.mul_add, h224, ht2Nat, ← Nat.mul_assoc, h288, Nat.mul_assoc]
      _ = 2 ^ 32 * xyzzWordsVal (memReadWords fM2.mem 967 7) +
            2 ^ 256 * (top0.toNat + c1v.toNat + c2v.toNat) := by
              have htopSum : top2.toNat + 2 ^ 32 * (ov1.toNat + ov2.toNat) =
                  top0.toNat + c1v.toNat + c2v.toNat := by omega
              rw [Nat.add_assoc, ← Nat.mul_add, htopSum]
      _ = _ := by
          dsimp only [ai]
          rw [Nat.mul_add, Nat.mul_add]
          omega
  have hQWordEq : qWord =
      (fs.mem 966#10 + ai * m0 (BitVec.ofNat 10 (bPtr.toNat / 4))) * 0xee00bc4f#32 := by
    have h0 : (fJM2.mem 966#10).toNat =
        (fs.mem 966#10 + ai * m0 (BitVec.ofNat 10 (bPtr.toNat / 4))).toNat := by
      have hL : xyzzWordsVal (memReadWords fJM2.mem 966 8) % 2 ^ 32 = (fJM2.mem 966#10).toNat := by
        have hsp : xyzzWordsVal (memReadWords fJM2.mem 966 8) =
            (fJM2.mem 966#10).toNat + 2 ^ 32 * xyzzWordsVal (memReadWords fJM2.mem 967 7) := rfl
        rw [hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (fJM2.mem 966#10).isLt]
      have hR1 : xyzzWordsVal (memReadWords fs.mem 966 8) % 2 ^ 32 = (fs.mem 966#10).toNat := by
        have hsp : xyzzWordsVal (memReadWords fs.mem 966 8) =
            (fs.mem 966#10).toNat + 2 ^ 32 * xyzzWordsVal (memReadWords fs.mem 967 7) := rfl
        rw [hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (fs.mem 966#10).isLt]
      have hR2 : xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8) % 2 ^ 32 =
          (m0 (BitVec.ofNat 10 (bPtr.toNat / 4))).toNat := by
        have hsp : xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8) =
            (m0 (BitVec.ofNat 10 (bPtr.toNat / 4))).toNat +
              2 ^ 32 * xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4 + 1) 7) := rfl
        rw [hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (m0 _).isLt]
      have hM := congrArg (· % 2 ^ 32) hMac1
      have hM1 : (xyzzWordsVal (memReadWords fJM2.mem 966 8) + 2 ^ 256 * c1v.toNat) % 2 ^ 32 =
          (fJM2.mem 966#10).toNat := by
        rw [show 2 ^ 256 * c1v.toNat = 2 ^ 32 * (2 ^ 224 * c1v.toNat) by rw [← Nat.mul_assoc],
          Nat.add_mul_mod_self_left, hL]
      have hM2 : (xyzzWordsVal (memReadWords fs.mem 966 8) +
            ai.toNat * xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8)) % 2 ^ 32 =
          (fs.mem 966#10 + ai * m0 (BitVec.ofNat 10 (bPtr.toNat / 4))).toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, Nat.add_mod,
          Nat.add_mod (fs.mem 966#10).toNat, Nat.mod_mod, hR1, Nat.mul_mod ai.toNat, hR2,
          Nat.mod_eq_of_lt ai.isLt, Nat.mod_eq_of_lt (fs.mem 966#10).isLt]
      rw [← hM1, hM, hM2]
    rw [hqWordDef, BitVec.eq_of_toNat_eq h0]
  have hStepInv : ∀ c0 q0,
      2 ^ (32 * i) * (xyzzWordsVal (memReadWords fs.mem 966 8) + 2 ^ 256 * top0.toNat) =
        c0 + xyzzWordsVal (memReadWords m0 (aPtr.toNat / 4) i) *
               xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8) + q0 * n256 →
      2 ^ (32 * (i + 1)) * (xyzzWordsVal (memReadWords fTl.mem 966 8) + 2 ^ 256 * t2v.toNat) =
        c0 + xyzzWordsVal (memReadWords m0 (aPtr.toNat / 4) (i + 1)) *
               xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8) +
               (q0 + 2 ^ (32 * i) * qWord.toNat) * n256 := by
    intro c0 q0 h0
    have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by
      rw [show 32 * (i + 1) = 32 * i + 32 by omega, Nat.pow_add]
    rw [hpow, Nat.mul_assoc, hShiftEq, Nat.mul_add, Nat.mul_add, h0,
      memReadWords_succ_mn m0 (aPtr.toNat / 4) i]
    dsimp only [ai]
    grind
  rcases hcVal with ⟨cVal, qPrev, hcLt, hqPrevLt, hEq0⟩
  have hEq1 := hStepInv cVal qPrev hEq0
  have hqNextLt : qPrev + 2 ^ (32 * i) * qWord.toNat < 2 ^ (32 * (i + 1)) := by
    have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by
      rw [show 32 * (i + 1) = 32 * i + 32 by omega, Nat.pow_add]
    have hqW := qWord.isLt
    have hm : 2 ^ (32 * i) * (qWord.toNat + 1) ≤ 2 ^ (32 * i) * 2 ^ 32 :=
      Nat.mul_le_mul_left _ hqW
    rw [Nat.mul_succ] at hm
    omega
  have ht2Le1 : t2v.toNat ≤ 1 := by
    have haLt : xyzzWordsVal (memReadWords m0 (aPtr.toNat / 4) (i + 1)) < 2 ^ (32 * (i + 1)) := by
      have := xyzzWordsVal_lt (memReadWords m0 (aPtr.toNat / 4) (i + 1))
      rwa [memReadWords_length] at this
    have hB1 : xyzzWordsVal (memReadWords m0 (aPtr.toNat / 4) (i + 1)) *
        xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8) < 2 ^ (32 * (i + 1)) * n256 := by
      have h1 := Nat.mul_le_mul (Nat.le_of_lt haLt) (Nat.le_of_lt hbLt)
      have h2 : xyzzWordsVal (memReadWords m0 (aPtr.toNat / 4) (i + 1)) *
          xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8) ≤
          (2 ^ (32 * (i + 1)) - 1) * (n256 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hpos1 : 1 ≤ 2 ^ (32 * (i + 1)) := Nat.one_le_pow _ _ (by decide)
      have hpos2 : 1 ≤ n256 := by decide
      have hlt' : (2 ^ (32 * (i + 1)) - 1) * (n256 - 1) < 2 ^ (32 * (i + 1)) * n256 := by
        have := Nat.mul_le_mul_left (2 ^ (32 * (i + 1)) - 1) (show n256 - 1 ≤ n256 by omega)
        have hsub : (2 ^ (32 * (i + 1)) - 1) * n256 + n256 = 2 ^ (32 * (i + 1)) * n256 := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos1]
        omega
      omega
    have hB2 : (qPrev + 2 ^ (32 * i) * qWord.toNat) * n256 < 2 ^ (32 * (i + 1)) * n256 :=
      Nat.mul_lt_mul_of_pos_right hqNextLt (by decide)
    have h256le : 2 ^ 256 ≤ 2 ^ (32 * (i + 1)) * 2 ^ 224 := by
      have : 256 ≤ 32 * (i + 1) + 224 := by omega
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) this
    have h2n : 2 ^ 224 + 2 * n256 < 2 * 2 ^ 256 := by decide
    have hTot : 2 ^ (32 * (i + 1)) * (2 ^ 256 * t2v.toNat) <
        2 ^ (32 * (i + 1)) * (2 ^ 224 + 2 * n256) := by
      have hlt : cVal + xyzzWordsVal (memReadWords m0 (aPtr.toNat / 4) (i + 1)) *
          xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8) +
          (qPrev + 2 ^ (32 * i) * qWord.toNat) * n256 <
          2 ^ (32 * (i + 1)) * (2 ^ 224 + 2 * n256) := by
        rw [Nat.mul_add, Nat.mul_left_comm (2 ^ (32 * (i + 1))) 2 n256]
        omega
      have hle : 2 ^ (32 * (i + 1)) * (2 ^ 256 * t2v.toNat) ≤
          2 ^ (32 * (i + 1)) * (xyzzWordsVal (memReadWords fTl.mem 966 8) + 2 ^ 256 * t2v.toNat) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      rw [hEq1] at hle
      omega
    have hDiv : 2 ^ 256 * t2v.toNat < 2 ^ 224 + 2 * n256 :=
      Nat.lt_of_mul_lt_mul_left hTot
    omega
  -- Frame outside [966, 982) and preserved spill slots
  have hPres : MemPresOutside 966 982 fTl.mem m0 := by
    intro a ha
    have hne974 : a ≠ 974#10 := by intro h; subst h; simp at ha
    have hne981 : a ≠ 981#10 := by intro h; subst h; simp at ha
    rw [mTl]; simp only [beq_false_of_ne hne974, Bool.false_eq_true, ↓reduceIte]
    rw [hprSh a (by omega), mJSh, mP]
    simp only [beq_false_of_ne hne974, Bool.false_eq_true, ↓reduceIte]
    rw [hprM2 a (by omega)]
    have hH1a : a.toNat < 966 ∨ (975 ≤ a.toNat ∧ a ≠ 981#10) := by
      rcases ha with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by omega, hne981⟩
    rw [hprH1 a hH1a]; exact hpres a ha
  have hSpill : ∀ idx : BitVec 10, idx = 975#10 ∨ idx = 976#10 ∨ idx = 977#10 ∨ idx = 978#10 →
      fTl.mem idx = fs.mem idx := by
    intro idx hidx
    have hlo : 974 ≤ idx.toNat := by rcases hidx with rfl | rfl | rfl | rfl <;> decide
    have hne974 : idx ≠ 974#10 := by rcases hidx with rfl | rfl | rfl | rfl <;> decide
    have hne981 : idx ≠ 981#10 := by rcases hidx with rfl | rfl | rfl | rfl <;> decide
    rw [mTl]; simp only [beq_false_of_ne hne974, Bool.false_eq_true, ↓reduceIte]
    rw [hprSh idx (Or.inr hlo), mJSh, mP]
    simp only [beq_false_of_ne hne974, Bool.false_eq_true, ↓reduceIte]
    rw [hprM2 idx (Or.inr hlo)]
    exact hprH1 idx (Or.inr ⟨by rcases hidx with rfl | rfl | rfl | rfl <;> decide, hne981⟩)
  have hm981' : fTl.mem 981#10 = aPtr + BitVec.ofNat 32 (4 * (i + 1)) := by
    rw [mTl]; simp only [show (981#10 == 974#10) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [hprSh 981#10 (by decide), mJSh, mP]
    simp only [show (981#10 == 974#10) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [hprM2 981#10 (by decide), hm981_JM2]
  have hm974' : fTl.mem 974#10 = t2v := by rw [mTl]; simp
  refine ⟨{ fTl with pc := if i + 1 = 8 then 0x0a5e#32 else 0x0a14#32 }, hfull, rfl, x2_Tl, x9_Tl,
    hm981', (hSpill 976#10 (by simp)).trans hm40, (hSpill 978#10 (by simp)).trans hm48,
    (hSpill 977#10 (by simp)).trans hm44, hSpill 975#10 (by simp),
    by change (fTl.mem 974#10).toNat ≤ 1; rw [hm974']; exact ht2Le1,
    ⟨cVal, qPrev + 2 ^ (32 * i) * qWord.toNat, hcLt, hqNextLt,
      by change 2 ^ (32 * (i + 1)) * (xyzzWordsVal (memReadWords fTl.mem 966 8) +
            2 ^ 256 * (fTl.mem 974#10).toNat) = _; rw [hm974']; exact hEq1,
      fun c0 q0 h0 => by
        change 2 ^ (32 * (i + 1)) * (xyzzWordsVal (memReadWords fTl.mem 966 8) +
            2 ^ 256 * (fTl.mem 974#10).toNat) = _
        rw [hm974', ← hQWordEq]; exact hStepInv c0 q0 h0⟩,
    ⟨ffTl.1.trans (ffSh.1.trans (ffJSh.1.trans (ffP.1.trans (ffM2.1.trans ffH1.1)))),
     ffTl.2.1.trans (ffSh.2.1.trans (ffJSh.2.1.trans (ffP.2.1.trans (ffM2.2.1.trans ffH1.2.1)))),
     ffTl.2.2.1.trans (ffSh.2.2.1.trans (ffJSh.2.2.1.trans (ffP.2.2.1.trans
       (ffM2.2.2.1.trans ffH1.2.2.1)))),
     ffTl.2.2.2.trans (ffSh.2.2.2.trans (ffJSh.2.2.2.trans (ffP.2.2.2.trans
       (ffM2.2.2.2.trans ffH1.2.2.2))))⟩,
    hPres⟩

private theorem mn_outer_loop {aPtr bPtr raSaved : BitVec 32} {m0 : BitVec 10 → BitVec 32}
    (haAl : aPtr.toNat % 4 = 0) (haLo : 0x0f58 ≤ aPtr.toNat) (haHi : aPtr.toNat + 32 ≤ 0x1000)
    (hbAl : bPtr.toNat % 4 = 0) (hbLo : 0x0f58 ≤ bPtr.toNat) (hbHi : bPtr.toNat + 32 ≤ 0x1000)
    (hbLt : xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8) < n256) :
    ∀ k : Nat, k ≤ 8 →
    ∀ {fs : XyzzFastState} {cVal : Nat} {clks : List (BitVec 30)},
      fs.pc = 0x0a14#32 → fs.getR .x2 = 0x0f18#32 → fs.getR .x9 = 8#32 →
      fs.mem 981#10 = aPtr → fs.mem 976#10 = bPtr → fs.mem 978#10 = 0xee00bc4f#32 →
      fs.mem 977#10 = raSaved → fs.mem 974#10 = 0#32 →
      xyzzWordsVal (memReadWords fs.mem 966 8) = cVal → cVal < 2 ^ 256 →
      fsReadWords fs 675 8 = roConstNWords →
      MemPresOutside 966 982 fs.mem m0 →
      clks.length = 325 * k →
      ∃ (fs' : XyzzFastState) (qVal : Nat),
        XyzzRun ((List.range k).flatMap fun _ => mnOutIterPcs)
          ((List.range k).flatMap (mnOutIterObs 0x0f18#32 aPtr bPtr)) fs clks fs' ∧
        fs'.pc = (if k = 8 then 0x0a5e#32 else 0x0a14#32) ∧
        fs'.getR .x2 = 0x0f18#32 ∧ fs'.getR .x9 = BitVec.ofNat 32 (8 - k) ∧
        fs'.mem 981#10 = aPtr + BitVec.ofNat 32 (4 * k) ∧
        fs'.mem 976#10 = bPtr ∧ fs'.mem 978#10 = 0xee00bc4f#32 ∧
        fs'.mem 977#10 = raSaved ∧ fs'.mem 975#10 = fs.mem 975#10 ∧
        (fs'.mem 974#10).toNat ≤ 1 ∧ qVal < 2 ^ (32 * k) ∧
        2 ^ (32 * k) * (xyzzWordsVal (memReadWords fs'.mem 966 8) +
            2 ^ 256 * (fs'.mem 974#10).toNat) =
          cVal + xyzzWordsVal (memReadWords m0 (aPtr.toNat / 4) k) *
                   xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8) + qVal * n256 ∧
        FifosEq fs' fs ∧ MemPresOutside 966 982 fs'.mem m0 := by
  intro k hk
  induction k with
  | zero =>
    intro fs cVal clks hpc hsp hx9 hm60 hm40 hm48 hm44 hm32 hAcc hcLt _ hpres hclks
    cases clks with
    | cons _ _ => simp at hclks
    | nil =>
      refine ⟨fs, 0, XyzzRun.refl fs, by simpa using hpc, hsp, hx9, by simpa using hm60, hm40,
        hm48, hm44, rfl, by rw [hm32]; decide, by decide,
        by rw [hAcc, hm32]; simp [memReadWords, xyzzWordsVal],
        ⟨rfl, rfl, rfl, rfl⟩, hpres⟩
  | succ k ih =>
    intro fs cVal clks hpc hsp hx9 hm60 hm40 hm48 hm44 hm32 hAcc hcLt hconstN hpres hclks
    let c0 := clks.take (325 * k)
    let c1 := clks.drop (325 * k)
    have hSplit : clks = c0 ++ c1 := (List.take_append_drop (325 * k) clks).symm
    obtain ⟨f1, q1, r0, pc1, sp1, x9_1, hm60_1, hm40_1, hm48_1, hm44_1, hm36_1, ht1, hq1Lt,
      hEq1, ff1, hpr1⟩ :=
      ih (by omega) (clks := c0) hpc hsp hx9 hm60 hm40 hm48 hm44 hm32 hAcc hcLt hconstN hpres
        (by dsimp only [c0]; rw [List.length_take, hclks]; omega)
    have hk8 : k ≠ 8 := by omega
    simp only [hk8, ↓reduceIte] at pc1
    have hconstN1 : fsReadWords f1 675 8 = roConstNWords := by
      rw [← hconstN, ← memReadWords_eq_fsReadWords, ← memReadWords_eq_fsReadWords]
      exact memReadWords_congr_mn fun j hj => by
        rw [hpr1 _ (by rw [BitVec.toNat_ofNat]; omega), hpres _ (by rw [BitVec.toNat_ofNat]; omega)]
    obtain ⟨f2, r1, pc2, sp2, x9_2, hm60_2, hm40_2, hm48_2, hm44_2, hm36_2, ht2,
      ⟨_, _, _, _, _, hAdv⟩, ff2, hpr2⟩ :=
      mn_outer_iter (fs := f1) (i := k) (m0 := m0) (clks := c1) pc1 sp1 x9_1 hm60_1 hm40_1
        hm48_1 hm44_1 ht1 (by omega) haAl haLo haHi hbAl hbLo hbHi hconstN1 hpr1
        ⟨cVal, q1, hcLt, hq1Lt, hEq1⟩ hbLt
        (by dsimp only [c1]; rw [List.length_drop, hclks]; omega)
    have hfull : XyzzRun ((List.range (k + 1)).flatMap fun _ => mnOutIterPcs)
        ((List.range (k + 1)).flatMap (mnOutIterObs 0x0f18#32 aPtr bPtr)) fs clks f2 :=
      xyzzRun_cast (r0.trans r1)
        (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil])
        (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil])
        hSplit.symm
    let qw := (f1.mem 966#10 + m0 (BitVec.ofNat 10 (aPtr.toNat / 4 + k)) *
        m0 (BitVec.ofNat 10 (bPtr.toNat / 4))) * 0xee00bc4f#32
    have hq2Lt : q1 + 2 ^ (32 * k) * qw.toNat < 2 ^ (32 * (k + 1)) := by
      have hpow : 2 ^ (32 * (k + 1)) = 2 ^ (32 * k) * 2 ^ 32 := by
        rw [show 32 * (k + 1) = 32 * k + 32 by omega, Nat.pow_add]
      have hm := Nat.mul_le_mul_left (2 ^ (32 * k)) qw.isLt
      rw [Nat.mul_succ] at hm
      omega
    exact ⟨f2, q1 + 2 ^ (32 * k) * qw.toNat, hfull, pc2, sp2, x9_2, hm60_2, hm40_2, hm48_2,
      hm44_2, hm36_2.trans hm36_1, ht2, hq2Lt, hAdv cVal q1 hEq1,
      ⟨ff2.1.trans ff1.1, ff2.2.1.trans ff1.2.1, ff2.2.2.1.trans ff1.2.2.1,
       ff2.2.2.2.trans ff1.2.2.2⟩, hpr2⟩

/-- **Exact `fe_mac_mod_n` (`0x09ec..0x0a6a`) Contract:**
For `sp = 0x0f58#32`, `a < n256`, `b < n256`, arbitrary 256-bit `c` (or `c = 0` when `useC =
false`),
and `f0.entries = []`: writes canonical `out < n256` at `dst` (`[0x0f58, 0x1000)`) with
`(2 ^ 256 * out) % n256 = (cVal + aVal * bVal) % n256`, preserving `ra`, `sp`, `f0.entries = []`,
`F123Eq`, and all memory outside `[966, 982) ∪ [dstW, dstW + 8)`. -/
private theorem mn_pre_init {fs : XyzzFastState} {dst aPtr bPtr cPtr ra : BitVec 32}
    {useC : Bool} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x09ec#32) (hsp : fs.getR .x2 = 0x0f58#32) (hra : fs.getR .x1 = ra)
    (hx10 : fs.getR .x10 = dst) (hx11 : fs.getR .x11 = aPtr)
    (hx12 : fs.getR .x12 = bPtr) (hx13 : fs.getR .x13 = cPtr)
    (huseC : if useC then cPtr ≠ 0#32 else cPtr = 0#32)
    (hcPtrOk : useC = true → cPtr.toNat % 4 = 0 ∧ 0x0f58 ≤ cPtr.toNat ∧ cPtr.toNat + 32 ≤ 0x1000)
    (hclks : clks.length = 9 + if useC then 54 else 37) :
    ∃ f2 : XyzzFastState,
      XyzzRun (blockPcs 0x09ec mnPreSteps ++ [0x0a02#32] ++
          (if useC then [0x0a04#32, 0x0a06#32] ++ copyW8Pcs ++ [0x0a0a#32]
           else [0x0a0c#32] ++ zeroW8Pcs))
        ([ mnNsObs 0x09ec#32, mnStObs 0x09ee#32 (0x0f18#32 + 36#32)
         , mnStObs 0x09f0#32 (0x0f18#32 + 40#32), mnStObs 0x09f2#32 (0x0f18#32 + 44#32)
         , mnNsObs 0x09f4#32, mnNsObs 0x09f8#32, mnStObs 0x09fc#32 (0x0f18#32 + 48#32)
         , mnStObs 0x09fe#32 (0x0f18#32 + 60#32), mnNsObs 0x0a00#32, mnNsObs 0x0a02#32 ] ++
          (if useC then
             [mnNsObs 0x0a04#32, mnNsObs 0x0a06#32] ++ copyW8Obs 0x0f18#32 cPtr ++
             [mnNsObs 0x0a0a#32]
           else [mnNsObs 0x0a0c#32] ++ zeroW8Obs 0x0f18#32)) fs clks f2 ∧
      f2.pc = 0x0a10#32 ∧ f2.getR .x2 = 0x0f18#32 ∧
      f2.mem 975#10 = dst ∧ f2.mem 976#10 = bPtr ∧ f2.mem 977#10 = ra ∧
      f2.mem 978#10 = 0xee00bc4f#32 ∧ f2.mem 981#10 = aPtr ∧
      xyzzWordsVal (memReadWords f2.mem 966 8) =
        (if useC then xyzzWordsVal (memReadWords fs.mem (cPtr.toNat / 4) 8) else 0) ∧
      FifosEq f2 fs ∧ MemPresOutside 966 982 f2.mem fs.mem := by
  let nInit := if useC then 54 else 37
  let cPre := clks.take 9
  let cInit := clks.drop 9
  have hLenAll : clks.length = 9 + nInit := hclks
  have hSplit : clks = cPre ++ cInit := (List.take_append_drop 9 clks).symm
  have hC := modNMac_certs
  -- 1. Prologue (9 ops)
  have hSpEq : (0x0f58#32 + 0xffffffc0#32 : BitVec 32) = 0x0f18#32 := by decide +kernel
  have hInvEq : ((0xee00c#32 : BitVec 32) <<< 12) + 0xfffffc4f#32 = 0xee00bc4f#32 := by
    decide +kernel
  have hEx36 : (0x0f18#32 + 0x24#32 : BitVec 32).toNat < 0x1000 ∧
      0x0edc ≤ (0x0f18#32 + 0x24#32 : BitVec 32).toNat ∧
      (0x0f18#32 + 0x24#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
      (0x0f18#32 + 0x24#32 : BitVec 32).extractLsb' 2 10 = 975#10 := by decide +kernel
  have hEx40 : (0x0f18#32 + 0x28#32 : BitVec 32).toNat < 0x1000 ∧
      0x0edc ≤ (0x0f18#32 + 0x28#32 : BitVec 32).toNat ∧
      (0x0f18#32 + 0x28#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
      (0x0f18#32 + 0x28#32 : BitVec 32).extractLsb' 2 10 = 976#10 := by decide +kernel
  have hEx44 : (0x0f18#32 + 0x2c#32 : BitVec 32).toNat < 0x1000 ∧
      0x0edc ≤ (0x0f18#32 + 0x2c#32 : BitVec 32).toNat ∧
      (0x0f18#32 + 0x2c#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
      (0x0f18#32 + 0x2c#32 : BitVec 32).extractLsb' 2 10 = 977#10 := by decide +kernel
  have hEx48 : (0x0f18#32 + 0x30#32 : BitVec 32).toNat < 0x1000 ∧
      0x0edc ≤ (0x0f18#32 + 0x30#32 : BitVec 32).toNat ∧
      (0x0f18#32 + 0x30#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
      (0x0f18#32 + 0x30#32 : BitVec 32).extractLsb' 2 10 = 978#10 := by decide +kernel
  have hEx60 : (0x0f18#32 + 0x3c#32 : BitVec 32).toNat < 0x1000 ∧
      0x0edc ≤ (0x0f18#32 + 0x3c#32 : BitVec 32).toNat ∧
      (0x0f18#32 + 0x3c#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
      (0x0f18#32 + 0x3c#32 : BitVec 32).extractLsb' 2 10 = 981#10 := by decide +kernel
  have rPre := xyzzRun_block_anyClks 0x09ec mnPreSteps cPre fs hpc
    (by dsimp only [cPre]; rw [List.length_take, hLenAll]; simp [mnPreSteps])
    rfl hC.2.2.2.2.2.1 (by
      rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
      simp only [blockReady0, blockReady, mnPreSteps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        SReg.toReg, BioRegs.get, BioRegs.set, hsp, hSpEq]
      exact ⟨trivial, ⟨hEx36.2.1, hEx36.1, hEx36.2.2.1⟩, ⟨hEx40.2.1, hEx40.1, hEx40.2.2.1⟩,
        ⟨hEx44.2.1, hEx44.1, hEx44.2.2.1⟩, trivial, trivial,
        ⟨hEx48.2.1, hEx48.1, hEx48.2.2.1⟩, ⟨hEx60.2.1, hEx60.1, hEx60.2.2.1⟩, trivial, trivial⟩)
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 mnPreSteps fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rPre
  have pc1 : f1.pc = 0x0a02#32 := by
    rw [← hf1Eq]; exact execXyzzBlock0_pc mnPreSteps 0x09ec fs hpc (by decide) (by decide)
  have hObsPre : blockObs0 0x09ec mnPreSteps fs =
      [ mnNsObs 0x09ec#32, mnStObs 0x09ee#32 (0x0f18#32 + 36#32)
      , mnStObs 0x09f0#32 (0x0f18#32 + 40#32), mnStObs 0x09f2#32 (0x0f18#32 + 44#32)
      , mnNsObs 0x09f4#32, mnNsObs 0x09f8#32, mnStObs 0x09fc#32 (0x0f18#32 + 48#32)
      , mnStObs 0x09fe#32 (0x0f18#32 + 60#32), mnNsObs 0x0a00#32 ] := by
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    simp only [blockObs0, blockObs, mnPreSteps, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, fastOpObs, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hsp, hSpEq, mnNsObs, mnStObs]
    rfl
  have hf1 : f1.getR .x2 = 0x0f18#32 ∧ f1.getR .x10 = 0x0f18#32 ∧ f1.getR .x13 = cPtr ∧
      f1.mem 975#10 = dst ∧ f1.mem 976#10 = bPtr ∧ f1.mem 977#10 = ra ∧
      f1.mem 978#10 = 0xee00bc4f#32 ∧ f1.mem 981#10 = aPtr ∧
      FifosEq f1 fs ∧ MemPresOutside 966 982 f1.mem fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp hra hx10 hx11 hx12 hx13
    simp only [execXyzzBlock0, execXyzzBlock, mnPreSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, hsp, hra, hx10, hx11, hx12, hx13, hSpEq, hInvEq,
      BitVec.zero_add, FifosEq]
    refine ⟨trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_, ⟨trivial, trivial, trivial, trivial⟩, ?_⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · intro a ha
      have hne1 : a ≠ 981#10 := by intro h; subst h; simp at ha
      have hne2 : a ≠ 978#10 := by intro h; subst h; simp at ha
      have hne3 : a ≠ 977#10 := by intro h; subst h; simp at ha
      have hne4 : a ≠ 976#10 := by intro h; subst h; simp at ha
      have hne5 : a ≠ 975#10 := by intro h; subst h; simp at ha
      simp [beq_false_of_ne hne1, beq_false_of_ne hne2, beq_false_of_ne hne3,
        beq_false_of_ne hne4, beq_false_of_ne hne5]
  clear hf1Eq
  rcases hf1 with ⟨x2_1, x10_1, x13_1, hm75_1, hm76_1, hm77_1, hm78_1, hm81_1, ff1, hpr1⟩
  -- 2. Init acc[0..7] (copy_w8 or zero_w8)
  have hInitRes : ∃ f2 : XyzzFastState,
      XyzzRun ([0x0a02#32] ++
        (if useC then [0x0a04#32, 0x0a06#32] ++ copyW8Pcs ++ [0x0a0a#32]
         else [0x0a0c#32] ++ zeroW8Pcs))
        ([mnNsObs 0x0a02#32] ++
         (if useC then [mnNsObs 0x0a04#32, mnNsObs 0x0a06#32] ++ copyW8Obs 0x0f18#32 cPtr ++
           [mnNsObs 0x0a0a#32]
          else [mnNsObs 0x0a0c#32] ++ zeroW8Obs 0x0f18#32))
        f1 cInit f2 ∧
      f2.pc = 0x0a10#32 ∧ f2.getR .x2 = 0x0f18#32 ∧
      f2.mem 975#10 = dst ∧ f2.mem 976#10 = bPtr ∧ f2.mem 977#10 = ra ∧
      f2.mem 978#10 = 0xee00bc4f#32 ∧ f2.mem 981#10 = aPtr ∧
      xyzzWordsVal (memReadWords f2.mem 966 8) =
        (if useC then xyzzWordsVal (memReadWords fs.mem (cPtr.toNat / 4) 8) else 0) ∧
      FifosEq f2 f1 ∧ MemPresOutside 966 982 f2.mem fs.mem := by
    have hcInitLen : cInit.length = nInit := by
      dsimp only [cInit]; rw [List.length_drop, hLenAll]; omega
    cases useC with
    | false =>
      have hcLen37 : cInit.length = 37 := by simpa [nInit] using hcInitLen
      simp only [Bool.false_eq_true, ↓reduceIte] at huseC ⊢
      let cB := cInit[0]'(by omega)
      let cJ := cInit[1]'(by omega)
      let cZ := cInit.drop 2
      have hSp : cInit = [cB] ++ [cJ] ++ cZ := by
        calc cInit = [cB] ++ cInit.drop 1 := by
              have h0 := xyzz_drop_split1 cInit 0 (by omega); simpa [cB] using h0
          _ = [cB] ++ [cJ] ++ cZ := by
              rw [xyzz_drop_split1 cInit 1 (by omega)]; simp [cJ, cZ]
      have rB := xyzzRun_step1 0x0a02 2 (.beq .x13 .x0 0xa#32) cB f1 pc1
        hC.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      obtain ⟨fa, hfaEq⟩ : ∃ s, execXyzzOp cB (.beq .x13 .x0 0xa#32) 2 f1 = s := ⟨_, rfl⟩
      rw [hfaEq] at rB
      have hfa : fa.pc = 0x0a0c#32 ∧ fa.getR .x2 = 0x0f18#32 ∧ fa.getR .x10 = 0x0f18#32 ∧
          FifosEq fa f1 ∧ fa.mem = f1.mem := by
        rw [← hfaEq]
        rcases f1 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_1 x10_1 x13_1
        dsimp only at pc1; subst pc_
        simp only [execXyzzOp, XyzzFastState.getR, SReg.toReg, BioRegs.get, x2_1, x10_1, x13_1,
          huseC, FifosEq]
        exact ⟨by decide, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
      clear hfaEq
      rcases hfa with ⟨pca, x2a, x10a, ffa, ma⟩
      have rJ := xyzzRun_step1 0x0a0c 4 (.jal .x1 0xfffff75a#32) cJ fa pca
        hC.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      obtain ⟨fb, hfbEq⟩ : ∃ s, execXyzzOp cJ (.jal .x1 0xfffff75a#32) 4 fa = s := ⟨_, rfl⟩
      rw [hfbEq] at rJ
      have hfb : fb.pc = 0x0166#32 ∧ fb.getR .x1 = 0x0a10#32 ∧ fb.getR .x2 = 0x0f18#32 ∧
          fb.getR .x10 = 0x0f18#32 ∧ FifosEq fb fa ∧ fb.mem = fa.mem := by
        rw [← hfbEq]
        rcases fa with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2a x10a
        dsimp only at pca; subst pc_
        simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
          BioRegs.set, x2a, x10a, FifosEq]
        exact ⟨by decide +kernel, by decide +kernel, trivial, trivial,
          ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
      clear hfbEq
      rcases hfb with ⟨pcb, x1b, x2b, x10b, ffb, mb⟩
      obtain ⟨f2, rZ, pc2, _, x2_2, _, _, _, _, ff2, m2⟩ :=
        xyzz_zero_w8_spec (fs := fb) (clks := cZ) pcb x10b x1b (by decide) (by decide) (by decide)
          (validRetPc_of_check mnRetPcs_ok (by simp))
          (by dsimp only [cZ]; rw [List.length_drop, hcLen37])
      have hfull : XyzzRun ([0x0a02#32] ++ ([0x0a0c#32] ++ zeroW8Pcs))
          ([mnNsObs 0x0a02#32] ++ ([mnNsObs 0x0a0c#32] ++ zeroW8Obs 0x0f18#32)) f1 cInit f2 :=
        xyzzRun_cast ((rB.trans rJ).trans rZ)
          (by simp only [List.cons_append, List.nil_append])
          (by simp only [fastOpObs, mnNsObs, List.cons_append, List.nil_append])
          hSp.symm
      have hspOut : ∀ a : BitVec 10, 974 ≤ a.toNat → f2.mem a = f1.mem a := fun a ha => by
        rw [m2, show (0x0f18#32 : BitVec 32).toNat / 4 = 966 by decide]
        rw [memWriteWords_out (by decide) (Or.inr (by simp; omega)), mb, ma]
      have hZeroVal : xyzzWordsVal (memReadWords f2.mem 966 8) = 0 := by
        have h1 : memReadWords f2.mem 966 8 = List.replicate 8 0#32 := by
          rw [m2, show (0x0f18#32 : BitVec 32).toNat / 4 = 966 by decide]
          exact (memReadWords_eq_fsReadWords
            { fb with mem := memWriteWords fb.mem 966 (List.replicate 8 0#32) } 966 8).trans
            (fsReadWords_memWriteWords_same fb 966 (List.replicate 8 0#32) (by decide))
        rw [h1]; decide
      exact ⟨f2, hfull, pc2, x2_2.trans x2b,
        (hspOut 975#10 (by decide)).trans hm75_1, (hspOut 976#10 (by decide)).trans hm76_1,
        (hspOut 977#10 (by decide)).trans hm77_1, (hspOut 978#10 (by decide)).trans hm78_1,
        (hspOut 981#10 (by decide)).trans hm81_1, hZeroVal,
        ⟨ff2.1.trans (ffb.1.trans ffa.1), ff2.2.1.trans (ffb.2.1.trans ffa.2.1),
         ff2.2.2.1.trans (ffb.2.2.1.trans ffa.2.2.1), ff2.2.2.2.trans (ffb.2.2.2.trans ffa.2.2.2)⟩,
        fun a ha => by
          rw [m2, show (0x0f18#32 : BitVec 32).toNat / 4 = 966 by decide,
            memWriteWords_out (by decide) (by simp; omega), mb, ma]
          exact hpr1 a ha⟩
    | true =>
      have hcLen54 : cInit.length = 54 := by simpa [nInit] using hcInitLen
      simp only [↓reduceIte] at huseC ⊢
      obtain ⟨hcAl, hcLo, hcHi⟩ := hcPtrOk rfl
      let cB := cInit[0]'(by omega)
      let cMv := cInit[1]'(by omega)
      let cJ := cInit[2]'(by omega)
      let cCp := (cInit.drop 3).take 50
      let cSk := cInit[53]'(by omega)
      have hSp : cInit = [cB] ++ [cMv] ++ [cJ] ++ cCp ++ [cSk] := by
        calc cInit = [cB] ++ cInit.drop 1 := by
              have h0 := xyzz_drop_split1 cInit 0 (by omega); simpa [cB] using h0
          _ = [cB] ++ [cMv] ++ cInit.drop 2 := by
              rw [xyzz_drop_split1 cInit 1 (by omega)]; simp [cMv]
          _ = [cB] ++ [cMv] ++ [cJ] ++ cInit.drop 3 := by
              rw [xyzz_drop_split1 cInit 2 (by omega)]; simp [cJ]
          _ = [cB] ++ [cMv] ++ [cJ] ++ cCp ++ cInit.drop 53 := by
              rw [xyzz_drop_cut cInit 3 50]; simp [cCp]
          _ = _ := by
              rw [xyzz_drop_split1 cInit 53 (by omega), List.drop_eq_nil_of_le (by omega),
                List.append_nil]
      have rB := xyzzRun_step1 0x0a02 2 (.beq .x13 .x0 0xa#32) cB f1 pc1
        hC.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      obtain ⟨fa, hfaEq⟩ : ∃ s, execXyzzOp cB (.beq .x13 .x0 0xa#32) 2 f1 = s := ⟨_, rfl⟩
      rw [hfaEq] at rB
      have hfa : fa.pc = 0x0a04#32 ∧ fa.getR .x2 = 0x0f18#32 ∧ fa.getR .x10 = 0x0f18#32 ∧
          fa.getR .x13 = cPtr ∧ FifosEq fa f1 ∧ fa.mem = f1.mem := by
        rw [← hfaEq]
        rcases f1 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_1 x10_1 x13_1
        dsimp only at pc1; subst pc_
        simp only [execXyzzOp, XyzzFastState.getR, SReg.toReg, BioRegs.get, x2_1, x10_1, x13_1,
          beq_false_of_ne huseC, Bool.false_eq_true, ↓reduceIte, FifosEq]
        exact ⟨by decide, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
      clear hfaEq
      rcases hfa with ⟨pca, x2a, x10a, x13a, ffa, ma⟩
      have rMv := xyzzRun_step1 0x0a04 2 (.add .x11 .x0 .x13) cMv fa pca
        hC.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      obtain ⟨fb, hfbEq⟩ : ∃ s, execXyzzOp cMv (.add .x11 .x0 .x13) 2 fa = s := ⟨_, rfl⟩
      rw [hfbEq] at rMv
      have rJ := xyzzRun_step1 0x0a06 4 (.jal .x1 0xfffff750#32) cJ fb
        (by rw [← hfbEq]; simp [execXyzzOp, pca])
        hC.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      obtain ⟨fc, hfcEq⟩ : ∃ s, execXyzzOp cJ (.jal .x1 0xfffff750#32) 4 fb = s := ⟨_, rfl⟩
      rw [hfcEq] at rJ
      have hfc : fc.pc = 0x0156#32 ∧ fc.getR .x1 = 0x0a0a#32 ∧ fc.getR .x2 = 0x0f18#32 ∧
          fc.getR .x10 = 0x0f18#32 ∧ fc.getR .x11 = cPtr ∧ FifosEq fc fa ∧ fc.mem = f1.mem := by
        rw [← hfcEq, ← hfbEq]
        rcases fa with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        dsimp only at ma
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2a x10a x13a
        dsimp only at pca; subst pc_
        simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
          BioRegs.set, x2a, x10a, x13a, BitVec.zero_add, ma, FifosEq]
        exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial,
          ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
      clear hfbEq hfcEq
      rcases hfc with ⟨pcc, x1c, x2c, x10c, x11c, ffc, mc⟩
      obtain ⟨fd, rCp, pcd, _, x2d, _, _, _, _, _, _, ffd, md⟩ :=
        xyzz_copy_w8_spec (fs := fc) (clks := cCp) pcc x10c x11c x1c
          (by decide) (by decide) (by decide) hcAl hcHi
          (Or.inl (by
            have h3864 : (0x0f18#32 : BitVec 32).toNat = 3864 := by decide
            omega))
          (validRetPc_of_check mnRetPcs_ok (by simp))
          (by dsimp only [cCp]; rw [List.length_take, List.length_drop, hcLen54]; omega)
      have rSk := xyzzRun_step1 0x0a0a 2 (.jal .x0 0x6#32) cSk fd pcd
        hC.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      have hSkEq : execXyzzOp cSk (.jal .x0 0x6#32) 2 fd = { fd with pc := 0x0a10#32 } := by
        simp [execXyzzOp, XyzzFastState.setR, pcd]
      rw [hSkEq] at rSk
      have hfull : XyzzRun ([0x0a02#32] ++ ([0x0a04#32, 0x0a06#32] ++ copyW8Pcs ++ [0x0a0a#32]))
          ([mnNsObs 0x0a02#32] ++ ([mnNsObs 0x0a04#32, mnNsObs 0x0a06#32] ++
            copyW8Obs 0x0f18#32 cPtr ++ [mnNsObs 0x0a0a#32])) f1 cInit
              { fd with pc := 0x0a10#32 } :=
        xyzzRun_cast ((((rB.trans rMv).trans rJ).trans rCp).trans rSk)
          (by simp only [List.cons_append, List.nil_append])
          (by simp only [fastOpObs, mnNsObs, List.cons_append, List.nil_append])
          hSp.symm
      have hspOut : ∀ a : BitVec 10, 974 ≤ a.toNat → fd.mem a = f1.mem a := fun a ha => by
        rw [md, show (0x0f18#32 : BitVec 32).toNat / 4 = 966 by decide,
          memWriteWords_out (by rw [fsReadWords_length]; omega)
            (Or.inr (by rw [fsReadWords_length]; omega)), mc]
      have hCVal : xyzzWordsVal (memReadWords fd.mem 966 8) =
          xyzzWordsVal (memReadWords fs.mem (cPtr.toNat / 4) 8) := by
        have h1 : memReadWords fd.mem 966 8 = fsReadWords fc (cPtr.toNat / 4) 8 := by
          rw [md, show (0x0f18#32 : BitVec 32).toNat / 4 = 966 by decide]
          have hL8 : (fsReadWords fc (cPtr.toNat / 4) 8).length = 8 := fsReadWords_length ..
          rw [← hL8]
          exact (memReadWords_eq_fsReadWords
            { fc with mem := memWriteWords fc.mem 966 (fsReadWords fc (cPtr.toNat / 4) 8) }
            966 _).trans (fsReadWords_memWriteWords_same fc 966 _ (by rw [hL8]; omega))
        have h2 : fsReadWords fc (cPtr.toNat / 4) 8 = memReadWords fs.mem (cPtr.toNat / 4) 8 := by
          rw [← memReadWords_eq_fsReadWords]
          exact memReadWords_congr_mn fun j hj => by
            rw [mc, hpr1 _ (by rw [BitVec.toNat_ofNat]; omega)]
        rw [h1, h2]
      exact ⟨{ fd with pc := 0x0a10#32 }, hfull, rfl, x2d.trans x2c,
        (hspOut 975#10 (by decide)).trans hm75_1, (hspOut 976#10 (by decide)).trans hm76_1,
        (hspOut 977#10 (by decide)).trans hm77_1, (hspOut 978#10 (by decide)).trans hm78_1,
        (hspOut 981#10 (by decide)).trans hm81_1, hCVal,
        ⟨ffd.1.trans (ffc.1.trans ffa.1), ffd.2.1.trans (ffc.2.1.trans ffa.2.1),
         ffd.2.2.1.trans (ffc.2.2.1.trans ffa.2.2.1), ffd.2.2.2.trans (ffc.2.2.2.trans ffa.2.2.2)⟩,
        fun a ha => by
          change fd.mem a = fs.mem a
          rw [md, show (0x0f18#32 : BitVec 32).toNat / 4 = 966 by decide,
            memWriteWords_out (by rw [fsReadWords_length]; omega)
              (by rw [fsReadWords_length]; omega), mc]
          exact hpr1 a ha⟩
  rcases hInitRes with ⟨f2, rInit, pc2, x2_2, hm75_2, hm76_2, hm77_2, hm78_2, hm81_2, hAcc2,
    ff2, hpr2⟩
  have hRunPre : XyzzRun (blockPcs 0x09ec mnPreSteps ++ [0x0a02#32] ++
        (if useC then [0x0a04#32, 0x0a06#32] ++ copyW8Pcs ++ [0x0a0a#32]
         else [0x0a0c#32] ++ zeroW8Pcs))
      ([ mnNsObs 0x09ec#32, mnStObs 0x09ee#32 (0x0f18#32 + 36#32)
       , mnStObs 0x09f0#32 (0x0f18#32 + 40#32), mnStObs 0x09f2#32 (0x0f18#32 + 44#32)
       , mnNsObs 0x09f4#32, mnNsObs 0x09f8#32, mnStObs 0x09fc#32 (0x0f18#32 + 48#32)
       , mnStObs 0x09fe#32 (0x0f18#32 + 60#32), mnNsObs 0x0a00#32, mnNsObs 0x0a02#32 ] ++
        (if useC then
           [mnNsObs 0x0a04#32, mnNsObs 0x0a06#32] ++ copyW8Obs 0x0f18#32 cPtr ++
           [mnNsObs 0x0a0a#32]
         else [mnNsObs 0x0a0c#32] ++ zeroW8Obs 0x0f18#32)) fs clks f2 :=
    xyzzRun_cast (rPre.trans rInit) (by simp only [List.append_assoc])
      (by rw [hObsPre]; simp only [List.cons_append, List.nil_append])
      hSplit.symm
  exact ⟨f2, hRunPre, pc2, x2_2, hm75_2, hm76_2, hm77_2, hm78_2, hm81_2, hAcc2,
    ⟨ff2.1.trans ff1.1, ff2.2.1.trans ff1.2.1, ff2.2.2.1.trans ff1.2.2.1,
     ff2.2.2.2.trans ff1.2.2.2⟩, hpr2⟩

theorem xyzz_fe_mac_mod_n_spec {fs : XyzzFastState} {dst aPtr bPtr cPtr ra : BitVec 32}
    {useC : Bool} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x09ec#32) (hsp : fs.getR .x2 = 0x0f58#32) (hra : fs.getR .x1 = ra)
    (hx10 : fs.getR .x10 = dst) (hx11 : fs.getR .x11 = aPtr)
    (hx12 : fs.getR .x12 = bPtr) (hx13 : fs.getR .x13 = cPtr)
    (huseC : if useC then cPtr ≠ 0#32 else cPtr = 0#32)
    (hf0 : fs.f0.entries = []) (hconstN : fsReadWords fs 675 8 = roConstNWords)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0f58 ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (haAl : aPtr.toNat % 4 = 0) (haLo : 0x0f58 ≤ aPtr.toNat) (haHi : aPtr.toNat + 32 ≤ 0x1000)
    (hbAl : bPtr.toNat % 4 = 0) (hbLo : 0x0f58 ≤ bPtr.toNat) (hbHi : bPtr.toNat + 32 ≤ 0x1000)
    (hcPtrOk : useC = true → cPtr.toNat % 4 = 0 ∧ 0x0f58 ≤ cPtr.toNat ∧ cPtr.toNat + 32 ≤ 0x1000)
    (haLt : xyzzWordsVal (memReadWords fs.mem (aPtr.toNat / 4) 8) < n256)
    (hbLt : xyzzWordsVal (memReadWords fs.mem (bPtr.toNat / 4) 8) < n256)
    (hret : ValidRetPc ra)
    (hclks : clks.length = if useC then 2860 else 2843) :
    let aVal := xyzzWordsVal (memReadWords fs.mem (aPtr.toNat / 4) 8)
    let bVal := xyzzWordsVal (memReadWords fs.mem (bPtr.toNat / 4) 8)
    let cVal := if useC then xyzzWordsVal (memReadWords fs.mem (cPtr.toNat / 4) 8) else 0
    ∃ fs' : XyzzFastState,
      XyzzRun (feMacModNPcs useC) (feMacModNObs 0x0f58#32 dst aPtr bPtr cPtr useC) fs clks fs' ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = 0x0f58#32 ∧
      xyzzWordsVal (memReadWords fs'.mem (dst.toNat / 4) 8) < n256 ∧
      (2 ^ 256 * xyzzWordsVal (memReadWords fs'.mem (dst.toNat / 4) 8)) % n256 =
        (cVal + aVal * bVal) % n256 ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧
      (∀ a : BitVec 10, (a.toNat < 966 ∨ 982 ≤ a.toNat) →
        (a.toNat < dst.toNat / 4 ∨ dst.toNat / 4 + 8 ≤ a.toNat) → fs'.mem a = fs.mem a) := by
  dsimp only
  let nInit := if useC then 54 else 37
  let cPreI := clks.take (9 + nInit)
  let cLI := (clks.drop (9 + nInit)).take 2
  let cLp := (clks.drop (11 + nInit)).take 2600
  let cEp1 := (clks.drop (2611 + nInit)).take 3
  let cJCs := clks[2614 + nInit]'(by cases useC <;> simp [nInit] at hclks ⊢ <;> omega)
  let cCs := (clks.drop (2615 + nInit)).take 188
  let cEp2 := (clks.drop (2803 + nInit)).take 2
  let cRt := clks[2805 + nInit]'(by cases useC <;> simp [nInit] at hclks ⊢ <;> omega)
  have hLenAll : clks.length = 2806 + nInit := by
    cases useC <;> simp [nInit] at hclks ⊢ <;> omega
  have hSplit : clks = cPreI ++ cLI ++ cLp ++ cEp1 ++ [cJCs] ++ cCs ++ cEp2 ++ [cRt] := by
    calc clks = cPreI ++ clks.drop (9 + nInit) := (List.take_append_drop (9 + nInit) clks).symm
      _ = cPreI ++ cLI ++ clks.drop (11 + nInit) := by
          rw [xyzz_drop_cut clks (9 + nInit) 2, show 9 + nInit + 2 = 11 +
            nInit by omega]; simp [cLI]
      _ = cPreI ++ cLI ++ cLp ++ clks.drop (2611 + nInit) := by
          rw [xyzz_drop_cut clks (11 + nInit) 2600, show 11 + nInit + 2600 = 2611 + nInit by omega]
          simp [cLp]
      _ = cPreI ++ cLI ++ cLp ++ cEp1 ++ clks.drop (2614 + nInit) := by
          rw [xyzz_drop_cut clks (2611 + nInit) 3, show 2611 + nInit + 3 = 2614 + nInit by omega]
          simp [cEp1]
      _ = cPreI ++ cLI ++ cLp ++ cEp1 ++ [cJCs] ++ clks.drop (2615 + nInit) := by
          rw [xyzz_drop_split1 clks (2614 + nInit) (by omega),
            show 2614 + nInit + 1 = 2615 + nInit by omega]; simp [cJCs]
      _ = cPreI ++ cLI ++ cLp ++ cEp1 ++ [cJCs] ++ cCs ++ clks.drop (2803 + nInit) := by
          rw [xyzz_drop_cut clks (2615 + nInit) 188, show 2615 + nInit + 188 = 2803 +
            nInit by omega]
          simp [cCs]
      _ = cPreI ++ cLI ++ cLp ++ cEp1 ++ [cJCs] ++ cCs ++ cEp2 ++ clks.drop (2805 + nInit) := by
          rw [xyzz_drop_cut clks (2803 + nInit) 2, show 2803 + nInit + 2 = 2805 + nInit by omega]
          simp [cEp2]
      _ = _ := by
          rw [xyzz_drop_split1 clks (2805 + nInit) (by omega),
            List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hC := modNMac_certs
  have hSpEq : (0x0f58#32 + 0xffffffc0#32 : BitVec 32) = 0x0f18#32 := by decide +kernel
  have hEx36 : (0x0f18#32 + 0x24#32 : BitVec 32).toNat < 0x1000 ∧
      0x0edc ≤ (0x0f18#32 + 0x24#32 : BitVec 32).toNat ∧
      (0x0f18#32 + 0x24#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
      (0x0f18#32 + 0x24#32 : BitVec 32).extractLsb' 2 10 = 975#10 := by decide +kernel
  have hEx44 : (0x0f18#32 + 0x2c#32 : BitVec 32).toNat < 0x1000 ∧
      0x0edc ≤ (0x0f18#32 + 0x2c#32 : BitVec 32).toNat ∧
      (0x0f18#32 + 0x2c#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
      (0x0f18#32 + 0x2c#32 : BitVec 32).extractLsb' 2 10 = 977#10 := by decide +kernel
  obtain ⟨f2, rPreI, pc2, x2_2, hm75_2, hm76_2, hm77_2, hm78_2, hm81_2, hAcc2, ff2, hpr2⟩ :=
    mn_pre_init (clks := cPreI) hpc hsp hra hx10 hx11 hx12 hx13 huseC hcPtrOk
      (by dsimp only [cPreI, nInit]; rw [List.length_take, hLenAll]; omega)
  -- 3. Loop init: sw zero, 32(sp); li s1, 8
  have hEx32 : (0x0f18#32 + 0x20#32 : BitVec 32).toNat < 0x1000 ∧
      0x0edc ≤ (0x0f18#32 + 0x20#32 : BitVec 32).toNat ∧
      (0x0f18#32 + 0x20#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
      (0x0f18#32 + 0x20#32 : BitVec 32).extractLsb' 2 10 = 974#10 := by decide +kernel
  have rLI := xyzzRun_block_anyClks 0x0a10 mnLoopInitSteps cLI f2 pc2
    (by
      dsimp only [cLI]; rw [List.length_take, List.length_drop, hLenAll]; simp [mnLoopInitSteps]
      omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.1 (by
      rcases f2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_2
      simp only [blockReady0, blockReady, mnLoopInitSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, x2_2]
      exact ⟨⟨hEx32.2.1, hEx32.1, hEx32.2.2.1⟩, trivial, trivial⟩)
  obtain ⟨f3, hf3Eq⟩ : ∃ s, execXyzzBlock0 mnLoopInitSteps f2 = s := ⟨_, rfl⟩
  rw [hf3Eq] at rLI
  have pc3 : f3.pc = 0x0a14#32 := by
    rw [← hf3Eq]; exact execXyzzBlock0_pc mnLoopInitSteps 0x0a10 f2 pc2 (by decide) (by decide)
  have hObsLI : blockObs0 0x0a10 mnLoopInitSteps f2 =
      [mnStObs 0x0a10#32 (0x0f18#32 + 32#32), mnNsObs 0x0a12#32] := by
    rcases f2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_2
    simp only [blockObs0, blockObs, mnLoopInitSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get,
      x2_2, mnStObs, mnNsObs]
  have hf3 : f3.getR .x2 = 0x0f18#32 ∧ f3.getR .x9 = 8#32 ∧
      FifosEq f3 f2 ∧ f3.mem = fun a => if a == 974#10 then 0#32 else f2.mem a := by
    rw [← hf3Eq]
    rcases f2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_2
    simp only [execXyzzBlock0, execXyzzBlock, mnLoopInitSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, x2_2, hEx32.2.2.2, FifosEq]
    exact ⟨trivial, by decide, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf3Eq
  rcases hf3 with ⟨x2_3, x9_3, ff3, m3⟩
  have hpr3 : MemPresOutside 966 982 f3.mem fs.mem := fun a ha => by
    have hne : a ≠ 974#10 := by intro h; subst h; simp at ha
    rw [m3]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hpr2 a ha
  have hconstN3 : fsReadWords f3 675 8 = roConstNWords := by
    rw [← hconstN, ← memReadWords_eq_fsReadWords, ← memReadWords_eq_fsReadWords]
    exact memReadWords_congr_mn fun j hj => hpr3 _ (by rw [BitVec.toNat_ofNat]; omega)
  have hAcc3 : xyzzWordsVal (memReadWords f3.mem 966 8) =
      (if useC then xyzzWordsVal (memReadWords fs.mem (cPtr.toNat / 4) 8) else 0) := by
    rw [← hAcc2]
    congr 1
    exact memReadWords_congr_mn fun j hj => by
      rw [m3]
      have hne : BitVec.ofNat 10 (966 + j) ≠ 974#10 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      simp [beq_false_of_ne hne]
  have hcLt : (if useC then xyzzWordsVal (memReadWords fs.mem (cPtr.toNat / 4) 8) else 0) <
    2 ^ 256 := by
    cases useC
    · simp
    · simp only [↓reduceIte]
      have := xyzzWordsVal_lt (memReadWords fs.mem (cPtr.toNat / 4) 8)
      rwa [memReadWords_length] at this
  -- 4. Outer loop (8 iters = 2,600 steps)
  obtain ⟨f4, qVal, rLp, pc4, x2_4, _, _, _, _, hm77_4, hm75_4, htop4, hqLt, hEq8, ff4, hpr4⟩ :=
    mn_outer_loop (m0 := fs.mem) haAl haLo haHi hbAl hbLo hbHi hbLt 8 (by decide)
      (fs := f3) (clks := cLp) pc3 x2_3 x9_3
      (by rw [m3]; simp [hm81_2]) (by rw [m3]; simp [hm76_2])
      (by rw [m3]; simp [hm78_2]) (by rw [m3])
      (by rw [m3]; simp) hAcc3 hcLt hconstN3 hpr3
      (by dsimp only [cLp]; rw [List.length_take, List.length_drop, hLenAll]; omega)
  simp only [↓reduceIte] at pc4
  have hm75_4' : f4.mem 975#10 = dst := by rw [hm75_4, m3]; simp [hm75_2]
  have hm77_4' : f4.mem 977#10 = ra := by rw [hm77_4]; simp [hm77_2]
  -- 5. Epilogue1 + csub_n + Epilogue2 + ret
  have rEp1 := xyzzRun_block_anyClks 0x0a5e mnEpilPreSteps cEp1 f4 pc4
    (by
      dsimp only [cEp1]; rw [List.length_take, List.length_drop, hLenAll]; simp [mnEpilPreSteps]
      omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
      rcases f4 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_4
      simp only [blockReady0, blockReady, mnEpilPreSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, x2_4]
      exact ⟨⟨hEx36.1, hEx36.2.2.1⟩, trivial, ⟨hEx32.1, hEx32.2.2.1⟩, trivial⟩)
  obtain ⟨f5, hf5Eq⟩ : ∃ s, execXyzzBlock0 mnEpilPreSteps f4 = s := ⟨_, rfl⟩
  rw [hf5Eq] at rEp1
  have pc5 : f5.pc = 0x0a64#32 := by
    rw [← hf5Eq]; exact execXyzzBlock0_pc mnEpilPreSteps 0x0a5e f4 pc4 (by decide) (by decide)
  have hObsEp1 : blockObs0 0x0a5e mnEpilPreSteps f4 =
      [ mnLdObs 0x0a5e#32 (0x0f18#32 + 36#32), mnNsObs 0x0a60#32
      , mnLdObs 0x0a62#32 (0x0f18#32 + 32#32) ] := by
    rcases f4 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_4
    simp only [blockObs0, blockObs, mnEpilPreSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get, x2_4, mnLdObs,
      mnNsObs]
    rfl
  have hf5 : f5.getR .x2 = 0x0f18#32 ∧ f5.getR .x10 = dst ∧ f5.getR .x11 = 0x0f18#32 ∧
      f5.getR .x14 = f4.mem 974#10 ∧ FifosEq f5 f4 ∧ f5.mem = f4.mem := by
    rw [← hf5Eq]
    rcases f4 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at hm75_4'
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_4
    simp only [execXyzzBlock0, execXyzzBlock, mnEpilPreSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_4, hEx36.2.2.2, hEx32.2.2.2, hm75_4', BitVec.zero_add, FifosEq]
    exact ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf5Eq
  rcases hf5 with ⟨x2_5, x10_5, x11_5, x14_5, ff5, m5⟩
  have rJCs := xyzzRun_step1 0x0a64 2 (.jal .x1 0xfffffae0#32) cJCs f5 pc5
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f6, hf6Eq⟩ : ∃ s, execXyzzOp cJCs (.jal .x1 0xfffffae0#32) 2 f5 = s := ⟨_, rfl⟩
  rw [hf6Eq] at rJCs
  have hf6 : f6.pc = 0x0544#32 ∧ f6.getR .x1 = 0x0a66#32 ∧ f6.getR .x2 = 0x0f18#32 ∧
      f6.getR .x10 = dst ∧ f6.getR .x11 = 0x0f18#32 ∧ f6.getR .x14 = f4.mem 974#10 ∧
      FifosEq f6 f5 ∧ f6.mem = f4.mem := by
    rw [← hf6Eq]
    rcases f5 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at m5
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_5 x10_5 x11_5 x14_5
    dsimp only at pc5; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_5, x10_5, x11_5, x14_5, m5, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf6Eq
  rcases hf6 with ⟨pc6, x1_6, x2_6, x10_6, x11_6, x14_6, ff6, m6⟩
  have htop01 : f4.mem 974#10 = 0#32 ∨ f4.mem 974#10 = 1#32 := by
    by_cases h0 : (f4.mem 974#10).toNat = 0
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq (by
        have : (1#32 : BitVec 32).toNat = 1 := rfl
        omega))
  have hf0_6 : f6.f0.entries = [] := by
    rw [ff6.1, ff5.1, ff4.1, ff3.1, ff2.1]; exact hf0
  have hconstN6 : fsReadWords f6 675 8 = roConstNWords := by
    rw [← hconstN, ← memReadWords_eq_fsReadWords, ← memReadWords_eq_fsReadWords]
    exact memReadWords_congr_mn fun j hj => by rw [m6, hpr4 _ (by rw [BitVec.toNat_ofNat]; omega)]
  have hBound6 : xyzzWordsVal (fsReadWords f6 ((0x0f18#32 : BitVec 32).toNat / 4) 8) +
      (f4.mem 974#10).toNat * 2 ^ 256 < 2 * n256 := by
    rw [show (0x0f18#32 : BitVec 32).toNat / 4 = 966 by decide, ← memReadWords_eq_fsReadWords, m6]
    have hlt := n256_cios_final_lt hcLt haLt hbLt hqLt
    rw [Nat.mul_comm (f4.mem 974#10).toNat (2 ^ 256)]
    have hdiv : (if useC then xyzzWordsVal (memReadWords fs.mem (cPtr.toNat / 4) 8) else 0) +
        xyzzWordsVal (memReadWords fs.mem (aPtr.toNat / 4) 8) *
          xyzzWordsVal (memReadWords fs.mem (bPtr.toNat / 4) 8) + qVal * n256 =
        2 ^ 256 * (xyzzWordsVal (memReadWords f4.mem 966 8) + 2 ^ 256 * (f4.mem 974#10).toNat) :=
      hEq8.symm
    rw [hdiv, Nat.mul_div_right _ (by decide)] at hlt
    exact hlt
  obtain ⟨f7, outWs, rCs, hOutLen, hOutMod, hOutLt, pc7, _, x2_7, _, _, _, hf0_7, f123_7, m7⟩ :=
    xyzz_csub_n_spec (fs := f6) (clks := cCs) pc6 x10_6 x11_6 x14_6 htop01 x1_6 hf0_6 hconstN6
      hdAl (by omega) hdHi (by decide) (by decide)
      (Or.inr (Or.inr (by
        have h3864 : (0x0f18#32 : BitVec 32).toNat = 3864 := by decide
        omega))) hBound6
      (validRetPc_of_check mnRetPcs_ok (by simp))
      (by dsimp only [cCs]; rw [List.length_take, List.length_drop, hLenAll]; omega)
  have rEp2 := xyzzRun_block_anyClks 0x0a66 mnEpilPostSteps cEp2 f7 pc7
    (by
      dsimp only [cEp2]; rw [List.length_take, List.length_drop, hLenAll]; simp [mnEpilPostSteps]
      omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
      have hsp7 := x2_7.trans x2_6
      rcases f7 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp7
      simp only [blockReady0, blockReady, mnEpilPostSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, hsp7]
      exact ⟨⟨hEx44.1, hEx44.2.2.1⟩, trivial, trivial⟩)
  obtain ⟨f8, hf8Eq⟩ : ∃ s, execXyzzBlock0 mnEpilPostSteps f7 = s := ⟨_, rfl⟩
  rw [hf8Eq] at rEp2
  have pc8 : f8.pc = 0x0a6a#32 := by
    rw [← hf8Eq]; exact execXyzzBlock0_pc mnEpilPostSteps 0x0a66 f7 pc7 (by decide) (by decide)
  have hObsEp2 : blockObs0 0x0a66 mnEpilPostSteps f7 =
      [mnLdObs 0x0a66#32 (0x0f18#32 + 44#32), mnNsObs 0x0a68#32] := by
    have hsp7 := x2_7.trans x2_6
    rcases f7 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp7
    simp only [blockObs0, blockObs, mnEpilPostSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get, hsp7, mnLdObs,
      mnNsObs]
  have hm977_7 : f7.mem 977#10 = ra := by
    rw [m7, memWriteWords_out (by rw [hOutLen]; omega)
      (Or.inl (by have : (977#10 : BitVec 10).toNat = 977 := rfl; omega)), m6]
    exact hm77_4'
  have hf8 : f8.getR .x1 = ra ∧ f8.getR .x2 = 0x0f58#32 ∧ f8.f0.entries = [] ∧
      F123Eq f8 f7 ∧ f8.mem = f7.mem := by
    rw [← hf8Eq]
    have hsp7 := x2_7.trans x2_6
    rcases f7 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _, _⟩
    dsimp only at hm977_7 hf0_7; subst f0_
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp7
    simp only [execXyzzBlock0, execXyzzBlock, mnEpilPostSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hsp7, hEx44.2.2.2, hm977_7, F123Eq]
    exact ⟨trivial, by decide +kernel, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  clear hf8Eq
  rcases hf8 with ⟨x1_8, x2_8, hf0_8, f123_8, m8⟩
  have rRt := xyzzRun_jr_eq (r := .x1) (tgt := ra) (clk := cRt) pc8 x1_8 hret
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hfull : XyzzRun (feMacModNPcs useC)
      (feMacModNObs 0x0f58#32 dst aPtr bPtr cPtr useC) fs clks { f8 with pc := ra } :=
    xyzzRun_cast (((((((rPreI.trans rLI).trans rLp).trans rEp1).trans rJCs).trans
      rCs).trans rEp2).trans rRt)
      (by simp only [feMacModNPcs, List.append_assoc])
      (by rw [hObsLI, hObsEp1, hObsEp2]
          simp only [feMacModNObs, hSpEq, fastOpObs, mnLdObs, mnNsObs, mnStObs,
            List.append_assoc, List.cons_append, List.nil_append])
      hSplit.symm
  have hDstWords : memReadWords f8.mem (dst.toNat / 4) 8 = outWs := by
    rw [m8, m7, ← hOutLen]
    exact (memReadWords_eq_fsReadWords
      { f6 with mem :=
        memWriteWords f6.mem (dst.toNat / 4) outWs } (dst.toNat / 4) outWs.length).trans
      (fsReadWords_memWriteWords_same f6 (dst.toNat / 4) outWs (by rw [hOutLen]; omega))
  have hCongrOut : (2 ^ 256 * xyzzWordsVal (memReadWords f8.mem (dst.toNat / 4) 8)) % n256 =
      ((if useC then xyzzWordsVal (memReadWords fs.mem (cPtr.toNat / 4) 8) else 0) +
        xyzzWordsVal (memReadWords fs.mem (aPtr.toNat / 4) 8) *
          xyzzWordsVal (memReadWords fs.mem (bPtr.toNat / 4) 8)) % n256 := by
    rw [hDstWords, hOutMod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [show (0x0f18#32 : BitVec 32).toNat / 4 = 966 by decide, ← memReadWords_eq_fsReadWords, m6,
      Nat.mul_comm (f4.mem 974#10).toNat (2 ^ 256), hEq8, Nat.add_mul_mod_self_right]
  refine ⟨{ f8 with pc := ra }, hfull, rfl, x1_8, x2_8, by rw [hDstWords]; exact hOutLt,
    hCongrOut, hf0_8,
    ⟨f123_8.1.trans (f123_7.1.trans (ff6.2.1.trans (ff5.2.1.trans (ff4.2.1.trans (ff3.2.1.trans
       ff2.2.1))))),
     f123_8.2.1.trans (f123_7.2.1.trans (ff6.2.2.1.trans (ff5.2.2.1.trans (ff4.2.2.1.trans
       (ff3.2.2.1.trans ff2.2.2.1))))),
     f123_8.2.2.trans (f123_7.2.2.trans (ff6.2.2.2.trans (ff5.2.2.2.trans (ff4.2.2.2.trans
       (ff3.2.2.2.trans ff2.2.2.2)))))⟩,
    fun a ha1 ha2 => ?_⟩
  change f8.mem a = fs.mem a
  rw [m8, m7, memWriteWords_out (by rw [hOutLen]; omega) (by rw [hOutLen]; exact ha2), m6]
  exact hpr4 a ha1

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
