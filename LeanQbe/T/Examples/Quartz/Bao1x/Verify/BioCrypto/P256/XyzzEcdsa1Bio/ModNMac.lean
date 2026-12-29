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

private theorem mnSlots :
    ((0x0f18#32 + 0#32 : BitVec 32).toNat < 0x1000 ∧
     (0x0f18#32 + 0#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
     (0x0f18#32 + 0#32 : BitVec 32).extractLsb' 2 10 = 966#10) ∧
    (0x0edc ≤ (0x0f18#32 + 0x20#32 : BitVec 32).toNat ∧
     (0x0f18#32 + 0x20#32 : BitVec 32).toNat < 0x1000 ∧
     (0x0f18#32 + 0x20#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
     (0x0f18#32 + 0x20#32 : BitVec 32).extractLsb' 2 10 = 974#10) ∧
    (0x0edc ≤ (0x0f18#32 + 0x24#32 : BitVec 32).toNat ∧
     (0x0f18#32 + 0x24#32 : BitVec 32).toNat < 0x1000 ∧
     (0x0f18#32 + 0x24#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
     (0x0f18#32 + 0x24#32 : BitVec 32).extractLsb' 2 10 = 975#10) ∧
    (0x0edc ≤ (0x0f18#32 + 0x28#32 : BitVec 32).toNat ∧
     (0x0f18#32 + 0x28#32 : BitVec 32).toNat < 0x1000 ∧
     (0x0f18#32 + 0x28#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
     (0x0f18#32 + 0x28#32 : BitVec 32).extractLsb' 2 10 = 976#10) ∧
    (0x0edc ≤ (0x0f18#32 + 0x2c#32 : BitVec 32).toNat ∧
     (0x0f18#32 + 0x2c#32 : BitVec 32).toNat < 0x1000 ∧
     (0x0f18#32 + 0x2c#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
     (0x0f18#32 + 0x2c#32 : BitVec 32).extractLsb' 2 10 = 977#10) ∧
    (0x0edc ≤ (0x0f18#32 + 0x30#32 : BitVec 32).toNat ∧
     (0x0f18#32 + 0x30#32 : BitVec 32).toNat < 0x1000 ∧
     (0x0f18#32 + 0x30#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
     (0x0f18#32 + 0x30#32 : BitVec 32).extractLsb' 2 10 = 978#10) ∧
    (0x0edc ≤ (0x0f18#32 + 0x3c#32 : BitVec 32).toNat ∧
     (0x0f18#32 + 0x3c#32 : BitVec 32).toNat < 0x1000 ∧
     (0x0f18#32 + 0x3c#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
     (0x0f18#32 + 0x3c#32 : BitVec 32).extractLsb' 2 10 = 981#10) ∧
    (0x0f58#32 + 0xffffffc0#32 : BitVec 32) = 0x0f18#32 := by decide +kernel

private theorem fifosEq_trans_mn {a b c : XyzzFastState}
    (h1 : FifosEq a b) (h2 : FifosEq b c) : FifosEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

private theorem xyzzFastState_eq_mn {a b : XyzzFastState}
    (hpc : a.pc = b.pc) (hr : a.regs = b.regs) (hx26 : a.x26 = b.x26) (hx27 : a.x27 = b.x27)
    (hm : a.mem = b.mem) (hf0 : a.f0 = b.f0) (hf1 : a.f1 = b.f1) (hf2 : a.f2 = b.f2)
    (hf3 : a.f3 = b.f3) : a = b := by
  cases a; cases b; simp only at hpc hr hx26 hx27 hm hf0 hf1 hf2 hf3
  subst hpc hr hx26 hx27 hm hf0 hf1 hf2 hf3; rfl

private theorem exec_bne_pc_mn {clk : BitVec 30} {r1 r2 : SReg} {off : BitVec 32} {sz : Nat}
    {fs : XyzzFastState} :
    (execXyzzOp clk (.bne r1 r2 off) sz fs).pc =
      if fs.getR r1 != fs.getR r2 then (fs.pc + off) &&& ~~~1#32
      else (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 := rfl

private theorem exec_bne_eq_mn {clk : BitVec 30} {r1 r2 : SReg} {off : BitVec 32} {sz : Nat}
    {fs : XyzzFastState} :
    execXyzzOp clk (.bne r1 r2 off) sz fs =
      { fs with pc := (execXyzzOp clk (.bne r1 r2 off) sz fs).pc } := rfl

private theorem jal_x26_mn {fs : XyzzFastState} {pc : Nat} {off tgt ret : BitVec 32}
    {clk : BitVec 30}
    (hpc : fs.pc = BitVec.ofNat 32 pc)
    (hchk : checkXyzzStep pc 4 (.jal .x26 off) = true)
    (htgt : (BitVec.ofNat 32 pc + off) &&& ~~~1#32 = tgt)
    (hret : (BitVec.ofNat 32 pc + 4#32) &&& ~~~1#32 = ret) :
    ∃ f1 : XyzzFastState,
      XyzzRun [BitVec.ofNat 32 pc] [mnNsObs (BitVec.ofNat 32 pc)] fs [clk] f1 ∧
      f1.pc = tgt ∧ f1.getR .x26 = ret ∧
      f1.getR .x2 = fs.getR .x2 ∧ f1.getR .x7 = fs.getR .x7 ∧
      f1.getR .x8 = fs.getR .x8 ∧ f1.getR .x9 = fs.getR .x9 ∧
      f1.getR .x10 = fs.getR .x10 ∧ f1.getR .x12 = fs.getR .x12 ∧
      FifosEq f1 fs ∧ f1.mem = fs.mem := by
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = BitVec.ofNat 32 pc at hpc; subst pc0
  let fs0 : XyzzFastState :=
    ⟨BitVec.ofNat 32 pc, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have hrun :=
    xyzzRun_step1 pc 4 (.jal .x26 off) clk fs0 rfl hchk (fun _ _ _ h => by cases h) trivial
  let f1 := execXyzzOp clk (.jal .x26 off) 4 fs0
  exact ⟨f1, hrun, htgt, hret, (rfl : f1.getR .x2 = r2), (rfl : f1.getR .x7 = r7),
    (rfl : f1.getR .x8 = r8), (rfl : f1.getR .x9 = r9), (rfl : f1.getR .x10 = r10),
    (rfl : f1.getR .x12 = r12),
    ⟨(rfl : f1.f0 = bf0), (rfl : f1.f1 = bf1), (rfl : f1.f2 = bf2), (rfl : f1.f3 = bf3)⟩,
    (rfl : f1.mem = m0)⟩

private theorem jal_x1_mn {fs : XyzzFastState} {pc sz : Nat} {off tgt ret : BitVec 32}
    {clk : BitVec 30}
    (hpc : fs.pc = BitVec.ofNat 32 pc)
    (hchk : checkXyzzStep pc sz (.jal .x1 off) = true)
    (htgt : (BitVec.ofNat 32 pc + off) &&& ~~~1#32 = tgt)
    (hret : (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) &&& ~~~1#32 = ret) :
    ∃ f1 : XyzzFastState,
      XyzzRun [BitVec.ofNat 32 pc] [mnNsObs (BitVec.ofNat 32 pc)] fs [clk] f1 ∧
      f1.pc = tgt ∧ f1.getR .x1 = ret ∧
      f1.getR .x2 = fs.getR .x2 ∧ f1.getR .x7 = fs.getR .x7 ∧
      f1.getR .x9 = fs.getR .x9 ∧ f1.getR .x10 = fs.getR .x10 ∧
      f1.getR .x11 = fs.getR .x11 ∧ f1.getR .x14 = fs.getR .x14 ∧
      FifosEq f1 fs ∧ f1.mem = fs.mem := by
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = BitVec.ofNat 32 pc at hpc; subst pc0
  let fs0 : XyzzFastState :=
    ⟨BitVec.ofNat 32 pc, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have hrun :=
    xyzzRun_step1 pc sz (.jal .x1 off) clk fs0 rfl hchk (fun _ _ _ h => by cases h) trivial
  let f1 := execXyzzOp clk (.jal .x1 off) sz fs0
  exact ⟨f1, hrun, htgt, hret, (rfl : f1.getR .x2 = r2), (rfl : f1.getR .x7 = r7),
    (rfl : f1.getR .x9 = r9), (rfl : f1.getR .x10 = r10), (rfl : f1.getR .x11 = r11),
    (rfl : f1.getR .x14 = r14),
    ⟨(rfl : f1.f0 = bf0), (rfl : f1.f1 = bf1), (rfl : f1.f2 = bf2), (rfl : f1.f3 = bf3)⟩,
    (rfl : f1.mem = m0)⟩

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
  let cA := clks.take 8; let cB := (clks.drop 8).take 6; let cBr := clks[14]'(by omega)
  have hSplit : clks = cA ++ cB ++ [cBr] := by
    calc clks = cA ++ clks.drop 8 := (List.take_append_drop 8 clks).symm
      _ = _ := by
        rw [xyzz_drop_cut clks 8 6, xyzz_drop_split1 clks 14 (by omega),
          show clks.drop (14 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [cB, cBr]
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
  have hloA : 0x0edc ≤ (0x0f18#32 + BitVec.ofNat 32 (4 * i) + 0#32).toNat := by
    rw [BitVec.add_zero, haNat]; omega
  have eA : (0x0f18#32 + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (966 + i) := by
    rw [hExA.2.2, haNat, show 4 * (966 + i) / 4 + 0 / 4 = 966 + i by omega]
  have eY : (yBase + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (yBase.toNat / 4 + i) := by
    rw [hExY.2.2, hyNat, show (yBase.toNat + 4 * i) / 4 + 0 / 4 = yBase.toNat / 4 + i by omega]
  have hdec : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
    rw [show 8 - i = (8 - (i + 1)) + 1 by omega, bv32_sub1_ofNat]
  have haNxt : 0x0f18#32 + BitVec.ofNat 32 (4 * i) + 4#32 =
      0x0f18#32 + BitVec.ofNat 32 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, haNat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hyNxt : yBase + BitVec.ofNat 32 (4 * i) + 4#32 = yBase + BitVec.ofNat 32 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hyNat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      BitVec.toNat_ofNat]; omega
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x09bc#32 at hpc; change r8 = m at hx8; change r5 = c at hx5
  change r27 = BitVec.ofNat 32 (8 - i) at hx27
  change r10 = 0x0f18#32 + BitVec.ofNat 32 (4 * i) at hx10
  change r12 = yBase + BitVec.ofNat 32 (4 * i) at hx12
  subst pc0 r8 r5 r27 r10 r12
  let fs0 : XyzzFastState :=
    ⟨0x09bc#32, ⟨r1, r2, r3, r4, c, r6, r7, m, r9, 0x0f18#32 + BitVec.ofNat 32 (4 * i), r11,
      yBase + BitVec.ofNat 32 (4 * i), r13, r14, r15⟩, r26, BitVec.ofNat 32 (8 - i),
      m0, bf0, bf1, bf2, bf3⟩
  have rA := xyzzRun_block_anyClks 0x09bc mnMac8ASteps cA fs0 rfl
    (by simp [cA, mnMac8ASteps, hclks]) rfl hC.2.1
    ⟨⟨hExY.1, hExY.2.1⟩, trivial, trivial, ⟨hExA.1, hExA.2.1⟩, trivial, trivial, trivial, trivial,
      trivial⟩
  let y := m0 (BitVec.ofNat 10 (yBase.toNat / 4 + i)); let acc := m0 (BitVec.ofNat 10 (966 + i))
  let pLo := m * y; let pHi := BitVec.extractLsb' 32 32 (m.zeroExtend 64 * y.zeroExtend 64)
  let x1 := acc + pLo; let k1 : BitVec 32 := if BitVec.ult x1 pLo then 1#32 else 0#32
  let x2 := x1 + c; let k2 : BitVec 32 := if BitVec.ult x2 c then 1#32 else 0#32
  let c' := pHi + k1 + k2
  let fsA : XyzzFastState :=
    ⟨0x09d6#32, ⟨r1, r2, x2, k1, c, r6, r7, m, r9, 0x0f18#32 + BitVec.ofNat 32 (4 * i), r11,
      yBase + BitVec.ofNat 32 (4 * i), k2, pLo, pHi⟩, r26, BitVec.ofNat 32 (8 - i),
      m0, bf0, bf1, bf2, bf3⟩
  have hAeq : execXyzzBlock0 mnMac8ASteps fs0 = fsA :=
    xyzzFastState_eq_mn (execXyzzBlock0_pc mnMac8ASteps 0x09bc fs0 rfl (by decide) (by decide))
      (by have hraw : (execXyzzBlock0 mnMac8ASteps fs0).regs =
            BioRegs.mk r1 r2
              (m0 ((0x0f18#32 + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) +
                m * m0 ((yBase + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) + c)
              (if m0 ((0x0f18#32 + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) +
                m * m0 ((yBase + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) <
                m * m0 ((yBase + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10)
                then 1#32 else 0#32)
              c r6 r7 m r9 (0x0f18#32 + BitVec.ofNat 32 (4 * i)) r11
              (yBase + BitVec.ofNat 32 (4 * i))
              (if m0 ((0x0f18#32 + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) +
                m * m0 ((yBase + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) + c < c
                then 1#32 else 0#32)
              (m * m0 ((yBase + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10))
              (BitVec.extractLsb' 32 32 (m.zeroExtend 64 *
                (m0 ((yBase + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10)).zeroExtend 64)) :=
                  rfl
          rw [hraw, eA, eY]; dsimp only [fsA, x2, x1, acc, y, pLo, pHi, k1, k2]
          simp only [BitVec.ult_iff_lt])
      rfl rfl rfl rfl rfl rfl rfl
  rw [hAeq] at rA
  have rB := xyzzRun_block_anyClks 0x09d6 mnMac8BSteps cB fsA rfl
    (by simp [cB, mnMac8BSteps, hclks]) rfl hC.2.2.1
    ⟨⟨hloA, hExA.1, hExA.2.1⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩
  let fB := execXyzzBlock0 mnMac8BSteps fsA
  have pcB : fB.pc = 0x09e6#32 :=
    execXyzzBlock0_pc mnMac8BSteps 0x09d6 fsA rfl (by decide) (by decide)
  have rBr := xyzzRun_step1 0x09e6 4 (.bne .x27 .x0 0xffffffd6#32) cBr fB pcB
    hC.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have hBrEq : execXyzzOp cBr (.bne .x27 .x0 0xffffffd6#32) 4 fB =
      { fB with pc := if i + 1 = 8 then 0x09ea#32 else 0x09bc#32 } := by
    have hpcEq : (execXyzzOp cBr (.bne .x27 .x0 0xffffffd6#32) 4 fB).pc =
        if i + 1 = 8 then 0x09ea#32 else 0x09bc#32 := by
      rw [exec_bne_pc_mn, pcB, show fB.getR .x27 = BitVec.ofNat 32 (8 - i) + 0xffffffff#32 from rfl,
        show fB.getR .x0 = 0#32 from rfl, hdec]
      by_cases h8 : i + 1 = 8
      · rw [show 8 - (i + 1) = 0 by omega]; simp [h8]
      · rw [bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega))]; simp [h8]
    rw [exec_bne_eq_mn, hpcEq]
  rw [hBrEq] at rBr
  have hmB : fB.mem = fun a => if a == BitVec.ofNat 10 (966 + i) then x2 else m0 a := by
    have hraw : fB.mem = fun a =>
        if a == (0x0f18#32 + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10 then x2 else m0 a :=
          rfl
    rw [hraw, eA]
  have hObsA : blockObs0 0x09bc mnMac8ASteps fs0 = (mnMac8IterObs 0x0f18#32 yBase i).take 8 := by
    have hraw : blockObs0 0x09bc mnMac8ASteps fs0 =
        [ mnLdObs 0x09bc#32 (yBase + BitVec.ofNat 32 (4 * i) + 0#32), mnNsObs 0x09be#32
        , mnNsObs 0x09c2#32, mnLdObs 0x09c6#32 (0x0f18#32 + BitVec.ofNat 32 (4 * i) + 0#32)
        , mnNsObs 0x09ca#32, mnNsObs 0x09cc#32, mnNsObs 0x09d0#32, mnNsObs 0x09d2#32 ] := rfl
    rw [hraw, BitVec.add_zero, BitVec.add_zero]; rfl
  have hObsB : blockObs0 0x09d6 mnMac8BSteps fsA =
      ((mnMac8IterObs 0x0f18#32 yBase i).drop 8).take 6 := by
    have hraw : blockObs0 0x09d6 mnMac8BSteps fsA =
        [ mnStObs 0x09d6#32 (0x0f18#32 + BitVec.ofNat 32 (4 * i) + 0#32), mnNsObs 0x09da#32
        , mnNsObs 0x09de#32, mnNsObs 0x09e0#32, mnNsObs 0x09e2#32, mnNsObs 0x09e4#32 ] := rfl
    rw [hraw, BitVec.add_zero]; rfl
  have hObsBr : fastOpObs 0x09e6#32 (.bne .x27 .x0 0xffffffd6#32) fB = mnNsObs 0x09e6#32 := rfl
  rw [hObsA] at rA; rw [hObsB] at rB; rw [hObsBr] at rBr
  have hfull : XyzzRun mnMac8IterPcs (mnMac8IterObs 0x0f18#32 yBase i) fs0 clks
      { fB with pc := if i + 1 = 8 then 0x09ea#32 else 0x09bc#32 } :=
    xyzzRun_cast ((rA.trans rB).trans rBr)
      (by simp only [mnMac8IterPcs, List.append_assoc])
      (by simp only [mnMac8IterObs, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
            List.drop_zero, List.cons_append, List.nil_append])
      hSplit.symm
  have hBx27 : fB.getR .x27 = BitVec.ofNat 32 (8 - i) + 0xffffffff#32 := rfl
  have hBx10 : fB.getR .x10 = 0x0f18#32 + BitVec.ofNat 32 (4 * i) + 4#32 := rfl
  have hBx12 : fB.getR .x12 = yBase + BitVec.ofNat 32 (4 * i) + 4#32 := rfl
  refine ⟨{ fB with pc := if i + 1 = 8 then 0x09ea#32 else 0x09bc#32 }, c', hfull, rfl,
    (rfl : fB.getR .x8 = m), (rfl : fB.getR .x5 = c'), hBx27.trans hdec, hBx10.trans haNxt,
    hBx12.trans hyNxt, (rfl : fB.getR .x1 = r1), (rfl : fB.getR .x2 = r2),
    (rfl : fB.getR .x7 = r7), (rfl : fB.getR .x9 = r9), (rfl : fB.getR .x26 = r26), ?_,
    ⟨(rfl : fB.f0 = bf0), (rfl : fB.f1 = bf1), (rfl : fB.f2 = bf2), (rfl : fB.f3 = bf3)⟩,
    fun a hne => by change fB.mem a = m0 a; rw [hmB]; simp [beq_false_of_ne hne]⟩
  change (fB.mem (BitVec.ofNat 10 (966 + i))).toNat + 2 ^ 32 * c'.toNat = _
  rw [hmB]; simp only [beq_self_eq_true, ↓reduceIte]; exact mnMac_step_exact acc m y c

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
  let cPre := clks.take 2; let cLp := (clks.drop 2).take 120; let cRt := clks[122]'(by omega)
  have hSplit : clks = cPre ++ cLp ++ [cRt] := by
    calc clks = cPre ++ clks.drop 2 := (List.take_append_drop 2 clks).symm
      _ = _ := by
        rw [xyzz_drop_cut clks 2 120, xyzz_drop_split1 clks 122 (by omega),
          show clks.drop (122 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [cLp, cRt]
  have hC := modNMac_certs
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x09b8#32 at hpc; change r10 = 0x0f18#32 at hx10; change r12 = yBase at hx12
  change r8 = m at hx8; change r26 = tgt at hx26; subst pc0 r10 r12 r8 r26
  let fs0 : XyzzFastState :=
    ⟨0x09b8#32, ⟨r1, r2, r3, r4, r5, r6, r7, m, r9, 0x0f18#32, r11, yBase, r13, r14, r15⟩,
      tgt, r27, m0, bf0, bf1, bf2, bf3⟩
  have rPre := xyzzRun_block_anyClks 0x09b8 mnMac8PreSteps cPre fs0 rfl
    (by simp [cPre, mnMac8PreSteps, hclks]) rfl hC.1 ⟨trivial, trivial, trivial⟩
  let f1 := execXyzzBlock0 mnMac8PreSteps fs0
  obtain ⟨f2, c', rLp, pc2, _, x5_2, _, _, _, x1_2, x2_2, x7_2, x9_2, x26_2, hInv, ff2, hpr⟩ :=
    mn_mac8_loop hyAl hyHi hyDisj 8 (by decide) (fs := f1) (m := m) (clks := cLp)
      (execXyzzBlock0_pc mnMac8PreSteps 0x09b8 fs0 rfl (by decide) (by decide))
      rfl (BitVec.zero_add 0#32) (BitVec.zero_add 8#32) rfl rfl (by simp [cLp, hclks])
  simp only [↓reduceIte] at pc2
  have x1_2' : f2.getR .x1 = r1 := x1_2.trans (rfl : f1.getR .x1 = r1)
  have x2_2' : f2.getR .x2 = r2 := x2_2.trans (rfl : f1.getR .x2 = r2)
  have x7_2' : f2.getR .x7 = r7 := x7_2.trans (rfl : f1.getR .x7 = r7)
  have x9_2' : f2.getR .x9 = r9 := x9_2.trans (rfl : f1.getR .x9 = r9)
  have x26_2' : f2.getR .x26 = tgt := x26_2.trans (rfl : f1.getR .x26 = tgt)
  have h1f0 : f1.f0 = bf0 := rfl; have h1f1 : f1.f1 = bf1 := rfl
  have h1f2 : f1.f2 = bf2 := rfl; have h1f3 : f1.f3 = bf3 := rfl
  dsimp only [FifosEq] at ff2; rw [h1f0, h1f1, h1f2, h1f3] at ff2
  have h1m : f1.mem = m0 := rfl; rw [h1m] at hInv hpr
  have rRt := xyzzRun_jr_eq (r := .x26) (tgt := tgt) (clk := cRt) pc2 x26_2' hret hC.2.2.2.2.1
  have hObsPre : blockObs0 0x09b8 mnMac8PreSteps fs0 = [mnNsObs 0x09b8#32, mnNsObs 0x09ba#32] := rfl
  have hfull : XyzzRun mnMac8Pcs (mnMac8Obs 0x0f18#32 yBase) fs0 clks { f2 with pc := tgt } :=
    xyzzRun_cast ((rPre.trans rLp).trans rRt)
      (by simp only [mnMac8Pcs, List.append_assoc])
      (by rw [hObsPre]; simp only [mnMac8Obs, mnNsObs, List.cons_append, List.nil_append])
      hSplit.symm
  exact ⟨{ f2 with pc := tgt }, c', hfull, rfl, x5_2, x1_2', x2_2', x7_2', x9_2', hInv, ff2, hpr⟩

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
    rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, bf0, bf1, bf2, bf3⟩
    change pc0 = 0x0156#32 at hpc; change r10 = 0x0f18#32 at hx10; change r11 = 0x0f1c#32 at hx11
    change r1 = ra at hra; subst pc0 r10 r11 r1
    let fs0 : XyzzFastState :=
      ⟨0x0156#32, ⟨ra, r2, r3, r4, r5, r6, r7, r8, r9, 0x0f18#32, 0x0f1c#32, r12, r13, r14, r15⟩,
        r26, r27, m0, bf0, bf1, bf2, bf3⟩
    have rLi := xyzzRun_step1 0x0156 2 (.addi .x12 .x0 8#32) c0 fs0 rfl hC.1
      (fun _ _ _ h => by cases h) trivial
    let f0 := execXyzzOp c0 (.addi .x12 .x0 8#32) 2 fs0
    have hLoop : ∀ k : Nat, k ≤ 8 →
        ∀ {csK : List (BitVec 30)}, csK.length = 6 * k →
        ∃ fk : XyzzFastState,
          XyzzRun ((List.range k).flatMap fun _ =>
              [0x0158#32, 0x015a#32, 0x015c#32, 0x015e#32, 0x0160#32, 0x0162#32])
            ((List.range k).flatMap fun i =>
              [ mnLdObs 0x0158#32 (0x0f1c#32 + BitVec.ofNat 32 (4 * i))
              , mnStObs 0x015a#32 (0x0f18#32 + BitVec.ofNat 32 (4 * i))
              , mnNsObs 0x015c#32, mnNsObs 0x015e#32, mnNsObs 0x0160#32, mnNsObs 0x0162#32 ])
            f0 csK fk ∧
          fk.pc = (if k = 8 then 0x0164#32 else 0x0158#32) ∧
          fk.getR .x10 = 0x0f18#32 + BitVec.ofNat 32 (4 * k) ∧
          fk.getR .x11 = 0x0f1c#32 + BitVec.ofNat 32 (4 * k) ∧
          fk.getR .x12 = BitVec.ofNat 32 (8 - k) ∧
          fk.getR .x1 = ra ∧ fk.getR .x2 = r2 ∧ fk.getR .x7 = r7 ∧ fk.getR .x9 = r9 ∧
          memReadWords fk.mem 966 k = memReadWords m0 967 k ∧
          FifosEq fk fs0 ∧ MemPresOutside 966 (966 + k) fk.mem m0 := by
      intro k hk
      induction k with
      | zero =>
        intro csK hL
        cases csK with
        | cons _ _ => simp at hL
        | nil =>
          exact ⟨f0, XyzzRun.refl f0, by change (0x0156#32 + 2#32) &&& ~~~1#32 = 0x0158#32; decide,
            (BitVec.add_zero 0x0f18#32).symm, (BitVec.add_zero 0x0f1c#32).symm,
            BitVec.zero_add 8#32, (rfl : f0.getR .x1 = ra), (rfl : f0.getR .x2 = r2),
            (rfl : f0.getR .x7 = r7), (rfl : f0.getR .x9 = r9), rfl,
            ⟨(rfl : f0.f0 = bf0), (rfl : f0.f1 = bf1), (rfl : f0.f2 = bf2), (rfl : f0.f3 = bf3)⟩,
            MemPresOutside.refl _ _ _⟩
      | succ k ih =>
        intro csK hL
        let cPre := csK.take (6 * k); let cBody := (csK.drop (6 * k)).take 5
        let cBr := csK[6 * k + 5]'(by omega)
        have hSp : csK = cPre ++ cBody ++ [cBr] := by
          calc csK = cPre ++ csK.drop (6 * k) := (List.take_append_drop (6 * k) csK).symm
            _ = _ := by
              rw [xyzz_drop_cut csK (6 * k) 5, xyzz_drop_split1 csK (6 * k + 5) (by omega),
                show csK.drop (6 * k + 5 + 1) = [] from List.drop_eq_nil_of_le (by omega),
                List.append_nil]; simp [cBody, cBr]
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
        have hloD : 0x0edc ≤ (0x0f18#32 + BitVec.ofNat 32 (4 * k) + 0#32).toNat := by
          rw [BitVec.add_zero, hdN]; omega
        have eD : (0x0f18#32 + BitVec.ofNat 32 (4 * k) + 0#32).extractLsb' 2 10 =
            BitVec.ofNat 10 (966 + k) := by
          rw [hExD.2.2, hdN, show 4 * (966 + k) / 4 + 0 / 4 = 966 + k by omega]
        have eS : (0x0f1c#32 + BitVec.ofNat 32 (4 * k) + 0#32).extractLsb' 2 10 =
            BitVec.ofNat 10 (967 + k) := by
          rw [hExS.2.2, hsN, show 4 * (967 + k) / 4 + 0 / 4 = 967 + k by omega]
        have hdec : BitVec.ofNat 32 (8 - k) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (k + 1)) := by
          rw [show 8 - k = (8 - (k + 1)) + 1 by omega, bv32_sub1_ofNat]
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
        have hSrcRead : fk.mem (BitVec.ofNat 10 (967 + k)) = m0 (BitVec.ofNat 10 (967 + k)) :=
          hprK _ (by rw [BitVec.toNat_ofNat]; omega)
        rcases fk with ⟨pck_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
          q26, q27, mk, qf0, qf1, qf2, qf3⟩
        change pck_ = 0x0158#32 at pck; change q10 = 0x0f18#32 + BitVec.ofNat 32 (4 * k) at x10k
        change q11 = 0x0f1c#32 + BitVec.ofNat 32 (4 * k) at x11k
        change q12 = BitVec.ofNat 32 (8 - k) at x12k; change q1 = ra at x1k; change q2 = r2 at x2k
        change q7 = r7 at x7k; change q9 = r9 at x9k; subst pck_ q10 q11 q12 q1 q2 q7 q9
        let fk' : XyzzFastState :=
          ⟨0x0158#32, ⟨ra, r2, q3, q4, q5, q6, r7, q8, r9, 0x0f18#32 + BitVec.ofNat 32 (4 * k),
            0x0f1c#32 + BitVec.ofNat 32 (4 * k), BitVec.ofNat 32 (8 - k), q13, q14, q15⟩,
            q26, q27, mk, qf0, qf1, qf2, qf3⟩
        have rBd := xyzzRun_block_anyClks 0x0158 copyWBodySteps cBody fk' rfl
          (by dsimp only [cBody]; rw [List.length_take, List.length_drop,
              hL]; simp [copyWBodySteps]; omega)
          rfl hC.2.1 ⟨⟨hExS.1, hExS.2.1⟩, ⟨hloD, hExD.1, hExD.2.1⟩, trivial, trivial, trivial,
            trivial⟩
        let fb := execXyzzBlock0 copyWBodySteps fk'
        have pcb : fb.pc = 0x0162#32 :=
          execXyzzBlock0_pc copyWBodySteps 0x0158 fk' rfl (by decide) (by decide)
        have rBr := xyzzRun_step1 0x0162 2 (.bne .x12 .x0 0xfffffff6#32) cBr fb pcb
          hC.2.2.1 (fun _ _ _ h => by cases h) trivial
        have hBrEq : execXyzzOp cBr (.bne .x12 .x0 0xfffffff6#32) 2 fb =
            { fb with pc := if k + 1 = 8 then 0x0164#32 else 0x0158#32 } := by
          have hpcEq : (execXyzzOp cBr (.bne .x12 .x0 0xfffffff6#32) 2 fb).pc =
              if k + 1 = 8 then 0x0164#32 else 0x0158#32 := by
            rw [exec_bne_pc_mn, pcb,
              show fb.getR .x12 = BitVec.ofNat 32 (8 - k) + 0xffffffff#32 from rfl,
              show fb.getR .x0 = 0#32 from rfl, hdec]
            by_cases h8 : k + 1 = 8
            · rw [show 8 - (k + 1) = 0 by omega]; simp [h8]
            · rw [bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega))]; simp [h8]
          rw [exec_bne_eq_mn, hpcEq]
        rw [hBrEq] at rBr
        have mb : fb.mem = fun a => if a == BitVec.ofNat 10 (966 + k) then
            m0 (BitVec.ofNat 10 (967 + k)) else mk a := by
          have hraw : fb.mem = fun a =>
              if a == (0x0f18#32 + BitVec.ofNat 32 (4 * k) + 0#32).extractLsb' 2 10
              then mk ((0x0f1c#32 + BitVec.ofNat 32 (4 * k) + 0#32).extractLsb' 2 10) else mk a :=
                rfl
          have hsr : mk (BitVec.ofNat 10 (967 + k)) = m0 (BitVec.ofNat 10 (967 + k)) := hSrcRead
          rw [hraw, eD, eS, hsr]
        have hObsBd : blockObs0 0x0158 copyWBodySteps fk' =
            [ mnLdObs 0x0158#32 (0x0f1c#32 + BitVec.ofNat 32 (4 * k))
            , mnStObs 0x015a#32 (0x0f18#32 + BitVec.ofNat 32 (4 * k))
            , mnNsObs 0x015c#32, mnNsObs 0x015e#32, mnNsObs 0x0160#32 ] := by
          have hraw : blockObs0 0x0158 copyWBodySteps fk' =
              [ mnLdObs 0x0158#32 (0x0f1c#32 + BitVec.ofNat 32 (4 * k) + 0#32)
              , mnStObs 0x015a#32 (0x0f18#32 + BitVec.ofNat 32 (4 * k) + 0#32)
              , mnNsObs 0x015c#32, mnNsObs 0x015e#32, mnNsObs 0x0160#32 ] := rfl
          rw [hraw, BitVec.add_zero, BitVec.add_zero]
        have hObsBr : fastOpObs 0x0162#32 (.bne .x12 .x0 0xfffffff6#32) fb = mnNsObs 0x0162#32 :=
          rfl
        rw [hObsBd] at rBd; rw [hObsBr] at rBr
        have hRdNext : memReadWords fb.mem 966 (k + 1) = memReadWords m0 967 (k + 1) := by
          have hApp : ∀ (m : BitVec 10 → BitVec 32) (b l : Nat),
              memReadWords m b (l + 1) = memReadWords m b l ++ [m (BitVec.ofNat 10 (b + l))] := by
            intro m b l; induction l generalizing b with
            | zero => rfl
            | succ j ihj =>
              change m (BitVec.ofNat 10 b) :: memReadWords m (b + 1) (j + 1) = _
              rw [ihj (b + 1), show b + 1 + j = b + (j + 1) by omega]; rfl
          rw [hApp fb.mem 966 k, hApp m0 967 k]; congr 1
          · rw [← hRdK]
            exact memReadWords_congr_mn fun j hj => by
              rw [mb]
              have hne : BitVec.ofNat 10 (966 + j) ≠ BitVec.ofNat 10 (966 + k) := fun h => by
                have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
              simp [beq_false_of_ne hne]
          · rw [mb]; simp
        have hrun : XyzzRun ((List.range (k + 1)).flatMap fun _ =>
              [0x0158#32, 0x015a#32, 0x015c#32, 0x015e#32, 0x0160#32, 0x0162#32])
            ((List.range (k + 1)).flatMap fun i =>
              [ mnLdObs 0x0158#32 (0x0f1c#32 + BitVec.ofNat 32 (4 * i))
              , mnStObs 0x015a#32 (0x0f18#32 + BitVec.ofNat 32 (4 * i))
              , mnNsObs 0x015c#32, mnNsObs 0x015e#32, mnNsObs 0x0160#32, mnNsObs 0x0162#32 ])
            f0 csK { fb with pc := if k + 1 = 8 then 0x0164#32 else 0x0158#32 } :=
          xyzzRun_cast ((rk.trans rBd).trans rBr)
            (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                  List.append_nil]
                simp only [blockPcs, copyWBodySteps, List.append_assoc, List.cons_append,
                  List.nil_append])
            (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                  List.append_nil]
                simp only [List.append_assoc, List.cons_append, List.nil_append])
            hSp.symm
        have hbx10 : fb.getR .x10 = 0x0f18#32 + BitVec.ofNat 32 (4 * k) + 4#32 := rfl
        have hbx11 : fb.getR .x11 = 0x0f1c#32 + BitVec.ofNat 32 (4 * k) + 4#32 := rfl
        have hbx12 : fb.getR .x12 = BitVec.ofNat 32 (8 - k) + 0xffffffff#32 := rfl
        have hfb_f : FifosEq fb fk' :=
          ⟨(rfl : fb.f0 = qf0), (rfl : fb.f1 = qf1), (rfl : fb.f2 = qf2), (rfl : fb.f3 = qf3)⟩
        refine ⟨{ fb with pc := if k + 1 = 8 then 0x0164#32 else 0x0158#32 }, hrun, rfl,
          hbx10.trans hdNxt, hbx11.trans hsNxt, hbx12.trans hdec,
          (rfl : fb.getR .x1 = ra), (rfl : fb.getR .x2 = r2), (rfl : fb.getR .x7 = r7),
          (rfl : fb.getR .x9 = r9), hRdNext, fifosEq_trans_mn hfb_f ffk, fun a ha => ?_⟩
        have hne : a ≠ BitVec.ofNat 10 (966 + k) := fun h => by
          subst h; rw [BitVec.toNat_ofNat] at ha; omega
        change fb.mem a = m0 a; rw [mb]
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact hprK a (by omega)
    have hcsLen : cs.length = 49 := by omega
    let cLp := cs.take 48; let cRt := cs[48]'(by omega)
    have hSp : cs = cLp ++ [cRt] := by
      rw [← List.take_append_drop 48 cs, xyzz_drop_split1 cs 48 (by omega),
        show cs.drop (48 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
    obtain ⟨f8, rLp, pc8, _, _, _, x1_8, x2_8, x7_8, x9_8, hRd8, ff8, hpr8⟩ :=
      hLoop 8 (by decide) (csK := cLp) (by dsimp only [cLp]; rw [List.length_take, hcsLen]; omega)
    simp only [↓reduceIte] at pc8
    have rRt := xyzzRun_jr_eq (r := .x1) (tgt := ra) (clk := cRt) pc8 x1_8 hret hC.2.2.2
    have hLiO : fastOpObs 0x0156#32 (.addi .x12 .x0 8#32) fs0 = mnNsObs 0x0156#32 := rfl
    rw [hLiO] at rLi
    have hfull : XyzzRun copyW8Pcs (copyW8Obs 0x0f18#32 0x0f1c#32) fs0 (c0 :: cs)
        { f8 with pc := ra } :=
      xyzzRun_cast (rLi.trans (rLp.trans rRt))
        (by simp only [copyW8Pcs, copyWPcs, List.cons_append, List.nil_append])
        (by simp only [copyW8Obs, copyWObs, mnLdObs, mnStObs, mnNsObs, List.cons_append,
              List.nil_append])
        (by rw [hSp]; rfl)
    exact ⟨{ f8 with pc := ra }, hfull, rfl, x1_8, x2_8, x7_8, x9_8, hRd8, ff8, hpr8⟩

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
  let cS1 := clks.take 6; let cJM1 := clks[6]'(by omega); let cM1 := (clks.drop 7).take 123
  let cMA := (clks.drop 130).take 4; let cMB := (clks.drop 134).take 6; let cJM2 :=
    clks[140]'(by omega)
  have hSplit : clks = cS1 ++ [cJM1] ++ cM1 ++ cMA ++ cMB ++ [cJM2] := by
    calc clks = cS1 ++ clks.drop 6 := (List.take_append_drop 6 clks).symm
      _ = _ := by
        rw [xyzz_drop_split1 clks 6 (by omega), xyzz_drop_cut clks 7 123,
          xyzz_drop_cut clks 130 4, xyzz_drop_cut clks 134 6, xyzz_drop_split1 clks 140 (by omega),
          show clks.drop (140 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [cJM1, cM1, cMA, cMB, cJM2]
  have hC := modNMac_certs
  have haNat : (aPtr + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat = aPtr.toNat + 4 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hExA := bv32_aligned_extract
    (show (aPtr + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat % 4 = 0 by rw [haNat]; omega)
    (off := 0) (by decide) (by rw [haNat]; omega)
  have eA : (aPtr + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (aPtr.toNat / 4 + i) := by
    rw [hExA.2.2, haNat, show (aPtr.toNat + 4 * i) / 4 + 0 / 4 = aPtr.toNat / 4 + i by omega]
  have haNxt : aPtr + BitVec.ofNat 32 (4 * i) + 4#32 = aPtr + BitVec.ofNat 32 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, haNat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      BitVec.toNat_ofNat]; omega
  have haVal : fs.mem (BitVec.ofNat 10 (aPtr.toNat / 4 + i)) = ai :=
    hpres _ (by rw [BitVec.toNat_ofNat]; omega)
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, mf, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x0a14#32 at hpc; change r2 = 0x0f18#32 at hsp
  change r9 = BitVec.ofNat 32 (8 - i) at hx9; subst pc0 r2 r9
  let fs0 : XyzzFastState :=
    ⟨0x0a14#32, ⟨r1, 0x0f18#32, r3, r4, r5, r6, r7, r8, BitVec.ofNat 32 (8 - i), r10,
      r11, r12, r13, r14, r15⟩, r26, r27, mf, bf0, bf1, bf2, bf3⟩
  have hm60' : mf 981#10 = aPtr + BitVec.ofNat 32 (4 * i) := hm60
  have hm40' : mf 976#10 = bPtr := hm40
  have hm48' : mf 978#10 = 0xee00bc4f#32 := hm48
  have haVal' : mf (BitVec.ofNat 10 (aPtr.toNat / 4 + i)) = ai := haVal
  have hS := mnSlots
  have rS1 := xyzzRun_block_anyClks 0x0a14 mnOutS1Steps cS1 fs0 rfl
    (by simp [cS1, mnOutS1Steps, hclks]) rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨⟨hS.2.2.2.2.2.2.1.2.1, hS.2.2.2.2.2.2.1.2.2.1⟩,
     ⟨by change (mf ((0x0f18#32 + 0x3c#32).extractLsb' 2 10) + 0#32).toNat < 0x1000
         rw [hS.2.2.2.2.2.2.1.2.2.2, hm60']; exact hExA.1,
      by change (mf ((0x0f18#32 + 0x3c#32).extractLsb' 2 10) + 0#32).extractLsb' 0 2 = 0#2
         rw [hS.2.2.2.2.2.2.1.2.2.2, hm60']; exact hExA.2.1⟩,
     trivial,
     ⟨hS.2.2.2.2.2.2.1.1, hS.2.2.2.2.2.2.1.2.1, hS.2.2.2.2.2.2.1.2.2.1⟩,
     ⟨hS.2.2.2.1.2.1, hS.2.2.2.1.2.2.1⟩, trivial, trivial⟩
  let fS1 := execXyzzBlock0 mnOutS1Steps fs0
  have mS1 : fS1.mem = fun a =>
    if a == 981#10 then aPtr + BitVec.ofNat 32 (4 * (i + 1)) else mf a := by
    have hraw : fS1.mem = fun a =>
        if a == (0x0f18#32 + 0x3c#32).extractLsb' 2 10
        then mf ((0x0f18#32 + 0x3c#32).extractLsb' 2 10) + 4#32 else mf a := rfl
    rw [hraw, hS.2.2.2.2.2.2.1.2.2.2, hm60', haNxt]
  have hS1x8 : fS1.getR .x8 = ai := by
    have hraw : fS1.getR .x8 =
        mf ((mf ((0x0f18#32 + 0x3c#32).extractLsb' 2 10) + 0#32).extractLsb' 2 10) := rfl
    rw [hraw, hS.2.2.2.2.2.2.1.2.2.2, hm60', eA, haVal']
  have hS1x12 : fS1.getR .x12 = bPtr := by
    have hraw : fS1.getR .x12 = fS1.mem ((0x0f18#32 + 0x28#32).extractLsb' 2 10) := rfl
    rw [hraw, hS.2.2.2.1.2.2.2, mS1]
    change (if false = true then _ else mf 976#10) = bPtr; exact hm40'
  have hObsS1 : blockObs0 0x0a14 mnOutS1Steps fs0 =
      [ mnLdObs 0x0a14#32 (0x0f18#32 + 60#32), mnLdObs 0x0a16#32 (aPtr + BitVec.ofNat 32 (4 * i))
      , mnNsObs 0x0a18#32, mnStObs 0x0a1a#32 (0x0f18#32 + 60#32)
      , mnLdObs 0x0a1c#32 (0x0f18#32 + 40#32), mnNsObs 0x0a1e#32 ] := by
    have hraw : blockObs0 0x0a14 mnOutS1Steps fs0 =
        [ mnLdObs 0x0a14#32 (0x0f18#32 + 0x3c#32)
        , mnLdObs 0x0a16#32 (mf ((0x0f18#32 + 0x3c#32).extractLsb' 2 10) + 0#32)
        , mnNsObs 0x0a18#32, mnStObs 0x0a1a#32 (0x0f18#32 + 0x3c#32)
        , mnLdObs 0x0a1c#32 (0x0f18#32 + 0x28#32), mnNsObs 0x0a1e#32 ] := rfl
    rw [hraw, hS.2.2.2.2.2.2.1.2.2.2, hm60', BitVec.add_zero]
  obtain ⟨fJM1, rJM1, pcJM1, x26_JM1, x2_JM1, _, x8_JM1, x9_JM1, x10_JM1, x12_JM1, ffJM1, mJM1⟩ :=
    jal_x26_mn (fs := fS1) (pc := 0x0a20) (tgt := 0x09b8#32) (ret := 0x0a24#32) (clk := cJM1)
      (execXyzzBlock0_pc mnOutS1Steps 0x0a14 fs0 rfl (by decide) (by decide))
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
  obtain ⟨fM1, c1v, rM1, pcM1, x5_M1, _, x2_M1, _, x9_M1, hMac1, ffM1, hprM1⟩ :=
    xyzz_mn_mac8_spec (fs := fJM1) (clks := cM1) pcJM1
      (x10_JM1.trans (BitVec.zero_add 0x0f18#32)) (x12_JM1.trans hS1x12) (x8_JM1.trans hS1x8)
      x26_JM1 hbAl hbHi (Or.inr (by omega)) (validRetPc_of_check mnRetPcs_ok (by simp))
      (by simp [cM1, hclks])
  have hS1f : FifosEq fS1 fs0 :=
    ⟨(rfl : fS1.f0 = bf0), (rfl : fS1.f1 = bf1), (rfl : fS1.f2 = bf2), (rfl : fS1.f3 = bf3)⟩
  have hM1f : FifosEq fM1 fs0 := fifosEq_trans_mn ffM1 (fifosEq_trans_mn ffJM1 hS1f)
  have x2_M1' : fM1.getR .x2 = 0x0f18#32 := x2_M1.trans (x2_JM1.trans (rfl : fS1.getR .x2 = _))
  have x9_M1' : fM1.getR .x9 = BitVec.ofNat 32 (8 - i) :=
    x9_M1.trans (x9_JM1.trans (rfl : fS1.getR .x9 = _))
  have hm974_M1 : fM1.mem 974#10 = top0 := by
    rw [hprM1 974#10 (by decide), mJM1, mS1]; rfl
  let top1 := top0 + c1v; let ov1 : BitVec 32 := if BitVec.ult top1 c1v then 1#32 else 0#32
  rcases fM1 with ⟨pcM1_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, mq1, qf0, qf1, qf2, qf3⟩
  change pcM1_ = 0x0a24#32 at pcM1; change q2 = 0x0f18#32 at x2_M1'
  change q9 = BitVec.ofNat 32 (8 - i) at x9_M1'; change q5 = c1v at x5_M1
  subst pcM1_ q2 q9 q5
  let fM1' : XyzzFastState :=
    ⟨0x0a24#32, ⟨q1, 0x0f18#32, q3, q4, c1v, q6, q7, q8, BitVec.ofNat 32 (8 - i), q10,
      q11, q12, q13, q14, q15⟩, q26, q27, mq1, qf0, qf1, qf2, qf3⟩
  have hm974_M1' : mq1 974#10 = top0 := hm974_M1
  have rMA := xyzzRun_block_anyClks 0x0a24 mnOutMidASteps cMA fM1' rfl
    (by simp [cMA, mnOutMidASteps, hclks]) rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨⟨hS.2.1.2.1, hS.2.1.2.2.1⟩, trivial, trivial,
     ⟨hS.2.1.1, hS.2.1.2.1, hS.2.1.2.2.1⟩, trivial⟩
  let fMA := execXyzzBlock0 mnOutMidASteps fM1'
  have mMA : fMA.mem = fun a => if a == 974#10 then top1 else mq1 a := by
    have hraw : fMA.mem = fun a =>
        if a == (0x0f18#32 + 0x20#32).extractLsb' 2 10
        then mq1 ((0x0f18#32 + 0x20#32).extractLsb' 2 10) + c1v else mq1 a := rfl
    rw [hraw, hS.2.1.2.2.2, hm974_M1']
  have x7_MA : fMA.getR .x7 = ov1 := by
    have hraw : fMA.getR .x7 =
        if mq1 ((0x0f18#32 + 0x20#32).extractLsb' 2 10) + c1v < c1v then 1#32 else 0#32 := rfl
    rw [hraw, hS.2.1.2.2.2, hm974_M1']; dsimp only [ov1, top1]; simp only [BitVec.ult_iff_lt]
  have pcMA : fMA.pc = 0x0a2e#32 :=
    execXyzzBlock0_pc mnOutMidASteps 0x0a24 fM1' rfl (by decide) (by decide)
  have x2_MA : fMA.getR .x2 = 0x0f18#32 := rfl
  have x9_MA : fMA.getR .x9 = BitVec.ofNat 32 (8 - i) := rfl
  have hMA_f : FifosEq fMA fM1' :=
    ⟨(rfl : fMA.f0 = qf0), (rfl : fMA.f1 = qf1), (rfl : fMA.f2 = qf2), (rfl : fMA.f3 = qf3)⟩
  obtain ⟨fMAv, hfMAeq⟩ : ∃ s, execXyzzBlock0 mnOutMidASteps fM1' = s := ⟨_, rfl⟩
  rw [hfMAeq] at rMA
  have pcMA' : fMAv.pc = 0x0a2e#32 := hfMAeq ▸ pcMA
  have x2_MA' : fMAv.getR .x2 = 0x0f18#32 := hfMAeq ▸ x2_MA
  have x9_MA' : fMAv.getR .x9 = BitVec.ofNat 32 (8 - i) := hfMAeq ▸ x9_MA
  have x7_MA' : fMAv.getR .x7 = ov1 := hfMAeq ▸ x7_MA
  have mMA' : fMAv.mem = fun a => if a == 974#10 then top1 else mq1 a := hfMAeq ▸ mMA
  have hMA_f' : FifosEq fMAv fM1' := hfMAeq ▸ hMA_f
  rcases fMAv with ⟨pcMA_, ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩,
    p26, p27, mpA, pf0, pf1, pf2, pf3⟩
  change pcMA_ = 0x0a2e#32 at pcMA'; change p2 = 0x0f18#32 at x2_MA'
  change p9 = BitVec.ofNat 32 (8 - i) at x9_MA'; change p7 = ov1 at x7_MA'
  change mpA = fun a => if a == 974#10 then top1 else mq1 a at mMA'
  subst pcMA_ p2 p9 p7 mpA
  let fMA' : XyzzFastState :=
    ⟨0x0a2e#32, ⟨p1, 0x0f18#32, p3, p4, p5, p6, ov1, p8, BitVec.ofNat 32 (8 - i), p10,
      p11, p12, p13, p14, p15⟩, p26, p27, fun a => if a == 974#10 then top1 else mq1 a,
      pf0, pf1, pf2, pf3⟩
  have hMA_f : FifosEq fMA' fM1' := hMA_f'
  have rMA' : XyzzRun (blockPcs 0x0a24 mnOutMidASteps) (blockObs0 0x0a24 mnOutMidASteps fM1')
      fM1' cMA fMA' := rMA
  have rMB := xyzzRun_block_anyClks 0x0a2e mnOutMidBSteps cMB fMA' rfl
    (by simp [cMB, mnOutMidBSteps, hclks]) rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨⟨hS.1.1, hS.1.2.1⟩, ⟨hS.2.2.2.2.2.1.2.1, hS.2.2.2.2.2.1.2.2.1⟩,
     trivial, trivial, trivial, trivial, trivial⟩
  let fMB := execXyzzBlock0 mnOutMidBSteps fMA'
  have hm978_MA : mq1 978#10 = 0xee00bc4f#32 := by
    change fM1'.mem 978#10 = _; rw [hprM1 978#10 (by decide), mJM1, mS1]; exact hm48'
  let qWord := mq1 966#10 * 0xee00bc4f#32
  have x8_MB : fMB.getR .x8 = qWord := by
    have hraw : fMB.getR .x8 =
        fMA'.mem ((0x0f18#32 + 0#32).extractLsb' 2 10) *
        fMA'.mem ((0x0f18#32 + 0x30#32).extractLsb' 2 10) := rfl
    rw [hraw, hS.1.2.2, hS.2.2.2.2.2.1.2.2.2]
    change (if (966#10 == 974#10) = true then top1 else mq1 966#10) *
      (if (978#10 == 974#10) = true then top1 else mq1 978#10) = qWord
    rw [show (966#10 == 974#10) = false by decide, show (978#10 == 974#10) = false by decide]
    change mq1 966#10 * mq1 978#10 = qWord; rw [hm978_MA]
  obtain ⟨fJM2, rJM2, pcJM2, x26_JM2, x2_JM2, x7_JM2, x8_JM2, x9_JM2, x10_JM2, x12_JM2, ffJM2,
    mJM2⟩ :=
    jal_x26_mn (fs := fMB) (pc := 0x0a40) (tgt := 0x09b8#32) (ret := 0x0a44#32) (clk := cJM2)
      (execXyzzBlock0_pc mnOutMidBSteps 0x0a2e fMA' rfl (by decide) (by decide))
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
  have hObsMA : blockObs0 0x0a24 mnOutMidASteps fM1' =
      [ mnLdObs 0x0a24#32 (0x0f18#32 + 32#32), mnNsObs 0x0a26#32, mnNsObs 0x0a28#32
      , mnStObs 0x0a2c#32 (0x0f18#32 + 32#32) ] := rfl
  have hObsMB : blockObs0 0x0a2e mnOutMidBSteps fMA' =
      [ mnLdObs 0x0a2e#32 0x0f18#32, mnLdObs 0x0a30#32 (0x0f18#32 + 48#32), mnNsObs 0x0a32#32
      , mnNsObs 0x0a36#32, mnNsObs 0x0a3a#32, mnNsObs 0x0a3e#32 ] := by
    have hraw : blockObs0 0x0a2e mnOutMidBSteps fMA' =
        [ mnLdObs 0x0a2e#32 (0x0f18#32 + 0#32), mnLdObs 0x0a30#32 (0x0f18#32 + 0x30#32)
        , mnNsObs 0x0a32#32, mnNsObs 0x0a36#32, mnNsObs 0x0a3a#32, mnNsObs 0x0a3e#32 ] := rfl
    rw [hraw, BitVec.add_zero]
  have hRun1 : XyzzRun (blockPcs 0x0a14 mnOutS1Steps ++ [0x0a20#32] ++ mnMac8Pcs ++
        blockPcs 0x0a24 mnOutMidASteps ++ blockPcs 0x0a2e mnOutMidBSteps ++ [0x0a40#32])
      ([ mnLdObs 0x0a14#32 (0x0f18#32 + 60#32), mnLdObs 0x0a16#32 (aPtr + BitVec.ofNat 32 (4 * i))
       , mnNsObs 0x0a18#32, mnStObs 0x0a1a#32 (0x0f18#32 + 60#32)
       , mnLdObs 0x0a1c#32 (0x0f18#32 + 40#32), mnNsObs 0x0a1e#32, mnNsObs 0x0a20#32 ] ++
        mnMac8Obs 0x0f18#32 bPtr ++
        [ mnLdObs 0x0a24#32 (0x0f18#32 + 32#32), mnNsObs 0x0a26#32, mnNsObs 0x0a28#32
        , mnStObs 0x0a2c#32 (0x0f18#32 + 32#32), mnLdObs 0x0a2e#32 0x0f18#32
        , mnLdObs 0x0a30#32 (0x0f18#32 + 48#32), mnNsObs 0x0a32#32, mnNsObs 0x0a36#32
        , mnNsObs 0x0a3a#32, mnNsObs 0x0a3e#32, mnNsObs 0x0a40#32 ]) fs0 clks fJM2 :=
    xyzzRun_cast (((((rS1.trans rJM1).trans rM1).trans rMA').trans rMB).trans rJM2)
      (by simp only [List.append_assoc])
      (by rw [hObsS1, hObsMA, hObsMB]; simp only [List.append_assoc, List.cons_append,
          List.nil_append])
      hSplit.symm
  have mJM2' : fJM2.mem = fun a => if a == 974#10 then top1 else mq1 a :=
    mJM2.trans (rfl : fMB.mem = fun a => if a == 974#10 then top1 else mq1 a)
  have hBMem : memReadWords fJM1.mem (bPtr.toNat / 4) 8 = memReadWords m0 (bPtr.toNat / 4) 8 :=
    memReadWords_congr_mn fun j hj => by
      rw [mJM1, mS1]
      have hne : BitVec.ofNat 10 (bPtr.toNat / 4 + j) ≠ 981#10 := fun h => by
        have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact hpres _ (by rw [BitVec.toNat_ofNat]; omega)
  have hAcc0Mem : memReadWords fJM1.mem 966 8 = memReadWords mf 966 8 :=
    memReadWords_congr_mn fun j hj => by
      rw [mJM1, mS1]
      have hne : BitVec.ofNat 10 (966 + j) ≠ 981#10 := fun h => by
        have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      simp [beq_false_of_ne hne]
  have hAcc1Mem : memReadWords fJM2.mem 966 8 = memReadWords mq1 966 8 :=
    memReadWords_congr_mn fun j hj => by
      rw [mJM2']
      have hne : BitVec.ofNat 10 (966 + j) ≠ 974#10 := fun h => by
        have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      simp [beq_false_of_ne hne]
  rw [hAcc0Mem, hBMem, ← hAcc1Mem] at hMac1
  have hMBf : FifosEq fMB fMA' :=
    ⟨(rfl : fMB.f0 = pf0), (rfl : fMB.f1 = pf1), (rfl : fMB.f2 = pf2), (rfl : fMB.f3 = pf3)⟩
  refine ⟨fJM2, c1v, top1, ov1, qWord, hRun1, pcJM2, x26_JM2,
    x2_JM2.trans (rfl : fMB.getR .x2 = _), x9_JM2.trans (rfl : fMB.getR .x9 = _),
    x7_JM2.trans (rfl : fMB.getR .x7 = ov1), x8_JM2.trans x8_MB,
    x10_JM2.trans (BitVec.zero_add 0x0f18#32),
    x12_JM2.trans (by change (1#32 <<< 12) + 0xfffffa8c#32 = 0x0a8c#32; decide),
    rfl, rfl, by rw [mJM2']; rfl, by rw [mJM2']; rfl,
    by rw [mJM2']; simp only [show (981#10 == 974#10) = false by decide, Bool.false_eq_true,
         ↓reduceIte]
       change fM1'.mem 981#10 = _; rw [hprM1 981#10 (by decide), mJM1, mS1]; rfl,
    hMac1, fifosEq_trans_mn ffJM2 (fifosEq_trans_mn hMBf (fifosEq_trans_mn hMA_f hM1f)),
    fun a ha => by
      have hne974 : a ≠ 974#10 := fun h => by subst h; rcases ha with h | ⟨h, _⟩ <;> simp at h
      have hne981 : a ≠ 981#10 := by
        rcases ha with h | ⟨_, h⟩
        · exact fun he => by subst he; simp at h
        · exact h
      have hOut : a.toNat < 966 ∨ 974 ≤ a.toNat := by rcases ha with h | ⟨h, _⟩ <;> omega
      rw [mJM2']; simp only [beq_false_of_ne hne974, Bool.false_eq_true, ↓reduceIte]
      change fM1'.mem a = mf a; rw [hprM1 a hOut, mJM1, mS1]; simp [beq_false_of_ne hne981]⟩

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
  have x2_M2' : fM2.getR .x2 = 0x0f18#32 := x2_M2.trans x2_JM2
  have x9_M2' : fM2.getR .x9 = BitVec.ofNat 32 (8 - i) := x9_M2.trans x9_JM2
  have x7_M2' : fM2.getR .x7 = ov1 := x7_M2.trans x7_JM2
  have hm974_M2 : fM2.mem 974#10 = top1 := by rw [hprM2 974#10 (by decide), hm974_JM2]
  let top2 := top1 + c2v; let ov2 : BitVec 32 := if BitVec.ult top2 c2v then 1#32 else 0#32
  let t2v := ov1 + ov2
  rcases fM2 with ⟨pcM2_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, mq2, qf0, qf1, qf2, qf3⟩
  change pcM2_ = 0x0a44#32 at pcM2; change q2 = 0x0f18#32 at x2_M2'
  change q9 = BitVec.ofNat 32 (8 - i) at x9_M2'; change q7 = ov1 at x7_M2'
  change q5 = c2v at x5_M2; subst pcM2_ q2 q9 q7 q5
  let fM2' : XyzzFastState :=
    ⟨0x0a44#32, ⟨q1, 0x0f18#32, q3, q4, c2v, q6, ov1, q8, BitVec.ofNat 32 (8 - i), q10,
      q11, q12, q13, q14, q15⟩, q26, q27, mq2, qf0, qf1, qf2, qf3⟩
  have hm974_M2' : mq2 974#10 = top1 := hm974_M2
  have hS := mnSlots
  have rPst := xyzzRun_block_anyClks 0x0a44 mnOutPostSteps cPst fM2' rfl
    (by simp [cPst, mnOutPostSteps, hclks]) rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨⟨hS.2.1.2.1, hS.2.1.2.2.1⟩, trivial, trivial, trivial,
     ⟨hS.2.1.1, hS.2.1.2.1, hS.2.1.2.2.1⟩, trivial, trivial, trivial⟩
  let fPst := execXyzzBlock0 mnOutPostSteps fM2'
  have mP : fPst.mem = fun a => if a == 974#10 then top2 else mq2 a := by
    have hraw : fPst.mem = fun a =>
        if a == (0x0f18#32 + 0x20#32).extractLsb' 2 10
        then mq2 ((0x0f18#32 + 0x20#32).extractLsb' 2 10) + c2v else mq2 a := rfl
    rw [hraw, hS.2.1.2.2.2, hm974_M2']
  have x7_P : fPst.getR .x7 = t2v := by
    have hraw : fPst.getR .x7 =
        ov1 + if mq2 ((0x0f18#32 + 0x20#32).extractLsb' 2 10) + c2v < c2v
        then 1#32 else 0#32 := rfl
    rw [hraw, hS.2.1.2.2.2, hm974_M2']; dsimp only [t2v, ov2, top2]; simp only [BitVec.ult_iff_lt]
  have hObsPst : blockObs0 0x0a44 mnOutPostSteps fM2' =
      [ mnLdObs 0x0a44#32 (0x0f18#32 + 32#32), mnNsObs 0x0a46#32, mnNsObs 0x0a48#32
      , mnNsObs 0x0a4c#32, mnStObs 0x0a4e#32 (0x0f18#32 + 32#32), mnNsObs 0x0a50#32
      , mnNsObs 0x0a52#32 ] := rfl
  obtain ⟨fJSh, rJSh, pcJSh, x1_JSh, x2_JSh, x7_JSh, x9_JSh, x10_JSh, x11_JSh, _, ffJSh, mJSh⟩ :=
    jal_x1_mn (fs := fPst) (pc := 0x0a54) (tgt := 0x0156#32) (ret := 0x0a58#32) (clk := cJSh)
      (execXyzzBlock0_pc mnOutPostSteps 0x0a44 fM2' rfl (by decide) (by decide))
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
  obtain ⟨fSh, rSh, pcSh, _, x2_Sh, x7_Sh, x9_Sh, hShRd, ffSh, hprSh⟩ :=
    xyzz_copy_w8_shift_spec (fs := fJSh) (clks := cSh) pcJSh
      (x10_JSh.trans (BitVec.zero_add 0x0f18#32))
      (x11_JSh.trans (by change 0x0f18#32 + 4#32 = 0x0f1c#32; decide)) x1_JSh
      (validRetPc_of_check mnRetPcs_ok (by simp)) (by simp [cSh, hclks])
  have hPst_f : FifosEq fPst fM2' :=
    ⟨(rfl : fPst.f0 = qf0), (rfl : fPst.f1 = qf1), (rfl : fPst.f2 = qf2), (rfl : fPst.f3 = qf3)⟩
  have hSh_f : FifosEq fSh fs :=
    fifosEq_trans_mn ffSh (fifosEq_trans_mn ffJSh
      (fifosEq_trans_mn hPst_f (fifosEq_trans_mn ffM2 ffH1)))
  have x2_Sh' : fSh.getR .x2 = 0x0f18#32 := x2_Sh.trans (x2_JSh.trans (rfl : fPst.getR .x2 = _))
  have x7_Sh' : fSh.getR .x7 = t2v := x7_Sh.trans (x7_JSh.trans x7_P)
  have x9_Sh' : fSh.getR .x9 = BitVec.ofNat 32 (8 - i) :=
    x9_Sh.trans (x9_JSh.trans (rfl : fPst.getR .x9 = _))
  rcases fSh with ⟨pcSh_, ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩,
    p26, p27, mpSh, pf0, pf1, pf2, pf3⟩
  change pcSh_ = 0x0a58#32 at pcSh; change p2 = 0x0f18#32 at x2_Sh'; change p7 = t2v at x7_Sh'
  change p9 = BitVec.ofNat 32 (8 - i) at x9_Sh'; subst pcSh_ p2 p7 p9
  let fSh' : XyzzFastState :=
    ⟨0x0a58#32, ⟨p1, 0x0f18#32, p3, p4, p5, p6, t2v, p8, BitVec.ofNat 32 (8 - i), p10,
      p11, p12, p13, p14, p15⟩, p26, p27, mpSh, pf0, pf1, pf2, pf3⟩
  have rTl := xyzzRun_block_anyClks 0x0a58 mnOutTailSteps cTl fSh' rfl
    (by simp [cTl, mnOutTailSteps, hclks]) rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨⟨hS.2.1.1, hS.2.1.2.1, hS.2.1.2.2.1⟩, trivial, trivial⟩
  let fTl := execXyzzBlock0 mnOutTailSteps fSh'
  have pcTl : fTl.pc = 0x0a5c#32 :=
    execXyzzBlock0_pc mnOutTailSteps 0x0a58 fSh' rfl (by decide) (by decide)
  have hObsTl : blockObs0 0x0a58 mnOutTailSteps fSh' =
      [mnStObs 0x0a58#32 (0x0f18#32 + 32#32), mnNsObs 0x0a5a#32] := rfl
  have hdec9 : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
    rw [show 8 - i = (8 - (i + 1)) + 1 by omega, bv32_sub1_ofNat]
  have mTl : fTl.mem = fun a => if a == 974#10 then t2v else mpSh a := by
    have hraw : fTl.mem = fun a =>
      if a == (0x0f18#32 + 0x20#32).extractLsb' 2 10 then t2v else mpSh a := rfl
    rw [hraw, hS.2.1.2.2.2]
  have rBr := xyzzRun_step1 0x0a5c 2 (.bne .x9 .x0 0xffffffb8#32) cBr fTl pcTl
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have hBrEq : execXyzzOp cBr (.bne .x9 .x0 0xffffffb8#32) 2 fTl =
      { fTl with pc := if i + 1 = 8 then 0x0a5e#32 else 0x0a14#32 } := by
    have hpcEq : (execXyzzOp cBr (.bne .x9 .x0 0xffffffb8#32) 2 fTl).pc =
        if i + 1 = 8 then 0x0a5e#32 else 0x0a14#32 := by
      rw [exec_bne_pc_mn, pcTl,
        show fTl.getR .x9 = BitVec.ofNat 32 (8 - i) + 0xffffffff#32 from rfl,
        show fTl.getR .x0 = 0#32 from rfl, hdec9]
      by_cases h8 : i + 1 = 8
      · rw [show 8 - (i + 1) = 0 by omega]; simp [h8]
      · rw [bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega))]; simp [h8]
    rw [exec_bne_eq_mn, hpcEq]
  rw [hBrEq] at rBr
  have hObsBr : fastOpObs 0x0a5c#32 (.bne .x9 .x0 0xffffffb8#32) fTl = mnNsObs 0x0a5c#32 := rfl
  rw [hObsPst] at rPst; rw [hObsTl] at rTl; rw [hObsBr] at rBr
  have hfull : XyzzRun mnOutIterPcs (mnOutIterObs 0x0f18#32 aPtr bPtr i) fs clks
      { fTl with pc := if i + 1 = 8 then 0x0a5e#32 else 0x0a14#32 } :=
    xyzzRun_cast ((((((rH1.trans rM2).trans rPst).trans rJSh).trans rSh).trans rTl).trans rBr)
      (by simp only [mnOutIterPcs, List.append_assoc])
      (by have h0f1c : (0x0f18#32 + 4#32 : BitVec 32) = 0x0f1c#32 := by decide
          simp only [mnOutIterObs, h0f1c, List.append_assoc, List.cons_append, List.nil_append])
      hSplit.symm
  have x2_Tl : fTl.getR .x2 = 0x0f18#32 := rfl
  have x9_Tl : fTl.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) := hdec9
  have hTl_f : FifosEq fTl fSh' :=
    ⟨(rfl : fTl.f0 = pf0), (rfl : fTl.f1 = pf1), (rfl : fTl.f2 = pf2), (rfl : fTl.f3 = pf3)⟩
  have hAll_f : FifosEq fTl fs := fifosEq_trans_mn hTl_f hSh_f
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
  have hAcc2Split : xyzzWordsVal (memReadWords mq2 966 8) =
      (mq2 966#10).toNat + 2 ^ 32 * xyzzWordsVal (memReadWords mq2 967 7) := rfl
  have hZeroLo : (mq2 966#10).toNat = 0 := by
    have hmod : (xyzzWordsVal (memReadWords mq2 966 8) + 2 ^ 256 * c2v.toNat) % 2 ^ 32 =
        (mq2 966#10).toNat := by
      rw [hAcc2Split, Nat.add_assoc, show 2 ^ 256 * c2v.toNat = 2 ^ 32 * (2 ^ 224 * c2v.toNat) by
        rw [← Nat.mul_assoc], ← Nat.mul_add, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (mq2 966#10).isLt]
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
    rw [← hmod, show xyzzWordsVal (memReadWords mq2 966 8) + 2 ^ 256 * c2v.toNat = _ from hMac2,
      Nat.add_mod, hmod1, hmul, Nat.add_mod_mod,
      show (fJM2.mem 966#10).toNat + (fJM2.mem 966#10).toNat *
        ((0xee00bc4f#32 : BitVec 32).toNat * n256) =
        (fJM2.mem 966#10).toNat * (1 + n256 * (0xee00bc4f#32 : BitVec 32).toNat) by grind,
      Nat.mul_mod, n256_mont_inv32, Nat.mul_zero, Nat.zero_mod]
  have hShEq : memReadWords fTl.mem 966 8 = memReadWords mq2 967 7 ++ [top2] := by
    have h1 : memReadWords fTl.mem 966 8 = memReadWords mpSh 966 8 :=
      memReadWords_congr_mn fun j hj => by
        rw [mTl]
        have hne : BitVec.ofNat 10 (966 + j) ≠ 974#10 := fun h => by
          have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        simp [beq_false_of_ne hne]
    rw [h1, show memReadWords mpSh 966 8 = _ from hShRd, mJSh]
    have hApp : memReadWords fPst.mem 967 8 = memReadWords fPst.mem 967 7 ++ [fPst.mem 974#10] := by
      simp [memReadWords]
    rw [hApp, mP]; simp only [beq_self_eq_true, ↓reduceIte]
    exact congrArg (· ++ [top2]) (memReadWords_congr_mn fun j hj => by
      have hne : BitVec.ofNat 10 (967 + j) ≠ 974#10 := fun h => by
        have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      simp [beq_false_of_ne hne])
  have hShiftEq : 2 ^ 32 * (xyzzWordsVal (memReadWords fTl.mem 966 8) + 2 ^ 256 * t2v.toNat) =
      (xyzzWordsVal (memReadWords fs.mem 966 8) + 2 ^ 256 * top0.toNat) +
        ai.toNat * xyzzWordsVal (memReadWords m0 (bPtr.toNat / 4) 8) + qWord.toNat * n256 := by
    rw [hShEq, xyzzWordsVal_append, memReadWords_length]
    simp only [xyzzWordsVal, Nat.mul_zero, Nat.add_zero]
    have hMac2' : xyzzWordsVal (memReadWords mq2 966 8) + 2 ^ 256 * c2v.toNat = _ := hMac2
    rw [hAcc2Split, hZeroLo, Nat.zero_add] at hMac2'
    have h256 : 2 ^ 256 = 2 ^ 32 * 2 ^ (32 * 7) := by decide
    have h288 : 2 ^ 32 * 2 ^ 256 = 2 ^ 256 * 2 ^ 32 := by decide
    have h224 : 2 ^ 32 * (2 ^ (32 * 7) * top2.toNat) = 2 ^ 256 * top2.toNat := by
      rw [← Nat.mul_assoc, ← h256]
    calc 2 ^ 32 * (xyzzWordsVal (memReadWords mq2 967 7) + 2 ^ (32 * 7) * top2.toNat +
            2 ^ 256 * t2v.toNat)
        = 2 ^ 32 * xyzzWordsVal (memReadWords mq2 967 7) + 2 ^ 256 * top2.toNat +
            2 ^ 256 * (2 ^ 32 * (ov1.toNat + ov2.toNat)) := by
              rw [Nat.mul_add, Nat.mul_add, h224, ht2Nat, ← Nat.mul_assoc, h288, Nat.mul_assoc]
      _ = 2 ^ 32 * xyzzWordsVal (memReadWords mq2 967 7) +
            2 ^ 256 * (top0.toNat + c1v.toNat + c2v.toNat) := by
              have htopSum : top2.toNat + 2 ^ 32 * (ov1.toNat + ov2.toNat) =
                  top0.toNat + c1v.toNat + c2v.toNat := by omega
              rw [Nat.add_assoc, ← Nat.mul_add, htopSum]
      _ = _ := by dsimp only [ai]; rw [Nat.mul_add, Nat.mul_add]; omega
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
    have hne974 : a ≠ 974#10 := fun h => by subst h; simp at ha
    have hne981 : a ≠ 981#10 := fun h => by subst h; simp at ha
    rw [mTl]; simp only [beq_false_of_ne hne974, Bool.false_eq_true, ↓reduceIte]
    change fSh'.mem a = m0 a; rw [hprSh a (by omega), mJSh, mP]
    simp only [beq_false_of_ne hne974, Bool.false_eq_true, ↓reduceIte]
    change fM2'.mem a = m0 a; rw [hprM2 a (by omega)]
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
    change fSh'.mem idx = _; rw [hprSh idx (Or.inr hlo), mJSh, mP]
    simp only [beq_false_of_ne hne974, Bool.false_eq_true, ↓reduceIte]
    change fM2'.mem idx = _; rw [hprM2 idx (Or.inr hlo)]
    exact hprH1 idx (Or.inr ⟨by rcases hidx with rfl | rfl | rfl | rfl <;> decide, hne981⟩)
  have hm981' : fTl.mem 981#10 = aPtr + BitVec.ofNat 32 (4 * (i + 1)) := by
    rw [mTl]; simp only [show (981#10 == 974#10) = false by decide, Bool.false_eq_true, ↓reduceIte]
    change fSh'.mem 981#10 = _; rw [hprSh 981#10 (by decide), mJSh, mP]
    simp only [show (981#10 == 974#10) = false by decide, Bool.false_eq_true, ↓reduceIte]
    change fM2'.mem 981#10 = _; rw [hprM2 981#10 (by decide), hm981_JM2]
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
    hAll_f, hPres⟩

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
  let cPre := clks.take 9; let cInit := clks.drop 9
  have hLenAll : clks.length = 9 + nInit := hclks
  have hSplit : clks = cPre ++ cInit := (List.take_append_drop 9 clks).symm
  have hC := modNMac_certs
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x09ec#32 at hpc; change r2 = 0x0f58#32 at hsp; change r1 = ra at hra
  change r10 = dst at hx10; change r11 = aPtr at hx11; change r12 = bPtr at hx12
  change r13 = cPtr at hx13; subst pc0 r2 r1 r10 r11 r12 r13
  let fs0 : XyzzFastState :=
    ⟨0x09ec#32, ⟨ra, 0x0f58#32, r3, r4, r5, r6, r7, r8, r9, dst, aPtr, bPtr, cPtr, r14, r15⟩,
      r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have hS := mnSlots
  have rPre := xyzzRun_block_anyClks 0x09ec mnPreSteps cPre fs0 rfl
    (by dsimp only [cPre]; rw [List.length_take, hLenAll]; simp [mnPreSteps])
    rfl hC.2.2.2.2.2.1
    ⟨trivial,
     ⟨by change 0x0edc ≤ (0x0f58#32 + 0xffffffc0#32 +
       0x24#32).toNat; rw [hS.2.2.2.2.2.2.2]; exact hS.2.2.1.1,
      by change (0x0f58#32 + 0xffffffc0#32 +
        0x24#32).toNat < 0x1000; rw [hS.2.2.2.2.2.2.2]; exact hS.2.2.1.2.1,
      by change (0x0f58#32 + 0xffffffc0#32 + 0x24#32).extractLsb' 0 2 =
        0#2; rw [hS.2.2.2.2.2.2.2]; exact hS.2.2.1.2.2.1⟩,
     ⟨by change 0x0edc ≤ (0x0f58#32 + 0xffffffc0#32 +
       0x28#32).toNat; rw [hS.2.2.2.2.2.2.2]; exact hS.2.2.2.1.1,
      by change (0x0f58#32 + 0xffffffc0#32 +
        0x28#32).toNat < 0x1000; rw [hS.2.2.2.2.2.2.2]; exact hS.2.2.2.1.2.1,
      by change (0x0f58#32 + 0xffffffc0#32 + 0x28#32).extractLsb' 0 2 =
        0#2; rw [hS.2.2.2.2.2.2.2]; exact hS.2.2.2.1.2.2.1⟩,
     ⟨by change 0x0edc ≤ (0x0f58#32 + 0xffffffc0#32 +
       0x2c#32).toNat; rw [hS.2.2.2.2.2.2.2]; exact hS.2.2.2.2.1.1,
      by change (0x0f58#32 + 0xffffffc0#32 +
        0x2c#32).toNat < 0x1000; rw [hS.2.2.2.2.2.2.2]; exact hS.2.2.2.2.1.2.1,
      by change (0x0f58#32 + 0xffffffc0#32 + 0x2c#32).extractLsb' 0 2 =
        0#2; rw [hS.2.2.2.2.2.2.2]; exact hS.2.2.2.2.1.2.2.1⟩,
     trivial, trivial,
     ⟨by change 0x0edc ≤ (0x0f58#32 + 0xffffffc0#32 +
       0x30#32).toNat; rw [hS.2.2.2.2.2.2.2]; exact hS.2.2.2.2.2.1.1,
      by change (0x0f58#32 + 0xffffffc0#32 +
        0x30#32).toNat < 0x1000; rw [hS.2.2.2.2.2.2.2]; exact hS.2.2.2.2.2.1.2.1,
      by change (0x0f58#32 + 0xffffffc0#32 + 0x30#32).extractLsb' 0 2 =
        0#2; rw [hS.2.2.2.2.2.2.2]; exact hS.2.2.2.2.2.1.2.2.1⟩,
     ⟨by change 0x0edc ≤ (0x0f58#32 + 0xffffffc0#32 +
       0x3c#32).toNat; rw [hS.2.2.2.2.2.2.2]; exact hS.2.2.2.2.2.2.1.1,
      by change (0x0f58#32 + 0xffffffc0#32 +
        0x3c#32).toNat < 0x1000; rw [hS.2.2.2.2.2.2.2]; exact hS.2.2.2.2.2.2.1.2.1,
      by change (0x0f58#32 + 0xffffffc0#32 + 0x3c#32).extractLsb' 0 2 =
        0#2; rw [hS.2.2.2.2.2.2.2]; exact hS.2.2.2.2.2.2.1.2.2.1⟩,
     trivial, trivial⟩
  let f1 := execXyzzBlock0 mnPreSteps fs0
  have pc1 : f1.pc = 0x0a02#32 :=
    execXyzzBlock0_pc mnPreSteps 0x09ec fs0 rfl (by decide) (by decide)
  have hObsPre : blockObs0 0x09ec mnPreSteps fs0 =
      [ mnNsObs 0x09ec#32, mnStObs 0x09ee#32 (0x0f18#32 + 36#32)
      , mnStObs 0x09f0#32 (0x0f18#32 + 40#32), mnStObs 0x09f2#32 (0x0f18#32 + 44#32)
      , mnNsObs 0x09f4#32, mnNsObs 0x09f8#32, mnStObs 0x09fc#32 (0x0f18#32 + 48#32)
      , mnStObs 0x09fe#32 (0x0f18#32 + 60#32), mnNsObs 0x0a00#32 ] := by
    have hraw : blockObs0 0x09ec mnPreSteps fs0 =
        [ mnNsObs 0x09ec#32, mnStObs 0x09ee#32 (0x0f58#32 + 0xffffffc0#32 + 0x24#32)
        , mnStObs 0x09f0#32 (0x0f58#32 + 0xffffffc0#32 + 0x28#32)
        , mnStObs 0x09f2#32 (0x0f58#32 + 0xffffffc0#32 + 0x2c#32)
        , mnNsObs 0x09f4#32, mnNsObs 0x09f8#32
        , mnStObs 0x09fc#32 (0x0f58#32 + 0xffffffc0#32 + 0x30#32)
        , mnStObs 0x09fe#32 (0x0f58#32 + 0xffffffc0#32 + 0x3c#32), mnNsObs 0x0a00#32 ] := rfl
    rw [hraw, hS.2.2.2.2.2.2.2]
  have hm1 : f1.mem = fun a => if a == 981#10 then aPtr else if a == 978#10 then 0xee00bc4f#32 else
      if a == 977#10 then ra else if a == 976#10 then bPtr else if a == 975#10 then dst else m0 a :=
        by
    have hraw : f1.mem = fun a =>
        if a == (0x0f58#32 + 0xffffffc0#32 + 0x3c#32).extractLsb' 2 10 then aPtr else
        if a == (0x0f58#32 + 0xffffffc0#32 + 0x30#32).extractLsb' 2 10 then
          ((0xee00c#32 : BitVec 32) <<< 12) + 0xfffffc4f#32 else
        if a == (0x0f58#32 + 0xffffffc0#32 + 0x2c#32).extractLsb' 2 10 then ra else
        if a == (0x0f58#32 + 0xffffffc0#32 + 0x28#32).extractLsb' 2 10 then bPtr else
        if a == (0x0f58#32 + 0xffffffc0#32 + 0x24#32).extractLsb' 2 10 then dst else m0 a := rfl
    rw [hraw, hS.2.2.2.2.2.2.2, hS.2.2.2.2.2.2.1.2.2.2, hS.2.2.2.2.2.1.2.2.2,
      hS.2.2.2.2.1.2.2.2, hS.2.2.2.1.2.2.2, hS.2.2.1.2.2.2,
      show ((0xee00c#32 : BitVec 32) <<< 12) + 0xfffffc4f#32 = 0xee00bc4f#32 by decide]
  have hm75_1 : f1.mem 975#10 = dst := by rw [hm1]; rfl
  have hm76_1 : f1.mem 976#10 = bPtr := by rw [hm1]; rfl
  have hm77_1 : f1.mem 977#10 = ra := by rw [hm1]; rfl
  have hm78_1 : f1.mem 978#10 = 0xee00bc4f#32 := by rw [hm1]; rfl
  have hm81_1 : f1.mem 981#10 = aPtr := by rw [hm1]; rfl
  have ff1 : FifosEq f1 fs0 :=
    ⟨(rfl : f1.f0 = bf0), (rfl : f1.f1 = bf1), (rfl : f1.f2 = bf2), (rfl : f1.f3 = bf3)⟩
  have hpr1 : MemPresOutside 966 982 f1.mem m0 := fun a ha => by
    have hne1 : a ≠ 981#10 := fun h => by subst h; simp at ha
    have hne2 : a ≠ 978#10 := fun h => by subst h; simp at ha
    have hne3 : a ≠ 977#10 := fun h => by subst h; simp at ha
    have hne4 : a ≠ 976#10 := fun h => by subst h; simp at ha
    have hne5 : a ≠ 975#10 := fun h => by subst h; simp at ha
    rw [hm1]; simp [beq_false_of_ne hne1, beq_false_of_ne hne2, beq_false_of_ne hne3,
      beq_false_of_ne hne4, beq_false_of_ne hne5]
  have x2_1 : f1.getR .x2 = 0x0f18#32 := hS.2.2.2.2.2.2.2
  have x10_1 : f1.getR .x10 = 0x0f18#32 := by
    change 0#32 + (0x0f58#32 + 0xffffffc0#32) = 0x0f18#32; decide
  have x13_1 : f1.getR .x13 = cPtr := rfl
  obtain ⟨f1v, hf1eq⟩ : ∃ s, execXyzzBlock0 mnPreSteps fs0 = s := ⟨_, rfl⟩
  rw [hf1eq] at rPre
  have pc1' : f1v.pc = 0x0a02#32 := hf1eq ▸ pc1
  have x2_1' : f1v.getR .x2 = 0x0f18#32 := hf1eq ▸ x2_1
  have x10_1' : f1v.getR .x10 = 0x0f18#32 := hf1eq ▸ x10_1
  have x13_1' : f1v.getR .x13 = cPtr := hf1eq ▸ x13_1
  have hm75_1' : f1v.mem 975#10 = dst := hf1eq ▸ hm75_1
  have hm76_1' : f1v.mem 976#10 = bPtr := hf1eq ▸ hm76_1
  have hm77_1' : f1v.mem 977#10 = ra := hf1eq ▸ hm77_1
  have hm78_1' : f1v.mem 978#10 = 0xee00bc4f#32 := hf1eq ▸ hm78_1
  have hm81_1' : f1v.mem 981#10 = aPtr := hf1eq ▸ hm81_1
  have ff1' : FifosEq f1v fs0 := hf1eq ▸ ff1
  have hpr1' : MemPresOutside 966 982 f1v.mem m0 := hf1eq ▸ hpr1
  rcases f1v with ⟨pc1_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, m1_, qf0, qf1, qf2, qf3⟩
  change pc1_ = 0x0a02#32 at pc1'; change q2 = 0x0f18#32 at x2_1'
  change q10 = 0x0f18#32 at x10_1'; change q13 = cPtr at x13_1'
  subst pc1_ q2 q10 q13
  let f1' : XyzzFastState :=
    ⟨0x0a02#32, ⟨q1, 0x0f18#32, q3, q4, q5, q6, q7, q8, q9, 0x0f18#32, q11, q12, cPtr, q14, q15⟩,
      q26, q27, m1_, qf0, qf1, qf2, qf3⟩
  have hm75_1 : m1_ 975#10 = dst := hm75_1'
  have hm76_1 : m1_ 976#10 = bPtr := hm76_1'
  have hm77_1 : m1_ 977#10 = ra := hm77_1'
  have hm78_1 : m1_ 978#10 = 0xee00bc4f#32 := hm78_1'
  have hm81_1 : m1_ 981#10 = aPtr := hm81_1'
  have ff1 : FifosEq f1' fs0 := ff1'
  have hpr1 : MemPresOutside 966 982 m1_ m0 := hpr1'
  have rPre' : XyzzRun (blockPcs 0x09ec mnPreSteps) (blockObs0 0x09ec mnPreSteps fs0)
      fs0 cPre f1' := rPre
  -- 2. Init acc[0..7] (copy_w8 or zero_w8)
  have hInitRes : ∃ f2 : XyzzFastState,
      XyzzRun ([0x0a02#32] ++
        (if useC then [0x0a04#32, 0x0a06#32] ++ copyW8Pcs ++ [0x0a0a#32]
         else [0x0a0c#32] ++ zeroW8Pcs))
        ([mnNsObs 0x0a02#32] ++
         (if useC then [mnNsObs 0x0a04#32, mnNsObs 0x0a06#32] ++ copyW8Obs 0x0f18#32 cPtr ++
           [mnNsObs 0x0a0a#32]
          else [mnNsObs 0x0a0c#32] ++ zeroW8Obs 0x0f18#32))
        f1' cInit f2 ∧
      f2.pc = 0x0a10#32 ∧ f2.getR .x2 = 0x0f18#32 ∧
      f2.mem 975#10 = dst ∧ f2.mem 976#10 = bPtr ∧ f2.mem 977#10 = ra ∧
      f2.mem 978#10 = 0xee00bc4f#32 ∧ f2.mem 981#10 = aPtr ∧
      xyzzWordsVal (memReadWords f2.mem 966 8) =
        (if useC then xyzzWordsVal (memReadWords m0 (cPtr.toNat / 4) 8) else 0) ∧
      FifosEq f2 fs0 ∧ MemPresOutside 966 982 f2.mem m0 := by
    have hcInitLen : cInit.length = nInit := by
      dsimp only [cInit]; rw [List.length_drop, hLenAll]; omega
    cases useC with
    | false =>
      have hcLen37 : cInit.length = 37 := by simpa [nInit] using hcInitLen
      simp only [Bool.false_eq_true, ↓reduceIte] at huseC ⊢
      let cB := cInit[0]'(by omega); let cJ := cInit[1]'(by omega); let cZ := cInit.drop 2
      have hSp : cInit = [cB] ++ [cJ] ++ cZ := by
        calc cInit = [cB] ++ cInit.drop 1 := by simpa [cB] using xyzz_drop_split1 cInit 0 (by omega)
          _ = _ := by rw [xyzz_drop_split1 cInit 1 (by omega)]; simp [cJ, cZ]
      have rB := xyzzRun_step1 0x0a02 2 (.beq .x13 .x0 0xa#32) cB f1' rfl
        hC.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      let fa := execXyzzOp cB (.beq .x13 .x0 0xa#32) 2 f1'
      have pca : fa.pc = 0x0a0c#32 := by
        have h1 : fa.pc = if f1'.getR .x13 == 0#32 then (0x0a02#32 + 0xa#32) &&& ~~~1#32
          else (0x0a02#32 + 2#32) &&& ~~~1#32 := rfl
        rw [h1, show f1'.getR .x13 = cPtr from rfl, huseC]; decide
      obtain ⟨fb, rJ, pcb, x1b, x2b, _, _, x10b, _, _, ffb, mb⟩ :=
        jal_x1_mn (fs := fa) (tgt := 0x0166#32) (ret := 0x0a10#32) (clk := cJ) pca
          hC.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
      obtain ⟨f2, rZ, pc2, _, x2_2, _, _, _, _, ff2, m2⟩ :=
        xyzz_zero_w8_spec (fs := fb) (dst := 0x0f18#32) (clks := cZ) pcb
          (x10b.trans (rfl : fa.getR .x10 = 0x0f18#32)) x1b
          (by decide) (by decide) (by decide) (validRetPc_of_check mnRetPcs_ok (by simp))
          (by dsimp only [cZ]; rw [List.length_drop, hcLen37])
      have hBO : fastOpObs 0x0a02#32 (.beq .x13 .x0 0xa#32) f1' = mnNsObs 0x0a02#32 := rfl
      rw [hBO] at rB
      have hfull : XyzzRun ([0x0a02#32] ++ ([0x0a0c#32] ++ zeroW8Pcs))
          ([mnNsObs 0x0a02#32] ++ ([mnNsObs 0x0a0c#32] ++ zeroW8Obs 0x0f18#32)) f1' cInit f2 :=
        xyzzRun_cast ((rB.trans rJ).trans rZ)
          (by simp only [List.cons_append, List.nil_append])
          (by simp only [List.cons_append, List.nil_append]) hSp.symm
      have hspOut : ∀ a : BitVec 10, 974 ≤ a.toNat → f2.mem a = m1_ a := fun a ha => by
        rw [m2, show (0x0f18#32 : BitVec 32).toNat / 4 = 966 by decide,
          memWriteWords_out (by decide) (Or.inr (by simp; omega)), mb]; rfl
      have hZeroVal : xyzzWordsVal (memReadWords f2.mem 966 8) = 0 := by
        have h1 : memReadWords f2.mem 966 8 = List.replicate 8 0#32 := by
          rw [m2, show (0x0f18#32 : BitVec 32).toNat / 4 = 966 by decide]
          exact (memReadWords_eq_fsReadWords
            { fb with mem := memWriteWords fb.mem 966 (List.replicate 8 0#32) } 966 8).trans
            (fsReadWords_memWriteWords_same fb 966 (List.replicate 8 0#32) (by decide))
        rw [h1]; decide
      have hfa_f : FifosEq fa f1' :=
        ⟨(rfl : fa.f0 = qf0), (rfl : fa.f1 = qf1), (rfl : fa.f2 = qf2), (rfl : fa.f3 = qf3)⟩
      exact ⟨f2, hfull, pc2, x2_2.trans (x2b.trans (rfl : fa.getR .x2 = 0x0f18#32)),
        (hspOut 975#10 (by decide)).trans hm75_1, (hspOut 976#10 (by decide)).trans hm76_1,
        (hspOut 977#10 (by decide)).trans hm77_1, (hspOut 978#10 (by decide)).trans hm78_1,
        (hspOut 981#10 (by decide)).trans hm81_1, hZeroVal,
        fifosEq_trans_mn ff2 (fifosEq_trans_mn ffb (fifosEq_trans_mn hfa_f ff1)),
        fun a ha => by
          rw [m2, show (0x0f18#32 : BitVec 32).toNat / 4 = 966 by decide,
            memWriteWords_out (by decide) (by simp; omega), mb]
          exact hpr1 a ha⟩
    | true =>
      have hcLen54 : cInit.length = 54 := by simpa [nInit] using hcInitLen
      simp only [↓reduceIte] at huseC ⊢
      obtain ⟨hcAl, hcLo, hcHi⟩ := hcPtrOk rfl
      let cB := cInit[0]'(by omega); let cMv := cInit[1]'(by omega); let cJ := cInit[2]'(by omega)
      let cCp := (cInit.drop 3).take 50; let cSk := cInit[53]'(by omega)
      have hSp : cInit = [cB] ++ [cMv] ++ [cJ] ++ cCp ++ [cSk] := by
        calc cInit = [cB] ++ cInit.drop 1 := by simpa [cB] using xyzz_drop_split1 cInit 0 (by omega)
          _ = _ := by
            rw [xyzz_drop_split1 cInit 1 (by omega), xyzz_drop_split1 cInit 2 (by omega),
              xyzz_drop_cut cInit 3 50, xyzz_drop_split1 cInit 53 (by omega),
              show cInit.drop (53 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
            simp [cMv, cJ, cCp, cSk]
      have rB := xyzzRun_step1 0x0a02 2 (.beq .x13 .x0 0xa#32) cB f1' rfl
        hC.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      let fa := execXyzzOp cB (.beq .x13 .x0 0xa#32) 2 f1'
      have pca : fa.pc = 0x0a04#32 := by
        have h1 : fa.pc = if f1'.getR .x13 == 0#32 then (0x0a02#32 + 0xa#32) &&& ~~~1#32
          else (0x0a02#32 + 2#32) &&& ~~~1#32 := rfl
        rw [h1, show f1'.getR .x13 = cPtr from rfl, beq_false_of_ne huseC]; decide
      have rMv := xyzzRun_step1 0x0a04 2 (.add .x11 .x0 .x13) cMv fa pca
        hC.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      let fb := execXyzzOp cMv (.add .x11 .x0 .x13) 2 fa
      have pcb : fb.pc = 0x0a06#32 := by
        have h1 : fb.pc = (fa.pc + 2#32) &&& ~~~1#32 := rfl; rw [h1, pca]; decide
      obtain ⟨fc, rJ, pcc, x1c, x2c, _, _, x10c, x11c, _, ffc, mc⟩ :=
        jal_x1_mn (fs := fb) (tgt := 0x0156#32) (ret := 0x0a0a#32) (clk := cJ) pcb
          hC.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
      obtain ⟨fd, rCp, pcd, _, x2d, _, _, _, _, _, _, ffd, md⟩ :=
        xyzz_copy_w8_spec (fs := fc) (dst := 0x0f18#32) (src := cPtr) (clks := cCp) pcc
          (x10c.trans (rfl : fb.getR .x10 = 0x0f18#32))
          (x11c.trans (BitVec.zero_add cPtr)) x1c
          (by decide) (by decide) (by decide) hcAl hcHi
          (Or.inl (by have h3864 : (0x0f18#32 : BitVec 32).toNat = 3864 := by decide
                      omega))
          (validRetPc_of_check mnRetPcs_ok (by simp))
          (by dsimp only [cCp]; rw [List.length_take, List.length_drop, hcLen54]; omega)
      have rSk := xyzzRun_step1 0x0a0a 2 (.jal .x0 0x6#32) cSk fd pcd
        hC.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      have hSkEq : execXyzzOp cSk (.jal .x0 0x6#32) 2 fd = { fd with pc := 0x0a10#32 } := by
        have h1 : execXyzzOp cSk (.jal .x0 0x6#32) 2 fd =
            { fd with pc := (fd.pc + 0x6#32) &&& ~~~1#32 } := rfl
        rw [h1, pcd, show (0x0a0a#32 + 0x6#32 : BitVec 32) &&& ~~~1#32 = 0x0a10#32 by decide]
      rw [hSkEq] at rSk
      have hBO : fastOpObs 0x0a02#32 (.beq .x13 .x0 0xa#32) f1' = mnNsObs 0x0a02#32 := rfl
      have hMO : fastOpObs 0x0a04#32 (.add .x11 .x0 .x13) fa = mnNsObs 0x0a04#32 := rfl
      have hSO : fastOpObs 0x0a0a#32 (.jal .x0 0x6#32) fd = mnNsObs 0x0a0a#32 := rfl
      rw [hBO] at rB; rw [hMO] at rMv; rw [hSO] at rSk
      have hfull : XyzzRun ([0x0a02#32] ++ ([0x0a04#32, 0x0a06#32] ++ copyW8Pcs ++ [0x0a0a#32]))
          ([mnNsObs 0x0a02#32] ++ ([mnNsObs 0x0a04#32, mnNsObs 0x0a06#32] ++
            copyW8Obs 0x0f18#32 cPtr ++ [mnNsObs 0x0a0a#32])) f1' cInit
              { fd with pc := 0x0a10#32 } :=
        xyzzRun_cast ((((rB.trans rMv).trans rJ).trans rCp).trans rSk)
          (by simp only [List.cons_append, List.nil_append])
          (by simp only [List.cons_append, List.nil_append]) hSp.symm
      have mfb : fb.mem = m1_ := rfl
      have hspOut : ∀ a : BitVec 10, 974 ≤ a.toNat → fd.mem a = m1_ a := fun a ha => by
        rw [md, show (0x0f18#32 : BitVec 32).toNat / 4 = 966 by decide,
          memWriteWords_out (by rw [fsReadWords_length]; omega)
            (Or.inr (by rw [fsReadWords_length]; omega)), mc, mfb]
      have hCVal : xyzzWordsVal (memReadWords fd.mem 966 8) =
          xyzzWordsVal (memReadWords m0 (cPtr.toNat / 4) 8) := by
        have h1 : memReadWords fd.mem 966 8 = fsReadWords fc (cPtr.toNat / 4) 8 := by
          rw [md, show (0x0f18#32 : BitVec 32).toNat / 4 = 966 by decide]
          have hL8 : (fsReadWords fc (cPtr.toNat / 4) 8).length = 8 := fsReadWords_length ..
          rw [← hL8]
          exact (memReadWords_eq_fsReadWords
            { fc with mem := memWriteWords fc.mem 966 (fsReadWords fc (cPtr.toNat / 4) 8) }
            966 _).trans (fsReadWords_memWriteWords_same fc 966 _ (by rw [hL8]; omega))
        have h2 : fsReadWords fc (cPtr.toNat / 4) 8 = memReadWords m0 (cPtr.toNat / 4) 8 := by
          rw [← memReadWords_eq_fsReadWords]
          exact memReadWords_congr_mn fun j hj => by
            rw [mc, mfb]; exact hpr1 _ (by rw [BitVec.toNat_ofNat]; omega)
        rw [h1, h2]
      have hfb_f : FifosEq fb f1' :=
        ⟨(rfl : fb.f0 = qf0), (rfl : fb.f1 = qf1), (rfl : fb.f2 = qf2), (rfl : fb.f3 = qf3)⟩
      exact ⟨{ fd with pc := 0x0a10#32 }, hfull, rfl,
        x2d.trans (x2c.trans (rfl : fb.getR .x2 = 0x0f18#32)),
        (hspOut 975#10 (by decide)).trans hm75_1, (hspOut 976#10 (by decide)).trans hm76_1,
        (hspOut 977#10 (by decide)).trans hm77_1, (hspOut 978#10 (by decide)).trans hm78_1,
        (hspOut 981#10 (by decide)).trans hm81_1, hCVal,
        fifosEq_trans_mn ffd (fifosEq_trans_mn ffc (fifosEq_trans_mn hfb_f ff1)),
        fun a ha => by
          change fd.mem a = m0 a
          rw [md, show (0x0f18#32 : BitVec 32).toNat / 4 = 966 by decide,
            memWriteWords_out (by rw [fsReadWords_length]; omega)
              (by rw [fsReadWords_length]; omega), mc, mfb]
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
         else [mnNsObs 0x0a0c#32] ++ zeroW8Obs 0x0f18#32)) fs0 clks f2 :=
    xyzzRun_cast (rPre'.trans rInit) (by simp only [List.append_assoc])
      (by rw [hObsPre]; simp only [List.cons_append, List.nil_append]) hSplit.symm
  exact ⟨f2, hRunPre, pc2, x2_2, hm75_2, hm76_2, hm77_2, hm78_2, hm81_2, hAcc2, ff2, hpr2⟩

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
  obtain ⟨f2, rPreI, pc2, x2_2, hm75_2, hm76_2, hm77_2, hm78_2, hm81_2, hAcc2, ff2, hpr2⟩ :=
    mn_pre_init (clks := cPreI) hpc hsp hra hx10 hx11 hx12 hx13 huseC hcPtrOk
      (by dsimp only [cPreI, nInit]; rw [List.length_take, hLenAll]; omega)
  -- 3. Loop init: sw zero, 32(sp); li s1, 8
  rcases f2 with ⟨pc2_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, mq2, qf0, qf1, qf2, qf3⟩
  change pc2_ = 0x0a10#32 at pc2; change q2 = 0x0f18#32 at x2_2; subst pc2_ q2
  let f2' : XyzzFastState :=
    ⟨0x0a10#32, ⟨q1, 0x0f18#32, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
      q26, q27, mq2, qf0, qf1, qf2, qf3⟩
  have hS := mnSlots
  have rLI := xyzzRun_block_anyClks 0x0a10 mnLoopInitSteps cLI f2' rfl
    (by dsimp only [cLI]; rw [List.length_take, List.length_drop,
        hLenAll]; simp [mnLoopInitSteps]; omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.1 ⟨⟨hS.2.1.1, hS.2.1.2.1, hS.2.1.2.2.1⟩, trivial, trivial⟩
  let f3 := execXyzzBlock0 mnLoopInitSteps f2'
  have pc3 : f3.pc = 0x0a14#32 :=
    execXyzzBlock0_pc mnLoopInitSteps 0x0a10 f2' rfl (by decide) (by decide)
  have hObsLI : blockObs0 0x0a10 mnLoopInitSteps f2' =
      [mnStObs 0x0a10#32 (0x0f18#32 + 32#32), mnNsObs 0x0a12#32] := rfl
  have m3 : f3.mem = fun a => if a == 974#10 then 0#32 else mq2 a := by
    have hraw : f3.mem = fun a =>
      if a == (0x0f18#32 + 0x20#32).extractLsb' 2 10 then 0#32 else mq2 a := rfl
    rw [hraw, hS.2.1.2.2.2]
  have hpr3 : MemPresOutside 966 982 f3.mem fs.mem := fun a ha => by
    have hne : a ≠ 974#10 := fun h => by subst h; simp at ha
    rw [m3]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hpr2 a ha
  have hconstN3 : fsReadWords f3 675 8 = roConstNWords := by
    rw [← hconstN, ← memReadWords_eq_fsReadWords, ← memReadWords_eq_fsReadWords]
    exact memReadWords_congr_mn fun j hj => hpr3 _ (by rw [BitVec.toNat_ofNat]; omega)
  have hAcc3 : xyzzWordsVal (memReadWords f3.mem 966 8) =
      (if useC then xyzzWordsVal (memReadWords fs.mem (cPtr.toNat / 4) 8) else 0) := by
    rw [← hAcc2]; congr 1
    exact memReadWords_congr_mn fun j hj => by
      rw [m3]
      have hne : BitVec.ofNat 10 (966 + j) ≠ 974#10 := fun h => by
        have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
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
    mn_outer_loop (raSaved := ra) (m0 := fs.mem) haAl haLo haHi hbAl hbLo hbHi hbLt 8 (by decide)
      (fs := f3) (clks := cLp) pc3 rfl (BitVec.zero_add 8#32)
      (by rw [m3]; change mq2 981#10 = _; exact hm81_2)
      (by rw [m3]; change mq2 976#10 = _; exact hm76_2)
      (by rw [m3]; change mq2 978#10 = _; exact hm78_2)
      (by rw [m3]; change mq2 977#10 = _; exact hm77_2)
      (by rw [m3]; rfl)
      hAcc3 hcLt hconstN3 hpr3
      (by dsimp only [cLp]; rw [List.length_take, List.length_drop, hLenAll]; omega)
  simp only [↓reduceIte] at pc4
  have hm75_4' : f4.mem 975#10 = dst := by
    rw [hm75_4, m3]; change (if false = true then _ else mq2 975#10) = dst; exact hm75_2
  have hm77_4' : f4.mem 977#10 = ra := hm77_4
  have hf3_f : FifosEq f3 f2' :=
    ⟨(rfl : f3.f0 = qf0), (rfl : f3.f1 = qf1), (rfl : f3.f2 = qf2), (rfl : f3.f3 = qf3)⟩
  have hf4_f : FifosEq f4 fs := fifosEq_trans_mn ff4 (fifosEq_trans_mn hf3_f ff2)
  -- 5. Epilogue1 + csub_n + Epilogue2 + ret
  rcases f4 with ⟨pc4_, ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩,
    p26, p27, mp4, pf0, pf1, pf2, pf3⟩
  change pc4_ = 0x0a5e#32 at pc4; change p2 = 0x0f18#32 at x2_4; subst pc4_ p2
  let f4' : XyzzFastState :=
    ⟨0x0a5e#32, ⟨p1, 0x0f18#32, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩,
      p26, p27, mp4, pf0, pf1, pf2, pf3⟩
  have rEp1 := xyzzRun_block_anyClks 0x0a5e mnEpilPreSteps cEp1 f4' rfl
    (by dsimp only [cEp1]; rw [List.length_take, List.length_drop,
        hLenAll]; simp [mnEpilPreSteps]; omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨⟨hS.2.2.1.2.1, hS.2.2.1.2.2.1⟩, trivial, ⟨hS.2.1.2.1, hS.2.1.2.2.1⟩, trivial⟩
  let f5 := execXyzzBlock0 mnEpilPreSteps f4'
  have hObsEp1 : blockObs0 0x0a5e mnEpilPreSteps f4' =
      [ mnLdObs 0x0a5e#32 (0x0f18#32 + 36#32), mnNsObs 0x0a60#32
      , mnLdObs 0x0a62#32 (0x0f18#32 + 32#32) ] := rfl
  obtain ⟨f6, rJCs, pc6, x1_6, x2_6, _, _, x10_6, x11_6, x14_6, ff6, m6⟩ :=
    jal_x1_mn (fs := f5) (pc := 0x0a64) (tgt := 0x0544#32) (ret := 0x0a66#32) (clk := cJCs)
      (execXyzzBlock0_pc mnEpilPreSteps 0x0a5e f4' rfl (by decide) (by decide))
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
  have htop01 : mp4 974#10 = 0#32 ∨ mp4 974#10 = 1#32 := by
    by_cases h0 : (mp4 974#10).toNat = 0
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq (by
        have hle : (mp4 974#10).toNat ≤ 1 := htop4
        have : (1#32 : BitVec 32).toNat = 1 := rfl; omega))
  have hf5_f : FifosEq f5 f4' :=
    ⟨(rfl : f5.f0 = pf0), (rfl : f5.f1 = pf1), (rfl : f5.f2 = pf2), (rfl : f5.f3 = pf3)⟩
  have hf6_f : FifosEq f6 fs := fifosEq_trans_mn ff6 (fifosEq_trans_mn hf5_f hf4_f)
  have hf0_6 : f6.f0.entries = [] := by rw [hf6_f.1]; exact hf0
  have m6' : f6.mem = mp4 := m6.trans (rfl : f5.mem = mp4)
  have hconstN6 : fsReadWords f6 675 8 = roConstNWords := by
    rw [← hconstN, ← memReadWords_eq_fsReadWords, ← memReadWords_eq_fsReadWords]
    exact memReadWords_congr_mn fun j hj => by
      rw [m6']
      exact hpr4 _ (by rw [BitVec.toNat_ofNat]; omega)
  have hBound6 : xyzzWordsVal (fsReadWords f6 ((0x0f18#32 : BitVec 32).toNat / 4) 8) +
      (mp4 974#10).toNat * 2 ^ 256 < 2 * n256 := by
    rw [show (0x0f18#32 : BitVec 32).toNat / 4 = 966 by decide, ← memReadWords_eq_fsReadWords, m6']
    have hlt := n256_cios_final_lt hcLt haLt hbLt hqLt
    rw [Nat.mul_comm (mp4 974#10).toNat (2 ^ 256)]
    have hdiv : (if useC then xyzzWordsVal (memReadWords fs.mem (cPtr.toNat / 4) 8) else 0) +
        xyzzWordsVal (memReadWords fs.mem (aPtr.toNat / 4) 8) *
          xyzzWordsVal (memReadWords fs.mem (bPtr.toNat / 4) 8) + qVal * n256 =
        2 ^ 256 * (xyzzWordsVal (memReadWords mp4 966 8) + 2 ^ 256 * (mp4 974#10).toNat) :=
      hEq8.symm
    rw [hdiv, Nat.mul_div_right _ (by decide)] at hlt; exact hlt
  obtain ⟨f7, outWs, rCs, hOutLen, hOutMod, hOutLt, pc7, _, x2_7, _, _, _, hf0_7, f123_7, m7⟩ :=
    xyzz_csub_n_spec (fs := f6) (clks := cCs) pc6
      (x10_6.trans (by have h : f5.getR .x10 = mp4 ((0x0f18#32 + 0x24#32).extractLsb' 2 10) := rfl
                       rw [h, hS.2.2.1.2.2.2]; exact hm75_4'))
      (x11_6.trans (BitVec.zero_add 0x0f18#32))
      (x14_6.trans (by have h : f5.getR .x14 = mp4 ((0x0f18#32 + 0x20#32).extractLsb' 2 10) := rfl
                       rw [h, hS.2.1.2.2.2]))
      htop01 x1_6 hf0_6 hconstN6 hdAl (by omega) hdHi (by decide) (by decide)
      (Or.inr (Or.inr (by have h3864 : (0x0f18#32 : BitVec 32).toNat = 3864 := by decide
                          omega)))
      hBound6 (validRetPc_of_check mnRetPcs_ok (by simp))
      (by dsimp only [cCs]; rw [List.length_take, List.length_drop, hLenAll]; omega)
  have x2_7' : f7.getR .x2 = 0x0f18#32 := x2_7.trans (x2_6.trans (rfl : f5.getR .x2 = _))
  have hm977_7 : f7.mem 977#10 = ra := by
    rw [m7, memWriteWords_out (by rw [hOutLen]; omega)
      (Or.inl (by have : (977#10 : BitVec 10).toNat = 977 := rfl; omega)), m6']
    exact hm77_4'
  rcases f7 with ⟨pc7_, ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15⟩,
    t26, t27, mt7, ⟨tf0e, tf0l⟩, tf1, tf2, tf3⟩
  change pc7_ = 0x0a66#32 at pc7; change t2 = 0x0f18#32 at x2_7'; change tf0e = [] at hf0_7
  subst pc7_ t2 tf0e
  let f7' : XyzzFastState :=
    ⟨0x0a66#32, ⟨t1, 0x0f18#32, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15⟩,
      t26, t27, mt7, ⟨[], tf0l⟩, tf1, tf2, tf3⟩
  have rEp2 := xyzzRun_block_anyClks 0x0a66 mnEpilPostSteps cEp2 f7' rfl
    (by dsimp only [cEp2]; rw [List.length_take, List.length_drop,
        hLenAll]; simp [mnEpilPostSteps]; omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨⟨hS.2.2.2.2.1.2.1, hS.2.2.2.2.1.2.2.1⟩, trivial, trivial⟩
  obtain ⟨f8, hf8⟩ : ∃ s, execXyzzBlock0 mnEpilPostSteps f7' = s := ⟨_, rfl⟩
  rw [hf8] at rEp2
  have pc8 : f8.pc = 0x0a6a#32 := by
    rw [← hf8]; exact execXyzzBlock0_pc mnEpilPostSteps 0x0a66 f7' rfl (by decide) (by decide)
  have hObsEp2 : blockObs0 0x0a66 mnEpilPostSteps f7' =
      [mnLdObs 0x0a66#32 (0x0f18#32 + 44#32), mnNsObs 0x0a68#32] := rfl
  have x1_8 : f8.getR .x1 = ra := by
    have h : f8.getR .x1 = mt7 ((0x0f18#32 + 0x2c#32).extractLsb' 2 10) := by rw [← hf8]; rfl
    rw [h, hS.2.2.2.2.1.2.2.2]; exact hm977_7
  have x2_8 : f8.getR .x2 = 0x0f58#32 := by
    rw [← hf8]; change 0x0f18#32 + 0x40#32 = 0x0f58#32; decide
  have m8 : f8.mem = mt7 := by rw [← hf8]; rfl
  have f0_8 : f8.f0.entries = [] := by rw [← hf8]; rfl
  have f1_8 : f8.f1 = tf1 := by rw [← hf8]; rfl
  have f2_8 : f8.f2 = tf2 := by rw [← hf8]; rfl
  have f3_8 : f8.f3 = tf3 := by rw [← hf8]; rfl
  clear hf8
  have rRt := xyzzRun_jr_eq (r := .x1) (tgt := ra) (clk := cRt) pc8 x1_8 hret
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hfull : XyzzRun (feMacModNPcs useC)
      (feMacModNObs 0x0f58#32 dst aPtr bPtr cPtr useC) fs clks { f8 with pc := ra } :=
    xyzzRun_cast (((((((rPreI.trans rLI).trans rLp).trans rEp1).trans rJCs).trans
      rCs).trans rEp2).trans rRt)
      (by simp only [feMacModNPcs, List.append_assoc])
      (by rw [hObsLI, hObsEp1, hObsEp2]
          simp only [feMacModNObs, hSpEq, mnLdObs, mnNsObs, mnStObs,
            List.append_assoc, List.cons_append, List.nil_append])
      hSplit.symm
  have hDstWords : memReadWords f8.mem (dst.toNat / 4) 8 = outWs := by
    rw [m8, show mt7 = _ from m7, ← hOutLen]
    exact (memReadWords_eq_fsReadWords
      { f6 with mem :=
        memWriteWords f6.mem (dst.toNat / 4) outWs } (dst.toNat / 4) outWs.length).trans
      (fsReadWords_memWriteWords_same f6 (dst.toNat / 4) outWs (by rw [hOutLen]; omega))
  have hCongrOut : (2 ^ 256 * xyzzWordsVal (memReadWords f8.mem (dst.toNat / 4) 8)) % n256 =
      ((if useC then xyzzWordsVal (memReadWords fs.mem (cPtr.toNat / 4) 8) else 0) +
        xyzzWordsVal (memReadWords fs.mem (aPtr.toNat / 4) 8) *
          xyzzWordsVal (memReadWords fs.mem (bPtr.toNat / 4) 8)) % n256 := by
    rw [hDstWords, hOutMod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [show (0x0f18#32 : BitVec 32).toNat / 4 = 966 by decide, ← memReadWords_eq_fsReadWords, m6',
      Nat.mul_comm (mp4 974#10).toNat (2 ^ 256), hEq8, Nat.add_mul_mod_self_right]
  refine ⟨{ f8 with pc := ra }, hfull, rfl, x1_8, x2_8, by rw [hDstWords]; exact hOutLt,
    hCongrOut, f0_8,
    ⟨f1_8.trans (f123_7.1.trans hf6_f.2.1),
     f2_8.trans (f123_7.2.1.trans hf6_f.2.2.1),
     f3_8.trans (f123_7.2.2.trans hf6_f.2.2.2)⟩,
    fun a ha1 ha2 => ?_⟩
  change f8.mem a = fs.mem a
  rw [m8, show mt7 = _ from m7,
    memWriteWords_out (by rw [hOutLen]; omega) (by rw [hOutLen]; exact ha2), m6']
  exact hpr4 a ha1

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
