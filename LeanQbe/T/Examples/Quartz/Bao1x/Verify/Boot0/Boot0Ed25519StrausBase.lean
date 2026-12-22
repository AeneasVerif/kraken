/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519NafProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1Proof

/-!
# Phase-2B Tier 3C Base: `VerifyingKey::verify_raw` Straus Math & Compress/Epilogue Proof
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519StrausBase`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` RV32IMAC machine-code proofs directly over `Boot0Steps` on `bao1x-boot0.img`:

1. Pure mathematics for the Straus width-5 NAF double-scalar multiplication recurrence
   (`strausDigitStep`, `strausIterStep`, `strausLoopSpec`), exact 17-case width-5 NAF dispatch
   discharge (`naf5_dispatch_zero`, `naf5_dispatch_pos`, `naf5_dispatch_neg`), and
   `ProjectivePoint::as_extended` + `EdwardsPoint::compress` equivalence to RFC 8032
   `edPointEncode` (`projAsExt_scale_pm1`, `projAsExt_equiv`, `pow22501_pow2k5_mul_eq_feInv`,
   `compress_bytes_eq_edPointEncode`).
2. `CompletedWideBounds`, `StrausLoopContracts`, and reusable `CurveAt` step combinators.
3. **100% ZERO-ASSUMPTION** machine-code proof `bao1xBoot0_verify_raw_compress_epilogue_correct`
   (`0x6001_3688..0x6001_3802`, `ProjectivePoint::as_extended` + `EdwardsPoint::compress` +
   `memcpy(pOut32, 32)` + 13-reg epilogue + `sp += 4192` + `ret`), composing directly with
   zero-assumption `fe2625_mul`, `square_internal`, `fe2625_reduce`, `pow22501`, `pow2k`,
   `to_bytes`, `subtle::black_box`, and `memcpy`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Entry PCs & Pure Straus / Compression Mathematics -/

@[expose] def PC_VERIFY_RAW_INIT        : BitVec 32 := 0x6001_3490#32
@[expose] def PC_VERIFY_RAW_STRAUS_LOOP : BitVec 32 := 0x6001_34ea#32
@[expose] def PC_VERIFY_RAW_COMPRESS    : BitVec 32 := 0x6001_3688#32

private theorem sep_mp_str {P Q : Mem 32 → Prop} {m : Mem 32} (h : P = Q) (hm : m =⋆ P) :
    m =⋆ Q := h ▸ hm

private theorem nat_4_mul_le_of_valid {p : BitVec 32} {n : Nat} {w : Nat → BitVec 32}
    (h : (CryptoRegionV2.word p n w).Valid) : 4 * n ≤ 2 ^ 32 :=
  Nat.le_trans (Nat.le_add_left (4 * n) p.toNat) h.2

private theorem nat_4_mul_le_of_nw {p : BitVec 32} {n : Nat} (h : WordNoWrap p n) :
    4 * n ≤ 2 ^ 32 :=
  Nat.le_trans (Nat.le_add_left (4 * n) p.toNat) (Nat.le_of_lt h.2)

private theorem sep_rot5 {A B C D E F : Mem 32 → Prop} :
    (A ⋆ B) ⋆ C ⋆ D ⋆ E ⋆ F = B ⋆ C ⋆ D ⋆ E ⋆ (A ⋆ F) := by ac_rfl

/-- `ProjectivePoint::as_extended`: maps `(X:Y:Z)` to `(X·Z : Y·Z : Z² : X·Y) mod p25519`. -/
@[expose] def projAsExt (Q : ExtPoint) : ExtPoint :=
  ⟨feMul Q.X Q.Z, feMul Q.Y Q.Z, feMul Q.Z Q.Z, feMul Q.X Q.Y⟩

/-- One signed width-5 NAF digit update (`Q + d·P` for `d ∈ {0, ±1, ±3, ..., ±15}`). -/
@[expose] def strausDigitStep (Q P : ExtPoint) (d : UInt8) : ExtPoint :=
  let v := i8Val d
  if v > 0 then edPointAdd Q (edOddMul P ((v.natAbs - 1) / 2))
  else if v < 0 then edPointSub Q (edOddMul P ((v.natAbs - 1) / 2))
  else Q

/-- One Straus iteration: double `Q`, apply `aNaf` digit to `A`, apply `bNaf` digit to `B`. -/
@[expose] def strausIterStep (Q A B : ExtPoint) (a b : UInt8) : ExtPoint :=
  strausDigitStep (strausDigitStep (edPointDouble Q) A a) B b

/-- Full Straus downward loop specification from index `i0` down to `0` (`i0 + 1` steps). -/
@[expose] def strausLoopSpec (aNaf bNaf : Nat → UInt8) (A B : ExtPoint) :
    Nat → ExtPoint → ExtPoint
  | 0, Q => strausIterStep Q A B (aNaf 0) (bNaf 0)
  | i + 1, Q =>
      strausLoopSpec aNaf bNaf A B i (strausIterStep Q A B (aNaf (i + 1)) (bNaf (i + 1)))

private theorem p25519_pos' : 0 < p25519 := by decide
private theorem pm1_sq_mod' : ((p25519 - 1) * (p25519 - 1)) % p25519 = 1 := by decide

private theorem feMul_pm1_pm1_pair (a b : Nat) :
    feMul (feMul (p25519 - 1) a) (feMul (p25519 - 1) b) = feMul a b := by
  unfold feMul
  rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod,
      show (p25519 - 1) * a * ((p25519 - 1) * b) = ((p25519 - 1) * (p25519 - 1)) * (a * b) by
        ac_rfl,
      Nat.mul_mod, pm1_sq_mod', Nat.one_mul, Nat.mod_mod]

/-- Projective scaling by `-1 mod p25519` cancels unconditionally in `projAsExt`. -/
theorem projAsExt_scale_pm1 (P Q : ExtPoint)
    (hX : P.X % p25519 = feMul (p25519 - 1) Q.X)
    (hY : P.Y % p25519 = feMul (p25519 - 1) Q.Y)
    (hZ : P.Z % p25519 = feMul (p25519 - 1) Q.Z) :
    projAsExt P = projAsExt Q := by
  unfold projAsExt
  have hXm := hX.trans (feMul_mod_p _ _).symm
  have hYm := hY.trans (feMul_mod_p _ _).symm
  have hZm := hZ.trans (feMul_mod_p _ _).symm
  congr 1
  · exact (feMul_mod_congr hXm hZm).trans (feMul_pm1_pm1_pair _ _)
  · exact (feMul_mod_congr hYm hZm).trans (feMul_pm1_pm1_pair _ _)
  · exact (feMul_mod_congr hZm hZm).trans (feMul_pm1_pm1_pair _ _)
  · exact (feMul_mod_congr hXm hYm).trans (feMul_pm1_pm1_pair _ _)

theorem projAsExt_mod_congr (P Q : ExtPoint)
    (hX : P.X % p25519 = Q.X % p25519) (hY : P.Y % p25519 = Q.Y % p25519)
    (hZ : P.Z % p25519 = Q.Z % p25519) : projAsExt P = projAsExt Q := by
  unfold projAsExt; congr 1
  · exact feMul_mod_congr hX hZ
  · exact feMul_mod_congr hY hZ
  · exact feMul_mod_congr hZ hZ
  · exact feMul_mod_congr hX hY

/-- `ProjectivePoint::as_extended` always yields a projectively equivalent extended point. -/
theorem projAsExt_equiv (Q : ExtPoint) : (projAsExt Q).Equiv Q := by
  unfold projAsExt ExtPoint.Equiv feMul; dsimp only
  constructor
  · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_mod Q.X, Nat.mod_mod, ← Nat.mul_mod]
    congr 1; ac_rfl
  · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_mod Q.Y, Nat.mod_mod, ← Nat.mul_mod]
    congr 1; ac_rfl

private theorem nat_pow_mod_congr' {a b e m : Nat} (h : a % m = b % m) :
    a ^ e % m = b ^ e % m := by
  induction e with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, h, ← Nat.mul_mod]

private theorem fePow250m1_mod_congr {a b : Nat} (h : a % p25519 = b % p25519) :
    fePow250m1 a = fePow250m1 b := by
  unfold fePow250m1; rw [h]

private theorem feSqrN_eq_pow' (n a : Nat) : feSqrN n a = a ^ (2 ^ n) % p25519 := by
  induction n with
  | zero => change a % p25519 = a ^ 1 % p25519; rw [Nat.pow_one]
  | succ k ih =>
    change feSqr (feSqrN k a) = _
    unfold feSqr
    rw [ih, ← Nat.mul_mod, ← Nat.pow_two, ← Nat.pow_mul,
        show 2 ^ k * 2 = 2 ^ (k + 1) by rw [Nat.pow_succ]]

/-- `pow22501` + `pow2k(5)` + `mul` computes `feInvChain z = feInv z`. -/
private theorem pow22501_pow2k5_mul_eq_feInv (z : Nat) :
    feMul ((fePow250m1 z) ^ (2 ^ 5) % p25519) (z ^ 11 % p25519) = feInv z := by
  rw [← feInvChain_eq_feInv]; unfold feInvChain; dsimp only
  have hx2 : feMul (feSqr (z % p25519))
      (feMul (z % p25519) (feSqrN 2 (feSqr (z % p25519)))) = z ^ 11 % p25519 := by
    rw [feSqrN_eq_pow' 2]; unfold feSqr feMul
    have h8 : ((z % p25519) * (z % p25519) % p25519) ^ (2 ^ 2) % p25519 = z ^ 8 % p25519 := by
      rw [← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_mod]
    have h2 : (z % p25519) * (z % p25519) % p25519 = z ^ 2 % p25519 := by
      rw [← Nat.mul_mod, ← Nat.pow_two]
    rw [h8, h2, ← Nat.mul_mod z (z ^ 8), ← Nat.mul_mod (z ^ 2)]
    rw [show z ^ 2 * (z * z ^ 8) = z ^ 11 by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl]
  rw [feSqrN_eq_pow' 5, hx2]

private theorem edPointEncode_projAsExt_aux (a z e : Nat)
    (hE : 2 * e + 1 = e + (p25519 - 1)) (hF : z ^ (p25519 - 1) % p25519 = 1) :
    feMul (feMul a z) ((feMul z z) ^ e % p25519) = feMul a (z ^ e % p25519) := by
  unfold feMul
  have h1 : (z * z % p25519) ^ e % p25519 = z ^ (2 * e) % p25519 := by
    refine (nat_pow_mod_congr' (Nat.mod_mod (z * z) p25519)).trans ?_
    rw [← Nat.pow_two z, ← Nat.pow_mul z 2 e]
  rw [h1, Nat.mul_mod (a * z % p25519), Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_assoc, Nat.mul_comm z, show z ^ (2 * e) * z = z ^ (2 * e + 1) by
        rw [Nat.pow_add, Nat.pow_one],
      hE, Nat.pow_add, Nat.mul_mod a, Nat.mul_mod (z ^ e), hF, Nat.mul_one,
      Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_mod_mod]

/-- Under Fermat's Little Theorem (`Q.Z^(p25519 - 1) ≡ 1`), `edPointEncode (projAsExt Q) =
`edPointEncode Q`. -/
private theorem edPointEncode_projAsExt_of_fermat {Q : ExtPoint}
    (hF : Q.Z ^ (p25519 - 1) % p25519 = 1) :
    edPointEncode (projAsExt Q) = edPointEncode Q := by
  unfold edPointEncode projAsExt; dsimp only
  rw [feInv_eq_pow, feInv_eq_pow]
  rw [edPointEncode_projAsExt_aux Q.X Q.Z (p25519 - 2) (by decide) hF,
      edPointEncode_projAsExt_aux Q.Y Q.Z (p25519 - 2) (by decide) hF]

theorem edPointDouble_mod_congr (P Q : ExtPoint)
    (hX : P.X % p25519 = Q.X % p25519) (hY : P.Y % p25519 = Q.Y % p25519)
    (hZ : P.Z % p25519 = Q.Z % p25519) : edPointDouble P = edPointDouble Q := by
  unfold edPointDouble
  rw [feSqr_mod_congr hX, feSqr_mod_congr hY, feSqr_mod_congr hZ, feAdd_mod_congr hX hY]

theorem edPointAdd_mod_left (P1 P2 Q : ExtPoint)
    (hX : P1.X % p25519 = P2.X % p25519) (hY : P1.Y % p25519 = P2.Y % p25519)
    (hZ : P1.Z % p25519 = P2.Z % p25519) (hT : P1.T % p25519 = P2.T % p25519) :
    edPointAdd P1 Q = edPointAdd P2 Q := by
  unfold edPointAdd
  rw [feSub_mod_congr hY hX, feAdd_mod_congr hY hX, feMul_mod_congr rfl hT, feMul_mod_congr hZ rfl]

theorem edPointSub_mod_left (P1 P2 Q : ExtPoint)
    (hX : P1.X % p25519 = P2.X % p25519) (hY : P1.Y % p25519 = P2.Y % p25519)
    (hZ : P1.Z % p25519 = P2.Z % p25519) (hT : P1.T % p25519 = P2.T % p25519) :
    edPointSub P1 Q = edPointSub P2 Q :=
  edPointAdd_mod_left P1 P2 (edPointNeg Q) hX hY hZ hT

/-- `-1`-scaling invariance on the left operand of `edPointSub`. -/
theorem edPointSub_scale_pm1_left (P1 P2 Q : ExtPoint)
    (hX : P1.X % p25519 = feMul (p25519 - 1) P2.X)
    (hY : P1.Y % p25519 = feMul (p25519 - 1) P2.Y)
    (hZ : P1.Z % p25519 = feMul (p25519 - 1) P2.Z)
    (hT : P1.T % p25519 = feMul (p25519 - 1) P2.T) :
    edPointSub P1 Q = edPointSub P2 Q :=
  edPointAdd_scale_pm1_left P2 P1 (edPointNeg Q) hX hY hZ hT

private theorem edPointNeg_onCurve {Q : ExtPoint} (hQ : Q.OnCurve) : (edPointNeg Q).OnCurve := by
  rcases hQ with ⟨_, _, _, _, hC, hT⟩
  unfold edPointNeg ExtPoint.OnCurve; dsimp only
  have hp := p25519_pos'
  have hNegSq : ∀ a : Nat, (feNeg a * feNeg a) % p25519 = (a * a) % p25519 := fun a => by
    change feMul (feNeg a) (feNeg a) = feMul a a
    rw [feNeg_eq_mul_pm1, feMul_pm1_pm1_pair]
  have hNegMul : ∀ a b : Nat, (feNeg a * b) % p25519 = feNeg (a * b) % p25519 := fun a b => by
    rw [feNeg_eq_mul_pm1 a, feNeg_eq_mul_pm1 (a * b)]; unfold feMul
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mod_mod]
  refine ⟨feNeg_lt _, Nat.mod_lt _ hp, Nat.mod_lt _ hp, feNeg_lt _, ?_, ?_⟩
  · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hC]
    rw [Nat.add_mod (feNeg Q.X * feNeg Q.X + _), Nat.add_mod (feNeg Q.X * feNeg Q.X),
        hNegSq Q.X, Nat.mul_mod (Q.Z % p25519), Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod edD (feNeg Q.T * feNeg Q.T), hNegSq Q.T, ← Nat.mul_mod,
        ← Nat.add_mod (Q.X * Q.X), ← Nat.add_mod (Q.X * Q.X + Q.Z * Q.Z)]
  · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hNegMul Q.X Q.Y,
        Nat.mul_mod (Q.Z % p25519), Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_comm Q.Z (feNeg Q.T), hNegMul Q.T Q.Z, Nat.mul_comm Q.T Q.Z]
    unfold feNeg feSub; rw [hT]

private theorem strausDigitStep_onCurve {Q P : ExtPoint} (hQ : Q.OnCurve) (hP : P.OnCurve)
    (d : UInt8) :
    (strausDigitStep Q P d).OnCurve := by
  unfold strausDigitStep; dsimp only
  split
  · exact edPointAdd_onCurve hQ (edOddMul_onCurve hP _)
  · split
    · exact edPointAdd_onCurve hQ (edPointNeg_onCurve (edOddMul_onCurve hP _))
    · exact hQ

private theorem strausLoopSpec_onCurve {aNaf bNaf : Nat → UInt8} {A B : ExtPoint}
    (hA : A.OnCurve) (hB : B.OnCurve) :
    ∀ (i : Nat) (Q : ExtPoint), Q.OnCurve → (strausLoopSpec aNaf bNaf A B i Q).OnCurve
  | 0, _, hQ =>
      strausDigitStep_onCurve (strausDigitStep_onCurve (edPointDouble_onCurve hQ) hA _) hB _
  | i + 1, _, hQ =>
      strausLoopSpec_onCurve hA hB i _
        (strausDigitStep_onCurve (strausDigitStep_onCurve (edPointDouble_onCurve hQ) hA _) hB _)

/-! ### Exact 17-Case Width-5 NAF Dispatch Algebra (Discharging All 4 Panic Edges!) -/

private def isNaf5Byte (b : UInt8) : Bool :=
  b == 0 || b == 1 || b == 3 || b == 5 || b == 7 || b == 9 || b == 11 || b == 13 || b == 15 ||
  b == 241 || b == 243 || b == 245 || b == 247 || b == 249 || b == 251 || b == 253 || b == 255

private def naf5ValidBool (u : UInt8) : Bool :=
  let v := i8Val u
  v == 0 || (v % 2 != 0 && decide (-15 ≤ v) && decide (v ≤ 15))

private theorem naf5ValidBool_of_digit {u : UInt8} (h : naf5ValidDigit u) :
    naf5ValidBool u = true := by
  unfold naf5ValidBool; dsimp only
  rcases h with h0 | ⟨hOdd, hLo, hHi⟩
  · rw [h0]; rfl
  · rw [Bool.or_eq_true]; right
    rw [Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨⟨hOdd, hLo⟩, hHi⟩

private def checkNaf5Tree : Nat → Nat → Bool
  | 0, k => let u := UInt8.ofNat k; !naf5ValidBool u || isNaf5Byte u
  | d + 1, k => checkNaf5Tree d k && checkNaf5Tree d (k + 2 ^ d)

private theorem checkNaf5Tree_sound : ∀ (d k j : Nat),
    checkNaf5Tree d k = true → j < 2 ^ d →
    (!naf5ValidBool (UInt8.ofNat (k + j)) || isNaf5Byte (UInt8.ofNat (k + j))) = true
  | 0, k, j, h, hj => by
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst hj0; rw [Nat.add_zero]; exact h
  | d + 1, k, j, h, hj => by
    unfold checkNaf5Tree at h
    rcases (Bool.and_eq_true _ _).mp h with ⟨hL, hR⟩
    by_cases hlt : j < 2 ^ d
    · exact checkNaf5Tree_sound d k j hL hlt
    · have hge : 2 ^ d ≤ j := Nat.le_of_not_lt hlt
      have hj' : j - 2 ^ d < 2 ^ d := by
        rw [Nat.pow_succ, Nat.mul_two] at hj
        exact Nat.sub_lt_left_of_lt_add hge hj
      have hEq : k + 2 ^ d + (j - 2 ^ d) = k + j := by
        rw [Nat.add_assoc, Nat.add_sub_of_le hge]
      rw [← hEq]
      exact checkNaf5Tree_sound d (k + 2 ^ d) (j - 2 ^ d) hR hj'

private theorem naf5ValidDigit_isNaf5Byte_all : checkNaf5Tree 8 0 = true := by decide

private theorem naf5ValidDigit_cases {b : UInt8} (h : naf5ValidDigit b) :
    b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 9 ∨ b = 11 ∨ b = 13 ∨ b = 15 ∨
    b = 241 ∨ b = 243 ∨ b = 245 ∨ b = 247 ∨ b = 249 ∨ b = 251 ∨ b = 253 ∨ b = 255 := by
  have hMem := checkNaf5Tree_sound 8 0 b.toNat naf5ValidDigit_isNaf5Byte_all b.toBitVec.isLt
  rw [Nat.zero_add] at hMem
  have hEqB : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
  rw [hEqB, Bool.or_eq_true] at hMem
  have hIs : isNaf5Byte b = true := by
    rcases hMem with hNot | hOk
    · rw [naf5ValidBool_of_digit h] at hNot; cases hNot
    · exact hOk
  unfold isNaf5Byte at hIs
  simp only [Bool.or_eq_true, beq_iff_eq] at hIs
  rcases hIs with
    ((((((((((((((((h0 | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0) |
      h0) | h0) | h0) | h0) | h0) <;>
    simp only [h0, true_or, or_true]

/-- Exact Straus dispatch characterization for every valid width-5 NAF digit (`d = 0`, `d > 0`,
or `d < 0`), discharging the `BGEU < 16` panic guard and proving the `160 * idx` table offset! -/
theorem naf5_dispatch_spec {b : UInt8} (h : naf5ValidDigit b) :
    let s1 : BitVec 32 := b.toBitVec.signExtend 32
    let tag : BitVec 32 :=
      ((if (0#32).slt s1 then 1#32 else 0#32) - (if s1.slt 0#32 then 1#32 else 0#32)) &&& 255#32
    let idx : Nat := ((i8Val b).natAbs - 1) / 2
    (i8Val b = 0 → tag = 0#32) ∧
    (i8Val b > 0 → tag = 1#32 ∧ (s1 &&& 255#32).ult 16#32 = true ∧ idx < 8 ∧
      (s1.ushiftRight 1 <<< 7) + (s1.ushiftRight 1 <<< 5) = BitVec.ofNat 32 (160 * idx)) ∧
    (i8Val b < 0 → tag ≠ 0#32 ∧ tag ≠ 1#32 ∧
      let neg := 0#32 - (s1 &&& 255#32)
      let iSh := ((neg <<< 24).sshiftRight 24).ushiftRight 1
      (neg &&& 255#32).ult 16#32 = true ∧ idx < 8 ∧
      (iSh <<< 7) + (iSh <<< 5) = BitVec.ofNat 32 (160 * idx)) := by
  rcases naf5ValidDigit_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### Exact Byte-31 Sign-Bit Compression Identity (`to_bytes` + `XOR << 7` = `edPointEncode`) -/

private theorem nat_lt2_cases_str {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ m => exact absurd h (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.zero_le m) 2))

private theorem xor_128_eq_add (n : Nat) (hn : n < 128) : 128 ^^^ n = n + 128 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor]
  by_cases h7 : k < 7
  · have h128 : (128 : Nat).testBit k = false := by
      rw [show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_two_pow]
      exact decide_eq_false (Nat.ne_of_gt h7)
    rw [h128, Bool.false_xor]
    have hk6 : k ≤ 6 := Nat.le_of_lt_succ h7
    have h7k : 7 - k = (6 - k) + 1 := by
      rw [show (7 : Nat) = 6 + 1 from rfl, Nat.sub_add_comm hk6]
    have hk7 : k + (7 - k) = 7 := Nat.add_sub_of_le (Nat.le_of_lt h7)
    have hD : (128 : Nat) = 2 ^ k * (2 * 2 ^ (6 - k)) := by
      rw [show 2 * 2 ^ (6 - k) = 2 ^ (7 - k) by rw [Nat.mul_comm, h7k, Nat.pow_succ],
          ← Nat.pow_add, hk7]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hD, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
        Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two, Nat.add_mul_mod_self_left]
  · by_cases heq : k = 7
    · subst heq
      have hn7 : n.testBit 7 = false := Nat.testBit_lt_two_pow hn
      rw [hn7, show (128 : Nat).testBit 7 = true from rfl, Bool.xor_false]
      have hDiv : (n + 128) / 128 = 1 := by
        rw [show n + 128 = n + 1 * 128 by rw [Nat.one_mul],
            Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hn, Nat.zero_add]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 7 = 128 from rfl, hDiv]
      rfl
    · have hgt : 7 < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h7) (Ne.symm heq)
      have h128 : (128 : Nat).testBit k = false := by
        rw [show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_two_pow]
        exact decide_eq_false (Nat.ne_of_lt hgt)
      have h2k : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hgt
      have hn0 : n.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_trans hn (by decide)) h2k)
      have hna0 : (n + 128).testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hn 128) h2k)
      rw [h128, hn0, hna0]; rfl

private theorem u8_setBit7_xor_toNat (u : UInt8) (hu : u.toNat < 128) (xb : Nat) (hxb : xb < 2) :
    (UInt8.ofBitVec (((BitVec.ofNat 32 xb <<< 7) ^^^ u.toBitVec.zeroExtend 32).setWidth 8)).toNat =
      u.toNat + xb * 128 := by
  change (((BitVec.ofNat 32 xb <<< 7) ^^^ u.toBitVec.setWidth 32).setWidth 8).toNat = _
  have htn : u.toBitVec.toNat = u.toNat := rfl
  have hu32 : u.toNat < 2 ^ 32 := Nat.lt_trans hu (by decide)
  have hu8 : u.toNat < 2 ^ 8 := Nat.lt_trans hu (by decide)
  rcases nat_lt2_cases_str hxb with rfl | rfl
  · rw [show (BitVec.ofNat 32 0 <<< 7 : BitVec 32) = 0#32 from rfl, BitVec.zero_xor,
        BitVec.toNat_setWidth, BitVec.toNat_setWidth, htn,
        Nat.mod_eq_of_lt hu32, Nat.mod_eq_of_lt hu8, Nat.zero_mul, Nat.add_zero]
  · rw [show (BitVec.ofNat 32 1 <<< 7 : BitVec 32) = 128#32 from rfl,
        BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_setWidth, htn,
        show (128#32 : BitVec 32).toNat = 128 from rfl,
        Nat.mod_eq_of_lt hu32, xor_128_eq_add u.toNat hu,
        Nat.mod_eq_of_lt (Nat.add_lt_add_right hu 128), Nat.one_mul]

/-- Exact compression byte-packing theorem: setting bit 7 of `yB 31` via `XOR (xB 0 & 1) << 7`
yields `natToLEBytes 32 (y + (x % 2) * 2 ^ 255) = edPointEncode ...`! -/
private theorem compress_bytes_eq_edPointEncode (yB xB : Nat → UInt8) (y x : Nat)
    (hy : leBytesToNat ((List.range 32).map yB) = y) (hyLt : y < p25519)
    (hx : leBytesToNat ((List.range 32).map xB) = x) :
    let xb := (xB 0).toNat % 2
    let b31 := UInt8.ofBitVec (((BitVec.ofNat 32 xb <<< 7) ^^^
      (yB 31).toBitVec.zeroExtend 32).setWidth 8)
    let outB : Nat → UInt8 := fun j => if j == 31 then b31 else yB j
    (List.range 32).map outB = natToLEBytes 32 (y + (x % 2) * 2 ^ 255) := by
  intro xb b31 outB
  have hxMod : xb = x % 2 := by
    rw [← hx, show (32 : Nat) = 1 + 31 from rfl, List.range_add, List.map_append,
        leBytesToNat_append]
    simp only [List.range_one, List.map_cons, List.map_nil, List.length_cons, List.length_nil]
    change (xB 0).toNat % 2 = ((xB 0).toNat + 256 * 0 + 2 ^ (8 * 1) * _) % 2
    rw [Nat.mul_zero, Nat.add_zero, show 2 ^ (8 * 1) = 2 * 128 from rfl, Nat.mul_assoc,
        Nat.add_mul_mod_self_left]
  have hSplit : ∀ f : Nat → UInt8,
      leBytesToNat ((List.range 32).map f) =
        leBytesToNat ((List.range 31).map f) + 2 ^ 248 * (f 31).toNat := fun f => by
    rw [List.range_succ, List.map_append, List.map_singleton, leBytesToNat_append,
        List.length_map, List.length_range]
    change _ = _ + 2 ^ 248 * (f 31).toNat
    have h1 : leBytesToNat [f 31] = (f 31).toNat := by
      change (f 31).toNat + 256 * 0 = _; rw [Nat.mul_zero, Nat.add_zero]
    rw [h1, show 8 * 31 = 248 from rfl]
  have hy31 : (yB 31).toNat < 128 := by
    have hY := hSplit yB; rw [hy] at hY
    have hpLt : p25519 < 2 ^ 255 := by decide
    have hPow : (2 : Nat) ^ 255 = 2 ^ 248 * 128 := by decide
    have hGe : 2 ^ 248 * (yB 31).toNat < 2 ^ 248 * 128 := by
      rw [← hPow]
      exact Nat.lt_of_le_of_lt (hY ▸ Nat.le_add_left _ _) (Nat.lt_trans hyLt hpLt)
    exact Nat.lt_of_mul_lt_mul_left hGe
  have hPre : (List.range 31).map outB = (List.range 31).map yB := by
    apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
    dsimp only [outB]
    rw [beq_false_of_ne (Nat.ne_of_lt hj)]; rfl
  have hOutVal : leBytesToNat ((List.range 32).map outB) = y + (x % 2) * 2 ^ 255 := by
    rw [hSplit outB, hPre]
    have hOut31 : outB 31 = b31 := rfl
    rw [hOut31, u8_setBit7_xor_toNat (yB 31) hy31 xb (Nat.mod_lt _ (by decide)),
        Nat.mul_add, ← Nat.add_assoc, ← hSplit yB, hy, ← hxMod,
        show 2 ^ 248 * (xb * 128) = xb * (2 ^ 248 * 128) by ac_rfl,
        show (2 : Nat) ^ 248 * 128 = 2 ^ 255 by decide]
  rw [← hOutVal]
  have h := natToLEBytes_leBytesToNat ((List.range 32).map outB)
  simp only [List.length_map, List.length_range] at h
  exact h.symm

/-! ## 2. `CompletedWideBounds`, `StrausLoopContracts`, & ZERO-Assumption Step Combinators -/

/-- Exact unreduced `CompletedPoint` limb-bound invariant preserved by `ProjectivePoint::double`,
`EdwardsPoint::add(ProjectiveNielsPoint)`, and `EdwardsPoint::sub(ProjectiveNielsPoint)`:
guarantees every `CompletedPoint::{as_extended,as_projective}` product stays `< 2 ^ 63`. -/
@[expose] def CompletedWideBounds (xW yW zW tW : Nat → BitVec 32) : Prop :=
  Fe2625Bnd (2 ^ 26) xW ∧ Fe2625Bnd (2 ^ 27) yW ∧
  ((Fe2625Bnd (3 * 2 ^ 26) zW ∧ Fe2625Bnd (2 ^ 26) tW) ∨
   (Fe2625Bnd (2 ^ 26) zW ∧ Fe2625Bnd (3 * 2 ^ 26) tW))

/-- Modular contracts for the Straus loop (`Boot0Ed25519CurveClosed` instantiates these
with zero assumptions). -/
structure StrausLoopContracts (env : MmioEnv 32) where
  base : CurveBaseContracts env
  asExtStack : Nat
  hAsExtPos : 0 < asExtStack
  asProjStack : Nat
  hAsProjPos : 0 < asProjStack
  completedAsExt : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pOut pIn : BitVec 32) (stackW o0 o1 o2 o3 xW yW zW tW : Nat → BitVec 32)
      (ra : BitVec 32),
    st.mach.pc = pc64 PC_COMPLETED_AS_EXT →
    st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * asExtStack) →
    st.mach.data.regs.get .a0 = pOut → st.mach.data.regs.get .a1 = pIn →
    st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    (CryptoRegionV2.word spBase asExtStack stackW).Valid →
    ExtPointValid pOut → ExtPointValid pIn →
    CompletedWideBounds xW yW zW tW →
    (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase asExtStack stackW).asSep ⋆
      ExtPointRegion pOut o0 o1 o2 o3 ⋆ ExtPointRegion pIn xW yW zW tW ⋆ frame) →
    ∃ (k : Nat) (st' : MmioState 32) (stackW' exW eyW ezW etW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * asExtStack) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase asExtStack stackW').asSep ⋆
        ExtPointRegion pOut exW eyW ezW etW ⋆ ExtPointRegion pIn xW yW zW tW ⋆ frame) ∧
      feVal exW % p25519 = feMul (feVal xW) (feVal tW) ∧
      feVal eyW % p25519 = feMul (feVal yW) (feVal zW) ∧
      feVal ezW % p25519 = feMul (feVal zW) (feVal tW) ∧
      feVal etW % p25519 = feMul (feVal xW) (feVal yW) ∧
      Fe2625Bnd (2 ^ 26) exW ∧ Fe2625Bnd (2 ^ 26) eyW ∧
      Fe2625Bnd (2 ^ 26) ezW ∧ Fe2625Bnd (2 ^ 26) etW
  completedAsProj : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pOut pIn : BitVec 32) (stackW o0 o1 o2 xW yW zW tW : Nat → BitVec 32)
      (ra : BitVec 32),
    st.mach.pc = pc64 PC_COMPLETED_AS_PROJ →
    st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * asProjStack) →
    st.mach.data.regs.get .a0 = pOut → st.mach.data.regs.get .a1 = pIn →
    st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    (CryptoRegionV2.word spBase asProjStack stackW).Valid →
    ProjPointValid pOut → ExtPointValid pIn →
    CompletedWideBounds xW yW zW tW →
    (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase asProjStack stackW).asSep ⋆
      ProjPointRegion pOut o0 o1 o2 ⋆ ExtPointRegion pIn xW yW zW tW ⋆ frame) →
    ∃ (k : Nat) (st' : MmioState 32) (stackW' pxW pyW pzW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * asProjStack) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase asProjStack stackW').asSep ⋆
        ProjPointRegion pOut pxW pyW pzW ⋆ ExtPointRegion pIn xW yW zW tW ⋆ frame) ∧
      feVal pxW % p25519 = feMul (feVal xW) (feVal tW) ∧
      feVal pyW % p25519 = feMul (feVal yW) (feVal zW) ∧
      feVal pzW % p25519 = feMul (feVal zW) (feVal tW) ∧
      Fe2625Bnd (2 ^ 26) pxW ∧ Fe2625Bnd (2 ^ 26) pyW ∧ Fe2625Bnd (2 ^ 26) pzW

theorem curveCalleeRegs_of_rvCalleeSaved' {rf1 rf2 : RegFile 32}
    (h : ∀ r ∈ rvCalleeSaved, rf1.get r = rf2.get r) :
    ∀ r ∈ curveCalleeRegs, rf1.get r = rf2.get r := h

private theorem fe2625Bnd27_of_tight {w : Nat → BitVec 32}
    (h : Fe2625TightBound (fun i => w i.val)) : Fe2625Bnd (2 ^ 27) w := by
  intro i hi; have h1 := h ⟨i, hi⟩; dsimp only at h1
  split at h1
  · exact Nat.lt_trans h1 (by decide)
  · exact Nat.lt_trans h1 (by decide)

/-- ZERO-ASSUMPTION aligned `memcpy` step combinator for any `nW ≥ 4`. -/
theorem stepMemcpyN_zero {env : MmioEnv 32} {st0 s : MmioState 32}
    {spCal pD pS pc0 : BitVec 32} {calWords nW : Nat}
    {cW dInit sW : Nat → BitVec 32} {c0 : CurveCal12} {M fr : Mem 32 → Prop}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hNGe : 4 ≤ nW) (hLe : 4 ≤ calWords)
    (hVC : (CryptoRegionV2.word spCal calWords cW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hDAl : pD.toNat % 4 = 0) (hDNW : pD.toNat + 4 * nW < 2 ^ 32)
    (hSAl : pS.toNat % 4 = 0) (hSNW : pS.toNat + 4 * nW < 2 ^ 32)
    (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.word pD nW dInit).asSep ⋆ (CryptoRegionV2.word pS nW sW).asSep ⋆ fr)
    (hA0e : a0e = pD) (hA1e : a1e = pS)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      PC_MEMCPY (spCal + BitVec.ofNat 32 (4 * calWords)) c1
      (raC, a0e, a1e, BitVec.ofNat 32 (4 * nW))) :
    ∃ (s' : MmioState 32) (cW' : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.word pD nW sW).asSep ⋆ (CryptoRegionV2.word pS nW sW).asSep ⋆ fr) := by
  rcases aluStep_curveAt tr hChk _ PC_MEMCPY _ c1 _ (hAt.reframe hMF) hRun
    with ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩
  rcases carve_top_stack (by decide : 0 < 4) (calW := cW) hLe hVC with ⟨_, hVT, hSpT, hSpEq⟩
  rw [hSpEq] at hM1
  have hSub4 : 4 * (calWords - 4) + 16 = 4 * calWords := by
    rw [show (16 : Nat) = 4 * 4 from rfl, ← Nat.mul_add, Nat.sub_add_cancel hLe]
  have hSumLt : spCal.toNat + 4 * (calWords - 4) < 2 ^ 32 :=
    Nat.lt_trans (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (by decide))
      hSub4) spCal.toNat) hCalNW
  have hOffLt : 4 * (calWords - 4) < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hSumLt
  have hVTLt : (spCal + BitVec.ofNat 32 (4 * (calWords - 4))).toNat + 16 < 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffLt, Nat.mod_eq_of_lt hSumLt,
        Nat.add_assoc, hSub4]
    exact hCalNW
  rcases bao1xBoot0_memcpy_aligned_correct env s1
      ((CryptoRegionV2.word spCal (calWords - 4) cW).asSep ⋆ fr)
      (spCal + BitVec.ofNat 32 (4 * (calWords - 4))) pD pS raC nW
      (fun i => cW (calWords - 4 + i)) dInit sW hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO)).trans hA1e)
      ((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO))
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hNGe hVT.1 hVTLt hDAl hDNW hSAl hSNW
      (sep_mp_str (by ac_rfl) hM1)
    with ⟨_, s2, tW', hB2, hL2, hPc2, _, hSp2, hC2, hM2⟩
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 4 then cW i else tW' (i - (calWords - 4))
  refine ⟨s2, cW', ⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs (curveCalleeRegs_of_rvCalleeSaved' hC2)).trans hC1, ?_⟩
  rw [← glue_top_stack (spCal := spCal) cW tW' hLe (nat_4_mul_le_of_valid hVC)]
  exact sep_mp_str (by ac_rfl) hM2

/-- ZERO-ASSUMPTION aligned `memset(dst, 0, 40)` step combinator. -/
theorem stepMemsetZero40 {env : MmioEnv 32} {st0 s : MmioState 32}
    {spCal pD pc0 : BitVec 32} {calWords : Nat}
    {dInit : Nat → BitVec 32} {c0 : CurveCal12} {M fr : Mem 32 → Prop}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e : BitVec 32) (c1 : CurveCal12)
    (hDAl : pD.toNat % 4 = 0) (hDNW : pD.toNat + 40 < 2 ^ 32) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word pD 10 dInit).asSep ⋆ fr) (hA0e : a0e = pD)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      PC_MEMSET (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, 0#32, 40#32)) :
    ∃ (s' : MmioState 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word pD 10 (fun _ => 0#32)).asSep ⋆ fr) ∧
      feVal (fun _ => 0#32) = 0 ∧ Fe2625Bnd (2 ^ 26) (fun _ => 0#32) := by
  rcases aluStep_curveAt tr hChk _ PC_MEMSET _ c1 _ (hAt.reframe hMF) hRun
    with ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩
  rcases bao1xBoot0_memset_aligned_correct env s1 fr pD 0#32 raC 10 dInit hPc1
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      ((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO))
      ((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO))
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl (by decide) hDAl hDNW hM1
    with ⟨_, s2, hB2, hL2, hPc2, _, hSp2, hC2, hM2⟩
  have hZ0 : ((0#32 : BitVec 32) &&& 255#32) * 0x01010101#32 = 0#32 := rfl
  rw [hZ0] at hM2
  exact ⟨s2, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSp1,
    (cal12_eq_of_curveCalleeRegs (curveCalleeRegs_of_rvCalleeSaved' hC2)).trans hC1, hM2⟩,
    by decide, fun _ _ => (by decide : (0#32 : BitVec 32).toNat < 2 ^ 26)⟩

/-- ZERO-ASSUMPTION `FieldElement2625::mul` (`0x6000_f630`, 1255 steps, 224w stack) returning
`Fe2625TightBound` on output for any `< 2 ^ 27` inputs. -/
private theorem stepMulTight {env : MmioEnv 32} {st0 s : MmioState 32}
    {spCal pO pA pB pc0 : BitVec 32} {calWords : Nat}
    {cW oInit aW bW : Nat → BitVec 32} {c0 : CurveCal12} {M fr : Mem 32 → Prop}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e a2e : BitVec 32) (c1 : CurveCal12)
    (hLe : 224 ≤ calWords) (hVC : (CryptoRegionV2.word spCal calWords cW).Valid)
    (hVO : (CryptoRegionV2.word pO 10 oInit).Valid)
    (hVA : (CryptoRegionV2.word pA 10 aW).Valid) (hVB : (CryptoRegionV2.word pB 10 bW).Valid)
    (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.word pO 10 oInit).asSep ⋆ (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr)
    (hBA : Fe2625Bnd (2 ^ 27) aW) (hBB : Fe2625Bnd (2 ^ 27) bW)
    (hA0e : a0e = pO) (hA1e : a1e = pA) (hA2e : a2e = pB)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      PC_FE2625_MUL (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e, a2e)) :
    ∃ (s' : MmioState 32) (cW' outW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.word pO 10 outW).asSep ⋆ (CryptoRegionV2.word pA 10 aW).asSep ⋆
         (CryptoRegionV2.word pB 10 bW).asSep ⋆ fr) ∧
      feVal outW % p25519 = feMul (feVal aW) (feVal bW) ∧
      Fe2625TightBound (fun i => outW i.val) := by
  rcases aluStep_curveAt tr hChk _ PC_FE2625_MUL _ c1 _ (hAt.reframe hMF) hRun
    with ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩
  rcases carve_top_stack (by decide : 0 < 224) (calW := cW) hLe hVC with ⟨_, hVT, hSpT, hSpEq⟩
  rw [hSpEq] at hM1
  rcases bao1xBoot0_fe2625_mul_mod_p25519 env s1
      ((CryptoRegionV2.word spCal (calWords - 224) cW).asSep ⋆ fr)
      (spCal + BitVec.ofNat 32 (4 * (calWords - 224))) pO pA pB
      (fun i => cW (calWords - 224 + i)) oInit aW bW raC hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO)).trans hA1e)
      (((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO)).trans hA2e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVO hVA hVB hBA hBB
      (sep_mp_str sep_rot5 hM1)
    with ⟨s2, tW', outW, hB2, hL2, hPc2, hSp2, hC2, hM2, hSpec, hMod, _⟩
  have hOutFn : (fun i : Fin 10 => outW i.val) =
      dalekMulSpec (fun i => aW i.val) (fun i => bW i.val) := funext hSpec
  have hTight : Fe2625TightBound (fun i => outW i.val) := by
    rw [hOutFn]; exact dalekReduceSpec63_tight _
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 224 then cW i else tW' (i - (calWords - 224))
  refine ⟨s2, cW', outW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs (curveCalleeRegs_of_rvCalleeSaved' hC2)).trans hC1, ?_⟩,
    hMod, hTight⟩
  rw [← glue_top_stack (spCal := spCal) cW tW' hLe (nat_4_mul_le_of_valid hVC)]
  exact sep_mp_str sep_rot5.symm hM2

/-- ZERO-ASSUMPTION `FieldElement2625::square_internal` (`0x6001_05d2`, 579 steps, 68w stack)
accepting `< 2 ^ 27` inputs and outputting `< 2 ^ 63` limbs. -/
private theorem stepSqInternal27 {env : MmioEnv 32} {st0 s : MmioState 32}
    {spCal pO pIn pc0 : BitVec 32} {calWords : Nat}
    {cW oInit inW : Nat → BitVec 32} {c0 : CurveCal12} {M fr : Mem 32 → Prop}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : 68 ≤ calWords) (hVC : (CryptoRegionV2.word spCal calWords cW).Valid)
    (hVO : (CryptoRegionV2.word pO 20 oInit).Valid)
    (hVI : (CryptoRegionV2.word pIn 10 inW).Valid) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.word pO 20 oInit).asSep ⋆ (CryptoRegionV2.word pIn 10 inW).asSep ⋆ fr)
    (hBI : Fe2625Bnd (2 ^ 27) inW) (hA0e : a0e = pO) (hA1e : a1e = pIn)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_FE2625_SQ_INTERNAL (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    let L := dalekSqInternalSpec (fun i => inW i.val)
    ∃ (s' : MmioState 32) (cW' tmpW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.word pO 20 tmpW).asSep ⋆ (CryptoRegionV2.word pIn 10 inW).asSep ⋆ fr) ∧
      (∀ i : Fin 10, tmpW (2 * i.val) = u64Lo (L i)) ∧
      (∀ i : Fin 10, tmpW (2 * i.val + 1) = u64Hi (L i)) ∧
      (∀ i : Fin 10, (L i).toNat < 2 ^ 63) ∧
      fe2625Val64 L % p25519 = feMul (feVal inW) (feVal inW) := by
  rcases aluStep_curveAt tr hChk _ PC_FE2625_SQ_INTERNAL _ c1 _ (hAt.reframe hMF) hRun
    with ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩
  rcases carve_top_stack (by decide : 0 < 68) (calW := cW) hLe hVC with ⟨_, hVT, hSpT, hSpEq⟩
  rw [hSpEq] at hM1
  rcases bao1xBoot0_fe2625_square_internal_correct env s1
      ((CryptoRegionV2.word spCal (calWords - 68) cW).asSep ⋆ fr)
      (spCal + BitVec.ofNat 32 (4 * (calWords - 68))) pO pIn
      (fun i => cW (calWords - 68 + i)) oInit inW raC hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVO hVI hBI (sep_mp_str (by ac_rfl) hM1)
    with ⟨s2, tW', tmpW, hB2, hL2, hPc2, hSp2, hC2, hM2, hLo, hHi, hBnd, hMod⟩
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 68 then cW i else tW' (i - (calWords - 68))
  refine ⟨s2, cW', tmpW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hLo, hHi, hBnd, hMod⟩
  rw [← glue_top_stack (spCal := spCal) cW tW' hLe (nat_4_mul_le_of_valid hVC)]
  exact sep_mp_str (by ac_rfl) hM2

/-- ZERO-ASSUMPTION wide `< 2 ^ 63` `FieldElement2625::reduce` (`0x6000_f326`, 178 steps, 8w stack)
upgraded to `Fe2625TightBound` via `fe2625_reduce_tight_and_s8_11`! -/
private theorem stepReduceTight63 {env : MmioEnv 32} {st0 s : MmioState 32}
    {spCal pO pIn pc0 : BitVec 32} {calWords : Nat}
    {cW oInit inW : Nat → BitVec 32} {L : Fin 10 → BitVec 64}
    {c0 : CurveCal12} {M fr : Mem 32 → Prop}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : 8 ≤ calWords) (hVC : (CryptoRegionV2.word spCal calWords cW).Valid)
    (hVO : (CryptoRegionV2.word pO 10 oInit).Valid)
    (hVI : (CryptoRegionV2.word pIn 20 inW).Valid) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.word pO 10 oInit).asSep ⋆ (CryptoRegionV2.word pIn 20 inW).asSep ⋆ fr)
    (hLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i))
    (hBnd : ∀ i : Fin 10, (L i).toNat < 2 ^ 63)
    (hA0e : a0e = pO) (hA1e : a1e = pIn)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_FE2625_REDUCE (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    ∃ (s' : MmioState 32) (cW' outW inW' : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.word pO 10 outW).asSep ⋆ (CryptoRegionV2.word pIn 20 inW').asSep ⋆ fr) ∧
      feVal outW % p25519 = fe2625Val64 L % p25519 ∧
      Fe2625TightBound (fun i => outW i.val) := by
  rcases aluStep_curveAt tr hChk _ PC_FE2625_REDUCE _ c1 _ (hAt.reframe hMF) hRun
    with ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩
  rcases carve_top_stack (by decide : 0 < 8) (calW := cW) hLe hVC with ⟨_, hVT, hSpT, hSpEq⟩
  have hM1' : s1.mach.data.dmem =⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - 8))) 8
        (fun i => cW (calWords - 8 + i))).asSep ⋆
      (CryptoRegionV2.word pO 10 oInit).asSep ⋆ (CryptoRegionV2.word pIn 20 inW).asSep ⋆
      ((CryptoRegionV2.word spCal (calWords - 8) cW).asSep ⋆ fr) := by
    rw [hSpEq] at hM1; exact sep_mp_str (by ac_rfl) hM1
  have hA0 := ((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e
  have hA1 := ((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e
  have hRa := (hR1 .ra).trans (congrArg Prod.fst hO)
  rcases bao1xBoot0_fe2625_reduce63_mod_p25519 env s1
      ((CryptoRegionV2.word spCal (calWords - 8) cW).asSep ⋆ fr)
      (spCal + BitVec.ofNat 32 (4 * (calWords - 8))) pO pIn
      (fun i => cW (calWords - 8 + i)) oInit inW L raC hPc1 (hSp1.trans hSpT.symm)
      hA0 hA1 hRa hAl hVT hVO hVI hLo hHi hBnd hM1'
    with ⟨s2, tW', outW, inW', hB2, hL2, hPc2, hSp2, hC2, hM2, hMod, hBnd26⟩
  have hTight := (fe2625_reduce_tight_and_s8_11 env s1 s2
    ((CryptoRegionV2.word spCal (calWords - 8) cW).asSep ⋆ fr)
    (spCal + BitVec.ofNat 32 (4 * (calWords - 8))) pO pIn raC
    (fun i => cW (calWords - 8 + i)) oInit inW tW' outW inW'
    hPc1 (hSp1.trans hSpT.symm) hA0 hA1 hRa hAl
    (cryptoMemV2_mk3_matches hVT hVO hVI hM1') hB2 hBnd26
    (cryptoMemV2_mk3_matches ⟨hVT.1, hVT.2⟩ ⟨hVO.1, hVO.2⟩ ⟨hVI.1, hVI.2⟩ hM2)).1
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 8 then cW i else tW' (i - (calWords - 8))
  refine ⟨s2, cW', outW, inW', ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hMod, hTight⟩
  rw [← glue_top_stack (spCal := spCal) cW tW' hLe (nat_4_mul_le_of_valid hVC)]
  exact sep_mp_str (by ac_rfl) hM2

/-- ZERO-ASSUMPTION `FieldElement2625::pow22501` (`0x6001_03ee`, 428w stack). -/
private theorem stepPow22501 {env : MmioEnv 32} {st0 s : MmioState 32}
    {spCal pO pIn pc0 : BitVec 32} {calWords : Nat}
    {cW o0Init o1Init inW : Nat → BitVec 32} {c0 : CurveCal12} {M fr : Mem 32 → Prop}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : 428 ≤ calWords) (hVC : (CryptoRegionV2.word spCal calWords cW).Valid)
    (hOAl : pO.toNat % 4 = 0) (hONW : pO.toNat + 80 < 2 ^ 32)
    (hVI : (CryptoRegionV2.word pIn 10 inW).Valid) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.word pO 10 o0Init).asSep ⋆
      (CryptoRegionV2.word (pO + 40#32) 10 o1Init).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ fr)
    (hInT : Fe2625TightBound (fun i => inW i.val)) (hA0e : a0e = pO) (hA1e : a1e = pIn)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_FE2625_POW22501 (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    let x := feVal inW
    ∃ (s' : MmioState 32) (cW' out0 out1 : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.word pO 10 out0).asSep ⋆
         (CryptoRegionV2.word (pO + 40#32) 10 out1).asSep ⋆
         (CryptoRegionV2.word pIn 10 inW).asSep ⋆ fr) ∧
      feVal out0 % p25519 = fePow250m1 (feVal inW) ∧
      feVal out1 % p25519 = x ^ 11 % p25519 ∧
      Fe2625TightBound (fun i => out0 i.val) ∧ Fe2625TightBound (fun i => out1 i.val) := by
  rcases aluStep_curveAt tr hChk _ PC_FE2625_POW22501 _ c1 _ (hAt.reframe hMF) hRun
    with ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩
  rcases carve_top_stack (by decide : 0 < 428) (calW := cW) hLe hVC with ⟨_, hVT, hSpT, hSpEq⟩
  rw [hSpEq] at hM1
  rcases bao1xBoot0_fe2625_pow22501_correct env s1
      ((CryptoRegionV2.word spCal (calWords - 428) cW).asSep ⋆ fr)
      (spCal + BitVec.ofNat 32 (4 * (calWords - 428))) pO pIn raC
      (fun i => cW (calWords - 428 + i)) o0Init o1Init inW hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hOAl hONW hVI hInT
      (sep_mp_str sep_rot5 hM1)
    with ⟨_, s2, tW', out0, out1, hB2, hL2, hPc2, hSp2, hC2, hM2, hM0, hM1', hT0, hT1⟩
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 428 then cW i else tW' (i - (calWords - 428))
  refine ⟨s2, cW', out0, out1, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs (curveCalleeRegs_of_rvCalleeSaved' hC2)).trans hC1, ?_⟩,
    hM0.trans (fePow250m1_eq_pow (fe2625Val (fun i => inW i.val))).symm, hM1', hT0, hT1⟩
  rw [← glue_top_stack (spCal := spCal) cW tW' hLe (nat_4_mul_le_of_valid hVC)]
  exact sep_mp_str sep_rot5.symm hM2

/-- ZERO-ASSUMPTION `FieldElement2625::pow2k` (`0x6001_0578`, 104w stack). -/
private theorem stepPow2k {env : MmioEnv 32} {st0 s : MmioState 32}
    {spCal pO pIn pc0 : BitVec 32} {calWords k : Nat}
    {cW oInit inW : Nat → BitVec 32} {c0 : CurveCal12} {M fr : Mem 32 → Prop}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hKGe : 2 ≤ k) (hKLt : k < 2 ^ 32) (hLe : 104 ≤ calWords)
    (hVC : (CryptoRegionV2.word spCal calWords cW).Valid)
    (hOAl : pO.toNat % 4 = 0) (hONW : pO.toNat + 40 < 2 ^ 32)
    (hVI : (CryptoRegionV2.word pIn 10 inW).Valid) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.word pO 10 oInit).asSep ⋆ (CryptoRegionV2.word pIn 10 inW).asSep ⋆ fr)
    (hInT : Fe2625TightBound (fun i => inW i.val)) (hA0e : a0e = pO) (hA1e : a1e = pIn)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      PC_FE2625_POW2K (spCal + BitVec.ofNat 32 (4 * calWords)) c1
      (raC, a0e, a1e, BitVec.ofNat 32 k)) :
    ∃ (s' : MmioState 32) (cW' outW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.word pO 10 outW).asSep ⋆ (CryptoRegionV2.word pIn 10 inW).asSep ⋆ fr) ∧
      feVal outW % p25519 = (feVal inW) ^ (2 ^ k) % p25519 ∧
      Fe2625TightBound (fun i => outW i.val) := by
  rcases aluStep_curveAt tr hChk _ PC_FE2625_POW2K _ c1 _ (hAt.reframe hMF) hRun
    with ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩
  rcases carve_top_stack (by decide : 0 < 104) (calW := cW) hLe hVC with ⟨_, hVT, hSpT, hSpEq⟩
  rw [hSpEq] at hM1
  rcases bao1xBoot0_fe2625_pow2k_correct env s1
      ((CryptoRegionV2.word spCal (calWords - 104) cW).asSep ⋆ fr)
      (spCal + BitVec.ofNat 32 (4 * (calWords - 104))) pO pIn raC k
      (fun i => cW (calWords - 104 + i)) oInit inW hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO)).trans hA1e)
      ((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO))
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hKGe hKLt hVT hOAl hONW hVI hInT
      (sep_mp_str (by ac_rfl) hM1)
    with ⟨_, s2, tW', outW, hB2, hL2, hPc2, hSp2, hC2, hM2, hMod, hT⟩
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 104 then cW i else tW' (i - (calWords - 104))
  refine ⟨s2, cW', outW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs (curveCalleeRegs_of_rvCalleeSaved' hC2)).trans hC1, ?_⟩,
    hMod, hT⟩
  rw [← glue_top_stack (spCal := spCal) cW tW' hLe (nat_4_mul_le_of_valid hVC)]
  exact sep_mp_str (by ac_rfl) hM2

/-- ZERO-ASSUMPTION `FieldElement2625::to_bytes` (`0x6000_f124`, 358 steps, 40w stack). -/
private theorem stepToBytes {env : MmioEnv 32} {st0 s : MmioState 32}
    {spCal pO pIn pc0 : BitVec 32} {calWords : Nat}
    {cW inW : Nat → BitVec 32} {oInit : Nat → UInt8} {c0 : CurveCal12} {M fr : Mem 32 → Prop}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : 40 ≤ calWords) (hVC : (CryptoRegionV2.word spCal calWords cW).Valid)
    (hVO : (CryptoRegionV2.byte pO 32 oInit).Valid)
    (hVI : (CryptoRegionV2.word pIn 10 inW).Valid) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      (CryptoRegionV2.byte pO 32 oInit).asSep ⋆ (CryptoRegionV2.word pIn 10 inW).asSep ⋆ fr)
    (hA0e : a0e = pO) (hA1e : a1e = pIn)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_FE2625_TO_BYTES (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    ∃ (s' : MmioState 32) (cW' : Nat → BitVec 32) (outB : Nat → UInt8),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.byte pO 32 outB).asSep ⋆ (CryptoRegionV2.word pIn 10 inW).asSep ⋆ fr) ∧
      leBytesToNat ((List.range 32).map outB) = feVal inW % p25519 ∧
      leBytesToNat ((List.range 32).map outB) < p25519 := by
  rcases aluStep_curveAt tr hChk _ PC_FE2625_TO_BYTES _ c1 _ (hAt.reframe hMF) hRun
    with ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩
  rcases carve_top_stack (by decide : 0 < 40) (calW := cW) hLe hVC with ⟨_, hVT, hSpT, hSpEq⟩
  rw [hSpEq] at hM1
  rcases bao1xBoot0_fe2625_to_bytes_correct env s1
      ((CryptoRegionV2.word spCal (calWords - 40) cW).asSep ⋆ fr)
      (spCal + BitVec.ofNat 32 (4 * (calWords - 40))) pO pIn raC
      (fun i => cW (calWords - 40 + i)) inW oInit hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVO hVI (sep_mp_str (by ac_rfl) hM1)
    with ⟨s2, tW', outB, hB2, hL2, hPc2, hSp2, hC2, hM2, hEq, hLt⟩
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 40 then cW i else tW' (i - (calWords - 40))
  refine ⟨s2, cW', outB, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs (curveCalleeRegs_of_rvCalleeSaved' hC2)).trans hC1, ?_⟩,
    hEq, hLt⟩
  rw [← glue_top_stack (spCal := spCal) cW tW' hLe (nat_4_mul_le_of_valid hVC)]
  exact sep_mp_str (by ac_rfl) hM2

/-- `ProjectivePoint::double` (`0x6001_0e04`) step combinator returning all 4 `toExtended` eqs. -/
theorem stepDouble4_straus {env : MmioEnv 32} (cb : CurveBaseContracts env)
    {st0 s : MmioState 32} {spCal pO pIn pc0 : BitVec 32} {calWords : Nat}
    {cW o0 o1 o2 o3 xW yW zW : Nat → BitVec 32} {c0 : CurveCal12} {M fr : Mem 32 → Prop}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : cb.memcpyStack + 88 ≤ calWords ∧ cb.subStack + 88 ≤ calWords ∧ 156 ≤ calWords)
    (hVC : WordNoWrap spCal calWords)
    (hVO : ExtPointValid pO) (hVI : ProjPointValid pIn) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      ExtPointRegion pO o0 o1 o2 o3 ⋆ ProjPointRegion pIn xW yW zW ⋆ fr)
    (hBX : Fe2625Bnd (2 ^ 26) xW) (hBY : Fe2625Bnd (2 ^ 26) yW) (hBZ : Fe2625Bnd (2 ^ 26) zW)
    (hA0e : a0e = pO) (hA1e : a1e = pIn)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_PROJ_DOUBLE (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    let D := edPointDouble ⟨feVal xW, feVal yW, feVal zW, 0⟩
    ∃ (s' : MmioState 32) (cW' cxW cyW czW ctW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         ExtPointRegion pO cxW cyW czW ctW ⋆ ProjPointRegion pIn xW yW zW ⋆ fr) ∧
      feMul (feVal cxW) (feVal ctW) = feMul (p25519 - 1) D.X ∧
      feMul (feVal cyW) (feVal czW) = feMul (p25519 - 1) D.Y ∧
      feMul (feVal czW) (feVal ctW) = feMul (p25519 - 1) D.Z ∧
      feMul (feVal cxW) (feVal cyW) = feMul (p25519 - 1) D.T ∧
      CompletedWideBounds cxW cyW czW ctW := by
  have h88 : 88 ≤ calWords := Nat.le_trans (by decide : 88 ≤ 156) hLe.2.2
  rcases aluStep_curveAt tr hChk _ PC_PROJ_DOUBLE _ c1 _ (hAt.reframe hMF) hRun
    with ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩
  rcases carve_top_stack_nw (by decide : 0 < 88) (calW := cW) h88 hVC
    with ⟨hVL, hVT, _, hSpEq⟩
  have hSp' : spCal + BitVec.ofNat 32 (4 * (calWords - 88 + 88)) =
      spCal + BitVec.ofNat 32 (4 * calWords) := by rw [Nat.sub_add_cancel h88]
  rw [hSpEq] at hM1
  rcases bao1xBoot0_proj_double_correct env cb (calWords - 88)
      ⟨Nat.le_sub_of_add_le hLe.1, Nat.le_sub_of_add_le hLe.2.1, Nat.le_sub_of_add_le hLe.2.2⟩
      s1 fr spCal pO pIn cW _ o0 o1 o2 o3 xW yW zW raC hPc1 (hSp1.trans hSp'.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVL hVT hVO hVI hBX hBY hBZ
      (sep_mp_str (by ac_rfl) hM1)
    with ⟨_, s2, lW', tW', cxW, cyW, czW, ctW, hB2, hL2, hPc2, hSp2, hC2, hM2,
      hx, hy, hz, ht, _, hbx, hby, hbz, hbt⟩
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 88 then lW' i else tW' (i - (calWords - 88))
  refine ⟨s2, cW', cxW, cyW, czW, ctW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSp',
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hx, hy, hz, ht,
    ⟨hbx, hby, Or.inl ⟨fun i hi => Nat.lt_trans (hbz i hi) (by decide), hbt⟩⟩⟩
  rw [← glue_top_stack (spCal := spCal) lW' tW' h88 (nat_4_mul_le_of_nw hVC)]
  exact sep_mp_str (by ac_rfl) hM2

/-- `CompletedPoint::as_extended` (`0x6001_0f6a`) step combinator under `StrausLoopContracts`. -/
theorem stepAsExtStraus {env : MmioEnv 32} (sc : StrausLoopContracts env)
    {st0 s : MmioState 32} {spCal pO pIn pc0 : BitVec 32} {calWords : Nat}
    {cW o0 o1 o2 o3 xW yW zW tW : Nat → BitVec 32} {c0 : CurveCal12} {M fr : Mem 32 → Prop}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : sc.asExtStack ≤ calWords) (hVC : (CryptoRegionV2.word spCal calWords cW).Valid)
    (hVO : ExtPointValid pO) (hVI : ExtPointValid pIn) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      ExtPointRegion pO o0 o1 o2 o3 ⋆ ExtPointRegion pIn xW yW zW tW ⋆ fr)
    (hBnd : CompletedWideBounds xW yW zW tW) (hA0e : a0e = pO) (hA1e : a1e = pIn)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_COMPLETED_AS_EXT (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    ∃ (s' : MmioState 32) (cW' exW eyW ezW etW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         ExtPointRegion pO exW eyW ezW etW ⋆ ExtPointRegion pIn xW yW zW tW ⋆ fr) ∧
      feVal exW % p25519 = feMul (feVal xW) (feVal tW) ∧
      feVal eyW % p25519 = feMul (feVal yW) (feVal zW) ∧
      feVal ezW % p25519 = feMul (feVal zW) (feVal tW) ∧
      feVal etW % p25519 = feMul (feVal xW) (feVal yW) ∧
      Fe2625Bnd (2 ^ 26) exW ∧ Fe2625Bnd (2 ^ 26) eyW ∧
      Fe2625Bnd (2 ^ 26) ezW ∧ Fe2625Bnd (2 ^ 26) etW := by
  rcases aluStep_curveAt tr hChk _ PC_COMPLETED_AS_EXT _ c1 _ (hAt.reframe hMF) hRun
    with ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩
  rcases carve_top_stack sc.hAsExtPos (calW := cW) hLe hVC with ⟨_, hVT, hSpT, hSpEq⟩
  rw [hSpEq] at hM1
  rcases sc.completedAsExt s1 ((CryptoRegionV2.word spCal (calWords - sc.asExtStack) cW).asSep ⋆ fr)
      _ pO pIn _ o0 o1 o2 o3 xW yW zW tW raC hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVO hVI hBnd (sep_mp_str (by ac_rfl) hM1)
    with ⟨_, s2, tW', exW, eyW, ezW, etW, hB2, hL2, hPc2, hSp2, hC2, hM2,
      hx, hy, hz, ht, hbx, hby, hbz, hbt⟩
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - sc.asExtStack then cW i else tW' (i - (calWords - sc.asExtStack))
  refine ⟨s2, cW', exW, eyW, ezW, etW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hx, hy, hz, ht, hbx, hby, hbz, hbt⟩
  rw [← glue_top_stack (spCal := spCal) cW tW' hLe (nat_4_mul_le_of_valid hVC)]
  exact sep_mp_str (by ac_rfl) hM2

/-- `CompletedPoint::as_projective` (`0x6001_0db8`) step combinator under `StrausLoopContracts`. -/
theorem stepAsProjStraus {env : MmioEnv 32} (sc : StrausLoopContracts env)
    {st0 s : MmioState 32} {spCal pO pIn pc0 : BitVec 32} {calWords : Nat}
    {cW o0 o1 o2 xW yW zW tW : Nat → BitVec 32} {c0 : CurveCal12} {M fr : Mem 32 → Prop}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e : BitVec 32) (c1 : CurveCal12)
    (hLe : sc.asProjStack ≤ calWords) (hVC : (CryptoRegionV2.word spCal calWords cW).Valid)
    (hVO : ProjPointValid pO) (hVI : ExtPointValid pIn) (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      ProjPointRegion pO o0 o1 o2 ⋆ ExtPointRegion pIn xW yW zW tW ⋆ fr)
    (hBnd : CompletedWideBounds xW yW zW tW) (hA0e : a0e = pO) (hA1e : a1e = pIn)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval))
      PC_COMPLETED_AS_PROJ (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e)) :
    ∃ (s' : MmioState 32) (cW' pxW pyW pzW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         ProjPointRegion pO pxW pyW pzW ⋆ ExtPointRegion pIn xW yW zW tW ⋆ fr) ∧
      feVal pxW % p25519 = feMul (feVal xW) (feVal tW) ∧
      feVal pyW % p25519 = feMul (feVal yW) (feVal zW) ∧
      feVal pzW % p25519 = feMul (feVal zW) (feVal tW) ∧
      Fe2625Bnd (2 ^ 26) pxW ∧ Fe2625Bnd (2 ^ 26) pyW ∧ Fe2625Bnd (2 ^ 26) pzW := by
  rcases aluStep_curveAt tr hChk _ PC_COMPLETED_AS_PROJ _ c1 _ (hAt.reframe hMF) hRun
    with ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩
  rcases carve_top_stack sc.hAsProjPos (calW := cW) hLe hVC with ⟨_, hVT, hSpT, hSpEq⟩
  rw [hSpEq] at hM1
  rcases sc.completedAsProj s1
      ((CryptoRegionV2.word spCal (calWords - sc.asProjStack) cW).asSep ⋆ fr)
      _ pO pIn _ o0 o1 o2 xW yW zW tW raC hPc1 (hSp1.trans hSpT.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2) hO)).trans hA1e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVT hVO hVI hBnd (sep_mp_str (by ac_rfl) hM1)
    with ⟨_, s2, tW', pxW, pyW, pzW, hB2, hL2, hPc2, hSp2, hC2, hM2,
      hx, hy, hz, hbx, hby, hbz⟩
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - sc.asProjStack then cW i else tW' (i - (calWords - sc.asProjStack))
  refine ⟨s2, cW', pxW, pyW, pzW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSpT,
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hx, hy, hz, hbx, hby, hbz⟩
  rw [← glue_top_stack (spCal := spCal) cW tW' hLe (nat_4_mul_le_of_valid hVC)]
  exact sep_mp_str (by ac_rfl) hM2

/-- `EdwardsPoint::add(ProjectiveNielsPoint)` (`0x6001_0c24`) step combinator. -/
theorem stepAddNiels_straus {env : MmioEnv 32} (cb : CurveBaseContracts env)
    {st0 s : MmioState 32} {spCal pO pP pQ pc0 : BitVec 32} {calWords : Nat}
    {cW o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 : Nat → BitVec 32} {Q : ExtPoint}
    {c0 : CurveCal12} {M fr : Mem 32 → Prop}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e a2e : BitVec 32) (c1 : CurveCal12)
    (hLe : cb.memcpyStack + 96 ≤ calWords ∧ cb.subStack + 96 ≤ calWords ∧ 320 ≤ calWords)
    (hVC : WordNoWrap spCal calWords)
    (hVO : ExtPointValid pO) (hVP : ExtPointValid pP) (hVQ : ExtPointValid pQ)
    (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      ExtPointRegion pO o0 o1 o2 o3 ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
      ExtPointRegion pQ q0 q1 q2 q3 ⋆ fr)
    (hBPx : Fe2625Bnd (2 ^ 26) pxW) (hBPy : Fe2625Bnd (2 ^ 26) pyW)
    (hBPz : Fe2625Bnd (2 ^ 26) pzW) (hBPt : Fe2625Bnd (2 ^ 26) ptW)
    (hBQ0 : Fe2625Bnd (2 ^ 27) q0) (hBQ1 : Fe2625Bnd (2 ^ 27) q1)
    (hBQ2 : Fe2625Bnd (2 ^ 27) q2) (hBQ3 : Fe2625Bnd (2 ^ 27) q3)
    (hQ0 : feVal q0 % p25519 = (extToProjNiels Q).YpX)
    (hQ1 : feVal q1 % p25519 = (extToProjNiels Q).YmX)
    (hQ2 : feVal q2 % p25519 = (extToProjNiels Q).Z)
    (hQ3 : feVal q3 % p25519 = (extToProjNiels Q).T2d)
    (hA0e : a0e = pO) (hA1e : a1e = pP) (hA2e : a2e = pQ)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      PC_ED_ADD_NIELS (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e, a2e)) :
    let P : ExtPoint := ⟨feVal pxW, feVal pyW, feVal pzW, feVal ptW⟩
    ∃ (s' : MmioState 32) (cW' cxW cyW czW ctW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         ExtPointRegion pO cxW cyW czW ctW ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
         ExtPointRegion pQ q0 q1 q2 q3 ⋆ fr) ∧
      (CurveCompletedPoint.mk (feVal cxW) (feVal cyW) (feVal czW) (feVal ctW)).toExtended =
        edPointAdd P Q ∧ CompletedWideBounds cxW cyW czW ctW := by
  have h96 : 96 ≤ calWords := Nat.le_trans (by decide : 96 ≤ 320) hLe.2.2
  rcases aluStep_curveAt tr hChk _ PC_ED_ADD_NIELS _ c1 _ (hAt.reframe hMF) hRun
    with ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩
  rcases carve_top_stack_nw (by decide : 0 < 96) (calW := cW) h96 hVC
    with ⟨hVL, hVT, _, hSpEq⟩
  have hSp' : spCal + BitVec.ofNat 32 (4 * (calWords - 96 + 96)) =
      spCal + BitVec.ofNat 32 (4 * calWords) := by rw [Nat.sub_add_cancel h96]
  rw [hSpEq] at hM1
  rcases bao1xBoot0_ed_add_niels_correct env cb (calWords - 96)
      ⟨Nat.le_sub_of_add_le hLe.1, Nat.le_sub_of_add_le hLe.2.1, Nat.le_sub_of_add_le hLe.2.2⟩
      s1 fr spCal pO pP pQ cW _ o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 Q raC
      hPc1 (hSp1.trans hSp'.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO)).trans hA1e)
      (((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO)).trans hA2e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVL hVT hVO hVP hVQ
      hBPx hBPy hBPz hBPt hBQ0 hBQ1 hBQ2 hBQ3 hQ0 hQ1 hQ2 hQ3 (sep_mp_str (by ac_rfl) hM1)
    with ⟨_, s2, lW', tW', cxW, cyW, czW, ctW, hB2, hL2, hPc2, hSp2, hC2, hM2,
      hEq, hbx, hby, hbz, hbt⟩
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 96 then lW' i else tW' (i - (calWords - 96))
  refine ⟨s2, cW', cxW, cyW, czW, ctW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSp',
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hEq, ⟨hbx, hby, Or.inl ⟨hbz, hbt⟩⟩⟩
  rw [← glue_top_stack (spCal := spCal) lW' tW' h96 (nat_4_mul_le_of_nw hVC)]
  exact sep_mp_str (by ac_rfl) hM2

/-- `EdwardsPoint::sub(ProjectiveNielsPoint)` (`0x6001_16ee`) step combinator. -/
theorem stepSubNiels_straus {env : MmioEnv 32} (cb : CurveBaseContracts env)
    {st0 s : MmioState 32} {spCal pO pP pQ pc0 : BitVec 32} {calWords : Nat}
    {cW o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 : Nat → BitVec 32} {Q : ExtPoint}
    {c0 : CurveCal12} {M fr : Mem 32 → Prop}
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (raC a0e a1e a2e : BitVec 32) (c1 : CurveCal12)
    (hLe : cb.memcpyStack + 96 ≤ calWords ∧ cb.subStack + 96 ≤ calWords ∧ 320 ≤ calWords)
    (hVC : WordNoWrap spCal calWords)
    (hVO : ExtPointValid pO) (hVP : ExtPointValid pP) (hVQ : ExtPointValid pQ)
    (hAl : raC.toNat % 2 = 0)
    (hAt : CurveAt env st0 s pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0 M)
    (hMF : M = (CryptoRegionV2.word spCal calWords cW).asSep ⋆
      ExtPointRegion pO o0 o1 o2 o3 ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
      ExtPointRegion pQ q0 q1 q2 q3 ⋆ fr)
    (hBPx : Fe2625Bnd (2 ^ 26) pxW) (hBPy : Fe2625Bnd (2 ^ 26) pyW)
    (hBPz : Fe2625Bnd (2 ^ 26) pzW) (hBPt : Fe2625Bnd (2 ^ 26) ptW)
    (hBQ0 : Fe2625Bnd (2 ^ 27) q0) (hBQ1 : Fe2625Bnd (2 ^ 27) q1)
    (hBQ2 : Fe2625Bnd (2 ^ 27) q2) (hBQ3 : Fe2625Bnd (2 ^ 27) q3)
    (hQ0 : feVal q0 % p25519 = (extToProjNiels Q).YpX)
    (hQ1 : feVal q1 % p25519 = (extToProjNiels Q).YmX)
    (hQ2 : feVal q2 % p25519 = (extToProjNiels Q).Z)
    (hQ3 : feVal q3 % p25519 = (extToProjNiels Q).T2d)
    (hA0e : a0e = pO) (hA1e : a1e = pP) (hA2e : a2e = pQ)
    (hRun : aluStepCheck tr s.mach.data.regs pc0 (spCal + BitVec.ofNat 32 (4 * calWords)) c0
      (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval))
      PC_ED_SUB_NIELS (spCal + BitVec.ofNat 32 (4 * calWords)) c1 (raC, a0e, a1e, a2e)) :
    let P : ExtPoint := ⟨feVal pxW, feVal pyW, feVal pzW, feVal ptW⟩
    ∃ (s' : MmioState 32) (cW' cxW cyW czW ctW : Nat → BitVec 32),
      CurveAt env st0 s' raC (spCal + BitVec.ofNat 32 (4 * calWords)) c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         ExtPointRegion pO cxW cyW czW ctW ⋆ ExtPointRegion pP pxW pyW pzW ptW ⋆
         ExtPointRegion pQ q0 q1 q2 q3 ⋆ fr) ∧
      (CurveCompletedPoint.mk (feVal cxW) (feVal cyW) (feVal czW) (feVal ctW)).toExtended =
        edPointSub P Q ∧ CompletedWideBounds cxW cyW czW ctW := by
  have h96 : 96 ≤ calWords := Nat.le_trans (by decide : 96 ≤ 320) hLe.2.2
  rcases aluStep_curveAt tr hChk _ PC_ED_SUB_NIELS _ c1 _ (hAt.reframe hMF) hRun
    with ⟨s1, _, ⟨⟨_, hB1⟩, hL1, hPc1, hSp1, hC1, hM1⟩, hR1, hO⟩
  rcases carve_top_stack_nw (by decide : 0 < 96) (calW := cW) h96 hVC
    with ⟨hVL, hVT, _, hSpEq⟩
  have hSp' : spCal + BitVec.ofNat 32 (4 * (calWords - 96 + 96)) =
      spCal + BitVec.ofNat 32 (4 * calWords) := by rw [Nat.sub_add_cancel h96]
  rw [hSpEq] at hM1
  rcases bao1xBoot0_ed_sub_niels_correct env cb (calWords - 96)
      ⟨Nat.le_sub_of_add_le hLe.1, Nat.le_sub_of_add_le hLe.2.1, Nat.le_sub_of_add_le hLe.2.2⟩
      s1 fr spCal pO pP pQ cW _ o0 o1 o2 o3 pxW pyW pzW ptW q0 q1 q2 q3 Q raC
      hPc1 (hSp1.trans hSp'.symm)
      (((hR1 .a0).trans (congrArg (fun x => x.2.1) hO)).trans hA0e)
      (((hR1 .a1).trans (congrArg (fun x => x.2.2.1) hO)).trans hA1e)
      (((hR1 .a2).trans (congrArg (fun x => x.2.2.2) hO)).trans hA2e)
      ((hR1 .ra).trans (congrArg Prod.fst hO)) hAl hVL hVT hVO hVP hVQ
      hBPx hBPy hBPz hBPt hBQ0 hBQ1 hBQ2 hBQ3 hQ0 hQ1 hQ2 hQ3 (sep_mp_str (by ac_rfl) hM1)
    with ⟨_, s2, lW', tW', cxW, cyW, czW, ctW, hB2, hL2, hPc2, hSp2, hC2, hM2,
      hEq, hbx, hby, hbz, hbt⟩
  let cW' : Nat → BitVec 32 :=
    fun i => if i < calWords - 96 then lW' i else tW' (i - (calWords - 96))
  refine ⟨s2, cW', cxW, cyW, czW, ctW, ⟨⟨_, hB1.trans hB2⟩, hL2.trans hL1, hPc2, hSp2.trans hSp',
    (cal12_eq_of_curveCalleeRegs hC2).trans hC1, ?_⟩, hEq, ⟨hbx, hby, Or.inr ⟨hbz, hbt⟩⟩⟩
  rw [← glue_top_stack (spCal := spCal) lW' tW' h96 (nat_4_mul_le_of_nw hVC)]
  exact sep_mp_str (by ac_rfl) hM2

/-! ## 3. Verified Traces for `verify_raw` Compress & Epilogue (`0x6001_3688..0x6001_3802`) -/

private noncomputable def tr_cmp_0 : List (BitVec 32 × Nat × Operation) := [
  (0x60013688#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x6001368c#32, 4, .ADDI .a0 .a0 (.int64 1929)),
  (0x60013690#32, 4, .ADDI .a1 .sp (.int64 2047)), (0x60013694#32, 4, .ADDI .a1 .a1 (.int64 1649)),
  (0x60013698#32, 2, .ADD .a2 .x0 .s4), (0x6001369a#32, 4, .AUIPC .ra (.int64 0xffffc)),
  (0x6001369e#32, 4, .JALR .ra .ra (.int64 (-106)))
]
private noncomputable def tr_cmp_1 : List (BitVec 32 × Nat × Operation) := [
  (0x600136a2#32, 4, .ADDI .s1 .sp (.int64 2047)), (0x600136a6#32, 4, .ADDI .s1 .s1 (.int64 1969)),
  (0x600136aa#32, 2, .ADD .a0 .x0 .s1), (0x600136ac#32, 2, .ADD .a1 .x0 .s3),
  (0x600136ae#32, 2, .ADD .a2 .x0 .s4), (0x600136b0#32, 4, .AUIPC .ra (.int64 0xffffc)),
  (0x600136b4#32, 4, .JALR .ra .ra (.int64 (-128)))
]
private noncomputable def tr_cmp_2 : List (BitVec 32 × Nat × Operation) := [
  (0x600136b8#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x600136bc#32, 4, .ADDI .a0 .a0 (.int64 1769)),
  (0x600136c0#32, 2, .ADD .a1 .x0 .s4), (0x600136c2#32, 4, .AUIPC .ra (.int64 0xffffd)),
  (0x600136c6#32, 4, .JALR .ra .ra (.int64 (-240)))
]
private noncomputable def tr_cmp_3 : List (BitVec 32 × Nat × Operation) := [
  (0x600136ca#32, 4, .ADDI .s0 .sp (.int64 2047)), (0x600136ce#32, 4, .ADDI .s0 .s0 (.int64 2009)),
  (0x600136d2#32, 4, .ADDI .a1 .sp (.int64 2047)), (0x600136d6#32, 4, .ADDI .a1 .a1 (.int64 1769)),
  (0x600136da#32, 2, .ADD .a0 .x0 .s0), (0x600136dc#32, 4, .AUIPC .ra (.int64 0xffffc)),
  (0x600136e0#32, 4, .JALR .ra .ra (.int64 (-950)))
]
private noncomputable def tr_cmp_4 : List (BitVec 32 × Nat × Operation) := [
  (0x600136e4#32, 2, .LUI .a0 (.int64 0x1)), (0x600136e6#32, 2, .ADD .a0 .a0 .sp),
  (0x600136e8#32, 4, .ADDI .a1 .sp (.int64 2047)), (0x600136ec#32, 4, .ADDI .a1 .a1 (.int64 1649)),
  (0x600136f0#32, 2, .ADD .a2 .x0 .s3), (0x600136f2#32, 4, .AUIPC .ra (.int64 0xffffc)),
  (0x600136f6#32, 4, .JALR .ra .ra (.int64 (-194)))
]
private noncomputable def tr_cmp_5 : List (BitVec 32 × Nat × Operation) := [
  (0x600136fa#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x600136fe#32, 4, .ADDI .a0 .a0 (.int64 369)),
  (0x60013702#32, 2, .ADD .a1 .x0 .s0), (0x60013704#32, 4, .AUIPC .ra (.int64 0xffffd)),
  (0x60013708#32, 4, .JALR .ra .ra (.int64 (-790)))
]
private noncomputable def tr_cmp_6 : List (BitVec 32 × Nat × Operation) := [
  (0x6001370c#32, 2, .ADDI .a0 .sp (.int64 880)), (0x6001370e#32, 4, .ADDI .a1 .sp (.int64 2047)),
  (0x60013712#32, 4, .ADDI .a1 .a1 (.int64 369)), (0x60013716#32, 4, .ADDI .a2 .x0 (.int64 40)),
  (0x6001371a#32, 4, .AUIPC .ra (.int64 0x0)), (0x6001371e#32, 4, .JALR .ra .ra (.int64 1754))
]
private noncomputable def tr_cmp_7 : List (BitVec 32 × Nat × Operation) := [
  (0x60013722#32, 4, .ADDI .a1 .sp (.int64 2047)), (0x60013726#32, 4, .ADDI .a1 .a1 (.int64 409)),
  (0x6001372a#32, 4, .ADDI .a0 .sp (.int64 1136)), (0x6001372e#32, 4, .ADDI .a2 .x0 (.int64 40)),
  (0x60013732#32, 4, .AUIPC .ra (.int64 0x0)), (0x60013736#32, 4, .JALR .ra .ra (.int64 1730))
]
private noncomputable def tr_cmp_8 : List (BitVec 32 × Nat × Operation) := [
  (0x6001373a#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x6001373e#32, 4, .ADDI .a0 .a0 (.int64 369)),
  (0x60013742#32, 2, .ADDI .a1 .sp (.int64 880)), (0x60013744#32, 2, .ADDI .a2 .x0 (.int64 5)),
  (0x60013746#32, 4, .AUIPC .ra (.int64 0xffffd)),
  (0x6001374a#32, 4, .JALR .ra .ra (.int64 (-462)))
]
private noncomputable def tr_cmp_9 : List (BitVec 32 × Nat × Operation) := [
  (0x6001374e#32, 2, .ADDI .a0 .sp (.int64 624)), (0x60013750#32, 4, .ADDI .a1 .sp (.int64 2047)),
  (0x60013754#32, 4, .ADDI .a1 .a1 (.int64 369)), (0x60013758#32, 4, .ADDI .a2 .sp (.int64 1136)),
  (0x6001375c#32, 4, .AUIPC .ra (.int64 0xffffc)),
  (0x60013760#32, 4, .JALR .ra .ra (.int64 (-300)))
]
private noncomputable def tr_cmp_10 : List (BitVec 32 × Nat × Operation) := [
  (0x60013764#32, 4, .ADDI .a0 .sp (.int64 2047)), (0x60013768#32, 4, .ADDI .a0 .a0 (.int64 369)),
  (0x6001376c#32, 4, .ADDI .a1 .sp (.int64 2047)), (0x60013770#32, 4, .ADDI .a1 .a1 (.int64 1929)),
  (0x60013774#32, 2, .ADDI .a2 .sp (.int64 624)), (0x60013776#32, 4, .AUIPC .ra (.int64 0xffffc)),
  (0x6001377a#32, 4, .JALR .ra .ra (.int64 (-326)))
]
private noncomputable def tr_cmp_11 : List (BitVec 32 × Nat × Operation) := [
  (0x6001377e#32, 4, .ADDI .s0 .sp (.int64 2047)), (0x60013782#32, 4, .ADDI .s0 .s0 (.int64 409)),
  (0x60013786#32, 2, .ADDI .a2 .sp (.int64 624)), (0x60013788#32, 2, .ADD .a0 .x0 .s0),
  (0x6001378a#32, 2, .ADD .a1 .x0 .s1), (0x6001378c#32, 4, .AUIPC .ra (.int64 0xffffc)),
  (0x60013790#32, 4, .JALR .ra .ra (.int64 (-348)))
]
private noncomputable def tr_cmp_12 : List (BitVec 32 × Nat × Operation) := [
  (0x60013794#32, 2, .ADDI .a0 .sp (.int64 880)), (0x60013796#32, 2, .ADD .a1 .x0 .s0),
  (0x60013798#32, 4, .AUIPC .ra (.int64 0xffffc)),
  (0x6001379c#32, 4, .JALR .ra .ra (.int64 (-1652)))
]
private noncomputable def tr_cmp_13 : List (BitVec 32 × Nat × Operation) := [
  (0x600137a0#32, 4, .ADDI .a0 .sp (.int64 1136)), (0x600137a4#32, 4, .ADDI .a1 .sp (.int64 2047)),
  (0x600137a8#32, 4, .ADDI .a1 .a1 (.int64 369)), (0x600137ac#32, 4, .AUIPC .ra (.int64 0xffffc)),
  (0x600137b0#32, 4, .JALR .ra .ra (.int64 (-1672)))
]
private noncomputable def tr_cmp_14 : List (BitVec 32 × Nat × Operation) := [
  (0x600137b4#32, 4, .LBU .a0 ⟨.sp, (.int64 1136)⟩), (0x600137b8#32, 2, .ANDI .a0 .a0 (.int64 1)),
  (0x600137ba#32, 4, .AUIPC .ra (.int64 0xffffa)), (0x600137be#32, 4, .JALR .ra .ra (.int64 1902))
]
private noncomputable def tr_cmp_15 : List (BitVec 32 × Nat × Operation) := [
  (0x600137c2#32, 4, .LBU .a1 ⟨.sp, (.int64 911)⟩), (0x600137c6#32, 2, .SLLI .a0 .a0 7),
  (0x600137c8#32, 2, .XOR .a0 .a0 .a1), (0x600137ca#32, 4, .SB .a0 ⟨.sp, (.int64 911)⟩)
]
private noncomputable def tr_cmp_16 : List (BitVec 32 × Nat × Operation) := [
  (0x600137ce#32, 2, .ADDI .a1 .sp (.int64 880)), (0x600137d0#32, 4, .ADDI .a2 .x0 (.int64 32)),
  (0x600137d4#32, 2, .ADD .a0 .x0 .s2), (0x600137d6#32, 4, .AUIPC .ra (.int64 0x0)),
  (0x600137da#32, 4, .JALR .ra .ra (.int64 1566))
]
private noncomputable def tr_cmp_epi : List (BitVec 32 × Nat × Operation) := [
  (0x600137de#32, 4, .ADDI .sp .sp (.int64 2032)), (0x600137e2#32, 4, .ADDI .sp .sp (.int64 1904)),
  (0x600137e6#32, 2, .LW .ra ⟨.sp, (.int64 252)⟩), (0x600137e8#32, 2, .LW .s0 ⟨.sp, (.int64 248)⟩),
  (0x600137ea#32, 2, .LW .s1 ⟨.sp, (.int64 244)⟩), (0x600137ec#32, 2, .LW .s2 ⟨.sp, (.int64 240)⟩),
  (0x600137ee#32, 2, .LW .s3 ⟨.sp, (.int64 236)⟩), (0x600137f0#32, 2, .LW .s4 ⟨.sp, (.int64 232)⟩),
  (0x600137f2#32, 2, .LW .s5 ⟨.sp, (.int64 228)⟩), (0x600137f4#32, 2, .LW .s6 ⟨.sp, (.int64 224)⟩),
  (0x600137f6#32, 2, .LW .s7 ⟨.sp, (.int64 220)⟩), (0x600137f8#32, 2, .LW .s8 ⟨.sp, (.int64 216)⟩),
  (0x600137fa#32, 2, .LW .s9 ⟨.sp, (.int64 212)⟩),
  (0x600137fc#32, 2, .LW .s10 ⟨.sp, (.int64 208)⟩),
  (0x600137fe#32, 2, .LW .s11 ⟨.sp, (.int64 204)⟩), (0x60013800#32, 2, .ADDI .sp .sp (.int64 256))
]

private theorem chk_cmp_all :
    boot0CheckTrace tr_cmp_0 ∧ boot0CheckTrace tr_cmp_1 ∧ boot0CheckTrace tr_cmp_2 ∧
    boot0CheckTrace tr_cmp_3 ∧ boot0CheckTrace tr_cmp_4 ∧ boot0CheckTrace tr_cmp_5 ∧
    boot0CheckTrace tr_cmp_6 ∧ boot0CheckTrace tr_cmp_7 ∧ boot0CheckTrace tr_cmp_8 ∧
    boot0CheckTrace tr_cmp_9 ∧ boot0CheckTrace tr_cmp_10 ∧ boot0CheckTrace tr_cmp_11 ∧
    boot0CheckTrace tr_cmp_12 ∧ boot0CheckTrace tr_cmp_13 ∧ boot0CheckTrace tr_cmp_14 ∧
    boot0CheckTrace tr_cmp_15 ∧ boot0CheckTrace tr_cmp_16 ∧ boot0CheckTrace tr_cmp_epi ∧
    boot0FetchDecode 0x60013802#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

/-! ## 4. ZERO-ASSUMPTION `ProjectivePoint::as_extended` + `compress` + Epilogue Proof -/

private theorem slot_valid_of_frame {spF : BitVec 32} (hAl : spF.toNat % 4 = 0)
    (hFit : spF.toNat + 4192 < 2 ^ 32) (off nW : Nat) (hOffAl : off % 4 = 0)
    (hEnd : off + 4 * nW ≤ 4192) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word (spF + BitVec.ofNat 32 off) nW w).Valid ∧
    (spF + BitVec.ofNat 32 off).toNat % 4 = 0 ∧
    (spF + BitVec.ofNat 32 off).toNat + 4 * nW < 2 ^ 32 := by
  have hOffLe : off ≤ 4192 := Nat.le_trans (Nat.le_add_right off (4 * nW)) hEnd
  have hSumLt : spF.toNat + off < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hOffLe spF.toNat) hFit
  have hOffLt : off < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left off spF.toNat) hSumLt
  have hN : (spF + BitVec.ofNat 32 off).toNat = spF.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffLt, Nat.mod_eq_of_lt hSumLt]
  have hMod : (spF + BitVec.ofNat 32 off).toNat % 4 = 0 := by rw [hN, Nat.add_mod, hAl, hOffAl]
  have hLt : (spF + BitVec.ofNat 32 off).toNat + 4 * nW < 2 ^ 32 := by
    rw [hN, Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hEnd spF.toNat) hFit
  exact ⟨⟨hMod, Nat.le_of_lt hLt⟩, hMod, hLt⟩

private theorem compress_part1 (env : MmioEnv 32) (calWords : Nat) (hCal : 428 ≤ calWords)
    (st0 : MmioState 32) (frame : Mem 32 → Prop) (spCal : BitVec 32)
    (c0 : CurveCal12)
    (hS3 : c0.s3 = (spCal + BitVec.ofNat 32 (4 * calWords)) + 3736#32)
    (hS4 : c0.s4 = (spCal + BitVec.ofNat 32 (4 * calWords)) + 3776#32)
    (calW s624 s880 s1136 s2416 s2456 qxW qyW qzW s3816 exW eyW ezW etW : Nat → BitVec 32)
    (hVC : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hSpFAl : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat % 4 = 0)
    (hSpFNW : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat + 4192 < 2 ^ 32)
    (hBQx : Fe2625Bnd (2 ^ 27) qxW) (hBQy : Fe2625Bnd (2 ^ 27) qyW)
    (hBQz : Fe2625Bnd (2 ^ 27) qzW)
    (hAt0 : let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      CurveAt env st0 st0 PC_VERIFY_RAW_COMPRESS spF c0
        ((CryptoRegionV2.word spCal calWords calW).asSep ⋆
         (CryptoRegionV2.word (spF + 624#32) 10 s624).asSep ⋆
         (CryptoRegionV2.word (spF + 880#32) 10 s880).asSep ⋆
         (CryptoRegionV2.word (spF + 1136#32) 10 s1136).asSep ⋆
         (CryptoRegionV2.word (spF + 2416#32) 10 s2416).asSep ⋆
         (CryptoRegionV2.word (spF + 2456#32) 10 s2456).asSep ⋆
         ProjPointRegion (spF + 3696#32) qxW qyW qzW ⋆
         (CryptoRegionV2.word (spF + 3816#32) 20 s3816).asSep ⋆
         ExtPointRegion (spF + 3976#32) exW eyW ezW etW ⋆ frame)) :
    let spF := spCal + BitVec.ofNat 32 (4 * calWords)
    let R := projAsExt ⟨feVal qxW, feVal qyW, feVal qzW, 0⟩
    let c1 : CurveCal12 := { c0 with s0 := spF + 4056#32, s1 := spF + 4016#32 }
    ∃ (st1 : MmioState 32)
      (cW' s880' s1136' s2416' s2456' s3816' rxW ryW rzW rtW : Nat → BitVec 32),
      CurveAt env st0 st1 0x6001_374e#32 spF c1
        ((CryptoRegionV2.word spCal calWords cW').asSep ⋆
         (CryptoRegionV2.word (spF + 624#32) 10 s624).asSep ⋆
         (CryptoRegionV2.word (spF + 880#32) 10 s880').asSep ⋆
         (CryptoRegionV2.word (spF + 1136#32) 10 s1136').asSep ⋆
         (CryptoRegionV2.word (spF + 2416#32) 10 s2416').asSep ⋆
         (CryptoRegionV2.word (spF + 2456#32) 10 s2456').asSep ⋆
         ProjPointRegion (spF + 3696#32) qxW qyW qzW ⋆
         (CryptoRegionV2.word (spF + 3816#32) 20 s3816').asSep ⋆
         ExtPointRegion (spF + 3976#32) rxW ryW rzW rtW ⋆ frame) ∧
      feVal rxW % p25519 = R.X ∧ feVal ryW % p25519 = R.Y ∧
      feVal rzW % p25519 = R.Z ∧ feVal rtW % p25519 = R.T ∧
      Fe2625Bnd (2 ^ 27) rxW ∧ Fe2625Bnd (2 ^ 27) ryW ∧
      feVal s2416' % p25519 = (fePow250m1 R.Z) ^ (2 ^ 5) % p25519 ∧
      feVal s1136' % p25519 = R.Z ^ 11 % p25519 ∧
      Fe2625Bnd (2 ^ 27) s2416' ∧ Fe2625Bnd (2 ^ 27) s1136' := by
  intro spF R c1
  rcases chk_cmp_all with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, _⟩
  have hCal224 : 224 ≤ calWords := Nat.le_trans (by decide) hCal
  have hCal104 : 104 ≤ calWords := Nat.le_trans (by decide) hCal
  have hCal68 : 68 ≤ calWords := Nat.le_trans (by decide) hCal
  have hCal8 : 8 ≤ calWords := Nat.le_trans (by decide) hCal
  have hCal4 : 4 ≤ calWords := Nat.le_trans (by decide) hCal
  have hSpFAl' : spF.toNat % 4 = 0 := hSpFAl
  have hSpFNW' : spF.toNat + 4192 < 2 ^ 32 := hSpFNW
  have hSl := fun off nW hOA hE w => slot_valid_of_frame hSpFAl' hSpFNW' off nW hOA hE w
  have hP3696 : (spF + 3696#32) + 40#32 = spF + 3736#32 := by rw [BitVec.add_assoc]; rfl
  have hP3776 : (spF + 3696#32) + 80#32 = spF + 3776#32 := by rw [BitVec.add_assoc]; rfl
  have hE4016 : (spF + 3976#32) + 40#32 = spF + 4016#32 := by rw [BitVec.add_assoc]; rfl
  have hE4056 : (spF + 3976#32) + 80#32 = spF + 4056#32 := by rw [BitVec.add_assoc]; rfl
  have hE4096 : (spF + 3976#32) + 120#32 = spF + 4096#32 := by rw [BitVec.add_assoc]; rfl
  have hP2456 : (spF + 2416#32) + 40#32 = spF + 2456#32 := by rw [BitVec.add_assoc]; rfl
  let rSl (off : BitVec 32) (n : Nat) w := (CryptoRegionV2.word (spF + off) n w).asSep
  let rPre := rSl 624#32 10 s624 ⋆ rSl 880#32 10 s880 ⋆ rSl 1136#32 10 s1136 ⋆
    rSl 2416#32 10 s2416 ⋆ rSl 2456#32 10 s2456 ⋆ frame
  have hAt0' : CurveAt env st0 st0 PC_VERIFY_RAW_COMPRESS spF c0
      ((CryptoRegionV2.word spCal calWords calW).asSep ⋆
       rSl 3696#32 10 qxW ⋆ rSl 3736#32 10 qyW ⋆ rSl 3776#32 10 qzW ⋆
       rSl 3816#32 20 s3816 ⋆
       rSl 3976#32 10 exW ⋆ rSl 4016#32 10 eyW ⋆ rSl 4056#32 10 ezW ⋆ rSl 4096#32 10 etW ⋆
       rPre) := hAt0.reframe (by
    dsimp only [spF, rPre, rSl]; unfold ProjPointRegion ExtPointRegion
    rw [hP3696, hP3776, hE4016, hE4056, hE4096]; dsimp only [spF]; ac_rfl)
  -- 0. mul(3976, 3696, 3776): R.X = Q.X * Q.Z
  let fr0 := rSl 3736#32 10 qyW ⋆ rSl 3816#32 20 s3816 ⋆
    rSl 4016#32 10 eyW ⋆ rSl 4056#32 10 ezW ⋆ rSl 4096#32 10 etW ⋆ rPre
  rcases stepMulTight (cW := calW) (oInit := exW) (aW := qxW) (bW := qzW) (fr := fr0)
      tr_cmp_0 hc0 0x6001_36a2#32 ((spF + 2047#32) + 1929#32) ((spF + 2047#32) + 1649#32)
      (0#32 + c0.s4) c0 hCal224 hVC (hSl 3976 10 (by decide) (by decide) exW).1
      (hSl 3696 10 (by decide) (by decide) qxW).1 (hSl 3776 10 (by decide) (by decide) qzW).1
      (by decide) hAt0' (by dsimp only [fr0, rSl]; ac_rfl) hBQx hBQz
      (by rw [BitVec.add_assoc spF]; rfl) (by rw [BitVec.add_assoc spF]; rfl)
      (by rw [BitVec.zero_add, hS4]) rfl
    with ⟨st1, cW1, rxW, hAt1, hRxM, hRxT⟩
  -- 1. mul(4016, 3736, 3776): R.Y = Q.Y * Q.Z (sets s1 = spF + 4016)
  let c1a : CurveCal12 := { c0 with s1 := (spF + 2047#32) + 1969#32 }
  let c1b : CurveCal12 := { c0 with s1 := spF + 4016#32 }
  let fr1 := rSl 3696#32 10 qxW ⋆ rSl 3816#32 20 s3816 ⋆
    rSl 3976#32 10 rxW ⋆ rSl 4056#32 10 ezW ⋆ rSl 4096#32 10 etW ⋆ rPre
  rcases stepMulTight (cW := cW1) (oInit := eyW) (aW := qyW) (bW := qzW) (fr := fr1)
      tr_cmp_1 hc1 0x6001_36b8#32 (0#32 + ((spF + 2047#32) + 1969#32)) (0#32 + c0.s3)
      (0#32 + c0.s4) c1a hCal224 ⟨hVC.1, hVC.2⟩ (hSl 4016 10 (by decide) (by decide) eyW).1
      (hSl 3736 10 (by decide) (by decide) qyW).1 (hSl 3776 10 (by decide) (by decide) qzW).1
      (by decide) hAt1 (by dsimp only [fr0, fr1, rSl]; ac_rfl) hBQy hBQz
      (by rw [BitVec.zero_add, BitVec.add_assoc spF]; rfl) (by rw [BitVec.zero_add, hS3])
      (by rw [BitVec.zero_add, hS4]) rfl
    with ⟨st2, cW2, ryW, hAt2a, hRyM, hRyT⟩
  have hAt2 : CurveAt env st0 st2 0x6001_36b8#32 spF c1b _ := hAt2a.updCal
    (CurveCal12.ext rfl (by dsimp only [c1a, c1b]; rw [BitVec.add_assoc spF]; rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  -- 2. sq_internal(3816, 3776): tmp = Q.Z^2 (unreduced 64-bit)
  let fr2 := rSl 3696#32 10 qxW ⋆ rSl 3736#32 10 qyW ⋆
    rSl 3976#32 10 rxW ⋆ rSl 4016#32 10 ryW ⋆ rSl 4056#32 10 ezW ⋆ rSl 4096#32 10 etW ⋆ rPre
  rcases stepSqInternal27 (cW := cW2) (oInit := s3816) (inW := qzW) (fr := fr2)
      tr_cmp_2 hc2 0x6001_36ca#32 ((spF + 2047#32) + 1769#32) (0#32 + c0.s4) c1b
      hCal68 ⟨hVC.1, hVC.2⟩ (hSl 3816 20 (by decide) (by decide) s3816).1
      (hSl 3776 10 (by decide) (by decide) qzW).1 (by decide) hAt2
      (by dsimp only [fr1, fr2, rSl]; ac_rfl) hBQz
      (by rw [BitVec.add_assoc spF]; rfl) (by rw [BitVec.zero_add, hS4]) rfl
    with ⟨st3, cW3, tmpW, hAt3, hLo, hHi, hBnd63, hSqM⟩
  -- 3. reduce(4056, 3816): R.Z = Q.Z^2 tight (sets s0 = spF + 4056)
  let c1c : CurveCal12 := { c1b with s0 := (spF + 2047#32) + 2009#32 }
  let fr3 := rSl 3696#32 10 qxW ⋆ rSl 3736#32 10 qyW ⋆ rSl 3776#32 10 qzW ⋆
    rSl 3976#32 10 rxW ⋆ rSl 4016#32 10 ryW ⋆ rSl 4096#32 10 etW ⋆ rPre
  rcases stepReduceTight63 (cW := cW3) (oInit := ezW) (inW := tmpW) (fr := fr3)
      tr_cmp_3 hc3 0x6001_36e4#32 (0#32 + ((spF + 2047#32) + 2009#32))
      ((spF + 2047#32) + 1769#32) c1c hCal8 ⟨hVC.1, hVC.2⟩
      (hSl 4056 10 (by decide) (by decide) ezW).1 (hSl 3816 20 (by decide) (by decide) tmpW).1
      (by decide) hAt3 (by dsimp only [fr2, fr3, rSl]; ac_rfl) hLo hHi hBnd63
      (by rw [BitVec.zero_add, BitVec.add_assoc spF]; rfl) (by rw [BitVec.add_assoc spF]; rfl) rfl
    with ⟨st4, cW4, rzW, s3816', hAt4a, hRzM, hRzT⟩
  have hAt4 : CurveAt env st0 st4 0x6001_36e4#32 spF c1 _ := hAt4a.updCal
    (CurveCal12.ext (by dsimp only [c1c, c1]; rw [BitVec.add_assoc spF]; rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  -- 4. mul(4096, 3696, 3736): R.T = Q.X * Q.Y
  let fr4 := rSl 3776#32 10 qzW ⋆ rSl 3816#32 20 s3816' ⋆
    rSl 3976#32 10 rxW ⋆ rSl 4016#32 10 ryW ⋆ rSl 4056#32 10 rzW ⋆ rPre
  rcases stepMulTight (cW := cW4) (oInit := etW) (aW := qxW) (bW := qyW) (fr := fr4)
      tr_cmp_4 hc4 0x6001_36fa#32 (4096#32 + spF) ((spF + 2047#32) + 1649#32) (0#32 + c0.s3) c1
      hCal224 ⟨hVC.1, hVC.2⟩ (hSl 4096 10 (by decide) (by decide) etW).1
      (hSl 3696 10 (by decide) (by decide) qxW).1 (hSl 3736 10 (by decide) (by decide) qyW).1
      (by decide) hAt4 (by dsimp only [fr3, fr4, rSl]; ac_rfl) hBQx hBQy
      (BitVec.add_comm _ _) (by rw [BitVec.add_assoc spF]; rfl) (by rw [BitVec.zero_add, hS3]) rfl
    with ⟨st5, cW5, rtW, hAt5, hRtM, _⟩
  -- 5. pow22501(2416, 4056): (t19 = R.Z^(2^250-1), t3 = R.Z^11)
  have h2416_80 := hSl 2416 20 (by decide) (by decide) s2416
  let rQAll := rSl 3696#32 10 qxW ⋆ rSl 3736#32 10 qyW ⋆ rSl 3776#32 10 qzW ⋆
    rSl 3816#32 20 s3816' ⋆ rSl 3976#32 10 rxW ⋆ rSl 4016#32 10 ryW ⋆ rSl 4096#32 10 rtW
  let fr5 := rSl 624#32 10 s624 ⋆ rSl 880#32 10 s880 ⋆ rSl 1136#32 10 s1136 ⋆ rQAll ⋆ frame
  rcases stepPow22501 (cW := cW5) (o0Init := s2416) (o1Init := s2456) (inW := rzW) (fr := fr5)
      tr_cmp_5 hc5 0x6001_370c#32 ((spF + 2047#32) + 369#32) (0#32 + (spF + 4056#32)) c1
      hCal ⟨hVC.1, hVC.2⟩ h2416_80.2.1 h2416_80.2.2
      (hSl 4056 10 (by decide) (by decide) rzW).1 (by decide) hAt5
      (by rw [hP2456]; dsimp only [fr4, fr5, rPre, rQAll, rSl]; ac_rfl) hRzT
      (by rw [BitVec.add_assoc spF]; rfl) (BitVec.zero_add _) rfl
    with ⟨st6, cW6, t19W, t3W, hAt6, hT19M, hT3M, hT19T, hT3T⟩
  -- 6. memcpy(880, 2416, 40): copy t19
  have h880_40 := hSl 880 10 (by decide) (by decide) s880
  have h2416_40 := hSl 2416 10 (by decide) (by decide) t19W
  let fr6 := rSl 624#32 10 s624 ⋆ rSl 1136#32 10 s1136 ⋆ rSl 2456#32 10 t3W ⋆
    rSl 4056#32 10 rzW ⋆ rQAll ⋆ frame
  rcases stepMemcpyN_zero (nW := 10) (cW := cW6) (dInit := s880) (sW := t19W) (fr := fr6)
      tr_cmp_6 hc6 0x6001_3722#32 (spF + 880#32) ((spF + 2047#32) + 369#32) c1
      (by decide) hCal4 ⟨hVC.1, hVC.2⟩ hCalNW h880_40.2.1 h880_40.2.2 h2416_40.2.1 h2416_40.2.2
      (by decide) hAt6 (by rw [hP2456]; dsimp only [fr5, fr6, rSl]; ac_rfl)
      rfl (by rw [BitVec.add_assoc spF]; rfl) rfl
    with ⟨st7, cW7, hAt7⟩
  -- 7. memcpy(1136, 2456, 40): copy t3
  have h1136_40 := hSl 1136 10 (by decide) (by decide) s1136
  have h2456_40 := hSl 2456 10 (by decide) (by decide) t3W
  let fr7 := rSl 624#32 10 s624 ⋆ rSl 880#32 10 t19W ⋆ rSl 2416#32 10 t19W ⋆
    rSl 4056#32 10 rzW ⋆ rQAll ⋆ frame
  rcases stepMemcpyN_zero (nW := 10) (cW := cW7) (dInit := s1136) (sW := t3W) (fr := fr7)
      tr_cmp_7 hc7 0x6001_373a#32 (spF + 1136#32) ((spF + 2047#32) + 409#32) c1
      (by decide) hCal4 ⟨hVC.1, hVC.2⟩ hCalNW h1136_40.2.1 h1136_40.2.2
      h2456_40.2.1 h2456_40.2.2 (by decide) hAt7 (by dsimp only [fr6, fr7, rSl]; ac_rfl)
      rfl (by rw [BitVec.add_assoc spF]; rfl) rfl
    with ⟨st8, cW8, hAt8⟩
  -- 8. pow2k(2416, 880, 5): t19^(2^5)
  let fr8 := rSl 624#32 10 s624 ⋆ rSl 1136#32 10 t3W ⋆ rSl 2456#32 10 t3W ⋆
    rSl 4056#32 10 rzW ⋆ rQAll ⋆ frame
  rcases stepPow2k (k := 5) (cW := cW8) (oInit := t19W) (inW := t19W) (fr := fr8)
      tr_cmp_8 hc8 0x6001_374e#32 ((spF + 2047#32) + 369#32) (spF + 880#32) c1
      (by decide) (by decide) hCal104 ⟨hVC.1, hVC.2⟩ h2416_40.2.1 h2416_40.2.2
      (hSl 880 10 (by decide) (by decide) t19W).1 (by decide) hAt8
      (by dsimp only [fr7, fr8, rSl]; ac_rfl) hT19T (by rw [BitVec.add_assoc spF]; rfl) rfl rfl
    with ⟨st9, cW9, p5W, hAt9, hP5M, hP5T⟩
  have hRzEq : feVal rzW % p25519 = R.Z := hRzM.trans hSqM
  have hT19R : feVal t19W % p25519 = fePow250m1 R.Z :=
    hT19M.trans (fePow250m1_mod_congr (hRzEq.trans (feMul_mod_p _ _).symm))
  have hT3R : feVal t3W % p25519 = R.Z ^ 11 % p25519 :=
    hT3M.trans (nat_pow_mod_congr' (hRzEq.trans (feMul_mod_p _ _).symm))
  have hP5R : feVal p5W % p25519 = (fePow250m1 R.Z) ^ (2 ^ 5) % p25519 :=
    hP5M.trans (nat_pow_mod_congr' (hT19R.trans
      (Nat.mod_eq_of_lt (fePow250m1_lt R.Z)).symm))
  refine ⟨st9, cW9, t19W, t3W, p5W, t3W, s3816', rxW, ryW, rzW, rtW,
    hAt9.reframe (by
      unfold ProjPointRegion ExtPointRegion; rw [hP3696, hP3776, hE4016, hE4056, hE4096]
      dsimp only [fr8, rQAll, rSl]; ac_rfl),
    hRxM, hRyM, hRzEq, hRtM, fe2625Bnd27_of_tight hRxT, fe2625Bnd27_of_tight hRyT,
    hP5R, hT3R, fe2625Bnd27_of_tight hP5T, fe2625Bnd27_of_tight hT3T⟩

private theorem compress_part2_epilogue (env : MmioEnv 32) (calWords : Nat) (hCal : 224 ≤ calWords)
    (st0 st1 : MmioState 32) (frame : Mem 32 → Prop) (spCal pOut32 : BitVec 32)
    (c0 : CurveCal12) (hS2 : c0.s2 = pOut32) (R : ExtPoint)
    (cW1 s624 s880 s1136 s2416 s2456 rxW ryW rzW rtW svW : Nat → BitVec 32)
    (outInit : Nat → UInt8)
    (hVC : (CryptoRegionV2.word spCal calWords cW1).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hSpFAl : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat % 4 = 0)
    (hSpFNW : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat + 4192 < 2 ^ 32)
    (hOutAl : pOut32.toNat % 4 = 0) (hOutNW : pOut32.toNat + 32 < 2 ^ 32)
    (hRaAl : (svW 12).toNat % 2 = 0)
    (hRxM : feVal rxW % p25519 = R.X % p25519) (hRyM : feVal ryW % p25519 = R.Y % p25519)
    (hBRx : Fe2625Bnd (2 ^ 27) rxW) (hBRy : Fe2625Bnd (2 ^ 27) ryW)
    (hP5R : feVal s2416 % p25519 = (fePow250m1 R.Z) ^ (2 ^ 5) % p25519)
    (hT3R : feVal s1136 % p25519 = R.Z ^ 11 % p25519)
    (hBP5 : Fe2625Bnd (2 ^ 27) s2416) (hBT3 : Fe2625Bnd (2 ^ 27) s1136)
    (hAt1 : let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      let c1 : CurveCal12 := { c0 with s0 := spF + 4056#32, s1 := spF + 4016#32 }
      CurveAt env st0 st1 0x6001_374e#32 spF c1
        ((CryptoRegionV2.word spCal calWords cW1).asSep ⋆
         (CryptoRegionV2.word (spF + 624#32) 10 s624).asSep ⋆
         (CryptoRegionV2.word (spF + 880#32) 10 s880).asSep ⋆
         (CryptoRegionV2.word (spF + 1136#32) 10 s1136).asSep ⋆
         (CryptoRegionV2.word (spF + 2416#32) 10 s2416).asSep ⋆
         (CryptoRegionV2.word (spF + 2456#32) 10 s2456).asSep ⋆
         ExtPointRegion (spF + 3976#32) rxW ryW rzW rtW ⋆
         (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
         (CryptoRegionV2.byte pOut32 32 outInit).asSep ⋆ frame)) :
    let spF := spCal + BitVec.ofNat 32 (4 * calWords)
    ∃ (k : Nat) (stF : MmioState 32)
      (cW' s624' s880' s1136' s2416' s2456' : Nat → BitVec 32) (outB : Nat → UInt8),
      Boot0Steps env k st0 stF ∧ stF.mmioLog = st0.mmioLog ∧ stF.mach.pc = pc64 (svW 12) ∧
      stF.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 1048)) ∧
      cal12OfRf stF.mach.data.regs =
        ⟨svW 11, svW 10, svW 9, svW 8, svW 7, svW 6, svW 5, svW 4,
         svW 3, svW 2, svW 1, svW 0⟩ ∧
      (stF.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords cW').asSep ⋆
        (CryptoRegionV2.word (spF + 624#32) 10 s624').asSep ⋆
        (CryptoRegionV2.word (spF + 880#32) 10 s880').asSep ⋆
        (CryptoRegionV2.word (spF + 1136#32) 10 s1136').asSep ⋆
        (CryptoRegionV2.word (spF + 2416#32) 10 s2416').asSep ⋆
        (CryptoRegionV2.word (spF + 2456#32) 10 s2456').asSep ⋆
        ExtPointRegion (spF + 3976#32) rxW ryW rzW rtW ⋆
        (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
        (CryptoRegionV2.byte pOut32 32 outB).asSep ⋆ frame) ∧
      (List.range 32).map outB = edPointEncode R := by
  intro spF
  rcases chk_cmp_all with
    ⟨_, _, _, _, _, _, _, _, _, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hcEpi, hDecRet⟩
  have hCal40 : 40 ≤ calWords := Nat.le_trans (by decide) hCal
  have hCal4 : 4 ≤ calWords := Nat.le_trans (by decide) hCal
  have hSpFAl' : spF.toNat % 4 = 0 := hSpFAl
  have hSpFNW' : spF.toNat + 4192 < 2 ^ 32 := hSpFNW
  have hSl := fun off nW hOA hE w => slot_valid_of_frame hSpFAl' hSpFNW' off nW hOA hE w
  have hE4016 : (spF + 3976#32) + 40#32 = spF + 4016#32 := by rw [BitVec.add_assoc]; rfl
  have hE4056 : (spF + 3976#32) + 80#32 = spF + 4056#32 := by rw [BitVec.add_assoc]; rfl
  have hE4096 : (spF + 3976#32) + 120#32 = spF + 4096#32 := by rw [BitVec.add_assoc]; rfl
  let rSl (off : BitVec 32) (n : Nat) w := (CryptoRegionV2.word (spF + off) n w).asSep
  let rSv := rSl 4140#32 13 svW
  let rOut b := (CryptoRegionV2.byte pOut32 32 b).asSep
  let rZT := rSl 4056#32 10 rzW ⋆ rSl 4096#32 10 rtW ⋆ rSv ⋆ rOut outInit ⋆ frame
  let c1 : CurveCal12 := { c0 with s0 := spF + 4056#32, s1 := spF + 4016#32 }
  have hAt1' : CurveAt env st0 st1 0x6001_374e#32 spF c1
      ((CryptoRegionV2.word spCal calWords cW1).asSep ⋆
       rSl 624#32 10 s624 ⋆ rSl 880#32 10 s880 ⋆ rSl 1136#32 10 s1136 ⋆
       rSl 2416#32 10 s2416 ⋆ rSl 2456#32 10 s2456 ⋆
       rSl 3976#32 10 rxW ⋆ rSl 4016#32 10 ryW ⋆ rZT) := hAt1.reframe (by
    unfold ExtPointRegion; rw [hE4016, hE4056, hE4096]
    dsimp only [spF, rZT, rSl, rSv, rOut]; ac_rfl)
  -- 9. mul(624, 2416, 1136): z_inv = feInv R.Z
  let fr9 := rSl 880#32 10 s880 ⋆ rSl 2456#32 10 s2456 ⋆
    rSl 3976#32 10 rxW ⋆ rSl 4016#32 10 ryW ⋆ rZT
  rcases stepMulTight (cW := cW1) (oInit := s624) (aW := s2416) (bW := s1136) (fr := fr9)
      tr_cmp_9 hc9 0x6001_3764#32 (spF + 624#32) ((spF + 2047#32) + 369#32) (spF + 1136#32) c1
      hCal hVC (hSl 624 10 (by decide) (by decide) s624).1
      (hSl 2416 10 (by decide) (by decide) s2416).1 (hSl 1136 10 (by decide) (by decide) s1136).1
      (by decide) hAt1' (by dsimp only [fr9, rSl]; ac_rfl) hBP5 hBT3
      rfl (by rw [BitVec.add_assoc spF]; rfl) rfl rfl
    with ⟨st2, cW2, ziW, hAt2, hZiM, hZiT⟩
  have hZiEq : feVal ziW % p25519 = feInv R.Z :=
    hZiM.trans ((feMul_mod_congr (hP5R.trans (Nat.mod_mod _ _).symm)
      (hT3R.trans (Nat.mod_mod _ _).symm)).trans (pow22501_pow2k5_mul_eq_feInv R.Z))
  -- 10. mul(2416, 3976, 624): x_aff = feMul R.X (feInv R.Z)
  let fr10 := rSl 880#32 10 s880 ⋆ rSl 1136#32 10 s1136 ⋆ rSl 2456#32 10 s2456 ⋆
    rSl 4016#32 10 ryW ⋆ rZT
  rcases stepMulTight (cW := cW2) (oInit := s2416) (aW := rxW) (bW := ziW) (fr := fr10)
      tr_cmp_10 hc10 0x6001_377e#32 ((spF + 2047#32) + 369#32) ((spF + 2047#32) + 1929#32)
      (spF + 624#32) c1 hCal ⟨hVC.1, hVC.2⟩ (hSl 2416 10 (by decide) (by decide) s2416).1
      (hSl 3976 10 (by decide) (by decide) rxW).1 (hSl 624 10 (by decide) (by decide) ziW).1
      (by decide) hAt2 (by dsimp only [fr9, fr10, rSl]; ac_rfl) hBRx (fe2625Bnd27_of_tight hZiT)
      (by rw [BitVec.add_assoc spF]; rfl) (by rw [BitVec.add_assoc spF]; rfl) rfl rfl
    with ⟨st3, cW3, xaW, hAt3, hXaM, _⟩
  have hZiMod : feVal ziW % p25519 = feInv R.Z % p25519 :=
    hZiEq.trans (Nat.mod_eq_of_lt (by rw [feInv_eq_pow]; exact Nat.mod_lt _ p25519_pos')).symm
  have hXaEq : feVal xaW % p25519 = feMul R.X (feInv R.Z) :=
    hXaM.trans (feMul_mod_congr hRxM hZiMod)
  -- 11. mul(2456, 4016, 624): y_aff = feMul R.Y (feInv R.Z) (sets s0 = spF + 2456)
  let c2a : CurveCal12 := { c1 with s0 := (spF + 2047#32) + 409#32 }
  let c2 : CurveCal12 := { c1 with s0 := spF + 2456#32 }
  let fr11 := rSl 880#32 10 s880 ⋆ rSl 1136#32 10 s1136 ⋆ rSl 2416#32 10 xaW ⋆
    rSl 3976#32 10 rxW ⋆ rZT
  rcases stepMulTight (cW := cW3) (oInit := s2456) (aW := ryW) (bW := ziW) (fr := fr11)
      tr_cmp_11 hc11 0x6001_3794#32 (0#32 + ((spF + 2047#32) + 409#32)) (0#32 + (spF + 4016#32))
      (spF + 624#32) c2a hCal ⟨hVC.1, hVC.2⟩ (hSl 2456 10 (by decide) (by decide) s2456).1
      (hSl 4016 10 (by decide) (by decide) ryW).1 (hSl 624 10 (by decide) (by decide) ziW).1
      (by decide) hAt3 (by dsimp only [fr10, fr11, rSl]; ac_rfl) hBRy (fe2625Bnd27_of_tight hZiT)
      (by rw [BitVec.zero_add, BitVec.add_assoc spF]; rfl) (BitVec.zero_add _) rfl rfl
    with ⟨st4, cW4, yaW, hAt4a, hYaM, _⟩
  have hAt4 : CurveAt env st0 st4 0x6001_3794#32 spF c2 _ := hAt4a.updCal
    (CurveCal12.ext (by dsimp only [c2a, c2]; rw [BitVec.add_assoc spF]; rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hYaEq : feVal yaW % p25519 = feMul R.Y (feInv R.Z) :=
    hYaM.trans (feMul_mod_congr hRyM hZiMod)
  -- Split 10-word scratch slots 880 & 1136 into 8w (= 32B) + 2w tail for to_bytes!
  have hSp880 : rSl 880#32 10 s880 =
      (CryptoRegionV2.word (spF + 880#32) 8 s880).asSep ⋆
      (CryptoRegionV2.word (spF + 912#32) 2 (fun i => s880 (8 + i))).asSep := by
    dsimp only [rSl]; rw [wordRegionV2_split_at (spF + 880#32) 8 2 s880 (by decide)]
    rw [show (spF + 880#32) + BitVec.ofNat 32 (4 * 8) = spF + 912#32 by rw [BitVec.add_assoc]; rfl]
  have hSp1136 : rSl 1136#32 10 s1136 =
      (CryptoRegionV2.word (spF + 1136#32) 8 s1136).asSep ⋆
      (CryptoRegionV2.word (spF + 1168#32) 2 (fun i => s1136 (8 + i))).asSep := by
    dsimp only [rSl]; rw [wordRegionV2_split_at (spF + 1136#32) 8 2 s1136 (by decide)]
    rw [show (spF + 1136#32) + BitVec.ofNat 32 (4 * 8) = spF + 1168#32 by
      rw [BitVec.add_assoc]; rfl]
  rcases wordRegionV2_exists_byte (spF + 880#32) 8 s880 with ⟨yInitB, hyInitB⟩
  rcases wordRegionV2_exists_byte (spF + 1136#32) 8 s1136 with ⟨xInitB, hxInitB⟩
  -- 12. to_bytes(880, 2456): yB
  let rExtA := rSl 624#32 10 ziW ⋆
    (CryptoRegionV2.word (spF + 912#32) 2 (fun i => s880 (8 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 1168#32) 2 (fun i => s1136 (8 + i))).asSep ⋆
    ExtPointRegion (spF + 3976#32) rxW ryW rzW rtW
  let rTail2 := rExtA ⋆ rSv ⋆ rOut outInit ⋆ frame
  have hTailEq : rSl 624#32 10 ziW ⋆
      (CryptoRegionV2.word (spF + 912#32) 2 (fun i => s880 (8 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 1168#32) 2 (fun i => s1136 (8 + i))).asSep ⋆
      rSl 3976#32 10 rxW ⋆ rSl 4016#32 10 ryW ⋆ rZT = rTail2 := by
    dsimp only [rTail2, rExtA, rZT, rSl, rSv, rOut]
    unfold ExtPointRegion; rw [hE4016, hE4056, hE4096]; ac_rfl
  let fr12 := (CryptoRegionV2.byte (spF + 1136#32) 32 xInitB).asSep ⋆
    rSl 2416#32 10 xaW ⋆ rTail2
  have hV880B : (CryptoRegionV2.byte (spF + 880#32) 32 yInitB).Valid :=
    (hSl 880 8 (by decide) (by decide) s880).1.2
  have hV1136B : (CryptoRegionV2.byte (spF + 1136#32) 32 xInitB).Valid :=
    (hSl 1136 8 (by decide) (by decide) s1136).1.2
  rcases stepToBytes (cW := cW4) (inW := yaW) (fr := fr12) (oInit := yInitB)
      tr_cmp_12 hc12 0x6001_37a0#32 (spF + 880#32) (0#32 + (spF + 2456#32)) c2
      hCal40 ⟨hVC.1, hVC.2⟩ hV880B (hSl 2456 10 (by decide) (by decide) yaW).1 (by decide) hAt4
      (by dsimp only [fr11, fr12, rSl] at hSp880 hSp1136 hTailEq ⊢
          rw [hSp880, hSp1136, hyInitB, hxInitB, ← hTailEq]; ac_rfl)
      rfl (BitVec.zero_add _) rfl
    with ⟨st5, cW5, yB, hAt5, hYBVal, hYBLt⟩
  -- 13. to_bytes(1136, 2416): xB
  let fr13 := (CryptoRegionV2.byte (spF + 880#32) 32 yB).asSep ⋆ rSl 2456#32 10 yaW ⋆ rTail2
  rcases stepToBytes (cW := cW5) (inW := xaW) (fr := fr13) (oInit := xInitB)
      tr_cmp_13 hc13 0x6001_37b4#32 (spF + 1136#32) ((spF + 2047#32) + 369#32) c2
      hCal40 ⟨hVC.1, hVC.2⟩ hV1136B (hSl 2416 10 (by decide) (by decide) xaW).1 (by decide) hAt5
      (by dsimp only [fr12, fr13, rSl]; ac_rfl) rfl (by rw [BitVec.add_assoc spF]; rfl) rfl
    with ⟨st6, cW6, xB, hAt6, hXBVal, _⟩
  -- 14. LBU a0, 1136(sp); ANDI a0, 1; call black_box(0x6000_df28)
  let m14 : CryptoMemV2 :=
    ⟨.byte (spF + 1136#32) 32 xB, .empty, .empty, .empty, .empty, .empty⟩
  let r14 := mkCryptoRegsV2 st6.mach.data.regs
    [(.sp, .ptr 0 (spF + 1136#32) ((-1136 : Int64).toBitVec.setWidth 32))]
  have hSp1136' : (spF + 1136#32) + (-1136 : Int64).toBitVec.setWidth 32 = spF := by
    rw [BitVec.add_assoc spF, show (1136#32 : BitVec 32) + (-1136 : Int64).toBitVec.setWidth 32 =
      0#32 from rfl, BitVec.add_zero]
  let fr14 := (CryptoRegionV2.word spCal calWords cW6).asSep ⋆
    (CryptoRegionV2.byte (spF + 880#32) 32 yB).asSep ⋆ rSl 2416#32 10 xaW ⋆
    rSl 2456#32 10 yaW ⋆ rTail2
  rcases cryptoSymTraceV2_checkpoint env tr_cmp_14 hc14 ⟨0x6001_37b4#32, r14, m14⟩ fr14 st6
      (fun cs => (cs.mem, cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .ra).eval,
        (cs.regs.get .a0).eval, cal12OfSym cs.regs))
      (m14, PC_SUBTLE_BLACK_BOX, (spF + 1136#32) + (-1136 : Int64).toBitVec.setWidth 32,
       0x6001_37c2#32, (xB 0).toBitVec.zeroExtend 32 &&& 1#32, cal12OfRf st6.mach.data.regs)
      ⟨hAt6.2.2.1, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
        exact ⟨by dsimp only; decide, hAt6.2.2.2.1.trans hSp1136'.symm, rfl⟩,
       cryptoMemV2_mk1_matches hV1136B (by
         have h := hAt6.2.2.2.2.2; dsimp only [fr13, fr14, rSl] at h ⊢
         exact sep_mp_str (by ac_rfl) h)⟩ rfl
    with ⟨⟨_, r14', m14'⟩, st7a, hB14, hL14, ⟨hPc7a, hAg7a, hM7a⟩, hCk14⟩
  have hM14e : m14' = m14 := congrArg Prod.fst hCk14; subst hM14e
  have h7aM := (cryptoMemV2_mk1_unmatch hM7a).2
  rcases carve_top_stack (by decide : 0 < 4) (calW := cW6) hCal4 ⟨hVC.1, hVC.2⟩
    with ⟨_, hVTbb, hSpTbb, hSpEqbb⟩
  rcases wordRegionV2_exists_byte (spCal + BitVec.ofNat 32 (4 * (calWords - 4))) 4
      (fun i => cW6 (calWords - 4 + i))
    with ⟨bb0, hbb0⟩
  let frBB := (CryptoRegionV2.word spCal (calWords - 4) cW6).asSep ⋆
    (CryptoRegionV2.byte (spF + 1136#32) 32 xB).asSep ⋆
    (CryptoRegionV2.byte (spF + 880#32) 32 yB).asSep ⋆ rSl 2416#32 10 xaW ⋆
    rSl 2456#32 10 yaW ⋆ rTail2
  rcases subtle_black_box_framed env st7a frBB (spCal + BitVec.ofNat 32 (4 * (calWords - 4))) bb0
      ((xB 0).toBitVec.zeroExtend 32 &&& 1#32) 0x6001_37c2#32
      (hPc7a.trans (congrArg pc64 (congrArg (fun x => x.2.1) hCk14)))
      (((hAg7a .sp).1.trans (congrArg (fun x => x.2.2.1) hCk14)).trans
        (hSp1136'.trans hSpTbb.symm))
      ((hAg7a .a0).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk14))
      ((hAg7a .ra).1.trans (congrArg (fun x => x.2.2.2.1) hCk14)) (by decide)
      hVTbb.2 (by dsimp only [fr14, frBB] at h7aM ⊢; rw [hSpEqbb, hbb0] at h7aM
                  exact sep_mp_str (by ac_rfl) h7aM)
    with ⟨st7, bb1, hBbb, hLbb, hPc7, hSp7, hA07, hC7, hM7⟩
  let cW7 : Nat → BitVec 32 :=
    fun i => if i < calWords - 4 then cW6 i else leBytesToWord bb1 (i - (calWords - 4))
  have hM7w : st7.mach.data.dmem =⋆
      (CryptoRegionV2.byte (spF + 880#32) 32 yB).asSep ⋆
      ((CryptoRegionV2.word spCal calWords cW7).asSep ⋆
       (CryptoRegionV2.byte (spF + 1136#32) 32 xB).asSep ⋆ rSl 2416#32 10 xaW ⋆
       rSl 2456#32 10 yaW ⋆ rTail2) := by
    rw [← wordRegionV2_leBytesToWord_eq_byte _ 4 bb1] at hM7
    dsimp only [frBB] at hM7
    rw [← glue_top_stack (spCal := spCal) cW6 (leBytesToWord bb1) hCal4
          (nat_4_mul_le_of_valid hVC)]
    exact sep_mp_str (by ac_rfl) hM7
  have hA0Bit : st7.mach.data.regs.get .a0 = BitVec.ofNat 32 ((xB 0).toNat % 2) := by
    rw [hA07]; apply BitVec.eq_of_toNat_eq
    change ((((xB 0).toBitVec.setWidth 32) &&& 1#32) &&& 0xff#32).toNat = _
    have htn : (xB 0).toBitVec.toNat = (xB 0).toNat := rfl
    have hLt32 : (xB 0).toNat < 2 ^ 32 := Nat.lt_trans (xB 0).toBitVec.isLt (by decide)
    have hModLt : (xB 0).toNat % 2 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_setWidth, htn,
        show (1#32 : BitVec 32).toNat = 1 from rfl, show (0xff#32 : BitVec 32).toNat = 255 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt32, Nat.and_one_is_mod, Nat.mod_eq_of_lt hModLt]
    rcases nat_lt2_cases_str (Nat.mod_lt (xB 0).toNat (by decide)) with h | h <;> rw [h] <;> rfl
  -- 15. LBU a1, 911(sp); SLLI a0, 7; XOR a0, a1; SB a0, 911(sp)
  let xb := (xB 0).toNat % 2
  let b31 := UInt8.ofBitVec (((BitVec.ofNat 32 xb <<< 7) ^^^
    (yB 31).toBitVec.zeroExtend 32).setWidth 8)
  let outB : Nat → UInt8 := fun j => if j == 31 then b31 else yB j
  let m15_0 : CryptoMemV2 := ⟨.byte (spF + 880#32) 32 yB, .empty, .empty, .empty, .empty, .empty⟩
  let m15_1 : CryptoMemV2 := ⟨.byte (spF + 880#32) 32 outB, .empty, .empty, .empty, .empty, .empty⟩
  let r15 := mkCryptoRegsV2 st7.mach.data.regs
    [(.sp, .ptr 0 (spF + 880#32) ((-880 : Int64).toBitVec.setWidth 32)),
     (.a0, .val (BitVec.ofNat 32 xb))]
  have hSp880' : (spF + 880#32) + (-880 : Int64).toBitVec.setWidth 32 = spF := by
    rw [BitVec.add_assoc spF, show (880#32 : BitVec 32) + (-880 : Int64).toBitVec.setWidth 32 =
      0#32 from rfl, BitVec.add_zero]
  let fr15 := (CryptoRegionV2.word spCal calWords cW7).asSep ⋆
    (CryptoRegionV2.byte (spF + 1136#32) 32 xB).asSep ⋆ rSl 2416#32 10 xaW ⋆
    rSl 2456#32 10 yaW ⋆ rTail2
  rcases cryptoSymTraceV2_checkpoint env tr_cmp_15 hc15 ⟨0x6001_37c2#32, r15, m15_0⟩ fr15 st7
      (fun cs => (cs.mem, cs.pc, (cs.regs.get .sp).eval, cal12OfSym cs.regs))
      (m15_1, 0x6001_37ce#32, (spF + 880#32) + (-880 : Int64).toBitVec.setWidth 32,
       cal12OfRf st7.mach.data.regs)
      ⟨hPc7, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨by dsimp only; decide, (hSp7.trans hSpTbb).trans hSp880'.symm, rfl⟩
        · exact ⟨by dsimp only; decide, hA0Bit, trivial⟩,
       cryptoMemV2_mk1_matches hV880B hM7w⟩ rfl
    with ⟨⟨_, r15', m15'⟩, st8, hB15, hL15, ⟨hPc8, hAg8, hM8⟩, hCk15⟩
  have hM15e : m15' = m15_1 := congrArg Prod.fst hCk15; subst hM15e
  have hCal8 : cal12OfRf st8.mach.data.regs = c2 :=
    ((cal12_of_agrees hAg8).trans (congrArg (fun x => x.2.2.2) hCk15)).trans
      ((cal12_eq_of_curveCalleeRegs (curveCalleeRegs_of_rvCalleeSaved' hC7)).trans
        (((cal12_of_agrees hAg7a).trans (congrArg (fun x => x.2.2.2.2.2) hCk14)).trans
          hAt6.2.2.2.2.1))
  let fr16 := (CryptoRegionV2.byte (spF + 1136#32) 32 xB).asSep ⋆ rSl 2416#32 10 xaW ⋆
    rSl 2456#32 10 yaW ⋆ rExtA ⋆ rSv ⋆ frame
  have hAt8 : CurveAt env st0 st8 0x6001_37ce#32 spF c2
      ((CryptoRegionV2.word spCal calWords cW7).asSep ⋆
       (CryptoRegionV2.word pOut32 8 (leBytesToWord outInit)).asSep ⋆
       (CryptoRegionV2.word (spF + 880#32) 8 (leBytesToWord outB)).asSep ⋆ fr16) := by
    rcases hAt6.1 with ⟨_, hB6⟩
    refine ⟨⟨_, ((hB6.trans hB14).trans hBbb).trans hB15⟩,
      by rw [hL15, hLbb, hL14, hAt6.2.1],
      hPc8.trans (congrArg pc64 (congrArg (fun x => x.2.1) hCk15)),
      ((hAg8 .sp).1.trans (congrArg (fun x => x.2.2.1) hCk15)).trans hSp880', hCal8, ?_⟩
    have hm := (cryptoMemV2_mk1_unmatch hM8).2
    dsimp only [fr15, fr16, rTail2, rOut] at hm ⊢
    rw [← wordRegionV2_leBytesToWord_eq_byte pOut32 8 outInit,
        ← wordRegionV2_leBytesToWord_eq_byte (spF + 880#32) 8 outB] at hm
    exact sep_mp_str (by ac_rfl) hm
  -- 16. memcpy(pOut32, spF + 880, 32)
  have h880_32 := hSl 880 8 (by decide) (by decide) (leBytesToWord outB)
  rcases stepMemcpyN_zero (cW := cW7) (fr := fr16) (nW := 8)
      (dInit := leBytesToWord outInit) (sW := leBytesToWord outB) tr_cmp_16 hc16
      0x6001_37de#32 (0#32 + c0.s2) (spF + 880#32) c2 (by decide) hCal4
      ⟨hVC.1, hVC.2⟩ hCalNW hOutAl hOutNW h880_32.2.1 h880_32.2.2 (by decide) hAt8 rfl
      (by rw [BitVec.zero_add, hS2]) rfl rfl
    with ⟨st9, cW9, hAt9⟩
  -- 17. 13-reg epilogue + sp += 4192 + ret
  let mEpi : CryptoMemV2 := ⟨.word (spF + 4140#32) 13 svW, .empty, .empty, .empty, .empty, .empty⟩
  let rEpi := mkCryptoRegsV2 st9.mach.data.regs
    [(.sp, .ptr 0 (spF + 4140#32) ((-4140 : Int64).toBitVec.setWidth 32))]
  have hSp4140 : (spF + 4140#32) + (-4140 : Int64).toBitVec.setWidth 32 = spF := by
    rw [BitVec.add_assoc spF, show (4140#32 : BitVec 32) + (-4140 : Int64).toBitVec.setWidth 32 =
      0#32 from rfl, BitVec.add_zero]
  let frEpi := (CryptoRegionV2.word spCal calWords cW9).asSep ⋆
    (CryptoRegionV2.word pOut32 8 (leBytesToWord outB)).asSep ⋆
    (CryptoRegionV2.word (spF + 880#32) 8 (leBytesToWord outB)).asSep ⋆
    (CryptoRegionV2.byte (spF + 1136#32) 32 xB).asSep ⋆ rSl 2416#32 10 xaW ⋆
    rSl 2456#32 10 yaW ⋆ rExtA ⋆ frame
  rcases cryptoSymTraceV2_checkpoint env tr_cmp_epi hcEpi ⟨0x6001_37de#32, rEpi, mEpi⟩ frEpi st9
      (fun cs => (cs.mem, cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .ra).eval,
        cal12OfSym cs.regs))
      (mEpi, 0x6001_3802#32,
       (spF + 4140#32) + ((((-4140 : Int64).toBitVec.setWidth 32 + 2032#32) + 1904#32) + 256#32),
       svW 12, ⟨svW 11, svW 10, svW 9, svW 8, svW 7, svW 6, svW 5, svW 4,
         svW 3, svW 2, svW 1, svW 0⟩)
      ⟨hAt9.2.2.1, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
        exact ⟨by dsimp only; decide, hAt9.2.2.2.1.trans hSp4140.symm, rfl⟩,
       cryptoMemV2_mk1_matches (hSl 4140 13 (by decide) (by decide) svW).1 (by
         have h := hAt9.2.2.2.2.2; dsimp only [fr16, frEpi, rSv, rSl] at h ⊢
         exact sep_mp_str (by ac_rfl) h)⟩ rfl
    with ⟨⟨_, rE1, mE1⟩, st10, hBEpi, hLEpi, ⟨hPc10, hAg10, hM10⟩, hCkEpi⟩
  have hMEe : mE1 = mEpi := congrArg Prod.fst hCkEpi; subst hMEe
  rcases boot0Step_ret env
      (hPc10.trans (congrArg pc64 (congrArg (fun x => x.2.1) hCkEpi)))
      ((hAg10 .ra).1.trans (congrArg (fun x => x.2.2.2.1) hCkEpi)) hRaAl hDecRet
    with ⟨stF, hRet, hLRet, hPcF, hRF, hDF⟩
  rcases glue2 (b := spF + 880#32) (n1 := 8) (n2 := 2)
      (leBytesToWord outB) (fun i => s880 (8 + i)) (by decide) with ⟨s880', hG880⟩
  rcases glue2 (b := spF + 1136#32) (n1 := 8) (n2 := 2)
      (leBytesToWord xB) (fun i => s1136 (8 + i)) (by decide) with ⟨s1136', hG1136⟩
  rcases hAt9.1 with ⟨k9, hB9⟩
  refine ⟨_, stF, cW9, ziW, s880', s1136', xaW, yaW, outB,
    (hB9.trans hBEpi).trans (boot0Steps_one hRet),
    by rw [hLRet, hLEpi, hAt9.2.1], hPcF, ?_, ?_, ?_, ?_⟩
  · rw [hRF, (hAg10 .sp).1.trans (congrArg (fun x => x.2.2.1) hCkEpi)]
    dsimp only [spF]; rw [BitVec.add_assoc, BitVec.add_assoc,
      show (4140#32 : BitVec 32) + ((((-4140 : Int64).toBitVec.setWidth 32 + 2032#32) +
        1904#32) + 256#32) = BitVec.ofNat 32 (4 * 1048) from rfl,
      ← BitVec.ofNat_add, ← Nat.mul_add]
  · rw [hRF]; exact (cal12_of_agrees hAg10).trans (congrArg (fun x => x.2.2.2.2) hCkEpi)
  · have hm := (cryptoMemV2_mk1_unmatch hM10).2
    rw [hDF]; dsimp only [frEpi, rExtA, rSl] at hm
    rw [wordRegionV2_leBytesToWord_eq_byte pOut32 8 outB,
        ← wordRegionV2_leBytesToWord_eq_byte (spF + 1136#32) 8 xB] at hm
    rw [← hG880, ← hG1136,
        show (spF + 880#32) + BitVec.ofNat 32 (4 * 8) = spF + 912#32 by rw [BitVec.add_assoc]; rfl,
        show (spF + 1136#32) + BitVec.ofNat 32 (4 * 8) = spF + 1168#32 by
          rw [BitVec.add_assoc]; rfl]
    exact sep_mp_str (by ac_rfl) hm
  · unfold edPointEncode; dsimp only
    exact compress_bytes_eq_edPointEncode yB xB (feMul R.Y (feInv R.Z)) (feMul R.X (feInv R.Z))
      (hYBVal.trans hYaEq) (feMul_lt R.Y (feInv R.Z)) (hXBVal.trans hXaEq)

/-- **100% ZERO-ASSUMPTION Machine-Code Proof of `verify_raw` Point Conversion, Compression, and
Epilogue (`0x6001_3688..0x6001_3802`) Directly on `bao1x-boot0.img`:**
For ANY projective point `Q` (`qxW, qyW, qzW < 2 ^ 27`), executes `ProjectivePoint::as_extended`,
`EdwardsPoint::compress` (`pow22501` + `pow2k(5)` + `mul` + `to_bytes` + `subtle::black_box` +
sign-bit XOR), `memcpy(pOut32, 32)`, restores all 13 saved registers `(ra, s0..s11)` and
`sp += 4192`, returns cleanly to `ra` with ZERO MMIO events, and writes the exact 32-byte RFC 8032
canonical encoding `edPointEncode (projAsExt Q)` to `pOut32` (`s2`). -/
theorem bao1xBoot0_verify_raw_compress_epilogue_correct (env : MmioEnv 32)
    (calWords : Nat) (hCal : 428 ≤ calWords)
    (st : MmioState 32) (frame : Mem 32 → Prop) (spCal pOut32 : BitVec 32)
    (calW s624 s880 s1136 s2416 s2456 qxW qyW qzW s3816 exW eyW ezW etW svW : Nat → BitVec 32)
    (outInit : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_VERIFY_RAW_COMPRESS)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * calWords))
    (hS2 : st.mach.data.regs.get .s2 = pOut32)
    (hS3 : st.mach.data.regs.get .s3 = (spCal + BitVec.ofNat 32 (4 * calWords)) + 3736#32)
    (hS4 : st.mach.data.regs.get .s4 = (spCal + BitVec.ofNat 32 (4 * calWords)) + 3776#32)
    (hRaAl : (svW 12).toNat % 2 = 0)
    (hVC : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hSpFAl : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat % 4 = 0)
    (hSpFNW : (spCal + BitVec.ofNat 32 (4 * calWords)).toNat + 4192 < 2 ^ 32)
    (hOutAl : pOut32.toNat % 4 = 0) (hOutNW : pOut32.toNat + 32 < 2 ^ 32)
    (hBQx : Fe2625Bnd (2 ^ 27) qxW) (hBQy : Fe2625Bnd (2 ^ 27) qyW)
    (hBQz : Fe2625Bnd (2 ^ 27) qzW)
    (hMem : let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      st.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW).asSep ⋆
        (CryptoRegionV2.word (spF + 624#32) 10 s624).asSep ⋆
        (CryptoRegionV2.word (spF + 880#32) 10 s880).asSep ⋆
        (CryptoRegionV2.word (spF + 1136#32) 10 s1136).asSep ⋆
        (CryptoRegionV2.word (spF + 2416#32) 10 s2416).asSep ⋆
        (CryptoRegionV2.word (spF + 2456#32) 10 s2456).asSep ⋆
        ProjPointRegion (spF + 3696#32) qxW qyW qzW ⋆
        (CryptoRegionV2.word (spF + 3816#32) 20 s3816).asSep ⋆
        ExtPointRegion (spF + 3976#32) exW eyW ezW etW ⋆
        (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
        (CryptoRegionV2.byte pOut32 32 outInit).asSep ⋆ frame) :
    let spF := spCal + BitVec.ofNat 32 (4 * calWords)
    let Q : ExtPoint := ⟨feVal qxW, feVal qyW, feVal qzW, 0⟩
    ∃ (k : Nat) (stF : MmioState 32)
      (cW' s624' s880' s1136' s2416' s2456' s3816' rxW ryW rzW rtW : Nat → BitVec 32)
      (outB : Nat → UInt8),
      Boot0Steps env k st stF ∧ stF.mmioLog = st.mmioLog ∧ stF.mach.pc = pc64 (svW 12) ∧
      stF.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 1048)) ∧
      cal12OfRf stF.mach.data.regs =
        ⟨svW 11, svW 10, svW 9, svW 8, svW 7, svW 6, svW 5, svW 4,
         svW 3, svW 2, svW 1, svW 0⟩ ∧
      (stF.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords cW').asSep ⋆
        (CryptoRegionV2.word (spF + 624#32) 10 s624').asSep ⋆
        (CryptoRegionV2.word (spF + 880#32) 10 s880').asSep ⋆
        (CryptoRegionV2.word (spF + 1136#32) 10 s1136').asSep ⋆
        (CryptoRegionV2.word (spF + 2416#32) 10 s2416').asSep ⋆
        (CryptoRegionV2.word (spF + 2456#32) 10 s2456').asSep ⋆
        ProjPointRegion (spF + 3696#32) qxW qyW qzW ⋆
        (CryptoRegionV2.word (spF + 3816#32) 20 s3816').asSep ⋆
        ExtPointRegion (spF + 3976#32) rxW ryW rzW rtW ⋆
        (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
        (CryptoRegionV2.byte pOut32 32 outB).asSep ⋆ frame) ∧
      (List.range 32).map outB = edPointEncode (projAsExt Q) ∧
      (projAsExt Q).Equiv Q := by
  intro spF Q
  let c0 := cal12OfRf st.mach.data.regs
  let fr1 := (CryptoRegionV2.word (spF + 4140#32) 13 svW).asSep ⋆
    (CryptoRegionV2.byte pOut32 32 outInit).asSep ⋆ frame
  have hAt0 : CurveAt env st st PC_VERIFY_RAW_COMPRESS spF c0
      ((CryptoRegionV2.word spCal calWords calW).asSep ⋆
       (CryptoRegionV2.word (spF + 624#32) 10 s624).asSep ⋆
       (CryptoRegionV2.word (spF + 880#32) 10 s880).asSep ⋆
       (CryptoRegionV2.word (spF + 1136#32) 10 s1136).asSep ⋆
       (CryptoRegionV2.word (spF + 2416#32) 10 s2416).asSep ⋆
       (CryptoRegionV2.word (spF + 2456#32) 10 s2456).asSep ⋆
       ProjPointRegion (spF + 3696#32) qxW qyW qzW ⋆
       (CryptoRegionV2.word (spF + 3816#32) 20 s3816).asSep ⋆
       ExtPointRegion (spF + 3976#32) exW eyW ezW etW ⋆ fr1) :=
    ⟨⟨0, .refl (cfg := bao1xCfg) st⟩, rfl, hPc, hSp, rfl,
      by dsimp only at hMem; dsimp only [spF, fr1]; exact sep_mp_str (by ac_rfl) hMem⟩
  rcases compress_part1 env calWords hCal st fr1 spCal c0 hS3 hS4
      calW s624 s880 s1136 s2416 s2456 qxW qyW qzW s3816 exW eyW ezW etW
      hVC hCalNW hSpFAl hSpFNW hBQx hBQy hBQz hAt0
    with ⟨st1, cW1, s880a, s1136a, s2416a, s2456a, s3816', rxW, ryW, rzW, rtW,
      hAt1, hRxM, hRyM, _, _, hBRx, hBRy, hP5R, hT3R, hBP5, hBT3⟩
  let fr2 := ProjPointRegion (spF + 3696#32) qxW qyW qzW ⋆
    (CryptoRegionV2.word (spF + 3816#32) 20 s3816').asSep ⋆ frame
  rcases compress_part2_epilogue env calWords (Nat.le_trans (by decide) hCal)
      st st1 fr2 spCal pOut32 c0 hS2 (projAsExt Q)
      cW1 s624 s880a s1136a s2416a s2456a rxW ryW rzW rtW svW outInit
      ⟨hVC.1, hVC.2⟩ hCalNW hSpFAl hSpFNW hOutAl hOutNW hRaAl
      (hRxM.trans (feMul_mod_p _ _).symm) (hRyM.trans (feMul_mod_p _ _).symm)
      hBRx hBRy hP5R hT3R hBP5 hBT3
      (hAt1.reframe (by dsimp only [spF, fr1, fr2]; ac_rfl))
    with ⟨k, stF, cW', s624', s880', s1136', s2416', s2456', outB,
      hBF, hLF, hPcF, hSpF, hCalF, hMemF, hEnc⟩
  exact ⟨k, stF, cW', s624', s880', s1136', s2416', s2456', s3816', rxW, ryW, rzW, rtW, outB,
    hBF, hLF, hPcF, hSpF, hCalF,
    by dsimp only [spF, fr2] at hMemF ⊢; exact sep_mp_str (by ac_rfl) hMemF,
    hEnc, projAsExt_equiv Q⟩

end

/-! ## 5. Axiom Purity Guards (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_verify_raw_compress_epilogue_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_verify_raw_compress_epilogue_correct

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.naf5_dispatch_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms naf5_dispatch_spec

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
