/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core0Ct
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core1Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core2Ct
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core3Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.EdwardsMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.SafeGcdMath

/-!
# 4-Core Lockstep Functional Model & End-to-End Math Correctness (`Ed25519_4Bio.MathModel`)

Constructs the exact deterministic peer-stream witnesses `(c0In, c1In, c2W, c3W)` for all 4
cores of `ed25519_4bio` from ANY 8-word scalar `rWords : List (BitVec 32)` (`r < 2^256`) and
proves unconditionally (`<= std3`, zero Kraken, zero external SafeGCD hypotheses):
1. `ed4BuildWitnesses_valid`: all 4 per-core witness invariants (`.Valid`) hold.
2. `ed4BuildWitnesses_encR_eq_spec`: the exact 8 words pushed by Core 2 to host `FIFO2` equal
   `VexPerspective.edScalarmultBaseSpecWords rWords` (RFC 8032 `[r]B`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
  (edScalarmultBaseSpecWords)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
  (edPointAdd_valid edPointDouble_valid edPointNeg_valid extPointEquiv_refl extPointEquiv_symm
   extPointEquiv_trans extPointEquiv_iff_aff edPointAdd_congr edPointNeg_congr aff_edPointDouble
   edZMul edZMul_valid)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
  (edCombInit_valid_equiv edZMul_add_pub edZMul_neg_pub edZMul_double_pub iabs)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (p25519Words limbs32Val_p25519Words limbs32Val_lt_pow bv32_add_carry_eq)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val divstep2Iter safeGcdSteps590)

@[expose] public section

/-! ## 1. Pure 4-Core Lockstep Functional Execution Model -/

/-- Extended projective point represented as four 8-limb `BitVec 32` arrays across Cores 0..3. -/
structure Ed4PointWords where
  X : List (BitVec 32)
  Y : List (BitVec 32)
  Z : List (BitVec 32)
  T : List (BitVec 32)

/-- All four coordinate limb lists have length 8. -/
def Ed4PointWords.Valid (P : Ed4PointWords) : Prop :=
  P.X.length = 8 ∧ P.Y.length = 8 ∧ P.Z.length = 8 ∧ P.T.length = 8

/-- Reduce the four 8-limb coordinate arrays mod `p25519` into an `ExtPoint`. -/
def Ed4PointWords.toExtPoint (P : Ed4PointWords) : ExtPoint :=
  ⟨limbs32Val P.X % p25519, limbs32Val P.Y % p25519,
   limbs32Val P.Z % p25519, limbs32Val P.T % p25519⟩

/-- Decoded comb table index `idx : Fin 32` for half `h`, column `j` from `bs`. -/
noncomputable def ed4CombIdx (bs : List (BitVec 32)) (h : Fin 2) (j : Nat) : Fin 32 :=
  let dec := combDecodeCmd 6 (combExtractBits 6 22 (limbs32Val bs) h.val j)
  ⟨dec.2, by dsimp only [dec, combDecodeCmd]; split <;> omega⟩

/-- One 4-core projective-negation `pt_dbl` step + peer streams `(A, B, Gneg, H', F', Eneg)`. -/
noncomputable def ed4StepDbl (P : Ed4PointWords) :
    Ed4PointWords × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) ×
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32) :=
  let A := reduce512_8 (win4Mul16 P.X P.X)
  let B := reduce512_8 (win4Mul16 P.Y P.Y)
  let Z2 := reduce512_8 (win4Mul16 P.Z P.Z)
  let C := pfDbl8 Z2
  let XY := pfAdd8 P.X P.Y
  let S := reduce512_8 (win4Mul16 XY XY)
  let H' := pfAdd8 B A
  let Gneg := pfSub8 B A
  let F' := pfSub8 C Gneg
  let Eneg := pfSub8 S H'
  let X' := reduce512_8 (win4Mul16 Eneg F')
  let Y' := reduce512_8 (win4Mul16 Gneg H')
  let Z' := reduce512_8 (win4Mul16 F' Gneg)
  let T' := reduce512_8 (win4Mul16 Eneg H')
  (⟨X', Y', Z', T'⟩, A, B, Gneg, H', F', Eneg)

/-- One 4-core `madd(h, idx, neg)` step + peer streams `(c0m, c1m, cVal, eOut, hOut)`. -/
noncomputable def ed4StepMadd (h : Fin 2) (idx : Fin 32) (neg : Bool) (P : Ed4PointWords) :
    Ed4PointWords × C0MaddIn × C1MaddIn × List (BitVec 32) ×
    List (BitVec 32) × List (BitVec 32) :=
  let U0 := if neg then pfAdd8 P.X P.Y else pfSub8 P.Y P.X
  let U1 := if neg then pfSub8 P.X P.Y else pfAdd8 P.Y P.X
  let M0 := reduce512_8 (win4Mul16 U0 (coreTblWords 0 h idx))
  let M1 := reduce512_8 (win4Mul16 U1 (coreTblWords 1 h idx))
  let E := if neg then pfAdd8 M0 M1 else pfSub8 M1 M0
  let H := if neg then pfSub8 M0 M1 else pfAdd8 M1 M0
  let C := reduce512_8 (win4Mul16 P.T (coreTblWords 3 h idx))
  let D := pfDbl8 P.Z
  let Feff := if neg then pfAdd8 D C else pfSub8 D C
  let Geff := if neg then pfSub8 D C else pfAdd8 D C
  let X' := reduce512_8 (win4Mul16 Feff E)
  let Y' := reduce512_8 (win4Mul16 Geff H)
  let Z' := reduce512_8 (win4Mul16 Feff Geff)
  let T' := reduce512_8 (win4Mul16 H E)
  let c0m : C0MaddIn := ⟨idx, neg, P.Y, M1, Feff⟩
  let c1m : C1MaddIn := ⟨idx, neg, P.X, M0, Geff⟩
  (⟨X', Y', Z', T'⟩, c0m, c1m, C, E, H)

/-- One full Phase-3 comb round (`pt_dbl + madd_hi + madd_lo`) at column `j`. -/
noncomputable def ed4StepCombRound (bs : List (BitVec 32)) (j : Nat) (P : Ed4PointWords) :
    Ed4PointWords × C0CombRoundIn × C1CombRoundIn × Core2CombRound × Core3CombRound :=
  let (Pdbl, A, B, Gneg, H', F', Eneg) := ed4StepDbl P
  let idxHi := ed4CombIdx bs 1 j
  let negHi := c2CmdNeg bs 1 j
  let (Phi, c0Hi, c1Hi, cHi, eHi, hHi) := ed4StepMadd 1 idxHi negHi Pdbl
  let idxLo := ed4CombIdx bs 0 j
  let negLo := c2CmdNeg bs 0 j
  let (Plo, c0Lo, c1Lo, cLo, _, _) := ed4StepMadd 0 idxLo negLo Phi
  let r0 : C0CombRoundIn := ⟨B, F', Eneg, c0Hi, c0Lo⟩
  let r1 : C1CombRoundIn := ⟨A, Gneg, c1Hi, c1Lo⟩
  let r2 : Core2CombRound := ⟨Gneg, cHi, cLo⟩
  let r3 : Core3CombRound := ⟨P.X, P.Y, H', idxHi, negHi, eHi, hHi, idxLo, negLo⟩
  (Plo, r0, r1, r2, r3)

/-- Iterated Phase-3 comb loop (`count` rounds from `j = count - 1` down to `0`). -/
noncomputable def ed4CombLoop (bs : List (BitVec 32)) :
    Nat → Ed4PointWords →
    Ed4PointWords × List C0CombRoundIn × List C1CombRoundIn ×
    List Core2CombRound × List Core3CombRound
  | 0, P => (P, [], [], [], [])
  | k + 1, P =>
    let (P1, r0, r1, r2, r3) := ed4StepCombRound bs k P
    let (Pf, l0, l1, l2, l3) := ed4CombLoop bs k P1
    (Pf, r0 :: l0, r1 :: l1, r2 :: l2, r3 :: l3)

/-- Exact SafeGCD active limb count `n = min(rem / 2 + 2, 8)`. -/
def ed4SgN (rem : Nat) : Nat := min (rem / 2 + 2) 8

/-- Iterated Phase-4 SafeGCD 19 full rounds (`rem = 19` down to `1`). -/
noncomputable def ed4SgLoop :
    Nat → BitVec 32 → BitVec 32 → BitVec 32 →
    List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
    (BitVec 32 × BitVec 32 × BitVec 32 ×
     List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)) ×
    List C0SgRoundIn × List C1SgRoundIn × List (BitVec 32 × BitVec 32) × List Core3SgRound
  | 0, m, f0, g0, f, g, d, e => ((m, f0, g0, f, g, d, e), [], [], [], [])
  | k + 1, m, f0, g0, f, g, d, e =>
    let (m', _, _, u, v, q, r) := c2SwarRoundMat false m f0 g0
    let n := ed4SgN (k + 1)
    let f0' := sgLimb0 u v (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32)
    let g0' := sgLimb0 q r (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32)
    let f' := sgUpdateFg u v (f.take (n + 1)) (g.take (n + 1)) ++ f.drop (n + 1)
    let g' := sgUpdateFg q r (f.take (n + 1)) (g.take (n + 1)) ++ g.drop (n + 1)
    let d' := sgUpdateDeBv u v d e
    let e' := sgUpdateDeBv q r d e
    let (stF, s0, s1, s2, s3) := ed4SgLoop k m' f0' g0' f' g' d' e'
    (stF, ⟨u, v, e'⟩ :: s0, ⟨q, r, d'⟩ :: s1, (f0', g0') :: s2, ⟨u, v, q, r⟩ :: s3)

/-- Complete bundled 4-core witnesses + final encoded point `encR` for scalar `rWords`. -/
structure Ed4WitnessBundle where
  c0   : C0RunInputs
  c1   : C1RunInputs
  c2   : Core2Witness
  c3   : Core3Witness
  encR : List (BitVec 32)

/-- Build all 4 synchronized core witnesses and final `FIFO2` output `encR` from `rWords`. -/
noncomputable def ed4BuildWitnesses (rWords : List (BitVec 32)) : Ed4WitnessBundle :=
  let bs := c2BuildCombWords rWords
  let idx21 := ed4CombIdx bs 1 21
  let ymx21 := coreTblWords 0 1 idx21
  let ypx21 := coreTblWords 1 1 idx21
  let e21 := pfSub8 ypx21 ymx21
  let h21 := pfAdd8 ypx21 ymx21
  let xInit := reduce512_8 (win4Mul16 c0TwoWords e21)
  let yInit := reduce512_8 (win4Mul16 c1TwoWords h21)
  let zInit : List (BitVec 32) := [4#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]
  let tInit := reduce512_8 (win4Mul16 e21 h21)
  let pInit : Ed4PointWords := ⟨xInit, yInit, zInit, tInit⟩
  let idxLo21 := ed4CombIdx bs 0 21
  let negLo21 := c2CmdNeg bs 0 21
  let (p21, c0Lo21, c1Lo21, cLo21, _, _) := ed4StepMadd 0 idxLo21 negLo21 pInit
  let (pEnd, cr0, cr1, cr2, cr3) := ed4CombLoop bs 21 p21
  let zf := c2FoldZ pEnd.Z
  let f0Init : List (BitVec 32) := p25519Words ++ [0#32]
  let g0Init : List (BitVec 32) := zf ++ [0#32]
  let e0 := c2ConstInv2Words
  let ((m19, f019, g019, f19, g19, d19, e19), sg0, sg1, sg2, sg3) :=
    ed4SgLoop 19 0xffffffff#32 0xffffffed#32 (zf.getD 0 0#32) f0Init g0Init c0ZeroWords e0
  let (_, _, _, u20, v20, _, _) := c2SwarRoundMat true m19 f019 g019
  let d20 := sgUpdateDeBv u20 v20 d19 e19
  let fSign := (sgUpdateFg u20 v20 (f19.take 3) (g19.take 3)).getLastD 0#32
  let dFrz := feFreeze8 d20
  let pSubD := pfSub8 p25519Words dFrz
  let zInv := cswap8 (fSign.sshiftRight 31) dFrz pSubD
  let xRaw := reduce512_8 (win4Mul16 pEnd.X zInv)
  let yRaw := reduce512_8 (win4Mul16 pEnd.Y zInv)
  let xFrz := feFreeze8 xRaw
  let yFrz := feFreeze8 yRaw
  let encR := yFrz.take 7 ++ [yFrz.getD 7 0#32 ||| (xFrz.getD 0 0#32 <<< 31)]
  { c0 := ⟨rWords, idx21, ypx21, c0Lo21, cr0, e0, sg0 ++ [⟨u20, v20, c0ZeroWords⟩], zInv⟩
    c1 := ⟨idx21, ymx21, c1Lo21, cr1, e0, sg1, zInv⟩
    c2 := ⟨rWords, cLo21, cr2, sg2, fSign, d20, xRaw, yRaw⟩
    c3 := ⟨e21, h21, idxLo21, negLo21, cr3, zf, sg3, u20, v20⟩
    encR := encR }

end

/-! ## 2. Phase 1: `c2BuildCombWords` Exactness (`combBits 264 (oddAdjustL r)`) -/

private theorem edPointDouble_congr' {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid)
    (h : P.Equiv Q) : (edPointDouble P).Equiv (edPointDouble Q) := by
  rw [extPointEquiv_iff_aff (edPointDouble_valid hP) (edPointDouble_valid hQ),
    aff_edPointDouble hP, aff_edPointDouble hQ, (extPointEquiv_iff_aff hP hQ).mp h]

private theorem bv32_or_shl31_toNat (lo hi : BitVec 32) (hlo : lo.toNat < 2 ^ 31) :
    (lo ||| (hi <<< 31)).toNat = lo.toNat + (hi.toNat % 2) * 2 ^ 31 := by
  have hshl : (hi <<< 31).toNat = (hi.toNat % 2) * 2 ^ 31 := by
    have hhi := hi.isLt; rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  by_cases hb : hi.toNat % 2 = 0
  · have hz : hi <<< 31 = 0#32 := by apply BitVec.eq_of_toNat_eq; rw [hshl, hb]; simp
    rw [hz, BitVec.or_zero, hb]; omega
  · have hb1 : hi.toNat % 2 = 1 := by omega
    have hbit : hi <<< 31 = 0x80000000#32 := by
      apply BitVec.eq_of_toNat_eq; rw [hshl, hb1]; decide
    have hsum : lo ||| 0x80000000#32 = lo + 0x80000000#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, BitVec.toNat_add,
        show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 by decide]
      rw [Nat.mod_eq_of_lt (by omega)]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or, Nat.testBit_two_pow]
      by_cases h31 : i = 31
      · subst h31
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, decide_true, Bool.or_true]
        have : (lo.toNat + 2 ^ 31) / 2 ^ 31 = 1 := by omega
        rw [this]; rfl
      · have hne : decide (31 = i) = false := decide_eq_false (Ne.symm h31)
        simp only [hne, Bool.or_false]
        by_cases hlt : i < 31
        · rcases Nat.pow_dvd_pow 2 (by omega : i + 1 ≤ 31) with ⟨c, hc⟩
          have hd : 2 ^ 31 = (2 * c) * 2 ^ i := by rw [hc, Nat.pow_succ]; grind
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hd,
            Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega : 0 < 2)), Nat.one_and_eq_mod_two,
            Nat.add_mul_mod_self_left]
        · have hge : 32 ≤ i := by omega
          have h1 : lo.toNat < 2 ^ i := Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by omega) (by
            omega))
          have h2 : lo.toNat + 2 ^ 31 < 2 ^ i :=
            Nat.lt_of_lt_of_le (by omega : lo.toNat + 2 ^ 31 < 2 ^ 32)
              (Nat.pow_le_pow_right (by omega) hge)
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h1,
            Nat.div_eq_of_lt h2]
    rw [hbit, hsum, BitVec.toNat_add, show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 by decide,
      hb1]
    omega

private theorem c2OddAddLoop_exact (mask : BitVec 32)
    (hm : mask = 0#32 ∨ mask = 0xffffffff#32) :
    ∀ (rs ls : List (BitVec 32)) (cin : BitVec 32),
      rs.length = ls.length → cin.toNat ≤ 1 →
      let (kw, carry) := c2OddAddLoop mask rs ls cin
      kw.length = rs.length ∧ carry.toNat ≤ 1 ∧
      limbs32Val kw + 2 ^ (32 * rs.length) * carry.toNat =
        limbs32Val rs + (if mask = 0#32 then 0 else limbs32Val ls) + cin.toNat
  | [], [], cin, _, hcin => by
    simp [c2OddAddLoop, limbs32Val, hcin]
  | r :: rs, l :: ls, cin, hlen, hcin => by
    have htl : rs.length = ls.length := by simpa using hlen
    have hlm : (l &&& mask).toNat = if mask = 0#32 then 0 else l.toNat := by
      rcases hm with rfl | rfl
      · simp
      · rw [ite_eq_right (by decide),
          show (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 from by decide,
          BitVec.and_allOnes]
    have hs1 := bv32_add_carry_eq r (l &&& mask)
    have hs2 := bv32_add_carry_eq (r + (l &&& mask)) cin
    have hc1v : (if (r + (l &&& mask)).ult (l &&& mask) then (1#32 : BitVec 32) else 0#32).toNat =
        if (r + (l &&& mask)).ult (l &&& mask) then 1 else 0 := by split <;> rfl
    have hc2v : (if (r + (l &&& mask) + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
        if (r + (l &&& mask) + cin).ult cin then 1 else 0 := by split <;> rfl
    have hcin' : ((if (r + (l &&& mask)).ult (l &&& mask) then (1#32 : BitVec 32) else 0#32) +
        (if (r + (l &&& mask) + cin).ult cin then (1#32 : BitVec 32) else 0#32)).toNat ≤ 1 := by
      have hr := r.isLt; have hlmLt := (l &&& mask).isLt
      simp only [BitVec.toNat_add, hc1v, hc2v]
      cases h1 : (r + (l &&& mask)).ult (l &&& mask) <;>
        cases h2 : (r + (l &&& mask) + cin).ult cin <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2 ⊢ <;> omega
    have hsum1 : (r + (l &&& mask) + cin).toNat +
        2 ^ 32 * ((if (r + (l &&& mask)).ult (l &&& mask) then (1#32 : BitVec 32) else 0#32) +
          (if (r + (l &&& mask) + cin).ult cin then (1#32 : BitVec 32) else 0#32)).toNat =
        r.toNat + (if mask = 0#32 then 0 else l.toNat) + cin.toNat := by
      have hr := r.isLt; have hlmLt := (l &&& mask).isLt
      rw [← hlm]
      simp only [BitVec.toNat_add, hc1v, hc2v]
      cases h1 : (r + (l &&& mask)).ult (l &&& mask) <;>
        cases h2 : (r + (l &&& mask) + cin).ult cin <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2 ⊢ <;> omega
    have ih := c2OddAddLoop_exact mask hm rs ls _ htl hcin'
    simp only [c2OddAddLoop]
    rcases hrec : c2OddAddLoop mask rs ls _ with ⟨kw, carry⟩
    rw [hrec] at ih
    rcases ih with ⟨hkwL, hcarLe, hval⟩
    refine ⟨by simp [hkwL], hcarLe, ?_⟩
    simp only [limbs32Val, List.length_cons]
    have hpow : 2 ^ (32 * (rs.length + 1)) = 2 ^ 32 * 2 ^ (32 * rs.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hpow, Nat.mul_assoc]
    rcases hm with rfl | rfl <;>
      simp only [↓reduceIte,
        show (0xffffffff#32 : BitVec 32) ≠ 0#32 from by decide] at hsum1 hval ⊢ <;>
      omega
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen

private theorem bv32_shr1_or_shl31 (a b : BitVec 32) :
    ((a.ushiftRight 1) ||| (b <<< 31)).toNat = a.toNat / 2 + (b.toNat % 2) * 2 ^ 31 := by
  have ha : (a.ushiftRight 1).toNat = a.toNat / 2 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlt := a.isLt
  rw [bv32_or_shl31_toNat (a.ushiftRight 1) b (by omega), ha]

private theorem c2BuildCombWords_eq (xs : List (BitVec 32)) (mx : BitVec 32)
    (k0 k1 k2 k3 k4 k5 k6 k7 carry : BitVec 32)
    (hmx : mx = (xs.getD 0 0#32 &&& 1#32) + 0xffffffff#32)
    (hl : c2OddAddLoop mx xs c2ConstLWords 0#32 = ([k0, k1, k2, k3, k4, k5, k6, k7], carry)) :
    c2BuildCombWords xs =
      [(k0.ushiftRight 1) ||| (k1 <<< 31), (k1.ushiftRight 1) ||| (k2 <<< 31),
       (k2.ushiftRight 1) ||| (k3 <<< 31), (k3.ushiftRight 1) ||| (k4 <<< 31),
       (k4.ushiftRight 1) ||| (k5 <<< 31), (k5.ushiftRight 1) ||| (k6 <<< 31),
       (k6.ushiftRight 1) ||| (k7 <<< 31), (k7.ushiftRight 1) ||| (carry <<< 31),
       128#32] := by
  unfold c2BuildCombWords
  dsimp only
  rw [← hmx, hl]

public theorem c2BuildCombWords_exact (rWords : List (BitVec 32)) (hr : rWords.length = 8) :
    (c2BuildCombWords rWords).length = 9 ∧
    limbs32Val (c2BuildCombWords rWords) = combBits 264 (oddAdjustL (limbs32Val rWords)) := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, rfl⟩ := c2ListEq8 hr
  let rWs := [r0, r1, r2, r3, r4, r5, r6, r7]
  have hrOdd : limbs32Val rWs % 2 = r0.toNat % 2 := by
    simp only [rWs, limbs32Val]; omega
  have hmask : ((rWs.getD 0 0#32 &&& 1#32) + 0xffffffff#32) =
      if r0.toNat % 2 = 1 then 0#32 else 0xffffffff#32 := by
    have h0 : rWs.getD 0 0#32 = r0 := rfl
    rw [h0]
    have hand : (r0 &&& 1#32).toNat = r0.toNat % 2 := by
      simp [BitVec.toNat_and, Nat.and_one_is_mod]
    by_cases ho : r0.toNat % 2 = 1
    · rw [ite_eq_left ho]
      have h1 : r0 &&& 1#32 = 1#32 := by apply BitVec.eq_of_toNat_eq; rw [hand, ho]; rfl
      rw [h1]; decide
    · rw [ite_eq_right ho]
      have h0' : r0 &&& 1#32 = 0#32 := by
        apply BitVec.eq_of_toNat_eq; rw [hand, show r0.toNat % 2 = 0 by omega]; rfl
      rw [h0', BitVec.zero_add]
  obtain ⟨m, hm⟩ : ∃ x : BitVec 32, x = (rWs.getD 0 0#32 &&& 1#32) + 0xffffffff#32 := ⟨_, rfl⟩
  have hmCases : m = 0#32 ∨ m = 0xffffffff#32 := by
    rw [hm, hmask]; by_cases ho : r0.toNat % 2 = 1
    · exact .inl (ite_eq_left ho)
    · exact .inr (ite_eq_right ho)
  have hodd := c2OddAddLoop_exact m hmCases rWs c2ConstLWords 0#32
    (by simp [rWs, c2ConstLWords_len]) (by decide)
  rcases hloop : c2OddAddLoop m rWs c2ConstLWords 0#32 with ⟨kw, carry⟩
  rw [hloop] at hodd
  rcases hodd with ⟨hkwL, hcarLe, hval⟩
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, rfl⟩ := c2ListEq8 hkwL
  have hBuild := c2BuildCombWords_eq rWs m k0 k1 k2 k3 k4 k5 k6 k7 carry hm hloop
  change (c2BuildCombWords rWs).length = 9 ∧
    limbs32Val (c2BuildCombWords rWs) = combBits 264 (oddAdjustL (limbs32Val rWs))
  rw [hBuild]
  refine ⟨rfl, ?_⟩
  have hoddEq : limbs32Val [k0, k1, k2, k3, k4, k5, k6, k7] + 2 ^ 256 * carry.toNat =
      oddAdjustL (limbs32Val rWs) := by
    simp only [rWs, List.length_cons, List.length_nil, show (0#32 : BitVec 32).toNat = 0 from rfl,
      Nat.add_zero] at hval
    rw [hm, hmask] at hval
    unfold oddAdjustL
    rw [hrOdd]
    by_cases ho : r0.toNat % 2 = 1
    · rw [ite_eq_left ho] at hval ⊢; rw [ite_eq_left rfl, Nat.add_zero] at hval; exact hval
    · rw [ite_eq_right ho] at hval ⊢
      rw [ite_eq_right (by decide : (0xffffffff#32 : BitVec 32) ≠ 0#32), c2ConstLWords_val] at hval
      exact hval
  have hcarMod : carry.toNat % 2 = carry.toNat := Nat.mod_eq_of_lt (by omega)
  have hstep : ∀ (a b : BitVec 32) (rest : Nat),
      2 * (((a.ushiftRight 1 ||| b <<< 31).toNat + 2 ^ 32 * rest)) + a.toNat % 2 =
        a.toNat + 2 ^ 32 * (2 * rest + b.toNat % 2) := fun a b rest => by
    rw [bv32_shr1_or_shl31]; omega
  let lo8 : List (BitVec 32) :=
    [(k0.ushiftRight 1) ||| (k1 <<< 31), (k1.ushiftRight 1) ||| (k2 <<< 31),
     (k2.ushiftRight 1) ||| (k3 <<< 31), (k3.ushiftRight 1) ||| (k4 <<< 31),
     (k4.ushiftRight 1) ||| (k5 <<< 31), (k5.ushiftRight 1) ||| (k6 <<< 31),
     (k6.ushiftRight 1) ||| (k7 <<< 31), (k7.ushiftRight 1) ||| (carry <<< 31)]
  have h2mul : 2 * limbs32Val lo8 + k0.toNat % 2 =
      limbs32Val [k0, k1, k2, k3, k4, k5, k6, k7] + 2 ^ 256 * carry.toNat := by
    dsimp only [lo8, limbs32Val]
    rw [hstep k0 k1, hstep k1 k2, hstep k2 k3, hstep k3 k4,
      hstep k4 k5, hstep k5 k6, hstep k6 k7, hstep k7 carry, hcarMod]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_add, ← Nat.mul_assoc]
    have hp : 2 ^ 32 * 2 ^ 32 * 2 ^ 32 * 2 ^ 32 * 2 ^ 32 * 2 ^ 32 * 2 ^ 32 * 2 ^ 32 = 2 ^ 256 := by
      decide
    rw [hp]
    simp only [Nat.add_zero, Nat.add_assoc]
  rw [hoddEq] at h2mul
  have hdiv : oddAdjustL (limbs32Val rWs) / 2 = limbs32Val lo8 := by
    have hlt2 : k0.toNat % 2 < 2 := Nat.mod_lt _ (by omega)
    have h2 : ∀ v : Nat, (2 * v + k0.toNat % 2) / 2 = v := fun v => by omega
    rw [← h2mul]
    exact h2 (limbs32Val lo8)
  have hApp : limbs32Val (lo8 ++ [128#32]) = limbs32Val lo8 + 2 ^ 263 := by
    have hloLen : lo8.length = 8 := rfl
    rw [X25519_1Bio.limbs32Val_append, hloLen]
    have h128 : limbs32Val [128#32] = 128 := by simp [limbs32Val]
    rw [h128, show 2 ^ (32 * 8) * 128 = 2 ^ 263 by decide]
  have hListEq :
      [(k0.ushiftRight 1) ||| (k1 <<< 31), (k1.ushiftRight 1) ||| (k2 <<< 31),
       (k2.ushiftRight 1) ||| (k3 <<< 31), (k3.ushiftRight 1) ||| (k4 <<< 31),
       (k4.ushiftRight 1) ||| (k5 <<< 31), (k5.ushiftRight 1) ||| (k6 <<< 31),
       (k6.ushiftRight 1) ||| (k7 <<< 31), (k7.ushiftRight 1) ||| (carry <<< 31),
       128#32] = lo8 ++ [128#32] := rfl
  rw [hListEq, hApp, ← hdiv, combBits]

/-! ## 3. Length Preservation, `c2FoldZ` Bound & Phase 2–3 Edwards Correctness -/

private theorem reduce512_8_top_lt {t : List (BitVec 32)} (ht : t.length = 16) :
    ((reduce512_8 t).getD 7 0#32).toNat < 2 ^ 31 + 40 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, ht1⟩ :=
    c2ListEq8 (show (t.take 8).length = 8 by simp [ht])
  obtain ⟨t8, t9, t10, t11, t12, t13, t14, t15, ht2⟩ :=
    c2ListEq8 (show (t.drop 8).length = 8 by simp [ht])
  have htEq : t = [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15] := by
    rw [← List.take_append_drop 8 t, ht1, ht2]; rfl
  subst htEq
  unfold reduce512_8
  dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  have ha2 : (((t7 + t15 * 38#32) <<< 1).ushiftRight 1).toNat < 2 ^ 31 := by
    have h1 : ((t7 + t15 * 38#32) <<< 1).toNat = ((t7 + t15 * 38#32).toNat * 2) % 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h2 : (((t7 + t15 * 38#32) <<< 1).ushiftRight 1).toNat =
        ((t7 + t15 * 38#32) <<< 1).toNat / 2 := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [h2, h1]; omega
  have hk7 : ∀ lo hi cin : BitVec 32, (red512Step lo hi cin).2.toNat ≤ 39 := fun lo hi cin => by
    dsimp only [red512Step]
    have hm := bv32Mulhu_exact hi 38#32
    rw [show (38#32 : BitVec 32).toNat = 38 from rfl] at hm
    have hhi := hi.isLt
    have hpHi : (bv32Mulhu hi 38#32).toNat < 38 := by omega
    have hb1 : (if (hi * 38#32 + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat ≤ 1 := by
      split <;> decide
    have hb2 : (if (lo + (hi * 38#32 + cin)).ult (hi * 38#32 + cin) then (1#32 : BitVec 32)
      else 0#32).toNat ≤ 1 := by
      split <;> decide
    simp only [BitVec.toNat_add]
    omega
  have hle := hk7 t6 t14 (red512Step t5 t13 (red512Step t4 t12 (red512Step t3 t11
    (red512Step t2 t10 (red512Step t1 t9 (red512Step t0 t8
      ((((bv32Mulhu t15 38#32 + if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1#32 else 0#32) <<< 1)
        |||
        (t7 + t15 * 38#32).ushiftRight 31) * 19#32)).2).2).2).2).2).2
  rw [BitVec.toNat_add]
  omega

private theorem freezePass1_exact' : ∀ (xs : List (BitVec 32)) (cin : BitVec 32),
    (freezePass1 xs cin).1.length = xs.length ∧
    (freezePass1 xs cin).2.toNat ≤ (if xs = [] then cin.toNat else 1) ∧
    limbs32Val (freezePass1 xs cin).1 + 2 ^ (32 * xs.length) * (freezePass1 xs cin).2.toNat =
      limbs32Val xs + cin.toNat
  | [], cin => by simp [freezePass1, limbs32Val]
  | x :: xs, cin => by
    have hc := bv32_add_carry_eq x cin
    have hb : (if (x + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
        if (x + cin).ult cin then 1 else 0 := by split <;> rfl
    have ih := freezePass1_exact' xs (if (x + cin).ult cin then 1#32 else 0#32)
    rcases hfp : freezePass1 xs _ with ⟨ys, cout⟩
    rw [hfp] at ih
    rcases ih with ⟨hyl, hcl, hval⟩
    simp only [freezePass1, hfp]
    refine ⟨by simp [hyl], ?_, ?_⟩
    · simp only [List.cons_ne_nil, ↓reduceIte]
      cases xs with
      | nil => simp only [↓reduceIte, hb] at hcl; split at hcl <;> omega
      | cons _ _ => simp only [List.cons_ne_nil, ↓reduceIte] at hcl; exact hcl
    · simp only [limbs32Val, List.length_cons]
      have hpow : 2 ^ (32 * (xs.length + 1)) = 2 ^ 32 * 2 ^ (32 * xs.length) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [hpow, Nat.mul_assoc]
      cases hu : (x + cin).ult cin <;>
        simp only [hu, Bool.false_eq_true, ↓reduceIte] at hc hb hval ⊢ <;> omega

private theorem c2FoldZ_exact {z : List (BitVec 32)} (hz : z.length = 8)
    (htop : (z.getD 7 0#32).toNat < 2 ^ 31 + 40) :
    (c2FoldZ z).length = 8 ∧
    limbs32Val (c2FoldZ z) < 2 ^ 255 ∧
    limbs32Val (c2FoldZ z) % p25519 = limbs32Val z % p25519 := by
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, rfl⟩ := c2ListEq8 hz
  dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at htop
  unfold c2FoldZ
  dsimp only
  have hlo7 : limbs32Val [z0, z1, z2, z3, z4, z5, z6] < 2 ^ 224 := by
    simpa using limbs32Val_lt_pow [z0, z1, z2, z3, z4, z5, z6]
  have hcin : (z7.sshiftRight 31 &&& 19#32).toNat = if 2 ^ 31 ≤ z7.toNat then 19 else 0 := by
    have hz7Lt := z7.isLt
    by_cases hge : 2 ^ 31 ≤ z7.toNat
    · have hs : z7.sshiftRight 31 = BitVec.allOnes 32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hmsb : z7.msb = true := by
          rw [BitVec.msb_eq_decide]; exact decide_eq_true (by omega)
        rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_allOnes]
        simp only [hi, decide_true]
        by_cases h0 : i = 0
        · subst h0; simp only [Nat.add_zero, show (31 < 32) = True by decide, ↓reduceIte]
          change z7.getLsbD (32 - 1) = true
          rw [← BitVec.msb_eq_getLsbD_last]; exact hmsb
        · have : ¬(31 + i < 32) := by omega
          simp [hi, this, hmsb]
      rw [ite_eq_left hge, hs, BitVec.allOnes_and]; rfl
    · have hs : z7.sshiftRight 31 = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hmsb : z7.msb = false := by
          rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)
        rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_zero]
        by_cases h0 : i = 0
        · subst h0; simp only [Nat.add_zero, show (31 < 32) = True by decide, ↓reduceIte]
          change z7.getLsbD (32 - 1) = false
          rw [← BitVec.msb_eq_getLsbD_last]; exact hmsb
        · have : ¬(31 + i < 32) := by omega
          simp [this, hmsb]
      rw [ite_eq_right hge, hs, BitVec.zero_and]; rfl
  have hz7' : ((z7 <<< 1).ushiftRight 1).toNat = z7.toNat % 2 ^ 31 := by
    have h1 : (z7 <<< 1).toNat = (z7.toNat * 2) % 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h2 : ((z7 <<< 1).ushiftRight 1).toNat = (z7 <<< 1).toNat / 2 := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [h2, h1]; omega
  have hfp := freezePass1_exact' [z0, z1, z2, z3, z4, z5, z6, (z7 <<< 1).ushiftRight 1]
    (z7.sshiftRight 31 &&& 19#32)
  rcases hfp with ⟨hfl, hfc, hfv⟩
  simp only [List.length_cons, List.length_nil] at hfl hfc hfv
  have hSplit8 : ∀ w : BitVec 32,
      limbs32Val [z0, z1, z2, z3, z4, z5, z6, w] =
        limbs32Val [z0, z1, z2, z3, z4, z5, z6] + 2 ^ 224 * w.toNat := fun w => by
    have h7 : ([z0, z1, z2, z3, z4, z5, z6] : List (BitVec 32)).length = 7 := rfl
    have heq : [z0, z1, z2, z3, z4, z5, z6, w] = [z0, z1, z2, z3, z4, z5, z6] ++ [w] := rfl
    rw [heq, X25519_1Bio.limbs32Val_append, h7]
    simp only [limbs32Val, Nat.mul_zero, Nat.add_zero]
  have hsumLt : limbs32Val [z0, z1, z2, z3, z4, z5, z6, (z7 <<< 1).ushiftRight 1] +
      (z7.sshiftRight 31 &&& 19#32).toNat < 2 ^ 255 := by
    rw [hSplit8, hz7', hcin]
    by_cases hge : 2 ^ 31 ≤ z7.toNat
    · rw [ite_eq_left hge]; omega
    · rw [ite_eq_right hge]; omega
  have hcout0 : (freezePass1 [z0, z1, z2, z3, z4, z5, z6, (z7 <<< 1).ushiftRight 1]
      (z7.sshiftRight 31 &&& 19#32)).2.toNat = 0 := by omega
  rw [hcout0, Nat.mul_zero, Nat.add_zero] at hfv
  refine ⟨hfl, by omega, ?_⟩
  rw [hfv, hSplit8, hSplit8, hz7', hcin]
  by_cases hge : 2 ^ 31 ≤ z7.toNat
  · rw [ite_eq_left hge]
    have hp : p25519 = 2 ^ 255 - 19 := rfl
    have heq : limbs32Val [z0, z1, z2, z3, z4, z5, z6] + 2 ^ 224 * z7.toNat =
        limbs32Val [z0, z1, z2, z3, z4, z5, z6] + 2 ^ 224 * (z7.toNat % 2 ^ 31) + 19 + p25519 := by
      omega
    rw [heq, Nat.add_mod_right]
  · rw [ite_eq_right hge, Nat.add_zero, Nat.mod_eq_of_lt (by omega : z7.toNat < 2 ^ 31)]

private theorem pfAdd8_feAdd {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (pfAdd8 a b).length = 8 ∧
    limbs32Val (pfAdd8 a b) % p25519 = feAdd (limbs32Val a) (limbs32Val b) :=
  pfAdd8_mod ha hb

private theorem pfSub8_feSub {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (pfSub8 a b).length = 8 ∧
    limbs32Val (pfSub8 a b) % p25519 = feSub (limbs32Val a) (limbs32Val b) := by
  have ⟨hl, hm⟩ := pfSub8_mod ha hb
  refine ⟨hl, ?_⟩
  have hpeq : LeanQbe.T.Examples.Bignum.p25519 = p25519 := rfl
  rw [hpeq] at hm
  unfold feSub
  have hltB : limbs32Val b % p25519 < p25519 := Nat.mod_lt _ p25519_pos
  have hsubEq : ((limbs32Val a + p25519 - limbs32Val b % p25519 : Nat) : Int) % (p25519 : Int) =
      ((limbs32Val a : Int) - (limbs32Val b : Int)) % (p25519 : Int) := by
    have hle : limbs32Val b % p25519 ≤ limbs32Val a + p25519 := by omega
    rw [Int.natCast_sub hle, Int.natCast_add, Int.natCast_emod, Int.sub_emod, Int.add_emod_right,
      Int.emod_emod, ← Int.sub_emod]
  have h1 : ((limbs32Val (pfSub8 a b) % p25519 : Nat) : Int) =
      ((limbs32Val a + p25519 - limbs32Val b % p25519 : Nat) % p25519 : Nat) := by
    rw [Int.natCast_emod, Int.natCast_emod, hm, ← hsubEq]
  exact Int.ofNat.inj h1

private theorem feMul8_feMul {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (reduce512_8 (win4Mul16 a b)).length = 8 ∧
    limbs32Val (reduce512_8 (win4Mul16 a b)) % p25519 = feMul (limbs32Val a) (limbs32Val b) :=
  feMul8_mod ha hb

private theorem pfDbl8_feAdd {a : List (BitVec 32)} (ha : a.length = 8) :
    (pfDbl8 a).length = 8 ∧
    limbs32Val (pfDbl8 a) % p25519 = feAdd (limbs32Val a) (limbs32Val a) := by
  have ⟨hl, hm⟩ := pfDbl8_mod ha
  refine ⟨hl, ?_⟩
  have hpeq : LeanQbe.T.Examples.Bignum.p25519 = p25519 := rfl
  rw [hpeq] at hm
  unfold feAdd
  simpa [Nat.two_mul] using hm

private theorem ed4StepDbl_valid_equiv {P : Ed4PointWords} (hPw : P.Valid)
    (hPv : P.toExtPoint.Valid) :
    let res := ed4StepDbl P
    res.1.Valid ∧ res.2.1.length = 8 ∧ res.2.2.1.length = 8 ∧ res.2.2.2.1.length = 8 ∧
    res.2.2.2.2.1.length = 8 ∧ res.2.2.2.2.2.1.length = 8 ∧ res.2.2.2.2.2.2.length = 8 ∧
    res.1.toExtPoint.Valid ∧ res.1.toExtPoint.Equiv (edPointDouble P.toExtPoint) := by
  rcases hPw with ⟨hX, hY, hZ, hT⟩
  unfold ed4StepDbl
  dsimp only
  let A := reduce512_8 (win4Mul16 P.X P.X)
  let B := reduce512_8 (win4Mul16 P.Y P.Y)
  let Z2 := reduce512_8 (win4Mul16 P.Z P.Z)
  let C := pfDbl8 Z2
  let XY := pfAdd8 P.X P.Y
  let S := reduce512_8 (win4Mul16 XY XY)
  let H' := pfAdd8 B A
  let Gneg := pfSub8 B A
  let F' := pfSub8 C Gneg
  let Eneg := pfSub8 S H'
  let X' := reduce512_8 (win4Mul16 Eneg F')
  let Y' := reduce512_8 (win4Mul16 Gneg H')
  let Z' := reduce512_8 (win4Mul16 F' Gneg)
  let T' := reduce512_8 (win4Mul16 Eneg H')
  have ⟨hAl, hAm⟩ : A.length = 8 ∧
    limbs32Val A % p25519 = feMul (limbs32Val P.X) (limbs32Val P.X) :=
    feMul8_feMul hX hX
  have ⟨hBl, hBm⟩ : B.length = 8 ∧
    limbs32Val B % p25519 = feMul (limbs32Val P.Y) (limbs32Val P.Y) :=
    feMul8_feMul hY hY
  have ⟨hZ2l, hZ2m⟩ : Z2.length = 8 ∧
    limbs32Val Z2 % p25519 = feMul (limbs32Val P.Z) (limbs32Val P.Z) :=
    feMul8_feMul hZ hZ
  have ⟨hCl, hCm⟩ : C.length = 8 ∧ limbs32Val C % p25519 = feAdd (limbs32Val Z2) (limbs32Val Z2) :=
    pfDbl8_feAdd hZ2l
  have ⟨hXYl, hXYm⟩ : XY.length = 8 ∧
    limbs32Val XY % p25519 = feAdd (limbs32Val P.X) (limbs32Val P.Y) :=
    pfAdd8_feAdd hX hY
  have ⟨hSl, hSm⟩ : S.length = 8 ∧ limbs32Val S % p25519 = feMul (limbs32Val XY) (limbs32Val XY) :=
    feMul8_feMul hXYl hXYl
  have ⟨hH'l, hH'm⟩ : H'.length = 8 ∧
    limbs32Val H' % p25519 = feAdd (limbs32Val B) (limbs32Val A) :=
    pfAdd8_feAdd hBl hAl
  have ⟨hGnl, hGnm⟩ : Gneg.length = 8 ∧
    limbs32Val Gneg % p25519 = feSub (limbs32Val B) (limbs32Val A) :=
    pfSub8_feSub hBl hAl
  have ⟨hF'l, hF'm⟩ : F'.length = 8 ∧
    limbs32Val F' % p25519 = feSub (limbs32Val C) (limbs32Val Gneg) :=
    pfSub8_feSub hCl hGnl
  have ⟨hEnl, hEnm⟩ : Eneg.length = 8 ∧
    limbs32Val Eneg % p25519 = feSub (limbs32Val S) (limbs32Val H') :=
    pfSub8_feSub hSl hH'l
  have ⟨hX'l, hX'm⟩ : X'.length = 8 ∧
    limbs32Val X' % p25519 = feMul (limbs32Val Eneg) (limbs32Val F') :=
    feMul8_feMul hEnl hF'l
  have ⟨hY'l, hY'm⟩ : Y'.length = 8 ∧
    limbs32Val Y' % p25519 = feMul (limbs32Val Gneg) (limbs32Val H') :=
    feMul8_feMul hGnl hH'l
  have ⟨hZ'l, hZ'm⟩ : Z'.length = 8 ∧
    limbs32Val Z' % p25519 = feMul (limbs32Val F') (limbs32Val Gneg) :=
    feMul8_feMul hF'l hGnl
  have ⟨hT'l, hT'm⟩ : T'.length = 8 ∧
    limbs32Val T' % p25519 = feMul (limbs32Val Eneg) (limbs32Val H') :=
    feMul8_feMul hEnl hH'l
  have hMod : ∀ a b : Nat, (a % p25519 * (b % p25519)) % p25519 = (a * b) % p25519 := fun a b => by
    rw [← Nat.mul_mod]
  have hEd := ed4DblNeg_valid_equiv hPv
    (A := limbs32Val A) (B := limbs32Val B) (C := limbs32Val C) (S := limbs32Val S)
    (H' := limbs32Val H') (Gneg := limbs32Val Gneg) (F' := limbs32Val F') (Eneg := limbs32Val Eneg)
    (X3 := limbs32Val X') (Y3 := limbs32Val Y') (Z3 := limbs32Val Z') (T3 := limbs32Val T')
    (by simp only [Ed4PointWords.toExtPoint, feSqr, hMod]; exact hAm)
    (by simp only [Ed4PointWords.toExtPoint, feSqr, hMod]; exact hBm)
    (by
      rw [hCm]; simp only [Ed4PointWords.toExtPoint, feAdd, feSqr]
      rw [Nat.add_mod, hZ2m]; unfold feMul; rw [← hMod, ← Nat.add_mod])
    (by
      rw [hSm]; simp only [Ed4PointWords.toExtPoint, feSqr, feMul, feAdd]
      rw [Nat.mul_mod, hXYm]; unfold feAdd
      rw [Nat.add_mod (limbs32Val P.X), ← Nat.mul_mod])
    hH'm hGnm hF'm hEnm hX'm hY'm hZ'm hT'm
  exact ⟨⟨hX'l, hY'l, hZ'l, hT'l⟩, hAl, hBl, hGnl, hH'l, hF'l, hEnl, hEd.1, hEd.2⟩

private theorem feMul_mod_left (a b : Nat) :
    feMul a b = feMul (a % p25519) b := by
  unfold feMul
  rw [Nat.mul_mod a b, Nat.mul_mod (a % p25519) b, Nat.mod_mod]

private theorem feSub_mod_left_right (a b : Nat) :
    feSub a b = feSub (a % p25519) (b % p25519) := by
  unfold feSub
  have hb : b % p25519 < p25519 := Nat.mod_lt b p25519_pos
  rw [Nat.mod_eq_of_lt hb]
  have hdiv := Nat.div_add_mod a p25519
  have heq : a + p25519 - b % p25519 =
      (a % p25519 + p25519 - b % p25519) + p25519 * (a / p25519) := by omega
  rw [heq, Nat.add_mul_mod_self_left]

private theorem ed4StepMadd_eq (h : Fin 2) (idx : Fin 32) (neg : Bool) (P : Ed4PointWords)
    (U0 U1 M0 M1 E H C D Feff Geff X' Y' Z' T' : List (BitVec 32))
    (hU0 : U0 = if neg then pfAdd8 P.X P.Y else pfSub8 P.Y P.X)
    (hU1 : U1 = if neg then pfSub8 P.X P.Y else pfAdd8 P.Y P.X)
    (hM0 : M0 = reduce512_8 (win4Mul16 U0 (coreTblWords 0 h idx)))
    (hM1 : M1 = reduce512_8 (win4Mul16 U1 (coreTblWords 1 h idx)))
    (hE : E = if neg then pfAdd8 M0 M1 else pfSub8 M1 M0)
    (hH : H = if neg then pfSub8 M0 M1 else pfAdd8 M1 M0)
    (hC : C = reduce512_8 (win4Mul16 P.T (coreTblWords 3 h idx)))
    (hD : D = pfDbl8 P.Z)
    (hFeff : Feff = if neg then pfAdd8 D C else pfSub8 D C)
    (hGeff : Geff = if neg then pfSub8 D C else pfAdd8 D C)
    (hX' : X' = reduce512_8 (win4Mul16 Feff E))
    (hY' : Y' = reduce512_8 (win4Mul16 Geff H))
    (hZ' : Z' = reduce512_8 (win4Mul16 Feff Geff))
    (hT' : T' = reduce512_8 (win4Mul16 H E)) :
    ed4StepMadd h idx neg P =
      (⟨X', Y', Z', T'⟩, ⟨idx, neg, P.Y, M1, Feff⟩, ⟨idx, neg, P.X, M0, Geff⟩, C, E, H) := by
  unfold ed4StepMadd
  extract_lets u0 u1 m0 m1 e h' c d fe ge x' y' z' t' c0m c1m
  have eu0 : u0 = U0 := hU0.symm
  have eu1 : u1 = U1 := hU1.symm
  have em0 : m0 = M0 := by dsimp only [m0]; rw [eu0, ← hM0]
  have em1 : m1 = M1 := by dsimp only [m1]; rw [eu1, ← hM1]
  have ee : e = E := by dsimp only [e]; rw [em0, em1, ← hE]
  have eh : h' = H := by dsimp only [h']; rw [em0, em1, ← hH]
  have ec : c = C := hC.symm
  have ed : d = D := hD.symm
  have efe : fe = Feff := by dsimp only [fe]; rw [ed, ec, ← hFeff]
  have ege : ge = Geff := by dsimp only [ge]; rw [ed, ec, ← hGeff]
  have ex : x' = X' := by dsimp only [x']; rw [efe, ee, ← hX']
  have ey : y' = Y' := by dsimp only [y']; rw [ege, eh, ← hY']
  have ez : z' = Z' := by dsimp only [z']; rw [efe, ege, ← hZ']
  have et : t' = T' := by dsimp only [t']; rw [eh, ee, ← hT']
  have ec0 : c0m = ⟨idx, neg, P.Y, M1, Feff⟩ := by dsimp only [c0m]; rw [em1, efe]
  have ec1 : c1m = ⟨idx, neg, P.X, M0, Geff⟩ := by dsimp only [c1m]; rw [em0, ege]
  rw [ex, ey, ez, et, ec0, ec1, ec, ee, eh]

private theorem ed4StepMadd_valid_equiv (h : Fin 2) (idx : Fin 32) (neg : Bool)
    {P : Ed4PointWords} (hPw : P.Valid) (hPv : P.toExtPoint.Valid) :
    let res := ed4StepMadd h idx neg P
    res.1.Valid ∧ res.2.1.Valid ∧ res.2.2.1.Valid ∧
    res.2.2.2.1.length = 8 ∧ res.2.2.2.2.1.length = 8 ∧ res.2.2.2.2.2.length = 8 ∧
    res.1.toExtPoint.Valid ∧
    res.1.toExtPoint.Equiv
      (edPointAdd P.toExtPoint (if neg then Boot0.edPointNeg (ed4CombPoint h idx)
        else ed4CombPoint h idx)) ∧
    (res.1.Z.getD 7 0#32).toNat < 2 ^ 31 + 40 := by
  rcases hPw with ⟨hX, hY, hZ, hT⟩
  obtain ⟨U0, hU0⟩ : ∃ x, x = (if neg then pfAdd8 P.X P.Y else pfSub8 P.Y P.X) := ⟨_, rfl⟩
  obtain ⟨U1, hU1⟩ : ∃ x, x = (if neg then pfSub8 P.X P.Y else pfAdd8 P.Y P.X) := ⟨_, rfl⟩
  obtain ⟨M0, hM0⟩ : ∃ x, x = reduce512_8 (win4Mul16 U0 (coreTblWords 0 h idx)) := ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ x, x = reduce512_8 (win4Mul16 U1 (coreTblWords 1 h idx)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ x, x = (if neg then pfAdd8 M0 M1 else pfSub8 M1 M0) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ x, x = (if neg then pfSub8 M0 M1 else pfAdd8 M1 M0) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ x, x = reduce512_8 (win4Mul16 P.T (coreTblWords 3 h idx)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ x, x = pfDbl8 P.Z := ⟨_, rfl⟩
  obtain ⟨Feff, hFeff⟩ : ∃ x, x = (if neg then pfAdd8 D C else pfSub8 D C) := ⟨_, rfl⟩
  obtain ⟨Geff, hGeff⟩ : ∃ x, x = (if neg then pfSub8 D C else pfAdd8 D C) := ⟨_, rfl⟩
  obtain ⟨X', hX'⟩ : ∃ x, x = reduce512_8 (win4Mul16 Feff E) := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ x, x = reduce512_8 (win4Mul16 Geff H) := ⟨_, rfl⟩
  obtain ⟨Z', hZ'⟩ : ∃ x, x = reduce512_8 (win4Mul16 Feff Geff) := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ x, x = reduce512_8 (win4Mul16 H E) := ⟨_, rfl⟩
  rw [ed4StepMadd_eq h idx neg P U0 U1 M0 M1 E H C D Feff Geff X' Y' Z' T'
    hU0 hU1 hM0 hM1 hE hH hC hD hFeff hGeff hX' hY' hZ' hT']
  dsimp only
  have ht0 := coreTblWords_len 0 h idx rfl
  have ht1 := coreTblWords_len 1 h idx rfl
  have ht3 := coreTblWords_len 3 h idx rfl
  have hU0l : U0.length = 8 := by
    rw [hU0]
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact c2PfSub8_len hY hX
    · simp only [↓reduceIte]; exact c2PfAdd8_len hX hY
  have hU1l : U1.length = 8 := by
    rw [hU1]
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact c2PfAdd8_len hY hX
    · simp only [↓reduceIte]; exact c2PfSub8_len hX hY
  have ⟨hM0l, hM0m⟩ : M0.length = 8 ∧
      limbs32Val M0 % p25519 = feMul (limbs32Val U0) (limbs32Val (coreTblWords 0 h idx)) :=
    hM0.symm ▸ feMul8_feMul hU0l ht0
  have ⟨hM1l, hM1m⟩ : M1.length = 8 ∧
      limbs32Val M1 % p25519 = feMul (limbs32Val U1) (limbs32Val (coreTblWords 1 h idx)) :=
    hM1.symm ▸ feMul8_feMul hU1l ht1
  have hEl : E.length = 8 := by
    rw [hE]
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact c2PfSub8_len hM1l hM0l
    · simp only [↓reduceIte]; exact c2PfAdd8_len hM0l hM1l
  have hHl : H.length = 8 := by
    rw [hH]
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact c2PfAdd8_len hM1l hM0l
    · simp only [↓reduceIte]; exact c2PfSub8_len hM0l hM1l
  have ⟨hCl, hCm⟩ : C.length = 8 ∧
      limbs32Val C % p25519 = feMul (limbs32Val P.T) (limbs32Val (coreTblWords 3 h idx)) :=
    hC.symm ▸ feMul8_feMul hT ht3
  have ⟨hDl, hDm⟩ : D.length = 8 ∧
      limbs32Val D % p25519 = feAdd (limbs32Val P.Z) (limbs32Val P.Z) :=
    hD.symm ▸ pfDbl8_feAdd hZ
  have hFl : Feff.length = 8 := by
    rw [hFeff]
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact c2PfSub8_len hDl hCl
    · simp only [↓reduceIte]; exact c2PfAdd8_len hDl hCl
  have hGl : Geff.length = 8 := by
    rw [hGeff]
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact c2PfAdd8_len hDl hCl
    · simp only [↓reduceIte]; exact c2PfSub8_len hDl hCl
  have ⟨hX'l, hX'm⟩ : X'.length = 8 ∧
      limbs32Val X' % p25519 = feMul (limbs32Val Feff) (limbs32Val E) :=
    hX'.symm ▸ feMul8_feMul hFl hEl
  have ⟨hY'l, hY'm⟩ : Y'.length = 8 ∧
      limbs32Val Y' % p25519 = feMul (limbs32Val Geff) (limbs32Val H) :=
    hY'.symm ▸ feMul8_feMul hGl hHl
  have ⟨hZ'l, hZ'm⟩ : Z'.length = 8 ∧
      limbs32Val Z' % p25519 = feMul (limbs32Val Feff) (limbs32Val Geff) :=
    hZ'.symm ▸ feMul8_feMul hFl hGl
  have ⟨hT'l, hT'm⟩ : T'.length = 8 ∧
      limbs32Val T' % p25519 = feMul (limbs32Val H) (limbs32Val E) :=
    hT'.symm ▸ feMul8_feMul hHl hEl
  have hZtop : (Z'.getD 7 0#32).toNat < 2 ^ 31 + 40 :=
    hZ'.symm ▸ reduce512_8_top_lt (win4Mul16_exact hFl hGl).1
  have hQ := ed4CombPoint_valid_equiv h idx
  have hNiels := ed4_rodata_niels_matches h idx
  simp only [Ed25519_1Bio.nielsMatchesPointB, ed4RodataNiels, Bool.and_eq_true,
    beq_iff_eq] at hNiels
  rcases hNiels with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hYmx⟩, hYpx⟩, hDxy⟩
  have hEd := ed4Madd_valid_equiv hPv hQ.1 hYmx hYpx hDxy neg
    (U0 := limbs32Val U0) (U1 := limbs32Val U1) (M0 := limbs32Val M0) (M1 := limbs32Val M1)
    (E := limbs32Val E) (H := limbs32Val H) (C := limbs32Val C) (D := limbs32Val D)
    (Feff := limbs32Val Feff) (Geff := limbs32Val Geff)
    (X3 := limbs32Val X') (Y3 := limbs32Val Y') (Z3 := limbs32Val Z') (T3 := limbs32Val T')
    (by
      rw [hU0]; cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte, Ed4PointWords.toExtPoint]
        exact (pfSub8_feSub hY hX).2.trans (feSub_mod_left_right _ _)
      · simp only [↓reduceIte, Ed4PointWords.toExtPoint]
        rw [(pfAdd8_feAdd hX hY).2]; unfold feAdd; rw [Nat.add_comm, Nat.add_mod])
    (by
      rw [hU1]; cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte, Ed4PointWords.toExtPoint]
        rw [(pfAdd8_feAdd hY hX).2]; unfold feAdd; rw [Nat.add_mod]
      · simp only [↓reduceIte, Ed4PointWords.toExtPoint]
        exact (pfSub8_feSub hX hY).2.trans (feSub_mod_left_right _ _))
    hM0m hM1m
    (by
      rw [hE]
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact (pfSub8_feSub hM1l hM0l).2
      · simp only [↓reduceIte]; exact (pfAdd8_feAdd hM0l hM1l).2)
    (by
      rw [hH]
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact (pfAdd8_feAdd hM1l hM0l).2
      · simp only [↓reduceIte]; exact (pfSub8_feSub hM0l hM1l).2)
    (by
      rw [hCm]; simp only [Ed4PointWords.toExtPoint]
      exact feMul_mod_left _ _)
    (by rw [hDm]; simp only [Ed4PointWords.toExtPoint, feAdd]; rw [Nat.add_mod])
    (by
      rw [hFeff]
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact (pfSub8_feSub hDl hCl).2
      · simp only [↓reduceIte]; exact (pfAdd8_feAdd hDl hCl).2)
    (by
      rw [hGeff]
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact (pfAdd8_feAdd hDl hCl).2
      · simp only [↓reduceIte]; exact (pfSub8_feSub hDl hCl).2)
    hX'm hY'm hZ'm hT'm
  exact ⟨⟨hX'l, hY'l, hZ'l, hT'l⟩, ⟨hY, hM1l, hFl⟩, ⟨hX, hM0l, hGl⟩, hCl, hEl, hHl,
    hEd.1, hEd.2, hZtop⟩

private theorem ed4CombDigit_equiv (bs : List (BitVec 32)) (h : Fin 2) (j : Nat) :
    let idx := ed4CombIdx bs h j
    let neg := c2CmdNeg bs h j
    let Q := if neg then Boot0.edPointNeg (ed4CombPoint h idx) else ed4CombPoint h idx
    Q.Valid ∧ Q.Equiv (edZMul (combDigit 6 22 (limbs32Val bs) h.val j) edPointBase) := by
  dsimp only [ed4CombIdx, c2CmdNeg, combDigit]
  have ⟨hQv, hQe⟩ := ed4CombPoint_valid_equiv h
    ⟨(combDecodeCmd 6 (combExtractBits 6 22 (limbs32Val bs) h.val j)).2,
      by dsimp only [combDecodeCmd]; split <;> omega⟩
  cases hneg : (combDecodeCmd 6 (combExtractBits 6 22 (limbs32Val bs) h.val j)).1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hQv, hQe⟩
  · simp only [↓reduceIte]
    have hVbase : edPointBase.Valid := (ed4CombPoint_valid_equiv 0 0).1 |> fun _ =>
      (Ed25519_1Bio.edBasePow2_valid_equiv 0).1
    exact ⟨edPointNeg_valid hQv,
      extPointEquiv_trans (edPointNeg_valid (edZMul_valid hVbase _))
        (edPointNeg_congr hQv (edZMul_valid hVbase _) hQe)
        (extPointEquiv_symm (edZMul_neg_pub hVbase _))⟩

private theorem ed4CombLoop_succ_eq (bs : List (BitVec 32)) (k : Nat) (P : Ed4PointWords)
    (Pdbl : Ed4PointWords) (A B Gneg H' F' Eneg : List (BitVec 32))
    (Phi : Ed4PointWords) (c0Hi : C0MaddIn) (c1Hi : C1MaddIn) (cHi eHi hHi : List (BitVec 32))
    (Plo : Ed4PointWords) (c0Lo : C0MaddIn) (c1Lo : C1MaddIn) (cLo eLo hLo : List (BitVec 32))
    (Pf : Ed4PointWords) (l0 : List C0CombRoundIn) (l1 : List C1CombRoundIn)
    (l2 : List Core2CombRound) (l3 : List Core3CombRound)
    (hdbl : ed4StepDbl P = (Pdbl, A, B, Gneg, H', F', Eneg))
    (hm1 : ed4StepMadd 1 (ed4CombIdx bs 1 k) (c2CmdNeg bs 1 k) Pdbl =
      (Phi, c0Hi, c1Hi, cHi, eHi, hHi))
    (hm0 : ed4StepMadd 0 (ed4CombIdx bs 0 k) (c2CmdNeg bs 0 k) Phi =
      (Plo, c0Lo, c1Lo, cLo, eLo, hLo))
    (hrec : ed4CombLoop bs k Plo = (Pf, l0, l1, l2, l3)) :
    ed4CombLoop bs (k + 1) P =
      (Pf,
       ⟨B, F', Eneg, c0Hi, c0Lo⟩ :: l0,
       ⟨A, Gneg, c1Hi, c1Lo⟩ :: l1,
       ⟨Gneg, cHi, cLo⟩ :: l2,
       ⟨P.X, P.Y, H', ed4CombIdx bs 1 k, c2CmdNeg bs 1 k, eHi, hHi,
        ed4CombIdx bs 0 k, c2CmdNeg bs 0 k⟩ :: l3) := by
  unfold ed4CombLoop ed4StepCombRound
  rw [hdbl]
  simp only []
  rw [hm1]
  simp only []
  rw [hm0]
  simp only []
  rw [hrec]

private theorem ed4CombLoop_valid_equiv (bs : List (BitVec 32)) :
    ∀ (k : Nat) (P : Ed4PointWords) (acc : Int),
      P.Valid → P.toExtPoint.Valid → P.toExtPoint.Equiv (edZMul acc edPointBase) →
      (P.Z.getD 7 0#32).toNat < 2 ^ 31 + 40 →
      let res := ed4CombLoop bs k P
      res.1.Valid ∧ res.1.toExtPoint.Valid ∧
      res.1.toExtPoint.Equiv (edZMul (combHornerAux 6 22 (limbs32Val bs) k acc) edPointBase) ∧
      (res.1.Z.getD 7 0#32).toNat < 2 ^ 31 + 40 ∧
      res.2.1.length = k ∧ (∀ r ∈ res.2.1, r.Valid) ∧
      res.2.2.1.length = k ∧ (∀ r ∈ res.2.2.1, r.Valid) ∧
      res.2.2.2.1.length = k ∧ (∀ r ∈ res.2.2.2.1, r.Valid) ∧
      res.2.2.2.2.length = k ∧ (∀ r ∈ res.2.2.2.2, r.Valid)
  | 0, P, acc, hPw, hPv, hPe, hZtop =>
    ⟨hPw, hPv, hPe, hZtop, rfl, (fun _ h => by cases h), rfl, (fun _ h => by cases h),
      rfl, (fun _ h => by cases h), rfl, (fun _ h => by cases h)⟩
  | k + 1, P, acc, hPw, hPv, hPe, _ => by
    have hVb : edPointBase.Valid := (Ed25519_1Bio.edBasePow2_valid_equiv 0).1
    have hD := ed4StepDbl_valid_equiv hPw hPv
    rcases hdbl : ed4StepDbl P with ⟨Pdbl, A, B, Gneg, H', F', Eneg⟩
    rw [hdbl] at hD
    rcases hD with ⟨hPdW, hAl, hBl, hGnl, hH'l, hF'l, hEnl, hPdV, hPdE⟩
    have hPdZ : Pdbl.toExtPoint.Equiv (edZMul (2 * acc) edPointBase) :=
      extPointEquiv_trans (edPointDouble_valid (edZMul_valid hVb acc))
        (extPointEquiv_trans (edPointDouble_valid hPv) hPdE
          (edPointDouble_congr' hPv (edZMul_valid hVb acc) hPe))
        (edZMul_double_pub hVb acc)
    have hM1 := ed4StepMadd_valid_equiv 1 (ed4CombIdx bs 1 k) (c2CmdNeg bs 1 k) hPdW hPdV
    rcases hm1 : ed4StepMadd 1 (ed4CombIdx bs 1 k) (c2CmdNeg bs 1 k) Pdbl with
      ⟨Phi, c0Hi, c1Hi, cHi, eHi, hHi⟩
    rw [hm1] at hM1
    rcases hM1 with ⟨hPhiW, hc0HiV, hc1HiV, hcHiL, heHiL, hhHiL, hPhiV, hPhiE, _⟩
    have ⟨hQ1V, hQ1E⟩ := ed4CombDigit_equiv bs 1 k
    have hPhiZ : Phi.toExtPoint.Equiv
        (edZMul (2 * acc + combDigit 6 22 (limbs32Val bs) 1 k) edPointBase) :=
      extPointEquiv_trans (edPointAdd_valid (edZMul_valid hVb _) (edZMul_valid hVb _))
        (extPointEquiv_trans (edPointAdd_valid hPdV hQ1V) hPhiE
          (edPointAdd_congr hPdV (edZMul_valid hVb _) hQ1V (edZMul_valid hVb _) hPdZ hQ1E))
        (extPointEquiv_symm (edZMul_add_pub hVb _ _))
    have hM0 := ed4StepMadd_valid_equiv 0 (ed4CombIdx bs 0 k) (c2CmdNeg bs 0 k) hPhiW hPhiV
    rcases hm0 : ed4StepMadd 0 (ed4CombIdx bs 0 k) (c2CmdNeg bs 0 k) Phi with
      ⟨Plo, c0Lo, c1Lo, cLo, eLo, hLo⟩
    rw [hm0] at hM0
    rcases hM0 with ⟨hPloW, hc0LoV, hc1LoV, hcLoL, _, _, hPloV, hPloE, hPloZtop⟩
    have ⟨hQ0V, hQ0E⟩ := ed4CombDigit_equiv bs 0 k
    have hPloZ : Plo.toExtPoint.Equiv
        (edZMul (2 * acc + combDigit 6 22 (limbs32Val bs) 1 k +
          combDigit 6 22 (limbs32Val bs) 0 k) edPointBase) :=
      extPointEquiv_trans (edPointAdd_valid (edZMul_valid hVb _) (edZMul_valid hVb _))
        (extPointEquiv_trans (edPointAdd_valid hPhiV hQ0V) hPloE
          (edPointAdd_congr hPhiV (edZMul_valid hVb _) hQ0V (edZMul_valid hVb _) hPhiZ hQ0E))
        (extPointEquiv_symm (edZMul_add_pub hVb _ _))
    have ih := ed4CombLoop_valid_equiv bs k Plo _ hPloW hPloV hPloZ hPloZtop
    rcases hrec : ed4CombLoop bs k Plo with ⟨Pf, l0, l1, l2, l3⟩
    rw [hrec] at ih
    rw [ed4CombLoop_succ_eq bs k P Pdbl A B Gneg H' F' Eneg Phi c0Hi c1Hi cHi eHi hHi
      Plo c0Lo c1Lo cLo eLo hLo Pf l0 l1 l2 l3 hdbl hm1 hm0 hrec]
    dsimp only
    rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    refine ⟨h1, h2, h3, h4, by simp [h5], ?_, by simp [h7], ?_, by simp [h9], ?_, by simp [h11], ?_⟩
    · rintro r hr; rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨hBl, hF'l, hEnl, hc0HiV, hc0LoV⟩
      · exact h6 r hr
    · rintro r hr; rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨hAl, hGnl, hc1HiV, hc1LoV⟩
      · exact h8 r hr
    · rintro r hr; rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨hGnl, hcHiL, hcLoL⟩
      · exact h10 r hr
    · rintro r hr; rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨hPw.1, hPw.2.1, hH'l, heHiL, hhHiL⟩
      · exact h12 r hr

/-! ## 4. Phase 4 SafeGCD Loop Invariant (`divstep2Iter 590`) & Phase 5 Encoding -/

private theorem c2SwarRoundMat_eq_divstepsN (is10 : Bool) (nB : Nat)
    (hk : (if is10 then 10 else 15) = 5 * nB) (m f0 g0 : BitVec 32) :
    let r := c2SwarRoundMat is10 m f0 g0
    let d := divstepsN_bv32 nB m f0 g0
    r.1 = d.1 ∧ r.2.2.2.1 = d.2.1 ∧ r.2.2.2.2.1 = d.2.2.1 ∧
    r.2.2.2.2.2.1 = d.2.2.2.1 ∧ r.2.2.2.2.2.2 = d.2.2.2.2 := by
  unfold c2SwarRoundMat divstepsN_bv32
  rw [hk]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem int_bounds_of_iabs_lt {x B C : Int} (h : iabs x < B) (hBC : B ≤ C) :
    -C ≤ x ∧ x < C := by
  unfold iabs at h
  omega

private theorem sg_de_mod_step {p g0 c pw stepPow d e f g x y sVal out : Int}
    (hdm : (d * g0) % p = (c * pw * f) % p)
    (hem : (e * g0) % p = (c * pw * g) % p)
    (hmod : out % p = (x * d + y * e) % p)
    (hsval : stepPow * sVal = x * f + y * g) :
    (out * g0) % p = (c * (pw * stepPow) * sVal) % p := by
  calc (out * g0) % p
    _ = ((out % p) * (g0 % p)) % p := by rw [Int.mul_emod]
    _ = (((x * d + y * e) % p) * (g0 % p)) % p := by rw [hmod]
    _ = ((x * d + y * e) * g0) % p := by rw [← Int.mul_emod]
    _ = (x * (d * g0) + y * (e * g0)) % p := by
        rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
    _ = (x * ((d * g0) % p) + y * ((e * g0) % p)) % p := by
        rw [Int.add_emod, Int.mul_emod x (d * g0), Int.mul_emod y (e * g0),
          Int.add_emod (x * ((d * g0) % p)), Int.mul_emod x ((d * g0) % p),
          Int.mul_emod y ((e * g0) % p), Int.emod_emod, Int.emod_emod]
    _ = (x * ((c * pw * f) % p) + y * ((c * pw * g) % p)) % p := by rw [hdm, hem]
    _ = (x * (c * pw * f) + y * (c * pw * g)) % p := by
        rw [Int.add_emod, Int.mul_emod x, Int.mul_emod y, Int.emod_emod, Int.emod_emod,
          ← Int.mul_emod x, ← Int.mul_emod y, ← Int.add_emod]
    _ = (c * pw * (x * f + y * g)) % p := by congr 1; grind
    _ = (c * pw * (stepPow * sVal)) % p := by rw [← hsval]
    _ = (c * (pw * stepPow) * sVal) % p := by congr 1; grind

private theorem divstepsN_bv32_sound_op {nB nStep : Nat} (hn1 : 1 ≤ nB) (hn3 : nB ≤ 3)
    (hEq : nStep = 10 * nB) (m f g : Int) (hmLo : -(2 ^ 29 : Int) ≤ m) (hmHi : m ≤ 2 ^ 29)
    (f0 g0 : BitVec 32)
    (hf0 : (f0.toNat : Int) % (2 ^ nStep : Int) = f % (2 ^ nStep : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ nStep : Int) = g % (2 ^ nStep : Int)) :
    let (m', u, v, q, r) := divstepsN_bv32 nB (BitVec.ofInt 32 m) f0 g0
    let s := mDivstep2N nStep ⟨m, f, g, SwarMat.id⟩
    m' = BitVec.ofInt 32 s.m ∧
    u.toInt = s.mat.u ∧ v.toInt = s.mat.v ∧ q.toInt = s.mat.q ∧ r.toInt = s.mat.r ∧
    s.mat.u.natAbs + s.mat.v.natAbs ≤ 2 ^ nStep ∧
    s.mat.q.natAbs + s.mat.r.natAbs ≤ 2 ^ nStep := by
  subst hEq
  have h := divstepsN_bv32_sound nB hn1 hn3 m f g hmLo hmHi f0 g0 hf0 hg0
  rcases hdiv : divstepsN_bv32 nB (BitVec.ofInt 32 m) f0 g0 with ⟨m', u, v, q, r⟩
  rw [hdiv] at h
  exact ⟨h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

private theorem mDivstep2N_to_by (g0Nat n : Nat) :
    let s := mDivstep2N n ⟨-1, (p25519 : Int), (g0Nat : Int), SwarMat.id⟩
    let it := divstep2Iter n 1 (p25519 : Int) (g0Nat : Int)
    s.f = it.2.1 ∧ s.g = it.2.2.1 ∧ -(2 * s.m + 1) = it.1 := by
  have h1 := mDivstep2N_equiv_byDivstep2N n ⟨-1, (p25519 : Int), (g0Nat : Int), SwarMat.id⟩
  have h2 := byDivstep2N_eq_divstep2Iter n 1 (p25519 : Int) (g0Nat : Int)
  have hto : (⟨-1, (p25519 : Int), (g0Nat : Int), SwarMat.id⟩ : DivstepState).toBY =
      ⟨1, (p25519 : Int), (g0Nat : Int), SwarMat.id⟩ := rfl
  rw [hto] at h1
  dsimp only at h2 ⊢
  rcases hit : divstep2Iter n 1 (p25519 : Int) (g0Nat : Int) with ⟨dn, fn, gn, mn⟩
  rw [hit] at h2
  dsimp only at h2
  have hm' := congrArg DivstepState.m h1
  have hf' := congrArg DivstepState.f h1
  have hg' := congrArg DivstepState.g h1
  simp only [DivstepState.toBY] at hm' hf' hg'
  exact ⟨hf'.symm.trans h2.2.1, hg'.symm.trans h2.2.2.1, hm'.symm.trans h2.1⟩

private theorem divstep2_590_bounds_op {g0 : Nat} (hlt : g0 < 2 ^ 255)
    (hnz : g0 % p25519 ≠ 0) (i : Nat) (hi : i < 20) :
    let t1 := min ((19 - i) / 2 + 2) 8
    let (_, fi, gi, _) := divstep2Iter (30 * i) 1 (p25519 : Int) (g0 : Int)
    iabs fi < 2 ^ (32 * (t1 + 1) - 1) ∧ iabs gi < 2 ^ (32 * (t1 + 1) - 1) :=
  (divstep2_590_lt_pow255 hlt hnz).1 i hi

private theorem divstep2_590_end_op {g0 n590 : Nat} (hlt : g0 < 2 ^ 255)
    (hnz : g0 % p25519 ≠ 0) (hn : n590 = safeGcdSteps590)
    (d f g : Int) (m : Concurrency.DivstepMat)
    (hit : divstep2Iter n590 1 (p25519 : Int) (g0 : Int) = (d, f, g, m)) :
    (f = 1 ∨ f = -1) ∧ g = 0 := by
  rcases divstep2_590_lt_pow255 hlt hnz with ⟨_, h⟩
  rw [← hn, hit] at h
  exact h

private theorem ed4SgLoop_succ_eq (k : Nat) (m f0 g0 : BitVec 32)
    (f g d e : List (BitVec 32))
    (m' fh' gh' u v q r f0' g0' : BitVec 32) (f' g' d' e' : List (BitVec 32))
    (stF : BitVec 32 × BitVec 32 × BitVec 32 ×
      List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32))
    (s0 : List C0SgRoundIn) (s1 : List C1SgRoundIn)
    (s2 : List (BitVec 32 × BitVec 32)) (s3 : List Core3SgRound)
    (hrm : c2SwarRoundMat false m f0 g0 = (m', fh', gh', u, v, q, r))
    (hf0' : f0' = sgLimb0 u v (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32))
    (hg0' : g0' = sgLimb0 q r (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32))
    (hf' : f' = sgUpdateFg u v (f.take (ed4SgN (k + 1) + 1)) (g.take (ed4SgN (k + 1) + 1)) ++
      f.drop (ed4SgN (k + 1) + 1))
    (hg' : g' = sgUpdateFg q r (f.take (ed4SgN (k + 1) + 1)) (g.take (ed4SgN (k + 1) + 1)) ++
      g.drop (ed4SgN (k + 1) + 1))
    (hd' : d' = sgUpdateDeBv u v d e)
    (he' : e' = sgUpdateDeBv q r d e)
    (hloop : ed4SgLoop k m' f0' g0' f' g' d' e' = (stF, s0, s1, s2, s3)) :
    ed4SgLoop (k + 1) m f0 g0 f g d e =
      (stF, ⟨u, v, e'⟩ :: s0, ⟨q, r, d'⟩ :: s1, (f0', g0') :: s2, ⟨u, v, q, r⟩ :: s3) := by
  unfold ed4SgLoop
  rw [hrm]
  simp only []
  rw [← hf0', ← hg0', ← hf', ← hg', ← hd', ← he', hloop]

set_option maxRecDepth 2000 in
private theorem ed4SgLoop_exact {g0Nat : Nat} (hgLt : g0Nat < 2 ^ 255) (hgNz : g0Nat % p25519 ≠ 0)
    (n570 : Nat) (hn570 : n570 = 30 * 19) :
    ∀ (k : Nat), k ≤ 19 →
      ∀ (m f0 g0 : BitVec 32) (f g d e : List (BitVec 32)),
      let done := 19 - k
      let sD := mDivstep2N (30 * done) ⟨-1, (p25519 : Int), (g0Nat : Int), SwarMat.id⟩
      m = BitVec.ofInt 32 sD.m →
      f.length = 9 → g.length = 9 → d.length = 8 → e.length = 8 →
      limbsSigned (f.take (ed4SgN k + 1)) = sD.f →
      limbsSigned (g.take (ed4SgN k + 1)) = sD.g →
      (f0.toNat : Int) % (2 ^ 30 : Int) = sD.f % (2 ^ 30 : Int) →
      (g0.toNat : Int) % (2 ^ 30 : Int) = sD.g % (2 ^ 30 : Int) →
      sgDeBound (limbs32Val d) → sgDeBound (limbs32Val e) →
      ((limbs32Val d : Int) * (g0Nat : Int)) % (p25519 : Int) =
        ((constInv2_590 : Int) * (2 ^ (30 * done) : Int) * sD.f) % (p25519 : Int) →
      ((limbs32Val e : Int) * (g0Nat : Int)) % (p25519 : Int) =
        ((constInv2_590 : Int) * (2 ^ (30 * done) : Int) * sD.g) % (p25519 : Int) →
      let res := ed4SgLoop k m f0 g0 f g d e
      let s19 := mDivstep2N n570 ⟨-1, (p25519 : Int), (g0Nat : Int), SwarMat.id⟩
      res.1.1 = BitVec.ofInt 32 s19.m ∧
      res.1.2.2.2.1.length = 9 ∧ res.1.2.2.2.2.1.length = 9 ∧
      res.1.2.2.2.2.2.1.length = 8 ∧ res.1.2.2.2.2.2.2.length = 8 ∧
      limbsSigned (res.1.2.2.2.1.take 3) = s19.f ∧
      limbsSigned (res.1.2.2.2.2.1.take 3) = s19.g ∧
      (res.1.2.1.toNat : Int) % (2 ^ 30 : Int) = s19.f % (2 ^ 30 : Int) ∧
      (res.1.2.2.1.toNat : Int) % (2 ^ 30 : Int) = s19.g % (2 ^ 30 : Int) ∧
      sgDeBound (limbs32Val res.1.2.2.2.2.2.1) ∧ sgDeBound (limbs32Val res.1.2.2.2.2.2.2) ∧
      ((limbs32Val res.1.2.2.2.2.2.1 : Int) * (g0Nat : Int)) % (p25519 : Int) =
        ((constInv2_590 : Int) * (2 ^ n570 : Int) * s19.f) % (p25519 : Int) ∧
      ((limbs32Val res.1.2.2.2.2.2.2 : Int) * (g0Nat : Int)) % (p25519 : Int) =
        ((constInv2_590 : Int) * (2 ^ n570 : Int) * s19.g) % (p25519 : Int) ∧
      res.2.1.length = k ∧ (∀ r ∈ res.2.1, r.Valid) ∧
      res.2.2.1.length = k ∧ (∀ r ∈ res.2.2.1, r.Valid) ∧
      res.2.2.2.1.length = k ∧ res.2.2.2.2.length = k := by
  intro k
  induction k with
  | zero =>
    intro _ m f0 g0 f g d e done sD hm hfl hgl hdl hel hfs hgs hf0 hg0 hdb heb hdm hem
    have hd0 : 30 * done = n570 := by dsimp only [done]; rw [Nat.sub_zero, hn570]
    have he0 : ed4SgN 0 + 1 = 3 := rfl
    dsimp only [sD] at hm hfs hgs hf0 hg0 hdm hem
    rw [hd0] at hm hfs hgs hf0 hg0 hdm hem
    rw [he0] at hfs hgs
    exact ⟨hm, hfl, hgl, hdl, hel, hfs, hgs, hf0, hg0, hdb, heb, hdm, hem,
      rfl, (fun _ h => by cases h), rfl, (fun _ h => by cases h), rfl, rfl⟩
  | succ k ih =>
    intro hk19 m f0 g0 f g d e done sD hm hfl hgl hdl hel hfs hgs hf0 hg0 hdb heb hdm hem
    have hDoneLt : done < 19 := by omega
    have hStepEq : 30 * (done + 1) = 30 * done + 30 := by omega
    have hIterP := Ed25519_1Bio.divstep2Iter_props (30 * done) 1 (p25519 : Int) (g0Nat : Int)
      (by omega) (by unfold p25519; omega)
    have hBY := mDivstep2N_to_by g0Nat (30 * done)
    rcases hit : divstep2Iter (30 * done) 1 (p25519 : Int) (g0Nat : Int) with ⟨dn, fn, gn, mn⟩
    rw [hit] at hIterP hBY
    dsimp only at hIterP hBY
    have hmBd : -(2 ^ 29 : Int) ≤ sD.m ∧ sD.m ≤ 2 ^ 29 := by
      have hab : iabs dn ≤ iabs 1 + 2 * ((30 * done : Nat) : Int) := hIterP.2.1
      have hsm : -(2 * sD.m + 1) = dn := hBY.2.2
      unfold iabs at hab; omega
    obtain ⟨n30, hn30⟩ : ∃ x : Nat, x = 30 := ⟨_, rfl⟩
    have hSwar := divstepsN_bv32_sound_op (nB := 3) (nStep := n30) (by decide) (by decide)
      hn30 sD.m sD.f sD.g hmBd.1 hmBd.2 f0 g0 (by rw [hn30]; exact hf0) (by rw [hn30]; exact hg0)
    have hMatRel := c2SwarRoundMat_eq_divstepsN false 3 rfl m f0 g0
    rcases hrm : c2SwarRoundMat false m f0 g0 with ⟨m', fh', gh', u, v, q, r⟩
    rw [hrm] at hMatRel
    rw [hm] at hMatRel
    rcases hdiv : divstepsN_bv32 3 (BitVec.ofInt 32 sD.m) f0 g0 with ⟨mD, uD, vD, qD, rD⟩
    rw [hdiv] at hSwar hMatRel
    rcases hMatRel with ⟨hmEq, huEq, hvEq, hqEq, hrEq⟩
    dsimp only at hmEq huEq hvEq hqEq hrEq
    subst hmEq huEq hvEq hqEq hrEq
    rcases hSwar with ⟨hm', huI, hvI, hqI, hrI, huvL1, hqrL1⟩
    let sStep := mDivstep2N n30 ⟨sD.m, sD.f, sD.g, SwarMat.id⟩
    have hNextEq : mDivstep2N (30 * (done + 1)) ⟨-1, (p25519 : Int), (g0Nat : Int), SwarMat.id⟩ =
        ⟨sStep.m, sStep.f, sStep.g, sStep.mat.mul sD.mat⟩ := by
      have hC : ∀ a : Nat,
          let s1 := mDivstep2N a ⟨-1, (p25519 : Int), (g0Nat : Int), SwarMat.id⟩
          let s2 := mDivstep2N n30 ⟨s1.m, s1.f, s1.g, SwarMat.id⟩
          mDivstep2N (a + n30) ⟨-1, (p25519 : Int), (g0Nat : Int), SwarMat.id⟩ =
            ⟨s2.m, s2.f, s2.g, s2.mat.mul s1.mat⟩ := fun a =>
        mDivstep2N_compose a n30 (-1) (p25519 : Int) (g0Nat : Int)
      rw [show 30 * (done + 1) = 30 * done + n30 by rw [hn30]; omega]
      exact hC (30 * done)
    have hFodd : sD.f % 2 ≠ 0 := by
      have h1 : sD.f = fn := hBY.1
      have h2 : fn % 2 = 1 := hIterP.2.2.1
      omega
    have hMatInv := mDivstep2N_matrix_invariant n30 sD.m sD.f sD.g hFodd
    have hMatInv1 : (2 : Int) ^ 30 * sStep.f = sStep.mat.u * sD.f + sStep.mat.v * sD.g := by
      rw [← hn30]; exact hMatInv.2.1
    have hMatInv2 : (2 : Int) ^ 30 * sStep.g = sStep.mat.q * sD.f + sStep.mat.r * sD.g := by
      rw [← hn30]; exact hMatInv.2.2
    have huvNat : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30 := by
      rw [huI, hvI, ← hn30]; exact huvL1
    have hqrNat : q.toInt.natAbs + r.toInt.natAbs ≤ 2 ^ 30 := by
      rw [hqI, hrI, ← hn30]; exact hqrL1
    -- Limb bounds for next round (`done + 1`)
    obtain ⟨dNxt, hdNxt⟩ : ∃ x : Nat, x = done + 1 := ⟨_, rfl⟩
    have hbNxt := divstep2_590_bounds_op hgLt hgNz dNxt (by rw [hdNxt]; omega)
    have hBYnxt := mDivstep2N_to_by g0Nat (30 * dNxt)
    rcases hitN : divstep2Iter (30 * dNxt) 1 (p25519 : Int) (g0Nat : Int) with ⟨dn1, fn1, gn1, mn1⟩
    rw [hitN] at hbNxt hBYnxt
    simp only [] at hbNxt hBYnxt
    rw [hdNxt] at hbNxt
    have hsfNxt : sStep.f = fn1 := by
      have h1 : (mDivstep2N (30 * dNxt) ⟨-1, (p25519 : Int), (g0Nat : Int), SwarMat.id⟩).f = fn1 :=
        hBYnxt.1
      rw [hdNxt, hNextEq] at h1; exact h1
    have hsgNxt : sStep.g = gn1 := by
      have h1 : (mDivstep2N (30 * dNxt) ⟨-1, (p25519 : Int), (g0Nat : Int), SwarMat.id⟩).g = gn1 :=
        hBYnxt.2.1
      rw [hdNxt, hNextEq] at h1; exact h1
    have hDoneNext : 19 - k = done + 1 := by omega
    have hnLe8 : ed4SgN (k + 1) ≤ 8 := Nat.min_le_right _ 8
    have hnGe2 : 2 ≤ ed4SgN (k + 1) := by unfold ed4SgN; omega
    have hnMono : ed4SgN k ≤ ed4SgN (k + 1) := by unfold ed4SgN; omega
    have hnNextEq : ed4SgN k = min ((19 - (done + 1)) / 2 + 2) 8 := by
      unfold ed4SgN; congr 1; omega
    have hf01 : sD.f % (2 ^ 62 : Int) =
        (((f.getD 0 0#32).toNat + 2 ^ 32 * (f.getD 1 0#32).toNat : Nat) : Int) % (2 ^ 62 : Int) :=
          by
      have htk := hfs
      rcases f with _ | ⟨x0, _ | ⟨x1, rest⟩⟩ <;> try simp at hfl
      have htake2 : (x0 :: x1 :: rest).take (ed4SgN (k + 1) + 1) =
          x0 :: x1 :: rest.take (ed4SgN (k + 1) - 1) := by
        cases hne : ed4SgN (k + 1) with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m2 => simp [List.take]
      rw [← htk]
      exact limbsSigned_mod_two_pow_62 htake2
    have hg01 : sD.g % (2 ^ 62 : Int) =
        (((g.getD 0 0#32).toNat + 2 ^ 32 * (g.getD 1 0#32).toNat : Nat) : Int) % (2 ^ 62 : Int) :=
          by
      have htk := hgs
      rcases g with _ | ⟨x0, _ | ⟨x1, rest⟩⟩ <;> try simp at hgl
      have htake2 : (x0 :: x1 :: rest).take (ed4SgN (k + 1) + 1) =
          x0 :: x1 :: rest.take (ed4SgN (k + 1) - 1) := by
        cases hne : ed4SgN (k + 1) with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m2 => simp [List.take]
      rw [← htk]
      exact limbsSigned_mod_two_pow_62 htake2
    have hf0' : ((sgLimb0 u v (f.getD 0 0#32) (f.getD 1 0#32)
        (g.getD 0 0#32) (g.getD 1 0#32)).toNat : Int) % (2 ^ 32 : Int) = sStep.f % (2 ^ 32 : Int) :=
          by
      have h := sgLimb0_exact u v (f.getD 0 0#32) (f.getD 1 0#32)
        (g.getD 0 0#32) (g.getD 1 0#32) sD.f sD.g hf01 hg01
        ⟨sStep.f, by rw [huI, hvI]; exact hMatInv1.symm⟩
      rw [huI, hvI, ← hMatInv1, Int.mul_ediv_cancel_left sStep.f (by decide)] at h
      rw [h, Int.emod_emod]
    have hg0' : ((sgLimb0 q r (f.getD 0 0#32) (f.getD 1 0#32)
        (g.getD 0 0#32) (g.getD 1 0#32)).toNat : Int) % (2 ^ 32 : Int) = sStep.g % (2 ^ 32 : Int) :=
          by
      have h := sgLimb0_exact q r (f.getD 0 0#32) (f.getD 1 0#32)
        (g.getD 0 0#32) (g.getD 1 0#32) sD.f sD.g hf01 hg01
        ⟨sStep.g, by rw [hqI, hrI]; exact hMatInv2.symm⟩
      rw [hqI, hrI, ← hMatInv2, Int.mul_ediv_cancel_left sStep.g (by decide)] at h
      rw [h, Int.emod_emod]
    have hMod30 : ∀ (w : BitVec 32) (x : Int),
        (w.toNat : Int) % (2 ^ 32 : Int) = x % (2 ^ 32 : Int) →
        (w.toNat : Int) % (2 ^ 30 : Int) = x % (2 ^ 30 : Int) := fun w x h => by
      have hdvd : (2 ^ 30 : Int) ∣ (2 ^ 32 : Int) := ⟨4, by omega⟩
      rw [← Int.emod_emod_of_dvd _ hdvd, h, Int.emod_emod_of_dvd _ hdvd]
    have hf0'30 := hMod30 _ _ hf0'
    have hg0'30 := hMod30 _ _ hg0'
    have hfDiv : (u.toInt * limbsSigned (f.take (ed4SgN (k + 1) + 1)) +
        v.toInt * limbsSigned (g.take (ed4SgN (k + 1) + 1))) / (2 ^ 30 : Int) = sStep.f := by
      rw [hfs, hgs, huI, hvI, ← hMatInv1]
      exact Int.mul_ediv_cancel_left sStep.f (by omega)
    have hgDiv : (q.toInt * limbsSigned (f.take (ed4SgN (k + 1) + 1)) +
        r.toInt * limbsSigned (g.take (ed4SgN (k + 1) + 1))) / (2 ^ 30 : Int) = sStep.g := by
      rw [hfs, hgs, hqI, hrI, ← hMatInv2]
      exact Int.mul_ediv_cancel_left sStep.g (by omega)
    have hPowN : (2 : Int) ^ (32 * (min ((19 - (done + 1)) / 2 + 2) 8 + 1) - 1) ≤
        (2 : Int) ^ (32 * (ed4SgN (k + 1)) + 31) := by
      have hExpLe : 32 * (min ((19 - (done + 1)) / 2 + 2) 8 + 1) - 1 ≤ 32 * ed4SgN (k + 1) + 31 :=
        by
        rw [← hnNextEq]; omega
      have h := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega : 0 < 2) hExpLe)
      simpa only [Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl] using h
    have hFnBd := int_bounds_of_iabs_lt hbNxt.1 hPowN
    have hGnBd := int_bounds_of_iabs_lt hbNxt.2 hPowN
    have hFnBdNext := int_bounds_of_iabs_lt hbNxt.1 (Int.le_refl _)
    have hGnBdNext := int_bounds_of_iabs_lt hbNxt.2 (Int.le_refl _)
    have hExpEq : 32 * (min ((19 - (done + 1)) / 2 + 2) 8 + 1) - 1 = 32 * ed4SgN k + 31 := by
      rw [← hnNextEq]; omega
    rw [hExpEq] at hFnBdNext hGnBdNext
    have hTakeLen : (f.take (ed4SgN (k + 1) + 1)).length - 1 = ed4SgN (k + 1) := by
      rw [List.length_take, hfl, Nat.min_eq_left (by omega : ed4SgN (k + 1) + 1 ≤ 9),
        Nat.add_sub_cancel]
    have hfUpd := sgUpdateFg_ediv u v (f.take (ed4SgN (k + 1) + 1)) (g.take (ed4SgN (k + 1) + 1))
      (by simp [hfl, hgl]) (by simp [hfl]; omega) huvNat
      (by rw [hfDiv, hsfNxt, hTakeLen]; exact hFnBd.1)
      (by rw [hfDiv, hsfNxt, hTakeLen]; exact hFnBd.2)
    have hgUpd := sgUpdateFg_ediv q r (f.take (ed4SgN (k + 1) + 1)) (g.take (ed4SgN (k + 1) + 1))
      (by simp [hfl, hgl]) (by simp [hfl]; omega) hqrNat
      (by rw [hgDiv, hsgNxt, hTakeLen]; exact hGnBd.1)
      (by rw [hgDiv, hsgNxt, hTakeLen]; exact hGnBd.2)
    rw [hfDiv] at hfUpd; rw [hgDiv] at hgUpd
    have hfUpdLen : (sgUpdateFg u v (f.take (ed4SgN (k + 1) + 1))
      (g.take (ed4SgN (k + 1) + 1))).length =
        ed4SgN (k + 1) + 1 := by
      rw [hfUpd.1, List.length_take, hfl]; omega
    have hgUpdLen : (sgUpdateFg q r (f.take (ed4SgN (k + 1) + 1))
      (g.take (ed4SgN (k + 1) + 1))).length =
        ed4SgN (k + 1) + 1 := by
      rw [hgUpd.1, List.length_take, hfl]; omega
    have hf'Len : (sgUpdateFg u v (f.take (ed4SgN (k + 1) + 1)) (g.take (ed4SgN (k + 1) + 1)) ++
        f.drop (ed4SgN (k + 1) + 1)).length = 9 := by
      simp [hfUpdLen, hfl]; omega
    have hg'Len : (sgUpdateFg q r (f.take (ed4SgN (k + 1) + 1)) (g.take (ed4SgN (k + 1) + 1)) ++
        g.drop (ed4SgN (k + 1) + 1)).length = 9 := by
      simp [hgUpdLen, hgl]; omega
    have hExpSub : 32 * (ed4SgN k + 1 - 1) + 31 = 32 * ed4SgN k + 31 := by omega
    have hf'Take : limbsSigned ((sgUpdateFg u v (f.take (ed4SgN (k + 1) + 1))
        (g.take (ed4SgN (k + 1) + 1)) ++
          f.drop (ed4SgN (k + 1) + 1)).take (ed4SgN k + 1)) = sStep.f := by
      rw [List.take_append_of_le_length (by omega), ← hfUpd.2]
      refine limbsSigned_take_of_bounds (by omega) (by rw [hfUpdLen]; omega) ?_ ?_
      · rw [hfUpd.2, hsfNxt, hExpSub]; exact hFnBdNext.1
      · rw [hfUpd.2, hsfNxt, hExpSub]; exact hFnBdNext.2
    have hg'Take : limbsSigned ((sgUpdateFg q r (f.take (ed4SgN (k + 1) + 1))
        (g.take (ed4SgN (k + 1) + 1)) ++
          g.drop (ed4SgN (k + 1) + 1)).take (ed4SgN k + 1)) = sStep.g := by
      rw [List.take_append_of_le_length (by omega), ← hgUpd.2]
      refine limbsSigned_take_of_bounds (by omega) (by rw [hgUpdLen]; omega) ?_ ?_
      · rw [hgUpd.2, hsgNxt, hExpSub]; exact hGnBdNext.1
      · rw [hgUpd.2, hsgNxt, hExpSub]; exact hGnBdNext.2
    have hdUpd := sgUpdateDeBv_exact u v d e hdl hel hdb heb huvNat
    have heUpd := sgUpdateDeBv_exact q r d e hdl hel hdb heb hqrNat
    have hPowStep : (2 ^ (30 * done) : Int) * (2 ^ 30 : Int) = (2 ^ (30 * (done + 1)) : Int) := by
      rw [hStepEq, Int.pow_add]
    have hdMod' := hPowStep ▸ sg_de_mod_step hdm hem hdUpd.2.2.2
      (by rw [huI, hvI]; exact hMatInv1)
    have heMod' := hPowStep ▸ sg_de_mod_step hdm hem heUpd.2.2.2
      (by rw [hqI, hrI]; exact hMatInv2)
    obtain ⟨f0', hf0'Eq⟩ : ∃ x, x = sgLimb0 u v (f.getD 0 0#32) (f.getD 1 0#32)
        (g.getD 0 0#32) (g.getD 1 0#32) := ⟨_, rfl⟩
    obtain ⟨g0', hg0'Eq⟩ : ∃ x, x = sgLimb0 q r (f.getD 0 0#32) (f.getD 1 0#32)
        (g.getD 0 0#32) (g.getD 1 0#32) := ⟨_, rfl⟩
    obtain ⟨f', hf'Eq⟩ : ∃ x, x = sgUpdateFg u v (f.take (ed4SgN (k + 1) + 1))
        (g.take (ed4SgN (k + 1) + 1)) ++ f.drop (ed4SgN (k + 1) + 1) := ⟨_, rfl⟩
    obtain ⟨g', hg'Eq⟩ : ∃ x, x = sgUpdateFg q r (f.take (ed4SgN (k + 1) + 1))
        (g.take (ed4SgN (k + 1) + 1)) ++ g.drop (ed4SgN (k + 1) + 1) := ⟨_, rfl⟩
    obtain ⟨d', hd'Eq⟩ : ∃ x, x = sgUpdateDeBv u v d e := ⟨_, rfl⟩
    obtain ⟨e', he'Eq⟩ : ∃ x, x = sgUpdateDeBv q r d e := ⟨_, rfl⟩
    have hrec := ih (by omega) m' f0' g0' f' g' d' e'
      (by rw [hDoneNext, hNextEq]; exact hm')
      (hf'Eq ▸ hf'Len) (hg'Eq ▸ hg'Len) (hd'Eq ▸ hdUpd.1) (he'Eq ▸ heUpd.1)
      (by rw [hDoneNext, hNextEq, hf'Eq]; exact hf'Take)
      (by rw [hDoneNext, hNextEq, hg'Eq]; exact hg'Take)
      (by rw [hDoneNext, hNextEq, hf0'Eq]; exact hf0'30)
      (by rw [hDoneNext, hNextEq, hg0'Eq]; exact hg0'30)
      (hd'Eq ▸ hdUpd.2.2.1) (he'Eq ▸ heUpd.2.2.1)
      (by rw [hDoneNext, hNextEq, hd'Eq]; exact hdMod')
      (by rw [hDoneNext, hNextEq, he'Eq]; exact heMod')
    rcases hloop : ed4SgLoop k m' f0' g0' f' g' d' e' with ⟨stF, s0, s1, s2, s3⟩
    rw [hloop] at hrec
    have hEqLoop := ed4SgLoop_succ_eq k m f0 g0 f g d e m' fh' gh' u v q r f0' g0' f' g' d' e'
      stF s0 s1 s2 s3 hrm hf0'Eq hg0'Eq hf'Eq hg'Eq hd'Eq he'Eq hloop
    rw [hEqLoop]
    dsimp only
    rcases hrec with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13,
      r14, r15, r16, r17, r18, r19⟩
    refine ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13,
      by simp [r14], ?_, by simp [r16], ?_, by simp [r18], by simp [r19]⟩
    · rintro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · exact he'Eq ▸ heUpd.1
      · exact r15 x hx
    · rintro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · exact hd'Eq ▸ hdUpd.1
      · exact r17 x hx

private theorem constInv2_590_mul_pow590 :
    ((constInv2_590 : Int) * (2 ^ 590 : Int)) % (p25519 : Int) = 1 := by
  have h := congrArg Int.ofNat constInv2_590_spec.2.2
  simpa only [Int.ofNat_eq_natCast, Int.natCast_emod, Int.natCast_mul, Int.natCast_pow,
    show ((2 : Nat) : Int) = 2 from rfl, show ((1 : Nat) : Int) = 1 from rfl] using h

private theorem ed4Phase4_exact {zWords : List (BitVec 32)} (hzLen : zWords.length = 8)
    (hzTop : (zWords.getD 7 0#32).toNat < 2 ^ 31 + 40) (hzNz : limbs32Val zWords % p25519 ≠ 0)
    (zf : List (BitVec 32)) (hzf : zf = c2FoldZ zWords)
    (m19 f019 g019 : BitVec 32) (f19 g19 d19 e19 : List (BitVec 32))
    (sg0 : List C0SgRoundIn) (sg1 : List C1SgRoundIn)
    (sg2 : List (BitVec 32 × BitVec 32)) (sg3 : List Core3SgRound)
    (hL : ed4SgLoop 19 0xffffffff#32 0xffffffed#32 (zf.getD 0 0#32)
      (p25519Words ++ [0#32]) (zf ++ [0#32]) c0ZeroWords c2ConstInv2Words =
      ((m19, f019, g019, f19, g19, d19, e19), sg0, sg1, sg2, sg3))
    (m20 f020 g020 u20 v20 q20 r20 : BitVec 32)
    (hrm20 : c2SwarRoundMat true m19 f019 g019 = (m20, f020, g020, u20, v20, q20, r20)) :
    let d20 := sgUpdateDeBv u20 v20 d19 e19
    let fSign := (sgUpdateFg u20 v20 (f19.take 3) (g19.take 3)).getLastD 0#32
    let dFrz := feFreeze8 d20
    let pSubD := pfSub8 p25519Words dFrz
    let zInv := cswap8 (fSign.sshiftRight 31) dFrz pSubD
    zf.length = 8 ∧ sg0.length = 19 ∧ (∀ r ∈ sg0, r.Valid) ∧
    sg1.length = 19 ∧ (∀ r ∈ sg1, r.Valid) ∧ sg2.length = 19 ∧ sg3.length = 19 ∧
    d20.length = 8 ∧ zInv.length = 8 ∧
    (limbs32Val zInv * (limbs32Val zWords % p25519)) % p25519 = 1 := by
  have ⟨hzfLen, hzfLt, hzfMod⟩ := c2FoldZ_exact hzLen hzTop
  rw [← hzf] at hzfLen hzfLt hzfMod
  let g0Nat := limbs32Val zf
  have hgNz : g0Nat % p25519 ≠ 0 := by rw [hzfMod]; exact hzNz
  obtain ⟨mInit, hmInit⟩ : ∃ x : BitVec 32, x = 0xffffffff#32 := ⟨_, rfl⟩
  obtain ⟨fInit, hfInit⟩ : ∃ x : BitVec 32, x = 0xffffffed#32 := ⟨_, rfl⟩
  obtain ⟨n570, hn570⟩ : ∃ x : Nat, x = 30 * 19 := ⟨_, rfl⟩
  obtain ⟨n590, hn590⟩ : ∃ x : Nat, x = 590 := ⟨_, rfl⟩
  have h570_20 : n570 + 20 = n590 := by rw [hn570, hn590]
  have h590_sg : safeGcdSteps590 = n590 := hn590.symm
  have hLoop := ed4SgLoop_exact hzfLt hgNz n570 hn570 19 (Nat.le_refl 19) mInit fInit
    (zf.getD 0 0#32) (p25519Words ++ [0#32]) (zf ++ [0#32]) c0ZeroWords c2ConstInv2Words
    (by
      have h0 : 30 * (19 - 19) = 0 := rfl
      rw [h0, hmInit]; dsimp only [mDivstep2N]; decide)
    (by decide) (by simp [hzfLen]) (by decide) c2ConstInv2Words_len
    (by
      have h0 : 30 * (19 - 19) = 0 := rfl
      rw [h0]; dsimp only [mDivstep2N]
      have h1 : (p25519Words ++ [0#32]).take (ed4SgN 19 + 1) = p25519Words ++ [0#32] := by decide
      rw [h1, limbsSigned_append_zero, limbs32Val_p25519Words]; rfl)
    (by
      have h0 : 30 * (19 - 19) = 0 := rfl
      rw [h0]; dsimp only [mDivstep2N]
      have h1 : (zf ++ [0#32]).take (ed4SgN 19 + 1) = zf ++ [0#32] := by
        rw [List.take_of_length_le]; simp [hzfLen, ed4SgN]
      rw [h1, limbsSigned_append_zero])
    (by
      have h0 : 30 * (19 - 19) = 0 := rfl
      rw [h0, hfInit]; dsimp only [mDivstep2N]; unfold p25519
      rw [show (0xffffffed#32 : BitVec 32).toNat = 2 ^ 32 - 19 by decide]; omega)
    (by
      have h0 : 30 * (19 - 19) = 0 := rfl
      rw [h0]; dsimp only [mDivstep2N, g0Nat]
      rcases hzf0 : zf with _ | ⟨z0, rest⟩
      · rw [hzf0] at hzfLen; simp at hzfLen
      · simp only [limbs32Val, List.getD, List.getElem?_cons_zero, Option.getD_some,
          Int.natCast_add, Int.natCast_mul]
        rw [show ((2 ^ 32 : Nat) : Int) * (limbs32Val rest : Int) =
            (2 ^ 30 : Int) * (4 * (limbs32Val rest : Int)) by omega,
          Int.add_mul_emod_self_left])
    (by unfold sgDeBound; simp [c0ZeroWords, limbs32Val])
    (by rw [c2ConstInv2Words_val]; exact constInv2_590_spec.2.1)
    (by
      have h0 : 30 * (19 - 19) = 0 := rfl
      rw [h0]; simp [c0ZeroWords, limbs32Val, mDivstep2N])
    (by
      have h0 : 30 * (19 - 19) = 0 := rfl
      rw [h0]; simp [c2ConstInv2Words_val, mDivstep2N])
  rw [← hmInit, ← hfInit] at hL
  rw [hL] at hLoop
  rcases hLoop with ⟨hm19, hf19l, hg19l, hd19l, he19l, hf19s, hg19s, hf019m, hg019m,
    hd19b, he19b, hd19m, he19m, hsg0l, hsg0v, hsg1l, hsg1v, hsg2l, hsg3l⟩
  simp only [] at hm19 hf19l hg19l hd19l he19l hf19s hg19s hf019m hg019m hd19b he19b hd19m he19m
  simp only [] at hsg0l hsg0v hsg1l hsg1v hsg2l hsg3l
  let s19 := mDivstep2N n570 ⟨-1, (p25519 : Int), (g0Nat : Int), SwarMat.id⟩
  have hIter19 := Ed25519_1Bio.divstep2Iter_props n570 1 (p25519 : Int) (g0Nat : Int)
    (by omega) (by unfold p25519; omega)
  have hBY19 := mDivstep2N_to_by g0Nat n570
  rcases hit19 : divstep2Iter n570 1 (p25519 : Int) (g0Nat : Int) with ⟨d19i, f19i, g19i, m19i⟩
  rw [hit19] at hIter19 hBY19; dsimp only at hIter19 hBY19
  have hm19Bd : -(2 ^ 29 : Int) ≤ s19.m ∧ s19.m ≤ 2 ^ 29 := by
    have := hIter19.2.1; have hsm : -(2 * s19.m + 1) = d19i := hBY19.2.2
    have hnLe : n570 = 570 := hn570
    unfold iabs at this; omega
  have hMod20 : ∀ (w : BitVec 32) (x : Int),
      (w.toNat : Int) % (2 ^ 30 : Int) = x % (2 ^ 30 : Int) →
      (w.toNat : Int) % (2 ^ 20 : Int) = x % (2 ^ 20 : Int) := fun w x h => by
    have hdvd : (2 ^ 20 : Int) ∣ (2 ^ 30 : Int) := ⟨2 ^ 10, by omega⟩
    rw [← Int.emod_emod_of_dvd _ hdvd, h, Int.emod_emod_of_dvd _ hdvd]
  obtain ⟨n20, hn20⟩ : ∃ x : Nat, x = 20 := ⟨_, rfl⟩
  have hSwar20 := divstepsN_bv32_sound_op (nB := 2) (nStep := n20) (by decide) (by decide)
    hn20 s19.m s19.f s19.g hm19Bd.1 hm19Bd.2 f019 g019
    (by rw [hn20]; exact hMod20 _ _ hf019m) (by rw [hn20]; exact hMod20 _ _ hg019m)
  have hMR20 := c2SwarRoundMat_eq_divstepsN true 2 rfl m19 f019 g019
  rw [hrm20, hm19] at hMR20
  rcases hdiv20 : divstepsN_bv32 2 (BitVec.ofInt 32 s19.m) f019 g019 with ⟨_, u20D, v20D, _, _⟩
  rw [hdiv20] at hSwar20 hMR20
  rcases hMR20 with ⟨_, hu20Eq, hv20Eq, _, _⟩
  dsimp only at hu20Eq hv20Eq
  subst hu20Eq hv20Eq
  rcases hSwar20 with ⟨_, hu20I, hv20I, _, _, huv20L1, _⟩
  let s20 := mDivstep2N n20 ⟨s19.m, s19.f, s19.g, SwarMat.id⟩
  have hComp20 := mDivstep2N_compose n570 n20 (-1) (p25519 : Int) (g0Nat : Int)
  have hBY590 := mDivstep2N_to_by g0Nat n590
  rcases hit590 : divstep2Iter n590 1 (p25519 : Int) (g0Nat : Int) with ⟨d590i, f590i, g590i, m590i⟩
  rw [hit590] at hBY590
  have hConv2 := divstep2_590_end_op hzfLt hgNz h590_sg.symm d590i f590i g590i m590i hit590
  dsimp only at hBY590
  have hs20f : s20.f = f590i := by
    have h1 : (mDivstep2N n590 ⟨-1, (p25519 : Int), (g0Nat : Int), SwarMat.id⟩).f = f590i :=
      hBY590.1
    rw [← h570_20, ← hn20, hComp20] at h1; exact h1
  have huv20Nat : u20.toInt.natAbs + v20.toInt.natAbs ≤ 2 ^ 30 := by
    have hle : 2 ^ n20 ≤ 2 ^ 30 := by
      rw [hn20]; exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [hu20I, hv20I]
    exact Nat.le_trans huv20L1 hle
  have hMatInv20 := mDivstep2N_matrix_invariant n20 s19.m s19.f s19.g (by
    have h1 : s19.f = f19i := hBY19.1; have h2 : f19i % 2 = 1 := hIter19.2.2.1; omega)
  have hMatInv20_1 : (2 : Int) ^ 20 * s20.f = s20.mat.u * s19.f + s20.mat.v * s19.g := by
    rw [← hn20]; exact hMatInv20.2.1
  have hd20Upd := sgUpdateDeBv_exact u20 v20 d19 e19 hd19l he19l hd19b he19b huv20Nat
  have hd20Mod : ((limbs32Val (sgUpdateDeBv u20 v20 d19 e19) : Int) * (g0Nat : Int))
    % (p25519 : Int) =
      f590i % (p25519 : Int) := by
    have h1 := sg_de_mod_step hd19m he19m hd20Upd.2.2.2 (by rw [hu20I, hv20I]; exact hMatInv20_1)
    have hPow590 : (2 ^ n570 : Int) * (2 ^ 20 : Int) = (2 ^ 590 : Int) := by
      rw [← Int.pow_add, h570_20, hn590]
    rw [hPow590, hs20f] at h1
    rw [h1, Int.mul_emod, constInv2_590_mul_pow590, Int.one_mul, Int.emod_emod]
  have hfSignEd : (u20.toInt * limbsSigned (f19.take 3) + v20.toInt * limbsSigned (g19.take 3))
    / (2 ^ 30 : Int) =
      if f590i = 1 then 0 else -1 := by
    rw [hf19s, hg19s, hu20I, hv20I, ← hMatInv20_1, hs20f]
    rcases hConv2.1 with h1 | hm1
    · rw [h1]; decide
    · rw [hm1]; decide
  have hPow95 : (1 : Int) ≤ (2 : Int) ^ (32 * (min 3 9 - 1) + 31) := by
    have : (0 : Int) < (2 : Int) ^ (32 * (min 3 9 - 1) + 31) := Int.pow_pos (by omega)
    omega
  have hfUpd20 := sgUpdateFg_ediv u20 v20 (f19.take 3) (g19.take 3)
    (by simp [hf19l, hg19l]) (by simp [hf19l]) huv20Nat
    (by rw [hfSignEd]; simp only [List.length_take, hf19l]; split <;> omega)
    (by rw [hfSignEd]; simp only [List.length_take, hf19l]; split <;> omega)
  rw [hfSignEd] at hfUpd20
  have hfUpd20Len : (sgUpdateFg u20 v20 (f19.take 3) (g19.take 3)).length = 3 := by
    rw [hfUpd20.1, List.length_take, hf19l]; rfl
  have hfSignEq : ((sgUpdateFg u20 v20 (f19.take 3) (g19.take 3)).getLastD 0#32).sshiftRight 31 =
      if f590i = 1 then 0#32 else 0xffffffff#32 := by
    have hval := hfUpd20.2
    rcases hfg : sgUpdateFg u20 v20 (f19.take 3) (g19.take 3) with _ | ⟨w0,
      _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;>
      try (rw [hfg] at hfUpd20Len; simp at hfUpd20Len)
    rw [hfg] at hval
    simp only [limbsSigned, List.getLastD, List.getLast_cons_cons, List.getLast_singleton] at hval ⊢
    have hw0 := w0.isLt; have hw1 := w1.isLt
    have hw2_lo : -(2 ^ 31 : Int) ≤ w2.toInt := w2.le_toInt
    have hw2_hi : w2.toInt < 2 ^ 31 := w2.toInt_lt
    rcases hConv2.1 with h1 | hm1
    · rw [h1, ite_eq_left rfl] at hval ⊢
      have hw2_0 : w2 = 0#32 := by
        apply BitVec.eq_of_toInt_eq; change w2.toInt = 0; omega
      rw [hw2_0]; rfl
    · rw [hm1, ite_eq_right (by omega : (-1 : Int) ≠ 1)] at hval ⊢
      have hw2_m1 : w2 = 0xffffffff#32 := by
        apply BitVec.eq_of_toInt_eq; change w2.toInt = -1; omega
      rw [hw2_m1]; exact (by decide : (0xffffffff#32 : BitVec 32).sshiftRight 31 = 0xffffffff#32)
  have ⟨hdFrzL, hdFrzV⟩ := feFreeze8_exact hd20Upd.1
  have hpeqB : LeanQbe.T.Examples.Bignum.p25519 = p25519 := rfl
  rw [hpeqB] at hdFrzV
  have ⟨hpSubL, hpSubM⟩ := pfSub8_feSub (a := p25519Words) (by decide) hdFrzL
  have hMaskCases : ((sgUpdateFg u20 v20 (f19.take 3) (g19.take 3)).getLastD 0#32).sshiftRight 31 =
    0#32 ∨
      ((sgUpdateFg u20 v20 (f19.take 3) (g19.take 3)).getLastD 0#32).sshiftRight 31 =
        0xffffffff#32 := by
    rw [hfSignEq]; split <;> simp
  have hCswap := cswap8_eq (hdFrzL.trans hpSubL.symm) hMaskCases
  have hzInvLen : (cswap8
    (((sgUpdateFg u20 v20 (f19.take 3) (g19.take 3)).getLastD 0#32).sshiftRight 31)
      (feFreeze8 (sgUpdateDeBv u20 v20 d19 e19))
      (pfSub8 p25519Words (feFreeze8 (sgUpdateDeBv u20 v20 d19 e19)))).length = 8 := by
    rw [hCswap]; split <;> first | exact hdFrzL | exact hpSubL
  refine ⟨hzfLen, hsg0l, hsg0v, hsg1l, hsg1v, hsg2l, hsg3l, hd20Upd.1, hzInvLen, ?_⟩
  rw [hCswap, hfSignEq]
  rcases hConv2.1 with h1 | hm1
  · simp only [h1, ↓reduceIte]
    rw [hdFrzV, ← hzfMod]
    have hmul : (((limbs32Val (sgUpdateDeBv u20 v20 d19 e19)
      % p25519 * (g0Nat % p25519) : Nat) : Int)) %
        (p25519 : Int) = 1 := by
      simp only [Int.natCast_mul, Int.natCast_emod]
      rw [← Int.mul_emod, hd20Mod, h1]
      exact Int.emod_eq_of_lt (by omega) (by unfold p25519; omega)
    have hEq := congrArg Int.toNat hmul
    rw [← Int.natCast_emod, Int.toNat_natCast] at hEq
    exact hEq
  · simp only [hm1, show (-1 : Int) ≠ 1 by omega, ↓reduceIte,
      show (0xffffffff#32 : BitVec 32) ≠ 0#32 from by decide]
    rw [← hzfMod]
    have hpSubMod : (limbs32Val
      (pfSub8 p25519Words (feFreeze8 (sgUpdateDeBv u20 v20 d19 e19))) : Int) %
        (p25519 : Int) = (-(limbs32Val (sgUpdateDeBv u20 v20 d19 e19) : Int)) % (p25519 : Int) := by
      have h1' : (limbs32Val (pfSub8 p25519Words (feFreeze8 (sgUpdateDeBv u20 v20 d19 e19)))
        % p25519 : Nat) =
          feSub (limbs32Val p25519Words) (limbs32Val (feFreeze8 (sgUpdateDeBv u20 v20 d19 e19))) :=
            hpSubM
      rw [limbs32Val_p25519Words, hpeqB, hdFrzV] at h1'
      have hlt : limbs32Val (sgUpdateDeBv u20 v20 d19 e19) % p25519 < p25519 :=
        Nat.mod_lt _ p25519_pos
      have hfe : feSub p25519 (limbs32Val (sgUpdateDeBv u20 v20 d19 e19) % p25519) =
          (p25519 - limbs32Val (sgUpdateDeBv u20 v20 d19 e19) % p25519) % p25519 := by
        unfold feSub
        rw [Nat.mod_eq_of_lt hlt,
          show p25519 + p25519 - limbs32Val (sgUpdateDeBv u20 v20 d19 e19) % p25519 =
            (p25519 - limbs32Val (sgUpdateDeBv u20 v20 d19 e19) % p25519) + p25519 by omega,
          Nat.add_mod_right]
      rw [hfe] at h1'
      have hcast := congrArg Int.ofNat h1'
      simp only [Int.ofNat_eq_natCast, Int.natCast_emod,
        Int.natCast_sub (Nat.le_of_lt hlt)] at hcast
      rw [hcast, Int.sub_emod, Int.emod_self, Int.zero_sub, Int.emod_emod]
      rw [← Int.zero_sub (limbs32Val (sgUpdateDeBv u20 v20 d19 e19) : Int),
        Int.sub_emod 0, Int.zero_emod, Int.zero_sub]
    have hmul : (((limbs32Val (pfSub8 p25519Words (feFreeze8 (sgUpdateDeBv u20 v20 d19 e19))) *
        (g0Nat % p25519) : Nat) : Int)) % (p25519 : Int) = 1 := by
      simp only [Int.natCast_mul, Int.natCast_emod]
      rw [Int.mul_emod, hpSubMod, Int.emod_emod, ← Int.mul_emod, Int.neg_mul]
      rw [← Int.zero_sub ((limbs32Val (sgUpdateDeBv u20 v20 d19 e19) : Int) * (g0Nat : Int)),
        Int.sub_emod 0, Int.zero_emod, Int.zero_sub, hd20Mod, hm1]
      have hp : (1 : Int) < (p25519 : Int) := by unfold p25519; omega
      have h1 : (-1 : Int) % (p25519 : Int) = (p25519 : Int) - 1 := by
        rw [show (-1 : Int) = ((p25519 : Int) - 1) + (p25519 : Int) * (-1) by omega,
          Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [h1]
      have h2 : -((p25519 : Int) - 1) = 1 + (p25519 : Int) * (-1) := by omega
      rw [h2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hp]
    have hEq := congrArg Int.toNat hmul
    rw [← Int.natCast_emod, Int.toNat_natCast] at hEq
    exact hEq

public section

/-! ## 5. Headline Lockstep Validity & End-to-End Spec Correctness (`r < 2^256`) -/

/-- Non-unfolding structural characterization of `ed4BuildWitnesses rWords` (prevents kernel
unrolling of `ed4CombLoop 21` and `ed4SgLoop 19` in downstream lockstep proofs). -/
theorem ed4BuildWitnesses_unfold (rWords : List (BitVec 32))
    (bs : List (BitVec 32)) (idx21 idxLo21 : Fin 32) (negLo21 : Bool)
    (ymx21 ypx21 e21 h21 xInit yInit tInit : List (BitVec 32))
    (pInit p21 pEnd : Ed4PointWords)
    (c0Lo21 : C0MaddIn) (c1Lo21 : C1MaddIn) (cLo21 eLo21 hLo21 : List (BitVec 32))
    (cr0 : List C0CombRoundIn) (cr1 : List C1CombRoundIn)
    (cr2 : List Core2CombRound) (cr3 : List Core3CombRound)
    (zf : List (BitVec 32))
    (m19 f019 g019 : BitVec 32) (f19 g19 d19 e19 : List (BitVec 32))
    (sg0 : List C0SgRoundIn) (sg1 : List C1SgRoundIn)
    (sg2 : List (BitVec 32 × BitVec 32)) (sg3 : List Core3SgRound)
    (m20 f020 g020 u20 v20 q20 r20 : BitVec 32)
    (d20 : List (BitVec 32)) (fSign : BitVec 32) (dFrz pSubD zInv : List (BitVec 32))
    (xRaw yRaw xFrz yFrz encR : List (BitVec 32))
    (hbs : bs = c2BuildCombWords rWords)
    (hidx21 : idx21 = ed4CombIdx bs 1 21)
    (hymx : ymx21 = coreTblWords 0 1 idx21)
    (hypx : ypx21 = coreTblWords 1 1 idx21)
    (he21 : e21 = pfSub8 ypx21 ymx21)
    (hh21 : h21 = pfAdd8 ypx21 ymx21)
    (hxI : xInit = reduce512_8 (win4Mul16 c0TwoWords e21))
    (hyI : yInit = reduce512_8 (win4Mul16 c1TwoWords h21))
    (htI : tInit = reduce512_8 (win4Mul16 e21 h21))
    (hpI : pInit = ⟨xInit, yInit, [4#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32], tInit⟩)
    (hidxLo : idxLo21 = ed4CombIdx bs 0 21)
    (hnegLo : negLo21 = c2CmdNeg bs 0 21)
    (hm21 : ed4StepMadd 0 idxLo21 negLo21 pInit = (p21, c0Lo21, c1Lo21, cLo21, eLo21, hLo21))
    (hcl : ed4CombLoop bs 21 p21 = (pEnd, cr0, cr1, cr2, cr3))
    (hzf : zf = c2FoldZ pEnd.Z)
    (hSg : ed4SgLoop 19 0xffffffff#32 0xffffffed#32 (zf.getD 0 0#32)
      (p25519Words ++ [0#32]) (zf ++ [0#32]) c0ZeroWords c2ConstInv2Words =
      ((m19, f019, g019, f19, g19, d19, e19), sg0, sg1, sg2, sg3))
    (hMat20 : c2SwarRoundMat true m19 f019 g019 = (m20, f020, g020, u20, v20, q20, r20))
    (hd20 : d20 = sgUpdateDeBv u20 v20 d19 e19)
    (hfSign : fSign = (sgUpdateFg u20 v20 (f19.take 3) (g19.take 3)).getLastD 0#32)
    (hdFrz : dFrz = feFreeze8 d20)
    (hpSubD : pSubD = pfSub8 p25519Words dFrz)
    (hzInv : zInv = cswap8 (fSign.sshiftRight 31) dFrz pSubD)
    (hxRaw : xRaw = reduce512_8 (win4Mul16 pEnd.X zInv))
    (hyRaw : yRaw = reduce512_8 (win4Mul16 pEnd.Y zInv))
    (hxFrz : xFrz = feFreeze8 xRaw)
    (hyFrz : yFrz = feFreeze8 yRaw)
    (hencR : encR = yFrz.take 7 ++ [yFrz.getD 7 0#32 ||| (xFrz.getD 0 0#32 <<< 31)]) :
    ed4BuildWitnesses rWords =
      { c0 := ⟨rWords, idx21, ypx21, c0Lo21, cr0, c2ConstInv2Words,
          sg0 ++ [⟨u20, v20, c0ZeroWords⟩], zInv⟩
        c1 := ⟨idx21, ymx21, c1Lo21, cr1, c2ConstInv2Words, sg1, zInv⟩
        c2 := ⟨rWords, cLo21, cr2, sg2, fSign, d20, xRaw, yRaw⟩
        c3 := ⟨e21, h21, idxLo21, negLo21, cr3, zf, sg3, u20, v20⟩
        encR := encR } := by
  unfold ed4BuildWitnesses
  extract_lets bs' idx21' ymx21' ypx21' e21' h21' xInit' yInit' zInit' tInit' pInit' idxLo' negLo'
  have ebs : bs' = bs := hbs.symm
  have eidx21 : idx21' = idx21 := by dsimp only [idx21']; rw [ebs, ← hidx21]
  have eymx : ymx21' = ymx21 := by dsimp only [ymx21']; rw [eidx21, ← hymx]
  have eypx : ypx21' = ypx21 := by dsimp only [ypx21']; rw [eidx21, ← hypx]
  have ee21 : e21' = e21 := by dsimp only [e21']; rw [eypx, eymx, ← he21]
  have eh21 : h21' = h21 := by dsimp only [h21']; rw [eypx, eymx, ← hh21]
  have exI : xInit' = xInit := by dsimp only [xInit']; rw [ee21, ← hxI]
  have eyI : yInit' = yInit := by dsimp only [yInit']; rw [eh21, ← hyI]
  have etI : tInit' = tInit := by dsimp only [tInit']; rw [ee21, eh21, ← htI]
  have epI : pInit' = pInit := by dsimp only [pInit', zInit']; rw [exI, eyI, etI, ← hpI]
  have eidxLo : idxLo' = idxLo21 := by dsimp only [idxLo']; rw [ebs, ← hidxLo]
  have enegLo : negLo' = negLo21 := by dsimp only [negLo']; rw [ebs, ← hnegLo]
  rw [eidxLo, enegLo, epI, hm21]
  simp only []
  rw [ebs, hcl]
  simp only []
  rw [← hzf, hSg]
  simp only []
  rw [hMat20]
  simp only []
  rw [← hd20, ← hfSign, ← hdFrz, ← hpSubD, ← hzInv, ← hxRaw, ← hyRaw, ← hxFrz, ← hyFrz, ← hencR,
    eidx21, eypx, eymx, ee21, eh21]

/-- **Headline (`ed4BuildWitnesses_valid_and_spec`):**
For ANY 8-word little-endian scalar `rWords` (`r < 2^256`, unrestricted), the synchronized 4-core
witness bundle `b := ed4BuildWitnesses rWords` satisfies:
1. All 4 core witness validity predicates (`b.c0.Valid`, `b.c1.Valid`, `b.c2.Valid`, `b.c3.Valid`),
2. `c2CmdNeg (c2BuildCombWords rWords) 1 21 = false` (Phase 2a sign is unconditionally `+`), and
3. **`b.encR = edScalarmultBaseSpecWords rWords`** (exact RFC 8032 `[r]B` encoding)! -/
theorem ed4BuildWitnesses_valid_and_spec (rWords : List (BitVec 32)) (hr : rWords.length = 8) :
    let b := ed4BuildWitnesses rWords
    b.c0.Valid ∧ b.c1.Valid ∧ b.c2.Valid ∧ b.c3.Valid ∧
    c2CmdNeg (c2BuildCombWords rWords) 1 21 = false ∧
    b.encR = edScalarmultBaseSpecWords rWords := by
  have hVb : edPointBase.Valid := (Ed25519_1Bio.edBasePow2_valid_equiv 0).1
  have hrLt : limbs32Val rWords < 2 ^ 256 := by
    have := limbs32Val_lt_pow rWords; rw [hr] at this; exact this
  have ⟨hbsLen, hbsVal⟩ := c2BuildCombWords_exact rWords hr
  have ⟨hHorner, hNeg21⟩ := ed4Comb2x6_reconstruct_all256 (limbs32Val rWords) hrLt
  have hNeg21' : c2CmdNeg (c2BuildCombWords rWords) 1 21 = false := by
    unfold c2CmdNeg; rw [hbsVal]; exact hNeg21
  obtain ⟨bs, hbs⟩ : ∃ x, x = c2BuildCombWords rWords := ⟨_, rfl⟩
  obtain ⟨idx21, hidx21⟩ : ∃ x, x = ed4CombIdx bs 1 21 := ⟨_, rfl⟩
  obtain ⟨ymx21, hymx⟩ : ∃ x, x = coreTblWords 0 1 idx21 := ⟨_, rfl⟩
  obtain ⟨ypx21, hypx⟩ : ∃ x, x = coreTblWords 1 1 idx21 := ⟨_, rfl⟩
  obtain ⟨e21, he21⟩ : ∃ x, x = pfSub8 ypx21 ymx21 := ⟨_, rfl⟩
  obtain ⟨h21, hh21⟩ : ∃ x, x = pfAdd8 ypx21 ymx21 := ⟨_, rfl⟩
  obtain ⟨xInit, hxI⟩ : ∃ x, x = reduce512_8 (win4Mul16 c0TwoWords e21) := ⟨_, rfl⟩
  obtain ⟨yInit, hyI⟩ : ∃ x, x = reduce512_8 (win4Mul16 c1TwoWords h21) := ⟨_, rfl⟩
  obtain ⟨tInit, htI⟩ : ∃ x, x = reduce512_8 (win4Mul16 e21 h21) := ⟨_, rfl⟩
  let pInit : Ed4PointWords :=
    ⟨xInit, yInit, [4#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32], tInit⟩
  have hymxL : ymx21.length = 8 := hymx ▸ coreTblWords_len 0 1 idx21 rfl
  have hypxL : ypx21.length = 8 := hypx ▸ coreTblWords_len 1 1 idx21 rfl
  have ⟨he21L, he21M⟩ : e21.length = 8 ∧
      limbs32Val e21 % p25519 = feSub (limbs32Val ypx21) (limbs32Val ymx21) :=
    he21.symm ▸ pfSub8_feSub hypxL hymxL
  have ⟨hh21L, hh21M⟩ : h21.length = 8 ∧
      limbs32Val h21 % p25519 = feAdd (limbs32Val ypx21) (limbs32Val ymx21) :=
    hh21.symm ▸ pfAdd8_feAdd hypxL hymxL
  have ⟨hxIL, hxIM⟩ : xInit.length = 8 ∧
      limbs32Val xInit % p25519 = feMul (limbs32Val c0TwoWords) (limbs32Val e21) :=
    hxI.symm ▸ feMul8_feMul (a := c0TwoWords) (by decide) he21L
  have ⟨hyIL, hyIM⟩ : yInit.length = 8 ∧
      limbs32Val yInit % p25519 = feMul (limbs32Val c1TwoWords) (limbs32Val h21) :=
    hyI.symm ▸ feMul8_feMul (a := c1TwoWords) (by decide) hh21L
  have ⟨htIL, htIM⟩ : tInit.length = 8 ∧
      limbs32Val tInit % p25519 = feMul (limbs32Val e21) (limbs32Val h21) :=
    htI.symm ▸ feMul8_feMul he21L hh21L
  have hpInitW : pInit.Valid := ⟨hxIL, hyIL, rfl, htIL⟩
  have ⟨hQ21V, hQ21E⟩ := ed4CombPoint_valid_equiv 1 idx21
  have hNiels21 := ed4_rodata_niels_matches 1 idx21
  simp only [Ed25519_1Bio.nielsMatchesPointB, ed4RodataNiels, Bool.and_eq_true,
    beq_iff_eq] at hNiels21
  have hInitEd := edCombInit_valid_equiv hQ21V hNiels21.1.1.2 hNiels21.1.2
    (X := limbs32Val pInit.X) (Y := limbs32Val pInit.Y)
    (Z := limbs32Val pInit.Z) (T := limbs32Val pInit.T)
    (by
      change limbs32Val xInit % p25519 = _
      rw [hxIM]; simp only [c0TwoWords, limbs32Val, feAdd, feMul]
      have h2 : (2#32 : BitVec 32).toNat = 2 := rfl
      rw [h2, show (0#32 : BitVec 32).toNat = 0 from rfl]; simp only [Nat.mul_zero, Nat.add_zero]
      rw [Nat.mul_mod, he21M, Nat.mod_eq_of_lt (by unfold p25519; omega : 2 < p25519),
        Nat.two_mul, hymx, hypx])
    (by
      change limbs32Val yInit % p25519 = _
      rw [hyIM]; simp only [c1TwoWords, limbs32Val, feAdd, feMul]
      have h2 : (2#32 : BitVec 32).toNat = 2 := rfl
      rw [h2, show (0#32 : BitVec 32).toNat = 0 from rfl]; simp only [Nat.mul_zero, Nat.add_zero]
      rw [Nat.mul_mod, hh21M, Nat.mod_eq_of_lt (by unfold p25519; omega : 2 < p25519),
        Nat.two_mul, hymx, hypx]; rfl)
    (by
      simp only [pInit, limbs32Val, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by unfold p25519; omega))
    (by
      change limbs32Val tInit % p25519 = _
      rw [htIM]; unfold feMul
      rw [Nat.mul_mod, he21M, hh21M, hymx, hypx])
  have hInitZ : pInit.toExtPoint.Equiv (edZMul (combDigit 6 22 (limbs32Val bs) 1 21) edPointBase) :=
    by
    have hD21 : combDigit 6 22 (limbs32Val bs) 1 21 = combTableVal 6 22 1 idx21.val := by
      unfold combDigit; rw [hidx21]; dsimp only [ed4CombIdx]
      have hneg : (combDecodeCmd 6 (combExtractBits 6 22 (limbs32Val bs) 1 21)).1 = false := by
        simpa only [c2CmdNeg, ← hbs, Fin.val_one] using hNeg21'
      rw [hneg]; rfl
    rw [hD21]
    exact extPointEquiv_trans hQ21V hInitEd.2 hQ21E
  obtain ⟨idxLo21, hidxLo⟩ : ∃ x, x = ed4CombIdx bs 0 21 := ⟨_, rfl⟩
  obtain ⟨negLo21, hnegLo⟩ : ∃ x, x = c2CmdNeg bs 0 21 := ⟨_, rfl⟩
  have hM21 := ed4StepMadd_valid_equiv 0 idxLo21 negLo21 hpInitW hInitEd.1
  rcases hm21 : ed4StepMadd 0 idxLo21 negLo21 pInit with
    ⟨p21, c0Lo21, c1Lo21, cLo21, eLo21, hLo21⟩
  rw [hm21] at hM21
  rcases hM21 with ⟨hp21W, hc0Lo21V, hc1Lo21V, hcLo21L, _, _, hp21V, hp21E, hp21Ztop⟩
  have ⟨hQ21LoV, hQ21LoE⟩ := ed4CombDigit_equiv bs 0 21
  rw [← hidxLo, ← hnegLo] at hQ21LoV hQ21LoE
  have hp21Z : p21.toExtPoint.Equiv
      (edZMul (combDigit 6 22 (limbs32Val bs) 1 21 + combDigit 6 22 (limbs32Val bs) 0 21)
        edPointBase) :=
    extPointEquiv_trans (edPointAdd_valid (edZMul_valid hVb _) (edZMul_valid hVb _))
      (extPointEquiv_trans (edPointAdd_valid hInitEd.1 hQ21LoV) hp21E
        (edPointAdd_congr hInitEd.1 (edZMul_valid hVb _) hQ21LoV (edZMul_valid hVb _)
          hInitZ hQ21LoE))
      (extPointEquiv_symm (edZMul_add_pub hVb _ _))
  have hComb := ed4CombLoop_valid_equiv bs 21 p21
    (combDigit 6 22 (limbs32Val bs) 1 21 + combDigit 6 22 (limbs32Val bs) 0 21)
    hp21W hp21V hp21Z hp21Ztop
  rcases hcl : ed4CombLoop bs 21 p21 with ⟨pEnd, cr0, cr1, cr2, cr3⟩
  rw [hcl] at hComb
  rcases hComb with ⟨hpEndW, hpEndV, hpEndE, hpEndZtop, hcr0L, hcr0V, hcr1L, hcr1V, hcr2L, hcr2V,
    hcr3L, hcr3V⟩
  have hHornerEq : combHornerAux 6 22 (limbs32Val bs) 21
      (combDigit 6 22 (limbs32Val bs) 1 21 + combDigit 6 22 (limbs32Val bs) 0 21) =
      (oddAdjustL (limbs32Val rWords) : Int) := by
    have h1 : combHorner 6 22 (limbs32Val bs) =
        combHornerAux 6 22 (limbs32Val bs) 21
          (combDigit 6 22 (limbs32Val bs) 1 21 + combDigit 6 22 (limbs32Val bs) 0 21) := by
      simp [combHorner, combHornerAux]
    rw [← h1, hbs, hbsVal, hHorner]
  rw [hHornerEq] at hpEndE
  have hpEndSpec : pEnd.toExtPoint.Equiv (edScalarmultBase (limbs32Val rWords)) :=
    extPointEquiv_trans (edZMul_valid hVb _) hpEndE (edZMul_oddAdjustL_equiv_all256 hrLt)
  obtain ⟨zf, hzf⟩ : ∃ x, x = c2FoldZ pEnd.Z := ⟨_, rfl⟩
  rcases hSg : ed4SgLoop 19 0xffffffff#32 0xffffffed#32 (zf.getD 0 0#32)
      (p25519Words ++ [0#32]) (zf ++ [0#32]) c0ZeroWords c2ConstInv2Words with
    ⟨⟨m19, f019, g019, f19, g19, d19, e19⟩, sg0, sg1, sg2, sg3⟩
  rcases hMat20 : c2SwarRoundMat true m19 f019 g019 with ⟨m20, f020, g020, u20, v20, q20, r20⟩
  have hP4 := ed4Phase4_exact hpEndW.2.2.1 hpEndZtop hpEndV.2 zf hzf
    m19 f019 g019 f19 g19 d19 e19 sg0 sg1 sg2 sg3 hSg m20 f020 g020 u20 v20 q20 r20 hMat20
  rcases hP4 with ⟨hzfL, hsg0L, hsg0V, hsg1L, hsg1V, hsg2L, hsg3L, hd20L, hzInvL, hzInvEq⟩
  obtain ⟨d20, hd20⟩ : ∃ x, x = sgUpdateDeBv u20 v20 d19 e19 := ⟨_, rfl⟩
  obtain ⟨fSign, hfSign⟩ : ∃ x, x = (sgUpdateFg u20 v20 (f19.take 3) (g19.take 3)).getLastD 0#32 :=
    ⟨_, rfl⟩
  obtain ⟨dFrz, hdFrz⟩ : ∃ x, x = feFreeze8 d20 := ⟨_, rfl⟩
  obtain ⟨pSubD, hpSubD⟩ : ∃ x, x = pfSub8 p25519Words dFrz := ⟨_, rfl⟩
  obtain ⟨zInv, hzInv⟩ : ∃ x, x = cswap8 (fSign.sshiftRight 31) dFrz pSubD := ⟨_, rfl⟩
  rw [← hd20] at hd20L hzInvL hzInvEq
  rw [← hfSign, ← hdFrz, ← hpSubD, ← hzInv] at hzInvL hzInvEq
  obtain ⟨xRaw, hxRaw⟩ : ∃ x, x = reduce512_8 (win4Mul16 pEnd.X zInv) := ⟨_, rfl⟩
  obtain ⟨yRaw, hyRaw⟩ : ∃ x, x = reduce512_8 (win4Mul16 pEnd.Y zInv) := ⟨_, rfl⟩
  obtain ⟨xFrz, hxFrz⟩ : ∃ x, x = feFreeze8 xRaw := ⟨_, rfl⟩
  obtain ⟨yFrz, hyFrz⟩ : ∃ x, x = feFreeze8 yRaw := ⟨_, rfl⟩
  obtain ⟨encR, hencR⟩ : ∃ x, x = yFrz.take 7 ++ [yFrz.getD 7 0#32 ||| (xFrz.getD 0 0#32 <<< 31)] :=
    ⟨_, rfl⟩
  have ⟨hxRawL, hxRawM⟩ : xRaw.length = 8 ∧
      limbs32Val xRaw % p25519 = feMul (limbs32Val pEnd.X) (limbs32Val zInv) :=
    hxRaw.symm ▸ feMul8_mod hpEndW.1 hzInvL
  have ⟨hyRawL, hyRawM⟩ : yRaw.length = 8 ∧
      limbs32Val yRaw % p25519 = feMul (limbs32Val pEnd.Y) (limbs32Val zInv) :=
    hyRaw.symm ▸ feMul8_mod hpEndW.2.1 hzInvL
  have ⟨hxFrzL, hxFrzV⟩ : xFrz.length = 8 ∧ limbs32Val xFrz = limbs32Val xRaw % p25519 :=
    hxFrz.symm ▸ feFreeze8_exact hxRawL
  have ⟨hyFrzL, hyFrzV⟩ : yFrz.length = 8 ∧ limbs32Val yFrz = limbs32Val yRaw % p25519 :=
    hyFrz.symm ▸ feFreeze8_exact hyRawL
  have hEncLen : encR.length = 8 := by rw [hencR]; simp [hyFrzL]
  have hEncVal : limbs32Val encR = limbs32Val yFrz + (limbs32Val xFrz % 2) * 2 ^ 255 := by
    rw [hencR]
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, hyf⟩ := c2ListEq8 hyFrzL
    rw [hyf]
    rcases hxf : xFrz with _ | ⟨x0, xrest⟩; · rw [hxf] at hxFrzL; simp at hxFrzL
    have hSplitY : ∀ w : BitVec 32,
        limbs32Val [y0, y1, y2, y3, y4, y5, y6, w] =
          limbs32Val [y0, y1, y2, y3, y4, y5, y6] + 2 ^ 224 * w.toNat := fun w => by
      have h7 : ([y0, y1, y2, y3, y4, y5, y6] : List (BitVec 32)).length = 7 := rfl
      have heq : [y0, y1, y2, y3, y4, y5, y6, w] = [y0, y1, y2, y3, y4, y5, y6] ++ [w] := rfl
      rw [heq, X25519_1Bio.limbs32Val_append, h7]
      simp only [limbs32Val, Nat.mul_zero, Nat.add_zero]
    have hyLtP : limbs32Val [y0, y1, y2, y3, y4, y5, y6, y7] < p25519 := by
      rw [← hyf, hyFrzV]; exact Nat.mod_lt _ p25519_pos
    have hy7Lt : y7.toNat < 2 ^ 31 := by
      rw [hSplitY] at hyLtP; have hp : p25519 = 2 ^ 255 - 19 := rfl; omega
    have hor := bv32_or_shl31_toNat y7 x0 hy7Lt
    have hxMod2 : limbs32Val (x0 :: xrest) % 2 = x0.toNat % 2 := by simp [limbs32Val]; omega
    have hApp : [y0, y1, y2, y3, y4, y5, y6, y7].take 7 ++
        [[y0, y1, y2, y3, y4, y5, y6, y7].getD 7 0#32 ||| ((x0 :: xrest).getD 0 0#32 <<< 31)] =
        [y0, y1, y2, y3, y4, y5, y6, y7 ||| (x0 <<< 31)] := rfl
    rw [hApp, hSplitY, hSplitY, hor, hxMod2]
    omega
  have hEncSpec := ed4Phase5_encode_eq_spec rWords encR
    hpEndV hpEndSpec hzInvEq
    (by
      rw [hxFrzV, hxRawM]; simp only [Ed4PointWords.toExtPoint]
      exact feMul_mod_left _ _)
    (by
      rw [hyFrzV, hyRawM]; simp only [Ed4PointWords.toExtPoint]
      exact feMul_mod_left _ _)
    hEncLen hEncVal
  have hUnf := ed4BuildWitnesses_unfold rWords bs idx21 idxLo21 negLo21
    ymx21 ypx21 e21 h21 xInit yInit tInit pInit p21 pEnd
    c0Lo21 c1Lo21 cLo21 eLo21 hLo21 cr0 cr1 cr2 cr3 zf
    m19 f019 g019 f19 g19 d19 e19 sg0 sg1 sg2 sg3 m20 f020 g020 u20 v20 q20 r20
    d20 fSign dFrz pSubD zInv xRaw yRaw xFrz yFrz encR
    hbs hidx21 hymx hypx he21 hh21 hxI hyI htI rfl hidxLo hnegLo hm21 hcl hzf
    hSg hMat20 hd20 hfSign hdFrz hpSubD hzInv hxRaw hyRaw hxFrz hyFrz hencR
  rw [hUnf]
  dsimp only
  refine ⟨⟨hr, hypxL, hc0Lo21V, hcr0L, hcr0V, c2ConstInv2Words_len, by simp [hsg0L], ?_, hzInvL⟩,
    ⟨hymxL, hc1Lo21V, hcr1L, hcr1V, c2ConstInv2Words_len, hsg1L, hsg1V, hzInvL⟩,
    ⟨hr, hcLo21L, hcr2L, hcr2V, hsg2L, hd20L, hxRawL, hyRawL⟩,
    ⟨he21L, hh21L, hcr3L, hcr3V, hzfL, hsg3L⟩,
    hNeg21', hEncSpec⟩
  intro r hrm
  rcases List.mem_append.mp hrm with h1 | h2
  · exact hsg0V r h1
  · simp only [List.mem_singleton] at h2; rw [h2]; rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

