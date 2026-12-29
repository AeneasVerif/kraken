/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.SafeGcdBound
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.SafeGcdDivsteps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.SafeGcdFg
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.SafeGcdDe

/-!
# Verified Shared 600-Step SafeGCD Driver (`sg_update_de_sel` & `run_safegcd`, `0x0594..0x0612`)

Exact constant-time `XyzzRun` specification for:
1. `sg_update_de_sel` (`0x0594..0x059a`): dispatches via `244(sp)` (`mod_sel`) to
   `sg_update_de_p` (`563` steps) or `sg_update_de_n` (`530` steps).
2. `run_safegcd(a0 = mod_sel)` (`0x059c..0x0612`, 20 × 30 = 600 steps):
   for `M = if modN then n256 else p256`, `0 < g0 < M`, initial `f = M` (`964..971`),
   `g = g0` (`955..962`), `e_sg = e0` (`990..997`), `f0.entries = []`, and `sp = 0x0eec#32`:
   - Returns with `f0.entries = []`, `F123Eq`, `ra`, `sp`, and all memory outside
     `[955, 1007) ∪ {1016}` preserved (preserving `X_mont` at `1007..1014` and `start_cycle` at
     `1015`!).
   - Produces `d_new` at `998..1005` (`172(sp)`) and top sign word `x15 = f_sign` such that
     `(f600 = 1 ∧ x15 = 0#32) ∨ (f600 = -1 ∧ x15 = 0xffffffff#32)` and
     `(xyzzWordsVal (memReadWords fs'.mem 998 8) : Int) % (M : Int) =
       (mat600.v * (e0 : Int)) % (M : Int)` for `divstep2Iter 600 1 M g0 = (d600, f600, 0, mat600)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Pure Signed-Limb & Batch Algebra Helpers -/

private theorem memSignedVal_of_zero_top {m : BitVec 10 → BitVec 32} {base n : Nat}
    (htop : m (BitVec.ofNat 10 (base + n)) = 0#32) :
    memSignedVal m base n = (xyzzWordsVal (memReadWords m base n) : Int) := by
  unfold memSignedVal
  rw [htop, BitVec.toInt_zero, Int.mul_zero, Int.add_zero]

private theorem memSignedVal_shrink {m : BitVec 10 → BitVec 32} {base n1 n2 : Nat}
    (hle : n2 ≤ n1)
    (hlo : -(2 ^ (32 * (n2 + 1) - 1) : Int) ≤ memSignedVal m base n1)
    (hhi : memSignedVal m base n1 < (2 ^ (32 * (n2 + 1) - 1) : Int)) :
    memSignedVal m base n2 = memSignedVal m base n1 := by
  have hMod : ∀ k : Nat, k ≤ n1 →
      memSignedVal m base k % (2 ^ (32 * (k + 1)) : Int) =
        memSignedVal m base n1 % (2 ^ (32 * (k + 1)) : Int) := by
    intro k hk
    have hsplit : ∀ (base' a b : Nat),
        xyzzWordsVal (memReadWords m base' (a + b)) =
          xyzzWordsVal (memReadWords m base' a) +
            2 ^ (32 * a) * xyzzWordsVal (memReadWords m (base' + a) b) := by
      intro base' a b
      induction a generalizing base' with
      | zero => simp [memReadWords, xyzzWordsVal]
      | succ j ih =>
        have h1 : xyzzWordsVal (memReadWords m base' (j + 1 + b)) =
            (m (BitVec.ofNat 10 base')).toNat + 2 ^ 32 * xyzzWordsVal (memReadWords m (base' +
              1) (j + b)) := by
          rw [show j + 1 + b = (j + b) + 1 by omega]; rfl
        have h2 : xyzzWordsVal (memReadWords m base' (j + 1)) =
            (m (BitVec.ofNat 10 base')).toNat + 2 ^ 32 * xyzzWordsVal (memReadWords m (base' +
              1) j) := rfl
        rw [h1, h2, ih (base' + 1), Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc,
          ← Nat.pow_add, show 32 + 32 * j = 32 * (j + 1) by omega,
          show base' + 1 + j = base' + (j + 1) by omega]
    by_cases heq : k = n1
    · subst heq; rfl
    · have hlt : k + 1 ≤ n1 := by omega
      have hsub : n1 = (k + 1) + (n1 - (k + 1)) := by omega
      unfold memSignedVal
      have htopK : (m (BitVec.ofNat 10 (base + k))).toInt % (2 ^ 32 : Int) =
          ((m (BitVec.ofNat 10 (base + k))).toNat : Int) % (2 ^ 32 : Int) := by
        have hi := (m (BitVec.ofNat 10 (base + k))).toInt_eq_toNat_cond
        have hlt32 := (m (BitVec.ofNat 10 (base + k))).isLt
        omega
      have hk1 : xyzzWordsVal (memReadWords m base (k + 1)) =
          xyzzWordsVal (memReadWords m base k) +
            2 ^ (32 * k) * (m (BitVec.ofNat 10 (base + k))).toNat := by
        have := hsplit base k 1
        simpa [memReadWords, xyzzWordsVal] using this
      have hn1s : xyzzWordsVal (memReadWords m base n1) =
          xyzzWordsVal (memReadWords m base (k + 1)) +
            2 ^ (32 * (k + 1)) * xyzzWordsVal (memReadWords m (base + (k + 1)) (n1 - (k + 1))) := by
        conv => lhs; rw [hsub, hsplit base]
      have hpowDvd : (2 ^ (32 * (k + 1)) : Int) ∣ (2 ^ (32 * n1) : Int) := by
        have : (2 ^ (32 * n1) : Int) = (2 ^ (32 * (k + 1)) : Int) * (2 ^ (32 * (n1 - (k +
          1))) : Int) := by
          rw [← Int.pow_add]; congr 1; omega
        exact ⟨2 ^ (32 * (n1 - (k + 1))), this⟩
      rcases hpowDvd with ⟨q1, hq1⟩
      rw [hn1s, hk1, Int.natCast_add, Int.natCast_mul, Int.natCast_add, Int.natCast_mul, hq1]
      have h32k : ((2 ^ (32 * k) : Nat) : Int) = (2 ^ (32 * k) : Int) := by
        rw [Int.natCast_pow]; rfl
      have h32k1 : ((2 ^ (32 * (k + 1)) : Nat) : Int) = (2 ^ (32 * (k + 1)) : Int) := by
        rw [Int.natCast_pow]; rfl
      rw [h32k, h32k1]
      have hDiff : ((xyzzWordsVal (memReadWords m base k) : Int) +
            (2 ^ (32 * k) : Int) * ((m (BitVec.ofNat 10 (base + k))).toNat : Int) +
            (2 ^ (32 * (k + 1)) : Int) * (xyzzWordsVal (memReadWords m (base + (k + 1)) (n1 - (k +
              1))) : Int) +
            (2 ^ (32 * (k + 1)) : Int) * q1 * (m (BitVec.ofNat 10 (base + n1))).toInt) %
            (2 ^ (32 * (k + 1)) : Int) =
          ((xyzzWordsVal (memReadWords m base k) : Int) +
            (2 ^ (32 * k) : Int) * ((m (BitVec.ofNat 10 (base + k))).toNat : Int)) %
            (2 ^ (32 * (k + 1)) : Int) := by
        rw [show (xyzzWordsVal (memReadWords m base k) : Int) +
              (2 ^ (32 * k) : Int) * ((m (BitVec.ofNat 10 (base + k))).toNat : Int) +
              (2 ^ (32 * (k + 1)) : Int) * (xyzzWordsVal (memReadWords m (base + (k + 1)) (n1 -
                (k + 1))) : Int) +
              (2 ^ (32 * (k + 1)) : Int) * q1 * (m (BitVec.ofNat 10 (base + n1))).toInt =
            ((xyzzWordsVal (memReadWords m base k) : Int) +
              (2 ^ (32 * k) : Int) * ((m (BitVec.ofNat 10 (base + k))).toNat : Int)) +
              (2 ^ (32 * (k + 1)) : Int) *
                ((xyzzWordsVal (memReadWords m (base + (k + 1)) (n1 - (k + 1))) : Int) +
                  q1 * (m (BitVec.ofNat 10 (base + n1))).toInt) by grind,
          Int.add_mul_emod_self_left]
      rw [hDiff]
      have hTopDvd : (2 ^ 32 : Int) ∣
          ((m (BitVec.ofNat 10 (base + k))).toInt - ((m (BitVec.ofNat 10 (base +
            k))).toNat : Int)) :=
        Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, htopK, Int.sub_self, Int.zero_emod])
      rcases hTopDvd with ⟨qt, hqt⟩
      have hEqT : (m (BitVec.ofNat 10 (base + k))).toInt =
          ((m (BitVec.ofNat 10 (base + k))).toNat : Int) + (2 ^ 32 : Int) * qt := by omega
      rw [hEqT, Int.mul_add, ← Int.add_assoc, ← Int.mul_assoc, ← Int.pow_add,
        show 32 * k + 32 = 32 * (k + 1) by omega, Int.add_mul_emod_self_left]
  have hModEq := hMod n2 hle
  have hBounds2 : -(2 ^ (32 * (n2 + 1) - 1) : Int) ≤ memSignedVal m base n2 ∧
      memSignedVal m base n2 < (2 ^ (32 * (n2 + 1) - 1) : Int) := by
    unfold memSignedVal
    have hloLt : (xyzzWordsVal (memReadWords m base n2) : Int) < (2 ^ (32 * n2) : Int) := by
      have hlt := xyzzWordsVal_lt (memReadWords m base n2)
      rw [memReadWords_length] at hlt; exact_mod_cast hlt
    have hloNn : (0 : Int) ≤ (xyzzWordsVal (memReadWords m base n2) : Int) := Int.natCast_nonneg _
    have ht1 := (m (BitVec.ofNat 10 (base + n2))).le_toInt
    have ht2 := (m (BitVec.ofNat 10 (base + n2))).toInt_lt
    have hpow : (2 ^ (32 * (n2 + 1) - 1) : Int) = (2 ^ (32 * n2) : Int) * (2 ^ 31 : Int) := by
      rw [show 32 * (n2 + 1) - 1 = 32 * n2 + 31 by omega, Int.pow_add]
    have hpos : (0 : Int) < (2 ^ (32 * n2) : Int) := Int.pow_pos (by decide)
    rw [hpow]
    constructor
    · have := Int.mul_le_mul_of_nonneg_left ht1 (Int.le_of_lt hpos); grind
    · have :=
        Int.mul_le_mul_of_nonneg_left (show (m (BitVec.ofNat 10 (base + n2))).toInt ≤ 2 ^ 31 -
          1 by omega)
        (Int.le_of_lt hpos)
      grind
  have hpow2 : (2 ^ (32 * (n2 + 1)) : Int) = 2 * (2 ^ (32 * (n2 + 1) - 1) : Int) := by
    conv => lhs; rw [show 32 * (n2 + 1) = (32 * (n2 + 1) - 1) + 1 by omega, Int.pow_succ,
      Int.mul_comm]
  have hdvd : (2 ^ (32 * (n2 + 1)) : Int) ∣ (memSignedVal m base n2 - memSignedVal m base n1) :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hModEq, Int.sub_self, Int.zero_emod])
  rcases hdvd with ⟨q, hq⟩
  have hpos : (0 : Int) < (2 ^ (32 * (n2 + 1) - 1) : Int) := Int.pow_pos (by decide)
  have hq0 : q = 0 := Classical.byContradiction fun hne => by
    have h1 : 1 ≤ q.natAbs := by omega
    have hge : (2 ^ (32 * (n2 + 1)) : Int) ≤ (memSignedVal m base n2 -
      memSignedVal m base n1).natAbs := by
      rw [hq, Int.natAbs_mul, show (2 ^ (32 * (n2 + 1)) : Int).natAbs = 2 ^ (32 * (n2 + 1)) by
        exact_mod_cast Int.natAbs_natCast (2 ^ (32 * (n2 + 1)))]
      have hm := Nat.mul_le_mul_left (2 ^ (32 * (n2 + 1))) h1
      rw [Nat.mul_one] at hm
      exact_mod_cast hm
    omega
  rw [hq0, Int.mul_zero] at hq
  omega

private theorem memSignedVal_top_of_pm1 {m : BitVec 10 → BitVec 32} {base n : Nat}
    (hn : 1 ≤ n) (hpm : memSignedVal m base n = 1 ∨ memSignedVal m base n = -1) :
    (memSignedVal m base n = 1 ∧ m (BitVec.ofNat 10 (base + n)) = 0#32) ∨
    (memSignedVal m base n = -1 ∧ m (BitVec.ofNat 10 (base + n)) = 0xffffffff#32) := by
  have hloLt : (xyzzWordsVal (memReadWords m base n) : Int) < (2 ^ (32 * n) : Int) := by
    have hlt := xyzzWordsVal_lt (memReadWords m base n)
    rw [memReadWords_length] at hlt; exact_mod_cast hlt
  have hloNn : (0 : Int) ≤ (xyzzWordsVal (memReadWords m base n) : Int) := Int.natCast_nonneg _
  have hpow2 : (2 : Int) ≤ (2 ^ (32 * n) : Int) := by
    have : 2 ≤ 2 ^ (32 * n) :=
      Nat.le_trans (show 2 ≤ 2 ^ 1 by decide) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    exact_mod_cast this
  have hpos : (0 : Int) < (2 ^ (32 * n) : Int) := by omega
  let top := m (BitVec.ofNat 10 (base + n))
  rcases hpm with h1 | hm1
  · refine Or.inl ⟨h1, ?_⟩
    unfold memSignedVal at h1
    change (xyzzWordsVal (memReadWords m base n) : Int) + (2 ^ (32 * n) : Int) * top.toInt = 1 at h1
    have hti0 : top.toInt = 0 := Classical.byContradiction fun hne => by
      rcases Int.lt_or_gt_of_ne hne with hneg | hgt
      · have h := Int.mul_le_mul_of_nonneg_left (show top.toInt ≤ -1 by omega) (Int.le_of_lt hpos)
        rw [Int.mul_neg_one] at h; omega
      · have h :=
          Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ top.toInt by omega) (Int.le_of_lt hpos)
        rw [Int.mul_one] at h; omega
    exact BitVec.eq_of_toInt_eq (by rw [hti0]; rfl)
  · refine Or.inr ⟨hm1, ?_⟩
    unfold memSignedVal at hm1
    change (xyzzWordsVal (memReadWords m base n) : Int) + (2 ^ (32 * n) : Int) * top.toInt =
      -1 at hm1
    have htiM1 : top.toInt = -1 := Classical.byContradiction fun hne => by
      rcases Int.lt_or_gt_of_ne hne with hneg | hgt
      · have h := Int.mul_le_mul_of_nonneg_left (show top.toInt ≤ -2 by omega) (Int.le_of_lt hpos)
        have h2 : (2 ^ (32 * n) : Int) * (-2) = -(2 * (2 ^ (32 * n) : Int)) := by grind
        rw [h2] at h; omega
      · have h :=
          Int.mul_le_mul_of_nonneg_left (show (0 : Int) ≤ top.toInt by omega) (Int.le_of_lt hpos)
        rw [Int.mul_zero] at h; omega
    exact BitVec.eq_of_toInt_eq (by rw [htiM1]; decide)

/-! ## 2. Instruction Sequence (`0x0594..0x0612`), Static Certificate & Traces -/

noncomputable def sgRunPre1Steps : List (Nat × XyzzFastOp) :=
  [ (2, .sw .x10 .x2 0xf4#32), (2, .fifoPush ⟨0, by decide⟩ .x1), (2, .sw .x0 .x2 0x20#32)
  , (2, .sw .x0 .x2 0x44#32), (2, .addi .x10 .x2 0x6c#32) ]

noncomputable def sgRunPre2Steps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x13 .x0 0xffffffff#32), (2, .sw .x13 .x2 0xcc#32)
  , (2, .addi .x13 .x0 0x14#32), (2, .fifoPush ⟨0, by decide⟩ .x13) ]

noncomputable def sgLpA1Steps : List (Nat × XyzzFastOp) :=
  [(2, .lw .x10 .x2 0xcc#32), (2, .lw .x11 .x2 0x24#32), (2, .lw .x12 .x2 0#32)]

noncomputable def sgLpA2Steps : List (Nat × XyzzFastOp) :=
  [ (2, .sw .x10 .x2 0xcc#32), (2, .fifoPush ⟨0, by decide⟩ .x5), (2, .fifoPush ⟨0, by decide⟩ .x6)
  , (2, .fifoPop .x14 ⟨0, by decide⟩), (2, .fifoPop .x13 ⟨0, by decide⟩)
  , (2, .addi .x13 .x13 0xffffffff#32), (4, .srli .x6 .x13 1), (2, .addi .x6 .x6 3#32)
  , (2, .addi .x5 .x0 8#32) ]

noncomputable def sgLpB1Steps : List (Nat × XyzzFastOp) :=
  [ (2, .fifoPush ⟨0, by decide⟩ .x14), (2, .fifoPush ⟨0, by decide⟩ .x13)
  , (2, .fifoPush ⟨0, by decide⟩ .x6), (2, .addi .x10 .x2 0x48#32) ]

noncomputable def sgLpB2Steps : List (Nat × XyzzFastOp) :=
  [(2, .fifoPush ⟨0, by decide⟩ .x15), (2, .addi .x10 .x2 0xac#32)]

noncomputable def sgLpPopSteps : List (Nat × XyzzFastOp) :=
  [ (2, .fifoPop .x8 ⟨0, by decide⟩), (2, .fifoPop .x9 ⟨0, by decide⟩)
  , (2, .fifoPop .x14 ⟨0, by decide⟩), (2, .fifoPop .x13 ⟨0, by decide⟩)
  , (2, .fifoPop .x6 ⟨0, by decide⟩), (2, .fifoPop .x15 ⟨0, by decide⟩) ]

noncomputable def sgLpC1Steps : List (Nat × XyzzFastOp) :=
  [ (2, .fifoPush ⟨0, by decide⟩ .x6), (2, .fifoPush ⟨0, by decide⟩ .x14)
  , (2, .fifoPush ⟨0, by decide⟩ .x13), (2, .add .x10 .x0 .x2) ]

noncomputable def sgLpC2Steps : List (Nat × XyzzFastOp) :=
  [ (2, .fifoPop .x12 ⟨0, by decide⟩), (2, .addi .x12 .x12 1#32)
  , (2, .addi .x10 .x2 0x24#32), (2, .addi .x11 .x2 0x48#32) ]

noncomputable def sgLpC3Steps : List (Nat × XyzzFastOp) :=
  [(2, .addi .x10 .x2 0x6c#32), (2, .addi .x11 .x2 0xac#32)]

noncomputable def sgRunAllSeq : List (Nat × XyzzFastOp) :=
  [(2, .lw .x13 .x2 0xf4#32), (4, .bne .x13 .x0 0x3d2#32), (2, .jal .x0 0x36e#32)] ++
  sgRunPre1Steps ++ [(2, .jal .x1 0xfffffbc0#32)] ++ sgRunPre2Steps ++
  sgLpA1Steps ++ [(2, .jal .x1 0x26e#32)] ++ sgLpA2Steps ++
  [(4, .blt .x6 .x5 6#32), (2, .addi .x6 .x0 8#32)] ++
  sgLpB1Steps ++ [(2, .jal .x1 0x2ba#32)] ++ sgLpB2Steps ++ [(2, .jal .x1 0xffffffb4#32)] ++
  sgLpPopSteps ++ [(2, .beq .x13 .x0 0x22#32)] ++ sgLpC1Steps ++
  [(2, .jal .x1 0x29c#32), (2, .addi .x10 .x2 0x8c#32), (2, .jal .x1 0xffffff98#32)] ++
  sgLpC2Steps ++ [(2, .jal .x1 0xfffffb52#32)] ++ sgLpC3Steps ++
  [(2, .jal .x1 0xfffffb4a#32), (2, .jal .x0 0xffffffa2#32),
   (2, .add .x1 .x0 .x14), (2, .jalr .x0 .x1 0#32)]

private theorem sgRunAllSeq_chk : checkXyzzSeq 0x0594 sgRunAllSeq = true := by decide +kernel

private theorem sgRun_certs :
    checkXyzzStep 0x0594 2 (.lw .x13 .x2 0xf4#32) = true ∧
    checkXyzzStep 0x0596 4 (.bne .x13 .x0 0x3d2#32) = true ∧
    checkXyzzStep 0x059a 2 (.jal .x0 0x36e#32) = true ∧
    checkXyzzBlock 0x059c sgRunPre1Steps = true ∧
    checkXyzzStep 0x05a6 2 (.jal .x1 0xfffffbc0#32) = true ∧
    checkXyzzBlock 0x05a8 sgRunPre2Steps = true ∧
    checkXyzzBlock 0x05b0 sgLpA1Steps = true ∧
    checkXyzzStep 0x05b6 2 (.jal .x1 0x26e#32) = true ∧
    checkXyzzBlock 0x05b8 sgLpA2Steps = true ∧
    checkXyzzStep 0x05cc 4 (.blt .x6 .x5 6#32) = true ∧
    checkXyzzStep 0x05d0 2 (.addi .x6 .x0 8#32) = true ∧
    checkXyzzBlock 0x05d2 sgLpB1Steps = true ∧
    checkXyzzStep 0x05da 2 (.jal .x1 0x2ba#32) = true ∧
    checkXyzzBlock 0x05dc sgLpB2Steps = true ∧
    checkXyzzStep 0x05e0 2 (.jal .x1 0xffffffb4#32) = true ∧
    checkXyzzBlock 0x05e2 sgLpPopSteps = true ∧
    checkXyzzStep 0x05ee 2 (.beq .x13 .x0 0x22#32) = true ∧
    checkXyzzBlock 0x05f0 sgLpC1Steps = true ∧
    checkXyzzStep 0x05f8 2 (.jal .x1 0x29c#32) = true ∧
    checkXyzzStep 0x05fa 2 (.addi .x10 .x2 0x8c#32) = true ∧
    checkXyzzStep 0x05fc 2 (.jal .x1 0xffffff98#32) = true ∧
    checkXyzzBlock 0x05fe sgLpC2Steps = true ∧
    checkXyzzStep 0x0606 2 (.jal .x1 0xfffffb52#32) = true ∧
    checkXyzzBlock 0x0608 sgLpC3Steps = true ∧
    checkXyzzStep 0x060c 2 (.jal .x1 0xfffffb4a#32) = true ∧
    checkXyzzStep 0x060e 2 (.jal .x0 0xffffffa2#32) = true ∧
    checkXyzzStep 0x0610 2 (.add .x1 .x0 .x14) = true ∧
    checkXyzzStep 0x0612 2 (.jalr .x0 .x1 0#32) = true := by
  have h0 : checkXyzzSeq 0x0594 (sgRunAllSeq.drop 0) = true := sgRunAllSeq_chk
  have ⟨s0, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .lw .x13 .x2 0xf4#32) (pc' :=
    0x0596) h0 rfl rfl
  have ⟨s1, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .bne .x13 .x0 0x3d2#32) (pc' :=
    0x059a) r rfl rfl
  have ⟨s2, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x0 0x36e#32) (pc' :=
    0x059c) r rfl rfl
  have ⟨bP1, r⟩ := checkXyzzSeq_split_drop (n := 5) (pc' := 0x05a6) r rfl
  have ⟨jZ, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffbc0#32) (pc' :=
    0x05a8) r rfl rfl
  have ⟨bP2, r⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x05b0) r rfl
  have ⟨bA1, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x05b6) r rfl
  have ⟨jD, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x26e#32) (pc' :=
    0x05b8) r rfl rfl
  have ⟨bA2, r⟩ := checkXyzzSeq_split_drop (n := 9) (pc' := 0x05cc) r rfl
  have ⟨sBl, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .blt .x6 .x5 6#32) (pc' :=
    0x05d0) r rfl rfl
  have ⟨sL8, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .addi .x6 .x0 8#32) (pc' :=
    0x05d2) r rfl rfl
  have ⟨bB1, r⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x05da) r rfl
  have ⟨jF1, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x2ba#32) (pc' :=
    0x05dc) r rfl rfl
  have ⟨bB2, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x05e0) r rfl
  have ⟨jD1, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xffffffb4#32) (pc' :=
    0x05e2) r rfl rfl
  have ⟨bPp, r⟩ := checkXyzzSeq_split_drop (n := 6) (pc' := 0x05ee) r rfl
  have ⟨sBq, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .beq .x13 .x0 0x22#32) (pc' :=
    0x05f0) r rfl rfl
  have ⟨bC1, r⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x05f8) r rfl
  have ⟨jF2, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x29c#32) (pc' :=
    0x05fa) r rfl rfl
  have ⟨sAe, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .addi .x10 .x2 0x8c#32) (pc' :=
    0x05fc) r rfl rfl
  have ⟨jD2, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xffffff98#32) (pc' :=
    0x05fe) r rfl rfl
  have ⟨bC2, r⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x0606) r rfl
  have ⟨jCw, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffb52#32) (pc' :=
    0x0608) r rfl rfl
  have ⟨bC3, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x060c) r rfl
  have ⟨jC8, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffb4a#32) (pc' :=
    0x060e) r rfl rfl
  have ⟨sJL, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x0 0xffffffa2#32) (pc' :=
    0x0610) r rfl rfl
  have ⟨sMv, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .add .x1 .x0 .x14) (pc' :=
    0x0612) r rfl rfl
  have ⟨sRt, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jalr .x0 .x1 0#32) (pc' :=
    0x0614) r rfl rfl
  exact ⟨s0, s1, s2, checkXyzzBlock_of_seq bP1 (by decide), jZ,
    checkXyzzBlock_of_seq bP2 (by decide),
    checkXyzzBlock_of_seq bA1 (by decide), jD, checkXyzzBlock_of_seq bA2 (by decide), sBl, sL8,
    checkXyzzBlock_of_seq bB1 (by decide), jF1, checkXyzzBlock_of_seq bB2 (by decide), jD1,
    checkXyzzBlock_of_seq bPp (by decide), sBq, checkXyzzBlock_of_seq bC1 (by decide), jF2, sAe,
    jD2, checkXyzzBlock_of_seq bC2 (by decide), jCw, checkXyzzBlock_of_seq bC3 (by decide), jC8,
    sJL, sMv, sRt⟩

private theorem sgRunRetPcs_ok :
    checkValidRetPcs [0x05a8, 0x05b8, 0x05dc, 0x05e2, 0x05fa, 0x05fe, 0x0608, 0x060e] = true := by
  decide +kernel

noncomputable def sgNs (pc : BitVec 32) : XyzzObsStepClass :=
  { pc := pc, memClass := .none, status := some .stepped }

noncomputable def sgLd (pc addr : BitVec 32) : XyzzObsStepClass :=
  { pc := pc, memClass := classifyXyzzMemAccess (some (false, addr, 4)), status := some .stepped }

noncomputable def sgSt (pc addr : BitVec 32) : XyzzObsStepClass :=
  { pc := pc, memClass := .exact true addr 4, status := some .stepped }

noncomputable def sgUpdateDeSelPcs (modN : Bool) : List (BitVec 32) :=
  if modN then [0x0594#32, 0x0596#32] ++ sgUpdateDeNPcs
  else [0x0594#32, 0x0596#32, 0x059a#32] ++ sgUpdateDePPcs

noncomputable def sgUpdateDeSelObs (modN : Bool) (dst : BitVec 32) : List XyzzObsStepClass :=
  if modN then
    [sgLd 0x0594#32 (0x0eec#32 + 244#32), sgNs 0x0596#32] ++ sgUpdateDeNObs dst 0x0eec#32
  else
    [sgLd 0x0594#32 (0x0eec#32 + 244#32), sgNs 0x0596#32, sgNs 0x059a#32] ++
      sgUpdateDePObs dst 0x0eec#32

noncomputable def sgDeSelSteps (modN : Bool) : Nat := if modN then 530 else 563

noncomputable def sgBatchHalf1Steps (modN : Bool) (b : Nat) : Nat :=
  839 + (if b < 10 then 1 else 0) + 30 * sgLimbs b + sgDeSelSteps modN

noncomputable def sgBatchSteps (modN : Bool) (b : Nat) : Nat :=
  if b = 19 then sgBatchHalf1Steps modN 19 + 2
  else sgBatchHalf1Steps modN b + 102 + 36 * sgLimbs b + sgDeSelSteps modN

/-- Exact total step count of `run_safegcd` (`modN = false`: mod `P`, `modN = true`: mod `N`). -/
noncomputable def sgRunSteps (modN : Bool) : Nat :=
  45 + ((List.range 20).map (sgBatchSteps modN)).sum

noncomputable def sgBatchHalf1Pcs (modN : Bool) (b : Nat) : List (BitVec 32) :=
  blockPcs 0x05b0 sgLpA1Steps ++ [0x05b6#32] ++ divstepsNPcs ++
  blockPcs 0x05b8 sgLpA2Steps ++ [0x05cc#32] ++
  (if b < 10 then [0x05d0#32] else []) ++
  blockPcs 0x05d2 sgLpB1Steps ++ [0x05da#32] ++ sgUpdateFgPcs (sgLimbs b) ++
  blockPcs 0x05dc sgLpB2Steps ++ [0x05e0#32] ++ sgUpdateDeSelPcs modN ++
  blockPcs 0x05e2 sgLpPopSteps ++ [0x05ee#32]

noncomputable def sgBatchHalf1Obs (modN : Bool) (b : Nat) : List XyzzObsStepClass :=
  [ sgLd 0x05b0#32 (0x0eec#32 + 204#32), sgLd 0x05b2#32 (0x0eec#32 + 36#32)
  , sgLd 0x05b4#32 0x0eec#32, sgNs 0x05b6#32 ] ++ divstepsNObs ++
  [ sgSt 0x05b8#32 (0x0eec#32 + 204#32), sgNs 0x05ba#32, sgNs 0x05bc#32, sgNs 0x05be#32
  , sgNs 0x05c0#32, sgNs 0x05c2#32, sgNs 0x05c4#32, sgNs 0x05c8#32, sgNs 0x05ca#32
  , sgNs 0x05cc#32 ] ++
  (if b < 10 then [sgNs 0x05d0#32] else []) ++
  [sgNs 0x05d2#32, sgNs 0x05d4#32, sgNs 0x05d6#32, sgNs 0x05d8#32, sgNs 0x05da#32] ++
  sgUpdateFgObs (BitVec.ofNat 32 (4 * 973)) 0x0eec#32 (sgLimbs b) ++
  [sgNs 0x05dc#32, sgNs 0x05de#32, sgNs 0x05e0#32] ++
  sgUpdateDeSelObs modN (BitVec.ofNat 32 (4 * 998)) ++
  [ sgNs 0x05e2#32, sgNs 0x05e4#32, sgNs 0x05e6#32, sgNs 0x05e8#32, sgNs 0x05ea#32
  , sgNs 0x05ec#32, sgNs 0x05ee#32 ]

noncomputable def sgBatchPcs (modN : Bool) (b : Nat) : List (BitVec 32) :=
  if b = 19 then sgBatchHalf1Pcs modN 19 ++ [0x0610#32, 0x0612#32]
  else
    sgBatchHalf1Pcs modN b ++ blockPcs 0x05f0 sgLpC1Steps ++ [0x05f8#32] ++
    sgUpdateFgPcs (sgLimbs b) ++ [0x05fa#32, 0x05fc#32] ++ sgUpdateDeSelPcs modN ++
    blockPcs 0x05fe sgLpC2Steps ++ [0x0606#32] ++ copyWPcs (sgLimbs b + 1) ++
    blockPcs 0x0608 sgLpC3Steps ++ [0x060c#32] ++ copyW8Pcs ++ [0x060e#32]

noncomputable def sgBatchObs (modN : Bool) (b : Nat) : List XyzzObsStepClass :=
  if b = 19 then sgBatchHalf1Obs modN 19 ++ [sgNs 0x0610#32, sgNs 0x0612#32]
  else
    sgBatchHalf1Obs modN b ++
    [sgNs 0x05f0#32, sgNs 0x05f2#32, sgNs 0x05f4#32, sgNs 0x05f6#32, sgNs 0x05f8#32] ++
    sgUpdateFgObs (BitVec.ofNat 32 (4 * 955)) 0x0eec#32 (sgLimbs b) ++
    [sgNs 0x05fa#32, sgNs 0x05fc#32] ++ sgUpdateDeSelObs modN (BitVec.ofNat 32 (4 * 990)) ++
    [sgNs 0x05fe#32, sgNs 0x0600#32, sgNs 0x0602#32, sgNs 0x0604#32, sgNs 0x0606#32] ++
    copyWObs (0x0eec#32 + 36#32) (0x0eec#32 + 72#32) (sgLimbs b + 1) ++
    [sgNs 0x0608#32, sgNs 0x060a#32, sgNs 0x060c#32] ++
    copyW8Obs (0x0eec#32 + 108#32) (0x0eec#32 + 172#32) ++ [sgNs 0x060e#32]

/-- Exact constant-time PC trace of `run_safegcd` (`0x059c..0x0612`). -/
noncomputable def sgRunPcs (modN : Bool) : List (BitVec 32) :=
  blockPcs 0x059c sgRunPre1Steps ++ [0x05a6#32] ++ zeroW8Pcs ++
  blockPcs 0x05a8 sgRunPre2Steps ++ (List.range 20).flatMap (sgBatchPcs modN)

/-- Exact constant-time observation trace of `run_safegcd` (`0x059c..0x0612`). -/
noncomputable def sgRunObs (modN : Bool) : List XyzzObsStepClass :=
  [ sgSt 0x059c#32 (0x0eec#32 + 244#32), sgNs 0x059e#32
  , sgSt 0x05a0#32 (0x0eec#32 + 32#32), sgSt 0x05a2#32 (0x0eec#32 + 68#32)
  , sgNs 0x05a4#32, sgNs 0x05a6#32 ] ++ zeroW8Obs (0x0eec#32 + 108#32) ++
  [sgNs 0x05a8#32, sgSt 0x05aa#32 (0x0eec#32 + 204#32), sgNs 0x05ac#32, sgNs 0x05ae#32] ++
  (List.range 20).flatMap (sgBatchObs modN)

/-! ## 3. Verified `sg_update_de_sel` (`0x0594..0x059a`) -/

private theorem xyzz_sg_update_de_sel_spec {fs : XyzzFastState} {u v ra : BitVec 32}
    {dstW : Nat} {modN : Bool} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0594#32) (hsp : fs.getR .x2 = 0x0eec#32) (hra : fs.getR .x1 = ra)
    (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (hx8 : fs.getR .x8 = u) (hx9 : fs.getR .x9 = v)
    (hmod : fs.mem 1016#10 = if modN then 1#32 else 0#32)
    (hkn : fsReadWords fs 683 4 = roConstKNLo4Words)
    (hdst : dstW = 990 ∨ dstW = 998)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hret : ValidRetPc ra) (hclks : clks.length = sgDeSelSteps modN) :
    let M : Nat := if modN then n256 else p256
    ∃ fs' : XyzzFastState,
      XyzzRun (sgUpdateDeSelPcs modN) (sgUpdateDeSelObs modN (BitVec.ofNat 32 (4 * dstW)))
        fs clks fs' ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = 0x0eec#32 ∧
      (xyzzWordsVal (memReadWords fs'.mem dstW 8) : Int) % (M : Int) =
        (u.toInt * (xyzzWordsVal (memReadWords fs.mem 982 8) : Int) +
         v.toInt * (xyzzWordsVal (memReadWords fs.mem 990 8) : Int)) % (M : Int) ∧
      FifosEq fs' fs ∧ MemPresOutside dstW (dstW + 8) fs'.mem fs.mem := by
  dsimp only
  have hC := sgRun_certs
  have hLenPos : 2 ≤ clks.length := by cases modN <;> simp [sgDeSelSteps] at hclks <;> omega
  let c0 := clks[0]'(by omega)
  let c1 := clks[1]'(by omega)
  have r0 := xyzzRun_step1 0x0594 2 (.lw .x13 .x2 0xf4#32) c0 fs hpc hC.1
    (fun _ _ _ h => by cases h) (by simp [fastOpReady, hsp])
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzOp c0 (.lw .x13 .x2 0xf4#32) 2 fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at r0
  have hObs0 : fastOpObs 0x0594#32 (.lw .x13 .x2 0xf4#32) fs =
      sgLd 0x0594#32 (0x0eec#32 + 244#32) := by simp [fastOpObs, hsp, sgLd]
  have hf1 : f1.pc = 0x0596#32 ∧ f1.getR .x1 = ra ∧ f1.getR .x2 = 0x0eec#32 ∧
      f1.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧ f1.getR .x8 = u ∧ f1.getR .x9 = v ∧
      f1.getR .x13 = (if modN then 1#32 else 0#32) ∧ FifosEq f1 fs ∧ f1.mem = fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at hmod
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp hra hx10 hx8 hx9
    dsimp only at hpc; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hsp, hra, hx10, hx8, hx9,
      show (0x0eec#32 + 0xf4#32 : BitVec 32).extractLsb' 2 10 = 1016#10 by decide, hmod, FifosEq]
    exact ⟨by decide, trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  rcases hf1 with ⟨pc1, x1_1, x2_1, x10_1, x8_1, x9_1, x13_1, ff1, m1⟩
  have r1 := xyzzRun_step1 0x0596 4 (.bne .x13 .x0 0x3d2#32) c1 f1 pc1 hC.2.1
    (fun _ _ _ h => by cases h) trivial
  cases modN with
  | true =>
    simp only [↓reduceIte, sgDeSelSteps] at hclks x13_1 ⊢
    let cr := clks.drop 2
    have hSp : clks = [c0] ++ [c1] ++ cr := by
      calc clks = [c0] ++ clks.drop 1 := by
            have h := xyzz_drop_split1 clks 0 (by omega); simpa [c0] using h
        _ = [c0] ++ [c1] ++ cr := by rw [xyzz_drop_split1 clks 1 (by omega)]; simp [c1, cr]
    have hBrEq : execXyzzOp c1 (.bne .x13 .x0 0x3d2#32) 4 f1 = { f1 with pc := 0x0968#32 } := by
      have hx13' : f1.regs.X13 = 1#32 := x13_1
      simp [execXyzzOp, pc1, hx13', XyzzFastState.getR, SReg.toReg, BioRegs.get]
    rw [hBrEq] at r1
    obtain ⟨f2, rDe, pc2, x1_2, x2_2, hMod, ff2, hpr2⟩ :=
      xyzz_sg_update_de_n_spec (fs := { f1 with pc := 0x0968#32 }) (clks := cr)
        rfl x2_1 x1_1 x10_1 x8_1 x9_1
        (by rw [← memReadWords_eq_fsReadWords]; change memReadWords f1.mem 683 4 = _
            rw [m1, memReadWords_eq_fsReadWords]; exact hkn)
        hdst huv hret (by dsimp only [cr]; rw [List.length_drop, hclks])
    have hfull : XyzzRun (sgUpdateDeSelPcs true)
        (sgUpdateDeSelObs true (BitVec.ofNat 32 (4 * dstW))) fs clks f2 :=
      xyzzRun_cast ((r0.trans r1).trans rDe)
        (by simp only [sgUpdateDeSelPcs, ↓reduceIte, List.cons_append, List.nil_append])
        (by rw [hObs0]; simp only [sgUpdateDeSelObs, ↓reduceIte, fastOpObs, sgNs,
              List.cons_append, List.nil_append])
        hSp.symm
    change (xyzzWordsVal (memReadWords f2.mem dstW 8) : Int) % (n256 : Int) =
        (u.toInt * (xyzzWordsVal (memReadWords f1.mem 982 8) : Int) +
         v.toInt * (xyzzWordsVal (memReadWords f1.mem 990 8) : Int)) % (n256 : Int) at hMod
    rw [m1] at hMod
    exact ⟨f2, hfull, pc2, x1_2, x2_2, hMod,
      ⟨ff2.1.trans ff1.1, ff2.2.1.trans ff1.2.1, ff2.2.2.1.trans ff1.2.2.1,
       ff2.2.2.2.trans ff1.2.2.2⟩,
         by change MemPresOutside _ _ f2.mem f1.mem at hpr2; rw [m1] at hpr2; exact hpr2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, sgDeSelSteps] at hclks x13_1 ⊢
    let c2 := clks[2]'(by omega)
    let cr := clks.drop 3
    have hSp : clks = [c0] ++ [c1] ++ [c2] ++ cr := by
      calc clks = [c0] ++ clks.drop 1 := by
            have h := xyzz_drop_split1 clks 0 (by omega); simpa [c0] using h
        _ = [c0] ++ [c1] ++ clks.drop 2 := by rw [xyzz_drop_split1 clks 1 (by omega)]; simp [c1]
        _ = [c0] ++ [c1] ++ [c2] ++ cr := by rw [xyzz_drop_split1 clks 2 (by omega)]; simp [c2, cr]
    have hBrEq : execXyzzOp c1 (.bne .x13 .x0 0x3d2#32) 4 f1 = { f1 with pc := 0x059a#32 } := by
      have hx13' : f1.regs.X13 = 0#32 := x13_1
      simp [execXyzzOp, pc1, hx13', XyzzFastState.getR, SReg.toReg, BioRegs.get]
    rw [hBrEq] at r1
    have r2 := xyzzRun_step1 0x059a 2 (.jal .x0 0x36e#32) c2 { f1 with pc := 0x059a#32 } rfl
      hC.2.2.1 (fun _ _ _ h => by cases h) trivial
    have hJ2Eq : execXyzzOp c2 (.jal .x0 0x36e#32) 2 { f1 with pc := 0x059a#32 } =
        { f1 with pc := 0x0908#32 } := by
      simp only [execXyzzOp, XyzzFastState.setR,
        show ((0x059a#32 + 0x36e#32) &&& ~~~1#32 : BitVec 32) = 0x0908#32 by decide]
    rw [hJ2Eq] at r2
    obtain ⟨f2, rDe, pc2, x1_2, x2_2, hMod, ff2, hpr2⟩ :=
      xyzz_sg_update_de_p_spec (fs := { f1 with pc := 0x0908#32 }) (clks := cr)
        rfl x2_1 x1_1 x10_1 x8_1 x9_1 hdst huv hret
        (by dsimp only [cr]; rw [List.length_drop, hclks])
    have hfull : XyzzRun (sgUpdateDeSelPcs false)
        (sgUpdateDeSelObs false (BitVec.ofNat 32 (4 * dstW))) fs clks f2 :=
      xyzzRun_cast (((r0.trans r1).trans r2).trans rDe)
        (by simp only [sgUpdateDeSelPcs, Bool.false_eq_true, ↓reduceIte, List.cons_append,
              List.nil_append])
        (by rw [hObs0]; simp only [sgUpdateDeSelObs, Bool.false_eq_true, ↓reduceIte, fastOpObs,
              sgNs, List.cons_append, List.nil_append])
        hSp.symm
    change (xyzzWordsVal (memReadWords f2.mem dstW 8) : Int) % (p256 : Int) =
        (u.toInt * (xyzzWordsVal (memReadWords f1.mem 982 8) : Int) +
         v.toInt * (xyzzWordsVal (memReadWords f1.mem 990 8) : Int)) % (p256 : Int) at hMod
    rw [m1] at hMod
    exact ⟨f2, hfull, pc2, x1_2, x2_2, hMod,
      ⟨ff2.1.trans ff1.1, ff2.2.1.trans ff1.2.1, ff2.2.2.1.trans ff1.2.2.1,
       ff2.2.2.2.trans ff1.2.2.2⟩,
         by change MemPresOutside _ _ f2.mem f1.mem at hpr2; rw [m1] at hpr2; exact hpr2⟩

/-! ## 4. Single SafeGCD Batch (`0x05b0..0x060e/0x0612`) & Full 600-Step `run_safegcd` -/

private theorem memReadWords_congr_sg {m₁ m₂ : BitVec 10 → BitVec 32} {b n : Nat}
    (h : ∀ j, j < n → m₁ (BitVec.ofNat 10 (b + j)) = m₂ (BitVec.ofNat 10 (b + j))) :
    memReadWords m₁ b n = memReadWords m₂ b n := by
  induction n generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [memReadWords]; congr 1
    · simpa using h 0 (Nat.zero_lt_succ k)
    · exact ih fun j hj => by rw [Nat.add_right_comm]; exact h (j + 1) (Nat.succ_lt_succ hj)

private theorem lin_comb_mod_eq {M a b x y xv yv e : Int}
    (hx : x % M = (xv * e) % M) (hy : y % M = (yv * e) % M) :
    (a * x + b * y) % M = ((a * xv + b * yv) * e) % M := by
  rw [Int.add_emod, Int.mul_emod a x, hx, ← Int.mul_emod, Int.mul_emod b y, hy, ← Int.mul_emod,
    ← Int.add_emod]
  congr 1; grind

private theorem sg_batch_half1a {fs : XyzzFastState} {ra : BitVec 32}
    {modN : Bool} {g0 b : Nat} {dk fk gk dk' fk' gk' : Int} {mat mat' m30 : DivstepMat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x05b0#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (hf0 : fs.f0.entries = [ra, BitVec.ofNat 32 (20 - b)])
    (hb : b < 20) (hg0 : 0 < g0) (hgLt : g0 < (if modN then n256 else p256))
    (hiter : divstep2Iter (30 * b) 1 ((if modN then n256 else p256 : Nat) : Int) (g0 : Int) =
      (dk, fk, gk, mat))
    (_h30 : divstep2Iter 30 dk fk gk = (dk', fk', gk', m30))
    (hiter' : divstep2Iter (30 * (b + 1)) 1 ((if modN then n256 else p256 : Nat) : Int) (g0 : Int) =
      (dk', fk', gk', mat'))
    (hmMem : fs.mem 1006#10 = BitVec.ofInt 32 (-(dk + 1) / 2))
    (hfMem : memSignedVal fs.mem 964 (sgLimbs b) = fk)
    (hgMem : memSignedVal fs.mem 955 (sgLimbs b) = gk)
    (hclks : clks.length = 795 + if b < 10 then 1 else 0) :
    let nFg := sgLimbs b
    let s30 := mDivstep2N 30 ⟨-(dk + 1) / 2, fk, gk, SwarMat.id⟩
    ∃ fCl : XyzzFastState,
      XyzzRun (blockPcs 0x05b0 sgLpA1Steps ++ [0x05b6#32] ++ divstepsNPcs ++
          blockPcs 0x05b8 sgLpA2Steps ++ [0x05cc#32] ++ (if b < 10 then [0x05d0#32] else []))
        ([sgLd 0x05b0#32 (0x0eec#32 + 204#32), sgLd 0x05b2#32 (0x0eec#32 + 36#32),
          sgLd 0x05b4#32 0x0eec#32, sgNs 0x05b6#32] ++ divstepsNObs ++
          [sgSt 0x05b8#32 (0x0eec#32 + 204#32), sgNs 0x05ba#32, sgNs 0x05bc#32, sgNs 0x05be#32,
           sgNs 0x05c0#32, sgNs 0x05c2#32, sgNs 0x05c4#32, sgNs 0x05c8#32, sgNs 0x05ca#32,
           sgNs 0x05cc#32] ++ (if b < 10 then [sgNs 0x05d0#32] else [])) fs clks fCl ∧
      fCl.pc = 0x05d2#32 ∧ fCl.getR .x2 = 0x0eec#32 ∧
      fCl.getR .x8 = BitVec.ofInt 32 s30.mat.u ∧ fCl.getR .x9 = BitVec.ofInt 32 s30.mat.v ∧
      fCl.getR .x14 = ra ∧ fCl.getR .x13 = BitVec.ofNat 32 (19 - b) ∧
      fCl.getR .x6 = BitVec.ofNat 32 nFg ∧
      fCl.f0.entries = [BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r] ∧
      F123Eq fCl fs ∧
      fCl.mem = fun a => if a == 1006#10 then BitVec.ofInt 32 s30.m else fs.mem a := by
  intro nFg s30
  have hBnd := by
    cases modN with
    | false => exact divstep2_round_limb_bound_p256 hg0 hgLt b (by omega) dk fk gk mat hiter
    | true => exact divstep2_round_limb_bound_n256 hg0 hgLt b (by omega) dk fk gk mat hiter
  rcases hBnd with ⟨_, _, _, _, hfkOdd, hdkOdd, hdkAbs⟩
  let m0 : Int := -(dk + 1) / 2
  have hm0Eq : -(2 * m0 + 1) = dk := by dsimp only [m0]; omega
  have hLimbPos : 1 ≤ nFg ∧ nFg ≤ 8 := by dsimp only [nFg]; rw [sgLimbs_eq_formula hb]; omega
  let bCl := if b < 10 then 1 else 0
  have hH1Eq : clks.length = 795 + bCl := hclks
  let cA1 := clks.take 3; let cJD := clks[3]'(by omega)
  let cDiv := (clks.drop 4).take 781; let cA2 := (clks.drop 785).take 9
  let cBlt := clks[794]'(by omega); let cL8 := clks.drop 795
  have hSpA : clks = cA1 ++ [cJD] ++ cDiv ++ cA2 ++ ([cBlt] ++ cL8) := by
    calc clks = cA1 ++ clks.drop 3 := (List.take_append_drop 3 clks).symm
      _ = cA1 ++ [cJD] ++ clks.drop 4 := by rw [xyzz_drop_split1 clks 3 (by omega)]; simp [cJD]
      _ = cA1 ++ [cJD] ++ cDiv ++ clks.drop 785 := by rw [xyzz_drop_cut clks 4 781]; simp [cDiv]
      _ = cA1 ++ [cJD] ++ cDiv ++ cA2 ++ clks.drop 794 := by
          rw [xyzz_drop_cut clks 785 9]; simp [cA2]
      _ = _ := by
          dsimp only [cBlt, cL8]
          rw [xyzz_drop_split1 clks 794 (by omega), List.append_assoc]
  have hC := sgRun_certs
  -- A1 + jal divsteps_n
  have rA1 := xyzzRun_block_anyClks 0x05b0 sgLpA1Steps cA1 fs hpc
    (by dsimp only [cA1]; rw [List.length_take, hH1Eq]; simp [sgLpA1Steps]; omega)
    rfl hC.2.2.2.2.2.2.1 (by
      rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
      simp only [blockReady0, blockReady, sgLpA1Steps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        SReg.toReg, BioRegs.get, BioRegs.set, hsp, BitVec.add_zero]
      exact ⟨by decide, by decide, by decide, trivial⟩)
  obtain ⟨fA1, hfA1Eq⟩ : ∃ s, execXyzzBlock0 sgLpA1Steps fs = s := ⟨_, rfl⟩
  rw [hfA1Eq] at rA1
  have pcA1 : fA1.pc = 0x05b6#32 := by
    rw [← hfA1Eq]; exact execXyzzBlock0_pc sgLpA1Steps 0x05b0 fs hpc (by decide) (by decide)
  have hObsA1 : blockObs0 0x05b0 sgLpA1Steps fs =
      [sgLd 0x05b0#32 (0x0eec#32 + 204#32), sgLd 0x05b2#32 (0x0eec#32 + 36#32),
       sgLd 0x05b4#32 0x0eec#32] := by
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    simp only [blockObs0, blockObs, sgLpA1Steps, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, fastOpObs, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hsp, BitVec.add_zero, sgLd]
  have hfA1 : fA1.getR .x2 = 0x0eec#32 ∧ fA1.getR .x10 = BitVec.ofInt 32 m0 ∧
      fA1.getR .x11 = fs.mem 964#10 ∧ fA1.getR .x12 = fs.mem 955#10 ∧
      FifosEq fA1 fs ∧ fA1.mem = fs.mem := by
    rw [← hfA1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at hmMem
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    simp only [execXyzzBlock0, execXyzzBlock, sgLpA1Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hsp, BitVec.add_zero,
      show (0x0eec#32 + 0xcc#32 : BitVec 32).extractLsb' 2 10 = 1006#10 by decide,
      show (0x0eec#32 + 0x24#32 : BitVec 32).extractLsb' 2 10 = 964#10 by decide,
      show (0x0eec#32 : BitVec 32).extractLsb' 2 10 = 955#10 by decide, hmMem, m0, FifosEq]
    exact ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfA1Eq
  rcases hfA1 with ⟨x2_A1, x10_A1, x11_A1, x12_A1, ffA1, mA1⟩
  have rJD := xyzzRun_step1 0x05b6 2 (.jal .x1 0x26e#32) cJD fA1 pcA1
    hC.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fJD, hfJDEq⟩ : ∃ s, execXyzzOp cJD (.jal .x1 0x26e#32) 2 fA1 = s := ⟨_, rfl⟩
  rw [hfJDEq] at rJD
  have hfJD : fJD.pc = 0x0824#32 ∧ fJD.getR .x1 = 0x05b8#32 ∧ fJD.getR .x2 = 0x0eec#32 ∧
      fJD.getR .x10 = BitVec.ofInt 32 m0 ∧ fJD.getR .x11 = fs.mem 964#10 ∧
      fJD.getR .x12 = fs.mem 955#10 ∧ FifosEq fJD fs ∧ fJD.mem = fs.mem := by
    rw [← hfJDEq]
    rcases fA1 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at mA1
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_A1 x10_A1 x11_A1 x12_A1
    dsimp only at pcA1; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_A1, x10_A1, x11_A1, x12_A1, mA1, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial, ffA1, trivial⟩
  clear hfJDEq
  rcases hfJD with ⟨pcJD, x1_JD, x2_JD, x10_JD, x11_JD, x12_JD, ffJD, mJD⟩
  obtain ⟨fDiv, rDiv, pcDiv, _, x2_Div, x10_Div, x8_Div, x9_Div, x5_Div, x6_Div, ffDiv, mDiv⟩ :=
    xyzz_divsteps_n_spec (fs := fJD) (m := -(dk + 1) / 2) (f := fk) (g := gk) (clks := cDiv)
      pcJD x10_JD x11_JD x12_JD x1_JD (by omega) (by omega)
      (by rw [← hfMem]; exact memSignedVal_mod_pow32 hLimbPos.1)
      (by rw [← hgMem]; exact memSignedVal_mod_pow32 hLimbPos.1)
      (validRetPc_of_check sgRunRetPcs_ok (by simp))
      (by dsimp only [cDiv]; rw [List.length_take, List.length_drop, hH1Eq]; omega)
  -- A2 + blt (+ optional li t1, 8) + B1
  have hf0Div : fDiv.f0.entries = [ra, BitVec.ofNat 32 (20 - b)] := by
    rw [ffDiv.1, ffJD.1]; exact hf0
  have rA2 := xyzzRun_block_anyClks 0x05b8 sgLpA2Steps cA2 fDiv pcDiv
    (by dsimp only [cA2]; rw [List.length_take, List.length_drop, hH1Eq]; simp [sgLpA2Steps]; omega)
    rfl hC.2.2.2.2.2.2.2.2.1 (by
      have hspD := x2_Div.trans x2_JD
      rcases fDiv with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _,
        _⟩
      dsimp only at hf0Div; subst f0_
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hspD
      simp only [blockReady0, blockReady, sgLpA2Steps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        XyzzFastState.writeMem, XyzzFastState.getFifo, XyzzFastState.setFifo, BioFifo.writable,
        BioFifo.readable, BioFifo.push, BioFifo.pop, bioFifoDepth, SReg.toReg, BioRegs.get,
        BioRegs.set, hspD]
      simp)
  obtain ⟨fA2, hfA2Eq⟩ : ∃ s, execXyzzBlock0 sgLpA2Steps fDiv = s := ⟨_, rfl⟩
  rw [hfA2Eq] at rA2
  have pcA2 : fA2.pc = 0x05cc#32 := by
    rw [← hfA2Eq]; exact execXyzzBlock0_pc sgLpA2Steps 0x05b8 fDiv pcDiv (by decide) (by decide)
  have hObsA2 : blockObs0 0x05b8 sgLpA2Steps fDiv =
      [ sgSt 0x05b8#32 (0x0eec#32 + 204#32), sgNs 0x05ba#32, sgNs 0x05bc#32, sgNs 0x05be#32
      , sgNs 0x05c0#32, sgNs 0x05c2#32, sgNs 0x05c4#32, sgNs 0x05c8#32, sgNs 0x05ca#32 ] := by
    have hspD := x2_Div.trans x2_JD
    rcases fDiv with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hspD
    simp only [blockObs0, blockObs, sgLpA2Steps, List.length_cons, List.length_nil, List.replicate,
      fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get, hspD, sgSt, sgNs]
  have hdecIter : BitVec.ofNat 32 (20 - b) + 0xffffffff#32 = BitVec.ofNat 32 (19 - b) := by
    apply BitVec.eq_of_toNat_eq
    have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
    rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hnRaw : (BitVec.ofNat 32 (19 - b) >>> 1) + 3#32 = BitVec.ofNat 32 ((19 - b) / 2 + 3) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    omega
  have hfA2 : fA2.getR .x2 = 0x0eec#32 ∧ fA2.getR .x8 = BitVec.ofInt 32 s30.mat.u ∧
      fA2.getR .x9 = BitVec.ofInt 32 s30.mat.v ∧ fA2.getR .x14 = ra ∧
      fA2.getR .x13 = BitVec.ofNat 32 (19 - b) ∧
      fA2.getR .x6 = BitVec.ofNat 32 ((19 - b) / 2 + 3) ∧ fA2.getR .x5 = 8#32 ∧
      fA2.f0.entries = [BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r] ∧
      F123Eq fA2 fDiv ∧
      fA2.mem = fun a => if a == 1006#10 then BitVec.ofInt 32 s30.m else fs.mem a := by
    rw [← hfA2Eq]
    have hspD := x2_Div.trans x2_JD
    have hmD' := mDiv.trans mJD
    rcases fDiv with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _, _⟩
    dsimp only at hf0Div hmD'; subst f0_
    simp only [XyzzFastState.getR, SReg.toReg,
      BioRegs.get] at hspD x10_Div x8_Div x9_Div x5_Div x6_Div
    dsimp only [s30]
    simp only [execXyzzBlock0, execXyzzBlock, sgLpA2Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      XyzzFastState.getFifo, XyzzFastState.setFifo, BioFifo.writable, BioFifo.push, BioFifo.pop,
      bioFifoDepth, List.cons_append, List.nil_append, SReg.toReg, BioRegs.get, BioRegs.set,
      hspD, x10_Div, x8_Div, x9_Div, x5_Div, x6_Div,
      show (0x0eec#32 + 0xcc#32 : BitVec 32).extractLsb' 2 10 = 1006#10 by decide,
      hmD', F123Eq]
    exact ⟨trivial, trivial, trivial, by simp, by simp [hdecIter], by simp [hdecIter, hnRaw],
      by decide, by simp, ⟨trivial, trivial, trivial⟩, trivial⟩
  clear hfA2Eq
  rcases hfA2 with ⟨x2_A2, x8_A2, x9_A2, x14_A2, x13_A2, x6_A2, x5_A2, f0_A2, f123_A2, mA2⟩
  -- Clamp blt x6, x5, +6 (+ optional li x6, 8)
  have rBlt := xyzzRun_step1 0x05cc 4 (.blt .x6 .x5 6#32) cBlt fA2 pcA2
    hC.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have hClampRes : ∃ fCl : XyzzFastState,
      XyzzRun ([0x05cc#32] ++ (if b < 10 then [0x05d0#32] else []))
        ([sgNs 0x05cc#32] ++ (if b < 10 then [sgNs 0x05d0#32] else [])) fA2 ([cBlt] ++ cL8) fCl ∧
      fCl.pc = 0x05d2#32 ∧ fCl.getR .x2 = 0x0eec#32 ∧
      fCl.getR .x8 = BitVec.ofInt 32 s30.mat.u ∧ fCl.getR .x9 = BitVec.ofInt 32 s30.mat.v ∧
      fCl.getR .x14 = ra ∧ fCl.getR .x13 = BitVec.ofNat 32 (19 - b) ∧
      fCl.getR .x6 = BitVec.ofNat 32 nFg ∧
      fCl.f0.entries = [BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r] ∧
      F123Eq fCl fA2 ∧ fCl.mem = fA2.mem := by
    have hltTest : (BitVec.ofNat 32 ((19 - b) / 2 + 3)).slt 8#32 = decide (10 ≤ b) := by
      simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      by_cases h10 : 10 ≤ b <;> simp [h10] <;> omega
    by_cases h10 : b < 10
    · have hcL8 : cL8.length = 1 := by
        have hL := hH1Eq; dsimp only [bCl] at hL; dsimp only [cL8]
        rw [List.length_drop, hL]; simp [h10]
      let cL8_0 := cL8[0]'(by omega)
      have hcL8Eq : cL8 = [cL8_0] := by
        match h : cL8, hcL8 with
        | [a], _ => simp [cL8_0, h]
      have hBltEq : execXyzzOp cBlt (.blt .x6 .x5 6#32) 4 fA2 = { fA2 with pc := 0x05d0#32 } := by
        have hx6' : fA2.regs.X6 = BitVec.ofNat 32 ((19 - b) / 2 + 3) := x6_A2
        have hx5' : fA2.regs.X5 = 8#32 := x5_A2
        simp [execXyzzOp, pcA2, hx6', hx5', XyzzFastState.getR, SReg.toReg, BioRegs.get, hltTest,
          show ¬ (10 ≤ b) by omega]
      rw [hBltEq] at rBlt
      have rL8 := xyzzRun_step1 0x05d0 2 (.addi .x6 .x0 8#32) cL8_0 { fA2 with pc := 0x05d0#32 } rfl
        hC.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      obtain ⟨fCl, hfClEq⟩ : ∃ s, execXyzzOp cL8_0 (.addi .x6 .x0 8#32) 2
        { fA2 with pc := 0x05d0#32 } = s :=
        ⟨_, rfl⟩
      rw [hfClEq] at rL8
      have hnFg8 : nFg = 8 := by dsimp only [nFg]; rw [sgLimbs_eq_formula hb]; omega
      have hfCl : fCl.pc = 0x05d2#32 ∧ fCl.getR .x2 = 0x0eec#32 ∧
          fCl.getR .x8 = BitVec.ofInt 32 s30.mat.u ∧ fCl.getR .x9 = BitVec.ofInt 32 s30.mat.v ∧
          fCl.getR .x14 = ra ∧ fCl.getR .x13 = BitVec.ofNat 32 (19 - b) ∧
          fCl.getR .x6 = BitVec.ofNat 32 nFg ∧
          fCl.f0.entries = [BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r] ∧
          F123Eq fCl fA2 ∧ fCl.mem = fA2.mem := by
        rw [← hfClEq, hnFg8]
        rcases fA2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        dsimp only at f0_A2
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_A2 x8_A2 x9_A2 x14_A2 x13_A2
        simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
          BioRegs.set, x2_A2, x8_A2, x9_A2, x14_A2, x13_A2, f0_A2, F123Eq]
        exact ⟨by decide, trivial, trivial, trivial, trivial, trivial, by decide, trivial,
          ⟨trivial, trivial, trivial⟩, trivial⟩
      clear hfClEq
      exact ⟨fCl, xyzzRun_cast (rBlt.trans rL8) (by simp [h10]) (by simp [h10, fastOpObs, sgNs])
        (by rw [hcL8Eq]), hfCl.1, hfCl.2.1, hfCl.2.2.1, hfCl.2.2.2.1, hfCl.2.2.2.2.1,
        hfCl.2.2.2.2.2.1, hfCl.2.2.2.2.2.2.1, hfCl.2.2.2.2.2.2.2.1, hfCl.2.2.2.2.2.2.2.2.1,
        hfCl.2.2.2.2.2.2.2.2.2⟩
    · have hcL8 : cL8 = [] := by
        apply List.eq_nil_of_length_eq_zero
        have hL := hH1Eq; dsimp only [bCl] at hL; dsimp only [cL8]
        rw [List.length_drop, hL]; simp [h10]
      have hBltEq : execXyzzOp cBlt (.blt .x6 .x5 6#32) 4 fA2 = { fA2 with pc := 0x05d2#32 } := by
        have hx6' : fA2.regs.X6 = BitVec.ofNat 32 ((19 - b) / 2 + 3) := x6_A2
        have hx5' : fA2.regs.X5 = 8#32 := x5_A2
        simp [execXyzzOp, pcA2, hx6', hx5', XyzzFastState.getR, SReg.toReg, BioRegs.get, hltTest,
          show 10 ≤ b by omega]
      rw [hBltEq] at rBlt
      have hnFgEq : nFg = (19 - b) / 2 + 3 := by dsimp only [nFg]; rw [sgLimbs_eq_formula hb]; omega
      exact ⟨{ fA2 with pc := 0x05d2#32 },
        xyzzRun_cast rBlt (by simp [h10]) (by simp [h10, fastOpObs, sgNs]) (by rw [hcL8,
          List.append_nil]),
        rfl, x2_A2, x8_A2, x9_A2, x14_A2, x13_A2, by rw [hnFgEq]; exact x6_A2, f0_A2,
        ⟨rfl, rfl, rfl⟩, rfl⟩
  rcases hClampRes with ⟨fCl, rCl, pcCl, x2_Cl, x8_Cl, x9_Cl, x14_Cl, x13_Cl, x6_Cl, f0_Cl,
    f123_Cl, mCl⟩
  have hfullA : XyzzRun (blockPcs 0x05b0 sgLpA1Steps ++ [0x05b6#32] ++ divstepsNPcs ++
        blockPcs 0x05b8 sgLpA2Steps ++ [0x05cc#32] ++ (if b < 10 then [0x05d0#32] else []))
      ([sgLd 0x05b0#32 (0x0eec#32 + 204#32), sgLd 0x05b2#32 (0x0eec#32 + 36#32),
        sgLd 0x05b4#32 0x0eec#32, sgNs 0x05b6#32] ++ divstepsNObs ++
        [sgSt 0x05b8#32 (0x0eec#32 + 204#32), sgNs 0x05ba#32, sgNs 0x05bc#32, sgNs 0x05be#32,
         sgNs 0x05c0#32, sgNs 0x05c2#32, sgNs 0x05c4#32, sgNs 0x05c8#32, sgNs 0x05ca#32,
         sgNs 0x05cc#32] ++ (if b < 10 then [sgNs 0x05d0#32] else [])) fs clks fCl :=
    xyzzRun_cast ((((rA1.trans rJD).trans rDiv).trans rA2).trans rCl)
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by rw [hObsA1, hObsA2]
          simp only [fastOpObs, sgLd, sgSt, sgNs, List.append_assoc, List.cons_append,
            List.nil_append])
      hSpA.symm
  exact ⟨fCl, hfullA, pcCl, x2_Cl, x8_Cl, x9_Cl, x14_Cl, x13_Cl, x6_Cl, f0_Cl,
    ⟨f123_Cl.1.trans (f123_A2.1.trans (ffDiv.2.1.trans ffJD.2.1)),
     f123_Cl.2.1.trans (f123_A2.2.1.trans (ffDiv.2.2.1.trans ffJD.2.2.1)),
     f123_Cl.2.2.trans (f123_A2.2.2.trans (ffDiv.2.2.2.trans ffJD.2.2.2))⟩,
    mCl.trans mA2⟩

private theorem sg_batch_half1b {fCl : XyzzFastState} {ra : BitVec 32}
    {modN : Bool} {g0 e0 b : Nat} {dk fk gk dk' fk' gk' : Int} {mat mat' m30 : DivstepMat}
    {clks : List (BitVec 30)}
    (pcCl : fCl.pc = 0x05d2#32) (x2_Cl : fCl.getR .x2 = 0x0eec#32)
    (x8_Cl : fCl.getR .x8 = BitVec.ofInt 32 (mDivstep2N 30 ⟨-(dk + 1) / 2, fk, gk,
      SwarMat.id⟩).mat.u)
    (x9_Cl : fCl.getR .x9 = BitVec.ofInt 32 (mDivstep2N 30 ⟨-(dk + 1) / 2, fk, gk,
      SwarMat.id⟩).mat.v)
    (x14_Cl : fCl.getR .x14 = ra) (x13_Cl : fCl.getR .x13 = BitVec.ofNat 32 (19 - b))
    (x6_Cl : fCl.getR .x6 = BitVec.ofNat 32 (sgLimbs b))
    (f0_Cl : fCl.f0.entries =
      [BitVec.ofInt 32 (mDivstep2N 30 ⟨-(dk + 1) / 2, fk, gk, SwarMat.id⟩).mat.q,
       BitVec.ofInt 32 (mDivstep2N 30 ⟨-(dk + 1) / 2, fk, gk, SwarMat.id⟩).mat.r])
    (hmod : fCl.mem 1016#10 = if modN then 1#32 else 0#32)
    (hkn : fsReadWords fCl 683 4 = roConstKNLo4Words)
    (hb : b < 20) (hg0 : 0 < g0) (hgLt : g0 < (if modN then n256 else p256))
    (hiter : divstep2Iter (30 * b) 1 ((if modN then n256 else p256 : Nat) : Int) (g0 : Int) =
      (dk, fk, gk, mat))
    (h30 : divstep2Iter 30 dk fk gk = (dk', fk', gk', m30))
    (hiter' : divstep2Iter (30 * (b + 1)) 1 ((if modN then n256 else p256 : Nat) : Int) (g0 : Int) =
      (dk', fk', gk', mat'))
    (hmatEq : mat' = m30.mul mat)
    (hfMem : memSignedVal fCl.mem 964 (sgLimbs b) = fk)
    (hgMem : memSignedVal fCl.mem 955 (sgLimbs b) = gk)
    (hdMem : (xyzzWordsVal (memReadWords fCl.mem 982 8) : Int) %
        ((if modN then n256 else p256 : Nat) : Int) =
      (mat.v * (e0 : Int)) % ((if modN then n256 else p256 : Nat) : Int))
    (heMem : (xyzzWordsVal (memReadWords fCl.mem 990 8) : Int) %
        ((if modN then n256 else p256 : Nat) : Int) =
      (mat.r * (e0 : Int)) % ((if modN then n256 else p256 : Nat) : Int))
    (hclks : clks.length = 44 + 30 * sgLimbs b + sgDeSelSteps modN) :
    let M : Nat := if modN then n256 else p256
    let nFg := sgLimbs b
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x05d2 sgLpB1Steps ++ [0x05da#32] ++ sgUpdateFgPcs nFg ++
          blockPcs 0x05dc sgLpB2Steps ++ [0x05e0#32] ++ sgUpdateDeSelPcs modN ++
          blockPcs 0x05e2 sgLpPopSteps ++ [0x05ee#32])
        ([sgNs 0x05d2#32, sgNs 0x05d4#32, sgNs 0x05d6#32, sgNs 0x05d8#32, sgNs 0x05da#32] ++
          sgUpdateFgObs (BitVec.ofNat 32 (4 * 973)) 0x0eec#32 nFg ++
          [sgNs 0x05dc#32, sgNs 0x05de#32, sgNs 0x05e0#32] ++
          sgUpdateDeSelObs modN (BitVec.ofNat 32 (4 * 998)) ++
          [sgNs 0x05e2#32, sgNs 0x05e4#32, sgNs 0x05e6#32, sgNs 0x05e8#32, sgNs 0x05ea#32,
           sgNs 0x05ec#32, sgNs 0x05ee#32]) fCl clks fs' ∧
      fs'.pc = (if b = 19 then 0x0610#32 else 0x05f0#32) ∧
      fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x8 = BitVec.ofInt 32 m30.q ∧
      fs'.getR .x9 = BitVec.ofInt 32 m30.r ∧ fs'.getR .x14 = ra ∧
      fs'.getR .x13 = BitVec.ofNat 32 (19 - b) ∧ fs'.getR .x6 = BitVec.ofNat 32 nFg ∧
      fs'.getR .x15 = fs'.mem (BitVec.ofNat 10 (973 + nFg)) ∧
      fs'.f0.entries = [] ∧ memSignedVal fs'.mem 973 nFg = fk' ∧
      (xyzzWordsVal (memReadWords fs'.mem 998 8) : Int) % (M : Int) =
        (mat'.v * (e0 : Int)) % (M : Int) ∧
      F123Eq fs' fCl ∧
      (∀ a : BitVec 10, a.toNat < 973 ∨ (973 + nFg + 1 ≤ a.toNat ∧ a.toNat < 998) ∨
        1006 ≤ a.toNat → fs'.mem a = fCl.mem a) := by
  intro M nFg
  have hBnd := by
    cases modN with
    | false => exact divstep2_round_limb_bound_p256 hg0 hgLt b (by omega) dk fk gk mat hiter
    | true => exact divstep2_round_limb_bound_n256 hg0 hgLt b (by omega) dk fk gk mat hiter
  have hBnd' := by
    cases modN with
    | false =>
      exact divstep2_round_limb_bound_p256 hg0 hgLt (b + 1) (by omega) dk' fk' gk' mat' hiter'
    | true =>
      exact divstep2_round_limb_bound_n256 hg0 hgLt (b + 1) (by omega) dk' fk' gk' mat' hiter'
  rcases hBnd with ⟨_, _, _, _, hfkOdd, hdkOdd, _⟩
  rcases hBnd' with ⟨hfk'Lo, hfk'Hi, _, _, _, _, _⟩
  have hm30Props := divstep2Iter_basic_props 30 dk fk gk hdkOdd hfkOdd dk' fk' gk' m30 h30
  have hApply := divstep2Iter_apply_eq 30 dk fk gk hfkOdd dk' fk' gk' m30 h30
  have hmDiv := mDivstep2N_eq_divstep2Iter 30 (-(dk + 1) / 2) fk gk dk' fk' gk' m30
    (by rw [show -(2 * (-(dk + 1) / 2) + 1) = dk by omega]; exact h30)
  obtain ⟨s30, hs30Eq⟩ : ∃ s, mDivstep2N 30 ⟨-(dk + 1) / 2, fk, gk, SwarMat.id⟩ = s := ⟨_, rfl⟩
  rw [hs30Eq] at x8_Cl x9_Cl f0_Cl hmDiv
  clear hs30Eq
  have hLimbPos : 1 ≤ nFg ∧ nFg ≤ 8 := by dsimp only [nFg]; rw [sgLimbs_eq_formula hb]; omega
  have hUInt : (BitVec.ofInt 32 s30.mat.u).toInt = m30.u := by
    rw [hmDiv.2.2.2.1, BitVec.toInt_ofInt]
    have := hm30Props.2.2.2.2.2.1; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hVInt : (BitVec.ofInt 32 s30.mat.v).toInt = m30.v := by
    rw [hmDiv.2.2.2.2.1, BitVec.toInt_ofInt]
    have := hm30Props.2.2.2.2.2.1; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hAnti : sgLimbs (b + 1) ≤ nFg := sgLimbs_anti (by omega)
  have hPowMono : (2 ^ (32 * (sgLimbs (b + 1) + 1) - 1) : Int) ≤ (2 ^ (32 * (nFg + 1) -
    1) : Int) := by
    have : 2 ^ (32 * (sgLimbs (b + 1) + 1) - 1) ≤ 2 ^ (32 * (nFg + 1) - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  let nDe := sgDeSelSteps modN
  have hH1Eq : clks.length = 44 + 30 * nFg + nDe := hclks
  let cB1 := clks.take 4; let cJF1 := clks[4]'(by omega)
  let cFg1 := (clks.drop 5).take (30 * nFg + 29)
  let cB2 := (clks.drop (34 + 30 * nFg)).take 2
  let cJD1 := clks[36 + 30 * nFg]'(by omega)
  let cDe1 := (clks.drop (37 + 30 * nFg)).take nDe
  let cPop := (clks.drop (37 + 30 * nFg + nDe)).take 6
  let cBeq := clks[43 + 30 * nFg + nDe]'(by omega)
  have hSpB : clks = cB1 ++ [cJF1] ++ cFg1 ++ cB2 ++ [cJD1] ++ cDe1 ++ cPop ++ [cBeq] := by
    calc clks = cB1 ++ clks.drop 4 := (List.take_append_drop 4 clks).symm
      _ = cB1 ++ [cJF1] ++ clks.drop 5 := by rw [xyzz_drop_split1 clks 4 (by omega)]; simp [cJF1]
      _ = cB1 ++ [cJF1] ++ cFg1 ++ clks.drop (34 + 30 * nFg) := by
          rw [xyzz_drop_cut clks 5 (30 * nFg + 29), show 5 + (30 * nFg + 29) = 34 + 30 *
            nFg by omega]
          simp [cFg1]
      _ = cB1 ++ [cJF1] ++ cFg1 ++ cB2 ++ clks.drop (36 + 30 * nFg) := by
          rw [xyzz_drop_cut clks (34 + 30 * nFg) 2, show 34 + 30 * nFg + 2 = 36 + 30 * nFg by omega]
          simp [cB2]
      _ = cB1 ++ [cJF1] ++ cFg1 ++ cB2 ++ [cJD1] ++ clks.drop (37 + 30 * nFg) := by
          rw [xyzz_drop_split1 clks (36 + 30 * nFg) (by omega),
            show 36 + 30 * nFg + 1 = 37 + 30 * nFg by omega]; simp [cJD1]
      _ = cB1 ++ [cJF1] ++ cFg1 ++ cB2 ++ [cJD1] ++ cDe1 ++ clks.drop (37 + 30 * nFg + nDe) := by
          rw [xyzz_drop_cut clks (37 + 30 * nFg) nDe]; simp [cDe1]
      _ = cB1 ++ [cJF1] ++ cFg1 ++ cB2 ++ [cJD1] ++ cDe1 ++ cPop ++
            clks.drop (43 + 30 * nFg + nDe) := by
          rw [xyzz_drop_cut clks (37 + 30 * nFg + nDe) 6,
            show 37 + 30 * nFg + nDe + 6 = 43 + 30 * nFg + nDe by omega]; simp [cPop]
      _ = _ := by
          rw [xyzz_drop_split1 clks (43 + 30 * nFg + nDe) (by omega),
            List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hC := sgRun_certs
  -- B1 + jal sg_update_fg (f_new at 973)
  have rB1 := xyzzRun_block_anyClks 0x05d2 sgLpB1Steps cB1 fCl pcCl
    (by dsimp only [cB1]; rw [List.length_take, hH1Eq]; simp [sgLpB1Steps]; omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.1 (by
      rcases fCl with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _, _⟩
      dsimp only at f0_Cl; subst f0_
      simp only [blockReady0, blockReady, sgLpB1Steps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getFifo, XyzzFastState.setFifo,
        BioFifo.writable, BioFifo.push, bioFifoDepth]
      simp)
  obtain ⟨fB1, hfB1Eq⟩ : ∃ s, execXyzzBlock0 sgLpB1Steps fCl = s := ⟨_, rfl⟩
  rw [hfB1Eq] at rB1
  have pcB1 : fB1.pc = 0x05da#32 := by
    rw [← hfB1Eq]; exact execXyzzBlock0_pc sgLpB1Steps 0x05d2 fCl pcCl (by decide) (by decide)
  have hObsB1 : blockObs0 0x05d2 sgLpB1Steps fCl =
      [sgNs 0x05d2#32, sgNs 0x05d4#32, sgNs 0x05d6#32, sgNs 0x05d8#32] := by
    simp only [blockObs0, blockObs, sgLpB1Steps, List.length_cons, List.length_nil, List.replicate,
      fastOpObs, sgNs]
  have hfB1 : fB1.getR .x2 = 0x0eec#32 ∧ fB1.getR .x10 = BitVec.ofNat 32 (4 * 973) ∧
      fB1.getR .x8 = BitVec.ofInt 32 s30.mat.u ∧ fB1.getR .x9 = BitVec.ofInt 32 s30.mat.v ∧
      fB1.getR .x6 = BitVec.ofNat 32 nFg ∧
      fB1.f0.entries = [BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r, ra,
        BitVec.ofNat 32 (19 - b), BitVec.ofNat 32 nFg] ∧
      F123Eq fB1 fCl ∧ fB1.mem = fCl.mem := by
    rw [← hfB1Eq]
    rcases fCl with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _, _⟩
    dsimp only at f0_Cl; subst f0_
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_Cl x8_Cl x9_Cl x14_Cl x13_Cl x6_Cl
    simp only [execXyzzBlock0, execXyzzBlock, sgLpB1Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.getFifo,
      XyzzFastState.setFifo, BioFifo.writable, BioFifo.push, SReg.toReg, BioRegs.get, BioRegs.set,
      x2_Cl, x8_Cl, x9_Cl, x14_Cl, x13_Cl, x6_Cl, F123Eq]
    exact ⟨trivial, by decide, trivial, trivial, rfl, by dsimp only [nFg]; simp [bioFifoDepth],
      ⟨trivial, trivial, trivial⟩, trivial⟩
  clear hfB1Eq
  rcases hfB1 with ⟨x2_B1, x10_B1, x8_B1, x9_B1, x6_B1, f0_B1, f123_B1, mB1⟩
  have rJF1 := xyzzRun_step1 0x05da 2 (.jal .x1 0x2ba#32) cJF1 fB1 pcB1
    hC.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fJF1, hfJF1Eq⟩ : ∃ s, execXyzzOp cJF1 (.jal .x1 0x2ba#32) 2 fB1 = s := ⟨_, rfl⟩
  rw [hfJF1Eq] at rJF1
  have hfJF1 : fJF1.pc = 0x0894#32 ∧ fJF1.getR .x1 = 0x05dc#32 ∧ fJF1.getR .x2 = 0x0eec#32 ∧
      fJF1.getR .x10 = BitVec.ofNat 32 (4 * 973) ∧
      fJF1.getR .x8 = BitVec.ofInt 32 s30.mat.u ∧ fJF1.getR .x9 = BitVec.ofInt 32 s30.mat.v ∧
      fJF1.getR .x6 = BitVec.ofNat 32 nFg ∧ FifosEq fJF1 fB1 ∧ fJF1.mem = fCl.mem := by
    rw [← hfJF1Eq]
    rcases fB1 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at mB1
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_B1 x10_B1 x8_B1 x9_B1 x6_B1
    dsimp only at pcB1; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_B1, x10_B1, x8_B1, x9_B1, x6_B1, mB1, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfJF1Eq
  rcases hfJF1 with ⟨pcJF1, x1_JF1, x2_JF1, x10_JF1, x8_JF1, x9_JF1, x6_JF1, ffJF1, mJF1⟩
  have hFMemJF1 : memSignedVal fJF1.mem 964 nFg = fk := by rw [mJF1]; exact hfMem
  have hGMemJF1 : memSignedVal fJF1.mem 955 nFg = gk := by rw [mJF1]; exact hgMem
  obtain ⟨fFg1, rFg1, pcFg1, _, x2_Fg1, x8_Fg1, x9_Fg1, x15_Fg1, hFnewEq, ffFg1, hprFg1⟩ :=
    xyzz_sg_update_fg_spec (fs := fJF1) (dstW := 973) (n := nFg) (clks := cFg1)
      pcJF1 x2_JF1 x1_JF1 x10_JF1 x8_JF1 x9_JF1 x6_JF1 hLimbPos.1 hLimbPos.2 (Or.inr rfl)
      (by rw [hUInt, hVInt]; exact hm30Props.2.2.2.2.2.1)
      (by rw [hUInt, hVInt, hFMemJF1, hGMemJF1, hApply.1]; exact Int.dvd_mul_right ..)
      (by rw [hUInt, hVInt, hFMemJF1, hGMemJF1, hApply.1]
          have := Int.mul_le_mul_of_nonneg_right (Int.le_trans (Int.neg_le_neg hPowMono) hfk'Lo)
            (by decide : (0 : Int) ≤ 2 ^ 30)
          grind)
      (by rw [hUInt, hVInt, hFMemJF1, hGMemJF1, hApply.1]
          have := Int.mul_lt_mul_of_pos_right (Int.lt_of_lt_of_le hfk'Hi hPowMono)
            (by decide : (0 : Int) < 2 ^ 30)
          grind)
      (validRetPc_of_check sgRunRetPcs_ok (by simp))
      (by dsimp only [cFg1]; rw [List.length_take, List.length_drop, hH1Eq]; omega)
  have hFnewVal : memSignedVal fFg1.mem 973 nFg = fk' := by
    rw [hUInt, hVInt, hFMemJF1, hGMemJF1, hApply.1] at hFnewEq
    have h2 : (2 ^ 30 : Int) ≠ 0 := by decide
    exact Int.eq_of_mul_eq_mul_right h2 (by grind)
  -- B2 + jal sg_update_de_sel (d_new at 998)
  have hf0Fg1 : fFg1.f0.entries = [BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r, ra,
      BitVec.ofNat 32 (19 - b), BitVec.ofNat 32 nFg] := by
    rw [ffFg1.1, ffJF1.1]; exact f0_B1
  have rB2 := xyzzRun_block_anyClks 0x05dc sgLpB2Steps cB2 fFg1 pcFg1
    (by dsimp only [cB2]; rw [List.length_take, List.length_drop, hH1Eq]; simp [sgLpB2Steps]; omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
      rcases fFg1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _,
        _⟩
      dsimp only at hf0Fg1; subst f0_
      simp only [blockReady0, blockReady, sgLpB2Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getFifo, BioFifo.writable, bioFifoDepth]
      simp)
  obtain ⟨fB2, hfB2Eq⟩ : ∃ s, execXyzzBlock0 sgLpB2Steps fFg1 = s := ⟨_, rfl⟩
  rw [hfB2Eq] at rB2
  have pcB2 : fB2.pc = 0x05e0#32 := by
    rw [← hfB2Eq]; exact execXyzzBlock0_pc sgLpB2Steps 0x05dc fFg1 pcFg1 (by decide) (by decide)
  have hObsB2 : blockObs0 0x05dc sgLpB2Steps fFg1 = [sgNs 0x05dc#32, sgNs 0x05de#32] := by
    simp only [blockObs0, blockObs, sgLpB2Steps, List.length_cons, List.length_nil, List.replicate,
      fastOpObs, sgNs]
  let fSign := fFg1.mem (BitVec.ofNat 10 (973 + nFg))
  have hfB2 : fB2.getR .x2 = 0x0eec#32 ∧ fB2.getR .x10 = BitVec.ofNat 32 (4 * 998) ∧
      fB2.getR .x8 = BitVec.ofInt 32 s30.mat.u ∧ fB2.getR .x9 = BitVec.ofInt 32 s30.mat.v ∧
      fB2.f0.entries = [BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r, ra,
        BitVec.ofNat 32 (19 - b), BitVec.ofNat 32 nFg, fSign] ∧
      F123Eq fB2 fFg1 ∧ fB2.mem = fFg1.mem := by
    rw [← hfB2Eq]
    rcases fFg1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _, _⟩
    dsimp only at hf0Fg1 x15_Fg1; subst f0_
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_Fg1 x8_Fg1 x9_Fg1 x15_Fg1
    simp only [execXyzzBlock0, execXyzzBlock, sgLpB2Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.getFifo,
      XyzzFastState.setFifo, BioFifo.writable, BioFifo.push, SReg.toReg, BioRegs.get, BioRegs.set,
      x2_Fg1, x8_Fg1, x9_Fg1, x15_Fg1, F123Eq, fSign]
    exact ⟨trivial, by decide, trivial, trivial, by simp [bioFifoDepth],
      ⟨trivial, trivial, trivial⟩, trivial⟩
  clear hfB2Eq
  rcases hfB2 with ⟨x2_B2, x10_B2, x8_B2, x9_B2, f0_B2, f123_B2, mB2⟩
  have rJD1 := xyzzRun_step1 0x05e0 2 (.jal .x1 0xffffffb4#32) cJD1 fB2 pcB2
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fJD1, hfJD1Eq⟩ : ∃ s, execXyzzOp cJD1 (.jal .x1 0xffffffb4#32) 2 fB2 = s := ⟨_, rfl⟩
  rw [hfJD1Eq] at rJD1
  have hfJD1 : fJD1.pc = 0x0594#32 ∧ fJD1.getR .x1 = 0x05e2#32 ∧ fJD1.getR .x2 = 0x0eec#32 ∧
      fJD1.getR .x10 = BitVec.ofNat 32 (4 * 998) ∧
      fJD1.getR .x8 = BitVec.ofInt 32 s30.mat.u ∧ fJD1.getR .x9 = BitVec.ofInt 32 s30.mat.v ∧
      FifosEq fJD1 fB2 ∧ fJD1.mem = fFg1.mem := by
    rw [← hfJD1Eq]
    rcases fB2 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at mB2
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_B2 x10_B2 x8_B2 x9_B2
    dsimp only at pcB2; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_B2, x10_B2, x8_B2, x9_B2, mB2, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfJD1Eq
  rcases hfJD1 with ⟨pcJD1, x1_JD1, x2_JD1, x10_JD1, x8_JD1, x9_JD1, ffJD1, mJD1⟩
  have hPresFg1 : ∀ a : BitVec 10, a.toNat < 973 ∨ 973 + nFg + 1 ≤ a.toNat →
      fFg1.mem a = fCl.mem a := fun a ha => by rw [hprFg1 a ha, mJF1]
  obtain ⟨fDe1, rDe1, pcDe1, _, x2_De1, hDnewMod, ffDe1, hprDe1⟩ :=
    xyzz_sg_update_de_sel_spec (fs := fJD1) (dstW := 998) (modN := modN) (clks := cDe1)
      pcJD1 x2_JD1 x1_JD1 x10_JD1 x8_JD1 x9_JD1
      (by rw [mJD1, hPresFg1 1016#10 (Or.inr (by simp; omega))]; exact hmod)
      (by rw [← memReadWords_eq_fsReadWords] at hkn ⊢
          rw [← hkn]
          exact memReadWords_congr_sg fun j hj => by
            rw [mJD1, hPresFg1 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega))])
      (Or.inr rfl) (by rw [hUInt, hVInt]; exact hm30Props.2.2.2.2.2.1)
      (validRetPc_of_check sgRunRetPcs_ok (by simp))
      (by dsimp only [cDe1, nDe]; rw [List.length_take, List.length_drop, hH1Eq]; omega)
  have hDnewVal : (xyzzWordsVal (memReadWords fDe1.mem 998 8) : Int) % (M : Int) =
      (mat'.v * (e0 : Int)) % (M : Int) := by
    have hd1 : memReadWords fJD1.mem 982 8 = memReadWords fCl.mem 982 8 :=
      memReadWords_congr_sg fun j hj => by
        rw [mJD1, hPresFg1 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega))]
    have he1 : memReadWords fJD1.mem 990 8 = memReadWords fCl.mem 990 8 :=
      memReadWords_congr_sg fun j hj => by
        rw [mJD1, hPresFg1 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega))]
    rw [hDnewMod, hUInt, hVInt, hd1, he1, hmatEq]
    exact lin_comb_mod_eq hdMem heMem
  -- Pop 6 words from f0 + beqz x13, +0x22
  have hf0De1 : fDe1.f0.entries = [BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r, ra,
      BitVec.ofNat 32 (19 - b), BitVec.ofNat 32 nFg, fSign] := by
    rw [ffDe1.1, ffJD1.1]; exact f0_B2
  have rPop := xyzzRun_block_anyClks 0x05e2 sgLpPopSteps cPop fDe1 pcDe1
    (by
      dsimp only [cPop]; rw [List.length_take, List.length_drop, hH1Eq]; simp [sgLpPopSteps]; omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
      rcases fDe1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _,
        _⟩
      dsimp only at hf0De1; subst f0_
      simp only [blockReady0, blockReady, sgLpPopSteps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.setR, XyzzFastState.getFifo,
        XyzzFastState.setFifo, BioFifo.readable, BioFifo.pop]
      simp)
  obtain ⟨fPop, hfPopEq⟩ : ∃ s, execXyzzBlock0 sgLpPopSteps fDe1 = s := ⟨_, rfl⟩
  rw [hfPopEq] at rPop
  have pcPop : fPop.pc = 0x05ee#32 := by
    rw [← hfPopEq]; exact execXyzzBlock0_pc sgLpPopSteps 0x05e2 fDe1 pcDe1 (by decide) (by decide)
  have hObsPop : blockObs0 0x05e2 sgLpPopSteps fDe1 =
      [sgNs 0x05e2#32, sgNs 0x05e4#32, sgNs 0x05e6#32, sgNs 0x05e8#32, sgNs 0x05ea#32,
       sgNs 0x05ec#32] := by
    simp only [blockObs0, blockObs, sgLpPopSteps, List.length_cons, List.length_nil, List.replicate,
      fastOpObs, sgNs]
  have hfPop : fPop.getR .x2 = 0x0eec#32 ∧ fPop.getR .x8 = BitVec.ofInt 32 m30.q ∧
      fPop.getR .x9 = BitVec.ofInt 32 m30.r ∧ fPop.getR .x14 = ra ∧
      fPop.getR .x13 = BitVec.ofNat 32 (19 - b) ∧ fPop.getR .x6 = BitVec.ofNat 32 nFg ∧
      fPop.getR .x15 = fSign ∧ fPop.f0.entries = [] ∧ F123Eq fPop fDe1 ∧ fPop.mem = fDe1.mem := by
    rw [← hfPopEq, ← hmDiv.2.2.2.2.2.1, ← hmDiv.2.2.2.2.2.2]
    rcases fDe1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _, _⟩
    dsimp only at hf0De1; subst f0_
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_De1
    simp only [execXyzzBlock0, execXyzzBlock, sgLpPopSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.getFifo,
      XyzzFastState.setFifo, BioFifo.pop, SReg.toReg, BioRegs.get, BioRegs.set,
      x2_De1, F123Eq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial⟩, trivial⟩
  clear hfPopEq
  rcases hfPop with ⟨x2_P, x8_P, x9_P, x14_P, x13_P, x6_P, x15_P, f0_P, f123_P, mP⟩
  have rBeq := xyzzRun_step1 0x05ee 2 (.beq .x13 .x0 0x22#32) cBeq fPop pcPop
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have hBeqEq : execXyzzOp cBeq (.beq .x13 .x0 0x22#32) 2 fPop =
      { fPop with pc := if b = 19 then 0x0610#32 else 0x05f0#32 } := by
    have hx13' : fPop.regs.X13 = BitVec.ofNat 32 (19 - b) := x13_P
    simp only [execXyzzOp, pcPop, hx13', XyzzFastState.getR, SReg.toReg, BioRegs.get]
    by_cases h19 : b = 19
    · subst h19; simp
    · have hne : BitVec.ofNat 32 (19 - b) ≠ 0#32 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      simp [h19, hne]
  rw [hBeqEq] at rBeq
  have hfull : XyzzRun (blockPcs 0x05d2 sgLpB1Steps ++ [0x05da#32] ++ sgUpdateFgPcs nFg ++
        blockPcs 0x05dc sgLpB2Steps ++ [0x05e0#32] ++ sgUpdateDeSelPcs modN ++
        blockPcs 0x05e2 sgLpPopSteps ++ [0x05ee#32])
      ([sgNs 0x05d2#32, sgNs 0x05d4#32, sgNs 0x05d6#32, sgNs 0x05d8#32, sgNs 0x05da#32] ++
        sgUpdateFgObs (BitVec.ofNat 32 (4 * 973)) 0x0eec#32 nFg ++
        [sgNs 0x05dc#32, sgNs 0x05de#32, sgNs 0x05e0#32] ++
        sgUpdateDeSelObs modN (BitVec.ofNat 32 (4 * 998)) ++
        [sgNs 0x05e2#32, sgNs 0x05e4#32, sgNs 0x05e6#32, sgNs 0x05e8#32, sgNs 0x05ea#32,
         sgNs 0x05ec#32, sgNs 0x05ee#32]) fCl clks
      { fPop with pc := if b = 19 then 0x0610#32 else 0x05f0#32 } :=
    xyzzRun_cast (((((((rB1.trans rJF1).trans rFg1).trans rB2).trans rJD1).trans rDe1).trans
      rPop).trans rBeq)
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by rw [hObsB1, hObsB2, hObsPop]
          simp only [fastOpObs, sgNs, List.append_assoc, List.cons_append, List.nil_append])
      hSpB.symm
  have hmOut : ∀ a : BitVec 10, a.toNat < 973 ∨ (973 + nFg + 1 ≤ a.toNat ∧ a.toNat < 998) ∨
      1006 ≤ a.toNat → fPop.mem a = fCl.mem a := fun a ha => by
    rw [mP, hprDe1 a (by omega), mJD1, hPresFg1 a (by omega)]
  have hFnewPop : memSignedVal fPop.mem 973 nFg = fk' := by
    rw [← hFnewVal]
    exact memSignedVal_congr fun j hj => by
      rw [mP, hprDe1 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), mJD1]
  have hSignPop : fPop.mem (BitVec.ofNat 10 (973 + nFg)) = fSign := by
    rw [mP, hprDe1 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), mJD1]
  refine ⟨{ fPop with pc := if b = 19 then 0x0610#32 else 0x05f0#32 }, hfull, rfl, x2_P, x8_P,
    x9_P, x14_P, x13_P, x6_P, by change fPop.getR .x15 = fPop.mem _; rw [x15_P, hSignPop], f0_P,
    hFnewPop,
    by change (xyzzWordsVal (memReadWords fPop.mem 998 8) : Int) % _ = _; rw [mP]; exact hDnewVal,
    ⟨f123_P.1.trans (ffDe1.2.1.trans (ffJD1.2.1.trans (f123_B2.1.trans (ffFg1.2.1.trans
       (ffJF1.2.1.trans f123_B1.1))))),
     f123_P.2.1.trans (ffDe1.2.2.1.trans (ffJD1.2.2.1.trans (f123_B2.2.1.trans (ffFg1.2.2.1.trans
       (ffJF1.2.2.1.trans f123_B1.2.1))))),
     f123_P.2.2.trans (ffDe1.2.2.2.trans (ffJD1.2.2.2.trans (f123_B2.2.2.trans (ffFg1.2.2.2.trans
       (ffJF1.2.2.2.trans f123_B1.2.2)))))⟩,
    hmOut⟩

private theorem sg_batch_half1 {fs : XyzzFastState} {ra : BitVec 32}
    {modN : Bool} {g0 e0 b : Nat} {dk fk gk dk' fk' gk' : Int} {mat mat' m30 : DivstepMat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x05b0#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (hf0 : fs.f0.entries = [ra, BitVec.ofNat 32 (20 - b)])
    (hmod : fs.mem 1016#10 = if modN then 1#32 else 0#32)
    (hkn : fsReadWords fs 683 4 = roConstKNLo4Words)
    (hb : b < 20) (hg0 : 0 < g0) (hgLt : g0 < (if modN then n256 else p256))
    (hiter : divstep2Iter (30 * b) 1 ((if modN then n256 else p256 : Nat) : Int) (g0 : Int) =
      (dk, fk, gk, mat))
    (h30 : divstep2Iter 30 dk fk gk = (dk', fk', gk', m30))
    (hiter' : divstep2Iter (30 * (b + 1)) 1 ((if modN then n256 else p256 : Nat) : Int) (g0 : Int) =
      (dk', fk', gk', mat'))
    (hmatEq : mat' = m30.mul mat)
    (hmMem : fs.mem 1006#10 = BitVec.ofInt 32 (-(dk + 1) / 2))
    (hfMem : memSignedVal fs.mem 964 (sgLimbs b) = fk)
    (hgMem : memSignedVal fs.mem 955 (sgLimbs b) = gk)
    (hdMem : (xyzzWordsVal (memReadWords fs.mem 982 8) : Int) %
        ((if modN then n256 else p256 : Nat) : Int) =
      (mat.v * (e0 : Int)) % ((if modN then n256 else p256 : Nat) : Int))
    (heMem : (xyzzWordsVal (memReadWords fs.mem 990 8) : Int) %
        ((if modN then n256 else p256 : Nat) : Int) =
      (mat.r * (e0 : Int)) % ((if modN then n256 else p256 : Nat) : Int))
    (hclks : clks.length = sgBatchHalf1Steps modN b) :
    let M : Nat := if modN then n256 else p256
    let nFg := sgLimbs b
    ∃ fs' : XyzzFastState,
      XyzzRun (sgBatchHalf1Pcs modN b) (sgBatchHalf1Obs modN b) fs clks fs' ∧
      fs'.pc = (if b = 19 then 0x0610#32 else 0x05f0#32) ∧
      fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x8 = BitVec.ofInt 32 m30.q ∧
      fs'.getR .x9 = BitVec.ofInt 32 m30.r ∧ fs'.getR .x14 = ra ∧
      fs'.getR .x13 = BitVec.ofNat 32 (19 - b) ∧ fs'.getR .x6 = BitVec.ofNat 32 nFg ∧
      fs'.getR .x15 = fs'.mem (BitVec.ofNat 10 (973 + nFg)) ∧
      fs'.f0.entries = [] ∧ fs'.mem 1006#10 = BitVec.ofInt 32 (-(dk' + 1) / 2) ∧
      memSignedVal fs'.mem 973 nFg = fk' ∧
      (xyzzWordsVal (memReadWords fs'.mem 998 8) : Int) % (M : Int) =
        (mat'.v * (e0 : Int)) % (M : Int) ∧
      F123Eq fs' fs ∧
      (∀ a : BitVec 10, a.toNat < 973 ∨ (973 + nFg + 1 ≤ a.toNat ∧ a.toNat < 998) ∨
        1007 ≤ a.toNat → fs'.mem a = fs.mem a) := by
  intro M nFg
  have hBnd := by
    cases modN with
    | false => exact divstep2_round_limb_bound_p256 hg0 hgLt b (by omega) dk fk gk mat hiter
    | true => exact divstep2_round_limb_bound_n256 hg0 hgLt b (by omega) dk fk gk mat hiter
  rcases hBnd with ⟨_, _, _, _, _, hdkOdd, _⟩
  have hLimbPos : 1 ≤ nFg ∧ nFg ≤ 8 := by dsimp only [nFg]; rw [sgLimbs_eq_formula hb]; omega
  have hmDiv := mDivstep2N_eq_divstep2Iter 30 (-(dk + 1) / 2) fk gk dk' fk' gk' m30
    (by rw [show -(2 * (-(dk + 1) / 2) + 1) = dk by omega]; exact h30)
  have hs30m : (mDivstep2N 30 ⟨-(dk + 1) / 2, fk, gk, SwarMat.id⟩).m = -(dk' + 1) / 2 := by
    have := hmDiv.1; omega
  let nA := 795 + if b < 10 then 1 else 0
  have hH1Eq : clks.length = nA + (44 + 30 * nFg + sgDeSelSteps modN) := by
    dsimp only [nA, nFg]; unfold sgBatchHalf1Steps at hclks; omega
  let cA := clks.take nA; let cB := clks.drop nA
  have hSp : clks = cA ++ cB := (List.take_append_drop nA clks).symm
  obtain ⟨fCl, rA, pcCl, x2Cl, x8Cl, x9Cl, x14Cl, x13Cl, x6Cl, f0Cl, f123A, mCl⟩ :=
    sg_batch_half1a (clks := cA) hpc hsp hf0 hb hg0 hgLt hiter h30 hiter' hmMem hfMem hgMem
      (by dsimp only [cA, nA]; rw [List.length_take, hH1Eq]; omega)
  have hClNot1006 : ∀ a : BitVec 10, a ≠ 1006#10 → fCl.mem a = fs.mem a := fun a ha => by
    rw [mCl]; simp [beq_false_of_ne ha]
  obtain ⟨fs', rB, pc', x2', x8', x9', x14', x13', x6', x15', f0', hFn', hDn', f123B, hmOutB⟩ :=
    sg_batch_half1b (clks := cB) pcCl x2Cl x8Cl x9Cl x14Cl x13Cl x6Cl f0Cl
      (by rw [hClNot1006 1016#10 (by decide)]; exact hmod)
      (by rw [← memReadWords_eq_fsReadWords] at hkn ⊢
          rw [← hkn]
          exact memReadWords_congr_sg fun j hj =>
            hClNot1006 _ (by intro h; have := congrArg BitVec.toNat h; simp at this; omega))
      hb hg0 hgLt hiter h30 hiter' hmatEq
      (by rw [← hfMem]; exact memSignedVal_congr fun j hj =>
            hClNot1006 _ (by intro h; have := congrArg BitVec.toNat h; simp at this; omega))
      (by rw [← hgMem]; exact memSignedVal_congr fun j hj =>
            hClNot1006 _ (by intro h; have := congrArg BitVec.toNat h; simp at this; omega))
      (by have hEq : memReadWords fCl.mem 982 8 = memReadWords fs.mem 982 8 :=
            memReadWords_congr_sg fun j hj =>
              hClNot1006 _ (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)
          rw [hEq]; exact hdMem)
      (by have hEq : memReadWords fCl.mem 990 8 = memReadWords fs.mem 990 8 :=
            memReadWords_congr_sg fun j hj =>
              hClNot1006 _ (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)
          rw [hEq]; exact heMem)
      (by dsimp only [cB, nA]; rw [List.length_drop, hH1Eq]; omega)
  have hfull : XyzzRun (sgBatchHalf1Pcs modN b) (sgBatchHalf1Obs modN b) fs clks fs' :=
    xyzzRun_cast (rA.trans rB)
      (by simp only [sgBatchHalf1Pcs, List.append_assoc])
      (by simp only [sgBatchHalf1Obs, List.append_assoc])
      hSp.symm
  exact ⟨fs', hfull, pc', x2', x8', x9', x14', x13', x6', x15', f0',
    by rw [hmOutB 1006#10 (Or.inr (Or.inr (by decide))), mCl]
       simp only [beq_self_eq_true, ↓reduceIte, hs30m],
    hFn', hDn',
    ⟨f123B.1.trans f123A.1, f123B.2.1.trans f123A.2.1, f123B.2.2.trans f123A.2.2⟩,
    fun a ha => by
      rw [hmOutB a (by omega)]
      exact hClNot1006 a (by intro h; subst h; simp at ha)⟩

private theorem sg_batch_half2a {fs : XyzzFastState} {ra : BitVec 32}
    {modN : Bool} {g0 e0 b : Nat} {dk fk gk dk' fk' gk' : Int} {mat mat' m30 : DivstepMat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x05f0#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (hx8 : fs.getR .x8 = BitVec.ofInt 32 m30.q) (hx9 : fs.getR .x9 = BitVec.ofInt 32 m30.r)
    (hx14 : fs.getR .x14 = ra) (hx13 : fs.getR .x13 = BitVec.ofNat 32 (19 - b))
    (hx6 : fs.getR .x6 = BitVec.ofNat 32 (sgLimbs b))
    (hf0 : fs.f0.entries = [])
    (hmod : fs.mem 1016#10 = if modN then 1#32 else 0#32)
    (hkn : fsReadWords fs 683 4 = roConstKNLo4Words)
    (hb : b < 19) (hg0 : 0 < g0) (hgLt : g0 < (if modN then n256 else p256))
    (hiter : divstep2Iter (30 * b) 1 ((if modN then n256 else p256 : Nat) : Int) (g0 : Int) =
      (dk, fk, gk, mat))
    (h30 : divstep2Iter 30 dk fk gk = (dk', fk', gk', m30))
    (hiter' : divstep2Iter (30 * (b + 1)) 1
      ((if modN then n256 else p256 : Nat) : Int) (g0 : Int) = (dk', fk', gk', mat'))
    (hmatEq : mat' = m30.mul mat)
    (hfMem : memSignedVal fs.mem 964 (sgLimbs b) = fk)
    (hgMem : memSignedVal fs.mem 955 (sgLimbs b) = gk)
    (hdMem : (xyzzWordsVal (memReadWords fs.mem 982 8) : Int) %
        ((if modN then n256 else p256 : Nat) : Int) =
      (mat.v * (e0 : Int)) % ((if modN then n256 else p256 : Nat) : Int))
    (heMem : (xyzzWordsVal (memReadWords fs.mem 990 8) : Int) %
        ((if modN then n256 else p256 : Nat) : Int) =
      (mat.r * (e0 : Int)) % ((if modN then n256 else p256 : Nat) : Int))
    (hclks : clks.length = 36 + 30 * sgLimbs b + sgDeSelSteps modN) :
    let M : Nat := if modN then n256 else p256
    let nFg := sgLimbs b
    ∃ fDe2 : XyzzFastState,
      XyzzRun (blockPcs 0x05f0 sgLpC1Steps ++ [0x05f8#32] ++ sgUpdateFgPcs nFg ++
          [0x05fa#32, 0x05fc#32] ++ sgUpdateDeSelPcs modN)
        ([sgNs 0x05f0#32, sgNs 0x05f2#32, sgNs 0x05f4#32, sgNs 0x05f6#32, sgNs 0x05f8#32] ++
          sgUpdateFgObs (BitVec.ofNat 32 (4 * 955)) 0x0eec#32 nFg ++
          [sgNs 0x05fa#32, sgNs 0x05fc#32] ++
          sgUpdateDeSelObs modN (BitVec.ofNat 32 (4 * 990))) fs clks fDe2 ∧
      fDe2.pc = 0x05fe#32 ∧ fDe2.getR .x2 = 0x0eec#32 ∧
      fDe2.f0.entries = [BitVec.ofNat 32 nFg, ra, BitVec.ofNat 32 (19 - b)] ∧
      memSignedVal fDe2.mem 955 nFg = gk' ∧
      (xyzzWordsVal (memReadWords fDe2.mem 990 8) : Int) % (M : Int) =
        (mat'.r * (e0 : Int)) % (M : Int) ∧
      F123Eq fDe2 fs ∧
      (∀ a : BitVec 10, a.toNat < 955 ∨ (964 ≤ a.toNat ∧ a.toNat < 990) ∨ 998 ≤ a.toNat →
        fDe2.mem a = fs.mem a) := by
  intro M nFg
  have hBnd := by
    cases modN with
    | false => exact divstep2_round_limb_bound_p256 hg0 hgLt b (by omega) dk fk gk mat hiter
    | true => exact divstep2_round_limb_bound_n256 hg0 hgLt b (by omega) dk fk gk mat hiter
  have hBnd' := by
    cases modN with
    | false =>
      exact divstep2_round_limb_bound_p256 hg0 hgLt (b + 1) (by omega) dk' fk' gk' mat' hiter'
    | true =>
      exact divstep2_round_limb_bound_n256 hg0 hgLt (b + 1) (by omega) dk' fk' gk' mat' hiter'
  rcases hBnd with ⟨_, _, _, _, hfkOdd, hdkOdd, _⟩
  rcases hBnd' with ⟨_, _, hgk'Lo, hgk'Hi, _, _, _⟩
  have hm30Props := divstep2Iter_basic_props 30 dk fk gk hdkOdd hfkOdd dk' fk' gk' m30 h30
  have hApply := divstep2Iter_apply_eq 30 dk fk gk hfkOdd dk' fk' gk' m30 h30
  have hLimbPos : 1 ≤ nFg ∧ nFg ≤ 8 := by
    dsimp only [nFg]; rw [sgLimbs_eq_formula (by omega)]; omega
  have hQInt : (BitVec.ofInt 32 m30.q).toInt = m30.q := by
    rw [BitVec.toInt_ofInt]
    have := hm30Props.2.2.2.2.2.2
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hRInt : (BitVec.ofInt 32 m30.r).toInt = m30.r := by
    rw [BitVec.toInt_ofInt]
    have := hm30Props.2.2.2.2.2.2
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hAnti : sgLimbs (b + 1) ≤ nFg := sgLimbs_anti (by omega)
  have hPowMono :
      (2 ^ (32 * (sgLimbs (b + 1) + 1) - 1) : Int) ≤ (2 ^ (32 * (nFg + 1) - 1) : Int) := by
    have : 2 ^ (32 * (sgLimbs (b + 1) + 1) - 1) ≤ 2 ^ (32 * (nFg + 1) - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  let nDe := sgDeSelSteps modN
  have hLen : clks.length = 36 + 30 * nFg + nDe := hclks
  let cC1 := clks.take 4; let cJF2 := clks[4]'(by omega)
  let cFg2 := (clks.drop 5).take (30 * nFg + 29)
  let cAe := clks[34 + 30 * nFg]'(by omega); let cJD2 := clks[35 + 30 * nFg]'(by omega)
  let cDe2 := clks.drop (36 + 30 * nFg)
  have hSplit : clks = cC1 ++ [cJF2] ++ cFg2 ++ [cAe] ++ [cJD2] ++ cDe2 := by
    calc clks = cC1 ++ clks.drop 4 := (List.take_append_drop 4 clks).symm
      _ = cC1 ++ [cJF2] ++ clks.drop 5 := by
          rw [xyzz_drop_split1 clks 4 (by omega)]; simp [cJF2]
      _ = cC1 ++ [cJF2] ++ cFg2 ++ clks.drop (34 + 30 * nFg) := by
          rw [xyzz_drop_cut clks 5 (30 * nFg + 29),
            show 5 + (30 * nFg + 29) = 34 + 30 * nFg by omega]
          simp [cFg2]
      _ = cC1 ++ [cJF2] ++ cFg2 ++ [cAe] ++ clks.drop (35 + 30 * nFg) := by
          rw [xyzz_drop_split1 clks (34 + 30 * nFg) (by omega),
            show 34 + 30 * nFg + 1 = 35 + 30 * nFg by omega]
          simp [cAe]
      _ = _ := by
          rw [xyzz_drop_split1 clks (35 + 30 * nFg) (by omega),
            show 35 + 30 * nFg + 1 = 36 + 30 * nFg by omega]
          simp [cJD2, cDe2]
  have hC := sgRun_certs
  -- C1 + jal sg_update_fg (g_new at 955)
  have rC1 := xyzzRun_block_anyClks 0x05f0 sgLpC1Steps cC1 fs hpc
    (by dsimp only [cC1]; rw [List.length_take, hLen]; simp [sgLpC1Steps]; omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
      rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _, _⟩
      dsimp only at hf0; subst f0_
      simp only [blockReady0, blockReady, sgLpC1Steps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getFifo, XyzzFastState.setFifo,
        BioFifo.writable, BioFifo.push, bioFifoDepth]
      simp)
  obtain ⟨fC1, hfC1Eq⟩ : ∃ s, execXyzzBlock0 sgLpC1Steps fs = s := ⟨_, rfl⟩
  rw [hfC1Eq] at rC1
  have pcC1 : fC1.pc = 0x05f8#32 := by
    rw [← hfC1Eq]; exact execXyzzBlock0_pc sgLpC1Steps 0x05f0 fs hpc (by decide) (by decide)
  have hObsC1 : blockObs0 0x05f0 sgLpC1Steps fs =
      [sgNs 0x05f0#32, sgNs 0x05f2#32, sgNs 0x05f4#32, sgNs 0x05f6#32] := by
    simp only [blockObs0, blockObs, sgLpC1Steps, List.length_cons, List.length_nil, List.replicate,
      fastOpObs, sgNs]
  have hfC1 : fC1.getR .x2 = 0x0eec#32 ∧ fC1.getR .x10 = BitVec.ofNat 32 (4 * 955) ∧
      fC1.getR .x8 = BitVec.ofInt 32 m30.q ∧ fC1.getR .x9 = BitVec.ofInt 32 m30.r ∧
      fC1.getR .x6 = BitVec.ofNat 32 nFg ∧
      fC1.f0.entries = [BitVec.ofNat 32 nFg, ra, BitVec.ofNat 32 (19 - b)] ∧
      F123Eq fC1 fs ∧ fC1.mem = fs.mem := by
    rw [← hfC1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _, _⟩
    dsimp only at hf0; subst f0_
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp hx8 hx9 hx14 hx13 hx6
    simp only [execXyzzBlock0, execXyzzBlock, sgLpC1Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.getFifo,
      XyzzFastState.setFifo, BioFifo.writable, BioFifo.push, SReg.toReg, BioRegs.get, BioRegs.set,
      hsp, hx8, hx9, hx14, hx13, hx6, BitVec.zero_add, F123Eq]
    exact ⟨trivial, by decide, trivial, trivial, rfl, by simp [bioFifoDepth, nFg],
      ⟨trivial, trivial, trivial⟩, trivial⟩
  clear hfC1Eq
  rcases hfC1 with ⟨x2_C1, x10_C1, x8_C1, x9_C1, x6_C1, f0_C1, f123_C1, mC1⟩
  have rJF2 := xyzzRun_step1 0x05f8 2 (.jal .x1 0x29c#32) cJF2 fC1 pcC1
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fJF2, hfJF2Eq⟩ : ∃ s, execXyzzOp cJF2 (.jal .x1 0x29c#32) 2 fC1 = s := ⟨_, rfl⟩
  rw [hfJF2Eq] at rJF2
  have hfJF2 : fJF2.pc = 0x0894#32 ∧ fJF2.getR .x1 = 0x05fa#32 ∧ fJF2.getR .x2 = 0x0eec#32 ∧
      fJF2.getR .x10 = BitVec.ofNat 32 (4 * 955) ∧
      fJF2.getR .x8 = BitVec.ofInt 32 m30.q ∧ fJF2.getR .x9 = BitVec.ofInt 32 m30.r ∧
      fJF2.getR .x6 = BitVec.ofNat 32 nFg ∧ FifosEq fJF2 fC1 ∧ fJF2.mem = fs.mem := by
    rw [← hfJF2Eq]
    rcases fC1 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at mC1
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_C1 x10_C1 x8_C1 x9_C1 x6_C1
    dsimp only at pcC1; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_C1, x10_C1, x8_C1, x9_C1, x6_C1, mC1, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfJF2Eq
  rcases hfJF2 with ⟨pcJF2, x1_JF2, x2_JF2, x10_JF2, x8_JF2, x9_JF2, x6_JF2, ffJF2, mJF2⟩
  obtain ⟨fFg2, rFg2, pcFg2, _, x2_Fg2, x8_Fg2, x9_Fg2, _, hGnewEq, ffFg2, hprFg2⟩ :=
    xyzz_sg_update_fg_spec (fs := fJF2) (dstW := 955) (n := nFg) (clks := cFg2)
      pcJF2 x2_JF2 x1_JF2 x10_JF2 x8_JF2 x9_JF2 x6_JF2 hLimbPos.1 hLimbPos.2 (Or.inl rfl)
      (by rw [hQInt, hRInt]; exact hm30Props.2.2.2.2.2.2)
      (by rw [hQInt, hRInt, mJF2, hfMem, hgMem, hApply.2]; exact Int.dvd_mul_right ..)
      (by rw [hQInt, hRInt, mJF2, hfMem, hgMem, hApply.2]
          have := Int.mul_le_mul_of_nonneg_right (Int.le_trans (Int.neg_le_neg hPowMono) hgk'Lo)
            (by decide : (0 : Int) ≤ 2 ^ 30)
          grind)
      (by rw [hQInt, hRInt, mJF2, hfMem, hgMem, hApply.2]
          have := Int.mul_lt_mul_of_pos_right (Int.lt_of_lt_of_le hgk'Hi hPowMono)
            (by decide : (0 : Int) < 2 ^ 30)
          grind)
      (validRetPc_of_check sgRunRetPcs_ok (by simp))
      (by dsimp only [cFg2]; rw [List.length_take, List.length_drop, hLen]; omega)
  have hGnewVal : memSignedVal fFg2.mem 955 nFg = gk' := by
    rw [hQInt, hRInt, mJF2, hfMem, hgMem, hApply.2] at hGnewEq
    have h2 : (2 ^ 30 : Int) ≠ 0 := by decide
    exact Int.eq_of_mul_eq_mul_right h2 (by grind)
  -- addi x10, sp, 0x8c (990); jal sg_update_de_sel (e_new at 990)
  have rAe := xyzzRun_step1 0x05fa 2 (.addi .x10 .x2 0x8c#32) cAe fFg2 pcFg2
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fAe, hfAeEq⟩ : ∃ s, execXyzzOp cAe (.addi .x10 .x2 0x8c#32) 2 fFg2 = s := ⟨_, rfl⟩
  rw [hfAeEq] at rAe
  have rJD2 := xyzzRun_step1 0x05fc 2 (.jal .x1 0xffffff98#32) cJD2 fAe
    (by rw [← hfAeEq]; simp [execXyzzOp, pcFg2])
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fJD2, hfJD2Eq⟩ : ∃ s, execXyzzOp cJD2 (.jal .x1 0xffffff98#32) 2 fAe = s := ⟨_, rfl⟩
  rw [hfJD2Eq] at rJD2
  have hfJD2 : fJD2.pc = 0x0594#32 ∧ fJD2.getR .x1 = 0x05fe#32 ∧ fJD2.getR .x2 = 0x0eec#32 ∧
      fJD2.getR .x10 = BitVec.ofNat 32 (4 * 990) ∧
      fJD2.getR .x8 = BitVec.ofInt 32 m30.q ∧ fJD2.getR .x9 = BitVec.ofInt 32 m30.r ∧
      FifosEq fJD2 fFg2 ∧ fJD2.mem = fFg2.mem := by
    rw [← hfJD2Eq, ← hfAeEq]
    rcases fFg2 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_Fg2 x8_Fg2 x9_Fg2
    dsimp only at pcFg2; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_Fg2, x8_Fg2, x9_Fg2, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, by decide, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfAeEq hfJD2Eq
  rcases hfJD2 with ⟨pcJD2, x1_JD2, x2_JD2, x10_JD2, x8_JD2, x9_JD2, ffJD2, mJD2⟩
  obtain ⟨fDe2, rDe2, pcDe2, _, x2_De2, hEnewMod, ffDe2, hprDe2⟩ :=
    xyzz_sg_update_de_sel_spec (fs := fJD2) (dstW := 990) (modN := modN) (clks := cDe2)
      pcJD2 x2_JD2 x1_JD2 x10_JD2 x8_JD2 x9_JD2
      (by rw [mJD2, hprFg2 1016#10 (by simp; omega), mJF2]; exact hmod)
      (by rw [← memReadWords_eq_fsReadWords] at hkn ⊢
          rw [← hkn]
          exact memReadWords_congr_sg fun j hj => by
            rw [mJD2, hprFg2 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), mJF2])
      (Or.inl rfl) (by rw [hQInt, hRInt]; exact hm30Props.2.2.2.2.2.2)
      (validRetPc_of_check sgRunRetPcs_ok (by simp))
      (by dsimp only [cDe2, nDe]; rw [List.length_drop, hLen]; omega)
  have hEnewVal : (xyzzWordsVal (memReadWords fDe2.mem 990 8) : Int) % (M : Int) =
      (mat'.r * (e0 : Int)) % (M : Int) := by
    have hd1 : memReadWords fJD2.mem 982 8 = memReadWords fs.mem 982 8 :=
      memReadWords_congr_sg fun j hj => by
        rw [mJD2, hprFg2 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega)), mJF2]
    have he1 : memReadWords fJD2.mem 990 8 = memReadWords fs.mem 990 8 :=
      memReadWords_congr_sg fun j hj => by
        rw [mJD2, hprFg2 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega)), mJF2]
    rw [hEnewMod, hQInt, hRInt, hd1, he1, hmatEq]
    exact lin_comb_mod_eq hdMem heMem
  have hRunA : XyzzRun (blockPcs 0x05f0 sgLpC1Steps ++ [0x05f8#32] ++ sgUpdateFgPcs nFg ++
        [0x05fa#32, 0x05fc#32] ++ sgUpdateDeSelPcs modN)
      ([sgNs 0x05f0#32, sgNs 0x05f2#32, sgNs 0x05f4#32, sgNs 0x05f6#32, sgNs 0x05f8#32] ++
        sgUpdateFgObs (BitVec.ofNat 32 (4 * 955)) 0x0eec#32 nFg ++
        [sgNs 0x05fa#32, sgNs 0x05fc#32] ++
        sgUpdateDeSelObs modN (BitVec.ofNat 32 (4 * 990))) fs clks fDe2 :=
    xyzzRun_cast (((((rC1.trans rJF2).trans rFg2).trans rAe).trans rJD2).trans rDe2)
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by
        rw [hObsC1]
        simp only [fastOpObs, sgNs, List.append_assoc, List.cons_append, List.nil_append])
      hSplit.symm
  have hGnewDe2 : memSignedVal fDe2.mem 955 nFg = gk' := by
    rw [← hGnewVal]
    exact memSignedVal_congr fun j hj => by
      rw [hprDe2 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), mJD2]
  exact ⟨fDe2, hRunA, pcDe2, x2_De2,
    by rw [ffDe2.1, ffJD2.1, ffFg2.1, ffJF2.1]; exact f0_C1, hGnewDe2, hEnewVal,
    ⟨ffDe2.2.1.trans (ffJD2.2.1.trans (ffFg2.2.1.trans (ffJF2.2.1.trans f123_C1.1))),
     ffDe2.2.2.1.trans (ffJD2.2.2.1.trans (ffFg2.2.2.1.trans (ffJF2.2.2.1.trans f123_C1.2.1))),
     ffDe2.2.2.2.trans (ffJD2.2.2.2.trans (ffFg2.2.2.2.trans (ffJF2.2.2.2.trans f123_C1.2.2)))⟩,
    fun a ha => by
      rcases ha with h1 | ⟨h2, h3⟩ | h4
      · rw [hprDe2 a (Or.inl (by omega)), mJD2, hprFg2 a (Or.inl (by omega)), mJF2]
      · rw [hprDe2 a (Or.inl (by omega)), mJD2, hprFg2 a (Or.inr (by omega)), mJF2]
      · rw [hprDe2 a (Or.inr (by omega)), mJD2, hprFg2 a (Or.inr (by omega)), mJF2]⟩

private theorem sg_batch_half2 {fs : XyzzFastState} {ra : BitVec 32}
    {modN : Bool} {g0 e0 b : Nat} {dk fk gk dk' fk' gk' : Int} {mat mat' m30 : DivstepMat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x05f0#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (hx8 : fs.getR .x8 = BitVec.ofInt 32 m30.q) (hx9 : fs.getR .x9 = BitVec.ofInt 32 m30.r)
    (hx14 : fs.getR .x14 = ra) (hx13 : fs.getR .x13 = BitVec.ofNat 32 (19 - b))
    (hx6 : fs.getR .x6 = BitVec.ofNat 32 (sgLimbs b))
    (hf0 : fs.f0.entries = [])
    (hmod : fs.mem 1016#10 = if modN then 1#32 else 0#32)
    (hkn : fsReadWords fs 683 4 = roConstKNLo4Words)
    (hb : b < 19) (hg0 : 0 < g0) (hgLt : g0 < (if modN then n256 else p256))
    (hiter : divstep2Iter (30 * b) 1 ((if modN then n256 else p256 : Nat) : Int) (g0 : Int) =
      (dk, fk, gk, mat))
    (h30 : divstep2Iter 30 dk fk gk = (dk', fk', gk', m30))
    (hiter' : divstep2Iter (30 * (b + 1)) 1
      ((if modN then n256 else p256 : Nat) : Int) (g0 : Int) = (dk', fk', gk', mat'))
    (hmatEq : mat' = m30.mul mat)
    (hfMem : memSignedVal fs.mem 964 (sgLimbs b) = fk)
    (hgMem : memSignedVal fs.mem 955 (sgLimbs b) = gk)
    (hfNewMem : memSignedVal fs.mem 973 (sgLimbs b) = fk')
    (hdMem : (xyzzWordsVal (memReadWords fs.mem 982 8) : Int) %
        ((if modN then n256 else p256 : Nat) : Int) =
      (mat.v * (e0 : Int)) % ((if modN then n256 else p256 : Nat) : Int))
    (heMem : (xyzzWordsVal (memReadWords fs.mem 990 8) : Int) %
        ((if modN then n256 else p256 : Nat) : Int) =
      (mat.r * (e0 : Int)) % ((if modN then n256 else p256 : Nat) : Int))
    (hdNewMem : (xyzzWordsVal (memReadWords fs.mem 998 8) : Int) %
        ((if modN then n256 else p256 : Nat) : Int) =
      (mat'.v * (e0 : Int)) % ((if modN then n256 else p256 : Nat) : Int))
    (hclks : clks.length = 102 + 36 * sgLimbs b + sgDeSelSteps modN) :
    let M : Nat := if modN then n256 else p256
    let nFg := sgLimbs b
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x05f0 sgLpC1Steps ++ [0x05f8#32] ++ sgUpdateFgPcs nFg ++
          [0x05fa#32, 0x05fc#32] ++ sgUpdateDeSelPcs modN ++ blockPcs 0x05fe sgLpC2Steps ++
          [0x0606#32] ++ copyWPcs (nFg + 1) ++ blockPcs 0x0608 sgLpC3Steps ++ [0x060c#32] ++
          copyW8Pcs ++ [0x060e#32])
        ([sgNs 0x05f0#32, sgNs 0x05f2#32, sgNs 0x05f4#32, sgNs 0x05f6#32, sgNs 0x05f8#32] ++
          sgUpdateFgObs (BitVec.ofNat 32 (4 * 955)) 0x0eec#32 nFg ++
          [sgNs 0x05fa#32, sgNs 0x05fc#32] ++ sgUpdateDeSelObs modN (BitVec.ofNat 32 (4 * 990)) ++
          [sgNs 0x05fe#32, sgNs 0x0600#32, sgNs 0x0602#32, sgNs 0x0604#32, sgNs 0x0606#32] ++
          copyWObs (0x0eec#32 + 36#32) (0x0eec#32 + 72#32) (nFg + 1) ++
          [sgNs 0x0608#32, sgNs 0x060a#32, sgNs 0x060c#32] ++
          copyW8Obs (0x0eec#32 + 108#32) (0x0eec#32 + 172#32) ++ [sgNs 0x060e#32]) fs clks fs' ∧
      fs'.pc = 0x05b0#32 ∧ fs'.getR .x2 = 0x0eec#32 ∧
      fs'.f0.entries = [ra, BitVec.ofNat 32 (20 - (b + 1))] ∧
      memSignedVal fs'.mem 964 (sgLimbs (b + 1)) = fk' ∧
      memSignedVal fs'.mem 955 (sgLimbs (b + 1)) = gk' ∧
      (xyzzWordsVal (memReadWords fs'.mem 982 8) : Int) % (M : Int) =
        (mat'.v * (e0 : Int)) % (M : Int) ∧
      (xyzzWordsVal (memReadWords fs'.mem 990 8) : Int) % (M : Int) =
        (mat'.r * (e0 : Int)) % (M : Int) ∧
      F123Eq fs' fs ∧ MemPresOutside 955 998 fs'.mem fs.mem := by
  intro M nFg
  have hBnd' := by
    cases modN with
    | false =>
      exact divstep2_round_limb_bound_p256 hg0 hgLt (b + 1) (by omega) dk' fk' gk' mat' hiter'
    | true =>
      exact divstep2_round_limb_bound_n256 hg0 hgLt (b + 1) (by omega) dk' fk' gk' mat' hiter'
  rcases hBnd' with ⟨hfk'Lo, hfk'Hi, hgk'Lo, hgk'Hi, _, _, _⟩
  have hLimbPos : 1 ≤ nFg ∧ nFg ≤ 8 := by
    dsimp only [nFg]; rw [sgLimbs_eq_formula (by omega)]; omega
  have hAnti : sgLimbs (b + 1) ≤ nFg := sgLimbs_anti (by omega)
  let nDe := sgDeSelSteps modN
  have hLen : clks.length = 102 + 36 * nFg + nDe := hclks
  let cA := clks.take (36 + 30 * nFg + nDe)
  let cC2 := (clks.drop (36 + 30 * nFg + nDe)).take 4
  let cJCw := clks[40 + 30 * nFg + nDe]'(by omega)
  let cCw := (clks.drop (41 + 30 * nFg + nDe)).take (6 * (nFg + 1) + 1)
  let cC3 := (clks.drop (48 + 36 * nFg + nDe)).take 2
  let cJC8 := clks[50 + 36 * nFg + nDe]'(by omega)
  let cC8 := (clks.drop (51 + 36 * nFg + nDe)).take 50
  let cJL := clks[101 + 36 * nFg + nDe]'(by omega)
  have hSplit : clks = cA ++ cC2 ++ [cJCw] ++ cCw ++ cC3 ++ [cJC8] ++ cC8 ++ [cJL] := by
    calc clks = cA ++ clks.drop (36 + 30 * nFg + nDe) := (List.take_append_drop _ clks).symm
      _ = cA ++ cC2 ++ clks.drop (40 + 30 * nFg + nDe) := by
          rw [xyzz_drop_cut clks (36 + 30 * nFg + nDe) 4,
            show 36 + 30 * nFg + nDe + 4 = 40 + 30 * nFg + nDe by omega]; simp [cC2]
      _ = cA ++ cC2 ++ [cJCw] ++ clks.drop (41 + 30 * nFg + nDe) := by
          rw [xyzz_drop_split1 clks (40 + 30 * nFg + nDe) (by omega),
            show 40 + 30 * nFg + nDe + 1 = 41 + 30 * nFg + nDe by omega]; simp [cJCw]
      _ = cA ++ cC2 ++ [cJCw] ++ cCw ++ clks.drop (48 + 36 * nFg + nDe) := by
          rw [xyzz_drop_cut clks (41 + 30 * nFg + nDe) (6 * (nFg + 1) + 1),
            show 41 + 30 * nFg + nDe + (6 * (nFg + 1) + 1) = 48 + 36 * nFg + nDe by omega]
          simp [cCw]
      _ = cA ++ cC2 ++ [cJCw] ++ cCw ++ cC3 ++ clks.drop (50 + 36 * nFg + nDe) := by
          rw [xyzz_drop_cut clks (48 + 36 * nFg + nDe) 2,
            show 48 + 36 * nFg + nDe + 2 = 50 + 36 * nFg + nDe by omega]; simp [cC3]
      _ = cA ++ cC2 ++ [cJCw] ++ cCw ++ cC3 ++ [cJC8] ++ clks.drop (51 + 36 * nFg + nDe) := by
          rw [xyzz_drop_split1 clks (50 + 36 * nFg + nDe) (by omega),
            show 50 + 36 * nFg + nDe + 1 = 51 + 36 * nFg + nDe by omega]; simp [cJC8]
      _ = cA ++ cC2 ++ [cJCw] ++ cCw ++ cC3 ++ [cJC8] ++ cC8 ++
            clks.drop (101 + 36 * nFg + nDe) := by
          rw [xyzz_drop_cut clks (51 + 36 * nFg + nDe) 50,
            show 51 + 36 * nFg + nDe + 50 = 101 + 36 * nFg + nDe by omega]; simp [cC8]
      _ = _ := by
          rw [xyzz_drop_split1 clks (101 + 36 * nFg + nDe) (by omega),
            List.drop_eq_nil_of_le (by omega), List.append_nil]
  obtain ⟨fDe2, rA, pcDe2, x2_De2, hf0De2, hGnewVal, hEnewVal, f123A, hprA⟩ :=
    sg_batch_half2a (clks := cA) hpc hsp hx8 hx9 hx14 hx13 hx6 hf0 hmod hkn hb hg0 hgLt hiter
      h30 hiter' hmatEq hfMem hgMem hdMem heMem
      (by dsimp only [cA, nDe]; rw [List.length_take, hLen]; omega)
  have hC := sgRun_certs
  -- C2 + jal copy_w(964, 973, nFg + 1)
  have rC2 := xyzzRun_block_anyClks 0x05fe sgLpC2Steps cC2 fDe2 pcDe2
    (by dsimp only [cC2]; rw [List.length_take, List.length_drop, hLen]; simp [sgLpC2Steps]; omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
      rcases fDe2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _,
        _⟩
      dsimp only at hf0De2; subst f0_
      simp only [blockReady0, blockReady, sgLpC2Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getFifo, BioFifo.readable]
      exact ⟨by simp, trivial, trivial, trivial, trivial⟩)
  obtain ⟨fC2, hfC2Eq⟩ : ∃ s, execXyzzBlock0 sgLpC2Steps fDe2 = s := ⟨_, rfl⟩
  rw [hfC2Eq] at rC2
  have pcC2 : fC2.pc = 0x0606#32 := by
    rw [← hfC2Eq]; exact execXyzzBlock0_pc sgLpC2Steps 0x05fe fDe2 pcDe2 (by decide) (by decide)
  have hObsC2 : blockObs0 0x05fe sgLpC2Steps fDe2 =
      [sgNs 0x05fe#32, sgNs 0x0600#32, sgNs 0x0602#32, sgNs 0x0604#32] := by
    simp only [blockObs0, blockObs, sgLpC2Steps, List.length_cons, List.length_nil, List.replicate,
      fastOpObs, sgNs]
  have hIncN : BitVec.ofNat 32 (sgLimbs b) + 1#32 = BitVec.ofNat 32 (nFg + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [nFg, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hfC2 : fC2.getR .x2 = 0x0eec#32 ∧ fC2.getR .x10 = 0x0eec#32 + 36#32 ∧
      fC2.getR .x11 = 0x0eec#32 + 72#32 ∧ fC2.getR .x12 = BitVec.ofNat 32 (nFg + 1) ∧
      fC2.f0.entries = [ra, BitVec.ofNat 32 (19 - b)] ∧ F123Eq fC2 fDe2 ∧ fC2.mem = fDe2.mem := by
    rw [← hfC2Eq]
    rcases fDe2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _, _⟩
    dsimp only at hf0De2; subst f0_
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_De2
    simp only [execXyzzBlock0, execXyzzBlock, sgLpC2Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.getFifo,
      XyzzFastState.setFifo, BioFifo.pop, SReg.toReg, BioRegs.get, BioRegs.set,
      x2_De2, hIncN, F123Eq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  clear hfC2Eq
  rcases hfC2 with ⟨x2_C2, x10_C2, x11_C2, x12_C2, f0_C2, f123_C2, mC2⟩
  have rJCw := xyzzRun_step1 0x0606 2 (.jal .x1 0xfffffb52#32) cJCw fC2 pcC2
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fJCw, hfJCwEq⟩ : ∃ s, execXyzzOp cJCw (.jal .x1 0xfffffb52#32) 2 fC2 = s := ⟨_, rfl⟩
  rw [hfJCwEq] at rJCw
  have hfJCw : fJCw.pc = 0x0158#32 ∧ fJCw.getR .x1 = 0x0608#32 ∧ fJCw.getR .x2 = 0x0eec#32 ∧
      fJCw.getR .x10 = 0x0eec#32 + 36#32 ∧ fJCw.getR .x11 = 0x0eec#32 + 72#32 ∧
      fJCw.getR .x12 = BitVec.ofNat 32 (nFg + 1) ∧ FifosEq fJCw fC2 ∧ fJCw.mem = fDe2.mem := by
    rw [← hfJCwEq]
    rcases fC2 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at mC2
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_C2 x10_C2 x11_C2 x12_C2
    dsimp only at pcC2; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_C2, x10_C2, x11_C2, x12_C2, mC2, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfJCwEq
  rcases hfJCw with ⟨pcJCw, x1_JCw, x2_JCw, x10_JCw, x11_JCw, x12_JCw, ffJCw, mJCw⟩
  obtain ⟨fCw, rCw, pcCw, _, x2_Cw, _, _, _, _, _, _, ffCw, mCw⟩ :=
    xyzz_copy_w_spec (fs := fJCw) (n := nFg + 1) (clks := cCw) pcJCw x10_JCw x11_JCw x12_JCw x1_JCw
      (by omega) (by decide) (by decide)
      (by rw [show (0x0eec#32 + 36#32 : BitVec 32).toNat = 3856 by decide]; omega)
      (by decide) (by rw [show (0x0eec#32 + 72#32 : BitVec 32).toNat = 3892 by decide]; omega)
      (Or.inl (by rw [show (0x0eec#32 + 36#32 : BitVec 32).toNat = 3856 by decide,
                      show (0x0eec#32 + 72#32 : BitVec 32).toNat = 3892 by decide]; omega))
      (validRetPc_of_check sgRunRetPcs_ok (by simp))
      (by dsimp only [cCw]; rw [List.length_take, List.length_drop, hLen]; omega)
  -- C3 + jal copy_w8(982, 998) + j 0x05b0
  have rC3 := xyzzRun_block_anyClks 0x0608 sgLpC3Steps cC3 fCw pcCw
    (by dsimp only [cC3]; rw [List.length_take, List.length_drop, hLen]; simp [sgLpC3Steps]; omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by simp [blockReady0, blockReady, sgLpC3Steps, fastOpReady])
  obtain ⟨fC3, hfC3Eq⟩ : ∃ s, execXyzzBlock0 sgLpC3Steps fCw = s := ⟨_, rfl⟩
  rw [hfC3Eq] at rC3
  have pcC3 : fC3.pc = 0x060c#32 := by
    rw [← hfC3Eq]; exact execXyzzBlock0_pc sgLpC3Steps 0x0608 fCw pcCw (by decide) (by decide)
  have hObsC3 : blockObs0 0x0608 sgLpC3Steps fCw = [sgNs 0x0608#32, sgNs 0x060a#32] := by
    simp only [blockObs0, blockObs, sgLpC3Steps, List.length_cons, List.length_nil, List.replicate,
      fastOpObs, sgNs]
  have hfC3 : fC3.getR .x2 = 0x0eec#32 ∧ fC3.getR .x10 = 0x0eec#32 + 108#32 ∧
      fC3.getR .x11 = 0x0eec#32 + 172#32 ∧ FifosEq fC3 fCw ∧ fC3.mem = fCw.mem := by
    rw [← hfC3Eq]
    have hspCw := x2_Cw.trans x2_JCw
    rcases fCw with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hspCw
    simp only [execXyzzBlock0, execXyzzBlock, sgLpC3Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hspCw, FifosEq]
    exact ⟨trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfC3Eq
  rcases hfC3 with ⟨x2_C3, x10_C3, x11_C3, ffC3, mC3⟩
  have rJC8 := xyzzRun_step1 0x060c 2 (.jal .x1 0xfffffb4a#32) cJC8 fC3 pcC3
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fJC8, hfJC8Eq⟩ : ∃ s, execXyzzOp cJC8 (.jal .x1 0xfffffb4a#32) 2 fC3 = s := ⟨_, rfl⟩
  rw [hfJC8Eq] at rJC8
  have hfJC8 : fJC8.pc = 0x0156#32 ∧ fJC8.getR .x1 = 0x060e#32 ∧ fJC8.getR .x2 = 0x0eec#32 ∧
      fJC8.getR .x10 = 0x0eec#32 + 108#32 ∧ fJC8.getR .x11 = 0x0eec#32 + 172#32 ∧
      FifosEq fJC8 fC3 ∧ fJC8.mem = fCw.mem := by
    rw [← hfJC8Eq]
    rcases fC3 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at mC3
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_C3 x10_C3 x11_C3
    dsimp only at pcC3; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_C3, x10_C3, x11_C3, mC3, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfJC8Eq
  rcases hfJC8 with ⟨pcJC8, x1_JC8, x2_JC8, x10_JC8, x11_JC8, ffJC8, mJC8⟩
  obtain ⟨fC8, rC8, pcC8, _, x2_C8, _, _, _, _, _, _, ffC8, mC8⟩ :=
    xyzz_copy_w8_spec (fs := fJC8) (clks := cC8) pcJC8 x10_JC8 x11_JC8 x1_JC8
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
      (validRetPc_of_check sgRunRetPcs_ok (by simp))
      (by dsimp only [cC8]; rw [List.length_take, List.length_drop, hLen]; omega)
  have rJL := xyzzRun_step1 0x060e 2 (.jal .x0 0xffffffa2#32) cJL fC8 pcC8
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have hJLEq : execXyzzOp cJL (.jal .x0 0xffffffa2#32) 2 fC8 = { fC8 with pc := 0x05b0#32 } := by
    simp [execXyzzOp, XyzzFastState.setR, pcC8]
  rw [hJLEq] at rJL
  have hfull : XyzzRun (blockPcs 0x05f0 sgLpC1Steps ++ [0x05f8#32] ++ sgUpdateFgPcs nFg ++
        [0x05fa#32, 0x05fc#32] ++ sgUpdateDeSelPcs modN ++ blockPcs 0x05fe sgLpC2Steps ++
        [0x0606#32] ++ copyWPcs (nFg + 1) ++ blockPcs 0x0608 sgLpC3Steps ++ [0x060c#32] ++
        copyW8Pcs ++ [0x060e#32])
      ([sgNs 0x05f0#32, sgNs 0x05f2#32, sgNs 0x05f4#32, sgNs 0x05f6#32, sgNs 0x05f8#32] ++
        sgUpdateFgObs (BitVec.ofNat 32 (4 * 955)) 0x0eec#32 nFg ++
        [sgNs 0x05fa#32, sgNs 0x05fc#32] ++ sgUpdateDeSelObs modN (BitVec.ofNat 32 (4 * 990)) ++
        [sgNs 0x05fe#32, sgNs 0x0600#32, sgNs 0x0602#32, sgNs 0x0604#32, sgNs 0x0606#32] ++
        copyWObs (0x0eec#32 + 36#32) (0x0eec#32 + 72#32) (nFg + 1) ++
        [sgNs 0x0608#32, sgNs 0x060a#32, sgNs 0x060c#32] ++
        copyW8Obs (0x0eec#32 + 108#32) (0x0eec#32 + 172#32) ++ [sgNs 0x060e#32])
      fs clks { fC8 with pc := 0x05b0#32 } :=
    xyzzRun_cast
      (((((((rA.trans rC2).trans rJCw).trans rCw).trans rC3).trans rJC8).trans rC8).trans rJL)
      (by simp only [nFg, List.append_assoc, List.cons_append, List.nil_append])
      (by rw [hObsC2, hObsC3]
          simp only [nFg, fastOpObs, sgNs, List.append_assoc, List.cons_append, List.nil_append])
      hSplit.symm
  -- Verify post-state memory invariants (f, g, d, e, frame)
  have hFOut : memSignedVal fC8.mem 964 (sgLimbs (b + 1)) = fk' := by
    have hEqN : memSignedVal fC8.mem 964 nFg = fk' := by
      rw [← hfNewMem]
      have hRd : memReadWords fC8.mem 964 (nFg + 1) = memReadWords fs.mem 973 (nFg + 1) := by
        have h1 : memReadWords fC8.mem 964 (nFg + 1) = memReadWords fCw.mem 964 (nFg + 1) :=
          memReadWords_congr_sg fun j hj => by
            rw [mC8, show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
              memWriteWords_out (by rw [fsReadWords_length]; omega)
                (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), mJC8]
        have h2 : memReadWords fCw.mem 964 (nFg + 1) = fsReadWords fJCw 973 (nFg + 1) := by
          rw [mCw, show (0x0eec#32 + 36#32 : BitVec 32).toNat / 4 = 964 by decide,
            show (0x0eec#32 + 72#32 : BitVec 32).toNat / 4 = 973 by decide]
          let ws := fsReadWords fJCw 973 (nFg + 1)
          have hL : ws.length = nFg + 1 := fsReadWords_length ..
          change memReadWords (memWriteWords fJCw.mem 964 ws) 964 (nFg + 1) = ws
          rw [← hL]
          exact (memReadWords_eq_fsReadWords
            { fJCw with mem := memWriteWords fJCw.mem 964 ws } 964 ws.length).trans
            (fsReadWords_memWriteWords_same fJCw 964 ws (by rw [hL]; omega))
        rw [h1, h2, ← memReadWords_eq_fsReadWords]
        exact memReadWords_congr_sg fun j hj => by
          rw [mJCw, hprA _ (Or.inr (Or.inl ⟨by rw [BitVec.toNat_ofNat]; omega,
            by rw [BitVec.toNat_ofNat]; omega⟩))]
      have hElem : ∀ j ≤ nFg,
          fC8.mem (BitVec.ofNat 10 (964 + j)) = fs.mem (BitVec.ofNat 10 (973 + j)) := by
        intro j hj
        have hGet := congrArg (fun l => l[j]?) hRd
        have hAt : ∀ (m : BitVec 10 → BitVec 32) (b l k : Nat), k < l →
            (memReadWords m b l)[k]? = some (m (BitVec.ofNat 10 (b + k))) := by
          intro m b l; induction l generalizing b with
          | zero => intro k hk; omega
          | succ l' ih =>
            intro k hk; cases k with
            | zero => simp [memReadWords]
            | succ k' =>
              simp only [memReadWords, List.getElem?_cons_succ]
              rw [ih (b + 1) k' (by omega), show b + 1 + k' = b + (k' + 1) by omega]
        rw [hAt fC8.mem 964 (nFg + 1) j (by omega), hAt fs.mem 973 (nFg + 1) j (by omega)] at hGet
        exact Option.some.inj hGet
      have hRdLo : memReadWords fC8.mem 964 nFg = memReadWords fs.mem 973 nFg := by
        have hShift : ∀ (b1 b2 k : Nat),
            (∀ j, j < k →
              fC8.mem (BitVec.ofNat 10 (b1 + j)) = fs.mem (BitVec.ofNat 10 (b2 + j))) →
            memReadWords fC8.mem b1 k = memReadWords fs.mem b2 k := by
          intro b1 b2 k; induction k generalizing b1 b2 with
          | zero => intro _; rfl
          | succ k' ih =>
            intro h; simp only [memReadWords]; congr 1
            · simpa using h 0 (Nat.zero_lt_succ k')
            · exact ih (b1 + 1) (b2 + 1) fun j hj => by
                rw [Nat.add_right_comm, Nat.add_right_comm b2]
                exact h (j + 1) (Nat.succ_lt_succ hj)
        exact hShift 964 973 nFg fun j hj => hElem j (by omega)
      unfold memSignedVal
      rw [hRdLo, hElem nFg (Nat.le_refl _)]
    rw [memSignedVal_shrink hAnti (hEqN.symm ▸ hfk'Lo) (hEqN.symm ▸ hfk'Hi), hEqN]
  have hGOut : memSignedVal fC8.mem 955 (sgLimbs (b + 1)) = gk' := by
    have hEqN : memSignedVal fC8.mem 955 nFg = gk' := by
      rw [← hGnewVal]
      exact memSignedVal_congr fun j hj => by
        rw [mC8, show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
          memWriteWords_out (by rw [fsReadWords_length]; omega)
            (Or.inl (by rw [BitVec.toNat_ofNat]; omega)),
          mJC8, mCw, show (0x0eec#32 + 36#32 : BitVec 32).toNat / 4 = 964 by decide,
          memWriteWords_out (by rw [fsReadWords_length]; omega)
            (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), mJCw]
    rw [memSignedVal_shrink hAnti (hEqN.symm ▸ hgk'Lo) (hEqN.symm ▸ hgk'Hi), hEqN]
  have hDOut : (xyzzWordsVal (memReadWords fC8.mem 982 8) : Int) % (M : Int) =
      (mat'.v * (e0 : Int)) % (M : Int) := by
    have hRd : memReadWords fC8.mem 982 8 = memReadWords fs.mem 998 8 := by
      rw [mC8, show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
        show (0x0eec#32 + 172#32 : BitVec 32).toNat / 4 = 998 by decide]
      have h1 : memReadWords (memWriteWords fJC8.mem 982 (fsReadWords fJC8 998 8)) 982 8 =
          fsReadWords fJC8 998 8 := by
        have hL : (fsReadWords fJC8 998 8).length = 8 := fsReadWords_length ..
        rw [← hL]
        exact (memReadWords_eq_fsReadWords
          { fJC8 with mem := memWriteWords fJC8.mem 982 (fsReadWords fJC8 998 8) } 982 _).trans
          (fsReadWords_memWriteWords_same fJC8 982 _ (by rw [hL]; omega))
      rw [h1, ← memReadWords_eq_fsReadWords]
      exact memReadWords_congr_sg fun j hj => by
        rw [mJC8, mCw, show (0x0eec#32 + 36#32 : BitVec 32).toNat / 4 = 964 by decide,
          memWriteWords_out (by rw [fsReadWords_length]; omega)
            (Or.inr (by rw [fsReadWords_length, BitVec.toNat_ofNat]; omega)),
          mJCw, hprA _ (Or.inr (Or.inr (by rw [BitVec.toNat_ofNat]; omega)))]
    rw [hRd]; exact hdNewMem
  have hEOut : (xyzzWordsVal (memReadWords fC8.mem 990 8) : Int) % (M : Int) =
      (mat'.r * (e0 : Int)) % (M : Int) := by
    have hRd : memReadWords fC8.mem 990 8 = memReadWords fDe2.mem 990 8 :=
      memReadWords_congr_sg fun j hj => by
        rw [mC8, show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
          memWriteWords_out (by rw [fsReadWords_length]; omega)
            (Or.inr (by rw [fsReadWords_length, BitVec.toNat_ofNat]; omega)),
          mJC8, mCw, show (0x0eec#32 + 36#32 : BitVec 32).toNat / 4 = 964 by decide,
          memWriteWords_out (by rw [fsReadWords_length]; omega)
            (Or.inr (by rw [fsReadWords_length, BitVec.toNat_ofNat]; omega)), mJCw]
    rw [hRd]; exact hEnewVal
  refine ⟨{ fC8 with pc := 0x05b0#32 }, hfull, rfl, x2_C8.trans x2_JC8,
    by change fC8.f0.entries = _
       rw [ffC8.1, ffJC8.1, ffC3.1, ffCw.1, ffJCw.1, f0_C2,
         show 19 - b = 20 - (b + 1) by omega],
    hFOut, hGOut, hDOut, hEOut,
    ⟨ffC8.2.1.trans (ffJC8.2.1.trans (ffC3.2.1.trans (ffCw.2.1.trans (ffJCw.2.1.trans
       (f123_C2.1.trans f123A.1))))),
     ffC8.2.2.1.trans (ffJC8.2.2.1.trans (ffC3.2.2.1.trans (ffCw.2.2.1.trans (ffJCw.2.2.1.trans
       (f123_C2.2.1.trans f123A.2.1))))),
     ffC8.2.2.2.trans (ffJC8.2.2.2.trans (ffC3.2.2.2.trans (ffCw.2.2.2.trans (ffJCw.2.2.2.trans
       (f123_C2.2.2.trans f123A.2.2)))))⟩,
    fun a ha => by
      change fC8.mem a = fs.mem a
      rw [mC8, show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
        memWriteWords_out (by rw [fsReadWords_length]; omega) (by rw [fsReadWords_length]; omega),
        mJC8, mCw, show (0x0eec#32 + 36#32 : BitVec 32).toNat / 4 = 964 by decide,
        memWriteWords_out (by rw [fsReadWords_length]; omega) (by rw [fsReadWords_length]; omega),
        mJCw]
      rcases ha with h1 | h2
      · exact hprA a (Or.inl h1)
      · exact hprA a (Or.inr (Or.inr h2))⟩

private theorem sg_batch_step {fs : XyzzFastState} {ra : BitVec 32}
    {modN : Bool} {g0 e0 b : Nat} {dk fk gk : Int} {mat : DivstepMat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x05b0#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (hf0 : fs.f0.entries = [ra, BitVec.ofNat 32 (20 - b)])
    (hmod : fs.mem 1016#10 = if modN then 1#32 else 0#32)
    (hkn : fsReadWords fs 683 4 = roConstKNLo4Words)
    (hb : b < 20) (hg0 : 0 < g0) (hgLt : g0 < (if modN then n256 else p256))
    (hiter : divstep2Iter (30 * b) 1 ((if modN then n256 else p256 : Nat) : Int) (g0 : Int) =
      (dk, fk, gk, mat))
    (hmMem : fs.mem 1006#10 = BitVec.ofInt 32 (-(dk + 1) / 2))
    (hfMem : memSignedVal fs.mem 964 (sgLimbs b) = fk)
    (hgMem : memSignedVal fs.mem 955 (sgLimbs b) = gk)
    (hdMem : (xyzzWordsVal (memReadWords fs.mem 982 8) : Int) %
        ((if modN then n256 else p256 : Nat) : Int) =
      (mat.v * (e0 : Int)) % ((if modN then n256 else p256 : Nat) : Int))
    (heMem : (xyzzWordsVal (memReadWords fs.mem 990 8) : Int) %
        ((if modN then n256 else p256 : Nat) : Int) =
      (mat.r * (e0 : Int)) % ((if modN then n256 else p256 : Nat) : Int))
    (hret : ValidRetPc ra)
    (hclks : clks.length = sgBatchSteps modN b) :
    let M : Nat := if modN then n256 else p256
    ∀ dk' fk' gk' mat',
      divstep2Iter (30 * (b + 1)) 1 (M : Int) (g0 : Int) = (dk', fk', gk', mat') →
      ∃ fs' : XyzzFastState,
        XyzzRun (sgBatchPcs modN b) (sgBatchObs modN b) fs clks fs' ∧
        fs'.pc = (if b = 19 then ra else 0x05b0#32) ∧
        fs'.getR .x2 = 0x0eec#32 ∧
        fs'.f0.entries = (if b = 19 then [] else [ra, BitVec.ofNat 32 (20 - (b + 1))]) ∧
        (b = 19 → fs'.getR .x1 = ra ∧
          fs'.getR .x15 = fs'.mem (BitVec.ofNat 10 (973 + sgLimbs 19)) ∧
          memSignedVal fs'.mem 973 (sgLimbs 19) = fk' ∧
          (xyzzWordsVal (memReadWords fs'.mem 998 8) : Int) % (M : Int) =
            (mat'.v * (e0 : Int)) % (M : Int)) ∧
        (b < 19 →
          fs'.mem 1006#10 = BitVec.ofInt 32 (-(dk' + 1) / 2) ∧
          memSignedVal fs'.mem 964 (sgLimbs (b + 1)) = fk' ∧
          memSignedVal fs'.mem 955 (sgLimbs (b + 1)) = gk' ∧
          (xyzzWordsVal (memReadWords fs'.mem 982 8) : Int) % (M : Int) =
            (mat'.v * (e0 : Int)) % (M : Int) ∧
          (xyzzWordsVal (memReadWords fs'.mem 990 8) : Int) % (M : Int) =
            (mat'.r * (e0 : Int)) % (M : Int)) ∧
        F123Eq fs' fs ∧ MemPresOutside 955 1007 fs'.mem fs.mem := by
  intro M dk' fk' gk' mat' hiter'
  rcases h30 : divstep2Iter 30 dk fk gk with ⟨d30, f30, g30, m30⟩
  have hComp := divstep2Iter_add (30 * b) 30 1 (M : Int) (g0 : Int) dk fk gk mat d30 f30 g30 m30
    hiter h30
  rw [show 30 * b + 30 = 30 * (b + 1) by omega, hiter'] at hComp
  simp only [Prod.mk.injEq] at hComp
  rcases hComp with ⟨hdEq, hfEq, hgEq, hmatEq⟩
  subst d30 f30 g30
  let nH1 := sgBatchHalf1Steps modN b
  have hH1Len : nH1 ≤ clks.length := by
    rw [hclks]; unfold sgBatchSteps nH1
    by_cases h : b = 19
    · subst h; simp
    · simp [h]; omega
  let cH1 := clks.take nH1; let cH2 := clks.drop nH1
  have hSp : clks = cH1 ++ cH2 := (List.take_append_drop nH1 clks).symm
  obtain ⟨f1, r1, pc1, x2_1, x8_1, x9_1, x14_1, x13_1, x6_1, x15_1, f0_1, h1006_1, hFn1, hDn1,
    f123_1, hpr1⟩ := sg_batch_half1 (clks := cH1) hpc hsp hf0 hmod hkn hb hg0 hgLt hiter h30
      hiter' hmatEq hmMem hfMem hgMem hdMem heMem (by
        dsimp only [cH1]; rw [List.length_take]; omega)
  by_cases h19 : b = 19
  · subst h19
    simp only [↓reduceIte, sgBatchSteps] at hclks pc1
    have hc2L : cH2.length = 2 := by dsimp only [cH2, nH1]; rw [List.length_drop, hclks]; omega
    let cMv := cH2[0]'(by omega); let cRt := cH2[1]'(by omega)
    have hSp2 : cH2 = [cMv, cRt] := by
      match h : cH2, hc2L with
      | [a, b], _ => simp [cMv, cRt, h]
    have hC := sgRun_certs
    have rMv := xyzzRun_step1 0x0610 2 (.add .x1 .x0 .x14) cMv f1 pc1
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
    obtain ⟨f2, hf2Eq⟩ : ∃ s, execXyzzOp cMv (.add .x1 .x0 .x14) 2 f1 = s := ⟨_, rfl⟩
    rw [hf2Eq] at rMv
    have hf2 : f2.pc = 0x0612#32 ∧ f2.getR .x1 = ra ∧ f2.getR .x2 = 0x0eec#32 ∧
        f2.getR .x15 = f1.mem (BitVec.ofNat 10 (973 + sgLimbs 19)) ∧
        FifosEq f2 f1 ∧ f2.mem = f1.mem := by
      rw [← hf2Eq]
      rcases f1 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_1 x14_1 x15_1
      dsimp only at pc1; subst pc_
      simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
        BioRegs.set, x2_1, x14_1, x15_1, BitVec.zero_add, FifosEq]
      exact ⟨by decide, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
    clear hf2Eq
    rcases hf2 with ⟨pc2, x1_2, x2_2, x15_2, ff2, m2⟩
    have rRt := xyzzRun_jr_eq (r := .x1) (tgt := ra) (clk := cRt) pc2 x1_2 hret
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hfull : XyzzRun (sgBatchPcs modN 19) (sgBatchObs modN 19) fs clks { f2 with pc := ra } :=
      xyzzRun_cast ((r1.trans rMv).trans rRt)
        (by
          simp only [sgBatchPcs, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append])
        (by simp only [sgBatchObs, ↓reduceIte, fastOpObs, sgNs, List.append_assoc,
              List.cons_append, List.nil_append])
        (by rw [hSp, hSp2]; simp)
    refine ⟨{ f2 with pc := ra }, hfull, by simp, x2_2, by simp [ff2.1, f0_1],
      fun _ => ⟨x1_2, by change f2.getR .x15 = f2.mem _; rw [m2]; exact x15_2,
        by change memSignedVal f2.mem 973 _ = _; rw [m2]; exact hFn1,
        by change (xyzzWordsVal (memReadWords f2.mem 998 8) : Int) % _ = _; rw [m2]; exact hDn1⟩,
      fun h => by omega,
      ⟨ff2.2.1.trans f123_1.1, ff2.2.2.1.trans f123_1.2.1, ff2.2.2.2.trans f123_1.2.2⟩,
      fun a ha => by change f2.mem a = fs.mem a; rw [m2]; exact hpr1 a (by omega)⟩
  · have hb19 : b < 19 := by omega
    simp only [h19, ↓reduceIte, sgBatchSteps] at hclks pc1
    have hLimbPos : 1 ≤ sgLimbs b ∧ sgLimbs b ≤ 8 := by rw [sgLimbs_eq_formula hb]; omega
    obtain ⟨f2, r2, pc2, x2_2, f0_2, hF2, hG2, hD2, hE2, f123_2, hpr2⟩ :=
      sg_batch_half2 (fs := f1) (ra := ra) (modN := modN) (g0 := g0) (e0 := e0) (b := b)
        (clks := cH2) pc1 x2_1 x8_1 x9_1 x14_1 x13_1 x6_1 f0_1
        (by rw [hpr1 1016#10 (Or.inr (Or.inr (by decide)))]; exact hmod)
        (by rw [← memReadWords_eq_fsReadWords]
            rw [← memReadWords_eq_fsReadWords] at hkn
            rw [← hkn]
            exact memReadWords_congr_sg fun j hj =>
              hpr1 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega)))
        hb19 hg0 hgLt hiter h30 hiter' hmatEq
        (by rw [← hfMem]; exact memSignedVal_congr fun j hj =>
              hpr1 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega)))
        (by rw [← hgMem]; exact memSignedVal_congr fun j hj =>
              hpr1 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega)))
        hFn1
        (by have hEq : memReadWords f1.mem 982 8 = memReadWords fs.mem 982 8 :=
              memReadWords_congr_sg fun j hj =>
                hpr1 _ (Or.inr (Or.inl (by rw [BitVec.toNat_ofNat]; omega)))
            rw [hEq]; exact hdMem)
        (by have hEq : memReadWords f1.mem 990 8 = memReadWords fs.mem 990 8 :=
              memReadWords_congr_sg fun j hj =>
                hpr1 _ (Or.inr (Or.inl (by rw [BitVec.toNat_ofNat]; omega)))
            rw [hEq]; exact heMem)
        hDn1
        (by dsimp only [cH2, nH1]; rw [List.length_drop, hclks]; omega)
    have hfull : XyzzRun (sgBatchPcs modN b) (sgBatchObs modN b) fs clks f2 :=
      xyzzRun_cast (r1.trans r2)
        (by simp only [sgBatchPcs, h19, ↓reduceIte, List.append_assoc])
        (by simp only [sgBatchObs, h19, ↓reduceIte, List.append_assoc]) hSp.symm
    exact ⟨f2, hfull, by simp [h19, pc2], x2_2, by simp [h19, f0_2], fun h => absurd h h19,
      fun _ => ⟨by rw [hpr2 1006#10 (by decide)]; exact h1006_1, hF2, hG2, hD2, hE2⟩,
      ⟨f123_2.1.trans f123_1.1, f123_2.2.1.trans f123_1.2.1, f123_2.2.2.trans f123_1.2.2⟩,
      fun a ha => by rw [hpr2 a (by omega)]; exact hpr1 a (by omega)⟩

/-- **Exact `run_safegcd` (`0x059c..0x0612`, 600 steps) Contract:**
For `modN = false` (`M = p256`) or `modN = true` (`M = n256`), `0 < g0 < M`, initial `f = M`
at `964..971`, `g = g0` at `955..962`, `e_sg = e0` at `990..997`, `f0.entries = []`, and
`sp = 0x0eec#32`: returns to `ra` with `f0.entries = []`, `F123Eq`, `d_new` at `998..1005`
matching `(mat600.v * e0) % M`, and `x15 = f_sign` (`0#32` if `f600 = 1`, `0xffffffff#32` if
`f600 = -1`), preserving all memory outside `[955, 1007) ∪ {1016}`. -/
theorem xyzz_run_safegcd_spec {fs : XyzzFastState} {ra : BitVec 32} {modN : Bool} {g0 e0 : Nat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x059c#32) (hsp : fs.getR .x2 = 0x0eec#32) (hra : fs.getR .x1 = ra)
    (ha0 : fs.getR .x10 = if modN then 1#32 else 0#32)
    (hf0 : fs.f0.entries = []) (hkn : fsReadWords fs 683 4 = roConstKNLo4Words)
    (hg0 : 0 < g0) (hgLt : g0 < (if modN then n256 else p256))
    (hfInit : xyzzWordsVal (memReadWords fs.mem 964 8) = if modN then n256 else p256)
    (hgInit : xyzzWordsVal (memReadWords fs.mem 955 8) = g0)
    (heInit : xyzzWordsVal (memReadWords fs.mem 990 8) = e0)
    (hret : ValidRetPc ra) (hclks : clks.length = sgRunSteps modN) :
    let M : Nat := if modN then n256 else p256
    ∀ d600 f600 g600 mat600,
      divstep2Iter 600 1 (M : Int) (g0 : Int) = (d600, f600, g600, mat600) →
      ∃ fs' : XyzzFastState,
        XyzzRun (sgRunPcs modN) (sgRunObs modN) fs clks fs' ∧
        fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.f0.entries = [] ∧
        ((f600 = 1 ∧ fs'.getR .x15 = 0#32) ∨ (f600 = -1 ∧ fs'.getR .x15 = 0xffffffff#32)) ∧
        (xyzzWordsVal (memReadWords fs'.mem 998 8) : Int) % (M : Int) =
          (mat600.v * (e0 : Int)) % (M : Int) ∧
        F123Eq fs' fs ∧
        (∀ a : BitVec 10, (a.toNat < 955 ∨ 1007 ≤ a.toNat) ∧ a ≠ 1016#10 → fs'.mem a = fs.mem a) :=
          by
  intro M d600 f600 g600 mat600 h600
  have hLenAll : clks.length = 45 + ((List.range 20).map (sgBatchSteps modN)).sum := hclks
  let cP1 := clks.take 5; let cJZ := clks[5]'(by omega)
  let cZ8 := (clks.drop 6).take 35; let cP2 := (clks.drop 41).take 4
  let cBat := clks.drop 45
  have hSplit : clks = cP1 ++ [cJZ] ++ cZ8 ++ cP2 ++ cBat := by
    calc clks = cP1 ++ clks.drop 5 := (List.take_append_drop 5 clks).symm
      _ = cP1 ++ [cJZ] ++ clks.drop 6 := by rw [xyzz_drop_split1 clks 5 (by omega)]; simp [cJZ]
      _ = cP1 ++ [cJZ] ++ cZ8 ++ clks.drop 41 := by rw [xyzz_drop_cut clks 6 35]; simp [cZ8]
      _ = _ := by rw [xyzz_drop_cut clks 41 4]; simp [cP2, cBat]
  have hC := sgRun_certs
  -- 1. Pre1 + jal zero_w8(982) + Pre2
  have rP1 := xyzzRun_block_anyClks 0x059c sgRunPre1Steps cP1 fs hpc
    (by dsimp only [cP1]; rw [List.length_take, hLenAll]; simp [sgRunPre1Steps]; omega)
    rfl hC.2.2.2.1 (by
      rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _, _⟩
      dsimp only at hf0; subst f0_
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
      simp only [blockReady0, blockReady, sgRunPre1Steps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR,
        XyzzFastState.writeMem, XyzzFastState.getFifo, XyzzFastState.setFifo, BioFifo.writable,
        BioFifo.push, SReg.toReg, BioRegs.get, hsp]
      exact ⟨by decide, by decide, by decide, by decide, trivial, trivial⟩)
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 sgRunPre1Steps fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rP1
  have pc1 : f1.pc = 0x05a6#32 := by
    rw [← hf1Eq]; exact execXyzzBlock0_pc sgRunPre1Steps 0x059c fs hpc (by decide) (by decide)
  have hObsP1 : blockObs0 0x059c sgRunPre1Steps fs =
      [ sgSt 0x059c#32 (0x0eec#32 + 244#32), sgNs 0x059e#32
      , sgSt 0x05a0#32 (0x0eec#32 + 32#32), sgSt 0x05a2#32 (0x0eec#32 + 68#32)
      , sgNs 0x05a4#32 ] := by
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    simp only [blockObs0, blockObs, sgRunPre1Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, fastOpObs, XyzzFastState.getR,
      XyzzFastState.writeMem, XyzzFastState.getFifo, XyzzFastState.setFifo, SReg.toReg,
      BioRegs.get, hsp, sgSt, sgNs]
  have hf1 : f1.getR .x2 = 0x0eec#32 ∧ f1.getR .x10 = 0x0eec#32 + 108#32 ∧
      f1.f0.entries = [ra] ∧ F123Eq f1 fs ∧
      f1.mem = fun a => if a == 972#10 then 0#32 else if a == 963#10 then 0#32 else
        if a == 1016#10 then (if modN then 1#32 else 0#32) else fs.mem a := by
    rw [← hf1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _, _⟩
    dsimp only at hf0; subst f0_
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp hra ha0
    simp only [execXyzzBlock0, execXyzzBlock, sgRunPre1Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      XyzzFastState.getFifo, XyzzFastState.setFifo, BioFifo.writable, BioFifo.push, SReg.toReg,
      BioRegs.get, BioRegs.set, hsp, hra, ha0,
      show (0x0eec#32 + 0xf4#32 : BitVec 32).extractLsb' 2 10 = 1016#10 by decide,
      show (0x0eec#32 + 0x20#32 : BitVec 32).extractLsb' 2 10 = 963#10 by decide,
      show (0x0eec#32 + 0x44#32 : BitVec 32).extractLsb' 2 10 = 972#10 by decide, F123Eq]
    exact ⟨trivial, trivial, by simp [bioFifoDepth], ⟨trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  rcases hf1 with ⟨x2_1, x10_1, f0_1, f123_1, m1⟩
  have rJZ := xyzzRun_step1 0x05a6 2 (.jal .x1 0xfffffbc0#32) cJZ f1 pc1
    hC.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f2, hf2Eq⟩ : ∃ s, execXyzzOp cJZ (.jal .x1 0xfffffbc0#32) 2 f1 = s := ⟨_, rfl⟩
  rw [hf2Eq] at rJZ
  have hf2 : f2.pc = 0x0166#32 ∧ f2.getR .x1 = 0x05a8#32 ∧ f2.getR .x2 = 0x0eec#32 ∧
      f2.getR .x10 = 0x0eec#32 + 108#32 ∧ FifosEq f2 f1 ∧ f2.mem = f1.mem := by
    rw [← hf2Eq]
    rcases f1 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_1 x10_1
    dsimp only at pc1; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_1, x10_1, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf2Eq
  rcases hf2 with ⟨pc2, x1_2, x2_2, x10_2, ff2, m2⟩
  obtain ⟨f3, rZ8, pc3, _, x2_3, _, _, _, _, ff3, m3⟩ :=
    xyzz_zero_w8_spec (fs := f2) (clks := cZ8) pc2 x10_2 x1_2 (by decide) (by decide) (by decide)
      (validRetPc_of_check sgRunRetPcs_ok (by simp))
      (by dsimp only [cZ8]; rw [List.length_take, List.length_drop, hLenAll]; omega)
  have hf0_3 : f3.f0.entries = [ra] := by rw [ff3.1, ff2.1]; exact f0_1
  have rP2 := xyzzRun_block_anyClks 0x05a8 sgRunPre2Steps cP2 f3 pc3
    (by
      dsimp only [cP2]; rw [List.length_take, List.length_drop, hLenAll]; simp [sgRunPre2Steps]
      omega)
    rfl hC.2.2.2.2.2.1 (by
      have hsp3 := x2_3.trans x2_2
      rcases f3 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _, _⟩
      dsimp only at hf0_3; subst f0_
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp3
      simp only [blockReady0, blockReady, sgRunPre2Steps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        XyzzFastState.writeMem, XyzzFastState.getFifo, BioFifo.writable,
        SReg.toReg, BioRegs.get, BioRegs.set, hsp3]
      exact ⟨trivial, by decide, trivial, by decide, trivial⟩)
  obtain ⟨f4, hf4Eq⟩ : ∃ s, execXyzzBlock0 sgRunPre2Steps f3 = s := ⟨_, rfl⟩
  rw [hf4Eq] at rP2
  have pc4 : f4.pc = 0x05b0#32 := by
    rw [← hf4Eq]; exact execXyzzBlock0_pc sgRunPre2Steps 0x05a8 f3 pc3 (by decide) (by decide)
  have hObsP2 : blockObs0 0x05a8 sgRunPre2Steps f3 =
      [sgNs 0x05a8#32, sgSt 0x05aa#32 (0x0eec#32 + 204#32), sgNs 0x05ac#32, sgNs 0x05ae#32] := by
    have hsp3 := x2_3.trans x2_2
    rcases f3 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp3
    simp only [blockObs0, blockObs, sgRunPre2Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, fastOpObs, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hsp3, sgNs, sgSt]
  have hf4 : f4.getR .x2 = 0x0eec#32 ∧ f4.f0.entries = [ra, BitVec.ofNat 32 20] ∧
      F123Eq f4 f3 ∧
      f4.mem = fun a => if a == 1006#10 then 0xffffffff#32 else f3.mem a := by
    rw [← hf4Eq]
    have hsp3 := x2_3.trans x2_2
    rcases f3 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _, _⟩
    dsimp only at hf0_3; subst f0_
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp3
    simp only [execXyzzBlock0, execXyzzBlock, sgRunPre2Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      XyzzFastState.getFifo, XyzzFastState.setFifo, BioFifo.writable, BioFifo.push, SReg.toReg,
      BioRegs.get, BioRegs.set, hsp3, BitVec.zero_add,
      show (0x0eec#32 + 0xcc#32 : BitVec 32).extractLsb' 2 10 = 1006#10 by decide, F123Eq]
    exact ⟨trivial, by simp [bioFifoDepth], ⟨trivial, trivial, trivial⟩, trivial⟩
  clear hf4Eq
  rcases hf4 with ⟨x2_4, f0_4, f123_4, m4⟩
  have hf4Out : ∀ a : BitVec 10, (a.toNat < 955 ∨ 1007 ≤ a.toNat) ∧ a ≠ 1016#10 →
      f4.mem a = fs.mem a := fun a ⟨ha, hne16⟩ => by
    have hne06 : a ≠ 1006#10 := by intro h; subst h; simp at ha
    have hne72 : a ≠ 972#10 := by intro h; subst h; simp at ha
    have hne63 : a ≠ 963#10 := by intro h; subst h; simp at ha
    rw [m4]; simp only [beq_false_of_ne hne06, Bool.false_eq_true, ↓reduceIte]
    rw [m3, show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
      memWriteWords_out (by decide) (by simp; omega), m2, m1]
    simp [beq_false_of_ne hne72, beq_false_of_ne hne63, beq_false_of_ne hne16]
  have hmod4 : f4.mem 1016#10 = if modN then 1#32 else 0#32 := by
    rw [m4]; simp only [show (1016#10 == 1006#10) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [m3, show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
      memWriteWords_out (by decide) (Or.inr (by decide)), m2, m1]; simp
  have hkn4 : fsReadWords f4 683 4 = roConstKNLo4Words := by
    rw [← memReadWords_eq_fsReadWords] at hkn ⊢
    rw [← hkn]
    exact memReadWords_congr_sg fun j hj =>
      hf4Out _ ⟨Or.inl (by rw [BitVec.toNat_ofNat]; omega),
        by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega⟩
  have hF4 : memSignedVal f4.mem 964 (sgLimbs 0) = (M : Int) := by
    have hs0 : sgLimbs 0 = 8 := by decide
    rw [hs0, memSignedVal_of_zero_top (by
      rw [m4]; simp only [show (972#10 == 1006#10) = false by decide, Bool.false_eq_true,
        ↓reduceIte]
      rw [m3, show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
        memWriteWords_out (by decide) (Or.inl (by decide)), m2, m1]; simp)]
    have hRd : memReadWords f4.mem 964 8 = memReadWords fs.mem 964 8 :=
      memReadWords_congr_sg fun j hj => by
        rw [m4]
        have h1 : BitVec.ofNat 10 (964 + j) ≠ 1006#10 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h2 : BitVec.ofNat 10 (964 + j) ≠ 972#10 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h3 : BitVec.ofNat 10 (964 + j) ≠ 963#10 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h4 : BitVec.ofNat 10 (964 + j) ≠ 1016#10 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        rw [m3, show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
          memWriteWords_out (by decide) (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), m2, m1]
        simp [beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4]
    rw [hRd, hfInit]
  have hG4 : memSignedVal f4.mem 955 (sgLimbs 0) = (g0 : Int) := by
    have hs0 : sgLimbs 0 = 8 := by decide
    rw [hs0, memSignedVal_of_zero_top (by
      rw [m4]; simp only [show (963#10 == 1006#10) = false by decide, Bool.false_eq_true,
        ↓reduceIte]
      rw [m3, show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
        memWriteWords_out (by decide) (Or.inl (by decide)), m2, m1]; simp)]
    have hRd : memReadWords f4.mem 955 8 = memReadWords fs.mem 955 8 :=
      memReadWords_congr_sg fun j hj => by
        rw [m4]
        have h1 : BitVec.ofNat 10 (955 + j) ≠ 1006#10 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h2 : BitVec.ofNat 10 (955 + j) ≠ 972#10 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h3 : BitVec.ofNat 10 (955 + j) ≠ 963#10 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h4 : BitVec.ofNat 10 (955 + j) ≠ 1016#10 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        rw [m3, show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
          memWriteWords_out (by decide) (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), m2, m1]
        simp [beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4]
    rw [hRd, hgInit]
  have hD4 : (xyzzWordsVal (memReadWords f4.mem 982 8) : Int) % (M : Int) =
      (DivstepMat.id.v * (e0 : Int)) % (M : Int) := by
    have hRd : memReadWords f4.mem 982 8 = List.replicate 8 0#32 := by
      have h1 : memReadWords f4.mem 982 8 = memReadWords f3.mem 982 8 :=
        memReadWords_congr_sg fun j hj => by
          rw [m4]
          have hne : BitVec.ofNat 10 (982 + j) ≠ 1006#10 := by
            intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
          simp [beq_false_of_ne hne]
      rw [h1, m3, show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide]
      exact (memReadWords_eq_fsReadWords
        { f2 with mem := memWriteWords f2.mem 982 (List.replicate 8 0#32) } 982 8).trans
        (fsReadWords_memWriteWords_same f2 982 (List.replicate 8 0#32) (by decide))
    rw [hRd]; simp [DivstepMat.id, xyzzWordsVal]
  have hE4 : (xyzzWordsVal (memReadWords f4.mem 990 8) : Int) % (M : Int) =
      (DivstepMat.id.r * (e0 : Int)) % (M : Int) := by
    have hRd : memReadWords f4.mem 990 8 = memReadWords fs.mem 990 8 :=
      memReadWords_congr_sg fun j hj => by
        rw [m4]
        have h1 : BitVec.ofNat 10 (990 + j) ≠ 1006#10 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h2 : BitVec.ofNat 10 (990 + j) ≠ 972#10 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h3 : BitVec.ofNat 10 (990 + j) ≠ 963#10 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h4 : BitVec.ofNat 10 (990 + j) ≠ 1016#10 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        rw [m3, show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
          memWriteWords_out (by decide)
            (Or.inr (by rw [List.length_replicate, BitVec.toNat_ofNat]; omega)), m2, m1]
        simp [beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4]
    rw [hRd, heInit]; simp [DivstepMat.id]
  -- 2. 19-batch loop (b = 0..18) + final batch (b = 19)
  have hLoop : ∀ k : Nat, k ≤ 19 →
      ∀ {cs : List (BitVec 30)} {dk fk gk : Int} {mat : DivstepMat},
        divstep2Iter (30 * k) 1 (M : Int) (g0 : Int) = (dk, fk, gk, mat) →
        cs.length = ((List.range k).map (sgBatchSteps modN)).sum →
        ∃ fkS : XyzzFastState,
          XyzzRun ((List.range k).flatMap (sgBatchPcs modN))
            ((List.range k).flatMap (sgBatchObs modN)) f4 cs fkS ∧
          fkS.pc = 0x05b0#32 ∧ fkS.getR .x2 = 0x0eec#32 ∧
          fkS.f0.entries = [ra, BitVec.ofNat 32 (20 - k)] ∧
          fkS.mem 1006#10 = BitVec.ofInt 32 (-(dk + 1) / 2) ∧
          memSignedVal fkS.mem 964 (sgLimbs k) = fk ∧
          memSignedVal fkS.mem 955 (sgLimbs k) = gk ∧
          (xyzzWordsVal (memReadWords fkS.mem 982 8) : Int) % (M : Int) =
            (mat.v * (e0 : Int)) % (M : Int) ∧
          (xyzzWordsVal (memReadWords fkS.mem 990 8) : Int) % (M : Int) =
            (mat.r * (e0 : Int)) % (M : Int) ∧
          F123Eq fkS f4 ∧ MemPresOutside 955 1007 fkS.mem f4.mem := by
    intro k hk
    induction k with
    | zero =>
      intro cs dk fk gk mat hIt hL
      cases cs with
      | cons _ _ => simp at hL
      | nil =>
        simp only [divstep2Iter, Prod.mk.injEq] at hIt
        rcases hIt with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨f4, XyzzRun.refl f4, pc4, x2_4, f0_4,
          by rw [m4]; simp only [beq_self_eq_true, ↓reduceIte]; decide,
          hF4, hG4, hD4, hE4, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩
    | succ b ih =>
      intro cs dk' fk' gk' mat' hIt' hL
      rcases hIt : divstep2Iter (30 * b) 1 (M : Int) (g0 : Int) with ⟨dk, fk, gk, mat⟩
      have hSum : ((List.range (b + 1)).map (sgBatchSteps modN)).sum =
          ((List.range b).map (sgBatchSteps modN)).sum + sgBatchSteps modN b := by
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
      let n0 := ((List.range b).map (sgBatchSteps modN)).sum
      let c0 := cs.take n0; let c1 := cs.drop n0
      have hSp : cs = c0 ++ c1 := (List.take_append_drop n0 cs).symm
      obtain ⟨fb, r0, pcb, x2b, f0b, hmB, hFb, hGb, hDb, hEb, f123b, hprb⟩ :=
        ih (by omega) (cs :=
          c0) hIt (by dsimp only [c0, n0]; rw [List.length_take, hL, hSum]; omega)
      have hb19 : b ≠ 19 := by omega
      obtain ⟨fb', r1, pcb', x2b', f0b', _, hCont, f123b', hprb'⟩ :=
        sg_batch_step (fs := fb) (ra := ra) (modN := modN) (g0 := g0) (e0 := e0) (b := b)
          (clks := c1) pcb x2b f0b (by rw [hprb 1016#10 (by decide)]; exact hmod4)
          (by rw [← memReadWords_eq_fsReadWords] at hkn4 ⊢
              rw [← hkn4]
              exact memReadWords_congr_sg fun j hj =>
                hprb _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega)))
          (by omega) hg0 hgLt hIt hmB hFb hGb hDb hEb hret
          (by dsimp only [c1, n0]; rw [List.length_drop, hL, hSum]; omega)
          dk' fk' gk' mat' hIt'
      simp only [hb19, ↓reduceIte] at pcb' f0b'
      rcases hCont (by omega) with ⟨hmB', hFb', hGb', hDb', hEb'⟩
      have hfullB : XyzzRun ((List.range (b + 1)).flatMap (sgBatchPcs modN))
          ((List.range (b + 1)).flatMap (sgBatchObs modN)) f4 cs fb' :=
        xyzzRun_cast (r0.trans r1)
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil])
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil])
          hSp.symm
      exact ⟨fb', hfullB, pcb', x2b', f0b', hmB', hFb', hGb', hDb', hEb',
        ⟨f123b'.1.trans f123b.1, f123b'.2.1.trans f123b.2.1, f123b'.2.2.trans f123b.2.2⟩,
        hprb'.trans hprb⟩
  have hSum20 : ((List.range 20).map (sgBatchSteps modN)).sum =
      ((List.range 19).map (sgBatchSteps modN)).sum + sgBatchSteps modN 19 := by
    rw [show (20 : Nat) = 19 + 1 from rfl, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
  let n19 := ((List.range 19).map (sgBatchSteps modN)).sum
  let c19 := cBat.take n19; let cLast := cBat.drop n19
  have hSpBat : cBat = c19 ++ cLast := (List.take_append_drop n19 cBat).symm
  rcases h570 : divstep2Iter (30 * 19) 1 (M : Int) (g0 : Int) with ⟨d570, f570, g570, mat570⟩
  obtain ⟨f19, r19, pc19, x2_19, f0_19, hm19, hF19, hG19, hD19, hE19, f123_19, hpr19⟩ :=
    hLoop 19 (Nat.le_refl _) (cs := c19) h570
      (by
        dsimp only [c19, n19, cBat]; rw [List.length_take, List.length_drop, hLenAll, hSum20]
        omega)
  obtain ⟨fEnd, rLast, pcEnd, x2End, f0End, hLast, _, f123End, hprEnd⟩ :=
    sg_batch_step (fs := f19) (ra := ra) (modN := modN) (g0 := g0) (e0 := e0) (b := 19)
      (clks := cLast) pc19 x2_19 f0_19 (by rw [hpr19 1016#10 (by decide)]; exact hmod4)
      (by rw [← memReadWords_eq_fsReadWords] at hkn4 ⊢
          rw [← hkn4]
          exact memReadWords_congr_sg fun j hj =>
            hpr19 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega)))
      (by decide) hg0 hgLt h570 hm19 hF19 hG19 hD19 hE19 hret
      (by
        dsimp only [cLast, n19, cBat]; rw [List.length_drop, List.length_drop, hLenAll, hSum20]
        omega)
      d600 f600 g600 mat600 (by simpa using h600)
  simp only [↓reduceIte] at pcEnd f0End
  rcases hLast rfl with ⟨x1End, x15End, hF600Mem, hD600Mod⟩
  have hConv : f600 = 1 ∨ f600 = -1 := by
    cases modN with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hgLt
      dsimp only [M] at h600
      simp only [Bool.false_eq_true, ↓reduceIte] at h600
      have h600' : divstep2Iter safeGcdSteps600 1 (p256 : Int) ((g0 % p256 : Nat) : Int) =
          (d600, f600, g600, mat600) := by rw [Nat.mod_eq_of_lt hgLt]; exact h600
      exact (divstep2_600_converges_p256 g0 (by rw [Nat.mod_eq_of_lt hgLt]; omega)
        d600 f600 g600 mat600 h600').1
    | true =>
      simp only [↓reduceIte] at hgLt
      dsimp only [M] at h600
      simp only [↓reduceIte] at h600
      have h600' : divstep2Iter safeGcdSteps600 1 (n256 : Int) ((g0 % n256 : Nat) : Int) =
          (d600, f600, g600, mat600) := by rw [Nat.mod_eq_of_lt hgLt]; exact h600
      exact (divstep2_600_converges_n256 g0 (by rw [Nat.mod_eq_of_lt hgLt]; omega)
        d600 f600 g600 mat600 h600').1
  have hSign := memSignedVal_top_of_pm1 (by decide) (hF600Mem.symm ▸ hConv)
  rw [hF600Mem, ← x15End] at hSign
  have hfull : XyzzRun (sgRunPcs modN) (sgRunObs modN) fs clks fEnd :=
    xyzzRun_cast (((((rP1.trans rJZ).trans rZ8).trans rP2).trans r19).trans rLast)
      (by simp only [sgRunPcs, show (20 : Nat) = 19 + 1 from rfl, List.range_succ,
            List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.append_assoc])
      (by rw [hObsP1, hObsP2]
          simp only [sgRunObs, show (20 : Nat) = 19 + 1 from rfl, List.range_succ,
            List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            fastOpObs, sgNs, sgSt, List.append_assoc, List.cons_append, List.nil_append])
      (by rw [hSplit, hSpBat]; simp [List.append_assoc])
  exact ⟨fEnd, hfull, pcEnd, x1End, x2End, f0End, hSign, hD600Mod,
    ⟨f123End.1.trans (f123_19.1.trans (f123_4.1.trans (ff3.2.1.trans (ff2.2.1.trans f123_1.1)))),
     f123End.2.1.trans (f123_19.2.1.trans (f123_4.2.1.trans (ff3.2.2.1.trans
       (ff2.2.2.1.trans f123_1.2.1)))),
     f123End.2.2.trans (f123_19.2.2.trans (f123_4.2.2.trans (ff3.2.2.2.trans
       (ff2.2.2.2.trans f123_1.2.2))))⟩,
    fun a ha => by rw [hprEnd a ha.1, hpr19 a ha.1]; exact hf4Out a ha⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
