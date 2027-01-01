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

private theorem sgSlots :
    (0x0edc ≤ (0x0eec#32 + 0#32 : BitVec 32).toNat ∧
     (0x0eec#32 + 0#32 : BitVec 32).toNat < 0x1000 ∧
     (0x0eec#32 + 0#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
     (0x0eec#32 + 0#32 : BitVec 32).extractLsb' 2 10 = 955#10) ∧
    (0x0edc ≤ (0x0eec#32 + 0x20#32 : BitVec 32).toNat ∧
     (0x0eec#32 + 0x20#32 : BitVec 32).toNat < 0x1000 ∧
     (0x0eec#32 + 0x20#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
     (0x0eec#32 + 0x20#32 : BitVec 32).extractLsb' 2 10 = 963#10) ∧
    (0x0edc ≤ (0x0eec#32 + 0x24#32 : BitVec 32).toNat ∧
     (0x0eec#32 + 0x24#32 : BitVec 32).toNat < 0x1000 ∧
     (0x0eec#32 + 0x24#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
     (0x0eec#32 + 0x24#32 : BitVec 32).extractLsb' 2 10 = 964#10) ∧
    (0x0edc ≤ (0x0eec#32 + 0x44#32 : BitVec 32).toNat ∧
     (0x0eec#32 + 0x44#32 : BitVec 32).toNat < 0x1000 ∧
     (0x0eec#32 + 0x44#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
     (0x0eec#32 + 0x44#32 : BitVec 32).extractLsb' 2 10 = 972#10) ∧
    (0x0edc ≤ (0x0eec#32 + 0xcc#32 : BitVec 32).toNat ∧
     (0x0eec#32 + 0xcc#32 : BitVec 32).toNat < 0x1000 ∧
     (0x0eec#32 + 0xcc#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
     (0x0eec#32 + 0xcc#32 : BitVec 32).extractLsb' 2 10 = 1006#10) ∧
    (0x0edc ≤ (0x0eec#32 + 0xf4#32 : BitVec 32).toNat ∧
     (0x0eec#32 + 0xf4#32 : BitVec 32).toNat < 0x1000 ∧
     (0x0eec#32 + 0xf4#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
     (0x0eec#32 + 0xf4#32 : BitVec 32).extractLsb' 2 10 = 1016#10) := by decide +kernel

private theorem f123Eq_trans_sg {a b c : XyzzFastState}
    (h1 : F123Eq a b) (h2 : F123Eq b c) : F123Eq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

private theorem fifosEq_f123 {a b : XyzzFastState} (h : FifosEq a b) : F123Eq a b :=
  ⟨h.2.1, h.2.2.1, h.2.2.2⟩

private theorem jal_x1_sg {fs : XyzzFastState} {pc : Nat} {off tgt ret : BitVec 32}
    {clk : BitVec 30}
    (hpc : fs.pc = BitVec.ofNat 32 pc)
    (hchk : checkXyzzStep pc 2 (.jal .x1 off) = true)
    (htgt : (BitVec.ofNat 32 pc + off) &&& ~~~1#32 = tgt)
    (hret : (BitVec.ofNat 32 pc + 2#32) &&& ~~~1#32 = ret) :
    ∃ f1 : XyzzFastState,
      XyzzRun [BitVec.ofNat 32 pc] [sgNs (BitVec.ofNat 32 pc)] fs [clk] f1 ∧
      f1.pc = tgt ∧ f1.getR .x1 = ret ∧
      f1.getR .x2 = fs.getR .x2 ∧ f1.getR .x6 = fs.getR .x6 ∧
      f1.getR .x8 = fs.getR .x8 ∧ f1.getR .x9 = fs.getR .x9 ∧
      f1.getR .x10 = fs.getR .x10 ∧ f1.getR .x11 = fs.getR .x11 ∧
      f1.getR .x12 = fs.getR .x12 ∧ FifosEq f1 fs ∧ f1.mem = fs.mem := by
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = BitVec.ofNat 32 pc at hpc; subst pc0
  let fs0 : XyzzFastState :=
    ⟨BitVec.ofNat 32 pc, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have hrun :=
    xyzzRun_step1 pc 2 (.jal .x1 off) clk fs0 rfl hchk (fun _ _ _ h => by cases h) trivial
  let f1 := execXyzzOp clk (.jal .x1 off) 2 fs0
  exact ⟨f1, hrun, htgt, hret, (rfl : f1.getR .x2 = r2), (rfl : f1.getR .x6 = r6),
    (rfl : f1.getR .x8 = r8), (rfl : f1.getR .x9 = r9), (rfl : f1.getR .x10 = r10),
    (rfl : f1.getR .x11 = r11), (rfl : f1.getR .x12 = r12),
    ⟨(rfl : f1.f0 = bf0), (rfl : f1.f1 = bf1), (rfl : f1.f2 = bf2), (rfl : f1.f3 = bf3)⟩,
    (rfl : f1.mem = m0)⟩

private theorem exec_bne_eq_sg {clk : BitVec 30} {r1 r2 : SReg} {off : BitVec 32} {sz : Nat}
    {fs : XyzzFastState} :
    execXyzzOp clk (.bne r1 r2 off) sz fs =
      { fs with pc := if fs.getR r1 != fs.getR r2 then (fs.pc + off) &&& ~~~1#32
                      else (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 } := rfl

private theorem exec_beq_eq_sg {clk : BitVec 30} {r1 r2 : SReg} {off : BitVec 32} {sz : Nat}
    {fs : XyzzFastState} :
    execXyzzOp clk (.beq r1 r2 off) sz fs =
      { fs with pc := if fs.getR r1 == fs.getR r2 then (fs.pc + off) &&& ~~~1#32
                      else (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 } := rfl

private theorem exec_blt_eq_sg {clk : BitVec 30} {r1 r2 : SReg} {off : BitVec 32} {sz : Nat}
    {fs : XyzzFastState} :
    execXyzzOp clk (.blt r1 r2 off) sz fs =
      { fs with pc := if (fs.getR r1).slt (fs.getR r2) then (fs.pc + off) &&& ~~~1#32
                      else (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 } := rfl

private theorem exec_j_eq_sg {clk : BitVec 30} {off : BitVec 32} {sz : Nat} {fs : XyzzFastState} :
    execXyzzOp clk (.jal .x0 off) sz fs = { fs with pc := (fs.pc + off) &&& ~~~1#32 } := rfl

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
  have hC := sgRun_certs; have hS := sgSlots
  have hLenPos : 2 ≤ clks.length := by cases modN <;> simp [sgDeSelSteps] at hclks <;> omega
  let c0 := clks[0]'(by omega); let c1 := clks[1]'(by omega)
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x0594#32 at hpc; change r2 = 0x0eec#32 at hsp; change r1 = ra at hra
  change r10 = BitVec.ofNat 32 (4 * dstW) at hx10; change r8 = u at hx8; change r9 = v at hx9
  subst pc0 r2 r1 r10 r8 r9
  let fs0 : XyzzFastState :=
    ⟨0x0594#32, ⟨ra, 0x0eec#32, r3, r4, r5, r6, r7, u, v, BitVec.ofNat 32 (4 * dstW),
      r11, r12, r13, r14, r15⟩, r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have hmod0 : m0 1016#10 = if modN then 1#32 else 0#32 := hmod
  have r0 := xyzzRun_step1 0x0594 2 (.lw .x13 .x2 0xf4#32) c0 fs0 rfl hC.1
    (fun _ _ _ h => by cases h) ⟨hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1⟩
  obtain ⟨f1, hf1⟩ : ∃ s, execXyzzOp c0 (.lw .x13 .x2 0xf4#32) 2 fs0 = s := ⟨_, rfl⟩
  rw [hf1] at r0
  have pc1 : f1.pc = 0x0596#32 := by
    rw [← hf1]; change (0x0594#32 + 2#32) &&& ~~~1#32 = 0x0596#32; decide
  have x13_1 : f1.getR .x13 = if modN then 1#32 else 0#32 := by
    have h : f1.getR .x13 = m0 ((0x0eec#32 + 0xf4#32).extractLsb' 2 10) := by rw [← hf1]; rfl
    rw [h, hS.2.2.2.2.2.2.2.2]; exact hmod0
  have h1x1 : f1.getR .x1 = ra := by rw [← hf1]; rfl
  have h1x2 : f1.getR .x2 = 0x0eec#32 := by rw [← hf1]; rfl
  have h1x8 : f1.getR .x8 = u := by rw [← hf1]; rfl
  have h1x9 : f1.getR .x9 = v := by rw [← hf1]; rfl
  have h1x10 : f1.getR .x10 = BitVec.ofNat 32 (4 * dstW) := by rw [← hf1]; rfl
  have h1m : f1.mem = m0 := by rw [← hf1]; rfl
  have h1f0 : f1.f0 = bf0 := by rw [← hf1]; rfl
  have h1f1 : f1.f1 = bf1 := by rw [← hf1]; rfl
  have h1f2 : f1.f2 = bf2 := by rw [← hf1]; rfl
  have h1f3 : f1.f3 = bf3 := by rw [← hf1]; rfl
  clear hf1
  have hObs0 : fastOpObs 0x0594#32 (.lw .x13 .x2 0xf4#32) fs0 =
      sgLd 0x0594#32 (0x0eec#32 + 244#32) := rfl
  rw [hObs0] at r0
  have r1 := xyzzRun_step1 0x0596 4 (.bne .x13 .x0 0x3d2#32) c1 f1 pc1 hC.2.1
    (fun _ _ _ h => by cases h) trivial
  have hObs1 : fastOpObs 0x0596#32 (.bne .x13 .x0 0x3d2#32) f1 = sgNs 0x0596#32 := rfl
  rw [hObs1] at r1
  cases modN with
  | true =>
    simp only [↓reduceIte, sgDeSelSteps] at hclks x13_1 ⊢
    let cr := clks.drop 2
    have hSp : clks = [c0] ++ [c1] ++ cr := by
      calc clks = [c0] ++ clks.drop 1 := by simpa [c0] using xyzz_drop_split1 clks 0 (by omega)
        _ = _ := by rw [xyzz_drop_split1 clks 1 (by omega)]; simp [c1, cr]
    have hBrEq : execXyzzOp c1 (.bne .x13 .x0 0x3d2#32) 4 f1 = { f1 with pc := 0x0968#32 } := by
      rw [exec_bne_eq_sg, pc1, x13_1, show f1.getR .x0 = 0#32 from rfl]
      rw [show (if (1#32 : BitVec 32) != 0#32 then (0x0596#32 + 0x3d2#32) &&& ~~~1#32
          else (0x0596#32 + 4#32) &&& ~~~1#32) = 0x0968#32 by decide]
    rw [hBrEq] at r1
    obtain ⟨f2, rDe, pc2, x1_2, x2_2, hMod, ff2, hpr2⟩ :=
      xyzz_sg_update_de_n_spec (fs := { f1 with pc := 0x0968#32 }) (clks := cr)
        rfl h1x2 h1x1 h1x10 h1x8 h1x9
        (by rw [← memReadWords_eq_fsReadWords] at hkn ⊢; change memReadWords f1.mem 683 4 = _
            rw [h1m]; exact hkn)
        hdst huv hret
        (by dsimp only [cr]; rw [List.length_drop, hclks])
    have hfull : XyzzRun (sgUpdateDeSelPcs true)
        (sgUpdateDeSelObs true (BitVec.ofNat 32 (4 * dstW))) fs0 clks f2 :=
      xyzzRun_cast ((r0.trans r1).trans rDe)
        (by simp only [sgUpdateDeSelPcs, ↓reduceIte, List.cons_append, List.nil_append])
        (by simp only [sgUpdateDeSelObs, ↓reduceIte, List.cons_append, List.nil_append]) hSp.symm
    dsimp only [FifosEq] at ff2; rw [h1f0, h1f1, h1f2, h1f3] at ff2
    change (xyzzWordsVal (memReadWords f2.mem dstW 8) : Int) % _ =
      (u.toInt * (xyzzWordsVal (memReadWords f1.mem 982 8) : Int) +
       v.toInt * (xyzzWordsVal (memReadWords f1.mem 990 8) : Int)) % _ at hMod
    rw [h1m] at hMod
    exact ⟨f2, hfull, pc2, x1_2, x2_2, hMod, ff2, fun a ha => (hpr2 a ha).trans (congrFun h1m a)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, sgDeSelSteps] at hclks x13_1 ⊢
    let c2 := clks[2]'(by omega); let cr := clks.drop 3
    have hSp : clks = [c0] ++ [c1] ++ [c2] ++ cr := by
      calc clks = [c0] ++ clks.drop 1 := by simpa [c0] using xyzz_drop_split1 clks 0 (by omega)
        _ = _ := by
          rw [xyzz_drop_split1 clks 1 (by omega), xyzz_drop_split1 clks 2 (by omega)]
          simp [c1, c2, cr]
    have hBrEq : execXyzzOp c1 (.bne .x13 .x0 0x3d2#32) 4 f1 = { f1 with pc := 0x059a#32 } := by
      rw [exec_bne_eq_sg, pc1, x13_1, show f1.getR .x0 = 0#32 from rfl]
      rw [show (if (0#32 : BitVec 32) != 0#32 then (0x0596#32 + 0x3d2#32) &&& ~~~1#32
          else (0x0596#32 + 4#32) &&& ~~~1#32) = 0x059a#32 by decide]
    rw [hBrEq] at r1
    have r2 := xyzzRun_step1 0x059a 2 (.jal .x0 0x36e#32) c2 { f1 with pc := 0x059a#32 } rfl
      hC.2.2.1 (fun _ _ _ h => by cases h) trivial
    have hJ2Eq : execXyzzOp c2 (.jal .x0 0x36e#32) 2 { f1 with pc := 0x059a#32 } =
        { f1 with pc := 0x0908#32 } := by
      rw [exec_j_eq_sg]
      rw [show (0x059a#32 + 0x36e#32 : BitVec 32) &&& ~~~1#32 = 0x0908#32 by decide]
    rw [hJ2Eq] at r2
    have hObs2 : fastOpObs 0x059a#32 (.jal .x0 0x36e#32) { f1 with pc :=
      0x059a#32 } = sgNs 0x059a#32 := rfl
    rw [hObs2] at r2
    obtain ⟨f2, rDe, pc2, x1_2, x2_2, hMod, ff2, hpr2⟩ :=
      xyzz_sg_update_de_p_spec (fs := { f1 with pc := 0x0908#32 }) (clks := cr)
        rfl h1x2 h1x1 h1x10 h1x8 h1x9 hdst huv hret
        (by dsimp only [cr]; rw [List.length_drop, hclks])
    have hfull : XyzzRun (sgUpdateDeSelPcs false)
        (sgUpdateDeSelObs false (BitVec.ofNat 32 (4 * dstW))) fs0 clks f2 :=
      xyzzRun_cast (((r0.trans r1).trans r2).trans rDe)
        (by simp only [sgUpdateDeSelPcs, Bool.false_eq_true, ↓reduceIte, List.cons_append,
              List.nil_append])
        (by simp only [sgUpdateDeSelObs, Bool.false_eq_true, ↓reduceIte, List.cons_append,
              List.nil_append]) hSp.symm
    dsimp only [FifosEq] at ff2; rw [h1f0, h1f1, h1f2, h1f3] at ff2
    change (xyzzWordsVal (memReadWords f2.mem dstW 8) : Int) % _ =
      (u.toInt * (xyzzWordsVal (memReadWords f1.mem 982 8) : Int) +
       v.toInt * (xyzzWordsVal (memReadWords f1.mem 990 8) : Int)) % _ at hMod
    rw [h1m] at hMod
    exact ⟨f2, hfull, pc2, x1_2, x2_2, hMod, ff2, fun a ha => (hpr2 a ha).trans (congrFun h1m a)⟩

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

private theorem with_pc_pres (fs : XyzzFastState) (p : BitVec 32) :
    ({ fs with pc := p } : XyzzFastState).f0 = fs.f0 ∧
    F123Eq { fs with pc := p } fs ∧
    ({ fs with pc := p } : XyzzFastState).mem = fs.mem :=
  ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩

private theorem exec_addi_x6_sg {clk : BitVec 30} {imm : BitVec 32} {fs : XyzzFastState} :
    let fs' := execXyzzOp clk (.addi .x6 .x0 imm) 2 fs
    fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x8 = fs.getR .x8 ∧ fs'.getR .x9 = fs.getR .x9 ∧
    fs'.getR .x14 = fs.getR .x14 ∧ fs'.getR .x13 = fs.getR .x13 ∧ fs'.getR .x6 = 0#32 + imm ∧
    fs'.f0 = fs.f0 ∧ F123Eq fs' fs ∧ fs'.mem = fs.mem := by
  rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩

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
  have hC := sgRun_certs; have hS := sgSlots
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, mf, ⟨f0e, f0l⟩, bf1, bf2, bf3⟩
  change pc0 = 0x05b0#32 at hpc; change r2 = 0x0eec#32 at hsp
  change f0e = [ra, BitVec.ofNat 32 (20 - b)] at hf0; subst pc0 r2 f0e
  let fs0 : XyzzFastState :=
    ⟨0x05b0#32, ⟨r1, 0x0eec#32, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, mf, ⟨[ra, BitVec.ofNat 32 (20 - b)], f0l⟩, bf1, bf2, bf3⟩
  have hmMem0 : mf 1006#10 = BitVec.ofInt 32 m0 := hmMem
  -- A1 + jal divsteps_n
  have rA1 := xyzzRun_block_anyClks 0x05b0 sgLpA1Steps cA1 fs0 rfl
    (by dsimp only [cA1]; rw [List.length_take, hH1Eq]; simp [sgLpA1Steps]; omega)
    rfl hC.2.2.2.2.2.2.1
    ⟨⟨hS.2.2.2.2.1.2.1, hS.2.2.2.2.1.2.2.1⟩, ⟨hS.2.2.1.2.1, hS.2.2.1.2.2.1⟩,
     ⟨hS.1.2.1, hS.1.2.2.1⟩, trivial⟩
  let fA1 := execXyzzBlock0 sgLpA1Steps fs0
  have hObsA1 : blockObs0 0x05b0 sgLpA1Steps fs0 =
      [sgLd 0x05b0#32 (0x0eec#32 + 204#32), sgLd 0x05b2#32 (0x0eec#32 + 36#32),
       sgLd 0x05b4#32 0x0eec#32] := by
    have hraw : blockObs0 0x05b0 sgLpA1Steps fs0 =
        [sgLd 0x05b0#32 (0x0eec#32 + 0xcc#32), sgLd 0x05b2#32 (0x0eec#32 + 0x24#32),
         sgLd 0x05b4#32 (0x0eec#32 + 0#32)] := rfl
    rw [hraw, BitVec.add_zero]
  obtain ⟨fJD, rJD, pcJD, x1_JD, x2_JD, _, _, _, x10_JD, x11_JD, x12_JD, ffJD, mJD⟩ :=
    jal_x1_sg (fs := fA1) (pc := 0x05b6) (tgt := 0x0824#32) (ret := 0x05b8#32) (clk := cJD)
      (execXyzzBlock0_pc sgLpA1Steps 0x05b0 fs0 rfl (by decide) (by decide))
      hC.2.2.2.2.2.2.2.1 (by decide) (by decide)
  obtain ⟨fDiv, rDiv, pcDiv, _, x2_Div, x10_Div, x8_Div, x9_Div, x5_Div, x6_Div, ffDiv, mDiv⟩ :=
    xyzz_divsteps_n_spec (fs := fJD) (m := -(dk + 1) / 2) (f := fk) (g := gk) (clks := cDiv)
      pcJD
      (x10_JD.trans (by have h : fA1.getR .x10 = mf ((0x0eec#32 + 0xcc#32).extractLsb' 2 10) := rfl
                        rw [h, hS.2.2.2.2.1.2.2.2]; exact hmMem0))
      (x11_JD.trans (by have h : fA1.getR .x11 = mf ((0x0eec#32 + 0x24#32).extractLsb' 2 10) := rfl
                        rw [h, hS.2.2.1.2.2.2]))
      (x12_JD.trans (by have h : fA1.getR .x12 = mf ((0x0eec#32 + 0#32).extractLsb' 2 10) := rfl
                        rw [h, hS.1.2.2.2]))
      x1_JD (by omega) (by omega)
      (by rw [← hfMem]; exact memSignedVal_mod_pow32 hLimbPos.1)
      (by rw [← hgMem]; exact memSignedVal_mod_pow32 hLimbPos.1)
      (validRetPc_of_check sgRunRetPcs_ok (by simp))
      (by dsimp only [cDiv]; rw [List.length_take, List.length_drop, hH1Eq]; omega)
  have hA1f : FifosEq fA1 fs0 :=
    ⟨(rfl : fA1.f0 = ⟨[ra, BitVec.ofNat 32 (20 - b)], f0l⟩),
     (rfl : fA1.f1 = bf1), (rfl : fA1.f2 = bf2), (rfl : fA1.f3 = bf3)⟩
  have hfDiv_f : FifosEq fDiv fs0 :=
    ⟨ffDiv.1.trans (ffJD.1.trans hA1f.1), ffDiv.2.1.trans (ffJD.2.1.trans hA1f.2.1),
     ffDiv.2.2.1.trans (ffJD.2.2.1.trans hA1f.2.2.1),
       ffDiv.2.2.2.trans (ffJD.2.2.2.trans hA1f.2.2.2)⟩
  have x2_Div' : fDiv.getR .x2 = 0x0eec#32 := x2_Div.trans (x2_JD.trans (rfl : fA1.getR .x2 = _))
  have mDiv' : fDiv.mem = mf := mDiv.trans (mJD.trans (rfl : fA1.mem = mf))
  have hf0Div : fDiv.f0.entries = [ra, BitVec.ofNat 32 (20 - b)] :=
    congrArg BioFifo.entries hfDiv_f.1
  dsimp only [s30]
  obtain ⟨s30, hs30Eq⟩ : ∃ s, mDivstep2N 30 ⟨-(dk + 1) / 2, fk, gk, SwarMat.id⟩ = s := ⟨_, rfl⟩
  rw [hs30Eq] at x10_Div x8_Div x9_Div x5_Div x6_Div ⊢
  clear hs30Eq
  rcases fDiv with ⟨pcDiv_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, mq, ⟨qf0e, qf0l⟩, qf1, qf2, qf3⟩
  dsimp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at pcDiv x2_Div' x10_Div x8_Div x9_Div
  dsimp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x5_Div x6_Div hf0Div mDiv'
  subst pcDiv_ q2 q10 q8 q9 q5 q6 qf0e mq
  let fDiv' : XyzzFastState :=
    ⟨0x05b8#32, ⟨q1, 0x0eec#32, q3, q4, BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r,
      q7, BitVec.ofInt 32 s30.mat.u, BitVec.ofInt 32 s30.mat.v, BitVec.ofInt 32 s30.m,
      q11, q12, q13, q14, q15⟩, q26, q27, mf, ⟨[ra, BitVec.ofNat 32 (20 - b)], qf0l⟩,
      qf1, qf2, qf3⟩
  -- A2 + blt (+ optional li t1, 8)
  have rA2 := xyzzRun_block_anyClks 0x05b8 sgLpA2Steps cA2 fDiv' rfl
    (by dsimp only [cA2]; rw [List.length_take, List.length_drop, hH1Eq]; simp [sgLpA2Steps]; omega)
    rfl hC.2.2.2.2.2.2.2.2.1
    ⟨⟨hS.2.2.2.2.1.1, hS.2.2.2.2.1.2.1, hS.2.2.2.2.1.2.2.1⟩,
     rfl, rfl, rfl, rfl, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨fA2, hfA2⟩ : ∃ s, execXyzzBlock0 sgLpA2Steps fDiv' = s := ⟨_, rfl⟩
  rw [hfA2] at rA2
  have pcA2 : fA2.pc = 0x05cc#32 := by
    rw [← hfA2]; exact execXyzzBlock0_pc sgLpA2Steps 0x05b8 fDiv' rfl (by decide) (by decide)
  have hObsA2 : blockObs0 0x05b8 sgLpA2Steps fDiv' =
      [ sgSt 0x05b8#32 (0x0eec#32 + 204#32), sgNs 0x05ba#32, sgNs 0x05bc#32, sgNs 0x05be#32
      , sgNs 0x05c0#32, sgNs 0x05c2#32, sgNs 0x05c4#32, sgNs 0x05c8#32, sgNs 0x05ca#32 ] := rfl
  have hdecIter : BitVec.ofNat 32 (20 - b) + 0xffffffff#32 = BitVec.ofNat 32 (19 - b) := by
    rw [show 20 - b = (19 - b) + 1 by omega, bv32_sub1_ofNat]
  have hnRaw : (BitVec.ofNat 32 (19 - b) >>> 1) + 3#32 = BitVec.ofNat 32 ((19 - b) / 2 + 3) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]; omega
  have x13_A2 : fA2.getR .x13 = BitVec.ofNat 32 (19 - b) := by rw [← hfA2]; exact hdecIter
  have x6_A2 : fA2.getR .x6 = BitVec.ofNat 32 ((19 - b) / 2 + 3) := by
    have h : fA2.getR .x6 = ((BitVec.ofNat 32 (20 - b) + 0xffffffff#32) >>> 1) + 3#32 := by
      rw [← hfA2]; rfl
    rw [h, hdecIter, hnRaw]
  have x5_A2 : fA2.getR .x5 = 8#32 := by rw [← hfA2]; exact BitVec.zero_add 8#32
  have mA2 : fA2.mem = fun a => if a == 1006#10 then BitVec.ofInt 32 s30.m else mf a := by
    have h : fA2.mem = fun a =>
        if a == (0x0eec#32 + 0xcc#32).extractLsb' 2 10 then BitVec.ofInt 32 s30.m else mf a := by
      rw [← hfA2]; rfl
    rw [h, hS.2.2.2.2.1.2.2.2]
  have hA2f : F123Eq fA2 fDiv' := by rw [← hfA2]; exact ⟨rfl, rfl, rfl⟩
  have hA2x2 : fA2.getR .x2 = 0x0eec#32 := by rw [← hfA2]; rfl
  have hA2x8 : fA2.getR .x8 = BitVec.ofInt 32 s30.mat.u := by rw [← hfA2]; rfl
  have hA2x9 : fA2.getR .x9 = BitVec.ofInt 32 s30.mat.v := by rw [← hfA2]; rfl
  have hA2x14 : fA2.getR .x14 = ra := by rw [← hfA2]; rfl
  have hA2f0 : fA2.f0.entries = [BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r] := by
    rw [← hfA2]; rfl
  clear hfA2
  -- Clamp blt x6, x5, +6 (+ optional li x6, 8)
  have rBlt := xyzzRun_step1 0x05cc 4 (.blt .x6 .x5 6#32) cBlt fA2 pcA2
    hC.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have hObsBlt : fastOpObs 0x05cc#32 (.blt .x6 .x5 6#32) fA2 = sgNs 0x05cc#32 := rfl
  rw [hObsBlt] at rBlt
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
      have hcL8Eq : cL8 = [cL8_0] := by match h : cL8, hcL8 with | [a], _ => simp [cL8_0, h]
      have hBltEq : execXyzzOp cBlt (.blt .x6 .x5 6#32) 4 fA2 = { fA2 with pc := 0x05d0#32 } := by
        rw [exec_blt_eq_sg, pcA2, x6_A2, x5_A2, hltTest,
          show decide (10 ≤ b) = false by simp; omega]
        rw [show (if false = true then (0x05cc#32 + 6#32) &&& ~~~1#32
            else (0x05cc#32 + 4#32) &&& ~~~1#32) = 0x05d0#32 by decide]
      rw [hBltEq] at rBlt
      have rL8 := xyzzRun_step1 0x05d0 2 (.addi .x6 .x0 8#32) cL8_0 { fA2 with pc := 0x05d0#32 } rfl
        hC.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
      let fCl := execXyzzOp cL8_0 (.addi .x6 .x0 8#32) 2 { fA2 with pc := 0x05d0#32 }
      have hObsL8 : fastOpObs 0x05d0#32 (.addi .x6 .x0 8#32) { fA2 with pc := 0x05d0#32 } =
          sgNs 0x05d0#32 := rfl
      rw [hObsL8] at rL8
      have hnFg8 : nFg = 8 := by dsimp only [nFg]; rw [sgLimbs_eq_formula hb]; omega
      have hA6 := exec_addi_x6_sg (clk := cL8_0) (imm := 8#32) (fs := { fA2 with pc := 0x05d0#32 })
      have hWp := with_pc_pres fA2 0x05d0#32
      exact ⟨fCl, xyzzRun_cast (rBlt.trans rL8) (by simp [h10]) (by simp [h10]) (by rw [hcL8Eq]),
        by change (0x05d0#32 + 2#32) &&& ~~~1#32 = 0x05d2#32; decide,
        hA6.1.trans hA2x2, hA6.2.1.trans hA2x8, hA6.2.2.1.trans hA2x9,
        hA6.2.2.2.1.trans hA2x14, hA6.2.2.2.2.1.trans x13_A2,
        by rw [hnFg8]; exact hA6.2.2.2.2.2.1.trans (BitVec.zero_add 8#32),
        (congrArg BioFifo.entries (hA6.2.2.2.2.2.2.1.trans hWp.1)).trans hA2f0,
        f123Eq_trans_sg hA6.2.2.2.2.2.2.2.1 hWp.2.1, hA6.2.2.2.2.2.2.2.2.trans hWp.2.2⟩
    · have hcL8 : cL8 = [] := by
        apply List.eq_nil_of_length_eq_zero
        have hL := hH1Eq; dsimp only [bCl] at hL; dsimp only [cL8]; rw [List.length_drop, hL]
        simp [h10]
      have hBltEq : execXyzzOp cBlt (.blt .x6 .x5 6#32) 4 fA2 = { fA2 with pc := 0x05d2#32 } := by
        rw [exec_blt_eq_sg, pcA2, x6_A2, x5_A2, hltTest,
          show decide (10 ≤ b) = true by simp; omega]
        rw [show (if true = true then (0x05cc#32 + 6#32) &&& ~~~1#32
            else (0x05cc#32 + 4#32) &&& ~~~1#32) = 0x05d2#32 by decide]
      rw [hBltEq] at rBlt
      have hnFgEq : nFg = (19 - b) / 2 + 3 := by dsimp only [nFg]; rw [sgLimbs_eq_formula hb]; omega
      have hWp := with_pc_pres fA2 0x05d2#32
      exact ⟨{ fA2 with pc := 0x05d2#32 },
        xyzzRun_cast rBlt (by simp [h10]) (by simp [h10]) (by rw [hcL8, List.append_nil]),
        rfl, hA2x2, hA2x8, hA2x9, hA2x14, x13_A2, by rw [hnFgEq]; exact x6_A2,
        (congrArg BioFifo.entries hWp.1).trans hA2f0, hWp.2.1, hWp.2.2⟩
  rcases hClampRes with ⟨fCl, rCl, pcCl, x2_Cl, x8_Cl, x9_Cl, x14_Cl, x13_Cl, x6_Cl, f0_Cl,
    f123_Cl, mCl⟩
  have hfullA : XyzzRun (blockPcs 0x05b0 sgLpA1Steps ++ [0x05b6#32] ++ divstepsNPcs ++
        blockPcs 0x05b8 sgLpA2Steps ++ [0x05cc#32] ++ (if b < 10 then [0x05d0#32] else []))
      ([sgLd 0x05b0#32 (0x0eec#32 + 204#32), sgLd 0x05b2#32 (0x0eec#32 + 36#32),
        sgLd 0x05b4#32 0x0eec#32, sgNs 0x05b6#32] ++ divstepsNObs ++
        [sgSt 0x05b8#32 (0x0eec#32 + 204#32), sgNs 0x05ba#32, sgNs 0x05bc#32, sgNs 0x05be#32,
         sgNs 0x05c0#32, sgNs 0x05c2#32, sgNs 0x05c4#32, sgNs 0x05c8#32, sgNs 0x05ca#32,
         sgNs 0x05cc#32] ++ (if b < 10 then [sgNs 0x05d0#32] else [])) fs0 clks fCl :=
    xyzzRun_cast ((((rA1.trans rJD).trans rDiv).trans rA2).trans rCl)
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by rw [hObsA1, hObsA2]; simp only [List.append_assoc, List.cons_append, List.nil_append])
      hSpA.symm
  exact ⟨fCl, hfullA, pcCl, x2_Cl, x8_Cl, x9_Cl, x14_Cl, x13_Cl, x6_Cl, f0_Cl,
    f123Eq_trans_sg f123_Cl (f123Eq_trans_sg hA2f (fifosEq_f123 hfDiv_f)), mCl.trans mA2⟩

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
  rcases fCl with ⟨pcCl_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, mCl, ⟨qf0e, qf0l⟩, qf1, qf2, qf3⟩
  change pcCl_ = 0x05d2#32 at pcCl; change q2 = 0x0eec#32 at x2_Cl
  change q8 = BitVec.ofInt 32 s30.mat.u at x8_Cl; change q9 = BitVec.ofInt 32 s30.mat.v at x9_Cl
  change q14 = ra at x14_Cl; change q13 = BitVec.ofNat 32 (19 - b) at x13_Cl
  change q6 = BitVec.ofNat 32 nFg at x6_Cl
  change qf0e = [BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r] at f0_Cl
  subst pcCl_ q2 q8 q9 q14 q13 q6 qf0e
  let fCl0 : XyzzFastState :=
    ⟨0x05d2#32, ⟨q1, 0x0eec#32, q3, q4, q5, BitVec.ofNat 32 nFg, q7, BitVec.ofInt 32 s30.mat.u,
      BitVec.ofInt 32 s30.mat.v, q10, q11, q12, BitVec.ofNat 32 (19 - b), ra, q15⟩,
      q26, q27, mCl, ⟨[BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r], qf0l⟩,
      qf1, qf2, qf3⟩
  have rB1 := xyzzRun_block_anyClks 0x05d2 sgLpB1Steps cB1 fCl0 rfl
    (by dsimp only [cB1]; rw [List.length_take, hH1Eq]; simp [sgLpB1Steps]; omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl, rfl, trivial, trivial⟩
  let fB1 := execXyzzBlock0 sgLpB1Steps fCl0
  have hObsB1 : blockObs0 0x05d2 sgLpB1Steps fCl0 =
      [sgNs 0x05d2#32, sgNs 0x05d4#32, sgNs 0x05d6#32, sgNs 0x05d8#32] := rfl
  obtain ⟨fJF1, rJF1, pcJF1, x1_JF1, x2_JF1, x6_JF1, x8_JF1, x9_JF1, x10_JF1, _, _, ffJF1, mJF1⟩ :=
    jal_x1_sg (fs := fB1) (pc := 0x05da) (tgt := 0x0894#32) (ret := 0x05dc#32) (clk := cJF1)
      (execXyzzBlock0_pc sgLpB1Steps 0x05d2 fCl0 rfl (by decide) (by decide))
      hC.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
  have mJF1' : fJF1.mem = mCl := mJF1.trans (rfl : fB1.mem = mCl)
  have hFMemJF1 : memSignedVal fJF1.mem 964 nFg = fk := by rw [mJF1']; exact hfMem
  have hGMemJF1 : memSignedVal fJF1.mem 955 nFg = gk := by rw [mJF1']; exact hgMem
  obtain ⟨fFg1, rFg1, pcFg1, _, x2_Fg1, x8_Fg1, x9_Fg1, x15_Fg1, hFnewEq, ffFg1, hprFg1⟩ :=
    xyzz_sg_update_fg_spec (fs := fJF1) (u := BitVec.ofInt 32 s30.mat.u)
      (v := BitVec.ofInt 32 s30.mat.v) (dstW := 973) (n := nFg) (clks := cFg1)
      pcJF1 (x2_JF1.trans (rfl : fB1.getR .x2 = 0x0eec#32)) x1_JF1
      (x10_JF1.trans (by change 0x0eec#32 + 0x48#32 = BitVec.ofNat 32 (4 * 973); decide))
      (x8_JF1.trans (rfl : fB1.getR .x8 = BitVec.ofInt 32 s30.mat.u))
      (x9_JF1.trans (rfl : fB1.getR .x9 = BitVec.ofInt 32 s30.mat.v))
      (x6_JF1.trans (rfl : fB1.getR .x6 = BitVec.ofNat 32 nFg)) hLimbPos.1 hLimbPos.2 (Or.inr rfl)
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
    exact Int.eq_of_mul_eq_mul_right (by decide : (2 ^ 30 : Int) ≠ 0) (by grind)
  -- B2 + jal sg_update_de_sel (d_new at 998)
  have hB1f : F123Eq fB1 fCl0 :=
    ⟨(rfl : fB1.f1 = qf1), (rfl : fB1.f2 = qf2), (rfl : fB1.f3 = qf3)⟩
  have hFg1f : F123Eq fFg1 fCl0 :=
    f123Eq_trans_sg (fifosEq_f123 ffFg1) (f123Eq_trans_sg (fifosEq_f123 ffJF1) hB1f)
  have hf0Fg1 : fFg1.f0.entries = [BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r, ra,
      BitVec.ofNat 32 (19 - b), BitVec.ofNat 32 nFg] := by
    rw [ffFg1.1, ffJF1.1]; rfl
  rcases fFg1 with ⟨pcFg1_, ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩,
    p26, p27, mpFg1, ⟨pf0e, pf0l⟩, pf1, pf2, pf3⟩
  let fSign := mpFg1 (BitVec.ofNat 10 (973 + nFg))
  have hPresFg1 : ∀ a : BitVec 10, a.toNat < 973 ∨ 973 + nFg + 1 ≤ a.toNat →
      mpFg1 a = mCl a := fun a ha => (hprFg1 a ha).trans (congrFun mJF1' a)
  change pcFg1_ = 0x05dc#32 at pcFg1; change p2 = 0x0eec#32 at x2_Fg1
  change p8 = BitVec.ofInt 32 s30.mat.u at x8_Fg1; change p9 = BitVec.ofInt 32 s30.mat.v at x9_Fg1
  change p15 = fSign at x15_Fg1
  change pf0e = [BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r, ra,
    BitVec.ofNat 32 (19 - b), BitVec.ofNat 32 nFg] at hf0Fg1
  subst pcFg1_ p2 p8 p9 p15 pf0e
  let fFg1' : XyzzFastState :=
    ⟨0x05dc#32, ⟨p1, 0x0eec#32, p3, p4, p5, p6, p7, BitVec.ofInt 32 s30.mat.u,
      BitVec.ofInt 32 s30.mat.v, p10, p11, p12, p13, p14, fSign⟩, p26, p27, mpFg1,
      ⟨[BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r, ra,
        BitVec.ofNat 32 (19 - b), BitVec.ofNat 32 nFg], pf0l⟩, pf1, pf2, pf3⟩
  have rB2 := xyzzRun_block_anyClks 0x05dc sgLpB2Steps cB2 fFg1' rfl
    (by dsimp only [cB2]; rw [List.length_take, List.length_drop, hH1Eq]; simp [sgLpB2Steps]; omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, trivial, trivial⟩
  let fB2 := execXyzzBlock0 sgLpB2Steps fFg1'
  have hObsB2 : blockObs0 0x05dc sgLpB2Steps fFg1' = [sgNs 0x05dc#32, sgNs 0x05de#32] := rfl
  obtain ⟨fJD1, rJD1, pcJD1, x1_JD1, x2_JD1, _, x8_JD1, x9_JD1, x10_JD1, _, _, ffJD1, mJD1⟩ :=
    jal_x1_sg (fs := fB2) (pc := 0x05e0) (tgt := 0x0594#32) (ret := 0x05e2#32) (clk := cJD1)
      (execXyzzBlock0_pc sgLpB2Steps 0x05dc fFg1' rfl (by decide) (by decide))
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
  have mJD1' : fJD1.mem = mpFg1 := mJD1.trans (rfl : fB2.mem = mpFg1)
  obtain ⟨fDe1, rDe1, pcDe1, _, x2_De1, hDnewMod, ffDe1, hprDe1⟩ :=
    xyzz_sg_update_de_sel_spec (fs := fJD1) (u := BitVec.ofInt 32 s30.mat.u)
      (v := BitVec.ofInt 32 s30.mat.v) (dstW := 998) (modN := modN) (clks := cDe1)
      pcJD1 (x2_JD1.trans (rfl : fB2.getR .x2 = 0x0eec#32)) x1_JD1
      (x10_JD1.trans (by change 0x0eec#32 + 0xac#32 = BitVec.ofNat 32 (4 * 998); decide))
      (x8_JD1.trans (rfl : fB2.getR .x8 = BitVec.ofInt 32 s30.mat.u))
      (x9_JD1.trans (rfl : fB2.getR .x9 = BitVec.ofInt 32 s30.mat.v))
      (by rw [mJD1', hPresFg1 1016#10 (Or.inr (by simp; omega))]; exact hmod)
      (by rw [← memReadWords_eq_fsReadWords] at hkn ⊢; rw [← hkn]
          exact memReadWords_congr_sg fun j hj => by
            rw [mJD1', hPresFg1 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega))])
      (Or.inr rfl) (by rw [hUInt, hVInt]; exact hm30Props.2.2.2.2.2.1)
      (validRetPc_of_check sgRunRetPcs_ok (by simp))
      (by dsimp only [cDe1, nDe]; rw [List.length_take, List.length_drop, hH1Eq]; omega)
  have hDnewVal : (xyzzWordsVal (memReadWords fDe1.mem 998 8) : Int) % (M : Int) =
      (mat'.v * (e0 : Int)) % (M : Int) := by
    have hd1 : memReadWords fJD1.mem 982 8 = memReadWords mCl 982 8 :=
      memReadWords_congr_sg fun j hj => by
        rw [mJD1', hPresFg1 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega))]
    have he1 : memReadWords fJD1.mem 990 8 = memReadWords mCl 990 8 :=
      memReadWords_congr_sg fun j hj => by
        rw [mJD1', hPresFg1 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega))]
    rw [hDnewMod, hUInt, hVInt, hd1, he1, hmatEq]; exact lin_comb_mod_eq hdMem heMem
  -- Pop 6 words from f0 + beqz x13, +0x22
  have hB2f : F123Eq fB2 fFg1' :=
    ⟨(rfl : fB2.f1 = pf1), (rfl : fB2.f2 = pf2), (rfl : fB2.f3 = pf3)⟩
  have hDe1f : F123Eq fDe1 fCl0 :=
    f123Eq_trans_sg (fifosEq_f123 ffDe1) (f123Eq_trans_sg (fifosEq_f123 ffJD1)
      (f123Eq_trans_sg hB2f hFg1f))
  have hf0De1 : fDe1.f0.entries = [BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r, ra,
      BitVec.ofNat 32 (19 - b), BitVec.ofNat 32 nFg, fSign] := by
    rw [ffDe1.1, ffJD1.1]; rfl
  rcases fDe1 with ⟨pcDe1_, ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15⟩,
    t26, t27, mtDe1, ⟨tf0e, tf0l⟩, tf1, tf2, tf3⟩
  change pcDe1_ = 0x05e2#32 at pcDe1; change t2 = 0x0eec#32 at x2_De1
  change tf0e = [BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r, ra,
    BitVec.ofNat 32 (19 - b), BitVec.ofNat 32 nFg, fSign] at hf0De1
  subst pcDe1_ t2 tf0e
  let fDe1' : XyzzFastState :=
    ⟨0x05e2#32, ⟨t1, 0x0eec#32, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15⟩,
      t26, t27, mtDe1, ⟨[BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r, ra,
        BitVec.ofNat 32 (19 - b), BitVec.ofNat 32 nFg, fSign], tf0l⟩, tf1, tf2, tf3⟩
  have rPop := xyzzRun_block_anyClks 0x05e2 sgLpPopSteps cPop fDe1' rfl
    (by dsimp only [cPop]; rw [List.length_take, List.length_drop,
        hH1Eq]; simp [sgLpPopSteps]; omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  obtain ⟨fPop, hfPop⟩ : ∃ s, execXyzzBlock0 sgLpPopSteps fDe1' = s := ⟨_, rfl⟩
  rw [hfPop] at rPop
  have pcPop : fPop.pc = 0x05ee#32 := by
    rw [← hfPop]; exact execXyzzBlock0_pc sgLpPopSteps 0x05e2 fDe1' rfl (by decide) (by decide)
  have hObsPop : blockObs0 0x05e2 sgLpPopSteps fDe1' =
      [sgNs 0x05e2#32, sgNs 0x05e4#32, sgNs 0x05e6#32, sgNs 0x05e8#32, sgNs 0x05ea#32,
       sgNs 0x05ec#32] := rfl
  have mP : fPop.mem = mtDe1 := by rw [← hfPop]; rfl
  have hPopf : F123Eq fPop fDe1' := by rw [← hfPop]; exact ⟨rfl, rfl, rfl⟩
  have hPop8 : fPop.getR .x8 = BitVec.ofInt 32 s30.mat.q := by rw [← hfPop]; rfl
  have hPop9 : fPop.getR .x9 = BitVec.ofInt 32 s30.mat.r := by rw [← hfPop]; rfl
  have hPop2 : fPop.getR .x2 = 0x0eec#32 := by rw [← hfPop]; rfl
  have hPop14 : fPop.getR .x14 = ra := by rw [← hfPop]; rfl
  have hPop13 : fPop.getR .x13 = BitVec.ofNat 32 (19 - b) := by rw [← hfPop]; rfl
  have hPop6 : fPop.getR .x6 = BitVec.ofNat 32 nFg := by rw [← hfPop]; rfl
  have hPop15 : fPop.getR .x15 = fSign := by rw [← hfPop]; rfl
  have hPopf0 : fPop.f0.entries = [] := by rw [← hfPop]; rfl
  clear hfPop
  have rBeq := xyzzRun_step1 0x05ee 2 (.beq .x13 .x0 0x22#32) cBeq fPop pcPop
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have hBeqEq : execXyzzOp cBeq (.beq .x13 .x0 0x22#32) 2 fPop =
      { fPop with pc := if b = 19 then 0x0610#32 else 0x05f0#32 } := by
    rw [exec_beq_eq_sg, pcPop, hPop13, show fPop.getR .x0 = 0#32 from rfl,
      show (0x05ee#32 + 0x22#32 : BitVec 32) &&& ~~~1#32 = 0x0610#32 by decide,
      show (0x05ee#32 + 2#32 : BitVec 32) &&& ~~~1#32 = 0x05f0#32 by decide]
    by_cases h19 : b = 19
    · subst h19; simp
    · rw [beq_false_of_ne (bv32_ofNat_ne_zero (by omega) (by omega))]; simp [h19]
  rw [hBeqEq] at rBeq
  have hObsBeq : fastOpObs 0x05ee#32 (.beq .x13 .x0 0x22#32) fPop = sgNs 0x05ee#32 := rfl
  rw [hObsB1] at rB1; rw [hObsB2] at rB2; rw [hObsPop] at rPop; rw [hObsBeq] at rBeq
  have hfull : XyzzRun (blockPcs 0x05d2 sgLpB1Steps ++ [0x05da#32] ++ sgUpdateFgPcs nFg ++
        blockPcs 0x05dc sgLpB2Steps ++ [0x05e0#32] ++ sgUpdateDeSelPcs modN ++
        blockPcs 0x05e2 sgLpPopSteps ++ [0x05ee#32])
      ([sgNs 0x05d2#32, sgNs 0x05d4#32, sgNs 0x05d6#32, sgNs 0x05d8#32, sgNs 0x05da#32] ++
        sgUpdateFgObs (BitVec.ofNat 32 (4 * 973)) 0x0eec#32 nFg ++
        [sgNs 0x05dc#32, sgNs 0x05de#32, sgNs 0x05e0#32] ++
        sgUpdateDeSelObs modN (BitVec.ofNat 32 (4 * 998)) ++
        [sgNs 0x05e2#32, sgNs 0x05e4#32, sgNs 0x05e6#32, sgNs 0x05e8#32, sgNs 0x05ea#32,
         sgNs 0x05ec#32, sgNs 0x05ee#32]) fCl0 clks
      { fPop with pc := if b = 19 then 0x0610#32 else 0x05f0#32 } :=
    xyzzRun_cast (((((((rB1.trans rJF1).trans rFg1).trans rB2).trans rJD1).trans rDe1).trans
      rPop).trans rBeq)
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by simp only [List.append_assoc, List.cons_append, List.nil_append]) hSpB.symm
  have hmOut : ∀ a : BitVec 10, a.toNat < 973 ∨ (973 + nFg + 1 ≤ a.toNat ∧ a.toNat < 998) ∨
      1006 ≤ a.toNat → fPop.mem a = mCl a := fun a ha => by
    rw [mP]; change fDe1'.mem a = mCl a; rw [hprDe1 a (by omega), mJD1', hPresFg1 a (by omega)]
  have hFnewPop : memSignedVal fPop.mem 973 nFg = fk' := by
    rw [← hFnewVal]; exact memSignedVal_congr fun j hj => by
      rw [mP]; change fDe1'.mem _ = mpFg1 _
      rw [hprDe1 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), mJD1']
  have hSignPop : fPop.mem (BitVec.ofNat 10 (973 + nFg)) = fSign := by
    rw [mP]; change fDe1'.mem _ = mpFg1 _
    rw [hprDe1 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), mJD1']
  exact ⟨{ fPop with pc := if b = 19 then 0x0610#32 else 0x05f0#32 }, hfull, rfl,
    hPop2, hPop8.trans (by rw [hmDiv.2.2.2.2.2.1]), hPop9.trans (by rw [hmDiv.2.2.2.2.2.2]),
    hPop14, hPop13, hPop6, hPop15.trans hSignPop.symm, hPopf0,
    hFnewPop,
      by change (xyzzWordsVal (memReadWords fPop.mem 998 8) : Int) % _ = _; rw [mP]; exact hDnewVal,
    f123Eq_trans_sg hPopf hDe1f, hmOut⟩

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
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, mf, ⟨f0e, f0l⟩, bf1, bf2, bf3⟩
  change pc0 = 0x05f0#32 at hpc; change r2 = 0x0eec#32 at hsp
  change r8 = BitVec.ofInt 32 m30.q at hx8; change r9 = BitVec.ofInt 32 m30.r at hx9
  change r14 = ra at hx14; change r13 = BitVec.ofNat 32 (19 - b) at hx13
  change r6 = BitVec.ofNat 32 nFg at hx6; change f0e = [] at hf0
  subst pc0 r2 r8 r9 r14 r13 r6 f0e
  let fs0 : XyzzFastState :=
    ⟨0x05f0#32, ⟨r1, 0x0eec#32, r3, r4, r5, BitVec.ofNat 32 nFg, r7, BitVec.ofInt 32 m30.q,
      BitVec.ofInt 32 m30.r, r10, r11, r12, BitVec.ofNat 32 (19 - b), ra, r15⟩,
      r26, r27, mf, ⟨[], f0l⟩, bf1, bf2, bf3⟩
  have rC1 := xyzzRun_block_anyClks 0x05f0 sgLpC1Steps cC1 fs0 rfl
    (by dsimp only [cC1]; rw [List.length_take, hLen]; simp [sgLpC1Steps]; omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, rfl, rfl, trivial, trivial⟩
  let fC1 := execXyzzBlock0 sgLpC1Steps fs0
  have hObsC1 : blockObs0 0x05f0 sgLpC1Steps fs0 =
      [sgNs 0x05f0#32, sgNs 0x05f2#32, sgNs 0x05f4#32, sgNs 0x05f6#32] := rfl
  obtain ⟨fJF2, rJF2, pcJF2, x1_JF2, x2_JF2, x6_JF2, x8_JF2, x9_JF2, x10_JF2, _, _, ffJF2, mJF2⟩ :=
    jal_x1_sg (fs := fC1) (pc := 0x05f8) (tgt := 0x0894#32) (ret := 0x05fa#32) (clk := cJF2)
      (execXyzzBlock0_pc sgLpC1Steps 0x05f0 fs0 rfl (by decide) (by decide))
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
  have mJF2' : fJF2.mem = mf := mJF2.trans (rfl : fC1.mem = mf)
  obtain ⟨fFg2, rFg2, pcFg2, _, x2_Fg2, x8_Fg2, x9_Fg2, _, hGnewEq, ffFg2, hprFg2⟩ :=
    xyzz_sg_update_fg_spec (fs := fJF2) (u := BitVec.ofInt 32 m30.q)
      (v := BitVec.ofInt 32 m30.r) (dstW := 955) (n := nFg) (clks := cFg2)
      pcJF2 (x2_JF2.trans (rfl : fC1.getR .x2 = 0x0eec#32)) x1_JF2
      (x10_JF2.trans (by change 0#32 + 0x0eec#32 = BitVec.ofNat 32 (4 * 955); decide))
      (x8_JF2.trans (rfl : fC1.getR .x8 = BitVec.ofInt 32 m30.q))
      (x9_JF2.trans (rfl : fC1.getR .x9 = BitVec.ofInt 32 m30.r))
      (x6_JF2.trans (rfl : fC1.getR .x6 = BitVec.ofNat 32 nFg)) hLimbPos.1 hLimbPos.2 (Or.inl rfl)
      (by rw [hQInt, hRInt]; exact hm30Props.2.2.2.2.2.2)
      (by rw [hQInt, hRInt, mJF2', hfMem, hgMem, hApply.2]; exact Int.dvd_mul_right ..)
      (by rw [hQInt, hRInt, mJF2', hfMem, hgMem, hApply.2]
          have := Int.mul_le_mul_of_nonneg_right (Int.le_trans (Int.neg_le_neg hPowMono) hgk'Lo)
            (by decide : (0 : Int) ≤ 2 ^ 30)
          grind)
      (by rw [hQInt, hRInt, mJF2', hfMem, hgMem, hApply.2]
          have := Int.mul_lt_mul_of_pos_right (Int.lt_of_lt_of_le hgk'Hi hPowMono)
            (by decide : (0 : Int) < 2 ^ 30)
          grind)
      (validRetPc_of_check sgRunRetPcs_ok (by simp))
      (by dsimp only [cFg2]; rw [List.length_take, List.length_drop, hLen]; omega)
  have hGnewVal : memSignedVal fFg2.mem 955 nFg = gk' := by
    rw [hQInt, hRInt, mJF2', hfMem, hgMem, hApply.2] at hGnewEq
    exact Int.eq_of_mul_eq_mul_right (by decide : (2 ^ 30 : Int) ≠ 0) (by grind)
  -- addi x10, sp, 0x8c (990); jal sg_update_de_sel (e_new at 990)
  have hC1f : F123Eq fC1 fs0 :=
    ⟨(rfl : fC1.f1 = bf1), (rfl : fC1.f2 = bf2), (rfl : fC1.f3 = bf3)⟩
  have hFg2f : F123Eq fFg2 fs0 :=
    f123Eq_trans_sg (fifosEq_f123 ffFg2) (f123Eq_trans_sg (fifosEq_f123 ffJF2) hC1f)
  have hf0Fg2 : fFg2.f0.entries = [BitVec.ofNat 32 nFg, ra, BitVec.ofNat 32 (19 - b)] := by
    rw [ffFg2.1, ffJF2.1]; rfl
  rcases fFg2 with ⟨pcFg2_, ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩,
    p26, p27, mpFg2, pf0, pf1, pf2, pf3⟩
  change pcFg2_ = 0x05fa#32 at pcFg2; change p2 = 0x0eec#32 at x2_Fg2
  change p8 = BitVec.ofInt 32 m30.q at x8_Fg2; change p9 = BitVec.ofInt 32 m30.r at x9_Fg2
  subst pcFg2_ p2 p8 p9
  let fFg2' : XyzzFastState :=
    ⟨0x05fa#32, ⟨p1, 0x0eec#32, p3, p4, p5, p6, p7, BitVec.ofInt 32 m30.q, BitVec.ofInt 32 m30.r,
      p10, p11, p12, p13, p14, p15⟩, p26, p27, mpFg2, pf0, pf1, pf2, pf3⟩
  have rAe := xyzzRun_step1 0x05fa 2 (.addi .x10 .x2 0x8c#32) cAe fFg2' rfl
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  let fAe := execXyzzOp cAe (.addi .x10 .x2 0x8c#32) 2 fFg2'
  obtain ⟨fJD2, rJD2, pcJD2, x1_JD2, x2_JD2, _, x8_JD2, x9_JD2, x10_JD2, _, _, ffJD2, mJD2⟩ :=
    jal_x1_sg (fs := fAe) (pc := 0x05fc) (tgt := 0x0594#32) (ret := 0x05fe#32) (clk := cJD2)
      (by change (0x05fa#32 + 2#32) &&& ~~~1#32 = 0x05fc#32; decide)
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
  have mJD2' : fJD2.mem = mpFg2 := mJD2.trans (rfl : fAe.mem = mpFg2)
  obtain ⟨fDe2, rDe2, pcDe2, _, x2_De2, hEnewMod, ffDe2, hprDe2⟩ :=
    xyzz_sg_update_de_sel_spec (fs := fJD2) (u := BitVec.ofInt 32 m30.q)
      (v := BitVec.ofInt 32 m30.r) (dstW := 990) (modN := modN) (clks := cDe2)
      pcJD2 (x2_JD2.trans (rfl : fAe.getR .x2 = 0x0eec#32)) x1_JD2
      (x10_JD2.trans (by change 0x0eec#32 + 0x8c#32 = BitVec.ofNat 32 (4 * 990); decide))
      (x8_JD2.trans (rfl : fAe.getR .x8 = BitVec.ofInt 32 m30.q))
      (x9_JD2.trans (rfl : fAe.getR .x9 = BitVec.ofInt 32 m30.r))
      (by rw [mJD2']; change fFg2'.mem 1016#10 = _; rw [hprFg2 1016#10 (by simp; omega),
                                                                           mJF2']; exact hmod)
      (by rw [← memReadWords_eq_fsReadWords] at hkn ⊢; rw [← hkn]
          exact memReadWords_congr_sg fun j hj => by
            rw [mJD2']; change fFg2'.mem _ = mf _
            rw [hprFg2 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), mJF2'])
      (Or.inl rfl) (by rw [hQInt, hRInt]; exact hm30Props.2.2.2.2.2.2)
      (validRetPc_of_check sgRunRetPcs_ok (by simp))
      (by dsimp only [cDe2, nDe]; rw [List.length_drop, hLen]; omega)
  have hEnewVal : (xyzzWordsVal (memReadWords fDe2.mem 990 8) : Int) % (M : Int) =
      (mat'.r * (e0 : Int)) % (M : Int) := by
    have hd1 : memReadWords fJD2.mem 982 8 = memReadWords mf 982 8 :=
      memReadWords_congr_sg fun j hj => by
        rw [mJD2']; change fFg2'.mem _ = mf _
        rw [hprFg2 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega)), mJF2']
    have he1 : memReadWords fJD2.mem 990 8 = memReadWords mf 990 8 :=
      memReadWords_congr_sg fun j hj => by
        rw [mJD2']; change fFg2'.mem _ = mf _
        rw [hprFg2 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega)), mJF2']
    rw [hEnewMod, hQInt, hRInt, hd1, he1, hmatEq]; exact lin_comb_mod_eq hdMem heMem
  have hObsAe : fastOpObs 0x05fa#32 (.addi .x10 .x2 0x8c#32) fFg2' = sgNs 0x05fa#32 := rfl
  rw [hObsC1] at rC1; rw [hObsAe] at rAe
  have hRunA : XyzzRun (blockPcs 0x05f0 sgLpC1Steps ++ [0x05f8#32] ++ sgUpdateFgPcs nFg ++
        [0x05fa#32, 0x05fc#32] ++ sgUpdateDeSelPcs modN)
      ([sgNs 0x05f0#32, sgNs 0x05f2#32, sgNs 0x05f4#32, sgNs 0x05f6#32, sgNs 0x05f8#32] ++
        sgUpdateFgObs (BitVec.ofNat 32 (4 * 955)) 0x0eec#32 nFg ++
        [sgNs 0x05fa#32, sgNs 0x05fc#32] ++
        sgUpdateDeSelObs modN (BitVec.ofNat 32 (4 * 990))) fs0 clks fDe2 :=
    xyzzRun_cast (((((rC1.trans rJF2).trans rFg2).trans rAe).trans rJD2).trans rDe2)
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by simp only [List.append_assoc, List.cons_append, List.nil_append]) hSplit.symm
  have hGnewDe2 : memSignedVal fDe2.mem 955 nFg = gk' := by
    rw [← hGnewVal]; exact memSignedVal_congr fun j hj => by
      rw [hprDe2 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), mJD2']
  have hAef : F123Eq fAe fFg2' :=
    ⟨(rfl : fAe.f1 = pf1), (rfl : fAe.f2 = pf2), (rfl : fAe.f3 = pf3)⟩
  exact ⟨fDe2, hRunA, pcDe2, x2_De2,
    by rw [ffDe2.1, ffJD2.1, (rfl : fAe.f0 = pf0)]; exact hf0Fg2, hGnewDe2, hEnewVal,
    f123Eq_trans_sg (fifosEq_f123 ffDe2) (f123Eq_trans_sg (fifosEq_f123 ffJD2)
      (f123Eq_trans_sg hAef hFg2f)),
    fun a ha => by
      rcases ha with h1 | ⟨h2, h3⟩ | h4
      · rw [hprDe2 a (Or.inl (by omega)), mJD2']; change fFg2'.mem a = mf a
        rw [hprFg2 a (Or.inl (by omega)), mJF2']
      · rw [hprDe2 a (Or.inl (by omega)), mJD2']; change fFg2'.mem a = mf a
        rw [hprFg2 a (Or.inr (by omega)), mJF2']
      · rw [hprDe2 a (Or.inr (by omega)), mJD2']; change fFg2'.mem a = mf a
        rw [hprFg2 a (Or.inr (by omega)), mJF2']⟩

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
  have hIncN : BitVec.ofNat 32 nFg + 1#32 = BitVec.ofNat 32 (nFg + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [nFg, BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases fDe2 with ⟨pcDe2_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, mqDe2, ⟨qf0e, qf0l⟩, qf1, qf2, qf3⟩
  change pcDe2_ = 0x05fe#32 at pcDe2; change q2 = 0x0eec#32 at x2_De2
  change qf0e = [BitVec.ofNat 32 nFg, ra, BitVec.ofNat 32 (19 - b)] at hf0De2
  subst pcDe2_ q2 qf0e
  let fDe2' : XyzzFastState :=
    ⟨0x05fe#32, ⟨q1, 0x0eec#32, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
      q26, q27, mqDe2, ⟨[BitVec.ofNat 32 nFg, ra, BitVec.ofNat 32 (19 - b)], qf0l⟩,
      qf1, qf2, qf3⟩
  have rC2 := xyzzRun_block_anyClks 0x05fe sgLpC2Steps cC2 fDe2' rfl
    (by dsimp only [cC2]; rw [List.length_take, List.length_drop, hLen]; simp [sgLpC2Steps]; omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨rfl, trivial, trivial, trivial, trivial⟩
  let fC2 := execXyzzBlock0 sgLpC2Steps fDe2'
  have hObsC2 : blockObs0 0x05fe sgLpC2Steps fDe2' =
      [sgNs 0x05fe#32, sgNs 0x0600#32, sgNs 0x0602#32, sgNs 0x0604#32] := rfl
  obtain ⟨fJCw, rJCw, pcJCw, x1_JCw, x2_JCw, _, _, _, x10_JCw, x11_JCw, x12_JCw, ffJCw, mJCw⟩ :=
    jal_x1_sg (fs := fC2) (pc := 0x0606) (tgt := 0x0158#32) (ret := 0x0608#32) (clk := cJCw)
      (execXyzzBlock0_pc sgLpC2Steps 0x05fe fDe2' rfl (by decide) (by decide))
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
  have mJCw' : fJCw.mem = mqDe2 := mJCw.trans (rfl : fC2.mem = mqDe2)
  obtain ⟨fCw, rCw, pcCw, _, x2_Cw, _, _, _, _, _, _, ffCw, mCw⟩ :=
    xyzz_copy_w_spec (fs := fJCw) (dst := 0x0eec#32 + 36#32) (src := 0x0eec#32 + 72#32)
      (n := nFg + 1) (clks := cCw) pcJCw
      (x10_JCw.trans (rfl : fC2.getR .x10 = 0x0eec#32 + 36#32))
      (x11_JCw.trans (rfl : fC2.getR .x11 = 0x0eec#32 + 72#32))
      (x12_JCw.trans ((rfl : fC2.getR .x12 = BitVec.ofNat 32 nFg + 1#32).trans hIncN)) x1_JCw
      (by omega) (by decide) (by decide)
      (by rw [show (0x0eec#32 + 36#32 : BitVec 32).toNat = 3856 by decide]; omega)
      (by decide) (by rw [show (0x0eec#32 + 72#32 : BitVec 32).toNat = 3892 by decide]; omega)
      (Or.inl (by rw [show (0x0eec#32 + 36#32 : BitVec 32).toNat = 3856 by decide,
                      show (0x0eec#32 + 72#32 : BitVec 32).toNat = 3892 by decide]; omega))
      (validRetPc_of_check sgRunRetPcs_ok (by simp))
      (by dsimp only [cCw]; rw [List.length_take, List.length_drop, hLen]; omega)
  -- C3 + jal copy_w8(982, 998) + j 0x05b0
  have hC2f : F123Eq fC2 fDe2' :=
    ⟨(rfl : fC2.f1 = qf1), (rfl : fC2.f2 = qf2), (rfl : fC2.f3 = qf3)⟩
  have hCwf : F123Eq fCw fs :=
    f123Eq_trans_sg (fifosEq_f123 ffCw) (f123Eq_trans_sg (fifosEq_f123 ffJCw)
      (f123Eq_trans_sg hC2f f123A))
  have x2_Cw' : fCw.getR .x2 = 0x0eec#32 := x2_Cw.trans (x2_JCw.trans (rfl : fC2.getR .x2 = _))
  have hf0Cw : fCw.f0.entries = [ra, BitVec.ofNat 32 (19 - b)] := by
    rw [ffCw.1, ffJCw.1]; rfl
  rcases fCw with ⟨pcCw_, ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩,
    p26, p27, mpCw, pf0, pf1, pf2, pf3⟩
  change pcCw_ = 0x0608#32 at pcCw; change p2 = 0x0eec#32 at x2_Cw'; subst pcCw_ p2
  let fCw' : XyzzFastState :=
    ⟨0x0608#32, ⟨p1, 0x0eec#32, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩,
      p26, p27, mpCw, pf0, pf1, pf2, pf3⟩
  have rC3 := xyzzRun_block_anyClks 0x0608 sgLpC3Steps cC3 fCw' rfl
    (by dsimp only [cC3]; rw [List.length_take, List.length_drop, hLen]; simp [sgLpC3Steps]; omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨trivial, trivial, trivial⟩
  let fC3 := execXyzzBlock0 sgLpC3Steps fCw'
  have hObsC3 : blockObs0 0x0608 sgLpC3Steps fCw' = [sgNs 0x0608#32, sgNs 0x060a#32] := rfl
  obtain ⟨fJC8, rJC8, pcJC8, x1_JC8, x2_JC8, _, _, _, x10_JC8, x11_JC8, _, ffJC8, mJC8⟩ :=
    jal_x1_sg (fs := fC3) (pc := 0x060c) (tgt := 0x0156#32) (ret := 0x060e#32) (clk := cJC8)
      (execXyzzBlock0_pc sgLpC3Steps 0x0608 fCw' rfl (by decide) (by decide))
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
  have mJC8' : fJC8.mem = mpCw := mJC8.trans (rfl : fC3.mem = mpCw)
  obtain ⟨fC8, rC8, pcC8, _, x2_C8, _, _, _, _, _, _, ffC8, mC8⟩ :=
    xyzz_copy_w8_spec (fs := fJC8) (dst := 0x0eec#32 + 108#32) (src := 0x0eec#32 + 172#32)
      (clks := cC8) pcJC8
      (x10_JC8.trans (rfl : fC3.getR .x10 = 0x0eec#32 + 108#32))
      (x11_JC8.trans (rfl : fC3.getR .x11 = 0x0eec#32 + 172#32)) x1_JC8
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
      (validRetPc_of_check sgRunRetPcs_ok (by simp))
      (by dsimp only [cC8]; rw [List.length_take, List.length_drop, hLen]; omega)
  have rJL := xyzzRun_step1 0x060e 2 (.jal .x0 0xffffffa2#32) cJL fC8 pcC8
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have hJLEq : execXyzzOp cJL (.jal .x0 0xffffffa2#32) 2 fC8 = { fC8 with pc := 0x05b0#32 } := by
    rw [exec_j_eq_sg, pcC8,
      show (0x060e#32 + 0xffffffa2#32 : BitVec 32) &&& ~~~1#32 = 0x05b0#32 by decide]
  rw [hJLEq] at rJL
  have hObsJL : fastOpObs 0x060e#32 (.jal .x0 0xffffffa2#32) fC8 = sgNs 0x060e#32 := rfl
  rw [hObsC2] at rC2; rw [hObsC3] at rC3; rw [hObsJL] at rJL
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
      (by simp only [nFg, List.append_assoc, List.cons_append, List.nil_append]) hSplit.symm
  -- Verify post-state memory invariants (f, g, d, e, frame)
  have hFOut : memSignedVal fC8.mem 964 (sgLimbs (b + 1)) = fk' := by
    have hEqN : memSignedVal fC8.mem 964 nFg = fk' := by
      rw [← hfNewMem]
      have hRd : memReadWords fC8.mem 964 (nFg + 1) = memReadWords fs.mem 973 (nFg + 1) := by
        have h1 : memReadWords fC8.mem 964 (nFg + 1) = memReadWords mpCw 964 (nFg + 1) :=
          memReadWords_congr_sg fun j hj => by
            rw [mC8, show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
              memWriteWords_out (by rw [fsReadWords_length]; omega)
                (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), mJC8']
        have h2 : memReadWords mpCw 964 (nFg + 1) = fsReadWords fJCw 973 (nFg + 1) := by
          rw [show mpCw = _ from mCw,
            show (0x0eec#32 + 36#32 : BitVec 32).toNat / 4 = 964 by decide,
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
          rw [mJCw']; change fDe2'.mem _ = fs.mem _
          exact hprA _ (Or.inr (Or.inl ⟨by rw [BitVec.toNat_ofNat]; omega,
            by rw [BitVec.toNat_ofNat]; omega⟩))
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
      unfold memSignedVal; rw [hRdLo, hElem nFg (Nat.le_refl _)]
    rw [memSignedVal_shrink hAnti (hEqN.symm ▸ hfk'Lo) (hEqN.symm ▸ hfk'Hi), hEqN]
  have hGOut : memSignedVal fC8.mem 955 (sgLimbs (b + 1)) = gk' := by
    have hEqN : memSignedVal fC8.mem 955 nFg = gk' := by
      rw [← hGnewVal]
      exact memSignedVal_congr fun j hj => by
        rw [mC8, show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
          memWriteWords_out (by rw [fsReadWords_length]; omega)
            (Or.inl (by rw [BitVec.toNat_ofNat]; omega)),
          mJC8', show mpCw = _ from mCw,
          show (0x0eec#32 + 36#32 : BitVec 32).toNat / 4 = 964 by decide,
          memWriteWords_out (by rw [fsReadWords_length]; omega)
            (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), mJCw']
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
        rw [mJC8', show mpCw = _ from mCw,
          show (0x0eec#32 + 36#32 : BitVec 32).toNat / 4 = 964 by decide,
          memWriteWords_out (by rw [fsReadWords_length]; omega)
            (Or.inr (by rw [fsReadWords_length, BitVec.toNat_ofNat]; omega)), mJCw']
        change fDe2'.mem _ = fs.mem _
        exact hprA _ (Or.inr (Or.inr (by rw [BitVec.toNat_ofNat]; omega)))
    rw [hRd]; exact hdNewMem
  have hEOut : (xyzzWordsVal (memReadWords fC8.mem 990 8) : Int) % (M : Int) =
      (mat'.r * (e0 : Int)) % (M : Int) := by
    have hRd : memReadWords fC8.mem 990 8 = memReadWords mqDe2 990 8 :=
      memReadWords_congr_sg fun j hj => by
        rw [mC8, show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
          memWriteWords_out (by rw [fsReadWords_length]; omega)
            (Or.inr (by rw [fsReadWords_length, BitVec.toNat_ofNat]; omega)),
          mJC8', show mpCw = _ from mCw,
          show (0x0eec#32 + 36#32 : BitVec 32).toNat / 4 = 964 by decide,
          memWriteWords_out (by rw [fsReadWords_length]; omega)
            (Or.inr (by rw [fsReadWords_length, BitVec.toNat_ofNat]; omega)), mJCw']
    rw [hRd]; exact hEnewVal
  have hC3f : F123Eq fC3 fCw' :=
    ⟨(rfl : fC3.f1 = pf1), (rfl : fC3.f2 = pf2), (rfl : fC3.f3 = pf3)⟩
  refine ⟨{ fC8 with pc := 0x05b0#32 }, hfull, rfl,
    x2_C8.trans (x2_JC8.trans (rfl : fC3.getR .x2 = 0x0eec#32)),
    (congrArg BioFifo.entries (ffC8.1.trans (ffJC8.1.trans (rfl : fC3.f0 = pf0)))).trans
      (hf0Cw.trans (by rw [show 19 - b = 20 - (b + 1) by omega])),
    hFOut, hGOut, hDOut, hEOut,
    f123Eq_trans_sg (fifosEq_f123 ffC8) (f123Eq_trans_sg (fifosEq_f123 ffJC8)
      (f123Eq_trans_sg hC3f hCwf)),
    fun a ha => by
      change fC8.mem a = fs.mem a
      rw [mC8, show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
        memWriteWords_out (by rw [fsReadWords_length]; omega) (by rw [fsReadWords_length]; omega),
        mJC8', show mpCw = _ from mCw,
        show (0x0eec#32 + 36#32 : BitVec 32).toNat / 4 = 964 by decide,
        memWriteWords_out (by rw [fsReadWords_length]; omega) (by rw [fsReadWords_length]; omega),
        mJCw']
      change fDe2'.mem a = fs.mem a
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
    rcases f1 with ⟨pc1_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
      q26, q27, mq1, ⟨qf0e, qf0l⟩, qf1, qf2, qf3⟩
    change pc1_ = 0x0610#32 at pc1; change q2 = 0x0eec#32 at x2_1; change q14 = ra at x14_1
    change qf0e = [] at f0_1; subst pc1_ q2 q14 qf0e
    let f1' : XyzzFastState :=
      ⟨0x0610#32, ⟨q1, 0x0eec#32, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, ra, q15⟩,
        q26, q27, mq1, ⟨[], qf0l⟩, qf1, qf2, qf3⟩
    have rMv := xyzzRun_step1 0x0610 2 (.add .x1 .x0 .x14) cMv f1' rfl
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
    let f2 := execXyzzOp cMv (.add .x1 .x0 .x14) 2 f1'
    have pc2 : f2.pc = 0x0612#32 := by change (0x0610#32 + 2#32) &&& ~~~1#32 = 0x0612#32; decide
    have x1_2 : f2.getR .x1 = ra := BitVec.zero_add ra
    have rRt := xyzzRun_jr_eq (r := .x1) (tgt := ra) (clk := cRt) pc2 x1_2 hret
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hObsMv : fastOpObs 0x0610#32 (.add .x1 .x0 .x14) f1' = sgNs 0x0610#32 := rfl
    rw [hObsMv] at rMv
    have hfull : XyzzRun (sgBatchPcs modN 19) (sgBatchObs modN 19) fs clks { f2 with pc := ra } :=
      xyzzRun_cast ((r1.trans rMv).trans rRt)
        (by simp only [sgBatchPcs, ↓reduceIte, List.append_assoc, List.cons_append,
            List.nil_append])
        (by simp only [sgBatchObs, ↓reduceIte, sgNs, List.append_assoc, List.cons_append,
            List.nil_append])
        (by rw [hSp, hSp2]; simp)
    have h2f : F123Eq f2 f1' :=
      ⟨(rfl : f2.f1 = qf1), (rfl : f2.f2 = qf2), (rfl : f2.f3 = qf3)⟩
    refine ⟨{ f2 with pc := ra }, hfull, by simp, (rfl : f2.getR .x2 = 0x0eec#32),
      by simp; rfl,
      fun _ => ⟨x1_2, x15_1, hFn1, hDn1⟩,
      fun h => by omega, f123Eq_trans_sg h2f f123_1,
      fun a ha => by change mq1 a = fs.mem a; exact hpr1 a (by omega)⟩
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
  have hC := sgRun_certs; have hS := sgSlots
  -- 1. Pre1 + jal zero_w8(982) + Pre2
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, ⟨f0e, f0l⟩, bf1, bf2, bf3⟩
  change pc0 = 0x059c#32 at hpc; change r2 = 0x0eec#32 at hsp; change r1 = ra at hra
  change r10 = (if modN then 1#32 else 0#32) at ha0; change f0e = [] at hf0
  subst pc0 r2 r1 r10 f0e
  let fs0 : XyzzFastState :=
    ⟨0x059c#32, ⟨ra, 0x0eec#32, r3, r4, r5, r6, r7, r8, r9, if modN then 1#32 else 0#32,
      r11, r12, r13, r14, r15⟩, r26, r27, m0, ⟨[], f0l⟩, bf1, bf2, bf3⟩
  have rP1 := xyzzRun_block_anyClks 0x059c sgRunPre1Steps cP1 fs0 rfl
    (by dsimp only [cP1]; rw [List.length_take, hLenAll]; simp [sgRunPre1Steps]; omega)
    rfl hC.2.2.2.1
    ⟨⟨hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1⟩, rfl,
     ⟨hS.2.1.1, hS.2.1.2.1, hS.2.1.2.2.1⟩, ⟨hS.2.2.2.1.1, hS.2.2.2.1.2.1, hS.2.2.2.1.2.2.1⟩,
     trivial, trivial⟩
  let f1 := execXyzzBlock0 sgRunPre1Steps fs0
  have hObsP1 : blockObs0 0x059c sgRunPre1Steps fs0 =
      [ sgSt 0x059c#32 (0x0eec#32 + 244#32), sgNs 0x059e#32
      , sgSt 0x05a0#32 (0x0eec#32 + 32#32), sgSt 0x05a2#32 (0x0eec#32 + 68#32)
      , sgNs 0x05a4#32 ] := rfl
  have m1 : f1.mem = fun a => if a == 972#10 then 0#32 else if a == 963#10 then 0#32 else
      if a == 1016#10 then (if modN then 1#32 else 0#32) else m0 a := by
    have hraw : f1.mem = fun a =>
        if a == (0x0eec#32 + 0x44#32).extractLsb' 2 10 then 0#32 else
        if a == (0x0eec#32 + 0x20#32).extractLsb' 2 10 then 0#32 else
        if a == (0x0eec#32 + 0xf4#32).extractLsb' 2 10 then (if modN then 1#32 else 0#32)
        else m0 a := rfl
    rw [hraw, hS.2.2.2.1.2.2.2, hS.2.1.2.2.2, hS.2.2.2.2.2.2.2.2]
  obtain ⟨f2, rJZ, pc2, x1_2, x2_2, _, _, _, x10_2, _, _, ff2, m2⟩ :=
    jal_x1_sg (fs := f1) (pc := 0x05a6) (tgt := 0x0166#32) (ret := 0x05a8#32) (clk := cJZ)
      (execXyzzBlock0_pc sgRunPre1Steps 0x059c fs0 rfl (by decide) (by decide))
      hC.2.2.2.2.1 (by decide) (by decide)
  obtain ⟨f3, rZ8, pc3, _, x2_3, _, _, _, _, ff3, m3⟩ :=
    xyzz_zero_w8_spec (fs := f2) (dst := 0x0eec#32 + 108#32) (clks := cZ8) pc2
      (x10_2.trans (rfl : f1.getR .x10 =
        0x0eec#32 + 108#32)) x1_2 (by decide) (by decide) (by decide)
      (validRetPc_of_check sgRunRetPcs_ok (by simp))
      (by dsimp only [cZ8]; rw [List.length_take, List.length_drop, hLenAll]; omega)
  have h1f : F123Eq f1 fs0 :=
    ⟨(rfl : f1.f1 = bf1), (rfl : f1.f2 = bf2), (rfl : f1.f3 = bf3)⟩
  have h3f : F123Eq f3 fs0 :=
    f123Eq_trans_sg (fifosEq_f123 ff3) (f123Eq_trans_sg (fifosEq_f123 ff2) h1f)
  have x2_3' : f3.getR .x2 = 0x0eec#32 := x2_3.trans (x2_2.trans (rfl : f1.getR .x2 = _))
  have hf0_3 : f3.f0.entries = [ra] := by rw [ff3.1, ff2.1]; rfl
  rcases f3 with ⟨pc3_, ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩,
    p26, p27, mp3, ⟨pf0e, pf0l⟩, pf1, pf2, pf3⟩
  change pc3_ = 0x05a8#32 at pc3; change p2 = 0x0eec#32 at x2_3'; change pf0e = [ra] at hf0_3
  subst pc3_ p2 pf0e
  let f3' : XyzzFastState :=
    ⟨0x05a8#32, ⟨p1, 0x0eec#32, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩,
      p26, p27, mp3, ⟨[ra], pf0l⟩, pf1, pf2, pf3⟩
  have rP2 := xyzzRun_block_anyClks 0x05a8 sgRunPre2Steps cP2 f3' rfl
    (by dsimp only [cP2]; rw [List.length_take, List.length_drop,
        hLenAll]; simp [sgRunPre2Steps]; omega)
    rfl hC.2.2.2.2.2.1
    ⟨trivial, ⟨hS.2.2.2.2.1.1, hS.2.2.2.2.1.2.1, hS.2.2.2.2.1.2.2.1⟩, trivial, rfl, trivial⟩
  let f4 := execXyzzBlock0 sgRunPre2Steps f3'
  have pc4 : f4.pc = 0x05b0#32 :=
    execXyzzBlock0_pc sgRunPre2Steps 0x05a8 f3' rfl (by decide) (by decide)
  have hObsP2 : blockObs0 0x05a8 sgRunPre2Steps f3' =
      [sgNs 0x05a8#32, sgSt 0x05aa#32 (0x0eec#32 + 204#32), sgNs 0x05ac#32, sgNs 0x05ae#32] := rfl
  have x2_4 : f4.getR .x2 = 0x0eec#32 := rfl
  have f0_4 : f4.f0.entries = [ra, BitVec.ofNat 32 20] := rfl
  have m4 : f4.mem = fun a => if a == 1006#10 then 0xffffffff#32 else mp3 a := by
    have hraw : f4.mem = fun a =>
        if a == (0x0eec#32 + 0xcc#32).extractLsb' 2 10 then 0#32 + 0xffffffff#32 else mp3 a := rfl
    rw [hraw, hS.2.2.2.2.1.2.2.2]; funext a; rw [BitVec.zero_add]
  have f123_4 : F123Eq f4 fs0 :=
    f123Eq_trans_sg ⟨(rfl : f4.f1 = pf1), (rfl : f4.f2 = pf2), (rfl : f4.f3 = pf3)⟩ h3f
  have m3' : mp3 = memWriteWords f2.mem ((0x0eec#32 + 108#32 : BitVec 32).toNat / 4)
      (List.replicate 8 0#32) := m3
  have hf4Out : ∀ a : BitVec 10, (a.toNat < 955 ∨ 1007 ≤ a.toNat) ∧ a ≠ 1016#10 →
      f4.mem a = m0 a := fun a ⟨ha, hne16⟩ => by
    have hne06 : a ≠ 1006#10 := fun h => by subst h; simp at ha
    have hne72 : a ≠ 972#10 := fun h => by subst h; simp at ha
    have hne63 : a ≠ 963#10 := fun h => by subst h; simp at ha
    rw [m4]; simp only [beq_false_of_ne hne06, Bool.false_eq_true, ↓reduceIte]
    rw [m3', show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
      memWriteWords_out (by decide) (by simp; omega), m2, m1]
    simp [beq_false_of_ne hne72, beq_false_of_ne hne63, beq_false_of_ne hne16]
  have hmod4 : f4.mem 1016#10 = if modN then 1#32 else 0#32 := by
    rw [m4]; simp only [show (1016#10 == 1006#10) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [m3', show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
      memWriteWords_out (by decide) (Or.inr (by decide)), m2, m1]; simp
  have hkn4 : fsReadWords f4 683 4 = roConstKNLo4Words := by
    rw [← memReadWords_eq_fsReadWords] at hkn ⊢; rw [← hkn]
    exact memReadWords_congr_sg fun j hj =>
      hf4Out _ ⟨Or.inl (by rw [BitVec.toNat_ofNat]; omega),
        fun h => by have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega⟩
  have hF4 : memSignedVal f4.mem 964 (sgLimbs 0) = (M : Int) := by
    have hs0 : sgLimbs 0 = 8 := by decide
    rw [hs0, memSignedVal_of_zero_top (by
      rw [m4]
      simp only [show (972#10 == 1006#10) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [m3', show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
        memWriteWords_out (by decide) (Or.inl (by decide)), m2, m1]; simp)]
    have hRd : memReadWords f4.mem 964 8 = memReadWords m0 964 8 :=
      memReadWords_congr_sg fun j hj => by
        rw [m4]
        have h1 : BitVec.ofNat 10 (964 + j) ≠ 1006#10 := fun h => by
          have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h2 : BitVec.ofNat 10 (964 + j) ≠ 972#10 := fun h => by
          have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h3 : BitVec.ofNat 10 (964 + j) ≠ 963#10 := fun h => by
          have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h4 : BitVec.ofNat 10 (964 + j) ≠ 1016#10 := fun h => by
          have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        rw [m3', show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
          memWriteWords_out (by decide) (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), m2, m1]
        simp [beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4]
    rw [hRd, hfInit]
  have hG4 : memSignedVal f4.mem 955 (sgLimbs 0) = (g0 : Int) := by
    have hs0 : sgLimbs 0 = 8 := by decide
    rw [hs0, memSignedVal_of_zero_top (by
      rw [m4]
      simp only [show (963#10 == 1006#10) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [m3', show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
        memWriteWords_out (by decide) (Or.inl (by decide)), m2, m1]; simp)]
    have hRd : memReadWords f4.mem 955 8 = memReadWords m0 955 8 :=
      memReadWords_congr_sg fun j hj => by
        rw [m4]
        have h1 : BitVec.ofNat 10 (955 + j) ≠ 1006#10 := fun h => by
          have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h2 : BitVec.ofNat 10 (955 + j) ≠ 972#10 := fun h => by
          have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h3 : BitVec.ofNat 10 (955 + j) ≠ 963#10 := fun h => by
          have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h4 : BitVec.ofNat 10 (955 + j) ≠ 1016#10 := fun h => by
          have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        rw [m3', show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
          memWriteWords_out (by decide) (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), m2, m1]
        simp [beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4]
    rw [hRd, hgInit]
  have hD4 : (xyzzWordsVal (memReadWords f4.mem 982 8) : Int) % (M : Int) =
      (DivstepMat.id.v * (e0 : Int)) % (M : Int) := by
    have hRd : memReadWords f4.mem 982 8 = List.replicate 8 0#32 := by
      have h1 : memReadWords f4.mem 982 8 = memReadWords mp3 982 8 :=
        memReadWords_congr_sg fun j hj => by
          rw [m4]
          have hne : BitVec.ofNat 10 (982 + j) ≠ 1006#10 := fun h => by
            have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
          simp [beq_false_of_ne hne]
      rw [h1, m3', show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide]
      exact (memReadWords_eq_fsReadWords
        { f2 with mem := memWriteWords f2.mem 982 (List.replicate 8 0#32) } 982 8).trans
        (fsReadWords_memWriteWords_same f2 982 (List.replicate 8 0#32) (by decide))
    rw [hRd]; simp [DivstepMat.id, xyzzWordsVal]
  have hE4 : (xyzzWordsVal (memReadWords f4.mem 990 8) : Int) % (M : Int) =
      (DivstepMat.id.r * (e0 : Int)) % (M : Int) := by
    have hRd : memReadWords f4.mem 990 8 = memReadWords m0 990 8 :=
      memReadWords_congr_sg fun j hj => by
        rw [m4]
        have h1 : BitVec.ofNat 10 (990 + j) ≠ 1006#10 := fun h => by
          have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h2 : BitVec.ofNat 10 (990 + j) ≠ 972#10 := fun h => by
          have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h3 : BitVec.ofNat 10 (990 + j) ≠ 963#10 := fun h => by
          have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        have h4 : BitVec.ofNat 10 (990 + j) ≠ 1016#10 := fun h => by
          have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        rw [m3', show (0x0eec#32 + 108#32 : BitVec 32).toNat / 4 = 982 by decide,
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
  have hfull : XyzzRun (sgRunPcs modN) (sgRunObs modN) fs0 clks fEnd :=
    xyzzRun_cast (((((rP1.trans rJZ).trans rZ8).trans rP2).trans r19).trans rLast)
      (by simp only [sgRunPcs, show (20 : Nat) = 19 + 1 from rfl, List.range_succ,
            List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.append_assoc])
      (by rw [hObsP1, hObsP2]
          simp only [sgRunObs, show (20 : Nat) = 19 + 1 from rfl, List.range_succ,
            List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            sgNs, sgSt, List.append_assoc, List.cons_append, List.nil_append])
      (by rw [hSplit, hSpBat]; simp [List.append_assoc])
  exact ⟨fEnd, hfull, pcEnd, x1End, x2End, f0End, hSign, hD600Mod,
    f123Eq_trans_sg f123End (f123Eq_trans_sg f123_19 f123_4),
    fun a ha => by rw [hprEnd a ha.1, hpr19 a ha.1]; exact hf4Out a ha⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
