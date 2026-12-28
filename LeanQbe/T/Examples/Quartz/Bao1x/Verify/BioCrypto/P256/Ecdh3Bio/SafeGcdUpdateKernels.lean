/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.SafeGcdKernels

/-!
# Core-0 `sg_update_fg` & Core-2 `sg_update_de_p` Specs (`P256.Ecdh3Bio.SafeGcdUpdateKernels`)

Completes the SafeGCD machine-code kernel suite for `p256_ecdh_3core_c{0,2}`:
1. **`sgUpdateFgC0_spec` (`c0@0x770..0x80c`, 156 B):** arbitrary-length `(n+1)`-limb signed
   update `out = (s0*f + s1*g) / 2^30` (`n = 8` for batches 1..19, `n = 2` for batch 20),
   with `BLEP-001`-clean split shift `srli 16; srli 14`.
2. **`sgUpdateDePC2_spec` (`c2@0x98c..0xa34`, 168 B):** 8-limb signed linear combination +
   2-pass index-branched constant-time fold mod `p256` matching `P256SafeGcdMath.sgUpdateDeP_spec`.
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

/-! ## 1. Signed Top-Limb & Fold Arithmetic Helpers -/

private theorem cond_one_zero_toInt (b : Bool) :
    (cond b 1#32 0#32).toInt = ((cond b 1#32 0#32).toNat : Int) := by
  cases b <;> decide

theorem s32_signed_last_step (u v c x y : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hc : -2 ^ 30 - 2 ≤ c.toInt ∧ c.toInt ≤ 2 ^ 30 + 2) :
    let lo1 := u * x; let hi1 := rvMulh u x
    let lo2 := v * y; let hi2 := rvMulh v y
    let s1 := lo1 + lo2; let k1 := cond (s1.ult lo2) 1#32 0#32
    let s2 := s1 + c; let k2 := cond (s2.ult c) 1#32 0#32
    let c' := c.sshiftRight 31 + (hi1 + hi2) + k1 + k2
    ((s2.toNat : Int) + 2 ^ 32 * c'.toInt =
      u.toInt * x.toInt + v.toInt * y.toInt + c.toInt) ∧
    (-2 ^ 29 - 3 ≤ c'.toInt ∧ c'.toInt ≤ 2 ^ 29 + 3) := by
  dsimp only
  have hx : -2 ^ 31 ≤ x.toInt ∧ x.toInt < 2 ^ 31 := by
    rw [BitVec.toInt_eq_toNat_cond]; have := x.isLt; split <;> omega
  have hy : -2 ^ 31 ≤ y.toInt ∧ y.toInt < 2 ^ 31 := by
    rw [BitVec.toInt_eq_toNat_cond]; have := y.isLt; split <;> omega
  have hmulBound : ∀ a b : Int, -2 ^ 31 ≤ b ∧ b < 2 ^ 31 →
      -(a.natAbs : Int) * (2 ^ 31 : Int) ≤ a * b ∧
      a * b ≤ (a.natAbs : Int) * (2 ^ 31 : Int) := by
    intro a b ⟨hblo, hbhi⟩
    by_cases ha : 0 ≤ a
    · have habs : (a.natAbs : Int) = a := Int.natAbs_of_nonneg ha
      rw [habs]
      have h1 := Int.mul_le_mul_of_nonneg_left hblo ha
      have h2 := Int.mul_le_mul_of_nonneg_left (show b ≤ 2 ^ 31 by omega) ha
      have hneg : a * (-2 ^ 31 : Int) = -(a * (2 ^ 31 : Int)) := by rw [Int.mul_neg]
      omega
    · have habs : (a.natAbs : Int) = -a := by omega
      rw [habs]
      have h1 := Int.mul_le_mul_of_nonpos_left (by omega : a ≤ 0) (show b ≤ 2 ^ 31 by omega)
      have h2 := Int.mul_le_mul_of_nonpos_left (by omega : a ≤ 0) hblo
      have hneg1 : (-a) * (2 ^ 31 : Int) = -(a * (2 ^ 31 : Int)) := by rw [Int.neg_mul]
      have hneg2 : a * (-2 ^ 31 : Int) = -(a * (2 ^ 31 : Int)) := by rw [Int.mul_neg]
      omega
  have huB := hmulBound u.toInt x.toInt hx
  have hvB := hmulBound v.toInt y.toInt hy
  have hmulB1 : -(2 ^ 30 * (2 ^ 31 : Int)) ≤ u.toInt * x.toInt ∧
      u.toInt * x.toInt ≤ 2 ^ 30 * (2 ^ 31 : Int) := by
    have h1 : (u.toInt.natAbs : Int) * (2 ^ 31 : Int) ≤ 2 ^ 30 * (2 ^ 31 : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
    omega
  have hmulB2 : -(2 ^ 30 * (2 ^ 31 : Int)) ≤ v.toInt * y.toInt ∧
      v.toInt * y.toInt ≤ 2 ^ 30 * (2 ^ 31 : Int) := by
    have h1 : (v.toInt.natAbs : Int) * (2 ^ 31 : Int) ≤ 2 ^ 30 * (2 ^ 31 : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
    omega
  have hsumB : -(2 ^ 30 * (2 ^ 31 : Int)) ≤ u.toInt * x.toInt + v.toInt * y.toInt ∧
      u.toInt * x.toInt + v.toInt * y.toInt ≤ 2 ^ 30 * (2 ^ 31 : Int) := by
    have h2 : ((u.toInt.natAbs : Int) + (v.toInt.natAbs : Int)) * (2 ^ 31 : Int) ≤
        2 ^ 30 * (2 ^ 31 : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
    rw [Int.add_mul] at h2
    omega
  have hm1 := s32_mulh_exact u x (by omega)
  have hm2 := s32_mulh_exact v y (by omega)
  obtain ⟨ha1, hk1⟩ := u32_add_cond_spec (u * x) (v * y)
  obtain ⟨ha2, hk2⟩ := u32_add_cond_spec (u * x + v * y) c
  have hsr := s32_sshiftRight31_toInt c
  have hcRel : (c.toNat : Int) + 2 ^ 32 * (c.sshiftRight 31).toInt = c.toInt := by
    rw [hsr, BitVec.toInt_eq_toNat_cond]; have := c.isLt; split <;> omega
  have hk1I := cond_one_zero_toInt ((u * x + v * y).ult (v * y))
  have hk2I := cond_one_zero_toInt ((u * x + v * y + c).ult c)
  generalize u * x = lo1 at hm1 ha1 ha2 hk1 hk2 hk1I hk2I ⊢
  generalize v * y = lo2 at hm2 ha1 ha2 hk1 hk2 hk1I hk2I ⊢
  generalize rvMulh u x = hi1 at hm1 ⊢
  generalize rvMulh v y = hi2 at hm2 ⊢
  generalize lo1 + lo2 = s1 at ha1 ha2 hk1 hk2 hk1I hk2I ⊢
  generalize s1 + c = s2 at ha2 hk2 hk2I ⊢
  generalize cond (s1.ult lo2) 1#32 0#32 = k1 at ha1 hk1 hk1I ⊢
  generalize cond (s2.ult c) 1#32 0#32 = k2 at ha2 hk2 hk2I ⊢
  generalize c.sshiftRight 31 = sc at hsr hcRel ⊢
  generalize u.toInt * x.toInt = p1 at hmulB1 hsumB hm1 ⊢
  generalize v.toInt * y.toInt = p2 at hmulB2 hsumB hm2 ⊢
  clear huB hvB hmulBound hx hy huv
  have hlo1 := lo1.isLt; have hlo2 := lo2.isLt; have hs2Lt := s2.isLt
  have h1b : -2 ^ 29 - 1 ≤ hi1.toInt ∧ hi1.toInt ≤ 2 ^ 29 := by omega
  have h2b : -2 ^ 29 - 1 ≤ hi2.toInt ∧ hi2.toInt ≤ 2 ^ 29 := by omega
  have hsumHi : -2 ^ 29 - 2 ≤ hi1.toInt + hi2.toInt ∧ hi1.toInt + hi2.toInt ≤ 2 ^ 29 := by omega
  have hhi12 := s32_add_toInt_exact hi1 hi2 (by omega) (by omega)
  have hstep1 := s32_add_toInt_exact sc (hi1 + hi2) (by rw [hhi12]; omega) (by rw [hhi12]; omega)
  have hstep2 := s32_add_toInt_exact (sc + (hi1 + hi2)) k1
    (by rw [hstep1, hhi12, hk1I]; omega) (by rw [hstep1, hhi12, hk1I]; omega)
  have hstep3 := s32_add_toInt_exact (sc + (hi1 + hi2) + k1) k2
    (by rw [hstep2, hstep1, hhi12, hk1I, hk2I]; omega)
    (by rw [hstep2, hstep1, hhi12, hk1I, hk2I]; omega)
  have hEq : (s2.toNat : Int) + 2 ^ 32 * (sc + (hi1 + hi2) + k1 + k2).toInt =
      p1 + p2 + c.toInt := by
    rw [hstep3, hstep2, hstep1, hhi12, hk1I, hk2I]; omega
  exact ⟨hEq, by omega, by omega⟩

/-- Signed top-word recombination `(prev >>> 16 >>> 14) ||| (top <<< 2)` when `top.toInt ∈ [-2^29,
2^29)`. -/
theorem s32_srli16_14_or_slli2_toInt (prev top : BitVec 32)
    (htop : -2 ^ 29 ≤ top.toInt ∧ top.toInt < 2 ^ 29) :
    (((prev.ushiftRight 16).ushiftRight 14) ||| (top <<< 2)).toInt =
      ((prev.toNat / 2 ^ 30 : Nat) : Int) + 4 * top.toInt := by
  have hu := u32_srli16_14_or_slli2 prev top
  have hp := prev.isLt; have ht := top.isLt
  rw [BitVec.toInt_eq_toNat_cond, hu]
  rw [BitVec.toInt_eq_toNat_cond] at htop ⊢
  split at htop <;> split <;> omega

/-- Signed carry addition helper for `sg_update_de_p` fold loop:
`a' = a + t1`, `t1' = srai(t1, 31) + (a' < t1)` gives `a' + 2^32 * t1' = a + t1.toInt`. -/
theorem s32_fold_add_carry (a c : BitVec 32) (hc : -2 ^ 30 - 4 ≤ c.toInt ∧ c.toInt ≤ 2 ^ 30 + 4) :
    let a' := a + c
    let c' := c.sshiftRight 31 + cond (a'.ult c) 1#32 0#32
    ((a'.toNat : Int) + 2 ^ 32 * c'.toInt = (a.toNat : Int) + c.toInt) ∧
    (-1 ≤ c'.toInt ∧ c'.toInt ≤ 1) := by
  dsimp only
  obtain ⟨ha, hk⟩ := u32_add_cond_spec a c
  have hsr := s32_sshiftRight31_toInt c
  have hcRel : (c.toNat : Int) + 2 ^ 32 * (c.sshiftRight 31).toInt = c.toInt := by
    rw [hsr, BitVec.toInt_eq_toNat_cond]; have := c.isLt; split <;> omega
  have hkI := cond_one_zero_toInt ((a + c).ult c)
  have hadd := s32_add_toInt_exact (c.sshiftRight 31) (cond ((a + c).ult c) 1#32 0#32)
    (by omega) (by omega)
  rw [hadd, hkI]; omega

/-- Signed addition of `q` (`t0` or `-t0`) with sign-extension `sq = q >>> 31` into `(a, c)`. -/
theorem s32_fold_add_q (a c q : BitVec 32)
    (hc : -1 ≤ c.toInt ∧ c.toInt ≤ 1)
    (hq : -2 ^ 30 - 4 ≤ q.toInt ∧ q.toInt ≤ 2 ^ 30 + 4) :
    let a' := a + q
    let c' := c + q.sshiftRight 31 + cond (a'.ult q) 1#32 0#32
    ((a'.toNat : Int) + 2 ^ 32 * c'.toInt = (a.toNat : Int) + 2 ^ 32 * c.toInt + q.toInt) ∧
    (-2 ≤ c'.toInt ∧ c'.toInt ≤ 2) := by
  dsimp only
  obtain ⟨ha, hk⟩ := u32_add_cond_spec a q
  have hsr := s32_sshiftRight31_toInt q
  have hqRel : (q.toNat : Int) + 2 ^ 32 * (q.sshiftRight 31).toInt = q.toInt := by
    rw [hsr, BitVec.toInt_eq_toNat_cond]; have := q.isLt; split <;> omega
  have hkI := cond_one_zero_toInt ((a + q).ult q)
  have h1 := s32_add_toInt_exact c (q.sshiftRight 31) (by omega) (by omega)
  have h2 := s32_add_toInt_exact (c + q.sshiftRight 31) (cond ((a + q).ult q) 1#32 0#32)
    (by omega) (by omega)
  rw [h2, h1, hkI]; omega

/-! ## 2. Core-0 `sg_update_fg` (`c0@0x770..0x80c`, 156 B) -/

noncomputable def sgUpdateFgIterLeak (base outPtr fPtr gPtr : BitVec 32) (isLast : Bool) :
    LeakTrace 32 :=
  [LeakEvent.fetch (base + 0x28#32) 2, .load fPtr .W32,
   .fetch (base + 0x2a#32) 2, .load gPtr .W32,
   .fetch (base + 0x2c#32) 4, .fetch (base + 0x30#32) 4, .branch isLast] ++
  (if isLast then
    [LeakEvent.fetch (base + 0x8c#32) 4, .fetch (base + 0x90#32) 4,
     .fetch (base + 0x94#32) 4, .fetch (base + 0x98#32) 2, .jump]
  else
    [LeakEvent.fetch (base + 0x34#32) 4, .fetch (base + 0x38#32) 4,
     .fetch (base + 0x3c#32) 4]) ++
  [LeakEvent.fetch (base + 0x40#32) 2, .fetch (base + 0x42#32) 2, .fetch (base + 0x44#32) 4,
   .fetch (base + 0x48#32) 2, .fetch (base + 0x4a#32) 2, .fetch (base + 0x4c#32) 4,
   .fetch (base + 0x50#32) 4, .fetch (base + 0x54#32) 2, .fetch (base + 0x56#32) 2,
   .fetch (base + 0x58#32) 2, .fetch (base + 0x5a#32) 2, .fetch (base + 0x5c#32) 4,
   .fetch (base + 0x60#32) 4, .fetch (base + 0x64#32) 4, .fetch (base + 0x68#32) 4,
   .fetch (base + 0x6c#32) 4, .store outPtr .W32,
   .fetch (base + 0x70#32) 2, .fetch (base + 0x72#32) 2, .fetch (base + 0x74#32) 4,
   .fetch (base + 0x78#32) 4, .branch (!isLast)]

noncomputable def sgUpdateFgLoopLeak (base : BitVec 32) :
    BitVec 32 → BitVec 32 → BitVec 32 → Nat → LeakTrace 32
  | _, _, _, 0 => []
  | oP, fP, gP, 1 => sgUpdateFgIterLeak base oP fP gP true
  | oP, fP, gP, n + 2 =>
    sgUpdateFgIterLeak base oP fP gP false ++
    sgUpdateFgLoopLeak base (oP + 4#32) (fP + 4#32) (gP + 4#32) (n + 1)

noncomputable def sgUpdateFgC0Leak (base outPtr fPtr gPtr retAddr : BitVec 32) (n : Nat) :
    LeakTrace 32 :=
  [LeakEvent.fetch base 2, .load fPtr .W32,
   .fetch (base + 2#32) 2, .load gPtr .W32,
   .fetch (base + 4#32) 4, .fetch (base + 8#32) 4, .fetch (base + 12#32) 4,
   .fetch (base + 16#32) 4, .fetch (base + 20#32) 2, .fetch (base + 22#32) 2,
   .fetch (base + 24#32) 4, .fetch (base + 28#32) 2, .fetch (base + 30#32) 2,
   .fetch (base + 32#32) 4, .fetch (base + 36#32) 4] ++
  sgUpdateFgLoopLeak base outPtr (fPtr + 4#32) (gPtr + 4#32) n ++
  [LeakEvent.fetch (base + 0x7c#32) 4, .fetch (base + 0x80#32) 2,
   .fetch (base + 0x82#32) 2, .fetch (base + 0x84#32) 4,
   .fetch (base + 0x88#32) 2, .store (outPtr + BitVec.ofNat 32 (4 * n)) .W32,
   .fetch (base + 0x8a#32) 2, .jalr (retAddr &&& ~~~1#32)]

private theorem fg_loop_ind_alg (W E P T t2x t2x_q t2x_r t2d t2d_r c0 c1 u v f0 g0 F G : Int)
    (ht2x : t2x = 2 ^ 30 * t2x_q + t2x_r)
    (hW : W = t2x_q + 4 * t2d_r)
    (h1 : t2d + 2 ^ 32 * c1 = u * f0 + v * g0 + c0)
    (h2 : 2 ^ 30 * (E + P * T) + t2d_r = t2d + 2 ^ 32 * c1 + 2 ^ 32 * (u * F + v * G)) :
    2 ^ 30 * (W + 2 ^ 32 * E + 2 ^ 32 * P * T) + t2x_r =
      t2x + 2 ^ 32 * c0 + 2 ^ 32 * (u * (f0 + 2 ^ 32 * F) + v * (g0 + 2 ^ 32 * G)) := by
  have hm1 : u * (f0 + 2 ^ 32 * F) = u * f0 + 2 ^ 32 * (u * F) := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm u (2 ^ 32), Int.mul_assoc]
  have hm2 : v * (g0 + 2 ^ 32 * G) = v * g0 + 2 ^ 32 * (v * G) := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm v (2 ^ 32), Int.mul_assoc]
  have hm3 : 2 ^ 32 * P * T = 2 ^ 32 * (P * T) := Int.mul_assoc _ _ _
  rw [hm1, hm2, hm3]; omega

private theorem fg_sfull_alg (t2 c0 u v f0 g0 F G : Int)
    (h0 : t2 + 2 ^ 32 * c0 = u * f0 + v * g0) :
    t2 + 2 ^ 32 * c0 + 2 ^ 32 * (u * F + v * G) =
      u * (f0 + 2 ^ 32 * F) + v * (g0 + 2 ^ 32 * G) := by
  have hm1 : u * (f0 + 2 ^ 32 * F) = u * f0 + 2 ^ 32 * (u * F) := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm u (2 ^ 32), Int.mul_assoc]
  have hm2 : v * (g0 + 2 ^ 32 * G) = v * g0 + 2 ^ 32 * (v * G) := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm v (2 ^ 32), Int.mul_assoc]
  rw [hm1, hm2]; omega

private theorem fg_evalSigned_cons_alg (a E P w : Int) :
    a + 2 ^ 32 * (E + P * w) = a + 2 ^ 32 * E + 2 ^ 32 * P * w := by
  rw [Int.mul_add, ← Int.mul_assoc, Int.add_assoc]

private theorem evalSignedWords32_cons_nonempty (w : BitVec 32) (ws : List (BitVec 32))
    (hne : ws ≠ []) :
    evalSignedWords32 (w :: ws) = (w.toNat : Int) + 2 ^ 32 * evalSignedWords32 ws := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

private theorem evalAluOps_append_fg (rf : RegFile 32) (xs ys : List (Nat × Operation)) :
    evalAluOps rf (xs ++ ys) = evalAluOps (evalAluOps rf xs) ys := by
  induction xs generalizing rf with
  | nil => rfl
  | cons _ _ ih => exact ih _

private def fgJoin1A : List (Nat × Operation) :=
  [(2, .ADD .a5 .a5 .a3), (2, .ADDI .a1 .a1 (.int64 4)), (4, .SLTU .a3 .a5 .a3),
   (2, .ADD .a5 .a5 .t0), (2, .ADDI .a2 .a2 (.int64 4))]

private def fgJoin1B : List (Nat × Operation) :=
  [(4, .SLTU .a4 .a5 .t0), (4, .SRAI .t0 .t0 31), (2, .ADD .gp .gp .tp),
   (2, .ADD .t0 .t0 .gp), (2, .ADD .t0 .t0 .a3)]

private def fgJoin1C : List (Nat × Operation) :=
  [(2, .ADD .t0 .t0 .a4), (4, .SRLI .t2 .t2 16), (4, .SRLI .t2 .t2 14),
   (4, .SLLI .a3 .a5 2), (4, .OR .t2 .t2 .a3)]

private def fgJoin1Ops : List (Nat × Operation) := fgJoin1A ++ fgJoin1B ++ fgJoin1C

private theorem eval_fgJoin1A (rf : RegFile 32) :
    let rf' := evalAluOps rf fgJoin1A
    let s1 := rf.get .a5 + rf.get .a3
    rf'.get .a5 = s1 + rf.get .t0 ∧ rf'.get .a3 = cond (s1.ult (rf.get .a3)) 1#32 0#32 ∧
    rf'.get .a1 = rf.get .a1 + 4#32 ∧ rf'.get .a2 = rf.get .a2 + 4#32 ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .gp = rf.get .gp ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧ rf'.get .t0 = rf.get .t0 ∧
    rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [fgJoin1A, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_fgJoin1B (rf : RegFile 32) :
    let rf' := evalAluOps rf fgJoin1B
    rf'.get .a4 = cond ((rf.get .a5).ult (rf.get .t0)) 1#32 0#32 ∧
    rf'.get .t0 = (rf.get .t0).sshiftRight 31 + (rf.get .gp + rf.get .tp) + rf.get .a3 ∧
    rf'.get .a5 = rf.get .a5 ∧ rf'.get .a0 = rf.get .a0 ∧
    rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [fgJoin1B, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_fgJoin1C (rf : RegFile 32) :
    let rf' := evalAluOps rf fgJoin1C
    rf'.get .a5 = rf.get .a5 ∧ rf'.get .t0 = rf.get .t0 + rf.get .a4 ∧
    rf'.get .t2 = (((rf.get .t2).ushiftRight 16).ushiftRight 14) ||| (rf.get .a5 <<< 2) ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [fgJoin1C, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_fgJoin1Ops (rf : RegFile 32) :
    let rf' := evalAluOps rf fgJoin1Ops
    let s1 := rf.get .a5 + rf.get .a3
    let s2 := s1 + rf.get .t0
    let c' := (rf.get .t0).sshiftRight 31 + (rf.get .gp + rf.get .tp) +
      cond (s1.ult (rf.get .a3)) 1#32 0#32 + cond (s2.ult (rf.get .t0)) 1#32 0#32
    let wOut := (((rf.get .t2).ushiftRight 16).ushiftRight 14) ||| (s2 <<< 2)
    rf'.get .a5 = s2 ∧ rf'.get .t0 = c' ∧ rf'.get .t2 = wOut ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 + 4#32 ∧ rf'.get .a2 = rf.get .a2 + 4#32 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  dsimp only [fgJoin1Ops]
  rw [evalAluOps_append_fg, evalAluOps_append_fg]
  have hA := eval_fgJoin1A rf
  generalize evalAluOps rf fgJoin1A = r1 at hA ⊢
  have hB := eval_fgJoin1B r1
  generalize evalAluOps r1 fgJoin1B = r2 at hB ⊢
  have hC := eval_fgJoin1C r2
  generalize evalAluOps r2 fgJoin1C = r3 at hC ⊢
  dsimp only at hA hB hC ⊢
  rw [hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2,
    hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2,
    hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1,
    hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.1,
    hA.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.1,
    hA.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.2]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def fgProA : List (Nat × Operation) :=
  [(4, .MUL .t2 .s0 .a3), (4, .MULHSU .gp .s0 .a3), (4, .MUL .a3 .s1 .a4),
   (4, .MULHSU .tp .s1 .a4), (2, .ADD .t2 .t2 .a3), (2, .ADDI .a1 .a1 (.int64 4))]

private def fgProB : List (Nat × Operation) :=
  [(4, .SLTU .a3 .t2 .a3), (2, .ADDI .a2 .a2 (.int64 4)), (2, .ADDI .t1 .t1 (.int64 (-1))),
   (4, .ADD .t0 .gp .tp), (4, .ADD .t0 .t0 .a3)]

private def fgProOps : List (Nat × Operation) := fgProA ++ fgProB

private theorem eval_fgProA (rf : RegFile 32) :
    let rf' := evalAluOps rf fgProA
    rf'.get .t2 = rf.get .s0 * rf.get .a3 + rf.get .s1 * rf.get .a4 ∧
    rf'.get .a3 = rf.get .s1 * rf.get .a4 ∧
    rf'.get .gp = rvMulhsu (rf.get .s0) (rf.get .a3) ∧
    rf'.get .tp = rvMulhsu (rf.get .s1) (rf.get .a4) ∧
    rf'.get .a1 = rf.get .a1 + 4#32 ∧ rf'.get .a0 = rf.get .a0 ∧
    rf'.get .a2 = rf.get .a2 ∧ rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .t1 = rf.get .t1 ∧ rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [fgProA, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_fgProB (rf : RegFile 32) :
    let rf' := evalAluOps rf fgProB
    rf'.get .t2 = rf.get .t2 ∧
    rf'.get .t0 = rf.get .gp + rf.get .tp + cond ((rf.get .t2).ult (rf.get .a3)) 1#32 0#32 ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 + 4#32 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .t1 = rf.get .t1 + (-1 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [fgProB, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_fgProOps (rf : RegFile 32) :
    let rf' := evalAluOps rf fgProOps
    let s1 := rf.get .s0 * rf.get .a3 + rf.get .s1 * rf.get .a4
    rf'.get .t2 = s1 ∧
    rf'.get .t0 = rvMulhsu (rf.get .s0) (rf.get .a3) + rvMulhsu (rf.get .s1) (rf.get .a4) +
      cond (s1.ult (rf.get .s1 * rf.get .a4)) 1#32 0#32 ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 + 4#32 ∧ rf'.get .a2 = rf.get .a2 + 4#32 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .t1 = rf.get .t1 + (-1 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  dsimp only [fgProOps]
  rw [evalAluOps_append_fg]
  have hA := eval_fgProA rf
  generalize evalAluOps rf fgProA = r1 at hA ⊢
  have hB := eval_fgProB r1
  generalize evalAluOps r1 fgProB = r2 at hB ⊢
  dsimp only at hA hB ⊢
  rw [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2,
    hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1,
    hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1,
    hA.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def fgMulA5Ops : List (Nat × Operation) := [(4, .MUL .a5 .s0 .a3)]

private def fgJoin2Ops : List (Nat × Operation) :=
  [(2, .ADD .t2 .x0 .a5), (2, .ADDI .a0 .a0 (.int64 4)), (4, .ADDI .t1 .t1 (.int64 (-1)))]

private def fgLastOps : List (Nat × Operation) :=
  [(4, .MULH .gp .s0 .a3), (4, .MUL .a3 .s1 .a4), (4, .MULH .tp .s1 .a4)]

private def fgMidOps : List (Nat × Operation) :=
  [(4, .MULHSU .gp .s0 .a3), (4, .MUL .a3 .s1 .a4), (4, .MULHSU .tp .s1 .a4)]

private def fgEpOps : List (Nat × Operation) :=
  [(4, .SRLI .a5 .t2 16), (2, .SRLI .a5 .a5 14), (2, .SLLI .t0 .t0 2), (4, .OR .a5 .a5 .t0)]

private theorem eval_fgMulA5 (rf : RegFile 32) :
    let rf' := evalAluOps rf fgMulA5Ops
    rf'.get .a3 = rf.get .a3 ∧ rf'.get .a4 = rf.get .a4 ∧
    rf'.get .a5 = rf.get .s0 * rf.get .a3 ∧ rf'.get .a0 = rf.get .a0 ∧
    rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .t2 = rf.get .t2 ∧ rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [fgMulA5Ops, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_fgJoin2 (rf : RegFile 32) :
    let rf' := evalAluOps rf fgJoin2Ops
    rf'.get .t2 = rf.get .a5 ∧ rf'.get .t0 = rf.get .t0 ∧
    rf'.get .a0 = rf.get .a0 + 4#32 ∧ rf'.get .a1 = rf.get .a1 ∧
    rf'.get .a2 = rf.get .a2 ∧ rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .t1 = rf.get .t1 + (-1 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [fgJoin2Ops, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨BitVec.zero_add _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_fgLastOps (rf : RegFile 32) :
    let rf' := evalAluOps rf fgLastOps
    rf'.get .a5 = rf.get .a5 ∧ rf'.get .a3 = rf.get .s1 * rf.get .a4 ∧
    rf'.get .gp = rvMulh (rf.get .s0) (rf.get .a3) ∧
    rf'.get .tp = rvMulh (rf.get .s1) (rf.get .a4) ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧ rf'.get .t0 = rf.get .t0 ∧
    rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [fgLastOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_fgMidOps (rf : RegFile 32) :
    let rf' := evalAluOps rf fgMidOps
    rf'.get .a5 = rf.get .a5 ∧ rf'.get .a3 = rf.get .s1 * rf.get .a4 ∧
    rf'.get .gp = rvMulhsu (rf.get .s0) (rf.get .a3) ∧
    rf'.get .tp = rvMulhsu (rf.get .s1) (rf.get .a4) ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧ rf'.get .t0 = rf.get .t0 ∧
    rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [fgMidOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_fgEpOps (rf : RegFile 32) :
    let rf' := evalAluOps rf fgEpOps
    rf'.get .a5 = (((rf.get .t2).ushiftRight 16).ushiftRight 14) ||| (rf.get .t0 <<< 2) ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [fgEpOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem fg_dec_join1 : decodeAluBlock sgUpdateFgC0Subr 0x40 fgJoin1Ops.length =
  some fgJoin1Ops :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem fg_dec_pro : decodeAluBlock sgUpdateFgC0Subr 4 fgProOps.length = some fgProOps :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem fg_dec_lw0 : decodeAt sgUpdateFgC0Subr 0 = some (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem fg_dec_lw2 : decodeAt sgUpdateFgC0Subr 2 = some (2, ⟨.LW .a4 ⟨.a2, .int64 0⟩⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem fg_dec_lw28 : decodeAt sgUpdateFgC0Subr 0x28 = some (2, ⟨.LW .a3 ⟨.a1,
  .int64 0⟩⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem fg_dec_lw2a : decodeAt sgUpdateFgC0Subr 0x2a = some (2, ⟨.LW .a4 ⟨.a2,
  .int64 0⟩⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem fg_dec_mul2c : decodeAluBlock sgUpdateFgC0Subr 0x2c fgMulA5Ops.length =
  some fgMulA5Ops :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem fg_dec_beq30 :
    decodeAt sgUpdateFgC0Subr 0x30 = some (4, ⟨.BEQ .t1 .x0 (.int64 92)⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem fg_dec_mid34 : decodeAluBlock sgUpdateFgC0Subr 0x34 fgMidOps.length =
  some fgMidOps :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem fg_dec_sw6c : decodeAt sgUpdateFgC0Subr 0x6c = some (4, ⟨.SW .t2 ⟨.a0,
  .int64 0⟩⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem fg_dec_join2 : decodeAluBlock sgUpdateFgC0Subr 0x70 fgJoin2Ops.length =
  some fgJoin2Ops :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem fg_dec_bge78 :
    decodeAt sgUpdateFgC0Subr 0x78 = some (4, ⟨.BGE .t1 .x0 (.int64 (-80))⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem fg_dec_ep7c : decodeAluBlock sgUpdateFgC0Subr 0x7c fgEpOps.length = some fgEpOps :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem fg_dec_sw88 : decodeAt sgUpdateFgC0Subr 0x88 = some (2, ⟨.SW .a5 ⟨.a0,
  .int64 0⟩⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem fg_dec_ret8a : decodeAt sgUpdateFgC0Subr 0x8a = some (2,
  ⟨.JALR .x0 .ra (.int64 0)⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem fg_dec_last8c : decodeAluBlock sgUpdateFgC0Subr 0x8c fgLastOps.length =
  some fgLastOps :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem fg_dec_jal98 : decodeAt sgUpdateFgC0Subr 0x98 = some (2,
  ⟨.JAL .x0 (.int64 (-88))⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem fgJoin_leak_eq (subrBase oP fP gP : BitVec 32) (isLast : Bool) (tr : LeakTrace 32) :
    tr ++
      [LeakEvent.fetch (subrBase + 0x28#32) 2, .load fP .W32,
       .fetch (subrBase + 0x2a#32) 2, .load gP .W32,
       .fetch (subrBase + 0x2c#32) 4, .fetch (subrBase + 0x30#32) 4, .branch isLast] ++
      (if isLast then
        [LeakEvent.fetch (subrBase + 0x8c#32) 4, .fetch (subrBase + 0x90#32) 4,
         .fetch (subrBase + 0x94#32) 4, .fetch (subrBase + 0x98#32) 2, .jump]
      else
        [LeakEvent.fetch (subrBase + 0x34#32) 4, .fetch (subrBase + 0x38#32) 4,
         .fetch (subrBase + 0x3c#32) 4]) ++
      aluBlockLeak subrBase 0x40 fgJoin1Ops ++
      [LeakEvent.fetch (subrBase + 0x6c#32) 4,
       .store (oP + (0 : Int64).toBitVec.setWidth 32) .W32] ++
      aluBlockLeak subrBase 0x70 fgJoin2Ops ++
      [LeakEvent.fetch (subrBase + 0x78#32) 4, .branch (!isLast)] =
    tr ++ sgUpdateFgIterLeak subrBase oP fP gP isLast := by
  have hz0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  have h1 : aluBlockLeak subrBase 0x40 fgJoin1Ops =
      [LeakEvent.fetch (subrBase + 0x40#32) 2, .fetch (subrBase + 0x42#32) 2,
       .fetch (subrBase + 0x44#32) 4, .fetch (subrBase + 0x48#32) 2,
       .fetch (subrBase + 0x4a#32) 2, .fetch (subrBase + 0x4c#32) 4,
       .fetch (subrBase + 0x50#32) 4, .fetch (subrBase + 0x54#32) 2,
       .fetch (subrBase + 0x56#32) 2, .fetch (subrBase + 0x58#32) 2,
       .fetch (subrBase + 0x5a#32) 2, .fetch (subrBase + 0x5c#32) 4,
       .fetch (subrBase + 0x60#32) 4, .fetch (subrBase + 0x64#32) 4,
       .fetch (subrBase + 0x68#32) 4] := rfl
  have h2 : aluBlockLeak subrBase 0x70 fgJoin2Ops =
      [LeakEvent.fetch (subrBase + 0x70#32) 2, .fetch (subrBase + 0x72#32) 2,
       .fetch (subrBase + 0x74#32) 4] := rfl
  rw [h1, h2, hz0, BitVec.add_zero]
  simp only [sgUpdateFgIterLeak, List.append_assoc, List.cons_append, List.nil_append]

private theorem reloc_fgJoin1_cont {subrBase : BitVec 32} {d : MachineData 32}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgUpdateFgC0Subr.size ≤ 2 ^ 32)
    (hcont : ∀ rf2 : RegFile 32,
      (let s1 := d.regs.get .a5 + d.regs.get .a3
       let s2 := s1 + d.regs.get .t0
       let c' := (d.regs.get .t0).sshiftRight 31 + (d.regs.get .gp + d.regs.get .tp) +
         cond (s1.ult (d.regs.get .a3)) 1#32 0#32 + cond (s2.ult (d.regs.get .t0)) 1#32 0#32
       let wOut := (((d.regs.get .t2).ushiftRight 16).ushiftRight 14) ||| (s2 <<< 2)
       rf2.get .a5 = s2 ∧ rf2.get .t0 = c' ∧ rf2.get .t2 = wOut ∧
       rf2.get .a0 = d.regs.get .a0 ∧ rf2.get .a1 = d.regs.get .a1 + 4#32 ∧
       rf2.get .a2 = d.regs.get .a2 + 4#32 ∧ rf2.get .s0 = d.regs.get .s0 ∧
       rf2.get .s1 = d.regs.get .s1 ∧ rf2.get .t1 = d.regs.get .t1 ∧
       rf2.get .sp = d.regs.get .sp ∧ rf2.get .ra = d.regs.get .ra) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase) post
        ⟨⟨{ regs := rf2, dmem := d.dmem, csrs := d.csrs }, pcAt subrBase 0x6c⟩,
         tr ++ aluBlockLeak subrBase 0x40 fgJoin1Ops⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase) post
      ⟨⟨d, pcAt subrBase 0x40⟩, tr⟩ :=
  reloc_aluBlock_step fgJoin1Ops hal hfit fg_dec_join1 (hcont _ (eval_fgJoin1Ops d.regs))

private theorem reloc_fgJoin2_cont {subrBase : BitVec 32} {d : MachineData 32}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgUpdateFgC0Subr.size ≤ 2 ^ 32)
    (hcont : ∀ rf3 : RegFile 32,
      (rf3.get .t2 = d.regs.get .a5 ∧ rf3.get .t0 = d.regs.get .t0 ∧
       rf3.get .a0 = d.regs.get .a0 + 4#32 ∧ rf3.get .a1 = d.regs.get .a1 ∧
       rf3.get .a2 = d.regs.get .a2 ∧ rf3.get .s0 = d.regs.get .s0 ∧
       rf3.get .s1 = d.regs.get .s1 ∧
       rf3.get .t1 = d.regs.get .t1 + (-1 : Int64).toBitVec.setWidth 32 ∧
       rf3.get .sp = d.regs.get .sp ∧ rf3.get .ra = d.regs.get .ra) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase) post
        ⟨⟨{ regs := rf3, dmem := d.dmem, csrs := d.csrs }, pcAt subrBase 0x78⟩,
         tr ++ aluBlockLeak subrBase 0x70 fgJoin2Ops⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase) post
      ⟨⟨d, pcAt subrBase 0x70⟩, tr⟩ :=
  reloc_aluBlock_step fgJoin2Ops hal hfit fg_dec_join2 (hcont _ (eval_fgJoin2 d.regs))

private theorem reloc_fgMulA5_cont {subrBase : BitVec 32} {d : MachineData 32}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgUpdateFgC0Subr.size ≤ 2 ^ 32)
    (hcont : ∀ rf1 : RegFile 32,
      (rf1.get .a3 = d.regs.get .a3 ∧ rf1.get .a4 = d.regs.get .a4 ∧
       rf1.get .a5 = d.regs.get .s0 * d.regs.get .a3 ∧ rf1.get .a0 = d.regs.get .a0 ∧
       rf1.get .a1 = d.regs.get .a1 ∧ rf1.get .a2 = d.regs.get .a2 ∧
       rf1.get .s0 = d.regs.get .s0 ∧ rf1.get .s1 = d.regs.get .s1 ∧
       rf1.get .t0 = d.regs.get .t0 ∧ rf1.get .t1 = d.regs.get .t1 ∧
       rf1.get .t2 = d.regs.get .t2 ∧ rf1.get .sp = d.regs.get .sp ∧
       rf1.get .ra = d.regs.get .ra) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase) post
        ⟨⟨{ regs := rf1, dmem := d.dmem, csrs := d.csrs }, pcAt subrBase 0x30⟩,
         tr ++ aluBlockLeak subrBase 0x2c fgMulA5Ops⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase) post
      ⟨⟨d, pcAt subrBase 0x2c⟩, tr⟩ :=
  reloc_aluBlock_step fgMulA5Ops hal hfit fg_dec_mul2c (hcont _ (eval_fgMulA5 d.regs))

private theorem reloc_fgLast_cont {subrBase : BitVec 32} {d : MachineData 32}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgUpdateFgC0Subr.size ≤ 2 ^ 32)
    (hcont : ∀ rfL : RegFile 32,
      (rfL.get .a5 = d.regs.get .a5 ∧ rfL.get .a3 = d.regs.get .s1 * d.regs.get .a4 ∧
       rfL.get .gp = rvMulh (d.regs.get .s0) (d.regs.get .a3) ∧
       rfL.get .tp = rvMulh (d.regs.get .s1) (d.regs.get .a4) ∧
       rfL.get .a0 = d.regs.get .a0 ∧ rfL.get .a1 = d.regs.get .a1 ∧
       rfL.get .a2 = d.regs.get .a2 ∧ rfL.get .s0 = d.regs.get .s0 ∧
       rfL.get .s1 = d.regs.get .s1 ∧ rfL.get .t0 = d.regs.get .t0 ∧
       rfL.get .t1 = d.regs.get .t1 ∧ rfL.get .t2 = d.regs.get .t2 ∧
       rfL.get .sp = d.regs.get .sp ∧ rfL.get .ra = d.regs.get .ra) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase) post
        ⟨⟨{ regs := rfL, dmem := d.dmem, csrs := d.csrs }, pcAt subrBase 0x98⟩,
         tr ++ aluBlockLeak subrBase 0x8c fgLastOps⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase) post
      ⟨⟨d, pcAt subrBase 0x8c⟩, tr⟩ :=
  reloc_aluBlock_step fgLastOps hal hfit fg_dec_last8c (hcont _ (eval_fgLastOps d.regs))

private theorem reloc_fgMid_cont {subrBase : BitVec 32} {d : MachineData 32}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgUpdateFgC0Subr.size ≤ 2 ^ 32)
    (hcont : ∀ rfM : RegFile 32,
      (rfM.get .a5 = d.regs.get .a5 ∧ rfM.get .a3 = d.regs.get .s1 * d.regs.get .a4 ∧
       rfM.get .gp = rvMulhsu (d.regs.get .s0) (d.regs.get .a3) ∧
       rfM.get .tp = rvMulhsu (d.regs.get .s1) (d.regs.get .a4) ∧
       rfM.get .a0 = d.regs.get .a0 ∧ rfM.get .a1 = d.regs.get .a1 ∧
       rfM.get .a2 = d.regs.get .a2 ∧ rfM.get .s0 = d.regs.get .s0 ∧
       rfM.get .s1 = d.regs.get .s1 ∧ rfM.get .t0 = d.regs.get .t0 ∧
       rfM.get .t1 = d.regs.get .t1 ∧ rfM.get .t2 = d.regs.get .t2 ∧
       rfM.get .sp = d.regs.get .sp ∧ rfM.get .ra = d.regs.get .ra) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase) post
        ⟨⟨{ regs := rfM, dmem := d.dmem, csrs := d.csrs }, pcAt subrBase 0x40⟩,
         tr ++ aluBlockLeak subrBase 0x34 fgMidOps⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase) post
      ⟨⟨d, pcAt subrBase 0x34⟩, tr⟩ :=
  reloc_aluBlock_step fgMidOps hal hfit fg_dec_mid34 (hcont _ (eval_fgMidOps d.regs))

private theorem reloc_fgPro_cont {subrBase : BitVec 32} {d : MachineData 32}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgUpdateFgC0Subr.size ≤ 2 ^ 32)
    (hcont : ∀ rf0 : RegFile 32,
      (let s1 := d.regs.get .s0 * d.regs.get .a3 + d.regs.get .s1 * d.regs.get .a4
       rf0.get .t2 = s1 ∧
       rf0.get .t0 = rvMulhsu (d.regs.get .s0) (d.regs.get .a3) +
         rvMulhsu (d.regs.get .s1) (d.regs.get .a4) +
         cond (s1.ult (d.regs.get .s1 * d.regs.get .a4)) 1#32 0#32 ∧
       rf0.get .a0 = d.regs.get .a0 ∧ rf0.get .a1 = d.regs.get .a1 + 4#32 ∧
       rf0.get .a2 = d.regs.get .a2 + 4#32 ∧ rf0.get .s0 = d.regs.get .s0 ∧
       rf0.get .s1 = d.regs.get .s1 ∧
       rf0.get .t1 = d.regs.get .t1 + (-1 : Int64).toBitVec.setWidth 32 ∧
       rf0.get .sp = d.regs.get .sp ∧ rf0.get .ra = d.regs.get .ra) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase) post
        ⟨⟨{ regs := rf0, dmem := d.dmem, csrs := d.csrs }, pcAt subrBase 0x28⟩,
         tr ++ aluBlockLeak subrBase 4 fgProOps⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase) post
      ⟨⟨d, pcAt subrBase 4⟩, tr⟩ :=
  reloc_aluBlock_step fgProOps hal hfit fg_dec_pro (hcont _ (eval_fgProOps d.regs))

private theorem reloc_fgEp_cont {subrBase : BitVec 32} {d : MachineData 32}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgUpdateFgC0Subr.size ≤ 2 ^ 32)
    (hcont : ∀ rfE : RegFile 32,
      (rfE.get .a5 = (((d.regs.get .t2).ushiftRight 16).ushiftRight 14) ||| (d.regs.get .t0 <<< 2) ∧
       rfE.get .a0 = d.regs.get .a0 ∧ rfE.get .sp = d.regs.get .sp ∧
       rfE.get .ra = d.regs.get .ra) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase) post
        ⟨⟨{ regs := rfE, dmem := d.dmem, csrs := d.csrs }, pcAt subrBase 0x88⟩,
         tr ++ aluBlockLeak subrBase 0x7c fgEpOps⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase) post
      ⟨⟨d, pcAt subrBase 0x7c⟩, tr⟩ :=
  reloc_aluBlock_step fgEpOps hal hfit fg_dec_ep7c (hcont _ (eval_fgEpOps d.regs))

private theorem fg_bge_cond {rem : Nat} {isLast : Bool} {t1 : BitVec 32}
    (hrem : rem < 2 ^ 30) (hisL : isLast = decide (rem = 0))
    (ht1 : t1 = BitVec.ofNat 32 rem + (-1 : Int64).toBitVec.setWidth 32) :
    (!t1.slt 0#32) = !isLast := by
  rw [ht1, hisL]
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := rfl
  rw [hm1]
  cases rem with
  | zero => rfl
  | succ k =>
    have hk : BitVec.ofNat 32 (k + 1) + 0xffffffff#32 = BitVec.ofNat 32 k := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [hk]
    have hlt : (BitVec.ofNat 32 k).toInt ≥ 0 := by
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]
      split <;> omega
    simp [BitVec.slt, hlt]

private theorem fg_sub1_ofNat {rem : Nat} (hrem : rem < 2 ^ 30) (hpos : 0 < rem) :
    BitVec.ofNat 32 rem + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (rem - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem fg_bge_pc {subrBase : BitVec 32} (isLast : Bool) :
    (if (!isLast) = true then pcAt subrBase (((0x78 : Nat) : Int) + (-80 : Int64).toInt).toNat
     else pcAt subrBase (0x78 + 4)) = pcAt subrBase (if isLast then 0x7c else 0x28) := by
  have h80 : (-80 : Int64).toInt = -80 := by decide
  rw [h80]; cases isLast <;> rfl

/-- Second half of `.Lfg_join`: branch `bge t1, zero, -80` at `0x78` -> `0x7c` or `0x28`. -/
private theorem sgUpdateFg_join_bge {subrBase oP fP gP u v fLimb gLimb cIn t2In s2 c' : BitVec 32}
    {rem : Nat} {isLast : Bool} {d3 : MachineData 32}
    {R : Mem 32 → Prop} {tr tr3 : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgUpdateFgC0Subr.size ≤ 2 ^ 32)
    (hrem : rem < 2 ^ 30) (hisL : isLast = decide (rem = 0))
    (ht2 : d3.regs.get .t2 = s2) (ht0 : d3.regs.get .t0 = c')
    (ha0 : d3.regs.get .a0 = oP + 4#32) (ha1 : d3.regs.get .a1 = fP + 4#32)
    (ha2 : d3.regs.get .a2 = gP + 4#32) (hs0 : d3.regs.get .s0 = u) (hs1 : d3.regs.get .s1 = v)
    (ht1 : d3.regs.get .t1 = BitVec.ofNat 32 rem + (-1 : Int64).toBitVec.setWidth 32)
    (hdm : d3.dmem =⋆ Eq ((UInt32.ofBitVec
      (((t2In.ushiftRight 16).ushiftRight 14) ||| (s2 <<< 2))).At oP) ⋆ R)
    (harith :
      ((s2.toNat : Int) + 2 ^ 32 * c'.toInt =
        (if isLast then u.toInt * fLimb.toInt + v.toInt * gLimb.toInt
         else u.toInt * (fLimb.toNat : Int) + v.toInt * (gLimb.toNat : Int)) + cIn.toInt) ∧
      (if isLast then -2 ^ 29 - 3 ≤ c'.toInt ∧ c'.toInt ≤ 2 ^ 29 + 3
       else -2 ^ 30 - 2 ≤ c'.toInt ∧ c'.toInt ≤ 2 ^ 30 + 2))
    (htr : tr3 ++ [LeakEvent.fetch (subrBase + 0x78#32) 4, .branch (!isLast)] =
      tr ++ sgUpdateFgIterLeak subrBase oP fP gP isLast) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (if isLast then 0x7c else 0x28) ∧
        st.ms.data.regs.get .a0 = oP + 4#32 ∧ st.ms.data.regs.get .a1 = fP + 4#32 ∧
        st.ms.data.regs.get .a2 = gP + 4#32 ∧ st.ms.data.regs.get .s0 = u ∧
        st.ms.data.regs.get .s1 = v ∧ st.ms.data.regs.get .sp = d3.regs.get .sp ∧
        st.ms.data.regs.get .ra = d3.regs.get .ra ∧
        (if isLast then True else st.ms.data.regs.get .t1 = BitVec.ofNat 32 (rem - 1)) ∧
        (let wOut := ((t2In.ushiftRight 16).ushiftRight 14) ||| (st.ms.data.regs.get .t2 <<< 2)
         (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec wOut).At oP) ⋆ R) ∧
         ((st.ms.data.regs.get .t2).toNat : Int) + 2 ^ 32 * (st.ms.data.regs.get .t0).toInt =
           (if isLast then u.toInt * fLimb.toInt + v.toInt * gLimb.toInt
            else u.toInt * (fLimb.toNat : Int) + v.toInt * (gLimb.toNat : Int)) + cIn.toInt ∧
         (if isLast then -2 ^ 29 - 3 ≤ (st.ms.data.regs.get .t0).toInt ∧
           (st.ms.data.regs.get .t0).toInt ≤ 2 ^ 29 + 3
          else -2 ^ 30 - 2 ≤ (st.ms.data.regs.get .t0).toInt ∧
            (st.ms.data.regs.get .t0).toInt ≤ 2 ^ 30 + 2)) ∧
        st.leak = tr ++ sgUpdateFgIterLeak subrBase oP fP gP isLast)
      ⟨⟨d3, pcAt subrBase 0x78⟩, tr3⟩ := by
  have hsz := sgUpdateFgC0Subr_size
  have h80 : (-80 : Int64).toInt = -80 := by decide
  refine reloc_bge_step (off := 0x78) (sz := 4) (rs1 := .t1) (rs2 := .x0) (delta := -80)
    hal hfit (by omega) fg_dec_bge78
    (fun _ => by rw [h80]; omega) (fun _ => by rw [h80]; omega)
    (fun _ => by rw [h80]; omega) ?_
  have hcond : (!(d3.regs.get .t1).slt (d3.regs.get .x0)) = !isLast := by
    rw [show d3.regs.get .x0 = 0#32 from rfl]
    exact fg_bge_cond hrem hisL ht1
  rw [hcond]
  refine .done _ ⟨fg_bge_pc isLast, ha0, ha1, ha2, hs0, hs1, rfl, rfl, ?_,
    ⟨by rw [ht2]; exact hdm, by rw [ht2, ht0]; exact harith.1, by rw [ht0]; exact harith.2⟩, htr⟩
  cases isLast with
  | true => trivial
  | false =>
    have hpos : 0 < rem := by cases rem with | zero => simp at hisL | succ _ => omega
    exact ht1.trans (fg_sub1_ofNat hrem hpos)

/-- Shared join tail `.Lfg_join` (`0x40 -> 0x28` or `0x7c`) of `sg_update_fg`. -/
private theorem sgUpdateFg_join_step {subrBase oP fP gP u v fLimb gLimb oldO cIn t2In hi1 hi2 :
  BitVec 32}
    {rem : Nat} {isLast : Bool} {dJ : MachineData 32}
    {R : Mem 32 → Prop} {tr trJ : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgUpdateFgC0Subr.size ≤ 2 ^ 32)
    (hoAl : isAligned .W32 oP = true) (hrem : rem < 2 ^ 30)
    (hisL : isLast = decide (rem = 0))
    (hmem : dJ.dmem =⋆ Eq ((UInt32.ofBitVec oldO).At oP) ⋆ R)
    (ha5J : dJ.regs.get .a5 = u * fLimb) (ha3J : dJ.regs.get .a3 = v * gLimb)
    (hgpJ : dJ.regs.get .gp = hi1) (htpJ : dJ.regs.get .tp = hi2)
    (ha0J : dJ.regs.get .a0 = oP) (ha1J : dJ.regs.get .a1 = fP) (ha2J : dJ.regs.get .a2 = gP)
    (hs0J : dJ.regs.get .s0 = u) (hs1J : dJ.regs.get .s1 = v)
    (ht0J : dJ.regs.get .t0 = cIn) (ht1J : dJ.regs.get .t1 = BitVec.ofNat 32 rem)
    (ht2J : dJ.regs.get .t2 = t2In)
    (harith :
      let s1 := u * fLimb + v * gLimb; let s2 := s1 + cIn
      let c' := cIn.sshiftRight 31 + (hi1 + hi2) +
        cond (s1.ult (v * gLimb)) 1#32 0#32 + cond (s2.ult cIn) 1#32 0#32
      ((s2.toNat : Int) + 2 ^ 32 * c'.toInt =
        (if isLast then u.toInt * fLimb.toInt + v.toInt * gLimb.toInt
         else u.toInt * (fLimb.toNat : Int) + v.toInt * (gLimb.toNat : Int)) + cIn.toInt) ∧
      (if isLast then -2 ^ 29 - 3 ≤ c'.toInt ∧ c'.toInt ≤ 2 ^ 29 + 3
       else -2 ^ 30 - 2 ≤ c'.toInt ∧ c'.toInt ≤ 2 ^ 30 + 2))
    (htrJ : trJ = tr ++
      [LeakEvent.fetch (subrBase + 0x28#32) 2, .load fP .W32,
       .fetch (subrBase + 0x2a#32) 2, .load gP .W32,
       .fetch (subrBase + 0x2c#32) 4, .fetch (subrBase + 0x30#32) 4, .branch isLast] ++
      (if isLast then
        [LeakEvent.fetch (subrBase + 0x8c#32) 4, .fetch (subrBase + 0x90#32) 4,
         .fetch (subrBase + 0x94#32) 4, .fetch (subrBase + 0x98#32) 2, .jump]
      else
        [LeakEvent.fetch (subrBase + 0x34#32) 4, .fetch (subrBase + 0x38#32) 4,
         .fetch (subrBase + 0x3c#32) 4])) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (if isLast then 0x7c else 0x28) ∧
        st.ms.data.regs.get .a0 = oP + 4#32 ∧ st.ms.data.regs.get .a1 = fP + 4#32 ∧
        st.ms.data.regs.get .a2 = gP + 4#32 ∧ st.ms.data.regs.get .s0 = u ∧
        st.ms.data.regs.get .s1 = v ∧ st.ms.data.regs.get .sp = dJ.regs.get .sp ∧
        st.ms.data.regs.get .ra = dJ.regs.get .ra ∧
        (if isLast then True else st.ms.data.regs.get .t1 = BitVec.ofNat 32 (rem - 1)) ∧
        (let wOut := ((t2In.ushiftRight 16).ushiftRight 14) ||| (st.ms.data.regs.get .t2 <<< 2)
         (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec wOut).At oP) ⋆ R) ∧
         ((st.ms.data.regs.get .t2).toNat : Int) + 2 ^ 32 * (st.ms.data.regs.get .t0).toInt =
           (if isLast then u.toInt * fLimb.toInt + v.toInt * gLimb.toInt
            else u.toInt * (fLimb.toNat : Int) + v.toInt * (gLimb.toNat : Int)) + cIn.toInt ∧
         (if isLast then -2 ^ 29 - 3 ≤ (st.ms.data.regs.get .t0).toInt ∧
           (st.ms.data.regs.get .t0).toInt ≤ 2 ^ 29 + 3
          else -2 ^ 30 - 2 ≤ (st.ms.data.regs.get .t0).toInt ∧
            (st.ms.data.regs.get .t0).toInt ≤ 2 ^ 30 + 2)) ∧
        st.leak = tr ++ sgUpdateFgIterLeak subrBase oP fP gP isLast)
      ⟨⟨dJ, pcAt subrBase 0x40⟩, trJ⟩ := by
  have hsz := sgUpdateFgC0Subr_size
  refine reloc_fgJoin1_cont hal hfit fun rf2 hrf2E => ?_
  dsimp only at hrf2E
  rw [ha5J, ha3J, hgpJ, htpJ, ha0J, ha1J, ha2J, hs0J, hs1J, ht0J, ht1J, ht2J] at hrf2E
  refine reloc_sw_step (off := 0x6c) (sz := 4) (rs1 := .a0) (rs2 := .t2) (imm := 0)
    (old := oldO) (R := R) hal hfit (by omega) fg_dec_sw6c
    (by rw [hrf2E.2.2.2.1]; simpa using hmem) (by rw [hrf2E.2.2.2.1]; simpa using hoAl) fun dm1 hdm1
      => ?_
  have hdm1' : dm1 =⋆ Eq ((UInt32.ofBitVec
      (((t2In.ushiftRight 16).ushiftRight 14) ||| ((u * fLimb + v * gLimb + cIn) <<< 2))).At oP) ⋆
        R := by
    rw [hrf2E.2.2.2.1, hrf2E.2.2.1] at hdm1; simpa using hdm1
  refine reloc_fgJoin2_cont hal hfit fun rf3 hrf3E => ?_
  dsimp only at hrf3E
  rw [hrf2E.1, hrf2E.2.1, hrf2E.2.2.2.1, hrf2E.2.2.2.2.1, hrf2E.2.2.2.2.2.1,
    hrf2E.2.2.2.2.2.2.1, hrf2E.2.2.2.2.2.2.2.1, hrf2E.2.2.2.2.2.2.2.2.1,
    hrf2E.2.2.2.2.2.2.2.2.2.1, hrf2E.2.2.2.2.2.2.2.2.2.2] at hrf3E
  have hBge := sgUpdateFg_join_bge
    (d3 := { regs := rf3, dmem := dm1, csrs := dJ.csrs })
    (oP := oP) (fP := fP) (gP := gP) (u := u) (v := v) (fLimb := fLimb) (gLimb := gLimb)
    (cIn := cIn) (t2In := t2In) (rem := rem) (isLast := isLast) (tr := tr)
    (tr3 := trJ ++ aluBlockLeak subrBase 0x40 fgJoin1Ops ++
      [LeakEvent.fetch (subrBase + 0x6c#32) 4,
       .store (rf2.get .a0 + (0 : Int64).toBitVec.setWidth 32) .W32] ++
      aluBlockLeak subrBase 0x70 fgJoin2Ops)
    hal hfit hrem hisL hrf3E.1 hrf3E.2.1 hrf3E.2.2.1 hrf3E.2.2.2.1 hrf3E.2.2.2.2.1
    hrf3E.2.2.2.2.2.1 hrf3E.2.2.2.2.2.2.1 hrf3E.2.2.2.2.2.2.2.1 hdm1' harith
    (by rw [htrJ, hrf2E.2.2.2.1]; exact fgJoin_leak_eq subrBase oP fP gP isLast tr)
  dsimp only at hBge
  rw [hrf3E.2.2.2.2.2.2.2.2.1, hrf3E.2.2.2.2.2.2.2.2.2] at hBge
  exact hBge

/-- Single iteration of `.Lfg_loop` (`0x28 -> 0x28` if `rem ≥ 1`, else `0x7c`). -/
private theorem sgUpdateFg_iter_step {subrBase oP fP gP u v : BitVec 32}
    {fLimb gLimb oldO : BitVec 32} {rem : Nat} {d : MachineData 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgUpdateFgC0Subr.size ≤ 2 ^ 32)
    (hoAl : isAligned .W32 oP = true) (hfAl : isAligned .W32 fP = true) (hgAl : isAligned .W32 gP =
      true)
    (hrem : rem < 2 ^ 30)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hcB : -2 ^ 30 - 2 ≤ (d.regs.get .t0).toInt ∧ (d.regs.get .t0).toInt ≤ 2 ^ 30 + 2)
    (ha0 : d.regs.get .a0 = oP) (ha1 : d.regs.get .a1 = fP) (ha2 : d.regs.get .a2 = gP)
    (hs0 : d.regs.get .s0 = u) (hs1 : d.regs.get .s1 = v)
    (ht1 : d.regs.get .t1 = BitVec.ofNat 32 rem)
    (hfRead : ∃ Ff, d.dmem =⋆ Eq ((UInt32.ofBitVec fLimb).At fP) ⋆ Ff)
    (hgRead : ∃ Fg, d.dmem =⋆ Eq ((UInt32.ofBitVec gLimb).At gP) ⋆ Fg)
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec oldO).At oP) ⋆ R) :
    let isLast := decide (rem = 0)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (if isLast then 0x7c else 0x28) ∧
        st.ms.data.regs.get .a0 = oP + 4#32 ∧ st.ms.data.regs.get .a1 = fP + 4#32 ∧
        st.ms.data.regs.get .a2 = gP + 4#32 ∧ st.ms.data.regs.get .s0 = u ∧
        st.ms.data.regs.get .s1 = v ∧ st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (if isLast then True else st.ms.data.regs.get .t1 = BitVec.ofNat 32 (rem - 1)) ∧
        (let wOut :=
          (((d.regs.get .t2).ushiftRight 16).ushiftRight 14) ||| (st.ms.data.regs.get .t2 <<< 2)
         (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec wOut).At oP) ⋆ R) ∧
         ((st.ms.data.regs.get .t2).toNat : Int) + 2 ^ 32 * (st.ms.data.regs.get .t0).toInt =
           (if isLast then u.toInt * fLimb.toInt + v.toInt * gLimb.toInt
            else u.toInt * (fLimb.toNat : Int) + v.toInt * (gLimb.toNat : Int)) +
              (d.regs.get .t0).toInt ∧
         (if isLast then -2 ^ 29 - 3 ≤ (st.ms.data.regs.get .t0).toInt ∧
           (st.ms.data.regs.get .t0).toInt ≤ 2 ^ 29 + 3
          else -2 ^ 30 - 2 ≤ (st.ms.data.regs.get .t0).toInt ∧
            (st.ms.data.regs.get .t0).toInt ≤ 2 ^ 30 + 2)) ∧
        st.leak = tr ++ sgUpdateFgIterLeak subrBase oP fP gP isLast)
      ⟨⟨d, pcAt subrBase 0x28⟩, tr⟩ := by
  have hsz := sgUpdateFgC0Subr_size
  obtain ⟨Ff, hFf⟩ := hfRead; obtain ⟨Fg, hFg⟩ := hgRead
  have ha2_1 : (d.regs.set .a3 fLimb).get .a2 = gP := by
    rw [RegFile.get_set_of_ne _ (by decide), ha2]
  refine reloc_lw_step (off := 0x28) (sz := 2) (rd := .a3) (rs1 := .a1) (imm := 0)
    (v := fLimb) (R := Ff) hal hfit (by omega) fg_dec_lw28
    (by rw [ha1]; simpa using hFf) (by rw [ha1]; simpa using hfAl) ?_
  refine reloc_lw_step (off := 0x2a) (sz := 2) (rd := .a4) (rs1 := .a2) (imm := 0)
    (v := gLimb) (R := Fg) hal hfit (by omega) fg_dec_lw2a
    (by rw [ha2_1]; simpa using hFg) (by rw [ha2_1]; simpa using hgAl) ?_
  refine reloc_fgMulA5_cont hal hfit fun rf1 hrf1E => ?_
  dsimp only at hrf1E
  have hSet : ∀ r, r ≠ .a3 → r ≠ .a4 →
    ((d.regs.set .a3 fLimb).set .a4 gLimb).get r = d.regs.get r :=
    fun r h3 h4 => (RegFile.get_set_of_ne _ h4.symm _).trans (RegFile.get_set_of_ne _ h3.symm _)
  have hA3 : ((d.regs.set .a3 fLimb).set .a4 gLimb).get .a3 = fLimb :=
    (RegFile.get_set_of_ne _ (by decide) _).trans (RegFile.get_set_same _ (by decide) _)
  have hA4 : ((d.regs.set .a3 fLimb).set .a4 gLimb).get .a4 = gLimb :=
    RegFile.get_set_same _ (by decide) _
  simp only [hA3, hA4, hSet .a0 (by decide) (by decide), hSet .a1 (by decide) (by decide),
    hSet .a2 (by decide) (by decide), hSet .s0 (by decide) (by decide),
    hSet .s1 (by decide) (by decide), hSet .t0 (by decide) (by decide),
    hSet .t1 (by decide) (by decide), hSet .t2 (by decide) (by decide),
    hSet .sp (by decide) (by decide), hSet .ra (by decide) (by decide),
    ha0, ha1, ha2, hs0, hs1, ht1] at hrf1E
  have h92 : (92 : Int64).toInt = 92 := by decide
  refine reloc_beq_step (off := 0x30) (sz := 4) (rs1 := .t1) (rs2 := .x0) (delta := 92)
    hal hfit (by omega) fg_dec_beq30
    (fun _ => by rw [h92]; omega) (fun _ => by rw [h92]; omega)
    (fun _ => by rw [h92]; omega) ?_
  have hbeq : (rf1.get .t1 == rf1.get .x0) = decide (rem = 0) := by
    rw [hrf1E.2.2.2.2.2.2.2.2.2.1, show rf1.get .x0 = 0#32 from rfl]
    cases rem with
    | zero => decide
    | succ k =>
      have hne : BitVec.ofNat 32 (k + 1) ≠ 0#32 := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      simp [hne]
  rw [hbeq]
  by_cases hrem0 : rem = 0
  · subst hrem0; simp only [decide_true, ↓reduceIte]
    have h8c : (((0x30 : Nat) : Int) + (92 : Int64).toInt).toNat = 0x8c := by decide
    rw [h8c]
    refine reloc_fgLast_cont hal hfit fun rfL hrfLE => ?_
    dsimp only at hrfLE
    rw [hrf1E.1, hrf1E.2.1, hrf1E.2.2.1, hrf1E.2.2.2.1, hrf1E.2.2.2.2.1, hrf1E.2.2.2.2.2.1,
      hrf1E.2.2.2.2.2.2.1, hrf1E.2.2.2.2.2.2.2.1, hrf1E.2.2.2.2.2.2.2.2.1,
      hrf1E.2.2.2.2.2.2.2.2.2.1, hrf1E.2.2.2.2.2.2.2.2.2.2.1,
      hrf1E.2.2.2.2.2.2.2.2.2.2.2.1, hrf1E.2.2.2.2.2.2.2.2.2.2.2.2] at hrfLE
    have h88 : (-88 : Int64).toInt = -88 := by decide
    refine reloc_jal_step (off := 0x98) (sz := 2) (rd := .x0) (delta := -88)
      hal hfit (by omega) fg_dec_jal98
      (by rw [h88]; omega) (by rw [h88]; omega) (by rw [h88]; omega) ?_
    have h40 : (((0x98 : Nat) : Int) + (-88 : Int64).toInt).toNat = 0x40 := by rw [h88]; decide
    have hx0L : ∀ v, rfL.set .x0 v = rfL := fun v => by simp [RegFile.set]
    rw [h40, hx0L]
    rw [← hrfLE.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hrfLE.2.2.2.2.2.2.2.2.2.2.2.2.2]
    refine sgUpdateFg_join_step (dJ := { regs := rfL, dmem := d.dmem, csrs := d.csrs })
      (u := u) (v := v) (fLimb := fLimb) (gLimb := gLimb)
      (isLast := true) (rem := 0) (hi1 := rvMulh u fLimb) (hi2 := rvMulh v gLimb)
      (tr := tr)
      hal hfit hoAl hrem rfl hmem
      hrfLE.1 hrfLE.2.1 hrfLE.2.2.1 hrfLE.2.2.2.1 hrfLE.2.2.2.2.1 hrfLE.2.2.2.2.2.1
      hrfLE.2.2.2.2.2.2.1 hrfLE.2.2.2.2.2.2.2.1 hrfLE.2.2.2.2.2.2.2.2.1 hrfLE.2.2.2.2.2.2.2.2.2.1
      hrfLE.2.2.2.2.2.2.2.2.2.2.1 hrfLE.2.2.2.2.2.2.2.2.2.2.2.1
      (s32_signed_last_step u v (d.regs.get .t0) fLimb gLimb huv hcB)
      (by rw [ha1, ha2_1]; have hz0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
          simp only [fgMulA5Ops, fgLastOps, aluBlockLeak, hz0, BitVec.add_zero,
            List.append_assoc, List.cons_append, List.nil_append, ↓reduceIte])
  · have hfD : decide (rem = 0) = false := decide_eq_false hrem0
    simp only [hfD, Bool.false_eq_true, ↓reduceIte]
    refine reloc_fgMid_cont hal hfit fun rfM hrfME => ?_
    dsimp only at hrfME
    rw [hrf1E.1, hrf1E.2.1, hrf1E.2.2.1, hrf1E.2.2.2.1, hrf1E.2.2.2.2.1, hrf1E.2.2.2.2.2.1,
      hrf1E.2.2.2.2.2.2.1, hrf1E.2.2.2.2.2.2.2.1, hrf1E.2.2.2.2.2.2.2.2.1,
      hrf1E.2.2.2.2.2.2.2.2.2.1, hrf1E.2.2.2.2.2.2.2.2.2.2.1,
      hrf1E.2.2.2.2.2.2.2.2.2.2.2.1, hrf1E.2.2.2.2.2.2.2.2.2.2.2.2] at hrfME
    rw [← hrfME.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hrfME.2.2.2.2.2.2.2.2.2.2.2.2.2]
    refine sgUpdateFg_join_step (dJ := { regs := rfM, dmem := d.dmem, csrs := d.csrs })
      (u := u) (v := v) (fLimb := fLimb) (gLimb := gLimb)
      (isLast := false) (rem := rem) (hi1 := rvMulhsu u fLimb) (hi2 := rvMulhsu v gLimb)
      (tr := tr)
      hal hfit hoAl hrem hfD.symm hmem
      hrfME.1 hrfME.2.1 hrfME.2.2.1 hrfME.2.2.2.1 hrfME.2.2.2.2.1 hrfME.2.2.2.2.2.1
      hrfME.2.2.2.2.2.2.1 hrfME.2.2.2.2.2.2.2.1 hrfME.2.2.2.2.2.2.2.2.1 hrfME.2.2.2.2.2.2.2.2.2.1
      hrfME.2.2.2.2.2.2.2.2.2.2.1 hrfME.2.2.2.2.2.2.2.2.2.2.2.1
      (s32_signed_carry_step u v (d.regs.get .t0) fLimb gLimb huv hcB)
      (by rw [ha1, ha2_1]; have hz0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
          simp only [fgMulA5Ops, fgMidOps, aluBlockLeak, hz0, BitVec.add_zero,
            List.append_assoc, List.cons_append, List.nil_append, Bool.false_eq_true, ↓reduceIte])

/-- Full Core-0 `sg_update_fg` spec (`c0@0x770..0x80c`, 156 B) for arbitrary `n ≥ 1` (`n = 8` or
  `2`):
computes signed `(n+1)`-limb `out = (u * f + v * g) / 2^30` whenever `2^30 ∣ (u * f + v * g)`
and `|(u * f + v * g) / 2^30| < 2^(32*n + 31)`. -/
theorem sgUpdateFgC0_spec {subrBase outPtr fPtr gPtr u v : BitVec 32}
    {fWords gWords oldOut : List (BitVec 32)} {n : Nat}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + sgUpdateFgC0Subr.size ≤ 2 ^ 32)
    (hoAl : isAligned .W32 outPtr = true) (hfAl : isAligned .W32 fPtr = true)
    (hgAl : isAligned .W32 gPtr = true)
    (hn1 : 1 ≤ n) (hnB : n < 2 ^ 30)
    (hfLen : fWords.length = n + 1) (hgLen : gWords.length = n + 1) (hoLen : oldOut.length = n + 1)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hdvd : (2 ^ 30 : Int) ∣ u.toInt * evalSignedWords32 fWords +
      v.toInt * evalSignedWords32 gWords)
    (hfitOut : -2 ^ (32 * n + 31) ≤
      (u.toInt * evalSignedWords32 fWords + v.toInt * evalSignedWords32 gWords) / 2 ^ 30 ∧
               (u.toInt * evalSignedWords32 fWords + v.toInt * evalSignedWords32 gWords) / 2 ^ 30 <
                 2 ^ (32 * n + 31))
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = fPtr) (ha2 : d.regs.get .a2 = gPtr)
    (hs0 : d.regs.get .s0 = u) (hs1 : d.regs.get .s1 = v) (ht1 : d.regs.get .t1 = BitVec.ofNat 32 n)
    (hmem : d.dmem =⋆ wordsAt outPtr oldOut ⋆ R)
    (hfgDisj : ∀ ws : List (BitVec 32), ws.length = n + 1 → ∀ dm, (dm =⋆ wordsAt outPtr ws ⋆ R) →
      (∀ (i : Nat) (hi : i < n + 1),
        ∃ Ff, dm =⋆ Eq ((UInt32.ofBitVec (fWords[i]'(by omega))).At (fPtr +
          BitVec.ofNat 32 (4 * i))) ⋆ Ff) ∧
      (∀ (i : Nat) (hi : i < n + 1),
        ∃ Fg, dm =⋆ Eq ((UInt32.ofBitVec (gWords[i]'(by omega))).At (gPtr +
          BitVec.ofNat 32 (4 * i))) ⋆ Fg)) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ outWords : List (BitVec 32),
          outWords.length = n + 1 ∧
          evalSignedWords32 outWords =
            (u.toInt * evalSignedWords32 fWords + v.toInt * evalSignedWords32 gWords) / 2 ^ 30 ∧
          (st.ms.data.dmem =⋆ wordsAt outPtr outWords ⋆ R)) ∧
        st.leak = tr ++ sgUpdateFgC0Leak subrBase outPtr fPtr gPtr (d.regs.get .ra) n)
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  have hsz := sgUpdateFgC0Subr_size
  -- 1. Prologue (0x00 .. 0x28): process limb 0
  have hfg0 := hfgDisj oldOut hoLen d.dmem hmem
  obtain ⟨Ff0, hFf0⟩ := hfg0.1 0 (by omega); obtain ⟨Fg0, hFg0⟩ := hfg0.2 0 (by omega)
  have ha2_1 : (d.regs.set .a3 (fWords[0]'(by omega))).get .a2 = gPtr := by
    rw [RegFile.get_set_of_ne _ (by decide), ha2]
  refine reloc_lw_step (off := 0) (sz := 2) (rd := .a3) (rs1 := .a1) (imm := 0)
    (v := fWords[0]'(by omega)) (R := Ff0) hal hfit (by omega) fg_dec_lw0
    (by rw [ha1]; simpa using hFf0) (by rw [ha1]; simpa using hfAl) ?_
  refine reloc_lw_step (off := 2) (sz := 2) (rd := .a4) (rs1 := .a2) (imm := 0)
    (v := gWords[0]'(by omega)) (R := Fg0) hal hfit (by omega) fg_dec_lw2
    (by rw [ha2_1]; simpa using hFg0) (by rw [ha2_1]; simpa using hgAl) ?_
  refine reloc_fgPro_cont hal hfit fun rf0 hP => ?_
  dsimp only at hP
  have hstep0 :=
    s32_signed_carry_step u v 0#32 (fWords[0]'(by omega)) (gWords[0]'(by omega)) huv (by decide)
  have hrf0E : rf0.get .a0 = outPtr ∧ rf0.get .a1 = fPtr + 4#32 ∧ rf0.get .a2 = gPtr + 4#32 ∧
      rf0.get .s0 = u ∧ rf0.get .s1 = v ∧ rf0.get .t1 = BitVec.ofNat 32 (n - 1) ∧
      rf0.get .sp = d.regs.get .sp ∧ rf0.get .ra = d.regs.get .ra ∧
      ((rf0.get .t2).toNat : Int) + (2 ^ 32 : Int) * (rf0.get .t0).toInt =
        u.toInt * ((fWords[0]'(by omega)).toNat : Int) +
          v.toInt * ((gWords[0]'(by omega)).toNat : Int) ∧
      (-2 ^ 30 - 2 ≤ (rf0.get .t0).toInt ∧ (rf0.get .t0).toInt ≤ 2 ^ 30 + 2) := by
    have hSet : ∀ r, r ≠ .a3 → r ≠ .a4 →
        ((d.regs.set .a3 (fWords[0]'(by omega))).set .a4 (gWords[0]'(by omega))).get r =
          d.regs.get r :=
      fun r h3 h4 => (RegFile.get_set_of_ne _ h4.symm _).trans (RegFile.get_set_of_ne _ h3.symm _)
    have hA3 : ((d.regs.set .a3 (fWords[0]'(by omega))).set .a4 (gWords[0]'(by omega))).get .a3 =
        fWords[0]'(by omega) :=
      (RegFile.get_set_of_ne _ (by decide) _).trans (RegFile.get_set_same _ (by decide) _)
    have hA4 : ((d.regs.set .a3 (fWords[0]'(by omega))).set .a4 (gWords[0]'(by omega))).get .a4 =
        gWords[0]'(by omega) :=
      RegFile.get_set_same _ (by decide) _
    simp only [hA3, hA4, hSet .a0 (by decide) (by decide), hSet .a1 (by decide) (by decide),
      hSet .a2 (by decide) (by decide), hSet .s0 (by decide) (by decide),
      hSet .s1 (by decide) (by decide), hSet .t1 (by decide) (by decide),
      hSet .sp (by decide) (by decide), hSet .ra (by decide) (by decide),
      ha0, ha1, ha2, hs0, hs1, ht1] at hP
    have ht1N : BitVec.ofNat 32 n + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (n - 1) :=
      fg_sub1_ofNat hnB (by omega)
    have h0z : (0#32 : BitVec 32).sshiftRight 31 = 0#32 := rfl
    have hult0 : ∀ w : BitVec 32, w.ult 0#32 = false := fun w => by simp [BitVec.ult]
    simp only [h0z, BitVec.add_zero, hult0, Bool.cond_false, BitVec.zero_add] at hstep0
    refine ⟨hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1,
      hP.2.2.2.2.2.2.2.1.trans ht1N, hP.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2, ?_, ?_⟩
    · rw [hP.1, hP.2.1]; simpa using hstep0.1
    · rw [hP.2.1]; exact hstep0.2
  -- 2. Loop induction on `k` remaining iterations (1 ≤ k ≤ n), tracking stored prefix `out[0..n-k)`
  have hLoop : ∀ (k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n)
      (dx : MachineData 32) (cur : List (BitVec 32)) (trx : LeakTrace 32)
      (hcur : cur.length = n + 1),
      dx.regs.get .a0 = outPtr + BitVec.ofNat 32 (4 * (n - k)) →
      dx.regs.get .a1 = fPtr + BitVec.ofNat 32 (4 * (n - k + 1)) →
      dx.regs.get .a2 = gPtr + BitVec.ofNat 32 (4 * (n - k + 1)) →
      dx.regs.get .s0 = u → dx.regs.get .s1 = v →
      dx.regs.get .t1 = BitVec.ofNat 32 (k - 1) →
      dx.regs.get .sp = d.regs.get .sp → dx.regs.get .ra = d.regs.get .ra →
      (-2 ^ 30 - 2 ≤ (dx.regs.get .t0).toInt ∧ (dx.regs.get .t0).toInt ≤ 2 ^ 30 + 2) →
      (dx.dmem =⋆ wordsAt outPtr cur ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sgUpdateFgC0Subr subrBase)
        (fun st =>
          st.ms.pc = pcAt subrBase 0x7c ∧
          st.ms.data.regs.get .a0 = outPtr + BitVec.ofNat 32 (4 * n) ∧
          st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
          (-2 ^ 29 - 3 ≤ (st.ms.data.regs.get .t0).toInt ∧
            (st.ms.data.regs.get .t0).toInt ≤ 2 ^ 29 + 3) ∧
          (∃ cur' : List (BitVec 32), ∃ hcur' : cur'.length = n + 1,
            (∀ (i : Nat) (hi : i < n - k), cur'[i]'(by omega) = cur[i]'(by omega)) ∧
            (st.ms.data.dmem =⋆ wordsAt outPtr cur' ⋆ R) ∧
            2 ^ 30 * ((evalWords32 ((cur'.drop (n - k)).take k) : Int) +
              2 ^ (32 * k) * ((((st.ms.data.regs.get .t2).toNat / 2 ^ 30 : Nat) : Int) +
                4 * (st.ms.data.regs.get .t0).toInt)) +
              ((dx.regs.get .t2).toNat % 2 ^ 30 : Int) =
              ((dx.regs.get .t2).toNat : Int) + 2 ^ 32 * (dx.regs.get .t0).toInt +
              2 ^ 32 * (u.toInt * evalSignedWords32 (fWords.drop (n - k + 1)) +
                        v.toInt * evalSignedWords32 (gWords.drop (n - k + 1)))) ∧
          st.leak = trx ++ sgUpdateFgLoopLeak subrBase
            (outPtr + BitVec.ofNat 32 (4 * (n - k)))
            (fPtr + BitVec.ofNat 32 (4 * (n - k + 1)))
            (gPtr + BitVec.ofNat 32 (4 * (n - k + 1))) k)
        ⟨⟨dx, pcAt subrBase 0x28⟩, trx⟩ := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ m ih =>
      intro _ hkn dx cur trx hcurLen ha0x ha1x ha2x hs0x hs1x ht1x hspx hrax hcBx hdmx
      have hidx : n - (m + 1) < cur.length := by omega
      obtain ⟨Fo, hFo, hFoSet⟩ := wordsAt_split outPtr cur (n - (m + 1)) hidx dx.dmem R hdmx
      have hfgX := hfgDisj cur hcurLen dx.dmem hdmx
      have hfR := hfgX.1 (n - (m + 1) + 1) (by omega)
      have hgR := hfgX.2 (n - (m + 1) + 1) (by omega)
      refine eventually_trans _ _ _ _
        (sgUpdateFg_iter_step (rem := m) hal hfit (isAligned_add_mul4 hoAl _)
          (isAligned_add_mul4 hfAl _) (isAligned_add_mul4 hgAl _) (by omega) huv hcBx
          ha0x ha1x ha2x hs0x hs1x ht1x hfR hgR hFo) ?_
      rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, ha01, ha11, ha21, hs01, hs11, hsp1, hra1, ht11, ⟨hdm1, hval1,
        hc1B⟩, hlk1⟩
      dsimp only at hpc1 ha01 ha11 ha21 hs01 hs11 hsp1 hra1 ht11 hdm1 hval1 hc1B hlk1
      let wOut := (((dx.regs.get .t2).ushiftRight 16).ushiftRight 14) ||| (d1.regs.get .t2 <<< 2)
      have hdm1W : d1.dmem =⋆ wordsAt outPtr (cur.set (n - (m + 1)) wOut) ⋆ R :=
        hFoSet wOut d1.dmem hdm1
      have hwOutNat := u32_srli16_14_or_slli2 (dx.regs.get .t2) (d1.regs.get .t2)
      have hwI : (wOut.toNat : Int) =
          (((dx.regs.get .t2).toNat / 2 ^ 30 : Nat) : Int) +
          4 * (((d1.regs.get .t2).toNat % 2 ^ 30 : Nat) : Int) := by
        have h := congrArg Int.ofNat hwOutNat
        simpa [wOut, Int.natCast_add, Int.natCast_mul] using h
      cases m with
      | zero =>
        simp only [decide_true, ↓reduceIte] at hpc1 hval1 hc1B hlk1
        have hadd4 : outPtr + BitVec.ofNat 32 (4 * (n - 1)) + 4#32 =
          outPtr + BitVec.ofNat 32 (4 * n) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        refine .done _ ⟨hpc1, ha01.trans hadd4, hsp1.trans hspx, hra1.trans hrax, hc1B,
          ⟨cur.set (n - 1) wOut, by simp [hcurLen],
           fun i hi => List.getElem_set_ne (by omega) _, hdm1W, ?_⟩,
          by rw [hlk1]; simp only [sgUpdateFgLoopLeak]⟩
        have htk1 : ((cur.set (n - 1) wOut).drop (n - 1)).take 1 = [wOut] := by
          apply List.ext_getElem
          · simp [hcurLen]; omega
          · intro i hi _; have hi0 : i = 0 := by simp [hcurLen] at hi; omega
            subst hi0; simp [List.getElem_take, List.getElem_drop]
        have hfDrop : fWords.drop (n - 1 + 1) = [fWords[n]'(by omega)] := by
          apply List.ext_getElem
          · simp [hfLen]; omega
          · intro i hi _; have hi0 : i = 0 := by simp [hfLen] at hi; omega
            subst hi0; simp [List.getElem_drop, show n - 1 + 1 = n by omega]
        have hgDrop : gWords.drop (n - 1 + 1) = [gWords[n]'(by omega)] := by
          apply List.ext_getElem
          · simp [hgLen]; omega
          · intro i hi _; have hi0 : i = 0 := by simp [hgLen] at hi; omega
            subst hi0; simp [List.getElem_drop, show n - 1 + 1 = n by omega]
        have hn0 : n - (0 + 1) + 1 = n := by omega
        simp only [hn0] at hval1
        rw [htk1, hfDrop, hgDrop]
        simp only [evalWords32, LimbGrind.evalRadix, List.map, evalSignedWords32,
          Nat.mul_zero, Nat.add_zero]
        omega
      | succ m' =>
        simp only [show decide (m' + 1 = 0) = false from decide_eq_false (Nat.succ_ne_zero m'),
          Bool.false_eq_true, ↓reduceIte] at hpc1 ht11 hval1 hc1B hlk1
        subst hpc1 hlk1
        have ha0n : outPtr + BitVec.ofNat 32 (4 * (n - (m' + 2))) + 4#32 =
            outPtr + BitVec.ofNat 32 (4 * (n - (m' + 1))) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have ha1n : fPtr + BitVec.ofNat 32 (4 * (n - (m' + 2) + 1)) + 4#32 =
            fPtr + BitVec.ofNat 32 (4 * (n - (m' + 1) + 1)) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have ha2n : gPtr + BitVec.ofNat 32 (4 * (n - (m' + 2) + 1)) + 4#32 =
            gPtr + BitVec.ofNat 32 (4 * (n - (m' + 1) + 1)) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        refine eventually_trans _ _ _ _
          (ih (by omega) (by omega) d1 (cur.set (n - (m' + 2)) wOut) _ (by simp [hcurLen])
            (ha01.trans ha0n) (ha11.trans ha1n) (ha21.trans ha2n) hs01 hs11
            (by simpa using ht11) (hsp1.trans hspx) (hra1.trans hrax) hc1B hdm1W) ?_
        rintro st ⟨hpc2, ha02, hsp2, hra2, hc2B, ⟨cur', hcur'Len, hpres', hdm2, hsum2⟩, hlk2⟩
        refine .done _ ⟨hpc2, ha02, hsp2, hra2, hc2B, ⟨cur', hcur'Len,
          fun i hi => (hpres' i (by omega)).trans (List.getElem_set_ne (by omega) _), hdm2, ?_⟩, ?_⟩
        · have htkSplit : ((cur'.drop (n - (m' + 2))).take (m' + 2)) =
              wOut :: ((cur'.drop (n - (m' + 1))).take (m' + 1)) := by
            apply List.ext_getElem
            · simp [hcur'Len]; omega
            · intro i hi _; cases i with
              | zero =>
                simp only [List.getElem_take, List.getElem_drop, Nat.add_zero,
                  List.getElem_cons_zero]
                rw [hpres' (n - (m' + 2)) (by omega)]; simp
              | succ j =>
                simp only [List.getElem_take, List.getElem_drop, List.getElem_cons_succ]
                congr 1; omega
          have hfCons : fWords.drop (n - (m' + 2) + 1) =
              fWords[n - (m' + 2) + 1]'(by omega) :: fWords.drop (n - (m' + 1) + 1) := by
            apply List.ext_getElem
            · simp [hfLen]; omega
            · intro i hi _; cases i with
              | zero => simp [List.getElem_drop]
              | succ j => simp only [List.getElem_drop, List.getElem_cons_succ]; congr 1; omega
          have hgCons : gWords.drop (n - (m' + 2) + 1) =
              gWords[n - (m' + 2) + 1]'(by omega) :: gWords.drop (n - (m' + 1) + 1) := by
            apply List.ext_getElem
            · simp [hgLen]; omega
            · intro i hi _; cases i with
              | zero => simp [List.getElem_drop]
              | succ j => simp only [List.getElem_drop, List.getElem_cons_succ]; congr 1; omega
          have hfNe : fWords.drop (n - (m' + 1) + 1) ≠ [] := by
            intro h; have := congrArg List.length h; simp [hfLen] at this; omega
          have hgNe : gWords.drop (n - (m' + 1) + 1) ≠ [] := by
            intro h; have := congrArg List.length h; simp [hgLen] at this; omega
          rw [htkSplit, hfCons, hgCons, evalSignedWords32_cons_nonempty _ _ hfNe,
            evalSignedWords32_cons_nonempty _ _ hgNe]
          have hevCons : (evalWords32 (wOut :: (cur'.drop (n - (m' + 1))).take (m' + 1)) : Int) =
              (wOut.toNat : Int) + 2 ^ 32 * (evalWords32 ((cur'.drop (n - (m' + 1))).take (m' +
                1)) : Int) := by
            simp only [evalWords32, LimbGrind.evalRadix, List.map, Int.natCast_add, Int.natCast_mul]
            omega
          rw [hevCons]
          have hpow : (2 ^ (32 * (m' + 2)) : Int) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) := by
            rw [show 32 * (m' + 2) = 32 + 32 * (m' + 1) by omega, Int.pow_add]
          rw [hpow]
          have ht2x : ((dx.regs.get .t2).toNat : Int) =
              2 ^ 30 * (((dx.regs.get .t2).toNat / 2 ^ 30 : Nat) : Int) +
              (((dx.regs.get .t2).toNat % 2 ^ 30 : Nat) : Int) := by omega
          exact fg_loop_ind_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht2x hwI hval1 hsum2
        · rw [hlk2, ← ha0n, ← ha1n, ← ha2n]
          simp only [sgUpdateFgLoopLeak, List.append_assoc]
  -- Run the n loop iterations starting from rf0!
  refine eventually_trans _ _ _ _
    (hLoop n hn1 (Nat.le_refl n) { regs := rf0, dmem := d.dmem, csrs := d.csrs } oldOut _
      hoLen (by simp [hrf0E.1]) (by simp [hrf0E.2.1]) (by simp [hrf0E.2.2.1])
      hrf0E.2.2.2.1 hrf0E.2.2.2.2.1 hrf0E.2.2.2.2.2.1 hrf0E.2.2.2.2.2.2.1
      hrf0E.2.2.2.2.2.2.2.1 hrf0E.2.2.2.2.2.2.2.2.2 hmem) ?_
  rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨hpcF, ha0F, hspF, hraF, hcFB, ⟨curF, hcurFLen, _, hdmF, hsumF⟩, hlkF⟩
  dsimp only at hpcF ha0F hspF hraF hcFB hcurFLen hdmF hsumF hlkF
  subst hpcF hlkF
  -- 3. Epilogue (0x7c..0x8c): compute top word & store to out[n], ret
  refine reloc_fgEp_cont hal hfit fun rfE hrfEE => ?_
  rw [ha0F, hspF, hraF] at hrfEE
  let topW := (((dF.regs.get .t2).ushiftRight 16).ushiftRight 14) ||| (dF.regs.get .t0 <<< 2)
  obtain ⟨Ftop, hFtop, hFtopSet⟩ := wordsAt_split outPtr curF n (by omega) dF.dmem R hdmF
  refine reloc_sw_step (off := 0x88) (sz := 2) (rs1 := .a0) (rs2 := .a5) (imm := 0)
    (old := curF[n]'(by omega)) (R := Ftop) hal hfit (by omega) fg_dec_sw88
    (by rw [hrfEE.2.1]; simpa using hFtop)
    (by
      rw [hrfEE.2.1]
      simpa using isAligned_add_mul4 hoAl n)
    fun dmEnd hdmEnd => ?_
  have hdmEndW : dmEnd =⋆ wordsAt outPtr (curF.set n topW) ⋆ R := by
    apply hFtopSet; rw [hrfEE.2.1, hrfEE.1] at hdmEnd; simpa [topW] using hdmEnd
  refine reloc_ret_step (off := 0x8a) (sz := 2) hal hfit (by omega) fg_dec_ret8a ?_
  have hSfull : ((rf0.get .t2).toNat : Int) + 2 ^ 32 * (rf0.get .t0).toInt +
      2 ^ 32 * (u.toInt * evalSignedWords32 (fWords.drop 1) +
                v.toInt * evalSignedWords32 (gWords.drop 1)) =
      u.toInt * evalSignedWords32 fWords + v.toInt * evalSignedWords32 gWords := by
    have hfC : fWords = (fWords[0]'(by omega)) :: fWords.drop 1 := by
      cases fWords with | nil => simp at hfLen | cons _ _ => rfl
    have hgC : gWords = (gWords[0]'(by omega)) :: gWords.drop 1 := by
      cases gWords with | nil => simp at hgLen | cons _ _ => rfl
    have hfNe : fWords.drop 1 ≠ [] := by
      intro h; have := congrArg List.length h; simp [hfLen] at this; omega
    have hgNe : gWords.drop 1 ≠ [] := by
      intro h; have := congrArg List.length h; simp [hgLen] at this; omega
    have hfE := congrArg evalSignedWords32 hfC
    rw [evalSignedWords32_cons_nonempty _ _ hfNe] at hfE
    have hgE := congrArg evalSignedWords32 hgC
    rw [evalSignedWords32_cons_nonempty _ _ hgNe] at hgE
    rw [hfE, hgE]
    exact fg_sfull_alg _ _ _ _ _ _ _ _ hrf0E.2.2.2.2.2.2.2.2.1
  simp only [Nat.sub_self, Nat.zero_add, List.drop_zero] at hsumF
  have hFullSum : 2 ^ 30 * ((evalWords32 (curF.take n) : Int) +
      2 ^ (32 * n) * ((((dF.regs.get .t2).toNat / 2 ^ 30 : Nat) : Int) +
        4 * (dF.regs.get .t0).toInt)) + ((rf0.get .t2).toNat % 2 ^ 30 : Int) =
      u.toInt * evalSignedWords32 fWords + v.toInt * evalSignedWords32 gWords := by
    rw [← hSfull]; exact hsumF
  have hmod0 : ((rf0.get .t2).toNat % 2 ^ 30 : Int) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    have hlt : (rf0.get .t2).toNat % 2 ^ 30 < 2 ^ 30 := Nat.mod_lt _ (by decide)
    omega
  have hDivEq : (evalWords32 (curF.take n) : Int) +
      2 ^ (32 * n) * ((((dF.regs.get .t2).toNat / 2 ^ 30 : Nat) : Int) +
        4 * (dF.regs.get .t0).toInt) =
      (u.toInt * evalSignedWords32 fWords + v.toInt * evalSignedWords32 gWords) / 2 ^ 30 := by
    obtain ⟨q, hq⟩ := hdvd
    have hqE : (2 ^ 30 * q) / 2 ^ 30 = q := Int.mul_ediv_cancel_left q (by decide)
    rw [hq, hqE]; rw [hq, hmod0] at hFullSum; omega
  have hTopBound : -2 ^ 29 ≤ (dF.regs.get .t0).toInt ∧ (dF.regs.get .t0).toInt < 2 ^ 29 := by
    have hlo0 : 0 ≤ (evalWords32 (curF.take n) : Int) := Int.natCast_nonneg _
    have hloLt : (evalWords32 (curF.take n) : Int) < 2 ^ (32 * n) := by
      have : ∀ (xs : List (BitVec 32)), evalWords32 xs < 2 ^ (32 * xs.length) := by
        intro xs; induction xs with
        | nil => simp [evalWords32, LimbGrind.evalRadix]
        | cons w ws ih =>
          simp only [evalWords32] at ih
          simp only [evalWords32, LimbGrind.evalRadix, List.map, List.length_cons]
          have hw := w.isLt
          have hp : 2 ^ (32 * (ws.length + 1)) = 2 ^ 32 * 2 ^ (32 * ws.length) := by
            rw [show 32 * (ws.length + 1) = 32 + 32 * ws.length by omega, Nat.pow_add]
          omega
      have h1 := this (curF.take n)
      have h2 : (curF.take n).length = n := by simp [hcurFLen]
      rw [h2] at h1
      exact Int.ofNat_lt.mpr h1
    have hpowPos : (0 : Int) < 2 ^ (32 * n) := by
      have : (0 : Nat) < 2 ^ (32 * n) := Nat.pow_pos (by decide)
      exact Int.ofNat_lt.mpr this
    have h31 : (2 ^ (32 * n + 31) : Int) = 2 ^ (32 * n) * 2 ^ 31 := Int.pow_add 2 (32 * n) 31
    have hqLt : (((dF.regs.get .t2).toNat / 2 ^ 30 : Nat) : Int) < 4 := by
      have hNat : (dF.regs.get .t2).toNat / 2 ^ 30 < 4 := by
        have hlt : (dF.regs.get .t2).toNat < 2 ^ 32 := (dF.regs.get .t2).isLt
        exact Nat.div_lt_of_lt_mul hlt
      exact Int.ofNat_lt.mpr hNat
    have hqGe : (0 : Int) ≤ (((dF.regs.get .t2).toNat / 2 ^ 30 : Nat) : Int) := Int.natCast_nonneg _
    have hHi : (dF.regs.get .t0).toInt < 2 ^ 29 := Classical.byContradiction fun hge => by
      have h1 : 2 ^ (32 * n) * (2 ^ 31 : Int) ≤
          2 ^ (32 * n) * ((((dF.regs.get .t2).toNat / 2 ^ 30 : Nat) : Int) +
            4 * (dF.regs.get .t0).toInt) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hpowPos)
      omega
    have hLo : -2 ^ 29 ≤ (dF.regs.get .t0).toInt := Classical.byContradiction fun hlt => by
      have h1 : 2 ^ (32 * n) * ((((dF.regs.get .t2).toNat / 2 ^ 30 : Nat) : Int) +
        4 * (dF.regs.get .t0).toInt) ≤
          2 ^ (32 * n) * (-(2 ^ 31 : Int) - 1) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hpowPos)
      have h2 : 2 ^ (32 * n) * (-(2 ^ 31 : Int) - 1) + 2 ^ (32 * n) =
        -(2 ^ (32 * n) * (2 ^ 31 : Int)) := by
        rw [Int.mul_sub, Int.mul_one, Int.mul_neg, Int.sub_add_cancel]
      omega
    exact ⟨hLo, hHi⟩
  have hTopI := s32_srli16_14_or_slli2_toInt (dF.regs.get .t2) (dF.regs.get .t0) hTopBound
  have hSignedOut : evalSignedWords32 (curF.set n topW) =
      (evalWords32 (curF.take n) : Int) + 2 ^ (32 * n) * topW.toInt := by
    have hgen : ∀ (xs : List (BitVec 32)) (w : BitVec 32),
        evalSignedWords32 (xs ++ [w]) = (evalWords32 xs : Int) + 2 ^ (32 * xs.length) * w.toInt :=
          by
      intro xs w; induction xs with
      | nil => simp [evalSignedWords32, evalWords32, LimbGrind.evalRadix]
      | cons a tl ih =>
        have hne : tl ++ [w] ≠ [] := by simp
        rw [List.cons_append, evalSignedWords32_cons_nonempty _ _ hne, ih]
        simp only [evalWords32, LimbGrind.evalRadix, List.map, List.length_cons,
          Int.natCast_add, Int.natCast_mul]
        have hp : (2 ^ (32 * (tl.length + 1)) : Int) = 2 ^ 32 * 2 ^ (32 * tl.length) := by
          rw [show 32 * (tl.length + 1) = 32 + 32 * tl.length by omega, Int.pow_add]
        rw [hp]
        exact fg_evalSigned_cons_alg _ _ _ _
    have heq : curF.set n topW = curF.take n ++ [topW] := by
      apply List.ext_getElem
      · simp [hcurFLen]
      · intro i hi _; by_cases hlt : i < n
        · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by simp [hcurFLen]; omega),
            List.getElem_take]
        · have hiEq : i = n := by simp [hcurFLen] at hi; omega
          subst hiEq; rw [List.getElem_set_self, List.getElem_append_right (by simp [hcurFLen])]
          simp [hcurFLen]
    rw [heq, hgen, show (curF.take n).length = n by simp [hcurFLen]]
  have hExactDiv : evalSignedWords32 (curF.set n topW) =
      (u.toInt * evalSignedWords32 fWords + v.toInt * evalSignedWords32 gWords) / 2 ^ 30 := by
    rw [hSignedOut, hTopI]; exact hDivEq
  refine .done _ ⟨by rw [hrfEE.2.2.2], hrfEE.2.2.1, hrfEE.2.2.2,
    ⟨curF.set n topW, by simp [hcurFLen], hExactDiv, hdmEndW⟩, ?_⟩
  rw [ha1, ha2_1, hrfEE.2.1, hrfEE.2.2.2]
  have hz0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  simp only [sgUpdateFgC0Leak, fgProOps, fgProA, fgProB, fgEpOps, aluBlockLeak, hz0, Nat.sub_self,
    Nat.mul_zero, Nat.zero_add, BitVec.add_zero, List.append_assoc, List.cons_append,
      List.nil_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
