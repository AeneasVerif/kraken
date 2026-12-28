/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.StepKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Verified SafeGCD `sg_update_fg` & `sg_update_fg_pair` (`P256.PhaseB.UpdateFg`)

Native `byteStepCTPure` (`CtProfile.bao1x`) + `SeparationMem` (`wordsAt`) machine-code proofs
directly over `phaseBTextImg`:
1. `sg_update_fg_spec` (`0x03c0..0x0460`): shrinking-limb `(u*f + v*g) >> 30` (used at `.Lsg_last`).
2. `sg_update_fg_pair_spec` (`0x0460..0x05f4`): fused shrinking-limb `(f_new, g_new)` update.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Shared Multi-Limb Shift-Right-30 Telescoping Lemmas -/

theorem evalWords32_take_succ (ws : List (BitVec 32)) {j : Nat} (hj : j < ws.length) :
    evalWords32 (ws.take (j + 1)) = evalWords32 (ws.take j) + 2 ^ (32 * j) * ws[j].toNat := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    evalWords32_append, List.length_take_of_le (Nat.le_of_lt hj),
    evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]

theorem evalSigned32_take_succ (ws : List (BitVec 32)) {n : Nat} (hn : n < ws.length) :
    evalSigned32 (ws.take (n + 1)) =
      (evalWords32 (ws.take n) : Int) + (2 ^ (32 * n) : Int) * ws[n].toInt := by
  rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some,
    evalSigned32_append_nonempty _ _ (by simp), List.length_take_of_le (Nat.le_of_lt hn),
    evalSigned32_singleton]

theorem fg_limb0_div30 {u v : BitVec 32} {fWs gWs : List (BitVec 32)} {n : Nat}
    (hfL : n < fWs.length) (hgL : n < gWs.length)
    (hdvd : (2 ^ 30 : Int) ∣
      (u.toInt * evalSigned32 (fWs.take (n + 1)) + v.toInt * evalSigned32 (gWs.take (n + 1)))) :
    (u * fWs[0]'(by omega) + v * gWs[0]'(by omega)).toNat % 2 ^ 30 = 0 := by
  have hmod : ∀ (ws : List (BitVec 32)) (hws : n < ws.length),
      evalSigned32 (ws.take (n + 1)) % (2 ^ 32 : Int) = ((ws[0]'(by omega)).toNat : Int) := by
    intro ws hws
    have hne : ws.take (n + 1) ≠ [] := by
      cases ws with | nil => simp at hws | cons _ _ => simp
    have h := evalSigned32_mod_pow32 (ws.take (n + 1)) hne
    have hhd : (ws.take (n + 1)).head hne = ws[0]'(by omega) := by
      cases ws with | nil => simp at hws | cons _ _ => rfl
    rwa [hhd] at h
  have h30 : (u.toInt * evalSigned32 (fWs.take (n + 1)) +
      v.toInt * evalSigned32 (gWs.take (n + 1))) % (2 ^ 30 : Int) = 0 :=
    Int.emod_eq_zero_of_dvd hdvd
  have hdvd30 : (2 ^ 30 : Int) ∣ (2 ^ 32 : Int) := ⟨4, by decide⟩
  have hModEq : ((u * fWs[0] + v * gWs[0]).toNat : Int) % (2 ^ 30 : Int) =
      (u.toInt * evalSigned32 (fWs.take (n + 1)) +
        v.toInt * evalSigned32 (gWs.take (n + 1))) % (2 ^ 30 : Int) := by
    have h32 : ((u * fWs[0] + v * gWs[0]).toNat : Int) =
        (u.toInt * (fWs[0].toNat : Int) + v.toInt * (gWs[0].toNat : Int)) % (2 ^ 32 : Int) := by
      have hm1 := bv32_mul_mulhsu_exact u fWs[0]
      have hm2 := bv32_mul_mulhsu_exact v gWs[0]
      have ha := u32_add_carry_spec (v * gWs[0]) (u * fWs[0])
      rw [BitVec.add_comm] at ha
      have hlt := (u * fWs[0] + v * gWs[0]).isLt
      have hdiff : u.toInt * (fWs[0].toNat : Int) + v.toInt * (gWs[0].toNat : Int) =
          ((u * fWs[0] + v * gWs[0]).toNat : Int) + (2 ^ 32 : Int) *
            (((u.signExtend 64 * (fWs[0]'(by omega)).zeroExtend 64).extractLsb' 32 32).toInt +
             ((v.signExtend 64 * (gWs[0]'(by omega)).zeroExtend 64).extractLsb' 32 32).toInt +
             ((if (u * fWs[0] + v * gWs[0]).ult (v * gWs[0]) then 1#32 else 0#32).toNat : Int))
               := by
        omega
      rw [hdiff, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)]
    rw [h32, Int.emod_emod_of_dvd _ hdvd30, Int.add_emod, Int.mul_emod,
      ← hmod fWs hfL, Int.emod_emod_of_dvd _ hdvd30, ← Int.mul_emod,
      Int.mul_emod v.toInt, ← hmod gWs hgL, Int.emod_emod_of_dvd _ hdvd30,
      ← Int.mul_emod, ← Int.add_emod]
  rw [h30] at hModEq
  omega

theorem fg_step_telescope {u v : BitVec 32} {fWs gWs outWs : List (BitVec 32)}
    {j : Nat} {loPrev cPrev loCur cCur : BitVec 32}
    (hfJ : j + 1 < fWs.length) (hgJ : j + 1 < gWs.length) (hoJ : j < outWs.length)
    (hInv : (2 ^ 30 : Int) * (evalWords32 (outWs.take j) : Int) +
      (2 ^ (32 * j) : Int) * ((2 ^ 30 : Int) * (loPrev.toNat / 2 ^ 30 : Int) +
        (2 ^ 32 : Int) * cPrev.toInt) =
      u.toInt * (evalWords32 (fWs.take (j + 1)) : Int) +
        v.toInt * (evalWords32 (gWs.take (j + 1)) : Int))
    (hMac : (loCur.toNat : Int) + (2 ^ 32 : Int) * cCur.toInt =
      u.toInt * (fWs[j + 1].toNat : Int) + v.toInt * (gWs[j + 1].toNat : Int) + cPrev.toInt) :
    let w := ((loPrev >>> 16) >>> 14) ||| (loCur <<< 2)
    (2 ^ 30 : Int) * (evalWords32 ((outWs.set j w).take (j + 1)) : Int) +
      (2 ^ (32 * (j + 1)) : Int) * ((2 ^ 30 : Int) * (loCur.toNat / 2 ^ 30 : Int) +
        (2 ^ 32 : Int) * cCur.toInt) =
      u.toInt * (evalWords32 (fWs.take (j + 2)) : Int) +
        v.toInt * (evalWords32 (gWs.take (j + 2)) : Int) := by
  dsimp only
  let w := ((loPrev >>> 16) >>> 14) ||| (loCur <<< 2)
  have hw := shift30_limb_combine_u loPrev loCur
  have htakeEq : (outWs.set j w).take j = outWs.take j := by
    apply List.ext_getElem (by simp)
    intro k hk _
    simp only [List.getElem_take, List.getElem_set_ne (show j ≠ k by
      simp at hk
      omega)]
  have hoSucc : evalWords32 ((outWs.set j w).take (j + 1)) =
      evalWords32 (outWs.take j) + 2 ^ (32 * j) * w.toNat := by
    rw [evalWords32_take_succ _ (by simp [hoJ]), htakeEq, List.getElem_set_self (by simp [hoJ])]
  have hfSucc := evalWords32_take_succ fWs hfJ
  have hgSucc := evalWords32_take_succ gWs hgJ
  have hpow : (2 : Int) ^ (32 * (j + 1)) = (2 : Int) ^ (32 * j) * (2 ^ 32 : Int) := by
    rw [Nat.mul_add, Nat.mul_one, Int.pow_add]
  have hsplit : (loCur.toNat : Int) =
      (loCur.toNat % 2 ^ 30 : Int) + (2 ^ 30 : Int) * (loCur.toNat / 2 ^ 30 : Int) := by omega
  have hwI : (2 ^ 30 : Int) * (w.toNat : Int) =
      (2 ^ 30 : Int) * (loPrev.toNat / 2 ^ 30 : Int) +
        (2 ^ 32 : Int) * (loCur.toNat % 2 ^ 30 : Int) := by
    have : (w.toNat : Int) = (loPrev.toNat / 2 ^ 30 : Int) + 4 * (loCur.toNat % 2 ^ 30 : Int) := by
      exact_mod_cast hw
    omega
  rw [hoSucc, hfSucc, hgSucc]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
    show ((2 : Nat) : Int) = 2 from rfl] at hInv ⊢
  rw [hpow]
  grind

theorem shift30_limb_combine_s_wide (lo hi : BitVec 32)
    (hloB : -(2 ^ 29 : Int) ≤ hi.toInt) (hhiB : hi.toInt < 2 ^ 29) :
    (((lo >>> 16) >>> 14) ||| (hi <<< 2)).toInt =
      (lo.toNat / 2 ^ 30 : Int) + 4 * hi.toInt := by
  have hlo := lo.isLt
  have hhiLt := hi.isLt
  have hu := shift30_limb_combine_u lo hi
  have hhiCond := BitVec.toInt_eq_toNat_cond hi
  rw [BitVec.toInt_eq_toNat_cond, hu]
  split at hhiCond
  · split <;> omega
  · split <;> omega

theorem fg_final_telescope {u v : BitVec 32} {fWs gWs outWs : List (BitVec 32)}
    {n : Nat} {loPrev cPrev loN cN : BitVec 32}
    (hn1 : 1 ≤ n) (hfN : n < fWs.length) (hgN : n < gWs.length) (hoN : n < outWs.length)
    (hInv : (2 ^ 30 : Int) * (evalWords32 (outWs.take (n - 1)) : Int) +
      (2 ^ (32 * (n - 1)) : Int) * ((2 ^ 30 : Int) * (loPrev.toNat / 2 ^ 30 : Int) +
        (2 ^ 32 : Int) * cPrev.toInt) =
      u.toInt * (evalWords32 (fWs.take n) : Int) +
        v.toInt * (evalWords32 (gWs.take n) : Int))
    (hMac : (loN.toNat : Int) + (2 ^ 32 : Int) * cN.toInt =
      u.toInt * fWs[n].toInt + v.toInt * gWs[n].toInt + cPrev.toInt)
    (hBound : ((u.toInt * evalSigned32 (fWs.take (n + 1)) +
      v.toInt * evalSigned32 (gWs.take (n + 1))) / 2 ^ 30).natAbs < 2 ^ (32 * (n + 1) - 1)) :
    let w1 := ((loPrev >>> 16) >>> 14) ||| (loN <<< 2)
    let w2 := ((loN >>> 16) >>> 14) ||| (cN <<< 2)
    let out' := (outWs.set (n - 1) w1).set n w2
    evalSigned32 (out'.take (n + 1)) =
      (u.toInt * evalSigned32 (fWs.take (n + 1)) + v.toInt * evalSigned32 (gWs.take (n + 1))) /
        2 ^ 30 := by
  dsimp only
  let w1 := ((loPrev >>> 16) >>> 14) ||| (loN <<< 2)
  let w2 := ((loN >>> 16) >>> 14) ||| (cN <<< 2)
  let out1 := outWs.set (n - 1) w1
  let out2 := out1.set n w2
  have hw1 := shift30_limb_combine_u loPrev loN
  have htake1 : out1.take (n - 1) = outWs.take (n - 1) := by
    apply List.ext_getElem (by simp [out1])
    intro k hk _
    simp only [out1, List.getElem_take, List.getElem_set_ne (show n - 1 ≠ k by
      simp at hk
      omega)]
  have htake2 : out2.take n = out1.take n := by
    apply List.ext_getElem (by simp [out2])
    intro k hk _
    simp only [out2, List.getElem_take, List.getElem_set_ne (show n ≠ k by
      simp at hk
      omega)]
  have hoN_val : evalWords32 (out1.take n) =
      evalWords32 (outWs.take (n - 1)) + 2 ^ (32 * (n - 1)) * w1.toNat := by
    have hnEq : (n - 1) + 1 = n := by omega
    conv =>
      lhs
      rw [← hnEq]
    rw [evalWords32_take_succ out1 (by
      rw [List.length_set]
      omega), htake1,
      List.getElem_set_self (by
        rw [List.length_set]
        omega)]
  have hpowN : (2 : Int) ^ (32 * n) = (2 : Int) ^ (32 * (n - 1)) * (2 ^ 32 : Int) := by
    rw [show 32 * n = 32 * (n - 1) + 32 by omega, Int.pow_add]
  have htot : (2 ^ 30 : Int) * ((evalWords32 (out1.take n) : Int) +
      (2 ^ (32 * n) : Int) * ((loN.toNat / 2 ^ 30 : Int) + 4 * cN.toInt)) =
      u.toInt * evalSigned32 (fWs.take (n + 1)) + v.toInt * evalSigned32 (gWs.take (n + 1)) := by
    rw [evalSigned32_take_succ fWs hfN, evalSigned32_take_succ gWs hgN, hoN_val]
    have hsplit : (loN.toNat : Int) =
        (loN.toNat % 2 ^ 30 : Int) + (2 ^ 30 : Int) * (loN.toNat / 2 ^ 30 : Int) := by omega
    have hw1I : (2 ^ 30 : Int) * (w1.toNat : Int) =
        (2 ^ 30 : Int) * (loPrev.toNat / 2 ^ 30 : Int) +
          (2 ^ 32 : Int) * (loN.toNat % 2 ^ 30 : Int) := by
      have : (w1.toNat : Int) = (loPrev.toNat / 2 ^ 30 : Int) + 4 * (loN.toNat % 2 ^ 30 : Int) := by
        exact_mod_cast hw1
      omega
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl] at hInv ⊢
    rw [hpowN]
    grind
  have hq : (evalWords32 (out1.take n) : Int) +
      (2 ^ (32 * n) : Int) * ((loN.toNat / 2 ^ 30 : Int) + 4 * cN.toInt) =
      (u.toInt * evalSigned32 (fWs.take (n + 1)) + v.toInt * evalSigned32 (gWs.take (n + 1))) /
        2 ^ 30 := by
    rw [← htot, Int.mul_ediv_cancel_left _ (by decide)]
  have hcN_bounds : -(2 ^ 29 : Int) ≤ cN.toInt ∧ cN.toInt < 2 ^ 29 := by
    have hloLt : (evalWords32 (out1.take n) : Int) < (2 : Int) ^ (32 * n) := by
      have h := evalWords32_lt_pow (out1.take n)
      rw [List.length_take_of_le (by
        simp [out1]
        omega)] at h
      exact_mod_cast h
    have hloNn : (0 : Int) ≤ (evalWords32 (out1.take n) : Int) := Int.natCast_nonneg _
    have hpowCap : (2 : Int) ^ (32 * (n + 1) - 1) = (2 : Int) ^ (32 * n) * (2 ^ 31 : Int) := by
      rw [show 32 * (n + 1) - 1 = 32 * n + 31 by omega, Int.pow_add]
    have hdivLt : (loN.toNat / 2 ^ 30 : Int) < 4 ∧ 0 ≤ (loN.toNat / 2 ^ 30 : Int) := by
      have := loN.isLt
      omega
    have h2pos : (0 : Int) < (2 : Int) ^ (32 * n) := Int.pow_pos (by decide)
    have hBoundI : (((u.toInt * evalSigned32 (fWs.take (n + 1)) +
        v.toInt * evalSigned32 (gWs.take (n + 1))) / 2 ^ 30).natAbs : Int) <
        (2 : Int) ^ (32 * (n + 1) - 1) := by exact_mod_cast hBound
    have hB : -((2 : Int) ^ (32 * n) * (2 ^ 31 : Int)) <
        (evalWords32 (out1.take n) : Int) +
          (2 ^ (32 * n) : Int) * ((loN.toNat / 2 ^ 30 : Int) + 4 * cN.toInt) ∧
        (evalWords32 (out1.take n) : Int) +
          (2 ^ (32 * n) : Int) * ((loN.toNat / 2 ^ 30 : Int) + 4 * cN.toInt) <
        (2 : Int) ^ (32 * n) * (2 ^ 31 : Int) := by
      rw [hq, ← hpowCap]
      omega
    have htop1 : (loN.toNat / 2 ^ 30 : Int) + 4 * cN.toInt < (2 ^ 31 : Int) :=
      Classical.byContradiction fun hge => by
        have h1 : (2 : Int) ^ (32 * n) * (2 ^ 31 : Int) ≤
            (2 : Int) ^ (32 * n) * ((loN.toNat / 2 ^ 30 : Int) + 4 * cN.toInt) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt h2pos)
        omega
    have htop2 : -((2 ^ 31 : Int)) ≤ (loN.toNat / 2 ^ 30 : Int) + 4 * cN.toInt :=
      Classical.byContradiction fun hlt => by
        have h1 : (2 : Int) ^ (32 * n) * ((loN.toNat / 2 ^ 30 : Int) + 4 * cN.toInt) ≤
            (2 : Int) ^ (32 * n) * (-((2 ^ 31 : Int)) - 1) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt h2pos)
        grind
    omega
  have hw2 := shift30_limb_combine_s_wide loN cN hcN_bounds.1 hcN_bounds.2
  rw [evalSigned32_take_succ out2 (by
    rw [List.length_set, List.length_set]
    omega),
    htake2, List.getElem_set_self (by
      rw [List.length_set, List.length_set]
      omega),
    hw2, hq]

/-! ## 2. `sg_update_fg` (`0x03c0..0x0460`) -/

noncomputable def fgPrologueA : List (Nat × Instr) := [
  (4, ⟨.MUL .x7 .x8 .x13⟩),
  (4, ⟨.MULHSU .x3 .x8 .x13⟩),
  (4, ⟨.MUL .x13 .x9 .x14⟩),
  (4, ⟨.MULHSU .x4 .x9 .x14⟩),
  (2, ⟨.ADD .x7 .x7 .x13⟩),
  (2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)
]

noncomputable def fgPrologueB : List (Nat × Instr) := [
  (4, ⟨.SLTU .x13 .x7 .x13⟩),
  (2, ⟨.ADDI .x12 .x12 (.int64 4)⟩),
  (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩),
  (4, ⟨.ADD .x5 .x3 .x4⟩),
  (4, ⟨.ADD .x5 .x5 .x13⟩)
]

noncomputable def fgMidUAlu : List (Nat × Instr) := [
  (4, ⟨.MULHSU .x3 .x8 .x13⟩),
  (4, ⟨.MUL .x13 .x9 .x14⟩),
  (4, ⟨.MULHSU .x4 .x9 .x14⟩)
]

noncomputable def fgMidSAlu : List (Nat × Instr) := [
  (4, ⟨.MULH .x3 .x8 .x13⟩),
  (4, ⟨.MUL .x13 .x9 .x14⟩),
  (4, ⟨.MULH .x4 .x9 .x14⟩)
]

noncomputable def fgJoinA : List (Nat × Instr) := [
  (2, ⟨.ADD .x15 .x15 .x13⟩),
  (2, ⟨.ADDI .x11 .x11 (.int64 4)⟩),
  (4, ⟨.SLTU .x13 .x15 .x13⟩),
  (2, ⟨.ADD .x15 .x15 .x5⟩),
  (2, ⟨.ADDI .x12 .x12 (.int64 4)⟩),
  (4, ⟨.SLTU .x14 .x15 .x5⟩),
  (4, ⟨.SRAI .x5 .x5 31⟩)
]

noncomputable def fgJoinB : List (Nat × Instr) := [
  (2, ⟨.ADD .x3 .x3 .x4⟩),
  (2, ⟨.ADD .x5 .x5 .x3⟩),
  (2, ⟨.ADD .x5 .x5 .x13⟩),
  (2, ⟨.ADD .x5 .x5 .x14⟩),
  (4, ⟨.SRLI .x7 .x7 16⟩),
  (4, ⟨.SRLI .x7 .x7 14⟩),
  (4, ⟨.SLLI .x13 .x15 2⟩),
  (4, ⟨.OR .x7 .x7 .x13⟩)
]

noncomputable def fgJoinPostSwAlu : List (Nat × Instr) := [
  (2, ⟨.ADD .x7 .x0 .x15⟩),
  (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩),
  (4, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)
]

noncomputable def fgEpilogueAlu : List (Nat × Instr) := [
  (4, ⟨.SRLI .x15 .x7 16⟩),
  (4, ⟨.SRLI .x15 .x15 14⟩),
  (4, ⟨.SLLI .x5 .x5 2⟩),
  (4, ⟨.OR .x15 .x15 .x5⟩)
]

noncomputable def sgUpdateFgLoopLeak (outPtr fPtr gPtr : BitVec 32)
    (j rem : Nat) : LeakTrace 32 :=
  let head : LeakTrace 32 :=
    [.fetch 0x03e8#32 2, .load (fPtr + BitVec.ofNat 32 (4 * j)) .W32,
     .fetch 0x03ea#32 2, .load (gPtr + BitVec.ofNat 32 (4 * j)) .W32,
     .fetch 0x03ec#32 4]
  let join : LeakTrace 32 :=
    aluBlockLeak 0x0400 fgJoinA ++ aluBlockLeak 0x0414 fgJoinB ++
    [.fetch 0x042c#32 4, .store (outPtr + BitVec.ofNat 32 (4 * (j - 1))) .W32] ++
    aluBlockLeak 0x0430 fgJoinPostSwAlu
  match rem with
  | 0 =>
    head ++ [.fetch 0x03f0#32 4, .branch true] ++
    aluBlockLeak 0x0450 fgMidSAlu ++ [.fetch 0x045c#32 4, .jump] ++
    join ++ [.fetch 0x0438#32 4, .branch false]
  | m + 1 =>
    head ++ [.fetch 0x03f0#32 4, .branch false] ++
    aluBlockLeak 0x03f4 fgMidUAlu ++
    join ++ [.fetch 0x0438#32 4, .branch true] ++
    sgUpdateFgLoopLeak outPtr fPtr gPtr (j + 1) m

/-- Public-only CT leak trace of `sg_update_fg` (`0x03c0..0x0460`). -/
noncomputable def sgUpdateFgLeak (outPtr fPtr gPtr : BitVec 32) (n : Nat)
    (retPc : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x03c0#32 2, .load (fPtr + 0#32) .W32,
   .fetch 0x03c2#32 2, .load (gPtr + 0#32) .W32] ++
  aluBlockLeak 0x03c4 fgPrologueA ++ aluBlockLeak 0x03d8 fgPrologueB ++
  sgUpdateFgLoopLeak outPtr fPtr gPtr 1 (n - 1) ++
  aluBlockLeak 0x043c fgEpilogueAlu ++
  [.fetch 0x044c#32 2, .store (outPtr + BitVec.ofNat 32 (4 * n)) .W32,
   .fetch 0x044e#32 2, .jalr retPc]

theorem bv32_add_neg1_eq {m : Nat} (hm1 : m ≠ 0) (hm8 : m ≤ 8) :
    BitVec.ofNat 32 m + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (m - 1) := by
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem fg_bge_dec_spec {rem : Nat} (hrem : rem ≤ 8) :
    (!((BitVec.ofNat 32 rem + (-1 : Int64).toBitVec.setWidth 32).slt 0#32)) = decide (rem ≠ 0) := by
  rcases (by omega : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨
    rem = 5 ∨ rem = 6 ∨ rem = 7 ∨ rem = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem fg_join_spec {d : MachineData 32} {tr : LeakTrace 32}
    {outPtr fPtr gPtr u v p1 p2 h1 h2 loPrev cPrev retPc : BitVec 32}
    {j rem : Nat} {oWs fWs gWs : List (BitVec 32)} {R : Mem 32 → Prop}
    (hj1 : 1 ≤ j) (hj9 : j ≤ 8) (hrem8 : rem ≤ 8) (hoL : oWs.length = 9)
    (hoAl : outPtr.toNat % 4 = 0)
    (ha0 : d.regs.get .x10 = outPtr + BitVec.ofNat 32 (4 * (j - 1)))
    (ha1 : d.regs.get .x11 = fPtr + BitVec.ofNat 32 (4 * j))
    (ha2 : d.regs.get .x12 = gPtr + BitVec.ofNat 32 (4 * j))
    (hs0 : d.regs.get .x8 = u) (hs1 : d.regs.get .x9 = v) (hra : d.regs.get .x1 = retPc)
    (ht1 : d.regs.get .x6 = BitVec.ofNat 32 rem)
    (ht2 : d.regs.get .x7 = loPrev) (ht0 : d.regs.get .x5 = cPrev)
    (ha5 : d.regs.get .x15 = p1) (ha3 : d.regs.get .x13 = p2)
    (hgp : d.regs.get .x3 = h1) (htp : d.regs.get .x4 = h2)
    (hmem : d.dmem =⋆ wordsAt outPtr oWs ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    let loCur := p1 + p2 + cPrev
    let cCur := cPrev.sshiftRight 31 + (h1 + h2) +
      (if (p1 + p2).ult p2 then 1#32 else 0#32) + (if loCur.ult cPrev then 1#32 else 0#32)
    let w := ((loPrev >>> 16) >>> 14) ||| (loCur <<< 2)
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofNat (if rem = 0 then 0x043c else 0x03e8) ∧
        (st.ms.data.dmem =⋆ wordsAt outPtr (oWs.set (j - 1) w) ⋆ wordsAt fPtr fWs ⋆
          wordsAt gPtr gWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) ∧
        st.ms.data.regs.get .x10 = outPtr + BitVec.ofNat 32 (4 * j) ∧
        st.ms.data.regs.get .x11 = fPtr + BitVec.ofNat 32 (4 * (j + 1)) ∧
        st.ms.data.regs.get .x12 = gPtr + BitVec.ofNat 32 (4 * (j + 1)) ∧
        st.ms.data.regs.get .x8 = u ∧ st.ms.data.regs.get .x9 = v ∧
        st.ms.data.regs.get .x1 = retPc ∧ st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
        st.ms.data.regs.get .x7 = loCur ∧ st.ms.data.regs.get .x5 = cCur ∧
        (rem ≠ 0 → st.ms.data.regs.get .x6 = BitVec.ofNat 32 (rem - 1)) ∧
        st.leak = tr ++ aluBlockLeak 0x0400 fgJoinA ++ aluBlockLeak 0x0414 fgJoinB ++
          [.fetch 0x042c#32 4, .store (outPtr + BitVec.ofNat 32 (4 * (j - 1))) .W32] ++
          aluBlockLeak 0x0430 fgJoinPostSwAlu ++
          [.fetch 0x0438#32 4, .branch (decide (rem ≠ 0))])
      ⟨⟨d, Int64.ofNat 0x0400⟩, tr⟩ := by
  dsimp only
  have hro : RodataInv d.dmem :=
    ⟨wordsAt outPtr oWs ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆ R,
      fperm% hmem⟩
  have h4 : ∀ (a : BitVec 32) (k : Nat),
      a + BitVec.ofNat 32 (4 * k) + (4 : Int64).toBitVec.setWidth 32 =
        a + BitVec.ofNat 32 (4 * (k + 1)) := fun a k => by
    rw [show ((4 : Int64).toBitVec.setWidth 32) = BitVec.ofNat 32 4 by decide,
      BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * k + 4 = 4 * (k + 1) by omega]
  refine aluBlockPure_sound (block := fgJoinA) hro (by decide) ?_
  have hbA : blockBytes fgJoinA = 20 := by decide
  rw [hbA]
  generalize hrfAEq : evalAluBlock 0x0400 fgJoinA d.regs = rfA
  have hrfA :
      rfA.get .x10 = outPtr + BitVec.ofNat 32 (4 * (j - 1)) ∧
      rfA.get .x11 = fPtr + BitVec.ofNat 32 (4 * (j + 1)) ∧
      rfA.get .x12 = gPtr + BitVec.ofNat 32 (4 * (j + 1)) ∧
      rfA.get .x8 = u ∧ rfA.get .x9 = v ∧ rfA.get .x1 = retPc ∧
      rfA.get .x2 = d.regs.get .x2 ∧ rfA.get .x6 = BitVec.ofNat 32 rem ∧
      rfA.get .x7 = loPrev ∧ rfA.get .x3 = h1 ∧ rfA.get .x4 = h2 ∧
      rfA.get .x15 = p1 + p2 + cPrev ∧
      rfA.get .x13 = (if (p1 + p2).ult p2 then 1#32 else 0#32) ∧
      rfA.get .x14 = (if (p1 + p2 + cPrev).ult cPrev then 1#32 else 0#32) ∧
      rfA.get .x5 = cPrev.sshiftRight 31 := by
    subst hrfAEq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rf_norm [fgJoinA, ha0]
    · rf_norm [fgJoinA, ha1]
      exact h4 fPtr j
    · rf_norm [fgJoinA, ha2]
      exact h4 gPtr j
    · rf_norm [fgJoinA, hs0]
    · rf_norm [fgJoinA, hs1]
    · rf_norm [fgJoinA, hra]
    · rf_norm [fgJoinA]
    · rf_norm [fgJoinA, ht1]
    · rf_norm [fgJoinA, ht2]
    · rf_norm [fgJoinA, hgp]
    · rf_norm [fgJoinA, htp]
    · rf_norm [fgJoinA, ha5, ha3, ht0]
    · rf_norm [fgJoinA, ha5, ha3]
    · rf_norm [fgJoinA, ha5, ha3, ht0]
    · rf_norm [fgJoinA, ht0]
  clear hrfAEq
  refine aluBlockPure_sound (block := fgJoinB) hro (by decide) ?_
  have hbB : blockBytes fgJoinB = 24 := by decide
  rw [hbB]
  generalize hrfBEq : evalAluBlock 0x0414 fgJoinB rfA = rfB
  let loCur := p1 + p2 + cPrev
  let cCur := cPrev.sshiftRight 31 + (h1 + h2) +
    (if (p1 + p2).ult p2 then 1#32 else 0#32) + (if loCur.ult cPrev then 1#32 else 0#32)
  let w := ((loPrev >>> 16) >>> 14) ||| (loCur <<< 2)
  have hrfB :
      rfB.get .x10 = outPtr + BitVec.ofNat 32 (4 * (j - 1)) ∧
      rfB.get .x11 = fPtr + BitVec.ofNat 32 (4 * (j + 1)) ∧
      rfB.get .x12 = gPtr + BitVec.ofNat 32 (4 * (j + 1)) ∧
      rfB.get .x8 = u ∧ rfB.get .x9 = v ∧ rfB.get .x1 = retPc ∧
      rfB.get .x2 = d.regs.get .x2 ∧ rfB.get .x6 = BitVec.ofNat 32 rem ∧
      rfB.get .x15 = loCur ∧ rfB.get .x5 = cCur ∧ rfB.get .x7 = w := by
    subst hrfBEq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rf_norm [fgJoinB, hrfA.1]
    · rf_norm [fgJoinB, hrfA.2.1]
    · rf_norm [fgJoinB, hrfA.2.2.1]
    · rf_norm [fgJoinB, hrfA.2.2.2.1]
    · rf_norm [fgJoinB, hrfA.2.2.2.2.1]
    · rf_norm [fgJoinB, hrfA.2.2.2.2.2.1]
    · rf_norm [fgJoinB, hrfA.2.2.2.2.2.2.1]
    · rf_norm [fgJoinB, hrfA.2.2.2.2.2.2.2.1]
    · rf_norm [fgJoinB]
      exact hrfA.2.2.2.2.2.2.2.2.2.2.2.1
    · rf_norm [fgJoinB]
      rw [hrfA.2.2.2.2.2.2.2.2.2.1, hrfA.2.2.2.2.2.2.2.2.2.2.1,
        hrfA.2.2.2.2.2.2.2.2.2.2.2.2.1, hrfA.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hrfA.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    · rf_norm [fgJoinB]
      rw [hrfA.2.2.2.2.2.2.2.2.1, hrfA.2.2.2.2.2.2.2.2.2.2.2.1]
      rfl
  clear hrfBEq
  have h0i : ((0 : Int64).toBitVec.setWidth 32) = 0#32 := by decide
  refine pure_step_sw (sz := 4) (rs2 := .x7) (rs1 := .x10) (imm := 0) (base := outPtr) (ws := oWs)
    (R := wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (i := j - 1) (by decide) (by decide) (by decide) (by rw [hrfB.1, h0i, BitVec.add_zero])
    (by omega) (by omega) (isAligned_w32_add hoAl (by omega))
    (by
      dsimp only
      fperm hmem)
    fun dm1 hdm1 =>
      ⟨⟨wordsAt outPtr (oWs.set (j - 1) (rfB.get .x7)) ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆ R,
        fperm% hdm1⟩, ?_⟩
  have hro1 : RodataInv dm1 :=
    ⟨wordsAt outPtr (oWs.set (j - 1) (rfB.get .x7)) ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆ R,
      fperm% hdm1⟩
  refine aluBlockPure_sound (block := fgJoinPostSwAlu) hro1 (by decide) ?_
  have hbP : blockBytes fgJoinPostSwAlu = 8 := by decide
  rw [hbP]
  generalize hrfPEq : evalAluBlock 0x0430 fgJoinPostSwAlu rfB = rfP
  have hrfP :
      rfP.get .x10 = outPtr + BitVec.ofNat 32 (4 * j) ∧
      rfP.get .x11 = fPtr + BitVec.ofNat 32 (4 * (j + 1)) ∧
      rfP.get .x12 = gPtr + BitVec.ofNat 32 (4 * (j + 1)) ∧
      rfP.get .x8 = u ∧ rfP.get .x9 = v ∧ rfP.get .x1 = retPc ∧
      rfP.get .x2 = d.regs.get .x2 ∧ rfP.get .x7 = loCur ∧ rfP.get .x5 = cCur ∧
      rfP.get .x6 = BitVec.ofNat 32 rem + (-1 : Int64).toBitVec.setWidth 32 := by
    subst hrfPEq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rf_norm [fgJoinPostSwAlu, hrfB.1]
      simpa [show j - 1 + 1 = j by omega] using h4 outPtr (j - 1)
    · rf_norm [fgJoinPostSwAlu, hrfB.2.1]
    · rf_norm [fgJoinPostSwAlu, hrfB.2.2.1]
    · rf_norm [fgJoinPostSwAlu, hrfB.2.2.2.1]
    · rf_norm [fgJoinPostSwAlu, hrfB.2.2.2.2.1]
    · rf_norm [fgJoinPostSwAlu, hrfB.2.2.2.2.2.1]
    · rf_norm [fgJoinPostSwAlu, hrfB.2.2.2.2.2.2.1]
    · rf_norm [fgJoinPostSwAlu, BitVec.zero_add]
      exact hrfB.2.2.2.2.2.2.2.2.1
    · rf_norm [fgJoinPostSwAlu, hrfB.2.2.2.2.2.2.2.2.2.1]
    · rf_norm [fgJoinPostSwAlu, hrfB.2.2.2.2.2.2.2.1]
  clear hrfPEq
  have hbr : (!(rfP.get .x6).slt (rfP.get .x0)) = decide (rem ≠ 0) := by
    rw [hrfP.2.2.2.2.2.2.2.2.2, rf_get_x0]
    exact fg_bge_dec_spec hrem8
  refine pure_step_branch (sz := 4) (tgt := 0x03e8) (op := .BGE .x6 .x0 (.int64 (-80)))
    (imm := -80) (taken := decide (rem ≠ 0)) (by decide) hro1 (by decide) (by decide)
    ⟨.x6, .x0, Or.inr (Or.inr (Or.inr ⟨rfl, hbr.symm⟩))⟩
    (fun _ => ⟨by decide, by decide, by decide⟩) (.done _ ?_)
  refine ⟨?_, ?_, hrfP.1, hrfP.2.1, hrfP.2.2.1, hrfP.2.2.2.1, hrfP.2.2.2.2.1,
    hrfP.2.2.2.2.2.1, hrfP.2.2.2.2.2.2.1, hrfP.2.2.2.2.2.2.2.1, hrfP.2.2.2.2.2.2.2.2.1,
    fun hne => ?_, ?_⟩
  · by_cases h0 : rem = 0
    · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [h0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
  · dsimp only at hdm1 ⊢
    rw [hrfB.2.2.2.2.2.2.2.2.2.2] at hdm1
    dsimp only [w, loCur] at hdm1
    fperm hdm1
  · dsimp only
    rw [hrfP.2.2.2.2.2.2.2.2.2]
    exact bv32_add_neg1_eq hne hrem8
  · rfl

/-- Exact CT machine-code spec for `sg_update_fg` (`0x03c0..0x0460`). -/
theorem sg_update_fg_spec {d : MachineData 32} {tr : LeakTrace 32}
    {outPtr fPtr gPtr u v retPc : BitVec 32} {n : Nat}
    {outWs fWs gWs : List (BitVec 32)} {R : Mem 32 → Prop}
    (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    (hoL : outWs.length = 9) (hfL : fWs.length = 9) (hgL : gWs.length = 9)
    (hoAl : outPtr.toNat % 4 = 0) (hfAl : fPtr.toNat % 4 = 0) (hgAl : gPtr.toNat % 4 = 0)
    (hev : retPc.toNat % 2 = 0)
    (ha0 : d.regs.get .x10 = outPtr) (ha1 : d.regs.get .x11 = fPtr) (ha2 : d.regs.get .x12 = gPtr)
    (hs0 : d.regs.get .x8 = u) (hs1 : d.regs.get .x9 = v)
    (ht1 : d.regs.get .x6 = BitVec.ofNat 32 n) (hra : d.regs.get .x1 = retPc)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hdvd : (2 ^ 30 : Int) ∣
      (u.toInt * evalSigned32 (fWs.take (n + 1)) + v.toInt * evalSigned32 (gWs.take (n + 1))))
    (hBound : ((u.toInt * evalSigned32 (fWs.take (n + 1)) +
      v.toInt * evalSigned32 (gWs.take (n + 1))) / 2 ^ 30).natAbs < 2 ^ (32 * (n + 1) - 1))
    (hmem : d.dmem =⋆ wordsAt outPtr outWs ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofBitVec (retPc.zeroExtend 64) ∧
        ∃ (outWs' : List (BitVec 32)) (hLen' : outWs'.length = 9),
          (st.ms.data.dmem =⋆ wordsAt outPtr outWs' ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) ∧
          evalSigned32 (outWs'.take (n + 1)) =
            (u.toInt * evalSigned32 (fWs.take (n + 1)) +
              v.toInt * evalSigned32 (gWs.take (n + 1))) / 2 ^ 30 ∧
          st.ms.data.regs.get .x15 = outWs'[n]'(by omega) ∧
          st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
          st.ms.data.regs.get .x8 = u ∧ st.ms.data.regs.get .x9 = v ∧
          st.leak = tr ++ sgUpdateFgLeak outPtr fPtr gPtr n retPc)
      ⟨⟨d, Int64.ofNat 0x03c0⟩, tr⟩ := by
  have hro : RodataInv d.dmem :=
    ⟨wordsAt outPtr outWs ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆ R,
      fperm% hmem⟩
  have h0i : ((0 : Int64).toBitVec.setWidth 32) = 0#32 := by decide
  refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x11) (imm := 0) (base := fPtr) (ws := fWs)
    (R := wordsAt outPtr outWs ⋆ wordsAt gPtr gWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (i := 0) (by decide) hro (by decide) (by decide) (by rw [ha1, h0i])
    (by omega) (by omega) (isAligned_w32_add hfAl (by decide))
    (fperm% hmem) ?_
  refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x12) (imm := 0) (base := gPtr) (ws := gWs)
    (R := wordsAt outPtr outWs ⋆ wordsAt fPtr fWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (i := 0) (by decide) hro (by decide) (by decide) (by rf_norm [ha2, h0i])
    (by omega) (by omega) (isAligned_w32_add hgAl (by decide))
    (by
      dsimp only
      fperm hmem) ?_
  refine aluBlockPure_sound (block := fgPrologueA) hro (by decide) ?_
  have hbPA : blockBytes fgPrologueA = 20 := by decide
  rw [hbPA]
  generalize hrfPAEq : evalAluBlock 0x03c4 fgPrologueA _ = rfPA
  have hrfPA :
      rfPA.get .x10 = outPtr ∧ rfPA.get .x11 = fPtr + BitVec.ofNat 32 4 ∧
      rfPA.get .x12 = gPtr ∧ rfPA.get .x8 = u ∧ rfPA.get .x9 = v ∧
      rfPA.get .x6 = BitVec.ofNat 32 n ∧ rfPA.get .x1 = retPc ∧
      rfPA.get .x2 = d.regs.get .x2 ∧
      rfPA.get .x7 = u * fWs[0] + v * gWs[0] ∧ rfPA.get .x13 = v * gWs[0] ∧
      rfPA.get .x3 = rvMulhsu u fWs[0] ∧ rfPA.get .x4 = rvMulhsu v gWs[0] := by
    subst hrfPAEq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rf_norm [fgPrologueA, ha0]
    · rf_norm [fgPrologueA, ha1]
      rfl
    · rf_norm [fgPrologueA, ha2]
    · rf_norm [fgPrologueA, hs0]
    · rf_norm [fgPrologueA, hs1]
    · rf_norm [fgPrologueA, ht1]
    · rf_norm [fgPrologueA, hra]
    · rf_norm [fgPrologueA]
    · rf_norm [fgPrologueA, hs0, hs1]
    · rf_norm [fgPrologueA, hs1]
    · rf_norm [fgPrologueA, hs0]
    · rf_norm [fgPrologueA, hs1]
  clear hrfPAEq
  refine aluBlockPure_sound (block := fgPrologueB) hro (by decide) ?_
  have hbPB : blockBytes fgPrologueB = 16 := by decide
  rw [hbPB]
  generalize hrfPBEq : evalAluBlock 0x03d8 fgPrologueB rfPA = rfPB
  have hdec0 : BitVec.ofNat 32 n + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (n - 1) :=
    bv32_add_neg1_eq (by omega) hn8
  have hrfPB :
      rfPB.get .x10 = outPtr + BitVec.ofNat 32 (4 * 0) ∧
      rfPB.get .x11 = fPtr + BitVec.ofNat 32 (4 * 1) ∧
      rfPB.get .x12 = gPtr + BitVec.ofNat 32 (4 * 1) ∧
      rfPB.get .x8 = u ∧ rfPB.get .x9 = v ∧ rfPB.get .x1 = retPc ∧
      rfPB.get .x2 = d.regs.get .x2 ∧ rfPB.get .x6 = BitVec.ofNat 32 (n - 1) ∧
      rfPB.get .x7 = u * fWs[0] + v * gWs[0] ∧
      rfPB.get .x5 = rvMulhsu u fWs[0] + rvMulhsu v gWs[0] +
        (if (u * fWs[0] + v * gWs[0]).ult (v * gWs[0]) then 1#32 else 0#32) := by
    subst hrfPBEq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rf_norm [fgPrologueB, hrfPA.1]
      simp
    · rf_norm [fgPrologueB, hrfPA.2.1]
    · rf_norm [fgPrologueB, hrfPA.2.2.1]
      rfl
    · rf_norm [fgPrologueB, hrfPA.2.2.2.1]
    · rf_norm [fgPrologueB, hrfPA.2.2.2.2.1]
    · rf_norm [fgPrologueB, hrfPA.2.2.2.2.2.2.1]
    · rf_norm [fgPrologueB, hrfPA.2.2.2.2.2.2.2.1]
    · rf_norm [fgPrologueB, hrfPA.2.2.2.2.2.1]
      exact hdec0
    · rf_norm [fgPrologueB, hrfPA.2.2.2.2.2.2.2.2.1]
    · rf_norm [fgPrologueB]
      rw [hrfPA.2.2.2.2.2.2.2.2.1, hrfPA.2.2.2.2.2.2.2.2.2.1, hrfPA.2.2.2.2.2.2.2.2.2.2.1,
        hrfPA.2.2.2.2.2.2.2.2.2.2.2]
  clear hrfPBEq
  have hm0 := signed_mac2_u_step_exact u v fWs[0] gWs[0] 0#32 huv (by decide)
  dsimp only at hm0
  have h0lo : u * fWs[0] + v * gWs[0] + 0#32 = u * fWs[0] + v * gWs[0] := BitVec.add_zero _
  have h0ult : (u * fWs[0] + v * gWs[0]).ult 0#32 = false := by simp [BitVec.ult]
  have h0c : (0#32 : BitVec 32).sshiftRight 31 = 0#32 := by decide
  rw [h0lo, h0ult, h0c, BitVec.zero_add,
    show (if (false : Bool) = true then 1#32 else 0#32) = 0#32 from rfl, BitVec.add_zero,
    show (0#32 : BitVec 32).toInt = 0 by decide, Int.add_zero] at hm0
  have hmod0 := fg_limb0_div30 (n := n) (by omega) (by omega) hdvd
  have hInv0 :
      (2 ^ 30 : Int) * (evalWords32 (outWs.take 0) : Int) +
      (2 ^ (32 * 0) : Int) * ((2 ^ 30 : Int) * ((u * fWs[0] + v * gWs[0]).toNat / 2 ^ 30 : Int) +
        (2 ^ 32 : Int) * (rvMulhsu u fWs[0] + rvMulhsu v gWs[0] +
          (if (u * fWs[0] + v * gWs[0]).ult (v * gWs[0]) then 1#32 else 0#32)).toInt) =
      u.toInt * (evalWords32 (fWs.take 1) : Int) + v.toInt * (evalWords32 (gWs.take 1) : Int) := by
    rw [rvMulhsu_eq_extract, rvMulhsu_eq_extract, List.take_zero, evalWords32_nil,
      evalWords32_take_succ fWs (by omega), evalWords32_take_succ gWs (by omega),
      List.take_zero, evalWords32_nil]
    have hdiv0 : (2 ^ 30 : Int) * ((u * fWs[0] + v * gWs[0]).toNat / 2 ^ 30 : Int) =
        ((u * fWs[0] + v * gWs[0]).toNat : Int) := by omega
    rw [hdiv0]
    simp only [List.take_zero, evalWords32_nil, Nat.mul_zero, Int.pow_zero, Nat.pow_zero,
      Nat.one_mul, Nat.zero_add, Int.natCast_zero, Int.mul_zero, Int.zero_add, Int.one_mul]
    exact hm0.1
  -- Loop induction on `rem = n - j`
  have hloop : ∀ (rem j : Nat) (hj1 : 1 ≤ j) (hjEq : j + rem = n)
      (d0 : MachineData 32) (tr0 : LeakTrace 32) (oWs : List (BitVec 32))
      (loPrev cPrev : BitVec 32),
      oWs.length = 9 →
      (d0.dmem =⋆ wordsAt outPtr oWs ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      d0.regs.get .x10 = outPtr + BitVec.ofNat 32 (4 * (j - 1)) →
      d0.regs.get .x11 = fPtr + BitVec.ofNat 32 (4 * j) →
      d0.regs.get .x12 = gPtr + BitVec.ofNat 32 (4 * j) →
      d0.regs.get .x8 = u → d0.regs.get .x9 = v → d0.regs.get .x1 = retPc →
      d0.regs.get .x2 = d.regs.get .x2 →
      d0.regs.get .x6 = BitVec.ofNat 32 rem →
      d0.regs.get .x7 = loPrev → d0.regs.get .x5 = cPrev →
      cPrev.toInt.natAbs ≤ 2 ^ 30 →
      (2 ^ 30 : Int) * (evalWords32 (oWs.take (j - 1)) : Int) +
        (2 ^ (32 * (j - 1)) : Int) * ((2 ^ 30 : Int) * (loPrev.toNat / 2 ^ 30 : Int) +
          (2 ^ 32 : Int) * cPrev.toInt) =
        u.toInt * (evalWords32 (fWs.take j) : Int) + v.toInt * (evalWords32 (gWs.take j) : Int) →
      Eventually byteStepCTPure
        (fun st =>
          st.ms.pc = Int64.ofNat 0x043c ∧
          ∃ (oWs' : List (BitVec 32)) (loN cN : BitVec 32), oWs'.length = 9 ∧
            (st.ms.data.dmem =⋆ wordsAt outPtr oWs' ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆
              wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) ∧
            st.ms.data.regs.get .x10 = outPtr + BitVec.ofNat 32 (4 * n) ∧
            st.ms.data.regs.get .x1 = retPc ∧ st.ms.data.regs.get .x2 = d.regs.get .x2 ∧
            st.ms.data.regs.get .x8 = u ∧ st.ms.data.regs.get .x9 = v ∧
            st.ms.data.regs.get .x7 = loN ∧ st.ms.data.regs.get .x5 = cN ∧
            evalSigned32 ((oWs'.set n (((loN >>> 16) >>> 14) ||| (cN <<< 2))).take (n + 1)) =
              (u.toInt * evalSigned32 (fWs.take (n + 1)) +
                v.toInt * evalSigned32 (gWs.take (n + 1))) / 2 ^ 30 ∧
            st.leak = tr0 ++ sgUpdateFgLoopLeak outPtr fPtr gPtr j rem)
        ⟨⟨d0, Int64.ofNat 0x03e8⟩, tr0⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro j hj1 hjEq d0 tr0 oWs loPrev cPrev hoL' hdm ha0' ha1' ha2' hs0' hs1' hra' hsp'
        ht1' ht2' ht0' hcB hInv
      have hjn : j = n := by omega
      subst j
      have hro' : RodataInv d0.dmem :=
        ⟨wordsAt outPtr oWs ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆ R,
          fperm% hdm⟩
      refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x11) (imm := 0) (base := fPtr) (ws := fWs)
        (R := wordsAt outPtr oWs ⋆ wordsAt gPtr gWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
        (i := n) (by decide) hro' (by decide) (by decide) (by rw [ha1', h0i, BitVec.add_zero])
        (by omega) (by omega) (isAligned_w32_add hfAl (by omega))
        (fperm% hdm) ?_
      refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x12) (imm := 0) (base := gPtr) (ws := gWs)
        (R := wordsAt outPtr oWs ⋆ wordsAt fPtr fWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
        (i := n) (by decide) hro' (by decide) (by decide) (by rf_norm [ha2', h0i, BitVec.add_zero])
        (by omega) (by omega) (isAligned_w32_add hgAl (by omega))
        (by
          dsimp only
          fperm hdm) ?_
      refine aluBlockPure_sound (block := [(4, ⟨.MUL .x15 .x8 .x13⟩)]) hro' (by decide) ?_
      dsimp only [blockBytes]
      refine pure_step_branch (sz := 4) (tgt := 0x0450) (op := .BEQ .x6 .x0 (.int64 96))
        (imm := 96) (taken := true) (by decide) hro' (by decide) (by decide)
        ⟨.x6, .x0, Or.inl ⟨rfl, (by
          rf_norm [ht1']
          rfl)⟩⟩
        (fun _ => ⟨by decide, by decide, by decide⟩) ?_
      refine aluBlockPure_sound (block := fgMidSAlu) hro' (by decide) ?_
      have hbS : blockBytes fgMidSAlu = 12 := by decide
      rw [hbS]
      refine pure_step_jal (sz := 4) (tgt := 0x0400) (rd := .x0) (imm := -92)
        (by decide) hro' (by decide) (by decide) (by decide) (by decide) (by decide) ?_
      refine eventually_mono (fg_join_spec (outPtr := outPtr) (fPtr := fPtr) (gPtr := gPtr)
        (u := u) (v := v) (p1 := u * fWs[n]) (p2 := v * gWs[n])
        (h1 := rvMulh u fWs[n]) (h2 := rvMulh v gWs[n])
        (loPrev := loPrev) (cPrev := cPrev) (retPc := retPc)
        (j := n) (rem := 0) hn1 hn8 (by decide) hoL' hoAl
        (by rf_norm [fgMidSAlu, ha0'])
        (by rf_norm [fgMidSAlu, ha1'])
        (by rf_norm [fgMidSAlu, ha2'])
        (by rf_norm [fgMidSAlu, hs0'])
        (by rf_norm [fgMidSAlu, hs1'])
        (by rf_norm [fgMidSAlu, hra'])
        (by rf_norm [fgMidSAlu, ht1'])
        (by rf_norm [fgMidSAlu, ht2'])
        (by rf_norm [fgMidSAlu, ht0'])
        (by rf_norm [fgMidSAlu, hs0'])
        (by rf_norm [fgMidSAlu, hs1'])
        (by rf_norm [fgMidSAlu, hs0'])
        (by rf_norm [fgMidSAlu, hs1'])
        (by
          dsimp only
          exact hdm)) fun st hst => ?_
      rcases hst with ⟨hpc, hdm1, ha0_1, _, _, hs0_1, hs1_1, hra_1, hsp_1, ht2_1, ht0_1, _, hlk1⟩
      have hmS := signed_mac2_s_step_exact u v fWs[n] gWs[n] cPrev huv hcB
      dsimp only at hmS
      have hfin := fg_final_telescope hn1 (by omega) (by omega) (by omega) hInv hmS.1 hBound
      dsimp only at hfin
      refine ⟨by simpa using hpc, _, _, _, by simp [hoL'], hdm1, ha0_1, hra_1,
        by
          rw [hsp_1]
          rf_norm [fgMidSAlu, hsp'],
        hs0_1, hs1_1, ht2_1, ht0_1, by
          rw [rvMulh_eq_extract, rvMulh_eq_extract]
          exact hfin, ?_⟩
      rw [hlk1, sgUpdateFgLoopLeak]
      simp only [show (1000 + 2 : Nat) = 1002 from rfl, show (1000 + 2 + 2 : Nat) = 1004 from rfl,
        show (1000 + 2 + 2 + 4 : Nat) = 1008 from rfl, show (1104 + 12 : Nat) = 1116 from rfl,
        ↓reduceIte, ne_eq, not_true_eq_false, decide_false,
        aluBlockLeak, List.append_assoc, List.cons_append, List.nil_append]
    | succ m ih =>
      intro j hj1 hjEq d0 tr0 oWs loPrev cPrev hoL' hdm ha0' ha1' ha2' hs0' hs1' hra' hsp'
        ht1' ht2' ht0' hcB hInv
      have hro' : RodataInv d0.dmem :=
        ⟨wordsAt outPtr oWs ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆ R,
          fperm% hdm⟩
      refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x11) (imm := 0) (base := fPtr) (ws := fWs)
        (R := wordsAt outPtr oWs ⋆ wordsAt gPtr gWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
        (i := j) (by decide) hro' (by decide) (by decide) (by rw [ha1', h0i, BitVec.add_zero])
        (by omega) (by omega) (isAligned_w32_add hfAl (by omega))
        (fperm% hdm) ?_
      refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x12) (imm := 0) (base := gPtr) (ws := gWs)
        (R := wordsAt outPtr oWs ⋆ wordsAt fPtr fWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
        (i := j) (by decide) hro' (by decide) (by decide) (by rf_norm [ha2', h0i, BitVec.add_zero])
        (by omega) (by omega) (isAligned_w32_add hgAl (by omega))
        (by
          dsimp only
          fperm hdm) ?_
      refine aluBlockPure_sound (block := [(4, ⟨.MUL .x15 .x8 .x13⟩)]) hro' (by decide) ?_
      dsimp only [blockBytes]
      have hne0 : (BitVec.ofNat 32 (m + 1) == 0#32) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h
        have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat] at this
        omega
      refine pure_step_branch (sz := 4) (tgt := 0x0450) (op := .BEQ .x6 .x0 (.int64 96))
        (imm := 96) (taken := false) (by decide) hro' (by decide) (by decide)
        ⟨.x6, .x0, Or.inl ⟨rfl, by rf_norm [ht1', hne0]⟩⟩ (fun h => by cases h) ?_
      refine aluBlockPure_sound (block := fgMidUAlu) hro' (by decide) ?_
      have hbU : blockBytes fgMidUAlu = 12 := by decide
      rw [hbU]
      refine eventually_bind (fg_join_spec (outPtr := outPtr) (fPtr := fPtr) (gPtr := gPtr)
        (u := u) (v := v) (p1 := u * fWs[j]) (p2 := v * gWs[j])
        (h1 := rvMulhsu u fWs[j]) (h2 := rvMulhsu v gWs[j])
        (loPrev := loPrev) (cPrev := cPrev) (retPc := retPc)
        (j := j) (rem := m + 1) hj1 (by omega) (by omega) hoL' hoAl
        (by rf_norm [fgMidUAlu, ha0'])
        (by rf_norm [fgMidUAlu, ha1'])
        (by rf_norm [fgMidUAlu, ha2'])
        (by rf_norm [fgMidUAlu, hs0'])
        (by rf_norm [fgMidUAlu, hs1'])
        (by rf_norm [fgMidUAlu, hra'])
        (by rf_norm [fgMidUAlu, ht1'])
        (by rf_norm [fgMidUAlu, ht2'])
        (by rf_norm [fgMidUAlu, ht0'])
        (by rf_norm [fgMidUAlu, hs0'])
        (by rf_norm [fgMidUAlu, hs1'])
        (by rf_norm [fgMidUAlu, hs0'])
        (by rf_norm [fgMidUAlu, hs1'])
        (by
          dsimp only
          exact hdm)) fun st1 hst1 => ?_
      rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
      rcases hst1 with ⟨hpc1, hdm1, ha0_1, ha1_1, ha2_1, hs0_1, hs1_1, hra_1, hsp_1, ht2_1, ht0_1,
        ht1_1, hlk1⟩
      dsimp only at hpc1 hdm1 ha0_1 ha1_1 ha2_1 hs0_1 hs1_1 hra_1 hsp_1 ht2_1 ht0_1 ht1_1 hlk1
      have hpc1Eq : pc1 = Int64.ofNat 0x03e8 := by simpa using hpc1
      subst hpc1Eq
      have hmU := signed_mac2_u_step_exact u v fWs[j] gWs[j] cPrev huv hcB
      dsimp only at hmU
      have hInv' : (2 ^ 30 : Int) * (evalWords32 (oWs.take (j - 1)) : Int) +
          (2 ^ (32 * (j - 1)) : Int) * ((2 ^ 30 : Int) * (loPrev.toNat / 2 ^ 30 : Int) +
            (2 ^ 32 : Int) * cPrev.toInt) =
          u.toInt * (evalWords32 (fWs.take (j - 1 + 1)) : Int) +
            v.toInt * (evalWords32 (gWs.take (j - 1 + 1)) : Int) := by
        simpa only [show j - 1 + 1 = j by omega] using hInv
      have htel := fg_step_telescope (u := u) (v := v) (fWs := fWs) (gWs := gWs) (outWs := oWs)
        (j := j - 1) (loPrev := loPrev) (cPrev := cPrev) (by omega) (by omega) (by omega) hInv'
        (by simpa only [show j - 1 + 1 = j by omega] using hmU.1)
      dsimp only at htel
      rw [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega] at htel
      refine eventually_mono (ih (j + 1) (by omega) (by omega) d1 tr1 _ _ _ (by simp [hoL'])
        hdm1 (by simpa [show j + 1 - 1 = j by omega] using ha0_1) ha1_1 ha2_1 hs0_1 hs1_1 hra_1
        (by
          rw [hsp_1]
          rf_norm [fgMidUAlu, hsp'])
        (ht1_1 (by omega)) ht2_1 ht0_1
        (by
          rw [rvMulhsu_eq_extract, rvMulhsu_eq_extract]
          exact hmU.2)
        (by
          rw [rvMulhsu_eq_extract, rvMulhsu_eq_extract]
          exact htel)) fun st hst => ?_
      rcases hst with ⟨hpc, oWs', loN, cN, hoL'', hdm', ha0'', hra'', hsp'', hs0'', hs1'',
        ht2'', ht0'', heval', hlk'⟩
      refine ⟨hpc, oWs', loN, cN, hoL'', hdm', ha0'', hra'', hsp'', hs0'', hs1'', ht2'', ht0'',
        heval', ?_⟩
      rw [hlk', hlk1, sgUpdateFgLoopLeak]
      simp only [show (1000 + 2 : Nat) = 1002 from rfl, show (1000 + 2 + 2 : Nat) = 1004 from rfl,
        show (1000 + 2 + 2 + 4 : Nat) = 1008 from rfl, show (1000 + 2 + 2 + 4 + 4 : Nat) =
          1012 from rfl,
        Bool.false_eq_true, ↓reduceIte, ne_eq, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
        not_false_eq_true, decide_true, aluBlockLeak,
        List.append_assoc, List.cons_append, List.nil_append]
  refine eventually_bind (hloop (n - 1) 1 (by decide) (by omega) _ _ outWs _ _ hoL hmem
    hrfPB.1 hrfPB.2.1 hrfPB.2.2.1 hrfPB.2.2.2.1 hrfPB.2.2.2.2.1 hrfPB.2.2.2.2.2.1
    hrfPB.2.2.2.2.2.2.1 hrfPB.2.2.2.2.2.2.2.1 hrfPB.2.2.2.2.2.2.2.2.1 hrfPB.2.2.2.2.2.2.2.2.2
    (by
      rw [rvMulhsu_eq_extract, rvMulhsu_eq_extract]
      exact hm0.2) hInv0) fun st1 hst1 => ?_
  rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
  rcases hst1 with ⟨hpc1, oWs', loN, cN, hoL', hdm1, ha0', hra', hsp', hs0', hs1',
    ht2', ht0', heval', hlk1⟩
  dsimp only at hpc1 hdm1 ha0' hra' hsp' hs0' hs1' ht2' ht0' heval' hlk1
  subst hpc1
  have hro1 : RodataInv d1.dmem :=
    ⟨wordsAt outPtr oWs' ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆ R,
      fperm% hdm1⟩
  refine aluBlockPure_sound (block := fgEpilogueAlu) hro1 (by decide) ?_
  have hbE : blockBytes fgEpilogueAlu = 16 := by decide
  rw [hbE]
  generalize hrfEEq : evalAluBlock 0x043c fgEpilogueAlu d1.regs = rfE
  let wN := ((loN >>> 16) >>> 14) ||| (cN <<< 2)
  have hrfE :
      rfE.get .x10 = outPtr + BitVec.ofNat 32 (4 * n) ∧ rfE.get .x1 = retPc ∧
      rfE.get .x2 = d.regs.get .x2 ∧ rfE.get .x8 = u ∧ rfE.get .x9 = v ∧ rfE.get .x15 = wN := by
    subst hrfEEq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rf_norm [fgEpilogueAlu, ha0']
    · rf_norm [fgEpilogueAlu, hra']
    · rf_norm [fgEpilogueAlu, hsp']
    · rf_norm [fgEpilogueAlu, hs0']
    · rf_norm [fgEpilogueAlu, hs1']
    · rf_norm [fgEpilogueAlu, ht2', ht0']
      rfl
  clear hrfEEq
  refine pure_step_sw (sz := 2) (rs2 := .x15) (rs1 := .x10) (imm := 0) (base := outPtr)
    (ws := oWs') (R := wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆
      R)
    (i := n) (by decide) (by decide) (by decide) (by rw [hrfE.1, h0i, BitVec.add_zero])
    (by omega) (by omega) (isAligned_w32_add hoAl (by omega))
    (by
      dsimp only
      fperm hdm1)
    fun dm2 hdm2 =>
      ⟨⟨wordsAt outPtr (oWs'.set n (rfE.get .x15)) ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆ R,
        fperm% hdm2⟩, ?_⟩
  have hro2 : RodataInv dm2 :=
    ⟨wordsAt outPtr (oWs'.set n (rfE.get .x15)) ⋆ wordsAt fPtr fWs ⋆ wordsAt gPtr gWs ⋆ R,
      fperm% hdm2⟩
  refine pure_step_jr (sz := 2) (rs1 := .x1) (by decide) hro2 (by decide) (by decide) hrfE.2.1 hev
    (.done _ ?_)
  refine ⟨rfl, oWs'.set n wN, by simp [hoL'],
    by
      dsimp only at hdm2 ⊢
      rw [hrfE.2.2.2.2.2] at hdm2
      fperm hdm2,
    heval',
    by rw [hrfE.2.2.2.2.2, List.getElem_set_self (by
      simp [hoL']
      omega)],
    hrfE.2.2.1, hrfE.2.2.2.1, hrfE.2.2.2.2.1, ?_⟩
  rw [sgUpdateFgLeak, hlk1]
  simp only [show (960 + 2 : Nat) = 962 from rfl, show (960 + 2 + 2 : Nat) = 964 from rfl,
    show (960 + 2 + 2 + 20 : Nat) = 984 from rfl, show (1084 + 16 : Nat) = 1100 from rfl,
    show (1084 + 16 + 2 : Nat) = 1102 from rfl,
    List.append_assoc, List.cons_append, List.nil_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
