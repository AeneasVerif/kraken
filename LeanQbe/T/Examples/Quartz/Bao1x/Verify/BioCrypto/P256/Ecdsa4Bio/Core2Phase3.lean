/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core2Phases12
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core2ModNIo
import Kraken.RISCV.Regs

/-!
# Core 2 (`p256_4core_c2`) Phase 3 Mod-`N` ECDSA `(r, s)` & Park (`Ecdsa4Bio.Core2Phase3`)

Kraken-backed `CoreIoExec 2` wave theorems covering Core 2 Phase 3 (`0x0990 .. 0x09fc`):
- **`c2_slots8_to_phase3`**: shifts `sp` from `c2Sp = 0x0ed0` to `c2Sp3 = 0x0ef0`, exposing
  12-word mod-`N` scratch `WordsAt (c2Sp3 - 48#32) stk12` and 8-word slots `0..224(c2Sp3)`.
- **Waves 11a–11d (`0x0990 .. 0x09a0`)**: depth-8-safe drain of 25w from `x18` (`FIFO2`):
  `k_inv` (8w), `sign` (1w), `R2_n` (8w), `d` (8w).
- **Wave 12 (`0x09a0 .. 0x09c6`)**: pure CT mod-`N` precomputation (`csub_n0(z)`, `csub_n0(k_inv)`,
  `cneg_n(k_inv, sign)`, `d_m = ordMontMul d R2_n`, `dk_m = ordMontMul d_m k_inv`,
  `zk = ordMontMul z' k_inv`).
- **Wave 13a (`0x09c6 .. 0x09ce`)**: inline wait & clear `ev2` (`mask = 4#32`).
- **Wave 13b (`0x09ce .. 0x09fc`)**: pops `x ← x19`, computes `r = csubN(x)` and
  `s = (zk + ordMontMul r dk_m) % n256`, pushes `r → x16` (8w) and `s → x18` (8w), sets `ev4`.
- **Wave 14 (`0x09fc`)**: `.Lc2_done` idempotent park for any `n` cycles.

Imported privately by `Core2Driver.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

private theorem pcAt_eq_p3 {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
  congrArg (pcAt 0#32) h

/-- Canonical Core 2 stack pointer in Phase 3 (`c2Sp + 32 = 0x0ef0`). -/
abbrev c2Sp3 : BitVec 32 := 0x0ef0#32

theorem c2Sp3_aligned : isAligned .W32 c2Sp3 = true := by decide

private theorem wordsAt_singleton_p3 (a w : BitVec 32) :
    WordsAt a [w] = Eq ((UInt32.ofBitVec w).At a) := by
  rw [wordsAt_eq_words32ToBytes a [w] (by simp)]
  simp only [words32ToBytes, List.append_nil, u32ToLEBytes_eq_toBytes]; rfl

private theorem wordsAt_cons_p3 (a w : BitVec 32) (ws : List (BitVec 32)) :
    WordsAt a (w :: ws) = Eq ((UInt32.ofBitVec w).At a) ⋆ WordsAt (a + 4#32) ws := rfl

/-- Split 12-word mod-`N` scratch (`c2Sp3 - 48..c2Sp3 - 4`) into 8-word `cand` + 4 saved words. -/
theorem c2_stk12_split (stk : List (BitVec 32)) (hL : stk.length = 12) :
    ∃ (cand : List (BitVec 32)) (oRa oA0 oA1 oPad : BitVec 32),
      cand.length = 8 ∧
      WordsAt (c2Sp3 - 48#32) stk =
        WordsAt (c2Sp3 - 48#32) cand ⋆
        Eq ((UInt32.ofBitVec oRa).At (c2Sp3 - 16#32)) ⋆
        Eq ((UInt32.ofBitVec oA0).At (c2Sp3 - 12#32)) ⋆
        Eq ((UInt32.ofBitVec oA1).At (c2Sp3 - 8#32)) ⋆
        Eq ((UInt32.ofBitVec oPad).At (c2Sp3 - 4#32)) := by
  let cand := stk.take 8
  let tail4 := stk.drop 8
  have htL : tail4.length = 4 := by simp [tail4, hL]
  match ht : tail4, htL with
  | [oRa, oA0, oA1, oPad], _ =>
    refine ⟨cand, oRa, oA0, oA1, oPad, by simp [cand, hL], ?_⟩
    rw [wordsAt_split_c2 (c2Sp3 - 48#32) 8 stk (by omega) (by omega)]
    have hTake : stk.take 8 = cand := rfl
    have hDrop : stk.drop 8 = [oRa, oA0, oA1, oPad] := ht
    have ha0 : c2Sp3 - 48#32 + BitVec.ofNat 32 (4 * 8) = c2Sp3 - 16#32 := by decide
    rw [hTake, hDrop, ha0]
    rw [wordsAt_cons_p3, wordsAt_cons_p3, wordsAt_cons_p3, wordsAt_singleton_p3]
    have ha1 : c2Sp3 - 16#32 + 4#32 = c2Sp3 - 12#32 := by decide
    have ha2 : c2Sp3 - 12#32 + 4#32 = c2Sp3 - 8#32 := by decide
    have ha3 : c2Sp3 - 8#32 + 4#32 = c2Sp3 - 4#32 := by decide
    rw [ha1, ha2, ha3]; simp only [Std.ExtHashMap.sep_assoc]

/-- Rejoin 8-word `cand` + 4 saved words into 12-word `WordsAt (c2Sp3 - 48#32)`. -/
theorem c2_stk12_join (cand : List (BitVec 32)) (hL : cand.length = 8)
    (oRa oA0 oA1 oPad : BitVec 32) :
    ∃ stk : List (BitVec 32), stk.length = 12 ∧
      WordsAt (c2Sp3 - 48#32) cand ⋆
      Eq ((UInt32.ofBitVec oRa).At (c2Sp3 - 16#32)) ⋆
      Eq ((UInt32.ofBitVec oA0).At (c2Sp3 - 12#32)) ⋆
      Eq ((UInt32.ofBitVec oA1).At (c2Sp3 - 8#32)) ⋆
      Eq ((UInt32.ofBitVec oPad).At (c2Sp3 - 4#32)) =
      WordsAt (c2Sp3 - 48#32) stk := by
  refine ⟨cand ++ [oRa, oA0, oA1, oPad], by simp [hL], ?_⟩
  rw [wordsAt_append (c2Sp3 - 48#32) cand [oRa, oA0, oA1, oPad] (by simp [hL]), hL]
  have ha0 : c2Sp3 - 48#32 + BitVec.ofNat 32 (4 * 8) = c2Sp3 - 16#32 := by decide
  rw [ha0, wordsAt_cons_p3, wordsAt_cons_p3, wordsAt_cons_p3, wordsAt_singleton_p3]
  have ha1 : c2Sp3 - 16#32 + 4#32 = c2Sp3 - 12#32 := by decide
  have ha2 : c2Sp3 - 12#32 + 4#32 = c2Sp3 - 8#32 := by decide
  have ha3 : c2Sp3 - 8#32 + 4#32 = c2Sp3 - 4#32 := by decide
  rw [ha1, ha2, ha3]; simp only [Std.ExtHashMap.sep_assoc]

/-- Repartition Phase 2's `(m1, m2, r0, r1, Slots8 c2Sp s, z)` into Phase 3's `c2Sp3` frame. -/
theorem c2_slots8_to_phase3 (m1 m2 r0 r1 : BitVec 32) (s : Fin 8 → List (BitVec 32))
    (z : List (BitVec 32)) (hsL : ∀ i : Fin 8, (s i).length = 8) :
    ∃ (stk12 : List (BitVec 32)) (signOld : BitVec 32) (s7Rest : List (BitVec 32)),
      stk12.length = 12 ∧ s7Rest.length = 7 ∧
      Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆ Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆
      Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆
      Slots8 c2Sp s ⋆ WordsAt (c2Sp + 256#32) z =
        WordsAt (c2Sp3 - 48#32) stk12 ⋆
        WordsAt c2Sp3 (s 1) ⋆ WordsAt (c2Sp3 + 32#32) (s 2) ⋆
        WordsAt (c2Sp3 + 64#32) (s 3) ⋆ WordsAt (c2Sp3 + 96#32) (s 4) ⋆
        WordsAt (c2Sp3 + 128#32) (s 5) ⋆ WordsAt (c2Sp3 + 160#32) (s 6) ⋆
        Eq ((UInt32.ofBitVec signOld).At (c2Sp3 + 192#32)) ⋆
        WordsAt (c2Sp3 + 196#32) s7Rest ⋆ WordsAt (c2Sp3 + 224#32) z := by
  have h7L := hsL 7
  match h7 : s 7, h7L with
  | signOld :: s7Rest, h7L' =>
    refine ⟨[m1, m2, r0, r1] ++ s 0, signOld, s7Rest, by simp [hsL 0],
      by simp only [List.length_cons] at h7L'; omega, ?_⟩
    have hStk : WordsAt (c2Sp3 - 48#32) ([m1, m2, r0, r1] ++ s 0) =
        Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆ Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆
        Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆
        WordsAt c2Sp (s 0) := by
      rw [wordsAt_append (c2Sp3 - 48#32) [m1, m2, r0, r1] (s 0) (by simp [hsL 0])]
      simp only [List.length_cons, List.length_nil]
      rw [wordsAt_cons_p3, wordsAt_cons_p3, wordsAt_cons_p3, wordsAt_singleton_p3]
      have ha0 : c2Sp3 - 48#32 = c2Sp - 16#32 := by decide
      have ha1 : c2Sp - 16#32 + 4#32 = c2Sp - 12#32 := by decide
      have ha2 : c2Sp - 12#32 + 4#32 = c2Sp - 8#32 := by decide
      have ha3 : c2Sp - 8#32 + 4#32 = c2Sp - 4#32 := by decide
      have ha4 : c2Sp - 16#32 + BitVec.ofNat 32 (4 * 4) = c2Sp := by decide
      rw [ha0, ha1, ha2, ha3, ha4]; simp only [Std.ExtHashMap.sep_assoc]
    have hS7 : WordsAt (c2Sp + 224#32) (s 7) =
        Eq ((UInt32.ofBitVec signOld).At (c2Sp3 + 192#32)) ⋆ WordsAt (c2Sp3 + 196#32) s7Rest := by
      rw [h7, wordsAt_cons_p3]
      have hb0 : c2Sp + 224#32 = c2Sp3 + 192#32 := by decide
      have hb1 : c2Sp3 + 192#32 + 4#32 = c2Sp3 + 196#32 := by decide
      rw [hb0, hb1]
    rw [hStk]; unfold Slots8; rw [hS7]
    have h1 : c2Sp + 32#32 = c2Sp3 := by decide
    have h2 : c2Sp + 64#32 = c2Sp3 + 32#32 := by decide
    have h3 : c2Sp + 96#32 = c2Sp3 + 64#32 := by decide
    have h4 : c2Sp + 128#32 = c2Sp3 + 96#32 := by decide
    have h5 : c2Sp + 160#32 = c2Sp3 + 128#32 := by decide
    have h6 : c2Sp + 192#32 = c2Sp3 + 160#32 := by decide
    have h8 : c2Sp + 256#32 = c2Sp3 + 224#32 := by decide
    rw [h1, h2, h3, h4, h5, h6, h8]; ac_rfl

private theorem evalWords32_lt_p3 (ws : List (BitVec 32)) :
    evalWords32 ws < 2 ^ (32 * ws.length) := by
  induction ws with
  | nil => decide
  | cons w rest ih =>
    rw [evalWords32_cons, List.length_cons]
    have hw : w.toNat < 2 ^ 32 := w.isLt
    have hpow : 2 ^ (32 * (rest.length + 1)) = 2 ^ 32 * 2 ^ (32 * rest.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    have hmul : 2 ^ 32 * (evalWords32 rest + 1) ≤ 2 ^ 32 * 2 ^ (32 * rest.length) :=
      Nat.mul_le_mul_left _ ih
    rw [hpow]; omega

private theorem csubN_lt_n256_of_len8 {ws : List (BitVec 32)} (hL : ws.length = 8) :
    csubN (evalWords32 ws) < n256 := by
  have hlt : evalWords32 ws < 2 ^ 256 := by
    have := evalWords32_lt_p3 ws; rwa [hL] at this
  have h2n : 2 ^ 256 < 2 * n256 := by unfold n256; decide
  unfold csubN
  by_cases h : n256 ≤ evalWords32 ws <;> simp only [h, ↓reduceIte] <;> omega

private theorem c2_p3_chks :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1224)
      [(2, ⟨.ADDI .sp .sp (.int64 32)⟩), (2, ⟨.ADD .a0 .x0 .sp⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1226)
      [(2, ⟨.JAL .ra (.int64 (-302))⟩)] = true ∧
    checkBioInsnAt (c23TextWords 2) 1227 2 (.SW (fifoReg 2) ⟨.sp, .int64 192⟩) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1228)
      [(2, ⟨.ADDI .a0 .sp (.int64 64)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1229)
      [(2, ⟨.JAL .ra (.int64 (-308))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1230)
      [(2, ⟨.ADDI .a0 .sp (.int64 160)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1231)
      [(2, ⟨.JAL .ra (.int64 (-312))⟩)] = true ∧
    -- Wave 12 (h=1232..1250)
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1232)
      [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1233)
      [(2, ⟨.JAL .ra (.int64 (-890))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1234)
      [(2, ⟨.ADD .a0 .x0 .sp⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1235)
      [(2, ⟨.JAL .ra (.int64 (-894))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1236)
      [(2, ⟨.ADD .a0 .x0 .sp⟩), (2, ⟨.LW .a1 ⟨.sp, .int64 192⟩⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1238)
      [(2, ⟨.JAL .ra (.int64 (-852))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1239)
      [(2, ⟨.ADDI .a0 .sp (.int64 160)⟩), (2, ⟨.ADD .a1 .x0 .a0⟩),
       (2, ⟨.ADDI .a2 .sp (.int64 64)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1242)
      [(2, ⟨.JAL .ra (.int64 (-696))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1243)
      [(2, ⟨.ADDI .a0 .sp (.int64 32)⟩), (2, ⟨.ADDI .a1 .sp (.int64 160)⟩),
       (2, ⟨.ADD .a2 .x0 .sp⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1246)
      [(2, ⟨.JAL .ra (.int64 (-704))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1247)
      [(2, ⟨.ADDI .a0 .sp (.int64 64)⟩), (2, ⟨.ADDI .a1 .sp (.int64 224)⟩),
       (2, ⟨.ADD .a2 .x0 .sp⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1250)
      [(2, ⟨.JAL .ra (.int64 (-712))⟩)] = true ∧
    -- Wave 13a (h=1251..1254)
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1251)
      [(2, ⟨.ADDI .a0 .x0 (.int64 4)⟩)] = true ∧
    checkBioInsnAt (c23TextWords 2) 1252 2 (.ADD .x27 .x0 .a0) = true ∧
    checkBioInsnAt (c23TextWords 2) 1253 2 (.ADD .a1 .x0 .x30) = true ∧
    checkBioInsnAt (c23TextWords 2) 1254 2 (.ADD .x29 .x0 .a0) = true ∧
    -- Wave 13b (h=1255..1277) + Park (h=1278)
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1255)
      [(2, ⟨.ADDI .a0 .sp (.int64 96)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1256)
      [(2, ⟨.JAL .ra (.int64 (-348))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1257)
      [(2, ⟨.ADDI .a0 .sp (.int64 96)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1258)
      [(2, ⟨.JAL .ra (.int64 (-940))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1259)
      [(2, ⟨.ADDI .a0 .sp (.int64 128)⟩), (2, ⟨.ADDI .a1 .sp (.int64 96)⟩),
       (2, ⟨.ADDI .a2 .sp (.int64 32)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1262)
      [(2, ⟨.JAL .ra (.int64 (-736))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1263)
      [(2, ⟨.ADDI .a0 .sp (.int64 128)⟩), (2, ⟨.ADDI .a1 .sp (.int64 64)⟩),
       (2, ⟨.ADD .a2 .x0 .a0⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1266)
      [(2, ⟨.JAL .ra (.int64 (-880))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1267)
      [(2, ⟨.ADDI .a0 .sp (.int64 96)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1268)
      [(2, ⟨.JAL .ra (.int64 (-400))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1269)
      [(2, ⟨.ADDI .a0 .sp (.int64 128)⟩), (2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = true ∧
    checkBioInsnAt (c23TextWords 2) 1271 4 (.LW (fifoReg 2) ⟨.a0, .int64 0⟩) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1273) fifoLoopStepBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1275)
      [(2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1276)
      [(2, ⟨.ADDI .a3 .x0 (.int64 16)⟩)] = true ∧
    checkBioInsnAt (c23TextWords 2) 1277 2 (.ADD .x28 .x0 .a3) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1278)
      [(2, ⟨.JAL .x0 (.int64 0)⟩)] = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 1. Secret-Independent Wave PC Lists -/

noncomputable def c2Wave11aPcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1224), BitVec.ofNat 32 (2 * 1225), BitVec.ofNat 32 (2 * 1226)] ++
    c2Pop18_8Pcs

noncomputable def c2Wave11bPcs : List (BitVec 32) := [BitVec.ofNat 32 (2 * 1227)]

noncomputable def c2Wave11cPcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1228), BitVec.ofNat 32 (2 * 1229)] ++ c2Pop18_8Pcs

noncomputable def c2Wave11dPcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1230), BitVec.ofNat 32 (2 * 1231)] ++ c2Pop18_8Pcs

noncomputable def c2Wave12Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1232), BitVec.ofNat 32 (2 * 1233)] ++ csubN0Pcs ++
  [BitVec.ofNat 32 (2 * 1234), BitVec.ofNat 32 (2 * 1235)] ++ csubN0Pcs ++
  [BitVec.ofNat 32 (2 * 1236), BitVec.ofNat 32 (2 * 1237), BitVec.ofNat 32 (2 * 1238)] ++
    cnegNPcs ++
  [BitVec.ofNat 32 (2 * 1239), BitVec.ofNat 32 (2 * 1240), BitVec.ofNat 32 (2 * 1241),
   BitVec.ofNat 32 (2 * 1242)] ++ feMulModNPcs ++
  [BitVec.ofNat 32 (2 * 1243), BitVec.ofNat 32 (2 * 1244), BitVec.ofNat 32 (2 * 1245),
   BitVec.ofNat 32 (2 * 1246)] ++ feMulModNPcs ++
  [BitVec.ofNat 32 (2 * 1247), BitVec.ofNat 32 (2 * 1248), BitVec.ofNat 32 (2 * 1249),
   BitVec.ofNat 32 (2 * 1250)] ++ feMulModNPcs

noncomputable def c2Wave13aPcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1251)] ++ inlineWaitEvPcs 1252

noncomputable def c2Wave13bPcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1255), BitVec.ofNat 32 (2 * 1256)] ++ c2Pop19_8Pcs ++
  [BitVec.ofNat 32 (2 * 1257), BitVec.ofNat 32 (2 * 1258)] ++ csubN0Pcs ++
  [BitVec.ofNat 32 (2 * 1259), BitVec.ofNat 32 (2 * 1260), BitVec.ofNat 32 (2 * 1261),
   BitVec.ofNat 32 (2 * 1262)] ++ feMulModNPcs ++
  [BitVec.ofNat 32 (2 * 1263), BitVec.ofNat 32 (2 * 1264), BitVec.ofNat 32 (2 * 1265),
   BitVec.ofNat 32 (2 * 1266)] ++ addModNPcs ++
  [BitVec.ofNat 32 (2 * 1267), BitVec.ofNat 32 (2 * 1268)] ++ c2Push16_8Pcs ++
  [BitVec.ofNat 32 (2 * 1269), BitVec.ofNat 32 (2 * 1270)] ++ fifoLoopPcs 1271 8 ++
  [BitVec.ofNat 32 (2 * 1276), BitVec.ofNat 32 (2 * 1277)]

/-! ## 2. Waves 11a–11d (`0x0990 .. 0x09a0`): Depth-8-Safe Drain `(k_inv, sign, R2_n, d) ← x18` -/

theorem c2Wave11a_p3PopKinv_io {oldK kInv rest2 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1224))
    (hsp : ks₀.data.regs.get .sp = c2Sp)
    (hoL : oldK.length = 8) (hkL : kInv.length = 8)
    (hmem : ks₀.data.dmem =⋆ WordsAt c2Sp3 oldK ⋆ R)
    (hf2 : (shared₀.fifos.get 2).entries = kInv ++ rest2) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave11aPcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' (kInv.map (.fifoPop 2)) c2Wave11aPcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1227) ∧
      (ks'.data.dmem =⋆ WordsAt c2Sp3 kInv ⋆ R) ∧
      ks'.data.regs.get .sp = c2Sp3 ∧
      (shared'.fifos.get 2).entries = rest2 ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨cSet, cJal, _⟩ := c2_p3_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1, ha0_1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cSet (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1226) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .sp = c2Sp3 ∧ ms.data.regs.get .a0 = c2Sp3) (by
      refine sl_addi (v := c2Sp3) (by rw [hsp]; decide) fun q1 hq1 => ?_
      refine sl_add (v := c2Sp3) (by rw [hq1]; rget_simp) fun q2 hq2 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_p3 rfl, rfl,
        by rw [hq2, hq1]; rget_simp, by rw [hq2]; rget_simp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJal (tgtOff := 2 * 1075) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm2, hdm1])
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, hsp3, hf3, hf3o, hev3, hfl3, hdom3, hoff3⟩ :=
    c2Pop18_8_io (ptr := c2Sp3) (sp := c2Sp3) (ra := BitVec.ofNat 32 (2 * 1227))
      (olds := oldK) (vs := kInv) (rest2 := rest2) (R := R)
      hR2 hloc2 hpc2 c2Sp3_aligned (by decide) hoL hkL
      (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact hsp1)
      (by rw [hr2]; rget_simp; decide) (by rw [hdm2, hdm1]; exact hmem)
      (by rw [hsh2f, hsh1f]; exact hf2)
  have hEall := coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3
  have hPcs : (blockPcs 0#32 (2 * 1224)
      [(2, ⟨.ADDI .sp .sp (.int64 32)⟩), (2, ⟨.ADD .a0 .x0 .sp⟩)] ++
      [BitVec.ofNat 32 (2 * 1226)]) ++ c2Pop18_8Pcs = c2Wave11aPcs := by
    have hb : blockPcs 0#32 (2 * 1224)
        [(2, ⟨.ADDI .sp .sp (.int64 32)⟩), (2, ⟨.ADD .a0 .x0 .sp⟩)] =
        [BitVec.ofNat 32 (2 * 1224), BitVec.ofNat 32 (2 * 1225)] := by
      simp only [blockPcs, BitVec.zero_add]
    rw [hb]; simp only [c2Wave11aPcs, List.append_assoc]; rfl
  exact ⟨c3, sh3, ks3,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR3, by rw [hpc3]; decide, hdm3, hsp3, hf3,
    fun f hf => by rw [hf3o f hf, hsh2f, hsh1f], by rw [hev3, hsh2e, hsh1e],
    by rw [hfl3, hsh2fl, hsh1fl], fun a => by rw [hdom3 a, hdm2, hdm1],
    bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdm1]) (by rw [hsh2fl, hsh1fl])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm1]) hsh1fl hoff1 hoff2) hoff3⟩

theorem c2Wave11b_p3PopSign_io {signOld signVal : BitVec 32} {rest2 : List (BitVec 32)}
    {R : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1227))
    (hsp : ks₀.data.regs.get .sp = c2Sp3)
    (hmem : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec signOld).At (c2Sp3 + 192#32)) ⋆ R)
    (hf2 : (shared₀.fifos.get 2).entries = signVal :: rest2) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave11bPcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' [.fifoPop 2 signVal] c2Wave11bPcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1228) ∧
      (ks'.data.dmem =⋆ Eq ((UInt32.ofBitVec signVal).At (c2Sp3 + 192#32)) ⋆ R) ∧
      ks'.data.regs.get .sp = c2Sp3 ∧
      (shared'.fifos.get 2).entries = rest2 ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, cSw, _⟩ := c2_p3_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hr1, hdm1, hf1, _, hf1o, hev1, hfl1, hdom1, hoff1⟩ :=
    step_swPopFifo_ex (old := signOld) (v := signVal) (rest := rest2) (R := R)
      hrel₀ hlocal₀ hpc₀ (Or.inl rfl) cSw (by decide)
      (by rw [hsp]; exact hmem) (by rw [hsp]; decide) hf2
  exact ⟨c1, sh1, ks1, hE1, hR1, hpc1.trans (pcAt_eq_p3 rfl),
    by rw [hsp] at hdm1; exact hdm1, by rw [hr1]; exact hsp, hf1, hf1o, hev1, hfl1, hdom1, hoff1⟩

theorem c2Wave11c_p3PopR2n_io {oldR2 r2n rest2 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1228))
    (hsp : ks₀.data.regs.get .sp = c2Sp3)
    (hoL : oldR2.length = 8) (hrL : r2n.length = 8)
    (hmem : ks₀.data.dmem =⋆ WordsAt (c2Sp3 + 64#32) oldR2 ⋆ R)
    (hf2 : (shared₀.fifos.get 2).entries = r2n ++ rest2) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave11cPcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' (r2n.map (.fifoPop 2)) c2Wave11cPcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1230) ∧
      (ks'.data.dmem =⋆ WordsAt (c2Sp3 + 64#32) r2n ⋆ R) ∧
      ks'.data.regs.get .sp = c2Sp3 ∧
      (shared'.fifos.get 2).entries = rest2 ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, cSet, cJal, _⟩ := c2_p3_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cSet (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1229) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp3 + 64#32 ∧ ms.data.regs.get .sp = c2Sp3) (by
      refine sl_addi (v := c2Sp3 + 64#32) (by rw [hsp]; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_p3 rfl, rfl,
        by rw [hq1]; rget_simp, by rw [hq1]; rget_simp; exact hsp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJal (tgtOff := 2 * 1075) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm2, hdm1])
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, hsp3, hf3, hf3o, hev3, hfl3, hdom3, hoff3⟩ :=
    c2Pop18_8_io (ptr := c2Sp3 + 64#32) (sp := c2Sp3) (ra := BitVec.ofNat 32 (2 * 1230))
      (olds := oldR2) (vs := r2n) (rest2 := rest2) (R := R)
      hR2 hloc2 hpc2 (by decide) (by decide) hoL hrL
      (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact hsp1)
      (by rw [hr2]; rget_simp; decide) (by rw [hdm2, hdm1]; exact hmem)
      (by rw [hsh2f, hsh1f]; exact hf2)
  have hEall := coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3
  have hPcs : (blockPcs 0#32 (2 * 1228) [(2, ⟨.ADDI .a0 .sp (.int64 64)⟩)] ++
      [BitVec.ofNat 32 (2 * 1229)]) ++ c2Pop18_8Pcs = c2Wave11cPcs := by
    have hb : blockPcs 0#32 (2 * 1228) [(2, ⟨.ADDI .a0 .sp (.int64 64)⟩)] =
        [BitVec.ofNat 32 (2 * 1228)] := by simp only [blockPcs, BitVec.zero_add]
    rw [hb]; simp only [c2Wave11cPcs, List.append_assoc]; rfl
  exact ⟨c3, sh3, ks3,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR3, by rw [hpc3]; decide, hdm3, hsp3, hf3,
    fun f hf => by rw [hf3o f hf, hsh2f, hsh1f], by rw [hev3, hsh2e, hsh1e],
    by rw [hfl3, hsh2fl, hsh1fl], fun a => by rw [hdom3 a, hdm2, hdm1],
    bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdm1]) (by rw [hsh2fl, hsh1fl])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm1]) hsh1fl hoff1 hoff2) hoff3⟩

theorem c2Wave11d_p3PopD_io {oldD d rest2 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1230))
    (hsp : ks₀.data.regs.get .sp = c2Sp3)
    (hoL : oldD.length = 8) (hdL : d.length = 8)
    (hmem : ks₀.data.dmem =⋆ WordsAt (c2Sp3 + 160#32) oldD ⋆ R)
    (hf2 : (shared₀.fifos.get 2).entries = d ++ rest2) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave11dPcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' (d.map (.fifoPop 2)) c2Wave11dPcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1232) ∧
      (ks'.data.dmem =⋆ WordsAt (c2Sp3 + 160#32) d ⋆ R) ∧
      ks'.data.regs.get .sp = c2Sp3 ∧
      (shared'.fifos.get 2).entries = rest2 ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, cSet, cJal, _⟩ := c2_p3_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cSet (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1231) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp3 + 160#32 ∧ ms.data.regs.get .sp = c2Sp3) (by
      refine sl_addi (v := c2Sp3 + 160#32) (by rw [hsp]; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_p3 rfl, rfl,
        by rw [hq1]; rget_simp, by rw [hq1]; rget_simp; exact hsp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJal (tgtOff := 2 * 1075) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm2, hdm1])
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, hsp3, hf3, hf3o, hev3, hfl3, hdom3, hoff3⟩ :=
    c2Pop18_8_io (ptr := c2Sp3 + 160#32) (sp := c2Sp3) (ra := BitVec.ofNat 32 (2 * 1232))
      (olds := oldD) (vs := d) (rest2 := rest2) (R := R)
      hR2 hloc2 hpc2 (by decide) (by decide) hoL hdL
      (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact hsp1)
      (by rw [hr2]; rget_simp; decide) (by rw [hdm2, hdm1]; exact hmem)
      (by rw [hsh2f, hsh1f]; exact hf2)
  have hEall := coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3
  have hPcs : (blockPcs 0#32 (2 * 1230) [(2, ⟨.ADDI .a0 .sp (.int64 160)⟩)] ++
      [BitVec.ofNat 32 (2 * 1231)]) ++ c2Pop18_8Pcs = c2Wave11dPcs := by
    have hb : blockPcs 0#32 (2 * 1230) [(2, ⟨.ADDI .a0 .sp (.int64 160)⟩)] =
        [BitVec.ofNat 32 (2 * 1230)] := by simp only [blockPcs, BitVec.zero_add]
    rw [hb]; simp only [c2Wave11dPcs, List.append_assoc]; rfl
  exact ⟨c3, sh3, ks3,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR3, by rw [hpc3]; decide, hdm3, hsp3, hf3,
    fun f hf => by rw [hf3o f hf, hsh2f, hsh1f], by rw [hev3, hsh2e, hsh1e],
    by rw [hfl3, hsh2fl, hsh1fl], fun a => by rw [hdom3 a, hdm2, hdm1],
    bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdm1]) (by rw [hsh2fl, hsh1fl])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm1]) hsh1fl hoff1 hoff2) hoff3⟩

/-! ## 3. Wave 12 (`0x09a0 .. 0x09c6`): Pure CT Mod-`N` Precomp (`d_m`, `dk_m`, `zk`) -/

private theorem c2Wave12a_csubCneg_io {stk12 kInv z : List (BitVec 32)} {signNeg : Bool}
    {R : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1232))
    (hsp : ks₀.data.regs.get .sp = c2Sp3)
    (hstkL : stk12.length = 12) (hkL : kInv.length = 8) (hzL : z.length = 8)
    (hkPos : signNeg = true → 0 < csubN (evalWords32 kInv))
    (hmem : ks₀.data.dmem =⋆ WordsAt 0x0a90#32 constNWords ⋆ WordsAt (c2Sp3 - 48#32) stk12 ⋆
      WordsAt c2Sp3 kInv ⋆
      Eq ((UInt32.ofBitVec (if signNeg then BitVec.allOnes 32 else 0#32)).At (c2Sp3 + 192#32)) ⋆
      WordsAt (c2Sp3 + 224#32) z ⋆ R) :
    let zVal := csubN (evalWords32 z)
    let kVal := if signNeg then n256 - csubN (evalWords32 kInv) else csubN (evalWords32 kInv)
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (stk' kInv' z' : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length =
        ([BitVec.ofNat 32 (2 * 1232), BitVec.ofNat 32 (2 * 1233)] ++ csubN0Pcs ++
         [BitVec.ofNat 32 (2 * 1234), BitVec.ofNat 32 (2 * 1235)] ++ csubN0Pcs ++
         [BitVec.ofNat 32 (2 * 1236), BitVec.ofNat 32 (2 * 1237), BitVec.ofNat 32 (2 * 1238)] ++
         cnegNPcs).length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' []
          ([BitVec.ofNat 32 (2 * 1232), BitVec.ofNat 32 (2 * 1233)] ++ csubN0Pcs ++
           [BitVec.ofNat 32 (2 * 1234), BitVec.ofNat 32 (2 * 1235)] ++ csubN0Pcs ++
           [BitVec.ofNat 32 (2 * 1236), BitVec.ofNat 32 (2 * 1237), BitVec.ofNat 32 (2 * 1238)] ++
           cnegNPcs)) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1239) ∧
      stk'.length = 12 ∧ kInv'.length = 8 ∧ z'.length = 8 ∧
      evalWords32 z' = zVal ∧ evalWords32 z' < n256 ∧
      evalWords32 kInv' = kVal ∧ evalWords32 kInv' < n256 ∧
      ks'.data.regs.get .sp = c2Sp3 ∧
      (ks'.data.dmem =⋆ WordsAt 0x0a90#32 constNWords ⋆ WordsAt (c2Sp3 - 48#32) stk' ⋆
        WordsAt c2Sp3 kInv' ⋆
        Eq ((UInt32.ofBitVec (if signNeg then BitVec.allOnes 32 else 0#32)).At (c2Sp3 + 192#32)) ⋆
        WordsAt (c2Sp3 + 224#32) z' ⋆ R) ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  intro zVal kVal
  obtain ⟨_, _, _, _, _, _, _, cZ0, cJalZ, cK0, cJalK, cNegSet, cJalNeg, _⟩ := c2_p3_chks
  obtain ⟨cand0, oRa0, oA00, oA10, oPad, hc0L, hSplit0⟩ := c2_stk12_split stk12 hstkL
  rw [hSplit0] at hmem
  -- 1. csub_n0(z)
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cZ0 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1233) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp3 + 224#32 ∧ ms.data.regs.get .sp = c2Sp3) (by
      refine sl_addi (v := c2Sp3 + 224#32) (by rw [hsp]; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_p3 rfl, rfl,
        by rw [hq1]; rget_simp, by rw [hq1]; rget_simp; exact hsp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJalZ (tgtOff := 2 * 788) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm2, hdm1])
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, ⟨z', cand1, hz'L, hc1L, hz'Val, hdm3⟩, _, hsp3, _, hdom3,
    hoff3⟩ :=
    csubN0_io (sp := c2Sp3) (valPtr := c2Sp3 + 224#32) (ra := BitVec.ofNat 32 (2 * 1234))
      (xs := z) (oldCand := cand0) (oRa := oRa0) (oA0 := oA00) (oA1 := oA10)
      (R := WordsAt c2Sp3 kInv ⋆
        Eq ((UInt32.ofBitVec (if signNeg then BitVec.allOnes 32 else 0#32)).At (c2Sp3 + 192#32)) ⋆
        Eq ((UInt32.ofBitVec oPad).At (c2Sp3 - 4#32)) ⋆ R)
      hR2 hloc2 (by rw [hpc2]; decide) c2Sp3_aligned (by decide) (by decide) hzL hc0L
      (by rw [hr2]; rget_simp; exact hsp1) (by rw [hr2]; rget_simp; exact ha0_1)
      (by rw [hr2]; rget_simp; decide) (by rw [hdm2, hdm1]; exact (congrFun (by ac_rfl) _).mp hmem)
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 := bioLocalSramDom_of_iff hloc2 hdom3
  -- 2. csub_n0(k_inv)
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, ha0_4, hsp4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 (by rw [hpc3]; decide) cK0 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1235) ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp3 ∧ ms.data.regs.get .sp = c2Sp3) (by
      refine sl_add (v := c2Sp3) (by rget_simp; exact hsp3) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_p3 rfl, rfl,
        by rw [hq1]; rget_simp, by rw [hq1]; rget_simp; exact hsp3⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm4])
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
    step_pureJal hR4 hloc4 hpc4 cJalK (tgtOff := 2 * 788) (by decide) (by decide)
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hloc5 : BioLocalSramDom ks5.data.dmem :=
    bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm5, hdm4])
  obtain ⟨c6, sh6, ks6, hE6, hR6, hpc6, ⟨k1, cand2, hk1L, hc2L, hk1Val, hdm6⟩, _, hsp6, _, hdom6,
    hoff6⟩ :=
    csubN0_io (sp := c2Sp3) (valPtr := c2Sp3) (ra := BitVec.ofNat 32 (2 * 1236))
      (xs := kInv) (oldCand := cand1)
      (oRa := BitVec.ofNat 32 (2 * 1234)) (oA0 := c2Sp3 + 224#32) (oA1 := 0#32)
      (R := WordsAt (c2Sp3 + 224#32) z' ⋆
        Eq ((UInt32.ofBitVec (if signNeg then BitVec.allOnes 32 else 0#32)).At (c2Sp3 + 192#32)) ⋆
        Eq ((UInt32.ofBitVec oPad).At (c2Sp3 - 4#32)) ⋆ R)
      hR5 hloc5 (by rw [hpc5]; decide) c2Sp3_aligned c2Sp3_aligned (by decide) hkL hc1L
      (by rw [hr5]; rget_simp; exact hsp4) (by rw [hr5]; rget_simp; exact ha0_4)
      (by rw [hr5]; rget_simp; decide) (by rw [hdm5, hdm4]; exact (congrFun (by ac_rfl) _).mp hdm3)
  have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
  have hloc6 := bioLocalSramDom_of_iff hloc5 hdom6
  -- 3. cneg_n(k_inv, sign)
  obtain ⟨c7, sh7, ks7, hE7, hR7, ⟨hpc7, hdm7, ha0_7, ha1_7, hsp7⟩, _, hoff7⟩ :=
    step_pureSL hR6 hloc6 (by rw [hpc6]; decide) cNegSet (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1238) ∧ ms.data.dmem = ks6.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp3 ∧
      ms.data.regs.get .a1 = (if signNeg then BitVec.allOnes 32 else 0#32) ∧
      ms.data.regs.get .sp = c2Sp3) (by
      refine sl_add (v := c2Sp3) (by rget_simp; exact hsp6) fun q1 hq1 => ?_
      refine sl_lw (v := UInt32.ofBitVec (if signNeg then BitVec.allOnes 32 else 0#32))
        (R := WordsAt c2Sp3 k1 ⋆ WordsAt 0x0a90#32 constNWords ⋆
          WordsAt (c2Sp3 - 48#32) cand2 ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (2 * 1236))).At (c2Sp3 - 16#32)) ⋆
          Eq ((UInt32.ofBitVec c2Sp3).At (c2Sp3 - 12#32)) ⋆
          Eq ((UInt32.ofBitVec 0#32).At (c2Sp3 - 8#32)) ⋆
          WordsAt (c2Sp3 + 224#32) z' ⋆ Eq ((UInt32.ofBitVec oPad).At (c2Sp3 - 4#32)) ⋆ R)
        (by rw [hq1]; rget_simp; rw [hsp6]; exact (congrFun (by ac_rfl) _).mp hdm6)
        (by rw [hq1]; rget_simp; rw [hsp6]; decide) fun q2 hq2 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_p3 rfl, rfl,
        by rw [hq2, hq1]; rget_simp, by rw [hq2]; rget_simp,
        by rw [hq2, hq1]; rget_simp; exact hsp6⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
  have hloc7 : BioLocalSramDom ks7.data.dmem := bioLocalSramDom_of_iff hloc6 (by intro a; rw [hdm7])
  obtain ⟨c8, sh8, ks8, hE8, hR8, hpc8, hr8, hdm8, _, hoff8⟩ :=
    step_pureJal hR7 hloc7 hpc7 cJalNeg (tgtOff := 2 * 812) (by decide) (by decide)
  have ⟨hsh8f, hsh8e, hsh8fl⟩ := coreIoExec_comm_nil hE8
  have hloc8 : BioLocalSramDom ks8.data.dmem :=
    bioLocalSramDom_of_iff hloc6 (by intro a; rw [hdm8, hdm7])
  have hk1Lt : evalWords32 k1 < n256 := by rw [hk1Val]; exact csubN_lt_n256_of_len8 hkL
  obtain ⟨c9, sh9, ks9, hE9, hR9, hpc9, ⟨kInv', cand3, hk'L, hc3L, hk'Val, hdm9⟩, _, hsp9, _,
    hdom9, hoff9⟩ :=
    cnegN_io signNeg (sp := c2Sp3) (valPtr := c2Sp3) (ra := BitVec.ofNat 32 (2 * 1239))
      (xs := k1) (oldCand := cand2)
      (oRa := BitVec.ofNat 32 (2 * 1236)) (oA0 := c2Sp3) (oA1 := 0#32)
      (R := WordsAt (c2Sp3 + 224#32) z' ⋆
        Eq ((UInt32.ofBitVec (if signNeg then BitVec.allOnes 32 else 0#32)).At (c2Sp3 + 192#32)) ⋆
        Eq ((UInt32.ofBitVec oPad).At (c2Sp3 - 4#32)) ⋆ R)
      hR8 hloc8 (by rw [hpc8]; decide) c2Sp3_aligned c2Sp3_aligned (by decide) hk1L hc2L hk1Lt
      (by rw [hr8]; rget_simp; exact hsp7) (by rw [hr8]; rget_simp; exact ha0_7)
      (by rw [hr8]; rget_simp; exact ha1_7) (by rw [hr8]; rget_simp; decide)
      (by rw [hdm8, hdm7]; exact (congrFun (by ac_rfl) _).mp hdm6)
  have ⟨hsh9f, hsh9e, hsh9fl⟩ := coreIoExec_comm_nil hE9
  obtain ⟨stk', hstk'L, hJoin⟩ := c2_stk12_join cand3 hc3L (BitVec.ofNat 32 (2 * 1239)) c2Sp3
    (if signNeg then BitVec.allOnes 32 else 0#32) oPad
  have hE13 := coreIoExec_chain_nilR (coreIoExec_chain_nilR hE1 hE2) hE3
  have hE16 :=
    coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE13 hE4) hE5) hE6
  have hEall :=
    coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE16 hE7) hE8) hE9
  have hPcs : (((((((blockPcs 0#32 (2 * 1232) [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩)] ++
      [BitVec.ofNat 32 (2 * 1233)]) ++ csubN0Pcs) ++
      blockPcs 0#32 (2 * 1234) [(2, ⟨.ADD .a0 .x0 .sp⟩)]) ++ [BitVec.ofNat 32 (2 * 1235)]) ++
      csubN0Pcs) ++
        blockPcs 0#32 (2 * 1236) [(2, ⟨.ADD .a0 .x0 .sp⟩), (2, ⟨.LW .a1 ⟨.sp, .int64 192⟩⟩)]) ++
      [BitVec.ofNat 32 (2 * 1238)]) ++ cnegNPcs =
      [BitVec.ofNat 32 (2 * 1232), BitVec.ofNat 32 (2 * 1233)] ++ csubN0Pcs ++
      [BitVec.ofNat 32 (2 * 1234), BitVec.ofNat 32 (2 * 1235)] ++ csubN0Pcs ++
      [BitVec.ofNat 32 (2 * 1236), BitVec.ofNat 32 (2 * 1237), BitVec.ofNat 32 (2 * 1238)] ++
        cnegNPcs := by
    have b1 : blockPcs 0#32 (2 * 1232) [(2,
      ⟨.ADDI .a0 .sp (.int64 224)⟩)] = [BitVec.ofNat 32 (2 * 1232)] := by
      simp only [blockPcs, BitVec.zero_add]
    have b2 : blockPcs 0#32 (2 * 1234) [(2, ⟨.ADD .a0 .x0 .sp⟩)] = [BitVec.ofNat 32 (2 * 1234)] :=
      by
      simp only [blockPcs, BitVec.zero_add]
    have b3 : blockPcs 0#32 (2 * 1236) [(2, ⟨.ADD .a0 .x0 .sp⟩), (2, ⟨.LW .a1 ⟨.sp, .int64 192⟩⟩)] =
        [BitVec.ofNat 32 (2 * 1236), BitVec.ofNat 32 (2 * 1237)] := by
      simp only [blockPcs, BitVec.zero_add]
    rw [b1, b2, b3]; simp only [List.append_assoc]; rfl
  have hk'Eq : evalWords32 kInv' = kVal := by rw [hk'Val, hk1Val]
  have hk'Lt : evalWords32 kInv' < n256 := by
    rw [hk'Eq]; dsimp only [kVal]
    cases hsn : signNeg
    · simpa [hsn] using csubN_lt_n256_of_len8 hkL
    · have hp := hkPos hsn; have hl := csubN_lt_n256_of_len8 hkL; simp only [↓reduceIte]; omega
  have hoffAll : bioOffDmemPreserved 2 ks₀.data.dmem shared₀ sh9 := by
    have d3 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom3 a, hdm2, hdm1]
    have d6 : ∀ a, a ∈ ks6.data.dmem ↔ a ∈ ks₀.data.dmem := fun a =>
      by rw [hdom6 a, hdm5, hdm4, d3 a]
    have f2 : sh2.filter = shared₀.filter := by rw [hsh2fl, hsh1fl]
    have f3 : sh3.filter = shared₀.filter := by rw [hsh3fl, f2]
    have f4 : sh4.filter = shared₀.filter := by rw [hsh4fl, f3]
    have f5 : sh5.filter = shared₀.filter := by rw [hsh5fl, f4]
    have f6 : sh6.filter = shared₀.filter := by rw [hsh6fl, f5]
    have f7 : sh7.filter = shared₀.filter := by rw [hsh7fl, f6]
    exact bioOffDmemPreserved_trans'' (fun a => by rw [hdm8, hdm7, d6 a]) (by rw [hsh8fl, f7])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm7, d6 a]) f7
        (bioOffDmemPreserved_trans'' d6 f6
          (bioOffDmemPreserved_trans'' (fun a => by rw [hdm5, hdm4, d3 a]) f5
            (bioOffDmemPreserved_trans'' (fun a => by rw [hdm4, d3 a]) f4
              (bioOffDmemPreserved_trans'' d3 f3
                (bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdm1]) f2
                  (bioOffDmemPreserved_trans'' (fun a => by rw [hdm1]) hsh1fl hoff1 hoff2)
                  hoff3) hoff4) hoff5) hoff6) hoff7) hoff8) hoff9
  exact ⟨c9, sh9, ks9, stk', kInv', z',
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR9, by rw [hpc9]; decide, hstk'L, hk'L, hz'L,
    hz'Val, by rw [hz'Val]; exact csubN_lt_n256_of_len8 hzL, hk'Eq, hk'Lt, hsp9,
    by rw [← hJoin]; exact (congrFun (by ac_rfl) _).mp hdm9,
    by rw [hsh9f, hsh8f, hsh7f, hsh6f, hsh5f, hsh4f, hsh3f, hsh2f, hsh1f],
    by rw [hsh9e, hsh8e, hsh7e, hsh6e, hsh5e, hsh4e, hsh3e, hsh2e, hsh1e],
    by rw [hsh9fl, hsh8fl, hsh7fl, hsh6fl, hsh5fl, hsh4fl, hsh3fl, hsh2fl, hsh1fl],
    fun a => by rw [hdom9 a, hdm8, hdm7, hdom6 a, hdm5, hdm4, hdom3 a, hdm2, hdm1], hoffAll⟩

theorem c2Wave12_p3Precomp_io {stk12 kInv oldDk r2n d z : List (BitVec 32)} {signNeg : Bool}
    {R : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1232))
    (hsp : ks₀.data.regs.get .sp = c2Sp3)
    (hstkL : stk12.length = 12) (hkL : kInv.length = 8) (hdkL : oldDk.length = 8)
    (hr2L : r2n.length = 8) (hdL : d.length = 8) (hzL : z.length = 8)
    (hkPos : signNeg = true → 0 < csubN (evalWords32 kInv))
    (hdLt : evalWords32 d < n256) (hr2Lt : evalWords32 r2n < n256)
    (hmem : ks₀.data.dmem =⋆ WordsAt 0x0a90#32 constNWords ⋆ WordsAt (c2Sp3 - 48#32) stk12 ⋆
      WordsAt c2Sp3 kInv ⋆ WordsAt (c2Sp3 + 32#32) oldDk ⋆ WordsAt (c2Sp3 + 64#32) r2n ⋆
      WordsAt (c2Sp3 + 160#32) d ⋆
      Eq ((UInt32.ofBitVec (if signNeg then BitVec.allOnes 32 else 0#32)).At (c2Sp3 + 192#32)) ⋆
      WordsAt (c2Sp3 + 224#32) z ⋆ R) :
    let zVal := csubN (evalWords32 z)
    let kVal := if signNeg then n256 - csubN (evalWords32 kInv) else csubN (evalWords32 kInv)
    let dmVal := ordMontMul (evalWords32 d) (evalWords32 r2n)
    let dkmVal := ordMontMul dmVal kVal
    let zkVal := ordMontMul zVal kVal
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (stk' kInv' dkM zk dM z' : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = c2Wave12Pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' [] c2Wave12Pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1251) ∧
      stk'.length = 12 ∧ kInv'.length = 8 ∧ dkM.length = 8 ∧ zk.length = 8 ∧
      dM.length = 8 ∧ z'.length = 8 ∧
      evalWords32 dkM = dkmVal ∧ evalWords32 dkM < n256 ∧
      evalWords32 zk = zkVal ∧ evalWords32 zk < n256 ∧
      ks'.data.regs.get .sp = c2Sp3 ∧
      (ks'.data.dmem =⋆ WordsAt 0x0a90#32 constNWords ⋆ WordsAt (c2Sp3 - 48#32) stk' ⋆
        WordsAt c2Sp3 kInv' ⋆ WordsAt (c2Sp3 + 32#32) dkM ⋆ WordsAt (c2Sp3 + 64#32) zk ⋆
        WordsAt (c2Sp3 + 160#32) dM ⋆
        Eq ((UInt32.ofBitVec (if signNeg then BitVec.allOnes 32 else 0#32)).At (c2Sp3 + 192#32)) ⋆
        WordsAt (c2Sp3 + 224#32) z' ⋆ R) ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  intro zVal kVal dmVal dkmVal zkVal
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, cM1Set, cM1Jal, cM2Set, cM2Jal, cM3Set, cM3Jal,
    _⟩ :=
    c2_p3_chks
  obtain ⟨c0, sh0, ks0, stk0, kInv', z', hE0, hR0, hpc0, hstk0L, hk'L, hz'L, hz'Val, hz'Lt,
      hk'Val, hk'Lt, hsp0, hdm0, hf0, hev0, hfl0, hdom0, hoff0⟩ :=
    c2Wave12a_csubCneg_io (stk12 := stk12) (kInv := kInv) (z := z) (signNeg := signNeg)
      (R := WordsAt (c2Sp3 + 32#32) oldDk ⋆ WordsAt (c2Sp3 + 64#32) r2n ⋆
        WordsAt (c2Sp3 + 160#32) d ⋆ R)
      hrel₀ hlocal₀ hpc₀ hsp hstkL hkL hzL hkPos ((congrFun (by ac_rfl) _).mp hmem)
  have hloc0 := bioLocalSramDom_of_iff hlocal₀ hdom0
  -- 1. d_m := fe_mul_mod_n(d, R2_n) at 160(sp')
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, ha1_1, ha2_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hR0 hloc0 hpc0 cM1Set (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1242) ∧ ms.data.dmem = ks0.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp3 + 160#32 ∧ ms.data.regs.get .a1 = c2Sp3 + 160#32 ∧
      ms.data.regs.get .a2 = c2Sp3 + 64#32 ∧ ms.data.regs.get .sp = c2Sp3) (by
      refine sl_addi (v := c2Sp3 + 160#32) (by rw [hsp0]; rfl) fun q1 hq1 => ?_
      refine sl_add (v := c2Sp3 + 160#32) (by rw [hq1]; rget_simp) fun q2 hq2 => ?_
      refine sl_addi (v := c2Sp3 + 64#32)
        (by rw [hq2, hq1]; rget_simp; rw [hsp0]; rfl) fun q3 hq3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_p3 rfl, rfl,
        by rw [hq3, hq2, hq1]; rget_simp, by rw [hq3, hq2]; rget_simp,
        by rw [hq3]; rget_simp, by rw [hq3, hq2, hq1]; rget_simp; exact hsp0⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hloc0 (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cM1Jal (tgtOff := 2 * 894) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem :=
    bioLocalSramDom_of_iff hloc0 (by intro a; rw [hdm2, hdm1])
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, ⟨dM, stk1, hdmL, hstk1L, hdmVal, hdmLt, hdm3⟩, _, hsp3, _,
    hdom3, hoff3⟩ :=
    feMulModN_io (sp := c2Sp3) (outPtr := c2Sp3 + 160#32) (aPtr := c2Sp3 + 160#32)
      (bPtr := c2Sp3 + 64#32) (ra := BitVec.ofNat 32 (2 * 1243))
      (oldWs := d) (as_ := d) (bs := r2n) (oldStk := stk0)
      (R := WordsAt c2Sp3 kInv' ⋆ WordsAt (c2Sp3 + 32#32) oldDk ⋆
        Eq ((UInt32.ofBitVec (if signNeg then BitVec.allOnes 32 else 0#32)).At (c2Sp3 + 192#32)) ⋆
        WordsAt (c2Sp3 + 224#32) z' ⋆ R)
      hR2 hloc2 (by rw [hpc2]; decide) c2Sp3_aligned (by decide) (by decide) (by decide) (by decide)
      hdL hdL hr2L hstk0L hdLt hr2Lt (by rw [hr2]; rget_simp; exact hsp1)
      (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact ha1_1)
      (by rw [hr2]; rget_simp; exact ha2_1) (by rw [hr2]; rget_simp; decide)
      (by rw [hdm2, hdm1]; exact (congrFun (by ac_rfl) _).mp hdm0) (Or.inl ⟨rfl, rfl⟩)
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 := bioLocalSramDom_of_iff hloc2 hdom3
  -- 2. dk_m := fe_mul_mod_n(d_m, k_inv') at 32(sp')
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, ha0_4, ha1_4, ha2_4, hsp4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 (by rw [hpc3]; decide) cM2Set (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1246) ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp3 + 32#32 ∧ ms.data.regs.get .a1 = c2Sp3 + 160#32 ∧
      ms.data.regs.get .a2 = c2Sp3 ∧ ms.data.regs.get .sp = c2Sp3) (by
      refine sl_addi (v := c2Sp3 + 32#32) (by rw [hsp3]; rfl) fun q1 hq1 => ?_
      refine sl_addi (v := c2Sp3 + 160#32) (by rw [hq1]; rget_simp; rw [hsp3]; rfl) fun q2 hq2 => ?_
      refine sl_add (v := c2Sp3) (by rw [hq2, hq1]; rget_simp; exact hsp3) fun q3 hq3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_p3 rfl, rfl,
        by rw [hq3, hq2, hq1]; rget_simp, by rw [hq3, hq2]; rget_simp,
        by rw [hq3]; rget_simp, by rw [hq3, hq2, hq1]; rget_simp; exact hsp3⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm4])
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
    step_pureJal hR4 hloc4 hpc4 cM2Jal (tgtOff := 2 * 894) (by decide) (by decide)
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hloc5 : BioLocalSramDom ks5.data.dmem :=
    bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm5, hdm4])
  obtain ⟨c6, sh6, ks6, hE6, hR6, hpc6, ⟨dkM, stk2, hdkmL, hstk2L, hdkmVal, hdkmLt, hdm6⟩, _, hsp6,
    _, hdom6, hoff6⟩ :=
    feMulModN_io (sp := c2Sp3) (outPtr := c2Sp3 + 32#32) (aPtr := c2Sp3 + 160#32)
      (bPtr := c2Sp3) (ra := BitVec.ofNat 32 (2 * 1247))
      (oldWs := oldDk) (as_ := dM) (bs := kInv') (oldStk := stk1)
      (R := WordsAt (c2Sp3 + 160#32) dM ⋆ (WordsAt (c2Sp3 + 64#32) r2n ⋆
        Eq ((UInt32.ofBitVec (if signNeg then BitVec.allOnes 32 else 0#32)).At (c2Sp3 + 192#32)) ⋆
        WordsAt (c2Sp3 + 224#32) z' ⋆ R))
      hR5 hloc5 (by rw [hpc5]; decide) c2Sp3_aligned (by decide) (by decide) c2Sp3_aligned
        (by decide)
      hdkL hdmL hk'L hstk1L hdmLt hk'Lt (by rw [hr5]; rget_simp; exact hsp4)
      (by rw [hr5]; rget_simp; exact ha0_4) (by rw [hr5]; rget_simp; exact ha1_4)
      (by rw [hr5]; rget_simp; exact ha2_4) (by rw [hr5]; rget_simp; decide)
      (by rw [hdm5, hdm4]; exact (congrFun (by ac_rfl) _).mp hdm3) (Or.inr ⟨_, rfl⟩)
  have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
  have hloc6 := bioLocalSramDom_of_iff hloc5 hdom6
  -- 3. zk := fe_mul_mod_n(z', k_inv') at 64(sp')
  obtain ⟨c7, sh7, ks7, hE7, hR7, ⟨hpc7, hdm7, ha0_7, ha1_7, ha2_7, hsp7⟩, _, hoff7⟩ :=
    step_pureSL hR6 hloc6 (by rw [hpc6]; decide) cM3Set (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1250) ∧ ms.data.dmem = ks6.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp3 + 64#32 ∧ ms.data.regs.get .a1 = c2Sp3 + 224#32 ∧
      ms.data.regs.get .a2 = c2Sp3 ∧ ms.data.regs.get .sp = c2Sp3) (by
      refine sl_addi (v := c2Sp3 + 64#32) (by rw [hsp6]; rfl) fun q1 hq1 => ?_
      refine sl_addi (v := c2Sp3 + 224#32) (by rw [hq1]; rget_simp; rw [hsp6]; rfl) fun q2 hq2 => ?_
      refine sl_add (v := c2Sp3) (by rw [hq2, hq1]; rget_simp; exact hsp6) fun q3 hq3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_p3 rfl, rfl,
        by rw [hq3, hq2, hq1]; rget_simp, by rw [hq3, hq2]; rget_simp,
        by rw [hq3]; rget_simp, by rw [hq3, hq2, hq1]; rget_simp; exact hsp6⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
  have hloc7 : BioLocalSramDom ks7.data.dmem := bioLocalSramDom_of_iff hloc6 (by intro a; rw [hdm7])
  obtain ⟨c8, sh8, ks8, hE8, hR8, hpc8, hr8, hdm8, _, hoff8⟩ :=
    step_pureJal hR7 hloc7 hpc7 cM3Jal (tgtOff := 2 * 894) (by decide) (by decide)
  have ⟨hsh8f, hsh8e, hsh8fl⟩ := coreIoExec_comm_nil hE8
  have hloc8 : BioLocalSramDom ks8.data.dmem :=
    bioLocalSramDom_of_iff hloc6 (by intro a; rw [hdm8, hdm7])
  obtain ⟨c9, sh9, ks9, hE9, hR9, hpc9, ⟨zk, stk3, hzkL, hstk3L, hzkVal, hzkLt, hdm9⟩, _, hsp9, _,
    hdom9, hoff9⟩ :=
    feMulModN_io (sp := c2Sp3) (outPtr := c2Sp3 + 64#32) (aPtr := c2Sp3 + 224#32)
      (bPtr := c2Sp3) (ra := BitVec.ofNat 32 (2 * 1251))
      (oldWs := r2n) (as_ := z') (bs := kInv') (oldStk := stk2)
      (R := WordsAt (c2Sp3 + 224#32) z' ⋆ (WordsAt (c2Sp3 + 32#32) dkM ⋆
        WordsAt (c2Sp3 + 160#32) dM ⋆
        Eq ((UInt32.ofBitVec (if signNeg then BitVec.allOnes 32 else 0#32)).At (c2Sp3 + 192#32)) ⋆
          R))
      hR8 hloc8 (by rw [hpc8]; decide) c2Sp3_aligned (by decide) (by decide) c2Sp3_aligned
        (by decide)
      hr2L hz'L hk'L hstk2L hz'Lt hk'Lt (by rw [hr8]; rget_simp; exact hsp7)
      (by rw [hr8]; rget_simp; exact ha0_7) (by rw [hr8]; rget_simp; exact ha1_7)
      (by rw [hr8]; rget_simp; exact ha2_7) (by rw [hr8]; rget_simp; decide)
      (by rw [hdm8, hdm7]; exact (congrFun (by ac_rfl) _).mp hdm6) (Or.inr ⟨_, rfl⟩)
  have ⟨hsh9f, hsh9e, hsh9fl⟩ := coreIoExec_comm_nil hE9
  have hE03 := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE0 hE1) hE2) hE3
  have hE06 :=
    coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE03 hE4) hE5) hE6
  have hEall :=
    coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE06 hE7) hE8) hE9
  have hPcs : ((((((((([BitVec.ofNat 32 (2 * 1232), BitVec.ofNat 32 (2 * 1233)] ++ csubN0Pcs ++
      [BitVec.ofNat 32 (2 * 1234), BitVec.ofNat 32 (2 * 1235)] ++ csubN0Pcs ++
      [BitVec.ofNat 32 (2 * 1236), BitVec.ofNat 32 (2 * 1237), BitVec.ofNat 32 (2 * 1238)] ++
        cnegNPcs) ++
      blockPcs 0#32 (2 * 1239) [(2, ⟨.ADDI .a0 .sp (.int64 160)⟩), (2, ⟨.ADD .a1 .x0 .a0⟩),
        (2, ⟨.ADDI .a2 .sp (.int64 64)⟩)]) ++ [BitVec.ofNat 32 (2 * 1242)]) ++ feMulModNPcs) ++
      blockPcs 0#32 (2 * 1243) [(2, ⟨.ADDI .a0 .sp (.int64 32)⟩), (2, ⟨.ADDI .a1 .sp (.int64 160)⟩),
        (2, ⟨.ADD .a2 .x0 .sp⟩)]) ++ [BitVec.ofNat 32 (2 * 1246)]) ++ feMulModNPcs) ++
      blockPcs 0#32 (2 * 1247) [(2, ⟨.ADDI .a0 .sp (.int64 64)⟩), (2, ⟨.ADDI .a1 .sp (.int64 224)⟩),
        (2, ⟨.ADD .a2 .x0 .sp⟩)]) ++ [BitVec.ofNat 32 (2 * 1250)]) ++ feMulModNPcs = c2Wave12Pcs :=
          by
    have b1 : blockPcs 0#32 (2 * 1239)
        [(2, ⟨.ADDI .a0 .sp (.int64 160)⟩), (2, ⟨.ADD .a1 .x0 .a0⟩), (2,
          ⟨.ADDI .a2 .sp (.int64 64)⟩)] =
        [BitVec.ofNat 32 (2 * 1239), BitVec.ofNat 32 (2 * 1240), BitVec.ofNat 32 (2 * 1241)] := by
      simp only [blockPcs, BitVec.zero_add]
    have b2 : blockPcs 0#32 (2 * 1243)
        [(2, ⟨.ADDI .a0 .sp (.int64 32)⟩), (2, ⟨.ADDI .a1 .sp (.int64 160)⟩), (2,
          ⟨.ADD .a2 .x0 .sp⟩)] =
        [BitVec.ofNat 32 (2 * 1243), BitVec.ofNat 32 (2 * 1244), BitVec.ofNat 32 (2 * 1245)] := by
      simp only [blockPcs, BitVec.zero_add]
    have b3 : blockPcs 0#32 (2 * 1247)
        [(2, ⟨.ADDI .a0 .sp (.int64 64)⟩), (2, ⟨.ADDI .a1 .sp (.int64 224)⟩), (2,
          ⟨.ADD .a2 .x0 .sp⟩)] =
        [BitVec.ofNat 32 (2 * 1247), BitVec.ofNat 32 (2 * 1248), BitVec.ofNat 32 (2 * 1249)] := by
      simp only [blockPcs, BitVec.zero_add]
    rw [b1, b2, b3]; simp only [c2Wave12Pcs, List.append_assoc]; rfl
  have hoffAll : bioOffDmemPreserved 2 ks₀.data.dmem shared₀ sh9 := by
    have d3 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a =>
      by rw [hdom3 a, hdm2, hdm1, hdom0 a]
    have d6 : ∀ a, a ∈ ks6.data.dmem ↔ a ∈ ks₀.data.dmem := fun a =>
      by rw [hdom6 a, hdm5, hdm4, d3 a]
    have f1 : sh1.filter = shared₀.filter := by rw [hsh1fl, hfl0]
    have f2 : sh2.filter = shared₀.filter := by rw [hsh2fl, f1]
    have f3 : sh3.filter = shared₀.filter := by rw [hsh3fl, f2]
    have f4 : sh4.filter = shared₀.filter := by rw [hsh4fl, f3]
    have f5 : sh5.filter = shared₀.filter := by rw [hsh5fl, f4]
    have f6 : sh6.filter = shared₀.filter := by rw [hsh6fl, f5]
    have f7 : sh7.filter = shared₀.filter := by rw [hsh7fl, f6]
    exact bioOffDmemPreserved_trans'' (fun a => by rw [hdm8, hdm7, d6 a]) (by rw [hsh8fl, f7])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm7, d6 a]) f7
        (bioOffDmemPreserved_trans'' d6 f6
          (bioOffDmemPreserved_trans'' (fun a => by rw [hdm5, hdm4, d3 a]) f5
            (bioOffDmemPreserved_trans'' (fun a => by rw [hdm4, d3 a]) f4
              (bioOffDmemPreserved_trans'' d3 f3
                (bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdm1, hdom0 a]) f2
                  (bioOffDmemPreserved_trans'' (fun a => by rw [hdm1, hdom0 a]) f1
                    (bioOffDmemPreserved_trans'' hdom0 hfl0 hoff0 hoff1) hoff2) hoff3)
                hoff4) hoff5) hoff6) hoff7) hoff8) hoff9
  exact ⟨c9, sh9, ks9, stk3, kInv', dkM, zk, dM, z',
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR9, by rw [hpc9]; decide, hstk3L, hk'L, hdkmL, hzkL, hdmL, hz'L,
    by rw [hdkmVal, hdmVal, hk'Val], hdkmLt, by rw [hzkVal, hz'Val, hk'Val], hzkLt, hsp9,
    (congrFun (by ac_rfl) _).mp hdm9,
    by rw [hsh9f, hsh8f, hsh7f, hsh6f, hsh5f, hsh4f, hsh3f, hsh2f, hsh1f, hf0],
    by rw [hsh9e, hsh8e, hsh7e, hsh6e, hsh5e, hsh4e, hsh3e, hsh2e, hsh1e, hev0],
    by rw [hsh9fl, hsh8fl, hsh7fl, hsh6fl, hsh5fl, hsh4fl, hsh3fl, hsh2fl, hsh1fl, hfl0],
    fun a => by rw [hdom9 a, hdm8, hdm7, hdom6 a, hdm5, hdm4, hdom3 a, hdm2, hdm1, hdom0 a],
    hoffAll⟩

/-! ## 4. Wave 13a (`0x09c6 .. 0x09ce`): Inline Wait & Clear `ev2` (`mask = 4#32`) -/

theorem c2Wave13a_p3WaitEv2_io {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1251))
    (hsp : ks₀.data.regs.get .sp = c2Sp3)
    (hready : (4#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave13aPcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.evWait 4#32 shared₀.aggregatedEvents, .evClr ((4#32).extractLsb' 0 24)] c2Wave13aPcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1255) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = c2Sp3 ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~((4#32).extractLsb' 0 24) ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cLi4, cM, cW, cC, _⟩ :=
    c2_p3_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cLi4 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1252) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = 4#32 ∧ ms.data.regs.get .sp = c2Sp3) (by
      refine sl_addi (v := 4#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_p3 rfl, rfl,
        by rw [hq1]; rget_simp, by rw [hq1]; rget_simp; exact hsp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hAgg1 : sh1.aggregatedEvents = shared₀.aggregatedEvents := by
    have h := (hE1 [0#30] (by simp [blockPcs])).comm_eq
    simp only [applyBioIoOps, List.foldl_nil] at h
    unfold BioSharedState.aggregatedEvents; rw [h.1, h.2.1, h.2.2.1]
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, hsp2, _, hf2, hev2, hfl2, hoff2⟩ :=
    bioInlineWaitEv_io (cid := 2) (h0 := 1252) (rs := .a0) (rd := .a1) (mask := 4#32) (sp := c2Sp3)
      (ra := ks1.data.regs.get .ra) hR1 hpc1 cM cW cC (by decide) (by decide) (by decide)
        (by decide)
      (by decide) (by decide) ha0_1 hsp1 rfl (Or.inr (by rw [hAgg1]; exact hready))
  have hEall := coreIoExec_chain_nilL hE1 hE2
  have hPcs : blockPcs 0#32 (2 * 1251) [(2, ⟨.ADDI .a0 .x0 (.int64 4)⟩)] ++
      inlineWaitEvPcs 1252 = c2Wave13aPcs := by
    simp only [blockPcs, BitVec.zero_add, c2Wave13aPcs]
  exact ⟨c2, sh2, ks2,
    fun clks hlen => by
      have h := coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs
      rwa [hAgg1] at h,
    hR2, hpc2, hdm2.trans hdm1, hsp2, by rw [hf2, hsh1f], by rw [hev2, hsh1e], by rw [hfl2, hsh1fl],
    bioOffDmemPreserved_trans'' (fun a => by rw [hdm1]) hsh1fl hoff1 hoff2⟩

/-! ## 5. Wave 13b (`0x09ce .. 0x09fc`): Pop `x ← x19`, Compute `(r, s)`, Push `(r, s)`, Set `ev4`
-/

theorem c2Wave13b_p3FinalRsPush_io {stk12 dkM zk oldX oldS x rest3 es0 es2 : List (BitVec 32)}
    {R : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1255))
    (hsp : ks₀.data.regs.get .sp = c2Sp3)
    (hstkL : stk12.length = 12) (hdkL : dkM.length = 8) (hzkL : zk.length = 8)
    (hoxL : oldX.length = 8) (hosL : oldS.length = 8) (hxL : x.length = 8)
    (hdkLt : evalWords32 dkM < n256) (hzkLt : evalWords32 zk < n256)
    (hmem : ks₀.data.dmem =⋆ WordsAt 0x0a90#32 constNWords ⋆ WordsAt (c2Sp3 - 48#32) stk12 ⋆
      WordsAt (c2Sp3 + 32#32) dkM ⋆ WordsAt (c2Sp3 + 64#32) zk ⋆
      WordsAt (c2Sp3 + 96#32) oldX ⋆ WordsAt (c2Sp3 + 128#32) oldS ⋆ R)
    (hf0 : (shared₀.fifos.get 0).entries = es0) (hcap0 : es0.length = 0)
    (hf2 : (shared₀.fifos.get 2).entries = es2) (hcap2 : es2.length = 0)
    (hf3 : (shared₀.fifos.get 3).entries = x ++ rest3) :
    let rVal := csubN (evalWords32 x)
    let sVal := (evalWords32 zk + ordMontMul rVal (evalWords32 dkM)) % n256
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (stk' rWs sWs : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = c2Wave13bPcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          (x.map (.fifoPop 3) ++ rWs.map (.fifoPush 0) ++ sWs.map (.fifoPush 2) ++
            [.evSet ((16#32).extractLsb' 0 24)]) c2Wave13bPcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1278) ∧
      stk'.length = 12 ∧ rWs.length = 8 ∧ sWs.length = 8 ∧
      evalWords32 rWs = rVal ∧ evalWords32 rWs < n256 ∧
      evalWords32 sWs = sVal ∧ evalWords32 sWs < n256 ∧
      ks'.data.regs.get .sp = c2Sp3 ∧
      (ks'.data.dmem =⋆ WordsAt 0x0a90#32 constNWords ⋆ WordsAt (c2Sp3 - 48#32) stk' ⋆
        WordsAt (c2Sp3 + 32#32) dkM ⋆ WordsAt (c2Sp3 + 64#32) zk ⋆
        WordsAt (c2Sp3 + 96#32) rWs ⋆ WordsAt (c2Sp3 + 128#32) sWs ⋆ R) ∧
      (shared'.fifos.get 0).entries = rWs ∧
      (shared'.fifos.get 1) = shared₀.fifos.get 1 ∧
      (shared'.fifos.get 2).entries = sWs ∧
      (shared'.fifos.get 3).entries = rest3 ∧
      shared'.eventBits = shared₀.eventBits ||| ((16#32).extractLsb' 0 24) ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  intro rVal sVal
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      cPopSet, cPopJal, cSubSet, cSubJal, cMulSet, cMulJal, cAddSet, cAddJal,
      cPRSet, cPRJal, cPSSet, cPSLw, cPSStep, cPSBne, cEvLi, cEvSet, _⟩ := c2_p3_chks
  -- 1. Pop x <- x19 into 96(sp')
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cPopSet (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1256) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp3 + 96#32 ∧ ms.data.regs.get .sp = c2Sp3) (by
      refine sl_addi (v := c2Sp3 + 96#32) (by rw [hsp]; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_p3 rfl, rfl,
        by rw [hq1]; rget_simp, by rw [hq1]; rget_simp; exact hsp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cPopJal (tgtOff := 2 * 1082) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem :=
    bioLocalSramDom_of_iff hlocal₀ (by intro a; rw [hdm2, hdm1])
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, hsp3, hf3', hf3o, hev3, hfl3, hdom3, hoff3⟩ :=
    c2Pop19_8_io (ptr := c2Sp3 + 96#32) (sp := c2Sp3) (ra := BitVec.ofNat 32 (2 * 1257))
      (olds := oldX) (vs := x) (rest3 := rest3)
      (R := WordsAt 0x0a90#32 constNWords ⋆ WordsAt (c2Sp3 - 48#32) stk12 ⋆
        WordsAt (c2Sp3 + 32#32) dkM ⋆ WordsAt (c2Sp3 + 64#32) zk ⋆
        WordsAt (c2Sp3 + 128#32) oldS ⋆ R)
      hR2 hloc2 hpc2 (by decide) (by decide) hoxL hxL
      (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact hsp1)
      (by rw [hr2]; rget_simp; decide) (by rw [hdm2, hdm1]; exact (congrFun (by ac_rfl) _).mp hmem)
      (by rw [hsh2f, hsh1f]; exact hf3)
  have hloc3 := bioLocalSramDom_of_iff hloc2 hdom3
  -- 2. r := csub_n0(x) at 96(sp')
  obtain ⟨cand0, oRa0, oA00, oA10, oPad, hc0L, hSplit0⟩ := c2_stk12_split stk12 hstkL
  rw [hSplit0] at hdm3
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, ha0_4, hsp4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 (by rw [hpc3]; decide) cSubSet (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1258) ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp3 + 96#32 ∧ ms.data.regs.get .sp = c2Sp3) (by
      refine sl_addi (v := c2Sp3 + 96#32) (by rw [hsp3]; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_p3 rfl, rfl,
        by rw [hq1]; rget_simp, by rw [hq1]; rget_simp; exact hsp3⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm4])
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
    step_pureJal hR4 hloc4 hpc4 cSubJal (tgtOff := 2 * 788) (by decide) (by decide)
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hloc5 : BioLocalSramDom ks5.data.dmem :=
    bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm5, hdm4])
  obtain ⟨c6, sh6, ks6, hE6, hR6, hpc6, ⟨rWs, cand1, hrL, hc1L, hrVal, hdm6⟩, _, hsp6, _, hdom6,
    hoff6⟩ :=
    csubN0_io (sp := c2Sp3) (valPtr := c2Sp3 + 96#32) (ra := BitVec.ofNat 32 (2 * 1259))
      (xs := x) (oldCand := cand0) (oRa := oRa0) (oA0 := oA00) (oA1 := oA10)
      (R := WordsAt (c2Sp3 + 32#32) dkM ⋆ WordsAt (c2Sp3 + 64#32) zk ⋆
        WordsAt (c2Sp3 + 128#32) oldS ⋆ Eq ((UInt32.ofBitVec oPad).At (c2Sp3 - 4#32)) ⋆ R)
      hR5 hloc5 (by rw [hpc5]; decide) c2Sp3_aligned (by decide) (by decide) hxL hc0L
      (by rw [hr5]; rget_simp; exact hsp4) (by rw [hr5]; rget_simp; exact ha0_4)
      (by rw [hr5]; rget_simp; decide) (by rw [hdm5, hdm4]; exact (congrFun (by ac_rfl) _).mp hdm3)
  have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
  have hloc6 := bioLocalSramDom_of_iff hloc5 hdom6
  obtain ⟨stk1, hstk1L, hJoin1⟩ :=
    c2_stk12_join cand1 hc1L (BitVec.ofNat 32 (2 * 1259)) (c2Sp3 + 96#32) 0#32 oPad
  have hdm6' : ks6.data.dmem =⋆ WordsAt (c2Sp3 + 128#32) oldS ⋆ WordsAt (c2Sp3 + 32#32) dkM ⋆
      WordsAt 0x0a90#32 constNWords ⋆ WordsAt (c2Sp3 - 48#32) stk1 ⋆
      (WordsAt (c2Sp3 + 96#32) rWs ⋆ (WordsAt (c2Sp3 + 64#32) zk ⋆ R)) := by
    rw [← hJoin1]; exact (congrFun (by ac_rfl) _).mp hdm6
  -- 3. r_dk := fe_mul_mod_n(r, dk_m) at 128(sp')
  obtain ⟨c7, sh7, ks7, hE7, hR7, ⟨hpc7, hdm7, ha0_7, ha1_7, ha2_7, hsp7⟩, _, hoff7⟩ :=
    step_pureSL hR6 hloc6 (by rw [hpc6]; decide) cMulSet (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1262) ∧ ms.data.dmem = ks6.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp3 + 128#32 ∧ ms.data.regs.get .a1 = c2Sp3 + 96#32 ∧
      ms.data.regs.get .a2 = c2Sp3 + 32#32 ∧ ms.data.regs.get .sp = c2Sp3) (by
      refine sl_addi (v := c2Sp3 + 128#32) (by rw [hsp6]; rfl) fun q1 hq1 => ?_
      refine sl_addi (v := c2Sp3 + 96#32) (by rw [hq1]; rget_simp; rw [hsp6]; rfl) fun q2 hq2 => ?_
      refine sl_addi (v := c2Sp3 + 32#32)
        (by rw [hq2, hq1]; rget_simp; rw [hsp6]; rfl) fun q3 hq3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_p3 rfl, rfl,
        by rw [hq3, hq2, hq1]; rget_simp, by rw [hq3, hq2]; rget_simp,
        by rw [hq3]; rget_simp, by rw [hq3, hq2, hq1]; rget_simp; exact hsp6⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
  have hloc7 : BioLocalSramDom ks7.data.dmem := bioLocalSramDom_of_iff hloc6 (by intro a; rw [hdm7])
  obtain ⟨c8, sh8, ks8, hE8, hR8, hpc8, hr8, hdm8, _, hoff8⟩ :=
    step_pureJal hR7 hloc7 hpc7 cMulJal (tgtOff := 2 * 894) (by decide) (by decide)
  have ⟨hsh8f, hsh8e, hsh8fl⟩ := coreIoExec_comm_nil hE8
  have hloc8 : BioLocalSramDom ks8.data.dmem :=
    bioLocalSramDom_of_iff hloc6 (by intro a; rw [hdm8, hdm7])
  have hrLt : evalWords32 rWs < n256 := by rw [hrVal]; exact csubN_lt_n256_of_len8 hxL
  obtain ⟨c9, sh9, ks9, hE9, hR9, hpc9, ⟨rdkWs, stk2, hrdkL, hstk2L, hrdkVal, hrdkLt, hdm9⟩, _,
    hsp9, _, hdom9, hoff9⟩ :=
    feMulModN_io (sp := c2Sp3) (outPtr := c2Sp3 + 128#32) (aPtr := c2Sp3 + 96#32)
      (bPtr := c2Sp3 + 32#32) (ra := BitVec.ofNat 32 (2 * 1263))
      (oldWs := oldS) (as_ := rWs) (bs := dkM) (oldStk := stk1)
      (R := WordsAt (c2Sp3 + 96#32) rWs ⋆ (WordsAt (c2Sp3 + 64#32) zk ⋆ R))
      hR8 hloc8 (by rw [hpc8]; decide) c2Sp3_aligned (by decide) (by decide) (by decide) (by decide)
      hosL hrL hdkL hstk1L hrLt hdkLt (by rw [hr8]; rget_simp; exact hsp7)
      (by rw [hr8]; rget_simp; exact ha0_7) (by rw [hr8]; rget_simp; exact ha1_7)
      (by rw [hr8]; rget_simp; exact ha2_7) (by rw [hr8]; rget_simp; decide)
      (by rw [hdm8, hdm7]; exact hdm6') (Or.inr ⟨_, rfl⟩)
  have ⟨hsh9f, hsh9e, hsh9fl⟩ := coreIoExec_comm_nil hE9
  have hloc9 := bioLocalSramDom_of_iff hloc8 hdom9
  -- 4. s := add_mod_n(zk, r_dk) at 128(sp')
  obtain ⟨cand2, oRa2, oA02, oA12, oPad2, hc2L, hSplit2⟩ := c2_stk12_split stk2 hstk2L
  rw [hSplit2] at hdm9
  obtain ⟨c10, sh10, ks10, hE10, hR10, ⟨hpc10, hdm10, ha0_10, ha1_10, ha2_10, hsp10⟩, _, hoff10⟩ :=
    step_pureSL hR9 hloc9 (by rw [hpc9]; decide) cAddSet (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1266) ∧ ms.data.dmem = ks9.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp3 + 128#32 ∧ ms.data.regs.get .a1 = c2Sp3 + 64#32 ∧
      ms.data.regs.get .a2 = c2Sp3 + 128#32 ∧ ms.data.regs.get .sp = c2Sp3) (by
      refine sl_addi (v := c2Sp3 + 128#32) (by rw [hsp9]; rfl) fun q1 hq1 => ?_
      refine sl_addi (v := c2Sp3 + 64#32) (by rw [hq1]; rget_simp; rw [hsp9]; rfl) fun q2 hq2 => ?_
      refine sl_add (v := c2Sp3 + 128#32) (by rw [hq2, hq1]; rget_simp) fun q3 hq3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_p3 rfl, rfl,
        by rw [hq3, hq2, hq1]; rget_simp, by rw [hq3, hq2]; rget_simp,
        by rw [hq3]; rget_simp, by rw [hq3, hq2, hq1]; rget_simp; exact hsp9⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh10f, hsh10e, hsh10fl⟩ := coreIoExec_comm_nil hE10
  have hloc10 : BioLocalSramDom ks10.data.dmem := bioLocalSramDom_of_iff hloc9
    (by intro a; rw [hdm10])
  obtain ⟨c11, sh11, ks11, hE11, hR11, hpc11, hr11, hdm11, _, hoff11⟩ :=
    step_pureJal hR10 hloc10 hpc10 cAddJal (tgtOff := 2 * 826) (by decide) (by decide)
  have ⟨hsh11f, hsh11e, hsh11fl⟩ := coreIoExec_comm_nil hE11
  have hloc11 : BioLocalSramDom ks11.data.dmem :=
    bioLocalSramDom_of_iff hloc9 (by intro a; rw [hdm11, hdm10])
  obtain ⟨c12, sh12, ks12, hE12, hR12, hpc12, ⟨sWs, cand3, cOut, hsL, hc3L, hsVal, hdm12⟩, _,
    hsp12, _, hdom12, hoff12⟩ :=
    addModN_io (sp := c2Sp3) (outPtr := c2Sp3 + 128#32) (xPtr := c2Sp3 + 64#32)
      (yPtr := c2Sp3 + 128#32) (ra := BitVec.ofNat 32 (2 * 1267))
      (oldWs := rdkWs) (xs := zk) (ys := rdkWs) (oldCand := cand2)
      (oRa := oRa2) (oA0 := oA02) (oA1 := oA12)
      (R := WordsAt (c2Sp3 + 32#32) dkM ⋆ WordsAt (c2Sp3 + 96#32) rWs ⋆
        Eq ((UInt32.ofBitVec oPad2).At (c2Sp3 - 4#32)) ⋆ R)
      hR11 hloc11 (by rw [hpc11]; decide) c2Sp3_aligned (by decide) (by decide) (by decide)
        (by decide)
      hrdkL hzkL hrdkL hc2L (by omega) (by rw [hr11]; rget_simp; exact hsp10)
      (by rw [hr11]; rget_simp; exact ha0_10) (by rw [hr11]; rget_simp; exact ha1_10)
      (by rw [hr11]; rget_simp; exact ha2_10) (by rw [hr11]; rget_simp; decide)
      (by rw [hdm11, hdm10]; exact (congrFun (by ac_rfl) _).mp hdm9) (Or.inl ⟨rfl, rfl⟩)
  have ⟨hsh12f, hsh12e, hsh12fl⟩ := coreIoExec_comm_nil hE12
  have hloc12 := bioLocalSramDom_of_iff hloc11 hdom12
  obtain ⟨stk', hstk'L, hJoin3⟩ :=
    c2_stk12_join cand3 hc3L (BitVec.ofNat 32 (2 * 1267)) (c2Sp3 + 128#32) cOut oPad2
  have hdm12' : ks12.data.dmem =⋆ WordsAt 0x0a90#32 constNWords ⋆ WordsAt (c2Sp3 - 48#32) stk' ⋆
      WordsAt (c2Sp3 + 32#32) dkM ⋆ WordsAt (c2Sp3 + 64#32) zk ⋆
      WordsAt (c2Sp3 + 96#32) rWs ⋆ WordsAt (c2Sp3 + 128#32) sWs ⋆ R := by
    rw [← hJoin3]; exact (congrFun (by ac_rfl) _).mp hdm12
  -- 5. Push r -> x16 (FIFO 0)
  obtain ⟨c13, sh13, ks13, hE13, hR13, ⟨hpc13, hdm13, ha0_13, hsp13⟩, _, hoff13⟩ :=
    step_pureSL hR12 hloc12 (by rw [hpc12]; decide) cPRSet (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1268) ∧ ms.data.dmem = ks12.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp3 + 96#32 ∧ ms.data.regs.get .sp = c2Sp3) (by
      refine sl_addi (v := c2Sp3 + 96#32) (by rw [hsp12]; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_p3 rfl, rfl,
        by rw [hq1]; rget_simp, by rw [hq1]; rget_simp; exact hsp12⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh13f, hsh13e, hsh13fl⟩ := coreIoExec_comm_nil hE13
  have hloc13 : BioLocalSramDom ks13.data.dmem := bioLocalSramDom_of_iff hloc12
    (by intro a; rw [hdm13])
  obtain ⟨c14, sh14, ks14, hE14, hR14, hpc14, hr14, hdm14, _, hoff14⟩ :=
    step_pureJal hR13 hloc13 hpc13 cPRJal (tgtOff := 2 * 1068) (by decide) (by decide)
  have ⟨hsh14f, hsh14e, hsh14fl⟩ := coreIoExec_comm_nil hE14
  have hloc14 : BioLocalSramDom ks14.data.dmem :=
    bioLocalSramDom_of_iff hloc12 (by intro a; rw [hdm14, hdm13])
  obtain ⟨c15, sh15, ks15, hE15, hR15, hpc15, hdm15, hsp15, hf15, hf15o, hev15, hfl15, hoff15⟩ :=
    c2Push16_8_io (ptr := c2Sp3 + 96#32) (sp := c2Sp3) (ra := BitVec.ofNat 32 (2 * 1269))
      (ws := rWs) (es0 := es0)
      (R := WordsAt 0x0a90#32 constNWords ⋆ WordsAt (c2Sp3 - 48#32) stk' ⋆
        WordsAt (c2Sp3 + 32#32) dkM ⋆ WordsAt (c2Sp3 + 64#32) zk ⋆ WordsAt (c2Sp3 + 128#32) sWs ⋆ R)
      hR14 hloc14 hpc14 (by decide) (by decide) hrL hcap0
      (by rw [hr14]; rget_simp; exact ha0_13) (by rw [hr14]; rget_simp; exact hsp13)
      (by
        rw [hr14]; rget_simp; decide)
          (by rw [hdm14, hdm13]; exact (congrFun (by ac_rfl) _).mp hdm12')
      (by rw [hsh14f, hsh13f, hsh12f, hsh11f, hsh10f, hsh9f, hsh8f, hsh7f, hsh6f, hsh5f, hsh4f,
              hf3o 0 (by decide), hsh2f, hsh1f]; exact hf0)
  have hloc15 : BioLocalSramDom ks15.data.dmem :=
    bioLocalSramDom_of_iff hloc12 (by intro a; rw [hdm15, hdm14, hdm13])
  -- 6. Push s -> x18 (FIFO 2) inline loop (h=1269..1275) + ev4 set (h=1276..1277)
  obtain ⟨c16, sh16, ks16, hE16, hR16, ⟨hpc16, hdm16, ha0_16, ha2_16, hsp16⟩, _, hoff16⟩ :=
    step_pureSL hR15 hloc15 (by rw [hpc15]; decide) cPSSet (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1271) ∧ ms.data.dmem = ks12.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp3 + 128#32 ∧ ms.data.regs.get .a2 = 8#32 ∧
      ms.data.regs.get .sp = c2Sp3) (by
      refine sl_addi (v := c2Sp3 + 128#32) (by rw [hsp15]; rfl) fun q1 hq1 => ?_
      refine sl_addi (v := 8#32) (by rget_simp; rfl) fun q2 hq2 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_p3 rfl, hdm15.trans (hdm14.trans hdm13),
        by rw [hq2, hq1]; rget_simp, by rw [hq2]; rget_simp,
        by rw [hq2, hq1]; rget_simp; exact hsp15⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh16f, hsh16e, hsh16fl⟩ := coreIoExec_comm_nil hE16
  have hloc16 : BioLocalSramDom ks16.data.dmem := bioLocalSramDom_of_iff hloc12
    (by intro a; rw [hdm16])
  obtain ⟨c17, sh17, ks17, hE17, hR17, hpc17, hdm17, _, _, hsp17, _, hf17, hf17o, hev17, hfl17,
    hoff17⟩ :=
    bioFifoPushChunk_io (cid := 2) (fid := 2) (h0 := 1271) (rem := 8) (ptr := c2Sp3 + 128#32)
      (sp := c2Sp3) (ra := ks16.data.regs.get .ra) (ws := sWs) (es := es2)
      (R := WordsAt 0x0a90#32 constNWords ⋆ WordsAt (c2Sp3 - 48#32) stk' ⋆
        WordsAt (c2Sp3 + 32#32) dkM ⋆ WordsAt (c2Sp3 + 64#32) zk ⋆ WordsAt (c2Sp3 + 96#32) rWs ⋆ R)
      hR16 hloc16 hpc16 (by decide) cPSLw cPSStep cPSBne (by decide)
      (by intro h; rw [h] at hsL; simp at hsL) (by omega) (by decide) (by omega)
      ha0_16 ha2_16 hsp16 rfl (by rw [hdm16]; exact (congrFun (by ac_rfl) _).mp hdm12')
      (by rw [hsh16f, hf15o 2 (by decide), hsh14f, hsh13f, hsh12f, hsh11f, hsh10f, hsh9f, hsh8f,
              hsh7f, hsh6f, hsh5f, hsh4f, hf3o 2 (by decide), hsh2f, hsh1f]; exact hf2)
  rw [hsL] at hpc17; simp only [beq_self_eq_true, ↓reduceIte] at hpc17
  have hloc17 : BioLocalSramDom ks17.data.dmem :=
    bioLocalSramDom_of_iff hloc12 (by intro a; rw [hdm17, hdm16])
  obtain ⟨c18, sh18, ks18, hE18, hR18, ⟨hpc18, hdm18, ha3_18, hsp18⟩, _, hoff18⟩ :=
    step_pureSL hR17 hloc17 hpc17 cEvLi (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1277) ∧ ms.data.dmem = ks12.data.dmem ∧
      ms.data.regs.get .a3 = 16#32 ∧ ms.data.regs.get .sp = c2Sp3) (by
      refine sl_addi (v := 16#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_p3 rfl, hdm17.trans hdm16,
        by rw [hq1]; rget_simp, by rw [hq1]; rget_simp; exact hsp17⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh18f, hsh18e, hsh18fl⟩ := coreIoExec_comm_nil hE18
  obtain ⟨c19, sh19, ks19, hE19, hR19, hpc19, hd19, hf19, hev19, hfl19, hoff19⟩ :=
    step_evSet_ex (v := 16#32) hR18 hpc18 (Or.inl rfl) cEvSet (by decide) ha3_18
  have hE16' := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5) hE6
  have hE112 := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE16' hE7) hE8) hE9)
    hE10) hE11) hE12
  have hE117 := coreIoExec_chain (coreIoExec_chain_nilR
    (coreIoExec_chain (coreIoExec_chain_nilR
      (coreIoExec_chain_nilR hE112 hE13) hE14) hE15) hE16) hE17
  have hEall := coreIoExec_chain (coreIoExec_chain_nilR hE117 hE18) hE19
  have hPcs : (((((((((((((((blockPcs 0#32 (2 * 1255) [(2, ⟨.ADDI .a0 .sp (.int64 96)⟩)] ++
      [BitVec.ofNat 32 (2 * 1256)]) ++ c2Pop19_8Pcs) ++
      blockPcs 0#32 (2 * 1257) [(2, ⟨.ADDI .a0 .sp (.int64 96)⟩)]) ++
        [BitVec.ofNat 32 (2 * 1258)]) ++
      csubN0Pcs) ++ blockPcs 0#32 (2 * 1259) [(2, ⟨.ADDI .a0 .sp (.int64 128)⟩),
        (2, ⟨.ADDI .a1 .sp (.int64 96)⟩), (2, ⟨.ADDI .a2 .sp (.int64 32)⟩)]) ++
      [BitVec.ofNat 32 (2 * 1262)]) ++ feMulModNPcs) ++
      blockPcs 0#32 (2 * 1263) [(2, ⟨.ADDI .a0 .sp (.int64 128)⟩), (2, ⟨.ADDI .a1 .sp (.int64 64)⟩),
        (2, ⟨.ADD .a2 .x0 .a0⟩)]) ++ [BitVec.ofNat 32 (2 * 1266)]) ++ addModNPcs) ++
      blockPcs 0#32 (2 * 1267) [(2, ⟨.ADDI .a0 .sp (.int64 96)⟩)]) ++
        [BitVec.ofNat 32 (2 * 1268)]) ++
      c2Push16_8Pcs) ++ blockPcs 0#32 (2 * 1269) [(2, ⟨.ADDI .a0 .sp (.int64 128)⟩),
        (2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)]) ++ fifoLoopPcs 1271 sWs.length ++
      blockPcs 0#32 (2 * 1276) [(2, ⟨.ADDI .a3 .x0 (.int64 16)⟩)] ++ [BitVec.ofNat 32 (2 * 1277)] =
      c2Wave13bPcs := by
    have b1 : blockPcs 0#32 (2 * 1255) [(2,
      ⟨.ADDI .a0 .sp (.int64 96)⟩)] = [BitVec.ofNat 32 (2 * 1255)] := by
      simp only [blockPcs, BitVec.zero_add]
    have b2 : blockPcs 0#32 (2 * 1257) [(2,
      ⟨.ADDI .a0 .sp (.int64 96)⟩)] = [BitVec.ofNat 32 (2 * 1257)] := by
      simp only [blockPcs, BitVec.zero_add]
    have b3 : blockPcs 0#32 (2 * 1259)
        [(2, ⟨.ADDI .a0 .sp (.int64 128)⟩), (2, ⟨.ADDI .a1 .sp (.int64 96)⟩),
         (2, ⟨.ADDI .a2 .sp (.int64 32)⟩)] =
        [BitVec.ofNat 32 (2 * 1259), BitVec.ofNat 32 (2 * 1260), BitVec.ofNat 32 (2 * 1261)] := by
      simp only [blockPcs, BitVec.zero_add]
    have b4 : blockPcs 0#32 (2 * 1263)
        [(2, ⟨.ADDI .a0 .sp (.int64 128)⟩), (2, ⟨.ADDI .a1 .sp (.int64 64)⟩), (2,
          ⟨.ADD .a2 .x0 .a0⟩)] =
        [BitVec.ofNat 32 (2 * 1263), BitVec.ofNat 32 (2 * 1264), BitVec.ofNat 32 (2 * 1265)] := by
      simp only [blockPcs, BitVec.zero_add]
    have b5 : blockPcs 0#32 (2 * 1267) [(2,
      ⟨.ADDI .a0 .sp (.int64 96)⟩)] = [BitVec.ofNat 32 (2 * 1267)] := by
      simp only [blockPcs, BitVec.zero_add]
    have b6 : blockPcs 0#32 (2 * 1269) [(2, ⟨.ADDI .a0 .sp (.int64 128)⟩), (2,
      ⟨.ADDI .a2 .x0 (.int64 8)⟩)] =
        [BitVec.ofNat 32 (2 * 1269), BitVec.ofNat 32 (2 * 1270)] := by
      simp only [blockPcs, BitVec.zero_add]
    have b7 : blockPcs 0#32 (2 * 1276) [(2,
      ⟨.ADDI .a3 .x0 (.int64 16)⟩)] = [BitVec.ofNat 32 (2 * 1276)] := by
      simp only [blockPcs, BitVec.zero_add]
    rw [b1, b2, b3, b4, b5, b6, b7, hsL]; simp only [c2Wave13bPcs, List.append_assoc]; rfl
  have hNil2 : es2 = [] := List.eq_nil_of_length_eq_zero hcap2
  have hoffAll : bioOffDmemPreserved 2 ks₀.data.dmem shared₀ sh19 := by
    have d3 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom3 a, hdm2, hdm1]
    have d6 : ∀ a, a ∈ ks6.data.dmem ↔ a ∈ ks₀.data.dmem := fun a =>
      by rw [hdom6 a, hdm5, hdm4, d3 a]
    have d9 : ∀ a, a ∈ ks9.data.dmem ↔ a ∈ ks₀.data.dmem := fun a =>
      by rw [hdom9 a, hdm8, hdm7, d6 a]
    have d12 : ∀ a, a ∈ ks12.data.dmem ↔ a ∈ ks₀.data.dmem := fun a =>
      by rw [hdom12 a, hdm11, hdm10, d9 a]
    have f2 : sh2.filter = shared₀.filter := by rw [hsh2fl, hsh1fl]
    have f3 : sh3.filter = shared₀.filter := by rw [hfl3, f2]
    have f6 : sh6.filter = shared₀.filter := by rw [hsh6fl, hsh5fl, hsh4fl, f3]
    have f9 : sh9.filter = shared₀.filter := by rw [hsh9fl, hsh8fl, hsh7fl, f6]
    have f12 : sh12.filter = shared₀.filter := by rw [hsh12fl, hsh11fl, hsh10fl, f9]
    have f15 : sh15.filter = shared₀.filter := by rw [hfl15, hsh14fl, hsh13fl, f12]
    have f17 : sh17.filter = shared₀.filter := by rw [hfl17, hsh16fl, f15]
    have h12 : bioOffDmemPreserved 2 ks₀.data.dmem shared₀ sh12 :=
      bioOffDmemPreserved_trans'' (fun a =>
        by rw [hdm11, hdm10, d9 a]) (by rw [hsh11fl, hsh10fl, f9])
        (bioOffDmemPreserved_trans'' (fun a => by rw [hdm10, d9 a]) (by rw [hsh10fl, f9])
          (bioOffDmemPreserved_trans'' d9 f9
            (bioOffDmemPreserved_trans'' (fun a =>
              by rw [hdm8, hdm7, d6 a]) (by rw [hsh8fl, hsh7fl, f6])
              (bioOffDmemPreserved_trans'' (fun a => by rw [hdm7, d6 a]) (by rw [hsh7fl, f6])
                (bioOffDmemPreserved_trans'' d6 f6
                  (bioOffDmemPreserved_trans'' (fun a =>
                    by rw [hdm5, hdm4, d3 a]) (by rw [hsh5fl, hsh4fl, f3])
                    (bioOffDmemPreserved_trans'' (fun a => by rw [hdm4, d3 a]) (by rw [hsh4fl, f3])
                      (bioOffDmemPreserved_trans'' d3 f3
                        (bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdm1]) f2
                          (bioOffDmemPreserved_trans'' (fun a => by rw [hdm1]) hsh1fl hoff1 hoff2)
                          hoff3) hoff4) hoff5) hoff6) hoff7) hoff8) hoff9) hoff10) hoff11) hoff12
    exact bioOffDmemPreserved_trans'' (fun a => by rw [hdm18, d12 a]) (by rw [hsh18fl, f17])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm17, hdm16, d12 a]) f17
        (bioOffDmemPreserved_trans'' (fun a => by rw [hdm16, d12 a]) (by rw [hsh16fl, f15])
          (bioOffDmemPreserved_trans'' (fun a => by rw [hdm15, hdm14, hdm13, d12 a]) f15
            (bioOffDmemPreserved_trans'' (fun a =>
              by rw [hdm14, hdm13, d12 a]) (by rw [hsh14fl, hsh13fl, f12])
              (bioOffDmemPreserved_trans'' (fun a => by rw [hdm13, d12 a]) (by rw [hsh13fl, f12])
                (bioOffDmemPreserved_trans'' d12 f12 h12 hoff13) hoff14) hoff15) hoff16) hoff17)
                  hoff18) hoff19
  have hsEq : evalWords32 sWs = sVal := by rw [hsVal, hrdkVal, hrVal]
  have hsLt : evalWords32 sWs < n256 := by rw [hsEq]; exact Nat.mod_lt _ (by unfold n256; decide)
  exact ⟨c19, sh19, ks19, stk', rWs, sWs,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR19, hpc19.trans (pcAt_eq_p3 rfl), hstk'L, hrL, hsL, hrVal, hrLt, hsEq, hsLt,
    by rw [congrArg MachineData.regs hd19]; exact hsp18,
    by rw [congrArg MachineData.dmem hd19, hdm18]; exact hdm12',
    by rw [hf19, hsh18f, hf17o 0 (by decide), hsh16f]; exact hf15,
    by rw [hf19, hsh18f, hf17o 1 (by decide), hsh16f, hf15o 1 (by decide), hsh14f, hsh13f, hsh12f,
           hsh11f, hsh10f, hsh9f, hsh8f, hsh7f, hsh6f, hsh5f, hsh4f, hf3o 1
             (by decide), hsh2f, hsh1f],
    by rw [hf19, hsh18f, hf17, hNil2]; rfl,
    by rw [hf19, hsh18f, hf17o 3 (by decide), hsh16f, hf15o 3 (by decide), hsh14f, hsh13f, hsh12f,
           hsh11f, hsh10f, hsh9f, hsh8f, hsh7f, hsh6f, hsh5f, hsh4f]; exact hf3',
    by rw [hev19, hsh18e, hev17, hsh16e, hev15, hsh14e, hsh13e, hsh12e, hsh11e, hsh10e, hsh9e,
           hsh8e, hsh7e, hsh6e, hsh5e, hsh4e, hev3, hsh2e, hsh1e],
    by rw [hfl19, hsh18fl, hfl17, hsh16fl, hfl15, hsh14fl, hsh13fl, hsh12fl, hsh11fl, hsh10fl,
           hsh9fl, hsh8fl, hsh7fl, hsh6fl, hsh5fl, hsh4fl, hfl3, hsh2fl, hsh1fl],
    fun a => by rw [congrArg MachineData.dmem hd19, hdm18, hdom12 a, hdm11, hdm10, hdom9 a,
                    hdm8, hdm7, hdom6 a, hdm5, hdm4, hdom3 a, hdm2, hdm1], hoffAll⟩

/-! ## 6. Wave 14 (`0x09fc`): `.Lc2_done` Idempotent Park -/

theorem c2Wave14_park_io {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1278)) (n : Nat) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = n →
        CoreIoExec 2 core₀ shared₀ clks core' shared' []
          (List.replicate n (BitVec.ofNat 32 (2 * 1278)))) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1278) ∧
      ks'.data.regs = ks₀.data.regs ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cPark⟩ := c2_p3_chks
  exact bioPark_io n hrel₀ hlocal₀ hpc₀ cPark

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
