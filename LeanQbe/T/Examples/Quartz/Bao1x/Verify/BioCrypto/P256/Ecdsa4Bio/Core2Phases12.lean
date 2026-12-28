/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23RodataInit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23CombRun
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23FifoLoops
import Kraken.RISCV.Regs

/-!
# Core 2 (`p256_4core_c2`) Boot, Phase 1 Comb & Phase 2 E8 Root Merge B (`Ecdsa4Bio.Core2Phases12`)

Kraken-backed `CoreIoExec 2` wave theorems covering `p256_4core_c2.S` from `_start` (`0x0000`)
through Boot (`z ← x18`, `ev0`, `ev4`), Phase 1 (`w0, w1 ← x18`, `COMB_RUN_4C` → `Q2`, `ev5`,
`ev2`), Phase 2 L1 (`Q3 ← x18` in depth-8-safe chunks, `bc_xyzz_add` → `Q23 = Q2 + Q3`), and
Phase 2 L2 (E8 Parallel Root Merge B: `4M+1S` + `bc_dbl_xzz(Q23)` + `ev5`, landing at `0x0990`).

Imported privately by `Core2Driver.lean` to expose ZERO-Kraken-TCB top-level contracts.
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

private theorem pcAt_eq_c2 {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
  congrArg (pcAt 0#32) h

/-- Canonical Core 2 stack pointer in Phases 1–2 (`0x1000 - 304 = 0x0ed0`). -/
abbrev c2Sp : BitVec 32 := 0x0ed0#32

theorem c2Sp_aligned : isAligned .W32 c2Sp = true := by decide

theorem c2SlotNe0 : ∀ i : Fin 8, slotAddr c2Sp i ≠ 0#32 := by
  intro i; rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [slotAddr]; decide

private theorem wordsAt_singleton_c2 (a w : BitVec 32) :
    WordsAt a [w] = Eq ((UInt32.ofBitVec w).At a) := by
  rw [wordsAt_eq_words32ToBytes a [w] (by simp)]
  simp only [words32ToBytes, List.append_nil, u32ToLEBytes_eq_toBytes]; rfl

private theorem wordsAt_cons_c2 (a w : BitVec 32) (ws : List (BitVec 32)) :
    WordsAt a (w :: ws) = Eq ((UInt32.ofBitVec w).At a) ⋆ WordsAt (a + 4#32) ws := rfl

theorem wordsAt_split_c2 (addr : BitVec 32) (n : Nat) (ws : List (BitVec 32))
    (hle : n ≤ ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) :
    WordsAt addr ws = WordsAt addr (ws.take n) ⋆
      WordsAt (addr + BitVec.ofNat 32 (4 * n)) (ws.drop n) := by
  have h1 : ws = ws.take n ++ ws.drop n := (List.take_append_drop n ws).symm
  have hlen : (ws.take n).length = n := by rw [List.length_take]; omega
  calc WordsAt addr ws = WordsAt addr (ws.take n ++ ws.drop n) := congrArg (WordsAt addr) h1
    _ = WordsAt addr (ws.take n) ⋆
      WordsAt (addr + BitVec.ofNat 32 (4 * (ws.take n).length)) (ws.drop n) :=
      wordsAt_append addr _ _ (by simp only [List.length_take, List.length_drop]; omega)
    _ = WordsAt addr (ws.take n) ⋆ WordsAt (addr + BitVec.ofNat 32 (4 * n)) (ws.drop n) := by
      rw [hlen]

theorem wordsAt_slots8_c2 (base : BitVec 32) (s : Fin 8 → List (BitVec 32))
    (hLen : ∀ i : Fin 8, (s i).length = 8) :
    Slots8 base s =
      WordsAt base (s 0 ++ s 1 ++ s 2 ++ s 3) ⋆
      WordsAt (base + 128#32) (s 4 ++ s 5 ++ s 6 ++ s 7) := by
  have hL0 := hLen 0; have hL1 := hLen 1; have hL2 := hLen 2; have hL3 := hLen 3
  have hL4 := hLen 4; have hL5 := hLen 5; have hL6 := hLen 6; have hL7 := hLen 7
  have h03 : WordsAt base (s 0 ++ s 1 ++ s 2 ++ s 3) =
      WordsAt base (s 0) ⋆ WordsAt (base + 32#32) (s 1) ⋆
      WordsAt (base + 64#32) (s 2) ⋆ WordsAt (base + 96#32) (s 3) := by
    rw [wordsAt_append base (s 0 ++ s 1 ++ s 2) (s 3) (by simp [hL0, hL1, hL2, hL3])]
    rw [wordsAt_append base (s 0 ++ s 1) (s 2) (by simp [hL0, hL1, hL2])]
    rw [wordsAt_append base (s 0) (s 1) (by simp [hL0, hL1])]
    simp only [List.length_append, hL0, hL1, hL2]
  have h47 : WordsAt (base + 128#32) (s 4 ++ s 5 ++ s 6 ++ s 7) =
      WordsAt (base + 128#32) (s 4) ⋆ WordsAt (base + 160#32) (s 5) ⋆
      WordsAt (base + 192#32) (s 6) ⋆ WordsAt (base + 224#32) (s 7) := by
    rw [wordsAt_append (base + 128#32) (s 4 ++ s 5 ++ s 6) (s 7) (by simp [hL4, hL5, hL6, hL7])]
    rw [wordsAt_append (base + 128#32) (s 4 ++ s 5) (s 6) (by simp [hL4, hL5, hL6])]
    rw [wordsAt_append (base + 128#32) (s 4) (s 5) (by simp [hL4, hL5])]
    simp only [List.length_append, hL4, hL5, hL6]
    have ha5 : base + 128#32 + 32#32 = base + 160#32 := by rw [BitVec.add_assoc]; rfl
    have ha6 : base + 128#32 + 64#32 = base + 192#32 := by rw [BitVec.add_assoc]; rfl
    have ha7 : base + 128#32 + 96#32 = base + 224#32 := by rw [BitVec.add_assoc]; rfl
    rw [ha5, ha6, ha7]
  rw [h03, h47]; unfold Slots8; ac_rfl

/-- Split the initial 84-word stack `[0x0eb0, 0x1000)` into Core 2's Phase 1–2 frame. -/
theorem c2_stack84_to_slots8 (stk : List (BitVec 32)) (hL : stk.length = 84) :
    ∃ (pad3 : List (BitVec 32)) (m0 m1 m2 r0 r1 w0 w1 j top : BitVec 32)
      (s : Fin 8 → List (BitVec 32)) (zBuf : List (BitVec 32)),
      pad3.length = 3 ∧ (∀ i : Fin 8, (s i).length = 8) ∧ zBuf.length = 8 ∧
      WordsAt 0x0eb0#32 stk =
        WordsAt 0x0eb0#32 pad3 ⋆
        Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ Slots8 c2Sp s ⋆
        WordsAt (c2Sp + 256#32) zBuf ⋆
        Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆
          Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32)) := by
  let pad3 := stk.take 3; let scr := (stk.drop 3).take 5
  let body := (stk.drop 8).take 64; let zBuf := (stk.drop 72).take 8; let tail4 := stk.drop 80
  have hscrL : scr.length = 5 := by simp [scr, hL]
  have htailL : tail4.length = 4 := by simp [tail4, hL]
  match hscr : scr, hscrL, htail : tail4, htailL with
  | [m0, m1, m2, r0, r1], _, [w0, w1, j, top], _ =>
    let s : Fin 8 → List (BitVec 32) := fun i => (body.drop (8 * i.val)).take 8
    have hbodyL : body.length = 64 := by simp [body, hL]
    have hsL : ∀ i : Fin 8, (s i).length = 8 := by
      intro i; have := i.isLt; simp only [s, List.length_take, List.length_drop, hbodyL]; omega
    have hEqBody : WordsAt c2Sp body = Slots8 c2Sp s := by
      have hbody_split : body = (s 0 ++ s 1 ++ s 2 ++ s 3) ++ (s 4 ++ s 5 ++ s 6 ++ s 7) := by
        have hslice : ∀ k m, (body.drop k).take (8 + m) =
            (body.drop k).take 8 ++ (body.drop (k + 8)).take m := fun k m => by
          rw [List.take_add, List.drop_drop]
        have hb64 : body = (body.drop 0).take 64 := by
          rw [List.drop_zero, List.take_of_length_le
          (by omega)]
        have hs0 : s 0 = (body.drop 0).take 8 := rfl; have hs1 : s 1 = (body.drop 8).take 8 := rfl
        have hs2 : s 2 = (body.drop 16).take 8 := rfl; have hs3 : s 3 = (body.drop 24).take 8 := rfl
        have hs4 : s 4 = (body.drop 32).take 8 := rfl; have hs5 : s 5 = (body.drop 40).take 8 := rfl
        have hs6 : s 6 = (body.drop 48).take 8 := rfl; have hs7 : s 7 = (body.drop 56).take 8 := rfl
        rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
        have h1 : body =
            (body.drop 0).take 8 ++ ((body.drop 8).take 8 ++ ((body.drop 16).take 8 ++
              ((body.drop 24).take 8 ++ ((body.drop 32).take 8 ++ ((body.drop 40).take 8 ++
                ((body.drop 48).take 8 ++ (body.drop 56).take 8)))))) := by
          calc body = (body.drop 0).take 64 := hb64
            _ = (body.drop 0).take 8 ++ (body.drop 8).take 56 := hslice 0 56
            _ = (body.drop 0).take 8 ++ ((body.drop 8).take 8 ++ (body.drop 16).take 48) := by
              rw [hslice 8 48]
            _ = (body.drop 0).take 8 ++ ((body.drop 8).take 8 ++ ((body.drop 16).take 8 ++
              (body.drop 24).take 40)) := by rw [hslice 16 40]
            _ = (body.drop 0).take 8 ++ ((body.drop 8).take 8 ++ ((body.drop 16).take 8 ++
              ((body.drop 24).take 8 ++ (body.drop 32).take 32))) := by rw [hslice 24 32]
            _ = (body.drop 0).take 8 ++ ((body.drop 8).take 8 ++ ((body.drop 16).take 8 ++
              ((body.drop 24).take 8 ++ ((body.drop 32).take 8 ++ (body.drop 40).take 24)))) := by
              rw [hslice 32 24]
            _ = (body.drop 0).take 8 ++ ((body.drop 8).take 8 ++ ((body.drop 16).take 8 ++
              ((body.drop 24).take 8 ++ ((body.drop 32).take 8 ++ ((body.drop 40).take 8 ++
              (body.drop 48).take 16))))) := by rw [hslice 40 16]
            _ = (body.drop 0).take 8 ++ ((body.drop 8).take 8 ++ ((body.drop 16).take 8 ++
              ((body.drop 24).take 8 ++ ((body.drop 32).take 8 ++ ((body.drop 40).take 8 ++
              ((body.drop 48).take 8 ++ (body.drop 56).take 8)))))) := by rw [hslice 48 8]
        exact h1.trans (by simp only [List.append_assoc])
      have h32 : BitVec.ofNat 32 (4 * (s 0 ++ s 1 ++ s 2 ++ s 3).length) = 128#32 := by
        simp only [List.length_append, hsL 0, hsL 1, hsL 2, hsL 3]
      have hA := wordsAt_append c2Sp (s 0 ++ s 1 ++ s 2 ++ s 3) (s 4 ++ s 5 ++ s 6 ++ s 7)
        (by simp [hsL 0, hsL 1, hsL 2, hsL 3, hsL 4, hsL 5, hsL 6, hsL 7])
      rw [hbody_split, wordsAt_slots8_c2 c2Sp s hsL, ← h32]; exact hA
    refine ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, s, zBuf,
      by simp [pad3, hL], hsL, by simp [zBuf, hL], ?_⟩
    rw [wordsAt_split_c2 0x0eb0#32 3 stk (by omega) (by omega),
        wordsAt_split_c2 (0x0eb0#32 + BitVec.ofNat 32 (4 * 3)) 5 (stk.drop 3) (by simp [hL])
          (by simp [hL]),
        wordsAt_split_c2 (0x0eb0#32 + BitVec.ofNat 32 (4 * 3) + BitVec.ofNat 32 (4 * 5)) 64
          ((stk.drop 3).drop 5) (by simp [hL]) (by simp [hL]),
        wordsAt_split_c2 (0x0eb0#32 + BitVec.ofNat 32 (4 * 3) + BitVec.ofNat 32 (4 * 5) +
          BitVec.ofNat 32 (4 * 64))
          8 (((stk.drop 3).drop 5).drop 64) (by simp [hL]) (by simp [hL])]
    have hd1 : (stk.drop 3).drop 5 = stk.drop 8 := by rw [List.drop_drop]
    have hd2 : ((stk.drop 3).drop 5).drop 64 = stk.drop 72 := by rw [hd1, List.drop_drop]
    have hd3 : (((stk.drop 3).drop 5).drop 64).drop 8 = stk.drop 80 := by rw [hd2, List.drop_drop]
    have hPadEq : stk.take 3 = pad3 := rfl
    have hScrEq : (stk.drop 3).take 5 = [m0, m1, m2, r0, r1] := hscr
    have hBodyEq : (stk.drop 8).take 64 = body := rfl
    have hZEq : (stk.drop 72).take 8 = zBuf := rfl
    have hTailEq : stk.drop 80 = [w0, w1, j, top] := htail
    rw [hd3, hd2, hd1, hPadEq, hScrEq, hBodyEq, hZEq, hTailEq]
    have ha1 : (0x0eb0#32 : BitVec 32) + BitVec.ofNat 32 (4 * 3) = c2Sp - 20#32 := by decide
    have ha2 : (0x0eb0#32 : BitVec 32) + BitVec.ofNat 32 (4 * 3) + BitVec.ofNat 32 (4 * 5) =
      c2Sp := by decide
    have ha3 : (0x0eb0#32 : BitVec 32) + BitVec.ofNat 32 (4 * 3) + BitVec.ofNat 32 (4 * 5) +
        BitVec.ofNat 32 (4 * 64) = c2Sp + 256#32 := by decide
    have ha4 : (0x0eb0#32 : BitVec 32) + BitVec.ofNat 32 (4 * 3) + BitVec.ofNat 32 (4 * 5) +
        BitVec.ofNat 32 (4 * 64) + BitVec.ofNat 32 (4 * 8) = c2Sp + 288#32 := by decide
    rw [ha4, ha3, ha2, ha1, hEqBody]
    have hS : WordsAt (c2Sp - 20#32) [m0, m1, m2, r0, r1] =
        Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) := by
      rw [wordsAt_cons_c2, wordsAt_cons_c2, wordsAt_cons_c2, wordsAt_cons_c2, wordsAt_singleton_c2]
      have hb1 : c2Sp - 20#32 + 4#32 = c2Sp - 16#32 := by decide
      have hb2 : c2Sp - 16#32 + 4#32 = c2Sp - 12#32 := by decide
      have hb3 : c2Sp - 12#32 + 4#32 = c2Sp - 8#32 := by decide
      have hb4 : c2Sp - 8#32 + 4#32 = c2Sp - 4#32 := by decide
      rw [hb1, hb2, hb3, hb4]; simp only [Std.ExtHashMap.sep_assoc]
    have hT : WordsAt (c2Sp + 288#32) [w0, w1, j, top] =
        Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆
          Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32)) := by
      rw [wordsAt_cons_c2, wordsAt_cons_c2, wordsAt_cons_c2, wordsAt_singleton_c2]
      have hb1 : c2Sp + 288#32 + 4#32 = c2Sp + 292#32 := by decide
      have hb2 : c2Sp + 292#32 + 4#32 = c2Sp + 296#32 := by decide
      have hb3 : c2Sp + 296#32 + 4#32 = c2Sp + 300#32 := by decide
      rw [hb1, hb2, hb3]; simp only [Std.ExtHashMap.sep_assoc]
    rw [hS, hT]; ac_rfl

/-! ## 1. Core 2 Exact Instruction Streams & `decide +kernel` Checks -/

noncomputable def c2BootProlBody : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩), (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
    (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩), (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
    (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩), (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
    (2, ⟨.ADDI .sp .sp (.int64 (-304))⟩), (2, ⟨.ADDI .a0 .sp (.int64 256)⟩) ]

noncomputable def c2Push16_8Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1068)] ++ fifoLoopPcs 1069 8 ++ [BitVec.ofNat 32 (2 * 1074)]
noncomputable def c2Pop18_8Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1075)] ++ fifoLoopPcs 1076 8 ++ [BitVec.ofNat 32 (2 * 1081)]
noncomputable def c2Pop19_8Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1082)] ++ fifoLoopPcs 1083 8 ++ [BitVec.ofNat 32 (2 * 1088)]

private theorem c2_subrs_chks :
    -- c2_push16_8 / _n (h=1068..1074)
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1068) [(2,
      ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = true ∧
    checkBioInsnAt (c23TextWords 2) 1069 4 (.LW (fifoReg 0) ⟨.a0, .int64 0⟩) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1071) fifoLoopStepBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1073) [(2,
      ⟨.BNE .a2 .x0 (.int64 (-8))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1074) [(2,
      ⟨.JALR .x0 .ra (.int64 0)⟩)] = true ∧
    -- c2_pop18_8 / _n (h=1075..1081)
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1075) [(2,
      ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = true ∧
    checkBioInsnAt (c23TextWords 2) 1076 4 (.SW (fifoReg 2) ⟨.a0, .int64 0⟩) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1078) fifoLoopStepBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1080) [(2,
      ⟨.BNE .a2 .x0 (.int64 (-8))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1081) [(2,
      ⟨.JALR .x0 .ra (.int64 0)⟩)] = true ∧
    -- c2_pop19_8 / _n (h=1082..1088)
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1082) [(2,
      ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = true ∧
    checkBioInsnAt (c23TextWords 2) 1083 4 (.SW (fifoReg 3) ⟨.a0, .int64 0⟩) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1085) fifoLoopStepBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1087) [(2,
      ⟨.BNE .a2 .x0 (.int64 (-8))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1088) [(2,
      ⟨.JALR .x0 .ra (.int64 0)⟩)] = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem c2_p12_chks :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 0) [(4,
      ⟨.LUI .sp (.int64 1)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 2) [(4,
      ⟨.JAL .x0 (.int64 2188)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1096) c2BootProlBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1104) [(2,
      ⟨.JAL .ra (.int64 (-58))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1105) [(2,
      ⟨.ADDI .a0 .x0 (.int64 1)⟩)] = true ∧
    checkBioInsnAt (c23TextWords 2) 1106 2 (.ADD .x27 .x0 .a0) = true ∧
    checkBioInsnAt (c23TextWords 2) 1107 2 (.ADD .a1 .x0 .x30) = true ∧
    checkBioInsnAt (c23TextWords 2) 1108 2 (.ADD .x29 .x0 .a0) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1109) [(2,
      ⟨.ADDI .a3 .x0 (.int64 16)⟩)] = true ∧
    checkBioInsnAt (c23TextWords 2) 1110 2 (.ADD .x28 .x0 .a3) = true ∧
    checkBioInsnAt (c23TextWords 2) 1111 4 (.SW (fifoReg 2) ⟨.sp, .int64 288⟩) = true ∧
    checkBioInsnAt (c23TextWords 2) 1113 4 (.SW (fifoReg 2) ⟨.sp, .int64 292⟩) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1168) [(4,
      ⟨.ADDI .a0 .x0 (.int64 32)⟩)] = true ∧
    checkBioInsnAt (c23TextWords 2) 1170 2 (.ADD .x27 .x0 .a0) = true ∧
    checkBioInsnAt (c23TextWords 2) 1171 2 (.ADD .a1 .x0 .x30) = true ∧
    checkBioInsnAt (c23TextWords 2) 1172 2 (.ADD .x29 .x0 .a0) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1173) [(2,
      ⟨.ADDI .a0 .x0 (.int64 4)⟩)] = true ∧
    checkBioInsnAt (c23TextWords 2) 1174 2 (.ADD .x28 .x0 .a0) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1175)
      [(2, ⟨.ADDI .a0 .sp (.int64 128)⟩), (4, ⟨.ADDI .a2 .x0 (.int64 32)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1178) [(2,
      ⟨.JAL .ra (.int64 (-204))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1179) [(4,
      ⟨.ADDI .a0 .x0 (.int64 (-1436))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1181) [(2,
      ⟨.JAL .ra (.int64 (-938))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1182) [(2,
      ⟨.JAL .ra (.int64 (-184))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1183)
      [(2, ⟨.ADDI .a0 .sp (.int64 128)⟩), (2, ⟨.ADDI .a2 .x0 (.int64 16)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1185) [(2,
      ⟨.JAL .ra (.int64 (-204))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1186)
      [(2, ⟨.ADDI .a0 .sp (.int64 64)⟩), (2, ⟨.ADDI .a2 .x0 (.int64 16)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1188) [(2,
      ⟨.JAL .ra (.int64 (-238))⟩)] = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem c2_e8_chks :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1189)
      [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩), (2, ⟨.ADD .a1 .x0 .sp⟩), (2,
        ⟨.ADDI .a2 .sp (.int64 128)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1192) [(2,
      ⟨.JAL .ra (.int64 (-1936))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1193) [(2,
      ⟨.JAL .ra (.int64 (-206))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1194) [(2,
      ⟨.ADDI .a0 .sp (.int64 192)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1195) [(2,
      ⟨.JAL .ra (.int64 (-254))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1196)
      [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩), (2, ⟨.ADDI .a1 .sp (.int64 32)⟩), (2,
        ⟨.ADDI .a2 .sp (.int64 160)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1199) [(2,
      ⟨.JAL .ra (.int64 (-1950))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1200) [(2,
      ⟨.ADDI .a0 .sp (.int64 224)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1201) [(2,
      ⟨.JAL .ra (.int64 (-238))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1202) [(4,
      ⟨.ADDI .a0 .x0 (.int64 (-1470))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1204) [(2,
      ⟨.JAL .ra (.int64 (-984))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1205) [(2,
      ⟨.ADDI .a0 .sp (.int64 224)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1206) [(2,
      ⟨.JAL .ra (.int64 (-248))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1207)
      [(2, ⟨.ADDI .a0 .sp (.int64 224)⟩), (2, ⟨.ADDI .a1 .sp (.int64 128)⟩), (2,
        ⟨.ADD .a2 .x0 .a0⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1210) [(2,
      ⟨.JAL .ra (.int64 (-1972))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1211) [(2,
      ⟨.JAL .ra (.int64 (-242))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1212)
      [(2, ⟨.ADDI .a0 .sp (.int64 192)⟩), (2, ⟨.ADDI .a2 .x0 (.int64 16)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1214) [(2,
      ⟨.JAL .ra (.int64 (-290))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1215) [(4,
      ⟨.ADDI .a0 .x0 (.int64 (-1462))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1217) [(2,
      ⟨.JAL .ra (.int64 (-1010))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1218) [(4,
      ⟨.ADDI .a3 .x0 (.int64 32)⟩)] = true ∧
    checkBioInsnAt (c23TextWords 2) 1220 2 (.ADD .x28 .x0 .a3) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1221)
      [(2, ⟨.ADD .a0 .x0 .sp⟩), (2, ⟨.ADDI .a2 .x0 (.int64 16)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1223) [(2,
      ⟨.JAL .ra (.int64 (-308))⟩)] = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 2. Core 2 FIFO Subroutine Helpers (`c2_push16`, `c2_pop18`, `c2_pop19`) -/

/-- `c2_push16_8` (`0x0858 .. 0x0864`): pushes 8 words at `ptr → FIFO0` (`x16`) and returns to `ra`.
-/
theorem c2Push16_8_io {ptr sp ra : BitVec 32} {ws es0 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1068))
    (hAl : isAligned .W32 ptr = true) (hraEven : ra.getLsbD 0 = false)
    (hwL : ws.length = 8) (hcap : es0.length = 0)
    (ha0 : ks₀.data.regs.get .a0 = ptr) (hsp : ks₀.data.regs.get .sp =
      sp) (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt ptr ws ⋆ R)
    (hf0 : (shared₀.fifos.get 0).entries = es0) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c2Push16_8Pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' (ws.map (.fifoPush 0)) c2Push16_8Pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      ks'.data.dmem = ks₀.data.dmem ∧ ks'.data.regs.get .sp = sp ∧
      (shared'.fifos.get 0).entries = ws ∧
      (∀ f : FifoId, f ≠ 0 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨c8, cLw, cStep, cBne, cRet, _, _, _, _, _, _, _, _, _, _⟩ := c2_subrs_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, ha2_1, hsp1, hra1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ c8 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1069) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = ptr ∧ ms.data.regs.get .a2 = 8#32 ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra) (by
      refine sl_addi (v := 8#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c2 rfl, rfl,
        by rw [hq1]; rget_simp; exact ha0, by rw [hq1]; rget_simp,
        by rw [hq1]; rget_simp; exact hsp, by rw [hq1]; rget_simp; exact hra⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, _, _, hsp2, hra2, hf2, hf2o, hev2, hfl2, hoff2⟩ :=
    bioFifoPushChunk_io (cid := 2) (fid := 0) (h0 := 1069) (rem := 8) (ptr := ptr) (sp :=
      sp) (ra := ra)
      (ws := ws) (es := es0) hR1 hloc1 hpc1 (by decide) cLw cStep cBne hAl
        (by intro h; rw [h] at hwL; simp at hwL)
      (by omega) (by decide) (by omega) ha0_1 ha2_1 hsp1 hra1 (by rw [hdm1]; exact hmem)
      (by rw [hsh1f]; exact hf0)
  rw [hwL, beq_self_eq_true, ite_eq_left rfl] at hpc2
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm2, hdm1])
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hd3, _, hoff3⟩ :=
    step_pureJr hR2 hloc2 hpc2 cRet hra2 hraEven
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilL hE1 hE2) hE3
  have h1068 : blockPcs 0#32 (2 * 1068) [(2,
    ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = [BitVec.ofNat 32 (2 * 1068)] := by
    simp only [blockPcs, BitVec.zero_add]
  have hPcs : (blockPcs 0#32 (2 * 1068) [(2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)] ++
      fifoLoopPcs 1069 ws.length) ++ [BitVec.ofNat 32 (2 * 1074)] = c2Push16_8Pcs := by
    rw [h1068, hwL]; rfl
  have hNil : es0 = [] := List.eq_nil_of_length_eq_zero hcap
  exact ⟨c3, sh3, ks3, fun clks hlen =>
    coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR3, hpc3, (congrArg MachineData.dmem hd3).trans (hdm2.trans hdm1),
    by rw [congrArg MachineData.regs hd3]; exact hsp2, by rw [hsh3f, hf2, hNil]; rfl,
    fun f hf =>
      by rw [hsh3f, hf2o f hf, hsh1f], by rw [hsh3e, hev2, hsh1e], by rw [hsh3fl, hfl2, hsh1fl],
    bioOffDmemPreserved_trans'' (by intro a; rw [hdm2, hdm1]) (by rw [hfl2, hsh1fl])
      (bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) hsh1fl hoff1 hoff2) hoff3⟩

/-- `c2_pop18_8` (`0x0866 .. 0x0872`): pops 8 words `FIFO2` (`x18`) → `ptr` and returns to `ra`. -/
theorem c2Pop18_8_io {ptr sp ra : BitVec 32} {olds vs rest2 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1075))
    (hAl : isAligned .W32 ptr = true) (hraEven : ra.getLsbD 0 = false)
    (hoL : olds.length = 8) (hvL : vs.length = 8)
    (ha0 : ks₀.data.regs.get .a0 = ptr) (hsp : ks₀.data.regs.get .sp =
      sp) (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt ptr olds ⋆ R)
    (hf2 : (shared₀.fifos.get 2).entries = vs ++ rest2) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c2Pop18_8Pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' (vs.map (.fifoPop 2)) c2Pop18_8Pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆ WordsAt ptr vs ⋆ R) ∧ ks'.data.regs.get .sp = sp ∧
      (shared'.fifos.get 2).entries = rest2 ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, c8, cSw, cStep, cBne, cRet, _, _, _, _, _⟩ := c2_subrs_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, ha2_1, hsp1, hra1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ c8 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1076) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = ptr ∧ ms.data.regs.get .a2 = 8#32 ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra) (by
      refine sl_addi (v := 8#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c2 rfl, rfl,
        by rw [hq1]; rget_simp; exact ha0, by rw [hq1]; rget_simp,
        by rw [hq1]; rget_simp; exact hsp, by rw [hq1]; rget_simp; exact hra⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, _, _, hsp2, hra2, hf2', hf2o, hev2, hfl2, hdom2,
    hoff2⟩ :=
    bioFifoPopChunk_io (cid := 2) (fid := 2) (h0 := 1076) (rem := 8) (ptr := ptr) (sp := sp) (ra :=
      ra)
      (olds := olds) (vs := vs) hR1 hloc1 hpc1 (by decide) cSw cStep cBne hAl
        (by intro h; rw [h] at hvL; simp at hvL)
      (by omega) (by omega) (by decide) ha0_1 ha2_1 hsp1 hra1 (by rw [hdm1]; exact hmem)
      (by rw [hsh1f]; exact hf2)
  rw [hvL, beq_self_eq_true, ite_eq_left rfl] at hpc2
  have hloc2 := bioLocalSramDom_of_iff hloc1 hdom2
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hd3, _, hoff3⟩ :=
    step_pureJr hR2 hloc2 hpc2 cRet hra2 hraEven
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilL hE1 hE2) hE3
  have h1075 : blockPcs 0#32 (2 * 1075) [(2,
    ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = [BitVec.ofNat 32 (2 * 1075)] := by
    simp only [blockPcs, BitVec.zero_add]
  have hPcs : (blockPcs 0#32 (2 * 1075) [(2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)] ++
      fifoLoopPcs 1076 vs.length) ++ [BitVec.ofNat 32 (2 * 1081)] = c2Pop18_8Pcs := by
    rw [h1075, hvL]; rfl
  exact ⟨c3, sh3, ks3, fun clks hlen =>
    coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR3, hpc3, by rw [congrArg MachineData.dmem hd3]; exact hdm2,
    by rw [congrArg MachineData.regs hd3]; exact hsp2, by rw [hsh3f]; exact hf2',
    fun f hf =>
      by rw [hsh3f, hf2o f hf, hsh1f], by rw [hsh3e, hev2, hsh1e], by rw [hsh3fl, hfl2, hsh1fl],
    fun a => by rw [congrArg MachineData.dmem hd3, hdom2 a, hdm1],
    bioOffDmemPreserved_trans'' (fun a => by rw [hdom2 a, hdm1]) (by rw [hfl2, hsh1fl])
      (bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) hsh1fl hoff1 hoff2) hoff3⟩

/-- `c2_pop19_8` (`0x0874 .. 0x0880`): pops 8 words `FIFO3` (`x19`) → `ptr` and returns to `ra`. -/
theorem c2Pop19_8_io {ptr sp ra : BitVec 32} {olds vs rest3 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1082))
    (hAl : isAligned .W32 ptr = true) (hraEven : ra.getLsbD 0 = false)
    (hoL : olds.length = 8) (hvL : vs.length = 8)
    (ha0 : ks₀.data.regs.get .a0 = ptr) (hsp : ks₀.data.regs.get .sp =
      sp) (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt ptr olds ⋆ R)
    (hf3 : (shared₀.fifos.get 3).entries = vs ++ rest3) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c2Pop19_8Pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' (vs.map (.fifoPop 3)) c2Pop19_8Pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆ WordsAt ptr vs ⋆ R) ∧ ks'.data.regs.get .sp = sp ∧
      (shared'.fifos.get 3).entries = rest3 ∧
      (∀ f : FifoId, f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, c8, cSw, cStep, cBne, cRet⟩ := c2_subrs_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, ha2_1, hsp1, hra1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ c8 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1083) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = ptr ∧ ms.data.regs.get .a2 = 8#32 ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra) (by
      refine sl_addi (v := 8#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c2 rfl, rfl,
        by rw [hq1]; rget_simp; exact ha0, by rw [hq1]; rget_simp,
        by rw [hq1]; rget_simp; exact hsp, by rw [hq1]; rget_simp; exact hra⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, _, _, hsp2, hra2, hf3', hf3o, hev2, hfl2, hdom2,
    hoff2⟩ :=
    bioFifoPopChunk_io (cid := 2) (fid := 3) (h0 := 1083) (rem := 8) (ptr := ptr) (sp := sp) (ra :=
      ra)
      (olds := olds) (vs := vs) hR1 hloc1 hpc1 (by decide) cSw cStep cBne hAl
        (by intro h; rw [h] at hvL; simp at hvL)
      (by omega) (by omega) (by decide) ha0_1 ha2_1 hsp1 hra1 (by rw [hdm1]; exact hmem)
      (by rw [hsh1f]; exact hf3)
  rw [hvL, beq_self_eq_true, ite_eq_left rfl] at hpc2
  have hloc2 := bioLocalSramDom_of_iff hloc1 hdom2
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hd3, _, hoff3⟩ :=
    step_pureJr hR2 hloc2 hpc2 cRet hra2 hraEven
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilL hE1 hE2) hE3
  have h1082 : blockPcs 0#32 (2 * 1082) [(2,
    ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = [BitVec.ofNat 32 (2 * 1082)] := by
    simp only [blockPcs, BitVec.zero_add]
  have hPcs : (blockPcs 0#32 (2 * 1082) [(2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)] ++
      fifoLoopPcs 1083 vs.length) ++ [BitVec.ofNat 32 (2 * 1088)] = c2Pop19_8Pcs := by
    rw [h1082, hvL]; rfl
  exact ⟨c3, sh3, ks3, fun clks hlen =>
    coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR3, hpc3, by rw [congrArg MachineData.dmem hd3]; exact hdm2,
    by rw [congrArg MachineData.regs hd3]; exact hsp2, by rw [hsh3f]; exact hf3',
    fun f hf =>
      by rw [hsh3f, hf3o f hf, hsh1f], by rw [hsh3e, hev2, hsh1e], by rw [hsh3fl, hfl2, hsh1fl],
    fun a => by rw [congrArg MachineData.dmem hd3, hdom2 a, hdm1],
    bioOffDmemPreserved_trans'' (fun a => by rw [hdom2 a, hdm1]) (by rw [hfl2, hsh1fl])
      (bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) hsh1fl hoff1 hoff2) hoff3⟩

/-- Resumable `c2_push16_n` chunk (`1 ≤ k ≤ rem`, returns to `ra` when `rem = k`). -/
theorem c2Push16Chunk_io {rem : Nat} {ptr sp ra : BitVec 32} {ws es0 : List (BitVec 32)}
    {R : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1069))
    (hAl : isAligned .W32 ptr = true) (hraEven : ra.getLsbD 0 = false)
    (hne : ws ≠ []) (hrem : ws.length ≤ rem) (hremLt : rem ≤ 32) (hcap : es0.length + ws.length ≤ 8)
    (ha0 : ks₀.data.regs.get .a0 = ptr) (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 rem)
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt ptr ws ⋆ R)
    (hf0 : (shared₀.fifos.get 0).entries = es0) :
    let pcs :=
      fifoLoopPcs 1069 ws.length ++ (if rem == ws.length then [BitVec.ofNat 32 (2 * 1074)] else [])
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' (ws.map (.fifoPush 0)) pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = (if rem == ws.length then Int64.ofBitVec (ra.zeroExtend 64) else pcAt 0#32 (2 *
        1069)) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .a0 = ptr + BitVec.ofNat 32 (4 * ws.length) ∧
      ks'.data.regs.get .a2 = BitVec.ofNat 32 (rem - ws.length) ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      (shared'.fifos.get 0).entries = es0 ++ ws ∧
      (∀ f : FifoId, f ≠ 0 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  intro pcs
  obtain ⟨_, cLw, cStep, cBne, cRet, _, _, _, _, _, _, _, _, _, _⟩ := c2_subrs_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, ha0_1, ha2_1, hsp1, hra1, hf1, hf1o, hev1, hfl1,
    hoff1⟩ :=
    bioFifoPushChunk_io (cid := 2) (fid := 0) (h0 := 1069) (rem := rem) (ptr := ptr) (sp :=
      sp) (ra := ra)
      hrel₀ hlocal₀ hpc₀ (by decide) cLw cStep cBne hAl hne hrem
        (by omega) hcap ha0 ha2 hsp hra hmem hf0
  by_cases hdone : rem = ws.length
  · have hb : ((rem == ws.length) : Bool) = true := beq_iff_eq.mpr hdone
    rw [hb, ite_eq_left rfl] at hpc1
    have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
      (by intro a; rw [hdm1])
    obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, _, hoff2⟩ :=
      step_pureJr hR1 hloc1 hpc1 cRet hra1 hraEven
    have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
    exact ⟨c2, sh2, ks2, fun clks hlen => by
        have hP : fifoLoopPcs 1069 ws.length ++ [BitVec.ofNat 32 (2 * 1074)] = pcs := by
          simp [pcs, hb]
        exact coreIoExec_castPcs (coreIoExec_chain_nilR hE1 hE2 clks (by rw [hP]; exact hlen)) hP,
      hR2, by rw [hb, ite_eq_left rfl]; exact hpc2,
      (congrArg MachineData.dmem hd2).trans hdm1,
        by rw [congrArg MachineData.regs hd2]; exact ha0_1,
      by rw [congrArg MachineData.regs hd2]; exact ha2_1,
          by rw [congrArg MachineData.regs hd2]; exact hsp1,
      by rw [congrArg MachineData.regs hd2]; exact hra1, by rw [hsh2f]; exact hf1,
      fun f hf =>
        by rw [hsh2f]; exact hf1o f hf, by rw [hsh2e]; exact hev1, by rw [hsh2fl]; exact hfl1,
      bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) hfl1 hoff1 hoff2⟩
  · have hb : ((rem == ws.length) : Bool) = false := beq_false_of_ne hdone
    rw [hb, ite_eq_right Bool.false_ne_true] at hpc1
    exact ⟨c1, sh1, ks1, fun clks hlen => by
        have hP : fifoLoopPcs 1069 ws.length = pcs := by simp [pcs, hb]
        exact coreIoExec_castPcs (hE1 clks (by rw [hP]; exact hlen)) hP,
      hR1, by rw [hb, ite_eq_right Bool.false_ne_true]; exact hpc1,
      hdm1, ha0_1, ha2_1, hsp1, hra1, hf1, hf1o, hev1, hfl1, hoff1⟩

/-- Resumable `c2_pop18_n` chunk (`1 ≤ k ≤ rem`, returns to `ra` when `rem = k`). -/
theorem c2Pop18Chunk_io {rem : Nat} {ptr sp ra : BitVec 32} {olds vs rest2 : List (BitVec 32)}
    {R : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1076))
    (hAl : isAligned .W32 ptr = true) (hraEven : ra.getLsbD 0 = false)
    (hne : vs ≠ []) (hEq : olds.length = vs.length) (hrem : vs.length ≤ rem) (hremLt : rem ≤ 32)
    (ha0 : ks₀.data.regs.get .a0 = ptr) (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 rem)
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt ptr olds ⋆ R)
    (hf2 : (shared₀.fifos.get 2).entries = vs ++ rest2) :
    let pcs :=
      fifoLoopPcs 1076 vs.length ++ (if rem == vs.length then [BitVec.ofNat 32 (2 * 1081)] else [])
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' (vs.map (.fifoPop 2)) pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = (if rem == vs.length then Int64.ofBitVec (ra.zeroExtend 64) else pcAt 0#32 (2 *
        1076)) ∧
      (ks'.data.dmem =⋆ WordsAt ptr vs ⋆ R) ∧
      ks'.data.regs.get .a0 = ptr + BitVec.ofNat 32 (4 * vs.length) ∧
      ks'.data.regs.get .a2 = BitVec.ofNat 32 (rem - vs.length) ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      (shared'.fifos.get 2).entries = rest2 ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  intro pcs
  obtain ⟨_, _, _, _, _, _, cSw, cStep, cBne, cRet, _, _, _, _, _⟩ := c2_subrs_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, ha0_1, ha2_1, hsp1, hra1, hf1, hf1o, hev1, hfl1,
    hdom1, hoff1⟩ :=
    bioFifoPopChunk_io (cid := 2) (fid := 2) (h0 := 1076) (rem := rem) (ptr := ptr) (sp :=
      sp) (ra := ra)
      hrel₀ hlocal₀ hpc₀ (by decide) cSw cStep cBne hAl hne hEq hrem
        (by omega) ha0 ha2 hsp hra hmem hf2
  by_cases hdone : rem = vs.length
  · have hb : ((rem == vs.length) : Bool) = true := beq_iff_eq.mpr hdone
    rw [hb, ite_eq_left rfl] at hpc1
    have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
    obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, _, hoff2⟩ :=
      step_pureJr hR1 hloc1 hpc1 cRet hra1 hraEven
    have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
    exact ⟨c2, sh2, ks2, fun clks hlen => by
        have hP : fifoLoopPcs 1076 vs.length ++ [BitVec.ofNat 32 (2 * 1081)] = pcs := by
          simp [pcs, hb]
        exact coreIoExec_castPcs (coreIoExec_chain_nilR hE1 hE2 clks (by rw [hP]; exact hlen)) hP,
      hR2, by rw [hb, ite_eq_left rfl]; exact hpc2,
      by rw [congrArg MachineData.dmem hd2]; exact hdm1,
          by rw [congrArg MachineData.regs hd2]; exact ha0_1,
      by rw [congrArg MachineData.regs hd2]; exact ha2_1,
          by rw [congrArg MachineData.regs hd2]; exact hsp1,
      by rw [congrArg MachineData.regs hd2]; exact hra1, by rw [hsh2f]; exact hf1,
      fun f hf =>
        by rw [hsh2f]; exact hf1o f hf, by rw [hsh2e]; exact hev1, by rw [hsh2fl]; exact hfl1,
      fun a => by rw [congrArg MachineData.dmem hd2, hdom1 a],
      bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff2⟩
  · have hb : ((rem == vs.length) : Bool) = false := beq_false_of_ne hdone
    rw [hb, ite_eq_right Bool.false_ne_true] at hpc1
    exact ⟨c1, sh1, ks1, fun clks hlen => by
        have hP : fifoLoopPcs 1076 vs.length = pcs := by simp [pcs, hb]
        exact coreIoExec_castPcs (hE1 clks (by rw [hP]; exact hlen)) hP,
      hR1, by rw [hb, ite_eq_right Bool.false_ne_true]; exact hpc1,
      hdm1, ha0_1, ha2_1, hsp1, hra1, hf1, hf1o, hev1, hfl1, hdom1, hoff1⟩

/-- Resumable `c2_pop19_n` chunk (`1 ≤ k ≤ rem`, returns to `ra` when `rem = k`). -/
theorem c2Pop19Chunk_io {rem : Nat} {ptr sp ra : BitVec 32} {olds vs rest3 : List (BitVec 32)}
    {R : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1083))
    (hAl : isAligned .W32 ptr = true) (hraEven : ra.getLsbD 0 = false)
    (hne : vs ≠ []) (hEq : olds.length = vs.length) (hrem : vs.length ≤ rem) (hremLt : rem ≤ 32)
    (ha0 : ks₀.data.regs.get .a0 = ptr) (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 rem)
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt ptr olds ⋆ R)
    (hf3 : (shared₀.fifos.get 3).entries = vs ++ rest3) :
    let pcs :=
      fifoLoopPcs 1083 vs.length ++ (if rem == vs.length then [BitVec.ofNat 32 (2 * 1088)] else [])
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' (vs.map (.fifoPop 3)) pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = (if rem == vs.length then Int64.ofBitVec (ra.zeroExtend 64) else pcAt 0#32 (2 *
        1083)) ∧
      (ks'.data.dmem =⋆ WordsAt ptr vs ⋆ R) ∧
      ks'.data.regs.get .a0 = ptr + BitVec.ofNat 32 (4 * vs.length) ∧
      ks'.data.regs.get .a2 = BitVec.ofNat 32 (rem - vs.length) ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      (shared'.fifos.get 3).entries = rest3 ∧
      (∀ f : FifoId, f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  intro pcs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, cSw, cStep, cBne, cRet⟩ := c2_subrs_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, ha0_1, ha2_1, hsp1, hra1, hf1, hf1o, hev1, hfl1,
    hdom1, hoff1⟩ :=
    bioFifoPopChunk_io (cid := 2) (fid := 3) (h0 := 1083) (rem := rem) (ptr := ptr) (sp :=
      sp) (ra := ra)
      hrel₀ hlocal₀ hpc₀ (by decide) cSw cStep cBne hAl hne hEq hrem
        (by omega) ha0 ha2 hsp hra hmem hf3
  by_cases hdone : rem = vs.length
  · have hb : ((rem == vs.length) : Bool) = true := beq_iff_eq.mpr hdone
    rw [hb, ite_eq_left rfl] at hpc1
    have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
    obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, _, hoff2⟩ :=
      step_pureJr hR1 hloc1 hpc1 cRet hra1 hraEven
    have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
    exact ⟨c2, sh2, ks2, fun clks hlen => by
        have hP : fifoLoopPcs 1083 vs.length ++ [BitVec.ofNat 32 (2 * 1088)] = pcs := by
          simp [pcs, hb]
        exact coreIoExec_castPcs (coreIoExec_chain_nilR hE1 hE2 clks (by rw [hP]; exact hlen)) hP,
      hR2, by rw [hb, ite_eq_left rfl]; exact hpc2,
      by rw [congrArg MachineData.dmem hd2]; exact hdm1,
          by rw [congrArg MachineData.regs hd2]; exact ha0_1,
      by rw [congrArg MachineData.regs hd2]; exact ha2_1,
          by rw [congrArg MachineData.regs hd2]; exact hsp1,
      by rw [congrArg MachineData.regs hd2]; exact hra1, by rw [hsh2f]; exact hf1,
      fun f hf =>
        by rw [hsh2f]; exact hf1o f hf, by rw [hsh2e]; exact hev1, by rw [hsh2fl]; exact hfl1,
      fun a => by rw [congrArg MachineData.dmem hd2, hdom1 a],
      bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff2⟩
  · have hb : ((rem == vs.length) : Bool) = false := beq_false_of_ne hdone
    rw [hb, ite_eq_right Bool.false_ne_true] at hpc1
    exact ⟨c1, sh1, ks1, fun clks hlen => by
        have hP : fifoLoopPcs 1083 vs.length = pcs := by simp [pcs, hb]
        exact coreIoExec_castPcs (hE1 clks (by rw [hP]; exact hlen)) hP,
      hR1, by rw [hb, ite_eq_right Bool.false_ne_true]; exact hpc1,
      hdm1, ha0_1, ha2_1, hsp1, hra1, hf1, hf1o, hev1, hfl1, hdom1, hoff1⟩

/-! ## 3. Core 2 Boot, Phase 1 Comb & Phase 2 L1 PC Traces & Wave Theorems -/

noncomputable def c2Wave0Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 0, BitVec.ofNat 32 4] ++ blockPcs 0#32 (2 * 1096) c2BootProlBody ++
  [BitVec.ofNat 32 (2 * 1104)] ++ c2Pop18_8Pcs

noncomputable def c2Wave1Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1105)] ++ inlineWaitEvPcs 1106 ++
  [BitVec.ofNat 32 (2 * 1109), BitVec.ofNat 32 (2 * 1110)]

noncomputable def c2Wave2Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1111), BitVec.ofNat 32 (2 * 1113)] ++ comb4cRunPcs 2

noncomputable def c2Wave3Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1168)] ++ inlineWaitEvPcs 1170 ++
  [BitVec.ofNat 32 (2 * 1173), BitVec.ofNat 32 (2 * 1174),
   BitVec.ofNat 32 (2 * 1175), BitVec.ofNat 32 (2 * 1176), BitVec.ofNat 32 (2 * 1178)]

noncomputable def c2Wave5Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1179), BitVec.ofNat 32 (2 * 1181)] ++ bcRunPcs bcXyzzAddProg ++
  [BitVec.ofNat 32 (2 * 1182)] ++ c2WaitEv1Pcs ++
  [BitVec.ofNat 32 (2 * 1183), BitVec.ofNat 32 (2 * 1184), BitVec.ofNat 32 (2 * 1185)]

/-- **Core 2 Wave 0 (`0x0000 .. 0x08a2`, pure `BioIsa` boot!):**
from reset `pc = 0#32` and `ImemMatchesImage`, sets `sp := 0x0ed0`, pops 8w `z ← FIFO2` (`x18`)
into `256(sp)`, and establishes `Core2Rodata` + full 84-word stack frame. -/
theorem c2Wave0_bootPopZ_io {z rest2 : List (BitVec 32)}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0#32)
    (him : ImemMatchesImage (shared₀.imems.get 2) p256_4core_c2)
    (hzL : z.length = 8) (hf2 : (shared₀.fifos.get 2).entries = z ++ rest2) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (pad3 : List (BitVec 32)) (m0 m1 m2 r0 r1 w0 w1 j top : BitVec 32)
      (s : Fin 8 → List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = c2Wave0Pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared' (z.map (.fifoPop 2)) c2Wave0Pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      BioLocalSramDom ks'.data.dmem ∧
      ks'.pc = pcAt 0#32 (2 * 1105) ∧
      ks'.data.regs.get .sp = c2Sp ∧
      pad3.length = 3 ∧ (∀ i : Fin 8, (s i).length = 8) ∧
      (ks'.data.dmem =⋆ Core2Rodata ⋆ WordsAt 0x0eb0#32 pad3 ⋆
        Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ Slots8 c2Sp s ⋆ WordsAt (c2Sp + 256#32) z ⋆
        Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆
          Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32))) ∧
      (shared'.fifos.get 2).entries = rest2 ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      ImemMatchesImage (shared'.imems.get 2) p256_4core_c2 := by
  obtain ⟨cLui, cJal, cProl, cJalPop, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _⟩ := c2_p12_chks
  obtain ⟨ks₀, hrel₀, hloc₀, hpc₀, hstkL, hmem₀⟩ := c23_boot_init (cid :=
    2) (Or.inl rfl) hnt hnp hpc him
  simp only [↓reduceIte] at hmem₀
  obtain ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, s, zOld, hp3L, hsL, hzOldL, hstkEq⟩ :=
    c2_stack84_to_slots8 _ hstkL
  rw [hstkEq] at hmem₀
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hloc₀ hpc₀ cLui (P := fun ms =>
      ms.pc = pcAt 0#32 4 ∧ ms.data.dmem = ks₀.data.dmem ∧ ms.data.regs.get .sp = 0x1000#32) (by
      refine sl_lui (v := 0x1000#32) rfl fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c2 rfl, rfl, by rw [hq1]; rget_simp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hloc₀ (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJal (tgtOff := 2 * 1096) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  rw [RegFile.set_x0] at hr2
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hloc₀
    (by intro a; rw [hdm2, hdm1])
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, hsp3, ha0_3⟩, _, hoff3⟩ :=
    step_pureSL hR2 hloc2 hpc2 cProl (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1104) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .sp = c2Sp ∧ ms.data.regs.get .a0 = c2Sp + 256#32) (by
      unfold c2BootProlBody
      refine sl_addi (v := 0#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine sl_addi (v := 0#32) (by rget_simp; rfl) fun q2 hq2 => ?_
      refine sl_addi (v := 0#32) (by rget_simp; rfl) fun q3 hq3 => ?_
      refine sl_addi (v := 0#32) (by rget_simp; rfl) fun q4 hq4 => ?_
      refine sl_addi (v := 0#32) (by rget_simp; rfl) fun q5 hq5 => ?_
      refine sl_addi (v := 0#32) (by rget_simp; rfl) fun q6 hq6 => ?_
      refine sl_addi (v := c2Sp)
        (by rw [hq6, hq5, hq4, hq3, hq2, hq1]; rget_simp; rw [hr2, hsp1]; decide) fun q7 hq7 => ?_
      refine sl_addi (v := c2Sp + 256#32) (by rw [hq7]; rget_simp; rfl) fun q8 hq8 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c2 rfl, hdm2.trans hdm1,
        by rw [hq8, hq7]; rget_simp, by rw [hq8]; rget_simp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hloc₀ (by intro a; rw [hdm3])
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hr4, hdm4, _, hoff4⟩ :=
    step_pureJal hR3 hloc3 hpc3 cJalPop (tgtOff := 2 * 1075) (by decide) (by decide)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hloc₀
    (by intro a; rw [hdm4, hdm3])
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hdm5, hsp5, hf5, hf5o, hev5, hfl5, hdom5, _⟩ :=
    c2Pop18_8_io (ptr := c2Sp + 256#32) (sp := c2Sp) (ra := BitVec.ofNat 32 (2 * 1104) + 2#32)
      (olds := zOld) (vs := z) (rest2 := rest2)
      (R := Core2Rodata ⋆ WordsAt 0x0eb0#32 pad3 ⋆
        Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆ Slots8 c2Sp s ⋆
        Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆ Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32)))
      hR4 hloc4 hpc4 (isAligned_w32_add c2Sp_aligned 256 (by decide)) (by decide) hzOldL hzL
      (by
        rw [hr4]; rget_simp; exact ha0_3) (by rw [hr4]; rget_simp; exact hsp3)
          (by rw [hr4]; rget_simp)
      (by rw [hdm4, hdm3]; exact (congrFun (by ac_rfl) _).mp hmem₀)
      (by rw [hsh4f, hsh3f, hsh2f, hsh1f]; exact hf2)
  have hEall :=
    coreIoExec_chain_nilL (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5
  have h0b : blockPcs 0#32 0 [(4, ⟨.LUI .sp (.int64 1)⟩)] = [BitVec.ofNat 32 0] := by
    simp only [blockPcs, BitVec.zero_add]
  have hPcs : (((blockPcs 0#32 0 [(4, ⟨.LUI .sp (.int64 1)⟩)] ++ [BitVec.ofNat 32 4]) ++
      blockPcs 0#32 (2 * 1096) c2BootProlBody) ++ [BitVec.ofNat 32 (2 * 1104)]) ++
        c2Pop18_8Pcs = c2Wave0Pcs := by
    rw [h0b]; simp only [c2Wave0Pcs, List.append_assoc, List.cons_append, List.nil_append]
  have hIm5 := imemMatchesImage_of_rel_rodata (cid := 2) (Or.inl rfl)
    (R := WordsAt 0x0eb0#32 pad3 ⋆ Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆ Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆
      Eq ((UInt32.ofBitVec r0).At (c2Sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1).At (c2Sp - 4#32)) ⋆
      Slots8 c2Sp s ⋆ WordsAt (c2Sp + 256#32) z ⋆ Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆
      Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆ Eq ((UInt32.ofBitVec j).At (c2Sp + 296#32)) ⋆
      Eq ((UInt32.ofBitVec top).At (c2Sp + 300#32))) hR5 (by
    simp only [↓reduceIte]; exact (congrFun (by ac_rfl) _).mp hdm5)
  exact ⟨c5, sh5, ks5, pad3, m0, m1, m2, r0, r1, w0, w1, j, top, s,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR5, bioLocalSramDom_of_iff hloc4 hdom5, by rw [hpc5]; decide, hsp5, hp3L, hsL,
    (congrFun (by ac_rfl) _).mp hdm5, hf5, fun f hf =>
      by rw [hf5o f hf, hsh4f, hsh3f, hsh2f, hsh1f],
    by rw [hev5, hsh4e, hsh3e, hsh2e, hsh1e], by rw [hfl5, hsh4fl, hsh3fl, hsh2fl, hsh1fl], hIm5⟩

/-- **Core 2 Wave 1 (`0x08a2 .. 0x08ae`):** waits & clears `ev0` (`mask = 1#32`), sets `ev4`
(`16#32`). -/
theorem c2Wave1_waitEv0SetEv4_io {core₀ : BioCoreState} {shared₀ : BioSharedState}
  {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1105)) (hsp : ks₀.data.regs.get .sp = c2Sp)
    (hready : (1#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave1Pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.evWait 1#32 shared₀.aggregatedEvents, .evClr ((1#32).extractLsb' 0 24),
           .evSet ((16#32).extractLsb' 0 24)] c2Wave1Pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1111) ∧ ks'.data.dmem = ks₀.data.dmem ∧ ks'.data.regs.get .sp = c2Sp ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits =
        (shared₀.eventBits &&& ~~~((1#32).extractLsb' 0 24)) ||| ((16#32).extractLsb' 0 24) ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, cLi1, cM, cW, cC, cLi16, cSet, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _⟩ := c2_p12_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cLi1 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1106) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = 1#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := 1#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c2 rfl, rfl, by rw [hq1]; rget_simp,
        by rw [hq1]; rget_simp; exact hsp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hAgg1 : sh1.aggregatedEvents = shared₀.aggregatedEvents := by
    have h := (hE1 [0#30] (by simp [blockPcs])).comm_eq
    simp only [applyBioIoOps, List.foldl_nil] at h
    unfold BioSharedState.aggregatedEvents; rw [h.1, h.2.1, h.2.2.1]
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, hsp2, _, hf2, hev2, hfl2, hoff2⟩ :=
    bioInlineWaitEv_io (cid := 2) (h0 := 1106) (rs := .a0) (rd := .a1) (mask := 1#32) (sp := c2Sp)
      (ra := ks1.data.regs.get .ra) hR1 hpc1 cM cW cC (by decide) (by decide) (by decide)
        (by decide)
      (by decide) (by decide) ha0_1 hsp1 rfl (Or.inr (by rw [hAgg1]; exact hready))
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm2, hdm1])
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, ha3_3, hsp3⟩, _, hoff3⟩ :=
    step_pureSL hR2 hloc2 hpc2 cLi16 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1110) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a3 = 16#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := 16#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c2 rfl, hdm2.trans hdm1, by rw [hq1]; rget_simp,
        by rw [hq1]; rget_simp; exact hsp2⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hd4, hf4, hev4, hfl4, hoff4⟩ :=
    step_evSet_ex (v := 16#32) hR3 hpc3 (Or.inl rfl) cSet (by decide) ha3_3
  have hEall := coreIoExec_chain (coreIoExec_chain_nilR (coreIoExec_chain_nilL hE1 hE2) hE3) hE4
  have h1105 : blockPcs 0#32 (2 * 1105) [(2,
    ⟨.ADDI .a0 .x0 (.int64 1)⟩)] = [BitVec.ofNat 32 (2 * 1105)] := by
    simp only [blockPcs, BitVec.zero_add]
  have h1109 : blockPcs 0#32 (2 * 1109) [(2,
    ⟨.ADDI .a3 .x0 (.int64 16)⟩)] = [BitVec.ofNat 32 (2 * 1109)] := by
    simp only [blockPcs, BitVec.zero_add]
  have hPcs : ((blockPcs 0#32 (2 * 1105) [(2, ⟨.ADDI .a0 .x0 (.int64 1)⟩)] ++
    inlineWaitEvPcs 1106) ++
      blockPcs 0#32 (2 * 1109) [(2, ⟨.ADDI .a3 .x0 (.int64 16)⟩)]) ++
        [BitVec.ofNat 32 (2 * 1110)] = c2Wave1Pcs := by
    rw [h1105, h1109]; simp only [c2Wave1Pcs, List.append_assoc, List.cons_append, List.nil_append]
  have hoffAll := bioOffDmemPreserved_trans'' (by intro a; rw [hdm3]) (by rw [hsh3fl, hfl2, hsh1fl])
    (bioOffDmemPreserved_trans'' (by intro a; rw [hdm2, hdm1]) (by rw [hfl2, hsh1fl])
      (bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) hsh1fl hoff1 hoff2) hoff3) hoff4
  exact ⟨c4, sh4, ks4, fun clks hlen => by
      have h := coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs
      simpa only [hAgg1, List.cons_append, List.nil_append] using h,
    hR4, hpc4.trans (pcAt_eq_c2 rfl), (congrArg MachineData.dmem hd4).trans hdm3,
    by rw [congrArg MachineData.regs hd4]; exact hsp3,
    by rw [hf4, hsh3f, hf2, hsh1f], by rw [hev4, hsh3e, hev2, hsh1e], by rw [hfl4, hsh3fl, hfl2,
                                                                          hsh1fl], hoffAll⟩

/-- **Core 2 Wave 2 (`0x08ae .. 0x0920`, Phase 1 Comb):** pops `(w0, w1) ← FIFO2` (`x18`, leaving
`FIFO2` empty) and executes `COMB_RUN_4C 288, 296` → Montgomery XYZZ `Q2 = comb4cRunPt 2 w0 w1`. -/
theorem c2Wave2_popW01Comb_io {w0Old w1Old jOld r0Old r1Old m0 m1 m2 w0 w1 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1111)) (hsp : ks₀.data.regs.get .sp = c2Sp)
    (hsLen : ∀ i : Fin 8, (s i).length = 8)
    (hmem : ks₀.data.dmem =⋆ Slots8 c2Sp s ⋆
      Eq ((UInt32.ofBitVec w0Old).At (c2Sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1Old).At (c2Sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec jOld).At (c2Sp + 296#32)) ⋆
      Eq ((UInt32.ofBitVec r0Old).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1Old).At (c2Sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Core2Rodata ⋆ R)
    (hf2 : (shared₀.fifos.get 2).entries = [w0, w1]) :
    let Q := comb4cRunPt 2 w0 w1
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)) (r0' r1' m0' m1' m2' u : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave2Pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.fifoPop 2 w0, .fifoPop 2 w1, .fifoPush 2 u, .fifoPop 2 u] c2Wave2Pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1168) ∧
      (∀ i : Fin 8, (s' i).length = 8) ∧
      evalWords32 (s' 0) % p256 = Q.X ∧ evalWords32 (s' 1) % p256 = Q.Y ∧
      evalWords32 (s' 2) % p256 = Q.ZZ ∧ evalWords32 (s' 3) % p256 = Q.ZZZ ∧
      ks'.data.regs.get .sp = c2Sp ∧
      (ks'.data.dmem =⋆ Slots8 c2Sp s' ⋆
        Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec w1).At (c2Sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec 0xffffffff#32).At (c2Sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0').At (c2Sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1').At (c2Sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (c2Sp - 20#32)) ⋆
          Eq ((UInt32.ofBitVec m1').At (c2Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (c2Sp - 12#32)) ⋆ Core2Rodata ⋆ R) ∧
      (shared'.fifos.get 2).entries = [] ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  intro Q
  obtain ⟨_, _, _, _, _, _, _, _, _, _, cSw0, cSw1, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _⟩ := c2_p12_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hr1, hdm1, hf1, _, hf1o, hev1, hfl1, hdom1, hoff1⟩ :=
    step_swPopFifo_ex (old := w0Old) hrel₀ hlocal₀ hpc₀ (Or.inr rfl) cSw0 (by decide)
      (R := Slots8 c2Sp s ⋆ Eq ((UInt32.ofBitVec w1Old).At (c2Sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec jOld).At (c2Sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0Old).At (c2Sp - 8#32)) ⋆
          Eq ((UInt32.ofBitVec r1Old).At (c2Sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Core2Rodata ⋆ R)
      (by rw [hsp]; exact (congrFun (by ac_rfl) _).mp hmem)
      (by rw [hsp]; exact isAligned_w32_add c2Sp_aligned 288 (by decide)) hf2
  rw [show ks₀.data.regs.get .sp + (288 : Int64).toBitVec.setWidth 32 =
    c2Sp + 288#32 by rw [hsp]; rfl] at hdm1
  have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
  have hsp1 : ks1.data.regs.get .sp = c2Sp := by rw [hr1]; exact hsp
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, hf2', _, hf2o, hev2, hfl2, hdom2, hoff2⟩ :=
    step_swPopFifo_ex (old := w1Old) hR1 hloc1 (hpc1.trans (pcAt_eq_c2 rfl)) (Or.inr rfl) cSw1
      (by decide)
      (R := Slots8 c2Sp s ⋆ Eq ((UInt32.ofBitVec w0).At (c2Sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec jOld).At (c2Sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0Old).At (c2Sp - 8#32)) ⋆
          Eq ((UInt32.ofBitVec r1Old).At (c2Sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Core2Rodata ⋆ R)
      (by rw [hsp1]; exact (congrFun (by ac_rfl) _).mp hdm1)
      (by rw [hsp1]; exact isAligned_w32_add c2Sp_aligned 292 (by decide)) hf1
  rw [show ks1.data.regs.get .sp + (292 : Int64).toBitVec.setWidth 32 =
    c2Sp + 292#32 by rw [hsp1]; rfl] at hdm2
  have hloc2 := bioLocalSramDom_of_iff hloc1 hdom2
  have hRoComb : Core2Rodata =
      HalfwordsAt ((c23BcDblOff 2).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
      HalfwordsAt ((c23BcMmaddOff 2).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcMmaddProg) ⋆
      CombTableAt 0x0ab0#32 (c23TblLo 2) ⋆ CombTableAt 0x0cb0#32 (c23TblHi 2) ⋆
      (HalfwordsAt 0x0a42#32 (encodeBc bcE8C2RProg) ⋆
        HalfwordsAt 0x0a4a#32 (encodeBc bcDblXzzProg) ⋆
       HalfwordsAt 0x0a64#32 (encodeBc bcXyzzAddProg) ⋆ WordsAt 0x0a90#32 constNWords) := by
    have hd : (c23BcDblOff 2).toBitVec.setWidth 32 + 0x1000#32 = 0x0a00#32 := by decide
    have hm : (c23BcMmaddOff 2).toBitVec.setWidth 32 + 0x1000#32 = 0x0a26#32 := by decide
    rw [hd, hm]; unfold Core2Rodata; ac_rfl
  obtain ⟨c3, sh3, ks3, s', r0', r1', m0', m1', m2', u, hE3, hR3, hpc3, hs'L, hX, hY, hZZ, hZZZ,
    hsp3, hdm3, hf3, hf3o, hev3, hfl3, hdom3, hoff3⟩ :=
    comb4cRun_io (cid := 2) (Or.inl rfl) (sp := c2Sp) (w0 := w0) (w1 := w1)
      (jOld := jOld) (r0Old := r0Old) (r1Old := r1Old) (m0 := m0) (m1 := m1) (m2 := m2)
      (R := (HalfwordsAt 0x0a42#32 (encodeBc bcE8C2RProg) ⋆
        HalfwordsAt 0x0a4a#32 (encodeBc bcDblXzzProg) ⋆
        HalfwordsAt 0x0a64#32 (encodeBc bcXyzzAddProg) ⋆ WordsAt 0x0a90#32 constNWords) ⋆ R)
      hR2 hloc2 (hpc2.trans (pcAt_eq_c2 rfl)) c2Sp_aligned c2SlotNe0 hsLen (by rw [hr2]; exact hsp1)
      (by have h := hdm2; rw [hRoComb] at h; exact (congrFun (by ac_rfl) _).mp h) hf2'
  have hEall := coreIoExec_chain (coreIoExec_chain hE1 hE2) hE3
  have hPcs : ([BitVec.ofNat 32 (2 * 1111)] ++ [BitVec.ofNat 32 (2 * 1113)]) ++
    comb4cRunPcs 2 = c2Wave2Pcs := by
    rw [show [BitVec.ofNat 32 (2 * 1111)] ++ [BitVec.ofNat 32 (2 * 1113)] =
      [BitVec.ofNat 32 (2 * 1111), BitVec.ofNat 32 (2 * 1113)] from rfl]; rfl
  exact ⟨c3, sh3, ks3, s', r0', r1', m0', m1', m2', u,
    fun clks hlen => by
      have h := coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs
      simpa only [List.cons_append, List.nil_append] using h,
    hR3, hpc3, hs'L, hX, hY, hZZ, hZZZ, hsp3,
    by rw [hRoComb]; exact (congrFun (by ac_rfl) _).mp hdm3,
    hf3, fun f hf => by rw [hf3o f hf, hf2o f hf, hf1o f hf],
    by rw [hev3, hev2, hev1], by rw [hfl3, hfl2, hfl1],
    fun a => by rw [hdom3 a, hdom2 a, hdom1 a],
    bioOffDmemPreserved_trans'' (fun a => (hdom2 a).trans (hdom1 a)) (by rw [hfl2, hfl1])
      (bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff2) hoff3⟩

/-- **Core 2 Wave 3 (`0x0920 .. 0x0934 → 0x0868`):** waits & clears `ev5`, sets `ev2` (`4#32` → C3),
sets `a0 := sp + 128, a2 := 32`, and jumps to `c2_pop18_n` (`h = 1076`, `ra = 2 * 1179`). -/
theorem c2Wave3_waitEv5SetEv2SetupQ3_io {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1168)) (hsp : ks₀.data.regs.get .sp = c2Sp)
    (hready : (32#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave3Pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.evWait 32#32 shared₀.aggregatedEvents, .evClr ((32#32).extractLsb' 0 24),
           .evSet ((4#32).extractLsb' 0 24)] c2Wave3Pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1076) ∧ ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = c2Sp ∧ ks'.data.regs.get .a0 = c2Sp + 128#32 ∧
      ks'.data.regs.get .a2 = 32#32 ∧ ks'.data.regs.get .ra = BitVec.ofNat 32 (2 * 1179) ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits =
        (shared₀.eventBits &&& ~~~((32#32).extractLsb' 0 24)) ||| ((4#32).extractLsb' 0 24) ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, cLi32, cM, cW, cC, cLi4, cSet, cSetup, cJal,
    _, _, _, _, _, _, _⟩ := c2_p12_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cLi32 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1170) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = 32#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := 32#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c2 rfl, rfl, by rw [hq1]; rget_simp,
        by rw [hq1]; rget_simp; exact hsp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hAgg1 : sh1.aggregatedEvents = shared₀.aggregatedEvents := by
    have h := (hE1 [0#30] (by simp [blockPcs])).comm_eq
    simp only [applyBioIoOps, List.foldl_nil] at h
    unfold BioSharedState.aggregatedEvents; rw [h.1, h.2.1, h.2.2.1]
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, hsp2, _, hf2, hev2, hfl2, hoff2⟩ :=
    bioInlineWaitEv_io (cid := 2) (h0 := 1170) (rs := .a0) (rd := .a1) (mask := 32#32) (sp := c2Sp)
      (ra := ks1.data.regs.get .ra) hR1 hpc1 cM cW cC (by decide) (by decide) (by decide)
        (by decide)
      (by decide) (by decide) ha0_1 hsp1 rfl (Or.inr (by rw [hAgg1]; exact hready))
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm2, hdm1])
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, ha0_3, hsp3⟩, _, hoff3⟩ :=
    step_pureSL hR2 hloc2 hpc2 cLi4 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1174) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = 4#32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := 4#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c2 rfl, hdm2.trans hdm1, by rw [hq1]; rget_simp,
        by rw [hq1]; rget_simp; exact hsp2⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hd4, hf4, hev4, hfl4, hoff4⟩ :=
    step_evSet_ex (v := 4#32) hR3 hpc3 (Or.inl rfl) cSet (by decide) ha0_3
  have hdm4 : ks4.data.dmem = ks₀.data.dmem := (congrArg MachineData.dmem hd4).trans hdm3
  have hsp4 : ks4.data.regs.get .sp = c2Sp := by rw [congrArg MachineData.regs hd4]; exact hsp3
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm4])
  obtain ⟨c5, sh5, ks5, hE5, hR5, ⟨hpc5, hdm5, ha0_5, ha2_5, hsp5⟩, _, hoff5⟩ :=
    step_pureSL hR4 hloc4 (hpc4.trans (pcAt_eq_c2 rfl)) cSetup (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1178) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 128#32 ∧ ms.data.regs.get .a2 = 32#32 ∧
        ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 128#32) (by rw [hsp4]; rfl) fun q1 hq1 => ?_
      refine sl_addi (v := 32#32) (by rget_simp; rfl) fun q2 hq2 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c2 rfl, hdm4, by rw [hq2, hq1]; rget_simp,
        by rw [hq2]; rget_simp, by rw [hq2, hq1]; rget_simp; exact hsp4⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm5])
  obtain ⟨c6, sh6, ks6, hE6, hR6, hpc6, hr6, hdm6, _, hoff6⟩ :=
    step_pureJal hR5 hloc5 hpc5 cJal (tgtOff := 2 * 1076) (by decide) (by decide)
  have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain
    (coreIoExec_chain_nilR (coreIoExec_chain_nilL hE1 hE2) hE3) hE4) hE5) hE6
  have h1168 : blockPcs 0#32 (2 * 1168) [(4,
    ⟨.ADDI .a0 .x0 (.int64 32)⟩)] = [BitVec.ofNat 32 (2 * 1168)] := by
    simp only [blockPcs, BitVec.zero_add]
  have h1173 : blockPcs 0#32 (2 * 1173) [(2,
    ⟨.ADDI .a0 .x0 (.int64 4)⟩)] = [BitVec.ofNat 32 (2 * 1173)] := by
    simp only [blockPcs, BitVec.zero_add]
  have hPcs : ((((blockPcs 0#32 (2 * 1168) [(4, ⟨.ADDI .a0 .x0 (.int64 32)⟩)] ++
    inlineWaitEvPcs 1170) ++
      blockPcs 0#32 (2 * 1173) [(2, ⟨.ADDI .a0 .x0 (.int64 4)⟩)]) ++
        [BitVec.ofNat 32 (2 * 1174)]) ++
      blockPcs 0#32 (2 * 1175) [(2, ⟨.ADDI .a0 .sp (.int64 128)⟩), (4,
        ⟨.ADDI .a2 .x0 (.int64 32)⟩)]) ++
      [BitVec.ofNat 32 (2 * 1178)] = c2Wave3Pcs := by
    rw [h1168, h1173]; simp only [c2Wave3Pcs, blockPcs, BitVec.zero_add,
      List.append_assoc, List.cons_append, List.nil_append]
  have hoffAll : bioOffDmemPreserved 2 ks₀.data.dmem shared₀ sh6 := by
    have f2 : sh2.filter = shared₀.filter := by rw [hfl2, hsh1fl]
    have f3 : sh3.filter = shared₀.filter := by rw [hsh3fl, f2]
    have f4 : sh4.filter = shared₀.filter := by rw [hfl4, f3]
    exact bioOffDmemPreserved_trans'' (by intro a; rw [hdm5]) (by rw [hsh5fl, f4])
      (bioOffDmemPreserved_trans'' (by intro a; rw [hdm4]) f4
        (bioOffDmemPreserved_trans'' (by intro a; rw [hdm3]) f3
          (bioOffDmemPreserved_trans'' (by intro a; rw [hdm2, hdm1]) f2
            (bioOffDmemPreserved_trans''
              (by intro a; rw [hdm1]) hsh1fl hoff1 hoff2) hoff3) hoff4) hoff5) hoff6
  exact ⟨c6, sh6, ks6, fun clks hlen => by
      have h := coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs
      simpa only [hAgg1, List.cons_append, List.nil_append] using h,
    hR6, hpc6, hdm6.trans hdm5, by rw [hr6]; rget_simp; exact hsp5,
    by rw [hr6]; rget_simp; exact ha0_5, by rw [hr6]; rget_simp; exact ha2_5,
    by rw [hr6]; rget_simp; decide,
    by rw [hsh6f, hsh5f, hf4, hsh3f, hf2, hsh1f],
    by rw [hsh6e, hsh5e, hev4, hsh3e, hev2, hsh1e],
    by rw [hsh6fl, hsh5fl, hfl4, hsh3fl, hfl2, hsh1fl], hoffAll⟩

/-- **Core 2 Wave 5 (`0x0936 .. 0x0942 → 0x0876`, Phase 2 L1 `Q23 = Q2 + Q3` + `ev1` wait):**
executes `bc_xyzz_add` (`s' 0..3 = xyzzAddMont Q2 Q3`), waits & clears `ev1`, sets `a0 := sp + 128,
a2 := 16`, and jumps to `c2_pop19_n` (`h = 1083`, `ra = 2 * 1186`). -/
theorem c2Wave5_xyzzAddWaitEv1_io {r0Old r1Old m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1179)) (hsp : ks₀.data.regs.get .sp = c2Sp)
    (hsLen : ∀ i : Fin 8, (s i).length = 8)
    (hmem : ks₀.data.dmem =⋆ Slots8 c2Sp s ⋆
      Eq ((UInt32.ofBitVec r0Old).At (c2Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1Old).At (c2Sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (c2Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c2Sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (c2Sp - 12#32)) ⋆ Core2Rodata ⋆ R)
    (hf2 : (shared₀.fifos.get 2).entries = [])
    (hready : (2#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    let Q2 : XyzzPt := ⟨evalWords32 (s 0) % p256, evalWords32 (s 1) % p256,
      evalWords32 (s 2) % p256, evalWords32 (s 3) % p256⟩
    let Q3 : XyzzPt := ⟨evalWords32 (s 4) % p256, evalWords32 (s 5) % p256,
      evalWords32 (s 6) % p256, evalWords32 (s 7) % p256⟩
    let Q23 := xyzzAddMont Q2 Q3
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)) (r0' r1' m0' m1' m2' u : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = c2Wave5Pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.fifoPush 2 u, .fifoPop 2 u, .evWait 2#32 shared₀.aggregatedEvents,
            .evClr 2#24] c2Wave5Pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1083) ∧
      (∀ i : Fin 8, (s' i).length = 8) ∧
      evalWords32 (s' 0) % p256 = Q23.X ∧ evalWords32 (s' 1) % p256 = Q23.Y ∧
      evalWords32 (s' 2) % p256 = Q23.ZZ ∧ evalWords32 (s' 3) % p256 = Q23.ZZZ ∧
      ks'.data.regs.get .sp = c2Sp ∧ ks'.data.regs.get .a0 = c2Sp + 128#32 ∧
      ks'.data.regs.get .a2 = 16#32 ∧ ks'.data.regs.get .ra = BitVec.ofNat 32 (2 * 1186) ∧
      (ks'.data.dmem =⋆ Slots8 c2Sp s' ⋆
        Eq ((UInt32.ofBitVec r0').At (c2Sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1').At (c2Sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (c2Sp - 20#32)) ⋆
          Eq ((UInt32.ofBitVec m1').At (c2Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (c2Sp - 12#32)) ⋆ Core2Rodata ⋆ R) ∧
      (shared'.fifos.get 2).entries = [] ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~2#24 ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  intro Q2 Q3 Q23
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    cBcOff, cJalBc, cJalW, cSetup, cJalPop, _, _⟩ := c2_p12_chks
  let bcOff32 : BitVec 32 := (-1436 : Int64).toBitVec.setWidth 32
  have hBcAddr : bcOff32 + 0x1000#32 = 0x0a64#32 := by decide
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cBcOff (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1181) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = bcOff32 ∧ ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := bcOff32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c2 rfl, rfl, by rw [hq1]; rget_simp,
        by rw [hq1]; rget_simp; exact hsp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJalBc (tgtOff := 2 * 712) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm2, hdm1])
  have hRoBc : Core2Rodata = HalfwordsAt (bcOff32 + 0x1000#32) (encodeBc bcXyzzAddProg) ⋆
      (HalfwordsAt 0x0a00#32 (encodeBc bcDblProg) ⋆ HalfwordsAt 0x0a26#32 (encodeBc bcMmaddProg) ⋆
       HalfwordsAt 0x0a42#32 (encodeBc bcE8C2RProg) ⋆
         HalfwordsAt 0x0a4a#32 (encodeBc bcDblXzzProg) ⋆
       WordsAt 0x0a90#32 constNWords ⋆ CombTableAt 0x0ab0#32 (c23TblLo 2) ⋆
         CombTableAt 0x0cb0#32 (c23TblHi 2)) := by
    rw [hBcAddr]; unfold Core2Rodata; ac_rfl
  obtain ⟨c3, sh3, ks3, s', r0', r1', m0', m1', m2', u, hE3, hR3, hpc3, hs'L, hs'Mod,
    hsp3, _, hdm3, hf3, hf3o, hev3, hfl3, hdom3, hoff3⟩ :=
    bcRun_io (cid := 2) (Or.inl rfl) bcXyzzAddProg (sp := c2Sp) (bcOff := bcOff32)
      (ra := BitVec.ofNat 32 (2 * 1181) + 2#32)
      (R := (HalfwordsAt 0x0a00#32 (encodeBc bcDblProg) ⋆
        HalfwordsAt 0x0a26#32 (encodeBc bcMmaddProg) ⋆
        HalfwordsAt 0x0a42#32 (encodeBc bcE8C2RProg) ⋆
          HalfwordsAt 0x0a4a#32 (encodeBc bcDblXzzProg) ⋆
        WordsAt 0x0a90#32 constNWords ⋆ CombTableAt 0x0ab0#32 (c23TblLo 2) ⋆
          CombTableAt 0x0cb0#32 (c23TblHi 2)) ⋆ R)
      hR2 hloc2 hpc2 c2Sp_aligned (by rw [hBcAddr]; decide) (by decide) c2SlotNe0 hsLen
      (by
        rw [hr2]; rget_simp; exact hsp1) (by rw [hr2]; rget_simp; exact ha0_1)
          (by rw [hr2]; rget_simp)
      (by rw [hdm2, hdm1]; have h := hmem; rw [hRoBc] at h; exact (congrFun (by ac_rfl) _).mp h)
      (by rw [hsh2f, hsh1f]; exact hf2)
  have hloc3 := bioLocalSramDom_of_iff hloc2 hdom3
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hr4, hdm4, _, hoff4⟩ :=
    step_pureJal hR3 hloc3 (by rw [hpc3]; decide) cJalW (tgtOff := 2 * 1090) (by decide) (by decide)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm4])
  have hE14 := coreIoExec_chain_nilR (coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3) hE4
  have hAgg4 : sh4.aggregatedEvents = shared₀.aggregatedEvents := by
    have h1 := (hE1 [0#30] (by simp [blockPcs])).comm_eq
    have h2 := (hE2 [0#30] rfl).comm_eq
    have h3 :=
      (hE3 (List.replicate (bcRunPcs bcXyzzAddProg).length 0#30) List.length_replicate).comm_eq
    have h4 := (hE4 [0#30] rfl).comm_eq
    simp only [applyBioIoOps, List.foldl_nil] at h1 h2 h4
    have hfev3 : sh3.fifoEvents = sh2.fifoEvents := h3.2.2.1
    have hfev4 : sh4.fifoEvents = shared₀.fifoEvents := by rw [h4.2.2.1, hfev3, h2.2.2.1, h1.2.2.1]
    have hev4' : sh4.eventBits = shared₀.eventBits := by rw [hsh4e, hev3, hsh2e, hsh1e]
    have hf4_eq : ∀ f : FifoId, (sh4.fifos.get f).entries = (shared₀.fifos.get f).entries :=
      fun f => by
      by_cases h2f : f = 2
      · subst h2f; rw [hsh4f, hf3, hf2]
      · rw [hsh4f, hf3o f h2f, hsh2f, hsh1f]
    have hf4_lv : ∀ f : FifoId, (sh4.fifos.get f).level = (shared₀.fifos.get f).level := fun f => by
      simp only [BioFifo.level, hf4_eq]
    have hfe : evalFifoEventBits sh4.fifos shared₀.fifoEvents =
        evalFifoEventBits shared₀.fifos shared₀.fifoEvents := by
      unfold evalFifoEventBits; dsimp only; simp only [hf4_lv]
    unfold BioSharedState.aggregatedEvents
    rw [hev4', hfev4, hfe]
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hdm5, hsp5, _, hf5, hev5, hfl5, hoff5⟩ :=
    c2WaitEv1_io (sp := c2Sp) (ra := BitVec.ofNat 32 (2 * 1182) + 2#32)
      hR4 hloc4 hpc4 (by decide) (by rw [hr4]; rget_simp; exact hsp3) (by rw [hr4]; rget_simp)
      (by rw [hAgg4]; exact hready)
  have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hloc3
    (by intro a; rw [hdm5, hdm4])
  obtain ⟨c6, sh6, ks6, hE6, hR6, ⟨hpc6, hdm6, ha0_6, ha2_6, hsp6⟩, _, hoff6⟩ :=
    step_pureSL hR5 hloc5 (by rw [hpc5]; decide) cSetup (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1185) ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .a0 = c2Sp + 128#32 ∧ ms.data.regs.get .a2 = 16#32 ∧
        ms.data.regs.get .sp = c2Sp) (by
      refine sl_addi (v := c2Sp + 128#32) (by rw [hsp5]; rfl) fun q1 hq1 => ?_
      refine sl_addi (v := 16#32) (by rget_simp; rfl) fun q2 hq2 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c2 rfl, hdm5.trans hdm4, by rw [hq2, hq1]; rget_simp,
        by rw [hq2]; rget_simp, by rw [hq2, hq1]; rget_simp; exact hsp5⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
  have hloc6 : BioLocalSramDom ks6.data.dmem := bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm6])
  obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hr7, hdm7, _, hoff7⟩ :=
    step_pureJal hR6 hloc6 hpc6 cJalPop (tgtOff := 2 * 1083) (by decide) (by decide)
  have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain hE14 hE5) hE6) hE7
  have h1179 : blockPcs 0#32 (2 * 1179) [(4,
    ⟨.ADDI .a0 .x0 (.int64 (-1436))⟩)] = [BitVec.ofNat 32 (2 * 1179)] := by
    simp only [blockPcs, BitVec.zero_add]
  have hPcs : (((((blockPcs 0#32 (2 * 1179) [(4, ⟨.ADDI .a0 .x0 (.int64 (-1436))⟩)] ++
      [BitVec.ofNat 32 (2 * 1181)]) ++ bcRunPcs bcXyzzAddProg) ++ [BitVec.ofNat 32 (2 * 1182)]) ++
      c2WaitEv1Pcs) ++
        blockPcs 0#32 (2 * 1183) [(2, ⟨.ADDI .a0 .sp (.int64 128)⟩), (2,
        ⟨.ADDI .a2 .x0 (.int64 16)⟩)]) ++
      [BitVec.ofNat 32 (2 * 1185)] = c2Wave5Pcs := by
    rw [h1179, show [BitVec.ofNat 32 (2 * 1179)] ++ [BitVec.ofNat 32 (2 * 1181)] =
      [BitVec.ofNat 32 (2 * 1179), BitVec.ofNat 32 (2 * 1181)] from rfl]
    have h1183 : blockPcs 0#32 (2 * 1183) [(2, ⟨.ADDI .a0 .sp (.int64 128)⟩), (2,
      ⟨.ADDI .a2 .x0 (.int64 16)⟩)] =
        [BitVec.ofNat 32 (2 * 1183), BitVec.ofNat 32 (2 * 1184)] := by
      simp only [blockPcs, BitVec.zero_add]
    have h1183' : [BitVec.ofNat 32 (2 * 1183), BitVec.ofNat 32 (2 * 1184)] ++
      [BitVec.ofNat 32 (2 * 1185)] =
        [BitVec.ofNat 32 (2 * 1183), BitVec.ofNat 32 (2 * 1184), BitVec.ofNat 32 (2 * 1185)] := rfl
    rw [h1183]; simp only [c2Wave5Pcs, List.append_assoc, h1183']
  have hAdd := evalBcMod_bcXyzzAdd (fun i => evalWords32 (s i) % p256)
  simp only [Nat.mod_mod] at hAdd
  have hoffAll : bioOffDmemPreserved 2 ks₀.data.dmem shared₀ sh7 := by
    have d3 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom3 a, hdm2, hdm1]
    have f2 : sh2.filter = shared₀.filter := by rw [hsh2fl, hsh1fl]
    have f3 : sh3.filter = shared₀.filter := by rw [hfl3, f2]
    have f4 : sh4.filter = shared₀.filter := by rw [hsh4fl, f3]
    have f5 : sh5.filter = shared₀.filter := by rw [hfl5, f4]
    exact bioOffDmemPreserved_trans'' (fun a => by rw [hdm6, d3 a]) (by rw [hsh6fl, f5])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm5, hdm4, d3 a]) f5
        (bioOffDmemPreserved_trans'' (fun a => by rw [hdm4, d3 a]) f4
          (bioOffDmemPreserved_trans'' d3 f3
            (bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdm1]) f2
              (bioOffDmemPreserved_trans''
                (by intro a; rw [hdm1]) hsh1fl hoff1 hoff2) hoff3) hoff4) hoff5) hoff6) hoff7
  exact ⟨c7, sh7, ks7, s', r0', r1', m0', m1', m2', u,
    fun clks hlen => by
      have h := coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs
      simpa only [hAgg4, List.cons_append, List.nil_append] using h,
    hR7, hpc7, hs'L, (hs'Mod 0).trans hAdd.1, (hs'Mod 1).trans hAdd.2.1,
    (hs'Mod 2).trans hAdd.2.2.1, (hs'Mod 3).trans hAdd.2.2.2,
    by rw [hr7]; rget_simp; exact hsp6, by rw [hr7]; rget_simp; exact ha0_6,
    by rw [hr7]; rget_simp; exact ha2_6, by rw [hr7]; rget_simp; decide,
    by rw [hdm7, hdm6, hRoBc]; exact (congrFun (by ac_rfl) _).mp hdm3,
    by rw [hsh7f, hsh6f, hf5, hsh4f]; exact hf3,
    fun f hf => by rw [hsh7f, hsh6f, hf5, hsh4f, hf3o f hf, hsh2f, hsh1f],
    by rw [hsh7e, hsh6e, hev5, hsh4e, hev3, hsh2e, hsh1e],
    by rw [hsh7fl, hsh6fl, hfl5, hsh4fl, hfl3, hsh2fl, hsh1fl],
    fun a => by rw [hdm7, hdm6, hdom3 a, hdm2, hdm1], hoffAll⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
