/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.MainPhase1
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SafeGcdBound
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrSafeGcdDivsteps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrSafeGcdFg
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrSafeGcdDe
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrFeFreeze
import Kraken.RISCV.Regs

/-!
# Phase-2 SafeGCD Setup & 20-Batch Loop (`0x81c..0x8ea`, 49,310 Steps)

Exact constant-time `XyzzExec` specifications for:
1. **`p2_setup_exec`** (`0x81c -> 0x890`, 329 steps): stashes `X_mont` (`st[0..7]`) into `FIFO2`,
   freezes `ZZ_mont` (`st[16..23]`) into `g` (`st[13..21]`), shifts `sp := sgSlotAddr 13`, and
   initializes `f = p256`, `d = 0`, `e = constE0SgPZz`, `m = -1`, `FIFO1 = [20]`.
2. **`p2_sg_loop_exec`** (`0x890 -> 0x8ea`, 48,981 steps): executes all 20 × 30 = 600 SafeGCD
   divsteps with active shrinking limb count `sgLimbs b`, reaching `0x8ea` with
   `d_20 ≡ mat600.v * constE0SgPZz (mod p256)` at `st[56..63]` and `x15 = st[34]` encoding the
   exact sign of `f_600 ∈ {-1, 1}` while preserving `FIFO2 = xMontWords` and `FIFO3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Phase-2 Instruction Specs, Static Checks & PC Traces (`0x81c..0x924`) -/

noncomputable def p2FrzPreSpecs : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x10 .x2 (.int64 28)⟩), (2, ⟨.ADDI .x10 .x10 (.int64 24)⟩)
  , (2, ⟨.ADDI .x11 .x2 (.int64 64)⟩) ]

noncomputable def p2InitFA : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x2 .x2 (.int64 28)⟩), (2, ⟨.ADDI .x2 .x2 (.int64 24)⟩)
  , (2, ⟨.SW .x0 ⟨.x2, .int64 32⟩⟩), (2, ⟨.ADDI .x10 .x2 (.int64 36)⟩)
  , (2, ⟨.ADDI .x15 .x0 (.int64 0)⟩), (2, ⟨.ADDI .x13 .x0 (.int64 (-1))⟩)
  , (2, ⟨.SW .x13 ⟨.x10, .int64 0⟩⟩), (2, ⟨.SW .x13 ⟨.x10, .int64 4⟩⟩)
  , (2, ⟨.SW .x13 ⟨.x10, .int64 8⟩⟩), (2, ⟨.SW .x15 ⟨.x10, .int64 12⟩⟩) ]

noncomputable def p2InitFB : List (Nat × Instr) :=
  [ (2, ⟨.SW .x15 ⟨.x10, .int64 16⟩⟩), (2, ⟨.SW .x15 ⟨.x10, .int64 20⟩⟩)
  , (2, ⟨.ADDI .x14 .x0 (.int64 1)⟩), (2, ⟨.SW .x14 ⟨.x10, .int64 24⟩⟩)
  , (2, ⟨.SW .x13 ⟨.x10, .int64 28⟩⟩), (2, ⟨.SW .x15 ⟨.x10, .int64 32⟩⟩)
  , (2, ⟨.ADDI .x10 .x2 (.int64 108)⟩), (2, ⟨.ADDI .x15 .x0 (.int64 0)⟩)
  , (2, ⟨.ADDI .x12 .x0 (.int64 8)⟩) ]

noncomputable def p2ZeroBody : List (Nat × Instr) :=
  [ (2, ⟨.SW .x15 ⟨.x10, .int64 0⟩⟩), (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩)
  , (2, ⟨.ADDI .x12 .x12 (.int64 (-1))⟩) ]

noncomputable def p2InitE0A : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x11 .x2 (.int64 140)⟩), (4, ⟨.ADDI .x13 .x0 (.int64 0x100)⟩)
  , (4, ⟨.SLLI .x14 .x13 2⟩), (2, ⟨.SW .x14 ⟨.x11, .int64 12⟩⟩)
  , (2, ⟨.SW .x13 ⟨.x11, .int64 16⟩⟩), (4, ⟨.SUB .x15 .x0 .x14⟩)
  , (2, ⟨.SW .x15 ⟨.x11, .int64 20⟩⟩), (4, ⟨.ADD .x15 .x13 .x14⟩)
  , (2, ⟨.SW .x15 ⟨.x11, .int64 4⟩⟩), (2, ⟨.SW .x15 ⟨.x11, .int64 24⟩⟩)
  , (4, ⟨.SUB .x15 .x0 .x15⟩) ]

noncomputable def p2InitE0B : List (Nat × Instr) :=
  [ (2, ⟨.SW .x15 ⟨.x11, .int64 8⟩⟩), (2, ⟨.SLLI .x13 .x13 1⟩)
  , (4, ⟨.ADDI .x14 .x13 (.int64 (-1))⟩), (2, ⟨.SW .x14 ⟨.x11, .int64 0⟩⟩)
  , (4, ⟨.SUB .x14 .x0 .x13⟩), (2, ⟨.ADDI .x14 .x14 (.int64 (-1))⟩)
  , (2, ⟨.SW .x14 ⟨.x11, .int64 28⟩⟩), (2, ⟨.ADDI .x13 .x0 (.int64 (-1))⟩)
  , (2, ⟨.SW .x13 ⟨.x2, .int64 0xcc⟩⟩), (2, ⟨.ADDI .x13 .x0 (.int64 20)⟩) ]

noncomputable def p2SgLoadSpecs : List (Nat × Instr) :=
  [ (2, ⟨.LW .x10 ⟨.x2, .int64 0xcc⟩⟩), (2, ⟨.LW .x11 ⟨.x2, .int64 0x24⟩⟩)
  , (2, ⟨.LW .x12 ⟨.x2, .int64 0⟩⟩) ]

noncomputable def p2SgClampSpecs : List (Nat × Instr) :=
  [ (4, ⟨.SRLI .x15 .x13 1⟩), (2, ⟨.ADDI .x15 .x15 (.int64 3)⟩)
  , (2, ⟨.ADDI .x14 .x0 (.int64 8)⟩) ]

noncomputable def p2CopyFPre : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x10 .x2 (.int64 0x24)⟩), (2, ⟨.ADDI .x11 .x2 (.int64 0x48)⟩) ]

noncomputable def p2CopyDPre : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x10 .x2 (.int64 0x6c)⟩), (2, ⟨.ADDI .x11 .x2 (.int64 0xac)⟩) ]

private theorem p2_setup_checks :
    checkHalfSpecs 0x81c [(2, ⟨.ADD .x10 .x0 .x2⟩)] = true ∧
    checkHalfSpecs 0x81e [(2, ⟨.JAL .x1 (.int64 (-1714))⟩)] = true ∧
    checkHalfSpecs 0x820 p2FrzPreSpecs = true ∧
    checkHalfSpecs 0x826 [(2, ⟨.JAL .x1 (.int64 (-342))⟩)] = true ∧
    checkHalfSpecs 0x828 p2InitFA = true ∧
    checkHalfSpecs 0x83c p2InitFB = true ∧
    checkHalfSpecs 0x84e p2ZeroBody = true ∧
    checkHalfSpecs 0x854 [(2, ⟨.BNE .x12 .x0 (.int64 (-6))⟩)] = true ∧
    checkHalfSpecs 0x856 p2InitE0A = true ∧
    checkHalfSpecs 0x876 p2InitE0B = true ∧
    checkBioIoOp 0x88e 2 (.ADD (fifoReg 1) .x0 .x13) = true := by decide +kernel

private theorem p2_loop_checks_1 :
    checkHalfSpecs 0x890 p2SgLoadSpecs = true ∧
    checkHalfSpecs 0x896 [(2, ⟨.JAL .x1 (.int64 258)⟩)] = true ∧
    checkHalfSpecs 0x898 [(2, ⟨.SW .x10 ⟨.x2, .int64 0xcc⟩⟩)] = true ∧
    checkBioIoOp 0x89a 2 (.ADD (fifoReg 1) .x0 .x5) = true ∧
    checkBioIoOp 0x89c 2 (.ADD (fifoReg 1) .x0 .x6) = true ∧
    checkBioIoOp 0x89e 2 (.ADD .x13 .x0 (fifoReg 1)) = true ∧
    checkHalfSpecs 0x8a0 [(2, ⟨.ADDI .x13 .x13 (.int64 (-1))⟩)] = true ∧
    checkBioIoOp 0x8a2 2 (.ADD (fifoReg 1) .x0 .x13) = true ∧
    checkHalfSpecs 0x8a4 p2SgClampSpecs = true ∧
    checkHalfSpecs 0x8ac [(4, ⟨.BLT .x15 .x14 (.int64 6)⟩)] = true ∧
    checkHalfSpecs 0x8b0 [(2, ⟨.ADDI .x15 .x0 (.int64 8)⟩)] = true ∧
    checkHalfSpecs 0x8b2 [(2, ⟨.ADD .x6 .x0 .x15⟩)] = true ∧
    checkBioIoOp 0x8b4 2 (.ADD (fifoReg 1) .x0 .x6) = true := by decide +kernel

private theorem p2_loop_checks_2 :
    checkHalfSpecs 0x8b6 [(2, ⟨.ADDI .x10 .x2 (.int64 0x48)⟩)] = true ∧
    checkHalfSpecs 0x8b8 [(2, ⟨.JAL .x1 (.int64 336)⟩)] = true ∧
    checkBioIoOp 0x8ba 2 (.ADD (fifoReg 1) .x0 .x15) = true ∧
    checkHalfSpecs 0x8bc [(2, ⟨.ADDI .x10 .x2 (.int64 0xac)⟩)] = true ∧
    checkHalfSpecs 0x8be [(2, ⟨.JAL .x1 (.int64 446)⟩)] = true ∧
    checkBioIoOp 0x8c0 2 (.ADD .x8 .x0 (fifoReg 1)) = true ∧
    checkBioIoOp 0x8c2 2 (.ADD .x9 .x0 (fifoReg 1)) = true ∧
    checkBioIoOp 0x8c4 2 (.ADD .x13 .x0 (fifoReg 1)) = true ∧
    checkBioIoOp 0x8c6 2 (.ADD .x6 .x0 (fifoReg 1)) = true ∧
    checkBioIoOp 0x8c8 2 (.ADD .x15 .x0 (fifoReg 1)) = true ∧
    checkHalfSpecs 0x8ca [(2, ⟨.BEQ .x13 .x0 (.int64 32)⟩)] = true := by decide +kernel

private theorem p2_loop_checks_3 :
    checkBioIoOp 0x8cc 2 (.ADD (fifoReg 1) .x0 .x6) = true ∧
    checkBioIoOp 0x8ce 2 (.ADD (fifoReg 1) .x0 .x13) = true ∧
    checkHalfSpecs 0x8d0 [(2, ⟨.ADD .x10 .x0 .x2⟩)] = true ∧
    checkHalfSpecs 0x8d2 [(2, ⟨.JAL .x1 (.int64 310)⟩)] = true ∧
    checkHalfSpecs 0x8d4 [(2, ⟨.ADDI .x10 .x2 (.int64 0x8c)⟩)] = true ∧
    checkHalfSpecs 0x8d6 [(2, ⟨.JAL .x1 (.int64 422)⟩)] = true ∧
    checkHalfSpecs 0x8d8 p2CopyFPre = true ∧
    checkBioIoOp 0x8dc 2 (.ADD .x12 .x0 (fifoReg 1)) = true ∧
    checkHalfSpecs 0x8de [(2, ⟨.ADDI .x12 .x12 (.int64 1)⟩)] = true ∧
    checkHalfSpecs 0x8e0 [(2, ⟨.JAL .x1 (.int64 (-1922))⟩)] = true ∧
    checkHalfSpecs 0x8e2 p2CopyDPre = true ∧
    checkHalfSpecs 0x8e6 [(2, ⟨.JAL .x1 (.int64 (-1930))⟩)] = true ∧
    checkHalfSpecs 0x8e8 [(2, ⟨.JAL .x0 (.int64 (-88))⟩)] = true := by decide +kernel

private theorem p2_pcs_pure_setup :
    checkPcsValidPureFast ([0x81c, 0x81e, 0x820, 0x822, 0x824, 0x826] ++
      blockPcs 0x828 p2InitFA ++ blockPcs 0x83c p2InitFB ++
      blockPcs 0x84e p2ZeroBody ++ [0x854] ++
      blockPcs 0x856 p2InitE0A ++ blockPcs 0x876 p2InitE0B) = true := by decide +kernel

private theorem p2_pcs_pure_loop :
    checkPcsValidPureFast ([0x890, 0x892, 0x894, 0x896, 0x898, 0x8a0, 0x8a4, 0x8a8, 0x8aa,
      0x8ac, 0x8b0, 0x8b2, 0x8b6, 0x8b8, 0x8bc, 0x8be, 0x8ca, 0x8d0, 0x8d2, 0x8d4, 0x8d6,
      0x8d8, 0x8da, 0x8de, 0x8e0, 0x8e2, 0x8e4, 0x8e6, 0x8e8]) = true := by decide +kernel

noncomputable def p2SetupPcs : List (BitVec 32) :=
  [0x81c#32, 0x81e#32] ++ push8X18Pcs ++
  [0x820#32, 0x822#32, 0x824#32, 0x826#32] ++ feFreezePcs ++
  (blockPcs 0x828 p2InitFA).map (BitVec.ofNat 32) ++
  (blockPcs 0x83c p2InitFB).map (BitVec.ofNat 32) ++
  repeatPcs 8 ((blockPcs 0x84e p2ZeroBody).map (BitVec.ofNat 32) ++ [0x854#32]) ++
  (blockPcs 0x856 p2InitE0A).map (BitVec.ofNat 32) ++
  (blockPcs 0x876 p2InitE0B).map (BitVec.ofNat 32) ++ [0x88e#32]

theorem p2SetupPcs_length : p2SetupPcs.length = 329 := by
  simp only [p2SetupPcs, List.length_append, List.length_cons, List.length_nil,
    push8X18Pcs_length, feFreezePcs_length, List.length_map, blockPcs_length, repeatPcs_length,
    p2InitFA, p2InitFB, p2ZeroBody, p2InitE0A, p2InitE0B]

noncomputable def sgBatchPrefixPcs (b : Nat) : List (BitVec 32) :=
  [0x890#32, 0x892#32, 0x894#32, 0x896#32] ++ divstepsNPcs ++
  [0x898#32, 0x89a#32, 0x89c#32, 0x89e#32, 0x8a0#32, 0x8a2#32,
   0x8a4#32, 0x8a8#32, 0x8aa#32, 0x8ac#32] ++
  (if b < 10 then [0x8b0#32] else []) ++
  [0x8b2#32, 0x8b4#32, 0x8b6#32, 0x8b8#32] ++ sgUpdateFgPcs (sgLimbs b) ++
  [0x8ba#32, 0x8bc#32, 0x8be#32] ++ sgUpdateDePPcs ++
  [0x8c0#32, 0x8c2#32, 0x8c4#32, 0x8c6#32, 0x8c8#32, 0x8ca#32]

noncomputable def sgBatchSuffixPcs (b : Nat) : List (BitVec 32) :=
  [0x8cc#32, 0x8ce#32, 0x8d0#32, 0x8d2#32] ++ sgUpdateFgPcs (sgLimbs b) ++
  [0x8d4#32, 0x8d6#32] ++ sgUpdateDePPcs ++
  [0x8d8#32, 0x8da#32, 0x8dc#32, 0x8de#32, 0x8e0#32] ++ copyWPcs (sgLimbs b + 1) ++
  [0x8e2#32, 0x8e4#32, 0x8e6#32] ++ copyW8Pcs ++ [0x8e8#32]

noncomputable def sgBatchPcs (b : Nat) : List (BitVec 32) :=
  if b < 19 then sgBatchPrefixPcs b ++ sgBatchSuffixPcs b else sgBatchPrefixPcs b

noncomputable def sgLoopFromPcs (b : Nat) : Nat → List (BitVec 32)
  | 0 => []
  | rem + 1 => sgBatchPcs b ++ sgLoopFromPcs (b + 1) rem

noncomputable def p2SgLoopPcs : List (BitVec 32) := sgLoopFromPcs 0 20

theorem sgLimbs_pos (b : Nat) : 1 ≤ sgLimbs b := by
  unfold sgLimbs; repeat (split <;> try omega)

theorem sgLimbs_le8 (b : Nat) : sgLimbs b ≤ 8 := by
  unfold sgLimbs; repeat (split <;> try omega)

private theorem int_two_pow_pos : ∀ n : Nat, (0 : Int) < (2 : Int) ^ n
  | 0 => by decide
  | n + 1 => by rw [Int.pow_succ]; have := int_two_pow_pos n; omega

private theorem int_two_pow_nn (n : Nat) : (0 : Int) ≤ (2 : Int) ^ n :=
  Int.le_of_lt (int_two_pow_pos n)

private theorem int_one_le_two_pow : ∀ k : Nat, (1 : Int) ≤ (2 : Int) ^ k
  | 0 => by decide
  | k + 1 => by rw [Int.pow_succ]; have := int_one_le_two_pow k; omega

private theorem int_pow2_mono {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ (2 : Int) ^ b := by
  have h2 := Int.mul_le_mul_of_nonneg_left (int_one_le_two_pow (b - a)) (int_two_pow_nn a)
  rwa [Int.mul_one, ← Int.pow_add, Nat.add_sub_of_le h] at h2

theorem sgBatchPrefixPcs_length (b : Nat) :
    (sgBatchPrefixPcs b).length = 1397 + 30 * sgLimbs b + (if b < 10 then 1 else 0) := by
  have h1 := sgUpdateFgPcs_length (sgLimbs b) (sgLimbs_pos b)
  simp only [sgBatchPrefixPcs, List.length_append, List.length_cons, List.length_nil,
    divstepsNPcs_length, h1, sgUpdateDePPcs_length]
  split <;> simp <;> omega

theorem sgBatchSuffixPcs_length (b : Nat) :
    (sgBatchSuffixPcs b).length = 661 + 36 * sgLimbs b := by
  have h1 := sgUpdateFgPcs_length (sgLimbs b) (sgLimbs_pos b)
  simp only [sgBatchSuffixPcs, List.length_append, List.length_cons, List.length_nil,
    h1, sgUpdateDePPcs_length, copyWPcs_length, copyW8Pcs_length]
  omega

theorem sgBatchPcs_length (b : Nat) :
    (sgBatchPcs b).length =
      if b < 19 then 2058 + 66 * sgLimbs b + (if b < 10 then 1 else 0)
      else 1397 + 30 * sgLimbs b + (if b < 10 then 1 else 0) := by
  unfold sgBatchPcs
  split
  · rw [List.length_append, sgBatchPrefixPcs_length, sgBatchSuffixPcs_length]; omega
  · exact sgBatchPrefixPcs_length b

theorem p2SgLoopPcs_length : p2SgLoopPcs.length = 48981 := by
  simp only [p2SgLoopPcs, sgLoopFromPcs, List.length_append, List.length_nil, sgBatchPcs_length]
  decide

/-! ## 2. Signed-Stack Arithmetic Helpers -/

/-- Truncation lemma: if `evalSignedStack st base N = x` and `x` fits in `n + 1` signed 32-bit
limbs (`n ≤ N`), then `evalSignedStack st base n = x`! -/
theorem evalSignedStack_trunc {st : Fin 65 → BitVec 32} {base n N : Nat}
    (hle : n ≤ N) (hN : base + N < 65) {x : Int}
    (hbig : evalSignedStack st base N hN = x)
    (hlo : -((2 : Int) ^ (32 * (n + 1) - 1)) ≤ x)
    (hhi : x < (2 : Int) ^ (32 * (n + 1) - 1)) :
    evalSignedStack st base n (by omega) = x := by
  by_cases heq : n = N
  · subst heq; exact hbig
  · have hlt : n < N := by omega
    have hslice : stackSlice st base N (by omega) =
        stackSlice st base n (by omega) ++
        (st ⟨base + n, by omega⟩ :: stackSlice st (base + n + 1) (N - n - 1) (by omega)) := by
      apply List.ext_getElem (by simp [stackSlice_length]; omega)
      intro i hi _
      rw [stackSlice_length] at hi
      rw [stackSlice_getElem _ _ _ _ hi]
      by_cases h1 : i < n
      · rw [List.getElem_append_left (by rw [stackSlice_length]; exact h1),
          stackSlice_getElem _ _ _ _ h1]
      · rw [List.getElem_append_right (by rw [stackSlice_length]; omega)]
        by_cases h2 : i = n
        · subst h2; simp [stackSlice_length]
        · have hidx : i - (stackSlice st base n (by omega)).length = (i - n - 1) + 1 := by
            rw [stackSlice_length]; omega
          simp only [hidx, List.getElem_cons_succ]
          rw [stackSlice_getElem _ _ _ _ (by omega)]
          exact congrArg st (Fin.ext (by dsimp only; omega))
    have hmodEq : (2 ^ (32 * (n + 1)) : Int) ∣ (x - evalSignedStack st base n (by omega)) := by
      have hW := congrArg evalWords32 hslice
      rw [evalWords32_append, evalWords32_cons, stackSlice_length] at hW
      have htopInt : ((st ⟨base + n, by omega⟩).toNat : Int) = (st ⟨base + n, by omega⟩).toInt +
          if (st ⟨base + n, by omega⟩).toInt < 0 then (2 ^ 32 : Int) else 0 := by
        have h1 := (st ⟨base + n, by omega⟩).toInt_eq_toNat_cond
        split at h1 <;> omega
      rw [← hbig]; unfold evalSignedStack
      rw [hW]
      have hpow1 : (2 : Int) ^ (32 * (n + 1)) = (2 : Int) ^ (32 * n) * (2 : Int) ^ 32 := by
        rw [← Int.pow_add, show 32 * n + 32 = 32 * (n + 1) by omega]
      have hpow2 : (2 : Int) ^ (32 * N) = (2 : Int) ^ (32 * (n +
        1)) * (2 : Int) ^ (32 * (N - n - 1)) := by
        rw [← Int.pow_add, show 32 * (n + 1) + 32 * (N - n - 1) = 32 * N by omega]
      refine ⟨(evalWords32 (stackSlice st (base + n + 1) (N - n - 1) (by omega)) : Int) +
          (2 : Int) ^ (32 * (N - n - 1)) * (st ⟨base + N, hN⟩).toInt +
          (if (st ⟨base + n, by omega⟩).toInt < 0 then 1 else 0), ?_⟩
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      change _ = _
      have h2cast : ((2 : Nat) : Int) = 2 := rfl
      rw [h2cast, htopInt, hpow2, hpow1]
      split <;> grind
    have hsmLo : -((2 : Int) ^ (32 * (n + 1) - 1)) ≤ evalSignedStack st base n (by omega) := by
      unfold evalSignedStack
      have h1 : 0 ≤ (evalWords32 (stackSlice st base n (by omega)) : Int) := Int.natCast_nonneg _
      have h2 := (st ⟨base + n, by omega⟩).le_toInt
      have hpow : (2 : Int) ^ (32 * (n + 1) - 1) = (2 : Int) ^ (32 * n) * (2 : Int) ^ 31 := by
        rw [← Int.pow_add, show 32 * n + 31 = 32 * (n + 1) - 1 by omega]
      rw [hpow]
      have h2' : -((2 : Int) ^ 31) ≤ (st ⟨base + n, by omega⟩).toInt := by simpa using h2
      have hmul := Int.mul_le_mul_of_nonneg_left h2' (int_two_pow_nn (32 * n))
      grind
    have hsmHi : evalSignedStack st base n (by omega) < (2 : Int) ^ (32 * (n + 1) - 1) := by
      unfold evalSignedStack
      have h1 : evalWords32 (stackSlice st base n (by omega)) < 2 ^ (32 * n) := by
        have := evalWords32_lt_pow (stackSlice st base n (by omega))
        rwa [stackSlice_length] at this
      have h1I : (evalWords32 (stackSlice st base n (by omega)) : Int) < (2 : Int) ^ (32 * n) := by
        exact_mod_cast h1
      have h2 := (st ⟨base + n, by omega⟩).toInt_lt
      have h2' : (st ⟨base + n, by omega⟩).toInt ≤ (2 : Int) ^ 31 - 1 := by
        have : (st ⟨base + n, by omega⟩).toInt < (2 : Int) ^ 31 := by simpa using h2
        omega
      have hpow : (2 : Int) ^ (32 * (n + 1) - 1) = (2 : Int) ^ (32 * n) * (2 : Int) ^ 31 := by
        rw [← Int.pow_add, show 32 * n + 31 = 32 * (n + 1) - 1 by omega]
      rw [hpow]
      have hmul := Int.mul_le_mul_of_nonneg_left h2' (int_two_pow_nn (32 * n))
      grind
    rcases hmodEq with ⟨q, hq⟩
    have h2eq : (2 : Int) ^ (32 * (n + 1)) = 2 * (2 : Int) ^ (32 * (n + 1) - 1) := by
      conv => lhs; rw [show 32 * (n + 1) = (32 * (n + 1) - 1) + 1 by omega, Int.pow_succ,
        Int.mul_comm]
    have hpos : (0 : Int) < (2 : Int) ^ (32 * (n + 1) - 1) := int_two_pow_pos _
    have hq0 : q = 0 := by
      by_cases hqz : q = 0
      · exact hqz
      · rcases (by omega : q ≤ -1 ∨ 1 ≤ q) with hneg | hposq
        · have := Int.mul_le_mul_of_nonneg_left hneg (int_two_pow_nn (32 * (n + 1)))
          rw [h2eq] at this hq; omega
        · have := Int.mul_le_mul_of_nonneg_left hposq (int_two_pow_nn (32 * (n + 1)))
          rw [h2eq] at this hq; omega
    rw [hq0, Int.mul_zero] at hq; omega

/-- Lowest limb of `evalSignedStack` matches `evalSignedStack` modulo `2^30`. -/
theorem evalSignedStack_limb0_mod {st : Fin 65 → BitVec 32} {base n : Nat}
    (hn : 1 ≤ n) (h : base + n < 65) :
    ((st ⟨base, by omega⟩).toNat : Int) % (2 ^ 30 : Int) =
      evalSignedStack st base n h % (2 ^ 30 : Int) := by
  have hcons : stackSlice st base n (by omega) =
      st ⟨base, by omega⟩ :: stackSlice st (base + 1) (n - 1) (by omega) := by
    apply List.ext_getElem (by simp [stackSlice_length]; omega)
    intro i hi _
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [stackSlice_getElem _ _ _ _ (by omega)]
      exact congrArg st (Fin.ext (by dsimp only; omega))
    | succ k =>
      simp only [List.getElem_cons_succ]
      rw [stackSlice_getElem _ _ _ _ (by simp [stackSlice_length] at hi; omega),
        stackSlice_getElem _ _ _ _ (by simp [stackSlice_length] at hi; omega)]
      exact congrArg st (Fin.ext (by dsimp only; omega))
  unfold evalSignedStack
  rw [hcons, evalWords32_cons]
  have hpow32 : (2 : Int) ^ 32 = (2 : Int) ^ 30 * 4 := by decide
  have hpowN : (2 : Int) ^ (32 * n) = (2 : Int) ^ 30 * (4 * (2 : Int) ^ (32 * (n - 1))) := by
    rw [show 32 * n = 32 + 32 * (n - 1) by omega, Int.pow_add, hpow32, Int.mul_assoc]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  have h2cast : ((2 : Nat) : Int) = 2 := rfl
  rw [h2cast, hpow32, hpowN]
  have hrew : (st ⟨base, by omega⟩).toNat + (2 : Int) ^ 30 * 4 *
        (evalWords32 (stackSlice st (base + 1) (n - 1) (by omega)) : Int) +
      (2 : Int) ^ 30 * (4 * (2 : Int) ^ (32 * (n - 1))) * (st ⟨base + n, h⟩).toInt =
      (st ⟨base, by omega⟩).toNat +
        (2 : Int) ^ 30 * (4 * (evalWords32 (stackSlice st (base + 1) (n - 1) (by omega)) : Int) +
          4 * (2 : Int) ^ (32 * (n - 1)) * (st ⟨base + n, h⟩).toInt) := by grind
  rw [hrew, Int.add_mul_emod_self_left]

/-- Top signed limb of `evalSignedStack st base 3` when the value is `±1`:
`0#32` when `f = 1`, `0xffffffff#32` when `f = -1`,
  so `st[base+3] >>> 31 = if f < 0 then 1 else 0`! -/
theorem evalSignedStack_unit_top_shr31 {st : Fin 65 → BitVec 32} {base : Nat}
    (h : base + 3 < 65) {f : Int} (hf : f = 1 ∨ f = -1)
    (hev : evalSignedStack st base 3 h = f) :
    (st ⟨base + 3, h⟩) >>> 31 = if decide (f < 0) then 1#32 else 0#32 := by
  unfold evalSignedStack at hev
  have hlo0 : 0 ≤ (evalWords32 (stackSlice st base 3 (by omega)) : Int) := Int.natCast_nonneg _
  have hloLt : evalWords32 (stackSlice st base 3 (by omega)) < 2 ^ 96 := by
    have := evalWords32_lt_pow (stackSlice st base 3 (by omega))
    rwa [stackSlice_length] at this
  have hloLtI : (evalWords32 (stackSlice st base 3 (by omega)) : Int) < (2 : Int) ^ 96 := by
    exact_mod_cast hloLt
  rcases hf with rfl | rfl
  · have htop : (st ⟨base + 3, h⟩).toInt = (0#32 : BitVec 32).toInt := by
      have h0 : (0#32 : BitVec 32).toInt = 0 := by decide
      omega
    rw [BitVec.eq_of_toInt_eq htop]; decide
  · have htop : (st ⟨base + 3, h⟩).toInt = (-1#32 : BitVec 32).toInt := by
      have hm1 : (-1#32 : BitVec 32).toInt = -1 := by decide
      omega
    rw [BitVec.eq_of_toInt_eq htop]; decide

private theorem constE0SgPZz_words_eq :
    evalWords32 [0x000001ff#32, 0x00000500#32, 0xfffffb00#32, 0x00000400#32,
                 0x00000100#32, 0xfffffc00#32, 0x00000500#32, 0xfffffdff#32] =
      constE0SgPZz := by decide

private theorem p256_words_eq :
    evalWords32 [-1#32, -1#32, -1#32, 0#32, 0#32, 0#32, 1#32, -1#32] = p256 := by decide

private theorem zero8_words_eq :
    evalWords32 [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] = 0 := by decide

/-! ## 3. Phase-2 Setup (`p2_setup_exec`, `0x81c -> 0x890`, 329 Steps) -/

private theorem p2_zero8_loop_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    (h10 : regs.get .x10 = sgSlotAddr (48 - n))
    (h12 : regs.get .x12 = BitVec.ofNat 32 n)
    (h15 : regs.get .x15 = 0#32) :
    ∃ regs₁ L,
      (∀ r : Reg, r = .x2 → regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = repeatPcs n ((blockPcs 0x84e p2ZeroBody).map (BitVec.ofNat 32) ++
        [0x854#32]) ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x84e⟩
        ⟨⟨regs₁, mkXyzzKgMem (stackWriteSlice st (48 - n) (List.replicate n 0#32)), {}⟩,
         Int64.ofNat 0x856⟩ L := by
  have hc := p2_setup_checks; have hp := p2_pcs_pure_setup
  induction n generalizing regs st with
  | zero => omega
  | succ k ih =>
    have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1i : (-1 : Int64).toBitVec.setWidth 32 = -1#32 := by decide
    have hsub : BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k :=
      bv32_sub1_nat k
    have hbd := sgSlotAddr_bounds (i := 48 - (k + 1)) (by omega)
    have hadd4 : sgSlotAddr (48 - (k + 1)) + 4#32 = sgSlotAddr (48 - k) := by
      unfold sgSlotAddr; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    let st1 := stackSet st ⟨48 - (k + 1), by omega⟩ 0#32
    have hst1 : ∀ h, stackSet st ⟨((sgSlotAddr (48 - (k + 1))).toNat - 0x0efc) / 4, h⟩ 0#32 = st1 :=
      fun h => by dsimp only [st1]; rw [sgSlotAddr_fin (by omega) h]
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hxB : execPureBlock regs st 0x84e p2ZeroBody =
        some ((regs.set .x10 (sgSlotAddr (48 - k))).set .x12 (BitVec.ofNat 32 k), st1,
          [.fetch 0x84e#32 2, .store (sgSlotAddr (48 - (k + 1))) .W32,
           .fetch 0x850#32 2, .fetch 0x852#32 2]) := by
      simp only [p2ZeroBody, execPureBlock, execPureOp, RegFile.get_set_of_ne, h10, h12, h15,
        h0i, BitVec.add_zero, hbd.1, hbd.2.1, hbd.2.2, and_self, ↓reduceDIte, hst1, h4i, hadd4,
        hsub, ne_eq, reduceCtorEq, not_false_eq_true, List.append_nil, List.cons_append,
        List.nil_append]
    have hctB := ctReach_cast
      (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.2.2.2.2.1 hxB)
      rfl (by rw [show 0x84e + instrsBytes p2ZeroBody = 0x854 by decide]) rfl
    have hlkB := execPureBlock_leak_spec (by decide) (pure_sublist hp (by decide)) hxB
    let r1 := (regs.set .x10 (sgSlotAddr (48 - k))).set .x12 (BitVec.ofNat 32 k)
    have hfd := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.2.2.2.2.2.1).1
    have hbrP : ∀ b, checkLeakValidPure [.fetch 0x854#32 2, .branch b] = true := fun b =>
      checkLeakValidPure_of_fetch_mem (pure_sublist (xs := [0x854]) hp (by decide)) (by
        intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> first | decide | trivial)
    cases k with
    | zero =>
      have hneF : (r1.get .x12 != r1.get .x0) = false := by
        dsimp only [r1]; rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide
      have hctBr := ctReach_cast
        (ct_step_branch (d := ⟨r1, mkXyzzKgMem st1, {}⟩) (tgt := 0x84e) (taken := false)
          (by decide) (by decide) (by decide) hfd
          (Or.inr (Or.inl ⟨.x12, .x0, -6, rfl, hneF, by decide⟩))) rfl rfl rfl
      have hstEq : st1 = stackWriteSlice st (48 - 1) (List.replicate 1 0#32) := by
        funext i; dsimp only [st1]; unfold stackSet stackWriteSlice
        by_cases hi : i = ⟨47, by decide⟩
        · subst hi; simp
        · have hne : ¬ (47 ≤ i.val ∧ i.val < 47 + (List.replicate 1 (0#32 : BitVec 32)).length) :=
          by
            simp only [List.length_replicate]; intro hc'; exact hi (Fin.ext (by dsimp; omega))
          rw [ite_eq_right hi, dite_eq_right hne]
      refine ⟨r1, _ ++ [.fetch 0x854#32 2, .branch false],
        fun r hr => by subst hr; dsimp only [r1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide)],
        by rw [checkLeakValidPure_append, hlkB.1, hbrP false]; rfl,
        by simp [fetchPcsOfLeak, repeatPcs, blockPcs, p2ZeroBody],
        hstEq ▸ ctReach_cast (hctB.trans hctBr) rfl rfl rfl⟩
    | succ k' =>
      have hneT : (r1.get .x12 != r1.get .x0) = true := by
        dsimp only [r1]
        rw [RegFile.get_set_same _ (by decide), RegFile.get_x0, bne_iff_ne]
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k' + 1 < 2 ^ 32)] at this
        omega
      have hctBr := ctReach_cast
        (ct_step_branch (d := ⟨r1, mkXyzzKgMem st1, {}⟩) (tgt := 0x84e) (taken := true)
          (by decide) (by decide) (by decide) hfd
          (Or.inr (Or.inl ⟨.x12, .x0, -6, rfl, hneT, by decide⟩))) rfl rfl rfl
      obtain ⟨r2, L2, hp2, hL2p, hL2pcs, hct2⟩ :=
        ih (regs := r1) (st := st1) (by omega) (by omega)
          (by dsimp only [r1]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide)])
          (by dsimp only [r1]; rw [RegFile.get_set_same _ (by decide)])
          (by dsimp only [r1]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), h15])
      have hstEq : stackWriteSlice st1 (48 - (k' + 1)) (List.replicate (k' + 1) 0#32) =
          stackWriteSlice st (48 - (k' + 2)) (List.replicate (k' + 2) 0#32) := by
        funext i; dsimp only [st1]; unfold stackWriteSlice stackSet
        by_cases h1 : 48 - (k' + 1) ≤ i.val ∧
            i.val < 48 - (k' + 1) + (List.replicate (k' + 1) (0#32 : BitVec 32)).length
        · have h2 : 48 - (k' + 2) ≤ i.val ∧
              i.val < 48 - (k' + 2) + (List.replicate (k' + 2) (0#32 : BitVec 32)).length := by
            simp only [List.length_replicate] at h1 ⊢; omega
          rw [dite_eq_left h1, dite_eq_left h2, List.getElem_replicate, List.getElem_replicate]
        · by_cases h0 : i = ⟨48 - (k' + 2), by omega⟩
          · subst h0
            have h2 : 48 - (k' + 2) ≤ 48 - (k' + 2) ∧
                48 - (k' + 2) < 48 - (k' + 2) + (List.replicate (k' +
                  2) (0#32 : BitVec 32)).length := by
              simp only [List.length_replicate]; omega
            rw [dite_eq_right h1, ite_eq_left rfl, dite_eq_left h2, List.getElem_replicate]
          · have h2 : ¬ (48 - (k' + 2) ≤ i.val ∧
                i.val < 48 - (k' + 2) + (List.replicate (k' + 2) (0#32 : BitVec 32)).length) := by
              simp only [List.length_replicate] at h1 ⊢
              intro hc'; exact h0 (Fin.ext (by dsimp; omega))
            rw [dite_eq_right h1, ite_eq_right h0, dite_eq_right h2]
      rw [hstEq] at hct2
      refine ⟨r2, (_ ++ [.fetch 0x854#32 2, .branch true]) ++ L2,
        fun r hr => by
          rw [hp2 r hr]; subst hr; dsimp only [r1]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)],
        by rw [checkLeakValidPure_append, checkLeakValidPure_append, hlkB.1, hbrP true, hL2p]; rfl,
        by
          rw [fetchPcsOfLeak_append, fetchPcsOfLeak_append, hL2pcs]
          simp [fetchPcsOfLeak, repeatPcs, blockPcs, p2ZeroBody],
        (hctB.trans hctBr).trans hct2⟩

/-- Phase-2 Setup (`0x81c -> 0x890`, 329 steps). -/
theorem p2_setup_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {ZZ : Nat}
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x81c)
    (hsp : regs.get .x2 = 0x0efc#32)
    (hZZ : slotMod st 16 (by decide) = toMont ZZ)
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries = [])
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    ∃ c₁ sh₁ regs₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 329 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops p2SetupPcs) ∧
      XyzzRel c₁ sh₁ regs₁ st₁ 0x890 ∧
      regs₁.get .x2 = sgSlotAddr 13 ∧
      evalSignedStack st₁ 13 8 (by decide) = (toMont ZZ : Int) ∧
      evalSignedStack st₁ 22 8 (by decide) = (p256 : Int) ∧
      evalWords32 (stackSlice st₁ 40 8 (by decide)) = 0 ∧
      evalWords32 (stackSlice st₁ 48 8 (by decide)) = constE0SgPZz ∧
      st₁ ⟨64, by decide⟩ = BitVec.ofInt 32 (-1) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 1).entries = [BitVec.ofNat 32 20] ∧
      (sh₁.fifos.get 2).entries = stackSlice st 0 8 (by decide) ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 := by
  have hc := p2_setup_checks; have hp := p2_pcs_pure_setup
  -- `0x81c..0x81e`: `mv a0, sp; jal push8_x18` + `push8_x18`
  obtain ⟨cA, shA, eA, relA, fA⟩ := xyzz_setup_and_jal (pc0 := 0x81c) (pcJal := 0x81e)
    (tgt := 0x16c) (imm := -1714) (r1 := regs.set .x10 0x0efc#32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hc.1 (pure_sublist hp (by decide)) hc.2.1 (pure_sublist hp (by decide)) (by decide) hrel₀
    [.fetch 0x81c#32 2]
    (by simp [execPureBlock, execPureOp, RegFile.get_x0, hsp])
  obtain ⟨cB, shB, rB, _, eB, relB, hpB, hf2B, hoB⟩ :=
    push8X18_exec (src := 0) (raPc := 0x820) (by decide) (by decide) (by decide) relA
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]; decide)
      (by simp [RegFile.get_set_same]) (by rw [fA, hf2])
  have hBsp : rB.get .x2 = 0x0efc#32 := by
    rw [hpB .x2 (by simp), RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hsp]
  -- `0x820..0x826`: `addi a0,sp,28; addi a0,a0,24; addi a1,sp,64; jal fe_freeze`
  have hx20 : execPureBlock rB st 0x820 p2FrzPreSpecs =
      some (((rB.set .x10 (0x0efc#32 + 28#32)).set .x10 (0x0efc#32 + BitVec.ofNat 32 (4 * 13))).set
        .x11 (0x0efc#32 + BitVec.ofNat 32 (4 * 16)), st,
        [.fetch 0x820#32 2, .fetch 0x822#32 2, .fetch 0x824#32 2]) := by
    simp only [p2FrzPreSpecs, execPureBlock, execPureOp, RegFile.get_set_same,
      RegFile.get_set_of_ne,
      hBsp, ne_eq, reduceCtorEq, not_false_eq_true, List.append_nil, List.cons_append,
      List.nil_append]
    rfl
  obtain ⟨cC, shC, eC, relC, fC⟩ := xyzz_setup_and_jal (pc0 := 0x820) (pcJal := 0x826)
    (tgt := 0x6d0) (imm := -342) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc.2.2.1 (pure_sublist hp (by decide)) hc.2.2.2.1
    (pure_sublist hp (by decide)) (by decide) relB _ hx20
  obtain ⟨cD, shD, rD, zzWs, _, hzzLen, hzzEv, eD, relD, hpD, hf0D, hoD⟩ :=
    feFreeze_exec (dst := 13) (src := 16) (raPc := 0x828) (by decide) (by decide) (by decide)
      (by decide) (by decide) relC
      (by simp [RegFile.get_set_of_ne, RegFile.get_set_same])
      (by simp [RegFile.get_set_of_ne, RegFile.get_set_same])
      (by simp [RegFile.get_set_same])
      (by rw [fC, hoB 0 (by decide), fA, hf0])
  let stD := stackWriteSlice st 13 zzWs
  have hDsp : rD.get .x2 = 0x0efc#32 := by
    rw [hpD .x2 (by simp)]; simp [RegFile.get_set_of_ne, hBsp]
  -- `0x828..0x84e`: `p2InitFA` + `p2InitFB` (pure blocks writing `g[8]=0`, `f=p256`, setup zero
  -- loop)
  have hrunFA : ∃ rE stE LE, execPureBlock rD stD 0x828 p2InitFA = some (rE, stE, LE) ∧
      rE.get .x2 = sgSlotAddr 13 ∧ rE.get .x10 = sgSlotAddr 22 ∧
      rE.get .x13 = -1#32 ∧ rE.get .x15 = 0#32 ∧
      stE = stackSet (stackSet (stackSet (stackSet (stackSet stD ⟨21, by decide⟩ 0#32)
        ⟨22, by decide⟩ (-1#32)) ⟨23, by decide⟩ (-1#32)) ⟨24, by decide⟩ (-1#32))
        ⟨25, by decide⟩ 0#32 := by
    have hsp13 : (0x0efc#32 + (28 : Int64).toBitVec.setWidth 32) +
        (24 : Int64).toBitVec.setWidth 32 = sgSlotAddr 13 := by decide
    have ha22 : sgSlotAddr 13 + (36 : Int64).toBitVec.setWidth 32 = sgSlotAddr 22 := by decide
    have ha21 : sgSlotAddr 13 + (32 : Int64).toBitVec.setWidth 32 = sgSlotAddr 21 := by decide
    have ha22_4 : sgSlotAddr 22 + (4 : Int64).toBitVec.setWidth 32 = sgSlotAddr 23 := by decide
    have ha22_8 : sgSlotAddr 22 + (8 : Int64).toBitVec.setWidth 32 = sgSlotAddr 24 := by decide
    have ha22_12 : sgSlotAddr 22 + (12 : Int64).toBitVec.setWidth 32 = sgSlotAddr 25 := by decide
    have hb21 := sgSlotAddr_bounds (i := 21) (by decide)
    have hb22 := sgSlotAddr_bounds (i := 22) (by decide)
    have hb23 := sgSlotAddr_bounds (i := 23) (by decide)
    have hb24 := sgSlotAddr_bounds (i := 24) (by decide)
    have hb25 := sgSlotAddr_bounds (i := 25) (by decide)
    have hf21 : ∀ h, (⟨((sgSlotAddr 21).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨21, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have hf22 : ∀ h, (⟨((sgSlotAddr 22).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨22, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have hf23 : ∀ h, (⟨((sgSlotAddr 23).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨23, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have hf24 : ∀ h, (⟨((sgSlotAddr 24).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨24, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have hf25 : ∀ h, (⟨((sgSlotAddr 25).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨25, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have h0b : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hm1b : (-1 : Int64).toBitVec.setWidth 32 = -1#32 := by decide
    simp only [p2InitFA, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      RegFile.get_x0, BitVec.zero_add, BitVec.add_zero, hDsp, hsp13, ha21, ha22, ha22_4,
      ha22_8, ha22_12, hb21.1, hb21.2.1, hb21.2.2, hb22.1, hb22.2.1, hb22.2.2,
      hb23.1, hb23.2.1, hb23.2.2, hb24.1, hb24.2.1, hb24.2.2,
      hb25.1, hb25.2.1, hb25.2.2, and_self, ↓reduceDIte, hf21, hf22, hf23, hf24, hf25,
      h0b, hm1b, ne_eq, reduceCtorEq, not_false_eq_true]
    exact ⟨_, _, _, rfl,
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same], rfl⟩
  obtain ⟨rE, stE, LE, hexE, hEsp, hE10, hE13, hE15, hstE⟩ := hrunFA
  have hctE := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.2.2.1 hexE)
    rfl (by rw [show 0x828 + instrsBytes p2InitFA = 0x83c by decide]) rfl
  have hlkE := execPureBlock_leak_spec (by decide) (pure_sublist hp (by decide)) hexE
  have hrunFB : ∃ rF stF LF, execPureBlock rE stE 0x83c p2InitFB = some (rF, stF, LF) ∧
      rF.get .x2 = sgSlotAddr 13 ∧ rF.get .x10 = sgSlotAddr 40 ∧
      rF.get .x12 = 8#32 ∧ rF.get .x15 = 0#32 ∧
      stF = stackSet (stackSet (stackSet (stackSet (stackSet stE ⟨26, by decide⟩ 0#32)
        ⟨27, by decide⟩ 0#32) ⟨28, by decide⟩ 1#32) ⟨29, by decide⟩ (-1#32))
        ⟨30, by decide⟩ 0#32 := by
    have ha26 : sgSlotAddr 22 + (16 : Int64).toBitVec.setWidth 32 = sgSlotAddr 26 := by decide
    have ha27 : sgSlotAddr 22 + (20 : Int64).toBitVec.setWidth 32 = sgSlotAddr 27 := by decide
    have ha28 : sgSlotAddr 22 + (24 : Int64).toBitVec.setWidth 32 = sgSlotAddr 28 := by decide
    have ha29 : sgSlotAddr 22 + (28 : Int64).toBitVec.setWidth 32 = sgSlotAddr 29 := by decide
    have ha30 : sgSlotAddr 22 + (32 : Int64).toBitVec.setWidth 32 = sgSlotAddr 30 := by decide
    have ha40 : sgSlotAddr 13 + (108 : Int64).toBitVec.setWidth 32 = sgSlotAddr 40 := by decide
    have hb26 := sgSlotAddr_bounds (i := 26) (by decide)
    have hb27 := sgSlotAddr_bounds (i := 27) (by decide)
    have hb28 := sgSlotAddr_bounds (i := 28) (by decide)
    have hb29 := sgSlotAddr_bounds (i := 29) (by decide)
    have hb30 := sgSlotAddr_bounds (i := 30) (by decide)
    have hf26 : ∀ h, (⟨((sgSlotAddr 26).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨26, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have hf27 : ∀ h, (⟨((sgSlotAddr 27).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨27, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have hf28 : ∀ h, (⟨((sgSlotAddr 28).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨28, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have hf29 : ∀ h, (⟨((sgSlotAddr 29).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨29, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have hf30 : ∀ h, (⟨((sgSlotAddr 30).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨30, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have h0b : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h1b : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
    have h8b : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
    simp only [p2InitFB, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      RegFile.get_x0, BitVec.zero_add, hEsp, hE10, hE13, hE15, ha26, ha27, ha28, ha29, ha30, ha40,
      hb26.1, hb26.2.1, hb26.2.2, hb27.1, hb27.2.1, hb27.2.2,
      hb28.1, hb28.2.1, hb28.2.2, hb29.1, hb29.2.1, hb29.2.2,
      hb30.1, hb30.2.1, hb30.2.2, and_self, ↓reduceDIte, hf26, hf27, hf28, hf29, hf30,
      h0b, h1b, h8b, ne_eq, reduceCtorEq, not_false_eq_true]
    exact ⟨_, _, _, rfl,
      by simp [RegFile.get_set_of_ne, hEsp],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same], rfl⟩
  obtain ⟨rF, stF, LF, hexF, hFsp, hF10, hF12, hF15, hstF⟩ := hrunFB
  have hctF := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.2.2.2.1 hexF)
    rfl (by rw [show 0x83c + instrsBytes p2InitFB = 0x84e by decide]) rfl
  have hlkF := execPureBlock_leak_spec (by decide) (pure_sublist hp (by decide)) hexF
  -- `0x84e..0x856`: 8-word zero loop for `d` (`st[40..47]`)
  obtain ⟨rG, LG, hpG, hLGp, hLGpcs, hctG⟩ :=
    p2_zero8_loop_ct (regs := rF) (st := stF) 8 (by decide) (by decide) hF10 hF12 hF15
  let stG := stackWriteSlice stF 40 (List.replicate 8 0#32)
  have hGsp : rG.get .x2 = sgSlotAddr 13 := by rw [hpG .x2 rfl, hFsp]
  -- `0x856..0x88e`: `p2InitE0A` + `p2InitE0B`
  have hrunE0A : ∃ rH stH LH, execPureBlock rG stG 0x856 p2InitE0A = some (rH, stH, LH) ∧
      rH.get .x2 = sgSlotAddr 13 ∧ rH.get .x11 = sgSlotAddr 48 ∧
      rH.get .x13 = 0x100#32 ∧ rH.get .x15 = 0xfffffb00#32 ∧
      stH = stackSet (stackSet (stackSet (stackSet (stackSet stG ⟨51, by decide⟩ 0x400#32)
        ⟨52, by decide⟩ 0x100#32) ⟨53, by decide⟩ 0xfffffc00#32) ⟨49, by decide⟩ 0x500#32)
        ⟨54, by decide⟩ 0x500#32 := by
    have ha48 : sgSlotAddr 13 + (140 : Int64).toBitVec.setWidth 32 = sgSlotAddr 48 := by decide
    have ha49 : sgSlotAddr 48 + (4 : Int64).toBitVec.setWidth 32 = sgSlotAddr 49 := by decide
    have ha51 : sgSlotAddr 48 + (12 : Int64).toBitVec.setWidth 32 = sgSlotAddr 51 := by decide
    have ha52 : sgSlotAddr 48 + (16 : Int64).toBitVec.setWidth 32 = sgSlotAddr 52 := by decide
    have ha53 : sgSlotAddr 48 + (20 : Int64).toBitVec.setWidth 32 = sgSlotAddr 53 := by decide
    have ha54 : sgSlotAddr 48 + (24 : Int64).toBitVec.setWidth 32 = sgSlotAddr 54 := by decide
    have hb49 := sgSlotAddr_bounds (i := 49) (by decide)
    have hb51 := sgSlotAddr_bounds (i := 51) (by decide)
    have hb52 := sgSlotAddr_bounds (i := 52) (by decide)
    have hb53 := sgSlotAddr_bounds (i := 53) (by decide)
    have hb54 := sgSlotAddr_bounds (i := 54) (by decide)
    have hf49 : ∀ h, (⟨((sgSlotAddr 49).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨49, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have hf51 : ∀ h, (⟨((sgSlotAddr 51).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨51, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have hf52 : ∀ h, (⟨((sgSlotAddr 52).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨52, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have hf53 : ∀ h, (⟨((sgSlotAddr 53).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨53, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have hf54 : ∀ h, (⟨((sgSlotAddr 54).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨54, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have hv1 : (0x100 : Int64).toBitVec.setWidth 32 = 0x100#32 := by decide
    have hv2 : (0x100#32 : BitVec 32) <<< (2 : Nat) = 0x400#32 := by decide
    have hv3 : (0#32 : BitVec 32) - 0x400#32 = 0xfffffc00#32 := by decide
    have hv4 : (0x100#32 : BitVec 32) + 0x400#32 = 0x500#32 := by decide
    have hv5 : (0#32 : BitVec 32) - 0x500#32 = 0xfffffb00#32 := by decide
    have hlt2 : (2 : Nat) < 32 := by decide
    simp only [p2InitE0A, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      RegFile.get_x0, BitVec.zero_add, hGsp, ha48, ha49, ha51, ha52, ha53, ha54,
      hb49.1, hb49.2.1, hb49.2.2, hb51.1, hb51.2.1, hb51.2.2,
      hb52.1, hb52.2.1, hb52.2.2, hb53.1, hb53.2.1, hb53.2.2,
      hb54.1, hb54.2.1, hb54.2.2, and_self, ↓reduceDIte, hlt2, ↓reduceIte,
      hf49, hf51, hf52, hf53, hf54, hv1, hv2, hv3, hv4, hv5, ne_eq, reduceCtorEq, not_false_eq_true]
    exact ⟨_, _, _, rfl,
      by simp [RegFile.get_set_of_ne, hGsp],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], rfl⟩
  obtain ⟨rH, stH, LH, hexH, hHsp, hH11, hH13, hH15, hstH⟩ := hrunE0A
  have hctH := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.2.2.2.2.2.2.1 hexH)
    rfl (by rw [show 0x856 + instrsBytes p2InitE0A = 0x876 by decide]) rfl
  have hlkH := execPureBlock_leak_spec (by decide) (pure_sublist hp (by decide)) hexH
  have hrunE0B : ∃ rI stI LI, execPureBlock rH stH 0x876 p2InitE0B = some (rI, stI, LI) ∧
      rI.get .x2 = sgSlotAddr 13 ∧ rI.get .x13 = 20#32 ∧
      stI = stackSet (stackSet (stackSet (stackSet stH ⟨50, by decide⟩ 0xfffffb00#32)
        ⟨48, by decide⟩ 0x1ff#32) ⟨55, by decide⟩ 0xfffffdff#32) ⟨64, by decide⟩ (-1#32) := by
    have ha48 : sgSlotAddr 48 + (0 : Int64).toBitVec.setWidth 32 = sgSlotAddr 48 := by decide
    have ha50 : sgSlotAddr 48 + (8 : Int64).toBitVec.setWidth 32 = sgSlotAddr 50 := by decide
    have ha55 : sgSlotAddr 48 + (28 : Int64).toBitVec.setWidth 32 = sgSlotAddr 55 := by decide
    have ha64 : sgSlotAddr 13 + (0xcc : Int64).toBitVec.setWidth 32 = sgSlotAddr 64 := by decide
    have hb48 := sgSlotAddr_bounds (i := 48) (by decide)
    have hb50 := sgSlotAddr_bounds (i := 50) (by decide)
    have hb55 := sgSlotAddr_bounds (i := 55) (by decide)
    have hb64 := sgSlotAddr_bounds (i := 64) (by decide)
    have hf48 : ∀ h, (⟨((sgSlotAddr 48).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨48, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have hf50 : ∀ h, (⟨((sgSlotAddr 50).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨50, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have hf55 : ∀ h, (⟨((sgSlotAddr 55).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨55, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have hf64 : ∀ h, (⟨((sgSlotAddr 64).toNat - 0x0efc) / 4, h⟩ : Fin 65) = ⟨64, by decide⟩ :=
      fun h => sgSlotAddr_fin (by decide) h
    have hv1 : (0x100#32 : BitVec 32) <<< (1 : Nat) = 0x200#32 := by decide
    have hv4 : (-1 : Int64).toBitVec.setWidth 32 = -1#32 := by decide
    have hv2 : (0x200#32 : BitVec 32) + (-1#32) = 0x1ff#32 := by decide
    have hv3 : ((0#32 : BitVec 32) - 0x200#32) + (-1#32) = 0xfffffdff#32 := by decide
    have hv5 : (20 : Int64).toBitVec.setWidth 32 = 20#32 := by decide
    have hlt1 : (1 : Nat) < 32 := by decide
    simp only [p2InitE0B, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      RegFile.get_x0, BitVec.zero_add, hHsp, hH11, hH13, hH15, ha48, ha50, ha55, ha64,
      hb48.1, hb48.2.1, hb48.2.2, hb50.1, hb50.2.1, hb50.2.2,
      hb55.1, hb55.2.1, hb55.2.2, hb64.1, hb64.2.1, hb64.2.2, and_self, ↓reduceDIte,
      hlt1, ↓reduceIte, hf48, hf50, hf55, hf64, hv1, hv4, hv2, hv3, hv5, ne_eq, reduceCtorEq,
      not_false_eq_true]
    exact ⟨_, _, _, rfl,
      by simp [RegFile.get_set_of_ne, hHsp],
      by simp [RegFile.get_set_same], rfl⟩
  obtain ⟨rI, stI, LI, hexI, hIsp, hI13, hstI⟩ := hrunE0B
  have hctI := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.2.2.2.2.2.2.2.1 hexI)
    rfl (by rw [show 0x876 + instrsBytes p2InitE0B = 0x88e by decide]) rfl
  have hlkI := execPureBlock_leak_spec (by decide) (pure_sublist hp (by decide)) hexI
  have hLp : checkLeakValidPure ((((LE ++ LF) ++ LG) ++ LH) ++ LI) = true := by
    simp only [checkLeakValidPure_append, hlkE.1, hlkF.1, hLGp, hlkH.1, hlkI.1]; rfl
  obtain ⟨cI, shI, eI, relI, fI⟩ := xyzzExec_of_ctReach relD
    ((((hctE.trans hctF).trans hctG).trans hctH).trans hctI) hLp (by decide) (by decide)
  -- `0x88e`: `mv x17, a3` (push `20#32` into FIFO1)
  have hf1I : (shI.fifos.get 1).entries = [] := by
    rw [fI, hoD 1 (by decide), fC, hoB 1 (by decide), fA, hf1]
  obtain ⟨cJ, shJ, eJ, relJ, hf1J, hoJ⟩ := xyzz_fifoPush_ex (fid := 1)
    hc.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide) relI (by rw [hf1I]; decide)
  -- Stack slot evaluations at `stI`
  have hgEq : evalSignedStack stI 13 8 (by decide) = (toMont ZZ : Int) := by
    have hsl : stackSlice stI 13 8 (by decide) = zzWs := by
      have h1 : stackSlice stI 13 8 (by decide) = stackSlice stD 13 8 (by decide) :=
        stackSlice_congr_eq (by decide) fun i hi => by
          rw [hstI, hstH]; dsimp only [stG]
          rw [stackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
            stackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
            stackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
            stackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
            stackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
            stackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
            stackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
            stackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
            stackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
          unfold stackWriteSlice; simp only [show ¬ (40 ≤ 13 + i ∧ 13 + i < 40 + 8) by omega,
            ↓reduceDIte, List.length_replicate]
          rw [hstF, hstE]
          repeat (rw [stackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)])
      rw [h1]; exact stackSlice_writeSlice_same st 13 8 zzWs (by decide) hzzLen
    have htop : stI ⟨21, by decide⟩ = 0#32 := by
      rw [hstI, hstH]; dsimp only [stG]
      repeat (rw [stackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)])
      unfold stackWriteSlice; simp only [List.length_replicate, show ¬ (40 ≤ 21 ∧
        21 < 48) by decide,
        ↓reduceDIte]
      rw [hstF, hstE]
      repeat (rw [stackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)])
      exact stackSet_same _ _ _
    unfold evalSignedStack; rw [hsl, htop, hzzEv]
    have h0 : (0#32 : BitVec 32).toInt = 0 := by decide
    rw [h0, Int.mul_zero, Int.add_zero]
    exact congrArg Nat.cast hZZ
  have hfEq : evalSignedStack stI 22 8 (by decide) = (p256 : Int) := by
    have hget : ∀ k : Nat, (hk : k ≤ 8) →
        stI ⟨22 + k, by omega⟩ =
          ([-1#32, -1#32, -1#32, 0#32, 0#32, 0#32, 1#32, -1#32, 0#32] : List (BitVec 32))[k]'(by
            simp; omega) := fun k hk => by
      have hk9 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
      rcases hk9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hstI, hstH]; dsimp only [stG]; unfold stackWriteSlice stackSet; rw [hstF, hstE];
         unfold stackSet; simp)
    have hsl : stackSlice stI 22 8 (by decide) = [-1#32, -1#32, -1#32, 0#32, 0#32, 0#32, 1#32,
      -1#32] := by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro i hi _; rw [stackSlice_getElem _ _ _ _ (by simp [stackSlice_length] at hi; omega)]
      rw [hget i (by simp [stackSlice_length] at hi; omega)]
      have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
        simp [stackSlice_length] at hi; omega
      rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    unfold evalSignedStack; rw [hsl, hget 8 (by decide)]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, p256_words_eq]
    have h0 : (0#32 : BitVec 32).toInt = 0 := by decide
    rw [h0, Int.mul_zero, Int.add_zero]
  have hdEq : evalWords32 (stackSlice stI 40 8 (by decide)) = 0 := by
    have hsl : stackSlice stI 40 8 (by decide) = [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] :=
      by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro i hi _; rw [stackSlice_getElem _ _ _ _ (by simp [stackSlice_length] at hi; omega)]
      have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
        simp [stackSlice_length] at hi; omega
      rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hstI, hstH]; dsimp only [stG]; unfold stackSet stackWriteSlice; simp)
    rw [hsl]; exact zero8_words_eq
  have heEq : evalWords32 (stackSlice stI 48 8 (by decide)) = constE0SgPZz := by
    have hsl : stackSlice stI 48 8 (by decide) =
        [0x000001ff#32, 0x00000500#32, 0xfffffb00#32, 0x00000400#32,
         0x00000100#32, 0xfffffc00#32, 0x00000500#32, 0xfffffdff#32] := by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro i hi _; rw [stackSlice_getElem _ _ _ _ (by simp [stackSlice_length] at hi; omega)]
      have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
        simp [stackSlice_length] at hi; omega
      rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hstI, hstH]; unfold stackSet; simp)
    rw [hsl]; exact constE0SgPZz_words_eq
  have hmEq : stI ⟨64, by decide⟩ = BitVec.ofInt 32 (-1) := by
    rw [hstI]; exact stackSet_same _ _ _
  have hPcsI : fetchPcsOfLeak ((((LE ++ LF) ++ LG) ++ LH) ++ LI) =
      (blockPcs 0x828 p2InitFA).map (BitVec.ofNat 32) ++
      (blockPcs 0x83c p2InitFB).map (BitVec.ofNat 32) ++
      repeatPcs 8 ((blockPcs 0x84e p2ZeroBody).map (BitVec.ofNat 32) ++ [0x854#32]) ++
      (blockPcs 0x856 p2InitE0A).map (BitVec.ofNat 32) ++
      (blockPcs 0x876 p2InitE0B).map (BitVec.ofNat 32) := by
    simp only [fetchPcsOfLeak_append, hlkE.2.1, hlkF.2.1, hLGpcs, hlkH.2.1, hlkI.2.1,
      List.append_assoc]
  rw [hPcsI] at eI
  have eAll := xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
    eA eB) eC) eD) eI) (xyzz_one_exec eJ)
  have hEx := xyzz_exec_cast eAll (n' := 329) (pcs' := p2SetupPcs)
    (by
      simp only [List.length_append, List.length_map, blockPcs_length, repeatPcs_length,
        List.length_cons, List.length_nil, p2FrzPreSpecs, p2InitFA, p2InitFB, p2ZeroBody,
        p2InitE0A, p2InitE0B])
    (by
      simp only [p2SetupPcs, blockPcs, p2FrzPreSpecs, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append])
  exact ⟨cJ, shJ, rI, stI, _, hEx, relJ, hIsp, hgEq, hfEq, hdEq, heEq, hmEq,
    by rw [hoJ 0 (by decide), fI, hf0D],
    by rw [hf1J, hf1I, hI13]; rfl,
    by rw [hoJ 2 (by decide), fI, hoD 2 (by decide), fC, hf2B],
    by rw [hoJ 3 (by decide), fI, hoD 3 (by decide), fC, hoB 3 (by decide), fA]⟩

/-! ## 4. Single SafeGCD Batch (`0x890 -> 0x890 / 0x8ea`) & 20-Batch Loop (`0x890 -> 0x8ea`) -/

private theorem bv32_ofInt_toInt_of_l1 {x : Int} (h : x.natAbs ≤ 2 ^ 30) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  have hlo : -(2 ^ 31 : Int) ≤ x := by omega
  have hhi : x < (2 ^ 31 : Int) := by omega
  have h1 : (x + 2 ^ 31) % 2 ^ 32 = x + 2 ^ 31 := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [Int.bmod, Nat.reducePow]
  omega

private theorem sg_de_mod_step {u v : Int} {d e : Nat} {mv mr e0 : Int}
    (hd : d < 2 ^ 256) (he : e < 2 ^ 256) (huv : u.natAbs + v.natAbs ≤ 2 ^ 30)
    (hdm : (d : Int) % (p256 : Int) = (mv * e0) % (p256 : Int))
    (hem : (e : Int) % (p256 : Int) = (mr * e0) % (p256 : Int)) :
    sgUpdateDe2Fold p256Delta u v d e % (p256 : Int) =
      ((u * mv + v * mr) * e0) % (p256 : Int) := by
  have hspec := sgUpdateDeP_spec hd he huv
  rw [hspec.2.2, Int.add_emod, Int.mul_emod u, Int.mul_emod v, hdm, hem,
    ← Int.mul_emod u, ← Int.mul_emod v, ← Int.add_emod]
  congr 1; grind

private theorem p2_sg_clamp_ct {rG : RegFile 32} {st1 : Fin 65 → BitVec 32} {b : Nat}
    (hb : b < 20) (h13 : rG.get .x13 = BitVec.ofNat 32 (19 - b)) :
    ∃ rJ LJ,
      rJ.get .x6 = BitVec.ofNat 32 (sgLimbs b) ∧
      (∀ r : Reg, r = .x2 ∨ r = .x8 ∨ r = .x9 → rJ.get r = rG.get r) ∧
      checkLeakValidPure LJ = true ∧
      fetchPcsOfLeak LJ = [0x8a4#32, 0x8a8#32, 0x8aa#32, 0x8ac#32] ++
        (if b < 10 then [0x8b0#32] else []) ++ [0x8b2#32] ∧
      CtReach ⟨⟨rG, mkXyzzKgMem st1, {}⟩, Int64.ofNat 0x8a4⟩
        ⟨⟨rJ, mkXyzzKgMem st1, {}⟩, Int64.ofNat 0x8b4⟩ LJ := by
  have hc1 := p2_loop_checks_1; have hp := p2_pcs_pure_loop
  have ha5Val : (BitVec.ofNat 32 (19 - b)).ushiftRight 1 + (3 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 ((19 - b) / 2 + 3) := by
    apply BitVec.eq_of_toNat_eq
    have h3 : ((3 : Int64).toBitVec.setWidth 32).toNat = 3 := by decide
    change (BitVec.ofNat 32 (19 - b) >>> 1 + (3 : Int64).toBitVec.setWidth 32).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, h3]
    omega
  let rI := ((rG.set .x15 ((BitVec.ofNat 32 (19 - b)).ushiftRight 1)).set
    .x15 (BitVec.ofNat 32 ((19 - b) / 2 + 3))).set .x14 8#32
  have hxA4 : execPureBlock rG st1 0x8a4 p2SgClampSpecs =
      some (rI, st1, [.fetch 0x8a4#32 4, .fetch 0x8a8#32 2, .fetch 0x8aa#32 2]) := by
    have hlt1 : (1 : Nat) < 32 := by decide
    have h8b : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
    simp only [p2SgClampSpecs, execPureBlock, execPureOp, rI, RegFile.get_x0, BitVec.zero_add,
      h13, hlt1, ↓reduceIte, h8b, List.append_nil, List.cons_append, List.nil_append]
    rw [RegFile.get_set_same rG (by decide), ha5Val]
  have hctA4 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide)
      hc1.2.2.2.2.2.2.2.2.1 hxA4) rfl (by rw [show 0x8a4 + instrsBytes p2SgClampSpecs =
        0x8ac by decide]) rfl
  have hlkA4 := execPureBlock_leak_spec (by decide) (pure_sublist hp (by decide)) hxA4
  have hfdAC := (fetchDecode_of_halfSpecs_head (by decide) (by decide)
    hc1.2.2.2.2.2.2.2.2.2.1).1
  have hslt : BitVec.slt (rI.get .x15) (rI.get .x14) = decide (¬ b < 10) := by
    have h15 : rI.get .x15 = BitVec.ofNat 32 ((19 - b) / 2 + 3) := by
      simp [rI, RegFile.get_set_of_ne, RegFile.get_set_same]
    have h14 : rI.get .x14 = 8#32 := RegFile.get_set_same _ (by decide) _
    rw [h15, h14, BitVec.slt]
    have h1 : (BitVec.ofNat 32 ((19 - b) / 2 + 3)).toInt = (((19 - b) / 2 + 3 : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : (19 - b) / 2 + 3 < 2 ^ 32)]
      rw [ite_eq_left (by omega : 2 * ((19 - b) / 2 + 3) < 2 ^ 32)]
    have h2 : (8#32 : BitVec 32).toInt = 8 := by decide
    rw [h1, h2]; by_cases hlt : b < 10 <;> simp [hlt] <;> omega
  have hctAC : CtReach ⟨⟨rI, mkXyzzKgMem st1, {}⟩, Int64.ofNat 0x8ac⟩
      ⟨⟨rI, mkXyzzKgMem st1, {}⟩, Int64.ofNat (if b < 10 then 0x8b0 else 0x8b2)⟩
      [.fetch 0x8ac#32 4, .branch (decide (¬ b < 10))] := by
    have h := ct_step_branch (d := ⟨rI, mkXyzzKgMem st1, {}⟩) (tgt := 0x8b2)
      (taken := decide (¬ b < 10)) (by decide) (by decide) (by decide) hfdAC
      (Or.inr (Or.inr (Or.inl ⟨.x15, .x14, 6, rfl, hslt, by decide⟩)))
    exact ctReach_cast h rfl (by by_cases hlt : b < 10 <;> simp [hlt]) rfl
  have hACP : checkLeakValidPure [.fetch 0x8ac#32 4, .branch (decide (¬ b < 10))] = true :=
    checkLeakValidPure_of_fetch_mem (pure_sublist (xs := [0x8ac]) hp (by decide)) (by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  by_cases hlt : b < 10
  · simp only [hlt, ↓reduceIte] at hctAC hACP ⊢
    have hxB0 : execPureBlock rI st1 0x8b0 [(2, ⟨.ADDI .x15 .x0 (.int64 8)⟩)] =
        some (rI.set .x15 8#32, st1, [.fetch 0x8b0#32 2]) := by
      have h8b : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
      simp only [execPureBlock, execPureOp, RegFile.get_x0, BitVec.zero_add, h8b, List.append_nil]
    have hctB0 := ctReach_cast
      (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide)
        hc1.2.2.2.2.2.2.2.2.2.2.1 hxB0) rfl (by rw [show 0x8b0 + instrsBytes [(2,
          ⟨.ADDI .x15 .x0 (.int64 8)⟩)] = 0x8b2 by decide]) rfl
    have hlkB0 := execPureBlock_leak_spec (by decide) (pure_sublist hp (by decide)) hxB0
    have hxB2 : execPureBlock (rI.set .x15 8#32) st1 0x8b2 [(2, ⟨.ADD .x6 .x0 .x15⟩)] =
        some ((rI.set .x15 8#32).set .x6 8#32, st1, [.fetch 0x8b2#32 2]) := by
      simp only [execPureBlock, execPureOp, RegFile.get_x0, BitVec.zero_add, List.append_nil]
      rw [RegFile.get_set_same rI (by decide)]
    have hctB2 := ctReach_cast
      (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide)
        hc1.2.2.2.2.2.2.2.2.2.2.2.1 hxB2) rfl (by rw [show 0x8b2 + instrsBytes [(2,
          ⟨.ADD .x6 .x0 .x15⟩)] = 0x8b4 by decide]) rfl
    have hlkB2 := execPureBlock_leak_spec (by decide) (pure_sublist hp (by decide)) hxB2
    refine ⟨(rI.set .x15 8#32).set .x6 8#32, _, ?_, ?_, ?_, ?_,
      ((hctA4.trans hctAC).trans hctB0).trans hctB2⟩
    · rw [RegFile.get_set_same _ (by decide), show sgLimbs b = 8 by unfold sgLimbs; simp [hlt]]
    · intro r hr; rcases hr with rfl | rfl | rfl <;> simp [rI, RegFile.get_set_of_ne]
    · simp only [checkLeakValidPure_append, hlkA4.1, hACP, hlkB0.1, hlkB2.1]; rfl
    · simp [fetchPcsOfLeak]
  · simp only [hlt, ↓reduceIte] at hctAC hACP ⊢
    have hsgEq : (19 - b) / 2 + 3 = sgLimbs b := by rw [sgLimbs_eq_formula hb]; omega
    have hxB2 : execPureBlock rI st1 0x8b2 [(2, ⟨.ADD .x6 .x0 .x15⟩)] =
        some (rI.set .x6 (BitVec.ofNat 32 (sgLimbs b)), st1, [.fetch 0x8b2#32 2]) := by
      simp only [execPureBlock, execPureOp, RegFile.get_x0, BitVec.zero_add, List.append_nil]
      have h15 : rI.get .x15 = BitVec.ofNat 32 (sgLimbs b) := by
        dsimp only [rI]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide), hsgEq]
      rw [h15]
    have hctB2 := ctReach_cast
      (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide)
        hc1.2.2.2.2.2.2.2.2.2.2.2.1 hxB2) rfl (by rw [show 0x8b2 + instrsBytes [(2,
          ⟨.ADD .x6 .x0 .x15⟩)] = 0x8b4 by decide]) rfl
    have hlkB2 := execPureBlock_leak_spec (by decide) (pure_sublist hp (by decide)) hxB2
    refine ⟨rI.set .x6 (BitVec.ofNat 32 (sgLimbs b)), _, ?_, ?_, ?_, ?_,
      (hctA4.trans hctAC).trans hctB2⟩
    · exact RegFile.get_set_same _ (by decide) _
    · intro r hr; rcases hr with rfl | rfl | rfl <;> simp [rI, RegFile.get_set_of_ne]
    · simp only [checkLeakValidPure_append, hlkA4.1, hACP, hlkB2.1]; rfl
    · simp [fetchPcsOfLeak]

private theorem sg_batch_prefix_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {g0 b : Nat} {dk fk gk mb : Int} {mk : DivstepMat}
    (hg0 : 0 < g0) (hgLt : g0 < p256) (hb : b < 20)
    (hiter : divstep2Iter (30 * b) 1 (p256 : Int) (g0 : Int) = (dk, fk, gk, mk))
    (hmb : -(2 * mb + 1) = dk)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x890)
    (hsp : regs.get .x2 = sgSlotAddr 13)
    (hmSt : st ⟨64, by decide⟩ = BitVec.ofInt 32 mb)
    (hfSt : evalSignedStack st 22 (sgLimbs b) (by have := sgLimbs_le8 b; omega) = fk)
    (hgSt : evalSignedStack st 13 (sgLimbs b) (by have := sgLimbs_le8 b; omega) = gk)
    (hdMod : (evalWords32 (stackSlice st 40 8 (by decide)) : Int) % (p256 : Int) =
      (mk.v * (constE0SgPZz : Int)) % (p256 : Int))
    (heMod : (evalWords32 (stackSlice st 48 8 (by decide)) : Int) % (p256 : Int) =
      (mk.r * (constE0SgPZz : Int)) % (p256 : Int))
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries = [BitVec.ofNat 32 (20 - b)]) :
    ∀ dk' fk' gk' mk',
      divstep2Iter (30 * (b + 1)) 1 (p256 : Int) (g0 : Int) = (dk', fk', gk', mk') →
      let s30 := mDivstep2N 30 ⟨mb, fk, gk, SwarMat.id⟩
      ∃ c₁ sh₁ regs₁ st₁ ops,
        (∀ clks : List (BitVec 30), clks.length = (sgBatchPrefixPcs b).length →
          XyzzExec c₀ sh₀ clks c₁ sh₁ ops (sgBatchPrefixPcs b)) ∧
        XyzzRel c₁ sh₁ regs₁ st₁ (if b < 19 then 0x8cc else 0x8ea) ∧
        regs₁.get .x2 = sgSlotAddr 13 ∧
        regs₁.get .x8 = BitVec.ofInt 32 s30.mat.q ∧
        regs₁.get .x9 = BitVec.ofInt 32 s30.mat.r ∧
        regs₁.get .x13 = BitVec.ofNat 32 (19 - b) ∧
        regs₁.get .x6 = BitVec.ofNat 32 (sgLimbs b) ∧
        regs₁.get .x15 = st₁ ⟨31 + sgLimbs b, by have := sgLimbs_le8 b; omega⟩ ∧
        -(2 * s30.m + 1) = dk' ∧
        st₁ ⟨64, by decide⟩ = BitVec.ofInt 32 s30.m ∧
        evalSignedStack st₁ 22 (sgLimbs b) (by have := sgLimbs_le8 b; omega) = fk ∧
        evalSignedStack st₁ 13 (sgLimbs b) (by have := sgLimbs_le8 b; omega) = gk ∧
        evalSignedStack st₁ 31 (sgLimbs b) (by have := sgLimbs_le8 b; omega) = fk' ∧
        (evalWords32 (stackSlice st₁ 40 8 (by decide)) : Int) % (p256 : Int) =
          (mk.v * (constE0SgPZz : Int)) % (p256 : Int) ∧
        (evalWords32 (stackSlice st₁ 48 8 (by decide)) : Int) % (p256 : Int) =
          (mk.r * (constE0SgPZz : Int)) % (p256 : Int) ∧
        (evalWords32 (stackSlice st₁ 56 8 (by decide)) : Int) % (p256 : Int) =
          (mk'.v * (constE0SgPZz : Int)) % (p256 : Int) ∧
        (sh₁.fifos.get 0).entries = [] ∧
        (sh₁.fifos.get 1).entries = [] ∧
        sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧
        sh₁.fifos.get 3 = sh₀.fifos.get 3 := by
  intro dk' fk' gk' mk' hiterN
  have hc1 := p2_loop_checks_1; have hc2 := p2_loop_checks_2; have hp := p2_pcs_pure_loop
  have hnb1 : 1 ≤ sgLimbs b := sgLimbs_pos b
  have hnb8 : sgLimbs b ≤ 8 := sgLimbs_le8 b
  have hbdB := divstep2_round_limb_bound_p256 hg0 hgLt b (by omega) dk fk gk mk hiter
  have hbdN := divstep2_round_limb_bound_p256 hg0 hgLt (b + 1) (by omega) dk' fk' gk' mk' hiterN
  obtain ⟨d30, f30, g30, m30, h30⟩ :
      ∃ d30 f30 g30 m30, divstep2Iter 30 dk fk gk = (d30, f30, g30, m30) :=
    ⟨_, _, _, _, rfl⟩
  have hadd := divstep2Iter_add (30 * b) 30 1 (p256 : Int) (g0 : Int)
    dk fk gk mk d30 f30 g30 m30 hiter h30
  rw [show 30 * b + 30 = 30 * (b + 1) by omega, hiterN] at hadd
  simp only [Prod.mk.injEq] at hadd
  have hmk' : mk' = m30.mul mk := hadd.2.2.2
  rcases hadd with ⟨hdkEq, hfkEq, hgkEq, _⟩
  rw [← hdkEq, ← hfkEq, ← hgkEq] at h30
  have hm30eq := mDivstep2N_eq_divstep2Iter 30 mb fk gk dk' fk' gk' m30 (by rw [hmb]; exact h30)
  have h30props := divstep2Iter_basic_props 30 dk fk gk hbdB.2.2.2.2.2.1 hbdB.2.2.2.2.1
    dk' fk' gk' m30 h30
  have h30app := divstep2Iter_apply_eq 30 dk fk gk hbdB.2.2.2.2.1 dk' fk' gk' m30 h30
  obtain ⟨s30, hs30⟩ : ∃ s, mDivstep2N 30 ⟨mb, fk, gk, SwarMat.id⟩ = s := ⟨_, rfl⟩
  dsimp only
  rw [hs30] at hm30eq ⊢
  have huEq : (BitVec.ofInt 32 s30.mat.u).toInt = m30.u := by
    rw [hm30eq.2.2.2.1]; exact bv32_ofInt_toInt_of_l1 (by omega)
  have hvEq : (BitVec.ofInt 32 s30.mat.v).toInt = m30.v := by
    rw [hm30eq.2.2.2.2.1]; exact bv32_ofInt_toInt_of_l1 (by omega)
  -- `0x890..0x896`: load `(m, f[0], g[0])` and `jal divsteps_n`
  have ha64 : sgSlotAddr 13 + (0xcc : Int64).toBitVec.setWidth 32 = sgSlotAddr 64 := by decide
  have ha22 : sgSlotAddr 13 + (0x24 : Int64).toBitVec.setWidth 32 = sgSlotAddr 22 := by decide
  have ha13 : sgSlotAddr 13 + (0 : Int64).toBitVec.setWidth 32 = sgSlotAddr 13 := by decide
  have hb64 := sgSlotAddr_bounds (i := 64) (by decide)
  have hb22 := sgSlotAddr_bounds (i := 22) (by decide)
  have hb13 := sgSlotAddr_bounds (i := 13) (by decide)
  have hst64 : ∀ h, st ⟨((sgSlotAddr 64).toNat - 0x0efc) / 4, h⟩ = BitVec.ofInt 32 mb := fun h => by
    rw [sgSlotAddr_fin (by decide) h]; exact hmSt
  have hst22 : ∀ h, st ⟨((sgSlotAddr 22).toNat - 0x0efc) / 4, h⟩ = st ⟨22, by decide⟩ := fun h => by
    rw [sgSlotAddr_fin (by decide) h]
  have hst13 : ∀ h, st ⟨((sgSlotAddr 13).toNat - 0x0efc) / 4, h⟩ = st ⟨13, by decide⟩ := fun h => by
    rw [sgSlotAddr_fin (by decide) h]
  let rLd := ((regs.set .x10 (BitVec.ofInt 32 mb)).set .x11 (st ⟨22, by decide⟩)).set
    .x12 (st ⟨13, by decide⟩)
  have hx90 : execPureBlock regs st 0x890 p2SgLoadSpecs =
      some (rLd, st, [.fetch 0x890#32 2, .load (sgSlotAddr 64) .W32,
                      .fetch 0x892#32 2, .load (sgSlotAddr 22) .W32,
                      .fetch 0x894#32 2, .load (sgSlotAddr 13) .W32]) := by
    simp only [p2SgLoadSpecs, execPureBlock, execPureOp, RegFile.get_set_of_ne, hsp,
      ha64, ha22, ha13, hb64.1, hb64.2.1, hb64.2.2, hb22.1, hb22.2.1, hb22.2.2,
      hb13.1, hb13.2.1, hb13.2.2, and_self, ↓reduceDIte, hst64, hst22, hst13,
      ne_eq, reduceCtorEq, not_false_eq_true, List.append_nil, List.cons_append, List.nil_append]
    rfl
  obtain ⟨cA, shA, eA, relA, fA⟩ := xyzz_setup_and_jal (pc0 := 0x890) (pcJal := 0x896)
    (tgt := 0x998) (imm := 258) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc1.1 (pure_sublist hp (by decide)) hc1.2.1
    (pure_sublist hp (by decide)) (by decide) hrel₀ _ hx90
  have hf0mod : ((st ⟨22, by decide⟩).toNat : Int) % (2 ^ 30 : Int) = fk % (2 ^ 30 : Int) := by
    rw [← hfSt]; exact evalSignedStack_limb0_mod hnb1 (by omega)
  have hg0mod : ((st ⟨13, by decide⟩).toNat : Int) % (2 ^ 30 : Int) = gk % (2 ^ 30 : Int) := by
    rw [← hgSt]; exact evalSignedStack_limb0_mod hnb1 (by omega)
  have hmBnd : -(2 ^ 30 : Int) + 30 ≤ mb ∧ mb ≤ (2 ^ 30 : Int) - 30 := by
    have hdk := hbdB.2.2.2.2.2.2
    clear h30 hm30eq h30props h30app huEq hvEq hiter hiterN hbdN hbdB hx90 hdkEq hfkEq hgkEq hmk'
      hs30
    omega
  obtain ⟨cB, shB, rB, eB, relB, hB10, hB8, hB9, hB5, hB6, hpB, fB⟩ :=
    divstepsN_exec (m := mb) (f := fk) (g := gk) (raPc := 0x898) hmBnd.1 hmBnd.2
      (by decide) (by decide) relA
      (by simp [rLd, RegFile.get_set_of_ne, RegFile.get_set_same])
      (by simp [rLd, RegFile.get_set_of_ne, RegFile.get_set_same]; exact hf0mod)
      (by simp [rLd, RegFile.get_set_of_ne, RegFile.get_set_same]; exact hg0mod)
      (by simp [RegFile.get_set_same])
  rw [hs30] at hB10 hB8 hB9 hB5 hB6
  have hBsp : rB.get .x2 = sgSlotAddr 13 := by
    rw [hpB .x2 (Or.inl rfl)]; simp [rLd, RegFile.get_set_of_ne, hsp]
  -- `0x898`: `sw a0, 0xcc(sp)`
  let st1 := stackSet st ⟨64, by decide⟩ (BitVec.ofInt 32 s30.m)
  have hupd64 : ∀ h, stackSet st ⟨((sgSlotAddr 64).toNat - 0x0efc) / 4, h⟩ (BitVec.ofInt 32 s30.m) =
      st1 := fun h => by dsimp only [st1]; rw [sgSlotAddr_fin (by decide) h]
  have hx98 : execPureBlock rB st 0x898 [(2, ⟨.SW .x10 ⟨.x2, .int64 0xcc⟩⟩)] =
      some (rB, st1, [.fetch 0x898#32 2, .store (sgSlotAddr 64) .W32]) := by
    simp only [execPureBlock, execPureOp, hBsp, hB10, ha64, hb64.1, hb64.2.1, hb64.2.2,
      and_self, ↓reduceDIte, hupd64, List.append_nil, List.cons_append, List.nil_append]
  obtain ⟨cC, shC, eC, relC, fC⟩ := xyzz_exec_pureBlock (pcEnd := 0x89a) relB
    (by decide) (by decide) (by decide) (by decide) hc1.2.2.1 (pure_sublist hp (by decide)) hx98
  -- `0x89a, 0x89c, 0x89e`: push `q`, push `r`, pop `iter`
  have hf1C : (shC.fifos.get 1).entries = [BitVec.ofNat 32 (20 - b)] := by rw [fC, fB, fA, hf1]
  obtain ⟨cD, shD, eD, relD, hf1D, hoD⟩ := xyzz_fifoPush_ex (fid := 1) hc1.2.2.2.1
    (by decide) (by decide) relC (by simp [hf1C, bioFifoDepth])
  obtain ⟨cE, shE, eE, relE, hf1E, hoE⟩ := xyzz_fifoPush_ex (fid := 1) hc1.2.2.2.2.1
    (by decide) (by decide) relD (by simp [hf1D, hf1C, bioFifoDepth])
  obtain ⟨cF, shF, eF, relF, hf1F, hoF⟩ := xyzz_fifoPop_ex (fid := 1) hc1.2.2.2.2.2.1
    (by decide) (by decide) (by decide) relE
    (by rw [hf1E, hf1D, hf1C, hB5, hB6]; rfl)
  -- `0x8a0`: `addi a3, a3, -1` -> `19 - b`
  have hsubIt : BitVec.ofNat 32 (20 - b) + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (19 - b) := by
    rw [show 20 - b = (19 - b) + 1 by omega]; exact bv32_sub1_nat (19 - b)
  let rF := rB.set .x13 (BitVec.ofNat 32 (20 - b))
  let rG := rF.set .x13 (BitVec.ofNat 32 (19 - b))
  have hxA0 : execPureBlock rF st1 0x8a0 [(2, ⟨.ADDI .x13 .x13 (.int64 (-1))⟩)] =
      some (rG, st1, [.fetch 0x8a0#32 2]) := by
    simp only [execPureBlock, execPureOp, List.append_nil]
    have h13 : rF.get .x13 = BitVec.ofNat 32 (20 - b) := RegFile.get_set_same rB (by decide) _
    rw [h13, hsubIt]
  obtain ⟨cG, shG, eG, relG, fG⟩ := xyzz_exec_pureBlock (pcEnd := 0x8a2) relF
    (by decide) (by decide) (by decide) (by decide) hc1.2.2.2.2.2.2.1
    (pure_sublist hp (by decide)) hxA0
  -- `0x8a2`: push `iter'`
  obtain ⟨cH, shH, eH, relH, hf1H, hoH⟩ := xyzz_fifoPush_ex (fid := 1) hc1.2.2.2.2.2.2.2.1
    (by decide) (by decide) relG (by simp [fG, hf1F, bioFifoDepth])
  -- `0x8a4..0x8b4`: compute `n_fg = sgLimbs b` into `x6` (branching on `b < 10`)
  obtain ⟨rJ, LJ, hJ6, hpJ0, hLJp, hLJpcs, hctJ⟩ :=
    p2_sg_clamp_ct hb (RegFile.get_set_same rF (by decide) _)
  have hpJ : ∀ r : Reg, r = .x2 ∨ r = .x8 ∨ r = .x9 → rJ.get r = rB.get r := fun r hr => by
    rw [hpJ0 r hr]; rcases hr with rfl | rfl | rfl <;> simp [rF, RegFile.get_set_of_ne]
  obtain ⟨cJ, shJ, eJ, relJ, fJ⟩ := xyzzExec_of_ctReach relH hctJ hLJp (by decide) (by decide)
  rw [hLJpcs] at eJ
  -- `0x8b4`: push `n_fg`
  obtain ⟨cK, shK, eK, relK, hf1K, hoK⟩ := xyzz_fifoPush_ex (fid := 1)
    hc1.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide) relJ (by simp [fJ, hf1H, fG, hf1F,
      bioFifoDepth])
  -- `0x8b6..0x8b8`: `addi a0, sp, 0x48; jal sg_update_fg`
  have ha31 : sgSlotAddr 13 + (0x48 : Int64).toBitVec.setWidth 32 = sgSlotAddr 31 := by decide
  have hxB6 : execPureBlock rJ st1 0x8b6 [(2, ⟨.ADDI .x10 .x2 (.int64 0x48)⟩)] =
      some (rJ.set .x10 (sgSlotAddr 31), st1, [.fetch 0x8b6#32 2]) := by
    simp only [execPureBlock, execPureOp, hpJ .x2 (by simp), hBsp, ha31, List.append_nil]
  obtain ⟨cL, shL, eL, relL, fL⟩ := xyzz_setup_and_jal (pc0 := 0x8b6) (pcJal := 0x8b8)
    (tgt := 0xa08) (imm := 336) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc2.1 (pure_sublist hp (by decide)) hc2.2.1
    (pure_sublist hp (by decide)) (by decide) relK _ hxB6
  have hst1_f : evalSignedStack st1 22 (sgLimbs b) (by omega) = fk := by
    rw [← hfSt]
    exact evalSignedStack_congr (by omega) fun i hi =>
      stackSet_ne st (fun h => by have := congrArg Fin.val h; dsimp at this; omega) _
  have hst1_g : evalSignedStack st1 13 (sgLimbs b) (by omega) = gk := by
    rw [← hgSt]
    exact evalSignedStack_congr (by omega) fun i hi =>
      stackSet_ne st (fun h => by have := congrArg Fin.val h; dsimp at this; omega) _
  have hfgDvd : (2 ^ 30 : Int) ∣
      (BitVec.ofInt 32 s30.mat.u).toInt * evalSignedStack st1 22 (sgLimbs b) (by omega) +
      (BitVec.ofInt 32 s30.mat.v).toInt * evalSignedStack st1 13 (sgLimbs b) (by omega) := by
    rw [huEq, hvEq, hst1_f, hst1_g, h30app.1]; exact Int.dvd_mul_right _ _
  have hfgDiv : ((BitVec.ofInt 32 s30.mat.u).toInt * evalSignedStack st1 22 (sgLimbs b) (by omega) +
      (BitVec.ofInt 32 s30.mat.v).toInt * evalSignedStack st1 13 (sgLimbs b) (by omega)) /
      (2 ^ 30 : Int) = fk' := by
    rw [huEq, hvEq, hst1_f, hst1_g, h30app.1, Int.mul_ediv_cancel_left _ (by decide)]
  have hfitNext : -((2 : Int) ^ (32 * (sgLimbs b + 1) - 1)) ≤ fk' ∧
      fk' < (2 : Int) ^ (32 * (sgLimbs b + 1) - 1) := by
    have hanti : sgLimbs (b + 1) ≤ sgLimbs b := sgLimbs_anti (Nat.le_succ b)
    have hpow : (2 : Int) ^ (32 * (sgLimbs (b + 1) + 1) - 1) ≤
        (2 : Int) ^ (32 * (sgLimbs b + 1) - 1) := int_pow2_mono (by omega)
    exact ⟨by omega, by omega⟩
  obtain ⟨cM, shM, rM, stM, eM, relM, hfNew, hM15, hMpres, hpM, fM⟩ :=
    sgUpdateFg_exec (dst := 31) (n := sgLimbs b) (raPc := 0x8ba) (u := BitVec.ofInt 32 s30.mat.u)
      (v := BitVec.ofInt 32 s30.mat.v) hnb1 hnb8 (Or.inr (by decide)) (by decide) (by decide) relL
      (by simp [RegFile.get_set_of_ne, hpJ .x2 (by simp), hBsp])
      (by simp [RegFile.get_set_of_ne, RegFile.get_set_same])
      (by simp [RegFile.get_set_of_ne, hJ6])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hpJ .x8 (by simp), hB8])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hpJ .x9 (by simp), hB9])
      (by simp [RegFile.get_set_same])
      (by rw [huEq, hvEq]; exact h30props.2.2.2.2.2.1) hfgDvd
      (by rw [hfgDiv]; exact hfitNext.1) (by rw [hfgDiv]; exact hfitNext.2)
  rw [hfgDiv] at hfNew
  -- `0x8ba`: push `fTop`
  obtain ⟨cN, shN, eN, relN, hf1N, hoN⟩ := xyzz_fifoPush_ex (fid := 1) hc2.2.2.1
    (by decide) (by decide) relM (by simp [fM, fL, hf1K, fJ, hf1H, fG, hf1F, bioFifoDepth])
  -- `0x8bc..0x8be`: `addi a0, sp, 0xac; jal sg_update_de_p`
  have ha56 : sgSlotAddr 13 + (0xac : Int64).toBitVec.setWidth 32 = sgSlotAddr 56 := by decide
  have hMsp : rM.get .x2 = sgSlotAddr 13 := by
    rw [hpM .x2 (by simp)]; simp [RegFile.get_set_of_ne, hpJ .x2 (by simp), hBsp]
  have hxBC : execPureBlock rM stM 0x8bc [(2, ⟨.ADDI .x10 .x2 (.int64 0xac)⟩)] =
      some (rM.set .x10 (sgSlotAddr 56), stM, [.fetch 0x8bc#32 2]) := by
    simp only [execPureBlock, execPureOp, hMsp, ha56, List.append_nil]
  obtain ⟨cO, shO, eO, relO, fO⟩ := xyzz_setup_and_jal (pc0 := 0x8bc) (pcJal := 0x8be)
    (tgt := 0xa7c) (imm := 446) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc2.2.2.2.1 (pure_sublist hp (by decide)) hc2.2.2.2.2.1
    (pure_sublist hp (by decide)) (by decide) relN _ hxBC
  obtain ⟨cP, shP, rP, stP, eP, relP, hdNew, hPpres, hpP, fP⟩ :=
    sgUpdateDeP_exec (dst := 56) (raPc := 0x8c0) (u := BitVec.ofInt 32 s30.mat.u)
      (v := BitVec.ofInt 32 s30.mat.v) (Or.inr (by decide)) (by decide) (by decide) relO
      (by simp [RegFile.get_set_of_ne, hMsp])
      (by simp [RegFile.get_set_of_ne, RegFile.get_set_same])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hpM .x8 (by simp), RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hpJ .x8 (by simp), hB8])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hpM .x9 (by simp), RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hpJ .x9 (by simp), hB9])
      (by simp [RegFile.get_set_same])
      (by rw [huEq, hvEq]; exact h30props.2.2.2.2.2.1)
  -- `0x8c0..0x8c8`: 5 pops from FIFO1 (`[q, r, iter', n, fTop]`)
  have hf1P : (shP.fifos.get 1).entries =
      [BitVec.ofInt 32 s30.mat.q, BitVec.ofInt 32 s30.mat.r, BitVec.ofNat 32 (19 - b),
       BitVec.ofNat 32 (sgLimbs b), stM ⟨31 + sgLimbs b, by omega⟩] := by
    have hG13 : rG.get .x13 = BitVec.ofNat 32 (19 - b) := RegFile.get_set_same rF (by decide) _
    rw [fP, fO, hf1N, fM, fL, hf1K, fJ, hf1H, fG, hf1F, hJ6, hM15, hG13]
    simp only [List.append_eq, List.cons_append, List.nil_append]
  obtain ⟨cQ1, shQ1, eQ1, relQ1, hf1Q1, hoQ1⟩ := xyzz_fifoPop_ex (fid := 1) hc2.2.2.2.2.2.1
    (by decide) (by decide) (by decide) relP hf1P
  obtain ⟨cQ2, shQ2, eQ2, relQ2, hf1Q2, hoQ2⟩ := xyzz_fifoPop_ex (fid := 1) hc2.2.2.2.2.2.2.1
    (by decide) (by decide) (by decide) relQ1 hf1Q1
  obtain ⟨cQ3, shQ3, eQ3, relQ3, hf1Q3, hoQ3⟩ := xyzz_fifoPop_ex (fid := 1) hc2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (by decide) relQ2 hf1Q2
  obtain ⟨cQ4, shQ4, eQ4, relQ4, hf1Q4, hoQ4⟩ := xyzz_fifoPop_ex (fid := 1) hc2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (by decide) relQ3 hf1Q3
  obtain ⟨cQ5, shQ5, eQ5, relQ5, hf1Q5, hoQ5⟩ := xyzz_fifoPop_ex (fid := 1) hc2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (by decide) relQ4 hf1Q4
  -- `0x8ca`: `beqz a3, 0x8ea`
  let rQ := ((((rP.set .x8 (BitVec.ofInt 32 s30.mat.q)).set .x9 (BitVec.ofInt 32 s30.mat.r)).set
    .x13 (BitVec.ofNat 32 (19 - b))).set .x6 (BitVec.ofNat 32 (sgLimbs b))).set
    .x15 (stM ⟨31 + sgLimbs b, by omega⟩)
  have hfdCA := (fetchDecode_of_halfSpecs_head (by decide) (by decide)
    hc2.2.2.2.2.2.2.2.2.2.2).1
  have hbeq : (rQ.get .x13 == rQ.get .x0) = decide (¬ b < 19) := by
    simp only [rQ, RegFile.get_set_of_ne, RegFile.get_set_same, RegFile.get_x0, ne_eq,
      reduceCtorEq, not_false_eq_true]
    by_cases h19 : b < 19
    · simp only [h19, not_true_eq_false, decide_false, beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 19 - b < 2 ^ 32)] at this
      omega
    · have hb19 : 19 - b = 0 := by omega
      simp [h19, hb19]
  have hctCA : CtReach ⟨⟨rQ, mkXyzzKgMem stP, {}⟩, Int64.ofNat 0x8ca⟩
      ⟨⟨rQ, mkXyzzKgMem stP, {}⟩, Int64.ofNat (if b < 19 then 0x8cc else 0x8ea)⟩
      [.fetch 0x8ca#32 2, .branch (decide (¬ b < 19))] := by
    have h := ct_step_branch (d := ⟨rQ, mkXyzzKgMem stP, {}⟩) (tgt := 0x8ea)
      (taken := decide (¬ b < 19)) (by decide) (by decide) (by decide) hfdCA
      (Or.inl ⟨.x13, .x0, 32, rfl, hbeq, by decide⟩)
    exact ctReach_cast h rfl (by by_cases h19 : b < 19 <;> simp [h19]) rfl
  have hCAP : checkLeakValidPure [.fetch 0x8ca#32 2, .branch (decide (¬ b < 19))] = true :=
    checkLeakValidPure_of_fetch_mem (pure_sublist (xs := [0x8ca]) hp (by decide)) (by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  obtain ⟨cR, shR, eR, relR, fR⟩ := xyzzExec_of_ctReach relQ5 hctCA hCAP
    (by split <;> decide) (by split <;> decide)
  -- Stack preservation & modular identities at `stP`
  have hstP_64 : stP ⟨64, by decide⟩ = BitVec.ofInt 32 s30.m := by
    rw [hPpres ⟨64, by decide⟩ (by decide), hMpres ⟨64, by decide⟩ (by dsimp; omega)]
    exact stackSet_same st _ _
  have hstP_f : evalSignedStack stP 22 (sgLimbs b) (by omega) = fk := by
    rw [← hst1_f]
    exact evalSignedStack_congr (by omega) fun i hi => by
      rw [hPpres ⟨22 + i, by omega⟩ (by dsimp; omega), hMpres ⟨22 + i, by omega⟩ (by dsimp; omega)]
  have hstP_g : evalSignedStack stP 13 (sgLimbs b) (by omega) = gk := by
    rw [← hst1_g]
    exact evalSignedStack_congr (by omega) fun i hi => by
      rw [hPpres ⟨13 + i, by omega⟩ (by dsimp; omega), hMpres ⟨13 + i, by omega⟩ (by dsimp; omega)]
  have hstP_fNew : evalSignedStack stP 31 (sgLimbs b) (by omega) = fk' := by
    rw [← hfNew]
    exact evalSignedStack_congr (by omega) fun i hi =>
      hPpres ⟨31 + i, by omega⟩ (by dsimp; omega)
  have hstM_40 : stackSlice stM 40 8 (by decide) = stackSlice st 40 8 (by decide) :=
    stackSlice_congr_eq (by decide) fun i hi => by
      rw [hMpres ⟨40 + i, by omega⟩ (by dsimp; omega)]
      exact stackSet_ne st (fun h => by have := congrArg Fin.val h; dsimp at this; omega) _
  have hstM_48 : stackSlice stM 48 8 (by decide) = stackSlice st 48 8 (by decide) :=
    stackSlice_congr_eq (by decide) fun i hi => by
      rw [hMpres ⟨48 + i, by omega⟩ (by dsimp; omega)]
      exact stackSet_ne st (fun h => by have := congrArg Fin.val h; dsimp at this; omega) _
  have hstP_40 : stackSlice stP 40 8 (by decide) = stackSlice st 40 8 (by decide) :=
    (stackSlice_congr_eq (by decide) fun i hi =>
      hPpres ⟨40 + i, by omega⟩ (by dsimp; omega)).trans hstM_40
  have hstP_48 : stackSlice stP 48 8 (by decide) = stackSlice st 48 8 (by decide) :=
    (stackSlice_congr_eq (by decide) fun i hi =>
      hPpres ⟨48 + i, by omega⟩ (by dsimp; omega)).trans hstM_48
  have h8lt : ∀ (s : Fin 65 → BitVec 32) (base : Nat) (h : base + 8 ≤ 65),
      evalWords32 (stackSlice s base 8 h) < 2 ^ 256 := fun s base h => by
    have := evalWords32_lt_pow (stackSlice s base 8 h); rwa [stackSlice_length] at this
  have hdNewMod : (evalWords32 (stackSlice stP 56 8 (by decide)) : Int) % (p256 : Int) =
      (mk'.v * (constE0SgPZz : Int)) % (p256 : Int) := by
    rw [hdNew, hstM_40, hstM_48, huEq, hvEq, hmk']
    exact sg_de_mod_step (h8lt st 40 (by decide)) (h8lt st 48 (by decide))
      h30props.2.2.2.2.2.1 hdMod heMod
  have hstP_top : stM ⟨31 + sgLimbs b, by omega⟩ = stP ⟨31 + sgLimbs b, by omega⟩ :=
    (hPpres ⟨31 + sgLimbs b, by omega⟩ (by dsimp; omega)).symm
  -- Sequence all executions
  have eAll := xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
    (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
    (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
    (xyzz_seq_exec (xyzz_seq_exec eA eB) eC) (xyzz_one_exec eD)) (xyzz_one_exec eE))
    (xyzz_one_exec eF)) eG) (xyzz_one_exec eH)) eJ) (xyzz_one_exec eK)) eL) eM)
    (xyzz_one_exec eN)) eO) eP) (xyzz_one_exec eQ1)) (xyzz_one_exec eQ2))
    (xyzz_one_exec eQ3)) (xyzz_one_exec eQ4)) (xyzz_seq_exec (xyzz_one_exec eQ5) eR)
  have hEx := xyzz_exec_cast eAll (n' := (sgBatchPrefixPcs b).length) (pcs' := sgBatchPrefixPcs b)
    (by
      rw [sgBatchPrefixPcs_length]
      by_cases hlt : b < 10 <;>
        simp only [hlt, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
          p2SgLoadSpecs, fetchPcsOfLeak] <;> omega)
    (by
      by_cases hlt : b < 10 <;>
        simp only [hlt, ↓reduceIte, sgBatchPrefixPcs, blockPcs, p2SgLoadSpecs, fetchPcsOfLeak,
          List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append])
  exact ⟨cR, shR, rQ, stP, _, hEx, relR,
    by simp [rQ, RegFile.get_set_of_ne, hpP .x2 (Or.inr rfl), hMsp],
    by simp [rQ, RegFile.get_set_of_ne, RegFile.get_set_same],
    by simp [rQ, RegFile.get_set_of_ne, RegFile.get_set_same],
    by simp [rQ, RegFile.get_set_of_ne, RegFile.get_set_same],
    by simp [rQ, RegFile.get_set_of_ne, RegFile.get_set_same],
    by simp [rQ, RegFile.get_set_same, hstP_top],
    hm30eq.1, hstP_64, hstP_f, hstP_g, hstP_fNew,
    by rw [hstP_40]; exact hdMod, by rw [hstP_48]; exact heMod, hdNewMod,
    by rw [fR, hoQ5 0 (by decide), hoQ4 0 (by decide), hoQ3 0 (by decide), hoQ2 0 (by decide),
      hoQ1 0 (by decide), fP, fO, hoN 0 (by decide), fM, fL, hoK 0 (by decide), fJ,
      hoH 0 (by decide), fG, hoF 0 (by decide), hoE 0 (by decide), hoD 0 (by decide),
      fC, fB, fA, hf0],
    by rw [fR, hf1Q5],
    by rw [fR, hoQ5 2 (by decide), hoQ4 2 (by decide), hoQ3 2 (by decide), hoQ2 2 (by decide),
      hoQ1 2 (by decide), fP, fO, hoN 2 (by decide), fM, fL, hoK 2 (by decide), fJ,
      hoH 2 (by decide), fG, hoF 2 (by decide), hoE 2 (by decide), hoD 2 (by decide),
      fC, fB, fA],
    by rw [fR, hoQ5 3 (by decide), hoQ4 3 (by decide), hoQ3 3 (by decide), hoQ2 3 (by decide),
      hoQ1 3 (by decide), fP, fO, hoN 3 (by decide), fM, fL, hoK 3 (by decide), fJ,
      hoH 3 (by decide), fG, hoF 3 (by decide), hoE 3 (by decide), hoD 3 (by decide),
      fC, fB, fA]⟩

private theorem sg_batch_suffix_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {g0 b : Nat} {dk fk gk dk' fk' gk' mb : Int} {mk mk' : DivstepMat}
    (hg0 : 0 < g0) (hgLt : g0 < p256) (hb : b < 19)
    (hiter : divstep2Iter (30 * b) 1 (p256 : Int) (g0 : Int) = (dk, fk, gk, mk))
    (hiterN : divstep2Iter (30 * (b + 1)) 1 (p256 : Int) (g0 : Int) = (dk', fk', gk', mk'))
    (hmb : -(2 * mb + 1) = dk)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x8cc)
    (hsp : regs.get .x2 = sgSlotAddr 13)
    (h8 : regs.get .x8 = BitVec.ofInt 32 (mDivstep2N 30 ⟨mb, fk, gk, SwarMat.id⟩).mat.q)
    (h9 : regs.get .x9 = BitVec.ofInt 32 (mDivstep2N 30 ⟨mb, fk, gk, SwarMat.id⟩).mat.r)
    (h13 : regs.get .x13 = BitVec.ofNat 32 (19 - b))
    (h6 : regs.get .x6 = BitVec.ofNat 32 (sgLimbs b))
    (hmSt : st ⟨64, by decide⟩ = BitVec.ofInt 32 (mDivstep2N 30 ⟨mb, fk, gk, SwarMat.id⟩).m)
    (hfSt : evalSignedStack st 22 (sgLimbs b) (by have := sgLimbs_le8 b; omega) = fk)
    (hgSt : evalSignedStack st 13 (sgLimbs b) (by have := sgLimbs_le8 b; omega) = gk)
    (hfNewSt : evalSignedStack st 31 (sgLimbs b) (by have := sgLimbs_le8 b; omega) = fk')
    (hdMod : (evalWords32 (stackSlice st 40 8 (by decide)) : Int) % (p256 : Int) =
      (mk.v * (constE0SgPZz : Int)) % (p256 : Int))
    (heMod : (evalWords32 (stackSlice st 48 8 (by decide)) : Int) % (p256 : Int) =
      (mk.r * (constE0SgPZz : Int)) % (p256 : Int))
    (hdNewMod : (evalWords32 (stackSlice st 56 8 (by decide)) : Int) % (p256 : Int) =
      (mk'.v * (constE0SgPZz : Int)) % (p256 : Int))
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries = []) :
    ∃ c₁ sh₁ regs₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = (sgBatchSuffixPcs b).length →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops (sgBatchSuffixPcs b)) ∧
      XyzzRel c₁ sh₁ regs₁ st₁ 0x890 ∧
      regs₁.get .x2 = sgSlotAddr 13 ∧
      st₁ ⟨64, by decide⟩ = BitVec.ofInt 32 (mDivstep2N 30 ⟨mb, fk, gk, SwarMat.id⟩).m ∧
      evalSignedStack st₁ 22 (sgLimbs (b + 1)) (by have := sgLimbs_le8 (b + 1); omega) = fk' ∧
      evalSignedStack st₁ 13 (sgLimbs (b + 1)) (by have := sgLimbs_le8 (b + 1); omega) = gk' ∧
      (evalWords32 (stackSlice st₁ 40 8 (by decide)) : Int) % (p256 : Int) =
        (mk'.v * (constE0SgPZz : Int)) % (p256 : Int) ∧
      (evalWords32 (stackSlice st₁ 48 8 (by decide)) : Int) % (p256 : Int) =
        (mk'.r * (constE0SgPZz : Int)) % (p256 : Int) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 1).entries = [BitVec.ofNat 32 (20 - (b + 1))] ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 := by
  have hc3 := p2_loop_checks_3; have hp := p2_pcs_pure_loop
  have hnb1 : 1 ≤ sgLimbs b := sgLimbs_pos b
  have hnb8 : sgLimbs b ≤ 8 := sgLimbs_le8 b
  have hbdB := divstep2_round_limb_bound_p256 hg0 hgLt b (by omega) dk fk gk mk hiter
  have hbdN := divstep2_round_limb_bound_p256 hg0 hgLt (b + 1) (by omega) dk' fk' gk' mk' hiterN
  obtain ⟨d30, f30, g30, m30, h30⟩ :
      ∃ d30 f30 g30 m30, divstep2Iter 30 dk fk gk = (d30, f30, g30, m30) :=
    ⟨_, _, _, _, rfl⟩
  have hadd := divstep2Iter_add (30 * b) 30 1 (p256 : Int) (g0 : Int)
    dk fk gk mk d30 f30 g30 m30 hiter h30
  rw [show 30 * b + 30 = 30 * (b + 1) by omega, hiterN] at hadd
  simp only [Prod.mk.injEq] at hadd
  have hmk' : mk' = m30.mul mk := hadd.2.2.2
  rcases hadd with ⟨hdkEq, hfkEq, hgkEq, _⟩
  rw [← hdkEq, ← hfkEq, ← hgkEq] at h30
  have hm30eq := mDivstep2N_eq_divstep2Iter 30 mb fk gk dk' fk' gk' m30 (by rw [hmb]; exact h30)
  have h30props := divstep2Iter_basic_props 30 dk fk gk hbdB.2.2.2.2.2.1 hbdB.2.2.2.2.1
    dk' fk' gk' m30 h30
  have h30app := divstep2Iter_apply_eq 30 dk fk gk hbdB.2.2.2.2.1 dk' fk' gk' m30 h30
  let s30 := mDivstep2N 30 ⟨mb, fk, gk, SwarMat.id⟩
  have hqEq : (BitVec.ofInt 32 s30.mat.q).toInt = m30.q := by
    rw [hm30eq.2.2.2.2.2.1]; exact bv32_ofInt_toInt_of_l1 (by omega)
  have hrEq : (BitVec.ofInt 32 s30.mat.r).toInt = m30.r := by
    rw [hm30eq.2.2.2.2.2.2]; exact bv32_ofInt_toInt_of_l1 (by omega)
  -- `0x8cc, 0x8ce`: push `n`, push `iter'`
  obtain ⟨cA, shA, eA, relA, hf1A, hoA⟩ := xyzz_fifoPush_ex (fid := 1) hc3.1
    (by decide) (by decide) hrel₀ (by simp [hf1, bioFifoDepth])
  obtain ⟨cB, shB, eB, relB, hf1B, hoB⟩ := xyzz_fifoPush_ex (fid := 1) hc3.2.1
    (by decide) (by decide) relA (by simp [hf1A, hf1, bioFifoDepth])
  -- `0x8d0..0x8d2`: `mv a0, sp; jal sg_update_fg` (`dst = 13`)
  have hxD0 : execPureBlock regs st 0x8d0 [(2, ⟨.ADD .x10 .x0 .x2⟩)] =
      some (regs.set .x10 (sgSlotAddr 13), st, [.fetch 0x8d0#32 2]) := by
    simp only [execPureBlock, execPureOp, RegFile.get_x0, BitVec.zero_add, hsp, List.append_nil]
  obtain ⟨cC, shC, eC, relC, fC⟩ := xyzz_setup_and_jal (pc0 := 0x8d0) (pcJal := 0x8d2)
    (tgt := 0xa08) (imm := 310) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc3.2.2.1 (pure_sublist hp (by decide)) hc3.2.2.2.1
    (pure_sublist hp (by decide)) (by decide) relB _ hxD0
  have hggDvd : (2 ^ 30 : Int) ∣
      (BitVec.ofInt 32 s30.mat.q).toInt * evalSignedStack st 22 (sgLimbs b) (by omega) +
      (BitVec.ofInt 32 s30.mat.r).toInt * evalSignedStack st 13 (sgLimbs b) (by omega) := by
    rw [hqEq, hrEq, hfSt, hgSt, h30app.2]; exact Int.dvd_mul_right _ _
  have hggDiv : ((BitVec.ofInt 32 s30.mat.q).toInt * evalSignedStack st 22 (sgLimbs b) (by omega) +
      (BitVec.ofInt 32 s30.mat.r).toInt * evalSignedStack st 13 (sgLimbs b) (by omega)) /
      (2 ^ 30 : Int) = gk' := by
    rw [hqEq, hrEq, hfSt, hgSt, h30app.2, Int.mul_ediv_cancel_left _ (by decide)]
  have hfitGNext : -((2 : Int) ^ (32 * (sgLimbs b + 1) - 1)) ≤ gk' ∧
      gk' < (2 : Int) ^ (32 * (sgLimbs b + 1) - 1) := by
    have hanti : sgLimbs (b + 1) ≤ sgLimbs b := sgLimbs_anti (Nat.le_succ b)
    have hpow : (2 : Int) ^ (32 * (sgLimbs (b + 1) + 1) - 1) ≤
        (2 : Int) ^ (32 * (sgLimbs b + 1) - 1) := int_pow2_mono (by omega)
    exact ⟨by omega, by omega⟩
  obtain ⟨cD, shD, rD, stD, eD, relD, hgNew, _, hDpres, hpD, fD⟩ :=
    sgUpdateFg_exec (dst := 13) (n := sgLimbs b) (raPc := 0x8d4) (u := BitVec.ofInt 32 s30.mat.q)
      (v := BitVec.ofInt 32 s30.mat.r) hnb1 hnb8 (Or.inl rfl) (by decide) (by decide) relC
      (by simp [RegFile.get_set_of_ne, hsp])
      (by simp [RegFile.get_set_of_ne, RegFile.get_set_same])
      (by simp [RegFile.get_set_of_ne, h6])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), h8])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), h9])
      (by simp [RegFile.get_set_same])
      (by rw [hqEq, hrEq]; exact h30props.2.2.2.2.2.2) hggDvd
      (by rw [hggDiv]; exact hfitGNext.1) (by rw [hggDiv]; exact hfitGNext.2)
  rw [hggDiv] at hgNew
  -- `0x8d4..0x8d6`: `addi a0, sp, 0x8c; jal sg_update_de_p` (`dst = 48`)
  have ha48 : sgSlotAddr 13 + (0x8c : Int64).toBitVec.setWidth 32 = sgSlotAddr 48 := by decide
  have hDsp : rD.get .x2 = sgSlotAddr 13 := by
    rw [hpD .x2 (by simp)]; simp [RegFile.get_set_of_ne, hsp]
  have hxD4 : execPureBlock rD stD 0x8d4 [(2, ⟨.ADDI .x10 .x2 (.int64 0x8c)⟩)] =
      some (rD.set .x10 (sgSlotAddr 48), stD, [.fetch 0x8d4#32 2]) := by
    simp only [execPureBlock, execPureOp, hDsp, ha48, List.append_nil]
  obtain ⟨cE, shE, eE, relE, fE⟩ := xyzz_setup_and_jal (pc0 := 0x8d4) (pcJal := 0x8d6)
    (tgt := 0xa7c) (imm := 422) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc3.2.2.2.2.1 (pure_sublist hp (by decide)) hc3.2.2.2.2.2.1
    (pure_sublist hp (by decide)) (by decide) relD _ hxD4
  obtain ⟨cF, shF, rF, stF, eF, relF, heNew, hFpres, hpF, fF⟩ :=
    sgUpdateDeP_exec (dst := 48) (raPc := 0x8d8) (u := BitVec.ofInt 32 s30.mat.q)
      (v := BitVec.ofInt 32 s30.mat.r) (Or.inl rfl) (by decide) (by decide) relE
      (by simp [RegFile.get_set_of_ne, hDsp])
      (by simp [RegFile.get_set_of_ne, RegFile.get_set_same])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hpD .x8 (by simp), RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          h8])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hpD .x9 (by simp), RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          h9])
      (by simp [RegFile.get_set_same])
      (by rw [hqEq, hrEq]; exact h30props.2.2.2.2.2.2)
  -- `0x8d8..0x8e0`: `copy_w(sp+36, sp+72, n+1)`
  have ha22 : sgSlotAddr 13 + (0x24 : Int64).toBitVec.setWidth 32 = sgSlotAddr 22 := by decide
  have ha31 : sgSlotAddr 13 + (0x48 : Int64).toBitVec.setWidth 32 = sgSlotAddr 31 := by decide
  have hFsp : rF.get .x2 = sgSlotAddr 13 := by
    rw [hpF .x2 (Or.inr rfl)]; simp [RegFile.get_set_of_ne, hDsp]
  let rG := (rF.set .x10 (sgSlotAddr 22)).set .x11 (sgSlotAddr 31)
  have hxD8 : execPureBlock rF stF 0x8d8 p2CopyFPre =
      some (rG, stF, [.fetch 0x8d8#32 2, .fetch 0x8da#32 2]) := by
    simp only [p2CopyFPre, execPureBlock, execPureOp, rG, RegFile.get_set_of_ne, hFsp, ha22, ha31,
      ne_eq, reduceCtorEq, not_false_eq_true, List.append_nil, List.cons_append, List.nil_append]
  obtain ⟨cG, shG, eG, relG, fG⟩ := xyzz_exec_pureBlock (pcEnd := 0x8dc) relF
    (by decide) (by decide) (by decide) (by decide) hc3.2.2.2.2.2.2.1
    (pure_sublist hp (by decide)) hxD8
  have hf1G : (shG.fifos.get 1).entries = [BitVec.ofNat 32 (sgLimbs b), BitVec.ofNat 32 (19 - b)] :=
    by
    rw [fG, fF, fE, fD, fC, hf1B, hf1A, hf1, h6, h13]; rfl
  obtain ⟨cH, shH, eH, relH, hf1H, hoH⟩ := xyzz_fifoPop_ex (fid := 1) hc3.2.2.2.2.2.2.2.1
    (by decide) (by decide) (by decide) relG hf1G
  have hadd1 : BitVec.ofNat 32 (sgLimbs b) + (1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (sgLimbs b + 1) := by
    have h1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
    rw [h1, ← BitVec.ofNat_add]
  let rH := rG.set .x12 (BitVec.ofNat 32 (sgLimbs b))
  have hxDE : execPureBlock rH stF 0x8de [(2, ⟨.ADDI .x12 .x12 (.int64 1)⟩)] =
      some (rH.set .x12 (BitVec.ofNat 32 (sgLimbs b + 1)), stF, [.fetch 0x8de#32 2]) := by
    simp only [execPureBlock, execPureOp, List.append_nil]
    have h12 : rH.get .x12 = BitVec.ofNat 32 (sgLimbs b) := RegFile.get_set_same rG (by decide) _
    rw [h12, hadd1]
  obtain ⟨cI, shI, eI, relI, fI⟩ := xyzz_setup_and_jal (pc0 := 0x8de) (pcJal := 0x8e0)
    (tgt := 0x15e) (imm := -1922) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc3.2.2.2.2.2.2.2.2.1 (pure_sublist hp (by decide))
    hc3.2.2.2.2.2.2.2.2.2.1 (pure_sublist hp (by decide)) (by decide) relH _ hxDE
  obtain ⟨cJ, shJ, rJ, eJ, relJ, hpJ, fJ⟩ :=
    copyW_exec (dst := 22) (src := 31) (n := sgLimbs b + 1) (raPc := 0x8e2)
      (by omega) (by omega) (by omega) (Or.inl (by omega)) (by decide) (by decide) relI
      (by simp [rH, rG, RegFile.get_set_of_ne, RegFile.get_set_same, sgSlotAddr])
      (by simp [rH, rG, RegFile.get_set_of_ne, RegFile.get_set_same, sgSlotAddr])
      (by simp [RegFile.get_set_of_ne, RegFile.get_set_same])
      (by simp [RegFile.get_set_same])
  let stJ := stackWriteSlice stF 22 (stackSlice stF 31 (sgLimbs b + 1) (by omega))
  -- `0x8e2..0x8e6`: `copy_w8(sp+108, sp+172)`
  have ha40 : sgSlotAddr 13 + (0x6c : Int64).toBitVec.setWidth 32 = sgSlotAddr 40 := by decide
  have ha56 : sgSlotAddr 13 + (0xac : Int64).toBitVec.setWidth 32 = sgSlotAddr 56 := by decide
  have hJsp : rJ.get .x2 = sgSlotAddr 13 := by
    rw [hpJ .x2 (Or.inl rfl)]; simp [rH, rG, RegFile.get_set_of_ne, hFsp]
  let rK := (rJ.set .x10 (sgSlotAddr 40)).set .x11 (sgSlotAddr 56)
  have hxE2 : execPureBlock rJ stJ 0x8e2 p2CopyDPre =
      some (rK, stJ, [.fetch 0x8e2#32 2, .fetch 0x8e4#32 2]) := by
    simp only [p2CopyDPre, execPureBlock, execPureOp, rK, RegFile.get_set_of_ne, hJsp, ha40, ha56,
      ne_eq, reduceCtorEq, not_false_eq_true, List.append_nil, List.cons_append, List.nil_append]
  obtain ⟨cK, shK, eK, relK, fK⟩ := xyzz_setup_and_jal (pc0 := 0x8e2) (pcJal := 0x8e6)
    (tgt := 0x15c) (imm := -1930) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc3.2.2.2.2.2.2.2.2.2.2.1 (pure_sublist hp (by decide))
    hc3.2.2.2.2.2.2.2.2.2.2.2.1 (pure_sublist hp (by decide)) (by decide) relJ _ hxE2
  obtain ⟨cL, shL, rL, eL, relL, hpL, fL⟩ :=
    copyW8_exec (dst := 40) (src := 56) (raPc := 0x8e8) (by decide) (by decide) (Or.inl (by decide))
      (by decide) (by decide) relK
      (by simp [rK, RegFile.get_set_of_ne, RegFile.get_set_same, sgSlotAddr])
      (by simp [rK, RegFile.get_set_of_ne, RegFile.get_set_same, sgSlotAddr])
      (by simp [RegFile.get_set_same])
  let stL := stackWriteSlice stJ 40 (stackSlice stJ 56 8 (by decide))
  -- `0x8e8`: `j 0x890`
  have hfdE8 := (fetchDecode_of_halfSpecs_head (by decide) (by decide)
    hc3.2.2.2.2.2.2.2.2.2.2.2.2).1
  have hctE8 : CtReach ⟨⟨rL, mkXyzzKgMem stL, {}⟩, Int64.ofNat 0x8e8⟩
      ⟨⟨rL, mkXyzzKgMem stL, {}⟩, Int64.ofNat 0x890⟩ [.fetch 0x8e8#32 2, .jump] :=
    ctReach_cast (ct_step_jal (d := ⟨rL, mkXyzzKgMem stL, {}⟩) (tgt := 0x890)
      (by decide) (by decide) (by decide) hfdE8 (by decide))
      rfl (by simp [RegFile.set_x0]) rfl
  have hE8P : checkLeakValidPure [.fetch 0x8e8#32 2, .jump] = true :=
    checkLeakValidPure_of_fetch_mem (pure_sublist (xs := [0x8e8]) hp (by decide)) (by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  obtain ⟨cM, shM, eM, relM, fM⟩ := xyzzExec_of_ctReach relL hctE8 hE8P (by decide) (by decide)
  -- Verify post-state stack values at `stL`
  have hstL_64 : stL ⟨64, by decide⟩ = BitVec.ofInt 32 s30.m := by
    dsimp only [stL, stJ]; unfold stackWriteSlice
    simp only [stackSlice_length, show ¬ (40 ≤ 64 ∧ 64 < 40 + 8) by decide,
      show ¬ (22 ≤ 64 ∧ 64 < 22 + (sgLimbs b + 1)) by omega, ↓reduceDIte]
    rw [hFpres ⟨64, by decide⟩ (by decide), hDpres ⟨64, by decide⟩ (by dsimp; omega), hmSt]
  have hstL_fBig : evalSignedStack stL 22 (sgLimbs b) (by omega) = fk' := by
    rw [← hfNewSt]
    have h1 : evalSignedStack stL 22 (sgLimbs b) (by omega) =
        evalSignedStack stF 31 (sgLimbs b) (by omega) := by
      unfold evalSignedStack
      have hget : ∀ i : Nat, (hi : i ≤ sgLimbs b) →
          stL ⟨22 + i, by omega⟩ = stF ⟨31 + i, by omega⟩ := fun i hi => by
        dsimp only [stL, stJ]; unfold stackWriteSlice
        simp only [stackSlice_length, show ¬ (40 ≤ 22 + i ∧ 22 + i < 40 + 8) by omega,
          show 22 ≤ 22 + i ∧ 22 + i < 22 + (sgLimbs b + 1) by omega, and_self, ↓reduceDIte]
        rw [stackSlice_getElem _ _ _ _ (by omega)]
        exact congrArg stF (Fin.ext (by dsimp; omega))
      have hsl : stackSlice stL 22 (sgLimbs b) (by omega) =
          stackSlice stF 31 (sgLimbs b) (by omega) := by
        apply List.ext_getElem (by simp [stackSlice_length])
        intro i hi _; rw [stackSlice_length] at hi
        rw [stackSlice_getElem _ _ _ _ hi, stackSlice_getElem _ _ _ _ hi]
        exact hget i (by omega)
      rw [hsl, hget (sgLimbs b) (Nat.le_refl _)]
    rw [h1]
    exact evalSignedStack_congr (by omega) fun i hi => by
      rw [hFpres ⟨31 + i, by omega⟩ (by dsimp; omega), hDpres ⟨31 + i, by omega⟩ (by dsimp; omega)]
  have hstL_f : evalSignedStack stL 22 (sgLimbs (b + 1))
      (by have := sgLimbs_le8 (b + 1); omega) = fk' :=
    evalSignedStack_trunc (sgLimbs_anti (Nat.le_succ b)) (by omega) hstL_fBig hbdN.1 hbdN.2.1
  have hstL_gBig : evalSignedStack stL 13 (sgLimbs b) (by omega) = gk' := by
    rw [← hgNew]
    exact evalSignedStack_congr (by omega) fun i hi => by
      dsimp only [stL, stJ]; unfold stackWriteSlice
      simp only [stackSlice_length, show ¬ (40 ≤ 13 + i ∧ 13 + i < 40 + 8) by omega,
        show ¬ (22 ≤ 13 + i ∧ 13 + i < 22 + (sgLimbs b + 1)) by omega, ↓reduceDIte]
      exact hFpres ⟨13 + i, by omega⟩ (by dsimp; omega)
  have hstL_g : evalSignedStack stL 13 (sgLimbs (b + 1))
      (by have := sgLimbs_le8 (b + 1); omega) = gk' :=
    evalSignedStack_trunc (sgLimbs_anti (Nat.le_succ b))
      (by omega) hstL_gBig hbdN.2.2.1 hbdN.2.2.2.1
  have hstL_40 : stackSlice stL 40 8 (by decide) = stackSlice st 56 8 (by decide) := by
    have h1 : stackSlice stL 40 8 (by decide) = stackSlice stJ 56 8 (by decide) :=
      stackSlice_writeSlice_same stJ 40 8 _ (by decide) (stackSlice_length ..)
    rw [h1]
    exact stackSlice_congr_eq (by decide) fun i hi => by
      dsimp only [stJ]; unfold stackWriteSlice
      simp only [stackSlice_length, show ¬ (22 ≤ 56 + i ∧ 56 + i < 22 + (sgLimbs b + 1)) by omega,
        ↓reduceDIte]
      rw [hFpres ⟨56 + i, by omega⟩ (by dsimp; omega), hDpres ⟨56 + i, by omega⟩ (by dsimp; omega)]
  have hstD_40 : stackSlice stD 40 8 (by decide) = stackSlice st 40 8 (by decide) :=
    stackSlice_congr_eq (by decide) fun i hi => hDpres ⟨40 + i, by omega⟩ (by dsimp; omega)
  have hstD_48 : stackSlice stD 48 8 (by decide) = stackSlice st 48 8 (by decide) :=
    stackSlice_congr_eq (by decide) fun i hi => hDpres ⟨48 + i, by omega⟩ (by dsimp; omega)
  have hstL_48 : stackSlice stL 48 8 (by decide) = stackSlice stF 48 8 (by decide) :=
    stackSlice_congr_eq (by decide) fun i hi => by
      dsimp only [stL, stJ]; unfold stackWriteSlice
      simp only [stackSlice_length, show ¬ (40 ≤ 48 + i ∧ 48 + i < 40 + 8) by omega,
        show ¬ (22 ≤ 48 + i ∧ 48 + i < 22 + (sgLimbs b + 1)) by omega, ↓reduceDIte]
  have h8lt : ∀ (s : Fin 65 → BitVec 32) (base : Nat) (h : base + 8 ≤ 65),
      evalWords32 (stackSlice s base 8 h) < 2 ^ 256 := fun s base h => by
    have := evalWords32_lt_pow (stackSlice s base 8 h); rwa [stackSlice_length] at this
  have hstL_48Mod : (evalWords32 (stackSlice stL 48 8 (by decide)) : Int) % (p256 : Int) =
      (mk'.r * (constE0SgPZz : Int)) % (p256 : Int) := by
    rw [hstL_48, heNew, hstD_40, hstD_48, hqEq, hrEq, hmk']
    exact sg_de_mod_step (h8lt st 40 (by decide)) (h8lt st 48 (by decide))
      h30props.2.2.2.2.2.2 hdMod heMod
  have eAll := xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
    (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
    (xyzz_one_exec eA) (xyzz_one_exec eB)) eC) eD) eE) eF) eG) (xyzz_one_exec eH)) eI) eJ)
    eK) (xyzz_seq_exec eL eM)
  have hEx := xyzz_exec_cast eAll (n' := (sgBatchSuffixPcs b).length) (pcs' := sgBatchSuffixPcs b)
    (by
      rw [sgBatchSuffixPcs_length]
      simp only [List.length_cons, List.length_nil, p2CopyFPre, p2CopyDPre, fetchPcsOfLeak]
      omega)
    (by
      simp only [sgBatchSuffixPcs, blockPcs, p2CopyFPre, p2CopyDPre, fetchPcsOfLeak,
        List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append])
  exact ⟨cM, shM, rL, stL, _, hEx, relM,
    by rw [hpL .x2 (Or.inl rfl)]; simp [rK, RegFile.get_set_of_ne, hJsp],
    hstL_64, hstL_f, hstL_g, by rw [hstL_40]; exact hdNewMod, hstL_48Mod,
    by rw [fM, fL, fK, fJ, fI, hoH 0 (by decide), fG, fF, fE, fD, fC, hoB 0 (by decide),
      hoA 0 (by decide), hf0],
    by rw [fM, fL, fK, fJ, fI, hf1H, show 19 - b = 20 - (b + 1) by omega],
    by rw [fM, fL, fK, fJ, fI, hoH 2 (by decide), fG, fF, fE, fD, fC, hoB 2 (by decide),
      hoA 2 (by decide)],
    by rw [fM, fL, fK, fJ, fI, hoH 3 (by decide), fG, fF, fE, fD, fC, hoB 3 (by decide),
      hoA 3 (by decide)]⟩

/-- Complete 20-batch (600-divstep) SafeGCD loop (`0x890 -> 0x8ea`, 48,981 steps). -/
theorem p2_sg_loop_exec {g0 : Nat} (hg0 : 0 < g0) (hgLt : g0 < p256) :
    ∀ (rem : Nat), 1 ≤ rem → rem ≤ 20 →
      ∀ {c₀ : BioCoreState} {sh₀ : BioSharedState}
        {regs : RegFile 32} {st : Fin 65 → BitVec 32}
        {dk fk gk mb : Int} {mk : DivstepMat},
        divstep2Iter (30 * (20 - rem)) 1 (p256 : Int) (g0 : Int) = (dk, fk, gk, mk) →
        -(2 * mb + 1) = dk →
        XyzzRel c₀ sh₀ regs st 0x890 →
        regs.get .x2 = sgSlotAddr 13 →
        st ⟨64, by decide⟩ = BitVec.ofInt 32 mb →
        evalSignedStack st 22 (sgLimbs (20 - rem)) (by have := sgLimbs_le8 (20 - rem); omega) = fk →
        evalSignedStack st 13 (sgLimbs (20 - rem)) (by have := sgLimbs_le8 (20 - rem); omega) = gk →
        (evalWords32 (stackSlice st 40 8 (by decide)) : Int) % (p256 : Int) =
          (mk.v * (constE0SgPZz : Int)) % (p256 : Int) →
        (evalWords32 (stackSlice st 48 8 (by decide)) : Int) % (p256 : Int) =
          (mk.r * (constE0SgPZz : Int)) % (p256 : Int) →
        (sh₀.fifos.get 0).entries = [] →
        (sh₀.fifos.get 1).entries = [BitVec.ofNat 32 rem] →
        ∀ d600 f600 g600 m600,
          divstep2Iter safeGcdSteps600 1 (p256 : Int) (g0 : Int) = (d600, f600, g600, m600) →
          ∃ c₁ sh₁ regs₁ st₁ ops,
            (∀ clks : List (BitVec 30), clks.length = (sgLoopFromPcs (20 - rem) rem).length →
              XyzzExec c₀ sh₀ clks c₁ sh₁ ops (sgLoopFromPcs (20 - rem) rem)) ∧
            XyzzRel c₁ sh₁ regs₁ st₁ 0x8ea ∧
            regs₁.get .x2 = sgSlotAddr 13 ∧
            regs₁.get .x15 = st₁ ⟨34, by decide⟩ ∧
            evalSignedStack st₁ 31 3 (by decide) = f600 ∧
            (evalWords32 (stackSlice st₁ 56 8 (by decide)) : Int) % (p256 : Int) =
              (m600.v * (constE0SgPZz : Int)) % (p256 : Int) ∧
            (sh₁.fifos.get 0).entries = [] ∧
            (sh₁.fifos.get 1).entries = [] ∧
            sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧
            sh₁.fifos.get 3 = sh₀.fifos.get 3 := by
  intro rem
  induction rem with
  | zero => intro h1; omega
  | succ r ih =>
    intro h1 hle c₀ sh₀ regs st dk fk gk mb mk hiter hmb hrel₀ hsp hmSt hfSt hgSt hdMod heMod
      hf0 hf1 d600 f600 g600 m600 h600
    let b := 20 - (r + 1)
    have hb20 : b < 20 := by omega
    have hremEq : 20 - b = r + 1 := by omega
    obtain ⟨dk', fk', gk', mk', hiterN⟩ :
        ∃ dk' fk' gk' mk', divstep2Iter (30 * (b + 1)) 1 (p256 : Int) (g0 : Int) = (dk', fk', gk',
          mk') :=
      ⟨_, _, _, _, rfl⟩
    obtain ⟨c1, sh1, r1, st1, _, e1, rel1, sp1, h8_1, h9_1, h13_1, h6_1, h15_1, hmb1, hm1,
      hf1s, hg1s, hfNew1, hdMod1, heMod1, hdNewMod1, f0_1, f1_1, f2_1, f3_1⟩ :=
      sg_batch_prefix_exec hg0 hgLt hb20 hiter hmb hrel₀ hsp hmSt hfSt hgSt hdMod heMod
        hf0 (hremEq.symm ▸ hf1) dk' fk' gk' mk' hiterN
    cases r with
    | zero =>
      have hb19 : b = 19 := by omega
      have h600eq : 30 * (b + 1) = safeGcdSteps600 := by unfold safeGcdSteps600; omega
      have hsg19 : sgLimbs b = 3 := by rw [hb19]; rfl
      have hnot19 : ¬ b < 19 := by omega
      simp only [hnot19, ↓reduceIte] at rel1
      rw [h600eq, h600, Prod.mk.injEq] at hiterN
      rcases hiterN with ⟨rfl, rfl, rfl, rfl⟩
      have hPcs : sgLoopFromPcs b 1 = sgBatchPrefixPcs b := by
        simp [sgLoopFromPcs, sgBatchPcs, hnot19]
      rw [hPcs]
      refine ⟨c1, sh1, r1, st1, _, e1, rel1, sp1, ?_, ?_, hdNewMod1, f0_1, f1_1, f2_1, f3_1⟩
      · rw [h15_1]; exact congrArg st1 (Fin.ext (by dsimp; omega))
      · have hEq : ∀ (n : Nat) (hn : n = 3) (h1 : 31 + n < 65),
            evalSignedStack st1 31 n h1 = evalSignedStack st1 31 3 (by decide) := by
          intro n hn h1; subst hn; rfl
        rw [← hEq (sgLimbs b) hsg19 (by omega)]; exact hfNew1
    | succ r' =>
      have hb19 : b < 19 := by omega
      simp only [hb19, ↓reduceIte] at rel1
      obtain ⟨c2, sh2, r2, st2, _, e2, rel2, sp2, hm2, hf2s, hg2s, hdMod2, heMod2,
        f0_2, f1_2, f2_2, f3_2⟩ :=
        sg_batch_suffix_exec hg0 hgLt hb19 hiter hiterN hmb rel1 sp1 h8_1 h9_1 h13_1 h6_1 hm1
          hf1s hg1s hfNew1 hdMod1 heMod1 hdNewMod1 f0_1 f1_1
      have hbSucc : 20 - (r' + 1) = b + 1 := by omega
      have hEvCast : ∀ (base a c : Nat) (hab : a = c) (ha : base + sgLimbs a < 65)
          (hc : base + sgLimbs c < 65),
          evalSignedStack st2 base (sgLimbs a) ha = evalSignedStack st2 base (sgLimbs c) hc := by
        rintro base a _ rfl _ _; rfl
      obtain ⟨c3, sh3, r3, st3, _, e3, rel3, sp3, h15_3, hf600, hd600, f0_3, f1_3, f2_3, f3_3⟩ :=
        ih (by omega) (by omega)
          (hbSucc.symm ▸ hiterN) hmb1 rel2 sp2 hm2
          ((hEvCast 22 _ _ hbSucc _ _).trans hf2s) ((hEvCast 13 _ _ hbSucc _ _).trans hg2s)
          hdMod2 heMod2 f0_2
          (by rw [show 20 - (b + 1) = r' + 1 by omega] at f1_2; exact f1_2)
          d600 f600 g600 m600 h600
      rw [hbSucc] at e3
      have eAll := xyzz_seq_exec (xyzz_seq_exec e1 e2) e3
      have hPcs : (sgBatchPrefixPcs b ++ sgBatchSuffixPcs b) ++ sgLoopFromPcs (b + 1) (r' + 1) =
          sgLoopFromPcs b (r' + 2) := by
        simp only [sgLoopFromPcs, sgBatchPcs, hb19, ↓reduceIte]
      have hEx := xyzz_exec_cast eAll (n' := (sgLoopFromPcs b (r' + 2)).length)
        (pcs' := sgLoopFromPcs b (r' + 2))
        (by rw [← hPcs, List.length_append, List.length_append]) hPcs
      exact ⟨c3, sh3, r3, st3, _, hEx, rel3, sp3, h15_3, hf600, hd600, f0_3, f1_3,
        f2_3.trans (f2_2.trans f2_1), f3_3.trans (f3_2.trans f3_1)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
