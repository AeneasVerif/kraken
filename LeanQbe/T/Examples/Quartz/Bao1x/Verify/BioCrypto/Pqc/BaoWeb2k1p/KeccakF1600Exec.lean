/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakAuxExec
import Kraken.OmniSemantics

/-!
# Relocatable 24-Round `keccak_f1600` Proof (`Pqc.BaoWeb2k1p.KeccakF1600Exec`)

Proves once parametrically over arbitrary aligned `subrBase` directly on
`Kraken.RISCV.CTByteSem` (`CtProfile.bao1x`) + `Kraken.SeparationMem`:
- **`keccakF1600_ct`** (`sharedCoreImg`, `+0x0f4..+0x6e8`):
  verifies all 543 instructions of `.Lk_round` via an O(1) halfword-stream symbolic `SymBV32`
  evaluator checked by kernel `decide` (`<= std3`), iterates 24 rounds via ping-pong stack buffers
  `stk[8..57]` / `stk[60..109]`, and proves exact equivalence to
  `encodeCompState (keccakF1600 st)` with a 100% secret-independent `LeakTrace 32` while preserving
  `ra, sp, s0, s1` and all stack slots outside `stk[8..114]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Fast Word-Slice & O(1) Halfword-Stream Fetch Bridge -/

/-- 16-stride `take` (`N/16` recursion depth) matching `List.take`. -/
noncomputable def takeWords16 : Nat → List (BitVec 32) → List (BitVec 32)
  | 0, _ => []
  | n + 16, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 ::
      a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: rest =>
    a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 ::
    a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: takeWords16 n rest
  | _, [] => []
  | n + 1, w :: rest => w :: takeWords16 n rest

theorem takeWords16_eq (n : Nat) (ws : List (BitVec 32)) : takeWords16 n ws = ws.take n := by
  fun_induction takeWords16 n ws with
  | case1 => rfl
  | case2 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 rest ih =>
    simpa [List.take] using ih
  | case3 => simp
  | case4 n w rest _ ih => simpa [List.take] using ih

/-- 8-stride `wordsToHalfwords` (`N/8` recursion depth) matching `ImageData.wordsToHalfwords`. -/
noncomputable def wordsToHalfs8 : List (BitVec 32) → List (BitVec 16)
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
    a0.extractLsb' 0 16 :: a0.extractLsb' 16 16 :: a1.extractLsb' 0 16 :: a1.extractLsb' 16 16 ::
    a2.extractLsb' 0 16 :: a2.extractLsb' 16 16 :: a3.extractLsb' 0 16 :: a3.extractLsb' 16 16 ::
    a4.extractLsb' 0 16 :: a4.extractLsb' 16 16 :: a5.extractLsb' 0 16 :: a5.extractLsb' 16 16 ::
    a6.extractLsb' 0 16 :: a6.extractLsb' 16 16 :: a7.extractLsb' 0 16 :: a7.extractLsb' 16 16 ::
    wordsToHalfs8 rest
  | [] => []
  | w :: rest => w.extractLsb' 0 16 :: w.extractLsb' 16 16 :: wordsToHalfs8 rest

theorem wordsToHalfs8_eq (ws : List (BitVec 32)) :
    wordsToHalfs8 ws = wordsToHalfwords ws := by
  have h1 : ∀ w : BitVec 32, word32ToHalfwords w =
      [w.extractLsb' 0 16, w.extractLsb' 16 16] := fun _ => rfl
  fun_induction wordsToHalfs8 ws with
  | case1 a0 a1 a2 a3 a4 a5 a6 a7 rest ih =>
    simp only [wordsToHalfwords, List.map_cons, List.flatten_cons, h1, List.cons_append,
      List.nil_append, ih]
  | case2 => rfl
  | case3 w rest _ ih =>
    simp only [wordsToHalfwords, List.map_cons, List.flatten_cons, h1, List.cons_append,
      List.nil_append, ih]

theorem wordsToHalfwords_length (ws : List (BitVec 32)) :
    (wordsToHalfwords ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    unfold wordsToHalfwords
    simp only [List.map_cons, List.flatten_cons, List.length_append, word32ToHalfwords,
      List.length_cons, List.length_nil]
    change 2 + (wordsToHalfwords rest).length = 2 * (rest.length + 1)
    omega

private theorem byteAt_wordsToByteArray (ws : List (BitVec 32)) (hfit : 4 * ws.length ≤ 0x1000)
    (i : Nat) (hi : i < 4 * ws.length) :
    (byteAt (wordsToByteArray ws) i).toBitVec =
      (ws[i / 4]'(by omega)).extractLsb' (8 * (i % 4)) 8 := by
  have hsplit : ws = ws.take (i / 4) ++ [ws[i / 4]'(by omega)] ++ ws.drop (i / 4 + 1) := by
    have h1 := (List.take_append_drop (i / 4) ws).symm
    have h2 : ws.drop (i / 4) = (ws[i / 4]'(by omega)) :: ws.drop (i / 4 + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [h2] at h1; simp
  have hpreLen : (ws.take (i / 4)).length = i / 4 := by simp; omega
  have hdropLen : (ws.drop (i / 4 + 1)).length = ws.length - (i / 4 + 1) := List.length_drop ..
  have hsub := subImageAt_words_slice (ws.take (i / 4)) [ws[i / 4]'(by omega)]
    (ws.drop (i / 4 + 1)) (by rw [hpreLen, hdropLen, List.length_singleton]; omega)
  have hsubB := hsub.2.2.2 (i % 4) (by rw [wordsToByteArray_size]; simp; omega)
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero, hpreLen] at hsubB
  have hMod : 4 * (i / 4) % 2 ^ 32 + i % 4 = i := by
    rw [Nat.mod_eq_of_lt (by omega : 4 * (i / 4) < 2 ^ 32)]; omega
  rw [← hsplit, hMod] at hsubB
  rw [hsubB]
  have h4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases h4 with hm | hm | hm | hm <;> (rw [hm]; rfl)

private theorem readU16LE_wordsToByteArray (ws : List (BitVec 32)) (hfit : 4 * ws.length ≤ 0x1000)
    (k : Nat) (hk : k < 2 * ws.length) :
    readU16LE (wordsToByteArray ws) (2 * k) =
      (wordsToHalfwords ws)[k]'(by rw [wordsToHalfwords_length]; exact hk) := by
  have hhalf : (wordsToHalfwords ws)[k]'(by rw [wordsToHalfwords_length]; exact hk) =
      (ws[k / 2]'(by omega)).extractLsb' (16 * (k % 2)) 16 := by
    induction ws generalizing k with
    | nil => simp at hk
    | cons w rest ih =>
      have hcons : wordsToHalfwords (w :: rest) =
          w.extractLsb' 0 16 :: w.extractLsb' 16 16 :: wordsToHalfwords rest := rfl
      cases k with
      | zero => rfl
      | succ k1 =>
        cases k1 with
        | zero => rfl
        | succ k2 =>
          have hk' : k2 < 2 * rest.length := by simp at hk; omega
          have hstep := ih (by simp at hfit; omega) k2 hk'
          have hdiv : (k2 + 1 + 1) / 2 = k2 / 2 + 1 := by omega
          have hmod : (k2 + 1 + 1) % 2 = k2 % 2 := by omega
          simp only [hcons, List.getElem_cons_succ, hstep]
          have hidx : (w :: rest)[(k2 + 1 + 1) / 2]'(by simp at hk ⊢; omega) =
              rest[k2 / 2]'(by omega) := by simp [hdiv]
          rw [hidx, hmod]
  have hb0 := byteAt_wordsToByteArray ws hfit (2 * k) (by omega)
  have hb1 := byteAt_wordsToByteArray ws hfit (2 * k + 1) (by omega)
  rw [hhalf]; unfold readU16LE; rw [hb0, hb1]
  have hdiv0 : (2 * k) / 4 = k / 2 := by omega
  have hdiv1 : (2 * k + 1) / 4 = k / 2 := by omega
  simp only [hdiv0, hdiv1]
  have hpar : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hpar with hp | hp
  · have hm0 : (2 * k) % 4 = 0 := by omega
    have hm1 : (2 * k + 1) % 4 = 1 := by omega
    rw [hm0, hm1, hp]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
    by_cases h8 : j < 8
    · simp [h8]
    · simp [h8, show j - 8 < 8 by omega, show 8 + (j - 8) = j by omega]
  · have hm0 : (2 * k) % 4 = 2 := by omega
    have hm1 : (2 * k + 1) % 4 = 3 := by omega
    rw [hm0, hm1, hp]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
    by_cases h8 : j < 8
    · simp [h8]
    · simp [h8, show j - 8 < 8 by omega, show 24 + (j - 8) = 16 + j by omega]

private theorem readU32LE_eq_u16_append (img : ByteArray) (off : Nat) :
    readU32LE img off = readU16LE img (off + 2) ++ readU16LE img off := by
  unfold readU32LE readU16LE
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_append, show off + 2 + 1 = off + 3 by omega]
  by_cases h8 : j < 8
  · simp [h8, show j < 16 by omega, show ¬ (24 ≤ j) by omega]
  · by_cases h16 : j < 16
    · simp [h8, h16, show ¬ (24 ≤ j) by omega]
    · by_cases h24 : j < 24
      · simp [h16, h24, show j - 16 < 8 by omega]
      · simp [h16, h24, show ¬ (j - 16 < 8) by omega, show j - 16 - 8 = j - 24 by omega]

/-- O(1) head-of-stream RV32IMC decoder directly on `List (BitVec 16)`. -/
noncomputable def fetchHalfStream :
    List (BitVec 16) → Option (Nat × Instr × List (BitVec 16))
  | lo16 :: rest =>
    if lo16.extractLsb' 0 2 == 3#2 then
      match rest with
      | hi16 :: rest2 =>
        match decode32 Config.rv32imc.xlen (hi16 ++ lo16) with
        | some ins => some (4, ins, rest2)
        | none => none
      | [] => none
    else
      match decode16 Config.rv32imc.xlen lo16 with
      | some ins => some (2, ins, rest)
      | none => none
  | [] => none

theorem fetchHalfStream_sound {ws : List (BitVec 32)} {k sz : Nat} {ins : Instr}
    {rest : List (BitVec 16)} (hfit : 4 * ws.length ≤ 0x1000)
    (hf : fetchHalfStream ((wordsToHalfwords ws).drop k) = some (sz, ins, rest)) :
    2 * k < (wordsToByteArray ws).size ∧
    fetchAtOff (wordsToByteArray ws) (2 * k) = some (sz, ins) ∧
    rest = (wordsToHalfwords ws).drop (k + sz / 2) := by
  have hlenH : (wordsToHalfwords ws).length = 2 * ws.length := wordsToHalfwords_length ws
  have hsz : (wordsToByteArray ws).size = 4 * ws.length := wordsToByteArray_size ws
  cases hdrop : (wordsToHalfwords ws).drop k with
  | nil => rw [hdrop] at hf; cases hf
  | cons lo16 tl =>
    rw [hdrop] at hf
    have hk : k < 2 * ws.length := by
      have hne : (wordsToHalfwords ws).drop k ≠ [] := by rw [hdrop]; simp
      have hlt : k < (wordsToHalfwords ws).length :=
        Nat.lt_of_not_le fun hge => hne (List.drop_eq_nil_of_le hge)
      omega
    have hcons0 : (wordsToHalfwords ws).drop k =
        ((wordsToHalfwords ws)[k]'(by omega)) :: (wordsToHalfwords ws).drop (k + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hdrop] at hcons0; injection hcons0 with hlo htl
    have h16 : readU16LE (wordsToByteArray ws) (2 * k) = lo16 :=
      (readU16LE_wordsToByteArray ws hfit k hk).trans hlo.symm
    have hpcIn : pcInImage 0#32 (wordsToByteArray ws).size (Int64.ofNat (2 * k)) := by
      have hn : (Int64.ofNat (2 * k)).toUInt64.toNat = 2 * k := by
        simp only [Int64.ofNat, UInt64.toNat, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by simp; omega, by rw [hn]; simp, by rw [hn, hsz]; simp; omega⟩
    have hnNat : (Int64.ofNat (2 * k)).toUInt64.toNat = 2 * k := by
      simp only [Int64.ofNat, UInt64.toNat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    dsimp only [fetchHalfStream] at hf
    by_cases h32 : (lo16.extractLsb' 0 2 == 3#2) = true
    · rw [ite_eq_left h32] at hf
      cases tl with
      | nil => cases hf
      | cons hi16 rest2 =>
        dsimp only at hf
        have hk1 : k + 1 < 2 * ws.length := by
          have hne : (wordsToHalfwords ws).drop (k + 1) ≠ [] := by rw [← htl]; simp
          have hlt : k + 1 < (wordsToHalfwords ws).length :=
            Nat.lt_of_not_le fun hge => hne (List.drop_eq_nil_of_le hge)
          omega
        have hcons1 : (wordsToHalfwords ws).drop (k + 1) =
            ((wordsToHalfwords ws)[k + 1]'(by omega)) :: (wordsToHalfwords ws).drop (k + 2) :=
          List.drop_eq_getElem_cons (by omega)
        rw [← htl] at hcons1; injection hcons1 with hhi hrest2
        have h32eq : readU32LE (wordsToByteArray ws) (2 * k) = hi16 ++ lo16 := by
          rw [readU32LE_eq_u16_append, h16, show 2 * k + 2 = 2 * (k + 1) by omega,
            readU16LE_wordsToByteArray ws hfit (k + 1) hk1, hhi]
        cases hd32 : decode32 Config.rv32imc.xlen (hi16 ++ lo16) with
        | none => rw [hd32] at hf; cases hf
        | some ins' =>
          rw [hd32] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf
          rcases hf with ⟨rfl, rfl, rfl⟩
          refine ⟨by omega, ?_, hrest2⟩
          unfold fetchAtOff fetchDecode
          rw [ite_eq_left hpcIn]
          simp only [hnNat, Config.rv32imc, Config.ialign, Config.hasExt32,
            BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero, hsz, show 2 * k % 2 = 0 by omega,
            show 2 * k + 2 ≤ 4 * ws.length by omega, show 2 * k + 4 ≤ 4 * ws.length by omega,
            ↓reduceIte, h16, h32, h32eq, hd32]
          rfl
    · rw [ite_eq_right h32] at hf
      cases hd16 : decode16 Config.rv32imc.xlen lo16 with
      | none => rw [hd16] at hf; cases hf
      | some ins' =>
        rw [hd16] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf
        rcases hf with ⟨rfl, rfl, rfl⟩
        refine ⟨by omega, ?_, htl⟩
        unfold fetchAtOff fetchDecode
        rw [ite_eq_left hpcIn]
        simp only [hnNat, Config.rv32imc, Config.ialign,
          BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero, hsz, show 2 * k % 2 = 0 by omega,
          show 2 * k + 2 ≤ 4 * ws.length by omega, ↓reduceIte, h16, h32,
          Bool.false_eq_true, hd16]

/-- Small sub-images of `keccak_f1600`: prologue (`7` words), round body (`369` words),
branch+epilogue (`5` words). -/
noncomputable def kProImg : ByteArray := sliceFast sharedCoreWords 3 13 7
noncomputable def kRoundWords : List (BitVec 32) :=
  takeWords16 369 ((dropWords16 4 sharedCoreWords).drop 4)
noncomputable def kRoundImg : ByteArray := wordsToByteArray kRoundWords
noncomputable def kEpiImg : ByteArray := sliceFast sharedCoreWords 27 5 5

theorem kRoundWords_eq : kRoundWords = (sharedCoreWords.drop 68).take 369 := by
  unfold kRoundWords; rw [takeWords16_eq, dropWords16_eq_drop, List.drop_drop]

theorem kRoundWords_len : kRoundWords.length = 369 := by
  rw [kRoundWords_eq, List.length_take, List.length_drop, sharedCoreWords_len]; decide

theorem subImageAt_kPro (subrBase : BitVec 32) (hfit : subrBase.toNat + 1768 ≤ 0x1000) :
    SubImageAt sharedCoreImg kProImg subrBase (subrBase + 0x0f4#32) := by
  have h := subImageAt_sliceFast sharedCoreWords subrBase 3 13 7
    (by rw [sharedCoreWords_len]; omega) (by rw [sharedCoreWords_len]; decide)
  simpa [sharedCoreImg, kProImg] using h

theorem subImageAt_kRound (subrBase : BitVec 32) (hfit : subrBase.toNat + 1768 ≤ 0x1000) :
    SubImageAt sharedCoreImg kRoundImg subrBase (subrBase + 0x110#32) := by
  have h := subImageAt_sliceWords sharedCoreWords subrBase 68 369
    (by rw [sharedCoreWords_len]; omega) (by rw [sharedCoreWords_len]; decide)
  simpa [sharedCoreImg, kRoundImg, kRoundWords_eq] using h

theorem subImageAt_kEpi (subrBase : BitVec 32) (hfit : subrBase.toNat + 1768 ≤ 0x1000) :
    SubImageAt sharedCoreImg kEpiImg subrBase (subrBase + 0x6d4#32) := by
  have h := subImageAt_sliceFast sharedCoreWords subrBase 27 5 5
    (by rw [sharedCoreWords_len]; omega) (by rw [sharedCoreWords_len]; decide)
  simpa [sharedCoreImg, kEpiImg] using h

/-- Stack slice `[off, off+25)` holds even halves and `[off+25, off+50)` holds odd halves of `s`. -/
structure HasBiBuf (stk : List (BitVec 32)) (off : Nat) (s : BiState) : Prop where
  stkLen : stk.length = 244
  offOk : off + 50 ≤ 244
  evenOk : ∀ i : Fin 25, stk[off + i.val]'(by rw [stkLen]; omega) = s.1 i
  oddOk : ∀ i : Fin 25, stk[off + 25 + i.val]'(by rw [stkLen]; omega) = s.2 i

/-! ## 2. Reflective Symbolic `SymBV32` Round Checker -/

inductive SymBV32 where
  | lane (odd : Bool) (idx : Fin 25) | rc (odd : Bool) | rcNext | lit (v : BitVec 32)
  | xor (a b : SymBV32) | and (a b : SymBV32) | or (a b : SymBV32) | add (a b : SymBV32)
  | shl (a : SymBV32) (s : Nat) | shr (a : SymBV32) (s : Nat) | rotl (a : SymBV32) (s : Nat)
  deriving DecidableEq

noncomputable def SymBV32.eval (s : BiState) (rcE rcO rcN : BitVec 32) : SymBV32 → BitVec 32
  | .lane false i => s.1 i
  | .lane true i => s.2 i
  | .rc false => rcE
  | .rc true => rcO
  | .rcNext => rcN
  | .lit v => v
  | .xor a b => a.eval s rcE rcO rcN ^^^ b.eval s rcE rcO rcN
  | .and a b => a.eval s rcE rcO rcN &&& b.eval s rcE rcO rcN
  | .or a b => a.eval s rcE rcO rcN ||| b.eval s rcE rcO rcN
  | .add a b => a.eval s rcE rcO rcN + b.eval s rcE rcO rcN
  | .shl a k => a.eval s rcE rcO rcN <<< k
  | .shr a k => a.eval s rcE rcO rcN >>> k
  | .rotl a k => rotl32 (a.eval s rcE rcO rcN) k

noncomputable def SymBV32.mkShl : SymBV32 → Nat → SymBV32
  | .shl e k0, k => if k0 + k < 32 then .shl e (k0 + k) else .shl (.shl e k0) k
  | a, k => .shl a k

noncomputable def SymBV32.mkShr : SymBV32 → Nat → SymBV32
  | .shr e k0, k => if k0 + k < 32 then .shr e (k0 + k) else .shr (.shr e k0) k
  | a, k => .shr a k

noncomputable def SymBV32.mkAdd : SymBV32 → SymBV32 → SymBV32
  | .shl e1 k, .shr e2 t =>
    if e1 == e2 && 0 < k && k < 32 && k + t == 32 then .rotl e1 k else .add (.shl e1 k) (.shr e2 t)
  | .shr e1 t, .shl e2 k =>
    if e1 == e2 && 0 < k && k < 32 && k + t == 32 then .rotl e1 k else .add (.shr e1 t) (.shl e2 k)
  | a, b => .add a b

private theorem bv32_shl_shl (x : BitVec 32) (a b : Nat) : (x <<< a) <<< b = x <<< (a + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h1 : i < b
  · simp [h1, show i < a + b by omega]
  · by_cases h2 : i - b < a
    · simp [h1, h2, show i < a + b by omega]
    · simp [h1, h2, show ¬ (i < a + b) by omega, show i - b < 32 by omega,
        show i - b - a = i - (a + b) by omega]

private theorem bv32_shr_shr (x : BitVec 32) (a b : Nat) : (x >>> a) >>> b = x >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, Nat.add_assoc]

theorem SymBV32.eval_mkShl (s : BiState) (rcE rcO rcN : BitVec 32) (a : SymBV32) (k : Nat) :
    (SymBV32.mkShl a k).eval s rcE rcO rcN = a.eval s rcE rcO rcN <<< k := by
  cases a with
  | shl e k0 => dsimp only [SymBV32.mkShl]; split <;> simp [SymBV32.eval, bv32_shl_shl]
  | _ => rfl

theorem SymBV32.eval_mkShr (s : BiState) (rcE rcO rcN : BitVec 32) (a : SymBV32) (k : Nat) :
    (SymBV32.mkShr a k).eval s rcE rcO rcN = a.eval s rcE rcO rcN >>> k := by
  cases a with
  | shr e k0 => dsimp only [SymBV32.mkShr]; split <;> simp [SymBV32.eval, bv32_shr_shr]
  | _ => rfl

theorem SymBV32.eval_mkAdd (s : BiState) (rcE rcO rcN : BitVec 32) (a b : SymBV32) :
    (SymBV32.mkAdd a b).eval s rcE rcO rcN = a.eval s rcE rcO rcN + b.eval s rcE rcO rcN := by
  cases a with
  | shl e1 k =>
    cases b with
    | shr e2 t =>
      dsimp only [SymBV32.mkAdd]; split
      · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨rfl, h0⟩, h32⟩, hsum⟩; have ht : t = 32 - k := by omega
        subst ht; exact (shl_add_shr_eq_rotl32 (e1.eval s rcE rcO rcN) h0 h32).symm
      · rfl
    | _ => rfl
  | shr e1 t =>
    cases b with
    | shl e2 k =>
      dsimp only [SymBV32.mkAdd]; split
      · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨rfl, h0⟩, h32⟩, hsum⟩; have ht : t = 32 - k := by omega
        subst ht; rw [BitVec.add_comm]
        exact (shl_add_shr_eq_rotl32 (e1.eval s rcE rcO rcN) h0 h32).symm
      · rfl
    | _ => rfl
  | _ => rfl

noncomputable def symChiRow (y : Nat) (b0 b1 b2 b3 b4 rc : SymBV32) (x : Fin 5) : SymBV32 :=
  let m1 : SymBV32 := .lit 0xffffffff#32
  match y with
  | 0 => match x.val with
    | 0 => .xor (.xor (.or b1 b2) b0) rc
    | 1 => .xor (.or (.xor b2 m1) b3) b1
    | 2 => .xor (.and b3 b4) b2
    | 3 => .xor (.or b4 b0) b3
    | _ => .xor (.and b0 b1) b4
  | 1 => match x.val with
    | 0 => .xor (.or b1 b2) b0
    | 1 => .xor (.and b2 b3) b1
    | 2 => .xor (.or b3 (.xor b4 m1)) b2
    | 3 => .xor (.or b4 b0) b3
    | _ => .xor (.and b0 b1) b4
  | 2 => match x.val with
    | 0 => .xor (.or b1 b2) b0
    | 1 => .xor (.and b2 b3) b1
    | 2 => .xor (.and (.xor b3 m1) b4) b2
    | 3 => .xor (.or b4 b0) (.xor b3 m1)
    | _ => .xor (.and b0 b1) b4
  | 3 => match x.val with
    | 0 => .xor (.and b1 b2) b0
    | 1 => .xor (.or b2 b3) b1
    | 2 => .xor (.or (.xor b3 m1) b4) b2
    | 3 => .xor (.and b4 b0) (.xor b3 m1)
    | _ => .xor (.or b0 b1) b4
  | _ => match x.val with
    | 0 => .xor (.and (.xor b1 m1) b2) b0
    | 1 => .xor (.or b2 b3) (.xor b1 m1)
    | 2 => .xor (.and b3 b4) b2
    | 3 => .xor (.or b4 b0) b3
    | _ => .xor (.and b0 b1) b4

noncomputable def symBiCompRound (odd : Bool) (i : Fin 25) : SymBV32 :=
  let ce : Nat → SymBV32 := fun x =>
    let x' := x % 5
    .xor (.xor (.xor (.xor (.lane false ⟨x', by omega⟩) (.lane false ⟨5 + x', by omega⟩))
      (.lane false ⟨10 + x', by omega⟩)) (.lane false ⟨15 + x', by omega⟩))
      (.lane false ⟨20 + x', by omega⟩)
  let co : Nat → SymBV32 := fun x =>
    let x' := x % 5
    .xor (.xor (.xor (.xor (.lane true ⟨x', by omega⟩) (.lane true ⟨5 + x', by omega⟩))
      (.lane true ⟨10 + x', by omega⟩)) (.lane true ⟨15 + x', by omega⟩))
      (.lane true ⟨20 + x', by omega⟩)
  let dE : Nat → SymBV32 := fun x => .xor (.rotl (co ((x + 1) % 5)) 1) (ce ((x + 4) % 5))
  let dO : Nat → SymBV32 := fun x => .xor (co ((x + 4) % 5)) (ce ((x + 1) % 5))
  let bE : Nat → SymBV32 := fun dst =>
    let x' := dst % 5; let y' := dst / 5
    let sx := (x' + 3 * y') % 5; let si := 5 * x' + sx
    let r := keccakRhoOffsets.getD si 0
    if r % 2 == 0 then
      if r / 2 == 0 then .xor (.lane false ⟨si, by omega⟩) (dE sx)
      else .rotl (.xor (.lane false ⟨si, by omega⟩) (dE sx)) (r / 2)
    else .rotl (.xor (.lane true ⟨si, by omega⟩) (dO sx)) (r / 2 + 1)
  let bO : Nat → SymBV32 := fun dst =>
    let x' := dst % 5; let y' := dst / 5
    let sx := (x' + 3 * y') % 5; let si := 5 * x' + sx
    let r := keccakRhoOffsets.getD si 0
    if r % 2 == 0 then
      if r / 2 == 0 then .xor (.lane true ⟨si, by omega⟩) (dO sx)
      else .rotl (.xor (.lane true ⟨si, by omega⟩) (dO sx)) (r / 2)
    else
      if r / 2 == 0 then .xor (.lane false ⟨si, by omega⟩) (dE sx)
      else .rotl (.xor (.lane false ⟨si, by omega⟩) (dE sx)) (r / 2)
  let y := i.val / 5; let x : Fin 5 := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩
  if odd then
    symChiRow y (bO (5 * y)) (bO (5 * y + 1)) (bO (5 * y + 2))
      (bO (5 * y + 3)) (bO (5 * y + 4)) (.rc true) x
  else
    symChiRow y (bE (5 * y)) (bE (5 * y + 1)) (bE (5 * y + 2))
      (bE (5 * y + 3)) (bE (5 * y + 4)) (.rc false) x

private theorem rotl32_zero (x : BitVec 32) : rotl32 x 0 = x := by unfold rotl32; simp

theorem symBiCompRound_eval (s : BiState) (rcE rcO rcN : BitVec 32) (odd : Bool) (i : Fin 25) :
    (symBiCompRound odd i).eval s rcE rcO rcN =
      if odd then (biCompRound rcE rcO s).2 i else (biCompRound rcE rcO s).1 i := by
  have hchi : ∀ (y : Nat) (b0 b1 b2 b3 b4 rc : SymBV32) (x : Fin 5),
      (symChiRow y b0 b1 b2 b3 b4 rc x).eval s rcE rcO rcN =
        biCompChiRow y (b0.eval s rcE rcO rcN) (b1.eval s rcE rcO rcN) (b2.eval s rcE rcO rcN)
          (b3.eval s rcE rcO rcN) (b4.eval s rcE rcO rcN) (rc.eval s rcE rcO rcN) x := by
    intro y b0 b1 b2 b3 b4 rc ⟨xv, hxv⟩
    have hx5 : xv = 0 ∨ xv = 1 ∨ xv = 2 ∨ xv = 3 ∨ xv = 4 := by omega
    match y with
    | 0 | 1 | 2 | 3 | _ + 4 => rcases hx5 with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hrot : ∀ (r : Nat) (e : SymBV32),
      (if r == 0 then e else .rotl e r).eval s rcE rcO rcN =
        rotl32 (e.eval s rcE rcO rcN) r := fun r e => by
    split
    · rename_i h0; simp only [beq_iff_eq] at h0; rw [h0, rotl32_zero]
    · rfl
  unfold symBiCompRound biCompRound
  cases odd
  · simp only [Bool.false_eq_true, ↓reduceIte, hchi, SymBV32.eval]
    congr 1 <;> (split; exact hrot _ _; rfl)
  · simp only [↓reduceIte, hchi, SymBV32.eval]
    congr 1 <;> (split <;> exact hrot _ _)

/-! ## 3. Symbolic Round Machine (`SymVal`, `KLeakOp`, `stepKRoundOp`) -/

inductive SymVal where
  | bv (e : SymBV32) | srcPtr (wordOff : Nat) | dstPtr (wordOff : Nat) | roPtr (wordOff : Nat) | unk
  deriving DecidableEq

noncomputable def SymVal.eval (roBase : BitVec 32) (srcOff dstOff r : Nat)
    (s : BiState) (rcE rcO rcN : BitVec 32) : SymVal → Option (BitVec 32)
  | .bv e => some (e.eval s rcE rcO rcN)
  | .srcPtr w => some (kStkBase + BitVec.ofNat 32 (4 * (srcOff + w)))
  | .dstPtr w => some (kStkBase + BitVec.ofNat 32 (4 * (dstOff + w)))
  | .roPtr w => some (roBase + BitVec.ofNat 32 (4 * (2 * r + w)))
  | .unk => none

inductive KLeakOp where
  | fetch (off sz : Nat)
  | loadStk (isSrc : Bool) (slot : Nat)
  | storeStk (isSrc : Bool) (slot : Nat)
  | loadRo (wordOff : Nat)
  deriving DecidableEq

noncomputable def evalKLeak (b roBase : BitVec 32) (srcOff dstOff r : Nat) :
    List KLeakOp → LeakTrace 32
  | [] => []
  | .fetch off sz :: rest =>
    .fetch (b + BitVec.ofNat 32 off) sz :: evalKLeak b roBase srcOff dstOff r rest
  | .loadStk isSrc slot :: rest =>
    let base := if isSrc then srcOff else dstOff
    .load (kStkBase + BitVec.ofNat 32 (4 * (base + slot))) .W32 ::
      evalKLeak b roBase srcOff dstOff r rest
  | .storeStk isSrc slot :: rest =>
    let base := if isSrc then srcOff else dstOff
    .store (kStkBase + BitVec.ofNat 32 (4 * (base + slot))) .W32 ::
      evalKLeak b roBase srcOff dstOff r rest
  | .loadRo w :: rest =>
    .load (roBase + BitVec.ofNat 32 (4 * (2 * r + w))) .W32 ::
      evalKLeak b roBase srcOff dstOff r rest

theorem evalKLeak_append (b roBase : BitVec 32) (srcOff dstOff r : Nat) (xs ys : List KLeakOp) :
    evalKLeak b roBase srcOff dstOff r (xs ++ ys) =
      evalKLeak b roBase srcOff dstOff r xs ++ evalKLeak b roBase srcOff dstOff r ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => cases x <;> simp [evalKLeak, ih]

inductive Vec32 (α : Type) where
  | mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
        a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 : α)

noncomputable def Vec32.get {α : Type} (v : Vec32 α) (r : Reg) : α :=
  match v with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
        a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 =>
    match r with
    | .x0 => a0 | .x1 => a1 | .x2 => a2 | .x3 => a3 | .x4 => a4 | .x5 => a5 | .x6 => a6 | .x7 => a7
    | .x8 => a8 | .x9 => a9 | .x10 => a10 | .x11 => a11 | .x12 => a12 | .x13 => a13 | .x14 => a14
    | .x15 => a15 | .x16 => a16 | .x17 => a17 | .x18 => a18 | .x19 => a19 | .x20 => a20 | .x21 =>
        a21
    | .x22 => a22 | .x23 => a23 | .x24 => a24 | .x25 => a25 | .x26 => a26 | .x27 => a27 | .x28 =>
        a28
    | .x29 => a29 | .x30 => a30 | .x31 => a31

noncomputable def Vec32.set {α : Type} (v : Vec32 α) (r : Reg) (x : α) : Vec32 α :=
  match v with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
        a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 =>
    match r with
    | .x0 => v
    | .x1 => .mk a0 x a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x2 => .mk a0 a1 x a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x3 => .mk a0 a1 a2 x a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x4 => .mk a0 a1 a2 a3 x a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x5 => .mk a0 a1 a2 a3 a4 x a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x6 => .mk a0 a1 a2 a3 a4 a5 x a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x7 => .mk a0 a1 a2 a3 a4 a5 a6 x a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x8 => .mk a0 a1 a2 a3 a4 a5 a6 a7 x a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x9 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 x a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x10 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x11 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 x a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x12 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 x a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x13 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 x a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x14 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 x a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x15 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 x a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x16 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 x a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x17 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 x a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x18 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 x a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x19 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 x a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x20 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 x a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x21 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 x a22
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x22 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 x
        a23 a24 a25 a26 a27 a28 a29 a30 a31
    | .x23 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        x a24 a25 a26 a27 a28 a29 a30 a31
    | .x24 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 x a25 a26 a27 a28 a29 a30 a31
    | .x25 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 x a26 a27 a28 a29 a30 a31
    | .x26 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 x a27 a28 a29 a30 a31
    | .x27 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 x a28 a29 a30 a31
    | .x28 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 x a29 a30 a31
    | .x29 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 x a30 a31
    | .x30 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 x a31
    | .x31 => .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26 a27 a28 a29 a30 x

theorem Vec32.get_set_eq {α : Type} (v : Vec32 α) (r : Reg) (hr : r ≠ .x0) (x : α) :
    (v.set r x).get r = x := by
  cases v; cases r <;> first | exact absurd rfl hr | rfl

theorem Vec32.get_set_ne {α : Type} (v : Vec32 α) {r1 r2 : Reg} (h : r1 ≠ r2) (x : α) :
    (v.set r1 x).get r2 = v.get r2 := by
  cases v; cases r1 <;> cases r2 <;> first | exact absurd rfl h | rfl

structure KSymState where
  regs : Vec32 SymVal
  dO4 : Option SymBV32
  dstW : List (Nat × SymVal)

noncomputable def kSymInit : KSymState :=
  let u := SymVal.unk
  { regs := .mk (.bv (.lit 0#32)) u (.srcPtr 0) u u u u u (.dstPtr 0) u u u u u u u
      u u u u u u u u u u u u u u u u
    dO4 := none
    dstW := [] }

noncomputable def lookupDst (ws : List (Nat × SymVal)) (k : Nat) : Option SymVal :=
  match ws with
  | [] => none
  | (j, v) :: rest => if j == k then some v else lookupDst rest k

noncomputable def stepKRoundOp (off sz : Nat) (op : Operation) (st : KSymState) :
    Option (KSymState × List KLeakOp) :=
  match op with
  | .XOR rd rs1 rs2 =>
    match st.regs.get rs1, st.regs.get rs2 with
    | .bv a, .bv b =>
      some ({ st with regs := st.regs.set rd (.bv (.xor a b)) }, [.fetch off sz])
    | _, _ => none
  | .AND rd rs1 rs2 =>
    match st.regs.get rs1, st.regs.get rs2 with
    | .bv a, .bv b =>
      some ({ st with regs := st.regs.set rd (.bv (.and a b)) }, [.fetch off sz])
    | _, _ => none
  | .OR rd rs1 rs2 =>
    match st.regs.get rs1, st.regs.get rs2 with
    | .bv a, .bv b =>
      some ({ st with regs := st.regs.set rd (.bv (.or a b)) }, [.fetch off sz])
    | _, _ => none
  | .ADD rd rs1 rs2 =>
    if rs1 == .x0 then
      some ({ st with regs := st.regs.set rd (st.regs.get rs2) }, [.fetch off sz])
    else
      match st.regs.get rs1, st.regs.get rs2 with
      | .bv a, .bv b =>
        some ({ st with regs := st.regs.set rd (.bv (SymBV32.mkAdd a b)) }, [.fetch off sz])
      | _, _ => none
  | .XORI rd rs1 (.int64 imm) =>
    match st.regs.get rs1 with
    | .bv a =>
      some ({ st with regs := st.regs.set rd (.bv (.xor a (.lit (imm.toBitVec.setWidth 32)))) },
        [.fetch off sz])
    | _ => none
  | .ADDI rd rs1 (.int64 imm) =>
    match st.regs.get rs1 with
    | .dstPtr w =>
      if imm == 100 then
        some ({ st with regs := st.regs.set rd (.dstPtr (w + 25)) }, [.fetch off sz])
      else if imm == -100 && 25 ≤ w then
        some ({ st with regs := st.regs.set rd (.dstPtr (w - 25)) }, [.fetch off sz])
      else none
    | .roPtr w =>
      if imm == 8 then
        some ({ st with regs := st.regs.set rd (.roPtr (w + 2)) }, [.fetch off sz])
      else none
    | _ => none
  | .SLLI rd rs1 sh =>
    if sh < 32 then
      match st.regs.get rs1 with
      | .bv a =>
        some ({ st with regs := st.regs.set rd (.bv (SymBV32.mkShl a sh)) }, [.fetch off sz])
      | _ => none
    else none
  | .SRLI rd rs1 sh =>
    if sh < 32 then
      match st.regs.get rs1 with
      | .bv a =>
        some ({ st with regs := st.regs.set rd (.bv (SymBV32.mkShr a sh)) }, [.fetch off sz])
      | _ => none
    else none
  | .LW rd ⟨base, .int64 imm⟩ =>
    let immN := imm.toBitVec.toNat
    if immN < 256 && immN % 4 == 0 then
      let k := immN / 4
      match st.regs.get base with
      | .srcPtr w =>
        let slot := w + k
        if h25 : slot < 25 then
          some ({ st with regs := st.regs.set rd (.bv (.lane false ⟨slot, h25⟩)) },
            [.fetch off sz, .loadStk true slot])
        else if h50 : slot < 50 then
          some ({ st with regs := st.regs.set rd (.bv (.lane true ⟨slot - 25, by omega⟩)) },
            [.fetch off sz, .loadStk true slot])
        else if slot == 50 then
          match st.dO4 with
          | some e =>
            some ({ st with regs := st.regs.set rd (.bv e) }, [.fetch off sz, .loadStk true 50])
          | none => none
        else if slot == 51 then
          some ({ st with regs := st.regs.set rd (.roPtr 0) }, [.fetch off sz, .loadStk true 51])
        else none
      | .roPtr w =>
        let slot := w + k
        if slot == 0 then
          some ({ st with regs := st.regs.set rd (.bv (.rc false)) }, [.fetch off sz, .loadRo 0])
        else if slot == 1 then
          some ({ st with regs := st.regs.set rd (.bv (.rc true)) }, [.fetch off sz, .loadRo 1])
        else if slot == 2 then
          some ({ st with regs := st.regs.set rd (.bv .rcNext) }, [.fetch off sz, .loadRo 2])
        else none
      | _ => none
    else none
  | .SW rs2 ⟨base, .int64 imm⟩ =>
    let immN := imm.toBitVec.toNat
    if immN < 256 && immN % 4 == 0 then
      let k := immN / 4
      match st.regs.get base with
      | .srcPtr w =>
        if w + k == 50 then
          match st.regs.get rs2 with
          | .bv e => some ({ st with dO4 := some e }, [.fetch off sz, .storeStk true 50])
          | _ => none
        else none
      | .dstPtr w =>
        let slot := w + k
        if slot < 52 then
          let v := st.regs.get rs2
          if v != .unk then
            some ({ st with dstW := (slot, v) :: st.dstW }, [.fetch off sz, .storeStk false slot])
          else none
        else none
      | _ => none
    else none
  | _ => none

/-- O(1)-per-instruction tail-recursive symbolic round runner over a halfword stream,
accumulating `KLeakOp` in reverse order (`lkRev`) to stay strictly below `maxRecDepth`. -/
noncomputable def runHalfsSym :
    Nat → Nat → List (BitVec 16) → KSymState → List KLeakOp →
    Option (Nat × List (BitVec 16) × KSymState × List KLeakOp)
  | 0, k, hs, st, acc => some (k, hs, st, acc)
  | n + 1, k, hs, st, acc =>
    match fetchHalfStream hs with
    | none => none
    | some (sz, ins, hs') =>
      match stepKRoundOp (2 * k) sz ins.op st with
      | none => none
      | some (st1, lk1) =>
        runHalfsSym n (k + sz / 2) hs' st1 (lk1.reverse ++ acc)

/-- Execute a sequence of step-count chunks (`[200, 200, 143]`) tail-recursively. -/
noncomputable def runHalfsSymSeq : List Nat → Nat → List (BitVec 16) → KSymState → List KLeakOp →
    Option (Nat × List (BitVec 16) × KSymState × List KLeakOp)
  | [], k, hs, st, acc => some (k, hs, st, acc)
  | n :: ns, k, hs, st, acc =>
    match runHalfsSym n k hs st acc with
    | none => none
    | some (k1, hs1, st1, acc1) => runHalfsSymSeq ns k1 hs1 st1 acc1

noncomputable def runKRoundHalfs543 :
    Option (Nat × List (BitVec 16) × KSymState × List KLeakOp) :=
  runHalfsSymSeq [200, 200, 143] 0 (wordsToHalfs8 kRoundWords) kSymInit []

structure KSymAgree (roBase : BitVec 32) (srcOff dstOff r : Nat)
    (s : BiState) (rcE rcO rcN : BitVec 32)
    (st : KSymState) (rf : RegFile 32) (stk0 stk : List (BitVec 32)) : Prop where
  stkLen : stk.length = 244
  stk0Len : stk0.length = 244
  srcOk : srcOff + 52 ≤ 244
  dstOk : dstOff + 52 ≤ 244
  regsOk : ∀ reg : Reg, ∀ v : BitVec 32,
    (st.regs.get reg).eval roBase srcOff dstOff r s rcE rcO rcN = some v → rf.get reg = v
  srcE : ∀ i : Fin 25, stk[srcOff + i.val]'(by rw [stkLen]; omega) = s.1 i
  srcO : ∀ i : Fin 25, stk[srcOff + 25 + i.val]'(by rw [stkLen]; omega) = s.2 i
  dO4Ok : ∀ e : SymBV32, st.dO4 = some e →
    stk[srcOff + 50]'(by rw [stkLen]; omega) = e.eval s rcE rcO rcN
  rcPtrOk : stk[srcOff + 51]'(by rw [stkLen]; omega) = roBase + BitVec.ofNat 32 (4 * (2 * r))
  dstWOk : ∀ (k : Nat) (hk : k < 52) (sv : SymVal) (v : BitVec 32),
    lookupDst st.dstW k = some sv →
    sv.eval roBase srcOff dstOff r s rcE rcO rcN = some v →
    stk[dstOff + k]'(by rw [stkLen]; have := dstOk; omega) = v
  presOk : ∀ i : Nat, (hi : i < 244) → i ≠ srcOff + 50 → (i < dstOff ∨ dstOff + 52 ≤ i) →
    stk[i]'(by rw [stkLen]; exact hi) = stk0[i]'(by rw [stk0Len]; exact hi)

private theorem KSymAgree.withReg {roBase : BitVec 32} {srcOff dstOff r : Nat}
    {s : BiState} {rcE rcO rcN : BitVec 32} {st : KSymState} {rf : RegFile 32}
    {stk0 stk : List (BitVec 32)}
    (hag : KSymAgree roBase srcOff dstOff r s rcE rcO rcN st rf stk0 stk)
    (rd : Reg) (sv : SymVal) (v : BitVec 32)
    (hv : ∀ w, sv.eval roBase srcOff dstOff r s rcE rcO rcN = some w → v = w) :
    KSymAgree roBase srcOff dstOff r s rcE rcO rcN
      { st with regs := st.regs.set rd sv } (rf.set rd v) stk0 stk :=
  { hag with
    regsOk := fun reg w hw => by
      by_cases h0 : rd = .x0
      · subst h0
        have hs : (st.regs.set .x0 sv).get reg = st.regs.get reg := by cases st.regs; rfl
        rw [hs] at hw; rw [RegFile.set_x0]; exact hag.regsOk reg w hw
      · by_cases heq : reg = rd
        · subst heq; rw [Vec32.get_set_eq _ _ h0] at hw
          rw [RegFile.get_set_same _ h0]; exact hv w hw
        · rw [Vec32.get_set_ne _ (Ne.symm heq)] at hw
          rw [RegFile.get_set_of_ne _ (Ne.symm heq)]; exact hag.regsOk reg w hw }

private theorem stepKRoundOp_sw_sound {subr : ByteArray} {b roBase : BitVec 32}
    {srcOff dstOff r off sz : Nat} {ins : Instr} {rs2 : Reg} {dst : MemExpr}
    {s : BiState} {rcE rcO rcN : BitVec 32} {st st1 : KSymState} {lk1 : List KLeakOp}
    {rf : RegFile 32} {stk0 stk ro : List (BitVec 32)} {dm : Mem 32} {csrs : CsrFile 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halB : b.toNat % 4 = 0) (hfitB : b.toNat + subr.size ≤ 0x1000)
    (hoff : off < subr.size)
    (halRo : roBase.toNat % 4 = 0) (hfitRo : roBase.toNat + 4 * ro.length ≤ 0x1000)
    (hdisj : (srcOff = 8 ∧ dstOff = 60) ∨ (srcOff = 60 ∧ dstOff = 8))
    (hop : ins.op = .SW rs2 dst) (hdec : fetchAtOff subr off = some (sz, ins))
    (hstep : stepKRoundOp off sz (.SW rs2 dst) st = some (st1, lk1))
    (hag : KSymAgree roBase srcOff dstOff r s rcE rcO rcN st rf stk0 stk)
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (hcont : ∀ rf' stk' dm',
      KSymAgree roBase srcOff dstOff r s rcE rcO rcN st1 rf' stk0 stk' →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆ Eq (words32Mem roBase ro) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr b) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs },
          pcOf32 (b + BitVec.ofNat 32 off + BitVec.ofNat 32 sz)⟩,
         tr ++ evalKLeak b roBase srcOff dstOff r lk1⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr b) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 off)⟩, tr⟩ := by
  have hsep : ∀ a b : Nat, a < 52 → b < 52 → srcOff + a ≠ dstOff + b := by
    intro a b ha hb; rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hfitStk : kStkBase.toNat + 4 * stk.length ≤ 0x1000 := by rw [hag.stkLen]; decide
  have halStk : kStkBase.toNat % 4 = 0 := by decide
  rcases dst with ⟨base, imm⟩
  cases imm with
  | int64 immv =>
    dsimp only [stepKRoundOp] at hstep; split at hstep
    · rename_i himm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at himm
      rcases himm with ⟨himmLt, himmMod⟩
      have himm32 : immv.toBitVec.setWidth 32 = BitVec.ofNat 32 immv.toBitVec.toNat := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      cases h1 : st.regs.get base with
      | srcPtr w =>
        rw [h1] at hstep; dsimp only at hstep
        by_cases h50 : w + immv.toBitVec.toNat / 4 = 50
        · have hb50 : (w + immv.toBitVec.toNat / 4 == 50) = true := by simp [h50]
          rw [hb50] at hstep; simp only [↓reduceIte] at hstep
          cases h2 : st.regs.get rs2 with
          | bv e =>
            rw [h2] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            have hr1 := hag.regsOk base _ (by rw [h1]; rfl)
            have hr2 := hag.regsOk rs2 _ (by rw [h2]; rfl)
            have haddr : rf.get base + immv.toBitVec.setWidth 32 =
                kStkBase + BitVec.ofNat 32 (4 * (srcOff + 50)) := by
              rw [hr1, himm32, BitVec.add_assoc, ← BitVec.ofNat_add]
              congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
              have hm : 4 * (srcOff + w) + immv.toBitVec.toNat = 4 * (srcOff + 50) := by omega
              rw [hm]
            have hlt : srcOff + 50 < stk.length := by have := hag.stkLen; have := hag.srcOk; omega
            refine stepFlatOp_sound (hint := .stk (srcOff + 50))
              (rf' := rf) (stk' := stk.set (srcOff + 50) (rf.get rs2))
              (Δ := [.fetch (b + BitVec.ofNat 32 off) sz,
                .store (kStkBase + BitVec.ofNat 32 (4 * (srcOff + 50))) .W32])
              halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
              (by simp [stepFlatOp, hop, MemExpr.eval, ConstExpr.interp!, hlt, haddr])
              fun dm' hdm' => hcont rf (stk.set (srcOff + 50) (rf.get rs2)) dm'
                ⟨by rw [List.length_set, hag.stkLen], hag.stk0Len, hag.srcOk, hag.dstOk,
                 hag.regsOk,
                 fun i => by rw [List.getElem_set_ne (by omega)]; exact hag.srcE i,
                 fun i => by rw [List.getElem_set_ne (by omega)]; exact hag.srcO i,
                 fun e' he' => by cases he'; rw [List.getElem_set_self]; exact hr2,
                 by rw [List.getElem_set_ne (by omega)]; exact hag.rcPtrOk,
                 fun k hk sv v hlk hsv => by
                   rw [List.getElem_set_ne (hsep 50 k (by omega) hk)]
                   exact hag.dstWOk k hk sv v hlk hsv,
                 fun i hi hne hout => by
                   rw [List.getElem_set_ne (Ne.symm hne)]; exact hag.presOk i hi hne hout⟩ hdm'
          | _ => rw [h2] at hstep; cases hstep
        · have hb50 : (w + immv.toBitVec.toNat / 4 == 50) = false := by simp [h50]
          rw [hb50] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
      | dstPtr w =>
        rw [h1] at hstep; dsimp only at hstep
        by_cases hslot : w + immv.toBitVec.toNat / 4 < 52
        · simp only [hslot, ↓reduceIte] at hstep
          by_cases hneUnk : (st.regs.get rs2 != .unk) = true
          · simp only [hneUnk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            have hr1 := hag.regsOk base _ (by rw [h1]; rfl)
            let slot := w + immv.toBitVec.toNat / 4
            have haddr : rf.get base + immv.toBitVec.setWidth 32 =
                kStkBase + BitVec.ofNat 32 (4 * (dstOff + slot)) := by
              rw [hr1, himm32, BitVec.add_assoc, ← BitVec.ofNat_add]
              congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
              have hm : 4 * (dstOff + w) + immv.toBitVec.toNat = 4 * (dstOff + slot) := by omega
              rw [hm]
            have hlt : dstOff + slot < stk.length := by have := hag.stkLen; have := hag.dstOk; omega
            refine stepFlatOp_sound (hint := .stk (dstOff + slot))
              (rf' := rf) (stk' := stk.set (dstOff + slot) (rf.get rs2))
              (Δ := [.fetch (b + BitVec.ofNat 32 off) sz,
                .store (kStkBase + BitVec.ofNat 32 (4 * (dstOff + slot))) .W32])
              halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
              (by simp [stepFlatOp, hop, MemExpr.eval, ConstExpr.interp!, hlt, haddr])
              fun dm' hdm' => hcont rf (stk.set (dstOff + slot) (rf.get rs2)) dm'
                ⟨by rw [List.length_set, hag.stkLen], hag.stk0Len, hag.srcOk, hag.dstOk,
                 hag.regsOk,
                 fun i => by
                   rw [List.getElem_set_ne (hsep i.val slot (by omega) hslot).symm]
                   exact hag.srcE i,
                 fun i => by
                   have hne := hsep (25 + i.val) slot (by omega) hslot
                   rw [List.getElem_set_ne (by omega)]
                   exact hag.srcO i,
                 fun e' he' => by
                   rw [List.getElem_set_ne (hsep 50 slot (by omega) hslot).symm]
                   exact hag.dO4Ok e' he',
                 by
                   rw [List.getElem_set_ne (hsep 51 slot (by omega) hslot).symm]
                   exact hag.rcPtrOk,
                 fun k hk sv v hlk hsv => by
                   unfold lookupDst at hlk
                   by_cases hkeq : w + immv.toBitVec.toNat / 4 = k
                   · subst hkeq
                     simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlk
                     subst hlk; rw [List.getElem_set_self]; exact hag.regsOk rs2 v hsv
                   · have hbf : (w + immv.toBitVec.toNat / 4 == k) = false := by simp [hkeq]
                     rw [hbf] at hlk; simp only [Bool.false_eq_true, ↓reduceIte] at hlk
                     rw [List.getElem_set_ne (by omega)]
                     exact hag.dstWOk k hk sv v hlk hsv,
                 fun i hi hne hout => by
                   rw [List.getElem_set_ne (by omega)]; exact hag.presOk i hi hne hout⟩ hdm'
          · rw [ite_eq_right hneUnk] at hstep; cases hstep
        · rw [ite_eq_right hslot] at hstep; cases hstep
      | _ => rw [h1] at hstep; cases hstep
    · cases hstep
  | _ => simp [stepKRoundOp] at hstep

theorem stepKRoundOp_sound {subr : ByteArray} {b roBase : BitVec 32}
    {srcOff dstOff r off sz : Nat} {ins : Instr}
    {s : BiState} {rcE rcO rcN : BitVec 32} {st st1 : KSymState} {lk1 : List KLeakOp}
    {rf : RegFile 32} {stk0 stk ro : List (BitVec 32)} {dm : Mem 32} {csrs : CsrFile 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halB : b.toNat % 4 = 0) (hfitB : b.toNat + subr.size ≤ 0x1000)
    (hoff : off < subr.size)
    (halRo : roBase.toNat % 4 = 0) (hfitRo : roBase.toNat + 4 * ro.length ≤ 0x1000)
    (hdisj : (srcOff = 8 ∧ dstOff = 60) ∨ (srcOff = 60 ∧ dstOff = 8))
    (hr : r < 24) (hroLen : ro.length = 53)
    (hrcE : ro[2 * r]'(by omega) = rcE) (hrcO : ro[2 * r + 1]'(by omega) = rcO)
    (hrcN : ro[2 * r + 2]'(by omega) = rcN)
    (hdec : fetchAtOff subr off = some (sz, ins))
    (hstep : stepKRoundOp off sz ins.op st = some (st1, lk1))
    (hag : KSymAgree roBase srcOff dstOff r s rcE rcO rcN st rf stk0 stk)
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (hcont : ∀ rf' stk' dm',
      KSymAgree roBase srcOff dstOff r s rcE rcO rcN st1 rf' stk0 stk' →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆ Eq (words32Mem roBase ro) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr b) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs },
          pcOf32 (b + BitVec.ofNat 32 off + BitVec.ofNat 32 sz)⟩,
         tr ++ evalKLeak b roBase srcOff dstOff r lk1⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr b) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 off)⟩, tr⟩ := by
  have hsep : ∀ a b : Nat, a < 52 → b < 52 → srcOff + a ≠ dstOff + b := by
    intro a b ha hb; rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hfitStk : kStkBase.toNat + 4 * stk.length ≤ 0x1000 := by rw [hag.stkLen]; decide
  have halStk : kStkBase.toNat % 4 = 0 := by decide
  cases hop : ins.op <;> rw [hop] at hstep
  case XOR rd rs1 rs2 =>
    dsimp only [stepKRoundOp] at hstep
    cases h1 : st.regs.get rs1 with
    | bv a =>
      rw [h1] at hstep; cases h2 : st.regs.get rs2 with
      | bv b' =>
        rw [h2] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine stepFlatOp_sound (hint := .none) (rf' := rf.set rd (rf.get rs1 ^^^ rf.get rs2))
          (stk' := stk) (Δ := [.fetch (b + BitVec.ofNat 32 off) sz])
          halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
          (by simp [stepFlatOp, hop]) fun dm' hdm' => hcont _ stk dm'
            (hag.withReg rd _ _ fun w hw => by
              simp [SymVal.eval, SymBV32.eval] at hw
              rw [hag.regsOk rs1 _ (by rw [h1]; rfl), hag.regsOk rs2 _ (by rw [h2]; rfl), hw]) hdm'
      | _ => rw [h2] at hstep; cases hstep
    | _ => rw [h1] at hstep; cases hstep
  case AND rd rs1 rs2 =>
    dsimp only [stepKRoundOp] at hstep
    cases h1 : st.regs.get rs1 with
    | bv a =>
      rw [h1] at hstep; cases h2 : st.regs.get rs2 with
      | bv b' =>
        rw [h2] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine stepFlatOp_sound (hint := .none) (rf' := rf.set rd (rf.get rs1 &&& rf.get rs2))
          (stk' := stk) (Δ := [.fetch (b + BitVec.ofNat 32 off) sz])
          halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
          (by simp [stepFlatOp, hop]) fun dm' hdm' => hcont _ stk dm'
            (hag.withReg rd _ _ fun w hw => by
              simp [SymVal.eval, SymBV32.eval] at hw
              rw [hag.regsOk rs1 _ (by rw [h1]; rfl), hag.regsOk rs2 _ (by rw [h2]; rfl), hw]) hdm'
      | _ => rw [h2] at hstep; cases hstep
    | _ => rw [h1] at hstep; cases hstep
  case OR rd rs1 rs2 =>
    dsimp only [stepKRoundOp] at hstep
    cases h1 : st.regs.get rs1 with
    | bv a =>
      rw [h1] at hstep; cases h2 : st.regs.get rs2 with
      | bv b' =>
        rw [h2] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine stepFlatOp_sound (hint := .none) (rf' := rf.set rd (rf.get rs1 ||| rf.get rs2))
          (stk' := stk) (Δ := [.fetch (b + BitVec.ofNat 32 off) sz])
          halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
          (by simp [stepFlatOp, hop]) fun dm' hdm' => hcont _ stk dm'
            (hag.withReg rd _ _ fun w hw => by
              simp [SymVal.eval, SymBV32.eval] at hw
              rw [hag.regsOk rs1 _ (by rw [h1]; rfl), hag.regsOk rs2 _ (by rw [h2]; rfl), hw]) hdm'
      | _ => rw [h2] at hstep; cases hstep
    | _ => rw [h1] at hstep; cases hstep
  case ADD rd rs1 rs2 =>
    dsimp only [stepKRoundOp] at hstep
    by_cases hrs1 : rs1 = .x0
    · subst hrs1
      have hbt : (Reg.x0 == Reg.x0) = true := rfl
      rw [hbt] at hstep
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      refine stepFlatOp_sound (hint := .none) (rf' := rf.set rd (rf.get .x0 + rf.get rs2))
        (stk' := stk) (Δ := [.fetch (b + BitVec.ofNat 32 off) sz])
        halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
        (by simp [stepFlatOp, hop]) fun dm' hdm' => hcont _ stk dm'
          (hag.withReg rd _ _ fun w hw => by
            rw [RegFile.get_x0, BitVec.zero_add]; exact hag.regsOk rs2 w hw) hdm'
    · have hbf : (rs1 == .x0) = false := by cases rs1 <;> first | exact absurd rfl hrs1 | rfl
      rw [hbf] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      cases h1 : st.regs.get rs1 with
      | bv a =>
        rw [h1] at hstep; cases h2 : st.regs.get rs2 with
        | bv b' =>
          rw [h2] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          refine stepFlatOp_sound (hint := .none) (rf' := rf.set rd (rf.get rs1 + rf.get rs2))
            (stk' := stk) (Δ := [.fetch (b + BitVec.ofNat 32 off) sz])
            halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
            (by simp [stepFlatOp, hop]) fun dm' hdm' => hcont _ stk dm'
              (hag.withReg rd _ _ fun w hw => by
                simp [SymVal.eval, SymBV32.eval_mkAdd] at hw
                rw [hag.regsOk rs1 _ (by rw [h1]; rfl), hag.regsOk rs2 _ (by rw [h2]; rfl),
                  hw]) hdm'
        | _ => rw [h2] at hstep; cases hstep
      | _ => rw [h1] at hstep; cases hstep
  case XORI rd rs1 imm =>
    cases imm with
    | int64 immv =>
      dsimp only [stepKRoundOp] at hstep
      cases h1 : st.regs.get rs1 with
      | bv a =>
        rw [h1] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine stepFlatOp_sound (hint := .none)
          (rf' := rf.set rd (rf.get rs1 ^^^ immv.toBitVec.setWidth 32))
          (stk' := stk) (Δ := [.fetch (b + BitVec.ofNat 32 off) sz])
          halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
          (by simp [stepFlatOp, hop, ConstExpr.interp!]) fun dm' hdm' => hcont _ stk dm'
            (hag.withReg rd _ _ fun w hw => by
              simp [SymVal.eval, SymBV32.eval] at hw
              rw [hag.regsOk rs1 _ (by rw [h1]; rfl), hw]) hdm'
      | _ => rw [h1] at hstep; cases hstep
    | _ => simp [stepKRoundOp] at hstep
  case ADDI rd rs1 imm =>
    cases imm with
    | int64 immv =>
      dsimp only [stepKRoundOp] at hstep
      cases h1 : st.regs.get rs1 with
      | dstPtr w =>
        rw [h1] at hstep; dsimp only at hstep; have hr1 := hag.regsOk rs1 _ (by rw [h1]; rfl)
        by_cases h100 : immv = 100
        · subst h100
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          refine stepFlatOp_sound (hint := .none)
            (rf' := rf.set rd (rf.get rs1 + (100 : Int64).toBitVec.setWidth 32))
            (stk' := stk) (Δ := [.fetch (b + BitVec.ofNat 32 off) sz])
            halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
            (by simp [stepFlatOp, hop, ConstExpr.interp!]) fun dm' hdm' => hcont _ stk dm'
              (hag.withReg rd _ _ fun _ hw => by
                simp only [SymVal.eval, Option.some.injEq] at hw
                rw [← hw, hr1, show (100 : Int64).toBitVec.setWidth 32 =
                  BitVec.ofNat 32 100 by decide,
                  BitVec.add_assoc, ← BitVec.ofNat_add,
                  show 4 * (dstOff + w) + 100 = 4 * (dstOff + (w + 25)) by omega]) hdm'
        · have hb100 : (immv == 100) = false := beq_false_of_ne h100
          rw [hb100] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hneg : immv = -100 ∧ 25 ≤ w
          · rcases hneg with ⟨rfl, hw25⟩
            have hbn : ((-100 : Int64) == -100 && decide (25 ≤ w)) = true := by simp [hw25]
            rw [hbn] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            refine stepFlatOp_sound (hint := .none)
              (rf' := rf.set rd (rf.get rs1 + (-100 : Int64).toBitVec.setWidth 32))
              (stk' := stk) (Δ := [.fetch (b + BitVec.ofNat 32 off) sz])
              halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
              (by simp [stepFlatOp, hop, ConstExpr.interp!]) fun dm' hdm' => hcont _ stk dm'
                (hag.withReg rd _ _ fun _ hw => by
                  simp only [SymVal.eval, Option.some.injEq] at hw
                  rw [← hw, hr1, BitVec.add_assoc,
                    show (-100 : Int64).toBitVec.setWidth 32 = (-100#32 : BitVec 32) by decide,
                    show 4 * (dstOff + w) = 4 * (dstOff + (w - 25)) + 100 by omega,
                    BitVec.ofNat_add, BitVec.add_assoc,
                    show BitVec.ofNat 32 100 + (-100#32 : BitVec 32) = 0#32 by decide,
                    BitVec.add_zero]) hdm'
          · have hbn : (immv == -100 && decide (25 ≤ w)) = false := by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
              by_cases h1 : immv = -100
              · right; intro hle; exact hneg ⟨h1, hle⟩
              · left; exact h1
            rw [hbn] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
      | roPtr w =>
        rw [h1] at hstep; dsimp only at hstep; have hr1 := hag.regsOk rs1 _ (by rw [h1]; rfl)
        by_cases h8 : immv = 8
        · subst h8
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          refine stepFlatOp_sound (hint := .none)
            (rf' := rf.set rd (rf.get rs1 + (8 : Int64).toBitVec.setWidth 32))
            (stk' := stk) (Δ := [.fetch (b + BitVec.ofNat 32 off) sz])
            halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
            (by simp [stepFlatOp, hop, ConstExpr.interp!]) fun dm' hdm' => hcont _ stk dm'
              (hag.withReg rd _ _ fun _ hw => by
                simp only [SymVal.eval, Option.some.injEq] at hw
                rw [← hw, hr1, show (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 8 by decide,
                  BitVec.add_assoc, ← BitVec.ofNat_add,
                  show 4 * (2 * r + w) + 8 = 4 * (2 * r + (w + 2)) by omega]) hdm'
        · have hb8 : (immv == 8) = false := beq_false_of_ne h8
          rw [hb8] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
      | _ => rw [h1] at hstep; cases hstep
    | _ => simp [stepKRoundOp] at hstep
  case SLLI rd rs1 sh =>
    dsimp only [stepKRoundOp] at hstep; split at hstep
    · rename_i hlt; cases h1 : st.regs.get rs1 with
      | bv a =>
        rw [h1] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine stepFlatOp_sound (hint := .none) (rf' := rf.set rd (rf.get rs1 <<< sh))
          (stk' := stk) (Δ := [.fetch (b + BitVec.ofNat 32 off) sz])
          halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
          (by simp [stepFlatOp, hop, hlt]) fun dm' hdm' => hcont _ stk dm'
            (hag.withReg rd _ _ fun w hw => by
              simp [SymVal.eval, SymBV32.eval_mkShl] at hw
              rw [hag.regsOk rs1 _ (by rw [h1]; rfl), hw]) hdm'
      | _ => rw [h1] at hstep; cases hstep
    · cases hstep
  case SRLI rd rs1 sh =>
    dsimp only [stepKRoundOp] at hstep; split at hstep
    · rename_i hlt; cases h1 : st.regs.get rs1 with
      | bv a =>
        rw [h1] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine stepFlatOp_sound (hint := .none) (rf' := rf.set rd (rf.get rs1 >>> sh))
          (stk' := stk) (Δ := [.fetch (b + BitVec.ofNat 32 off) sz])
          halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
          (by simp [stepFlatOp, hop, hlt]) fun dm' hdm' => hcont _ stk dm'
            (hag.withReg rd _ _ fun w hw => by
              simp [SymVal.eval, SymBV32.eval_mkShr] at hw
              rw [hag.regsOk rs1 _ (by rw [h1]; rfl), hw]) hdm'
      | _ => rw [h1] at hstep; cases hstep
    · cases hstep
  case LW rd src =>
    rcases src with ⟨base, imm⟩
    cases imm with
    | int64 immv =>
      dsimp only [stepKRoundOp] at hstep; split at hstep
      · rename_i himm
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at himm
        rcases himm with ⟨himmLt, himmMod⟩
        have himm32 : immv.toBitVec.setWidth 32 = BitVec.ofNat 32 immv.toBitVec.toNat := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        cases h1 : st.regs.get base with
        | srcPtr w =>
          rw [h1] at hstep; dsimp only at hstep; have hr1 := hag.regsOk base _ (by rw [h1]; rfl)
          have haddr : rf.get base + immv.toBitVec.setWidth 32 =
              kStkBase + BitVec.ofNat 32 (4 * (srcOff + (w + immv.toBitVec.toNat / 4))) := by
            rw [hr1, himm32, BitVec.add_assoc, ← BitVec.ofNat_add]
            congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
            have hm : 4 * (srcOff + w) + immv.toBitVec.toNat =
                4 * (srcOff + (w + immv.toBitVec.toNat / 4)) := by omega
            rw [hm]
          by_cases h25 : w + immv.toBitVec.toNat / 4 < 25
          · simp only [h25, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            have hlt : srcOff + (w + immv.toBitVec.toNat / 4) < stk.length := by
              have := hag.stkLen; have := hag.srcOk; omega
            refine stepFlatOp_sound (hint := .stk (srcOff + (w + immv.toBitVec.toNat / 4)))
              (rf' := rf.set rd (stk[srcOff + (w + immv.toBitVec.toNat / 4)]'hlt)) (stk' := stk)
              (Δ := [.fetch (b + BitVec.ofNat 32 off) sz,
                .load (kStkBase + BitVec.ofNat 32 (4 * (srcOff + (w +
                  immv.toBitVec.toNat / 4)))) .W32])
              halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
              (by simp [stepFlatOp, hop, MemExpr.eval, ConstExpr.interp!, hlt, haddr])
              fun dm' hdm' => hcont _ stk dm'
                (hag.withReg rd _ _ fun _ hw => by
                  simp only [SymVal.eval, SymBV32.eval, Option.some.injEq] at hw
                  rw [← hw]; exact hag.srcE ⟨w + immv.toBitVec.toNat / 4, h25⟩) hdm'
          · simp only [h25, ↓reduceDIte] at hstep
            by_cases h50 : w + immv.toBitVec.toNat / 4 < 50
            · simp only [h50, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl⟩
              have hlt : srcOff + (w + immv.toBitVec.toNat / 4) < stk.length := by
                have := hag.stkLen; have := hag.srcOk; omega
              refine stepFlatOp_sound (hint := .stk (srcOff + (w + immv.toBitVec.toNat / 4)))
                (rf' := rf.set rd (stk[srcOff + (w + immv.toBitVec.toNat / 4)]'hlt)) (stk' := stk)
                (Δ := [.fetch (b + BitVec.ofNat 32 off) sz,
                  .load (kStkBase + BitVec.ofNat 32 (4 * (srcOff + (w +
                    immv.toBitVec.toNat / 4)))) .W32])
                halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
                (by simp [stepFlatOp, hop, MemExpr.eval, ConstExpr.interp!, hlt, haddr])
                fun dm' hdm' => hcont _ stk dm'
                  (hag.withReg rd _ _ fun _ hw => by
                    simp only [SymVal.eval, SymBV32.eval, Option.some.injEq] at hw
                    have hv := hag.srcO ⟨w + immv.toBitVec.toNat / 4 - 25, by omega⟩
                    have hidx : srcOff + 25 + (w + immv.toBitVec.toNat / 4 - 25) =
                        srcOff + (w + immv.toBitVec.toNat / 4) := by omega
                    simp only [hidx] at hv; rw [← hw, hv]) hdm'
            · simp only [h50, ↓reduceDIte] at hstep
              by_cases h50eq : w + immv.toBitVec.toNat / 4 = 50
              · have hb50 : (w + immv.toBitVec.toNat / 4 == 50) = true := by simp [h50eq]
                rw [hb50] at hstep; simp only [↓reduceIte] at hstep
                cases hd : st.dO4 with
                | none => rw [hd] at hstep; cases hstep
                | some e =>
                  rw [hd] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                  rcases hstep with ⟨rfl, rfl⟩; simp only [h50eq] at haddr
                  have hlt : srcOff + 50 < stk.length := by
                    have := hag.stkLen; have := hag.srcOk; omega
                  refine stepFlatOp_sound (hint := .stk (srcOff + 50))
                    (rf' := rf.set rd (stk[srcOff + 50]'hlt)) (stk' := stk)
                    (Δ := [.fetch (b + BitVec.ofNat 32 off) sz,
                      .load (kStkBase + BitVec.ofNat 32 (4 * (srcOff + 50))) .W32])
                    halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
                    (by simp [stepFlatOp, hop, MemExpr.eval, ConstExpr.interp!, hlt, haddr])
                    fun dm' hdm' =>
                      have hstEq : ({ regs := st.regs.set rd (.bv e), dO4 := some e, dstW :=
                        st.dstW } : KSymState) =
                          { st with regs := st.regs.set rd (.bv e) } := by
                        cases st; dsimp only at hd; rw [hd]
                      hcont _ stk dm' (hstEq ▸ hag.withReg rd _ _ fun _ hw => by
                        simp only [SymVal.eval, Option.some.injEq] at hw
                        rw [← hw]; exact hag.dO4Ok e hd) hdm'
              · have hb50 : (w + immv.toBitVec.toNat / 4 == 50) = false := by simp [h50eq]
                rw [hb50] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
                by_cases h51eq : w + immv.toBitVec.toNat / 4 = 51
                · have hb51 : (w + immv.toBitVec.toNat / 4 == 51) = true := by simp [h51eq]
                  rw [hb51] at hstep
                  simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
                  rcases hstep with ⟨rfl, rfl⟩; rw [h51eq] at haddr
                  have hlt : srcOff + 51 < stk.length := by
                    have := hag.stkLen; have := hag.srcOk; omega
                  refine stepFlatOp_sound (hint := .stk (srcOff + 51))
                    (rf' := rf.set rd (stk[srcOff + 51]'hlt)) (stk' := stk)
                    (Δ := [.fetch (b + BitVec.ofNat 32 off) sz,
                      .load (kStkBase + BitVec.ofNat 32 (4 * (srcOff + 51))) .W32])
                    halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
                    (by simp [stepFlatOp, hop, MemExpr.eval, ConstExpr.interp!, hlt, haddr])
                    fun dm' hdm' => hcont _ stk dm'
                      (hag.withReg rd _ _ fun _ hw => by
                        simp only [SymVal.eval, Nat.add_zero, Option.some.injEq] at hw
                        rw [← hw]; exact hag.rcPtrOk) hdm'
                · have hb51 : (w + immv.toBitVec.toNat / 4 == 51) = false := by simp [h51eq]
                  rw [hb51] at hstep; simp only [Bool.false_eq_true,
                    ↓reduceIte] at hstep; cases hstep
        | roPtr w =>
          rw [h1] at hstep; dsimp only at hstep; have hr1 := hag.regsOk base _ (by rw [h1]; rfl)
          have haddr : rf.get base + immv.toBitVec.setWidth 32 =
              roBase + BitVec.ofNat 32 (4 * (2 * r + (w + immv.toBitVec.toNat / 4))) := by
            rw [hr1, himm32, BitVec.add_assoc, ← BitVec.ofNat_add]
            congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
            have hm : 4 * (2 * r + w) + immv.toBitVec.toNat =
                4 * (2 * r + (w + immv.toBitVec.toNat / 4)) := by omega
            rw [hm]
          by_cases h0 : w + immv.toBitVec.toNat / 4 = 0
          · have hb0 : (w + immv.toBitVec.toNat / 4 == 0) = true := by simp [h0]
            rw [hb0] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩; simp only [h0, Nat.add_zero] at haddr
            have hlt : 2 * r < ro.length := by omega
            dsimp only [evalKLeak] at hcont; rw [Nat.add_zero] at hcont
            refine stepFlatOp_sound (hint := .ro (2 * r))
              (rf' := rf.set rd (ro[2 * r]'hlt)) (stk' := stk)
              (Δ := [.fetch (b + BitVec.ofNat 32 off) sz,
                .load (roBase + BitVec.ofNat 32 (4 * (2 * r))) .W32])
              halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
              (by simp [stepFlatOp, hop, MemExpr.eval, ConstExpr.interp!, hlt, haddr])
              fun dm' hdm' => hcont _ stk dm'
                (hag.withReg rd _ _ fun _ hw => by
                  simp only [SymVal.eval, SymBV32.eval, Option.some.injEq] at hw; rw [← hw,
                    hrcE]) hdm'
          · have hb0 : (w + immv.toBitVec.toNat / 4 == 0) = false := by
              simp only [beq_eq_false_iff_ne]; exact h0
            rw [hb0] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases h1eq : w + immv.toBitVec.toNat / 4 = 1
            · have hb1 : (w + immv.toBitVec.toNat / 4 == 1) = true := by simp [h1eq]
              rw [hb1] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl⟩; rw [h1eq] at haddr; have hlt : 2 * r + 1 < ro.length :=
                by omega
              refine stepFlatOp_sound (hint := .ro (2 * r + 1))
                (rf' := rf.set rd (ro[2 * r + 1]'hlt)) (stk' := stk)
                (Δ := [.fetch (b + BitVec.ofNat 32 off) sz,
                  .load (roBase + BitVec.ofNat 32 (4 * (2 * r + 1))) .W32])
                halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
                (by simp [stepFlatOp, hop, MemExpr.eval, ConstExpr.interp!, hlt, haddr])
                fun dm' hdm' => hcont _ stk dm'
                  (hag.withReg rd _ _ fun _ hw => by
                    simp only [SymVal.eval, SymBV32.eval, Option.some.injEq] at hw; rw [← hw,
                      hrcO]) hdm'
            · have hb1 : (w + immv.toBitVec.toNat / 4 == 1) = false := by simp [h1eq]
              rw [hb1] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
              by_cases h2eq : w + immv.toBitVec.toNat / 4 = 2
              · have hb2 : (w + immv.toBitVec.toNat / 4 == 2) = true := by simp [h2eq]
                rw [hb2] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨rfl, rfl⟩; rw [h2eq] at haddr; have hlt :
                  2 * r + 2 < ro.length := by omega
                refine stepFlatOp_sound (hint := .ro (2 * r + 2))
                  (rf' := rf.set rd (ro[2 * r + 2]'hlt)) (stk' := stk)
                  (Δ := [.fetch (b + BitVec.ofNat 32 off) sz,
                    .load (roBase + BitVec.ofNat 32 (4 * (2 * r + 2))) .W32])
                  halB hfitB hoff halStk hfitStk halRo hfitRo hdec hmem
                  (by simp [stepFlatOp, hop, MemExpr.eval, ConstExpr.interp!, hlt, haddr])
                  fun dm' hdm' => hcont _ stk dm'
                    (hag.withReg rd _ _ fun _ hw => by
                      simp only [SymVal.eval, SymBV32.eval, Option.some.injEq] at hw
                      rw [← hw, hrcN]) hdm'
              · have hb2 : (w + immv.toBitVec.toNat / 4 == 2) = false := by simp [h2eq]
                rw [hb2] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
        | _ => rw [h1] at hstep; cases hstep
      · cases hstep
    | _ => simp [stepKRoundOp] at hstep
  case SW rs2 dst =>
    exact stepKRoundOp_sw_sound halB hfitB hoff halRo hfitRo hdisj hop hdec hstep hag hmem hcont
  all_goals simp [stepKRoundOp] at hstep

private theorem fetchHalfStream_sz {hs rest : List (BitVec 16)} {sz : Nat} {ins : Instr}
    (hf : fetchHalfStream hs = some (sz, ins, rest)) : sz = 2 ∨ sz = 4 := by
  cases hs with
  | nil => cases hf
  | cons lo16 tl =>
    dsimp only [fetchHalfStream] at hf
    by_cases h32 : (lo16.extractLsb' 0 2 == 3#2) = true
    · rw [ite_eq_left h32] at hf
      cases tl with
      | nil => cases hf
      | cons hi16 rest2 =>
        dsimp only at hf
        cases hd : decode32 Config.rv32imc.xlen (hi16 ++ lo16) with
        | none => rw [hd] at hf; cases hf
        | some ins' =>
            rw [hd] at hf; injection hf with h; injection h with hsz; exact Or.inr hsz.symm
    · rw [ite_eq_right h32] at hf
      cases hd : decode16 Config.rv32imc.xlen lo16 with
      | none => rw [hd] at hf; cases hf
      | some ins' => rw [hd] at hf; injection hf with h; injection h with hsz; exact Or.inl hsz.symm

theorem runHalfsSym_sound {ws : List (BitVec 32)} {b roBase : BitVec 32}
    {srcOff dstOff r n k k' : Nat} {hs' : List (BitVec 16)}
    {s : BiState} {rcE rcO rcN : BitVec 32} {st st' : KSymState} {acc acc' : List KLeakOp}
    {rf : RegFile 32} {stk0 stk ro : List (BitVec 32)} {dm : Mem 32} {csrs : CsrFile 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halB : b.toNat % 4 = 0) (hfitB : b.toNat + 4 * ws.length ≤ 0x1000)
    (halRo : roBase.toNat % 4 = 0) (hfitRo : roBase.toNat + 4 * ro.length ≤ 0x1000)
    (hdisj : (srcOff = 8 ∧ dstOff = 60) ∨ (srcOff = 60 ∧ dstOff = 8))
    (hr : r < 24) (hroLen : ro.length = 53)
    (hrcE : ro[2 * r]'(by omega) = rcE) (hrcO : ro[2 * r + 1]'(by omega) = rcO)
    (hrcN : ro[2 * r + 2]'(by omega) = rcN)
    (hkle : k ≤ 2 * ws.length)
    (hrun : runHalfsSym n k ((wordsToHalfwords ws).drop k) st acc = some (k', hs', st', acc'))
    (hag : KSymAgree roBase srcOff dstOff r s rcE rcO rcN st rf stk0 stk)
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (hcont : ∀ rf' stk' dm',
      k' ≤ 2 * ws.length →
      hs' = (wordsToHalfwords ws).drop k' →
      KSymAgree roBase srcOff dstOff r s rcE rcO rcN st' rf' stk0 stk' →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆ Eq (words32Mem roBase ro) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (wordsToByteArray ws) b) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 (2 * k'))⟩,
         tr ++ evalKLeak b roBase srcOff dstOff r acc'.reverse⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (wordsToByteArray ws) b) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 (2 * k))⟩,
       tr ++ evalKLeak b roBase srcOff dstOff r acc.reverse⟩ := by
  induction n generalizing k st acc rf stk dm with
  | zero =>
    simp only [runHalfsSym, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl, rfl⟩
    exact hcont rf stk dm hkle rfl hag hmem
  | succ m ih =>
    unfold runHalfsSym at hrun
    cases hf : fetchHalfStream ((wordsToHalfwords ws).drop k) with
    | none => rw [hf] at hrun; cases hrun
    | some p =>
      rcases p with ⟨sz, ins, rest⟩; rw [hf] at hrun; dsimp only at hrun
      obtain ⟨hoff, hdec, hrest⟩ := fetchHalfStream_sound (by omega) hf
      cases hs : stepKRoundOp (2 * k) sz ins.op st with
      | none => rw [hs] at hrun; cases hrun
      | some r1 =>
        rcases r1 with ⟨st1, lk1⟩; rw [hs] at hrun; dsimp only at hrun
        have hsz24 : sz = 2 ∨ sz = 4 := fetchHalfStream_sz hf
        have hkNextLe : k + sz / 2 ≤ 2 * ws.length := by
          have hlen := wordsToHalfwords_length ws
          cases hdrop : (wordsToHalfwords ws).drop k with
          | nil => rw [hdrop] at hf; cases hf
          | cons a tl =>
            rw [hdrop] at hf
            have hlt1 : k < (wordsToHalfwords ws).length :=
              Nat.lt_of_not_le fun hge => by rw [List.drop_eq_nil_of_le hge] at hdrop; cases hdrop
            rcases hsz24 with rfl | rfl
            · omega
            · dsimp only [fetchHalfStream] at hf
              split at hf
              · cases tl with
                | nil => cases hf
                | cons b tl2 =>
                  have hlt2 : k + 1 < (wordsToHalfwords ws).length := by
                    have hlenD : ((wordsToHalfwords ws).drop k).length =
                        (wordsToHalfwords ws).length - k := List.length_drop ..
                    rw [hdrop] at hlenD; simp at hlenD; omega
                  omega
              · cases hd16 : decode16 Config.rv32imc.xlen a <;> rw [hd16] at hf <;> cases hf
        refine stepKRoundOp_sound halB (by rw [wordsToByteArray_size]; exact hfitB) hoff
          halRo hfitRo hdisj hr hroLen hrcE hrcO hrcN hdec hs hag hmem
          fun rf1 stk1 dm1 hag1 hdm1 => ?_
        have hadd : b + BitVec.ofNat 32 (2 * k) + BitVec.ofNat 32 sz =
            b + BitVec.ofNat 32 (2 * (k + sz / 2)) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
        have hrev : (lk1.reverse ++ acc).reverse = acc.reverse ++ lk1 := by
          rw [List.reverse_append, List.reverse_reverse]
        rw [hadd, List.append_assoc, ← evalKLeak_append, ← hrev]
        rw [hrest] at hrun
        exact ih hkNextLe hrun hag1 hdm1

theorem runHalfsSymSeq_sound {ws : List (BitVec 32)} {b roBase : BitVec 32}
    {srcOff dstOff r k k' : Nat} {ns : List Nat} {hs' : List (BitVec 16)}
    {s : BiState} {rcE rcO rcN : BitVec 32} {st st' : KSymState} {acc acc' : List KLeakOp}
    {rf : RegFile 32} {stk0 stk ro : List (BitVec 32)} {dm : Mem 32} {csrs : CsrFile 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halB : b.toNat % 4 = 0) (hfitB : b.toNat + 4 * ws.length ≤ 0x1000)
    (halRo : roBase.toNat % 4 = 0) (hfitRo : roBase.toNat + 4 * ro.length ≤ 0x1000)
    (hdisj : (srcOff = 8 ∧ dstOff = 60) ∨ (srcOff = 60 ∧ dstOff = 8))
    (hr : r < 24) (hroLen : ro.length = 53)
    (hrcE : ro[2 * r]'(by omega) = rcE) (hrcO : ro[2 * r + 1]'(by omega) = rcO)
    (hrcN : ro[2 * r + 2]'(by omega) = rcN)
    (hkle : k ≤ 2 * ws.length)
    (hrun : runHalfsSymSeq ns k ((wordsToHalfwords ws).drop k) st acc = some (k', hs', st', acc'))
    (hag : KSymAgree roBase srcOff dstOff r s rcE rcO rcN st rf stk0 stk)
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (hcont : ∀ rf' stk' dm',
      k' ≤ 2 * ws.length →
      hs' = (wordsToHalfwords ws).drop k' →
      KSymAgree roBase srcOff dstOff r s rcE rcO rcN st' rf' stk0 stk' →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆ Eq (words32Mem roBase ro) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (wordsToByteArray ws) b) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 (2 * k'))⟩,
         tr ++ evalKLeak b roBase srcOff dstOff r acc'.reverse⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (wordsToByteArray ws) b) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 (2 * k))⟩,
       tr ++ evalKLeak b roBase srcOff dstOff r acc.reverse⟩ := by
  induction ns generalizing k st acc rf stk dm with
  | nil =>
    simp only [runHalfsSymSeq, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl, rfl⟩
    exact hcont rf stk dm hkle rfl hag hmem
  | cons n rest ih =>
    unfold runHalfsSymSeq at hrun
    cases h1 : runHalfsSym n k ((wordsToHalfwords ws).drop k) st acc with
    | none => rw [h1] at hrun; cases hrun
    | some p1 =>
      rcases p1 with ⟨k1, hs1, st1, acc1⟩; rw [h1] at hrun; dsimp only at hrun
      refine runHalfsSym_sound halB hfitB halRo hfitRo hdisj hr hroLen hrcE hrcO hrcN
        hkle h1 hag hmem fun rf1 stk1 dm1 hkle1 hd1 hag1 hdm1 => ?_
      rw [hd1] at hrun
      exact ih hkle1 hrun hag1 hdm1

/-! ## 4. Kernel `decide` Certificate for the Entire 543-Insn `.Lk_round` Body (~15s!) -/

noncomputable def checkKRoundBody : Bool :=
  match runKRoundHalfs543 with
  | none => false
  | some (_, hs', st', _) =>
    hs'.isEmpty &&
    st'.regs.get .sp == .dstPtr 0 &&
    st'.regs.get .s0 == .srcPtr 0 &&
    st'.regs.get .a0 == .bv .rcNext &&
    lookupDst st'.dstW 51 == some (.roPtr 2) &&
    (List.range 25).all fun k =>
      if hk : k < 25 then
        lookupDst st'.dstW k == some (.bv (symBiCompRound false ⟨k, hk⟩)) &&
        lookupDst st'.dstW (25 + k) == some (.bv (symBiCompRound true ⟨k, hk⟩))
      else false

theorem checkKRoundBody_ok : checkKRoundBody = true := by decide

noncomputable def kRoundLeakPlan : List KLeakOp :=
  match runKRoundHalfs543 with
  | some (_, _, _, lkRev) => lkRev.reverse
  | none => []

/-! ## 5. Single-Round & Full 24-Round `keccakF1600_ct` Theorem -/

theorem keccakRound_ct {subrBase roBase : BitVec 32} {srcOff dstOff r : Nat}
    {s : BiState} {rf : RegFile 32} {stk ro : List (BitVec 32)}
    {dm : Mem 32} {csrs : CsrFile 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + 1768 ≤ 0x1000)
    (halRo : roBase.toNat % 4 = 0) (hfitRo : roBase.toNat + 4 * ro.length ≤ 0x1000)
    (hdisj : (srcOff = 8 ∧ dstOff = 60) ∨ (srcOff = 60 ∧ dstOff = 8))
    (hr : r < 24) (hroLen : ro.length = 53)
    (hsp : rf.get .sp = kStkBase + BitVec.ofNat 32 (4 * srcOff))
    (hs0 : rf.get .s0 = kStkBase + BitVec.ofNat 32 (4 * dstOff))
    (hbuf : HasBiBuf stk srcOff s)
    (hrcPtr : stk[srcOff + 51]'(by
      rw [hbuf.stkLen]; rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) =
      roBase + BitVec.ofNat 32 (4 * (2 * r)))
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (hcont : ∀ rf' stk' dm',
      (hbuf' : HasBiBuf stk' dstOff
        (biCompRound (ro[2 * r]'(by omega)) (ro[2 * r + 1]'(by omega)) s)) →
      stk'[dstOff + 51]'(by
        rw [hbuf'.stkLen]; rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) =
        roBase + BitVec.ofNat 32 (4 * (2 * r + 2)) →
      rf'.get .sp = kStkBase + BitVec.ofNat 32 (4 * dstOff) →
      rf'.get .s0 = kStkBase + BitVec.ofNat 32 (4 * srcOff) →
      rf'.get .a0 = ro[2 * r + 2]'(by omega) →
      (∀ i (hi : i < 244), (i < 8 ∨ 112 ≤ i) →
        stk'[i]'(by rw [hbuf'.stkLen]; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆ Eq (words32Mem roBase ro) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (subrBase + 0x6d4#32)⟩,
         tr ++ evalKLeak (subrBase + 0x110#32) roBase srcOff dstOff r kRoundLeakPlan⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (subrBase + 0x110#32)⟩, tr⟩ := by
  let br := subrBase + 0x110#32
  have hsub := subImageAt_kRound subrBase hfitSub
  have halBr : br.toNat % 4 = 0 := by
    dsimp only [br]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfitBr : br.toNat + 4 * kRoundWords.length ≤ 0x1000 := by
    rw [kRoundWords_len]; dsimp only [br]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hchk := checkKRoundBody_ok
  unfold checkKRoundBody at hchk
  cases hrun : runKRoundHalfs543 with
  | none => rw [hrun] at hchk; cases hchk
  | some res =>
    rcases res with ⟨k', hs', st', lk⟩; rw [hrun] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hEmp, hsp'⟩, hs0'⟩, ha0'⟩, hrc'⟩, hall⟩
    have hlkEq : kRoundLeakPlan = lk.reverse := by unfold kRoundLeakPlan; rw [hrun]
    rw [hlkEq] at hcont
    have hag0 : KSymAgree roBase srcOff dstOff r s
        (ro[2 * r]'(by omega)) (ro[2 * r + 1]'(by omega)) (ro[2 * r + 2]'(by omega))
        kSymInit rf stk stk :=
      ⟨hbuf.stkLen, hbuf.stkLen, by rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega,
       by rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega,
       (fun reg v hv => by
         cases reg <;> simp [kSymInit, Vec32.get, SymVal.eval, SymBV32.eval] at hv
         · subst hv; exact RegFile.get_x0 rf
         · subst hv; exact hsp
         · subst hv; exact hs0),
       hbuf.evenOk, hbuf.oddOk, (fun _ h => by cases h), hrcPtr, (fun _ _ _ _ h => by cases h),
       fun _ _ _ _ => rfl⟩
    unfold runKRoundHalfs543 at hrun
    have hw0 : wordsToHalfs8 kRoundWords = (wordsToHalfwords kRoundWords).drop 0 := by
      rw [wordsToHalfs8_eq, List.drop_zero]
    rw [hw0] at hrun
    have hSubR : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x kRoundImg br)
        (fun stF => ∃ rf' stk' dm',
          stF = ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (subrBase + 0x6d4#32)⟩,
            tr ++ evalKLeak br roBase srcOff dstOff r lk.reverse⟩ ∧
          KSymAgree roBase srcOff dstOff r s
            (ro[2 * r]'(by omega)) (ro[2 * r + 1]'(by omega)) (ro[2 * r + 2]'(by omega))
            st' rf' stk stk' ∧
          (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆ Eq (words32Mem roBase ro) ⋆ R))
        ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (br + BitVec.ofNat 32 (2 * 0))⟩,
         tr ++ evalKLeak br roBase srcOff dstOff r [].reverse⟩ := by
      refine runHalfsSymSeq_sound halBr hfitBr halRo hfitRo hdisj hr hroLen rfl rfl rfl
        (Nat.zero_le _) hrun hag0 hmem fun rf' stk' dm' hkle' hdrop' hag' hdm' => ?_
      have hk738 : k' = 738 := by
        have hlen := wordsToHalfwords_length kRoundWords
        rw [kRoundWords_len] at hlen hkle'
        have hnil : (wordsToHalfwords kRoundWords).drop k' = [] := by
          rw [← hdrop']; exact List.isEmpty_iff.mp hEmp
        have hge : (wordsToHalfwords kRoundWords).length ≤ k' := by
          have := congrArg List.length hnil; simp at this; omega
        omega
      rw [hk738]
      have hpcEnd : br + BitVec.ofNat 32 (2 * 738) = subrBase + 0x6d4#32 := by
        dsimp only [br]; rw [BitVec.add_assoc]; rfl
      rw [hpcEnd]
      exact .done _ ⟨rf', stk', dm', rfl, hag', hdm'⟩
    simp only [List.reverse_nil, evalKLeak, List.append_nil] at hSubR
    rw [show subrBase + 0x110#32 = br + BitVec.ofNat 32 (2 * 0) by
      dsimp only [br]; rw [Nat.mul_zero]; exact (BitVec.add_zero br).symm]
    refine eventually_bind (eventually_byteStepCT_subimage hsub hSubR) ?_
    rintro _ ⟨rf', stk', dm', rfl, hag', hdm'⟩
    have hlanes : HasBiBuf stk' dstOff
        (biCompRound (ro[2 * r]'(by omega)) (ro[2 * r + 1]'(by omega)) s) := by
      refine ⟨hag'.stkLen, by have := hag'.dstOk; omega, fun i => ?_, fun i => ?_⟩
      · have hi := List.all_eq_true.mp hall i.val (List.mem_range.mpr i.isLt)
        simp only [i.isLt, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hi
        rw [hag'.dstWOk i.val (by omega) _ _ hi.1 rfl, symBiCompRound_eval]; rfl
      · have hi := List.all_eq_true.mp hall i.val (List.mem_range.mpr i.isLt)
        simp only [i.isLt, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hi
        have hidx : dstOff + 25 + i.val = dstOff + (25 + i.val) := by omega
        have hw := hag'.dstWOk (25 + i.val) (by omega) _ _ hi.2 rfl
        have heq : stk'[dstOff + 25 + i.val]'(by rw [hag'.stkLen]; have := hag'.dstOk; omega) =
            stk'[dstOff + (25 + i.val)]'(by rw [hag'.stkLen]; have := hag'.dstOk; omega) := by
          congr 1
        rw [heq, hw, symBiCompRound_eval]; rfl
    exact hcont rf' stk' dm' hlanes (hag'.dstWOk 51 (by omega) (.roPtr 2) _ hrc' rfl)
      (hag'.regsOk .sp _ (by rw [hsp']; rfl)) (hag'.regsOk .s0 _ (by rw [hs0']; rfl))
      (hag'.regsOk .a0 _ (by rw [ha0']; rfl))
      (fun i hi hout => hag'.presOk i hi (by rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (by rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)) hdm'

noncomputable def kF1600LeakTrace (subrBase roBase : BitVec 32) : LeakTrace 32 :=
  let bp := subrBase + 0x0f4#32
  let br := subrBase + 0x110#32
  let be := subrBase + 0x6d4#32
  let pro : LeakTrace 32 :=
    [.fetch (bp + 0#32) 4, .fetch (bp + 4#32) 4, .store (kStkBase + 448#32) .W32,
     .fetch (bp + 8#32) 4, .store (kStkBase + 452#32) .W32,
     .fetch (bp + 12#32) 4, .store (kStkBase + 456#32) .W32,
     .fetch (bp + 16#32) 4, .fetch (bp + 20#32) 4, .fetch (bp + 24#32) 2,
     .fetch (bp + 26#32) 2, .store (kStkBase + 236#32) .W32]
  let rounds : LeakTrace 32 :=
    ((List.range 24).map fun r =>
      let srcOff := if r % 2 == 0 then 8 else 60
      let dstOff := if r % 2 == 0 then 60 else 8
      evalKLeak br roBase srcOff dstOff r kRoundLeakPlan ++
      [.fetch (be + 0#32) 4, .branch (r < 23)]).flatten
  let epi : LeakTrace 32 :=
    [.fetch (be + 4#32) 4, .load (kStkBase + 448#32) .W32,
     .fetch (be + 8#32) 4, .load (kStkBase + 452#32) .W32,
     .fetch (be + 12#32) 4, .load (kStkBase + 456#32) .W32,
     .fetch (be + 16#32) 2, .fetch (be + 18#32) 2]
  pro ++ rounds ++ epi

private theorem list_getD_eq_getElem {α : Type} (xs : List α) (i : Nat) (h : i < xs.length)
    (d : α) : xs.getD i d = xs[i]'h := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private theorem sharedRodata_rc_slt (r : Nat) (hr : r < 24) :
    (!((sharedRodataWords[2 * r + 2]'(by rw [sharedRodataWords_len]; omega)).slt 0#32)) =
      decide (r < 23) := by
  have hall : (List.range 24).all (fun k =>
      (!(sharedRodataWords.getD (2 * k + 2) 0#32).slt 0#32) == decide (k < 23)) = true := by decide
  have hk := List.all_eq_true.mp hall r (List.mem_range.mpr hr)
  simp only [beq_iff_eq] at hk
  rw [list_getD_eq_getElem sharedRodataWords (2 * r + 2)
    (by rw [sharedRodataWords_len]; omega) 0#32] at hk
  exact hk

/-- **Relocatable Full 24-Round `CTByteSem` Theorem (`keccakF1600_ct`):**
Executes `keccak_f1600` (`sharedCoreImg`, `+0x0f4..+0x6e8`) for arbitrary aligned `subrBase` with
`roBase = subrBase + 0x6e8#32` and `ro = sharedRodataWords`, computing exact
`encodeCompState (keccakF1600 st)` in `stk[8..57]`, restoring `ra, sp, s0, s1`, preserving all
stack slots outside `stk[8..114]` (including `OUT_BUF` & `K_SEED_BUF`), and emitting the 100%
secret-independent `LeakTrace 32` `kF1600LeakTrace subrBase roBase ++ [.jalr (ra &&& ~~~1#32)]`. -/
theorem keccakF1600_ct {subrBase : BitVec 32} {st : KeccakState} {rf : RegFile 32}
    {stk : List (BitVec 32)} {dm : Mem 32} {csrs : CsrFile 32} {R : Mem 32 → Prop}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + 1768 ≤ 0x1000)
    (hfitRo : (subrBase + 0x6e8#32).toNat + 4 * sharedRodataWords.length ≤ 0x1000)
    (hsp : rf.get .sp = kStkBase)
    (hretEven : (rf.get .ra &&& ~~~1#32).toNat % 2 = 0)
    (hbuf : HasBiBuf stk 8 (encodeCompState st))
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆
      Eq (words32Mem (subrBase + 0x6e8#32) sharedRodataWords) ⋆ R)
    (hcont : ∀ rf' stk' dm',
      (hbuf' : HasBiBuf stk' 8 (encodeCompState (keccakF1600 st))) →
      rf'.get .ra = rf.get .ra → rf'.get .sp = kStkBase →
      rf'.get .s0 = rf.get .s0 → rf'.get .s1 = rf.get .s1 →
      (∀ i (hi : i < 244), (i < 8 ∨ 115 ≤ i) →
        stk'[i]'(by rw [hbuf'.stkLen]; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
        Eq (words32Mem (subrBase + 0x6e8#32) sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩,
         tr ++ kF1600LeakTrace subrBase (subrBase + 0x6e8#32) ++
           [.jalr (rf.get .ra &&& ~~~1#32)]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (subrBase + 0x0f4#32)⟩, tr⟩ := by
  let bp := subrBase + 0x0f4#32
  let br := subrBase + 0x110#32
  let be := subrBase + 0x6d4#32
  let roBase := subrBase + 0x6e8#32
  have hsubP := subImageAt_kPro subrBase hfitSub
  have hsubE := subImageAt_kEpi subrBase hfitSub
  have halBp : bp.toNat % 4 = 0 := by
    dsimp only [bp]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hszP : kProImg.size = 28 := by decide
  have hfitBp : bp.toNat + kProImg.size ≤ 0x1000 := by
    rw [hszP]; dsimp only [bp]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have halBe : be.toNat % 4 = 0 := by
    dsimp only [be]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hszE : kEpiImg.size = 20 := by decide
  have hfitBe : be.toNat + kEpiImg.size ≤ 0x1000 := by
    rw [hszE]; dsimp only [be]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have halRo : roBase.toNat % 4 = 0 := by
    dsimp only [roBase]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hstkFit : kStkBase.toNat + 4 * stk.length ≤ 0x1000 := by rw [hbuf.stkLen]; decide
  -- Phase 1: 8-insn prologue via 7-word `kProImg`
  have hfP0 : fetchAtOff kProImg 0 = some (4, ⟨.ADDI .sp .sp (.int64 32)⟩) := by decide
  have hfP1 : fetchAtOff kProImg 4 = some (4, ⟨.SW .ra ⟨.sp, .int64 416⟩⟩) := by decide
  have hfP2 : fetchAtOff kProImg 8 = some (4, ⟨.SW .s0 ⟨.sp, .int64 420⟩⟩) := by decide
  have hfP3 : fetchAtOff kProImg 12 = some (4, ⟨.SW .s1 ⟨.sp, .int64 424⟩⟩) := by decide
  have hfP4 : fetchAtOff kProImg 16 = some (4, ⟨.AUIPC .a4 (.int64 0)⟩) := by decide
  have hfP5 : fetchAtOff kProImg 20 = some (4, ⟨.ADDI .a4 .a4 (.int64 1508)⟩) := by decide
  have hfP6 : fetchAtOff kProImg 24 = some (2, ⟨.ADDI .s0 .sp (.int64 208)⟩) := by decide
  have hfP7 : fetchAtOff kProImg 26 = some (2, ⟨.SW .a4 ⟨.sp, .int64 204⟩⟩) := by decide
  let stkP := (((stk.set 112 (rf.get .ra)).set 113 (rf.get .s0)).set 114 (rf.get .s1)).set 59 roBase
  let rfP := ((rf.set .sp (kStkBase + 32#32)).set .a4 roBase).set .s0 (kStkBase + 240#32)
  let hHintP : Nat → Operation → FlatHint := fun k _ =>
    match k with | 1 => .stk 112 | 2 => .stk 113 | 3 => .stk 114 | 7 => .stk 59 | _ => .none
  let proLeak : LeakTrace 32 :=
    [.fetch (bp + 0#32) 4, .fetch (bp + 4#32) 4, .store (kStkBase + 448#32) .W32,
     .fetch (bp + 8#32) 4, .store (kStkBase + 452#32) .W32,
     .fetch (bp + 12#32) 4, .store (kStkBase + 456#32) .W32,
     .fetch (bp + 16#32) 4, .fetch (bp + 20#32) 4, .fetch (bp + 24#32) 2,
     .fetch (bp + 26#32) 2, .store (kStkBase + 236#32) .W32]
  have hProEval : evalAutoBlock kProImg bp kStkBase roBase hHintP 8 0 0
      rf stk sharedRodataWords = some (28, rfP, stkP, proLeak) := by
    have hi32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
    have hi416 : (416 : Int64).toBitVec.setWidth 32 = 416#32 := by decide
    have hi420 : (420 : Int64).toBitVec.setWidth 32 = 420#32 := by decide
    have hi424 : (424 : Int64).toBitVec.setWidth 32 = 424#32 := by decide
    have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hi1508 : (1508 : Int64).toBitVec.setWidth 32 = 1508#32 := by decide
    have hi208 : (208 : Int64).toBitVec.setWidth 32 = 208#32 := by decide
    have hi204 : (204 : Int64).toBitVec.setWidth 32 = 204#32 := by decide
    have hrc : bp + 16#32 + (0#32 <<< 12) + 1508#32 = roBase := by
      dsimp only [bp, roBase]
      rw [show (0#32 <<< 12) = 0#32 by decide, BitVec.add_zero, BitVec.add_assoc,
        BitVec.add_assoc]; rfl
    have hlen : stk.length = 244 := hbuf.stkLen
    cases rf; dsimp only [RegFile.get] at hsp; subst hsp
    simp +decide only [evalAutoBlock, ↓reduceIte, hfP0, hfP1, hfP2, hfP3, hfP4, hfP5,
      hfP6, hfP7, stepFlatOp, hHintP, MemExpr.eval, ConstExpr.interp!, hi32, hi416, hi420, hi424,
      hi0, hi1508, hi208, hi204, RegFile.get, RegFile.set, List.length_set, hlen, hrc,
      List.cons_append, List.nil_append, rfP, stkP, proLeak, kStkBase]
    rfl
  have hProRun : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x kProImg bp)
      (fun stP => ∃ dmP, stP = ⟨⟨{ regs := rfP, dmem := dmP, csrs := csrs }, pcOf32 br⟩,
        tr ++ proLeak⟩ ∧
        (dmP =⋆ Eq (words32Mem kStkBase stkP) ⋆ Eq (words32Mem roBase sharedRodataWords) ⋆ R))
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (bp + 0#32)⟩, tr⟩ := by
    refine evalAutoBlock_sound halBp hfitBp (by decide) hstkFit halRo hfitRo
      hmem hProEval fun dmP hdmP => ?_
    rw [show bp + BitVec.ofNat 32 28 = br by dsimp only [bp, br]; rw [BitVec.add_assoc]; rfl]
    exact .done _ ⟨dmP, rfl, hdmP⟩
  rw [show subrBase + 0x0f4#32 = bp + 0#32 by dsimp only [bp]; exact (BitVec.add_zero bp).symm]
  refine eventually_bind (eventually_byteStepCT_subimage hsubP hProRun) ?_
  rintro _ ⟨dmP, rfl, hdmP⟩
  -- Phase 2: 24-round induction (`r = 0..23`)
  -- Generalize `kRoundLeakPlan` into an opaque variable so defeq never unfolds it.
  have hMain : ∀ (lkPlan : List KLeakOp), kRoundLeakPlan = lkPlan →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
        ⟨⟨{ regs := rfP, dmem := dmP, csrs := csrs }, pcOf32 br⟩, tr ++ proLeak⟩ := by
    intro lkPlan hlkPlan
    let roundTr : Nat → LeakTrace 32 := fun k =>
      ((List.range k).map fun r =>
        let srcOff := if r % 2 == 0 then 8 else 60
        let dstOff := if r % 2 == 0 then 60 else 8
        evalKLeak br roBase srcOff dstOff r lkPlan ++
        [.fetch (be + 0#32) 4, .branch (r < 23)]).flatten
    let biAt : Nat → BiState := fun k =>
      (List.range k).foldl
        (fun acc r => biCompRound (sharedRodataWords.getD (2 * r) 0#32)
          (sharedRodataWords.getD (2 * r + 1) 0#32) acc) (encodeCompState st)
    have hLoop : ∀ (rem : Nat), rem ≤ 24 →
        ∀ (curBi : BiState) (rfC : RegFile 32) (stkC : List (BitVec 32)) (dmC : Mem 32)
          (hbufC : HasBiBuf stkC (if (24 - rem) % 2 == 0 then 8 else 60) curBi),
          curBi = biAt (24 - rem) →
          stkC[(if (24 - rem) % 2 == 0 then 8 else 60) + 51]'(by
            rw [hbufC.stkLen]; split <;> omega) =
            roBase + BitVec.ofNat 32 (4 * (2 * (24 - rem))) →
          rfC.get .sp = kStkBase + BitVec.ofNat 32 (4 * (if (24 - rem) % 2 == 0 then 8 else 60)) →
          rfC.get .s0 = kStkBase + BitVec.ofNat 32 (4 * (if (24 - rem) % 2 == 0 then 60 else 8)) →
          stkC[112]'(by rw [hbufC.stkLen]; omega) = rf.get .ra →
          stkC[113]'(by rw [hbufC.stkLen]; omega) = rf.get .s0 →
          stkC[114]'(by rw [hbufC.stkLen]; omega) = rf.get .s1 →
          (∀ i (hi : i < 244), (i < 8 ∨ 115 ≤ i) →
            stkC[i]'(by rw [hbufC.stkLen]; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) →
          (dmC =⋆ Eq (words32Mem kStkBase stkC) ⋆ Eq (words32Mem roBase sharedRodataWords) ⋆ R) →
          Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
            ⟨⟨{ regs := rfC, dmem := dmC, csrs := csrs },
              pcOf32 (if rem == 0 then be + 4#32 else br)⟩,
             tr ++ proLeak ++ roundTr (24 - rem)⟩ := by
      intro rem; induction rem with
      | zero =>
        intro _ curBi rfE stkE dmE hbufE hcurE _ hspE _ hraE hs0E hs1E hpresE hdmE
        simp only [Nat.sub_zero, beq_self_eq_true, ↓reduceIte] at hbufE hspE ⊢
        have hfE0 : fetchAtOff kEpiImg 4 = some (4, ⟨.LW .ra ⟨.sp, .int64 416⟩⟩) := by decide
        have hfE1 : fetchAtOff kEpiImg 8 = some (4, ⟨.LW .s0 ⟨.sp, .int64 420⟩⟩) := by decide
        have hfE2 : fetchAtOff kEpiImg 12 = some (4, ⟨.LW .s1 ⟨.sp, .int64 424⟩⟩) := by decide
        have hfE3 : fetchAtOff kEpiImg 16 = some (2, ⟨.ADDI .sp .sp (.int64 (-32))⟩) := by decide
        have hfE4 : fetchAtOff kEpiImg 18 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
        let rfE1 := (((rfE.set .ra (rf.get .ra)).set .s0 (rf.get .s0)).set .s1
          (rf.get .s1)).set .sp kStkBase
        let hHintE : Nat → Operation → FlatHint := fun k _ =>
          match k with | 0 => .stk 112 | 1 => .stk 113 | 2 => .stk 114 | _ => .none
        let epi4 : LeakTrace 32 :=
          [.fetch (be + 4#32) 4, .load (kStkBase + 448#32) .W32,
           .fetch (be + 8#32) 4, .load (kStkBase + 452#32) .W32,
           .fetch (be + 12#32) 4, .load (kStkBase + 456#32) .W32,
           .fetch (be + 16#32) 2]
        have hEpiEval : evalAutoBlock kEpiImg be kStkBase roBase hHintE 4 0 4
            rfE stkE sharedRodataWords = some (18, rfE1, stkE, epi4) := by
          have hlen : stkE.length = 244 := hbufE.stkLen
          have hsp32 : rfE.get .sp = kStkBase + 32#32 := by simpa using hspE
          have h112 : stkE[112]'(by rw [hlen]; omega) = rf.get .ra := hraE
          have h113 : stkE[113]'(by rw [hlen]; omega) = rf.get .s0 := hs0E
          have h114 : stkE[114]'(by rw [hlen]; omega) = rf.get .s1 := hs1E
          have hi416 : (416 : Int64).toBitVec.setWidth 32 = 416#32 := by decide
          have hi420 : (420 : Int64).toBitVec.setWidth 32 = 420#32 := by decide
          have hi424 : (424 : Int64).toBitVec.setWidth 32 = 424#32 := by decide
          have him32 : (-32 : Int64).toBitVec.setWidth 32 = (-32#32 : BitVec 32) := by decide
          cases rfE; dsimp only [RegFile.get] at hsp32; subst hsp32
          simp +decide only [evalAutoBlock, ↓reduceIte, ↓reduceDIte, hfE0, hfE1, hfE2, hfE3,
            stepFlatOp, hHintE, MemExpr.eval, ConstExpr.interp!, hi416, hi420, hi424, him32,
            RegFile.get, RegFile.set, hlen, h112, h113, h114, List.cons_append, List.nil_append,
            rfE1, epi4, kStkBase]
          rfl
        have hEpiRun : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x kEpiImg be)
            (fun stF => ∃ dmF, stF = ⟨⟨{ regs := rfE1, dmem := dmF, csrs := csrs },
              pcOf32 (rf.get .ra &&& ~~~1#32)⟩,
              tr ++ proLeak ++ roundTr 24 ++ epi4 ++
                [.fetch (be + 18#32) 2, .jalr (rf.get .ra &&& ~~~1#32)]⟩ ∧
              (dmF =⋆ Eq (words32Mem kStkBase stkE) ⋆ Eq (words32Mem roBase sharedRodataWords) ⋆ R))
            ⟨⟨{ regs := rfE, dmem := dmE, csrs := csrs }, pcOf32 (be + BitVec.ofNat 32 4)⟩,
             tr ++ proLeak ++ roundTr 24⟩ := by
          refine evalAutoBlock_sound halBe hfitBe (by decide) (by rw [hbufE.stkLen]; decide)
            halRo hfitRo hdmE hEpiEval fun dmF hdmF => ?_
          have hraF : rfE1.get .ra = rf.get .ra := by
            dsimp only [rfE1]
            rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
          refine stepReloc_jalr0 halBe hfitBe (by rw [hszE]; decide) hfE4 (hraF ▸ hretEven) ?_
          rw [hraF, RegFile.set_x0]
          exact .done _ ⟨dmF, rfl, hdmF⟩
        refine eventually_bind (eventually_byteStepCT_subimage hsubE hEpiRun) ?_
        rintro _ ⟨dmF, rfl, hdmF⟩
        have hbufFinal : HasBiBuf stkE 8 (encodeCompState (keccakF1600 st)) := by
          have hbi : curBi = encodeCompState (keccakF1600 st) :=
            hcurE.trans (biCompF1600_eq_keccakF1600 st)
          rwa [hbi] at hbufE
        have htrF : tr ++ proLeak ++ roundTr 24 ++ epi4 ++
            [.fetch (be + 18#32) 2, .jalr (rf.get .ra &&& ~~~1#32)] =
            tr ++ kF1600LeakTrace subrBase roBase ++ [.jalr (rf.get .ra &&& ~~~1#32)] := by
          unfold kF1600LeakTrace
          simp only [bp, br, be, roBase, proLeak, roundTr, epi4, hlkPlan, List.append_assoc,
            List.cons_append, List.nil_append]
        rw [htrF]
        exact hcont rfE1 stkE dmF hbufFinal
          (by dsimp only [rfE1]; rw [RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_same _ (by decide)])
          (RegFile.get_set_same _ (by decide) _)
          (by dsimp only [rfE1]; rw [RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
          (by dsimp only [rfE1]; rw [RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_same _ (by decide)])
          hpresE hdmF
      | succ rem' ih =>
        intro hle curBi rfC stkC dmC hbufC hcurC hrcC hspC hs0C hraC hs0Sav hs1Sav hpresC hdmC
        have hrLt : 24 - (rem' + 1) < 24 := by omega
        have hne0 : (rem' + 1 == 0) = false := rfl
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        let r := 24 - (rem' + 1)
        let srcOff := if r % 2 == 0 then 8 else 60
        let dstOff := if r % 2 == 0 then 60 else 8
        have hdisj : (srcOff = 8 ∧ dstOff = 60) ∨ (srcOff = 60 ∧ dstOff = 8) := by
          dsimp only [srcOff, dstOff]; split <;> simp
        refine keccakRound_ct halSub hfitSub halRo hfitRo hdisj hrLt sharedRodataWords_len
          hspC hs0C hbufC hrcC hdmC fun rf1 stk1 dm1 hbuf1 hrc1 hsp1 hs01 ha01 hpres1 hdm1 => ?_
        rw [hlkPlan]
        have hBack : be + 0#32 + (-1476 : Int64).toBitVec.setWidth 32 = br := by
          dsimp only [be, br]; rw [BitVec.add_zero, BitVec.add_assoc]; rfl
        have hFall : be + 0#32 + 4#32 = be + 4#32 := by rw [BitVec.add_zero]
        have hBgeStep : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x kEpiImg be)
            (· = ⟨⟨{ regs := rf1, dmem := dm1, csrs := csrs },
              pcOf32 (if rem' == 0 then be + 4#32 else br)⟩,
              tr ++ proLeak ++ roundTr (24 - rem')⟩)
            ⟨⟨{ regs := rf1, dmem := dm1, csrs := csrs }, pcOf32 (be + 0#32)⟩,
             tr ++ proLeak ++ roundTr r ++
               evalKLeak br roBase srcOff dstOff r lkPlan⟩ := by
          refine stepReloc_bge halBe hfitBe (by rw [hszE]; decide)
            (show fetchAtOff kEpiImg 0 = some (4, ⟨.BGE .a0 .x0 (.int64 (-1476))⟩) by decide)
            (fun _ => by
              rw [hBack]; dsimp only [br]; exact even_add_const subrBase 0x110 halSub (by omega) (by
              decide)) ?_
          dsimp only
          have htaken : (!(rf1.get .a0).slt (rf1.get .x0)) = decide (r < 23) := by
            rw [ha01, RegFile.get_x0]; exact sharedRodata_rc_slt r hrLt
          have hpcNext : (if (!(rf1.get .a0).slt (rf1.get .x0)) then
                be + 0#32 + (-1476 : Int64).toBitVec.setWidth 32 else be + 0#32 + 4#32) =
              (if rem' == 0 then be + 4#32 else br) := by
            rw [htaken, hBack, hFall]
            cases rem' with
            | zero => simp [r]
            | succ n =>
              have hlt23 : r < 23 := by omega
              simp [hlt23]
          have hTrEq : tr ++ proLeak ++ roundTr r ++
              evalKLeak br roBase srcOff dstOff r lkPlan ++
              [.fetch (be + 0#32) 4, .branch (!(rf1.get .a0).slt (rf1.get .x0))] =
              tr ++ proLeak ++ roundTr (24 - rem') := by
            rw [htaken, show 24 - rem' = r + 1 by omega]; dsimp only [roundTr]
            rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
              List.flatten_singleton]
            simp only [List.append_assoc, srcOff, dstOff]
          rw [hpcNext, hTrEq]; exact .done _ rfl
        rw [show subrBase + 0x6d4#32 =
          be + 0#32 by dsimp only [be]; exact (BitVec.add_zero be).symm]
        refine eventually_bind (eventually_byteStepCT_subimage hsubE hBgeStep) fun _ heq => ?_
        rw [heq]
        have hbiNext : biCompRound (sharedRodataWords[2 * r]'(by rw [sharedRodataWords_len]; omega))
            (sharedRodataWords[2 * r + 1]'(by rw [sharedRodataWords_len]; omega)) curBi =
            biAt (24 - rem') := by
          rw [hcurC, show 24 - rem' = r + 1 by omega]; dsimp only [biAt]
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            list_getD_eq_getElem sharedRodataWords (2 * r) (by rw [sharedRodataWords_len]; omega),
            list_getD_eq_getElem sharedRodataWords (2 * r +
              1) (by rw [sharedRodataWords_len]; omega)]
        have hpar : (if (24 - rem') % 2 == 0 then 8 else 60) = dstOff ∧
            (if (24 - rem') % 2 == 0 then 60 else 8) = srcOff := by
          dsimp only [srcOff, dstOff]
          have hmod : (24 - rem') % 2 = (r + 1) % 2 := by
            have heq : 24 - rem' = r + 1 := by omega
            rw [heq]
          rw [hmod]
          have h01 : r % 2 = 0 ∨ r % 2 = 1 := by omega
          rcases h01 with h0 | h1
          · have h1' : (r + 1) % 2 = 1 := by omega
            simp [h0, h1']
          · have h0' : (r + 1) % 2 = 0 := by omega
            simp [h1, h0']
        have hbuf1' : HasBiBuf stk1 (if (24 - rem') % 2 == 0 then 8 else 60)
            (biCompRound (sharedRodataWords[2 * r]'(by rw [sharedRodataWords_len]; omega))
              (sharedRodataWords[2 * r + 1]'(by rw [sharedRodataWords_len]; omega)) curBi) := by
          rw [hpar.1]; exact hbuf1
        have hrc1' : stk1[(if (24 - rem') % 2 == 0 then 8 else 60) + 51]'(by
              rw [hbuf1'.stkLen]; split <;> omega) =
            roBase + BitVec.ofNat 32 (4 * (2 * (24 - rem'))) := by
          have h51 : (if (24 - rem') % 2 == 0 then 8 else 60) + 51 = dstOff + 51 := by rw [hpar.1]
          have h4eq : 4 * (2 * (24 - (rem' + 1)) + 2) = 4 * (2 * (24 - rem')) := by omega
          simp only [h51, hrc1, h4eq]
        refine ih (by omega) _ rf1 stk1 dm1 hbuf1' hbiNext hrc1'
          (by rw [hpar.1]; exact hsp1) (by rw [hpar.2]; exact hs01)
          ((hpres1 112 (by omega) (by omega)).trans hraC)
          ((hpres1 113 (by omega) (by omega)).trans hs0Sav)
          ((hpres1 114 (by omega) (by omega)).trans hs1Sav)
          (fun i hi hout => (hpres1 i hi (by omega)).trans (hpresC i hi hout)) hdm1
    have hlen0 : stk.length = 244 := hbuf.stkLen
    have hbufP0 : HasBiBuf stkP (if (24 - 24) % 2 == 0 then 8 else 60) (encodeCompState st) := by
      simp only [Nat.sub_self, Nat.zero_mod, beq_self_eq_true, ↓reduceIte]
      refine ⟨by simp [stkP, hlen0], by decide, fun i => ?_, fun i => ?_⟩
      · have hi25 := i.isLt
        dsimp only [stkP]
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        exact hbuf.evenOk i
      · have hi25 := i.isLt
        dsimp only [stkP]
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        exact hbuf.oddOk i
    have hInit := hLoop 24 (Nat.le_refl 24) (encodeCompState st) rfP stkP dmP hbufP0 rfl
      (by simp [stkP])
      (by dsimp only [rfP]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]; rfl)
      (by dsimp only [rfP]; rw [RegFile.get_set_same _ (by decide)]; rfl)
      (by dsimp only [stkP]; rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_self])
      (by dsimp only [stkP]; rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_self])
      (by dsimp only [stkP]; rw [List.getElem_set_ne (by omega), List.getElem_set_self])
      (fun i hi hout => by
        dsimp only [stkP]
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]) hdmP
    have hTr0 : roundTr (24 - 24) = [] := rfl
    rw [hTr0, List.append_nil] at hInit
    exact hInit
  exact hMain kRoundLeakPlan rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
