/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakCoreDriver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2DoNtt

/-!
# BaoWeb `2K+1P` ML-KEM-768 Core 2 Macro Soundness & Byte/Word Bridges
(`Pqc.BaoWeb2k1p.MlKem768Primitives`)

Pure algebraic bridges connecting little-endian byte/word packing (`bytesToWordsLE`) and single-cmd
`Core2Cmd` macros (`LOAD`, `CBD+NTT`, `NTT`, `INTT`, `POLY_OP`, `ENC_COMP`/`cmpMode`, `DEC_DECOMP`,
`POP_FLAG`) directly to `BoringSsl.Ref.MlKem768`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Little-Endian Byte ↔ 32-Bit Word Packing Bridge -/

/-- Pack a byte list into `(bs.length + 3) / 4` little-endian 32-bit words (zero-padded). -/
def bytesToWordsLE (bs : List UInt8) : List (BitVec 32) :=
  (List.range ((bs.length + 3) / 4)).map fun w =>
    let b0 : BitVec 32 := (bs.getD (4 * w) 0).toBitVec.zeroExtend 32
    let b1 : BitVec 32 := (bs.getD (4 * w + 1) 0).toBitVec.zeroExtend 32
    let b2 : BitVec 32 := (bs.getD (4 * w + 2) 0).toBitVec.zeroExtend 32
    let b3 : BitVec 32 := (bs.getD (4 * w + 3) 0).toBitVec.zeroExtend 32
    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

theorem bytesToWordsLE_length (bs : List UInt8) :
    (bytesToWordsLE bs).length = (bs.length + 3) / 4 := by
  simp [bytesToWordsLE]

private theorem word32LEBytes_pack (b0 b1 b2 b3 : UInt8) :
    word32LEBytes
      (b0.toBitVec.zeroExtend 32 ||| (b1.toBitVec.zeroExtend 32 <<< 8) |||
       (b2.toBitVec.zeroExtend 32 <<< 16) ||| (b3.toBitVec.zeroExtend 32 <<< 24)) =
      [b0, b1, b2, b3] := by
  have hb : ∀ (x0 x1 x2 x3 : BitVec 8),
      let w := x0.zeroExtend 32 ||| (x1.zeroExtend 32 <<< 8) |||
               (x2.zeroExtend 32 <<< 16) ||| (x3.zeroExtend 32 <<< 24)
      w.extractLsb' 0 8 = x0 ∧ w.extractLsb' 8 8 = x1 ∧
      w.extractLsb' 16 8 = x2 ∧ w.extractLsb' 24 8 = x3 := by
    intro x0 x1 x2 x3
    have hge : ∀ (x : BitVec 8) (j : Nat), 8 ≤ j → x.getLsbD j = false := fun x j hj => by
      rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hj))
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi, show i < 32 by omega, show i < 16 by omega, show i < 24 by omega]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi, show 8 + i < 32 by omega, show ¬(8 + i < 8) by omega, show 8 + i < 16 by omega,
        show 8 + i < 24 by omega, show 8 + i - 8 = i by omega]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi, show 16 + i < 32 by omega, show ¬(16 + i < 8) by omega,
        show ¬(16 + i < 16) by omega, show 16 + i < 24 by omega, show 16 + i - 16 = i by omega,
        hge x0 (16 + i) (by omega), hge x1 (16 + i - 8) (by omega)]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi, show 24 + i < 32 by omega, show ¬(24 + i < 8) by omega,
        show ¬(24 + i < 16) by omega, show ¬(24 + i < 24) by omega, show 24 + i - 24 = i by omega,
        hge x0 (24 + i) (by omega), hge x1 (24 + i - 8) (by omega),
        hge x2 (24 + i - 16) (by omega)]
  obtain ⟨h0, h1, h2, h3⟩ := hb b0.toBitVec b1.toBitVec b2.toBitVec b3.toBitVec
  unfold word32LEBytes
  rw [h0, h1, h2, h3]

theorem wordsEncodeBytes_bytesToWordsLE (bs : List UInt8) :
    WordsEncodeBytes (bytesToWordsLE bs) bs := by
  refine ⟨bytesToWordsLE_length bs, ?_⟩
  have hLen : (wordsLEBytes (bytesToWordsLE bs)).length =
      (bs ++ List.replicate (4 * (bytesToWordsLE bs).length - bs.length) 0).length := by
    rw [wordsLEBytes_length, bytesToWordsLE_length, List.length_append, List.length_replicate]
    omega
  apply List.ext_getElem hLen
  intro i hi1 hi2
  have hw : i / 4 < (bs.length + 3) / 4 := by
    rw [wordsLEBytes_length, bytesToWordsLE_length] at hi1
    omega
  have hL : ∀ (ws : List (BitVec 32)) (j : Nat) (hj : j < (wordsLEBytes ws).length),
      (wordsLEBytes ws)[j]'hj =
        (word32LEBytes (ws[j / 4]'(by
          rw [wordsLEBytes_length] at hj
          omega)))[j % 4]'(by
            rw [word32LEBytes_length]
            exact Nat.mod_lt _ (by decide)) := by
    intro ws
    induction ws with
    | nil =>
      intro j hj
      simp [wordsLEBytes] at hj
    | cons w rest ih =>
      intro j hj
      simp only [wordsLEBytes, List.map_cons, List.flatten_cons] at hj ⊢
      by_cases hj4 : j < 4
      · rw [List.getElem_append_left (by simpa [word32LEBytes_length] using hj4)]
        simp [Nat.div_eq_of_lt hj4, Nat.mod_eq_of_lt hj4]
      · have hjGe : (word32LEBytes w).length ≤ j := by
          rw [word32LEBytes_length]
          omega
        rw [List.getElem_append_right hjGe]
        have hj' : j - 4 < (wordsLEBytes rest).length := by
          rw [wordsLEBytes_length]
          have h1 : (word32LEBytes w ++ (List.map word32LEBytes rest).flatten).length =
              4 + 4 * rest.length := by
            rw [List.length_append, word32LEBytes_length]
            exact congrArg (4 + ·) (wordsLEBytes_length rest)
          omega
        have hrec := ih (j - 4) hj'
        have hdiv : j / 4 = (j - 4) / 4 + 1 := by omega
        have hmod : j % 4 = (j - 4) % 4 := by omega
        simpa [wordsLEBytes, word32LEBytes_length, hdiv, hmod] using hrec
  rw [hL _ i hi1]
  have hget : (bytesToWordsLE bs)[i / 4]'(by rw [bytesToWordsLE_length]; exact hw) =
      (bs.getD (4 * (i / 4)) 0).toBitVec.zeroExtend 32 |||
      ((bs.getD (4 * (i / 4) + 1) 0).toBitVec.zeroExtend 32 <<< 8) |||
      ((bs.getD (4 * (i / 4) + 2) 0).toBitVec.zeroExtend 32 <<< 16) |||
      ((bs.getD (4 * (i / 4) + 3) 0).toBitVec.zeroExtend 32 <<< 24) := by
    simp [bytesToWordsLE]
  have hpack := word32LEBytes_pack (bs.getD (4 * (i / 4)) 0) (bs.getD (4 * (i / 4) + 1) 0)
    (bs.getD (4 * (i / 4) + 2) 0) (bs.getD (4 * (i / 4) + 3) 0)
  have hEl :
      (word32LEBytes ((bytesToWordsLE bs)[i / 4]'(
        by rw [bytesToWordsLE_length]; exact hw)))[i % 4]'(
        by rw [word32LEBytes_length]; exact Nat.mod_lt _ (by decide)) =
      [bs.getD (4 * (i / 4)) 0, bs.getD (4 * (i / 4) + 1) 0,
       bs.getD (4 * (i / 4) + 2) 0, bs.getD (4 * (i / 4) + 3) 0][i % 4]'(
        Nat.mod_lt _ (by decide)) := by
    simp only [hget, hpack]
  rw [hEl]
  have h4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  by_cases hlt : i < bs.length
  · rw [List.getElem_append_left hlt]
    rcases h4 with hm | hm | hm | hm
    · simp only [hm, List.getElem_cons_zero]
      rw [show 4 * (i / 4) = i by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rfl
    · simp only [hm, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [show 4 * (i / 4) + 1 = i by omega, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt]
      rfl
    · simp only [hm, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [show 4 * (i / 4) + 2 = i by omega, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt]
      rfl
    · simp only [hm, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [show 4 * (i / 4) + 3 = i by omega, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt]
      rfl
  · rw [List.getElem_append_right (by omega), List.getElem_replicate]
    rcases h4 with hm | hm | hm | hm
    · simp only [hm, List.getElem_cons_zero]
      rw [show 4 * (i / 4) = i by omega, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)]
      rfl
    · simp only [hm, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [show 4 * (i / 4) + 1 = i by omega, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)]
      rfl
    · simp only [hm, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [show 4 * (i / 4) + 2 = i by omega, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)]
      rfl
    · simp only [hm, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [show 4 * (i / 4) + 3 = i by omega, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)]
      rfl

theorem u32ListToBytesLE_eq_wordsLEBytes (ws : List (BitVec 32)) :
    u32ListToBytesLE ws = wordsLEBytes ws := by
  have hb : ∀ x : BitVec 8, UInt8.ofNat x.toNat = UInt8.ofBitVec x := fun x =>
    UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt x.isLt))
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [u32ListToBytesLE, wordsLEBytes, word32LEBytes, List.map_cons, List.flatten_cons,
      List.cons_append, List.nil_append, List.cons.injEq]
    exact ⟨hb _, hb _, hb _, hb _, ih⟩

theorem wordsLEBytes_bytesToWordsLE_of_mul4 {bs : List UInt8} (h4 : bs.length % 4 = 0) :
    wordsLEBytes (bytesToWordsLE bs) = bs := by
  have h := (wordsEncodeBytes_bytesToWordsLE bs).2
  rw [bytesToWordsLE_length] at h
  have hsub : 4 * ((bs.length + 3) / 4) - bs.length = 0 := by omega
  simpa [hsub] using h

theorem wordsLEBytes_inj {a b : List (BitVec 32)} (h : wordsLEBytes a = wordsLEBytes b) :
    a = b := by
  have hlen : a.length = b.length := by
    have := congrArg List.length h
    rw [wordsLEBytes_length, wordsLEBytes_length] at this
    omega
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [wordsLEBytes, List.map_cons, List.flatten_cons] at h
      have h4 : word32LEBytes x = word32LEBytes y ∧ wordsLEBytes xs = wordsLEBytes ys :=
        List.append_inj h rfl
      have hxy : x = y := by
        have h0 := congrArg (fun l => l.getD 0 0) h4.1
        have h1 := congrArg (fun l => l.getD 1 0) h4.1
        have h2 := congrArg (fun l => l.getD 2 0) h4.1
        have h3 := congrArg (fun l => l.getD 3 0) h4.1
        simp only [word32LEBytes, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        by_cases h8 : i < 8
        · have := congrArg (fun u => u.toBitVec.getLsbD i) h0
          simpa [BitVec.getLsbD_extractLsb', h8] using this
        · by_cases h16 : i < 16
          · have := congrArg (fun u => u.toBitVec.getLsbD (i - 8)) h1
            simpa [BitVec.getLsbD_extractLsb', show i - 8 < 8 by omega,
              show 8 + (i - 8) = i by omega] using this
          · by_cases h24 : i < 24
            · have := congrArg (fun u => u.toBitVec.getLsbD (i - 16)) h2
              simpa [BitVec.getLsbD_extractLsb', show i - 16 < 8 by omega,
                show 16 + (i - 16) = i by omega] using this
            · have := congrArg (fun u => u.toBitVec.getLsbD (i - 24)) h3
              simpa [BitVec.getLsbD_extractLsb', show i - 24 < 8 by omega,
                show 24 + (i - 24) = i by omega] using this
      rw [hxy, ih h4.2 (by simpa using hlen)]

/-! ## 2. Stack Framing & Polynomial Helpers -/

/-- Canonical bound (`< 3329`) for every coefficient in `POLY0` (`buf = false`) or `POLY1`
(`buf = true`). -/
def C2BufCanon (st : Fin 392 → BitVec 32) (buf : Bool) : Prop :=
  ∀ (i : Nat) (hi : i < 128),
    let w := st ⟨polyBufWordOff buf + i,
      by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
    swarLo16 w.toNat < mlkemQ ∧ swarHi16 w.toNat < mlkemQ

theorem c2BufCanon_coeff_lt {st : Fin 392 → BitVec 32} {buf : Bool}
    (hc : C2BufCanon st buf) {k : Nat} (hk : k < mlkemN) :
    (c2Poly st buf).getD k 0 < mlkemQ := by
  have h128 : k / 2 < 128 := by
    dsimp only [mlkemN] at hk
    omega
  have hw := hc (k / 2) h128
  dsimp only [c2Poly]
  rw [polyOfWords128_getD _ hk]
  have hget : (c2PolyWords st buf).getD (k / 2) 0#32 =
      st ⟨polyBufWordOff buf + k / 2,
        by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩ := by
    unfold c2PolyWords c2StackSlice
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact h128)]
    simp only [Option.getD_some, List.getElem_ofFn]
  rw [hget]
  by_cases he : k % 2 = 0
  · simp only [he, ↓reduceIte]
    exact hw.1
  · simp only [he, ↓reduceIte]
    exact hw.2

theorem c2BufCanon_le3332 {st : Fin 392 → BitVec 32} {buf : Bool} (hc : C2BufCanon st buf) :
    ∀ (i : Nat) (hi : i < 128),
      let w := st ⟨polyBufWordOff buf + i,
        by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
      swarLo16 w.toNat ≤ 3332 ∧ swarHi16 w.toNat ≤ 3332 := fun i hi => by
  have h := hc i hi
  dsimp only [mlkemQ] at h
  omega

theorem c2Poly_eq_of_stack_eq {st₁ st₂ : Fin 392 → BitVec 32} {buf : Bool}
    (h : ∀ i : Fin 392, polyBufWordOff buf ≤ i.val → i.val < polyBufWordOff buf + 128 →
      st₁ i = st₂ i) :
    c2Poly st₁ buf = c2Poly st₂ buf := by
  unfold c2Poly c2PolyWords c2StackSlice
  congr 1
  apply List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn])
  intro i hi _
  rw [List.length_ofFn] at hi
  simp only [List.getElem_ofFn]
  exact h ⟨polyBufWordOff buf + i,
    by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
    (by dsimp only; omega) (by dsimp only; omega)

theorem c2BufCanon_of_stack_eq {st₁ st₂ : Fin 392 → BitVec 32} {buf : Bool}
    (h : ∀ i : Fin 392, polyBufWordOff buf ≤ i.val → i.val < polyBufWordOff buf + 128 →
      st₁ i = st₂ i) (hc : C2BufCanon st₂ buf) : C2BufCanon st₁ buf := fun i hi => by
  dsimp only
  rw [h ⟨polyBufWordOff buf + i,
    by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
    (by dsimp only; omega) (by dsimp only; omega)]
  exact hc i hi

theorem c2RecCycStack_eq_of_gt2 (st : Fin 392 → BitVec 32) (clk : BitVec 30)
    {i : Fin 392} (hi : 2 < i.val) :
    c2RecCycStack st clk i = st i := by
  unfold c2RecCycStack
  rw [c2StackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega),
      c2StackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]

theorem c2Poly_recCyc (st : Fin 392 → BitVec 32) (clk : BitVec 30) (buf : Bool) :
    c2Poly (c2RecCycStack st clk) buf = c2Poly st buf :=
  c2Poly_eq_of_stack_eq fun i hlo _ =>
    c2RecCycStack_eq_of_gt2 st clk (by cases buf <;> simp [polyBufWordOff] at hlo <;> omega)

theorem c2BufCanon_recCyc {st : Fin 392 → BitVec 32} {clk : BitVec 30} {buf : Bool}
    (hc : C2BufCanon st buf) : C2BufCanon (c2RecCycStack st clk) buf :=
  c2BufCanon_of_stack_eq (fun i hlo _ =>
    c2RecCycStack_eq_of_gt2 st clk (by cases buf <;> simp [polyBufWordOff] at hlo <;> omega)) hc

theorem c2Dispatch_preserves_buf (st : Fin 392 → BitVec 32) (arg : BitVec 32)
    (clk : BitVec 30) (buf : Bool) :
    ∀ i : Fin 392, polyBufWordOff buf ≤ i.val → i.val < polyBufWordOff buf + 128 →
      c2DispatchStack st arg clk i = st i := fun i hlo _ => by
  unfold c2DispatchStack
  have h8 : 8 ≤ i.val := by cases buf <;> simp [polyBufWordOff] at hlo <;> omega
  rw [c2StackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega),
      c2StackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]

theorem c2Dispatch_eq_of_ne {st : Fin 392 → BitVec 32} {arg : BitVec 32}
    {clk : BitVec 30} {i : Fin 392} (h0 : i.val ≠ 0) (h7 : i.val ≠ 7) :
    c2DispatchStack st arg clk i = st i := by
  unfold c2DispatchStack
  rw [c2StackSet_ne _ (fun h => h0 (congrArg Fin.val h)),
      c2StackSet_ne _ (fun h => h7 (congrArg Fin.val h))]

theorem core2ProgValid_append {p₁ p₂ : List Core2Cmd} {st : Fin 392 → BitVec 32}
    (h₁ : Core2ProgValid p₁ st) (h₂ : Core2ProgValid p₂ (core2ProgStack p₁ st)) :
    Core2ProgValid (p₁ ++ p₂) st := by
  induction p₁ generalizing st with
  | nil => exact h₂
  | cons c rest ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

theorem core2ProgStack_append (p₁ p₂ : List Core2Cmd) (st : Fin 392 → BitVec 32) :
    core2ProgStack (p₁ ++ p₂) st = core2ProgStack p₂ (core2ProgStack p₁ st) := by
  induction p₁ generalizing st with
  | nil => rfl
  | cons c rest ih => exact ih _

theorem core2ProgOut_append (p₁ p₂ : List Core2Cmd) (st : Fin 392 → BitVec 32) :
    core2ProgOut (p₁ ++ p₂) st =
      core2ProgOut p₁ st ++ core2ProgOut p₂ (core2ProgStack p₁ st) := by
  induction p₁ generalizing st with
  | nil => rfl
  | cons c rest ih => simp [core2ProgOut, core2ProgStack, ih, List.append_assoc]

theorem ntt_coeff_lt_q (f : Poly) {k : Nat} (hk : k < mlkemN) : (ntt f).getD k 0 < mlkemQ := by
  have hL : ∀ (g : Poly) (step off : Nat), (nttLayer g step off).getD k 0 < mlkemQ :=
    fun g step off => by
      unfold nttLayer
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
      dsimp only [Option.map_some, Option.getD_some]
      split <;> exact Nat.mod_lt _ (by decide)
  rw [← nttPrefix_seven]
  exact hL (nttPrefix 6 f) (2 ^ 6) (128 / 2 ^ 6)

theorem ntt_length_of_eq (f : Poly) (hf : f.length = mlkemN) : (ntt f).length = mlkemN := by
  rw [← nttPrefix_seven]
  exact nttPrefix_length 7 f hf

private theorem swarDoNttStack_slot4_pres (buf : Bool) (ra : BitVec 32)
    (st : Fin 392 → BitVec 32) :
    swarDoNttStack buf ra st ⟨4, by decide⟩ = st ⟨4, by decide⟩ := by
  have hBaseGe : 8 ≤ polyBufWordOff buf := by cases buf <;> decide
  dsimp only [swarDoNttStack]
  have hL : ∀ m ≤ 7,
      ((List.range m).foldl (fun acc l => swarNttLayerUpdate buf l acc)
        (swarNttBiasUpdate buf (c2StackSet (c2StackSet st ⟨1, by decide⟩ ra)
          ⟨6, by decide⟩ (polyBufAddr buf)))) ⟨4, by decide⟩ = st ⟨4, by decide⟩ := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, swarNttBiasUpdate,
        show ¬ (polyBufWordOff buf ≤ 4 ∧ 4 < polyBufWordOff buf + 64) by omega, ↓reduceIte]
      rw [c2StackSet_ne _ (by decide), c2StackSet_ne _ (by decide)]
    | succ r ihr =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hSnd : ∀ (stM : Fin 392 → BitVec 32),
          swarNttLayerUpdate buf r stM ⟨4, by decide⟩ = stM ⟨4, by decide⟩ := fun stM => by
        dsimp only [swarNttLayerUpdate]
        have hAux : ∀ q ≤ 2 ^ r,
            ((List.range q).foldl (fun acc blk =>
              swarNttBlockUpdate (polyBufWordOff buf) (64 / 2 ^ r) blk
                (BitVec.ofNat 32 ((core2ZetaU16 (2 ^ r + blk) * mlkemQInv32) % 2 ^ 32)) acc)
              stM) ⟨4, by decide⟩ = stM ⟨4, by decide⟩ := by
          intro q hq
          induction q with
          | zero => rfl
          | succ q' ihq =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            unfold swarNttBlockUpdate
            dsimp only
            simp only [show ¬(polyBufWordOff buf + q' * (2 * (64 / 2 ^ r)) ≤ 4 ∧
              4 < polyBufWordOff buf + q' * (2 * (64 / 2 ^ r)) + 64 / 2 ^ r) by omega,
              show ¬(polyBufWordOff buf + q' * (2 * (64 / 2 ^ r)) + 64 / 2 ^ r ≤ 4 ∧
              4 < polyBufWordOff buf + q' * (2 * (64 / 2 ^ r)) + 2 * (64 / 2 ^ r)) by omega,
              ↓reduceIte]
            exact ihq (by omega)
        exact hAux (2 ^ r) (Nat.le_refl _)
      rw [hSnd, ihr (by omega)]
  exact hL 7 (Nat.le_refl _)

private theorem swarCmdBmacStack_slot4 (a r sc : Bool) (bc : Nat → BitVec 32)
    (s : Fin 392 → BitVec 32) :
    swarCmdBmacStack a r sc bc s ⟨4, by decide⟩ = s ⟨4, by decide⟩ := by
  have hAcc : swarBmacAccStack a bc s ⟨4, by decide⟩ = s ⟨4, by decide⟩ := by
    unfold swarBmacAccStack
    rw [ite_eq_right (by decide), ite_eq_right (by decide), dite_eq_right (by decide)]
  have hRed : ∀ t : Fin 392 → BitVec 32, swarBmacRedStack t ⟨4, by decide⟩ = t ⟨4, by decide⟩ :=
    fun t => by
      unfold swarBmacRedStack
      exact dite_eq_right (by decide)
  unfold swarCmdBmacStack swarBmacAfterStack
  cases r
  · exact hAcc
  · cases sc
    · simp only [Bool.false_eq_true, ↓reduceIte, hRed, hAcc]
    · simp only [↓reduceIte, show ¬(136 ≤ 4 ∧ 4 < 264) by decide, hRed, hAcc]

private theorem swarCmdInttStack_slot4 (s : Fin 392 → BitVec 32) :
    swarCmdInttStack s ⟨4, by decide⟩ = s ⟨4, by decide⟩ := by
  unfold swarCmdInttStack swarInttP3Stack
  rw [dite_eq_right (by decide : ¬(136 ≤ 4 ∧ 4 < 200)),
    dite_eq_right (by decide : ¬(200 ≤ 4 ∧ 4 < 264))]
  have hLs : ∀ m (hm : m ≤ 6) (st0 : Fin 392 → BitVec 32),
      ((List.range m).foldl (fun acc L => swarInttLayerUpdate L acc) st0) ⟨4, by decide⟩ =
        st0 ⟨4, by decide⟩ := by
    intro m hm st0
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        swarInttLayerUpdate_out k (by omega) _ ⟨4, by decide⟩ (by decide), ih (by omega)]
  exact hLs 6 (Nat.le_refl _) s

theorem core2Cmd_preserves_slot4 (c : Core2Cmd) (s : Fin 392 → BitVec 32) :
    c.nextStack s 0#30 0#30 ⟨4, by decide⟩ = s ⟨4, by decide⟩ := by
  have hD4 : ∀ a, c2DispatchStack s a 0#30 ⟨4, by decide⟩ = s ⟨4, by decide⟩ := fun a =>
    c2Dispatch_eq_of_ne (by decide) (by decide)
  have hbuf : ∀ b : Bool, ¬(polyBufWordOff b ≤ 4 ∧ 4 < polyBufWordOff b + 128) := by decide
  cases c with
  | load arg ws =>
    dsimp only [Core2Cmd.nextStack]
    rw [c2RecCycStack_eq_of_gt2 _ _ (by decide)]
    unfold swarLoadBufStack
    rw [ite_eq_right (hbuf _)]
    exact hD4 arg
  | store arg =>
    dsimp only [Core2Cmd.nextStack]
    rw [c2RecCycStack_eq_of_gt2 _ _ (by decide)]
    exact hD4 arg
  | cbd arg ws =>
    dsimp only [Core2Cmd.nextStack]
    rw [c2RecCycStack_eq_of_gt2 _ _ (by decide)]
    unfold swarCmdCbdStack swarCanonBufStack
    have hcbd : swarCbdLoopStack (arg &&& 1#32 != 0#32) (arg &&& 128#32 != 0#32) ws
        (c2StackSet (c2DispatchStack s arg 0#30) ⟨6, by decide⟩
          (polyBufAddr (arg &&& 1#32 != 0#32))) ⟨4, by decide⟩ = s ⟨4, by decide⟩ := by
      unfold swarCbdLoopStack
      rw [ite_eq_right (hbuf _), c2StackSet_ne _ (by decide)]
      exact hD4 arg
    cases (arg &&& 8#32 != 0#32)
    · cases (arg &&& 4#32 != 0#32)
      · exact hcbd
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [swarDoNttStack_slot4_pres]
        exact hcbd
    · simp only [↓reduceIte]
      rw [ite_eq_right (hbuf _)]
      cases (arg &&& 4#32 != 0#32)
      · exact hcbd
      · simp only [↓reduceIte]
        rw [swarDoNttStack_slot4_pres]
        exact hcbd
  | ntt arg =>
    dsimp only [Core2Cmd.nextStack]
    rw [c2RecCycStack_eq_of_gt2 _ _ (by decide)]
    unfold swarCmdNttStack swarCanonBufStack
    cases (arg &&& 2#32 != 0#32)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [swarDoNttStack_slot4_pres, c2StackSet_ne _ (by decide)]
      exact hD4 arg
    · simp only [↓reduceIte]
      rw [ite_eq_right (hbuf _), swarDoNttStack_slot4_pres, c2StackSet_ne _ (by decide)]
      exact hD4 arg
  | intt =>
    dsimp only [Core2Cmd.nextStack]
    rw [c2RecCycStack_eq_of_gt2 _ _ (by decide), swarCmdInttStack_slot4]
    exact hD4 0#32
  | bmac16 arg _ | bmac12 arg _ =>
    dsimp only [Core2Cmd.nextStack]
    rw [c2RecCycStack_eq_of_gt2 _ _ (by decide), swarCmdBmacStack_slot4]
    exact hD4 arg
  | enc arg _ =>
    dsimp only [Core2Cmd.nextStack]
    rw [c2RecCycStack_eq_of_gt2 _ _ (by decide), c2StackSet_ne _ (by decide)]
    exact hD4 arg
  | dec arg ws =>
    dsimp only [Core2Cmd.nextStack]
    rw [c2RecCycStack_eq_of_gt2 _ _ (by decide)]
    unfold swarCmdDecStack
    have hlt4 : (arg &&& 3#32).toNat < 4 := by
      have hle : (arg &&& 3#32).toNat ≤ (3#32 : BitVec 32).toNat := by
        rw [BitVec.toNat_and]
        exact Nat.and_le_right
      exact Nat.lt_of_le_of_lt hle (by decide)
    have hlp : core2DecLoopStack ⟨(arg &&& 3#32).toNat, hlt4⟩
        (((arg >>> 2) &&& 1#32) != 0#32) ((arg &&& 8#32) != 0#32)
        ((arg &&& 16#32) != 0#32) ws (c2DispatchStack s arg 0#30) ⟨4, by decide⟩ =
        s ⟨4, by decide⟩ := by
      unfold core2DecLoopStack
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (hbuf _)]
      exact hD4 arg
    cases (arg &&& 32#32 != 0#32)
    · exact hlp
    · simp only [↓reduceIte]
      rw [swarDoNttStack_slot4_pres]
      exact hlp
  | polyOp isSub =>
    dsimp only [Core2Cmd.nextStack]
    rw [c2RecCycStack_eq_of_gt2 _ _ (by decide)]
    unfold swarPolyOpStack
    rw [(swarCanonBufStack_sound false true _).1 ⟨4, by decide⟩ (by decide),
      dite_eq_right (by decide : ¬(136 ≤ 4 ∧ 4 < 264))]
    exact hD4 (if isSub then 1#32 else 0#32)
  | popFlag arg =>
    dsimp only [Core2Cmd.nextStack]
    rw [c2RecCycStack_eq_of_gt2 _ _ (by decide)]
    exact hD4 arg
  | getCyc arg =>
    dsimp only [Core2Cmd.nextStack]
    cases (arg != 0#32)
    · rfl
    · simp only [↓reduceIte]
      exact c2StackSet_ne s (i := ⟨2, by decide⟩) (j := ⟨4, by decide⟩) (by decide) 0#32

theorem core2Prog_preserves_slot4 (cmds : List Core2Cmd) (s : Fin 392 → BitVec 32) :
    core2ProgStack cmds s ⟨4, by decide⟩ = s ⟨4, by decide⟩ := by
  induction cmds generalizing s with
  | nil => rfl
  | cons c rest ih => exact (ih _).trans (core2Cmd_preserves_slot4 c s)

/-! ## 3. Core 2 Single-Command Macros (`LOAD`, `CBD`, `NTT`, `POLY_OP`, `INTT`, `ENC`, `DEC`) -/

/-- Exact packed 16-bit SWAR words of a canonical polynomial `p` (`128` words). -/
noncomputable def packPolyWords (p : Poly) : List (BitVec 32) := packPolyU16 p

theorem packPolyWords_length (p : Poly) : (packPolyWords p).length = 128 :=
  packPolyU16_length p

private theorem poly_canon_load {p : Poly} (hpLen : p.length = mlkemN)
    (hpLt : ∀ k < mlkemN, p.getD k 0 < mlkemQ) (buf : Bool) (st : Fin 392 → BitVec 32) :
    let st' := swarLoadBufStack buf (packPolyWords p) st
    C2BufCanon st' buf ∧ c2Poly st' buf = p ∧
    (∀ i : Fin 392, ¬(polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 128) →
      st' i = st i) := by
  intro st'
  have hWord : ∀ (i : Nat) (hi : i < 128),
      let w := st' ⟨polyBufWordOff buf + i,
        by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
      swarLo16 w.toNat = p.getD (2 * i) 0 ∧ swarHi16 w.toNat = p.getD (2 * i + 1) 0 := by
    intro i hi
    have hlt0 : p.getD (2 * i) 0 < mlkemQ := hpLt (2 * i) (by unfold mlkemN; omega)
    have hlt1 : p.getD (2 * i + 1) 0 < mlkemQ := hpLt (2 * i + 1) (by unfold mlkemN; omega)
    have hEq : st' ⟨polyBufWordOff buf + i,
        by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩ =
        BitVec.ofNat 16 (p.getD (2 * i + 1) 0) ++ BitVec.ofNat 16 (p.getD (2 * i) 0) := by
      unfold st' swarLoadBufStack packPolyWords packPolyU16
      rw [ite_eq_left (by dsimp only; omega)]
      rw [show polyBufWordOff buf + i - polyBufWordOff buf = i by omega,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      rfl
    dsimp only
    rw [hEq]
    have hPackSwar : ∀ a b : Nat, a < 65536 → b < 65536 →
        swarLo16 (BitVec.ofNat 16 b ++ BitVec.ofNat 16 a).toNat = a ∧
        swarHi16 (BitVec.ofNat 16 b ++ BitVec.ofNat 16 a).toNat = b := fun a b ha hb => by
      unfold swarLo16 swarHi16
      rw [BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      have h1 := Nat.shiftLeft_add_eq_or_of_lt (a := b) (b := a) (i := 16) ha
      have h216 : (2 ^ 16 : Nat) = 65536 := by decide
      rw [Nat.shiftLeft_eq, h216] at h1
      rw [Nat.shiftLeft_eq, h216, ← h1]
      exact ⟨by omega, by omega⟩
    have hq : mlkemQ < 65536 := by decide
    exact hPackSwar _ _ (by omega) (by omega)
  refine ⟨fun i hi => by
      have h := hWord i hi
      exact ⟨h.1 ▸ hpLt (2 * i) (by unfold mlkemN; omega),
        h.2 ▸ hpLt (2 * i + 1) (by unfold mlkemN; omega)⟩,
    ?_, fun i hnot => by simp only [st', swarLoadBufStack, hnot, ↓reduceIte]⟩
  apply List.ext_getElem (by rw [c2Poly, polyOfWords128_length, hpLen])
  intro k hk1 hk2
  have hkN : k < mlkemN := by rwa [hpLen] at hk2
  have hk256 : k < 256 := hkN
  have h1 : (c2Poly st' buf).getD k 0 = p.getD k 0 := by
    dsimp only [c2Poly]
    rw [polyOfWords128_getD _ hkN]
    have hget : (c2PolyWords st' buf).getD (k / 2) 0#32 =
        st' ⟨polyBufWordOff buf + k / 2,
          by
            cases buf <;>
              simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩ := by
      unfold c2PolyWords c2StackSlice
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; unfold mlkemN at hkN; omega)]
      simp only [Option.getD_some, List.getElem_ofFn]
    rw [hget]
    have hw := hWord (k / 2) (by unfold mlkemN at hkN; omega)
    by_cases he : k % 2 = 0
    · simp only [he, ↓reduceIte, hw.1, show 2 * (k / 2) = k by omega]
    · simp only [he, ↓reduceIte, hw.2, show 2 * (k / 2) + 1 = k by omega]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk2] at h1
  exact h1

/-- `LOAD` a canonical polynomial into `POLY0` (`buf = false`) or `POLY1` (`buf = true`). -/
noncomputable def c2LoadPolyCmd (buf : Bool) (p : Poly) : Core2Cmd :=
  .load (if buf then 5#32 else 4#32) (packPolyWords p)

theorem c2LoadPolyCmd_sound {buf : Bool} {p : Poly} (hpLen : p.length = mlkemN)
    (hpLt : ∀ k < mlkemN, p.getD k 0 < mlkemQ) (st : Fin 392 → BitVec 32) :
    let cmd := c2LoadPolyCmd buf p
    let st' := cmd.nextStack st 0#30 0#30
    cmd.valid st ∧ cmd.outStream st 0#30 = [] ∧
    C2BufCanon st' buf ∧ c2Poly st' buf = p ∧
    c2Poly st' (!buf) = c2Poly st (!buf) ∧
    (C2BufCanon st (!buf) → C2BufCanon st' (!buf)) ∧
    st' ⟨3, by decide⟩ = st ⟨3, by decide⟩ := by
  intro cmd st'
  have hbuf : ((if buf then 5#32 else 4#32) &&& 1#32 != 0#32) = buf := by cases buf <;> decide
  have hval : cmd.valid st := by
    dsimp only [cmd, c2LoadPolyCmd, Core2Cmd.valid, Core2Cmd.argWord]
    cases buf <;> exact ⟨by decide, packPolyWords_length p, by decide⟩
  obtain ⟨hc, hp, hpres⟩ := poly_canon_load hpLen hpLt buf (c2DispatchStack st cmd.argWord 0#30)
  have hdisj : ∀ i : Fin 392,
      polyBufWordOff (!buf) ≤ i.val → i.val < polyBufWordOff (!buf) + 128 →
      ¬(polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 128) := fun i h1 h2 => by
    cases buf <;> simp [polyBufWordOff] at h1 h2 ⊢ <;> omega
  have hne3 : ¬(polyBufWordOff buf ≤ 3 ∧ 3 < polyBufWordOff buf + 128) := by
    cases buf <;> decide
  have hEq : st' = c2RecCycStack (swarLoadBufStack buf (packPolyWords p)
      (c2DispatchStack st cmd.argWord 0#30)) 0#30 := by
    simp only [st', cmd, c2LoadPolyCmd, Core2Cmd.nextStack, Core2Cmd.argWord, hbuf]
  refine ⟨hval, rfl, hEq ▸ c2BufCanon_recCyc hc, by rw [hEq, c2Poly_recCyc, hp], ?_, ?_, ?_⟩
  · rw [hEq, c2Poly_recCyc]
    exact c2Poly_eq_of_stack_eq fun i h1 h2 =>
      (hpres i (hdisj i h1 h2)).trans (c2Dispatch_preserves_buf st _ 0#30 (!buf) i h1 h2)
  · intro hcO
    rw [hEq]
    exact c2BufCanon_recCyc (c2BufCanon_of_stack_eq (fun i h1 h2 =>
      (hpres i (hdisj i h1 h2)).trans (c2Dispatch_preserves_buf st _ 0#30 (!buf) i h1 h2)) hcO)
  · rw [hEq, c2RecCycStack_eq_of_gt2 _ _ (by decide), hpres _ hne3]
    exact c2Dispatch_eq_of_ne (by decide) (by decide)

/-- `CBD_2` (optional fused `NTT` + `canon`) from 32 PRF words into `buf`. -/
noncomputable def c2CbdCmd (buf doNtt : Bool) (ws : List (BitVec 32)) : Core2Cmd :=
  let arg : BitVec 32 := (if buf then 1#32 else 0#32) ||| (if doNtt then 4#32 else 0#32) ||| 8#32
  .cbd arg ws

theorem c2CbdCmd_sound {buf doNtt : Bool} {ws : List (BitVec 32)} (hws : ws.length = 32)
    (st : Fin 392 → BitVec 32) (hst4 : st ⟨4, by decide⟩ = 0x0758#32) :
    let cmd := c2CbdCmd buf doNtt ws
    let st' := cmd.nextStack st 0#30 0#30
    let target := if doNtt then ntt (samplePolyCBD2 (wordsLEBytes ws))
                  else samplePolyCBD2 (wordsLEBytes ws)
    cmd.valid st ∧ cmd.outStream st 0#30 = [] ∧
    C2BufCanon st' buf ∧ c2Poly st' buf = target ∧
    c2Poly st' (!buf) = c2Poly st (!buf) ∧
    (C2BufCanon st (!buf) → C2BufCanon st' (!buf)) ∧
    st' ⟨3, by decide⟩ = st ⟨3, by decide⟩ := by
  intro cmd st' target
  have hbits :
      (cmd.argWord &&& 1#32 != 0#32) = buf ∧
      (cmd.argWord &&& 128#32 != 0#32) = false ∧
      (cmd.argWord &&& 4#32 != 0#32) = doNtt ∧
      (cmd.argWord &&& 8#32 != 0#32) = true := by
    dsimp only [cmd, c2CbdCmd, Core2Cmd.argWord]
    cases buf <;> cases doNtt <;> decide
  have hval : cmd.valid st := by
    dsimp only [cmd, c2CbdCmd, Core2Cmd.valid, Core2Cmd.argWord]
    refine ⟨by cases buf <;> cases doNtt <;> decide, hws,
      by cases buf <;> cases doNtt <;> decide, fun _ => hbits.2.1⟩
  let stD := c2DispatchStack st cmd.argWord 0#30
  let st1 := c2StackSet stD ⟨6, by decide⟩ (polyBufAddr buf)
  let st2 := swarCbdLoopStack buf false ws st1
  let st3 := if doNtt then swarDoNttStack buf 0x580#32 st2 else st2
  let st4 := swarCanonBufStack buf true st3
  have hEq : st' = c2RecCycStack st4 0#30 := by
    change c2RecCycStack (swarCmdCbdStack (cmd.argWord &&& 1#32 != 0#32)
      (cmd.argWord &&& 128#32 != 0#32) (cmd.argWord &&& 4#32 != 0#32)
      (cmd.argWord &&& 8#32 != 0#32) ws stD) 0#30 = c2RecCycStack st4 0#30
    rw [hbits.1, hbits.2.1, hbits.2.2.1, hbits.2.2.2]
    rfl
  obtain ⟨hBnd2, hMod2⟩ := swarCbdLoopStack_store_sound buf ws hws st1
  rw [u32ListToBytesLE_eq_wordsLEBytes] at hMod2
  have hst2_4 : st2 ⟨4, by decide⟩ = 0x0758#32 := by
    unfold st2 swarCbdLoopStack
    have h4 : ¬(polyBufWordOff buf ≤ 4 ∧ 4 < polyBufWordOff buf + 128) := by cases buf <;> decide
    rw [ite_eq_right h4]
    unfold st1 stD
    rw [c2StackSet_ne _ (by decide), c2Dispatch_eq_of_ne (by decide) (by decide)]
    exact hst4
  have hMod3 : PolyModEq (c2Poly st3 buf) target ∧
      (∀ i : Fin 392, i.val ≠ 1 → i.val ≠ 6 →
        ¬(polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 128) → st3 i = st2 i) := by
    cases doNtt with
    | false => exact ⟨hMod2, fun _ _ _ _ => rfl⟩
    | true =>
      let rf0 : Kraken.RISCV.RegFile 32 :=
        ((({} : Kraken.RISCV.RegFile 32).set .x1 0x580#32).set .x2 0x09e0#32
          |>.set .x3 3329#32).set .x10 (polyBufAddr buf)
      have hrf1 : rf0.get .x1 = 0x580#32 := by
        dsimp only [rf0]
        rw [Kraken.RISCV.RegFile.get_set_of_ne _ (by decide),
          Kraken.RISCV.RegFile.get_set_of_ne _ (by decide),
          Kraken.RISCV.RegFile.get_set_of_ne _ (by decide),
          Kraken.RISCV.RegFile.get_set_same _ (by decide)]
      have hrf2 : rf0.get .x2 = 0x09e0#32 := by
        dsimp only [rf0]
        rw [Kraken.RISCV.RegFile.get_set_of_ne _ (by decide),
          Kraken.RISCV.RegFile.get_set_of_ne _ (by decide),
          Kraken.RISCV.RegFile.get_set_same _ (by decide)]
      have hrf3 : rf0.get .x3 = 3329#32 := by
        dsimp only [rf0]
        rw [Kraken.RISCV.RegFile.get_set_of_ne _ (by decide),
          Kraken.RISCV.RegFile.get_set_same _ (by decide)]
      have hrf10 : rf0.get .x10 = polyBufAddr buf := by
        dsimp only [rf0]
        exact Kraken.RISCV.RegFile.get_set_same _ (by decide) _
      obtain ⟨_, _, _, _, _, _, _, hPresN, _, hModN⟩ :=
        c2_do_ntt_spec (regs := rf0) (st := st2) (csrs := {}) (buf := buf) (ra := 0x580#32)
          (by decide) hrf1 hrf2 hrf3 hrf10 hst2_4 hBnd2
      exact ⟨polyModEq_trans hModN (by rw [ntt_congr_mod hMod2]; exact polyModEq_refl _), hPresN⟩
  obtain ⟨hPres4, hMod4, hCan4⟩ := swarCanonBufStack_sound buf true st3
  have hCan4' : C2BufCanon st4 buf := hCan4 rfl
  have hTargetLen : target.length = mlkemN := by
    have hcbdL : ∀ bs, (samplePolyCBD2 bs).length = mlkemN := fun bs => by
      unfold samplePolyCBD2
      dsimp only
      rw [List.length_map, List.length_range]
    cases doNtt with
    | false =>
      simp only [target, Bool.false_eq_true, ↓reduceIte]
      exact hcbdL _
    | true =>
      simp only [target, ↓reduceIte]
      exact ntt_length_of_eq _ (hcbdL _)
  have hTargetLt : ∀ k < mlkemN, target.getD k 0 < mlkemQ := fun k hk => by
    have hcbdLt : ∀ bs, (samplePolyCBD2 bs).getD k 0 < mlkemQ := fun bs => by
      have hmap : ∀ (f : Nat → Nat), (∀ i, f i < mlkemQ) →
          ((List.range mlkemN).map f).getD k 0 < mlkemQ := fun f hf => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
        exact hf k
      unfold samplePolyCBD2
      dsimp only
      exact hmap _ (fun _ => Nat.mod_lt _ (by decide))
    cases doNtt with
    | false =>
      simp only [target, Bool.false_eq_true, ↓reduceIte]
      exact hcbdLt _
    | true =>
      simp only [target, ↓reduceIte]
      exact ntt_coeff_lt_q _ hk
  have hPolyEq : c2Poly st4 buf = target :=
    poly_eq_of_polyModEq_canon (by unfold c2Poly; exact polyOfWords128_length _) hTargetLen
      (fun k hk => c2BufCanon_coeff_lt hCan4' hk) hTargetLt
      (polyModEq_trans hMod4 hMod3.1)
  have hOtherPres : ∀ i : Fin 392, i.val ≠ 1 → i.val ≠ 6 →
      ¬(polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 128) → st4 i = stD i := by
    intro i h1 h6 hnot
    dsimp only [st4]
    rw [hPres4 i hnot, hMod3.2 i h1 h6 hnot]
    unfold st2 swarCbdLoopStack
    rw [ite_eq_right hnot]
    unfold st1
    exact c2StackSet_ne stD (i := ⟨6, by decide⟩) (j := i) (fun h => h6 (congrArg Fin.val h)) _
  have hdisj : ∀ i : Fin 392,
      polyBufWordOff (!buf) ≤ i.val → i.val < polyBufWordOff (!buf) + 128 →
      i.val ≠ 1 ∧ i.val ≠ 6 ∧ ¬(polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 128) :=
    fun i h1 h2 => by cases buf <;> simp [polyBufWordOff] at h1 h2 ⊢ <;> omega
  refine ⟨hval, rfl, hEq ▸ c2BufCanon_recCyc hCan4',
    by rw [hEq, c2Poly_recCyc, hPolyEq], ?_, ?_, ?_⟩
  · rw [hEq, c2Poly_recCyc]
    exact c2Poly_eq_of_stack_eq fun i h1 h2 =>
      let ⟨ha, hb, hc⟩ := hdisj i h1 h2
      (hOtherPres i ha hb hc).trans (c2Dispatch_preserves_buf st _ 0#30 (!buf) i h1 h2)
  · intro hcO
    rw [hEq]
    exact c2BufCanon_recCyc (c2BufCanon_of_stack_eq (fun i h1 h2 =>
      let ⟨ha, hb, hc⟩ := hdisj i h1 h2
      (hOtherPres i ha hb hc).trans (c2Dispatch_preserves_buf st _ 0#30 (!buf) i h1 h2)) hcO)
  · rw [hEq, c2RecCycStack_eq_of_gt2 _ _ (by decide),
      hOtherPres _ (by decide) (by decide) (by cases buf <;> decide)]
    exact c2Dispatch_eq_of_ne (by decide) (by decide)

/-- `POLY_OP` (`isSub = false` → `POLY0 + POLY1`, `isSub = true` → `POLY1 - POLY0`). -/
theorem c2PolyOpCmd_sound (isSub : Bool) {st : Fin 392 → BitVec 32}
    (hc0 : C2BufCanon st false) (hc1 : C2BufCanon st true)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32) :
    let cmd : Core2Cmd := .polyOp isSub
    let st' := cmd.nextStack st 0#30 0#30
    cmd.valid st ∧ cmd.outStream st 0#30 = [] ∧
    C2BufCanon st' false ∧
    c2Poly st' false =
      (if isSub then polySub (c2Poly st true) (c2Poly st false)
       else polyAdd (c2Poly st false) (c2Poly st true)) ∧
    c2Poly st' true = c2Poly st true ∧ C2BufCanon st' true ∧
    st' ⟨3, by decide⟩ = st ⟨3, by decide⟩ := by
  intro cmd st'
  have hval : cmd.valid st := ⟨by cases isSub <;> decide, hc0, hc1⟩
  let stD := c2DispatchStack st cmd.argWord 0#30
  have hD0 : C2BufCanon stD false :=
    c2BufCanon_of_stack_eq (c2Dispatch_preserves_buf st _ 0#30 false) hc0
  have hD1 : C2BufCanon stD true :=
    c2BufCanon_of_stack_eq (c2Dispatch_preserves_buf st _ 0#30 true) hc1
  let rf0 : Kraken.RISCV.RegFile 32 :=
    ((({} : Kraken.RISCV.RegFile 32).set .x2 0x09e0#32).set .x3 3329#32).set .x12
      (if isSub then 1#32 else 0#32)
  have hrf2 : rf0.get .x2 = 0x09e0#32 := by
    dsimp only [rf0]
    rw [Kraken.RISCV.RegFile.get_set_of_ne _ (by decide),
      Kraken.RISCV.RegFile.get_set_of_ne _ (by decide),
      Kraken.RISCV.RegFile.get_set_same _ (by decide)]
  have hrf3 : rf0.get .x3 = 3329#32 := by
    dsimp only [rf0]
    rw [Kraken.RISCV.RegFile.get_set_of_ne _ (by decide),
      Kraken.RISCV.RegFile.get_set_same _ (by decide)]
  have hrf12 : rf0.get .x12 = if isSub then 1#32 else 0#32 := by
    dsimp only [rf0]
    exact Kraken.RISCV.RegFile.get_set_same _ (by decide) _
  obtain ⟨_, _, _, _, hPres, hBnd', hPoly'⟩ :=
    c2_cmd_poly_op_spec (regs := rf0) (st := stD) (csrs := {}) (isSub := isSub)
      hrf2 hrf3 hrf12
      (by unfold stD; rw [c2Dispatch_eq_of_ne (by decide) (by decide)]; exact hst4) hD0 hD1
  have hEq : st' = c2RecCycStack (swarPolyOpStack isSub stD) 0#30 := rfl
  have hpD0 : c2Poly stD false = c2Poly st false :=
    c2Poly_eq_of_stack_eq (c2Dispatch_preserves_buf st _ 0#30 false)
  have hpD1 : c2Poly stD true = c2Poly st true :=
    c2Poly_eq_of_stack_eq (c2Dispatch_preserves_buf st _ 0#30 true)
  refine ⟨hval, rfl, hEq ▸ c2BufCanon_recCyc hBnd',
    by rw [hEq, c2Poly_recCyc, hPoly', hpD0, hpD1], ?_, ?_, ?_⟩
  · rw [hEq, c2Poly_recCyc]
    exact c2Poly_eq_of_stack_eq fun i h1 h2 =>
      (hPres i (by simp [polyBufWordOff] at h1 h2; omega)).trans
        (c2Dispatch_preserves_buf st _ 0#30 true i h1 h2)
  · rw [hEq]
    exact c2BufCanon_recCyc (c2BufCanon_of_stack_eq (fun i h1 h2 =>
      (hPres i (by simp [polyBufWordOff] at h1 h2; omega)).trans
        (c2Dispatch_preserves_buf st _ 0#30 true i h1 h2)) hc1)
  · rw [hEq, c2RecCycStack_eq_of_gt2 _ _ (by decide), hPres _ (by decide)]
    exact c2Dispatch_eq_of_ne (by decide) (by decide)

/-- `INTT` on `POLY0` (`buf = false`), computing `polyScaleMod 1976 (invNtt POLY0)`. -/
theorem c2InttCmd_sound {st : Fin 392 → BitVec 32} (hc0 : C2BufCanon st false)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32) :
    let cmd : Core2Cmd := .intt
    let st' := cmd.nextStack st 0#30 0#30
    cmd.valid st ∧ cmd.outStream st 0#30 = [] ∧
    C2BufCanon st' false ∧
    c2Poly st' false = polyScaleMod 1976 (invNtt (c2Poly st false)) ∧
    c2Poly st' true = c2Poly st true ∧
    (C2BufCanon st true → C2BufCanon st' true) ∧
    st' ⟨3, by decide⟩ = st ⟨3, by decide⟩ := by
  intro cmd st'
  have hval : cmd.valid st := ⟨by decide, hc0⟩
  let stD := c2DispatchStack st 0#32 0#30
  have hD0 : C2BufCanon stD false :=
    c2BufCanon_of_stack_eq (c2Dispatch_preserves_buf st _ 0#30 false) hc0
  let rf0 : Kraken.RISCV.RegFile 32 :=
    (({} : Kraken.RISCV.RegFile 32).set .x2 0x09e0#32).set .x3 3329#32
  obtain ⟨_, _, _, _, hPres, hBnd', hPoly'⟩ :=
    c2_cmd_intt_spec (regs := rf0) (st := stD) (csrs := {}) (by decide) (by decide)
      (by unfold stD; rw [c2Dispatch_eq_of_ne (by decide) (by decide)]; exact hst4) hD0
  have hEq : st' = c2RecCycStack (swarCmdInttStack stD) 0#30 := rfl
  have hpD0 : c2Poly stD false = c2Poly st false :=
    c2Poly_eq_of_stack_eq (c2Dispatch_preserves_buf st _ 0#30 false)
  refine ⟨hval, rfl, hEq ▸ c2BufCanon_recCyc hBnd',
    by rw [hEq, c2Poly_recCyc, hPoly', hpD0], ?_, ?_, ?_⟩
  · rw [hEq, c2Poly_recCyc]
    exact c2Poly_eq_of_stack_eq fun i h1 h2 =>
      (hPres i (by simp [polyBufWordOff] at h1 h2; omega)).trans
        (c2Dispatch_preserves_buf st _ 0#30 true i h1 h2)
  · intro hc1
    rw [hEq]
    exact c2BufCanon_recCyc (c2BufCanon_of_stack_eq (fun i h1 h2 =>
      (hPres i (by simp [polyBufWordOff] at h1 h2; omega)).trans
        (c2Dispatch_preserves_buf st _ 0#30 true i h1 h2)) hc1)
  · rw [hEq, c2RecCycStack_eq_of_gt2 _ _ (by decide), hPres _ (by decide)]
    exact c2Dispatch_eq_of_ne (by decide) (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
