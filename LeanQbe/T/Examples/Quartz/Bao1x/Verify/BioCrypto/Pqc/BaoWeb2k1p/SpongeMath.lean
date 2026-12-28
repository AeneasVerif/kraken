/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakMath

/-!
# Sponge, Padding, & 12B→8cand `SampleNTT` Math (`Pqc.BaoWeb2k1p.SpongeMath`)

Pure zero-Kraken-TCB algebraic bridge between word-level BIO Keccak operations
(`.Lreset_state`, `to_bi_xor_tp`, high-bit `0x80000000` pad, `.Lunpack_lanes`, `.Lsamp_ntt_scan`,
`.Lsamp_chk`) and `BoringSsl.Ref.MlKem768.{keccakSponge, sha3_256, sha3_512, shake128, shake256,
prfEta2, sampleNTTScan, sampleNTT}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768

@[expose] public section

/-! ## 1. Little-Endian 32-Bit Word ↔ Byte-Stream Bridge -/

/-- Expand a 32-bit word into 4 little-endian `UInt8` bytes. -/
def word32LEBytes (w : BitVec 32) : List UInt8 :=
  [ UInt8.ofBitVec (w.extractLsb' 0 8),  UInt8.ofBitVec (w.extractLsb' 8 8),
    UInt8.ofBitVec (w.extractLsb' 16 8), UInt8.ofBitVec (w.extractLsb' 24 8) ]

/-- Expand a list of 32-bit little-endian words into a flat byte list. -/
def wordsLEBytes (ws : List (BitVec 32)) : List UInt8 :=
  (ws.map word32LEBytes).flatten

theorem word32LEBytes_length (w : BitVec 32) : (word32LEBytes w).length = 4 := rfl

theorem wordsLEBytes_length (ws : List (BitVec 32)) :
    (wordsLEBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [wordsLEBytes, List.map_cons, List.flatten_cons, List.length_append,
      word32LEBytes_length, List.length_cons] at ih ⊢
    omega

theorem wordsLEBytes_append (a b : List (BitVec 32)) :
    wordsLEBytes (a ++ b) = wordsLEBytes a ++ wordsLEBytes b := by
  simp [wordsLEBytes]

/-- Exact 8-byte little-endian `loadU64LE` on a pair of 32-bit words `(lo, hi)`. -/
theorem loadU64LE_word32_pair (lo hi : BitVec 32) :
    loadU64LE (word32LEBytes lo ++ word32LEBytes hi) 0 = u64OfWords lo hi := by
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  unfold loadU64LE word32LEBytes u64OfWords
  rw [hr8]
  dsimp only [List.foldl_cons, List.foldl_nil, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add, Nat.mul_zero, Nat.reduceMul]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i h64
  have hsh : ∀ (b : BitVec 8) (k : Nat), k < 8 →
      ((UInt64.ofNat (UInt8.ofBitVec b).toNat <<< UInt64.ofNat (8 * k)).toBitVec).getLsbD i =
        (decide (8 * k ≤ i ∧ i < 8 * k + 8) && b.getLsbD (i - 8 * k)) := by
    intro b k hk
    have hm : ((UInt64.ofNat (8 * k)).toBitVec % 64).toNat = 8 * k := by
      have h1 : (UInt64.ofNat (8 * k)).toBitVec = BitVec.ofNat 64 (8 * k) := rfl
      rw [h1, show (64 : BitVec 64) = 64#64 from rfl, BitVec.toNat_umod, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 64 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', hm, BitVec.getLsbD_shiftLeft,
      decide_eq_true h64, Bool.true_and]
    have hbNat : (UInt8.ofBitVec b).toNat = b.toNat := by
      simp [UInt8.toNat]
    have hbv : (UInt64.ofNat b.toNat).toBitVec.getLsbD (i - 8 * k) =
        (decide (i - 8 * k < 8) && b.getLsbD (i - 8 * k)) := by
      have hof : (UInt64.ofNat b.toNat).toBitVec = BitVec.ofNat 64 b.toNat := rfl
      rw [hof, BitVec.getLsbD_ofNat]
      by_cases hlt : i - 8 * k < 8
      · simp only [hlt, decide_true, Bool.true_and, show i - 8 * k < 64 by omega, BitVec.getLsbD]
      · simp only [hlt, decide_false, Bool.false_and]
        have hlt2 : b.toNat < 2 ^ (i - 8 * k) :=
          Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow hlt2]
    rw [hbNat, hbv]
    by_cases h1 : i < 8 * k
    · simp [h1, show ¬ (8 * k ≤ i ∧ i < 8 * k + 8) by omega]
    · by_cases h2 : i < 8 * k + 8
      · simp [h1, show 8 * k ≤ i ∧ i < 8 * k + 8 by omega, show i - 8 * k < 8 by omega]
      · simp [h1, show ¬ (8 * k ≤ i ∧ i < 8 * k + 8) by omega, show ¬ (i - 8 * k < 8) by omega]
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, BitVec.getLsbD_append,
    show (0 : UInt64).toBitVec = 0#64 from rfl, BitVec.getLsbD_zero, Bool.false_or,
    hsh _ 0 (by decide), hsh _ 1 (by decide), hsh _ 2 (by decide), hsh _ 3 (by decide),
    hsh _ 4 (by decide), hsh _ 5 (by decide), hsh _ 6 (by decide), hsh _ 7 (by decide)]
  by_cases c0 : i < 8
  · simp [c0, BitVec.getLsbD_extractLsb', show i < 32 by omega,
      show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega,
      show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
      show ¬ (56 ≤ i) by omega]
  · by_cases c1 : i < 16
    · simp [c0, c1, BitVec.getLsbD_extractLsb', show i < 32 by omega,
        show 8 ≤ i by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega,
        show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega,
        show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
    · by_cases c2 : i < 24
      · simp [c0, c1, c2, BitVec.getLsbD_extractLsb', show i < 32 by omega,
          show 16 ≤ i by omega, show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega,
          show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega,
          show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
      · by_cases c3 : i < 32
        · simp [c0, c1, c2, c3, BitVec.getLsbD_extractLsb',
            show 24 ≤ i by omega, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega,
            show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
            show ¬ (56 ≤ i) by omega]
        · by_cases c4 : i < 40
          · simp [c0, c1, c2, c3, c4, BitVec.getLsbD_extractLsb',
              show 32 ≤ i by omega, show i - 32 < 8 by omega,
              show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
          · by_cases c5 : i < 48
            · simp [c0, c1, c2, c3, c4, c5, BitVec.getLsbD_extractLsb',
                show 40 ≤ i by omega, show i - 40 < 8 by omega,
                show 8 + (i - 40) = i - 32 by omega,
                show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
            · by_cases c6 : i < 56
              · simp [c0, c1, c2, c3, c4, c5, c6, BitVec.getLsbD_extractLsb',
                  show 48 ≤ i by omega, show i - 48 < 8 by omega,
                  show 16 + (i - 48) = i - 32 by omega, show ¬ (56 ≤ i) by omega]
              · simp [c0, c1, c2, c3, c4, c5, c6, BitVec.getLsbD_extractLsb',
                  show 56 ≤ i by omega, show i - 56 < 8 by omega, show i < 64 by omega,
                  show 24 + (i - 56) = i - 32 by omega]

/-- Exact 8-byte little-endian `storeU64LE` decomposition into `(u64Lo w, u64Hi w)`. -/
theorem storeU64LE_eq_word32_pair (w : UInt64) :
    storeU64LE w = word32LEBytes (u64Lo w) ++ word32LEBytes (u64Hi w) := by
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  unfold storeU64LE word32LEBytes u64Lo u64Hi
  rw [hr8]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  have hbyte : ∀ k : Nat, k < 8 →
      UInt8.ofNat ((w >>> UInt64.ofNat (8 * k)).toNat % 256) =
        UInt8.ofBitVec (w.toBitVec.extractLsb' (8 * k) 8) := by
    intro k hk
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hm : ((UInt64.ofNat (8 * k)).toBitVec % 64).toNat = 8 * k := by
      have h1 : (UInt64.ofNat (8 * k)).toBitVec = BitVec.ofNat 64 (8 * k) := rfl
      rw [h1, show (64 : BitVec 64) = 64#64 from rfl, BitVec.toNat_umod, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 64 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    rw [UInt8.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and]
    have hof : (UInt8.ofNat ((w >>> UInt64.ofNat (8 * k)).toNat % 256)).toBitVec =
        BitVec.ofNat 8 ((w >>> UInt64.ofNat (8 * k)).toNat % 256) := rfl
    rw [hof, BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and,
      show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
    simp only [hj, decide_true, Bool.true_and]
    have htn : (w >>> UInt64.ofNat (8 * k)).toNat = (w.toBitVec >>> (8 * k)).toNat := by
      rw [show (w >>> UInt64.ofNat (8 * k)).toNat = (w >>> UInt64.ofNat (8 * k)).toBitVec.toNat
          from rfl, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', hm]
    rw [htn]
    exact BitVec.getLsbD_ushiftRight w.toBitVec (8 * k) j
  have hexLo : ∀ k : Nat, k < 4 →
      (w.toBitVec.extractLsb' 0 32).extractLsb' (8 * k) 8 = w.toBitVec.extractLsb' (8 * k) 8 := by
    intro k hk; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [BitVec.getLsbD_extractLsb', show 8 * k + j < 32 by omega]
  have hexHi : ∀ k : Nat, k < 4 →
      (w.toBitVec.extractLsb' 32 32).extractLsb' (8 * k) 8 =
        w.toBitVec.extractLsb' (32 + 8 * k) 8 := by
    intro k hk; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [BitVec.getLsbD_extractLsb', show 8 * k + j < 32 by omega, Nat.add_assoc]
  rw [hbyte 0 (by decide), hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
    hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide),
    hexLo 0 (by decide), hexLo 1 (by decide), hexLo 2 (by decide), hexLo 3 (by decide),
    hexHi 0 (by decide), hexHi 1 (by decide), hexHi 2 (by decide), hexHi 3 (by decide)]

/-! ## 2. Complemented `BiState` Sponge Operations -/

/-- Exact `.Lreset_state` output equals `encodeCompState keccakZeroState`. -/
theorem encodeCompState_zero :
    encodeCompState keccakZeroState =
      (fun i => if compBit i.val then 0xffffffff#32 else 0#32,
       fun i => if compBit i.val then 0xffffffff#32 else 0#32) := by
  have hget : ∀ i : Fin 25, keccakZeroState.getD i.val 0 = 0 := fun i => by
    unfold keccakZeroState
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left i.isLt]
    rfl
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    (unfold encodeCompState compLane; dsimp only; rw [hget i];
     cases compBit i.val <;>
     simp only [↓reduceIte, Bool.false_eq_true, toBiEven_zero, toBiOdd_zero,
       toBiEven_not, toBiOdd_not] <;> decide)

/-- XORing a 64-bit word `(lo, hi)` via `to_bi_xor_tp` into lane `idx` of `encodeCompState st`. -/
theorem xorLane_encodeCompState (st : KeccakState) (hlen : st.length = 25)
    (idx : Fin 25) (lo hi : BitVec 32) :
    (fun i => if i = idx then (encodeCompState st).1 i ^^^ toBiEven (u64OfWords lo hi)
              else (encodeCompState st).1 i,
     fun i => if i = idx then (encodeCompState st).2 i ^^^ toBiOdd (u64OfWords lo hi)
              else (encodeCompState st).2 i) =
    encodeCompState (st.set idx.val (st.getD idx.val 0 ^^^ u64OfWords lo hi)) := by
  have hset : ∀ i : Fin 25,
      (st.set idx.val (st.getD idx.val 0 ^^^ u64OfWords lo hi)).getD i.val 0 =
        if i = idx then st.getD idx.val 0 ^^^ u64OfWords lo hi else st.getD i.val 0 := by
    intro i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases h : i = idx
    · subst h
      simp [show i.val < st.length by omega]
    · have hne : idx.val ≠ i.val := fun he => h (Fin.ext he.symm)
      simp [h, hne]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · unfold encodeCompState; dsimp only; rw [hset i]
    by_cases h : i = idx
    · subst h; simp only [↓reduceIte, compLane]
      cases compBit i.val <;> simp only [↓reduceIte, Bool.false_eq_true, toBiEven_xor, toBiEven_not]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hj, decide_true, Bool.true_and]
      cases (toBiEven (st.getD i.val 0)).getLsbD j <;>
        cases (toBiEven (u64OfWords lo hi)).getLsbD j <;> rfl
    · simp only [h, ↓reduceIte]
  · unfold encodeCompState; dsimp only; rw [hset i]
    by_cases h : i = idx
    · subst h; simp only [↓reduceIte, compLane]
      cases compBit i.val <;> simp only [↓reduceIte, Bool.false_eq_true, toBiOdd_xor, toBiOdd_not]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hj, decide_true, Bool.true_and]
      cases (toBiOdd (st.getD i.val 0)).getLsbD j <;>
        cases (toBiOdd (u64OfWords lo hi)).getLsbD j <;> rfl
    · simp only [h, ↓reduceIte]

/-- XORing `0x80000000#32` into the odd half of lane `idx` equals XORing `0x8000000000000000`! -/
theorem xorHighPad_encodeCompState (st : KeccakState) (hlen : st.length = 25) (idx : Fin 25) :
    ((encodeCompState st).1,
     fun i => if i = idx then (encodeCompState st).2 i ^^^ 0x80000000#32
              else (encodeCompState st).2 i) =
    encodeCompState (st.set idx.val (st.getD idx.val 0 ^^^ (0x8000000000000000 : UInt64))) := by
  have he : toBiEven (u64OfWords 0#32 0x80000000#32) = 0#32 := by decide
  have ho : toBiOdd (u64OfWords 0#32 0x80000000#32) = 0x80000000#32 := by decide
  have hw : u64OfWords 0#32 0x80000000#32 = (0x8000000000000000 : UInt64) := by decide
  have h := xorLane_encodeCompState st hlen idx 0#32 0x80000000#32
  rw [he, ho, hw] at h
  rw [← h]
  refine Prod.ext (funext fun i => ?_) rfl
  dsimp only
  split <;> simp

/-- Exact `.Lunpack_lanes` per-lane decoding from `encodeCompState st`. -/
theorem unpackLane_encodeCompState (st : KeccakState) (idx : Fin 25) :
    let m : BitVec 32 := if (0x00121106#32).getLsbD idx.val then 0xffffffff#32 else 0#32
    let e := (encodeCompState st).1 idx ^^^ m
    let o := (encodeCompState st).2 idx ^^^ m
    (biShuf32 (biSwap16 e o).1, biShuf32 (biSwap16 e o).2) =
      (u64Lo (st.getD idx.val 0), u64Hi (st.getD idx.val 0)) := by
  dsimp only
  rw [compBit_eq_mask_getLsbD idx.val idx.isLt]
  have hE : (encodeCompState st).1 idx ^^^ (if compBit idx.val then 0xffffffff#32 else 0#32) =
      toBiEven (st.getD idx.val 0) := by
    unfold encodeCompState compLane; dsimp only
    cases compBit idx.val
    · simp
    · simp only [↓reduceIte, toBiEven_not]
      have hff : (0xffffffff#32) = ~~~0#32 := by decide
      rw [hff]; apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, hj, decide_true,
        Bool.true_and]
      cases (toBiEven (st.getD idx.val 0)).getLsbD j <;> rfl
  have hO : (encodeCompState st).2 idx ^^^ (if compBit idx.val then 0xffffffff#32 else 0#32) =
      toBiOdd (st.getD idx.val 0) := by
    unfold encodeCompState compLane; dsimp only
    cases compBit idx.val
    · simp
    · simp only [↓reduceIte, toBiOdd_not]
      have hff : (0xffffffff#32) = ~~~0#32 := by decide
      rw [hff]; apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, hj, decide_true,
        Bool.true_and]
      cases (toBiOdd (st.getD idx.val 0)).getLsbD j <;> rfl
  rw [hE, hO, biSwap16_shuf_eq_fromBi, fromBi_toBi]

/-! ## 3. Word-Level Sponge & `SampleNTT` 12B→8cand Equivalence -/

/-- Exact 8 12-bit candidates extracted by `.Lsamp_ntt_scan` from 3 little-endian 32-bit words. -/
def cand12Words (w0 w1 w2 : BitVec 32) : List Nat :=
  [ (w0 &&& 0xfff#32).toNat,
    ((w0 >>> 12) &&& 0xfff#32).toNat,
    ((w0 >>> 24) ||| ((w1 &&& 0xf#32) <<< 8)).toNat,
    ((w1 >>> 4) &&& 0xfff#32).toNat,
    ((w1 >>> 16) &&& 0xfff#32).toNat,
    ((w1 >>> 28) ||| ((w2 &&& 0xff#32) <<< 4)).toNat,
    ((w2 >>> 8) &&& 0xfff#32).toNat,
    ((w2 >>> 16) >>> 4).toNat ]

/-- Single `.Lsamp_chk` step: append candidate `c` if `acc.length < 256` and `c < 3329`. -/
def sampChkStep (acc : List Nat) (c : Nat) : List Nat :=
  if acc.length < mlkemN then
    if c < mlkemQ then c :: acc else acc
  else acc

/-- Run `.Lsamp_chk` across a list of candidates. -/
def scanCands (acc : List Nat) (cs : List Nat) : List Nat :=
  cs.foldl sampChkStep acc

private theorem byte_val_eq (w : BitVec 32) (k : Nat) :
    (UInt8.ofBitVec (w.extractLsb' (8 * k) 8)).toNat = (w.toNat / 2 ^ (8 * k)) % 256 := by
  simp only [UInt8.toNat, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

private theorem cand_bits_eq (w0 w1 w2 : BitVec 32) :
    let b0 := (UInt8.ofBitVec (w0.extractLsb' 0 8)).toNat
    let b1 := (UInt8.ofBitVec (w0.extractLsb' 8 8)).toNat
    let b2 := (UInt8.ofBitVec (w0.extractLsb' 16 8)).toNat
    let b3 := (UInt8.ofBitVec (w0.extractLsb' 24 8)).toNat
    let b4 := (UInt8.ofBitVec (w1.extractLsb' 0 8)).toNat
    let b5 := (UInt8.ofBitVec (w1.extractLsb' 8 8)).toNat
    let b6 := (UInt8.ofBitVec (w1.extractLsb' 16 8)).toNat
    let b7 := (UInt8.ofBitVec (w1.extractLsb' 24 8)).toNat
    let b8 := (UInt8.ofBitVec (w2.extractLsb' 0 8)).toNat
    let b9 := (UInt8.ofBitVec (w2.extractLsb' 8 8)).toNat
    let b10 := (UInt8.ofBitVec (w2.extractLsb' 16 8)).toNat
    let b11 := (UInt8.ofBitVec (w2.extractLsb' 24 8)).toNat
    cand12Words w0 w1 w2 =
      [ b0 + 256 * (b1 % 16), (b1 / 16) + 16 * b2,
        b3 + 256 * (b4 % 16), (b4 / 16) + 16 * b5,
        b6 + 256 * (b7 % 16), (b7 / 16) + 16 * b8,
        b9 + 256 * (b10 % 16), (b10 / 16) + 16 * b11 ] := by
  have h12 : ∀ a : BitVec 32, (a &&& 0xfff#32).toNat = a.toNat % 4096 := fun a => by
    have h := BitVec.toNat_and a 0xfff#32
    have hmask : (0xfff#32).toNat = 2 ^ 12 - 1 := by decide
    rw [h, hmask, Nat.and_two_pow_sub_one_eq_mod]
  have h4 : ∀ a : BitVec 32, (a &&& 0xf#32).toNat = a.toNat % 16 := fun a => by
    have h := BitVec.toNat_and a 0xf#32
    have hmask : (0xf#32).toNat = 2 ^ 4 - 1 := by decide
    rw [h, hmask, Nat.and_two_pow_sub_one_eq_mod]
  have h8 : ∀ a : BitVec 32, (a &&& 0xff#32).toNat = a.toNat % 256 := fun a => by
    have h := BitVec.toNat_and a 0xff#32
    have hmask : (0xff#32).toNat = 2 ^ 8 - 1 := by decide
    rw [h, hmask, Nat.and_two_pow_sub_one_eq_mod]
  have hor8 : ∀ (a b : BitVec 32), a.toNat < 256 → b.toNat < 16 →
      (a ||| (b <<< 8)).toNat = a.toNat + 256 * b.toNat := by
    intro a b ha hb
    have hd : a &&& (b <<< 8) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
        hj, decide_true, Bool.true_and]
      by_cases h : j < 8
      · simp [h]
      · have hlt : a.toNat < 2 ^ j :=
          Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ j))
        simp [BitVec.getLsbD, Nat.testBit_lt_two_pow hlt]
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hd, BitVec.toNat_add, BitVec.toNat_shiftLeft]
    simp only [Nat.shiftLeft_eq]
    have hmod : b.toNat * 2 ^ 8 % 2 ^ 32 = 256 * b.toNat := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have hor4 : ∀ (a b : BitVec 32), a.toNat < 16 → b.toNat < 256 →
      (a ||| (b <<< 4)).toNat = a.toNat + 16 * b.toNat := by
    intro a b ha hb
    have hd : a &&& (b <<< 4) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
        hj, decide_true, Bool.true_and]
      by_cases h : j < 4
      · simp [h]
      · have hlt : a.toNat < 2 ^ j :=
          Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ j))
        simp [BitVec.getLsbD, Nat.testBit_lt_two_pow hlt]
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hd, BitVec.toNat_add, BitVec.toNat_shiftLeft]
    simp only [Nat.shiftLeft_eq]
    have hmod : b.toNat * 2 ^ 4 % 2 ^ 32 = 16 * b.toNat := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have hw0 := w0.isLt; have hw1 := w1.isLt; have hw2 := w2.isLt
  have hsh24 : (w0 >>> 24).toNat < 256 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have hsh28 : (w1 >>> 28).toNat < 16 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  dsimp only [cand12Words]
  rw [byte_val_eq w0 0, byte_val_eq w0 1, byte_val_eq w0 2, byte_val_eq w0 3,
    byte_val_eq w1 0, byte_val_eq w1 1, byte_val_eq w1 2, byte_val_eq w1 3,
    byte_val_eq w2 0, byte_val_eq w2 1, byte_val_eq w2 2, byte_val_eq w2 3,
    h12, h12, h12, h12, h12, hor8 _ _ hsh24 (by rw [h4]; exact Nat.mod_lt _ (by decide)),
    hor4 _ _ hsh28 (by rw [h8]; exact Nat.mod_lt _ (by decide)), h4, h8]
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hcons : ∀ {a b : Nat} {xs ys : List Nat}, a = b → xs = ys → a :: xs = b :: ys :=
    fun h1 h2 => by rw [h1, h2]
  exact hcons (by omega) <| hcons (by omega) <| hcons (by omega) <| hcons (by omega) <|
    hcons (by omega) <| hcons (by omega) <| hcons (by omega) <| hcons (by omega) rfl

private theorem sampleNTTScan_pair (b0 b1 b2 : UInt8) (rest : List UInt8) (acc : List Nat) :
    sampleNTTScan (b0 :: b1 :: b2 :: rest) acc =
      sampleNTTScan rest (sampChkStep (sampChkStep acc
        (b0.toNat + 256 * (b1.toNat % 16))) ((b1.toNat / 16) + 16 * b2.toNat)) := by
  rw [sampleNTTScan]
  unfold sampChkStep
  by_cases h0 : acc.length < mlkemN
  · have hge0 : ¬ (acc.length ≥ mlkemN) := by omega
    simp only [h0, hge0, ↓reduceIte]
    by_cases h1 : (if b0.toNat + 256 * (b1.toNat % 16) < mlkemQ
        then (b0.toNat + 256 * (b1.toNat % 16)) :: acc else acc).length < mlkemN
    · have hge1 : ¬ ((if b0.toNat + 256 * (b1.toNat % 16) < mlkemQ
          then (b0.toNat + 256 * (b1.toNat % 16)) :: acc else acc).length ≥ mlkemN) := by omega
      simp only [h1, hge1, ↓reduceIte]
    · have hge1 : (if b0.toNat + 256 * (b1.toNat % 16) < mlkemQ
          then (b0.toNat + 256 * (b1.toNat % 16)) :: acc else acc).length ≥ mlkemN := by omega
      simp only [h1, hge1, ↓reduceIte]
      cases rest with
      | nil => simp [sampleNTTScan, hge1]
      | cons r0 t0 =>
        cases t0 with
        | nil => simp [sampleNTTScan, hge1]
        | cons r1 t1 =>
          cases t1 with
          | nil => simp [sampleNTTScan, hge1]
          | cons r2 t2 => simp [sampleNTTScan, hge1]
  · have hge0 : acc.length ≥ mlkemN := by omega
    simp only [h0, hge0, ↓reduceIte]
    cases rest with
    | nil => simp [sampleNTTScan, hge0]
    | cons r0 t0 =>
      cases t0 with
      | nil => simp [sampleNTTScan, hge0]
      | cons r1 t1 =>
        cases t1 with
        | nil => simp [sampleNTTScan, hge0]
        | cons r2 t2 => simp [sampleNTTScan, hge0]

/-- **Exact `.Lsamp_ntt_scan` Equivalence (`sampleNTTScan_of_12bytes`):**
processing 3 little-endian words `(w0, w1, w2)` via `scanCands acc (cand12Words w0 w1 w2)`
matches `BoringSsl.Ref.MlKem768.sampleNTTScan` on the corresponding 12-byte slice! -/
theorem sampleNTTScan_of_12bytes (w0 w1 w2 : BitVec 32) (rest : List UInt8) (acc : List Nat) :
    sampleNTTScan (word32LEBytes w0 ++ word32LEBytes w1 ++ word32LEBytes w2 ++ rest) acc =
      sampleNTTScan rest (scanCands acc (cand12Words w0 w1 w2)) := by
  rw [cand_bits_eq w0 w1 w2]
  simp only [word32LEBytes, scanCands, List.cons_append, List.nil_append, List.foldl_cons,
    List.foldl_nil, sampleNTTScan_pair]

theorem scanCands_length_le (acc : List Nat) (cs : List Nat) (h : acc.length ≤ mlkemN) :
    (scanCands acc cs).length ≤ mlkemN := by
  induction cs generalizing acc with
  | nil => exact h
  | cons c rest ih =>
    refine ih _ ?_
    unfold sampChkStep
    split
    · split
      · simp only [List.length_cons]; omega
      · exact h
    · exact h

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
