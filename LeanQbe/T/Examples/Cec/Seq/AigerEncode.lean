/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Seq.Aiger19Arisca

/-!
# Canonical Binary AIGER 1.0/1.9 & `RMAP1` Encoders + Round-Trips (`Cec.Seq.AigerEncode`)

Closes the encoder/round-trip half of Gap #7 (`<= std3`, `0` sorry):
- `encodeDec` & `parseDec_encodeDec`: canonical ASCII decimal encoder and exact parser round-trip
  for all 32-bit unsigned values (`n < 2^32`).
- `encodeVarint` & `parseVarint_encodeVarint`: canonical 7-bit LEB128 varint encoder and exact
  parser round-trip for all 32-bit unsigned values (`n < 2^32`).
- `encodeAigerSeq` & `parseAigerSeq_encodeAigerSeq`: canonical 5-field binary AIGER 1.0 encoder
  with exact `parseAigerSeq` round-trip on every `g.Wf`, plus `arisca_parseAig_encodeAigerSeq`
  proving `Arisca.parseAig ((encodeAigerSeq g).map UInt8.toNat) = some g.toArisca` when `g.L = 0`.
- `encodeAiger19` & `parseAiger19_encodeAigerSeq`: canonical binary AIGER 1.9 encoder and
  conservativity round-trip (`parseAiger19 (encodeAigerSeq g) = some (Aiger19.ofSeq g)`).
- `encodeRMapFull` & `parseRMap_encodeRMapFull`: canonical `RMAP1` binary encoder and exact
  `parseRMap` round-trip on every well-formed `RMap`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Arisca

@[expose] public section

/-! ## 1. Canonical ASCII Decimal Encoder (`encodeDec`) & Round-Trip -/

/-- Extract decimal digits of `n` in reverse (least-significant first), using at most `fuel + 1`
digits. -/
def toDigitsRev : Nat → Nat → List Nat
  | 0, n => [n % 10]
  | fuel + 1, n =>
    if n < 10 then [n]
    else (n % 10) :: toDigitsRev fuel (n / 10)

/-- Fold decimal digits left-to-right from accumulator `v`. -/
def valOfDigits (v : Nat) : List Nat → Nat
  | [] => v
  | d :: ds => valOfDigits (v * 10 + d) ds

/-- Canonical ASCII decimal byte representation of `n` (`"0"` .. `"4294967295"`). -/
def encodeDec (n : Nat) : List UInt8 :=
  (toDigitsRev 9 n).reverse.map fun d => UInt8.ofNat (48 + d)

private theorem getElem_mid {α : Type} (pre post : List α) (x : α)
    (h : pre.length < (pre ++ x :: post).length) :
    (pre ++ x :: post)[pre.length]'h = x := by
  rw [List.getElem_append_right (Nat.le_refl _)]
  simp

private theorem getElem_mid_append {α : Type} (pre post : List α) (x : α)
    (h : pre.length < (pre ++ [x] ++ post).length) :
    (pre ++ [x] ++ post)[pre.length]'h = x := by
  rw [List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
  simp

private theorem parseCh_at_prefix (pre post : List UInt8) (c : UInt8) :
    parseCh (pre ++ c :: post) pre.length c = some (pre.length + 1) := by
  unfold parseCh
  have hlt : pre.length < (pre ++ c :: post).length := by simp
  simp only [hlt, ↓reduceDIte, getElem_mid, beq_self_eq_true, ↓reduceIte]

private theorem option_some_bind {α β : Type} (x : α) (f : α → Option β) :
    (some x >>= f) = f x := rfl

private theorem valOfDigits_append (v : Nat) (xs ys : List Nat) :
    valOfDigits v (xs ++ ys) = valOfDigits (valOfDigits v xs) ys := by
  induction xs generalizing v with
  | nil => rfl
  | cons x rest ih => exact ih (v * 10 + x)

private theorem valOfDigits_ge (v : Nat) : ∀ ds : List Nat, v ≤ valOfDigits v ds
  | [] => Nat.le_refl v
  | d :: ds => Nat.le_trans (by omega) (valOfDigits_ge (v * 10 + d) ds)

private theorem toDigitsRev_props :
    ∀ (fuel n : Nat), n < 10 ^ (fuel + 1) →
      1 ≤ (toDigitsRev fuel n).length ∧
      (toDigitsRev fuel n).length ≤ fuel + 1 ∧
      (∀ d ∈ toDigitsRev fuel n, d < 10) ∧
      valOfDigits 0 (toDigitsRev fuel n).reverse = n
  | 0, n, hn => by
    simp only [Nat.zero_add, Nat.pow_one] at hn
    simp [toDigitsRev, valOfDigits, Nat.mod_eq_of_lt hn, hn]
  | fuel + 1, n, hn => by
    unfold toDigitsRev
    by_cases h10 : n < 10
    · simp [h10, valOfDigits]
    · simp only [h10, ↓reduceIte, List.length_cons, List.reverse_cons]
      have hpow : 10 ^ (fuel + 1 + 1) = 10 ^ (fuel + 1) * 10 := by rw [Nat.pow_succ]
      have hdiv : n / 10 < 10 ^ (fuel + 1) := by omega
      obtain ⟨hl1, hl2, hall, hval⟩ := toDigitsRev_props fuel (n / 10) hdiv
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hm
        · exact Nat.mod_lt n (by decide)
        · exact hall d hm
      · rw [valOfDigits_append, hval]
        dsimp only [valOfDigits]
        have hdm := Nat.div_add_mod n 10
        omega

private theorem parseDecAux_digits (pre post : List UInt8) (c : UInt8)
    (hc : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57)) :
    ∀ (ds : List Nat) (v nd : Nat),
      (∀ d ∈ ds, d < 10) →
      0 < nd + ds.length →
      nd + ds.length ≤ 10 →
      valOfDigits v ds < 2 ^ 32 →
      parseDecAux (pre ++ ds.map (fun d => UInt8.ofNat (48 + d)) ++ c :: post)
        pre.length v nd =
        some (UInt32.ofNat (valOfDigits v ds), pre.length + ds.length)
  | [], v, nd, _, hpos, _, _ => by
    simp only [List.map_nil, List.append_nil, List.length_nil, Nat.add_zero] at hpos ⊢
    rw [parseDecAux_step]
    have hlt : pre.length < (pre ++ c :: post).length := by simp
    simp only [hlt, ↓reduceDIte, getElem_mid]
    have hdig_f : (decide (48 ≤ c.toNat) && decide (c.toNat ≤ 57)) = false := by
      by_cases h1 : 48 ≤ c.toNat
      · have h2 : ¬ c.toNat ≤ 57 := fun h2 => hc ⟨h1, h2⟩
        simp [decide_eq_false h2]
      · simp [decide_eq_false h1]
    have hnd_f : (nd == 0) = false := beq_false_of_ne (by omega)
    simp [hdig_f, hnd_f, valOfDigits]
  | d :: ds, v, nd, hall, _, hnd10, hv32 => by
    have hd10 : d < 10 := hall d (by simp)
    have hrest : ∀ x ∈ ds, x < 10 := fun x hx => hall x (by simp [hx])
    simp only [List.map_cons, List.length_cons] at hnd10 ⊢
    let db : UInt8 := UInt8.ofNat (48 + d)
    have hdb_nat : db.toNat = 48 + d := by
      dsimp only [db]; rw [UInt8.toNat_ofNat']; omega
    let dsBytes := List.map (fun d => UInt8.ofNat (48 + d)) ds
    change parseDecAux (pre ++ (db :: dsBytes) ++ c :: post) pre.length v nd = _
    have hassoc0 : pre ++ (db :: dsBytes) ++ c :: post =
        pre ++ db :: (dsBytes ++ c :: post) := by
      simp only [List.append_assoc, List.cons_append]
    rw [hassoc0, parseDecAux_step]
    have hlt : pre.length < (pre ++ db :: (dsBytes ++ c :: post)).length := by simp
    simp only [hlt, ↓reduceDIte, getElem_mid, hdb_nat]
    have hdig_t : (decide (48 ≤ 48 + d) && decide (48 + d ≤ 57)) = true := by
      rw [Bool.and_eq_true]; exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
    simp only [hdig_t, ↓reduceIte, show 48 + d - 48 = d by omega]
    have hv_step_le : v * 10 + d ≤ valOfDigits (v * 10 + d) ds := valOfDigits_ge _ ds
    dsimp only [valOfDigits] at hv32
    have hov_f : (decide (10 < nd + 1) || decide (0xFFFFFFFF < v * 10 + d)) = false := by
      rw [Bool.or_eq_false_iff]
      exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
    simp only [hov_f, Bool.false_eq_true, ↓reduceIte]
    have hrew : pre ++ db :: (dsBytes ++ c :: post) =
        (pre ++ [db]) ++ dsBytes ++ c :: post := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hlen_pre1 : (pre ++ [db]).length = pre.length + 1 := by simp
    rw [hrew, ← hlen_pre1,
      parseDecAux_digits (pre ++ [db]) post c hc ds (v * 10 + d) (nd + 1) hrest
        (by omega) (by omega) hv32]
    rw [hlen_pre1]
    simp only [valOfDigits, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

/-- Exact round-trip for `encodeDec` followed by any non-digit delimiter byte `c` (`32` or `10`). -/
theorem parseDec_encodeDec (pre post : List UInt8) (c : UInt8)
    (hc : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57)) (n : Nat) (hn : n < 2 ^ 32) :
    parseDec (pre ++ encodeDec n ++ c :: post) pre.length =
      some (UInt32.ofNat n, pre.length + (encodeDec n).length) ∧
    parseCh (pre ++ encodeDec n ++ c :: post) (pre.length + (encodeDec n).length) c =
      some (pre.length + (encodeDec n).length + 1) := by
  have hn10 : n < 10 ^ (9 + 1) := by omega
  obtain ⟨hl1, hl2, hall, hval⟩ := toDigitsRev_props 9 n hn10
  have hall_rev : ∀ d ∈ (toDigitsRev 9 n).reverse, d < 10 :=
    fun d hd => hall d (List.mem_reverse.mp hd)
  have hdec := parseDecAux_digits pre post c hc (toDigitsRev 9 n).reverse 0 0 hall_rev
    (by simp; omega) (by simp; omega) (by rw [hval]; exact hn)
  rw [hval] at hdec
  refine ⟨by simpa [parseDec, encodeDec] using hdec, ?_⟩
  have hlen : pre.length + (encodeDec n).length = (pre ++ encodeDec n).length := by simp
  rw [hlen]
  exact parseCh_at_prefix (pre ++ encodeDec n) post c

/-! ## 2. Canonical 7-Bit LEB128 Varint Encoder (`encodeVarint`) & Round-Trip -/

/-- Encode `x` in 7-bit unsigned LEB128 using at most `fuel + 1` bytes. -/
def encodeVarintAux : Nat → Nat → List UInt8
  | 0, x => [UInt8.ofNat (x % 128)]
  | fuel + 1, x =>
    if x < 128 then [UInt8.ofNat x]
    else UInt8.ofNat ((x % 128) + 128) :: encodeVarintAux fuel (x / 128)

/-- Canonical 32-bit LEB128 varint encoder (`1..5` bytes). -/
def encodeVarint (n : Nat) : List UInt8 :=
  encodeVarintAux 4 n

private theorem fin128_term_props : ∀ r : Fin 128,
    (UInt8.ofNat r.val).toNat &&& 0x7F = r.val ∧
    ((UInt8.ofNat r.val).toNat &&& 0x80 == 0) = true := by
  decide

private theorem fin128_cont_props : ∀ r : Fin 128,
    (UInt8.ofNat (r.val + 128)).toNat &&& 0x7F = r.val ∧
    ((UInt8.ofNat (r.val + 128)).toNat &&& 0x80 == 0) = false := by
  decide

private theorem nat_split_mod128 (y i : Nat) :
    ((y % 128) <<< (7 * i)) ||| ((y / 128) <<< (7 * (i + 1))) = y <<< (7 * i) := by
  have h7f : y % 128 = y &&& 0x7F := by
    rw [show (0x7F : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hdiv : y / 128 = y >>> 7 := by
    rw [Nat.shiftRight_eq_div_pow]
  rw [h7f, hdiv]
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hb : 7 * i ≤ b
  · by_cases h7 : b - 7 * i < 7
    · have h127 : (0x7F : Nat).testBit (b - 7 * i) = true := by
        have hk : b - 7 * i = 0 ∨ b - 7 * i = 1 ∨ b - 7 * i = 2 ∨ b - 7 * i = 3 ∨
            b - 7 * i = 4 ∨ b - 7 * i = 5 ∨ b - 7 * i = 6 := by omega
        rcases hk with h | h | h | h | h | h | h <;> rw [h] <;> decide
      have hge_f : ¬ (b ≥ 7 * (i + 1)) := by omega
      simp [hb, h127, hge_f]
    · have h127 : (0x7F : Nat).testBit (b - 7 * i) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hlt : 0x7F < 2 ^ (b - 7 * i) := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 7 ≤ b - 7 * i)
          omega
        rw [Nat.div_eq_of_lt hlt]; decide
      have hge_t : b ≥ 7 * (i + 1) := by omega
      have hidx : 7 + (b - 7 * (i + 1)) = b - 7 * i := by omega
      simp [hb, h127, hge_t, hidx]
  · have hge2 : ¬ (b ≥ 7 * (i + 1)) := by omega
    simp [hb, hge2]

private theorem parseVarintAux_encodeVarintAux (post : List UInt8) :
    ∀ (k : Nat) (pre : List UInt8) (acc y i : Nat),
      i + k = 4 →
      y < 2 ^ (7 * (k + 1)) →
      acc ||| (y <<< (7 * i)) < 2 ^ 32 →
      parseVarintAux (pre ++ encodeVarintAux k y ++ post) pre.length acc i =
        some (UInt32.ofNat (acc ||| (y <<< (7 * i))),
          pre.length + (encodeVarintAux k y).length)
  | 0, pre, acc, y, i, hik, hy, htot => by
    simp only [Nat.zero_add, Nat.mul_one] at hy
    have hy128 : y < 128 := hy
    obtain ⟨h7f, h80⟩ := fin128_term_props ⟨y, hy128⟩
    dsimp only [Fin.val_mk] at h7f h80
    have hnot_ov : ¬ (0xFFFFFFFF < acc ||| (y <<< (7 * i))) := by omega
    dsimp only [encodeVarintAux]
    rw [Nat.mod_eq_of_lt hy128, parseVarintAux_step]
    simp only [show i < 5 by omega, ↓reduceIte]
    have hlt : pre.length < (pre ++ [UInt8.ofNat y] ++ post).length := by simp
    simp only [hlt, ↓reduceDIte, getElem_mid_append, h7f, h80, hnot_ov, ↓reduceIte,
      List.length_singleton]
  | k + 1, pre, acc, y, i, hik, hy, htot => by
    unfold encodeVarintAux
    by_cases hy128 : y < 128
    · obtain ⟨h7f, h80⟩ := fin128_term_props ⟨y, hy128⟩
      dsimp only [Fin.val_mk] at h7f h80
      have hnot_ov : ¬ (0xFFFFFFFF < acc ||| (y <<< (7 * i))) := by omega
      simp only [hy128, ↓reduceIte]
      rw [parseVarintAux_step]
      simp only [show i < 5 by omega, ↓reduceIte]
      have hlt : pre.length < (pre ++ [UInt8.ofNat y] ++ post).length := by simp
      simp only [hlt, ↓reduceDIte, getElem_mid_append, h7f, h80, hnot_ov, ↓reduceIte,
        List.length_singleton]
    · simp only [hy128, ↓reduceIte]
      have hmod : y % 128 < 128 := Nat.mod_lt y (by decide)
      obtain ⟨h7f, h80⟩ := fin128_cont_props ⟨y % 128, hmod⟩
      dsimp only [Fin.val_mk] at h7f h80
      let b0 := UInt8.ofNat (y % 128 + 128)
      let restBs := encodeVarintAux k (y / 128)
      change parseVarintAux (pre ++ (b0 :: restBs) ++ post) pre.length acc i = _
      have hassoc0 : pre ++ (b0 :: restBs) ++ post = pre ++ b0 :: (restBs ++ post) := by
        simp only [List.append_assoc, List.cons_append]
      rw [hassoc0, parseVarintAux_step]
      simp only [show i < 5 by omega, ↓reduceIte]
      have hlt : pre.length < (pre ++ b0 :: (restBs ++ post)).length := by simp
      simp only [hlt, ↓reduceDIte, getElem_mid]
      dsimp only [b0] at h7f h80 ⊢
      rw [h7f, h80]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrew : pre ++ UInt8.ofNat (y % 128 + 128) :: (restBs ++ post) =
          (pre ++ [UInt8.ofNat (y % 128 + 128)]) ++ restBs ++ post := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hlen1 : (pre ++ [UInt8.ofNat (y % 128 + 128)]).length = pre.length + 1 := by simp
      have hpow : 2 ^ (7 * (k + 1 + 1)) = 128 * 2 ^ (7 * (k + 1)) := by
        rw [show 7 * (k + 1 + 1) = 7 + 7 * (k + 1) by omega, Nat.pow_add]
      have hdiv_lt : y / 128 < 2 ^ (7 * (k + 1)) := by omega
      have hor_assoc :
          (acc ||| ((y % 128) <<< (7 * i))) ||| ((y / 128) <<< (7 * (i + 1))) =
            acc ||| (y <<< (7 * i)) := by
        rw [Nat.or_assoc, nat_split_mod128]
      dsimp only [restBs] at hrew ⊢
      rw [hrew, ← hlen1,
        parseVarintAux_encodeVarintAux post k (pre ++ [UInt8.ofNat (y % 128 + 128)])
          (acc ||| ((y % 128) <<< (7 * i))) (y / 128) (i + 1) (by omega) hdiv_lt
          (by rw [hor_assoc]; exact htot)]
      rw [hor_assoc, hlen1]
      simp only [List.length_cons, Option.some.injEq, Prod.mk.injEq, true_and]
      omega

/-- Exact round-trip for `encodeVarint` on any 32-bit unsigned value `n < 2^32`. -/
theorem parseVarint_encodeVarint (pre post : List UInt8) (n : Nat) (hn : n < 2 ^ 32) :
    parseVarint (pre ++ encodeVarint n ++ post) pre.length =
      some (UInt32.ofNat n, pre.length + (encodeVarint n).length) := by
  have hy35 : n < 2 ^ (7 * (4 + 1)) := by omega
  have h := parseVarintAux_encodeVarintAux post 4 pre 0 n 0 rfl hy35 (by simpa using hn)
  simpa [parseVarint, encodeVarint] using h

/-! ## 3. Canonical Binary AIGER 1.0 & 1.9 Encoders + Round-Trips -/

/-- Encode a decimal line `"<n>\n"`. -/
def encodeDecLine (n : Nat) : List UInt8 :=
  encodeDec n ++ [10]

/-- Encode a single AIGER latch line (`"<nxt>\n"` when `.zero`, else `"<nxt> <rst>\n"`). -/
def encodeLatchLine (I idx : Nat) (nxt : UInt32) (rst : LatchReset) : List UInt8 :=
  match rst with
  | .zero => encodeDec nxt.toNat ++ [10]
  | .one => encodeDec nxt.toNat ++ [32] ++ encodeDec 1 ++ [10]
  | .undef => encodeDec nxt.toNat ++ [32] ++ encodeDec (2 * (I + 1 + idx)) ++ [10]

/-- Structurally recursive encoder for `k` latches starting at index `idx`. -/
def encodeLatchesGo (I : Nat) (lnxt : Array UInt32) (lrst : Array LatchReset) :
    Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, idx =>
    encodeLatchLine I idx (lnxt.getD idx 0) (lrst.getD idx .zero) ++
      encodeLatchesGo I lnxt lrst k (idx + 1)

/-- Encode a list of `UInt32` literals as `"<lit>\n"` lines. -/
def encodeLitLines : List UInt32 → List UInt8
  | [] => []
  | l :: ls => encodeDecLine l.toNat ++ encodeLitLines ls

/-- Encode `A` delta-coded AND gates (`ands[j] = (r1, r0)` with `r1 ≤ r0 < 2*(I+L+1+j)`). -/
def encodeAndsAux (I L : Nat) : Nat → List (UInt32 × UInt32) → List UInt8
  | _, [] => []
  | j, (r1, r0) :: rest =>
    let lhs := 2 * (I + L + 1 + j)
    encodeVarint (lhs - r0.toNat) ++ encodeVarint (r0.toNat - r1.toNat) ++
      encodeAndsAux I L (j + 1) rest

/-- Encode 5-field binary AIGER 1.0 header `"aig M I L O A\n"`. -/
def encodeAigerHdr (M I L O A : Nat) : List UInt8 :=
  [97, 105, 103, 32] ++ encodeDec M ++ [32] ++ encodeDec I ++ [32] ++
  encodeDec L ++ [32] ++ encodeDec O ++ [32] ++ encodeDec A ++ [10]

/-- Canonical binary AIGER 1.0 encoder (`5`-field header, latches, outputs, delta ANDs). -/
def encodeAigerSeq (g : AigerSeq) : List UInt8 :=
  encodeAigerHdr g.M g.I g.L g.O g.A ++
  encodeLatchesGo g.I g.latchNext g.latchReset g.L 0 ++
  encodeLitLines g.outs.toList ++
  encodeAndsAux g.I g.L 0 g.ands.toList

/-- Encode 9-field binary AIGER 1.9 header `"aig M I L O A B C J F\n"`. -/
def encodeAigerHdr19 (M I L O A B C J F : Nat) : List UInt8 :=
  [97, 105, 103, 32] ++ encodeDec M ++ [32] ++ encodeDec I ++ [32] ++
  encodeDec L ++ [32] ++ encodeDec O ++ [32] ++ encodeDec A ++ [32] ++
  encodeDec B ++ [32] ++ encodeDec C ++ [32] ++ encodeDec J ++ [32] ++
  encodeDec F ++ [10]

/-- Canonical 9-field binary AIGER 1.9 encoder (`B/C/J/F` property sections included). -/
def encodeAiger19 (g : Aiger19) : List UInt8 :=
  let b := g.base
  encodeAigerHdr19 b.M b.I b.L b.O b.A g.bad.size g.cons.size g.justice.size g.fair.size ++
  encodeLatchesGo b.I b.latchNext b.latchReset b.L 0 ++
  encodeLitLines b.outs.toList ++
  encodeLitLines g.bad.toList ++
  encodeLitLines g.cons.toList ++
  (g.justice.toList.flatMap fun jl => encodeDecLine jl.size) ++
  (g.justice.toList.flatMap fun jl => encodeLitLines jl.toList) ++
  encodeLitLines g.fair.toList ++
  encodeAndsAux b.I b.L 0 b.ands.toList

private theorem not_digit_10 : ¬ (48 ≤ (10 : UInt8).toNat ∧ (10 : UInt8).toNat ≤ 57) := by
  decide

private theorem not_digit_32 : ¬ (48 ≤ (32 : UInt8).toNat ∧ (32 : UInt8).toNat ≤ 57) := by
  decide

private theorem parseAigOutsAux_encodeLitLines (M : Nat) :
    ∀ (ls : List UInt32) (pre post : List UInt8) (acc : Array UInt32),
      (∀ l ∈ ls, l.toNat ≤ 2 * M + 1) →
      2 * M + 1 < 2 ^ 32 →
      parseAigOutsAux (pre ++ encodeLitLines ls ++ post) M ls.length pre.length acc =
        some (acc ++ ls.toArray, pre.length + (encodeLitLines ls).length)
  | [], pre, post, acc, _, _ => by
    simp only [encodeLitLines, List.append_nil, List.length_nil, parseAigOutsAux, Nat.add_zero]
    have hempty : ([] : List UInt32).toArray = #[] := rfl
    rw [hempty, Array.append_empty]
  | l :: ls, pre, post, acc, hbd, hM32 => by
    have hl_bd : l.toNat ≤ 2 * M + 1 := hbd l (by simp)
    have hls_bd : ∀ x ∈ ls, x.toNat ≤ 2 * M + 1 := fun x hx => hbd x (by simp [hx])
    dsimp only [encodeLitLines, encodeDecLine, List.length_cons]
    unfold parseAigOutsAux
    have hrew1 : pre ++ ((encodeDec l.toNat ++ [10]) ++ encodeLitLines ls) ++ post =
        pre ++ encodeDec l.toNat ++ 10 :: (encodeLitLines ls ++ post) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    obtain ⟨hd, hc⟩ := parseDec_encodeDec pre (encodeLitLines ls ++ post) 10 not_digit_10
      l.toNat (by omega)
    rw [hrew1, hd, UInt32.ofNat_toNat]
    have hnot_gt : ¬ (2 * M + 1 < l.toNat) := by omega
    simp only [hnot_gt, ↓reduceIte, hc]
    have hrew2 : pre ++ encodeDec l.toNat ++ 10 :: (encodeLitLines ls ++ post) =
        (pre ++ encodeDec l.toNat ++ [10]) ++ encodeLitLines ls ++ post := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hlen1 : (pre ++ encodeDec l.toNat ++ [10]).length =
        pre.length + (encodeDec l.toNat).length + 1 := by
      simp only [List.length_append, List.length_singleton]
    rw [hrew2, ← hlen1,
      parseAigOutsAux_encodeLitLines M ls (pre ++ encodeDec l.toNat ++ [10]) post
        (acc.push l) hls_bd hM32]
    have harr : acc.push l ++ ls.toArray = acc ++ (l :: ls).toArray := by
      apply Array.toList_inj.mp
      simp [Array.toList_append]
    rw [harr, hlen1]
    simp only [List.length_append, List.length_singleton, Option.some.injEq, Prod.mk.injEq,
      true_and]
    omega

private theorem parseLatchesAux_encodeLatchesGo (I M L : Nat)
    (lnxt : Array UInt32) (lrst : Array LatchReset)
    (hszN : lnxt.size = L) (hszR : lrst.size = L)
    (hbd : ∀ i (hi : i < lnxt.size), lnxt[i].toNat ≤ 2 * M + 1)
    (hIL : I + L ≤ M) (hM32 : 2 * M + 1 < 2 ^ 32) :
    ∀ (k idx : Nat) (pre post : List UInt8) (accN : Array UInt32) (accR : Array LatchReset),
      idx + k = L →
      parseLatchesAux (pre ++ encodeLatchesGo I lnxt lrst k idx ++ post) I M L idx
        pre.length accN accR =
        some (accN ++ (lnxt.toList.drop idx).toArray,
              accR ++ (lrst.toList.drop idx).toArray,
              pre.length + (encodeLatchesGo I lnxt lrst k idx).length)
  | 0, idx, pre, post, accN, accR, hik => by
    have heq : idx = L := by omega
    subst heq
    dsimp only [encodeLatchesGo]
    rw [List.append_nil, parseLatchesAux_step]
    simp only [Nat.lt_irrefl, ↓reduceIte, List.length_nil, Nat.add_zero]
    have hdN : lnxt.toList.drop idx = [] := by simp [← hszN]
    have hdR : lrst.toList.drop idx = [] := by simp [← hszR]
    rw [hdN, hdR]
    have heN : ([] : List UInt32).toArray = #[] := rfl
    have heR : ([] : List LatchReset).toArray = #[] := rfl
    rw [heN, heR, Array.append_empty, Array.append_empty]
  | k + 1, idx, pre, post, accN, accR, hik => by
    have hlt : idx < L := by omega
    have hltN : idx < lnxt.size := by omega
    have hltR : idx < lrst.size := by omega
    dsimp only [encodeLatchesGo]
    have hgetN : lnxt.getD idx 0 = lnxt[idx] := by simp [Array.getD, hltN]
    have hgetR : lrst.getD idx .zero = lrst[idx] := by simp [Array.getD, hltR]
    rw [hgetN, hgetR]
    let tailBs := encodeLatchesGo I lnxt lrst k (idx + 1)
    have hnxt_bd : lnxt[idx].toNat ≤ 2 * M + 1 := hbd idx hltN
    have hnot_gt : ¬ (2 * M + 1 < lnxt[idx].toNat) := by omega
    have hdropN : accN.push lnxt[idx] ++ (lnxt.toList.drop (idx + 1)).toArray =
        accN ++ (lnxt.toList.drop idx).toArray := by
      apply Array.toList_inj.mp
      have hltL : idx < lnxt.toList.length := by simpa using hltN
      simp [Array.toList_append, List.drop_eq_getElem_cons hltL]
    have hdropR : ∀ r : LatchReset, r = lrst[idx] →
        accR.push r ++ (lrst.toList.drop (idx + 1)).toArray =
        accR ++ (lrst.toList.drop idx).toArray := by
      intro r hr; subst hr
      apply Array.toList_inj.mp
      have hltL : idx < lrst.toList.length := by simpa using hltR
      simp [Array.toList_append, List.drop_eq_getElem_cons hltL]
    cases hr : lrst[idx] with
    | zero =>
      dsimp only [encodeLatchLine]
      rw [parseLatchesAux_step]
      simp only [hlt, ↓reduceIte]
      have hrew1 : pre ++ ((encodeDec lnxt[idx].toNat ++ [10]) ++ tailBs) ++ post =
          pre ++ encodeDec lnxt[idx].toNat ++ 10 :: (tailBs ++ post) := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      obtain ⟨hd, _⟩ := parseDec_encodeDec pre (tailBs ++ post) 10 not_digit_10
        lnxt[idx].toNat (by omega)
      rw [hrew1, hd]
      dsimp (config := { zeta := false }) only []
      rw [UInt32.ofNat_toNat]
      simp only [hnot_gt, ↓reduceIte]
      have hp1_eq : pre.length + (encodeDec lnxt[idx].toNat).length =
          (pre ++ encodeDec lnxt[idx].toNat).length := by simp
      have hp1_lt : (pre ++ encodeDec lnxt[idx].toNat).length <
          (pre ++ encodeDec lnxt[idx].toNat ++ 10 :: (tailBs ++ post)).length := by simp
      rw [hp1_eq]
      simp only [hp1_lt, ↓reduceDIte, getElem_mid, beq_self_eq_true, ↓reduceIte]
      have hrew2 : (pre ++ encodeDec lnxt[idx].toNat) ++ 10 :: (tailBs ++ post) =
          (pre ++ encodeDec lnxt[idx].toNat ++ [10]) ++ tailBs ++ post := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hlen2 : (pre ++ encodeDec lnxt[idx].toNat ++ [10]).length =
          (pre ++ encodeDec lnxt[idx].toNat).length + 1 := by
        rw [List.length_append, List.length_singleton]
      rw [hrew2, ← hlen2,
        parseLatchesAux_encodeLatchesGo I M L lnxt lrst hszN hszR hbd hIL hM32 k (idx + 1)
          (pre ++ encodeDec lnxt[idx].toNat ++ [10]) post (accN.push lnxt[idx])
          (accR.push .zero) (by omega)]
      rw [hdropN, hdropR .zero hr.symm, hlen2, ← hp1_eq]
      simp only [List.length_append, List.length_singleton, Option.some.injEq, Prod.mk.injEq,
        true_and]
      omega
    | one =>
      dsimp only [encodeLatchLine]
      rw [parseLatchesAux_step]
      simp only [hlt, ↓reduceIte]
      let rest1 := encodeDec 1 ++ [10] ++ tailBs ++ post
      have hrew1 : pre ++ ((encodeDec lnxt[idx].toNat ++ [32] ++ encodeDec 1 ++ [10]) ++ tailBs) ++
          post = pre ++ encodeDec lnxt[idx].toNat ++ 32 :: rest1 := by
        dsimp only [rest1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
      obtain ⟨hd1, _⟩ := parseDec_encodeDec pre rest1 32 not_digit_32 lnxt[idx].toNat (by omega)
      rw [hrew1, hd1]
      dsimp (config := { zeta := false }) only []
      rw [UInt32.ofNat_toNat]
      simp only [hnot_gt, ↓reduceIte]
      have hp1_eq : pre.length + (encodeDec lnxt[idx].toNat).length =
          (pre ++ encodeDec lnxt[idx].toNat).length := by simp
      have hp1_lt : (pre ++ encodeDec lnxt[idx].toNat).length <
          (pre ++ encodeDec lnxt[idx].toNat ++ 32 :: rest1).length := by simp
      rw [hp1_eq]
      simp only [hp1_lt, ↓reduceDIte, getElem_mid]
      have hne10 : ((32 : UInt8) == 10) = false := by decide
      simp only [hne10, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
      let pre2 := pre ++ encodeDec lnxt[idx].toNat ++ [32]
      have hpre2_len : pre2.length = (pre ++ encodeDec lnxt[idx].toNat).length + 1 := by
        dsimp only [pre2]; rw [List.length_append, List.length_singleton]
      have hrew2 : (pre ++ encodeDec lnxt[idx].toNat) ++ 32 :: rest1 =
          pre2 ++ encodeDec 1 ++ 10 :: (tailBs ++ post) := by
        dsimp only [pre2, rest1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
      obtain ⟨hd2, hc2⟩ := parseDec_encodeDec pre2 (tailBs ++ post) 10 not_digit_10
        1 (by decide)
      rw [hrew2, ← hpre2_len, hd2]
      dsimp (config := { zeta := false }) only []
      rw [hc2]
      dsimp (config := { zeta := false }) only []
      have h0_f : (UInt32.ofNat 1 == 0) = false := by decide
      have h1_t : (UInt32.ofNat 1 == 1) = true := by decide
      simp only [h0_f, h1_t, Bool.false_eq_true, ↓reduceIte]
      let pre3 := pre2 ++ encodeDec 1 ++ [10]
      have hrew3 : pre2 ++ encodeDec 1 ++ 10 :: (tailBs ++ post) = pre3 ++ tailBs ++ post := by
        dsimp only [pre3]; simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hlen3 : pre3.length = pre2.length + (encodeDec 1).length + 1 := by
        dsimp only [pre3]; simp only [List.length_append, List.length_singleton]
      rw [hrew3, ← hlen3,
        parseLatchesAux_encodeLatchesGo I M L lnxt lrst hszN hszR hbd hIL hM32 k (idx + 1)
          pre3 post (accN.push lnxt[idx]) (accR.push .one) (by omega)]
      rw [hdropN, hdropR .one hr.symm, hlen3, hpre2_len, ← hp1_eq]
      simp only [List.length_append, List.length_singleton, Option.some.injEq, Prod.mk.injEq,
        true_and]
      omega
    | undef =>
      dsimp only [encodeLatchLine]
      rw [parseLatchesAux_step]
      simp only [hlt, ↓reduceIte]
      have huval_lt32 : 2 * (I + 1 + idx) < 2 ^ 32 := by omega
      let rest1 := encodeDec (2 * (I + 1 + idx)) ++ [10] ++ tailBs ++ post
      have hrew1 :
          pre ++ ((encodeDec lnxt[idx].toNat ++ [32] ++ encodeDec (2 * (I + 1 + idx)) ++ [10]) ++
            tailBs) ++ post =
          pre ++ encodeDec lnxt[idx].toNat ++ 32 :: rest1 := by
        dsimp only [rest1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
      obtain ⟨hd1, _⟩ := parseDec_encodeDec pre rest1 32 not_digit_32 lnxt[idx].toNat (by omega)
      rw [hrew1, hd1]
      dsimp (config := { zeta := false }) only []
      rw [UInt32.ofNat_toNat]
      simp only [hnot_gt, ↓reduceIte]
      have hp1_eq : pre.length + (encodeDec lnxt[idx].toNat).length =
          (pre ++ encodeDec lnxt[idx].toNat).length := by simp
      have hp1_lt : (pre ++ encodeDec lnxt[idx].toNat).length <
          (pre ++ encodeDec lnxt[idx].toNat ++ 32 :: rest1).length := by simp
      rw [hp1_eq]
      simp only [hp1_lt, ↓reduceDIte, getElem_mid]
      have hne10 : ((32 : UInt8) == 10) = false := by decide
      simp only [hne10, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
      let pre2 := pre ++ encodeDec lnxt[idx].toNat ++ [32]
      have hpre2_len : pre2.length = (pre ++ encodeDec lnxt[idx].toNat).length + 1 := by
        dsimp only [pre2]; rw [List.length_append, List.length_singleton]
      have hrew2 : (pre ++ encodeDec lnxt[idx].toNat) ++ 32 :: rest1 =
          pre2 ++ encodeDec (2 * (I + 1 + idx)) ++ 10 :: (tailBs ++ post) := by
        dsimp only [pre2, rest1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
      obtain ⟨hd2, hc2⟩ := parseDec_encodeDec pre2 (tailBs ++ post) 10 not_digit_10
        (2 * (I + 1 + idx)) huval_lt32
      rw [hrew2, ← hpre2_len, hd2]
      dsimp (config := { zeta := false }) only []
      rw [hc2]
      dsimp (config := { zeta := false }) only []
      have hu_toNat : (UInt32.ofNat (2 * (I + 1 + idx))).toNat = 2 * (I + 1 + idx) := by
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt huval_lt32]
      have h0_f : (UInt32.ofNat (2 * (I + 1 + idx)) == 0) = false := by
        apply beq_false_of_ne; intro h0
        have := congrArg UInt32.toNat h0
        rw [hu_toNat, show (0 : UInt32).toNat = 0 from rfl] at this; omega
      have h1_f : (UInt32.ofNat (2 * (I + 1 + idx)) == 1) = false := by
        apply beq_false_of_ne; intro h1
        have := congrArg UInt32.toNat h1
        rw [hu_toNat, show (1 : UInt32).toNat = 1 from rfl] at this; omega
      have hu_t : ((UInt32.ofNat (2 * (I + 1 + idx))).toNat == 2 * (I + 1 + idx)) = true :=
        beq_iff_eq.mpr hu_toNat
      simp only [h0_f, h1_f, hu_t, Bool.false_eq_true, ↓reduceIte]
      let pre3 := pre2 ++ encodeDec (2 * (I + 1 + idx)) ++ [10]
      have hrew3 : pre2 ++ encodeDec (2 * (I + 1 + idx)) ++ 10 :: (tailBs ++ post) =
          pre3 ++ tailBs ++ post := by
        dsimp only [pre3]; simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hlen3 : pre3.length =
          pre2.length + (encodeDec (2 * (I + 1 + idx))).length + 1 := by
        dsimp only [pre3]; simp only [List.length_append, List.length_singleton]
      rw [hrew3, ← hlen3,
        parseLatchesAux_encodeLatchesGo I M L lnxt lrst hszN hszR hbd hIL hM32 k (idx + 1)
          pre3 post (accN.push lnxt[idx]) (accR.push .undef) (by omega)]
      rw [hdropN, hdropR .undef hr.symm, hlen3, hpre2_len, ← hp1_eq]
      simp only [List.length_append, List.length_singleton, Option.some.injEq, Prod.mk.injEq,
        true_and]
      omega

private theorem parseAigAndsAux_encodeAndsAux (I L total : Nat) (ands : Array (UInt32 × UInt32))
    (hsz : ands.size = total)
    (hwf : ∀ j (hj : j < ands.size),
      (ands[j].1 >>> 1).toNat < I + L + 1 + j ∧
      (ands[j].2 >>> 1).toNat < I + L + 1 + j ∧
      ands[j].1.toNat ≤ ands[j].2.toNat)
    (h32 : 2 * (I + L + total) < 2 ^ 32) :
    ∀ (k j : Nat) (pre post : List UInt8) (acc : Array (UInt32 × UInt32)),
      j + k = total →
      parseAigAndsAux (pre ++ encodeAndsAux I L j (ands.toList.drop j) ++ post)
        I L total j pre.length acc =
        some (acc ++ (ands.toList.drop j).toArray,
              pre.length + (encodeAndsAux I L j (ands.toList.drop j)).length)
  | 0, j, pre, post, acc, hjk => by
    have heq : j = total := by omega
    subst heq
    have hdrop : ands.toList.drop j = [] := by simp [← hsz]
    rw [hdrop]
    dsimp only [encodeAndsAux]
    rw [List.append_nil, parseAigAndsAux_step]
    simp only [Nat.lt_irrefl, ↓reduceIte, List.length_nil, Nat.add_zero]
    have heA : ([] : List (UInt32 × UInt32)).toArray = #[] := rfl
    rw [heA, Array.append_empty]
  | k + 1, j, pre, post, acc, hjk => by
    have hlt : j < total := by omega
    have hltA : j < ands.size := by omega
    have hltL : j < ands.toList.length := by simpa using hltA
    have hdrop_cons : ands.toList.drop j = ands[j] :: ands.toList.drop (j + 1) := by
      simpa using (List.drop_eq_getElem_cons hltL)
    rw [hdrop_cons]
    rcases hg : ands[j] with ⟨r1, r0⟩
    dsimp only [encodeAndsAux]
    have hwf_j := hwf j hltA
    rw [hg] at hwf_j
    have hr0_lt : r0.toNat < 2 * (I + L + 1 + j) := by
      have hdiv : (r0 >>> 1).toNat < I + L + 1 + j := hwf_j.2.1
      rw [u32_lsr1_toNat] at hdiv; omega
    have hr1_le : r1.toNat ≤ r0.toNat := hwf_j.2.2
    have hd0_32 : 2 * (I + L + 1 + j) - r0.toNat < 2 ^ 32 := by omega
    have hd1_32 : r0.toNat - r1.toNat < 2 ^ 32 := by omega
    let tailBs := encodeAndsAux I L (j + 1) (ands.toList.drop (j + 1))
    rw [parseAigAndsAux_step]
    simp only [hlt, ↓reduceIte]
    have hrew1 : pre ++ ((encodeVarint (2 * (I + L + 1 + j) - r0.toNat) ++
        encodeVarint (r0.toNat - r1.toNat)) ++ tailBs) ++ post =
        pre ++ encodeVarint (2 * (I + L + 1 + j) - r0.toNat) ++
          (encodeVarint (r0.toNat - r1.toNat) ++ tailBs ++ post) := by
      simp only [List.append_assoc]
    rw [hrew1, parseVarint_encodeVarint pre
      (encodeVarint (r0.toNat - r1.toNat) ++ tailBs ++ post)
      (2 * (I + L + 1 + j) - r0.toNat) hd0_32]
    dsimp (config := { zeta := false }) only []
    have hd0_toNat : (UInt32.ofNat (2 * (I + L + 1 + j) - r0.toNat)).toNat =
        2 * (I + L + 1 + j) - r0.toNat := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hd0_32]
    have hd0_0f : (UInt32.ofNat (2 * (I + L + 1 + j) - r0.toNat) == 0) = false := by
      apply beq_false_of_ne; intro h0
      have := congrArg UInt32.toNat h0
      rw [hd0_toNat, show (0 : UInt32).toNat = 0 from rfl] at this; omega
    have hd0_bd : decide (2 * (I + L + 1 + j) < 2 * (I + L + 1 + j) - r0.toNat) = false :=
      decide_eq_false (by omega)
    rw [hd0_0f, hd0_toNat, hd0_bd]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hsub0 : 2 * (I + L + 1 + j) - (2 * (I + L + 1 + j) - r0.toNat) = r0.toNat := by omega
    rw [hsub0]
    let pre1 := pre ++ encodeVarint (2 * (I + L + 1 + j) - r0.toNat)
    have hpre1_len : pre1.length =
        pre.length + (encodeVarint (2 * (I + L + 1 + j) - r0.toNat)).length := by
      dsimp only [pre1]; simp
    have hrew2 : pre ++ encodeVarint (2 * (I + L + 1 + j) - r0.toNat) ++
        (encodeVarint (r0.toNat - r1.toNat) ++ tailBs ++ post) =
        pre1 ++ encodeVarint (r0.toNat - r1.toNat) ++ (tailBs ++ post) := by
      dsimp only [pre1]; simp only [List.append_assoc]
    rw [hrew2, ← hpre1_len, parseVarint_encodeVarint pre1 (tailBs ++ post)
      (r0.toNat - r1.toNat) hd1_32]
    dsimp (config := { zeta := false }) only []
    have hd1_toNat : (UInt32.ofNat (r0.toNat - r1.toNat)).toNat = r0.toNat - r1.toNat := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hd1_32]
    rw [hd1_toNat]
    have hd1_not_gt : ¬ (r0.toNat < r0.toNat - r1.toNat) := by omega
    simp only [hd1_not_gt, ↓reduceIte]
    have hsub1 : r0.toNat - (r0.toNat - r1.toNat) = r1.toNat := by omega
    rw [hsub1, UInt32.ofNat_toNat, UInt32.ofNat_toNat]
    let pre2 := pre1 ++ encodeVarint (r0.toNat - r1.toNat)
    have hrew3 : pre1 ++ encodeVarint (r0.toNat - r1.toNat) ++ (tailBs ++ post) =
        pre2 ++ tailBs ++ post := by
      dsimp only [pre2]; simp only [List.append_assoc]
    have hlen2 : pre2.length = pre1.length + (encodeVarint (r0.toNat - r1.toNat)).length := by
      dsimp only [pre2]; simp
    rw [hrew3, ← hlen2,
      parseAigAndsAux_encodeAndsAux I L total ands hsz hwf h32 k (j + 1) pre2 post
        (acc.push (r1, r0)) (by omega)]
    have harr : acc.push (r1, r0) ++ (ands.toList.drop (j + 1)).toArray =
        acc ++ ((r1, r0) :: ands.toList.drop (j + 1)).toArray := by
      apply Array.toList_inj.mp
      simp [Array.toList_append]
    rw [harr, hlen2, hpre1_len]
    simp only [List.length_append, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

private theorem parseAigerHdr_encodeAigerHdr (post : List UInt8)
    {M I L O A : Nat} (hM : M ≤ aigerMaxM) (hsum : M = I + L + A) (hO : O < 2 ^ 32) :
    parseAigerHdr (encodeAigerHdr M I L O A ++ post) =
      some ({ M := M, I := I, L := L, O := O, A := A }, (encodeAigerHdr M I L O A).length) := by
  have hM32 : M < 2 ^ 32 := by unfold aigerMaxM at hM; omega
  have hI32 : I < 2 ^ 32 := by omega
  have hL32 : L < 2 ^ 32 := by omega
  have hA32 : A < 2 ^ 32 := by omega
  let body := encodeDec M ++ [32] ++ encodeDec I ++ [32] ++
      encodeDec L ++ [32] ++ encodeDec O ++ [32] ++ encodeDec A ++ [10] ++ post
  have hfull : encodeAigerHdr M I L O A ++ post = [97, 105, 103, 32] ++ body := by
    dsimp only [encodeAigerHdr, body]; simp only [List.append_assoc]
  unfold parseAigerHdr
  simp only [bind, Option.bind]
  rw [hfull]
  have hp0 : parseCh ([97, 105, 103, 32] ++ body) 0 97 = some 1 :=
    parseCh_at_prefix [] (105 :: 103 :: 32 :: body) 97
  have hp1 : parseCh ([97, 105, 103, 32] ++ body) 1 105 = some 2 :=
    parseCh_at_prefix [97] (103 :: 32 :: body) 105
  have hp2 : parseCh ([97, 105, 103, 32] ++ body) 2 103 = some 3 :=
    parseCh_at_prefix [97, 105] (32 :: body) 103
  have hp3 : parseCh ([97, 105, 103, 32] ++ body) 3 32 = some 4 :=
    parseCh_at_prefix [97, 105, 103] body 32
  rw [hp0]; dsimp (config := { zeta := false }) only []
  rw [hp1]; dsimp (config := { zeta := false }) only []
  rw [hp2]; dsimp (config := { zeta := false }) only []
  rw [hp3]; dsimp (config := { zeta := false }) only []
  let pfx0 : List UInt8 := [97, 105, 103, 32]
  let pfx1 := pfx0 ++ encodeDec M ++ [32]
  let pfx2 := pfx1 ++ encodeDec I ++ [32]
  let pfx3 := pfx2 ++ encodeDec L ++ [32]
  let pfx4 := pfx3 ++ encodeDec O ++ [32]
  have hs0 : [97, 105, 103, 32] ++ body =
      pfx0 ++ encodeDec M ++ 32 :: (encodeDec I ++ [32] ++ encodeDec L ++ [32] ++
        encodeDec O ++ [32] ++ encodeDec A ++ [10] ++ post) := by
    dsimp only [pfx0, body]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨hdM, hcM⟩ := parseDec_encodeDec pfx0
    (encodeDec I ++ [32] ++ encodeDec L ++ [32] ++ encodeDec O ++ [32] ++
      encodeDec A ++ [10] ++ post) 32 not_digit_32 M hM32
  have hl0 : pfx0.length = 4 := rfl
  rw [hs0, ← hl0, hdM]; dsimp (config := { zeta := false }) only []
  rw [hcM]; dsimp (config := { zeta := false }) only []
  have hs1 : pfx0 ++ encodeDec M ++ 32 :: (encodeDec I ++ [32] ++ encodeDec L ++ [32] ++
      encodeDec O ++ [32] ++ encodeDec A ++ [10] ++ post) =
      pfx1 ++ encodeDec I ++ 32 :: (encodeDec L ++ [32] ++ encodeDec O ++ [32] ++
        encodeDec A ++ [10] ++ post) := by
    dsimp only [pfx1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hl1 : pfx1.length = pfx0.length + (encodeDec M).length + 1 := by
    dsimp only [pfx1]; simp only [List.length_append, List.length_singleton]
  obtain ⟨hdI, hcI⟩ := parseDec_encodeDec pfx1
    (encodeDec L ++ [32] ++ encodeDec O ++ [32] ++ encodeDec A ++ [10] ++ post)
    32 not_digit_32 I hI32
  rw [hs1, ← hl1, hdI]; dsimp (config := { zeta := false }) only []
  rw [hcI]; dsimp (config := { zeta := false }) only []
  have hs2 : pfx1 ++ encodeDec I ++ 32 :: (encodeDec L ++ [32] ++ encodeDec O ++ [32] ++
      encodeDec A ++ [10] ++ post) =
      pfx2 ++ encodeDec L ++ 32 :: (encodeDec O ++ [32] ++ encodeDec A ++ [10] ++ post) := by
    dsimp only [pfx2]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hl2 : pfx2.length = pfx1.length + (encodeDec I).length + 1 := by
    dsimp only [pfx2]; simp only [List.length_append, List.length_singleton]
  obtain ⟨hdL, hcL⟩ := parseDec_encodeDec pfx2
    (encodeDec O ++ [32] ++ encodeDec A ++ [10] ++ post) 32 not_digit_32 L hL32
  rw [hs2, ← hl2, hdL]; dsimp (config := { zeta := false }) only []
  rw [hcL]; dsimp (config := { zeta := false }) only []
  have hs3 : pfx2 ++ encodeDec L ++ 32 :: (encodeDec O ++ [32] ++ encodeDec A ++ [10] ++ post) =
      pfx3 ++ encodeDec O ++ 32 :: (encodeDec A ++ [10] ++ post) := by
    dsimp only [pfx3]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hl3 : pfx3.length = pfx2.length + (encodeDec L).length + 1 := by
    dsimp only [pfx3]; simp only [List.length_append, List.length_singleton]
  obtain ⟨hdO, hcO⟩ := parseDec_encodeDec pfx3 (encodeDec A ++ [10] ++ post) 32 not_digit_32 O hO
  rw [hs3, ← hl3, hdO]; dsimp (config := { zeta := false }) only []
  rw [hcO]; dsimp (config := { zeta := false }) only []
  have hs4 : pfx3 ++ encodeDec O ++ 32 :: (encodeDec A ++ [10] ++ post) =
      pfx4 ++ encodeDec A ++ 10 :: post := by
    dsimp only [pfx4]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hl4 : pfx4.length = pfx3.length + (encodeDec O).length + 1 := by
    dsimp only [pfx4]; simp only [List.length_append, List.length_singleton]
  obtain ⟨hdA, hcA⟩ := parseDec_encodeDec pfx4 post 10 not_digit_10 A hA32
  rw [hs4, ← hl4, hdA]; dsimp (config := { zeta := false }) only []
  rw [hcA]; dsimp (config := { zeta := false }) only []
  have huM : (UInt32.ofNat M).toNat = M := by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hM32]
  have huI : (UInt32.ofNat I).toNat = I := by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hI32]
  have huL : (UInt32.ofNat L).toNat = L := by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hL32]
  have huO : (UInt32.ofNat O).toNat = O := by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hO]
  have huA : (UInt32.ofNat A).toNat = A := by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hA32]
  rw [huM, huI, huL, huO, huA]
  have hc1 : decide (M ≤ aigerMaxM) = true := decide_eq_true hM
  have hc2 : (M == I + L + A) = true := beq_iff_eq.mpr hsum
  simp only [hc1, hc2, Bool.and_self, ↓reduceIte]
  rw [hl4, hl3, hl2, hl1, hl0]
  dsimp only [encodeAigerHdr]
  simp only [List.length_append, List.length_cons, List.length_nil]

/-- Exact round-trip for `encodeAigerSeq` on every well-formed `AigerSeq` (`g.O < 2^32`). -/
theorem parseAigerSeq_encodeAigerSeq {g : AigerSeq} (hwf : g.Wf) (hO : g.O < 2 ^ 32) :
    parseAigerSeq (encodeAigerSeq g) = some g := by
  have hM_le : g.M ≤ aigerMaxM := hwf.m_le
  have hM32 : 2 * g.M + 1 < 2 ^ 32 := by unfold aigerMaxM at hM_le; omega
  unfold parseAigerSeq encodeAigerSeq
  simp only [bind, Option.bind]
  let hdrBs := encodeAigerHdr g.M g.I g.L g.O g.A
  let latBs := encodeLatchesGo g.I g.latchNext g.latchReset g.L 0
  let outBs := encodeLitLines g.outs.toList
  let andBs := encodeAndsAux g.I g.L 0 g.ands.toList
  have hrew0 : hdrBs ++ latBs ++ outBs ++ andBs =
      hdrBs ++ (latBs ++ outBs ++ andBs) := by simp only [List.append_assoc]
  rw [hrew0, parseAigerHdr_encodeAigerHdr _ hM_le rfl hO]
  dsimp (config := { zeta := false }) only []
  have hrew1 : hdrBs ++ (latBs ++ outBs ++ andBs) = hdrBs ++ latBs ++ (outBs ++ andBs) := by
    simp only [List.append_assoc]
  rw [hrew1, parseLatchesAux_encodeLatchesGo g.I g.M g.L g.latchNext g.latchReset
      hwf.latchNext_sz hwf.latchReset_sz hwf.latchNext_bd (by dsimp only [AigerSeq.M]; omega)
      hM32 g.L 0 hdrBs (outBs ++ andBs) #[] #[] (Nat.zero_add g.L)]
  dsimp (config := { zeta := false }) only []
  let pre2 := hdrBs ++ latBs
  have hlen2 : pre2.length = hdrBs.length + latBs.length := by dsimp only [pre2]; simp
  have hout_len : g.outs.toList.length = g.O := by simp [hwf.outs_sz]
  have hout_bd : ∀ l ∈ g.outs.toList, l.toNat ≤ 2 * g.M + 1 := by
    intro l hl
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hl)
    exact hwf.outs_bd j hj
  have hrew2 : hdrBs ++ latBs ++ (outBs ++ andBs) = pre2 ++ outBs ++ andBs := by
    dsimp only [pre2]; simp only [List.append_assoc]
  have hout_step := hout_len ▸
    parseAigOutsAux_encodeLitLines g.M g.outs.toList pre2 andBs #[] hout_bd hM32
  rw [hrew2, ← hlen2, hout_step]
  dsimp (config := { zeta := false }) only []
  let pre3 := pre2 ++ outBs
  have hlen3 : pre3.length = pre2.length + outBs.length := by dsimp only [pre3]; simp
  have hrew3 : pre2 ++ outBs ++ andBs = pre3 ++ encodeAndsAux g.I g.L 0 (g.ands.toList.drop 0) ++
      [] := by
    dsimp only [pre3, andBs]; simp only [List.drop_zero, List.append_nil]
  rw [hrew3, ← hlen3,
    parseAigAndsAux_encodeAndsAux g.I g.L g.A g.ands hwf.ands_sz hwf.ands_wf
      (by dsimp only [AigerSeq.M] at hM32; omega) g.A 0 pre3 [] #[] (Nat.zero_add g.A)]
  dsimp (config := { zeta := false }) only []
  cases g
  simp only [List.drop_zero, Array.empty_append, Array.toArray_toList]

/-- Five-field AIGER 1.9 round-trip corollary on `encodeAigerSeq g`. -/
theorem parseAiger19_encodeAigerSeq {g : AigerSeq} (hwf : g.Wf) (hO : g.O < 2 ^ 32) :
    parseAiger19 (encodeAigerSeq g) = some (Aiger19.ofSeq g) :=
  parseAiger19_of_parseAigerSeq (parseAigerSeq_encodeAigerSeq hwf hO)

/-- ARiSCA binary AIGER parser round-trip on `encodeAigerSeq g` when `g.L = 0`
(directly powering `T2a` `arisca_check_bytes` miter certification). -/
theorem arisca_parseAig_encodeAigerSeq {g : AigerSeq} (hwf : g.Wf) (hL : g.L = 0)
    (hO : g.O < 2 ^ 32) :
    Arisca.parseAig ((encodeAigerSeq g).map UInt8.toNat) = some g.toArisca :=
  parseAig_of_parseAigerSeq (parseAigerSeq_encodeAigerSeq hwf hO) hL

/-! ## 4. Canonical `RMAP1` Binary Encoder (`encodeRMapFull`) & Round-Trip -/

/-- Encode one `RMapEntry` into its 32-bit `RMAP1` word (`Nat`). -/
def encodeRMapEntryWord : RMapEntry → Nat
  | .free => 0xFFFFFFFF
  | .constVal false => 0xFFFFFFFE
  | .constVal true => 0xFFFFFFFD
  | .goldBit idx false => 2 * idx
  | .goldBit idx true => 2 * idx + 1

/-- Canonical `RMAP1` binary encoder emitting `[magic, ver, L1, nPiConst]` + entries + PI consts. -/
def encodeRMapFull (rm : RMap) : List UInt8 :=
  u32sLE [rmapMagic.toNat, rmapVersion.toNat, rm.entries.size, rm.piConsts.length] ++
  u32sLE (rm.entries.toList.map encodeRMapEntryWord) ++
  u32sLE (rm.piConsts.flatMap fun (pi, b) => [pi, if b then 1 else 0])

private theorem u32LE_len_loc (n : Nat) : (u32LE n).length = 4 := rfl

private theorem u32sLE_len_loc (ws : List Nat) : (u32sLE ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ rest ih =>
    unfold u32sLE at ih ⊢
    rw [List.flatMap_cons, List.length_append, u32LE_len_loc, ih]; simp; omega

private theorem rd32LE_u32LE_loc (n : Nat) (hn : n < 2 ^ 32) (pfx sfx : List UInt8) :
    rd32LE (pfx ++ u32LE n ++ sfx) pfx.length = some (UInt32.ofNat n, pfx.length + 4) := by
  have hlen : pfx.length + 4 ≤ (pfx ++ u32LE n ++ sfx).length := by
    simp [u32LE_len_loc]
  unfold rd32LE
  simp only [hlen, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, and_true]
  have hb0 : (pfx ++ u32LE n ++ sfx)[pfx.length] = UInt8.ofNat (n &&& 0xFF) := by
    rw [List.getElem_append_left (by simp [u32LE_len_loc]),
      List.getElem_append_right (Nat.le_refl _)]
    simp [u32LE]
  have hb1 : (pfx ++ u32LE n ++ sfx)[pfx.length + 1] = UInt8.ofNat ((n >>> 8) &&& 0xFF) := by
    rw [List.getElem_append_left (by simp [u32LE_len_loc]),
      List.getElem_append_right (show pfx.length ≤ pfx.length + 1 by omega)]
    simp [u32LE]
  have hb2 : (pfx ++ u32LE n ++ sfx)[pfx.length + 2] = UInt8.ofNat ((n >>> 16) &&& 0xFF) := by
    rw [List.getElem_append_left (by simp [u32LE_len_loc]),
      List.getElem_append_right (show pfx.length ≤ pfx.length + 2 by omega)]
    simp [u32LE]
  have hb3 : (pfx ++ u32LE n ++ sfx)[pfx.length + 3] = UInt8.ofNat ((n >>> 24) &&& 0xFF) := by
    rw [List.getElem_append_left (by simp [u32LE_len_loc]),
      List.getElem_append_right (show pfx.length ≤ pfx.length + 3 by omega)]
    simp [u32LE]
  rw [hb0, hb1, hb2, hb3]
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((UInt8.ofNat (n &&& 0xFF)).toUInt32.toBitVec |||
    ((UInt8.ofNat ((n >>> 8) &&& 0xFF)).toUInt32.toBitVec <<< 8) |||
    ((UInt8.ofNat ((n >>> 16) &&& 0xFF)).toUInt32.toBitVec <<< 16) |||
    ((UInt8.ofNat ((n >>> 24) &&& 0xFF)).toUInt32.toBitVec <<< 24)).getLsbD i =
    (UInt32.ofNat n).toBitVec.getLsbD i
  have ht : ∀ (m k : Nat),
      ((UInt8.ofNat m).toUInt32.toBitVec).getLsbD k =
        if k < 8 then Nat.testBit (m % 256) k else false := by
    intro m k
    have hbv : (UInt8.ofNat m).toUInt32.toNat = m % 256 := by simp [UInt8.toUInt32]
    change Nat.testBit (UInt8.ofNat m).toUInt32.toNat k = _
    rw [hbv]
    by_cases hk8 : k < 8
    · simp [hk8]
    · simp only [hk8, ↓reduceIte]
      have hpow256 : 256 ≤ 2 ^ k := by
        simpa [show (256 : Nat) = 2 ^ 8 from by decide] using
          Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_of_not_lt hk8)
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hpow256)
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, ht]
  have hn' : (UInt32.ofNat n).toBitVec.getLsbD i = Nat.testBit n i := by
    change Nat.testBit (n % 2 ^ 32) i = _; rw [Nat.mod_eq_of_lt hn]
  rw [hn']
  have hbyte : ∀ (s k : Nat), k < 8 →
      Nat.testBit (((n >>> s) &&& 0xFF) % 256) k = Nat.testBit n (s + k) := by
    intro s k hk
    rw [show (0xFF : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and,
      Nat.testBit_shiftRight]
  have hi_cases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hi_cases with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hb0' := hbyte 0 i h
    simp only [Nat.shiftRight_zero, Nat.zero_add] at hb0'
    simp only [hi, h, show i < 16 by omega, show i < 24 by omega, decide_true, ↓reduceIte,
      Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, hb0']
  · have hb0' := hbyte 8 (i - 8) (by omega)
    rw [show 8 + (i - 8) = i by omega] at hb0'
    simp only [hi, show ¬ (i < 8) by omega, show i < 16 by omega, show i < 24 by omega,
      show i - 8 < 8 by omega, decide_true, decide_false, ↓reduceIte, Bool.not_true,
      Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_and, Bool.false_or,
      Bool.or_false, hb0']
  · have hb0' := hbyte 16 (i - 16) (by omega)
    rw [show 16 + (i - 16) = i by omega] at hb0'
    simp only [hi, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show i < 24 by omega,
      show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega, decide_true, decide_false,
      ↓reduceIte, Bool.not_true, Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_and,
      Bool.false_or, Bool.or_false, hb0']
  · have hb0' := hbyte 24 (i - 24) (by omega)
    rw [show 24 + (i - 24) = i by omega] at hb0'
    simp only [hi, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega,
      show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega, show i - 24 < 8 by omega,
      decide_true, decide_false, ↓reduceIte, Bool.not_false, Bool.true_and,
      Bool.false_or, hb0']

private theorem rd32List_u32sLE_loc (ws : List Nat) (hws : ∀ x ∈ ws, x < 2 ^ 32)
    (pfx sfx : List UInt8) (acc : Array UInt32) :
    rd32List (pfx ++ u32sLE ws ++ sfx) ws.length pfx.length acc =
      some (acc ++ ws.toArray.map UInt32.ofNat, pfx.length + 4 * ws.length) := by
  induction ws generalizing pfx acc with
  | nil =>
    simp only [u32sLE, List.flatMap_nil, List.append_nil, List.length_nil, rd32List, Nat.mul_zero,
      Nat.add_zero]
    have hempty : ([] : List Nat).toArray = #[] := rfl
    rw [hempty, Array.map_empty, Array.append_empty]
  | cons x xs ih =>
    have hx : x < 2 ^ 32 := hws x (by simp)
    have hxs : ∀ y ∈ xs, y < 2 ^ 32 := fun y hy => hws y (by simp [hy])
    have heq : pfx ++ u32sLE (x :: xs) ++ sfx = pfx ++ u32LE x ++ (u32sLE xs ++ sfx) := by
      simp only [u32sLE, List.flatMap_cons, List.append_assoc]
    have heq2 : pfx ++ u32LE x ++ (u32sLE xs ++ sfx) =
        (pfx ++ u32LE x) ++ u32sLE xs ++ sfx := by
      simp only [List.append_assoc]
    rw [heq, List.length_cons]
    unfold rd32List
    rw [rd32LE_u32LE_loc x hx pfx (u32sLE xs ++ sfx)]
    dsimp (config := { zeta := false }) only []
    have hlen : (pfx ++ u32LE x).length = pfx.length + 4 := by simp [u32LE_len_loc]
    rw [heq2, ← hlen, ih hxs (pfx ++ u32LE x) (acc.push (UInt32.ofNat x))]
    simp only [Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, by rw [hlen]; omega⟩
    apply Array.toList_inj.mp
    simp [Array.toList_append]

private theorem parseRMapEntriesAux_u32sLE (L0 : Nat) (hL0 : L0 ≤ 0x7FFFFFFE) (post : List UInt8) :
    ∀ (es : List RMapEntry) (pre : List UInt8) (acc : Array RMapEntry),
      (∀ e ∈ es, match e with | .goldBit idx _ => idx < L0 | _ => True) →
      parseRMapEntriesAux (pre ++ u32sLE (es.map encodeRMapEntryWord) ++ post)
        L0 es.length pre.length acc =
        some (acc ++ es.toArray, pre.length + 4 * es.length)
  | [], pre, acc, _ => by
    simp only [List.map_nil, u32sLE, List.flatMap_nil, List.append_nil, List.length_nil,
      parseRMapEntriesAux, Nat.mul_zero, Nat.add_zero]
    have hempty : ([] : List RMapEntry).toArray = #[] := rfl
    rw [hempty, Array.append_empty]
  | e :: es, pre, acc, hbd => by
    have he_bd := hbd e (by simp)
    have hes_bd : ∀ x ∈ es, match x with | .goldBit idx _ => idx < L0 | _ => True :=
      fun x hx => hbd x (by simp [hx])
    have hw32 : encodeRMapEntryWord e < 2 ^ 32 := by
      cases e with
      | free => decide
      | constVal b => cases b <;> decide
      | goldBit idx inv =>
        have hidx_lt : idx < L0 := he_bd
        cases inv <;> dsimp only [encodeRMapEntryWord] <;> omega
    let tailBs := u32sLE (es.map encodeRMapEntryWord)
    have hrew1 : pre ++ u32sLE ((e :: es).map encodeRMapEntryWord) ++ post =
        pre ++ u32LE (encodeRMapEntryWord e) ++ (tailBs ++ post) := by
      dsimp only [tailBs]; simp only [List.map_cons, u32sLE, List.flatMap_cons, List.append_assoc]
    rw [hrew1, List.length_cons]
    unfold parseRMapEntriesAux
    rw [rd32LE_u32LE_loc (encodeRMapEntryWord e) hw32 pre (tailBs ++ post)]
    dsimp (config := { zeta := false }) only []
    let pre1 := pre ++ u32LE (encodeRMapEntryWord e)
    have hlen1 : pre1.length = pre.length + 4 := by dsimp only [pre1]; simp [u32LE_len_loc]
    have hrew2 :
        pre ++ u32LE (encodeRMapEntryWord e) ++ (tailBs ++ post) = pre1 ++ tailBs ++ post := by
      dsimp only [pre1]; simp only [List.append_assoc]
    have harr : acc.push e ++ es.toArray = acc ++ (e :: es).toArray := by
      apply Array.toList_inj.mp; simp [Array.toList_append]
    cases e with
    | free =>
      have hF : (UInt32.ofNat (encodeRMapEntryWord .free) == rmapFree) = true := rfl
      simp only [hF, ↓reduceIte]
      rw [hrew2, ← hlen1, parseRMapEntriesAux_u32sLE L0 hL0 post es pre1 (acc.push .free) hes_bd]
      rw [harr, hlen1]; simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega
    | constVal b =>
      cases b
      · have hneF : (UInt32.ofNat (encodeRMapEntryWord (.constVal false)) == rmapFree) = false :=
          rfl
        have heq0 : (UInt32.ofNat (encodeRMapEntryWord (.constVal false)) == rmapConst0) = true :=
          rfl
        simp only [hneF, heq0, Bool.false_eq_true, ↓reduceIte]
        rw [hrew2, ← hlen1,
          parseRMapEntriesAux_u32sLE L0 hL0 post es pre1 (acc.push (.constVal false)) hes_bd]
        rw [harr, hlen1]; simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega
      · have hneF : (UInt32.ofNat (encodeRMapEntryWord (.constVal true)) == rmapFree) = false :=
          rfl
        have hne0 : (UInt32.ofNat (encodeRMapEntryWord (.constVal true)) == rmapConst0) = false :=
          rfl
        have heq1 : (UInt32.ofNat (encodeRMapEntryWord (.constVal true)) == rmapConst1) = true :=
          rfl
        simp only [hneF, hne0, heq1, Bool.false_eq_true, ↓reduceIte]
        rw [hrew2, ← hlen1,
          parseRMapEntriesAux_u32sLE L0 hL0 post es pre1 (acc.push (.constVal true)) hes_bd]
        rw [harr, hlen1]; simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega
    | goldBit idx inv =>
      have hidx_lt : idx < L0 := he_bd
      cases inv
      · dsimp only [encodeRMapEntryWord] at hw32 hrew2 pre1 ⊢
        have hw_toNat : (UInt32.ofNat (2 * idx)).toNat = 2 * idx := by
          rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hw32]
        have hneF : (UInt32.ofNat (2 * idx) == rmapFree) = false :=
          beq_false_of_ne fun hc => by
            have := congrArg UInt32.toNat hc
            rw [hw_toNat, show rmapFree.toNat = 0xFFFFFFFF from rfl] at this; omega
        have hne0 : (UInt32.ofNat (2 * idx) == rmapConst0) = false :=
          beq_false_of_ne fun hc => by
            have := congrArg UInt32.toNat hc
            rw [hw_toNat, show rmapConst0.toNat = 0xFFFFFFFE from rfl] at this; omega
        have hne1 : (UInt32.ofNat (2 * idx) == rmapConst1) = false :=
          beq_false_of_ne fun hc => by
            have := congrArg UInt32.toNat hc
            rw [hw_toNat, show rmapConst1.toNat = 0xFFFFFFFD from rfl] at this; omega
        simp only [hneF, hne0, hne1, Bool.false_eq_true, ↓reduceIte]
        have hidx_eq : (UInt32.ofNat (2 * idx) >>> 1).toNat = idx := by
          rw [u32_lsr1_toNat, hw_toNat]; omega
        have hinv_eq : ((UInt32.ofNat (2 * idx) &&& 1) != 0) = false := by
          rw [u32_and1_ne0]
          change (UInt32.ofNat (2 * idx)).toBitVec.toNat.testBit 0 = false
          rw [show (UInt32.ofNat (2 * idx)).toBitVec.toNat = 2 * idx from hw_toNat,
            Nat.testBit_zero]
          have hm : (2 * idx) % 2 = 0 := by omega
          simp [hm]
        have hnot_ge : ¬ (L0 ≤ idx) := by omega
        rw [hidx_eq]
        simp only [hnot_ge, ↓reduceIte, hinv_eq]
        rw [hrew2, ← hlen1,
          parseRMapEntriesAux_u32sLE L0 hL0 post es pre1 (acc.push (.goldBit idx false)) hes_bd]
        rw [harr, hlen1]; simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega
      · dsimp only [encodeRMapEntryWord] at hw32 hrew2 pre1 ⊢
        have hw_toNat : (UInt32.ofNat (2 * idx + 1)).toNat = 2 * idx + 1 := by
          rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hw32]
        have hneF : (UInt32.ofNat (2 * idx + 1) == rmapFree) = false :=
          beq_false_of_ne fun hc => by
            have := congrArg UInt32.toNat hc
            rw [hw_toNat, show rmapFree.toNat = 0xFFFFFFFF from rfl] at this; omega
        have hne0 : (UInt32.ofNat (2 * idx + 1) == rmapConst0) = false :=
          beq_false_of_ne fun hc => by
            have := congrArg UInt32.toNat hc
            rw [hw_toNat, show rmapConst0.toNat = 0xFFFFFFFE from rfl] at this; omega
        have hne1 : (UInt32.ofNat (2 * idx + 1) == rmapConst1) = false :=
          beq_false_of_ne fun hc => by
            have := congrArg UInt32.toNat hc
            rw [hw_toNat, show rmapConst1.toNat = 0xFFFFFFFD from rfl] at this; omega
        simp only [hneF, hne0, hne1, Bool.false_eq_true, ↓reduceIte]
        have hidx_eq : (UInt32.ofNat (2 * idx + 1) >>> 1).toNat = idx := by
          rw [u32_lsr1_toNat, hw_toNat]; omega
        have hinv_eq : ((UInt32.ofNat (2 * idx + 1) &&& 1) != 0) = true := by
          rw [u32_and1_ne0]
          change (UInt32.ofNat (2 * idx + 1)).toBitVec.toNat.testBit 0 = true
          rw [show (UInt32.ofNat (2 * idx + 1)).toBitVec.toNat = 2 * idx + 1 from hw_toNat,
            Nat.testBit_zero]
          have hm : (2 * idx + 1) % 2 = 1 := by omega
          simp [hm]
        have hnot_ge : ¬ (L0 ≤ idx) := by omega
        rw [hidx_eq]
        simp only [hnot_ge, ↓reduceIte, hinv_eq]
        rw [hrew2, ← hlen1,
          parseRMapEntriesAux_u32sLE L0 hL0 post es pre1 (acc.push (.goldBit idx true)) hes_bd]
        rw [harr, hlen1]; simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem parseRMapPiConstsAux_u32sLE (I0 : Nat) (hI0 : I0 ≤ 2 ^ 32) :
    ∀ (pcs : List (Nat × Bool)) (pre : List UInt8) (prev : Option Nat) (acc : List (Nat × Bool)),
      (∀ c ∈ pcs, c.1 < I0) →
      (pcs.map Prod.fst).Pairwise (· < ·) →
      (match prev with | none => True | some p => ∀ c ∈ pcs, p < c.1) →
      parseRMapPiConstsAux (pre ++ u32sLE (pcs.flatMap fun (pi, b) => [pi, if b then 1 else 0]))
        I0 pcs.length pre.length prev acc =
        some (acc.reverse ++ pcs, pre.length + 8 * pcs.length)
  | [], pre, prev, acc, _, _, _ => by
    simp only [List.flatMap_nil, u32sLE, List.append_nil, List.length_nil, parseRMapPiConstsAux,
      Nat.mul_zero, Nat.add_zero]
  | (pi, b) :: pcs, pre, prev, acc, hbd, hpw, hprev => by
    rw [List.map_cons, List.pairwise_cons] at hpw
    have hpi_bd : pi < I0 := hbd (pi, b) (by simp)
    have hpi_32 : pi < 2 ^ 32 := by omega
    have hpcs_bd : ∀ c ∈ pcs, c.1 < I0 := fun c hc => hbd c (by simp [hc])
    have hprev' : ∀ c ∈ pcs, pi < c.1 := fun c hc => hpw.1 c.1 (List.mem_map_of_mem hc)
    have hpi_nat : (UInt32.ofNat pi).toNat = pi := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hpi_32]
    have hnot_ge : ¬ (I0 ≤ pi) := by omega
    have hprev_one : ∀ p, prev = some p → p < pi := by
      intro p hp; subst hp; exact hprev (pi, b) (by simp)
    let tailBs := u32sLE (pcs.flatMap fun (p, v) => [p, if v then 1 else 0])
    cases b
    · have hrew1 : pre ++ u32sLE (((pi, false) :: pcs).flatMap fun (p, v) =>
          [p, if v then 1 else 0]) =
          pre ++ u32LE pi ++ (u32LE 0 ++ tailBs) := by
        change pre ++ u32sLE ([pi, 0] ++ pcs.flatMap fun (p, v) => [p, if v then 1 else 0]) =
          pre ++ u32LE pi ++ (u32LE 0 ++ tailBs)
        simp only [tailBs, u32sLE, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.append_assoc]
      rw [hrew1, List.length_cons]
      unfold parseRMapPiConstsAux
      rw [rd32LE_u32LE_loc pi hpi_32 pre (u32LE 0 ++ tailBs)]
      dsimp (config := { zeta := false }) only []
      let pre1 := pre ++ u32LE pi
      have hlen1 : pre1.length = pre.length + 4 := by dsimp only [pre1]; simp [u32LE_len_loc]
      have hrew2 : pre ++ u32LE pi ++ (u32LE 0 ++ tailBs) = pre1 ++ u32LE 0 ++ tailBs := by
        dsimp only [pre1]; simp only [List.append_assoc]
      rw [hrew2, ← hlen1, rd32LE_u32LE_loc 0 (by decide) pre1 tailBs]
      dsimp (config := { zeta := false }) only []
      rw [hpi_nat]
      simp only [hnot_ge, ↓reduceIte]
      have hz01 : ((UInt32.ofNat 0 != 0) && (UInt32.ofNat 0 != 1)) = false := by decide
      have hz1 : (UInt32.ofNat 0 == 1) = false := by decide
      rw [hz01, hz1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      suffices hnext :
          parseRMapPiConstsAux (pre1 ++ u32LE 0 ++ tailBs) I0 pcs.length (pre1.length + 4)
            (some pi) ((pi, false) :: acc) =
          some (acc.reverse ++ (pi, false) :: pcs, pre.length + 8 * (pcs.length + 1)) by
        clear hprev
        rcases hpr : prev with _ | p
        · exact hnext
        · simp only [decide_eq_true (hprev_one p hpr), Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]
          exact hnext
      let pre2 := pre1 ++ u32LE 0
      have hlen2 : pre2.length = pre1.length + 4 := by dsimp only [pre2]; simp [u32LE_len_loc]
      have hrew3 : pre1 ++ u32LE 0 ++ tailBs = pre2 ++ tailBs := rfl
      rw [hrew3, ← hlen2,
        parseRMapPiConstsAux_u32sLE I0 hI0 pcs pre2 (some pi) ((pi, false) :: acc)
          hpcs_bd hpw.2 hprev']
      rw [hlen2, hlen1]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, Option.some.injEq,
        Prod.mk.injEq, true_and]
      omega
    · have hrew1 : pre ++ u32sLE (((pi, true) :: pcs).flatMap fun (p, v) =>
          [p, if v then 1 else 0]) =
          pre ++ u32LE pi ++ (u32LE 1 ++ tailBs) := by
        change pre ++ u32sLE ([pi, 1] ++ pcs.flatMap fun (p, v) => [p, if v then 1 else 0]) =
          pre ++ u32LE pi ++ (u32LE 1 ++ tailBs)
        simp only [tailBs, u32sLE, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.append_assoc]
      rw [hrew1, List.length_cons]
      unfold parseRMapPiConstsAux
      rw [rd32LE_u32LE_loc pi hpi_32 pre (u32LE 1 ++ tailBs)]
      dsimp (config := { zeta := false }) only []
      let pre1 := pre ++ u32LE pi
      have hlen1 : pre1.length = pre.length + 4 := by dsimp only [pre1]; simp [u32LE_len_loc]
      have hrew2 : pre ++ u32LE pi ++ (u32LE 1 ++ tailBs) = pre1 ++ u32LE 1 ++ tailBs := by
        dsimp only [pre1]; simp only [List.append_assoc]
      rw [hrew2, ← hlen1, rd32LE_u32LE_loc 1 (by decide) pre1 tailBs]
      dsimp (config := { zeta := false }) only []
      rw [hpi_nat]
      simp only [hnot_ge, ↓reduceIte]
      have ho01 : ((UInt32.ofNat 1 != 0) && (UInt32.ofNat 1 != 1)) = false := by decide
      have ho1 : (UInt32.ofNat 1 == 1) = true := by decide
      rw [ho01, ho1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      suffices hnext :
          parseRMapPiConstsAux (pre1 ++ u32LE 1 ++ tailBs) I0 pcs.length (pre1.length + 4)
            (some pi) ((pi, true) :: acc) =
          some (acc.reverse ++ (pi, true) :: pcs, pre.length + 8 * (pcs.length + 1)) by
        clear hprev
        rcases hpr : prev with _ | p
        · exact hnext
        · simp only [decide_eq_true (hprev_one p hpr), Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]
          exact hnext
      let pre2 := pre1 ++ u32LE 1
      have hlen2 : pre2.length = pre1.length + 4 := by dsimp only [pre2]; simp [u32LE_len_loc]
      have hrew3 : pre1 ++ u32LE 1 ++ tailBs = pre2 ++ tailBs := rfl
      rw [hrew3, ← hlen2,
        parseRMapPiConstsAux_u32sLE I0 hI0 pcs pre2 (some pi) ((pi, true) :: acc)
          hpcs_bd hpw.2 hprev']
      rw [hlen2, hlen1]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, Option.some.injEq,
        Prod.mk.injEq, true_and]
      omega

private theorem flatMap_pi_len (pcs : List (Nat × Bool)) :
    (pcs.flatMap fun (pi, b) => [pi, if b then 1 else 0]).length = 2 * pcs.length := by
  induction pcs with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨_, _⟩; simp [List.flatMap_cons, ih]; omega

/-- Exact round-trip for `encodeRMapFull` on every well-formed `RMap`. -/
theorem parseRMap_encodeRMapFull {rm : RMap} {I0 L0 L1 : Nat}
    (hwf : rm.Wf I0 L0 L1) (hI0 : I0 ≤ 2 ^ 32) (hL0 : L0 ≤ 0x7FFFFFFE)
    (hL1 : L1 < 2 ^ 32) (hNP : rm.piConsts.length < 2 ^ 32) :
    parseRMap (encodeRMapFull rm) I0 L0 L1 = some rm := by
  let hdrW := [rmapMagic.toNat, rmapVersion.toNat, rm.entries.size, rm.piConsts.length]
  let entBs := u32sLE (rm.entries.toList.map encodeRMapEntryWord)
  let piBs := u32sLE (rm.piConsts.flatMap fun (pi, b) => [pi, if b then 1 else 0])
  have hbs_len : (encodeRMapFull rm).length = 16 + 4 * L1 + 8 * rm.piConsts.length := by
    dsimp only [encodeRMapFull]
    simp only [List.length_append, u32sLE_len_loc, List.length_map, Array.length_toList,
      hwf.entries_sz, flatMap_pi_len, List.length_cons, List.length_nil]
    omega
  unfold parseRMap
  have hne : (encodeRMapFull rm).isEmpty = false := by
    cases h : encodeRMapFull rm with
    | nil => rw [h] at hbs_len; simp at hbs_len; omega
    | cons _ _ => rfl
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hhdr_32 : ∀ w ∈ hdrW, w < 2 ^ 32 := by
    intro w hw; simp only [hdrW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact rmapMagic.toNat_lt
    · exact rmapVersion.toNat_lt
    · rw [hwf.entries_sz]; exact hL1
    · exact hNP
  have hhdr_len : hdrW.length = 4 := rfl
  have hrd := rd32List_u32sLE_loc hdrW hhdr_32 [] (entBs ++ piBs) #[]
  simp only [List.length_nil, List.nil_append, Array.empty_append, hhdr_len] at hrd
  have hrew0 : encodeRMapFull rm = u32sLE hdrW ++ (entBs ++ piBs) := by
    dsimp only [encodeRMapFull, hdrW, entBs, piBs]; simp only [List.append_assoc]
  rw [hrew0, hrd]
  dsimp (config := { zeta := false }) only []
  have harr_eq : hdrW.toArray.map UInt32.ofNat =
      #[rmapMagic, rmapVersion, UInt32.ofNat rm.entries.size, UInt32.ofNat rm.piConsts.length] := by
    apply Array.toList_inj.mp
    simp [hdrW]
  rw [harr_eq]
  have hg0 : (#[rmapMagic, rmapVersion, UInt32.ofNat rm.entries.size,
      UInt32.ofNat rm.piConsts.length] : Array UInt32).getD 0 0 = rmapMagic := rfl
  have hg1 : (#[rmapMagic, rmapVersion, UInt32.ofNat rm.entries.size,
      UInt32.ofNat rm.piConsts.length] : Array UInt32).getD 1 0 = rmapVersion := rfl
  have hg2 : ((#[rmapMagic, rmapVersion, UInt32.ofNat rm.entries.size,
      UInt32.ofNat rm.piConsts.length] : Array UInt32).getD 2 0).toNat = L1 := by
    change (UInt32.ofNat rm.entries.size).toNat = L1
    rw [hwf.entries_sz, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hL1]
  have hg3 : ((#[rmapMagic, rmapVersion, UInt32.ofNat rm.entries.size,
      UInt32.ofNat rm.piConsts.length] : Array UInt32).getD 3 0).toNat = rm.piConsts.length := by
    change (UInt32.ofNat rm.piConsts.length).toNat = rm.piConsts.length
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hNP]
  simp only [hg0, hg1, hg2, hg3, ← hrew0, hbs_len, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  let hdrBs := u32sLE hdrW
  have hhdrBs_len : hdrBs.length = 16 := rfl
  have hent_len : rm.entries.toList.length = L1 := by simp [hwf.entries_sz]
  have hent_bd : ∀ e ∈ rm.entries.toList,
      match e with | .goldBit idx _ => idx < L0 | _ => True := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp he)
    exact hwf.entries_bd i hi
  have hrew1 : encodeRMapFull rm = hdrBs ++ entBs ++ piBs := rfl
  rw [show (0 + 4 * 4 : Nat) = hdrBs.length from rfl, hrew1, ← hent_len,
    parseRMapEntriesAux_u32sLE L0 hL0 piBs rm.entries.toList hdrBs #[] hent_bd]
  dsimp (config := { zeta := false }) only []
  let pre2 := hdrBs ++ entBs
  have hlen2 : pre2.length = hdrBs.length + 4 * rm.entries.toList.length := by
    simp only [pre2, entBs, List.length_append, u32sLE_len_loc, List.length_map]
  have hrew2 : hdrBs ++ entBs ++ piBs = pre2 ++ piBs := rfl
  rw [hrew2, ← hlen2,
    parseRMapPiConstsAux_u32sLE I0 hI0 rm.piConsts pre2 none [] hwf.pi_bd hwf.pi_sorted trivial]
  dsimp (config := { zeta := false }) only []
  have htot : pre2.length + 8 * rm.piConsts.length =
      16 + 4 * rm.entries.toList.length + 8 * rm.piConsts.length := by
    rw [hlen2, hhdrBs_len]
  rw [htot]
  simp only [Array.empty_append, Array.toArray_toList, List.reverse_nil, List.nil_append,
    beq_self_eq_true, ↓reduceIte]

end
end LeanQbe.T.Examples.Cec.Seq
