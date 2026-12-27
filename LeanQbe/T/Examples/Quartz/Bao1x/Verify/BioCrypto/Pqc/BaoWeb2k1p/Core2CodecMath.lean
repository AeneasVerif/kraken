/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2MathBridge

/-!
# Bitstream Codec & `CBD_2` Word-Stream Math Bridge (`Core2CodecMath`)

Zero-Kraken-TCB bit-level equivalence theorems connecting 32-bit little-endian BIO FIFO
word streams (`u32ListToBytesLE`) directly to FIPS 203 `BoringSsl.Ref.MlKem768`:
- `bytesToBits_u32ListToBytesLE_getD`: bit `b` of `bytesToBits (u32ListToBytesLE ws)` =
  bit `b % 32` of word `ws[b / 32]`.
- `cbd2_words32_coeff_exact`: 32-word SWAR `CBD_2` nibble extraction = `samplePolyCBD2`.
- `u32ListToBytesLE_eq_byteEncode`: `8 * d`-word bit-packer output = `byteEncode d f`.
- `rawDecodeCoeff_eq_of_bits`, `rawDecodeCoeff_eq_byteDecode`, `rawDecodeCoeff_12_checked`:
  `8 * d`-word bit-unpacker output = `byteDecode d` / `byteDecode12Checked`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. 32-bit LE Word Streams ↔ Byte / Bit Streams -/

/-- Little-endian byte expansion of a 32-bit word list (`4 * ws.length` bytes). -/
def u32ListToBytesLE (ws : List (BitVec 32)) : List UInt8 :=
  (ws.map fun w =>
    [ UInt8.ofNat (w.extractLsb' 0 8).toNat, UInt8.ofNat (w.extractLsb' 8 8).toNat
    , UInt8.ofNat (w.extractLsb' 16 8).toNat, UInt8.ofNat (w.extractLsb' 24 8).toNat ]).flatten

theorem u32ListToBytesLE_length (ws : List (BitVec 32)) :
    (u32ListToBytesLE ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih =>
    simp only [u32ListToBytesLE, List.map_cons, List.flatten_cons, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢
    omega

theorem bytesToBits_length (bs : List UInt8) : (bytesToBits bs).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [bytesToBits, List.map_cons, List.flatten_cons, List.length_append,
      List.length_map, List.length_range, List.length_cons] at ih ⊢
    omega

/-- Bit `b` (`b < 32 * ws.length`) of `bytesToBits (u32ListToBytesLE ws)` equals
bit `b % 32` of word `ws[b / 32]`. -/
theorem bytesToBits_u32ListToBytesLE_getD (ws : List (BitVec 32)) {b : Nat}
    (hb : b < 32 * ws.length) :
    (bytesToBits (u32ListToBytesLE ws)).getD b 0 =
      ((ws.getD (b / 32) 0#32).getLsbD (b % 32)).toNat := by
  have hbyte : ∀ (u : UInt8) (j : Nat), j < 8 →
      ((List.range 8).map fun k => (u.toNat / 2 ^ k) % 2).getD j 0 = (u.toNat / 2 ^ j) % 2 := by
    intro u j hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_range hj]
  have hword : ∀ (w : BitVec 32) (r : Nat), r < 32 →
      (bytesToBits [ UInt8.ofNat (w.extractLsb' 0 8).toNat, UInt8.ofNat (w.extractLsb' 8 8).toNat
                   , UInt8.ofNat (w.extractLsb' 16 8).toNat,
                     UInt8.ofNat (w.extractLsb' 24 8).toNat ]).getD r 0 =
        (w.getLsbD r).toNat := by
    intro w r hr
    have hbit : ∀ (lane off : Nat), lane < 4 → off < 8 →
        ((UInt8.ofNat (w.extractLsb' (8 * lane) 8).toNat).toNat / 2 ^ off) % 2 =
          (w.getLsbD (8 * lane + off)).toNat := by
      intro lane off hlane hoff
      have hlt256 : (w.extractLsb' (8 * lane) 8).toNat < 256 := (w.extractLsb' (8 * lane) 8).isLt
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt256, BitVec.extractLsb', BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow, show 2 ^ 8 = 256 by decide]
      have hmod2 : ((w.toNat / 2 ^ (8 * lane) % 256) / 2 ^ off) % 2 =
          (w.toNat / 2 ^ (8 * lane + off)) % 2 := by
        rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
        have hd : 256 = 2 ^ off * 2 ^ (8 - off) := by
          rw [← Nat.pow_add, show off + (8 - off) = 8 by omega]
        rw [hd, Nat.mod_mul_right_div_self,
          show 2 ^ (8 - off) = 2 ^ (7 - off) * 2 by rw [← Nat.pow_succ]; congr 1; omega,
          Nat.mod_mul_left_mod]
      rw [hmod2, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      cases h : (w.toNat / 2 ^ (8 * lane + off)) % 2 with
      | zero => simp
      | succ k =>
        have hk : k = 0 := by
          have := Nat.mod_lt (w.toNat / 2 ^ (8 * lane + off)) (by decide : 0 < 2); omega
        subst hk; simp
    unfold bytesToBits
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    have hsplit : ∀ (a b c d : List Nat), a.length = 8 → b.length = 8 → c.length = 8 →
        (a ++ (b ++ (c ++ d))).getD r 0 =
          if r < 8 then a.getD r 0 else if r < 16 then b.getD (r - 8) 0
          else if r < 24 then c.getD (r - 16) 0 else d.getD (r - 24) 0 := by
      intro a b c d ha hb hc
      simp only [List.getD_eq_getElem?_getD]
      by_cases h1 : r < 8
      · simp only [h1, ↓reduceIte, List.getElem?_append_left (by omega : r < a.length)]
      · rw [List.getElem?_append_right (by omega : a.length ≤ r), ha]
        by_cases h2 : r < 16
        · simp only [h1, h2, ↓reduceIte, List.getElem?_append_left (by omega : r - 8 < b.length)]
        · rw [List.getElem?_append_right (by omega : b.length ≤ r - 8), hb,
            show r - 8 - 8 = r - 16 by omega]
          by_cases h3 : r < 24
          · simp only [h1, h2, h3, ↓reduceIte,
              List.getElem?_append_left (by omega : r - 16 < c.length)]
          · rw [List.getElem?_append_right (by omega : c.length ≤ r - 16), hc,
              show r - 16 - 8 = r - 24 by omega]
            simp only [h1, h2, h3, ↓reduceIte]
    rw [hsplit _ _ _ _ (by simp) (by simp) (by simp)]
    by_cases h1 : r < 8
    · simp only [h1, ↓reduceIte, hbyte _ r h1]; simpa using hbit 0 r (by decide) h1
    · by_cases h2 : r < 16
      · simp only [h1, h2, ↓reduceIte, hbyte _ (r - 8) (by omega)]
        simpa [show 8 * 1 + (r - 8) = r by omega] using hbit 1 (r - 8) (by decide) (by omega)
      · by_cases h3 : r < 24
        · simp only [h1, h2, h3, ↓reduceIte, hbyte _ (r - 16) (by omega)]
          simpa [show 8 * 2 + (r - 16) = r by omega] using hbit 2 (r - 16) (by decide) (by omega)
        · simp only [h1, h2, h3, ↓reduceIte, hbyte _ (r - 24) (by omega)]
          simpa [show 8 * 3 + (r - 24) = r by omega] using hbit 3 (r - 24) (by decide) (by omega)
  induction ws generalizing b with
  | nil => simp at hb
  | cons w rest ih =>
    have hflat : bytesToBits (u32ListToBytesLE (w :: rest)) =
        bytesToBits [ UInt8.ofNat (w.extractLsb' 0 8).toNat, UInt8.ofNat (w.extractLsb' 8 8).toNat
                    , UInt8.ofNat (w.extractLsb' 16 8).toNat,
                      UInt8.ofNat (w.extractLsb' 24 8).toNat ] ++
        bytesToBits (u32ListToBytesLE rest) := by
      simp [u32ListToBytesLE, bytesToBits]
    have hlen32 : (bytesToBits
        [ UInt8.ofNat (w.extractLsb' 0 8).toNat, UInt8.ofNat (w.extractLsb' 8 8).toNat
        , UInt8.ofNat (w.extractLsb' 16 8).toNat,
          UInt8.ofNat (w.extractLsb' 24 8).toNat ]).length = 32 := by
      simp [bytesToBits]
    rw [hflat]
    by_cases hlt : b < 32
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD, hword w b hlt, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen32,
        ← List.getD_eq_getElem?_getD, ih (by simp at hb; omega),
        show b / 32 = (b - 32) / 32 + 1 by omega, show b % 32 = (b - 32) % 32 by omega]
      rfl

/-! ## 2. 32-Word `CBD_2` Stream → `samplePolyCBD2` -/

/-- Exact 32-word `CBD_2` nibble extraction: for `ws.length = 32` (`128 B`), extracting
nibble `j < 8` of `cbd2SwarWord ws[i]` and adding `q - 2` matches `samplePolyCBD2` mod `q`. -/
theorem cbd2_words32_coeff_exact (ws : List (BitVec 32)) (hlen : ws.length = 32)
    (idx : Nat) (hidx : idx < mlkemN) :
    let w := ws.getD (idx / 8) 0#32
    let nib := ((cbd2SwarWord w >>> (4 * (idx % 8))) &&& 0xF#32).toNat
    nib ≤ 4 ∧
    (mlkemQ - 2 + nib) % mlkemQ = (samplePolyCBD2 (u32ListToBytesLE ws)).getD idx 0 := by
  dsimp only
  have h1 := cbd2SwarWord_nibble_exact (ws.getD (idx / 8) 0#32) (idx % 8) (Nat.mod_lt _ (by decide))
  have h2 := cbd2SwarNibble_exact
    (BitVec.ofNat 4 (((ws.getD (idx / 8) 0#32).toNat / 2 ^ (4 * (idx % 8))) % 16))
  rw [← h1] at h2
  refine ⟨by dsimp only [mlkemQ] at h2; omega, ?_⟩
  rw [h2.2.2]
  have htake : (u32ListToBytesLE ws).take 128 = u32ListToBytesLE ws := by
    rw [List.take_of_length_le (by rw [u32ListToBytesLE_length, hlen]; omega)]
  have hrhs : (samplePolyCBD2 (u32ListToBytesLE ws)).getD idx 0 =
      ((bytesToBits (u32ListToBytesLE ws)).getD (4 * idx) 0 +
        (bytesToBits (u32ListToBytesLE ws)).getD (4 * idx + 1) 0 + mlkemQ -
        ((bytesToBits (u32ListToBytesLE ws)).getD (4 * idx + 2) 0 +
          (bytesToBits (u32ListToBytesLE ws)).getD (4 * idx + 3) 0)) % mlkemQ := by
    unfold samplePolyCBD2
    rw [htake, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
    rfl
  rw [hrhs]
  have hbit : ∀ k < 4,
      (bytesToBits (u32ListToBytesLE ws)).getD (4 * idx + k) 0 =
        ((BitVec.ofNat 4 (((ws.getD (idx / 8) 0#32).toNat / 2 ^ (4 *
          (idx % 8))) % 16)).toNat / 2 ^ k) % 2 := by
    intro k hk
    rw [bytesToBits_u32ListToBytesLE_getD ws (by rw [hlen]; dsimp only [mlkemN] at hidx; omega),
      show (4 * idx + k) / 32 = idx / 8 by omega,
      show (4 * idx + k) % 32 = 4 * (idx % 8) + k by omega,
      BitVec.toNat_ofNat, Nat.mod_mod, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : ((ws.getD (idx / 8) 0#32).toNat / 2 ^ (4 * (idx % 8)) % 16 / 2 ^ k) % 2 =
        ((ws.getD (idx / 8) 0#32).toNat / 2 ^ (4 * (idx % 8) + k)) % 2 := by
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
      have hd : 16 = 2 ^ k * 2 ^ (4 - k) := by
        rw [← Nat.pow_add, show k + (4 - k) = 4 by omega]
      rw [hd, Nat.mod_mul_right_div_self,
        show 2 ^ (4 - k) = 2 ^ (3 - k) * 2 by rw [← Nat.pow_succ]; congr 1; omega,
        Nat.mod_mul_left_mod]
    rw [hdiv]
    cases h : ((ws.getD (idx / 8) 0#32).toNat / 2 ^ (4 * (idx % 8) + k)) % 2 with
    | zero => simp
    | succ r =>
      have hr : r = 0 := by
        have := Nat.mod_lt ((ws.getD (idx / 8) 0#32).toNat / 2 ^ (4 * (idx % 8) +
          k)) (by decide : 0 < 2)
        omega
      subst hr; simp
  unfold cbd2RefNibble
  dsimp only
  have hb0 := hbit 0 (by decide); rw [Nat.add_zero] at hb0
  rw [hb0, hbit 1 (by decide), hbit 2 (by decide), hbit 3 (by decide)]
  simp only [Nat.pow_zero, Nat.div_one, show 2 ^ 1 = 2 from rfl, show 2 ^ 2 = 4 from rfl,
    show 2 ^ 3 = 8 from rfl]

/-! ## 3. 32-Bit FIFO Bitstream `ByteEncode_d` & `ByteDecode_d` (`d ∈ {1, 4, 10, 12}`) -/

/-- Bit `b` (`b < 256 * d`) of the FIPS 203 `ByteEncode_d` bitstream of polynomial `f`. -/
noncomputable def polyBitAt (d : Nat) (f : Poly) (b : Nat) : Bool :=
  decide ((f.getD (b / d) 0 / 2 ^ (b % d)) % 2 = 1)

private theorem flatten_const_length {α β : Type} (xs : List α) (g : α → List β) (d : Nat)
    (hlen : ∀ x, (g x).length = d) : (xs.map g).flatten.length = xs.length * d := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, hlen x, ih, List.length_cons,
      Nat.succ_mul]
    omega

private theorem range_flatten_getD (n d b : Nat) (f : Nat → Nat → Nat)
    (hd : 0 < d) (hb : b < n * d) :
    (((List.range n).map fun i => (List.range d).map fun j => f i j).flatten).getD b 0 =
      f (b / d) (b % d) := by
  induction n generalizing b with
  | zero => simp at hb
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton]
    have hlm : (((List.range m).map fun i => (List.range d).map fun j => f i j).flatten).length =
        m * d := by
      rw [flatten_const_length _ _ d (fun _ => by simp), List.length_range]
    by_cases hlt : b < m * d
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact ih b hlt
    · have hrem : b - m * d < d := by rw [Nat.succ_mul] at hb; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlm,
        List.getElem?_map, List.getElem?_range hrem]
      dsimp only [Option.map_some, Option.getD_some]
      have hdm : b = d * m + (b - m * d) := by rw [Nat.mul_comm]; omega
      have hq : b / d = m := by
        conv => lhs; rw [hdm]
        rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hrem, Nat.add_zero]
      have hr : b % d = b - m * d := by
        conv => lhs; rw [hdm]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      rw [hq, hr]

private theorem foldl_bits_spec (m : Nat) (g : Nat → Bool) :
    ((List.range m).foldl (fun acc t => acc + (g t).toNat * 2 ^ t) 0) < 2 ^ m ∧
    ∀ t < m, (((List.range m).foldl (fun acc t => acc + (g t).toNat * 2 ^ t) 0) / 2 ^ t) % 2 =
      (g t).toNat := by
  induction m with
  | zero => exact ⟨by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ r ih =>
    obtain ⟨hlt, hget⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range r).foldl (fun acc t => acc + (g t).toNat * 2 ^ t) 0 = acc at hlt hget ⊢
    have hle1 : (g r).toNat ≤ 1 := by cases g r <;> decide
    have hmulLe : (g r).toNat * 2 ^ r ≤ 2 ^ r := by cases g r <;> simp
    refine ⟨by rw [Nat.pow_succ]; omega, fun t ht => ?_⟩
    by_cases htr : t < r
    · have hpow : 2 ^ r = 2 ^ t * 2 ^ (r - t) := by
        rw [← Nat.pow_add, show t + (r - t) = r by omega]
      have hmul : (g r).toNat * 2 ^ r = 2 ^ t * ((g r).toNat * 2 ^ (r - t)) := by
        rw [hpow]; ac_rfl
      have hdiv : (acc + (g r).toNat * 2 ^ r) / 2 ^ t =
          acc / 2 ^ t + (g r).toNat * 2 ^ (r - t) := by
        rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos t)]
      have heven : ((g r).toNat * 2 ^ (r - t)) % 2 = 0 := by
        have h2 : 2 ^ (r - t) = 2 ^ (r - t - 1) * 2 := by
          rw [← Nat.pow_succ]; congr 1; omega
        rw [h2, show (g r).toNat * (2 ^ (r - t - 1) * 2) =
          2 * ((g r).toNat * 2 ^ (r - t - 1)) by ac_rfl, Nat.mul_mod_right]
      rw [hdiv, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod, hget t htr]
    · have hteq : t = r := by omega
      subst hteq
      rw [Nat.mul_comm (g t).toNat, Nat.add_mul_div_left _ _ (Nat.two_pow_pos t),
        Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]

/-- If `ws` has length `8 * d` (`0 < d`) and bit `r` of word `w` equals
`polyBitAt d f (32 * w + r)` for all `w < 8 * d`, `r < 32`, then
`u32ListToBytesLE ws = byteEncode d f`. -/
theorem u32ListToBytesLE_eq_byteEncode {d : Nat} {f : Poly} {ws : List (BitVec 32)}
    (hd : 0 < d) (hlen : ws.length = 8 * d)
    (hbits : ∀ w < 8 * d, ∀ r < 32,
      (ws.getD w 0#32).getLsbD r = polyBitAt d f (32 * w + r)) :
    u32ListToBytesLE ws = byteEncode d f := by
  have hbitLen : (((List.range mlkemN).map fun i =>
      (List.range d).map fun j => (f.getD i 0 / 2 ^ j) % 2).flatten).length = 256 * d := by
    rw [flatten_const_length _ _ d (fun _ => by simp), List.length_range]; rfl
  have hbitAt : ∀ b < 256 * d,
      (((List.range mlkemN).map fun i =>
        (List.range d).map fun j => (f.getD i 0 / 2 ^ j) % 2).flatten).getD b 0 =
        (polyBitAt d f b).toNat := by
    intro b hb
    rw [show mlkemN = 256 from rfl,
      range_flatten_getD 256 d b (fun i j => (f.getD i 0 / 2 ^ j) % 2) hd hb]
    unfold polyBitAt
    cases h : (f.getD (b / d) 0 / 2 ^ (b % d)) % 2 with
    | zero => simp
    | succ r =>
      have hr : r = 0 := by
        have := Nat.mod_lt (f.getD (b / d) 0 / 2 ^ (b % d)) (by decide : 0 < 2); omega
      subst hr; simp
  have hlenR : (byteEncode d f).length = 32 * d := by
    unfold byteEncode bitsToBytes
    rw [List.length_map, List.length_range, hbitLen]; omega
  apply List.ext_getElem (by rw [u32ListToBytesLE_length, hlen, hlenR]; omega)
  intro i hi _
  rw [u32ListToBytesLE_length, hlen] at hi
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h8 : j < 8 := hj
  have hLHS : ((u32ListToBytesLE ws)[i]'(by rw [u32ListToBytesLE_length, hlen]
                                            exact hi)).toBitVec.getLsbD j =
      (ws.getD (i / 4) 0#32).getLsbD (8 * (i % 4) + j) := by
    have hbb := bytesToBits_u32ListToBytesLE_getD ws (b := 8 * i + j) (by rw [hlen]; omega)
    rw [show (8 * i + j) / 32 = i / 4 by omega,
        show (8 * i + j) % 32 = 8 * (i % 4) + j by omega] at hbb
    have hget : (bytesToBits (u32ListToBytesLE ws)).getD (8 * i + j) 0 =
        (((u32ListToBytesLE ws)[i]'(by rw [u32ListToBytesLE_length, hlen]
                                       exact hi)).toNat / 2 ^ j) % 2 := by
      have hgo : ∀ (bs : List UInt8) (k : Nat) (hk : k < bs.length),
          (bytesToBits bs).getD (8 * k + j) 0 = ((bs[k]'hk).toNat / 2 ^ j) % 2 := by
        intro bs; induction bs with
        | nil => intro _ hk; simp at hk
        | cons u rest ih =>
          intro k hk; unfold bytesToBits; simp only [List.map_cons, List.flatten_cons]
          cases k with
          | zero =>
            rw [Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by simp; omega), List.getElem?_map,
              List.getElem?_range h8]; rfl
          | succ k' =>
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
            simp only [List.length_map, List.length_range,
              show 8 * (k' + 1) + j - 8 = 8 * k' + j by omega]
            exact ih k' (by simp at hk; omega)
      exact hgo (u32ListToBytesLE ws) i (by rw [u32ListToBytesLE_length, hlen]; exact hi)
    rw [hget] at hbb
    rw [UInt8.toBitVec, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    cases hb : (ws.getD (i / 4) 0#32).getLsbD (8 * (i % 4) + j) <;> simp_all
  have hRHS : ((byteEncode d f)[i]'(by rw [hlenR]; omega)).toBitVec.getLsbD j =
      polyBitAt d f (8 * i + j) := by
    unfold byteEncode bitsToBytes
    simp only [List.getElem_map, List.getElem_range]
    have hcongr : (List.range 8).foldl
        (fun acc t => acc +
          ((((List.range mlkemN).map fun i =>
            (List.range d).map fun j => (f.getD i 0 / 2 ^ j) % 2).flatten).getD (8 * i + t) 0 % 2) *
          2 ^ t) 0 =
        (List.range 8).foldl (fun acc t => acc + (polyBitAt d f (8 * i + t)).toNat * 2 ^ t) 0 := by
      have hgo : ∀ m ≤ 8,
          (List.range m).foldl
            (fun acc t => acc +
              ((((List.range mlkemN).map fun i =>
                (List.range d).map fun j => (f.getD i 0 / 2 ^ j) % 2).flatten).getD (8 * i +
                  t) 0 % 2) *
              2 ^ t) 0 =
          (List.range m).foldl (fun acc t => acc + (polyBitAt d f (8 * i + t)).toNat * 2 ^ t) 0 :=
            by
        intro m hm; induction m with
        | zero => rfl
        | succ r ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
            hbitAt (8 * i + r) (by omega),
            show (polyBitAt d f (8 * i + r)).toNat % 2 = (polyBitAt d f (8 * i + r)).toNat by
              cases polyBitAt d f (8 * i + r) <;> decide]
      exact hgo 8 (Nat.le_refl 8)
    rw [hcongr]
    obtain ⟨hlt, hget⟩ := foldl_bits_spec 8 (fun t => polyBitAt d f (8 * i + t))
    have htv : ∀ (u : UInt8), u.toBitVec.getLsbD j = decide ((u.toNat / 2 ^ j) % 2 = 1) :=
      fun u => by rw [UInt8.toBitVec, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]; rfl
    rw [htv, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show _ < 256 from hlt), hget j h8]
    cases polyBitAt d f (8 * i + j) <;> rfl
  rw [hLHS, hRHS, hbits (i / 4) (by omega) (8 * (i % 4) + j) (by omega),
    show 32 * (i / 4) + (8 * (i % 4) + j) = 8 * i + j by omega]

/-- Raw `d`-bit coefficient extracted at index `i < 256` from a `8 * d`-word FIFO stream `ws`. -/
noncomputable def rawDecodeCoeff (d : Nat) (ws : List (BitVec 32)) (i : Nat) : Nat :=
  (List.range d).foldl
    (fun acc j => acc + (bytesToBits (u32ListToBytesLE ws)).getD (d * i + j) 0 * 2 ^ j) 0

theorem rawDecodeCoeff_lt (d : Nat) (ws : List (BitVec 32)) (i : Nat) :
    rawDecodeCoeff d ws i < 2 ^ d := by
  unfold rawDecodeCoeff
  have hgo : ∀ m : Nat,
      (List.range m).foldl
        (fun acc j => acc + (bytesToBits (u32ListToBytesLE ws)).getD (d * i + j) 0 * 2 ^ j) 0 <
        2 ^ m := by
    intro m; induction m with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hbitLe : (bytesToBits (u32ListToBytesLE ws)).getD (d * i + r) 0 ≤ 1 := by
        by_cases hb : d * i + r < 32 * ws.length
        · rw [bytesToBits_u32ListToBytesLE_getD ws hb]; cases BitVec.getLsbD .. <;> decide
        · have hlen : (bytesToBits (u32ListToBytesLE ws)).length = 32 * ws.length := by
            rw [bytesToBits_length, u32ListToBytesLE_length]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; decide
      rw [Nat.pow_succ]
      have hmul : (bytesToBits (u32ListToBytesLE ws)).getD (d * i + r) 0 * 2 ^ r ≤ 2 ^ r := by
        cases h0 : (bytesToBits (u32ListToBytesLE ws)).getD (d * i + r) 0 with
        | zero => simp
        | succ k => rw [show k = 0 by omega]; simp
      omega
  exact hgo d

/-- Bit-level characterization of `rawDecodeCoeff`: for `ws.length = 8 * d` (`d ≤ 12`),
if bits `j < d` of `v` match bit `(d * i + j) % 32` of `ws[(d * i + j) / 32]` and bits `≥ d`
are `false`, then `v.toNat = rawDecodeCoeff d ws i`. -/
theorem rawDecodeCoeff_eq_of_bits {d : Nat} {ws : List (BitVec 32)} {i : Nat} {v : BitVec 32}
    (hlen : ws.length = 8 * d) (hi : i < mlkemN)
    (hlo : ∀ j < d, v.getLsbD j = (ws.getD ((d * i + j) / 32) 0#32).getLsbD ((d * i + j) % 32))
    (hhi : ∀ j, d ≤ j → j < 32 → v.getLsbD j = false) :
    v.toNat = rawDecodeCoeff d ws i := by
  have hbits : ∀ m ≤ d,
      (List.range m).foldl
        (fun acc j => acc + (bytesToBits (u32ListToBytesLE ws)).getD (d * i + j) 0 * 2 ^ j) 0 =
        v.toNat % 2 ^ m := by
    intro m hm; induction m with
    | zero => simp [Nat.mod_one]
    | succ r ih =>
      have hlt32 : d * i + r < 32 * ws.length := by
        have h1 : d * i + r < d * (i + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        have h2 : d * (i + 1) ≤ d * 256 := Nat.mul_le_mul_left d
          (by dsimp only [mlkemN] at hi; omega)
        rw [hlen]; omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
        bytesToBits_u32ListToBytesLE_getD ws hlt32, ← hlo r (by omega),
        BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, Nat.mod_mul]
      have hdiv : (v.toNat / 2 ^ r) % 2 = (decide ((v.toNat / 2 ^ r) % 2 = 1)).toNat := by
        cases h : (v.toNat / 2 ^ r) % 2 with
        | zero => rfl
        | succ k =>
          rw [show k = 0 by have := Nat.mod_lt (v.toNat / 2 ^ r) (by decide : 0 < 2); omega]; rfl
      rw [← hdiv, Nat.mul_comm (2 ^ r) _, Nat.add_comm]
  have hlt : v.toNat < 2 ^ d := by
    have h0 : v.toNat / 2 ^ d = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.zero_testBit, Nat.testBit_div_two_pow, Nat.add_comm k d]
      by_cases h32 : d + k < 32
      · simpa [BitVec.getLsbD] using hhi (d + k) (by omega) h32
      · exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hdm := Nat.div_add_mod v.toNat (2 ^ d)
    rw [h0, Nat.mul_zero, Nat.zero_add] at hdm
    rw [← hdm]; exact Nat.mod_lt _ (Nat.two_pow_pos d)
  rw [rawDecodeCoeff, hbits d (Nat.le_refl d), Nat.mod_eq_of_lt hlt]

theorem rawDecodeCoeff_eq_byteDecode {d : Nat} {ws : List (BitVec 32)}
    (hd : d ∈ [1, 4, 10]) (hlen : ws.length = 8 * d) :
    (List.range mlkemN).map (rawDecodeCoeff d ws) = byteDecode d (u32ListToBytesLE ws) := by
  have hd12 : (d == 12) = false := by
    rcases List.mem_cons.mp hd with rfl | hd; · rfl
    rcases List.mem_cons.mp hd with rfl | hd; · rfl
    rcases List.mem_cons.mp hd with rfl | hd; · rfl
    cases hd
  unfold byteDecode
  rw [List.take_of_length_le (by rw [u32ListToBytesLE_length, hlen]; omega), hd12]
  dsimp only [Bool.false_eq_true, ↓reduceIte]
  refine List.map_congr_left fun i _ => (Nat.mod_eq_of_lt (rawDecodeCoeff_lt d ws i)).symm

theorem rawDecodeCoeff_12_checked {ws : List (BitVec 32)} (hlen : ws.length = 96) :
    let raw := (List.range mlkemN).map (rawDecodeCoeff 12 ws)
    (raw.all (· < mlkemQ) = true → byteDecode12Checked (u32ListToBytesLE ws) = some raw) ∧
    (raw.all (· < mlkemQ) = false → byteDecode12Checked (u32ListToBytesLE ws) = none) := by
  have h384 : (u32ListToBytesLE ws).length = 384 := by rw [u32ListToBytesLE_length, hlen]
  dsimp only
  constructor <;> intro h <;> (unfold byteDecode12Checked; simp only [h384, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]; change (if (((List.range mlkemN).map
      (rawDecodeCoeff 12 ws)).all
    (fun x => decide (x < mlkemQ))) then _ else _) = _; rw [h]; rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
