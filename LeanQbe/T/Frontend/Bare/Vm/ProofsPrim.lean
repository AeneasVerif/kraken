/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Vm.Program
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `Bare.Vm.ProofsPrim`: FrameCalc WP Proofs for Wire Primitives (`<= std3`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) all 10 low-level
wire primitive functions of `barevm_module` directly against `Bare.Varint` and `Bare.Utf8`:
* `bare_zigzag_enc_wp`, `bare_zigzag_dec_wp`
* `bare_rd_u16_wp`, `bare_rd_u32_wp`, `bare_rd_u64_wp`
* `bare_read_uint_wp`, `bare_write_uint_wp`
* `bare_utf8_valid_wp`
* `bare_copy_bytes_wp`, `bare_write_fixed_le_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Frontend.Bare.Vm

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.Bare
open scoped LeanQbe.T.FC

public section

/-! ## 1. Reusable Byte-Array, `toBA`, & `array64` Bridge Lemmas (`<= std3`) -/

theorem toBA_size (bs : List UInt8) : (toBA bs).size = bs.length := rfl

theorem toBA_data_toList (bs : List UInt8) : (toBA bs).data.toList = bs := rfl

theorem toBA_getElem (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    (toBA bs)[i]'hi = bs[i]'hi := rfl

theorem toBA_extract_toList (bs : List UInt8) (lo hi : Nat) (hle : lo ≤ hi) (hhi : hi ≤ bs.length) :
    ((toBA bs).extract lo hi).data.toList = (bs.drop lo).take (hi - lo) := by
  apply List.ext_getElem
  · change ((toBA bs).extract lo hi).size = _
    rw [ByteArray.size_extract, toBA_size, List.length_take, List.length_drop]; omega
  · intro i hi1 hi2
    have hi' : i < ((toBA bs).extract lo hi).size := hi1
    change ((toBA bs).extract lo hi)[i]'hi' = _
    rw [ByteArray.getElem_extract, List.getElem_take, List.getElem_drop]
    rfl

theorem bv8_ofInt_ofBytes_take1_drop {bs : List UInt8} {k : Nat} (hk : k < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop k bs))) =
      BitVec.ofNat 8 (bs[k]'hk).toNat := by
  have hdrop : List.take 1 (List.drop k bs) = [bs[k]'hk] := by
    induction bs generalizing k with
    | nil => contradiction
    | cons _ _ ih => cases k with | zero => simp | succ _ => exact ih (by simpa using hk)
  rw [hdrop]; apply BitVec.eq_of_toNat_eq
  have := (bs[k]'hk).toNat_lt; simp [Int.ofBytes]

theorem bv64_setWidth_bv8_ofInt {bs : List UInt8} {k : Nat} (hk : k < bs.length) :
    (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop k bs))))).toNat =
      (bs[k]'hk).toNat := by
  rw [bv8_ofInt_ofBytes_take1_drop hk, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hlt := (bs[k]'hk).toNat_lt
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]

theorem int_toBytes1_bv8 (v : BitVec 8) :
    Int.toBytes 1 v.toInt = [UInt8.ofNat v.toNat] := by
  have hv := v.isLt
  have htake : v.toInt.take 8 = (v.toNat : Int) := by
    simp only [Int.take, BitVec.toInt_eq_msb_cond]
    cases v.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · simp only [↓reduceIte]
      change ((v.toNat : Int) - 256) % 256 = (v.toNat : Int)
      rw [Int.sub_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [← Int.toBytes_emod 1 v.toInt, show 8 * 1 = 8 from rfl, htake]
  simp only [Int.toBytes, Int.take, Int.emod_eq_of_lt (Int.natCast_nonneg v.toNat)
    (show (v.toNat : Int) < 2 ^ 8 by omega), Int.toNat_natCast]

theorem bytes_set_splice {bs : List UInt8} {k : Nat} {b : UInt8} (hk : k < bs.length) :
    bs.take k ++ [b] ++ bs.drop (k + 1) = bs.set k b := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons x rest ih =>
    cases k with
    | zero => simp
    | succ k' => simp [ih (by simp at hk; omega)]

theorem getD0_set_self (ws : List (BitVec 64)) (k : Nat) (v : BitVec 64) (hk : k < ws.length) :
    (ws.set k v).getD k 0#64 = v := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem getD0_set_ne (ws : List (BitVec 64)) (k j : Nat) (v : BitVec 64) (hne : j ≠ k) :
    (ws.set k v).getD j 0#64 = ws.getD j 0#64 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

theorem getD0_eq_getElem (ws : List (BitVec 64)) (k : Nat) (hk : k < ws.length) :
    ws.getD k 0#64 = ws[k] := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem getElem_eq_getD0 (ws : List (BitVec 64)) {i j : Nat}
    (hi : i < ws.length) (hij : i = j) : ws[i] = ws.getD j 0#64 := by
  subst hij; exact (getD0_eq_getElem ws i hi).symm

theorem list_set_congr {α : Type} {xs ys : List α} {i j : Nat} {v w : α}
    (hxy : xs = ys) (hij : i = j) (hvw : v = w) : xs.set i v = ys.set j w := by
  subst hxy; subst hij; subst hvw; rfl

theorem bytesOf64_length (ws : List (BitVec 64)) :
    (bytesOf (t := i64) ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    change (Int.toBytes 8 ((toBits i64 w).setWidth 64).toInt ++
      bytesOf (t := i64) rest).length = 8 * (rest.length + 1)
    rw [List.length_append, Int.toBytes_length, ih]; omega

theorem toBytes8_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8, ← Int.toBytes_emod 8 x]; congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]

theorem exists_words64 :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 8 * k → ∃ ws : List (BitVec 64), ws.length = k ∧ bytesOf (t := i64) ws = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by omega
    have hlen1 : (bs.take 8).length = 8 := List.length_take_of_le h8
    have hlen2 : (bs.drop 8).length = 8 * k := by rw [List.length_drop, hlen]; omega
    obtain ⟨ws, hws, hbw⟩ := exists_words64 k (bs.drop 8) hlen2
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) :: ws, by simp [hws], ?_⟩
    change Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))).toInt ++
      bytesOf (t := i64) ws = bs
    rw [hbw, toBytes8_ofInt64_eq]
    have htb := Int.toBytes_ofBytes_all (bs.take 8); rw [hlen1] at htb; rw [htb]
    exact List.take_append_drop 8 bs

theorem array64_eq_bytes (p : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    array (t := i64) p ws = bytes p (bytesOf (t := i64) ws) := by
  funext m; apply propext
  exact ⟨fun hm => (array_eq_bytesOf (t := i64) p ws h hm).symm,
    fun hm => hm ▸ array_bytes (t := i64) p ws h⟩

theorem bytesOf64_append (xs ys : List (BitVec 64)) :
    bytesOf (t := i64) (xs ++ ys) = bytesOf (t := i64) xs ++ bytesOf (t := i64) ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change Int.toBytes 8 x.toInt ++ bytesOf (t := i64) (rest ++ ys) =
      (Int.toBytes 8 x.toInt ++ bytesOf (t := i64) rest) ++ bytesOf (t := i64) ys
    rw [ih, List.append_assoc]

theorem array64_split (p : BitVec 64) (ws : List (BitVec 64)) (k : Nat)
    (hk : k ≤ ws.length) (hfit : 8 * ws.length ≤ 2 ^ 64) :
    array (t := i64) p ws =
      (array (t := i64) p (ws.take k) ⋆
        array (t := i64) (p + BitVec.ofNat 64 (8 * k)) (ws.drop k)) := by
  have h1 : 8 * (ws.take k).length ≤ 2 ^ 64 := by rw [List.length_take]; omega
  have h2 : 8 * (ws.drop k).length ≤ 2 ^ 64 := by rw [List.length_drop]; omega
  rw [array64_eq_bytes p ws hfit, array64_eq_bytes p (ws.take k) h1,
      array64_eq_bytes _ (ws.drop k) h2]
  have hb : bytesOf (t := i64) ws =
      bytesOf (t := i64) (ws.take k) ++ bytesOf (t := i64) (ws.drop k) := by
    conv => lhs; rw [← List.take_append_drop k ws]
    exact bytesOf64_append _ _
  have hlen : (bytesOf (t := i64) (ws.take k)).length = 8 * k := by
    rw [bytesOf64_length, List.length_take_of_le hk]
  have happ := eq_append_At p (bytesOf (t := i64) (ws.take k)) (bytesOf (t := i64) (ws.drop k))
    (by rw [bytesOf64_length, bytesOf64_length, List.length_take, List.length_drop]; omega)
  change bytes p (bytesOf (t := i64) ws) =
    (bytes p (bytesOf (t := i64) (ws.take k)) ⋆
      bytes (p + BitVec.ofNat 64 (8 * k)) (bytesOf (t := i64) (ws.drop k)))
  rw [hb, ← hlen]; exact happ

theorem bytes_split_prefix (p : BitVec 64) (bs : List UInt8) (k : Nat)
    (hk : k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    bytes p bs = (bytes p (bs.take k) ⋆ bytes (p + BitVec.ofNat 64 k) (bs.drop k)) := by
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  have happ := eq_append_At p (bs.take k) (bs.drop k)
    (by rw [List.length_take, List.length_drop]; omega)
  rw [List.take_append_drop k bs, hlen] at happ; exact happ

/-! ## 2. ZigZag Proofs (`bare_zigzag_enc_wp`, `bare_zigzag_dec_wp`) -/

private theorem bv64_zigzag_enc_eq (s : BitVec 64) :
    (s <<< (1 : Nat)) ^^^ (0#64 - (s >>> (63 : Nat))) =
      (zigzagEncode (Int64.ofUInt64 (UInt64.ofBitVec s))).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  unfold zigzagEncode
  have htoU : (Int64.ofUInt64 (UInt64.ofBitVec s)).toUInt64.toNat = s.toNat := rfl
  rw [htoU]
  have hs := s.isLt
  have hshrNat : (s >>> (63 : Nat)).toNat = s.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hshlNat : (s <<< (1 : Nat)).toNat = (s.toNat * 2) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
  by_cases hpos : s.toNat < 2 ^ 63
  · simp only [hpos, ↓reduceIte]
    have hshr : s >>> (63 : Nat) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hshrNat]; simp; omega
    rw [hshr, BitVec.sub_zero, BitVec.xor_zero, hshlNat, Nat.mod_eq_of_lt (by omega)]
    change s.toNat * 2 = (UInt64.ofNat (2 * s.toNat)).toNat
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [hpos, ↓reduceIte]
    have hshr : s >>> (63 : Nat) = 1#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hshrNat]; simp; omega
    have hneg : 0#64 - 1#64 = BitVec.allOnes 64 := rfl
    rw [hshr, hneg, BitVec.xor_allOnes, BitVec.toNat_not, hshlNat]
    have hmod : (s.toNat * 2) % 2 ^ 64 = 2 * s.toNat - 2 ^ 64 := by omega
    rw [hmod]
    change 2 ^ 64 - 1 - (2 * s.toNat - 2 ^ 64) = (UInt64.ofNat (2 * (2 ^ 64 - s.toNat) - 1)).toNat
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_zigzag_dec_eq (u : BitVec 64) :
    (u >>> (1 : Nat)) ^^^ (0#64 - (u &&& 1#64)) =
      (zigzagDecode (UInt64.ofBitVec u)).toUInt64.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  unfold zigzagDecode
  have huNat : (UInt64.ofBitVec u).toNat = u.toNat := rfl
  rw [huNat]
  have hu := u.isLt
  have hshrNat : (u >>> (1 : Nat)).toNat = u.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  by_cases hev : u.toNat % 2 = 0
  · simp only [beq_iff_eq.mpr hev, ↓reduceIte]
    have hand : u &&& 1#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and, Nat.and_one_is_mod, hev]
    rw [hand, BitVec.sub_zero, BitVec.xor_zero, hshrNat]
    change u.toNat / 2 = (UInt64.ofNat (u.toNat / 2)).toNat
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  · have hodd : u.toNat % 2 = 1 := by omega
    simp only [beq_false_of_ne hev, Bool.false_eq_true, ↓reduceIte]
    have hand : u &&& 1#64 = 1#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and, Nat.and_one_is_mod, hodd]
    have hneg : 0#64 - 1#64 = BitVec.allOnes 64 := rfl
    rw [hand, hneg, BitVec.xor_allOnes, BitVec.toNat_not, hshrNat]
    change 2 ^ 64 - 1 - u.toNat / 2 =
      (UInt64.ofNat (2 ^ 64 - (u.toNat / 2 + 1))).toNat
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega

theorem bare_zigzag_enc_wp (Γ : Env) :
    ∀ xs m Q X, zigzagEncSpec xs m Q X → Func.wp Γ bare_zigzag_enc_body xs m Q X := by
  rintro ⟨s, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bare_zigzag_enc_body
  sym =>
    fsteps
    tactic =>
      have h : (s <<< (1 : Nat)) ^^^ (0#64 - (s >>> (63 : Nat))) =
          (zigzagEncode (Int64.ofUInt64 (UInt64.ofBitVec s))).toBitVec :=
        bv64_zigzag_enc_eq s
      change Q ((s <<< (1 : Nat)) ^^^ (0#64 - (s >>> (63 : Nat))), ()) mem
      rw [h]; exact hQ

theorem bare_zigzag_dec_wp (Γ : Env) :
    ∀ xs m Q X, zigzagDecSpec xs m Q X → Func.wp Γ bare_zigzag_dec_body xs m Q X := by
  rintro ⟨u, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bare_zigzag_dec_body
  sym =>
    fsteps
    tactic =>
      have h : (u >>> (1 : Nat)) ^^^ (0#64 - (u &&& 1#64)) =
          (zigzagDecode (UInt64.ofBitVec u)).toUInt64.toBitVec :=
        bv64_zigzag_dec_eq u
      change Q ((u >>> (1 : Nat)) ^^^ (0#64 - (u &&& 1#64)), ()) mem
      rw [h]; exact hQ

/-! ## 3. Little-Endian Readers (`bare_rd_u16_wp`, `bare_rd_u32_wp`, `bare_rd_u64_wp`) -/

theorem decodeU16At_eq_of_le {bs : List UInt8} {off : Nat} (h : off + 2 ≤ bs.length) :
    decodeU16At (toBA bs) off =
      some (UInt16.ofNat ((bs[off]'(by omega)).toNat + 256 * (bs[off + 1]'(by omega)).toNat),
        off + 2) := by
  have h0 : off < (toBA bs).size := by rw [toBA_size]; omega
  have h1 : off + 1 < (toBA bs).size := by rw [toBA_size]; omega
  have h2 : off + 1 + 1 ≤ (toBA bs).size := by rw [toBA_size]; omega
  simp only [decodeU16At, decodeFixedLEAt, h0, h1, h2, ↓reduceDIte, ↓reduceIte,
    Nat.mul_zero, Nat.add_zero]
  rfl

theorem decodeU32At_eq_of_le {bs : List UInt8} {off : Nat} (h : off + 4 ≤ bs.length) :
    decodeU32At (toBA bs) off =
      some (UInt32.ofNat ((bs[off]'(by omega)).toNat +
        256 * ((bs[off + 1]'(by omega)).toNat +
          256 * ((bs[off + 2]'(by omega)).toNat + 256 * (bs[off + 3]'(by omega)).toNat))),
        off + 4) := by
  have h0 : off < (toBA bs).size := by rw [toBA_size]; omega
  have h1 : off + 1 < (toBA bs).size := by rw [toBA_size]; omega
  have h2 : off + 1 + 1 < (toBA bs).size := by rw [toBA_size]; omega
  have h3 : off + 1 + 1 + 1 < (toBA bs).size := by rw [toBA_size]; omega
  have h4 : off + 1 + 1 + 1 + 1 ≤ (toBA bs).size := by rw [toBA_size]; omega
  simp only [decodeU32At, decodeFixedLEAt, h0, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte,
    Nat.mul_zero, Nat.add_zero]
  rfl

private theorem decodeFixedLEAt_add (a b : Nat) (bs : ByteArray) (pos : Nat) :
    decodeFixedLEAt (a + b) bs pos =
      match decodeFixedLEAt a bs pos with
      | some (lo, mid) =>
        match decodeFixedLEAt b bs mid with
        | some (hi, ep) => some (lo + 256 ^ a * hi, ep)
        | none => none
      | none => none := by
  induction a generalizing pos with
  | zero =>
    simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul, decodeFixedLEAt]
    by_cases hle : pos ≤ bs.size
    · simp only [hle, ↓reduceIte]
      cases decodeFixedLEAt b bs pos with
      | none => rfl
      | some p => simp
    · simp only [hle, ↓reduceIte]
      cases h : decodeFixedLEAt b bs pos with
      | none => rfl
      | some p =>
        rcases p with ⟨v, ep⟩
        obtain ⟨hep, hsz, _, _⟩ := encodeFixedLE_of_decodeFixedLEAt h
        omega
  | succ a ih =>
    rw [Nat.succ_add]
    by_cases hlt : pos < bs.size
    · have hL : decodeFixedLEAt (a + b + 1) bs pos =
          match decodeFixedLEAt (a + b) bs (pos + 1) with
          | some (rest, endPos) => some ((bs[pos]'hlt).toNat + 256 * rest, endPos)
          | none => none := by
        change (if h : pos < bs.size then
          match decodeFixedLEAt (a + b) bs (pos + 1) with
          | some (rest, endPos) => some ((bs[pos]'h).toNat + 256 * rest, endPos)
          | none => none else none) = _
        simp only [hlt, ↓reduceDIte]
      have hR : decodeFixedLEAt (a + 1) bs pos =
          match decodeFixedLEAt a bs (pos + 1) with
          | some (rest, endPos) => some ((bs[pos]'hlt).toNat + 256 * rest, endPos)
          | none => none := by
        change (if h : pos < bs.size then
          match decodeFixedLEAt a bs (pos + 1) with
          | some (rest, endPos) => some ((bs[pos]'h).toNat + 256 * rest, endPos)
          | none => none else none) = _
        simp only [hlt, ↓reduceDIte]
      rw [hL, hR, ih (pos + 1)]
      cases decodeFixedLEAt a bs (pos + 1) with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨lo, mid⟩
        dsimp only
        cases decodeFixedLEAt b bs mid with
        | none => rfl
        | some p2 =>
          rcases p2 with ⟨hi, ep⟩
          dsimp only
          congr 2
          rw [Nat.pow_succ, Nat.mul_comm (256 ^ a) 256, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    · simp [decodeFixedLEAt, hlt]

theorem decodeU64At_eq_split {bs : List UInt8} {off : Nat} (h : off + 8 ≤ bs.length) :
    ∃ lo hi : UInt32,
      decodeU32At (toBA bs) off = some (lo, off + 4) ∧
      decodeU32At (toBA bs) (off + 4) = some (hi, off + 8) ∧
      decodeU64At (toBA bs) off = some (UInt64.ofNat (lo.toNat + 2 ^ 32 * hi.toNat), off + 8) := by
  have hlo := decodeU32At_eq_of_le (bs := bs) (off := off) (by omega)
  have hhi := decodeU32At_eq_of_le (bs := bs) (off := off + 4) (by omega)
  obtain ⟨loN, hloF, hloEq⟩ : ∃ loN, decodeFixedLEAt 4 (toBA bs) off = some (loN, off + 4) ∧
      loN < 2 ^ 32 := by
    unfold decodeU32At at hlo
    cases hf : decodeFixedLEAt 4 (toBA bs) off with
    | none => simp [hf] at hlo
    | some p =>
      rcases p with ⟨n, ep⟩
      obtain ⟨hep, _, hlt, _⟩ := encodeFixedLE_of_decodeFixedLEAt hf
      exact ⟨n, by simp [hep], by simpa using hlt⟩
  obtain ⟨hiN, hhiF, hhiEq⟩ : ∃ hiN, decodeFixedLEAt 4 (toBA bs) (off + 4) = some (hiN, off + 8) ∧
      hiN < 2 ^ 32 := by
    unfold decodeU32At at hhi
    cases hf : decodeFixedLEAt 4 (toBA bs) (off + 4) with
    | none => simp [hf] at hhi
    | some p =>
      rcases p with ⟨n, ep⟩
      obtain ⟨hep, _, hlt, _⟩ := encodeFixedLE_of_decodeFixedLEAt hf
      exact ⟨n, by simp [hep], by simpa using hlt⟩
  refine ⟨UInt32.ofNat loN, UInt32.ofNat hiN, by simp [decodeU32At, hloF],
    by simp [decodeU32At, hhiF], ?_⟩
  have h8 : decodeFixedLEAt 8 (toBA bs) off = some (loN + 2 ^ 32 * hiN, off + 8) := by
    have hs := decodeFixedLEAt_add 4 4 (toBA bs) off
    rw [show 4 + 4 = 8 from rfl] at hs
    simp only [hloF, hhiF, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] at hs
    exact hs
  simp only [decodeU64At, h8, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hloEq, Nat.mod_eq_of_lt hhiEq]

private theorem zext8_ofNat_toNat (b : UInt8) :
    (BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat)).toNat = b.toNat := by
  have hb := b.toNat_lt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)]

theorem bare_rd_u16_wp (Γ : Env) :
    ∀ xs m Q X, rdU16Spec xs m Q X → Func.wp Γ bare_rd_u16_body xs m Q X := by
  rintro ⟨buf, off, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hbd, hfit, hQ⟩
  have hd := decodeU16At_eq_of_le (bs := bs) (off := off.toNat) hbd
  have hres := hQ _ hd
  have h64 : bs.length ≤ 2 ^ 64 := by omega
  unfold Func.wp bare_rd_u16_body
  wp_unfold
  refine load_bytes_step buf off.toNat (by omega) h64 hm (by simp) ?_
  refine load_bytes_step buf (off.toNat + 1) (by omega) h64 hm (by bv_omega) ?_
  have hb0 := (bs[off.toNat]'(by omega)).toNat_lt
  have hb1 := (bs[off.toNat + 1]'(by omega)).toNat_lt
  have hvalEq : BitVec.setWidth 64 (BitVec.ofNat 8 (bs[off.toNat]'(by omega)).toNat) +
        (BitVec.setWidth 64 (BitVec.ofNat 8 (bs[off.toNat + 1]'(by omega)).toNat) <<< (8 : Nat)) =
      BitVec.ofNat 64 (UInt16.ofNat ((bs[off.toNat]'(by omega)).toNat +
        256 * (bs[off.toNat + 1]'(by omega)).toNat)).toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, zext8_ofNat_toNat,
      BitVec.toNat_ofNat, UInt16.toNat_ofNat', Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : _ < 65536),
      Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
    omega
  rw [hvalEq]; exact hres

theorem bare_rd_u32_wp (Γ : Env) :
    ∀ xs m Q X, rdU32Spec xs m Q X → Func.wp Γ bare_rd_u32_body xs m Q X := by
  rintro ⟨buf, off, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hbd, hfit, hQ⟩
  have hd := decodeU32At_eq_of_le (bs := bs) (off := off.toNat) hbd
  have hres := hQ _ hd
  have h64 : bs.length ≤ 2 ^ 64 := by omega
  unfold Func.wp bare_rd_u32_body
  wp_unfold
  refine load_bytes_step buf off.toNat (by omega) h64 hm (by simp) ?_
  refine load_bytes_step buf (off.toNat + 1) (by omega) h64 hm (by bv_omega) ?_
  refine load_bytes_step buf (off.toNat + 2) (by omega) h64 hm (by bv_omega) ?_
  refine load_bytes_step buf (off.toNat + 3) (by omega) h64 hm (by bv_omega) ?_
  let n0 := (bs[off.toNat]'(by omega)).toNat
  let n1 := (bs[off.toNat + 1]'(by omega)).toNat
  let n2 := (bs[off.toNat + 2]'(by omega)).toNat
  let n3 := (bs[off.toNat + 3]'(by omega)).toNat
  have hb0 : n0 < 256 := (bs[off.toNat]'(by omega)).toNat_lt
  have hb1 : n1 < 256 := (bs[off.toNat + 1]'(by omega)).toNat_lt
  have hb2 : n2 < 256 := (bs[off.toNat + 2]'(by omega)).toNat_lt
  have hb3 : n3 < 256 := (bs[off.toNat + 3]'(by omega)).toNat_lt
  have hvalEq : BitVec.setWidth 64 (BitVec.ofNat 8 n0) +
        (BitVec.setWidth 64 (BitVec.ofNat 8 n1) <<< (8 : Nat)) +
        (BitVec.setWidth 64 (BitVec.ofNat 8 n2) <<< (16 : Nat)) +
        (BitVec.setWidth 64 (BitVec.ofNat 8 n3) <<< (24 : Nat)) =
      BitVec.ofNat 64 (UInt32.ofNat (n0 + 256 * (n1 + 256 * (n2 + 256 * n3)))).toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, UInt32.toNat_ofNat', Nat.shiftLeft_eq]
    have hlt32 : n0 + 256 * (n1 + 256 * (n2 + 256 * n3)) < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hb0, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2, Nat.mod_eq_of_lt hb3,
      Nat.mod_eq_of_lt (by omega : n0 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n3 < 2 ^ 64),
      Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt (by omega : n1 * 2 ^ 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n0 + n1 * 2 ^ 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n2 * 2 ^ 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n0 + n1 * 2 ^ 8 + n2 * 2 ^ 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n3 * 2 ^ 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n0 + n1 * 2 ^ 8 + n2 * 2 ^ 16 + n3 * 2 ^ 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n0 + 256 * (n1 + 256 * (n2 + 256 * n3)) < 2 ^ 64)]
    omega
  rw [hvalEq]; exact hres

theorem bare_rd_u64_wp (Γ : Env) (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec) :
    ∀ xs m Q X, rdU64Spec xs m Q X → Func.wp Γ bare_rd_u64_body xs m Q X := by
  rintro ⟨buf, off, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hbd, hfit, hQ⟩
  obtain ⟨lo, hi, hlo, hhi, h64⟩ := decodeU64At_eq_split (bs := bs) (off := off.toNat) hbd
  have hres := hQ _ h64
  have ho4 : (off + 4).toNat = off.toNat + 4 := by bv_omega
  unfold Func.wp bare_rd_u64_body
  sym =>
    fsteps_nogrp
    fcall hRD32
    rename_i v1 hv1
    fsteps_nogrp
    fcall hRD32
    rename_i v2 hv2
    fsteps
    tactic =>
      rw [hlo, Option.some.injEq, Prod.mk.injEq] at hv1
      rw [ho4, hhi, Option.some.injEq, Prod.mk.injEq] at hv2
      rcases hv1 with ⟨rfl, _⟩; rcases hv2 with ⟨rfl, _⟩
      have hloLt := lo.toNat_lt; have hhiLt := hi.toNat_lt
      have hvalEq : BitVec.ofNat 64 lo.toNat + (BitVec.ofNat 64 hi.toNat <<< (32 : Nat)) =
          (UInt64.ofNat (lo.toNat + 2 ^ 32 * hi.toNat)).toBitVec := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        change (lo.toNat % 2 ^ 64 + hi.toNat % 2 ^ 64 * 2 ^ 32 % 2 ^ 64) % 2 ^ 64 =
          (UInt64.ofNat (lo.toNat + 2 ^ 32 * hi.toNat)).toNat
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      change Q (BitVec.ofNat 64 lo.toNat + (BitVec.ofNat 64 hi.toNat <<< (32 : Nat)), ()) mem
      rw [hvalEq]; exact hres

/-! ## 4. Canonical Varint Codec (`bare_read_uint_wp`, `bare_write_uint_wp`) -/

private theorem decodeUintLoop_unfold_lt9 {bs : List UInt8} {idx acc p : Nat}
    (hp : p < bs.length) (hidx : idx < 9) :
    decodeUintLoop idx acc (toBA bs) p =
      if (bs[p]'hp).toNat < 128 then
        if idx > 0 && (bs[p]'hp).toNat == 0 then none
        else some (UInt64.ofNat (acc + (bs[p]'hp).toNat * 2 ^ (7 * idx)), p + 1)
      else
        decodeUintLoop (idx + 1) (acc + ((bs[p]'hp).toNat - 128) * 2 ^ (7 * idx)) (toBA bs)
          (p + 1) := by
  conv => lhs; unfold decodeUintLoop
  have hps : p < (toBA bs).size := by rw [toBA_size]; exact hp
  simp only [hps, hidx, ↓reduceDIte, ↓reduceIte]
  have hget : (toBA bs)[p]'hps = bs[p]'hp := rfl
  simp only [hget]

theorem bare_read_uint_wp (Γ : Env) :
    ∀ xs m Q X, readUintSpec xs m Q X → Func.wp Γ bare_read_uint_body xs m Q X := by
  rintro ⟨buf, pos, len, outVal, ⟨⟩⟩ mem Q X ⟨bs, v0, R, hm, hlen, hfit, hQ⟩
  have h64 : bs.length ≤ 2 ^ 64 := by omega
  have hmB : (bytes buf bs ⋆ (array64 outVal [v0] ⋆ R)) mem := by framecalc using hm
  have hmA : (array64 outVal [v0] ⋆ (bytes buf bs ⋆ R)) mem := by framecalc using hm
  unfold Func.wp bare_read_uint_body
  by_cases hge : len.toNat ≤ pos.toNat
  · have hnone : decodeUintAt (toBA bs) pos.toNat = none := by
      unfold decodeUintAt decodeUintLoop
      have hnp : ¬ (pos.toNat < (toBA bs).size) := by rw [toBA_size]; omega
      simp [hnp]
    rw [hnone] at hQ
    sym =>
      fsteps
      tactic => exact hQ
  · have hposLt : pos.toNat < bs.length := by omega
    have hdec0 := decodeUintLoop_unfold_lt9 (bs := bs) (idx := 0) (acc := 0) hposLt (by decide)
    wp_unfold
    refine ⟨fun hge' => by
      simp only [BitVec.ule] at hge'
      have := of_decide_eq_true hge'; omega, fun _ => ?_⟩
    refine load_bytes_step buf pos.toNat hposLt h64 hmB (by simp) ?_
    have hb0z : (BitVec.setWidth 64 (BitVec.ofNat 8 (bs[pos.toNat]'hposLt).toNat)).toNat =
        (bs[pos.toNat]'hposLt).toNat := zext8_ofNat_toNat (bs[pos.toNat]'hposLt)
    have hb0Lt : (bs[pos.toNat]'hposLt).toNat < 256 := (bs[pos.toNat]'hposLt).toNat_lt
    refine ⟨fun hlt128 => ?_, fun hge128 => ?_⟩
    · have hb0 : (bs[pos.toNat]'hposLt).toNat < 128 := by
        simp only [BitVec.ult, hb0z] at hlt128; exact of_decide_eq_true hlt128
      have hsome : decodeUintAt (toBA bs) pos.toNat =
          some (UInt64.ofNat (bs[pos.toNat]'hposLt).toNat, pos.toNat + 1) := by
        unfold decodeUintAt; rw [hdec0]; simp [hb0]
      rw [hsome] at hQ
      have hveq : BitVec.setWidth 64 (BitVec.ofNat 8 (bs[pos.toNat]'hposLt).toNat) =
          (UInt64.ofNat (bs[pos.toNat]'hposLt).toNat).toBitVec := by
        apply BitVec.eq_of_toNat_eq
        change (BitVec.setWidth 64 (BitVec.ofNat 8 (bs[pos.toNat]'hposLt).toNat)).toNat =
          (UInt64.ofNat (bs[pos.toNat]'hposLt).toNat).toNat
        rw [hb0z, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hret : pos + 1 = BitVec.ofNat 64 (pos.toNat + 1) := by
        apply BitVec.eq_of_toNat_eq; bv_omega
      refine store_array64_step outVal 0 (BitVec.setWidth 64
        (BitVec.ofNat 8 (bs[pos.toNat]'hposLt).toNat)) (by simp) hmA (by simp) ?_
      intro m' hm'
      rw [hret]
      exact hQ m' (by rw [← hveq]; simp only [List.set_cons_zero] at hm'; framecalc using hm')
    · have hb0 : ¬ ((bs[pos.toNat]'hposLt).toNat < 128) := by
        simp only [BitVec.ult, hb0z] at hge128; exact of_decide_eq_false hge128
      have hcont : decodeUintAt (toBA bs) pos.toNat =
          decodeUintLoop 1 ((bs[pos.toNat]'hposLt).toNat - 128) (toBA bs) (pos.toNat + 1) := by
        unfold decodeUintAt; rw [hdec0]; simp [hb0]
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (acc, p, idx, ()) ml =>
          ml = mem ∧
          1 ≤ idx.toNat ∧ idx.toNat ≤ 9 ∧
          acc.toNat < 2 ^ (7 * idx.toNat) ∧
          p.toNat ≤ bs.length ∧
          decodeUintAt (toBA bs) pos.toNat =
            decodeUintLoop idx.toNat acc.toNat (toBA bs) p.toNat)
        (fun (_, _, idx, ()) _ => 9 - idx.toNat)
        (fun J hJ => ?_) (fun J (acc, p, idx, ()) ml hinv ih => ?_)
      · wp_unfold
        refine hJ _ mem ?_
        have hacc1 : (BitVec.setWidth 64 (BitVec.ofNat 8 (bs[pos.toNat]'hposLt).toNat) -
            128).toNat = (bs[pos.toNat]'hposLt).toNat - 128 := by bv_omega
        have hp1 : (pos + 1).toNat = pos.toNat + 1 := by bv_omega
        refine ⟨rfl, by decide, by decide, by rw [hacc1]; simp; omega, by omega, ?_⟩
        rw [hp1, hacc1, hcont]; rfl
      · rcases hinv with ⟨rfl, hidx1, hidx9, haccLt, hpLe, hdecEq⟩
        wp_unfold
        refine ⟨fun hidxLt' => ?_, fun hidxGe' => ?_⟩
        · have hidxLt : idx.toNat < 9 := by
            simp only [BitVec.ult] at hidxLt'; exact of_decide_eq_true hidxLt'
          refine ⟨fun hpge => ?_, fun hplt => ?_⟩
          · have hnp : ¬ (p.toNat < (toBA bs).size) := by
              simp only [BitVec.ule] at hpge
              have := of_decide_eq_true hpge; rw [toBA_size]; omega
            have hnone : decodeUintAt (toBA bs) pos.toNat = none := by
              rw [hdecEq]; unfold decodeUintLoop; simp [hnp]
            rw [hnone] at hQ; exact hQ
          · have hpLt : p.toNat < bs.length := by
              simp only [BitVec.ule] at hplt
              have := of_decide_eq_false hplt; omega
            refine load_bytes_step buf p.toNat hpLt h64 hmB (by bv_omega) ?_
            have hbz : (BitVec.setWidth 64 (BitVec.ofNat 8 (bs[p.toNat]'hpLt).toNat)).toNat =
                (bs[p.toNat]'hpLt).toNat := zext8_ofNat_toNat (bs[p.toNat]'hpLt)
            have hbLt256 : (bs[p.toNat]'hpLt).toNat < 256 := (bs[p.toNat]'hpLt).toNat_lt
            have hsh : (idx * 7).toNat % 64 = 7 * idx.toNat := by bv_omega
            refine ⟨fun hblt => ?_, fun hbge => ?_⟩
            · have hbLt128 : (bs[p.toNat]'hpLt).toNat < 128 := by
                simp only [BitVec.ult, hbz] at hblt; exact of_decide_eq_true hblt
              refine ⟨fun hbe0 => ?_, fun hbne0 => ?_⟩
              · have hb0' : (bs[p.toNat]'hpLt).toNat = 0 := by
                  have := congrArg BitVec.toNat hbe0; rw [hbz] at this; exact this
                have hnone : decodeUintAt (toBA bs) pos.toNat = none := by
                  rw [hdecEq, decodeUintLoop_unfold_lt9 hpLt hidxLt]
                  simp [hb0', show 0 < idx.toNat by omega]
                rw [hnone] at hQ; exact hQ
              · have hbNe0 : (bs[p.toNat]'hpLt).toNat ≠ 0 := fun h =>
                  hbne0 (BitVec.eq_of_toNat_eq (by rw [hbz, h]; rfl))
                have hsome : decodeUintAt (toBA bs) pos.toNat =
                    some (UInt64.ofNat (acc.toNat +
                      (bs[p.toNat]'hpLt).toNat * 2 ^ (7 * idx.toNat)), p.toNat + 1) := by
                  rw [hdecEq, decodeUintLoop_unfold_lt9 hpLt hidxLt]
                  simp [hbLt128, beq_false_of_ne hbNe0]
                rw [hsome] at hQ
                have hpowLe : 2 ^ (7 * idx.toNat) * 128 ≤ 2 ^ 63 := by
                  rw [show (128 : Nat) = 2 ^ 7 by decide, ← Nat.pow_add]
                  exact Nat.pow_le_pow_right (by decide) (by omega)
                have hmulLt : (bs[p.toNat]'hpLt).toNat * 2 ^ (7 * idx.toNat) < 2 ^ 63 := by
                  have h1 : (bs[p.toNat]'hpLt).toNat ≤ 127 := by omega
                  have h2 := Nat.mul_le_mul_right (2 ^ (7 * idx.toNat)) h1
                  have h3 : 1 ≤ 2 ^ (7 * idx.toNat) := Nat.one_le_pow _ _ (by decide)
                  omega
                have haccLt63 : acc.toNat < 2 ^ 63 := by
                  have h1 : 2 ^ (7 * idx.toNat) ≤ 2 ^ 63 :=
                    Nat.pow_le_pow_right (by decide) (by omega)
                  omega
                have hshlEq : (BitVec.setWidth 64 (BitVec.ofNat 8 (bs[p.toNat]'hpLt).toNat) <<<
                    ((idx * 7).toNat % 64)).toNat =
                    (bs[p.toNat]'hpLt).toNat * 2 ^ (7 * idx.toNat) := by
                  rw [BitVec.toNat_shiftLeft, hsh, hbz, Nat.shiftLeft_eq]
                  exact Nat.mod_eq_of_lt (by omega)
                have hret : p + 1 = BitVec.ofNat 64 (p.toNat + 1) := by
                  apply BitVec.eq_of_toNat_eq; bv_omega
                have hveq : acc + (BitVec.setWidth 64 (BitVec.ofNat 8 (bs[p.toNat]'hpLt).toNat) <<<
                    ((idx * 7).toNat % 64)) =
                    (UInt64.ofNat (acc.toNat +
                      (bs[p.toNat]'hpLt).toNat * 2 ^ (7 * idx.toNat))).toBitVec := by
                  apply BitVec.eq_of_toNat_eq
                  change (acc + (BitVec.setWidth 64 (BitVec.ofNat 8 (bs[p.toNat]'hpLt).toNat) <<<
                    ((idx * 7).toNat % 64))).toNat =
                    (UInt64.ofNat (acc.toNat +
                      (bs[p.toNat]'hpLt).toNat * 2 ^ (7 * idx.toNat))).toNat
                  rw [BitVec.toNat_add, hshlEq, UInt64.toNat_ofNat',
                    Nat.mod_eq_of_lt (by omega)]
                refine store_array64_step outVal 0 (acc +
                  (BitVec.setWidth 64 (BitVec.ofNat 8 (bs[p.toNat]'hpLt).toNat) <<<
                    ((idx * 7).toNat % 64))) (by simp) hmA (by simp) ?_
                intro m' hm'
                rw [hret]
                exact hQ m' (by
                  rw [← hveq]; simp only [List.set_cons_zero] at hm'; framecalc using hm')
            · have hbGe : ¬ ((bs[p.toNat]'hpLt).toNat < 128) := by
                simp only [BitVec.ult, hbz] at hbge; exact of_decide_eq_false hbge
              have hpowSucc : 2 ^ (7 * (idx.toNat + 1)) = 128 * 2 ^ (7 * idx.toNat) := by
                rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
              have hpow63 : 2 ^ (7 * (idx.toNat + 1)) ≤ 2 ^ 63 :=
                Nat.pow_le_pow_right (by decide) (by omega)
              have hsubMul : ((bs[p.toNat]'hpLt).toNat - 128) * 2 ^ (7 * idx.toNat) +
                  acc.toNat < 2 ^ (7 * (idx.toNat + 1)) := by
                rw [hpowSucc]
                have hle127 : (bs[p.toNat]'hpLt).toNat - 128 ≤ 127 := by omega
                have hm := Nat.mul_le_mul_right (2 ^ (7 * idx.toNat)) hle127
                have h128 : 2 ^ (7 * idx.toNat) + 127 * 2 ^ (7 * idx.toNat) =
                    128 * 2 ^ (7 * idx.toNat) := by
                  conv => lhs; arg 1; rw [← Nat.one_mul (2 ^ (7 * idx.toNat))]
                  rw [← Nat.add_mul]
                omega
              have hacc' : (acc + ((BitVec.setWidth 64 (BitVec.ofNat 8 (bs[p.toNat]'hpLt).toNat) -
                  128) <<< ((idx * 7).toNat % 64))).toNat =
                  acc.toNat + ((bs[p.toNat]'hpLt).toNat - 128) * 2 ^ (7 * idx.toNat) := by
                have hsub : (BitVec.setWidth 64 (BitVec.ofNat 8 (bs[p.toNat]'hpLt).toNat) -
                    128).toNat = (bs[p.toNat]'hpLt).toNat - 128 := by bv_omega
                rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hsub, hsh, Nat.shiftLeft_eq,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              have hp1 : (p + 1).toNat = p.toNat + 1 := by bv_omega
              have hi1 : (idx + 1).toNat = idx.toNat + 1 := by bv_omega
              refine ih _ ml (by dsimp only; rw [hi1]; omega)
                ⟨rfl, by omega, by omega, by rw [hi1, hacc']; omega, by omega, ?_⟩
              rw [hi1, hacc', hp1, hdecEq, decodeUintLoop_unfold_lt9 hpLt hidxLt]
              simp [hbGe]
        · have h9 : idx.toNat = 9 := by
            simp only [BitVec.ult] at hidxGe'
            have := of_decide_eq_false hidxGe'; bv_omega
          refine ⟨fun hpge => ?_, fun hplt => ?_⟩
          · have hnp : ¬ (p.toNat < (toBA bs).size) := by
              simp only [BitVec.ule] at hpge
              have := of_decide_eq_true hpge; rw [toBA_size]; omega
            have hnone : decodeUintAt (toBA bs) pos.toNat = none := by
              rw [hdecEq]; unfold decodeUintLoop; simp [hnp]
            rw [hnone] at hQ; exact hQ
          · have hpLt : p.toNat < bs.length := by
              simp only [BitVec.ule] at hplt
              have := of_decide_eq_false hplt; omega
            refine load_bytes_step buf p.toNat hpLt h64 hmB (by bv_omega) ?_
            have hb9z : (BitVec.setWidth 64 (BitVec.ofNat 8 (bs[p.toNat]'hpLt).toNat)).toNat =
                (bs[p.toNat]'hpLt).toNat := zext8_ofNat_toNat (bs[p.toNat]'hpLt)
            have hps : p.toNat < (toBA bs).size := by rw [toBA_size]; exact hpLt
            have hget : (toBA bs)[p.toNat]'hps = bs[p.toNat]'hpLt := rfl
            refine ⟨fun hne1' => ?_, fun heq1' => ?_⟩
            · have hne1 : (bs[p.toNat]'hpLt).toNat ≠ 1 := fun h =>
                hne1' (BitVec.eq_of_toNat_eq (by rw [hb9z, h]; rfl))
              have hnone : decodeUintAt (toBA bs) pos.toNat = none := by
                rw [hdecEq, h9]; unfold decodeUintLoop
                simp only [hps, ↓reduceDIte, show ¬ (9 < 9) by decide, ↓reduceIte,
                  beq_self_eq_true, hget, beq_false_of_ne hne1, Bool.false_eq_true]
              rw [hnone] at hQ; exact hQ
            · have heq1 : (bs[p.toNat]'hpLt).toNat = 1 := by
                have := congrArg BitVec.toNat heq1'; rw [hb9z] at this; exact this
              have hsome : decodeUintAt (toBA bs) pos.toNat =
                  some (UInt64.ofNat (acc.toNat + 2 ^ 63), p.toNat + 1) := by
                rw [hdecEq, h9]; unfold decodeUintLoop
                simp only [hps, ↓reduceDIte, show ¬ (9 < 9) by decide, ↓reduceIte,
                  beq_self_eq_true, hget, heq1]
              rw [hsome] at hQ
              have hret : p + 1 = BitVec.ofNat 64 (p.toNat + 1) := by
                apply BitVec.eq_of_toNat_eq; bv_omega
              have hveq : acc + ((1 : BitVec 64) <<< (63 : Nat)) =
                  (UInt64.ofNat (acc.toNat + 2 ^ 63)).toBitVec := by
                apply BitVec.eq_of_toNat_eq
                change (acc + ((1 : BitVec 64) <<< (63 : Nat))).toNat =
                  (UInt64.ofNat (acc.toNat + 2 ^ 63)).toNat
                rw [h9] at haccLt
                have h63 : (2 ^ 63 : Nat) + 2 ^ 63 = 2 ^ 64 := by decide
                rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), BitVec.toNat_add,
                  BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 by decide,
                  Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              refine store_array64_step outVal 0 (acc + ((1 : BitVec 64) <<< (63 : Nat))) (by simp)
                hmA (by simp) ?_
              intro m' hm'
              rw [hret]
              exact hQ m' (by
                rw [← hveq]; simp only [List.set_cons_zero] at hm'; framecalc using hm')

private theorem bv64_mod128_or128 (v : BitVec 64) :
    ((v &&& 127#64) ||| 128#64).toNat = 128 + v.toNat % 128 := by
  have hmod : (v &&& 127#64).toNat = v.toNat % 128 := by
    rw [BitVec.toNat_and, show (127#64 : BitVec 64).toNat = 2 ^ 7 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  have hlt : v.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
  have h8 : ∀ x : BitVec 8, x.toNat < 128 → (x ||| 128#8).toNat = 128 + x.toNat := by decide
  have hx := h8 (BitVec.ofNat 8 (v.toNat % 128))
    (by simp [Nat.mod_eq_of_lt (by omega : v.toNat % 128 < 256), hlt])
  rw [BitVec.toNat_or, hmod, show (128#64 : BitVec 64).toNat = 128 by decide]
  simpa [BitVec.toNat_or, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : v.toNat % 128 < 256)] using hx

theorem bare_write_uint_wp (Γ : Env) :
    ∀ xs m Q X, writeUintSpec xs m Q X → Func.wp Γ bare_write_uint_body xs m Q X := by
  rintro ⟨out, pos, cap, val, ⟨⟩⟩ mem Q X ⟨obs, R, hm, hcap, hposLe, hfit, hQ⟩
  unfold Func.wp bare_write_uint_body
  let enc := (encodeUint (UInt64.ofBitVec val)).data.toList
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (p, v, ()) ml => ∃ obs' : List UInt8,
          obs'.length = obs.length ∧
          pos.toNat ≤ p.toNat ∧ p.toNat ≤ obs.length ∧
          obs'.take pos.toNat = obs.take pos.toNat ∧
          (obs'.drop pos.toNat).take (p.toNat - pos.toNat) ++ encodeUintNat v.toNat = enc ∧
          (bytes out obs' ⋆ R) ml)
        (fun (_, v, ()) _ => v.toNat)
        (fun J hJ => ?_) (fun J (p, v, ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic =>
            refine ⟨obs, rfl, Nat.le_refl _, hposLe, rfl, ?_, hm⟩
            simp [enc, encodeUint]
      · rcases hinv with ⟨obs', ho'l, hp1, hp2, hpre, hinvEnc, hml⟩
        sym =>
          fsteps
          · tactic =>
              -- v >= 128, p >= cap
              have hvGe : 128 ≤ v.toNat := by bv_omega
              have hpEq : p.toNat = obs.length := by bv_omega
              have hlen : enc.length = (p.toNat - pos.toNat) + (encodeUintNat v.toNat).length := by
                have := congrArg List.length hinvEnc
                rw [List.length_append, List.length_take, List.length_drop] at this; omega
              have hnz : 1 ≤ (encodeUintNat v.toNat).length := by
                unfold encodeUintNat; simp [show ¬ (v.toNat < 128) by omega]
              have hnotfit : ¬ (pos.toNat + enc.length ≤ obs.length) := by omega
              dsimp only [enc] at hnotfit
              simp only [hnotfit, ↓reduceIte] at hQ
              exact hQ obs' ml ho'l hml
          · tactic =>
              have hvGe : 128 ≤ v.toNat := by bv_omega
              have hv7 : (v >>> (7 : Nat)).toNat = v.toNat / 128 := by
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              change (v >>> (7 : Nat)).toNat < v.toNat
              rw [hv7]; omega
          · tactic =>
              -- v >= 128, p < cap: continue
              rename_i _ _ _ pk hpk hpkLen _
              have hvGe : 128 ≤ v.toNat := by bv_omega
              have hpLt : p.toNat < obs'.length := by bv_omega
              have hv7 : (v >>> (7 : Nat)).toNat = v.toNat / 128 := by
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              have hp1' : (p + 1).toNat = p.toNat + 1 := by bv_omega
              have hbEq : Int.toBytes 1 (BitVec.setWidth 8 ((v &&& 127#64) ||| 128#64)).toInt =
                  [UInt8.ofNat (128 + v.toNat % 128)] := by
                rw [int_toBytes1_bv8]; congr 2
                rw [BitVec.toNat_setWidth, bv64_mod128_or128,
                  Nat.mod_eq_of_lt (by have := Nat.mod_lt v.toNat (by decide : 0 < 128); omega)]
              have hpkSet : pk = obs'.set p.toNat (UInt8.ofNat (128 + v.toNat % 128)) := by
                rw [hpk, hbEq, bytes_set_splice hpLt]
              refine ⟨pk, by rw [hpkLen, ho'l], by omega, by omega, ?_, ?_, by framecalc⟩
              · rw [hpkSet, ← hpre]; apply List.ext_getElem
                · simp [ho'l]
                · intro i hi1 hi2
                  simp only [List.length_take] at hi1
                  simp only [List.getElem_take, List.getElem_set_ne (by omega : p.toNat ≠ i)]
              · have hunf : encodeUintNat v.toNat =
                    UInt8.ofNat (128 + v.toNat % 128) :: encodeUintNat (v.toNat / 128) := by
                  conv => lhs; unfold encodeUintNat
                  simp [show ¬ (v.toNat < 128) by omega]
                change (pk.drop pos.toNat).take ((p + 1).toNat - pos.toNat) ++
                  encodeUintNat (v >>> (7 : Nat)).toNat = enc
                rw [hpkSet, hv7, hp1',
                  show p.toNat + 1 - pos.toNat = (p.toNat - pos.toNat) + 1 by omega]
                have hsnoc : ((obs'.set p.toNat (UInt8.ofNat (128 + v.toNat % 128))).drop
                    pos.toNat).take ((p.toNat - pos.toNat) + 1) =
                    (obs'.drop pos.toNat).take (p.toNat - pos.toNat) ++
                    [UInt8.ofNat (128 + v.toNat % 128)] := by
                  apply List.ext_getElem
                  · simp [List.length_take, List.length_drop]; omega
                  · intro i hi1 hi2
                    simp only [List.getElem_take, List.getElem_drop]
                    by_cases hilt : i < p.toNat - pos.toNat
                    · rw [List.getElem_append_left
                          (by simp [List.length_take, List.length_drop]; omega),
                        List.getElem_take, List.getElem_drop,
                        List.getElem_set_ne (by omega : p.toNat ≠ pos.toNat + i)]
                    · have hieq : i = p.toNat - pos.toNat := by
                        simp [List.length_take, List.length_drop] at hi1; omega
                      subst hieq
                      rw [List.getElem_append_right
                          (by simp [List.length_take, List.length_drop]; omega)]
                      simp [List.length_take, List.length_drop,
                        show pos.toNat + (p.toNat - pos.toNat) = p.toNat by omega]
                rw [hsnoc, List.append_assoc, List.singleton_append, ← hunf, hinvEnc]
          · tactic =>
              -- v < 128, p >= cap
              have hvLt : v.toNat < 128 := by bv_omega
              have hunf : encodeUintNat v.toNat = [UInt8.ofNat v.toNat] := by
                unfold encodeUintNat; simp [hvLt]
              have hlen : enc.length = (p.toNat - pos.toNat) + 1 := by
                have := congrArg List.length hinvEnc
                rw [List.length_append, hunf, List.length_singleton, List.length_take,
                  List.length_drop] at this; omega
              have hnotfit : ¬ (pos.toNat + enc.length ≤ obs.length) := by bv_omega
              dsimp only [enc] at hnotfit
              simp only [hnotfit, ↓reduceIte] at hQ
              exact hQ obs' ml ho'l hml
          · tactic =>
              -- v < 128, p < cap: final write & return
              rename_i _ _ _ pk hpk hpkLen _
              have hvLt : v.toNat < 128 := by bv_omega
              have hpLt : p.toNat < obs'.length := by bv_omega
              have hunf : encodeUintNat v.toNat = [UInt8.ofNat v.toNat] := by
                unfold encodeUintNat; simp [hvLt]
              have hlen : enc.length = (p.toNat - pos.toNat) + 1 := by
                have := congrArg List.length hinvEnc
                rw [List.length_append, hunf, List.length_singleton, List.length_take,
                  List.length_drop] at this; omega
              have hfit' : pos.toNat + enc.length ≤ obs.length := by omega
              dsimp only [enc] at hfit'
              simp only [hfit', ↓reduceIte] at hQ
              have hbEq : Int.toBytes 1 (BitVec.setWidth 8 v).toInt = [UInt8.ofNat v.toNat] := by
                rw [int_toBytes1_bv8]; congr 2
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
              have hpkSet : pk = obs'.set p.toNat (UInt8.ofNat v.toNat) := by
                rw [hpk, hbEq, bytes_set_splice hpLt]
              have hret : p + 1 = BitVec.ofNat 64 (pos.toNat + enc.length) := by
                apply BitVec.eq_of_toNat_eq; bv_omega
              rw [hret]
              refine hQ pk _ (by rw [hpkLen, ho'l]) ?_ ?_ (by framecalc)
              · rw [hpkSet, ← hpre]; apply List.ext_getElem
                · simp [ho'l]
                · intro i hi1 hi2
                  simp only [List.length_take] at hi1
                  simp only [List.getElem_take, List.getElem_set_ne (by omega : p.toNat ≠ i)]
              · rw [hpkSet, hlen]
                have hsnoc : ((obs'.set p.toNat (UInt8.ofNat v.toNat)).drop pos.toNat).take
                    ((p.toNat - pos.toNat) + 1) =
                    (obs'.drop pos.toNat).take (p.toNat - pos.toNat) ++ [UInt8.ofNat v.toNat] := by
                  apply List.ext_getElem
                  · simp [List.length_take, List.length_drop]; omega
                  · intro i hi1 hi2
                    simp only [List.getElem_take, List.getElem_drop]
                    by_cases hilt : i < p.toNat - pos.toNat
                    · rw [List.getElem_append_left
                          (by simp [List.length_take, List.length_drop]; omega),
                        List.getElem_take, List.getElem_drop,
                        List.getElem_set_ne (by omega : p.toNat ≠ pos.toNat + i)]
                    · have hieq : i = p.toNat - pos.toNat := by
                        simp [List.length_take, List.length_drop] at hi1; omega
                      subst hieq
                      rw [List.getElem_append_right
                          (by simp [List.length_take, List.length_drop]; omega)]
                      simp [List.length_take, List.length_drop,
                        show pos.toNat + (p.toNat - pos.toNat) = p.toNat by omega]
                rw [hsnoc, ← hunf, hinvEnc]

/-! ## 5. Strict RFC 3629 UTF-8 Validator (`bare_utf8_valid_wp`) -/

private theorem slice_cons_eq {bs : List UInt8} {i e : Nat} (hlt : i < e) (hle : e ≤ bs.length) :
    (bs.drop i).take (e - i) = (bs[i]'(by omega)) :: (bs.drop (i + 1)).take (e - (i + 1)) := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro k hk1 hk2
    cases k with
    | zero => simp [List.getElem_take, List.getElem_drop]
    | succ k' =>
      simp only [List.getElem_take, List.getElem_drop, List.getElem_cons_succ,
        show i + (k' + 1) = i + 1 + k' by omega]

private theorem isUtf8Cont_bv64 (b : UInt8) :
    ((BitVec.ofNat 64 b.toNat &&& 192#64) == 128#64) = isUtf8Cont b := by
  have hb := b.toNat_lt
  have h8 : (BitVec.ofNat 64 b.toNat &&& 192#64).toNat = (b &&& 0xC0).toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change b.toNat &&& 192 = (b &&& 0xC0).toNat
    rfl
  rw [Bool.eq_iff_iff, beq_iff_eq]
  unfold isUtf8Cont
  rw [beq_iff_eq]
  constructor
  · intro h
    have hnat := congrArg BitVec.toNat h
    rw [h8] at hnat
    exact UInt8.toNat.inj (by simpa using hnat)
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [h8, h]; rfl

private theorem isUtf8Cont_eq_of_bv64 (b : UInt8) :
    (((BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat)) &&& 192#64) == 128#64) = isUtf8Cont b := by
  have hb := b.toNat_lt
  have hsw : BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat) = BitVec.ofNat 64 b.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [zext8_ofNat_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hsw, isUtf8Cont_bv64]

private theorem utf8ValidSlice_eq_list {bs : List UInt8} {pos len : Nat}
    (hbd : pos + len ≤ bs.length) :
    utf8ValidSlice (toBA bs) pos len = utf8ValidList ((bs.drop pos).take len) := by
  unfold utf8ValidSlice utf8ValidBytes
  have h1 : pos + len ≤ (toBA bs).size := by rw [toBA_size]; exact hbd
  rw [decide_eq_true h1, Bool.true_and,
    toBA_extract_toList bs pos (pos + len) (by omega) hbd, Nat.add_sub_cancel_left]

private theorem utf8_step_ascii {bs : List UInt8} {i e : Nat}
    (hlt : i < e) (hbd : e ≤ bs.length) (hb0 : (bs[i]'(by omega)).toNat < 128) :
    utf8ValidList ((bs.drop i).take (e - i)) =
      utf8ValidList ((bs.drop (i + 1)).take (e - (i + 1))) := by
  rw [slice_cons_eq hlt hbd]; conv => lhs; unfold utf8ValidList
  simp [hb0]

private theorem utf8_step_2byte_ok {bs : List UInt8} {i e : Nat}
    (hlt : i + 1 < e) (hbd : e ≤ bs.length)
    (hb0 : 194 ≤ (bs[i]'(by omega)).toNat ∧ (bs[i]'(by omega)).toNat ≤ 223)
    (hc1 : isUtf8Cont (bs[i + 1]'(by omega)) = true) :
    utf8ValidList ((bs.drop i).take (e - i)) =
      utf8ValidList ((bs.drop (i + 2)).take (e - (i + 2))) := by
  rw [slice_cons_eq (by omega) hbd, slice_cons_eq hlt hbd,
    show i + 1 + 1 = i + 2 by omega]
  conv => lhs; unfold utf8ValidList
  simp [show ¬ ((bs[i]'(by omega)).toNat < 128) by omega, hb0, hc1]

private theorem utf8_step_3byte_ok {bs : List UInt8} {i e : Nat}
    (hlt : i + 2 < e) (hbd : e ≤ bs.length)
    (hb0 : 224 ≤ (bs[i]'(by omega)).toNat ∧ (bs[i]'(by omega)).toNat ≤ 239)
    (hc1 : isUtf8Cont (bs[i + 1]'(by omega)) = true)
    (hc2 : isUtf8Cont (bs[i + 2]'(by omega)) = true)
    (hnoE0 : ¬ ((bs[i]'(by omega)).toNat = 0xE0 ∧ (bs[i + 1]'(by omega)).toNat < 0xA0))
    (hnoED : ¬ ((bs[i]'(by omega)).toNat = 0xED ∧ 0xA0 ≤ (bs[i + 1]'(by omega)).toNat)) :
    utf8ValidList ((bs.drop i).take (e - i)) =
      utf8ValidList ((bs.drop (i + 3)).take (e - (i + 3))) := by
  rw [slice_cons_eq (by omega) hbd, slice_cons_eq (by omega) hbd,
    show i + 1 + 1 = i + 2 by omega, slice_cons_eq hlt hbd,
    show i + 2 + 1 = i + 3 by omega]
  conv => lhs; unfold utf8ValidList
  simp [show ¬ ((bs[i]'(by omega)).toNat < 128) by omega,
    show ¬ (194 ≤ (bs[i]'(by omega)).toNat ∧ (bs[i]'(by omega)).toNat ≤ 223) by omega,
    hb0, hc1, hc2, hnoE0, hnoED]

private theorem utf8_step_4byte_ok {bs : List UInt8} {i e : Nat}
    (hlt : i + 3 < e) (hbd : e ≤ bs.length)
    (hb0 : 240 ≤ (bs[i]'(by omega)).toNat ∧ (bs[i]'(by omega)).toNat ≤ 244)
    (hc1 : isUtf8Cont (bs[i + 1]'(by omega)) = true)
    (hc2 : isUtf8Cont (bs[i + 2]'(by omega)) = true)
    (hc3 : isUtf8Cont (bs[i + 3]'(by omega)) = true)
    (hnoF0 : ¬ ((bs[i]'(by omega)).toNat = 0xF0 ∧ (bs[i + 1]'(by omega)).toNat < 0x90))
    (hnoF4 : ¬ ((bs[i]'(by omega)).toNat = 0xF4 ∧ 0x90 ≤ (bs[i + 1]'(by omega)).toNat)) :
    utf8ValidList ((bs.drop i).take (e - i)) =
      utf8ValidList ((bs.drop (i + 4)).take (e - (i + 4))) := by
  rw [slice_cons_eq (by omega) hbd, slice_cons_eq (by omega) hbd,
    show i + 1 + 1 = i + 2 by omega, slice_cons_eq (by omega) hbd,
    show i + 2 + 1 = i + 3 by omega, slice_cons_eq hlt hbd,
    show i + 3 + 1 = i + 4 by omega]
  conv => lhs; unfold utf8ValidList
  simp [show ¬ ((bs[i]'(by omega)).toNat < 128) by omega,
    show ¬ (194 ≤ (bs[i]'(by omega)).toNat ∧ (bs[i]'(by omega)).toNat ≤ 223) by omega,
    show ¬ (224 ≤ (bs[i]'(by omega)).toNat ∧ (bs[i]'(by omega)).toNat ≤ 239) by omega,
    hb0, hc1, hc2, hc3, hnoF0, hnoF4]

theorem bare_utf8_valid_wp (Γ : Env) :
    ∀ xs m Q X, utf8ValidSpec xs m Q X → Func.wp Γ bare_utf8_valid_body xs m Q X := by
  rintro ⟨buf, pos, len, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hbd, hfit, hQ⟩
  rw [utf8ValidSlice_eq_list hbd] at hQ
  have h64 : bs.length ≤ 2 ^ 64 := by omega
  have hend : (pos + len).toNat = pos.toNat + len.toNat := by bv_omega
  unfold Func.wp bare_utf8_valid_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml =>
          ml = mem ∧
          pos.toNat ≤ i.toNat ∧ i.toNat ≤ pos.toNat + len.toNat ∧
          utf8ValidList ((bs.drop pos.toNat).take len.toNat) =
            utf8ValidList ((bs.drop i.toNat).take (pos.toNat + len.toNat - i.toNat)))
        (fun (i, ()) _ => pos.toNat + len.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.le_refl _, by omega, by simp⟩
      · rcases hinv with ⟨rfl, hi1, hi2, hEq⟩
        wp_unfold
        refine ⟨fun hlt => ?_, fun hge => ?_⟩
        · have hilt : i.toNat < pos.toNat + len.toNat := by
            simp only [BitVec.ult, hend] at hlt; exact of_decide_eq_true hlt
          have hsub : (pos + len - i).toNat = pos.toNat + len.toNat - i.toNat := by bv_omega
          refine load_bytes_step buf i.toNat (by omega) h64 hm (by bv_omega) ?_
          have hfail : utf8ValidList ((bs.drop pos.toNat).take len.toNat) = false →
              Q (0#64, ()) ml := fun hf => by simpa [hf] using hQ
          rintro ⟨J0, ⟨⟩⟩ ⟨hJ0, ⟨⟩⟩
          wp_unfold
          refine ⟨fun hasc => ?_, fun hnasc => ?_⟩
          · -- 1-byte ASCII
            have hlt128 : (bs[i.toNat]'(by omega)).toNat < 128 := by
              simp only [BitVec.ult, zext8_ofNat_toNat] at hasc; exact of_decide_eq_true hasc
            have hi1' : (i + 1).toNat = i.toNat + 1 := by bv_omega
            refine hJ0 (i + 1, ()) ml ?_
            wp_unfold
            refine ih (i + 1, ()) ml (by dsimp only; rw [hi1']; omega)
              ⟨rfl, by omega, by omega, ?_⟩
            rw [hi1', hEq, utf8_step_ascii hilt hbd hlt128]
          · have hge128 : ¬ ((bs[i.toNat]'(by omega)).toNat < 128) := by
              simp only [BitVec.ult, zext8_ofNat_toNat] at hnasc; exact of_decide_eq_false hnasc
            rintro ⟨J1j, ⟨⟩⟩ ⟨hJ1j, ⟨⟩⟩
            have hStepJ1j : ∀ i' : BitVec 64,
                i'.toNat > i.toNat → i'.toNat ≤ pos.toNat + len.toNat →
                utf8ValidList ((bs.drop pos.toNat).take len.toNat) =
                  utf8ValidList ((bs.drop i'.toNat).take (pos.toNat + len.toNat - i'.toNat)) →
                J1j (i', ()) ml := fun i' hgt hle hEq' => by
              refine hJ1j (i', ()) ml ?_; wp_unfold
              refine hJ0 (i', ()) ml ?_; wp_unfold
              exact ih (i', ()) ml (by dsimp only; omega) ⟨rfl, by omega, hle, hEq'⟩
            wp_unfold
            rintro ⟨J1, ⟨⟩⟩ ⟨hJ1, ⟨⟩⟩
            have hNot2 : ¬ (194 ≤ (bs[i.toNat]'(by omega)).toNat ∧
                (bs[i.toNat]'(by omega)).toNat ≤ 223) → J1 () ml := fun hn2 => by
              refine hJ1 () ml ?_
              wp_unfold
              rintro ⟨J2j, ⟨⟩⟩ ⟨hJ2j, ⟨⟩⟩
              have hStepJ2j : ∀ i' : BitVec 64,
                  i'.toNat > i.toNat → i'.toNat ≤ pos.toNat + len.toNat →
                  utf8ValidList ((bs.drop pos.toNat).take len.toNat) =
                    utf8ValidList ((bs.drop i'.toNat).take (pos.toNat + len.toNat - i'.toNat)) →
                  J2j (i', ()) ml := fun i' hgt hle hEq' => by
                refine hJ2j (i', ()) ml ?_; wp_unfold
                exact hStepJ1j i' hgt hle hEq'
              wp_unfold
              rintro ⟨J2, ⟨⟩⟩ ⟨hJ2, ⟨⟩⟩
              have hNot3 : ¬ (224 ≤ (bs[i.toNat]'(by omega)).toNat ∧
                  (bs[i.toNat]'(by omega)).toNat ≤ 239) → J2 () ml := fun hn3 => by
                refine hJ2 () ml ?_
                wp_unfold
                have hNot4 : ¬ (240 ≤ (bs[i.toNat]'(by omega)).toNat ∧
                    (bs[i.toNat]'(by omega)).toNat ≤ 244) → Q (0#64, ()) ml := fun hn4 => by
                  apply hfail; rw [hEq, slice_cons_eq hilt hbd]
                  unfold utf8ValidList; simp [hge128, hn2, hn3, hn4]
                refine ⟨fun h4lo => ?_, fun hn4lo => hNot4 (by
                  simp only [BitVec.ule, zext8_ofNat_toNat] at hn4lo
                  have := of_decide_eq_false hn4lo; bv_omega)⟩
                have hb4lo : 240 ≤ (bs[i.toNat]'(by omega)).toNat := by
                  simp only [BitVec.ule, zext8_ofNat_toNat] at h4lo
                  have := of_decide_eq_true h4lo; bv_omega
                refine ⟨fun h4hi => ?_, fun hn4hi => hNot4 (by
                  simp only [BitVec.ule, zext8_ofNat_toNat] at hn4hi
                  have := of_decide_eq_false hn4hi; bv_omega)⟩
                have hb4hi : (bs[i.toNat]'(by omega)).toNat ≤ 244 := by
                  simp only [BitVec.ule, zext8_ofNat_toNat] at h4hi
                  have := of_decide_eq_true h4hi; bv_omega
                refine ⟨fun htr => ?_, fun hntr => ?_⟩
                · have hrem : pos.toNat + len.toNat - i.toNat < 4 := by
                    simp only [BitVec.ult, hsub] at htr
                    have := of_decide_eq_true htr; bv_omega
                  apply hfail; rw [hEq, slice_cons_eq hilt hbd]; unfold utf8ValidList
                  simp only [hge128, hn2, hn3, hb4lo, hb4hi, ↓reduceIte, and_self]
                  by_cases h1 : pos.toNat + len.toNat - (i.toNat + 1) = 0
                  · simp [h1]
                  · rw [slice_cons_eq (by omega) hbd]
                    by_cases h2 : pos.toNat + len.toNat - (i.toNat + 1 + 1) = 0
                    · simp [h2]
                    · rw [slice_cons_eq (by omega) hbd,
                        show pos.toNat + len.toNat - (i.toNat + 1 + 1 + 1) = 0 by omega]; simp
                · have hilt3 : i.toNat + 3 < pos.toNat + len.toNat := by
                    simp only [BitVec.ult, hsub] at hntr
                    have := of_decide_eq_false hntr; bv_omega
                  refine load_bytes_step buf (i.toNat + 1) (by omega) h64 hm (by bv_omega) ?_
                  refine load_bytes_step buf (i.toNat + 2) (by omega) h64 hm (by bv_omega) ?_
                  refine load_bytes_step buf (i.toNat + 3) (by omega) h64 hm (by bv_omega) ?_
                  refine ⟨fun hbad1 => ?_, fun hok1 => ?_⟩
                  · have hc1 : isUtf8Cont (bs[i.toNat + 1]'(by omega)) = false := by
                      rw [← isUtf8Cont_eq_of_bv64]; exact beq_false_of_ne hbad1
                    apply hfail
                    rw [hEq, slice_cons_eq (by omega) hbd, slice_cons_eq (by omega) hbd,
                      show i.toNat + 1 + 1 = i.toNat + 2 by omega, slice_cons_eq (by omega) hbd,
                      show i.toNat + 2 + 1 = i.toNat + 3 by omega, slice_cons_eq hilt3 hbd]
                    unfold utf8ValidList; simp [hge128, hn2, hn3, hb4lo, hb4hi, hc1]
                  · have hc1 : isUtf8Cont (bs[i.toNat + 1]'(by omega)) = true := by
                      rw [← isUtf8Cont_eq_of_bv64, beq_iff_eq]; exact hok1
                    refine ⟨fun hbad2 => ?_, fun hok2 => ?_⟩
                    · have hc2 : isUtf8Cont (bs[i.toNat + 2]'(by omega)) = false := by
                        rw [← isUtf8Cont_eq_of_bv64]; exact beq_false_of_ne hbad2
                      apply hfail
                      rw [hEq, slice_cons_eq (by omega) hbd, slice_cons_eq (by omega) hbd,
                        show i.toNat + 1 + 1 = i.toNat + 2 by omega, slice_cons_eq (by omega) hbd,
                        show i.toNat + 2 + 1 = i.toNat + 3 by omega, slice_cons_eq hilt3 hbd]
                      unfold utf8ValidList; simp [hge128, hn2, hn3, hb4lo, hb4hi, hc1, hc2]
                    · have hc2 : isUtf8Cont (bs[i.toNat + 2]'(by omega)) = true := by
                        rw [← isUtf8Cont_eq_of_bv64, beq_iff_eq]; exact hok2
                      refine ⟨fun hbad3 => ?_, fun hok3 => ?_⟩
                      · have hc3 : isUtf8Cont (bs[i.toNat + 3]'(by omega)) = false := by
                          rw [← isUtf8Cont_eq_of_bv64]; exact beq_false_of_ne hbad3
                        apply hfail
                        rw [hEq, slice_cons_eq (by omega) hbd, slice_cons_eq (by omega) hbd,
                          show i.toNat + 1 + 1 = i.toNat + 2 by omega, slice_cons_eq (by omega) hbd,
                          show i.toNat + 2 + 1 = i.toNat + 3 by omega, slice_cons_eq hilt3 hbd]
                        unfold utf8ValidList; simp [hge128, hn2, hn3, hb4lo, hb4hi, hc1, hc2, hc3]
                      · have hc3 : isUtf8Cont (bs[i.toNat + 3]'(by omega)) = true := by
                          rw [← isUtf8Cont_eq_of_bv64, beq_iff_eq]; exact hok3
                        rintro ⟨J4a, ⟨⟩⟩ ⟨hJ4a, ⟨⟩⟩
                        have h4a : ¬ ((bs[i.toNat]'(by omega)).toNat = 0xF0 ∧
                            (bs[i.toNat + 1]'(by omega)).toNat < 0x90) →
                            J4a () ml := fun hnoF0 => by
                          refine hJ4a () ml ?_
                          wp_unfold
                          rintro ⟨J4b, ⟨⟩⟩ ⟨hJ4b, ⟨⟩⟩
                          have h4b : ¬ ((bs[i.toNat]'(by omega)).toNat = 0xF4 ∧
                              0x90 ≤ (bs[i.toNat + 1]'(by omega)).toNat) →
                              J4b () ml := fun hnoF4 => by
                            refine hJ4b () ml ?_
                            wp_unfold
                            have hi4' : (i + 4).toNat = i.toNat + 4 := by bv_omega
                            exact hStepJ2j (i + 4) (by omega) (by omega) (by
                              rw [hi4', hEq, utf8_step_4byte_ok hilt3 hbd ⟨hb4lo, hb4hi⟩
                                hc1 hc2 hc3 hnoF0 hnoF4])
                          wp_unfold
                          refine ⟨fun hF4 => ⟨fun hb1ge => ?_, fun hb1lt => h4b (by
                            simp only [BitVec.ule, zext8_ofNat_toNat] at hb1lt
                            have := of_decide_eq_false hb1lt; bv_omega)⟩, fun hneF4 => h4b (fun h =>
                              hneF4 (BitVec.eq_of_toNat_eq (by rw [zext8_ofNat_toNat, h.1]; rfl)))⟩
                          have h0eq : (bs[i.toNat]'(by omega)).toNat = 0xF4 := by
                            have := congrArg BitVec.toNat hF4
                            rw [zext8_ofNat_toNat] at this; exact this
                          have h1ge : 0x90 ≤ (bs[i.toNat + 1]'(by omega)).toNat := by
                            simp only [BitVec.ule, zext8_ofNat_toNat] at hb1ge
                            have := of_decide_eq_true hb1ge; bv_omega
                          apply hfail
                          rw [hEq, slice_cons_eq (by omega) hbd, slice_cons_eq (by omega) hbd,
                            show i.toNat + 1 + 1 = i.toNat + 2 by omega,
                            slice_cons_eq (by omega) hbd,
                            show i.toNat + 2 + 1 = i.toNat + 3 by omega, slice_cons_eq hilt3 hbd]
                          unfold utf8ValidList; simp [h0eq, h1ge]
                        wp_unfold
                        refine ⟨fun hF0 => ⟨fun hb1lt => ?_, fun hb1ge => h4a (by
                          simp only [BitVec.ult, zext8_ofNat_toNat] at hb1ge
                          have := of_decide_eq_false hb1ge; bv_omega)⟩, fun hneF0 => h4a (fun h =>
                            hneF0 (BitVec.eq_of_toNat_eq (by rw [zext8_ofNat_toNat, h.1]; rfl)))⟩
                        have h0eq : (bs[i.toNat]'(by omega)).toNat = 0xF0 := by
                          have := congrArg BitVec.toNat hF0
                          rw [zext8_ofNat_toNat] at this; exact this
                        have h1lt : (bs[i.toNat + 1]'(by omega)).toNat < 0x90 := by
                          simp only [BitVec.ult, zext8_ofNat_toNat] at hb1lt
                          have := of_decide_eq_true hb1lt; bv_omega
                        apply hfail
                        rw [hEq, slice_cons_eq (by omega) hbd, slice_cons_eq (by omega) hbd,
                          show i.toNat + 1 + 1 = i.toNat + 2 by omega, slice_cons_eq (by omega) hbd,
                          show i.toNat + 2 + 1 = i.toNat + 3 by omega, slice_cons_eq hilt3 hbd]
                        unfold utf8ValidList; simp [h0eq, h1lt]
              wp_unfold
              refine ⟨fun h3lo => ?_, fun hn3lo => hNot3 (by
                simp only [BitVec.ule, zext8_ofNat_toNat] at hn3lo
                have := of_decide_eq_false hn3lo; bv_omega)⟩
              have hb3lo : 224 ≤ (bs[i.toNat]'(by omega)).toNat := by
                simp only [BitVec.ule, zext8_ofNat_toNat] at h3lo
                have := of_decide_eq_true h3lo; bv_omega
              refine ⟨fun h3hi => ?_, fun hn3hi => hNot3 (by
                simp only [BitVec.ule, zext8_ofNat_toNat] at hn3hi
                have := of_decide_eq_false hn3hi; bv_omega)⟩
              have hb3hi : (bs[i.toNat]'(by omega)).toNat ≤ 239 := by
                simp only [BitVec.ule, zext8_ofNat_toNat] at h3hi
                have := of_decide_eq_true h3hi; bv_omega
              refine ⟨fun htr => ?_, fun hntr => ?_⟩
              · have hrem : pos.toNat + len.toNat - i.toNat < 3 := by
                  simp only [BitVec.ult, hsub] at htr
                  have := of_decide_eq_true htr; bv_omega
                apply hfail; rw [hEq, slice_cons_eq hilt hbd]; unfold utf8ValidList
                simp only [hge128, hn2, hb3lo, hb3hi, ↓reduceIte, and_self]
                by_cases h1 : pos.toNat + len.toNat - (i.toNat + 1) = 0
                · simp [h1]
                · rw [slice_cons_eq (by omega) hbd,
                    show pos.toNat + len.toNat - (i.toNat + 1 + 1) = 0 by omega]; simp
              · have hilt2 : i.toNat + 2 < pos.toNat + len.toNat := by
                  simp only [BitVec.ult, hsub] at hntr
                  have := of_decide_eq_false hntr; bv_omega
                refine load_bytes_step buf (i.toNat + 1) (by omega) h64 hm (by bv_omega) ?_
                refine load_bytes_step buf (i.toNat + 2) (by omega) h64 hm (by bv_omega) ?_
                refine ⟨fun hbad1 => ?_, fun hok1 => ?_⟩
                · have hc1 : isUtf8Cont (bs[i.toNat + 1]'(by omega)) = false := by
                    rw [← isUtf8Cont_eq_of_bv64]; exact beq_false_of_ne hbad1
                  apply hfail
                  rw [hEq, slice_cons_eq (by omega) hbd, slice_cons_eq (by omega) hbd,
                    show i.toNat + 1 + 1 = i.toNat + 2 by omega, slice_cons_eq hilt2 hbd]
                  unfold utf8ValidList; simp [hge128, hn2, hb3lo, hb3hi, hc1]
                · have hc1 : isUtf8Cont (bs[i.toNat + 1]'(by omega)) = true := by
                    rw [← isUtf8Cont_eq_of_bv64, beq_iff_eq]; exact hok1
                  refine ⟨fun hbad2 => ?_, fun hok2 => ?_⟩
                  · have hc2 : isUtf8Cont (bs[i.toNat + 2]'(by omega)) = false := by
                      rw [← isUtf8Cont_eq_of_bv64]; exact beq_false_of_ne hbad2
                    apply hfail
                    rw [hEq, slice_cons_eq (by omega) hbd, slice_cons_eq (by omega) hbd,
                      show i.toNat + 1 + 1 = i.toNat + 2 by omega, slice_cons_eq hilt2 hbd]
                    unfold utf8ValidList; simp [hge128, hn2, hb3lo, hb3hi, hc1, hc2]
                  · have hc2 : isUtf8Cont (bs[i.toNat + 2]'(by omega)) = true := by
                      rw [← isUtf8Cont_eq_of_bv64, beq_iff_eq]; exact hok2
                    rintro ⟨J3a, ⟨⟩⟩ ⟨hJ3a, ⟨⟩⟩
                    have h3a : ¬ ((bs[i.toNat]'(by omega)).toNat = 0xE0 ∧
                        (bs[i.toNat + 1]'(by omega)).toNat < 0xA0) → J3a () ml := fun hnoE0 => by
                      refine hJ3a () ml ?_
                      wp_unfold
                      rintro ⟨J3b, ⟨⟩⟩ ⟨hJ3b, ⟨⟩⟩
                      have h3b : ¬ ((bs[i.toNat]'(by omega)).toNat = 0xED ∧
                          0xA0 ≤ (bs[i.toNat + 1]'(by omega)).toNat) → J3b () ml := fun hnoED => by
                        refine hJ3b () ml ?_
                        wp_unfold
                        have hi3' : (i + 3).toNat = i.toNat + 3 := by bv_omega
                        exact hStepJ2j (i + 3) (by omega) (by omega) (by
                          rw [hi3', hEq,
                            utf8_step_3byte_ok hilt2 hbd ⟨hb3lo, hb3hi⟩ hc1 hc2 hnoE0 hnoED])
                      wp_unfold
                      refine ⟨fun hED => ⟨fun hb1ge => ?_, fun hb1lt => h3b (by
                        simp only [BitVec.ule, zext8_ofNat_toNat] at hb1lt
                        have := of_decide_eq_false hb1lt; bv_omega)⟩, fun hneED => h3b (fun h =>
                          hneED (BitVec.eq_of_toNat_eq (by rw [zext8_ofNat_toNat, h.1]; rfl)))⟩
                      have h0eq : (bs[i.toNat]'(by omega)).toNat = 0xED := by
                        have := congrArg BitVec.toNat hED
                        rw [zext8_ofNat_toNat] at this; exact this
                      have h1ge : 0xA0 ≤ (bs[i.toNat + 1]'(by omega)).toNat := by
                        simp only [BitVec.ule, zext8_ofNat_toNat] at hb1ge
                        have := of_decide_eq_true hb1ge; bv_omega
                      apply hfail
                      rw [hEq, slice_cons_eq (by omega) hbd, slice_cons_eq (by omega) hbd,
                        show i.toNat + 1 + 1 = i.toNat + 2 by omega, slice_cons_eq hilt2 hbd]
                      unfold utf8ValidList; simp [h0eq, h1ge]
                    wp_unfold
                    refine ⟨fun hE0 => ⟨fun hb1lt => ?_, fun hb1ge => h3a (by
                      simp only [BitVec.ult, zext8_ofNat_toNat] at hb1ge
                      have := of_decide_eq_false hb1ge; bv_omega)⟩, fun hneE0 => h3a (fun h =>
                        hneE0 (BitVec.eq_of_toNat_eq (by rw [zext8_ofNat_toNat, h.1]; rfl)))⟩
                    have h0eq : (bs[i.toNat]'(by omega)).toNat = 0xE0 := by
                      have := congrArg BitVec.toNat hE0
                      rw [zext8_ofNat_toNat] at this; exact this
                    have h1lt : (bs[i.toNat + 1]'(by omega)).toNat < 0xA0 := by
                      simp only [BitVec.ult, zext8_ofNat_toNat] at hb1lt
                      have := of_decide_eq_true hb1lt; bv_omega
                    apply hfail
                    rw [hEq, slice_cons_eq (by omega) hbd, slice_cons_eq (by omega) hbd,
                      show i.toNat + 1 + 1 = i.toNat + 2 by omega, slice_cons_eq hilt2 hbd]
                    unfold utf8ValidList; simp [h0eq, h1lt]
            wp_unfold
            refine ⟨fun h2lo => ?_, fun hn2lo => hNot2 (by
              simp only [BitVec.ule, zext8_ofNat_toNat] at hn2lo
              have := of_decide_eq_false hn2lo; bv_omega)⟩
            have hb2lo : 194 ≤ (bs[i.toNat]'(by omega)).toNat := by
              simp only [BitVec.ule, zext8_ofNat_toNat] at h2lo
              have := of_decide_eq_true h2lo; bv_omega
            refine ⟨fun h2hi => ?_, fun hn2hi => hNot2 (by
              simp only [BitVec.ule, zext8_ofNat_toNat] at hn2hi
              have := of_decide_eq_false hn2hi; bv_omega)⟩
            have hb2hi : (bs[i.toNat]'(by omega)).toNat ≤ 223 := by
              simp only [BitVec.ule, zext8_ofNat_toNat] at h2hi
              have := of_decide_eq_true h2hi; bv_omega
            refine ⟨fun htr => ?_, fun hntr => ?_⟩
            · have hrem : pos.toNat + len.toNat - i.toNat < 2 := by
                simp only [BitVec.ult, hsub] at htr
                have := of_decide_eq_true htr; bv_omega
              apply hfail; rw [hEq, slice_cons_eq hilt hbd,
                show pos.toNat + len.toNat - (i.toNat + 1) = 0 by omega, List.take_zero]
              unfold utf8ValidList; simp [hge128, hb2lo, hb2hi]
            · have hilt1 : i.toNat + 1 < pos.toNat + len.toNat := by
                simp only [BitVec.ult, hsub] at hntr
                have := of_decide_eq_false hntr; bv_omega
              refine load_bytes_step buf (i.toNat + 1) (by omega) h64 hm (by bv_omega) ?_
              refine ⟨fun hbad => ?_, fun hok => ?_⟩
              · have hc1 : isUtf8Cont (bs[i.toNat + 1]'(by omega)) = false := by
                  rw [← isUtf8Cont_eq_of_bv64]; exact beq_false_of_ne hbad
                apply hfail; rw [hEq, slice_cons_eq hilt hbd, slice_cons_eq hilt1 hbd]
                unfold utf8ValidList; simp [hge128, hb2lo, hb2hi, hc1]
              · have hc1 : isUtf8Cont (bs[i.toNat + 1]'(by omega)) = true := by
                  rw [← isUtf8Cont_eq_of_bv64, beq_iff_eq]; exact hok
                have hi2' : (i + 2).toNat = i.toNat + 2 := by bv_omega
                exact hStepJ1j (i + 2) (by omega) (by omega) (by
                  rw [hi2', hEq, utf8_step_2byte_ok hilt1 hbd ⟨hb2lo, hb2hi⟩ hc1])
        · -- i >= end: finished, valid!
          have hieq : i.toNat = pos.toNat + len.toNat := by
            simp only [BitVec.ult, hend] at hge
            have := of_decide_eq_false hge; omega
          have hv : utf8ValidList ((bs.drop pos.toNat).take len.toNat) = true := by
            rw [hEq, hieq, Nat.sub_self, List.take_zero]; rfl
          dsimp only [vals]; simpa [hv] using hQ

/-! ## 6. Byte Copy & Fixed-LE Writer (`bare_copy_bytes_wp`, `bare_write_fixed_le_wp`) -/

theorem bare_copy_bytes_wp (Γ : Env) :
    ∀ xs m Q X, copyBytesSpec xs m Q X → Func.wp Γ bare_copy_bytes_body xs m Q X := by
  rintro ⟨src, soff, dst, doff, n, ⟨⟩⟩ mem Q X ⟨sbs, dbs, R, hm, hsbd, hdbd, hsfit, hdfit, hQ⟩
  unfold Func.wp bare_copy_bytes_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => ∃ dbs' : List UInt8,
          dbs'.length = dbs.length ∧
          i.toNat ≤ n.toNat ∧
          dbs'.take doff.toNat = dbs.take doff.toNat ∧
          (dbs'.drop doff.toNat).take i.toNat = (sbs.drop soff.toNat).take i.toNat ∧
          (bytes src sbs ⋆ bytes dst dbs' ⋆ R) ml)
        (fun (i, ()) _ => n.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨dbs, rfl, Nat.zero_le _, rfl, by simp, hm⟩
      · rcases hinv with ⟨dbs', hd'l, hile, hpre, hcop, hml⟩
        sym =>
          fsteps
          · tactic => bv_omega
          · tactic =>
              rename_i _ ld _ pk hpk hpkLen _
              have hilt : i.toNat < n.toNat := by bv_omega
              have hsi : (soff + i).toNat = soff.toNat + i.toNat := by bv_omega
              have hdi : (doff + i).toNat = doff.toNat + i.toNat := by bv_omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              have hbEq : Int.toBytes 1 ld.toInt = [sbs[soff.toNat + i.toNat]'(by omega)] := by
                have hld : ld = BitVec.ofNat 8 (sbs[(soff + i).toNat]'(by omega)).toNat :=
                  bv8_ofInt_ofBytes_take1_drop (by omega)
                rw [hld, int_toBytes1_bv8, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (sbs[(soff + i).toNat]'(by omega)).toNat_lt,
                  UInt8.ofNat_toNat]
                simp [hsi]
              have hpkSet : pk = dbs'.set (doff.toNat + i.toNat)
                  (sbs[soff.toNat + i.toNat]'(by omega)) := by
                rw [hpk, hbEq, hdi, bytes_set_splice (by omega)]
              refine ⟨pk, by rw [hpkLen, hd'l], by omega, ?_, ?_, by framecalc⟩
              · rw [hpkSet, ← hpre]; apply List.ext_getElem
                · simp [hd'l]
                · intro j hj1 hj2
                  simp only [List.length_take] at hj1
                  simp only [List.getElem_take,
                    List.getElem_set_ne (by omega : doff.toNat + i.toNat ≠ j)]
              · rw [hpkSet, hi1]; apply List.ext_getElem
                · simp [List.length_take, List.length_drop, hd'l]; omega
                · intro j hj1 hj2
                  simp only [List.getElem_take, List.getElem_drop]
                  by_cases hj : j < i.toNat
                  · rw [List.getElem_set_ne (by omega : doff.toNat + i.toNat ≠ doff.toNat + j)]
                    have hcg := congrArg (fun xs : List UInt8 => xs[j]?) hcop
                    simp only [List.getElem?_take_of_lt hj, List.getElem?_drop,
                      List.getElem?_eq_getElem (by omega : doff.toNat + j < dbs'.length),
                      List.getElem?_eq_getElem (by omega : soff.toNat + j < sbs.length),
                      Option.some.injEq] at hcg
                    exact hcg
                  · have hjeq : j = i.toNat := by
                      simp [List.length_take, List.length_drop] at hj1; omega
                    subst hjeq; simp
          · tactic =>
              have hieq : i.toNat = n.toNat := by bv_omega
              have hret : doff + n = BitVec.ofNat 64 (doff.toNat + n.toNat) := by
                apply BitVec.eq_of_toNat_eq; bv_omega
              rw [hret]
              exact hQ dbs' ml hd'l hpre (hieq ▸ hcop) hml

private theorem encodeFixedLENat_getElem :
    ∀ (k v i : Nat) (hi : i < k),
      (encodeFixedLENat k v)[i]'(by rw [encodeFixedLENat_length]; exact hi) =
        UInt8.ofNat ((v / 256 ^ i) % 256)
  | 0, _, _, hi => by omega
  | k + 1, v, 0, _ => by simp [encodeFixedLENat]
  | k + 1, v, i + 1, hi => by
    simp only [encodeFixedLENat, List.getElem_cons_succ,
      encodeFixedLENat_getElem k (v / 256) i (by omega), Nat.div_div_eq_div_mul,
      Nat.pow_succ, Nat.mul_comm]

theorem bare_write_fixed_le_wp (Γ : Env) :
    ∀ xs m Q X, writeFixedLeSpec xs m Q X → Func.wp Γ bare_write_fixed_le_body xs m Q X := by
  rintro ⟨out, pos, cap, k, val, ⟨⟩⟩ mem Q X ⟨obs, R, hm, hcap, hposLe, hfit, hk1248, hQ⟩
  have hkLe : k.toNat ≤ 8 := by rcases hk1248 with h | h | h | h <;> omega
  unfold Func.wp bare_write_fixed_le_body
  by_cases hfits : pos.toNat + k.toNat ≤ obs.length
  · simp only [hfits, ↓reduceIte] at hQ
    sym =>
      fsteps_nogrp
      ftactic =>
          refine wp_loop_inv (ts := [i64, i64])
            (fun (i, v, ()) ml => ∃ obs' : List UInt8,
              obs'.length = obs.length ∧
              i.toNat ≤ k.toNat ∧
              v.toNat = val.toNat / 256 ^ i.toNat ∧
              obs'.take pos.toNat = obs.take pos.toNat ∧
              (∀ j, j < i.toNat →
                obs'[pos.toNat + j]? = some (UInt8.ofNat ((val.toNat / 256 ^ j) % 256))) ∧
              (bytes out obs' ⋆ R) ml)
            (fun (i, _, ()) _ => k.toNat - i.toNat)
            (fun J hJ => ?_) (fun J (i, v, ()) ml hinv ih => ?_)
          · sym =>
              fsteps
              tactic =>
                exact ⟨obs, rfl, Nat.zero_le _, by simp, rfl, fun _ hj => by simp at hj, hm⟩
          · rcases hinv with ⟨obs', ho'l, hile, hvEq, hpre, hbytes, hml⟩
            sym =>
              fsteps
              · tactic => bv_omega
              · tactic =>
                  rename_i _ _ pk hpk hpkLen _
                  have hilt : i.toNat < k.toNat := by bv_omega
                  have hpi : (pos + i).toNat = pos.toNat + i.toNat := by bv_omega
                  have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                  have hv8 : (v >>> (8 : Nat)).toNat = val.toNat / 256 ^ (i.toNat + 1) := by
                    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hvEq,
                      show (2 : Nat) ^ 8 = 256 by decide, Nat.div_div_eq_div_mul, Nat.pow_succ]
                  have hbEq : Int.toBytes 1 (BitVec.setWidth 8 (v &&& 255#64)).toInt =
                      [UInt8.ofNat ((val.toNat / 256 ^ i.toNat) % 256)] := by
                    rw [int_toBytes1_bv8]; congr 2
                    have hmod : (v &&& 255#64).toNat = v.toNat % 256 := by
                      rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
                        Nat.and_two_pow_sub_one_eq_mod]
                    rw [BitVec.toNat_setWidth, hmod, hvEq,
                      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
                  have hpkSet : pk = obs'.set (pos.toNat + i.toNat)
                      (UInt8.ofNat ((val.toNat / 256 ^ i.toNat) % 256)) := by
                    rw [hpk, hbEq, hpi, bytes_set_splice (by omega)]
                  refine ⟨pk, by rw [hpkLen, ho'l], by omega, by rw [hi1]; exact hv8, ?_, ?_,
                    by framecalc⟩
                  · rw [hpkSet, ← hpre]; apply List.ext_getElem
                    · simp [ho'l]
                    · intro j hj1 hj2
                      simp only [List.length_take] at hj1
                      simp only [List.getElem_take,
                        List.getElem_set_ne (by omega : pos.toNat + i.toNat ≠ j)]
                  · intro j hj
                    rw [hi1] at hj
                    rw [hpkSet]
                    by_cases hjeq : j = i.toNat
                    · subst hjeq
                      rw [List.getElem?_set_self (by omega)]
                    · rw [List.getElem?_set_ne (by omega : pos.toNat + i.toNat ≠ pos.toNat + j)]
                      exact hbytes j (by omega)
              · tactic =>
                  have hieq : i.toNat = k.toNat := by bv_omega
                  have hret : pos + k = BitVec.ofNat 64 (pos.toNat + k.toNat) := by
                    apply BitVec.eq_of_toNat_eq; bv_omega
                  rw [hret]
                  refine hQ obs' ml ho'l hpre ?_ hml
                  apply List.ext_getElem
                  · simp [encodeFixedLE, List.length_take, List.length_drop, ho'l,
                      encodeFixedLENat_length]; omega
                  · intro j hj1 hj2
                    simp only [List.getElem_take, List.getElem_drop, encodeFixedLE,
                      List.toList_data_toByteArray]
                    have hjl : j < k.toNat := by
                      simp [List.length_take, List.length_drop] at hj1; omega
                    have hbj := hbytes j (by omega)
                    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hbj
                    rw [hbj, encodeFixedLENat_getElem k.toNat (val.toNat % 256 ^ k.toNat) j hjl]
                    congr 1
                    have hdivMod : (val.toNat % 256 ^ k.toNat) / 256 ^ j % 256 =
                        (val.toNat / 256 ^ j) % 256 := by
                      have hpow : 256 ^ k.toNat =
                          256 ^ j * (256 * 256 ^ (k.toNat - j - 1)) := by
                        rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
                      have h1 : val.toNat = val.toNat % 256 ^ k.toNat +
                          256 ^ k.toNat * (val.toNat / 256 ^ k.toNat) :=
                        (Nat.mod_add_div _ _).symm
                      have h2 : val.toNat / 256 ^ j =
                          (val.toNat % 256 ^ k.toNat) / 256 ^ j +
                          256 * (256 ^ (k.toNat - j - 1) * (val.toNat / 256 ^ k.toNat)) := by
                        have h3 : 256 ^ k.toNat * (val.toNat / 256 ^ k.toNat) =
                            256 ^ j * (256 * (256 ^ (k.toNat - j - 1) *
                              (val.toNat / 256 ^ k.toNat))) := by
                          rw [hpow, Nat.mul_assoc, Nat.mul_assoc]
                        have hpos : 0 < 256 ^ j := Nat.pow_pos (by decide)
                        conv => lhs; rw [h1, h3]
                        rw [Nat.add_mul_div_left _ _ hpos]
                      rw [h2, Nat.add_mul_mod_self_left]
                    exact hdivMod.symm
  · simp only [hfits, ↓reduceIte] at hQ
    sym => fsteps

end

end LeanQbe.T.Frontend.Bare.Vm
