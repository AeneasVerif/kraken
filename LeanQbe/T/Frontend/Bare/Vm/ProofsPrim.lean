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
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Frontend.Bare.Vm

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.Bare
open scoped LeanQbe.T.FC

public section

/-! ## 1. Reusable Byte-Array, `toBA`, & `array64` Bridge Lemmas (`<= std3`) -/

theorem toBA_size (bs : List UInt8) : (toBA bs).size = bs.length := rfl

theorem toBA_data_toList (bs : List UInt8) : (toBA bs).data.toList = bs := rfl

theorem toBA_extract_toList (bs : List UInt8) (lo hi : Nat) (hle : lo ≤ hi) (hhi : hi ≤ bs.length) :
    ((toBA bs).extract lo hi).data.toList = (bs.drop lo).take (hi - lo) := by
  apply List.ext_getElem
  · change ((toBA bs).extract lo hi).size = _
    rw [ByteArray.size_extract, toBA_size, List.length_take, List.length_drop]; wnf_omega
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
    | cons _ _ ih =>
      cases k with
      | zero => rfl
      | succ k' => exact ih (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hk)
  rw [hdrop]; apply BitVec.eq_of_toNat_eq
  have hlt := (bs[k]'hk).toNat_lt
  have hfold : Int.ofBytes [bs[k]'hk] = ((bs[k]'hk).toNat : Int) := by
    simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add]
  rw [hfold, BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast]

theorem int_toBytes1_bv8 (v : BitVec 8) :
    Int.toBytes 1 v.toInt = [UInt8.ofNat v.toNat] := by
  have hv := v.isLt
  have htake : v.toInt.take 8 = (v.toNat : Int) := by
    simp only [Int.take, BitVec.toInt_eq_msb_cond]
    cases v.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : (v.toNat : Int) < 2 ^ 8)
    · simp only [↓reduceIte]
      change ((v.toNat : Int) - 256) % 256 = (v.toNat : Int)
      rw [Int.sub_emod_right]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : (v.toNat : Int) < 2 ^ 8)
  rw [← Int.toBytes_emod 1 v.toInt, show 8 * 1 = 8 from rfl, htake]
  simp only [Int.toBytes, Int.take,
    Int.emod_eq_of_lt (Int.natCast_nonneg v.toNat) (by omega : (v.toNat : Int) < 2 ^ 8),
    Int.toNat_natCast]

theorem bytes_set_splice {bs : List UInt8} {k : Nat} {b : UInt8} (hk : k < bs.length) :
    bs.take k ++ [b] ++ bs.drop (k + 1) = bs.set k b := by
  induction bs generalizing k with
  | nil => simp only [List.length_nil, Nat.not_lt_zero] at hk
  | cons x rest ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.set_cons_succ,
        ih (Nat.lt_of_succ_lt_succ hk)]

theorem getD0_set_self (ws : List (BitVec 64)) (k : Nat) (v : BitVec 64) (hk : k < ws.length) :
    (ws.set k v).getD k 0#64 = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hk, Option.getD_some]

theorem getD0_set_ne (ws : List (BitVec 64)) (k j : Nat) (v : BitVec 64) (hne : j ≠ k) :
    (ws.set k v).getD j 0#64 = ws.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

theorem getD0_eq_getElem (ws : List (BitVec 64)) (k : Nat) (hk : k < ws.length) :
    ws.getD k 0#64 = ws[k] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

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
    rw [List.length_append, Int.toBytes_length, ih]; wnf_omega

theorem toBytes8_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8, ← Int.toBytes_emod 8 x]; congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Int.emod_emod _ _
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]

theorem exists_words64 :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 8 * k → ∃ ws : List (BitVec 64), ws.length = k ∧ bytesOf (t := i64) ws = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by wnf_omega)
    subst hnil; exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by wnf_omega
    have hlen1 : (bs.take 8).length = 8 := List.length_take_of_le h8
    have hlen2 : (bs.drop 8).length = 8 * k := by rw [List.length_drop, hlen]; wnf_omega
    obtain ⟨ws, hws, hbw⟩ := exists_words64 k (bs.drop 8) hlen2
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) :: ws,
      by simp only [List.length_cons, hws], ?_⟩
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
  have h1 : 8 * (ws.take k).length ≤ 2 ^ 64 := by rw [List.length_take]; wnf_omega
  have h2 : 8 * (ws.drop k).length ≤ 2 ^ 64 := by rw [List.length_drop]; wnf_omega
  rw [array64_eq_bytes p ws hfit, array64_eq_bytes p (ws.take k) h1,
      array64_eq_bytes _ (ws.drop k) h2]
  have hb : bytesOf (t := i64) ws =
      bytesOf (t := i64) (ws.take k) ++ bytesOf (t := i64) (ws.drop k) := by
    conv => lhs; rw [← List.take_append_drop k ws]
    exact bytesOf64_append _ _
  have hlen : (bytesOf (t := i64) (ws.take k)).length = 8 * k := by
    rw [bytesOf64_length, List.length_take_of_le hk]
  have happ := eq_append_At p (bytesOf (t := i64) (ws.take k)) (bytesOf (t := i64) (ws.drop k))
    (by rw [bytesOf64_length, bytesOf64_length, List.length_take, List.length_drop]; wnf_omega)
  change bytes p (bytesOf (t := i64) ws) =
    (bytes p (bytesOf (t := i64) (ws.take k)) ⋆
      bytes (p + BitVec.ofNat 64 (8 * k)) (bytesOf (t := i64) (ws.drop k)))
  rw [hb, ← hlen]; exact happ

/-! ## 1b. Private `BitVec`/`List`/`UInt8` Diet Helpers -/

private theorem bv64_add_nat_eq (x : BitVec 64) (k : Nat) (h : x.toNat + k < 2 ^ 64) :
    x + BitVec.ofNat 64 k = BitVec.ofNat 64 (x.toNat + k) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left k x.toNat) h)])

private theorem bv64_ptr_toNat (base x : BitVec 64) :
    base + x = base + BitVec.ofNat 64 x.toNat :=
  congrArg (base + ·)
    (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]))

private theorem bv64_ptr_add_ofNat (base x : BitVec 64) (k : Nat) (h : x.toNat + k < 2 ^ 64) :
    base + (x + BitVec.ofNat 64 k) = base + BitVec.ofNat 64 (x.toNat + k) :=
  congrArg (base + ·) (bv64_add_nat_eq x k h)

private theorem bv64_add_bv_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

private theorem nat_lt_of_bv64_ult {a b : BitVec 64} (h : BitVec.ult a b = true) :
    a.toNat < b.toNat :=
  of_decide_eq_true h

private theorem nat_le_of_bv64_ult_false {a b : BitVec 64} (h : BitVec.ult a b = false) :
    b.toNat ≤ a.toNat :=
  Nat.le_of_not_lt (of_decide_eq_false h)

private theorem nat_le_of_bv64_ule {a b : BitVec 64} (h : BitVec.ule a b = true) :
    a.toNat ≤ b.toNat :=
  of_decide_eq_true h

private theorem nat_lt_of_bv64_ule_false {a b : BitVec 64} (h : BitVec.ule a b = false) :
    b.toNat < a.toNat :=
  Nat.lt_of_not_le (of_decide_eq_false h)

private theorem toBytes1_setWidth8 (x : BitVec 64) :
    Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [UInt8.ofNat (x.toNat % 256)] := by
  rw [int_toBytes1_bv8, BitVec.toNat_setWidth]

private theorem toBytes1_ofNat8 (b : UInt8) :
    Int.toBytes 1 (BitVec.ofNat 8 b.toNat).toInt = [b] := by
  rw [int_toBytes1_bv8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.toNat_lt, UInt8.ofNat_toNat]

private theorem list_take_set_of_le {α : Type} (xs : List α) {k pos : Nat} (v : α)
    (h : pos ≤ k) : (xs.set k v).take pos = xs.take pos := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_set]
  · intro i hi1 hi2
    simp only [List.length_take, List.length_set] at hi1
    simp only [List.getElem_take,
      List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi1
        (Nat.min_le_left _ _)) h))]

private theorem list_drop_take_set_snoc {α : Type} (xs : List α) {pos p : Nat} (v : α)
    (hp : pos ≤ p) (hlt : p < xs.length) :
    ((xs.set p v).drop pos).take (p - pos + 1) = (xs.drop pos).take (p - pos) ++ [v] := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_set, List.length_append,
      List.length_singleton]; wnf_omega
  · intro i hi1 hi2
    simp only [List.getElem_take, List.getElem_drop]
    by_cases hilt : i < p - pos
    · rw [List.getElem_append_left (by simp only [List.length_take, List.length_drop]; wnf_omega),
        List.getElem_take, List.getElem_drop,
        List.getElem_set_ne (by wnf_omega : p ≠ pos + i)]
    · have hieq : i = p - pos := by
        simp only [List.length_take, List.length_drop, List.length_set] at hi1; wnf_omega
      subst hieq
      rw [List.getElem_append_right (by simp only [List.length_take, List.length_drop]; wnf_omega)]
      have hpIdx : pos + (p - pos) = p := by wnf_omega
      have hset : p < (xs.set p v).length := by rw [List.length_set]; exact hlt
      simp only [hpIdx]
      simp only [List.getElem_set_self hset,
        List.length_take, List.length_drop,
        Nat.min_eq_left (by wnf_omega : p - pos ≤ xs.length - pos), Nat.sub_self,
        List.getElem_singleton]

private theorem list_drop_take_set_copy {α : Type} (xs ys : List α) {doff soff i : Nat}
    (hdi : doff + i < xs.length) (hs : soff + i < ys.length)
    (hcop : (xs.drop doff).take i = (ys.drop soff).take i) :
    ((xs.set (doff + i) (ys[soff + i]'hs)).drop doff).take (i + 1) =
      (ys.drop soff).take (i + 1) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_set]; wnf_omega
  · intro j hj1 hj2
    simp only [List.getElem_take, List.getElem_drop]
    by_cases hj : j < i
    · rw [List.getElem_set_ne (by wnf_omega : doff + i ≠ doff + j)]
      have hcg := congrArg (fun l : List α => l[j]?) hcop
      simp only [List.getElem?_take_of_lt hj, List.getElem?_drop,
        List.getElem?_eq_getElem (by wnf_omega : doff + j < xs.length),
        List.getElem?_eq_getElem (by wnf_omega : soff + j < ys.length),
        Option.some.injEq] at hcg
      exact hcg
    · have hjeq : j = i := by
        simp only [List.length_take, List.length_drop, List.length_set] at hj1; wnf_omega
      subst hjeq
      have hset : doff + j < (xs.set (doff + j) (ys[soff + j]'hs)).length := by
        rw [List.length_set]; exact hdi
      simp only [List.getElem_set_self hset]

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
      apply BitVec.eq_of_toNat_eq; rw [hshrNat]
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.div_eq_of_lt hpos]
    rw [hshr, BitVec.sub_zero, BitVec.xor_zero, hshlNat, Nat.mod_eq_of_lt (by wnf_omega)]
    change s.toNat * 2 = (UInt64.ofNat (2 * s.toNat)).toNat
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by wnf_omega)]; wnf_omega
  · simp only [hpos, ↓reduceIte]
    have hshr : s >>> (63 : Nat) = 1#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hshrNat]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
      wnf_omega
    have hneg : 0#64 - 1#64 = BitVec.allOnes 64 := rfl
    rw [hshr, hneg, BitVec.xor_allOnes, BitVec.toNat_not, hshlNat]
    have hmod : (s.toNat * 2) % 2 ^ 64 = 2 * s.toNat - 2 ^ 64 := by wnf_omega
    rw [hmod]
    change 2 ^ 64 - 1 - (2 * s.toNat - 2 ^ 64) = (UInt64.ofNat (2 * (2 ^ 64 - s.toNat) - 1)).toNat
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by wnf_omega)]; wnf_omega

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
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
        Nat.and_one_is_mod, hev, Nat.zero_mod]
    rw [hand, BitVec.sub_zero, BitVec.xor_zero, hshrNat]
    change u.toNat / 2 = (UInt64.ofNat (u.toNat / 2)).toNat
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by wnf_omega)]
  · have hodd : u.toNat % 2 = 1 := by wnf_omega
    simp only [beq_false_of_ne hev, Bool.false_eq_true, ↓reduceIte]
    have hand : u &&& 1#64 = 1#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
        Nat.and_one_is_mod, hodd]
    have hneg : 0#64 - 1#64 = BitVec.allOnes 64 := rfl
    rw [hand, hneg, BitVec.xor_allOnes, BitVec.toNat_not, hshrNat]
    change 2 ^ 64 - 1 - u.toNat / 2 =
      (UInt64.ofNat (2 ^ 64 - (u.toNat / 2 + 1))).toNat
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by wnf_omega)]; wnf_omega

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
    decodeU16At (toBA bs) off = some (UInt16.ofNat
        ((bs[off]'(by wnf_omega)).toNat + 256 * (bs[off + 1]'(by wnf_omega)).toNat),
        off + 2) := by
  have h0 : off < (toBA bs).size := by rw [toBA_size]; wnf_omega
  have h1 : off + 1 < (toBA bs).size := by rw [toBA_size]; wnf_omega
  have h2 : off + 1 + 1 ≤ (toBA bs).size := by rw [toBA_size]; wnf_omega
  simp only [decodeU16At, decodeFixedLEAt, h0, h1, h2, ↓reduceDIte, ↓reduceIte,
    Nat.mul_zero, Nat.add_zero]
  rfl

theorem decodeU32At_eq_of_le {bs : List UInt8} {off : Nat} (h : off + 4 ≤ bs.length) :
    decodeU32At (toBA bs) off =
      some (UInt32.ofNat ((bs[off]'(by wnf_omega)).toNat +
        256 * ((bs[off + 1]'(by wnf_omega)).toNat +
          256 * ((bs[off + 2]'(by wnf_omega)).toNat + 256 * (bs[off + 3]'(by wnf_omega)).toNat))),
        off + 4) := by
  have h0 : off < (toBA bs).size := by rw [toBA_size]; wnf_omega
  have h1 : off + 1 < (toBA bs).size := by rw [toBA_size]; wnf_omega
  have h2 : off + 1 + 1 < (toBA bs).size := by rw [toBA_size]; wnf_omega
  have h3 : off + 1 + 1 + 1 < (toBA bs).size := by rw [toBA_size]; wnf_omega
  have h4 : off + 1 + 1 + 1 + 1 ≤ (toBA bs).size := by rw [toBA_size]; wnf_omega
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
      | some p => rcases p with ⟨v, ep⟩; simp only [Nat.zero_add]
    · simp only [hle, ↓reduceIte]
      cases h : decodeFixedLEAt b bs pos with
      | none => rfl
      | some p =>
        rcases p with ⟨v, ep⟩
        obtain ⟨hep, hsz, _, _⟩ := encodeFixedLE_of_decodeFixedLEAt h
        wnf_omega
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
    · rw [show decodeFixedLEAt (a + b + 1) bs pos = none from by
          unfold decodeFixedLEAt; exact dite_eq_right_iff.mpr fun h => absurd h hlt,
        show decodeFixedLEAt (a + 1) bs pos = none from by
          unfold decodeFixedLEAt; exact dite_eq_right_iff.mpr fun h => absurd h hlt]

theorem decodeU64At_eq_split {bs : List UInt8} {off : Nat} (h : off + 8 ≤ bs.length) :
    ∃ lo hi : UInt32,
      decodeU32At (toBA bs) off = some (lo, off + 4) ∧
      decodeU32At (toBA bs) (off + 4) = some (hi, off + 8) ∧
      decodeU64At (toBA bs) off = some (UInt64.ofNat (lo.toNat + 2 ^ 32 * hi.toNat), off + 8) := by
  have hlo := decodeU32At_eq_of_le (bs := bs) (off := off) (by wnf_omega)
  have hhi := decodeU32At_eq_of_le (bs := bs) (off := off + 4) (by wnf_omega)
  obtain ⟨loN, hloF, hloEq⟩ : ∃ loN, decodeFixedLEAt 4 (toBA bs) off = some (loN, off + 4) ∧
      loN < 2 ^ 32 := by
    unfold decodeU32At at hlo
    cases hf : decodeFixedLEAt 4 (toBA bs) off with
    | none => simp only [hf] at hlo; cases hlo
    | some p =>
      rcases p with ⟨n, ep⟩
      obtain ⟨_, _, hlt, _⟩ := encodeFixedLE_of_decodeFixedLEAt hf
      simp only [hf, Option.some.injEq, Prod.mk.injEq] at hlo
      exact ⟨n, by rw [← hlo.2], by simpa only [Nat.pow_mul] using hlt⟩
  obtain ⟨hiN, hhiF, hhiEq⟩ : ∃ hiN, decodeFixedLEAt 4 (toBA bs) (off + 4) = some (hiN, off + 8) ∧
      hiN < 2 ^ 32 := by
    unfold decodeU32At at hhi
    cases hf : decodeFixedLEAt 4 (toBA bs) (off + 4) with
    | none => simp only [hf] at hhi; cases hhi
    | some p =>
      rcases p with ⟨n, ep⟩
      obtain ⟨_, _, hlt, _⟩ := encodeFixedLE_of_decodeFixedLEAt hf
      simp only [hf, Option.some.injEq, Prod.mk.injEq] at hhi
      exact ⟨n, by rw [← hhi.2], by simpa only [Nat.pow_mul] using hlt⟩
  refine ⟨UInt32.ofNat loN, UInt32.ofNat hiN, by simp only [decodeU32At, hloF],
    by simp only [decodeU32At, hhiF], ?_⟩
  have h8 : decodeFixedLEAt 8 (toBA bs) off = some (loN + 2 ^ 32 * hiN, off + 8) := by
    have hs := decodeFixedLEAt_add 4 4 (toBA bs) off
    rw [show 4 + 4 = 8 from rfl] at hs
    simp only [hloF, hhiF, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] at hs
    exact hs
  simp only [decodeU64At, h8, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hloEq,
    Nat.mod_eq_of_lt hhiEq]

private theorem zext8_ofNat_toNat (b : UInt8) :
    (BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat)).toNat = b.toNat := by
  have hb := b.toNat_lt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (by wnf_omega)]

private theorem bv64_pack2_u8 (b0 b1 : UInt8) :
    BitVec.setWidth 64 (BitVec.ofNat 8 b0.toNat) +
        (BitVec.setWidth 64 (BitVec.ofNat 8 b1.toNat) <<< (8 : Nat)) =
      BitVec.ofNat 64 (UInt16.ofNat (b0.toNat + 256 * b1.toNat)).toNat := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, zext8_ofNat_toNat,
    BitVec.toNat_ofNat, UInt16.toNat_ofNat', Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by wnf_omega : _ < 65536), Nat.mod_eq_of_lt (by wnf_omega : _ < 2 ^ 64),
    Nat.mod_eq_of_lt (by wnf_omega : _ < 2 ^ 64), Nat.mod_eq_of_lt (by wnf_omega : _ < 2 ^ 64)]
  wnf_omega

private theorem bv64_pack4_u8 (b0 b1 b2 b3 : UInt8) :
    BitVec.setWidth 64 (BitVec.ofNat 8 b0.toNat) +
        (BitVec.setWidth 64 (BitVec.ofNat 8 b1.toNat) <<< (8 : Nat)) +
        (BitVec.setWidth 64 (BitVec.ofNat 8 b2.toNat) <<< (16 : Nat)) +
        (BitVec.setWidth 64 (BitVec.ofNat 8 b3.toNat) <<< (24 : Nat)) =
      BitVec.ofNat 64 (UInt32.ofNat (b0.toNat +
        256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))).toNat := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
  have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, zext8_ofNat_toNat,
    BitVec.toNat_ofNat, UInt32.toNat_ofNat', Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by wnf_omega :
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) < 2 ^ 32),
    Nat.mod_eq_of_lt (by wnf_omega : b1.toNat * 2 ^ 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by wnf_omega : b0.toNat + b1.toNat * 2 ^ 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by wnf_omega : b2.toNat * 2 ^ 16 < 2 ^ 64),
    Nat.mod_eq_of_lt (by wnf_omega :
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 < 2 ^ 64),
    Nat.mod_eq_of_lt (by wnf_omega : b3.toNat * 2 ^ 24 < 2 ^ 64),
    Nat.mod_eq_of_lt (by wnf_omega :
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 < 2 ^ 64),
    Nat.mod_eq_of_lt (by wnf_omega :
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) < 2 ^ 64)]
  wnf_omega

private theorem bv64_pack2_u32 (lo hi : UInt32) :
    BitVec.ofNat 64 lo.toNat + (BitVec.ofNat 64 hi.toNat <<< (32 : Nat)) =
      (UInt64.ofNat (lo.toNat + 2 ^ 32 * hi.toNat)).toBitVec := by
  have hloLt := lo.toNat_lt; have hhiLt := hi.toNat_lt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  change (lo.toNat % 2 ^ 64 + hi.toNat % 2 ^ 64 * 2 ^ 32 % 2 ^ 64) % 2 ^ 64 =
    (UInt64.ofNat (lo.toNat + 2 ^ 32 * hi.toNat)).toNat
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by wnf_omega), Nat.mod_eq_of_lt (by wnf_omega),
    Nat.mod_eq_of_lt (by wnf_omega), Nat.mod_eq_of_lt (by wnf_omega),
    Nat.mod_eq_of_lt (by wnf_omega)]
  wnf_omega

theorem bare_rd_u16_wp (Γ : Env) :
    ∀ xs m Q X, rdU16Spec xs m Q X → Func.wp Γ bare_rd_u16_body xs m Q X := by
  rintro ⟨buf, off, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hbd, hfit, hQ⟩
  have hd := decodeU16At_eq_of_le (bs := bs) (off := off.toNat) hbd
  have hres := hQ _ hd
  have h64 : bs.length ≤ 2 ^ 64 := by wnf_omega
  unfold Func.wp bare_rd_u16_body
  wp_unfold
  refine load_bytes_step buf off.toNat (by wnf_omega) h64 hm (bv64_ptr_toNat buf off) ?_
  refine load_bytes_step buf (off.toNat + 1) (by wnf_omega) h64 hm
    (bv64_ptr_add_ofNat buf off 1 (by wnf_omega)) ?_
  rw [bv64_pack2_u8]; exact hres

theorem bare_rd_u32_wp (Γ : Env) :
    ∀ xs m Q X, rdU32Spec xs m Q X → Func.wp Γ bare_rd_u32_body xs m Q X := by
  rintro ⟨buf, off, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hbd, hfit, hQ⟩
  have hd := decodeU32At_eq_of_le (bs := bs) (off := off.toNat) hbd
  have hres := hQ _ hd
  have h64 : bs.length ≤ 2 ^ 64 := by wnf_omega
  unfold Func.wp bare_rd_u32_body
  wp_unfold
  refine load_bytes_step buf off.toNat (by wnf_omega) h64 hm (bv64_ptr_toNat buf off) ?_
  refine load_bytes_step buf (off.toNat + 1) (by wnf_omega) h64 hm
    (bv64_ptr_add_ofNat buf off 1 (by wnf_omega)) ?_
  refine load_bytes_step buf (off.toNat + 2) (by wnf_omega) h64 hm
    (bv64_ptr_add_ofNat buf off 2 (by wnf_omega)) ?_
  refine load_bytes_step buf (off.toNat + 3) (by wnf_omega) h64 hm
    (bv64_ptr_add_ofNat buf off 3 (by wnf_omega)) ?_
  rw [bv64_pack4_u8]; exact hres

theorem bare_rd_u64_wp (Γ : Env) (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec) :
    ∀ xs m Q X, rdU64Spec xs m Q X → Func.wp Γ bare_rd_u64_body xs m Q X := by
  rintro ⟨buf, off, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hbd, hfit, hQ⟩
  obtain ⟨lo, hi, hlo, hhi, h64⟩ := decodeU64At_eq_split (bs := bs) (off := off.toNat) hbd
  have hres := hQ _ h64
  have ho4 : (off + 4).toNat = off.toNat + 4 :=
    bv_add_ofNat_toNat (a := off) (n := 4) (by wnf_omega)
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
      change Q (BitVec.ofNat 64 lo.toNat + (BitVec.ofNat 64 hi.toNat <<< (32 : Nat)), ()) mem
      rw [bv64_pack2_u32]; exact hres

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

private theorem u8_zext_sub128_toNat {b : UInt8} (hb : 128 ≤ b.toNat) :
    (BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat) - 128).toNat = b.toNat - 128 := by
  have hbLt := b.toNat_lt
  rw [bv64_sub_toNat (by rw [zext8_ofNat_toNat]; exact hb), zext8_ofNat_toNat]
  rfl

private theorem idx_mul7_mod64 {idx : BitVec 64} (h : idx.toNat < 9) :
    (idx * 7).toNat % 64 = 7 * idx.toNat := by
  rw [BitVec.toNat_mul, show (7 : BitVec 64).toNat = 7 from rfl,
    Nat.mod_eq_of_lt (by wnf_omega : idx.toNat * 7 < 2 ^ 64),
    Nat.mod_eq_of_lt (by wnf_omega : idx.toNat * 7 < 64), Nat.mul_comm]

private theorem read_uint_pow7_lt {idx : Nat} (h : idx < 9) : 2 ^ (7 * idx) * 128 ≤ 2 ^ 63 := by
  rw [show (128 : Nat) = 2 ^ 7 by decide, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by wnf_omega)

private theorem read_uint_acc_next_lt {idx b acc : Nat} (hb2 : b < 256)
    (hacc : acc < 2 ^ (7 * idx)) :
    acc + (b - 128) * 2 ^ (7 * idx) < 2 ^ (7 * (idx + 1)) := by
  have hpowSucc : 2 ^ (7 * (idx + 1)) = 128 * 2 ^ (7 * idx) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
  rw [hpowSucc]
  have hle127 : b - 128 ≤ 127 := by wnf_omega
  have hm := Nat.mul_le_mul_right (2 ^ (7 * idx)) hle127
  have h128 : 2 ^ (7 * idx) + 127 * 2 ^ (7 * idx) = 128 * 2 ^ (7 * idx) := by
    conv => lhs; arg 1; rw [← Nat.one_mul (2 ^ (7 * idx))]
    rw [← Nat.add_mul]
  wnf_omega

private theorem read_uint_acc_done_lt {idx b acc : Nat} (hidx : idx < 9) (hb : b < 128)
    (hacc : acc < 2 ^ (7 * idx)) :
    acc + b * 2 ^ (7 * idx) < 2 ^ 63 := by
  have hpowLe := read_uint_pow7_lt hidx
  have h1 : b ≤ 127 := by wnf_omega
  have h2 := Nat.mul_le_mul_right (2 ^ (7 * idx)) h1
  have h3 : 1 ≤ 2 ^ (7 * idx) := Nat.one_le_pow _ _ (by decide)
  have h4 : 2 ^ (7 * idx) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by wnf_omega)
  wnf_omega

theorem bare_read_uint_wp (Γ : Env) :
    ∀ xs m Q X, readUintSpec xs m Q X → Func.wp Γ bare_read_uint_body xs m Q X := by
  rintro ⟨buf, pos, len, outVal, ⟨⟩⟩ mem Q X ⟨bs, v0, R, hm, hlen, hfit, hQ⟩
  have h64 : bs.length ≤ 2 ^ 64 := by wnf_omega
  have hmB : (bytes buf bs ⋆ (array64 outVal [v0] ⋆ R)) mem := by framecalc using hm
  have hmA : (array64 outVal [v0] ⋆ (bytes buf bs ⋆ R)) mem := by framecalc using hm
  unfold Func.wp bare_read_uint_body
  by_cases hge : len.toNat ≤ pos.toNat
  · have hnone : decodeUintAt (toBA bs) pos.toNat = none := by
      unfold decodeUintAt decodeUintLoop
      have hnp : ¬ (pos.toNat < (toBA bs).size) := by rw [toBA_size]; wnf_omega
      exact dite_eq_right_iff.mpr fun h => absurd h hnp
    rw [hnone] at hQ
    sym =>
      fsteps
      tactic => exact hQ
  · have hposLt : pos.toNat < bs.length := by wnf_omega
    have hdec0 := decodeUintLoop_unfold_lt9 (bs := bs) (idx := 0) (acc := 0) hposLt (by decide)
    wp_unfold
    refine ⟨fun hge' => absurd (nat_le_of_bv64_ule hge') (by wnf_omega), fun _ => ?_⟩
    refine load_bytes_step buf pos.toNat hposLt h64 hmB (bv64_ptr_toNat buf pos) ?_
    have hb0z := zext8_ofNat_toNat (bs[pos.toNat]'hposLt)
    have hb0Lt : (bs[pos.toNat]'hposLt).toNat < 256 := (bs[pos.toNat]'hposLt).toNat_lt
    refine ⟨fun hlt128 => ?_, fun hge128 => ?_⟩
    · have hb0 : (bs[pos.toNat]'hposLt).toNat < 128 := by
        have := nat_lt_of_bv64_ult hlt128; rwa [hb0z] at this
      have hsome : decodeUintAt (toBA bs) pos.toNat =
          some (UInt64.ofNat (bs[pos.toNat]'hposLt).toNat, pos.toNat + 1) := by
        unfold decodeUintAt; rw [hdec0]
        simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add, hb0, ↓reduceIte,
          decide_eq_false (Nat.not_lt_zero 0), Bool.false_and, Bool.false_eq_true]
      rw [hsome] at hQ
      have hveq : BitVec.setWidth 64 (BitVec.ofNat 8 (bs[pos.toNat]'hposLt).toNat) =
          (UInt64.ofNat (bs[pos.toNat]'hposLt).toNat).toBitVec := by
        apply BitVec.eq_of_toNat_eq
        change (BitVec.setWidth 64 (BitVec.ofNat 8 (bs[pos.toNat]'hposLt).toNat)).toNat =
          (UInt64.ofNat (bs[pos.toNat]'hposLt).toNat).toNat
        rw [hb0z, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by wnf_omega)]
      have hret : pos + 1 = BitVec.ofNat 64 (pos.toNat + 1) :=
        bv64_add_nat_eq pos 1 (by wnf_omega)
      refine store_array64_step outVal 0 (BitVec.setWidth 64
        (BitVec.ofNat 8 (bs[pos.toNat]'hposLt).toNat)) (xs := [v0]) (Nat.zero_lt_succ 0)
        hmA (by rfl) ?_
      intro m' hm'
      rw [hret]
      exact hQ m' (by rw [← hveq]; simp only [List.set_cons_zero] at hm'; framecalc using hm')
    · have hb0 : ¬ ((bs[pos.toNat]'hposLt).toNat < 128) := by
        have := nat_le_of_bv64_ult_false hge128; rw [hb0z] at this; wnf_omega
      have hcont : decodeUintAt (toBA bs) pos.toNat =
          decodeUintLoop 1 ((bs[pos.toNat]'hposLt).toNat - 128) (toBA bs) (pos.toNat + 1) := by
        unfold decodeUintAt; rw [hdec0]
        simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add, hb0, ↓reduceIte]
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
        have hacc1 := u8_zext_sub128_toNat (b := bs[pos.toNat]'hposLt) (by wnf_omega)
        have hp1 : (pos + 1).toNat = pos.toNat + 1 :=
          bv_add_ofNat_toNat (a := pos) (n := 1) (by wnf_omega)
        refine ⟨rfl, by decide, by decide, ?_, by wnf_omega, ?_⟩
        · rw [hacc1]; exact show _ < 2 ^ 7 by wnf_omega
        · rw [hp1, hacc1, hcont]; rfl
      · rcases hinv with ⟨rfl, hidx1, hidx9, haccLt, hpLe, hdecEq⟩
        wp_unfold
        refine ⟨fun hidxLt' => ?_, fun hidxGe' => ?_⟩
        · have hidxLt : idx.toNat < 9 := nat_lt_of_bv64_ult hidxLt'
          refine ⟨fun hpge => ?_, fun hplt => ?_⟩
          · have hnp : ¬ (p.toNat < (toBA bs).size) := by
              have := nat_le_of_bv64_ule hpge; rw [toBA_size]; wnf_omega
            have hnone : decodeUintAt (toBA bs) pos.toNat = none := by
              rw [hdecEq]; unfold decodeUintLoop
              exact dite_eq_right_iff.mpr fun h => absurd h hnp
            rw [hnone] at hQ; exact hQ
          · have hpLt : p.toNat < bs.length := by
              have := nat_lt_of_bv64_ule_false hplt; wnf_omega
            refine load_bytes_step buf p.toNat hpLt h64 hmB (bv64_ptr_toNat buf p) ?_
            have hbz := zext8_ofNat_toNat (bs[p.toNat]'hpLt)
            have hbLt256 : (bs[p.toNat]'hpLt).toNat < 256 := (bs[p.toNat]'hpLt).toNat_lt
            have hsh := idx_mul7_mod64 hidxLt
            refine ⟨fun hblt => ?_, fun hbge => ?_⟩
            · have hbLt128 : (bs[p.toNat]'hpLt).toNat < 128 := by
                have := nat_lt_of_bv64_ult hblt; rwa [hbz] at this
              refine ⟨fun hbe0 => ?_, fun hbne0 => ?_⟩
              · have hb0' : (bs[p.toNat]'hpLt).toNat = 0 := by
                  have := congrArg BitVec.toNat hbe0; rw [hbz] at this; exact this
                have hnone : decodeUintAt (toBA bs) pos.toNat = none := by
                  rw [hdecEq, decodeUintLoop_unfold_lt9 hpLt hidxLt]
                  simp only [hb0', Nat.zero_lt_succ, ↓reduceIte, show 0 < idx.toNat by wnf_omega,
                    beq_self_eq_true, decide_true, Bool.and_self]
                rw [hnone] at hQ; exact hQ
              · have hbNe0 : (bs[p.toNat]'hpLt).toNat ≠ 0 := fun h =>
                  hbne0 (BitVec.eq_of_toNat_eq (by rw [hbz, h]; rfl))
                have hsome : decodeUintAt (toBA bs) pos.toNat =
                    some (UInt64.ofNat (acc.toNat +
                      (bs[p.toNat]'hpLt).toNat * 2 ^ (7 * idx.toNat)), p.toNat + 1) := by
                  rw [hdecEq, decodeUintLoop_unfold_lt9 hpLt hidxLt]
                  simp only [hbLt128, ↓reduceIte, beq_false_of_ne hbNe0, Bool.and_false,
                    Bool.false_eq_true]
                rw [hsome] at hQ
                have hmulLt := read_uint_acc_done_lt hidxLt hbLt128 haccLt
                have hpowLe := read_uint_pow7_lt hidxLt
                have hshlEq : (BitVec.setWidth 64 (BitVec.ofNat 8 (bs[p.toNat]'hpLt).toNat) <<<
                    ((idx * 7).toNat % 64)).toNat =
                    (bs[p.toNat]'hpLt).toNat * 2 ^ (7 * idx.toNat) := by
                  rw [BitVec.toNat_shiftLeft, hsh, hbz, Nat.shiftLeft_eq]
                  exact Nat.mod_eq_of_lt (by wnf_omega)
                have hret : p + 1 = BitVec.ofNat 64 (p.toNat + 1) :=
                  bv64_add_nat_eq p 1 (by wnf_omega)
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
                    Nat.mod_eq_of_lt (by wnf_omega)]
                refine store_array64_step outVal 0 (acc +
                  (BitVec.setWidth 64 (BitVec.ofNat 8 (bs[p.toNat]'hpLt).toNat) <<<
                    ((idx * 7).toNat % 64))) (xs := [v0]) (Nat.zero_lt_succ 0) hmA (by rfl) ?_
                intro m' hm'
                rw [hret]
                exact hQ m' (by
                  rw [← hveq]; simp only [List.set_cons_zero] at hm'; framecalc using hm')
            · have hbGe : ¬ ((bs[p.toNat]'hpLt).toNat < 128) := by
                have := nat_le_of_bv64_ult_false hbge; rw [hbz] at this; wnf_omega
              have hpow63 := read_uint_pow7_lt hidxLt
              have hsubMul := read_uint_acc_next_lt hbLt256 haccLt
              have hpowSucc : 2 ^ (7 * (idx.toNat + 1)) ≤ 2 ^ 63 :=
                Nat.pow_le_pow_right (by decide) (by wnf_omega)
              have hacc' : (acc + ((BitVec.setWidth 64 (BitVec.ofNat 8 (bs[p.toNat]'hpLt).toNat) -
                  128) <<< ((idx * 7).toNat % 64))).toNat =
                  acc.toNat + ((bs[p.toNat]'hpLt).toNat - 128) * 2 ^ (7 * idx.toNat) := by
                have hsub := u8_zext_sub128_toNat (b := bs[p.toNat]'hpLt) (by wnf_omega)
                rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hsub, hsh, Nat.shiftLeft_eq,
                  Nat.mod_eq_of_lt (by wnf_omega), Nat.mod_eq_of_lt (by wnf_omega)]
              have hp1 : (p + 1).toNat = p.toNat + 1 :=
                bv_add_ofNat_toNat (a := p) (n := 1) (by wnf_omega)
              have hi1 : (idx + 1).toNat = idx.toNat + 1 :=
                bv_add_ofNat_toNat (a := idx) (n := 1) (by wnf_omega)
              refine ih _ ml (by dsimp only; rw [hi1]; wnf_omega)
                ⟨rfl, by wnf_omega, by wnf_omega, by rw [hi1, hacc']; exact hsubMul,
                  by wnf_omega, ?_⟩
              rw [hi1, hacc', hp1, hdecEq, decodeUintLoop_unfold_lt9 hpLt hidxLt]
              simp only [hbGe, ↓reduceIte]
        · have h9 : idx.toNat = 9 := by
            have := nat_le_of_bv64_ult_false hidxGe'; wnf_omega
          refine ⟨fun hpge => ?_, fun hplt => ?_⟩
          · have hnp : ¬ (p.toNat < (toBA bs).size) := by
              have := nat_le_of_bv64_ule hpge; rw [toBA_size]; wnf_omega
            have hnone : decodeUintAt (toBA bs) pos.toNat = none := by
              rw [hdecEq]; unfold decodeUintLoop
              exact dite_eq_right_iff.mpr fun h => absurd h hnp
            rw [hnone] at hQ; exact hQ
          · have hpLt : p.toNat < bs.length := by
              have := nat_lt_of_bv64_ule_false hplt; wnf_omega
            refine load_bytes_step buf p.toNat hpLt h64 hmB (bv64_ptr_toNat buf p) ?_
            have hb9z := zext8_ofNat_toNat (bs[p.toNat]'hpLt)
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
              have hret : p + 1 = BitVec.ofNat 64 (p.toNat + 1) :=
                bv64_add_nat_eq p 1 (by wnf_omega)
              have hveq : acc + ((1 : BitVec 64) <<< (63 : Nat)) =
                  (UInt64.ofNat (acc.toNat + 2 ^ 63)).toBitVec := by
                apply BitVec.eq_of_toNat_eq
                change (acc + ((1 : BitVec 64) <<< (63 : Nat))).toNat =
                  (UInt64.ofNat (acc.toNat + 2 ^ 63)).toNat
                rw [h9] at haccLt
                have h63 : (2 ^ 63 : Nat) + 2 ^ 63 = 2 ^ 64 := by decide
                rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by wnf_omega), BitVec.toNat_add,
                  BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 by decide,
                  Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by wnf_omega),
                  Nat.mod_eq_of_lt (by wnf_omega)]
              refine store_array64_step outVal 0 (acc + ((1 : BitVec 64) <<< (63 : Nat)))
                (xs := [v0]) (Nat.zero_lt_succ 0) hmA (by rfl) ?_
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
    (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by wnf_omega : v.toNat % 128 < 256), hlt])
  rw [BitVec.toNat_or, hmod, show (128#64 : BitVec 64).toNat = 128 by decide]
  simpa only [BitVec.toNat_or, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by wnf_omega : v.toNat % 128 < 256)] using hx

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
            simp only [Nat.sub_self, List.take_zero, List.nil_append, enc, encodeUint,
              List.toList_data_toByteArray]
            rfl
      · rcases hinv with ⟨obs', ho'l, hp1, hp2, hpre, hinvEnc, hml⟩
        sym =>
          fsteps
          · tactic =>
              -- v >= 128, p >= cap
              have hvGe : 128 ≤ v.toNat := by wnf_omega
              have hpEq : p.toNat = obs.length := by wnf_omega
              have hlen : enc.length = (p.toNat - pos.toNat) + (encodeUintNat v.toNat).length := by
                have := congrArg List.length hinvEnc
                rw [List.length_append, List.length_take, List.length_drop] at this; wnf_omega
              have hnz : 1 ≤ (encodeUintNat v.toNat).length := by
                unfold encodeUintNat; simp only [show ¬ (v.toNat < 128) by wnf_omega, ↓reduceIte,
                  List.length_cons]; wnf_omega
              have hnotfit : ¬ (pos.toNat + enc.length ≤ obs.length) := by wnf_omega
              dsimp only [enc] at hnotfit
              simp only [hnotfit, ↓reduceIte] at hQ
              exact hQ obs' ml ho'l hml
          · tactic =>
              have hvGe : 128 ≤ v.toNat := by wnf_omega
              have hv7 : (v >>> (7 : Nat)).toNat = v.toNat / 128 := by
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              change (v >>> (7 : Nat)).toNat < v.toNat
              rw [hv7]; wnf_omega
          · tactic =>
              -- v >= 128, p < cap: continue
              rename_i _ _ _ pk hpk hpkLen _
              have hvGe : 128 ≤ v.toNat := by wnf_omega
              have hpLt : p.toNat < obs'.length := by wnf_omega
              have hv7 : (v >>> (7 : Nat)).toNat = v.toNat / 128 := by
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              have hp1' : (p + 1).toNat = p.toNat + 1 :=
                bv_add_ofNat_toNat (a := p) (n := 1) (by wnf_omega)
              have hbEq : Int.toBytes 1 (BitVec.setWidth 8 ((v &&& 127#64) ||| 128#64)).toInt =
                  [UInt8.ofNat (128 + v.toNat % 128)] := by
                rw [toBytes1_setWidth8, bv64_mod128_or128,
                  Nat.mod_eq_of_lt (by have := Nat.mod_lt v.toNat (by decide : 0 < 128); wnf_omega)]
              have hpkSet : pk = obs'.set p.toNat (UInt8.ofNat (128 + v.toNat % 128)) := by
                rw [hpk, hbEq, bytes_set_splice hpLt]
              refine ⟨pk, by rw [hpkLen, ho'l], by wnf_omega, by wnf_omega, ?_, ?_, by framecalc⟩
              · rw [hpkSet, ← hpre]; exact list_take_set_of_le obs' _ hp1
              · have hunf : encodeUintNat v.toNat =
                    UInt8.ofNat (128 + v.toNat % 128) :: encodeUintNat (v.toNat / 128) := by
                  conv => lhs; unfold encodeUintNat
                  simp only [show ¬ (v.toNat < 128) by wnf_omega, ↓reduceIte]
                change (pk.drop pos.toNat).take ((p + 1).toNat - pos.toNat) ++
                  encodeUintNat (v >>> (7 : Nat)).toNat = enc
                rw [hpkSet, hv7, hp1',
                  show p.toNat + 1 - pos.toNat = (p.toNat - pos.toNat) + 1 by wnf_omega,
                  list_drop_take_set_snoc obs' _ hp1 hpLt,
                  List.append_assoc, List.singleton_append, ← hunf, hinvEnc]
          · tactic =>
              -- v < 128, p >= cap
              have hvLt : v.toNat < 128 := by wnf_omega
              have hunf : encodeUintNat v.toNat = [UInt8.ofNat v.toNat] := by
                unfold encodeUintNat; simp only [hvLt, ↓reduceIte]
              have hlen : enc.length = (p.toNat - pos.toNat) + 1 := by
                have := congrArg List.length hinvEnc
                rw [List.length_append, hunf, List.length_singleton, List.length_take,
                  List.length_drop] at this; wnf_omega
              have hnotfit : ¬ (pos.toNat + enc.length ≤ obs.length) := by wnf_omega
              dsimp only [enc] at hnotfit
              simp only [hnotfit, ↓reduceIte] at hQ
              exact hQ obs' ml ho'l hml
          · tactic =>
              -- v < 128, p < cap: final write & return
              rename_i _ _ _ pk hpk hpkLen _
              have hvLt : v.toNat < 128 := by wnf_omega
              have hpLt : p.toNat < obs'.length := by wnf_omega
              have hunf : encodeUintNat v.toNat = [UInt8.ofNat v.toNat] := by
                unfold encodeUintNat; simp only [hvLt, ↓reduceIte]
              have hlen : enc.length = (p.toNat - pos.toNat) + 1 := by
                have := congrArg List.length hinvEnc
                rw [List.length_append, hunf, List.length_singleton, List.length_take,
                  List.length_drop] at this; wnf_omega
              have hfit' : pos.toNat + enc.length ≤ obs.length := by wnf_omega
              dsimp only [enc] at hfit'
              simp only [hfit', ↓reduceIte] at hQ
              have hbEq : Int.toBytes 1 (BitVec.setWidth 8 v).toInt = [UInt8.ofNat v.toNat] := by
                rw [toBytes1_setWidth8, Nat.mod_eq_of_lt (by wnf_omega)]
              have hpkSet : pk = obs'.set p.toNat (UInt8.ofNat v.toNat) := by
                rw [hpk, hbEq, bytes_set_splice hpLt]
              have hp1Eq : p + 1 = BitVec.ofNat 64 (p.toNat + 1) :=
                bv64_add_nat_eq p 1 (by wnf_omega)
              have hret : p + 1 = BitVec.ofNat 64 (pos.toNat + enc.length) := by
                rw [hp1Eq]; congr 1; wnf_omega
              rw [hret]
              refine hQ pk _ (by rw [hpkLen, ho'l]) ?_ ?_ (by framecalc)
              · rw [hpkSet, ← hpre]; exact list_take_set_of_le obs' _ hp1
              · rw [hpkSet, hlen, list_drop_take_set_snoc obs' _ hp1 hpLt, ← hunf, hinvEnc]

/-! ## 5. Strict RFC 3629 UTF-8 Validator (`bare_utf8_valid_wp`) -/

private theorem slice_cons_eq {bs : List UInt8} {i e : Nat} (hlt : i < e) (hle : e ≤ bs.length) :
    (bs.drop i).take (e - i) = (bs[i]'(by wnf_omega)) :: (bs.drop (i + 1)).take (e - (i + 1)) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_cons]; wnf_omega
  · intro k hk1 hk2
    cases k with
    | zero => simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero]
    | succ k' =>
      simp only [List.getElem_take, List.getElem_drop, List.getElem_cons_succ,
        show i + (k' + 1) = i + 1 + k' by wnf_omega]

private theorem isUtf8Cont_bv64 (b : UInt8) :
    ((BitVec.ofNat 64 b.toNat &&& 192#64) == 128#64) = isUtf8Cont b := by
  have hb := b.toNat_lt
  have h8 : (BitVec.ofNat 64 b.toNat &&& 192#64).toNat = (b &&& 0xC0).toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by wnf_omega)]
    change b.toNat &&& 192 = (b &&& 0xC0).toNat
    rfl
  rw [Bool.eq_iff_iff, beq_iff_eq]
  unfold isUtf8Cont
  rw [beq_iff_eq]
  constructor
  · intro h
    have hnat := congrArg BitVec.toNat h
    rw [h8] at hnat
    exact UInt8.toNat.inj (by simpa only [UInt8.toNat_ofNat, BitVec.toNat_ofNat] using hnat)
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [h8, h]; rfl

private theorem isUtf8Cont_eq_of_bv64 (b : UInt8) :
    (((BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat)) &&& 192#64) == 128#64) = isUtf8Cont b := by
  have hb := b.toNat_lt
  have hsw : BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat) = BitVec.ofNat 64 b.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [zext8_ofNat_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by wnf_omega)]
  rw [hsw, isUtf8Cont_bv64]

private theorem u8_is_cont_true {b : UInt8}
    (h : (BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat) &&& 192#64) = 128#64) :
    isUtf8Cont b = true := by
  rw [← isUtf8Cont_eq_of_bv64, beq_iff_eq]; exact h

private theorem u8_is_cont_false {b : UInt8}
    (h : (BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat) &&& 192#64) ≠ 128#64) :
    isUtf8Cont b = false := by
  rw [← isUtf8Cont_eq_of_bv64]; exact beq_false_of_ne h

private theorem u8_lt_of_bv64_ult {b : UInt8} {k : Nat} (hk : k < 256)
    (h : BitVec.ult (BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat)) (BitVec.ofNat 64 k) = true) :
    b.toNat < k := by
  have := nat_lt_of_bv64_ult h
  rwa [zext8_ofNat_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by wnf_omega)] at this

private theorem u8_ge_of_bv64_ult_false {b : UInt8} {k : Nat} (hk : k < 256)
    (h : BitVec.ult (BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat)) (BitVec.ofNat 64 k) = false) :
    k ≤ b.toNat := by
  have := nat_le_of_bv64_ult_false h
  rwa [zext8_ofNat_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by wnf_omega)] at this

private theorem u8_le_of_bv64_ule {b : UInt8} {k : Nat} (hk : k < 256)
    (h : BitVec.ule (BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat)) (BitVec.ofNat 64 k) = true) :
    b.toNat ≤ k := by
  have := nat_le_of_bv64_ule h
  rwa [zext8_ofNat_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by wnf_omega)] at this

private theorem u8_gt_of_bv64_ule_false {b : UInt8} {k : Nat} (hk : k < 256)
    (h : BitVec.ule (BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat)) (BitVec.ofNat 64 k) = false) :
    k < b.toNat := by
  have := nat_lt_of_bv64_ule_false h
  rwa [zext8_ofNat_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by wnf_omega)] at this

private theorem u8_le_of_bv64_ule_lhs {b : UInt8} {k : Nat} (hk : k < 256)
    (h : BitVec.ule (BitVec.ofNat 64 k) (BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat)) = true) :
    k ≤ b.toNat := by
  have := nat_le_of_bv64_ule h
  rwa [zext8_ofNat_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by wnf_omega)] at this

private theorem u8_lt_of_bv64_ule_lhs_false {b : UInt8} {k : Nat} (hk : k < 256)
    (h : BitVec.ule (BitVec.ofNat 64 k) (BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat)) = false) :
    b.toNat < k := by
  have := nat_lt_of_bv64_ule_false h
  rwa [zext8_ofNat_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by wnf_omega)] at this

private theorem u8_eq_of_bv64_eq {b : UInt8} {k : Nat} (hk : k < 256)
    (h : BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat) = BitVec.ofNat 64 k) :
    b.toNat = k := by
  have := congrArg BitVec.toNat h
  rwa [zext8_ofNat_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by wnf_omega)] at this

private theorem u8_ne_of_bv64_ne {b : UInt8} {k : Nat} (hk : k < 256)
    (h : BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat) ≠ BitVec.ofNat 64 k) :
    b.toNat ≠ k := fun heq =>
  h (BitVec.eq_of_toNat_eq (by
    rw [zext8_ofNat_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by wnf_omega), heq]))

private theorem utf8ValidSlice_eq_list {bs : List UInt8} {pos len : Nat}
    (hbd : pos + len ≤ bs.length) :
    utf8ValidSlice (toBA bs) pos len = utf8ValidList ((bs.drop pos).take len) := by
  unfold utf8ValidSlice utf8ValidBytes
  have h1 : pos + len ≤ (toBA bs).size := by rw [toBA_size]; exact hbd
  rw [decide_eq_true h1, Bool.true_and,
    toBA_extract_toList bs pos (pos + len) (by wnf_omega) hbd, Nat.add_sub_cancel_left]

private theorem slice_cons2_eq {bs : List UInt8} {i e : Nat} (hlt : i + 1 < e)
    (hle : e ≤ bs.length) :
    (bs.drop i).take (e - i) =
      bs[i]'(by wnf_omega) :: bs[i + 1]'(by wnf_omega) ::
        (bs.drop (i + 2)).take (e - (i + 2)) := by
  rw [slice_cons_eq (by wnf_omega) hle, slice_cons_eq (i := i + 1) hlt hle,
    show i + 1 + 1 = i + 2 from rfl]

private theorem slice_cons3_eq {bs : List UInt8} {i e : Nat} (hlt : i + 2 < e)
    (hle : e ≤ bs.length) :
    (bs.drop i).take (e - i) =
      bs[i]'(by wnf_omega) :: bs[i + 1]'(by wnf_omega) :: bs[i + 2]'(by wnf_omega) ::
        (bs.drop (i + 3)).take (e - (i + 3)) := by
  rw [slice_cons2_eq (by wnf_omega) hle, slice_cons_eq (i := i + 2) hlt hle,
    show i + 2 + 1 = i + 3 from rfl]

private theorem slice_cons4_eq {bs : List UInt8} {i e : Nat} (hlt : i + 3 < e)
    (hle : e ≤ bs.length) :
    (bs.drop i).take (e - i) =
      bs[i]'(by wnf_omega) :: bs[i + 1]'(by wnf_omega) :: bs[i + 2]'(by wnf_omega) ::
        bs[i + 3]'(by wnf_omega) :: (bs.drop (i + 4)).take (e - (i + 4)) := by
  rw [slice_cons3_eq (by wnf_omega) hle, slice_cons_eq (i := i + 3) hlt hle,
    show i + 3 + 1 = i + 4 from rfl]

private theorem utf8ValidList_ascii (b0 : UInt8) (rest : List UInt8) (h0 : b0.toNat < 0x80) :
    utf8ValidList (b0 :: rest) = utf8ValidList rest := by
  conv => lhs; unfold utf8ValidList
  rw [ite_eq_left h0]

private theorem utf8ValidList_2byte (b0 b1 : UInt8) (rest : List UInt8)
    (h0 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) :
    utf8ValidList (b0 :: b1 :: rest) = (isUtf8Cont b1 && utf8ValidList rest) := by
  conv => lhs; unfold utf8ValidList
  rw [ite_eq_right (by wnf_omega), ite_eq_left h0]

private theorem utf8ValidList_2byte_nil (b0 : UInt8)
    (h0 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) :
    utf8ValidList [b0] = false := by
  conv => lhs; unfold utf8ValidList
  rw [ite_eq_right (by wnf_omega), ite_eq_left h0]

private theorem utf8ValidList_3byte (b0 b1 b2 : UInt8) (rest : List UInt8)
    (h0 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) :
    utf8ValidList (b0 :: b1 :: b2 :: rest) =
      (isUtf8Cont b1 && isUtf8Cont b2 &&
        !decide (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0) &&
        !decide (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat) && utf8ValidList rest) := by
  conv => lhs; unfold utf8ValidList
  rw [ite_eq_right (by wnf_omega), ite_eq_right (by wnf_omega), ite_eq_left h0]

private theorem utf8ValidList_3byte_short (b0 : UInt8) (rest : List UInt8)
    (hlen : rest.length < 2) (h0 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) :
    utf8ValidList (b0 :: rest) = false := by
  cases rest with
  | nil =>
    conv => lhs; unfold utf8ValidList
    rw [ite_eq_right (by wnf_omega), ite_eq_right (by wnf_omega), ite_eq_left h0]
  | cons _ r =>
    cases r with
    | nil =>
      conv => lhs; unfold utf8ValidList
      rw [ite_eq_right (by wnf_omega), ite_eq_right (by wnf_omega), ite_eq_left h0]
    | cons _ _ => simp only [List.length_cons] at hlen; wnf_omega

private theorem utf8ValidList_4byte (b0 b1 b2 b3 : UInt8) (rest : List UInt8)
    (h0 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4) :
    utf8ValidList (b0 :: b1 :: b2 :: b3 :: rest) =
      (isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3 &&
        !decide (b0.toNat = 0xF0 ∧ b1.toNat < 0x90) &&
        !decide (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat) && utf8ValidList rest) := by
  conv => lhs; unfold utf8ValidList
  rw [ite_eq_right (by wnf_omega), ite_eq_right (by wnf_omega),
    ite_eq_right (by wnf_omega), ite_eq_left h0]

private theorem utf8ValidList_4byte_short (b0 : UInt8) (rest : List UInt8)
    (hlen : rest.length < 3) (h0 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4) :
    utf8ValidList (b0 :: rest) = false := by
  cases rest with
  | nil =>
    unfold utf8ValidList
    rw [ite_eq_right (by wnf_omega), ite_eq_right (by wnf_omega),
      ite_eq_right (by wnf_omega), ite_eq_left h0]
  | cons _ r1 =>
    cases r1 with
    | nil =>
      unfold utf8ValidList
      rw [ite_eq_right (by wnf_omega), ite_eq_right (by wnf_omega),
        ite_eq_right (by wnf_omega), ite_eq_left h0]
    | cons _ r2 =>
      cases r2 with
      | nil =>
        unfold utf8ValidList
        rw [ite_eq_right (by wnf_omega), ite_eq_right (by wnf_omega),
          ite_eq_right (by wnf_omega), ite_eq_left h0]
      | cons _ _ => simp only [List.length_cons] at hlen; wnf_omega

private theorem utf8ValidList_invalid (b0 : UInt8) (rest : List UInt8)
    (hn1 : ¬ b0.toNat < 0x80) (hn2 : ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF))
    (hn3 : ¬ (0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF))
    (hn4 : ¬ (0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4)) :
    utf8ValidList (b0 :: rest) = false := by
  unfold utf8ValidList; rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4]

private theorem utf8_step_ascii {bs : List UInt8} {i e : Nat}
    (hlt : i < e) (hbd : e ≤ bs.length) (hb0 : (bs[i]'(by wnf_omega)).toNat < 128) :
    utf8ValidList ((bs.drop i).take (e - i)) =
      utf8ValidList ((bs.drop (i + 1)).take (e - (i + 1))) := by
  rw [slice_cons_eq hlt hbd, utf8ValidList_ascii _ _ hb0]

private theorem utf8_step_2byte_ok {bs : List UInt8} {i e : Nat}
    (hlt : i + 1 < e) (hbd : e ≤ bs.length)
    (hb0 : 194 ≤ (bs[i]'(by wnf_omega)).toNat ∧ (bs[i]'(by wnf_omega)).toNat ≤ 223)
    (hc1 : isUtf8Cont (bs[i + 1]'(by wnf_omega)) = true) :
    utf8ValidList ((bs.drop i).take (e - i)) =
      utf8ValidList ((bs.drop (i + 2)).take (e - (i + 2))) := by
  rw [slice_cons2_eq hlt hbd, utf8ValidList_2byte _ _ _ hb0, hc1]; rfl

private theorem utf8_step_3byte_ok {bs : List UInt8} {i e : Nat}
    (hlt : i + 2 < e) (hbd : e ≤ bs.length)
    (hb0 : 224 ≤ (bs[i]'(by wnf_omega)).toNat ∧ (bs[i]'(by wnf_omega)).toNat ≤ 239)
    (hc1 : isUtf8Cont (bs[i + 1]'(by wnf_omega)) = true)
    (hc2 : isUtf8Cont (bs[i + 2]'(by wnf_omega)) = true)
    (hnoE0 : ¬ ((bs[i]'(by wnf_omega)).toNat = 0xE0 ∧ (bs[i + 1]'(by wnf_omega)).toNat < 0xA0))
    (hnoED : ¬ ((bs[i]'(by wnf_omega)).toNat = 0xED ∧ 0xA0 ≤ (bs[i + 1]'(by wnf_omega)).toNat)) :
    utf8ValidList ((bs.drop i).take (e - i)) =
      utf8ValidList ((bs.drop (i + 3)).take (e - (i + 3))) := by
  rw [slice_cons3_eq hlt hbd, utf8ValidList_3byte _ _ _ _ hb0,
    hc1, hc2, decide_eq_false hnoE0, decide_eq_false hnoED]
  simp only [Bool.not_false, Bool.true_and]

private theorem utf8_step_4byte_ok {bs : List UInt8} {i e : Nat}
    (hlt : i + 3 < e) (hbd : e ≤ bs.length)
    (hb0 : 240 ≤ (bs[i]'(by wnf_omega)).toNat ∧ (bs[i]'(by wnf_omega)).toNat ≤ 244)
    (hc1 : isUtf8Cont (bs[i + 1]'(by wnf_omega)) = true)
    (hc2 : isUtf8Cont (bs[i + 2]'(by wnf_omega)) = true)
    (hc3 : isUtf8Cont (bs[i + 3]'(by wnf_omega)) = true)
    (hnoF0 : ¬ ((bs[i]'(by wnf_omega)).toNat = 0xF0 ∧ (bs[i + 1]'(by wnf_omega)).toNat < 0x90))
    (hnoF4 : ¬ ((bs[i]'(by wnf_omega)).toNat = 0xF4 ∧ 0x90 ≤ (bs[i + 1]'(by wnf_omega)).toNat)) :
    utf8ValidList ((bs.drop i).take (e - i)) =
      utf8ValidList ((bs.drop (i + 4)).take (e - (i + 4))) := by
  rw [slice_cons4_eq hlt hbd, utf8ValidList_4byte _ _ _ _ _ hb0,
    hc1, hc2, hc3, decide_eq_false hnoF0, decide_eq_false hnoF4]
  simp only [Bool.not_false, Bool.true_and]

private theorem utf8_fail_invalid_lead {bs : List UInt8} {i e : Nat}
    (hlt : i < e) (hbd : e ≤ bs.length)
    (hn1 : ¬ (bs[i]'(by wnf_omega)).toNat < 128)
    (hn2 : ¬ (194 ≤ (bs[i]'(by wnf_omega)).toNat ∧ (bs[i]'(by wnf_omega)).toNat ≤ 223))
    (hn3 : ¬ (224 ≤ (bs[i]'(by wnf_omega)).toNat ∧ (bs[i]'(by wnf_omega)).toNat ≤ 239))
    (hn4 : ¬ (240 ≤ (bs[i]'(by wnf_omega)).toNat ∧ (bs[i]'(by wnf_omega)).toNat ≤ 244)) :
    utf8ValidList ((bs.drop i).take (e - i)) = false := by
  rw [slice_cons_eq hlt hbd, utf8ValidList_invalid _ _ hn1 hn2 hn3 hn4]

private theorem utf8_fail_trunc2 {bs : List UInt8} {i e : Nat}
    (hlt : i < e) (hrem : e - i < 2) (hbd : e ≤ bs.length)
    (hb0 : 194 ≤ (bs[i]'(by wnf_omega)).toNat ∧ (bs[i]'(by wnf_omega)).toNat ≤ 223) :
    utf8ValidList ((bs.drop i).take (e - i)) = false := by
  rw [slice_cons_eq hlt hbd, show e - (i + 1) = 0 by wnf_omega, List.take_zero,
    utf8ValidList_2byte_nil _ hb0]

private theorem utf8_fail_2byte_cont {bs : List UInt8} {i e : Nat}
    (hlt : i + 1 < e) (hbd : e ≤ bs.length)
    (hb0 : 194 ≤ (bs[i]'(by wnf_omega)).toNat ∧ (bs[i]'(by wnf_omega)).toNat ≤ 223)
    (hc1 : isUtf8Cont (bs[i + 1]'(by wnf_omega)) = false) :
    utf8ValidList ((bs.drop i).take (e - i)) = false := by
  rw [slice_cons2_eq hlt hbd, utf8ValidList_2byte _ _ _ hb0, hc1, Bool.false_and]

private theorem utf8_fail_trunc3 {bs : List UInt8} {i e : Nat}
    (hlt : i < e) (hrem : e - i < 3) (hbd : e ≤ bs.length)
    (hb0 : 224 ≤ (bs[i]'(by wnf_omega)).toNat ∧ (bs[i]'(by wnf_omega)).toNat ≤ 239) :
    utf8ValidList ((bs.drop i).take (e - i)) = false := by
  rw [slice_cons_eq hlt hbd]
  exact utf8ValidList_3byte_short _ _ (by simp only [List.length_take]; wnf_omega) hb0

private theorem utf8_fail_3byte_bad {bs : List UInt8} {i e : Nat}
    (hlt : i + 2 < e) (hbd : e ≤ bs.length)
    (hb0 : 224 ≤ (bs[i]'(by wnf_omega)).toNat ∧ (bs[i]'(by wnf_omega)).toNat ≤ 239)
    (hbad : isUtf8Cont (bs[i + 1]'(by wnf_omega)) = false ∨
      isUtf8Cont (bs[i + 2]'(by wnf_omega)) = false ∨
      ((bs[i]'(by wnf_omega)).toNat = 0xE0 ∧ (bs[i + 1]'(by wnf_omega)).toNat < 0xA0) ∨
      ((bs[i]'(by wnf_omega)).toNat = 0xED ∧ 0xA0 ≤ (bs[i + 1]'(by wnf_omega)).toNat)) :
    utf8ValidList ((bs.drop i).take (e - i)) = false := by
  rw [slice_cons3_eq hlt hbd, utf8ValidList_3byte _ _ _ _ hb0]
  rcases hbad with hc1 | hc2 | hbad | hbad
  · simp only [hc1, Bool.false_and]
  · simp only [hc2, Bool.and_false, Bool.false_and]
  · simp only [decide_eq_true hbad, Bool.not_true, Bool.and_false, Bool.false_and]
  · simp only [decide_eq_true hbad, Bool.not_true, Bool.and_false, Bool.false_and]

private theorem utf8_fail_trunc4 {bs : List UInt8} {i e : Nat}
    (hlt : i < e) (hrem : e - i < 4) (hbd : e ≤ bs.length)
    (hb0 : 240 ≤ (bs[i]'(by wnf_omega)).toNat ∧ (bs[i]'(by wnf_omega)).toNat ≤ 244) :
    utf8ValidList ((bs.drop i).take (e - i)) = false := by
  rw [slice_cons_eq hlt hbd]
  exact utf8ValidList_4byte_short _ _ (by simp only [List.length_take]; wnf_omega) hb0

private theorem utf8_fail_4byte_bad {bs : List UInt8} {i e : Nat}
    (hlt : i + 3 < e) (hbd : e ≤ bs.length)
    (hb0 : 240 ≤ (bs[i]'(by wnf_omega)).toNat ∧ (bs[i]'(by wnf_omega)).toNat ≤ 244)
    (hbad : isUtf8Cont (bs[i + 1]'(by wnf_omega)) = false ∨
      isUtf8Cont (bs[i + 2]'(by wnf_omega)) = false ∨
      isUtf8Cont (bs[i + 3]'(by wnf_omega)) = false ∨
      ((bs[i]'(by wnf_omega)).toNat = 0xF0 ∧ (bs[i + 1]'(by wnf_omega)).toNat < 0x90) ∨
      ((bs[i]'(by wnf_omega)).toNat = 0xF4 ∧ 0x90 ≤ (bs[i + 1]'(by wnf_omega)).toNat)) :
    utf8ValidList ((bs.drop i).take (e - i)) = false := by
  rw [slice_cons4_eq hlt hbd, utf8ValidList_4byte _ _ _ _ _ hb0]
  rcases hbad with hc1 | hc2 | hc3 | hbad | hbad
  · simp only [hc1, Bool.false_and]
  · simp only [hc2, Bool.and_false, Bool.false_and]
  · simp only [hc3, Bool.and_false, Bool.false_and]
  · simp only [decide_eq_true hbad, Bool.not_true, Bool.and_false, Bool.false_and]
  · simp only [decide_eq_true hbad, Bool.not_true, Bool.and_false, Bool.false_and]

private theorem add_lt_of_le_sub {i e k : Nat} (h : k + 1 ≤ e - i) : i + k < e := by omega

theorem bare_utf8_valid_wp (Γ : Env) :
    ∀ xs m Q X, utf8ValidSpec xs m Q X → Func.wp Γ bare_utf8_valid_body xs m Q X := by
  rintro ⟨buf, pos, len, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hbd, hfit, hQ⟩
  rw [utf8ValidSlice_eq_list hbd] at hQ
  have h64 : bs.length ≤ 2 ^ 64 := by wnf_omega
  have hfit4 : bs.length + 4 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_right hfit 4) (by decide)
  have hend : (pos + len).toNat = pos.toNat + len.toNat := bv64_add_bv_toNat (by wnf_omega)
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
          tactic => exact ⟨rfl, Nat.le_refl _, by wnf_omega, by simp only [Nat.add_sub_cancel_left]⟩
      · rcases hinv with ⟨rfl, hi1, hi2, hEq⟩
        wp_unfold
        refine ⟨fun hlt => ?_, fun hge => ?_⟩
        · have hilt : i.toNat < pos.toNat + len.toNat := by
            have := nat_lt_of_bv64_ult hlt; rwa [hend] at this
          have hiBd : i.toNat < bs.length := Nat.lt_of_lt_of_le hilt hbd
          have hadd64 : ∀ k ≤ 4, i.toNat + k < 2 ^ 64 := fun k hk =>
            Nat.lt_of_le_of_lt (Nat.add_le_add_left hk i.toNat)
              (Nat.lt_trans (Nat.add_lt_add_right hiBd 4) hfit4)
          have hsub : (pos + len - i).toNat = pos.toNat + len.toNat - i.toNat := by
            rw [bv64_sub_toNat (by rw [hend]; exact Nat.le_of_lt hilt), hend]
          refine load_bytes_step buf i.toNat hiBd h64 hm (bv64_ptr_toNat buf i) ?_
          have hfail : utf8ValidList ((bs.drop pos.toNat).take len.toNat) = false →
              Q (0#64, ()) ml := fun hf => by
            simpa only [hf, Bool.false_eq_true, ↓reduceIte] using hQ
          rintro ⟨J0, ⟨⟩⟩ ⟨hJ0, ⟨⟩⟩
          wp_unfold
          refine ⟨fun hasc => ?_, fun hnasc => ?_⟩
          · -- 1-byte ASCII
            have hlt128 := u8_lt_of_bv64_ult (k := 128) (by decide) hasc
            have hi1' : (i + 1).toNat = i.toNat + 1 :=
              bv_add_ofNat_toNat (a := i) (n := 1) (hadd64 1 (by decide))
            refine hJ0 (i + 1, ()) ml ?_
            wp_unfold
            refine ih (i + 1, ()) ml
              (by dsimp only; rw [hi1']; exact Nat.sub_lt_sub_left hilt (Nat.lt_succ_self _))
              ⟨rfl, by rw [hi1']; exact Nat.le_succ_of_le hi1, by rw [hi1']; exact hilt, ?_⟩
            rw [hi1', hEq, utf8_step_ascii hilt hbd hlt128]
          · have hge128 : ¬ ((bs[i.toNat]'hiBd).toNat < 128) :=
              Nat.not_lt_of_le (u8_ge_of_bv64_ult_false (k := 128) (by decide) hnasc)
            rintro ⟨J1j, ⟨⟩⟩ ⟨hJ1j, ⟨⟩⟩
            have hStepJ1j : ∀ i' : BitVec 64,
                i'.toNat > i.toNat → i'.toNat ≤ pos.toNat + len.toNat →
                utf8ValidList ((bs.drop pos.toNat).take len.toNat) =
                  utf8ValidList ((bs.drop i'.toNat).take (pos.toNat + len.toNat - i'.toNat)) →
                J1j (i', ()) ml := fun i' hgt hle hEq' => by
              refine hJ1j (i', ()) ml ?_; wp_unfold
              refine hJ0 (i', ()) ml ?_; wp_unfold
              exact ih (i', ()) ml (by dsimp only; exact Nat.sub_lt_sub_left hilt hgt)
                ⟨rfl, Nat.le_trans hi1 (Nat.le_of_lt hgt), hle, hEq'⟩
            wp_unfold
            rintro ⟨J1, ⟨⟩⟩ ⟨hJ1, ⟨⟩⟩
            have hNot2 : ¬ (194 ≤ (bs[i.toNat]'hiBd).toNat ∧
                (bs[i.toNat]'hiBd).toNat ≤ 223) → J1 () ml := fun hn2 => by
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
              have hNot3 : ¬ (224 ≤ (bs[i.toNat]'hiBd).toNat ∧
                  (bs[i.toNat]'hiBd).toNat ≤ 239) → J2 () ml := fun hn3 => by
                refine hJ2 () ml ?_
                wp_unfold
                have hNot4 : ¬ (240 ≤ (bs[i.toNat]'hiBd).toNat ∧
                    (bs[i.toNat]'hiBd).toNat ≤ 244) → Q (0#64, ()) ml := fun hn4 =>
                  hfail (hEq.trans (utf8_fail_invalid_lead hilt hbd hge128 hn2 hn3 hn4))
                refine ⟨fun h4lo => ?_, fun hn4lo => hNot4 (fun h =>
                  Nat.not_le_of_lt (u8_lt_of_bv64_ule_lhs_false (k := 240) (by decide) hn4lo) h.1)⟩
                have hb4lo := u8_le_of_bv64_ule_lhs (k := 240) (by decide) h4lo
                refine ⟨fun h4hi => ?_, fun hn4hi => hNot4 (fun h =>
                  Nat.not_le_of_lt (u8_gt_of_bv64_ule_false (k := 244) (by decide) hn4hi) h.2)⟩
                have hb4hi := u8_le_of_bv64_ule (k := 244) (by decide) h4hi
                refine ⟨fun htr => ?_, fun hntr => ?_⟩
                · have hrem : pos.toNat + len.toNat - i.toNat < 4 := by
                    have := nat_lt_of_bv64_ult htr; rw [hsub] at this; exact this
                  exact hfail (hEq.trans (utf8_fail_trunc4 hilt hrem hbd ⟨hb4lo, hb4hi⟩))
                · have hilt3 : i.toNat + 3 < pos.toNat + len.toNat := by
                    have := nat_le_of_bv64_ult_false hntr; rw [hsub] at this
                    exact add_lt_of_le_sub this
                  have hi3Bd : i.toNat + 3 < bs.length := Nat.lt_of_lt_of_le hilt3 hbd
                  have hi2Bd : i.toNat + 2 < bs.length := Nat.lt_trans (Nat.lt_succ_self _) hi3Bd
                  have hi1Bd : i.toNat + 1 < bs.length := Nat.lt_trans (Nat.lt_succ_self _) hi2Bd
                  refine load_bytes_step buf (i.toNat + 1) hi1Bd h64 hm
                    (bv64_ptr_add_ofNat buf i 1 (hadd64 1 (by decide))) ?_
                  refine load_bytes_step buf (i.toNat + 2) hi2Bd h64 hm
                    (bv64_ptr_add_ofNat buf i 2 (hadd64 2 (by decide))) ?_
                  refine load_bytes_step buf (i.toNat + 3) hi3Bd h64 hm
                    (bv64_ptr_add_ofNat buf i 3 (hadd64 3 (by decide))) ?_
                  refine ⟨fun hbad1 => ?_, fun hok1 => ?_⟩
                  · exact hfail (hEq.trans (utf8_fail_4byte_bad hilt3 hbd ⟨hb4lo, hb4hi⟩
                      (Or.inl (u8_is_cont_false hbad1))))
                  · have hc1 := u8_is_cont_true hok1
                    refine ⟨fun hbad2 => ?_, fun hok2 => ?_⟩
                    · exact hfail (hEq.trans (utf8_fail_4byte_bad hilt3 hbd ⟨hb4lo, hb4hi⟩
                        (Or.inr (Or.inl (u8_is_cont_false hbad2)))))
                    · have hc2 := u8_is_cont_true hok2
                      refine ⟨fun hbad3 => ?_, fun hok3 => ?_⟩
                      · exact hfail (hEq.trans (utf8_fail_4byte_bad hilt3 hbd ⟨hb4lo, hb4hi⟩
                          (Or.inr (Or.inr (Or.inl (u8_is_cont_false hbad3))))))
                      · have hc3 := u8_is_cont_true hok3
                        rintro ⟨J4a, ⟨⟩⟩ ⟨hJ4a, ⟨⟩⟩
                        have h4a : ¬ ((bs[i.toNat]'hiBd).toNat = 0xF0 ∧
                            (bs[i.toNat + 1]'hi1Bd).toNat < 0x90) →
                            J4a () ml := fun hnoF0 => by
                          refine hJ4a () ml ?_
                          wp_unfold
                          rintro ⟨J4b, ⟨⟩⟩ ⟨hJ4b, ⟨⟩⟩
                          have h4b : ¬ ((bs[i.toNat]'hiBd).toNat = 0xF4 ∧
                              0x90 ≤ (bs[i.toNat + 1]'hi1Bd).toNat) →
                              J4b () ml := fun hnoF4 => by
                            refine hJ4b () ml ?_
                            wp_unfold
                            have hi4' : (i + 4).toNat = i.toNat + 4 :=
                              bv_add_ofNat_toNat (a := i) (n := 4) (hadd64 4 (by decide))
                            exact hStepJ2j (i + 4)
                              (by rw [hi4']; exact Nat.lt_add_of_pos_right (by decide))
                              (by rw [hi4']; exact hilt3) (by
                              rw [hi4', hEq, utf8_step_4byte_ok hilt3 hbd ⟨hb4lo, hb4hi⟩
                                hc1 hc2 hc3 hnoF0 hnoF4])
                          wp_unfold
                          refine ⟨fun hF4 => ⟨fun hb1ge => ?_, fun hb1lt => h4b (fun h =>
                            Nat.not_le_of_lt (u8_lt_of_bv64_ule_lhs_false (k := 0x90)
                              (by decide) hb1lt) h.2)⟩, fun hneF4 => h4b (fun h =>
                                u8_ne_of_bv64_ne (k := 0xF4) (by decide) hneF4 h.1)⟩
                          exact hfail (hEq.trans (utf8_fail_4byte_bad hilt3 hbd ⟨hb4lo, hb4hi⟩
                            (Or.inr (Or.inr (Or.inr (Or.inr
                              ⟨u8_eq_of_bv64_eq (by decide) hF4,
                               u8_le_of_bv64_ule_lhs (k := 0x90) (by decide) hb1ge⟩))))))
                        wp_unfold
                        refine ⟨fun hF0 => ⟨fun hb1lt => ?_, fun hb1ge => h4a (fun h =>
                          Nat.not_lt_of_le (u8_ge_of_bv64_ult_false (k := 0x90)
                            (by decide) hb1ge) h.2)⟩,
                          fun hneF0 => h4a (fun h =>
                            u8_ne_of_bv64_ne (k := 0xF0) (by decide) hneF0 h.1)⟩
                        exact hfail (hEq.trans (utf8_fail_4byte_bad hilt3 hbd ⟨hb4lo, hb4hi⟩
                          (Or.inr (Or.inr (Or.inr (Or.inl
                            ⟨u8_eq_of_bv64_eq (by decide) hF0,
                             u8_lt_of_bv64_ult (k := 0x90) (by decide) hb1lt⟩))))))
              wp_unfold
              refine ⟨fun h3lo => ?_, fun hn3lo => hNot3 (fun h =>
                Nat.not_le_of_lt (u8_lt_of_bv64_ule_lhs_false (k := 224) (by decide) hn3lo) h.1)⟩
              have hb3lo := u8_le_of_bv64_ule_lhs (k := 224) (by decide) h3lo
              refine ⟨fun h3hi => ?_, fun hn3hi => hNot3 (fun h =>
                Nat.not_le_of_lt (u8_gt_of_bv64_ule_false (k := 239) (by decide) hn3hi) h.2)⟩
              have hb3hi := u8_le_of_bv64_ule (k := 239) (by decide) h3hi
              refine ⟨fun htr => ?_, fun hntr => ?_⟩
              · have hrem : pos.toNat + len.toNat - i.toNat < 3 := by
                  have := nat_lt_of_bv64_ult htr; rw [hsub] at this; exact this
                exact hfail (hEq.trans (utf8_fail_trunc3 hilt hrem hbd ⟨hb3lo, hb3hi⟩))
              · have hilt2 : i.toNat + 2 < pos.toNat + len.toNat := by
                  have := nat_le_of_bv64_ult_false hntr; rw [hsub] at this
                  exact add_lt_of_le_sub this
                have hi2Bd : i.toNat + 2 < bs.length := Nat.lt_of_lt_of_le hilt2 hbd
                have hi1Bd : i.toNat + 1 < bs.length := Nat.lt_trans (Nat.lt_succ_self _) hi2Bd
                refine load_bytes_step buf (i.toNat + 1) hi1Bd h64 hm
                  (bv64_ptr_add_ofNat buf i 1 (hadd64 1 (by decide))) ?_
                refine load_bytes_step buf (i.toNat + 2) hi2Bd h64 hm
                  (bv64_ptr_add_ofNat buf i 2 (hadd64 2 (by decide))) ?_
                refine ⟨fun hbad1 => ?_, fun hok1 => ?_⟩
                · exact hfail (hEq.trans (utf8_fail_3byte_bad hilt2 hbd ⟨hb3lo, hb3hi⟩
                    (Or.inl (u8_is_cont_false hbad1))))
                · have hc1 := u8_is_cont_true hok1
                  refine ⟨fun hbad2 => ?_, fun hok2 => ?_⟩
                  · exact hfail (hEq.trans (utf8_fail_3byte_bad hilt2 hbd ⟨hb3lo, hb3hi⟩
                      (Or.inr (Or.inl (u8_is_cont_false hbad2)))))
                  · have hc2 := u8_is_cont_true hok2
                    rintro ⟨J3a, ⟨⟩⟩ ⟨hJ3a, ⟨⟩⟩
                    have h3a : ¬ ((bs[i.toNat]'hiBd).toNat = 0xE0 ∧
                        (bs[i.toNat + 1]'hi1Bd).toNat < 0xA0) → J3a () ml :=
                        fun hnoE0 => by
                      refine hJ3a () ml ?_
                      wp_unfold
                      rintro ⟨J3b, ⟨⟩⟩ ⟨hJ3b, ⟨⟩⟩
                      have h3b : ¬ ((bs[i.toNat]'hiBd).toNat = 0xED ∧
                          0xA0 ≤ (bs[i.toNat + 1]'hi1Bd).toNat) → J3b () ml :=
                          fun hnoED => by
                        refine hJ3b () ml ?_
                        wp_unfold
                        have hi3' : (i + 3).toNat = i.toNat + 3 :=
                          bv_add_ofNat_toNat (a := i) (n := 3) (hadd64 3 (by decide))
                        exact hStepJ2j (i + 3)
                          (by rw [hi3']; exact Nat.lt_add_of_pos_right (by decide))
                          (by rw [hi3']; exact hilt2) (by
                          rw [hi3', hEq,
                            utf8_step_3byte_ok hilt2 hbd ⟨hb3lo, hb3hi⟩ hc1 hc2 hnoE0 hnoED])
                      wp_unfold
                      refine ⟨fun hED => ⟨fun hb1ge => ?_, fun hb1lt => h3b (fun h =>
                        Nat.not_le_of_lt (u8_lt_of_bv64_ule_lhs_false (k := 0xA0)
                          (by decide) hb1lt) h.2)⟩, fun hneED => h3b (fun h =>
                          u8_ne_of_bv64_ne (k := 0xED) (by decide) hneED h.1)⟩
                      exact hfail (hEq.trans (utf8_fail_3byte_bad hilt2 hbd ⟨hb3lo, hb3hi⟩
                        (Or.inr (Or.inr (Or.inr
                          ⟨u8_eq_of_bv64_eq (by decide) hED,
                           u8_le_of_bv64_ule_lhs (k := 0xA0) (by decide) hb1ge⟩)))))
                    wp_unfold
                    refine ⟨fun hE0 => ⟨fun hb1lt => ?_, fun hb1ge => h3a (fun h =>
                      Nat.not_lt_of_le (u8_ge_of_bv64_ult_false (k := 0xA0)
                        (by decide) hb1ge) h.2)⟩,
                      fun hneE0 => h3a (fun h =>
                        u8_ne_of_bv64_ne (k := 0xE0) (by decide) hneE0 h.1)⟩
                    exact hfail (hEq.trans (utf8_fail_3byte_bad hilt2 hbd ⟨hb3lo, hb3hi⟩
                      (Or.inr (Or.inr (Or.inl
                        ⟨u8_eq_of_bv64_eq (by decide) hE0,
                         u8_lt_of_bv64_ult (k := 0xA0) (by decide) hb1lt⟩)))))
            wp_unfold
            refine ⟨fun h2lo => ?_, fun hn2lo => hNot2 (fun h =>
              Nat.not_le_of_lt (u8_lt_of_bv64_ule_lhs_false (k := 194) (by decide) hn2lo) h.1)⟩
            have hb2lo := u8_le_of_bv64_ule_lhs (k := 194) (by decide) h2lo
            refine ⟨fun h2hi => ?_, fun hn2hi => hNot2 (fun h =>
              Nat.not_le_of_lt (u8_gt_of_bv64_ule_false (k := 223) (by decide) hn2hi) h.2)⟩
            have hb2hi := u8_le_of_bv64_ule (k := 223) (by decide) h2hi
            refine ⟨fun htr => ?_, fun hntr => ?_⟩
            · have hrem : pos.toNat + len.toNat - i.toNat < 2 := by
                have := nat_lt_of_bv64_ult htr; rw [hsub] at this; exact this
              exact hfail (hEq.trans (utf8_fail_trunc2 hilt hrem hbd ⟨hb2lo, hb2hi⟩))
            · have hilt1 : i.toNat + 1 < pos.toNat + len.toNat := by
                have := nat_le_of_bv64_ult_false hntr; rw [hsub] at this
                exact add_lt_of_le_sub this
              have hi1Bd : i.toNat + 1 < bs.length := Nat.lt_of_lt_of_le hilt1 hbd
              refine load_bytes_step buf (i.toNat + 1) hi1Bd h64 hm
                (bv64_ptr_add_ofNat buf i 1 (hadd64 1 (by decide))) ?_
              refine ⟨fun hbad => ?_, fun hok => ?_⟩
              · exact hfail (hEq.trans (utf8_fail_2byte_cont hilt1 hbd ⟨hb2lo, hb2hi⟩
                  (u8_is_cont_false hbad)))
              · have hc1 := u8_is_cont_true hok
                have hi2' : (i + 2).toNat = i.toNat + 2 :=
                  bv_add_ofNat_toNat (a := i) (n := 2) (hadd64 2 (by decide))
                exact hStepJ1j (i + 2)
                  (by rw [hi2']; exact Nat.lt_add_of_pos_right (by decide))
                  (by rw [hi2']; exact hilt1) (by
                  rw [hi2', hEq, utf8_step_2byte_ok hilt1 hbd ⟨hb2lo, hb2hi⟩ hc1])
        · -- i >= end: finished, valid!
          have hieq : i.toNat = pos.toNat + len.toNat :=
            Nat.le_antisymm hi2 (by have := nat_le_of_bv64_ult_false hge; rwa [hend] at this)
          have hv : utf8ValidList ((bs.drop pos.toNat).take len.toNat) = true := by
            rw [hEq, hieq, Nat.sub_self, List.take_zero]; rfl
          dsimp only [vals, Arg.val]
          simp only [hv, ↓reduceIte] at hQ
          exact hQ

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
          tactic =>
            exact ⟨dbs, rfl, Nat.zero_le _, rfl,
              by rw [show (0 : BitVec 64).toNat = 0 by decide]; simp only [List.take_zero], hm⟩
      · rcases hinv with ⟨dbs', hd'l, hile, hpre, hcop, hml⟩
        sym =>
          fsteps
          · tactic => wnf_omega
          · tactic =>
              rename_i _ ld _ pk hpk hpkLen _
              have hilt : i.toNat < n.toNat := by wnf_omega
              have hi1 : (i + 1).toNat = i.toNat + 1 :=
                bv_add_ofNat_toNat (a := i) (n := 1) (by wnf_omega)
              have hbEq : Int.toBytes 1 ld.toInt = [sbs[soff.toNat + i.toNat]'(by wnf_omega)] := by
                have hld :
                    ld = BitVec.ofNat 8 (sbs[soff.toNat + i.toNat]'(by wnf_omega)).toNat :=
                  bv8_ofInt_ofBytes_take1_drop (bs := sbs) (k := soff.toNat + i.toNat)
                    (by wnf_omega)
                rw [hld, toBytes1_ofNat8]
              have hpkSet : pk = dbs'.set (doff.toNat + i.toNat)
                  (sbs[soff.toNat + i.toNat]'(by wnf_omega)) := by
                rw [hpk, hbEq, bytes_set_splice (by wnf_omega)]
              refine ⟨pk, by rw [hpkLen, hd'l], by wnf_omega, ?_, ?_, by framecalc⟩
              · rw [hpkSet, ← hpre]; exact list_take_set_of_le dbs' _ (by wnf_omega)
              · rw [hpkSet, hi1]
                exact list_drop_take_set_copy dbs' sbs (by wnf_omega) (by wnf_omega) hcop
          · tactic =>
              have hieq : i.toNat = n.toNat := by wnf_omega
              have hret : doff + n = BitVec.ofNat 64 (doff.toNat + n.toNat) :=
                BitVec.eq_of_toNat_eq (by
                  rw [bv64_add_bv_toNat (by wnf_omega), BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by wnf_omega)])
              rw [hret]
              exact hQ dbs' ml hd'l hpre (hieq ▸ hcop) hml

private theorem encodeFixedLENat_getElem :
    ∀ (k v i : Nat) (hi : i < k),
      (encodeFixedLENat k v)[i]'(by rw [encodeFixedLENat_length]; exact hi) =
        UInt8.ofNat ((v / 256 ^ i) % 256)
  | 0, _, _, hi => by wnf_omega
  | k + 1, v, 0, _ => by
    simp only [encodeFixedLENat, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
  | k + 1, v, i + 1, hi => by
    simp only [encodeFixedLENat, List.getElem_cons_succ,
      encodeFixedLENat_getElem k (v / 256) i (by wnf_omega), Nat.div_div_eq_div_mul,
      Nat.pow_succ, Nat.mul_comm]

private theorem div_mod_pow256_mod (v k j : Nat) (hjk : j < k) :
    (v % 256 ^ k) / 256 ^ j % 256 = (v / 256 ^ j) % 256 := by
  have hpow : 256 ^ k = 256 ^ j * (256 * 256 ^ (k - j - 1)) := by
    rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]; congr 1; wnf_omega
  have h1 : v = v % 256 ^ k + 256 ^ k * (v / 256 ^ k) := (Nat.mod_add_div _ _).symm
  have h2 : v / 256 ^ j =
      (v % 256 ^ k) / 256 ^ j + 256 * (256 ^ (k - j - 1) * (v / 256 ^ k)) := by
    have h3 : 256 ^ k * (v / 256 ^ k) =
        256 ^ j * (256 * (256 ^ (k - j - 1) * (v / 256 ^ k))) := by
      rw [hpow, Nat.mul_assoc, Nat.mul_assoc]
    have hpos : 0 < 256 ^ j := Nat.pow_pos (by decide)
    conv => lhs; rw [h1, h3]
    rw [Nat.add_mul_div_left _ _ hpos]
  rw [h2, Nat.add_mul_mod_self_left]

theorem bare_write_fixed_le_wp (Γ : Env) :
    ∀ xs m Q X, writeFixedLeSpec xs m Q X → Func.wp Γ bare_write_fixed_le_body xs m Q X := by
  rintro ⟨out, pos, cap, k, val, ⟨⟩⟩ mem Q X ⟨obs, R, hm, hcap, hposLe, hfit, hk1248, hQ⟩
  have hkLe : k.toNat ≤ 8 := by rcases hk1248 with h | h | h | h <;> wnf_omega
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
                exact ⟨obs, rfl, Nat.zero_le _,
                  by rw [show (0 : BitVec 64).toNat = 0 by decide, Nat.pow_zero, Nat.div_one],
                  rfl, fun _ hj => absurd hj (by
                    rw [show (0 : BitVec 64).toNat = 0 by decide]
                    exact Nat.not_lt_zero _),
                  hm⟩
          · rcases hinv with ⟨obs', ho'l, hile, hvEq, hpre, hbytes, hml⟩
            sym =>
              fsteps
              · tactic => wnf_omega
              · tactic =>
                  rename_i _ _ pk hpk hpkLen _
                  have hilt : i.toNat < k.toNat := by wnf_omega
                  have hi1 : (i + 1).toNat = i.toNat + 1 :=
                    bv_add_ofNat_toNat (a := i) (n := 1) (by wnf_omega)
                  have hv8 : (v >>> (8 : Nat)).toNat = val.toNat / 256 ^ (i.toNat + 1) := by
                    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hvEq,
                      show (2 : Nat) ^ 8 = 256 by decide, Nat.div_div_eq_div_mul, Nat.pow_succ]
                  have hbEq : Int.toBytes 1 (BitVec.setWidth 8 (v &&& 255#64)).toInt =
                      [UInt8.ofNat ((val.toNat / 256 ^ i.toNat) % 256)] := by
                    have hmod : (v &&& 255#64).toNat = v.toNat % 256 := by
                      rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
                        Nat.and_two_pow_sub_one_eq_mod]
                    rw [toBytes1_setWidth8, hmod, hvEq,
                      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
                  have hpkSet : pk = obs'.set (pos.toNat + i.toNat)
                      (UInt8.ofNat ((val.toNat / 256 ^ i.toNat) % 256)) := by
                    rw [hpk, hbEq, bytes_set_splice (by wnf_omega)]
                  refine ⟨pk, by rw [hpkLen, ho'l], by wnf_omega, by rw [hi1]; exact hv8, ?_, ?_,
                    by framecalc⟩
                  · rw [hpkSet, ← hpre]; exact list_take_set_of_le obs' _ (by wnf_omega)
                  · intro j hj
                    rw [hi1] at hj
                    rw [hpkSet]
                    by_cases hjeq : j = i.toNat
                    · subst hjeq
                      rw [List.getElem?_set_self (by wnf_omega)]
                    · rw [List.getElem?_set_ne (by wnf_omega : pos.toNat + i.toNat ≠ pos.toNat + j)]
                      exact hbytes j (by wnf_omega)
              · tactic =>
                  have hieq : i.toNat = k.toNat := by wnf_omega
                  have hret : pos + k = BitVec.ofNat 64 (pos.toNat + k.toNat) :=
                    BitVec.eq_of_toNat_eq (by
                      rw [bv64_add_bv_toNat (by wnf_omega), BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by wnf_omega)])
                  rw [hret]
                  refine hQ obs' ml ho'l hpre ?_ hml
                  apply List.ext_getElem
                  · simp only [encodeFixedLE, List.toList_data_toByteArray, List.length_take,
                      List.length_drop, ho'l, encodeFixedLENat_length]; wnf_omega
                  · intro j hj1 hj2
                    simp only [List.getElem_take, List.getElem_drop, encodeFixedLE,
                      List.toList_data_toByteArray]
                    have hjl : j < k.toNat := by
                      simp only [List.length_take, List.length_drop] at hj1; wnf_omega
                    have hbj := hbytes j (by wnf_omega)
                    rw [List.getElem?_eq_getElem (by wnf_omega), Option.some.injEq] at hbj
                    rw [hbj, encodeFixedLENat_getElem k.toNat (val.toNat % 256 ^ k.toNat) j hjl]
                    congr 1
                    exact (div_mod_pow256_mod val.toNat k.toNat j hjl).symm
  · simp only [hfits, ↓reduceIte] at hQ
    sym => fsteps

end

end LeanQbe.T.Frontend.Bare.Vm
