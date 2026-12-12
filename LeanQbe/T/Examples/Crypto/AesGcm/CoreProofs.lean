/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.AesGcm.Program
public import LeanQbe.T.Examples.Crypto.AesBitsliced.Functional
public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.SemExt.CT
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Core Marshaling, Well-Formedness, & Lower Function Proofs (`AesGcm.CoreProofs`)

Shared foundation (`<= std3`, complete, `0` ISA imports) for `AesGcm.Functional`:
1. Byte-slice, big-endian `bswap32`/`bswap64`, and `word8Array` marshaling lemmas.
2. `Fn.Wf` for all 11 new functions, `aesGcmMod_acyclic`, and static `aesGcmMod_doitSafe`.
3. Separation-logic specifications for all 11 new functions and 20-function `aesGcmEnv`.
4. `Func.wp` proofs for `gcm_ct_eq16`, `gcm_memzero`, `gcm_ct_mask_bytes`, `gcm_ghash_step`,
   `gcm_ghash_feed`, and `gcm_gctr_core`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Crypto.AesGcm

open Std.ExtHashMap LeanQbe.Bedrock2.Test
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.SemExt LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Crypto.AesBitsliced
open scoped LeanQbe.T.FC

/-! ## 1. Byte-Slice, Big-Endian `bswap`, & `word8Array` Marshaling Lemmas -/

theorem bv64_add_ofNat_nat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem bv64_ofNat_ult_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ((BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true) ↔ a < b := by
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bv64_cultl_step1 {k n : Nat} (hn : n < 2 ^ 64) (hk : k < n) :
    BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) ∧
    (((BitVec.ofNat 64 k + 1#64).ult (BitVec.ofNat 64 n) = true) → k + 1 < n) ∧
    (((BitVec.ofNat 64 k + 1#64).ult (BitVec.ofNat 64 n) = false) → k + 1 = n) := by
  have heq : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_nat]
  have hiff := bv64_ofNat_ult_iff (by omega : k + 1 < 2 ^ 64) hn
  refine ⟨heq, fun ht => hiff.mp (heq ▸ ht), fun hf => ?_⟩
  have hnot : ¬ k + 1 < n := fun h => by
    have ht := hiff.mpr h; rw [heq] at hf; rw [hf] at ht; cases ht
  omega

theorem take_append_drop_set {α : Type} (xs ys : List α) (k : Nat)
    (hk : k < xs.length) (hlen : xs.length = ys.length) :
    (xs.take k ++ ys.drop k).set k xs[k] = xs.take (k + 1) ++ ys.drop (k + 1) := by
  have hky : k < ys.length := hlen ▸ hk
  have htk : (xs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  rw [List.drop_eq_getElem_cons hky, List.set_append_right _ _ (by rw [htk]; exact Nat.le_refl k),
    htk, Nat.sub_self, List.set_cons_zero, List.take_succ_eq_append_getElem hk, List.append_assoc,
    List.singleton_append]

theorem storeu8_At {base : BitVec 64} {bs : List UInt8} {i : Nat} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    storeOk m i8 (base + BitVec.ofNat 64 i) ∧
      (Eq ((bs.set i (UInt8.ofNat v.toNat)).At base) ⋆ R)
        (storeMem m i8 (base + BitVec.ofNat 64 i) v) := by
  have hwrap : ∀ (x : UInt8) (w64 : BitVec 64), w64.toNat = x.toNat →
      Eq ((bs.take i ++ ([x] ++ bs.drop (i + 1))).At base) =
        (byte1 (base + BitVec.ofNat 64 i) w64 ⋆
          (Eq ((bs.take i).At base) ⋆
            Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1)))) := by
    intro x w64 hw
    have hb : byte1 (base + BitVec.ofNat 64 i) w64 = Eq ([x].At (base + BitVec.ofNat 64 i)) := by
      unfold byte1; rw [hw, toBytes_u8]
    rw [eq_append_At base (bs.take i) ([x] ++ bs.drop (i + 1))
          (by simp [List.length_take_of_le (Nat.le_of_lt hi)]; omega),
        List.length_take_of_le (Nat.le_of_lt hi),
        eq_append_At (base + BitVec.ofNat 64 i) [x] (bs.drop (i + 1)) (by simp; omega), hb]
    simp only [List.length_singleton]; ac_rfl
  have hsplit : bs = bs.take i ++ ([bs[i]] ++ bs.drop (i + 1)) := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hold : (BitVec.ofNat 64 bs[i].toNat).toNat = bs[i].toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans bs[i].toNat_lt (by decide))]
  have hnew : (v.setWidth 64).toNat = (UInt8.ofNat v.toNat).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide)),
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt v.isLt]
  have hmCell :
      (byte1 (base + BitVec.ofNat 64 i) (BitVec.ofNat 64 bs[i].toNat) ⋆
        ((Eq ((bs.take i).At base) ⋆
          Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1))) ⋆ R)) m := by
    rw [hsplit, hwrap bs[i] _ hold] at hm; exact sep_ac hm
  obtain ⟨hok, hm'⟩ := store_byte1 v hmCell
  have hset : bs.set i (UInt8.ofNat v.toNat) =
      bs.take i ++ ([UInt8.ofNat v.toNat] ++ bs.drop (i + 1)) := by
    have h1 := (List.take_append_drop i (bs.set i (UInt8.ofNat v.toNat))).symm
    rw [List.take_set_of_le (Nat.le_refl i), List.drop_eq_getElem_cons (by simp [hi]),
      List.getElem_set_self, List.drop_set_of_lt (Nat.lt_succ_self i)] at h1; simpa using h1
  refine ⟨hok, ?_⟩
  rw [hset, hwrap (UInt8.ofNat v.toNat) (v.setWidth 64) hnew]; exact sep_ac hm'

private theorem uint8_bv8_xor (a b : UInt8) :
    UInt8.ofNat ((BitVec.ofNat 8 a.toNat ^^^ BitVec.ofNat 8 b.toNat).toNat) = a ^^^ b := by
  have hb : ∀ x : UInt8, BitVec.ofNat 8 x.toNat = x.toBitVec := fun x =>
    BitVec.eq_of_toNat_eq (by
      change (BitVec.ofNat 8 x.toNat).toNat = x.toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.toNat_lt])
  rw [hb a, hb b]
  exact UInt8.eq_of_toBitVec_eq (by
    change BitVec.ofNat 8 (a.toBitVec ^^^ b.toBitVec).toNat = a.toBitVec ^^^ b.toBitVec
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])

private theorem xorBytes_getElem :
    ∀ (xs ys : List UInt8) (k : Nat) (hx : k < xs.length) (hy : k < ys.length),
      (xorBytes xs ys)[k]'(by
        have h : (xorBytes xs ys).length = min xs.length ys.length := by
          clear hx hy
          induction xs generalizing ys with
          | nil => simp [xorBytes]
          | cons x xs ih =>
            cases ys with
            | nil => simp [xorBytes]
            | cons y ys => simp [xorBytes, ih ys, Nat.succ_min_succ]
        omega) = xs[k] ^^^ ys[k]
  | [], _, k, hx, _ => by simp at hx
  | _, [], k, _, hy => by simp at hy
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: xs, _ :: ys, k + 1, hx, hy =>
      xorBytes_getElem xs ys k (by simpa using hx) (by simpa using hy)

theorem bv64_or_xor_eq_zero_iff (a0 a1 b0 b1 : BitVec 64) :
    ((a0 ^^^ b0) ||| (a1 ^^^ b1)) = 0#64 ↔ a0 = b0 ∧ a1 = b1 := by
  constructor
  · intro h
    have hb : ∀ i (hi : i < 64), a0[i] = b0[i] ∧ a1[i] = b1[i] := fun i _ => by
      simpa using congrArg (fun v => v[i]) h
    exact ⟨BitVec.eq_of_getElem_eq fun i hi => (hb i hi).1,
      BitVec.eq_of_getElem_eq fun i hi => (hb i hi).2⟩
  · rintro ⟨rfl, rfl⟩; simp

private theorem uint8_ofNat_div256 (m k : Nat) :
    UInt8.ofNat (((m : Int) / ((2 ^ (8 * k) : Nat) : Int) % 256).toNat) =
      UInt8.ofBitVec (BitVec.ofNat 8 (m >>> (8 * k))) := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  rw [← Int.natCast_ediv, show (256 : Int) = ((256 : Nat) : Int) from rfl,
    ← Int.natCast_emod, Int.toNat_natCast]
  change (UInt8.ofNat (m / 2 ^ (8 * k) % 256)).toNat = (BitVec.ofNat 8 (m >>> (8 * k))).toNat
  rw [UInt8.toNat_ofNat', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    show (2 ^ 8 : Nat) = 256 from rfl, Nat.mod_mod]

private theorem int_toBytes8_bswap64 (n : Nat) (hn : n < 2 ^ 64) :
    Int.toBytes 8 (bswap64 (BitVec.ofNat 64 n)).toNat = u64ToBEBytes n := by
  let w := bswap64 (BitVec.ofNat 64 n)
  have h8 : Int.toBytes 8 w.toNat = List.ofFn (fun s : Fin 8 =>
      UInt8.ofBitVec (byteOfU64LE w s)) := by
    have e : ∀ i : Nat, UInt8.ofNat (((w.toNat : Int) / ((2 ^ (8 * i) : Nat) : Int) % 256).toNat) =
        UInt8.ofBitVec (byteOfU64LE w i) := fun i => by
      rw [uint8_ofNat_div256]; rfl
    dsimp only [Int.toBytes, Int.take, Nat.toUInt8]
    have h28 : (2 : Int) ^ 8 = 256 := rfl
    have d2 : (w.toNat : Int) / 256 / 256 = (w.toNat : Int) / ((2 ^ (8 * 2) : Nat) : Int) := by
      omega
    have d3 : (w.toNat : Int) / 256 / 256 / 256 =
        (w.toNat : Int) / ((2 ^ (8 * 3) : Nat) : Int) := by omega
    have d4 : (w.toNat : Int) / 256 / 256 / 256 / 256 =
        (w.toNat : Int) / ((2 ^ (8 * 4) : Nat) : Int) := by omega
    have d5 : (w.toNat : Int) / 256 / 256 / 256 / 256 / 256 =
        (w.toNat : Int) / ((2 ^ (8 * 5) : Nat) : Int) := by omega
    have d6 : (w.toNat : Int) / 256 / 256 / 256 / 256 / 256 / 256 =
        (w.toNat : Int) / ((2 ^ (8 * 6) : Nat) : Int) := by omega
    have d7 : (w.toNat : Int) / 256 / 256 / 256 / 256 / 256 / 256 / 256 =
        (w.toNat : Int) / ((2 ^ (8 * 7) : Nat) : Int) := by omega
    simp only [h28, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.zero_add, List.ofFn_zero,
      List.cons.injEq, and_true]
    exact ⟨by simpa using e 0, by simpa using e 1, d2 ▸ e 2, d3 ▸ e 3,
      d4 ▸ e 4, d5 ▸ e 5, d6 ▸ e 6, d7 ▸ e 7⟩
  have hbyte : ∀ s : Nat, s < 8 →
      UInt8.ofBitVec (byteOfU64LE w s) = UInt8.ofNat ((n >>> (8 * (7 - s))) % 256) := by
    intro s hs; apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [UInt8.toBitVec_ofBitVec, byteOfU64LE_getLsbD _ s j hj,
      show w = bswap64 (BitVec.ofNat 64 n) from rfl, bswap64,
      packU64LE_getLsbD _ _ _ _ _ _ _ _ (8 * s + j) (by omega),
      show (8 * s + j) / 8 = s by omega, show (8 * s + j) % 8 = j by omega]
    have hm : ∀ k < 8, (byteOfU64LE (BitVec.ofNat 64 n) k).getLsbD j =
        (UInt8.ofNat ((n >>> (8 * k)) % 256)).toBitVec.getLsbD j := fun k _ => by
      rw [byteOfU64LE_getLsbD _ k j hj]
      change (BitVec.ofNat 64 n).getLsbD (8 * k + j) =
        (BitVec.ofNat 8 ((n >>> (8 * k)) % 256)).getLsbD j
      rw [BitVec.getLsbD, BitVec.getLsbD, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
        show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and, Nat.add_comm]
    rcases s with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
    all_goals (simp only; exact hm _ (by omega))
  simp only [List.ofFn_succ, Fin.val_zero, Fin.val_succ, List.ofFn_zero] at h8
  rw [h8, hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
    hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]; rfl

theorem bswapBits64_eq_bswap64 (x : BitVec 64) : bswapBits x = bswap64 x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [bswapBits, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and,
    bswapBits_go_getLsbD x 8 j hj, bswap64, packU64LE_getLsbD _ _ _ _ _ _ _ _ j hj]
  have hm : j % 8 < 8 := Nat.mod_lt j (by omega)
  have hd : j / 8 < 8 := by omega
  generalize j / 8 = d at hd ⊢
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  all_goals (simp only; rw [byteOfU64LE_getLsbD _ _ _ hm])
where
  bswapBits_go_getLsbD {w : Nat} (x : BitVec w) :
      ∀ (n j : Nat), j < 8 * n →
        (bswapBits.go x n).getLsbD j = x.getLsbD (8 * (n - 1 - j / 8) + j % 8)
    | 0, _, hj => absurd hj (by omega)
    | n + 1, j, hj => by
      simp only [bswapBits.go, BitVec.getLsbD_cast, BitVec.getLsbD_append]
      by_cases h8 : j < 8
      · simp only [h8, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
        congr 1; omega
      · simp only [h8, ↓reduceIte, bswapBits_go_getLsbD x n (j - 8) (by omega)]
        congr 1; omega

def bswap32 (w : BitVec 32) : BitVec 32 :=
  packU32LE (byteOfU32LE w 3) (byteOfU32LE w 2) (byteOfU32LE w 1) (byteOfU32LE w 0)

theorem bswapBits32_eq_bswap32 (x : BitVec 32) : bswapBits x = bswap32 x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [bswapBits, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and,
    bswapBits64_eq_bswap64.bswapBits_go_getLsbD x 4 j hj, bswap32, packU32LE_getLsbD _ _ _ _ j hj]
  have hm : j % 8 < 8 := Nat.mod_lt j (by omega)
  have hd : j / 8 < 4 := by omega
  generalize j / 8 = d at hd ⊢
  rcases d with _ | _ | _ | _ | _ <;> try omega
  all_goals (simp only; rw [byteOfU32LE_getLsbD _ _ _ hm])

theorem bswap32_bswap32 (w : BitVec 32) : bswap32 (bswap32 w) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  dsimp only [bswap32]
  rw [packU32LE_getLsbD _ _ _ _ j hj]
  have hbyte : ∀ s < 4,
      (byteOfU32LE (packU32LE (byteOfU32LE w 3) (byteOfU32LE w 2) (byteOfU32LE w 1)
        (byteOfU32LE w 0)) s).getLsbD (j % 8) = w.getLsbD (8 * (3 - s) + j % 8) := by
    intro s hs
    have hm : j % 8 < 8 := Nat.mod_lt j (by omega)
    rw [byteOfU32LE_getLsbD _ s _ hm, packU32LE_getLsbD _ _ _ _ _ (by omega),
      show (8 * s + j % 8) / 8 = s by omega, show (8 * s + j % 8) % 8 = j % 8 by omega]
    rcases s with _ | _ | _ | _ | _ <;> try omega
    all_goals (simp only; rw [byteOfU32LE_getLsbD _ _ _ hm])
  generalize hd : j / 8 = d
  rcases d with _ | _ | _ | _ | _ <;> try omega
  all_goals (simp only; rw [hbyte _ (by omega)]; congr 1; omega)

private theorem int_toBytes4_bswap32 (c : BitVec 32) :
    Int.toBytes 4 (bswap32 c).toNat = u32ToBEBytes c.toNat := by
  let w := bswap32 c
  have h4 : Int.toBytes 4 w.toNat =
      [UInt8.ofBitVec (byteOfU32LE w 0), UInt8.ofBitVec (byteOfU32LE w 1),
       UInt8.ofBitVec (byteOfU32LE w 2), UInt8.ofBitVec (byteOfU32LE w 3)] := by
    have e : ∀ i : Nat, UInt8.ofNat (((w.toNat : Int) / ((2 ^ (8 * i) : Nat) : Int) % 256).toNat) =
        UInt8.ofBitVec (byteOfU32LE w i) := fun i => by
      rw [uint8_ofNat_div256]; rfl
    dsimp only [Int.toBytes, Int.take, Nat.toUInt8]
    have h28 : (2 : Int) ^ 8 = 256 := rfl
    have d2 : (w.toNat : Int) / 256 / 256 = (w.toNat : Int) / ((2 ^ (8 * 2) : Nat) : Int) := by
      omega
    have d3 : (w.toNat : Int) / 256 / 256 / 256 =
        (w.toNat : Int) / ((2 ^ (8 * 3) : Nat) : Int) := by omega
    simp only [h28, List.cons.injEq, and_true]
    exact ⟨by simpa using e 0, by simpa using e 1, d2 ▸ e 2, d3 ▸ e 3⟩
  have hbyte : ∀ s : Nat, s < 4 →
      UInt8.ofBitVec (byteOfU32LE w s) = UInt8.ofNat ((c.toNat >>> (8 * (3 - s))) % 256) := by
    intro s hs; apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [UInt8.toBitVec_ofBitVec, byteOfU32LE_getLsbD _ s j hj,
      show w = bswap32 c from rfl, bswap32,
      packU32LE_getLsbD _ _ _ _ (8 * s + j) (by omega),
      show (8 * s + j) / 8 = s by omega, show (8 * s + j) % 8 = j by omega]
    have hm : ∀ k < 4, (byteOfU32LE c k).getLsbD j =
        (UInt8.ofNat ((c.toNat >>> (8 * k)) % 256)).toBitVec.getLsbD j := fun k _ => by
      rw [byteOfU32LE_getLsbD _ k j hj]
      change c.getLsbD (8 * k + j) = (BitVec.ofNat 8 ((c.toNat >>> (8 * k)) % 256)).getLsbD j
      have hp : (c.toNat >>> (8 * k)) % 256 < 256 := Nat.mod_lt _ (by decide)
      rw [BitVec.getLsbD, BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp,
        show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and, Nat.add_comm]
    rcases s with _ | _ | _ | _ | _ <;> try omega
    all_goals (simp only; exact hm _ (by omega))
  rw [h4, hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega)]; rfl

theorem int_toBytes_bswap32_toInt (c : BitVec 32) :
    Int.toBytes 4 (bswap32 c).toInt = u32ToBEBytes c.toNat := by
  have heq : (bswap32 c).toInt.take 32 = ((bswap32 c).toNat : Int).take 32 := by
    simp only [Int.take, BitVec.toInt_eq_msb_cond]
    cases (bswap32 c).msb
    · rfl
    · simp only [↓reduceIte]
      rw [show (2 : Int) ^ 32 = ((2 ^ 32 : Nat) : Int) from rfl, Int.sub_emod_right]
  rw [← Int.toBytes_emod 4 (bswap32 c).toInt, heq,
    Int.toBytes_emod 4 ((bswap32 c).toNat : Int), int_toBytes4_bswap32]

private theorem bswap64_xor (x y : BitVec 64) :
    bswap64 (x ^^^ y) = bswap64 x ^^^ bswap64 y := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_xor, bswap64, bswap64, bswap64,
    packU64LE_getLsbD _ _ _ _ _ _ _ _ j hj,
    packU64LE_getLsbD _ _ _ _ _ _ _ _ j hj,
    packU64LE_getLsbD _ _ _ _ _ _ _ _ j hj]
  have hm : j % 8 < 8 := Nat.mod_lt j (by omega)
  have hd : j / 8 < 8 := by omega
  generalize j / 8 = d at hd ⊢
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  all_goals
    simp only
    rw [byteOfU64LE_getLsbD _ _ _ hm, byteOfU64LE_getLsbD _ _ _ hm,
      byteOfU64LE_getLsbD _ _ _ hm, BitVec.getLsbD_xor]

theorem ghashBlock_xor_toWords64LE (a b : GhashBlock) :
    (a.xor b).toWords64LE =
      (a.toWords64LE.1 ^^^ b.toWords64LE.1, a.toWords64LE.2 ^^^ b.toWords64LE.2) := by
  simp only [GhashBlock.xor, GhashBlock.toWords64LE, bswap64_xor]

theorem AesBlock.ofBytes_toBytes (s : AesBlock) :
    AesBlock.ofBytes s.toBytes = s := by
  rcases s with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  simp [AesBlock.ofBytes, AesBlock.toBytes]

theorem AesBlock.toWords64LE_ofWords64LE (w0 w1 : BitVec 64) :
    (AesBlock.ofWords64LE w0 w1).toWords64LE = (w0, w1) := by
  have hp : ∀ w : BitVec 64, packU64LE (byteOfU64LE w 0) (byteOfU64LE w 1) (byteOfU64LE w 2)
      (byteOfU64LE w 3) (byteOfU64LE w 4) (byteOfU64LE w 5) (byteOfU64LE w 6)
      (byteOfU64LE w 7) = w := fun w => by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [packU64LE_getLsbD _ _ _ _ _ _ _ _ j hj]
    have hm : j % 8 < 8 := Nat.mod_lt j (by omega)
    have hd : j / 8 < 8 := by omega
    generalize hd' : j / 8 = d at hd
    rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
    all_goals
      simp only; rw [byteOfU64LE_getLsbD _ _ _ hm]; congr 1; omega
  dsimp only [AesBlock.ofWords64LE, AesBlock.toWords64LE]
  rw [hp w0, hp w1]

theorem GhashBlock.ofBytes_toBytes (g : GhashBlock) :
    GhashBlock.ofBytes g.toBytes = g := by
  dsimp only [GhashBlock.ofBytes, GhashBlock.toBytes]
  rw [AesBlock.ofBytes_toBytes, AesBlock.toWords64LE_ofWords64LE,
    GhashBlock.ofWords64LE_toWords64LE]

theorem eq_At_to_word8Array_aes16 (p : BitVec 64) (bs : List UInt8) (h : bs.length = 16) :
    let s := AesBlock.ofBytes bs
    Eq (bs.At p) = word8Array p [s.toWords64LE.1, s.toWords64LE.2] := by
  dsimp only
  rw [word8Array_eq p _ (by simp), AesBlock.bytesN8_toWords64LE, AesBlock.toBytes_ofBytes bs h]

theorem ghashBlock_word8Array_eq_At (p : BitVec 64) (g : GhashBlock) :
    word8Array p [g.toWords64LE.1, g.toWords64LE.2] = Eq (g.toBytes.At p) := by
  rw [word8Array_eq p _ (by simp), GhashBlock.toBytes_eq_bytesN8]

theorem aesBlock_word8Array_eq_At (p : BitVec 64) (s : AesBlock) :
    word8Array p [s.toWords64LE.1, s.toWords64LE.2] = Eq (s.toBytes.At p) := by
  rw [word8Array_eq p _ (by simp), AesBlock.bytesN8_toWords64LE]

theorem eq_At_to_word8Array_key32 (p : BitVec 64) (bs : List UInt8) (h : bs.length = 32) :
    let k : Aes256Key := ⟨AesBlock.ofBytes (bs.take 16), AesBlock.ofBytes (bs.drop 16)⟩
    Eq (bs.At p) =
      word8Array p
        [k.lo.toWords64LE.1, k.lo.toWords64LE.2, k.hi.toWords64LE.1, k.hi.toWords64LE.2] := by
  dsimp only
  rw [word8Array_eq p _ (by simp)]
  have hsplit : [((AesBlock.ofBytes (bs.take 16)).toWords64LE).1,
      ((AesBlock.ofBytes (bs.take 16)).toWords64LE).2,
      ((AesBlock.ofBytes (bs.drop 16)).toWords64LE).1,
      ((AesBlock.ofBytes (bs.drop 16)).toWords64LE).2] =
      [((AesBlock.ofBytes (bs.take 16)).toWords64LE).1,
       ((AesBlock.ofBytes (bs.take 16)).toWords64LE).2] ++
      [((AesBlock.ofBytes (bs.drop 16)).toWords64LE).1,
       ((AesBlock.ofBytes (bs.drop 16)).toWords64LE).2] := rfl
  rw [hsplit, bytesN8_append, AesBlock.bytesN8_toWords64LE, AesBlock.bytesN8_toWords64LE,
      AesBlock.toBytes_ofBytes _ (List.length_take_of_le (by omega)),
      AesBlock.toBytes_ofBytes _ (by rw [List.length_drop, h]),
      List.take_append_drop]

theorem bytesN8_xor_pair (a0 a1 b0 b1 : BitVec 64) :
    bytesN 8 [a0 ^^^ b0, a1 ^^^ b1] =
      xorBytes (bytesN 8 [a0, a1]) (bytesN 8 [b0, b1]) := by
  have he : ∀ x y : BitVec 64,
      Int.toBytes 8 (x ^^^ y).toNat = xorBytes (Int.toBytes 8 x.toNat) (Int.toBytes 8 y.toNat) := by
    have aux : ∀ k (u v : BitVec 64), Int.toBytes k (u ^^^ v).toNat =
        xorBytes (Int.toBytes k u.toNat) (Int.toBytes k v.toNat) := by
      intro k; induction k with
      | zero => intros; rfl
      | succ k ih =>
        intro u v; simp only [Int.toBytes, Int.take]
        have hu8 : UInt8.ofNat ((((u ^^^ v).toNat : Int) % 256).toNat) =
            UInt8.ofNat ((u.toNat : Int) % 256).toNat ^^^
            UInt8.ofNat ((v.toNat : Int) % 256).toNat := by
          have hmod : ∀ z : BitVec 64, ((z.toNat : Int) % 256).toNat = z.toNat % 256 := fun z => by
            rw [show (256 : Int) = ((256 : Nat) : Int) from rfl, ← Int.natCast_emod,
              Int.toNat_natCast]
          have hsw : ∀ z : BitVec 64, BitVec.ofNat 8 (z.toNat % 256) = z.setWidth 8 := fun z =>
            BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth])
          rw [hmod, hmod, hmod]; apply UInt8.eq_of_toBitVec_eq
          change BitVec.ofNat 8 ((u ^^^ v).toNat % 256) =
            BitVec.ofNat 8 (u.toNat % 256) ^^^ BitVec.ofNat 8 (v.toNat % 256)
          rw [hsw, hsw, hsw]; exact BitVec.eq_of_getElem_eq fun i hi => by simp
        have hdiv : ∀ z : BitVec 64, (z.toNat : Int) / (256 : Int) = ((z >>> 8).toNat : Int) :=
          fun z => by
            change (z.toNat : Int) / ((256 : Nat) : Int) = _
            rw [← Int.natCast_ediv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hsh : (u ^^^ v) >>> 8 = (u >>> 8) ^^^ (v >>> 8) :=
          BitVec.eq_of_getElem_eq fun _ _ => by simp
        change UInt8.ofNat ((((u ^^^ v).toNat : Int) % 2 ^ 8).toNat) ::
            Int.toBytes k (((u ^^^ v).toNat : Int) / (256 : Int)) =
          xorBytes
            (UInt8.ofNat (((u.toNat : Int) % 2 ^ 8).toNat) ::
              Int.toBytes k ((u.toNat : Int) / (256 : Int)))
            (UInt8.ofNat (((v.toNat : Int) % 2 ^ 8).toNat) ::
              Int.toBytes k ((v.toNat : Int) / (256 : Int)))
        rw [show (2 : Int) ^ 8 = 256 from rfl, hu8]
        rw [hdiv (u ^^^ v), hdiv u, hdiv v, hsh, ih]; rfl
    exact aux 8
  simp only [bytesN, List.flatMap_cons, List.flatMap_nil, List.append_nil, he]
  exact (xorBytes_append_left (by simp [Int.toBytes_length])).symm

theorem inc32Block_toBytes {iv12 : List UInt8} (h12 : iv12.length = 12) (ctr : BitVec 32) :
    (inc32Block iv12 ctr).toBytes = iv12 ++ u32ToBEBytes ctr.toNat := by
  dsimp only [inc32Block]
  rw [List.take_of_length_le (by omega),
    AesBlock.toBytes_ofBytes _ (by simp [h12, u32ToBEBytes_length])]

theorem bv64_lshr4 {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 4 = BitVec.ofNat 64 (n / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem bv64_shl4 {nb : Nat} (h16 : 16 * nb < 2 ^ 64) :
    BitVec.ofNat 64 nb <<< 4 = BitVec.ofNat 64 (16 * nb) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nb < 2 ^ 64),
    Nat.shiftLeft_eq, show nb * 2 ^ 4 = 16 * nb by omega,
    Nat.mod_eq_of_lt h16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16]

theorem bv64_and15 {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& (15 : BitVec 64) = BitVec.ofNat 64 (n % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    show (15 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn)]

theorem bv64_shl3 {n : Nat} (h8 : 8 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.shiftLeft_eq, show n * 2 ^ 3 = 8 * n by omega,
    Nat.mod_eq_of_lt h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8]

theorem eq_At_to_region_sep {p : BitVec 64} {n : Nat} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (Eq (bs.At p) ⋆ R) m) :
    (region p n ⋆ R) m :=
  sep_mono (fun _ h => ⟨_, hl, h.symm⟩) hm

theorem eq_At_split2 (p : BitVec 64) {bs : List UInt8} {k : Nat}
    (hk : k ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    Eq (bs.At p) =
      (Eq ((bs.take k).At p) ⋆ Eq ((bs.drop k).At (p + BitVec.ofNat 64 k))) := by
  have htk : (bs.take k).length = k := List.length_take_of_le hk
  conv => lhs; rw [← List.take_append_drop k bs]
  rw [eq_append_At p (bs.take k) (bs.drop k) (by rw [htk, List.length_drop]; omega), htk]

theorem region_to_word8Array_sep (p : BitVec 64) (k : Nat) (hk : 8 * k ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p (8 * k) ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ (word8Array p xs ⋆ R) m := by
  have hm' : ((fun m1 => ∃ q : { xs : List (BitVec 64) // xs.length = k },
      word8Array p q.1 m1) ⋆ R) m :=
    sep_mono (fun _ h => let ⟨xs, hl, hxs⟩ := region_to_word8Array k hk h; ⟨⟨xs, hl⟩, hxs⟩) hm
  rw [sep_ex_l] at hm'
  obtain ⟨⟨xs, hl⟩, hxs⟩ := hm'
  exact ⟨xs, hl, hxs⟩

theorem region_to_array4_sep (p : BitVec 64) (k : Nat) (hk : 4 * k ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p (4 * k) ⋆ R) m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ (array (t := i32) p xs ⋆ R) m := by
  have hm' : ((fun m1 => ∃ q : { xs : List (BitVec 32) // xs.length = k },
      array (t := i32) p q.1 m1) ⋆ R) m :=
    sep_mono (fun _ h => let ⟨xs, hl, hxs⟩ := region_to_array_bits (b := 4) p k hk h
      ⟨⟨xs, hl⟩, hxs⟩) hm
  rw [sep_ex_l] at hm'
  obtain ⟨⟨xs, hl⟩, hxs⟩ := hm'
  exact ⟨xs, hl, hxs⟩

theorem eq_At_bytes8_elim {p : BitVec 64} {bs : List UInt8} (h8 : bs.length = 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (bs.At p) ⋆ R) m) :
    ∃ w : BitVec 64, Int.toBytes 8 w.toNat = bs ∧ (word8Array p [w] ⋆ R) m := by
  obtain ⟨ws, hwsL, hwsM⟩ := region_to_word8Array_sep p 1 (by decide)
    (eq_At_to_region_sep (n := 8 * 1) (by omega) hm)
  rcases ws with _ | ⟨w, _ | _⟩ <;> simp at hwsL
  have hmW : (Eq ((bytesN 8 [w]).At p) ⋆ R) m := by rwa [← word8Array_eq p [w] (by simp)]
  have hl1 := loadBytes_sep_At (by omega : bs.length ≤ 2 ^ 64) hm
  have hl2 := loadBytes_sep_At (by simp [bytesN_length]) hmW
  have heq : bytesN 8 [w] = bs := Option.some.inj (hl2.symm.trans (by rwa [h8] at hl1))
  exact ⟨w, by simpa [bytesN] using heq, hwsM⟩

theorem bytesOf_i32_singleton (w : BitVec 32) :
    bytesOf (t := i32) [w] = Int.toBytes 4 w.toInt := by
  have hb : i32.bytes = 4 := rfl
  have hsw : BitVec.setWidth (8 * i32.bytes) w = w := @BitVec.setWidth_eq 32 w
  simp only [bytesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, hb, toBits, hsw]

private theorem array_i32_singleton_eq_At (a : BitVec 64) (w : BitVec 32) :
    array (t := i32) a [w] = Eq ((Int.toBytes 4 w.toInt).At a) := by
  have hfit : i32.bytes * ([w] : List (BitVec 32)).length ≤ 2 ^ 64 := by
    rw [show i32.bytes = 4 from rfl, List.length_singleton]; decide
  funext m; apply propext
  refine ⟨fun hm => ?_, fun heq => ?_⟩
  · have hm' := (array_eq_bytesOf (t := i32) a [w] hfit hm).symm
    rwa [bytesOf_i32_singleton] at hm'
  · rw [← heq, ← bytesOf_i32_singleton]
    exact array_bytes (t := i32) a [w] hfit

theorem eq_At_bytes4_elim {p : BitVec 64} {bs : List UInt8} (h4 : bs.length = 4)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (bs.At p) ⋆ R) m) :
    ∃ w : BitVec 32, Int.toBytes 4 w.toInt = bs ∧ (array (t := i32) p [w] ⋆ R) m := by
  obtain ⟨ws, hwsL, hmArr⟩ := region_to_array4_sep p 1 (by decide)
    (eq_At_to_region_sep (n := 4 * 1) (by omega) hm)
  rcases ws with _ | ⟨w, _ | _⟩ <;> simp at hwsL
  have hm' : (Eq ((Int.toBytes 4 w.toInt).At p) ⋆ R) m := by
    rwa [← array_i32_singleton_eq_At p w]
  have hl1 := loadBytes_sep_At (by omega : bs.length ≤ 2 ^ 64) hm
  have hl2 := loadBytes_sep_At (by simp [Int.toBytes_length]) hm'
  exact ⟨w, Option.some.inj (hl2.symm.trans (by rwa [h4] at hl1)), hmArr⟩

theorem region16_to_split (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 16 ⋆ R) m) :
    ∃ (w0 : BitVec 64) (w8 w12 : BitVec 32),
      (word8Array p [w0] ⋆ array (t := i32) (p + 8) [w8] ⋆
        array (t := i32) (p + 12) [w12] ⋆ R) m := by
  have hs : region p 16 = (region p 8 ⋆ region (p + 8) 4 ⋆ region (p + 12) 4) := by
    have s1 := region_split (a := p) (n1 := 8) (n2 := 8) (by decide)
    have s2 := region_split (a := p + 8) (n1 := 4) (n2 := 4) (by decide)
    rw [show (8 + 8 : Nat) = 16 from rfl] at s1
    rw [show (4 + 4 : Nat) = 8 from rfl, BitVec.add_assoc,
      show (8 : BitVec 64) + BitVec.ofNat 64 4 = 12 from rfl] at s2
    rw [s1, show BitVec.ofNat 64 8 = 8 from rfl, s2, ← sep_assoc]
  rw [hs] at hm
  obtain ⟨w0, hw0, hm0⟩ := region_to_word8Array_sep p 1 (by decide)
    (by framecalc using hm : (region p (8 * 1) ⋆ _) m)
  obtain ⟨w8, hw8, hm8⟩ := region_to_array4_sep (p + 8) 1 (by decide)
    (by framecalc using hm0 : (region (p + 8) (4 * 1) ⋆ _) m)
  obtain ⟨w12, hw12, hm12⟩ := region_to_array4_sep (p + 12) 1 (by decide)
    (by framecalc using hm8 : (region (p + 12) (4 * 1) ⋆ _) m)
  rcases w0 with _ | ⟨x0, _ | _⟩ <;> simp at hw0
  rcases w8 with _ | ⟨x8, _ | _⟩ <;> simp at hw8
  rcases w12 with _ | ⟨x12, _ | _⟩ <;> simp at hw12
  exact ⟨x0, x8, x12, by framecalc using hm12⟩

theorem eq_At_12_u32be_merge (p : BitVec 64) {iv12 : List UInt8} (hivL : iv12.length = 12)
    (ctr : BitVec 32) :
    (Eq ((iv12.take 8).At p) ⋆ Eq ((iv12.drop 8).At (p + 8)) ⋆
      Eq ((u32ToBEBytes ctr.toNat).At (p + 12))) =
    Eq ((iv12 ++ u32ToBEBytes ctr.toNat).At p) := by
  have htk8 : (iv12.take 8).length = 8 := List.length_take_of_le (by omega)
  have hdr4 : (iv12.drop 8).length = 4 := by rw [List.length_drop, hivL]
  have h12' : iv12 = iv12.take 8 ++ iv12.drop 8 := (List.take_append_drop 8 iv12).symm
  conv => rhs; rw [h12', List.append_assoc]
  rw [eq_append_At p (iv12.take 8) (iv12.drop 8 ++ u32ToBEBytes ctr.toNat)
        (by simp [htk8, hdr4, u32ToBEBytes_length]), htk8,
      show BitVec.ofNat 64 8 = (8 : BitVec 64) from rfl,
      eq_append_At (p + 8) (iv12.drop 8) (u32ToBEBytes ctr.toNat)
        (by simp [hdr4, u32ToBEBytes_length]),
      hdr4, BitVec.add_assoc, show (8 : BitVec 64) + BitVec.ofNat 64 4 = 12 from rfl, sep_assoc]

/-! ## 2. `Fn.Wf`, Acyclicity, & Static DOIT Safety (`<= std3`) -/

theorem gcmCtEq16Fn_wf : gcmCtEq16Fn.Wf := by t_wf_reify
theorem gcmMemzeroFn_wf : gcmMemzeroFn.Wf := by t_wf_reify
theorem gcmCtMaskBytesFn_wf : gcmCtMaskBytesFn.Wf := by t_wf_reify
theorem gcmGhashStepFn_wf : gcmGhashStepFn.Wf := by t_wf_reify
theorem gcmGhashFeedFn_wf : gcmGhashFeedFn.Wf := by t_wf_reify
theorem gcmGctrCoreFn_wf : gcmGctrCoreFn.Wf := by t_wf_reify
theorem gcmTagCoreFn_wf : gcmTagCoreFn.Wf := by t_wf_reify
theorem aes128GcmSealFn_wf : aes128GcmSealFn.Wf := by t_wf_reify
theorem aes128GcmOpenFn_wf : aes128GcmOpenFn.Wf := by t_wf_reify
theorem aes256GcmSealFn_wf : aes256GcmSealFn.Wf := by t_wf_reify
theorem aes256GcmOpenFn_wf : aes256GcmOpenFn.Wf := by t_wf_reify

theorem aesGcmMod_acyclic : aesGcmMod.checkAcyclic = true := by t_kernel_rfl

/-- Static DOIT safety across all 20 functions in `aesGcmMod` (`0` `.udiv`/`.urem`,
`0` float opcodes, `<= std3`). -/
theorem aesGcmMod_doitSafe : aesGcmMod.fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-! ## 3. Specifications for the 11 New `AesGcm` Functions & `aesGcmEnv` -/

/-- Contract for `$gcm_ct_eq16(pa, pb) -> l`: branch-free `1#64` iff `a16 = b16` else `0#64`. -/
@[expose] def gcmCtEq16Spec : Spec [i64, i64] [i64] :=
  fun (pa, pb, ()) m Q _ =>
    ∃ (a16 b16 : List UInt8) (R : Mem 64 → Prop),
      a16.length = 16 ∧ b16.length = 16 ∧
      (Eq (a16.At pa) ⋆ Eq (b16.At pb) ⋆ R) m ∧
      ∀ m', (Eq (a16.At pa) ⋆ Eq (b16.At pb) ⋆ R) m' →
        Q (if a16 == b16 then 1#64 else 0#64, ()) m'

/-- Contract for `$gcm_memzero(buf, len)`: overwrites `len` bytes with `List.replicate len 0`. -/
@[expose] def gcmMemzeroSpec : Spec [i64, i64] [] :=
  fun (buf, len, ()) m Q _ =>
    ∃ (old : List UInt8) (R : Mem 64 → Prop),
      old.length < 2 ^ 64 ∧ len = BitVec.ofNat 64 old.length ∧
      (Eq (old.At buf) ⋆ R) m ∧
      ∀ m', (Eq ((List.replicate old.length 0).At buf) ⋆ R) m' → Q () m'

/-- Contract for `$gcm_ct_mask_bytes(buf, len, keep)`: keeps `bs` if `keep = true`, zeroes to
`List.replicate bs.length 0` if `keep = false` (branch-free on `keep`). -/
@[expose] def gcmCtMaskBytesSpec : Spec [i64, i64, .bool] [] :=
  fun (buf, len, keep, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length < 2 ^ 64 ∧ len = BitVec.ofNat 64 bs.length ∧
      (Eq (bs.At buf) ⋆ R) m ∧
      ∀ m', (Eq ((if keep then bs else List.replicate bs.length 0).At buf) ⋆ R) m' → Q () m'

/-- Contract for `$gcm_ghash_step(acc16, h16, blk16, tmp16)`: updates `acc16` to
`(gf128Mul (acc.xor blk) h).toBytes`. -/
@[expose] def gcmGhashStepSpec : Spec [i64, i64, i64, i64] [] :=
  fun (acc16, h16, blk16, tmp16, ()) m Q _ =>
    ∃ (acc h blk : GhashBlock) (oldTmp : List UInt8) (R : Mem 64 → Prop),
      oldTmp.length = 16 ∧
      (Eq (acc.toBytes.At acc16) ⋆ Eq (h.toBytes.At h16) ⋆
        Eq (blk.toBytes.At blk16) ⋆ Eq (oldTmp.At tmp16) ⋆ R) m ∧
      ∀ m',
        (Eq ((gf128Mul (acc.xor blk) h).toBytes.At acc16) ⋆ Eq (h.toBytes.At h16) ⋆
          Eq (blk.toBytes.At blk16) ⋆ Eq ((acc.xor blk).toBytes.At tmp16) ⋆ R) m' →
        Q () m'

/-- Contract for `$gcm_ghash_feed(acc16, h16, data, data_len, tmp32)`: updates `acc16` to
`(ghashPadded h acc data).toBytes`. -/
@[expose] def gcmGhashFeedSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (acc16, h16, data, data_len, tmp32, ()) m Q _ =>
    ∃ (acc h : GhashBlock) (dataBs oldTmp : List UInt8) (R : Mem 64 → Prop),
      dataBs.length < 2 ^ 64 ∧ oldTmp.length = 32 ∧
      data_len = BitVec.ofNat 64 dataBs.length ∧
      (Eq (acc.toBytes.At acc16) ⋆ Eq (h.toBytes.At h16) ⋆
        Eq (dataBs.At data) ⋆ Eq (oldTmp.At tmp32) ⋆ R) m ∧
      ∀ (newTmp : List UInt8) m',
        newTmp.length = 32 →
        (Eq ((ghashPadded h acc dataBs).toBytes.At acc16) ⋆ Eq (h.toBytes.At h16) ⋆
          Eq (dataBs.At data) ⋆ Eq (newTmp.At tmp32) ⋆ R) m' →
        Q () m'

/-- Contract for `$gcm_gctr_core(out, inp, len, rk_buf, j0_ws144, mid_rounds)`: writes
`gctrWithRks rks iv12 ctr0 inp` into `out`. -/
@[expose] def gcmGctrCoreSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun (out, inp, len, rk_buf, j0_ws144, mid_rounds, ()) m Q _ =>
    ∃ (rk0 rkFin : AesBlock) (mid : List AesBlock) (iv12 oldOut inBs ws128 : List UInt8)
      (ctr0 : BitVec 32) (R : Mem 64 → Prop),
      let rks := rk0 :: (mid ++ [rkFin])
      1 ≤ mid.length ∧ mid.length ≤ 32 ∧ mid_rounds = BitVec.ofNat 64 mid.length ∧
      iv12.length = 12 ∧ oldOut.length = inBs.length ∧ inBs.length < 2 ^ 64 ∧
      len = BitVec.ofNat 64 inBs.length ∧ ws128.length = 128 ∧
      (Eq (oldOut.At out) ⋆ Eq (inBs.At inp) ⋆ word8Array rk_buf (encodeRks rks) ⋆
        Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ Eq (ws128.At (j0_ws144 + 16)) ⋆ R) m ∧
      ∀ (ws128' : List UInt8) m', ws128'.length = 128 →
        (Eq ((gctrWithRks rks iv12 ctr0 inBs).At out) ⋆ Eq (inBs.At inp) ⋆
          word8Array rk_buf (encodeRks rks) ⋆
          Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆
          Eq (ws128'.At (j0_ws144 + 16)) ⋆ R) m' → Q () m'

/-- Contract for `$gcm_tag_core(tag_out16, ws80, aad, aad_len, ct, ct_len)`: computes
`GHASH_H(aad || pad || ct || pad || len64(aad) || len64(ct)) XOR S0` into `tag_out16`. -/
@[expose] def gcmTagCoreSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun (tag_out16, ws80, aad, aad_len, ct, ct_len, ()) m Q _ =>
    ∃ (oldTag : List UInt8) (h : GhashBlock) (s0Bs scr48 aadBs ctBs : List UInt8)
      (R : Mem 64 → Prop),
      oldTag.length = 16 ∧ s0Bs.length = 16 ∧ scr48.length = 48 ∧
      aadBs.length ≤ gcmMaxAadBytes ∧ ctBs.length ≤ gcmMaxPtBytes ∧
      aad_len = BitVec.ofNat 64 aadBs.length ∧ ct_len = BitVec.ofNat 64 ctBs.length ∧
      (Eq (oldTag.At tag_out16) ⋆ Eq (h.toBytes.At ws80) ⋆ Eq (s0Bs.At (ws80 + 16)) ⋆
        Eq (scr48.At (ws80 + 32)) ⋆ Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct) ⋆ R) m ∧
      ∀ (scr48' : List UInt8) m', scr48'.length = 48 →
        let y1 := ghashPadded h GhashBlock.zero aadBs; let y2 := ghashPadded h y1 ctBs
        let y3 := gf128Mul (y2.xor (GhashBlock.ofBytes (gcmLenBlock aadBs.length ctBs.length))) h
        (Eq ((xorBytes y3.toBytes s0Bs).At tag_out16) ⋆ Eq (h.toBytes.At ws80) ⋆
          Eq (s0Bs.At (ws80 + 16)) ⋆ Eq (scr48'.At (ws80 + 32)) ⋆
          Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct) ⋆ R) m' → Q () m'

/-- Shared parameterized contract for `$aes128_gcm_seal` (`is256 = false`) and
`$aes256_gcm_seal` (`is256 = true`). -/
@[expose] def aesGcmSealSpec (is256 : Bool) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  let keyBytes := if is256 then 32 else 16
  let workBytes := if is256 then aes256GcmWorkBytes else aes128GcmWorkBytes
  fun (out_ws, key_iv, aad, aad_len, pt, pt_len, ()) m Q _ =>
    ((gcmMaxAadBytes < aad_len.toNat ∨ gcmMaxPtBytes < pt_len.toNat) ∧ Q (0#64, ()) m) ∨
    ∃ (ws0 keyIvBs aadBs ptBs : List UInt8) (R : Mem 64 → Prop),
      ws0.length = ptBs.length + 16 + workBytes ∧ keyIvBs.length = keyBytes + 12 ∧
      aadBs.length ≤ gcmMaxAadBytes ∧ ptBs.length ≤ gcmMaxPtBytes ∧
      aad_len = BitVec.ofNat 64 aadBs.length ∧ pt_len = BitVec.ofNat 64 ptBs.length ∧
      (Eq (ws0.At out_ws) ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ R) m ∧
      ∀ m',
        let res := if is256 then
            aes256GcmSealBytes (keyIvBs.take 32) (keyIvBs.drop 32) aadBs ptBs
          else aes128GcmSealBytes (keyIvBs.take 16) (keyIvBs.drop 16) aadBs ptBs
        (Eq ((res ++ List.replicate workBytes 0).At out_ws) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ R) m' → Q (1#64, ()) m'

/-- Shared parameterized contract for `$aes128_gcm_open` (`is256 = false`) and
`$aes256_gcm_open` (`is256 = true`). -/
@[expose] def aesGcmOpenSpec (is256 : Bool) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  let keyBytes := if is256 then 32 else 16
  let openWorkBytes := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
  fun (out_ws, key_iv, aad, aad_len, ct_tag, ct_tag_len, ()) m Q _ =>
    ((ct_tag_len.toNat < 16 ∨ gcmMaxAadBytes < aad_len.toNat ∨
        gcmMaxPtBytes < ct_tag_len.toNat - 16) ∧ Q (0#64, ()) m) ∨
    ∃ (ws0 keyIvBs aadBs ctTagBs : List UInt8) (ctLen : Nat) (R : Mem 64 → Prop),
      ctTagBs.length = ctLen + 16 ∧ ws0.length = ctLen + openWorkBytes ∧
      keyIvBs.length = keyBytes + 12 ∧
      aadBs.length ≤ gcmMaxAadBytes ∧ ctLen ≤ gcmMaxPtBytes ∧
      aad_len = BitVec.ofNat 64 aadBs.length ∧ ct_tag_len = BitVec.ofNat 64 (ctLen + 16) ∧
      (Eq (ws0.At out_ws) ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (aadBs.At aad) ⋆
        Eq (ctTagBs.At ct_tag) ⋆ R) m ∧
      ∀ m',
        let opened := if is256 then
            aes256GcmOpen (keyIvBs.take 32) (keyIvBs.drop 32) aadBs
              (ctTagBs.take ctLen) (ctTagBs.drop ctLen)
          else aes128GcmOpen (keyIvBs.take 16) (keyIvBs.drop 16) aadBs
              (ctTagBs.take ctLen) (ctTagBs.drop ctLen)
        let rc : BitVec 64 := if opened.isSome then 1#64 else 0#64
        let ptOut := opened.getD (List.replicate ctLen 0)
        (Eq ((ptOut ++ List.replicate openWorkBytes 0).At out_ws) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (aadBs.At aad) ⋆ Eq (ctTagBs.At ct_tag) ⋆ R) m' →
        Q (rc, ()) m'

abbrev aes128GcmSealSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] := aesGcmSealSpec false
abbrev aes128GcmOpenSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] := aesGcmOpenSpec false
abbrev aes256GcmSealSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] := aesGcmSealSpec true
abbrev aes256GcmOpenSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] := aesGcmOpenSpec true

/-- Complete 20-function specification environment for `aesGcmMod`. -/
@[expose] def aesGcmEnv : Env
  | "aes_sbox_bs", [.bits 64], [] => aesSboxBsSpec
  | "aes_sub_word_ct", [.bits 64], [.bits 64] => aesSubWordCtSpec
  | "aes_store_rk_bs", [.bits 64, .bits 64, .bits 64], [] => aesStoreRkBsSpec
  | "aes128_expand_key", [.bits 64, .bits 64], [] => aes128ExpandKeySpec
  | "aes256_expand_key", [.bits 64, .bits 64], [] => aes256ExpandKeySpec
  | "aes_encrypt_4blocks_rounds", [.bits 64, .bits 64, .bits 64, .bits 64], [] =>
      aesEncrypt4BlocksRoundsSpec
  | "aes128_encrypt_4blocks", [.bits 64, .bits 64, .bits 64], [] => aes128Encrypt4BlocksSpec
  | "aes256_encrypt_4blocks", [.bits 64, .bits 64, .bits 64], [] => aes256Encrypt4BlocksSpec
  | "ghash_blocks", [.bits 64, .bits 64, .bits 64, .bits 64], [] => ghashBlocksSpec
  | "gcm_ct_eq16", [.bits 64, .bits 64], [.bits 64] => gcmCtEq16Spec
  | "gcm_memzero", [.bits 64, .bits 64], [] => gcmMemzeroSpec
  | "gcm_ct_mask_bytes", [.bits 64, .bits 64, .bool], [] => gcmCtMaskBytesSpec
  | "gcm_ghash_step", [.bits 64, .bits 64, .bits 64, .bits 64], [] => gcmGhashStepSpec
  | "gcm_ghash_feed", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] => gcmGhashFeedSpec
  | "gcm_gctr_core", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] =>
      gcmGctrCoreSpec
  | "gcm_tag_core", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] =>
      gcmTagCoreSpec
  | "aes128_gcm_seal", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      aes128GcmSealSpec
  | "aes128_gcm_open", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      aes128GcmOpenSpec
  | "aes256_gcm_seal", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      aes256GcmSealSpec
  | "aes256_gcm_open", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      aes256GcmOpenSpec
  | _, _, _ => fun _ _ _ _ => False

/-! ## 4. Functional `Func.wp` Proofs for Lower Functions (`10..15`) -/

/-- 10. `Func.wp` proof for `$gcm_ct_eq16`. -/
theorem gcmCtEq16Fn_wp (Γ : Env) :
    ∀ args m Q X, gcmCtEq16Spec args m Q X → Func.wp Γ gcmCtEq16Fn.body args m Q X := by
  rintro ⟨pa, pb, ⟨⟩⟩ m Q X ⟨a16, b16, R, haL, hbL, hm, hQ⟩
  let ba := AesBlock.ofBytes a16; let bb := AesBlock.ofBytes b16
  have hmA : (word8Array pa [ba.toWords64LE.1, ba.toWords64LE.2] ⋆ (Eq (b16.At pb) ⋆ R)) m := by
    rw [← eq_At_to_word8Array_aes16 pa a16 haL]; framecalc using hm
  have hmB : (word8Array pb [bb.toWords64LE.1, bb.toWords64LE.2] ⋆ (Eq (a16.At pa) ⋆ R)) m := by
    rw [← eq_At_to_word8Array_aes16 pb b16 hbL]; framecalc using hm
  have la0 := load_word8Array (i := 0) (by simp) hmA
  have la1 := load_word8Array (i := 1) (by simp) hmA
  have lb0 := load_word8Array (i := 0) (by simp) hmB
  have lb1 := load_word8Array (i := 1) (by simp) hmB
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
    List.getElem_cons_succ] at la0 la1 lb0 lb1
  dsimp only [Func.wp, gcmCtEq16Fn, gcmCtEq16Body]; t_wp_unfold
  refine ⟨ba.toWords64LE.1, la0, ba.toWords64LE.2, la1,
    bb.toWords64LE.1, lb0, bb.toWords64LE.2, lb1, ?_⟩
  have heq : (ba.toWords64LE.1 ^^^ bb.toWords64LE.1 |||
      ba.toWords64LE.2 ^^^ bb.toWords64LE.2) = (0 : BitVec 64) ↔ (a16 == b16) = true := by
    rw [show (0 : BitVec 64) = 0#64 from rfl, bv64_or_xor_eq_zero_iff, beq_iff_eq]
    refine ⟨fun ⟨h0, h1⟩ => ?_, fun hab => by subst hab; exact ⟨rfl, rfl⟩⟩
    have hw : bytesN 8 [ba.toWords64LE.1, ba.toWords64LE.2] =
        bytesN 8 [bb.toWords64LE.1, bb.toWords64LE.2] := by rw [h0, h1]
    rwa [AesBlock.bytesN8_toWords64LE, AesBlock.bytesN8_toWords64LE,
      AesBlock.toBytes_ofBytes a16 haL, AesBlock.toBytes_ofBytes b16 hbL] at hw
  have hite : (if (ba.toWords64LE.1 ^^^ bb.toWords64LE.1 |||
      ba.toWords64LE.2 ^^^ bb.toWords64LE.2) = (0 : BitVec 64) then (1 : BitVec 64) else 0) =
      (if a16 == b16 then 1#64 else 0#64) := by
    by_cases h0 : (ba.toWords64LE.1 ^^^ bb.toWords64LE.1 |||
        ba.toWords64LE.2 ^^^ bb.toWords64LE.2) = (0 : BitVec 64)
    · simp only [h0, heq.mp h0, ↓reduceIte]; rfl
    · have hf : (a16 == b16) = false := Bool.eq_false_iff.mpr fun ht => h0 (heq.mpr ht)
      simp only [h0, hf, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [hite]; exact hQ m hm

/-- 11. `Func.wp` proof for `$gcm_memzero`. -/
theorem gcmMemzeroFn_wp (Γ : Env) :
    ∀ args m Q X, gcmMemzeroSpec args m Q X → Func.wp Γ gcmMemzeroFn.body args m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨old, R, hlt, rfl, hm, hQ⟩
  dsimp only [Func.wp, gcmMemzeroFn, gcmMemzeroBody]; t_wp_unfold
  refine ⟨fun h0 => ?_, fun hne => ?_⟩
  · have hlen0 : old.length = 0 := by
      have h1 : (BitVec.ofNat 64 old.length).toNat = 0 := by rw [h0]; rfl
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using h1
    rw [List.eq_nil_of_length_eq_zero hlen0] at hm; rw [hlen0] at hQ; exact hQ m hm
  · have hpos : 0 < old.length := by
      rcases Nat.eq_zero_or_pos old.length with h0 | hp
      · exact absurd (by simp [h0]) hne
      · exact hp
    let zeros := List.replicate old.length (0 : UInt8)
    refine wp_loop_break_group (fun () m' => (Eq (zeros.At buf) ⋆ R) m')
      (fun n (i, ()) m1 => ∃ k : Nat, k < old.length ∧ n = old.length - 1 - k ∧
        i = BitVec.ofNat 64 k ∧ (Eq ((zeros.take k ++ old.drop k).At buf) ⋆ R) m1)
      (fun _ () m' hm' => by dsimp only [Blocks.get_here]; t_wp_unfold; exact hQ m' hm')
      (fun B L n ⟨i, ⟨⟩⟩ m1 hB hL ⟨k, hk, hn, hi, hm1⟩ => ?_)
      (fun B L _ hL => by
        t_wp_unfold
        exact hL (old.length - 1) (0#64, ()) m ⟨0, hpos, by omega, rfl, by simpa [zeros] using hm⟩)
    subst hi; dsimp only [Blocks.get_here]; t_wp_unfold
    have hcurLen : (zeros.take k ++ old.drop k).length = old.length := by simp [zeros]; omega
    obtain ⟨hok, hm2⟩ := storeu8_At (i := k) (0 : BitVec 8) (by omega) (by omega) hm1
    refine ⟨hok, ?_⟩
    have hz : zeros[k]'(by simp [zeros, hk]) = 0 := List.getElem_replicate _
    have hset : (zeros.take k ++ old.drop k).set k 0 =
        zeros.take (k + 1) ++ old.drop (k + 1) := by
      simpa [hz] using take_append_drop_set zeros old k (by simp [zeros, hk]) (by simp [zeros])
    change (Eq (((zeros.take k ++ old.drop k).set k 0).At buf) ⋆ R) _ at hm2
    rw [hset] at hm2; obtain ⟨hi1, hlt1, heq1⟩ := bv64_cultl_step1 hlt hk
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hk1 : k + 1 < old.length := hlt1 hmore
      exact hi1 ▸ hL (old.length - 1 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) _ (by omega)
        ⟨k + 1, hk1, by omega, rfl, hm2⟩
    · rw [heq1 hdone, List.drop_eq_nil_of_le (Nat.le_refl _), List.append_nil,
        List.take_of_length_le (by simp [zeros])] at hm2; exact hB () _ hm2

/-- 12. `Func.wp` proof for `$gcm_ct_mask_bytes`. -/
theorem gcmCtMaskBytesFn_wp (Γ : Env) :
    ∀ args m Q X, gcmCtMaskBytesSpec args m Q X → Func.wp Γ gcmCtMaskBytesFn.body args m Q X := by
  rintro ⟨buf, len, keep, ⟨⟩⟩ m Q X ⟨bs, R, hlt, rfl, hm, hQ⟩
  let target : List UInt8 := if keep then bs else List.replicate bs.length 0
  have htargetLen : target.length = bs.length := by cases keep <;> simp [target]
  dsimp only [Func.wp, gcmCtMaskBytesFn, gcmCtMaskBytesBody]; t_wp_unfold
  refine ⟨fun h0 => ?_, fun hne => ?_⟩
  · have hlen0 : bs.length = 0 := by
      have h1 : (BitVec.ofNat 64 bs.length).toNat = 0 := by rw [h0]; rfl
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using h1
    have hnil := List.eq_nil_of_length_eq_zero hlen0
    subst hnil; cases keep <;> exact hQ m hm
  · have hpos : 0 < bs.length := by
      rcases Nat.eq_zero_or_pos bs.length with h0 | hp
      · exact absurd (by simp [h0]) hne
      · exact hp
    refine wp_loop_break_group (fun () m' => (Eq (target.At buf) ⋆ R) m')
      (fun n (i, ()) m1 => ∃ k : Nat, k < bs.length ∧ n = bs.length - 1 - k ∧
        i = BitVec.ofNat 64 k ∧ (Eq ((target.take k ++ bs.drop k).At buf) ⋆ R) m1)
      (fun _ () m' hm' => by dsimp only [Blocks.get_here]; t_wp_unfold; exact hQ m' hm')
      (fun B L n ⟨i, ⟨⟩⟩ m1 hB hL ⟨k, hk, hn, hi, hm1⟩ => ?_)
      (fun B L _ hL => by
        t_wp_unfold
        exact hL (bs.length - 1) (0#64, ()) m ⟨0, hpos, by omega, rfl, by simpa using hm⟩)
    subst hi; dsimp only [Blocks.get_here]; t_wp_unfold
    have htkLen : (target.take k).length = k := List.length_take_of_le (by omega)
    have hcurLen : (target.take k ++ bs.drop k).length = bs.length := by
      rw [List.length_append, htkLen, List.length_drop]; omega
    have hcurAt : (target.take k ++ bs.drop k)[k]'(by omega) = bs[k] := by
      rw [List.getElem_append_right (by omega)]; simp [htkLen]
    refine ⟨BitVec.ofNat 8 ((target.take k ++ bs.drop k)[k]'(by omega)).toNat,
      loadu8_At (i := k) (by omega) (by omega) hm1, ?_⟩
    let maskVal : BitVec 8 := if keep then (255 : BitVec 8) else (0 : BitVec 8)
    obtain ⟨hok, hm2⟩ := storeu8_At (i := k)
      ((BitVec.ofNat 8 ((target.take k ++ bs.drop k)[k]'(by omega)).toNat) &&& maskVal)
      (by omega) (by omega) hm1
    refine ⟨hok, ?_⟩
    have hmasked :
        UInt8.ofNat (((BitVec.ofNat 8 ((target.take k ++ bs.drop k)[k]'(by omega)).toNat) &&&
          maskVal).toNat) = target[k]'(by omega) := by
      rw [hcurAt]; cases keep
      · simp [maskVal, target]
      · have hall : (BitVec.ofNat 8 bs[k].toNat) &&& 255#8 = BitVec.ofNat 8 bs[k].toNat := by
          apply BitVec.eq_of_toNat_eq
          change (BitVec.ofNat 8 bs[k].toNat).toNat &&& (2 ^ 8 - 1) = _
          rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_mod]
        rw [show maskVal = 255#8 from rfl, hall, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt bs[k].toNat_lt, UInt8.ofNat_toNat]; rfl
    rw [hmasked, take_append_drop_set target bs k (by omega) htargetLen] at hm2
    obtain ⟨hi1, hlt1, heq1⟩ := bv64_cultl_step1 hlt hk
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hk1 : k + 1 < bs.length := hlt1 hmore
      exact hi1 ▸ hL (bs.length - 1 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) _ (by omega)
        ⟨k + 1, hk1, by omega, rfl, hm2⟩
    · rw [heq1 hdone, List.drop_eq_nil_of_le (Nat.le_refl _), List.append_nil,
        List.take_of_length_le (by omega)] at hm2; exact hB () _ hm2

theorem wp_call2_void {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {a b : BitVec 64} {k : Unit → Expr Val Cont rs} (P : Mem 64 → Prop)
    (hcall : Γ f [i64, i64] [] (a, b, ()) m (fun _ m' => P m') (fun _ _ _ _ => False))
    (hk : ∀ m', P m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call f (as := [i64, i64]) (bs := []) (.var a, .var b, ()) k) m :=
  ⟨fun _ m' => P m', fun _ _ _ _ => False, hcall, fun () m' hp => hk m' hp,
    fun _ _ _ _ hf => False.elim hf⟩

theorem wp_call2_ret1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} (P : Post [i64])
    (hcall : Γ f [i64, i64] [i64] (a, b, ()) m P (fun _ _ _ _ => False))
    (hk : ∀ r m', P (r, ()) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call f (as := [i64, i64]) (bs := [i64]) (.var a, .var b, ()) k) m :=
  ⟨P, fun _ _ _ _ => False, hcall, fun ⟨r, ⟨⟩⟩ m' hp => hk r m' hp, fun _ _ _ _ hf => False.elim hf⟩

theorem wp_call3_void {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {a b c : BitVec 64} {k : Unit → Expr Val Cont rs} (P : Mem 64 → Prop)
    (hcall : Γ f [i64, i64, i64] [] (a, b, c, ()) m (fun _ m' => P m') (fun _ _ _ _ => False))
    (hk : ∀ m', P m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call f (as := [i64, i64, i64]) (bs := []) (.var a, .var b, .var c, ()) k) m :=
  ⟨fun _ m' => P m', fun _ _ _ _ => False, hcall, fun () m' hp => hk m' hp,
    fun _ _ _ _ hf => False.elim hf⟩

theorem wp_call4_void {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {a b c d : BitVec 64} {k : Unit → Expr Val Cont rs} (P : Mem 64 → Prop)
    (hcall : Γ f [i64, i64, i64, i64] [] (a, b, c, d, ()) m (fun _ m' => P m')
      (fun _ _ _ _ => False))
    (hk : ∀ m', P m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call f (as := [i64, i64, i64, i64]) (bs := [])
      (.var a, .var b, .var c, .var d, ()) k) m :=
  ⟨fun _ m' => P m', fun _ _ _ _ => False, hcall, fun () m' hp => hk m' hp,
    fun _ _ _ _ hf => False.elim hf⟩

theorem wp_call5_void {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {a b c d e : BitVec 64} {k : Unit → Expr Val Cont rs} (P : Mem 64 → Prop)
    (hcall : Γ f [i64, i64, i64, i64, i64] [] (a, b, c, d, e, ()) m (fun _ m' => P m')
      (fun _ _ _ _ => False))
    (hk : ∀ m', P m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call f (as := [i64, i64, i64, i64, i64]) (bs := [])
      (.var a, .var b, .var c, .var d, .var e, ()) k) m :=
  ⟨fun _ m' => P m', fun _ _ _ _ => False, hcall, fun () m' hp => hk m' hp,
    fun _ _ _ _ hf => False.elim hf⟩

theorem wp_call6_void {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {a b c d e g : BitVec 64} {k : Unit → Expr Val Cont rs} (P : Mem 64 → Prop)
    (hcall : Γ f [i64, i64, i64, i64, i64, i64] [] (a, b, c, d, e, g, ()) m
      (fun _ m' => P m') (fun _ _ _ _ => False))
    (hk : ∀ m', P m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call f (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
      (.var a, .var b, .var c, .var d, .var e, .var g, ()) k) m :=
  ⟨fun _ m' => P m', fun _ _ _ _ => False, hcall, fun () m' hp => hk m' hp,
    fun _ _ _ _ hf => False.elim hf⟩

/-- 13. `Func.wp` proof for `$gcm_ghash_step`. -/
theorem gcmGhashStepFn_wp (Γ : Env)
    (hGh : ∀ args m Q X, ghashBlocksSpec args m Q X →
      Γ "ghash_blocks" [i64, i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, gcmGhashStepSpec args m Q X → Func.wp Γ gcmGhashStepFn.body args m Q X := by
  rintro ⟨acc16, h16, blk16, tmp16, ⟨⟩⟩ m Q X ⟨acc, h, blk, oldTmp, R, holdTmp, hm, hQ⟩
  obtain ⟨tmpW, htmpLen, hmTmp⟩ := region_to_word8Array_sep tmp16 2 (by decide)
    (eq_At_to_region_sep (n := 8 * 2) holdTmp
      (by framecalc using hm : (Eq (oldTmp.At tmp16) ⋆ _) m))
  have hmAcc : (word8Array acc16 [acc.toWords64LE.1, acc.toWords64LE.2] ⋆
      (word8Array blk16 [blk.toWords64LE.1, blk.toWords64LE.2] ⋆
       word8Array tmp16 tmpW ⋆ Eq (h.toBytes.At h16) ⋆ R)) m := by
    rw [ghashBlock_word8Array_eq_At, ghashBlock_word8Array_eq_At]; framecalc using hmTmp
  have hmBlk : (word8Array blk16 [blk.toWords64LE.1, blk.toWords64LE.2] ⋆
      (word8Array acc16 [acc.toWords64LE.1, acc.toWords64LE.2] ⋆
       word8Array tmp16 tmpW ⋆ Eq (h.toBytes.At h16) ⋆ R)) m := by
    framecalc using hmAcc
  have la0 := load_word8Array (i := 0) (by simp) hmAcc
  have la1 := load_word8Array (i := 1) (by simp) hmAcc
  have lb0 := load_word8Array (i := 0) (by simp) hmBlk
  have lb1 := load_word8Array (i := 1) (by simp) hmBlk
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
    List.getElem_cons_succ] at la0 la1 lb0 lb1
  dsimp only [Func.wp, gcmGhashStepFn, gcmGhashStepBody]; t_wp_unfold
  refine ⟨acc.toWords64LE.1, la0, acc.toWords64LE.2, la1,
    blk.toWords64LE.1, lb0, blk.toWords64LE.2, lb1, ?_⟩
  obtain ⟨ok0, hm0⟩ := store_word8Array (i := 0) (acc.toWords64LE.1 ^^^ blk.toWords64LE.1)
    (by omega) (by framecalc using hmAcc : (word8Array tmp16 tmpW ⋆ _) m)
  simp only [Nat.mul_zero, BitVec.add_zero] at ok0 hm0
  obtain ⟨ok1, hm1⟩ := store_word8Array (i := 1) (acc.toWords64LE.2 ^^^ blk.toWords64LE.2)
    (by simp [htmpLen]) hm0
  rw [show BitVec.ofNat 64 (8 * 1) = 8 from rfl] at ok1 hm1
  refine ⟨ok0, ok1, ?_⟩
  rcases tmpW with _ | ⟨t0, _ | ⟨t1, _ | _⟩⟩ <;> simp at htmpLen
  simp only [List.set_cons_zero, List.set_cons_succ] at hm1
  have hxw1 : (acc.xor blk).toWords64LE.1 = acc.toWords64LE.1 ^^^ blk.toWords64LE.1 :=
    congrArg Prod.fst (ghashBlock_xor_toWords64LE acc blk)
  have hxw2 : (acc.xor blk).toWords64LE.2 = acc.toWords64LE.2 ^^^ blk.toWords64LE.2 :=
    congrArg Prod.snd (ghashBlock_xor_toWords64LE acc blk)
  rw [← hxw1, ← hxw2] at hm1
  let x := acc.xor blk
  let m1 := storeMem (storeMem m i64 tmp16 (acc.toWords64LE.1 ^^^ blk.toWords64LE.1)) i64
    (tmp16 + 8) (acc.toWords64LE.2 ^^^ blk.toWords64LE.2)
  have hgb : [(acc.xor blk).toWords64LE.1, (acc.xor blk).toWords64LE.2] =
      ghashBlocksToWords [x] := by
    rw [ghashBlocksToWords_cons, ghashBlocksToWords_nil, List.append_nil]
  have hmCall : (word8Array acc16 [acc.toWords64LE.1, acc.toWords64LE.2] ⋆
      word8Array h16 [h.toWords64LE.1, h.toWords64LE.2] ⋆
      word8Array tmp16 (ghashBlocksToWords [x]) ⋆ (Eq (blk.toBytes.At blk16) ⋆ R)) m1 := by
    rw [hgb, ghashBlock_word8Array_eq_At, ghashBlock_word8Array_eq_At] at hm1
    rw [ghashBlock_word8Array_eq_At, ghashBlock_word8Array_eq_At]
    dsimp only [m1]; framecalc using hm1
  refine wp_call4_void _
    (hGh _ m1 _ _ ⟨h, [x], [acc.toWords64LE.1, acc.toWords64LE.2], _,
      by rw [List.length_singleton]; unfold maxNativeArenaBytes; decide,
      rfl, rfl, hmCall, fun m2 hm2 => hm2⟩)
    fun m2 hm2 => ?_
  t_wp_unfold
  have hgbx : ghashBlocksToWords [x] = [x.toWords64LE.1, x.toWords64LE.2] := by
    rw [ghashBlocksToWords_cons, ghashBlocksToWords_nil, List.append_nil]
  rw [ghashBlocks_singleton_xor, ghashBlock_word8Array_eq_At, ghashBlock_word8Array_eq_At,
    hgbx, ghashBlock_word8Array_eq_At] at hm2
  exact hQ m2 (by framecalc using hm2)

private theorem gcm_tail_pad_set {xs : List UInt8} {k : Nat} (hk : k < xs.length) (hk16 : k < 16) :
    (xs.take k ++ List.replicate (16 - k) (0 : UInt8)).set k
      (UInt8.ofNat (BitVec.ofNat 8 xs[k].toNat).toNat) =
      xs.take (k + 1) ++ List.replicate (16 - (k + 1)) 0 := by
  have htkL : (xs.take k).length = k := List.length_take_of_le (by omega)
  have hrep : List.replicate (16 - k) (0 : UInt8) = 0 :: List.replicate (16 - (k + 1)) 0 := by
    rw [show 16 - k = (16 - (k + 1)) + 1 by omega, List.replicate_succ]
  have hu8 : UInt8.ofNat (BitVec.ofNat 8 xs[k].toNat).toNat = xs[k] := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt xs[k].toNat_lt, UInt8.ofNat_toNat]
  rw [hu8, hrep, List.set_append_right _ _ (by omega), htkL, Nat.sub_self, List.set_cons_zero,
    List.take_succ_eq_append_getElem hk, List.append_assoc, List.singleton_append]

private theorem gcm_dataBs_split3 (data : BitVec 64) {dataBs : List UInt8} {k : Nat}
    (h16le : 16 ≤ (dataBs.drop (16 * k)).length) (hlt : dataBs.length ≤ 2 ^ 64) :
    let blk := GhashBlock.ofBytes ((dataBs.drop (16 * k)).take 16)
    Eq (dataBs.At data) = (Eq (blk.toBytes.At (data + BitVec.ofNat 64 (16 * k))) ⋆
      (Eq ((dataBs.take (16 * k)).At data) ⋆
       Eq ((dataBs.drop (16 * (k + 1))).At (data + BitVec.ofNat 64 (16 * (k + 1)))))) := by
  have h16le' : 16 * k + 16 ≤ dataBs.length := by rw [List.length_drop] at h16le; omega
  let slice := (dataBs.drop (16 * k)).take 16
  have hsliceL : slice.length = 16 := List.length_take_of_le h16le
  have hdrop : dataBs.drop (16 * k) = slice ++ dataBs.drop (16 * (k + 1)) := by
    dsimp only [slice]
    rw [show 16 * (k + 1) = 16 * k + 16 by omega, ← List.drop_drop, List.take_append_drop]
  have htk : (dataBs.take (16 * k)).length = 16 * k := List.length_take_of_le (by omega)
  dsimp only
  conv => lhs; rw [← List.take_append_drop (16 * k) dataBs, hdrop]
  rw [eq_append_At data (dataBs.take (16 * k)) (slice ++ dataBs.drop (16 * (k + 1)))
        (by rw [← hdrop, htk, List.length_drop]; omega), htk,
      eq_append_At (data + BitVec.ofNat 64 (16 * k)) slice (dataBs.drop (16 * (k + 1)))
        (by rw [hsliceL, List.length_drop]; omega),
      hsliceL, GhashBlock.toBytes_ofBytes slice hsliceL, BitVec.add_assoc, bv64_add_ofNat_nat,
      show 16 * k + 16 = 16 * (k + 1) by omega]; ac_rfl

theorem gcm_store_zero_aes16 (p : BitVec 64) {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hl : xs.length = 2) (hm : (word8Array p xs ⋆ R) m) :
    storeOk m i64 p ∧ storeOk (storeMem m i64 p 0#64) i64 (p + 8) ∧
    (Eq (AesBlock.zero.toBytes.At p) ⋆ R) (storeMem (storeMem m i64 p 0#64) i64 (p + 8) 0#64) := by
  obtain ⟨ok0, m1⟩ := store_word8Array (i := 0) 0#64 (by omega) hm
  simp only [Nat.mul_zero, BitVec.add_zero] at ok0 m1
  obtain ⟨ok1, m2⟩ := store_word8Array (i := 1) 0#64 (by simp [hl]) m1
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hl
  simp only [List.set_cons_zero, List.set_cons_succ, show BitVec.ofNat 64 (8 * 1) = 8 from rfl]
    at ok1 m2
  have hz1 : AesBlock.zero.toWords64LE.1 = 0#64 := by t_kernel_rfl
  have hz2 : AesBlock.zero.toWords64LE.2 = 0#64 := by t_kernel_rfl
  have hzero : word8Array p [0#64, 0#64] = Eq (AesBlock.zero.toBytes.At p) := by
    have hpair : [0#64, 0#64] = [AesBlock.zero.toWords64LE.1, AesBlock.zero.toWords64LE.2] := by
      rw [hz1, hz2]
    rw [hpair, aesBlock_word8Array_eq_At]
  refine ⟨ok0, ok1, ?_⟩
  change (word8Array p [0#64, 0#64] ⋆ R) _ at m2
  rwa [hzero] at m2

theorem gcm_store_zero_ghash16 (p : BitVec 64) {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : xs.length = 2) (hm : (word8Array p xs ⋆ R) m) :
    storeOk m i64 p ∧ storeOk (storeMem m i64 p 0#64) i64 (p + 8) ∧
    (Eq (GhashBlock.zero.toBytes.At p) ⋆ R)
      (storeMem (storeMem m i64 p 0#64) i64 (p + 8) 0#64) := by
  obtain ⟨ok0, ok1, hm2⟩ := gcm_store_zero_aes16 p hl hm
  refine ⟨ok0, ok1, ?_⟩
  have h1 : AesBlock.zero.toBytes = GhashBlock.zero.toBytes := by t_kernel_rfl
  rwa [h1] at hm2

theorem gcm_store_zero_aes32 (p : BitVec 64) {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hl : xs.length = 4) (hm : (word8Array p xs ⋆ R) m) :
    let m1 := storeMem m i64 p 0#64
    let m2 := storeMem m1 i64 (p + 8) 0#64
    let m3 := storeMem m2 i64 (p + 16) 0#64
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8) ∧ storeOk m2 i64 (p + 16) ∧
    storeOk m3 i64 (p + 24) ∧
    (Eq (AesBlock.zero.toBytes.At p) ⋆ Eq (AesBlock.zero.toBytes.At (p + 16)) ⋆ R)
      (storeMem m3 i64 (p + 24) 0#64) := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hl
  have hsp : word8Array p [x0, x1, x2, x3] =
      (word8Array p [x0, x1] ⋆ word8Array (p + 16) [x2, x3]) := by
    rw [show [x0, x1, x2, x3] = [x0, x1] ++ [x2, x3] from rfl,
      word8Array_append p [x0, x1] [x2, x3] (by simp)]; rfl
  rw [hsp, sep_assoc] at hm
  obtain ⟨ok0, ok1, hm2⟩ := gcm_store_zero_aes16 p (xs := [x0, x1]) rfl hm
  obtain ⟨ok2, ok3, hm4⟩ := gcm_store_zero_aes16 (p + 16) (xs := [x2, x3])
    (m := storeMem (storeMem m i64 p 0#64) i64 (p + 8) 0#64) rfl
    (by framecalc using hm2 :
      (word8Array (p + 16) [x2, x3] ⋆ (Eq (AesBlock.zero.toBytes.At p) ⋆ R)) _)
  rw [BitVec.add_assoc, show (16 : BitVec 64) + 8 = 24 from rfl] at ok3 hm4
  exact ⟨ok0, ok1, ok2, ok3, by framecalc using hm4⟩

/-- 14. `Func.wp` proof for `$gcm_ghash_feed`. -/
theorem gcmGhashFeedFn_wp (Γ : Env)
    (hStep : ∀ args m Q X, gcmGhashStepSpec args m Q X →
      Γ "gcm_ghash_step" [i64, i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, gcmGhashFeedSpec args m Q X → Func.wp Γ gcmGhashFeedFn.body args m Q X := by
  rintro ⟨acc16, h16, data, data_len, tmp32, ⟨⟩⟩ m Q X
    ⟨acc, h, dataBs, oldTmp, R, hlenLt, holdTmp, rfl, hm, hQ⟩
  let nblk := dataBs.length / 16; let rem := dataBs.length % 16
  have hnblkLt : nblk < 2 ^ 64 := by omega
  have h16nLt : 16 * nblk < 2 ^ 64 := by omega
  have hremLt : rem < 2 ^ 64 := by omega
  dsimp only [Func.wp, gcmGhashFeedFn, gcmGhashFeedBody]; t_wp_unfold; rw [bv64_lshr4 hlenLt]
  refine wp_join_group
    (fun () m1 => ∃ (curAcc : GhashBlock) (curTmp : List UInt8), curTmp.length = 32 ∧
      ghashPadded h curAcc (dataBs.drop (16 * nblk)) = ghashPadded h acc dataBs ∧
      (Eq (curAcc.toBytes.At acc16) ⋆ Eq (h.toBytes.At h16) ⋆
        Eq (dataBs.At data) ⋆ Eq (curTmp.At tmp32) ⋆ R) m1)
    (fun _ () m1 ⟨curAcc, curTmp, hcurTmpL, hpadEq, hm1⟩ => ?_) (fun JTail hTail => ?_)
  · dsimp only [Blocks.get_here]; t_wp_unfold; rw [bv64_and15 hlenLt]
    let tailBs := dataBs.drop (16 * nblk)
    have htailL : tailBs.length = rem := by dsimp [tailBs]; rw [List.length_drop]; omega
    refine ⟨fun hhasRem => ?_, fun hnoRem => ?_⟩
    · have hremPos : 0 < rem := by
        rcases Nat.eq_zero_or_pos rem with h0 | hp
        · exact absurd (by dsimp only [rem] at h0; rw [h0]; rfl) hhasRem
        · exact hp
      have hremLt16 : rem < 16 := Nat.mod_lt _ (by decide)
      have htmpHiL : (curTmp.drop 16).length = 16 := by rw [List.length_drop, hcurTmpL]
      have htmpSplit := eq_At_split2 tmp32 (bs := curTmp) (k := 16) (by omega) (by omega)
      obtain ⟨tmpLoW, htmpLoLen, hmTmpW⟩ := region_to_word8Array_sep tmp32 2 (by decide)
        (eq_At_to_region_sep (n := 8 * 2) (by rw [List.length_take_of_le (by omega)])
          (show (Eq ((curTmp.take 16).At tmp32) ⋆ (Eq ((curTmp.drop 16).At (tmp32 + 16)) ⋆
              Eq (curAcc.toBytes.At acc16) ⋆ Eq (h.toBytes.At h16) ⋆ Eq (dataBs.At data) ⋆ R))
              m1 by
            rw [htmpSplit] at hm1; framecalc using hm1))
      obtain ⟨ok0, ok1, hmZero0⟩ := gcm_store_zero_aes16 tmp32 htmpLoLen hmTmpW
      refine ⟨ok0, ok1, ?_⟩
      have hrep16 : AesBlock.zero.toBytes = List.replicate 16 (0 : UInt8) := by t_kernel_rfl
      let F := Eq ((curTmp.drop 16).At (tmp32 + 16)) ⋆ Eq (curAcc.toBytes.At acc16) ⋆
        Eq (h.toBytes.At h16) ⋆ Eq (dataBs.At data) ⋆ R
      have hmZero : (Eq ((List.replicate 16 (0 : UInt8)).At tmp32) ⋆ F)
          (storeMem (storeMem m1 i64 tmp32 0#64) i64 (tmp32 + 8) 0#64) := by
        rw [← hrep16]; exact hmZero0
      rw [bv64_shl4 h16nLt]
      have hdataSplit : Eq (dataBs.At data) = (Eq ((dataBs.take (16 * nblk)).At data) ⋆
          Eq (tailBs.At (data + BitVec.ofNat 64 (16 * nblk)))) := by
        simpa [tailBs] using eq_At_split2 data (bs := dataBs) (k := 16 * nblk) (by omega) (by omega)
      let padTail := tailBs ++ List.replicate (16 - rem) (0 : UInt8)
      have hpadTailL : padTail.length = 16 := by simp [padTail, htailL]; omega
      refine wp_loop_break_group (fun () m4 => (Eq (padTail.At tmp32) ⋆ F) m4)
        (fun n (i, ()) m4 => ∃ k : Nat, k < rem ∧ n = rem - 1 - k ∧ i = BitVec.ofNat 64 k ∧
          (Eq ((tailBs.take k ++ List.replicate (16 - k) 0).At tmp32) ⋆ F) m4)
        (fun _ () m4 hm4 => ?_) (fun B L n ⟨i, ⟨⟩⟩ m4 hB hL ⟨k, hk, hn, hi, hm4⟩ => ?_)
        (fun B L _ hL => by
          t_wp_unfold
          exact hL (rem - 1) (0#64, ()) _ ⟨0, hremPos, by omega, rfl, by simpa using hmZero⟩)
      · dsimp only [Blocks.get_here]; t_wp_unfold; let blkTail := GhashBlock.ofBytes padTail
        have hmStep : (Eq (curAcc.toBytes.At acc16) ⋆ Eq (h.toBytes.At h16) ⋆
            Eq (blkTail.toBytes.At tmp32) ⋆ Eq ((curTmp.drop 16).At (tmp32 + 16)) ⋆
            (Eq (dataBs.At data) ⋆ R)) m4 := by
          rw [GhashBlock.toBytes_ofBytes padTail hpadTailL]
          dsimp only [F] at hm4; framecalc using hm4
        refine wp_call4_void _ (hStep _ m4 _ _ ⟨curAcc, h, blkTail, curTmp.drop 16, _, htmpHiL,
          hmStep, fun m5 hm5 => hm5⟩) fun m5 hm5 => ?_
        t_wp_unfold
        have hghTail : gf128Mul (curAcc.xor blkTail) h = ghashPadded h acc dataBs := by
          rw [← hpadEq]
          dsimp only [blkTail, padTail]
          rw [← htailL]
          exact (ghashPadded_tail h curAcc (htailL ▸ hremPos) (htailL ▸ hremLt16)).symm
        rw [hghTail] at hm5
        let newTmp := blkTail.toBytes ++ (curAcc.xor blkTail).toBytes
        have hmMerge : (Eq ((ghashPadded h acc dataBs).toBytes.At acc16) ⋆
            Eq (h.toBytes.At h16) ⋆ Eq (dataBs.At data) ⋆ Eq (newTmp.At tmp32) ⋆ R) m5 := by
          dsimp only [newTmp]
          rw [eq_append_At tmp32 _ _ (by simp [GhashBlock.toBytes_length]),
            GhashBlock.toBytes_length, show BitVec.ofNat 64 16 = 16 from rfl]
          framecalc using hm5
        exact hQ newTmp m5 (by simp [newTmp, GhashBlock.toBytes_length]) hmMerge
      · subst hi; dsimp only [Blocks.get_here]; t_wp_unfold
        have hmTail : (Eq (tailBs.At (data + BitVec.ofNat 64 (16 * nblk))) ⋆
            (Eq ((tailBs.take k ++ List.replicate (16 - k) 0).At tmp32) ⋆
             Eq ((dataBs.take (16 * nblk)).At data) ⋆ Eq ((curTmp.drop 16).At (tmp32 + 16)) ⋆
             Eq (curAcc.toBytes.At acc16) ⋆ Eq (h.toBytes.At h16) ⋆ R)) m4 := by
          have hm4' := hm4; dsimp only [F] at hm4'; rw [hdataSplit] at hm4'; framecalc using hm4'
        have hl := loadu8_At (i := k) (by omega) (by omega) hmTail
        have hbufL : (tailBs.take k ++ List.replicate (16 - k) 0).length = 16 := by
          simp [List.length_take_of_le (by omega : k ≤ tailBs.length), List.length_replicate]; omega
        obtain ⟨hok, hm4'⟩ := storeu8_At (i := k) (BitVec.ofNat 8 (tailBs[k]'(by omega)).toNat)
          (by omega) (by omega) hm4
        refine ⟨BitVec.ofNat 8 (tailBs[k]'(by omega)).toNat, hl, hok, ?_⟩
        rw [gcm_tail_pad_set (by omega) (by omega)] at hm4'
        obtain ⟨hi1, hlt1, heq1⟩ := bv64_cultl_step1 hremLt hk
        refine ⟨fun hmore => ?_, fun hdone => ?_⟩
        · have hk1 : k + 1 < rem := hlt1 hmore
          exact hi1 ▸ hL (rem - 1 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) _ (by omega)
            ⟨k + 1, hk1, by omega, rfl, hm4'⟩
        · rw [heq1 hdone, List.take_of_length_le (by omega)] at hm4'; exact hB () _ hm4'
    · have hrem0 : rem = 0 := by
        have h1 : (BitVec.ofNat 64 rem).toNat = 0 := by rw [hnoRem]; rfl
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt] using h1
      have hnil : dataBs.drop (16 * nblk) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [List.length_drop]; omega)
      rw [hnil, ghashPadded_nil] at hpadEq; rw [hpadEq] at hm1; exact hQ curTmp m1 hcurTmpL hm1
  · t_wp_unfold; refine ⟨fun hhasBlk => ?_, fun hnoBlk => ?_⟩
    · have hnPos : 0 < nblk := by
        rcases Nat.eq_zero_or_pos nblk with h0 | hp
        · exact absurd (by dsimp only [nblk] at h0; rw [h0]; rfl) hhasBlk
        · exact hp
      refine wp_loop_break_group
        (fun () m1 => ∃ (curAcc : GhashBlock) (curTmp : List UInt8), curTmp.length = 32 ∧
          ghashPadded h curAcc (dataBs.drop (16 * nblk)) = ghashPadded h acc dataBs ∧
          (Eq (curAcc.toBytes.At acc16) ⋆ Eq (h.toBytes.At h16) ⋆
            Eq (dataBs.At data) ⋆ Eq (curTmp.At tmp32) ⋆ R) m1)
        (fun n (dp, rem_blk, ()) m1 => ∃ k : Nat, k < nblk ∧ n = nblk - 1 - k ∧
          dp = data + BitVec.ofNat 64 (16 * k) ∧ rem_blk = BitVec.ofNat 64 (nblk - k) ∧
          ∃ (curAcc : GhashBlock) (curTmp : List UInt8), curTmp.length = 32 ∧
            ghashPadded h curAcc (dataBs.drop (16 * k)) = ghashPadded h acc dataBs ∧
            (Eq (curAcc.toBytes.At acc16) ⋆ Eq (h.toBytes.At h16) ⋆
              Eq (dataBs.At data) ⋆ Eq (curTmp.At tmp32) ⋆ R) m1)
        (fun _ () m1 hpost => by dsimp only [Blocks.get_here]; t_wp_unfold; exact hTail () m1 hpost)
        (fun B L n ⟨dp, rem_blk, ⟨⟩⟩ m1 hB hL ⟨k, hk, hn, hdp, hremB, curAcc, curTmp,
          hcurTmpL, hpadEq, hm1⟩ => ?_)
        (fun B L _ hL => by
          t_wp_unfold
          exact hL (nblk - 1) (data, BitVec.ofNat 64 nblk, ()) m
            ⟨0, hnPos, by omega, by simp, by simp, acc, oldTmp, holdTmp, by simp, hm⟩)
      subst hdp hremB; dsimp only [Blocks.get_here]
      have h16le : 16 ≤ (dataBs.drop (16 * k)).length := by rw [List.length_drop]; omega
      let blk := GhashBlock.ofBytes ((dataBs.drop (16 * k)).take 16)
      have hdataSplit := gcm_dataBs_split3 data h16le (by omega)
      have htmp16L : (curTmp.take 16).length = 16 := List.length_take_of_le (by omega)
      have htmpHiL : (curTmp.drop 16).length = 16 := by rw [List.length_drop, hcurTmpL]
      have htmpSplit := eq_At_split2 tmp32 (bs := curTmp) (k := 16) (by omega) (by omega)
      have hmStep : (Eq (curAcc.toBytes.At acc16) ⋆ Eq (h.toBytes.At h16) ⋆
          Eq (blk.toBytes.At (data + BitVec.ofNat 64 (16 * k))) ⋆
          Eq ((curTmp.take 16).At tmp32) ⋆
          (Eq ((dataBs.take (16 * k)).At data) ⋆
           Eq ((dataBs.drop (16 * (k + 1))).At (data + BitVec.ofNat 64 (16 * (k + 1)))) ⋆
           Eq ((curTmp.drop 16).At (tmp32 + 16)) ⋆ R)) m1 := by
        have hm1' := hm1; rw [hdataSplit, htmpSplit] at hm1'; framecalc using hm1'
      refine wp_call4_void _
        (hStep _ m1 _ _ ⟨curAcc, h, blk, curTmp.take 16, _, htmp16L, hmStep, fun m2 hm2 => hm2⟩)
        fun m2 hm2 => ?_
      t_wp_unfold
      let nextAcc := gf128Mul (curAcc.xor blk) h
      let nextTmp := (curAcc.xor blk).toBytes ++ curTmp.drop 16
      have hnextTmpL : nextTmp.length = 32 := by simp [nextTmp, GhashBlock.toBytes_length, htmpHiL]
      have hm2' : (Eq (nextAcc.toBytes.At acc16) ⋆ Eq (h.toBytes.At h16) ⋆
          Eq (dataBs.At data) ⋆ Eq (nextTmp.At tmp32) ⋆ R) m2 := by
        have htmpRe : Eq (nextTmp.At tmp32) =
            (Eq ((curAcc.xor blk).toBytes.At tmp32) ⋆ Eq ((curTmp.drop 16).At (tmp32 + 16))) := by
          dsimp only [nextTmp]
          rw [eq_append_At tmp32 _ _ (by simp [GhashBlock.toBytes_length, htmpHiL]),
            GhashBlock.toBytes_length]; rfl
        rw [htmpRe, hdataSplit]; framecalc using hm2
      have hpadNext :
          ghashPadded h nextAcc (dataBs.drop (16 * (k + 1))) = ghashPadded h acc dataBs := by
        rw [← hpadEq, ghashPadded_step_full h curAcc h16le, List.drop_drop,
          show 16 * k + 16 = 16 * (k + 1) by omega]
      have hsub1 : BitVec.ofNat 64 (nblk - k) - (1 : BitVec 64) =
          BitVec.ofNat 64 (nblk - (k + 1)) := by apply BitVec.eq_of_toNat_eq; simp; omega
      have hdpNext : data + BitVec.ofNat 64 (16 * k) + (16 : BitVec 64) =
          data + BitVec.ofNat 64 (16 * (k + 1)) := by
        rw [BitVec.add_assoc, show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
          bv64_add_ofNat_nat, show 16 * k + 16 = 16 * (k + 1) by omega]
      rw [hsub1, hdpNext]; refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hk1 : k + 1 < nblk := by
          rcases Nat.lt_or_ge (k + 1) nblk with hlt | hge
          · exact hlt
          · exact False.elim (hmore (by simp [show nblk - (k + 1) = 0 by omega]))
        exact hL (nblk - 1 - (k + 1))
          (data + BitVec.ofNat 64 (16 * (k + 1)), BitVec.ofNat 64 (nblk - (k + 1)), ()) m2
          (by omega) ⟨k + 1, hk1, by omega, rfl, rfl, nextAcc, nextTmp, hnextTmpL, hpadNext, hm2'⟩
      · have hk1 : k + 1 = nblk := by
          have h0 : (BitVec.ofNat 64 (nblk - (k + 1))).toNat = 0 := by rw [hdone]; rfl
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0; omega
        rw [hk1] at hpadNext; exact hB () m2 ⟨nextAcc, nextTmp, hnextTmpL, hpadNext, hm2'⟩
    · have hn0 : nblk = 0 := by
        have h0 : (BitVec.ofNat 64 nblk).toNat = 0 := by rw [hnoBlk]; rfl
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnblkLt] using h0
      exact hTail () m ⟨acc, oldTmp, holdTmp, by simp [hn0], hm⟩

theorem gcm_iv_load_elim {p : BitVec 64} {iv12 : List UInt8} {F : Mem 64 → Prop}
    {m : Mem 64} (hivL : iv12.length = 12) (hm : (Eq (iv12.At p) ⋆ F) m) :
    ∃ (iv0_7 : BitVec 64) (iv8_11 : BitVec 32),
      Int.toBytes 8 iv0_7.toNat = iv12.take 8 ∧ Int.toBytes 4 iv8_11.toInt = iv12.drop 8 ∧
      loadVal m i64 p = some iv0_7 ∧ loadVal m i32 (p + 8) = some iv8_11 := by
  have hivSplit := eq_At_split2 p (bs := iv12) (k := 8) (by omega) (by omega)
  obtain ⟨iv0_7, h0, hm0⟩ := eq_At_bytes8_elim (List.length_take_of_le (by omega))
    (show (Eq ((iv12.take 8).At p) ⋆ (Eq ((iv12.drop 8).At (p + 8)) ⋆ F)) m by
      rw [hivSplit] at hm; framecalc using hm)
  obtain ⟨iv8_11, h8, hm8⟩ := eq_At_bytes4_elim (by rw [List.length_drop, hivL])
    (show (Eq ((iv12.drop 8).At (p + 8)) ⋆ (word8Array p [iv0_7] ⋆ F)) m by
      framecalc using hm0)
  have l0 := load_word8Array (i := 0) (by simp) hm0
  have l8 := loadVal_array (t := i32) (i := 0) (by decide) (by simp) hm8
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at l0 l8
  exact ⟨iv0_7, iv8_11, h0, h8, l0, l8⟩

theorem region64_to_in64_split (in64 : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region in64 64 ⋆ R) m) :
    ∃ (old0 : BitVec 64) (old8 old12 : BitVec 32) (old16 old32 : List (BitVec 64)),
      old16.length = 2 ∧ old32.length = 4 ∧
      (word8Array in64 [old0] ⋆ array (t := i32) (in64 + 8) [old8] ⋆
        array (t := i32) (in64 + 12) [old12] ⋆ word8Array (in64 + 16) old16 ⋆
        word8Array (in64 + 32) old32 ⋆ R) m := by
  have hs : region in64 64 = (region in64 8 ⋆ region (in64 + 8) 4 ⋆ region (in64 + 12) 4 ⋆
      region (in64 + 16) 16 ⋆ region (in64 + 32) 32) := by
    have s1 := region_split (a := in64) (n1 := 8) (n2 := 56) (by decide)
    have s2 := region_split (a := in64 + 8) (n1 := 4) (n2 := 52) (by decide)
    have s3 := region_split (a := in64 + 12) (n1 := 4) (n2 := 48) (by decide)
    have s4 := region_split (a := in64 + 16) (n1 := 16) (n2 := 32) (by decide)
    rw [show (8 + 56 : Nat) = 64 from rfl] at s1
    rw [show (4 + 52 : Nat) = 56 from rfl, BitVec.add_assoc,
      show (8 : BitVec 64) + BitVec.ofNat 64 4 = 12 from rfl] at s2
    rw [show (4 + 48 : Nat) = 52 from rfl, BitVec.add_assoc,
      show (12 : BitVec 64) + BitVec.ofNat 64 4 = 16 from rfl] at s3
    rw [show (16 + 32 : Nat) = 48 from rfl, BitVec.add_assoc,
      show (16 : BitVec 64) + BitVec.ofNat 64 16 = 32 from rfl] at s4
    rw [s1, show BitVec.ofNat 64 8 = 8 from rfl, s2, s3, s4, ← sep_assoc, ← sep_assoc,
      ← sep_assoc]
  rw [hs] at hm
  obtain ⟨ws0, hws0, hm0⟩ := region_to_word8Array_sep in64 1 (by decide)
    (by framecalc using hm : (region in64 (8 * 1) ⋆ _) m)
  obtain ⟨ws8, hws8, hm8⟩ := region_to_array4_sep (in64 + 8) 1 (by decide)
    (by framecalc using hm0 : (region (in64 + 8) (4 * 1) ⋆ _) m)
  obtain ⟨ws12, hws12, hm12⟩ := region_to_array4_sep (in64 + 12) 1 (by decide)
    (by framecalc using hm8 : (region (in64 + 12) (4 * 1) ⋆ _) m)
  obtain ⟨old16, h16, hm16⟩ := region_to_word8Array_sep (in64 + 16) 2 (by decide)
    (by framecalc using hm12 : (region (in64 + 16) (8 * 2) ⋆ _) m)
  obtain ⟨old32, h32, hm32⟩ := region_to_word8Array_sep (in64 + 32) 4 (by decide)
    (by framecalc using hm16 : (region (in64 + 32) (8 * 4) ⋆ _) m)
  rcases ws0 with _ | ⟨w0, _ | _⟩ <;> simp at hws0
  rcases ws8 with _ | ⟨w8, _ | _⟩ <;> simp at hws8
  rcases ws12 with _ | ⟨w12, _ | _⟩ <;> simp at hws12
  exact ⟨w0, w8, w12, old16, old32, h16, h32, by framecalc using hm32⟩

theorem in64_blocks4_eq (in64 : BitVec 64) {iv12 : List UInt8} (hivL : iv12.length = 12)
    (ctr : BitVec 32) :
    (Eq ((iv12.take 8).At in64) ⋆ Eq ((iv12.drop 8).At (in64 + 8)) ⋆
      Eq ((u32ToBEBytes ctr.toNat).At (in64 + 12)) ⋆
      Eq (AesBlock.zero.toBytes.At (in64 + 16)) ⋆
      Eq (AesBlock.zero.toBytes.At (in64 + 32)) ⋆
      Eq (AesBlock.zero.toBytes.At (in64 + 48))) =
    word8Array in64
      (blocks4Words (inc32Block iv12 ctr) AesBlock.zero AesBlock.zero AesBlock.zero) := by
  have hb0 : (Eq ((iv12.take 8).At in64) ⋆ Eq ((iv12.drop 8).At (in64 + 8)) ⋆
      Eq ((u32ToBEBytes ctr.toNat).At (in64 + 12))) =
      Eq ((inc32Block iv12 ctr).toBytes.At in64) := by
    rw [inc32Block_toBytes hivL ctr, eq_At_12_u32be_merge in64 hivL ctr]
  have hre : (Eq ((iv12.take 8).At in64) ⋆ Eq ((iv12.drop 8).At (in64 + 8)) ⋆
      Eq ((u32ToBEBytes ctr.toNat).At (in64 + 12)) ⋆
      Eq (AesBlock.zero.toBytes.At (in64 + 16)) ⋆
      Eq (AesBlock.zero.toBytes.At (in64 + 32)) ⋆
      Eq (AesBlock.zero.toBytes.At (in64 + 48))) =
      ((Eq ((iv12.take 8).At in64) ⋆ Eq ((iv12.drop 8).At (in64 + 8)) ⋆
        Eq ((u32ToBEBytes ctr.toNat).At (in64 + 12))) ⋆
       Eq (AesBlock.zero.toBytes.At (in64 + 16)) ⋆
       Eq (AesBlock.zero.toBytes.At (in64 + 32)) ⋆
       Eq (AesBlock.zero.toBytes.At (in64 + 48))) := by ac_rfl
  rw [hre, hb0, word8Array_eq in64 _ (by simp [blocks4Words_length]), bytesN8_blocks4Words,
    List.append_assoc, List.append_assoc,
    eq_append_At in64 (inc32Block iv12 ctr).toBytes _ (by simp [AesBlock.toBytes_length]),
    AesBlock.toBytes_length, show BitVec.ofNat 64 16 = 16 from rfl,
    eq_append_At (in64 + 16) AesBlock.zero.toBytes _ (by simp [AesBlock.toBytes_length]),
    AesBlock.toBytes_length, BitVec.add_assoc,
    show (16 : BitVec 64) + BitVec.ofNat 64 16 = 32 from rfl,
    eq_append_At (in64 + 32) AesBlock.zero.toBytes AesBlock.zero.toBytes
      (by simp [AesBlock.toBytes_length]),
    AesBlock.toBytes_length, BitVec.add_assoc,
    show (32 : BitVec 64) + BitVec.ofNat 64 16 = 48 from rfl,
    sep_assoc, sep_assoc]

theorem blocks4_word8Array_to_bytes (out64 : BitVec 64) (b0 b1 b2 b3 : AesBlock) :
    word8Array out64 (blocks4Words b0 b1 b2 b3) =
      (Eq (b0.toBytes.At out64) ⋆ Eq (b1.toBytes.At (out64 + 16)) ⋆
       Eq ((b2.toBytes ++ b3.toBytes).At (out64 + 32))) := by
  rw [word8Array_eq out64 _ (by simp [blocks4Words_length]), bytesN8_blocks4Words,
    List.append_assoc, List.append_assoc,
    eq_append_At out64 b0.toBytes _ (by simp [AesBlock.toBytes_length]),
    AesBlock.toBytes_length, show BitVec.ofNat 64 16 = 16 from rfl,
    eq_append_At (out64 + 16) b1.toBytes (b2.toBytes ++ b3.toBytes)
      (by simp [AesBlock.toBytes_length]),
    AesBlock.toBytes_length, BitVec.add_assoc,
    show (16 : BitVec 64) + BitVec.ofNat 64 16 = 32 from rfl, sep_assoc]

private theorem gcmGctrCore_init_mem
    {j0_ws144 : BitVec 64} {iv12 ws128 : List UInt8} {ctr0 : BitVec 32}
    {F : Mem 64 → Prop} {m : Mem 64} (hivL : iv12.length = 12) (hwsL : ws128.length = 128)
    (hm : (Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆
      Eq (ws128.At (j0_ws144 + 16)) ⋆ F) m) :
    ∃ (iv0_7 : BitVec 64) (iv8_11 old12 : BitVec 32) (oldOut64 : List (BitVec 64)) (m1 : Mem 64),
      loadVal m i64 j0_ws144 = some iv0_7 ∧ loadVal m i32 (j0_ws144 + 8) = some iv8_11 ∧
      loadVal m i32 (j0_ws144 + 12) = some (bswap32 ctr0) ∧
      Int.toBytes 8 iv0_7.toNat = iv12.take 8 ∧ Int.toBytes 4 iv8_11.toInt = iv12.drop 8 ∧
      oldOut64.length = 8 ∧
      (let in64 := j0_ws144 + 16; let out64 := j0_ws144 + 80
       let m2 := storeMem (storeMem m i64 in64 iv0_7) i32 (in64 + 8) iv8_11
       let m3 := storeMem (storeMem m2 i64 (in64 + 16) 0#64) i64 (in64 + 24) 0#64
       let m4 := storeMem (storeMem m3 i64 (in64 + 32) 0#64) i64 (in64 + 40) 0#64
       storeOk m i64 in64 ∧ storeOk (storeMem m i64 in64 iv0_7) i32 (in64 + 8) ∧
       storeOk m2 i64 (in64 + 16) ∧ storeOk (storeMem m2 i64 (in64 + 16) 0#64) i64 (in64 + 24) ∧
       storeOk m3 i64 (in64 + 32) ∧ storeOk (storeMem m3 i64 (in64 + 32) 0#64) i64 (in64 + 40) ∧
       storeOk m4 i64 (in64 + 48) ∧ storeOk (storeMem m4 i64 (in64 + 48) 0#64) i64 (in64 + 56) ∧
       m1 = storeMem (storeMem m4 i64 (in64 + 48) 0#64) i64 (in64 + 56) 0#64 ∧
       (Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ Eq ((iv12.take 8).At in64) ⋆
        Eq ((iv12.drop 8).At (in64 + 8)) ⋆ array (t := i32) (in64 + 12) [old12] ⋆
        Eq (AesBlock.zero.toBytes.At (in64 + 16)) ⋆
        Eq (AesBlock.zero.toBytes.At (in64 + 32)) ⋆
        Eq (AesBlock.zero.toBytes.At (in64 + 48)) ⋆ word8Array out64 oldOut64 ⋆ F) m1) := by
  have hj0Split := (eq_At_12_u32be_merge j0_ws144 hivL ctr0).symm
  obtain ⟨iv0_7, hiv0_7Bytes, hmJ0⟩ := eq_At_bytes8_elim (List.length_take_of_le (by omega))
    (show (Eq ((iv12.take 8).At j0_ws144) ⋆ (Eq ((iv12.drop 8).At (j0_ws144 + 8)) ⋆
        Eq ((u32ToBEBytes ctr0.toNat).At (j0_ws144 + 12)) ⋆
        Eq (ws128.At (j0_ws144 + 16)) ⋆ F)) m by rw [hj0Split] at hm; framecalc using hm)
  obtain ⟨iv8_11, hiv8_11Bytes, hmJ8⟩ := eq_At_bytes4_elim (by rw [List.length_drop, hivL])
    (show (Eq ((iv12.drop 8).At (j0_ws144 + 8)) ⋆ (word8Array j0_ws144 [iv0_7] ⋆
        Eq ((u32ToBEBytes ctr0.toNat).At (j0_ws144 + 12)) ⋆
        Eq (ws128.At (j0_ws144 + 16)) ⋆ F)) m by framecalc using hmJ0)
  have hctrAt : Eq ((u32ToBEBytes ctr0.toNat).At (j0_ws144 + 12)) =
      array (t := i32) (j0_ws144 + 12) [bswap32 ctr0] := by
    rw [array_i32_singleton_eq_At, int_toBytes_bswap32_toInt]
  have hmJ12 : (array (t := i32) (j0_ws144 + 12) [bswap32 ctr0] ⋆
      (array (t := i32) (j0_ws144 + 8) [iv8_11] ⋆ word8Array j0_ws144 [iv0_7] ⋆
       Eq (ws128.At (j0_ws144 + 16)) ⋆ F)) m := by rw [← hctrAt]; framecalc using hmJ8
  have lj0 := load_word8Array (i := 0) (by simp) hmJ0
  have lj8 := loadVal_array (t := i32) (i := 0) (by decide) (by simp) hmJ8
  have lj12 := loadVal_array (t := i32) (i := 0) (by decide) (by simp) hmJ12
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at lj0 lj8 lj12
  let in64 := j0_ws144 + 16; let out64 := j0_ws144 + 80
  have hwsSplit := eq_At_split2 in64 (bs := ws128) (k := 64) (by omega) (by omega)
  rw [show in64 + BitVec.ofNat 64 64 = out64 by dsimp [in64, out64]; rw [BitVec.add_assoc]; rfl]
    at hwsSplit
  have hmInReg : (region in64 64 ⋆ (region out64 64 ⋆
      Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ F)) m := by
    have hm1 : (Eq ((ws128.take 64).At in64) ⋆ (Eq ((ws128.drop 64).At out64) ⋆
        Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ F)) m := by
      rw [hwsSplit] at hm; framecalc using hm
    have hm2 := eq_At_to_region_sep (List.length_take_of_le (by omega)) hm1
    have hm2' : (Eq ((ws128.drop 64).At out64) ⋆ (region in64 64 ⋆
        Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ F)) m := by framecalc using hm2
    have hm3 := eq_At_to_region_sep (by rw [List.length_drop, hwsL]) hm2'
    framecalc using hm3
  obtain ⟨old0, old8, old12, old16, old32, hold16L, hold32L, hmInS⟩ :=
    region64_to_in64_split in64 hmInReg
  obtain ⟨oldOut64, holdOut64L, hmS0⟩ := region_to_word8Array_sep out64 8 (by decide)
    (by framecalc using hmInS : (region out64 (8 * 8) ⋆ _) m)
  obtain ⟨okIn0, hmS1⟩ := store_word8Array (i := 0) iv0_7 (by simp)
    (show (word8Array in64 [old0] ⋆ (array (t := i32) (in64 + 8) [old8] ⋆
      array (t := i32) (in64 + 12) [old12] ⋆ word8Array (in64 + 16) old16 ⋆
      word8Array (in64 + 32) old32 ⋆ word8Array out64 oldOut64 ⋆
      Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ F)) m by framecalc using hmS0)
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at okIn0 hmS1
  have hmS1' : (array (t := i32) (in64 + 8) [old8] ⋆ (word8Array in64 [iv0_7] ⋆
      array (t := i32) (in64 + 12) [old12] ⋆ word8Array (in64 + 16) old16 ⋆
      word8Array (in64 + 32) old32 ⋆ word8Array out64 oldOut64 ⋆
      Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ F))
      (storeMem m i64 in64 iv0_7) := by framecalc using hmS1
  obtain ⟨okIn8, hmS2⟩ := store_array (t := i32) (i := 0) iv8_11 (by decide) (by simp) hmS1'
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at okIn8 hmS2
  have hmS2' : (word8Array (in64 + 16) old16 ⋆ (word8Array in64 [iv0_7] ⋆
      array (t := i32) (in64 + 8) [iv8_11] ⋆ array (t := i32) (in64 + 12) [old12] ⋆
      word8Array (in64 + 32) old32 ⋆ word8Array out64 oldOut64 ⋆
      Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ F))
      (storeMem (storeMem m i64 in64 iv0_7) i32 (in64 + 8) iv8_11) := by framecalc using hmS2
  obtain ⟨okZ0, okZ1, hmZ1⟩ := gcm_store_zero_aes16 (in64 + 16) hold16L hmS2'
  have hmZ1' : (word8Array (in64 + 32) old32 ⋆ (word8Array in64 [iv0_7] ⋆
      array (t := i32) (in64 + 8) [iv8_11] ⋆ array (t := i32) (in64 + 12) [old12] ⋆
      Eq (AesBlock.zero.toBytes.At (in64 + 16)) ⋆ word8Array out64 oldOut64 ⋆
      Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ F))
      (storeMem (storeMem (storeMem (storeMem m i64 in64 iv0_7) i32 (in64 + 8) iv8_11)
        i64 (in64 + 16) 0#64) i64 (in64 + 24) 0#64) := by framecalc using hmZ1
  obtain ⟨okZ2, okZ3, okZ4, okZ5, hmZ5⟩ := gcm_store_zero_aes32 (in64 + 32) hold32L hmZ1'
  have hIn0Eq : word8Array in64 [iv0_7] = Eq ((iv12.take 8).At in64) := by
    rw [word8Array_eq in64 [iv0_7] (by simp), bytesN, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hiv0_7Bytes]
  have hIn8Eq : array (t := i32) (in64 + 8) [iv8_11] = Eq ((iv12.drop 8).At (in64 + 8)) := by
    rw [array_i32_singleton_eq_At, hiv8_11Bytes]
  rw [hIn0Eq, hIn8Eq] at hmZ5
  simp only [BitVec.add_assoc, show (16 : BitVec 64) + 8 = 24 from rfl,
    show (32 : BitVec 64) + 8 = 40 from rfl,
    show (32 : BitVec 64) + 16 = 48 from rfl,
    show (32 : BitVec 64) + 24 = 56 from rfl] at okZ1 okZ3 okZ4 okZ5 hmZ5
  exact ⟨iv0_7, iv8_11, old12, oldOut64, _, lj0, lj8, lj12, hiv0_7Bytes, hiv8_11Bytes,
    holdOut64L, okIn0, okIn8, okZ0, okZ1, okZ2, okZ3, okZ4, okZ5, rfl, by framecalc using hmZ5⟩

private theorem gcmGctrCore_finish_mem
    {out j0_ws144 : BitVec 64} {gctrPre xChunk : List UInt8}
    {off : Nat} {c0 c1 : AesBlock} {iv12 : List UInt8} {ctr : BitVec 32} {F : Mem 64 → Prop}
    {m2 : Mem 64} (hpreL : gctrPre.length = off) (_hxL : xChunk.length ≤ 16)
    (hfit : off + xChunk.length ≤ 2 ^ 64)
    (hm2 : (Eq (xChunk.At (out + BitVec.ofNat 64 off)) ⋆ Eq (gctrPre.At out) ⋆
      Eq (c0.toBytes.At (j0_ws144 + 80)) ⋆ Eq (c1.toBytes.At (j0_ws144 + 80 + 16)) ⋆
      Eq ((c1.toBytes ++ c1.toBytes).At (j0_ws144 + 80 + 32)) ⋆
      word8Array (j0_ws144 + 16)
        (blocks4Words (inc32Block iv12 ctr) AesBlock.zero AesBlock.zero AesBlock.zero) ⋆ F) m2) :
    ∃ ws128' : List UInt8, ws128'.length = 128 ∧
      (Eq ((gctrPre ++ xChunk).At out) ⋆ Eq (ws128'.At (j0_ws144 + 16)) ⋆ F) m2 := by
  let in64 := j0_ws144 + 16; let out64 := j0_ws144 + 80
  let in64Bs := (inc32Block iv12 ctr).toBytes ++
    AesBlock.zero.toBytes ++ AesBlock.zero.toBytes ++ AesBlock.zero.toBytes
  let out64Bs := c0.toBytes ++ c1.toBytes ++ (c1.toBytes ++ c1.toBytes)
  have hin64BsL : in64Bs.length = 64 := by simp [in64Bs, AesBlock.toBytes_length]
  have hout64BsL : out64Bs.length = 64 := by simp [out64Bs, AesBlock.toBytes_length]
  have hIn64Re : word8Array in64 (blocks4Words (inc32Block iv12 ctr)
      AesBlock.zero AesBlock.zero AesBlock.zero) = Eq (in64Bs.At in64) := by
    rw [word8Array_eq in64 _ (by simp [blocks4Words_length]), bytesN8_blocks4Words]
  have hOut64Re : (Eq (c0.toBytes.At out64) ⋆ Eq (c1.toBytes.At (out64 + 16)) ⋆
      Eq ((c1.toBytes ++ c1.toBytes).At (out64 + 32))) = Eq (out64Bs.At out64) := by
    rw [← blocks4_word8Array_to_bytes, word8Array_eq out64 _ (by simp [blocks4Words_length]),
      bytesN8_blocks4Words, List.append_assoc]
  rw [hIn64Re] at hm2
  have hmA : ((Eq (gctrPre.At out) ⋆ Eq (xChunk.At (out + BitVec.ofNat 64 off))) ⋆
      ((Eq (c0.toBytes.At out64) ⋆ Eq (c1.toBytes.At (out64 + 16)) ⋆
        Eq ((c1.toBytes ++ c1.toBytes).At (out64 + 32))) ⋆
       Eq (in64Bs.At in64) ⋆ F)) m2 := by framecalc using hm2
  rw [← hpreL, ← eq_append_At out gctrPre xChunk (by omega), hOut64Re] at hmA
  have hmB : ((Eq (in64Bs.At in64) ⋆ Eq (out64Bs.At out64)) ⋆
      Eq ((gctrPre ++ xChunk).At out) ⋆ F) m2 := by framecalc using hmA
  have houtEq : out64 = in64 + BitVec.ofNat 64 in64Bs.length := by
    rw [hin64BsL]; dsimp [in64, out64]; rw [BitVec.add_assoc]; rfl
  rw [houtEq, ← eq_append_At in64 in64Bs out64Bs (by omega)] at hmB
  exact ⟨in64Bs ++ out64Bs, by simp [hin64BsL, hout64BsL], by framecalc using hmB⟩

/-- 15. `Func.wp` proof for `$gcm_gctr_core`. -/
theorem gcmGctrCoreFn_wp (Γ : Env)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, gcmGctrCoreSpec args m Q X → Func.wp Γ gcmGctrCoreFn.body args m Q X := by
  rintro ⟨out, inp, len, rk_buf, j0_ws144, mid_rounds, ⟨⟩⟩ m Q X
    ⟨rk0, rkFin, mid, iv12, oldOut, inBs, ws128, ctr0, R,
     hge1, hle32, hmidEq, hivL, holdL, hinLt, rfl, hwsL, hm, hQ⟩
  let rks := rk0 :: (mid ++ [rkFin])
  dsimp only [Func.wp, gcmGctrCoreFn, gcmGctrCoreBody]; t_wp_unfold
  refine ⟨fun h0 => ?_, fun hne => ?_⟩
  · have hlen0 : inBs.length = 0 := by
      have h1 : (BitVec.ofNat 64 inBs.length).toNat = 0 := by rw [h0]; rfl
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinLt] using h1
    have hnilI := List.eq_nil_of_length_eq_zero hlen0
    have hnilO := List.eq_nil_of_length_eq_zero (holdL.trans hlen0)
    rw [hnilO] at hm; rw [hnilI] at hm hQ; rw [gctrWithRks_nil] at hQ; exact hQ ws128 m hwsL hm
  · have hinPos : 0 < inBs.length := by
      rcases Nat.eq_zero_or_pos inBs.length with h0 | hp
      · exact absurd (by rw [h0]; rfl) hne
      · exact hp
    obtain ⟨iv0_7, iv8_11, old12, oldOut64, m1, lj0, lj8, lj12, hiv0_7Bytes, hiv8_11Bytes,
        holdOut64L, okIn0, okIn8, okZ0, okZ1, okZ2, okZ3, okZ4, okZ5, rfl, hmInit⟩ :=
      gcmGctrCore_init_mem (m := m) hivL hwsL (F := Eq (oldOut.At out) ⋆ Eq (inBs.At inp) ⋆
        word8Array rk_buf (encodeRks rks) ⋆ R) (by framecalc using hm)
    refine ⟨iv0_7, lj0, iv8_11, lj8, bswap32 ctr0, lj12,
      okIn0, okIn8, okZ0, okZ1, okZ2, okZ3, okZ4, okZ5, ?_⟩
    rw [bswapBits32_eq_bswap32, bswap32_bswap32]
    let in64 := j0_ws144 + 16; let out64 := j0_ws144 + 80
    let nblk := (inBs.length + 15) / 16
    have hnblkPos : 0 < nblk := by omega
    refine wp_loop_break_group
      (fun () m' => ∃ ws128' : List UInt8, ws128'.length = 128 ∧
        (Eq ((gctrWithRks rks iv12 ctr0 inBs).At out) ⋆ Eq (inBs.At inp) ⋆
         word8Array rk_buf (encodeRks rks) ⋆
         Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆
         Eq (ws128'.At (j0_ws144 + 16)) ⋆ R) m')
      (fun n (op, ip, rem, cctr, ()) m' => ∃ k : Nat, k < nblk ∧ n = nblk - 1 - k ∧
        op = out + BitVec.ofNat 64 (16 * k) ∧ ip = inp + BitVec.ofNat 64 (16 * k) ∧
        rem = BitVec.ofNat 64 (inBs.length - 16 * k) ∧ cctr = ctr0 + BitVec.ofNat 32 k ∧
        ∃ (gctrPre oldOutRem : List UInt8) (curIn12 : BitVec 32) (curOut64 : List (BitVec 64)),
          gctrPre.length = 16 * k ∧ oldOutRem.length = inBs.length - 16 * k ∧
          curOut64.length = 8 ∧
          gctrPre ++ gctrWithRks rks iv12 (ctr0 + BitVec.ofNat 32 k) (inBs.drop (16 * k)) =
            gctrWithRks rks iv12 ctr0 inBs ∧
          (Eq (gctrPre.At out) ⋆ Eq (oldOutRem.At (out + BitVec.ofNat 64 (16 * k))) ⋆
           Eq ((iv12.take 8).At in64) ⋆ Eq ((iv12.drop 8).At (in64 + 8)) ⋆
           array (t := i32) (in64 + 12) [curIn12] ⋆
           Eq (AesBlock.zero.toBytes.At (in64 + 16)) ⋆
           Eq (AesBlock.zero.toBytes.At (in64 + 32)) ⋆
           Eq (AesBlock.zero.toBytes.At (in64 + 48)) ⋆ word8Array out64 curOut64 ⋆
           Eq (inBs.At inp) ⋆ word8Array rk_buf (encodeRks rks) ⋆
           Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ R) m')
      (fun _ () m' ⟨ws128', hws', hm'⟩ => by
        dsimp only [Blocks.get_here]; t_wp_unfold; exact hQ ws128' m' hws' hm')
      ?_ (fun B L _ hL => by
        t_wp_unfold
        exact hL (nblk - 1) (out, inp, BitVec.ofNat 64 inBs.length, ctr0, ()) _
          ⟨0, hnblkPos, by omega, by simp, by simp, by simp, by simp,
           [], oldOut, old12, oldOut64, rfl, by simpa using holdL, holdOut64L, by simp,
           by rw [← eq_nil_At out]; framecalc using hmInit⟩)
    rintro B L n ⟨op, ip, rem, cctr, ⟨⟩⟩ m' hB hL
      ⟨k, hk, hn, hop, hip, hrem, hcctr, gctrPre, oldOutRem, curIn12, curOut64,
       hpreL, holdRemL, hcurOutL, hgctrEq, hm'⟩
    subst hop hip hrem hcctr; dsimp only [Blocks.get_here]; t_wp_unfold
    let off := 16 * k; let remLen := inBs.length - off
    have hremPos : 0 < remLen := by dsimp [remLen, off, nblk] at *; omega
    have hremLt : remLen < 2 ^ 64 := by omega
    rw [bswapBits32_eq_bswap32]
    obtain ⟨okCtr, hmCtr⟩ := store_array (t := i32) (i := 0)
      (bswap32 (ctr0 + BitVec.ofNat 32 k)) (by decide) (by simp)
      (by framecalc using hm' : (array (t := i32) (in64 + 12) [curIn12] ⋆ _) m')
    simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at okCtr hmCtr
    refine ⟨okCtr, ?_⟩
    have hctrBytes : array (t := i32) (in64 + 12) [bswap32 (ctr0 + BitVec.ofNat 32 k)] =
        Eq ((u32ToBEBytes (ctr0 + BitVec.ofNat 32 k).toNat).At (in64 + 12)) := by
      rw [array_i32_singleton_eq_At, int_toBytes_bswap32_toInt]
    let F_tail := Eq (inBs.At inp) ⋆ Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ R
    have hmInEnc : (word8Array out64 curOut64 ⋆ word8Array rk_buf (encodeRks rks) ⋆
        word8Array in64 (blocks4Words (inc32Block iv12 (ctr0 + BitVec.ofNat 32 k))
          AesBlock.zero AesBlock.zero AesBlock.zero) ⋆
        (Eq (gctrPre.At out) ⋆ Eq (oldOutRem.At (out + BitVec.ofNat 64 off)) ⋆ F_tail))
        (storeMem m' i32 (in64 + 12) (bswap32 (ctr0 + BitVec.ofNat 32 k))) := by
      rw [← in64_blocks4_eq in64 hivL (ctr0 + BitVec.ofNat 32 k), ← hctrBytes]
      dsimp only [F_tail, off, in64, out64, rks] at *; framecalc using hmCtr
    let c0 := aesEncryptWithRks rks (inc32Block iv12 (ctr0 + BitVec.ofNat 32 k))
    let c1 := aesEncryptWithRks rks AesBlock.zero
    refine wp_call4_void _ (hEnc _ _ _ _
        ⟨rk0, rkFin, mid, inc32Block iv12 (ctr0 + BitVec.ofNat 32 k),
        AesBlock.zero, AesBlock.zero, AesBlock.zero, curOut64, _, hge1, hle32, hmidEq, hcurOutL,
        hmInEnc, fun m1 hm1 =>
          show (Eq (gctrPre.At out) ⋆ Eq (oldOutRem.At (out + BitVec.ofNat 64 off)) ⋆
            word8Array out64 (blocks4Words c0 c1 c1 c1) ⋆
            word8Array in64 (blocks4Words (inc32Block iv12 (ctr0 + BitVec.ofNat 32 k))
              AesBlock.zero AesBlock.zero AesBlock.zero) ⋆
            (word8Array rk_buf (encodeRks rks) ⋆ F_tail)) m1 by
            dsimp only [c0, c1, F_tail, off, in64, out64, rks] at *; framecalc using hm1⟩)
      fun m1 hm1 => ?_
    t_wp_unfold
    let chunk := min remLen 16
    have hchunkPos : 0 < chunk := by omega
    have hchunkLeRem : chunk ≤ remLen := Nat.min_le_left _ _
    have hchunkLt : chunk < 2 ^ 64 := by omega
    have hultChunk : (if (BitVec.ofNat 64 (inBs.length - 16 * k)).ult (16 : BitVec 64) = true
        then BitVec.ofNat 64 (inBs.length - 16 * k) else (16 : BitVec 64)) =
        BitVec.ofNat 64 chunk := by
      have h16eq : (16 : BitVec 64) = BitVec.ofNat 64 16 := rfl
      by_cases hlt : remLen < 16
      · have htru : ((BitVec.ofNat 64 (inBs.length - 16 * k)).ult (16 : BitVec 64)) = true := by
          rw [h16eq]; exact (bv64_ofNat_ult_iff hremLt (by decide)).mpr hlt
        simp only [htru, ↓reduceIte,
          show chunk = inBs.length - 16 * k by dsimp [chunk, remLen, off]; omega]
      · have hfls : ((BitVec.ofNat 64 (inBs.length - 16 * k)).ult (16 : BitVec 64)) = false := by
          rw [h16eq]
          exact Bool.eq_false_iff.mpr fun ht => hlt ((bv64_ofNat_ult_iff hremLt (by decide)).mp ht)
        simp only [hfls, Bool.false_eq_true, ↓reduceIte,
          show chunk = 16 by dsimp [chunk, remLen, off]; omega]
        rfl
    erw [hultChunk]
    let remIn := inBs.drop off
    have hremInL : remIn.length = remLen := by dsimp [remIn, remLen, off]; rw [List.length_drop]
    let xChunk := xorBytes (remIn.take 16) c0.toBytes
    have hxChunkL : xChunk.length = chunk := by
      dsimp only [xChunk]
      rw [xorBytes_length_left _ _ (by rw [AesBlock.toBytes_length]; exact List.length_take_le _ _),
        List.length_take, hremInL, Nat.min_comm]
    have hmOutSplit := eq_At_split2 (out + BitVec.ofNat 64 off) (bs := oldOutRem)
      (k := chunk) (by omega) (by omega)
    let F_in := Eq ((oldOutRem.drop chunk).At (out + BitVec.ofNat 64 off + BitVec.ofNat 64 chunk)) ⋆
      Eq (gctrPre.At out) ⋆
      (Eq (c0.toBytes.At out64) ⋆ Eq (c1.toBytes.At (out64 + 16)) ⋆
        Eq ((c1.toBytes ++ c1.toBytes).At (out64 + 32))) ⋆
      word8Array in64 (blocks4Words (inc32Block iv12 (ctr0 + BitVec.ofNat 32 k))
        AesBlock.zero AesBlock.zero AesBlock.zero) ⋆
      word8Array rk_buf (encodeRks rks) ⋆ F_tail
    have hm1Out : (Eq ((oldOutRem.take chunk).At (out + BitVec.ofNat 64 off)) ⋆ F_in) m1 := by
      rw [hmOutSplit, blocks4_word8Array_to_bytes] at hm1
      dsimp only [F_in, F_tail] at *; framecalc using hm1
    refine wp_loop_break_group
      (fun () m2 => (Eq (xChunk.At (out + BitVec.ofNat 64 off)) ⋆ F_in) m2)
      (fun ni (i, ()) m2 => ∃ j : Nat, j < chunk ∧ ni = chunk - 1 - j ∧ i = BitVec.ofNat 64 j ∧
        (Eq ((xChunk.take j ++ (oldOutRem.take chunk).drop j).At
          (out + BitVec.ofNat 64 off)) ⋆ F_in) m2)
      (fun _ () m2 hm2 => ?_) (fun B2 L2 ni ⟨i, ⟨⟩⟩ m2 hB2 hL2 ⟨j, hj, hni, hi, hm2⟩ => ?_)
      (fun B2 L2 _ hL2 => by
        t_wp_unfold
        exact hL2 (chunk - 1) (0#64, ()) m1 ⟨0, hchunkPos, by omega, rfl, by simpa using hm1Out⟩)
    · dsimp only [Blocks.get_here]; t_wp_unfold; let gctrNext := gctrPre ++ xChunk
      have hgctrNextL : gctrNext.length = off + chunk := by
        dsimp only [gctrNext]; rw [List.length_append, hpreL, hxChunkL]
      have hrem1Eq : BitVec.ofNat 64 remLen - BitVec.ofNat 64 chunk =
          BitVec.ofNat 64 (remLen - chunk) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by
          rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hremLt, Nat.mod_eq_of_lt hchunkLt]; exact hchunkLeRem),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hremLt, Nat.mod_eq_of_lt hchunkLt, Nat.mod_eq_of_lt (by omega)]
      rw [hrem1Eq]
      have hremInNe : remIn ≠ [] := fun hnil => by
        rw [hnil, List.length_nil] at hremInL; omega
      have hstepGctr := gctrWithRks_step1 rks iv12 remIn (ctr0 + BitVec.ofNat 32 k) hremInNe
      refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hgt16 : 16 < remLen := by
          rcases Nat.lt_or_ge 16 remLen with h16 | hle16
          · exact h16
          · exact False.elim (hmore (by simp [show remLen - chunk = 0 by omega]))
        have hchunk16 : chunk = 16 := Nat.min_eq_right (by omega)
        have hoffNext : 16 * (k + 1) = 16 * k + chunk := by dsimp [remLen, off] at *; omega
        have hdropEq : remIn.drop 16 = inBs.drop (16 * (k + 1)) := by
          dsimp [remIn, off]; rw [List.drop_drop, show 16 * k + 16 = 16 * (k + 1) by omega]
        have hc1 : ctr0 + BitVec.ofNat 32 k + (1 : BitVec 32) = ctr0 + BitVec.ofNat 32 (k + 1) := by
          rw [BitVec.add_assoc, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
            ← BitVec.ofNat_add]
        have hgctrNextEq : gctrNext ++
            gctrWithRks rks iv12 (ctr0 + BitVec.ofNat 32 (k + 1)) (inBs.drop (16 * (k + 1))) =
            gctrWithRks rks iv12 ctr0 inBs := by
          dsimp only [gctrNext]; rw [List.append_assoc, ← hdropEq, ← hc1]
          change gctrPre ++ (xChunk ++ gctrWithRks rks iv12 ((ctr0 + BitVec.ofNat 32 k) + 1#32)
            (remIn.drop 16)) = _
          rw [← hstepGctr]; exact hgctrEq
        have hmNext : (Eq (gctrNext.At out) ⋆
            Eq ((oldOutRem.drop chunk).At (out + BitVec.ofNat 64 (16 * (k + 1)))) ⋆
            Eq ((iv12.take 8).At in64) ⋆ Eq ((iv12.drop 8).At (in64 + 8)) ⋆
            array (t := i32) (in64 + 12) [bswap32 (ctr0 + BitVec.ofNat 32 k)] ⋆
            Eq (AesBlock.zero.toBytes.At (in64 + 16)) ⋆
            Eq (AesBlock.zero.toBytes.At (in64 + 32)) ⋆
            Eq (AesBlock.zero.toBytes.At (in64 + 48)) ⋆
            word8Array out64 (blocks4Words c0 c1 c1 c1) ⋆
            Eq (inBs.At inp) ⋆ word8Array rk_buf (encodeRks rks) ⋆
            Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ R) m2 := by
          have hm2' := hm2; dsimp only [F_in, F_tail] at hm2'
          rw [← blocks4_word8Array_to_bytes,
            ← in64_blocks4_eq in64 hivL (ctr0 + BitVec.ofNat 32 k), ← hctrBytes] at hm2'
          have hm2'' : ((Eq (gctrPre.At out) ⋆
              Eq (xChunk.At (out + BitVec.ofNat 64 off))) ⋆
              (Eq ((oldOutRem.drop chunk).At (out + BitVec.ofNat 64 off + BitVec.ofNat 64 chunk)) ⋆
               Eq ((iv12.take 8).At in64) ⋆ Eq ((iv12.drop 8).At (in64 + 8)) ⋆
               array (t := i32) (in64 + 12) [bswap32 (ctr0 + BitVec.ofNat 32 k)] ⋆
               Eq (AesBlock.zero.toBytes.At (in64 + 16)) ⋆
               Eq (AesBlock.zero.toBytes.At (in64 + 32)) ⋆
               Eq (AesBlock.zero.toBytes.At (in64 + 48)) ⋆
               word8Array out64 (blocks4Words c0 c1 c1 c1) ⋆
               Eq (inBs.At inp) ⋆ word8Array rk_buf (encodeRks rks) ⋆
               Eq ((iv12 ++ u32ToBEBytes ctr0.toNat).At j0_ws144) ⋆ R)) m2 := by
            framecalc using hm2'
          dsimp only [off] at hm2''
          rw [← hpreL, ← eq_append_At out gctrPre xChunk (by omega), hpreL, BitVec.add_assoc,
            bv64_add_ofNat_nat, show 16 * k + chunk = 16 * (k + 1) by
              dsimp [remLen, off] at *; omega] at hm2''
          framecalc using hm2''
        rw [BitVec.add_assoc, bv64_add_ofNat_nat, BitVec.add_assoc, bv64_add_ofNat_nat,
          ← hoffNext, hc1,
          show remLen - chunk = inBs.length - 16 * (k + 1) by dsimp [remLen, off]; omega]
        have hk1 : k + 1 < nblk := by dsimp [nblk] at *; omega
        exact hL (nblk - 1 - (k + 1))
          (out + BitVec.ofNat 64 (16 * (k + 1)), inp + BitVec.ofNat 64 (16 * (k + 1)),
           BitVec.ofNat 64 (inBs.length - 16 * (k + 1)), ctr0 + BitVec.ofNat 32 (k + 1), ()) m2
          (by omega) ⟨k + 1, hk1, by omega, rfl, rfl, rfl, rfl,
           gctrNext, oldOutRem.drop chunk, bswap32 (ctr0 + BitVec.ofNat 32 k),
           blocks4Words c0 c1 c1 c1, by rw [hgctrNextL, show off + chunk = 16 * (k + 1) by
             dsimp [off]; omega],
           by rw [List.length_drop, holdRemL]; omega,
           blocks4Words_length _ _ _ _, hgctrNextEq, hmNext⟩
      · have hrem0 : remLen - chunk = 0 := by
          have h0' : (BitVec.ofNat 64 (remLen - chunk)).toNat = 0 := by rw [hdone]; rfl
          simpa [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : remLen - chunk < 2 ^ 64)] using h0'
        have holdDropNil : oldOutRem.drop chunk = [] :=
          List.drop_eq_nil_of_le (by rw [holdRemL]; omega)
        rw [List.drop_eq_nil_of_le (by omega), gctrWithRks_nil, List.append_nil] at hstepGctr
        rw [hstepGctr] at hgctrEq
        obtain ⟨ws128', hwsL', hmEnd⟩ := gcmGctrCore_finish_mem hpreL (by omega) (by omega)
          (by have h2 := hm2; dsimp only [F_in] at h2; rw [holdDropNil, ← eq_nil_At _] at h2
              framecalc using h2 :
                (Eq (xChunk.At (out + BitVec.ofNat 64 off)) ⋆ Eq (gctrPre.At out) ⋆
                 Eq (c0.toBytes.At (j0_ws144 + 80)) ⋆ Eq (c1.toBytes.At (j0_ws144 + 80 + 16)) ⋆
                 Eq ((c1.toBytes ++ c1.toBytes).At (j0_ws144 + 80 + 32)) ⋆
                 word8Array (j0_ws144 + 16)
                   (blocks4Words (inc32Block iv12 (ctr0 + BitVec.ofNat 32 k))
                     AesBlock.zero AesBlock.zero AesBlock.zero) ⋆
                 (word8Array rk_buf (encodeRks rks) ⋆ F_tail)) m2)
        rw [hgctrEq] at hmEnd
        exact hB () m2 ⟨ws128', hwsL', by dsimp only [F_tail, rks] at hmEnd; framecalc using hmEnd⟩
    · subst hi; dsimp only [Blocks.get_here]; t_wp_unfold
      have htkC : (oldOutRem.take chunk).length = chunk := List.length_take_of_le (by omega)
      have hlIn := loadu8_At (i := off + j) (by omega) (by omega)
        (show (Eq (inBs.At inp) ⋆ _) m2 by dsimp only [F_in, F_tail] at hm2; framecalc using hm2)
      have hlKey := loadu8_At (i := j) (by rw [AesBlock.toBytes_length]; omega)
        (by rw [AesBlock.toBytes_length]; decide)
        (show (Eq (c0.toBytes.At out64) ⋆ _) m2 by dsimp only [F_in] at hm2; framecalc using hm2)
      have hcurL : (xChunk.take j ++ (oldOutRem.take chunk).drop j).length = chunk := by
        rw [List.length_append, List.length_take_of_le (by omega), List.length_drop, htkC]; omega
      obtain ⟨okSt, hm2'⟩ := storeu8_At (i := j)
        (BitVec.ofNat 8 (inBs[off + j]'(by omega)).toNat ^^^
          BitVec.ofNat 8 (c0.toBytes[j]'(by rw [AesBlock.toBytes_length]; omega)).toNat)
        (by omega) (by omega) hm2
      have hipAdd : inp + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
          inp + BitVec.ofNat 64 (off + j) := by rw [BitVec.add_assoc, bv64_add_ofNat_nat]
      refine ⟨BitVec.ofNat 8 (inBs[off + j]'(by omega)).toNat, by rwa [hipAdd],
        BitVec.ofNat 8 (c0.toBytes[j]'(by rw [AesBlock.toBytes_length]; omega)).toNat,
        hlKey, okSt, ?_⟩
      have hxElem : UInt8.ofNat ((BitVec.ofNat 8 (inBs[off + j]'(by omega)).toNat ^^^
            BitVec.ofNat 8 (c0.toBytes[j]'(by rw [AesBlock.toBytes_length]; omega)).toNat).toNat) =
          xChunk[j]'(by omega) := by
        rw [uint8_bv8_xor, show inBs[off + j]'(by omega) = (remIn.take 16)[j]'(by
            rw [List.length_take, hremInL]; omega) by rw [List.getElem_take, List.getElem_drop]]
        exact (xorBytes_getElem (remIn.take 16) c0.toBytes j
          (by rw [List.length_take, hremInL]; omega) (by rw [AesBlock.toBytes_length]; omega)).symm
      rw [hxElem, take_append_drop_set xChunk (oldOutRem.take chunk) j (by omega)
        (by rw [hxChunkL, htkC])] at hm2'
      obtain ⟨hi1, hlt1, heq1⟩ := bv64_cultl_step1 hchunkLt hj
      refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hj1 : j + 1 < chunk := hlt1 hmore
        exact hi1 ▸ hL2 (chunk - 1 - (j + 1)) (BitVec.ofNat 64 (j + 1), ()) _ (by omega)
          ⟨j + 1, hj1, by omega, rfl, hm2'⟩
      · rw [heq1 hdone, List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega),
          List.append_nil] at hm2'; exact hB2 () _ hm2'

end LeanQbe.T.Examples.Crypto.AesGcm

end
