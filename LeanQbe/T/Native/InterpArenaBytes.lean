module

public import LeanQbe.T.TyLemmas
public import Kraken.ToBytes
import LeanQbe.T.OpsLemmas

/-!
# Fast Little-Endian Byte-Array Read/Write Kernels (`LeanQbe.T.Native.InterpArenaBytes`)

Unboxed `UInt64`-shifted `1`/`2`/`4`/`8`-byte little-endian `ByteArray` read/write primitives plus
loop fallbacks for arbitrary byte widths (`f128`, `.pair`, arbitrary `.bits n`), together with their
exact `Nat.ofBytes` / `Nat.toBytes` refinement proofs (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open LeanQbe.T

/-! ## 1. Unboxed LE Read / Write Primitives -/

@[expose] public def readU16LE (ba : ByteArray) (off : Nat) : UInt64 :=
  ((ba.get! (off + 1)).toUInt64 <<< 8) ||| (ba.get! off).toUInt64

@[expose] public def readU32LE (ba : ByteArray) (off : Nat) : UInt64 :=
  let r2 := ((ba.get! (off + 3)).toUInt64 <<< 8) ||| (ba.get! (off + 2)).toUInt64
  let r1 := (r2 <<< 8) ||| (ba.get! (off + 1)).toUInt64
  (r1 <<< 8) ||| (ba.get! off).toUInt64

@[expose] public def readU64LE (ba : ByteArray) (off : Nat) : UInt64 :=
  let r6 := ((ba.get! (off + 7)).toUInt64 <<< 8) ||| (ba.get! (off + 6)).toUInt64
  let r5 := (r6 <<< 8) ||| (ba.get! (off + 5)).toUInt64
  let r4 := (r5 <<< 8) ||| (ba.get! (off + 4)).toUInt64
  let r3 := (r4 <<< 8) ||| (ba.get! (off + 3)).toUInt64
  let r2 := (r3 <<< 8) ||| (ba.get! (off + 2)).toUInt64
  let r1 := (r2 <<< 8) ||| (ba.get! (off + 1)).toUInt64
  (r1 <<< 8) ||| (ba.get! off).toUInt64

@[expose] public def readNatLELoop (ba : ByteArray) (off : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => readNatLELoop ba off k ((acc * 256) + (ba.get! (off + k)).toNat)

@[expose] public def writeU16LE (ba : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  (ba.set! off v.toUInt8).set! (off + 1) (v >>> 8).toUInt8

@[expose] public def writeU32LE (ba : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  (((ba.set! off v.toUInt8).set!
    (off + 1) (v >>> 8).toUInt8).set!
    (off + 2) (v >>> 16).toUInt8).set!
    (off + 3) (v >>> 24).toUInt8

@[expose] public def writeU64LE (ba : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  (((((((ba.set! off v.toUInt8).set!
    (off + 1) (v >>> 8).toUInt8).set!
    (off + 2) (v >>> 16).toUInt8).set!
    (off + 3) (v >>> 24).toUInt8).set!
    (off + 4) (v >>> 32).toUInt8).set!
    (off + 5) (v >>> 40).toUInt8).set!
    (off + 6) (v >>> 48).toUInt8).set!
    (off + 7) (v >>> 56).toUInt8

@[expose] public def writeNatLELoop (ba : ByteArray) (off : Nat) : Nat → Nat → ByteArray
  | 0, _ => ba
  | k + 1, v => writeNatLELoop (ba.set! off (UInt8.ofNat (v &&& 255))) (off + 1) k (v >>> 8)

@[expose] public def readBytesNatIn (ba : ByteArray) (off len : Nat) : Nat :=
  if len == 0 then 0
  else if len == 1 then (ba.get! off).toNat
  else if len == 2 then (readU16LE ba off).toNat
  else if len == 4 then (readU32LE ba off).toNat
  else if len == 8 then (readU64LE ba off).toNat
  else readNatLELoop ba off len 0

@[expose] public def writeBytesNatIn (ba : ByteArray) (off len v : Nat) : ByteArray :=
  if len == 0 then ba
  else if len == 1 then ba.set! off (UInt8.ofNat (v &&& 255))
  else if len == 2 then writeU16LE ba off (UInt64.ofNat v)
  else if len == 4 then writeU32LE ba off (UInt64.ofNat v)
  else if len == 8 then writeU64LE ba off (UInt64.ofNat v)
  else writeNatLELoop ba off len v

/-! ## 2. Slice Helpers & Bitwise Equivalences (`<= std3`) -/

@[expose] public def baSlice (ba : ByteArray) (off : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => ba.get! off :: baSlice ba (off + 1) k

public theorem baSlice_length (ba : ByteArray) (off n : Nat) : (baSlice ba off n).length = n := by
  induction n generalizing off <;> simp [baSlice, *]

public theorem ba_get!_eq (ba : ByteArray) (i : Nat) (h : i < ba.size) :
    ba.get! i = ba[i] := by
  change ba.data[i]! = ba.data[i]
  exact getElem!_pos ba.data i h

public theorem ba_size_set! (ba : ByteArray) (i : Nat) (b : UInt8) :
    (ba.set! i b).size = ba.size :=
  Array.size_setIfInBounds

public theorem baSlice_getElem (ba : ByteArray) (off n i : Nat) (hi : i < n) :
    (baSlice ba off n)[i]'(by rw [baSlice_length]; exact hi) = ba.get! (off + i) := by
  induction n generalizing off i with
  | zero => cases hi
  | succ k ih =>
    cases i with
    | zero => simp [baSlice]
    | succ i' =>
      simp only [baSlice, List.getElem_cons_succ]
      rw [ih (off + 1) i' (by omega)]
      congr 1; omega

public theorem baSlice_eq_drop_take (ba : ByteArray) (off n : Nat) (h : off + n ≤ ba.size) :
    baSlice ba off n = (ba.data.toList.drop off).take n := by
  apply List.ext_getElem
  · rw [baSlice_length, List.length_take, List.length_drop, Array.length_toList]
    change _ = min n (ba.size - off); omega
  · intro i hi1 hi2
    rw [baSlice_length] at hi1
    rw [baSlice_getElem ba off n i hi1, List.getElem_take, List.getElem_drop,
      Array.getElem_toList, ba_get!_eq ba (off + i) (by omega)]
    rfl

public theorem ite_true_of {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split <;> first | rfl | contradiction

public theorem ite_false_of {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split <;> first | contradiction | rfl

public theorem dite_true_of {α : Type} {c : Prop} [Decidable c]
    {f : c → α} {g : ¬c → α} (h : c) : (if h' : c then f h' else g h') = f h := by
  split <;> first | rfl | contradiction

public theorem dite_false_of {α : Type} {c : Prop} [Decidable c]
    {f : c → α} {g : ¬c → α} (h : ¬c) : (if h' : c then f h' else g h') = g h := by
  split <;> first | contradiction | rfl

public theorem list_getElem_eq_of_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂)
    (i : Nat) (h1 : i < l₁.length) (h2 : i < l₂.length) : l₁[i]'h1 = l₂[i]'h2 := by
  subst h; rfl

public theorem u8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u64_horner8 (acc : UInt64) (b : UInt8) (hacc : acc.toNat < 2 ^ 56) :
    ((acc <<< 8) ||| b.toUInt64).toNat = acc.toNat * 256 + b.toNat := by
  have hb : b.toNat < 256 := b.toNat_lt
  have hsh : (acc <<< 8).toNat = acc.toNat * 256 := by
    rw [UInt64.toNat_shiftLeft]
    have h8 : ((8 : UInt64).toNat % 64) = 8 := rfl
    rw [h8, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_or, hsh, UInt8.toNat_toUInt64]
  have hlor : acc.toNat * 256 ||| b.toNat = acc.toNat * 256 + b.toNat := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or]
    have hmul : acc.toNat * 256 = acc.toNat <<< 8 := by rw [Nat.shiftLeft_eq]
    have hdef : ∀ x j : Nat, x.testBit j = ((1 &&& (x >>> j)) != 0) := fun _ _ => rfl
    have hand_mod : ∀ x : Nat, 1 &&& x = x % 2 := fun x => by
      rw [Nat.and_comm, show (1 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [hmul, Nat.testBit_shiftLeft]
    by_cases hk : k < 8
    · have hhk : ¬ (k ≥ 8) := by omega
      have h8k : 8 - k = (8 - k - 1) + 1 := by omega
      have ha : acc.toNat <<< 8 = (acc.toNat * 2 ^ (8 - k)) * 2 ^ k := by
        rw [← hmul, show (256 : Nat) = 2 ^ ((8 - k) + k) by rw [show (8 - k) + k = 8 by omega],
          Nat.pow_add, Nat.mul_assoc]
      rw [hdef (acc.toNat <<< 8 + b.toNat) k, hdef b.toNat k, ha,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.add_comm _ b.toNat,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
        h8k, Nat.pow_succ, ← Nat.mul_assoc, hand_mod, hand_mod]
      have hmod2 : (b.toNat / 2 ^ k + acc.toNat * 2 ^ (8 - k - 1) * 2) % 2 =
          (b.toNat / 2 ^ k) % 2 := by omega
      rw [hmod2, decide_eq_false hhk]
      simp
    · have hhk : k ≥ 8 := by omega
      have hb0 : b.toNat / 2 ^ k = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hb
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      have hpow : 2 ^ k = 2 ^ 8 * 2 ^ (k - 8) := by
        rw [← Nat.pow_add, show 8 + (k - 8) = k by omega]
      have hdiv : (acc.toNat <<< 8 + b.toNat) / 2 ^ k = acc.toNat / 2 ^ (k - 8) := by
        rw [← hmul, hpow, ← Nat.div_div_eq_div_mul, show 256 = 2 ^ 8 by decide,
          Nat.mul_comm acc.toNat (2 ^ 8),
          Nat.mul_add_div (by decide : 0 < 2 ^ 8) acc.toNat b.toNat,
          Nat.div_eq_of_lt hb, Nat.add_zero]
      rw [hdef (acc.toNat <<< 8 + b.toNat) k, hdef b.toNat k, hdef acc.toNat (k - 8),
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        hb0, hdiv, decide_eq_true hhk]
      simp
  rw [hlor]

private theorem nat_ofBytes_append (xs ys : List UInt8) :
    Nat.ofBytes (xs ++ ys) = Nat.ofBytes xs + 256 ^ xs.length * Nat.ofBytes ys := by
  induction xs with
  | nil => simp [Nat.ofBytes]
  | cons x xs ih =>
    simp only [List.cons_append, Nat.ofBytes_cons, ih, List.length_cons, Nat.pow_succ]
    calc (Nat.ofBytes xs + 256 ^ xs.length * Nat.ofBytes ys) * 256 + x.toNat
        = Nat.ofBytes xs * 256 + x.toNat + 256 ^ xs.length * Nat.ofBytes ys * 256 := by omega
      _ = Nat.ofBytes xs * 256 + x.toNat + 256 ^ xs.length * 256 * Nat.ofBytes ys := by
          congr 1; exact Nat.mul_right_comm _ _ _

private theorem baSlice_succ_last (ba : ByteArray) (off k : Nat) :
    baSlice ba off (k + 1) = baSlice ba off k ++ [ba.get! (off + k)] := by
  induction k generalizing off with
  | zero => simp [baSlice]
  | succ k ih =>
    change ba.get! off :: baSlice ba (off + 1) (k + 1) = _
    rw [ih (off + 1)]
    simp [baSlice, show off + 1 + k = off + (k + 1) by omega]

private theorem readNatLELoop_eq (ba : ByteArray) (off len acc : Nat) :
    readNatLELoop ba off len acc = acc * 256 ^ len + Nat.ofBytes (baSlice ba off len) := by
  induction len generalizing acc with
  | zero => simp [readNatLELoop, baSlice, Nat.ofBytes]
  | succ k ih =>
    rw [readNatLELoop, ih, baSlice_succ_last, nat_ofBytes_append, baSlice_length]
    simp only [Nat.ofBytes, List.foldr_cons, List.foldr_nil, Nat.zero_mul, Nat.zero_add,
      Nat.pow_succ]
    have hmul : (acc * 256 + (ba.get! (off + k)).toNat) * 256 ^ k =
        acc * (256 ^ k * 256) + 256 ^ k * (ba.get! (off + k)).toNat := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256 (256 ^ k), Nat.mul_comm _ (256 ^ k)]
    omega

private theorem readStep_eq (ba : ByteArray) (pos k : Nat) (acc : UInt64) (hk : k ≤ 7)
    (hacc_lt : acc.toNat < 256 ^ k)
    (hacc_eq : acc.toNat = Nat.ofBytes (baSlice ba (pos + 1) k)) :
    ((acc <<< 8) ||| (ba.get! pos).toUInt64).toNat = Nat.ofBytes (baSlice ba pos (k + 1)) ∧
    ((acc <<< 8) ||| (ba.get! pos).toUInt64).toNat < 256 ^ (k + 1) := by
  have hbound : acc.toNat < 2 ^ 56 := by
    have hpow : 256 ^ k ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) hk
    have h2 : 256 ^ 7 = 2 ^ 56 := by decide
    omega
  have h8 := u64_horner8 acc (ba.get! pos) hbound
  change _ = Nat.ofBytes (ba.get! pos :: baSlice ba (pos + 1) k) ∧ _
  rw [Nat.ofBytes_cons, ← hacc_eq]
  refine ⟨h8, ?_⟩
  rw [h8, Nat.pow_succ]
  have := (ba.get! pos).toNat_lt
  omega

public theorem readBytesNatIn_eq (ba : ByteArray) (off len : Nat) :
    readBytesNatIn ba off len = Nat.ofBytes (baSlice ba off len) := by
  unfold readBytesNatIn
  split
  · rename_i h0; rw [beq_iff_eq.mp h0]; simp [baSlice, Nat.ofBytes]
  split
  · rename_i h1; rw [beq_iff_eq.mp h1]; simp [baSlice, Nat.ofBytes]
  split
  · rename_i h2; rw [beq_iff_eq.mp h2]; dsimp only [readU16LE, baSlice]
    have h1 : (ba.get! (off + 1)).toUInt64.toNat < 2 ^ 56 := by
      rw [UInt8.toNat_toUInt64]; have := (ba.get! (off + 1)).toNat_lt; omega
    simp only [Nat.ofBytes, List.foldr_cons, List.foldr_nil, Nat.zero_mul, Nat.zero_add]
    rw [u64_horner8 _ _ h1, UInt8.toNat_toUInt64]
  split
  · rename_i h4; rw [beq_iff_eq.mp h4]; dsimp only [readU32LE]
    have s1 := readStep_eq ba (off + 2) 1 (ba.get! (off + 3)).toUInt64 (by decide)
      (by rw [UInt8.toNat_toUInt64]; exact (ba.get! (off + 3)).toNat_lt)
      (by simp [baSlice, Nat.ofBytes, UInt8.toNat_toUInt64])
    have s2 := readStep_eq ba (off + 1) 2 _ (by decide) s1.2 s1.1
    have s3 := readStep_eq ba off 3 _ (by decide) s2.2 s2.1
    exact s3.1
  split
  · rename_i h8; rw [beq_iff_eq.mp h8]; dsimp only [readU64LE]
    have s1 := readStep_eq ba (off + 6) 1 (ba.get! (off + 7)).toUInt64 (by decide)
      (by rw [UInt8.toNat_toUInt64]; exact (ba.get! (off + 7)).toNat_lt)
      (by simp [baSlice, Nat.ofBytes, UInt8.toNat_toUInt64])
    have s2 := readStep_eq ba (off + 5) 2 _ (by decide) s1.2 s1.1
    have s3 := readStep_eq ba (off + 4) 3 _ (by decide) s2.2 s2.1
    have s4 := readStep_eq ba (off + 3) 4 _ (by decide) s3.2 s3.1
    have s5 := readStep_eq ba (off + 2) 5 _ (by decide) s4.2 s4.1
    have s6 := readStep_eq ba (off + 1) 6 _ (by decide) s5.2 s5.1
    have s7 := readStep_eq ba off 7 _ (by decide) s6.2 s6.1
    exact s7.1
  · simpa using readNatLELoop_eq ba off len 0

public theorem int_ofBytes_eq_nat_ofBytes (bs : List UInt8) :
    Int.ofBytes bs = (Nat.ofBytes bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [Int.ofBytes_cons, Nat.ofBytes_cons, ih]
    omega

private theorem writeNatLELoop_size (ba : ByteArray) (off len v : Nat) :
    (writeNatLELoop ba off len v).size = ba.size := by
  induction len generalizing ba off v with
  | zero => rfl
  | succ k ih => rw [writeNatLELoop, ih, ba_size_set!]

public theorem writeBytesNatIn_size (ba : ByteArray) (off len v : Nat) :
    (writeBytesNatIn ba off len v).size = ba.size := by
  unfold writeBytesNatIn
  split
  · rfl
  split
  · exact ba_size_set! ..
  split
  · dsimp only [writeU16LE]; simp only [ba_size_set!]
  split
  · dsimp only [writeU32LE]; simp only [ba_size_set!]
  split
  · dsimp only [writeU64LE]; simp only [ba_size_set!]
  · exact writeNatLELoop_size ..

private theorem uint8_ofNat_and_255 (v : Nat) :
    UInt8.ofNat (v &&& 255) = (v % 2 ^ 8).toUInt8 := by
  rw [Nat.and_two_pow_sub_one_eq_mod v 8]

private theorem u64_shr0 (x : UInt64) : x >>> UInt64.ofNat 0 = x := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (x >>> (0 : UInt64)).toNat = x.toNat
  rw [UInt64.toNat_shiftRight]
  have h0 : ((0 : UInt64).toNat % 64) = 0 := rfl
  rw [h0, Nat.shiftRight_zero]

private theorem u64_shr_toUInt8 (v s : Nat) (hs : s + 8 ≤ 64) :
    (UInt64.ofNat v >>> UInt64.ofNat s).toUInt8 = ((v / 2 ^ s) % 256).toUInt8 := by
  apply u8_eq_of_toNat_eq
  have hs64 : s < 64 := by omega
  have hs264 : s < 2 ^ 64 := by omega
  have hmod64 : s % 2 ^ 64 = s := Nat.mod_eq_of_lt hs264
  have h1 : (UInt64.ofNat v >>> UInt64.ofNat s).toNat = (v % 2 ^ 64) / 2 ^ s := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat', UInt64.toNat_ofNat', hmod64,
      Nat.mod_eq_of_lt hs64, Nat.shiftRight_eq_div_pow]
  have hpow64 : 2 ^ 64 = (2 ^ s * 256) * 2 ^ (64 - (s + 8)) := by
    rw [← show (2 ^ 8 : Nat) = 256 by decide, ← Nat.pow_add, ← Nat.pow_add,
      show s + 8 + (64 - (s + 8)) = 64 by omega]
  have hmod2 : (v % 2 ^ 64) % (2 ^ s * 256) = v % (2 ^ s * 256) :=
    Nat.mod_mod_of_dvd v ⟨2 ^ (64 - (s + 8)), hpow64⟩
  have hm : ((v % 2 ^ 64) / 2 ^ s) % 256 = (v / 2 ^ s) % 256 := by
    rw [← Nat.mod_mul_right_div_self (v % 2 ^ 64) (2 ^ s) 256, hmod2,
      Nat.mod_mul_right_div_self]
  change (UInt64.ofNat v >>> UInt64.ofNat s).toNat % 256 = ((v / 2 ^ s) % 256) % 256
  rw [h1, hm, Nat.mod_mod]

private theorem byteArray_set_get! (ba : ByteArray) (i j : Nat) (b : UInt8)
    (hi : i < ba.size) (hj : j < ba.size) :
    (ba.set! i b).get! j = if i = j then b else ba.get! j := by
  have hsz := ba_size_set! ba i b
  rw [ba_get!_eq (ba.set! i b) j (by omega), ba_get!_eq ba j hj]
  exact ByteArray.getElem_set! ba i j b hi hj

private theorem nat_toBytes_getElem (len v j : Nat) (hj : j < len) :
    (Nat.toBytes len v)[j]'(by rw [Nat.toBytes_length]; exact hj) =
      ((v / 256 ^ j) % 256).toUInt8 := by
  induction j generalizing len v with
  | zero => cases len with
    | zero => cases hj
    | succ k => simp [Nat.toBytes, Nat.take]
  | succ j ih => cases len with
    | zero => cases hj
    | succ k =>
      simp only [Nat.toBytes, List.getElem_cons_succ]
      rw [ih k (v / 256) (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]

private theorem nat_toBytes_getElem! (len v j : Nat) (hj : j < len) :
    (Nat.toBytes len v)[j]! = ((v / 256 ^ j) % 256).toUInt8 := by
  rw [getElem!_pos _ _ (by rw [Nat.toBytes_length]; exact hj)]
  exact nat_toBytes_getElem len v j hj

private theorem writeNatLELoop_get! (ba : ByteArray) (off len v j : Nat)
    (hfit : off + len ≤ ba.size) (hj : j < ba.size) :
    (writeNatLELoop ba off len v).get! j =
      if off ≤ j ∧ j < off + len then (Nat.toBytes len v)[j - off]!
      else ba.get! j := by
  induction len generalizing ba off v with
  | zero =>
    rw [writeNatLELoop]
    have hneg : ¬ (off ≤ j ∧ j < off + 0) := by omega
    rw [ite_false_of hneg]
  | succ k ih =>
    rw [writeNatLELoop, uint8_ofNat_and_255,
      show v >>> 8 = v / 256 by rw [Nat.shiftRight_eq_div_pow]]
    have hset_sz := ba_size_set! ba off (v % 2 ^ 8).toUInt8
    rw [ih _ (off + 1) (v / 256) (by omega) (by omega)]
    by_cases hmid : off + 1 ≤ j ∧ j < off + 1 + k
    · have h1 : off ≤ j ∧ j < off + (k + 1) := by omega
      rw [ite_true_of hmid, ite_true_of h1]
      rw [nat_toBytes_getElem! k (v / 256) (j - (off + 1)) (by omega),
        nat_toBytes_getElem! (k + 1) v (j - off) (by omega),
        Nat.div_div_eq_div_mul, show j - off = (j - (off + 1)) + 1 by omega,
        Nat.pow_succ, Nat.mul_comm 256]
    · rw [ite_false_of hmid]
      by_cases hj_off : j = off
      · subst hj_off
        have h1 : j ≤ j ∧ j < j + (k + 1) := by omega
        rw [ite_true_of h1, Nat.sub_self,
          byteArray_set_get! ba j j _ (by omega) hj, ite_true_of rfl,
          nat_toBytes_getElem! (k + 1) v 0 (Nat.zero_lt_succ k)]
        simp [Nat.pow_zero]
      · have hnot : ¬ (off ≤ j ∧ j < off + (k + 1)) := by omega
        rw [ite_false_of hnot, byteArray_set_get! ba off j _ (by omega) hj,
          ite_false_of (Ne.symm hj_off)]

private theorem writeByte_at (ba ba0 : ByteArray) (off len k k1 v : Nat)
    (hk1 : k1 = k + 1) (hk : k < len) (hk8 : 8 * k + 8 ≤ 64)
    (hfit : off + len ≤ ba0.size) (hsz : ba.size = ba0.size)
    (hprev : ∀ j, j < ba0.size →
      ba.get! j = if off ≤ j ∧ j < off + k then (Nat.toBytes len v)[j - off]! else ba0.get! j) :
    ∀ j, j < ba0.size →
      (ba.set! (off + k) ((UInt64.ofNat v >>> UInt64.ofNat (8 * k)).toUInt8)).get! j =
        if off ≤ j ∧ j < off + k1 then (Nat.toBytes len v)[j - off]! else ba0.get! j := by
  intro j hj
  rw [byteArray_set_get! ba (off + k) j _ (by omega) (by omega)]
  by_cases hjk : off + k = j
  · subst hjk
    have hin : off ≤ off + k ∧ off + k < off + k1 := by omega
    rw [ite_true_of rfl, ite_true_of hin]
    rw [nat_toBytes_getElem! len v (off + k - off) (by omega), u64_shr_toUInt8 v _ hk8]
    have h256 : 2 ^ (8 * k) = 256 ^ k := by rw [Nat.pow_mul]
    simp [Nat.add_sub_cancel_left, h256]
  · rw [ite_false_of hjk, hprev j hj]
    by_cases hin : off ≤ j ∧ j < off + k
    · have hin1 : off ≤ j ∧ j < off + k1 := by omega
      rw [ite_true_of hin, ite_true_of hin1]
    · have hnot : ¬ (off ≤ j ∧ j < off + k1) := by omega
      rw [ite_false_of hin, ite_false_of hnot]

private theorem writeByte_at0 (ba : ByteArray) (off len v : Nat)
    (hk : 0 < len) (hfit : off + len ≤ ba.size) :
    ∀ j, j < ba.size →
      (ba.set! off (UInt64.ofNat v).toUInt8).get! j =
        if off ≤ j ∧ j < off + 1 then (Nat.toBytes len v)[j - off]! else ba.get! j := by
  intro j hj
  have hb0 : ∀ m, m < ba.size →
      ba.get! m = if off ≤ m ∧ m < off + 0 then (Nat.toBytes len v)[m - off]! else ba.get! m :=
    fun m _ => by
      have hneg : ¬ (off ≤ m ∧ m < off + 0) := by omega
      rw [ite_false_of hneg]
  have h := writeByte_at ba ba off len 0 1 v rfl hk (by decide) hfit rfl hb0 j hj
  rwa [Nat.add_zero, show 8 * 0 = 0 from rfl, u64_shr0] at h

private theorem writeBytesNatIn_get! (ba : ByteArray) (off len v j : Nat)
    (hfit : off + len ≤ ba.size) (hj : j < ba.size) :
    (writeBytesNatIn ba off len v).get! j =
      if off ≤ j ∧ j < off + len then (Nat.toBytes len v)[j - off]! else ba.get! j := by
  unfold writeBytesNatIn
  split
  · rename_i hz; rw [beq_iff_eq.mp hz]
    have hneg : ¬ (off ≤ j ∧ j < off + 0) := by omega
    rw [ite_false_of hneg]
  split
  · rename_i h1; have hl : len = 1 := beq_iff_eq.mp h1; subst hl
    rw [uint8_ofNat_and_255, byteArray_set_get! ba off j _ (by omega) hj]
    by_cases hj0 : off = j
    · subst hj0
      have hin : off ≤ off ∧ off < off + 1 := by omega
      rw [ite_true_of rfl, ite_true_of hin, Nat.sub_self,
        nat_toBytes_getElem! 1 v 0 (by decide)]
      simp [Nat.pow_zero]
    · have hout : ¬ (off ≤ j ∧ j < off + 1) := by omega
      rw [ite_false_of hj0, ite_false_of hout]
  split
  · rename_i h2; have hl : len = 2 := beq_iff_eq.mp h2; subst hl
    have s1 := writeByte_at0 ba off 2 v (by decide) hfit
    have s2 := writeByte_at _ ba off 2 1 2 v rfl (by decide) (by decide) hfit
      (by simp) s1
    exact s2 j hj
  split
  · rename_i h4; have hl : len = 4 := beq_iff_eq.mp h4; subst hl
    have s1 := writeByte_at0 ba off 4 v (by decide) hfit
    have s2 := writeByte_at _ ba off 4 1 2 v rfl (by decide) (by decide) hfit
      (by simp) s1
    have s3 := writeByte_at _ ba off 4 2 3 v rfl (by decide) (by decide) hfit
      (by simp) s2
    have s4 := writeByte_at _ ba off 4 3 4 v rfl (by decide) (by decide) hfit
      (by simp) s3
    exact s4 j hj
  split
  · rename_i h8; have hl : len = 8 := beq_iff_eq.mp h8; subst hl
    have s1 := writeByte_at0 ba off 8 v (by decide) hfit
    have s2 := writeByte_at _ ba off 8 1 2 v rfl (by decide) (by decide) hfit
      (by simp) s1
    have s3 := writeByte_at _ ba off 8 2 3 v rfl (by decide) (by decide) hfit
      (by simp) s2
    have s4 := writeByte_at _ ba off 8 3 4 v rfl (by decide) (by decide) hfit
      (by simp) s3
    have s5 := writeByte_at _ ba off 8 4 5 v rfl (by decide) (by decide) hfit
      (by simp) s4
    have s6 := writeByte_at _ ba off 8 5 6 v rfl (by decide) (by decide) hfit
      (by simp) s5
    have s7 := writeByte_at _ ba off 8 6 7 v rfl (by decide) (by decide) hfit
      (by simp) s6
    have s8 := writeByte_at _ ba off 8 7 8 v rfl (by decide) (by decide) hfit
      (by simp) s7
    exact s8 j hj
  · exact writeNatLELoop_get! ba off len v j hfit hj

private theorem int_toBytes_natCast (n k : Nat) :
    Int.toBytes n (k : Int) = Nat.toBytes n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [Int.toBytes, Nat.toBytes, Int.take, Nat.take]
    have hmod : ((k : Int) % (2 : Int) ^ 8).toNat = k % 2 ^ 8 := by
      rw [show (2 : Int) ^ 8 = ((2 ^ 8 : Nat) : Int) by decide, ← Int.natCast_emod]; rfl
    have hdiv : (k : Int) / 256 = ((k / 256 : Nat) : Int) := rfl
    rw [hmod, hdiv, ih (k / 256)]

public theorem int_toBytes_store_eq (t : Ty) (v : Val t) :
    Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt =
      Nat.toBytes t.bytes (toBits t v).toNat := by
  let x := (toBits t v).setWidth (8 * t.bytes)
  have hlt : (x.toNat : Int) < (2 : Int) ^ (8 * t.bytes) := by exact_mod_cast x.isLt
  have hnn : (0 : Int) ≤ x.toNat := Int.natCast_nonneg _
  have heq : x.toInt % (2 : Int) ^ (8 * t.bytes) = (x.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · exact Int.emod_eq_of_lt hnn hlt
    · have hsub : (x.toNat : Int) - ((2 ^ (8 * t.bytes) : Nat) : Int) =
          (x.toNat : Int) + (2 : Int) ^ (8 * t.bytes) * (-1) := by
        push_cast; omega
      rw [hsub, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt hnn hlt
  rw [← Int.toBytes_emod, show Int.take x.toInt (8 * t.bytes) =
    x.toInt % (2 : Int) ^ (8 * t.bytes) by rfl, heq, int_toBytes_natCast]
  have hxnat : x.toNat = (toBits t v).toNat := by
    change ((toBits t v).setWidth (8 * t.bytes)).toNat = (toBits t v).toNat
    rw [BitVec.toNat_setWidth]
    have hpow : 2 ^ t.size ≤ 2 ^ (8 * t.bytes) :=
      Nat.pow_le_pow_right (by decide) (Ty.size_le_eight_bytes t)
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (toBits t v).isLt hpow)
  rw [hxnat]

public theorem writeBytesNatIn_data_toList (ba : ByteArray) (off len v : Nat)
    (hfit : off + len ≤ ba.size) :
    (writeBytesNatIn ba off len v).data.toList =
      ba.data.toList.take off ++ Nat.toBytes len v ++ ba.data.toList.drop (off + len) := by
  have hsz := writeBytesNatIn_size ba off len v
  have hbalen : ba.data.toList.length = ba.size := Array.length_toList
  apply List.ext_getElem
  · simp [hsz, List.length_append, List.length_take, List.length_drop, Nat.toBytes_length, hbalen]
    omega
  · intro j hj1 hj2
    rw [Array.length_toList] at hj1
    have hj : j < ba.size := by rw [← hsz]; exact hj1
    have hget : (writeBytesNatIn ba off len v).data.toList[j] =
        (writeBytesNatIn ba off len v).get! j := by
      rw [Array.getElem_toList hj1]
      exact (ba_get!_eq (writeBytesNatIn ba off len v) j (hsz.symm ▸ hj)).symm
    rw [hget, writeBytesNatIn_get! ba off len v j hfit hj]
    have htake_len : (ba.data.toList.take off).length = off := by
      rw [List.length_take, hbalen]; omega
    by_cases h1 : j < off
    · rw [ite_false_of (by omega), ba_get!_eq ba j hj,
        List.getElem_append_left (by rw [List.length_append, htake_len, Nat.toBytes_length]; omega),
        List.getElem_append_left (by rw [htake_len]; exact h1), List.getElem_take]
      change ba.data[j] = ba.data.toList[j]
      rw [Array.getElem_toList]
    · by_cases h2 : j < off + len
      · have hlen_l : j < (ba.data.toList.take off ++ Nat.toBytes len v).length := by
          rw [List.length_append, Nat.toBytes_length, htake_len]; omega
        rw [ite_true_of (by omega), List.getElem_append_left hlen_l,
          List.getElem_append_right (by omega),
          getElem!_pos _ _ (by rw [Nat.toBytes_length]; omega)]
        congr 1; simp [htake_len]
      · have hlen_r : (ba.data.toList.take off ++ Nat.toBytes len v).length ≤ j := by
          rw [List.length_append, Nat.toBytes_length, htake_len]; omega
        rw [ite_false_of (by omega), ba_get!_eq ba j hj, List.getElem_append_right hlen_r,
          List.getElem_drop, show ba[j] = ba.data[j] from rfl,
          ← Array.getElem_toList (xs := ba.data) (i := j) hj]
        congr 1; simp [htake_len, Nat.toBytes_length]; omega

end LeanQbe.T.Native
