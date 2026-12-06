module

public import LeanQbe.T.Logic.FrameCalc.Std.Addr
public meta import LeanQbe.T.Logic.FrameCalc.Std.Addr
public import LeanQbe.T.Logic.FrameCalc.Std.List
public meta import LeanQbe.T.Logic.FrameCalc.Std.List
public import LeanQbe.T.Logic.FrameCalc.Std.RecordSupport
public import Kraken.SeparationMem
public import LeanQbe.T.Logic.Mem
public meta import Lean.Meta.Sym.Simp
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# `framecalc` standard module: `Bytes`

* `norm` alias `Eq (bs.At a)` ↦ `bytes a bs`, so addresses are atom arguments the E-graph sees;
  repack restores the user's spelling.
* `frameproc` `bytesSlice` on `bytes`: carves the slice a target asks for, reading the length
  from the target or from a coupled pending goal `?bs.length = n`.
* Every slice lemma carries `bs.length ≤ 2 ^ 64` (`List.At` wraps modulo `2 ^ 64`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FC

open Std Std.ExtHashMap LeanQbe.T

/-! Lengths as Grind homomorphism rules (scoped to `LeanQbe.T.FC`): the session solver translates
`List.length` of the module's list operations into arithmetic itself, so length side goals and
address offsets (`a + (Int.toBytes 8 v).length = a + 8`) are decided by the solver alone. Users
extend this by tagging their own length lemmas `[grind hom]`. -/

attribute [scoped grind hom] Int.toBytes_length UInt64.toBytes_length UInt32.toBytes_length
  UInt16.toBytes_length UInt8.toBytes_length

/-- `List.getD` distributes over `List.drop` (`[scoped grind hom]`). -/
theorem getD_drop {α : Type _} (bs : List α) (i j : Nat) (d : α) :
    (bs.drop i).getD j d = bs.getD (i + j) d := by
  simp [List.getD, List.getElem?_drop]

/-- 1-byte raw decoding of a singleton byte list. -/
theorem ofInt_ofBytes_singleton (b : UInt8) :
    BitVec.ofInt 8 (Int.ofBytes [b]) = b.toBitVec := by
  simp [Int.ofBytes]

/-- Unconditional 1-byte raw decoding of `(bs.drop i).take 1` via `List.getD`. -/
theorem ofInt_ofBytes_take1_getD (bs : List UInt8) (i : Nat) :
    BitVec.ofInt 8 (Int.ofBytes ((bs.drop i).take 1)) = (bs.getD i 0).toBitVec := by
  by_cases h : i < bs.length
  · have hdt : (bs.drop i).take 1 = [bs[i]] := by
      cases hdrop : bs.drop i with
      | nil =>
        have := congrArg List.length hdrop
        simp at this; omega
      | cons b rest =>
        have h0 : (bs.drop i)[0]'(by simp; omega) = b := by simp [hdrop]
        simp [List.getElem_drop] at h0
        simp [h0]
    rw [hdt, ofInt_ofBytes_singleton]
    simp [List.getD, List.getElem?_eq_getElem h]
  · have hnil : bs.drop i = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt h)
    rw [hnil, List.take_nil]
    simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt h), Int.ofBytes]

/-- Unconditional 1-byte raw decoding of `bs.take 1` via `List.getD`. -/
theorem ofInt_ofBytes_take1_zero_getD (bs : List UInt8) :
    BitVec.ofInt 8 (Int.ofBytes (bs.take 1)) = (bs.getD 0 0).toBitVec := by
  simpa using ofInt_ofBytes_take1_getD bs 0

/-- 1-byte raw decoding of `(bs.drop i).take 1` when `i < bs.length`. -/
theorem ofInt_ofBytes_take1 (bs : List UInt8) (i : Nat) (h : i < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes ((bs.drop i).take 1)) = bs[i].toBitVec := by
  rw [ofInt_ofBytes_take1_getD]
  simp [List.getD, List.getElem?_eq_getElem h]

/-- 1-byte raw decoding of `bs.take 1` when `0 < bs.length`. -/
theorem ofInt_ofBytes_take1_zero (bs : List UInt8) (h : 0 < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes (bs.take 1)) = bs[0].toBitVec := by
  rw [ofInt_ofBytes_take1_zero_getD]
  simp [List.getD, List.getElem?_eq_getElem h]

attribute [scoped grind hom] getD_drop ofInt_ofBytes_singleton ofInt_ofBytes_take1_getD
  ofInt_ofBytes_take1_zero_getD
attribute [scoped grind =] ofInt_ofBytes_take1 ofInt_ofBytes_take1_zero

@[framecalc norm] theorem eq_At_eq_bytes (a : BitVec 64) (bs : List UInt8) :
    Eq (bs.At a) = bytes a bs := rfl

@[framecalc norm] theorem eq_UInt64_At (a : BitVec 64) (v : UInt64) :
    Eq (v.At a) = bytes a v.toBytes := rfl
@[framecalc norm] theorem eq_UInt32_At (a : BitVec 64) (v : UInt32) :
    Eq (v.At a) = bytes a v.toBytes := rfl
@[framecalc norm] theorem eq_UInt16_At (a : BitVec 64) (v : UInt16) :
    Eq (v.At a) = bytes a v.toBytes := rfl
@[framecalc norm] theorem eq_UInt8_At (a : BitVec 64) (v : UInt8) :
    Eq (v.At a) = bytes a v.toBytes := rfl

theorem bytes_slice (a : BitVec 64) (bs : List UInt8) (off len : Nat)
    (hlen : off + len ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    bytes a bs =
      (bytes (a + BitVec.ofNat 64 off) ((bs.drop off).take len) ⋆
        (bytes a (bs.take off) ⋆
         bytes (a + BitVec.ofNat 64 (off + len)) (bs.drop (off + len)))) := by
  have hsplit : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hlen1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hlen2 : ((bs.drop off).take len).length = len :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  have hlen3 : (bs.drop (off + len)).length = bs.length - (off + len) := List.length_drop
  unfold bytes
  conv => lhs; rw [hsplit]
  rw [Mem.At_append_sep _ _ a (by simp only [List.length_append, hlen1, hlen2, hlen3]; omega)]
  rw [Mem.At_append_sep _ _ _ (by simp only [hlen2, hlen3]; omega)]
  rw [hlen1, hlen2, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← sep_assoc, sep_comm (Eq ((List.take off bs).At a)), sep_assoc]

theorem bytes_slice_replace (a : BitVec 64) (bs ys : List UInt8) (off len : Nat)
    (hlen : off + len ≤ bs.length) (hy : ys.length = len) (hfit : bs.length ≤ 2 ^ 64) :
    bytes a (bs.take off ++ ys ++ bs.drop (off + len)) =
      (bytes (a + BitVec.ofNat 64 off) ys ⋆
        (bytes a (bs.take off) ⋆
         bytes (a + BitVec.ofNat 64 (off + len)) (bs.drop (off + len)))) := by
  have hlen1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hlen3 : (bs.drop (off + len)).length = bs.length - (off + len) := List.length_drop
  unfold bytes
  rw [List.append_assoc]
  rw [Mem.At_append_sep _ _ a (by simp only [List.length_append, hlen1, hy, hlen3]; omega)]
  rw [Mem.At_append_sep _ _ _ (by simp only [hy, hlen3]; omega)]
  rw [hlen1, hy, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← sep_assoc, sep_comm (Eq ((List.take off bs).At a)), sep_assoc]

theorem bytes_prefix (a : BitVec 64) (bs : List UInt8) (len : Nat)
    (hlen : len ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    bytes a bs = (bytes a (bs.take len) ⋆ bytes (a + BitVec.ofNat 64 len) (bs.drop len)) := by
  have hlen1 : (bs.take len).length = len := List.length_take_of_le hlen
  have hlen2 : (bs.drop len).length = bs.length - len := List.length_drop
  unfold bytes
  conv => lhs; rw [← List.take_append_drop len bs]
  rw [Mem.At_append_sep _ _ a (by omega), hlen1]

theorem bytes_prefix_replace (a : BitVec 64) (bs ys : List UInt8) (len : Nat)
    (hlen : len ≤ bs.length) (hy : ys.length = len) (hfit : bs.length ≤ 2 ^ 64) :
    bytes a (ys ++ bs.drop len) = (bytes a ys ⋆ bytes (a + BitVec.ofNat 64 len) (bs.drop len)) := by
  have hlen2 : (bs.drop len).length = bs.length - len := List.length_drop
  unfold bytes
  rw [Mem.At_append_sep _ _ a (by omega), hy]

/-! Merging (the `bytesMerge` target procedure): adjacent pieces into one buffer. -/

theorem bytes_append_imp (a : BitVec 64) (xs ys : List UInt8)
    (hfit : xs.length + ys.length ≤ 2 ^ 64) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) m) : bytes a (xs ++ ys) m := by
  unfold bytes at *
  rw [Mem.At_append_sep xs ys a hfit]
  exact h

theorem bytes_append_imp_len (a : BitVec 64) (xs ys : List UInt8) (n : Nat)
    (hn : xs.length = n) (hfit : xs.length + ys.length ≤ 2 ^ 64) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 n) ys) m) : bytes a (xs ++ ys) m := by
  subst hn
  exact bytes_append_imp a xs ys hfit m h

theorem bytes_append_split (a : BitVec 64) (xs ys : List UInt8) (len : Nat)
    (hlen : xs.length = len) (hfit : (xs ++ ys).length ≤ 2 ^ 64) :
    bytes a (xs ++ ys) = (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 len) ys) := by
  subst hlen
  unfold bytes
  rw [List.length_append] at hfit
  exact Mem.At_append_sep xs ys a hfit

theorem bytes_append_replace (a : BitVec 64) (xs ys zs : List UInt8) (len : Nat)
    (hlen : xs.length = len) (hz : zs.length = len) (hfit : (xs ++ ys).length ≤ 2 ^ 64) :
    bytes a (zs ++ ys) = (bytes a zs ⋆ bytes (a + BitVec.ofNat 64 len) ys) := by
  unfold bytes
  rw [List.length_append] at hfit
  rw [Mem.At_append_sep zs ys a (by omega), hz]

theorem bytes_nil (a : BitVec 64) : bytes a [] = emp := by
  funext m
  unfold bytes
  rw [list_At_nil_eq_empty]
  exact propext (eq_comm.trans emp_iff.symm)

theorem bytes_nil_imp (a : BitVec 64) (m : Mem 64) (h : emp m) : bytes a [] m := by
  rw [emp_iff] at h
  subst h
  unfold bytes
  rw [list_At_nil_eq_empty]

theorem bytes_len0_imp (a : BitVec 64) (bs : List UInt8) (h : bs.length = 0)
    (m : Mem 64) (hm : emp m) : bytes a bs m := by
  rw [List.eq_nil_of_length_eq_zero h]
  exact bytes_nil_imp a m hm

/-- A buffer of provable length 0 is `emp` (drops empty leftover source pieces). -/
@[framecalc →] theorem bytes_len0 (a : BitVec 64) (bs : List UInt8) (h : bs.length = 0)
    (m : Mem 64) (hm : bytes a bs m) : emp m := by
  rw [List.eq_nil_of_length_eq_zero h] at hm
  unfold bytes at hm
  rw [list_At_nil_eq_empty] at hm
  exact emp_iff.mpr hm.symm

/-! Balanced-tree `List` & `bytes` helpers for record-to-bytes (`@[fc_bytes]`) projections. -/

theorem drop_take_append_left {α : Type _} (a b : List α) (off len : Nat)
    (h : off + len ≤ a.length) :
    ((a ++ b).drop off).take len = (a.drop off).take len := by
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]

theorem drop_take_append_right {α : Type _} (a b : List α) (off len : Nat)
    (h : a.length ≤ off) :
    ((a ++ b).drop off).take len = (b.drop (off - a.length)).take len := by
  rw [List.drop_append, List.drop_of_length_le h, List.nil_append]

theorem take_append_left {α : Type _} (a b : List α) (len : Nat) (h : len ≤ a.length) :
    (a ++ b).take len = a.take len :=
  List.take_append_of_le_length h

theorem drop_take_self {α : Type _} (a : List α) (len : Nat) (h : a.length = len) :
    (a.drop 0).take len = a := by
  rw [List.drop_zero, ← h, List.take_length]

theorem take_self {α : Type _} (a : List α) (len : Nat) (h : a.length = len) :
    a.take len = a := by
  rw [← h, List.take_length]

theorem replace_append_left {α : Type _} (a b v : List α) (off len : Nat)
    (h : off + len ≤ a.length) :
    (a ++ b).take off ++ v ++ (a ++ b).drop (off + len) =
      (a.take off ++ v ++ a.drop (off + len)) ++ b := by
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length h,
    ← List.append_assoc]

theorem replace_append_right {α : Type _} (a b v : List α) (off len : Nat)
    (h : a.length ≤ off) :
    (a ++ b).take off ++ v ++ (a ++ b).drop (off + len) =
      a ++ (b.take (off - a.length) ++ v ++ b.drop (off - a.length + len)) := by
  rw [List.take_append, List.take_of_length_le h, List.drop_append,
    List.drop_of_length_le (by omega), List.nil_append,
    show off + len - a.length = off - a.length + len by omega]
  simp only [List.append_assoc]

theorem prefix_replace_append_left {α : Type _} (a b v : List α) (len : Nat)
    (h : len ≤ a.length) :
    v ++ (a ++ b).drop len = (v ++ a.drop len) ++ b := by
  rw [List.drop_append_of_le_length h, List.append_assoc]

theorem replace_self {α : Type _} (a v : List α) (len : Nat) (h : a.length = len) :
    a.take 0 ++ v ++ a.drop len = v := by
  rw [List.take_zero, List.nil_append, ← h, List.drop_length, List.append_nil]

theorem prefix_replace_self {α : Type _} (a v : List α) (len : Nat) (h : a.length = len) :
    v ++ a.drop len = v := by
  rw [← h, List.drop_length, List.append_nil]

theorem append_take_drop_eq {α : Type _} (a b bs : List α) (k : Nat)
    (ha : a = bs.take k) (hb : b = bs.drop k) : a ++ b = bs := by
  rw [ha, hb, List.take_append_drop]

theorem drop_take_of_take_eq {α : Type _} (bs : List α) (off len1 len2 : Nat)
    (_h : len1 + len2 ≤ bs.length - off) :
    ((bs.drop off).take (len1 + len2)).take len1 = (bs.drop off).take len1 := by
  rw [List.take_take, Nat.min_eq_left (Nat.le_add_right len1 len2)]

theorem drop_drop_of_take_eq {α : Type _} (bs : List α) (off len1 len2 : Nat)
    (_h : len1 + len2 ≤ bs.length - off) :
    ((bs.drop off).take (len1 + len2)).drop len1 = (bs.drop (off + len1)).take len2 := by
  rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]

theorem toBytes_ofInt_ofBytes_eq (n : Nat) (bs : List UInt8) (h : bs.length = n) :
    Int.toBytes n (BitVec.ofInt (8 * n) (Int.ofBytes bs)).toInt = bs := by
  rw [BitVec.toInt_ofInt, show (2 : Nat) ^ (8 * n) = 256 ^ n by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]]
  exact Int.toBytes_bmod_ofBytes n bs h

/-- Unconditional normalization of `Int.toBytes k z` to
`Int.toBytes k (BitVec.ofInt (8 * k) z).toInt`, so ground `Int` literals (e.g. from `normMemSym`
reducing `(1#64).toInt` to `1`) match `@[fc_bytes]` `BitVec.toInt` patterns during `storeHeap`
repack. -/
theorem int_toBytes_eq_bv_toInt (k : Nat) (z : Int) :
    Int.toBytes k z = Int.toBytes k (BitVec.ofInt (8 * k) z).toInt := by
  symm
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := z)]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ (8 * k) := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt (8 * k) z).toNat : Int) = z % (2 ^ (8 * k) : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt (8 * k) z).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ (8 * k) = ((2 ^ (8 * k) : Nat) : Int) by push_cast; rfl]
    rw [Int.sub_emod_right, Int.emod_emod]

private theorem int_toBytes_intOfNat_eq (k w n : Nat) (hw : w = 8 * k) :
    Int.toBytes k (Int.ofNat n) = Int.toBytes k (BitVec.ofNat w n).toInt := by
  subst hw
  have h : BitVec.ofInt (8 * k) (Int.ofNat n) = BitVec.ofNat (8 * k) n :=
    BitVec.ofInt_natCast (8 * k) n
  rw [← h]
  exact int_toBytes_eq_bv_toInt k (Int.ofNat n)

private theorem int_toBytes_ofNat_eq (k w n : Nat) (hw : w = 8 * k) :
    Int.toBytes k (OfNat.ofNat n) = Int.toBytes k (BitVec.ofNat w n).toInt :=
  int_toBytes_intOfNat_eq k w n hw

theorem int_toBytes_1_eq_bv_toInt (z : Int) :
    Int.toBytes 1 z = Int.toBytes 1 (BitVec.ofInt 8 z).toInt :=
  int_toBytes_eq_bv_toInt 1 z

theorem int_toBytes_2_eq_bv_toInt (z : Int) :
    Int.toBytes 2 z = Int.toBytes 2 (BitVec.ofInt 16 z).toInt :=
  int_toBytes_eq_bv_toInt 2 z

theorem int_toBytes_4_eq_bv_toInt (z : Int) :
    Int.toBytes 4 z = Int.toBytes 4 (BitVec.ofInt 32 z).toInt :=
  int_toBytes_eq_bv_toInt 4 z

theorem int_toBytes_8_eq_bv_toInt (z : Int) :
    Int.toBytes 8 z = Int.toBytes 8 (BitVec.ofInt 64 z).toInt :=
  int_toBytes_eq_bv_toInt 8 z

theorem int_toBytes_1_ofNat_eq (n : Nat) :
    Int.toBytes 1 (OfNat.ofNat n) = Int.toBytes 1 (BitVec.ofNat 8 n).toInt :=
  int_toBytes_ofNat_eq 1 8 n rfl

theorem int_toBytes_2_ofNat_eq (n : Nat) :
    Int.toBytes 2 (OfNat.ofNat n) = Int.toBytes 2 (BitVec.ofNat 16 n).toInt :=
  int_toBytes_ofNat_eq 2 16 n rfl

theorem int_toBytes_4_ofNat_eq (n : Nat) :
    Int.toBytes 4 (OfNat.ofNat n) = Int.toBytes 4 (BitVec.ofNat 32 n).toInt :=
  int_toBytes_ofNat_eq 4 32 n rfl

theorem int_toBytes_8_ofNat_eq (n : Nat) :
    Int.toBytes 8 (OfNat.ofNat n) = Int.toBytes 8 (BitVec.ofNat 64 n).toInt :=
  int_toBytes_ofNat_eq 8 64 n rfl

theorem int_toBytes_1_intOfNat_eq (n : Nat) :
    Int.toBytes 1 (Int.ofNat n) = Int.toBytes 1 (BitVec.ofNat 8 n).toInt :=
  int_toBytes_intOfNat_eq 1 8 n rfl

theorem int_toBytes_2_intOfNat_eq (n : Nat) :
    Int.toBytes 2 (Int.ofNat n) = Int.toBytes 2 (BitVec.ofNat 16 n).toInt :=
  int_toBytes_intOfNat_eq 2 16 n rfl

theorem int_toBytes_4_intOfNat_eq (n : Nat) :
    Int.toBytes 4 (Int.ofNat n) = Int.toBytes 4 (BitVec.ofNat 32 n).toInt :=
  int_toBytes_intOfNat_eq 4 32 n rfl

theorem int_toBytes_8_intOfNat_eq (n : Nat) :
    Int.toBytes 8 (Int.ofNat n) = Int.toBytes 8 (BitVec.ofNat 64 n).toInt :=
  int_toBytes_intOfNat_eq 8 64 n rfl

theorem bytes_of_region_bij {R : Type} (toB : R → List UInt8) (fromB : List UInt8 → R)
    (n : Nat) (h : ∀ bs, bs.length = n → toB (fromB bs) = bs) {a : BitVec 64} {m : Mem 64}
    (hm : region a n m) : ∃ s : R, bytes a (toB s) m := by
  obtain ⟨bs, hlen, rfl⟩ := hm
  exact ⟨fromB bs, by unfold bytes; rw [h bs hlen]⟩

theorem bytes_of_region_bij_frame (S : Type) (toBytes : S → List UInt8)
    (fromBytes : List UInt8 → S) (n : Nat)
    (hbij : ∀ bs, bs.length = n → toBytes (fromBytes bs) = bs)
    (a : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (h : (region a n ⋆ R) m) : ∃ s : S, (bytes a (toBytes s) ⋆ R) m :=
  sep_ex_l' (fun _ hm => bytes_of_region_bij toBytes fromBytes n hbij hm) h

/-- Marker wrapper for whole-buffer `@[fc_bytes]` slice rewrites on 1-field unpadded structs. -/
def wholeSlice (bs : List UInt8) : List UInt8 := bs

/-- Marker wrapper for whole-buffer `@[fc_bytes]` store rewrites on 1-field unpadded structs. -/
def wholeReplace (_old new : List UInt8) : List UInt8 := new

theorem sep_bytes_eq_left {a : BitVec 64} {bs₁ bs₂ : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (heq : bs₁ = bs₂) (h : (Eq (bs₁.At a) ⋆ R) m) : (Eq (bs₂.At a) ⋆ R) m := by
  rwa [← heq]

/-! Pure `List` helpers for O(1) nested-record `@[fc_bytes]` proof construction. -/

theorem nested_prefix_from_prefix {α : Type _} (l inner : List α) (outerW subW : Nat)
    (hOuter : l.take outerW = inner) (hle : subW ≤ outerW) :
    l.take subW = inner.take subW := by
  rw [← hOuter, List.take_take, Nat.min_eq_left hle]

theorem nested_slice_from_prefix {α : Type _} (l inner : List α) (outerW subOff subW : Nat)
    (hOuter : l.take outerW = inner) (hle : subOff + subW ≤ outerW) :
    (l.drop subOff).take subW = (inner.drop subOff).take subW := by
  rw [← hOuter, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

theorem nested_slice_from_slice_zero {α : Type _} (l inner : List α) (outerOff outerW subW : Nat)
    (hOuter : (l.drop outerOff).take outerW = inner) (hle : subW ≤ outerW) :
    (l.drop outerOff).take subW = inner.take subW := by
  rw [← hOuter, List.take_take, Nat.min_eq_left hle]

theorem nested_slice_from_slice {α : Type _} (l inner : List α)
    (outerOff outerW subOff subW : Nat)
    (hOuter : (l.drop outerOff).take outerW = inner) (hle : subOff + subW ≤ outerW) :
    (l.drop (outerOff + subOff)).take subW = (inner.drop subOff).take subW := by
  rw [← hOuter, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem nested_prefix_replace_from_prefix {α : Type _} (l inner inner' vBytes l' : List α)
    (outerW subW : Nat) (hOuter : l.take outerW = inner)
    (hInner : vBytes ++ inner.drop subW = inner') (hSetOuter : inner' ++ l.drop outerW = l')
    (hle : subW ≤ outerW) (_hInnerLen : inner.length = outerW) :
    vBytes ++ l.drop subW = l' := by
  rw [← hSetOuter, ← hInner, List.append_assoc, ← hOuter, List.drop_take]
  rw [show l.drop outerW = (l.drop subW).drop (outerW - subW) by
    rw [List.drop_drop, show subW + (outerW - subW) = outerW by omega]]
  rw [List.take_append_drop]

theorem nested_replace_from_prefix {α : Type _} (l inner inner' vBytes l' : List α)
    (outerW subOff subW : Nat) (hOuter : l.take outerW = inner)
    (hInner : inner.take subOff ++ vBytes ++ inner.drop (subOff + subW) = inner')
    (hSetOuter : inner' ++ l.drop outerW = l')
    (hle : subOff + subW ≤ outerW) (_hInnerLen : inner.length = outerW) :
    l.take subOff ++ vBytes ++ l.drop (subOff + subW) = l' := by
  rw [← hSetOuter, ← hInner, ← hOuter, List.take_take, Nat.min_eq_left (by omega), List.drop_take]
  rw [show l.drop outerW = (l.drop (subOff + subW)).drop (outerW - (subOff + subW)) by
    rw [List.drop_drop, show subOff + subW + (outerW - (subOff + subW)) = outerW by omega]]
  simp only [List.append_assoc]
  rw [List.take_append_drop]

theorem nested_replace_from_slice_zero {α : Type _} (l inner inner' vBytes l' : List α)
    (outerOff outerW subW : Nat) (hOuter : (l.drop outerOff).take outerW = inner)
    (hInner : vBytes ++ inner.drop subW = inner')
    (hSetOuter : l.take outerOff ++ inner' ++ l.drop (outerOff + outerW) = l')
    (hle : subW ≤ outerW) (_hInnerLen : inner.length = outerW)
    (_hFit : outerOff + outerW ≤ l.length) :
    l.take outerOff ++ vBytes ++ l.drop (outerOff + subW) = l' := by
  rw [← hSetOuter, ← hInner, ← hOuter, List.drop_take, List.drop_drop]
  rw [show l.drop (outerOff + outerW) = (l.drop (outerOff + subW)).drop (outerW - subW) by
    rw [List.drop_drop, show outerOff + subW + (outerW - subW) = outerOff + outerW by omega]]
  simp only [List.append_assoc]
  rw [List.take_append_drop]

theorem nested_replace_from_slice {α : Type _} (l inner inner' vBytes l' : List α)
    (outerOff outerW subOff subW : Nat) (hOuter : (l.drop outerOff).take outerW = inner)
    (hInner : inner.take subOff ++ vBytes ++ inner.drop (subOff + subW) = inner')
    (hSetOuter : l.take outerOff ++ inner' ++ l.drop (outerOff + outerW) = l')
    (hle : subOff + subW ≤ outerW) (_hInnerLen : inner.length = outerW)
    (_hFit : outerOff + outerW ≤ l.length) :
    l.take (outerOff + subOff) ++ vBytes ++ l.drop (outerOff + subOff + subW) = l' := by
  rw [← hSetOuter, ← hInner, ← hOuter]
  have hPre : l.take outerOff ++ ((l.drop outerOff).take outerW).take subOff =
      l.take (outerOff + subOff) := by
    rw [List.take_take, Nat.min_eq_left (by omega), ← List.take_add]
  have hSuf : ((l.drop outerOff).take outerW).drop (subOff + subW) ++
      l.drop (outerOff + outerW) = l.drop (outerOff + subOff + subW) := by
    rw [List.drop_take, List.drop_drop]
    rw [show l.drop (outerOff + outerW) =
        (l.drop (outerOff + (subOff + subW))).drop (outerW - (subOff + subW)) by
      rw [List.drop_drop,
        show outerOff + (subOff + subW) + (outerW - (subOff + subW)) = outerOff + outerW by omega]]
    rw [List.take_append_drop, Nat.add_assoc]
  simp only [List.append_assoc]
  rw [← List.append_assoc (l.take outerOff), hPre, ← hSuf]

theorem nested_whole_prefix_replace {α : Type _} (l inner' vBytes l' : List α) (outerW : Nat)
    (hInner : vBytes = inner') (hSetOuter : inner' ++ l.drop outerW = l') :
    vBytes ++ l.drop outerW = l' := by
  rw [hInner, hSetOuter]

theorem nested_whole_slice_replace {α : Type _} (l inner' vBytes l' : List α)
    (outerOff outerW : Nat) (hInner : vBytes = inner')
    (hSetOuter : l.take outerOff ++ inner' ++ l.drop (outerOff + outerW) = l') :
    l.take outerOff ++ vBytes ++ l.drop (outerOff + outerW) = l' := by
  rw [hInner, hSetOuter]

theorem bytes_prefix_rw (a : BitVec 64) (bs mid : List UInt8) (len : Nat)
    (hlen : len ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) (hmid : bs.take len = mid) :
    bytes a bs = (bytes a mid ⋆ bytes (a + BitVec.ofNat 64 len) (bs.drop len)) := by
  rw [← hmid]
  exact bytes_prefix a bs len hlen hfit

theorem bytes_slice_rw (a : BitVec 64) (bs mid : List UInt8) (off len : Nat)
    (hlen : off + len ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hmid : (bs.drop off).take len = mid) :
    bytes a bs =
      (bytes (a + BitVec.ofNat 64 off) mid ⋆
        (bytes a (bs.take off) ⋆
         bytes (a + BitVec.ofNat 64 (off + len)) (bs.drop (off + len)))) := by
  rw [← hmid]
  exact bytes_slice a bs off len hlen hfit

theorem bytes_prefix_replace_rw (a : BitVec 64) (bs ys res : List UInt8) (len : Nat)
    (hlen : len ≤ bs.length) (hy : ys.length = len) (hfit : bs.length ≤ 2 ^ 64)
    (hres : ys ++ bs.drop len = res) :
    bytes a res = (bytes a ys ⋆ bytes (a + BitVec.ofNat 64 len) (bs.drop len)) := by
  rw [← hres]
  exact bytes_prefix_replace a bs ys len hlen hy hfit

theorem bytes_slice_replace_rw (a : BitVec 64) (bs ys res : List UInt8) (off len : Nat)
    (hlen : off + len ≤ bs.length) (hy : ys.length = len) (hfit : bs.length ≤ 2 ^ 64)
    (hres : bs.take off ++ ys ++ bs.drop (off + len) = res) :
    bytes a res =
      (bytes (a + BitVec.ofNat 64 off) ys ⋆
        (bytes a (bs.take off) ⋆
         bytes (a + BitVec.ofNat 64 (off + len)) (bs.drop (off + len)))) := by
  rw [← hres]
  exact bytes_slice_replace a bs ys off len hlen hy hfit

end LeanQbe.T.FC

end

public meta section

namespace FC.Bytes

open Lean Meta Elab Tactic

/-- `Sym.Simp` theorem set for record-to-bytes slice and update rewrites in `bytesSlice`. -/
initialize fcBytesExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `fc_bytes
    "Sym.Simp theorem set for record-to-bytes slice and update rewrites in `FC.Bytes.bytesSlice`"

def bytesView? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LeanQbe.T.bytes 2 then some (e.appFn!.appArg!, e.appArg!) else none

/-- O(1) `Nat` folder for slice/replace index & length arguments (`Nat` literals, `HAdd` of foldable
args, and `List.length` of `Int.toBytes` / `UInt*.toBytes` / `<S>.toBytes`). Never traverses `xs`
or `ys'`. Returns `(val, pf?)` where `pf? = none` iff `e` is already defEq to `mkNatLit val`. -/
private partial def foldNatArg? (e : Expr) : MetaM (Option (Nat × Option Expr)) := do
  if let some n := FC.natLit? e then
    return some (n, none)
  if e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 0).isConstOf ``Nat &&
      (e.getArg! 1).isConstOf ``Nat && (e.getArg! 2).isConstOf ``Nat then
    let a := e.getArg! 4
    let b := e.getArg! 5
    let some (na, ha?) ← foldNatArg? a | return none
    let some (nb, hb?) ← foldNatArg? b | return none
    let f := e.appFn!.appFn!
    let pf? ← match ha?, hb? with
      | none, none => pure none
      | some ha, none => pure (some (← mkCongrFun (← mkCongrArg f ha) b))
      | none, some hb => pure (some (← mkCongrArg (mkApp f a) hb))
      | some ha, some hb => pure (some (← mkCongr (← mkCongrArg f ha) hb))
    return some (na + nb, pf?)
  if e.isAppOfArity ``List.length 2 then
    let bs := e.appArg!
    if bs.isAppOfArity ``Int.toBytes 2 then
      let k := bs.getArg! 0
      let some (nk, hk?) ← foldNatArg? k | return none
      let h1 := mkApp2 (mkConst ``Int.toBytes_length) k (bs.getArg! 1)
      let pf ← match hk? with
        | none => pure h1
        | some hk => mkEqTrans h1 hk
      return some (nk, some pf)
    for (fnNm, thmNm, sz) in
        #[(``UInt64.toBytes, ``UInt64.toBytes_length, 8),
          (``UInt32.toBytes, ``UInt32.toBytes_length, 4),
          (``UInt16.toBytes, ``UInt16.toBytes_length, 2),
          (``UInt8.toBytes, ``UInt8.toBytes_length, 1)] do
      if bs.isAppOfArity fnNm 1 then
        return some (sz, some (mkApp (mkConst thmNm) bs.appArg!))
    if bs.isAppOfArity ``LeanQbe.T.FC.c0ArrToBytes 4 then
      let elemFn := bs.getArg! 2
      if elemFn.isAppOfArity ``LeanQbe.T.FC.c0ScalarToBytes 2 then
        let bE := elemFn.getArg! 0
        let wE := elemFn.getArg! 1
        let nE := bs.getArg! 1
        if let (some b, some n) := (FC.natLit? bE, FC.natLit? nE) then
          let sz := b * n
          let rawPf := mkApp4 (mkConst ``LeanQbe.T.FC.c0ArrToBytes_bits_length)
            bE wE nE (bs.getArg! 3)
          let pf ← mkExpectedTypeHint rawPf (← mkEq e (mkNatLit sz))
          return some (sz, some pf)
    if bs.isApp && bs.appFn!.isConst then
      let fnName := bs.appFn!.constName!
      let lenThm := fnName.appendAfter "_length"
      if let some ci := (← getEnv).find? lenThm then
        if ci.levelParams.isEmpty then
          if let .forallE _ dom body _ := ci.type then
            if let some (_, lhs, rhs) := body.eq? then
              if lhs.isAppOfArity ``List.length 2 &&
                  lhs.appArg!.isAppOfArity fnName 1 &&
                  lhs.appArg!.appArg! == mkBVar 0 then
                if let some sz := FC.natLit? rhs then
                  if ← withNewMCtxDepth (isDefEq (← inferType bs.appArg!) dom) then
                    let pf := mkApp (mkConst lenThm) bs.appArg!
                    if ← withNewMCtxDepth (isDefEq (← inferType pf) (← mkEq e (mkNatLit sz))) then
                      return some (sz, some pf)
  return none

/-- Fold a `List.take n l` or `List.drop n l` argument `n` in O(1), returning `(e', pf?)`. -/
private def foldTakeDropNat (e : Expr) : MetaM (Expr × Option Expr) := do
  unless e.isAppOfArity ``List.take 3 || e.isAppOfArity ``List.drop 3 do return (e, none)
  let n := e.getArg! 1
  let l := e.getArg! 2
  let some (k, hn?) ← foldNatArg? n | return (e, none)
  let lit := mkNatLit k
  if n == lit then return (e, none)
  let e' := mkApp2 e.appFn!.appFn! lit l
  let pf? ← match hn? with
    | none => pure none
    | some hn => pure (some (← mkCongrFun (← mkCongrArg e.appFn!.appFn! hn) l))
  return (e', pf?)

/-- Fold only the outer 2-3 `take`/`drop`/`++` spine `Nat` index/length arguments in O(1),
never traversing `xs` or `ys'`. -/
private def foldSpineNat? (e : Expr) : MetaM (Expr × Option Expr) := do
  if e.isAppOfArity ``List.take 3 then
    let l := e.getArg! 2
    let (l', hl?) ← foldTakeDropNat l
    let eMid := mkApp e.appFn! l'
    let hMid? ← hl?.mapM fun hl => mkCongrArg e.appFn! hl
    let (e', hOut?) ← foldTakeDropNat eMid
    let pf? ← match hMid?, hOut? with
      | some h1, some h2 => pure (some (← mkEqTrans h1 h2))
      | some h1, none => pure (some h1)
      | none, some h2 => pure (some h2)
      | none, none => pure none
    return (e', pf?)
  if e.isAppOfArity ``HAppend.hAppend 6 then
    let f := e.appFn!.appFn!
    let lhs := e.getArg! 4
    let rhs := e.getArg! 5
    let (lhs', hl?) ← do
      if lhs.isAppOfArity ``HAppend.hAppend 6 then
        let pre := lhs.getArg! 4
        let (pre', hp?) ← foldTakeDropNat pre
        if pre' == pre then pure (lhs, none)
        else
          let lhs' := mkApp2 lhs.appFn!.appFn! pre' (lhs.getArg! 5)
          let hl? ← hp?.mapM fun hp => do
            mkCongrFun (← mkCongrArg lhs.appFn!.appFn! hp) (lhs.getArg! 5)
          pure (lhs', hl?)
      else pure (lhs, none)
    let (rhs', hr?) ← foldTakeDropNat rhs
    if lhs' == lhs && rhs' == rhs then return (e, none)
    let e' := mkApp2 f lhs' rhs'
    let pf? ← match hl?, hr? with
      | none, none => pure none
      | some hl, none => pure (some (← mkCongrFun (← mkCongrArg f hl) rhs))
      | none, some hr => pure (some (← mkCongrArg (mkApp f lhs) hr))
      | some hl, some hr => pure (some (← mkCongr (← mkCongrArg f hl) hr))
    return (e', pf?)
  return (e, none)

/-- True if an outer `take`/`drop`/`++` spine expression has only ground `Nat` literal indices
(as required by all `@[fc_bytes]` rules); returns `true` for `wholeSlice`/`wholeReplace`. -/
private def hasGroundSpineIndices (e : Expr) : Bool :=
  if e.isAppOfArity ``List.take 3 then
    (FC.natLit? (e.getArg! 1)).isSome &&
      let inner := e.getArg! 2
      if inner.isAppOfArity ``List.drop 3 then (FC.natLit? (inner.getArg! 1)).isSome else true
  else if e.isAppOfArity ``HAppend.hAppend 6 then
    let lhs := e.getArg! 4
    let rhs := e.getArg! 5
    let rhsOk := !rhs.isAppOfArity ``List.drop 3 || (FC.natLit? (rhs.getArg! 1)).isSome
    let lhsOk :=
      if lhs.isAppOfArity ``HAppend.hAppend 6 then
        let pre := lhs.getArg! 4
        !pre.isAppOfArity ``List.take 3 || (FC.natLit? (pre.getArg! 1)).isSome
      else true
    lhsOk && rhsOk
  else true

/-- Normalize `Int.toBytes k z` (for `k ∈ {1, 2, 4, 8}` when `z` is not already
`BitVec.toInt (8 * k) _`, e.g. concrete `Int` literals produced by `normMemSym` evaluating
`(1#64).toInt` to `1`) to `Int.toBytes k (BitVec.toInt v)` with an O(1) kernel proof so
`@[fc_bytes]` replace rules match without falling back to `take ++ ... ++ drop`. -/
private def normIntToBytes? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOfArity ``Int.toBytes 2 do return none
  let kExpr := e.getArg! 0
  let some k := FC.natLit? kExpr | return none
  let (w, ofNatThm, intOfNatThm, bvThm) ← match k with
    | 1 => pure (8, ``LeanQbe.T.FC.int_toBytes_1_ofNat_eq,
      ``LeanQbe.T.FC.int_toBytes_1_intOfNat_eq, ``LeanQbe.T.FC.int_toBytes_1_eq_bv_toInt)
    | 2 => pure (16, ``LeanQbe.T.FC.int_toBytes_2_ofNat_eq,
      ``LeanQbe.T.FC.int_toBytes_2_intOfNat_eq, ``LeanQbe.T.FC.int_toBytes_2_eq_bv_toInt)
    | 4 => pure (32, ``LeanQbe.T.FC.int_toBytes_4_ofNat_eq,
      ``LeanQbe.T.FC.int_toBytes_4_intOfNat_eq, ``LeanQbe.T.FC.int_toBytes_4_eq_bv_toInt)
    | 8 => pure (64, ``LeanQbe.T.FC.int_toBytes_8_ofNat_eq,
      ``LeanQbe.T.FC.int_toBytes_8_intOfNat_eq, ``LeanQbe.T.FC.int_toBytes_8_eq_bv_toInt)
    | _ => return none
  let z := e.getArg! 1
  if z.isAppOfArity ``BitVec.toInt 2 && FC.natLit? (z.getArg! 0) == some w then
    return none
  let kLit := mkNatLit k
  let wLit := mkNatLit w
  let (bvExpr, rawPf) ←
    if z.isAppOfArity ``Int.ofNat 1 then
      let n := z.appArg!
      pure (mkApp2 (mkConst ``BitVec.ofNat) wLit n, mkApp (mkConst intOfNatThm) n)
    else if z.isAppOfArity ``OfNat.ofNat 3 && (z.getArg! 0).isConstOf ``Int &&
        (z.getArg! 2).isAppOfArity ``instOfNat 1 && (z.getArg! 2).appArg! == z.getArg! 1 then
      let n := z.getArg! 1
      pure (mkApp2 (mkConst ``BitVec.ofNat) wLit n, mkApp (mkConst ofNatThm) n)
    else
      pure (mkApp2 (mkConst ``BitVec.ofInt) wLit z, mkApp (mkConst bvThm) z)
  let rhs := mkApp2 (mkConst ``Int.toBytes) kLit (mkApp2 (mkConst ``BitVec.toInt) wLit bvExpr)
  let pf ← if kExpr == kLit then pure rawPf
    else mkExpectedTypeHint rawPf (← mkEq e rhs)
  return some (rhs, pf)

/-- Normalize the replaced slice `ys'` inside an outer replace expression (`(pre ++ ys') ++ suf`,
`ys' ++ suf`, or `wholeReplace xs ys'`) via `normIntToBytes?` in O(1), returning `(e', pf?)`. -/
private def normReplaceSlice? (e : Expr) : MetaM (Expr × Option Expr) := do
  if e.isAppOfArity ``LeanQbe.T.FC.wholeReplace 2 then
    if let some (ys'', hys) ← normIntToBytes? e.appArg! then
      return (mkApp e.appFn! ys'', some (← mkCongrArg e.appFn! hys))
    return (e, none)
  if e.isAppOfArity ``HAppend.hAppend 6 then
    let f := e.appFn!.appFn!
    let lhs := e.getArg! 4
    let suf := e.getArg! 5
    if lhs.isAppOfArity ``HAppend.hAppend 6 then
      let lf := lhs.appFn!.appFn!
      let pre := lhs.getArg! 4
      let ys := lhs.getArg! 5
      if let some (ys'', hys) ← normIntToBytes? ys then
        let lhs' := mkApp2 lf pre ys''
        let hl ← mkCongrArg (mkApp lf pre) hys
        return (mkApp2 f lhs' suf, some (← mkCongrFun (← mkCongrArg f hl) suf))
    else if let some (ys'', hys) ← normIntToBytes? lhs then
      return (mkApp2 f ys'' suf, some (← mkCongrFun (← mkCongrArg f hys) suf))
  return (e, none)

/-- Proof-producing reduction of record projection chains inside a carved slice `mid`
(`Int.toBytes k (BitVec.toInt <proj>)` or `<S>.toBytes <proj>`). Used only when a carved slice
flows into a caller-visible stand-in (e.g. `kframe` loads), never on stores. -/
private def reduceMidProjProof? (mid : Expr) : MetaM (Option (Expr × Expr)) := do
  if mid.isAppOfArity ``Int.toBytes 2 then
    let vInt := mid.getArg! 1
    if vInt.isAppOfArity ``BitVec.toInt 2 then
      if let some (val', hv) ← FC.reduceRecordProjChainProof? (vInt.getArg! 1)
          (unfoldAfterStep := true) then
        let hInt ← mkCongrArg vInt.appFn! hv
        let hToB ← mkCongrArg mid.appFn! hInt
        return some (mkApp mid.appFn! (mkApp vInt.appFn! val'), hToB)
    return none
  if mid.isApp && mid.appFn!.isConst then
    if let some (val', hv) ← FC.reduceRecordProjChainProof? mid.appArg!
        (unfoldAfterStep := true) then
      return some (mkApp mid.appFn! val', ← mkCongrArg mid.appFn! hv)
  return none

/-- Rewrite a slice or replace expression over `xs` using registered `@[fc_bytes]` theorems in
`SymM`. Returns `none` immediately if `xs` is a list/scalar bytes constructor, no `@[fc_bytes]`
theorems are registered, or outer `take`/`drop` indices are non-ground (computed offsets). Folds
only outer spine `Nat` index/length arguments in O(1) (never traversing `xs` or `ys'`),
normalizes ground `Int` literals in replaced slices to `BitVec.toInt`, and applies a single
root-level `Sym.Simp.Theorems.rewrite`. Does NOT reduce struct projection chains here (so stores
do O(1) work with zero wasted projection reduction; loads and `solverProve?` reduce projections
via proof-producing `FC.reduceRecordProjChainProof?`). -/
def rewriteFcBytesSym? (xs e : Expr) : Sym.SymM (Option (Expr × Expr)) := do
  let fn := xs.getAppFn
  unless fn.isConst do return none
  let fnName := fn.constName!
  if fnName == ``List.cons || fnName == ``List.nil || fnName == ``List.take ||
      fnName == ``List.drop || fnName == ``List.replicate || fnName == ``List.set ||
      fnName == ``HAppend.hAppend || fnName == ``List.append ||
      fnName == ``Int.toBytes || fnName == ``UInt64.toBytes ||
      fnName == ``UInt32.toBytes || fnName == ``UInt16.toBytes ||
      fnName == ``UInt8.toBytes then
    return none
  let thms ← fcBytesExt.getTheorems
  if thms.isEmpty then return none
  let (e1, pf1?) ← foldSpineNat? e
  unless hasGroundSpineIndices e1 do return none
  let (e2, pfNorm?) ← normReplaceSlice? e1
  let e2 ← Sym.shareCommonWithoutChecks (← Sym.foldProjs e2)
  let res ← Sym.Simp.SimpM.run' (thms.rewrite (d := Sym.Simp.dischargeNone) e2)
  let .step rExpr pf2 _ _ := res | return none
  let pf12? ← match pf1?, pfNorm? with
    | some p1, some pn => pure (some (← mkEqTrans p1 pn))
    | some p1, none => pure (some p1)
    | none, some pn => pure (some pn)
    | none, none => pure none
  let pf ← match pf12? with
    | some p12 => mkEqTrans p12 pf2
    | none => pure pf2
  return some (rExpr, pf)

/-- Rewrite a whole-buffer 1-field unpadded struct `xs` via `@[fc_bytes]` `wholeSlice` rules in
`SymM`, peeling nested 1-field wrappers (up to 8 levels) to the underlying scalar bytes expr. -/
def rewriteWholeSliceSym? (xs : Expr) : Sym.SymM (Option (Expr × Expr)) := do
  let wholeSliceC := mkConst ``LeanQbe.T.FC.wholeSlice
  let mut cur := xs
  let mut pf? : Option Expr := none
  for _ in [:8] do
    let some (next, stepPf) ← rewriteFcBytesSym? cur (mkApp wholeSliceC cur) | break
    let stepPf ← mkExpectedTypeHint stepPf (← mkEq cur next)
    pf? ← match pf? with
      | none => pure (some stepPf)
      | some prevPf => pure (some (← mkEqTrans prevPf stepPf))
    cur := next
  let some pf := pf? | return none
  return some (cur, pf)

/-- Rewrite a whole-buffer 1-field unpadded struct store `(xs, newBs)` via `@[fc_bytes]`
`wholeReplace` rules in `SymM`. -/
def rewriteWholeReplaceSym? (xs newBs : Expr) : Sym.SymM (Option (Expr × Expr)) := do
  let e := mkApp2 (mkConst ``LeanQbe.T.FC.wholeReplace) xs newBs
  let some (res, pf) ← rewriteFcBytesSym? xs e | return none
  return some (res, ← mkExpectedTypeHint pf (← mkEq newBs res))

/-- The length a target slice asks for: its own length, or a coupled pending goal. -/
def targetLen? (ys : Expr) : FC.GrindContextM (Option Expr) := do
  let ys ← instantiateMVars ys
  unless ys.hasExprMVar do return some (← mkAppM ``List.length #[ys])
  if ys.isMVar then
    for ty in ← FC.pendingMentioning ys do
      if let some (_, l, r) := ty.eq? then
        if l.isAppOfArity ``List.length 2 && l.appArg! == ys then return some r
        if r.isAppOfArity ``List.length 2 && r.appArg! == ys then return some l
    return none
  let lenE ← mkAppM ``List.length #[ys]
  if let some (n, _) ← FC.evalNatViaEGraph? lenE then
    return some (mkNatLit n)
  return none

/-- Expand `bytes b xs` to `bytes b (sLhs ++ sRhs)` via a local hypothesis `xs = sLhs ++ sRhs`
(or its symmetric) when `b = a` and `(sLhs, sRhs)` matches an append target `(tLhs, tRhs)`.
Scans `lctx` syntactically before checking address equality, and for `(?x1 ++ ?x2)` only expands
when every coupled target length is provably matched by `(sLhs, sRhs)`. -/
private def expandSrcAppendFromLCtx? (b xs a tLhs tRhs : Expr) :
    FC.GrindContextM (Option Expr) := do
  let lctx ← getLCtx
  let mut cands : Array (Expr × Expr × Expr × Bool) := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.hasExprMVar then continue
    let some (_, l, r) := ty.eq? | continue
    if l == xs then
      if let some (sL, sR) := FC.listAppendView? r then
        cands := cands.push (sL, sR, d.toExpr, false)
    else if r == xs then
      if let some (sL, sR) := FC.listAppendView? l then
        cands := cands.push (sL, sR, d.toExpr, true)
  if cands.isEmpty then return none
  if b != a then
    unless ← FC.withCtx (FC.Addr.mayEq b a) do return none
    unless (← FC.proveArgEq? b a).isSome do return none
  for (sLhs, sRhs, hRaw, rev) in cands do
    let relevant ←
      if !tLhs.hasExprMVar then
        pure (sLhs == tLhs || (← FC.proveArgEq? sLhs tLhs).isSome)
      else if !tRhs.hasExprMVar then
        pure (sRhs == tRhs || (← FC.proveArgEq? sRhs tRhs).isSome)
      else if sRhs.isAppOfArity ``List.drop 3 then
        pure false
      else
        let lenMatches (sPart tPart : Expr) : FC.GrindContextM Bool := do
          let some tLen ← targetLen? tPart | return true
          let sLen ← mkAppM ``List.length #[sPart]
          return (← FC.discharge? (← mkEq sLen tLen)).isSome
        pure ((← lenMatches sLhs tLhs) && (← lenMatches sRhs tRhs))
    if relevant then
      let hEq ← if rev then mkEqSymm hRaw else pure hRaw
      return some (← mkCongrArg (mkApp (mkConst ``LeanQbe.T.bytes) b) hEq)
  return none

/-- Expand `bytes b xs` to `bytes b (sLhs ++ sRhs)` via a local hypothesis `xs = sLhs ++ sRhs`
when `sLhs` matches a concrete target prefix `ys` (used when `xs.length` is not known directly). -/
private def expandSrcAppendPrefixFromLCtx? (b xs ys : Expr) :
    FC.GrindContextM (Option Expr) := do
  let lctx ← getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.hasExprMVar then continue
    let some (_, l, r) := ty.eq? | continue
    let cand? : Option (Expr × Expr × Bool) :=
      if l == xs then
        (FC.listAppendView? r).map fun (sL, _) => (sL, d.toExpr, false)
      else if r == xs then
        (FC.listAppendView? l).map fun (sL, _) => (sL, d.toExpr, true)
      else none
    let some (sLhs, hRaw, rev) := cand? | continue
    if sLhs == ys || (← FC.proveArgEq? sLhs ys).isSome then
      let hEq ← if rev then mkEqSymm hRaw else pure hRaw
      return some (← mkCongrArg (mkApp (mkConst ``LeanQbe.T.bytes) b) hEq)
  return none

private def bytesSliceOffset (src b xs a ys len : Expr) : FC.GrindContextM FC.ProcResult := do
  let off ←
    if b == a then
      pure (mkNatLit 0)
    else if FC.framecalc.canonAddr.get (← getOptions) then
      match ← (← FC.Addr.canonFocusIndexHookRef.get) b a 1 with
      | .winner k _ => pure k
      | .blocked _ msg => return .blocked #[msg]
      | .notCandidate =>
        unless ← FC.withCtx (FC.Addr.mayEq b a) do return .noProgress
        if (← FC.proveArgEq? b a).isSome then pure (mkNatLit 0)
        else return .noProgress
    else
      match ← FC.Addr.offsetChecked? b a with
      | some off => pure off
      | none =>
        unless ← FC.withCtx (FC.Addr.mayEq b a) do return .noProgress
        if (← FC.proveArgEq? b a).isSome then pure (mkNatLit 0)
        else return .noProgress
  let isZero := FC.natLit? off == some 0
  let xsLen ← mkAppM ``List.length #[xs]
  -- the whole slice needs no carving: Pass 1 matches it
  if isZero then
    if len == xsLen then return .noProgress
    let fastEq ← if (← get).cfg.fastProp then
      pure (← FC.evalNatViaEGraph? len, ← FC.evalNatViaEGraph? xsLen)
    else
      pure (none, none)
    if let (some (n1, _), some (n2, _)) := fastEq then
      if n1 == n2 then return .noProgress
    else if (← FC.discharge? (← mkEq len xsLen)).isSome then
      return .noProgress
  let c1 ← if isZero then mkAppM ``LE.le #[len, xsLen]
    else mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[off, len], xsLen]
  let c2 ← mkAppM ``LE.le #[xsLen, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]]
  let some p1 ← FC.discharge? c1 | do
    if isZero && !ys.hasExprMVar && (FC.listAppendView? xs).isNone then
      if let some eq ← expandSrcAppendPrefixFromLCtx? b xs ys then
        let some (_, _, rhs) := (← inferType eq).eq? | return .blocked #[m!"{c1} (guard)"]
        return .rewrite rhs eq m!"expand {src} via append hypothesis" (fun _ => pure none)
    return .blocked #[m!"{c1} (guard)"]
  let p2 ← match ← FC.discharge? c2 with
    | some p2 => pure p2
    | none =>
      if (← FC.solverProve? (mkNot c2)).isSome then
        return .blocked #[m!"{c2} (refuted)"]
      FC.newPure c2
  let sc ← FC.getSC
  if isZero then
    if let some (sLhs, sRhs) := FC.listAppendView? xs then
      let sLhsLen ← mkAppM ``List.length #[sLhs]
      let hl? ←
        if sLhsLen == len then pure (some (← mkEqRefl sLhsLen))
        else FC.discharge? (← mkEq sLhsLen len)
      if let some hl := hl? then
        let eq ← mkAppM ``LeanQbe.T.FC.bytes_append_split #[b, sLhs, sRhs, len, hl, p2]
        let some (_, _, rhs) := (← inferType eq).eq? | return .noProgress
        let fold : FC.Fold := fun outs => do
          let #[mid, suf] := outs | return none
          let some (_, zs) := bytesView? mid | return none
          let some (_, sufBs) := bytesView? suf | return none
          unless sufBs == sRhs do return none
          let hz ← mkFreshExprMVar (← mkEq (← mkAppM ``List.length #[zs]) len)
          let eq ← mkAppM ``LeanQbe.T.FC.bytes_append_replace #[b, sLhs, sRhs, zs, len, hl, hz, p2]
          let some (_, lhs, rhs) := (← inferType eq).eq? | return none
          return some (lhs, ← FC.eqImp sc.memTy rhs eq, #[hz])
        return .rewrite rhs eq m!"split append {src} at length {len}" fold
    let isStandIn := ys.isMVar && (← get).standIns.any (·.2 == ys.mvarId!)
    let sliceE ← mkAppM ``List.take #[len, xs]
    let eq ← match ← FC.withCtx <|
        Elab.Tactic.Grind.liftGrindM (rewriteFcBytesSym? xs sliceE) with
      | some (mid, hmid) =>
        let (mid, hmid) ← if isStandIn then
          match ← FC.withCtx (reduceMidProjProof? mid) with
          | some (mid', hm') => pure (mid', ← FC.withCtx (mkEqTrans hmid hm'))
          | none => pure (mid, hmid)
        else pure (mid, hmid)
        mkAppM ``LeanQbe.T.FC.bytes_prefix_rw #[b, xs, mid, len, p1, p2, hmid]
      | none =>
        mkAppM ``LeanQbe.T.FC.bytes_prefix #[b, xs, len, p1, p2]
    let some (_, _, rhs) := (← inferType eq).eq? | return .noProgress
    let fold : FC.Fold := fun outs => do
      let #[mid, suf] := outs | return none
      let some (_, ys') := bytesView? mid | return none
      let some (_, sufBs) := bytesView? suf | return none
      let dropE ← mkAppM ``List.drop #[len, xs]
      unless sufBs == dropE do return none
      let hy ← mkFreshExprMVar (← mkEq (← mkAppM ``List.length #[ys']) len)
      let repE ← mkAppM ``HAppend.hAppend #[ys', dropE]
      let eq ← match ← rewriteFcBytesSym? xs repE with
        | some (res, hres) =>
          mkAppM ``LeanQbe.T.FC.bytes_prefix_replace_rw #[b, xs, ys', res, len, p1, hy, p2, hres]
        | none =>
          mkAppM ``LeanQbe.T.FC.bytes_prefix_replace #[b, xs, ys', len, p1, hy, p2]
      let some (_, lhs, rhs) := (← inferType eq).eq? | return none
      return some (lhs, ← FC.eqImp sc.memTy rhs eq, #[hy])
    return .rewrite rhs eq m!"slice {src} at offset 0, length {len}" fold
  let isStandIn := ys.isMVar && (← get).standIns.any (·.2 == ys.mvarId!)
  let sliceE ← mkAppM ``List.take #[len, ← mkAppM ``List.drop #[off, xs]]
  let eq ← match ← FC.withCtx <|
      Elab.Tactic.Grind.liftGrindM (rewriteFcBytesSym? xs sliceE) with
    | some (mid, hmid) =>
      let (mid, hmid) ← if isStandIn then
        match ← FC.withCtx (reduceMidProjProof? mid) with
        | some (mid', hm') => pure (mid', ← FC.withCtx (mkEqTrans hmid hm'))
        | none => pure (mid, hmid)
      else pure (mid, hmid)
      mkAppM ``LeanQbe.T.FC.bytes_slice_rw #[b, xs, mid, off, len, p1, p2, hmid]
    | none =>
      mkAppM ``LeanQbe.T.FC.bytes_slice #[b, xs, off, len, p1, p2]
  let some (_, _, rhs) := (← inferType eq).eq? | return .noProgress
  let fold : FC.Fold := fun outs => do
    let #[mid, pre, suf] := outs | return none
    let some (_, ys') := bytesView? mid | return none
    let some (_, preBs) := bytesView? pre | return none
    let some (_, sufBs) := bytesView? suf | return none
    let takeE ← mkAppM ``List.take #[off, xs]
    let dropE ← mkAppM ``List.drop #[← mkAppM ``HAdd.hAdd #[off, len], xs]
    unless preBs == takeE do return none
    unless sufBs == dropE do return none
    let hy ← mkFreshExprMVar (← mkEq (← mkAppM ``List.length #[ys']) len)
    let repE ← mkAppM ``HAppend.hAppend #[← mkAppM ``HAppend.hAppend #[takeE, ys'], dropE]
    let eq ← match ← rewriteFcBytesSym? xs repE with
      | some (res, hres) =>
        mkAppM ``LeanQbe.T.FC.bytes_slice_replace_rw
          #[b, xs, ys', res, off, len, p1, hy, p2, hres]
      | none =>
        mkAppM ``LeanQbe.T.FC.bytes_slice_replace #[b, xs, ys', off, len, p1, hy, p2]
    let some (_, lhs, rhs) := (← inferType eq).eq? | return none
    return some (lhs, ← FC.eqImp sc.memTy rhs eq, #[hy])
  return .rewrite rhs eq m!"slice {src} at offset {off}, length {len}" fold

@[frameproc LeanQbe.T.bytes] def bytesSlice : FC.FrameProc := fun inp =>
    FC.withSolverCaller .bytes do
  let some (b, xs) := bytesView? inp.src | return .noProgress
  let tgt ← instantiateMVars inp.tgt
  let some (a, ys) := bytesView? tgt | return .noProgress
  if ys.isAppOfArity ``List.nil 1 then return .noProgress
  if let some (tLhs, tRhs) := FC.listAppendView? ys then
    if (FC.listAppendView? xs).isNone then
      if let some eq ← expandSrcAppendFromLCtx? b xs a tLhs tRhs then
        let some (_, _, rhs) := (← inferType eq).eq? | return .noProgress
        return .rewrite rhs eq m!"expand {inp.src} via append hypothesis" (fun _ => pure none)
  let some len ← targetLen? ys | return .noProgress
  let mayOwnAddr ← FC.addrMayOwnAddrHookRef.get
  unless ← mayOwnAddr b a do
    if framecalc.addr.pruneCheck.get (← getOptions) then
      let st0 ← get
      let b0 : Lean.Elab.Tactic.Grind.SavedState ←
        (saveState : Lean.Elab.Tactic.Grind.GrindTacticM _)
      let res ← bytesSliceOffset inp.src b xs a ys len
      FC.rollbackTo st0 b0
      if let .rewrite .. := res then
        FC.recordFalsePrune m!"bytesSlice pruned {b} vs {a} but succeeded"
    return .noProgress
  bytesSliceOffset inp.src b xs a ys len

/-- Target procedure for `bytes a ys`:
* a zero-length target (concrete `[]` / provably empty, or existential with `len = 0`) is `emp`;
* a syntactic append `bytes a (lhs ++ rhs)` (ground or with metavariables inside `lhs`/`rhs`)
  splits via `bytes_append_imp`/`bytes_append_imp_len` into `bytes a lhs ⋆ bytes (a + |lhs|) rhs`
  with `|lhs| + |rhs| ≤ 2^64` queued as a pure obligation (discharged once pieces match);
* otherwise, for existential `bytes a ?Y` whose length is known from a coupled goal, if a source
  buffer `bytes b xs` contains `a` at offset `off` (`off < |xs|`) and `|xs| ≤ off + len`
  (excluding provably-empty or exact-length prefixes when `off = 0`, and single-buffer slices
  `off + len ≤ |xs|` when `off > 0`), split the target at `a + (|xs| - off)` as
  `bytes a ?X₁ ⋆ bytes (a + |?X₁|) ?X₂` with `?Y := ?X₁ ++ ?X₂`, so pass 1 and `bytesSlice` handle
  the pieces one by one (including possibly-0 trailing/padding pieces). -/
private def tryBytesMergeSrc (a ys listTy len : Expr) (fastProp : Bool)
    (lenNat? : Option (Nat × Option Expr)) (s : Expr) :
    FC.GrindContextM (Option FC.TProcResult) := do
  let some (b, xs) := bytesView? s | return none
  let xl ← mkAppM ``List.length #[xs]
  let (isZero, off) ←
    if FC.framecalc.canonAddr.get (← getOptions) then
      if b == a then
        pure (true, mkNatLit 0)
      else
        match ← (← FC.Addr.canonFocusIndexHookRef.get) b a 1 with
        | .winner k _ => pure (FC.natLit? k == some 0, k)
        | .blocked _ _ => return none
        | .notCandidate =>
          unless ← FC.withCtx (FC.Addr.mayEq b a) do return none
          if (← FC.proveArgEq? b a).isSome then pure (true, mkNatLit 0) else return none
    else
      match ← FC.Addr.offsetChecked? b a with
      | some off =>
        if FC.natLit? off == some 0 then
          pure (true, off)
        else if off.isAppOfArity ``BitVec.toNat 2 then
          if (← FC.proveArgEq? b a).isSome then pure (true, mkNatLit 0) else return none
        else
          pure (false, off)
      | none =>
        unless ← FC.withCtx (FC.Addr.mayEq b a) do return none
        if (← FC.proveArgEq? b a).isSome then pure (true, mkNatLit 0) else return none
  unless isZero do
    if off == xl then return none
    let some _ ← FC.discharge? (← mkAppM ``LT.lt #[off, xl]) | return none
  let endOff ← if isZero then pure len else mkAppM ``HAdd.hAdd #[off, len]
  let some _ ← FC.discharge? (← mkAppM ``LE.le #[xl, endOff]) | return none
  if isZero then
    if xl == len then return none
    let xlNat? ← if fastProp then FC.evalNatViaEGraph? xl else pure none
    match xlNat? with
    | some (0, _) => return none
    | some _ => pure ()
    | none => if (← FC.discharge? (← mkEq xl (mkNatLit 0))).isSome then return none
    match xlNat?, lenNat? with
    | some (n1, _), some (n2, _) => if n1 == n2 then return none
    | _, _ => if (← FC.discharge? (← mkEq xl len)).isSome then return none
  else
    if (← FC.discharge? (← mkAppM ``LE.le #[endOff, xl])).isSome then return none
  let takeLen ← if isZero then pure xl else mkAppM ``HSub.hSub #[xl, off]
  let x1 ← FC.newUnknown listTy `pre
  let x2 ← FC.newUnknown listTy `suf
  ys.mvarId!.assign (← mkAppM ``HAppend.hAppend #[x1, x2])
  -- lengths of the pieces, as coupled goals (they guide matching and slicing)
  discard <| FC.newPure (← mkEq (← mkAppM ``List.length #[x1]) takeLen)
  let remLen ← mkAppM ``HSub.hSub #[len, takeLen]
  discard <| FC.newPure (← mkEq (← mkAppM ``List.length #[x2]) remLen)
  let hfit ← FC.newPure (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd
    #[← mkAppM ``List.length #[x1], ← mkAppM ``List.length #[x2]],
    ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
  let a2 ← mkAppM ``HAdd.hAdd
    #[a, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, ← mkAppM ``List.length #[x1]]]
  let P ← mkAppM ``Std.ExtHashMap.sep
    #[← mkAppM ``LeanQbe.T.bytes #[a, x1], ← mkAppM ``LeanQbe.T.bytes #[a2, x2]]
  let imp ← mkAppM ``LeanQbe.T.FC.bytes_append_imp #[a, x1, x2, hfit]
  return some (.split P imp m!"merge at {a}")

@[frametproc LeanQbe.T.bytes] def bytesMerge : FC.TargetProc := fun inp =>
    FC.withSolverCaller .bytes do
  let tgt ← instantiateMVars inp.tgt
  let some (a, ys) := bytesView? tgt | return .noProgress
  if ys.isAppOfArity ``List.nil 1 then
    let sc ← FC.getSC
    let imp ← mkAppM ``LeanQbe.T.FC.bytes_nil_imp #[a]
    return .split sc.empE imp m!"empty buffer at {a}"
  let fastProp := (← get).cfg.fastProp
  if !(← FC.isUnknown ys) then
    if !ys.hasExprMVar then
      let yl ← mkAppM ``List.length #[ys]
      let p0? ← match (← if fastProp then FC.evalNatViaEGraph? yl else pure none) with
        | some (0, some pf) => pure (some pf)
        | some (0, none) => FC.discharge? (← mkEq yl (mkNatLit 0))
        | some _ => pure none
        | none => FC.discharge? (← mkEq yl (mkNatLit 0))
      if let some p0 := p0? then
        let sc ← FC.getSC
        let imp ← mkAppM ``LeanQbe.T.FC.bytes_len0_imp #[a, ys, p0]
        return .split sc.empE imp m!"empty buffer at {a}"
    if let some (lhs, rhs) := FC.listAppendView? ys then
      let lhsLen ← mkAppM ``List.length #[lhs]
      let rhsLen ← mkAppM ``List.length #[rhs]
      let hfit ← FC.newPure (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[lhsLen, rhsLen],
        ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
      let lhsNat? ←
        if !lhs.hasExprMVar && fastProp then FC.evalNatViaEGraph? lhsLen else pure none
      let (a2, imp) ← match lhsNat? with
        | some (n, some hn) =>
          let nLit := mkNatLit n
          let a2 ← mkAppM ``HAdd.hAdd #[a, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, nLit]]
          let imp ← mkAppM ``LeanQbe.T.FC.bytes_append_imp_len #[a, lhs, rhs, nLit, hn, hfit]
          pure (a2, imp)
        | _ =>
          let a2 ← mkAppM ``HAdd.hAdd #[a, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, lhsLen]]
          let imp ← mkAppM ``LeanQbe.T.FC.bytes_append_imp #[a, lhs, rhs, hfit]
          pure (a2, imp)
      let P ← mkAppM ``Std.ExtHashMap.sep
        #[← mkAppM ``LeanQbe.T.bytes #[a, lhs], ← mkAppM ``LeanQbe.T.bytes #[a2, rhs]]
      return .split P imp m!"split append at {a}"
    return .noProgress
  let some len ← targetLen? ys | return .noProgress
  let listTy ← inferType ys
  let lenNat? ← if fastProp then FC.evalNatViaEGraph? len else pure none
  let isLenZero ← match lenNat? with
    | some (0, _) => pure true
    | some _ => pure false
    | none => pure (← FC.discharge? (← mkEq len (mkNatLit 0))).isSome
  if isLenZero then
    ys.mvarId!.assign (← mkAppOptM ``List.nil #[listTy.appArg!])
    let sc ← FC.getSC
    let imp ← mkAppM ``LeanQbe.T.FC.bytes_nil_imp #[a]
    return .split sc.empE imp m!"empty buffer at {a}"
  -- Try exact-address (`b == a`), then same E-graph bucket, then relevant `otherSrcs`.
  let mut exactSrcs := #[]
  let mut bucketSrcs := #[]
  let mut otherSrcs := #[]
  let bucketKey ← FC.addrBaseBucketKeyHookRef.get
  let mayOwnAddr ← FC.addrMayOwnAddrHookRef.get
  let tgtKey? ← bucketKey a
  for s in inp.srcs do
    let some (b, _) := bytesView? s | continue
    if b == a then exactSrcs := exactSrcs.push s
    else
      let sameBucket ← match tgtKey? with
        | some tk => pure ((← bucketKey b) == some tk)
        | none => pure false
      if sameBucket then bucketSrcs := bucketSrcs.push s
      else otherSrcs := otherSrcs.push s
  for s in exactSrcs ++ bucketSrcs ++ otherSrcs do
    let some (b, _) := bytesView? s | continue
    if b != a then
      unless ← mayOwnAddr b a do
        if framecalc.addr.pruneCheck.get (← getOptions) then
          let st0 ← get
          let b0 : Lean.Elab.Tactic.Grind.SavedState ←
            (saveState : Lean.Elab.Tactic.Grind.GrindTacticM _)
          let res? ← tryBytesMergeSrc a ys listTy len fastProp lenNat? s
          FC.rollbackTo st0 b0
          if res?.isSome then
            FC.recordFalsePrune m!"bytesMerge pruned {b} vs {a} but succeeded"
        continue
    if let some res ← tryBytesMergeSrc a ys listTy len fastProp lenNat? s then
      return res
  return .noProgress

end FC.Bytes
