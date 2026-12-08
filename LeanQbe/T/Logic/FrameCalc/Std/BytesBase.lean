module

public import LeanQbe.T.Logic.FrameCalc.Std.BytesAttr
public import LeanQbe.T.Logic.FrameCalc.Std.RecordSupport
public import Kraken.SeparationMem
public import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# `framecalc` Standard Module Base: Pure Byte-Slice & Record-Bytes Lemmas (`BytesBase`)

Lightweight data/lemma layer extracted from `FrameCalc.Std.Bytes`: `[scoped grind hom]` byte-length
and 1-byte decoding lemmas, pure balanced-tree `List` slice/replace/nested-record proof helpers,
`Int.toBytes` normalization helpers, `bytes_of_region_bij*`, and `wholeSlice`/`wholeReplace`.

Contains **no** `FrameCalc.Tactic`, `Std.Addr`, or `Std.List` imports, so `RecordBytesElab`,
`BlobElab`, and generated `HdrRecord` specs do not transitively expose `FrameCalc.Tactic`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FC

open Std Std.ExtHashMap LeanQbe.T

/-! Lengths as Grind homomorphism rules (scoped to `LeanQbe.T.FC`): the session solver translates
`List.length` of the module's list operations into arithmetic itself, so length side goals and
address offsets (`a + (Int.toBytes 8 v).length = a + 8`) are decided by the solver alone. Users
extend this by tagging their own length lemmas `[grind hom]`. -/

attribute [scoped grind hom] Int.toBytes_length Nat.toBytes_length
  UInt64.toBytes_length UInt32.toBytes_length UInt16.toBytes_length UInt8.toBytes_length
  ofBytes_toBytes Int.ofBytes_cons Nat.ofBytes_cons Nat.ofBytes_toBytes

attribute [scoped grind hom_pred] Int.ofBytes_ge_zero Int.ofBytes_lt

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
  LeanQbe.T.sep_ex_l.mp (sep_mono (fun _ hm => bytes_of_region_bij toBytes fromBytes n hbij hm) h)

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

@[scoped grind hom]
theorem toBytes_ofInt_eq (n : Nat) (x : Int) :
    Int.toBytes n (BitVec.ofInt (8 * n) x).toInt = Int.toBytes n x :=
  (int_toBytes_eq_bv_toInt n x).symm

@[scoped grind hom]
theorem toBytes_ofInt_1_eq (x : Int) :
    Int.toBytes 1 (BitVec.ofInt 8 x).toInt = Int.toBytes 1 x :=
  toBytes_ofInt_eq 1 x

@[scoped grind hom]
theorem toBytes_ofInt_2_eq (x : Int) :
    Int.toBytes 2 (BitVec.ofInt 16 x).toInt = Int.toBytes 2 x :=
  toBytes_ofInt_eq 2 x

@[scoped grind hom]
theorem toBytes_ofInt_4_eq (x : Int) :
    Int.toBytes 4 (BitVec.ofInt 32 x).toInt = Int.toBytes 4 x :=
  toBytes_ofInt_eq 4 x

@[scoped grind hom]
theorem toBytes_ofInt_8_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x :=
  toBytes_ofInt_eq 8 x

@[scoped grind hom]
theorem ofInt_ofBytes_toBytes_1 (x : BitVec 8) :
    BitVec.ofInt 8 (Int.ofBytes (Int.toBytes 1 x.toInt)) = x :=
  BitVec.ofInt_ofBytes_toBytes 8 1 rfl x

@[scoped grind hom]
theorem ofInt_ofBytes_toBytes_2 (x : BitVec 16) :
    BitVec.ofInt 16 (Int.ofBytes (Int.toBytes 2 x.toInt)) = x :=
  BitVec.ofInt_ofBytes_toBytes 16 2 rfl x

@[scoped grind hom]
theorem ofInt_ofBytes_toBytes_4 (x : BitVec 32) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x.toInt)) = x :=
  BitVec.ofInt_ofBytes_toBytes 32 4 rfl x

@[scoped grind hom]
theorem ofInt_ofBytes_toBytes_8 (x : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toInt)) = x :=
  BitVec.ofInt_ofBytes_toBytes 64 8 rfl x

@[scoped grind hom]
theorem toNat_ofInt_ofBytes_toBytes_1 (x : BitVec 8) :
    (BitVec.ofInt 8 (Int.ofBytes (Int.toBytes 1 x.toInt))).toNat = x.toNat :=
  congrArg BitVec.toNat (ofInt_ofBytes_toBytes_1 x)

@[scoped grind hom]
theorem toNat_ofInt_ofBytes_toBytes_2 (x : BitVec 16) :
    (BitVec.ofInt 16 (Int.ofBytes (Int.toBytes 2 x.toInt))).toNat = x.toNat :=
  congrArg BitVec.toNat (ofInt_ofBytes_toBytes_2 x)

@[scoped grind hom]
theorem toNat_ofInt_ofBytes_toBytes_4 (x : BitVec 32) :
    (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x.toInt))).toNat = x.toNat :=
  congrArg BitVec.toNat (ofInt_ofBytes_toBytes_4 x)

@[scoped grind hom]
theorem toNat_ofInt_ofBytes_toBytes_8 (x : BitVec 64) :
    (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toInt))).toNat = x.toNat :=
  congrArg BitVec.toNat (ofInt_ofBytes_toBytes_8 x)

/-- Every byte list of length `4 * k` decodes to `k` little-endian `BitVec 32` words. -/
theorem exists_words32_flatMap :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 4 * k →
      ∃ ws : List (BitVec 32),
        ws.length = k ∧ ws.flatMap (fun v => Int.toBytes 4 v.toInt) = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have h4 : 4 ≤ bs.length := by omega
    have hlen1 : (bs.take 4).length = 4 := List.length_take_of_le h4
    have hlen2 : (bs.drop 4).length = 4 * k := by rw [List.length_drop, hlen]; omega
    obtain ⟨ws, hws, hbw⟩ := exists_words32_flatMap k (bs.drop 4) hlen2
    refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.take 4)) :: ws, by simp [hws], ?_⟩
    simp only [List.flatMap_cons, hbw]
    rw [toBytes_ofInt_eq 4]
    have htb := Int.toBytes_ofBytes_all (bs.take 4)
    rw [hlen1] at htb
    rw [htb]
    exact List.take_append_drop 4 bs

/-- Every byte list of length `8 * k` decodes to `k` little-endian `BitVec 64` words. -/
theorem exists_words64_flatMap :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 8 * k →
      ∃ ws : List (BitVec 64),
        ws.length = k ∧ ws.flatMap (fun v => Int.toBytes 8 v.toInt) = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by omega
    have hlen1 : (bs.take 8).length = 8 := List.length_take_of_le h8
    have hlen2 : (bs.drop 8).length = 8 * k := by rw [List.length_drop, hlen]; omega
    obtain ⟨ws, hws, hbw⟩ := exists_words64_flatMap k (bs.drop 8) hlen2
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) :: ws, by simp [hws], ?_⟩
    simp only [List.flatMap_cons, hbw]
    rw [toBytes_ofInt_eq 8]
    have htb := Int.toBytes_ofBytes_all (bs.take 8)
    rw [hlen1] at htb
    rw [htb]
    exact List.take_append_drop 8 bs

end LeanQbe.T.FC

end
