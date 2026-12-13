module

public import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Logic.FrameCalc.Registry
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Logic.FrameCalc.Std.RecordSupport
public import Kraken.SeparationMem
public import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# `framecalc` Standard Module: Pure `Bytes` Lemmas (`FrameCalc.Std.BytesLemmas`)

Pure `<= std3` byte-slice, prefix, append, and `@[framecalc norm]` / `@[framecalc →]` theorems
split out of `LeanQbe.T.Logic.FrameCalc.Std.Bytes` so non-`meta` proof modules share a zero-`meta`
lemma surface without deserializing `BytesTactics` IR.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FC

open Std Std.ExtHashMap LeanQbe.T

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

theorem storeInt_bytes_sep (a : BitVec 64) (n : Nat) (bs : List UInt8) (R : Mem 64 → Prop)
    (m : Mem 64) (hmem : (bytes a bs ⋆ R) m) (hlen : bs.length = n) (v : Int) :
    (bytes a (Int.toBytes n v) ⋆ R) (Mem.storeInt m a n v) :=
  Mem.storeInt_sep a n bs R m ⟨hmem, hlen⟩ v

theorem sep_bytes_eq_left_bytes {a : BitVec 64} {bs₁ bs₂ : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (heq : bs₁ = bs₂) (h : (bytes a bs₁ ⋆ R) m) : (bytes a bs₂ ⋆ R) m := by
  rwa [← heq]

end LeanQbe.T.FC

end
