/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.SeparationMem
public import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# `c0_record_bytes!` Support: Fixed Arrays (`C0Arr`), Bitfields, and Byte Overlays

Pure kernel definitions and lemmas backing `LeanQbe.T.Frontend.C0.RecordBytesElab`:
* `C0Arr α n`: fixed-length array wrapper with `O(1)` length proof, total `c0ArrToBytes` /
  `c0ArrFromBytes` bijection, constant-index `@[fc_bytes]` slice/replace helpers, and exact
  `bytes ↔ array` equational bridges (`bytes_c0Arr_i{8,16,32,64}_eq_array*`).
* `c0BfGet` / `c0BfSet`: packed bitfield storage-unit projections and updates with automatic
  read-over-write `[simp, grind =]` laws and C0 lowering shift/mask bridges.
* `c0OverlayGetBv` / `c0OverlaySetBv`: little-endian byte-overlay sub-slice and sub-replace
  identities on `Int.toBytes` backing C0 `union` views.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false

@[expose] public section

namespace LeanQbe.T.FC

open Std Std.ExtHashMap LeanQbe.T

/-! ## 1. Fixed-Length Array View (`C0Arr α n`) -/

/-- Fixed-length `n`-element array wrapper used by `c0_record_bytes!` for `T arr[n]` fields. -/
structure C0Arr (α : Type) (n : Nat) where
  toList : List α
  length_toList : toList.length = n

@[ext] theorem C0Arr.ext {α : Type} {n : Nat} {a b : C0Arr α n} (h : a.toList = b.toList) :
    a = b := by
  cases a; cases b; cases h; rfl

instance instDecidableEqC0Arr {α : Type} {n : Nat} [DecidableEq α] : DecidableEq (C0Arr α n) :=
  fun a b =>
    if h : a.toList = b.toList then isTrue (C0Arr.ext h)
    else isFalse fun hab => h (congrArg C0Arr.toList hab)

instance instInhabitedC0Arr {α : Type} {n : Nat} [Inhabited α] : Inhabited (C0Arr α n) where
  default := ⟨List.replicate n default, List.length_replicate⟩

@[scoped grind hom] theorem C0Arr.toList_length {α : Type} {n : Nat} (xs : C0Arr α n) :
    xs.toList.length = n :=
  xs.length_toList

/-- Total indexed read with `default` fallback out of bounds. -/
def C0Arr.get {α : Type} {n : Nat} [Inhabited α] (xs : C0Arr α n) (i : Nat) : α :=
  xs.toList.getD i default

/-- Total indexed update preserving `length_toList = n` unconditionally. -/
def C0Arr.set {α : Type} {n : Nat} (xs : C0Arr α n) (i : Nat) (v : α) : C0Arr α n :=
  ⟨xs.toList.set i v, List.length_set.trans xs.length_toList⟩

@[simp, grind =] theorem C0Arr.toList_set {α : Type} {n : Nat} (xs : C0Arr α n) (i : Nat)
    (v : α) : (xs.set i v).toList = xs.toList.set i v := rfl

theorem C0Arr.get_eq_getElem {α : Type} {n : Nat} [Inhabited α] (xs : C0Arr α n) {i : Nat}
    (hi : i < n) : xs.get i = xs.toList[i]'(xs.length_toList.symm ▸ hi) := by
  have hi' : i < xs.toList.length := xs.length_toList.symm ▸ hi
  simp only [C0Arr.get, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]

@[simp, grind =] theorem C0Arr.get_set_eq {α : Type} {n : Nat} [Inhabited α]
    (xs : C0Arr α n) {i : Nat} (hi : i < n) (v : α) :
    (xs.set i v).get i = v := by
  have hi' : i < xs.toList.length := xs.length_toList.symm ▸ hi
  simp only [C0Arr.get, C0Arr.set, List.getD_eq_getElem?_getD, List.getElem?_set_self hi',
    Option.getD_some]

@[simp] theorem C0Arr.get_set_eq_decide {α : Type} {n : Nat} [Inhabited α]
    (xs : C0Arr α n) (i : Nat) (v : α) (hi : decide (i < n) = true := by decide) :
    (xs.set i v).get i = v :=
  C0Arr.get_set_eq xs (of_decide_eq_true hi) v

@[simp, grind =] theorem C0Arr.get_set_ne {α : Type} {n : Nat} [Inhabited α]
    (xs : C0Arr α n) {i j : Nat} (hne : i ≠ j) (v : α) :
    (xs.set i v).get j = xs.get j := by
  simp only [C0Arr.get, C0Arr.set, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

@[simp] theorem C0Arr.get_set_ne_decide {α : Type} {n : Nat} [Inhabited α]
    (xs : C0Arr α n) (i j : Nat) (v : α)
    (hne : autoParam (decide (i ≠ j) = true) C0Arr.get_set_eq_decide._auto_1) :
    (xs.set i v).get j = xs.get j :=
  C0Arr.get_set_ne xs (of_decide_eq_true hne) v

/-- First-order scalar byte encoder for `C0Arr` (`def`, not `abbrev`, so `@[fc_bytes]`
`Sym.Simp.Theorem` instantiation never hits `@[reducible]` unfolding on open `#0` terms). -/
def c0ScalarToBytes (b w : Nat) (x : BitVec w) : List UInt8 :=
  Int.toBytes b x.toInt

/-- First-order scalar byte decoder for `C0Arr`. -/
def c0ScalarFromBytes (w : Nat) (bs : List UInt8) : BitVec w :=
  BitVec.ofInt w (Int.ofBytes bs)

/-- Serialize `xs : C0Arr α n` by concatenating fixed-width element byte encodings. -/
def c0ArrToBytes {α : Type} {n : Nat} (elemToBytes : α → List UInt8) (xs : C0Arr α n) :
    List UInt8 :=
  xs.toList.flatMap elemToBytes

/-- Deserialize `n` fixed-width elements of `elemBytes` bytes each into `C0Arr α n`. -/
def c0ArrFromBytes {α : Type} (elemFromBytes : List UInt8 → α) (elemBytes n : Nat)
    (bs : List UInt8) : C0Arr α n :=
  ⟨(List.range n).map fun i => elemFromBytes ((bs.drop (elemBytes * i)).take elemBytes),
    Eq.trans (List.length_map _) List.length_range⟩

private theorem flatMap_congr_mem {α β : Type} {f g : α → List β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons, h x List.mem_cons_self,
      flatMap_congr_mem xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem flatMap_const_len {α : Type} (f : α → List UInt8) (b : Nat)
    (hf : ∀ x, (f x).length = b) : ∀ l : List α, (l.flatMap f).length = b * l.length
  | [] => (Nat.mul_zero b).symm
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, hf x, flatMap_const_len f b hf xs,
      List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem c0ArrToBytes_length {α : Type} (elemBytes n : Nat) (elemToBytes : α → List UInt8)
    (hElem : ∀ x, (elemToBytes x).length = elemBytes) (xs : C0Arr α n) :
    (c0ArrToBytes elemToBytes xs).length = elemBytes * n := by
  rw [c0ArrToBytes, flatMap_const_len elemToBytes elemBytes hElem xs.toList, xs.length_toList]

@[scoped grind hom] theorem c0ArrToBytes_bits_length (b w n : Nat)
    (xs : C0Arr (BitVec w) n) :
    (c0ArrToBytes (c0ScalarToBytes b w) xs).length = b * n :=
  c0ArrToBytes_length b n (c0ScalarToBytes b w) (fun v => Int.toBytes_length b v.toInt) xs

private theorem flatMap_drop_take_elem {α : Type} (f : α → List UInt8) (b : Nat)
    (hf : ∀ x, (f x).length = b) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length),
      ((l.flatMap f).drop (b * i)).take b = f (l[i]'hi)
  | [], _, hi => nomatch hi
  | x :: xs, 0, _ => by
    have hfx := hf x
    simp only [Nat.mul_zero, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (Nat.le_of_eq hfx.symm)]
    exact List.take_of_length_le (Nat.le_of_eq hfx)
  | x :: xs, i + 1, hi => by
    have hfx := hf x
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    simp only [List.flatMap_cons, List.getElem_cons_succ, Nat.mul_succ]
    rw [Nat.add_comm (b * i) b, ← List.drop_drop,
      List.drop_append_of_le_length (Nat.le_of_eq hfx.symm),
      List.drop_of_length_le (Nat.le_of_eq hfx), List.nil_append]
    exact flatMap_drop_take_elem f b hf xs i hi'

theorem c0ArrFromBytes_toBytes {α : Type} (elemBytes n : Nat)
    (elemToBytes : α → List UInt8) (elemFromBytes : List UInt8 → α)
    (hElem : ∀ x, (elemToBytes x).length = elemBytes)
    (hFromTo : ∀ x, elemFromBytes (elemToBytes x) = x)
    (xs : C0Arr α n) :
    c0ArrFromBytes elemFromBytes elemBytes n (c0ArrToBytes elemToBytes xs) = xs := by
  apply C0Arr.ext
  apply List.ext_getElem
  · rw [c0ArrFromBytes, List.length_map, List.length_range, xs.length_toList]
  · intro i _ h2
    simp only [c0ArrFromBytes, List.getElem_map, List.getElem_range]
    rw [c0ArrToBytes, flatMap_drop_take_elem elemToBytes elemBytes hElem xs.toList i h2, hFromTo]

private theorem concat_chunks_eq (elemBytes : Nat) :
    ∀ (n : Nat) (bs : List UInt8), bs.length = elemBytes * n →
      ((List.range n).flatMap fun i => (bs.drop (elemBytes * i)).take elemBytes) = bs
  | 0, bs, hbs => by
    rw [Nat.mul_zero] at hbs
    rw [List.range_zero, List.flatMap_nil, List.eq_nil_of_length_eq_zero hbs]
  | n + 1, bs, hbs => by
    rw [Nat.mul_succ] at hbs
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hpre : elemBytes * n ≤ bs.length := hbs ▸ Nat.le_add_right _ _
    have htake : bs.take (elemBytes * n) ++ (bs.drop (elemBytes * n)).take elemBytes = bs := by
      have ht : (bs.drop (elemBytes * n)).take elemBytes = bs.drop (elemBytes * n) :=
        List.take_of_length_le (by
          rw [List.length_drop, hbs, Nat.add_sub_cancel_left]; exact Nat.le_refl _)
      rw [ht, List.take_append_drop]
    have hmap : ((List.range n).flatMap fun i => (bs.drop (elemBytes * i)).take elemBytes) =
        ((List.range n).flatMap fun i =>
          ((bs.take (elemBytes * n)).drop (elemBytes * i)).take elemBytes) := by
      apply flatMap_congr_mem
      intro i hi
      rw [List.mem_range] at hi
      have h1 : elemBytes * i + elemBytes ≤ elemBytes * n := by
        have hm := Nat.mul_le_mul_left elemBytes hi
        rwa [Nat.mul_succ] at hm
      rw [List.drop_take, List.take_take, Nat.min_eq_left (Nat.le_sub_of_add_le' h1)]
    rw [hmap, concat_chunks_eq elemBytes n (bs.take (elemBytes * n))
      (List.length_take_of_le hpre), htake]

theorem c0ArrToBytes_fromBytes {α : Type} (elemBytes n : Nat)
    (elemToBytes : α → List UInt8) (elemFromBytes : List UInt8 → α)
    (_hElem : ∀ x, (elemToBytes x).length = elemBytes)
    (hToFrom : ∀ bs, bs.length = elemBytes → elemToBytes (elemFromBytes bs) = bs)
    (bs : List UInt8) (hbs : bs.length = elemBytes * n) :
    c0ArrToBytes elemToBytes (c0ArrFromBytes elemFromBytes elemBytes n bs) = bs := by
  simp only [c0ArrToBytes, c0ArrFromBytes, List.flatMap_map]
  have hcongr :
      ((List.range n).flatMap fun i =>
        elemToBytes (elemFromBytes ((bs.drop (elemBytes * i)).take elemBytes))) =
      ((List.range n).flatMap fun i => (bs.drop (elemBytes * i)).take elemBytes) := by
    apply flatMap_congr_mem
    intro i hi
    rw [List.mem_range] at hi
    apply hToFrom
    apply List.length_take_of_le
    have h1 : elemBytes * i + elemBytes ≤ elemBytes * n := by
      have hm := Nat.mul_le_mul_left elemBytes hi
      rwa [Nat.mul_succ] at hm
    rw [List.length_drop, hbs]
    exact Nat.le_sub_of_add_le' h1
  rw [hcongr, concat_chunks_eq elemBytes n bs hbs]

theorem c0Arr_slice_elem {α : Type} [Inhabited α] (elemBytes n : Nat)
    (elemToBytes : α → List UInt8) (hElem : ∀ x, (elemToBytes x).length = elemBytes)
    (xs : C0Arr α n) (i : Nat) (hi : i < n) :
    ((c0ArrToBytes elemToBytes xs).drop (elemBytes * i)).take elemBytes =
      elemToBytes (xs.get i) := by
  have hi' : i < xs.toList.length := xs.length_toList.symm ▸ hi
  rw [C0Arr.get_eq_getElem xs hi, c0ArrToBytes,
    flatMap_drop_take_elem elemToBytes elemBytes hElem xs.toList i hi']

theorem c0Arr_slice_elem_zero {α : Type} [Inhabited α] (elemBytes n : Nat)
    (elemToBytes : α → List UInt8) (hElem : ∀ x, (elemToBytes x).length = elemBytes)
    (xs : C0Arr α n) (hpos : 0 < n) :
    (c0ArrToBytes elemToBytes xs).take elemBytes = elemToBytes (xs.get 0) := by
  have h := c0Arr_slice_elem elemBytes n elemToBytes hElem xs 0 hpos
  rwa [Nat.mul_zero, List.drop_zero] at h

private theorem flatMap_replace_elem {α : Type} (f : α → List UInt8) (b : Nat)
    (hf : ∀ x, (f x).length = b) :
    ∀ (l : List α) (i : Nat) (_hi : i < l.length) (v : α),
      (l.flatMap f).take (b * i) ++ f v ++ (l.flatMap f).drop (b * i + b) =
        (l.set i v).flatMap f
  | [], _, hi, _ => nomatch hi
  | x :: xs, 0, _, v => by
    have hfx := hf x
    simp only [Nat.mul_zero, Nat.zero_add, List.take_zero, List.nil_append, List.flatMap_cons,
      List.set_cons_zero]
    rw [List.drop_append_of_le_length (Nat.le_of_eq hfx.symm),
      List.drop_of_length_le (Nat.le_of_eq hfx), List.nil_append]
  | x :: xs, i + 1, hi, v => by
    have hfx := hf x
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    simp only [List.flatMap_cons, List.set_cons_succ, Nat.mul_succ]
    have htake : (f x ++ xs.flatMap f).take (b * i + b) = f x ++ (xs.flatMap f).take (b * i) := by
      rw [List.take_append, hfx,
        List.take_of_length_le (Nat.le_trans (Nat.le_of_eq hfx) (Nat.le_add_left b (b * i))),
        Nat.add_sub_cancel]
    have hdrop : (f x ++ xs.flatMap f).drop (b * i + b + b) =
        (xs.flatMap f).drop (b * i + b) := by
      rw [Nat.add_comm (b * i + b) b, ← List.drop_drop,
        List.drop_append_of_le_length (Nat.le_of_eq hfx.symm),
        List.drop_of_length_le (Nat.le_of_eq hfx), List.nil_append]
    rw [htake, hdrop]
    simp only [List.append_assoc]
    rw [← List.append_assoc ((xs.flatMap f).take (b * i)),
      flatMap_replace_elem f b hf xs i hi' v]

theorem c0Arr_replace_elem {α : Type} (elemBytes n : Nat)
    (elemToBytes : α → List UInt8) (hElem : ∀ x, (elemToBytes x).length = elemBytes)
    (xs : C0Arr α n) (i : Nat) (hi : i < n) (v : α) :
    (c0ArrToBytes elemToBytes xs).take (elemBytes * i) ++ elemToBytes v ++
        (c0ArrToBytes elemToBytes xs).drop (elemBytes * i + elemBytes) =
      c0ArrToBytes elemToBytes (xs.set i v) :=
  flatMap_replace_elem elemToBytes elemBytes hElem xs.toList i (xs.length_toList.symm ▸ hi) v

theorem c0Arr_replace_elem_zero {α : Type} (elemBytes n : Nat)
    (elemToBytes : α → List UInt8) (hElem : ∀ x, (elemToBytes x).length = elemBytes)
    (xs : C0Arr α n) (hpos : 0 < n) (v : α) :
    elemToBytes v ++ (c0ArrToBytes elemToBytes xs).drop elemBytes =
      c0ArrToBytes elemToBytes (xs.set 0 v) := by
  have h := c0Arr_replace_elem elemBytes n elemToBytes hElem xs 0 hpos v
  rwa [Nat.mul_zero, Nat.zero_add, List.take_zero, List.nil_append] at h

/-! ### Exact `bytes ↔ array` Equational Bridges for `C0Arr` (repack-compatible via `=`) -/

private theorem bytesOf_bits_eq_c0Arr {b w n : Nat} (hb : (Ty.bits w).bytes = b)
    (hw : w = 8 * b) (xs : C0Arr (BitVec w) n) :
    bytesOf (t := .bits w) xs.toList =
      c0ArrToBytes (fun v : BitVec w => Int.toBytes b v.toInt) xs := by
  subst hw
  unfold bytesOf c0ArrToBytes
  apply flatMap_congr_mem
  intro v _
  dsimp only [toBits]
  rw [hb, BitVec.setWidth_eq]

theorem bytes_c0Arr_bits_eq_array {b w n : Nat} (hb : (Ty.bits w).bytes = b)
    (hw : w = 8 * b) (a : BitVec 64) (xs : C0Arr (BitVec w) n) (hfit : b * n ≤ 2 ^ 64) :
    bytes a (c0ArrToBytes (c0ScalarToBytes b w) xs) =
      array (t := .bits w) a xs.toList := by
  have hfit' : (Ty.bits w).bytes * xs.toList.length ≤ 2 ^ 64 := by
    rw [hb, xs.length_toList]; exact hfit
  rw [show c0ScalarToBytes b w = (fun v : BitVec w => Int.toBytes b v.toInt) from rfl,
    ← bytesOf_bits_eq_c0Arr hb hw xs]
  funext m
  apply propext
  constructor
  · intro hm
    unfold bytes at hm
    rw [hm.symm]
    exact array_bytes (t := .bits w) a xs.toList hfit'
  · intro hm
    exact (array_eq_bytesOf (t := .bits w) a xs.toList hfit' hm).symm

theorem bytes_c0Arr_i8_eq_array {n : Nat} (a : BitVec 64) (xs : C0Arr (BitVec 8) n)
    (hfit : 1 * n ≤ 2 ^ 64) :
    bytes a (c0ArrToBytes (c0ScalarToBytes 1 8) xs) =
      array (t := i8) a xs.toList :=
  bytes_c0Arr_bits_eq_array rfl rfl a xs hfit

theorem bytes_c0Arr_i16_eq_array {n : Nat} (a : BitVec 64) (xs : C0Arr (BitVec 16) n)
    (hfit : 2 * n ≤ 2 ^ 64) :
    bytes a (c0ArrToBytes (c0ScalarToBytes 2 16) xs) =
      array (t := i16) a xs.toList :=
  bytes_c0Arr_bits_eq_array rfl rfl a xs hfit

theorem bytes_c0Arr_i32_eq_array {n : Nat} (a : BitVec 64) (xs : C0Arr (BitVec 32) n)
    (hfit : 4 * n ≤ 2 ^ 64) :
    bytes a (c0ArrToBytes (c0ScalarToBytes 4 32) xs) =
      array (t := i32) a xs.toList :=
  bytes_c0Arr_bits_eq_array rfl rfl a xs hfit

theorem bytes_c0Arr_i64_eq_array64 {n : Nat} (a : BitVec 64) (xs : C0Arr (BitVec 64) n)
    (hfit : 8 * n ≤ 2 ^ 64) :
    bytes a (c0ArrToBytes (c0ScalarToBytes 8 64) xs) =
      array64 a xs.toList := by
  rw [bytes_c0Arr_bits_eq_array (b := 8) (w := 64) rfl rfl a xs hfit, array64_eq_array]

/-! ## 2. Packed Bitfield Storage-Unit Projections (`c0BfGet` / `c0BfSet`) -/

/-- Extract `w`-bit unsigned bitfield at bit offset `bitOff` from storage `u : BitVec uBits`. -/
def c0BfGet {uBits : Nat} (bitOff w : Nat) (u : BitVec uBits) : BitVec w :=
  (u >>> bitOff).setWidth w

/-- Update `w`-bit bitfield at bit offset `bitOff` in `u : BitVec uBits` with `v : BitVec w`. -/
def c0BfSet {uBits : Nat} (bitOff w : Nat) (u : BitVec uBits) (v : BitVec w) : BitVec uBits :=
  let mask : BitVec uBits := (BitVec.allOnes w).setWidth uBits <<< bitOff
  (u &&& ~~~mask) ||| (v.setWidth uBits <<< bitOff)

private theorem c0BfSet_getLsbD {uBits : Nat} (bitOff w : Nat) (u : BitVec uBits)
    (v : BitVec w) {k : Nat} (hk : k < uBits) :
    (c0BfSet bitOff w u v).getLsbD k =
      if bitOff ≤ k ∧ k - bitOff < w then v.getLsbD (k - bitOff) else u.getLsbD k := by
  simp only [c0BfSet, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hk,
    decide_true, Bool.true_and]
  by_cases h1 : k < bitOff
  · have hnot : ¬(bitOff ≤ k ∧ k - bitOff < w) := fun h => Nat.not_le_of_lt h1 h.1
    rw [decide_eq_true h1, Bool.not_true, Bool.false_and, Bool.false_and, Bool.not_false,
      Bool.and_true, Bool.or_false]
    simp only [hnot, ↓reduceIte]
  · have hge : bitOff ≤ k := Nat.le_of_not_lt h1
    have hsubU : k - bitOff < uBits := Nat.lt_of_le_of_lt (Nat.sub_le k bitOff) hk
    rw [decide_eq_false h1, Bool.not_false, Bool.true_and, decide_eq_true hsubU, Bool.true_and]
    by_cases h2 : k - bitOff < w
    · rw [decide_eq_true h2, Bool.not_true, Bool.and_false, Bool.false_or, Bool.true_and,
        Bool.true_and]
      simp only [hge, h2, and_self, ↓reduceIte]
    · have hnot : ¬(bitOff ≤ k ∧ k - bitOff < w) := fun h => h2 h.2
      rw [decide_eq_false h2, Bool.not_false, Bool.and_true,
        BitVec.getLsbD_of_ge v _ (Nat.le_of_not_lt h2), Bool.and_false, Bool.and_false,
        Bool.or_false]
      simp only [hnot, ↓reduceIte]

theorem c0BfGet_c0BfSet_same {uBits : Nat} (bitOff w : Nat) (h : bitOff + w ≤ uBits)
    (u : BitVec uBits) (v : BitVec w) :
    c0BfGet bitOff w (c0BfSet bitOff w u v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hiU : bitOff + i < uBits := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi bitOff) h
  rw [c0BfGet, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
    BitVec.getLsbD_ushiftRight, c0BfSet_getLsbD bitOff w u v hiU]
  simp only [Nat.add_sub_cancel_left, Nat.le_add_right, hi, and_self, ↓reduceIte]

@[simp, grind =] theorem c0BfGet_c0BfSet_same_decide {uBits bitOff w : Nat}
    (u : BitVec uBits) (v : BitVec w)
    (h : autoParam (decide (bitOff + w ≤ uBits) = true) C0Arr.get_set_eq_decide._auto_1) :
    c0BfGet bitOff w (c0BfSet bitOff w u v) = v :=
  c0BfGet_c0BfSet_same bitOff w (of_decide_eq_true h) u v

theorem c0BfGet_c0BfSet_disjoint {uBits : Nat} (b1 w1 b2 w2 : Nat)
    (hdisj : b1 + w1 ≤ b2 ∨ b2 + w2 ≤ b1) (h2 : b2 + w2 ≤ uBits)
    (u : BitVec uBits) (v : BitVec w1) :
    c0BfGet b2 w2 (c0BfSet b1 w1 u v) = c0BfGet b2 w2 u := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hiU : b2 + i < uBits := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi b2) h2
  have hnot : ¬(b1 ≤ b2 + i ∧ b2 + i - b1 < w1) := by
    intro ⟨hge, hlt⟩
    rcases hdisj with hle | hge2
    · exact Nat.not_lt_of_ge (Nat.le_sub_of_add_le' (Nat.le_trans hle (Nat.le_add_right b2 i))) hlt
    · exact Nat.not_lt_of_ge hge (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi b2) hge2)
  rw [c0BfGet, c0BfGet, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
    decide_eq_true hi, Bool.true_and, Bool.true_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
    c0BfSet_getLsbD b1 w1 u v hiU]
  simp only [hnot, ↓reduceIte]

@[simp] theorem c0BfGet_c0BfSet_of_disjoint {uBits b1 w1 b2 w2 : Nat}
    (u : BitVec uBits) (v : BitVec w1)
    (h : autoParam (decide ((b1 + w1 ≤ b2 ∨ b2 + w2 ≤ b1) ∧ b2 + w2 ≤ uBits) = true)
      C0Arr.get_set_eq_decide._auto_1) :
    c0BfGet b2 w2 (c0BfSet b1 w1 u v) = c0BfGet b2 w2 u := by
  have ⟨hd, hb⟩ := of_decide_eq_true h
  exact c0BfGet_c0BfSet_disjoint b1 w1 b2 w2 hd hb u v

theorem c0BfSet_c0BfSet_same {uBits : Nat} (bitOff w : Nat)
    (u : BitVec uBits) (v1 v2 : BitVec w) :
    c0BfSet bitOff w (c0BfSet bitOff w u v1) v2 = c0BfSet bitOff w u v2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [c0BfSet_getLsbD bitOff w _ v2 hi, c0BfSet_getLsbD bitOff w u v1 hi,
    c0BfSet_getLsbD bitOff w u v2 hi]
  split <;> rfl

/-! ### C0 Bitfield Lowering Shift/Mask Bridges -/

private theorem getLsbD_ofNat_mask {uBits w i : Nat} (_hw : w ≤ uBits) (hi : i < uBits) :
    (BitVec.ofNat uBits ((1 <<< w) - 1)).getLsbD i = decide (i < w) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
    Nat.testBit_two_pow_sub_one]

theorem c0Bf_extract_zero {uBits w : Nat} (hw : w ≤ uBits) (u : BitVec uBits) :
    u &&& BitVec.ofNat uBits ((1 <<< w) - 1) = (c0BfGet 0 w u).setWidth uBits := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [c0BfGet, BitVec.ushiftRight_zero, BitVec.getLsbD_and, getLsbD_ofNat_mask hw hi,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
    Bool.and_comm]

theorem c0Bf_extract_shr {uBits bitOff w : Nat} (hbw : bitOff + w ≤ uBits)
    (hbPow : bitOff < 2 ^ uBits) (u : BitVec uBits) :
    (u >>> BitVec.ofNat uBits bitOff) &&& BitVec.ofNat uBits ((1 <<< w) - 1) =
      (c0BfGet bitOff w u).setWidth uBits := by
  have hsh : (BitVec.ofNat uBits bitOff).toNat = bitOff := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbPow]
  rw [BitVec.ushiftRight_eq', hsh]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hw : w ≤ uBits := Nat.le_trans (Nat.le_add_left w bitOff) hbw
  rw [c0BfGet, BitVec.getLsbD_and, getLsbD_ofNat_mask hw hi, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, decide_eq_true hi, Bool.true_and,
    Bool.and_comm]

/-! ## 3. Little-Endian Byte-Overlay Slice & Replace Lemmas (`c0Overlay*`) -/

/-- Extract `w` bytes at byte offset `off` from `raw : BitVec (8 * totalBytes)`. -/
def c0OverlayGetBv (totalBytes off w : Nat) (raw : BitVec (8 * totalBytes)) : BitVec (8 * w) :=
  c0BfGet (8 * off) (8 * w) raw

/-- Write `w` bytes `v` at byte offset `off` inside `raw : BitVec (8 * totalBytes)`. -/
def c0OverlaySetBv (totalBytes off w : Nat) (raw : BitVec (8 * totalBytes))
    (v : BitVec (8 * w)) : BitVec (8 * totalBytes) :=
  c0BfSet (8 * off) (8 * w) raw v

@[simp, grind =] theorem c0OverlayGetBv_eq (totalBytes off w : Nat)
    (raw : BitVec (8 * totalBytes)) :
    c0OverlayGetBv totalBytes off w raw = c0BfGet (8 * off) (8 * w) raw := rfl

@[simp, grind =] theorem c0OverlaySetBv_eq (totalBytes off w : Nat)
    (raw : BitVec (8 * totalBytes)) (v : BitVec (8 * w)) :
    c0OverlaySetBv totalBytes off w raw v = c0BfSet (8 * off) (8 * w) raw v := rfl

private theorem nat_toBytes_eq_int_toBytes :
    ∀ (k n : Nat), Int.toBytes k (n : Int) = Nat.toBytes k n
  | 0, _ => rfl
  | k + 1, n => by
    simp only [Int.toBytes, Nat.toBytes, Int.take, Nat.take]
    have hmod : ((n : Int) % (2 : Int) ^ 8).toNat = n % 2 ^ 8 := by
      change ((n : Int) % ((2 ^ 8 : Nat) : Int)).toNat = n % 2 ^ 8
      rw [← Int.natCast_emod, Int.toNat_natCast]
    have hdiv : (n : Int) / 256 = ((n / 256 : Nat) : Int) := (Int.natCast_ediv n 256).symm
    rw [hmod, hdiv, nat_toBytes_eq_int_toBytes k (n / 256)]

private theorem nat_toBytes_take (b : Nat) :
    ∀ (a n : Nat), (Nat.toBytes (a + b) n).take a = Nat.toBytes a n
  | 0, _ => rfl
  | a + 1, n => by
    rw [Nat.succ_add]
    simp only [Nat.toBytes, List.take_succ_cons, nat_toBytes_take b a (n / 256)]

private theorem nat_toBytes_drop (b : Nat) :
    ∀ (a n : Nat), (Nat.toBytes (a + b) n).drop a = Nat.toBytes b (n / 256 ^ a)
  | 0, n => by rw [Nat.zero_add, List.drop_zero, Nat.pow_zero, Nat.div_one]
  | a + 1, n => by
    rw [Nat.succ_add]
    simp only [Nat.toBytes, List.drop_succ_cons, nat_toBytes_drop b a (n / 256),
      Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256 (256 ^ a)]

private theorem int_toBytes_bv_toInt_eq_nat {k : Nat} {w : Nat} (hw : w = 8 * k) (v : BitVec w) :
    Int.toBytes k v.toInt = Nat.toBytes k v.toNat := by
  subst hw
  rw [← nat_toBytes_eq_int_toBytes, ← Int.toBytes_emod, ← Int.toBytes_emod (x := (v.toNat : Int))]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  cases v.msb
  · rfl
  · simp only [↓reduceIte]
    rw [Int.natCast_pow]
    exact Int.sub_emod_right _ _

private theorem nat_toBytes_mod :
    ∀ (k a b : Nat), a % 256 ^ k = b % 256 ^ k → Nat.toBytes k a = Nat.toBytes k b
  | 0, _, _, _ => rfl
  | k + 1, a, b, h => by
    simp only [Nat.toBytes, Nat.take]
    have h8 : a % 256 = b % 256 := by
      have h1 : a % 256 ^ (k + 1) % 256 = b % 256 ^ (k + 1) % 256 := congrArg (· % 256) h
      have hdvd : 256 ∣ 256 ^ (k + 1) := ⟨256 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      rwa [Nat.mod_mod_of_dvd a hdvd, Nat.mod_mod_of_dvd b hdvd] at h1
    have hdiv : (a / 256) % 256 ^ k = (b / 256) % 256 ^ k := by
      have hpow : 256 ^ (k + 1) = 256 * 256 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow] at h
      have hpos : 0 < 256 := Nat.zero_lt_succ 255
      have hdiv_mod (x : Nat) : (x / 256) % 256 ^ k = (x % (256 * 256 ^ k)) / 256 := by
        have hx := (Nat.div_add_mod x (256 * 256 ^ k)).symm
        let q := x / (256 * 256 ^ k)
        let r := x % (256 * 256 ^ k)
        have hlt : r < 256 * 256 ^ k :=
          Nat.mod_lt x (Nat.mul_pos hpos (Nat.pow_pos hpos))
        have hsplit : x / 256 = 256 ^ k * q + r / 256 := by
          conv => lhs; rw [show x = 256 * (256 ^ k * q) + r by rw [← Nat.mul_assoc]; exact hx]
          rw [Nat.mul_add_div hpos]
        rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hlt)]
      rw [hdiv_mod a, hdiv_mod b, h]
    rw [show 2 ^ 8 = 256 from rfl, h8, nat_toBytes_mod k (a / 256) (b / 256) hdiv]

theorem c0Overlay_slice (totalBytes off w : Nat) (h : off + w ≤ totalBytes)
    (raw : BitVec (8 * totalBytes)) :
    ((Int.toBytes totalBytes raw.toInt).drop off).take w =
      Int.toBytes w (c0OverlayGetBv totalBytes off w raw).toInt := by
  rw [int_toBytes_bv_toInt_eq_nat rfl raw,
    int_toBytes_bv_toInt_eq_nat rfl (c0OverlayGetBv totalBytes off w raw)]
  have htot : totalBytes = off + (w + (totalBytes - (off + w))) := by
    rw [← Nat.add_assoc, Nat.add_sub_of_le h]
  conv => lhs; arg 2; arg 2; arg 1; rw [htot]
  rw [nat_toBytes_drop (w + (totalBytes - (off + w))) off raw.toNat,
    nat_toBytes_take (totalBytes - (off + w)) w]
  apply nat_toBytes_mod
  have hp256 : ∀ m : Nat, 256 ^ m = 2 ^ (8 * m) := fun m => by
    rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]
  rw [hp256 off, hp256 w]
  simp only [c0OverlayGetBv, c0BfGet, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.mod_mod]

theorem c0Overlay_take (totalBytes w : Nat) (h : w ≤ totalBytes)
    (raw : BitVec (8 * totalBytes)) :
    (Int.toBytes totalBytes raw.toInt).take w =
      Int.toBytes w (c0OverlayGetBv totalBytes 0 w raw).toInt := by
  have h0 : 0 + w ≤ totalBytes := by rw [Nat.zero_add]; exact h
  have hs := c0Overlay_slice totalBytes 0 w h0 raw
  rwa [List.drop_zero] at hs

private theorem getElem_toBytes_bv {k : Nat} (v : BitVec (8 * k)) {j : Nat} (hj : j < k) :
    (Int.toBytes k v.toInt)[j]'(by rw [Int.toBytes_length]; exact hj) =
      UInt8.ofBitVec ((v >>> (8 * j)).setWidth 8) := by
  have h1 := c0Overlay_slice k j 1 hj v
  have hdt : ((Int.toBytes k v.toInt).drop j).take 1 =
      [(Int.toBytes k v.toInt)[j]'(by rw [Int.toBytes_length]; exact hj)] := by
    have hj' : j < (Int.toBytes k v.toInt).length := by rw [Int.toBytes_length]; exact hj
    rw [List.drop_eq_getElem_cons hj']
    rfl
  rw [hdt] at h1
  have hrhs : Int.toBytes 1 (c0OverlayGetBv k j 1 v).toInt =
      [UInt8.ofBitVec ((v >>> (8 * j)).setWidth 8)] := by
    rw [int_toBytes_bv_toInt_eq_nat rfl (c0OverlayGetBv k j 1 v)]
    simp only [Nat.toBytes, Nat.take, c0OverlayGetBv, c0BfGet]
    have hlt : ((v >>> (8 * j)).setWidth 8).toNat < 2 ^ 8 :=
      ((v >>> (8 * j)).setWidth 8).isLt
    rw [Nat.mod_eq_of_lt hlt]
    exact congrArg (· :: []) UInt8.ofNat_toNat
  rw [hrhs] at h1
  exact (List.cons.inj h1).1

private theorem mul8_add_lt {a b c : Nat} (hab : a < c) (hb : b < 8) : 8 * a + b < 8 * c := by
  have h1 : 8 * a + b < 8 * a + 8 := Nat.add_lt_add_left hb (8 * a)
  have h2 : 8 * a + 8 ≤ 8 * c := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 8 hab
  exact Nat.lt_of_lt_of_le h1 h2

private theorem shift8_eq_byte {n off w j : Nat} (_h : off + w ≤ n) (hj : j < n)
    (raw : BitVec (8 * n)) (v : BitVec (8 * w)) :
    ((c0OverlaySetBv n off w raw v) >>> (8 * j)).setWidth 8 =
      if j < off then (raw >>> (8 * j)).setWidth 8
      else if j < off + w then (v >>> (8 * (j - off))).setWidth 8
      else (raw >>> (8 * j)).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hjb : 8 * j + b < 8 * n := mul8_add_lt hj hb
  rw [BitVec.getLsbD_setWidth, decide_eq_true hb, Bool.true_and, BitVec.getLsbD_ushiftRight,
    c0OverlaySetBv, c0BfSet_getLsbD (8 * off) (8 * w) raw v hjb]
  by_cases h1 : j < off
  · have hlt : 8 * j + b < 8 * off := mul8_add_lt h1 hb
    have hnot : ¬(8 * off ≤ 8 * j + b ∧ 8 * j + b - 8 * off < 8 * w) :=
      fun h => Nat.not_le_of_lt hlt h.1
    simp only [h1, hnot, ↓reduceIte]
    rw [BitVec.getLsbD_setWidth, decide_eq_true hb, Bool.true_and, BitVec.getLsbD_ushiftRight]
  · have hge : off ≤ j := Nat.le_of_not_lt h1
    have hge8 : 8 * off ≤ 8 * j + b :=
      Nat.le_trans (Nat.mul_le_mul_left 8 hge) (Nat.le_add_right _ b)
    have harith : 8 * j + b - 8 * off = 8 * (j - off) + b := by
      rw [Nat.add_comm (8 * j) b, Nat.add_sub_assoc (Nat.mul_le_mul_left 8 hge),
        ← Nat.mul_sub_left_distrib, Nat.add_comm]
    by_cases h2 : j < off + w
    · have hsub : j - off < w := Nat.sub_lt_left_of_lt_add hge h2
      have hsub8 : 8 * j + b - 8 * off < 8 * w := harith ▸ mul8_add_lt hsub hb
      simp only [h1, h2, hge8, hsub8, and_self, ↓reduceIte]
      rw [harith, BitVec.getLsbD_setWidth, decide_eq_true hb, Bool.true_and,
        BitVec.getLsbD_ushiftRight]
    · have hgeW : w ≤ j - off := Nat.le_sub_of_add_le' (Nat.le_of_not_lt h2)
      have hge8W : 8 * w ≤ 8 * j + b - 8 * off := by
        rw [harith]
        exact Nat.le_trans (Nat.mul_le_mul_left 8 hgeW) (Nat.le_add_right _ b)
      have hnot : ¬(8 * off ≤ 8 * j + b ∧ 8 * j + b - 8 * off < 8 * w) :=
        fun h => Nat.not_lt_of_ge hge8W h.2
      simp only [h1, h2, hnot, ↓reduceIte]
      rw [BitVec.getLsbD_setWidth, decide_eq_true hb, Bool.true_and, BitVec.getLsbD_ushiftRight]

theorem c0Overlay_replace (totalBytes off w : Nat) (h : off + w ≤ totalBytes)
    (raw : BitVec (8 * totalBytes)) (v : BitVec (8 * w)) :
    (Int.toBytes totalBytes raw.toInt).take off ++ Int.toBytes w v.toInt ++
        (Int.toBytes totalBytes raw.toInt).drop (off + w) =
      Int.toBytes totalBytes (c0OverlaySetBv totalBytes off w raw v).toInt := by
  have hoff : off ≤ totalBytes := Nat.le_trans (Nat.le_add_right off w) h
  have hpreLen : ((Int.toBytes totalBytes raw.toInt).take off).length = off := by
    rw [List.length_take, Int.toBytes_length, Nat.min_eq_left hoff]
  have hmidLen : ((Int.toBytes totalBytes raw.toInt).take off ++ Int.toBytes w v.toInt).length =
      off + w := by
    rw [List.length_append, hpreLen, Int.toBytes_length]
  have hlenL : ((Int.toBytes totalBytes raw.toInt).take off ++ Int.toBytes w v.toInt ++
      (Int.toBytes totalBytes raw.toInt).drop (off + w)).length = totalBytes := by
    rw [List.length_append, hmidLen, List.length_drop, Int.toBytes_length, Nat.add_sub_of_le h]
  apply List.ext_getElem
  · rw [hlenL, Int.toBytes_length]
  · intro j _ hj2
    have hj : j < totalBytes := by rw [Int.toBytes_length] at hj2; exact hj2
    rw [getElem_toBytes_bv (c0OverlaySetBv totalBytes off w raw v) hj,
      shift8_eq_byte h hj raw v]
    by_cases h1 : j < off
    · have h1m : j < off + w := Nat.lt_of_lt_of_le h1 (Nat.le_add_right off w)
      simp only [h1, ↓reduceIte]
      rw [List.getElem_append_left (hmidLen.symm ▸ h1m),
        List.getElem_append_left (hpreLen.symm ▸ h1),
        List.getElem_take, getElem_toBytes_bv raw hj]
    · have hge1 : off ≤ j := Nat.le_of_not_lt h1
      by_cases h2 : j < off + w
      · simp only [h1, h2, ↓reduceIte]
        rw [List.getElem_append_left (hmidLen.symm ▸ h2),
          List.getElem_append_right (hpreLen.symm ▸ hge1)]
        simp only [hpreLen]
        exact getElem_toBytes_bv v (Nat.sub_lt_left_of_lt_add hge1 h2)
      · have hge2 : off + w ≤ j := Nat.le_of_not_lt h2
        simp only [h1, h2, ↓reduceIte]
        rw [List.getElem_append_right (hmidLen.symm ▸ hge2)]
        simp only [hmidLen, List.getElem_drop, Nat.add_sub_of_le hge2]
        exact getElem_toBytes_bv raw hj

theorem c0Overlay_prefix_replace (totalBytes w : Nat) (h : w ≤ totalBytes)
    (raw : BitVec (8 * totalBytes)) (v : BitVec (8 * w)) :
    Int.toBytes w v.toInt ++ (Int.toBytes totalBytes raw.toInt).drop w =
      Int.toBytes totalBytes (c0OverlaySetBv totalBytes 0 w raw v).toInt := by
  have h0 : 0 + w ≤ totalBytes := by rw [Nat.zero_add]; exact h
  have hr := c0Overlay_replace totalBytes 0 w h0 raw v
  rwa [List.take_zero, List.nil_append, Nat.zero_add] at hr

end LeanQbe.T.FC
