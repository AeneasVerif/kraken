/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Rep.Core
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Representation-Polymorphic Contiguous Arrays & `C0Arr` Bridges (`Logic.Rep.Array`)

Zero-meta representation-polymorphic array predicate `arrayBy R base xs` and pure kernel lemmas:
* Structural separation laws (`append`, `append_singleton`, `take_drop`, `pop_last`, `focus`,
  `set`, `slice`, `slice_replace`, `mono`, `eq_of_eq_elem`).
* Exact definitional/equational bridges to `array` and `array64` (`arrayBy_scalar_eq`,
  `arrayBy_u{8,16,32}_eq`, `arrayBy_u64_eq_array64`, `arrayBy_bool_eq`).
* Byte-bijective `BytesRep` bridges (`arrayBy_eq_bytes`, `bytes_c0Arr_eq_arrayBy`,
  `arrayBy_to_region`, `region_to_arrayBy`) handling scalars, structs, and nested `C0Arr`s.
* Stride, index division/modulo, pointer alignment, and `Rep.Fits` arithmetic helpers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Rep

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

/-! ## 1. Representation-Polymorphic Contiguous Array Predicate -/

@[expose] public section

/-- Contiguous array of `xs : List α` at `base` with element stride `R.size`. -/
def arrayBy {α : Type} (R : Rep α) (base : BitVec 64) : List α → Mem 64 → Prop
  | []      => emp
  | x :: xs => R.atPtr base x ⋆ arrayBy R (base + BitVec.ofNat 64 R.size) xs

end

/-! ## 2. Structural `arrayBy` Algebra -/

public section

@[simp] theorem arrayBy_nil {α : Type} (R : Rep α) (base : BitVec 64) :
    arrayBy R base [] = emp :=
  rfl

@[simp] theorem arrayBy_cons {α : Type} (R : Rep α) (base : BitVec 64) (x : α) (xs : List α) :
    arrayBy R base (x :: xs) = (R.atPtr base x ⋆ arrayBy R (base + BitVec.ofNat 64 R.size) xs) :=
  rfl

theorem arrayBy_singleton {α : Type} (R : Rep α) (base : BitVec 64) (x : α) :
    arrayBy R base [x] = R.atPtr base x := by
  simp [sep_emp]

theorem arrayBy_append {α : Type} (R : Rep α) (base : BitVec 64) (xs ys : List α) :
    arrayBy R base (xs ++ ys) =
      (arrayBy R base xs ⋆ arrayBy R (base + BitVec.ofNat 64 (R.size * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, arrayBy_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      emp_sep]
  | cons x xs ih =>
    rw [List.cons_append, arrayBy_cons, arrayBy_cons, ih, sep_assoc, BitVec.add_assoc,
      List.length_cons, Nat.mul_succ, Nat.add_comm (R.size * xs.length) R.size, BitVec.ofNat_add]

theorem arrayBy_append_singleton {α : Type} (R : Rep α) (base : BitVec 64)
    (xs : List α) (x : α) :
    arrayBy R base (xs ++ [x]) =
      (arrayBy R base xs ⋆ R.atPtr (base + BitVec.ofNat 64 (R.size * xs.length)) x) := by
  rw [arrayBy_append, arrayBy_singleton]

theorem arrayBy_take_drop {α : Type} (R : Rep α) (base : BitVec 64) (xs : List α) (k : Nat) :
    arrayBy R base xs =
      (arrayBy R base (xs.take k) ⋆
        arrayBy R (base + BitVec.ofNat 64 (R.size * (xs.take k).length)) (xs.drop k)) := by
  conv => lhs; rw [← List.take_append_drop k xs]
  exact arrayBy_append R base (xs.take k) (xs.drop k)

private theorem list_dropLast_append_getLast {α : Type} :
    ∀ (xs : List α) (hne : xs ≠ []), xs.dropLast ++ [xs.getLast hne] = xs
  | [], hne => absurd rfl hne
  | [_], _ => rfl
  | x :: y :: xs, _ => by
    have hne' : y :: xs ≠ [] := List.cons_ne_nil y xs
    change x :: (y :: xs).dropLast ++ [(y :: xs).getLast hne'] = x :: y :: xs
    rw [List.cons_append, list_dropLast_append_getLast (y :: xs) hne']

private theorem list_length_dropLast {α : Type} :
    ∀ xs : List α, xs.dropLast.length = xs.length - 1
  | [] => rfl
  | [_] => rfl
  | x :: y :: xs => by
    change (x :: (y :: xs).dropLast).length = (y :: xs).length
    rw [List.length_cons, list_length_dropLast (y :: xs), List.length_cons]
    omega

theorem arrayBy_pop_last {α : Type} (R : Rep α) (base : BitVec 64) {xs : List α}
    (hne : xs ≠ []) :
    arrayBy R base xs =
      (arrayBy R base xs.dropLast ⋆
        R.atPtr (base + BitVec.ofNat 64 (R.size * (xs.length - 1))) (xs.getLast hne)) := by
  conv => lhs; rw [← list_dropLast_append_getLast xs hne]
  rw [arrayBy_append_singleton, list_length_dropLast]

theorem arrayBy_mono {α : Type} {R₁ R₂ : Rep α} (hsz : R₁.size = R₂.size)
    (hat : ∀ p a m, R₁.atPtr p a m → R₂.atPtr p a m)
    {base : BitVec 64} {xs : List α} {m : Mem 64}
    (hm : arrayBy R₁ base xs m) : arrayBy R₂ base xs m := by
  induction xs generalizing base m with
  | nil => exact hm
  | cons x xs ih =>
    rw [arrayBy_cons] at hm ⊢
    exact sep_mono2 (fun m₁ => hat base x m₁) (fun _ h => hsz ▸ ih h) m hm

theorem arrayBy_eq_of_eq_elem {α : Type} {R₁ R₂ : Rep α} (hsz : R₁.size = R₂.size)
    (hat : ∀ p a, R₁.atPtr p a = R₂.atPtr p a) (base : BitVec 64) (xs : List α) :
    arrayBy R₁ base xs = arrayBy R₂ base xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    rw [arrayBy_cons, arrayBy_cons, hat base x, hsz, ih]

theorem arrayBy_focus {α : Type} (R : Rep α) (base : BitVec 64) (xs : List α)
    {k : Nat} (hk : k < xs.length) :
    arrayBy R base xs =
      (R.atPtr (base + BitVec.ofNat 64 (R.size * k)) xs[k] ⋆
        (arrayBy R base (xs.take k) ⋆
          arrayBy R (base + BitVec.ofNat 64 (R.size * k + R.size)) (xs.drop (k + 1)))) := by
  conv => lhs; rw [← List.take_append_drop k xs, List.drop_eq_getElem_cons hk]
  rw [arrayBy_append, arrayBy_cons, List.length_take_of_le (Nat.le_of_lt hk), sep_comm_l,
    BitVec.add_assoc, ← BitVec.ofNat_add]

theorem arrayBy_set {α : Type} (R : Rep α) (base : BitVec 64) (xs : List α)
    {k : Nat} (hk : k < xs.length) (v : α) :
    arrayBy R base (xs.set k v) =
      (R.atPtr (base + BitVec.ofNat 64 (R.size * k)) v ⋆
        (arrayBy R base (xs.take k) ⋆
          arrayBy R (base + BitVec.ofNat 64 (R.size * k + R.size)) (xs.drop (k + 1)))) := by
  simp only [List.set_eq_take_append_cons_drop, hk, ↓reduceIte]
  rw [arrayBy_append, arrayBy_cons, List.length_take_of_le (Nat.le_of_lt hk), sep_comm_l,
    BitVec.add_assoc, ← BitVec.ofNat_add]

theorem arrayBy_slice_replace {α : Type} (R : Rep α) (base : BitVec 64)
    (xs ys : List α) (k len : Nat) (hk : k + len ≤ xs.length) (hy : ys.length = len) :
    arrayBy R base (xs.take k ++ ys ++ xs.drop (k + len)) =
      (arrayBy R (base + BitVec.ofNat 64 (R.size * k)) ys ⋆
        (arrayBy R base (xs.take k) ⋆
          arrayBy R (base + BitVec.ofNat 64 (R.size * (k + len))) (xs.drop (k + len)))) := by
  have hlen1 : (xs.take k).length = k := List.length_take_of_le (by omega)
  rw [List.append_assoc, arrayBy_append, arrayBy_append, hlen1, hy,
    ← sep_assoc, sep_comm (arrayBy R base (xs.take k)), sep_assoc,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

theorem arrayBy_slice {α : Type} (R : Rep α) (base : BitVec 64)
    (xs : List α) (k len : Nat) (hk : k + len ≤ xs.length) :
    arrayBy R base xs =
      (arrayBy R (base + BitVec.ofNat 64 (R.size * k)) ((xs.drop k).take len) ⋆
        (arrayBy R base (xs.take k) ⋆
          arrayBy R (base + BitVec.ofNat 64 (R.size * (k + len))) (xs.drop (k + len)))) := by
  have hsplit : xs = xs.take k ++ (xs.drop k).take len ++ xs.drop (k + len) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hlen : ((xs.drop k).take len).length = len := by
    rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  conv => lhs; rw [hsplit]
  exact arrayBy_slice_replace R base xs ((xs.drop k).take len) k len hk hlen

/-! ## 3. Bridges to Typed `array` and `array64` -/

theorem arrayBy_scalar_eq (t : Ty) (h : t.size = 8 * t.bytes) (hpos : 0 < t.bytes)
    (a : BitVec 64) (xs : List (Val t)) :
    arrayBy (BytesRep.scalar t h hpos).toRep a xs = array (t := t) a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [arrayBy_cons, array_cons, ← ih]
    rfl

@[simp] theorem arrayBy_u8_eq (a : BitVec 64) (xs : List (BitVec 8)) :
    arrayBy Rep.u8 a xs = array (t := i8) a xs :=
  arrayBy_scalar_eq i8 rfl (by decide) a xs

@[simp] theorem arrayBy_u16_eq (a : BitVec 64) (xs : List (BitVec 16)) :
    arrayBy Rep.u16 a xs = array (t := i16) a xs :=
  arrayBy_scalar_eq i16 rfl (by decide) a xs

@[simp] theorem arrayBy_u32_eq (a : BitVec 64) (xs : List (BitVec 32)) :
    arrayBy Rep.u32 a xs = array (t := i32) a xs :=
  arrayBy_scalar_eq i32 rfl (by decide) a xs

@[simp] theorem arrayBy_u64_eq_array64 (a : BitVec 64) (xs : List (BitVec 64)) :
    arrayBy Rep.u64 a xs = array64 a xs :=
  (arrayBy_scalar_eq i64 rfl (by decide) a xs).trans (array64_eq_array a xs).symm

@[simp] theorem arrayBy_ptr_eq_array64 (a : BitVec 64) (xs : List (BitVec 64)) :
    arrayBy Rep.ptr a xs = array64 a xs :=
  arrayBy_u64_eq_array64 a xs

@[simp] theorem arrayBy_f32_eq (a : BitVec 64) (xs : List (BitVec 32)) :
    arrayBy Rep.f32 a xs = array (t := LeanQbe.T.f32) a xs :=
  arrayBy_scalar_eq LeanQbe.T.f32 rfl (by decide) a xs

@[simp] theorem arrayBy_f64_eq (a : BitVec 64) (xs : List (BitVec 64)) :
    arrayBy Rep.f64 a xs = array (t := LeanQbe.T.f64) a xs :=
  arrayBy_scalar_eq LeanQbe.T.f64 rfl (by decide) a xs

@[simp] theorem arrayBy_bool_eq (a : BitVec 64) (xs : List Bool) :
    arrayBy Rep.bool a xs = array (t := .bool) a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [arrayBy_cons, array_cons, ← ih]
    rfl

/-! ## 4. `BytesRep` ↔ `bytes`, `C0Arr`, and `region` Bridges -/

@[scoped grind hom] theorem BytesRep.listToBytes_length {α : Type} (R : BytesRep α) :
    ∀ xs : List α, (xs.flatMap R.toBytes).length = R.size * xs.length
  | [] => by simp
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, R.toBytes_length x,
      R.listToBytes_length xs, List.length_cons, Nat.mul_succ]
    omega

theorem arrayBy_eq_bytes {α : Type} (R : BytesRep α) (a : BitVec 64) (xs : List α)
    (hfit : R.size * xs.length ≤ 2 ^ 64) :
    arrayBy R.toRep a xs = bytes a (xs.flatMap R.toBytes) := by
  induction xs generalizing a with
  | nil =>
    simp only [arrayBy_nil, List.flatMap_nil, bytes, list_At_nil_eq_empty, eq_empty_eq_emp]
  | cons x xs ih =>
    rw [List.length_cons, Nat.mul_succ] at hfit
    have hlen : (R.toBytes x).length + (xs.flatMap R.toBytes).length ≤ 2 ^ 64 := by
      rw [R.toBytes_length x, R.listToBytes_length xs]
      omega
    rw [arrayBy_cons, List.flatMap_cons, bytes, Mem.At_append_sep _ _ a hlen,
      R.toBytes_length x, R.atPtr_eq_bytes, ih (a + BitVec.ofNat 64 R.size) (by omega)]
    rfl

theorem bytes_c0Arr_eq_arrayBy {α : Type} (R : BytesRep α) {n : Nat}
    (a : BitVec 64) (xs : C0Arr α n) (hfit : R.size * n ≤ 2 ^ 64) :
    bytes a (c0ArrToBytes R.toBytes xs) = arrayBy R.toRep a xs.toList := by
  have hfit' : R.size * xs.toList.length ≤ 2 ^ 64 := by
    rw [xs.length_toList]; exact hfit
  exact (arrayBy_eq_bytes R a xs.toList hfit').symm

theorem BytesRep.c0Arr_atPtr_eq_arrayBy {α : Type} (R : BytesRep α) {n : Nat} (hn : 0 < n)
    (a : BitVec 64) (xs : C0Arr α n) (hfit : R.size * n ≤ 2 ^ 64) :
    (R.c0Arr n hn).atPtr a xs = arrayBy R.toRep a xs.toList :=
  bytes_c0Arr_eq_arrayBy R a xs hfit

theorem arrayBy_to_region {α : Type} (R : BytesRep α) {a : BitVec 64} {xs : List α}
    {m : Mem 64} (hfit : R.size * xs.length ≤ 2 ^ 64) (hm : arrayBy R.toRep a xs m) :
    region a (R.size * xs.length) m := by
  rw [arrayBy_eq_bytes R a xs hfit] at hm
  exact ⟨xs.flatMap R.toBytes, R.listToBytes_length xs, hm.symm⟩

theorem arrayBy_to_region_frame {α : Type} (R : BytesRep α) {a : BitVec 64} {xs : List α}
    {F : Mem 64 → Prop} {m : Mem 64} (hfit : R.size * xs.length ≤ 2 ^ 64)
    (hm : (arrayBy R.toRep a xs ⋆ F) m) :
    (region a (R.size * xs.length) ⋆ F) m :=
  sep_mono (fun _ => arrayBy_to_region R hfit) hm

theorem region_to_arrayBy_of_surj {α : Type} (R : BytesRep α)
    (hSurj : ∀ bs, bs.length = R.size → R.toBytes (R.fromBytes bs) = bs)
    {a : BitVec 64} (k : Nat) (hfit : R.size * k ≤ 2 ^ 64) {m : Mem 64}
    (hm : region a (R.size * k) m) :
    ∃ xs : List α, xs.length = k ∧ arrayBy R.toRep a xs m := by
  obtain ⟨bs, hlen, rfl⟩ := hm
  let arr := c0ArrFromBytes R.fromBytes R.size k bs
  have htb : c0ArrToBytes R.toBytes arr = bs :=
    c0ArrToBytes_fromBytes R.size k R.toBytes R.fromBytes R.toBytes_length hSurj bs hlen
  refine ⟨arr.toList, arr.length_toList, ?_⟩
  rw [← bytes_c0Arr_eq_arrayBy R a arr hfit, htb]
  rfl

theorem region_to_arrayBy {α : Type} (R : BytesRep α)
    {a : BitVec 64} (k : Nat) (hfit : R.size * k ≤ 2 ^ 64) {m : Mem 64}
    (hm : region a (R.size * k) m) (hSurj : R.surjective = true := by decide) :
    ∃ xs : List α, xs.length = k ∧ arrayBy R.toRep a xs m :=
  region_to_arrayBy_of_surj R (R.toBytes_fromBytes hSurj) k hfit hm

theorem region_to_arrayBy_frame {α : Type} (R : BytesRep α)
    {a : BitVec 64} (k : Nat) (hfit : R.size * k ≤ 2 ^ 64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a (R.size * k) ⋆ F) m) (hSurj : R.surjective = true := by decide) :
    ∃ xs : List α, xs.length = k ∧ (arrayBy R.toRep a xs ⋆ F) m := by
  obtain ⟨m₁, m₂, hu, hd, hr, hf⟩ := sep_iff.mp hm
  obtain ⟨xs, hlen, hxs⟩ := region_to_arrayBy R k hfit hr hSurj
  exact ⟨xs, hlen, sep_iff.mpr ⟨m₁, m₂, hu, hd, hxs, hf⟩⟩

/-! ## 5. Stride, Alignment, and `Rep.Fits` Pointer Arithmetic -/

theorem bv64_mul_stride_toNat {i : BitVec 64} {s : Nat} (h : i.toNat * s < 2 ^ 64) :
    (i * BitVec.ofNat 64 s).toNat = i.toNat * s := by
  by_cases hi0 : i.toNat = 0
  · have hz : i = 0#64 := BitVec.eq_of_toNat_eq hi0
    simp [hz]
  · have hs : s < 2 ^ 64 := by
      have h1 : 1 * s ≤ i.toNat * s := Nat.mul_le_mul_right s (by omega)
      omega
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt h]

theorem bv64_stride_mul_toNat {i : BitVec 64} {s : Nat} (h : s * i.toNat < 2 ^ 64) :
    (BitVec.ofNat 64 s * i).toNat = s * i.toNat := by
  rw [BitVec.mul_comm, Nat.mul_comm]
  exact bv64_mul_stride_toNat (Nat.mul_comm s i.toNat ▸ h)

theorem bv64_mul_stride_eq_ofNat {i : BitVec 64} {s : Nat} (h : s * i.toNat < 2 ^ 64) :
    i * BitVec.ofNat 64 s = BitVec.ofNat 64 (s * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv64_mul_stride_toNat (Nat.mul_comm s i.toNat ▸ h), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, Nat.mul_comm]

theorem bv64_mul_stride_div {i : BitVec 64} {s : Nat} (hs : 0 < s) (h : i.toNat * s < 2 ^ 64) :
    (i * BitVec.ofNat 64 s).toNat / s = i.toNat := by
  rw [bv64_mul_stride_toNat h]
  exact Nat.mul_div_cancel i.toNat hs

theorem bv64_mul_stride_mod {i : BitVec 64} {s : Nat} (h : i.toNat * s < 2 ^ 64) :
    (i * BitVec.ofNat 64 s).toNat % s = 0 := by
  rw [bv64_mul_stride_toNat h]
  exact Nat.mul_mod_left i.toNat s

theorem aligned_add_stride {α : Type} {R : Rep α} {base : BitVec 64} {k : Nat}
    (hb : aligned base R.align) (hno : base.toNat + R.size * k < 2 ^ 64) :
    aligned (base + BitVec.ofNat 64 (R.size * k)) R.align := by
  rw [aligned_iff_dvd] at hb ⊢
  have hsk : R.size * k < 2 ^ 64 := by omega
  have hadd : (base + BitVec.ofNat 64 (R.size * k)).toNat = base.toNat + R.size * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsk, Nat.mod_eq_of_lt hno]
  rw [hadd]
  exact Nat.dvd_add hb (Nat.dvd_trans R.align_dvd_size (Nat.dvd_mul_right R.size k))

theorem Rep.Fits.mono_le {α : Type} {R : Rep α} {base : BitVec 64} {m n : Nat}
    (hmn : m ≤ n) (hf : R.Fits base n) : R.Fits base m := by
  have hmul : R.size * m ≤ R.size * n := Nat.mul_le_mul_left R.size hmn
  exact ⟨Nat.lt_of_le_of_lt hmul hf.1, Nat.le_trans (Nat.add_le_add_left hmul _) hf.2⟩

theorem Rep.Fits.elem_off_lt {α : Type} {R : Rep α} {base : BitVec 64} {n k : Nat}
    (hf : R.Fits base n) (hk : k < n) : R.size * k < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left R.size (Nat.le_of_lt hk)) hf.1

theorem Rep.Fits.elem_addr_toNat {α : Type} {R : Rep α} {base : BitVec 64} {n k : Nat}
    (hf : R.Fits base n) (hk : k < n) :
    (base + BitVec.ofNat 64 (R.size * k)).toNat = base.toNat + R.size * k ∧
      base.toNat + R.size * k < 2 ^ 64 := by
  have hpos := R.size_pos
  have hmul : R.size * (k + 1) ≤ R.size * n := Nat.mul_le_mul_left R.size hk
  rw [Nat.mul_succ] at hmul
  have hno : base.toNat + R.size * k < 2 ^ 64 := by
    have h2 := hf.2
    omega
  have hsk : R.size * k < 2 ^ 64 := by omega
  refine ⟨?_, hno⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsk, Nat.mod_eq_of_lt hno]

theorem Rep.Fits.ptr_index_eq {α : Type} {R : Rep α} {base i : BitVec 64} {n : Nat}
    (hf : R.Fits base n) (hi : i.toNat < n) :
    base + i * BitVec.ofNat 64 R.size = base + BitVec.ofNat 64 (R.size * i.toNat) := by
  rw [bv64_mul_stride_eq_ofNat (hf.elem_off_lt hi)]

theorem Rep.Fits.drop {α : Type} {R : Rep α} {base : BitVec 64} {n k : Nat}
    (hk : k ≤ n) (hf : R.Fits base n) :
    R.Fits (base + BitVec.ofNat 64 (R.size * k)) (n - k) := by
  by_cases hkn : k = n
  · subst hkn
    have hlt := (base + BitVec.ofNat 64 (R.size * k)).isLt
    simp only [Rep.Fits, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    omega
  · have hlt : k < n := by omega
    have ⟨haddr, _⟩ := hf.elem_addr_toNat hlt
    have hsplit : R.size * k + R.size * (n - k) = R.size * n := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hk]
    refine ⟨?_, ?_⟩
    · have h1 := hf.1
      omega
    · rw [haddr]
      have h2 := hf.2
      omega

end

end LeanQbe.T.Rep
