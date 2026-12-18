module

public import LeanQbe.T.Logic.Cells
import LeanQbe.T.OpsLemmas
import Kraken.Mem
import Kraken.Separation

/-!
# Concrete bytes and untyped regions for `LeanQbe.T`

Typed-IR byte-slice and untyped memory-region lemmas:
* `bytesN n xs`, `byte1Array_eq`, `int4Array_eq`, `word8Array_eq`, `t_solve_bytes_at`
  (and scoped `solve_bytes_at` in `LeanQbe.T`).
* `loadu8_At` (`loadVal m i8` from a `bytes` / `Eq (bs.At base)` slice) and `expectByte_branch`.
* `region_split`, `region_zero`, `region_sep_elim`, `region_merge_eq`, `regions_collapse`,
  `regions_collapse_eq`, `bytes_to_region`, `byte1Array_to_region`, `int4Array_to_region`,
  `word8Array_to_region`, `region_to_byte1Array`, `region_to_int4Array`, `region_to_word8Array`,
  `region_to_cell_bits`, `cell_to_region`, `region_to_array_bits`,
  `region_pop_int4`, `region_pop_store_int4`.
* `align8` arithmetic helpers and 64-bit bitmask lemmas (`bv64_and_not7_*`, `bv64_align8_*`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

open Std Std.ExtHashMap

/-! ## Regions (`LeanQbe.T.region`) -/

theorem region_sep_elim {a : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {M : Mem 64}
    (h : (region a n ⋆ F) M) : ∃ bs : List UInt8, bs.length = n ∧ (Eq (bs.At a) ⋆ F) M := by
  rw [sep_iff] at h
  obtain ⟨f1, f2, hu, hd, ⟨bs, hl, rfl⟩, hF⟩ := h
  exact ⟨bs, hl, sep_iff.mpr ⟨_, f2, hu, hd, rfl, hF⟩⟩

theorem region_split {a : BitVec 64} {n1 n2 : Nat} (h : n1 + n2 ≤ 2 ^ 64) :
    region a (n1 + n2) = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) := by
  funext f
  apply propext
  constructor
  · rintro ⟨bs, hl, rfl⟩
    have hn1 : n1 ≤ bs.length := hl ▸ Nat.le_add_right n1 n2
    have hlt1 : (bs.take n1).length = n1 := List.length_take_of_le hn1
    have hlt2 : (bs.drop n1).length = n2 := by
      rw [List.length_drop, hl, Nat.add_sub_cancel_left]
    have e := Mem.At_append_sep (bs.take n1) (bs.drop n1) a (by rw [hlt1, hlt2]; exact h)
    rw [List.take_append_drop, hlt1] at e
    have hsep := (congrFun e (bs.At a)).mp rfl
    rw [sep_iff] at hsep
    obtain ⟨f1, f2, hu, hd, h1, h2⟩ := hsep
    exact sep_iff.mpr ⟨f1, f2, hu, hd, ⟨_, hlt1, h1.symm⟩, ⟨_, hlt2, h2.symm⟩⟩
  · intro hsep
    rw [sep_iff] at hsep
    obtain ⟨f1, f2, hu, hd, ⟨bs1, hl1, rfl⟩, ⟨bs2, hl2, rfl⟩⟩ := hsep
    have e := Mem.At_append_sep bs1 bs2 a (by rw [hl1, hl2]; exact h)
    rw [hl1] at e
    exact ⟨bs1 ++ bs2, by rw [List.length_append, hl1, hl2],
      ((congrFun e f).mpr (sep_iff.mpr ⟨_, _, hu, hd, rfl, rfl⟩)).symm⟩

theorem region_zero {a : BitVec 64} : region a 0 = ExtHashMap.emp := by
  funext f
  apply propext
  constructor
  · rintro ⟨bs, hl, rfl⟩
    rw [List.length_eq_zero_iff] at hl
    subst hl
    rw [emp_iff, list_At_nil_eq_empty]
  · intro hf
    rw [emp_iff] at hf
    refine ⟨[], rfl, ?_⟩
    rw [hf, list_At_nil_eq_empty]

theorem bytes_to_region {a : BitVec 64} {bs : List UInt8} {f : Mem 64}
    (h : bytes a bs f) : region a bs.length f :=
  ⟨bs, rfl, h.symm⟩

/-! ## The bytes of an array -/

/-- `n` bytes per value, little-endian. -/
def bytesN (n : Nat) (xs : List (BitVec 64)) : List UInt8 :=
  xs.flatMap fun v => Int.toBytes n v.toNat

theorem bytesN_length (n : Nat) (xs : List (BitVec 64)) :
    (bytesN n xs).length = n * xs.length := by
  induction xs with
  | nil => simp [bytesN]
  | cons x xs ih =>
    simp only [bytesN, List.flatMap_cons, List.length_append, Int.toBytes_length] at ih ⊢
    rw [ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem eq_nil_At (a : BitVec 64) : (emp : Mem 64 → Prop) = Eq (([] : List UInt8).At a) := by
  funext m; apply propext; rw [emp_iff, list_At_nil_eq_empty]; exact eq_comm

theorem eq_cons_At {n : Nat} (a v : BitVec 64) (bs : List UInt8) (h : n + bs.length ≤ 2 ^ 64) :
    (Eq ((Int.toBytes n v.toNat).At a) ⋆ Eq (bs.At (a + BitVec.ofNat 64 n))) =
      Eq ((Int.toBytes n v.toNat ++ bs).At a) := by
  rw [Mem.At_append_sep _ _ _ (by rw [Int.toBytes_length]; exact h), Int.toBytes_length]

private theorem bytesArray_eq (n : Nat) (arr : BitVec 64 → List (BitVec 64) → Mem 64 → Prop)
    (hnil : ∀ a, arr a [] = emp)
    (hcons : ∀ a x xs,
      arr a (x :: xs) = (Eq ((Int.toBytes n x.toNat).At a) ⋆ arr (a + BitVec.ofNat 64 n) xs))
    (a : BitVec 64) (xs : List (BitVec 64)) (h : n * xs.length ≤ 2 ^ 64) :
    arr a xs = Eq ((bytesN n xs).At a) := by
  induction xs generalizing a with
  | nil => rw [hnil, bytesN, List.flatMap_nil, eq_nil_At]
  | cons x xs ih =>
    have hl := bytesN_length n xs
    have h' : n * xs.length + n ≤ 2 ^ 64 := Nat.mul_succ n xs.length ▸ h
    rw [hcons, bytesN, List.flatMap_cons, ih _ (Nat.le_trans (Nat.le_add_right _ _) h')]
    exact eq_cons_At a x _ (by rw [hl, Nat.add_comm]; exact h')

theorem byte1Array_eq (a : BitVec 64) (xs : List (BitVec 64)) (h : xs.length ≤ 2 ^ 64) :
    byte1Array a xs = Eq ((bytesN 1 xs).At a) :=
  bytesArray_eq 1 byte1Array byte1Array_nil byte1Array_cons a xs (by simpa using h)

theorem int4Array_eq (a : BitVec 64) (xs : List (BitVec 64)) (h : 4 * xs.length ≤ 2 ^ 64) :
    int4Array a xs = Eq ((bytesN 4 xs).At a) :=
  bytesArray_eq 4 int4Array int4Array_nil int4Array_cons a xs h

theorem word8Array_eq (a : BitVec 64) (xs : List (BitVec 64)) (h : 8 * xs.length ≤ 2 ^ 64) :
    word8Array a xs = Eq ((bytesN 8 xs).At a) :=
  bytesArray_eq 8 word8Array word8Array_nil word8Array_cons a xs h

theorem eq_append_At (a : BitVec 64) (b1 b2 : List UInt8) (h : b1.length + b2.length ≤ 2 ^ 64) :
    Eq ((b1 ++ b2).At a) = (Eq (b1.At a) ⋆ Eq (b2.At (a + BitVec.ofNat 64 b1.length))) :=
  Mem.At_append_sep _ _ _ h

theorem mem_at_cast {P : Mem 64 → Prop} {bs : List UInt8} {a : BitVec 64}
    (h : Eq (bs.At a) = P) : P (bs.At a) := h ▸ rfl

syntax "t_solve_bytes_at" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| t_solve_bytes_at) => `(tactic| t_solve_bytes_at [])
  | `(tactic| t_solve_bytes_at [$extra,*]) => `(tactic| (
      try simp only [sep_emp]
      repeat (first
        | rw [LeanQbe.T.byte1Array_eq _ _ (by simp)]
        | rw [LeanQbe.T.int4Array_eq _ _ (by simp)]
        | rw [LeanQbe.T.word8Array_eq _ _ (by simp [$extra,*])])
      refine LeanQbe.T.mem_at_cast ?_
      repeat rw [LeanQbe.T.eq_append_At _ _ _ (by simp [LeanQbe.T.bytesN_length, $extra,*])]
      simp only [LeanQbe.T.bytesN_length, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.reduceMul, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, $extra,*]
      ac_rfl))

scoped syntax "solve_bytes_at" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| solve_bytes_at) => `(tactic| t_solve_bytes_at)
  | `(tactic| solve_bytes_at [$extra,*]) => `(tactic| t_solve_bytes_at [$extra,*])

/-! ## Byte lists in memory -/

theorem toBytes_u8 (b : UInt8) : Int.toBytes 1 (b.toNat : Int) = [b] := by
  have hb : (b.toNat : Int) < (2 : Int) ^ 8 := Int.ofNat_lt.mpr b.toNat_lt
  simp only [Int.toBytes, Int.take]
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hb]
  simp

theorem loadu8_At {base : BitVec 64} {bs : List UInt8} {i : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    loadVal m i8 (base + BitVec.ofNat 64 i) = some (BitVec.ofNat 8 bs[i].toNat) := by
  have hsplit : bs = bs.take i ++ ([bs[i]] ++ bs.drop (i + 1)) := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have heq : Eq (bs.At base) =
      (Eq ((Int.toBytes 1 (bs[i].toNat : Int)).At (base + BitVec.ofNat 64 i)) ⋆
        (Eq ((bs.take i).At base) ⋆
          Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1)))) := by
    conv => lhs; rw [hsplit]
    have hlen_tail : 1 + (bs.drop (i + 1)).length ≤ bs.length := by
      rw [List.length_drop, Nat.add_comm]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 i) _)
        (Nat.le_of_eq (Nat.sub_add_cancel hi))
    rw [eq_append_At base (bs.take i) ([bs[i]] ++ bs.drop (i + 1))
          (by rw [List.length_take_of_le (Nat.le_of_lt hi), List.length_append,
                List.length_singleton, List.length_drop, ← Nat.add_assoc,
                Nat.add_sub_of_le hi]; exact hlen),
        List.length_take_of_le (Nat.le_of_lt hi),
        eq_append_At (base + BitVec.ofNat 64 i) [bs[i]] (bs.drop (i + 1))
          (by rw [List.length_singleton]; exact Nat.le_trans hlen_tail hlen),
        toBytes_u8]
    simp only [List.length_singleton]
    ac_rfl
  have hm' :
      (Eq ((Int.toBytes 1 (bs[i].toNat : Int)).At (base + BitVec.ofNat 64 i)) ⋆
        ((Eq ((bs.take i).At base) ⋆
          Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1))) ⋆ R)) m := by
    rw [heq] at hm; exact sep_cast hm (by ac_rfl)
  rw [loadVal_toBytes_bits (n := 8) (by decide) hm']
  congr 1

theorem load_bytes_at {base : BitVec 64} {bs : List UInt8} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    loadVal m i8 (base + BitVec.ofNat 64 i) = some (BitVec.ofNat 8 bs[i].toNat) :=
  loadu8_At hi hlen hm

theorem load_bytes_step {m : Mem 64} {p : BitVec 64} {Q : BitVec 8 → Prop}
    (base : BitVec 64) (i : Nat) {bs : List UInt8} {R : Mem 64 → Prop}
    (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) (heq : p = base + BitVec.ofNat 64 i := by rfl)
    (hk : Q (BitVec.ofNat 8 bs[i].toNat)) :
    ∃ x, loadVal m i8 p = some x ∧ Q x :=
  ⟨BitVec.ofNat 8 bs[i].toNat, heq ▸ load_bytes_at hi hlen hm, hk⟩

theorem expectByte_branch {base : BitVec 64} {bs : List UInt8} {i : Nat} {k : UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {P Q : Prop}
    (hbase : base.toNat + bs.length < 2 ^ 64) (hi : i ≤ bs.length) (hm : (Eq (bs.At base) ⋆ R) m)
    (heof : bs.drop i = [] → Q)
    (hmatch : ∀ (hlt : i < bs.length), bs[i] = k → P)
    (hmismatch : ∀ (hlt : i < bs.length), bs[i] ≠ k → Q) :
    (base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 bs.length → Q) ∧
    (base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 bs.length →
      ∃ v, loadVal m i8 (base + BitVec.ofNat 64 i) = some v ∧
        ((v = BitVec.ofNat 8 k.toNat → P) ∧ (v ≠ BitVec.ofNat 8 k.toNat → Q))) := by
  have hblt : bs.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbase
  refine cursor_eof_branch hi hblt (fun heq => heof (by rw [heq]; simp))
    (fun hlt => ⟨_, loadu8_At hlt (Nat.le_of_lt hblt) hm, ?_, ?_⟩)
  · intro heq
    apply hmatch hlt
    have hk : bs[i].toNat = k.toNat := by
      have h1 := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bs[i].toNat_lt,
        Nat.mod_eq_of_lt k.toNat_lt] at h1
      exact h1
    exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hk)
  · intro hne
    apply hmismatch hlt
    intro heq
    apply hne
    subst heq
    rfl

/-! ## Regions and Bedrock2 arrays -/

theorem byte1Array_to_region {a : BitVec 64} {xs : List (BitVec 64)} {f : Mem 64}
    (h : xs.length ≤ 2 ^ 64) (hf : byte1Array a xs f) :
    region a xs.length f := by
  rw [byte1Array_eq a xs h] at hf
  exact ⟨bytesN 1 xs, by simp [bytesN_length], hf.symm⟩

theorem int4Array_to_region {a : BitVec 64} {xs : List (BitVec 64)} {f : Mem 64}
    (h : 4 * xs.length ≤ 2 ^ 64) (hf : int4Array a xs f) :
    region a (4 * xs.length) f := by
  rw [int4Array_eq a xs h] at hf
  exact ⟨bytesN 4 xs, by simp [bytesN_length], hf.symm⟩

theorem word8Array_to_region {a : BitVec 64} {xs : List (BitVec 64)} {f : Mem 64}
    (h : 8 * xs.length ≤ 2 ^ 64) (hf : word8Array a xs f) :
    region a (8 * xs.length) f := by
  rw [word8Array_eq a xs h] at hf
  exact ⟨bytesN 8 xs, by simp [bytesN_length], hf.symm⟩

private theorem toBytes_ofBytes_toNat {n : Nat} {bs : List UInt8}
    (hn : n = 1 ∨ n = 4 ∨ n = 8) (hl : bs.length = n) :
    Int.toBytes n ((BitVec.ofInt 64 (Int.ofBytes bs)).toNat : Int) = bs := by
  have hge : 0 ≤ Int.ofBytes bs := Int.ofBytes_ge_zero bs
  have hlt : Int.ofBytes bs < ((2 ^ 64 : Nat) : Int) := by
    have h1 := Int.ofBytes_lt bs
    rw [hl] at h1
    have h2 : (256 : Int) ^ n ≤ ((2 ^ 64 : Nat) : Int) := by
      rcases hn with rfl | rfl | rfl <;> decide
    exact Int.lt_of_lt_of_le h1 h2
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hge hlt, Int.toNat_of_nonneg hge, ← hl,
    Int.toBytes_ofBytes_all]

private theorem region_to_bytes_array {n : Nat}
    (arr : BitVec 64 → List (BitVec 64) → Mem 64 → Prop)
    (hnil : ∀ a, arr a [] = emp)
    (hcons : ∀ a v vs,
      arr a (v :: vs) = (Eq ((Int.toBytes n v.toNat).At a) ⋆ arr (a + BitVec.ofNat 64 n) vs))
    (hn : n = 1 ∨ n = 4 ∨ n = 8) (a : BitVec 64) (k : Nat) (hk : n * k ≤ 2 ^ 64) :
    ∀ {f : Mem 64}, region a (n * k) f → ∃ xs : List (BitVec 64), xs.length = k ∧ arr a xs f := by
  induction k generalizing a with
  | zero =>
    intro f hf
    simp only [Nat.mul_zero, region_zero] at hf
    exact ⟨[], rfl, by rw [hnil]; exact hf⟩
  | succ k ih =>
    intro f hf
    have hmul : n * (k + 1) = n + n * k := by rw [Nat.mul_succ, Nat.add_comm]
    have hnk : n * k ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left _ _) (hmul ▸ hk)
    have hnle : n + n * k ≤ 2 ^ 64 := hmul ▸ hk
    have hsp : region a (n + n * k) f := hmul ▸ hf
    rw [region_split hnle, sep_iff] at hsp
    obtain ⟨f1, f2, hu, hd, ⟨bs1, hl1, rfl⟩, hf2⟩ := hsp
    obtain ⟨xs, hxs, h2⟩ := ih (a + BitVec.ofNat 64 n) hnk hf2
    let v : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes bs1)
    have hv : Int.toBytes n v.toNat = bs1 := toBytes_ofBytes_toNat hn hl1
    refine ⟨v :: xs, by simp [hxs], ?_⟩
    rw [hcons, hv, sep_iff]
    exact ⟨_, f2, hu, hd, rfl, h2⟩

theorem region_to_byte1Array {a : BitVec 64} (k : Nat) (hk : k ≤ 2 ^ 64) {f : Mem 64}
    (hf : region a k f) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ byte1Array a xs f :=
  region_to_bytes_array byte1Array (fun _ => rfl) (fun _ _ _ => rfl)
    (Or.inl rfl) a k (by rw [Nat.one_mul]; exact hk) (by simpa using hf)

theorem region_to_int4Array {a : BitVec 64} (k : Nat) (hk : 4 * k ≤ 2 ^ 64) {f : Mem 64}
    (hf : region a (4 * k) f) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ int4Array a xs f :=
  region_to_bytes_array int4Array (fun _ => rfl) (fun _ _ _ => rfl)
    (Or.inr (Or.inl rfl)) a k hk hf

theorem region_to_word8Array {a : BitVec 64} (k : Nat) (hk : 8 * k ≤ 2 ^ 64) {f : Mem 64}
    (hf : region a (8 * k) f) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ word8Array a xs f :=
  region_to_bytes_array word8Array (fun _ => rfl) (fun _ _ _ => rfl)
    (Or.inr (Or.inr rfl)) a k hk hf

theorem region_pop_int4 {a : BitVec 64} {rem : Nat} (hrem : 0 < rem)
    (hfit : 4 * rem ≤ 2 ^ 64) {f : Mem 64} (hf : region a (4 * rem) f) :
    ∃ v0 : BitVec 64, (int4 a v0 ⋆ region (a + 4) (4 * (rem - 1))) f := by
  have heq : 4 * rem = 4 * 1 + 4 * (rem - 1) := by
    rw [← Nat.mul_add, Nat.add_comm 1, Nat.sub_add_cancel hrem]
  rw [heq, region_split (heq ▸ hfit), sep_iff] at hf
  obtain ⟨f1, f2, hu, hd, hf1, hf2⟩ := hf
  obtain ⟨xs, hxs, h1⟩ := region_to_int4Array 1 (by decide) hf1
  rcases xs with _ | ⟨v0, _ | _⟩ <;> simp at hxs
  simp only [int4Array_cons, int4Array_nil, sep_emp] at h1
  exact ⟨v0, sep_iff.mpr ⟨f1, f2, hu, hd, h1, by simpa using hf2⟩⟩

theorem region_pop_store_int4 {wcur : BitVec 64} {rem : Nat} (v : BitVec 32)
    {R : Mem 64 → Prop} {m : Mem 64} (hrem : 0 < rem) (hfit : 4 * rem ≤ 2 ^ 64)
    (hm : (region wcur (4 * rem) ⋆ R) m) :
    storeOk m i32 wcur ∧
    (int4 wcur (v.setWidth 64) ⋆ region (wcur + 4) (4 * (rem - 1)) ⋆ R)
      (storeMem m i32 wcur v) := by
  rw [sep_iff] at hm
  obtain ⟨f_w, f_rest, hu, hd, hf_w, hf_rest⟩ := hm
  obtain ⟨v0, hv0_cell⟩ := region_pop_int4 hrem hfit hf_w
  have hm_cell : ((int4 wcur v0 ⋆ region (wcur + 4) (4 * (rem - 1))) ⋆ R) m :=
    sep_iff.mpr ⟨f_w, f_rest, hu, hd, hv0_cell, hf_rest⟩
  rw [sep_assoc] at hm_cell
  obtain ⟨ok, hm'⟩ := store_int4 v hm_cell
  exact ⟨ok, sep_cast hm' (by ac_rfl)⟩

theorem region_merge_eq {a : BitVec 64} {n1 n2 n : Nat}
    (hsum : n1 + n2 = n) (hfit : n ≤ 2 ^ 64) :
    (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) = region a n := by
  subst hsum
  exact (region_split (a := a) (n1 := n1) (n2 := n2) hfit).symm

theorem region_pop_store_int4_64 {wcur : BitVec 64} {rem : Nat} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hrem : 0 < rem) (hfit : 4 * rem ≤ 2 ^ 64)
    (hm : (region wcur (4 * rem) ⋆ R) m) :
    storeOk m i32 wcur ∧
    (int4 wcur v ⋆ region (wcur + 4) (4 * (rem - 1)) ⋆ R)
      (storeMem m i32 wcur (v.setWidth 32)) := by
  obtain ⟨hok, hm'⟩ := region_pop_store_int4 (v.setWidth 32) hrem hfit hm
  rw [int4_setWidth32] at hm'
  exact ⟨hok, hm'⟩

theorem cursor_loadu8_branch {base : BitVec 64} {bs : List UInt8} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {P : Prop} {Q : BitVec 8 → Prop}
    (hbase : base.toNat + bs.length < 2 ^ 64) (hi : i ≤ bs.length)
    (hm : (Eq (bs.At base) ⋆ R) m)
    (heof : i = bs.length → bs.drop i = [] → P)
    (hstep : ∀ (hlt : i < bs.length), bs.drop i = bs[i] :: bs.drop (i + 1) →
      Q (BitVec.ofNat 8 bs[i].toNat)) :
    (base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 bs.length → P) ∧
    (base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 bs.length →
      ∃ v, loadVal m i8 (base + BitVec.ofNat 64 i) = some v ∧ Q v) :=
  cursor_eof_branch hi (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbase)
    (fun heq => heof heq (by simp [heq]))
    (fun hlt => ⟨_, loadu8_At hlt
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbase)) hm,
      hstep hlt (List.drop_eq_getElem_cons hlt)⟩)

theorem expectByte_step {base : BitVec 64} {bs : List UInt8} {i : Nat} (k : UInt8)
    {R : Mem 64 → Prop} {m : Mem 64} {P Q : Prop}
    (hbase : base.toNat + bs.length < 2 ^ 64) (hi : i ≤ bs.length)
    (hm : (Eq (bs.At base) ⋆ R) m)
    (heof : bs.drop i = [] → Q)
    (hmis : ∀ b rest, bs.drop i = b :: rest → b ≠ k → Q)
    (hmatch : i + 1 ≤ bs.length → bs.drop i = k :: bs.drop (i + 1) → P) :
    (base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 bs.length → Q) ∧
    (base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 bs.length →
      ∃ v, loadVal m i8 (base + BitVec.ofNat 64 i) = some v ∧
        ((v.setWidth 64 = BitVec.ofNat 64 k.toNat → P) ∧
         (v.setWidth 64 ≠ BitVec.ofNat 64 k.toNat → Q))) := by
  refine cursor_loadu8_branch hbase hi hm (fun _ hnil => heof hnil) (fun hlt hdrop => ?_)
  rw [setWidth64_ofNat8]
  exact ⟨fun heq => hmatch hlt (by rwa [bv64_u8_eq.mp heq] at hdrop),
    fun hne => hmis bs[i] (bs.drop (i + 1)) hdrop (fun h => hne (bv64_u8_eq.mpr h))⟩

/-! ## Contiguous Region Collapse (`regions_collapse`) -/

/-- Collapse a contiguous list of `region` sizes `[n₁, ..., nₖ]` into `region a ns.sum`. -/
theorem regions_collapse {a : BitVec 64} :
    ∀ (ns : List Nat) (m : Mem 64),
      ns.sum ≤ 2 ^ 64 →
      (ns.foldr (fun k acc => fun p => region p k ⋆ acc (p + BitVec.ofNat 64 k))
        (fun _ => emp) a) m →
      region a ns.sum m
  | [], _, _, hm => by simpa [region_zero] using hm
  | k :: ks, m, hfit, hm => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    have h2' := regions_collapse ks m2 (Nat.le_trans (Nat.le_add_left _ _) hfit) h2
    simp only [List.sum_cons] at hfit ⊢
    rw [← region_merge_eq (n1 := k) (n2 := ks.sum) (n := k + ks.sum) rfl hfit]
    exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2'⟩

/-- Collapse a contiguous list of `region` sizes `[n₁, ..., nₖ]` into `region a total`. -/
theorem regions_collapse_eq {a : BitVec 64} {ns : List Nat} {total : Nat} {m : Mem 64}
    (htot : ns.sum = total) (hfit : total ≤ 2 ^ 64)
    (hm : (ns.foldr (fun k acc => fun p => region p k ⋆ acc (p + BitVec.ofNat 64 k))
      (fun _ => emp) a) m) :
    region a total m :=
  htot ▸ regions_collapse ns m (htot ▸ hfit) hm

/-! ## Generic `b`-byte Cell & Array Conversions -/

private theorem int_toBytes_mod (n : Nat) (x y : Int)
    (h : x % ((2 : Int) ^ (8 * n)) = y % ((2 : Int) ^ (8 * n))) :
    Int.toBytes n x = Int.toBytes n y := by
  induction n generalizing x y with
  | zero => simp [Int.toBytes]
  | succ n ih =>
    simp only [Int.toBytes, Int.take]
    have hpow : (2 : Int) ^ (8 * (n + 1)) = ((2 : Int) ^ 8) * (2 : Int) ^ (8 * n) := by
      rw [Nat.mul_succ, Nat.add_comm, Int.pow_add]
    have hpow2 : (2 : Int) ^ (8 * (n + 1)) = (2 : Int) ^ (8 * n) * ((2 : Int) ^ 8) := by
      rw [hpow, Int.mul_comm]
    have hmod8 : x % ((2 : Int) ^ 8) = y % ((2 : Int) ^ 8) := by
      have aux : ∀ z : Int, z % ((2 : Int) ^ 8) =
          (z % ((2 : Int) ^ (8 * (n + 1)))) % ((2 : Int) ^ 8) := by
        intro z; rw [hpow2]
        exact (Int.emod_emod_of_dvd z ⟨(2 : Int) ^ (8 * n), Int.mul_comm _ _⟩).symm
      rw [aux x, aux y, h]
    have hdiv : (x / (256 : Int)) % ((2 : Int) ^ (8 * n)) =
        (y / (256 : Int)) % ((2 : Int) ^ (8 * n)) := by
      have hm : x % (256 * (2 : Int) ^ (8 * n)) =
          y % (256 * (2 : Int) ^ (8 * n)) := by
        have h256 : ((2 : Int) ^ 8) = 256 := rfl
        rw [hpow, h256] at h
        exact h
      have hdiv256 : (x - y) % (256 * (2 : Int) ^ (8 * n)) = 0 := by
        rw [Int.sub_emod, hm, Int.sub_self, Int.zero_emod]
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiv256
      have hd : x % (256 : Int) = y % (256 : Int) := by
        simpa [show ((2 : Int) ^ 8) = 256 by rfl] using hmod8
      let m2 := (2 : Int) ^ (8 * n) * q
      have hsub : (256 : Int) * (x / 256 - y / 256) = 256 * m2 := by
        have hq' : x - y = 256 * m2 := by simpa [m2, Int.mul_assoc] using hq
        rw [← hq', Int.mul_sub]
        have hx := Int.mul_ediv_add_emod x 256
        have hy := Int.mul_ediv_add_emod y 256
        conv => rhs; rw [← hx, ← hy, hd, Int.add_sub_add_right]
      have hsub2 : x / 256 - y / 256 = m2 := Int.eq_of_mul_eq_mul_left (by decide) hsub
      have hadd : x / 256 = y / 256 + m2 := by
        rw [← hsub2, Int.add_comm, Int.sub_add_cancel]
      have hadd' : x / 256 = y / 256 + (2 : Int) ^ (8 * n) * q := hadd
      rw [hadd', Int.add_mul_emod_self_left]
    rw [hmod8, ih _ _ hdiv]

/-- Convert a raw `b`-byte `region` into an arbitrary `(8 * b)`-bit `cell`. -/
theorem region_to_cell_bits {b : Nat}
    {a : BitVec 64} {m : Mem 64} (hm : region a b m) :
    ∃ v : BitVec (8 * b), cell (t := .bits (8 * b)) a v m := by
  obtain ⟨bs, hlen, rfl⟩ := hm
  refine ⟨BitVec.ofNat (8 * b) (Int.ofBytes bs).toNat, ?_⟩
  simp only [cell, toBits]
  have hbytes : (Ty.bits (8 * b)).bytes = b := by
    simp only [Ty.bytes, Ty.size]
    rw [Nat.mul_add_div (by decide : 0 < 8), show 7 / 8 = 0 from rfl, Nat.add_zero]
  rw [hbytes]
  have hge : 0 ≤ Int.ofBytes bs := Int.ofBytes_ge_zero bs
  have hmod : (BitVec.setWidth (8 * b) (BitVec.ofNat (8 * b) (Int.ofBytes bs).toNat)).toInt %
        ((2 : Int) ^ (8 * b)) = Int.ofBytes bs % ((2 : Int) ^ (8 * b)) := by
    rw [BitVec.toInt_setWidth, BitVec.toNat_ofNat]
    have hcoe : ((2 : Int) ^ (8 * b)) = ((2 ^ (8 * b) : Nat) : Int) := by simp [Int.natCast_pow]
    rw [hcoe, Int.bmod_emod, Int.natCast_emod, Int.toNat_of_nonneg hge, Int.emod_emod]
  rw [int_toBytes_mod b _ _ hmod, ← hlen, Int.toBytes_ofBytes_all]

/-- Convert an arbitrary `(8 * b)`-bit `cell` into a `b`-byte `region`. -/
theorem cell_to_region {b : Nat}
    {a : BitVec 64} {v : BitVec (8 * b)} {m : Mem 64}
    (hm : cell (t := .bits (8 * b)) a v m) : region a b m := by
  have hreg := bytes_to_region (a := a)
    (bs := Int.toBytes (Ty.bits (8 * b)).bytes
      (BitVec.setWidth (8 * (Ty.bits (8 * b)).bytes) (toBits (.bits (8 * b)) v)).toInt)
    hm
  rw [Int.toBytes_length,
    show (Ty.bits (8 * b)).bytes = b by
      simp only [Ty.bytes, Ty.size]
      rw [Nat.mul_add_div (by decide : 0 < 8), show 7 / 8 = 0 from rfl, Nat.add_zero]] at hreg
  exact hreg

/-- Convert a `b * k`-byte `region` into an `array` of `k` `(8 * b)`-bit values. -/
theorem region_to_array_bits {b : Nat} (a : BitVec 64) (k : Nat)
    (hk : b * k ≤ 2 ^ 64) {m : Mem 64} (hm : region a (b * k) m) :
    ∃ xs : List (BitVec (8 * b)), xs.length = k ∧ array (t := .bits (8 * b)) a xs m := by
  induction k generalizing a m with
  | zero =>
    obtain ⟨bs, hlen, rfl⟩ := hm
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil
    exact ⟨[], rfl, by simp only [array]; exact (congrFun (eq_nil_At a) ([].At a)).mpr rfl⟩
  | succ k ih =>
    have hmul : b * (k + 1) = b + b * k := by rw [Nat.mul_succ, Nat.add_comm]
    rw [hmul, region_split (hmul ▸ hk)] at hm
    have hsep := sep_mono2
      (fun _ hm1 => region_to_cell_bits hm1)
      (fun _ hm2 => show ∃ p : { xs : List (BitVec (8 * b)) // xs.length = k },
          array (t := .bits (8 * b)) (a + BitVec.ofNat 64 b) p.1 _ by
        obtain ⟨xs, hlen, hxs⟩ :=
          ih (a + BitVec.ofNat 64 b) (Nat.le_trans (Nat.le_add_left _ _) (hmul ▸ hk)) hm2
        exact ⟨⟨xs, hlen⟩, hxs⟩)
      m hm
    rw [sep_ex_l] at hsep; obtain ⟨v, hsep⟩ := hsep
    rw [sep_ex_r] at hsep; obtain ⟨⟨xs, hlen⟩, hsep⟩ := hsep
    have hbytes : (Ty.bits (8 * b)).bytes = b := by
      simp only [Ty.bytes, Ty.size]
      rw [Nat.mul_add_div (by decide : 0 < 8), show 7 / 8 = 0 from rfl, Nat.add_zero]
    refine ⟨v :: xs, by simp [hlen], ?_⟩
    rwa [array_cons, hbytes]

/-! ## 8-Byte Alignment Helper (`align8`) & 64-bit Bitmask Lemmas -/

/-- Round `n` up to the next multiple of `8`. -/
def align8 (n : Nat) : Nat := ((n + 7) / 8) * 8

theorem align8_ge (n : Nat) : n ≤ align8 n := by
  unfold align8
  have h1 := Nat.div_add_mod (n + 7) 8
  have h2 : (n + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (n + 7) (by decide))
  have h3 : n + 7 ≤ ((n + 7) / 8) * 8 + 7 := by
    conv => lhs; rw [← h1]
    rw [Nat.mul_comm 8]
    exact Nat.add_le_add_left h2 _
  exact Nat.le_of_add_le_add_right h3

theorem align8_le (n : Nat) : align8 n ≤ n + 7 := by
  unfold align8; exact Nat.div_mul_le_self (n + 7) 8

theorem align8_mod (n : Nat) : align8 n % 8 = 0 := by
  unfold align8; exact Nat.mul_mod_left _ 8

theorem align8_zero : align8 0 = 0 := rfl

theorem align8_mul8 (k : Nat) : align8 (8 * k) = 8 * k := by
  unfold align8
  rw [Nat.mul_add_div (by decide : 0 < 8), show 7 / 8 = 0 from rfl, Nat.add_zero, Nat.mul_comm]

theorem align8_mono {a b : Nat} (h : a ≤ b) : align8 a ≤ align8 b := by
  unfold align8; exact Nat.mul_le_mul_right 8 (Nat.div_le_div_right (Nat.add_le_add_right h 7))

theorem bv64_and_not7_shift (a : BitVec 64) :
    a &&& ~~~7#64 = (a >>> (3 : Nat)) <<< (3 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hi]
  by_cases h3 : i < 3
  · have ht0 : Nat.testBit 7 0 = true := rfl
    have ht1 : Nat.testBit 7 1 = true := rfl
    have ht2 : Nat.testBit 7 2 = true := rfl
    match i, h3 with
    | 0, _ => simp [BitVec.getLsbD, ht0]
    | 1, _ => simp [BitVec.getLsbD, ht1]
    | 2, _ => simp [BitVec.getLsbD, ht2]
  · have hge3 : 3 ≤ i := Nat.le_of_not_lt h3
    have hnot : (7#64 : BitVec 64).getLsbD i = false := by
      have hlt2 : 7 < 2 ^ i :=
        Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge3)
      simp [BitVec.getLsbD, show (7#64 : BitVec 64).toNat = 7 from rfl,
        Nat.testBit_lt_two_pow hlt2]
    simp only [hnot, h3, decide_true, Bool.not_false, Bool.and_true, Bool.true_and, decide_false]
    congr 1; exact (Nat.add_sub_of_le hge3).symm

theorem bv64_and_not7_eq (a : BitVec 64) :
    (a &&& ~~~7#64).toNat = (a.toNat / 8) * 8 := by
  rw [bv64_and_not7_shift, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 3 = 8 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self a.toNat 8) a.isLt)]

theorem bv64_align8_toNat (x : BitVec 64) (hx : align8 x.toNat < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64).toNat = align8 x.toNat := by
  have hlt : x.toNat + 7 < 2 ^ 64 := by
    have hle : align8 x.toNat ≤ 2 ^ 64 - 8 := by
      have hdiv : align8 x.toNat / 8 < 2 ^ 61 :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mpr hx
      have h1 : align8 x.toNat / 8 ≤ 2 ^ 61 - 1 := Nat.le_sub_one_of_lt hdiv
      have h2 := Nat.mul_le_mul_left 8 h1
      have hmod := align8_mod x.toNat
      have hdm := Nat.div_add_mod (align8 x.toNat) 8
      rw [hmod, Nat.add_zero] at hdm
      exact hdm ▸ h2
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans (align8_ge x.toNat) hle) 7)
      (by decide)
  have h7 : (x + 7#64).toNat = x.toNat + 7 := by
    rw [BitVec.toNat_add, show (7#64 : BitVec 64).toNat = 7 from rfl, Nat.mod_eq_of_lt hlt]
  rw [bv64_and_not7_eq, h7]
  rfl

theorem bv64_align8_ofNat {n : Nat} (hn : n + 7 < 2 ^ 64) :
    (BitVec.ofNat 64 n + 7#64) &&& ~~~7#64 = BitVec.ofNat 64 (align8 n) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right n 7) hn
  have ha : align8 n < 2 ^ 64 := Nat.lt_of_le_of_lt (align8_le n) hn
  have htonat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [bv64_align8_toNat _ (by rw [htonat]; exact ha), htonat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha]

end LeanQbe.T
