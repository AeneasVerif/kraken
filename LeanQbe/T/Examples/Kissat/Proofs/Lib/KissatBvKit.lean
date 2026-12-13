/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.BitVec
public import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKitSyntax
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind

/-!
# Shared Algebraic `BitVec` / Stride / Watch / List Kit (`Proofs.Lib.KissatBvKit`)

Zero-`bv_omega`, pure-kernel (`<= std3`) algebraic `BitVec 8`/`32`/`64`, literal-index,
watch-offset, header-mask, and list-slice lemmas hoisted from duplicated `private theorem`
clusters across `Examples/Kissat/Proofs/**`, paired with `bv_alg` (`KissatBvKitSyntax`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. `Nat` & `BitVec` Cast, Offset, Stride & Watch-Stack Lemmas -/

public theorem nat_xor1_ite (n : Nat) :
    n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by split <;> wnf_omega

public theorem nat_two_mul_or_one (n : Nat) : (2 * n) ||| 1 = 2 * n + 1 := by wnf_omega

public theorem nat_sub_lt_sub_of_lt {n a b : Nat} (h1 : a < b) (h2 : b ≤ n) :
    n - b < n - a := by omega

public theorem nat_mul3_lt_pow64 {idx dcap : Nat} (hi : idx ≤ dcap) (hc : dcap < 2 ^ 31) :
    3 * idx < 2 ^ 64 := by omega

public theorem nat_eq_lt61_of_lt31 {len wcap : Nat} (hlen : len = wcap) (hwc : wcap < 2 ^ 31) :
    len < 2 ^ 61 := by omega

public theorem bv32_zext64_lt {x : BitVec 32} {n : Nat} (h : x.toNat < n) :
    (x.setWidth 64).toNat < n := by rwa [bv32_setWidth64_toNat]

public theorem bv32_shr1_nat_lt {x : BitVec 32} {n : Nat} (h : x.toNat < 2 * n) :
    (x >>> (1 : Nat)).toNat < n := by rw [bv32_shr1_toNat]; omega

public theorem bv32_shr1_lt {x : BitVec 32} {n : Nat} (h : x.toNat < 2 * n) :
    (x >>> 1#32).toNat < n := by rw [bv32_lshr1_toNat]; omega

public theorem bv64_addr_i32 (base : BitVec 64) (idx : BitVec 32) :
    base + BitVec.setWidth 64 idx * 4#64 = base + BitVec.ofNat 64 (4 * idx.toNat) := by
  congr 1; rw [← Common.bv64_mul4_eq, bv32_setWidth64_toNat]

public theorem bv64_addr_i8 (base : BitVec 64) (idx : BitVec 32) :
    base + BitVec.setWidth 64 idx = base + BitVec.ofNat 64 (1 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; have := idx.isLt
  rw [bv32_setWidth64_toNat, Nat.one_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem bv32_set64_sum_toNat_uncond {a b : BitVec 32} :
    (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  have := a.isLt; have := b.isLt; exact Common.bv32_set64_sum_toNat (by omega)

public theorem bv32_set64_sum1_toNat {a b : BitVec 32} :
    (a.setWidth 64 + b.setWidth 64 + 1#64).toNat = a.toNat + b.toNat + 1 := by wnf_omega

public theorem bv32_sum64_eq_wlen {a b : BitVec 32} {w : BitVec 64}
    (heq : a.setWidth 64 + b.setWidth 64 = w) : b.toNat + a.toNat = w.toNat := by
  rw [Nat.add_comm, ← bv32_set64_sum_toNat_uncond, heq]

public theorem bv32_sum64_lt_stk {a b : BitVec 32} {w : BitVec 64} {n : Nat}
    (heq : a.setWidth 64 + b.setWidth 64 = w) (hw : w.toNat < n) :
    (a.setWidth 64 + b.setWidth 64).toNat < n := by rwa [heq]

public theorem bv32_zext64_add3_add_toNat (w k : BitVec 32) :
    (BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 k).toNat = w.toNat + 3 + k.toNat := by
  wnf_omega

public theorem bv64_add3_zext_mul4_div4 (p : BitVec 64) (i : BitVec 32)
    (hp : p.toNat + 3 + i.toNat < 2 ^ 61) :
    ((p + 3#64 + i.setWidth 64) * 4#64).toNat / 4 = p.toNat + 3 + i.toNat := by
  have hs : (p + 3#64 + i.setWidth 64).toNat = p.toNat + 3 + i.toNat :=
    bv64_add3_zext_toNat (by omega)
  rw [LeanQbe.T.FC.Index64.bv64_mul4_div4 (by omega), hs]

public theorem bv64_add1_eq_lt {w : BitVec 64} {n : Nat}
    (h1 : w.toNat + 1 < n) (hn : n < 2 ^ 61) :
    (w + 1#64).toNat = w.toNat + 1 ∧ (w + 1#64).toNat < n :=
  have hw := bv64_add1_toNat (a := w) (by omega); ⟨hw, by omega⟩

public theorem bv64_raw_mul4_div4 (x : BitVec 64) (hx : 4 * x.toNat < 2 ^ 64) :
    x.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = x.toNat := idx_mul4_div4 hx

public theorem bv64_mul4_div4_lt61 (p : BitVec 64) (hp : p.toNat < 2 ^ 61) :
    (p * 4#64).toNat / 4 = p.toNat := bv64_mul4_div4 (Nat.lt_trans hp (by decide))

public theorem bv64_ofNat_mul4_div4_lt29 {n : Nat} (h : n < 2 ^ 29) :
    (BitVec.ofNat 64 n * 4#64).toNat / 4 = n := by
  rw [LeanQbe.T.FC.Index64.bv64_mul4_div4
    (by rw [bv64_ofNat_toNat (by omega)]; omega), bv64_ofNat_toNat (by omega)]

public theorem bv64_ofNat_add_mul4_div4 {a b : Nat} (h : a + b < 2 ^ 29) :
    ((BitVec.ofNat 64 a + BitVec.ofNat 64 b) * 4#64).toNat / 4 = a + b := by
  have ha := bv64_ofNat_toNat (n := a) (by omega); have hb := bv64_ofNat_toNat (n := b) (by omega)
  rw [LeanQbe.T.FC.Index64.bv64_add_mul4_div4 (by omega), ha, hb]

public theorem bv64_add_ofNat_eq (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

public theorem bv64_add_ofNat_mul4_div4_lt61 (p : BitVec 64) (k : Nat)
    (hp : p.toNat + k < 2 ^ 61) :
    ((p + BitVec.ofNat 64 k) * 4#64).toNat / 4 = p.toNat + k :=
  LeanQbe.T.FC.Index64.bv64_add_ofNat_mul4_div4 (Nat.lt_trans hp (by decide))

public theorem bv64_ofNat_shl1_add1_toNat {l : Nat} (hl : 2 * l + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 l <<< 1 + 1).toNat = 2 * l + 1 := by
  change (BitVec.ofNat 64 l <<< (1 : Nat) + 1#64).toNat = 2 * l + 1
  have hl0 := bv64_ofNat_toNat (n := l) (by omega)
  rw [Common.bv64_shl1_nat_add1_toNat (by omega), hl0]

public theorem bv64_shl_nat1_eq (x : BitVec 64) : (x <<< (1 : Nat)) = x <<< 1#64 := rfl

public theorem bv64_ne_zero_pos {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat := by wnf_omega

public theorem bv32_ofNat_sub_setWidth {q off : Nat} {x : BitVec 32}
    (hx : x.toNat = off) (hq : q < 2 ^ 64) (hoq : off ≤ q) (hs : q - off < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 q - BitVec.setWidth 64 x) =
      BitVec.ofNat 32 (q - off) := by
  apply BitVec.eq_of_toNat_eq
  have hsub : (BitVec.ofNat 64 q - BitVec.setWidth 64 x).toNat = q - off := by
    rw [bv64_sub_toNat (by rw [bv32_setWidth64_toNat, bv64_ofNat_toNat hq]; omega),
      bv64_ofNat_toNat hq, bv32_setWidth64_toNat, hx]
  rw [bv64_setWidth32_toNat (by omega), hsub, bv32_ofNat_toNat hs]

public theorem bv64_add_sub_cancel_ofNat {off sz q : Nat} {x y : BitVec 32}
    (hx : x.toNat = off) (hy : y.toNat = sz) (_hoq : off ≤ q) (hqp : q ≤ off + sz)
    (hs : off + sz < 2 ^ 64) :
    BitVec.setWidth 64 x + BitVec.setWidth 64 y - BitVec.ofNat 64 q =
      BitVec.ofNat 64 (off + sz - q) := by
  apply BitVec.eq_of_toNat_eq
  have hsum : (BitVec.setWidth 64 x + BitVec.setWidth 64 y).toNat = off + sz := by
    rw [bv32_set64_sum_toNat_uncond, hx, hy]
  have hq64 := bv64_ofNat_toNat (n := q) (by omega)
  rw [bv64_sub_toNat (by omega), hsum, hq64, bv64_ofNat_toNat (by omega)]

public theorem bv64_add3_idx {idx dcap : Nat} (hlt : idx < dcap) (hcap : dcap < 2 ^ 31) :
    BitVec.ofNat 64 (3 * idx) + 3 = BitVec.ofNat 64 (3 * (idx + 1)) := by
  apply BitVec.eq_of_toNat_eq; change (BitVec.ofNat 64 (3 * idx) + 3#64).toNat = _
  rw [bv64_add3_toNat (by rw [bv64_ofNat_toNat (by omega)]; omega),
    bv64_ofNat_toNat (by omega), bv64_ofNat_toNat (by omega)]; omega

public theorem del_idx3_bounds {idx dcap len : Nat}
    (hlen : len = 3 * dcap) (hdc : dcap < 2 ^ 31) (hidx : idx < dcap) :
    3 * idx < len ∧ 3 * idx + 1 < len ∧ 3 * idx + 2 < len ∧ len < 2 ^ 61 ∧
      (BitVec.ofNat 64 (3 * idx)).toNat = 3 * idx ∧
      (BitVec.ofNat 64 (3 * idx) + 1#64).toNat = 3 * idx + 1 ∧
      (BitVec.ofNat 64 (3 * idx) + 2#64).toNat = 3 * idx + 2 := by
  have h0 := bv64_ofNat_toNat (n := 3 * idx) (by omega)
  exact ⟨by omega, by omega, by omega, by omega, h0,
    by rw [bv64_add1_toNat (by omega), h0], by rw [bv64_add2_toNat (by omega), h0]⟩

public theorem wvec_idx2_bounds {rw mv len : Nat}
    (hlen : len = 4 * mv) (hmv : 2 * mv < 2 ^ 32) (hrw : rw < 2 * mv) :
    2 * rw < len ∧ 2 * rw + 1 < len ∧ len < 2 ^ 61 := by omega

public theorem mod64_not_mul2_le (cv ld : BitVec 32)
    (hc : ¬ ((2#64).toNat * (cv.toNat % 2 ^ 64)) % 2 ^ 64 ≤ ld.toNat % 2 ^ 64) :
    ld.toNat < 2 * cv.toNat := by
  have := cv.isLt; have := ld.isLt
  rw [show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega : cv.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * cv.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : ld.toNat < 2 ^ 64)] at hc; omega

public theorem bv32_lshr1_zext64_mul4_div4 (l : BitVec 32) :
    (BitVec.setWidth 64 (l >>> 1#32) * 4#64).toNat / 4 = l.toNat / 2 := by
  rw [Common.bv32_zext64_mul4_div4, bv32_lshr1_toNat]

/-! ## 2. Watch-Link, Bitmask & Polymorphic `List` Helpers -/

public theorem bv32_and_7fffffff_toNat (x : BitVec 32) :
    (x &&& 0x7FFFFFFF#32).toNat = x.toNat % 2 ^ 31 := by wnf_omega

public theorem bv32_and_c0_of_lt {x : BitVec 32} (h : x.toNat < 2 ^ 30) :
    (x &&& 0xC0000000#32) = 0#32 := by c0_bv_pack

public theorem bv32_clr_bvaq_shrk (x : BitVec 32) :
    ((x &&& ~~~0x02000000#32) &&& 0x00800000#32) = (x &&& 0x00800000#32) := by
  rw [BitVec.and_assoc]; rfl

public theorem bv32_garb_zero_of_and_480000 {x : BitVec 32}
    (h : (x &&& (524288#32 ||| 4194304#32)) = 0#32) : (x &&& 0x00080000#32) = 0#32 :=
  bv32_and_garb_red_eq_zero h

public theorem bv32_garb_zero_of_and_0248 {w : BitVec 32}
    (h : (w &&& 0x02480000#32) = 0#32) : (w &&& 0x00080000#32) = 0#32 := by c0_bv_pack

public theorem bv32_bvaq_zero_of_and_0248 {w : BitVec 32}
    (h : (w &&& 0x02480000#32) = 0#32) : (w &&& 0x02000000#32) = 0#32 := by c0_bv_pack

public theorem bv32_step0_shl {w : BitVec 32} {mc : Nat}
    (hw : w.toNat < 2 * mc) (hmc : mc ≤ 32768) :
    (w <<< 1).toNat = 2 * w.toNat ∧ (w <<< 1 + 1#32).toNat = 2 * w.toNat + 1 ∧
      (w <<< 1 + 1#32).toNat < 4 * mc := by
  change (w <<< (1 : Nat)).toNat = _ ∧ (w <<< (1 : Nat) + 1#32).toNat = _ ∧
    (w <<< (1 : Nat) + 1#32).toNat < _
  have h1 := Common.bv32_shl1_nat_toNat (a := w) (by omega)
  have h2 : (w <<< (1 : Nat) + 1#32).toNat = 2 * w.toNat + 1 := by
    rw [Common.bv32_add1_toNat (by omega), h1]
  exact ⟨h1, h2, by omega⟩

public theorem bv32_w0_shl1 {nc : Nat} {cid : BitVec 32}
    (h : cid.toNat < nc) (hnc : nc ≤ 32768) :
    ((cid <<< 1) <<< 1).toNat = 2 * (cid <<< 1).toNat ∧
      ((cid <<< 1) <<< 1 + 1#32).toNat = 2 * (cid <<< 1).toNat + 1 ∧
      ((cid <<< 1) <<< 1 + 1#32).toNat < 4 * nc :=
  bv32_step0_shl (by
    change (cid <<< (1 : Nat)).toNat < 2 * nc
    rw [Common.bv32_shl1_nat_toNat (by omega)]; omega) hnc

public theorem bv32_w1_shl1 {nc : Nat} {cid : BitVec 32}
    (h : cid.toNat < nc) (hnc : nc ≤ 32768) :
    (((cid <<< 1) ||| 1#32) <<< 1).toNat = 2 * ((cid <<< 1) ||| 1#32).toNat ∧
      (((cid <<< 1) ||| 1#32) <<< 1 + 1#32).toNat = 2 * ((cid <<< 1) ||| 1#32).toNat + 1 ∧
      (((cid <<< 1) ||| 1#32) <<< 1 + 1#32).toNat < 4 * nc :=
  bv32_step0_shl (by change ((cid <<< (1 : Nat)) ||| 1#32).toNat < 2 * nc; wnf_omega) hnc

public theorem bv32_w0_ne_w1 (cid : BitVec 32) (_hcid : cid.toNat < 32768) :
    cid <<< 1 ≠ (cid <<< 1) ||| 1#32 := fun heq => by
  have h0 := congrArg (fun v : BitVec 32 => v[0]) heq
  change (cid <<< (1 : Nat))[0] = ((cid <<< (1 : Nat)) ||| 1#32)[0] at h0; simp at h0

public theorem list_idx_congr {α : Type _} {xs : List α} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) : xs[i]'hi = xs[j]'hj := by subst h; rfl

public theorem list_set_congr_eq {α : Type _} {xs : List α} {i j : Nat} {a b : α}
    (hij : i = j) (hab : a = b) : xs.set i a = xs.set j b := by subst hij hab; rfl

public theorem list_getElem?_eq_some_of_nat_eq {α : Type _} {xs : List α} (i : Nat) {j : Nat}
    {v : α} {hlt : i < xs.length} (hv : xs[i]'hlt = v) (heq : i = j) : xs[j]? = some v := by
  subst heq; rw [List.getElem?_eq_getElem hlt, hv]

public theorem list_take_one_eq {α : Type _} (xs : List α) (h : 0 < xs.length) :
    xs.take 1 = [xs[0]'h] := by cases xs with | nil => cases h | cons _ _ => rfl

public theorem list_take_succ_set_eq {α : Type _} {xs : List α} {n : Nat} {v : α}
    (hn : n < xs.length) : (xs.set n v).take (n + 1) = xs.take n ++ [v] := by
  induction xs generalizing n with
  | nil => cases hn
  | cons x rest ih => cases n with
    | zero => rfl
    | succ _ =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (ih (Nat.lt_of_succ_lt_succ hn))

public theorem list_nodup_getElem_ne {α : Type _} :
    ∀ {xs : List α}, xs.Nodup → ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      i ≠ j → xs[i]'hi ≠ xs[j]'hj
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, hnd, 0, _ + 1, _, _, _ => fun heq => by
    simp only [List.nodup_cons, List.getElem_cons_zero, List.getElem_cons_succ] at hnd heq
    exact hnd.1 (heq ▸ List.getElem_mem _)
  | _ :: _, hnd, _ + 1, 0, _, _, _ => fun heq => by
    simp only [List.nodup_cons, List.getElem_cons_zero, List.getElem_cons_succ] at hnd heq
    exact hnd.1 (heq.symm ▸ List.getElem_mem _)
  | _ :: _, hnd, _ + 1, _ + 1, hi, hj, hne => by
    simp only [List.nodup_cons] at hnd
    exact list_nodup_getElem_ne hnd.2 (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hj) (by omega)
  | _ :: _, _, 0, 0, _, _, hne => absurd rfl hne

public theorem list_nodup_of_map {α β : Type _} (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → xs.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    exact ⟨fun hx => hnd.1 (List.mem_map_of_mem hx), list_nodup_of_map f hnd.2⟩

private theorem nodup_not_mem_erase {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {m : α}, xs.Nodup → m ∉ xs.erase m
  | [], _, _ => by simp
  | x :: xs, m, hnd => by
    rw [List.nodup_cons] at hnd; rw [List.erase_cons]; split
    · next he => have hxm : x = m := beq_iff_eq.mp he; subst hxm; exact hnd.1
    · next hne =>
      rw [List.mem_cons]; rintro (rfl | hm)
      · simp at hne
      · exact nodup_not_mem_erase hnd.2 hm

public theorem list_nodup_subset_length {n : Nat} :
    ∀ {xs : List Nat}, xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n := by
  induction n with
  | zero => intro xs _ hlt; cases xs with
    | nil => exact Nat.zero_le 0
    | cons x _ => exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero x)
  | succ m ih =>
    intro xs hnd hlt; by_cases hm : m ∈ xs
    · have hlen := ih (hnd.erase m) fun x hx => by
        have hne : x ≠ m := fun h => nodup_not_mem_erase hnd (h ▸ hx)
        have := hlt x (List.mem_of_mem_erase hx); omega
      have hle : xs.length ≤ (xs.erase m).length + 1 := by
        rw [List.length_erase_of_mem hm]; cases xs <;> simp_all <;> omega
      omega
    · exact Nat.le_trans (ih hnd fun x hx => by
        have := hlt x hx; have : x ≠ m := fun h => hm (h ▸ hx); omega) (Nat.le_succ m)

public theorem list_cons_set_perm {α : Type _} (x : α) :
    ∀ (xs : List α) {b : Nat} (hb : b < xs.length),
      List.Perm (xs[b]'hb :: xs.set b x) (x :: xs)
  | [], _, hb => absurd hb (Nat.not_lt_zero _)
  | y :: ys, 0, _ => List.Perm.swap x y ys
  | y :: ys, _ + 1, hb =>
    (List.Perm.swap y (ys[_]'(Nat.lt_of_succ_lt_succ hb)) _).trans
      (((list_cons_set_perm x ys (Nat.lt_of_succ_lt_succ hb)).cons y).trans
        (List.Perm.swap x y ys))

public theorem list_swap_perm_lt {α : Type _} :
    ∀ (xs : List α) {a b : Nat} (hab : a < b) (hb : b < xs.length),
      List.Perm ((xs.set a (xs[b]'hb)).set b (xs[a]'(Nat.lt_trans hab hb))) xs
  | [], _, _, _, hb => absurd hb (Nat.not_lt_zero _)
  | _ :: _, 0, 0, hab, _ => absurd hab (Nat.lt_irrefl _)
  | x :: xs, 0, _ + 1, _, hb => list_cons_set_perm x xs (Nat.lt_of_succ_lt_succ hb)
  | _ :: _, _ + 1, 0, hab, _ => absurd hab (Nat.not_lt_zero _)
  | x :: xs, _ + 1, _ + 1, hab, hb =>
    (list_swap_perm_lt xs (Nat.lt_of_succ_lt_succ hab) (Nat.lt_of_succ_lt_succ hb)).cons x

public theorem list_shift_hole_take_perm {α : Type _} {xs orig : List α} {sz j : Nat}
    {x prev : α} (hlen : xs.length = orig.length) (hsz : sz ≤ orig.length)
    (hj0 : 0 < j) (hjsz : j < sz) (hprev : xs[j - 1]? = some prev)
    (hperm : ((xs.set j x).take sz).Perm (orig.take sz)) :
    (((xs.set j prev).set (j - 1) x).take sz).Perm (orig.take sz) := by
  have hj1_len : j - 1 < xs.length := by omega
  let ys := xs.set j x
  have hys_jm1 : ys[j - 1]'(by simp [ys]; omega) = prev := by
    dsimp only [ys]; rw [List.getElem_set_ne (by omega)]
    rw [List.getElem?_eq_getElem hj1_len] at hprev; exact Option.some.inj hprev
  have hys_j : ys[j]'(by simp [ys]; omega) = x := by dsimp only [ys]; exact List.getElem_set_self _
  have hsw := list_swap_perm_lt (ys.take sz) (a := j - 1) (b := j) (by omega)
    (by rw [List.length_take]; simp [ys]; omega)
  have heq : ((ys.take sz).set (j - 1)
      ((ys.take sz)[j]'(by rw [List.length_take]; simp [ys]; omega))).set j
      ((ys.take sz)[j - 1]'(by rw [List.length_take]; simp [ys]; omega)) =
      (((xs.set j prev).set (j - 1) x).take sz) := by
    rw [List.getElem_take, List.getElem_take, hys_j, hys_jm1]
    apply List.ext_getElem
    · simp [ys]
    · intro k hk1 _
      rw [List.length_set, List.length_set, List.length_take] at hk1
      rw [List.getElem_take]; by_cases hkj : k = j
      · subst hkj; rw [List.getElem_set_self, List.getElem_set_ne (by omega), List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm hkj)]; by_cases hkm1 : k = j - 1
        · subst hkm1; rw [List.getElem_set_self, List.getElem_set_self]
        · rw [List.getElem_set_ne (Ne.symm hkm1), List.getElem_take,
            List.getElem_set_ne (Ne.symm hkm1)]; dsimp only [ys]
          rw [List.getElem_set_ne (Ne.symm hkj), List.getElem_set_ne (Ne.symm hkj)]
  rw [← heq]; exact hsw.trans hperm

end LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit
