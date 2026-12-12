/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_sort_deduced_clause
public import LeanQbe.T.Examples.Kissat.Src.Minimize
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.SortPerm
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.SortMerge
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit

/-!
# WP Soundness Proof for `kissat_sort_deduced_clause`
(`Proofs.Minimize.kissat_sort_deduced_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize
open LeanQbe.T.Examples.Kissat.Src.Minimize
open LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex hiding
  bv64_add_toNat bv64_add1_toNat bv64_mul4_div4 bv64_sub1_toNat bv64_lshr1_toNat
  bv32_lshr1_toNat bv32_zext64_toNat bv64_shl1_toNat bv64_shl1_add1_toNat
  bv32_add1_toNat bv32_sub1_toNat bv32_shl1_toNat

private c0_subexpr_slice! sortInsPackSub from kissat_sort_deduced_clause_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT, to_group]
  cut [raw kAfter at [body 0, to_jnz, jnzF]]
private c0_subexpr! sortInsAfterPackSub from kissat_sort_deduced_clause_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT, to_group, body 0, to_jnz, jnzF]
private c0_subexpr! sortInsInnerSub from sortInsAfterPackSub at
  [to_group, body 0, to_jnz, jnzT, to_group]
private c0_subexpr! sortInsUnpackSub from sortInsAfterPackSub at
  [to_group, body 0, to_jnz, jnzF]
private c0_subexpr_slice! sortCopySub from kissat_sort_deduced_clause_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]
  cut [raw kTail at [body 0, to_jnz, jnzF]]

private theorem sort_bv32_lshr1_mul4 (x : BitVec 32) :
    (BitVec.setWidth 64 x >>> (1 : Nat) * 4#64).toNat / 4 = x.toNat / 2 :=
  Common.bv32_zext64_lshr1_mul4_div4 x

private theorem sort_bv32_lshr1_mul4_nat2 (x : BitVec 32) :
    (BitVec.setWidth 64 x >>> (1 : Nat)).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
      x.toNat / 2 :=
  Common.bv32_zext64_lshr1_mul4_nat_div4 x

private theorem nat_mul8_mod_div8 {n : Nat} (h : 8 * n < 2 ^ 64) :
    n * (8 % 2 ^ 64) % 2 ^ 64 / 8 = n := by
  change n * 8 % 2 ^ 64 / 8 = n
  rw [Nat.mul_comm, Nat.mod_eq_of_lt h]
  exact Nat.mul_div_right n (by decide : 0 < 8)

private theorem nat_sub1_mul8_mod_div8 {j : Nat} (hj1 : 0 < j) (hj8 : 8 * j < 2 ^ 64) :
    (2 ^ 64 - 1 % 2 ^ 64 + j) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = j - 1 := by
  have hsub : (2 ^ 64 - 1 % 2 ^ 64 + j) % 2 ^ 64 = j - 1 := by
    have h1 : 2 ^ 64 - 1 % 2 ^ 64 + j = 2 ^ 64 + (j - 1) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hsub]
  exact nat_mul8_mod_div8 (by omega)

private theorem sort_lvl_get_bv {xs lvl : List (BitVec 32)} {k : Nat}
    {hk : k < xs.length} {hl : _ < lvl.length} :
    (lvl[(BitVec.setWidth 64 (xs[k]'hk) >>> (1 : Nat) * 4#64).toNat / 4]'hl).toNat =
      sortLvlAt lvl xs k := by
  have hi : (BitVec.setWidth 64 (xs[k]'hk) >>> (1 : Nat) * 4#64).toNat / 4 =
      (xs[k]'hk).toNat / 2 := sort_bv32_lshr1_mul4 (xs[k]'hk)
  simp only [sortLvlAt, List.getElem?_eq_getElem hk, Option.getD_some]
  rw [List.getElem?_eq_getElem (hi ▸ hl), Option.getD_some]
  congr 2

private theorem sort_lvl_get_bv_eq {xs lvl : List (BitVec 32)} {i k : Nat}
    {hi : i < xs.length} {hk : k < xs.length} {hl : _ < lvl.length}
    (hik : i = k) :
    (lvl[(BitVec.setWidth 64 (xs[i]'hi) >>> (1 : Nat) * 4#64).toNat / 4]'hl).toNat =
      sortLvlAt lvl xs k := by
  subst hik
  exact sort_lvl_get_bv

private theorem sort_lvl_get_nat {xs lvl : List (BitVec 32)} {k : Nat}
    {hk : k < xs.length} {hl : _ < lvl.length} :
    (lvl[(BitVec.setWidth 64 (xs[k]'hk) >>> (1 : Nat)).toNat *
        (4 % 2 ^ 64) % 2 ^ 64 / 4]'hl).toNat =
      sortLvlAt lvl xs k := by
  have hi : (BitVec.setWidth 64 (xs[k]'hk) >>> (1 : Nat)).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
      (xs[k]'hk).toNat / 2 := sort_bv32_lshr1_mul4_nat2 (xs[k]'hk)
  simp only [sortLvlAt, List.getElem?_eq_getElem hk, Option.getD_some]
  rw [List.getElem?_eq_getElem (hi ▸ hl), Option.getD_some]
  congr 2

private theorem sort_lvl_get_any {xs lvl : List (BitVec 32)} {k' m : Nat}
    {hk' : k' < xs.length} {hl : m < lvl.length}
    (hm : m = (xs[k']'hk').toNat / 2) :
    (lvl[m]'hl).toNat = (lvl[(xs[k']'hk').toNat / 2]?.getD 0#32).toNat := by
  subst hm; rw [List.getElem?_eq_getElem hl, Option.getD_some]

private theorem sort_bv32_lvl_get {xs lvl : List (BitVec 32)} {k : Nat}
    {hk : k < xs.length}
    (_hx : (xs[k]'hk).toNat < 2 * lvl.length)
    (hl : (BitVec.setWidth 64 (xs[k]'hk) >>> (1 : Nat) * 4#64).toNat / 4 < lvl.length) :
    (lvl[(BitVec.setWidth 64 (xs[k]'hk) >>> (1 : Nat) * 4#64).toNat / 4]'hl).toNat =
      (lvl[(xs[k]'hk).toNat / 2]?.getD 0#32).toNat := by
  have hi : (BitVec.setWidth 64 (xs[k]'hk) >>> (1 : Nat) * 4#64).toNat / 4 =
      (xs[k]'hk).toNat / 2 := sort_bv32_lshr1_mul4 (xs[k]'hk)
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  congr 1; simp only [hi]

private theorem sort_lvl_idx_norm {xs lvl : List (BitVec 32)} {k k' : Nat}
    {hk1 : k < xs.length} {hk2 : k' < xs.length}
    (hk : k = k') (hx : (xs[k']'hk2).toNat < 2 * lvl.length)
    (hl1 : (BitVec.setWidth 64 (xs[k]'hk1) >>> (1 : Nat)).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 <
      lvl.length) :
    (lvl[(BitVec.setWidth 64 (xs[k]'hk1) >>> (1 : Nat)).toNat *
        (4 % 2 ^ 64) % 2 ^ 64 / 4]'hl1).toNat =
      (lvl[(xs[k']'hk2).toNat / 2]?.getD 0#32).toNat := by
  subst hk
  have hi : (BitVec.setWidth 64 (xs[k]'hk1) >>> (1 : Nat)).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
      (xs[k]'hk2).toNat / 2 := sort_bv32_lshr1_mul4_nat2 (xs[k]'hk1)
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  congr 1; simp only [hi]

private theorem sort_perm_elem_lt {tmp xs : List (BitVec 32)} {tlen mv k : Nat}
    (htl : tlen ≤ mv) (htm : mv ≤ tmp.length) (hxl : xs.length = tmp.length)
    (hlits : ∀ q, 1 ≤ q → q < tlen → (tmp[q]?.getD 0#32).toNat < 2 * mv)
    (hperm : (m7Slice xs 1 tlen).Perm (m7Slice tmp 1 tlen))
    (hk1 : 1 ≤ k) (hk2 : k < tlen) :
    (xs[k]'(by omega)).toNat < 2 * mv := by
  have ⟨j, hj1, hj2, hjq⟩ := (m7Slice_perm_bij hperm (by omega) (by omega)).1 k hk1 hk2
  have := hlits j hj1 hj2
  rwa [← hjq, List.getElem?_eq_getElem (by omega), Option.getD_some] at this

private theorem sort_perm_lshr_lt {tmp xs lvl : List (BitVec 32)} {tlen mv k : Nat}
    (htl : tlen ≤ mv) (htm : mv ≤ tmp.length) (hxl : xs.length = tmp.length)
    (hlv : mv ≤ lvl.length)
    (hlits : ∀ q, 1 ≤ q → q < tlen → (tmp[q]?.getD 0#32).toNat < 2 * mv)
    (hperm : (m7Slice xs 1 tlen).Perm (m7Slice tmp 1 tlen))
    (hk1 : 1 ≤ k) (hk2 : k < tlen) :
    (BitVec.setWidth 64 (xs[k]'(by omega)) >>> (1 : Nat)).toNat < lvl.length := by
  have hlt := sort_perm_elem_lt htl htm hxl hlits hperm hk1 hk2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
    Lib.BvIndex.bv32_zext64_toNat]
  omega

private theorem sort_perm_set_ne_lt {tmp xs lvl : List (BitVec 32)} {tlen mv k p : Nat}
    {x : BitVec 32}
    (htl : tlen ≤ mv) (htm : mv ≤ tmp.length) (hxl : xs.length = tmp.length)
    (hlv : mv ≤ lvl.length)
    (hlits : ∀ q, 1 ≤ q → q < tlen → (tmp[q]?.getD 0#32).toNat < 2 * mv)
    (hperm : (m7Slice (xs.set p x) 1 tlen).Perm (m7Slice tmp 1 tlen))
    (hk1 : 1 ≤ k) (hk2 : k < tlen) (hne : k ≠ p) :
    (BitVec.setWidth 64 (xs[k]'(by omega)) >>> (1 : Nat)).toNat < lvl.length := by
  have hp_len : (xs.set p x).length = tmp.length := by simp [hxl]
  have hlt := sort_perm_elem_lt htl htm hp_len hlits hperm hk1 hk2
  rw [List.getElem_set_ne (Ne.symm hne)] at hlt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
    Lib.BvIndex.bv32_zext64_toNat]
  omega

/-! ## Packed 64-Bit `(lvl, lit)` Insertion-Sort Fast Path (`tlen <= 32`) -/

private noncomputable def loList (xs : List (BitVec 64)) : List (BitVec 32) :=
  xs.map (fun w => w.setWidth 32)

private def PackedEntry (lvl : List (BitVec 32)) (w : BitVec 64) : Prop :=
  (w >>> 32).toNat = (lvl[(w.setWidth 32).toNat / 2]?.getD 0#32).toNat

@[simp] private theorem loList_length (xs : List (BitVec 64)) :
    (loList xs).length = xs.length := List.length_map _

@[simp] private theorem loList_set (xs : List (BitVec 64)) (i : Nat) (w : BitVec 64) :
    loList (xs.set i w) = (loList xs).set i (w.setWidth 32) := List.map_set

private theorem loList_getElem (xs : List (BitVec 64)) {i : Nat} (hi : i < xs.length) :
    (loList xs)[i]'(by simp [hi]) = (xs[i]'hi).setWidth 32 := List.getElem_map _

private theorem packedEntry_sortLvlAt {lvl : List (BitVec 32)} {sh : List (BitVec 64)} {q : Nat}
    (hq : q < sh.length) (hp : PackedEntry lvl (sh[q]?.getD 0#64)) :
    ((sh[q]'hq) >>> 32).toNat = sortLvlAt lvl (loList sh) q := by
  have hlo_q : q < (loList sh).length := by simp [hq]
  rw [List.getElem?_eq_getElem hq, Option.getD_some] at hp
  dsimp only [PackedEntry, sortLvlAt] at hp ⊢
  rw [List.getElem?_eq_getElem hlo_q, loList_getElem, Option.getD_some]
  exact hp

private structure Pack64Inv (tmp lvl : List (BitVec 32)) (tlen k : Nat)
    (sh : List (BitVec 64)) : Prop where
  len : sh.length = tlen
  k_ge1 : 1 ≤ k
  k_le : k ≤ tlen
  slice_eq : m7Slice (loList sh) 1 k = m7Slice tmp 1 k
  packed : ∀ q, 1 ≤ q → q < k → PackedEntry lvl (sh[q]?.getD 0#64)

private structure Ins64OuterInv (tmp lvl : List (BitVec 32)) (shI : List (BitVec 64))
    (tlen i : Nat) : Prop where
  len : shI.length = tlen
  i_ge2 : 2 ≤ i
  i_le : i ≤ tlen
  perm : (m7Slice (loList shI) 1 tlen).Perm (m7Slice tmp 1 tlen)
  packed : ∀ q, 1 ≤ q → q < tlen → PackedEntry lvl (shI[q]?.getD 0#64)
  sorted : ∀ a b, 1 ≤ a → a ≤ b → b < i →
    sortLvlAt lvl (loList shI) a ≤ sortLvlAt lvl (loList shI) b

private structure Ins64InnerInv (tmp lvl : List (BitVec 32)) (shJ : List (BitVec 64))
    (x64 : BitVec 64) (tlen i j : Nat) : Prop where
  len : shJ.length = tlen
  j_ge1 : 1 ≤ j
  j_le : j ≤ i
  perm : (m7Slice ((loList shJ).set j (x64.setWidth 32)) 1 tlen).Perm (m7Slice tmp 1 tlen)
  packed : ∀ q, 1 ≤ q → q < tlen → q ≠ j → PackedEntry lvl (shJ[q]?.getD 0#64)
  hole_sorted : ∀ a b, 1 ≤ a → a ≤ b → b ≤ i → a ≠ j → b ≠ j →
    sortLvlAt lvl (loList shJ) a ≤ sortLvlAt lvl (loList shJ) b
  hi_ge : ∀ k, j < k → k ≤ i →
    (lvl[(x64.setWidth 32).toNat / 2]?.getD 0#32).toNat ≤ sortLvlAt lvl (loList shJ) k

private structure Ins64FinInv (tmp lvl : List (BitVec 32)) (shF : List (BitVec 64))
    (x64 : BitVec 64) (tlen i j : Nat) : Prop where
  inner : Ins64InnerInv tmp lvl shF x64 tlen i j
  prev_le : 1 < j →
    sortLvlAt lvl (loList shF) (j - 1) ≤ (lvl[(x64.setWidth 32).toNat / 2]?.getD 0#32).toNat

private structure Unpack64Inv (tmp : List (BitVec 32)) (shS : List (BitVec 64))
    (tlen k : Nat) (tmpU : List (BitVec 32)) : Prop where
  len : tmpU.length = tmp.length
  k_ge1 : 1 ≤ k
  k_le : k ≤ tlen
  head : tmpU[0]? = tmp[0]?
  rest : ∀ q, k ≤ q → tmpU[q]? = tmp[q]?
  copied : ∀ q, 1 ≤ q → q < k → tmpU[q]? = (loList shS)[q]?

private theorem sort_ins_unpack_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort : List (BitVec 32)) (shS : List (BitVec 64))
    (R : Mem 64 → Prop) (mI : Mem 64) (Q : Post []) (X : XPost)
    (hpre : SortDeducedPre h tmp lvl wsort)
    (hgt2 : ¬ h.tmp_len.toNat ≤ 2) (hle32 : h.tmp_len.toNat ≤ 32)
    (hsh_len : shS.length = h.tmp_len.toNat)
    (hperm : (m7Slice (loList shS) 1 h.tmp_len.toNat).Perm (m7Slice tmp 1 h.tmp_len.toNat))
    (hsort : ∀ a b, 1 ≤ a → a ≤ b → b < h.tmp_len.toNat →
      sortLvlAt lvl (loList shS) a ≤ sortLvlAt lvl (loList shS) b)
    (hmI : (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
      array (t := i64) h.wsort shS ⋆
      (Eq (h.At hp) ⋆
        array (t := i32) (h.wsort + BitVec.ofNat 64 (4 * (2 * h.tmp_len.toNat)))
          (wsort.drop (2 * h.tmp_len.toNat)) ⋆ R)) mI)
    (hQ : ∀ tmp' wsort' m',
      SortDeducedPost h tmp lvl wsort tmp' wsort' →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' →
      Q () m') :
    wp Γ Q X (sortInsUnpackSub h.tmp_len h.tmp_lits h.wsort) mI := by
  have htmp_ge : h.tmp_len.toNat ≤ tmp.length := Nat.le_trans hpre.tlen_le hpre.tmp_len
  have hw_ge : 2 * h.tmp_len.toNat ≤ wsort.length := by
    have := hpre.tlen_le; have := hpre.wsort_len; omega
  let R0 : Mem 64 → Prop := array (t := i32) h.level lvl ⋆ Eq (h.At hp) ⋆
    array (t := i32) (h.wsort + BitVec.ofNat 64 (4 * (2 * h.tmp_len.toNat)))
      (wsort.drop (2 * h.tmp_len.toNat)) ⋆ R
  have hm0 : (array (t := i32) h.tmp_lits tmp ⋆ array (t := i64) h.wsort shS ⋆ R0) mI := by
    dsimp [R0]; framecalc
  generalize hR0_eq : R0 = R1 at hm0
  unfold sortInsUnpackSub
  floop_inv
    (inv := fun (k, ()) mU =>
      ∃ tmpU, Unpack64Inv tmp shS h.tmp_len.toNat k.toNat tmpU ∧
        (array (t := i32) h.tmp_lits tmpU ⋆ array (t := i64) h.wsort shS ⋆ R1) mU)
    (μ := fun (k, ()) => h.tmp_len.toNat - k.toNat)
  · fjump
    exact ⟨tmp, ⟨rfl, by decide, by pruned_omega, rfl, fun _ _ => rfl,
      fun _ h1 h2 => by pruned_omega⟩, hm0⟩
  · rename_i mU _ tmpU hU hmU
    have hU_len := hU.len
    have hU_k1 := hU.k_ge1
    have hU_kle := hU.k_le
    sym =>
      fsteps_nogrp
      · tactic =>
          have hk1 : (k + 1).toNat = k.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
          pruned_omega
      · ftactic =>
          have hlt : k.toNat < h.tmp_len.toNat := ‹k.toNat < h.tmp_len.toNat›
          have hk8 : (k * 8#64).toNat / 8 = k.toNat := Lib.BvIndex.bv64_mul8_div8 (by pruned_omega)
          have hk4 : (k * 4#64).toNat / 4 = k.toNat := Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
          have hk1 : (k + 1).toNat = k.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
          have hget8 : shS[(k * 8#64).toNat / 8]'(by rw [hk8]; pruned_omega) =
              shS[k.toNat]'(by pruned_omega) := by congr 1
          refine ⟨tmpU.set k.toNat ((shS[k.toNat]'(by pruned_omega)).setWidth 32),
            ⟨by simp [hU_len], by pruned_omega, by pruned_omega,
              by rw [List.getElem?_set_ne (by pruned_omega)]; exact hU.head,
              fun q hq => by
                rw [List.getElem?_set_ne (by pruned_omega)]; exact hU.rest q (by pruned_omega),
              fun q hq1 hq2 => by
                by_cases hqk : q = k.toNat
                · subst hqk
                  rw [List.getElem?_set_self (by pruned_omega),
                    List.getElem?_eq_getElem (by simp [hsh_len, hlt]), loList_getElem]
                · rw [List.getElem?_set_ne (Ne.symm hqk)]
                  exact hU.copied q hq1 (by pruned_omega)⟩, ?_⟩
          have hset_eq : tmpU.set ((k * 4#64).toNat / 4)
              ((shS[(k * 8#64).toNat / 8]'(by rw [hk8]; pruned_omega)).setWidth 32) =
              tmpU.set k.toNat ((shS[k.toNat]'(by pruned_omega)).setWidth 32) := by
            rw [hget8]; congr 1
          rw [← hset_eq]; framecalc
      · fsteps_nogrp
        ftactic =>
          have hk_eq : k.toNat = h.tmp_len.toNat := by pruned_omega
          have hslice_eq : m7Slice tmpU 1 h.tmp_len.toNat =
              m7Slice (loList shS) 1 h.tmp_len.toNat := by
            apply List.ext_getElem
            · rw [m7Slice_length, m7Slice_length]
              simp only [loList_length, hsh_len]
              pruned_omega
            · intro p hp1 hp2
              rw [m7Slice_getElem, m7Slice_getElem]
              rw [m7Slice_length] at hp1
              have hc := hU.copied (1 + p) (by pruned_omega) (by pruned_omega)
              rw [List.getElem?_eq_getElem (by pruned_omega),
                List.getElem?_eq_getElem (by simp [hsh_len]; pruned_omega)] at hc
              exact Option.some.inj hc
          have hlvl_eq : ∀ q, 1 ≤ q → q < h.tmp_len.toNat →
              sortLvlAt lvl tmpU q = sortLvlAt lvl (loList shS) q := fun q hq1 hq2 => by
            dsimp only [sortLvlAt]
            rw [hU.copied q hq1 (by pruned_omega)]
          let wsort' := unpackU64ToU32 shS ++ wsort.drop (2 * h.tmp_len.toNat)
          have hw_len' : wsort'.length = wsort.length := by
            dsimp only [wsort']
            rw [List.length_append, unpackU64ToU32_length, hsh_len, List.length_drop]; pruned_omega
          refine hQ tmpU wsort' mU
            (sortDeducedPost_of_slice hpre (by pruned_omega) hU_len hw_len' hU.head
              (fun q hq => hU.rest q (by pruned_omega))
              (by rw [hslice_eq]; exact hperm)
              (fun a b ha hab hb => by
                rw [hlvl_eq a ha (Nat.lt_of_le_of_lt hab hb), hlvl_eq b (Nat.le_trans ha hab) hb]
                exact hsort a b ha hab hb)) ?_
          rw [← hR0_eq] at hmU
          dsimp only [R0, wsort'] at hmU ⊢
          rw [← array32_unpack64_prefix_replace h.wsort wsort shS h.tmp_len.toNat hsh_len]
          framecalc

private theorem sort_ins_inner_wp {Γ : Env} {Q : Post []} {X : XPost} {J_out : Cont [i64]}
    {h : FullHdr} {tmp lvl : List (BitVec 32)} {shI : List (BitVec 64)}
    {R1 : Mem 64 → Prop} {mI : Mem 64}
    {i x64 x64_raw kx_raw : BitVec 64}
    (hle32 : h.tmp_len.toNat ≤ 32) (hlt : i.toNat < h.tmp_len.toNat)
    (hI : Ins64OuterInv tmp lvl shI h.tmp_len.toNat i.toNat)
    (hx_pack : PackedEntry lvl x64)
    (hx_self : (loList shI).set i.toNat (x64.setWidth 32) = loList shI)
    (hmI : (array (t := i64) h.wsort shI ⋆ R1) mI)
    (hOut : ∀ (ys : Tup Val [i64]) (m' : Mem 64),
      h.tmp_len.toNat - ys.1.toNat < h.tmp_len.toNat - i.toNat →
      (∃ sh', Ins64OuterInv tmp lvl sh' h.tmp_len.toNat ys.1.toNat ∧
        (array (t := i64) h.wsort sh' ⋆ R1) m') →
      J_out ys m')
    (hx_raw : x64_raw = x64) (hkx_raw : kx_raw = x64 >>> 32#64) :
    wp Γ Q X (sortInsInnerSub h.wsort (J_out, ()) i x64_raw kx_raw) mI := by
  subst x64_raw; subst kx_raw
  have hi_len := hI.len
  have hi2 := hI.i_ge2
  unfold sortInsInnerSub
  floop_inv
    (inv := fun (j, ()) mJ =>
      ∃ shJ, Ins64InnerInv tmp lvl shJ x64 h.tmp_len.toNat i.toNat j.toNat ∧
        (array (t := i64) h.wsort shJ ⋆ R1) mJ)
    (μ := fun (j, ()) => j.toNat)
  · fjump
    exact ⟨shI, ⟨hi_len, by pruned_omega, Nat.le_refl _,
      by rw [hx_self]; exact hI.perm,
      fun q hq1 hq2 _ => hI.packed q hq1 hq2,
      fun a b ha hab hb _ hbj => hI.sorted a b ha hab (by pruned_omega),
      fun _ hk1 hk2 => by pruned_omega⟩, hmI⟩
  · rename_i mJ hIn shJ hJ hmJ
    have hj_len := hJ.len
    have hj1 := hJ.j_ge1
    have hj_le := hJ.j_le
    fjoin0 (fun mJ' =>
      ∃ shF, Ins64FinInv tmp lvl shF x64 h.tmp_len.toNat i.toNat j.toNat ∧
        (array (t := i64) h.wsort shF ⋆ R1) mJ')
    · rename_i _ mJ' shF hF hmF
      have hfJ := hF.inner
      have hf_len := hfJ.len
      have hj8 : (j * 8#64).toNat / 8 = j.toNat := Lib.BvIndex.bv64_mul8_div8 (by pruned_omega)
      have hi1 : (i + 1).toNat = i.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
      sym =>
        fsteps_nogrp
        · tactic =>
            pruned_omega
        · ftactic =>
            refine ⟨shF.set j.toNat x64,
              ⟨by simp [hf_len], by pruned_omega, by pruned_omega,
                by rw [loList_set]; exact hfJ.perm,
                fun q hq1 hq2 => by
                  by_cases hqj : q = j.toNat
                  · subst hqj
                    rw [List.getElem?_set_self (by pruned_omega), Option.getD_some]
                    exact hx_pack
                  · rw [List.getElem?_set_ne (Ne.symm hqj)]
                    exact hfJ.packed q hq1 hq2 hqj,
                fun a b ha hab hb => by
                  rw [loList_set]
                  exact m7_ins_place_sorted hfJ.j_ge1 hfJ.j_le
                    (by simp [hf_len]; pruned_omega)
                    hfJ.hole_sorted hF.prev_le hfJ.hi_ge a b ha hab (by pruned_omega)⟩, ?_⟩
            have hset_eq : shF.set ((j * 8#64).toNat / 8) x64 = shF.set j.toNat x64 := by congr 1
            rw [← hset_eq]; framecalc
    · rename_i Js_1 hJs_1
      sym =>
        fsteps_nogrp
        · tactic =>
            have hj1_nat : (j - 1).toNat = j.toNat - 1 :=
              Lib.BvIndex.bv64_sub1_toNat (by pruned_omega)
            pruned_omega
        · ftactic =>
            have hjgt : 1 < j.toNat := by
              have : (1 : BitVec 64).toNat < j.toNat := by assumption
              exact this
            have hj1_nat : (j - 1).toNat = j.toNat - 1 :=
              Lib.BvIndex.bv64_sub1_toNat (by pruned_omega)
            have hj1_nat' : (j - 1#64).toNat = j.toNat - 1 := hj1_nat
            have hj1_8 : ((j - 1#64) * 8#64).toNat / 8 = j.toNat - 1 := by
              rw [Lib.BvIndex.bv64_mul8_div8 (by rw [hj1_nat']; pruned_omega), hj1_nat']
            have hj8 : (j * 8#64).toNat / 8 = j.toNat :=
              Lib.BvIndex.bv64_mul8_div8 (by pruned_omega)
            have hj1_n8 :
                (2 ^ 64 - 1 % 2 ^ 64 + j.toNat) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
                  j.toNat - 1 :=
              nat_sub1_mul8_mod_div8 (by pruned_omega) (by pruned_omega)
            have hj_shJ : j.toNat < shJ.length := by pruned_omega
            have hj1_shJ : j.toNat - 1 < shJ.length := by pruned_omega
            have hp_j1 : PackedEntry lvl (shJ[j.toNat - 1]?.getD 0#64) :=
              hJ.packed (j.toNat - 1) (by pruned_omega) (by pruned_omega) (by pruned_omega)
            have hlt_prev :
                (lvl[(x64.setWidth 32).toNat / 2]?.getD 0#32).toNat <
                  sortLvlAt lvl (loList shJ) (j.toNat - 1) := by
              have hcmp :
                  (x64 >>> 32#64).toNat <
                    ((shJ[(2 ^ 64 - 1 % 2 ^ 64 + j.toNat) % 2 ^ 64 *
                          (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by rw [hj1_n8]; exact hj1_shJ)) >>>
                      (32 : BitVec 64)).toNat := by
                assumption
              have hgj :
                  shJ[(2 ^ 64 - 1 % 2 ^ 64 + j.toNat) % 2 ^ 64 *
                      (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by rw [hj1_n8]; exact hj1_shJ) =
                    shJ[j.toNat - 1]'hj1_shJ := by congr 1
              rw [hgj] at hcmp
              have hs1 : (x64 >>> 32#64).toNat = (x64 >>> 32).toNat := rfl
              have hs2 :
                  ((shJ[j.toNat - 1]'hj1_shJ) >>> (32 : BitVec 64)).toNat =
                    ((shJ[j.toNat - 1]'hj1_shJ) >>> 32).toNat := rfl
              rw [hs1, hs2, hx_pack, packedEntry_sortLvlAt hj1_shJ hp_j1] at hcmp
              exact hcmp
            have hstep := m7_ins_shift_inv (xs := loList shJ) hjgt hj_le
              (by simp [hj_len]; pruned_omega) hJ.hole_sorted hJ.hi_ge hlt_prev
            dsimp only at hstep
            have hlo_get : (loList shJ)[j.toNat - 1]?.getD 0#32 =
                (shJ[j.toNat - 1]'hj1_shJ).setWidth 32 := by
              rw [List.getElem?_eq_getElem (by rw [loList_length]; exact hj1_shJ),
                Option.getD_some, loList_getElem]
            rw [hlo_get] at hstep
            refine ⟨shJ.set j.toNat (shJ[j.toNat - 1]'hj1_shJ), ?_, ?_⟩
            · rw [hj1_nat]
              refine ⟨by simp [hj_len], by pruned_omega, by pruned_omega, ?_, ?_,
                by rw [loList_set]; exact hstep.1,
                by rw [loList_set]; exact hstep.2⟩
              · rw [loList_set, ← loList_getElem shJ hj1_shJ]
                exact (m7_shift_slice_perm (x64.setWidth 32) (by pruned_omega)
                  (by pruned_omega) (by pruned_omega) (by simp [hj_len])).trans hJ.perm
              · intro q hq1 hq2 _
                by_cases hqj : q = j.toNat
                · subst hqj
                  rw [List.getElem?_set_self hj_shJ, Option.getD_some]
                  rwa [List.getElem?_eq_getElem hj1_shJ, Option.getD_some] at hp_j1
                · rw [List.getElem?_set_ne (Ne.symm hqj)]
                  exact hJ.packed q hq1 hq2 hqj
            · have hget_j1 : shJ[((j - 1#64) * 8#64).toNat / 8]'(by rw [hj1_8]; exact hj1_shJ) =
                  shJ[j.toNat - 1]'hj1_shJ := by congr 1
              have hset_eq : shJ.set ((j * 8#64).toNat / 8)
                  (shJ[((j - 1#64) * 8#64).toNat / 8]'(by rw [hj1_8]; exact hj1_shJ)) =
                  shJ.set j.toNat (shJ[j.toNat - 1]'hj1_shJ) := by
                rw [hget_j1]; congr 1
              rw [← hset_eq]; framecalc
        · ftactic =>
            have hjgt : 1 < j.toNat := by
              have : (1 : BitVec 64).toNat < j.toNat := by assumption
              exact this
            have hj1_n8 :
                (2 ^ 64 - 1 % 2 ^ 64 + j.toNat) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
                  j.toNat - 1 :=
              nat_sub1_mul8_mod_div8 (by pruned_omega) (by pruned_omega)
            have hj1_shJ : j.toNat - 1 < shJ.length := by pruned_omega
            have hp_j1 : PackedEntry lvl (shJ[j.toNat - 1]?.getD 0#64) :=
              hJ.packed (j.toNat - 1) (by pruned_omega) (by pruned_omega) (by pruned_omega)
            have hnc :
                ¬ ((x64 >>> 32#64).toNat <
                    ((shJ[(2 ^ 64 - 1 % 2 ^ 64 + j.toNat) % 2 ^ 64 *
                          (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by rw [hj1_n8]; exact hj1_shJ)) >>>
                      (32 : BitVec 64)).toNat) := by
              assumption
            have hgj :
                shJ[(2 ^ 64 - 1 % 2 ^ 64 + j.toNat) % 2 ^ 64 *
                    (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by rw [hj1_n8]; exact hj1_shJ) =
                  shJ[j.toNat - 1]'hj1_shJ := by congr 1
            rw [hgj] at hnc
            have hs1 : (x64 >>> 32#64).toNat = (x64 >>> 32).toNat := rfl
            have hs2 :
                ((shJ[j.toNat - 1]'hj1_shJ) >>> (32 : BitVec 64)).toNat =
                  ((shJ[j.toNat - 1]'hj1_shJ) >>> 32).toNat := rfl
            rw [hs1, hs2, hx_pack, packedEntry_sortLvlAt hj1_shJ hp_j1] at hnc
            exact ⟨shJ, Ins64FinInv.mk hJ (fun _ => Nat.le_of_not_lt hnc), hmJ⟩
        · ftactic =>
            exact ⟨shJ, Ins64FinInv.mk hJ (fun hgt => absurd hgt (by pruned_omega)), hmJ⟩

private theorem sort_ins_after_pack_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort : List (BitVec 32)) (sh1 : List (BitVec 64))
    (R : Mem 64 → Prop) (mK : Mem 64) (Q : Post []) (X : XPost)
    (hpre : SortDeducedPre h tmp lvl wsort)
    (hgt2 : ¬ h.tmp_len.toNat ≤ 2) (hle32 : h.tmp_len.toNat ≤ 32)
    (hsh1_len : sh1.length = h.tmp_len.toNat)
    (hsh1_slice : m7Slice (loList sh1) 1 h.tmp_len.toNat = m7Slice tmp 1 h.tmp_len.toNat)
    (hsh1_pack : ∀ q, 1 ≤ q → q < h.tmp_len.toNat → PackedEntry lvl (sh1[q]?.getD 0#64))
    (hmK : (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
      array (t := i64) h.wsort sh1 ⋆
      (Eq (h.At hp) ⋆
        array (t := i32) (h.wsort + BitVec.ofNat 64 (4 * (2 * h.tmp_len.toNat)))
          (wsort.drop (2 * h.tmp_len.toNat)) ⋆ R)) mK)
    (hQ : ∀ tmp' wsort' m',
      SortDeducedPost h tmp lvl wsort tmp' wsort' →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' →
      Q () m') :
    wp Γ Q X (sortInsAfterPackSub h.tmp_len h.tmp_lits h.wsort) mK := by
  let R0 : Mem 64 → Prop := array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
    (Eq (h.At hp) ⋆
      array (t := i32) (h.wsort + BitVec.ofNat 64 (4 * (2 * h.tmp_len.toNat)))
        (wsort.drop (2 * h.tmp_len.toNat)) ⋆ R)
  have hm0 : (array (t := i64) h.wsort sh1 ⋆ R0) mK := by dsimp [R0]; framecalc
  generalize hR0_eq : R0 = R1 at hm0
  unfold sortInsAfterPackSub
  floop_inv
    (inv := fun (i, ()) mI =>
      ∃ shI, Ins64OuterInv tmp lvl shI h.tmp_len.toNat i.toNat ∧
        (array (t := i64) h.wsort shI ⋆ R1) mI)
    (μ := fun (i, ()) => h.tmp_len.toNat - i.toNat)
  · fjump
    exact ⟨sh1, ⟨hsh1_len, by decide, by pruned_omega, List.Perm.of_eq hsh1_slice,
      hsh1_pack, fun a b ha hab hb => by
        have heq : a = b := by pruned_omega
        subst heq; exact Nat.le_refl _⟩, hm0⟩
  · rename_i J_out mI hOut shI hI hmI
    have hi_len := hI.len
    have hi2 := hI.i_ge2
    have hi_le := hI.i_le
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlt : i.toNat < h.tmp_len.toNat := ‹i.toNat < h.tmp_len.toNat›
          have hi8 : (i * 8#64).toNat / 8 = i.toNat := Lib.BvIndex.bv64_mul8_div8 (by pruned_omega)
          sym =>
            fsteps_nogrp
            ftactic =>
              let x64 := shI[i.toNat]'(by pruned_omega)
              have hx_pack : PackedEntry lvl x64 := by
                have hp := hI.packed i.toNat (by pruned_omega) hlt
                rwa [List.getElem?_eq_getElem (by pruned_omega), Option.getD_some] at hp
              have hx_self : (loList shI).set i.toNat (x64.setWidth 32) = loList shI := by
                dsimp only [x64]
                rw [← loList_getElem shI (by pruned_omega), List.set_getElem_self]
              have hx_raw : shI[(i * 8#64).toNat / 8]'(by rw [hi8]; pruned_omega) = x64 := by
                dsimp only [x64]; congr 1
              have hkx_raw :
                  shI[(i * 8#64).toNat / 8]'(by rw [hi8]; pruned_omega) >>>
                    BitVec.signExtend 64 32#32 = x64 >>> 32#64 := by
                rw [hx_raw]; rfl
              exact sort_ins_inner_wp hle32 hlt hI hx_pack hx_self hmI hOut hx_raw hkx_raw
      · ftactic =>
          have hi_eq : i.toNat = h.tmp_len.toNat := by pruned_omega
          rw [← hR0_eq] at hmI
          dsimp only [R0] at hmI
          exact sort_ins_unpack_wp Γ hp h tmp lvl wsort shI R mI Q X hpre hgt2 hle32 hi_len
            hI.perm (by rw [← hi_eq]; exact hI.sorted) (by framecalc) hQ

set_option framecalc.foldPk false in
private theorem sort_ins_pack_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post []) (X : XPost) (kAfter : Expr Val Cont [])
    (hpre : SortDeducedPre h tmp lvl wsort)
    (hgt2 : ¬ h.tmp_len.toNat ≤ 2) (hle32 : h.tmp_len.toNat ≤ 32)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort ⋆ R) m)
    (hkAfter : ∀ (shK : List (BitVec 64)) (mK : Mem 64),
      shK.length = h.tmp_len.toNat →
      m7Slice (loList shK) 1 h.tmp_len.toNat = m7Slice tmp 1 h.tmp_len.toNat →
      (∀ q, 1 ≤ q → q < h.tmp_len.toNat → PackedEntry lvl (shK[q]?.getD 0#64)) →
      (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
        array (t := i64) h.wsort shK ⋆
        (Eq (h.At hp) ⋆
          array (t := i32) (h.wsort + BitVec.ofNat 64 (4 * (2 * h.tmp_len.toNat)))
            (wsort.drop (2 * h.tmp_len.toNat)) ⋆ R)) mK →
      wp Γ Q X kAfter mK) :
    wp Γ Q X (sortInsPackSub h.tmp_len h.tmp_lits h.level h.wsort kAfter) m := by
  have hpre0 := hpre
  obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre0
  have hw_ge : 2 * h.tmp_len.toNat ≤ wsort.length := by omega
  let sh0 := packU32ToU64 (wsort.take (2 * h.tmp_len.toNat))
  have hsh0_len : sh0.length = h.tmp_len.toNat := by
    dsimp only [sh0]; rw [packU32ToU64_length, List.length_take_of_le hw_ge]; omega
  let R0 : Mem 64 → Prop := Eq (h.At hp) ⋆
    array (t := i32) (h.wsort + BitVec.ofNat 64 (4 * (2 * h.tmp_len.toNat)))
      (wsort.drop (2 * h.tmp_len.toNat)) ⋆ R
  have hm0 : (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
      array (t := i64) h.wsort sh0 ⋆ R0) m := by
    dsimp only [R0, sh0]
    rw [array32_pack64_prefix_focus h.wsort wsort h.tmp_len.toNat hw_ge] at hm
    framecalc
  generalize hR0_eq : R0 = R1 at hm0
  unfold sortInsPackSub
  floop_inv
    (inv := fun (k, ()) mK =>
      ∃ shK, Pack64Inv tmp lvl h.tmp_len.toNat k.toNat shK ∧
        (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
          array (t := i64) h.wsort shK ⋆ R1) mK)
    (μ := fun (k, ()) => h.tmp_len.toNat - k.toNat)
  · fjump
    exact ⟨sh0, ⟨hsh0_len, by decide, by pruned_omega,
      by
        show m7Slice (loList sh0) 1 1 = m7Slice tmp 1 1
        rw [m7Slice_nil _ (Nat.le_refl 1), m7Slice_nil _ (Nat.le_refl 1)],
      fun _ h1 h2 => by pruned_omega⟩, hm0⟩
  · rename_i mK _ shK hK hmK
    have hK_len := hK.len
    have hK_k1 := hK.k_ge1
    have hK_kle := hK.k_le
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlt : k.toNat < h.tmp_len.toNat := ‹k.toNat < h.tmp_len.toNat›
          have hk4 : (k * 4#64).toNat / 4 = k.toNat :=
            Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
          have hk8 : (k * 8#64).toNat / 8 = k.toNat :=
            Lib.BvIndex.bv64_mul8_div8 (by pruned_omega)
          have hget_x : tmp[(k * 4#64).toNat / 4]'(by rw [hk4]; pruned_omega) =
              tmp[k.toNat]'(by pruned_omega) := by congr 1
          have hlvl_k :
              (BitVec.setWidth 64 (tmp[(k * 4#64).toNat / 4]'(by rw [hk4]; pruned_omega)) >>>
                (1 : Nat)).toNat < lvl.length := by
            rw [hget_x]
            exact sort_perm_lshr_lt htlen_le htmp_len rfl hlvl_len hlits_lt (List.Perm.refl _)
              hK_k1 hlt
        fsteps_nogrp
        · tactic =>
            have hk1 : (k + 1).toNat = k.toNat + 1 :=
              Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
            pruned_omega
        · ftactic =>
            have hk1 : (k + 1).toNat = k.toNat + 1 :=
              Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
            let x := tmp[k.toNat]'(by pruned_omega)
            have hx_div : x.toNat / 2 < lvl.length := by
              dsimp only [x]
              have := hlits_lt k.toNat hK_k1 hlt
              rw [List.getElem?_eq_getElem (by pruned_omega), Option.getD_some] at this
              pruned_omega
            let lx := lvl[x.toNat / 2]'hx_div
            have hlx_eq :
                lvl[((BitVec.setWidth 64 (tmp[(k * 4#64).toNat / 4]'(by
                  rw [hk4]; pruned_omega)) >>>
                  (1 : Nat)) * 4#64).toNat / 4]'(by
                    rw [sort_bv32_lshr1_mul4]; exact hlvl_k) = lx := by
              dsimp only [lx, x]
              congr 1
              rw [hget_x, sort_bv32_lshr1_mul4]
            have hpack_val :
                ((BitVec.setWidth 64
                    (lvl[((BitVec.setWidth 64 (tmp[(k * 4#64).toNat / 4]'(by
                      rw [hk4]; pruned_omega)) >>>
                      (1 : Nat)) * 4#64).toNat / 4]'(by
                        rw [sort_bv32_lshr1_mul4]; exact hlvl_k))) <<<
                  BitVec.signExtend 64 32#32) |||
                  BitVec.setWidth 64 (tmp[(k * 4#64).toNat / 4]'(by rw [hk4]; pruned_omega)) =
                u32PairToU64 x lx := by
              rw [hlx_eq, hget_x]; rfl
            have hpack_lo : (u32PairToU64 x lx).setWidth 32 = x :=
              u64ToU32Lo_u32PairToU64 x lx
            have hp_new : PackedEntry lvl (u32PairToU64 x lx) := by
              dsimp only [PackedEntry]
              rw [u32PairToU64_hi_toNat, hpack_lo, List.getElem?_eq_getElem hx_div,
                Option.getD_some]
            refine ⟨shK.set k.toNat (u32PairToU64 x lx),
              ⟨by simp [hK_len], by pruned_omega, by pruned_omega, ?_, ?_⟩, ?_⟩
            · rw [hk1, loList_set, hpack_lo,
                m7Slice_set_end _ _ hK_k1 (by simp [hK_len]; pruned_omega),
                m7Slice_append_succ tmp hK_k1 (by pruned_omega), hK.slice_eq]
            · intro q hq1 hq2
              by_cases hqk : q = k.toNat
              · subst hqk
                rw [List.getElem?_set_self (by pruned_omega), Option.getD_some]
                exact hp_new
              · rw [List.getElem?_set_ne (Ne.symm hqk)]
                exact hK.packed q hq1 (by pruned_omega)
            · have hset_eq :
                  shK.set ((k * 8#64).toNat / 8)
                    (((BitVec.setWidth 64
                        (lvl[((BitVec.setWidth 64
                            (tmp[(k * 4#64).toNat / 4]'(by rw [hk4]; pruned_omega)) >>>
                          (1 : Nat)) * 4#64).toNat / 4]'(by
                            rw [sort_bv32_lshr1_mul4]; exact hlvl_k))) <<<
                      BitVec.signExtend 64 32#32) |||
                      BitVec.setWidth 64 (tmp[(k * 4#64).toNat / 4]'(by rw [hk4]; pruned_omega))) =
                  shK.set k.toNat (u32PairToU64 x lx) := by
                rw [hpack_val]; congr 1
              rw [← hset_eq]; framecalc
      · ftactic =>
          have hk_eq : k.toNat = h.tmp_len.toNat := by pruned_omega
          rw [← hR0_eq] at hmK
          dsimp only [R0] at hmK
          exact hkAfter shK mK hK_len (by rw [← hk_eq]; exact hK.slice_eq)
            (fun q hq1 hq2 => hK.packed q hq1 (by omega)) (by framecalc)

private theorem sort_ins_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post []) (X : XPost)
    (hpre : SortDeducedPre h tmp lvl wsort)
    (hgt2 : ¬ h.tmp_len.toNat ≤ 2) (hle32 : h.tmp_len.toNat ≤ 32)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort ⋆ R) m)
    (hQ : ∀ tmp' wsort' m',
      SortDeducedPost h tmp lvl wsort tmp' wsort' →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' →
      Q () m') :
    Func.wp Γ kissat_sort_deduced_clause_body (hp, ()) m Q X := by
  have htlen_le := hpre.tlen_le
  sym =>
    fsteps_nogrp
    ftactic =>
      exact sort_ins_pack_wp Γ hp h tmp lvl wsort R m Q X _ hpre hgt2 hle32 hm
        fun shK mK hlen hsl hpk hmK =>
          sort_ins_after_pack_wp Γ hp h tmp lvl wsort shK R mK Q X hpre hgt2 hle32 hlen hsl hpk
            hmK hQ

private theorem minLvlRange_step {lvl tmp : List (BitVec 32)} {k : Nat} (hk : 2 ≤ k) :
    minLvlRange lvl tmp (k + 1) = min (minLvlRange lvl tmp k) (sortLvlAt lvl tmp k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

private theorem maxLvlRange_step {lvl tmp : List (BitVec 32)} {k : Nat} (hk : 2 ≤ k) :
    maxLvlRange lvl tmp (k + 1) = max (maxLvlRange lvl tmp k) (sortLvlAt lvl tmp k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

private structure CopyInv (tmp lvl wsort sh : List (BitVec 32))
    (tlen k : Nat) (minL maxL : BitVec 32) : Prop where
  len : sh.length = wsort.length
  k_ge2 : 2 ≤ k
  k_le : k ≤ tlen
  slice_eq : m7Slice sh 1 k = m7Slice tmp 1 k
  min_eq : minL.toNat = minLvlRange lvl tmp k
  max_eq : maxL.toNat = maxLvlRange lvl tmp k

private theorem copyInv_step {tmp lvl wsort sh : List (BitVec 32)} {tlen : Nat} {k : BitVec 64}
    {minL maxL minL' maxL' : BitVec 32}
    (hC : CopyInv tmp lvl wsort sh tlen k.toNat minL maxL)
    (hlt : k.toNat < tlen) (ht64 : tlen < 2 ^ 64) (ht : tlen ≤ tmp.length) (hw : tlen ≤ sh.length)
    (hmin' : minL'.toNat = min minL.toNat (sortLvlAt lvl tmp k.toNat))
    (hmax' : maxL'.toNat = max maxL.toNat (sortLvlAt lvl tmp k.toNat)) :
    CopyInv tmp lvl wsort (sh.set k.toNat (tmp[k.toNat]'(by omega))) tlen (k + 1).toNat
      minL' maxL' := by
  have hk1 : (k + 1).toNat = k.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
  have hk2 := hC.k_ge2
  refine ⟨by simp [hC.len], by omega, by omega, ?_, ?_, ?_⟩
  · rw [hk1, m7Slice_set_end _ _ (by omega) (by omega), m7Slice_append_succ _ (by omega) (by omega),
      hC.slice_eq]
  · rw [hk1, minLvlRange_step hk2, hmin', hC.min_eq]
  · rw [hk1, maxLvlRange_step hk2, hmax', hC.max_eq]

@[irreducible] private def hdrR (h : FullHdr) (hp : Val i64) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Eq (h.At hp) ⋆ R

private noncomputable abbrev sortZeroExpr {Val : Ty → Type} {Cont : List Ty → Type}
    (mv64 span pWsort : Val i64) (kNext : Expr Val Cont []) : Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun J48 =>
    .cons (fun x50 =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var x50.1, Arg.var span, ())) fun x51 =>
      .jnz (Arg.var x51.1)
        (.let_ (Op.mk (.add i64) (Arg.var mv64, Arg.var x50.1, ())) fun xidx =>
        .let_ (Op.mk (.mul i64) (Arg.var xidx.1, Arg.imm 4, ())) fun x52 =>
        .let_ (Op.mk (.add i64) (Arg.var pWsort, Arg.var x52.1, ())) fun x53 =>
        .store (t := i32) (Arg.imm 0) (Arg.var x53.1) (
          .let_ (Op.mk (.add i64) (Arg.var x50.1, Arg.imm 1, ())) fun x54 =>
          .jump J48.1 (Arg.var x54.1, ())))
        kNext)
    .nil)
    (fun J49 => .jump J49.1 (Arg.imm 0, ()))

private noncomputable abbrev sortHistExpr {Val : Ty → Type} {Cont : List Ty → Type}
    (mv64 n64 pLvl pWsort : Val i64) (minL : Val i32)
    (kNext : Expr Val Cont []) : Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun J55 =>
    .cons (fun x57 =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var x57.1, Arg.var n64, ())) fun x58 =>
      .jnz (Arg.var x58.1)
        (.let_ (Op.mk (.mul i64) (Arg.var x57.1, Arg.imm 4, ())) fun x59 =>
        .let_ (Op.mk (.add i64) (Arg.var pWsort, Arg.var x59.1, ())) fun x60 =>
        .load i32 (Arg.var x60.1) fun v61 =>
        .let_ (Op.mk (.zext 32 64) (Arg.var v61, ())) fun x62 =>
        .let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun x63 =>
        .let_ (Op.mk (.lshr i64) (Arg.var x62.1, Arg.var x63.1, ())) fun x64 =>
        .let_ (Op.mk (.mul i64) (Arg.var x64.1, Arg.imm 4, ())) fun x65 =>
        .let_ (Op.mk (.add i64) (Arg.var pLvl, Arg.var x65.1, ())) fun x66 =>
        .load i32 (Arg.var x66.1) fun v67 =>
        .let_ (Op.mk (.zext 32 64) (Arg.var v67, ())) fun x68 =>
        .let_ (Op.mk (.zext 32 64) (Arg.var minL, ())) fun x69 =>
        .let_ (Op.mk (.sub i64) (Arg.var x68.1, Arg.var x69.1, ())) fun x70 =>
        .let_ (Op.mk (.add i64) (Arg.var mv64, Arg.var x70.1, ())) fun xidx1 =>
        .let_ (Op.mk (.mul i64) (Arg.var xidx1.1, Arg.imm 4, ())) fun x71 =>
        .let_ (Op.mk (.add i64) (Arg.var pWsort, Arg.var x71.1, ())) fun x72 =>
        .let_ (Op.mk (.add i64) (Arg.var mv64, Arg.var x70.1, ())) fun xidx2 =>
        .let_ (Op.mk (.mul i64) (Arg.var xidx2.1, Arg.imm 4, ())) fun x73 =>
        .let_ (Op.mk (.add i64) (Arg.var pWsort, Arg.var x73.1, ())) fun x74 =>
        .load i32 (Arg.var x74.1) fun v75 =>
        .let_ (Op.mk (.add i32) (Arg.var v75, Arg.imm 1, ())) fun x76 =>
        .store (t := i32) (Arg.var x76.1) (Arg.var x72.1) (
          .let_ (Op.mk (.add i64) (Arg.var x57.1, Arg.imm 1, ())) fun x77 =>
          .jump J55.1 (Arg.var x77.1, ())))
        kNext)
    .nil)
    (fun J56 => .jump J56.1 (Arg.imm 1, ()))

private noncomputable abbrev sortPrefExpr {Val : Ty → Type} {Cont : List Ty → Type}
    (mv64 span pWsort : Val i64) (kNext : Expr Val Cont []) : Expr Val Cont [] :=
  .group (sig := [[i64, i64]]) (fun J78 =>
    .cons (fun x80 =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var x80.1, Arg.var span, ())) fun x81 =>
      .jnz (Arg.var x81.1)
        (.let_ (Op.mk (.add i64) (Arg.var mv64, Arg.var x80.1, ())) fun xidx1 =>
        .let_ (Op.mk (.mul i64) (Arg.var xidx1.1, Arg.imm 4, ())) fun x82 =>
        .let_ (Op.mk (.add i64) (Arg.var pWsort, Arg.var x82.1, ())) fun x83 =>
        .load i32 (Arg.var x83.1) fun v84 =>
        .let_ (Op.mk (.add i64) (Arg.var mv64, Arg.var x80.1, ())) fun xidx2 =>
        .let_ (Op.mk (.mul i64) (Arg.var xidx2.1, Arg.imm 4, ())) fun x85 =>
        .let_ (Op.mk (.add i64) (Arg.var pWsort, Arg.var x85.1, ())) fun x86 =>
        .let_ (Op.mk (.trunc 64 32) (Arg.var x80.2.1, ())) fun x87 =>
        .store (t := i32) (Arg.var x87.1) (Arg.var x86.1) (
          .let_ (Op.mk (.zext 32 64) (Arg.var v84, ())) fun x88 =>
          .let_ (Op.mk (.add i64) (Arg.var x80.2.1, Arg.var x88.1, ())) fun x89 =>
          .let_ (Op.mk (.add i64) (Arg.var x80.1, Arg.imm 1, ())) fun x90 =>
          .jump J78.1 (Arg.var x90.1, Arg.var x89.1, ())))
        kNext)
    .nil)
    (fun J79 => .jump J79.1 (Arg.imm 0, Arg.imm 1, ()))

private noncomputable abbrev sortScatExpr {Val : Ty → Type} {Cont : List Ty → Type}
    (mv64 n64 pTmp pLvl pWsort : Val i64) (minL : Val i32)
    (kNext : Expr Val Cont []) : Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun J91 =>
    .cons (fun x93 =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var x93.1, Arg.var n64, ())) fun x94 =>
      .jnz (Arg.var x94.1)
        (.let_ (Op.mk (.mul i64) (Arg.var x93.1, Arg.imm 4, ())) fun x95 =>
        .let_ (Op.mk (.add i64) (Arg.var pWsort, Arg.var x95.1, ())) fun x96 =>
        .load i32 (Arg.var x96.1) fun v97 =>
        .let_ (Op.mk (.zext 32 64) (Arg.var v97, ())) fun x98 =>
        .let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun x99 =>
        .let_ (Op.mk (.lshr i64) (Arg.var x98.1, Arg.var x99.1, ())) fun x100 =>
        .let_ (Op.mk (.mul i64) (Arg.var x100.1, Arg.imm 4, ())) fun x101 =>
        .let_ (Op.mk (.add i64) (Arg.var pLvl, Arg.var x101.1, ())) fun x102 =>
        .load i32 (Arg.var x102.1) fun v103 =>
        .let_ (Op.mk (.zext 32 64) (Arg.var v103, ())) fun x104 =>
        .let_ (Op.mk (.zext 32 64) (Arg.var minL, ())) fun x105 =>
        .let_ (Op.mk (.sub i64) (Arg.var x104.1, Arg.var x105.1, ())) fun x106 =>
        .let_ (Op.mk (.add i64) (Arg.var mv64, Arg.var x106.1, ())) fun xidx1 =>
        .let_ (Op.mk (.mul i64) (Arg.var xidx1.1, Arg.imm 4, ())) fun x107 =>
        .let_ (Op.mk (.add i64) (Arg.var pWsort, Arg.var x107.1, ())) fun x108 =>
        .load i32 (Arg.var x108.1) fun v109 =>
        .let_ (Op.mk (.zext 32 64) (Arg.var v109, ())) fun x110 =>
        .let_ (Op.mk (.add i64) (Arg.var mv64, Arg.var x106.1, ())) fun xidx2 =>
        .let_ (Op.mk (.mul i64) (Arg.var xidx2.1, Arg.imm 4, ())) fun x111 =>
        .let_ (Op.mk (.add i64) (Arg.var pWsort, Arg.var x111.1, ())) fun x112 =>
        .let_ (Op.mk (.add i64) (Arg.var x110.1, Arg.imm 1, ())) fun x113 =>
        .let_ (Op.mk (.trunc 64 32) (Arg.var x113.1, ())) fun x114 =>
        .store (t := i32) (Arg.var x114.1) (Arg.var x112.1) (
          .let_ (Op.mk (.mul i64) (Arg.var x110.1, Arg.imm 4, ())) fun x115 =>
          .let_ (Op.mk (.add i64) (Arg.var pTmp, Arg.var x115.1, ())) fun x116 =>
          .store (t := i32) (Arg.var v97) (Arg.var x116.1) (
            .let_ (Op.mk (.add i64) (Arg.var x93.1, Arg.imm 1, ())) fun x117 =>
            .jump J91.1 (Arg.var x117.1, ()))))
        kNext)
    .nil)
    (fun J92 => .jump J92.1 (Arg.imm 1, ()))

private noncomputable abbrev sortTailExpr {Val : Ty → Type} {Cont : List Ty → Type}
    (n64 mv64 pTmp pLvl pWsort : Val i64) (minL maxL : Val i32) : Expr Val Cont [] :=
  .let_ (Op.mk (.zext 32 64) (Arg.var maxL, ())) fun t1 =>
  .let_ (Op.mk (.zext 32 64) (Arg.var minL, ())) fun t2 =>
  .let_ (Op.mk (.sub i64) (Arg.var t1.1, Arg.var t2.1, ())) fun t3 =>
  .let_ (Op.mk (.add i64) (Arg.var t3.1, Arg.imm 1, ())) fun sp =>
  .let_ (Op.mk (.sub i64) (Arg.var n64, Arg.imm 1, ())) fun nn =>
  .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var sp.1, Arg.imm 1, ())) fun c1 =>
  .jnz (Arg.var c1.1) (.ret ())
    (.group (sig := [[]]) (fun _ =>
      .cons (fun _ => sortSortMergeExpr n64 nn.1 pTmp pLvl pWsort) .nil)
      (fun J =>
        .let_ (Op.mk (.cmp .ule i64 .bool rfl) (Arg.var sp.1, Arg.var mv64, ())) fun c2 =>
        .jnz (Arg.var c2.1)
          (.let_ (Op.mk (.sext 32 64) (Arg.imm 2, ())) fun t4 =>
          .let_ (Op.mk (.shl i64) (Arg.var nn.1, Arg.var t4.1, ())) fun t5 =>
          .let_ (Op.mk (.cmp .ule i64 .bool rfl) (Arg.var sp.1, Arg.var t5.1, ())) fun c3 =>
          .jnz (Arg.var c3.1)
            (sortZeroExpr mv64 sp.1 pWsort
              (sortHistExpr mv64 n64 pLvl pWsort minL
                (sortPrefExpr mv64 sp.1 pWsort
                  (sortScatExpr mv64 n64 pTmp pLvl pWsort minL (.ret ())))))
            (.jump J.1 ()))
          (.jump J.1 ())))

@[irreducible] private def sortTailCont (Γ : Env) (Q : Post []) (X : XPost) (h : FullHdr)
    (minL maxL : BitVec 32) (mC : Mem 64) : Prop :=
  wp Γ Q X (sortTailExpr h.tmp_len h.max_vars h.tmp_lits h.level h.wsort minL maxL) mC

private theorem sort_copy_loop_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort : List (BitVec 32)) (R : Mem 64 → Prop) (m0 : Mem 64)
    (Q : Post []) (X : XPost) (l1 : BitVec 32)
    (kTail : Tup Val [i32, i32, i64] → Expr Val Cont [])
    (hpre : SortDeducedPre h tmp lvl wsort)
    (hgt32 : ¬ h.tmp_len.toNat ≤ 32)
    (hl1_nat : l1.toNat = sortLvlAt lvl tmp 1)
    (hm0 : (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.wsort (wsort.set 1 (tmp[1]'(by
        have := hpre.tlen_le; have := hpre.tmp_len; omega))) ⋆ hdrR h hp R) m0)
    (hkTail : ∀ minL maxL k sh mC,
      sh.length = wsort.length →
      m7Slice sh 1 h.tmp_len.toNat = m7Slice tmp 1 h.tmp_len.toNat →
      minL.toNat = minLvlRange lvl tmp h.tmp_len.toNat →
      maxL.toNat = maxLvlRange lvl tmp h.tmp_len.toNat →
      (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort sh ⋆ hdrR h hp R) mC →
      wp Γ Q X (kTail (minL, maxL, k, ())) mC) :
    wp Γ Q X (sortCopySub h.tmp_len h.tmp_lits h.level h.wsort l1 kTail) m0 := by
  have hpre0 := hpre
  obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre0
  unfold sortCopySub
  floop_inv
    (inv := fun (minL, maxL, k, ()) mC =>
      ∃ sh, CopyInv tmp lvl wsort sh h.tmp_len.toNat k.toNat minL maxL ∧
        (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
          array (t := i32) h.wsort sh ⋆ hdrR h hp R) mC)
    (μ := fun (_, _, k, ()) => h.tmp_len.toNat - k.toNat)
  · fjump
    refine ⟨wsort.set 1 (tmp[1]'(by pruned_omega)),
      ⟨by simp, by decide, by pruned_omega, ?_, hl1_nat, hl1_nat⟩, hm0⟩
    rw [show BitVec.toNat 2 = 1 + 1 from rfl,
      m7Slice_set_end _ _ (by decide) (by pruned_omega),
      m7Slice_nil _ (by decide), m7Slice_append_succ _ (by decide) (by pruned_omega),
      m7Slice_nil _ (by decide)]
  · rename_i mC _ sh hC hmC
    have hlenC := hC.len
    have hk2 := hC.k_ge2
    have hk_le := hC.k_le
    sym =>
      fstep
      fstep
      · fsteps_nogrp
        · ftactic =>
            have hlt : k.toNat < h.tmp_len.toNat := ‹k.toNat < h.tmp_len.toNat›
            have hk4 : (k * 4#64).toNat / 4 = k.toNat :=
              Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
            have hlvl_k : (BitVec.setWidth 64 (tmp[(k * 4#64).toNat / 4]'(by
                rw [hk4]; pruned_omega)) >>>
                (1 : Nat)).toNat < lvl.length := by
              have hget : tmp[(k * 4#64).toNat / 4]'(by rw [hk4]; pruned_omega) =
                  tmp[k.toNat]'(by pruned_omega) := by
                congr 1
              rw [hget]
              exact sort_perm_lshr_lt htlen_le htmp_len rfl hlvl_len hlits_lt (List.Perm.refl _)
                (by pruned_omega) hlt
          fsteps
          all_goals
            tactic =>
              have hlt : k.toNat < h.tmp_len.toNat := ‹k.toNat < h.tmp_len.toNat›
              have hk1 : (k + 1).toNat = k.toNat + 1 :=
                Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
              first
              | pruned_omega
              | ( have hk_lt : (tmp[k.toNat]'(by pruned_omega)).toNat < 2 * lvl.length := by
                    have := hlits_lt k.toNat (by pruned_omega) hlt
                    rw [List.getElem?_eq_getElem (by pruned_omega), Option.getD_some] at this
                    pruned_omega
                  have hk4 : (k * 4#64).toNat / 4 = k.toNat :=
                    Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
                  have hk4n : k.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = k.toNat := by
                    have h4 : 4 % 2 ^ 64 = 4 := rfl
                    rw [h4, Nat.mul_comm, Nat.mod_eq_of_lt (by pruned_omega)]
                    exact Nat.mul_div_right _ (by decide : 0 < 4)
                  try simp only [hk4, hk4n] at *
                  try simp only [sort_lvl_get_nat] at *
                  have hsh_eq : sh.set ((k * 4#64).toNat / 4)
                      (tmp[(k * 4#64).toNat / 4]'(by pruned_omega)) =
                      sh.set k.toNat (tmp[k.toNat]'(by pruned_omega)) := by
                    congr 1; congr 1
                  refine ⟨_, hsh_eq ▸ copyInv_step hC hlt h.tmp_len.isLt
                      (by pruned_omega) (by pruned_omega)
                      (by (try simp only [sort_lvl_get_bv]);
                          (try rw [sort_lvl_get_bv_eq (k := k.toNat) hk4]); pruned_omega)
                      (by (try simp only [sort_lvl_get_bv]);
                          (try rw [sort_lvl_get_bv_eq (k := k.toNat) hk4]); pruned_omega), ?_⟩
                  framecalc )
      · ftactic =>
          have hk_eq : k.toNat = h.tmp_len.toNat := by pruned_omega
          exact hkTail minL maxL k sh mC hlenC (hk_eq ▸ hC.slice_eq) (hk_eq ▸ hC.min_eq)
            (hk_eq ▸ hC.max_eq) hmC

private theorem sort_copy_to_tail_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post []) (X : XPost)
    (hpre : SortDeducedPre h tmp lvl wsort)
    (hgt32 : ¬ h.tmp_len.toNat ≤ 32)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort ⋆ R) m)
    (hTail : ∀ minL maxL sh mC,
      sh.length = wsort.length →
      m7Slice sh 1 h.tmp_len.toNat = m7Slice tmp 1 h.tmp_len.toNat →
      minL.toNat = minLvlRange lvl tmp h.tmp_len.toNat →
      maxL.toNat = maxLvlRange lvl tmp h.tmp_len.toNat →
      (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort sh ⋆ hdrR h hp R) mC →
      sortTailCont Γ Q X h minL maxL mC) :
    Func.wp Γ kissat_sort_deduced_clause_body (hp, ()) m Q X := by
  have hpre0 := hpre
  obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre0
  sym =>
    fsteps_nogrp
    ftactic =>
      have hl1_lt : (BitVec.setWidth 64 (tmp[4 / 4]'(by omega)) >>> (1 : Nat)).toNat <
          lvl.length :=
        sort_perm_lshr_lt htlen_le htmp_len rfl hlvl_len hlits_lt (List.Perm.refl _)
          (by omega) (by omega)
    fsteps_nogrp
    ftactic =>
      have hm0 : (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
          array (t := i32) h.wsort (wsort.set 1 (tmp[1]'(by omega))) ⋆ hdrR h hp R)
          (Mem.storeInt m (h.wsort + 4#64) 4 (BitVec.toInt (tmp[1]'(by omega)))) := by
        unfold hdrR; framecalc
      have hl1_nat :
          (lvl[(BitVec.setWidth 64 (tmp[4 / 4]'(by omega)) >>> (1 : Nat) * 4#64).toNat / 4]'(by
            rw [sort_bv32_lshr1_mul4]; exact hl1_lt)).toNat = sortLvlAt lvl tmp 1 :=
        sort_lvl_get_bv_eq (hk := by omega) rfl
      refine sort_copy_loop_wp Γ hp h tmp lvl wsort R _ Q X _ _ hpre hgt32 hl1_nat hm0 ?_
      intro minL maxL _ sh mC hlenC hsl hmin_eq hmax_eq hmC
      have hres := hTail minL maxL sh mC hlenC hsl hmin_eq hmax_eq hmC
      unfold sortTailCont at hres
      exact hres

private theorem sort_span1_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post []) (X : XPost)
    (hpre : SortDeducedPre h tmp lvl wsort)
    (hgt32 : ¬ h.tmp_len.toNat ≤ 32)
    (hspan1 : sortLvlSpan lvl tmp h.tmp_len.toNat = 1)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort ⋆ R) m)
    (hQ : ∀ tmp' wsort' m',
      SortDeducedPost h tmp lvl wsort tmp' wsort' →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' →
      Q () m') :
    Func.wp Γ kissat_sort_deduced_clause_body (hp, ()) m Q X := by
  refine sort_copy_to_tail_wp Γ hp h tmp lvl wsort R m Q X hpre hgt32 hm ?_
  intro minL maxL sh mC hlenC _ hmin_eq hmax_eq hmC
  unfold sortTailCont
  have h1 := min_le_maxLvlRange lvl tmp h.tmp_len.toNat
  have h2 := maxLvlRange_lt_pow32 lvl tmp h.tmp_len.toNat
  dsimp [sortLvlSpan] at hspan1
  have hsp1 : (maxL.setWidth 64 - minL.setWidth 64 + 1#64) = 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [Lib.BvIndex.bv64_add1_toNat (by
        rw [Lib.BvIndex.bv64_sub_toNat (by
            rw [Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat]; omega),
          Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat]; omega),
      Lib.BvIndex.bv64_sub_toNat (by
        rw [Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat]; omega),
      Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat]
    change maxL.toNat - minL.toNat + 1 = 1
    omega
  dsimp only [sortTailExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine hQ tmp sh mC (sortDeducedPost_of_slice hpre (by pruned_omega) rfl hlenC
        rfl (fun _ _ => rfl) (List.Perm.refl _)
        (sortLvlSpan_eq1_sorted (by omega) hspan1)) ?_
      unfold hdrR at hmC; framecalc

private theorem m7Slice_eq_getElem {tmp sh : List (BitVec 32)} {tlen k : Nat}
    (hsl : m7Slice sh 1 tlen = m7Slice tmp 1 tlen)
    (hk1 : 1 ≤ k) (hk2 : k < tlen) (hsh : tlen ≤ sh.length) (ht : tlen ≤ tmp.length) :
    sh[k]'(by omega) = tmp[k]'(by omega) := by
  have hlen : (m7Slice sh 1 tlen).length = tlen - 1 := by rw [m7Slice_length]; omega
  have h1 := m7Slice_getElem sh (lo := 1) (hi := tlen) (k := k - 1) (by rw [hlen]; omega)
  have h2 := m7Slice_getElem tmp (lo := 1) (hi := tlen) (k := k - 1) (by rw [← hsl, hlen]; omega)
  simp only [hsl] at h1
  have h3 := h1.symm.trans h2
  have hk_eq : 1 + (k - 1) = k := by omega
  simp only [hk_eq] at h3
  exact h3

private structure CountZeroInv (tmp wsort sh : List (BitVec 32)) (tlen mv span b : Nat) : Prop where
  len : sh.length = wsort.length
  slice : m7Slice sh 1 tlen = m7Slice tmp 1 tlen
  b_le : b ≤ span
  zeroed : ∀ q < b, sh[mv + q]? = some 0#32

private structure CountHistInv (tmp lvl wsort sh : List (BitVec 32))
    (tlen mv minL span k : Nat) : Prop where
  len : sh.length = wsort.length
  slice : m7Slice sh 1 tlen = m7Slice tmp 1 tlen
  k_ge1 : 1 ≤ k
  k_le : k ≤ tlen
  hist : ∀ b < span, (sh[mv + b]?.getD 0#32).toNat = m7BktCnt lvl minL (m7Slice tmp 1 k) b

private theorem countHistInv_step {tmp lvl wsort sh : List (BitVec 32)}
    {tlen mv minL span k b0 : Nat}
    (hH : CountHistInv tmp lvl wsort sh tlen mv minL span k)
    (hk : k < tlen) (htl : tlen ≤ mv) (htmv : mv ≤ tmp.length)
    (hsmv : span ≤ mv) (hw : 2 * mv ≤ wsort.length) (hmv32 : mv < 2 ^ 32)
    (hb0_eq : b0 = m7Bkt lvl minL (tmp[k]'(by omega))) (hb0_lt : b0 < span) :
    let v := sh[mv + b0]'(by rw [hH.len]; omega)
    CountHistInv tmp lvl wsort (sh.set (mv + b0) (v + 1#32)) tlen mv minL span (k + 1) := by
  intro v
  have hsh_len : mv + b0 < sh.length := by rw [hH.len]; omega
  have hv_lt : v.toNat + 1 < 2 ^ 32 := by
    have hv_eq : v.toNat = m7BktCnt lvl minL (m7Slice tmp 1 k) b0 := by
      rw [← hH.hist b0 hb0_lt, List.getElem?_eq_getElem hsh_len, Option.getD_some]
    have hcnt := m7BktCnt_le lvl minL (m7Slice tmp 1 k) b0
    have hml : (m7Slice tmp 1 k).length = k - 1 := by rw [m7Slice_length]; omega
    omega
  dsimp only [v] at hv_lt ⊢
  refine ⟨by simp [hH.len], ?_, by omega, by omega, ?_⟩
  · rw [m7Slice_set_outside _ _ (Or.inr (by omega)), hH.slice]
  · intro b hb
    rw [m7Slice_append_succ tmp hH.k_ge1 (by omega), m7BktCnt_append_list]
    by_cases hbb : b = b0
    · subst hbb
      rw [List.getElem?_set_self hsh_len, Option.getD_some, ← hH.hist b hb,
        List.getElem?_eq_getElem hsh_len, Option.getD_some]
      rw [Lib.BvIndex.bv32_add1_toNat hv_lt]
      simp [m7BktCnt, ← hb0_eq]
    · rw [List.getElem?_set_ne (by omega : mv + b0 ≠ mv + b), hH.hist b hb]
      have h0 : m7BktCnt lvl minL [tmp[k]'(by omega)] b = 0 := by
        simp [m7BktCnt, ← hb0_eq, Ne.symm hbb]
      omega

private structure CountPrefInv (tmp lvl wsort sh : List (BitVec 32))
    (tlen mv minL span b pos : Nat) : Prop where
  len : sh.length = wsort.length
  slice : m7Slice sh 1 tlen = m7Slice tmp 1 tlen
  b_le : b ≤ span
  pos_eq : pos = m7PrefixStart (m7BktCnt lvl minL (m7Slice tmp 1 tlen)) b
  pref : ∀ q < b, (sh[mv + q]?.getD 0#32).toNat =
    m7PrefixStart (m7BktCnt lvl minL (m7Slice tmp 1 tlen)) q
  suf : ∀ q, b ≤ q → q < span → (sh[mv + q]?.getD 0#32).toNat =
    m7BktCnt lvl minL (m7Slice tmp 1 tlen) q

private theorem countPrefInv_step {tmp lvl wsort sh : List (BitVec 32)}
    {tlen mv span b pos : Nat}
    (hP : CountPrefInv tmp lvl wsort sh tlen mv (minLvlRange lvl tmp tlen) span b pos)
    (hb : b < span) (ht2 : 2 ≤ tlen) (htl : tlen ≤ mv) (htmv : mv ≤ tmp.length)
    (hsmv : span ≤ mv) (hw : 2 * mv ≤ wsort.length) (hmv32 : mv < 2 ^ 32)
    (hsp : span = sortLvlSpan lvl tmp tlen) :
    let _tot := m7BktCnt lvl (minLvlRange lvl tmp tlen) (m7Slice tmp 1 tlen)
    let c := sh[mv + b]'(by rw [hP.len]; omega)
    CountPrefInv tmp lvl wsort (sh.set (mv + b) (BitVec.ofNat 32 pos))
      tlen mv (minLvlRange lvl tmp tlen) span (b + 1) (pos + c.toNat) := by
  intro tot c
  have htmp_len : tlen ≤ tmp.length := Nat.le_trans htl htmv
  have hsh_len : mv + b < sh.length := by rw [hP.len]; omega
  have hc_eq : c.toNat = tot b := by
    dsimp only [tot]
    rw [← hP.suf b (Nat.le_refl b) hb, List.getElem?_eq_getElem hsh_len, Option.getD_some]
  have hs_end : m7PrefixStart tot span = tlen :=
    hsp ▸ m7PrefixStart_bkt_span (lvl := lvl) ht2 htmp_len
  have hpos_le : pos ≤ tlen := by
    have h1 : pos ≤ m7PrefixStart tot span := by
      rw [hP.pos_eq]; exact m7PrefixStart_mono (tot := tot) (Nat.le_of_lt hb)
    omega
  refine ⟨by simp [hP.len], ?_, by omega, ?_, ?_, ?_⟩
  · rw [m7Slice_set_outside _ _ (Or.inr (by omega)), hP.slice]
  · rw [hP.pos_eq, hc_eq, m7PrefixStart_succ]
  · intro q hq
    by_cases hqb : q = b
    · subst hqb
      rw [List.getElem?_set_self hsh_len, Option.getD_some, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : pos < 2 ^ 32), hP.pos_eq]
    · rw [List.getElem?_set_ne (by omega : mv + b ≠ mv + q)]
      exact hP.pref q (by omega)
  · intro q hq1 hq2
    rw [List.getElem?_set_ne (by omega : mv + b ≠ mv + q)]
    exact hP.suf q (by omega) hq2

private theorem sort_bkt_bv_toNat {tmp lvl sh : List (BitVec 32)} {k k' minL0 : Nat}
    {minL : BitVec 32} {hk : k < sh.length} {hk' : k' < tmp.length} {hl : _ < lvl.length}
    (hsh : sh[k]'hk = tmp[k']'hk') (hmin : minL.toNat = minL0)
    (hle : minL0 ≤ (lvl[(tmp[k']'hk').toNat / 2]?.getD 0#32).toNat) :
    (BitVec.setWidth 64 (lvl[(BitVec.setWidth 64 (sh[k]'hk) >>> (1 : Nat) * 4#64).toNat / 4]'hl) -
      BitVec.setWidth 64 minL).toNat = m7Bkt lvl minL0 (tmp[k']'hk') := by
  have hl' : (BitVec.setWidth 64 (tmp[k']'hk') >>> (1 : Nat) * 4#64).toNat / 4 < lvl.length := by
    simpa only [← hsh] using hl
  have hlv := sort_lvl_get_bv_eq (xs := tmp) (lvl := lvl) (i := k') (k := k')
    (hi := hk') (hk := hk') (hl := hl') rfl
  have hlv' : (lvl[(BitVec.setWidth 64 (sh[k]'hk) >>> (1 : Nat) * 4#64).toNat / 4]'hl).toNat =
      (lvl[(tmp[k']'hk').toNat / 2]?.getD 0#32).toNat := by
    have heq : (lvl[(BitVec.setWidth 64 (sh[k]'hk) >>> (1 : Nat) * 4#64).toNat / 4]'hl).toNat =
        (lvl[(BitVec.setWidth 64 (tmp[k']'hk') >>> (1 : Nat) * 4#64).toNat / 4]'hl').toNat := by
      congr 1; simp only [hsh]
    dsimp only [sortLvlAt] at hlv
    rw [List.getElem?_eq_getElem hk', Option.getD_some] at hlv
    exact heq.trans hlv
  dsimp only [m7Bkt]
  rw [Lib.BvIndex.bv64_sub_toNat (by
      rw [Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat]; omega),
    Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat, hlv', hmin]

private theorem sort_bkt_idx_eq (mv : BitVec 64) {lvlVal minL : BitVec 32} {b0 span0 : Nat}
    (hb : (BitVec.setWidth 64 lvlVal - BitVec.setWidth 64 minL).toNat = b0)
    (hmv : mv.toNat < 2 ^ 32) (hsmv : span0 ≤ mv.toNat) (hb_lt : b0 < span0) :
    ((mv + (BitVec.setWidth 64 lvlVal - BitVec.setWidth 64 minL)) * 4#64).toNat / 4 =
      mv.toNat + b0 := by
  have hadd := Lib.BvIndex.bv64_add_toNat
    (a := mv) (b := BitVec.setWidth 64 lvlVal - BitVec.setWidth 64 minL) (by omega)
  rw [Lib.BvIndex.bv64_mul4_div4 (by rw [hadd]; omega), hadd, hb]

private theorem sort_bkt_idx_lt (mv : BitVec 64) {lvlVal minL : BitVec 32}
    {b0 span0 shLen : Nat}
    (hb : (BitVec.setWidth 64 lvlVal - BitVec.setWidth 64 minL).toNat = b0)
    (hmv : mv.toNat < 2 ^ 32) (hsmv : span0 ≤ mv.toNat) (hb_lt : b0 < span0)
    (hsh : 2 * mv.toNat ≤ shLen) :
    ((mv + (BitVec.setWidth 64 lvlVal - BitVec.setWidth 64 minL)) * 4#64).toNat / 4 < shLen := by
  rw [sort_bkt_idx_eq mv hb hmv hsmv hb_lt]; omega

private theorem sort_zero_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort sh : List (BitVec 32)) (R : Mem 64 → Prop) (mC : Mem 64)
    (Q : Post []) (X : XPost) (sp : BitVec 64) (kNext : Expr Val Cont [])
    (hmv : h.max_vars.toNat < 2 ^ 32) (htlen_le : h.tmp_len.toNat ≤ h.max_vars.toNat)
    (hwsort_len : 2 * h.max_vars.toNat ≤ wsort.length)
    (hsh_len : sh.length = wsort.length)
    (hslice : m7Slice sh 1 h.tmp_len.toNat = m7Slice tmp 1 h.tmp_len.toNat)
    (hsp_mv : sp.toNat ≤ h.max_vars.toNat)
    (hmC : (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.wsort sh ⋆ hdrR h hp R) mC)
    (hkNext : ∀ shZ mZ, CountZeroInv tmp wsort shZ h.tmp_len.toNat h.max_vars.toNat sp.toNat
      sp.toNat → (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort shZ ⋆ hdrR h hp R) mZ →
      wp Γ Q X kNext mZ) :
    wp Γ Q X (sortZeroExpr h.max_vars sp h.wsort kNext) mC := by
  dsimp only [sortZeroExpr]
  floop_inv
    (inv := fun (b, ()) mZ => ∃ shZ, CountZeroInv tmp wsort shZ h.tmp_len.toNat h.max_vars.toNat
      sp.toNat b.toNat ∧ (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort shZ ⋆ hdrR h hp R) mZ)
    (μ := fun (b, ()) => sp.toNat - b.toNat)
  · fjump
    exact ⟨sh, ⟨hsh_len, hslice, Nat.zero_le _,
      fun _ hq => absurd hq (Nat.not_lt_zero _)⟩, hmC⟩
  · rename_i mZ _ shZ hZ hmZ
    have hZ_len := hZ.len
    have hZ_b := hZ.b_le
    sym =>
      fsteps_nogrp
      · tactic =>
          have hb1 : (b + 1).toNat = b.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
          pruned_omega
      · ftactic =>
          have hlt_b : b.toNat < sp.toNat := ‹b.toNat < sp.toNat›
          have hb1 : (b + 1).toNat = b.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
          have hadd_mb : (h.max_vars + b).toNat = h.max_vars.toNat + b.toNat :=
            Lib.BvIndex.bv64_add_toNat (by pruned_omega)
          have hbi : ((h.max_vars + b) * 4#64).toNat / 4 = h.max_vars.toNat + b.toNat := by
            rw [Lib.BvIndex.bv64_mul4_div4 (by rw [hadd_mb]; pruned_omega), hadd_mb]
          refine ⟨shZ.set (h.max_vars.toNat + b.toNat) 0#32,
            ⟨by simp [hZ_len], ?_, by pruned_omega, ?_⟩, ?_⟩
          · rw [m7Slice_set_outside _ _ (Or.inr (by pruned_omega)), hZ.slice]
          · intro q hq
            by_cases hqb : q = b.toNat
            · subst hqb; rw [List.getElem?_set_self (by pruned_omega)]
            · rw [List.getElem?_set_ne (by pruned_omega), hZ.zeroed q (by pruned_omega)]
          · have hset_eq : shZ.set (((h.max_vars + b) * 4#64).toNat / 4)
                (BitVec.ofInt 32 (0#32).toInt) = shZ.set (h.max_vars.toNat + b.toNat) 0#32 := by
              rw [hbi]; rfl
            rw [← hset_eq]; framecalc
      · ftactic =>
          have hb_eq : b.toNat = sp.toNat := by pruned_omega
          exact hkNext shZ mZ (hb_eq ▸ hZ) hmZ

private theorem set_add1_congr {xs : List (BitVec 32)} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hij : i = j) :
    xs.set i (xs[i]'hi + 1#32) = xs.set j (xs[j]'hj + 1#32) := by
  subst hij; rfl

set_option framecalc.foldPk false in
private theorem sort_hist_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort shZ : List (BitVec 32)) (R : Mem 64 → Prop) (mZ : Mem 64)
    (Q : Post []) (X : XPost) (minL : BitVec 32) (kNext : Expr Val Cont [])
    (hpre : SortDeducedPre h tmp lvl wsort) (hgt2 : 2 ≤ h.tmp_len.toNat)
    (hmin_eq : minL.toNat = minLvlRange lvl tmp h.tmp_len.toNat)
    (hspan_mv : sortLvlSpan lvl tmp h.tmp_len.toNat ≤ h.max_vars.toNat)
    (hZ : CountZeroInv tmp wsort shZ h.tmp_len.toNat h.max_vars.toNat
      (sortLvlSpan lvl tmp h.tmp_len.toNat) (sortLvlSpan lvl tmp h.tmp_len.toNat))
    (hmZ : (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.wsort shZ ⋆ hdrR h hp R) mZ)
    (hkNext : ∀ shH mH, CountHistInv tmp lvl wsort shH h.tmp_len.toNat h.max_vars.toNat
      (minLvlRange lvl tmp h.tmp_len.toNat) (sortLvlSpan lvl tmp h.tmp_len.toNat)
      h.tmp_len.toNat → (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort shH ⋆ hdrR h hp R) mH →
      wp Γ Q X kNext mH) :
    wp Γ Q X (sortHistExpr h.max_vars h.tmp_len h.level h.wsort minL kNext) mZ := by
  have hpre0 := hpre
  obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre0
  generalize hspan0_eq : sortLvlSpan lvl tmp h.tmp_len.toNat = span0
  generalize hminL0_eq : minLvlRange lvl tmp h.tmp_len.toNat = minL0
  rw [hspan0_eq] at hspan_mv hZ
  rw [hminL0_eq] at hmin_eq
  dsimp only [sortHistExpr]
  floop_inv
    (inv := fun (kH, ()) mH => ∃ shH, CountHistInv tmp lvl wsort shH h.tmp_len.toNat
      h.max_vars.toNat minL0 span0 kH.toNat ∧
      (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort shH ⋆ hdrR h hp R) mH)
    (μ := fun (kH, ()) => h.tmp_len.toNat - kH.toNat)
  · fjump
    exact ⟨shZ, ⟨hZ.len, hZ.slice, by decide, by pruned_omega, fun q hq => by
      rw [hZ.zeroed q hq, Option.getD_some, show BitVec.toNat 1 = 1 from rfl,
        m7Slice_nil _ (Nat.le_refl 1), m7BktCnt_nil]; rfl⟩, hmZ⟩
  · rename_i mH _ shH hH hmH
    have hH_len := hH.len
    have hH_k1 := hH.k_ge1
    have hH_kle := hH.k_le
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlt : kH.toNat < h.tmp_len.toNat := ‹kH.toNat < h.tmp_len.toNat›
          have hk4 : (kH * 4#64).toNat / 4 = kH.toNat :=
            Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
          have hsh_eq_k : shH[(kH * 4#64).toNat / 4]'(by rw [hk4]; pruned_omega) =
              tmp[kH.toNat]'(by pruned_omega) := by
            rw [← m7Slice_eq_getElem hH.slice hH_k1 hlt (by pruned_omega) (by pruned_omega)]
            congr 1
          have hlvl_lt_H : (BitVec.setWidth 64
              (shH[(kH * 4#64).toNat / 4]'(by rw [hk4]; pruned_omega)) >>> (1 : Nat)).toNat <
              lvl.length := by
            rw [hsh_eq_k]
            exact sort_perm_lshr_lt htlen_le htmp_len rfl hlvl_len hlits_lt (List.Perm.refl _)
              hH_k1 hlt
        fsteps_nogrp
        ftactic =>
          have hmm := m7Bkt_lt_span (lvl := lvl) hgt2 hH_k1 hlt
            (Nat.le_trans htlen_le htmp_len)
          rw [hminL0_eq, hspan0_eq] at hmm
          have hbi_eq := sort_bkt_bv_toNat hsh_eq_k hmin_eq hmm.1
            (hl := by rw [sort_bv32_lshr1_mul4]; exact hlvl_lt_H)
          let b0 := m7Bkt lvl minL0 (tmp[kH.toNat]'(by pruned_omega))
          have hb0_lt : b0 < span0 := hmm.2
          have hidx_eq := sort_bkt_idx_eq h.max_vars hbi_eq hmv hspan_mv hb0_lt
          have hidx_lt := sort_bkt_idx_lt h.max_vars hbi_eq hmv hspan_mv hb0_lt
            (by pruned_omega : 2 * h.max_vars.toNat ≤ shH.length)
        fsteps_nogrp
        · tactic =>
            have hstep_eq : (kH + 1).toNat = kH.toNat + 1 :=
              Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
            pruned_omega
        · ftactic =>
            have hstep_eq : (kH + 1#64).toNat = kH.toNat + 1 :=
              Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
            refine ⟨shH.set (h.max_vars.toNat + b0)
              (shH[h.max_vars.toNat + b0]'(by pruned_omega) + 1#32),
              hstep_eq ▸ countHistInv_step hH hlt htlen_le htmp_len hspan_mv
                hwsort_len hmv rfl hb0_lt, ?_⟩
            have hset_eq := set_add1_congr hidx_lt (by pruned_omega) hidx_eq
            rw [← hset_eq]; framecalc
      · ftactic =>
          have hkH_eq : kH.toNat = h.tmp_len.toNat := by pruned_omega
          refine hkNext shH mH ⟨hH.len, hH.slice, by omega, Nat.le_refl _, fun b hb => ?_⟩ hmH
          rw [hminL0_eq, ← hkH_eq]
          exact hH.hist b (hspan0_eq.symm ▸ hb)

private theorem sort_pref_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort shH : List (BitVec 32)) (R : Mem 64 → Prop) (mH : Mem 64)
    (Q : Post []) (X : XPost) (sp : BitVec 64) (kNext : Expr Val Cont [])
    (hpre : SortDeducedPre h tmp lvl wsort) (hgt2 : 2 ≤ h.tmp_len.toNat)
    (hsp_eq : sp.toNat = sortLvlSpan lvl tmp h.tmp_len.toNat)
    (hspan_mv : sp.toNat ≤ h.max_vars.toNat)
    (hH : CountHistInv tmp lvl wsort shH h.tmp_len.toNat h.max_vars.toNat
      (minLvlRange lvl tmp h.tmp_len.toNat) sp.toNat h.tmp_len.toNat)
    (hmH : (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.wsort shH ⋆ hdrR h hp R) mH)
    (hkNext : ∀ shP mP, CountPrefInv tmp lvl wsort shP h.tmp_len.toNat h.max_vars.toNat
      (minLvlRange lvl tmp h.tmp_len.toNat) sp.toNat sp.toNat
      (m7PrefixStart (m7BktCnt lvl (minLvlRange lvl tmp h.tmp_len.toNat)
        (m7Slice tmp 1 h.tmp_len.toNat)) sp.toNat) →
      (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort shP ⋆ hdrR h hp R) mP →
      wp Γ Q X kNext mP) :
    wp Γ Q X (sortPrefExpr h.max_vars sp h.wsort kNext) mH := by
  have hpre0 := hpre
  obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre0
  generalize hspan0_eq : sp.toNat = span0
  generalize hminL0_eq : minLvlRange lvl tmp h.tmp_len.toNat = minL0
  generalize htot_eq : m7BktCnt lvl minL0 (m7Slice tmp 1 h.tmp_len.toNat) = tot
  rw [hspan0_eq] at hsp_eq hspan_mv hH
  rw [hminL0_eq] at hH
  dsimp only [sortPrefExpr]
  floop_inv
    (inv := fun (bP, pos, ()) mP => ∃ shP, CountPrefInv tmp lvl wsort shP h.tmp_len.toNat
      h.max_vars.toNat minL0 span0 bP.toNat pos.toNat ∧
      (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort shP ⋆ hdrR h hp R) mP)
    (μ := fun (bP, _, ()) => span0 - bP.toNat)
  · fjump
    exact ⟨shH, ⟨hH.len, hH.slice, Nat.zero_le _, by simp [m7PrefixStart_zero],
      fun _ hq => absurd hq (Nat.not_lt_zero _), fun q _ hq => hH.hist q hq⟩, hmH⟩
  · rename_i mP _ shP hP hmP
    have hP_len := hP.len
    have hP_b := hP.b_le
    sym =>
      fsteps_nogrp
      · tactic =>
          have hb1 : (bP + 1).toNat = bP.toNat + 1 :=
            Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
          pruned_omega
      · ftactic =>
          have hlt_P : bP.toNat < span0 := by rw [← hspan0_eq]; assumption
          have hadd_mbp : (h.max_vars + bP).toNat = h.max_vars.toNat + bP.toNat :=
            Lib.BvIndex.bv64_add_toNat (by pruned_omega)
          have hbp_idx : ((h.max_vars + bP) * 4#64).toNat / 4 =
              h.max_vars.toNat + bP.toNat := by
            rw [Lib.BvIndex.bv64_mul4_div4 (by rw [hadd_mbp]; pruned_omega), hadd_mbp]
          have hst := countPrefInv_step (hminL0_eq ▸ hP) hlt_P hgt2 htlen_le htmp_len
            hspan_mv hwsort_len hmv hsp_eq
          have hc_eq :
              (shP[h.max_vars.toNat + bP.toNat]'(by pruned_omega)).toNat = tot bP.toNat := by
            rw [← htot_eq, ← hP.suf bP.toNat (Nat.le_refl _) hlt_P,
              List.getElem?_eq_getElem (by pruned_omega), Option.getD_some]
          have hc_lt : tot bP.toNat ≤ h.tmp_len.toNat := by
            rw [← htot_eq]
            have := m7BktCnt_le lvl minL0 (m7Slice tmp 1 h.tmp_len.toNat) bP.toNat
            have hl := m7Slice_length tmp 1 h.tmp_len.toNat
            pruned_omega
          have hpos_le : pos.toNat ≤ h.tmp_len.toNat := by
            have hs_end : m7PrefixStart tot (sortLvlSpan lvl tmp h.tmp_len.toNat) =
                h.tmp_len.toNat := by
              rw [← htot_eq, ← hminL0_eq]
              exact m7PrefixStart_bkt_span (lvl := lvl) hgt2 (Nat.le_trans htlen_le htmp_len)
            have hm := m7PrefixStart_mono (tot := tot) (Nat.le_of_lt hlt_P)
            have hpos_eq' := hP.pos_eq
            rw [htot_eq] at hpos_eq'
            rw [← hpos_eq', hsp_eq] at hm
            pruned_omega
          refine ⟨shP.set (h.max_vars.toNat + bP.toNat) (BitVec.ofNat 32 pos.toNat), ?_, ?_⟩
          · have hb1 : (bP + 1).toNat = bP.toNat + 1 :=
              Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
            have hget_bp :
                shP[((h.max_vars + bP) * 4#64).toNat / 4]'(by rw [hbp_idx]; pruned_omega) =
                shP[h.max_vars.toNat + bP.toNat]'(by pruned_omega) := by
              congr 1
            have hp1 : (pos + BitVec.setWidth 64
                (shP[((h.max_vars + bP) * 4#64).toNat / 4]'(by
                  rw [hbp_idx]; pruned_omega))).toNat =
                pos.toNat + (shP[h.max_vars.toNat + bP.toNat]'(by pruned_omega)).toNat := by
              rw [hget_bp, Lib.BvIndex.bv64_add_toNat
                (by rw [Lib.BvIndex.bv32_zext64_toNat, hc_eq]; pruned_omega),
                Lib.BvIndex.bv32_zext64_toNat]
            rw [hb1, hp1, ← hminL0_eq]; exact hst
          · have hset_eq : shP.set (((h.max_vars + bP) * 4#64).toNat / 4)
                (BitVec.setWidth 32 pos) =
                shP.set (h.max_vars.toNat + bP.toNat) (BitVec.ofNat 32 pos.toNat) := by
              congr 1
            rw [← hset_eq]; framecalc
      · ftactic =>
          have hbP_eq : bP.toNat = span0 := by pruned_omega
          have hpr : ∀ q < sp.toNat, (shP[h.max_vars.toNat + q]?.getD 0#32).toNat =
              m7PrefixStart (m7BktCnt lvl (minLvlRange lvl tmp h.tmp_len.toNat)
                (m7Slice tmp 1 h.tmp_len.toNat)) q := fun q hq => by
            rw [hminL0_eq]
            exact hP.pref q (hbP_eq ▸ hspan0_eq ▸ hq)
          exact hkNext shP mP ⟨hP.len, hP.slice, Nat.le_refl _, rfl, hpr,
            fun _ hq1 hq2 => absurd hq1 (Nat.not_le.mpr hq2)⟩ hmP

set_option framecalc.foldPk false in
private theorem sort_scat_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort shP : List (BitVec 32)) (R : Mem 64 → Prop) (mP : Mem 64)
    (Q : Post []) (X : XPost) (minL : BitVec 32)
    (hpre : SortDeducedPre h tmp lvl wsort) (_hgt32 : ¬ h.tmp_len.toNat ≤ 32)
    (hmin_eq : minL.toNat = minLvlRange lvl tmp h.tmp_len.toNat)
    (hspan_mv : sortLvlSpan lvl tmp h.tmp_len.toNat ≤ h.max_vars.toNat)
    (hP : CountPrefInv tmp lvl wsort shP h.tmp_len.toNat h.max_vars.toNat
      (minLvlRange lvl tmp h.tmp_len.toNat) (sortLvlSpan lvl tmp h.tmp_len.toNat)
      (sortLvlSpan lvl tmp h.tmp_len.toNat)
      (m7PrefixStart (m7BktCnt lvl (minLvlRange lvl tmp h.tmp_len.toNat)
        (m7Slice tmp 1 h.tmp_len.toNat)) (sortLvlSpan lvl tmp h.tmp_len.toNat)))
    (hmP : (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.wsort shP ⋆ hdrR h hp R) mP)
    (hQ : ∀ tmp' wsort' m',
      SortDeducedPost h tmp lvl wsort tmp' wsort' →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' →
      Q () m') :
    wp Γ Q X (sortScatExpr h.max_vars h.tmp_len h.tmp_lits h.level h.wsort minL (.ret ())) mP := by
  have hpre0 := hpre
  obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre0
  have hP_pref : ∀ q < sortLvlSpan lvl tmp h.tmp_len.toNat,
      (shP[h.max_vars.toNat + q]?.getD 0#32).toNat =
      m7PrefixStart (m7BktCnt lvl (minLvlRange lvl tmp h.tmp_len.toNat)
        (m7Slice tmp 1 h.tmp_len.toNat)) q := hP.pref
  have hP_len := hP.len
  have hP_slice := hP.slice
  generalize hspan0_eq : sortLvlSpan lvl tmp h.tmp_len.toNat = span0
  generalize hminL0_eq : minLvlRange lvl tmp h.tmp_len.toNat = minL0
  generalize htot_eq : m7BktCnt lvl minL0 (m7Slice tmp 1 h.tmp_len.toNat) = tot
  rw [hspan0_eq] at hspan_mv hP_pref
  rw [hminL0_eq] at hmin_eq hP_pref
  dsimp only [sortScatExpr]
  floop_inv
    (inv := fun (kS, ()) mS => ∃ tmpS shS, CountScatInv tmp lvl wsort tmpS shS h.tmp_len.toNat
      h.max_vars.toNat minL0 span0 kS.toNat ∧
      (array (t := i32) h.tmp_lits tmpS ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort shS ⋆ hdrR h hp R) mS)
    (μ := fun (kS, ()) => h.tmp_len.toNat - kS.toNat)
  · fjump
    have hinit : CountScatInv tmp lvl wsort tmp shP h.tmp_len.toNat h.max_vars.toNat
        minL0 span0 1 := by
      rw [← hminL0_eq]
      exact countScatInv_init hP_len hP_slice (by pruned_omega) (by pruned_omega) fun q hq => by
        rw [hminL0_eq]; exact hP_pref q hq
    exact ⟨tmp, shP, hinit, hmP⟩
  · rename_i mS _ tmpS shS hS hmS
    have hS_len := hS.tmp_len
    have hS_shlen := hS.sh_len
    have hS_k1 := hS.k_ge1
    have hS_kle := hS.k_le
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hltS : kS.toNat < h.tmp_len.toNat := ‹kS.toNat < h.tmp_len.toNat›
          have hgt2 : 2 ≤ h.tmp_len.toNat := by pruned_omega
          have htlen_tmp : h.tmp_len.toNat ≤ tmp.length := Nat.le_trans htlen_le htmp_len
          have h2mv_sh : 2 * h.max_vars.toNat ≤ shS.length := hS_shlen.symm ▸ hwsort_len
          have htlen_sh : h.tmp_len.toNat ≤ shS.length :=
            Nat.le_trans htlen_le
              (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) h2mv_sh)
          have hk_tmp : kS.toNat < tmp.length := Nat.lt_of_lt_of_le hltS htlen_tmp
          have hk_sh : kS.toNat < shS.length := Nat.lt_of_lt_of_le hltS htlen_sh
          have hk4 : (kS * 4#64).toNat / 4 = kS.toNat :=
            Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
          have hsh_eq_k : shS[(kS * 4#64).toNat / 4]'(by rw [hk4]; exact hk_sh) =
              tmp[kS.toNat]'hk_tmp := by
            rw [← m7Slice_eq_getElem hS.sh_slice hS_k1 hltS htlen_sh htlen_tmp]
            congr 1
          have hlvl_lt_S : (BitVec.setWidth 64
              (shS[(kS * 4#64).toNat / 4]'(by rw [hk4]; exact hk_sh)) >>> (1 : Nat)).toNat <
              lvl.length := by
            rw [hsh_eq_k]
            exact sort_perm_lshr_lt htlen_le htmp_len rfl hlvl_len hlits_lt (List.Perm.refl _)
              hS_k1 hltS
        fsteps_nogrp
        ftactic =>
          have hmm := m7Bkt_lt_span (lvl := lvl) hgt2 hS_k1 hltS htlen_tmp
          rw [hminL0_eq, hspan0_eq] at hmm
          have hbi_eq := sort_bkt_bv_toNat hsh_eq_k hmin_eq hmm.1
            (hl := by rw [sort_bv32_lshr1_mul4]; exact hlvl_lt_S)
          let b0 := m7Bkt lvl minL0 (tmp[kS.toNat]'hk_tmp)
          have hb0_lt : b0 < span0 := hmm.2
          have hb0_sh : h.max_vars.toNat + b0 < shS.length :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hb0_lt hspan_mv) _)
              (by rw [Nat.two_mul] at h2mv_sh; exact h2mv_sh)
          have hsh_b0 := hS.sh_bkt b0 hb0_lt
          have hs_end := m7PrefixStart_bkt_span (lvl := lvl) hgt2 htlen_tmp
          rw [hminL0_eq, hspan0_eq, htot_eq] at hs_end
          have hstep := m7BktCnt_lt_succ (lvl := lvl) (tmp := tmp) (minL := minL0)
            hS_k1 hltS htlen_tmp rfl
          rw [htot_eq] at hstep
          have hm_mono := m7PrefixStart_mono (tot := tot) (Nat.succ_le_of_lt hb0_lt)
          rw [m7PrefixStart_succ] at hm_mono
          have hdst_lt : (shS[h.max_vars.toNat + b0]'hb0_sh).toNat <
              h.tmp_len.toNat := by
            have hsh_b0' := hsh_b0
            rw [List.getElem?_eq_getElem hb0_sh, Option.getD_some, htot_eq] at hsh_b0'
            exact Nat.lt_of_lt_of_le (by rw [hsh_b0']; exact Nat.add_lt_add_left hstep _)
              (hs_end ▸ hm_mono)
          have hidx_eq := sort_bkt_idx_eq h.max_vars hbi_eq hmv hspan_mv hb0_lt
          have hidx_lt := sort_bkt_idx_lt h.max_vars hbi_eq hmv hspan_mv hb0_lt h2mv_sh
        fsteps_nogrp
        · tactic =>
            have hk1S : (kS + 1).toNat = kS.toNat + 1 :=
              Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
            pruned_omega
        · ftactic =>
            have hk1S : (kS + 1#64).toNat = kS.toNat + 1 :=
              Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
            have hcs0 := countScatInv_step (hminL0_eq ▸ hS) hspan0_eq.symm hltS hgt2
              htlen_le htmp_len hmv hspan_mv hwsort_len
            dsimp only at hcs0
            rw [hminL0_eq, htot_eq] at hcs0
            refine ⟨tmpS.set (m7PrefixStart tot b0 +
                  m7BktCnt lvl minL0 (m7Slice tmp 1 kS.toNat) b0)
                (tmp[kS.toNat]'hk_tmp),
              shS.set (h.max_vars.toNat + b0) (BitVec.ofNat 32 (m7PrefixStart tot b0 +
                m7BktCnt lvl minL0 (m7Slice tmp 1 kS.toNat) b0 + 1)),
              hk1S ▸ hcs0, ?_⟩
            have hk4_sh : (kS * 4#64).toNat / 4 < shS.length := by rw [hk4]; exact hk_sh
            have hlvl_kS : ((BitVec.setWidth 64 (shS[(kS * 4#64).toNat / 4]'hk4_sh) >>>
                (1 : Nat)) * 4#64).toNat / 4 < lvl.length := by
              rw [sort_bv32_lshr1_mul4]; exact hlvl_lt_S
            have hget_sh : shS[((h.max_vars + (BitVec.setWidth 64 (lvl[((BitVec.setWidth 64
                (shS[(kS * 4#64).toNat / 4]'hk4_sh) >>> (1 : Nat)) * 4#64).toNat / 4]'hlvl_kS)
                - BitVec.setWidth 64 minL)) * 4#64).toNat / 4]'hidx_lt =
                shS[h.max_vars.toNat + b0]'hb0_sh := by
              congr 1
            let dstV := shS[h.max_vars.toNat + b0]'hb0_sh
            have hdstV_eq : dstV.toNat =
                m7PrefixStart tot b0 + m7BktCnt lvl minL0 (m7Slice tmp 1 kS.toNat) b0 := by
              dsimp only [dstV]
              rw [List.getElem?_eq_getElem hb0_sh, Option.getD_some, htot_eq] at hsh_b0
              exact hsh_b0
            have hset_eq1 : shS.set (((h.max_vars + (BitVec.setWidth 64
                (lvl[((BitVec.setWidth 64 (shS[(kS * 4#64).toNat / 4]'hk4_sh) >>>
                  (1 : Nat)) * 4#64).toNat / 4]'hlvl_kS) -
                BitVec.setWidth 64 minL)) * 4#64).toNat / 4)
                (BitVec.setWidth 32 (BitVec.setWidth 64 (shS[((h.max_vars + (BitVec.setWidth 64
                  (lvl[((BitVec.setWidth 64 (shS[(kS * 4#64).toNat / 4]'hk4_sh) >>>
                    (1 : Nat)) * 4#64).toNat / 4]'hlvl_kS) -
                  BitVec.setWidth 64 minL)) * 4#64).toNat / 4]'hidx_lt) + 1#64)) =
                shS.set (h.max_vars.toNat + b0) (BitVec.ofNat 32 (m7PrefixStart tot b0 +
                  m7BktCnt lvl minL0 (m7Slice tmp 1 kS.toNat) b0 + 1)) := by
              congr 1
              · rw [hget_sh]
                change BitVec.setWidth 32 (BitVec.setWidth 64 dstV + 1#64) = _
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_setWidth,
                  Lib.BvIndex.bv64_add1_toNat
                    (by rw [Lib.BvIndex.bv32_zext64_toNat]; pruned_omega),
                  Lib.BvIndex.bv32_zext64_toNat, BitVec.toNat_ofNat, hdstV_eq]
            have hset_eq2 : tmpS.set ((BitVec.setWidth 64 (shS[((h.max_vars +
                (BitVec.setWidth 64 (lvl[((BitVec.setWidth 64
                  (shS[(kS * 4#64).toNat / 4]'hk4_sh) >>>
                  (1 : Nat)) * 4#64).toNat / 4]'hlvl_kS) -
                BitVec.setWidth 64 minL)) * 4#64).toNat / 4]'hidx_lt) * 4#64).toNat / 4)
                (shS[(kS * 4#64).toNat / 4]'hk4_sh) =
                tmpS.set (m7PrefixStart tot b0 + m7BktCnt lvl minL0 (m7Slice tmp 1 kS.toNat) b0)
                  (tmp[kS.toNat]'hk_tmp) := by
              congr 1
              rw [hget_sh]
              change (BitVec.setWidth 64 dstV * 4#64).toNat / 4 = _
              rw [Lib.BvIndex.bv64_mul4_div4
                  (by rw [Lib.BvIndex.bv32_zext64_toNat]; pruned_omega),
                Lib.BvIndex.bv32_zext64_toNat, hdstV_eq]
            rw [← hset_eq1, ← hset_eq2]; framecalc
      · fsteps_nogrp
        ftactic =>
          have hkS_eq : kS.toNat = h.tmp_len.toNat := by pruned_omega
          have hgt2 : 2 ≤ h.tmp_len.toNat := by pruned_omega
          have hfin := countScatInv_final (hminL0_eq ▸ (hkS_eq ▸ hS)) hspan0_eq.symm
            hgt2 (Nat.le_trans htlen_le htmp_len)
          refine hQ tmpS shS mS (sortDeducedPost_of_slice hpre
            (Nat.lt_of_lt_of_le (by decide : 0 < 2) hgt2) hS.tmp_len
            hS.sh_len hS.head hS.tail hfin.1 hfin.2) ?_
          unfold hdrR at hmS; framecalc

private theorem sort_count_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post []) (X : XPost)
    (hpre : SortDeducedPre h tmp lvl wsort)
    (hgt32 : ¬ h.tmp_len.toNat ≤ 32)
    (hspan_gt1 : 1 < sortLvlSpan lvl tmp h.tmp_len.toNat)
    (hspan_mv : sortLvlSpan lvl tmp h.tmp_len.toNat ≤ h.max_vars.toNat)
    (hspan_4n : sortLvlSpan lvl tmp h.tmp_len.toNat ≤ 4 * (h.tmp_len.toNat - 1))
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort ⋆ R) m)
    (hQ : ∀ tmp' wsort' m',
      SortDeducedPost h tmp lvl wsort tmp' wsort' →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' →
      Q () m') :
    Func.wp Γ kissat_sort_deduced_clause_body (hp, ()) m Q X := by
  refine sort_copy_to_tail_wp Γ hp h tmp lvl wsort R m Q X hpre hgt32 hm ?_
  intro minL maxL sh mC hlenC hsliceC hmin_eq hmax_eq hmC
  unfold sortTailCont
  have hpre0 := hpre
  obtain ⟨hmv, htlen_le, _, _, hwsort_len, _⟩ := hpre0
  have h1 := min_le_maxLvlRange lvl tmp h.tmp_len.toNat
  have h2 := maxLvlRange_lt_pow32 lvl tmp h.tmp_len.toNat
  have hsp_val : (BitVec.setWidth 64 maxL - BitVec.setWidth 64 minL + 1).toNat =
      sortLvlSpan lvl tmp h.tmp_len.toNat := by
    dsimp only [sortLvlSpan]
    change (BitVec.setWidth 64 maxL - BitVec.setWidth 64 minL + 1#64).toNat = _
    rw [Lib.BvIndex.bv64_add1_toNat (by
        rw [Lib.BvIndex.bv64_sub_toNat (by
            rw [Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat]; omega),
          Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat]; omega),
      Lib.BvIndex.bv64_sub_toNat (by
        rw [Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat]; omega),
      Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat, hmin_eq, hmax_eq]
  have hsp_mv : (BitVec.setWidth 64 maxL - BitVec.setWidth 64 minL + 1) ≤ h.max_vars :=
    BitVec.le_def.mpr (by rw [hsp_val]; exact hspan_mv)
  have hshl2 : ((h.tmp_len - 1#64) <<< 2).toNat = 4 * (h.tmp_len.toNat - 1) := by
    have hs1 := Lib.BvIndex.bv64_sub1_toNat (a := h.tmp_len) (by omega)
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hs1, Nat.mod_eq_of_lt (by omega)]
    omega
  have hsp_4n : (BitVec.setWidth 64 maxL - BitVec.setWidth 64 minL + 1) ≤
      (h.tmp_len - 1#64) <<< 2 := by
    rw [BitVec.le_def]
    change (BitVec.setWidth 64 maxL - BitVec.setWidth 64 minL + 1).toNat ≤ _
    rw [hsp_val, hshl2]; exact hspan_4n
  dsimp only [sortTailExpr]
  sym =>
    fsteps_nogrp
    fjoin0_same False
    fsteps_nogrp
    ftactic =>
      exact sort_zero_wp Γ hp h tmp lvl wsort sh R mC Q X _ _ hmv htlen_le hwsort_len
        hlenC hsliceC (by rw [hsp_val]; exact hspan_mv) hmC fun shZ mZ hZ hmZ =>
        sort_hist_wp Γ hp h tmp lvl wsort shZ R mZ Q X minL _ hpre (by omega) hmin_eq
          hspan_mv (hsp_val ▸ hZ) hmZ fun shH mH hH hmH =>
          sort_pref_wp Γ hp h tmp lvl wsort shH R mH Q X _ _ hpre (by omega)
            hsp_val (by rw [hsp_val]; exact hspan_mv)
            (hsp_val ▸ hH) hmH fun shP mP hP hmP =>
            sort_scat_wp Γ hp h tmp lvl wsort shP R mP Q X minL hpre hgt32 hmin_eq hspan_mv
              (hsp_val ▸ hP) hmP hQ

private theorem sort_merge_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post []) (X : XPost)
    (hpre : SortDeducedPre h tmp lvl wsort)
    (hgt32 : ¬ h.tmp_len.toNat ≤ 32)
    (hspan_gt1 : 1 < sortLvlSpan lvl tmp h.tmp_len.toNat)
    (hnocnt : ¬ (sortLvlSpan lvl tmp h.tmp_len.toNat ≤ h.max_vars.toNat ∧
      sortLvlSpan lvl tmp h.tmp_len.toNat ≤ 4 * (h.tmp_len.toNat - 1)))
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort ⋆ R) m)
    (hQ : ∀ tmp' wsort' m',
      SortDeducedPost h tmp lvl wsort tmp' wsort' →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' →
      Q () m') :
    Func.wp Γ kissat_sort_deduced_clause_body (hp, ()) m Q X := by
  refine sort_copy_to_tail_wp Γ hp h tmp lvl wsort R m Q X hpre hgt32 hm ?_
  intro minL maxL sh mC hlenC hsliceC hmin_eq hmax_eq hmC
  unfold sortTailCont
  have hpre0 := hpre
  obtain ⟨hmv, htlen_le, _, _, _, _⟩ := hpre0
  have h1 := min_le_maxLvlRange lvl tmp h.tmp_len.toNat
  have h2 := maxLvlRange_lt_pow32 lvl tmp h.tmp_len.toNat
  have hsp_val : (BitVec.setWidth 64 maxL - BitVec.setWidth 64 minL + 1).toNat =
      sortLvlSpan lvl tmp h.tmp_len.toNat := by
    dsimp only [sortLvlSpan]
    change (BitVec.setWidth 64 maxL - BitVec.setWidth 64 minL + 1#64).toNat = _
    rw [Lib.BvIndex.bv64_add1_toNat (by
        rw [Lib.BvIndex.bv64_sub_toNat (by
            rw [Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat]; omega),
          Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat]; omega),
      Lib.BvIndex.bv64_sub_toNat (by
        rw [Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat]; omega),
      Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat, hmin_eq, hmax_eq]
  have hshl2 : ((h.tmp_len - 1#64) <<< 2).toNat = 4 * (h.tmp_len.toNat - 1) := by
    have hs1 := Lib.BvIndex.bv64_sub1_toNat (a := h.tmp_len) (by omega)
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hs1, Nat.mod_eq_of_lt (by omega)]
    omega
  have hsp_ne1_nat : (BitVec.setWidth 64 maxL - BitVec.setWidth 64 minL + 1).toNat ≠ 1 := by
    rw [hsp_val]; omega
  dsimp only [sortTailExpr]
  sym =>
    fsteps_nogrp
    fjoin0_same
    · ftactic =>
        refine sort_sort_merge_wp Γ h tmp lvl wsort sh (hdrR h hp R) mC Q X hpre hgt32
          hlenC hmC ?_
        intro tmp' wsort' m'' hpost hm''
        exact hQ tmp' wsort' m'' hpost (by unfold hdrR at hm''; framecalc)
    · fsteps_nogrp

public theorem kissat_sort_deduced_clause_wp (Γ : Env) :
    ∀ xs m Q X, kissatSortDeducedClauseSpec xs m Q X →
      Func.wp Γ kissat_sort_deduced_clause_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, tmp, lvl, wsort, R, hpre, hm, hQ⟩
  by_cases hgt2 : h.tmp_len.toNat ≤ 2
  · have hpre0 := hpre
    obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre0
    sym =>
      fsteps_nogrp
      ftactic =>
        refine hQ tmp wsort m ⟨rfl, rfl, List.Perm.refl _, fun _ => rfl,
          fun _ _ => rfl, fun j hj1 hj2 => ⟨j, hj1, hj2, rfl⟩,
          fun i hi1 hi2 => ⟨i, hi1, hi2, rfl⟩,
          fun i j hi1 hij hj => by
            have hij_eq : i = j := by pruned_omega
            subst hij_eq; exact Nat.le_refl _⟩ hm
  · by_cases hle32 : h.tmp_len.toNat ≤ 32
    · exact sort_ins_wp Γ hp h tmp lvl wsort R m Q X hpre hgt2 hle32 hm hQ
    · by_cases hspan1 : sortLvlSpan lvl tmp h.tmp_len.toNat = 1
      · exact sort_span1_wp Γ hp h tmp lvl wsort R m Q X hpre hle32 hspan1 hm hQ
      · have hle := min_le_maxLvlRange lvl tmp h.tmp_len.toNat
        have hspan_gt1 : 1 < sortLvlSpan lvl tmp h.tmp_len.toNat := by
          dsimp [sortLvlSpan] at hspan1 ⊢; omega
        by_cases hcnt : sortLvlSpan lvl tmp h.tmp_len.toNat ≤ h.max_vars.toNat ∧
            sortLvlSpan lvl tmp h.tmp_len.toNat ≤ 4 * (h.tmp_len.toNat - 1)
        · exact sort_count_wp Γ hp h tmp lvl wsort R m Q X hpre hle32
            hspan_gt1 hcnt.1 hcnt.2 hm hQ
        · exact sort_merge_wp Γ hp h tmp lvl wsort R m Q X hpre hle32
            hspan_gt1 hcnt hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
