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
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_sort_deduced_clause`
(`Proofs.Minimize.kissat_sort_deduced_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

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

/-! ## 1. `O(1)` Direct `wp` Array/Header Combinators & Sub-Expressions -/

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

private theorem wp_ld_hdr64 {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {h : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat} {val : BitVec 64}
    {k : Val i64 → Expr Val Cont []}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At p) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.load i64 (.var (p + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hsp := bytes_slice p h.toBytes off 8 (by omega) (by omega); rw [hslice] at hsp
  have hm1 : (bytes p h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1
  exact wp_load_of (loadVal_cell64 hm1) hk

private theorem wp_ld32 {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i32 → Expr Val Cont []}
    (hm : (array (t := i32) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : wp Γ Q X (k (xs[idx]'hi)) m) :
    wp Γ Q X (.load i32 (.var (a + i * 4#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have hld := c0_load_array (t := i32) hm hi' rfl (by decide)
  have hget : xs[i.toNat]'hi' = xs[idx]'hi := by congr 1
  rw [hget] at hld; exact wp_load_of hld hk

private theorem wp_ld64 {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i64 → Expr Val Cont []}
    (hm : (array (t := i64) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : wp Γ Q X (k (xs[idx]'hi)) m) :
    wp Γ Q X (.load i64 (.var (a + i * 8#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have hld := c0_load_array (t := i64) hm hi' rfl (by decide)
  have hget : xs[i.toNat]'hi' = xs[idx]'hi := by congr 1
  rw [hget] at hld; exact wp_load_of hld hk

private theorem wp_st32 {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {v : Arg Val i32} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Expr Val Cont []}
    (hm : (array (t := i32) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : ∀ m', (array (t := i32) a (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (a + i * 4#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have ⟨hok, hm'⟩ := c0_store_array (t := i32) v.val hm hi' rfl (by decide)
  rw [hidx] at hm'; exact ⟨hok, hk _ hm'⟩

private theorem wp_st64 {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {v : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Expr Val Cont []}
    (hm : (array (t := i64) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : ∀ m', (array (t := i64) a (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v (.var (a + i * 8#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have ⟨hok, hm'⟩ := c0_store_array (t := i64) v.val hm hi' rfl (by decide)
  rw [hidx] at hm'; exact ⟨hok, hk _ hm'⟩

private theorem bv32_zext64_shr1_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x >>> BitVec.signExtend 64 1#32).toNat = x.toNat / 2 := by
  change (BitVec.setWidth 64 x >>> (1 : Nat)).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
    Lib.BvIndex.bv32_zext64_toNat]

private theorem sort_lvl_getElem {xs lvl : List (BitVec 32)} {k : Nat}
    (hk : k < xs.length) (hl : (xs[k]'hk).toNat / 2 < lvl.length) :
    (lvl[(xs[k]'hk).toNat / 2]'hl).toNat = sortLvlAt lvl xs k := by
  simp only [sortLvlAt, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hl, Option.getD_some]

/-! ## 2. Packed 64-Bit `(lvl, lit)` Insertion-Sort Fast Path (`tlen <= 32`) -/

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
  unfold sortInsUnpackSub
  refine wp_while_state1 (fun k : BitVec 64 => k) (fun k => h.tmp_len.toNat - k.toNat)
    (fun k mU => ∃ tmpU, Unpack64Inv tmp shS h.tmp_len.toNat k.toNat tmpU ∧
      (array (t := i32) h.tmp_lits tmpU ⋆ array (t := i64) h.wsort shS ⋆ R0) mU)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact hJ 1#64 mI ⟨tmp, ⟨rfl, by decide, by change 1 ≤ _; omega, rfl, fun _ _ => rfl,
        fun _ h1 h2 => by change _ < 1 at h2; omega⟩, by fperm [R0] hmI⟩)
    (fun _ k mU ⟨tmpU, hU, hmU⟩ hRec => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hlt : k.toNat < h.tmp_len.toNat := hc
    have hU_len := hU.len; have hU_k1 := hU.k_ge1; have hU_kle := hU.k_le
    have hk_sh : k.toNat < shS.length := by omega
    have hk_tmp : k.toNat < tmpU.length := by omega
    refine wp_ld64 (by fperm hmU) rfl hk_sh ?_; c0_hfast_nogrp_nobound
    refine wp_st32 (by fperm hmU) rfl hk_tmp fun mU' hmU' => ?_; c0_hfast_nogrp_nobound
    have hk1 : (k + 1#64).toNat = k.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
    refine hRec (k + 1#64) mU' (by rw [hk1]; omega)
      ⟨tmpU.set k.toNat ((shS[k.toNat]'hk_sh).setWidth 32),
        ⟨by simp [hU_len], by omega, by omega,
          by rw [List.getElem?_set_ne (by omega)]; exact hU.head,
          fun q hq => by rw [List.getElem?_set_ne (by omega)]; exact hU.rest q (by omega),
          fun q hq1 hq2 => by
            by_cases hqk : q = k.toNat
            · subst hqk
              rw [List.getElem?_set_self hk_tmp,
                List.getElem?_eq_getElem (by simp [hsh_len, hlt]), loList_getElem]
            · rw [List.getElem?_set_ne (Ne.symm hqk)]; exact hU.copied q hq1 (by omega)⟩,
        by fperm hmU'⟩
  · have hk_eq : k.toNat = h.tmp_len.toNat := by have := hU.k_le; omega
    have hU_len := hU.len
    have hslice_eq : m7Slice tmpU 1 h.tmp_len.toNat = m7Slice (loList shS) 1 h.tmp_len.toNat := by
      apply List.ext_getElem
      · rw [m7Slice_length, m7Slice_length]; simp only [loList_length, hsh_len]; omega
      · intro p hp1 hp2
        rw [m7Slice_getElem, m7Slice_getElem]; rw [m7Slice_length] at hp1
        have hcp := hU.copied (1 + p) (by omega) (by omega)
        rw [List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by simp [hsh_len]; omega)] at hcp
        exact Option.some.inj hcp
    have hlvl_eq : ∀ q, 1 ≤ q → q < h.tmp_len.toNat →
        sortLvlAt lvl tmpU q = sortLvlAt lvl (loList shS) q := fun q hq1 hq2 => by
      dsimp only [sortLvlAt]; rw [hU.copied q hq1 (by omega)]
    let wsort' := unpackU64ToU32 shS ++ wsort.drop (2 * h.tmp_len.toNat)
    have hw_len' : wsort'.length = wsort.length := by
      dsimp only [wsort']
      rw [List.length_append, unpackU64ToU32_length, hsh_len, List.length_drop]; omega
    refine hQ tmpU wsort' mU
      (sortDeducedPost_of_slice hpre (by omega) hU_len hw_len' hU.head
        (fun q hq => hU.rest q (by omega)) (by rw [hslice_eq]; exact hperm)
        (fun a b ha hab hb => by
          rw [hlvl_eq a ha (Nat.lt_of_le_of_lt hab hb), hlvl_eq b (Nat.le_trans ha hab) hb]
          exact hsort a b ha hab hb)) ?_
    have hm_rep : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmpU ⋆
        array (t := i32) h.level lvl ⋆
        (array (t := i64) h.wsort shS ⋆
          array (t := i32) (h.wsort + BitVec.ofNat 64 (4 * (2 * h.tmp_len.toNat)))
            (wsort.drop (2 * h.tmp_len.toNat))) ⋆ R) mU := by fperm [R0] hmU
    rw [array32_unpack64_prefix_replace h.wsort wsort shS h.tmp_len.toNat hsh_len] at hm_rep
    exact hm_rep

private theorem sort_ins_inner_wp {Γ : Env} {Q : Post []} {X : XPost} {J_out : Cont [i64]}
    {h : FullHdr} {tmp lvl : List (BitVec 32)} {shI : List (BitVec 64)}
    {R1 : Mem 64 → Prop} {mI : Mem 64} {i x64 : BitVec 64}
    (hle32 : h.tmp_len.toNat ≤ 32) (hlt : i.toNat < h.tmp_len.toNat)
    (hI : Ins64OuterInv tmp lvl shI h.tmp_len.toNat i.toNat)
    (hx_pack : PackedEntry lvl x64)
    (hx_self : (loList shI).set i.toNat (x64.setWidth 32) = loList shI)
    (hmI : (array (t := i64) h.wsort shI ⋆ R1) mI)
    (hOut : ∀ (ys : Tup Val [i64]) (m' : Mem 64),
      h.tmp_len.toNat - ys.1.toNat < h.tmp_len.toNat - i.toNat →
      (∃ sh', Ins64OuterInv tmp lvl sh' h.tmp_len.toNat ys.1.toNat ∧
        (array (t := i64) h.wsort sh' ⋆ R1) m') → J_out ys m') :
    wp Γ Q X (sortInsInnerSub h.wsort (J_out, ()) i x64 (x64 >>> BitVec.signExtend 64 32#32))
      mI := by
  have hi_len := hI.len; have hi2 := hI.i_ge2
  unfold sortInsInnerSub
  refine wp_while_state1 (fun j : BitVec 64 => j) (fun j => j.toNat)
    (fun j mJ => ∃ shJ, Ins64InnerInv tmp lvl shJ x64 h.tmp_len.toNat i.toNat j.toNat ∧
      (array (t := i64) h.wsort shJ ⋆ R1) mJ)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact hJ i mI ⟨shI, ⟨hi_len, by omega, Nat.le_refl _, by rw [hx_self]; exact hI.perm,
        fun q hq1 hq2 _ => hI.packed q hq1 hq2,
        fun a b ha hab hb _ hbj => hI.sorted a b ha hab (by omega),
        fun _ hk1 hk2 => by omega⟩, hmI⟩)
    (fun _ j mJ ⟨shJ, hJ, hmJ⟩ hRec => ?_)
  rw [Blocks.get_here]
  have hj_len := hJ.len; have hj1 := hJ.j_ge1; have hj_le := hJ.j_le
  refine wp_join0 (fun mJ' => ∃ shF, Ins64FinInv tmp lvl shF x64 h.tmp_len.toNat i.toNat j.toNat ∧
      (array (t := i64) h.wsort shF ⋆ R1) mJ') ?_ ?_
  · rintro _ mJ' ⟨shF, hF, hmF⟩; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    have hfJ := hF.inner; have hf_len := hfJ.len
    have hj_sh : j.toNat < shF.length := by omega
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
    refine wp_st64 hmF rfl hj_sh fun mF' hmF' => ?_; c0_hfast_nogrp_nobound
    exact hOut (i + 1#64, ()) mF' (by dsimp only; rw [hi1]; omega)
      ⟨shF.set j.toNat x64,
        ⟨by simp [hf_len], by rw [hi1]; omega, by rw [hi1]; omega,
          by rw [loList_set]; exact hfJ.perm,
          fun q hq1 hq2 => by
            by_cases hqj : q = j.toNat
            · subst hqj; rw [List.getElem?_set_self hj_sh, Option.getD_some]; exact hx_pack
            · rw [List.getElem?_set_ne (Ne.symm hqj)]; exact hfJ.packed q hq1 hq2 hqj,
          fun a b ha hab hb => by
            rw [loList_set]
            exact m7_ins_place_sorted hfJ.j_ge1 hfJ.j_le (by simp [hf_len]; omega)
              hfJ.hole_sorted hF.prev_le hfJ.hi_ge a b ha hab (by rw [hi1] at hb; omega)⟩, hmF'⟩
  · intro _ hJs_1; c0_hfast_nogrp_nobound
    · have hjgt : 1 < j.toNat := hc
      have hj1_nat : (j - 1#64).toNat = j.toNat - 1 := Lib.BvIndex.bv64_sub1_toNat (by omega)
      have hj_shJ : j.toNat < shJ.length := by omega
      have hj1_shJ : j.toNat - 1 < shJ.length := by omega
      have hp_j1 : PackedEntry lvl (shJ[j.toNat - 1]?.getD 0#64) :=
        hJ.packed (j.toNat - 1) (by omega) (by omega) (by omega)
      refine wp_ld64 hmJ hj1_nat hj1_shJ ?_; c0_hfast_nogrp_nobound
      · have hlt_prev : (lvl[(x64.setWidth 32).toNat / 2]?.getD 0#32).toNat <
            sortLvlAt lvl (loList shJ) (j.toNat - 1) := by
          have hcmp : (x64 >>> 32).toNat < ((shJ[j.toNat - 1]'hj1_shJ) >>> 32).toNat := by
            assumption
          rwa [hx_pack, packedEntry_sortLvlAt hj1_shJ hp_j1] at hcmp
        refine wp_ld64 hmJ hj1_nat hj1_shJ ?_
        refine wp_st64 hmJ rfl hj_shJ fun mJ' hmJ' => ?_; c0_hfast_nogrp_nobound
        have hstep := m7_ins_shift_inv (xs := loList shJ) hjgt hj_le
          (by simp [hj_len]; omega) hJ.hole_sorted hJ.hi_ge hlt_prev
        dsimp only at hstep
        have hlo_get : (loList shJ)[j.toNat - 1]?.getD 0#32 =
            (shJ[j.toNat - 1]'hj1_shJ).setWidth 32 := by
          rw [List.getElem?_eq_getElem (by rw [loList_length]; exact hj1_shJ),
            Option.getD_some, loList_getElem]
        rw [hlo_get] at hstep
        refine hRec (j - 1#64) mJ' (by rw [hj1_nat]; omega)
          ⟨shJ.set j.toNat (shJ[j.toNat - 1]'hj1_shJ), ?_, hmJ'⟩
        rw [hj1_nat]
        refine ⟨by simp [hj_len], by omega, by omega, ?_, ?_,
          by rw [loList_set]; exact hstep.1, by rw [loList_set]; exact hstep.2⟩
        · rw [loList_set, ← loList_getElem shJ hj1_shJ]
          exact (m7_shift_slice_perm (x64.setWidth 32) (by omega) (by omega) (by omega)
            (by simp [hj_len])).trans hJ.perm
        · intro q hq1 hq2 _
          by_cases hqj : q = j.toNat
          · subst hqj; rw [List.getElem?_set_self hj_shJ, Option.getD_some]
            rwa [List.getElem?_eq_getElem hj1_shJ, Option.getD_some] at hp_j1
          · rw [List.getElem?_set_ne (Ne.symm hqj)]; exact hJ.packed q hq1 hq2 hqj
      · have hnc : ¬ ((x64 >>> 32).toNat < ((shJ[j.toNat - 1]'hj1_shJ) >>> 32).toNat) := by
          assumption
        rw [hx_pack, packedEntry_sortLvlAt hj1_shJ hp_j1] at hnc
        exact hJs_1 mJ ⟨shJ, Ins64FinInv.mk hJ (fun _ => Nat.le_of_not_lt hnc), hmJ⟩
    · exact hJs_1 mJ ⟨shJ, Ins64FinInv.mk hJ (fun hgt => absurd hgt (by
        have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega)), hmJ⟩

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
  unfold sortInsAfterPackSub
  refine wp_while_state1 (fun i : BitVec 64 => i) (fun i => h.tmp_len.toNat - i.toNat)
    (fun i mI => ∃ shI, Ins64OuterInv tmp lvl shI h.tmp_len.toNat i.toNat ∧
      (array (t := i64) h.wsort shI ⋆ R0) mI)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact hJ 2#64 mK ⟨sh1, ⟨hsh1_len, by decide, by change 2 ≤ _; omega,
        List.Perm.of_eq hsh1_slice,
        hsh1_pack, fun a b ha hab hb => by
          have heq : a = b := by change _ < 2 at hb; omega
          subst heq; exact Nat.le_refl _⟩, by fperm [R0] hmK⟩)
    (fun J_out i mI ⟨shI, hI, hmI⟩ hOut => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hlt : i.toNat < h.tmp_len.toNat := hc
    have hi_len := hI.len; have hi2 := hI.i_ge2
    have hi_sh : i.toNat < shI.length := by omega
    refine wp_ld64 hmI rfl hi_sh ?_; c0_hfast_nogrp_nobound
    have hx_pack : PackedEntry lvl (shI[i.toNat]'hi_sh) := by
      have hp' := hI.packed i.toNat (by omega) hlt
      rwa [List.getElem?_eq_getElem hi_sh, Option.getD_some] at hp'
    have hx_self : (loList shI).set i.toNat ((shI[i.toNat]'hi_sh).setWidth 32) = loList shI := by
      rw [← loList_getElem shI hi_sh, List.set_getElem_self]
    exact sort_ins_inner_wp (J_out := J_out) hle32 hlt hI hx_pack hx_self hmI
      (fun ys m' hdec hinv => hOut ys.1 m' hdec hinv)
  · have hi_eq : i.toNat = h.tmp_len.toNat := by have := hI.i_le; omega
    exact sort_ins_unpack_wp Γ hp h tmp lvl wsort shI R mI Q X hpre hgt2 hle32 hI.len
      hI.perm (by rw [← hi_eq]; exact hI.sorted) (by fperm [R0] hmI) hQ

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
  obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre
  have hw_ge : 2 * h.tmp_len.toNat ≤ wsort.length := by omega
  let sh0 := packU32ToU64 (wsort.take (2 * h.tmp_len.toNat))
  have hsh0_len : sh0.length = h.tmp_len.toNat := by
    dsimp only [sh0]; rw [packU32ToU64_length, List.length_take_of_le hw_ge]; omega
  let R0 : Mem 64 → Prop := Eq (h.At hp) ⋆
    array (t := i32) (h.wsort + BitVec.ofNat 64 (4 * (2 * h.tmp_len.toNat)))
      (wsort.drop (2 * h.tmp_len.toNat)) ⋆ R
  have hm0 : (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
      array (t := i64) h.wsort sh0 ⋆ R0) m := by
    rw [array32_pack64_prefix_focus h.wsort wsort h.tmp_len.toNat hw_ge] at hm
    fperm [R0, sh0] hm
  unfold sortInsPackSub
  refine wp_while_state1 (fun k : BitVec 64 => k) (fun k => h.tmp_len.toNat - k.toNat)
    (fun k mK => ∃ shK, Pack64Inv tmp lvl h.tmp_len.toNat k.toNat shK ∧
      (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
        array (t := i64) h.wsort shK ⋆ R0) mK)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact hJ 1#64 m ⟨sh0, ⟨hsh0_len, by decide, by change 1 ≤ _; omega,
        by show m7Slice (loList sh0) 1 1 = m7Slice tmp 1 1
           rw [m7Slice_nil _ (Nat.le_refl 1), m7Slice_nil _ (Nat.le_refl 1)],
        fun _ h1 h2 => by change _ < 1 at h2; omega⟩, hm0⟩)
    (fun _ k mK ⟨shK, hK, hmK⟩ hRec => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hlt : k.toNat < h.tmp_len.toNat := hc
    have hK_len := hK.len; have hK_k1 := hK.k_ge1; have hK_kle := hK.k_le
    have hk_tmp : k.toNat < tmp.length := by omega
    have hk_sh : k.toNat < shK.length := by omega
    have hx_div : (tmp[k.toNat]'hk_tmp).toNat / 2 < lvl.length := by
      have := hlits_lt k.toNat hK_k1 hlt
      rw [List.getElem?_eq_getElem hk_tmp, Option.getD_some] at this; omega
    refine wp_ld32 (by fperm hmK) rfl hk_tmp ?_; c0_hfast_nogrp_nobound
    refine wp_ld32 (by fperm hmK) (bv32_zext64_shr1_toNat _) hx_div ?_; c0_hfast_nogrp_nobound
    refine wp_st64 (by fperm hmK) rfl hk_sh fun mK' hmK' => ?_; c0_hfast_nogrp_nobound
    have hk1 : (k + 1#64).toNat = k.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
    let x := tmp[k.toNat]'hk_tmp
    let lx := lvl[x.toNat / 2]'hx_div
    have hpack_lo : (u32PairToU64 x lx).setWidth 32 = x := u64ToU32Lo_u32PairToU64 x lx
    have hp_new : PackedEntry lvl (u32PairToU64 x lx) := by
      dsimp only [PackedEntry]
      rw [u32PairToU64_hi_toNat, hpack_lo, List.getElem?_eq_getElem hx_div, Option.getD_some]
    refine hRec (k + 1#64) mK' (by rw [hk1]; omega)
      ⟨shK.set k.toNat (u32PairToU64 x lx),
        ⟨by simp [hK_len], by omega, by omega,
          by rw [hk1, loList_set, hpack_lo,
               m7Slice_set_end _ _ hK_k1 (by simp [hK_len]; omega),
               m7Slice_append_succ tmp hK_k1 (by omega), hK.slice_eq],
          fun q hq1 hq2 => by
            by_cases hqk : q = k.toNat
            · subst hqk; rw [List.getElem?_set_self hk_sh, Option.getD_some]; exact hp_new
            · rw [List.getElem?_set_ne (Ne.symm hqk)]; exact hK.packed q hq1 (by omega)⟩,
        by fperm hmK'⟩
  · have hk_eq : k.toNat = h.tmp_len.toNat := by have := hK.k_le; omega
    exact hkAfter shK mK hK.len (by rw [← hk_eq]; exact hK.slice_eq)
      (fun q hq1 hq2 => hK.packed q hq1 (by omega)) (by fperm [R0] hmK)

/-! ## 3. Copy & Min/Max Scan + Counting-Sort / Merge-Sort Tail (`tlen > 32`) -/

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
  obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre
  unfold sortCopySub
  refine wp_while_state (ts := [i32, i32, i64])
    (fun p : BitVec 32 × BitVec 32 × BitVec 64 × PUnit => p)
    (fun p => h.tmp_len.toNat - p.2.2.1.toNat)
    (fun ⟨minL, maxL, k, ⟨⟩⟩ mC =>
      ∃ sh, CopyInv tmp lvl wsort sh h.tmp_len.toNat k.toNat minL maxL ∧
        (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
          array (t := i32) h.wsort sh ⋆ hdrR h hp R) mC)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      refine hJ (l1, l1, 2#64, ()) m0 ⟨wsort.set 1 (tmp[1]'(by omega)),
        ⟨by simp, by decide, by change 2 ≤ _; omega, ?_, hl1_nat, hl1_nat⟩, hm0⟩
      rw [show (2#64 : BitVec 64).toNat = 1 + 1 from rfl,
        m7Slice_set_end _ _ (by decide) (by omega),
        m7Slice_nil _ (by decide), m7Slice_append_succ _ (by decide) (by omega),
        m7Slice_nil _ (by decide)])
    (fun _ ⟨minL, maxL, k, ⟨⟩⟩ mC ⟨sh, hC, hmC⟩ hRec => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hlt : k.toNat < h.tmp_len.toNat := hc
    have hlenC := hC.len; have hk2 := hC.k_ge2
    have hk_tmp : k.toNat < tmp.length := by omega
    have hk_sh : k.toNat < sh.length := by omega
    have hx_div : (tmp[k.toNat]'hk_tmp).toNat / 2 < lvl.length := by
      have := hlits_lt k.toNat (by omega) hlt
      rw [List.getElem?_eq_getElem hk_tmp, Option.getD_some] at this; omega
    refine wp_ld32 (by fperm hmC) rfl hk_tmp ?_; c0_hfast_nogrp_nobound
    refine wp_st32 (by fperm hmC) rfl hk_sh fun mC' hmC' => ?_; c0_hfast_nogrp_nobound
    refine wp_ld32 (by fperm hmC') (bv32_zext64_shr1_toNat _) hx_div ?_; c0_hfast_nogrp_nobound
    have hlx_eq : (lvl[(tmp[k.toNat]'hk_tmp).toNat / 2]'hx_div).toNat =
        sortLvlAt lvl tmp k.toNat := sort_lvl_getElem hk_tmp hx_div
    refine wp_join_group (ts := [i32])
      (fun ⟨minL', ⟨⟩⟩ m1 => mC' = m1 ∧ minL'.toNat = min minL.toNat (sortLvlAt lvl tmp k.toNat))
      (fun _ ⟨minL', ⟨⟩⟩ m1 ⟨hm1, hmin'⟩ => ?_)
      (fun _ hJ => by
        c0_hfast_nogrp_nobound
        · exact hJ (lvl[(tmp[k.toNat]'hk_tmp).toNat / 2]'hx_div, ()) mC'
            ⟨rfl, by rw [← hlx_eq]; omega⟩
        · exact hJ (minL, ()) mC' ⟨rfl, by rw [← hlx_eq]; omega⟩)
    subst hm1; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_join_group (ts := [i32])
      (fun ⟨maxL', ⟨⟩⟩ m2 => mC' = m2 ∧ maxL'.toNat = max maxL.toNat (sortLvlAt lvl tmp k.toNat))
      (fun _ ⟨maxL', ⟨⟩⟩ m2 ⟨hm2, hmax'⟩ => ?_)
      (fun _ hJ => by
        c0_hfast_nogrp_nobound
        · exact hJ (lvl[(tmp[k.toNat]'hk_tmp).toNat / 2]'hx_div, ()) mC'
            ⟨rfl, by rw [← hlx_eq]; omega⟩
        · exact hJ (maxL, ()) mC' ⟨rfl, by rw [← hlx_eq]; omega⟩)
    subst hm2; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    have hk1 : (k + 1#64).toNat = k.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
    exact hRec (minL', maxL', k + 1#64, ()) mC' (by dsimp only; rw [hk1]; omega)
      ⟨sh.set k.toNat (tmp[k.toNat]'hk_tmp),
        copyInv_step hC hlt h.tmp_len.isLt (by omega) (by omega) hmin' hmax', by fperm hmC'⟩
  · have hk_eq : k.toNat = h.tmp_len.toNat := by have := hC.k_le; omega
    exact hkTail minL maxL k sh mC hC.len (hk_eq ▸ hC.slice_eq) (hk_eq ▸ hC.min_eq)
      (hk_eq ▸ hC.max_eq) hmC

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
  simp only [hk_eq] at h3; exact h3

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
        List.getElem?_eq_getElem hsh_len, Option.getD_some, Lib.BvIndex.bv32_add1_toNat hv_lt]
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
    · rw [List.getElem?_set_ne (by omega : mv + b ≠ mv + q)]; exact hP.pref q (by omega)
  · intro q hq1 hq2
    rw [List.getElem?_set_ne (by omega : mv + b ≠ mv + q)]; exact hP.suf q (by omega) hq2

private theorem sort_zero_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort sh : List (BitVec 32)) (R : Mem 64 → Prop) (mC : Mem 64)
    (Q : Post []) (X : XPost) (sp : BitVec 64) (kNext : Expr Val Cont [])
    (hmv : h.max_vars.toNat < 2 ^ 32) (htlen_le : h.tmp_len.toNat ≤ h.max_vars.toNat)
    (hwsort_len : 2 * h.max_vars.toNat ≤ wsort.length) (hsh_len : sh.length = wsort.length)
    (hslice : m7Slice sh 1 h.tmp_len.toNat = m7Slice tmp 1 h.tmp_len.toNat)
    (hsp_mv : sp.toNat ≤ h.max_vars.toNat)
    (hmC : (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.wsort sh ⋆ hdrR h hp R) mC)
    (hkNext : ∀ shZ mZ, CountZeroInv tmp wsort shZ h.tmp_len.toNat h.max_vars.toNat sp.toNat
      sp.toNat → (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort shZ ⋆ hdrR h hp R) mZ → wp Γ Q X kNext mZ) :
    wp Γ Q X (sortZeroExpr h.max_vars sp h.wsort kNext) mC := by
  dsimp only [sortZeroExpr]
  refine wp_while_state1 (fun b : BitVec 64 => b) (fun b => sp.toNat - b.toNat)
    (fun b mZ => ∃ shZ, CountZeroInv tmp wsort shZ h.tmp_len.toNat h.max_vars.toNat
      sp.toNat b.toNat ∧ (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort shZ ⋆ hdrR h hp R) mZ)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact hJ 0#64 mC ⟨sh, ⟨hsh_len, hslice, Nat.zero_le _,
        fun _ hq => absurd hq (Nat.not_lt_zero _)⟩, hmC⟩)
    (fun _ b mZ ⟨shZ, hZ, hmZ⟩ hRec => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hlt_b : b.toNat < sp.toNat := hc
    have hZ_len := hZ.len
    have hadd_mb : (h.max_vars + b).toNat = h.max_vars.toNat + b.toNat :=
      Lib.BvIndex.bv64_add_toNat (by omega)
    have hmb_sh : h.max_vars.toNat + b.toNat < shZ.length := by omega
    refine wp_st32 (by fperm hmZ) hadd_mb hmb_sh fun mZ' hmZ' => ?_; c0_hfast_nogrp_nobound
    have hb1 : (b + 1#64).toNat = b.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
    exact hRec (b + 1#64) mZ' (by rw [hb1]; omega)
      ⟨shZ.set (h.max_vars.toNat + b.toNat) 0#32,
        ⟨by simp [hZ_len], by rw [m7Slice_set_outside _ _ (Or.inr (by omega)), hZ.slice],
          by omega, fun q hq => by
            by_cases hqb : q = b.toNat
            · subst hqb; rw [List.getElem?_set_self hmb_sh]
            · rw [List.getElem?_set_ne (by omega), hZ.zeroed q (by omega)]⟩,
        by fperm hmZ'⟩
  · have hb_eq : b.toNat = sp.toNat := by have := hZ.b_le; omega
    exact hkNext shZ mZ (hb_eq ▸ hZ) hmZ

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
        array (t := i32) h.wsort shH ⋆ hdrR h hp R) mH → wp Γ Q X kNext mH) :
    wp Γ Q X (sortHistExpr h.max_vars h.tmp_len h.level h.wsort minL kNext) mZ := by
  obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre
  generalize hspan0_eq : sortLvlSpan lvl tmp h.tmp_len.toNat = span0
  generalize hminL0_eq : minLvlRange lvl tmp h.tmp_len.toNat = minL0
  rw [hspan0_eq] at hspan_mv hZ; rw [hminL0_eq] at hmin_eq
  dsimp only [sortHistExpr]
  refine wp_while_state1 (fun kH : BitVec 64 => kH) (fun kH => h.tmp_len.toNat - kH.toNat)
    (fun kH mH => ∃ shH, CountHistInv tmp lvl wsort shH h.tmp_len.toNat
      h.max_vars.toNat minL0 span0 kH.toNat ∧
      (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort shH ⋆ hdrR h hp R) mH)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact hJ 1#64 mZ ⟨shZ, ⟨hZ.len, hZ.slice, by decide, by change 1 ≤ _; omega, fun q hq => by
        rw [hZ.zeroed q hq, Option.getD_some, show (1#64 : BitVec 64).toNat = 1 from rfl,
          m7Slice_nil _ (Nat.le_refl 1), m7BktCnt_nil]; rfl⟩, hmZ⟩)
    (fun _ kH mH ⟨shH, hH, hmH⟩ hRec => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hlt : kH.toNat < h.tmp_len.toNat := hc
    have hH_len := hH.len; have hH_k1 := hH.k_ge1
    have hk_tmp : kH.toNat < tmp.length := by omega
    have hk_sh : kH.toNat < shH.length := by omega
    have hsh_eq_k : shH[kH.toNat]'hk_sh = tmp[kH.toNat]'hk_tmp :=
      m7Slice_eq_getElem hH.slice hH_k1 hlt (by omega) (by omega)
    have hx_div : (shH[kH.toNat]'hk_sh).toNat / 2 < lvl.length := by
      rw [hsh_eq_k]; have := hlits_lt kH.toNat hH_k1 hlt
      rw [List.getElem?_eq_getElem hk_tmp, Option.getD_some] at this; omega
    refine wp_ld32 (by fperm hmH) rfl hk_sh ?_; c0_hfast_nogrp_nobound
    refine wp_ld32 (by fperm hmH) (bv32_zext64_shr1_toNat _) hx_div ?_; c0_hfast_nogrp_nobound
    have hmm := m7Bkt_lt_span (lvl := lvl) hgt2 hH_k1 hlt (Nat.le_trans htlen_le htmp_len)
    rw [hminL0_eq, hspan0_eq] at hmm
    let b0 := m7Bkt lvl minL0 (tmp[kH.toNat]'hk_tmp)
    have hb0_lt : b0 < span0 := hmm.2
    have hlv_eq : (lvl[(shH[kH.toNat]'hk_sh).toNat / 2]'hx_div).toNat =
        (lvl[(tmp[kH.toNat]'hk_tmp).toNat / 2]?.getD 0#32).toNat := by
      have hx' : (tmp[kH.toNat]'hk_tmp).toNat / 2 < lvl.length := by rwa [← hsh_eq_k]
      rw [List.getElem?_eq_getElem hx', Option.getD_some]; congr 1; simp only [hsh_eq_k]
    have hbi_eq : (BitVec.setWidth 64 (lvl[(shH[kH.toNat]'hk_sh).toNat / 2]'hx_div) -
        BitVec.setWidth 64 minL).toNat = b0 := by
      dsimp only [b0, m7Bkt]
      rw [Lib.BvIndex.bv64_sub_toNat (by
          rw [Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat, hlv_eq, hmin_eq]
          exact hmm.1),
        Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat, hlv_eq, hmin_eq]
    have hidx_eq : (h.max_vars + (BitVec.setWidth 64 (lvl[(shH[kH.toNat]'hk_sh).toNat / 2]'hx_div) -
        BitVec.setWidth 64 minL)).toNat = h.max_vars.toNat + b0 := by
      rw [Lib.BvIndex.bv64_add_toNat (by omega), hbi_eq]
    have hmb_sh : h.max_vars.toNat + b0 < shH.length := by omega
    refine wp_ld32 (by fperm hmH) hidx_eq hmb_sh ?_; c0_hfast_nogrp_nobound
    refine wp_st32 (by fperm hmH) hidx_eq hmb_sh fun mH' hmH' => ?_; c0_hfast_nogrp_nobound
    have hk1 : (kH + 1#64).toNat = kH.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
    exact hRec (kH + 1#64) mH' (by rw [hk1]; omega)
      ⟨shH.set (h.max_vars.toNat + b0) (shH[h.max_vars.toNat + b0]'hmb_sh + 1#32),
        hk1 ▸ countHistInv_step hH hlt htlen_le htmp_len hspan_mv hwsort_len hmv rfl hb0_lt,
        by fperm hmH'⟩
  · have hkH_eq : kH.toNat = h.tmp_len.toNat := by have := hH.k_le; omega
    refine hkNext shH mH ⟨hH.len, hH.slice, by omega, Nat.le_refl _, fun b hb => ?_⟩ hmH
    rw [hminL0_eq, ← hkH_eq]; exact hH.hist b (hspan0_eq.symm ▸ hb)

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
        array (t := i32) h.wsort shP ⋆ hdrR h hp R) mP → wp Γ Q X kNext mP) :
    wp Γ Q X (sortPrefExpr h.max_vars sp h.wsort kNext) mH := by
  obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre
  generalize hspan0_eq : sp.toNat = span0
  generalize hminL0_eq : minLvlRange lvl tmp h.tmp_len.toNat = minL0
  generalize htot_eq : m7BktCnt lvl minL0 (m7Slice tmp 1 h.tmp_len.toNat) = tot
  rw [hspan0_eq] at hsp_eq hspan_mv hH; rw [hminL0_eq] at hH
  dsimp only [sortPrefExpr]
  refine wp_while_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 × PUnit => p)
    (fun p => span0 - p.1.toNat)
    (fun ⟨bP, pos, ⟨⟩⟩ mP => ∃ shP, CountPrefInv tmp lvl wsort shP h.tmp_len.toNat
      h.max_vars.toNat minL0 span0 bP.toNat pos.toNat ∧
      (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort shP ⋆ hdrR h hp R) mP)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact hJ (0#64, 1#64, ()) mH ⟨shH, ⟨hH.len, hH.slice, Nat.zero_le _,
        by simp [m7PrefixStart_zero], fun _ hq => absurd hq (Nat.not_lt_zero _),
        fun q _ hq => hH.hist q hq⟩, hmH⟩)
    (fun _ ⟨bP, pos, ⟨⟩⟩ mP ⟨shP, hP, hmP⟩ hRec => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hlt_P : bP.toNat < span0 := by rw [← hspan0_eq]; exact hc
    have hP_len := hP.len
    have hadd_mbp : (h.max_vars + bP).toNat = h.max_vars.toNat + bP.toNat :=
      Lib.BvIndex.bv64_add_toNat (by omega)
    have hmb_sh : h.max_vars.toNat + bP.toNat < shP.length := by omega
    refine wp_ld32 (by fperm hmP) hadd_mbp hmb_sh ?_; c0_hfast_nogrp_nobound
    refine wp_st32 (by fperm hmP) hadd_mbp hmb_sh fun mP' hmP' => ?_; c0_hfast_nogrp_nobound
    have hst := countPrefInv_step (hminL0_eq ▸ hP) hlt_P hgt2 htlen_le htmp_len
      hspan_mv hwsort_len hmv hsp_eq
    have hc_eq : (shP[h.max_vars.toNat + bP.toNat]'hmb_sh).toNat = tot bP.toNat := by
      rw [← htot_eq, ← hP.suf bP.toNat (Nat.le_refl _) hlt_P,
        List.getElem?_eq_getElem hmb_sh, Option.getD_some]
    have hc_lt : tot bP.toNat ≤ h.tmp_len.toNat := by
      rw [← htot_eq]
      have := m7BktCnt_le lvl minL0 (m7Slice tmp 1 h.tmp_len.toNat) bP.toNat
      have hl := m7Slice_length tmp 1 h.tmp_len.toNat; omega
    have hpos_le : pos.toNat ≤ h.tmp_len.toNat := by
      have hs_end : m7PrefixStart tot (sortLvlSpan lvl tmp h.tmp_len.toNat) = h.tmp_len.toNat := by
        rw [← htot_eq, ← hminL0_eq]
        exact m7PrefixStart_bkt_span (lvl := lvl) hgt2 (Nat.le_trans htlen_le htmp_len)
      have hm := m7PrefixStart_mono (tot := tot) (Nat.le_of_lt hlt_P)
      have hpos_eq' := hP.pos_eq; rw [htot_eq] at hpos_eq'
      rw [← hpos_eq', hsp_eq] at hm; omega
    have hb1 : (bP + 1#64).toNat = bP.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
    have hp1 : (pos + BitVec.setWidth 64 (shP[h.max_vars.toNat + bP.toNat]'hmb_sh)).toNat =
        pos.toNat + (shP[h.max_vars.toNat + bP.toNat]'hmb_sh).toNat := by
      rw [Lib.BvIndex.bv64_add_toNat (by rw [Lib.BvIndex.bv32_zext64_toNat, hc_eq]; omega),
        Lib.BvIndex.bv32_zext64_toNat]
    have htrunc : BitVec.setWidth 32 pos = BitVec.ofNat 32 pos.toNat :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
    refine hRec (bP + 1#64, pos + BitVec.setWidth 64 (shP[h.max_vars.toNat + bP.toNat]'hmb_sh), ())
      mP' (by dsimp only; rw [hb1]; omega)
      ⟨shP.set (h.max_vars.toNat + bP.toNat) (BitVec.ofNat 32 pos.toNat),
        by rw [hb1, hp1, ← hminL0_eq]; exact hst, by rw [← htrunc]; fperm hmP'⟩
  · have hbP_eq : bP.toNat = span0 := by have := hP.b_le; omega
    have hpr : ∀ q < sp.toNat, (shP[h.max_vars.toNat + q]?.getD 0#32).toNat =
        m7PrefixStart (m7BktCnt lvl (minLvlRange lvl tmp h.tmp_len.toNat)
          (m7Slice tmp 1 h.tmp_len.toNat)) q := fun q hq => by
      rw [hminL0_eq]; exact hP.pref q (hbP_eq ▸ hspan0_eq ▸ hq)
    exact hkNext shP mP ⟨hP.len, hP.slice, Nat.le_refl _, rfl, hpr,
      fun _ hq1 hq2 => absurd hq1 (Nat.not_le.mpr hq2)⟩ hmP

private theorem sort_scat_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort shP : List (BitVec 32)) (R : Mem 64 → Prop) (mP : Mem 64)
    (Q : Post []) (X : XPost) (minL : BitVec 32)
    (hpre : SortDeducedPre h tmp lvl wsort) (hgt32 : ¬ h.tmp_len.toNat ≤ 32)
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
  have hP_pref := hP.pref; have hP_len := hP.len; have hP_slice := hP.slice
  generalize hspan0_eq : sortLvlSpan lvl tmp h.tmp_len.toNat = span0
  generalize hminL0_eq : minLvlRange lvl tmp h.tmp_len.toNat = minL0
  generalize htot_eq : m7BktCnt lvl minL0 (m7Slice tmp 1 h.tmp_len.toNat) = tot
  rw [hspan0_eq] at hspan_mv hP_pref; rw [hminL0_eq] at hmin_eq hP_pref
  dsimp only [sortScatExpr]
  refine wp_while_state1 (fun kS : BitVec 64 => kS) (fun kS => h.tmp_len.toNat - kS.toNat)
    (fun kS mS => ∃ tmpS shS, CountScatInv tmp lvl wsort tmpS shS h.tmp_len.toNat
      h.max_vars.toNat minL0 span0 kS.toNat ∧
      (array (t := i32) h.tmp_lits tmpS ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort shS ⋆ hdrR h hp R) mS)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      have hinit : CountScatInv tmp lvl wsort tmp shP h.tmp_len.toNat h.max_vars.toNat
          minL0 span0 1 := by
        rw [← hminL0_eq]
        exact countScatInv_init hP_len hP_slice (by omega) (by omega) fun q hq => by
          rw [hminL0_eq]; exact hP_pref q hq
      exact hJ 1#64 mP ⟨tmp, shP, hinit, hmP⟩)
    (fun _ kS mS ⟨tmpS, shS, hS, hmS⟩ hRec => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hltS : kS.toNat < h.tmp_len.toNat := hc
    have hS_len := hS.tmp_len; have hS_shlen := hS.sh_len; have hS_k1 := hS.k_ge1
    have hgt2 : 2 ≤ h.tmp_len.toNat := by omega
    have htlen_tmp : h.tmp_len.toNat ≤ tmp.length := Nat.le_trans htlen_le htmp_len
    have hk_tmp : kS.toNat < tmp.length := Nat.lt_of_lt_of_le hltS htlen_tmp
    have hk_sh : kS.toNat < shS.length := by omega
    have hsh_eq_k : shS[kS.toNat]'hk_sh = tmp[kS.toNat]'hk_tmp :=
      m7Slice_eq_getElem hS.sh_slice hS_k1 hltS (by omega) htlen_tmp
    have hx_div : (shS[kS.toNat]'hk_sh).toNat / 2 < lvl.length := by
      rw [hsh_eq_k]; have := hlits_lt kS.toNat hS_k1 hltS
      rw [List.getElem?_eq_getElem hk_tmp, Option.getD_some] at this; omega
    refine wp_ld32 (by fperm hmS) rfl hk_sh ?_; c0_hfast_nogrp_nobound
    refine wp_ld32 (by fperm hmS) (bv32_zext64_shr1_toNat _) hx_div ?_; c0_hfast_nogrp_nobound
    have hmm := m7Bkt_lt_span (lvl := lvl) hgt2 hS_k1 hltS htlen_tmp
    rw [hminL0_eq, hspan0_eq] at hmm
    let b0 := m7Bkt lvl minL0 (tmp[kS.toNat]'hk_tmp)
    have hb0_lt : b0 < span0 := hmm.2
    have hb0_sh : h.max_vars.toNat + b0 < shS.length := by omega
    have hlv_eq : (lvl[(shS[kS.toNat]'hk_sh).toNat / 2]'hx_div).toNat =
        (lvl[(tmp[kS.toNat]'hk_tmp).toNat / 2]?.getD 0#32).toNat := by
      have hx' : (tmp[kS.toNat]'hk_tmp).toNat / 2 < lvl.length := by rwa [← hsh_eq_k]
      rw [List.getElem?_eq_getElem hx', Option.getD_some]; congr 1; simp only [hsh_eq_k]
    have hbi_eq : (BitVec.setWidth 64 (lvl[(shS[kS.toNat]'hk_sh).toNat / 2]'hx_div) -
        BitVec.setWidth 64 minL).toNat = b0 := by
      dsimp only [b0, m7Bkt]
      rw [Lib.BvIndex.bv64_sub_toNat (by
          rw [Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat, hlv_eq, hmin_eq]
          exact hmm.1),
        Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat, hlv_eq, hmin_eq]
    have hidx_eq : (h.max_vars + (BitVec.setWidth 64 (lvl[(shS[kS.toNat]'hk_sh).toNat / 2]'hx_div) -
        BitVec.setWidth 64 minL)).toNat = h.max_vars.toNat + b0 := by
      rw [Lib.BvIndex.bv64_add_toNat (by omega), hbi_eq]
    have hsh_b0 := hS.sh_bkt b0 hb0_lt
    have hs_end := m7PrefixStart_bkt_span (lvl := lvl) hgt2 htlen_tmp
    rw [hminL0_eq, hspan0_eq, htot_eq] at hs_end
    have hstep := m7BktCnt_lt_succ (lvl := lvl) (tmp := tmp) (minL := minL0)
      hS_k1 hltS htlen_tmp rfl
    rw [htot_eq] at hstep
    have hm_mono := m7PrefixStart_mono (tot := tot) (Nat.succ_le_of_lt hb0_lt)
    rw [m7PrefixStart_succ] at hm_mono
    let dstV := shS[h.max_vars.toNat + b0]'hb0_sh
    have hdstV_eq : dstV.toNat =
        m7PrefixStart tot b0 + m7BktCnt lvl minL0 (m7Slice tmp 1 kS.toNat) b0 := by
      rw [List.getElem?_eq_getElem hb0_sh, Option.getD_some, htot_eq] at hsh_b0; exact hsh_b0
    have hdst_lt : dstV.toNat < h.tmp_len.toNat := by
      exact Nat.lt_of_lt_of_le (by rw [hdstV_eq]; exact Nat.add_lt_add_left hstep _)
        (hs_end ▸ hm_mono)
    have hdst_tmp : dstV.toNat < tmpS.length := by omega
    refine wp_ld32 (by fperm hmS) hidx_eq hb0_sh ?_; c0_hfast_nogrp_nobound
    refine wp_st32 (by fperm hmS) hidx_eq hb0_sh fun mS1 hmS1 => ?_; c0_hfast_nogrp_nobound
    refine wp_st32 (by fperm hmS1) (Lib.BvIndex.bv32_zext64_toNat _) hdst_tmp
      fun mS2 hmS2 => ?_; c0_hfast_nogrp_nobound
    have hk1S : (kS + 1#64).toNat = kS.toNat + 1 := Lib.BvIndex.bv64_add1_toNat (by omega)
    have hcs0 := countScatInv_step (hminL0_eq ▸ hS) hspan0_eq.symm hltS hgt2
      htlen_le htmp_len hmv hspan_mv hwsort_len
    dsimp only at hcs0; rw [hminL0_eq, htot_eq] at hcs0
    have hdst_inc : BitVec.setWidth 32 (BitVec.setWidth 64 dstV + 1#64) =
        BitVec.ofNat 32 (m7PrefixStart tot b0 +
          m7BktCnt lvl minL0 (m7Slice tmp 1 kS.toNat) b0 + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth,
        Lib.BvIndex.bv64_add1_toNat (by rw [Lib.BvIndex.bv32_zext64_toNat]; omega),
        Lib.BvIndex.bv32_zext64_toNat, BitVec.toNat_ofNat, hdstV_eq]
    refine hRec (kS + 1#64) mS2 (by rw [hk1S]; omega)
      ⟨tmpS.set (m7PrefixStart tot b0 + m7BktCnt lvl minL0 (m7Slice tmp 1 kS.toNat) b0)
          (tmp[kS.toNat]'hk_tmp),
        shS.set (h.max_vars.toNat + b0) (BitVec.ofNat 32 (m7PrefixStart tot b0 +
          m7BktCnt lvl minL0 (m7Slice tmp 1 kS.toNat) b0 + 1)),
        hk1S ▸ hcs0, ?_⟩
    have hmS2' : (array (t := i32) h.tmp_lits (tmpS.set dstV.toNat (shS[kS.toNat]'hk_sh)) ⋆
        array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort (shS.set (h.max_vars.toNat + b0)
          (BitVec.setWidth 32 (BitVec.setWidth 64 dstV + 1#64))) ⋆ hdrR h hp R) mS2 := by
      fperm hmS2
    rw [hdstV_eq, hsh_eq_k, hdst_inc] at hmS2'; exact hmS2'
  · have hkS_eq : kS.toNat = h.tmp_len.toNat := by have := hS.k_le; omega
    have hfin := countScatInv_final (hminL0_eq ▸ (hkS_eq ▸ hS)) hspan0_eq.symm
      (by omega) (Nat.le_trans htlen_le htmp_len)
    exact hQ tmpS shS mS (sortDeducedPost_of_slice hpre (by omega) hS.tmp_len hS.sh_len
      hS.head hS.tail hfin.1 hfin.2) (by fperm [hdrR] hmS)

private theorem sort_tail_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort sh : List (BitVec 32)) (R : Mem 64 → Prop) (mC : Mem 64)
    (Q : Post []) (X : XPost) (minL maxL : BitVec 32)
    (hpre : SortDeducedPre h tmp lvl wsort) (hgt32 : ¬ h.tmp_len.toNat ≤ 32)
    (hlenC : sh.length = wsort.length)
    (hsliceC : m7Slice sh 1 h.tmp_len.toNat = m7Slice tmp 1 h.tmp_len.toNat)
    (hmin_eq : minL.toNat = minLvlRange lvl tmp h.tmp_len.toNat)
    (hmax_eq : maxL.toNat = maxLvlRange lvl tmp h.tmp_len.toNat)
    (hmC : (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.wsort sh ⋆ hdrR h hp R) mC)
    (hQ : ∀ tmp' wsort' m',
      SortDeducedPost h tmp lvl wsort tmp' wsort' →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' → Q () m') :
    wp Γ Q X (sortTailExpr h.tmp_len h.max_vars h.tmp_lits h.level h.wsort minL maxL) mC := by
  have hpre0 := hpre
  obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, _⟩ := hpre0
  have h1 := min_le_maxLvlRange lvl tmp h.tmp_len.toNat
  have h2 := maxLvlRange_lt_pow32 lvl tmp h.tmp_len.toNat
  have hsp_val : (BitVec.setWidth 64 maxL - BitVec.setWidth 64 minL + 1#64).toNat =
      sortLvlSpan lvl tmp h.tmp_len.toNat := by
    dsimp only [sortLvlSpan]
    rw [Lib.BvIndex.bv64_add1_toNat (by
        rw [Lib.BvIndex.bv64_sub_toNat (by
            rw [Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat]; omega),
          Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat]; omega),
      Lib.BvIndex.bv64_sub_toNat (by
        rw [Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat]; omega),
      Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat, hmin_eq, hmax_eq]
  have hshl2 : ((h.tmp_len - 1#64) <<< BitVec.signExtend 64 2#32).toNat =
      4 * (h.tmp_len.toNat - 1) := by
    change ((h.tmp_len - 1#64) <<< (2 : Nat)).toNat = _
    have hs1 := Lib.BvIndex.bv64_sub1_toNat (a := h.tmp_len) (by omega)
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hs1, Nat.mod_eq_of_lt (by omega)]; omega
  dsimp only [sortTailExpr]
  c0_hfast_nogrp_nobound
  · have hspan1 : sortLvlSpan lvl tmp h.tmp_len.toNat = 1 := by
      have heq : BitVec.setWidth 64 maxL - BitVec.setWidth 64 minL + 1#64 = 1#64 := hc
      rw [← hsp_val, heq]; rfl
    exact hQ tmp sh mC (sortDeducedPost_of_slice hpre (by omega) rfl hlenC
      rfl (fun _ _ => rfl) (List.Perm.refl _) (sortLvlSpan_eq1_sorted (by omega) hspan1))
      (by fperm [hdrR] hmC)
  · refine wp_join0 (fun m1 => mC = m1)
      (fun _ m1 hm1 => by
        subst hm1; rw [Blocks.get_here]
        exact sort_sort_merge_wp Γ h tmp lvl wsort sh (hdrR h hp R) mC Q X hpre hgt32 hlenC hmC
          fun tmp' wsort' m'' hpost hm'' => hQ tmp' wsort' m'' hpost (by fperm [hdrR] hm''))
      (fun _ hJ => ?_)
    c0_hfast_nogrp_nobound
    · have hspan_mv : sortLvlSpan lvl tmp h.tmp_len.toNat ≤ h.max_vars.toNat := by
        dsimp only [sortLvlSpan]
        have h1b : (1 : BitVec 64).toNat = 1 := rfl
        have hmin_lt := minL.isLt; have hmax_lt := maxL.isLt
        have hle : (2 ^ 64 - minL.toNat % 2 ^ 64 + maxL.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 ≤
            h.max_vars.toNat := by assumption
        rw [h1b, Nat.mod_eq_of_lt (by omega : minL.toNat < 2 ^ 64)] at hle
        have hsum : 2 ^ 64 - minL.toNat + maxL.toNat + 1 =
            2 ^ 64 + (maxL.toNat - minL.toNat + 1) := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hle
        omega
      have hsp_eq : (BitVec.setWidth 64 maxL - BitVec.setWidth 64 minL + 1, ()).1.toNat =
          sortLvlSpan lvl tmp h.tmp_len.toNat := hsp_val
      exact sort_zero_wp Γ hp h tmp lvl wsort sh R mC Q X _ _ hmv htlen_le hwsort_len
        hlenC hsliceC (by rw [hsp_eq]; exact hspan_mv) hmC fun shZ mZ hZ hmZ =>
        sort_hist_wp Γ hp h tmp lvl wsort shZ R mZ Q X minL _ hpre (by omega) hmin_eq
          hspan_mv (hsp_eq ▸ hZ) hmZ fun shH mH hH hmH =>
          sort_pref_wp Γ hp h tmp lvl wsort shH R mH Q X _ _ hpre (by omega)
            hsp_eq (by rw [hsp_eq]; exact hspan_mv) (hsp_eq ▸ hH) hmH fun shP mP hP hmP =>
            sort_scat_wp Γ hp h tmp lvl wsort shP R mP Q X minL hpre hgt32 hmin_eq hspan_mv
              (hsp_eq ▸ hP) hmP hQ
    · exact hJ mC rfl
    · exact hJ mC rfl

/-! ## 4. Top-Level WP Theorem (`kissat_sort_deduced_clause_wp`) -/

public theorem kissat_sort_deduced_clause_wp (Γ : Env) :
    ∀ xs m Q X, kissatSortDeducedClauseSpec xs m Q X →
      Func.wp Γ kissat_sort_deduced_clause_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, tmp, lvl, wsort, R, hpre, hm, hQ⟩
  have hpre0 := hpre
  obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre0
  unfold Func.wp kissat_sort_deduced_clause_body
  c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (by decide) (FullHdr.slice_tmp_len h) (by fperm hm) ?_; c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (by decide) (FullHdr.slice_max_vars h) (by fperm hm) ?_; c0_hfast_nogrp_nobound
  · exact hQ tmp wsort m ⟨rfl, rfl, List.Perm.refl _, fun _ => rfl,
      fun _ _ => rfl, fun j hj1 hj2 => ⟨j, hj1, hj2, rfl⟩, fun i hi1 hi2 => ⟨i, hi1, hi2, rfl⟩,
      fun i j hi1 hij hj => by
        have h2b : (2 : BitVec 64).toNat = 2 := rfl
        have hij_eq : i = j := by omega
        subst hij_eq; exact Nat.le_refl _⟩ hm
  · exact absurd htlen_le (by omega)
  · have hgt2 : ¬ h.tmp_len.toNat ≤ 2 := by assumption
    refine wp_ld_hdr64 (by decide) (FullHdr.slice_tmp_lits h) (by fperm hm) ?_
    c0_hfast_nogrp_nobound
    refine wp_ld_hdr64 (by decide) (FullHdr.slice_level h) (by fperm hm) ?_
    c0_hfast_nogrp_nobound
    · have hle32 : h.tmp_len.toNat ≤ 32 := by assumption
      refine wp_ld_hdr64 (by decide) (FullHdr.slice_wsort h) (by fperm hm) ?_
      c0_hfast_nogrp_nobound
      exact sort_ins_pack_wp Γ hp h tmp lvl wsort R m Q X _ hpre hgt2 hle32 hm
        fun shK mK hlen hsl hpk hmK =>
          sort_ins_after_pack_wp Γ hp h tmp lvl wsort shK R mK Q X hpre hgt2 hle32 hlen hsl hpk
            hmK hQ
    · have hgt32 : ¬ h.tmp_len.toNat ≤ 32 := by assumption
      refine wp_ld_hdr64 (by decide) (FullHdr.slice_wsort h) (by fperm hm) ?_
      c0_hfast_nogrp_nobound
      have h1_tmp : 1 < tmp.length := by omega
      have h1_ws : 1 < wsort.length := by omega
      have hx1_div : (tmp[1]'h1_tmp).toNat / 2 < lvl.length := by
        have := hlits_lt 1 (Nat.le_refl 1) (by omega)
        rw [List.getElem?_eq_getElem h1_tmp, Option.getD_some] at this; omega
      refine wp_ld32 (i := 1#64) (by fperm hm) rfl h1_tmp ?_; c0_hfast_nogrp_nobound
      refine wp_st32 (i := 1#64) (by fperm hm) rfl h1_ws fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
      refine wp_ld32 (by fperm hm1) (bv32_zext64_shr1_toNat _) hx1_div ?_; c0_hfast_nogrp_nobound
      exact sort_copy_loop_wp Γ hp h tmp lvl wsort R m1 Q X _ _ hpre hgt32
        (sort_lvl_getElem h1_tmp hx1_div) (by fperm [hdrR] hm1)
        fun minL maxL _ sh mC hlenC hsliceC hmin_eq hmax_eq hmC =>
          sort_tail_wp Γ hp h tmp lvl wsort sh R mC Q X minL maxL hpre hgt32 hlenC hsliceC
            hmin_eq hmax_eq hmC hQ

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
