/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize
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

/-! ## 1. `O(1)` Direct `wp` Array/Header Combinators, Nat Micro-Kit & Sub-Expressions -/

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

private theorem sub_dec {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem nat_eq_of_le_not_lt {a b : Nat} (hle : a ≤ b) (hnot : ¬ a < b) : a = b :=
  Nat.le_antisymm hle (Nat.le_of_not_lt hnot)
private theorem lt_of_lt_succ_ne {a b : Nat} (hlt : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne
private theorem bv64_add1_of_lt {a b : BitVec 64} (h : a.toNat < b.toNat) :
    (a + 1#64).toNat = a.toNat + 1 :=
  Lib.BvIndex.bv64_add1_toNat (Nat.lt_of_le_of_lt h b.isLt)
private theorem bv64_add_of_mv {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < a.toNat) :
    (a + b).toNat = a.toNat + b.toNat :=
  Lib.BvIndex.bv64_add_toNat (Nat.lt_trans (Nat.add_lt_add ha (Nat.lt_trans hb ha)) (by decide))
private theorem div2_lt_of_lt_mul2 {x mv l : Nat} (hx : x < 2 * mv) (hl : mv ≤ l) : x / 2 < l :=
  Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hx) hl
private theorem mv_add_lt_wsort {mv b w : Nat} (hb : b < mv) (hw : 2 * mv ≤ w) : mv + b < w :=
  Nat.lt_of_lt_of_le (Nat.two_mul mv ▸ Nat.add_lt_add_left hb mv) hw
private theorem le_2mul_of_le {a b : Nat} (h : a ≤ b) : a ≤ 2 * b :=
  Nat.le_trans h (Nat.le_mul_of_pos_left b (by decide))

private theorem wp_ld_hdr64 {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {h : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat} {val : BitVec 64}
    {k : Val i64 → Expr Val Cont []}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At p) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.load i64 (.var (p + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hsp := bytes_slice p h.toBytes off 8 (hblen.symm ▸ hoff) (hblen.symm ▸ by decide)
  rw [hslice] at hsp; have hm1 : (bytes p h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_of (loadVal_cell64 hm1) hk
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
  rw [List.getElem?_eq_getElem hlo_q, loList_getElem, Option.getD_some]; exact hp

private def Pack64Inv (tmp lvl : List (BitVec 32)) (tlen k : Nat)
    (sh : List (BitVec 64)) : Prop :=
  sh.length = tlen ∧ 1 ≤ k ∧ k ≤ tlen ∧ m7Slice (loList sh) 1 k = m7Slice tmp 1 k ∧
  ∀ q, 1 ≤ q → q < k → PackedEntry lvl (sh[q]?.getD 0#64)
private def Ins64OuterInv (tmp lvl : List (BitVec 32)) (shI : List (BitVec 64))
    (tlen i : Nat) : Prop :=
  shI.length = tlen ∧ 2 ≤ i ∧ i ≤ tlen ∧
  (m7Slice (loList shI) 1 tlen).Perm (m7Slice tmp 1 tlen) ∧
  (∀ q, 1 ≤ q → q < tlen → PackedEntry lvl (shI[q]?.getD 0#64)) ∧
  ∀ a b, 1 ≤ a → a ≤ b → b < i →
    sortLvlAt lvl (loList shI) a ≤ sortLvlAt lvl (loList shI) b
private def Ins64InnerInv (tmp lvl : List (BitVec 32)) (shJ : List (BitVec 64))
    (x64 : BitVec 64) (tlen i j : Nat) : Prop :=
  shJ.length = tlen ∧ 1 ≤ j ∧ j ≤ i ∧
  (m7Slice ((loList shJ).set j (x64.setWidth 32)) 1 tlen).Perm (m7Slice tmp 1 tlen) ∧
  (∀ q, 1 ≤ q → q < tlen → q ≠ j → PackedEntry lvl (shJ[q]?.getD 0#64)) ∧
  (∀ a b, 1 ≤ a → a ≤ b → b ≤ i → a ≠ j → b ≠ j →
    sortLvlAt lvl (loList shJ) a ≤ sortLvlAt lvl (loList shJ) b) ∧
  ∀ k, j < k → k ≤ i →
    (lvl[(x64.setWidth 32).toNat / 2]?.getD 0#32).toNat ≤ sortLvlAt lvl (loList shJ) k
private def Ins64FinInv (tmp lvl : List (BitVec 32)) (shF : List (BitVec 64))
    (x64 : BitVec 64) (tlen i j : Nat) : Prop :=
  Ins64InnerInv tmp lvl shF x64 tlen i j ∧
  (1 < j →
    sortLvlAt lvl (loList shF) (j - 1) ≤ (lvl[(x64.setWidth 32).toNat / 2]?.getD 0#32).toNat)
private def Unpack64Inv (tmp : List (BitVec 32)) (shS : List (BitVec 64))
    (tlen k : Nat) (tmpU : List (BitVec 32)) : Prop :=
  tmpU.length = tmp.length ∧ 1 ≤ k ∧ k ≤ tlen ∧ tmpU[0]? = tmp[0]? ∧
  (∀ q, k ≤ q → tmpU[q]? = tmp[q]?) ∧ ∀ q, 1 ≤ q → q < k → tmpU[q]? = (loList shS)[q]?

private theorem sort_ins_unpack_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort : List (BitVec 32)) (shS : List (BitVec 64))
    (R : Mem 64 → Prop) (mI : Mem 64) (Q : Post []) (X : XPost)
    (hpre : SortDeducedPre h tmp lvl wsort)
    (hgt2 : ¬ h.tmp_len.toNat ≤ 2) (_hle32 : h.tmp_len.toNat ≤ 32)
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
  have hgt2' : 2 < h.tmp_len.toNat := Nat.lt_of_not_ge hgt2
  have hw_ge : 2 * h.tmp_len.toNat ≤ wsort.length :=
    Nat.le_trans (Nat.mul_le_mul_left 2 hpre.tlen_le) hpre.wsort_len
  let R0 : Mem 64 → Prop := array (t := i32) h.level lvl ⋆ Eq (h.At hp) ⋆
    array (t := i32) (h.wsort + BitVec.ofNat 64 (4 * (2 * h.tmp_len.toNat)))
      (wsort.drop (2 * h.tmp_len.toNat)) ⋆ R
  unfold sortInsUnpackSub
  refine wp_while_state1 (fun k : BitVec 64 => k) (fun k => h.tmp_len.toNat - k.toNat)
    (fun k mU => ∃ tmpU, Unpack64Inv tmp shS h.tmp_len.toNat k.toNat tmpU ∧
      (array (t := i32) h.tmp_lits tmpU ⋆ array (t := i64) h.wsort shS ⋆ R0) mU)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact hJ 1#64 mI ⟨tmp, ⟨rfl, by decide, Nat.le_of_succ_le (Nat.le_of_lt hgt2'), rfl,
        fun _ _ => rfl, fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1)⟩, fperm% [R0] hmI⟩)
    (fun _ k mU ⟨tmpU, ⟨hU_len, hU_k1, hU_kle, hU_head, hU_rest, hU_cop⟩, hmU⟩ hRec => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hlt : k.toNat < h.tmp_len.toNat := hc
    have hk_sh : k.toNat < shS.length := hsh_len.symm ▸ hlt
    have hk_tmp : k.toNat < tmpU.length := hU_len.symm ▸ Nat.lt_of_lt_of_le hlt htmp_ge
    refine wp_ld64 (fperm% hmU) rfl hk_sh ?_; c0_hfast_nogrp_nobound
    refine wp_st32 (fperm% hmU) rfl hk_tmp fun mU' hmU' => ?_; c0_hfast_nogrp_nobound
    have hk1 := bv64_add1_of_lt hlt
    refine hRec (k + 1#64) mU' (hk1 ▸ sub_dec hlt)
      ⟨tmpU.set k.toNat ((shS[k.toNat]'hk_sh).setWidth 32),
        ⟨(List.length_set ..).trans hU_len, hk1 ▸ Nat.le_succ_of_le hU_k1, hk1 ▸ hlt,
          by rw [List.getElem?_set_ne (Nat.ne_of_gt hU_k1)]; exact hU_head,
          fun q hq => by
            rw [hk1] at hq
            rw [List.getElem?_set_ne (Nat.ne_of_lt hq)]; exact hU_rest q (Nat.le_of_succ_le hq),
          fun q hq1 hq2 => by
            rw [hk1] at hq2
            by_cases hqk : q = k.toNat
            · subst hqk
              rw [List.getElem?_set_self hk_tmp,
                List.getElem?_eq_getElem (by simp [hsh_len, hlt]), loList_getElem]
            · rw [List.getElem?_set_ne (Ne.symm hqk)]
              exact hU_cop q hq1 (lt_of_lt_succ_ne hq2 hqk)⟩, fperm% hmU'⟩
  · have hk_eq := nat_eq_of_le_not_lt hU_kle hc
    have hslice_eq : m7Slice tmpU 1 h.tmp_len.toNat = m7Slice (loList shS) 1 h.tmp_len.toNat :=
      m7Slice_congr_rng (hU_len.symm ▸ htmp_ge) (by simp [hsh_len])
        (fun q hq1 hq2 => hU_cop q hq1 (hk_eq ▸ hq2))
    have hlvl_eq : ∀ q, 1 ≤ q → q < h.tmp_len.toNat →
        sortLvlAt lvl tmpU q = sortLvlAt lvl (loList shS) q := fun q hq1 hq2 => by
      dsimp only [sortLvlAt]; rw [hU_cop q hq1 (hk_eq ▸ hq2)]
    let wsort' := unpackU64ToU32 shS ++ wsort.drop (2 * h.tmp_len.toNat)
    have hw_len' : wsort'.length = wsort.length := by
      dsimp only [wsort']
      rw [List.length_append, unpackU64ToU32_length, hsh_len, List.length_drop,
        Nat.add_sub_of_le hw_ge]
    refine hQ tmpU wsort' mU
      (sortDeducedPost_of_slice hpre (Nat.lt_trans (by decide : 0 < 2) hgt2') hU_len hw_len' hU_head
        (fun q hq => hU_rest q (hk_eq ▸ hq)) (hslice_eq ▸ hperm)
        (fun a b ha hab hb => by
          rw [hlvl_eq a ha (Nat.lt_of_le_of_lt hab hb), hlvl_eq b (Nat.le_trans ha hab) hb]
          exact hsort a b ha hab hb)) ?_
    have hm_rep : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmpU ⋆
        array (t := i32) h.level lvl ⋆
        (array (t := i64) h.wsort shS ⋆
          array (t := i32) (h.wsort + BitVec.ofNat 64 (4 * (2 * h.tmp_len.toNat)))
            (wsort.drop (2 * h.tmp_len.toNat))) ⋆ R) mU := fperm% [R0] hmU
    rw [array32_unpack64_prefix_replace h.wsort wsort shS h.tmp_len.toNat hsh_len] at hm_rep
    exact hm_rep

private theorem sort_ins_inner_wp {Γ : Env} {Q : Post []} {X : XPost} {J_out : Cont [i64]}
    {h : FullHdr} {tmp lvl : List (BitVec 32)} {shI : List (BitVec 64)}
    {R1 : Mem 64 → Prop} {mI : Mem 64} {i x64 : BitVec 64}
    (_hle32 : h.tmp_len.toNat ≤ 32) (hlt : i.toNat < h.tmp_len.toNat)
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
  obtain ⟨hi_len, hi2, _, hi_perm, hi_pack, hi_sort⟩ := hI
  unfold sortInsInnerSub
  refine wp_while_state1 (fun j : BitVec 64 => j) (fun j => j.toNat)
    (fun j mJ => ∃ shJ, Ins64InnerInv tmp lvl shJ x64 h.tmp_len.toNat i.toNat j.toNat ∧
      (array (t := i64) h.wsort shJ ⋆ R1) mJ)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact hJ i mI ⟨shI, ⟨hi_len, Nat.le_of_succ_le hi2, Nat.le_refl _,
        by rw [hx_self]; exact hi_perm,
        fun q hq1 hq2 _ => hi_pack q hq1 hq2,
        fun a b ha hab hb _ hbj => hi_sort a b ha hab (Nat.lt_of_le_of_ne hb hbj),
        fun _ hk1 hk2 => absurd hk1 (Nat.not_lt_of_ge hk2)⟩, hmI⟩)
    (fun _ j mJ ⟨shJ, hJ, hmJ⟩ hRec => ?_)
  rw [Blocks.get_here]
  have ⟨hj_len, hj1, hj_le, hj_perm, hj_pack, hj_hole, hj_hi⟩ := hJ
  refine wp_join0 (fun mJ' => ∃ shF, Ins64FinInv tmp lvl shF x64 h.tmp_len.toNat i.toNat j.toNat ∧
      (array (t := i64) h.wsort shF ⋆ R1) mJ') ?_ ?_
  · rintro _ mJ' ⟨shF, ⟨hfJ, hf_prev⟩, hmF⟩; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    have ⟨hf_len, hf_j1, hf_jle, hf_perm, hf_pack, hf_hole, hf_hi⟩ := hfJ
    have hj_sh : j.toNat < shF.length := hf_len.symm ▸ Nat.lt_of_le_of_lt hf_jle hlt
    have hi1 := bv64_add1_of_lt hlt
    refine wp_st64 hmF rfl hj_sh fun mF' hmF' => ?_; c0_hfast_nogrp_nobound
    exact hOut (i + 1#64, ()) mF' (hi1 ▸ sub_dec hlt)
      ⟨shF.set j.toNat x64,
        ⟨(List.length_set ..).trans hf_len, hi1 ▸ Nat.le_succ_of_le hi2, hi1 ▸ hlt,
          loList_set .. ▸ hf_perm,
          fun q hq1 hq2 => by
            by_cases hqj : q = j.toNat
            · subst hqj; rw [List.getElem?_set_self hj_sh, Option.getD_some]; exact hx_pack
            · rw [List.getElem?_set_ne (Ne.symm hqj)]; exact hf_pack q hq1 hq2 hqj,
          fun a b ha hab hb => by
            rw [loList_set]; rw [hi1] at hb
            exact m7_ins_place_sorted hf_j1 hf_jle (by rw [loList_length, hf_len]; exact hlt)
              hf_hole hf_prev hf_hi a b ha hab (Nat.le_of_lt_succ hb)⟩, hmF'⟩
  · intro _ hJs_1; c0_hfast_nogrp_nobound
    · have hjgt : 1 < j.toNat := hc
      have hj1_nat : (j - 1#64).toNat = j.toNat - 1 := Lib.BvIndex.bv64_sub1_toNat hj1
      have hj_lt_tl : j.toNat < h.tmp_len.toNat := Nat.lt_of_le_of_lt hj_le hlt
      have hj_shJ : j.toNat < shJ.length := hj_len.symm ▸ hj_lt_tl
      have hj1_lt_j : j.toNat - 1 < j.toNat := Nat.sub_lt hj1 (by decide)
      have hj1_lt_tl : j.toNat - 1 < h.tmp_len.toNat := Nat.lt_trans hj1_lt_j hj_lt_tl
      have hj1_shJ : j.toNat - 1 < shJ.length := hj_len.symm ▸ hj1_lt_tl
      have hj1_ge1 : 1 ≤ j.toNat - 1 := Nat.le_sub_of_add_le hjgt
      have hp_j1 : PackedEntry lvl (shJ[j.toNat - 1]?.getD 0#64) :=
        hj_pack (j.toNat - 1) hj1_ge1 hj1_lt_tl (Nat.ne_of_lt hj1_lt_j)
      refine wp_ld64 hmJ hj1_nat hj1_shJ ?_; c0_hfast_nogrp_nobound
      · have hlt_prev : (lvl[(x64.setWidth 32).toNat / 2]?.getD 0#32).toNat <
            sortLvlAt lvl (loList shJ) (j.toNat - 1) := by
          have hcmp : (x64 >>> 32).toNat < ((shJ[j.toNat - 1]'hj1_shJ) >>> 32).toNat := by
            assumption
          rwa [hx_pack, packedEntry_sortLvlAt hj1_shJ hp_j1] at hcmp
        refine wp_ld64 hmJ hj1_nat hj1_shJ ?_
        refine wp_st64 hmJ rfl hj_shJ fun mJ' hmJ' => ?_; c0_hfast_nogrp_nobound
        have hstep := m7_ins_shift_inv (xs := loList shJ) hjgt hj_le
          (by rw [loList_length, hj_len]; exact hlt) hj_hole hj_hi hlt_prev
        dsimp only at hstep
        have hlo_get : (loList shJ)[j.toNat - 1]?.getD 0#32 =
            (shJ[j.toNat - 1]'hj1_shJ).setWidth 32 := by
          rw [List.getElem?_eq_getElem (by rw [loList_length]; exact hj1_shJ),
            Option.getD_some, loList_getElem]
        rw [hlo_get] at hstep
        refine hRec (j - 1#64) mJ' (hj1_nat ▸ hj1_lt_j)
          ⟨shJ.set j.toNat (shJ[j.toNat - 1]'hj1_shJ), ?_, hmJ'⟩
        rw [hj1_nat]
        refine ⟨(List.length_set ..).trans hj_len, hj1_ge1,
          Nat.le_trans (Nat.sub_le _ _) hj_le, ?_, ?_,
          loList_set .. ▸ hstep.1, loList_set .. ▸ hstep.2⟩
        · rw [loList_set, ← loList_getElem shJ hj1_shJ]
          exact (m7_shift_slice_perm (x64.setWidth 32) hj1_ge1 hj1_lt_j hj_lt_tl
            (by rw [loList_length, hj_len]; exact Nat.le_refl _)).trans hj_perm
        · intro q hq1 hq2 _
          by_cases hqj : q = j.toNat
          · subst hqj; rw [List.getElem?_set_self hj_shJ, Option.getD_some]
            rwa [List.getElem?_eq_getElem hj1_shJ, Option.getD_some] at hp_j1
          · rw [List.getElem?_set_ne (Ne.symm hqj)]; exact hj_pack q hq1 hq2 hqj
      · have hnc : ¬ ((x64 >>> 32).toNat < ((shJ[j.toNat - 1]'hj1_shJ) >>> 32).toNat) := by
          assumption
        rw [hx_pack, packedEntry_sortLvlAt hj1_shJ hp_j1] at hnc
        exact hJs_1 mJ ⟨shJ, ⟨hJ, fun _ => Nat.le_of_not_lt hnc⟩, hmJ⟩
    · exact hJs_1 mJ ⟨shJ, ⟨hJ, fun hgt => absurd hgt hc⟩, hmJ⟩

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
      exact hJ 2#64 mK ⟨sh1, ⟨hsh1_len, by decide, Nat.le_of_lt (Nat.lt_of_not_ge hgt2),
        List.Perm.of_eq hsh1_slice, hsh1_pack, fun a b ha hab hb => by
          have hb1 : b ≤ 1 := Nat.le_of_lt_succ hb
          exact (Nat.le_antisymm hab (Nat.le_trans hb1 ha)) ▸ Nat.le_refl _⟩, fperm% [R0] hmK⟩)
    (fun J_out i mI ⟨shI, hI, hmI⟩ hOut => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hlt : i.toNat < h.tmp_len.toNat := hc
    have ⟨hi_len, hi2, _, _, hi_pack, _⟩ := hI
    have hi_sh : i.toNat < shI.length := hi_len.symm ▸ hlt
    refine wp_ld64 hmI rfl hi_sh ?_; c0_hfast_nogrp_nobound
    have hx_pack : PackedEntry lvl (shI[i.toNat]'hi_sh) := by
      have hp' := hi_pack i.toNat (Nat.le_of_succ_le hi2) hlt
      rwa [List.getElem?_eq_getElem hi_sh, Option.getD_some] at hp'
    have hx_self : (loList shI).set i.toNat ((shI[i.toNat]'hi_sh).setWidth 32) = loList shI := by
      rw [← loList_getElem shI hi_sh, List.set_getElem_self]
    exact sort_ins_inner_wp (J_out := J_out) hle32 hlt hI hx_pack hx_self hmI
      (fun ys m' hdec hinv => hOut ys.1 m' hdec hinv)
  · have ⟨hi_len, _, hi_le, hi_perm, _, hi_sort⟩ := hI
    have hi_eq := nat_eq_of_le_not_lt hi_le hc
    exact sort_ins_unpack_wp Γ hp h tmp lvl wsort shI R mI Q X hpre hgt2 hle32 hi_len
      hi_perm (hi_eq ▸ hi_sort) (fperm% [R0] hmI) hQ

private theorem sort_ins_pack_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post []) (X : XPost) (kAfter : Expr Val Cont [])
    (hpre : SortDeducedPre h tmp lvl wsort)
    (hgt2 : ¬ h.tmp_len.toNat ≤ 2) (_hle32 : h.tmp_len.toNat ≤ 32)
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
  obtain ⟨_, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre
  have hgt2' : 2 < h.tmp_len.toNat := Nat.lt_of_not_ge hgt2
  have htmp_ge : h.tmp_len.toNat ≤ tmp.length := Nat.le_trans htlen_le htmp_len
  have hw_ge : 2 * h.tmp_len.toNat ≤ wsort.length :=
    Nat.le_trans (Nat.mul_le_mul_left 2 htlen_le) hwsort_len
  let sh0 := packU32ToU64 (wsort.take (2 * h.tmp_len.toNat))
  have hsh0_len : sh0.length = h.tmp_len.toNat := by
    dsimp only [sh0]
    rw [packU32ToU64_length, List.length_take_of_le hw_ge, Nat.mul_div_cancel_left _ (by decide)]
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
      exact hJ 1#64 m ⟨sh0, ⟨hsh0_len, by decide, Nat.le_of_succ_le (Nat.le_of_lt hgt2'),
        by show m7Slice (loList sh0) 1 1 = m7Slice tmp 1 1
           rw [m7Slice_nil _ (Nat.le_refl 1), m7Slice_nil _ (Nat.le_refl 1)],
        fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1)⟩, hm0⟩)
    (fun _ k mK ⟨shK, ⟨hK_len, hK_k1, hK_kle, hK_slice, hK_pack⟩, hmK⟩ hRec => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hlt : k.toNat < h.tmp_len.toNat := hc
    have hk_tmp : k.toNat < tmp.length := Nat.lt_of_lt_of_le hlt htmp_ge
    have hk_sh : k.toNat < shK.length := hK_len.symm ▸ hlt
    have hx_div : (tmp[k.toNat]'hk_tmp).toNat / 2 < lvl.length := by
      have h1 := hlits_lt k.toNat hK_k1 hlt
      rw [List.getElem?_eq_getElem hk_tmp, Option.getD_some] at h1
      exact div2_lt_of_lt_mul2 h1 hlvl_len
    refine wp_ld32 (fperm% hmK) rfl hk_tmp ?_; c0_hfast_nogrp_nobound
    refine wp_ld32 (fperm% hmK) (bv32_zext64_shr1_toNat _) hx_div ?_; c0_hfast_nogrp_nobound
    refine wp_st64 (fperm% hmK) rfl hk_sh fun mK' hmK' => ?_; c0_hfast_nogrp_nobound
    have hk1 := bv64_add1_of_lt hlt
    let x := tmp[k.toNat]'hk_tmp; let lx := lvl[x.toNat / 2]'hx_div
    have hpack_lo : (u32PairToU64 x lx).setWidth 32 = x := u64ToU32Lo_u32PairToU64 x lx
    have hp_new : PackedEntry lvl (u32PairToU64 x lx) := by
      dsimp only [PackedEntry]
      rw [u32PairToU64_hi_toNat, hpack_lo, List.getElem?_eq_getElem hx_div, Option.getD_some]
    refine hRec (k + 1#64) mK' (hk1 ▸ sub_dec hlt)
      ⟨shK.set k.toNat (u32PairToU64 x lx),
        ⟨(List.length_set ..).trans hK_len, hk1 ▸ Nat.le_succ_of_le hK_k1, hk1 ▸ hlt,
          by rw [hk1, loList_set, hpack_lo,
               m7Slice_set_end _ _ hK_k1 (by rw [loList_length]; exact hk_sh),
               m7Slice_append_succ tmp hK_k1 hk_tmp, hK_slice],
          fun q hq1 hq2 => by
            rw [hk1] at hq2
            by_cases hqk : q = k.toNat
            · subst hqk; rw [List.getElem?_set_self hk_sh, Option.getD_some]; exact hp_new
            · rw [List.getElem?_set_ne (Ne.symm hqk)]
              exact hK_pack q hq1 (lt_of_lt_succ_ne hq2 hqk)⟩, fperm% hmK'⟩
  · have hk_eq := nat_eq_of_le_not_lt hK_kle hc
    exact hkAfter shK mK hK_len (hk_eq ▸ hK_slice)
      (fun q hq1 hq2 => hK_pack q hq1 (hk_eq ▸ hq2)) (fperm% [R0] hmK)

/-! ## 3. Copy & Min/Max Scan + Counting-Sort / Merge-Sort Tail (`tlen > 32`) -/

private theorem minLvlRange_step {lvl tmp : List (BitVec 32)} {k : Nat} (hk : 2 ≤ k) :
    minLvlRange lvl tmp (k + 1) = min (minLvlRange lvl tmp k) (sortLvlAt lvl tmp k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl
private theorem maxLvlRange_step {lvl tmp : List (BitVec 32)} {k : Nat} (hk : 2 ≤ k) :
    maxLvlRange lvl tmp (k + 1) = max (maxLvlRange lvl tmp k) (sortLvlAt lvl tmp k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

private def CopyInv (tmp lvl wsort sh : List (BitVec 32))
    (tlen k : Nat) (minL maxL : BitVec 32) : Prop :=
  sh.length = wsort.length ∧ 2 ≤ k ∧ k ≤ tlen ∧ m7Slice sh 1 k = m7Slice tmp 1 k ∧
  minL.toNat = minLvlRange lvl tmp k ∧ maxL.toNat = maxLvlRange lvl tmp k

private theorem copyInv_step {tmp lvl wsort sh : List (BitVec 32)} {tlen : Nat} {k : BitVec 64}
    {minL maxL minL' maxL' : BitVec 32}
    (hC : CopyInv tmp lvl wsort sh tlen k.toNat minL maxL)
    (hlt : k.toNat < tlen) (ht64 : tlen < 2 ^ 64) (ht : tlen ≤ tmp.length) (hw : tlen ≤ sh.length)
    (hmin' : minL'.toNat = min minL.toNat (sortLvlAt lvl tmp k.toNat))
    (hmax' : maxL'.toNat = max maxL.toNat (sortLvlAt lvl tmp k.toNat)) :
    CopyInv tmp lvl wsort (sh.set k.toNat (tmp[k.toNat]'(Nat.lt_of_lt_of_le hlt ht))) tlen
      (k + 1).toNat minL' maxL' := by
  obtain ⟨hlen, hk2, _, hslice, hmin, hmax⟩ := hC
  have hk1 : (k + 1).toNat = k.toNat + 1 :=
    Lib.BvIndex.bv64_add1_toNat (Nat.lt_of_le_of_lt hlt ht64)
  have hk_ge1 : 1 ≤ k.toNat := Nat.le_of_succ_le hk2
  refine ⟨(List.length_set ..).trans hlen, hk1 ▸ Nat.le_succ_of_le hk2, hk1 ▸ hlt, ?_, ?_, ?_⟩
  · rw [hk1, m7Slice_set_end _ _ hk_ge1 (Nat.lt_of_lt_of_le hlt hw),
      m7Slice_append_succ _ hk_ge1 (Nat.lt_of_lt_of_le hlt ht), hslice]
  · rw [hk1, minLvlRange_step hk2, hmin', hmin]
  · rw [hk1, maxLvlRange_step hk2, hmax', hmax]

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

private noncomputable abbrev SortArrs4 (h : FullHdr) (hp : Val i64)
    (tmp lvl sh : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
    array (t := i32) h.wsort sh ⋆ hdrR h hp R

private theorem sort_copy_loop_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort : List (BitVec 32)) (R : Mem 64 → Prop) (m0 : Mem 64)
    (Q : Post []) (X : XPost) (l1 : BitVec 32)
    (kTail : Tup Val [i32, i32, i64] → Expr Val Cont [])
    (hpre : SortDeducedPre h tmp lvl wsort) (hgt32 : ¬ h.tmp_len.toNat ≤ 32)
    (hl1_nat : l1.toNat = sortLvlAt lvl tmp 1)
    (hm0 : SortArrs4 h hp tmp lvl (wsort.set 1 (tmp[1]'(Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le
        (by decide : 1 < 33) (Nat.lt_of_not_ge hgt32)) (Nat.le_trans hpre.tlen_le hpre.tmp_len))))
        R m0)
    (hkTail : ∀ minL maxL k sh mC, sh.length = wsort.length →
      m7Slice sh 1 h.tmp_len.toNat = m7Slice tmp 1 h.tmp_len.toNat →
      minL.toNat = minLvlRange lvl tmp h.tmp_len.toNat →
      maxL.toNat = maxLvlRange lvl tmp h.tmp_len.toNat →
      SortArrs4 h hp tmp lvl sh R mC → wp Γ Q X (kTail (minL, maxL, k, ())) mC) :
    wp Γ Q X (sortCopySub h.tmp_len h.tmp_lits h.level h.wsort l1 kTail) m0 := by
  obtain ⟨_, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre
  have hgt32' : 32 < h.tmp_len.toNat := Nat.lt_of_not_ge hgt32
  have hge2 : 2 ≤ h.tmp_len.toNat := Nat.le_trans (by decide) (Nat.le_of_lt hgt32')
  have htmp_ge : h.tmp_len.toNat ≤ tmp.length := Nat.le_trans htlen_le htmp_len
  have hws_ge : h.tmp_len.toNat ≤ wsort.length := Nat.le_trans (le_2mul_of_le htlen_le) hwsort_len
  have h1_tmp : 1 < tmp.length := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) hge2) htmp_ge
  have h1_ws : 1 < wsort.length := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) hge2) hws_ge
  unfold sortCopySub
  refine wp_while_state (ts := [i32, i32, i64])
    (fun p : BitVec 32 × BitVec 32 × BitVec 64 × PUnit => p)
    (fun p => h.tmp_len.toNat - p.2.2.1.toNat)
    (fun ⟨minL, maxL, k, ⟨⟩⟩ mC =>
      ∃ sh, CopyInv tmp lvl wsort sh h.tmp_len.toNat k.toNat minL maxL ∧
        SortArrs4 h hp tmp lvl sh R mC)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      refine hJ (l1, l1, 2#64, ()) m0 ⟨wsort.set 1 (tmp[1]'h1_tmp),
        ⟨List.length_set .., by decide, hge2, ?_, hl1_nat, hl1_nat⟩, hm0⟩
      rw [show (2#64 : BitVec 64).toNat = 1 + 1 from rfl,
        m7Slice_set_end _ _ (by decide) h1_ws, m7Slice_nil _ (by decide),
        m7Slice_append_succ _ (by decide) h1_tmp, m7Slice_nil _ (by decide)])
    (fun _ ⟨minL, maxL, k, ⟨⟩⟩ mC ⟨sh, hC, hmC⟩ hRec => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hlt : k.toNat < h.tmp_len.toNat := hc
    have ⟨hlenC, hk2, _, _, _, _⟩ := hC
    have hk_tmp : k.toNat < tmp.length := Nat.lt_of_lt_of_le hlt htmp_ge
    have hk_sh : k.toNat < sh.length := hlenC.symm ▸ Nat.lt_of_lt_of_le hlt hws_ge
    have hx_div : (tmp[k.toNat]'hk_tmp).toNat / 2 < lvl.length := by
      have h1 := hlits_lt k.toNat (Nat.le_of_succ_le hk2) hlt
      rw [List.getElem?_eq_getElem hk_tmp, Option.getD_some] at h1
      exact div2_lt_of_lt_mul2 h1 hlvl_len
    refine wp_ld32 (fperm% hmC) rfl hk_tmp ?_; c0_hfast_nogrp_nobound
    refine wp_st32 (fperm% hmC) rfl hk_sh fun mC' hmC' => ?_; c0_hfast_nogrp_nobound
    refine wp_ld32 (fperm% hmC') (bv32_zext64_shr1_toNat _) hx_div ?_; c0_hfast_nogrp_nobound
    have hlx_eq : (lvl[(tmp[k.toNat]'hk_tmp).toNat / 2]'hx_div).toNat =
        sortLvlAt lvl tmp k.toNat := sort_lvl_getElem hk_tmp hx_div
    refine wp_join_group (ts := [i32])
      (fun ⟨minL', ⟨⟩⟩ m1 => mC' = m1 ∧ minL'.toNat = min minL.toNat (sortLvlAt lvl tmp k.toNat))
      (fun _ ⟨minL', ⟨⟩⟩ m1 ⟨hm1, hmin'⟩ => ?_)
      (fun _ hJ => by
        c0_hfast_nogrp_nobound
        · exact hJ (lvl[(tmp[k.toNat]'hk_tmp).toNat / 2]'hx_div, ()) mC'
            ⟨rfl, by rw [← hlx_eq, Nat.min_eq_right (Nat.le_of_lt hc)]⟩
        · exact hJ (minL, ()) mC' ⟨rfl, by rw [← hlx_eq, Nat.min_eq_left (Nat.le_of_not_lt hc)]⟩)
    subst hm1; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_join_group (ts := [i32])
      (fun ⟨maxL', ⟨⟩⟩ m2 => mC' = m2 ∧ maxL'.toNat = max maxL.toNat (sortLvlAt lvl tmp k.toNat))
      (fun _ ⟨maxL', ⟨⟩⟩ m2 ⟨hm2, hmax'⟩ => ?_)
      (fun _ hJ => by
        c0_hfast_nogrp_nobound
        · exact hJ (lvl[(tmp[k.toNat]'hk_tmp).toNat / 2]'hx_div, ()) mC'
            ⟨rfl, by rw [← hlx_eq, Nat.max_eq_right (Nat.le_of_lt hc)]⟩
        · exact hJ (maxL, ()) mC' ⟨rfl, by rw [← hlx_eq, Nat.max_eq_left (Nat.le_of_not_lt hc)]⟩)
    subst hm2; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    have hk1 := bv64_add1_of_lt hlt
    exact hRec (minL', maxL', k + 1#64, ()) mC' (hk1 ▸ sub_dec hlt)
      ⟨sh.set k.toNat (tmp[k.toNat]'hk_tmp),
        copyInv_step hC hlt h.tmp_len.isLt htmp_ge (hlenC.symm ▸ hws_ge) hmin' hmax', fperm% hmC'⟩
  · have ⟨hlenC, _, hk_le, hsliceC, hminC, hmaxC⟩ := hC
    have hk_eq := nat_eq_of_le_not_lt hk_le hc
    exact hkTail minL maxL k sh mC hlenC (hk_eq ▸ hsliceC) (hk_eq ▸ hminC) (hk_eq ▸ hmaxC) hmC

private theorem m7Slice_eq_getElem {tmp sh : List (BitVec 32)} {tlen k : Nat}
    (hsl : m7Slice sh 1 tlen = m7Slice tmp 1 tlen)
    (hk1 : 1 ≤ k) (hk2 : k < tlen) (hsh : tlen ≤ sh.length) (ht : tlen ≤ tmp.length) :
    sh[k]'(Nat.lt_of_lt_of_le hk2 hsh) = tmp[k]'(Nat.lt_of_lt_of_le hk2 ht) := by
  have hlen : (m7Slice sh 1 tlen).length = tlen - 1 := by
    rw [m7Slice_length, Nat.min_eq_left hsh]
  have hkm : k - 1 < (m7Slice sh 1 tlen).length := by rw [hlen]; exact Nat.sub_lt_sub_right hk1 hk2
  have h1 := m7Slice_getElem sh (lo := 1) (hi := tlen) hkm
  have h2 := m7Slice_getElem tmp (lo := 1) (hi := tlen) (hsl ▸ hkm)
  simp only [hsl] at h1
  have h3 := h1.symm.trans h2
  have hk_eq : 1 + (k - 1) = k := Nat.add_sub_of_le hk1
  simp only [hk_eq] at h3; exact h3

private def CountZeroInv (tmp wsort sh : List (BitVec 32)) (tlen mv span b : Nat) : Prop :=
  sh.length = wsort.length ∧ m7Slice sh 1 tlen = m7Slice tmp 1 tlen ∧ b ≤ span ∧
  ∀ q < b, sh[mv + q]? = some 0#32

private def CountHistInv (tmp lvl wsort sh : List (BitVec 32))
    (tlen mv minL span k : Nat) : Prop :=
  sh.length = wsort.length ∧ m7Slice sh 1 tlen = m7Slice tmp 1 tlen ∧ 1 ≤ k ∧ k ≤ tlen ∧
  ∀ b < span, (sh[mv + b]?.getD 0#32).toNat = m7BktCnt lvl minL (m7Slice tmp 1 k) b

private theorem countHistInv_step {tmp lvl wsort sh : List (BitVec 32)}
    {tlen mv minL span k b0 : Nat}
    (hH : CountHistInv tmp lvl wsort sh tlen mv minL span k)
    (hk : k < tlen) (htl : tlen ≤ mv) (htmv : mv ≤ tmp.length)
    (hsmv : span ≤ mv) (hw : 2 * mv ≤ wsort.length) (hmv32 : mv < 2 ^ 32)
    (hb0_eq : b0 = m7Bkt lvl minL (tmp[k]'(Nat.lt_of_lt_of_le hk (Nat.le_trans htl htmv))))
    (hb0_lt : b0 < span) :
    let v := sh[mv + b0]'(hH.1.symm ▸ mv_add_lt_wsort (Nat.lt_of_lt_of_le hb0_lt hsmv) hw)
    CountHistInv tmp lvl wsort (sh.set (mv + b0) (v + 1#32)) tlen mv minL span (k + 1) := by
  intro v
  obtain ⟨hH_len, hH_slice, hH_k1, _, hH_hist⟩ := hH
  have hk_tmp : k < tmp.length := Nat.lt_of_lt_of_le hk (Nat.le_trans htl htmv)
  have hsh_len : mv + b0 < sh.length :=
    hH_len.symm ▸ mv_add_lt_wsort (Nat.lt_of_lt_of_le hb0_lt hsmv) hw
  have hv_lt : v.toNat + 1 < 2 ^ 32 := by
    have hv_eq : v.toNat = m7BktCnt lvl minL (m7Slice tmp 1 k) b0 := by
      rw [← hH_hist b0 hb0_lt, List.getElem?_eq_getElem hsh_len, Option.getD_some]
    have hcnt := m7BktCnt_le lvl minL (m7Slice tmp 1 k) b0
    have hml : (m7Slice tmp 1 k).length = k - 1 := by
      rw [m7Slice_length, Nat.min_eq_left (Nat.le_of_lt hk_tmp)]
    rw [hv_eq]
    have h1 : m7BktCnt lvl minL (m7Slice tmp 1 k) b0 + 1 ≤ k := by
      rw [hml] at hcnt; exact Nat.add_le_of_le_sub hH_k1 hcnt
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk htl)
      (Nat.le_of_lt hmv32))
  dsimp only [v] at hv_lt ⊢
  refine ⟨(List.length_set ..).trans hH_len,
    by rw [m7Slice_set_outside _ _ (Or.inr (Nat.le_trans htl (Nat.le_add_right mv b0))), hH_slice],
    Nat.le_succ_of_le hH_k1, hk, fun b hb => ?_⟩
  rw [m7Slice_append_succ tmp hH_k1 hk_tmp, m7BktCnt_append_list]
  by_cases hbb : b = b0
  · subst hbb
    rw [List.getElem?_set_self hsh_len, Option.getD_some, ← hH_hist b hb,
      List.getElem?_eq_getElem hsh_len, Option.getD_some, Lib.BvIndex.bv32_add1_toNat hv_lt]
    simp only [m7BktCnt, List.countP_cons, List.countP_nil, ← hb0_eq, beq_self_eq_true, ↓reduceIte]
  · rw [List.getElem?_set_ne (fun he => hbb (Nat.add_left_cancel he).symm), hH_hist b hb]
    have h0 : m7BktCnt lvl minL [tmp[k]'hk_tmp] b = 0 := by
      simp only [m7BktCnt, List.countP_cons, List.countP_nil, ← hb0_eq,
        beq_eq_false_iff_ne.mpr (Ne.symm hbb), Bool.false_eq_true, ↓reduceIte]
    rw [h0, Nat.add_zero]

private def CountPrefInv (tmp lvl wsort sh : List (BitVec 32))
    (tlen mv minL span b pos : Nat) : Prop :=
  sh.length = wsort.length ∧ m7Slice sh 1 tlen = m7Slice tmp 1 tlen ∧ b ≤ span ∧
  pos = m7PrefixStart (m7BktCnt lvl minL (m7Slice tmp 1 tlen)) b ∧
  (∀ q < b, (sh[mv + q]?.getD 0#32).toNat =
    m7PrefixStart (m7BktCnt lvl minL (m7Slice tmp 1 tlen)) q) ∧
  ∀ q, b ≤ q → q < span → (sh[mv + q]?.getD 0#32).toNat =
    m7BktCnt lvl minL (m7Slice tmp 1 tlen) q

private theorem countPrefInv_step {tmp lvl wsort sh : List (BitVec 32)}
    {tlen mv span b pos : Nat}
    (hP : CountPrefInv tmp lvl wsort sh tlen mv (minLvlRange lvl tmp tlen) span b pos)
    (hb : b < span) (ht2 : 2 ≤ tlen) (htl : tlen ≤ mv) (htmv : mv ≤ tmp.length)
    (hsmv : span ≤ mv) (hw : 2 * mv ≤ wsort.length) (hmv32 : mv < 2 ^ 32)
    (hsp : span = sortLvlSpan lvl tmp tlen) :
    let _tot := m7BktCnt lvl (minLvlRange lvl tmp tlen) (m7Slice tmp 1 tlen)
    let c := sh[mv + b]'(hP.1.symm ▸ mv_add_lt_wsort (Nat.lt_of_lt_of_le hb hsmv) hw)
    CountPrefInv tmp lvl wsort (sh.set (mv + b) (BitVec.ofNat 32 pos))
      tlen mv (minLvlRange lvl tmp tlen) span (b + 1) (pos + c.toNat) := by
  intro tot c
  obtain ⟨hP_len, hP_slice, _, hP_pos, hP_pref, hP_suf⟩ := hP
  have htmp_len : tlen ≤ tmp.length := Nat.le_trans htl htmv
  have hsh_len : mv + b < sh.length :=
    hP_len.symm ▸ mv_add_lt_wsort (Nat.lt_of_lt_of_le hb hsmv) hw
  have hc_eq : c.toNat = tot b := by
    dsimp only [tot]
    rw [← hP_suf b (Nat.le_refl b) hb, List.getElem?_eq_getElem hsh_len, Option.getD_some]
  have hs_end : m7PrefixStart tot span = tlen :=
    hsp ▸ m7PrefixStart_bkt_span (lvl := lvl) ht2 htmp_len
  have hpos_le : pos ≤ tlen :=
    hs_end ▸ hP_pos.symm ▸ m7PrefixStart_mono (tot := tot) (Nat.le_of_lt hb)
  refine ⟨(List.length_set ..).trans hP_len,
    by rw [m7Slice_set_outside _ _ (Or.inr (Nat.le_trans htl (Nat.le_add_right mv b))), hP_slice],
    hb, by rw [hP_pos, hc_eq, m7PrefixStart_succ], fun q hq => ?_, fun q hq1 hq2 => ?_⟩
  · by_cases hqb : q = b
    · subst hqb
      rw [List.getElem?_set_self hsh_len, Option.getD_some, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hpos_le htl) hmv32), hP_pos]
    · rw [List.getElem?_set_ne (fun he => hqb (Nat.add_left_cancel he).symm)]
      exact hP_pref q (lt_of_lt_succ_ne hq hqb)
  · rw [List.getElem?_set_ne (fun he => Nat.ne_of_lt hq1 (Nat.add_left_cancel he))]
    exact hP_suf q (Nat.le_of_succ_le hq1) hq2

private theorem sort_zero_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort sh : List (BitVec 32)) (R : Mem 64 → Prop) (mC : Mem 64)
    (Q : Post []) (X : XPost) (sp : BitVec 64) (kNext : Expr Val Cont [])
    (hmv : h.max_vars.toNat < 2 ^ 32) (htlen_le : h.tmp_len.toNat ≤ h.max_vars.toNat)
    (hwsort_len : 2 * h.max_vars.toNat ≤ wsort.length) (hsh_len : sh.length = wsort.length)
    (hslice : m7Slice sh 1 h.tmp_len.toNat = m7Slice tmp 1 h.tmp_len.toNat)
    (hsp_mv : sp.toNat ≤ h.max_vars.toNat) (hmC : SortArrs4 h hp tmp lvl sh R mC)
    (hkNext : ∀ shZ mZ, CountZeroInv tmp wsort shZ h.tmp_len.toNat h.max_vars.toNat sp.toNat
      sp.toNat → SortArrs4 h hp tmp lvl shZ R mZ → wp Γ Q X kNext mZ) :
    wp Γ Q X (sortZeroExpr h.max_vars sp h.wsort kNext) mC := by
  dsimp only [sortZeroExpr]
  refine wp_while_state1 (fun b : BitVec 64 => b) (fun b => sp.toNat - b.toNat)
    (fun b mZ => ∃ shZ, CountZeroInv tmp wsort shZ h.tmp_len.toNat h.max_vars.toNat
      sp.toNat b.toNat ∧ SortArrs4 h hp tmp lvl shZ R mZ)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact hJ 0#64 mC ⟨sh, ⟨hsh_len, hslice, Nat.zero_le _,
        fun _ hq => absurd hq (Nat.not_lt_zero _)⟩, hmC⟩)
    (fun _ b mZ ⟨shZ, hZ, hmZ⟩ hRec => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hlt_b : b.toNat < sp.toNat := hc
    have ⟨hZ_len, hZ_slice, _, hZ_zero⟩ := hZ
    have hb_mv : b.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hlt_b hsp_mv
    have hadd_mb := bv64_add_of_mv hmv hb_mv
    have hmb_sh : h.max_vars.toNat + b.toNat < shZ.length :=
      hZ_len.symm ▸ mv_add_lt_wsort hb_mv hwsort_len
    refine wp_st32 (fperm% hmZ) hadd_mb hmb_sh fun mZ' hmZ' => ?_; c0_hfast_nogrp_nobound
    have hb1 := bv64_add1_of_lt hlt_b
    exact hRec (b + 1#64) mZ' (hb1 ▸ sub_dec hlt_b)
      ⟨shZ.set (h.max_vars.toNat + b.toNat) 0#32,
        ⟨(List.length_set ..).trans hZ_len,
          by rw [m7Slice_set_outside _ _ (Or.inr (Nat.le_trans htlen_le (Nat.le_add_right _ _))),
               hZ_slice],
          hb1 ▸ hlt_b, fun q hq => by
            rw [hb1] at hq
            by_cases hqb : q = b.toNat
            · subst hqb; rw [List.getElem?_set_self hmb_sh]
            · rw [List.getElem?_set_ne (fun he => hqb (Nat.add_left_cancel he).symm),
                hZ_zero q (lt_of_lt_succ_ne hq hqb)]⟩, fperm% hmZ'⟩
  · have hb_eq := nat_eq_of_le_not_lt hZ.2.2.1 hc
    exact hkNext shZ mZ (hb_eq ▸ hZ) hmZ

private theorem sort_bkt_idx_eq {lvl : List (BitVec 32)} {w1 w2 minL : BitVec 32}
    {mv : BitVec 64} {minL0 : Nat} (hw : w1 = w2) (hx : w1.toNat / 2 < lvl.length)
    (hmv : mv.toNat < 2 ^ 32) (hmin : minL.toNat = minL0)
    (hle : minL0 ≤ (lvl[w2.toNat / 2]?.getD 0#32).toNat)
    (hlt : m7Bkt lvl minL0 w2 < mv.toNat) :
    (mv + (BitVec.setWidth 64 (lvl[w1.toNat / 2]'hx) - BitVec.setWidth 64 minL)).toNat =
      mv.toNat + m7Bkt lvl minL0 w2 := by
  subst hw
  have hlv : (lvl[w1.toNat / 2]'hx).toNat = (lvl[w1.toNat / 2]?.getD 0#32).toNat := by
    rw [List.getElem?_eq_getElem hx, Option.getD_some]
  have hbi : (BitVec.setWidth 64 (lvl[w1.toNat / 2]'hx) - BitVec.setWidth 64 minL).toNat =
      m7Bkt lvl minL0 w1 := by
    dsimp only [m7Bkt]
    rw [Lib.BvIndex.bv64_sub_toNat (by
        rw [Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat, hlv, hmin]; exact hle),
      Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat, hlv, hmin]
  exact (bv64_add_of_mv hmv (hbi.symm ▸ hlt)).trans (congrArg _ hbi)

private theorem sort_hist_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort shZ : List (BitVec 32)) (R : Mem 64 → Prop) (mZ : Mem 64)
    (Q : Post []) (X : XPost) (minL : BitVec 32) (kNext : Expr Val Cont [])
    (hpre : SortDeducedPre h tmp lvl wsort) (hgt2 : 2 ≤ h.tmp_len.toNat)
    (hmin_eq : minL.toNat = minLvlRange lvl tmp h.tmp_len.toNat)
    (hspan_mv : sortLvlSpan lvl tmp h.tmp_len.toNat ≤ h.max_vars.toNat)
    (hZ : CountZeroInv tmp wsort shZ h.tmp_len.toNat h.max_vars.toNat
      (sortLvlSpan lvl tmp h.tmp_len.toNat) (sortLvlSpan lvl tmp h.tmp_len.toNat))
    (hmZ : SortArrs4 h hp tmp lvl shZ R mZ)
    (hkNext : ∀ shH mH, CountHistInv tmp lvl wsort shH h.tmp_len.toNat h.max_vars.toNat
      (minLvlRange lvl tmp h.tmp_len.toNat) (sortLvlSpan lvl tmp h.tmp_len.toNat)
      h.tmp_len.toNat → SortArrs4 h hp tmp lvl shH R mH → wp Γ Q X kNext mH) :
    wp Γ Q X (sortHistExpr h.max_vars h.tmp_len h.level h.wsort minL kNext) mZ := by
  obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre
  have htmp_ge : h.tmp_len.toNat ≤ tmp.length := Nat.le_trans htlen_le htmp_len
  have hws_ge : h.tmp_len.toNat ≤ wsort.length := Nat.le_trans (le_2mul_of_le htlen_le) hwsort_len
  generalize hspan0_eq : sortLvlSpan lvl tmp h.tmp_len.toNat = span0
  generalize hminL0_eq : minLvlRange lvl tmp h.tmp_len.toNat = minL0
  rw [hspan0_eq] at hspan_mv hZ; rw [hminL0_eq] at hmin_eq
  dsimp only [sortHistExpr]
  refine wp_while_state1 (fun kH : BitVec 64 => kH) (fun kH => h.tmp_len.toNat - kH.toNat)
    (fun kH mH => ∃ shH, CountHistInv tmp lvl wsort shH h.tmp_len.toNat
      h.max_vars.toNat minL0 span0 kH.toNat ∧ SortArrs4 h hp tmp lvl shH R mH)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact hJ 1#64 mZ ⟨shZ, ⟨hZ.1, hZ.2.1, by decide, Nat.le_of_succ_le hgt2, fun q hq => by
        rw [hZ.2.2.2 q hq, Option.getD_some, show (1#64 : BitVec 64).toNat = 1 from rfl,
          m7Slice_nil _ (Nat.le_refl 1), m7BktCnt_nil]; rfl⟩, hmZ⟩)
    (fun _ kH mH ⟨shH, hH, hmH⟩ hRec => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hlt : kH.toNat < h.tmp_len.toNat := hc
    have ⟨hH_len, hH_slice, hH_k1, _, _⟩ := hH
    have hk_tmp : kH.toNat < tmp.length := Nat.lt_of_lt_of_le hlt htmp_ge
    have hk_sh : kH.toNat < shH.length := hH_len.symm ▸ Nat.lt_of_lt_of_le hlt hws_ge
    have hsh_eq_k := m7Slice_eq_getElem hH_slice hH_k1 hlt (hH_len.symm ▸ hws_ge) htmp_ge
    have hx_div : (shH[kH.toNat]'hk_sh).toNat / 2 < lvl.length := by
      rw [hsh_eq_k]; have h1 := hlits_lt kH.toNat hH_k1 hlt
      rw [List.getElem?_eq_getElem hk_tmp, Option.getD_some] at h1
      exact div2_lt_of_lt_mul2 h1 hlvl_len
    refine wp_ld32 (fperm% hmH) rfl hk_sh ?_; c0_hfast_nogrp_nobound
    refine wp_ld32 (fperm% hmH) (bv32_zext64_shr1_toNat _) hx_div ?_; c0_hfast_nogrp_nobound
    have hmm := m7Bkt_lt_span (lvl := lvl) hgt2 hH_k1 hlt htmp_ge
    rw [hminL0_eq, hspan0_eq] at hmm
    let b0 := m7Bkt lvl minL0 (tmp[kH.toNat]'hk_tmp)
    have hb0_mv : b0 < h.max_vars.toNat := Nat.lt_of_lt_of_le hmm.2 hspan_mv
    have hidx_eq := sort_bkt_idx_eq hsh_eq_k hx_div hmv hmin_eq hmm.1 hb0_mv
    have hmb_sh : h.max_vars.toNat + b0 < shH.length :=
      hH_len.symm ▸ mv_add_lt_wsort hb0_mv hwsort_len
    refine wp_ld32 (fperm% hmH) hidx_eq hmb_sh ?_; c0_hfast_nogrp_nobound
    refine wp_st32 (fperm% hmH) hidx_eq hmb_sh fun mH' hmH' => ?_; c0_hfast_nogrp_nobound
    have hk1 := bv64_add1_of_lt hlt
    exact hRec (kH + 1#64) mH' (hk1 ▸ sub_dec hlt)
      ⟨shH.set (h.max_vars.toNat + b0) (shH[h.max_vars.toNat + b0]'hmb_sh + 1#32),
        hk1 ▸ countHistInv_step hH hlt htlen_le htmp_len hspan_mv hwsort_len hmv rfl hmm.2,
        fperm% hmH'⟩
  · have ⟨hH_len, hH_slice, _, hH_kle, hH_hist⟩ := hH
    have hkH_eq := nat_eq_of_le_not_lt hH_kle hc
    refine hkNext shH mH ⟨hH_len, hH_slice, Nat.le_of_succ_le hgt2, Nat.le_refl _, fun b hb => ?_⟩
      hmH
    rw [hminL0_eq, ← hkH_eq]; exact hH_hist b (hspan0_eq.symm ▸ hb)

private theorem sort_pref_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort shH : List (BitVec 32)) (R : Mem 64 → Prop) (mH : Mem 64)
    (Q : Post []) (X : XPost) (sp : BitVec 64) (kNext : Expr Val Cont [])
    (hpre : SortDeducedPre h tmp lvl wsort) (hgt2 : 2 ≤ h.tmp_len.toNat)
    (hsp_eq : sp.toNat = sortLvlSpan lvl tmp h.tmp_len.toNat)
    (hspan_mv : sp.toNat ≤ h.max_vars.toNat)
    (hH : CountHistInv tmp lvl wsort shH h.tmp_len.toNat h.max_vars.toNat
      (minLvlRange lvl tmp h.tmp_len.toNat) sp.toNat h.tmp_len.toNat)
    (hmH : SortArrs4 h hp tmp lvl shH R mH)
    (hkNext : ∀ shP mP, CountPrefInv tmp lvl wsort shP h.tmp_len.toNat h.max_vars.toNat
      (minLvlRange lvl tmp h.tmp_len.toNat) sp.toNat sp.toNat
      (m7PrefixStart (m7BktCnt lvl (minLvlRange lvl tmp h.tmp_len.toNat)
        (m7Slice tmp 1 h.tmp_len.toNat)) sp.toNat) →
      SortArrs4 h hp tmp lvl shP R mP → wp Γ Q X kNext mP) :
    wp Γ Q X (sortPrefExpr h.max_vars sp h.wsort kNext) mH := by
  obtain ⟨hmv, htlen_le, htmp_len, _, hwsort_len, _⟩ := hpre
  generalize hspan0_eq : sp.toNat = span0
  generalize hminL0_eq : minLvlRange lvl tmp h.tmp_len.toNat = minL0
  generalize htot_eq : m7BktCnt lvl minL0 (m7Slice tmp 1 h.tmp_len.toNat) = tot
  rw [hspan0_eq] at hsp_eq hspan_mv hH; rw [hminL0_eq] at hH
  dsimp only [sortPrefExpr]
  refine wp_while_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 × PUnit => p)
    (fun p => span0 - p.1.toNat)
    (fun ⟨bP, pos, ⟨⟩⟩ mP => ∃ shP, CountPrefInv tmp lvl wsort shP h.tmp_len.toNat
      h.max_vars.toNat minL0 span0 bP.toNat pos.toNat ∧ SortArrs4 h hp tmp lvl shP R mP)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact hJ (0#64, 1#64, ()) mH ⟨shH, ⟨hH.1, hH.2.1, Nat.zero_le _,
        by simp [m7PrefixStart_zero], fun _ hq => absurd hq (Nat.not_lt_zero _),
        fun q _ hq => hH.2.2.2.2 q hq⟩, hmH⟩)
    (fun _ ⟨bP, pos, ⟨⟩⟩ mP ⟨shP, hP, hmP⟩ hRec => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hlt_P : bP.toNat < span0 := hspan0_eq ▸ hc
    have ⟨hP_len, _, _, hP_pos, _, hP_suf⟩ := hP
    have hbP_mv : bP.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hlt_P hspan_mv
    have hadd_mbp := bv64_add_of_mv hmv hbP_mv
    have hmb_sh : h.max_vars.toNat + bP.toNat < shP.length :=
      hP_len.symm ▸ mv_add_lt_wsort hbP_mv hwsort_len
    refine wp_ld32 (fperm% hmP) hadd_mbp hmb_sh ?_; c0_hfast_nogrp_nobound
    refine wp_st32 (fperm% hmP) hadd_mbp hmb_sh fun mP' hmP' => ?_; c0_hfast_nogrp_nobound
    have hst := countPrefInv_step (hminL0_eq ▸ hP) hlt_P hgt2 htlen_le htmp_len
      hspan_mv hwsort_len hmv hsp_eq
    have hc_eq : (shP[h.max_vars.toNat + bP.toNat]'hmb_sh).toNat = tot bP.toNat := by
      rw [← htot_eq, ← hP_suf bP.toNat (Nat.le_refl _) hlt_P,
        List.getElem?_eq_getElem hmb_sh, Option.getD_some]
    have hc_lt : tot bP.toNat ≤ h.tmp_len.toNat := by
      rw [← htot_eq]
      have h1 := m7BktCnt_le lvl minL0 (m7Slice tmp 1 h.tmp_len.toNat) bP.toNat
      rw [m7Slice_length] at h1
      exact Nat.le_trans h1 (Nat.le_trans (Nat.sub_le _ _) (Nat.min_le_left _ _))
    have hpos_le : pos.toNat ≤ h.tmp_len.toNat := by
      have hs_end : m7PrefixStart tot (sortLvlSpan lvl tmp h.tmp_len.toNat) = h.tmp_len.toNat := by
        rw [← htot_eq, ← hminL0_eq]
        exact m7PrefixStart_bkt_span (lvl := lvl) hgt2 (Nat.le_trans htlen_le htmp_len)
      have hm := m7PrefixStart_mono (tot := tot) (Nat.le_of_lt hlt_P)
      rw [htot_eq] at hP_pos; rw [← hP_pos, hsp_eq, hs_end] at hm; exact hm
    have hb1 := bv64_add1_of_lt (hspan0_eq.symm ▸ hlt_P)
    have htl32 : h.tmp_len.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt htlen_le hmv
    have hp1 : (pos + BitVec.setWidth 64 (shP[h.max_vars.toNat + bP.toNat]'hmb_sh)).toNat =
        pos.toNat + (shP[h.max_vars.toNat + bP.toNat]'hmb_sh).toNat := by
      rw [Lib.BvIndex.bv64_add_toNat (by
          rw [Lib.BvIndex.bv32_zext64_toNat, hc_eq]
          exact Nat.lt_trans (Nat.add_lt_add (Nat.lt_of_le_of_lt hpos_le htl32)
            (Nat.lt_of_le_of_lt hc_lt htl32)) (by decide)),
        Lib.BvIndex.bv32_zext64_toNat]
    have htrunc : BitVec.setWidth 32 pos = BitVec.ofNat 32 pos.toNat :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
    refine hRec (bP + 1#64, pos + BitVec.setWidth 64 (shP[h.max_vars.toNat + bP.toNat]'hmb_sh), ())
      mP' (hb1 ▸ sub_dec hlt_P)
      ⟨shP.set (h.max_vars.toNat + bP.toNat) (BitVec.ofNat 32 pos.toNat),
        by rw [hb1, hp1, ← hminL0_eq]; exact hst, by rw [← htrunc]; exact fperm% hmP'⟩
  · have ⟨hP_len, hP_slice, hP_ble, _, hP_pref, _⟩ := hP
    have hbP_eq := nat_eq_of_le_not_lt hP_ble (hspan0_eq ▸ hc)
    have hpr : ∀ q < sp.toNat, (shP[h.max_vars.toNat + q]?.getD 0#32).toNat =
        m7PrefixStart (m7BktCnt lvl (minLvlRange lvl tmp h.tmp_len.toNat)
          (m7Slice tmp 1 h.tmp_len.toNat)) q := fun q hq => by
      rw [hminL0_eq]; exact hP_pref q (hbP_eq ▸ hspan0_eq ▸ hq)
    exact hkNext shP mP ⟨hP_len, hP_slice, Nat.le_refl _, rfl, hpr,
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
    (hmP : SortArrs4 h hp tmp lvl shP R mP)
    (hQ : ∀ tmp' wsort' m', SortDeducedPost h tmp lvl wsort tmp' wsort' →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' → Q () m') :
    wp Γ Q X (sortScatExpr h.max_vars h.tmp_len h.tmp_lits h.level h.wsort minL (.ret ())) mP := by
  have hpre0 := hpre
  obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre0
  have hgt2 : 2 ≤ h.tmp_len.toNat :=
    Nat.le_trans (by decide) (Nat.le_of_lt (Nat.lt_of_not_ge hgt32))
  have htlen_tmp : h.tmp_len.toNat ≤ tmp.length := Nat.le_trans htlen_le htmp_len
  have hws_ge : h.tmp_len.toNat ≤ wsort.length := Nat.le_trans (le_2mul_of_le htlen_le) hwsort_len
  obtain ⟨hP_len, hP_slice, _, _, hP_pref, _⟩ := hP
  generalize hspan0_eq : sortLvlSpan lvl tmp h.tmp_len.toNat = span0
  generalize hminL0_eq : minLvlRange lvl tmp h.tmp_len.toNat = minL0
  generalize htot_eq : m7BktCnt lvl minL0 (m7Slice tmp 1 h.tmp_len.toNat) = tot
  rw [hspan0_eq] at hspan_mv hP_pref; rw [hminL0_eq] at hmin_eq hP_pref
  dsimp only [sortScatExpr]
  refine wp_while_state1 (fun kS : BitVec 64 => kS) (fun kS => h.tmp_len.toNat - kS.toNat)
    (fun kS mS => ∃ tmpS shS, CountScatInv tmp lvl wsort tmpS shS h.tmp_len.toNat
      h.max_vars.toNat minL0 span0 kS.toNat ∧ SortArrs4 h hp tmpS lvl shS R mS)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      have hinit : CountScatInv tmp lvl wsort tmp shP h.tmp_len.toNat h.max_vars.toNat
          minL0 span0 1 := by
        rw [← hminL0_eq]
        exact countScatInv_init hP_len hP_slice hgt2 htlen_tmp
          fun q hq => by rw [hminL0_eq]; exact hP_pref q hq
      exact hJ 1#64 mP ⟨tmp, shP, hinit, hmP⟩)
    (fun _ kS mS ⟨tmpS, shS, hS, hmS⟩ hRec => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hltS : kS.toNat < h.tmp_len.toNat := hc
    have hS_len := hS.tmp_len; have hS_shlen := hS.sh_len; have hS_k1 := hS.k_ge1
    have hk_tmp : kS.toNat < tmp.length := Nat.lt_of_lt_of_le hltS htlen_tmp
    have hk_sh : kS.toNat < shS.length := hS_shlen.symm ▸ Nat.lt_of_lt_of_le hltS hws_ge
    have hsh_eq_k : shS[kS.toNat]'hk_sh = tmp[kS.toNat]'hk_tmp :=
      m7Slice_eq_getElem hS.sh_slice hS_k1 hltS (hS_shlen.symm ▸ hws_ge) htlen_tmp
    have hx_div : (shS[kS.toNat]'hk_sh).toNat / 2 < lvl.length := by
      rw [hsh_eq_k]; have h1 := hlits_lt kS.toNat hS_k1 hltS
      rw [List.getElem?_eq_getElem hk_tmp, Option.getD_some] at h1
      exact div2_lt_of_lt_mul2 h1 hlvl_len
    refine wp_ld32 (fperm% hmS) rfl hk_sh ?_; c0_hfast_nogrp_nobound
    refine wp_ld32 (fperm% hmS) (bv32_zext64_shr1_toNat _) hx_div ?_; c0_hfast_nogrp_nobound
    have hmm := m7Bkt_lt_span (lvl := lvl) hgt2 hS_k1 hltS htlen_tmp
    rw [hminL0_eq, hspan0_eq] at hmm
    let b0 := m7Bkt lvl minL0 (tmp[kS.toNat]'hk_tmp)
    have hb0_lt : b0 < span0 := hmm.2
    have hb0_mv : b0 < h.max_vars.toNat := Nat.lt_of_lt_of_le hb0_lt hspan_mv
    have hb0_sh : h.max_vars.toNat + b0 < shS.length :=
      hS_shlen.symm ▸ mv_add_lt_wsort hb0_mv hwsort_len
    have hidx_eq := sort_bkt_idx_eq hsh_eq_k hx_div hmv hmin_eq hmm.1 hb0_mv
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
    have hdst_lt : dstV.toNat < h.tmp_len.toNat :=
      Nat.lt_of_lt_of_le (by rw [hdstV_eq]; exact Nat.add_lt_add_left hstep _) (hs_end ▸ hm_mono)
    have hdst_tmp : dstV.toNat < tmpS.length :=
      hS_len.symm ▸ Nat.lt_of_lt_of_le hdst_lt htlen_tmp
    refine wp_ld32 (fperm% hmS) hidx_eq hb0_sh ?_; c0_hfast_nogrp_nobound
    refine wp_st32 (fperm% hmS) hidx_eq hb0_sh fun mS1 hmS1 => ?_; c0_hfast_nogrp_nobound
    refine wp_st32 (fperm% hmS1) (Lib.BvIndex.bv32_zext64_toNat _) hdst_tmp
      fun mS2 hmS2 => ?_; c0_hfast_nogrp_nobound
    have hk1S := bv64_add1_of_lt hltS
    have hcs0 := countScatInv_step (hminL0_eq ▸ hS) hspan0_eq.symm hltS hgt2
      htlen_le htmp_len hmv hspan_mv hwsort_len
    dsimp only at hcs0; rw [hminL0_eq, htot_eq] at hcs0
    have hdst_inc : BitVec.setWidth 32 (BitVec.setWidth 64 dstV + 1#64) =
        BitVec.ofNat 32 (m7PrefixStart tot b0 +
          m7BktCnt lvl minL0 (m7Slice tmp 1 kS.toNat) b0 + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth,
        Lib.BvIndex.bv64_add1_toNat (by
          rw [Lib.BvIndex.bv32_zext64_toNat]
          exact Nat.lt_trans (Nat.add_lt_add_right dstV.isLt 1) (by decide)),
        Lib.BvIndex.bv32_zext64_toNat, BitVec.toNat_ofNat, hdstV_eq]
    refine hRec (kS + 1#64) mS2 (hk1S ▸ sub_dec hltS)
      ⟨tmpS.set (m7PrefixStart tot b0 + m7BktCnt lvl minL0 (m7Slice tmp 1 kS.toNat) b0)
          (tmp[kS.toNat]'hk_tmp),
        shS.set (h.max_vars.toNat + b0) (BitVec.ofNat 32 (m7PrefixStart tot b0 +
          m7BktCnt lvl minL0 (m7Slice tmp 1 kS.toNat) b0 + 1)),
        hk1S ▸ hcs0, ?_⟩
    have hmS2' : SortArrs4 h hp (tmpS.set dstV.toNat (shS[kS.toNat]'hk_sh)) lvl
        (shS.set (h.max_vars.toNat + b0) (BitVec.setWidth 32 (BitVec.setWidth 64 dstV + 1#64)))
        R mS2 := fperm% hmS2
    rw [hdstV_eq, hsh_eq_k, hdst_inc] at hmS2'; exact hmS2'
  · have hkS_eq := nat_eq_of_le_not_lt hS.k_le hc
    have hfin := countScatInv_final (hminL0_eq ▸ (hkS_eq ▸ hS)) hspan0_eq.symm hgt2 htlen_tmp
    exact hQ tmpS shS mS (sortDeducedPost_of_slice hpre (Nat.lt_of_lt_of_le (by decide) hgt2)
      hS.tmp_len hS.sh_len hS.head hS.tail hfin.1 hfin.2) (by fperm [SortArrs4, hdrR] hmS)

private theorem sort_span_bv_arith {minL maxL : BitVec 32} (hle : minL.toNat ≤ maxL.toNat) :
    (BitVec.setWidth 64 maxL - BitVec.setWidth 64 minL + 1#64).toNat =
      maxL.toNat - minL.toNat + 1 ∧
    (2 ^ 64 - minL.toNat % 2 ^ 64 + maxL.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 =
      maxL.toNat - minL.toNat + 1 := by
  have h1 := minL.isLt; have h2 := maxL.isLt
  have hsub : (BitVec.setWidth 64 maxL - BitVec.setWidth 64 minL).toNat =
      maxL.toNat - minL.toNat := by
    rw [Lib.BvIndex.bv64_sub_toNat (by
        rw [Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat]; exact hle),
      Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_zext64_toNat]
  refine ⟨by rw [Lib.BvIndex.bv64_add1_toNat (by rw [hsub]; omega), hsub], ?_⟩
  have hmod : minL.toNat % 2 ^ 64 = minL.toNat := Nat.mod_eq_of_lt (by omega)
  have h1b : (1 : BitVec 64).toNat = 1 := rfl
  rw [hmod, h1b, show 2 ^ 64 - minL.toNat + maxL.toNat + 1 =
      2 ^ 64 + (maxL.toNat - minL.toNat + 1) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem sort_tail_wp (Γ : Env) (hp : Val i64) (h : FullHdr)
    (tmp lvl wsort sh : List (BitVec 32)) (R : Mem 64 → Prop) (mC : Mem 64)
    (Q : Post []) (X : XPost) (minL maxL : BitVec 32)
    (hpre : SortDeducedPre h tmp lvl wsort) (hgt32 : ¬ h.tmp_len.toNat ≤ 32)
    (hlenC : sh.length = wsort.length)
    (hsliceC : m7Slice sh 1 h.tmp_len.toNat = m7Slice tmp 1 h.tmp_len.toNat)
    (hmin_eq : minL.toNat = minLvlRange lvl tmp h.tmp_len.toNat)
    (hmax_eq : maxL.toNat = maxLvlRange lvl tmp h.tmp_len.toNat)
    (hmC : SortArrs4 h hp tmp lvl sh R mC)
    (hQ : ∀ tmp' wsort' m', SortDeducedPost h tmp lvl wsort tmp' wsort' →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' → Q () m') :
    wp Γ Q X (sortTailExpr h.tmp_len h.max_vars h.tmp_lits h.level h.wsort minL maxL) mC := by
  have hpre0 := hpre
  obtain ⟨hmv, htlen_le, _, _, hwsort_len, _⟩ := hpre0
  have hgt2 : 2 ≤ h.tmp_len.toNat :=
    Nat.le_trans (by decide) (Nat.le_of_lt (Nat.lt_of_not_ge hgt32))
  have h1 : minL.toNat ≤ maxL.toNat := by
    rw [hmin_eq, hmax_eq]; exact min_le_maxLvlRange lvl tmp h.tmp_len.toNat
  have ⟨hsp_a, hsp_b⟩ := sort_span_bv_arith h1
  have hsp_val : (BitVec.setWidth 64 maxL - BitVec.setWidth 64 minL + 1#64).toNat =
      sortLvlSpan lvl tmp h.tmp_len.toNat := by
    dsimp only [sortLvlSpan]; rw [← hmin_eq, ← hmax_eq]; exact hsp_a
  dsimp only [sortTailExpr]
  c0_hfast_nogrp_nobound
  · have hspan1 : sortLvlSpan lvl tmp h.tmp_len.toNat = 1 := by
      have heq : BitVec.setWidth 64 maxL - BitVec.setWidth 64 minL + 1#64 = 1#64 := hc
      rw [← hsp_val, heq]; rfl
    exact hQ tmp sh mC (sortDeducedPost_of_slice hpre (Nat.lt_of_lt_of_le (by decide) hgt2)
      rfl hlenC rfl (fun _ _ => rfl) (List.Perm.refl _) (sortLvlSpan_eq1_sorted hgt2 hspan1))
      (by fperm [SortArrs4, hdrR] hmC)
  · refine wp_join0 (fun m1 => mC = m1)
      (fun _ m1 hm1 => by
        subst hm1; rw [Blocks.get_here]
        exact sort_sort_merge_wp Γ h tmp lvl wsort sh (hdrR h hp R) mC Q X hpre hgt32 hlenC hmC
          fun tmp' wsort' m'' hpost hm'' => hQ tmp' wsort' m'' hpost (by fperm [hdrR] hm''))
      (fun _ hJ => ?_)
    c0_hfast_nogrp_nobound
    · have hspan_mv : sortLvlSpan lvl tmp h.tmp_len.toNat ≤ h.max_vars.toNat := by
        have hle : (2 ^ 64 - minL.toNat % 2 ^ 64 + maxL.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 ≤
            h.max_vars.toNat := by assumption
        rw [hsp_b, hmin_eq, hmax_eq] at hle; exact hle
      have hsp_eq : (BitVec.setWidth 64 maxL - BitVec.setWidth 64 minL + 1, ()).1.toNat =
          sortLvlSpan lvl tmp h.tmp_len.toNat := hsp_val
      exact sort_zero_wp Γ hp h tmp lvl wsort sh R mC Q X _ _ hmv htlen_le hwsort_len
        hlenC hsliceC (hsp_eq.symm ▸ hspan_mv) hmC fun shZ mZ hZ hmZ =>
        sort_hist_wp Γ hp h tmp lvl wsort shZ R mZ Q X minL _ hpre hgt2 hmin_eq
          hspan_mv (hsp_eq ▸ hZ) hmZ fun shH mH hH hmH =>
          sort_pref_wp Γ hp h tmp lvl wsort shH R mH Q X _ _ hpre hgt2
            hsp_eq (hsp_eq.symm ▸ hspan_mv) (hsp_eq ▸ hH) hmH fun shP mP hP hmP =>
            sort_scat_wp Γ hp h tmp lvl wsort shP R mP Q X minL hpre hgt32 hmin_eq hspan_mv
              (hsp_eq ▸ hP) hmP hQ
    · exact hJ mC rfl
    · exact hJ mC rfl

/-! ## 4. Top-Level WP Theorem (`kissat_sort_deduced_clause_wp`) -/

public theorem kissat_sort_deduced_clause_wp (Γ : Env) :
    ∀ xs m Q X, kissatSortDeducedClauseSpec xs m Q X →
      Func.wp Γ kissat_sort_deduced_clause_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, tmp, lvl, wsort, R, hpre, hm, hQ⟩
  have ⟨_, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre
  unfold Func.wp kissat_sort_deduced_clause_body; c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (by decide) (FullHdr.slice_tmp_len h) (fperm% hm) ?_; c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (by decide) (FullHdr.slice_max_vars h) (fperm% hm) ?_; c0_hfast_nogrp_nobound
  · exact hQ tmp wsort m ⟨rfl, rfl, List.Perm.refl _, fun _ => rfl,
      fun _ _ => rfl, fun j hj1 hj2 => ⟨j, hj1, hj2, rfl⟩, fun i hi1 hi2 => ⟨i, hi1, hi2, rfl⟩,
      fun i j hi1 hij hj => by
        have hj1 : j ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hj hc)
        exact (Nat.le_antisymm hij (Nat.le_trans hj1 hi1)) ▸ Nat.le_refl _⟩ hm
  · exact absurd htlen_le (Nat.not_le_of_gt hc)
  · have hgt2 : ¬ h.tmp_len.toNat ≤ 2 := by assumption
    refine wp_ld_hdr64 (by decide) (FullHdr.slice_tmp_lits h) (fperm% hm) ?_; c0_hfast_nogrp_nobound
    refine wp_ld_hdr64 (by decide) (FullHdr.slice_level h) (fperm% hm) ?_; c0_hfast_nogrp_nobound
    · have hle32 : h.tmp_len.toNat ≤ 32 := by assumption
      refine wp_ld_hdr64 (by decide) (FullHdr.slice_wsort h) (fperm% hm) ?_; c0_hfast_nogrp_nobound
      exact sort_ins_pack_wp Γ hp h tmp lvl wsort R m Q X _ hpre hgt2 hle32 hm
        fun shK mK hlen hsl hpk hmK =>
          sort_ins_after_pack_wp Γ hp h tmp lvl wsort shK R mK Q X hpre hgt2 hle32 hlen hsl hpk
            hmK hQ
    · have hgt32 : ¬ h.tmp_len.toNat ≤ 32 := by assumption
      refine wp_ld_hdr64 (by decide) (FullHdr.slice_wsort h) (fperm% hm) ?_; c0_hfast_nogrp_nobound
      have h1_tl : 1 < h.tmp_len.toNat := Nat.lt_trans (by decide : 1 < 32) (Nat.lt_of_not_ge hgt32)
      have h1_tmp : 1 < tmp.length := Nat.lt_of_lt_of_le h1_tl (Nat.le_trans htlen_le htmp_len)
      have h1_ws : 1 < wsort.length :=
        Nat.lt_of_lt_of_le h1_tl (Nat.le_trans (le_2mul_of_le htlen_le) hwsort_len)
      have hx1_div : (tmp[1]'h1_tmp).toNat / 2 < lvl.length := by
        have h1 := hlits_lt 1 (Nat.le_refl 1) h1_tl
        rw [List.getElem?_eq_getElem h1_tmp, Option.getD_some] at h1
        exact div2_lt_of_lt_mul2 h1 hlvl_len
      refine wp_ld32 (i := 1#64) (fperm% hm) rfl h1_tmp ?_; c0_hfast_nogrp_nobound
      refine wp_st32 (i := 1#64) (fperm% hm) rfl h1_ws fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
      refine wp_ld32 (fperm% hm1) (bv32_zext64_shr1_toNat _) hx1_div ?_; c0_hfast_nogrp_nobound
      exact sort_copy_loop_wp Γ hp h tmp lvl wsort R m1 Q X _ _ hpre hgt32
        (sort_lvl_getElem h1_tmp hx1_div) (by fperm [SortArrs4, hdrR] hm1)
        fun minL maxL _ sh mC hlenC hsliceC hmin_eq hmax_eq hmC =>
          sort_tail_wp Γ hp h tmp lvl wsort sh R mC Q X minL maxL hpre hgt32 hlenC hsliceC
            hmin_eq hmax_eq hmC hQ

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
