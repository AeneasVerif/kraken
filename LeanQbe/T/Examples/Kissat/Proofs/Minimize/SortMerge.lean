/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.SortPerm

/-!
# Bottom-Up Merge-Sort Fallback WP for `kissat_sort_deduced_clause`

Proves `sortSortMergeExpr` (the bottom-up merge-sort fallback in
`Src.Minimize.kissat_sort_deduced_clause_body`) over small-footprint state
(`array h.tmp_lits tmp ⋆ array h.level lvl ⋆ array h.wsort wsort ⋆ R0`),
factored per loop level (`sort_copyback_wp`, `sort_tail1_wp`, `sort_tail0_wp`,
`sort_merge_pair_wp`, `sort_pass_wp`, `sort_sort_merge_wp`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize

section
attribute [-instance] Std.LawfulBEqOrd.equivBEq Std.instEquivBEqOfLawfulOrderBEqOfIsPreorder

private theorem sm_bv64_eq_ofNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

private theorem sm_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem sm_add1_toNat {a b : BitVec 64} (h : a.toNat < b.toNat) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) b.isLt)]

private theorem sm_sub_add1 {a b : BitVec 64} (h : a.toNat < b.toNat) :
    b.toNat - (a + 1#64).toNat < b.toNat - a.toNat := by
  rw [sm_add1_toNat h]; exact Nat.sub_lt_sub_left h (Nat.lt_succ_self _)

private theorem sm_sub1_toNat {a : BitVec 64} (h : 0 < a.toNat) :
    (a - 1#64).toNat = a.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.succ_le_of_lt h))

private theorem sm_z64_shr1 (v : BitVec 32) :
    (v.setWidth 64 >>> (1 : Nat)).toNat = v.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]

private theorem sm_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]

private theorem sm_shl1_ofNat {w : Nat} (h : 2 * w < 2 ^ 64) :
    BitVec.ofNat 64 w <<< (1 : Nat) = BitVec.ofNat 64 (2 * w) :=
  BitVec.eq_of_toNat_eq <| by
    have hw : w < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.two_mul w ▸ Nat.le_add_right w w) h
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, sm_ofNat_toNat hw,
      Nat.mul_comm, Nat.mod_eq_of_lt h, sm_ofNat_toNat h]

private theorem sm_add_ofNat {a : BitVec 64} {k : Nat} (hk : k < 2 ^ 64) :
    a + BitVec.ofNat 64 k = BitVec.ofNat 64 (a.toNat + k) :=
  BitVec.eq_of_toNat_eq <| by rw [BitVec.toNat_add, sm_ofNat_toNat hk, BitVec.toNat_ofNat]

private theorem sm_add_ofNat_toNat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [sm_add_ofNat (Nat.lt_of_le_of_lt (Nat.le_add_left k a.toNat) h), sm_ofNat_toNat h]

private theorem sm_lt32_2mul {a : Nat} (ha : a < 2 ^ 32) : 2 * a < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left ha (by decide)) (by decide)

private theorem sm_lt32_add1 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    a + b < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add ha hb) (by decide)

private theorem sm_lt32_add2 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    a + 2 * b < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add ha (Nat.mul_lt_mul_of_pos_left hb (by decide))) (by decide)

private theorem sm_dst_lt_of_i0 {mid hi i0 i1 dst : Nat}
    (h1 : mid ≤ i1) (h2 : i1 ≤ hi) (hd : dst = i0 + (i1 - mid)) (hlt : i0 < mid) :
    dst < hi :=
  hd ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlt _) (by rw [Nat.add_sub_of_le h1]; exact h2)

private theorem sm_dst_lt_of_i1 {mid hi i0 i1 dst : Nat}
    (h0 : i0 ≤ mid) (h1 : mid ≤ i1) (hd : dst = i0 + (i1 - mid)) (hlt : i1 < hi) :
    dst < hi :=
  hd ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right h0 _) (by rw [Nat.add_sub_of_le h1]; exact hlt)

private theorem sm_sortLvlAt_eq {lvl xs : List (BitVec 32)} {i : Nat}
    (hi : i < xs.length) (hl : (xs[i]'hi).toNat / 2 < lvl.length) :
    (lvl[(xs[i]'hi).toNat / 2]'hl).toNat = sortLvlAt lvl xs i := by
  dsimp only [sortLvlAt]
  rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem?_eq_getElem hl, Option.getD_some]

private theorem sm_perm_div2_lt {tmp xs lvl : List (BitVec 32)} {tlen mv k : Nat}
    (htl : tlen ≤ mv) (htm : mv ≤ tmp.length) (hxl : xs.length = tmp.length)
    (hlvl : mv ≤ lvl.length)
    (hlits : ∀ q, 1 ≤ q → q < tlen → (tmp[q]?.getD 0#32).toNat < 2 * mv)
    (hperm : (m7Slice xs 1 tlen).Perm (m7Slice tmp 1 tlen))
    (hk1 : 1 ≤ k) (hk2 : k < tlen) (hkx : k < xs.length) :
    (xs[k]'hkx).toNat / 2 < lvl.length := by
  have ht_tmp : tlen ≤ tmp.length := Nat.le_trans htl htm
  have ht_xs : tlen ≤ xs.length := hxl.symm ▸ ht_tmp
  obtain ⟨j, hj1, hj2, hjq⟩ := (m7Slice_perm_bij hperm ht_xs ht_tmp).1 k hk1 hk2
  have hj_lt := hlits j hj1 hj2
  have hjt : j < tmp.length := Nat.lt_of_lt_of_le hj2 ht_tmp
  rw [List.getElem?_eq_getElem hkx, List.getElem?_eq_getElem hjt] at hjq
  rw [List.getElem?_eq_getElem hjt, Option.getD_some] at hj_lt
  exact Nat.lt_of_lt_of_le
    (Nat.div_lt_of_lt_mul (Option.some.inj hjq ▸ hj_lt)) hlvl

private theorem sm_slice_eq_at {xs ys : List (BitVec 32)} {lo hi p : Nat}
    (hsl : m7Slice xs lo hi = m7Slice ys lo hi)
    (hp1 : lo ≤ p) (hp2 : p < hi) (hx : hi ≤ xs.length) (hy : hi ≤ ys.length) :
    xs[p]? = ys[p]? := by
  have hplen : p - lo < hi - lo := Nat.sub_lt_sub_right hp1 hp2
  have hxs : p - lo < (m7Slice xs lo hi).length := by
    rw [m7Slice_length, Nat.min_eq_left hx]; exact hplen
  have hys : p - lo < (m7Slice ys lo hi).length := by
    rw [m7Slice_length, Nat.min_eq_left hy]; exact hplen
  have hs := congrArg (fun l => l[p - lo]?) hsl
  rw [List.getElem?_eq_getElem hxs, List.getElem?_eq_getElem hys,
    m7Slice_getElem, m7Slice_getElem] at hs
  have hadd : lo + (p - lo) = p := Nat.add_sub_of_le hp1
  simp only [hadd] at hs
  rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hp2 hx),
    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hp2 hy)]
  exact hs

private def smMem (h : FullHdr) (tmpL lvl sh : List (BitVec 32))
    (R0 : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.tmp_lits tmpL ⋆ array (t := i32) h.level lvl ⋆
    array (t := i32) h.wsort sh ⋆ R0

private theorem sm_tmp_eq (h : FullHdr) (tmpL lvl sh : List (BitVec 32)) (R0 : Mem 64 → Prop) :
    smMem h tmpL lvl sh R0 =
      (array (t := i32) h.tmp_lits tmpL ⋆
        (array (t := i32) h.level lvl ⋆ (array (t := i32) h.wsort sh ⋆ R0))) := by
  dsimp only [smMem]; rw [sep_assoc, sep_assoc]

private theorem sm_lvl_eq (h : FullHdr) (tmpL lvl sh : List (BitVec 32)) (R0 : Mem 64 → Prop) :
    smMem h tmpL lvl sh R0 =
      (array (t := i32) h.level lvl ⋆
        (array (t := i32) h.tmp_lits tmpL ⋆ (array (t := i32) h.wsort sh ⋆ R0))) := by
  dsimp only [smMem]
  rw [sep_comm (array (t := i32) h.tmp_lits tmpL), sep_assoc, sep_assoc]

private theorem sm_wsort_eq (h : FullHdr) (tmpL lvl sh : List (BitVec 32)) (R0 : Mem 64 → Prop) :
    smMem h tmpL lvl sh R0 =
      (array (t := i32) h.wsort sh ⋆
        ((array (t := i32) h.tmp_lits tmpL ⋆ array (t := i32) h.level lvl) ⋆ R0)) := by
  dsimp only [smMem]
  rw [sep_comm (array (t := i32) h.tmp_lits tmpL ⋆ array (t := i32) h.level lvl), sep_assoc]

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem sm_ult {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m)
    (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem sm_ule32 {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m)
    (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i32 .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem sm_shl1 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s1 =>
      .let_ (Op.mk (.shl i64) (.var x, .var s1.1, ())) k) m :=
  head_wp_sext_lit (by decide) (by decide : (1#32).signExtend 64 = 1#64) <|
    head_wp_shl_imm rfl (by decide : (1#64).toNat % 64 = 1) hk

private theorem sm_copy_wsort_to_tmp {h : FullHdr} {tmpL lvl sh : List (BitVec 32)}
    {R0 : Mem 64 → Prop} {idx : BitVec 64} {k : Expr Val Cont rs}
    (ht : idx.toNat < tmpL.length) (hs : idx.toNat < sh.length)
    (hm : smMem h tmpL lvl sh R0 m)
    (hk : ∀ m', smMem h (tmpL.set idx.toNat (sh[idx.toNat]'hs)) lvl sh R0 m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun h1 =>
      .let_ (Op.mk (.add i64) (.var h.tmp_lits, .var h1.1, ())) fun h2 =>
      .let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun h3 =>
      .let_ (Op.mk (.add i64) (.var h.wsort, .var h3.1, ())) fun h4 =>
      .load i32 (.var h4.1) fun v =>
      .store (t := i32) (.var v) (.var h2.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (sm_addr4 rfl) hs (sm_wsort_eq h tmpL lvl sh R0 ▸ hm) <|
    wp_store_array (t := i32) (by decide) (sm_addr4 rfl) ht (sm_tmp_eq h tmpL lvl sh R0 ▸ hm)
      fun m' hm' => hk m' ((sm_tmp_eq h _ lvl sh R0).symm ▸ hm')

private theorem sm_copy_tmp_to_wsort {h : FullHdr} {tmpL lvl sh : List (BitVec 32)}
    {R0 : Mem 64 → Prop} {dst src : BitVec 64} {k : Expr Val Cont rs}
    (ht : src.toNat < tmpL.length) (hs : dst.toNat < sh.length)
    (hm : smMem h tmpL lvl sh R0 m)
    (hk : ∀ m', smMem h tmpL lvl (sh.set dst.toNat (tmpL[src.toNat]'ht)) R0 m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var dst, .imm 4, ())) fun g1 =>
      .let_ (Op.mk (.add i64) (.var h.wsort, .var g1.1, ())) fun g2 =>
      .let_ (Op.mk (.mul i64) (.var src, .imm 4, ())) fun g3 =>
      .let_ (Op.mk (.add i64) (.var h.tmp_lits, .var g3.1, ())) fun g4 =>
      .load i32 (.var g4.1) fun v =>
      .store (t := i32) (.var v) (.var g2.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (sm_addr4 rfl) ht (sm_tmp_eq h tmpL lvl sh R0 ▸ hm) <|
    wp_store_array (t := i32) (by decide) (sm_addr4 rfl) hs (sm_wsort_eq h tmpL lvl sh R0 ▸ hm)
      fun m' hm' => hk m' ((sm_wsort_eq h tmpL lvl _ R0).symm ▸ hm')

private theorem sm_ld_tmp_lvl {h : FullHdr} {tmpL lvl sh : List (BitVec 32)}
    {R0 : Mem 64 → Prop} {idx : BitVec 64} {k : Val i32 → Expr Val Cont rs}
    (ht : idx.toNat < tmpL.length) (hl : (tmpL[idx.toNat]'ht).toNat / 2 < lvl.length)
    (hm : smMem h tmpL lvl sh R0 m)
    (hk : wp Γ Q X (k (lvl[(tmpL[idx.toNat]'ht).toNat / 2]'hl)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun l1 =>
      .let_ (Op.mk (.add i64) (.var h.tmp_lits, .var l1.1, ())) fun l2 =>
      .load i32 (.var l2.1) fun va =>
      .let_ (Op.mk (.zext 32 64) (.var va, ())) fun l3 =>
      .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun l4 =>
      .let_ (Op.mk (.lshr i64) (.var l3.1, .var l4.1, ())) fun l5 =>
      .let_ (Op.mk (.mul i64) (.var l5.1, .imm 4, ())) fun l6 =>
      .let_ (Op.mk (.add i64) (.var h.level, .var l6.1, ())) fun l7 =>
      .load i32 (.var l7.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (sm_addr4 rfl) ht (sm_tmp_eq h tmpL lvl sh R0 ▸ hm) <|
    head_wp_zext rfl (by decide) <|
    head_wp_sext_lit (by decide) (by decide : (1#32).signExtend 64 = 1#64) <|
    head_wp_lshr_imm rfl (by decide : (1#64).toNat % 64 = 1) <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (sm_addr4 (sm_z64_shr1 _)) hl
      (sm_lvl_eq h tmpL lvl sh R0 ▸ hm) hk

private theorem sm_addV {va vb : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (va + vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var va, .var vb, ())) k) m :=
  head_wp_add rfl rfl hk

private theorem sm_add1 {va : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (va + 1#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var va, .imm 1, ())) k) m :=
  head_wp_add rfl rfl hk

private theorem sm_loop {ts : List Ty}
    {body : Tup Cont [ts] → Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop) (μ : Tup Val ts → Nat)
    (hEnt : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') → wp Γ Q X (entry (J, ())) m)
    (hBody : ∀ (J : Cont ts) xs m', Inv xs m' →
      (∀ ys m'', μ ys < μ xs → Inv ys m'' → J ys m'') →
      wp Γ Q X (body (J, ()) xs) m') :
    wp Γ Q X (.group (sig := [ts]) (fun J => .cons (body J) .nil) entry) m :=
  wp_loop_group (fun n xs m' => μ xs = n ∧ Inv xs m')
    (fun J _ xs m' ih h =>
      hBody J xs m' h.2 fun ys m'' hlt hI => ih (μ ys) ys m'' (h.1 ▸ hlt) ⟨rfl, hI⟩)
    (fun J hJ => hEnt J fun xs m' hI => hJ (μ xs) xs m' ⟨rfl, hI⟩)

private theorem sm_join {ts : List Ty}
    {body : Tup Cont [ts] → Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Mem 64 → Prop)
    (hBody : ∀ (J : Cont ts) xs m', P xs m' → wp Γ Q X (body (J, ()) xs) m')
    (hEnt : ∀ J : Cont ts, (∀ xs m', P xs m' → J xs m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun J => .cons (body J) .nil) entry) m :=
  wp_join_group P hBody hEnt

end HeadKit

public noncomputable abbrev sortCopyBackExpr {Val : Ty → Type} {Cont : List Ty → Type}
    (lo hi pTmp pWsort : Val i64) (JL : Cont [i64]) : Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun JC =>
    .cons (fun xc =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var xc.1, Arg.var hi, ())) fun c5 =>
      .jnz (Arg.var c5.1)
        (.let_ (Op.mk (.mul i64) (Arg.var xc.1, Arg.imm 4, ())) fun h1 =>
        .let_ (Op.mk (.add i64) (Arg.var pTmp, Arg.var h1.1, ())) fun h2 =>
        .let_ (Op.mk (.mul i64) (Arg.var xc.1, Arg.imm 4, ())) fun h3 =>
        .let_ (Op.mk (.add i64) (Arg.var pWsort, Arg.var h3.1, ())) fun h4 =>
        .load i32 (Arg.var h4.1) fun v2 =>
        .store (t := i32) (Arg.var v2) (Arg.var h2.1) (
          .let_ (Op.mk (.add i64) (Arg.var xc.1, Arg.imm 1, ())) fun h5 =>
          .jump JC.1 (Arg.var h5.1, ())))
        (.jump JL (Arg.var hi, ())))
    .nil)
    (fun J => .jump J.1 (Arg.var lo, ()))

public noncomputable abbrev sortTail1Expr {Val : Ty → Type} {Cont : List Ty → Type}
    (i1 dst lo hi pTmp pWsort : Val i64) (JL : Cont [i64]) : Expr Val Cont [] :=
  .group (sig := [[i64, i64]]) (fun JT1 =>
    .cons (fun t1 =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var t1.1, Arg.var hi, ())) fun c4 =>
      .jnz (Arg.var c4.1)
        (.let_ (Op.mk (.mul i64) (Arg.var t1.2.1, Arg.imm 4, ())) fun g1 =>
        .let_ (Op.mk (.add i64) (Arg.var pWsort, Arg.var g1.1, ())) fun g2 =>
        .let_ (Op.mk (.mul i64) (Arg.var t1.1, Arg.imm 4, ())) fun g3 =>
        .let_ (Op.mk (.add i64) (Arg.var pTmp, Arg.var g3.1, ())) fun g4 =>
        .load i32 (Arg.var g4.1) fun v1 =>
        .store (t := i32) (Arg.var v1) (Arg.var g2.1) (
          .let_ (Op.mk (.add i64) (Arg.var t1.1, Arg.imm 1, ())) fun g5 =>
          .let_ (Op.mk (.add i64) (Arg.var t1.2.1, Arg.imm 1, ())) fun g6 =>
          .jump JT1.1 (Arg.var g5.1, Arg.var g6.1, ())))
        (sortCopyBackExpr lo hi pTmp pWsort JL))
    .nil)
    (fun J => .jump J.1 (Arg.var i1, Arg.var dst, ()))

public noncomputable abbrev sortTail0Expr {Val : Ty → Type} {Cont : List Ty → Type}
    (i0 i1 dst lo mid hi pTmp pWsort : Val i64) (JL : Cont [i64]) : Expr Val Cont [] :=
  .group (sig := [[i64, i64]]) (fun JT0 =>
    .cons (fun t0 =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var t0.1, Arg.var mid, ())) fun c3 =>
      .jnz (Arg.var c3.1)
        (.let_ (Op.mk (.mul i64) (Arg.var t0.2.1, Arg.imm 4, ())) fun f1 =>
        .let_ (Op.mk (.add i64) (Arg.var pWsort, Arg.var f1.1, ())) fun f2 =>
        .let_ (Op.mk (.mul i64) (Arg.var t0.1, Arg.imm 4, ())) fun f3 =>
        .let_ (Op.mk (.add i64) (Arg.var pTmp, Arg.var f3.1, ())) fun f4 =>
        .load i32 (Arg.var f4.1) fun v0 =>
        .store (t := i32) (Arg.var v0) (Arg.var f2.1) (
          .let_ (Op.mk (.add i64) (Arg.var t0.1, Arg.imm 1, ())) fun f5 =>
          .let_ (Op.mk (.add i64) (Arg.var t0.2.1, Arg.imm 1, ())) fun f6 =>
          .jump JT0.1 (Arg.var f5.1, Arg.var f6.1, ())))
        (sortTail1Expr i1 t0.2.1 lo hi pTmp pWsort JL))
    .nil)
    (fun J => .jump J.1 (Arg.var i0, Arg.var dst, ()))

public noncomputable abbrev sortMergeExpr {Val : Ty → Type} {Cont : List Ty → Type}
    (lo mid hi pTmp pLvl pWsort : Val i64) (JL : Cont [i64]) : Expr Val Cont [] :=
  .group (sig := [[i64, i64, i64]]) (fun JM =>
    .cons (fun xm =>
      .group (sig := [[]]) (fun _ =>
        .cons (fun _ => sortTail0Expr xm.1 xm.2.1 xm.2.2.1 lo mid hi pTmp pWsort JL) .nil)
        (fun JA =>
          .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var xm.1, Arg.var mid, ())) fun c6 =>
          .jnz (Arg.var c6.1)
            (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var xm.2.1, Arg.var hi, ())) fun c7 =>
            .jnz (Arg.var c7.1)
              (.group (sig := [[i64, i64]]) (fun _ =>
                .cons (fun xu =>
                  .let_ (Op.mk (.add i64) (Arg.var xm.2.2.1, Arg.imm 1, ())) fun k1 =>
                  .jump JM.1 (Arg.var xu.1, Arg.var xu.2.1, Arg.var k1.1, ()))
                .nil)
                (fun JU =>
                  .let_ (Op.mk (.mul i64) (Arg.var xm.1, Arg.imm 4, ())) fun l1 =>
                  .let_ (Op.mk (.add i64) (Arg.var pTmp, Arg.var l1.1, ())) fun l2 =>
                  .load i32 (Arg.var l2.1) fun va =>
                  .let_ (Op.mk (.zext 32 64) (Arg.var va, ())) fun l3 =>
                  .let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun l4 =>
                  .let_ (Op.mk (.lshr i64) (Arg.var l3.1, Arg.var l4.1, ())) fun l5 =>
                  .let_ (Op.mk (.mul i64) (Arg.var l5.1, Arg.imm 4, ())) fun l6 =>
                  .let_ (Op.mk (.add i64) (Arg.var pLvl, Arg.var l6.1, ())) fun l7 =>
                  .load i32 (Arg.var l7.1) fun vla =>
                  .let_ (Op.mk (.mul i64) (Arg.var xm.2.1, Arg.imm 4, ())) fun m1 =>
                  .let_ (Op.mk (.add i64) (Arg.var pTmp, Arg.var m1.1, ())) fun m2 =>
                  .load i32 (Arg.var m2.1) fun vb =>
                  .let_ (Op.mk (.zext 32 64) (Arg.var vb, ())) fun m3 =>
                  .let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun m4 =>
                  .let_ (Op.mk (.lshr i64) (Arg.var m3.1, Arg.var m4.1, ())) fun m5 =>
                  .let_ (Op.mk (.mul i64) (Arg.var m5.1, Arg.imm 4, ())) fun m6 =>
                  .let_ (Op.mk (.add i64) (Arg.var pLvl, Arg.var m6.1, ())) fun m7 =>
                  .load i32 (Arg.var m7.1) fun vlb =>
                  .let_ (Op.mk (.cmp .ule i32 .bool rfl) (Arg.var vla, Arg.var vlb, ())) fun c8 =>
                  .jnz (Arg.var c8.1)
                    (.let_ (Op.mk (.mul i64) (Arg.var xm.2.2.1, Arg.imm 4, ())) fun n1 =>
                    .let_ (Op.mk (.add i64) (Arg.var pWsort, Arg.var n1.1, ())) fun n2 =>
                    .let_ (Op.mk (.mul i64) (Arg.var xm.1, Arg.imm 4, ())) fun n3 =>
                    .let_ (Op.mk (.add i64) (Arg.var pTmp, Arg.var n3.1, ())) fun n4 =>
                    .load i32 (Arg.var n4.1) fun vc =>
                    .store (t := i32) (Arg.var vc) (Arg.var n2.1) (
                      .let_ (Op.mk (.add i64) (Arg.var xm.1, Arg.imm 1, ())) fun n5 =>
                      .jump JU.1 (Arg.var n5.1, Arg.var xm.2.1, ())))
                    (.let_ (Op.mk (.mul i64) (Arg.var xm.2.2.1, Arg.imm 4, ())) fun o1 =>
                    .let_ (Op.mk (.add i64) (Arg.var pWsort, Arg.var o1.1, ())) fun o2 =>
                    .let_ (Op.mk (.mul i64) (Arg.var xm.2.1, Arg.imm 4, ())) fun o3 =>
                    .let_ (Op.mk (.add i64) (Arg.var pTmp, Arg.var o3.1, ())) fun o4 =>
                    .load i32 (Arg.var o4.1) fun vd =>
                    .store (t := i32) (Arg.var vd) (Arg.var o2.1) (
                      .let_ (Op.mk (.add i64) (Arg.var xm.2.1, Arg.imm 1, ())) fun o5 =>
                      .jump JU.1 (Arg.var xm.1, Arg.var o5.1, ())))))
              (.jump JA.1 ()))
            (.jump JA.1 ())))
    .nil)
    (fun J => .jump J.1 (Arg.var lo, Arg.var mid, Arg.var lo, ()))

public noncomputable abbrev sortPassExpr {Val : Ty → Type} {Cont : List Ty → Type}
    (xw n64 pTmp pLvl pWsort : Val i64) (JW : Cont [i64]) : Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun JL =>
    .cons (fun xlo =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var xlo.1, Arg.var n64, ())) fun c2 =>
      .jnz (Arg.var c2.1)
        (.group (sig := [[i64]]) (fun _ =>
          .cons (fun xmid =>
            .group (sig := [[i64]]) (fun _ =>
              .cons (fun xhi => sortMergeExpr xlo.1 xmid.1 xhi.1 pTmp pLvl pWsort JL.1) .nil)
              (fun J =>
                .let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun q1 =>
                .let_ (Op.mk (.shl i64) (Arg.var xw, Arg.var q1.1, ())) fun q2 =>
                .let_ (Op.mk (.add i64) (Arg.var xlo.1, Arg.var q2.1, ())) fun q3 =>
                .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var q3.1, Arg.var n64, ())) fun c9 =>
                .jnz (Arg.var c9.1)
                  (.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun q4 =>
                  .let_ (Op.mk (.shl i64) (Arg.var xw, Arg.var q4.1, ())) fun q5 =>
                  .let_ (Op.mk (.add i64) (Arg.var xlo.1, Arg.var q5.1, ())) fun q6 =>
                  .jump J.1 (Arg.var q6.1, ()))
                  (.jump J.1 (Arg.var n64, ()))))
          .nil)
          (fun J =>
            .let_ (Op.mk (.add i64) (Arg.var xlo.1, Arg.var xw, ())) fun r1 =>
            .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var r1.1, Arg.var n64, ())) fun c10 =>
            .jnz (Arg.var c10.1)
              (.let_ (Op.mk (.add i64) (Arg.var xlo.1, Arg.var xw, ())) fun r2 =>
              .jump J.1 (Arg.var r2.1, ()))
              (.jump J.1 (Arg.var n64, ()))))
        (.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun s1 =>
        .let_ (Op.mk (.shl i64) (Arg.var xw, Arg.var s1.1, ())) fun s2 =>
        .jump JW (Arg.var s2.1, ())))
    .nil)
    (fun J => .jump J.1 (Arg.imm 1, ()))

public noncomputable abbrev sortSortMergeExpr {Val : Ty → Type} {Cont : List Ty → Type}
    (n64 nm1 pTmp pLvl pWsort : Val i64) : Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun JW =>
    .cons (fun xw =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var xw.1, Arg.var nm1, ())) fun c1 =>
      .jnz (Arg.var c1.1) (sortPassExpr xw.1 n64 pTmp pLvl pWsort JW.1) (.ret ()))
    .nil)
    (fun J => .jump J.1 (Arg.imm 1, ()))

private theorem sort_copyback_wp (Γ : Env) (h : FullHdr)
    (tmpL lvl sh : List (BitVec 32)) (R0 : Mem 64 → Prop) (m0 : Mem 64)
    (Q : Post []) (X : XPost) (xlo xhi : BitVec 64) (JL : Cont [i64])
    (hlo : xlo.toNat ≤ xhi.toNat)
    (htl_len : xhi.toNat ≤ tmpL.length) (hsh_len : xhi.toNat ≤ sh.length)
    (hm0 : smMem h tmpL lvl sh R0 m0)
    (hJL : ∀ tmpC mC, tmpC.length = tmpL.length →
      (∀ q, (q < xlo.toNat ∨ xhi.toNat ≤ q) → tmpC[q]? = tmpL[q]?) →
      m7Slice tmpC xlo.toNat xhi.toNat = m7Slice sh xlo.toNat xhi.toNat →
      smMem h tmpC lvl sh R0 mC → JL (xhi, ()) mC) :
    wp Γ Q X (sortCopyBackExpr xlo xhi h.tmp_lits h.wsort JL) m0 := by
  refine sm_loop (ts := [i64])
    (fun xs mC => ∃ tmpC, CopyBackInv tmpL tmpC sh xlo.toNat xhi.toNat xs.1.toNat ∧
      smMem h tmpC lvl sh R0 mC)
    (fun xs => xhi.toNat - xs.1.toNat)
    (fun _ hLoop => head_wp_jump rfl rfl (hLoop _ _ ⟨tmpL, copyBackInv_init tmpL sh hlo, hm0⟩))
    ?_
  rintro _ ⟨cp, ⟨⟩⟩ mC ⟨tmpC, hB, hmC⟩ hLoop
  refine sm_ult (fun hlt => ?_) (fun hge => ?_)
  · have htc : cp.toNat < tmpC.length := hB.tmp_len.symm ▸ Nat.lt_of_lt_of_le hlt htl_len
    have hsc : cp.toNat < sh.length := Nat.lt_of_lt_of_le hlt hsh_len
    refine sm_copy_wsort_to_tmp htc hsc hmC fun m' hm' => sm_add1 <|
      head_wp_jump rfl rfl (hLoop _ _ (sm_sub_add1 hlt)
        ⟨_, sm_add1_toNat hlt ▸ copyBackInv_step hB hlt htc hsc, hm'⟩)
  · have hcp_eq : cp.toNat = xhi.toNat := Nat.le_antisymm hB.cp_le hge
    exact head_wp_jump rfl rfl (hJL tmpC mC hB.tmp_len hB.out
      (copyBackInv_final (hcp_eq ▸ hB) (hB.tmp_len.symm ▸ htl_len) hsh_len) hmC)

private theorem sort_tail1_wp (Γ : Env) (h : FullHdr)
    (tmpL lvl sh0 : List (BitVec 32)) (R0 : Mem 64 → Prop) (m0 : Mem 64)
    (Q : Post []) (X : XPost) (xi1 xdst xlo xmid xhi : BitVec 64) (JL : Cont [i64])
    {i0 : Nat} (hlo : xlo.toNat ≤ xmid.toNat) (hmid : xmid.toNat ≤ xhi.toNat)
    (hinv0 : s7MInv lvl tmpL sh0 xlo.toNat xmid.toNat xhi.toNat i0 xi1.toNat xdst.toNat)
    (hi0_eq : i0 = xmid.toNat)
    (hr0 : ∀ a b, xlo.toNat ≤ a → a ≤ b → b < xmid.toNat →
      sortLvlAt lvl tmpL a ≤ sortLvlAt lvl tmpL b)
    (hr1 : ∀ a b, xmid.toNat ≤ a → a ≤ b → b < xhi.toNat →
      sortLvlAt lvl tmpL a ≤ sortLvlAt lvl tmpL b)
    (htl_len : xhi.toNat ≤ tmpL.length) (hsh_len : xhi.toNat ≤ sh0.length)
    (hm0 : smMem h tmpL lvl sh0 R0 m0)
    (hJL : ∀ tmpC shC mC, tmpC.length = tmpL.length → shC.length = sh0.length →
      (∀ q, (q < xlo.toNat ∨ xhi.toNat ≤ q) → tmpC[q]? = tmpL[q]?) →
      (m7Slice tmpC xlo.toNat xhi.toNat).Perm (m7Slice tmpL xlo.toNat xhi.toNat) →
      (∀ a b, xlo.toNat ≤ a → a ≤ b → b < xhi.toNat →
        sortLvlAt lvl tmpC a ≤ sortLvlAt lvl tmpC b) →
      smMem h tmpC lvl shC R0 mC → JL (xhi, ()) mC) :
    wp Γ Q X (sortTail1Expr xi1 xdst xlo xhi h.tmp_lits h.wsort JL) m0 := by
  refine sm_loop (ts := [i64, i64])
    (fun xs m1 => ∃ sh1,
      s7MInv lvl tmpL sh1 xlo.toNat xmid.toNat xhi.toNat xmid.toNat xs.1.toNat xs.2.1.toNat ∧
      sh1.length = sh0.length ∧ smMem h tmpL lvl sh1 R0 m1)
    (fun xs => xhi.toNat - xs.1.toNat)
    (fun _ hLoop => head_wp_jump rfl rfl (hLoop _ _ ⟨sh0, hi0_eq ▸ hinv0, rfl, hm0⟩))
    ?_
  rintro _ ⟨k1, dst, ⟨⟩⟩ m1 ⟨sh1, hM, hlen1, hm1⟩ hLoop
  refine sm_ult (fun hlt => ?_) (fun hge => ?_)
  · have hdst_lt : dst.toNat < xhi.toNat :=
      sm_dst_lt_of_i1 (Nat.le_refl _) hM.2.2.1 hM.2.2.2.2.1 hlt
    have hkt : k1.toNat < tmpL.length := Nat.lt_of_lt_of_le hlt htl_len
    have hds : dst.toNat < sh1.length := hlen1.symm ▸ Nat.lt_of_lt_of_le hdst_lt hsh_len
    have hst := s7MInv_step1 hM hlt htl_len (hlen1.symm ▸ hsh_len)
      (List.getElem?_eq_getElem hkt) hr0 hr1 (fun h0 => absurd h0 (Nat.lt_irrefl _))
    refine sm_copy_tmp_to_wsort hkt hds hm1 fun m' hm' => sm_add1 <| sm_add1 <|
      head_wp_jump rfl rfl (hLoop _ _ (sm_sub_add1 hlt)
        ⟨_, sm_add1_toNat hlt ▸ sm_add1_toNat hdst_lt ▸ hst, List.length_set.trans hlen1, hm'⟩)
  · have hk1_eq : k1.toNat = xhi.toNat := Nat.le_antisymm hM.2.2.2.1 hge
    have hfin := s7MInv_final (hk1_eq ▸ hM) htl_len
    have hsh1 : xhi.toNat ≤ sh1.length := hlen1.symm ▸ hsh_len
    refine sort_copyback_wp Γ h tmpL lvl sh1 R0 m1 Q X xlo xhi JL
      (Nat.le_trans hlo hmid) htl_len hsh1 hm1 fun tmpC mC htc hout hperm hmC => ?_
    have hsort' : ∀ a b, xlo.toNat ≤ a → a ≤ b → b < xhi.toNat →
        sortLvlAt lvl tmpC a ≤ sortLvlAt lvl tmpC b := by
      intro a b ha hab hb
      have hka := sortLvlAt_of_eq (lvl := lvl) (sm_slice_eq_at hperm
        ha (Nat.lt_of_le_of_lt hab hb) (htc.symm ▸ htl_len) hsh1)
      have hkb := sortLvlAt_of_eq (lvl := lvl) (sm_slice_eq_at hperm
        (Nat.le_trans ha hab) hb (htc.symm ▸ htl_len) hsh1)
      rw [hka, hkb]; exact hfin.2.2 a b ha hab hb
    exact hJL tmpC sh1 mC htc hlen1 hout (hperm ▸ hfin.2.1) hsort' hmC

private theorem sort_tail0_wp (Γ : Env) (h : FullHdr)
    (tmpL lvl sh0 : List (BitVec 32)) (R0 : Mem 64 → Prop) (m0 : Mem 64)
    (Q : Post []) (X : XPost) (xi0 xi1 xdst xlo xmid xhi : BitVec 64) (JL : Cont [i64])
    (hlo : xlo.toNat ≤ xmid.toNat) (hmid : xmid.toNat ≤ xhi.toNat)
    (hinv0 : s7MInv lvl tmpL sh0 xlo.toNat xmid.toNat xhi.toNat xi0.toNat xi1.toNat xdst.toNat)
    (hor0 : xi0.toNat = xmid.toNat ∨ xi1.toNat = xhi.toNat)
    (hr0 : ∀ a b, xlo.toNat ≤ a → a ≤ b → b < xmid.toNat →
      sortLvlAt lvl tmpL a ≤ sortLvlAt lvl tmpL b)
    (hr1 : ∀ a b, xmid.toNat ≤ a → a ≤ b → b < xhi.toNat →
      sortLvlAt lvl tmpL a ≤ sortLvlAt lvl tmpL b)
    (htl_len : xhi.toNat ≤ tmpL.length) (hsh_len : xhi.toNat ≤ sh0.length)
    (hm0 : smMem h tmpL lvl sh0 R0 m0)
    (hJL : ∀ tmpC shC mC, tmpC.length = tmpL.length → shC.length = sh0.length →
      (∀ q, (q < xlo.toNat ∨ xhi.toNat ≤ q) → tmpC[q]? = tmpL[q]?) →
      (m7Slice tmpC xlo.toNat xhi.toNat).Perm (m7Slice tmpL xlo.toNat xhi.toNat) →
      (∀ a b, xlo.toNat ≤ a → a ≤ b → b < xhi.toNat →
        sortLvlAt lvl tmpC a ≤ sortLvlAt lvl tmpC b) →
      smMem h tmpC lvl shC R0 mC → JL (xhi, ()) mC) :
    wp Γ Q X (sortTail0Expr xi0 xi1 xdst xlo xmid xhi h.tmp_lits h.wsort JL) m0 := by
  refine sm_loop (ts := [i64, i64])
    (fun xs m1 => ∃ sh1,
      s7MInv lvl tmpL sh1 xlo.toNat xmid.toNat xhi.toNat xs.1.toNat xi1.toNat xs.2.1.toNat ∧
      sh1.length = sh0.length ∧ (xs.1.toNat = xmid.toNat ∨ xi1.toNat = xhi.toNat) ∧
      smMem h tmpL lvl sh1 R0 m1)
    (fun xs => xmid.toNat - xs.1.toNat)
    (fun _ hLoop => head_wp_jump rfl rfl (hLoop _ _ ⟨sh0, hinv0, rfl, hor0, hm0⟩))
    ?_
  rintro _ ⟨k0, dst, ⟨⟩⟩ m1 ⟨sh1, hM, hlen1, hor1, hm1⟩ hLoop
  refine sm_ult (fun hlt => ?_) (fun hge => ?_)
  · have hxi1 : xi1.toNat = xhi.toNat :=
      hor1.elim (fun heq => absurd hlt (heq ▸ Nat.lt_irrefl _)) id
    have hdst_lt : dst.toNat < xhi.toNat :=
      sm_dst_lt_of_i0 hM.2.2.1 hM.2.2.2.1 hM.2.2.2.2.1 hlt
    have hkt : k0.toNat < tmpL.length :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt hmid) htl_len
    have hds : dst.toNat < sh1.length := hlen1.symm ▸ Nat.lt_of_lt_of_le hdst_lt hsh_len
    have hst := s7MInv_step0 hM hlt htl_len (hlen1.symm ▸ hsh_len)
      (List.getElem?_eq_getElem hkt) hr0 hr1 (fun h1 => absurd h1 (hxi1 ▸ Nat.lt_irrefl _))
    refine sm_copy_tmp_to_wsort hkt hds hm1 fun m' hm' => sm_add1 <| sm_add1 <|
      head_wp_jump rfl rfl (hLoop _ _ (sm_sub_add1 hlt)
        ⟨_, sm_add1_toNat hlt ▸ sm_add1_toNat hdst_lt ▸ hst,
          List.length_set.trans hlen1, Or.inr hxi1, hm'⟩)
  · exact sort_tail1_wp Γ h tmpL lvl sh1 R0 m1 Q X xi1 dst xlo xmid xhi JL hlo hmid
      hM (Nat.le_antisymm hM.2.1 hge) hr0 hr1 htl_len (hlen1.symm ▸ hsh_len) hm1
      fun tmpC shC mC htc hsc hout hp hs hmC =>
      hJL tmpC shC mC htc (hsc.trans hlen1) hout hp hs hmC

private theorem sort_merge_pair_wp (Γ : Env) (h : FullHdr) (tmp lvl : List (BitVec 32))
    (tmpL sh0 : List (BitVec 32)) (R0 : Mem 64 → Prop) (m0 : Mem 64)
    (Q : Post []) (X : XPost) (xlo xmid xhi : BitVec 64) (JL : Cont [i64])
    (htlen_le : h.tmp_len.toNat ≤ h.max_vars.toNat)
    (htmp_len : h.max_vars.toNat ≤ tmp.length) (hlvl_len : h.max_vars.toNat ≤ lvl.length)
    (hlits_lt : ∀ k, 1 ≤ k → k < h.tmp_len.toNat → (tmp[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat)
    (hlo1 : 1 ≤ xlo.toNat) (hlo : xlo.toNat ≤ xmid.toNat) (hmid : xmid.toNat ≤ xhi.toNat)
    (hhi : xhi.toNat ≤ h.tmp_len.toNat)
    (htl_len : tmpL.length = tmp.length) (hsh_len : xhi.toNat ≤ sh0.length)
    (hpermL : (m7Slice tmpL 1 h.tmp_len.toNat).Perm (m7Slice tmp 1 h.tmp_len.toNat))
    (hr0 : ∀ a b, xlo.toNat ≤ a → a ≤ b → b < xmid.toNat →
      sortLvlAt lvl tmpL a ≤ sortLvlAt lvl tmpL b)
    (hr1 : ∀ a b, xmid.toNat ≤ a → a ≤ b → b < xhi.toNat →
      sortLvlAt lvl tmpL a ≤ sortLvlAt lvl tmpL b)
    (hm0 : smMem h tmpL lvl sh0 R0 m0)
    (hJL : ∀ tmpC shC mC, tmpC.length = tmp.length → shC.length = sh0.length →
      (∀ q, (q < xlo.toNat ∨ xhi.toNat ≤ q) → tmpC[q]? = tmpL[q]?) →
      (m7Slice tmpC xlo.toNat xhi.toNat).Perm (m7Slice tmpL xlo.toNat xhi.toNat) →
      (∀ a b, xlo.toNat ≤ a → a ≤ b → b < xhi.toNat →
        sortLvlAt lvl tmpC a ≤ sortLvlAt lvl tmpC b) →
      smMem h tmpC lvl shC R0 mC → JL (xhi, ()) mC) :
    wp Γ Q X (sortMergeExpr xlo xmid xhi h.tmp_lits h.level h.wsort JL) m0 := by
  have hhi_tl : xhi.toNat ≤ tmpL.length :=
    htl_len.symm ▸ Nat.le_trans hhi (Nat.le_trans htlen_le htmp_len)
  refine sm_loop (ts := [i64, i64, i64])
    (fun xs mM => ∃ shM,
      s7MInv lvl tmpL shM xlo.toNat xmid.toNat xhi.toNat xs.1.toNat xs.2.1.toNat xs.2.2.1.toNat ∧
      shM.length = sh0.length ∧ smMem h tmpL lvl shM R0 mM)
    (fun xs => (xmid.toNat - xs.1.toNat) + (xhi.toNat - xs.2.1.toNat))
    (fun _ hLoop => head_wp_jump rfl rfl (hLoop _ _ ⟨sh0, s7MInv_init _ _ _ hlo hmid, rfl, hm0⟩))
    ?_
  rintro _ ⟨i0, i1, dst, ⟨⟩⟩ mM ⟨shM, hM, hlenM, hmM⟩ hLoop
  refine sm_join
    (fun _ m' => (i0.toNat = xmid.toNat ∨ i1.toNat = xhi.toNat) ∧ m' = mM)
    (fun _ _ m' ⟨hor, hm'⟩ => by
      subst hm'
      exact sort_tail0_wp Γ h tmpL lvl shM R0 m' Q X i0 i1 dst xlo xmid xhi JL hlo hmid
        hM hor hr0 hr1 hhi_tl (hlenM.symm ▸ hsh_len) hmM
        fun tmpC shC mC htc hsc hout hp hs hmC =>
        hJL tmpC shC mC (htc.trans htl_len) (hsc.trans hlenM) hout hp hs hmC)
    fun _ hExitA => ?_
  refine sm_ult (fun hi0_lt => ?_)
    (fun hge => head_wp_jump rfl rfl (hExitA () mM ⟨Or.inl (Nat.le_antisymm hM.2.1 hge), rfl⟩))
  refine sm_ult (fun hi1_lt => ?_)
    (fun hge => head_wp_jump rfl rfl
      (hExitA () mM ⟨Or.inr (Nat.le_antisymm hM.2.2.2.1 hge), rfl⟩))
  have hdst_lt : dst.toNat < xhi.toNat :=
    sm_dst_lt_of_i0 hM.2.2.1 hM.2.2.2.1 hM.2.2.2.2.1 hi0_lt
  refine sm_join
    (fun xu mU => ∃ shU,
      s7MInv lvl tmpL shU xlo.toNat xmid.toNat xhi.toNat xu.1.toNat xu.2.1.toNat (dst.toNat + 1) ∧
      shU.length = sh0.length ∧
      (xmid.toNat - xu.1.toNat) + (xhi.toNat - xu.2.1.toNat) <
        (xmid.toNat - i0.toNat) + (xhi.toNat - i1.toNat) ∧
      smMem h tmpL lvl shU R0 mU)
    (fun _ _ mU ⟨shU, hMU, hlenU, hmeas, hmU⟩ => sm_add1 <| head_wp_jump rfl rfl
      (hLoop _ _ hmeas ⟨shU, sm_add1_toNat hdst_lt ▸ hMU, hlenU, hmU⟩))
    fun _ hExitU => ?_
  have hi0_hi : i0.toNat < xhi.toNat := Nat.lt_of_lt_of_le hi0_lt hmid
  have hi0_tl : i0.toNat < tmpL.length := Nat.lt_of_lt_of_le hi0_hi hhi_tl
  have hi1_tl : i1.toNat < tmpL.length := Nat.lt_of_lt_of_le hi1_lt hhi_tl
  have hds : dst.toNat < shM.length := hlenM.symm ▸ Nat.lt_of_lt_of_le hdst_lt hsh_len
  have hlvl0 := sm_perm_div2_lt htlen_le htmp_len htl_len hlvl_len hlits_lt hpermL
    (Nat.le_trans hlo1 hM.1) (Nat.lt_of_lt_of_le hi0_hi hhi) hi0_tl
  have hlvl1 := sm_perm_div2_lt htlen_le htmp_len htl_len hlvl_len hlits_lt hpermL
    (Nat.le_trans (Nat.le_trans hlo1 hlo) hM.2.2.1) (Nat.lt_of_lt_of_le hi1_lt hhi) hi1_tl
  refine sm_ld_tmp_lvl hi0_tl hlvl0 hmM <| sm_ld_tmp_lvl hi1_tl hlvl1 hmM <|
    sm_ule32 (fun hle => ?_) (fun hlt => ?_)
  · rw [sm_sortLvlAt_eq hi0_tl hlvl0, sm_sortLvlAt_eq hi1_tl hlvl1] at hle
    have hst := s7MInv_step0 hM hi0_lt hhi_tl (hlenM.symm ▸ hsh_len)
      (List.getElem?_eq_getElem hi0_tl) hr0 hr1 (fun _ => hle)
    refine sm_copy_tmp_to_wsort hi0_tl hds hmM fun m' hm' => sm_add1 <|
      head_wp_jump rfl rfl (hExitU _ m'
        ⟨_, sm_add1_toNat hi0_lt ▸ hst, List.length_set.trans hlenM,
          Nat.add_lt_add_right (sm_sub_add1 hi0_lt) _, hm'⟩)
  · rw [sm_sortLvlAt_eq hi0_tl hlvl0, sm_sortLvlAt_eq hi1_tl hlvl1] at hlt
    have hst := s7MInv_step1 hM hi1_lt hhi_tl (hlenM.symm ▸ hsh_len)
      (List.getElem?_eq_getElem hi1_tl) hr0 hr1 (fun _ => Nat.le_of_lt hlt)
    refine sm_copy_tmp_to_wsort hi1_tl hds hmM fun m' hm' => sm_add1 <|
      head_wp_jump rfl rfl (hExitU _ m'
        ⟨_, sm_add1_toNat hi1_lt ▸ hst, List.length_set.trans hlenM,
          Nat.add_lt_add_left (sm_sub_add1 hi1_lt) _, hm'⟩)

private theorem sort_pass_wp (Γ : Env) (h : FullHdr) (tmp lvl wsort : List (BitVec 32))
    (tmpW shW : List (BitVec 32)) (R0 : Mem 64 → Prop) (mW : Mem 64)
    (Q : Post []) (X : XPost) (xw : BitVec 64) (JW : Cont [i64]) {n w : Nat}
    (hpre : SortDeducedPre h tmp lvl wsort) (ht2 : 2 ≤ h.tmp_len.toNat)
    (hxw : xw = BitVec.ofNat 64 w) (hw1 : 1 ≤ w) (hwn : w < n) (hn_eq : n = h.tmp_len.toNat - 1)
    (hW : MergeOuterInv tmp lvl tmpW shW wsort.length h.tmp_len.toNat n w)
    (hmW : smMem h tmpW lvl shW R0 mW)
    (hJW : ∀ tmpW' shW' mW',
      MergeOuterInv tmp lvl tmpW' shW' wsort.length h.tmp_len.toNat n (2 * w) →
      smMem h tmpW' lvl shW' R0 mW' → JW (BitVec.ofNat 64 (2 * w), ()) mW') :
    wp Γ Q X (sortPassExpr xw h.tmp_len h.tmp_lits h.level h.wsort JW) mW := by
  subst hxw
  obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre
  have htlen32 : h.tmp_len.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt htlen_le hmv
  have hw_lt : w < h.tmp_len.toNat := Nat.lt_of_lt_of_le hwn (hn_eq ▸ Nat.sub_le _ 1)
  have hw32 : w < 2 ^ 32 := Nat.lt_trans hw_lt htlen32
  have h2w64 : 2 * w < 2 ^ 64 := sm_lt32_2mul hw32
  have hshl : BitVec.ofNat 64 w <<< (1 : Nat) = BitVec.ofNat 64 (2 * w) := sm_shl1_ofNat h2w64
  have ht_tmp : h.tmp_len.toNat ≤ tmp.length := Nat.le_trans htlen_le htmp_len
  have ht_ws : h.tmp_len.toNat ≤ wsort.length :=
    Nat.le_trans htlen_le (Nat.le_trans (Nat.two_mul _ ▸ Nat.le_add_right _ _) hwsort_len)
  refine sm_loop (ts := [i64])
    (fun xs mL => ∃ tmpL shL B,
      MergeLoInv tmp lvl tmpL shL wsort.length h.tmp_len.toNat w xs.1.toNat B ∧
      smMem h tmpL lvl shL R0 mL)
    (fun xs => h.tmp_len.toNat - xs.1.toNat)
    (fun _ hLoop => head_wp_jump rfl rfl
      (hLoop _ _ ⟨tmpW, shW, 0, mergeLoInv_init hW (Nat.le_trans (by decide) ht2), hmW⟩))
    ?_
  rintro JL ⟨xlo, ⟨⟩⟩ mL ⟨tmpL, shL, B, hL, hmL⟩ hLoop
  refine sm_ult (fun hlo_lt => ?_) (fun hlo_ge =>
    sm_shl1 <| head_wp_jump rfl (congrArg (·, ()) hshl)
      (hJW tmpL shL mL (mergeLoInv_exit hL hw1 hwn hlo_ge) hmL))
  have hxlo32 : xlo.toNat < 2 ^ 32 := Nat.lt_trans hlo_lt htlen32
  have hruns2 := s7_pass_runs (hL.lo_eq hlo_lt) hL.suf
  refine sm_join (fun xm m' =>
    xm.1 = BitVec.ofNat 64 (min (xlo.toNat + w) h.tmp_len.toNat) ∧ mL = m') ?_ ?_
  · rintro _ ⟨xmid, ⟨⟩⟩ m' ⟨hxmid, rfl⟩
    refine sm_join (fun xh m'' =>
      xh.1 = BitVec.ofNat 64 (min (xlo.toNat + 2 * w) h.tmp_len.toNat) ∧ mL = m'') ?_ ?_
    · rintro _ ⟨xhi, ⟨⟩⟩ m'' ⟨hxhi, rfl⟩
      dsimp only at hxmid hxhi
      have hxmid_nat : xmid.toNat = min (xlo.toNat + w) h.tmp_len.toNat := by
        rw [hxmid, sm_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
          (Nat.lt_trans htlen32 (by decide)))]
      have hxhi_nat : xhi.toNat = min (xlo.toNat + 2 * w) h.tmp_len.toNat := by
        rw [hxhi, sm_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
          (Nat.lt_trans htlen32 (by decide)))]
      have hlo_mid : xlo.toNat ≤ xmid.toNat :=
        hxmid_nat ▸ Nat.le_min.mpr ⟨Nat.le_add_right _ _, Nat.le_of_lt hlo_lt⟩
      have hmid_hi : xmid.toNat ≤ xhi.toNat := hxmid_nat ▸ hxhi_nat ▸ Nat.le_min.mpr
        ⟨Nat.le_trans (Nat.min_le_left _ _)
          (Nat.add_le_add_left (Nat.two_mul w ▸ Nat.le_add_right w w) _), Nat.min_le_right _ _⟩
      have hhi_le : xhi.toNat ≤ h.tmp_len.toNat := hxhi_nat ▸ Nat.min_le_right _ _
      refine sort_merge_pair_wp Γ h tmp lvl tmpL shL R0 mL Q X xlo xmid xhi JL
        htlen_le htmp_len hlvl_len hlits_lt hL.lo_ge1 hlo_mid hmid_hi hhi_le hL.tmp_len
        (hL.sh_len.symm ▸ Nat.le_trans hhi_le ht_ws) hL.perm
        (fun a b ha hab hb => hruns2.1 a b ha hab (hxmid_nat ▸ hb))
        (fun a b ha hab hb => hruns2.2 a b (hxmid_nat ▸ ha) hab (hxhi_nat ▸ hb)) hmL ?_
      intro tmpC shC mC htc hsc hout hperm hsort hmC
      have hL' : MergeLoInv tmp lvl tmpL shC wsort.length h.tmp_len.toNat w xlo.toNat B :=
        ⟨hL.tmp_len, hsc.trans hL.sh_len, hL.lo_ge1, hL.lo_eq, hL.lo_le, hL.perm,
          hL.head, hL.tail, hL.pre, hL.suf⟩
      have hstep := mergeLoInv_step hL' hw1 hlo_lt ht_tmp htc (hsc.trans hL.sh_len)
        (hxhi_nat ▸ hout) (hxhi_nat ▸ hperm) (hxhi_nat ▸ hsort)
      have hlt_xhi : xlo.toNat < xhi.toNat := hxhi_nat ▸ Nat.lt_min.mpr
        ⟨Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le hw1 (Nat.two_mul w ▸ Nat.le_add_right w w)),
          hlo_lt⟩
      exact hLoop (xhi, ()) mC (Nat.sub_lt_sub_left hlo_lt hlt_xhi)
        ⟨tmpC, shC, B + 1, hxhi_nat ▸ hstep, hmC⟩
    · intro _ hExitHi
      have hbd2 : xlo.toNat + 2 * w < 2 ^ 64 := sm_lt32_add2 hxlo32 hw32
      refine sm_shl1 <| sm_addV <| sm_ult (fun hlt => ?_) (fun hge => ?_)
      · rw [hshl, sm_add_ofNat_toNat hbd2] at hlt
        exact sm_shl1 <| sm_addV <| head_wp_jump rfl rfl
          (hExitHi _ mL ⟨by rw [hshl, Nat.min_eq_left (Nat.le_of_lt hlt)]; exact sm_add_ofNat h2w64,
            rfl⟩)
      · rw [hshl, sm_add_ofNat_toNat hbd2] at hge
        exact head_wp_jump rfl rfl
          (hExitHi _ mL ⟨by rw [Nat.min_eq_right hge]; exact sm_bv64_eq_ofNat h.tmp_len, rfl⟩)
  · intro _ hExitMid
    have hbd1 : xlo.toNat + w < 2 ^ 64 := sm_lt32_add1 hxlo32 hw32
    have hw64 : w < 2 ^ 64 := Nat.lt_trans hw32 (by decide)
    refine sm_addV <| sm_ult (fun hlt => ?_) (fun hge => ?_)
    · rw [sm_add_ofNat_toNat hbd1] at hlt
      exact sm_addV <| head_wp_jump rfl rfl
        (hExitMid _ mL ⟨by rw [Nat.min_eq_left (Nat.le_of_lt hlt)]; exact sm_add_ofNat hw64, rfl⟩)
    · rw [sm_add_ofNat_toNat hbd1] at hge
      exact head_wp_jump rfl rfl
        (hExitMid _ mL ⟨by rw [Nat.min_eq_right hge]; exact sm_bv64_eq_ofNat h.tmp_len, rfl⟩)

public theorem sort_sort_merge_wp (Γ : Env) (h : FullHdr) (tmp lvl wsort : List (BitVec 32))
    (sh0 : List (BitVec 32)) (R0 : Mem 64 → Prop) (m0 : Mem 64)
    (Q : Post []) (X : XPost)
    (hpre : SortDeducedPre h tmp lvl wsort) (hgt32 : ¬ h.tmp_len.toNat ≤ 32)
    (hsh_len : sh0.length = wsort.length)
    (hm0 : (array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.wsort sh0 ⋆ R0) m0)
    (hQ : ∀ tmp' wsort' m',
      SortDeducedPost h tmp lvl wsort tmp' wsort' →
      (array (t := i32) h.tmp_lits tmp' ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort wsort' ⋆ R0) m' →
      Q () m') :
    wp Γ Q X (sortSortMergeExpr h.tmp_len (h.tmp_len - 1#64) h.tmp_lits h.level h.wsort) m0 := by
  have hgt : 32 < h.tmp_len.toNat := Nat.lt_of_not_ge hgt32
  have htpos : 0 < h.tmp_len.toNat := Nat.lt_trans (by decide) hgt
  have ht2 : 2 ≤ h.tmp_len.toNat := Nat.le_trans (by decide) (Nat.le_of_lt hgt)
  have h1n : 1 < h.tmp_len.toNat - 1 := Nat.lt_sub_of_add_lt (Nat.lt_trans (by decide) hgt)
  have htl1 : (h.tmp_len - 1#64).toNat = h.tmp_len.toNat - 1 := sm_sub1_toNat htpos
  have htlen32 : h.tmp_len.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hpre.tlen_le hpre.mv_lt
  refine sm_loop (ts := [i64])
    (fun xs mW => ∃ tmpW shW,
      MergeOuterInv tmp lvl tmpW shW wsort.length h.tmp_len.toNat (h.tmp_len.toNat - 1)
        xs.1.toNat ∧ smMem h tmpW lvl shW R0 mW)
    (fun xs => h.tmp_len.toNat - xs.1.toNat)
    (fun _ hLoop => head_wp_jump rfl rfl
      (hLoop _ _ ⟨tmp, sh0, mergeOuterInv_init hsh_len h1n, hm0⟩))
    ?_
  rintro _ ⟨xw, ⟨⟩⟩ mW ⟨tmpW, shW, hW, hmW⟩ hLoop
  refine sm_ult (fun hlt => ?_) (fun hge => ?_)
  · rw [htl1] at hlt
    have hxlt : xw.toNat < h.tmp_len.toNat := Nat.lt_of_lt_of_le hlt (Nat.sub_le _ 1)
    have h2xw : (BitVec.ofNat 64 (2 * xw.toNat)).toNat = 2 * xw.toNat :=
      sm_ofNat_toNat (sm_lt32_2mul (Nat.lt_trans hxlt htlen32))
    refine sort_pass_wp Γ h tmp lvl wsort tmpW shW R0 mW Q X xw _ hpre ht2
      (sm_bv64_eq_ofNat xw) hW.w_ge1 hlt rfl hW hmW fun tmpW' shW' mW' hW' hmW' => ?_
    exact hLoop (BitVec.ofNat 64 (2 * xw.toNat), ()) mW'
      (by dsimp only; rw [h2xw]
          exact Nat.sub_lt_sub_left hxlt (Nat.two_mul xw.toNat ▸ Nat.lt_add_of_pos_right hW.w_ge1))
      ⟨tmpW', shW', h2xw.symm ▸ hW', hmW'⟩
  · rw [htl1] at hge
    exact head_wp_ret rfl (hQ tmpW shW mW (sortDeducedPost_of_slice hpre htpos hW.tmp_len
      hW.sh_len hW.head hW.tail hW.perm (mergeOuterInv_final hW rfl hge)) hmW)

end

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
