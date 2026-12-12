/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_sort_deduced_clause
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.SortPerm
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Bottom-Up Merge-Sort Fallback WP for `kissat_sort_deduced_clause`

Proves `sortSortMergeExpr` (the bottom-up merge-sort fallback in
`Src.Minimize.kissat_sort_deduced_clause_body`) over small-footprint FrameCalc
state (`array h.tmp_lits tmp ⋆ array h.level lvl ⋆ array h.wsort wsort ⋆ R0`),
split per loop level (`sort_copyback_wp`, `sort_tail1_wp`, `sort_tail0_wp`,
`sort_merge_pair_wp`, `sort_pass_wp`, `sort_sort_merge_wp`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex hiding
  bv64_add_toNat bv64_add1_toNat bv64_mul4_div4 bv64_sub1_toNat bv64_lshr1_toNat
  bv32_lshr1_toNat bv32_zext64_toNat bv64_shl1_toNat bv64_shl1_add1_toNat
  bv32_add1_toNat bv32_sub1_toNat bv32_shl1_toNat

private theorem sm_nat_idx4 {n : Nat} (hn : 4 * n < 2 ^ 64) :
    n * (4 % 2 ^ 64) % 2 ^ 64 / 4 = n := by
  change n * 4 % 2 ^ 64 / 4 = n
  rw [Nat.mul_comm, Nat.mod_eq_of_lt hn]
  exact Nat.mul_div_right _ (by decide : 0 < 4)

private theorem sm_bv64_eq_ofNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

private theorem sm_bv32_lshr1_mul4 (x : BitVec 32) :
    (BitVec.setWidth 64 x >>> (1 : Nat) * 4#64).toNat / 4 = x.toNat / 2 :=
  Common.bv32_zext64_lshr1_mul4_div4 x

private theorem sm_bv32_lshr1_mul4_nat (x : BitVec 32) :
    (BitVec.setWidth 64 x >>> (1 : Nat)).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
      x.toNat / 2 :=
  Common.bv32_zext64_lshr1_mul4_nat_div4 x

private theorem sm_lvl_get_bv_eq {xs lvl : List (BitVec 32)} {i k : Nat}
    {hi : i < xs.length} {hl : _ < lvl.length}
    (hik : i = k) :
    (lvl[(BitVec.setWidth 64 (xs[i]'hi) >>> (1 : Nat) * 4#64).toNat / 4]'hl).toNat =
      sortLvlAt lvl xs k := by
  subst hik
  have hi' : (BitVec.setWidth 64 (xs[i]'hi) >>> (1 : Nat) * 4#64).toNat / 4 =
      (xs[i]'hi).toNat / 2 := sm_bv32_lshr1_mul4 (xs[i]'hi)
  simp only [sortLvlAt, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [List.getElem?_eq_getElem (hi' ▸ hl), Option.getD_some]
  congr 2

private theorem sm_lvl_get_nat_eq {xs lvl : List (BitVec 32)} {i k : Nat}
    {hi : i < xs.length} {hl : _ < lvl.length}
    (hik : i = k) :
    (lvl[(BitVec.setWidth 64 (xs[i]'hi) >>> (1 : Nat)).toNat *
        (4 % 2 ^ 64) % 2 ^ 64 / 4]'hl).toNat =
      sortLvlAt lvl xs k := by
  subst hik
  have hi' : (BitVec.setWidth 64 (xs[i]'hi) >>> (1 : Nat)).toNat *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 = (xs[i]'hi).toNat / 2 :=
    sm_bv32_lshr1_mul4_nat (xs[i]'hi)
  simp only [sortLvlAt, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [List.getElem?_eq_getElem (hi' ▸ hl), Option.getD_some]
  congr 2

private theorem sm_perm_elem_lt {tmp xs : List (BitVec 32)} {tlen mv k : Nat}
    (htl : tlen ≤ mv) (htm : mv ≤ tmp.length) (hxl : xs.length = tmp.length)
    (hlits : ∀ q, 1 ≤ q → q < tlen → (tmp[q]?.getD 0#32).toNat < 2 * mv)
    (hperm : (m7Slice xs 1 tlen).Perm (m7Slice tmp 1 tlen))
    (hk1 : 1 ≤ k) (hk2 : k < tlen) :
    (xs[k]'(by omega)).toNat < 2 * mv := by
  have hbij := (m7Slice_perm_bij hperm (by omega) (by omega)).1 k hk1 hk2
  obtain ⟨j, hj1, hj2, hjq⟩ := hbij
  have hj_lt := hlits j hj1 hj2
  rw [List.getElem?_eq_getElem (by omega : k < xs.length),
    List.getElem?_eq_getElem (by omega : j < tmp.length)] at hjq
  have hkeq := Option.some.inj hjq
  rw [List.getElem?_eq_getElem (by omega : j < tmp.length), Option.getD_some] at hj_lt
  rw [hkeq]; exact hj_lt

private theorem sm_perm_lshr_lt {tmp xs lvl : List (BitVec 32)} {tlen mv k k' : Nat}
    (htl : tlen ≤ mv) (htm : mv ≤ tmp.length) (hxl : xs.length = tmp.length)
    (hlvl : mv ≤ lvl.length)
    (hlits : ∀ q, 1 ≤ q → q < tlen → (tmp[q]?.getD 0#32).toNat < 2 * mv)
    (hperm : (m7Slice xs 1 tlen).Perm (m7Slice tmp 1 tlen))
    (hk1 : 1 ≤ k) (hk2 : k < tlen) (hkk : k' = k)
    {hk' : k' < xs.length} :
    (BitVec.setWidth 64 (xs[k']'hk') >>> (1 : Nat)).toNat < lvl.length := by
  subst hkk
  have hlt := sm_perm_elem_lt htl htm hxl hlits hperm hk1 hk2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
    Lib.BvIndex.bv32_zext64_toNat]
  omega

private theorem sm_slice_eq_at {xs ys : List (BitVec 32)} {lo hi p : Nat}
    (hsl : m7Slice xs lo hi = m7Slice ys lo hi)
    (hp1 : lo ≤ p) (hp2 : p < hi) (hx : hi ≤ xs.length) (hy : hi ≤ ys.length) :
    xs[p]? = ys[p]? := by
  have hs := congrArg (fun l => l[p - lo]?) hsl
  rw [List.getElem?_eq_getElem (by rw [m7Slice_length]; omega),
    List.getElem?_eq_getElem (by rw [m7Slice_length]; omega),
    m7Slice_getElem, m7Slice_getElem] at hs
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  have hadd : lo + (p - lo) = p := by omega
  simpa [hadd] using hs

private theorem sm_get_eq {xs : List (BitVec 32)} {i j : Nat}
    {hi : i < xs.length} {hj : j < xs.length} (hij : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst hij; rfl

private theorem sm_set_eq {xs : List (BitVec 32)} {i j : Nat} {v w : BitVec 32}
    (hij : i = j) (hvw : v = w) : xs.set i v = xs.set j w := by
  subst hij; subst hvw; rfl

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
    (hlo : xlo.toNat ≤ xhi.toNat) (hxhi32 : xhi.toNat < 2 ^ 32)
    (htl_len : xhi.toNat ≤ tmpL.length) (hsh_len : xhi.toNat ≤ sh.length)
    (hm0 : (array (t := i32) h.tmp_lits tmpL ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.wsort sh ⋆ R0) m0)
    (hJL : ∀ tmpC mC, tmpC.length = tmpL.length →
      (∀ q, (q < xlo.toNat ∨ xhi.toNat ≤ q) → tmpC[q]? = tmpL[q]?) →
      m7Slice tmpC xlo.toNat xhi.toNat = m7Slice sh xlo.toNat xhi.toNat →
      (array (t := i32) h.tmp_lits tmpC ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort sh ⋆ R0) mC →
      JL (xhi, ()) mC) :
    wp Γ Q X (sortCopyBackExpr xlo xhi h.tmp_lits h.wsort JL) m0 := by
  dsimp only [sortCopyBackExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (cp, ()) mC => ∃ tmpC, CopyBackInv tmpL tmpC sh xlo.toNat xhi.toNat cp.toNat ∧
          (array (t := i32) h.tmp_lits tmpC ⋆ array (t := i32) h.level lvl ⋆
            array (t := i32) h.wsort sh ⋆ R0) mC)
        (fun (cp, ()) _ => xhi.toNat - cp.toNat)
        (fun JC hLoop => ?_)
        (fun JC (cp, ()) mC ⟨tmpC, hB, hmC⟩ hLoop => ?_)
      · sym =>
          fsteps
          ftactic => exact ⟨tmpL, copyBackInv_init tmpL sh hlo, hm0⟩
      · have hB_len := hB.tmp_len
        have hB_lo := hB.lo_le
        have hB_cp := hB.cp_le
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · tactic =>
              have hstep_eq : (cp + 1).toNat = cp.toNat + 1 :=
                Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
              pruned_omega
          · ftactic =>
              have hlt : cp.toNat < xhi.toNat := by pruned_omega
              have hcp4 : (cp * 4#64).toNat / 4 = cp.toNat :=
                Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
              have hcp_s : (cp * 4#64).toNat / 4 < sh.length := by rw [hcp4]; omega
              have hstep_eq : (cp + 1#64).toNat = cp.toNat + 1 :=
                Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
              refine ⟨tmpC.set cp.toNat (sh[cp.toNat]'(by omega)),
                hstep_eq ▸ copyBackInv_step hB hlt (by omega) (by omega), ?_⟩
              have hset_eq : tmpC.set ((cp * 4#64).toNat / 4) (sh[(cp * 4#64).toNat / 4]'hcp_s) =
                  tmpC.set cp.toNat (sh[cp.toNat]'(by omega)) :=
                sm_set_eq hcp4 (sm_get_eq hcp4)
              rw [← hset_eq]; framecalc
          · ftactic =>
              have hcp_eq : cp.toNat = xhi.toNat := by pruned_omega
              exact hJL tmpC mC hB.tmp_len hB.out
                (copyBackInv_final (hcp_eq ▸ hB) (by omega) hsh_len) hmC

private theorem sort_tail1_wp (Γ : Env) (h : FullHdr)
    (tmpL lvl sh0 : List (BitVec 32)) (R0 : Mem 64 → Prop) (m0 : Mem 64)
    (Q : Post []) (X : XPost) (xi1 xdst xlo xmid xhi : BitVec 64) (JL : Cont [i64])
    {i0 : Nat}
    (hlo : xlo.toNat ≤ xmid.toNat) (hmid : xmid.toNat ≤ xhi.toNat) (hxhi32 : xhi.toNat < 2 ^ 32)
    (hinv0 : s7MInv lvl tmpL sh0 xlo.toNat xmid.toNat xhi.toNat i0 xi1.toNat xdst.toNat)
    (hi0_eq : i0 = xmid.toNat)
    (hr0 : ∀ a b, xlo.toNat ≤ a → a ≤ b → b < xmid.toNat →
      sortLvlAt lvl tmpL a ≤ sortLvlAt lvl tmpL b)
    (hr1 : ∀ a b, xmid.toNat ≤ a → a ≤ b → b < xhi.toNat →
      sortLvlAt lvl tmpL a ≤ sortLvlAt lvl tmpL b)
    (htl_len : xhi.toNat ≤ tmpL.length) (hsh_len : xhi.toNat ≤ sh0.length)
    (hm0 : (array (t := i32) h.tmp_lits tmpL ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.wsort sh0 ⋆ R0) m0)
    (hJL : ∀ tmpC shC mC, tmpC.length = tmpL.length → shC.length = sh0.length →
      (∀ q, (q < xlo.toNat ∨ xhi.toNat ≤ q) → tmpC[q]? = tmpL[q]?) →
      (m7Slice tmpC xlo.toNat xhi.toNat).Perm (m7Slice tmpL xlo.toNat xhi.toNat) →
      (∀ a b, xlo.toNat ≤ a → a ≤ b → b < xhi.toNat →
        sortLvlAt lvl tmpC a ≤ sortLvlAt lvl tmpC b) →
      (array (t := i32) h.tmp_lits tmpC ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort shC ⋆ R0) mC →
      JL (xhi, ()) mC) :
    wp Γ Q X (sortTail1Expr xi1 xdst xlo xhi h.tmp_lits h.wsort JL) m0 := by
  dsimp only [sortTail1Expr]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (k1, dst, ()) m1 => ∃ sh1,
          s7MInv lvl tmpL sh1 xlo.toNat xmid.toNat xhi.toNat xmid.toNat k1.toNat dst.toNat ∧
          sh1.length = sh0.length ∧
          (array (t := i32) h.tmp_lits tmpL ⋆ array (t := i32) h.level lvl ⋆
            array (t := i32) h.wsort sh1 ⋆ R0) m1)
        (fun (k1, _, ()) _ => xhi.toNat - k1.toNat)
        (fun JT1 hLoop => ?_)
        (fun JT1 (k1, dst, ()) m1 ⟨sh1, hM, hlen1, hm1⟩ hLoop => ?_)
      · sym =>
          fsteps
          ftactic => exact ⟨sh0, hi0_eq ▸ hinv0, rfl, hm0⟩
      · have hk1_le : k1.toNat ≤ xhi.toNat := hM.2.2.2.1
        have hk1_mid : xmid.toNat ≤ k1.toNat := hM.2.2.1
        have hdst_eq : dst.toNat = xmid.toNat + (k1.toNat - xmid.toNat) := by
          have := hM.2.2.2.2.1; omega
        rw [Blocks.get_here]; dsimp only
        sym =>
          fstep
          fstep
          · fsteps_nogrp
            · tactic =>
                have hk1_s : (k1 + 1).toNat = k1.toNat + 1 :=
                  Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
                pruned_omega
            · ftactic =>
                have hlt : k1.toNat < xhi.toNat := by pruned_omega
                have hk4 : (k1 * 4#64).toNat / 4 = k1.toNat :=
                  Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
                have hd4 : (dst * 4#64).toNat / 4 = dst.toNat :=
                  Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
                have hk1_s : (k1 + 1#64).toNat = k1.toNat + 1 :=
                  Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
                have hds_s : (dst + 1#64).toNat = dst.toNat + 1 :=
                  Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
                have hst := s7MInv_step1 hM hlt htl_len (by omega)
                  (List.getElem?_eq_getElem (by omega)) hr0 hr1 (fun hlt0 => by omega)
                refine ⟨sh1.set dst.toNat (tmpL[k1.toNat]'(by omega)),
                  hk1_s ▸ hds_s ▸ hst, by simp [hlen1], ?_⟩
                have hset_eq : sh1.set ((dst * 4#64).toNat / 4)
                    (tmpL[(k1 * 4#64).toNat / 4]'(by rw [hk4]; omega)) =
                    sh1.set dst.toNat (tmpL[k1.toNat]'(by omega)) :=
                  sm_set_eq hd4 (sm_get_eq hk4)
                rw [← hset_eq]; framecalc
          · ftactic =>
              have hk1_eq : k1.toNat = xhi.toNat := by pruned_omega
              have hfin := s7MInv_final (hk1_eq ▸ hM) htl_len
              refine sort_copyback_wp Γ h tmpL lvl sh1 R0 m1 Q X xlo xhi JL
                (Nat.le_trans hlo hmid) hxhi32 htl_len (by omega) hm1
                fun tmpC mC htc hout hperm hmC => ?_
              have hperm' : (m7Slice tmpC xlo.toNat xhi.toNat).Perm
                  (m7Slice tmpL xlo.toNat xhi.toNat) := by
                rw [hperm]; exact hfin.2.1
              have hsort' : ∀ a b, xlo.toNat ≤ a → a ≤ b → b < xhi.toNat →
                  sortLvlAt lvl tmpC a ≤ sortLvlAt lvl tmpC b := by
                intro a b ha hab hb
                have hka := sortLvlAt_of_eq (lvl := lvl) (sm_slice_eq_at (p := a) hperm
                  (by omega) (by omega) (by omega) (by omega))
                have hkb := sortLvlAt_of_eq (lvl := lvl) (sm_slice_eq_at (p := b) hperm
                  (by omega) (by omega) (by omega) (by omega))
                rw [hka, hkb]; exact hfin.2.2 a b ha hab hb
              exact hJL tmpC sh1 mC htc hlen1 hout hperm' hsort' hmC

private theorem sort_tail0_wp (Γ : Env) (h : FullHdr)
    (tmpL lvl sh0 : List (BitVec 32)) (R0 : Mem 64 → Prop) (m0 : Mem 64)
    (Q : Post []) (X : XPost) (xi0 xi1 xdst xlo xmid xhi : BitVec 64) (JL : Cont [i64])
    (hlo : xlo.toNat ≤ xmid.toNat) (hmid : xmid.toNat ≤ xhi.toNat) (hxhi32 : xhi.toNat < 2 ^ 32)
    (hinv0 : s7MInv lvl tmpL sh0 xlo.toNat xmid.toNat xhi.toNat xi0.toNat xi1.toNat xdst.toNat)
    (hor0 : xi0.toNat = xmid.toNat ∨ xi1.toNat = xhi.toNat)
    (hr0 : ∀ a b, xlo.toNat ≤ a → a ≤ b → b < xmid.toNat →
      sortLvlAt lvl tmpL a ≤ sortLvlAt lvl tmpL b)
    (hr1 : ∀ a b, xmid.toNat ≤ a → a ≤ b → b < xhi.toNat →
      sortLvlAt lvl tmpL a ≤ sortLvlAt lvl tmpL b)
    (htl_len : xhi.toNat ≤ tmpL.length) (hsh_len : xhi.toNat ≤ sh0.length)
    (hm0 : (array (t := i32) h.tmp_lits tmpL ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.wsort sh0 ⋆ R0) m0)
    (hJL : ∀ tmpC shC mC, tmpC.length = tmpL.length → shC.length = sh0.length →
      (∀ q, (q < xlo.toNat ∨ xhi.toNat ≤ q) → tmpC[q]? = tmpL[q]?) →
      (m7Slice tmpC xlo.toNat xhi.toNat).Perm (m7Slice tmpL xlo.toNat xhi.toNat) →
      (∀ a b, xlo.toNat ≤ a → a ≤ b → b < xhi.toNat →
        sortLvlAt lvl tmpC a ≤ sortLvlAt lvl tmpC b) →
      (array (t := i32) h.tmp_lits tmpC ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort shC ⋆ R0) mC →
      JL (xhi, ()) mC) :
    wp Γ Q X (sortTail0Expr xi0 xi1 xdst xlo xmid xhi h.tmp_lits h.wsort JL) m0 := by
  dsimp only [sortTail0Expr]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (k0, dst, ()) m1 => ∃ sh1,
          s7MInv lvl tmpL sh1 xlo.toNat xmid.toNat xhi.toNat k0.toNat xi1.toNat dst.toNat ∧
          sh1.length = sh0.length ∧ (k0.toNat = xmid.toNat ∨ xi1.toNat = xhi.toNat) ∧
          (array (t := i32) h.tmp_lits tmpL ⋆ array (t := i32) h.level lvl ⋆
            array (t := i32) h.wsort sh1 ⋆ R0) m1)
        (fun (k0, _, ()) _ => xmid.toNat - k0.toNat)
        (fun JT0 hLoop => ?_)
        (fun JT0 (k0, dst, ()) m1 ⟨sh1, hM, hlen1, hor1, hm1⟩ hLoop => ?_)
      · sym =>
          fsteps
          ftactic => exact ⟨sh0, hinv0, rfl, hor0, hm0⟩
      · have hk0_lo : xlo.toNat ≤ k0.toNat := hM.1
        have hk0_mid : k0.toNat ≤ xmid.toNat := hM.2.1
        have hdst_eq : dst.toNat = k0.toNat + (xi1.toNat - xmid.toNat) := hM.2.2.2.2.1
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · tactic =>
              have hk0_s : (k0 + 1).toNat = k0.toNat + 1 :=
                Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
              pruned_omega
          · ftactic =>
              have hlt : k0.toNat < xmid.toNat := by pruned_omega
              have hxi1 : xi1.toNat = xhi.toNat := by
                rcases hor1 with h | h <;> first | omega | exact h
              have hk4 : (k0 * 4#64).toNat / 4 = k0.toNat :=
                Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
              have hd4 : (dst * 4#64).toNat / 4 = dst.toNat :=
                Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
              have hk0_s : (k0 + 1#64).toNat = k0.toNat + 1 :=
                Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
              have hds_s : (dst + 1#64).toNat = dst.toNat + 1 :=
                Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
              have hst := s7MInv_step0 hM hlt htl_len (by omega)
                (List.getElem?_eq_getElem (by omega)) hr0 hr1 (fun hlt1 => by omega)
              refine ⟨sh1.set dst.toNat (tmpL[k0.toNat]'(by omega)),
                hk0_s ▸ hds_s ▸ hst, by simp [hlen1], Or.inr hxi1, ?_⟩
              have hset_eq : sh1.set ((dst * 4#64).toNat / 4)
                  (tmpL[(k0 * 4#64).toNat / 4]'(by rw [hk4]; omega)) =
                  sh1.set dst.toNat (tmpL[k0.toNat]'(by omega)) :=
                sm_set_eq hd4 (sm_get_eq hk4)
              rw [← hset_eq]; framecalc
          · ftactic =>
              have hk0_eq : k0.toNat = xmid.toNat := by pruned_omega
              exact sort_tail1_wp Γ h tmpL lvl sh1 R0 m1 Q X xi1 dst xlo xmid xhi JL hlo hmid
                hxhi32 hM hk0_eq hr0 hr1 htl_len (by omega) hm1
                fun tmpC shC mC htc hsc hout hp hs hmC =>
                hJL tmpC shC mC htc (hsc.trans hlen1) hout hp hs hmC

private theorem sort_merge_pair_wp (Γ : Env) (h : FullHdr) (tmp lvl : List (BitVec 32))
    (tmpL sh0 : List (BitVec 32)) (R0 : Mem 64 → Prop) (m0 : Mem 64)
    (Q : Post []) (X : XPost) (xlo xmid xhi : BitVec 64) (JL : Cont [i64])
    (hmv : h.max_vars.toNat < 2 ^ 32) (htlen_le : h.tmp_len.toNat ≤ h.max_vars.toNat)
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
    (hm0 : (array (t := i32) h.tmp_lits tmpL ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.wsort sh0 ⋆ R0) m0)
    (hJL : ∀ tmpC shC mC, tmpC.length = tmp.length → shC.length = sh0.length →
      (∀ q, (q < xlo.toNat ∨ xhi.toNat ≤ q) → tmpC[q]? = tmpL[q]?) →
      (m7Slice tmpC xlo.toNat xhi.toNat).Perm (m7Slice tmpL xlo.toNat xhi.toNat) →
      (∀ a b, xlo.toNat ≤ a → a ≤ b → b < xhi.toNat →
        sortLvlAt lvl tmpC a ≤ sortLvlAt lvl tmpC b) →
      (array (t := i32) h.tmp_lits tmpC ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort shC ⋆ R0) mC →
      JL (xhi, ()) mC) :
    wp Γ Q X (sortMergeExpr xlo xmid xhi h.tmp_lits h.level h.wsort JL) m0 := by
  dsimp only [sortMergeExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (i0, i1, dst, ()) mM => ∃ shM,
          s7MInv lvl tmpL shM xlo.toNat xmid.toNat xhi.toNat i0.toNat i1.toNat dst.toNat ∧
          shM.length = sh0.length ∧
          (array (t := i32) h.tmp_lits tmpL ⋆ array (t := i32) h.level lvl ⋆
            array (t := i32) h.wsort shM ⋆ R0) mM)
        (fun (i0, i1, _, ()) _ => (xmid.toNat - i0.toNat) + (xhi.toNat - i1.toNat))
        (fun JM hLoop => ?_)
        (fun JM (i0, i1, dst, ()) mM ⟨shM, hM, hlenM, hmM⟩ hLoop => ?_)
      · sym =>
          fsteps
          ftactic => exact ⟨sh0, s7MInv_init _ _ _ hlo hmid, rfl, hm0⟩
      · have hi0_ge := hM.1
        have hi0_le := hM.2.1
        have hi1_ge := hM.2.2.1
        have hi1_le := hM.2.2.2.1
        have hdst_eq := hM.2.2.2.2.1
        rw [Blocks.get_here]; dsimp only
        refine wp_join_group
          (fun _ m' => (i0.toNat = xmid.toNat ∨ i1.toNat = xhi.toNat) ∧ m' = mM) ?_ ?_
        · intro _ _ m' ⟨hor, hm'⟩
          subst hm'
          rw [Blocks.get_here]
          exact sort_tail0_wp Γ h tmpL lvl shM R0 m' Q X i0 i1 dst xlo xmid xhi JL hlo hmid
            (by omega) hM hor hr0 hr1 (by omega) (by omega) hmM
            fun tmpC shC mC htc hsc hout hp hs hmC =>
            hJL tmpC shC mC (htc.trans htl_len) (hsc.trans hlenM) hout hp hs hmC
        · intro JA hExitA
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join_group
                  (fun xu mU => ∃ shU,
                    s7MInv lvl tmpL shU xlo.toNat xmid.toNat xhi.toNat xu.1.toNat xu.2.1.toNat
                      (dst.toNat + 1) ∧ shU.length = sh0.length ∧
                    (xmid.toNat - xu.1.toNat) + (xhi.toNat - xu.2.1.toNat) <
                      (xmid.toNat - i0.toNat) + (xhi.toNat - i1.toNat) ∧
                    (array (t := i32) h.tmp_lits tmpL ⋆ array (t := i32) h.level lvl ⋆
                      array (t := i32) h.wsort shU ⋆ R0) mU) ?_ ?_
                · intro _ xu mU ⟨shU, hMU, hlenU, hmeas, hmU⟩
                  rw [Blocks.get_here]
                  sym =>
                    fsteps
                    · tactic => exact hmeas
                    · ftactic =>
                        have hdst_s : (dst + 1#64).toNat = dst.toNat + 1 :=
                          Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
                        exact ⟨shU, hdst_s ▸ hMU, hlenU, hmU⟩
                · intro JU hExitU
                  have hi0_lt : i0.toNat < xmid.toNat := by pruned_omega
                  have hi1_lt : i1.toNat < xhi.toNat := by pruned_omega
                  have hi04 : (i0 * 4#64).toNat / 4 = i0.toNat :=
                    Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
                  have hi14 : (i1 * 4#64).toNat / 4 = i1.toNat :=
                    Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
                  have hi04n : i0.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i0.toNat :=
                    sm_nat_idx4 (by pruned_omega)
                  have hi14n : i1.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i1.toNat :=
                    sm_nat_idx4 (by pruned_omega)
                  have hi0_tl : (i0 * 4#64).toNat / 4 < tmpL.length := by rw [hi04]; omega
                  have hi1_tl : (i1 * 4#64).toNat / 4 < tmpL.length := by rw [hi14]; omega
                  have hlvl0 : (BitVec.setWidth 64 (tmpL[(i0 * 4#64).toNat / 4]'hi0_tl) >>>
                      (1 : Nat)).toNat < lvl.length :=
                    sm_perm_lshr_lt htlen_le htmp_len htl_len hlvl_len hlits_lt hpermL
                      (by omega) (by omega) hi04
                  have hlvl1 : (BitVec.setWidth 64 (tmpL[(i1 * 4#64).toNat / 4]'hi1_tl) >>>
                      (1 : Nat)).toNat < lvl.length :=
                    sm_perm_lshr_lt htlen_le htmp_len htl_len hlvl_len hlits_lt hpermL
                      (by omega) (by omega) hi14
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hd4 : (dst * 4#64).toNat / 4 = dst.toNat :=
                          Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
                        have hi0_s : (i0 + 1#64).toNat = i0.toNat + 1 :=
                          Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
                        have hi0_s' : (i0 + 1).toNat = i0.toNat + 1 := hi0_s
                        have hcmp_bv := BitVec.le_def.mp ‹_ ≤ _›
                        simp only [hi04n, hi14n] at hcmp_bv
                        have hcmp : sortLvlAt lvl tmpL i0.toNat ≤ sortLvlAt lvl tmpL i1.toNat := by
                          try rw [sm_lvl_get_bv_eq rfl, sm_lvl_get_bv_eq rfl] at hcmp_bv
                          try rw [sm_lvl_get_nat_eq rfl, sm_lvl_get_nat_eq rfl] at hcmp_bv
                          exact hcmp_bv
                        have hst := s7MInv_step0 hM hi0_lt (by omega) (by omega)
                          (List.getElem?_eq_getElem (by omega)) hr0 hr1 (fun _ => hcmp)
                        refine ⟨shM.set dst.toNat (tmpL[i0.toNat]'(by omega)),
                          hi0_s ▸ hst, by simp [hlenM], by rw [hi0_s']; pruned_omega, ?_⟩
                        have hset_eq : shM.set ((dst * 4#64).toNat / 4)
                            (tmpL[(i0 * 4#64).toNat / 4]'hi0_tl) =
                            shM.set dst.toNat (tmpL[i0.toNat]'(by omega)) :=
                          sm_set_eq hd4 (sm_get_eq hi04)
                        rw [← hset_eq]; framecalc
                    · ftactic =>
                        have hd4 : (dst * 4#64).toNat / 4 = dst.toNat :=
                          Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
                        have hi1_s : (i1 + 1#64).toNat = i1.toNat + 1 :=
                          Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
                        have hi1_s' : (i1 + 1).toNat = i1.toNat + 1 := hi1_s
                        have hcmp_bv := BitVec.lt_def.mp (BitVec.not_le.mp ‹¬ _ ≤ _›)
                        simp only [hi04n, hi14n] at hcmp_bv
                        have hcmp : sortLvlAt lvl tmpL i1.toNat ≤ sortLvlAt lvl tmpL i0.toNat := by
                          try rw [sm_lvl_get_bv_eq rfl, sm_lvl_get_bv_eq rfl] at hcmp_bv
                          try rw [sm_lvl_get_nat_eq rfl, sm_lvl_get_nat_eq rfl] at hcmp_bv
                          exact Nat.le_of_lt hcmp_bv
                        have hst := s7MInv_step1 hM hi1_lt (by omega) (by omega)
                          (List.getElem?_eq_getElem (by omega)) hr0 hr1 (fun _ => hcmp)
                        refine ⟨shM.set dst.toNat (tmpL[i1.toNat]'(by omega)),
                          hi1_s ▸ hst, by simp [hlenM], by rw [hi1_s']; pruned_omega, ?_⟩
                        have hset_eq : shM.set ((dst * 4#64).toNat / 4)
                            (tmpL[(i1 * 4#64).toNat / 4]'hi1_tl) =
                            shM.set dst.toNat (tmpL[i1.toNat]'(by omega)) :=
                          sm_set_eq hd4 (sm_get_eq hi14)
                        rw [← hset_eq]; framecalc
            · ftactic => exact ⟨Or.inr (by pruned_omega), rfl⟩
            · ftactic => exact ⟨Or.inl (by pruned_omega), rfl⟩

private theorem sort_pass_wp (Γ : Env) (h : FullHdr) (tmp lvl wsort : List (BitVec 32))
    (tmpW shW : List (BitVec 32)) (R0 : Mem 64 → Prop) (mW : Mem 64)
    (Q : Post []) (X : XPost) (xw : BitVec 64) (JW : Cont [i64]) {n w : Nat}
    (hpre : SortDeducedPre h tmp lvl wsort) (ht2 : 2 ≤ h.tmp_len.toNat)
    (hxw : xw = BitVec.ofNat 64 w) (hw1 : 1 ≤ w) (hwn : w < n) (hn_eq : n = h.tmp_len.toNat - 1)
    (hW : MergeOuterInv tmp lvl tmpW shW wsort.length h.tmp_len.toNat n w)
    (hmW : (array (t := i32) h.tmp_lits tmpW ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.wsort shW ⋆ R0) mW)
    (hJW : ∀ tmpW' shW' mW',
      MergeOuterInv tmp lvl tmpW' shW' wsort.length h.tmp_len.toNat n (2 * w) →
      (array (t := i32) h.tmp_lits tmpW' ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.wsort shW' ⋆ R0) mW' →
      JW (BitVec.ofNat 64 (2 * w), ()) mW') :
    wp Γ Q X (sortPassExpr xw h.tmp_len h.tmp_lits h.level h.wsort JW) mW := by
  subst hxw
  obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre
  have h2w64 : 2 * w < 2 ^ 64 := by omega
  have hshl2 : BitVec.ofNat 64 w <<< (1 : Nat) = BitVec.ofNat 64 (2 * w) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : w < 2 ^ 64), Nat.mul_comm,
      Nat.mod_eq_of_lt h2w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2w64]
  have hshl : BitVec.ofNat 64 w <<< (BitVec.signExtend 64 1#32).toNat =
      BitVec.ofNat 64 (2 * w) := hshl2
  have hshl3 : BitVec.ofNat 64 w <<< ((BitVec.signExtend 64 1#32).toNat % 64) =
      BitVec.ofNat 64 (2 * w) := hshl2
  dsimp only [sortPassExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (xlo, ()) mL => ∃ tmpL shL B,
          MergeLoInv tmp lvl tmpL shL wsort.length h.tmp_len.toNat w xlo.toNat B ∧
          (array (t := i32) h.tmp_lits tmpL ⋆ array (t := i32) h.level lvl ⋆
            array (t := i32) h.wsort shL ⋆ R0) mL)
        (fun (xlo, ()) _ => h.tmp_len.toNat - xlo.toNat)
        (fun JL hLoop => ?_)
        (fun JL (xlo, ()) mL ⟨tmpL, shL, B, hL, hmL⟩ hLoop => ?_)
      · sym =>
          fsteps
          ftactic => exact ⟨tmpW, shW, 0, mergeLoInv_init hW (by omega), hmW⟩
      · have hlo_ge := hL.lo_ge1
        have hlo_le := hL.lo_le
        have htl_len := hL.tmp_len
        have hsh_len := hL.sh_len
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlo_lt : xlo.toNat < h.tmp_len.toNat := by pruned_omega
              have hruns2 := s7_pass_runs (hL.lo_eq hlo_lt) hL.suf
              refine wp_join_group (fun xm m' =>
                xm.1 = BitVec.ofNat 64 (min (xlo.toNat + w) h.tmp_len.toNat) ∧ mL = m') ?_ ?_
              · rintro _ ⟨xmid, ⟨⟩⟩ m' ⟨hxmid, hm'⟩
                subst hm'
                rw [Blocks.get_here]; dsimp only
                refine wp_join_group (fun xh m'' =>
                  xh.1 = BitVec.ofNat 64 (min (xlo.toNat + 2 * w) h.tmp_len.toNat) ∧ mL = m'') ?_ ?_
                · rintro _ ⟨xhi, ⟨⟩⟩ m'' ⟨hxhi, hm''⟩
                  subst hm''
                  rw [Blocks.get_here]; dsimp only
                  have hxmid_nat : xmid.toNat = min (xlo.toNat + w) h.tmp_len.toNat := by
                    dsimp only at hxmid
                    rw [hxmid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hxhi_nat : xhi.toNat = min (xlo.toNat + 2 * w) h.tmp_len.toNat := by
                    dsimp only at hxhi
                    rw [hxhi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  refine sort_merge_pair_wp Γ h tmp lvl tmpL shL R0 mL Q X xlo xmid xhi JL
                    hmv htlen_le htmp_len hlvl_len hlits_lt hlo_ge (by omega) (by omega)
                    (by omega) htl_len (by omega) hL.perm
                    (fun a b ha hab hb => by rw [hxmid_nat] at hb; exact hruns2.1 a b ha hab hb)
                    (fun a b ha hab hb => by
                      rw [hxmid_nat] at ha; rw [hxhi_nat] at hb
                      exact hruns2.2 a b ha hab hb) hmL ?_
                  intro tmpC shC mC htc hsc hout hperm hsort hmC
                  have hL' : MergeLoInv tmp lvl tmpL shC wsort.length h.tmp_len.toNat w
                      xlo.toNat B :=
                    ⟨hL.tmp_len, hsc.trans hsh_len, hL.lo_ge1, hL.lo_eq, hL.lo_le, hL.perm,
                      hL.head, hL.tail, hL.pre, hL.suf⟩
                  have hstep := mergeLoInv_step hL' hw1 hlo_lt (by omega) htc (hsc.trans hsh_len)
                    (by rw [← hxhi_nat]; exact hout) (by rw [← hxhi_nat]; exact hperm)
                    (by rw [← hxhi_nat]; exact hsort)
                  have hlt_xhi : xlo.toNat < xhi.toNat := by
                    rw [hxhi_nat]; exact Nat.lt_min.mpr ⟨by omega, hlo_lt⟩
                  have hle_xhi : xhi.toNat ≤ h.tmp_len.toNat := by
                    rw [hxhi_nat]; exact Nat.min_le_right _ _
                  rw [← hxhi_nat] at hstep
                  exact hLoop (xhi, ()) mC (by dsimp only; omega) ⟨tmpC, shC, B + 1, hstep, hmC⟩
                · intro _ hExitHi
                  have h2w_lt : w < h.tmp_len.toNat := by omega
                  have hbd_2w : xlo.toNat + 2 * w < 2 ^ 64 := by omega
                  have h2w_n : (BitVec.ofNat 64 (2 * w)).toNat = 2 * w := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2w64]
                  have hadd_2w_eq : xlo + (BitVec.ofNat 64 w <<< (1 : Nat)) =
                      BitVec.ofNat 64 (xlo.toNat + 2 * w) := by
                    rw [hshl2]; apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_add, h2w_n, BitVec.toNat_ofNat]
                  have hadd_2w_mod : (xlo.toNat + 2 * w) % 2 ^ 64 = xlo.toNat + 2 * w :=
                    Nat.mod_eq_of_lt hbd_2w
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hlt2w : xlo.toNat + 2 * w < h.tmp_len.toNat := by
                          try simp only [hshl2, hshl3, h2w_n, hadd_2w_mod] at *
                          pruned_omega
                        refine ⟨?_, rfl⟩
                        rw [Nat.min_eq_left (Nat.le_of_lt hlt2w)]
                        exact hadd_2w_eq
                    · ftactic =>
                        have hge2w : h.tmp_len.toNat ≤ xlo.toNat + 2 * w := by
                          try simp only [hshl2, hshl3, h2w_n, hadd_2w_mod] at *
                          pruned_omega
                        refine ⟨?_, rfl⟩
                        rw [Nat.min_eq_right hge2w]
                        exact sm_bv64_eq_ofNat h.tmp_len
              · intro _ hExitMid
                have hw_lt : w < h.tmp_len.toNat := by omega
                have hbd_w : xlo.toNat + w < 2 ^ 64 := by omega
                have hw_n : (BitVec.ofNat 64 w).toNat = w := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hadd_w_eq : xlo + BitVec.ofNat 64 w = BitVec.ofNat 64 (xlo.toNat + w) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_add, hw_n, BitVec.toNat_ofNat]
                have hadd_w_mod : (xlo.toNat + w) % 2 ^ 64 = xlo.toNat + w :=
                  Nat.mod_eq_of_lt hbd_w
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hltw : xlo.toNat + w < h.tmp_len.toNat := by
                        try simp only [hw_n, hadd_w_mod] at *
                        pruned_omega
                      refine ⟨?_, rfl⟩
                      rw [Nat.min_eq_left (Nat.le_of_lt hltw)]
                      exact hadd_w_eq
                  · ftactic =>
                      have hgew : h.tmp_len.toNat ≤ xlo.toNat + w := by
                        try simp only [hw_n, hadd_w_mod] at *
                        pruned_omega
                      refine ⟨?_, rfl⟩
                      rw [Nat.min_eq_right hgew]
                      exact sm_bv64_eq_ofNat h.tmp_len
          · ftactic =>
              have hlo_eq : h.tmp_len.toNat ≤ xlo.toNat := by pruned_omega
              have hfin := mergeLoInv_exit hL hw1 hwn hlo_eq
              try rw [hshl2]
              try rw [hshl3]
              exact hJW tmpL shL mL hfin hmL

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
  have hpre0 := hpre
  obtain ⟨hmv, htlen_le, htmp_len, hlvl_len, hwsort_len, hlits_lt⟩ := hpre0
  dsimp only [sortSortMergeExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (xw, ()) mW => ∃ tmpW shW,
          MergeOuterInv tmp lvl tmpW shW wsort.length h.tmp_len.toNat (h.tmp_len.toNat - 1)
            xw.toNat ∧
          (array (t := i32) h.tmp_lits tmpW ⋆ array (t := i32) h.level lvl ⋆
            array (t := i32) h.wsort shW ⋆ R0) mW)
        (fun (xw, ()) _ => h.tmp_len.toNat - xw.toNat)
        (fun JW hLoop => ?_)
        (fun JW (xw, ()) mW ⟨tmpW, shW, hW, hmW⟩ hLoop => ?_)
      · sym =>
          fsteps
          ftactic =>
            exact ⟨tmp, sh0, mergeOuterInv_init hsh_len (by omega), hm0⟩
      · have hw1 := hW.w_ge1
        have hwlt := hW.w_lt
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have htl1 : (h.tmp_len - 1#64).toNat = h.tmp_len.toNat - 1 :=
                Lib.BvIndex.bv64_sub1_toNat (by pruned_omega)
              have hlt_n : xw.toNat < h.tmp_len.toNat - 1 := by pruned_omega
              have hxw_bv : xw = BitVec.ofNat 64 xw.toNat := sm_bv64_eq_ofNat xw
              refine sort_pass_wp Γ h tmp lvl wsort tmpW shW R0 mW Q X xw JW hpre (by pruned_omega)
                hxw_bv hw1 hlt_n rfl hW hmW ?_
              intro tmpW' shW' mW' hW' hmW'
              have h2xw : (BitVec.ofNat 64 (2 * xw.toNat)).toNat = 2 * xw.toNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pruned_omega)]
              refine hLoop (BitVec.ofNat 64 (2 * xw.toNat), ()) mW'
                (by dsimp only; rw [h2xw]; pruned_omega)
                ⟨tmpW', shW', by rwa [h2xw], hmW'⟩
          · ftactic =>
              have htl1 : (h.tmp_len - 1#64).toNat = h.tmp_len.toNat - 1 :=
                Lib.BvIndex.bv64_sub1_toNat (by pruned_omega)
              have hge_n : h.tmp_len.toNat - 1 ≤ xw.toNat := by pruned_omega
              have hsorted := mergeOuterInv_final hW rfl hge_n
              exact hQ tmpW shW mW (sortDeducedPost_of_slice hpre (by omega) hW.tmp_len hW.sh_len
                hW.head hW.tail hW.perm hsorted) hmW

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
