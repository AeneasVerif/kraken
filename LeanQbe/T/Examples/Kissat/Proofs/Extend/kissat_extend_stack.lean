/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Extend
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Extend.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_extend_stack` (`Proofs.Extend.kissat_extend_stack`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Extend

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Src.Extend
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem two_mul_lt_of_lt {a b : Nat} (h : a < b) : 2 * a < 2 * b :=
  Nat.mul_lt_mul_of_pos_left h (by decide)

private theorem two_mul_add1_lt_of_lt {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b := by
  have h1 : 2 * a + 2 ≤ 2 * b := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1

private theorem lt_two_mul_of_div2_lt {a b : Nat} (h : a / 2 < b) : a < 2 * b := by
  have hdm := (Nat.div_add_mod a 2).symm
  rw [hdm]
  have h1 : 2 * (a / 2) + a % 2 < 2 * (a / 2) + 2 :=
    Nat.add_lt_add_left (Nat.mod_lt a (by decide)) _
  have h2 : 2 * (a / 2) + 2 ≤ 2 * b := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h)
  exact Nat.lt_of_lt_of_le h1 h2

private theorem bv64_mul4_div4 {x : BitVec 64} (hx : x.toNat < 2 ^ 30) :
    (x * 4#64).toNat / 4 = x.toNat := by
  have hlt : x.toNat * 4 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hx (by decide)) (by decide)
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hlt,
    Nat.mul_div_cancel _ (by decide)]

private theorem bv64_sub1_toNat {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 :=
  bv64_sub_toNat (b := 1#64) (Nat.succ_le_of_lt hx)

private theorem bv32_zext64_shl1 {x : BitVec 32} (hx : x.toNat < 2 ^ 30) :
    (BitVec.setWidth 64 x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  have h63 : (BitVec.setWidth 64 x).toNat < 2 ^ 63 := by
    rw [Common.bv32_setWidth64_toNat]; exact Nat.lt_trans hx (by decide)
  rw [bv64_shl1_lt63_toNat h63, Common.bv32_setWidth64_toNat]

private theorem bv32_zext64_shl1_or1 {x : BitVec 32} (hx : x.toNat < 2 ^ 30) :
    ((BitVec.setWidth 64 x <<< (1 : Nat)) ||| 1#64).toNat = 2 * x.toNat + 1 := by
  have h63 : (BitVec.setWidth 64 x).toNat < 2 ^ 63 := by
    rw [Common.bv32_setWidth64_toNat]; exact Nat.lt_trans hx (by decide)
  rw [bv64_shl1_or1_toNat h63, Common.bv32_setWidth64_toNat]

private theorem start1_k1_idx {start k : BitVec 64} (hs30 : start.toNat < 2 ^ 30)
    (hlt30 : start.toNat + 1 + (k - 1#64).toNat < 2 ^ 30) :
    ((start + 1#64 + (k - 1#64)) * 4#64).toNat / 4 = start.toNat + 1 + (k - 1#64).toNat := by
  have hlt1 : start.toNat + 1 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_right hs30 1) (by decide)
  have hsum : (start + 1#64 + (k - 1#64)).toNat = start.toNat + 1 + (k - 1#64).toNat := by
    rw [bv64_add_toNat (by rw [bv64_add1_toNat hlt1]; exact Nat.lt_trans hlt30 (by decide)),
      bv64_add1_toNat hlt1]
  rw [bv64_mul4_div4 (hsum ▸ hlt30), hsum]

private theorem start1_k1_wrap {start k : BitVec 64} (hk : 0 < k.toNat)
    (hlt30 : start.toNat + 1 + (k - 1#64).toNat < 2 ^ 30) :
    (start.toNat + 1 + (2 ^ 64 - 1 % 2 ^ 64 + k.toNat)) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
      start.toNat + 1 + (k - 1#64).toNat := by
  have hk1_toNat : (k - 1#64).toNat = k.toNat - 1 := bv64_sub1_toNat hk
  have hkeq : k.toNat = 1 + (k.toNat - 1) := by rw [Nat.add_comm, Nat.sub_add_cancel hk]
  have hk1 : 2 ^ 64 - 1 + k.toNat = (k.toNat - 1) + 2 ^ 64 := by
    calc 2 ^ 64 - 1 + k.toNat
        = 2 ^ 64 - 1 + (1 + (k.toNat - 1)) := by conv => lhs; rw [hkeq]
      _ = (2 ^ 64 - 1 + 1) + (k.toNat - 1) := (Nat.add_assoc ..).symm
      _ = (k.toNat - 1) + 2 ^ 64 := by
          rw [Nat.sub_add_cancel (by decide : 1 ≤ 2 ^ 64), Nat.add_comm]
  have hsum : start.toNat + 1 + (2 ^ 64 - 1 + k.toNat) =
      start.toNat + 1 + (k.toNat - 1) + 2 ^ 64 := by rw [hk1, ← Nat.add_assoc]
  rw [show 1 % 2 ^ 64 = 1 from rfl, hsum, Nat.add_mod_right, ← hk1_toNat,
    Nat.mod_eq_of_lt (Nat.lt_trans hlt30 (by decide)),
    idx_mul4_div4 (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hlt30 (by decide)) (by decide))]

private theorem ncv_le_endp_of_hc {ext : List (BitVec 32)} {start endp : BitVec 64}
    {hstart_ext : start.toNat < ext.length}
    {hs_idx1 : start.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = start.toNat}
    (hlt64 : start.toNat + 1 +
      (BitVec.setWidth 64 (ext[start.toNat]'hstart_ext &&& extCntMask)).toNat < 2 ^ 64)
    (hc : (start.toNat + (1#64 : BitVec 64).toNat +
      (ext[start.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(hs_idx1.symm ▸ hstart_ext) &&&
        1073741823#32).toNat) % 2 ^ 64 ≤ endp.toNat) :
    start.toNat + 1 + (BitVec.setWidth 64 (ext[start.toNat]'hstart_ext &&& extCntMask)).toNat ≤
      endp.toNat := by
  simp only [hs_idx1] at hc
  have hncv_eq : (ext[start.toNat]'hstart_ext &&& 1073741823#32).toNat =
      (BitVec.setWidth 64 (ext[start.toNat]'hstart_ext &&& extCntMask)).toNat := by
    dsimp only [extCntMask]; rw [Common.bv32_setWidth64_toNat]
  rwa [show (1#64 : BitVec 64).toNat = 1 from rfl, hncv_eq, Nat.mod_eq_of_lt hlt64] at hc

private theorem ncv_le_mv_of_hc {ext : List (BitVec 32)} {start mv : BitVec 64}
    {hstart_ext : start.toNat < ext.length}
    {hs_idx1 : start.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = start.toNat}
    (hc : (ext[start.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(hs_idx1.symm ▸ hstart_ext) &&&
      1073741823#32).toNat % 2 ^ 64 ≤ mv.toNat) :
    (BitVec.setWidth 64 (ext[start.toNat]'hstart_ext &&& extCntMask)).toNat ≤ mv.toNat := by
  simp only [hs_idx1] at hc; dsimp only [extCntMask]; rwa [BitVec.toNat_setWidth]

private theorem ov_lt_of_hc {ext : List (BitVec 32)} {start k mv : BitVec 64}
    {hs1k : start.toNat + 1 + (k - 1#64).toNat < ext.length}
    (hk : 0 < k.toNat) (hlt30 : start.toNat + 1 + (k - 1#64).toNat < 2 ^ 30)
    (hs1k_idx : ((start + 1#64 + (k - 1#64)) * 4#64).toNat / 4 = start.toNat + 1 + (k - 1#64).toNat)
    (hc : (ext[(start.toNat + 1 + (2 ^ 64 - 1 % 2 ^ 64 + k.toNat)) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4]'((start1_k1_wrap hk hlt30).symm ▸ hs1k)).toNat % 2 ^ 64 <
      mv.toNat) :
    (ext[((start + 1#64 + (k - 1#64)) * 4#64).toNat / 4]'(hs1k_idx.symm ▸ hs1k)).toNat <
      mv.toNat := by
  have hw := start1_k1_wrap hk hlt30
  simp only [hw] at hc
  simp only [hs1k_idx]
  rwa [Nat.mod_eq_of_lt (Nat.lt_trans (ext[start.toNat + 1 + (k - 1#64).toNat]'hs1k).isLt
    (by decide))] at hc

private theorem vals_shl_lt {vals : List (BitVec 8)} {x mv : BitVec 64}
    (hvl : vals.length = 2 * mv.toNat) (hshl : (x <<< (1 : Nat)).toNat = 2 * x.toNat)
    (hx : x.toNat < mv.toNat) : (x <<< (1 : Nat)).toNat / 1 < vals.length := by
  rw [Nat.div_one, hshl, hvl]; exact two_mul_lt_of_lt hx

private theorem vals_or1_lt {vals : List (BitVec 8)} {x mv : BitVec 64}
    (hvl : vals.length = 2 * mv.toNat)
    (hor1 : ((x <<< (1 : Nat)) ||| 1#64).toNat = 2 * x.toNat + 1)
    (hx : x.toNat < mv.toNat) : ((x <<< (1 : Nat)) ||| 1#64).toNat / 1 < vals.length := by
  rw [Nat.div_one, hor1, hvl]; exact two_mul_add1_lt_of_lt hx

private theorem extend_stack_compact_fill
    {Γ : Env} {Q : Cont []} {X : XPost}
    {h : FullHdr} {vals vals3 : List (BitVec 8)} {fl ext : List (BitVec 32)}
    {R : Mem 64 → Prop} {m3 : Mem 64} {hp start ncv : BitVec 64}
    (hmv : h.max_vars.toNat < 2 ^ 30)
    (hvl : vals.length = 2 * h.max_vars.toNat) (hvl3 : vals3.length = vals.length)
    (hstart_ext : start.toNat + 1 + ncv.toNat ≤ ext.length)
    (hm3 : (Eq (h.At hp) ⋆ array (t := i8) h.values vals3 ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.extend_stk ext ⋆ R) m3)
    {Jc : Cont []}
    (hJc : ∀ (st : List (BitVec 8)) (m' : Mem 64),
      st.length = vals.length ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values st ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.extend_stk ext ⋆ R) m' → Jc () m') :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Js =>
          Blocks.cons
            (fun p =>
              Expr.let_ (op2 (.cmp CmpOp.ult i64 .bool rfl) (.var p.snd.fst) (.var h.max_vars))
                fun p_2 =>
                Expr.jnz (Arg.var p_2.fst)
                  (Expr.group (sig := [[i64]])
                    (fun _Js_1 =>
                      Blocks.cons
                        (fun p_3 =>
                          Expr.group (sig := [[i64]])
                            (fun _Js_2 =>
                              Blocks.cons
                                (fun p_4 =>
                                  Expr.let_ (op2 (.add i64) (.var p.snd.fst) (.imm 1#64)) fun p =>
                                    Expr.jump Js.fst (Arg.var p_4.fst, Arg.var p.fst, PUnit.unit))
                                Blocks.nil)
                            fun Js =>
                            Expr.let_ (op2 (.cmp CmpOp.eq i64 .bool rfl) (.var p.snd.fst)
                                (.var p_3.fst)) fun p_4 =>
                              Expr.jnz (Arg.var p_4.fst)
                                (Expr.let_ (op2 (.add i64) (.var p.fst) (.imm 1#64)) fun p =>
                                  Expr.jump Js.fst (Arg.var p.fst, PUnit.unit))
                                (Expr.let_ (op1 (.sext 32 64) (.imm 1#32)) fun p_5 =>
                                Expr.let_ (op2 (.shl i64) (.var p.snd.fst) (.var p_5.fst))
                                  fun p_6 =>
                                Expr.let_ (op2 (.add i64) (.var h.values) (.var p_6.fst))
                                  fun p_7 =>
                                Expr.let_ (op1 (.trunc 32 8) (.imm 1#32)) fun p_8 =>
                                Expr.store (Arg.var p_8.fst) (Arg.var p_7.fst)
                                  (Expr.let_ (op1 (.sext 32 64) (.imm 1#32)) fun p_9 =>
                                  Expr.let_ (op2 (.shl i64) (.var p.snd.fst) (.var p_9.fst))
                                    fun p_10 =>
                                  Expr.let_ (op2 (.or i64) (.var p_10.fst) (.imm 1#64))
                                    fun p_11 =>
                                  Expr.let_ (op2 (.add i64) (.var h.values) (.var p_11.fst))
                                    fun p_12 =>
                                  Expr.let_ (op1 (.neg i32) (.imm 1#32)) fun p_13 =>
                                  Expr.let_ (op1 (.trunc 32 8) (.var p_13.fst)) fun p_14 =>
                                  Expr.store (Arg.var p_14.fst) (Arg.var p_12.fst)
                                    (Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))))
                        Blocks.nil)
                    fun Js =>
                    Expr.let_ (op2 (.cmp CmpOp.ult i64 .bool rfl) (.var p.fst) (.var ncv))
                      fun p_3 =>
                      Expr.jnz (Arg.var p_3.fst)
                        (Expr.let_ (op2 (.add i64) (.var start) (.imm 1#64)) fun p_4 =>
                        Expr.let_ (op2 (.add i64) (.var p_4.fst) (.var p.fst)) fun p =>
                        Expr.let_ (op2 (.mul i64) (.var p.fst) (.imm 4#64)) fun p =>
                        Expr.let_ (op2 (.add i64) (.var h.extend_stk) (.var p.fst)) fun p =>
                        Expr.load i32 (Arg.var p.fst) fun ld =>
                        Expr.let_ (op1 (.zext 32 64) (.var ld)) fun p =>
                        Expr.jump Js.fst (Arg.var p.fst, PUnit.unit))
                        (Expr.jump Js.fst (Arg.var h.max_vars, PUnit.unit)))
                  (Expr.jump Jc PUnit.unit))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0#64, Arg.imm 0#64, PUnit.unit)) m3 := by
  refine wp_loop_inv (ts := [i64, i64])
    (fun (j, g, ()) m4 =>
      j.toNat ≤ ncv.toNat ∧ g.toNat ≤ h.max_vars.toNat ∧
      ∃ vals4 : List (BitVec 8), vals4.length = vals.length ∧
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals4 ⋆ array (t := i32) h.flags fl ⋆
          array (t := i32) h.extend_stk ext ⋆ R) m4)
    (fun (_, g, ()) _ => h.max_vars.toNat - g.toNat) ?_ ?_
  · intro J4 hLoop4
    sym =>
      fsteps
      ftactic => exact ⟨Nat.zero_le _, Nat.zero_le _, vals3, hvl3, hm3⟩
  · rintro J4 ⟨j, g, ⟨⟩⟩ m4 ⟨hj_le, hg_le, vals4, hvl4, hm4⟩ hLoop4
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hg_lt : g.toNat < h.max_vars.toNat := by assumption
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state_pure (ts := [i64]) (α := BitVec 64) (fun x => (x, ()))
                (fun nxt => j.toNat < ncv.toNat ∨ nxt = h.max_vars) ?_ ?_
              · intro _ nxt hnxt
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_state1 (t := i64) (α := BitVec 64 × List (BitVec 8)) Prod.fst
                      (fun ⟨j', vals4a⟩ m4a =>
                        j'.toNat ≤ ncv.toNat ∧ vals4a.length = vals.length ∧
                        (Eq (h.At hp) ⋆ array (t := i8) h.values vals4a ⋆
                          array (t := i32) h.flags fl ⋆
                          array (t := i32) h.extend_stk ext ⋆ R) m4a) ?_ ?_
                    · rintro _ ⟨j', vals4a⟩ m4a ⟨hj', hvl4a, hm4a⟩
                      have hg1 := bv64_add1_toNat_lt hg_lt
                      sym =>
                        fsteps
                        · ftactic =>
                            change h.max_vars.toNat - (g + 1#64).toNat < h.max_vars.toNat - g.toNat
                            rw [hg1]; exact Nat.sub_lt_sub_left hg_lt (Nat.lt_succ_self _)
                        · ftactic =>
                            exact ⟨hj',
                              by
                                change (g + 1#64).toNat ≤ h.max_vars.toNat
                                rw [hg1]; exact Nat.succ_le_of_lt hg_lt,
                              vals4a, hvl4a, hm4a⟩
                    · intro Jg hJg
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hgn : g = nxt := by assumption
                            have hj_lt : j.toNat < ncv.toNat :=
                              hnxt.elim id fun hne =>
                                absurd (congrArg BitVec.toNat (hgn.trans hne)) (Nat.ne_of_lt hg_lt)
                            exact hJg (j + 1#64, vals4) m4
                              ⟨by
                                  rw [bv64_add1_toNat_lt hj_lt]; exact Nat.succ_le_of_lt hj_lt,
                                hvl4, hm4⟩
                        · ftactic =>
                            have hg63 : g.toNat < 2 ^ 63 :=
                              Nat.lt_trans (Nat.lt_trans hg_lt hmv) (by decide)
                            have hg_shl : (g <<< (1 : Nat)).toNat = 2 * g.toNat :=
                              bv64_shl1_lt63_toNat hg63
                            have hg_or1 : ((g <<< (1 : Nat)) ||| 1#64).toNat = 2 * g.toNat + 1 :=
                              bv64_shl1_or1_toNat hg63
                            sym =>
                              fsteps
                              ftactic =>
                                refine hJg (j, ((vals4.set ((g <<< (1 : Nat)).toNat / 1) 1#8).set
                                    (((g <<< (1 : Nat)) ||| 1#64).toNat / 1)
                                    (BitVec.setWidth 8 (-1#32))))
                                  _ ⟨hj_le, by simp [hvl4], ?_⟩
                                framecalc
              · intro Jnxt hJnxt
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hj_lt : j.toNat < ncv.toNat := by assumption
                      have hs1j : start.toNat + 1 + j.toNat < ext.length :=
                        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) hstart_ext
                      sym =>
                        fsteps
                        ftactic => exact Or.inl hj_lt
                  · ftactic => exact Or.inr rfl
      · ftactic => exact hJc vals4 m4 ⟨hvl4, hm4⟩

private theorem extend_stack_pw
    {Γ : Env} {Q : Cont []} {X : XPost}
    {h : FullHdr} {vals vals2 : List (BitVec 8)} {fl ext : List (BitVec 32)}
    {R : Mem 64 → Prop} {m2 : Mem 64} {hp start endp : BitVec 64} {head : BitVec 32}
    (hvl : vals.length = 2 * h.max_vars.toNat) (hvl2 : vals2.length = vals.length)
    (hstart_lt : start.toNat < endp.toNat) (hend_ext : endp.toNat ≤ ext.length)
    (hm2 : (Eq (h.At hp) ⋆ array (t := i8) h.values vals2 ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.extend_stk ext ⋆ R) m2)
    {Jend : Cont []}
    (hJend : ∀ (st : List (BitVec 8)) (m' : Mem 64),
      st.length = vals.length ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values st ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.extend_stk ext ⋆ R) m' → Jend () m') :
    wp Γ Q X
      (Expr.group (sig := [[.bool, i64]])
        (fun _Js =>
          Blocks.cons
            (fun p =>
              Expr.let_ (op2 (.and i32) (.var head) (.imm 2147483647#32)) fun p_1 =>
                Expr.group (sig := [[]])
                  (fun _Js_1 => Blocks.cons (fun _ => Expr.jump Jend PUnit.unit) Blocks.nil)
                  fun Js_1 =>
                  Expr.jnz (Arg.var p.fst)
                    (Expr.jump Js_1.fst PUnit.unit)
                    (Expr.let_ (op2 (.lshr i32) (.var p_1.fst) (.imm 1#32)) fun p =>
                    Expr.let_ (op1 (.zext 32 64) (.var p.fst)) fun p =>
                    Expr.let_ (op2 (.cmp CmpOp.ult i64 .bool rfl) (.var p.fst) (.var h.max_vars))
                      fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (Expr.let_ (op1 (.zext 32 64) (.var p_1.fst)) fun p =>
                        Expr.let_ (op2 (.add i64) (.var h.values) (.var p.fst)) fun p =>
                        Expr.let_ (op1 (.trunc 32 8) (.imm 1#32)) fun p_2 =>
                        Expr.store (Arg.var p_2.fst) (Arg.var p.fst)
                          (Expr.let_ (op2 (.xor i32) (.var p_1.fst) (.imm 1#32)) fun p =>
                          Expr.let_ (op1 (.zext 32 64) (.var p.fst)) fun p =>
                          Expr.let_ (op2 (.add i64) (.var h.values) (.var p.fst)) fun p =>
                          Expr.let_ (op1 (.neg i32) (.imm 1#32)) fun p_3 =>
                          Expr.let_ (op1 (.trunc 32 8) (.var p_3.fst)) fun p_4 =>
                          Expr.store (Arg.var p_4.fst) (Arg.var p.fst)
                            (Expr.jump Js_1.fst PUnit.unit)))
                        (Expr.jump Js_1.fst PUnit.unit)))
            Blocks.nil)
        fun Js =>
        Expr.group (sig := [[i64]])
          (fun Js_1 =>
            Blocks.cons
              (fun p =>
                Expr.let_ (op2 (.cmp CmpOp.ult i64 .bool rfl) (.var p.fst) (.var endp))
                  fun p_1 =>
                  Expr.jnz (Arg.var p_1.fst)
                    (Expr.let_ (op2 (.mul i64) (.var p.fst) (.imm 4#64)) fun p_2 =>
                    Expr.let_ (op2 (.add i64) (.var h.extend_stk) (.var p_2.fst)) fun p_3 =>
                    Expr.load i32 (Arg.var p_3.fst) fun ld =>
                    Expr.let_ (op2 (.and i32) (.var ld) (.imm 2147483647#32)) fun p_4 =>
                      Expr.group (sig := [[]])
                        (fun _Js_2 =>
                          Blocks.cons
                            (fun _ =>
                              Expr.let_ (op2 (.add i64) (.var p.fst) (.imm 1#64)) fun p =>
                                Expr.jump Js_1.fst (Arg.var p.fst, PUnit.unit))
                            Blocks.nil)
                        fun Js_2 =>
                        Expr.let_ (op2 (.lshr i32) (.var p_4.fst) (.imm 1#32)) fun p_5 =>
                        Expr.let_ (op1 (.zext 32 64) (.var p_5.fst)) fun p_6 =>
                        Expr.let_
                          (op2 (.cmp CmpOp.ult i64 .bool rfl) (.var p_6.fst) (.var h.max_vars))
                          fun p_7 =>
                          Expr.jnz (Arg.var p_7.fst)
                            (Expr.let_ (op1 (.zext 32 64) (.var p_4.fst)) fun p_8 =>
                            Expr.let_ (op2 (.add i64) (.var h.values) (.var p_8.fst)) fun p_9 =>
                            Expr.load i8 (Arg.var p_9.fst) fun ld =>
                            Expr.let_ (op1 (.trunc 32 8) (.imm 0#32)) fun p_10 =>
                            Expr.let_ (op1 (.sext 8 32) (.var ld)) fun p_11 =>
                            Expr.let_ (op1 (.sext 8 32) (.var p_10.fst)) fun p_12 =>
                            Expr.let_
                              (op2 (.cmp CmpOp.sgt i32 .bool rfl) (.var p_11.fst) (.var p_12.fst))
                              fun p_13 =>
                              Expr.jnz (Arg.var p_13.fst)
                                (Expr.jump Js.fst (Arg.imm true, Arg.var p.fst, PUnit.unit))
                                (Expr.jump Js_2.fst PUnit.unit))
                            (Expr.jump Js_2.fst PUnit.unit))
                    (Expr.jump Js.fst (Arg.imm false, Arg.var p.fst, PUnit.unit)))
              Blocks.nil)
          fun Js_1 => Expr.jump Js_1.fst (Arg.var start, PUnit.unit)) m2 := by
  refine wp_while_break_state
    (brkTs := [.bool, i64]) (lpTs := [i64])
    (fun x : Bool × BitVec 64 => (x.1, x.2, ()))
    (fun _ m3 => m3 = m2)
    (fun p : BitVec 64 => (p, ()))
    (fun p : BitVec 64 => endp.toNat - p.toNat)
    (fun p m3 => start.toNat ≤ p.toNat ∧ p.toNat ≤ endp.toNat ∧ m3 = m2) ?_ ?_ ?_
  · rintro B3 ⟨sat, _p⟩ m3 hm3
    subst m3
    rw [Blocks.get_here]; dsimp only
    refine wp_join_state0 (α := List (BitVec 8))
      (fun vals' m'' =>
        vals'.length = vals.length ∧
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals' ⋆
          array (t := i32) h.flags fl ⋆ array (t := i32) h.extend_stk ext ⋆ R) m'') ?_ ?_
    · rintro _ vals' m'' ⟨hvl', hm''⟩
      sym =>
        fsteps
        ftactic => exact hJend vals' m'' ⟨hvl', hm''⟩
    · intro J0 hJ0
      sym =>
        fsteps_nogrp
        · ftactic => exact hJ0 vals2 m2 ⟨hvl2, hm2⟩
        · ftactic =>
            dsimp only [lift2, Arg.val] at *
            let blk := head &&& pwLitMask
            have hblk_lt : (blk >>> 1#32).toNat < h.max_vars.toNat := by
              have hc : ((head &&& 2147483647#32) >>> 1#32).toNat % 2 ^ 64 <
                  h.max_vars.toNat := by assumption
              rw [Nat.mod_eq_of_lt (Nat.lt_trans ((head &&& 2147483647#32) >>> 1#32).isLt
                (by decide))] at hc
              exact hc
            have hblk_div : blk.toNat / 2 < h.max_vars.toNat := by
              rwa [bv32_lshr1_toNat] at hblk_lt
            have hblk_v : (BitVec.setWidth 64 blk).toNat < vals2.length := by
              rw [Common.bv32_setWidth64_toNat, hvl2, hvl]
              exact lt_two_mul_of_div2_lt hblk_div
            have hblk_x' : (blk ^^^ 1#32).toNat < vals2.length := by
              rw [hvl2, hvl]; exact bv32_xor1_lt hblk_div
            have hblk_x : (BitVec.setWidth 64 (blk ^^^ 1#32)).toNat < vals2.length := by
              rw [Common.bv32_setWidth64_toNat]; exact hblk_x'
            dsimp only [blk, pwLitMask] at hblk_lt hblk_v hblk_x hblk_x'
            sym =>
              fsteps
              ftactic =>
                refine hJ0
                  ((vals2.set (head &&& 2147483647#32).toNat 1#8).set
                    (head &&& 2147483647#32 ^^^ 1#32).toNat 255#8)
                  _ ⟨by simp [hvl2], ?_⟩
                framecalc
        · ftactic => exact hJ0 vals2 m2 ⟨hvl2, hm2⟩
  · rintro B3 L3 p m3 hB3 hL3 ⟨hp_ge, hp_le, hm3⟩
    subst m3
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p.toNat < endp.toNat := by assumption
          have hp_ext : p.toNat < ext.length := Nat.lt_of_lt_of_le hp_lt hend_ext
          have hp1 := bv64_add1_toNat_lt hp_lt
          refine wp_join_state0 (α := Unit) (fun _ m'' => m'' = m2) ?_ ?_
          · rintro _ ⟨⟩ m'' rfl
            sym =>
              fsteps
              · ftactic =>
                  change endp.toNat - (p + 1#64).toNat < endp.toNat - p.toNat
                  rw [hp1]; exact Nat.sub_lt_sub_left hp_lt (Nat.lt_succ_self _)
              · ftactic =>
                  exact ⟨by
                      change start.toNat ≤ (p + 1#64).toNat
                      rw [hp1]; exact Nat.le_trans hp_ge (Nat.le_succ _),
                    by
                      change (p + 1#64).toNat ≤ endp.toNat
                      rw [hp1]; exact Nat.succ_le_of_lt hp_lt,
                    rfl⟩
          · intro Js hJs
            sym =>
              fsteps_nogrp
              · ftactic => exact hB3 (true, p) m2 rfl
              · ftactic => exact hJs () m2 rfl
              · ftactic => exact hJs () m2 rfl
      · ftactic => exact hB3 (false, p) m2 rfl
  · rintro B3 L3 hB3 hL3
    sym =>
      fsteps
      ftactic => exact ⟨Nat.le_refl _, Nat.le_of_lt hstart_lt, rfl⟩

public theorem kissat_extend_stack_wp (Γ : Env) :
    ∀ xs m Q X, extendStackSpec xs m Q X →
      Func.wp Γ kissat_extend_stack_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vals, fl, ext, R, hok, hm, hQ⟩
  have hmv := hok.mv_bound
  have hec := hok.ec_bound
  have hel := hok.el_le
  have hvl := hok.vals_len
  have hfl := hok.fl_len
  have hex := hok.ext_len
  dsimp only [Func.wp, kissat_extend_stack_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (v, ()) m1 =>
          v.toNat ≤ h.max_vars.toNat ∧
          ∃ vals1 : List (BitVec 8), vals1.length = vals.length ∧
            (Eq (h.At hp) ⋆ array (t := i8) h.values vals1 ⋆
              array (t := i32) h.flags fl ⋆ array (t := i32) h.extend_stk ext ⋆ R) m1)
        (fun (v, ()) _ => h.max_vars.toNat - v.toNat)
        ?_ ?_
      · intro J1 hLoop1
        sym =>
          fsteps
          ftactic => exact ⟨Nat.zero_le _, vals, rfl, hm⟩
      · intro J1 ⟨v, ⟨⟩⟩ m1 ⟨hv_le, vals1, hvl1, hm1⟩ ih1
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hv_lt : v.toNat < h.max_vars.toNat := by assumption
              have hv_fl : v.toNat < fl.length := by rw [hfl]; exact hv_lt
              have hv63 : v.toNat < 2 ^ 63 := Nat.lt_trans (Nat.lt_trans hv_lt hmv) (by decide)
              have hv1 := bv64_add1_toNat_lt hv_lt
              have hv_shl : (v <<< (1#64).toNat).toNat < vals1.length := by
                rw [show (1#64 : BitVec 64).toNat = 1 from rfl, bv64_shl1_lt63_toNat hv63,
                  hvl1, hvl]
                exact two_mul_lt_of_lt hv_lt
              have hv_or1 : ((v <<< (1#64).toNat) ||| 1#64).toNat < vals1.length := by
                rw [show (1#64 : BitVec 64).toNat = 1 from rfl, bv64_shl1_or1_toNat hv63,
                  hvl1, hvl]
                exact two_mul_add1_lt_of_lt hv_lt
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state0 (α := List (BitVec 8))
                    (fun vals1a m1a =>
                      vals1a.length = vals.length ∧
                      (Eq (h.At hp) ⋆ array (t := i8) h.values vals1a ⋆
                        array (t := i32) h.flags fl ⋆ array (t := i32) h.extend_stk ext ⋆ R) m1a)
                    ?_ ?_
                  · rintro _ vals1a m1a ⟨hvl1a, hm1a⟩
                    sym =>
                      fsteps
                      · ftactic =>
                          change h.max_vars.toNat - (v + 1#64).toNat < h.max_vars.toNat - v.toNat
                          rw [hv1]; exact Nat.sub_lt_sub_left hv_lt (Nat.lt_succ_self _)
                      · ftactic =>
                          exact ⟨by
                              change (v + 1#64).toNat ≤ h.max_vars.toNat
                              rw [hv1]; exact Nat.succ_le_of_lt hv_lt,
                            vals1a, hvl1a, hm1a⟩
                  · intro Jk hJk
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_state0 (α := Unit)
                          (fun _ m' => m' = m1) ?_ ?_
                        · rintro _ ⟨⟩ m' rfl
                          sym =>
                            fsteps
                            ftactic =>
                              exact hJk ((vals1.set ((v <<< 1).toNat / 1) 1#8).set
                                ((v <<< 1 ||| 1#64).toNat / 1) 255#8) _
                                ⟨by simp [hvl1], by framecalc⟩
                        · intro Js hJs
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                sym =>
                                  fsteps
                                  ftactic => exact hJs () m1 rfl
                            · ftactic =>
                                sym =>
                                  fsteps
                                  ftactic => exact hJs () m1 rfl
                            · ftactic =>
                                sym =>
                                  fsteps
                                  ftactic => exact hJk vals1 m1 ⟨hvl1, hm1⟩
          · ftactic =>
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_loop_inv (ts := [i64])
                    (fun (endp, ()) m2 =>
                      endp.toNat ≤ h.extend_len.toNat ∧
                      ∃ vals2 : List (BitVec 8), vals2.length = vals.length ∧
                        (Eq (h.At hp) ⋆ array (t := i8) h.values vals2 ⋆
                          array (t := i32) h.flags fl ⋆
                          array (t := i32) h.extend_stk ext ⋆ R) m2)
                    (fun (endp, ()) _ => endp.toNat)
                    ?_ ?_
                  · intro J2 hLoop2
                    sym =>
                      fsteps
                      ftactic => exact ⟨Nat.le_refl _, vals1, hvl1, hm1⟩
                  · intro J2 ⟨endp, ⟨⟩⟩ m2 ⟨hend_le, vals2, hvl2, hm2⟩ ih2
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hend_pos : 0 < endp.toNat := by assumption
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_while_break_state
                                (brkTs := [i64]) (lpTs := [i64])
                                (α := BitVec 64) (β := BitVec 64)
                                (fun st => (st, ()))
                                (fun st m' => st.toNat < endp.toNat ∧ m' = m2)
                                (fun st => (st, ()))
                                (fun st => st.toNat)
                                (fun st m' => st.toNat ≤ endp.toNat ∧ m' = m2)
                                ?_ ?_ ?_
                              · rintro B start m' ⟨hstart_lt, hm_eq⟩
                                subst m'
                                rw [Blocks.get_here]; dsimp only
                                have hstart_el : start.toNat ≤ h.extend_len.toNat :=
                                  Nat.le_trans (Nat.le_of_lt hstart_lt) hend_le
                                have hstart_ec : start.toNat < h.extend_cap.toNat :=
                                  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hstart_lt hend_le) hel
                                have hstart_ext : start.toNat < ext.length := hex ▸ hstart_ec
                                have hstart30 : start.toNat < 2 ^ 30 := Nat.lt_trans hstart_ec hec
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_join_state0 (α := List (BitVec 8))
                                      (fun vals2a m2a =>
                                        vals2a.length = vals.length ∧
                                        (Eq (h.At hp) ⋆ array (t := i8) h.values vals2a ⋆
                                          array (t := i32) h.flags fl ⋆
                                          array (t := i32) h.extend_stk ext ⋆ R) m2a)
                                      ?_ ?_
                                    · rintro _ vals2a m2a ⟨hvl2a, hm2a⟩
                                      sym =>
                                        fsteps
                                        · ftactic => exact hstart_lt
                                        · ftactic => exact ⟨hstart_el, vals2a, hvl2a, hm2a⟩
                                    · intro Jend hJend
                                      have hs_idx1 : start.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                          start.toNat :=
                                        idx_mul4_div4 (Nat.lt_trans
                                          (Nat.mul_lt_mul_of_pos_left hstart30 (by decide))
                                          (by decide))
                                      have hs_idx2 : (start * 4#64).toNat / 4 = start.toNat :=
                                        bv64_mul4_div4 hstart30
                                      let head := ext[start.toNat]'hstart_ext
                                      let ncv := BitVec.setWidth 64 (head &&& extCntMask)
                                      have hncv_lt : ncv.toNat < 2 ^ 30 := by
                                        dsimp only [ncv, extCntMask]
                                        rw [Common.bv32_setWidth64_toNat]
                                        exact bv32_and_cnt_lt head
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            refine wp_join_state0 (α := List (BitVec 8))
                                              (fun vals2a m2a =>
                                                vals2a.length = vals.length ∧
                                                (Eq (h.At hp) ⋆ array (t := i8) h.values vals2a ⋆
                                                  array (t := i32) h.flags fl ⋆
                                                  array (t := i32) h.extend_stk ext ⋆ R) m2a)
                                              ?_ ?_
                                            · rintro _ vals2a m2a ⟨hvl2a, hm2a⟩
                                              sym =>
                                                fsteps
                                                ftactic => exact hJend vals2a m2a ⟨hvl2a, hm2a⟩
                                            · intro Jc hJc
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hstart_ncv_lt64 :
                                                        start.toNat + 1 + ncv.toNat < 2 ^ 64 :=
                                                      Nat.lt_trans
                                                        (Nat.add_lt_add
                                                          (Nat.add_lt_add_right hstart30 1) hncv_lt)
                                                        (by decide)
                                                    have hstart_ncv : start.toNat + 1 + ncv.toNat ≤
                                                        endp.toNat :=
                                                      ncv_le_endp_of_hc (hs_idx1 := hs_idx1)
                                                        hstart_ncv_lt64 (by assumption)
                                                    have hncv_le_mv :
                                                        ncv.toNat ≤ h.max_vars.toNat :=
                                                      ncv_le_mv_of_hc (hs_idx1 := hs_idx1)
                                                        (by assumption)
                                                    have hstart_ncv_ext :
                                                        start.toNat + 1 + ncv.toNat ≤ ext.length :=
                                                      hex ▸ Nat.le_trans hstart_ncv
                                                        (Nat.le_trans hend_le hel)
                                                    refine wp_loop_inv (ts := [i64])
                                                      (fun (k, ()) m3 =>
                                                        k.toNat ≤ ncv.toNat ∧
                                                        ∃ vals3 : List (BitVec 8),
                                                          vals3.length = vals.length ∧
                                                          (Eq (h.At hp) ⋆
                                                            array (t := i8) h.values vals3 ⋆
                                                            array (t := i32) h.flags fl ⋆
                                                            array (t := i32) h.extend_stk ext ⋆
                                                            R) m3)
                                                      (fun (k, ()) _ => k.toNat) ?_ ?_
                                                    · intro J3 hLoop3
                                                      sym =>
                                                        fsteps
                                                        ftactic =>
                                                          exact ⟨by simp only [hs_idx2]
                                                                    exact Nat.le_refl _,
                                                            vals2, hvl2, hm2⟩
                                                    · rintro J3 ⟨k, ⟨⟩⟩ m3
                                                        ⟨hk_le, vals3, hvl3, hm3⟩ hLoop3
                                                      rw [Blocks.get_here]; dsimp only
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            have hk_pos : 0 < k.toNat := by
                                                              assumption
                                                            have hk1_lt_k : (k - 1#64).toNat <
                                                                k.toNat := by
                                                              rw [bv64_sub1_toNat hk_pos]
                                                              exact Nat.sub_lt hk_pos (by decide)
                                                            have hk1_lt_ncv : (k - 1#64).toNat <
                                                                ncv.toNat :=
                                                              Nat.lt_of_lt_of_le hk1_lt_k hk_le
                                                            have hk1_lt_mv : (k - 1#64).toNat <
                                                                h.max_vars.toNat :=
                                                              Nat.lt_of_lt_of_le hk1_lt_ncv
                                                                hncv_le_mv
                                                            have hs1k : (start.toNat + 1 +
                                                                (k - 1#64).toNat) <
                                                                ext.length :=
                                                              Nat.lt_of_lt_of_le
                                                                (Nat.add_lt_add_left hk1_lt_ncv _)
                                                                hstart_ncv_ext
                                                            have hs1k30 : start.toNat + 1 +
                                                                (k - 1#64).toNat < 2 ^ 30 :=
                                                              Nat.lt_trans (hex ▸ hs1k) hec
                                                            have hs1k_idx :=
                                                              start1_k1_idx hstart30 hs1k30
                                                            sym =>
                                                              fsteps_nogrp
                                                              ftactic =>
                                                                refine wp_join_state0
                                                                  (α := List (BitVec 8))
                                                                  (fun vals3a m3a =>
                                                                    vals3a.length = vals.length ∧
                                                                    (Eq (h.At hp) ⋆
                                                                      array (t := i8) h.values
                                                                        vals3a ⋆
                                                                      array (t := i32) h.flags
                                                                        fl ⋆
                                                                      array (t := i32) h.extend_stk
                                                                        ext ⋆ R) m3a)
                                                                  ?_ ?_
                                                                · rintro _ vals3a m3a
                                                                    ⟨hvl3a, hm3a⟩
                                                                  sym =>
                                                                    fsteps
                                                                    · ftactic =>
                                                                        change (k - 1#64).toNat <
                                                                          k.toNat
                                                                        exact hk1_lt_k
                                                                    · ftactic =>
                                                                        exact ⟨by
                                                                            change
                                                                              (k - 1#64).toNat ≤
                                                                              ncv.toNat
                                                                            exact Nat.le_of_lt
                                                                              hk1_lt_ncv,
                                                                          vals3a, hvl3a, hm3a⟩
                                                                · intro Js1 hJs1
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    · ftactic =>
                                                                        let ovBv :=
                                                                          ext[((start + 1#64 +
                                                                            (k - 1#64)) *
                                                                            4#64).toNat / 4]'(by
                                                                              rw [hs1k_idx]
                                                                              exact hs1k)
                                                                        have hov_lt : ovBv.toNat <
                                                                            h.max_vars.toNat :=
                                                                          ov_lt_of_hc (hs1k := hs1k)
                                                                            hk_pos hs1k30 hs1k_idx
                                                                            (by assumption)
                                                                        have hk1_63 :
                                                                            (k - 1#64).toNat <
                                                                            2 ^ 63 :=
                                                                          Nat.lt_trans
                                                                            (Nat.lt_trans
                                                                              hk1_lt_mv hmv)
                                                                            (by decide)
                                                                        have hk1_shl :
                                                                            ((k - 1#64) <<<
                                                                              (1 : Nat)).toNat =
                                                                            2 * (k - 1#64).toNat :=
                                                                          bv64_shl1_lt63_toNat
                                                                            hk1_63
                                                                        have hk1_or1 :
                                                                            (((k - 1#64) <<<
                                                                              (1 : Nat)) |||
                                                                              1#64).toNat =
                                                                            2 * (k - 1#64).toNat +
                                                                              1 :=
                                                                          bv64_shl1_or1_toNat hk1_63
                                                                        have hov30 :=
                                                                          Nat.lt_trans hov_lt hmv
                                                                        have hov_shl :
                                                                            ((BitVec.setWidth 64
                                                                              ovBv) <<<
                                                                              (1 : Nat)).toNat =
                                                                            2 * ovBv.toNat :=
                                                                          bv32_zext64_shl1 hov30
                                                                        have hov_or1 :
                                                                            (((BitVec.setWidth 64
                                                                              ovBv) <<<
                                                                              (1 : Nat)) |||
                                                                              1#64).toNat =
                                                                            2 * ovBv.toNat + 1 :=
                                                                          bv32_zext64_shl1_or1 hov30
                                                                        sym =>
                                                                          fsteps
                                                                          ftactic =>
                                                                            have hk1_shl_lt :=
                                                                              vals_shl_lt
                                                                                (hvl3.trans hvl)
                                                                                hk1_shl hk1_lt_mv
                                                                            have hk1_or1_lt :=
                                                                              vals_or1_lt
                                                                                (hvl3.trans hvl)
                                                                                hk1_or1 hk1_lt_mv
                                                                            let iShl :=
                                                                              ((BitVec.setWidth 64
                                                                                ovBv) <<<
                                                                                (1 : Nat)).toNat / 1
                                                                            let iOr1 :=
                                                                              (((BitVec.setWidth 64
                                                                                ovBv) <<<
                                                                                (1 : Nat)) |||
                                                                                1#64).toNat / 1
                                                                            let vShl :=
                                                                              vals3[((k - 1#64) <<<
                                                                                (1 : Nat)).toNat /
                                                                                1]'hk1_shl_lt
                                                                            let vOr1 :=
                                                                              vals3[(((k - 1#64) <<<
                                                                                (1 : Nat)) |||
                                                                                1#64).toNat /
                                                                                1]'hk1_or1_lt
                                                                            refine hJs1
                                                                              ((vals3.set iShl
                                                                                vShl).set iOr1 vOr1)
                                                                              _ ⟨by simp [hvl3], ?_⟩
                                                                            framecalc
                                                                    · ftactic =>
                                                                        exact hJs1 vals3 m3
                                                                          ⟨hvl3, hm3⟩
                                                        · ftactic =>
                                                            exact extend_stack_compact_fill hmv hvl
                                                              hvl3 (by
                                                                simp only [hs_idx2]
                                                                exact hstart_ncv_ext)
                                                              hm3 (fun st m' hst => hJc st m' hst)
                                                · ftactic =>
                                                    sym =>
                                                      fsteps
                                                      ftactic => exact hJc vals2 m2 ⟨hvl2, hm2⟩
                                                · ftactic =>
                                                    sym =>
                                                      fsteps
                                                      ftactic => exact hJc vals2 m2 ⟨hvl2, hm2⟩
                                        · ftactic =>
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  exact extend_stack_pw hvl hvl2 hstart_lt
                                                    (hex ▸ Nat.le_trans hend_le hel) hm2
                                                    (fun st m' hst => hJend st m' hst)
                              · rintro B L start m' hB hL ⟨hstart_le, hm_eq⟩
                                subst m'
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hs_pos : 0 < start.toNat := by assumption
                                      exact ⟨by
                                          change (start - 1#64).toNat < endp.toNat
                                          rw [bv64_sub1_toNat hs_pos]
                                          exact Nat.lt_of_lt_of_le (Nat.sub_lt hs_pos (by decide))
                                            hstart_le,
                                        rfl⟩
                                  · ftactic =>
                                      have hs_pos : 0 < start.toNat := by assumption
                                      change (start - 1#64).toNat < start.toNat
                                      rw [bv64_sub1_toNat hs_pos]
                                      exact Nat.sub_lt hs_pos (by decide)
                                  · ftactic =>
                                      have hs_pos : 0 < start.toNat := by assumption
                                      exact ⟨by
                                          change (start - 1#64).toNat ≤ endp.toNat
                                          rw [bv64_sub1_toNat hs_pos]
                                          exact Nat.le_trans (Nat.sub_le _ _) hstart_le,
                                        rfl⟩
                                  · ftactic =>
                                      have hs_not : ¬ 0 < start.toNat := by assumption
                                      exact ⟨Nat.eq_zero_of_not_pos hs_not ▸ hend_pos, rfl⟩
                              · intro B L hB hL
                                sym =>
                                  fsteps
                                  ftactic => exact ⟨Nat.le_refl _, rfl⟩
                      · ftactic =>
                          sym =>
                            fsteps
                            ftactic => exact hQ vals2 m2 hvl2 hm2

end LeanQbe.T.Examples.Kissat.Proofs.Extend
