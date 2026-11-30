/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_extend_stack
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Extend.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_extend_stack` (`Proofs.Extend.kissat_extend_stack`)
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.Proofs.Extend

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Src.Extend

private theorem extend_stack_compact_fill
    {Γ : Env} {Q : Cont []} {X : XPost}
    {h : FullHdr} {vals vals3 : List (BitVec 8)} {fl ext : List (BitVec 32)}
    {R : Mem 64 → Prop} {m3 : Mem 64} {hp start ncv : BitVec 64}
    (hmv : h.max_vars.toNat < 2 ^ 30)
    (hvl : vals.length = 2 * h.max_vars.toNat) (hvl3 : vals3.length = vals.length)
    (hstart_ext : start.toNat + 1 + ncv.toNat ≤ ext.length)
    (hncv_le_mv : ncv.toNat ≤ h.max_vars.toNat)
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
                      sym =>
                        fsteps
                        · ftactic => bv_omega
                        · ftactic => exact ⟨hj', by bv_omega, vals4a, hvl4a, hm4a⟩
                    · intro Jg hJg
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hgn : g = nxt := by assumption
                            have hj_lt : j.toNat < ncv.toNat := by
                              rcases hnxt with h | rfl
                              · exact h
                              · exfalso; rw [hgn] at hg_lt; omega
                            exact hJg (j + 1#64, vals4) m4 ⟨by bv_omega, hvl4, hm4⟩
                        · ftactic =>
                            have hg_shl : (g <<< (1 : Nat)).toNat = 2 * g.toNat :=
                              bv64_shl1_toNat (by omega)
                            have hg_or1 : ((g <<< (1 : Nat)) ||| 1#64).toNat = 2 * g.toNat + 1 :=
                              bv64_shl1_or1_toNat (by omega)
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
                      have hs1j : start.toNat + 1 + j.toNat < ext.length := by omega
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
              have hc' : ((head &&& 2147483647#32) >>> (1 : Nat)).toNat % 2 ^ 64 <
                  h.max_vars.toNat := by assumption
              have hlt32 := ((head &&& 2147483647#32) >>> (1 : Nat)).isLt
              rw [Nat.mod_eq_of_lt (by omega)] at hc'
              exact hc'
            have hblk_v : (BitVec.setWidth 64 blk).toNat < vals2.length := by
              rw [hvl2, bv_setWidth_toNat _ (by decide)]
              have := bv32_shr1_toNat blk; omega
            have hblk_x : (BitVec.setWidth 64 (blk ^^^ 1#32)).toNat < vals2.length := by
              rw [hvl2, bv_setWidth_toNat _ (by decide)]
              have := bv32_xor1_lt hblk_lt; omega
            have hblk_x' : (blk ^^^ 1#32).toNat < vals2.length := by
              rw [← bv_setWidth_toNat (w2 := 64) _ (by decide)]
              exact hblk_x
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
          have hp_ext : p.toNat < ext.length := by omega
          refine wp_join_state0 (α := Unit) (fun _ m'' => m'' = m2) ?_ ?_
          · rintro _ ⟨⟩ m'' rfl
            sym =>
              fsteps
              · ftactic => bv_omega
              · ftactic => exact ⟨by bv_omega, by bv_omega, rfl⟩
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
  unfold Func.wp kissat_extend_stack_body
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
              have hv_shl : (v <<< (1#64).toNat).toNat < vals1.length := by
                rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hvl1, hvl,
                  bv64_shl1_toNat (by omega)]
                omega
              have hv_or1 : ((v <<< (1#64).toNat) ||| 1#64).toNat < vals1.length := by
                rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hvl1, hvl,
                  bv64_shl1_or1_toNat (by omega)]
                omega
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
                      · ftactic => bv_omega
                      · ftactic => exact ⟨by bv_omega, vals1a, hvl1a, hm1a⟩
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
                          have hend_pos : 0 < endp.toNat := by
                            have hc' : (0#64 : BitVec 64).toNat < endp.toNat := by assumption
                            simpa using hc'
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
                                have hstart_ext : start.toNat < ext.length := by
                                  rw [hex]; omega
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
                                        · ftactic => bv_omega
                                        · ftactic => exact ⟨by omega, vals2a, hvl2a, hm2a⟩
                                    · intro Jend hJend
                                      have hs_idx1 : start.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                          start.toNat := by bv_omega
                                      have hs_idx2 : (start * 4#64).toNat / 4 = start.toNat := by
                                        bv_omega
                                      let head := ext[start.toNat]'hstart_ext
                                      let ncv := BitVec.setWidth 64 (head &&& extCntMask)
                                      have hncv_lt : ncv.toNat < 2 ^ 30 := by
                                        dsimp only [ncv]
                                        rw [bv_setWidth_toNat _ (by decide)]
                                        exact bv32_and_cnt_lt _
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
                                                    have hstart_ncv : start.toNat + 1 + ncv.toNat ≤
                                                        endp.toNat := by
                                                      have hc' : (start.toNat + (1#64).toNat +
                                                          (ext[start.toNat * (4 % 2 ^ 64) %
                                                            2 ^ 64 / 4]'(by
                                                              rw [hs_idx1]; exact hstart_ext) &&&
                                                          1073741823#32).toNat) % 2 ^ 64 ≤
                                                          endp.toNat := by
                                                        assumption
                                                      simp only [hs_idx1,
                                                        show (1#64 : BitVec 64).toNat = 1
                                                          from rfl] at hc'
                                                      dsimp only [ncv, head]
                                                      rw [bv_setWidth_toNat _ (by decide)]
                                                      have := bv32_and_cnt_lt
                                                        (ext[start.toNat]'hstart_ext)
                                                      unfold extCntMask at this ⊢
                                                      have hlt64 : start.toNat + 1 +
                                                          (ext[start.toNat]'hstart_ext &&&
                                                            1073741823#32).toNat < 2 ^ 64 := by
                                                        have := hstart_lt; have := hend_le
                                                        have := hel; have := hec
                                                        omega
                                                      rw [Nat.mod_eq_of_lt hlt64] at hc'
                                                      omega
                                                    have hncv_le_mv :
                                                        ncv.toNat ≤ h.max_vars.toNat := by
                                                      have hc' : (ext[start.toNat * (4 % 2 ^ 64) %
                                                          2 ^ 64 / 4]'(by
                                                            rw [hs_idx1]; exact hstart_ext) &&&
                                                          1073741823#32).toNat % 2 ^ 64 ≤
                                                          h.max_vars.toNat := by
                                                        assumption
                                                      simp only [hs_idx1] at hc'
                                                      dsimp only [ncv, head]
                                                      rw [bv_setWidth_toNat _ (by decide)]
                                                      have := bv32_and_cnt_lt
                                                        (ext[start.toNat]'hstart_ext)
                                                      unfold extCntMask at this ⊢
                                                      rw [Nat.mod_eq_of_lt (by omega)] at hc'
                                                      omega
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
                                                              have hc' :
                                                                  (0#64).toNat < k.toNat := by
                                                                assumption
                                                              simpa using hc'
                                                            have hs1k : (start.toNat + 1 +
                                                                (k - 1#64).toNat) <
                                                                ext.length := by
                                                              rw [hex]; bv_omega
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
                                                                    · ftactic => bv_omega
                                                                    · ftactic =>
                                                                        exact ⟨by bv_omega, vals3a,
                                                                          hvl3a, hm3a⟩
                                                                · intro Js1 hJs1
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    · ftactic =>
                                                                        let ovBv :=
                                                                          ext[((start + 1#64 +
                                                                            (k - 1#64)) *
                                                                            4#64).toNat / 4]'(by
                                                                              rw [hex]; bv_omega)
                                                                        have hov_lt : ovBv.toNat <
                                                                            h.max_vars.toNat := by
                                                                          have hc' :
                                                                              ext[(start.toNat + 1 +
                                                                                (2 ^ 64 -
                                                                                  1 % 2 ^ 64 +
                                                                                  k.toNat)) %
                                                                                2 ^ 64 *
                                                                                (4 % 2 ^ 64) %
                                                                                2 ^ 64 /
                                                                                4].toNat % 2 ^ 64 <
                                                                                h.max_vars.toNat :=
                                                                              by assumption
                                                                          have hidx :
                                                                              (start.toNat + 1 +
                                                                                (2 ^ 64 -
                                                                                  1 % 2 ^ 64 +
                                                                                  k.toNat)) %
                                                                                2 ^ 64 *
                                                                                (4 % 2 ^ 64) %
                                                                                2 ^ 64 / 4 =
                                                                              ((start + 1#64 +
                                                                                (k - 1#64)) *
                                                                                4#64).toNat / 4 :=
                                                                            by bv_omega
                                                                          simp only [hidx] at hc'
                                                                          have := ovBv.isLt
                                                                          dsimp only [ovBv] at *
                                                                          omega
                                                                        have hk1_shl :
                                                                            ((k - 1#64) <<<
                                                                              (1 : Nat)).toNat =
                                                                            2 * (k - 1#64).toNat :=
                                                                          bv64_shl1_toNat
                                                                            (by bv_omega)
                                                                        have hk1_or1 :
                                                                            (((k - 1#64) <<<
                                                                              (1 : Nat)) |||
                                                                              1#64).toNat =
                                                                            2 * (k - 1#64).toNat +
                                                                              1 :=
                                                                          bv64_shl1_or1_toNat
                                                                            (by bv_omega)
                                                                        have hov_shl :
                                                                            ((BitVec.setWidth 64
                                                                              ovBv) <<<
                                                                              (1 : Nat)).toNat =
                                                                            2 * ovBv.toNat :=
                                                                          bv64_shl1_toNat (by
                                                                            rw [bv_setWidth_toNat _
                                                                              (by decide)]
                                                                            omega)
                                                                        have hov_or1 :
                                                                            (((BitVec.setWidth 64
                                                                              ovBv) <<<
                                                                              (1 : Nat)) |||
                                                                              1#64).toNat =
                                                                            2 * ovBv.toNat + 1 :=
                                                                          bv64_shl1_or1_toNat (by
                                                                            rw [bv_setWidth_toNat _
                                                                              (by decide)]
                                                                            omega)
                                                                        sym =>
                                                                          fsteps
                                                                          ftactic =>
                                                                            have hk1_shl_lt :
                                                                                ((k - 1#64) <<<
                                                                                  (1 : Nat)).toNat /
                                                                                  1 <
                                                                                vals3.length := by
                                                                              rw [hvl3, hk1_shl]
                                                                              bv_omega
                                                                            have hk1_or1_lt :
                                                                                (((k - 1#64) <<<
                                                                                  (1 : Nat)) |||
                                                                                  1#64).toNat / 1 <
                                                                                vals3.length := by
                                                                              rw [hvl3, hk1_or1]
                                                                              bv_omega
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
                                                                calc start.toNat + 1 +
                                                                    (BitVec.setWidth 64
                                                                      (ext[(start * 4#64).toNat /
                                                                        4]'(by
                                                                          rw [hs_idx2]
                                                                          exact hstart_ext) &&&
                                                                      1073741823#32)).toNat
                                                                    = start.toNat + 1 +
                                                                        ncv.toNat := by
                                                                        simp only [hs_idx2]; rfl
                                                                  _ ≤ endp.toNat := hstart_ncv
                                                                  _ ≤ h.extend_len.toNat := hend_le
                                                                  _ ≤ h.extend_cap.toNat := hel
                                                                  _ = ext.length := hex.symm)
                                                              (by
                                                                simp only [hs_idx2]
                                                                exact hncv_le_mv)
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
                                                    (by omega) hm2
                                                    (fun st m' hst => hJend st m' hst)
                              · rintro B L start m' hB hL ⟨hstart_le, hm_eq⟩
                                subst m'
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hstart_pos : 0 < start.toNat := by
                                        have hc' : (0 : BitVec 64).toNat < start.toNat := by
                                          assumption
                                        simpa using hc'
                                      exact ⟨by bv_omega, rfl⟩
                                  · ftactic =>
                                      have hstart_pos : 0 < start.toNat := by
                                        have hc' : (0 : BitVec 64).toNat < start.toNat := by
                                          assumption
                                        simpa using hc'
                                      bv_omega
                                  · ftactic =>
                                      have hstart_pos : 0 < start.toNat := by
                                        have hc' : (0 : BitVec 64).toNat < start.toNat := by
                                          assumption
                                        simpa using hc'
                                      exact ⟨by bv_omega, rfl⟩
                                  · ftactic =>
                                      exact ⟨by omega, rfl⟩
                              · intro B L hB hL
                                sym =>
                                  fsteps
                                  ftactic => exact ⟨Nat.le_refl _, rfl⟩
                      · ftactic =>
                          sym =>
                            fsteps
                            ftactic => exact hQ vals2 m2 hvl2 hm2

end LeanQbe.T.Examples.Kissat.Proofs.Extend
