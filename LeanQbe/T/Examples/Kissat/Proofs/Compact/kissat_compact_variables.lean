/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_variables
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Compact.VarsState
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.PlainStepTactics
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof for `kissat_compact_variables` (`Proofs.Compact.kissat_compact_variables`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem vars_tail_if_wp (Γ : Env) (Q : Post [])
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (hp ncv tgt bst n_unass qsi' : BitVec 64) (h h1 : FullHdr) (R_tail : Mem 64 → Prop)
    (m0 : Mem 64) (Jt : Cont []) (hh1 : h1 = { h with
        trail_end := if h.cur_level = 0#64 then 0#64 else h.trail_end
        propagated := if h.cur_level = 0#64 then 0#64 else h.propagated
        unflushed := 0#64, confl_ref := 0xFFFFFFFF#64, confl_type := 0#64, q_search_idx := qsi'
        target_assigned := tgt, best_assigned := bst, cur_vars := ncv, unassigned := n_unass })
    (hm0 : (Eq (h1.toBytes.At hp) ⋆ R_tail) m0)
    (hJt : ∀ m' : Mem 64,
      (Eq ((compactVarsUpdHdr h ncv tgt bst n_unass qsi').toBytes.At hp) ⋆ R_tail) m' → Jt () m') :
    wp Γ Q X
      (Expr.load i64 (Arg.var hp) fun ld =>
        Expr.let_ (op2 (OpCode.cmp .ult i64 .bool rfl) (Arg.var ncv) (Arg.var ld)) fun p =>
          Expr.jnz (Arg.var (t := .bool) p.fst)
            (Expr.store (t := i64) (Arg.var ncv) (Arg.var hp)
              (Expr.let_ (op2 (OpCode.add i64) (Arg.var hp) (Arg.imm 768#64)) fun p =>
                Expr.load i64 (Arg.var p.fst) fun ld =>
                  Expr.let_ (op2 (OpCode.sub i64) (Arg.var ld) (Arg.var ncv)) fun p =>
                    Expr.let_ (op2 (OpCode.add i64) (Arg.var hp) (Arg.imm 784#64)) fun p_1 =>
                      Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_1.fst) (Expr.jump Jt ())))
            (Expr.jump Jt ()))
      m0 := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i hm_b2; subst hh1; have hc' : ncv.toNat < h.d.mv.toNat := hc
        rw [compactVarsUpdHdr_eq_shrink hc']; exact hm_b2
    · ftactic =>
        subst hh1; have hc' : ¬ ncv.toNat < h.d.mv.toNat := hc; rw [compactVarsUpdHdr_eq_keep hc']
        exact hm0

private def veAdd (x y : Arg Val i64) (k : Val i64 → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.let_ ⟨OpCode.add i64, (x, y, ())⟩ fun p => k p.fst
private def veMul (x y : Arg Val i64) (k : Val i64 → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.let_ ⟨OpCode.mul i64, (x, y, ())⟩ fun p => k p.fst
private def veZext (x : Arg Val i32) (k : Val i64 → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.let_ ⟨OpCode.zext 32 64, (x, ())⟩ fun p => k p.fst
private def veIdx4 (b : Val i64) (i : Arg Val i64) (k : Val i64 → Expr Val Cont []) :
    Expr Val Cont [] := veMul i (Arg.imm 4) fun q => veAdd (Arg.var b) (Arg.var q) k
private def veIdxZ4 (b : Val i64) (i : Val i32) (k : Val i64 → Expr Val Cont []) :
    Expr Val Cont [] := veZext (Arg.var i) fun z => veIdx4 b (Arg.var z) k
private def veLdZ32 (b : Val i64) (i : Val i32) (k : Val i32 → Expr Val Cont []) :
    Expr Val Cont [] := veIdxZ4 b i fun a => Expr.load i32 (Arg.var a) k
private def veStHp (hp : Val i64) (off : BitVec 64) (v : Arg Val i64) (k : Expr Val Cont []) :
    Expr Val Cont [] :=
  veAdd (Arg.var hp) (Arg.imm off) fun p => Expr.store (t := i64) v (Arg.var p) k
private def veLdHp (hp : Val i64) (off : BitVec 64) (k : Val i64 → Expr Val Cont []) :
    Expr Val Cont [] := veAdd (Arg.var hp) (Arg.imm off) fun p => Expr.load i64 (Arg.var p) k
private def veCmp32 (op : CmpOp) (x y : Arg Val i32) (k : Val Ty.bool → Expr Val Cont []) :
    Expr Val Cont [] := Expr.let_ ⟨OpCode.cmp op i32 Ty.bool rfl, (x, y, ())⟩ fun p => k p.fst
private def veCmp64 (op : CmpOp) (x y : Arg Val i64) (k : Val Ty.bool → Expr Val Cont []) :
    Expr Val Cont [] := Expr.let_ ⟨OpCode.cmp op i64 Ty.bool rfl, (x, y, ())⟩ fun p => k p.fst

private theorem vars_mf_loop_wp (Γ : Env) (Q : Post [])
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (h : FullHdr) (vs : ArrVals) (old_cv ncv : BitVec 64)
    (R_mf : Mem 64 → Prop) (m : Mem 64) (J_mf : Cont [i64, i8, i64])
    (hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (hL : VarsArrLens h vs)
    (hstk_lt : ∀ k < ncv.toNat, k ≤ (vs.work_stk2[k]?.getD 0#32).toNat ∧
      (vs.work_stk2[k]?.getD 0#32).toNat < old_cv.toNat)
    (hm : (array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R_mf) m)
    (hJ_mf : ∀ (stMF : VarsMfSt vs ncv.toNat old_cv.toNat) (m' : Mem 64),
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R_mf) m' →
      J_mf (stMF.mf_nv, stMF.mf_val, stMF.nv_exit, ()) m') : wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
            (Arg.var p.fst, Arg.var ncv, ())⟩ fun p_1 => Expr.jnz (Arg.var p_1.fst)
          (Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p_2 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var h.work_stk2, Arg.var p_2.fst, ())⟩ fun p_3 =>
          Expr.load i32 (Arg.var p_3.fst) fun ld =>
          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p_4 =>
          Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p_5 =>
          Expr.let_ ⟨OpCode.shl i64, (Arg.var p_4.fst, Arg.var p_5.fst, ())⟩ fun p_6 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var h.values, Arg.var p_6.fst, ())⟩ fun p_7 =>
          Expr.load i8 (Arg.var p_7.fst) fun ld_1 => Expr.group (sig := [[]]) (fun _Js_1 =>
            Blocks.cons (fun _ =>
              Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p_9 =>
              Expr.jump Js.fst (Arg.var p_9.fst, ())) Blocks.nil)
          fun Js_c => Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p_8 =>
          Expr.let_ ⟨OpCode.mul i64, (Arg.var p_8.fst, Arg.imm 4, ())⟩ fun p_9 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var h.level, Arg.var p_9.fst, ())⟩ fun p_10 =>
          Expr.load i32 (Arg.var p_10.fst) fun ld_2 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl, (Arg.var ld_2, Arg.imm 0, ())⟩ fun p_11 =>
          Expr.jnz (Arg.var p_11.fst)
          (Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_12 =>
          Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_1, ())⟩ fun p_13 =>
          Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_12.fst, ())⟩ fun p_14 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
            (Arg.var p_13.fst, Arg.var p_14.fst, ())⟩ fun p_15 => Expr.jnz (Arg.var p_15.fst)
            (Expr.jump J_mf (Arg.var p.fst, Arg.var ld_1, Arg.var p.fst, ()))
            (Expr.jump Js_c.fst ()))
          (Expr.jump Js_c.fst ()))
          (Expr.jump J_mf (Arg.imm 0xFFFFFFFFFFFFFFFF, Arg.var (0#8 : Val i8),
            Arg.var p.fst, ()))) Blocks.nil)
      fun Js => Expr.jump Js.fst (Arg.imm 0, ())) m := by
  refine wp_while_state (fun stM : VarsMfLoopSt ncv.toNat => (stM.nv, ()))
    (fun stM => ncv.toNat - stM.nv.toNat)
    (fun _ mM => (array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R_mf) mM) ?_ ?_
  · intro J_m hJ_m; exact hJ_m ⟨0#64, Nat.zero_le _⟩ m hm
  · rintro J_m stM mM hmM hstepM
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hnv_lt : stM.nv.toNat < ncv.toNat := hc
          have hnv_max : stM.nv.toNat < h.max_vars.toNat := by omega
          obtain ⟨hnv_wk, hnv4_div, hnv_idx, hov_lt_old, hov_v0, hov_lv, hnv1, hidx4,
            hov_wk_eq, hov_mul4, hov_lt_v, hov_lt_l⟩ :=
            vars_mf_loop_bds hmax_bd' hold_le hncv_le hL hstk_lt hnv_lt
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join0 (fun m1 => m1 = mM) ?_ ?_
              · rintro _ m1 rfl
                rw [Blocks.get_here]; exact hstepM ⟨stM.nv + 1#64, by rw [hnv1]; omega⟩ m1
                  (by dsimp only; rw [hnv1]; omega) hmM
              · intro _ hJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hlv0 : vs.level[(vs.work_stk2[stM.nv.toNat]'hnv_wk).toNat]? =
                          some 0#32 := by
                        have h_ : vs.level[(vs.work_stk2[stM.nv.toNat * (4 % 2 ^ 64) %
                            2 ^ 64 / 4]'(by rw [hidx4]; exact hnv_wk)).toNat]'(by
                              rw [hov_wk_eq]; exact hov_lt_l) = 0#32 := by assumption
                        rw [← hov_wk_eq]
                        rw [List.getElem?_eq_getElem (by rw [hov_wk_eq]; exact hov_lt_l), h_]
                      have hvv_ne8 :
                          vs.values[2 * (vs.work_stk2[stM.nv.toNat]'hnv_wk).toNat]'hov_lt_v ≠
                            0#8 := by
                        have h_ := hc; intro h0; apply h_; simp only [Nat.div_one, hov_wk_eq]
                        rw [h0]; rfl
                      refine hJ_mf ⟨stM.nv, _, stM.nv, Or.inr ⟨hnv_lt,
                        vs.work_stk2[stM.nv.toNat]'hnv_wk, ?_, ?_, ?_, ?_, ?_⟩⟩ mM hmM
                      · exact List.getElem?_eq_getElem hnv_wk
                      · have := hov_lt_old
                        rwa [bv32_setWidth64_toNat, show vs.work_stk2[(stM.nv * 4#64).toNat /
                            4]'hnv_idx = vs.work_stk2[stM.nv.toNat]'hnv_wk from by congr 1] at this
                      · exact hlv0
                      · simp only [Nat.div_one, show vs.work_stk2[(stM.nv * 4#64).toNat /
                            4]'hnv_idx = vs.work_stk2[stM.nv.toNat]'hnv_wk from by congr 1]
                        exact List.getElem?_eq_getElem hov_lt_v
                      · simp only [Nat.div_one, show vs.work_stk2[(stM.nv * 4#64).toNat /
                            4]'hnv_idx = vs.work_stk2[stM.nv.toNat]'hnv_wk from by congr 1]
                        exact hvv_ne8
                  · ftactic => rfl
                  · ftactic => rfl
      · ftactic => exact hJ_mf ⟨0xFFFFFFFFFFFFFFFF#64, 0#8, stM.nv, Or.inl rfl⟩ mM hmM

private def vars_rsnExpr (p_reason p_level p_wk1 nv old_cv : Val i64)
    (ov rv : Val i32) (vp : Val i8) (J_rsn : Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump J_rsn ()) Blocks.nil)
    fun Js => Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      veIdx4 p_reason (Arg.var nv) fun a =>
      Expr.store (t := i32) (Arg.imm 0xFFFFFFFF) (Arg.var a) (Expr.jump Js.fst ())) Blocks.nil)
    fun Js_3 => Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p =>
    Expr.let_ ⟨OpCode.sext 8 32, (Arg.var vp, ())⟩ fun p55 =>
    Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p.fst, ())⟩ fun p =>
    veCmp32 .ne (Arg.var p55.fst) (Arg.var p.fst) fun c => Expr.jnz (Arg.var c)
      (veLdZ32 p_level ov fun ld => veCmp32 .ugt (Arg.var ld) (Arg.imm 0) fun c =>
      Expr.jnz (Arg.var c) (veIdx4 p_reason (Arg.var nv) fun a =>
        Expr.store (t := i32) (Arg.var rv) (Arg.var a) (Expr.jump Js.fst ()))
        (Expr.jump Js_3.fst ())) (Expr.jump Js_3.fst ())) Blocks.nil)
  fun Js_2 => Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p55 =>
  Expr.let_ ⟨OpCode.sext 8 32, (Arg.var vp, ())⟩ fun p56 =>
  Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p55.fst, ())⟩ fun p57 =>
  veCmp32 .ne (Arg.var p56.fst) (Arg.var p57.fst) fun c => Expr.jnz (Arg.var c)
    (veLdZ32 p_level ov fun ld => veCmp32 .ugt (Arg.var ld) (Arg.imm 0) fun c =>
    Expr.jnz (Arg.var c) (veCmp32 .ne (Arg.var rv) (Arg.imm 0xFFFFFFFF) fun c =>
    Expr.jnz (Arg.var c) (Expr.let_ ⟨OpCode.and i32, (Arg.var rv, Arg.imm 0x80000000, ())⟩
      fun p64 => veCmp32 .ne (Arg.var p64.fst) (Arg.imm 0) fun c => Expr.jnz (Arg.var c)
      (Expr.let_ ⟨OpCode.and i32, (Arg.var rv, Arg.imm 0x7FFFFFFF, ())⟩ fun p66 =>
      Expr.let_ ⟨OpCode.lshr i32, (Arg.var p66.fst, Arg.imm 1, ())⟩ fun p67 =>
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump J_rsn ()) Blocks.nil)
      fun Js => Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        veIdx4 p_reason (Arg.var nv) fun a =>
        Expr.store (t := i32) (Arg.imm 0xFFFFFFFF) (Arg.var a) (Expr.jump Js.fst ())) Blocks.nil)
      fun Js_3 => veZext (Arg.var p67.fst) fun p68 => veCmp64 .ult (Arg.var p68) (Arg.var old_cv)
        fun c => Expr.jnz (Arg.var c) (veLdZ32 p_wk1 p67.fst fun ld =>
          veCmp32 .ne (Arg.var ld) (Arg.imm 0xFFFFFFFF) fun c => Expr.jnz (Arg.var c)
          (veLdZ32 p_wk1 p67.fst fun ld => Expr.let_ ⟨OpCode.shl i32, (Arg.var ld, Arg.imm 1, ())⟩
            fun p => Expr.let_ ⟨OpCode.and i32, (Arg.var p66.fst, Arg.imm 1, ())⟩ fun p69 =>
            Expr.let_ ⟨OpCode.or i32, (Arg.var p.fst, Arg.var p69.fst, ())⟩ fun p =>
            veIdx4 p_reason (Arg.var nv) fun p71 =>
            Expr.let_ ⟨OpCode.and i32, (Arg.var p.fst, Arg.imm 0x7FFFFFFF, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.or i32, (Arg.var p.fst, Arg.imm 0x80000000, ())⟩ fun p =>
            Expr.store (Arg.var p.fst) (Arg.var p71) (Expr.jump Js.fst ()))
          (Expr.jump Js_3.fst ())) (Expr.jump Js_3.fst ()))
      (Expr.jump Js_2.fst ())) (Expr.jump Js_2.fst ())) (Expr.jump Js_2.fst ()))
    (Expr.jump Js_2.fst ())

private theorem vars_loopA_reg_rsn_wp (Γ : Env) (Q : Post [])
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (h : FullHdr) (vs : ArrVals) (lvL rsn0 : List (BitVec 32))
    (nv old_cv : BitVec 64) (ov : BitVec 32) (vp : BitVec 8) (rv : BitVec 32)
    (R_rsn : Mem 64 → Prop) (m : Mem 64) (J_rsn : Cont [])
    (hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hL : VarsArrLens h vs) (hrsn0_len : rsn0.length = vs.reason.length)
    (hlvL_len : lvL.length = vs.level.length) (hwk : vs.work_stk2[nv.toNat]? = some ov)
    (hnv_le_ov : nv.toNat ≤ ov.toNat) (hov_lt_old : ov.toNat < old_cv.toNat)
    (hvp_eq : vp = vs.values[2 * ov.toNat]?.getD 0#8)
    (hrv_eq : rv = vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32)
    (hlv_tail : lvL[ov.toNat]? = vs.level[ov.toNat]?)
    (hrsn_tail : ∀ k, nv.toNat ≤ k → rsn0[k]? = vs.reason[k]?)
    (hrsn_prev : VarsRsnOk nv.toNat old_cv.toNat
      vs.work_stk2 vs.work_stk1 vs.values vs.level vs.reason rsn0)
    (hm : (array (t := i32) h.level lvL ⋆ array (t := i32) h.reason rsn0 ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_rsn) m)
    (hJ_rsn : ∀ (stR : VarsLoop2RsnSt vs nv.toNat old_cv.toNat) (m' : Mem 64),
      (array (t := i32) h.level lvL ⋆ array (t := i32) h.reason stR.rsnL ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_rsn) m' → J_rsn () m') :
    wp Γ Q X (vars_rsnExpr h.reason h.level h.work_stk1 nv old_cv ov rv vp J_rsn) m := by
  have hnv_max : nv.toNat < h.max_vars.toNat := by omega
  have hov_lt_max : ov.toNat < h.max_vars.toNat := by omega
  have hnv4 : (nv * 4#64).toNat / 4 = nv.toNat := (vars_mul48_bd nv (by omega)).1
  have hnv_rs : (nv * 4#64).toNat / 4 < rsn0.length := by
    rw [hnv4, hrsn0_len]; have := hL.reason; omega
  have hov4 : (ov.setWidth 64 * 4#64).toNat / 4 = ov.toNat := by
    have := (vars_mul48_bd (ov.setWidth 64) (by rw [bv32_setWidth64_toNat]; omega)).1
    rwa [bv32_setWidth64_toNat] at this
  have hov_lv : (ov.setWidth 64 * 4#64).toNat / 4 < lvL.length := by
    rw [hov4, hlvL_len]; have := hL.level; omega
  have hlv_ov_bd : ov.toNat < lvL.length := by rw [hlvL_len]; have := hL.level; omega
  have hlv_get : lvL[ov.toNat]'hlv_ov_bd = vs.level[ov.toNat]?.getD 0#32 := by
    have h1 := (List.getElem?_eq_getElem hlv_ov_bd).symm.trans hlv_tail; rw [← h1, Option.getD_some]
  have hwk_n : (vs.work_stk2[nv.toNat]?.getD 0#32).toNat = ov.toNat := by rw [hwk, Option.getD_some]
  let mkSt (rs1 : List (BitVec 32)) (hlen_rs : rs1.length = rsn0.length)
      (hrv_at : rs1 = rsn0.set nv.toNat (VarsRsnAt old_cv.toNat vs.work_stk1 vs.values vs.level
        vs.reason (vs.work_stk2[nv.toNat]?.getD 0#32).toNat))
      (hrs_set : ∃ v, rs1 = rsn0.set nv.toNat v) : VarsLoop2RsnSt vs nv.toNat old_cv.toNat :=
    ⟨rs1, hlen_rs.trans hrsn0_len, hrv_at ▸ vars_rsnOk_step hrsn_prev (by omega) rfl,
      fun k hk => by rcases hrs_set with ⟨v, rfl⟩; rw [List.getElem?_set_ne (by omega)]
                     exact hrsn_tail k (by omega)⟩
  dsimp only [vars_rsnExpr, veAdd, veMul, veZext, veIdx4, veIdxZ4, veLdZ32, veCmp32, veCmp64]
  refine wp_join0 (fun m2 => m2 = m ∧ (vp = 0#8 ∨ vs.level[ov.toNat]?.getD 0#32 = 0#32 ∨
      ¬(rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) ≠ 0#32))) ?_ ?_
  · rintro _ m2 ⟨hm2, hcond⟩; subst m2
    refine wp_join_state (fun _ : VarsLoop2RsnSt vs nv.toNat old_cv.toNat => ())
      (fun stR m3 => (array (t := i32) h.level lvL ⋆ array (t := i32) h.reason stR.rsnL ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_rsn) m3) ?_ ?_
    · rintro _ stR m3 hm3; rw [Blocks.get_here]; sym => fstep; ftactic => exact hJ_rsn stR m3 hm3
    · intro J3 hJ3
      refine wp_join0 (fun m4 => m4 = m ∧ (vp = 0#8 ∨ vs.level[ov.toNat]?.getD 0#32 = 0#32)) ?_ ?_
      · rintro _ m4 ⟨hm4, hvp_or_lv⟩; subst m4
        sym =>
          fsteps
          ftactic =>
            rename_i m_rs rs1 hrs1 hlen_rs hm_rs
            have hrs_s : ∃ v, rs1 = rsn0.set nv.toNat v := ⟨0xFFFFFFFF#32, by rw [hrs1, hnv4]⟩
            have hrv_at : rs1 = rsn0.set nv.toNat (VarsRsnAt old_cv.toNat vs.work_stk1 vs.values
                vs.level vs.reason (vs.work_stk2[nv.toNat]?.getD 0#32).toNat) := by
              rw [hrs1, hnv4, hwk_n, vars_rsnAt_neg1]; rwa [← hvp_eq]
            exact hJ3 (mkSt rs1 hlen_rs hrv_at hrs_s) m_rs
              (by simpa only [Std.ExtHashMap.sep_assoc] using hm_rs)
      · intro J4 hJ4
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hvp_ne : vs.values[2 * ov.toNat]?.getD 0#8 ≠ 0#8 := by
                have hvp_s : vp.signExtend 32 ≠ 0#32 := by assumption
                rw [← hvp_eq]; exact fun h0 => hvp_s (by rw [h0]; rfl)
              have hlv_ne : vs.level[ov.toNat]?.getD 0#32 ≠ 0#32 := by
                have hlv_lt0 : BitVec.toNat (0#32) < (lvL[ov.toNat]'hlv_ov_bd).toNat := by
                  assumption
                rw [← hlv_get]; exact fun h0 => by rw [h0] at hlv_lt0; simp at hlv_lt0
              rename_i m_rs rs1 hrs1 hlen_rs hm_rs
              have hnb : ¬(vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
                  (vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32) := by
                rcases hcond with h0 | h0 | h0
                · exact absurd (by rwa [← hvp_eq]) hvp_ne
                · exact absurd h0 hlv_ne
                · rwa [← hrv_eq]
              have hrs_s : ∃ v, rs1 = rsn0.set nv.toNat v := ⟨rv, by rw [hrs1, hnv4]⟩
              have hrv_at : rs1 = rsn0.set nv.toNat (VarsRsnAt old_cv.toNat vs.work_stk1 vs.values
                  vs.level vs.reason (vs.work_stk2[nv.toNat]?.getD 0#32).toNat) := by
                rw [hrs1, hnv4, hwk_n, vars_rsnAt_keep hvp_ne hlv_ne hnb, ← hrv_eq]
              exact hJ3 (mkSt rs1 hlen_rs hrv_at hrs_s) m_rs
                (by simpa only [Std.ExtHashMap.sep_assoc] using hm_rs)
          · ftactic =>
              refine ⟨rfl, Or.inr ?_⟩
              have h_ : lvL[ov.toNat]'hlv_ov_bd = 0#32 :=
                BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hc))
              rwa [← hlv_get]
          · ftactic => exact ⟨rfl, Or.inl (bv8_sext32_eq0_of_eq0 (by simpa using hc))⟩
  · intro J2 hJ2
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hvp_ne : vs.values[2 * ov.toNat]?.getD 0#8 ≠ 0#8 := by
            have hvp_s : vp.signExtend 32 ≠ 0#32 := by assumption
            rw [← hvp_eq]; exact fun h0 => hvp_s (by rw [h0]; rfl)
          have hlv_ne : vs.level[ov.toNat]?.getD 0#32 ≠ 0#32 := by
            have hlv_lt0 : BitVec.toNat (0#32) < (lvL[ov.toNat]'hlv_ov_bd).toNat := by assumption
            rw [← hlv_get]; exact fun h0 => by rw [h0] at hlv_lt0; simp at hlv_lt0
          have hrn : vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
            rw [← hrv_eq]; assumption
          have hrb : (vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 := by
            rw [← hrv_eq]; assumption
          refine wp_join_state (fun _ : VarsLoop2RsnSt vs nv.toNat old_cv.toNat => ())
            (fun stR m4 => (array (t := i32) h.level lvL ⋆ array (t := i32) h.reason stR.rsnL ⋆
              array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_rsn) m4) ?_ ?_
          · rintro _ stR m4 hm4; rw [Blocks.get_here]; sym => fstep; ftactic =>
              exact hJ_rsn stR m4 hm4
          · intro J5 hJ5
            let ov2 := (rv &&& 0x7FFFFFFF#32) >>> (1 : Nat)
            have hov2_eq : ov2.toNat = (vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&&
                0x7FFFFFFF#32).toNat / 2 := by
              dsimp only [ov2]; rw [hrv_eq, BitVec.toNat_ushiftRight]; rfl
            refine wp_join0 (fun m5 => m5 = m ∧ ¬((vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&&
                0x7FFFFFFF#32).toNat / 2 < old_cv.toNat ∧ vs.work_stk1[(vs.reason[ov.toNat]?.getD
                  0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
                0xFFFFFFFF#32)) ?_ ?_
            · rintro _ m5 ⟨hm5, hno⟩; subst m5
              sym =>
                fsteps
                ftactic =>
                  rename_i m_rs rs1 hrs1 hlen_rs hm_rs
                  have hrs_s : ∃ v, rs1 = rsn0.set nv.toNat v := ⟨0xFFFFFFFF#32, by rw [hrs1, hnv4]⟩
                  have hrv_at : rs1 = rsn0.set nv.toNat (VarsRsnAt old_cv.toNat vs.work_stk1
                      vs.values vs.level vs.reason (vs.work_stk2[nv.toNat]?.getD 0#32).toNat) := by
                    rw [hrs1, hnv4, hwk_n, vars_rsnAt_bin_neg1 hvp_ne hlv_ne hrn hrb hno]
                  exact hJ5 (mkSt rs1 hlen_rs hrv_at hrs_s) m_rs
                    (by simpa only [Std.ExtHashMap.sep_assoc] using hm_rs)
            · intro J6 hJ6
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hov2_old : (ov2.setWidth 64).toNat < old_cv.toNat := by
                      dsimp only [ov2]; rw [BitVec.toNat_setWidth]; simpa using hc
                    have hov2_max : (ov2.setWidth 64).toNat < h.max_vars.toNat := by omega
                    have hov2_bd : (ov2.setWidth 64 * 4#64).toNat / 4 < vs.work_stk1.length := by
                      have := (vars_mul48_bd (ov2.setWidth 64) (by omega)).1
                      have := hL.work_stk1; omega
                    have hov2_ov_bd : ov2.toNat < vs.work_stk1.length := by
                      rw [bv32_setWidth64_toNat] at hov2_old; have := hL.work_stk1; omega
                    have hwk_ov2 : vs.work_stk1[ov2.toNat]'hov2_ov_bd = vs.work_stk1[
                        (vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat /
                          2]?.getD 0xFFFFFFFF#32 := by
                      have h1 := (List.getElem?_eq_getElem hov2_ov_bd).symm.trans
                        (congrArg (fun k => vs.work_stk1[k]?) hov2_eq)
                      rw [← h1, Option.getD_some]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hmv : vs.work_stk1[(vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&&
                              0x7FFFFFFF#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
                            have h_ : vs.work_stk1[ov2.toNat]'hov2_ov_bd ≠ 0xFFFFFFFF#32 := by
                              simpa [ov2] using hc
                            rwa [← hwk_ov2]
                          have hov2_lt : (vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&&
                              0x7FFFFFFF#32).toNat / 2 < old_cv.toNat := by
                            rwa [bv32_setWidth64_toNat, hov2_eq] at hov2_old
                          sym =>
                            fsteps
                            ftactic =>
                              rename_i m_rs rs1 hrs1 hlen_rs hm_rs
                              have hrs_s : ∃ v, rs1 = rsn0.set nv.toNat v := ⟨_, by rw [hrs1, hnv4]⟩
                              have hrv_at : rs1 = rsn0.set nv.toNat (VarsRsnAt old_cv.toNat
                                  vs.work_stk1 vs.values vs.level vs.reason
                                  (vs.work_stk2[nv.toNat]?.getD 0#32).toNat) := by
                                rw [hrs1, hnv4, hwk_n,
                                  vars_rsnAt_bin_ok hvp_ne hlv_ne hrn hrb hov2_lt hmv]
                                apply congrArg (rsn0.set nv.toNat); apply BitVec.eq_of_toNat_eq
                                simp only [← hrv_eq]
                                have h_w : vs.work_stk1[ov2.toNat]'hov2_ov_bd = vs.work_stk1[
                                    (rv &&& 0x7FFFFFFF#32).toNat / 2]?.getD 0xFFFFFFFF#32 := by
                                  rw [hwk_ov2, ← hrv_eq]
                                rw [← h_w]; simp [ov2, BitVec.toNat_ushiftRight]
                              exact hJ5 (mkSt rs1 hlen_rs hrv_at hrs_s) m_rs
                                (by simpa only [Std.ExtHashMap.sep_assoc] using hm_rs)
                      · ftactic =>
                          refine ⟨rfl, fun ⟨hlt, hne⟩ => ?_⟩
                          have h_ : vs.work_stk1[ov2.toNat]'hov2_ov_bd = 0xFFFFFFFF#32 := by
                            simpa [ov2, BitVec.toNat_ushiftRight] using hc
                          rw [hwk_ov2] at h_; exact hne h_
                · ftactic =>
                    refine ⟨rfl, fun ⟨hlt, _⟩ => ?_⟩; have hc' := hc
                    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
                      BitVec.toNat_and] at hc'
                    have h21 : BitVec.toNat (2147483647 : BitVec 32) = 2147483647 := rfl
                    rw [h21] at hc'; have hlt' : (rv.toNat &&& 2147483647) / 2 < old_cv.toNat := by
                      rwa [← hrv_eq] at hlt
                    have hmod : (rv.toNat &&& 2147483647) / 2 < 2 ^ 64 := by have := rv.isLt; omega
                    rw [Nat.mod_eq_of_lt hmod] at hc'; exact hc' hlt'
      · ftactic => exact ⟨rfl, Or.inr (Or.inr fun ⟨_, hrb⟩ => hrb hc)⟩
      · ftactic => exact ⟨rfl, Or.inr (Or.inr fun ⟨hrn, _⟩ => hrn hc)⟩
      · ftactic =>
          refine ⟨rfl, Or.inr (Or.inl ?_)⟩
          have h_ : lvL[ov.toNat]'hlv_ov_bd = 0#32 :=
            BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hc))
          rwa [← hlv_get]
      · ftactic => exact ⟨rfl, Or.inl (bv8_sext32_eq0_of_eq0 (by simpa using hc))⟩

private theorem vars_reg_pack {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {vL : List (BitVec 8)} {flL lvL rsnL : List (BitVec 32)}
    {phL ptL pbL wbL : List (BitVec 8)} {scL : List (BitVec 64)}
    {qsL qpL qnL psL : List (BitVec 32)} (R_l2 : Mem 64 → Prop) : ∃ R_reg : Mem 64 → Prop,
      (∀ m, (Eq (h.toBytes.At hp) ⋆ array (t := i8) h.values vL ⋆ array (t := i32) h.flags flL ⋆
          array (t := i32) h.level lvL ⋆ array (t := i32) h.reason rsnL ⋆
          array (t := i8) h.phases phL ⋆ array (t := i8) h.phases_target ptL ⋆
          array (t := i8) h.phases_best pbL ⋆ array (t := i8) h.walk_best wbL ⋆
          array64 h.score scL ⋆ array (t := i32) h.q_stamp qsL ⋆ array (t := i32) h.q_prev qpL ⋆
          array (t := i32) h.q_next qnL ⋆ array (t := i32) h.pos psL ⋆
          array (t := i32) h.work_stk1 vs.work_stk1 ⋆
          array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R_l2) m →
        (array (t := i8) h.values vL ⋆ array (t := i32) h.flags flL ⋆
          array (t := i32) h.level lvL ⋆ array (t := i32) h.reason rsnL ⋆
          array (t := i8) h.phases phL ⋆ array (t := i8) h.phases_target ptL ⋆
          array (t := i8) h.phases_best pbL ⋆ array (t := i8) h.walk_best wbL ⋆
          array64 h.score scL ⋆ array (t := i32) h.q_stamp qsL ⋆
          array (t := i32) h.pos psL ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_reg) m) ∧
      (∀ vL' flL' lvL' rsnL' phL' ptL' pbL' wbL' scL' qsL' psL' m,
        (array (t := i8) h.values vL' ⋆ array (t := i32) h.flags flL' ⋆
          array (t := i32) h.level lvL' ⋆ array (t := i32) h.reason rsnL' ⋆
          array (t := i8) h.phases phL' ⋆ array (t := i8) h.phases_target ptL' ⋆
          array (t := i8) h.phases_best pbL' ⋆ array (t := i8) h.walk_best wbL' ⋆
          array64 h.score scL' ⋆ array (t := i32) h.q_stamp qsL' ⋆
          array (t := i32) h.pos psL' ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_reg) m →
        (Eq (h.toBytes.At hp) ⋆ array (t := i8) h.values vL' ⋆ array (t := i32) h.flags flL' ⋆
          array (t := i32) h.level lvL' ⋆ array (t := i32) h.reason rsnL' ⋆
          array (t := i8) h.phases phL' ⋆ array (t := i8) h.phases_target ptL' ⋆
          array (t := i8) h.phases_best pbL' ⋆ array (t := i8) h.walk_best wbL' ⋆
          array64 h.score scL' ⋆ array (t := i32) h.q_stamp qsL' ⋆ array (t := i32) h.q_prev qpL ⋆
          array (t := i32) h.q_next qnL ⋆ array (t := i32) h.pos psL' ⋆
          array (t := i32) h.work_stk1 vs.work_stk1 ⋆
          array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R_l2) m) :=
  ⟨Eq (h.toBytes.At hp) ⋆ array (t := i32) h.q_prev qpL ⋆
     array (t := i32) h.q_next qnL ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R_l2,
   fun _ hm => by framecalc, fun _ _ _ _ _ _ _ _ _ _ _ _ hm => by framecalc⟩

private def vars_loop2_reg_expr (h : FullHdr)
    (nv old_cv tgt_asg bst_asg n_unass : Val i64) (ov : Val i32)
    (J_b : Cont [i64, i64, i64]) : Expr Val Cont [] :=
  veZext (Arg.var ov) fun p30 => Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p31 =>
  Expr.let_ ⟨OpCode.shl i64, (Arg.var p30, Arg.var p31.fst, ())⟩ fun p32 =>
  veAdd (Arg.var h.values) (Arg.var p32.fst) fun p33 => Expr.load i8 (Arg.var p33) fun ld_19 =>
  veZext (Arg.var ov) fun p34 => Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p35 =>
  Expr.let_ ⟨OpCode.shl i64, (Arg.var p34, Arg.var p35.fst, ())⟩ fun p36 =>
  Expr.let_ ⟨OpCode.or i64, (Arg.var p36.fst, Arg.imm 1, ())⟩ fun p37 =>
  veAdd (Arg.var h.values) (Arg.var p37.fst) fun p38 => Expr.load i8 (Arg.var p38) fun ld_20 =>
  Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p39 =>
  Expr.let_ ⟨OpCode.shl i64, (Arg.var nv, Arg.var p39.fst, ())⟩ fun p40 =>
  veAdd (Arg.var h.values) (Arg.var p40.fst) fun p41 => Expr.store (Arg.var ld_19) (Arg.var p41)
  (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p42 =>
  Expr.let_ ⟨OpCode.shl i64, (Arg.var nv, Arg.var p42.fst, ())⟩ fun p43 =>
  Expr.let_ ⟨OpCode.or i64, (Arg.var p43.fst, Arg.imm 1, ())⟩ fun p44 =>
  veAdd (Arg.var h.values) (Arg.var p44.fst) fun p45 => Expr.store (Arg.var ld_20) (Arg.var p45)
  (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun (p46 : Tup Val [i64]) =>
    veIdx4 h.level (Arg.var nv) fun p48 => veLdZ32 h.level ov fun ld_lv =>
    Expr.store (Arg.var ld_lv) (Arg.var p48) (veLdZ32 h.reason ov fun ld_rv =>
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      veAdd (Arg.var h.phases) (Arg.var nv) fun p => veZext (Arg.var ov) fun p55 =>
      veAdd (Arg.var h.phases) (Arg.var p55) fun p56 => Expr.load i8 (Arg.var p56) fun ld_ph =>
      Expr.store (Arg.var ld_ph) (Arg.var p) (veZext (Arg.var ov) fun p =>
      veAdd (Arg.var h.phases_target) (Arg.var p) fun p => Expr.load i8 (Arg.var p) fun ld_tv =>
      veZext (Arg.var ov) fun p => veAdd (Arg.var h.phases_best) (Arg.var p) fun p =>
      Expr.load i8 (Arg.var p) fun ld_21 => veAdd (Arg.var h.phases_target) (Arg.var nv) fun p =>
      Expr.store (Arg.var ld_tv) (Arg.var p) (veAdd (Arg.var h.phases_best) (Arg.var nv) fun p =>
      Expr.store (Arg.var ld_21) (Arg.var p) (Expr.group (sig := [[i64]]) (fun _ =>
        Blocks.cons (fun p_t => Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p57 =>
          veAdd (Arg.var h.walk_best) (Arg.var nv) fun p58 => veZext (Arg.var ov) fun p59 =>
          veAdd (Arg.var h.walk_best) (Arg.var p59) fun p60 =>
          Expr.load i8 (Arg.var p60) fun ld_wb => Expr.store (Arg.var ld_wb) (Arg.var p58)
          (veMul (Arg.var nv) (Arg.imm 8) fun p61 => veAdd (Arg.var h.score) (Arg.var p61)
            fun p62 => veZext (Arg.var ov) fun p63 => veMul (Arg.var p63) (Arg.imm 8) fun p64 =>
          veAdd (Arg.var h.score) (Arg.var p64) fun p65 => Expr.load i64 (Arg.var p65) fun ld_sc =>
          Expr.store (Arg.var ld_sc) (Arg.var p62) (veIdx4 h.q_stamp (Arg.var nv) fun p67 =>
          veLdZ32 h.q_stamp ov fun ld_qs => Expr.store (Arg.var ld_qs) (Arg.var p67)
          (veIdx4 h.pos (Arg.var nv) fun p72 =>
          Expr.store (t := i32) (Arg.imm 0xFFFFFFFF) (Arg.var p72)
          (Expr.jump J_b (Arg.var p_t.fst, Arg.var p57.fst, Arg.var p46.fst, ())))))) Blocks.nil)
        fun Js => Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p =>
        Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_21, ())⟩ fun p57 =>
        Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p.fst, ())⟩ fun p =>
        veCmp32 .ne (Arg.var p57.fst) (Arg.var p.fst) fun c => Expr.jnz (Arg.var c)
          (veAdd (Arg.var bst_asg) (Arg.imm 1) fun p => Expr.jump Js.fst (Arg.var p, ()))
          (Expr.jump Js.fst (Arg.var bst_asg, ()))) Blocks.nil)
      fun Js => Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_tv, ())⟩ fun p57 =>
      Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p.fst, ())⟩ fun p =>
      veCmp32 .ne (Arg.var p57.fst) (Arg.var p.fst) fun c => Expr.jnz (Arg.var c)
        (veAdd (Arg.var tgt_asg) (Arg.imm 1) fun p => Expr.jump Js.fst (Arg.var p, ()))
        (Expr.jump Js.fst (Arg.var tgt_asg, ())))))) Blocks.nil)
    fun Js_2 => vars_rsnExpr h.reason h.level h.work_stk1 nv old_cv ov ld_rv ld_19 Js_2.fst))
    Blocks.nil)
  fun Js => Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p =>
  Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_19, ())⟩ fun p46 =>
  Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p.fst, ())⟩ fun p =>
  veCmp32 .eq (Arg.var p46.fst) (Arg.var p.fst) fun c => Expr.jnz (Arg.var c)
    (veAdd (Arg.var n_unass) (Arg.imm 1) fun p => Expr.jump Js.fst (Arg.var p, ()))
    (Expr.jump Js.fst (Arg.var n_unass, ()))))

private theorem vars_loop2_reg_wp (Γ : Env) (Q : Post [])
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (h : FullHdr) (vs : ArrVals) {ncv old_cv : BitVec 64}
    (st2 : VarsLoop2St vs ncv.toNat old_cv.toNat) (fl1 : List (BitVec 32))
    (ov : BitVec 32) (R_reg : Mem 64 → Prop) (m_fl : Mem 64) (J_b : Cont [i64, i64, i64])
    (hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hL : VarsArrLens h vs) (hnv_lt : st2.nv.toNat < ncv.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hwk : vs.work_stk2[st2.nv.toNat]? = some ov)
    (hnv_le_ov : st2.nv.toNat ≤ ov.toNat) (hov_lt_old : ov.toNat < old_cv.toNat)
    (hfl1_eq : fl1 = st2.mid.flagsL.set st2.nv.toNat (st2.mid.flagsL[ov.toNat]?.getD 0#32))
    (hlen_fl1 : fl1.length = st2.mid.flagsL.length)
    (hm_fl : (array (t := i8) h.values st2.mid.valsL ⋆ array (t := i32) h.flags fl1 ⋆
      array (t := i32) h.level st2.mid.levelL ⋆ array (t := i32) h.reason st2.mid.reasonL ⋆
      array (t := i8) h.phases st2.mid.phL ⋆ array (t := i8) h.phases_target st2.mid.ptL ⋆
      array (t := i8) h.phases_best st2.mid.pbL ⋆ array (t := i8) h.walk_best st2.mid.wbL ⋆
      array64 h.score st2.mid.scL ⋆ array (t := i32) h.q_stamp st2.mid.qsL ⋆
      array (t := i32) h.pos st2.mid.posL ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_reg) m_fl)
    (hJ_b : ∀ (stB : VarsLoop2BodySt vs st2.nv.toNat old_cv.toNat),
      stB.mid.qpL = st2.mid.qpL → stB.mid.qnL = st2.mid.qnL → ∀ (m' : Mem 64),
      (array (t := i8) h.values stB.mid.valsL ⋆ array (t := i32) h.flags stB.mid.flagsL ⋆
        array (t := i32) h.level stB.mid.levelL ⋆ array (t := i32) h.reason stB.mid.reasonL ⋆
        array (t := i8) h.phases stB.mid.phL ⋆ array (t := i8) h.phases_target stB.mid.ptL ⋆
        array (t := i8) h.phases_best stB.mid.pbL ⋆ array (t := i8) h.walk_best stB.mid.wbL ⋆
        array64 h.score stB.mid.scL ⋆ array (t := i32) h.q_stamp stB.mid.qsL ⋆
        array (t := i32) h.pos stB.mid.posL ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
        R_reg) m' → J_b (stB.tgt_asg, stB.bst_asg, stB.n_unass, ()) m') :
    wp Γ Q X (vars_loop2_reg_expr h st2.nv old_cv st2.tgt_asg st2.bst_asg st2.n_unass ov J_b)
      m_fl := by
  have hnv_max : st2.nv.toNat < h.max_vars.toNat := by omega
  have hnv_60 : st2.nv.toNat < 2 ^ 60 := by omega
  have hnv_63 : st2.nv.toNat < 2 ^ 63 := by omega
  have hov_max : (ov.setWidth 64).toNat < h.max_vars.toNat := by rw [bv32_setWidth64_toNat]; omega
  have hov_60 : (ov.setWidth 64).toNat < 2 ^ 60 := by omega
  have hov_63 : (ov.setWidth 64).toNat < 2 ^ 63 := by omega
  have hnv4_div := (vars_mul48_bd st2.nv hnv_60).1
  have hnv8_div := (vars_mul48_bd st2.nv hnv_60).2.2.1
  have hov4_div := (vars_mul48_bd (ov.setWidth 64) hov_60).1
  have hov8_div := (vars_mul48_bd (ov.setWidth 64) hov_60).2.2.1
  have hov_20 : 2 * ov.toNat < st2.mid.valsL.length := by rw [st2.mid.hvals, hL.values]; omega
  have hov_20_1 : 2 * ov.toNat / 1 < st2.mid.valsL.length := by rw [Nat.div_one]; exact hov_20
  have hov_v1_nat : ((ov.setWidth 64 <<< (1 : Nat)) ||| 1#64).toNat / 1 < st2.mid.valsL.length := by
    rw [Nat.div_one, vars_shl1_or1_nat hov_63, bv32_setWidth64_toNat, st2.mid.hvals, hL.values]
    omega
  have hov_lv' : ov.toNat < st2.mid.levelL.length := by rw [st2.mid.hlevel]; have := hL.level; omega
  have hov_rs' : ov.toNat < st2.mid.reasonL.length := by
    rw [st2.mid.hreason]; have := hL.reason; omega
  have hov_ph' : ov.toNat < st2.mid.phL.length := by rw [st2.mid.hph]; have := hL.phases; omega
  have hov_pt' : ov.toNat < st2.mid.ptL.length := by
    rw [st2.mid.hpt]; have := hL.phases_target; omega
  have hov_pb' : ov.toNat < st2.mid.pbL.length := by rw [st2.mid.hpb]; have := hL.phases_best; omega
  have hov_wb' : ov.toNat < st2.mid.wbL.length := by rw [st2.mid.hwb]; have := hL.walk_best; omega
  have hov_sc' : ov.toNat < st2.mid.scL.length := by rw [st2.mid.hsc]; have := hL.score; omega
  have hov_qs' : ov.toNat < st2.mid.qsL.length := by rw [st2.mid.hqs]; have := hL.q_stamp; omega
  have hnv_v0 : (st2.nv <<< 1#64).toNat / 1 < st2.mid.valsL.length := by
    rw [Nat.div_one, bv64_shl1_bv_toNat (by omega), st2.mid.hvals, hL.values]; omega
  have hnv_v1 : ((st2.nv <<< 1#64) ||| 1#64).toNat / 1 < st2.mid.valsL.length := by
    rw [Nat.div_one, vars_shl1_or1 hnv_63, st2.mid.hvals, hL.values]; omega
  have hnv_lv : (st2.nv * 4#64).toNat / 4 < st2.mid.levelL.length := by
    rw [hnv4_div, st2.mid.hlevel]; have := hL.level; omega
  have hov_lv : (ov.setWidth 64 * 4#64).toNat / 4 < st2.mid.levelL.length := by
    rwa [hov4_div, bv32_setWidth64_toNat]
  have hov_rs : (ov.setWidth 64 * 4#64).toNat / 4 < st2.mid.reasonL.length := by
    rwa [hov4_div, bv32_setWidth64_toNat]
  have hnv_ph : st2.nv.toNat / 1 < st2.mid.phL.length := by
    rw [Nat.div_one, st2.mid.hph]; have := hL.phases; omega
  have hov_ph : (ov.setWidth 64).toNat / 1 < st2.mid.phL.length := by
    rwa [Nat.div_one, bv32_setWidth64_toNat]
  have hnv_pt : st2.nv.toNat / 1 < st2.mid.ptL.length := by
    rw [Nat.div_one, st2.mid.hpt]; have := hL.phases_target; omega
  have hov_pt : (ov.setWidth 64).toNat / 1 < st2.mid.ptL.length := by
    rwa [Nat.div_one, bv32_setWidth64_toNat]
  have hnv_pb : st2.nv.toNat / 1 < st2.mid.pbL.length := by
    rw [Nat.div_one, st2.mid.hpb]; have := hL.phases_best; omega
  have hov_pb : (ov.setWidth 64).toNat / 1 < st2.mid.pbL.length := by
    rwa [Nat.div_one, bv32_setWidth64_toNat]
  have hnv_wb : st2.nv.toNat / 1 < st2.mid.wbL.length := by
    rw [Nat.div_one, st2.mid.hwb]; have := hL.walk_best; omega
  have hov_wb : (ov.setWidth 64).toNat / 1 < st2.mid.wbL.length := by
    rwa [Nat.div_one, bv32_setWidth64_toNat]
  have hnv_sc : (st2.nv * 8#64).toNat / 8 < st2.mid.scL.length := by
    rw [hnv8_div, st2.mid.hsc]; have := hL.score; omega
  have hov_sc : (ov.setWidth 64 * 8#64).toNat / 8 < st2.mid.scL.length := by
    rwa [hov8_div, bv32_setWidth64_toNat]
  have hnv_qs : (st2.nv * 4#64).toNat / 4 < st2.mid.qsL.length := by
    rw [hnv4_div, st2.mid.hqs]; have := hL.q_stamp; omega
  have hov_qs : (ov.setWidth 64 * 4#64).toNat / 4 < st2.mid.qsL.length := by
    rwa [hov4_div, bv32_setWidth64_toNat]
  have hnv_ps : (st2.nv * 4#64).toNat / 4 < st2.mid.posL.length := by
    rw [hnv4_div, st2.mid.hpos]; have := hL.pos; omega
  have hget {α : Type} {xs0 xs : List α} {i0 : Nat} (i1 : Nat) (d : α) (hi0 : i0 < xs.length)
      (ht : xs[i1]? = xs0[i1]?) (heq : i0 = i1) : xs[i0]'hi0 = xs0[i1]?.getD d := by
    have h1 := (List.getElem?_eq_getElem hi0).symm.trans ((congrArg (fun k => xs[k]?) heq).trans ht)
    rw [← h1, Option.getD_some]
  dsimp only [vars_loop2_reg_expr, veAdd, veMul, veZext, veIdx4, veIdxZ4, veLdZ32, veCmp32, veCmp64]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_v0 v0L hv0L hlen_v0 _ m_v1 v1L hv1L hlen_v1 hm_v1
      refine wp_join_state (fun x : BitVec 64 => (x, ())) (fun _ m_nu => m_nu = m_v1) ?_ ?_
      · rintro _ n_un' _ rfl; rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m_lv lvL hlvL hlen_lv hm_lv
            refine wp_join_state (fun _ : VarsLoop2RsnSt vs st2.nv.toNat old_cv.toNat => ())
              (fun stR mR => (array (t := i8) h.values v1L ⋆ array (t := i32) h.flags fl1 ⋆
                array (t := i32) h.level lvL ⋆ array (t := i32) h.reason stR.rsnL ⋆
                array (t := i8) h.phases st2.mid.phL ⋆ array (t := i8) h.phases_target st2.mid.ptL
                ⋆ array (t := i8) h.phases_best st2.mid.pbL ⋆
                array (t := i8) h.walk_best st2.mid.wbL ⋆ array64 h.score st2.mid.scL ⋆
                array (t := i32) h.q_stamp st2.mid.qsL ⋆ array (t := i32) h.pos st2.mid.posL ⋆
                array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_reg) mR) ?_ ?_
            · rintro _ stR mR hmR; rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i m_ph phL hphL hlen_ph _ m_pt ptL hptL hlen_pt _ m_pb pbL hpbL hlen_pb
                    hm_pb
                  refine wp_join_state (fun x : BitVec 64 => (x, ())) (fun _ mt => mt = m_pb) ?_ ?_
                  · rintro _ tgt' _ rfl; rw [Blocks.get_here]; dsimp only
                    refine wp_join_state (fun x : BitVec 64 => (x, ()))
                      (fun _ mb => mb = m_pb) ?_ ?_
                    · rintro _ bst' _ rfl; rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps
                        ftactic =>
                          rename_i m_wb wbL hwbL hlen_wb _ m_sc scL hscL hlen_sc _ m_qs qsL hqsL
                            hlen_qs _ m_ps psL hpsL hlen_ps hm_ps
                          have hv0_eq : v0L = st2.mid.valsL.set (2 * st2.nv.toNat)
                              (vs.values[2 * ov.toNat]?.getD 0#8) := by
                            have hval := hget (2 * ov.toNat) 0#8 hov_20_1
                              (st2.htail_vals (2 * ov.toNat) (by omega)) (Nat.div_one _)
                            rw [hv0L, Nat.div_one, vars_shl1_nat hnv_63, hval]
                          have hv1_eq : v1L = v0L.set (2 * st2.nv.toNat + 1)
                              (vs.values[2 * ov.toNat + 1]?.getD 0#8) := by
                            have h_21 : ((ov.setWidth 64 <<< (1 : Nat)) ||| 1#64).toNat / 1 =
                                2 * ov.toNat + 1 := by
                              rw [Nat.div_one, vars_shl1_or1_nat hov_63, bv32_setWidth64_toNat]
                            have hv1' := hget (2 * ov.toNat + 1) 0#8 hov_v1_nat
                              (st2.htail_vals (2 * ov.toNat + 1) (by omega)) h_21
                            rw [hv1L, Nat.div_one, vars_shl1_or1_nat hnv_63, hv1']
                          have hlv_eq : lvL = st2.mid.levelL.set st2.nv.toNat
                              (vs.level[ov.toNat]?.getD 0#32) := by
                            rw [hlvL, hget ov.toNat 0#32 hov_lv' (st2.htail_lvl _ hnv_le_ov) rfl,
                              hnv4_div]
                          have hph_eq : phL = st2.mid.phL.set st2.nv.toNat
                              (vs.phases[ov.toNat]?.getD 0#8) := by
                            rw [hphL, Nat.div_one,
                              hget ov.toNat 0#8 hov_ph' (st2.htail_ph _ hnv_le_ov) rfl]
                          have hpt_eq : ptL = st2.mid.ptL.set st2.nv.toNat
                              (vs.phases_target[ov.toNat]?.getD 0#8) := by
                            rw [hptL, Nat.div_one,
                              hget ov.toNat 0#8 hov_pt' (st2.htail_pt _ hnv_le_ov) rfl]
                          have hpb_eq : pbL = st2.mid.pbL.set st2.nv.toNat
                              (vs.phases_best[ov.toNat]?.getD 0#8) := by
                            rw [hpbL, Nat.div_one,
                              hget ov.toNat 0#8 hov_pb' (st2.htail_pb _ hnv_le_ov) rfl]
                          have hwb_eq : wbL = st2.mid.wbL.set st2.nv.toNat
                              (vs.walk_best[ov.toNat]?.getD 0#8) := by
                            rw [hwbL, Nat.div_one,
                              hget ov.toNat 0#8 hov_wb' (st2.htail_wb _ hnv_le_ov) rfl]
                          have hsc_eq : scL = st2.mid.scL.set st2.nv.toNat
                              (vs.score[ov.toNat]?.getD 0#64) := by
                            rw [hscL, hget ov.toNat 0#64 hov_sc' (st2.htail_sc _ hnv_le_ov) rfl,
                              hnv8_div]
                          have hqs_eq : qsL = st2.mid.qsL.set st2.nv.toNat
                              (vs.q_stamp[ov.toNat]?.getD 0#32) := by
                            rw [hqsL, hget ov.toNat 0#32 hov_qs' (st2.htail_qs _ hnv_le_ov) rfl,
                              hnv4_div]
                          exact hJ_b (vars_loop2_reg_body (qpL := st2.mid.qpL) (qnL := st2.mid.qnL)
                            st2 stR tgt' bst' n_un' hwk hv0_eq hv1_eq hfl1_eq hlv_eq hph_eq hpt_eq
                            hpb_eq hwb_eq hsc_eq hqs_eq hlen_v0 hlen_v1 hlen_fl1 hlen_lv hlen_ph
                            hlen_pt hlen_pb hlen_wb hlen_sc hlen_qs rfl rfl hlen_ps
                            (by rw [st2.mid.hvals, hL.values]; omega)
                            (by rw [hlen_v0, st2.mid.hvals, hL.values]; omega)
                            (by rw [st2.mid.hlevel]; have := hL.level; omega)
                            (by rw [hL.values]; omega) (by rw [hL.values]; omega)
                            (by have := hL.level; omega)) rfl rfl m_ps
                            (by simpa only [vars_loop2_reg_body, Std.ExtHashMap.sep_assoc]
                              using hm_ps)
                    · intro J_bst hJ_bst; sym => fsteps_nogrp <;> ftactic => rfl
                  · intro J_tgt hJ_tgt; sym => fsteps_nogrp <;> ftactic => rfl
            · intro J_rsn hJ_rsn
              let R_rsn : Mem 64 → Prop := array (t := i8) h.values v1L ⋆
                array (t := i32) h.flags fl1 ⋆ array (t := i8) h.phases st2.mid.phL ⋆
                array (t := i8) h.phases_target st2.mid.ptL ⋆
                array (t := i8) h.phases_best st2.mid.pbL ⋆
                array (t := i8) h.walk_best st2.mid.wbL ⋆ array64 h.score st2.mid.scL ⋆
                array (t := i32) h.q_stamp st2.mid.qsL ⋆ array (t := i32) h.pos st2.mid.posL ⋆ R_reg
              have hm_rsn : (array (t := i32) h.level lvL ⋆
                  array (t := i32) h.reason st2.mid.reasonL ⋆
                  array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_rsn) m_lv := by
                dsimp only [R_rsn]; framecalc
              refine vars_loopA_reg_rsn_wp Γ Q X h vs lvL st2.mid.reasonL st2.nv old_cv ov
                (st2.mid.valsL[2 * ov.toNat / 1]'hov_20_1) (st2.mid.reasonL[ov.toNat]'hov_rs')
                R_rsn m_lv J_rsn hmax_bd' hold_le hL st2.mid.hreason (hlen_lv.trans st2.mid.hlevel)
                hwk hnv_le_ov hov_lt_old
                (hget (2 * ov.toNat) 0#8 hov_20_1
                  (st2.htail_vals (2 * ov.toNat) (by omega)) (Nat.div_one _))
                (hget ov.toNat 0xFFFFFFFF#32 hov_rs' (st2.htail_rsn ov.toNat hnv_le_ov) rfl)
                ?_ st2.htail_rsn st2.hrsn hm_rsn
                fun stR m' hm' => hJ_rsn stR m' (by dsimp only [R_rsn] at hm'; framecalc)
              have hnv_val : st2.mid.levelL[ov.toNat]'hov_lv' = vs.level[ov.toNat]?.getD 0#32 := by
                have h1 := (List.getElem?_eq_getElem hov_lv').symm.trans
                  (st2.htail_lvl ov.toNat hnv_le_ov)
                rw [← h1, Option.getD_some]
              have hlvL' : lvL = st2.mid.levelL.set st2.nv.toNat
                  (st2.mid.levelL[ov.toNat]'hov_lv') := by rw [hlvL, hnv4_div]
              by_cases heq : st2.nv.toNat = ov.toNat
              · have h_set : (st2.mid.levelL.set st2.nv.toNat
                    (st2.mid.levelL[ov.toNat]'hov_lv'))[ov.toNat]? =
                    some (vs.level[ov.toNat]?.getD 0#32) := by
                  rw [heq, List.getElem?_set_self hov_lv', hnv_val]
                have hov_orig : ov.toNat < vs.level.length := by have := hL.level; omega
                rw [hlvL', h_set, List.getElem?_eq_getElem hov_orig, Option.getD_some]
              · have h_set : (st2.mid.levelL.set st2.nv.toNat
                    (st2.mid.levelL[ov.toNat]'hov_lv'))[ov.toNat]? = vs.level[ov.toNat]? := by
                  rw [List.getElem?_set_ne heq]; exact st2.htail_lvl ov.toNat hnv_le_ov
                rw [hlvL', h_set]
      · intro J_nu hJ_nu; sym => fsteps_nogrp <;> ftactic => rfl

private def vars_l3_st8 (ptr idx : Val i64) (imm : Int) (k : Expr Val Cont []) : Expr Val Cont [] :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var ptr, Arg.var idx, ())⟩ fun a =>
  Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm imm, ())⟩ fun b =>
  Expr.store (Arg.var b.fst) (Arg.var a.fst) k

private def vars_l3_st32 (ptr idx : Val i64) (imm : Int) (k : Expr Val Cont []) :
    Expr Val Cont [] := Expr.let_ ⟨OpCode.mul i64, (Arg.var idx, Arg.imm 4, ())⟩ fun a =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var ptr, Arg.var a.fst, ())⟩ fun b =>
  Expr.store (t := i32) (Arg.imm imm) (Arg.var b.fst) k

private def vars_loop3_expr (h : FullHdr) (ncv old_cv : Val i64)
    (k_exit : Expr Val Cont []) : Expr Val Cont [] := Expr.group (sig := [[i64]]) (fun _Js =>
    Blocks.cons (fun (p : Tup Val [i64]) =>
      Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl, (Arg.var p.fst, Arg.var old_cv, ())⟩
        fun c => Expr.jnz (Arg.var c.fst)
        (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun s1 =>
        Expr.let_ ⟨OpCode.shl i64, (Arg.var p.fst, Arg.var s1.fst, ())⟩ fun sh0 =>
        vars_l3_st8 h.values sh0.fst 0
          (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun s2 =>
          Expr.let_ ⟨OpCode.shl i64, (Arg.var p.fst, Arg.var s2.fst, ())⟩ fun sh1 =>
          Expr.let_ ⟨OpCode.or i64, (Arg.var sh1.fst, Arg.imm 1, ())⟩ fun o1 =>
          vars_l3_st8 h.values o1.fst 0
            (vars_l3_st32 h.flags p.fst 0 (vars_l3_st32 h.level p.fst 0
              (vars_l3_st32 h.reason p.fst 0xFFFFFFFF
                (Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 8, ())⟩ fun m8 =>
                Expr.let_ ⟨OpCode.add i64, (Arg.var h.score, Arg.var m8.fst, ())⟩ fun asc =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var asc.fst)
                  (vars_l3_st8 h.phases p.fst 0 (vars_l3_st8 h.phases_target p.fst 0
                    (vars_l3_st8 h.phases_best p.fst 0 (vars_l3_st8 h.walk_best p.fst 1
                      (vars_l3_st32 h.q_stamp p.fst 0 (vars_l3_st32 h.q_prev p.fst 0xFFFFFFFF
                        (vars_l3_st32 h.q_next p.fst 0xFFFFFFFF
                          (vars_l3_st32 h.pos p.fst 0xFFFFFFFF
                            (Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun v1 =>
                            Expr.jump _Js.fst (Arg.var v1.fst, ()))))))))))))))))
        k_exit) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.var ncv, ())

private theorem vars_loop3_wp (Γ : Env) (Q : Post [])
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (h : FullHdr) (vs : ArrVals) (mid0 : VarsMidSt vs) (ncv old_cv : BitVec 64)
    (R_l3 : Mem 64 → Prop) (m0 : Mem 64) (k_exit : Expr Val Cont [])
    (hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (hL : VarsArrLens h vs)
    (hvl0 : VarsValLvlOk ncv.toNat vs.work_stk2 vs.values vs.level mid0.valsL mid0.levelL)
    (hrsn0 : VarsRsnOk ncv.toNat old_cv.toNat vs.work_stk2 vs.work_stk1 vs.values vs.level
      vs.reason mid0.reasonL)
    (hm0 : (array (t := i8) h.values mid0.valsL ⋆ array (t := i32) h.flags mid0.flagsL ⋆
      array (t := i32) h.level mid0.levelL ⋆ array (t := i32) h.reason mid0.reasonL ⋆
      array (t := i8) h.phases mid0.phL ⋆ array (t := i8) h.phases_target mid0.ptL ⋆
      array (t := i8) h.phases_best mid0.pbL ⋆ array (t := i8) h.walk_best mid0.wbL ⋆
      array64 h.score mid0.scL ⋆ array (t := i32) h.q_stamp mid0.qsL ⋆
      array (t := i32) h.q_prev mid0.qpL ⋆ array (t := i32) h.q_next mid0.qnL ⋆
      array (t := i32) h.pos mid0.posL ⋆ R_l3) m0)
    (hExit : ∀ (st3 : VarsLoop3St vs ncv.toNat old_cv.toNat) (m' : Mem 64),
      ¬ st3.v.toNat < old_cv.toNat →
      (array (t := i8) h.values st3.mid.valsL ⋆ array (t := i32) h.flags st3.mid.flagsL ⋆
        array (t := i32) h.level st3.mid.levelL ⋆ array (t := i32) h.reason st3.mid.reasonL ⋆
        array (t := i8) h.phases st3.mid.phL ⋆ array (t := i8) h.phases_target st3.mid.ptL ⋆
        array (t := i8) h.phases_best st3.mid.pbL ⋆ array (t := i8) h.walk_best st3.mid.wbL ⋆
        array64 h.score st3.mid.scL ⋆ array (t := i32) h.q_stamp st3.mid.qsL ⋆
        array (t := i32) h.q_prev st3.mid.qpL ⋆ array (t := i32) h.q_next st3.mid.qnL ⋆
        array (t := i32) h.pos st3.mid.posL ⋆ R_l3) m' → wp Γ Q X k_exit m') :
    wp Γ Q X (vars_loop3_expr h ncv old_cv k_exit) m0 := by
  unfold vars_loop3_expr vars_l3_st8 vars_l3_st32
  refine wp_while_state (fun st3 : VarsLoop3St vs ncv.toNat old_cv.toNat => (st3.v, ()))
    (fun st3 => old_cv.toNat - st3.v.toNat)
    (fun st3 m3 => (array (t := i8) h.values st3.mid.valsL ⋆
      array (t := i32) h.flags st3.mid.flagsL ⋆ array (t := i32) h.level st3.mid.levelL ⋆
      array (t := i32) h.reason st3.mid.reasonL ⋆ array (t := i8) h.phases st3.mid.phL ⋆
      array (t := i8) h.phases_target st3.mid.ptL ⋆ array (t := i8) h.phases_best st3.mid.pbL ⋆
      array (t := i8) h.walk_best st3.mid.wbL ⋆ array64 h.score st3.mid.scL ⋆
      array (t := i32) h.q_stamp st3.mid.qsL ⋆ array (t := i32) h.q_prev st3.mid.qpL ⋆
      array (t := i32) h.q_next st3.mid.qnL ⋆ array (t := i32) h.pos st3.mid.posL ⋆ R_l3) m3) ?_ ?_
  · intro J3 hJ3; exact hJ3 ⟨ncv, mid0, Nat.le_refl _, hncv_le, hvl0, hrsn0⟩ m0 hm0
  · rintro J3 st3 m3 hm3 hstep3
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hv_lt : st3.v.toNat < old_cv.toNat := hc
          have hv_max : st3.v.toNat < h.max_vars.toNat := by omega
          have hv_63 : st3.v.toNat < 2 ^ 63 := by omega
          obtain ⟨hv4_div, hv4_mod, hv8_div, hv8_mod⟩ := vars_mul48_bd st3.v (by omega)
          have hv_v0 : (st3.v <<< 1#64).toNat / 1 < st3.mid.valsL.length := by
            rw [Nat.div_one, bv64_shl1_bv_toNat (by omega), st3.mid.hvals, hL.values]; omega
          have hv_v1 : ((st3.v <<< 1#64) ||| 1#64).toNat / 1 < st3.mid.valsL.length := by
            rw [Nat.div_one, vars_shl1_or1 hv_63, st3.mid.hvals, hL.values]; omega
          have hv_fl : (st3.v * 4#64).toNat / 4 < st3.mid.flagsL.length := by
            rw [hv4_div, st3.mid.hflags]; have := hL.flags; omega
          have hv_lv : (st3.v * 4#64).toNat / 4 < st3.mid.levelL.length := by
            rw [hv4_div, st3.mid.hlevel]; have := hL.level; omega
          have hv_rs : (st3.v * 4#64).toNat / 4 < st3.mid.reasonL.length := by
            rw [hv4_div, st3.mid.hreason]; have := hL.reason; omega
          have hv_sc : (st3.v * 8#64).toNat / 8 < st3.mid.scL.length := by
            rw [hv8_div, st3.mid.hsc]; have := hL.score; omega
          have hv_ph : st3.v.toNat / 1 < st3.mid.phL.length := by
            rw [Nat.div_one, st3.mid.hph]; have := hL.phases; omega
          have hv_pt : st3.v.toNat / 1 < st3.mid.ptL.length := by
            rw [Nat.div_one, st3.mid.hpt]; have := hL.phases_target; omega
          have hv_pb : st3.v.toNat / 1 < st3.mid.pbL.length := by
            rw [Nat.div_one, st3.mid.hpb]; have := hL.phases_best; omega
          have hv_wb : st3.v.toNat / 1 < st3.mid.wbL.length := by
            rw [Nat.div_one, st3.mid.hwb]; have := hL.walk_best; omega
          have hv_qs : (st3.v * 4#64).toNat / 4 < st3.mid.qsL.length := by
            rw [hv4_div, st3.mid.hqs]; have := hL.q_stamp; omega
          have hv_qp : (st3.v * 4#64).toNat / 4 < st3.mid.qpL.length := by
            rw [hv4_div, st3.mid.hqp]; have := hL.q_prev; omega
          have hv_qn : (st3.v * 4#64).toNat / 4 < st3.mid.qnL.length := by
            rw [hv4_div, st3.mid.hqn]; have := hL.q_next; omega
          have hv_ps : (st3.v * 4#64).toNat / 4 < st3.mid.posL.length := by
            rw [hv4_div, st3.mid.hpos]; have := hL.pos; omega
          sym =>
            fsteps
            ftactic =>
              rename_i _ v0L hv0L hlen_v0 _ _ v1L hv1L hlen_v1 _ _ fl1 _ hlen_fl _ _ lv1 hlv1
                hlen_lv _ _ rs1 hrs1 hlen_rs _ _ sc1 _ hlen_sc _ _ ph1 _ hlen_ph _ _ pt1 _ hlen_pt
                _ _ pb1 _ hlen_pb _ _ wb1 _ hlen_wb _ _ qs1 _ hlen_qs _ _ qp1 _ hlen_qp _ _ qn1 _
                hlen_qn _ m_ps ps1 _ hlen_ps hm_ps
              have hv1_bd : st3.v.toNat + 1 < 2 ^ 64 := by omega
              refine hstep3 (vars_loop3_step st3 hv_lt hv1_bd
                (by rw [hv0L, vars_shl1_nat hv_63, Nat.div_one]; rfl)
                (by rw [hv1L, vars_shl1_or1_nat hv_63, Nat.div_one]; rfl)
                (by rw [hlv1, hv4_div]; rfl) (by rw [hrs1, hv4_div]; rfl)
                hlen_v0 hlen_v1 hlen_fl hlen_lv hlen_rs hlen_sc hlen_ph hlen_pt hlen_pb
                hlen_wb hlen_qs hlen_qp hlen_qn hlen_ps)
                m_ps (by dsimp only [vars_loop3_step]; rw [bv64_add1_toNat hv1_bd]; omega)
                (by simpa only [vars_loop3_step, Std.ExtHashMap.sep_assoc] using hm_ps)
      · ftactic => exact hExit st3 m3 hc hm3

private def vars_fdec_loop_expr (h : FullHdr) (hp : Val i64) (J_cl : Cont []) :
    Expr Val Cont [] :=
  Expr.group (sig := [[i64]]) (fun Jf => Blocks.cons (fun (pf : Tup Val [i64]) =>
    veLdHp hp 160 fun ld => veCmp64 .ule (Arg.var pf.fst) (Arg.var ld) fun c => Expr.jnz (Arg.var c)
      (veIdx4 h.frame_dec (Arg.var pf.fst) fun p6 => Expr.load i32 (Arg.var p6) fun ld =>
      Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p7 =>
      veLdZ32 h.work_stk1 p7.fst fun ld1 => veIdx4 h.frame_dec (Arg.var pf.fst) fun p12 =>
      Expr.let_ ⟨OpCode.shl i32, (Arg.var ld1, Arg.imm 1, ())⟩ fun p13 =>
      Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p14 =>
      Expr.let_ ⟨OpCode.or i32, (Arg.var p13.fst, Arg.var p14.fst, ())⟩ fun p15 =>
      Expr.store (Arg.var p15.fst) (Arg.var p12)
      (veAdd (Arg.var pf.fst) (Arg.imm 1) fun p16 => Expr.jump Jf.fst (Arg.var p16, ())))
      (Expr.jump J_cl ())) Blocks.nil) fun Jf => Expr.jump Jf.fst (Arg.imm 1, ())

private def vars_cur_lvl_pos_expr (h : FullHdr) (hp : Val i64) (J_cl : Cont []) :
    Expr Val Cont [] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun (p : Tup Val [i64]) =>
    veLdHp hp 144 fun ld => veCmp64 .ult (Arg.var p.fst) (Arg.var ld) fun c => Expr.jnz (Arg.var c)
      (veIdx4 h.trail (Arg.var p.fst) fun p4 => Expr.load i32 (Arg.var p4) fun ld =>
      Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p5 =>
      veLdZ32 h.work_stk1 p5.fst fun ld1 =>
      Expr.let_ ⟨OpCode.shl i32, (Arg.var ld1, Arg.imm 1, ())⟩ fun p9 =>
      Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p10 =>
      Expr.let_ ⟨OpCode.or i32, (Arg.var p9.fst, Arg.var p10.fst, ())⟩ fun p11 =>
      veIdx4 h.trail (Arg.var p.fst) fun p13 => Expr.store (Arg.var p11.fst) (Arg.var p13)
      (veIdxZ4 h.trail_pos ld1 fun p16 => Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p.fst, ())⟩
        fun p17 => Expr.store (Arg.var p17.fst) (Arg.var p16)
      (veAdd (Arg.var p.fst) (Arg.imm 1) fun p18 => Expr.jump Js.fst (Arg.var p18, ()))))
      (vars_fdec_loop_expr h hp J_cl)) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem vars_bv32_remap_eq (mv x : BitVec 32) (hmv : mv.toNat < 2 ^ 31) :
    (mv <<< (1 : Nat)) ||| (x &&& 1#32) = BitVec.ofNat 32 (2 * mv.toNat + x.toNat % 2) := by
  have hx : ((x &&& 1#32) = 0#32 ∧ x.toNat % 2 = 0) ∨ ((x &&& 1#32) = 1#32 ∧ x.toNat % 2 = 1) := by
    have hmod : (x &&& 1#32).toNat = x.toNat % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one x.toNat with hm | hm
    · exact Or.inl ⟨BitVec.eq_of_toNat_eq (by rw [hmod, hm]; rfl), hm⟩
    · exact Or.inr ⟨BitVec.eq_of_toNat_eq (by rw [hmod, hm]; rfl), hm⟩
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rcases hx with ⟨h0, hm⟩ | ⟨h1, hm⟩
  · rw [h0, hm, Nat.add_zero]
    apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind
  · rw [h1, hm]
    apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind

private theorem vars_fdec_loop_wp (Γ : Env) (Q : Post [])
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (h : FullHdr) (vs : ArrVals) (hp old_cv ncv : BitVec 64)
    (ft1 fd1 trlL tposL : List (BitVec 32)) (R_cl : Mem 64 → Prop) (mT : Mem 64) (J_cl : Cont [])
    (hne0 : h.cur_level ≠ 0#64) (hmax_bd32 : h.max_vars.toNat < 2 ^ 31)
    (hold_le : old_cv.toNat ≤ h.max_vars.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hlvl_le : h.cur_level.toNat ≤ h.max_vars.toNat)
    (hL : VarsArrLens h vs) (hfd1_eq : fd1 = vs.frame_dec.set 0 0xFFFFFFFF#32)
    (hlen_fd : fd1.length = vs.frame_dec.length)
    (htrl_len : trlL.length = vs.trail.length) (htpos_len : tposL.length = vs.trail_pos.length)
    (hpos2 : ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat → have dv := (vs.frame_dec[L]?.getD 0#32).toNat / 2
      dv < old_cv.toNat ∧ (vs.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)
    (htrl_ok : ∀ i < h.trail_end.toNat, let tl := (vs.trail[i]?.getD 0#32).toNat
      let mv := (vs.work_stk1[tl / 2]?.getD 0xFFFFFFFF#32).toNat
      trlL[i]? = some (BitVec.ofNat 32 (2 * mv + tl % 2)) ∧ ((∀ j, i < j → j < h.trail_end.toNat →
        (vs.work_stk1[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ mv) →
        (tposL[mv]?.getD 0#32).toNat = i))
    (hmT : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.trail trlL ⋆
      array (t := i32) h.trail_pos tposL ⋆ array (t := i32) h.frame_trail ft1 ⋆
      array (t := i32) h.frame_dec fd1 ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_cl) mT)
    (hJ_cl : ∀ (st : VarsCurLvlOut h ncv vs) (m' : Mem 64), (Eq ({ h with
        trail_end := st.trl_end', propagated := st.prop' }.toBytes.At hp) ⋆
        array (t := i32) h.trail st.trlL ⋆ array (t := i32) h.trail_pos st.tposL ⋆
        array (t := i32) h.frame_trail ft1 ⋆ array (t := i32) h.frame_dec st.fdecL ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_cl) m' → J_cl () m') :
    wp Γ Q X (vars_fdec_loop_expr h hp J_cl) mT := by
  dsimp only [vars_fdec_loop_expr, veAdd, veMul, veZext, veIdx4, veIdxZ4, veLdZ32, veLdHp,
    veCmp64]
  refine wp_while_state (fun stF : VarsFdecSt fd1 vs.work_stk1 h.cur_level.toNat => (stF.li, ()))
    (fun stF => h.cur_level.toNat + 1 - stF.li.toNat)
    (fun stF mF => (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.trail trlL ⋆
      array (t := i32) h.trail_pos tposL ⋆ array (t := i32) h.frame_trail ft1 ⋆
      array (t := i32) h.frame_dec stF.fdecL ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      R_cl) mF) ?_ ?_
  · intro JF hJF
    exact hJF ⟨1#64, fd1, by change 1 ≤ 1; omega, by change 1 ≤ h.cur_level.toNat + 1; omega, rfl,
      fun _ _ => rfl, fun _ _ h2 => by change _ < 1 at h2; omega⟩ mT hmT
  · rintro JF stF mF hmF hstepF
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hli_le : stF.li.toNat ≤ h.cur_level.toNat := hc
          have hli_max : stF.li.toNat < h.max_vars.toNat + 1 := by omega
          have hm4f := vars_mul48_bd stF.li (by omega); have hm4f_m := hm4f.2.1
          have hli_fd : (stF.li * 4#64).toNat / 4 < stF.fdecL.length := by
            rw [hm4f.1, stF.hfdec, hlen_fd]; have := hL.frame_dec; omega
          have hfd1_ne : fd1[stF.li.toNat]? = vs.frame_dec[stF.li.toNat]? :=
            (congrArg (fun l => l[stF.li.toNat]?) hfd1_eq).trans
              (List.getElem?_set_ne (by have := stF.hli; omega))
          have hdl_eq : stF.fdecL[(stF.li * 4#64).toNat / 4]'hli_fd =
              vs.frame_dec[stF.li.toNat]?.getD 0#32 := by
            rw [← (List.getElem?_eq_getElem hli_fd).symm.trans
              ((congrArg (fun k => stF.fdecL[k]?) hm4f.1).trans
                ((stF.htail stF.li.toNat (Nat.le_refl _)).trans hfd1_ne)), Option.getD_some]
          have hpre := hpos2 stF.li.toNat stF.hli hli_le
          have hshr32 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by grind
          have hm4dl := vars_mul48_bd
            ((stF.fdecL[(stF.li * 4#64).toNat / 4]'hli_fd >>> (1 : Nat)).setWidth 64)
            (by rw [bv32_setWidth64_toNat, hshr32, hdl_eq]; dsimp only at hpre; omega)
          have hm4dl_m := hm4dl.2.1
          have hwk_bd : ((stF.fdecL[(stF.li * 4#64).toNat / 4]'hli_fd >>> (1 : Nat)).setWidth 64 *
              4#64).toNat / 4 < vs.work_stk1.length := by
            rw [hm4dl.1, bv32_setWidth64_toNat, hshr32, hdl_eq]
            have := hL.work_stk1; dsimp only at hpre; omega
          sym =>
            fsteps
            ftactic =>
              rename_i m_fd' fd' hfd' hlen_fd' hm_fd'
              have hli1_bd : stF.li.toNat + 1 < 2 ^ 64 := by omega
              have hmv_eq : vs.work_stk1[((stF.fdecL[(stF.li * 4#64).toNat / 4]'hli_fd >>>
                  (1 : Nat)).setWidth 64 * 4#64).toNat / 4]'hwk_bd =
                  vs.work_stk1[(vs.frame_dec[stF.li.toNat]?.getD 0#32).toNat / 2]?.getD
                    0xFFFFFFFF#32 := by
                have hidx : ((stF.fdecL[(stF.li * 4#64).toNat / 4]'hli_fd >>> (1 : Nat)).setWidth
                    64 * 4#64).toNat / 4 = (vs.frame_dec[stF.li.toNat]?.getD 0#32).toNat / 2 := by
                  rw [hm4dl.1, bv32_setWidth64_toNat, hdl_eq]; rfl
                rw [← (List.getElem?_eq_getElem hwk_bd).symm.trans
                  (congrArg (fun k => vs.work_stk1[k]?) hidx), Option.getD_some]
              let dl_r := stF.fdecL[(stF.li * 4#64).toNat / 4]'hli_fd
              have hwk_s : (dl_r >>> (1 : Nat)).toNat < vs.work_stk1.length := by
                dsimp only [dl_r]; rw [hdl_eq, hshr32]; have := hL.work_stk1
                dsimp only at hpre; omega
              let mv_s := vs.work_stk1[(dl_r >>> (1 : Nat)).toNat]'hwk_s
              have hmv_s : mv_s = vs.work_stk1[(vs.frame_dec[stF.li.toNat]?.getD 0#32).toNat / 2
                  ]?.getD 0xFFFFFFFF#32 := by
                have hidx : (dl_r >>> (1 : Nat)).toNat =
                    (vs.frame_dec[stF.li.toNat]?.getD 0#32).toNat / 2 := by
                  dsimp only [dl_r]; rw [hdl_eq, hshr32]
                rw [← (List.getElem?_eq_getElem hwk_s).symm.trans
                  (congrArg (fun k => vs.work_stk1[k]?) hidx), Option.getD_some]
              have hmv_lt31' : mv_s.toNat < 2 ^ 31 := by rw [hmv_s]; dsimp only at hpre; omega
              let ml := BitVec.ofNat 32
                (2 * (vs.work_stk1[(vs.frame_dec[stF.li.toNat]?.getD 0#32).toNat / 2]?.getD
                  0xFFFFFFFF#32).toNat + (vs.frame_dec[stF.li.toNat]?.getD 0#32).toNat % 2)
              have hml_eq : (mv_s <<< (1 : Nat)) ||| (dl_r &&& 1#32) = ml := by
                dsimp only [ml, dl_r]; rw [vars_bv32_remap_eq _ _ hmv_lt31', hmv_s, hdl_eq]
              have hfd'' : fd' = stF.fdecL.set stF.li.toNat ml := by
                rw [hfd', hml_eq]; exact congrArg (fun k => stF.fdecL.set k ml) hm4f.1
              refine hstepF ⟨stF.li + 1#64, fd', by rw [bv64_add1_toNat hli1_bd]; omega,
                by rw [bv64_add1_toNat hli1_bd]; omega, hlen_fd'.trans stF.hfdec,
                (fun k hk => by rw [bv64_add1_toNat hli1_bd] at hk
                                rw [hfd'', List.getElem?_set_ne (by omega)]
                                exact stF.htail k (by omega)),
                (by rw [bv64_add1_toNat hli1_bd, hfd'']
                    exact vars_fdec_step (by rw [stF.hfdec, hlen_fd]; have := hL.frame_dec; omega)
                      (by dsimp only [ml]; rw [hfd1_ne]) stF.hok)⟩
                m_fd' (by rw [bv64_add1_toNat hli1_bd]; omega)
                (by simpa only [Std.ExtHashMap.sep_assoc] using hm_fd')
      · ftactic =>
          have hli_gt : h.cur_level.toNat + 1 ≤ stF.li.toNat := by have := stF.hli_le; omega
          have hfd_ok : FrameDecOk { h with cur_vars := ncv } stF.fdecL := by
            intro L hL1 hL2; dsimp only at hL2; have hfd1_L : fd1[L]? = vs.frame_dec[L]? :=
              (congrArg (fun l => l[L]?) hfd1_eq).trans (List.getElem?_set_ne (by omega))
            have h1 := stF.hok L hL1 (by omega); dsimp only at h1; rw [hfd1_L] at h1
            have hmvl := (hpos2 L hL1 hL2).2
            rw [h1, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            change _ < 2 * ncv.toNat; omega
          have hfd_remap : ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
              let dl := (vs.frame_dec[L]?.getD 0#32).toNat
              let mv := (vs.work_stk1[dl / 2]?.getD 0xFFFFFFFF#32).toNat
              stF.fdecL[L]? = some (BitVec.ofNat 32 (2 * mv + dl % 2)) := by
            intro L h1 h2; have hfd1_L : fd1[L]? = vs.frame_dec[L]? :=
              (congrArg (fun l => l[L]?) hfd1_eq).trans (List.getElem?_set_ne (by omega))
            have h_ := stF.hok L h1 (by omega); dsimp only at h_ ⊢; rwa [hfd1_L] at h_
          exact hJ_cl ⟨trlL, tposL, stF.fdecL, h.trail_end, h.propagated, htrl_len, htpos_len,
            stF.hfdec.trans hlen_fd, by simp [hne0], by simp [hne0], fun he => absurd he hne0,
            hfd_ok, fun _ => ⟨htrl_ok, hfd_remap⟩⟩ mF (by simpa [hne0] using hmF)

private theorem vars_cur_lvl_pos_wp (Γ : Env) (Q : Post [])
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (h : FullHdr) (vs : ArrVals) (hp old_cv ncv : BitVec 64)
    (ft1 fd1 : List (BitVec 32)) (R_cl : Mem 64 → Prop) (m0 : Mem 64) (J_cl : Cont [])
    (hmax_bd32 : h.max_vars.toNat < 2 ^ 31) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (htrl_le : h.trail_end.toNat ≤ h.max_vars.toNat)
    (hlvl_le : h.cur_level.toNat ≤ h.max_vars.toNat) (hpos : 0 < h.cur_level.toNat)
    (hL : VarsArrLens h vs) (hfd1_eq : fd1 = vs.frame_dec.set 0 0xFFFFFFFF#32)
    (hlen_fd : fd1.length = vs.frame_dec.length) (hpos_pre : (∀ i < h.trail_end.toNat,
        have v := (vs.trail[i]?.getD 0#32).toNat / 2
        v < old_cv.toNat ∧ (vs.work_stk1[v]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) ∧
      ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat → have dv := (vs.frame_dec[L]?.getD 0#32).toNat / 2
        dv < old_cv.toNat ∧ (vs.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)
    (hm0 : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.trail vs.trail ⋆
      array (t := i32) h.trail_pos vs.trail_pos ⋆ array (t := i32) h.frame_trail ft1 ⋆
      array (t := i32) h.frame_dec fd1 ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_cl) m0)
    (hJ_cl : ∀ (st : VarsCurLvlOut h ncv vs) (m' : Mem 64), (Eq ({ h with
          trail_end := st.trl_end'
          propagated := st.prop' }.toBytes.At hp) ⋆ array (t := i32) h.trail st.trlL ⋆
        array (t := i32) h.trail_pos st.tposL ⋆ array (t := i32) h.frame_trail ft1 ⋆
        array (t := i32) h.frame_dec st.fdecL ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_cl) m' → J_cl () m') :
    wp Γ Q X (vars_cur_lvl_pos_expr h hp J_cl) m0 := by
  have hne0 : h.cur_level ≠ 0#64 := by intro he; rw [he] at hpos; simp at hpos
  dsimp only [vars_cur_lvl_pos_expr, veAdd, veMul, veZext, veIdx4, veIdxZ4, veLdZ32, veLdHp,
    veCmp64]
  refine wp_while_state (fun stT : VarsTrailSt vs.trail vs.trail_pos vs.work_stk1
      h.trail_end.toNat ncv.toNat => (stT.ti, ()))
    (fun stT => h.trail_end.toNat - stT.ti.toNat)
    (fun stT mT => (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.trail stT.trlL ⋆
      array (t := i32) h.trail_pos stT.tposL ⋆ array (t := i32) h.frame_trail ft1 ⋆
      array (t := i32) h.frame_dec fd1 ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_cl) mT) ?_ ?_
  · intro JT hJT
    exact hJT ⟨0#64, vs.trail, vs.trail_pos, Nat.zero_le _, rfl, rfl, fun _ _ => rfl,
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩ m0 hm0
  · rintro JT stT mT hmT hstepT
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hti_lt : stT.ti.toNat < h.trail_end.toNat := hc
          have hti_max : stT.ti.toNat < h.max_vars.toNat := by omega
          have hm4t := vars_mul48_bd stT.ti (by omega); have _ := hm4t.2.1
          have hti_trl : (stT.ti * 4#64).toNat / 4 < stT.trlL.length := by
            rw [hm4t.1, stT.htrl]; have := hL.trail; omega
          have hshr32 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by grind
          have htl_eq : stT.trlL[(stT.ti * 4#64).toNat / 4]'hti_trl =
              vs.trail[stT.ti.toNat]?.getD 0#32 := by
            rw [← (List.getElem?_eq_getElem hti_trl).symm.trans
              ((congrArg (fun k => stT.trlL[k]?) hm4t.1).trans
                (stT.htail stT.ti.toNat (Nat.le_refl _))), Option.getD_some]
          have hpre := hpos_pre.1 stT.ti.toNat hti_lt
          have htl_half : ((stT.trlL[(stT.ti * 4#64).toNat / 4]'hti_trl >>> (1 : Nat)).setWidth
              64).toNat < old_cv.toNat := by
            rw [bv32_setWidth64_toNat, htl_eq, hshr32]; exact hpre.1
          have hm4tl := vars_mul48_bd
            ((stT.trlL[(stT.ti * 4#64).toNat / 4]'hti_trl >>> (1 : Nat)).setWidth 64) (by omega)
          have _ := hm4tl.2.1
          have hwk_bd : ((stT.trlL[(stT.ti * 4#64).toNat / 4]'hti_trl >>> (1 : Nat)).setWidth 64 *
              4#64).toNat / 4 < vs.work_stk1.length := by rw [hm4tl.1]; have := hL.work_stk1; omega
          have hmv_eq : vs.work_stk1[((stT.trlL[(stT.ti * 4#64).toNat / 4]'hti_trl >>>
              (1 : Nat)).setWidth 64 * 4#64).toNat / 4]'hwk_bd =
              vs.work_stk1[(vs.trail[stT.ti.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 := by
            have hidx : ((stT.trlL[(stT.ti * 4#64).toNat / 4]'hti_trl >>> (1 : Nat)).setWidth 64 *
                4#64).toNat / 4 = (vs.trail[stT.ti.toNat]?.getD 0#32).toNat / 2 := by
              rw [hm4tl.1, bv32_setWidth64_toNat, htl_eq]; rfl
            rw [← (List.getElem?_eq_getElem hwk_bd).symm.trans
              (congrArg (fun k => vs.work_stk1[k]?) hidx), Option.getD_some]
          have hmv_lt_ncv : (vs.work_stk1[((stT.trlL[(stT.ti * 4#64).toNat / 4]'hti_trl >>>
              (1 : Nat)).setWidth 64 * 4#64).toNat / 4]'hwk_bd).toNat < ncv.toNat := by
            rw [hmv_eq]; exact hpre.2
          have hm4mv := vars_mul48_bd
            (BitVec.setWidth 64 (vs.work_stk1[((stT.trlL[(stT.ti * 4#64).toNat / 4]'hti_trl >>>
              (1 : Nat)).setWidth 64 * 4#64).toNat / 4]'hwk_bd))
            (by rw [bv32_setWidth64_toNat]; omega)
          have _ := hm4mv.2.1
          have hmv_tp : (BitVec.setWidth 64 (vs.work_stk1[((stT.trlL[(stT.ti * 4#64).toNat /
              4]'hti_trl >>> (1 : Nat)).setWidth 64 * 4#64).toNat / 4]'hwk_bd) * 4#64).toNat /
              4 < stT.tposL.length := by
            rw [hm4mv.1, bv32_setWidth64_toNat, stT.htpos]; have := hL.trail_pos; omega
          sym =>
            fsteps
            ftactic =>
              rename_i _ trl1 htrl1 hlen_trl _ m_tp tpos1 htpos1 hlen_tp hm_tp
              have hti1_bd : stT.ti.toNat + 1 < 2 ^ 64 := by omega
              let tl_r := stT.trlL[(stT.ti * 4#64).toNat / 4]'hti_trl
              have hwk_s : (tl_r >>> (1 : Nat)).toNat < vs.work_stk1.length := by
                dsimp only [tl_r]; rw [htl_eq, hshr32]; have := hL.work_stk1; omega
              let mv_s := vs.work_stk1[(tl_r >>> (1 : Nat)).toNat]'hwk_s
              have hmv_s : mv_s = vs.work_stk1[(vs.trail[stT.ti.toNat]?.getD 0#32).toNat / 2]?.getD
                  0xFFFFFFFF#32 := by
                have hidx : (tl_r >>> (1 : Nat)).toNat =
                    (vs.trail[stT.ti.toNat]?.getD 0#32).toNat / 2 := by
                  dsimp only [tl_r]; rw [htl_eq, hshr32]
                rw [← (List.getElem?_eq_getElem hwk_s).symm.trans
                  (congrArg (fun k => vs.work_stk1[k]?) hidx), Option.getD_some]
              have hmv_lt31 : mv_s.toNat < 2 ^ 31 := by rw [hmv_s]; omega
              let ml := BitVec.ofNat 32
                (2 * (vs.work_stk1[(vs.trail[stT.ti.toNat]?.getD 0#32).toNat / 2]?.getD
                  0xFFFFFFFF#32).toNat + (vs.trail[stT.ti.toNat]?.getD 0#32).toNat % 2)
              have hml_eq : (mv_s <<< (1 : Nat)) ||| (tl_r &&& 1#32) = ml := by
                dsimp only [ml, tl_r]; rw [vars_bv32_remap_eq _ _ hmv_lt31, hmv_s, htl_eq]
              have htrl1' : trl1 = stT.trlL.set stT.ti.toNat ml := by
                rw [htrl1, hml_eq]; exact congrArg (fun k => stT.trlL.set k ml) hm4t.1
              have htpos1' : tpos1 = stT.tposL.set
                  (vs.work_stk1[(vs.trail[stT.ti.toNat]?.getD 0#32).toNat / 2]?.getD
                    0xFFFFFFFF#32).toNat (stT.ti.setWidth 32) := by
                have htpos_eq : stT.tposL.set mv_s.toNat (stT.ti.setWidth 32) =
                    stT.tposL.set (vs.work_stk1[(vs.trail[stT.ti.toNat]?.getD 0#32).toNat / 2]?.getD
                      0xFFFFFFFF#32).toNat (stT.ti.setWidth 32) := by rw [hmv_s]
                exact htpos1.trans htpos_eq
              refine hstepT ⟨stT.ti + 1#64, trl1, tpos1, by rw [bv64_add1_toNat hti1_bd]; omega,
                hlen_trl.trans stT.htrl, hlen_tp.trans stT.htpos, (fun k hk => by
                  rw [bv64_add1_toNat hti1_bd] at hk; rw [htrl1', List.getElem?_set_ne (by omega)]
                  exact stT.htail k (by omega)),
                (by rw [bv64_add1_toNat hti1_bd, htrl1', htpos1']
                    exact vars_trail_step
                      (mv := vs.work_stk1[(vs.trail[stT.ti.toNat]?.getD 0#32).toNat / 2]?.getD
                        0xFFFFFFFF#32)
                      (by rw [stT.htrl]; exact Nat.lt_of_lt_of_le hti_max hL.trail)
                      (by rw [stT.htpos]; have := hL.trail_pos; have := hmv_eq; have := hmv_lt_ncv
                          omega)
                      (by omega) rfl rfl stT.hok)⟩
                m_tp (by rw [bv64_add1_toNat hti1_bd]; omega)
                (by simpa only [Std.ExtHashMap.sep_assoc] using hm_tp)
      · ftactic =>
          have hti_eq : stT.ti.toNat = h.trail_end.toNat := by have := stT.hti; omega
          refine vars_fdec_loop_wp Γ Q X h vs hp old_cv ncv ft1 fd1 stT.trlL stT.tposL R_cl mT
            J_cl hne0 hmax_bd32 hold_le hncv_le hlvl_le hL hfd1_eq hlen_fd stT.htrl stT.htpos
            hpos_pre.2 ?_ hmT hJ_cl
          intro i hi
          have hti_lt : i < stT.ti.toNat := by omega
          exact ⟨(stT.hok i hti_lt).1, fun huniq => (stT.hok i hti_lt).2 fun j hj1 hj2 =>
            huniq j hj1 (by omega)⟩

private def vars_swp_step_expr (wk1_ptr fl_ptr swp old_cv ncv : Val i64)
    (sq ovs : Val i32) (Js3 : Cont [i32]) : Expr Val Cont [] :=
  veZext (Arg.var ovs) fun p12 => veCmp64 .ult (Arg.var p12) (Arg.var old_cv) fun c =>
  Expr.jnz (Arg.var c) (veLdZ32 wk1_ptr ovs fun nvs =>
    Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun (pn : Tup Val [i32]) =>
      Expr.jump Js3 (Arg.var pn.fst, ())) Blocks.nil)
    fun Js4 => veCmp32 .ne (Arg.var nvs) (Arg.imm 0xFFFFFFFF) fun c => Expr.jnz (Arg.var c)
      (veZext (Arg.var nvs) fun p18 => veCmp64 .ult (Arg.var p18) (Arg.var ncv) fun c =>
      Expr.jnz (Arg.var c) (veLdZ32 fl_ptr nvs fun flv =>
        Expr.let_ ⟨OpCode.and i32, (Arg.var flv, Arg.imm 1, ())⟩ fun p23 =>
        veCmp32 .ne (Arg.var p23.fst) (Arg.imm 0) fun c => Expr.jnz (Arg.var c)
          (veIdxZ4 swp sq fun p27 => Expr.store (Arg.var nvs) (Arg.var p27)
            (Expr.let_ ⟨OpCode.add i32, (Arg.var sq, Arg.imm 1, ())⟩ fun p28 =>
            Expr.jump Js4.fst (Arg.var p28.fst, ())))
          (Expr.jump Js4.fst (Arg.var sq, ()))) (Expr.jump Js4.fst (Arg.var sq, ())))
      (Expr.jump Js4.fst (Arg.var sq, ()))) (Expr.jump Js3 (Arg.var sq, ()))

private def vars_swp_expr (hp gu_ptr wk1_ptr fl_ptr old_cv ncv : Val i64) (slen : Val i32)
    (J_swp : Cont []) : Expr Val Cont [] :=
  veCmp32 .ugt (Arg.var slen) (Arg.imm 0) fun c => Expr.jnz (Arg.var c)
    (veLdHp hp 768 fun ld2 => veAdd (Arg.var ld2) (Arg.imm 1) fun p =>
    Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 2, ())⟩ fun p1 =>
    Expr.let_ ⟨OpCode.shl i64, (Arg.var p, Arg.var p1.fst, ())⟩ fun p =>
    veAdd (Arg.var p.fst) (Arg.imm 7) fun p => Expr.let_ ⟨OpCode.not i64, (Arg.imm 7, ())⟩ fun p2 =>
    Expr.let_ ⟨OpCode.and i64, (Arg.var p, Arg.var p2.fst, ())⟩ fun p => veLdHp hp 112 fun ld3 =>
    Expr.let_ ⟨OpCode.sub i64, (Arg.var ld3, Arg.var p.fst, ())⟩ fun swp =>
    Expr.group (sig := [[i32, i32]]) (fun Js1 => Blocks.cons (fun (p4 : Tup Val [i32, i32]) =>
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        veZext (Arg.imm 23) fun z => veIdx4 gu_ptr (Arg.var z) fun a =>
        Expr.store (Arg.var p4.fst) (Arg.var a) (Expr.jump J_swp ())) Blocks.nil)
      fun Js2 => veCmp32 .ult (Arg.var p4.snd.fst) (Arg.var slen) fun c => Expr.jnz (Arg.var c)
        (veZext (Arg.var p4.snd.fst) fun p6 => veLdHp hp 768 fun ldm =>
        veCmp64 .ule (Arg.var p6) (Arg.var ldm) fun c => Expr.jnz (Arg.var c)
          (veLdZ32 swp.fst p4.snd.fst fun ovs =>
          Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun (sqo : Tup Val [i32]) =>
            Expr.let_ ⟨OpCode.add i32, (Arg.var p4.snd.fst, Arg.imm 1, ())⟩ fun si1 =>
            Expr.jump Js1.fst (Arg.var sqo.fst, Arg.var si1.fst, ())) Blocks.nil)
          fun Js3 => vars_swp_step_expr wk1_ptr fl_ptr swp.fst old_cv ncv p4.fst ovs Js3.fst)
          (Expr.jump Js2.fst ()))
        (Expr.jump Js2.fst ())) Blocks.nil)
    fun Js1 => Expr.jump Js1.fst (Arg.imm 0, Arg.imm 0, ())) (Expr.jump J_swp ())

private theorem vars_swp_step_wp (Γ : Env) (Q : Post [])
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (hp old_cv ncv swp_p : BitVec 64) (sq si ovs : BitVec 32) (lim : Nat) (h : FullHdr)
    (sched0 schedL wk1L flL guL : List (BitVec 32)) (R_swp : Mem 64 → Prop) (m1 : Mem 64)
    (Js3 : Cont [i32]) (hmax_bd32 : h.max_vars.toNat < 2 ^ 31)
    (_hmax_bd' : h.max_vars.toNat < 2 ^ 60)
    (hsq_le : sq.toNat ≤ si.toNat) (hsi_lt : si.toNat < lim) (hlim_le : lim ≤ h.max_vars.toNat + 1)
    (hlen : schedL.length = sched0.length)
    (hsch_len : sched0.length = 2 * ((4 * (h.max_vars.toNat + 1) + 7) / 8))
    (hwk1 : h.max_vars.toNat ≤ wk1L.length) (hfl : h.max_vars.toNat ≤ flL.length)
    (hold_le : old_cv.toNat ≤ h.max_vars.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hm1 : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆ array (t := i32) h.flags flL ⋆
      array (t := i32) swp_p schedL ⋆ array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m1)
    (hJs3 : ∀ sqo m3, (sqo.toNat ≤ si.toNat + 1 ∧ ∃ sc3, sc3.length = sched0.length ∧
      (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆ array (t := i32) h.flags flL ⋆
        array (t := i32) swp_p sc3 ⋆ array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m3) →
      Js3 (sqo, ()) m3) :
    wp Γ Q X (vars_swp_step_expr h.work_stk1 h.flags swp_p old_cv ncv sq ovs Js3) m1 := by
  dsimp only [vars_swp_step_expr, veZext, veCmp64, veLdZ32, veIdxZ4, veIdx4, veMul, veAdd,
    veCmp32]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt64 : ovs.toNat < 2 ^ 64 := Nat.lt_trans ovs.isLt (by decide)
        have hov_lt : ovs.toNat < old_cv.toNat := by
          simpa only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64] using hc
        have hm4o := vars_mul48_bd (ovs.setWidth 64) (by rw [bv32_setWidth64_toNat]; omega)
        have hm4o_m := hm4o.2.1
        have hov_wk : (ovs.setWidth 64 * 4#64).toNat / 4 < wk1L.length := by
          rw [hm4o.1, bv32_setWidth64_toNat]; omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_state (fun sq4 : BitVec 32 => (sq4, ())) (fun sq4 m4 =>
                sq4.toNat ≤ si.toNat + 1 ∧ ∃ sc4, sc4.length = sched0.length ∧
                (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆
                  array (t := i32) h.flags flL ⋆ array (t := i32) swp_p sc4 ⋆
                  array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m4) ?_ ?_
            · rintro _ sq4 m4 ⟨hsq4, sc4, hl4, hm4⟩
              rw [Blocks.get_here]; dsimp only
              sym => fsteps_nogrp; ftactic => exact ⟨hsq4, sc4, hl4, hm4⟩
            · intro J4 hJ4
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hm4sq := vars_mul48_bd (sq.setWidth 64)
                      (by rw [bv32_setWidth64_toNat]; omega)
                    have hm4sq_m := hm4sq.2.1
                    have hsq_sc : (sq.setWidth 64 * 4#64).toNat / 4 < schedL.length := by
                      rw [hm4sq.1, bv32_setWidth64_toNat, hlen, hsch_len]; omega
                    have hsq1_bd : sq.toNat + 1 < 2 ^ 32 := by have := hmax_bd32; omega
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i m_sc sc1 _ hlen_sc hm_sc
                        refine ⟨?_, sc1, hlen_sc.trans hlen,
                          by simpa only [Std.ExtHashMap.sep_assoc] using hm_sc⟩
                        change (sq + 1#32).toNat ≤ si.toNat + 1; rw [bv32_add1_bv_toNat hsq1_bd]
                        omega
                · ftactic => exact ⟨by omega, schedL, hlen, hm1⟩
                · ftactic => exact ⟨by omega, schedL, hlen, hm1⟩
                · ftactic => exact ⟨by omega, schedL, hlen, hm1⟩
    · ftactic => exact ⟨by omega, schedL, hlen, hm1⟩

private theorem vars_swp_wp (Γ : Env) (Q : Post [])
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (hp old_cv ncv : BitVec 64) (slen : BitVec 32) (h : FullHdr)
    (wk1L flL guL : List (BitVec 32)) (R_swp : Mem 64 → Prop) (m0 : Mem 64) (J_swp : Cont [])
    (hmax_bd32 : h.max_vars.toNat < 2 ^ 31) (hmax_bd' : h.max_vars.toNat < 2 ^ 60)
    (hold_le : old_cv.toNat ≤ h.max_vars.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hwk1 : h.max_vars.toNat ≤ wk1L.length) (hfl : h.max_vars.toNat ≤ flL.length)
    (hgu : 64 ≤ guL.length) (hslen : guL[23]? = some slen)
    (hm0 : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆
      array (t := i32) h.flags flL ⋆ array (t := i32) h.work_stk1 wk1L ⋆
      swpSchedRegion h ⋆ R_swp) m0)
    (hJ_swp : ∀ (guL' : List (BitVec 32)) (m' : Mem 64),
      guL'.length = guL.length → (guL'[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
      (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL' ⋆
        array (t := i32) h.flags flL ⋆ array (t := i32) h.work_stk1 wk1L ⋆
        swpSchedRegion h ⋆ R_swp) m' → J_swp () m') :
    wp Γ Q X (vars_swp_expr hp h.glue_used h.work_stk1 h.flags old_cv ncv slen J_swp) m0 := by
  dsimp only [vars_swp_expr, veAdd, veMul, veZext, veIdx4, veIdxZ4, veLdZ32, veLdHp, veCmp32,
    veCmp64]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hpos_s : 0 < slen.toNat := hc; clear hc
        let swp_p := h.arena - ((h.max_vars + 1#64) <<< 2 + 7#64 &&& 18446744073709551608#64)
        have hswp_eq : swp_p = h.arena - ((((h.max_vars + 1#64) <<< 2#64) + 7#64) &&& ~~~7#64) :=
          congrArg (h.arena - ·) (by grind)
        obtain ⟨hcap_ge, _, sched0, hsch_len, hm_sch⟩ := vars_swp_region_open hmax_bd'
          (by framecalc : (swpSchedRegion h ⋆ (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.glue_used
            guL ⋆ array (t := i32) h.flags flL ⋆ array (t := i32) h.work_stk1 wk1L ⋆ R_swp)) m0)
        rw [← hswp_eq] at hm_sch; let lim := min slen.toNat (h.max_vars.toNat + 1)
        refine wp_while_state (fun st : VarsSwpSt sched0 lim => (st.sq, st.si, ()))
          (fun st => lim - st.si.toNat)
          (fun st m_w => (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆
            array (t := i32) h.flags flL ⋆ array (t := i32) swp_p st.schedL ⋆
            array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m_w) ?_ ?_
        · intro J1 hJ1
          exact hJ1 ⟨0#32, 0#32, sched0, Nat.le_refl _, Nat.zero_le _, rfl⟩ m0 (by framecalc)
        · rintro J1 st m1 hm1 hstep1
          rw [Blocks.get_here]; dsimp only; refine wp_join_state (ts := []) (fun _ : Unit => ())
            (fun _ m_e => (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆
              array (t := i32) h.flags flL ⋆ array (t := i32) swp_p st.schedL ⋆
              array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m_e) ?_ ?_
          · rintro _ _ m_e hm_e
            rw [Blocks.get_here]
            have hgu23_d : (BitVec.setWidth 64 (23#32 : BitVec 32) * 4#64).toNat / 4 = 23 := by
              grind
            have hgu23_b : (BitVec.setWidth 64 (23#32 : BitVec 32) * 4#64).toNat / 4 < guL.length :=
              by omega
            have hgu23_m : (BitVec.setWidth 64 (23#32 : BitVec 32) * 4#64).toNat % 4 = 0 := by
              decide
            c0_hstraight
            sym =>
              fstep
              ftactic =>
                rename_i m_gu gu' hgu' hlen_gu hm_gu; rw [LeanQbe.T.wp_jump]
                have hgu23_v : (gu'[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 := by
                  have h92 : 92 / 4 = 23 := rfl
                  rw [hgu', h92, List.getElem?_set_self (by omega), Option.getD_some]
                  have := st.hsq_le; have := st.hsi_le; dsimp only [lim] at this; omega
                have hm_gu' : (array (t := i32)
                    (h.arena - ((((h.max_vars + 1#64) <<< 2#64) + 7#64) &&& ~~~7#64)) st.schedL ⋆
                    (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
                    array (t := i32) h.flags flL ⋆ array (t := i32) h.work_stk1 wk1L ⋆ R_swp))
                    m_gu := by rw [← hswp_eq]; framecalc
                have hm_swp := vars_swp_region_close hmax_bd' (st.hlen.trans hsch_len) hm_gu'
                exact hJ_swp gu' m_gu hlen_gu hgu23_v (by framecalc)
          · intro J2 hJ2
            c0_hstraight
            sym =>
              fstep
              · ftactic =>
                  have hsi_sl : st.si.toNat < slen.toNat := hc; clear hc
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hsi_mv : st.si.toNat ≤ h.max_vars.toNat := by
                          have hlt : st.si.toNat < 2 ^ 64 := Nat.lt_trans st.si.isLt (by decide)
                          simpa [Nat.mod_eq_of_lt hlt] using hc
                        clear hc; have hsi_lt : st.si.toNat < lim := by dsimp only [lim]; omega
                        have hm4s := vars_mul48_bd (st.si.setWidth 64)
                          (by rw [bv32_setWidth64_toNat]; omega)
                        have _ := hm4s.2.1; have hsi_sc :
                            (st.si.setWidth 64 * 4#64).toNat / 4 < st.schedL.length := by
                          rw [hm4s.1, bv32_setWidth64_toNat, st.hlen]; omega
                        have hsi1_bd : st.si.toNat + 1 < 2 ^ 32 := by omega
                        have hsi1_nat := bv32_add1_bv_toNat hsi1_bd
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_state (fun sqo : BitVec 32 => (sqo, ())) (fun sqo m3 =>
                                sqo.toNat ≤ st.si.toNat + 1 ∧ ∃ sc3, sc3.length = sched0.length ∧
                                (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆
                                array (t := i32) h.flags flL ⋆ array (t := i32) swp_p sc3 ⋆
                                array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m3) ?_ ?_
                            · rintro _ sqo m3 ⟨hsq3, sc3, hlen3, hm3⟩
                              rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact hstep1 ⟨sqo, st.si + 1#32, sc3,
                                    by rw [hsi1_nat]; exact hsq3, by rw [hsi1_nat]; omega,
                                    hlen3⟩ m3 (by rw [hsi1_nat]; omega) hm3
                            · intro J3 hJ3
                              exact vars_swp_step_wp Γ Q X hp old_cv ncv swp_p st.sq st.si _ lim h
                                sched0 st.schedL wk1L flL guL R_swp m1 J3 hmax_bd32 hmax_bd'
                                st.hsq_le hsi_lt (Nat.min_le_right _ _) st.hlen hsch_len hwk1 hfl
                                hold_le hncv_le hm1 hJ3
                    · ftactic => exact hJ2 PUnit.unit m1 hm1
              · ftactic => exact hJ2 PUnit.unit m1 hm1
    · ftactic =>
        have hslen0 : slen = 0#32 := by
          apply BitVec.eq_of_toNat_eq; exact Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hc)
        refine hJ_swp guL m0 rfl ?_ hm0
        rw [hslen, Option.getD_some, hslen0]; exact Nat.zero_le _

private def vars_post_cl_expr (hp qsi_new old_cv ncv tgt bst n_unass wk1 fl : Val i64) :
    Expr Val Cont [] :=
  veStHp hp 624 (Arg.var qsi_new) (veStHp hp 512 (Arg.imm 0) (veStHp hp 176 (Arg.imm 0xFFFFFFFF)
  (veStHp hp 528 (Arg.imm 0) (veStHp hp 648 (Arg.var tgt) (veStHp hp 656 (Arg.var bst)
  (veLdHp hp 432 fun gu => veZext (Arg.imm 23) fun z => veIdx4 gu (Arg.var z) fun a =>
  Expr.load i32 (Arg.var a) fun slen => Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    veStHp hp 776 (Arg.var ncv) (veStHp hp 792 (Arg.var n_unass)
    (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.ret ()) Blocks.nil)
    fun Jr => Expr.load i64 (Arg.var hp) fun ld =>
    veCmp64 .ult (Arg.var ncv) (Arg.var ld) fun c => Expr.jnz (Arg.var c)
      (Expr.store (t := i64) (Arg.var ncv) (Arg.var hp) (veLdHp hp 768 fun ld =>
        Expr.let_ ⟨OpCode.sub i64, (Arg.var ld, Arg.var ncv, ())⟩ fun p =>
        veStHp hp 784 (Arg.var p.fst) (Expr.jump Jr.fst ()))) (Expr.jump Jr.fst ())))) Blocks.nil)
  fun Js => vars_swp_expr hp gu wk1 fl old_cv ncv slen Js.fst))))))

private theorem vars_post_cl_tail_wp (Γ : Env) (Q : Post [])
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (hp ncv tgt bst n_unass qsi' : BitVec 64) (h h_cl : FullHdr)
    (wk1L flL guL guL' : List (BitVec 32)) (R_post : Mem 64 → Prop) (m_j : Mem 64)
    (hgu_eq : h_cl.glue_used = h.glue_used) (hfl_eq : h_cl.flags = h.flags)
    (hwk_eq : h_cl.work_stk1 = h.work_stk1) (_hmv_eq : h_cl.max_vars = h.max_vars)
    (hswp_eq : swpSchedRegion h_cl = swpSchedRegion h)
    (hh_cl : h_cl = { h with
      trail_end := if h.cur_level = 0#64 then 0#64 else h.trail_end
      propagated := if h.cur_level = 0#64 then 0#64 else h.propagated })
    (hlen_gu : guL'.length = guL.length)
    (hgu23 : (guL'[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1)
    (hm_j : (Eq (((((((h_cl.set_q_search_idx qsi').set_unflushed 0#64).set_confl_ref
      0xFFFFFFFF#64).set_confl_type 0#64).set_target_assigned tgt).set_best_assigned
      bst).toBytes.At hp) ⋆ array (t := i32) h_cl.glue_used guL' ⋆
      array (t := i32) h_cl.flags flL ⋆ array (t := i32) h_cl.work_stk1 wk1L ⋆
      swpSchedRegion h_cl ⋆ R_post) m_j)
    (hQ_post : ∀ (guL' : List (BitVec 32)) (m' : Mem 64),
      guL'.length = guL.length → (guL'[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
      (Eq ((compactVarsUpdHdr h ncv tgt bst n_unass qsi').toBytes.At hp) ⋆
        array (t := i32) h.glue_used guL' ⋆ array (t := i32) h.flags flL ⋆
        array (t := i32) h.work_stk1 wk1L ⋆ swpSchedRegion h ⋆ R_post) m' → Q () m') :
    wp Γ Q X
      (veStHp hp 776 (Arg.var ncv) (veStHp hp 792 (Arg.var n_unass)
      (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.ret ()) Blocks.nil)
      fun Jr => Expr.load i64 (Arg.var hp) fun ld =>
      veCmp64 .ult (Arg.var ncv) (Arg.var ld) fun c => Expr.jnz (Arg.var c)
        (Expr.store (t := i64) (Arg.var ncv) (Arg.var hp) (veLdHp hp 768 fun ld =>
          Expr.let_ ⟨OpCode.sub i64, (Arg.var ld, Arg.var ncv, ())⟩ fun p =>
          veStHp hp 784 (Arg.var p.fst) (Expr.jump Jr.fst ()))) (Expr.jump Jr.fst ())))) m_j := by
  dsimp only [veAdd, veStHp, veLdHp, veCmp64]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_u hm_u; refine wp_join_state (ts := []) (fun _ : Unit => ())
        (fun _ m_r => (Eq ((compactVarsUpdHdr h ncv tgt bst n_unass qsi').toBytes.At hp) ⋆
          array (t := i32) h_cl.glue_used guL' ⋆ array (t := i32) h_cl.flags flL ⋆
          array (t := i32) h_cl.work_stk1 wk1L ⋆ swpSchedRegion h_cl ⋆ R_post) m_r) ?_ ?_
      · rintro _ _ m_r hm_r
        rw [Blocks.get_here]
        sym => fsteps; ftactic =>
          exact hQ_post guL' m_r hlen_gu hgu23
            (by rw [hgu_eq, hfl_eq, hwk_eq, hswp_eq] at hm_r; exact hm_r)
      · intro Jr hJr
        let R_t : Mem 64 → Prop :=
          array (t := i32) h_cl.glue_used guL' ⋆ array (t := i32) h_cl.flags flL ⋆
          array (t := i32) h_cl.work_stk1 wk1L ⋆ swpSchedRegion h_cl ⋆ R_post
        have hm_u' : (Eq (({ h with
            trail_end := if h.cur_level = 0#64 then 0#64 else h.trail_end
            propagated := if h.cur_level = 0#64 then 0#64 else h.propagated
            unflushed := 0#64, confl_ref := 0xFFFFFFFF#64, confl_type := 0#64
            q_search_idx := qsi', target_assigned := tgt, best_assigned := bst
            cur_vars := ncv, unassigned := n_unass } : FullHdr).toBytes.At hp) ⋆ R_t) m_u := by
          have hhdr_eq :
              ((((((((h_cl.set_q_search_idx qsi').set_unflushed 0#64).set_confl_ref
                4294967295#64).set_confl_type 0#64).set_target_assigned
                tgt).set_best_assigned bst).set_cur_vars ncv).set_unassigned n_unass) =
              { h with
                trail_end := if h.cur_level = 0#64 then 0#64 else h.trail_end
                propagated := if h.cur_level = 0#64 then 0#64 else h.propagated
                unflushed := 0#64, confl_ref := 0xFFFFFFFF#64, confl_type := 0#64
                q_search_idx := qsi', target_assigned := tgt, best_assigned := bst
                cur_vars := ncv, unassigned := n_unass } := by rw [hh_cl]; rfl
          rw [hhdr_eq] at hm_u; dsimp only [R_t]; framecalc
        exact vars_tail_if_wp Γ Q X hp ncv tgt bst n_unass qsi' h _ R_t m_u Jr rfl
          hm_u' fun m_r hm_r => hJr PUnit.unit m_r (by dsimp only [R_t] at hm_r; framecalc)

private theorem vars_post_cl_wp (Γ : Env) (Q : Post [])
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (hp qsi' old_cv ncv tgt bst n_unass : BitVec 64) (h h_cl : FullHdr)
    (wk1L flL guL : List (BitVec 32)) (R_post : Mem 64 → Prop) (m0 : Mem 64)
    (hmax_bd32 : h.max_vars.toNat < 2 ^ 31) (hmax_bd' : h.max_vars.toNat < 2 ^ 60)
    (hold_le : old_cv.toNat ≤ h.max_vars.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hwk1 : h.max_vars.toNat ≤ wk1L.length) (hfl : h.max_vars.toNat ≤ flL.length)
    (hgu : 64 ≤ guL.length) (hh_cl : h_cl = { h with
      trail_end := if h.cur_level = 0#64 then 0#64 else h.trail_end
      propagated := if h.cur_level = 0#64 then 0#64 else h.propagated })
    (hm0 : (Eq (h_cl.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆
      array (t := i32) h.flags flL ⋆ array (t := i32) h.work_stk1 wk1L ⋆
      swpSchedRegion h ⋆ R_post) m0)
    (hQ_post : ∀ (guL' : List (BitVec 32)) (m' : Mem 64),
      guL'.length = guL.length → (guL'[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
      (Eq ((compactVarsUpdHdr h ncv tgt bst n_unass qsi').toBytes.At hp) ⋆
        array (t := i32) h.glue_used guL' ⋆ array (t := i32) h.flags flL ⋆
        array (t := i32) h.work_stk1 wk1L ⋆ swpSchedRegion h ⋆ R_post) m' → Q () m') :
    wp Γ Q X (vars_post_cl_expr hp qsi' old_cv ncv tgt bst n_unass h.work_stk1 h.flags) m0 := by
  have hgu_eq : h_cl.glue_used = h.glue_used := by rw [hh_cl]
  have hfl_eq : h_cl.flags = h.flags := by rw [hh_cl]
  have hwk_eq : h_cl.work_stk1 = h.work_stk1 := by rw [hh_cl]
  have hmv_eq : h_cl.max_vars = h.max_vars := by rw [hh_cl]
  have hswp_eq : swpSchedRegion h_cl = swpSchedRegion h :=
    swpSchedRegion_congr (by rw [hh_cl]) hmv_eq
  dsimp only [vars_post_cl_expr, veAdd, veMul, veZext, veIdx4, veStHp, veLdHp, veCmp64]
  have hgu23_eq : (BitVec.setWidth 64 (23#32 : BitVec 32) * 4#64).toNat / 4 = 23 := by grind
  have hgu_bd : (BitVec.setWidth 64 (23#32 : BitVec 32) * 4#64).toNat / 4 < guL.length := by omega
  have hgu_mod : (BitVec.setWidth 64 (23#32 : BitVec 32) * 4#64).toNat % 4 = 0 := by decide
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (ts := []) (fun _ : List (BitVec 32) => ())
        (fun guL' m_j => guL'.length = guL.length ∧
          (guL'[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 ∧
          (Eq (((((((h_cl.set_q_search_idx qsi').set_unflushed 0#64).set_confl_ref
            0xFFFFFFFF#64).set_confl_type 0#64).set_target_assigned tgt).set_best_assigned
            bst).toBytes.At hp) ⋆ array (t := i32) h_cl.glue_used guL' ⋆
            array (t := i32) h_cl.flags flL ⋆ array (t := i32) h_cl.work_stk1 wk1L ⋆
            swpSchedRegion h_cl ⋆ R_post) m_j) ?_ ?_
      · rintro _ guL' m_j ⟨hlen_gu, hgu23, hm_j⟩
        rw [Blocks.get_here]
        exact vars_post_cl_tail_wp Γ Q X hp ncv tgt bst n_unass qsi' h h_cl wk1L flL guL guL'
          R_post m_j hgu_eq hfl_eq hwk_eq hmv_eq hswp_eq hh_cl hlen_gu hgu23 hm_j hQ_post
      · intro Js hJs
        rename_i m_ld hm_ld
        obtain ⟨h_cl2, hcl2_eq⟩ : ∃ h_cl2 : FullHdr,
            ((((((h_cl.set_q_search_idx qsi').set_unflushed 0#64).set_confl_ref
              4294967295#64).set_confl_type 0#64).set_target_assigned tgt).set_best_assigned
              bst) = h_cl2 := ⟨{ h_cl with
            q_search_idx := qsi', unflushed := 0#64, confl_ref := 4294967295#64
            confl_type := 0#64, target_assigned := tgt, best_assigned := bst }, rfl⟩
        have h_cl2_g : h_cl2.glue_used = h_cl.glue_used := by rw [← hcl2_eq]; rfl
        have h_cl2_f : h_cl2.flags = h_cl.flags := by rw [← hcl2_eq]; rfl
        have h_cl2_w : h_cl2.work_stk1 = h_cl.work_stk1 := by rw [← hcl2_eq]; rfl
        have h_cl2_s : swpSchedRegion h_cl2 = swpSchedRegion h_cl := by rw [← hcl2_eq]; rfl
        have h_cl2_mv : h_cl2.max_vars = h_cl.max_vars := by rw [← hcl2_eq]; rfl
        rw [hcl2_eq] at hm_ld
        rw [← h_cl2_g, ← (h_cl2_w.trans hwk_eq), ← (h_cl2_f.trans hfl_eq)]
        have hm_ld' : (Eq (h_cl2.toBytes.At hp) ⋆ array (t := i32) h_cl2.glue_used guL ⋆
            array (t := i32) h_cl2.flags flL ⋆ array (t := i32) h_cl2.work_stk1 wk1L ⋆
            swpSchedRegion h_cl2 ⋆ R_post) m_ld := by
          rw [h_cl2_g, h_cl2_f, h_cl2_w, h_cl2_s, hgu_eq, hfl_eq, hwk_eq, hswp_eq]
          simpa only [Std.ExtHashMap.sep_assoc] using hm_ld
        exact vars_swp_wp Γ Q X hp old_cv ncv _ h_cl2 wk1L flL guL R_post m_ld Js
          (by rwa [h_cl2_mv, hmv_eq]) (by rwa [h_cl2_mv, hmv_eq])
          (by rwa [h_cl2_mv, hmv_eq]) hncv_le
          (by rwa [h_cl2_mv, hmv_eq]) (by rwa [h_cl2_mv, hmv_eq]) hgu
          (List.getElem?_eq_getElem (by omega)) hm_ld'
          fun guL' m' h1 h2 hm' => by
            rw [h_cl2_g, h_cl2_f, h_cl2_w, h_cl2_s, ← hcl2_eq] at hm'
            exact hJs guL' m' ⟨h1, by rwa [← hmv_eq, ← h_cl2_mv],
              by simpa only [Std.ExtHashMap.sep_assoc] using hm'⟩

private theorem vars_qsi_wp (Γ : Env) (Q : Post [])
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (hp old_cv : BitVec 64) (h : FullHdr) (qnL wk1L : List (BitVec 32))
    (R_q : Mem 64 → Prop) (m : Mem 64) (Jq : Cont [i64])
    (hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hqn : h.max_vars.toNat ≤ qnL.length) (hwk1 : h.max_vars.toNat ≤ wk1L.length)
    (hm : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.q_next qnL ⋆
      array (t := i32) h.work_stk1 wk1L ⋆ R_q) m)
    (hJq : ∀ (qsi_new : BitVec 64) (m0 : Mem 64), m0 = m → Jq (qsi_new, ()) m0) :
    wp Γ Q X
      (veLdHp hp 624 fun ld => veCmp64 .ult (Arg.var ld) (Arg.var old_cv) fun c =>
      Expr.jnz (Arg.var c) (veLdHp hp 624 fun srch0 => veLdHp hp 608 fun qcur0 =>
        Expr.group (sig := [[i64, i64, i64, i64]]) (fun Js_1 => Blocks.cons (fun p =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_f =>
              Expr.jump Jq (Arg.var p_f.fst, ())) Blocks.nil)
            fun Js_3 => veCmp64 .eq (Arg.var p.fst) (Arg.imm 0xFFFFFFFF) fun ce =>
            Expr.jnz (Arg.var ce)
              (veLdHp hp 624 fun qold => veIdx4 h.work_stk1 (Arg.var qold) fun pa =>
                Expr.load i32 (Arg.var pa) fun qv => veZext (Arg.var qv) fun qz =>
                Expr.jump Js_3.fst (Arg.var qz, ()))
              (Expr.jump Js_3.fst (Arg.var p.fst, ()))) Blocks.nil)
          fun Js_2 =>
            veCmp64 .ult (Arg.var p.snd.snd.fst) (Arg.var old_cv) fun c1 =>
            Expr.jnz (Arg.var c1)
              (veCmp64 .ult (Arg.var p.snd.snd.snd.fst) (Arg.var old_cv) fun c2 =>
              Expr.jnz (Arg.var c2)
                (veIdx4 h.work_stk1 (Arg.var p.snd.snd.fst) fun pa =>
                Expr.load i32 (Arg.var pa) fun mv_q =>
                Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p_5 =>
                  veIdx4 h.q_next (Arg.var p.snd.snd.fst) fun pna =>
                  Expr.load i32 (Arg.var pna) fun qnv =>
                  veZext (Arg.var qnv) fun qnz =>
                  veAdd (Arg.var p.snd.snd.snd.fst) (Arg.imm 1) fun qst1 =>
                  Expr.jump Js_1.fst (Arg.var p_5.fst, Arg.var p_5.snd.fst, Arg.var qnz,
                    Arg.var qst1, ())) Blocks.nil)
                fun Js =>
                  veCmp32 .ne (Arg.var mv_q) (Arg.imm 0xFFFFFFFF) fun cm =>
                  Expr.jnz (Arg.var cm)
                    (veCmp64 .eq (Arg.var p.snd.snd.fst) (Arg.var p.snd.fst) fun cs =>
                    Expr.jnz (Arg.var cs)
                      (veZext (Arg.var mv_q) fun mz =>
                        Expr.jump Js.fst (Arg.var mz, Arg.var mz, ()))
                      (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ())))
                    (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ())))
                (Expr.jump Js_2.fst ()))
              (Expr.jump Js_2.fst ())) Blocks.nil)
        fun Js_1 => Expr.jump Js_1.fst (Arg.imm 0xFFFFFFFF, Arg.var srch0, Arg.var qcur0,
          Arg.imm 0, ()))
        (Expr.jump Jq (Arg.imm 0xFFFFFFFF, ()))) m := by
  dsimp only [veLdHp, veCmp64, veCmp32, veIdx4, veAdd, veMul, veZext]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hqsi_lt : h.q_search_idx.toNat < old_cv.toNat := hc
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_while_state
              (fun st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 =>
                (st.1, st.2.1, st.2.2.1, st.2.2.2, ()))
              (fun st => old_cv.toNat - st.2.2.2.toNat)
              (fun st m0 => m0 = m ∧ st.2.2.2.toNat ≤ old_cv.toNat) ?_ ?_
            · intro Js_1 hJs_1
              exact hJs_1 (0xFFFFFFFF#64, h.q_search_idx, h.q_first, 0#64) m
                ⟨rfl, Nat.zero_le _⟩
            · rintro Js_1 ⟨qsi, srch, qcur, qst⟩ m0 ⟨hm0, hqst_le⟩ hstep
              rw [Blocks.get_here]
              refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m1 => m1 = m) ?_ ?_
              · rintro _ _ m1 hm1
                rw [Blocks.get_here]; dsimp only
                refine wp_join_state (fun qf : BitVec 64 => (qf, ()))
                  (fun _ m2 => m2 = m) ?_ ?_
                · rintro _ qf m2 hm2
                  rw [Blocks.get_here]; sym => fstep; exact hJq qf m2 hm2
                · intro Js_3 hJs_3
                  have hm1' : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.q_next qnL ⋆
                      array (t := i32) h.work_stk1 wk1L ⋆ R_q) m1 := hm1 ▸ hm
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have h4q := vars_mul48_bd h.q_search_idx (by omega); have _ := h4q.2.1
                        have hwk_q : (h.q_search_idx * 4#64).toNat / 4 < wk1L.length := by
                          rw [h4q.1]; omega
                        sym =>
                          fsteps_nogrp
                          ftactic => exact hm1
                    · ftactic => exact hm1
              · intro Js_2 hJs_2
                have hm0' : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.q_next qnL ⋆
                    array (t := i32) h.work_stk1 wk1L ⋆ R_q) m0 := hm0 ▸ hm
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hqc_lt : qcur.toNat < old_cv.toNat := by assumption
                      have hqs_lt : qst.toNat < old_cv.toNat := by assumption
                      have h4c := vars_mul48_bd qcur (by omega); have _ := h4c.2.1
                      have hwk_c : (qcur * 4#64).toNat / 4 < wk1L.length := by
                        rw [h4c.1]; omega
                      have hqn_c : (qcur * 4#64).toNat / 4 < qnL.length := by
                        rw [h4c.1]; omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_state
                            (fun x : BitVec 64 × BitVec 64 => (x.1, x.2, ()))
                            (fun _ m1 => m1 = m) ?_ ?_
                          · rintro _ ⟨qsi', srch'⟩ m1 hm1
                            rw [Blocks.get_here]; dsimp only
                            have hqst1 : (qst + 1#64).toNat = qst.toNat + 1 :=
                              bv64_add1_toNat (by omega)
                            have hm1' : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.q_next qnL ⋆
                                array (t := i32) h.work_stk1 wk1L ⋆ R_q) m1 := hm1 ▸ hm
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact hstep (qsi', srch',
                                  BitVec.setWidth 64 qnL[(qcur * 4#64).toNat / 4],
                                  qst + 1#64) m1 (by dsimp only; rw [hqst1]; omega)
                                  ⟨hm1, by dsimp only; rw [hqst1]; omega⟩
                          · intro Js hJs
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact hJs (_, _) m0 hm0
                              · ftactic => exact hJs (_, _) m0 hm0
                              · ftactic => exact hJs (_, _) m0 hm0
                  · ftactic => exact hJs_2 PUnit.unit m0 hm0
                  · ftactic => exact hJs_2 PUnit.unit m0 hm0
    · ftactic => rfl

public theorem kissat_compact_variables_wp (Γ : Env) : ∀ a m Q X, compactVarsSpec a m Q X →
      Func.wp Γ kissat_compact_variables_body a m Q X := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmax_bd, hcur_eq, hold_le, hncv_le, htrl_le, hlvl_le, hlens, hstk_lt, hpos_pre,
      hm, hQ⟩
  have hmax_bd' : h.max_vars.toNat < 2 ^ 60 := by
    have := hmax_bd; unfold Ref.dimacsBound at this; omega
  have hL := vars_arrLens_of_ok hlens; rw [compactVars_arrSet_eq] at hm
  simp only [Std.ExtHashMap.sep_assoc] at hm; unfold Func.wp kissat_compact_variables_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (fun qsi' : BitVec 64 => (qsi', ()))
        (fun _ m0 => m0 = m) ?body ?qsi
      case body =>
        rintro _ qsi' m0 hm0
        rw [hm0, Blocks.get_here]; dsimp only
        rw [wp_let_trunc_eq]; refine ⟨by decide, ?_⟩
        refine wp_join_state (fun stMF : VarsMfSt vs ncv.toNat old_cv.toNat =>
            (stMF.mf_nv, stMF.mf_val, stMF.nv_exit, ()))
          (fun _ m1 => (Eq (h.toBytes.At hp) ⋆ array (t := i8) h.values vs.values ⋆
            array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.level vs.level ⋆
            array (t := i32) h.reason vs.reason ⋆ array (t := i32) h.trail vs.trail ⋆
            array (t := i32) h.trail_pos vs.trail_pos ⋆
            array (t := i32) h.frame_trail vs.frame_trail ⋆
            array (t := i32) h.frame_dec vs.frame_dec ⋆ array (t := i8) h.phases vs.phases ⋆
            array (t := i8) h.phases_target vs.phases_target ⋆
            array (t := i8) h.phases_best vs.phases_best ⋆
            array (t := i8) h.walk_best vs.walk_best ⋆ array64 h.score vs.score ⋆
            array (t := i32) h.q_stamp vs.q_stamp ⋆ array (t := i32) h.q_prev vs.q_prev ⋆
            array (t := i32) h.q_next vs.q_next ⋆ array (t := i32) h.pos vs.pos ⋆
            array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆
            array (t := i32) h.glue_used vs.glue_used ⋆ swpSchedRegion h ⋆ R) m1)
          ?mf_body ?mf_loop
        {
        rintro _ stMF m0 hm0
        rw [Blocks.get_here]; dsimp only; let R_l2 : Mem 64 → Prop :=
          array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.trail_pos vs.trail_pos ⋆
          array (t := i32) h.frame_trail vs.frame_trail ⋆
          array (t := i32) h.frame_dec vs.frame_dec ⋆
          array (t := i32) h.glue_used vs.glue_used ⋆ swpSchedRegion h ⋆ R
        have hm0' : (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
            array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.level vs.level ⋆
            array (t := i32) h.reason vs.reason ⋆ array (t := i8) h.phases vs.phases ⋆
            array (t := i8) h.phases_target vs.phases_target ⋆
            array (t := i8) h.phases_best vs.phases_best ⋆
            array (t := i8) h.walk_best vs.walk_best ⋆ array64 h.score vs.score ⋆
            array (t := i32) h.q_stamp vs.q_stamp ⋆ array (t := i32) h.q_prev vs.q_prev ⋆
            array (t := i32) h.q_next vs.q_next ⋆ array (t := i32) h.pos vs.pos ⋆
            array (t := i32) h.work_stk1 vs.work_stk1 ⋆
            array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R_l2) m0 := by dsimp only [R_l2]; framecalc
        refine wp_while_state (fun st2 : VarsLoop2St vs ncv.toNat old_cv.toNat =>
            (st2.nv, st2.tgt_asg, st2.bst_asg, st2.n_unass, ()))
          (fun st2 => ncv.toNat - st2.nv.toNat)
          (fun st2 m2 => (Eq (h.At hp) ⋆ array (t := i8) h.values st2.mid.valsL ⋆
            array (t := i32) h.flags st2.mid.flagsL ⋆ array (t := i32) h.level st2.mid.levelL ⋆
            array (t := i32) h.reason st2.mid.reasonL ⋆ array (t := i8) h.phases st2.mid.phL ⋆
            array (t := i8) h.phases_target st2.mid.ptL ⋆
            array (t := i8) h.phases_best st2.mid.pbL ⋆
            array (t := i8) h.walk_best st2.mid.wbL ⋆ array64 h.score st2.mid.scL ⋆
            array (t := i32) h.q_stamp st2.mid.qsL ⋆ array (t := i32) h.q_prev st2.mid.qpL ⋆
            array (t := i32) h.q_next st2.mid.qnL ⋆ array (t := i32) h.pos st2.mid.posL ⋆
            array (t := i32) h.work_stk1 vs.work_stk1 ⋆
            array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R_l2) m2) ?_ ?_
        · intro J2 hJ2
          exact hJ2 ⟨0#64, 0#64, 0#64, 0#64, ⟨vs.values, vs.flags, vs.level, vs.reason, vs.phases,
            vs.phases_target, vs.phases_best, vs.walk_best, vs.score, vs.q_stamp, vs.q_prev,
            vs.q_next, vs.pos, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _),
            fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl,
            fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
            fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ m0 hm0'
        · rintro J2 st2 m2 hm2 hstep2
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hnv_lt : st2.nv.toNat < ncv.toNat := hc
                have hnv_max : st2.nv.toNat < h.max_vars.toNat := by omega
                obtain ⟨hnv_wk, hnv4_div, hnv4_mod, hnv8_div, hnv8_mod, hnv_idx, hov_eq,
                  hov_lt_old, hov4_div, hov4_mod, hov8_div, hov8_mod, hnv_fl, hov_fl,
                  hnv_v0, hnv_v1, hov_v0, hov_v1, hnv_lv, hov_lv, hnv_rs, hov_rs,
                  hnv_ph, hov_ph, hnv_pt, hov_pt, hnv_pb, hov_pb, hnv_wb, hov_wb,
                  hnv_sc, hov_sc, hnv_qs, hov_qs, hnv_qp, hnv_qn, hnv_ps⟩ :=
                  vars_loop2_bds st2.mid hmax_bd' hold_le hncv_le hL hstk_lt hnv_lt
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i m_fl fl1 hfl1 hlen_fl1 hm_fl; refine wp_join_state
                      (fun stB : VarsLoop2BodySt vs st2.nv.toNat old_cv.toNat =>
                        (stB.tgt_asg, stB.bst_asg, stB.n_unass, ()))
                      (fun stB mB => (Eq (h.At hp) ⋆ array (t := i8) h.values stB.mid.valsL ⋆
                        array (t := i32) h.flags stB.mid.flagsL ⋆
                        array (t := i32) h.level stB.mid.levelL ⋆
                        array (t := i32) h.reason stB.mid.reasonL ⋆
                        array (t := i8) h.phases stB.mid.phL ⋆
                        array (t := i8) h.phases_target stB.mid.ptL ⋆
                        array (t := i8) h.phases_best stB.mid.pbL ⋆
                        array (t := i8) h.walk_best stB.mid.wbL ⋆ array64 h.score stB.mid.scL ⋆
                        array (t := i32) h.q_stamp stB.mid.qsL ⋆
                        array (t := i32) h.q_prev stB.mid.qpL ⋆
                        array (t := i32) h.q_next stB.mid.qnL ⋆
                        array (t := i32) h.pos stB.mid.posL ⋆
                        array (t := i32) h.work_stk1 vs.work_stk1 ⋆
                        array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R_l2) mB) ?_ ?_
                    · rintro _ stB mB hmB
                      rw [Blocks.get_here]; dsimp only
                      have hnv1 : (st2.nv + 1#64).toNat = st2.nv.toNat + 1 :=
                        bv64_add1_toNat (by omega)
                      sym =>
                        fstep
                        ftactic =>
                          refine hstep2 ⟨stB.tgt_asg, stB.bst_asg, stB.n_unass, st2.nv + 1#64,
                            stB.mid, by rw [hnv1]; omega, by rw [hnv1]; exact stB.hvl,
                            by rw [hnv1]; exact stB.hrsn, by rw [hnv1]; exact stB.htail_vals,
                            by rw [hnv1]; exact stB.htail_lvl, by rw [hnv1]; exact stB.htail_rsn,
                            by rw [hnv1]; exact stB.htail_fl, by rw [hnv1]; exact stB.htail_ph,
                            by rw [hnv1]; exact stB.htail_pt, by rw [hnv1]; exact stB.htail_pb,
                            by rw [hnv1]; exact stB.htail_wb, by rw [hnv1]; exact stB.htail_sc,
                            by rw [hnv1]; exact stB.htail_qs⟩
                            mB (by dsimp only; rw [hnv1]; omega) hmB
                    · intro J_b hJ_b
                      sym =>
                        fstep
                        fstep
                        · ftactic =>
                            have hnv_eq_mf : st2.nv = stMF.mf_nv := hc
                            rcases stMF.hmf with hff | ⟨_hlt_mf, ov0, hov0_wk, _hov0_old, hov0_lv,
                                hov0_v, hov0_ne⟩
                            · have h18 : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 :=
                                by decide
                              rw [hnv_eq_mf, hff] at hnv_lt; omega
                            sym =>
                              fsteps
                              ftactic =>
                                rename_i m_v0 v0L hv0L hlen_v0 _ m_v1 v1L hv1L hlen_v1 _
                                  m_lv lvL hlvL hlen_lv _ m_rs rsL hrsL hlen_rs _
                                  m_ph phL hphL hlen_ph _ m_pt ptL hptL hlen_pt _
                                  m_pb pbL hpbL hlen_pb _ m_wb wbL hwbL hlen_wb _
                                  m_sc scL hscL hlen_sc _ m_qs qsL hqsL hlen_qs _
                                  m_qp qpL hqpL hlen_qp _ m_qn qnL hqnL hlen_qn _
                                  m_ps psL hpsL hlen_ps hm_ps
                                have hov_is_ov0 :
                                    vs.work_stk2[(st2.nv * 4#64).toNat / 4]'hnv_idx = ov0 := by
                                  have htmp := hov0_wk
                                  rw [← hnv_eq_mf, List.getElem?_eq_getElem hnv_wk,
                                    Option.some.injEq] at htmp
                                  exact hov_eq.trans htmp
                                have hfl1_eq : fl1 = st2.mid.flagsL.set st2.nv.toNat
                                    (st2.mid.flagsL[ov0.toNat]?.getD 0#32) := by
                                  have hhov : (vs.work_stk2[(st2.nv * 4#64).toNat /
                                    4]'hnv_idx).toNat <
                                      st2.mid.flagsL.length := by
                                    rw [← bv32_setWidth64_toNat, ← hov4_div]; exact hov_fl
                                  have hval : st2.mid.flagsL[(vs.work_stk2[(st2.nv * 4#64).toNat /
                                      4]'hnv_idx).toNat]'hhov =
                                      st2.mid.flagsL[ov0.toNat]?.getD 0#32 := by
                                    have h2 : (vs.work_stk2[(st2.nv * 4#64).toNat /
                                        4]'hnv_idx).toNat = ov0.toNat :=
                                      congrArg BitVec.toNat hov_is_ov0
                                    have h3 : some (st2.mid.flagsL[(vs.work_stk2[(st2.nv *
                                        4#64).toNat / 4]'hnv_idx).toNat]'hhov) =
                                        st2.mid.flagsL[ov0.toNat]? := by
                                      rw [← List.getElem?_eq_getElem hhov]
                                      exact congrArg (fun k => st2.mid.flagsL[k]?) h2
                                    rw [← h3, Option.getD_some]
                                  rw [hfl1, hval]; exact congrArg
                                    (fun i => st2.mid.flagsL.set i
                                      (st2.mid.flagsL[ov0.toNat]?.getD 0#32))
                                    hnv4_div
                                refine hJ_b (vars_loop2_mf_body st2
                                  (by rw [hnv_eq_mf]; exact hov0_wk) hov0_lv hov0_v hov0_ne
                                  (by rw [hv0L, Nat.div_one, vars_shl1_nat (by omega)])
                                  (by rw [hv1L, Nat.div_one, vars_shl1_or1_nat (by omega),
                                        vars_neg_sext_trunc])
                                  hfl1_eq (by rw [hlvL, hnv4_div]) (by rw [hrsL, hnv4_div])
                                  (by rw [hphL, Nat.div_one]) (by rw [hptL, Nat.div_one])
                                  (by rw [hpbL, Nat.div_one]) (by rw [hwbL, Nat.div_one])
                                  (by rw [hscL, hnv8_div]) (by rw [hqsL, hnv4_div])
                                  hlen_v0 hlen_v1 hlen_fl1 hlen_lv hlen_rs hlen_ph hlen_pt
                                  hlen_pb hlen_wb hlen_sc hlen_qs hlen_qp hlen_qn hlen_ps
                                  (by rw [st2.mid.hvals, hL.values]; omega)
                                  (by rw [hlen_v0, st2.mid.hvals, hL.values]; omega)
                                  (by rw [st2.mid.hlevel]; have := hL.level; omega)
                                  (by rw [st2.mid.hreason]; have := hL.reason; omega)) m_ps
                                  (by simpa only [vars_loop2_mf_body, Std.ExtHashMap.sep_assoc]
                                    using hm_ps)
                        · ftactic =>
                            have hnv_ne_mf : st2.nv ≠ stMF.mf_nv := hc
                            have hnv_le_ov : st2.nv.toNat ≤
                                (vs.work_stk2[(st2.nv * 4#64).toNat / 4]'hnv_idx).toNat := by
                              have htmp := (hstk_lt st2.nv.toNat hnv_lt).1
                              rw [List.getElem?_eq_getElem hnv_wk, Option.getD_some] at htmp
                              rw [hov_eq]; exact htmp
                            have hov_lt_ov :
                                (vs.work_stk2[(st2.nv * 4#64).toNat / 4]'hnv_idx).toNat <
                                  old_cv.toNat := by
                              have := hov_lt_old; rwa [bv32_setWidth64_toNat] at this
                            let ov := vs.work_stk2[(st2.nv * 4#64).toNat / 4]'hnv_idx
                            have hfl1_eq : fl1 = st2.mid.flagsL.set st2.nv.toNat
                                (st2.mid.flagsL[ov.toNat]?.getD 0#32) := by
                              have hov_fl' : ov.toNat < st2.mid.flagsL.length := by
                                rw [st2.mid.hflags]; have := hov_lt_ov; have := hL.flags
                                dsimp only [ov] at *; omega
                              have hval : st2.mid.flagsL[ov.toNat]'hov_fl' =
                                  st2.mid.flagsL[ov.toNat]?.getD 0#32 := by
                                rw [List.getElem?_eq_getElem hov_fl', Option.getD_some]
                              rw [hfl1]; exact congrArg
                                (fun k => st2.mid.flagsL.set k (st2.mid.flagsL[ov.toNat]'hov_fl'))
                                hnv4_div |>.trans
                                (congrArg (st2.mid.flagsL.set st2.nv.toNat) hval)
                            obtain ⟨R_reg, hpack_g, hunpack_g⟩ := vars_reg_pack (h := h) (hp := hp)
                              (vs := vs) (vL := st2.mid.valsL) (flL := fl1)
                              (lvL := st2.mid.levelL) (rsnL := st2.mid.reasonL)
                              (phL := st2.mid.phL) (ptL := st2.mid.ptL) (pbL := st2.mid.pbL)
                              (wbL := st2.mid.wbL) (scL := st2.mid.scL) (qsL := st2.mid.qsL)
                              (qpL := st2.mid.qpL) (qnL := st2.mid.qnL) (psL := st2.mid.posL)
                              (R_l2 := R_l2)
                            exact vars_loop2_reg_wp Γ Q X h vs st2 fl1 ov R_reg m_fl J_b
                              hmax_bd' hold_le hL hnv_lt hncv_le
                              (by dsimp only [ov]; rw [hov_eq]
                                  exact List.getElem?_eq_getElem hnv_wk)
                              hnv_le_ov hov_lt_ov hfl1_eq hlen_fl1
                              (hpack_g m_fl
                                (by simpa only [Std.ExtHashMap.sep_assoc] using hm_fl))
                              fun stB hqpB hqnB m' hm' => hJ_b stB m' (by
                                  rw [hqpB, hqnB]; simpa only [Std.ExtHashMap.sep_assoc] using
                                    hunpack_g stB.mid.valsL stB.mid.flagsL stB.mid.levelL
                                      stB.mid.reasonL stB.mid.phL stB.mid.ptL stB.mid.pbL
                                      stB.mid.wbL stB.mid.scL stB.mid.qsL stB.mid.posL m' hm')
            · ftactic =>
                have hncv_eq : st2.nv.toNat = ncv.toNat := by have := hc; have := st2.hnv; omega
                let R_l3 : Mem 64 → Prop :=
                  Eq (h.toBytes.At hp) ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
                  array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R_l2
                refine vars_loop3_wp Γ Q X h vs st2.mid ncv old_cv R_l3 m2 _
                  hmax_bd' hold_le hncv_le hL
                  (by have h := st2.hvl; rwa [hncv_eq] at h)
                  (by have h := st2.hrsn; rwa [hncv_eq] at h)
                  (by dsimp only [R_l3]; framecalc)
                  fun st3 m3 _ hm3 => ?_
                have hft0 : 0 < vs.frame_trail.length := hL.frame_trail
                have hfd0 : 0 < vs.frame_dec.length := by have := hL.frame_dec; omega
                let R_mid : Mem 64 → Prop :=
                  array (t := i8) h.values st3.mid.valsL ⋆ array (t := i32) h.level st3.mid.levelL ⋆
                  array (t := i32) h.reason st3.mid.reasonL ⋆ array (t := i8) h.phases st3.mid.phL ⋆
                  array (t := i8) h.phases_target st3.mid.ptL ⋆
                  array (t := i8) h.phases_best st3.mid.pbL ⋆
                  array (t := i8) h.walk_best st3.mid.wbL ⋆ array64 h.score st3.mid.scL ⋆
                  array (t := i32) h.q_stamp st3.mid.qsL ⋆ array (t := i32) h.q_prev st3.mid.qpL ⋆
                  array (t := i32) h.q_next st3.mid.qnL ⋆ array (t := i32) h.pos st3.mid.posL ⋆
                  array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R
                let R_cl : Mem 64 → Prop := array (t := i32) h.glue_used vs.glue_used ⋆
                  array (t := i32) h.flags st3.mid.flagsL ⋆ swpSchedRegion h ⋆ R_mid
                have hm3' : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.frame_trail vs.frame_trail ⋆
                    array (t := i32) h.frame_dec vs.frame_dec ⋆ array (t := i32) h.trail vs.trail ⋆
                    array (t := i32) h.trail_pos vs.trail_pos ⋆
                    array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_cl) m3 := by
                  dsimp only [R_l3, R_l2] at hm3; dsimp only [R_cl, R_mid]; framecalc
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i _ ft1 hft1 hlen_ft _ _ fd1 hfd1 hlen_fd hm_fd
                    refine wp_join_state (fun _ : VarsCurLvlOut h ncv vs => ()) (fun x m' =>
                        (Eq ({ h with
                            trail_end := x.trl_end'
                            propagated := x.prop' }.toBytes.At hp) ⋆
                        array (t := i32) h.trail x.trlL ⋆ array (t := i32) h.trail_pos x.tposL ⋆
                        array (t := i32) h.frame_trail ft1 ⋆ array (t := i32) h.frame_dec x.fdecL ⋆
                        array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_cl) m') ?_ ?_
                    · rintro _ x m' hm'
                      let R_post : Mem 64 → Prop :=
                        array (t := i32) h.trail x.trlL ⋆ array (t := i32) h.trail_pos x.tposL ⋆
                        array (t := i32) h.frame_trail ft1 ⋆ array (t := i32) h.frame_dec x.fdecL ⋆
                        R_mid
                      have hmax_bd32 : h.max_vars.toNat < 2 ^ 31 := by
                        have := hmax_bd; unfold Ref.dimacsBound at this; omega
                      refine vars_post_cl_wp Γ Q X hp qsi' old_cv ncv st2.tgt_asg st2.bst_asg
                        st2.n_unass h { h with trail_end := x.trl_end', propagated := x.prop' }
                        vs.work_stk1 st3.mid.flagsL vs.glue_used R_post m'
                        hmax_bd32 hmax_bd' hold_le hncv_le hL.work_stk1
                        (by rw [st3.mid.hflags]; exact hL.flags) hL.glue_used
                        (by rw [x.htrl_end_eq, x.hprop_eq])
                        (by dsimp only [R_cl] at hm'; dsimp only [R_post]; framecalc)
                        fun guL' m_fin hlen_gu hgu23 hm_fin => ?_
                      let vs' := st3.mid.apply vs x.trlL x.tposL ft1 x.fdecL guL'
                      have hlens' : ArrLensOk h compactVarsArrs vs' :=
                        vars_apply_lensOk (mid := st3.mid) hlens x.htrl x.htpos hlen_ft x.hfdec
                          hlen_gu
                      have hlens_upd : ArrLensOk
                          (compactVarsUpdHdr h ncv st2.tgt_asg st2.bst_asg st2.n_unass qsi')
                          compactVarsArrs vs' := fun a ha => (hlens' a ha).trans
                          ((compactVarsUpdHdr_compat (by omega)).expectedArrLen_eq a).symm
                      have hm_upd : (Eq ((compactVarsUpdHdr h ncv st2.tgt_asg st2.bst_asg
                          st2.n_unass qsi').toBytes.At hp) ⋆ ArrSet (compactVarsUpdHdr h ncv
                          st2.tgt_asg st2.bst_asg st2.n_unass qsi') compactVarsArrs vs' ⋆
                          swpSchedRegion (compactVarsUpdHdr h ncv st2.tgt_asg st2.bst_asg
                            st2.n_unass qsi') ⋆ R) m_fin := by
                        rw [(compactVarsUpdHdr_compat (by omega)).swpSchedRegion_eq,
                          vars_arrSet_compactVarsUpdHdr, vars_apply_arrSet]
                        dsimp only [R_post, R_mid] at hm_fin; framecalc
                      have hft_res : vs'.frame_trail = vs.frame_trail.set 0 0#32 := by
                        dsimp only [vs', VarsMidSt.apply]; exact hft1
                      have hfd0_res : h.cur_level = 0#64 →
                          vs'.frame_dec = vs.frame_dec.set 0 0xFFFFFFFF#32 := x.hfdec0
                      have hfd_ok_res : FrameDecOk (compactVarsUpdHdr h ncv st2.tgt_asg
                          st2.bst_asg st2.n_unass qsi') vs'.frame_dec := by
                        dsimp only [FrameDecOk, compactVarsUpdHdr]; split <;> exact x.hfdec_ok
                      have hgu_res : (vs'.glue_used[23]?.getD 0#32).toNat ≤
                          (compactVarsUpdHdr h ncv st2.tgt_asg st2.bst_asg st2.n_unass
                            qsi').max_vars.toNat + 1 := by
                        rw [(compactVarsUpdHdr_compat (by omega)).max_vars_eq]; exact hgu23
                      exact hQ st2.tgt_asg st2.bst_asg st2.n_unass qsi' vs' m_fin hlens_upd
                        hft_res hfd0_res hfd_ok_res st3.hvl st3.hrsn x.htrl_ok rfl rfl hgu_res
                        hm_upd
                    · intro J_cl hJ_cl
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hmax_bd32 : h.max_vars.toNat < 2 ^ 31 := by
                              have := hmax_bd; unfold Ref.dimacsBound at this; omega
                            exact vars_cur_lvl_pos_wp Γ Q X h vs hp old_cv ncv ft1 fd1 R_cl _ J_cl
                              hmax_bd32 hold_le hncv_le htrl_le hlvl_le hc hL hfd1 hlen_fd
                              (hpos_pre hc) (by framecalc) hJ_cl
                        · ftactic =>
                            rename_i m_cl hm_cl; have hcl0 : h.cur_level = 0#64 := by
                              apply BitVec.eq_of_toNat_eq; have h_ : ¬ 0 < h.cur_level.toNat := hc
                              exact Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h_)
                            have hfd_ok : FrameDecOk { h with cur_vars := ncv } fd1 := by
                              dsimp only [FrameDecOk]; intro L _ h2
                              rw [hcl0] at h2; change L ≤ 0 at h2; omega
                            exact hJ_cl ⟨vs.trail, vs.trail_pos, fd1, 0#64, 0#64, rfl, rfl,
                              hlen_fd, by simp [hcl0], by simp [hcl0], fun _ => hfd1, hfd_ok,
                              fun hpos => absurd hpos (by rw [hcl0]; simp)⟩
                              m_cl (by
                                simp only [hcl0, FullHdr.set_trail_end,
                                  FullHdr.set_propagated] at hm_cl
                                framecalc)
        }
        { intro J_mf hJ_mf
          let R_mf : Mem 64 → Prop := Eq (h.toBytes.At hp) ⋆ array (t := i32) h.flags vs.flags ⋆
            array (t := i32) h.reason vs.reason ⋆ array (t := i32) h.trail vs.trail ⋆
            array (t := i32) h.trail_pos vs.trail_pos ⋆
            array (t := i32) h.frame_trail vs.frame_trail ⋆
            array (t := i32) h.frame_dec vs.frame_dec ⋆ array (t := i8) h.phases vs.phases ⋆
            array (t := i8) h.phases_target vs.phases_target ⋆
            array (t := i8) h.phases_best vs.phases_best ⋆
            array (t := i8) h.walk_best vs.walk_best ⋆
            array64 h.score vs.score ⋆ array (t := i32) h.q_stamp vs.q_stamp ⋆
            array (t := i32) h.q_prev vs.q_prev ⋆ array (t := i32) h.q_next vs.q_next ⋆
            array (t := i32) h.pos vs.pos ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
            array (t := i32) h.glue_used vs.glue_used ⋆ swpSchedRegion h ⋆ R
          exact vars_mf_loop_wp Γ Q X h vs old_cv ncv R_mf m J_mf hmax_bd'
            hold_le hncv_le hL hstk_lt
            (by dsimp only [R_mf]; framecalc)
            fun stMF m' hm' => hJ_mf stMF m' (by dsimp only [R_mf] at hm'; framecalc)
        }
      case qsi =>
        intro Jq hJq
        let R_q : Mem 64 → Prop := array (t := i8) h.values vs.values ⋆
          array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.level vs.level ⋆
          array (t := i32) h.reason vs.reason ⋆ array (t := i32) h.trail vs.trail ⋆
          array (t := i32) h.trail_pos vs.trail_pos ⋆
          array (t := i32) h.frame_trail vs.frame_trail ⋆
          array (t := i32) h.frame_dec vs.frame_dec ⋆ array (t := i8) h.phases vs.phases ⋆
          array (t := i8) h.phases_target vs.phases_target ⋆
          array (t := i8) h.phases_best vs.phases_best ⋆ array (t := i8) h.walk_best vs.walk_best ⋆
          array64 h.score vs.score ⋆ array (t := i32) h.q_stamp vs.q_stamp ⋆
          array (t := i32) h.q_prev vs.q_prev ⋆ array (t := i32) h.pos vs.pos ⋆
          array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
          swpSchedRegion h ⋆ R
        exact vars_qsi_wp Γ Q X hp old_cv h vs.q_next vs.work_stk1 R_q m Jq
          hmax_bd' hold_le hL.q_next hL.work_stk1 (by dsimp only [R_q]; framecalc) hJq

end LeanQbe.T.Examples.Kissat.Proofs.Compact
