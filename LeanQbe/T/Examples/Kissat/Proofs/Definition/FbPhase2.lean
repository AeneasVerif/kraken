/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbPhase1
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Phase 2 & Solve/Clear Tail WP Proofs for `kissat_def_certify_unit` (`Proofs.Definition.FbPhase2`)

Canonical FrameCalc WP proofs for the Phase 2 clause-feeding loops (`@L1068` large-clause copy,
binary-clause branch, large-clause branch, `@L441` outer scan) and the `@L241` clear-solve-commit
tail of `kissat_def_certify_unit`.

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Phase 2 Large Clause Loop (`@L1068`) -/

@[expose] public def fbPhase2LargeExpr (valsPtr arPtr tmkPtr tmpPtr : BitVec 64)
    (nv unit v24 w sz : BitVec 32) (all_ok : Bool)
    (L868 : Cont [Ty.bool, Ty.bool, i32, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.group (fun L1068 : Tup Cont [[i32, i32]] =>
    Blocks.cons (fun p43 : Tup Val [i32, i32] =>
      let u_cnt := p43.fst; let k := p43.snd.fst
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var k, Arg.var sz, ())) fun p44 =>
      Expr.jnz (Arg.var p44.fst)
        (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var w, ())) fun p45 =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p45.fst, Arg.imm 3, ())) fun p46 =>
         Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var k, ())) fun p47 =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p46.fst, Arg.var p47.fst, ())) fun p48 =>
         Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p48.fst, Arg.imm 4, ())) fun p49 =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arPtr, Arg.var p49.fst, ())) fun p50 =>
         Expr.load i32 (Arg.var p50.fst) fun lit_k =>
         Expr.group (fun _ : Tup Cont [[Ty.bool, Ty.bool, i32]] =>
           Blocks.cons (fun pl : Tup Val [Ty.bool, Ty.bool, i32] =>
             Expr.let_ (Op.mk (OpCode.add i32) (Arg.var k, Arg.imm 1, ())) fun k1 =>
             Expr.jump L1068.fst (Arg.var pl.snd.snd.fst, Arg.var k1.fst, ()))
           Blocks.nil)
         fun Js_5 =>
         Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var lit_k, Arg.var unit, ()))
           fun pn =>
         Expr.jnz (Arg.var pn.fst)
           (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var lit_k, ())) fun pa1 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var valsPtr, Arg.var pa1.fst, ())) fun pa2 =>
            Expr.load i8 (Arg.var pa2.fst) fun kv =>
            Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ())) fun pz1 =>
            Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var kv, ())) fun pz2 =>
            Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var pz1.fst, ())) fun pz3 =>
            Expr.let_ (Op.mk (OpCode.cmp .sgt i32 .bool rfl) (Arg.var pz2.fst, Arg.var pz3.fst, ()))
              fun p_sgt =>
            Expr.jnz (Arg.var p_sgt.fst)
              (Expr.jump L868 (Arg.imm all_ok, Arg.imm true, Arg.var u_cnt, Arg.var k, ()))
              (Expr.group (fun _ : Tup Cont [[Ty.bool, i32]] =>
                 Blocks.cons (fun pl6 : Tup Val [Ty.bool, i32] =>
                   Expr.jump Js_5.fst
                     (Arg.var pl6.fst, Arg.imm (t := Ty.bool) false, Arg.var pl6.snd.fst, ()))
                 Blocks.nil)
               fun Js_6 =>
               Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ())) fun q1 =>
               Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var kv, ())) fun q2 =>
               Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var q1.fst, ())) fun q3 =>
               Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var q2.fst, Arg.var q3.fst, ()))
                 fun p_eq0 =>
               Expr.jnz (Arg.var p_eq0.fst)
                 (Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var lit_k, Arg.imm 1, ())) fun lv =>
                  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var lv.fst, ())) fun pt1 =>
                  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pt1.fst, Arg.imm 4, ())) fun pt2 =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var pt2.fst, ()))
                    fun pt3 =>
                  Expr.load i32 (Arg.var pt3.fst) fun tmkv =>
                  Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl)
                    (Arg.var tmkv, Arg.imm 0, ())) fun p_tz =>
                  Expr.jnz (Arg.var p_tz.fst)
                    (Expr.jump L868
                      (Arg.imm false, Arg.imm false, Arg.var u_cnt, Arg.var k, ()))
                    (Expr.let_ (Op.mk (OpCode.cmp .ugt i32 .bool rfl)
                       (Arg.var tmkv, Arg.var nv, ())) fun p_tov =>
                     Expr.jnz (Arg.var p_tov.fst)
                       (Expr.jump L868
                         (Arg.imm false, Arg.imm false, Arg.var u_cnt, Arg.var k, ()))
                       (Expr.let_ (Op.mk (OpCode.cmp .uge i32 .bool rfl)
                          (Arg.var u_cnt, Arg.var v24, ())) fun p_uov =>
                        Expr.jnz (Arg.var p_uov.fst)
                          (Expr.jump L868
                            (Arg.imm false, Arg.imm false, Arg.var u_cnt, Arg.var k, ()))
                          (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var u_cnt, ())) fun pu1 =>
                           Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pu1.fst, Arg.imm 4, ()))
                             fun pu2 =>
                           Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmpPtr, Arg.var pu2.fst, ()))
                             fun pu3 =>
                           Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var tmkv, Arg.imm 1, ()))
                             fun pk1 =>
                           Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var pk1.fst, Arg.imm 1, ()))
                             fun pk2 =>
                           Expr.let_ (Op.mk (OpCode.and i32) (Arg.var lit_k, Arg.imm 1, ()))
                             fun pk3 =>
                           Expr.let_ (Op.mk (OpCode.or i32) (Arg.var pk2.fst, Arg.var pk3.fst, ()))
                             fun pk4 =>
                           Expr.store (t := i32) (Arg.var pk4.fst) (Arg.var pu3.fst)
                             (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var u_cnt, Arg.imm 1, ()))
                                fun u1 =>
                              Expr.jump Js_6.fst (Arg.imm all_ok, Arg.var u1.fst, ()))))))
                 (Expr.jump Js_6.fst (Arg.imm all_ok, Arg.var u_cnt, ()))))
           (Expr.jump Js_5.fst (Arg.imm all_ok, Arg.imm false, Arg.var u_cnt, ())))
        (Expr.jump L868 (Arg.imm all_ok, Arg.imm false, Arg.var u_cnt, Arg.var k, ())))
      Blocks.nil)
    fun L1068 => Expr.jump L1068.fst (Arg.imm 0, Arg.imm 0, ())

public theorem fb_phase2_large_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {L868 : Cont [Ty.bool, Ty.bool, i32, i32]}
    {h : FullHdr} {Fg : List (List Nat)}
    {vals : List (BitVec 8)} {ar wsort tmk tmp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {nv unit v24 w sz : BitVec 32} {all_ok : Bool}
    (hb : DefHdrBounds h) (hall : all_ok = true)
    (hvl : vals.length = 2 * h.max_vars.toNat) (har : ar.length = h.arena_cap.toNat)
    (htm : tmk.length = 2 * h.max_vars.toNat) (htp : tmp.length = h.max_vars.toNat)
    (hvals : DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vals)
    (hv24 : v24.toNat ≤ h.max_vars.toNat) (hnv_cv : nv.toNat ≤ h.cur_vars.toNat)
    (hcl : GateClauseOk ar h.cur_vars.toNat w.toNat)
    (hsz : sz = ar[w.toNat + 2]?.getD 0#32)
    (htreg : FbTmkReg nv.toNat h.cur_vars.toNat wsort tmk)
    (hm : (array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.tarjan_mark tmk ⋆ array (t := i32) h.tmp_lits tmp ⋆ R) m)
    (hL868 : ∀ (ab' sat' : Bool) (u' k' : BitVec 32) (tmp' : List (BitVec 32)) (m' : Mem 64),
      tmp'.length = h.max_vars.toNat →
      (ab' = true → sat' = false →
        u'.toNat ≤ tmp'.length ∧ u'.toNat ≤ v24.toNat ∧ u'.toNat ≤ sz.toNat ∧
        (∀ i < u'.toNat, (tmp'[i]?.getD 0#32).toNat < 2 * nv.toNat) ∧
        (∀ q < sz.toNat,
          let ol := (ar[w.toNat + 3 + q]?.getD 0#32).toNat
          ol = unit.toNat ∨ vals[ol]?.getD 0#8 = 0xFF#8 ∨
            ∃ j < u'.toNat, FbLitMap nv.toNat wsort (tmp'[j]?.getD 0#32).toNat ol)) →
      (array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.tarjan_mark tmk ⋆ array (t := i32) h.tmp_lits tmp' ⋆ R) m' →
      L868 (ab', sat', u', k', ()) m') :
    wp Γ Q X (fbPhase2LargeExpr h.values h.arena h.tarjan_mark h.tmp_lits
      nv unit v24 w sz all_ok L868) m := by
  subst hall
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have har_lt : h.arena_cap.toNat < 2 * dimacsBound := hb.arena_cap_lt
  have hmax_lt : h.max_vars.toNat < 2 * dimacsBound := hb.max_vars_lt
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
  have hsz_end : w.toNat + 3 + sz.toNat ≤ ar.length := by rw [hsz]; exact hcl.1
  unfold fbPhase2LargeExpr
  refine wp_loop_inv
    (Inv := fun (pl : Tup Val [i32, i32]) m1 => ∃ tmp1 : List (BitVec 32),
      let u1 := pl.fst; let k1 := pl.snd.fst
      k1.toNat ≤ sz.toNat ∧ u1.toNat ≤ k1.toNat ∧ u1.toNat ≤ v24.toNat ∧
      u1.toNat ≤ h.max_vars.toNat ∧ tmp1.length = h.max_vars.toNat ∧
      (∀ i < u1.toNat, (tmp1[i]?.getD 0#32).toNat < 2 * nv.toNat) ∧
      (∀ q < k1.toNat,
        let ol := (ar[w.toNat + 3 + q]?.getD 0#32).toNat
        ol = unit.toNat ∨ vals[ol]?.getD 0#8 = 0xFF#8 ∨
          ∃ j < u1.toNat, FbLitMap nv.toNat wsort (tmp1[j]?.getD 0#32).toNat ol) ∧
      (array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.tarjan_mark tmk ⋆ array (t := i32) h.tmp_lits tmp1 ⋆ R) m1)
    (μ := fun (pl : Tup Val [i32, i32]) _ => sz.toNat - pl.snd.fst.toNat) ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨tmp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, htp,
          fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hq => absurd hq (Nat.not_lt_zero _), hm⟩
  · rintro J ⟨u1, k1, ⟨⟩⟩ m1 ⟨tmp1, hk_le, hu_le, hu_v24, hu_mv, htp1, hu_bd, hcov, hm1⟩ hcont
    dsimp only at hk_le hu_le hu_v24 hu_mv hcov
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k1.toNat < sz.toNat := hc
          have hk1_toNat : (k1 + 1#32).toNat = k1.toNat + 1 := fb_add1_toNat hk_lt (by omega)
          have ha_add : (BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 k1).toNat =
              w.toNat + 3 + k1.toNat := by
            rw [BitVec.toNat_add, BitVec.toNat_add, fb_zext32_toNat, fb_zext32_toNat,
              show (3#64 : BitVec 64).toNat = 3 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have ha_idx : ((BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 k1) * 4#64).toNat / 4 =
              w.toNat + 3 + k1.toNat := by
            rw [fb_mul4_div4 _ (by rw [ha_add]; omega), ha_add]
          have ha_lt : w.toNat + 3 + k1.toNat < ar.length := by omega
          let lit_k := ar[w.toNat + 3 + k1.toNat]'ha_lt
          have hlit_get : ar[w.toNat + 3 + k1.toNat]?.getD 0#32 = lit_k := by
            rw [List.getElem?_eq_getElem ha_lt, Option.getD_some]
          have hlit_lt : lit_k.toNat < 2 * h.cur_vars.toNat := by
            rw [← hlit_get]; exact hcl.2 k1.toNat (by rw [← hsz]; exact hk_lt)
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [Ty.bool, Ty.bool, i32])
                (fun pl m' => ∃ tmp' : List (BitVec 32),
                  let u' := pl.snd.snd.fst
                  tmp'.length = h.max_vars.toNat ∧ u'.toNat ≤ k1.toNat + 1 ∧
                  u'.toNat ≤ v24.toNat ∧ u'.toNat ≤ h.max_vars.toNat ∧
                  (∀ i < u'.toNat, (tmp'[i]?.getD 0#32).toNat < 2 * nv.toNat) ∧
                  (∀ q < k1.toNat + 1,
                    let ol := (ar[w.toNat + 3 + q]?.getD 0#32).toNat
                    ol = unit.toNat ∨ vals[ol]?.getD 0#8 = 0xFF#8 ∨
                      ∃ j < u'.toNat, FbLitMap nv.toNat wsort (tmp'[j]?.getD 0#32).toNat ol) ∧
                  (array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
                    array (t := i32) h.tarjan_mark tmk ⋆ array (t := i32) h.tmp_lits tmp' ⋆ R) m')
                (fun _ ⟨_, _, u', ⟨⟩⟩ m' ⟨tmp', htp', hu', huv', humv', hub', hcov', hm'⟩ => by
                  dsimp only at hu' huv' humv' hub' hcov'
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        change sz.toNat - (k1 + 1#32).toNat < sz.toNat - k1.toNat
                        rw [hk1_toNat]; omega
                    · ftactic =>
                        exact ⟨tmp', by change (k1 + 1#32).toNat ≤ sz.toNat; rw [hk1_toNat]; omega,
                          by change u'.toNat ≤ (k1 + 1#32).toNat; rw [hk1_toNat]; exact hu',
                          huv', humv', htp', hub',
                          fun q hq =>
                            hcov' q (by
                              change q < (k1 + 1#32).toNat at hq
                              rw [hk1_toNat] at hq; exact hq),
                          hm'⟩)
                ?_
              intro Js_5 hJs_5
              have hlit_ar_eq :
                  ar[(w.toNat + 3 + k1.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                    have : (w.toNat + 3 + k1.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                        w.toNat + 3 + k1.toNat := by
                      rw [Nat.mod_eq_of_lt (by omega : w.toNat + 3 + k1.toNat < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : 4 < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : (w.toNat + 3 + k1.toNat) * 4 < 2 ^ 64),
                        Nat.mul_div_cancel _ (by omega)]
                    rw [this]; exact ha_lt) = lit_k := by
                dsimp only [lit_k]; congr 1
                rw [Nat.mod_eq_of_lt (by omega : w.toNat + 3 + k1.toNat < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 4 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : (w.toNat + 3 + k1.toNat) * 4 < 2 ^ 64),
                  Nat.mul_div_cancel _ (by omega)]
              have hvl_lt : lit_k.toNat < vals.length := by omega
              have hval_get : vals[lit_k.toNat]'hvl_lt = vals[lit_k.toNat]?.getD 0#8 := by
                rw [List.getElem?_eq_getElem hvl_lt, Option.getD_some]
              have hdom : vals[lit_k.toNat]'hvl_lt = 0#8 ∨ vals[lit_k.toNat]'hvl_lt = 1#8 ∨
                  vals[lit_k.toNat]'hvl_lt = 0xFF#8 := by
                rw [hval_get]; exact hvals.1 lit_k.toNat hlit_lt
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact hL868 true true u1 k1 tmp1 m1 htp1
                      (fun _ hs => False.elim (Bool.false_ne_true hs.symm)) hm1
                · ftactic =>
                    have hnot_gt :
                        ¬ (BitVec.slt (BitVec.signExtend 32 (BitVec.truncate 8 0#32))
                          (BitVec.signExtend 32 (vals[lit_k.toNat]'hvl_lt)) = true) := by
                      have hc0 : (0#32 : BitVec 32).slt
                          (BitVec.signExtend 32 (vals[lit_k.toNat]'hvl_lt)) = false := by
                        simpa only [hlit_ar_eq] using hc
                      change (0#32 : BitVec 32).slt _ = true → False
                      rw [hc0]; exact Bool.false_ne_true
                    refine wp_join_group (ts := [Ty.bool, i32])
                      (fun pl6 m' => ∃ tmp' : List (BitVec 32),
                        let u' := pl6.snd.fst
                        tmp'.length = h.max_vars.toNat ∧ u'.toNat ≤ k1.toNat + 1 ∧
                        u'.toNat ≤ v24.toNat ∧ u'.toNat ≤ h.max_vars.toNat ∧
                        (∀ i < u'.toNat, (tmp'[i]?.getD 0#32).toNat < 2 * nv.toNat) ∧
                        (∀ q < k1.toNat + 1,
                          let ol := (ar[w.toNat + 3 + q]?.getD 0#32).toNat
                          ol = unit.toNat ∨ vals[ol]?.getD 0#8 = 0xFF#8 ∨
                            ∃ j < u'.toNat, FbLitMap nv.toNat wsort (tmp'[j]?.getD 0#32).toNat ol) ∧
                        (array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
                          array (t := i32) h.tarjan_mark tmk ⋆
                          array (t := i32) h.tmp_lits tmp' ⋆ R) m')
                      (fun _ ⟨_, u', ⟨⟩⟩ m' hinv => by
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic => exact hinv)
                      ?_
                    intro Js_6 hJs_6
                    have hlv : (lit_k >>> 1).toNat = lit_k.toNat / 2 := by
                      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                    have htm_lk : lit_k.toNat / 2 < tmk.length := by omega
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact hL868 false false u1 k1 tmp1 m1 htp1
                            (fun ha _ => False.elim (Bool.false_ne_true ha)) hm1
                      · ftactic =>
                          exact hL868 false false u1 k1 tmp1 m1 htp1
                            (fun ha _ => False.elim (Bool.false_ne_true ha)) hm1
                      · ftactic =>
                          exact hL868 false false u1 k1 tmp1 m1 htp1
                            (fun ha _ => False.elim (Bool.false_ne_true ha)) hm1
                      · ftactic =>
                          rename_i htz_ne htov_ok m_st pk hpk hlen_pk hm_st
                          have hu_lt_v24 : u1.toNat < v24.toNat := by
                            have hnot_ge : ¬ v24.toNat ≤ u1.toNat := hc
                            omega
                          have hu1_toNat : (u1 + 1#32).toNat = u1.toNat + 1 :=
                            fb_add1_toNat hu_lt_v24 (by omega)
                          let tv := tmk[lit_k.toNat / 2]'htm_lk
                          have htv_eq : tmk[lit_k.toNat / 2]?.getD 0#32 = tv := by
                            rw [List.getElem?_eq_getElem htm_lk, Option.getD_some]
                          have htv_nz : tv ≠ 0#32 := by
                            have h1 := htz_ne
                            simp only [hlit_ar_eq, hlv] at h1
                            exact h1
                          have htv_le : tv.toNat ≤ nv.toNat := by
                            have h1 := htov_ok
                            simp only [hlit_ar_eq, hlv] at h1
                            dsimp only [tv]; omega
                          have hmap := fb_litMap_build htreg hnv_cv (by omega) hlit_lt
                            htv_nz htv_le htv_eq
                          let kl := ((tv - 1#32) <<< 1#32) ||| (lit_k &&& 1#32)
                          have hlit_ar_eq2 :
                              ar[((BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 k1) *
                                4#64).toNat / 4]'(by rw [ha_idx]; exact ha_lt) = lit_k := by
                            dsimp only [lit_k]; congr 1
                          have hpk' : pk = tmp1.set u1.toNat kl := by
                            have h1 := hpk
                            simp only [hlit_ar_eq2, hlv] at h1
                            exact h1
                          refine ⟨pk, hlen_pk.trans htp1,
                            by change (u1 + 1#32).toNat ≤ k1.toNat + 1; rw [hu1_toNat]; omega,
                            by change (u1 + 1#32).toNat ≤ v24.toNat; rw [hu1_toNat]; omega,
                            by change (u1 + 1#32).toNat ≤ h.max_vars.toNat
                               rw [hu1_toNat]; omega,
                            ?_, ?_, ?_⟩
                          · intro i hi
                            change i < (u1 + 1#32).toNat at hi
                            rw [hu1_toNat] at hi
                            rw [hpk']
                            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
                            · rw [List.getElem?_set_ne (by omega)]; exact hu_bd i hi'
                            · rw [List.getElem?_set_self (by omega), Option.getD_some]
                              exact hmap.1
                          · intro q hq
                            rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
                            · rcases hcov q hq' with h1v | h2v | ⟨j, hj, hjm⟩
                              · exact Or.inl h1v
                              · exact Or.inr (Or.inl h2v)
                              · refine Or.inr (Or.inr ⟨j, by
                                  change j < (u1 + 1#32).toNat; rw [hu1_toNat]; omega, ?_⟩)
                                rw [hpk', List.getElem?_set_ne (by omega)]; exact hjm
                            · refine Or.inr (Or.inr ⟨u1.toNat, by
                                change u1.toNat < (u1 + 1#32).toNat; rw [hu1_toNat]; omega,
                                ?_⟩)
                              rw [hpk', List.getElem?_set_self (by omega), Option.getD_some,
                                hlit_get]
                              exact hmap.2
                          · framecalc
                      · ftactic =>
                          have hnot_eq0 :
                              ¬ (BitVec.signExtend 32 (vals[lit_k.toNat]'hvl_lt) =
                                BitVec.signExtend 32 (BitVec.truncate 8 0#32)) := by
                            change ¬ (BitVec.signExtend 32 (vals[lit_k.toNat]'hvl_lt) = 0#32)
                            simpa only [hlit_ar_eq] using hc
                          have hv255 : vals[lit_k.toNat]?.getD 0#8 = 0xFF#8 := by
                            rw [← hval_get]
                            rcases id hdom with h0 | h1v | h255
                            · exact absurd ((fb_bv8_eq0_iff hdom).mpr h0) hnot_eq0
                            · exact absurd ((fb_bv8_sgt_iff hdom).mpr h1v) hnot_gt
                            · exact h255
                          refine ⟨tmp1, htp1, by omega, hu_v24, hu_mv, hu_bd, ?_, hm1⟩
                          intro q hq
                          rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
                          · exact hcov q hq'
                          · exact Or.inr (Or.inl (by rw [hlit_get, hv255]))
                · ftactic =>
                    have hlit_eq : lit_k = unit := by simpa only [hlit_ar_eq] using hc
                    refine ⟨tmp1, htp1, by omega, hu_v24, hu_mv, hu_bd, ?_, hm1⟩
                    intro q hq
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
                    · exact hcov q hq'
                    · exact Or.inl (by rw [hlit_get, hlit_eq])
      · ftactic =>
          have hnot_lt : ¬ k1.toNat < sz.toNat := hc
          have hk_eq : k1.toNat = sz.toNat := by omega
          exact hL868 true false u1 k1 tmp1 m1 htp1
            (fun _ _ => ⟨by omega, hu_v24, by omega, hu_bd,
              fun q hq => hcov q (by rw [hk_eq]; exact hq)⟩) hm1

/-! ## 2. Phase 2 Binary & Large Branch Helpers -/

@[expose] public def fbPhase2BinExpr (hp valsPtr tmkPtr tmpPtr : BitVec 64)
    (nv j w : BitVec 32) (all_ok : Bool)
    (L241 : Cont [i32, Ty.bool]) (Js_3 : Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var w, Arg.imm 2147483647, ())) fun p39 =>
  Expr.group (fun _ : Tup Cont [[Ty.bool]] =>
    Blocks.cons (fun p : Tup Val [Ty.bool] => Expr.jump Js_3 (Arg.var p.fst, ())) Blocks.nil)
  fun Js_4 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p39.fst, ())) fun p40 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var valsPtr, Arg.var p40.fst, ())) fun p41 =>
  Expr.load i8 (Arg.var p41.fst) fun bv =>
  Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ())) fun p42 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var bv, ())) fun p43 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p42.fst, ())) fun p44 =>
  Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var p43.fst, Arg.var p44.fst, ()))
    fun p45 =>
  Expr.jnz (Arg.var p45.fst)
    (Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var p39.fst, Arg.imm 1, ())) fun p46 =>
     Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p46.fst, ())) fun p47 =>
     Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p47.fst, Arg.imm 4, ())) fun p48 =>
     Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var p48.fst, ())) fun p49 =>
     Expr.load i32 (Arg.var p49.fst) fun tmkv =>
     Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var tmkv, Arg.imm 0, ())) fun p50 =>
     Expr.jnz (Arg.var p50.fst)
       (Expr.jump L241 (Arg.var j, Arg.imm false, ()))
       (Expr.let_ (Op.mk (OpCode.cmp .ugt i32 .bool rfl) (Arg.var tmkv, Arg.var nv, ())) fun p51 =>
        Expr.jnz (Arg.var p51.fst)
          (Expr.jump L241 (Arg.var j, Arg.imm false, ()))
          (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm (t := i32) 0, ())) fun p52 =>
           Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p52.fst, Arg.imm 4, ())) fun p53 =>
           Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmpPtr, Arg.var p53.fst, ())) fun p54 =>
           Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var tmkv, Arg.imm 1, ())) fun p55 =>
           Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var p55.fst, Arg.imm 1, ())) fun p56 =>
           Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p39.fst, Arg.imm 1, ())) fun p57 =>
           Expr.let_ (Op.mk (OpCode.or i32) (Arg.var p56.fst, Arg.var p57.fst, ())) fun p58 =>
           Expr.store (t := i32) (Arg.var p58.fst) (Arg.var p54.fst)
             (Expr.call (as := [i64, i64, i32]) (bs := [Ty.bool])
               "kitten_add_clause" (Arg.var hp, Arg.var tmpPtr, Arg.imm 1, ()) fun ok =>
               Expr.jnz (Arg.var ok.fst)
                 (Expr.jump Js_4.fst (Arg.var all_ok, ()))
                 (Expr.jump L241 (Arg.var j, Arg.imm false, ()))))))
    (Expr.jump Js_4.fst (Arg.var all_ok, ()))

private theorem fb_phase2_bin_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {L241 : Cont [i32, Ty.bool]} {Js_3 : Cont [Ty.bool]}
    (hAdd : Γ.Has "kitten_add_clause" (kittenAddClauseUnitSpecWith F))
    {hp : BitVec 64} {h : FullHdr} {Fg : List (List Nat)}
    {vs0 : ArrVals} {tmp1 wsort tmk gu1 scr1 scr_init : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {nv unit j w : BitVec 32}
    (hb : DefHdrBounds h) (hlen0 : DefArrLensOk h defUnitArrs vs0)
    (htp1 : tmp1.length = h.max_vars.toNat) (hws : wsort.length = 2 * h.max_vars.toNat)
    (htm : tmk.length = 2 * h.max_vars.toNat) (hgu1 : gu1.length = 64)
    (hscr1 : scr1.length = h.scratch_cap.toNat)
    (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hmax_pos : 0 < h.max_vars.toNat) (hnv_cv : nv.toNat ≤ h.cur_vars.toNat)
    (htreg : FbTmkReg nv.toNat h.cur_vars.toNat wsort tmk)
    (hbl_lt : (w &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hbin_ent : (cnfOfClauses Fg).EntailsClause
      (cnfClause [unit.toNat, (w &&& 0x7FFFFFFF#32).toNat]))
    (hpre1 : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr1[i]? = scr_init[i]?)
    (hhwm1 : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu1[33]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1))
    (hk1 : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
      (fbCertP Fg wsort nv.toNat unit.toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1))
    (hts1 : KittenTrailSynced (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1))
    (hlvl1 : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1).lvl = 0#32)
    (hnv1 : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1).nv = nv)
    (hnas1 : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1).nassump = 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h defUnitArrs
      { vs0 with tmp_lits := tmp1, wsort := wsort, tarjan_mark := tmk,
                 glue_used := gu1, scratch_buf := scr1 } ⋆ F hp h ⋆ R) m)
    (hL241 : ∀ (ab' : Bool) (tmp' gu' scr' : List (BitVec 32)) (m' : Mem 64),
      tmp'.length = h.max_vars.toNat → gu'.length = 64 → scr'.length = h.scratch_cap.toNat →
      (∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr_init[i]?) →
      KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
        (fbCertP Fg wsort nv.toNat unit.toNat)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump = 0#32 →
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs
        { vs0 with tmp_lits := tmp', wsort := wsort, tarjan_mark := tmk,
                   glue_used := gu', scratch_buf := scr' } ⋆ F hp h ⋆ R) m' →
      L241 (j, ab', ()) m')
    (hJs3 : ∀ (tmp' gu' scr' : List (BitVec 32)) (m' : Mem 64),
      tmp'.length = h.max_vars.toNat → gu'.length = 64 → scr'.length = h.scratch_cap.toNat →
      (∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr_init[i]?) →
      KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu'[33]?.getD 0#32)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') →
      KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
        (fbCertP Fg wsort nv.toNat unit.toNat)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') →
      KittenTrailSynced (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').lvl = 0#32 →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv = nv →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump = 0#32 →
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs
        { vs0 with tmp_lits := tmp', wsort := wsort, tarjan_mark := tmk,
                   glue_used := gu', scratch_buf := scr' } ⋆ F hp h ⋆ R) m' →
      Js_3 (true, ()) m') :
    wp Γ Q X (fbPhase2BinExpr hp h.values h.tarjan_mark h.tmp_lits nv j w true L241 Js_3) m := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hmax_lt : h.max_vars.toNat < 2 * dimacsBound := hb.max_vars_lt
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
  have hvl : vs0.values.length = 2 * h.max_vars.toNat := hlen0 .values (by decide)
  let vs1 : ArrVals :=
    { vs0 with tmp_lits := tmp1, wsort := wsort, tarjan_mark := tmk,
               glue_used := gu1, scratch_buf := scr1 }
  have hm_w : (Eq (h.At hp) ⋆ array (t := i8) h.values vs0.values ⋆
      array (t := i32) h.tmp_lits tmp1 ⋆ array (t := i32) h.arena vs0.arena ⋆
      array (t := i32) h.wsort wsort ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      array (t := i32) h.glue_used gu1 ⋆ array (t := i32) h.scratch_buf scr1 ⋆
      ArrSet h fbUnitNonWorkArrs vs0 ⋆ F hp h ⋆ R) m := by
    rw [arrSet_carve_unit_work, arrSet_fbWork_unfold, arrSet_unitNonWork_congr_work] at hm
    simpa only [sep_assoc] using hm
  let bl : BitVec 32 := w &&& 0x7FFFFFFF#32
  have hbl_lt' : bl.toNat < 2 * h.cur_vars.toNat := hbl_lt
  have hbl_vl : bl.toNat < vs0.values.length := by omega
  have hlv : (bl >>> 1).toNat = bl.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have htm_bl : bl.toNat / 2 < tmk.length := by omega
  unfold fbPhase2BinExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [Ty.bool])
        (fun pl m' => ∃ tmp' gu' scr' : List (BitVec 32),
          pl.fst = true ∧
          tmp'.length = h.max_vars.toNat ∧ gu'.length = 64 ∧ scr'.length = h.scratch_cap.toNat ∧
          (∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr_init[i]?) ∧
          KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu'[33]?.getD 0#32)
            (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') ∧
          KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
            (fbCertP Fg wsort nv.toNat unit.toNat)
            (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') ∧
          KittenTrailSynced (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') ∧
          (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').lvl = 0#32 ∧
          (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv = nv ∧
          (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump = 0#32 ∧
          (Eq (h.At hp) ⋆ ArrSet h defUnitArrs
            { vs0 with tmp_lits := tmp', wsort := wsort, tarjan_mark := tmk,
                       glue_used := gu', scratch_buf := scr' } ⋆ F hp h ⋆ R) m')
        ?_ ?_
      · rintro _ ⟨ab', ⟨⟩⟩ m' ⟨tmp', gu', scr', hab, htp', hgu', hscr', hpre', hhwm', hk', hts',
          hlvl', hnv', hnas', hm'⟩
        dsimp only at hab; subst hab
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hJs3 tmp' gu' scr' m' htp' hgu' hscr' hpre' hhwm' hk' hts'
              hlvl' hnv' hnas' hm'
      · intro Js_4 hJs_4
        sym =>
          fsteps_nogrp
          · ftactic => exact hL241 false tmp1 gu1 scr1 m htp1 hgu1 hscr1 hpre1 hk1 hnas1 hm
          · ftactic => exact hL241 false tmp1 gu1 scr1 m htp1 hgu1 hscr1 hpre1 hk1 hnas1 hm
          · ftactic =>
              rename_i htz_ne m_st pk hpk hlen_pk hm_st
              let tv := tmk[bl.toNat / 2]'htm_bl
              have htv_eq : tmk[bl.toNat / 2]?.getD 0#32 = tv := by
                rw [List.getElem?_eq_getElem htm_bl, Option.getD_some]
              have htv_nz : tv ≠ 0#32 := by
                have h1 : tmk[(bl >>> 1).toNat]'(by rw [hlv]; exact htm_bl) ≠ 0#32 := htz_ne
                simpa only [hlv] using h1
              have htv_le : tv.toNat ≤ nv.toNat := by
                have h1 : ¬ nv.toNat < (tmk[(bl >>> 1).toNat]'(by rw [hlv]; exact htm_bl)).toNat :=
                  hc
                simp only [hlv] at h1; dsimp only [tv]; omega
              have hmap := fb_litMap_build htreg hnv_cv (by omega) hbl_lt' htv_nz htv_le htv_eq
              let kl := ((tv - 1#32) <<< 1#32) ||| (bl &&& 1#32)
              have hpk' : pk = tmp1.set 0 kl := by
                have h1 : pk = tmp1.set 0
                    (((tmk[(bl >>> 1).toNat]'(by rw [hlv]; exact htm_bl) - 1#32) <<< 1#32) |||
                      (bl &&& 1#32)) := hpk
                simpa only [hlv] using h1
              have htp2 : pk.length = h.max_vars.toNat := hlen_pk.trans htp1
              have hpk0 : pk[0]?.getD 0#32 = kl := by
                rw [hpk', List.getElem?_set_self (by omega), Option.getD_some]
              have hsem : kittenSemEntails (fbCertP Fg wsort nv.toNat unit.toNat)
                  ((pk.take 1).map BitVec.toNat) := by
                have htk : pk.take 1 = [kl] := by
                  cases h2 : pk with
                  | nil =>
                    exfalso; have : pk.length = 0 := by simp [h2]
                    omega
                  | cons a tl =>
                    have ha : a = kl := by have := hpk0; simp [h2] at this; exact this
                    simp [ha]
                rw [htk, List.map_singleton]
                exact fb_semEntails_bin hbin_ent hmap.2
              let vs2 : ArrVals :=
                { vs0 with tmp_lits := pk, wsort := wsort, tarjan_mark := tmk,
                           glue_used := gu1, scratch_buf := scr1 }
              have hm_call : (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs2 ⋆ F hp h ⋆ R) m_st := by
                rw [arrSet_carve_unit_work, arrSet_fbWork_unfold, arrSet_unitNonWork_congr_work]
                framecalc
              apply wp_call_of_spec; apply hAdd
              refine ⟨h, fbCertP Fg wsort nv.toNat unit.toNat, vs2, R,
                hb, fb_defArrLensOk_work hlen0 htp2 hws htm hgu1 hscr1, hmin, rfl,
                hk1, hts1, hlvl1, hnas1, hhwm1,
                by change 1 ≤ pk.length; omega, by decide, ?_, hsem, hm_call, ?_⟩
              · intro i hi
                have hi0 : i = 0 := by change i < 1 at hi; omega
                subst hi0; rw [hpk0, hnv1]; exact hmap.1
              · intro ok gu' scr' m'
                dsimp only
                intro hgu' hscr' hpre_step hhwm' hk' hts' hlvl' hnv' hnas' hm'
                have hpre' : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base,
                    scr'[i]? = scr_init[i]? := fun i hi => by
                  rw [hpre_step i hi]; exact hpre1 i hi
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact ⟨pk, gu', scr', rfl, htp2, hgu', hscr', hpre', hhwm', hk', hts',
                        hlvl', hnv'.trans hnv1, hnas', hm'⟩
                  · ftactic =>
                      exact hL241 false pk gu' scr' m' htp2 hgu' hscr' hpre' hk' hnas' hm'
          · ftactic =>
              exact ⟨tmp1, gu1, scr1, rfl, htp1, hgu1, hscr1, hpre1, hhwm1, hk1, hts1,
                hlvl1, hnv1, hnas1, hm⟩

@[expose] public def fbPhase2LargeBranchExpr (hp valsPtr arPtr tmkPtr tmpPtr : BitVec 64)
    (nv unit v24 j w : BitVec 32) (all_ok : Bool)
    (L241 : Cont [i32, Ty.bool]) (Js_3 : Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var w, ())) fun p39 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p39.fst, Arg.imm 2, ())) fun p40 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p40.fst, Arg.imm 4, ())) fun p41 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arPtr, Arg.var p41.fst, ())) fun p42 =>
  Expr.load i32 (Arg.var p42.fst) fun sz =>
  Expr.group (fun _ : Tup Cont [[Ty.bool, Ty.bool, i32, i32]] =>
    Blocks.cons (fun p43 : Tup Val [Ty.bool, Ty.bool, i32, i32] =>
      Expr.jnz (Arg.var p43.fst)
        (Expr.group (fun _ : Tup Cont [[Ty.bool]] =>
           Blocks.cons (fun p : Tup Val [Ty.bool] => Expr.jump Js_3 (Arg.var p.fst, ()))
             Blocks.nil)
         fun Js_5 =>
         Expr.jnz (Arg.var p43.snd.fst)
           (Expr.jump Js_5.fst (Arg.var p43.fst, ()))
           (Expr.call (as := [i64, i64, i32]) (bs := [Ty.bool])
             "kitten_add_clause" (Arg.var hp, Arg.var tmpPtr, Arg.var p43.snd.snd.fst, ()) fun ok =>
             Expr.jnz (Arg.var ok.fst)
               (Expr.jump Js_5.fst (Arg.var p43.fst, ()))
               (Expr.jump L241 (Arg.var j, Arg.imm false, ()))))
        (Expr.jump L241 (Arg.var j, Arg.var p43.fst, ())))
    Blocks.nil)
  fun L868 =>
  fbPhase2LargeExpr valsPtr arPtr tmkPtr tmpPtr nv unit v24 w sz all_ok L868.fst

private theorem fb_phase2_large_branch_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {L241 : Cont [i32, Ty.bool]} {Js_3 : Cont [Ty.bool]}
    (hAdd : Γ.Has "kitten_add_clause" (kittenAddClauseUnitSpecWith F))
    {hp : BitVec 64} {h : FullHdr} {Fg : List (List Nat)}
    {vs0 : ArrVals} {tmp1 wsort tmk gu1 scr1 scr_init : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {nv unit v24 j w : BitVec 32}
    (hb : DefHdrBounds h) (hlen0 : DefArrLensOk h defUnitArrs vs0)
    (htp1 : tmp1.length = h.max_vars.toNat) (hws : wsort.length = 2 * h.max_vars.toNat)
    (htm : tmk.length = 2 * h.max_vars.toNat) (hgu1 : gu1.length = 64)
    (hscr1 : scr1.length = h.scratch_cap.toNat)
    (hvals : DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vs0.values)
    (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hv24 : v24.toNat ≤ h.max_vars.toNat) (hv24_le : v24.toNat ≤ 65535)
    (hnv_cv : nv.toNat ≤ h.cur_vars.toNat)
    (htreg : FbTmkReg nv.toNat h.cur_vars.toNat wsort tmk)
    (hcl : GateClauseOk vs0.arena h.cur_vars.toNat w.toNat)
    (hlg : (cnfOfClauses Fg).EntailsClause (cnfClause (defArenaClauseLits vs0.arena w.toNat)))
    (hpre1 : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr1[i]? = scr_init[i]?)
    (hhwm1 : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu1[33]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1))
    (hk1 : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
      (fbCertP Fg wsort nv.toNat unit.toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1))
    (hts1 : KittenTrailSynced (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1))
    (hlvl1 : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1).lvl = 0#32)
    (hnv1 : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1).nv = nv)
    (hnas1 : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1).nassump = 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h defUnitArrs
      { vs0 with tmp_lits := tmp1, wsort := wsort, tarjan_mark := tmk,
                 glue_used := gu1, scratch_buf := scr1 } ⋆ F hp h ⋆ R) m)
    (hL241 : ∀ (ab' : Bool) (tmp' gu' scr' : List (BitVec 32)) (m' : Mem 64),
      tmp'.length = h.max_vars.toNat → gu'.length = 64 → scr'.length = h.scratch_cap.toNat →
      (∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr_init[i]?) →
      KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
        (fbCertP Fg wsort nv.toNat unit.toNat)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump = 0#32 →
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs
        { vs0 with tmp_lits := tmp', wsort := wsort, tarjan_mark := tmk,
                   glue_used := gu', scratch_buf := scr' } ⋆ F hp h ⋆ R) m' →
      L241 (j, ab', ()) m')
    (hJs3 : ∀ (tmp' gu' scr' : List (BitVec 32)) (m' : Mem 64),
      tmp'.length = h.max_vars.toNat → gu'.length = 64 → scr'.length = h.scratch_cap.toNat →
      (∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr_init[i]?) →
      KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu'[33]?.getD 0#32)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') →
      KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
        (fbCertP Fg wsort nv.toNat unit.toNat)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') →
      KittenTrailSynced (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').lvl = 0#32 →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv = nv →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump = 0#32 →
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs
        { vs0 with tmp_lits := tmp', wsort := wsort, tarjan_mark := tmk,
                   glue_used := gu', scratch_buf := scr' } ⋆ F hp h ⋆ R) m' →
      Js_3 (true, ()) m') :
    wp Γ Q X (fbPhase2LargeBranchExpr hp h.values h.arena h.tarjan_mark h.tmp_lits
      nv unit v24 j w true L241 Js_3) m := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have har_lt : h.arena_cap.toNat < 2 * dimacsBound := hb.arena_cap_lt
  have hvl : vs0.values.length = 2 * h.max_vars.toNat := hlen0 .values (by decide)
  have har : vs0.arena.length = h.arena_cap.toNat := hlen0 .arena (by decide)
  have hw2_add : (BitVec.setWidth 64 w + 2#64).toNat = w.toNat + 2 := by
    have := hcl.1
    rw [BitVec.toNat_add, fb_zext32_toNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hw2_idx : ((BitVec.setWidth 64 w + 2#64) * 4#64).toNat / 4 = w.toNat + 2 := by
    have := hcl.1; rw [fb_mul4_div4 _ (by rw [hw2_add]; omega), hw2_add]
  have hw2_lt : w.toNat + 2 < vs0.arena.length := by have := hcl.1; omega
  let Rrest : Mem 64 → Prop :=
    Eq (h.At hp) ⋆ array (t := i32) h.wsort wsort ⋆ array (t := i32) h.glue_used gu1 ⋆
    array (t := i32) h.scratch_buf scr1 ⋆ ArrSet h fbUnitNonWorkArrs vs0 ⋆ F hp h ⋆ R
  have hm_carve : (array (t := i8) h.values vs0.values ⋆ array (t := i32) h.arena vs0.arena ⋆
      array (t := i32) h.tarjan_mark tmk ⋆ array (t := i32) h.tmp_lits tmp1 ⋆ Rrest) m := by
    rw [arrSet_carve_unit_work, arrSet_fbWork_unfold, arrSet_unitNonWork_congr_work] at hm
    dsimp only [Rrest]; framecalc
  unfold fbPhase2LargeBranchExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_unroll_group
      intro L868 hL868_raw
      have hsz_eq :
          vs0.arena[((BitVec.setWidth 64 w + 2#64) * 4#64).toNat / 4]'(by
            rw [hw2_idx]; exact hw2_lt) = vs0.arena[w.toNat + 2]?.getD 0#32 := by
        rw [List.getElem?_eq_getElem hw2_lt, Option.getD_some]; congr 1
      have hL868 : ∀ (ab' sat' : Bool) (u' k' : BitVec 32) (tmp' : List (BitVec 32)) (m' : Mem 64),
          tmp'.length = h.max_vars.toNat →
          (ab' = true → sat' = false →
            u'.toNat ≤ tmp'.length ∧ u'.toNat ≤ v24.toNat ∧
            u'.toNat ≤ (vs0.arena[w.toNat + 2]?.getD 0#32).toNat ∧
            (∀ i < u'.toNat, (tmp'[i]?.getD 0#32).toNat < 2 * nv.toNat) ∧
            (∀ q < (vs0.arena[w.toNat + 2]?.getD 0#32).toNat,
              let ol := (vs0.arena[w.toNat + 3 + q]?.getD 0#32).toNat
              ol = unit.toNat ∨ vs0.values[ol]?.getD 0#8 = 0xFF#8 ∨
                ∃ j < u'.toNat, FbLitMap nv.toNat wsort (tmp'[j]?.getD 0#32).toNat ol)) →
          (array (t := i8) h.values vs0.values ⋆ array (t := i32) h.arena vs0.arena ⋆
            array (t := i32) h.tarjan_mark tmk ⋆ array (t := i32) h.tmp_lits tmp' ⋆ Rrest) m' →
          L868 (ab', sat', u', k', ()) m' := by
        intro ab' sat' u' k' tmp' m' htp' hcov' hm'
        have hm'_u : (Eq (h.At hp) ⋆ ArrSet h defUnitArrs
            { vs0 with tmp_lits := tmp', wsort := wsort, tarjan_mark := tmk,
                       glue_used := gu1, scratch_buf := scr1 } ⋆ F hp h ⋆ R) m' := by
          rw [arrSet_carve_unit_work, arrSet_fbWork_unfold, arrSet_unitNonWork_congr_work]
          dsimp only [Rrest] at hm'; framecalc
        apply hL868_raw; rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hab'_t : ab' = true := hc
              subst hab'_t
              refine wp_join_group (ts := [Ty.bool])
                (fun pl m'' => ∃ tmp'' gu'' scr'' : List (BitVec 32),
                  pl.fst = true ∧
                  tmp''.length = h.max_vars.toNat ∧ gu''.length = 64 ∧
                  scr''.length = h.scratch_cap.toNat ∧
                  (∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base,
                    scr''[i]? = scr_init[i]?) ∧
                  KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu''[33]?.getD 0#32)
                    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr'') ∧
                  KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
                    (fbCertP Fg wsort nv.toNat unit.toNat)
                    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr'') ∧
                  KittenTrailSynced
                    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr'') ∧
                  (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr'').lvl = 0#32 ∧
                  (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr'').nv = nv ∧
                  (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr'').nassump =
                    0#32 ∧
                  (Eq (h.At hp) ⋆ ArrSet h defUnitArrs
                    { vs0 with tmp_lits := tmp'', wsort := wsort, tarjan_mark := tmk,
                               glue_used := gu'', scratch_buf := scr'' } ⋆ F hp h ⋆ R) m'')
                ?_ ?_
              · rintro _ ⟨ab'', ⟨⟩⟩ m'' ⟨tmp'', gu'', scr'', hab'', htp'', hgu'', hscr'', hpre'',
                  hhwm'', hk'', hts'', hlvl'', hnv'', hnas'', hm''⟩
                dsimp only at hab''; subst hab''
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hJs3 tmp'' gu'' scr'' m'' htp'' hgu'' hscr'' hpre''
                      hhwm'' hk'' hts'' hlvl'' hnv'' hnas'' hm''
              · intro Js_5 hJs_5
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact ⟨tmp', gu1, scr1, rfl, htp', hgu1, hscr1, hpre1, hhwm1, hk1, hts1,
                        hlvl1, hnv1, hnas1, hm'_u⟩
                  · ftactic =>
                      have hsat_f : sat' = false := hc
                      rcases hcov' rfl hsat_f with ⟨hu_tp, hu_v24, _, hu_bd, hcov_q⟩
                      have hsem : kittenSemEntails (fbCertP Fg wsort nv.toNat unit.toNat)
                          ((tmp'.take u'.toNat).map BitVec.toNat) :=
                        fb_semEntails_large hvals hcl hlg hu_tp hcov_q
                      let vs' : ArrVals :=
                        { vs0 with tmp_lits := tmp', wsort := wsort, tarjan_mark := tmk,
                                   glue_used := gu1, scratch_buf := scr1 }
                      apply wp_call_of_spec; apply hAdd
                      refine ⟨h, fbCertP Fg wsort nv.toNat unit.toNat, vs', R,
                        hb, fb_defArrLensOk_work hlen0 htp' hws htm hgu1 hscr1, hmin, rfl,
                        hk1, hts1, hlvl1, hnas1, hhwm1, hu_tp,
                        Nat.lt_of_le_of_lt (Nat.le_trans hu_v24 hv24_le) (by decide),
                        by rw [hnv1]; exact hu_bd, hsem, hm'_u, ?_⟩
                      intro ok gu' scr' m''
                      dsimp only
                      intro hgu' hscr' hpre_step hhwm' hk' hts' hlvl' hnv' hnas' hm''
                      have hpre' : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base,
                          scr'[i]? = scr_init[i]? := fun i hi => by
                        rw [hpre_step i hi]; exact hpre1 i hi
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact ⟨tmp', gu', scr', rfl, htp', hgu', hscr', hpre', hhwm', hk', hts',
                              hlvl', hnv'.trans hnv1, hnas', hm''⟩
                        · ftactic =>
                            exact hL241 false tmp' gu' scr' m'' htp' hgu' hscr' hpre' hk' hnas' hm''
          · ftactic =>
              exact hL241 ab' tmp' gu1 scr1 m' htp' hgu1 hscr1 hpre1 hk1 hnas1 hm'_u
      clear hL868_raw
      exact fb_phase2_large_wp (L868 := L868) (R := Rrest)
        (nv := nv) (unit := unit) (v24 := v24) (w := w)
        (sz := vs0.arena[((BitVec.setWidth 64 w + 2#64) * 4#64).toNat / 4]'(by
          rw [hw2_idx]; exact hw2_lt))
        hb rfl hvl har htm htp1 hvals hv24 hnv_cv hcl hsz_eq htreg hm_carve
        (fun ab' sat' u' k' tmp' m' htp' hcov' hm' =>
          hL868 ab' sat' u' k' tmp' m' htp'
            (fun ha hs => by
              rcases hcov' ha hs with ⟨h1, h2, h3, h4, h5⟩
              rw [hsz_eq] at h3 h5
              exact ⟨h1, h2, h3, h4, h5⟩) hm')

/-! ## 3. Phase 2 Outer Scan Loop (`@L441`) -/

@[expose] public def fbPhase2Expr (hp valsPtr arPtr tmkPtr tmpPtr scrPtr : BitVec 64)
    (nv unit side_off side_cnt side_mask v24 : BitVec 32)
    (L241 : Cont [i32, Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.group (fun L441 : Tup Cont [[i32, Ty.bool]] =>
    Blocks.cons (fun p22 : Tup Val [i32, Ty.bool] =>
      let j := p22.fst; let all_ok := p22.snd.fst
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var j, Arg.var side_cnt, ()))
        fun p23 =>
      Expr.jnz (Arg.var p23.fst)
        (Expr.jnz (Arg.var all_ok)
          (Expr.group (fun _ : Tup Cont [[Ty.bool]] =>
             Blocks.cons (fun p : Tup Val [Ty.bool] =>
               Expr.let_ (Op.mk (OpCode.add i32) (Arg.var j, Arg.imm 1, ())) fun p24 =>
               Expr.jump L441.fst (Arg.var p24.fst, Arg.var p.fst, ()))
             Blocks.nil)
           fun Js_2 =>
           Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var j, Arg.imm 5, ())) fun p24 =>
           Expr.let_ (Op.mk (OpCode.add i32) (Arg.var side_mask, Arg.var p24.fst, ())) fun p25 =>
           Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p25.fst, ())) fun p26 =>
           Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p26.fst, Arg.imm 4, ())) fun p27 =>
           Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p27.fst, ())) fun p28 =>
           Expr.load i32 (Arg.var p28.fst) fun ld_8 =>
           Expr.let_ (Op.mk (OpCode.and i32) (Arg.var j, Arg.imm 31, ())) fun p29 =>
           Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var ld_8, Arg.var p29.fst, ())) fun p30 =>
           Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p30.fst, Arg.imm 1, ())) fun p31 =>
           Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var p31.fst, Arg.imm 0, ()))
             fun p32 =>
           Expr.jnz (Arg.var p32.fst)
             (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var side_off, Arg.var j, ())) fun p33 =>
              Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p33.fst, ())) fun p34 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p34.fst, Arg.imm 4, ())) fun p35 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p35.fst, ())) fun p36 =>
              Expr.load i32 (Arg.var p36.fst) fun w =>
              Expr.group (fun _ : Tup Cont [[Ty.bool]] =>
                Blocks.cons (fun p : Tup Val [Ty.bool] => Expr.jump Js_2.fst (Arg.var p.fst, ()))
                  Blocks.nil)
              fun Js_3 =>
              Expr.let_ (Op.mk (OpCode.and i32) (Arg.var w, Arg.imm 2147483648, ())) fun p37 =>
              Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool rfl) (Arg.var p37.fst, Arg.imm 0, ()))
                fun p38 =>
              Expr.jnz (Arg.var p38.fst)
                (fbPhase2BinExpr hp valsPtr tmkPtr tmpPtr nv j w all_ok L241 Js_3.fst)
                (fbPhase2LargeBranchExpr hp valsPtr arPtr tmkPtr tmpPtr nv unit v24 j w all_ok
                  L241 Js_3.fst))
             (Expr.jump Js_2.fst (Arg.var all_ok, ())))
          (Expr.jump L241 (Arg.var j, Arg.var all_ok, ())))
        (Expr.jump L241 (Arg.var j, Arg.var all_ok, ())))
      Blocks.nil)
    fun L441 => Expr.jump L441.fst (Arg.imm 0, Arg.imm true, ())

public theorem fb_phase2_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {L241 : Cont [i32, Ty.bool]}
    (hAdd : Γ.Has "kitten_add_clause" (kittenAddClauseUnitSpecWith F))
    {hp : BitVec 64} {h : FullHdr} {Fg : List (List Nat)}
    {vs0 : ArrVals} {tmp0 wsort tmk gu0 scr_init : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {nv unit side_off side_cnt side_mask v24 : BitVec 32}
    (hb : DefHdrBounds h) (hlen0 : DefArrLensOk h defUnitArrs vs0)
    (htp0 : tmp0.length = h.max_vars.toNat) (hws : wsort.length = 2 * h.max_vars.toNat)
    (htm : tmk.length = 2 * h.max_vars.toNat) (hgu0 : gu0.length = 64)
    (hscr0 : scr_init.length = h.scratch_cap.toNat)
    (hvals : DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vs0.values)
    (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hL_base : fidK6Base ≤ (kittenLayoutOfCap h.scratch_cap.toNat).k6Base)
    (hscr_pre : ∀ i < fidK6Base, scr_init[i]? = vs0.scratch_buf[i]?)
    (h8k : m7DefMinCap ≤ h.scratch_cap.toNat)
    (hcnt : side_cnt.toNat ≤ m8NegOff) (hoff : side_off.toNat + side_cnt.toNat ≤ m8PosMask)
    (hmask : side_mask = 1024#32 ∨ side_mask = 1040#32 ∨
      side_mask = 4002#32 ∨ side_mask = 4066#32)
    (hcnt_m7 : (side_mask = 1024#32 ∨ side_mask = 1040#32) → side_cnt.toNat ≤ m7NegOff)
    (hent : ∀ i < side_cnt.toNat,
      DefEntryOk Fg vs0.arena h.cur_vars.toNat unit.toNat
        (vs0.scratch_buf[side_off.toNat + i]?.getD 0#32))
    (hv24 : v24.toNat ≤ h.max_vars.toNat) (hv24_le : v24.toNat ≤ 65535)
    (hnv_cv : nv.toNat ≤ h.cur_vars.toNat) (hmax_pos : 0 < h.max_vars.toNat)
    (htreg : FbTmkReg nv.toNat h.cur_vars.toNat wsort tmk)
    (hhwm0 : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu0[33]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr_init))
    (hkinv0 : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
      (fbCertP Fg wsort nv.toNat unit.toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr_init))
    (hkts0 : KittenTrailSynced
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr_init))
    (hklvl0 : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr_init).lvl = 0#32)
    (hknv0 : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr_init).nv = nv)
    (hknas0 :
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr_init).nassump = 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h defUnitArrs
      { vs0 with tmp_lits := tmp0, wsort := wsort, tarjan_mark := tmk,
                 glue_used := gu0, scratch_buf := scr_init } ⋆ F hp h ⋆ R) m)
    (hL241 : ∀ (j' : BitVec 32) (ab' : Bool) (tmp' gu' scr' : List (BitVec 32)) (m' : Mem 64),
      tmp'.length = h.max_vars.toNat → gu'.length = 64 → scr'.length = h.scratch_cap.toNat →
      (∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr_init[i]?) →
      KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
        (fbCertP Fg wsort nv.toNat unit.toNat)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump = 0#32 →
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs
        { vs0 with tmp_lits := tmp', wsort := wsort, tarjan_mark := tmk,
                   glue_used := gu', scratch_buf := scr' } ⋆ F hp h ⋆ R) m' →
      L241 (j', ab', ()) m') :
    wp Γ Q X (fbPhase2Expr hp h.values h.arena h.tarjan_mark h.tmp_lits h.scratch_buf
      nv unit side_off side_cnt side_mask v24 L241) m := by
  have h8k' : 8192 ≤ h.scratch_cap.toNat := h8k
  have hcnt' : side_cnt.toNat ≤ 2001 := hcnt
  have hoff' : side_off.toNat + side_cnt.toNat ≤ 4002 := hoff
  have hL_base' : 4192 ≤ (kittenLayoutOfCap h.scratch_cap.toNat).k6Base := hL_base
  unfold fbPhase2Expr
  refine wp_loop_inv
    (Inv := fun (pl : Tup Val [i32, Ty.bool]) m1 => ∃ tmp1 gu1 scr1 : List (BitVec 32),
      let j1 := pl.fst
      j1.toNat ≤ side_cnt.toNat ∧
      tmp1.length = h.max_vars.toNat ∧ gu1.length = 64 ∧ scr1.length = h.scratch_cap.toNat ∧
      (∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr1[i]? = scr_init[i]?) ∧
      KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu1[33]?.getD 0#32)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1) ∧
      KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
        (fbCertP Fg wsort nv.toNat unit.toNat)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1) ∧
      KittenTrailSynced (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1) ∧
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1).lvl = 0#32 ∧
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1).nv = nv ∧
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr1).nassump = 0#32 ∧
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs
        { vs0 with tmp_lits := tmp1, wsort := wsort, tarjan_mark := tmk,
                   glue_used := gu1, scratch_buf := scr1 } ⋆ F hp h ⋆ R) m1)
    (μ := fun (pl : Tup Val [i32, Ty.bool]) _ => side_cnt.toNat - pl.fst.toNat) ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨tmp0, gu0, scr_init, Nat.zero_le _, htp0, hgu0, hscr0, fun _ _ => rfl,
          hhwm0, hkinv0, hkts0, hklvl0, hknv0, hknas0, hm⟩
  · rintro J ⟨j1, ab1, ⟨⟩⟩ m1
      ⟨tmp1, gu1, scr1, hj_le, htp1, hgu1, hscr1, hpre1, hhwm1, hk1, hts1, hlvl1, hnv1,
       hnas1, hm1⟩ hcont
    dsimp only at hj_le
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j1.toNat < side_cnt.toNat := by assumption
          have hab_t : ab1 = true := hc
          subst hab_t
          have hj1 : (j1 + 1#32).toNat = j1.toNat + 1 := fb_add1_toNat hj_lt (by omega)
          have hm_idx := fb_mask_widx (j := j1) hmask
            (fun hm => by have := hcnt_m7 hm; unfold m7NegOff at *; omega)
            (by unfold m8NegOff; omega)
          have hm_lt : (side_mask + (j1 >>> 5#32)).toNat < 4192 := hm_idx
          have hscr_m : (BitVec.setWidth 64 (side_mask + (j1 >>> 5#32)) * 4#64).toNat / 4 <
              scr1.length := by
            rw [fb_mul4_div4 _ (by rw [fb_zext32_toNat]; omega), fb_zext32_toNat]; omega
          have hm1_w : (Eq (h.At hp) ⋆ array (t := i8) h.values vs0.values ⋆
              array (t := i32) h.tmp_lits tmp1 ⋆ array (t := i32) h.arena vs0.arena ⋆
              array (t := i32) h.wsort wsort ⋆ array (t := i32) h.tarjan_mark tmk ⋆
              array (t := i32) h.glue_used gu1 ⋆ array (t := i32) h.scratch_buf scr1 ⋆
              ArrSet h fbUnitNonWorkArrs vs0 ⋆ F hp h ⋆ R) m1 := by
            rw [arrSet_carve_unit_work, arrSet_fbWork_unfold, arrSet_unitNonWork_congr_work] at hm1
            simpa only [sep_assoc] using hm1
          refine wp_join_group (ts := [Ty.bool])
            (fun _ m' => ∃ tmp' gu' scr' : List (BitVec 32),
              tmp'.length = h.max_vars.toNat ∧ gu'.length = 64 ∧ scr'.length = h.scratch_cap.toNat ∧
              (∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr_init[i]?) ∧
              KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu'[33]?.getD 0#32)
                (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') ∧
              KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
                (fbCertP Fg wsort nv.toNat unit.toNat)
                (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') ∧
              KittenTrailSynced
                (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') ∧
              (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').lvl = 0#32 ∧
              (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv = nv ∧
              (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump = 0#32 ∧
              (Eq (h.At hp) ⋆ ArrSet h defUnitArrs
                { vs0 with tmp_lits := tmp', wsort := wsort, tarjan_mark := tmk,
                           glue_used := gu', scratch_buf := scr' } ⋆ F hp h ⋆ R) m')
            (fun _ ⟨ab', ⟨⟩⟩ m' ⟨tmp', gu', scr', htp', hgu', hscr', hpre', hhwm', hk', hts',
                hlvl', hnv', hnas', hm'⟩ => by
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    change side_cnt.toNat - (j1 + 1#32).toNat < side_cnt.toNat - j1.toNat
                    rw [hj1]; omega
                · ftactic =>
                    exact ⟨tmp', gu', scr',
                      by change (j1 + 1#32).toNat ≤ side_cnt.toNat; rw [hj1]; omega,
                      htp', hgu', hscr', hpre', hhwm', hk', hts', hlvl', hnv', hnas', hm'⟩)
            ?_
          intro Js_2 hJs_2
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hoff_add : (side_off + j1).toNat = side_off.toNat + j1.toNat := by
                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                have hoff_idx : (BitVec.setWidth 64 (side_off + j1) * 4#64).toNat / 4 =
                    side_off.toNat + j1.toNat := by
                  rw [fb_mul4_div4 _ (by rw [fb_zext32_toNat, hoff_add]; omega),
                    fb_zext32_toNat, hoff_add]
                have hscr_o : side_off.toNat + j1.toNat < scr1.length := by omega
                let w := scr1[side_off.toNat + j1.toNat]'hscr_o
                have hw_eq_scr2 :
                    scr1[(side_off.toNat + j1.toNat) % 2 ^ 32]'(by
                      rw [Nat.mod_eq_of_lt (by omega)]; exact hscr_o) = w := by
                  dsimp only [w]; congr 1
                have hw_eq_scr3 :
                    scr1[(side_off + j1).toNat]'(by rw [hoff_add]; exact hscr_o) = w := by
                  dsimp only [w]; congr 1
                have hw_eq_vs0 : vs0.scratch_buf[side_off.toNat + j1.toNat]?.getD 0#32 = w := by
                  have h0 : scr1[side_off.toNat + j1.toNat]? =
                      scr_init[side_off.toNat + j1.toNat]? := hpre1 _ (by omega)
                  have h1 : scr_init[side_off.toNat + j1.toNat]? =
                      vs0.scratch_buf[side_off.toNat + j1.toNat]? :=
                    hscr_pre _ (by unfold fidK6Base; omega)
                  rw [← h1, ← h0, List.getElem?_eq_getElem hscr_o, Option.getD_some]
                have hent_w : DefEntryOk Fg vs0.arena h.cur_vars.toNat unit.toNat w := by
                  rw [← hw_eq_vs0]; exact hent j1.toNat hj_lt
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_group (ts := [Ty.bool])
                      (fun _ m' => ∃ tmp' gu' scr' : List (BitVec 32),
                        tmp'.length = h.max_vars.toNat ∧ gu'.length = 64 ∧
                        scr'.length = h.scratch_cap.toNat ∧
                        (∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base,
                          scr'[i]? = scr_init[i]?) ∧
                        KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu'[33]?.getD 0#32)
                          (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') ∧
                        KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
                          (fbCertP Fg wsort nv.toNat unit.toNat)
                          (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') ∧
                        KittenTrailSynced
                          (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') ∧
                        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').lvl =
                          0#32 ∧
                        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv =
                          nv ∧
                        (kittenStateOfScratch
                          (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump =
                          0#32 ∧
                        (Eq (h.At hp) ⋆ ArrSet h defUnitArrs
                          { vs0 with tmp_lits := tmp', wsort := wsort, tarjan_mark := tmk,
                                     glue_used := gu', scratch_buf := scr' } ⋆ F hp h ⋆ R) m')
                      (fun _ ⟨ab', ⟨⟩⟩ m' hinv => by
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic => exact hinv)
                      ?_
                    intro Js_3 hJs_3
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hw_bin : (w &&& 0x80000000#32) ≠ 0#32 := by
                            rw [← hw_eq_scr2]; exact hc
                          unfold DefEntryOk GateEntryOk at hent_w
                          rw [ite_eq_left hw_bin, ite_eq_left hw_bin] at hent_w
                          have hsub := fb_phase2_bin_wp (Γ := Γ) (Q := Q) (X := X) (F := F)
                            (L241 := L241) (Js_3 := Js_3) hAdd hb hlen0 htp1 hws htm hgu1 hscr1
                            hmin hmax_pos hnv_cv htreg hent_w.1 hent_w.2 hpre1 hhwm1 hk1 hts1
                            hlvl1 hnv1 hnas1 hm1
                            (fun ab' tmp' gu' scr' m' htp' hgu' hscr' hpre' hk' hnas' hm' =>
                              hL241 j1 ab' tmp' gu' scr' m' htp' hgu' hscr' hpre' hk' hnas' hm')
                            (fun tmp' gu' scr' m' htp' hgu' hscr' hpre' hhwm' hk' hts' hlvl' hnv'
                                hnas' hm' =>
                              hJs_3 (true, ()) m' ⟨tmp', gu', scr', htp', hgu', hscr', hpre',
                                hhwm', hk', hts', hlvl', hnv', hnas', hm'⟩)
                          simpa only [hw_eq_scr3] using hsub
                      · ftactic =>
                          have hw_nbin : ¬ ((w &&& 0x80000000#32) ≠ 0#32) := by
                            rw [← hw_eq_scr2]; exact fun h => h hc
                          unfold DefEntryOk GateEntryOk at hent_w
                          rw [ite_eq_right hw_nbin, ite_eq_right hw_nbin] at hent_w
                          have hsub := fb_phase2_large_branch_wp (Γ := Γ) (Q := Q) (X := X)
                            (F := F) (L241 := L241) (Js_3 := Js_3) hAdd hb hlen0 htp1 hws htm
                            hgu1 hscr1 hvals hmin hv24 hv24_le hnv_cv htreg hent_w.1 hent_w.2
                            hpre1 hhwm1 hk1 hts1 hlvl1 hnv1 hnas1 hm1
                            (fun ab' tmp' gu' scr' m' htp' hgu' hscr' hpre' hk' hnas' hm' =>
                              hL241 j1 ab' tmp' gu' scr' m' htp' hgu' hscr' hpre' hk' hnas' hm')
                            (fun tmp' gu' scr' m' htp' hgu' hscr' hpre' hhwm' hk' hts' hlvl' hnv'
                                hnas' hm' =>
                              hJs_3 (true, ()) m' ⟨tmp', gu', scr', htp', hgu', hscr', hpre',
                                hhwm', hk', hts', hlvl', hnv', hnas', hm'⟩)
                          simpa only [hw_eq_scr3] using hsub
            · ftactic =>
                exact ⟨tmp1, gu1, scr1, htp1, hgu1, hscr1, hpre1, hhwm1, hk1, hts1,
                  hlvl1, hnv1, hnas1, hm1⟩
      · ftactic =>
          exact hL241 j1 ab1 tmp1 gu1 scr1 m1 htp1 hgu1 hscr1 hpre1 hk1 hnas1 hm1
      · ftactic =>
          exact hL241 j1 ab1 tmp1 gu1 scr1 m1 htp1 hgu1 hscr1 hpre1 hk1 hnas1 hm1

/-! ## 4. Solve & Clear Tail (`@L241`) -/

@[expose] public def fbTailExpr (hp valsPtr wsortPtr tmkPtr : BitVec 64)
    (nv unit : BitVec 32) (all_ok : Bool) : Expr Val Cont [Ty.bool] :=
  fbTmkClearExpr wsortPtr tmkPtr nv
    (Expr.jnz (Arg.imm all_ok)
      (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm (t := i32) 1000000, ())) fun p25 =>
       Expr.call (as := [i64, i64]) (bs := [i64]) "kitten_solve" (Arg.var hp, Arg.var p25.fst, ())
         fun r =>
         Expr.let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (Arg.var r.fst, Arg.imm 20, ()))
           fun p27 =>
         Expr.jnz (Arg.var p27.fst)
           (Expr.ret (Arg.imm (t := Ty.bool) false, ()))
           (fbUnitCommitExpr hp valsPtr unit))
      (Expr.ret (Arg.imm (t := Ty.bool) false, ())))

public theorem fb_tail_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hOps : FbFrameOps F)
    (hSolve : Γ.Has "kitten_solve" (kittenSolveUnitSpecWith F))
    (hAssign : Γ.Has "kissat_assign_at_level" (fbAssignUnitSpecWith F))
    {hp : BitVec 64} {h0 : FullHdr} {Fg : List (List Nat)}
    {vs0 : ArrVals} {tmp wsort tmk gu scr : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {nv unit : BitVec 32} {all_ok : Bool}
    (hb0 : DefHdrBounds h0) (hlen0 : DefArrLensOk h0 defUnitArrs vs0)
    (hvals0 : DefValsOk Fg h0.cur_vars.toNat h0.trail_end.toNat vs0.values)
    (htp : tmp.length = h0.max_vars.toNat) (hws : wsort.length = 2 * h0.max_vars.toNat)
    (htm : tmk.length = 2 * h0.max_vars.toNat) (hgu : gu.length = 64)
    (hscr : scr.length = h0.scratch_cap.toNat)
    (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hL_base : fidK6Base ≤ (kittenLayoutOfCap h0.scratch_cap.toNat).k6Base)
    (hscr_pre : ∀ i < fidK6Base, scr[i]? = vs0.scratch_buf[i]?)
    (hunit : unit.toNat < 2 * h0.cur_vars.toNat) (hnv_cv : nv.toNat ≤ h0.cur_vars.toNat)
    (htreg : FbTmkReg nv.toNat h0.cur_vars.toNat wsort tmk)
    (hkinv : KittenInv (kittenLayoutOfCap h0.scratch_cap.toNat)
      (fbCertP Fg wsort nv.toNat unit.toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) scr))
    (hknas : (kittenStateOfScratch (kittenLayoutOfCap h0.scratch_cap.toNat) scr).nassump = 0#32)
    (hm : (Eq (h0.At hp) ⋆ ArrSet h0 defUnitArrs
      { vs0 with tmp_lits := tmp, wsort := wsort, tarjan_mark := tmk,
                 glue_used := gu, scratch_buf := scr } ⋆ F hp h0 ⋆ R) m)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DefUnitExt Fg false (h0, vs0) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat →
      (∀ i < fidK6Base, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (fbTailExpr hp h0.values h0.wsort h0.tarjan_mark nv unit all_ok) m := by
  let Rclr : Mem 64 → Prop :=
    Eq (h0.At hp) ⋆ array (t := i8) h0.values vs0.values ⋆ array (t := i32) h0.tmp_lits tmp ⋆
    array (t := i32) h0.arena vs0.arena ⋆ array (t := i32) h0.glue_used gu ⋆
    array (t := i32) h0.scratch_buf scr ⋆ ArrSet h0 fbUnitNonWorkArrs vs0 ⋆ F hp h0 ⋆ R
  have hm_clr0 : (array (t := i32) h0.wsort wsort ⋆ array (t := i32) h0.tarjan_mark tmk ⋆
      Rclr) m := by
    rw [arrSet_carve_unit_work, arrSet_fbWork_unfold, arrSet_unitNonWork_congr_work] at hm
    dsimp only [Rclr]; framecalc
  unfold fbTailExpr
  refine fb_tmk_clear_wp hb0.cur_vars_le hb0.max_vars_lt hws htm hnv_cv htreg hm_clr0 ?_
  intro tmk' m_clr htm' htmk0 hm_clr
  let vs_clr : ArrVals :=
    { vs0 with tmp_lits := tmp, wsort := wsort, tarjan_mark := tmk',
               glue_used := gu, scratch_buf := scr }
  have hm_clr_u : (Eq (h0.At hp) ⋆ ArrSet h0 defUnitArrs vs_clr ⋆ F hp h0 ⋆ R) m_clr := by
    rw [arrSet_carve_unit_work, arrSet_fbWork_unfold, arrSet_unitNonWork_congr_work]
    dsimp only [Rclr] at hm_clr; framecalc
  have hlen_clr : DefArrLensOk h0 defUnitArrs vs_clr :=
    fb_defArrLensOk_work hlen0 htp hws htm' hgu hscr
  cases all_ok with
  | false =>
    sym =>
      fsteps_nogrp
      ftactic =>
        have hstep : DefUnitStep Fg false (h0, vs0) (h0.set_fuel h0.fuel, vs_clr) :=
          fb_defUnitStep_work (Nat.le_refl _) htp hws htm' hgu hscr
        have hfuel_id : h0.set_fuel h0.fuel = h0 := by
          cases h0; rfl
        rw [hfuel_id] at hstep
        exact hQ false h0 vs_clr m_clr (DefUnitExt.tail (DefUnitExt.refl _) hstep)
          htmk0 hscr_pre hm_clr_u
  | true =>
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hSolve
        refine ⟨h0, fbCertP Fg wsort nv.toNat unit.toNat, vs_clr, R,
          hb0, hlen_clr, hmin, hkinv, hknas, hm_clr_u, ?_⟩
        intro r fuel' scr' m'
        dsimp only
        intro hscr' hfuel hpre_step hunsat hm'
        let h_sol := h0.set_fuel fuel'
        let vs_sol : ArrVals := { vs_clr with scratch_buf := scr' }
        have hpre_sol : ∀ i < fidK6Base, vs_sol.scratch_buf[i]? = vs0.scratch_buf[i]? :=
          fun i hi => by
            dsimp only [vs_sol]
            rw [hpre_step i (Nat.lt_of_lt_of_le hi hL_base)]
            exact hscr_pre i hi
        have hext_sol : DefUnitExt Fg false (h0, vs0) (h_sol, vs_sol) :=
          DefUnitExt.tail (DefUnitExt.refl _)
            (fb_defUnitStep_work hfuel htp hws htm' hgu hscr')
        rw [wp_let]
        simp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits]
        rw [wp_jnz]
        simp only [Arg.val]
        constructor
        · intro _
          sym =>
            fsteps_nogrp
            ftactic => exact hQ false h_sol vs_sol m' hext_sol htmk0 hpre_sol hm'
        · intro hne
          have hr : r = 20#64 := by
            by_cases h : r = 20#64
            · exact h
            · exfalso
              have hdec : decide (r ≠ 20#64) = true := decide_eq_true h
              change decide (r ≠ 20#64) = false at hne
              rw [hdec] at hne; exact Bool.noConfusion hne
          have hent_u := fb_P_unsat_entails_unit (hunsat hr)
          have hlen_sol : DefArrLensOk h_sol defUnitArrs vs_sol :=
            fb_defArrLensOk_work hlen0 htp hws htm' hgu hscr'
          exact fb_unit_commit_wp (h0 := h0) (vs0 := vs0) (h1 := h_sol) (vs1 := vs_sol)
            hOps hAssign (fb_defHdrBounds_set_fuel hb0 fuel') hlen_sol hvals0 hext_sol
            htmk0 hpre_sol hunit hent_u hm' hQ

end LeanQbe.T.Examples.Kissat.Proofs.Definition
