/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc Binary Branch & Variable Registration Helpers
(`Proofs.Definition.FcExtractBin`)

Witness-free FrameCalc WP proofs for `tarjan_mark`/`wsort` variable registration and the binary
occurrence branch of `kissat_def_kitten_extract_and_solve`:
1. `fc_tmk_reg_wp`: shared `tarjan_mark` / `wsort` variable registration block.
2. `fc_bin_emit_wp` & `fc_bin_branch_wp`: binary occurrence entry branch (`PW_BIN_FLAG`).

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. C0 Expression Abbreviations -/

public noncomputable abbrev fcTmkRegExpr (hp expPtr tmkPtr : BitVec 64)
    (mv_s nv lv : BitVec 32) (abort_in : Bool)
    (K_abort : Expr Val Cont [i64])
    (K_ok : Cont [i32, Ty.bool]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var lv, ())) fun p_20 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_20.fst, Arg.imm 4, ())) fun p_21 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var p_21.fst, ())) fun p_22 =>
  Expr.load i32 (Arg.var p_22.fst) fun ld =>
  Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p_23 =>
  Expr.jnz (Arg.var p_23.fst)
    (Expr.let_ (Op.mk (OpCode.cmp .uge i32 .bool rfl) (Arg.var nv, Arg.var mv_s, ())) fun p_24 =>
    Expr.jnz (Arg.var p_24.fst) K_abort
      (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var nv, ())) fun p_25 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 776, ())) fun p_26 =>
      Expr.load i64 (Arg.var p_26.fst) fun ld_1 =>
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p_27 =>
      Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var ld_1, Arg.var p_27.fst, ())) fun p_28 =>
      Expr.let_ (Op.mk (OpCode.cmp .uge i64 .bool rfl) (Arg.var p_25.fst, Arg.var p_28.fst, ()))
        fun p_29 =>
      Expr.jnz (Arg.var p_29.fst) K_abort
        (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var nv, ())) fun p_30 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_30.fst, Arg.imm 4, ())) fun p_31 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var expPtr, Arg.var p_31.fst, ())) fun p_32 =>
        Expr.store (t := i32) (Arg.var lv) (Arg.var p_32.fst)
          (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var nv, Arg.imm 1, ())) fun p_33 =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var lv, ())) fun p_34 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_34.fst, Arg.imm 4, ())) fun p_35 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var p_35.fst, ())) fun p_36 =>
          Expr.store (t := i32) (Arg.var p_33.fst) (Arg.var p_36.fst)
            (Expr.jump K_ok (Arg.var p_33.fst, Arg.var abort_in, ()))))))
    (Expr.jump K_ok (Arg.var nv, Arg.var abort_in, ()))

public noncomputable abbrev fcBinEmitExpr (tmkPtr scrPtr : BitVec 64)
    (mv2 acap_s o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32)
    (nc alen n_units triv_unit eid j1 v708 v920 nv' : BitVec 32) (ab' : Bool)
    (K284 : Cont [i32, i32, i32, i32, i32, Ty.bool, i32])
    (K506 : Cont [i32, i32, i32, i32, i32, Ty.bool]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.cmp .uge i32 .bool rfl) (Arg.var nc, Arg.var mv2, ())) fun p_20 =>
  Expr.jnz (Arg.var p_20.fst)
    (Expr.jump K284 (Arg.var nv', Arg.var nc, Arg.var alen, Arg.var n_units,
      Arg.var triv_unit, Arg.imm true, Arg.var j1, ()))
    (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var alen, Arg.imm 1, ())) fun p_21 =>
    Expr.let_ (Op.mk (OpCode.cmp .ugt i32 .bool rfl) (Arg.var p_21.fst, Arg.var acap_s, ()))
      fun p_22 =>
    Expr.jnz (Arg.var p_22.fst)
      (Expr.jump K284 (Arg.var nv', Arg.var nc, Arg.var alen, Arg.var n_units,
        Arg.var triv_unit, Arg.imm true, Arg.var j1, ()))
      (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_arena, Arg.var alen, ())) fun p_23 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_23.fst, ())) fun p_24 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_24.fst, Arg.imm 4, ())) fun p_25 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_25.fst, ())) fun p_26 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var v920, ())) fun p_27 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_27.fst, Arg.imm 4, ())) fun p_28 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmkPtr, Arg.var p_28.fst, ())) fun p_29 =>
      Expr.load i32 (Arg.var p_29.fst) fun ld =>
      Expr.let_ (Op.mk (OpCode.sub i32) (Arg.var ld, Arg.imm 1, ())) fun p_30 =>
      Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var p_30.fst, Arg.imm 1, ())) fun p_31 =>
      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var v708, Arg.imm 1, ())) fun p_32 =>
      Expr.let_ (Op.mk (OpCode.or i32) (Arg.var p_31.fst, Arg.var p_32.fst, ())) fun p_33 =>
      Expr.store (t := i32) (Arg.var p_33.fst) (Arg.var p_26.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_off, Arg.var nc, ())) fun p_34 =>
        Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_34.fst, ())) fun p_35 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_35.fst, Arg.imm 4, ())) fun p_36 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_36.fst, ())) fun p_37 =>
        Expr.store (t := i32) (Arg.var alen) (Arg.var p_37.fst)
          (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_meta, Arg.var nc, ())) fun p_38 =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_38.fst, ())) fun p_39 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_39.fst, Arg.imm 4, ())) fun p_40 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_40.fst, ())) fun p_41 =>
          Expr.store (t := i32) (Arg.imm 1) (Arg.var p_41.fst)
            (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_aux, Arg.var nc, ())) fun p_42 =>
            Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_42.fst, ())) fun p_43 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_43.fst, Arg.imm 4, ())) fun p_44 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_44.fst, ())) fun p_45 =>
            Expr.store (t := i32) (Arg.var eid) (Arg.var p_45.fst)
              (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_cl_units, Arg.var n_units, ()))
                fun p_46 =>
              Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_46.fst, ())) fun p_47 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_47.fst, Arg.imm 4, ())) fun p_48 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p_48.fst, ())) fun p_49 =>
              Expr.store (t := i32) (Arg.var nc) (Arg.var p_49.fst)
                (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var n_units, Arg.imm 1, ())) fun p_50 =>
                Expr.let_ (Op.mk (OpCode.add i32) (Arg.var nc, Arg.imm 1, ())) fun p_51 =>
                Expr.let_ (Op.mk (OpCode.add i32) (Arg.var alen, Arg.imm 1, ())) fun p_52 =>
                Expr.jump K506 (Arg.var nv', Arg.var p_51.fst, Arg.var p_52.fst,
                  Arg.var p_50.fst, Arg.var triv_unit, Arg.var ab', ()))))))))

public noncomputable abbrev fcBinBranchExpr (hp expPtr tmkPtr scrPtr : BitVec 64)
    (mv_s mv2 acap_s o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32)
    (nv nc alen n_units triv_unit : BitVec 32) (abort_in : Bool)
    (eid j1 w : BitVec 32)
    (K284 : Cont [i32, i32, i32, i32, i32, Ty.bool, i32])
    (K506 : Cont [i32, i32, i32, i32, i32, Ty.bool]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var w, Arg.imm 2147483647, ())) fun v708 =>
  Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var v708.fst, Arg.imm 1, ())) fun v920 =>
  Expr.group (fun _ : Tup Cont [[i32, Ty.bool]] =>
    Blocks.cons (fun p921 : Tup Val [i32, Ty.bool] =>
      fcBinEmitExpr tmkPtr scrPtr mv2 acap_s o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena
        nc alen n_units triv_unit eid j1 v708.fst v920.fst p921.fst p921.snd.fst
        K284 K506)
    Blocks.nil)
  fun Js_921 =>
  fcTmkRegExpr hp expPtr tmkPtr mv_s nv v920.fst abort_in
    (Expr.jump K284 (Arg.var nv, Arg.var nc, Arg.var alen, Arg.var n_units,
      Arg.var triv_unit, Arg.imm true, Arg.var j1, ()))
    Js_921.fst


/-! ## 2. Sub-Step WP Lemmas -/

public theorem fc_idx32_div4 (x : BitVec 32) (hx : x.toNat < 2 ^ 30) :
    (BitVec.setWidth 64 x * 4#64).toNat / 4 = x.toNat := by
  rw [fc_mul4_div4 _ (by rw [fc_zext32_toNat]; omega), fc_zext32_toNat]

public theorem fc_tmk_reg_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {K_abort : Expr Val Cont [i64]} {K_ok : Cont [i32, Ty.bool]}
    {hp : BitVec 64} {h : FullHdr} {exp tmk : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {mv_s nv lv : BitVec 32} {abort_in : Bool}
    (hb : DefHdrBounds h) (hexp : exp.length = 2 * h.max_vars.toNat)
    (htmk : tmk.length = 2 * h.max_vars.toNat) (hmv_hi : mv_s.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv_s.toNat) (hnv_cv : nv.toNat ≤ 2 * h.cur_vars.toNat)
    (hlv : lv.toNat < h.cur_vars.toNat)
    (htreg : FcTmkReg nv.toNat h.cur_vars.toNat exp tmk)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.wsort exp ⋆
      array (t := i32) h.tarjan_mark tmk ⋆ R) m)
    (hAbort : wp Γ Q X K_abort m)
    (hOk : ∀ (nv' : BitVec 32) (exp' tmk' : List (BitVec 32)) (m' : Mem 64),
      exp'.length = 2 * h.max_vars.toNat → tmk'.length = 2 * h.max_vars.toNat →
      nv.toNat ≤ nv'.toNat →
      nv'.toNat ≤ mv_s.toNat → nv'.toNat ≤ 2 * h.cur_vars.toNat →
      (∀ k < nv.toNat, exp'[k]? = exp[k]?) →
      tmk'[lv.toNat]?.getD 0#32 ≠ 0#32 →
      FcTmkReg nv'.toNat h.cur_vars.toNat exp' tmk' →
      (Eq (h.At hp) ⋆ array (t := i32) h.wsort exp' ⋆
        array (t := i32) h.tarjan_mark tmk' ⋆ R) m' →
      K_ok (nv', abort_in, ()) m') :
    wp Γ Q X (fcTmkRegExpr hp h.wsort h.tarjan_mark mv_s nv lv abort_in K_abort K_ok) m := by
  have hcur_le := hb.cur_vars_le
  have hmv_lt : h.max_vars.toNat < 2 * Ref.dimacsBound := hb.max_vars_lt
  have hdb : Ref.dimacsBound = 2 ^ 28 := rfl
  have hlv_lt : lv.toNat < tmk.length := by omega
  have hi_lv : (BitVec.setWidth 64 lv * 4#64).toNat / 4 = lv.toNat := fc_idx32_div4 lv (by omega)
  sym =>
    fsteps_nogrp
    · ftactic => exact hAbort
    · ftactic => exact hAbort
    · ftactic =>
        have hnv_lt_mv : nv.toNat < mv_s.toNat := by omega
        have hnv_lt_cv : nv.toNat < 2 * h.cur_vars.toNat := by
          have hnot : ¬ (h.cur_vars <<< (1 : BitVec 64)).toNat ≤ nv.toNat % 2 ^ 64 := by assumption
          grind
        have hnv_exp : nv.toNat < exp.length := by omega
        have hnv1 : (nv + 1#32).toNat = nv.toNat + 1 := fc_add1_toNat hnv_lt_mv (by omega)
        have ht0 : tmk[lv.toNat]?.getD 0#32 = 0#32 := by
          have hz : tmk[lv.toNat] = 0#32 := by assumption
          rw [List.getElem?_eq_getElem hlv_lt, Option.getD_some]; exact hz
        refine hOk (nv + 1#32) _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp only [sep_assoc]; assumption)
        · omega
        · omega
        · change nv.toNat ≤ (nv + 1#32).toNat; rw [hnv1]; omega
        · change (nv + 1#32).toNat ≤ mv_s.toNat; rw [hnv1]; omega
        · change (nv + 1#32).toNat ≤ 2 * h.cur_vars.toNat; rw [hnv1]; omega
        · intro k hk; subst_vars
          rw [List.getElem?_set_ne (by grind)]
        · subst_vars
          rw [List.getElem?_set_self hlv_lt, Option.getD_some]
          intro hzero
          have := congrArg BitVec.toNat hzero
          rw [hnv1, show (0#32 : BitVec 32).toNat = 0 from rfl] at this; omega
        · subst_vars
          have hreg' := fc_tmkReg_step htreg hnv_lt_cv hlv ht0 hnv_exp hlv_lt (by omega)
          exact fc_tmkReg_congr hreg' hnv1.symm (by grind) (by grind)
    · ftactic =>
        have hnz : tmk[lv.toNat]?.getD 0#32 ≠ 0#32 := by
          have hne : tmk[lv.toNat] ≠ 0#32 := by assumption
          rw [List.getElem?_eq_getElem hlv_lt, Option.getD_some]; exact hne
        exact hOk nv exp tmk m hexp htmk (Nat.le_refl _) hnv_le hnv_cv (fun _ _ => rfl) hnz htreg hm

public theorem fc_loc_lit_toNat {tv l : BitVec 32} {j nv : Nat}
    (htv : tv.toNat = j + 1) (hj : j < nv) (hnv : nv ≤ 8192) :
    let kl := ((tv - 1#32) <<< (1 : Nat)) ||| (l &&& 1#32)
    kl.toNat = 2 * j + l.toNat % 2 ∧ kl.toNat < 2 * nv := by
  have hsub : (tv - 1#32).toNat = j := by grind
  have hsh : ((tv - 1#32) <<< (1 : Nat)).toNat = 2 * j := by
    have := fc_shl_bv32 (k := 1) (x := tv - 1#32) (by decide) (by omega)
    rw [hsub] at this; omega
  have hand : (l &&& 1#32).toNat = l.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hor : (2 * j) ||| (l.toNat % 2) = 2 * j + l.toNat % 2 := by
    simpa [Nat.mul_comm] using
      (Nat.two_pow_add_eq_or_of_lt (i := 1) (by omega : l.toNat % 2 < 2 ^ 1) j).symm
  refine ⟨?_, ?_⟩
  · change (((tv - 1#32) <<< (1 : Nat)) ||| (l &&& 1#32)).toNat = 2 * j + l.toNat % 2
    rw [BitVec.toNat_or, hsh, hand, hor]
  · change (((tv - 1#32) <<< (1 : Nat)) ||| (l &&& 1#32)).toNat < 2 * nv
    rw [BitVec.toNat_or, hsh, hand, hor]; omega

private theorem fc_bin_emit_sem_ok {ar exp scr scr0 : List (BitVec 32)}
    {v_var np nn mv_n nv_n nc_n al_n nu_n j : Nat}
    {nc alen eid v708 kl : BitVec 32} {p_ar p_of p_mt p_ax p_un : Nat}
    (hmv_lo : 256 ≤ mv_n) (hnc_lt : nc_n < 2 * mv_n) (hnu_le : nu_n ≤ nc_n)
    (hcap_ar : 4224 + 47 * mv_n + al_n < scr.length)
    (hp_ar : p_ar = 4224 + 47 * mv_n + al_n) (hp_of : p_of = 4224 + 29 * mv_n + nc_n)
    (hp_mt : p_mt = 4224 + 33 * mv_n + nc_n) (hp_ax : p_ax = 4224 + 37 * mv_n + nc_n)
    (hp_un : p_un = 4224 + 41 * mv_n + nu_n)
    (hnc_eq : nc.toNat = nc_n) (hal_eq : alen.toNat = al_n)
    (heid_sem :
      let side := eid.toNat / 2048
      let idx := eid.toNat % 2048
      (side = 0 ∨ side = 1) ∧ (side = 0 → idx < np) ∧ (side = 1 → idx < nn) ∧
      let w := scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32
      (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32) = v708)
    (hkl_eq : kl.toNat = 2 * j + v708.toNat % 2) (hkl_lt : kl.toNat < 2 * nv_n)
    (hj_exp : (exp[j]?.getD 0#32).toNat = v708.toNat / 2)
    (hcls : FcClsOk mv_n nc_n al_n nu_n scr)
    (hsem : FcSemClsOk ar scr0 v_var np nn mv_n nv_n nc_n nu_n exp scr) :
    let scr' := ((((scr.set p_ar kl).set p_of alen).set p_mt 1#32).set p_ax eid).set p_un nc
    FcSemClsOk ar scr0 v_var np nn mv_n nv_n (nc_n + 1) (nu_n + 1) exp scr' := by
  subst hp_ar hp_of hp_mt hp_ax hp_un
  let scr' := ((((scr.set (4224 + 47 * mv_n + al_n) kl).set
    (4224 + 29 * mv_n + nc_n) alen).set
    (4224 + 33 * mv_n + nc_n) 1#32).set
    (4224 + 37 * mv_n + nc_n) eid).set
    (4224 + 41 * mv_n + nu_n) nc
  have hset_ne : ∀ idx, idx ≠ 4224 + 41 * mv_n + nu_n → idx ≠ 4224 + 37 * mv_n + nc_n →
      idx ≠ 4224 + 33 * mv_n + nc_n → idx ≠ 4224 + 29 * mv_n + nc_n →
      idx ≠ 4224 + 47 * mv_n + al_n → scr'[idx]? = scr[idx]? := by
    intro idx h1 h2 h3 h4 h5; dsimp only [scr']
    rw [List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm h2),
      List.getElem?_set_ne (Ne.symm h3), List.getElem?_set_ne (Ne.symm h4),
      List.getElem?_set_ne (Ne.symm h5)]
  have hget_of_nc : scr'[4224 + 29 * mv_n + nc_n]? = some alen := by
    dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]
  have hget_mt_nc : scr'[4224 + 33 * mv_n + nc_n]? = some 1#32 := by
    dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp; omega)]
  have hget_ax_nc : scr'[4224 + 37 * mv_n + nc_n]? = some eid := by
    dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]
  have hget_ar_al : scr'[4224 + 47 * mv_n + al_n]? = some kl := by
    dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self hcap_ar]
  have hget_un_nu : scr'[4224 + 41 * mv_n + nu_n]? = some nc := by
    dsimp only [scr']; rw [List.getElem?_set_self (by simp; omega)]
  refine ⟨fun cid hcid => ?_, fun c1 c2 h12 h2 => ?_, fun ui hui => ?_⟩
  · by_cases hcur : cid < nc_n
    · have hc0 := hcls.2.1 cid hcur
      have hs0 := hsem.1 cid hcur
      dsimp only at hc0 hs0 ⊢
      rw [hset_ne _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hset_ne _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hset_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      refine ⟨fun k hk => ?_, hs0.2.1, hs0.2.2.1, hs0.2.2.2.1, ?_⟩
      · rw [hset_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hs0.1 k hk
      · let ec := (scr[4224 + 37 * mv_n + cid]?.getD 0#32).toNat
        by_cases hb : (scr0[if ec / 2048 = 0 then ec % 2048
            else m8NegOff + ec % 2048]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32
        · have hmb := hs0.2.2.2.2; rw [ite_eq_left hb] at hmb; rw [ite_eq_left hb]
          refine ⟨hmb.1, ?_⟩
          have hsz1 := hmb.1
          rw [hset_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)]
          exact hmb.2
        · have hmb := hs0.2.2.2.2; rw [ite_eq_right hb] at hmb; rw [ite_eq_right hb]
          intro l hl
          rcases hmb l hl with rfl | ⟨k, hk, hval⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨k, hk, ?_⟩
            rw [hset_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)]
            exact hval
    · have heq : cid = nc_n := by omega
      subst heq
      dsimp only
      rw [hget_of_nc, hget_mt_nc, hget_ax_nc,
        Option.getD_some, Option.getD_some, Option.getD_some, hal_eq]
      have hsz1 : (1#32 &&& 65535#32).toNat = 1 := rfl
      refine ⟨fun k hk => ?_, heid_sem.1, heid_sem.2.1, heid_sem.2.2.1, ?_⟩
      · have hk0 : k = 0 := by omega
        subst hk0; rw [Nat.add_zero, hget_ar_al, Option.getD_some]; exact hkl_lt
      · rw [ite_eq_left heid_sem.2.2.2.1]
        refine ⟨hsz1, ?_⟩
        rw [hget_ar_al, Option.getD_some, heid_sem.2.2.2.2]
        have hkl_div : kl.toNat / 2 = j := by omega
        have hkl_mod : kl.toNat % 2 = v708.toNat % 2 := by omega
        rw [hkl_div, hkl_mod, hj_exp]; omega
  · rw [hset_ne (4224 + 29 * mv_n + c1) (by omega) (by omega) (by omega) (by omega) (by omega),
      hset_ne (4224 + 33 * mv_n + c1) (by omega) (by omega) (by omega) (by omega) (by omega)]
    by_cases hc2 : c2 < nc_n
    · rw [hset_ne (4224 + 29 * mv_n + c2) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hsem.2.1 c1 c2 h12 hc2
    · have heq : c2 = nc_n := by omega
      subst heq; rw [hget_of_nc, Option.getD_some, hal_eq]
      exact (hcls.2.1 c1 (by omega)).1
  · by_cases hu : ui < nu_n
    · rw [hset_ne (4224 + 41 * mv_n + ui) (by omega) (by omega) (by omega) (by omega) (by omega)]
      obtain ⟨hlt, hsz⟩ := hsem.2.2 ui hu
      dsimp only at hlt hsz ⊢
      refine ⟨by omega, ?_⟩
      rw [hset_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hsz
    · have heq : ui = nu_n := by omega
      subst heq; dsimp only
      rw [hget_un_nu, Option.getD_some, hnc_eq, hget_mt_nc, Option.getD_some]
      exact ⟨by omega, rfl⟩

private theorem fc_bin_emit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {K284 : Cont [i32, i32, i32, i32, i32, Ty.bool, i32]}
    {K506 : Cont [i32, i32, i32, i32, i32, Ty.bool]}
    {tmkPtr scrPtr : BitVec 64} {ar exp tmk scr scr0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {v_var np nn : Nat}
    {mv_s mv2 acap_s o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32}
    {nc alen n_units triv_unit eid j1 v708 v920 nv' : BitVec 32} {ab' : Bool}
    (hmv_lo : 256 ≤ mv_s.toNat) (hmv_hi : mv_s.toNat ≤ 8192)
    (hmv2 : mv2.toNat = 2 * mv_s.toNat) (hnv'_le : nv'.toNat ≤ mv_s.toNat)
    (hcap : 4224 + 47 * mv_s.toNat + acap_s.toNat ≤ scr.length)
    (hscr_lt : scr.length < 2 ^ 30)
    (hoff_off : o_cl_off = 4224#32 + 29#32 * mv_s)
    (hoff_meta : o_cl_meta = 4224#32 + 33#32 * mv_s)
    (hoff_aux : o_cl_aux = 4224#32 + 37#32 * mv_s)
    (hoff_units : o_cl_units = 4224#32 + 41#32 * mv_s)
    (hoff_ar : o_arena = 4224#32 + 47#32 * mv_s)
    (hal_le : alen.toNat ≤ acap_s.toNat)
    (hnu_le : n_units.toNat ≤ nc.toNat)
    (htriv : FcTrivOk ar scr0 v_var np nn triv_unit)
    (heid : eid.toNat < 4096 ∧ (eid &&& 2047#32).toNat < 2001)
    (heid_sem :
      let side := eid.toNat / 2048
      let idx := eid.toNat % 2048
      (side = 0 ∨ side = 1) ∧ (side = 0 → idx < np) ∧ (side = 1 → idx < nn) ∧
      let w := scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32
      (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32) = v708)
    (hv920_eq : v920 = v708 >>> 1#32)
    (hv920 : v920.toNat < tmk.length)
    (hlv_map : ∃ j < nv'.toNat,
      (exp[j]?.getD 0#32).toNat = v920.toNat ∧
      (tmk[v920.toNat]?.getD 0#32).toNat = j + 1)
    (hcls : FcClsOk mv_s.toNat nc.toNat alen.toNat n_units.toNat scr)
    (hsem : FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv'.toNat nc.toNat n_units.toNat exp scr)
    (hpre0 : ∀ i < m8PosMask, scr[i]? = scr0[i]?)
    (hpre1 : ∀ i, 4132 ≤ i → i < fidK6Base → scr[i]? = scr0[i]?)
    (hm : (array (t := i32) tmkPtr tmk ⋆ array (t := i32) scrPtr scr ⋆ R) m)
    (hK284 : ∀ (triv'' : BitVec 32) (ab'' : Bool),
      FcTrivOk ar scr0 v_var np nn triv'' →
      K284 (nv', nc, alen, n_units, triv'', ab'', j1, ()) m)
    (hK506 : ∀ (nc'' alen'' n_units'' : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
      scr'.length = scr.length →
      nc''.toNat ≤ 2 * mv_s.toNat → alen''.toNat ≤ acap_s.toNat → n_units''.toNat ≤ nc''.toNat →
      FcClsOk mv_s.toNat nc''.toNat alen''.toNat n_units''.toNat scr' →
      FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv'.toNat nc''.toNat n_units''.toNat exp scr' →
      (∀ i < m8PosMask, scr'[i]? = scr0[i]?) →
      (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = scr0[i]?) →
      (array (t := i32) tmkPtr tmk ⋆ array (t := i32) scrPtr scr' ⋆ R) m' →
      K506 (nv', nc'', alen'', n_units'', triv_unit, ab', ()) m') :
    wp Γ Q X (fcBinEmitExpr tmkPtr scrPtr mv2 acap_s o_cl_off o_cl_meta o_cl_aux o_cl_units
      o_arena nc alen n_units triv_unit eid j1 v708 v920 nv' ab' K284 K506) m := by
  have h29 : o_cl_off.toNat = 4224 + 29 * mv_s.toNat := by
    rw [hoff_off]; exact fc_off_mul hmv_hi (by decide)
  have h33 : o_cl_meta.toNat = 4224 + 33 * mv_s.toNat := by
    rw [hoff_meta]; exact fc_off_mul hmv_hi (by decide)
  have h37 : o_cl_aux.toNat = 4224 + 37 * mv_s.toNat := by
    rw [hoff_aux]; exact fc_off_mul hmv_hi (by decide)
  have h41 : o_cl_units.toNat = 4224 + 41 * mv_s.toNat := by
    rw [hoff_units]; exact fc_off_mul hmv_hi (by decide)
  have h47 : o_arena.toNat = 4224 + 47 * mv_s.toNat := by
    rw [hoff_ar]; exact fc_off_mul hmv_hi (by decide)
  have hv920_nat : v920.toNat = v708.toNat / 2 := by rw [hv920_eq]; grind
  clear hoff_off hoff_meta hoff_aux hoff_units hoff_ar hv920_eq
  sym =>
    fsteps_nogrp
    · ftactic => exact htriv
    · ftactic => exact htriv
    · ftactic =>
        have hnc_lt : nc.toNat < 2 * mv_s.toNat := by
          have : ¬ mv2.toNat ≤ nc.toNat := by assumption
          omega
        have hal1 : (alen + 1#32).toNat = alen.toNat + 1 :=
          fc_add1_toNat (lim := 2 ^ 30) (by omega) (by decide)
        have hal1_le : alen.toNat + 1 ≤ acap_s.toNat := by
          have hgt : ¬ acap_s.toNat < (alen.toNat + (1 : BitVec 32).toNat) % 2 ^ 32 := by assumption
          grind
        have hnc1 : (nc + 1#32).toNat = nc.toNat + 1 := fc_add1_toNat hnc_lt (by omega)
        have hnu1 : (n_units + 1#32).toNat = n_units.toNat + 1 :=
          fc_add1_toNat (lim := 2 ^ 30) (by omega) (by decide)
        have ha_ar : (o_arena + alen).toNat = 4224 + 47 * mv_s.toNat + alen.toNat := by grind
        have ha_of : (o_cl_off + nc).toNat = 4224 + 29 * mv_s.toNat + nc.toNat := by grind
        have ha_mt : (o_cl_meta + nc).toNat = 4224 + 33 * mv_s.toNat + nc.toNat := by grind
        have ha_ax : (o_cl_aux + nc).toNat = 4224 + 37 * mv_s.toNat + nc.toNat := by grind
        have ha_un : (o_cl_units + n_units).toNat = 4224 + 41 * mv_s.toNat + n_units.toNat := by
          grind
        refine hK506 (nc + 1#32) (alen + 1#32) (n_units + 1#32) _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          (by simp only [sep_assoc]; assumption)
        · omega
        · change (nc + 1#32).toNat ≤ 2 * mv_s.toNat; rw [hnc1]; omega
        · change (alen + 1#32).toNat ≤ acap_s.toNat; rw [hal1]; omega
        · change (n_units + 1#32).toNat ≤ (nc + 1#32).toNat; rw [hnu1, hnc1]; omega
        · subst_vars
          refine ⟨by rw [hnc1]; omega, fun cid hcid => ?_, by rw [hnc1, hnu1]; omega⟩
          rw [hnc1] at hcid
          by_cases hcur : cid < nc.toNat
          · have hc0 := hcls.2.1 cid hcur
            dsimp only
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), hal1]
            exact ⟨by omega, hc0.2.1, hc0.2.2.1, hc0.2.2.2⟩
          · have heq : cid = nc.toNat := by omega
            subst heq
            dsimp only
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), ← ha_of, List.getElem?_set_self (by simp; omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), ← ha_mt,
              List.getElem?_set_self (by simp; omega),
              List.getElem?_set_ne (by omega), ← ha_ax, List.getElem?_set_self (by simp; omega),
              Option.getD_some, Option.getD_some, Option.getD_some, hal1]
            refine ⟨?_, by decide, heid.1, heid.2⟩
            rw [show (1#32 &&& 65535#32).toNat = 1 from rfl]; omega
        · subst_vars
          obtain ⟨j, hj_lt, hj_exp, hj_tmk⟩ := hlv_map
          rw [List.getElem?_eq_getElem hv920, Option.getD_some] at hj_tmk
          obtain ⟨hkl_eq, hkl_lt⟩ := fc_loc_lit_toNat (l := v708) hj_tmk hj_lt (by omega)
          rw [hnc1, hnu1]
          exact fc_bin_emit_sem_ok hmv_lo hnc_lt hnu_le (by omega)
            ha_ar ha_of ha_mt ha_ax ha_un rfl rfl heid_sem hkl_eq hkl_lt
            (by rw [hj_exp, hv920_nat]) hcls hsem
        · intro i hi; subst_vars
          repeat rw [List.getElem?_set_ne (by unfold m8PosMask at hi; omega)]
          exact hpre0 i hi
        · intro i h1 h2; subst_vars
          repeat rw [List.getElem?_set_ne (by unfold fidK6Base at h2; omega)]
          exact hpre1 i h1 h2

public theorem fc_bin_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {K284 : Cont [i32, i32, i32, i32, i32, Ty.bool, i32]}
    {K506 : Cont [i32, i32, i32, i32, i32, Ty.bool]}
    {hp : BitVec 64} {h : FullHdr}
    {tmp ar exp tmk scr scr0 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {v_var np nn : Nat}
    {mv_s mv2 acap_s o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena : BitVec 32}
    {nv nc alen n_units triv_unit eid j1 w : BitVec 32} {abort_in : Bool}
    (hb : DefHdrBounds h)
    (htmp : tmp.length = h.max_vars.toNat) (hexp : exp.length = 2 * h.max_vars.toNat)
    (htmk : tmk.length = 2 * h.max_vars.toNat) (hscr : scr.length = h.scratch_cap.toNat)
    (hmv_lo : 256 ≤ mv_s.toNat) (hmv_hi : mv_s.toNat ≤ 8192)
    (hmv2 : mv2.toNat = 2 * mv_s.toNat)
    (hcap : 4224 + 47 * mv_s.toNat + acap_s.toNat ≤ h.scratch_cap.toNat)
    (hoff_off : o_cl_off = 4224#32 + 29#32 * mv_s)
    (hoff_meta : o_cl_meta = 4224#32 + 33#32 * mv_s)
    (hoff_aux : o_cl_aux = 4224#32 + 37#32 * mv_s)
    (hoff_units : o_cl_units = 4224#32 + 41#32 * mv_s)
    (hoff_ar : o_arena = 4224#32 + 47#32 * mv_s)
    (hnv_le : nv.toNat ≤ mv_s.toNat) (hnv_cv : nv.toNat ≤ 2 * h.cur_vars.toNat)
    (hnc_le : nc.toNat ≤ 2 * mv_s.toNat) (hal_le : alen.toNat ≤ acap_s.toNat)
    (hnu_le : n_units.toNat ≤ nc.toNat)
    (htriv : FcTrivOk ar scr0 v_var np nn triv_unit)
    (heid : eid.toNat < 4096 ∧ (eid &&& 2047#32).toNat < 2001)
    (heid_sem :
      let side := eid.toNat / 2048
      let idx := eid.toNat % 2048
      (side = 0 ∨ side = 1) ∧ (side = 0 → idx < np) ∧ (side = 1 → idx < nn) ∧
      scr0[if side = 0 then idx else m8NegOff + idx]?.getD 0#32 = w)
    (htreg : FcTmkReg nv.toNat h.cur_vars.toNat exp tmk)
    (hcls : FcClsOk mv_s.toNat nc.toNat alen.toNat n_units.toNat scr)
    (hsem : FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv.toNat nc.toNat n_units.toNat exp scr)
    (hpre0 : ∀ i < m8PosMask, scr[i]? = scr0[i]?)
    (hpre1 : ∀ i, 4132 ≤ i → i < fidK6Base → scr[i]? = scr0[i]?)
    (hent : GateEntryOk ar h.cur_vars.toNat w) (hbin : w &&& 2147483648#32 ≠ 0#32)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort exp ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hK284 : ∀ (nv'' nc'' alen'' n_units'' triv'' : BitVec 32) (ab'' : Bool)
      (tmp' exp' tmk' scr' : List (BitVec 32)) (m' : Mem 64),
      tmp'.length = h.max_vars.toNat → exp'.length = 2 * h.max_vars.toNat →
      tmk'.length = 2 * h.max_vars.toNat → scr'.length = h.scratch_cap.toNat →
      nv''.toNat ≤ mv_s.toNat → nv''.toNat ≤ 2 * h.cur_vars.toNat →
      nc''.toNat ≤ 2 * mv_s.toNat → alen''.toNat ≤ acap_s.toNat → n_units''.toNat ≤ nc''.toNat →
      FcTrivOk ar scr0 v_var np nn triv'' →
      FcTmkReg nv''.toNat h.cur_vars.toNat exp' tmk' →
      FcClsOk mv_s.toNat nc''.toNat alen''.toNat n_units''.toNat scr' →
      FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv''.toNat nc''.toNat n_units''.toNat exp' scr' →
      (∀ i < m8PosMask, scr'[i]? = scr0[i]?) →
      (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = scr0[i]?) →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort exp' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      K284 (nv'', nc'', alen'', n_units'', triv'', ab'', j1, ()) m')
    (hK506 : ∀ (nv'' nc'' alen'' n_units'' triv'' : BitVec 32) (ab'' : Bool)
      (tmp' exp' tmk' scr' : List (BitVec 32)) (m' : Mem 64),
      tmp'.length = h.max_vars.toNat → exp'.length = 2 * h.max_vars.toNat →
      tmk'.length = 2 * h.max_vars.toNat → scr'.length = h.scratch_cap.toNat →
      nv''.toNat ≤ mv_s.toNat → nv''.toNat ≤ 2 * h.cur_vars.toNat →
      nc''.toNat ≤ 2 * mv_s.toNat → alen''.toNat ≤ acap_s.toNat → n_units''.toNat ≤ nc''.toNat →
      FcTrivOk ar scr0 v_var np nn triv'' →
      FcTmkReg nv''.toNat h.cur_vars.toNat exp' tmk' →
      FcClsOk mv_s.toNat nc''.toNat alen''.toNat n_units''.toNat scr' →
      FcSemClsOk ar scr0 v_var np nn mv_s.toNat nv''.toNat nc''.toNat n_units''.toNat exp' scr' →
      (∀ i < m8PosMask, scr'[i]? = scr0[i]?) →
      (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = scr0[i]?) →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.wsort exp' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      K506 (nv'', nc'', alen'', n_units'', triv'', ab'', ()) m') :
    wp Γ Q X (fcBinBranchExpr hp h.wsort h.tarjan_mark h.scratch_buf
      mv_s mv2 acap_s o_cl_off o_cl_meta o_cl_aux o_cl_units o_arena
      nv nc alen n_units triv_unit abort_in eid j1 w K284 K506) m := by
  have hcur_le := hb.cur_vars_le
  have hmv_lt := hb.max_vars_lt
  have hsc_lt := hb.scratch_cap_lt
  have hdb : Ref.dimacsBound = 2 ^ 28 := rfl
  have hl_lt : (w &&& 2147483647#32).toNat < 2 * h.cur_vars.toNat := by
    unfold GateEntryOk at hent
    rw [ite_eq_left hbin] at hent; exact hent
  sym =>
    fsteps_nogrp
    ftactic =>
      have hlv_lt : ((w &&& 2147483647#32) >>> 1#32).toNat < h.cur_vars.toNat := by grind
      refine wp_join_group (ts := [i32, Ty.bool])
        (fun p921 m1 => ∃ exp' tmk' : List (BitVec 32),
          exp'.length = 2 * h.max_vars.toNat ∧ tmk'.length = 2 * h.max_vars.toNat ∧
          nv.toNat ≤ p921.fst.toNat ∧
          p921.fst.toNat ≤ mv_s.toNat ∧ p921.fst.toNat ≤ 2 * h.cur_vars.toNat ∧
          (∀ k < nv.toNat, exp'[k]? = exp[k]?) ∧
          tmk'[((w &&& 2147483647#32) >>> 1#32).toNat]?.getD 0#32 ≠ 0#32 ∧
          FcTmkReg p921.fst.toNat h.cur_vars.toNat exp' tmk' ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena ar ⋆
            array (t := i32) h.wsort exp' ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
            array (t := i32) h.scratch_buf scr ⋆ R) m1)
        (fun _ p921 m1 ⟨exp', tmk', hex', htm', hnv_ge, h1, h2, hexp_pr, htnz, hr', hm1⟩ => by
          rw [Blocks.get_here]
          have hsem' : FcSemClsOk ar scr0 v_var np nn mv_s.toNat p921.fst.toNat
              nc.toNat n_units.toNat exp' scr :=
            fc_semClsOk_mono_nv hsem hnv_ge hexp_pr
          have hlv_map := hr'.2.2 _ hlv_lt htnz
          have hm1_e : (array (t := i32) h.tarjan_mark tmk' ⋆
              array (t := i32) h.scratch_buf scr ⋆
              (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena ar ⋆
                array (t := i32) h.wsort exp' ⋆ R)) m1 := by framecalc
          refine fc_bin_emit_wp hmv_lo hmv_hi hmv2 h1 (by omega) (by omega)
            hoff_off hoff_meta hoff_aux hoff_units hoff_ar hal_le hnu_le htriv
            heid ⟨heid_sem.1, heid_sem.2.1, heid_sem.2.2.1,
              by rw [heid_sem.2.2.2]; exact hbin, by rw [heid_sem.2.2.2]; rfl⟩
            rfl (Nat.lt_of_lt_of_le hlv_lt (by omega)) hlv_map hcls hsem' hpre0 hpre1 hm1_e
            (fun tr' ab' htr' =>
              hK284 p921.fst nc alen n_units tr' ab' tmp exp' tmk' scr m1
                htmp hex' htm' hscr h1 h2 hnc_le hal_le hnu_le htr' hr' hcls hsem'
                hpre0 hpre1 hm1)
            (fun nc' al' nu' scr' m2 hsc' hnc' hal' hnu' hcls' hsem2 hp0' hp1' hm2 =>
              hK506 p921.fst nc' al' nu' triv_unit p921.snd.fst tmp exp' tmk' scr' m2
                htmp hex' htm' (by rw [hsc', hscr]) h1 h2 hnc' hal' hnu' htriv hr' hcls' hsem2
                hp0' hp1' (by framecalc)))
        (fun _ hJ921 => by
          have hm_r : (Eq (h.At hp) ⋆ array (t := i32) h.wsort exp ⋆
              array (t := i32) h.tarjan_mark tmk ⋆
              (array (t := i32) h.tmp_lits tmp ⋆
                array (t := i32) h.arena ar ⋆ array (t := i32) h.scratch_buf scr ⋆
                R)) m := by framecalc
          refine fc_tmk_reg_wp hb hexp htmk hmv_hi hnv_le hnv_cv hlv_lt htreg hm_r ?_ ?_
          · sym =>
              fsteps_nogrp
              ftactic =>
                exact hK284 nv nc alen n_units triv_unit true tmp exp tmk scr m
                  htmp hexp htmk hscr hnv_le hnv_cv hnc_le hal_le hnu_le htriv htreg
                  hcls hsem hpre0 hpre1 hm
          · intro nv' exp' tmk' m' hex' htm' hnv_ge h1 h2 hexp_pr htnz hr' hm'
            exact hJ921 (nv', abort_in, ()) m'
              ⟨exp', tmk', hex', htm', hnv_ge, h1, h2, hexp_pr, htnz, hr', by framecalc⟩)


end LeanQbe.T.Examples.Kissat.Proofs.Definition
