/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_connect_occurrences
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Occurrence-Connection Helpers (`Proofs.Walk.ConnectHelpers`)

Shared memory predicates, BitVec/Nat arithmetic lemmas, and Loop 1 proof for
`kissat_walk_connect_occurrences`. `framecalc.check = true`, `0` `public section`,
`0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Walk

/-- Unfolded separation predicate for `walkConnectArrs` (`7` arrays). -/
public abbrev ConnectMem (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) (ws tmk trc scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i32) h.arena vs.arena ⋆
    array (t := i8) h.walk_vals vs.walk_vals ⋆
    array (t := i32) h.wsort ws ⋆
    array (t := i32) h.tarjan_mark tmk ⋆
    array (t := i32) h.tarjan_reach trc ⋆
    array (t := i32) h.scratch_buf scr ⋆ R) m

public theorem connect_5ncl_lt {ncl scap : Nat} (hsc : scap < 2 ^ 28)
    (hc : ¬ scap < (2200 + 5 * ncl) % 2 ^ 64) (hn : ncl ≤ scap) :
    2200 + 5 * ncl ≤ scap := by
  rw [Nat.mod_eq_of_lt (by omega)] at hc; omega

public theorem connect_rem_eq {scap : Nat} {ncl : BitVec 64}
    (hsc : scap < 2 ^ 28) (h5 : 2200 + 5 * ncl.toNat ≤ scap) :
    (BitVec.ofNat 64 scap - (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ncl)).toNat =
      scap - (2200 + 5 * ncl.toNat) := by
  have h1 : (ncl <<< (1 : Nat)).toNat = 2 * ncl.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  bv_omega

public theorem connect_occ_idx {ncl x : BitVec 64} (hn : 2200 + 5 * ncl.toNat + x.toNat < 2 ^ 64) :
    ((2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ncl) + x).toNat =
      2200 + 5 * ncl.toNat + x.toNat := by
  have h1 : (ncl <<< (1 : Nat)).toNat = 2 * ncl.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  bv_omega

public theorem connect_lim_avail {scap : Nat} {ncl : BitVec 64} {off : BitVec 64}
    (hsc : scap < 2 ^ 28) (h5 : 2200 + 5 * ncl.toNat ≤ scap)
    (hoff : off.toNat ≤ scap - (2200 + 5 * ncl.toNat)) :
    off.toNat +
      ((BitVec.ofNat 64 scap - (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ncl)) - off).toNat ≤
        scap - (2200 + 5 * ncl.toNat) := by
  have hrem := connect_rem_eq hsc h5
  bv_omega

public theorem connect_lim_trc {scap : Nat} {ncl off : BitVec 64} {cnt : BitVec 32}
    (hsc : scap < 2 ^ 28) (h5 : 2200 + 5 * ncl.toNat ≤ scap)
    (hoff : off.toNat ≤ scap - (2200 + 5 * ncl.toNat))
    (hnt : ¬ ((BitVec.ofNat 64 scap - (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl + ncl)) -
      off).toNat < (cnt.setWidth 64).toNat) :
    off.toNat + (cnt.setWidth 64).toNat ≤ scap - (2200 + 5 * ncl.toNat) := by
  have hrem := connect_rem_eq hsc h5
  bv_omega

public theorem connect_sat_ge {ncl cb : BitVec 64} {scap : Nat} (hsc : scap < 2 ^ 28)
    (h5 : 2200 + 5 * ncl.toNat ≤ scap) (hcb : cb.toNat < ncl.toNat) :
    2200 ≤ (((2200#64 + (ncl <<< (1 : Nat))) + cb) * 4#64).toNat / 4 := by
  have h1 : (ncl <<< (1 : Nat)).toNat = 2 * ncl.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  bv_omega

private theorem connect_base_ge {k : Nat} (hk1 : 2200 ≤ k) (hk2 : k < 2 ^ 30) :
    2200 ≤ ((BitVec.ofNat 64 k) * 4#64).toNat / 4 := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by omega)]
  exact hk1

public theorem connect_upos_ge {ncl cb : BitVec 64} {scap : Nat} (hsc : scap < 2 ^ 28)
    (h5 : 2200 + 5 * ncl.toNat ≤ scap) (hcb : cb.toNat < ncl.toNat) :
    2200 ≤ (((2200#64 + (ncl <<< (1 : Nat)) + ncl) + cb) * 4#64).toNat / 4 := by
  have h1 : (ncl <<< (1 : Nat)) = BitVec.ofNat 64 (2 * ncl.toNat) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.pow_one, Nat.mul_comm])
  have heq : (2200#64 + (ncl <<< (1 : Nat)) + ncl) + cb =
      BitVec.ofNat 64 (2200 + 3 * ncl.toNat + cb.toNat) := by
    rw [h1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    repeat rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [heq]; exact connect_base_ge (by omega) (by omega)

public theorem connect_unsat_ge {ncl ulen : BitVec 64} {scap : Nat} (hsc : scap < 2 ^ 28)
    (h5 : 2200 + 5 * ncl.toNat ≤ scap) (hu : ulen.toNat < ncl.toNat) :
    2200 ≤ (((2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl) + ulen) * 4#64).toNat / 4 := by
  have h1 : (ncl <<< (1 : Nat)) = BitVec.ofNat 64 (2 * ncl.toNat) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.pow_one, Nat.mul_comm])
  have heq : (2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl) + ulen =
      BitVec.ofNat 64 (2200 + 4 * ncl.toNat + ulen.toNat) := by
    rw [h1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    repeat rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [heq]; exact connect_base_ge (by omega) (by omega)

/-- Inner `while (j < csz)` loop body in Loop 1 of `kissat_walk_connect_occurrences`. -/
public abbrev connectLoop1JExpr (two_v vals wvals arena trc : Val i64) (w0 csz : Val i32)
    (Js_out : Cont [i32]) : Expr Val Cont [i64] :=
  Expr.group
    (fun Js_1 =>
      Blocks.cons
        (fun (p : Tup Val [i32, i32]) =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
              args := (Arg.var p.snd.fst, Arg.var csz, ()) }
            fun p_42 =>
          Expr.jnz (Arg.var p_42.fst)
            (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64,
                args := (Arg.var w0, ()) }
              fun p_43 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_43.fst, Arg.imm 3, ()) }
              fun p_44 =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64,
                args := (Arg.var p.snd.fst, ()) }
              fun p_45 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_44.fst, Arg.var p_45.fst, ()) }
              fun p_46 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_46.fst, Arg.imm 4, ()) }
              fun p_47 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arena, Arg.var p_47.fst, ()) }
              fun p_48 =>
            Expr.load i32 (Arg.var p_48.fst) fun ld_13 =>
            Expr.group
              (fun _Js =>
                Blocks.cons
                  (fun (p_49 : Tup Val [i32]) =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var p.snd.fst, Arg.imm 1, ()) }
                      fun p_n =>
                    Expr.jump Js_1.fst (Arg.var p_49.fst, Arg.var p_n.fst, ()))
                  Blocks.nil)
              fun Js =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64,
                args := (Arg.var ld_13, ()) }
              fun p_49 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                args := (Arg.var p_49.fst, Arg.var two_v, ()) }
              fun p_50 =>
            Expr.jnz (Arg.var p_50.fst)
              (Expr.let_
                { sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var ld_13, ()) }
                fun p_51 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var vals, Arg.var p_51.fst, ()) }
                fun p_52 =>
              Expr.load i8 (Arg.var p_52.fst) fun ld_v =>
              Expr.let_
                { sig := [i32], code := OpCode.trunc 32 8,
                  args := (Arg.imm 0, ()) }
                fun p_53 =>
              Expr.let_
                { sig := [i8], code := OpCode.sext 8 32,
                  args := (Arg.var ld_v, ()) }
                fun p_54 =>
              Expr.let_
                { sig := [i8], code := OpCode.sext 8 32,
                  args := (Arg.var p_53.fst, ()) }
                fun p_55 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                  args := (Arg.var p_54.fst, Arg.var p_55.fst, ()) }
                fun p_56 =>
              Expr.jnz (Arg.var p_56.fst)
                (Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var ld_13, ()) }
                  fun p_57 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_57.fst, Arg.imm 4, ()) }
                  fun p_58 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var trc, Arg.var p_58.fst, ()) }
                  fun p_59 =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var ld_13, ()) }
                  fun p_60 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_60.fst, Arg.imm 4, ()) }
                  fun p_61 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var trc, Arg.var p_61.fst, ()) }
                  fun p_62 =>
                Expr.load i32 (Arg.var p_62.fst) fun ld_t =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var ld_t, Arg.imm 1, ()) }
                  fun p_63 =>
                Expr.store (Arg.var p_63.fst) (Arg.var p_59.fst)
                (Expr.group
                  (fun _Js_2 =>
                    Blocks.cons
                      (fun (p_sc : Tup Val [i32]) =>
                        Expr.jump Js.fst (Arg.var p_sc.fst, ()))
                      Blocks.nil)
                  fun Js_sc =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var ld_13, ()) }
                  fun p_64 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var wvals, Arg.var p_64.fst, ()) }
                  fun p_65 =>
                Expr.load i8 (Arg.var p_65.fst) fun ld_wv =>
                Expr.let_
                  { sig := [i32], code := OpCode.trunc 32 8,
                    args := (Arg.imm 0, ()) }
                  fun p_66 =>
                Expr.let_
                  { sig := [i8], code := OpCode.sext 8 32,
                    args := (Arg.var ld_wv, ()) }
                  fun p_67 =>
                Expr.let_
                  { sig := [i8], code := OpCode.sext 8 32,
                    args := (Arg.var p_66.fst, ()) }
                  fun p_68 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp .sgt i32 Ty.bool rfl,
                    args := (Arg.var p_67.fst, Arg.var p_68.fst, ()) }
                  fun p_69 =>
                Expr.jnz (Arg.var p_69.fst)
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var p.fst, Arg.imm 1, ()) }
                    fun p_s => Expr.jump Js_sc.fst (Arg.var p_s.fst, ()))
                  (Expr.jump Js_sc.fst (Arg.var p.fst, ()))))
                (Expr.jump Js.fst (Arg.var p.fst, ())))
              (Expr.jump Js.fst (Arg.var p.fst, ())))
            (Expr.jump Js_out (Arg.var p.fst, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ())

/-- Soundness of inner `while (j < csz)` loop in Loop 1 of `kissat_walk_connect_occurrences`. -/
public theorem connect_loop1_j_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {w0 csz : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {ws tmk trc scr : List (BitVec 32)} {m : Mem 64}
    {Js_out : Cont [i32]}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal_lt : h.arena_len.toNat < 2 ^ 29)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hwv_len : vs.walk_vals.length = 2 * h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (htrc_len : trc.length = vs.tarjan_reach.length)
    (htrc_cap : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hwend : (w0.setWidth 64 + 3#64 + csz.setWidth 64).toNat ≤ h.arena_len.toNat)
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hm : ConnectMem h hp vs R ws tmk trc scr m)
    (hJs_out : ∀ sc' trc' m', trc'.length = vs.tarjan_reach.length →
      ConnectMem h hp vs R ws tmk trc' scr m' → Js_out (sc', ()) m') :
    wp Γ Q X (connectLoop1JExpr (h.cur_vars <<< 1) h.values h.walk_vals h.arena h.tarjan_reach
      w0 csz Js_out) m := by
  refine wp_loop_inv
    (Inv := fun (_sc, j, ()) mJ =>
      ∃ trcJ, trcJ.length = vs.tarjan_reach.length ∧ j.toNat ≤ csz.toNat ∧
        ConnectMem h hp vs R ws tmk trcJ scr mJ)
    (μ := fun (_, j, ()) _ => csz.toNat - j.toNat)
    (fun _ _ => by sym => fsteps_nogrp; ftactic => exact ⟨trc, htrc_len, Nat.zero_le _, hm⟩)
    (fun _ ⟨sc, j, ⟨⟩⟩ mJ ⟨trcJ, htrcJ, hj_le, hmJ⟩ ihJ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hj_lt : j.toNat < csz.toNat := by assumption
            have hjw := j.isLt; have hw0 := w0.isLt; have hcw := csz.isLt
            have hw0_64 : (w0.setWidth 64).toNat = w0.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
            have hcsz_64 : (csz.setWidth 64).toNat = csz.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
            have hsum_le : w0.toNat + 3 + csz.toNat ≤ h.arena_len.toNat := by
              rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, hw0_64, hcsz_64] at hwend
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hwend
              exact hwend
            have hjj : (j.setWidth 64).toNat = j.toNat := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
            have hadd3 :
                (w0.setWidth 64 + 3#64 + j.setWidth 64).toNat = w0.toNat + 3 + j.toNat := by
              rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, hw0_64, hjj]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have har_j : ((w0.setWidth 64 + 3#64 + j.setWidth 64) * 4#64).toNat / 4 <
                vs.arena.length := by
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hadd3, Nat.mod_eq_of_lt (by omega)]; omega
            refine wp_join_group
              (fun (sc', ()) m1 =>
                ∃ trc1, trc1.length = vs.tarjan_reach.length ∧
                  ConnectMem h hp vs R ws tmk trc1 scr m1)
              (fun _ ⟨sc', ⟨⟩⟩ m1 ⟨trc1, htrc1, hm1⟩ => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hjw := j.isLt
                      bv_omega
                  · ftactic =>
                      have hjw := j.isLt
                      exact ⟨trc1, htrc1, by bv_omega, hm1⟩)
              (fun _ _ => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i m_st trc1 _ htrc1l hm1s
                      refine wp_join_group
                        (fun (sc', ()) m1 => m1 = m_st)
                        (fun _ ⟨sc', ⟨⟩⟩ m1 hm1 => by
                          rw [hm1]
                          sym =>
                            fsteps_nogrp
                            ftactic => exact ⟨trc1, htrc1l.trans htrcJ, by framecalc using hm1s⟩)
                        (fun _ _ => by
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact rfl
                            · ftactic => exact rfl)
                  · ftactic => exact ⟨trcJ, htrcJ, hmJ⟩
                  · ftactic => exact ⟨trcJ, htrcJ, hmJ⟩)
        · ftactic => exact hJs_out sc trcJ mJ htrcJ hmJ)

/-- Binary-clause watch branch in Loop 1 of `kissat_walk_connect_occurrences`. -/
public abbrev connectLoop1BinExpr (two_v vals wvals trc : Val i64) (p_l0 ld_11 : Val i32)
    (Js_sc : Cont [i32]) : Expr Val Cont [i64] :=
  Expr.group
    (fun _Js_1 =>
      Blocks.cons
        (fun (p_s0 : Tup Val [i32]) =>
          Expr.group
            (fun _Js_2 =>
              Blocks.cons
                (fun (p_s1 : Tup Val [i32]) =>
                  Expr.jump Js_sc (Arg.var p_s1.fst, ()))
                Blocks.nil)
            fun Js_s1 =>
          Expr.let_
            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_11, ()) }
            fun p_41 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
              args := (Arg.var p_41.fst, Arg.var two_v, ()) }
            fun p_42 =>
          Expr.jnz (Arg.var p_42.fst)
            (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_11, ()) }
              fun p_43 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var vals, Arg.var p_43.fst, ()) }
              fun p_44 =>
            Expr.load i8 (Arg.var p_44.fst) fun ld_v =>
            Expr.let_
              { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
              fun p_45 =>
            Expr.let_
              { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_v, ()) }
              fun p_46 =>
            Expr.let_
              { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_45.fst, ()) }
              fun p_47 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                args := (Arg.var p_46.fst, Arg.var p_47.fst, ()) }
              fun p_48 =>
            Expr.jnz (Arg.var p_48.fst)
              (Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_11, ()) }
                fun p_49 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_49.fst, Arg.imm 4, ()) }
                fun p_50 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var trc, Arg.var p_50.fst, ()) }
                fun p_51 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_11, ()) }
                fun p_52 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_52.fst, Arg.imm 4, ()) }
                fun p_53 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var trc, Arg.var p_53.fst, ()) }
                fun p_54 =>
              Expr.load i32 (Arg.var p_54.fst) fun ld_t =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var ld_t, Arg.imm 1, ()) }
                fun p_55 =>
              Expr.store (Arg.var p_55.fst) (Arg.var p_51.fst)
              (Expr.group
                (fun _Js_2 =>
                  Blocks.cons
                    (fun (p_w : Tup Val [i32]) =>
                      Expr.jump Js_s1.fst (Arg.var p_w.fst, ()))
                    Blocks.nil)
                fun Js_w =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_11, ()) }
                fun p_56 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var wvals, Arg.var p_56.fst, ()) }
                fun p_57 =>
              Expr.load i8 (Arg.var p_57.fst) fun ld_wv =>
              Expr.let_
                { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                fun p_58 =>
              Expr.let_
                { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_wv, ()) }
              fun p_59 =>
              Expr.let_
                { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_58.fst, ()) }
                fun p_60 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp .sgt i32 Ty.bool rfl,
                  args := (Arg.var p_59.fst, Arg.var p_60.fst, ()) }
                fun p_61 =>
              Expr.jnz (Arg.var p_61.fst)
                (Expr.let_
                  { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var p_s0.fst, Arg.imm 1, ()) }
                  fun p_sw => Expr.jump Js_w.fst (Arg.var p_sw.fst, ()))
                (Expr.jump Js_w.fst (Arg.var p_s0.fst, ()))))
              (Expr.jump Js_s1.fst (Arg.var p_s0.fst, ())))
            (Expr.jump Js_s1.fst (Arg.var p_s0.fst, ())))
        Blocks.nil)
    fun Js_s0 =>
  Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_l0, ()) }
    fun p_41 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
      args := (Arg.var p_41.fst, Arg.var two_v, ()) }
    fun p_42 =>
  Expr.jnz (Arg.var p_42.fst)
    (Expr.let_
      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_l0, ()) }
      fun p_43 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var vals, Arg.var p_43.fst, ()) }
      fun p_44 =>
    Expr.load i8 (Arg.var p_44.fst) fun ld_v =>
    Expr.let_
      { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
      fun p_45 =>
    Expr.let_
      { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_v, ()) }
      fun p_46 =>
    Expr.let_
      { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_45.fst, ()) }
      fun p_47 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
        args := (Arg.var p_46.fst, Arg.var p_47.fst, ()) }
      fun p_48 =>
    Expr.jnz (Arg.var p_48.fst)
      (Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_l0, ()) }
        fun p_49 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_49.fst, Arg.imm 4, ()) }
        fun p_50 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var trc, Arg.var p_50.fst, ()) }
        fun p_51 =>
      Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_l0, ()) }
        fun p_52 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_52.fst, Arg.imm 4, ()) }
        fun p_53 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var trc, Arg.var p_53.fst, ()) }
        fun p_54 =>
      Expr.load i32 (Arg.var p_54.fst) fun ld_t =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.add i32,
          args := (Arg.var ld_t, Arg.imm 1, ()) }
        fun p_55 =>
      Expr.store (Arg.var p_55.fst) (Arg.var p_51.fst)
      (Expr.group
        (fun _Js_1 =>
          Blocks.cons
            (fun (p_w : Tup Val [i32]) => Expr.jump Js_s0.fst (Arg.var p_w.fst, ()))
            Blocks.nil)
        fun Js_w =>
      Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_l0, ()) }
        fun p_q =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var wvals, Arg.var p_q.fst, ()) }
        fun p_r =>
      Expr.load i8 (Arg.var p_r.fst) fun ld_wv =>
      Expr.let_
        { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
        fun p_s =>
      Expr.let_
        { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_wv, ()) }
        fun p_56 =>
      Expr.let_
        { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_s.fst, ()) }
        fun p_t =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp .sgt i32 Ty.bool rfl,
          args := (Arg.var p_56.fst, Arg.var p_t.fst, ()) }
        fun p_u =>
      Expr.jnz (Arg.var p_u.fst)
        (Expr.let_
          { sig := [i32, i32], code := OpCode.add i32,
            args := (Arg.imm 0, Arg.imm 1, ()) }
          fun p_w => Expr.jump Js_w.fst (Arg.var p_w.fst, ()))
        (Expr.jump Js_w.fst (Arg.imm 0, ()))))
      (Expr.jump Js_s0.fst (Arg.imm 0, ())))
    (Expr.jump Js_s0.fst (Arg.imm 0, ()))

/-- Large-clause arena scan branch in Loop 1 of `kissat_walk_connect_occurrences`. -/
public abbrev connectLoop1LargeExpr (two_v alen vals wvals arena trc : Val i64) (ld_10 : Val i32)
    (Js_sc : Cont [i32]) : Expr Val Cont [i64] :=
  Expr.group
    (fun _Js_1 =>
      Blocks.cons
        (fun (p_a : Tup Val [i32]) => Expr.jump Js_sc (Arg.var p_a.fst, ()))
        Blocks.nil)
    fun Js_a =>
  Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_10, ()) }
    fun p_w1 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_w1.fst, Arg.imm 3, ()) }
    fun p_w2 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp .ule i64 Ty.bool rfl,
      args := (Arg.var p_w2.fst, Arg.var alen, ()) }
    fun p_w3 =>
  Expr.jnz (Arg.var p_w3.fst)
    (Expr.let_
      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_10, ()) }
      fun p_c1 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_c1.fst, Arg.imm 2, ()) }
      fun p_c2 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_c2.fst, Arg.imm 4, ()) }
      fun p_c3 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arena, Arg.var p_c3.fst, ()) }
      fun p_c4 =>
    Expr.load i32 (Arg.var p_c4.fst) fun ld_12 =>
    Expr.group
      (fun _Js_1 =>
        Blocks.cons
          (fun (p_j : Tup Val [i32]) => Expr.jump Js_a.fst (Arg.var p_j.fst, ()))
          Blocks.nil)
      fun Js_j =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp .uge i32 Ty.bool rfl,
        args := (Arg.var ld_12, Arg.imm 3, ()) }
      fun p_g =>
    Expr.jnz (Arg.var p_g.fst)
      (Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_10, ()) }
        fun p_e1 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_e1.fst, Arg.imm 3, ()) }
        fun p_e2 =>
      Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_12, ()) }
        fun p_e3 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var p_e2.fst, Arg.var p_e3.fst, ()) }
        fun p_e4 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp .ule i64 Ty.bool rfl,
          args := (Arg.var p_e4.fst, Arg.var alen, ()) }
        fun p_e5 =>
      Expr.jnz (Arg.var p_e5.fst)
        (connectLoop1JExpr two_v vals wvals arena trc ld_10 ld_12 Js_j.fst)
        (Expr.jump Js_j.fst (Arg.imm 0, ())))
      (Expr.jump Js_j.fst (Arg.imm 0, ())))
    (Expr.jump Js_a.fst (Arg.imm 0, ()))

/-- Soundness of binary-clause watch branch in Loop 1. -/
public theorem connect_loop1_bin_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {p_l0 ld_11 : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {trcL scrL : List (BitVec 32)} {mL : Mem 64} {Js_sc : Cont [i32]}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hwv_len : vs.walk_vals.length = 2 * h.max_vars.toNat)
    (htrc_cap : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (htrcL : trcL.length = vs.tarjan_reach.length)
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hmL : ConnectMem h hp vs R vs.wsort vs.tarjan_mark trcL scrL mL)
    (hJs_sc : ∀ sc' trc' m', trc'.length = vs.tarjan_reach.length →
      ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc' scrL m' → Js_sc (sc', ()) m') :
    wp Γ Q X (connectLoop1BinExpr (h.cur_vars <<< 1) h.values h.walk_vals h.tarjan_reach
      p_l0 ld_11 Js_sc) mL := by
  refine wp_join_group
        (fun (_s0, ()) m1 =>
          ∃ trc1, trc1.length = vs.tarjan_reach.length ∧
            ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scrL m1)
        (fun _ ⟨s0, ⟨⟩⟩ m1 ⟨trc1, htrc1, hm1⟩ => by
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group
                (fun (_s1, ()) m2 =>
                  ∃ trc2, trc2.length = vs.tarjan_reach.length ∧
                    ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc2 scrL m2)
                (fun _ ⟨s1, ⟨⟩⟩ m2 ⟨trc2, htrc2, hm2⟩ => by
                  sym =>
                    fsteps_nogrp
                    ftactic => exact hJs_sc s1 trc2 m2 htrc2 hm2)
                (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i m_st trc2 _ htrc2l hm2s
                        refine wp_join_group
                          (fun (_sw, ()) m2 => m2 = m_st)
                          (fun _ ⟨sw, ⟨⟩⟩ m2 hm2 => by
                            rw [hm2]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact ⟨trc2, htrc2l.trans htrc1, by framecalc using hm2s⟩)
                          (fun _ _ => by
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact rfl
                              · ftactic => exact rfl)
                    · ftactic => exact ⟨trc1, htrc1, hm1⟩
                    · ftactic => exact ⟨trc1, htrc1, hm1⟩))
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i m_st trc1 _ htrc1l hm1s
                refine wp_join_group
                  (fun (_sw, ()) m1 => m1 = m_st)
                  (fun _ ⟨sw, ⟨⟩⟩ m1 hm1 => by
                    rw [hm1]
                    sym =>
                      fsteps_nogrp
                      ftactic => exact ⟨trc1, htrc1l.trans htrcL, by framecalc using hm1s⟩)
                  (fun _ _ => by
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact rfl
                      · ftactic => exact rfl)
            · ftactic => exact ⟨trcL, htrcL, hmL⟩
            · ftactic => exact ⟨trcL, htrcL, hmL⟩)

/-- Soundness of large-clause arena scan branch in Loop 1. -/
public theorem connect_loop1_large_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {ld_10 : Val i32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {trcL scrL : List (BitVec 32)} {mL : Mem 64} {Js_sc : Cont [i32]}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal_lt : h.arena_len.toNat < 2 ^ 29)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hwv_len : vs.walk_vals.length = 2 * h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (htrc_cap : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (htrcL : trcL.length = vs.tarjan_reach.length)
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hmL : ConnectMem h hp vs R vs.wsort vs.tarjan_mark trcL scrL mL)
    (hJs_sc : ∀ sc' trc' m', trc'.length = vs.tarjan_reach.length →
      ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc' scrL m' → Js_sc (sc', ()) m') :
    wp Γ Q X (connectLoop1LargeExpr (h.cur_vars <<< 1) h.arena_len h.values h.walk_vals
      h.arena h.tarjan_reach ld_10 Js_sc) mL := by
  refine wp_join_group
    (fun (_sa, ()) m1 =>
      ∃ trc1, trc1.length = vs.tarjan_reach.length ∧
        ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scrL m1)
    (fun _ ⟨sa, ⟨⟩⟩ m1 ⟨trc1, htrc1, hm1⟩ => by
      sym =>
        fsteps_nogrp
        ftactic => exact hJs_sc sa trc1 m1 htrc1 hm1)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hw0 := ld_10.isLt
            have hc1 : (ld_10.toNat + 3) % 2 ^ 64 ≤ h.arena_len.toNat := by assumption
            rw [Nat.mod_eq_of_lt (by omega)] at hc1
            have har_csz : ((ld_10.setWidth 64 + 2#64) * 4#64).toNat / 4 < vs.arena.length := by
              bv_omega
            refine wp_join_group
              (fun (_sj, ()) m1 =>
                ∃ trc1, trc1.length = vs.tarjan_reach.length ∧
                  ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scrL m1)
              (fun _ ⟨sj, ⟨⟩⟩ m1 ⟨trc1, htrc1, hm1⟩ => by
                sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨trc1, htrc1, hm1⟩)
              (fun _ hJs_j => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      let csz := vs.arena[(ld_10.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]
                      have hc0 : (ld_10.toNat + BitVec.toNat (3#64) + csz.toNat) % 2 ^ 64 ≤
                          h.arena_len.toNat := by assumption
                      have hcsz_eq : vs.arena[((ld_10.setWidth 64 + 2#64) * 4#64).toNat / 4] =
                          csz := by dsimp only [csz]; congr 1
                      have hcw := csz.isLt
                      have hwend : (ld_10.setWidth 64 + 3#64 +
                          vs.arena[((ld_10.setWidth 64 + 2#64) * 4#64).toNat / 4].setWidth 64
                            ).toNat ≤ h.arena_len.toNat := by
                        rw [hcsz_eq]; bv_omega
                      exact connect_loop1_j_wp hcv_le hal_lt hvals_len hwv_len har_len hal_le
                        htrcL htrc_cap hwend h2cv hmL fun sc' trc' m' ht' hm' =>
                          hJs_j (sc', ()) m' ⟨trc', ht', hm'⟩
                  · ftactic => exact ⟨trcL, htrcL, hmL⟩
                  · ftactic => exact ⟨trcL, htrcL, hmL⟩)
        · ftactic => exact ⟨trcL, htrcL, hmL⟩)

/-- C0 AST of Loop 1 (`while (c < ncl)`) of `kissat_walk_connect_occurrences`. -/
public abbrev connectLoop1Expr
    (ncl two_v alen sat_base upos_base unsat_base vals wvals arena scr trc : Val i64)
    (rest : Tup Val [i64, i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group
    (fun Js =>
      Blocks.cons
        (fun (p_28 : Tup Val [i64, i64]) =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
              args := (Arg.var p_28.snd.fst, Arg.var ncl, ()) }
            fun p_29 =>
          Expr.jnz (Arg.var p_29.fst)
            (Expr.let_
              { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) }
              fun p_30 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.shl i64,
                args := (Arg.var p_28.snd.fst, Arg.var p_30.fst, ()) }
              fun p_31 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.imm 2200, Arg.var p_31.fst, ()) }
              fun p_32 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_32.fst, Arg.imm 4, ()) }
              fun p_33 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var scr, Arg.var p_33.fst, ()) }
              fun p_34 =>
            Expr.load i32 (Arg.var p_34.fst) fun ld_10 =>
            Expr.let_
              { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) }
              fun p_35 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.shl i64,
                args := (Arg.var p_28.snd.fst, Arg.var p_35.fst, ()) }
              fun p_36 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.imm 2200, Arg.var p_36.fst, ()) }
              fun p_37 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_37.fst, Arg.imm 1, ()) }
              fun p_38 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_38.fst, Arg.imm 4, ()) }
              fun p_39 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var scr, Arg.var p_39.fst, ()) }
              fun p_40 =>
            Expr.load i32 (Arg.var p_40.fst) fun ld_11 =>
            Expr.group
              (fun _Js_1 =>
                Blocks.cons
                  (fun (p_41 : Tup Val [i32]) =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var sat_base, Arg.var p_28.snd.fst, ()) }
                      fun p_42 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_42.fst, Arg.imm 4, ()) }
                      fun p_43 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var scr, Arg.var p_43.fst, ()) }
                      fun p_44 =>
                    Expr.store (Arg.var p_41.fst) (Arg.var p_44.fst)
                    (Expr.group
                      (fun _Js_2 =>
                        Blocks.cons
                          (fun (p_u : Tup Val [i64]) =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var p_28.snd.fst, Arg.imm 1, ()) }
                              fun p_45 =>
                            Expr.jump Js.fst (Arg.var p_u.fst, Arg.var p_45.fst, ()))
                          Blocks.nil)
                      fun Js_u =>
                    Expr.group
                      (fun _Js_2 =>
                        Blocks.cons
                          (fun (_pu : Tup Val []) =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var upos_base, Arg.var p_28.snd.fst, ()) }
                              fun p_a =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p_a.fst, Arg.imm 4, ()) }
                              fun p_b =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var scr, Arg.var p_b.fst, ()) }
                              fun p_c =>
                            Expr.store (Arg.imm (t := i32) 4294967295) (Arg.var p_c.fst)
                              (Expr.jump Js_u.fst (Arg.var p_28.fst, ())))
                          Blocks.nil)
                      fun Js_e =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                        args := (Arg.var p_41.fst, Arg.imm 0, ()) }
                      fun p_45 =>
                    Expr.jnz (Arg.var p_45.fst)
                      (Expr.let_
                        { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                          args := (Arg.var p_28.fst, Arg.var ncl, ()) }
                        fun p_ul =>
                      Expr.jnz (Arg.var p_ul.fst)
                        (Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var upos_base, Arg.var p_28.snd.fst, ()) }
                          fun p_u1 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_u1.fst, Arg.imm 4, ()) }
                          fun p_u2 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var scr, Arg.var p_u2.fst, ()) }
                          fun p_u3 =>
                        Expr.let_
                          { sig := [i64], code := OpCode.trunc 64 32,
                            args := (Arg.var p_28.fst, ()) }
                          fun p_46 =>
                        Expr.store (Arg.var p_46.fst) (Arg.var p_u3.fst)
                        (Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var unsat_base, Arg.var p_28.fst, ()) }
                          fun p_s1 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_s1.fst, Arg.imm 4, ()) }
                          fun p_s2 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var scr, Arg.var p_s2.fst, ()) }
                          fun p_s3 =>
                        Expr.let_
                          { sig := [i64], code := OpCode.trunc 64 32,
                            args := (Arg.var p_28.snd.fst, ()) }
                          fun p_47 =>
                        Expr.store (Arg.var p_47.fst) (Arg.var p_s3.fst)
                        (Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p_28.fst, Arg.imm 1, ()) }
                          fun p_u4 => Expr.jump Js_u.fst (Arg.var p_u4.fst, ()))))
                        (Expr.jump Js_e.fst ()))
                      (Expr.jump Js_e.fst ())))
                  Blocks.nil)
              fun Js_sc =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var ld_10, Arg.imm 2147483648, ()) }
              fun p_bf =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
                args := (Arg.var p_bf.fst, Arg.imm 0, ()) }
              fun p_bn =>
            Expr.jnz (Arg.var p_bn.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.and i32,
                  args := (Arg.var ld_10, Arg.imm 2147483647, ()) }
                fun p_l0 =>
              connectLoop1BinExpr two_v vals wvals trc p_l0.fst ld_11 Js_sc.fst)
              (connectLoop1LargeExpr two_v alen vals wvals arena trc ld_10 Js_sc.fst))
            (rest p_28))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ())

/-- Soundness of Loop 1 (`while (c < ncl)`) of `kissat_walk_connect_occurrences`. -/
public theorem connect_loop1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp ncl : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {rest : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hal_lt : h.arena_len.toNat < 2 ^ 29)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hncl_le : ncl.toNat ≤ h.scratch_cap.toNat)
    (h5ncl : 2200 + 5 * ncl.toNat ≤ h.scratch_cap.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hwv_len : vs.walk_vals.length = 2 * h.max_vars.toNat)
    (htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hm : ConnectMem h hp vs R vs.wsort vs.tarjan_mark vs.tarjan_reach vs.scratch_buf m)
    (hrest : ∀ ulen cb trc1 scr1 m1,
      trc1.length = vs.tarjan_reach.length → scr1.length = vs.scratch_buf.length →
      WalkScrPrefixPres vs.scratch_buf scr1 → ulen.toNat ≤ ncl.toNat →
      ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scr1 m1 →
      wp Γ Q X (rest (ulen, cb, ())) m1) :
    wp Γ Q X (connectLoop1Expr ncl (h.cur_vars <<< 1) h.arena_len
      (2200#64 + (ncl <<< 1)) (2200#64 + (ncl <<< 1) + ncl)
      (2200#64 + (ncl <<< 1) + ncl + ncl)
      h.values h.walk_vals h.arena h.scratch_buf h.tarjan_reach rest) m := by
  have hsh_ncl : (ncl <<< (1 : Nat)).toNat = 2 * ncl.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  refine wp_loop_inv
    (Inv := fun (ulen, cb, ()) mL =>
      ∃ trcL scrL, trcL.length = vs.tarjan_reach.length ∧ scrL.length = vs.scratch_buf.length ∧
        WalkScrPrefixPres vs.scratch_buf scrL ∧
        ulen.toNat ≤ ncl.toNat ∧ cb.toNat ≤ ncl.toNat ∧
        ConnectMem h hp vs R vs.wsort vs.tarjan_mark trcL scrL mL)
    (μ := fun (_, cb, ()) _ => ncl.toNat - cb.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨vs.tarjan_reach, vs.scratch_buf, rfl, rfl, walkScrPrefixPres_refl _,
            Nat.zero_le _, Nat.zero_le _, hm⟩)
    (fun _ ⟨ulen, cb, ⟨⟩⟩ mL ⟨trcL, scrL, htrcL, hscrL, hpreL, hulen_le, hcb_le, hmL⟩ ihL => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hcb_lt : cb.toNat < ncl.toNat := by assumption
            have hsh_cb : (cb <<< (1 : Nat)).toNat = 2 * cb.toNat := by
              rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
            have hcb1 : (cb + 1 : BitVec 64).toNat = cb.toNat + 1 := by bv_omega
            refine wp_join_group
              (fun (_sc, ()) m1 =>
                ∃ trc1, trc1.length = vs.tarjan_reach.length ∧
                  ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scrL m1)
              (fun _ ⟨sc, ⟨⟩⟩ m1 ⟨trc1, htrc1, hm1⟩ => by
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i m_sat pk0 hpk0 hpk0l hmsat
                    have hpre_sat : WalkScrPrefixPres vs.scratch_buf pk0 := by
                      rw [hpk0]
                      exact walkScrPrefixPres_trans hpreL (connect_sat_ge hsc h5ncl hcb_lt |>
                        walkScrPrefixPres_set_ge)
                    refine wp_join_group
                      (fun (ulen', ()) m2 =>
                        ∃ scr2, scr2.length = vs.scratch_buf.length ∧
                          WalkScrPrefixPres vs.scratch_buf scr2 ∧ ulen'.toNat ≤ ncl.toNat ∧
                          ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scr2 m2)
                      (fun _ ⟨ulen', ⟨⟩⟩ m2 ⟨scr2, hscr2, hpre2, hu2, hm2⟩ => by
                        sym =>
                          fsteps_nogrp
                          · ftactic => bv_omega
                          · ftactic => exact ⟨trc1, scr2, htrc1, hscr2, hpre2, hu2, by omega, hm2⟩)
                      (fun _ _ => by
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join0
                              (fun m2 =>
                                ∃ scr2, scr2.length = vs.scratch_buf.length ∧
                                  WalkScrPrefixPres vs.scratch_buf scr2 ∧
                                  ConnectMem h hp vs R vs.wsort vs.tarjan_mark trc1 scr2 m2)
                              (fun _ m2 ⟨scr2, hscr2, hpre2, hm2⟩ => by
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i _ pk hpk hpkl hmpk
                                    refine ⟨pk, by omega, ?_, hulen_le, by framecalc using hmpk⟩
                                    rw [hpk]
                                    exact walkScrPrefixPres_trans hpre2
                                      (walkScrPrefixPres_set_ge (connect_upos_ge hsc h5ncl hcb_lt)))
                              (fun _ _ => by
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hult : ulen.toNat < ncl.toNat := by assumption
                                      rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 hpk2l hm2
                                      refine ⟨pk2, by omega, ?_, by bv_omega,
                                        by framecalc using hm2⟩
                                      rw [hpk2, hpk1]
                                      exact walkScrPrefixPres_trans hpre_sat
                                        (walkScrPrefixPres_trans
                                          (walkScrPrefixPres_set_ge
                                            (connect_upos_ge hsc h5ncl hcb_lt))
                                          (walkScrPrefixPres_set_ge
                                            (connect_unsat_ge hsc h5ncl hult)))
                                  · ftactic =>
                                      exact ⟨pk0, by omega, hpre_sat, by framecalc using hmsat⟩
                                  · ftactic =>
                                      exact ⟨pk0, by omega, hpre_sat, by framecalc using hmsat⟩)))
              (fun _ hJs_sc => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact connect_loop1_bin_wp hcv_le hvals_len hwv_len htrc_len htrcL h2cv hmL
                        fun sc' trc' m' ht' hm' => hJs_sc (sc', ()) m' ⟨trc', ht', hm'⟩
                  · ftactic =>
                      exact connect_loop1_large_wp hcv_le hal_lt hvals_len hwv_len har_len hal_le
                        htrc_len htrcL h2cv hmL
                        fun sc' trc' m' ht' hm' => hJs_sc (sc', ()) m' ⟨trc', ht', hm'⟩)
        · ftactic => exact hrest ulen cb trcL scrL mL htrcL hscrL hpreL hulen_le hmL)

end LeanQbe.T.Examples.Kissat.Proofs.Walk
