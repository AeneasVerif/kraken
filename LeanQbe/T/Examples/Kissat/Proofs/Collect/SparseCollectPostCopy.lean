/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_impl
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectPost
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Post-Copy Continuation Combinators & Proofs (`Proofs.Collect.SparseCollectPostCopy`)

Extracted from `kissat_sparse_collect_impl` so every module stays `<= 1,500` lines and every
declaration `<= 450` lines.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.rankHyps true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Classical
open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Post-Copy QBE AST Shorthands -/

public abbrev qTrunc8 (a : Arg Val i32) (k : Tup Val [i8] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (a, ()) } k

public abbrev qSext8 (a : Val i8) (k : Tup Val [i32] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var a, ()) } k

public abbrev postCopyRsnCheckAst (arPtr valsPtr rsnsPtr cv src dst first_red : Val i64)
    (hdr0 nhdr ld_8 p_v : Val i32) (at_root : Val Ty.bool) (p_46 : Val i32)
    (Js : Cont [i32]) (Js_3 : Cont []) : Expr Val Cont [i64] :=
  qZext p_v fun p_48 =>
  qCmp .ult (Arg.var p_48.fst) (Arg.var cv) fun p_49 =>
  Expr.jnz (Arg.var p_49.fst)
    (qZext ld_8 fun p_50 =>
     qAdd (Arg.var valsPtr) (Arg.var p_50.fst) fun p_51 =>
     Expr.load i8 (Arg.var p_51.fst) fun ld_9 =>
     qTrunc8 (Arg.imm 0) fun p_52 =>
     qSext8 ld_9 fun p_53 =>
     qSext8 p_52.fst fun p_54 =>
     qCmp32 .sgt (Arg.var p_53.fst) (Arg.var p_54.fst) fun p_55 =>
     Expr.jnz (Arg.var p_55.fst)
       (qZext p_v fun p_56 =>
        qIdx (Arg.var rsnsPtr) (Arg.var p_56.fst) fun p_58 =>
        Expr.load i32 (Arg.var p_58.fst) fun ld_10 =>
        qZext ld_10 fun p_59 =>
        qCmp .eq (Arg.var p_59.fst) (Arg.var src) fun p_60 =>
        Expr.jnz (Arg.var p_60.fst)
          (qZext p_v fun p_rv =>
           qIdx (Arg.var rsnsPtr) (Arg.var p_rv.fst) fun p_rp =>
           qTrunc dst fun p_61 =>
           Expr.store (Arg.var p_61.fst) (Arg.var p_rp.fst)
             (Expr.group
               (fun (_ : Tup Cont [[]]) =>
                 Blocks.cons
                   (fun (_ : Tup Val []) => Expr.jump Js (Arg.var p_46, ()))
                   Blocks.nil)
               fun Js =>
               Expr.jnz (Arg.var at_root) (Expr.jump Js.fst ())
                 (Expr.group
                   (fun (_ : Tup Cont [[]]) =>
                     Blocks.cons
                       (fun (_ : Tup Val []) =>
                         qIdx (Arg.var arPtr) (Arg.var dst) fun p_dp =>
                         qOr32 (Arg.var nhdr) (Arg.imm 2097152) fun p_62 =>
                         Expr.store (Arg.var p_62.fst) (Arg.var p_dp.fst)
                           (Expr.jump Js.fst ()))
                       Blocks.nil)
                   fun Js_4 =>
                   qCmp .ne (Arg.var first_red) (Arg.imm 4294967295) fun p_nf =>
                   Expr.jnz (Arg.var p_nf.fst) (Expr.jump Js_4.fst ())
                     (qAnd32 (Arg.var hdr0) (Arg.imm 4194304) fun p_hr2 =>
                      qCmp32 .ne (Arg.var p_hr2.fst) (Arg.imm 0) fun p_hb2 =>
                      Expr.jnz (Arg.var p_hb2.fst) (Expr.jump Js_4.fst ())
                        (Expr.jump Js.fst ())))))
          (Expr.jump Js_3 ()))
       (Expr.jump Js_3 ()))
    (Expr.jump Js_3 ())

public abbrev postCopyRsnStepAst (arPtr valsPtr rsnsPtr cv src dst first_red : Val i64)
    (hdr0 nhdr st32 : Val i32) (at_root : Val Ty.bool)
    (Js_b Js_2 : Cont [i32]) (p_46 : Val i32) : Expr Val Cont [i64] :=
  qCmp32 .ult (Arg.var p_46) (Arg.var st32) fun p_b =>
  Expr.jnz (Arg.var p_b.fst)
    (qAdd (Arg.var dst) (Arg.imm 3) fun p_d3 =>
     qZext p_46 fun p_47 =>
     qAdd (Arg.var p_d3.fst) (Arg.var p_47.fst) fun p_i =>
     qIdx (Arg.var arPtr) (Arg.var p_i.fst) fun p_ptr =>
     Expr.load i32 (Arg.var p_ptr.fst) fun ld_8 =>
     qLshr1 ld_8 fun p_v =>
     Expr.group
       (fun (_ : Tup Cont [[]]) =>
         Blocks.cons
           (fun (_ : Tup Val []) =>
             qAdd32 (Arg.var p_46) (Arg.imm 1) fun p_n =>
             Expr.jump Js_2 (Arg.var p_n.fst, ()))
           Blocks.nil)
       fun Js_3 =>
       postCopyRsnCheckAst arPtr valsPtr rsnsPtr cv src dst first_red hdr0 nhdr
         ld_8 p_v.fst at_root p_46 Js_b Js_3.fst)
    (Expr.jump Js_b (Arg.var p_46, ()))

public abbrev postCopyRsnAst (arPtr valsPtr rsnsPtr cv src dst first_red : Val i64)
    (hdr0 nhdr st32 : Val i32) (at_root : Val Ty.bool) (Js : Cont []) :
    Expr Val Cont [i64] :=
  qAnd32 (Arg.var hdr0) (Arg.imm 2097152) fun p_44 =>
  qCmp32 .ne (Arg.var p_44.fst) (Arg.imm 0) fun p_45 =>
  Expr.jnz (Arg.var p_45.fst)
    (Expr.group
      (fun (_ : Tup Cont [[i32]]) =>
        Blocks.cons (fun (_ : Tup Val [i32]) => Expr.jump Js ()) Blocks.nil)
      fun Js =>
      Expr.group
        (fun (Js_2 : Tup Cont [[i32]]) =>
          Blocks.cons
            (fun p_46 =>
              postCopyRsnStepAst arPtr valsPtr rsnsPtr cv src dst first_red hdr0 nhdr st32
                at_root Js.fst Js_2.fst p_46.fst)
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ()))
    (Expr.jump Js ())

public abbrev postCopyPostHdrAst (arPtr valsPtr rsnsPtr cv src dst first_red irred redd : Val i64)
    (hdr0 nhdr st32 : Val i32) (nsrc : Val i64) (has_iar at_root new_unit : Val Ty.bool)
    (Js_loop : Cont [i64, i64, i64, i64, i64, Ty.bool, Ty.bool]) : Expr Val Cont [i64] :=
  Expr.group
    (fun (_ : Tup Cont [[]]) =>
      Blocks.cons
        (fun (_ : Tup Val []) =>
          Expr.group
            (fun (_ : Tup Cont [[i64, i64, i64, Ty.bool]]) =>
              Blocks.cons
                (fun p_45 =>
                  qAdd (Arg.var dst) (Arg.imm 3) fun p_46 =>
                  qZext st32 fun p_z =>
                  qAdd (Arg.var p_46.fst) (Arg.var p_z.fst) fun p_d =>
                  Expr.jump Js_loop (Arg.var nsrc, Arg.var p_d.fst, Arg.var p_45.fst,
                    Arg.var p_45.snd.fst, Arg.var p_45.snd.snd.fst,
                    Arg.var p_45.snd.snd.snd.fst, Arg.var new_unit, ()))
                Blocks.nil)
            fun Js =>
            qAnd32 (Arg.var hdr0) (Arg.imm 4194304) fun p_hr =>
            qCmp32 .ne (Arg.var p_hr.fst) (Arg.imm 0) fun p_hb =>
            Expr.jnz (Arg.var p_hb.fst)
              (Expr.group
                (fun (_ : Tup Cont [[i64]]) =>
                  Blocks.cons
                    (fun p_fr =>
                      qAdd (Arg.var redd) (Arg.imm 1) fun p_45 =>
                      Expr.jump Js.fst (Arg.var p_fr.fst, Arg.var irred,
                        Arg.var p_45.fst, Arg.var has_iar, ()))
                    Blocks.nil)
                fun Js =>
                qCmp .eq (Arg.var first_red) (Arg.imm 4294967295) fun p_eq =>
                Expr.jnz (Arg.var p_eq.fst)
                  (Expr.jump Js.fst (Arg.var dst, ()))
                  (Expr.jump Js.fst (Arg.var first_red, ())))
              (Expr.group
                (fun (_ : Tup Cont [[Ty.bool]]) =>
                  Blocks.cons
                    (fun p_iar =>
                      qAdd (Arg.var irred) (Arg.imm 1) fun p_45 =>
                      Expr.jump Js.fst (Arg.var first_red, Arg.var p_45.fst,
                        Arg.var redd, Arg.var p_iar.fst, ()))
                    Blocks.nil)
                fun Js =>
                qCmp .ne (Arg.var first_red) (Arg.imm 4294967295) fun p_ne =>
                Expr.jnz (Arg.var p_ne.fst)
                  (Expr.jump Js.fst (Arg.imm true, ()))
                  (Expr.jump Js.fst (Arg.var has_iar, ()))))
        Blocks.nil)
    fun Js =>
      postCopyRsnAst arPtr valsPtr rsnsPtr cv src dst first_red hdr0 nhdr st32 at_root Js.fst

public abbrev postCopyAst (arPtr valsPtr rsnsPtr cv src dst first_red irred redd st nsrc : Val i64)
    (hdr0 : Val i32) (has_iar at_root new_unit : Val Ty.bool)
    (Js_loop : Cont [i64, i64, i64, i64, i64, Ty.bool, Ty.bool]) : Expr Val Cont [i64] :=
  qTrunc st fun p =>
  qOr32 (Arg.imm 8388608) (Arg.imm 2097152) fun p_33 =>
  qNot32 (Arg.var p_33.fst) fun p_34 =>
  qAnd32 (Arg.var hdr0) (Arg.var p_34.fst) fun p_35 =>
  qIdx (Arg.var arPtr) (Arg.var dst) fun p_37 =>
  Expr.store (Arg.var p_35.fst) (Arg.var p_37.fst)
    (qAdd (Arg.var dst) (Arg.imm 1) fun p_38 =>
     qIdx (Arg.var arPtr) (Arg.var p_38.fst) fun p_40 =>
     Expr.store (t := i32) (Arg.imm 2) (Arg.var p_40.fst)
       (qAdd (Arg.var dst) (Arg.imm 2) fun p_41 =>
        qIdx (Arg.var arPtr) (Arg.var p_41.fst) fun p_43 =>
        Expr.store (Arg.var p.fst) (Arg.var p_43.fst)
          (postCopyPostHdrAst arPtr valsPtr rsnsPtr cv src dst first_red irred redd hdr0 p_35.fst
            p.fst nsrc has_iar at_root new_unit Js_loop)))

/-! ## 2. Post-Copy Reason-Update & Exit Proofs -/

private theorem postCopy_rsn_eq_src_of_c {h0 hPre : FullHdr} {vsPre vsL vsC : ArrVals}
    {src dst : BitVec 64} (hb0 : DenseHdrBounds h0)
    (hdst_src : dst.toNat ≤ src.toNat) (hsrc_lt : src.toNat < h0.arena_len.toNat)
    (hRm : SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src.toNat dst.toNat
      vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena)
    (idx : Nat) (hidx : idx < hPre.trail_end.toNat)
    (hC_eq : (vsC.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat =
      src.toNat) :
    vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
      BitVec.ofNat 32 src.toNat := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have _ := hb0.arena_len_le
  have hrm := hRm idx hidx; dsimp only at hrm
  let r0 := vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
  change (if r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32 then _ else _) at hrm
  by_cases hc1 : r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hc1] at hrm
    have hr0_tn : r0.toNat = src.toNat := by rw [← hC_eq, hrm]
    rcases hc1 with hff | hhi
    · rw [hff] at hr0_tn; have : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl; omega
    · exact absurd ((bv32_lt_highbit_iff r0).mp (by omega)) hhi
  · rw [ite_eq_right hc1] at hrm
    by_cases hlt : r0.toNat < src.toNat
    · rw [ite_eq_left hlt] at hrm; omega
    · rw [ite_eq_right hlt] at hrm
      have hr0_tn : r0.toNat = src.toNat := by rw [← hC_eq, hrm]
      exact BitVec.eq_of_toNat_eq (by rw [hr0_tn, bv32_ofNat_toNat (by omega)])

private theorem postCopy_c_eq_src_of_rsn {h0 hPre : FullHdr} {vsPre vsL vsC : ArrVals}
    {src dst : BitVec 64} (hb0 : DenseHdrBounds h0)
    (hsrc_lt : src.toNat < h0.arena_len.toNat)
    (hRm : SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src.toNat dst.toNat
      vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena)
    (idx : Nat) (hidx : idx < hPre.trail_end.toNat)
    (hEq : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
      BitVec.ofNat 32 src.toNat) :
    vsC.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
      BitVec.ofNat 32 src.toNat := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have _ := hb0.arena_len_le
  have hrm := hRm idx hidx; dsimp only at hrm
  have hsrc_lt8 : src.toNat < 0x80000000 := by omega
  have hsrc_lg : (BitVec.ofNat 32 src.toNat &&& 0x80000000#32) = 0#32 :=
    (bv32_lt_highbit_iff _).mp (by rw [bv32_ofNat_toNat (by omega)]; exact hsrc_lt8)
  have hsrc_ne : BitVec.ofNat 32 src.toNat ≠ 0xFFFFFFFF#32 := fun hff => by
    have := congrArg BitVec.toNat hff
    have hff_tn : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
    rw [bv32_ofNat_toNat (by omega), hff_tn] at this; omega
  rw [hEq, ite_eq_right (fun hc => hc.elim hsrc_ne (fun h0 => h0 hsrc_lg)),
    ite_eq_right (fun hlt => by rw [bv32_ofNat_toNat (by omega)] at hlt; omega)] at hrm
  exact hrm

public theorem postCopy_no_dst_of_ne {h0 hPre : FullHdr} {vsPre vsL vsC : ArrVals}
    {start : Nat} {src dst : BitVec 64}
    (hb0 : DenseHdrBounds h0) (_hpre_al : hPre.arena_len = h0.arena_len)
    (_hpre_eq : hPre = h0) (_hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_lt : src.toNat < h0.arena_len.toNat)
    (hposL : 0 < h0.cur_level.toNat →
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena)
    (idx : Nat) (hidx : idx < hPre.trail_end.toNat)
    (hno_src : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
      BitVec.ofNat 32 src.toNat)
    (hp0 : 0 < h0.cur_level.toNat) :
    (vsC.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠
      dst.toNat := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have hdst_lt8 : dst.toNat < 0x80000000 := by have := hb0.arena_len_le; omega
  intro heq
  have hrm := hposL hp0 idx hidx
  dsimp only at hrm
  by_cases hc1 : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
      0xFFFFFFFF#32 ∨
      (vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
        0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hc1] at hrm
    rw [hrm] at heq
    rcases hc1 with hff | hhi
    · rw [hff] at heq; have : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl; omega
    · have hge := mt (bv32_lt_highbit_iff _).mp hhi; omega
  · rw [ite_eq_right hc1] at hrm
    by_cases hlt : (vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD
        0xFFFFFFFF#32).toNat < src.toNat
    · rw [ite_eq_left hlt] at hrm; omega
    · rw [ite_eq_right hlt] at hrm
      rw [hrm] at heq
      have hr0_eq : (vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32).toNat = src.toNat := by omega
      exact hno_src (BitVec.eq_of_toNat_eq (by
        rw [hr0_eq, bv32_ofNat_toNat (by omega)]))

private abbrev PostRsnInv (hp : BitVec 64) (F_cur : List (List Nat))
    (h0 hPre hC : FullHdr) (vsPre vsL vsC : ArrVals) (_arH : List (BitVec 32))
    (R : Mem 64 → Prop) (src dst first_red st : BitVec 64) (hdr0 : BitVec 32)
    (mR : Mem 64) : Prop :=
  ∃ arR rsnsR : List (BitVec 32),
    arR.length = h0.arena_cap.toNat ∧ rsnsR.length = h0.max_vars.toNat ∧
    (∀ i < dst.toNat, arR[i]? = vsC.arena[i]?) ∧
    (∀ j, dst.toNat + 3 + st.toNat ≤ j → arR[j]? = vsC.arena[j]?) ∧
    CompactPrefixOk F_cur h0.cur_vars.toNat (dst.toNat + 3 + st.toNat) arR ∧
    dst.toNat ∈ arenaClauseRefs arR (dst.toNat + 3 + st.toNat) ∧
    (arenaClauseRefs arR (dst.toNat + 3 + st.toNat) =
      arenaClauseRefs vsL.arena dst.toNat ++ [dst.toNat] ∧
      (∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
        arenaClauseGarb arR r = arenaClauseGarb vsL.arena r ∧
        arenaClauseLits arR r = arenaClauseLits vsL.arena r) ∧
      arenaClauseGarb arR dst.toNat = false ∧
      (0 < h0.cur_level.toNat →
        arenaClauseLits arR dst.toNat = arenaClauseLits vsPre.arena src.toNat)) ∧
    (arR[dst.toNat]?.getD 0#32 &&& 0x00880000#32) = 0#32 ∧
    (arR[dst.toNat]?.getD 0#32 &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32) ∧
    (arR[dst.toNat + 2]?.getD 0#32).toNat = st.toNat ∧
    (0 < h0.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
        BitVec.ofNat 32 src.toNat →
      rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        vsC.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32) ∧
    (0 < h0.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 src.toNat →
      rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 dst.toNat) ∧
    (h0.cur_level = 0#64 → rsnsR = vsC.reason) ∧
    (0 < h0.cur_level.toNat →
      (first_red ≠ 0xFFFFFFFF#64 ∨ (hdr0 &&& 0x00400000#32) ≠ 0#32) →
      ∀ idx < hPre.trail_end.toNat,
        (rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat = dst.toNat →
        (arR[dst.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
        ∃ j < (arR[dst.toNat + 2]?.getD 0#32).toNat,
          let lit := (arR[dst.toNat + 3 + j]?.getD 0#32).toNat
          lit / 2 = (vsPre.trail[idx]?.getD 0#32).toNat / 2 ∧
          vsC.values[lit]?.getD 0#8 = 1#8) ∧
    (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs ((vsC.set .arena arR).set .reason rsnsR) ⋆ R)
      mR

private theorem postCopy_rsn_hit_mk {F0 : CNF Nat} {start : Nat}
    (hp : BitVec 64) (F_cur : List (List Nat))
    (h0 hPre hC : FullHdr) (vs0 vsPre vsL vsC : ArrVals) (arH : List (BitVec 32))
    (R : Mem 64 → Prop) (src dst first_red st : BitVec 64) (hdr0 lit : BitVec 32)
    (i : Nat) (hb0 : DenseHdrBounds h0) (hcapC : hC.arena_cap = h0.arena_cap)
    (hC_mv : hC.max_vars = h0.max_vars) (hcvC : hC.cur_vars = h0.cur_vars)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_al : hPre.arena_len = h0.arena_len)
    (hpre_eq : hPre = h0) (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_lt : src.toNat < h0.arena_len.toNat) (hhdr_orig : hdr0 = arenaHdr vsPre.arena src.toNat)
    (hng_src : arenaClauseGarb vsPre.arena src.toNat = false)
    (hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hrootC : h0.cur_level = 0#64 → start = 0 ∧
      CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
      BinOnlyWatchesInv F_cur hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk ∧
      (∀ _ : Bool, True))
    (hposL : 0 < h0.cur_level.toNat →
      vsC.values = vs0.values ∧ vsC.level = vs0.level ∧ vsC.trail = vs0.trail ∧
      vsC.trail_pos = vs0.trail_pos ∧ hC.trail_end = h0.trail_end ∧ hC.unflushed = h0.unflushed ∧
      vsPre.values = vs0.values ∧
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena)
    (hnew3 : 3 ≤ st.toNat) (hfit : dst.toNat + 3 + st.toNat ≤ h0.arena_cap.toNat)
    (harH_len : arH.length = hC.arena_cap.toNat)
    (hpreH : ∀ k < dst.toNat, arH[k]? = vsC.arena[k]?)
    (hbodyH : ∀ j, dst.toNat + 3 + st.toNat ≤ j → arH[j]? = vsC.arena[j]?)
    (harH_0 : arH[dst.toNat]? = some (hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)))
    (hszH : (arH[dst.toNat + 2]?.getD 0#32).toNat = st.toNat)
    (hcmpH : CompactPrefixOk F_cur h0.cur_vars.toNat (dst.toNat + 3 + st.toNat) arH)
    (hdst_inH : dst.toNat ∈ arenaClauseRefs arH (dst.toNat + 3 + st.toNat))
    (happH : arenaClauseRefs arH (dst.toNat + 3 + st.toNat) =
        arenaClauseRefs vsL.arena dst.toNat ++ [dst.toNat] ∧
      (∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
        arenaClauseGarb arH r = arenaClauseGarb vsL.arena r ∧
        arenaClauseLits arH r = arenaClauseLits vsL.arena r) ∧
      arenaClauseGarb arH dst.toNat = false ∧
      (0 < h0.cur_level.toNat →
        arenaClauseLits arH dst.toNat = arenaClauseLits vsPre.arena src.toNat))
    (hflH : (arH[dst.toNat]?.getD 0#32 &&& 0x00880000#32) = 0#32)
    (hredH : (arH[dst.toNat]?.getD 0#32 &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32))
    (hi_lt : i < st.toNat) (hdi_lt : dst.toNat + 3 + i < arH.length)
    (hlit_def : lit = arH[dst.toNat + 3 + i]'hdi_lt)
    (hlit_lt2 : lit.toNat < 2 * h0.cur_vars.toNat) (hlit_v : lit.toNat < vsC.values.length)
    (hsgt_t : (0#32).slt ((vsC.values[lit.toNat]'hlit_v).signExtend 32) = true)
    (hrs_v : (lit >>> 1#32).toNat < vsC.reason.length)
    (hrs_eq : (vsC.reason[(lit >>> 1#32).toNat]'hrs_v).toNat = src.toNat)
    (hrelC_cl : hC.cur_level = h0.cur_level) :
    0 < h0.cur_level.toNat ∧
    let rsnsR := vsC.reason.set (lit >>> 1#32).toNat (BitVec.ofNat 32 dst.toNat)
    let nhdr := hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)
    let arR := arH.set dst.toNat (nhdr ||| 0x00200000#32)
    (∀ mM, (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs
        ((vsC.set .arena arR).set .reason rsnsR) ⋆ R) mM →
      PostRsnInv hp F_cur h0 hPre hC vsPre vsL vsC arH R src dst first_red st hdr0 mM) ∧
    (first_red = 0xFFFFFFFF#64 → (hdr0 &&& 0x00400000#32) = 0#32 → ∀ mM,
      (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs
        ((vsC.set .arena arH).set .reason rsnsR) ⋆ R) mM →
      PostRsnInv hp F_cur h0 hPre hC vsPre vsL vsC arH R src dst first_red st hdr0 mM) := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt0 : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have hlen_lt0 : h0.arena_len.toNat ≤ h0.arena_cap.toNat := hb0.arena_len_le
  have harH_l0 : arH.length = h0.arena_cap.toNat := by rw [← hcapC]; exact harH_len
  have hrs_len0 : vsC.reason.length = h0.max_vars.toNat := by
    rw [← hC_mv]; exact hlenC .reason (by decide)
  have hcl0 : h0.cur_level ≠ 0#64 := fun hcl0 => by
    let _ := harH_0
    have hwC0 := (hrootC hcl0).2.1
    have hrs_g : (vsC.reason[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat := by
      rw [← lit_ushiftRight_one, List.getElem?_eq_getElem hrs_v, Option.getD_some]
      exact hrs_eq
    exact sweep_rsn_hit_false_at_root hwC0 (hrelC_cl.trans hcl0) (by omega)
      (hcvC ▸ hlit_lt2) hlit_v (by simpa using hsgt_t) hrs_g
  have hp0 : 0 < h0.cur_level.toNat := by
    have := h0.cur_level.isLt; exact Nat.pos_of_ne_zero fun hz => hcl0 (BitVec.eq_of_toNat_eq hz)
  obtain ⟨hCv0, _, _, _, _, _, hPv0, hRm⟩ := hposL hp0
  have hval_1 : vsPre.values[lit.toNat]?.getD 0#8 = 1#8 := by
    have hd := hwPre.vals_domain lit.toNat (by rw [hpre_eq]; exact hlit_lt2)
    have hget : vsPre.values[lit.toNat]?.getD 0#8 = vsC.values[lit.toNat]'hlit_v := by
      rw [hPv0, ← hCv0, List.getElem?_eq_getElem hlit_v, Option.getD_some]
    rw [hget] at hd ⊢; exact (sc_bv8_dom_gt0 hd).mp (by simpa using hsgt_t)
  obtain ⟨idx0, hidx0_b, htl0⟩ :=
    (hwPre.vals_true_iff lit.toNat (by rw [hpre_eq]; exact hlit_lt2)).mp hval_1
  have hv0_eq : (vsPre.trail[idx0]?.getD 0#32).toNat / 2 = (lit >>> 1#32).toNat := by
    rw [htl0, lit_ushiftRight_one]
  have hrs_src0 : vsPre.reason[(vsPre.trail[idx0]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
      BitVec.ofNat 32 src.toNat := by
    refine postCopy_rsn_eq_src_of_c hb0 hdst_src hsrc_lt hRm idx0 hidx0_b ?_
    rw [hv0_eq, List.getElem?_eq_getElem hrs_v, Option.getD_some]; exact hrs_eq
  let rsnsR := vsC.reason.set (lit >>> 1#32).toNat (BitVec.ofNat 32 dst.toNat)
  have hrsR_len : rsnsR.length = h0.max_vars.toNat := by simp [rsnsR, hrs_len0]
  have hrs_lt_fn : ∀ idx < hPre.trail_end.toNat,
      vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
        BitVec.ofNat 32 src.toNat →
      rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        vsC.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 :=
      fun idx hidx hne => by
    have hne_v : (vsPre.trail[idx]?.getD 0#32).toNat / 2 ≠ (lit >>> 1#32).toNat := fun he => by
      rw [he, ← hv0_eq] at hne; exact hne hrs_src0
    dsimp only [rsnsR]; rw [List.getElem?_set_ne hne_v.symm]
  have huniq : ∀ idx < hPre.trail_end.toNat,
      vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 src.toNat →
      idx = idx0 ∧ (vsPre.trail[idx]?.getD 0#32).toNat / 2 = (lit >>> 1#32).toNat :=
      fun idx hidx heq => by
    have h1 := coreWitnessInv_reason_unique hwPre hidx hidx0_b (src := src.toNat) (by omega)
      (by rw [heq]) (by rw [hrs_src0])
    exact ⟨h1, h1 ▸ hv0_eq⟩
  have hrs_src_fn : ∀ idx < hPre.trail_end.toNat,
      vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 src.toNat →
      rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 dst.toNat := fun idx hidx heq => by
    rw [(huniq idx hidx heq).2]
    dsimp only [rsnsR]; rw [List.getElem?_set_self (by omega), Option.getD_some]
  have hrs_r0_f : h0.cur_level = 0#64 → rsnsR = vsC.reason := fun hz => absurd hz hcl0
  let nhdr := hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)
  let arR := arH.set dst.toNat (nhdr ||| 0x00200000#32)
  have hlen_lt0 : h0.arena_len.toNat ≤ h0.arena_cap.toNat := hb0.arena_len_le
  refine ⟨hp0, fun mM hmM => ?_, fun hfr_e hred_e mM hmM => ?_⟩
  · have harH_00 : (nhdr &&& 0x00800000#32) = 0#32 ∧ (nhdr &&& 0x00080000#32) = 0#32 := by
      have hng0 : (hdr0 &&& 0x00080000#32) = 0#32 := by
        rw [hhdr_orig]; unfold arenaClauseGarb arenaHdr at hng_src
        unfold arenaHdr; simpa [bne_iff_ne] using hng_src
      have hm1 : ~~~(0x00800000#32 ||| 0x00200000#32) &&& 0x00800000#32 = 0#32 := rfl
      have hm2 : ~~~(0x00800000#32 ||| 0x00200000#32) &&& 0x00080000#32 = 0x00080000#32 := rfl
      refine ⟨?_, ?_⟩
      · dsimp only [nhdr]; rw [BitVec.and_assoc, hm1, BitVec.and_zero]
      · dsimp only [nhdr]; rw [BitVec.and_assoc, hm2]; exact hng0
    have hsh_s : ((nhdr ||| 0x00200000#32) &&& 0x00800000#32) = 0#32 := by
      rw [BitVec.and_or_distrib_right, harH_00.1]; decide
    have hgb_s : ((nhdr ||| 0x00200000#32) &&& 0x00080000#32) = 0#32 := by
      rw [BitVec.and_or_distrib_right, harH_00.2]; decide
    obtain ⟨hcmpR, hrefsR, hclR⟩ := compactPrefix_set_hdr_at_ref hcmpH
      (by rw [harH_l0]; omega) hdst_inH hsh_s hgb_s
    have harR_0 : arR[dst.toNat]? = some (nhdr ||| 0x00200000#32) := by
      dsimp only [arR]; rw [List.getElem?_set_self (by rw [harH_l0]; omega)]
    have harR_fl : ((nhdr ||| 0x00200000#32) &&& 0x00880000#32) = 0#32 := by
      rw [show (0x00880000#32 : BitVec 32) = 0x00800000#32 ||| 0x00080000#32 from rfl,
        BitVec.and_or_distrib_left, hsh_s, hgb_s]; decide
    have harR_rd : ((nhdr ||| 0x00200000#32) &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32) := by
      have hm3 : ~~~(0x00800000#32 ||| 0x00200000#32) &&& 0x00400000#32 = 0x00400000#32 := rfl
      have h03 : (0x00200000#32 &&& 0x00400000#32) = 0#32 := rfl
      rw [BitVec.and_or_distrib_right, h03, BitVec.or_zero]
      dsimp only [nhdr]; rw [BitVec.and_assoc, hm3]
    refine ⟨arR, rsnsR, by simp [arR, harH_l0], hrsR_len,
      fun k hk => by dsimp only [arR]; rw [List.getElem?_set_ne (by omega)]; exact hpreH k hk,
      fun k hk => by dsimp only [arR]; rw [List.getElem?_set_ne (by omega)]; exact hbodyH k hk,
      hcmpR, by rw [hrefsR]; exact hdst_inH,
      ⟨by rw [hrefsR, happH.1],
        fun r hr => ⟨(hclR r (happH.1 ▸ List.mem_append_left _ hr)).2.1.trans
          (hcmpH.no_shrk_garb r (happH.1 ▸ List.mem_append_left _ hr)).2.symm |>.trans
            (happH.2.1 r hr).1,
          (hclR r (happH.1 ▸ List.mem_append_left _ hr)).2.2.trans (happH.2.1 r hr).2⟩,
        by unfold arenaClauseGarb arenaHdr; simp [harR_0, hgb_s],
        fun hp0' => by rw [← happH.2.2.2 hp0']; exact (hclR dst.toNat hdst_inH).2.2⟩,
      by rw [harR_0, Option.getD_some]; exact harR_fl,
      by rw [harR_0, Option.getD_some]; exact harR_rd,
      by dsimp only [arR]; rw [List.getElem?_set_ne (by omega)]; exact hszH,
      fun _ => hrs_lt_fn, fun _ => hrs_src_fn, hrs_r0_f, fun _ _ idx hidx heq => by
        have hdst_eq : (rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32).toNat = dst.toNat := heq
        have hidx_is : idx = idx0 := by
          by_cases hvs : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD
              0xFFFFFFFF#32 = BitVec.ofNat 32 src.toNat
          · exact (huniq idx hidx hvs).1
          · have hne_d := postCopy_no_dst_of_ne hb0 hpre_al hpre_eq hst_dst hdst_src hsrc_lt
              (fun hp => (hposL hp).2.2.2.2.2.2.2)
              idx hidx hvs hp0
            exfalso; rw [hrs_lt_fn idx hidx hvs] at hdst_eq; exact hne_d hdst_eq
        subst hidx_is
        have harR_rsn : (arR[dst.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 := by
          have hm4 : (nhdr ||| 0x00200000#32) &&& 0x00200000#32 = 0x00200000#32 := by
            have hm4a : ~~~(0x00800000#32 ||| 0x00200000#32) &&& 0x00200000#32 = 0#32 := rfl
            rw [BitVec.and_or_distrib_right]; dsimp only [nhdr]
            rw [BitVec.and_assoc, hm4a, BitVec.and_zero, BitVec.zero_or]; rfl
          rw [harR_0, Option.getD_some, hm4]; decide
        have harR_sz : (arR[dst.toNat + 2]?.getD 0#32).toNat = st.toNat := by
          dsimp only [arR]; rw [List.getElem?_set_ne (by omega)]; exact hszH
        refine ⟨harR_rsn, i, harR_sz ▸ hi_lt, ?_⟩
        have harR_i : (arR[dst.toNat + 3 + i]?.getD 0#32).toNat = lit.toNat := by
          dsimp only [arR]; rw [List.getElem?_set_ne (by omega),
            List.getElem?_eq_getElem hdi_lt, Option.getD_some, hlit_def]
        rw [harR_i, htl0]; exact ⟨rfl, by rw [hPv0, ← hCv0] at hval_1; exact hval_1⟩, hmM⟩
  · exact ⟨arH, rsnsR, harH_l0, hrsR_len, hpreH, hbodyH, hcmpH, hdst_inH, happH, hflH, hredH,
      hszH, fun _ => hrs_lt_fn, fun _ => hrs_src_fn, hrs_r0_f,
      fun _ hm => hm.elim (fun h => absurd hfr_e h) (fun h => absurd hred_e h), hmM⟩

private theorem postCopy_rsn_check_wp (Γ : Env) (hp : BitVec 64) (mH : Mem 64)
    (Q : Post [i64]) (X : XPost) (h0 hPre hC : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat))
    (vs0 vsPre vsL vsC : ArrVals) (arH : List (BitVec 32)) (R : Mem 64 → Prop)
    (start : Nat) (src dst first_red st : BitVec 64) (hdr0 lit : BitVec 32) (i : Nat)
    (B : Cont [i32]) (Js_3 : Cont [])
    (hb0 : DenseHdrBounds h0) (hcapC : hC.arena_cap = h0.arena_cap)
    (hC_mv : hC.max_vars = h0.max_vars) (hcvC : hC.cur_vars = h0.cur_vars)
    (hrelC_cl : hC.cur_level = h0.cur_level)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_al : hPre.arena_len = h0.arena_len)
    (hpre_eq : hPre = h0) (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_lt : src.toNat < h0.arena_len.toNat) (hhdr_orig : hdr0 = arenaHdr vsPre.arena src.toNat)
    (hng_src : arenaClauseGarb vsPre.arena src.toNat = false)
    (hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hrootC : h0.cur_level = 0#64 → start = 0 ∧
      CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
      BinOnlyWatchesInv F_cur hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk ∧
      (∀ _ : Bool, True))
    (hposL : 0 < h0.cur_level.toNat →
      vsC.values = vs0.values ∧ vsC.level = vs0.level ∧ vsC.trail = vs0.trail ∧
      vsC.trail_pos = vs0.trail_pos ∧ hC.trail_end = h0.trail_end ∧ hC.unflushed = h0.unflushed ∧
      vsPre.values = vs0.values ∧
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena)
    (hnew3 : 3 ≤ st.toNat) (hfit : dst.toNat + 3 + st.toNat ≤ h0.arena_cap.toNat)
    (harH_len : arH.length = hC.arena_cap.toNat)
    (hpreH : ∀ k < dst.toNat, arH[k]? = vsC.arena[k]?)
    (hbodyH : ∀ j, dst.toNat + 3 + st.toNat ≤ j → arH[j]? = vsC.arena[j]?)
    (harH_0 : arH[dst.toNat]? = some (hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)))
    (hszH : (arH[dst.toNat + 2]?.getD 0#32).toNat = st.toNat)
    (hcmpH : CompactPrefixOk F_cur h0.cur_vars.toNat (dst.toNat + 3 + st.toNat) arH)
    (hdst_inH : dst.toNat ∈ arenaClauseRefs arH (dst.toNat + 3 + st.toNat))
    (happH : arenaClauseRefs arH (dst.toNat + 3 + st.toNat) =
        arenaClauseRefs vsL.arena dst.toNat ++ [dst.toNat] ∧
      (∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
        arenaClauseGarb arH r = arenaClauseGarb vsL.arena r ∧
        arenaClauseLits arH r = arenaClauseLits vsL.arena r) ∧
      arenaClauseGarb arH dst.toNat = false ∧
      (0 < h0.cur_level.toNat →
        arenaClauseLits arH dst.toNat = arenaClauseLits vsPre.arena src.toNat))
    (hflH : (arH[dst.toNat]?.getD 0#32 &&& 0x00880000#32) = 0#32)
    (hredH : (arH[dst.toNat]?.getD 0#32 &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32))
    (hi_lt : i < st.toNat) (hdi_lt : dst.toNat + 3 + i < arH.length)
    (hlit_def : lit = arH[dst.toNat + 3 + i]'hdi_lt)
    (hmH : (Eq (hC.At hp) ⋆ array (t := i32) hC.arena arH ⋆ array (t := i8) hC.values vsC.values ⋆
      array (t := i32) hC.reason vsC.reason ⋆
      ArrSet hC (sparseCollectArrs.filter (· ∉ [.arena, .values, .reason]))
        (vsC.set .arena arH) ⋆ R) mH)
    (hB : ∀ mR, PostRsnInv hp F_cur h0 hPre hC vsPre vsL vsC arH R src dst first_red st
      hdr0 mR → B (BitVec.ofNat 32 i, ()) mR)
    (hJs3 : ∀ mJ, (mJ = mH ∧
        ∀ idx < hPre.trail_end.toNat, 0 < h0.cur_level.toNat →
          vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
            BitVec.ofNat 32 src.toNat →
          (vsPre.trail[idx]?.getD 0#32).toNat ≠ lit.toNat) → Js_3 () mJ) :
    wp Γ Q X
      (postCopyRsnCheckAst hC.arena hC.values hC.reason hC.cur_vars src dst first_red hdr0
        (hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)) lit (lit >>> 1#32)
        (decide (h0.cur_level = 0#64)) (BitVec.ofNat 32 i) B Js_3) mH := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt0 : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have hmax29 : h0.max_vars.toNat < 2 ^ 29 := by have := hb0.max_vars_lt; omega
  have harH_l0 : arH.length = h0.arena_cap.toNat := by rw [← hcapC]; exact harH_len
  have hrs_len0 : vsC.reason.length = h0.max_vars.toNat := by
    rw [← hC_mv]; exact hlenC .reason (by decide)
  have hval_len0 : vsC.values.length = 2 * h0.max_vars.toNat := by
    rw [← hC_mv]; exact hlenC .values (by decide)
  have pack_avr : ∀ (ar' rsns' : List (BitVec 32)) (m' : Mem 64),
      (Eq (hC.At hp) ⋆ array (t := i32) hC.arena ar' ⋆ array (t := i8) hC.values vsC.values ⋆
        array (t := i32) hC.reason rsns' ⋆
        ArrSet hC (sparseCollectArrs.filter (· ∉ [.arena, .values, .reason]))
          (vsC.set .arena arH) ⋆ R) m' →
      (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs
        ((vsC.set .arena ar').set .reason rsns') ⋆ R) m' := by
    intro ar' rsns' m' hm'
    have hrest_eq : ArrSet hC (sparseCollectArrs.filter (· ∉ [.arena, .values, .reason]))
          (vsC.set .arena arH) =
        ArrSet hC (sparseCollectArrs.filter (· ∉ [.arena, .values, .reason]))
          ((vsC.set .arena ar').set .reason rsns') :=
      ArrSet.congr_vals fun a ha => by
        have hnin : a ∉ ([.arena, .values, .reason] : List ArrayFieldTag) := by
          simpa using (List.mem_filter.mp ha).2
        have ha1 : a ≠ .arena := fun e => by subst e; exact hnin (by decide)
        have ha2 : a ≠ .reason := fun e => by subst e; exact hnin (by decide)
        exact (ArrVals.get_set_ne vsC ha1 arH).trans
          ((ArrVals.get_set_ne _ ha2 rsns').trans (ArrVals.get_set_ne vsC ha1 ar')).symm
    rw [ArrSet.carve [.arena, .values, .reason] (by decide) (by decide) (by decide), ← hrest_eq]
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr]
    dsimp only [ArrVals.get, ArrVals.set]
    framecalc using hm'
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hv_lt : (lit >>> 1#32).toNat < h0.cur_vars.toNat := by
          have hc_lt : BitVec.setWidth 64 (lit >>> 1#32) < hC.cur_vars := by assumption
          rw [hcvC] at hc_lt; bv_omega
        have hlit_lt2 : lit.toNat < 2 * h0.cur_vars.toNat := by
          rw [lit_ushiftRight_one] at hv_lt; omega
        have hlit_v : lit.toNat < vsC.values.length := by have := hb0.cur_vars_le; omega
        have hrs_v : (lit >>> 1#32).toNat < vsC.reason.length := by
          rw [hrs_len0]; have := hb0.cur_vars_le; omega
        have hval_b : (BitVec.setWidth 64 lit).toNat < vsC.values.length := by bv_omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hsgt_t : (0#32).slt ((vsC.values[lit.toNat]'hlit_v).signExtend 32) = true := by
                assumption
              have hrs_eq : (vsC.reason[(lit >>> 1#32).toNat]'hrs_v).toNat = src.toNat := by
                have hc_eq : BitVec.setWidth 64
                    (vsC.reason[lit.toNat / 2]'(by rw [← lit_ushiftRight_one]; exact hrs_v)) =
                    src := by assumption
                have h1 : (vsC.reason[lit.toNat / 2]'(by
                    rw [← lit_ushiftRight_one]; exact hrs_v)).toNat = src.toNat := by bv_omega
                simpa only [lit_ushiftRight_one] using h1
              obtain ⟨hp0, harR_mk, hnohdr_mk⟩ := postCopy_rsn_hit_mk hp F_cur h0 hPre hC vs0 vsPre
                vsL vsC arH R src dst first_red st hdr0 lit i hb0 hcapC hC_mv hcvC hwPre hpre_al
                hpre_eq hst_dst hdst_src hsrc_lt hhdr_orig hng_src hlenC hrootC hposL hnew3 hfit
                harH_len hpreH hbodyH harH_0 hszH hcmpH hdst_inH happH hflH hredH hi_lt hdi_lt
                hlit_def hlit_lt2 hlit_v hsgt_t hrs_v hrs_eq hrelC_cl
              have hcl0 : h0.cur_level ≠ 0#64 :=
                fun hz => by rw [hz] at hp0; exact Nat.lt_irrefl 0 hp0
              have hdst_tr : BitVec.setWidth 32 dst = BitVec.ofNat 32 dst.toNat := by bv_omega
              have hidx0 : (dst * 4#64).toNat / 4 = dst.toNat := by bv_omega
              let rsnsR := vsC.reason.set (lit >>> 1#32).toNat (BitVec.ofNat 32 dst.toNat)
              refine wp_join0
                (fun mR => PostRsnInv hp F_cur h0 hPre hC vsPre vsL vsC arH R src dst first_red
                  st hdr0 mR)
                (fun _ _ hPost => by sym => fsteps_nogrp; ftactic => exact hPost)
                (fun Js_5 hJs5 => ?_)
              · apply wp_jnz_false (c := Arg.var (decide (h0.cur_level = 0#64)))
                  (decide_eq_false hcl0)
                refine wp_join0
                  (fun m4 => (Eq (hC.At hp) ⋆ array (t := i32) hC.arena arH ⋆
                    array (t := i8) hC.values vsC.values ⋆ array (t := i32) hC.reason rsnsR ⋆
                    ArrSet hC (sparseCollectArrs.filter (· ∉ [.arena, .values, .reason]))
                      (vsC.set .arena arH) ⋆ R) m4)
                  (fun _ _ _ => by
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine harR_mk _ (pack_avr _ _ _ ?_)
                        try rw [← hidx0]
                        framecalc)
                  (fun Js_4 hJs4 => ?_)
                · sym =>
                    fsteps_nogrp
                    · ftactic =>
                        dsimp only [rsnsR]; rw [← hdst_tr]; framecalc
                    · ftactic =>
                        dsimp only [rsnsR]; rw [← hdst_tr]; framecalc
                    · ftactic =>
                        have hfr_e : first_red = 0xFFFFFFFF#64 := by assumption
                        have hred_e : (hdr0 &&& 0x00400000#32) = 0#32 := by assumption
                        refine hnohdr_mk hfr_e hred_e _ (pack_avr _ _ _ ?_)
                        rw [← hdst_tr]; framecalc
          · ftactic =>
              have hne_s : (vsC.reason[(lit >>> 1#32).toNat]'hrs_v).toNat ≠ src.toNat := by
                have hc_eq : BitVec.setWidth 64
                    (vsC.reason[lit.toNat / 2]'(by rw [← lit_ushiftRight_one]; exact hrs_v)) ≠
                    src := by assumption
                have h1 : (vsC.reason[lit.toNat / 2]'(by
                    rw [← lit_ushiftRight_one]; exact hrs_v)).toNat ≠ src.toNat := by bv_omega
                simpa only [lit_ushiftRight_one] using h1
              refine ⟨rfl, fun idx hidx hp0 hEq heq => ?_⟩
              obtain ⟨_, _, _, _, _, _, _, hRm⟩ := hposL hp0
              have hlen_lt0 : h0.arena_len.toNat ≤ h0.arena_cap.toNat := hb0.arena_len_le
              have hC_s := postCopy_c_eq_src_of_rsn hb0 hsrc_lt hRm idx hidx hEq
              rw [heq, ← lit_ushiftRight_one, List.getElem?_eq_getElem hrs_v, Option.getD_some]
                at hC_s
              have h1 := congrArg BitVec.toNat hC_s
              rw [bv32_ofNat_toNat (by omega)] at h1; exact hne_s h1
          · ftactic =>
              have hle0 : ¬ (0#32).slt ((vsC.values[lit.toNat]'hlit_v).signExtend 32) = true :=
                Bool.eq_false_iff.mp (by assumption)
              refine ⟨rfl, fun idx hidx hp0 _ heq => ?_⟩
              obtain ⟨hCv0, _, _, _, _, _, hPv0, _⟩ := hposL hp0
              have htr := hwPre.trail_lits_lt idx hidx
              have hv1 := (hwPre.vals_true_iff _ htr).mpr ⟨idx, hidx, rfl⟩
              rw [hPv0, ← hCv0, heq] at hv1
              have hd := hwPre.vals_domain lit.toNat (by rw [hpre_eq]; exact hlit_lt2)
              rw [hPv0, ← hCv0, List.getElem?_eq_getElem hlit_v, Option.getD_some] at hd
              rw [List.getElem?_eq_getElem hlit_v, Option.getD_some] at hv1
              exact hle0 (by simpa using (sc_bv8_dom_gt0 hd).mpr hv1)
    · ftactic =>
        have hge_cv : h0.cur_vars.toNat ≤ (lit >>> 1#32).toNat := by
          have hc_le : hC.cur_vars.toNat ≤ lit.toNat / 2 := by assumption
          rw [hcvC] at hc_le; rw [lit_ushiftRight_one]; exact hc_le
        refine ⟨rfl, fun idx hidx _ _ heq => ?_⟩
        have htr := hwPre.trail_lits_lt idx hidx
        rw [hpre_eq] at htr; rw [lit_ushiftRight_one, ← heq] at hge_cv; omega

private theorem postCopy_rsn_step_wp (Γ : Env) (hp : BitVec 64) (mH : Mem 64)
    (Q : Post [i64]) (X : XPost) (h0 hPre hC : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat))
    (vs0 vsPre vsL vsC : ArrVals) (arH : List (BitVec 32)) (R : Mem 64 → Prop)
    (start : Nat) (src dst first_red st : BitVec 64) (hdr0 : BitVec 32) (i : Nat)
    (B L : Cont [i32])
    (hb0 : DenseHdrBounds h0) (hcapC : hC.arena_cap = h0.arena_cap)
    (hC_mv : hC.max_vars = h0.max_vars) (hcvC : hC.cur_vars = h0.cur_vars)
    (hrelC_cl : hC.cur_level = h0.cur_level)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_al : hPre.arena_len = h0.arena_len)
    (hpre_eq : hPre = h0) (_hpre_nd : ArenaVarsNodup h0.arena_len.toNat vsPre.arena)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_lt : src.toNat < h0.arena_len.toNat) (hhdr_orig : hdr0 = arenaHdr vsPre.arena src.toNat)
    (hng_src : arenaClauseGarb vsPre.arena src.toNat = false)
    (hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hrootC : h0.cur_level = 0#64 → start = 0 ∧
      CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
      BinOnlyWatchesInv F_cur hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk ∧
      (∀ _ : Bool, True))
    (hposL : 0 < h0.cur_level.toNat →
      vsC.values = vs0.values ∧ vsC.level = vs0.level ∧ vsC.trail = vs0.trail ∧
      vsC.trail_pos = vs0.trail_pos ∧ hC.trail_end = h0.trail_end ∧ hC.unflushed = h0.unflushed ∧
      vsPre.values = vs0.values ∧
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena)
    (hnew3 : 3 ≤ st.toNat) (hst_lt_232 : st.toNat < 2 ^ 32)
    (hfit : dst.toNat + 3 + st.toNat ≤ h0.arena_cap.toNat)
    (harH_len : arH.length = hC.arena_cap.toNat)
    (hpreH : ∀ k < dst.toNat, arH[k]? = vsC.arena[k]?)
    (hbodyH : ∀ j, dst.toNat + 3 + st.toNat ≤ j → arH[j]? = vsC.arena[j]?)
    (harH_0 : arH[dst.toNat]? = some (hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)))
    (hszH : (arH[dst.toNat + 2]?.getD 0#32).toNat = st.toNat)
    (hcmpH : CompactPrefixOk F_cur h0.cur_vars.toNat (dst.toNat + 3 + st.toNat) arH)
    (hdst_inH : dst.toNat ∈ arenaClauseRefs arH (dst.toNat + 3 + st.toNat))
    (happH : arenaClauseRefs arH (dst.toNat + 3 + st.toNat) =
        arenaClauseRefs vsL.arena dst.toNat ++ [dst.toNat] ∧
      (∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
        arenaClauseGarb arH r = arenaClauseGarb vsL.arena r ∧
        arenaClauseLits arH r = arenaClauseLits vsL.arena r) ∧
      arenaClauseGarb arH dst.toNat = false ∧
      (0 < h0.cur_level.toNat →
        arenaClauseLits arH dst.toNat = arenaClauseLits vsPre.arena src.toNat))
    (hflH : (arH[dst.toNat]?.getD 0#32 &&& 0x00880000#32) = 0#32)
    (hredH : (arH[dst.toNat]?.getD 0#32 &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32))
    (hmH_orig : (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs (vsC.set .arena arH) ⋆ R) mH)
    (hmH : (Eq (hC.At hp) ⋆ array (t := i32) hC.arena arH ⋆ array (t := i8) hC.values vsC.values ⋆
      array (t := i32) hC.reason vsC.reason ⋆
      ArrSet hC (sparseCollectArrs.filter (· ∉ [.arena, .values, .reason]))
        (vsC.set .arena arH) ⋆ R) mH)
    (hi_le : i ≤ st.toNat)
    (hmiss : ∀ j < i, ∀ idx < hPre.trail_end.toNat, 0 < h0.cur_level.toNat →
      vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 src.toNat →
      (vsPre.trail[idx]?.getD 0#32).toNat ≠ (arH[dst.toNat + 3 + j]?.getD 0#32).toNat)
    (hB : ∀ bst mR, PostRsnInv hp F_cur h0 hPre hC vsPre vsL vsC arH R src dst first_red st
      hdr0 mR → B (BitVec.ofNat 32 bst, ()) mR)
    (hL : ∀ st' m'', st.toNat - st' < st.toNat - i →
      (m'' = mH ∧ st' ≤ st.toNat ∧
        ∀ j < st', ∀ idx < hPre.trail_end.toNat, 0 < h0.cur_level.toNat →
          vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
            BitVec.ofNat 32 src.toNat →
          (vsPre.trail[idx]?.getD 0#32).toNat ≠ (arH[dst.toNat + 3 + j]?.getD 0#32).toNat) →
      L (BitVec.ofNat 32 st', ()) m'') :
    wp Γ Q X
      (postCopyRsnStepAst hC.arena hC.values hC.reason hC.cur_vars src dst first_red hdr0
        (hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)) (BitVec.ofNat 32 st.toNat)
        (decide (h0.cur_level = 0#64)) B L (BitVec.ofNat 32 i)) mH := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt0 : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have hlen_lt0 : h0.arena_len.toNat ≤ h0.arena_cap.toNat := hb0.arena_len_le
  have harH_l0 : arH.length = h0.arena_cap.toNat := by rw [← hcapC]; exact harH_len
  have hrs_len0 : vsC.reason.length = h0.max_vars.toNat := by
    rw [← hC_mv]; exact hlenC .reason (by decide)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hi_lt : i < st.toNat := by bv_omega
        have hdi_lt : dst.toNat + 3 + i < arH.length := by rw [harH_l0]; omega
        let lit := arH[dst.toNat + 3 + i]
        have hidx_eq : ((BitVec.ofNat 64 (BitVec.ofNat 32 i).toNat +
            (BitVec.ofNat 64 dst.toNat + 3#64)) * 4#64).toNat / 4 = dst.toNat + 3 + i := by
          bv_omega
        have hid_ar : ((BitVec.ofNat 64 dst.toNat + 3#64 +
            (BitVec.ofNat 32 i).setWidth 64) * 4#64).toNat / 4 = dst.toNat + 3 + i := by bv_omega
        have hlit_get : arH[((BitVec.ofNat 64 dst.toNat + 3#64 +
            (BitVec.ofNat 32 i).setWidth 64) * 4#64).toNat / 4]'(by
            rw [hid_ar]; exact hdi_lt) = lit := by dsimp [lit]; congr 1
        refine wp_join0 (fun mJ => mJ = mH ∧
            ∀ idx < hPre.trail_end.toNat, 0 < h0.cur_level.toNat →
              vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
                BitVec.ofNat 32 src.toNat →
              (vsPre.trail[idx]?.getD 0#32).toNat ≠ lit.toNat) ?_ ?_
        · rintro _ mJ ⟨hmJ_eq, hno⟩
          cases hmJ_eq
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hi1 : (BitVec.ofNat 32 i).toNat + BitVec.toNat (1 : BitVec 32) = i + 1 := by
                  bv_omega
                rw [hi1]; omega
            · ftactic =>
                have hi1 : (BitVec.ofNat 32 i).toNat + BitVec.toNat (1 : BitVec 32) = i + 1 := by
                  bv_omega
                rw [hi1]
                refine ⟨rfl, by omega, fun j hj => ?_⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
                · exact hmiss j hj'
                · intro idx hidx hp0 hEq
                  rw [List.getElem?_eq_getElem hdi_lt, Option.getD_some]
                  exact hno idx hidx hp0 hEq
        · intro Js_3 hJs3
          have hlit_at : ∀ (p : dst.toNat + i + 3 < arH.length), arH[dst.toNat + i + 3]'p = lit :=
            fun p => by dsimp only [lit]; congr 1; omega
          rw [hlit_at]
          exact postCopy_rsn_check_wp Γ hp mH Q X h0 hPre hC F0 F_cur vs0 vsPre vsL vsC arH R
            start src dst first_red st hdr0 lit i B Js_3 hb0 hcapC hC_mv hcvC hrelC_cl hwPre
            hpre_al hpre_eq hst_dst hdst_src hsrc_lt hhdr_orig hng_src hlenC hrootC hposL hnew3
            hfit harH_len hpreH hbodyH harH_0 hszH hcmpH hdst_inH happH hflH hredH hi_lt hdi_lt
            rfl hmH (fun mR hP => hB i mR hP) hJs3
    · ftactic =>
        have hi_eq : i = st.toNat := by bv_omega
        subst hi_eq
        have hno_src : 0 < h0.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
            vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
              BitVec.ofNat 32 src.toNat := fun hp0 idx hidx hEq => by
          have hsrc_lt8 : src.toNat < 0x80000000 := by omega
          have hsrc_lg : (BitVec.ofNat 32 src.toNat &&& 0x80000000#32) = 0#32 :=
            (bv32_lt_highbit_iff (BitVec.ofNat 32 src.toNat)).mp
              (by rw [bv32_ofNat_toNat (by omega)]; exact hsrc_lt8)
          have hsrc_ne : BitVec.ofNat 32 src.toNat ≠ 0xFFFFFFFF#32 := fun hff => by
            have := congrArg BitVec.toNat hff
            have hff_tn : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
            rw [bv32_ofNat_toNat (by omega), hff_tn] at this; omega
          have hmem := hwPre.reason_lit_mem idx hidx (hEq ▸ hsrc_ne) (hEq ▸ hsrc_lg)
          rw [hEq, bv32_ofNat_toNat (by omega), ← happH.2.2.2 hp0] at hmem
          unfold arenaClauseLits arenaClauseSize at hmem
          rw [hszH] at hmem
          rcases List.mem_map.mp hmem with ⟨x, hx, hxt⟩
          rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
          simp only [List.length_take, List.length_drop, harH_l0] at hj
          have hj' : j < st.toNat := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
          simp only [List.getElem_take, List.getElem_drop] at hxt
          have hg : (arH[dst.toNat + 3 + j]?.getD 0#32).toNat =
              (arH[dst.toNat + 3 + j]'(by rw [harH_l0]; omega)).toNat := by
            rw [List.getElem?_eq_getElem (by rw [harH_l0]; omega), Option.getD_some]
          exact absurd (hxt.symm.trans hg.symm) (hmiss j hj' idx hidx hp0 hEq)
        have hvsC_rsn : (vsC.set .arena arH).set .reason vsC.reason = vsC.set .arena arH := by
          cases vsC; rfl
        exact ⟨arH, vsC.reason, harH_l0, hrs_len0, fun k hk => hpreH k hk,
          fun j hj => hbodyH j hj, hcmpH, hdst_inH, happH, hflH, hredH, hszH,
          fun _ _ _ _ => rfl, fun hp0 idx hidx hEq => absurd hEq (hno_src hp0 idx hidx),
          fun _ => rfl, fun hp0 _ idx hidx heq =>
            absurd heq (postCopy_no_dst_of_ne (vsPre := vsPre) (vsL := vsL) (vsC := vsC)
              hb0 hpre_al hpre_eq hst_dst hdst_src hsrc_lt
              (fun hp => (hposL hp).2.2.2.2.2.2.2)
              idx hidx (hno_src hp0 idx hidx) hp0),
          by rw [hvsC_rsn]; exact hmH_orig⟩

private theorem postCopy_rsn_wp (Γ : Env) (hp arPtr valsPtr rsnsPtr : BitVec 64)
    (mH : Mem 64) (Q : Post [i64]) (X : XPost)
    (h0 hPre hC : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat))
    (vs0 vsPre vsL vsC : ArrVals) (arH : List (BitVec 32)) (R : Mem 64 → Prop)
    (start : Nat) (src dst first_red st : BitVec 64) (hdr0 : BitVec 32)
    (Js : Cont [])
    (hb0 : DenseHdrBounds h0) (hcapC : hC.arena_cap = h0.arena_cap)
    (hC_mv : hC.max_vars = h0.max_vars) (hcvC : hC.cur_vars = h0.cur_vars)
    (harC_ptr : hC.arena = arPtr) (hvalC_ptr : hC.values = valsPtr)
    (hrsnC_ptr : hC.reason = rsnsPtr)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_al : hPre.arena_len = h0.arena_len)
    (hpre_eq : hPre = h0) (hpre_nd : ArenaVarsNodup h0.arena_len.toNat vsPre.arena)
    (hpre_rsn_mk : 0 < h0.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      let rsn := vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      (rsn &&& 0x80000000#32) = 0#32 → rsn ≠ 0xFFFFFFFF#32 → start ≤ rsn.toNat →
      (vsPre.arena[rsn.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_lt : src.toNat < h0.arena_len.toNat) (hhdr_orig : hdr0 = arenaHdr vsPre.arena src.toNat)
    (hng_src : arenaClauseGarb vsPre.arena src.toNat = false)
    (hlenC : ArrLensOk hC sparseCollectArrs vsC) (hrelC : SweepHdrRel h0 hC vs0 vsC)
    (hrootC : h0.cur_level = 0#64 → start = 0 ∧
      CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
      BinOnlyWatchesInv F_cur hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk ∧
      (∀ _ : Bool, True))
    (hposL : 0 < h0.cur_level.toNat →
      vsC.values = vs0.values ∧ vsC.level = vs0.level ∧ vsC.trail = vs0.trail ∧
      vsC.trail_pos = vs0.trail_pos ∧ hC.trail_end = h0.trail_end ∧ hC.unflushed = h0.unflushed ∧
      vsPre.values = vs0.values ∧
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena)
    (hnew3 : 3 ≤ st.toNat) (hst_lt_232 : st.toNat < 2 ^ 32)
    (hfit : dst.toNat + 3 + st.toNat ≤ h0.arena_cap.toNat)
    (harH_len : arH.length = hC.arena_cap.toNat)
    (hpreH : ∀ i < dst.toNat, arH[i]? = vsC.arena[i]?)
    (hbodyH : ∀ j, dst.toNat + 3 + st.toNat ≤ j → arH[j]? = vsC.arena[j]?)
    (harH_0 : arH[dst.toNat]? = some (hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)))
    (hszH : (arH[dst.toNat + 2]?.getD 0#32).toNat = st.toNat)
    (hcmpH : CompactPrefixOk F_cur h0.cur_vars.toNat (dst.toNat + 3 + st.toNat) arH)
    (hdst_inH : dst.toNat ∈ arenaClauseRefs arH (dst.toNat + 3 + st.toNat))
    (happH : arenaClauseRefs arH (dst.toNat + 3 + st.toNat) =
        arenaClauseRefs vsL.arena dst.toNat ++ [dst.toNat] ∧
      (∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
        arenaClauseGarb arH r = arenaClauseGarb vsL.arena r ∧
        arenaClauseLits arH r = arenaClauseLits vsL.arena r) ∧
      arenaClauseGarb arH dst.toNat = false ∧
      (0 < h0.cur_level.toNat →
        arenaClauseLits arH dst.toNat = arenaClauseLits vsPre.arena src.toNat))
    (hmH : (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs (vsC.set .arena arH) ⋆ R) mH)
    (hJs_rsn : ∀ mR, PostRsnInv hp F_cur h0 hPre hC vsPre vsL vsC arH R src dst first_red st
      hdr0 mR → Js () mR) :
    wp Γ Q X
      (postCopyRsnAst arPtr valsPtr rsnsPtr h0.cur_vars src dst first_red hdr0
        (hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)) (BitVec.ofNat 32 st.toNat)
        (decide (h0.cur_level = 0#64)) Js) mH := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt0 : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have hlen_lt0 : h0.arena_len.toNat ≤ h0.arena_cap.toNat := hb0.arena_len_le
  let nhdr := hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32)
  have hnhdr_bits : (nhdr &&& 0x00880000#32) = 0#32 ∧
      (nhdr &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32) := by
    have hng0 : (hdr0 &&& 0x00080000#32) = 0#32 := by
      rw [hhdr_orig]; unfold arenaClauseGarb at hng_src
      simpa [arenaHdr, bne_iff_ne] using hng_src
    have hmask1 : ~~~(0x00800000#32 ||| 0x00200000#32) &&& 0x00880000#32 = 0x00080000#32 := rfl
    have hmask2 : ~~~(0x00800000#32 ||| 0x00200000#32) &&& 0x00400000#32 = 0x00400000#32 := rfl
    refine ⟨?_, ?_⟩
    · dsimp only [nhdr]; rw [BitVec.and_assoc, hmask1]; exact hng0
    · dsimp only [nhdr]; rw [BitVec.and_assoc, hmask2]
  have hflH : (arH[dst.toNat]?.getD 0#32 &&& 0x00880000#32) = 0#32 := by
    rw [harH_0, Option.getD_some]; exact hnhdr_bits.1
  have hredH : (arH[dst.toNat]?.getD 0#32 &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32) := by
    rw [harH_0, Option.getD_some]; exact hnhdr_bits.2
  have hrs_len0 : vsC.reason.length = h0.max_vars.toNat := by
    rw [← hC_mv]; exact hlenC .reason (by decide)
  have hval_len0 : vsC.values.length = 2 * h0.max_vars.toNat := by
    rw [← hC_mv]; exact hlenC .values (by decide)
  have harH_l0 : arH.length = h0.arena_cap.toNat := by rw [← hcapC]; exact harH_len
  have hmH_orig := hmH
  let avr := ([.arena, .values, .reason] : List ArrayFieldTag)
  rw [ArrSet.carve avr (by decide) (by decide) (by decide)] at hmH
  simp only [avr, ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
    ArrayFieldTag.ptr] at hmH
  dsimp only [ArrVals.get, ArrVals.set] at hmH
  rw [← harC_ptr, ← hvalC_ptr, ← hrsnC_ptr, ← hcvC]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hrsn_t : (hdr0 &&& 0x00200000#32) ≠ 0#32 := by assumption
        refine wp_while_break_state (fun bi : Nat => (BitVec.ofNat 32 bi, PUnit.unit))
          (fun _ mR => PostRsnInv hp F_cur h0 hPre hC vsPre vsL vsC arH R src dst first_red st
            hdr0 mR)
          (fun i : Nat => (BitVec.ofNat 32 i, PUnit.unit))
          (fun i => st.toNat - i)
          (fun i mI => mI = mH ∧ i ≤ st.toNat ∧
            ∀ j < i, ∀ idx < hPre.trail_end.toNat, 0 < h0.cur_level.toNat →
              vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
                BitVec.ofNat 32 src.toNat →
              (vsPre.trail[idx]?.getD 0#32).toNat ≠ (arH[dst.toNat + 3 + j]?.getD 0#32).toNat)
          ?_ ?_ ?_
        · rintro _ _ mR hPost
          sym => fsteps_nogrp; ftactic => exact hPost
        · intro B L i mI hB hL ⟨hmI_eq, hi_le, hmiss⟩
          cases hmI_eq
          simp only [Blocks.get]
          exact postCopy_rsn_step_wp Γ hp mH Q X h0 hPre hC F0 F_cur vs0 vsPre vsL vsC arH R
            start src dst first_red st hdr0 i B L hb0 hcapC hC_mv hcvC hrelC.cl hwPre hpre_al
            hpre_eq hpre_nd hst_dst hdst_src hsrc_lt hhdr_orig hng_src hlenC hrootC hposL hnew3
            hst_lt_232 hfit harH_len hpreH hbodyH harH_0 hszH hcmpH hdst_inH happH hflH hredH
            hmH_orig (by framecalc using hmH) hi_le hmiss hB hL
        · intro B L hB hL
          exact hL 0 mH ⟨rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    · ftactic =>
        have hrsn_f : (hdr0 &&& 0x00200000#32) = 0#32 := by assumption
        have hno_src : 0 < h0.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
            vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
              BitVec.ofNat 32 src.toNat := fun hp0 idx hidx hEq => by
          have hsrc_lt8 : src.toNat < 0x80000000 := by omega
          have hsrc_lg : (BitVec.ofNat 32 src.toNat &&& 0x80000000#32) = 0#32 :=
            (bv32_lt_highbit_iff (BitVec.ofNat 32 src.toNat)).mp
              (by rw [bv32_ofNat_toNat (by omega)]; exact hsrc_lt8)
          have hsrc_ne : BitVec.ofNat 32 src.toNat ≠ 0xFFFFFFFF#32 := fun hff => by
            have := congrArg BitVec.toNat hff
            have hff_tn : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
            rw [bv32_ofNat_toNat (by omega), hff_tn] at this; omega
          have hmk := hpre_rsn_mk hp0 idx hidx (hEq ▸ hsrc_lg) (hEq ▸ hsrc_ne)
            (by rw [hEq, bv32_ofNat_toNat (by omega)]; omega)
          rw [hEq, bv32_ofNat_toNat (by omega)] at hmk
          exact hmk (by simpa [arenaHdr, hhdr_orig] using hrsn_f)
        have hvsC_rsn : (vsC.set .arena arH).set .reason vsC.reason = vsC.set .arena arH := by
          cases vsC; rfl
        exact ⟨arH, vsC.reason, harH_l0, hrs_len0,
          fun i hi => hpreH i hi, fun j hj => hbodyH j hj, hcmpH, hdst_inH, happH, hflH,
          hredH, hszH, fun _ _ _ _ => rfl,
          fun hp0 idx hidx hEq => absurd hEq (hno_src hp0 idx hidx), fun _ => rfl,
          fun hp0 _ idx hidx heq =>
            absurd heq (postCopy_no_dst_of_ne (vsPre := vsPre) (vsL := vsL) (vsC := vsC)
              hb0 hpre_al hpre_eq hst_dst hdst_src hsrc_lt
              (fun hp => (hposL hp).2.2.2.2.2.2.2)
              idx hidx (hno_src hp0 idx hidx) hp0),
          by rw [hvsC_rsn]; exact hmH_orig⟩

private theorem arenaSkipShrk_ge (ar : List (BitVec 32)) (alen p fuel : Nat)
    (hp : p ≤ alen) : p ≤ arenaSkipShrk ar alen p fuel := by
  induction fuel generalizing p with
  | zero => exact Nat.le_min.mpr ⟨Nat.le_refl _, hp⟩
  | succ fuel ih =>
    unfold arenaSkipShrk; split
    · split
      · exact Nat.le_trans (Nat.le_succ _) (ih _ (by omega))
      · exact Nat.le_succ _
    · exact hp

private theorem postCopy_postHdr_wp (Γ : Env) (hp arPtr valsPtr rsnsPtr : BitVec 64)
    (m_step : Mem 64) (Q : Post [i64]) (X : XPost)
    (h0 hPre hL hC : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat))
    (vs0 vsPre vsL vsC : ArrVals) (R : Mem 64 → Prop)
    (start rwL : Nat) (src dst first_red irred redd st nsrc : BitVec 64)
    (hdr0 nhdr st32 old_sz : BitVec 32) (has_iar new_unit : Bool)
    (Js_loop : Cont [i64, i64, i64, i64, i64, Ty.bool, Ty.bool])
    (hnhdr_eq : nhdr = hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32))
    (hst32_eq : st32 = BitVec.ofNat 32 st.toNat)
    (hb0 : DenseHdrBounds h0)
    (harPtr : arPtr = h0.arena) (hvalsPtr : valsPtr = h0.values) (hrsnsPtr : rsnsPtr = h0.reason)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_eq : hPre = h0)
    (hpre_nd : ArenaVarsNodup h0.arena_len.toNat vsPre.arena)
    (hpre_vs : ∀ a, a ≠ .arena → vsPre a = vs0 a)
    (hpre_rsn_mk : 0 < h0.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      let rsn := vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      (rsn &&& 0x80000000#32) = 0#32 → rsn ≠ 0xFFFFFFFF#32 → start ≤ rsn.toNat →
      (vsPre.arena[rsn.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_fit : src.toNat + 3 + old_sz.toNat ≤ h0.arena_len.toNat)
    (hsrc_mem : src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hng_src : arenaClauseGarb vsPre.arena src.toNat = false)
    (hhdr_orig : hdr0 = arenaHdr vsPre.arena src.toNat)
    (hnsrc_eq : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat)
    (hsz3 : 3 ≤ old_sz.toNat) (hsz_eq : old_sz.toNat = arenaClauseSize vsPre.arena src.toNat)
    (hlits_lt : ∀ j < old_sz.toNat,
      (vsL.arena[src.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hsrc_lits : ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat =
      arenaClauseLits vsPre.arena src.toNat)
    (hhas_iar : has_iar = true → first_red ≠ 0xFFFFFFFF#64)
    (hbL : DenseHdrBounds hL) (hlenL : ArrLensOk hL sparseCollectArrs vsL)
    (hrelL : SweepHdrRel h0 hL vs0 vsL)
    (hbC : DenseHdrBounds hC) (hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hshC : hC = collectSweepClauseHdr h0 hC.unassigned hC.unflushed hC.trail_end hC.wlen
      hC.wusable hC.num_binary hC.oom)
    (hrelC : SweepHdrRel h0 hC vs0 vsC)
    (hcmpD : CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat vsL.arena)
    (hcmpS : CompactPrefixOk F_cur h0.cur_vars.toNat start vsL.arena)
    (hlayL : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk start F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l))
    (hlayC : WatchStackLayout hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk)
    (hltC : ∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena vsC.watch_stk l
        (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l))
    (hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)))
    (hst_inL : start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat)
    (htailL : ∀ i, src.toNat ≤ i → i < h0.arena_len.toNat → vsL.arena[i]? = vsPre.arena[i]?)
    (hfrL : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsL.reason vsL.arena vsL.values h0.cur_level.toNat first_red)
    (hrootC : h0.cur_level = 0#64 → start = 0 ∧
      CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
      BinOnlyWatchesInv F_cur hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk ∧
      (new_unit = true → h0.trail_end.toNat < hC.trail_end.toNat))
    (hposL : 0 < h0.cur_level.toNat → new_unit = false ∧
      vsC.values = vs0.values ∧ vsC.level = vs0.level ∧ vsC.trail = vs0.trail ∧
      vsC.trail_pos = vs0.trail_pos ∧ hC.trail_end = h0.trail_end ∧ hC.unflushed = h0.unflushed ∧
      vsPre.values = vs0.values ∧
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena)
    (hkeep_lt : 0 < h0.cur_level.toNat →
      ∀ r ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat, r < start →
        r ∈ arenaClauseRefs vsC.arena hC.arena_len.toNat)
    (hC_rsn : 0 < h0.cur_level.toNat → vsC.reason = vsL.reason)
    (hL_vals : 0 < h0.cur_level.toNat → vsL.values = vs0.values)
    (hpreC : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vsC.arena[i]? = vsL.arena[i]?)
    (hnf : decide (h0.cur_level = 0#64) = false →
      st = old_sz.setWidth 64 ∧ hC = hL ∧ (∀ a, a ≠ .arena → vsC a = vsL a) ∧
      ∀ j < old_sz.toNat, vsC.arena[dst.toNat + 3 + j]? = vsL.arena[src.toNat + 3 + j]?)
    (htr : decide (h0.cur_level = 0#64) = true →
      Level0WitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
      BinOnlyWatchesInv F_cur hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk ∧
      hL.trail_end.toNat ≤ hC.trail_end.toNat ∧
      (st = 0xFFFFFFFE#64 ∨ st = 0xFFFFFFFD#64 ∨ st = 1#64 ∨ st = 0xFFFFFFFF#64 ∨
        (3 ≤ st.toNat ∧ st.toNat ≤ old_sz.toNat)) ∧
      (st = 0xFFFFFFFE#64 → F0.Unsat) ∧ (st = 0xFFFFFFFD#64 → hC.oom = 1#64) ∧
      (st ≠ 0xFFFFFFFD#64 → hC.oom = hL.oom) ∧
      (st = 1#64 → hL.trail_end.toNat < hC.trail_end.toNat) ∧
      (3 ≤ st.toNat ∧ st.toNat ≤ old_sz.toNat →
        (∀ j < st.toNat, (vsC.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * hL.cur_vars.toNat) ∧
        List.Sublist (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat)
          (((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat))))
    (hne_e : st ≠ 0xFFFFFFFE#64) (hne_d : st ≠ 0xFFFFFFFD#64)
    (hne_1 : st ≠ 1#64) (hne_f : st ≠ 0xFFFFFFFF#64)
    (hm_step : (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs
      (vsC.set .arena (((vsC.arena.set dst.toNat
        (hdr0 &&& ~~~(0x00800000#32 ||| 0x00200000#32))).set
          (dst + 1#64).toNat 2#32).set (dst + 2#64).toNat (BitVec.ofNat 32 st.toNat))) ⋆ R)
      m_step)
    (hLoop : ∀ dst' first_red' irred' redd' (has_iar' new_unit' : Bool) m',
      SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst' first_red' has_iar' false
        new_unit' m' →
      Js_loop (nsrc, dst', first_red', irred', redd', has_iar', new_unit', ()) m') :
    wp Γ Q X
      (postCopyPostHdrAst arPtr valsPtr rsnsPtr h0.cur_vars src dst first_red irred redd hdr0
        nhdr st32 nsrc has_iar (decide (h0.cur_level = 0#64)) new_unit Js_loop) m_step := by
  subst hnhdr_eq; subst hst32_eq
  let _ := hbL
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt0 : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have hpre_al : hPre.arena_len = h0.arena_len := by rw [hpre_eq]
  have hC_o : (hC.set_oom h0.oom).CfgEq hC := set_oom_cfg_eq hC h0.oom
  have hL_o : (hL.set_oom h0.oom).CfgEq hL := set_oom_cfg_eq hL h0.oom
  have hcapC : hC.arena_cap = h0.arena_cap := (cfgEq_fields (hrelC.cfg.trans hC_o)).1.symm
  have hcapL : hL.arena_cap = h0.arena_cap := (cfgEq_fields (hrelL.cfg.trans hL_o)).1.symm
  have hcC0 : h0.CfgEq hC := hrelC.cfg.trans hC_o
  have hC_mv : hC.max_vars = h0.max_vars := by
    have h1 : h0.cfg.max_vars = h0.max_vars := by cases h0; rfl
    have h2 : hC.cfg.max_vars = hC.max_vars := by cases hC; rfl
    exact h1 ▸ h2 ▸ congrArg FullHdrCfg.max_vars hcC0
  have hcvL : hL.cur_vars = h0.cur_vars := hrelL.cv
  have hcvC : hC.cur_vars = h0.cur_vars := hrelC.cv
  have halL : hL.arena_len = h0.arena_len := hrelL.al
  have harL_len : vsL.arena.length = hL.arena_cap.toNat := hlenL .arena (by decide)
  have harC_len : vsC.arena.length = hC.arena_cap.toNat := hlenC .arena (by decide)
  have harL_0 : vsL.arena.length = h0.arena_cap.toNat := by rw [← hcapL]; exact harL_len
  have harC_0 : vsC.arena.length = h0.arena_cap.toNat := by rw [← hcapC]; exact harC_len
  have hsrc_fitL : src.toNat + 3 + old_sz.toNat ≤ hL.arena_len.toNat := by rwa [halL]
  have hdecL : decide (h0.cur_level = 0#64) = decide (hL.cur_level = 0#64) := by rw [hrelL.cl]
  have hrelL_pre : SweepHdrRel h0 hL vsPre vsL :=
    { hrelL with
      ft := hrelL.ft.trans (hpre_vs .frame_trail (by decide)).symm,
      ll := hrelL.ll.trans (hpre_vs .last_learned (by decide)).symm,
      unw := fun a ha =>
        (hrelL.unw a ha).trans (hpre_vs a (fun e => ha (e ▸ by decide))).symm }
  have hnew := sweep_copy_new_props (h0 := h0) (vs0 := vsPre)
    (at_root := decide (h0.cur_level = 0#64)) hbC hlenC (hpre_eq ▸ hwPre) hrelL_pre
    (fun hc0 => (hrootC hc0).1) hltL hlayL hkeep_lt hdecL hsz3 harL_len harC_len hsrc_fitL hdst_src
    hsrc_mem hng_src hsrc_lits hlits_lt hnf htr (hcvC.trans hcvL.symm) (hrelC.al.trans halL.symm)
    hne_e hne_d hne_1 hne_f
  obtain ⟨hnew3, hnew_le, hnew_lt, hnew_sub, hnew_ent, _, _⟩ := hnew
  have hdst_cap : dst.toNat ≤ h0.arena_cap.toNat := by have := hb0.arena_len_le; omega
  have hfit : dst.toNat + 3 + st.toNat ≤ hC.arena_cap.toNat := by
    rw [hcapC]; have := hb0.arena_len_le; omega
  have hdst_nxt_src : dst.toNat + 3 + st.toNat ≤ nsrc.toNat := by
    have hw0 := hpre_eq ▸ hwPre
    have hwf := hw0.arena.refs_wf src.toNat hsrc_mem
    have : src.toNat + 3 + arenaClauseSize vsPre.arena src.toNat ≤ nsrc.toNat := by
      rw [hnsrc_eq]; exact hwf.2.2.1
    omega
  have hcmpC_D : CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat vsC.arena :=
    (compactPrefix_of_prefix_agree hcmpD (by rw [harL_0]; exact hdst_cap)
      (by rw [harC_0]; exact hdst_cap) (fun i hi => hpreC i (Or.inl (by omega)))).1
  have hcongr_C : ∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
      arenaClauseGarb vsC.arena r = arenaClauseGarb vsL.arena r ∧
      arenaClauseLits vsC.arena r = arenaClauseLits vsL.arena r := fun r hr => by
    have hbd := hcmpD.arena.refs_wf r hr
    have hrb1 := hbd.2.2.1; have hrb2 := hbd.2.2.2.1; unfold arenaClauseSize at hrb1
    have hpre_i : ∀ i < dst.toNat, vsC.arena[i]? = vsL.arena[i]? := fun i hi =>
      hpreC i (Or.inl (by omega))
    exact ⟨by unfold arenaClauseGarb arenaHdr; rw [hpre_i r (by omega)],
      arenaClauseLits_eq_of_hold (by unfold arenaClauseSize; rw [harL_0]; omega)
        (by unfold arenaClauseSize; rw [hpre_i (r + 2) (by omega), harC_0]; omega)
        (by unfold arenaClauseSize; rw [hpre_i (r + 2) (by omega)])
        (fun j hj => hpre_i (r + 3 + j) (by unfold arenaClauseSize at hj; omega))⟩
  have hrefs_C : arenaClauseRefs vsC.arena dst.toNat = arenaClauseRefs vsL.arena dst.toNat :=
    arenaClauseRefs_congr fun r hr => by
      have hbd := hcmpD.arena.refs_wf r hr
      have hrb1 := hbd.2.2.1; have hrb2 := hbd.2.2.2.1; unfold arenaClauseSize at hrb1
      exact arenaNextOff_congr_block (hpreC r (Or.inl (by omega)))
        (hpreC (r + 2) (Or.inl (by omega)))
        (fun i hi1 hi2 => hpreC i (Or.inl (by omega)))
  have harC_ptr : hC.arena = arPtr :=
    (cfgEq_fields (hrelC.cfg.trans (set_oom_cfg_eq hC h0.oom))).2.1.symm.trans harPtr.symm
  have hvalC_ptr : hC.values = valsPtr := by
    have h1 : h0.cfg.values = h0.values := by cases h0; rfl
    have h2 : hC.cfg.values = hC.values := by cases hC; rfl
    exact (h1 ▸ h2 ▸ congrArg FullHdrCfg.values hcC0).trans hvalsPtr.symm
  have hrsnC_ptr : hC.reason = rsnsPtr := by
    have h1 : h0.cfg.reason = h0.reason := by cases h0; rfl
    have h2 : hC.cfg.reason = hC.reason := by cases hC; rfl
    exact (h1 ▸ h2 ▸ congrArg FullHdrCfg.reason hcC0).trans hrsnsPtr.symm
  have hd1_eq : (dst + 1#64).toNat = dst.toNat + 1 := by bv_omega
  have hd2_eq : (dst + 2#64).toNat = dst.toNat + 2 := by bv_omega
  have hnsz32_eq : (BitVec.ofNat 32 st.toNat).toNat = st.toNat := by bv_omega
  obtain ⟨arH, harH_len, hpreH, hbodyH, harH_0, hszH, hdropH, hcmpH, hdst_inH, happendH,
    hmH⟩ := sweep_write_hdr_wrap (hp := hp) hbC hcvC hcmpC_D hcongr_C hrefs_C hnew3 harC_len
    hfit hd1_eq hd2_eq hnsz32_eq hsrc_mem hng_src hhdr_orig hpre_nd
    (fun j hj => hnew_lt j hj) hnew_sub hnew_ent hm_step
  have harH_l0 : arH.length = h0.arena_cap.toNat := by rw [← hcapC]; exact harH_len
  have happH : arenaClauseRefs arH (dst.toNat + 3 + st.toNat) =
        arenaClauseRefs vsL.arena dst.toNat ++ [dst.toNat] ∧
      (∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
        arenaClauseGarb arH r = arenaClauseGarb vsL.arena r ∧
        arenaClauseLits arH r = arenaClauseLits vsL.arena r) ∧
      arenaClauseGarb arH dst.toNat = false ∧
      (0 < h0.cur_level.toNat →
        arenaClauseLits arH dst.toNat = arenaClauseLits vsPre.arena src.toNat) := by
    refine ⟨happendH.1, happendH.2.1, happendH.2.2, fun hp0 => ?_⟩
    have hnf0 : decide (h0.cur_level = 0#64) = false := by
      rw [decide_eq_false_iff_not]; intro hz; rw [hz] at hp0; exact Nat.lt_irrefl 0 hp0
    obtain ⟨hst_old, _, _, hcp_old⟩ := hnf hnf0
    have hst_nat : st.toNat = old_sz.toNat := by rw [hst_old, Dense.bv32_setWidth64_toNat]
    unfold arenaClauseLits arenaClauseSize at hsrc_lits ⊢
    unfold arenaClauseSize at hsz_eq
    rw [← hsz_eq] at hsrc_lits
    rw [hszH, hdropH, hst_nat, ← hsz_eq, ← hsrc_lits]; congr 1
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, harC_len, harL_len, hcapC, hcapL]
      have := hb0.arena_len_le
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    · intro j hj1 _; have hj : j < old_sz.toNat := by
        simp only [List.length_take, List.length_drop, harC_len] at hj1
        exact Nat.lt_of_lt_of_le hj1 (Nat.min_le_left _ _)
      simp only [List.getElem_take, List.getElem_drop]
      have h1 := hcp_old j hj
      rw [List.getElem?_eq_getElem (by rw [harC_0]; have := hb0.arena_len_le; omega),
        List.getElem?_eq_getElem (by rw [harL_0]; have := hb0.arena_len_le; omega)] at h1
      exact Option.some.inj h1
  refine wp_join0 (PostRsnInv hp F_cur h0 hPre hC vsPre vsL vsC arH R src dst first_red st hdr0)
    ?_ (fun Js hJs => ?_)
  · rintro _ mR ⟨arR, rsnsR, harR_l, hrsR_l, hpreR, hbodyR, hcmpR, hdst_inR, happR, hflR, hredR,
      hszR, hrs_lt, hrs_src, hrs_r0, hmkR, hmR⟩
    simp only [Blocks.get]
    let fr' := if (hdr0 &&& 0x00400000#32) ≠ 0#32 then
      (if first_red = 0xFFFFFFFF#64 then dst else first_red) else first_red
    let irred' := if (hdr0 &&& 0x00400000#32) ≠ 0#32 then irred else irred + 1
    let redd' := if (hdr0 &&& 0x00400000#32) ≠ 0#32 then redd + 1 else redd
    let has_iar' := if (hdr0 &&& 0x00400000#32) ≠ 0#32 then has_iar else
      (if first_red ≠ 0xFFFFFFFF#64 then true else has_iar)
    refine wp_join_state_pure
      (fun (_ : Unit) => (fr', irred', redd', has_iar', PUnit.unit)) (fun _ => True) ?_ ?_
    · intro _ _ _
      have hdst_tn : BitVec.ofNat 64 (dst.toNat + 3 + st.toNat) =
          dst + 3 + (BitVec.ofNat 32 st.toNat).setWidth 64 := by bv_omega
      have hnsrc_ge : src.toNat + 3 + old_sz.toNat ≤ nsrc.toNat := by
        have hsz' : (vsPre.arena[src.toNat + 2]?.getD 0#32).toNat = old_sz.toNat := by
          simpa [arenaClauseSize] using hsz_eq.symm
        rw [hnsrc_eq]; unfold arenaNextOff
        rw [ite_eq_right (by omega), hsz', ite_eq_right (by omega)]
        split
        · exact arenaSkipShrk_ge _ _ _ _ (by omega)
        · exact Nat.le_refl _
      simp only [Blocks.get]
      sym =>
        fsteps_nogrp
        ftactic =>
          rw [← hdst_tn]
          exact sweep_keep_step (_hL := hL) hwPre hpre_al hst_dst hdst_src (by omega) hsrc_mem
            hnsrc_eq hhas_iar hbC hlenC hshC hrelC hlayC hltC hwokL hst_inL hcmpD hcmpS htailL hfrL
            hrootC hposL hC_rsn
            (fun hp0 =>
              let hn := hnf (by simp [show h0.cur_level ≠ 0#64 by
                intro e; rw [e] at hp0; exact absurd hp0 (by decide)])
              ⟨hn.2.2.1 .watch_vec (by decide), hn.2.2.1 .watch_stk (by decide)⟩)
            hL_vals hnew3 (by omega) hdst_nxt_src harL_0 harC_0 harR_l
            hrsR_l hpreR (fun i hi => hpreC i (Or.inl (by omega))) hbodyR
            (fun j hj1 hj2 => hpreC j (Or.inr (by omega))) hcmpR hdst_inR happR hflR
            hredR hszR rfl rfl hrs_lt hrs_src hrs_r0 hmkR hmR
    · intro Js_k hJsk
      have hk := hJsk () trivial
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hred_t : (hdr0 &&& 0x00400000#32) ≠ 0#32 := by assumption
            let frT := if first_red = 0xFFFFFFFF#64 then dst else first_red
            refine wp_join_state_pure (fun (_ : Unit) => (frT, PUnit.unit)) (fun _ => True) ?_ ?_
            · intro _ _ _
              simp only [Blocks.get]
              sym => fsteps_nogrp; ftactic =>
                simpa [fr', irred', redd', has_iar', frT, hred_t] using hk
            · intro Js_in hJsin
              have hin := hJsin () trivial
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hfr_eq : first_red = 0xFFFFFFFF#64 := by assumption
                    simpa [frT, hfr_eq] using hin
                · ftactic =>
                    have hfr_ne : first_red ≠ 0xFFFFFFFF#64 := by assumption
                    simpa [frT, hfr_ne] using hin
        · ftactic =>
            have hred_f : (hdr0 &&& 0x00400000#32) = 0#32 := by assumption
            let iarF := if first_red ≠ 0xFFFFFFFF#64 then true else has_iar
            refine wp_join_state_pure (fun (_ : Unit) => (iarF, PUnit.unit)) (fun _ => True) ?_ ?_
            · intro _ _ _
              simp only [Blocks.get]
              sym => fsteps_nogrp; ftactic =>
                simpa [fr', irred', redd', has_iar', iarF, hred_f] using hk
            · intro Js_in hJsin
              have hin := hJsin () trivial
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hfr_ne : first_red ≠ 0xFFFFFFFF#64 := by assumption
                    simpa [iarF, hfr_ne] using hin
                · ftactic =>
                    have hfr_eq : first_red = 0xFFFFFFFF#64 := by assumption
                    simpa [iarF, hfr_eq] using hin
  · exact postCopy_rsn_wp Γ hp arPtr valsPtr rsnsPtr m_step Q X h0 hPre hC F0 F_cur vs0 vsPre vsL
      vsC arH R start src dst first_red st hdr0 Js hb0 hcapC hC_mv hcvC harC_ptr hvalC_ptr
      hrsnC_ptr hwPre hpre_al hpre_eq hpre_nd hpre_rsn_mk hst_dst hdst_src (by omega) hhdr_orig
      hng_src hlenC hrelC (fun hc0 => let r := hrootC hc0; ⟨r.1, r.2.1, r.2.2.1, fun _ => trivial⟩)
      (fun hp0 => (hposL hp0).2) hnew3 (by omega) (by rw [← hcapC]; exact hfit) harH_len hpreH
      (fun j hj => hbodyH j (by omega)) harH_0 hszH hcmpH hdst_inH happH hmH hJs

public theorem postCopy_wp (Γ : Env) (hp arPtr valsPtr rsnsPtr : BitVec 64)
    (mC : Mem 64) (Q : Post [i64]) (X : XPost)
    (h0 hPre hL hC : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat))
    (vs0 vsPre vsL vsC : ArrVals) (R : Mem 64 → Prop)
    (start rwL : Nat) (src dst first_red irred redd st nsrc : BitVec 64)
    (hdr0 old_sz : BitVec 32) (has_iar new_unit : Bool)
    (Js_loop : Cont [i64, i64, i64, i64, i64, Ty.bool, Ty.bool])
    (hb0 : DenseHdrBounds h0)
    (harPtr : arPtr = h0.arena) (hvalsPtr : valsPtr = h0.values) (hrsnsPtr : rsnsPtr = h0.reason)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_eq : hPre = h0)
    (hpre_nd : ArenaVarsNodup h0.arena_len.toNat vsPre.arena)
    (hpre_vs : ∀ a, a ≠ .arena → vsPre a = vs0 a)
    (hpre_rsn_mk : 0 < h0.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      let rsn := vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      (rsn &&& 0x80000000#32) = 0#32 → rsn ≠ 0xFFFFFFFF#32 → start ≤ rsn.toNat →
      (vsPre.arena[rsn.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_fit : src.toNat + 3 + old_sz.toNat ≤ h0.arena_len.toNat)
    (hsrc_mem : src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hng_src : arenaClauseGarb vsPre.arena src.toNat = false)
    (hhdr_orig : hdr0 = arenaHdr vsPre.arena src.toNat)
    (hnsrc_eq : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat)
    (hsz3 : 3 ≤ old_sz.toNat) (hsz_eq : old_sz.toNat = arenaClauseSize vsPre.arena src.toNat)
    (hlits_lt : ∀ j < old_sz.toNat,
      (vsL.arena[src.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hsrc_lits : ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat =
      arenaClauseLits vsPre.arena src.toNat)
    (hhas_iar : has_iar = true → first_red ≠ 0xFFFFFFFF#64)
    (hbL : DenseHdrBounds hL) (hlenL : ArrLensOk hL sparseCollectArrs vsL)
    (hrelL : SweepHdrRel h0 hL vs0 vsL)
    (hbC : DenseHdrBounds hC) (hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hshC : hC = collectSweepClauseHdr h0 hC.unassigned hC.unflushed hC.trail_end hC.wlen
      hC.wusable hC.num_binary hC.oom)
    (hrelC : SweepHdrRel h0 hC vs0 vsC)
    (hcmpD : CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat vsL.arena)
    (hcmpS : CompactPrefixOk F_cur h0.cur_vars.toNat start vsL.arena)
    (hlayL : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk start F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l))
    (hlayC : WatchStackLayout hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk)
    (hltC : ∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena vsC.watch_stk l
        (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l))
    (hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)))
    (hst_inL : start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat)
    (htailL : ∀ i, src.toNat ≤ i → i < h0.arena_len.toNat → vsL.arena[i]? = vsPre.arena[i]?)
    (hfrL : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsL.reason vsL.arena vsL.values h0.cur_level.toNat first_red)
    (hrootC : h0.cur_level = 0#64 → start = 0 ∧
      CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
      BinOnlyWatchesInv F_cur hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk ∧
      (new_unit = true → h0.trail_end.toNat < hC.trail_end.toNat))
    (hposL : 0 < h0.cur_level.toNat → new_unit = false ∧
      vsC.values = vs0.values ∧ vsC.level = vs0.level ∧ vsC.trail = vs0.trail ∧
      vsC.trail_pos = vs0.trail_pos ∧ hC.trail_end = h0.trail_end ∧ hC.unflushed = h0.unflushed ∧
      vsPre.values = vs0.values ∧
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena)
    (hkeep_lt : 0 < h0.cur_level.toNat →
      ∀ r ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat, r < start →
        r ∈ arenaClauseRefs vsC.arena hC.arena_len.toNat)
    (hC_rsn : 0 < h0.cur_level.toNat → vsC.reason = vsL.reason)
    (hL_vals : 0 < h0.cur_level.toNat → vsL.values = vs0.values)
    (hpreC : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vsC.arena[i]? = vsL.arena[i]?)
    (hnf : decide (h0.cur_level = 0#64) = false →
      st = old_sz.setWidth 64 ∧ hC = hL ∧ (∀ a, a ≠ .arena → vsC a = vsL a) ∧
      ∀ j < old_sz.toNat, vsC.arena[dst.toNat + 3 + j]? = vsL.arena[src.toNat + 3 + j]?)
    (htr : decide (h0.cur_level = 0#64) = true →
      Level0WitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
      BinOnlyWatchesInv F_cur hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk ∧
      hL.trail_end.toNat ≤ hC.trail_end.toNat ∧
      (st = 0xFFFFFFFE#64 ∨ st = 0xFFFFFFFD#64 ∨ st = 1#64 ∨ st = 0xFFFFFFFF#64 ∨
        (3 ≤ st.toNat ∧ st.toNat ≤ old_sz.toNat)) ∧
      (st = 0xFFFFFFFE#64 → F0.Unsat) ∧ (st = 0xFFFFFFFD#64 → hC.oom = 1#64) ∧
      (st ≠ 0xFFFFFFFD#64 → hC.oom = hL.oom) ∧
      (st = 1#64 → hL.trail_end.toNat < hC.trail_end.toNat) ∧
      (3 ≤ st.toNat ∧ st.toNat ≤ old_sz.toNat →
        (∀ j < st.toNat, (vsC.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * hL.cur_vars.toNat) ∧
        List.Sublist (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat)
          (((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat))))
    (hne_e : st ≠ 0xFFFFFFFE#64) (hne_d : st ≠ 0xFFFFFFFD#64)
    (hne_1 : st ≠ 1#64) (hne_f : st ≠ 0xFFFFFFFF#64)
    (hmC : (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs vsC ⋆ R) mC)
    (hLoop : ∀ dst' first_red' irred' redd' (has_iar' new_unit' : Bool) m',
      SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst' first_red' has_iar' false
        new_unit' m' →
      Js_loop (nsrc, dst', first_red', irred', redd', has_iar', new_unit', ()) m') :
    wp Γ Q X
      (postCopyAst arPtr valsPtr rsnsPtr h0.cur_vars src dst first_red irred redd st nsrc
        hdr0 has_iar (decide (h0.cur_level = 0#64)) new_unit Js_loop) mC := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt0 : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have hC_o : (hC.set_oom h0.oom).CfgEq hC := set_oom_cfg_eq hC h0.oom
  have hcC0 : h0.CfgEq hC := hrelC.cfg.trans hC_o
  have hcapC : hC.arena_cap = h0.arena_cap := (cfgEq_fields hcC0).1.symm
  have harC_ptr : hC.arena = arPtr := (cfgEq_fields hcC0).2.1.symm.trans harPtr.symm
  have harC_len : vsC.arena.length = hC.arena_cap.toNat := hlenC .arena (by decide)
  have hst_bound : st.toNat ≤ old_sz.toNat := by
    by_cases hc : decide (h0.cur_level = 0#64) = true
    · rcases (htr hc).2.2.2.1 with h | h | h | h | h
      · exact absurd h hne_e
      · exact absurd h hne_d
      · exact absurd h hne_1
      · exact absurd h hne_f
      · exact h.2
    · have hc' : decide (h0.cur_level = 0#64) = false := Bool.eq_false_iff.mpr hc
      rw [(hnf hc').1, Dense.bv32_setWidth64_toNat]
      exact Nat.le_refl _
  have harC_0 : vsC.arena.length = h0.arena_cap.toNat := by rw [← hcapC]; exact harC_len
  have hdst_cap : dst.toNat + 3 ≤ h0.arena_cap.toNat := by have := hb0.arena_len_le; omega
  have hdst_fit : dst.toNat + 2 < vsC.arena.length := by rw [harC_0]; omega
  have hidx0 : (dst * 4#64).toNat / 4 = dst.toNat := by bv_omega
  have hidx1 : ((dst + 1#64) * 4#64).toNat / 4 = dst.toNat + 1 := by bv_omega
  have hidx2 : ((dst + 2#64) * 4#64).toNat / 4 = dst.toNat + 2 := by bv_omega
  have hd1_eq : (dst + 1#64).toNat = dst.toNat + 1 := by bv_omega
  have hd2_eq : (dst + 2#64).toNat = dst.toNat + 2 := by bv_omega
  have hnot_or : ~~~(8388608#32 ||| 2097152#32) = ~~~(0x00800000#32 ||| 0x00200000#32) := rfl
  have hst_ofNat32 : BitVec.setWidth 32 st = BitVec.ofNat 32 st.toNat := by bv_omega
  let arenaRest := sparseCollectArrs.filter (· ∉ ([.arena] : List ArrayFieldTag))
  rw [ArrSet.carve [.arena] (by decide) (by decide) (by decide)] at hmC
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
    ArrayFieldTag.ptr, ArrVals.get] at hmC
  have pack_arC : ∀ (ar' : List (BitVec 32)) (m' : Mem 64),
      (Eq (hC.At hp) ⋆ array (t := i32) hC.arena ar' ⋆ ArrSet hC arenaRest vsC ⋆ R) m' →
      (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs (vsC.set .arena ar') ⋆ R) m' := by
    intro ar' m' hm'
    have hrest_eq : ArrSet hC arenaRest vsC = ArrSet hC arenaRest (vsC.set .arena ar') :=
      ArrSet.congr_vals fun a ha => by
        have hne : a ≠ .arena := fun e => by have := (List.mem_filter.mp ha).2; simp [e] at this
        exact (ArrVals.get_set_ne vsC hne ar').symm
    rw [ArrSet.carve [.arena] (by decide) (by decide) (by decide), ← hrest_eq]
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, ArrVals.set]
    framecalc using hm'
  rw [← harC_ptr]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine postCopy_postHdr_wp Γ hp hC.arena valsPtr rsnsPtr _ Q X h0 hPre hL hC F0 F_cur vs0
        vsPre vsL vsC R start rwL src dst first_red irred redd st nsrc hdr0
        (hdr0 &&& ~~~(8388608#32 ||| 2097152#32)) (BitVec.setWidth 32 st) old_sz has_iar new_unit
        Js_loop rfl hst_ofNat32 hb0 (cfgEq_fields hcC0).2.1.symm hvalsPtr hrsnsPtr hwPre hpre_eq
        hpre_nd hpre_vs
        hpre_rsn_mk hst_dst hdst_src hsrc_fit hsrc_mem hng_src hhdr_orig hnsrc_eq hsz3 hsz_eq
        hlits_lt hsrc_lits hhas_iar hbL hlenL hrelL hbC hlenC hshC hrelC hcmpD hcmpS hlayL hltL
        hlayC
        hltC hwokL hst_inL htailL hfrL hrootC hposL hkeep_lt hC_rsn hL_vals hpreC hnf htr hne_e
        hne_d hne_1 hne_f (pack_arC _ _ ?_) hLoop
      rw [hd1_eq, hd2_eq]
      framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Collect
