/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_try_literal
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_steps_cap
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_scan_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_pick_candidate
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_filter_row
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_commit
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Factor.TryLitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.TryLitWp
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_factor_try_literal`
(`Proofs.Factor.kissat_factor_try_literal`)

Verifies `Src.Factor.kissat_factor_try_literal_body` against
`Spec.Factor.factorTryLiteralSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Src.Factor
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

private noncomputable def tryLitPostRow0Expr (hp lmPtr scrPtr cap initLits : BitVec 64)
    (sc f0 hdr_sz r0n : BitVec 32) (fticks : BitVec 64) : Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i64]])
    (fun _ => Blocks.cons (fun p_39 =>
      cLet (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ()) fun p_40 =>
      cSt i64 (Arg.var p_39.fst) (Arg.var p_40.fst)
      (cLet (OpCode.cmp CmpOp.ult i32 Ty.bool) (Arg.var r0n, Arg.imm 2, ()) fun p_41 =>
       Expr.jnz (Arg.var p_41.fst) (Expr.ret (Arg.imm false, ()))
       (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 1008, ()) fun p_42 =>
        cLd i64 (Arg.var p_42.fst) fun ld_12 =>
        cLet (OpCode.sext 32 64) (Arg.imm (t := i32) 0, ()) fun p_43 =>
        cLet (OpCode.mul i64) (Arg.var p_43.fst, Arg.imm 4, ()) fun p_44 =>
        cLet (OpCode.add i64) (Arg.var scrPtr, Arg.var p_44.fst, ()) fun p_45 =>
        cSt i32 (Arg.var f0) (Arg.var p_45.fst)
        (cLet (OpCode.zext 32 64) (Arg.var sc, ()) fun p_46 =>
         cLet (OpCode.mul i64) (Arg.var p_46.fst, Arg.imm 4, ()) fun p_47 =>
         cLet (OpCode.add i64) (Arg.var scrPtr, Arg.var p_47.fst, ()) fun p_48 =>
         cSt i32 (Arg.var hdr_sz) (Arg.var p_48.fst)
         (cLet (OpCode.mul i32) (Arg.imm 2, Arg.var sc, ()) fun p_49 =>
          cLet (OpCode.zext 32 64) (Arg.var p_49.fst, ()) fun p_50 =>
          cLet (OpCode.mul i64) (Arg.var p_50.fst, Arg.imm 4, ()) fun p_51 =>
          cLet (OpCode.add i64) (Arg.var scrPtr, Arg.var p_51.fst, ()) fun p_52 =>
          cSt i32 (Arg.var r0n) (Arg.var p_52.fst)
          (cLet (OpCode.mul i32) (Arg.imm 3, Arg.var sc, ()) fun p_53 =>
           cLet (OpCode.zext 32 64) (Arg.var p_53.fst, ()) fun p_54 =>
           cLet (OpCode.mul i64) (Arg.var p_54.fst, Arg.imm 4, ()) fun p_55 =>
           cLet (OpCode.add i64) (Arg.var scrPtr, Arg.var p_55.fst, ()) fun p_56 =>
           cSt i32 (Arg.var hdr_sz) (Arg.var p_56.fst)
           (cLet (OpCode.add i32) (Arg.var hdr_sz, Arg.var r0n, ()) fun p_57 =>
            cLet (OpCode.zext 32 64) (Arg.var f0, ()) fun p_58 =>
            cLet (OpCode.add i64) (Arg.var lmPtr, Arg.var p_58.fst, ()) fun p_59 =>
            cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 1, ()) fun p_60 =>
            cSt i8 (Arg.var p_60.fst) (Arg.var p_59.fst)
            (tryLitStepLoopExpr hp lmPtr scrPtr cap initLits ld_12 sc f0 p_57.fst r0n))))))))
    Blocks.nil)
    (fun Js =>
      cLet (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ()) fun p =>
      cLd i64 (Arg.var p.fst) fun ld =>
      cLet (OpCode.cmp CmpOp.ugt i64 Ty.bool) (Arg.var ld, Arg.var fticks, ()) fun p =>
      Expr.jnz (Arg.var p.fst)
        (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ()) fun p =>
         cLd i64 (Arg.var p.fst) fun ld =>
         cLet (OpCode.sub i64) (Arg.var ld, Arg.var fticks, ()) fun p =>
         Expr.jump Js.fst (Arg.var p.fst, ()))
        (Expr.jump Js.fst (Arg.imm (t := i64) 0, ())))

private noncomputable def tryLitRow0PhaseExpr
    (hp init_cv valPtr wvPtr arPtr stkPtr lmPtr scrPtr cap : BitVec 64)
    (sc f0 : BitVec 32) : Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i64]])
    (fun _ => Blocks.cons (fun p_17 =>
      cLet (OpCode.shl i32) (Arg.var sc, Arg.imm 2, ()) fun p_18 =>
      cLet (OpCode.zext 32 64) (Arg.var p_18.fst, ()) fun p_19 =>
      cLet (OpCode.sub i64) (Arg.var cap, Arg.var p_19.fst, ()) fun p_20 =>
      cLet (OpCode.udiv 64) (Arg.var p_20.fst, Arg.imm 3, ()) fun p_21 =>
      cLet (OpCode.trunc 64 32) (Arg.var p_21.fst, ()) fun p_22 =>
      cLet (OpCode.cmp CmpOp.ult i32 Ty.bool) (Arg.var p_22.fst, Arg.imm 2, ()) fun p_23 =>
      Expr.jnz (Arg.var p_23.fst) (Expr.ret (Arg.imm false, ()))
      (cLet (OpCode.zext 32 64) (Arg.var f0, ()) fun p_24 =>
       cLet (OpCode.sext 32 64) (Arg.imm (t := i32) 1, ()) fun p_25 =>
       cLet (OpCode.shl i64) (Arg.var p_24.fst, Arg.var p_25.fst, ()) fun p_26 =>
       cLet (OpCode.mul i64) (Arg.var p_26.fst, Arg.imm 4, ()) fun p_27 =>
       cLet (OpCode.add i64) (Arg.var wvPtr, Arg.var p_27.fst, ()) fun p_28 =>
       cLd i32 (Arg.var p_28.fst) fun ld_10 =>
       cLet (OpCode.zext 32 64) (Arg.var ld_10, ()) fun p_29 =>
       cLet (OpCode.zext 32 64) (Arg.var f0, ()) fun p_30 =>
       cLet (OpCode.sext 32 64) (Arg.imm (t := i32) 1, ()) fun p_31 =>
       cLet (OpCode.shl i64) (Arg.var p_30.fst, Arg.var p_31.fst, ()) fun p_32 =>
       cLet (OpCode.add i64) (Arg.var p_32.fst, Arg.imm 1, ()) fun p_33 =>
       cLet (OpCode.mul i64) (Arg.var p_33.fst, Arg.imm 4, ()) fun p_34 =>
       cLet (OpCode.add i64) (Arg.var wvPtr, Arg.var p_34.fst, ()) fun p_35 =>
       cLd i32 (Arg.var p_35.fst) fun ld_11 =>
       cLet (OpCode.zext 32 64) (Arg.var ld_11, ()) fun p_36 =>
       tryLitRow0LoopExpr valPtr arPtr stkPtr scrPtr p_29.fst p_36.fst p_18.fst p_22.fst f0
         fun p_37 =>
       tryLitPostRow0Expr hp lmPtr scrPtr cap p_17.fst sc f0 p_18.fst p_37.snd.fst
         p_37.snd.snd.fst))
    Blocks.nil)
    (fun Js =>
      cLet (OpCode.add i64) (Arg.var hp, Arg.imm 776, ()) fun p =>
      cLd i64 (Arg.var p.fst) fun ld =>
      cLet (OpCode.cmp CmpOp.ule i64 Ty.bool) (Arg.var init_cv, Arg.var ld, ()) fun p =>
      Expr.jnz (Arg.var p.fst)
        (cLet (OpCode.sext 32 64) (Arg.imm (t := i32) 1, ()) fun p =>
         cLet (OpCode.shl i64) (Arg.var init_cv, Arg.var p.fst, ()) fun p =>
         Expr.jump Js.fst (Arg.var p.fst, ()))
        (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 776, ()) fun p =>
         cLd i64 (Arg.var p.fst) fun ld =>
         cLet (OpCode.sext 32 64) (Arg.imm (t := i32) 1, ()) fun p =>
         cLet (OpCode.shl i64) (Arg.var ld, Arg.var p.fst, ()) fun p =>
         Expr.jump Js.fst (Arg.var p.fst, ())))

private noncomputable def tryLitCheckValExpr (hp init_cv cap : BitVec 64) (sc f0 : BitVec 32) :
    Expr Val Cont [Ty.bool] :=
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 64, ()) fun p_5 =>
  cLd i64 (Arg.var p_5.fst) fun ld_3 =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 104, ()) fun p_6 =>
  cLd i64 (Arg.var p_6.fst) fun ld_4 =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 120, ()) fun p_7 =>
  cLd i64 (Arg.var p_7.fst) fun ld_5 =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 112, ()) fun p_8 =>
  cLd i64 (Arg.var p_8.fst) fun ld_6 =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 808, ()) fun p_9 =>
  cLd i64 (Arg.var p_9.fst) fun ld_7 =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 920, ()) fun p_10 =>
  cLd i64 (Arg.var p_10.fst) fun ld_8 =>
  cLet (OpCode.zext 32 64) (Arg.var f0, ()) fun p_11 =>
  cLet (OpCode.add i64) (Arg.var ld_3, Arg.var p_11.fst, ()) fun p_12 =>
  cLd i8 (Arg.var p_12.fst) fun ld_9 =>
  cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ()) fun p_13 =>
  cLet (OpCode.sext 8 32) (Arg.var ld_9, ()) fun p_14 =>
  cLet (OpCode.sext 8 32) (Arg.var p_13.fst, ()) fun p_15 =>
  cLet (OpCode.cmp CmpOp.ne i32 Ty.bool) (Arg.var p_14.fst, Arg.var p_15.fst, ()) fun p_16 =>
  Expr.jnz (Arg.var p_16.fst) (Expr.ret (Arg.imm false, ()))
  (tryLitRow0PhaseExpr hp init_cv ld_3 ld_4 ld_6 ld_5 ld_7 ld_8 cap sc f0)

private noncomputable def tryLitBodySkel (a : Tup Val [i64, i32, i64]) :
    Expr Val Cont [Ty.bool] :=
  cLet (OpCode.add i64) (Arg.var a.fst, Arg.imm 928, ()) fun p =>
  cLd i64 (Arg.var p.fst) fun ld =>
  Expr.call (as := [i64]) (bs := [i32]) "kissat_factor_steps_cap" (Arg.var ld, ()) fun p =>
  cLet (OpCode.add i64) (Arg.var a.fst, Arg.imm 776, ()) fun p_1 =>
  cLd i64 (Arg.var p_1.fst) fun ld_1 =>
  cLet (OpCode.add i64) (Arg.var a.fst, Arg.imm 768, ()) fun p_2 =>
  cLd i64 (Arg.var p_2.fst) fun ld_2 =>
  cLet (OpCode.cmp CmpOp.uge i64 Ty.bool) (Arg.var ld_1, Arg.var ld_2, ()) fun p_3 =>
  Expr.jnz (Arg.var p_3.fst) (Expr.ret (Arg.imm false, ()))
  (cLet (OpCode.cmp CmpOp.eq i32 Ty.bool) (Arg.var p.fst, Arg.imm 0, ()) fun p_4 =>
   Expr.jnz (Arg.var p_4.fst) (Expr.ret (Arg.imm false, ()))
   (tryLitCheckValExpr a.fst a.snd.snd.fst ld p.fst a.snd.fst))

private theorem tryLit_body_eq (a : Tup Val [i64, i32, i64]) :
    tryLitBodySkel a = kissat_factor_try_literal_body Val Cont a := by
  rfl

private def TryLitExitInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h h_0 : FullHdr) (vs : ArrVals) (hp : BitVec 64) (sc : BitVec 32)
    (R : Mem 64 → Prop) (bump_bv step best_k : BitVec 32)
    (h_e : FullHdr) (vs_e : ArrVals) (m' : Mem 64) : Prop :=
  h_e = h.set_ant_sz h_e.ant_sz ∧
  FactorHdrBounds h_e ∧
  ArrLensOk h_e factorTryLitArrs vs_e ∧
  FactorWitnessInv F0 F_cur h_e vs_e ∧
  ArenaVarsNodup h_e.arena_len.toNat vs_e.arena ∧
  MrkZero h_e vs_e ∧
  h_e.dense_mode ≠ 0#64 ∧
  h_e.cur_level = 0#64 ∧
  (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
    r ∈ arenaClauseRefs vs_e.arena h_e.arena_len.toNat) ∧
  vs_e.glue_used = vs.glue_used ∧
  h_e.lit_mark = h_0.lit_mark ∧
  h_e.scratch_buf = h_0.scratch_buf ∧
  h_e.scratch_cap = h_0.scratch_cap ∧
  1 ≤ step.toNat ∧
  step.toNat ≤ sc.toNat ∧
  4 * sc.toNat ≤ bump_bv.toNat ∧
  bump_bv.toNat ≤ h_e.scratch_cap.toNat ∧
  (best_k = 0#32 ∨ (1 ≤ best_k.toNat ∧ best_k.toNat < step.toNat)) ∧
  TryLitClearInv h_e vs_e 0 step.toNat ∧
  FactorBvaMatrixInv F_cur h_e vs_e step.toNat bump_bv.toNat ∧
  FactorBvaLayout h_e vs_e step.toNat ∧
  (Eq (h_e.At hp) ⋆ ArrSet h_e factorTryLitArrs vs_e ⋆ R) m'

private noncomputable def tryLitAfterFilterExpr (lmPtr scrPtr elimBound : BitVec 64)
    (sc bump_bv step best_k : BitVec 32) (best_red : BitVec 64)
    (par_off best_lit new_qn : BitVec 32)
    (Js Js_1 : Cont [i32, i32, i32, i32, i64]) : Expr Val Cont [Ty.bool] :=
  cLet (OpCode.cmp CmpOp.ult i32 Ty.bool) (Arg.var new_qn, Arg.imm 2, ()) fun p_84 =>
  Expr.jnz (Arg.var p_84.fst)
    (cLet (OpCode.zext 32 64) (Arg.var best_lit, ()) fun p_97 =>
     cLet (OpCode.add i64) (Arg.var lmPtr, Arg.var p_97.fst, ()) fun p_98 =>
     cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ()) fun p_99 =>
     cSt i8 (Arg.var p_99.fst) (Arg.var p_98.fst)
     (Expr.jump Js (Arg.var bump_bv, Arg.var step,
        Arg.var new_qn, Arg.var best_k, Arg.var best_red, ())))
    (cLet (OpCode.zext 32 64) (Arg.var step, ()) fun p_85 =>
     cLet (OpCode.mul i64) (Arg.var p_85.fst, Arg.imm 4, ()) fun p_86 =>
     cLet (OpCode.add i64) (Arg.var scrPtr, Arg.var p_86.fst, ()) fun p_87 =>
     cSt i32 (Arg.var best_lit) (Arg.var p_87.fst)
     (cLet (OpCode.add i32) (Arg.var sc, Arg.var step, ()) fun p_88 =>
      cLet (OpCode.zext 32 64) (Arg.var p_88.fst, ()) fun p_89 =>
      cLet (OpCode.mul i64) (Arg.var p_89.fst, Arg.imm 4, ()) fun p_90 =>
      cLet (OpCode.add i64) (Arg.var scrPtr, Arg.var p_90.fst, ()) fun p_91 =>
      cSt i32 (Arg.var bump_bv) (Arg.var p_91.fst)
      (cLet (OpCode.mul i32) (Arg.imm 2, Arg.var sc, ()) fun p_92 =>
       cLet (OpCode.add i32) (Arg.var p_92.fst, Arg.var step, ()) fun p_93 =>
       cLet (OpCode.zext 32 64) (Arg.var p_93.fst, ()) fun p_94 =>
       cLet (OpCode.mul i64) (Arg.var p_94.fst, Arg.imm 4, ()) fun p_95 =>
       cLet (OpCode.add i64) (Arg.var scrPtr, Arg.var p_95.fst, ()) fun p_96 =>
       cSt i32 (Arg.var new_qn) (Arg.var p_96.fst)
       (cLet (OpCode.mul i32) (Arg.imm 3, Arg.var sc, ()) fun p =>
        cLet (OpCode.add i32) (Arg.var p.fst, Arg.var step, ()) fun p =>
        cLet (OpCode.zext 32 64) (Arg.var p.fst, ()) fun p =>
        cLet (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
        cLet (OpCode.add i64) (Arg.var scrPtr, Arg.var p.fst, ()) fun p =>
        cSt i32 (Arg.var par_off) (Arg.var p.fst)
        (cLet (OpCode.add i32) (Arg.var par_off, Arg.var new_qn, ()) fun p =>
         cLet (OpCode.add i32) (Arg.var step, Arg.imm 1, ()) fun p_100 =>
          cLet (OpCode.zext 32 64) (Arg.var p_100.fst, ()) fun p_101 =>
          cLet (OpCode.zext 32 64) (Arg.var new_qn, ()) fun p_102 =>
          cLet (OpCode.mul i64) (Arg.var p_101.fst, Arg.var p_102.fst, ()) fun p_103 =>
          cLet (OpCode.add i64) (Arg.var p_101.fst, Arg.var p_102.fst, ()) fun p_104 =>
          Expr.group (sig := [[i32, i64]])
            (fun _ => Blocks.cons (fun p_105 =>
              Expr.jump Js_1 (Arg.var p.fst, Arg.var p_100.fst, Arg.var new_qn,
                Arg.var p_105.fst, Arg.var p_105.snd.fst, ())) Blocks.nil)
            (fun Js_3 =>
              tryLitBestRedExpr elimBound step best_k p_100.fst best_red p_103.fst
                p_104.fst Js_3.fst))))))

private def TryLitBestRedJoinInv (step : BitVec 32) (m_5 : Mem 64) :
    (BitVec 32 × BitVec 64) → Mem 64 → Prop :=
  fun (bk', _) m'' =>
    (bk' = 0#32 ∨ (1 ≤ bk'.toNat ∧ bk'.toNat < (step + 1#32).toNat)) ∧ m'' = m_5

private theorem tryLitAfterFilter_raw_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {lmPtr scrPtr elimBound : BitVec 64}
    {sc bump_bv step best_k max_new best_lit new_qn : BitVec 32}
    {best_red : BitVec 64} {lm1 : List (BitVec 8)} {sb_f : List (BitVec 32)}
    {R_ls : Mem 64 → Prop} {m_f : Mem 64}
    {Js Js_1 : Cont [i32, i32, i32, i32, i64]}
    (hsc_le : sc.toNat ≤ 4096)
    (hstep1 : 1 ≤ step.toNat) (hstep_lt : step.toNat < sc.toNat)
    (hblo : 4 * sc.toNat ≤ bump_bv.toNat) (hbhi : bump_bv.toNat ≤ sb_f.length)
    (hbk : best_k = 0#32 ∨ (1 ≤ best_k.toNat ∧ best_k.toNat < step.toNat))
    (h_sb_lt64 : 4 * sb_f.length < 2 ^ 64)
    (_h_lm_lt64 : lm1.length < 2 ^ 64)
    (h_bl_lm : best_lit.toNat < lm1.length)
    (hm_ls : (array (t := i8) lmPtr lm1 ⋆ array (t := i32) scrPtr sb_f ⋆ R_ls) m_f)
    (hLt2 : ∀ (clr_lm : List (BitVec 8)) (m_clr : Mem 64),
      clr_lm = lm1.set best_lit.toNat 0#8 →
      clr_lm.length = lm1.length →
      (array (t := i8) lmPtr clr_lm ⋆ array (t := i32) scrPtr sb_f ⋆ R_ls) m_clr →
      Js (bump_bv, step, new_qn, best_k, best_red, ()) m_clr)
    (hGe2 : 2 ≤ new_qn.toNat →
      ∀ (pk_sb1 pk_sb2 pk_sb3 pk_sb4 : List (BitVec 32)) (bk' : BitVec 32)
        (br' : BitVec 64) (m_5 : Mem 64),
        pk_sb1 = sb_f.set step.toNat best_lit →
        pk_sb1.length = sb_f.length →
        pk_sb2 = pk_sb1.set (sc.toNat + step.toNat) bump_bv →
        pk_sb2.length = pk_sb1.length →
        pk_sb3 = pk_sb2.set (2 * sc.toNat + step.toNat) new_qn →
        pk_sb3.length = pk_sb2.length →
        pk_sb4 = pk_sb3.set (3 * sc.toNat + step.toNat) (bump_bv + max_new) →
        pk_sb4.length = pk_sb3.length →
        (bk' = 0#32 ∨ (1 ≤ bk'.toNat ∧ bk'.toNat < (step + 1#32).toNat)) →
        (array (t := i8) lmPtr lm1 ⋆ array (t := i32) scrPtr pk_sb4 ⋆ R_ls) m_5 →
        Js_1 ((bump_bv + max_new) + new_qn, step + 1#32, new_qn, bk', br', ()) m_5) :
    wp Γ Q X (tryLitAfterFilterExpr lmPtr scrPtr elimBound sc bump_bv step best_k
      best_red (bump_bv + max_new) best_lit new_qn Js Js_1) m_f := by
  dsimp only [tryLitAfterFilterExpr, cLet, cLd, cSt]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m_clr clr_lm hclr_lm hclr_len hm_clr
        exact hLt2 clr_lm m_clr hclr_lm hclr_len (by framecalc using hm_clr)
    · ftactic =>
        have hnqn_ge2 : 2 ≤ new_qn.toNat := by have := hc; simp at this; omega
        have hstep_sb : step.toNat < sb_f.length := by omega
        have hidx1 : (1#32 * sc + step).toNat = 1 * sc.toNat + step.toNat := by
          simpa [BitVec.ofNat_toNat] using
            tryLit_bv32_idx_mul_props (sc := sc.toNat) (k := 1) (s := step.toNat)
              hsc_le (by decide) (by omega)
        have hidx1' : (sc + step).toNat = sc.toNat + step.toNat := by simpa using hidx1
        have hidx2 : (2#32 * sc + step).toNat = 2 * sc.toNat + step.toNat := by
          simpa [BitVec.ofNat_toNat] using
            tryLit_bv32_idx_mul_props (sc := sc.toNat) (k := 2) (s := step.toNat)
              hsc_le (by decide) (by omega)
        have hidx3 : (3#32 * sc + step).toNat = 3 * sc.toNat + step.toNat := by
          simpa [BitVec.ofNat_toNat] using
            tryLit_bv32_idx_mul_props (sc := sc.toNat) (k := 3) (s := step.toNat)
              hsc_le (by decide) (by omega)
        have h_1sc_sb : (sc + step).toNat < sb_f.length := by rw [hidx1']; omega
        have h_2sc_sb : (2#32 * sc + step).toNat < sb_f.length := by rw [hidx2]; omega
        have h_3sc_sb : (3#32 * sc + step).toNat < sb_f.length := by rw [hidx3]; omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i _ pk_sb1 hpk_sb1 hl1 _ _ pk_sb2 hpk_sb2 hl2 _ _ pk_sb3
                hpk_sb3 hl3 _ m_5 pk_sb4 hpk_sb4 hl4 hm_5
              have hm_5' : (array (t := i8) lmPtr lm1 ⋆
                  array (t := i32) scrPtr pk_sb4 ⋆ R_ls) m_5 := by
                framecalc using hm_5
              clear hm_ls hm_5
              apply wp_join_state (α := BitVec 32 × BitVec 64)
                (fun (bk', br') => (bk', br', ()))
                (TryLitBestRedJoinInv step m_5)
              · rintro Js_3 ⟨bk', br'⟩ m'' ⟨hbk', rfl⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hGe2 hnqn_ge2 pk_sb1 pk_sb2 pk_sb3 pk_sb4 bk' br' m_5
                        hpk_sb1 hl1 hpk_sb2 hl2 hpk_sb3 hl3 hpk_sb4 hl4 hbk' hm_5'
              · intro Js_3 hJs_3
                exact tryLitBestRed_wp hstep1 (by have := sc.isLt; omega) hbk
                  (fun bk br hbk' => hJs_3 (bk, br) m_5 ⟨hbk', rfl⟩)

private theorem tryLitAfterFilter_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h_0 h_s h_f : FullHdr} {vs vs_p : ArrVals} {R : Mem 64 → Prop} {m_f : Mem 64}
    {hp elimBound : BitVec 64} {sc bump_bv step best_k max_new best_lit new_qn : BitVec 32}
    {best_red : BitVec 64} {sb_f : List (BitVec 32)}
    {Js Js_1 : Cont [i32, i32, i32, i32, i64]}
    (h_is_f : h_f = h_s.set_ant_sz h_f.ant_sz)
    (h_ant_s : h_s = h.set_ant_sz h_s.ant_sz)
    (hb_s : FactorHdrBounds h_s) (hlen_p : ArrLensOk h_s factorTryLitArrs vs_p)
    (hw_p : FactorWitnessInv F0 F_cur h_s vs_p)
    (hnod_p : ArenaVarsNodup h_s.arena_len.toNat vs_p.arena)
    (hmrk_p : MrkZero h_s vs_p) (hdm_s : h_s.dense_mode ≠ 0#64) (hlv_s : h_s.cur_level = 0#64)
    (har_p : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs vs_p.arena h_s.arena_len.toNat)
    (hgu_p : vs_p.glue_used = vs.glue_used)
    (hlmp_s : h_s.lit_mark = h_0.lit_mark) (hscp_s : h_s.scratch_buf = h_0.scratch_buf)
    (hscc_s : h_s.scratch_cap = h_0.scratch_cap)
    (hsc_def : sc.toNat = factorStepsCap h_0.scratch_cap.toNat)
    (hsc_le : sc.toNat ≤ 4096)
    (hstep1 : 1 ≤ step.toNat) (hstep_lt : step.toNat < sc.toNat)
    (hblo : 4 * sc.toNat ≤ bump_bv.toNat) (hbhi : bump_bv.toNat ≤ h_s.scratch_cap.toNat)
    (hbk : best_k = 0#32 ∨ (1 ≤ best_k.toNat ∧ best_k.toNat < step.toNat))
    (hcnt_p : TryLitCountedInv h_s vs_p step.toNat)
    (hmat_p : FactorBvaMatrixInv F_cur h_s vs_p step.toNat bump_bv.toNat)
    (hlay_p : FactorBvaLayout h_s vs_p step.toNat)
    (hbest_lt : best_lit.toNat < 2 * h_s.cur_vars.toNat)
    (hbump2_le : bump_bv.toNat + 2 * max_new.toNat ≤ h_s.scratch_cap.toNat)
    (hpar_eq : (bump_bv + max_new).toNat = bump_bv.toNat + max_new.toNat)
    (hcur_qn_nat : (vs_p.scratch_buf[2 * factorStepsCap h_s.scratch_cap.toNat +
        (step.toNat - 1)]?.getD 0#32).toNat =
      (vs_p.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32).toNat)
    (hcur_le : new_qn.toNat ≤
      (vs_p.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32).toNat)
    (hsb_len : sb_f.length = h_s.scratch_cap.toNat)
    (hnqn_le : new_qn.toNat ≤ max_new.toNat)
    (hsb_pres : ∀ idx < h_s.scratch_cap.toNat,
      ¬(bump_bv.toNat ≤ idx ∧ idx < bump_bv.toNat + max_new.toNat) →
      ¬((bump_bv + max_new).toNat ≤ idx ∧ idx < (bump_bv + max_new).toNat + max_new.toNat) →
      sb_f[idx]? = vs_p.scratch_buf[idx]?)
    (hnm : ∀ nm < new_qn.toNat,
      have sc_n := factorStepsCap h_s.scratch_cap.toNat
      have pi := (sb_f[bump_bv.toNat + max_new.toNat + nm]?.getD 0#32).toNat
      have nw := sb_f[bump_bv.toNat + nm]?.getD 0#32
      pi < (vs_p.scratch_buf[2 * sc_n + (step.toNat - 1)]?.getD 0#32).toNat ∧
        ∃ res, (∀ x ∈ res, x < 2 * h_s.cur_vars.toNat) ∧ (res.map (· / 2)).Nodup ∧
          FactorRowEntryOk F_cur h_s.cur_vars.toNat h_s.arena_len.toNat vs_p.arena
            (vs_p.scratch_buf[step.toNat - 1]?.getD 0#32).toNat
            (vs_p.scratch_buf[(vs_p.scratch_buf[sc_n + (step.toNat - 1)]?.getD
              0#32).toNat + pi]?.getD 0#32) res ∧
          FactorRowEntryOk F_cur h_s.cur_vars.toNat h_s.arena_len.toNat vs_p.arena
            best_lit.toNat nw res ∧
          (∀ t < step.toNat,
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause ((vs_p.scratch_buf[t]?.getD 0#32).toNat :: res))) ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause (best_lit.toNat :: res)))
    (hm_f : (Eq (h_f.At hp) ⋆ ArrSet h_f factorTryLitArrs
      ((vs_p.set .lit_mark (vs_p.lit_mark.set best_lit.toNat 1#8)).set .scratch_buf sb_f) ⋆ R) m_f)
    (hJs : ∀ b s cq bk br h_x vs_x m',
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m' →
      Js (b, s, cq, bk, br, ()) m')
    (hJs1 : ∀ b s cq bk br h_x vs_x m',
      sc.toNat - s.toNat < sc.toNat - step.toNat →
      cq = vs_x.scratch_buf[2 * sc.toNat + (s.toNat - 1)]?.getD 0#32 →
      TryLitCountedInv h_x vs_x s.toNat →
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m' →
      Js_1 (b, s, cq, bk, br, ()) m') :
    wp Γ Q X (tryLitAfterFilterExpr h_s.lit_mark h_s.scratch_buf elimBound sc bump_bv step best_k
      best_red (bump_bv + max_new) best_lit new_qn Js Js_1) m_f := by
  let lm1 := vs_p.lit_mark.set best_lit.toNat 1#8
  let vs_f0 := vs_p.set .scratch_buf sb_f
  let vs_f := (vs_p.set .lit_mark lm1).set .scratch_buf sb_f
  have h_is_ant_f : h_f = h.set_ant_sz h_f.ant_sz := by
    rw [h_is_f, h_ant_s]; rfl
  have h_cfg_f : h_s.CfgEq h_f := by rw [h_is_f]; exact FullHdr.CfgEq.refl h_s
  have hb_f : FactorHdrBounds h_f := by rw [h_is_f]; exact { hb_s with }
  have hlm_p_len : vs_p.lit_mark.length = 2 * h_s.max_vars.toNat := hlen_p .lit_mark (by decide)
  have hlm1_len : lm1.length = 2 * h_s.max_vars.toNat := by
    dsimp only [lm1]; rw [List.length_set]; exact hlm_p_len
  have hlen_f : ArrLensOk h_f factorTryLitArrs vs_f :=
    tryLit_arrLensOk_congr_hdr h_cfg_f
      (tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hsb_len)
        (tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hlm1_len)
          hlen_p))
  have hw_f : FactorWitnessInv F0 F_cur h_f vs_f := by
    rw [h_is_f]
    exact tryLit_witnessInv_congr_ws hw_p hlv_s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hnod_f : ArenaVarsNodup h_f.arena_len.toNat vs_f.arena := by
    rw [h_is_f]; exact hnod_p
  have hmrk_f : MrkZero h_f vs_f := by
    rw [h_is_f]; exact tryLit_mrkZero_of_eq_arr rfl rfl hmrk_p
  have hdm_f : h_f.dense_mode ≠ 0#64 := by rw [h_is_f]; exact hdm_s
  have hlv_f : h_f.cur_level = 0#64 := by rw [h_is_f]; exact hlv_s
  have har_f : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs vs_f.arena h_f.arena_len.toNat := by
    rw [show h_f.arena_len = h_s.arena_len from by rw [h_is_f]; rfl]
    exact har_p
  have hgu_f : vs_f.glue_used = vs.glue_used := hgu_p
  have hlmp_f : h_f.lit_mark = h_0.lit_mark := by rw [h_is_f]; exact hlmp_s
  have hscp_f : h_f.scratch_buf = h_0.scratch_buf := by rw [h_is_f]; exact hscp_s
  have hscc_f : h_f.scratch_cap = h_0.scratch_cap := by rw [h_is_f]; exact hscc_s
  have h_lm_sf : h_s.lit_mark = h_f.lit_mark := by rw [h_is_f]; rfl
  have h_sc_sf : h_s.scratch_buf = h_f.scratch_buf := by rw [h_is_f]; rfl
  have hsc_fs : h_f.scratch_cap.toNat = h_s.scratch_cap.toNat :=
    congrArg BitVec.toNat (by rw [h_is_f]; rfl)
  have hcv_nat : h_f.cur_vars.toNat = h_s.cur_vars.toNat :=
    congrArg BitVec.toNat (by rw [h_is_f]; rfl)
  have hsb_below : ∀ idx < bump_bv.toNat, sb_f[idx]? = vs_p.scratch_buf[idx]? := fun idx hi =>
    hsb_pres idx (by omega) (by omega) (by rw [hpar_eq]; omega)
  have hcnt_f0 : TryLitCountedInv h_f vs_f0 step.toNat := by
    have hc_s : h_f.cur_vars = h_s.cur_vars := by rw [h_is_f]; rfl
    have hm_s : h_f.max_vars = h_s.max_vars := by rw [h_is_f]; rfl
    exact tryLitCountedInv_congr_scan hc_s hm_s (fun r hr => hsb_below r (by omega)) rfl hcnt_p
  have ⟨hmat_p', hlay_p'⟩ := tryLit_bvaMatrix_preserve_ge hmat_p hlay_p hsb_below
  have hmat_f : FactorBvaMatrixInv F_cur h_f vs_f step.toNat bump_bv.toNat :=
    tryLit_bvaMatrix_congr (by rw [h_is_f]; rfl) (by rw [h_is_f]; rfl)
      (by rw [h_is_f]; rfl) rfl rfl hmat_p'
  have hlay_f : FactorBvaLayout h_f vs_f step.toNat :=
    tryLit_bvaLayout_congr (by rw [h_is_f]; rfl) rfl hlay_p'
  have hsc_s : factorStepsCap h_s.scratch_cap.toNat = sc.toNat := by
    rw [hscc_s, ← hsc_def]
  have hmv_lt := hb_f.max_vars_lt; have hsc_lt := hb_f.scratch_cap_lt
  unfold dimacsBound at hmv_lt hsc_lt
  have hsb_f_len : vs_f.scratch_buf.length = h_f.scratch_cap.toNat :=
    hlen_f .scratch_buf (by decide)
  have h_bl_lm : best_lit.toNat < lm1.length := by
    rw [hlm1_len]; have := hb_s.cur_vars_le; have := hb_s.max_vars_lt
    unfold dimacsBound at this; omega
  have hm_ls : (array (t := i8) h_s.lit_mark lm1 ⋆ array (t := i32) h_s.scratch_buf sb_f ⋆
      (Eq (h_f.At hp) ⋆ ArrSet h_f tryLitClearRest vs_f ⋆ R)) m_f := by
    have hm_f' : (Eq (h_f.At hp) ⋆ ArrSet h_f factorTryLitArrs vs_f ⋆ R) m_f := hm_f
    rw [tryLit_split_clear_eq] at hm_f'
    change (Eq (h_f.At hp) ⋆ (array (t := i8) h_f.lit_mark lm1 ⋆
      (array (t := i32) h_f.scratch_buf sb_f ⋆ ArrSet h_f tryLitClearRest vs_f)) ⋆ R) m_f at hm_f'
    rw [h_lm_sf, h_sc_sf]
    framecalc using hm_f'
  clear hm_f
  have hmv_s := hb_s.max_vars_lt; unfold dimacsBound at hmv_s
  refine tryLitAfterFilter_raw_wp hsc_le hstep1 hstep_lt hblo
    (by rw [hsb_len]; exact hbhi) hbk
    (by rw [hsb_len, ← hsc_fs]; omega) (by rw [hlm1_len]; omega) h_bl_lm hm_ls
    (fun clr_lm m_clr hclr_lm hclr_len hm_clr => ?_)
    (fun hnqn_ge2 pk_sb1 pk_sb2 pk_sb3 pk_sb4 bk' br' m_5
        hpk_sb1 hl1 hpk_sb2 hl2 hpk_sb3 hl3 hpk_sb4 hl4 hbk' hm_5 => ?_)
  · clear hm_ls
    let vs_clr := vs_f.set .lit_mark clr_lm
    have hclr_len' : clr_lm.length = 2 * h_f.max_vars.toNat := by
      rw [hclr_len, hlm1_len, show h_f.max_vars = h_s.max_vars from by rw [h_is_f]; rfl]
    have hlen_clr : ArrLensOk h_f factorTryLitArrs vs_clr :=
      tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hclr_len') hlen_f
    have hw_clr : FactorWitnessInv F0 F_cur h_f vs_clr :=
      tryLit_witnessInv_congr_ws hw_f hlv_f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hmrk_clr : MrkZero h_f vs_clr := tryLit_mrkZero_of_eq_arr rfl rfl hmrk_f
    have hmat_clr : FactorBvaMatrixInv F_cur h_f vs_clr step.toNat bump_bv.toNat :=
      tryLit_bvaMatrix_congr rfl rfl rfl rfl rfl hmat_f
    have hlay_clr : FactorBvaLayout h_f vs_clr step.toNat :=
      tryLit_bvaLayout_congr rfl rfl hlay_f
    have hcl_clr : TryLitClearInv h_f vs_clr 0 step.toNat := by
      have hlm_p_f : vs_p.lit_mark.length = 2 * h_f.max_vars.toNat := by
        rw [show h_f.max_vars = h_s.max_vars from by rw [h_is_f]; rfl]; exact hlm_p_len
      have hraw := tryLitClearInv_set_zero hb_f (by simpa [vs_f0, arrset_simp] using hlm_p_f)
        (by rw [hcv_nat]; exact hbest_lt) hcnt_f0
      have hclr_eq : clr_lm = vs_p.lit_mark.set best_lit.toNat 0#8 := by
        simpa [lm1, List.set_set] using hclr_lm
      simpa [vs_clr, vs_f, vs_f0, arrset_simp, hclr_eq] using hraw
    refine hJs bump_bv step new_qn best_k best_red h_f vs_clr m_clr
      ⟨h_is_ant_f, hb_f, hlen_clr, hw_clr, hnod_f, hmrk_clr, hdm_f, hlv_f, har_f, hgu_f,
        hlmp_f, hscp_f, hscc_f, hstep1, by omega, hblo, by omega, hbk, hcl_clr, hmat_clr,
        hlay_clr, ?_⟩
    rw [tryLit_split_clear_eq]
    have hrest : ArrSet h_f tryLitClearRest vs_clr = ArrSet h_f tryLitClearRest vs_f :=
      ArrSet.set_of_not_mem (a := .lit_mark) (by decide) clr_lm
    rw [hrest]
    rw [h_lm_sf, h_sc_sf] at hm_clr
    change (Eq (h_f.At hp) ⋆ (array (t := i8) h_f.lit_mark clr_lm ⋆
      (array (t := i32) h_f.scratch_buf sb_f ⋆ ArrSet h_f tryLitClearRest vs_f)) ⋆ R) m_clr
    framecalc using hm_clr
  · clear hm_ls
    have hstep_sb : step.toNat < sb_f.length := by rw [hsb_len]; omega
    have hstep1_eq : (step + 1#32).toNat = step.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by have := sc.isLt; omega)]
    let par_off := bump_bv + max_new
    have hnext_bump : (par_off + new_qn).toNat = bump_bv.toNat + max_new.toNat +
        new_qn.toNat := by
      have hcap32 : h_s.scratch_cap.toNat < 2 ^ 32 := by
        have := hb_s.scratch_cap_lt; unfold dimacsBound at this; omega
      rw [BitVec.toNat_add, hpar_eq, Nat.mod_eq_of_lt (by omega)]
    let vs_next := vs_f.set .scratch_buf pk_sb4
    have hm_next : (Eq (h_f.At hp) ⋆ ArrSet h_f factorTryLitArrs vs_next ⋆ R) m_5 := by
      rw [tryLit_split_clear_eq]
      have hrest : ArrSet h_f tryLitClearRest vs_next = ArrSet h_f tryLitClearRest vs_f :=
        ArrSet.set_of_not_mem (a := .scratch_buf) (by decide) pk_sb4
      rw [hrest]
      rw [h_lm_sf, h_sc_sf] at hm_5
      change (Eq (h_f.At hp) ⋆ (array (t := i8) h_f.lit_mark lm1 ⋆
        (array (t := i32) h_f.scratch_buf pk_sb4 ⋆ ArrSet h_f tryLitClearRest vs_f)) ⋆ R) m_5
      framecalc using hm_5
    have hpk1_len : pk_sb1.length = h_f.scratch_cap.toNat := hl1.trans hsb_f_len
    have hpk2_len : pk_sb2.length = h_f.scratch_cap.toNat := hl2.trans hpk1_len
    have hpk3_len : pk_sb3.length = h_f.scratch_cap.toNat := hl3.trans hpk2_len
    have hpk4_len : pk_sb4.length = h_f.scratch_cap.toNat := hl4.trans hpk3_len
    have hlen_next : ArrLensOk h_f factorTryLitArrs vs_next :=
      tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hpk4_len) hlen_f
    have hw_next : FactorWitnessInv F0 F_cur h_f vs_next :=
      tryLit_witnessInv_congr_ws hw_f hlv_f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hnod_next : ArenaVarsNodup h_f.arena_len.toNat vs_next.arena := hnod_f
    have hmrk_next : MrkZero h_f vs_next := tryLit_mrkZero_of_eq_arr rfl rfl hmrk_f
    have hsb_next_pres : ∀ idx < bump_bv.toNat, idx ≠ step.toNat →
        idx ≠ factorStepsCap h_s.scratch_cap.toNat + step.toNat →
        idx ≠ 2 * factorStepsCap h_s.scratch_cap.toNat + step.toNat →
        idx ≠ 3 * factorStepsCap h_s.scratch_cap.toNat + step.toNat →
        pk_sb4[idx]? = vs_p.scratch_buf[idx]? := by
      intro idx hbi hn0 hn1 hn2 hn3
      rw [hsc_s] at hn1 hn2 hn3
      rw [hpk_sb4, List.getElem?_set_ne (by omega),
        hpk_sb3, List.getElem?_set_ne (by omega),
        hpk_sb2, List.getElem?_set_ne (by omega),
        hpk_sb1, List.getElem?_set_ne (by omega)]
      exact hsb_below idx hbi
    have hsb_next_hi : ∀ idx, bump_bv.toNat ≤ idx →
        idx < bump_bv.toNat + max_new.toNat + max_new.toNat →
        pk_sb4[idx]? = sb_f[idx]? := by
      intro idx _hlo _hhi
      rw [hpk_sb4, List.getElem?_set_ne (by omega),
        hpk_sb3, List.getElem?_set_ne (by omega),
        hpk_sb2, List.getElem?_set_ne (by omega),
        hpk_sb1, List.getElem?_set_ne (by omega)]
    have h1_lt : sc.toNat + step.toNat < pk_sb1.length := by rw [hpk1_len, hsc_fs]; omega
    have h2_lt : 2 * sc.toNat + step.toNat < pk_sb2.length := by rw [hpk2_len, hsc_fs]; omega
    have h3_lt : 3 * sc.toNat + step.toNat < pk_sb3.length := by rw [hpk3_len, hsc_fs]; omega
    have hpar_bv : bump_bv + max_new = BitVec.ofNat 32 (bump_bv.toNat + max_new.toNat) := by
      have hlim : bump_bv.toNat + max_new.toNat < 2 ^ 32 := by
        have := hb_s.scratch_cap_lt; unfold dimacsBound at this; omega
      exact BitVec.eq_of_toNat_eq (by rw [hpar_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlim])
    have hp0 : pk_sb4[step.toNat]? = some best_lit := by
      rw [hpk_sb4, List.getElem?_set_ne (by omega),
        hpk_sb3, List.getElem?_set_ne (by omega),
        hpk_sb2, List.getElem?_set_ne (by omega),
        hpk_sb1, List.getElem?_set_self hstep_sb]
    have hp1 : pk_sb4[factorStepsCap h_s.scratch_cap.toNat + step.toNat]? =
        some (BitVec.ofNat 32 bump_bv.toNat) := by
      rw [hsc_s, hpk_sb4, List.getElem?_set_ne (by omega),
        hpk_sb3, List.getElem?_set_ne (by omega),
        hpk_sb2, List.getElem?_set_self h1_lt]
      exact congrArg some (BitVec.eq_of_toNat_eq
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bump_bv.isLt]))
    have hp2 : pk_sb4[2 * factorStepsCap h_s.scratch_cap.toNat + step.toNat]? =
        some (BitVec.ofNat 32 new_qn.toNat) := by
      rw [hsc_s, hpk_sb4, List.getElem?_set_ne (by omega),
        hpk_sb3, List.getElem?_set_self h2_lt]
      exact congrArg some (BitVec.eq_of_toNat_eq
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt new_qn.isLt]))
    have hp3 : pk_sb4[3 * factorStepsCap h_s.scratch_cap.toNat + step.toNat]? =
        some (BitVec.ofNat 32 (bump_bv.toNat + max_new.toNat)) := by
      rw [hsc_s, hpk_sb4, List.getElem?_set_self h3_lt]
      exact congrArg some hpar_bv
    have hcv_f : h_f.cur_vars = h_s.cur_vars := by rw [h_is_f]; rfl
    have hsc_cap_f : h_f.scratch_cap = h_s.scratch_cap := by rw [h_is_f]; rfl
    have ⟨hmat_raw, hlay_raw⟩ := tryLit_bvaMatrix_step
      (F_cur := F_cur) (h := h_s) (vs := vs_p)
      (step := step.toNat) (bump := bump_bv.toNat) (max_new := max_new.toNat)
      (new_qn := new_qn.toNat) (best_lit := best_lit) (sb_f := sb_f) (sb' := pk_sb4)
      hmat_p hlay_p (by rw [hsc_s]; exact hstep_lt) hbump2_le hnqn_ge2 hnqn_le
      (by simpa only [hcur_qn_nat] using hcur_le) hbest_lt hb_s hnm
      hsb_next_pres hsb_next_hi hp0 hp1 hp2 hp3
    have hmat_next : FactorBvaMatrixInv F_cur h_f vs_next (step.toNat + 1)
        (par_off + new_qn).toNat := by
      rw [hnext_bump]
      exact tryLit_bvaMatrix_congr hsc_cap_f hcv_f (by rw [h_is_f]; rfl) rfl rfl hmat_raw
    have hlay_next : FactorBvaLayout h_f vs_next (step.toNat + 1) :=
      tryLit_bvaLayout_congr hsc_cap_f rfl hlay_raw
    have hcnt_raw := tryLitCountedInv_step hb_s hlm_p_len
      hbest_lt (fun r hr => hsb_next_pres r (by omega) (by omega)
        (by rw [hsc_s]; omega) (by rw [hsc_s]; omega) (by rw [hsc_s]; omega))
      hp0 hcnt_p
    have hcnt_next : TryLitCountedInv h_f vs_next (step.toNat + 1) :=
      tryLitCountedInv_congr_scan (vs' := vs_next) hcv_f (by rw [h_is_f]; rfl)
        (fun _ _ => by simp [vs_next, vs_f, arrset_simp])
        (by simp [vs_next, vs_f, arrset_simp, lm1]) hcnt_raw
    have hcl_next : TryLitClearInv h_f vs_next 0 (step.toNat + 1) :=
      tryLitClearInv_of_counted hb_f hcnt_next
    have hcur_next : new_qn =
        vs_next.scratch_buf[2 * sc.toNat + ((step + 1#32).toNat - 1)]?.getD 0#32 := by
      rw [hstep1_eq, Nat.add_sub_cancel]
      change new_qn = pk_sb4[2 * sc.toNat + step.toNat]?.getD 0#32
      rw [← hsc_s, hp2]
      simp [Option.getD]
    exact hJs1 (par_off + new_qn) (step + 1#32) new_qn bk' br' h_f vs_next m_5
      (by simp only [hstep1_eq]; omega) hcur_next
      (by rw [hstep1_eq]; exact hcnt_next)
      ⟨h_is_ant_f, hb_f, hlen_next, hw_next, hnod_next, hmrk_next, hdm_f, hlv_f,
        har_f, hgu_f, hlmp_f, hscp_f, hscc_f, by rw [hstep1_eq]; omega,
        by rw [hstep1_eq]; omega, by rw [hnext_bump]; omega,
        by rw [hnext_bump]; omega, hbk',
        by rw [hstep1_eq]; exact hcl_next,
        by rw [hstep1_eq]; exact hmat_next,
        by rw [hstep1_eq]; exact hlay_next, hm_next⟩

private noncomputable def tryLitPickPostExpr (hp elimBound lmPtr scrPtr cap : BitVec 64)
    (sc bump_bv step cur_qn best_k : BitVec 32) (best_red : BitVec 64)
    (row_off best_lit : BitVec 32) (Js Js_1 : Cont [i32, i32, i32, i32, i64]) :
    Expr Val Cont [Ty.bool] :=
  cLet (OpCode.cmp CmpOp.eq i32 Ty.bool) (Arg.var best_lit, Arg.imm 4294967295, ()) fun p_73 =>
  Expr.jnz (Arg.var p_73.fst)
    (Expr.jump Js (Arg.var bump_bv, Arg.var step, Arg.var cur_qn, Arg.var best_k,
      Arg.var best_red, ()))
    (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ()) fun p_74 =>
     cLd i64 (Arg.var p_74.fst) fun ld_15 =>
     cLet (OpCode.cmp CmpOp.eq i64 Ty.bool) (Arg.var ld_15, Arg.imm 0, ()) fun p_75 =>
     Expr.jnz (Arg.var p_75.fst)
       (Expr.jump Js (Arg.var bump_bv, Arg.var step, Arg.var cur_qn, Arg.var best_k,
         Arg.var best_red, ()))
       (cLet (OpCode.zext 32 64) (Arg.var bump_bv, ()) fun p_76 =>
        cLet (OpCode.sub i64) (Arg.var cap, Arg.var p_76.fst, ()) fun p_77 =>
        cLet (OpCode.trunc 64 32) (Arg.var p_77.fst, ()) fun p_78 =>
        cLet (OpCode.lshr i32) (Arg.var p_78.fst, Arg.imm 1, ()) fun p_79 =>
        Expr.group (sig := [[i32]])
          (fun Js_2 => Blocks.cons (fun p_80 =>
            cLet (OpCode.cmp CmpOp.ult i32 Ty.bool) (Arg.var p_80.fst, Arg.imm 2, ()) fun p_81 =>
            Expr.jnz (Arg.var p_81.fst)
              (Expr.jump Js (Arg.var bump_bv, Arg.var step, Arg.var cur_qn, Arg.var best_k,
                Arg.var best_red, ()))
              (cLet (OpCode.add i32) (Arg.var bump_bv, Arg.var p_80.fst, ()) fun p_82 =>
               cLet (OpCode.zext 32 64) (Arg.var best_lit, ()) fun p_97 =>
               cLet (OpCode.add i64) (Arg.var lmPtr, Arg.var p_97.fst, ()) fun p_98 =>
               cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 1, ()) fun p_99 =>
               cSt i8 (Arg.var p_99.fst) (Arg.var p_98.fst)
               (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32])
                  "kissat_factor_filter_row"
                  (Arg.var hp, Arg.var row_off, Arg.var bump_bv, Arg.var p_82.fst,
                    Arg.var cur_qn, Arg.var best_lit, ()) fun p_83 =>
                tryLitAfterFilterExpr lmPtr scrPtr elimBound sc bump_bv step best_k best_red
                  p_82.fst best_lit p_83.fst Js Js_1)))
            Blocks.nil)
          (fun Js_2 =>
            cLet (OpCode.cmp CmpOp.ugt i32 Ty.bool) (Arg.var p_79.fst, Arg.var cur_qn, ()) fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.jump Js_2.fst (Arg.var cur_qn, ()))
              (Expr.jump Js_2.fst (Arg.var p_79.fst, ())))))

private theorem tryLitPickPost_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h_0 h_s : FullHdr} {vs vs_p : ArrVals} {R : Mem 64 → Prop} {m_p : Mem 64}
    {hp elimBound : BitVec 64} {sc bump_bv step cur_qn best_k row_off best_lit : BitVec 32}
    {best_red : BitVec 64} {Js Js_1 : Cont [i32, i32, i32, i32, i64]}
    (h_is_ant_s : h_s = h.set_ant_sz h_s.ant_sz)
    (hb_s : FactorHdrBounds h_s) (hlen_p : ArrLensOk h_s factorTryLitArrs vs_p)
    (hw_p : FactorWitnessInv F0 F_cur h_s vs_p)
    (hnod_e : ArenaVarsNodup h_s.arena_len.toNat vs_p.arena)
    (hmrk_p : MrkZero h_s vs_p) (hdm_e : h_s.dense_mode ≠ 0#64) (hlv_e : h_s.cur_level = 0#64)
    (har_e : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs vs_p.arena h_s.arena_len.toNat)
    (hgu_e : vs_p.glue_used = vs.glue_used)
    (hlmp_s : h_s.lit_mark = h_0.lit_mark) (hscp_s : h_s.scratch_buf = h_0.scratch_buf)
    (hscc_s : h_s.scratch_cap = h_0.scratch_cap)
    (hsc_def : sc.toNat = factorStepsCap h_0.scratch_cap.toNat)
    (hsc_pos : 1 ≤ sc.toNat) (hsc_le : sc.toNat ≤ 4096)
    (hstep1 : 1 ≤ step.toNat) (hstep_lt : step.toNat < sc.toNat)
    (hblo : 4 * sc.toNat ≤ bump_bv.toNat) (hbhi : bump_bv.toNat ≤ h_s.scratch_cap.toNat)
    (hbk : best_k = 0#32 ∨ (1 ≤ best_k.toNat ∧ best_k.toNat < step.toNat))
    (hcnt_p : TryLitCountedInv h_s vs_p step.toNat)
    (hmat_p : FactorBvaMatrixInv F_cur h_s vs_p step.toNat bump_bv.toNat)
    (hlay_p : FactorBvaLayout h_s vs_p step.toNat)
    (hbest : best_lit = 4294967295#32 ∨ best_lit.toNat < 2 * h_s.cur_vars.toNat)
    (h_ro_nat : (vs_p.scratch_buf[factorStepsCap h_s.scratch_cap.toNat +
        (step.toNat - 1)]?.getD 0#32).toNat = row_off.toNat)
    (h_qn_nat : (vs_p.scratch_buf[2 * factorStepsCap h_s.scratch_cap.toNat +
        (step.toNat - 1)]?.getD 0#32).toNat = cur_qn.toNat)
    (hcur_qn : cur_qn = vs_p.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32)
    (hm_p_tl : (Eq (h_s.At hp) ⋆ ArrSet h_s factorTryLitArrs vs_p ⋆ R) m_p)
    (hJs : ∀ b s cq bk br h_x vs_x m_x,
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m_x →
      Js (b, s, cq, bk, br, ()) m_x)
    (hJs1 : ∀ b s cq bk br h_x vs_x m_x,
      sc.toNat - s.toNat < sc.toNat - step.toNat →
      cq = vs_x.scratch_buf[2 * sc.toNat + (s.toNat - 1)]?.getD 0#32 →
      TryLitCountedInv h_x vs_x s.toNat →
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m_x →
      Js_1 (b, s, cq, bk, br, ()) m_x) :
    wp Γ Q X (tryLitPickPostExpr hp elimBound h_s.lit_mark h_s.scratch_buf h_s.scratch_cap sc
      bump_bv step cur_qn best_k best_red row_off best_lit Js Js_1) m_p := by
  have hsc_e : factorStepsCap h_s.scratch_cap.toNat = sc.toNat := by rw [hscc_s, ← hsc_def]
  have hcl_p := tryLitClearInv_of_counted hb_s hcnt_p
  have h_ex_p : Js (bump_bv, step, cur_qn, best_k, best_red, ()) m_p :=
    hJs bump_bv step cur_qn best_k best_red h_s vs_p m_p
      ⟨h_is_ant_s, hb_s, hlen_p, hw_p, hnod_e, hmrk_p, hdm_e, hlv_e, har_e, hgu_e,
        hlmp_s, hscp_s, hscc_s, hstep1, by omega, hblo, hbhi, hbk, hcl_p, hmat_p, hlay_p,
        hm_p_tl⟩
  dsimp only [tryLitPickPostExpr, cLet, cLd]
  sym =>
    fsteps_nogrp
    · ftactic => exact h_ex_p
    · ftactic => exact h_ex_p
    · ftactic =>
        have hbest_lt : best_lit.toNat < 2 * h_s.cur_vars.toNat := by
          rcases hbest with rfl | h_lt
          · exact absurd rfl hc
          · exact h_lt
        let cap32 := BitVec.truncate 32 h_s.scratch_cap
        have hcap_lt32 : h_s.scratch_cap.toNat < 2 ^ 32 := by
          have := hb_s.scratch_cap_lt; unfold dimacsBound at this; omega
        have hcap32_nat : cap32.toNat = h_s.scratch_cap.toNat := by
          simp only [cap32, BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hcap_lt32]
        have hcap64_eq : BitVec.zeroExtend 64 cap32 = h_s.scratch_cap :=
          BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth, hcap32_nat,
            Nat.mod_eq_of_lt (Nat.lt_trans hcap_lt32 (by decide : 2 ^ 32 < 2 ^ 64))])
        have harith := tryLit_step_cap_arith (cap := cap32) (bump := bump_bv)
          (cur_qn := cur_qn) (by rw [hcap32_nat]; exact hbhi)
          (by rw [hcap32_nat]; exact hcap_lt32)
        dsimp only at harith
        let rem := BitVec.truncate 32 (h_s.scratch_cap - BitVec.zeroExtend 64 bump_bv) >>> 1#32
        have hrem_eq : BitVec.truncate 32
            (BitVec.zeroExtend 64 cap32 - BitVec.zeroExtend 64 bump_bv) >>> 1#32 = rem := by
          rw [hcap64_eq]
        rw [hrem_eq] at harith
        apply wp_join_state1 (fun x : BitVec 32 => x)
          (fun max_new m'' =>
            max_new.toNat = min ((h_s.scratch_cap.toNat - bump_bv.toNat) / 2) cur_qn.toNat ∧
              m'' = m_p)
        · rintro Js2 max_new _ ⟨hmax_nat, rfl⟩
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic => exact h_ex_p
            · ftactic =>
                have hmax_ge2 : 2 ≤ max_new.toNat := by
                  have h2 : (2#32 : BitVec 32).toNat = 2 := rfl
                  exact Nat.not_lt.mp (by simpa [h2] using hc)
                let par_off := bump_bv + max_new
                have hbump2_le : bump_bv.toNat + 2 * max_new.toNat ≤ h_s.scratch_cap.toNat := by
                  omega
                have hpar_eq : par_off.toNat = bump_bv.toNat + max_new.toNat := by
                  dsimp only [par_off]
                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                have hmv_lt := hb_s.max_vars_lt
                unfold dimacsBound at hmv_lt
                have hlm_len : vs_p.lit_mark.length = 2 * h_s.max_vars.toNat :=
                  hlen_p .lit_mark (by decide)
                have h_lm_lt64 : vs_p.lit_mark.length < 2 ^ 64 := by omega
                have h_bl_lm : best_lit.toNat < vs_p.lit_mark.length := by
                  have := hb_s.cur_vars_le; omega
                rw [tryLit_split_clear_eq] at hm_p_tl
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i m_m lm1 hlm1 hlm1_len hm_m
                      let vs_m := vs_p.set .lit_mark lm1
                      have hlm1_len' : lm1.length = 2 * h_s.max_vars.toNat :=
                        hlm1_len.trans hlm_len
                      have hlen_m : ArrLensOk h_s factorTryLitArrs vs_m :=
                        tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hlm1_len') hlen_p
                      have hm_m_tl :
                          (Eq (h_s.At hp) ⋆ ArrSet h_s factorTryLitArrs vs_m ⋆ R) m_m := by
                        rw [tryLit_split_clear_eq]
                        have hrest : ArrSet h_s tryLitClearRest vs_m =
                            ArrSet h_s tryLitClearRest vs_p :=
                          ArrSet.set_of_not_mem (a := .lit_mark) (by decide) lm1
                        rw [hrest]
                        dsimp only [vs_m, ArrVals.set]
                        simpa only [sep_assoc] using hm_m
                      have hm_p_f := hm_m_tl
                      rw [tryLitArrs_split_filter h_s vs_m] at hm_p_f
                      have hpre_flt := tryLitCountedInv_to_filter_pre_mark hb_s hlm_len hbest_lt
                        hcnt_p
                      have hpre_flt1 : ∀ l < 2 * h_s.max_vars.toNat,
                          (vs_m.lit_mark[l]?.getD 0#8 &&& 2#8) = 0#8 := by
                        simpa [vs_m, arrset_simp, hlm1] using hpre_flt.1
                      have hpre_flt2 : ∀ r < step.toNat,
                          (vs_m.lit_mark[(vs_m.scratch_buf[r]?.getD 0#32).toNat]?.getD 0#8 &&&
                            1#8) ≠ 0#8 := by
                        simpa [vs_m, arrset_simp, hlm1] using hpre_flt.2
                      refine wp_call_of_spec _ _
                        (hFilter (hp, row_off, bump_bv, par_off, cur_qn, best_lit, ()) _ _ _
                          ⟨F_cur, h_s, vs_m, step.toNat, bump_bv.toNat,
                            (ArrSet h_s (List.filter (fun t => !decide (t ∈ factorFilterRowArrs))
                              factorTryLitArrs) vs_m ⋆ R),
                            hb_s, tryLit_arrLensOk_mono (by decide) hlen_m,
                            hw_p.arena, hw_p.watches, hnod_e, hlv_e, hdm_e,
                            (by rw [hsc_e]; exact hsc_pos), hstep1, (by rw [hsc_e]; exact hstep_lt),
                            h_ro_nat.symm, h_qn_nat.symm, rfl, (by rw [hpar_eq]; omega),
                            (by rw [hpar_eq, Nat.add_sub_cancel_left]; omega),
                            hbest_lt, hmat_p, hpre_flt1, hpre_flt2,
                            by simpa only [sep_assoc] using hm_p_f, ?_⟩)
                      intro new_qn sb_f ant_f m_f h_f vs_f max_new_n hsb_f_len hnqn_le hsb_pres
                        hnm hm_f
                      have hmax_eq : max_new_n = max_new.toNat := by
                        dsimp only [max_new_n]; rw [hpar_eq]; omega
                      rw [hmax_eq] at hnqn_le hsb_pres
                      have hm_f_tl : (Eq (h_f.At hp) ⋆ ArrSet h_f factorTryLitArrs
                          ((vs_p.set .lit_mark (vs_p.lit_mark.set best_lit.toNat 1#8)).set
                            .scratch_buf sb_f) ⋆ R) m_f := by
                        have h_cfg_f : h_s.CfgEq h_f := FullHdr.CfgEq.refl h_s
                        have hvs_eq : vs_m.set .scratch_buf sb_f =
                            (vs_p.set .lit_mark (vs_p.lit_mark.set best_lit.toNat 1#8)).set
                              .scratch_buf sb_f := by
                          simp [vs_m, hlm1]
                        rw [← hvs_eq, tryLitArrs_split_filter h_f (vs_m.set .scratch_buf sb_f)]
                        have hr : ArrSet h_f (List.filter (fun t =>
                            !decide (t ∈ factorFilterRowArrs)) factorTryLitArrs)
                              (vs_m.set .scratch_buf sb_f) =
                            ArrSet h_s (List.filter (fun t => !decide (t ∈ factorFilterRowArrs))
                              factorTryLitArrs) vs_m := by
                          rw [ArrSet.congr_hdr (FullHdr.CfgEq.symm h_cfg_f)]
                          exact ArrSet.set_of_not_mem (a := .scratch_buf) (by decide) sb_f
                        rw [hr]
                        simpa only [vs_f, sep_assoc] using hm_f
                      have hcur_le : new_qn.toNat ≤
                          (vs_p.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32).toNat := by
                        have hmn_le : max_new.toNat ≤ cur_qn.toNat := by
                          rw [hmax_nat]; exact Nat.min_le_right _ _
                        rw [← hcur_qn]
                        omega
                      exact tryLitAfterFilter_wp rfl h_is_ant_s hb_s hlen_p hw_p
                        hnod_e hmrk_p hdm_e hlv_e har_e hgu_e hlmp_s hscp_s hscc_s hsc_def hsc_le
                        hstep1 hstep_lt hblo hbhi hbk hcnt_p hmat_p hlay_p hbest_lt
                        hbump2_le hpar_eq (by rw [hsc_e]) hcur_le hsb_f_len hnqn_le
                        (fun idx h1 h2 h3 =>
                          hsb_pres idx h1 h2 (by simpa only [par_off, hpar_eq] using h3))
                        (fun nm hnm' => by
                          have h_it := hnm nm hnm'
                          dsimp only
                          rw [h_qn_nat, h_ro_nat]
                          simpa only [vs_m, arrset_simp, par_off, hpar_eq] using h_it)
                        hm_f_tl hJs hJs1
        · intro Js2 hJs2
          dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine ⟨?_, rfl⟩
                have hlt : cur_qn.toNat <
                    (h_s.scratch_cap.toNat - bump_bv.toNat) / 2 := hc
                omega
            · ftactic =>
                refine ⟨?_, rfl⟩
                change rem.toNat = _
                have hge : (h_s.scratch_cap.toNat - bump_bv.toNat) / 2 ≤ cur_qn.toNat := by
                  exact hc
                rw [harith.1, hcap32_nat]
                omega

private noncomputable def tryLitStepBodyExpr (hp initLits elimBound lmPtr scrPtr cap : BitVec 64)
    (sc f0 bump_bv step cur_qn best_k : BitVec 32) (best_red : BitVec 64)
    (row_off : BitVec 32) (Js Js_1 : Cont [i32, i32, i32, i32, i64]) :
    Expr Val Cont [Ty.bool] :=
  Expr.call (as := [i64, i32, i32, i64]) (bs := [i32]) "kissat_factor_scan_candidates"
    (Arg.var hp, Arg.var row_off, Arg.var cur_qn, Arg.var initLits, ()) fun p_71 =>
  Expr.call (as := [i64, i32, i32]) (bs := [i32]) "kissat_factor_pick_candidate"
    (Arg.var hp, Arg.var p_71.fst, Arg.var f0, ()) fun p_72 =>
  tryLitPickPostExpr hp elimBound lmPtr scrPtr cap sc bump_bv step cur_qn best_k best_red
    row_off p_72.fst Js Js_1

private theorem tryLitStepBody_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h_0 h_e : FullHdr} {vs vs_e : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    {hp initLits elimBound : BitVec 64} {sc f0 bump_bv step cur_qn best_k row_off : BitVec 32}
    {best_red : BitVec 64} {Js Js_1 : Cont [i32, i32, i32, i32, i64]}
    (h_is_ant0 : h_0 = h.set_ant_sz h_0.ant_sz)
    (hsc_def : sc.toNat = factorStepsCap h_0.scratch_cap.toNat)
    (hsc_pos : 1 ≤ sc.toNat) (hsc_le : sc.toNat ≤ 4096)
    (hf0 : f0.toNat < 2 * h_0.cur_vars.toNat)
    (_hinit : initLits.toNat ≤ 2 * h_0.cur_vars.toNat)
    (hstep_lt : step.toNat < sc.toNat) (_hcur_ge2 : 2 ≤ cur_qn.toNat)
    (hcur_qn : cur_qn = vs_e.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32)
    (hrow_def : row_off = vs_e.scratch_buf[sc.toNat + (step.toNat - 1)]?.getD 0#32)
    (hcnt : TryLitCountedInv h_e vs_e step.toNat)
    (hInv : TryLitExitInv F0 F_cur h h_0 vs hp sc R bump_bv step best_k h_e vs_e m')
    (hJs : ∀ b s cq bk br h_x vs_x m_x,
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m_x →
      Js (b, s, cq, bk, br, ()) m_x)
    (hJs1 : ∀ b s cq bk br h_x vs_x m_x,
      sc.toNat - s.toNat < sc.toNat - step.toNat →
      cq = vs_x.scratch_buf[2 * sc.toNat + (s.toNat - 1)]?.getD 0#32 →
      TryLitCountedInv h_x vs_x s.toNat →
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m_x →
      Js_1 (b, s, cq, bk, br, ()) m_x) :
    wp Γ Q X (tryLitStepBodyExpr hp initLits elimBound h_0.lit_mark h_0.scratch_buf
      h_0.scratch_cap sc f0 bump_bv step cur_qn best_k best_red row_off Js Js_1) m' := by
  rcases hInv with ⟨h_ant, hb_e, hlen_e, hw_e, hnod_e, hmrk_e, hdm_e, hlv_e, har_e, hgu_e,
    hlmp, hscp, hscc, hstep1, _, hblo, hbhi, hbk, _, hmat, hlay, hm'⟩
  have h_m_sc : (Eq (h_e.At hp) ⋆ ArrSet h_e factorScanArrs vs_e ⋆
      (ArrSet h_e (List.filter (fun t => !decide (t ∈ factorScanArrs))
        factorTryLitArrs) vs_e ⋆ R)) m' := by
    rw [tryLitArrs_split_scan h_e vs_e] at hm'
    simpa only [sep_assoc] using hm'
  have h_sc_pre := tryLitCountedInv_to_scan_pre hcnt
  have hrow_m := hmat.2.2.2.2.2 (step.toNat - 1) (by omega)
  have hsc_e : factorStepsCap h_e.scratch_cap.toNat = sc.toNat := by rw [hscc, ← hsc_def]
  have h_ro_nat : (vs_e.scratch_buf[factorStepsCap h_e.scratch_cap.toNat +
      (step.toNat - 1)]?.getD 0#32).toNat = row_off.toNat := by
    rw [hsc_e, ← hrow_def]
  have h_qn_nat : (vs_e.scratch_buf[2 * factorStepsCap h_e.scratch_cap.toNat +
      (step.toNat - 1)]?.getD 0#32).toNat = cur_qn.toNat := by
    rw [hsc_e, ← hcur_qn]
  have h_row_bnd : row_off.toNat + cur_qn.toNat ≤ h_e.scratch_cap.toNat := by
    have h1 := hrow_m.2.2.2.1; rw [h_ro_nat, h_qn_nat] at h1
    exact Nat.le_trans h1 hbhi
  have h_row_ent : ∀ i < cur_qn.toNat,
      FactorScanEntryOk h_e.cur_vars.toNat h_e.arena_len.toNat vs_e.arena
        (vs_e.scratch_buf[row_off.toNat + i]?.getD 0#32) := by
    intro i hi
    have hi' : i < (vs_e.scratch_buf[2 * factorStepsCap h_e.scratch_cap.toNat +
        (step.toNat - 1)]?.getD 0#32).toNat := by rw [h_qn_nat]; exact hi
    have ⟨res, _, _, hr, _, _⟩ := hrow_m.2.2.2.2.2 i hi'
    rw [h_ro_nat] at hr
    unfold FactorRowEntryOk at hr
    unfold FactorScanEntryOk
    by_cases hf : vs_e.scratch_buf[row_off.toNat + i]?.getD 0#32 &&& 2147483648#32 ≠ 0#32
    · simp only [eq_true hf, ite_true] at hr ⊢; exact hr.1
    · simp only [eq_false hf, ite_false] at hr ⊢; exact ⟨hr.1, hr.2.1⟩
  dsimp only [tryLitStepBodyExpr]
  refine wp_call_of_spec _ _ (hScan (hp, row_off, cur_qn, initLits, ()) m' _ _
    ⟨F_cur, h_e, vs_e,
      (ArrSet h_e (List.filter (fun t => !decide (t ∈ factorScanArrs))
        factorTryLitArrs) vs_e ⋆ R),
      hb_e, tryLit_arrLensOk_mono (by decide) hlen_e,
      hw_e.arena, hw_e.watches, hlv_e, hdm_e, h_sc_pre, h_row_bnd, h_row_ent, h_m_sc, ?_⟩)
  intro ncntd ar_s ws_s ws1_s ws2_s ant_s m_s h_s vs_s hlen_s har_pt_s hncnt_le hws1_s hm_s
  have h_is_ant_s : h_s = h.set_ant_sz h_s.ant_sz := by
    change h_e.set_ant_sz ant_s = h.set_ant_sz (h_e.set_ant_sz ant_s).ant_sz; rw [h_ant]; rfl
  have h_cfg_s : h_e.CfgEq h_s := FullHdr.CfgEq.refl h_e
  have hb_s : FactorHdrBounds h_s := { hb_e with }
  have hlen_s_tl : ArrLensOk h_s factorTryLitArrs vs_s :=
    tryLit_arrLensOk_congr_hdr h_cfg_s (tryLit_arrLensOk_set
      (by simp only [arrset_simp]; exact hlen_s .work_stk2 (by decide))
      (tryLit_arrLensOk_set
        (by simp only [arrset_simp]; exact hlen_s .work_stk1 (by decide))
        (tryLit_arrLensOk_set
          (by simp only [arrset_simp]; exact hlen_s .wsort (by decide))
          (tryLit_arrLensOk_set
            (by simp only [arrset_simp]; exact hlen_s .arena (by decide)) hlen_e))))
  have har_s_len : ar_s.length = h_e.arena_cap.toNat :=
    hlen_s .arena (by decide)
  have ⟨har_refs_es, hw_ar, hnod_ar, hmat_ar⟩ :=
    tryLit_scan_ar_preserve hb_e (hlen_e .arena (by decide)) har_s_len hw_e hnod_e hmat har_pt_s
  have hw_s : FactorWitnessInv F0 F_cur h_s vs_s :=
    tryLit_witnessInv_congr_ws hw_ar hlv_e rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmrk_s : MrkZero h_s vs_s := tryLit_mrkZero_of_eq_arr rfl rfl hmrk_e
  have hscc_es : h_s.scratch_cap = h_e.scratch_cap := rfl
  have hcv_es : h_s.cur_vars = h_e.cur_vars := rfl
  have hmv_es : h_s.max_vars = h_e.max_vars := rfl
  have hal_es : h_s.arena_len = h_e.arena_len := rfl
  have har_s_eq : vs_s.arena = (vs_e.set .arena ar_s).arena := rfl
  have hsb_s_eq : vs_s.scratch_buf = vs_e.scratch_buf := rfl
  have hlm_s_eq : vs_s.lit_mark = vs_e.lit_mark := rfl
  have hws1_s_eq : vs_s.work_stk1 = ws1_s := rfl
  have hcnt_s : TryLitCountedInv h_s vs_s step.toNat :=
    tryLitCountedInv_congr_scan hcv_es hmv_es (fun _ _ => by rw [hsb_s_eq]) hlm_s_eq hcnt
  have hmat_s : FactorBvaMatrixInv F_cur h_s vs_s step.toNat bump_bv.toNat :=
    tryLit_bvaMatrix_congr hscc_es hcv_es hal_es har_s_eq hsb_s_eq hmat_ar
  have hlay_s : FactorBvaLayout h_s vs_s step.toNat :=
    tryLit_bvaLayout_congr hscc_es hsb_s_eq hlay
  have hgu_s : vs_s.glue_used = vs.glue_used := hgu_e
  have har_refs_s : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs vs_s.arena h_s.arena_len.toNat := by
    intro r hr
    rw [hal_es, har_s_eq]
    exact har_refs_es r (har_e r hr)
  have hm_s_tl : (Eq (h_s.At hp) ⋆ ArrSet h_s factorTryLitArrs vs_s ⋆ R) m_s := by
    rw [tryLitArrs_split_scan h_s vs_s]
    have hr : ArrSet h_s (List.filter (fun t => !decide (t ∈ factorScanArrs))
        factorTryLitArrs) vs_s =
        ArrSet h_e (List.filter (fun t => !decide (t ∈ factorScanArrs))
          factorTryLitArrs) vs_e := by
      rw [ArrSet.congr_hdr (FullHdr.CfgEq.symm h_cfg_s)]
      dsimp only [vs_s]
      exact (ArrSet.set_of_not_mem (a := .work_stk2) (by decide) ws2_s).trans
        ((ArrSet.set_of_not_mem (a := .work_stk1) (by decide) ws1_s).trans
          ((ArrSet.set_of_not_mem (a := .wsort) (by decide) ws_s).trans
            (ArrSet.set_of_not_mem (a := .arena) (by decide) ar_s)))
    rw [hr]; simpa only [sep_assoc] using hm_s
  have hm_s_p : (Eq (h_s.At hp) ⋆ ArrSet h_s factorPickCandArrs vs_s ⋆
      (ArrSet h_s (List.filter (fun t => !decide (t ∈ factorPickCandArrs))
        factorTryLitArrs) vs_s ⋆ R)) m_s := by
    rw [tryLitArrs_split_pick h_s vs_s] at hm_s_tl
    simpa only [sep_assoc] using hm_s_tl
  have hf0_s : f0.toNat < 2 * h_s.cur_vars.toNat := by
    rw [hcv_es]
    have hc_eq : h_e.cur_vars = h_0.cur_vars := by rw [h_ant, h_is_ant0]; rfl
    rw [hc_eq]; exact hf0
  refine wp_call_of_spec _ _ (hPick (hp, ncntd, f0, ()) m_s _ _
    ⟨h_s, vs_s, (ArrSet h_s (List.filter (fun t => !decide (t ∈ factorPickCandArrs))
      factorTryLitArrs) vs_s ⋆ R),
      hb_s.max_vars_lt, hb_s.cur_vars_le,
      tryLit_arrLensOk_mono (by decide) hlen_s_tl,
      hf0_s, hncnt_le,
      (fun i hi => by
        have h2 := (hws1_s i hi).2
        rw [hcv_es, hws1_s_eq]; exact h2),
      hm_s_p, ?_⟩)
  intro best_lit ws_p m_p vs_p hws_p hbest hm_p
  have hlen_p : ArrLensOk h_s factorTryLitArrs vs_p :=
    tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hws_p) hlen_s_tl
  have hw_p : FactorWitnessInv F0 F_cur h_s vs_p :=
    tryLit_witnessInv_congr_ws hw_s hlv_e rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmrk_p : MrkZero h_s vs_p := tryLit_mrkZero_of_eq_arr rfl rfl hmrk_s
  have hsb_p_eq : vs_p.scratch_buf = vs_s.scratch_buf := rfl
  have har_p_eq : vs_p.arena = vs_s.arena := rfl
  have hlm_p_eq : vs_p.lit_mark = vs_s.lit_mark := rfl
  have hcnt_p : TryLitCountedInv h_s vs_p step.toNat :=
    tryLitCountedInv_congr_scan rfl rfl (fun _ _ => by rw [hsb_p_eq]) hlm_p_eq hcnt_s
  have hmat_p : FactorBvaMatrixInv F_cur h_s vs_p step.toNat bump_bv.toNat :=
    tryLit_bvaMatrix_congr rfl rfl rfl har_p_eq hsb_p_eq hmat_s
  have hlay_p : FactorBvaLayout h_s vs_p step.toNat :=
    tryLit_bvaLayout_congr rfl hsb_p_eq hlay_s
  have hm_p_tl : (Eq (h_s.At hp) ⋆ ArrSet h_s factorTryLitArrs vs_p ⋆ R) m_p := by
    rw [tryLitArrs_split_pick h_s vs_p]
    have hr : ArrSet h_s (List.filter (fun t => !decide (t ∈ factorPickCandArrs))
        factorTryLitArrs) vs_p =
        ArrSet h_s (List.filter (fun t => !decide (t ∈ factorPickCandArrs))
          factorTryLitArrs) vs_s :=
      ArrSet.set_of_not_mem (a := .wsort) (by decide) ws_p
    rw [hr]; simpa only [sep_assoc] using hm_p
  have hlmp_s : h_s.lit_mark = h_0.lit_mark := hlmp
  have hscp_s : h_s.scratch_buf = h_0.scratch_buf := hscp
  have hscc_s : h_s.scratch_cap = h_0.scratch_cap := hscc
  have h_ro_p : (vs_p.scratch_buf[factorStepsCap h_s.scratch_cap.toNat +
      (step.toNat - 1)]?.getD 0#32).toNat = row_off.toNat := by
    rw [hscc_es, hsb_p_eq, hsb_s_eq]; exact h_ro_nat
  have h_qn_p : (vs_p.scratch_buf[2 * factorStepsCap h_s.scratch_cap.toNat +
      (step.toNat - 1)]?.getD 0#32).toNat = cur_qn.toNat := by
    rw [hscc_es, hsb_p_eq, hsb_s_eq]; exact h_qn_nat
  have hcur_p : cur_qn = vs_p.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32 := by
    rw [hsb_p_eq, hsb_s_eq]; exact hcur_qn
  have hnod_p : ArenaVarsNodup h_s.arena_len.toNat vs_p.arena := by
    rw [har_p_eq]; exact hnod_ar
  have hdm_s : h_s.dense_mode ≠ 0#64 := by
    rw [show h_s.dense_mode = h_e.dense_mode from rfl]; exact hdm_e
  have hlv_s : h_s.cur_level = 0#64 := by
    rw [show h_s.cur_level = h_e.cur_level from rfl]; exact hlv_e
  rw [← hlmp_s, ← hscp_s, ← hscc_s]
  clear hm' h_m_sc hm_s hm_s_tl hm_s_p hm_p
  exact tryLitPickPost_wp hFilter h_is_ant_s hb_s hlen_p hw_p hnod_p hmrk_p hdm_s hlv_s
    (by intro r hr; rw [har_p_eq]; exact har_refs_s r hr) hgu_s hlmp_s hscp_s hscc_s hsc_def
    hsc_pos hsc_le hstep1 hstep_lt hblo hbhi hbk hcnt_p hmat_p hlay_p hbest h_ro_p h_qn_p
    hcur_p hm_p_tl hJs hJs1

private theorem tryLitStepLoop_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h_0 : FullHdr} {vs vs_0 : ArrVals} {R : Mem 64 → Prop} {m_0 : Mem 64}
    {hp initLits elimBound : BitVec 64} {sc f0 bump0 r0n0 : BitVec 32}
    (h_is_ant0 : h_0 = h.set_ant_sz h_0.ant_sz)
    (hb_0 : FactorHdrBounds h_0) (hlen_0 : ArrLensOk h_0 factorTryLitArrs vs_0)
    (hw_0 : FactorWitnessInv F0 F_cur h_0 vs_0)
    (hnod_0 : ArenaVarsNodup h_0.arena_len.toNat vs_0.arena)
    (hmrk_0 : MrkZero h_0 vs_0) (hdm_0 : h_0.dense_mode ≠ 0#64) (hlv_0 : h_0.cur_level = 0#64)
    (h_ar_eq : vs_0.arena = vs.arena) (h_gu_eq : vs_0.glue_used = vs.glue_used)
    (hsc_def : sc.toNat = factorStepsCap h_0.scratch_cap.toNat)
    (hsc_pos : 1 ≤ sc.toNat) (hsc_le : sc.toNat ≤ 4096)
    (h4sc_le : 4 * sc.toNat ≤ h_0.scratch_cap.toNat)
    (hbump0_lo : 4 * sc.toNat ≤ bump0.toNat)
    (hbump0_hi : bump0.toNat ≤ h_0.scratch_cap.toNat)
    (hf0 : f0.toNat < 2 * h_0.cur_vars.toNat)
    (hinit : initLits.toNat ≤ 2 * h_0.cur_vars.toNat)
    (hcnt_0 : TryLitCountedInv h_0 vs_0 1)
    (hmat_0 : FactorBvaMatrixInv F_cur h_0 vs_0 1 bump0.toNat)
    (hlay_0 : FactorBvaLayout h_0 vs_0 1)
    (hcur_0 : r0n0 = vs_0.scratch_buf[2 * sc.toNat]?.getD 0#32)
    (hm_0 : (Eq (h_0.At hp) ⋆ ArrSet h_0 factorTryLitArrs vs_0 ⋆ R) m_0)
    (hQ : ∀ (ok : Bool) (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom'
        bva' asz' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorTryLitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' asz' rsz'
      FactorHdrBounds h' → ArrLensOk h' factorTryLitArrs vs' →
        (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → LmZero h' vs' →
        h'.dense_mode ≠ 0#64 → h'.cur_level = 0#64 →
        h.cur_vars.toNat ≤ h'.cur_vars.toNat → h.arena_len.toNat ≤ h'.arena_len.toNat →
        (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
          r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (ok = true → h'.cur_vars.toNat = h.cur_vars.toNat + 1 ∧
          ∃ k, FactorBvaCommittedOk h' vs' k) →
        (Eq (h'.At hp) ⋆ ArrSet h' factorTryLitArrs vs' ⋆ R) m' →
        Q (ok, ()) m') :
    wp Γ Q X (tryLitStepLoopExpr hp h_0.lit_mark h_0.scratch_buf h_0.scratch_cap initLits
      elimBound sc f0 bump0 r0n0) m_0 := by
  let proj : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 64 × FullHdr × ArrVals →
      Tup Val [i32, i32, i32, i32, i64] :=
    fun (bump_bv, step, cur_qn, best_k, best_red, _, _) =>
      (bump_bv, step, cur_qn, best_k, best_red, ())
  unfold tryLitStepLoopExpr
  dsimp only [tryLitStepLoopSub, cLet, cLd, cSt]
  apply wp_join_state proj
    (fun (bump_bv, step, _cur_qn, best_k, _, h_e, vs_e) m' =>
      TryLitExitInv F0 F_cur h h_0 vs hp sc R bump_bv step best_k h_e vs_e m')
  · rintro J ⟨bump_bv, step, _cur_qn, best_k, _best_red, h_e, vs_e⟩ m' hInv
    rcases hInv with ⟨h_ant, hb_e, hlen_e, hw_e, hnod_e, hmrk_e, hdm_e, hlv_e, har_e, hgu_e,
      hlmp, hscp, hscc, hstep1, hstep_sc, hblo, hbhi, hbk, hcl, hmat, hlay, hm'⟩
    rw [Blocks.get_here, ← hlmp, ← hscp]
    refine tryLitClearCommit_wp hCommit h_ant hb_e hlen_e hw_e hnod_e hmrk_e hdm_e hlv_e
      (fun r hr => by
        have hal_eq : h_e.arena_len = h.arena_len := by rw [h_ant]; rfl
        rw [← hal_eq]; exact har_e r hr)
      hgu_e (by rw [hscc, ← hsc_def]) hstep_sc (by rw [hscc]; exact h4sc_le)
      hcl hbk hmat hlay hm' ?_
    intro ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz'
      rsz' vs' m'' _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hgu' hok hm''
    exact hQ ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz'
      rsz' vs' m'' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hgu'
      (fun hok' => ⟨(hok hok').1, best_k.toNat, (hok hok').2⟩) hm''
  · intro Js hJs
    apply wp_while_state proj (fun (_, step, _, _, _, _, _) => sc.toNat - step.toNat)
      (fun (bump_bv, step, cur_qn, best_k, _, h_e, vs_e) m' =>
        cur_qn = vs_e.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32 ∧
        TryLitCountedInv h_e vs_e step.toNat ∧
        TryLitExitInv F0 F_cur h h_0 vs hp sc R bump_bv step best_k h_e vs_e m')
    · intro Js1 hJs1
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hcl_0 := tryLitClearInv_of_counted hb_0 hcnt_0
            have har_refs_0 : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
                r ∈ arenaClauseRefs vs_0.arena h_0.arena_len.toNat := by
              intro r hr
              have hal0 : h_0.arena_len = h.arena_len := by rw [h_is_ant0]; rfl
              rw [hal0, h_ar_eq]; exact hr
            exact hJs1 (bump0, 1#32, r0n0, 0#32, 0#64, h_0, vs_0) m_0
              ⟨by simpa using hcur_0, hcnt_0,
                ⟨h_is_ant0, hb_0, hlen_0, hw_0, hnod_0, hmrk_0, hdm_0, hlv_0, har_refs_0,
                  h_gu_eq, rfl, rfl, rfl, by decide, hsc_pos, hbump0_lo, hbump0_hi,
                  Or.inl rfl, hcl_0, hmat_0, hlay_0, hm_0⟩⟩
    · rintro Js1 ⟨bump_bv, step, cur_qn, best_k, best_red, h_e, vs_e⟩ m' ⟨hcur_qn, hcnt_e, hInv⟩
        hrec
      rcases hInv with ⟨h_ant, hb_e, hlen_e, hw_e, hnod_e, hmrk_e, hdm_e, hlv_e, har_e, hgu_e,
        hlmp, hscp, hscc, hstep1, hstep_sc, hblo, hbhi, hbk, hcl, hmat, hlay, hm_e⟩
      have hInv : TryLitExitInv F0 F_cur h h_0 vs hp sc R bump_bv step best_k h_e vs_e m' :=
        ⟨h_ant, hb_e, hlen_e, hw_e, hnod_e, hmrk_e, hdm_e, hlv_e, har_e, hgu_e,
          hlmp, hscp, hscc, hstep1, hstep_sc, hblo, hbhi, hbk, hcl, hmat, hlay, hm_e⟩
      rw [Blocks.get_here, ← hlmp, ← hscp, ← hscc]
      dsimp only [proj]
      have hmv_lt := hb_e.max_vars_lt
      have hsc_lt := hb_e.scratch_cap_lt
      unfold dimacsBound at hmv_lt hsc_lt
      have hsb_len : vs_e.scratch_buf.length = h_e.scratch_cap.toNat :=
        hlen_e .scratch_buf (by decide)
      have h_sb_lt64 : 4 * vs_e.scratch_buf.length < 2 ^ 64 := by omega
      have h_sb_idx : (sc + step - 1#32).toNat = sc.toNat + step.toNat - 1 := by
        have hs1 := tryLit_bv32_sub1_idx (sc := sc.toNat) (s := step.toNat)
          hsc_le hstep1 hstep_sc
        simpa [BitVec.ofNat_toNat, Nat.add_sub_assoc hstep1] using hs1
      have h_sb_lt : (sc + step - 1#32).toNat < vs_e.scratch_buf.length := by
        rw [h_sb_idx, hsb_len]; omega
      have hm'_cl := hm_e
      clear hm_e
      rw [tryLit_split_clear_eq] at hm'_cl
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hant_nz : 0 < h_e.ant_sz.toNat := hc
            have hcur_ge2 : 2 ≤ cur_qn.toNat := by assumption
            have hstep_lt : step.toNat < sc.toNat := by assumption
            clear hm'_cl
            rw [hlmp, hscp, hscc]
            have h_sb_lt' : sc.toNat + step.toNat - 1 < vs_e.scratch_buf.length := by
              rw [← h_sb_idx]; exact h_sb_lt
            have hidx_nat : sc.toNat + step.toNat - 1 = sc.toNat + (step.toNat - 1) := by
              omega
            have h_sb_lt2 : sc.toNat + (step.toNat - 1) < vs_e.scratch_buf.length := by
              rw [← hidx_nat]; exact h_sb_lt'
            have hrow_d : vs_e.scratch_buf[sc.toNat + step.toNat - 1]'h_sb_lt' =
                vs_e.scratch_buf[sc.toNat + (step.toNat - 1)]?.getD 0#32 := by
              simp only [hidx_nat, List.getElem?_eq_getElem h_sb_lt2, Option.getD]
            exact tryLitStepBody_wp hScan hPick hFilter h_is_ant0 hsc_def hsc_pos hsc_le hf0
              hinit hstep_lt hcur_ge2 hcur_qn hrow_d hcnt_e hInv
              (fun b s cq bk br h_x vs_x m_x hx =>
                hJs (b, s, cq, bk, br, h_x, vs_x) m_x hx)
              (fun b s cq bk br h_x vs_x m_x hmeas hcq hcnt_x hx =>
                hrec (b, s, cq, bk, br, h_x, vs_x) m_x hmeas ⟨hcq, hcnt_x, hx⟩)
        · ftactic =>
            clear hm'_cl
            exact hJs (bump_bv, step, cur_qn, best_k, best_red, h_e, vs_e) m' hInv
        · ftactic =>
            clear hm'_cl
            exact hJs (bump_bv, step, cur_qn, best_k, best_red, h_e, vs_e) m' hInv
        · ftactic =>
            clear hm'_cl
            exact hJs (bump_bv, step, cur_qn, best_k, best_red, h_e, vs_e) m' hInv

private abbrev TryLitPostQ (F0 : CNF Nat) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (hp : BitVec 64) (Q : Post [Ty.bool]) : Prop :=
  ∀ (ok : Bool) (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom'
      bva' asz' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
    have h' := factorTryLitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
      oom' bva' asz' rsz'
    FactorHdrBounds h' → ArrLensOk h' factorTryLitArrs vs' →
      (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → LmZero h' vs' →
      h'.dense_mode ≠ 0#64 → h.cur_vars.toNat ≤ h'.cur_vars.toNat →
      h.arena_len.toNat ≤ h'.arena_len.toNat →
      (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
        r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      h.trail_end.toNat ≤ h'.trail_end.toNat →
      vs'.glue_used[23]? = vs.glue_used[23]? →
      (ok = true → h.cur_vars.toNat < h'.cur_vars.toNat ∧
        ∃ bk, FactorBvaCommittedOk h' vs' bk) →
      (Eq (h'.At hp) ⋆ ArrSet h' factorTryLitArrs vs' ⋆ R) m' → Q (ok, ()) m'

private theorem tryLitPostRow0_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m_r0 : Mem 64}
    {hp initLits : BitVec 64} {sc f0 hdr_sz r0n : BitVec 32} {fticks : BitVec 64}
    {sb : List (BitVec 32)}
    (hb : FactorHdrBounds h) (hlen : ArrLensOk h factorTryLitArrs vs)
    (hw : FactorWitnessInv F0 F_cur h vs) (hnod : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hmrk : MrkZero h vs) (hlm_zero : LmZero h vs) (hdm : h.dense_mode ≠ 0#64)
    (hf0 : f0.toNat < 2 * h.cur_vars.toNat) (hinit_le : initLits.toNat ≤ 2 * h.cur_vars.toNat)
    (hsc_def : sc.toNat = factorStepsCap h.scratch_cap.toNat)
    (hsc_pos : 1 ≤ sc.toNat) (hsc_le : sc.toNat ≤ 4096)
    (hhdr32 : hdr_sz.toNat = 4 * sc.toNat) (h4sc_le : 4 * sc.toNat ≤ h.scratch_cap.toNat)
    (hrm_le : 4 * sc.toNat + r0n.toNat ≤ h.scratch_cap.toNat)
    (hsb_r0_len : sb.length = vs.scratch_buf.length)
    (hinv_r0 : TryLitRow0Inv F_cur h (vs.set .scratch_buf sb) f0.toNat sc.toNat r0n.toNat)
    (hm_r0 : (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs (vs.set .scratch_buf sb) ⋆ R) m_r0)
    (hQ : TryLitPostQ F0 h vs R hp Q) :
    wp Γ Q X (tryLitPostRow0Expr hp h.lit_mark h.scratch_buf h.scratch_cap initLits
      sc f0 hdr_sz r0n fticks) m_r0 := by
  let vs_r0 := vs.set .scratch_buf sb
  have hlv : h.cur_level = 0#64 := hw.cur_level_zero
  have hmv_lt := hb.max_vars_lt
  have hcv_le := hb.cur_vars_le
  have hsc_lt := hb.scratch_cap_lt
  unfold dimacsBound at hmv_lt hsc_lt
  have hsb_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hr0_sb_len : vs_r0.scratch_buf.length = h.scratch_cap.toNat := by
    dsimp only [vs_r0, ArrVals.set]; exact hsb_r0_len.trans hsb_len
  have hr0_lm_len : vs_r0.lit_mark.length = 2 * h.max_vars.toNat := hlm_len
  have hr0_ar : vs_r0.arena = vs.arena := rfl
  have hlen_r0 : ArrLensOk h factorTryLitArrs vs_r0 :=
    tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hsb_r0_len.trans hsb_len) hlen
  have hw_r0 : FactorWitnessInv F0 F_cur h vs_r0 :=
    tryLit_witnessInv_congr_ws hw hlv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmrk_r0 : MrkZero h vs_r0 := tryLit_mrkZero_of_eq_arr rfl rfl hmrk
  have hlm_r0 : LmZero h vs_r0 := tryLit_lmZero_of_eq_arr rfl rfl hlm_zero
  have h_sb_lt64 : 4 * vs_r0.scratch_buf.length < 2 ^ 64 := by omega
  have h_lm_lt64 : vs_r0.lit_mark.length < 2 ^ 64 := by omega
  have hidx2 : (2#32 * sc).toNat = 2 * sc.toNat := by
    simpa [BitVec.ofNat_toNat] using
      tryLit_bv32_idx_mul_props (sc := sc.toNat) (k := 2) (s := 0) hsc_le (by decide) (by omega)
  have hidx3 : (3#32 * sc).toNat = 3 * sc.toNat := by
    simpa [BitVec.ofNat_toNat] using
      tryLit_bv32_idx_mul_props (sc := sc.toNat) (k := 3) (s := 0) hsc_le (by decide) (by omega)
  dsimp only [tryLitPostRow0Expr, cLet, cLd, cSt]
  apply wp_join_state1 (fun x : BitVec 64 => x) (fun _ m'' => m'' = m_r0)
  · rintro Js' asz' _ rfl
    rw [Blocks.get_here]
    let h_0 := h.set_ant_sz asz'
    have h_cfg0 : h.CfgEq h_0 := FullHdr.CfgEq.refl h
    have hb_0 : FactorHdrBounds h_0 := { hb with }
    have hlen_0 : ArrLensOk h_0 factorTryLitArrs vs_r0 :=
      tryLit_arrLensOk_congr_hdr h_cfg0 hlen_r0
    have hw_0 : FactorWitnessInv F0 F_cur h_0 vs_r0 :=
      tryLit_witnessInv_congr_ws hw_r0 hlv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have h_hdr0 : h_0 = factorTryLitHdr h h_0.cur_vars h_0.arena_len h_0.arena_garbage h_0.wlen
        h_0.wusable h_0.trail_end h_0.unassigned h_0.unflushed h_0.num_irred h_0.num_binary
        h_0.heap_len h_0.q_first h_0.q_last h_0.inconsistent h_0.oom h_0.bva_cnt asz'
        h_0.res_sz := tryLit_hdr_after_ant h asz'
    have hnod_0 : ArenaVarsNodup h_0.arena_len.toNat vs_r0.arena := by
      rw [show h_0.arena_len = h.arena_len from rfl, hr0_ar]; exact hnod
    have hdm_0 : h_0.dense_mode ≠ 0#64 := by
      rw [show h_0.dense_mode = h.dense_mode from rfl]; exact hdm
    have h_lm0_eq : h_0.lit_mark = h.lit_mark := rfl
    have h_sc0_eq : h_0.scratch_buf = h.scratch_buf := rfl
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i m_ant hm_ant
          have hm_fail : (Eq (h_0.At hp) ⋆ ArrSet h_0 factorTryLitArrs vs_r0 ⋆ R) m_ant := by
            rw [tryLit_arrSet_congr_set_ant]; simpa only [sep_assoc] using hm_ant
          exact hQ false h_0.cur_vars h_0.arena_len h_0.arena_garbage h_0.wlen h_0.wusable
            h_0.trail_end h_0.unassigned h_0.unflushed h_0.num_irred h_0.num_binary h_0.heap_len
            h_0.q_first h_0.q_last h_0.inconsistent h_0.oom h_0.bva_cnt asz' h_0.res_sz vs_r0 m_ant
            (h_hdr0 ▸ hb_0) (h_hdr0 ▸ hlen_0) ⟨F_cur, h_hdr0 ▸ hw_0⟩ (h_hdr0 ▸ hnod_0)
            (h_hdr0 ▸ hmrk_r0) (h_hdr0 ▸ hlm_r0) (by rw [← h_hdr0]; exact hdm_0) (Nat.le_refl _)
            (Nat.le_refl _) (fun _ hr => by rw [← h_hdr0]; exact hr) (Nat.le_refl _) rfl
            (fun hb_f => Bool.noConfusion hb_f) (h_hdr0 ▸ hm_fail)
      · ftactic =>
          rename_i m_ant hm_ant
          have h_r0n_ge2 : 2 ≤ r0n.toNat := by
            have h2 : (2#32 : BitVec 32).toNat = 2 := rfl
            exact Nat.not_lt.mp (by simpa [h2] using hc)
          have hm_ant_tl : (Eq (h_0.At hp) ⋆ ArrSet h_0 factorTryLitArrs vs_r0 ⋆ R) m_ant := by
            rw [tryLit_arrSet_congr_set_ant]; simpa only [sep_assoc] using hm_ant
          rw [tryLit_split_clear_eq] at hm_ant_tl
          rw [← h_lm0_eq, ← h_sc0_eq]
          clear hm_r0 hm_ant
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i _ pk_sb1 hpk1 hl1 _ _ pk_sb2 hpk2 hl2 _ _ pk_sb3 hpk3 hl3 _
                  _ pk_sb4 hpk4 hl4 _ m_0 pk_lm hpk_lm hlm5 hm_0_raw
                let vs_0 := (vs_r0.set .scratch_buf pk_sb4).set .lit_mark pk_lm
                have hm_0 : (Eq (h_0.At hp) ⋆ ArrSet h_0 factorTryLitArrs vs_0 ⋆ R) m_0 := by
                  rw [tryLit_split_clear_eq]
                  have hrest : ArrSet h_0 tryLitClearRest vs_0 =
                      ArrSet h_0 tryLitClearRest vs_r0 := by
                    dsimp only [vs_0]
                    exact (ArrSet.set_of_not_mem (a := .lit_mark) (by decide) pk_lm).trans
                      (ArrSet.set_of_not_mem (a := .scratch_buf) (by decide) pk_sb4)
                  rw [hrest]
                  change (Eq (h_0.At hp) ⋆ (array (t := i8) h_0.lit_mark pk_lm ⋆
                    (array (t := i32) h_0.scratch_buf pk_sb4 ⋆
                      ArrSet h_0 tryLitClearRest vs_r0)) ⋆ R) m_0
                  simpa only [sep_assoc] using hm_0_raw
                have hpk1_len : pk_sb1.length = h_0.scratch_cap.toNat := hl1.trans hr0_sb_len
                have hpk2_len : pk_sb2.length = h_0.scratch_cap.toNat := hl2.trans hpk1_len
                have hpk3_len : pk_sb3.length = h_0.scratch_cap.toNat := hl3.trans hpk2_len
                have hpk4_len : pk_sb4.length = h_0.scratch_cap.toNat := hl4.trans hpk3_len
                have hlm0_len : pk_lm.length = 2 * h_0.max_vars.toNat := hlm5.trans hlm_len
                have hlen_0' : ArrLensOk h_0 factorTryLitArrs vs_0 :=
                  tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hlm0_len)
                    (tryLit_arrLensOk_set (by simp only [arrset_simp]; exact hpk4_len) hlen_0)
                have h0_ar : vs_0.arena = vs_r0.arena := rfl
                have h0_sb : vs_0.scratch_buf = pk_sb4 := rfl
                have h0_lm : vs_0.lit_mark = pk_lm := rfl
                have hw_0' : FactorWitnessInv F0 F_cur h_0 vs_0 :=
                  tryLit_witnessInv_congr_ws hw_0 hlv rfl rfl rfl rfl rfl h0_ar rfl rfl rfl
                    rfl rfl rfl rfl
                have hmrk_0 : MrkZero h_0 vs_0 := tryLit_mrkZero_of_eq_arr rfl rfl hmrk_r0
                have hnod_0' : ArenaVarsNodup h_0.arena_len.toNat vs_0.arena := by
                  rw [h0_ar]; exact hnod_0
                have h0_lt : 0 < vs_r0.scratch_buf.length := by omega
                have h1_lt : sc.toNat < pk_sb1.length := by
                  rw [hpk1_len]; exact Nat.lt_of_lt_of_le (by omega) h4sc_le
                have h2_lt : 2 * sc.toNat < pk_sb2.length := by
                  rw [hpk2_len]; exact Nat.lt_of_lt_of_le (by omega) h4sc_le
                have h3_lt : 3 * sc.toNat < pk_sb3.length := by
                  rw [hpk3_len]; exact Nat.lt_of_lt_of_le (by omega) h4sc_le
                have hs0 : pk_sb4[0]? = some f0 := by
                  rw [hpk4, List.getElem?_set_ne (by omega), hpk3, List.getElem?_set_ne (by omega),
                    hpk2, List.getElem?_set_ne (by omega), hpk1, List.getElem?_set_self h0_lt]
                have h4bv : hdr_sz = BitVec.ofNat 32 (4 * sc.toNat) := BitVec.eq_of_toNat_eq (by
                  rw [hhdr32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
                have hs1 : pk_sb4[sc.toNat]? = some (BitVec.ofNat 32 (4 * sc.toNat)) := by
                  rw [hpk4, List.getElem?_set_ne (by omega), hpk3, List.getElem?_set_ne (by omega),
                    hpk2, List.getElem?_set_self h1_lt]
                  exact congrArg some h4bv
                have hr0nbv : r0n = BitVec.ofNat 32 r0n.toNat :=
                  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt r0n.isLt])
                have hs2 : pk_sb4[2 * sc.toNat]? = some (BitVec.ofNat 32 r0n.toNat) := by
                  rw [hpk4, List.getElem?_set_ne (by omega), hpk3, List.getElem?_set_self h2_lt]
                  exact congrArg some hr0nbv
                have hrow : ∀ m' < r0n.toNat,
                    pk_sb4[4 * sc.toNat + m']? = vs_r0.scratch_buf[4 * sc.toNat + m']? := by
                  intro m' hm'
                  rw [hpk4, List.getElem?_set_ne (by omega), hpk3, List.getElem?_set_ne (by omega),
                    hpk2, List.getElem?_set_ne (by omega), hpk1, List.getElem?_set_ne (by omega)]
                have ⟨hmat_0_raw, hlay_0_raw⟩ := tryLit_row0_init_matrix
                  hb (by omega) hsc_def (by omega) h_r0n_ge2 hf0 hinv_r0 hs0 hs1 hs2 hrow
                have h0_ar_sb : vs_0.arena = (vs_r0.set .scratch_buf pk_sb4).arena := rfl
                have h0_sb_sb : vs_0.scratch_buf =
                    (vs_r0.set .scratch_buf pk_sb4).scratch_buf := rfl
                have hmat_0 : FactorBvaMatrixInv F_cur h_0 vs_0 1 (4 * sc.toNat + r0n.toNat) :=
                  tryLit_bvaMatrix_congr rfl rfl rfl h0_ar_sb h0_sb_sb hmat_0_raw
                have hlay_0 : FactorBvaLayout h_0 vs_0 1 :=
                  tryLit_bvaLayout_congr rfl h0_sb_sb hlay_0_raw
                have hcnt_0_raw := tryLitCountedInv_init hlm_r0 hb hr0_lm_len hf0 hs0
                let vs_lm := (vs_r0.set .scratch_buf pk_sb4).set
                  .lit_mark (vs_r0.lit_mark.set f0.toNat 1#8)
                have h0_sb_eq : vs_0.scratch_buf = vs_lm.scratch_buf := rfl
                have h0_lm_eq : vs_0.lit_mark = vs_lm.lit_mark := h0_lm.trans hpk_lm
                have hcnt_0 : TryLitCountedInv h_0 vs_0 1 :=
                  tryLitCountedInv_congr_scan rfl rfl (fun _ _ => by rw [h0_sb_eq])
                    h0_lm_eq hcnt_0_raw
                have hbump0_eq : (hdr_sz + r0n).toNat = 4 * sc.toNat + r0n.toNat := by
                  rw [BitVec.toNat_add, hhdr32, Nat.mod_eq_of_lt (by omega)]
                have hcur_0 : r0n = vs_0.scratch_buf[2 * sc.toNat]?.getD 0#32 := by
                  rw [h0_sb, hs2]; exact hr0nbv
                refine tryLitStepLoop_wp hScan hPick hFilter hCommit rfl hb_0 hlen_0' hw_0'
                  hnod_0' hmrk_0 hdm_0 hlv (h0_ar.trans hr0_ar) rfl hsc_def hsc_pos hsc_le
                  (by omega) (by rw [hbump0_eq]; omega) (by rw [hbump0_eq]; exact hrm_le) hf0
                  hinit_le hcnt_0 (by rw [hbump0_eq]; exact hmat_0) hlay_0 hcur_0 hm_0 ?_
                intro ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
                  asz'' rsz' vs_fin m_fin h1 h2 h3 h4 h5 h6 h7 h8 _ h9 h10 h11 h12 hgu' h13 hm_fin
                exact hQ ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
                  asz'' rsz' vs_fin m_fin h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hgu'
                  (fun hok => ⟨show h.cur_vars.toNat < h1.cur_vars.toNat from by
                    have := (h13 hok).1; omega, (h13 hok).2⟩) hm_fin
  · intro Js' hJs'
    dsimp only
    sym =>
      fsteps_nogrp
      · ftactic => exact rfl
      · ftactic => exact rfl

private theorem tryLitRow0Phase_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {hp init_cv : BitVec 64} {sc f0 : BitVec 32}
    (hb : FactorHdrBounds h) (hlen : ArrLensOk h factorTryLitArrs vs)
    (hw : FactorWitnessInv F0 F_cur h vs) (hnod : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hmrk : MrkZero h vs) (hlm_zero : LmZero h vs) (hdm : h.dense_mode ≠ 0#64)
    (hf0 : f0.toNat < 2 * h.cur_vars.toNat)
    (hsc_bv : sc = BitVec.ofNat 32 (factorStepsCap h.scratch_cap.toNat))
    (hsc_def : sc.toNat = factorStepsCap h.scratch_cap.toNat) (hsc_pos : 1 ≤ sc.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs ⋆ R) m)
    (hfail : Q (false, ()) m)
    (hQ : TryLitPostQ F0 h vs R hp Q) :
    wp Γ Q X (tryLitRow0PhaseExpr hp init_cv h.values h.watch_vec h.arena h.watch_stk
      h.lit_mark h.scratch_buf h.scratch_cap sc f0) m := by
  have hmv_lt := hb.max_vars_lt
  have hcv_le := hb.cur_vars_le
  have hsc_lt := hb.scratch_cap_lt
  have hwc_lt := hb.wcap_lt
  have hac_lt := hb.arena_cap_lt
  unfold dimacsBound at hmv_lt hsc_lt hwc_lt hac_lt
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hstk_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hsb_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have h_wv_lt64 : 4 * vs.watch_vec.length < 2 ^ 64 := by omega
  have ⟨hshl_e, hshl_o⟩ := tryLit_bv32_shl1_props (x := f0) (n := 2 * h.cur_vars.toNat)
    hf0 (by omega)
  have hwv_e : (BitVec.zeroExtend 64 f0 <<< BitVec.signExtend 64 1#32).toNat <
      vs.watch_vec.length := by rw [hshl_e]; omega
  have hwv_o : (BitVec.zeroExtend 64 f0 <<< BitVec.signExtend 64 1#32 + 1#64).toNat <
      vs.watch_vec.length := by rw [hshl_o]; omega
  have hlc : ∀ P Q S : Mem 64 → Prop, (P ⋆ (Q ⋆ S)) = (Q ⋆ (P ⋆ S)) := fun P Q S => by
    rw [← sep_assoc, sep_comm P Q, sep_assoc]
  rw [tryLit_split_row0_eq h vs] at hm
  have hm_r0 : (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        ArrSet h tryLitRow0Rest vs ⋆ R)) m := by
    let p_ew := Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec
    simp only [sep_assoc] at hm ⊢
    rw [hlc (Eq (h.At hp)) (array (t := i8) h.values vs.values),
      ← sep_assoc (Eq (h.At hp)) (array (t := i32) h.watch_vec vs.watch_vec),
      hlc p_ew (array (t := i32) h.arena vs.arena),
      hlc p_ew (array (t := i32) h.watch_stk vs.watch_stk),
      hlc p_ew (array (t := i32) h.scratch_buf vs.scratch_buf)] at hm
    dsimp only [p_ew] at hm
    simpa only [sep_assoc] using hm
  clear hm
  dsimp only [tryLitRow0PhaseExpr, cLet, cLd]
  apply wp_join_state1 (fun x : BitVec 64 => x)
    (fun initLits m'' => initLits.toNat ≤ 2 * h.cur_vars.toNat ∧ m'' = m)
  · rintro Js initLits _ ⟨hinit_le, rfl⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic => exact hfail
      · ftactic =>
          have hr0_props := tryLit_row0Max_props hb (by omega)
          dsimp only at hr0_props
          rcases hr0_props with ⟨hsc_le, hhdr32, _, h4sc_le, _, _, hrm_le⟩
          have hhdr_sc : (sc <<< 2#32).toNat = 4 * sc.toNat := by
            rw [hsc_def, hsc_bv]; exact hhdr32
          have hrm_sc : 4 * sc.toNat + (BitVec.truncate 32
              ((h.scratch_cap - BitVec.zeroExtend 64 (sc <<< 2#32)) / 3#64)).toNat ≤
              h.scratch_cap.toNat := by
            rw [hsc_def]; simpa only [← hsc_bv] using hrm_le
          have hoff_get : vs.watch_vec[2 * f0.toNat]? =
              some (vs.watch_vec[2 * f0.toNat]'(by omega)) := List.getElem?_eq_getElem (by omega)
          have hsz_get : vs.watch_vec[2 * f0.toNat + 1]? =
              some (vs.watch_vec[2 * f0.toNat + 1]'(by omega)) :=
            List.getElem?_eq_getElem (by omega)
          have ⟨hwl_bnd, hws_f0⟩ := tryLit_watch_bounds_of_inv hw.watches hf0 hoff_get hsz_get
          have hr0_bnd : 4 * sc.toNat + (BitVec.setWidth 32
              ((h.scratch_cap - BitVec.setWidth 64 (sc <<< 2#32)) / 3#64), ()).fst.toNat ≤
              vs.scratch_buf.length := by
            dsimp only; simp only [BitVec.truncate, BitVec.zeroExtend] at hrm_sc; omega
          have hwv_bnd :
              (BitVec.setWidth 64 (vs.watch_vec[2 * f0.toNat]'(by omega)), ()).fst.toNat +
              (BitVec.setWidth 64 (vs.watch_vec[2 * f0.toNat + 1]'(by omega)), ()).fst.toNat ≤
              vs.watch_stk.length := by
            dsimp only; simp only [BitVec.toNat_setWidth]; have := hb.wlen_le; omega
          refine tryLitRow0Loop_wp hhdr_sc hr0_bnd hb hlen hw hnod hwv_bnd hws_f0 hm_r0 ?_
          intro wi r0n fticks sb m_r0 hr0n_le hsb_r0_len hinv_r0 hm_r0_out
          let vs_r0 := vs.set .scratch_buf sb
          have hm_r0_tl : (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs_r0 ⋆ R) m_r0 := by
            rw [tryLit_split_row0_eq h vs_r0]
            have hrest_r0 : ArrSet h tryLitRow0Rest vs_r0 = ArrSet h tryLitRow0Rest vs :=
              ArrSet.set_of_not_mem (a := .scratch_buf) (by decide) sb
            rw [hrest_r0]
            dsimp only [vs_r0, ArrVals.set]
            let p_ew := Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec
            simp only [sep_assoc] at hm_r0_out ⊢
            rw [← sep_assoc (Eq (h.At hp)) (array (t := i32) h.watch_vec vs.watch_vec),
              hlc (array (t := i32) h.scratch_buf sb) p_ew,
              hlc (array (t := i32) h.watch_stk vs.watch_stk) p_ew,
              hlc (array (t := i32) h.arena vs.arena) p_ew] at hm_r0_out
            dsimp only [p_ew] at hm_r0_out
            simp only [sep_assoc] at hm_r0_out
            rw [hlc (array (t := i8) h.values vs.values) (Eq (h.At hp))] at hm_r0_out
            exact hm_r0_out
          have hinv_r0' : TryLitRow0Inv F_cur h vs_r0 f0.toNat sc.toNat r0n.toNat := by
            simpa [hsc_def] using hinv_r0
          have hrm_le' : 4 * sc.toNat + r0n.toNat ≤ h.scratch_cap.toNat := by
            have hr0n_le' : r0n.toNat ≤ (BitVec.truncate 32
                ((h.scratch_cap - BitVec.zeroExtend 64 (sc <<< 2#32)) / 3#64)).toNat := by
              simpa [BitVec.truncate, BitVec.zeroExtend] using hr0n_le
            exact Nat.le_trans (Nat.add_le_add_left hr0n_le' _) hrm_sc
          exact tryLitPostRow0_wp hScan hPick hFilter hCommit hb hlen hw hnod hmrk hlm_zero hdm hf0
            hinit_le hsc_def hsc_pos (hsc_def ▸ hsc_le) hhdr_sc (by omega) hrm_le' hsb_r0_len
            hinv_r0' hm_r0_tl hQ
  · intro Js hJs
    dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hle := tryLit_initLits_le init_cv h.cur_vars (by omega)
          simp only [ite_eq_left (show init_cv ≤ h.cur_vars from by assumption)] at hle
          dsimp only [HShiftLeft.hShiftLeft] at hle ⊢
          exact ⟨by simp only [BitVec.toNat_ofNat] at hle ⊢; exact hle, rfl⟩
      · ftactic =>
          have hle := tryLit_initLits_le init_cv h.cur_vars (by omega)
          simp only [ite_eq_right (show ¬init_cv ≤ h.cur_vars from by assumption)] at hle
          dsimp only [HShiftLeft.hShiftLeft] at hle ⊢
          exact ⟨by simp only [BitVec.toNat_ofNat] at hle ⊢; exact hle, rfl⟩

private theorem tryLitCheckVal_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {hp init_cv : BitVec 64} {sc f0 : BitVec 32}
    (hb : FactorHdrBounds h) (hlen : ArrLensOk h factorTryLitArrs vs)
    (hw : FactorWitnessInv F0 F_cur h vs) (hnod : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hmrk : MrkZero h vs) (hlm_zero : LmZero h vs) (hdm : h.dense_mode ≠ 0#64)
    (hf0 : f0.toNat < 2 * h.cur_vars.toNat)
    (hsc_bv : sc = BitVec.ofNat 32 (factorStepsCap h.scratch_cap.toNat))
    (hsc_def : sc.toNat = factorStepsCap h.scratch_cap.toNat) (hsc_pos : 1 ≤ sc.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs ⋆ R) m)
    (hfail : Q (false, ()) m) (hQ : TryLitPostQ F0 h vs R hp Q) :
    wp Γ Q X (tryLitCheckValExpr hp init_cv h.scratch_cap sc f0) m := by
  have hmv_lt := hb.max_vars_lt; have hcv_le := hb.cur_vars_le; unfold dimacsBound at hmv_lt
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have h_val_lt64 : vs.values.length < 2 ^ 64 := by omega
  have hf0_val : f0.toNat < vs.values.length := by omega
  rw [tryLit_split_row0_eq h vs] at hm
  dsimp only [tryLitCheckValExpr, cLet, cLd]
  sym =>
    fsteps_nogrp
    · ftactic => exact hfail
    · ftactic =>
        rw [← tryLit_split_row0_eq h vs] at hm
        exact tryLitRow0Phase_wp hScan hPick hFilter hCommit hb hlen hw hnod hmrk
          hlm_zero hdm hf0 hsc_bv hsc_def hsc_pos hm hfail hQ

private theorem tryLitSkel_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec)
    (hp init_cv : BitVec 64) (f0 : BitVec 32) (m : Mem 64)
    (hspec : factorTryLiteralSpec (hp, f0, init_cv, ()) m Q X) :
    wp Γ Q X (tryLitBodySkel (hp, f0, init_cv, ())) m := by
  rcases hspec with ⟨F0, F_cur, h, vs, R, hb, hlen, hw, hnod, hmrk, hlm_zero, hdm, hf0, hm, hQ⟩
  have hfail : Q (false, ()) m := by
    have h_as := tryLit_hdr_after_ant h h.ant_sz
    exact hQ false h.cur_vars h.arena_len h.arena_garbage h.wlen h.wusable h.trail_end h.unassigned
      h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last h.inconsistent h.oom
      h.bva_cnt h.ant_sz h.res_sz vs m (h_as ▸ hb) (h_as ▸ hlen) ⟨F_cur, h_as ▸ hw⟩ (h_as ▸ hnod)
      (h_as ▸ hmrk) (h_as ▸ hlm_zero) (by rw [← h_as]; exact hdm) (Nat.le_refl _) (Nat.le_refl _)
      (fun _ hr => by rw [← h_as]; exact hr) (Nat.le_refl _) rfl
      (fun hb_f => Bool.noConfusion hb_f) (h_as ▸ hm)
  dsimp only [tryLitBodySkel, cLet, cLd]
  sym =>
    fsteps_nogrp
    · tactic =>
        apply wp_call_of_spec
        refine hCap (h.scratch_cap, ()) m _ X ?_
        unfold factorStepsCapSpec; dsimp only
        generalize hsc_bv : BitVec.ofNat 32 (factorStepsCap h.scratch_cap.toNat) = sc
        sym =>
          fsteps_nogrp
          · ftactic => exact hfail
          · ftactic => exact hfail
          · ftactic =>
              have hsc_lt32 : factorStepsCap h.scratch_cap.toNat < 2 ^ 32 :=
                Nat.lt_of_le_of_lt (factorStepsCap_le_4096 _) (by decide : 4096 < 2 ^ 32)
              have hsc_def : sc.toNat = factorStepsCap h.scratch_cap.toNat := by
                rw [← hsc_bv]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsc_lt32]
              have hsc_pos : 1 ≤ sc.toNat := by
                rcases Nat.eq_zero_or_pos sc.toNat with hz | hp_sc
                · exact absurd (BitVec.eq_of_toNat_eq (by simpa using hz)) hc
                · exact hp_sc
              exact tryLitCheckVal_wp hScan hPick hFilter hCommit hb hlen hw hnod hmrk
                hlm_zero hdm hf0 hsc_bv.symm hsc_def hsc_pos hm hfail hQ

public theorem kissat_factor_try_literal_wp (Γ : Env)
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec) :
    ∀ a m Q X, factorTryLiteralSpec a m Q X →
      Func.wp Γ kissat_factor_try_literal_body a m Q X := by
  intro a m Q X hspec
  rcases a with ⟨hp, f0, init_cv, ⟨⟩⟩
  change wp Γ Q X (kissat_factor_try_literal_body Val Cont (hp, f0, init_cv, ())) m
  rw [← tryLit_body_eq (hp, f0, init_cv, ())]
  exact tryLitSkel_wp hCap hScan hPick hFilter hCommit hp init_cv f0 m hspec

end LeanQbe.T.Examples.Kissat.Proofs.Factor
