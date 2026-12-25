/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase1
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers
import LeanQbe.T.Logic.FrameCalc.HeadRules

/-!
# Phase 3 AST and WP Helper for `kissat_congruence_extract_ites`
(`Proofs.Congruence.ItePhase3`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase3

open Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers2
open LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase1

/-! ## 1. Public Phase-3 C0 AST Abbreviations -/

public noncomputable abbrev phase3PairPreAst (Jstep3 : Cont [i64, i32])
    (hp wsortPtr wk1Ptr wk2Ptr mv : BitVec 64)
    (lit0 lit1 sz0 sz1 : BitVec 32) (tk3 : BitVec 64) (gl3 : BitVec 32)
    (p_l0 : Tup Val [i32])
    (contMerge : Tup Cont [[i32]] → Tup Val [i32, i32, i64, i64, .bool] →
      Tup Val [i64] → Tup Val [i64] → Tup Val [i32] → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i32]])
    (fun _Js_2 => Blocks.cons (fun p => Expr.jump Jstep3 (.var p.1, .var p.2.1, ())) Blocks.nil)
    fun Js_sz =>
    Expr.group (sig := [[]])
      (fun _Js_2 =>
        Blocks.cons
          (fun _ =>
            qBin64 (.add i64) (.var tk3) (.imm 1) fun tk1 =>
            Expr.jump Js_sz.1 (tk1, .var gl3, ()))
          Blocks.nil)
      fun Js_tk1 =>
      qC32 .ule (.var sz0) (.imm 1) fun c_s0 =>
      Expr.jnz c_s0 (Expr.jump Js_tk1.1 ())
        (qC32 .ule (.var sz1) (.imm 1) fun c_s1 =>
         Expr.jnz c_s1 (Expr.jump Js_tk1.1 ())
           (qBin64 (.add i64) (.var tk3) (.imm 1) fun tk_a =>
            qZ32 (.var sz0) fun sz0_64 =>
            qBin64 (.add i64) tk_a sz0_64 fun tk_b =>
            qZ32 (.var sz1) fun sz1_64 =>
            qBin64 (.add i64) tk_b sz1_64 fun tk_c =>
            Expr.group (sig := [[i32, i32, i64, i64, .bool]])
              (fun _Js_2 =>
                Blocks.cons
                  (fun p_3 =>
                    @Expr.call Val Cont [i32] "kissat_congruence_copy_condbin"
                      [i64, i32, i64, i64] [i64]
                      (.var hp, .var p_3.1, .var wsortPtr, .var mv, ()) (fun p_4 =>
                    Expr.group (sig := [[i32]])
                      (fun _Js_3 =>
                        Blocks.cons (fun p_5 => Expr.jump Js_sz.1 (tk_c, .var p_5.1, ()))
                          Blocks.nil)
                      fun Js_g =>
                        qC64 .ugt (.var p_4.1) (.imm 1) fun c_m0 =>
                        Expr.jnz c_m0
                          (@Expr.call Val Cont [i32] "kissat_congruence_extract_condeq"
                            [i64, i64, i64, i64] [i64]
                            (.var wsortPtr, .var p_4.1, .var p_3.2.2.1, .var mv, ()) (fun p_n0 =>
                           Expr.group (sig := [[i32]])
                             (fun _Js_3 =>
                               Blocks.cons (fun p_5 => Expr.jump Js_g.1 (.var p_5.1, ()))
                                 Blocks.nil)
                             fun Js_g1 =>
                             qC64 .ugt (.var p_n0.1) (.imm 0) fun c_n0 =>
                             Expr.jnz c_n0
                               (@Expr.call Val Cont [i32] "kissat_congruence_copy_condbin"
                                 [i64, i32, i64, i64] [i64]
                                 (.var hp, .var p_3.2.1, .var wsortPtr, .var mv, ()) (fun p_6 =>
                                Expr.group (sig := [[i32]])
                                  (fun _Js_3 =>
                                    Blocks.cons (fun p_5 => Expr.jump Js_g1.1 (.var p_5.1, ()))
                                      Blocks.nil)
                                  fun Js_g2 =>
                                  qC64 .ugt (.var p_6.1) (.imm 1) fun c_m1 =>
                                  Expr.jnz c_m1
                                    (@Expr.call Val Cont [i32] "kissat_congruence_extract_condeq"
                                      [i64, i64, i64, i64] [i64]
                                      (.var wsortPtr, .var p_6.1, .var p_3.2.2.2.1, .var mv, ())
                                      (fun p_8 =>
                                     Expr.group (sig := [[i32]])
                                       (fun _Js_3 =>
                                         Blocks.cons
                                           (fun p_5 => Expr.jump Js_g2.1 (.var p_5.1, ()))
                                           Blocks.nil)
                                       fun Js_g3 => contMerge Js_g3 p_3 p_n0 p_8 p_l0) .auto)
                                    (Expr.jump Js_g2.1 (.var gl3, ()))) .auto)
                               (Expr.jump Js_g1.1 (.var gl3, ()))) .auto)
                          (Expr.jump Js_g.1 (.var gl3, ()))) .auto)
                      Blocks.nil)
                  fun Js_p =>
                  qC32 .ult (.var sz1) (.var sz0) fun c_flp =>
                  Expr.jnz c_flp
                    (Expr.jump Js_p.1
                      (.var lit1, .var lit0, .var wk1Ptr, .var wk2Ptr, .imm true, ()))
                    (Expr.jump Js_p.1
                      (.var lit0, .var lit1, .var wk2Ptr, .var wk1Ptr, .imm false, ()))))

public noncomputable abbrev phase3StepAst (Jstep3 : Cont [i64, i32])
    (trPtr wvPtr : BitVec 64) (lit0 lit1 : BitVec 32) (tk3 : BitVec 64) (gl3 : BitVec 32)
    (contPair : Cont [i64, i32] → Cont [] → BitVec 32 → BitVec 32 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i32]])
    (fun _Js => Blocks.cons (fun p => Expr.jump Jstep3 (.var p.1, .var p.2.1, ())) Blocks.nil)
    fun Js =>
    Expr.group (sig := [[]])
      (fun _Js_1 =>
        Blocks.cons
          (fun _ =>
            qBin64 (.add i64) (.var tk3) (.imm 1) fun tk1 =>
            Expr.jump Js.1 (tk1, .var gl3, ()))
          Blocks.nil)
      fun Js_1 =>
      qZ32 (.var lit0) fun l0_64 => qBin64 (.mul i64) l0_64 (.imm 4) fun off0 =>
      qBin64 (.add i64) (.var trPtr) off0 fun p_tr0 =>
      qLd32 p_tr0 fun cnt0 =>
      qC32 .ult cnt0 (.imm 2) fun c0 =>
      Expr.jnz c0 (Expr.jump Js_1.1 ())
        (qZ32 (.var lit1) fun l1_64 => qBin64 (.mul i64) l1_64 (.imm 4) fun off1 =>
         qBin64 (.add i64) (.var trPtr) off1 fun p_tr1 =>
         qLd32 p_tr1 fun cnt1 =>
         qC32 .ult cnt1 (.imm 2) fun c1 =>
         Expr.jnz c1 (Expr.jump Js_1.1 ())
           (qZ32 (.var lit0) fun p0a => qBin64 (.shl i64) p0a (.imm 1) fun p0b =>
            qBin64 (.add i64) p0b (.imm 1) fun p0c =>
            qBin64 (.mul i64) p0c (.imm 4) fun p0d =>
            qBin64 (.add i64) (.var wvPtr) p0d fun p0e =>
            Expr.load i32 p0e fun sz0 =>
            qZ32 (.var lit1) fun p1a => qBin64 (.shl i64) p1a (.imm 1) fun p1b =>
            qBin64 (.add i64) p1b (.imm 1) fun p1c =>
            qBin64 (.mul i64) p1c (.imm 4) fun p1d =>
            qBin64 (.add i64) (.var wvPtr) p1d fun p1e =>
            Expr.load i32 p1e fun sz1 => contPair Js.1 Js_1.1 sz0 sz1))

public noncomputable abbrev phase3MergeAst (hp : BitVec 64) (g_cap gl3 : BitVec 32)
    (Js_g3 : Tup Cont [[i32]]) (p_3 : Tup Val [i32, i32, i64, i64, .bool])
    (p_n0 p_8 : Tup Val [i64]) (p_l0 : Tup Val [i32]) : Expr Val Cont [i32] :=
  qC64 .ugt (.var p_8.1) (.imm 0) fun c_n1 =>
  Expr.jnz c_n1
    (Expr.group (sig := [[i32]])
      (fun _Js_5 => Blocks.cons (fun p => Expr.jump Js_g3.1 (.var p.1, ())) Blocks.nil)
      fun Js_g5 =>
      Expr.jnz (.var p_3.2.2.2.2.1)
        (@Expr.call Val Cont [i32] "kissat_congruence_merge_condeq"
          [i64, i32, i64, i64, i32, i32] [i32]
          (.var hp, .var p_l0.1, .var p_n0.1, .var p_8.1, .var gl3, .var g_cap, ())
          (fun p => Expr.jump Js_g5.1 (.var p.1, ())) .auto)
        (@Expr.call Val Cont [i32] "kissat_congruence_merge_condeq"
          [i64, i32, i64, i64, i32, i32] [i32]
          (.var hp, .var p_l0.1, .var p_8.1, .var p_n0.1, .var gl3, .var g_cap, ())
          (fun p => Expr.jump Js_g5.1 (.var p.1, ())) .auto))
    (Expr.jump Js_g3.1 (.var gl3, ()))

@[expose] public noncomputable def phase3PairAst (Jstep3 : Cont [i64, i32])
    (hp wsortPtr wk1Ptr wk2Ptr mv : BitVec 64) (g_cap : BitVec 32)
    (lit0 lit1 sz0 sz1 : BitVec 32) (tk3 : BitVec 64) (gl3 : BitVec 32)
    (p_l0 : Tup Val [i32]) : Expr Val Cont [i32] :=
  phase3PairPreAst Jstep3 hp wsortPtr wk1Ptr wk2Ptr mv lit0 lit1 sz0 sz1 tk3 gl3 p_l0
    (phase3MergeAst hp g_cap gl3)

public noncomputable abbrev phase3Ast (afterCont : Tup Val [i64, i64, i32] → Expr Val Cont [i32])
    (flPtr valPtr trPtr wvPtr tick_lim cv : BitVec 64) (g_cap : BitVec 32)
    (tk : BitVec 64) (g_len : BitVec 32)
    (contPair : Cont [i64, i32] → Cont [] → Tup Val [i64, i64, i32] →
      Tup Val [i32] → Tup Val [i32] → BitVec 32 → BitVec 32 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i64, i32]])
    (fun Js =>
      Blocks.cons
        (fun p =>
          Expr.group (sig := [[]])
            (fun _Js_1 => Blocks.cons (fun _ => afterCont p) Blocks.nil)
            fun Js_exit =>
            qC64 .ult (.var p.2.1) (.var cv) fun c_v =>
            Expr.jnz c_v
              (qC64 .ult (.var p.1) (.var tick_lim) fun c_tk =>
               Expr.jnz c_tk
                 (qZ32 (.var p.2.2.1) fun gl64 =>
                  qBin64 (.add i64) gl64 (.imm 5) fun gl5 =>
                  qZ32 (.var g_cap) fun gc64 =>
                  qC64 .ule gl5 gc64 fun c_gl =>
                  Expr.jnz c_gl
                    (Expr.group (sig := [[i64, i32]])
                      (fun _Js_2 =>
                        Blocks.cons
                          (fun p_7 =>
                            qBin64 (.add i64) (.var p.2.1) (.imm 1) fun v1 =>
                            Expr.jump Js.1 (.var p_7.1, v1, .var p_7.2.1, ()))
                          Blocks.nil)
                      fun Jstep3 =>
                      qBin64 (.mul i64) (.var p.2.1) (.imm 4) fun off_f =>
                      qBin64 (.add i64) (.var flPtr) off_f fun ptr_f =>
                      qLd32 ptr_f fun flv =>
                      qBin32 (.and i32) flv (.imm 1) fun fl_act =>
                      qC32 .ne fl_act (.imm 0) fun c_act =>
                      Expr.jnz c_act
                        (qBin64 (.shl i64) (.var p.2.1) (.imm 1) fun off_v =>
                         qBin64 (.add i64) (.var valPtr) off_v fun ptr_v =>
                         qLd8 ptr_v fun lv =>
                         qTr8 (.imm 0) fun z8 =>
                         qSext8 lv fun s1 => qSext8 z8 fun s2 =>
                         qC32 .eq s1 s2 fun c_un =>
                         Expr.jnz c_un
                           (qBin64 (.shl i64) (.var p.2.1) (.imm 1) fun v2 =>
                            Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (v2, ()) }
                              fun p_l0 =>
                            Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                                        args := (.var p_l0.1, .imm 1, ()) }
                              fun p_l1 =>
                            phase3StepAst Jstep3.1 trPtr wvPtr p_l0.1 p_l1.1 p.1 p.2.2.1
                              (fun Js_step Js_tk1 sz0 sz1 =>
                                contPair Js_step Js_tk1 p p_l0 p_l1 sz0 sz1))
                           (Expr.jump Jstep3.1 (.var p.1, .var p.2.2.1, ())))
                        (Expr.jump Jstep3.1 (.var p.1, .var p.2.2.1, ())))
                    (Expr.jump Js_exit.1 ()))
                 (Expr.jump Js_exit.1 ()))
              (Expr.jump Js_exit.1 ()))
        Blocks.nil)
    fun Js => Expr.jump Js.1 (.var tk, .imm 0, .var g_len, ())

/-! ## 2. Compact Heap Predicate, Separation, Arithmetic & `FC.Head` Micro-Kit -/

private theorem ite_arrLensOk_set4 {h : FullHdr} {vs : ArrVals} {sc wr wk1 wk2 : List (BitVec 32)}
    (hl : ArrLensOk h congExtractItesArrs vs) (hsc : sc.length = h.scratch_cap.toNat)
    (hwr : wr.length = 2 * h.max_vars.toNat) (hk1 : wk1.length = 2 * h.max_vars.toNat)
    (hk2 : wk2.length = 2 * h.max_vars.toNat) :
    ArrLensOk h congExtractItesArrs
      { vs with scratch_buf := sc, wsort := wr, work_stk1 := wk1, work_stk2 := wk2 } := by
  intro a ha
  cases a with
  | scratch_buf => exact hsc
  | wsort => exact hwr
  | work_stk1 => exact hk1
  | work_stk2 => exact hk2
  | _ => exact hl _ ha

private theorem p3_zext32 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat :=
  BitVec.toNat_setWidth_of_le (by decide)
private theorem p3_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem p3_addr4 (b idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]
private theorem p3_addr8 (b idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    b + idx = b + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul, hn,
      Nat.mod_eq_of_lt (hn ▸ idx.isLt)]
private theorem p3_wv_idx {l : BitVec 32} {cv mv len : Nat} (hl : l.toNat < 2 * cv) (hcv : cv ≤ mv)
    (h4mv : 4 * mv < 2 ^ 31) (hlen : len = 4 * mv) :
    2 * l.toNat + 1 < len ∧ ((l.setWidth 64) <<< (1 : Nat) + 1#64).toNat = 2 * l.toNat + 1 := by
  have h1 : 2 * l.toNat + 1 < 4 * mv := by
    have hle : 2 * (l.toNat + 1) ≤ 4 * mv := by
      have h2 := Nat.mul_le_mul_left 2 hl
      rw [← Nat.mul_assoc] at h2; exact Nat.le_trans h2 (Nat.mul_le_mul_left 4 hcv)
    rw [Nat.mul_succ] at hle; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle
  have h64 : 2 * l.toNat + 1 < 2 ^ 64 := Nat.lt_trans (Nat.lt_trans h1 h4mv) (by decide)
  have hsh : ((l.setWidth 64) <<< (1 : Nat)).toNat = 2 * l.toNat := by
    rw [BitVec.toNat_shiftLeft, p3_zext32, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_succ_self _) h64)]
  refine ⟨hlen.symm ▸ h1, ?_⟩; rw [p3_add64 (b := 1#64) (hsh.symm ▸ h64), hsh]; rfl
private theorem p3_shl1_val {v : BitVec 64} {cv mv len : Nat} (hv : v.toNat < cv) (hcv : cv ≤ mv)
    (h2mv : 2 * mv < 2 ^ 30) (hlen : len = 2 * mv) :
    2 * v.toNat < len ∧ (v <<< (1 : Nat)).toNat = 2 * v.toNat := by
  have h2v : 2 * v.toNat < 2 * mv :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hv (by decide)) (Nat.mul_le_mul_left 2 hcv)
  refine ⟨hlen.symm ▸ h2v, ?_⟩
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans h2v h2mv) (by decide))]

private def P3Mem (hp : BitVec 64) (h h1 : FullHdr) (vs : ArrVals) (scr : List (BitVec 32))
    (ws : List (BitVec 64)) (da : BitVec 64) (ka : List (BitVec 64))
    (db : BitVec 64) (kb : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h1.At hp) ⋆ ArrSet h1 congCopyCondbinArrs vs ⋆
    array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
    array (t := i32) h.scratch_buf scr ⋆
    array64 h.wsort ws ⋆ array64 da ka ⋆ array64 db kb ⋆ R

private def P3Post (maxA : Nat) (F_cur : List (List Nat)) (hp : BitVec 64) (h h1 : FullHdr)
    (vs : ArrVals) (scr0 : List (BitVec 32)) (g_len g_cap gl3 : BitVec 32)
    (da db : BitVec 64) (R : Mem 64 → Prop) (gl4 : BitVec 32) (scr4 : List (BitVec 32))
    (ws4 ka4 kb4 : List (BitVec 64)) (m : Mem 64) : Prop :=
  gl3.toNat ≤ gl4.toNat ∧ gl4.toNat ≤ g_cap.toNat ∧ scr4.length = h.scratch_cap.toNat ∧
  (∀ idx < g_len.toNat, scr4[idx]? = scr0[idx]?) ∧
  CongGateSeqOk maxA F_cur h.cur_vars.toNat scr4 gl4.toNat 0 ∧
  ws4.length = h.max_vars.toNat ∧ ka4.length = h.max_vars.toNat ∧ kb4.length = h.max_vars.toNat ∧
  P3Mem hp h h1 vs scr4 ws4 da ka4 db kb4 R m

private theorem p3_rot3 {A B C X : Mem 64 → Prop} {m : Mem 64} (hm : (A ⋆ (B ⋆ (C ⋆ X))) m) :
    (B ⋆ (C ⋆ (A ⋆ X))) m := by sep_perm
private theorem p3_ac_swap {H C F T S W A B R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ C ⋆ F ⋆ T ⋆ S ⋆ W ⋆ A ⋆ B ⋆ R) m) : (H ⋆ C ⋆ F ⋆ T ⋆ S ⋆ W ⋆ B ⋆ A ⋆ R) m := by
  sep_perm
private theorem p3_ac_copy {H C F T S W A B R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ C ⋆ F ⋆ T ⋆ S ⋆ W ⋆ A ⋆ B ⋆ R) m ↔ (H ⋆ C ⋆ W ⋆ (F ⋆ T ⋆ S ⋆ A ⋆ B ⋆ R)) m :=
  ⟨fun q => by sep_perm, fun q => by sep_perm⟩
private theorem p3_ac_ex {H C F T S W A B R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ C ⋆ F ⋆ T ⋆ S ⋆ W ⋆ A ⋆ B ⋆ R) m ↔ (W ⋆ A ⋆ (H ⋆ C ⋆ F ⋆ T ⋆ S ⋆ B ⋆ R)) m :=
  ⟨fun q => by sep_perm, fun q => by sep_perm⟩
private theorem p3_ac_merge {H C F T S W A B R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ C ⋆ F ⋆ T ⋆ S ⋆ W ⋆ A ⋆ B ⋆ R) m ↔ (H ⋆ S ⋆ A ⋆ B ⋆ (C ⋆ F ⋆ T ⋆ W ⋆ R)) m :=
  ⟨fun q => by sep_perm, fun q => by sep_perm⟩
private theorem p3_ac_f {H C F T S W A B R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ C ⋆ F ⋆ T ⋆ S ⋆ W ⋆ A ⋆ B ⋆ R) m) : (F ⋆ (H ⋆ C ⋆ T ⋆ S ⋆ W ⋆ A ⋆ B ⋆ R)) m := by
  sep_perm
private theorem p3_ac_t {H C F T S W A B R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ C ⋆ F ⋆ T ⋆ S ⋆ W ⋆ A ⋆ B ⋆ R) m) : (T ⋆ (H ⋆ C ⋆ F ⋆ S ⋆ W ⋆ A ⋆ B ⋆ R)) m := by
  sep_perm
private theorem p3_ac_c {H C F T S W A B R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ C ⋆ F ⋆ T ⋆ S ⋆ W ⋆ A ⋆ B ⋆ R) m) : (C ⋆ (H ⋆ F ⋆ T ⋆ S ⋆ W ⋆ A ⋆ B ⋆ R)) m := by
  sep_perm
private theorem p3_ac_enter {H F V Ar S T Wv Ws W K1 K2 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (F ⋆ V ⋆ Ar ⋆ S ⋆ T ⋆ Wv ⋆ Ws ⋆ W ⋆ K1 ⋆ K2) ⋆ R) m) :
    (W ⋆ (K1 ⋆ (K2 ⋆ (H ⋆ (Wv ⋆ Ws ⋆ Ar ⋆ V) ⋆ F ⋆ T ⋆ S ⋆ R)))) m := by sep_perm
private theorem p3_ac_pack {H C F T S W K1 K2 R : Mem 64 → Prop} {m : Mem 64} :
    (W ⋆ (K1 ⋆ (K2 ⋆ (H ⋆ C ⋆ F ⋆ T ⋆ S ⋆ R)))) m ↔ (H ⋆ C ⋆ F ⋆ T ⋆ S ⋆ W ⋆ K1 ⋆ K2 ⋆ R) m :=
  ⟨fun q => by sep_perm, fun q => by sep_perm⟩
private theorem p3_ac_exit {H F V Ar S T Wv Ws W K1 K2 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (W ⋆ (K1 ⋆ (K2 ⋆ (H ⋆ (Wv ⋆ Ws ⋆ Ar ⋆ V) ⋆ F ⋆ T ⋆ S ⋆ R)))) m) :
    (H ⋆ (F ⋆ V ⋆ Ar ⋆ S ⋆ T ⋆ Wv ⋆ Ws ⋆ W ⋆ K1 ⋆ K2) ⋆ R) m := by sep_perm
private theorem p3_ac_v4 {Wv Ws Ar V : Mem 64 → Prop} {m : Mem 64}
    (hm : (Wv ⋆ Ws ⋆ Ar ⋆ V) m) : (V ⋆ (Wv ⋆ Ws ⋆ Ar)) m := by sep_perm
private theorem p3_ac_w4 {Wv Ws Ar V : Mem 64 → Prop} {m : Mem 64}
    (hm : (Wv ⋆ Ws ⋆ Ar ⋆ V) m) : (Wv ⋆ (Ws ⋆ Ar ⋆ V)) m := by sep_perm

private theorem p3_swap {hp : BitVec 64} {h h1 : FullHdr} {vs : ArrVals} {scr : List (BitVec 32)}
    {ws ka kb : List (BitVec 64)} {da db : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : P3Mem hp h h1 vs scr ws da ka db kb R m) :
    P3Mem hp h h1 vs scr ws db kb da ka R m := p3_ac_swap hm
private theorem p3_carve_copy {hp : BitVec 64} {h h1 : FullHdr} {vs : ArrVals}
    {scr : List (BitVec 32)} {ws ka kb : List (BitVec 64)} {da db : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} :
    P3Mem hp h h1 vs scr ws da ka db kb R m ↔
      (Eq (h1.At hp) ⋆ ArrSet h1 congCopyCondbinArrs vs ⋆ array64 h.wsort ws ⋆
        (array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
         array (t := i32) h.scratch_buf scr ⋆ array64 da ka ⋆ array64 db kb ⋆ R)) m := p3_ac_copy
private theorem p3_carve_ex_a {hp : BitVec 64} {h h1 : FullHdr} {vs : ArrVals}
    {scr : List (BitVec 32)} {ws ka kb : List (BitVec 64)} {da db : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} :
    P3Mem hp h h1 vs scr ws da ka db kb R m ↔
      (array64 h.wsort ws ⋆ array64 da ka ⋆
        (Eq (h1.At hp) ⋆ ArrSet h1 congCopyCondbinArrs vs ⋆
         array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
         array (t := i32) h.scratch_buf scr ⋆ array64 db kb ⋆ R)) m := p3_ac_ex
private theorem p3_carve_merge {hp : BitVec 64} {h h1 : FullHdr} {vs : ArrVals}
    {scr : List (BitVec 32)} {ws ka kb : List (BitVec 64)} {da db : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} :
    P3Mem hp h h1 vs scr ws da ka db kb R m ↔
      (Eq (h1.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ array64 da ka ⋆ array64 db kb ⋆
        (ArrSet h1 congCopyCondbinArrs vs ⋆ array (t := i32) h.flags vs.flags ⋆
         array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ array64 h.wsort ws ⋆ R)) m :=
  p3_ac_merge
private theorem p3_copy_arrSet_unfold (h1 : FullHdr) (vs : ArrVals) :
    ArrSet h1 congCopyCondbinArrs vs =
      (array (t := i32) h1.watch_vec vs.watch_vec ⋆ array (t := i32) h1.watch_stk vs.watch_stk ⋆
       array (t := i32) h1.arena vs.arena ⋆ array (t := i8) h1.values vs.values) := by
  simp only [congCopyCondbinArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp, sep_assoc]
private theorem p3_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem p3_ld_flags {hp : BitVec 64} {h h1 : FullHdr} {vs : ArrVals}
    {scr : List (BitVec 32)} {ws ka kb : List (BitVec 64)} {da db : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {i : Nat}
    (hm : P3Mem hp h h1 vs scr ws da ka db kb R m) (hi : i < vs.flags.length) :
    loadVal m i32 (h.flags + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.flags[i]'hi) :=
  loadVal_array (by decide) hi (p3_ac_f hm)
private theorem p3_ld_tr {hp : BitVec 64} {h h1 : FullHdr} {vs : ArrVals}
    {scr : List (BitVec 32)} {ws ka kb : List (BitVec 64)} {da db : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {i : Nat}
    (hm : P3Mem hp h h1 vs scr ws da ka db kb R m) (hi : i < vs.tarjan_reach.length) :
    loadVal m i32 (h.tarjan_reach + BitVec.ofNat 64 (i32.bytes * i)) =
      some (vs.tarjan_reach[i]'hi) := loadVal_array (by decide) hi (p3_ac_t hm)
private theorem p3_ld_values {hp : BitVec 64} {h h1 : FullHdr} {vs : ArrVals}
    {scr : List (BitVec 32)} {ws ka kb : List (BitVec 64)} {da db : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hcfg : h.CfgEq h1)
    (hm : P3Mem hp h h1 vs scr ws da ka db kb R m) (hi : i < vs.values.length) :
    loadVal m i8 (h.values + BitVec.ofNat 64 (i8.bytes * i)) = some (vs.values[i]'hi) :=
  have hv : h.values = h1.values := (congrArg FullHdrCfg.values hcfg).symm
  hv ▸ p3_ld_l (p3_ac_c hm) fun h0 =>
    loadVal_array (by decide) hi (p3_ac_v4 (p3_copy_arrSet_unfold h1 vs ▸ h0))
private theorem p3_ld_wv {hp : BitVec 64} {h h1 : FullHdr} {vs : ArrVals}
    {scr : List (BitVec 32)} {ws ka kb : List (BitVec 64)} {da db : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hcfg : h.CfgEq h1)
    (hm : P3Mem hp h h1 vs scr ws da ka db kb R m) (hi : i < vs.watch_vec.length) :
    loadVal m i32 (h.watch_vec + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.watch_vec[i]'hi) :=
  have hv : h.watch_vec = h1.watch_vec := (congrArg FullHdrCfg.watch_vec hcfg).symm
  hv ▸ p3_ld_l (p3_ac_c hm) fun h0 =>
    loadVal_array (by decide) hi (p3_ac_w4 (p3_copy_arrSet_unfold h1 vs ▸ h0))

private theorem p3_enter {hp wl' wu' om' : BitVec 64} {h : FullHdr} {vs' : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hmv : h.max_vars.toNat < 2 * dimacsBound)
    (hwr : vs'.wsort.length = 2 * h.max_vars.toNat)
    (hk1 : vs'.work_stk1.length = 2 * h.max_vars.toNat)
    (hk2 : vs'.work_stk2.length = 2 * h.max_vars.toNat)
    (hm : (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
      ArrSet (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs' ⋆ R) m) :
    ∃ ws0 k1_0 k2_0 : List (BitVec 64),
      ws0.length = h.max_vars.toNat ∧ k1_0.length = h.max_vars.toNat ∧
      k2_0.length = h.max_vars.toNat ∧
      P3Mem hp h (((h.set_wlen wl').set_wusable wu').set_oom om') vs' vs'.scratch_buf
        ws0 h.work_stk1 k1_0 h.work_stk2 k2_0 R m := by
  let h1 := ((h.set_wlen wl').set_wusable wu').set_oom om'
  rw [ite_arrSet_unfold] at hm
  obtain ⟨ws0, hws0, h1m⟩ := reg_to_arr64_sep hmv hwr (p3_ac_enter hm)
  obtain ⟨k1_0, hk1_0, h2m⟩ := reg_to_arr64_sep hmv hk1 (p3_rot3 h1m)
  obtain ⟨k2_0, hk2_0, h3m⟩ := reg_to_arr64_sep hmv hk2 (p3_rot3 h2m)
  have h4m := p3_rot3 h3m; rw [← p3_copy_arrSet_unfold h1 vs'] at h4m
  exact ⟨ws0, k1_0, k2_0, hws0, hk1_0, hk2_0, p3_ac_pack.mp h4m⟩

private theorem p3_exit {hp wl' wu' om' : BitVec 64} {h : FullHdr} {vs' : ArrVals}
    {scr3 : List (BitVec 32)} {ws3 k1_3 k2_3 : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hmv : h.max_vars.toNat < 2 * dimacsBound)
    (hlen' : ArrLensOk (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs')
    (hsc3 : scr3.length = h.scratch_cap.toNat) (hws3 : ws3.length = h.max_vars.toNat)
    (hk1_3 : k1_3.length = h.max_vars.toNat) (hk2_3 : k2_3.length = h.max_vars.toNat)
    (hm3 : P3Mem hp h (((h.set_wlen wl').set_wusable wu').set_oom om') vs' scr3
      ws3 h.work_stk1 k1_3 h.work_stk2 k2_3 R m3) :
    ∃ vs3 : ArrVals,
      ArrLensOk (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs3 ∧
      vs3.flags = vs'.flags ∧ vs3.values = vs'.values ∧ vs3.arena = vs'.arena ∧
      vs3.tarjan_reach = vs'.tarjan_reach ∧ vs3.watch_vec = vs'.watch_vec ∧
      vs3.watch_stk = vs'.watch_stk ∧ vs3.scratch_buf = scr3 ∧
      (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
        ArrSet (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs3 ⋆ R) m3 :=
  by
  let h1 := ((h.set_wlen wl').set_wusable wu').set_oom om'
  have h0 := p3_ac_pack.mpr hm3
  obtain ⟨ws32, hws32, h1m⟩ := arr64_to_u32_sep hmv hws3 h0
  obtain ⟨k1_32, hk1_32, h2m⟩ := arr64_to_u32_sep hmv hk1_3 (p3_rot3 h1m)
  obtain ⟨k2_32, hk2_32, h3m⟩ := arr64_to_u32_sep hmv hk2_3 (p3_rot3 h2m)
  have h4m := p3_rot3 h3m; rw [p3_copy_arrSet_unfold h1 vs'] at h4m
  let vs3 : ArrVals :=
    { vs' with scratch_buf := scr3, wsort := ws32, work_stk1 := k1_32, work_stk2 := k2_32 }
  refine ⟨vs3, ite_arrLensOk_set4 hlen' hsc3 hws32 hk1_32 hk2_32,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [ite_arrSet_unfold]; exact p3_ac_exit h4m

section HeadKit
variable {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}
private theorem p3_wp_ld32 {base idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i32]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 => .load i32 (.var p2.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨v, (p3_addr4 base idx hn).symm ▸ hl, hk⟩
private theorem p3_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e1 e2 : Expr Val Cont [i32]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e1 m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem p3_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e1 e2 : Expr Val Cont [i32]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e1 m) (hF : vb.toNat < va.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .ule (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.lt_of_not_le (of_decide_eq_false h)))
private theorem p3_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e1 e2 : Expr Val Cont [i32]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e1 m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem p3_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e1 e2 : Expr Val Cont [i32]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e1 m) (hF : va ≠ vb → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))
private theorem p3_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e1 e2 : Expr Val Cont [i32]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e1 m) (hF : va = vb → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e1 e2) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (bne_eq_false_iff_eq.mp h))
end HeadKit

/-! ## 3. Phase-3 Sub-Step WP Lemmas -/

private theorem phase3Merge_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {Js_g3 : Cont [i32]}
    (hMerge : Γ.Has "kissat_congruence_merge_condeq" congMergeCondeqSpec)
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs' : ArrVals}
    {scr0 scr3 : List (BitVec 32)} {ws5 ka' kb' : List (BitVec 64)}
    {hp wl' wu' om' da db n0 n1 : BitVec 64} {g_len g_cap lit0 lit1 la lb gl3 : BitVec 32}
    {flp : Bool} {R : Mem 64 → Prop} {m8 : Mem 64}
    (hmaxA_lo : 3 ≤ maxA) (hmaxA_hi : maxA ≤ congAndArityMax)
    (hdb' : DenseHdrBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hcb' : CongCapBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hcv3 : 3 ≤ h.cur_vars.toNat) (hl0_lt : lit0.toNat < 2 * h.cur_vars.toNat)
    (hneg_eq : litNeg lit0.toNat = lit1.toNat) (hgcap_le : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hgl_lo : g_len.toNat ≤ gl3.toNat) (hgl_hi : gl3.toNat ≤ g_cap.toNat)
    (hsc3 : scr3.length = h.scratch_cap.toNat)
    (hpf3 : ∀ idx < g_len.toNat, scr3[idx]? = scr0[idx]?)
    (hsq3 : CongGateSeqOk maxA F_cur h.cur_vars.toNat scr3 gl3.toNat 0)
    (hws5 : ws5.length = h.max_vars.toNat)
    (hka'_len : ka'.length = h.max_vars.toNat) (hkb'_len : kb'.length = h.max_vars.toNat)
    (hn0_le : n0.toNat ≤ h.max_vars.toNat) (hn1_le : n1.toNat ≤ h.max_vars.toNat)
    (hna_ok : ∀ k < n0.toNat, CondEqElemOk F_cur h.cur_vars.toNat la.toNat (ka'[k]?.getD 0#64))
    (hnb_ok : ∀ k < n1.toNat, CondEqElemOk F_cur h.cur_vars.toNat lb.toNat (kb'[k]?.getD 0#64))
    (hflp_st : (flp = true ∧ la = lit1 ∧ lb = lit0 ∧ da = h.work_stk1 ∧ db = h.work_stk2) ∨
      (flp = false ∧ la = lit0 ∧ lb = lit1 ∧ da = h.work_stk2 ∧ db = h.work_stk1))
    (hm8 : P3Mem hp h (((h.set_wlen wl').set_wusable wu').set_oom om') vs' scr3 ws5 da ka' db kb'
      R m8)
    (hJs_g3 : ∀ gl4 scr4 m9,
      P3Post maxA F_cur hp h (((h.set_wlen wl').set_wusable wu').set_oom om') vs' scr0 g_len g_cap
        gl3 da db R gl4 scr4 ws5 ka' kb' m9 → Js_g3 (gl4, ()) m9) :
    wp Γ Q X (phase3MergeAst hp g_cap gl3 (Js_g3, ()) (la, lb, da, db, flp, ())
      (n0, ()) (n1, ()) (lit0, ())) m8 := by
  let h1 := ((h.set_wlen wl').set_wusable wu').set_oom om'
  have hcap61 : h.max_vars.toNat < 2 ^ 61 :=
    Nat.lt_trans (ite_dimacs_bounds hdb' hcb').1 (by decide)
  have hsc_bd : h1.scratch_cap.toNat < Ref.dimacsBound :=
    (ite_dimacs_bounds hdb' hcb').2.2.2.2.2.2.2
  dsimp only [phase3MergeAst]
  refine p3_jnz_ugt rfl rfl (fun _ => ?_)
    (fun _ => head_wp_jump rfl rfl <| hJs_g3 gl3 scr3 m8
      ⟨Nat.le_refl _, hgl_hi, hsc3, hpf3, hsq3, hws5, hka'_len, hkb'_len, hm8⟩)
  refine wp_join_group (ts := [i32])
    (fun p m9 => ∃ scr4, P3Post maxA F_cur hp h h1 vs' scr0 g_len g_cap gl3 da db R p.1 scr4
      ws5 ka' kb' m9)
    (fun _ p m9 ⟨scr4, hp9⟩ => by
      rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs_g3 p.1 scr4 m9 hp9))
    fun Js_g5 hJs_g5 => ?_
  have hCall : ∀ (pn nn : BitVec 64) (wk1 wk2 : List (BitVec 64)),
      pn.toNat ≤ wk1.length → nn.toNat ≤ wk2.length →
      wk1.length < 2 ^ 61 → wk2.length < 2 ^ 61 →
      (∀ k < pn.toNat,
        CondEqElemOk F_cur h1.cur_vars.toNat (litNeg lit0.toNat) (wk1[k]?.getD 0#64)) →
      (∀ k < nn.toNat, CondEqElemOk F_cur h1.cur_vars.toNat lit0.toNat (wk2[k]?.getD 0#64)) →
      P3Mem hp h h1 vs' scr3 ws5 h.work_stk1 wk1 h.work_stk2 wk2 R m8 →
      (∀ scr' m', P3Mem hp h h1 vs' scr' ws5 h.work_stk1 wk1 h.work_stk2 wk2 R m' →
        P3Mem hp h h1 vs' scr' ws5 da ka' db kb' R m') →
      wp Γ Q X (@Expr.call Val Cont [i32] "kissat_congruence_merge_condeq"
        [i64, i32, i64, i64, i32, i32] [i32]
        (.var hp, .var lit0, .var pn, .var nn, .var gl3, .var g_cap, ())
        (fun p => Expr.jump Js_g5 (.var p.1, ())) .auto) m8 := by
    intro pn nn wk1 wk2 hpn hnn hw1 hw2 hpok hnok hm_in h_out
    refine head_wp_call rfl <| hMerge _ _ _ _
      ⟨maxA, F_cur, h1, scr3, wk1, wk2, _, hmaxA_lo, hmaxA_hi, hdb'.max_vars_lt, hdb'.cur_vars_le,
        hsc_bd, hcv3, hl0_lt, hsc3, hgcap_le, hpn, hnn, hw1, hw2, hpok, hnok, hsq3,
        p3_carve_merge.mp hm_in, fun ret scr' m9 hscr' hret_bd hpf_m hsq' hm9 => by
          obtain ⟨hret_lo, hret_hi⟩ := hret_bd hgl_hi
          exact head_wp_jump rfl rfl <| hJs_g5 (ret, ()) m9
            ⟨scr', hret_lo, hret_hi, hscr', ite_scr_prefix_trans hgl_lo hpf3 hpf_m, hsq',
              hws5, hka'_len, hkb'_len, h_out scr' m9 (p3_carve_merge.mpr hm9)⟩⟩
  rcases hflp_st with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact head_wp_jnz rfl (fun _ => hCall n0 n1 ka' kb' (hka'_len ▸ hn0_le) (hkb'_len ▸ hn1_le)
      (hka'_len ▸ hcap61) (hkb'_len ▸ hcap61) (fun k hk => hneg_eq ▸ hna_ok k hk) hnb_ok hm8
      fun _ _ q => q) fun h => absurd h (by decide)
  · exact head_wp_jnz rfl (fun h => absurd h (by decide)) fun _ =>
      hCall n1 n0 kb' ka' (hkb'_len ▸ hn1_le) (hka'_len ▸ hn0_le)
        (hkb'_len ▸ hcap61) (hka'_len ▸ hcap61) (fun k hk => hneg_eq ▸ hnb_ok k hk) hna_ok
        (p3_swap hm8) fun _ _ q => p3_swap q

private noncomputable def phase3Pair2Ast (Js_g1 : Cont [i32])
    (hp wsortPtr mv : BitVec 64) (g_cap gl3 lit0 : BitVec 32)
    (la lb : BitVec 32) (da db : BitVec 64) (flp : Bool) (n0 : BitVec 64) :
    Expr Val Cont [i32] :=
  @Expr.call Val Cont [i32] "kissat_congruence_copy_condbin" [i64, i32, i64, i64] [i64]
    (.var hp, .var lb, .var wsortPtr, .var mv, ()) (fun p_6 =>
    Expr.group (sig := [[i32]])
      (fun _Js_5 => Blocks.cons (fun p => Expr.jump Js_g1 (.var p.1, ())) Blocks.nil)
      fun Js_g2 =>
      qC64 .ugt (.var p_6.1) (.imm 1) fun r_2 =>
      Expr.jnz r_2
        (@Expr.call Val Cont [i32] "kissat_congruence_extract_condeq"
          [i64, i64, i64, i64] [i64]
          (.var wsortPtr, .var p_6.1, .var db, .var mv, ()) (fun p_8 =>
          Expr.group (sig := [[i32]])
            (fun _Js_5 => Blocks.cons (fun p => Expr.jump Js_g2.1 (.var p.1, ())) Blocks.nil)
            fun Js_g3 =>
            phase3MergeAst hp g_cap gl3 Js_g3
              (la, lb, da, db, flp, ()) (n0, ()) p_8 (lit0, ())) .auto)
        (Expr.jump Js_g2.1 (.var gl3, ()))) .auto

private theorem phase3Pair2_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {Js_g1 : Cont [i32]}
    (hCopy : Γ.Has "kissat_congruence_copy_condbin" congCopyCondbinSpec)
    (hEx : Γ.Has "kissat_congruence_extract_condeq" congExtractCondeqSpec)
    (hMerge : Γ.Has "kissat_congruence_merge_condeq" congMergeCondeqSpec)
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs' : ArrVals}
    {scr0 scr3 : List (BitVec 32)} {ws4 ka' kb : List (BitVec 64)}
    {hp wl' wu' om' da db n0 : BitVec 64} {g_len g_cap lit0 lit1 la lb gl3 : BitVec 32}
    {flp : Bool} {R : Mem 64 → Prop} {m6 : Mem 64}
    (hmaxA_lo : 3 ≤ maxA) (hmaxA_hi : maxA ≤ congAndArityMax)
    (hdb' : DenseHdrBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hcb' : CongCapBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hlen' : ArrLensOk (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs')
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena)
    (hdw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk)
    (hvs : CongValsSound F_cur h.cur_vars.toNat vs'.values)
    (hcl0 : h.cur_level = 0#64) (hdm : ¬h.dense_mode = 0#64) (hcv3 : 3 ≤ h.cur_vars.toNat)
    (hl0_lt : lit0.toNat < 2 * h.cur_vars.toNat) (hlb_lt : lb.toNat < 2 * h.cur_vars.toNat)
    (hneg_eq : litNeg lit0.toNat = lit1.toNat) (hgcap_le : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hgl_lo : g_len.toNat ≤ gl3.toNat) (hgl_hi : gl3.toNat ≤ g_cap.toNat)
    (hsc3 : scr3.length = h.scratch_cap.toNat)
    (hpf3 : ∀ idx < g_len.toNat, scr3[idx]? = scr0[idx]?)
    (hsq3 : CongGateSeqOk maxA F_cur h.cur_vars.toNat scr3 gl3.toNat 0)
    (hws4 : ws4.length = h.max_vars.toNat)
    (hka'_len : ka'.length = h.max_vars.toNat) (hkb_len : kb.length = h.max_vars.toNat)
    (hn0_le : n0.toNat ≤ h.max_vars.toNat)
    (hna_ok : ∀ k < n0.toNat, CondEqElemOk F_cur h.cur_vars.toNat la.toNat (ka'[k]?.getD 0#64))
    (hflp_st : (flp = true ∧ la = lit1 ∧ lb = lit0 ∧ da = h.work_stk1 ∧ db = h.work_stk2) ∨
      (flp = false ∧ la = lit0 ∧ lb = lit1 ∧ da = h.work_stk2 ∧ db = h.work_stk1))
    (hm6 : P3Mem hp h (((h.set_wlen wl').set_wusable wu').set_oom om') vs' scr3 ws4 da ka' db kb
      R m6)
    (hJs_g1 : ∀ gl4 scr4 ws4' kb' m7,
      P3Post maxA F_cur hp h (((h.set_wlen wl').set_wusable wu').set_oom om') vs' scr0 g_len g_cap
        gl3 da db R gl4 scr4 ws4' ka' kb' m7 → Js_g1 (gl4, ()) m7) :
    wp Γ Q X (phase3Pair2Ast Js_g1 hp h.wsort h.max_vars g_cap gl3 lit0 la lb da db flp n0)
      m6 := by
  let h1 := ((h.set_wlen wl').set_wusable wu').set_oom om'
  have hcap61 : h1.max_vars.toNat < 2 ^ 61 :=
    Nat.lt_trans (ite_dimacs_bounds hdb' hcb').1 (by decide)
  unfold phase3Pair2Ast
  refine head_wp_call rfl <| hCopy _ _ _ _
    ⟨F_cur, h1, vs', ws4, _, hdb', fun _ ha => hlen' _ (congCopyCondbinArrs_sub_extractItes ha),
      har, ite_denseWatchesInv_to_mode hdm hdw', hvs, hcl0, hdm, hlb_lt, hws4, hcap61,
      p3_carve_copy.mp hm6, fun m1 ws5 m7 hws5 hm1_le hsort1 helms1 hm7 => ?_⟩
  have hm7' := p3_carve_copy.mpr hm7
  refine wp_join_group (ts := [i32])
    (fun p m8 => ∃ scr4 kb', P3Post maxA F_cur hp h h1 vs' scr0 g_len g_cap gl3 da db R p.1 scr4
      ws5 ka' kb' m8)
    (fun _ p m8 ⟨scr4, kb', hp8⟩ => by
      rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs_g1 p.1 scr4 ws5 kb' m8 hp8))
    fun _ hJs_g2 => p3_jnz_ugt rfl rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl <| hJs_g2 (gl3, ()) m7
        ⟨scr3, kb, Nat.le_refl _, hgl_hi, hsc3, hpf3, hsq3, hws5, hka'_len, hkb_len, hm7'⟩)
  refine head_wp_call rfl <| hEx _ _ _ _
    ⟨F_cur, h1.cur_vars.toNat, lb.toNat, ws5, kb, _, hws5.symm ▸ hm1_le, hws5.symm ▸ hcap61,
      hsort1, helms1, hkb_len, hcap61, p3_carve_ex_a.mp (p3_swap hm7'),
      fun n1 kb' m8 hkb'_len hn1_le hnb_ok hm8 => ?_⟩
  refine wp_join_group (ts := [i32])
    (fun p m9 => ∃ scr4, P3Post maxA F_cur hp h h1 vs' scr0 g_len g_cap gl3 da db R p.1 scr4
      ws5 ka' kb' m9)
    (fun _ p m9 ⟨scr4, hp9⟩ => by
      rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs_g2 (p.1, ()) m9 ⟨scr4, kb', hp9⟩))
    fun _ hJs_g3 => phase3Merge_wp hMerge hmaxA_lo hmaxA_hi hdb' hcb' hcv3 hl0_lt hneg_eq hgcap_le
      hgl_lo hgl_hi hsc3 hpf3 hsq3 hws5 hka'_len hkb'_len hn0_le hn1_le hna_ok hnb_ok hflp_st
      (p3_swap (p3_carve_ex_a.mpr hm8)) fun gl4 scr4 m9 hp9 => hJs_g3 (gl4, ()) m9 ⟨scr4, hp9⟩

private theorem phase3Pair_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {Jstep3 : Cont [i64, i32]}
    (hCopy : Γ.Has "kissat_congruence_copy_condbin" congCopyCondbinSpec)
    (hEx : Γ.Has "kissat_congruence_extract_condeq" congExtractCondeqSpec)
    (hMerge : Γ.Has "kissat_congruence_merge_condeq" congMergeCondeqSpec)
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs' : ArrVals}
    {scr0 scr3 : List (BitVec 32)} {ws3 k1_3 k2_3 : List (BitVec 64)}
    {hp wl' wu' om' tk3 : BitVec 64} {g_len g_cap lit0 lit1 sz0 sz1 gl3 : BitVec 32}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hmaxA_lo : 3 ≤ maxA) (hmaxA_hi : maxA ≤ congAndArityMax)
    (hdb' : DenseHdrBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hcb' : CongCapBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hlen' : ArrLensOk (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs')
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena)
    (hdw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk)
    (hvs : CongValsSound F_cur h.cur_vars.toNat vs'.values)
    (hcl0 : h.cur_level = 0#64) (hdm : ¬h.dense_mode = 0#64) (hcv3 : 3 ≤ h.cur_vars.toNat)
    (hl0_lt : lit0.toNat < 2 * h.cur_vars.toNat) (hl1_lt : lit1.toNat < 2 * h.cur_vars.toNat)
    (hneg_eq : litNeg lit0.toNat = lit1.toNat) (hgcap_le : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hgl_lo : g_len.toNat ≤ gl3.toNat) (hgl_hi : gl3.toNat ≤ g_cap.toNat)
    (hsc3 : scr3.length = h.scratch_cap.toNat)
    (hpf3 : ∀ idx < g_len.toNat, scr3[idx]? = scr0[idx]?)
    (hsq3 : CongGateSeqOk maxA F_cur h.cur_vars.toNat scr3 gl3.toNat 0)
    (hws3 : ws3.length = h.max_vars.toNat) (hk1_3 : k1_3.length = h.max_vars.toNat)
    (hk2_3 : k2_3.length = h.max_vars.toNat)
    (hm3 : P3Mem hp h (((h.set_wlen wl').set_wusable wu').set_oom om') vs' scr3 ws3
      h.work_stk1 k1_3 h.work_stk2 k2_3 R m3)
    (hJstep3 : ∀ tk4 gl4 scr4 ws4 k1_4 k2_4 m4,
      P3Post maxA F_cur hp h (((h.set_wlen wl').set_wusable wu').set_oom om') vs' scr0 g_len g_cap
        gl3 h.work_stk1 h.work_stk2 R gl4 scr4 ws4 k1_4 k2_4 m4 → Jstep3 (tk4, gl4, ()) m4) :
    wp Γ Q X (phase3PairAst Jstep3 hp h.wsort h.work_stk1 h.work_stk2 h.max_vars g_cap
      lit0 lit1 sz0 sz1 tk3 gl3 (lit0, ())) m3 := by
  let h1 := ((h.set_wlen wl').set_wusable wu').set_oom om'
  have hcap61 : h1.max_vars.toNat < 2 ^ 61 :=
    Nat.lt_trans (ite_dimacs_bounds hdb' hcb').1 (by decide)
  dsimp only [phase3PairAst, phase3PairPreAst]
  refine wp_join_group (ts := [i64, i32])
    (fun p m4 => ∃ scr4 ws4 k1_4 k2_4, P3Post maxA F_cur hp h h1 vs' scr0 g_len g_cap gl3
      h.work_stk1 h.work_stk2 R p.2.1 scr4 ws4 k1_4 k2_4 m4)
    (fun _ p m4 ⟨scr4, ws4, k1_4, k2_4, hp4⟩ => by
      rw [Blocks.get_here]
      exact head_wp_jump rfl rfl (hJstep3 p.1 p.2.1 scr4 ws4 k1_4 k2_4 m4 hp4))
    fun _ hJs_sz => wp_join_group (ts := []) (fun _ m4 => m4 = m3)
      (fun _ _ m4 hm4 => by
        cases hm4; rw [Blocks.get_here]
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJs_sz (tk3 + 1#64, gl3, ()) m3
          ⟨scr3, ws3, k1_3, k2_3, Nat.le_refl _, hgl_hi, hsc3, hpf3, hsq3, hws3, hk1_3, hk2_3,
            hm3⟩)
      fun _ hJs_tk1 => p3_jnz_ule rfl rfl (fun _ => head_wp_jump rfl rfl (hJs_tk1 () m3 rfl))
        fun _ => p3_jnz_ule rfl rfl (fun _ => head_wp_jump rfl rfl (hJs_tk1 () m3 rfl)) fun _ =>
        head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        wp_join_group (ts := [i32, i32, i64, i64, .bool])
          (fun p m4 => ∃ ka kb, m4 = m3 ∧ ka.length = h.max_vars.toNat ∧
            kb.length = h.max_vars.toNat ∧ p.1.toNat < 2 * h.cur_vars.toNat ∧
            p.2.1.toNat < 2 * h.cur_vars.toNat ∧
            ((p.2.2.2.2.1 = true ∧ p.1 = lit1 ∧ p.2.1 = lit0 ∧
                p.2.2.1 = h.work_stk1 ∧ p.2.2.2.1 = h.work_stk2 ∧ ka = k1_3 ∧ kb = k2_3) ∨
             (p.2.2.2.2.1 = false ∧ p.1 = lit0 ∧ p.2.1 = lit1 ∧
                p.2.2.1 = h.work_stk2 ∧ p.2.2.2.1 = h.work_stk1 ∧ ka = k2_3 ∧ kb = k1_3)))
          ?_ fun _ hJs_p => p3_jnz_ult rfl rfl
            (fun _ => head_wp_jump rfl rfl <| hJs_p (lit1, lit0, h.work_stk1, h.work_stk2, true, ())
              m3 ⟨k1_3, k2_3, rfl, hk1_3, hk2_3, hl1_lt, hl0_lt,
                Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
            (fun _ => head_wp_jump rfl rfl <|
              hJs_p (lit0, lit1, h.work_stk2, h.work_stk1, false, ()) m3
                ⟨k2_3, k1_3, rfl, hk2_3, hk1_3, hl0_lt, hl1_lt,
                  Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
  rintro _ ⟨la, lb, da, db, flp, ⟨⟩⟩ m4 ⟨ka, kb, hm4_eq, hka_len, hkb_len, hla_lt, hlb_lt, hflp⟩
  cases hm4_eq; rw [Blocks.get_here]
  have hm3_ab : P3Mem hp h h1 vs' scr3 ws3 da ka db kb R m3 := by
    rcases hflp with ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩
    · exact hm3
    · exact p3_swap hm3
  have hflp2 : (flp = true ∧ la = lit1 ∧ lb = lit0 ∧ da = h.work_stk1 ∧ db = h.work_stk2) ∨
      (flp = false ∧ la = lit0 ∧ lb = lit1 ∧ da = h.work_stk2 ∧ db = h.work_stk1) :=
    hflp.elim (fun ⟨a, b, c, d, e, _, _⟩ => Or.inl ⟨a, b, c, d, e⟩)
      (fun ⟨a, b, c, d, e, _, _⟩ => Or.inr ⟨a, b, c, d, e⟩)
  refine head_wp_call rfl <| hCopy _ _ _ _
    ⟨F_cur, h1, vs', ws3, _, hdb', fun _ ha => hlen' _ (congCopyCondbinArrs_sub_extractItes ha),
      har, ite_denseWatchesInv_to_mode hdm hdw', hvs, hcl0, hdm, hla_lt, hws3, hcap61,
      p3_carve_copy.mp hm3_ab, fun m0 ws4 m5 hws4 hm0_le hsort0 helms0 hm5 => ?_⟩
  have hm5' := p3_carve_copy.mpr hm5
  refine wp_join_group (ts := [i32])
    (fun p m6 => ∃ scr4 ws4' ka' kb', P3Post maxA F_cur hp h h1 vs' scr0 g_len g_cap gl3
      da db R p.1 scr4 ws4' ka' kb' m6)
    (fun _ p m6 ⟨scr4, ws4', ka', kb', a, b, c, d, e, f, g, hh, hm6⟩ => by
      rw [Blocks.get_here]; refine head_wp_jump rfl rfl <| hJs_sz (_, p.1, ()) m6 ?_
      rcases hflp with ⟨_, _, _, rfl, rfl, _, _⟩ | ⟨_, _, _, rfl, rfl, _, _⟩
      · exact ⟨scr4, ws4', ka', kb', a, b, c, d, e, f, g, hh, hm6⟩
      · exact ⟨scr4, ws4', kb', ka', a, b, c, d, e, f, hh, g, p3_swap hm6⟩)
    fun _ hJs_g => p3_jnz_ugt rfl rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl <| hJs_g (gl3, ()) m5
        ⟨scr3, ws4, ka, kb, Nat.le_refl _, hgl_hi, hsc3, hpf3, hsq3, hws4, hka_len, hkb_len, hm5'⟩)
  refine head_wp_call rfl <| hEx _ _ _ _
    ⟨F_cur, h1.cur_vars.toNat, la.toNat, ws4, ka, _, hws4.symm ▸ hm0_le, hws4.symm ▸ hcap61,
      hsort0, helms0, hka_len, hcap61, p3_carve_ex_a.mp hm5',
      fun n0 ka' m6 hka'_len hn0_le hna_ok hm6 => ?_⟩
  have hm6' := p3_carve_ex_a.mpr hm6
  refine wp_join_group (ts := [i32])
    (fun p m7 => ∃ scr4 ws4' kb', P3Post maxA F_cur hp h h1 vs' scr0 g_len g_cap gl3
      da db R p.1 scr4 ws4' ka' kb' m7)
    (fun _ p m7 ⟨scr4, ws4', kb', hp7⟩ => by
      rw [Blocks.get_here]
      exact head_wp_jump rfl rfl (hJs_g (p.1, ()) m7 ⟨scr4, ws4', ka', kb', hp7⟩))
    fun _ hJs_g1 => p3_jnz_ugt rfl rfl
      (fun _ => phase3Pair2_wp hCopy hEx hMerge hmaxA_lo hmaxA_hi hdb' hcb' hlen' har hdw' hvs
        hcl0 hdm hcv3 hl0_lt hlb_lt hneg_eq hgcap_le hgl_lo hgl_hi hsc3 hpf3 hsq3 hws4 hka'_len
        hkb_len hn0_le hna_ok hflp2 hm6' fun gl4 scr4 ws4' kb' m7 hp7 =>
          hJs_g1 (gl4, ()) m7 ⟨scr4, ws4', kb', hp7⟩)
      (fun _ => head_wp_jump rfl rfl <| hJs_g1 (gl3, ()) m6
        ⟨scr3, ws4, kb, Nat.le_refl _, hgl_hi, hsc3, hpf3, hsq3, hws4, hka'_len, hkb_len, hm6'⟩)

private theorem phase3Step_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {Jstep3 : Cont [i64, i32]}
    (hCopy : Γ.Has "kissat_congruence_copy_condbin" congCopyCondbinSpec)
    (hEx : Γ.Has "kissat_congruence_extract_condeq" congExtractCondeqSpec)
    (hMerge : Γ.Has "kissat_congruence_merge_condeq" congMergeCondeqSpec)
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs' : ArrVals}
    {scr0 scr3 : List (BitVec 32)} {ws3 k1_3 k2_3 : List (BitVec 64)}
    {hp wl' wu' om' v3 tk3 : BitVec 64} {g_len g_cap gl3 : BitVec 32}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hmaxA_lo : 3 ≤ maxA) (hmaxA_hi : maxA ≤ congAndArityMax)
    (hdb' : DenseHdrBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hcb' : CongCapBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hlen' : ArrLensOk (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs')
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena)
    (hdw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk)
    (hvs : CongValsSound F_cur h.cur_vars.toNat vs'.values)
    (hcl0 : h.cur_level = 0#64) (hdm : ¬h.dense_mode = 0#64) (hcv3 : 3 ≤ h.cur_vars.toNat)
    (hv3_lt : v3.toNat < h.cur_vars.toNat) (hgcap_le : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hgl_lo : g_len.toNat ≤ gl3.toNat) (hgl_hi : gl3.toNat ≤ g_cap.toNat)
    (hsc3 : scr3.length = h.scratch_cap.toNat)
    (hpf3 : ∀ idx < g_len.toNat, scr3[idx]? = scr0[idx]?)
    (hsq3 : CongGateSeqOk maxA F_cur h.cur_vars.toNat scr3 gl3.toNat 0)
    (hws3 : ws3.length = h.max_vars.toNat) (hk1_3 : k1_3.length = h.max_vars.toNat)
    (hk2_3 : k2_3.length = h.max_vars.toNat)
    (hm3 : P3Mem hp h (((h.set_wlen wl').set_wusable wu').set_oom om') vs' scr3 ws3
      h.work_stk1 k1_3 h.work_stk2 k2_3 R m3)
    (hJstep3 : ∀ tk4 gl4 scr4 ws4 k1_4 k2_4 m4,
      P3Post maxA F_cur hp h (((h.set_wlen wl').set_wusable wu').set_oom om') vs' scr0 g_len g_cap
        gl3 h.work_stk1 h.work_stk2 R gl4 scr4 ws4 k1_4 k2_4 m4 → Jstep3 (tk4, gl4, ()) m4) :
    wp Γ Q X (phase3StepAst Jstep3 h.tarjan_reach h.watch_vec
      (BitVec.setWidth 32 (v3 <<< 1)) (BitVec.setWidth 32 (v3 <<< 1) ||| 1#32)
      tk3 gl3 fun Js_step _Js_tk1 sz0 sz1 =>
        phase3PairAst Js_step hp h.wsort h.work_stk1 h.work_stk2 h.max_vars g_cap
          (BitVec.setWidth 32 (v3 <<< 1)) (BitVec.setWidth 32 (v3 <<< 1) ||| 1#32)
          sz0 sz1 tk3 gl3 (BitVec.setWidth 32 (v3 <<< 1), ())) m3 := by
  let h1 := ((h.set_wlen wl').set_wusable wu').set_oom om'
  have hbd := ite_dimacs_bounds hdb' hcb'
  have ⟨_, _, _, _, htr_len, hwv_len, _, _, _, _⟩ := ite_arrLensOk_gets hlen'
  have hv3_eq : BitVec.ofNat 64 v3.toNat = v3 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v3.isLt])
  have hev := ite_bv32_even_or1_lt hv3_lt hbd.2.2.1
  rcases hev with ⟨_, _, hl0_lt0, hl1_lt0, hneg0, _⟩
  rw [hv3_eq] at hl0_lt0 hl1_lt0 hneg0
  let l0 := BitVec.setWidth 32 (v3 <<< 1)
  let l1 := l0 ||| 1#32
  have hl0_tr : l0.toNat < vs'.tarjan_reach.length :=
    htr_len.symm ▸ Nat.lt_of_lt_of_le hl0_lt0 (Nat.mul_le_mul_left 2 hdb'.cur_vars_le)
  have hl1_tr : l1.toNat < vs'.tarjan_reach.length :=
    htr_len.symm ▸ Nat.lt_of_lt_of_le hl1_lt0 (Nat.mul_le_mul_left 2 hdb'.cur_vars_le)
  obtain ⟨hw0_lt, hw0_eq⟩ := p3_wv_idx hl0_lt0 hdb'.cur_vars_le hbd.2.2.2.2.1 hwv_len
  obtain ⟨hw1_lt, hw1_eq⟩ := p3_wv_idx hl1_lt0 hdb'.cur_vars_le hbd.2.2.2.2.1 hwv_len
  dsimp only [phase3StepAst]
  refine wp_join_group (ts := [i64, i32])
    (fun p m4 => ∃ scr4 ws4 k1_4 k2_4, P3Post maxA F_cur hp h h1 vs' scr0 g_len g_cap gl3
      h.work_stk1 h.work_stk2 R p.2.1 scr4 ws4 k1_4 k2_4 m4)
    (fun _ p m4 ⟨scr4, ws4, k1_4, k2_4, hp4⟩ => by
      rw [Blocks.get_here]
      exact head_wp_jump rfl rfl (hJstep3 p.1 p.2.1 scr4 ws4 k1_4 k2_4 m4 hp4))
    fun _ hJloc => wp_join_group (ts := []) (fun _ m4 => m4 = m3)
      (fun _ _ m4 hm4 => by
        cases hm4; rw [Blocks.get_here]
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJloc (tk3 + 1#64, gl3, ()) m3
          ⟨scr3, ws3, k1_3, k2_3, Nat.le_refl _, hgl_hi, hsc3, hpf3, hsq3, hws3, hk1_3, hk2_3,
            hm3⟩)
      fun _ hJtk1 => head_wp_zext rfl (by decide) <|
        p3_wp_ld32 (p3_zext32 l0) (p3_ld_tr hm3 hl0_tr) <|
        p3_jnz_ult rfl rfl (fun _ => head_wp_jump rfl rfl (hJtk1 () m3 rfl)) fun _ =>
        head_wp_zext rfl (by decide) <| p3_wp_ld32 (p3_zext32 l1) (p3_ld_tr hm3 hl1_tr) <|
        p3_jnz_ult rfl rfl (fun _ => head_wp_jump rfl rfl (hJtk1 () m3 rfl)) fun _ =>
        head_wp_zext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl rfl <| head_wp_add rfl rfl <|
        p3_wp_ld32 hw0_eq (p3_ld_wv rfl hm3 hw0_lt) <|
        head_wp_zext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl rfl <| head_wp_add rfl rfl <|
        p3_wp_ld32 hw1_eq (p3_ld_wv rfl hm3 hw1_lt) <|
        phase3Pair_wp hCopy hEx hMerge hmaxA_lo hmaxA_hi hdb' hcb' hlen' har hdw' hvs hcl0 hdm
          hcv3 hl0_lt0 hl1_lt0 hneg0 hgcap_le hgl_lo hgl_hi hsc3 hpf3 hsq3 hws3 hk1_3 hk2_3 hm3
          fun tk4 gl4 scr4 ws4 k1_4 k2_4 m4 hp4 =>
            hJloc (tk4, gl4, ()) m4 ⟨scr4, ws4, k1_4, k2_4, hp4⟩

/-! ## 4. Top-Level `phase3_wp` -/

public theorem phase3_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {afterCont : Tup Val [i64, i64, i32] → Expr Val Cont [i32]}
    (hCopy : Γ.Has "kissat_congruence_copy_condbin" congCopyCondbinSpec)
    (hEx : Γ.Has "kissat_congruence_extract_condeq" congExtractCondeqSpec)
    (hMerge : Γ.Has "kissat_congruence_merge_condeq" congMergeCondeqSpec)
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs' : ArrVals}
    {scr0 : List (BitVec 32)}
    {hp wl' wu' om' tick_lim tk' : BitVec 64} {g_len g_cap : BitVec 32}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hmaxA_lo : 3 ≤ maxA) (hmaxA_hi : maxA ≤ congAndArityMax)
    (hdb' : DenseHdrBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hcb' : CongCapBounds (((h.set_wlen wl').set_wusable wu').set_oom om'))
    (hlen' : ArrLensOk (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs')
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena)
    (hdw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk)
    (hvs : CongValsSound F_cur h.cur_vars.toNat vs'.values)
    (hcl0 : h.cur_level = 0#64) (hdm : ¬h.dense_mode = 0#64) (hcv3 : 3 ≤ h.cur_vars.toNat)
    (hglen_le : g_len.toNat ≤ g_cap.toNat) (hgcap_le : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hpref : ∀ idx < g_len.toNat, vs'.scratch_buf[idx]? = scr0[idx]?)
    (hseq : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs'.scratch_buf g_len.toNat 0)
    (hm' : (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
      ArrSet (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs' ⋆ R) m')
    (hafter : ∀ (tk3 v3 : BitVec 64) (gl' : BitVec 32) (vs3 : ArrVals) (m3 : Mem 64),
      ArrLensOk (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs3 →
      vs3.flags = vs'.flags → vs3.values = vs'.values → vs3.arena = vs'.arena →
      vs3.tarjan_reach = vs'.tarjan_reach →
      vs3.watch_vec = vs'.watch_vec → vs3.watch_stk = vs'.watch_stk →
      g_len.toNat ≤ gl'.toNat → gl'.toNat ≤ g_cap.toNat →
      (∀ idx < g_len.toNat, vs3.scratch_buf[idx]? = scr0[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat vs3.scratch_buf gl'.toNat 0 →
      (Eq ((((h.set_wlen wl').set_wusable wu').set_oom om').toBytes.At hp) ⋆
        ArrSet (((h.set_wlen wl').set_wusable wu').set_oom om') congExtractItesArrs vs3 ⋆ R) m3 →
      wp Γ Q X (afterCont (tk3, v3, gl', ())) m3) :
    wp Γ Q X (phase3Ast afterCont h.flags h.values h.tarjan_reach h.watch_vec tick_lim h.cur_vars
      g_cap tk' g_len
      (fun Js_step _Js_tk1 p p_l0 p_l1 sz0 sz1 =>
        phase3PairAst Js_step hp h.wsort h.work_stk1 h.work_stk2 h.max_vars g_cap
          p_l0.1 p_l1.1 sz0 sz1 p.1 p.2.2.1 p_l0)) m' := by
  let h1 := ((h.set_wlen wl').set_wusable wu').set_oom om'
  have hbd := ite_dimacs_bounds hdb' hcb'
  have ⟨hfl'_len, hva'_len, _, hsc'_len, _, _, _, hwr'_len, hk1'_len, hk2'_len⟩ :=
    ite_arrLensOk_gets hlen'
  obtain ⟨wsort0, wk1_0, wk2_0, hwsort0, hwk1, hwk2, hm3_init⟩ :=
    p3_enter hdb'.max_vars_lt hwr'_len hk1'_len hk2'_len hm'
  dsimp only [phase3Ast]
  refine wp_loop_group (ts := [i64, i64, i32])
    (fun n p m3 => n = h.cur_vars.toNat - p.2.1.toNat ∧ p.2.1.toNat ≤ h.cur_vars.toNat ∧
      ∃ scr3 ws3 k1_3 k2_3, P3Post maxA F_cur hp h h1 vs' scr0 g_len g_cap g_len
        h.work_stk1 h.work_stk2 R p.2.2.1 scr3 ws3 k1_3 k2_3 m3)
    ?_ fun _ hJp3 => head_wp_jump rfl rfl <| hJp3 (h.cur_vars.toNat - (0#64 : BitVec 64).toNat)
      (tk', 0#64, g_len, ()) m' ⟨rfl, Nat.zero_le _, vs'.scratch_buf, wsort0, wk1_0, wk2_0,
        Nat.le_refl _, hglen_le, hsc'_len, hpref, hseq, hwsort0, hwk1, hwk2, hm3_init⟩
  rintro _ n ⟨tk3, v3, gl3, ⟨⟩⟩ m3 ihp3
    ⟨hn, _, scr3, ws3, k1_3, k2_3, hgl_lo, hgl_hi, hsc3, hpf3, hsq3, hws3, hk1_3, hk2_3, hm3⟩
  rw [Blocks.get_here]
  refine wp_join_group (ts := []) (fun _ m4 => m4 = m3)
    (fun _ _ m4 hm4 => by
      cases hm4; rw [Blocks.get_here]
      obtain ⟨vs3, hlen3, h1, h2, h3, h4, h5, h6, h7, hm_f⟩ :=
        p3_exit hdb'.max_vars_lt hlen' hsc3 hws3 hk1_3 hk2_3 hm3
      exact hafter tk3 v3 gl3 vs3 m3 hlen3 h1 h2 h3 h4 h5 h6 hgl_lo hgl_hi (h7 ▸ hpf3)
        (h7 ▸ hsq3) hm_f)
    fun _ hJs_exit => p3_jnz_ult (va := v3) (vb := h.cur_vars) rfl rfl (fun hv3_lt => ?_)
      (fun _ => head_wp_jump rfl rfl (hJs_exit () m3 rfl))
  refine p3_jnz_ult rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJs_exit () m3 rfl))
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    p3_jnz_ule rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJs_exit () m3 rfl))
  have hv1 : (v3 + 1#64).toNat = v3.toNat + 1 :=
    p3_add64 (b := 1#64) (Nat.lt_trans (Nat.lt_of_le_of_lt hv3_lt hbd.2.1) (by decide))
  refine wp_join_group (ts := [i64, i32])
    (fun p m4 => ∃ scr4 ws4 k1_4 k2_4, P3Post maxA F_cur hp h h1 vs' scr0 g_len g_cap gl3
      h.work_stk1 h.work_stk2 R p.2.1 scr4 ws4 k1_4 k2_4 m4)
    (fun _ p m4 ⟨scr4, ws4, k1_4, k2_4, hgl4_lo, hgl4_hi, hsc4, hpf4, hsq4, hws4, hk1_4, hk2_4,
        hm4⟩ => by
      rw [Blocks.get_here]
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ihp3 (h.cur_vars.toNat - (v3 + 1#64).toNat) (p.1, v3 + 1#64, p.2.1, ()) m4
          (by rw [hn, hv1]; exact Nat.sub_succ_lt_self h.cur_vars.toNat v3.toNat hv3_lt)
          ⟨rfl, hv1 ▸ hv3_lt, scr4, ws4, k1_4, k2_4, Nat.le_trans hgl_lo hgl4_lo, hgl4_hi, hsc4,
            hpf4, hsq4, hws4, hk1_4, hk2_4, hm4⟩)
    fun _ hJstep3 => ?_
  have hv_fl : v3.toNat < vs'.flags.length :=
    hfl'_len.symm ▸ Nat.lt_of_lt_of_le hv3_lt hdb'.cur_vars_le
  obtain ⟨h2v_val, h2v_eq⟩ := p3_shl1_val hv3_lt hdb'.cur_vars_le hbd.2.2.2.1 hva'_len
  have hkeep := hJstep3 (tk3, gl3, ()) m3
    ⟨scr3, ws3, k1_3, k2_3, Nat.le_refl _, hgl_hi, hsc3, hpf3, hsq3, hws3, hk1_3, hk2_3, hm3⟩
  refine p3_wp_ld32 rfl (p3_ld_flags hm3 hv_fl) <| head_wp_and rfl rfl <|
    p3_jnz_ne rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hkeep)
  refine head_wp_shl_imm (c := 1) rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl ((p3_addr8 h.values _ h2v_eq).symm ▸ p3_ld_values rfl hm3 h2v_val) <|
    head_wp_trunc_lit (by decide) rfl <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| p3_jnz_eq rfl rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl hkeep)
  refine head_wp_shl_imm (c := 1) rfl rfl <| head_wp_trunc rfl (by decide) <|
    head_wp_or rfl rfl <| phase3Step_wp hCopy hEx hMerge hmaxA_lo hmaxA_hi hdb' hcb' hlen' har hdw'
      hvs hcl0 hdm hcv3 hv3_lt hgcap_le hgl_lo hgl_hi hsc3 hpf3 hsq3 hws3 hk1_3 hk2_3 hm3
      fun tk4 gl4 scr4 ws4 k1_4 k2_4 m4 hp4 =>
        hJstep3 (tk4, gl4, ()) m4 ⟨scr4, ws4, k1_4, k2_4, hp4⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase3
