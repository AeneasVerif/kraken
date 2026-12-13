/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_bump_delay
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_reduce_delay
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_analyzed
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.BumpAnalyzedHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# Phase-1 Reason & Unwind Helpers for `kissat_bump_analyzed` (`Proofs.Bump.BumpPhase1`)

Verifies the `allow_reasons = true && !delaying && decision_rate_allow` reason-collection loop,
binary/clause reason pushing, mark unwinding, and delay updates (`set_option framecalc.check true`,
zero `FullMem`, zero `Proof.*` imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Bump
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Bump

/-- Untouched `BumpArrs` arrays during Phase 1 (`values`, `flags`, `repr`, `heap`, `pos`,
`q_prev`, `q_next`, `q_stamp`, `wsort`, `score`, `scratch_buf`) framed with caller remainder `R`. -/
public def Phase1Rem (h : FullHdr) (arrs : BumpArrs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i8) h.values arrs.values ⋆ array (t := i32) h.flags arrs.flags ⋆
    array (t := i32) h.repr arrs.repr ⋆ array (t := i32) h.heap arrs.heap ⋆
    array (t := i32) h.pos arrs.pos ⋆ array (t := i32) h.q_prev arrs.q_prev ⋆
    array (t := i32) h.q_next arrs.q_next ⋆ array (t := i32) h.q_stamp arrs.q_stamp ⋆
    array (t := i32) h.wsort arrs.wsort ⋆ array64 h.score arrs.score ⋆
    array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R

public theorem phase1Rem_open (hp : BitVec 64) (h hcur : FullHdr) (ext : List (BitVec 64))
    (arrs : BumpArrs) (mrk : List (BitVec 8)) (ws1 : List (BitVec 32))
    (hfr : BumpHdrFrame h hcur) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (BumpMem hp hcur ext { arrs with mark := mrk, work_stk1 := ws1 } ⋆ R) m) :
    (Eq (hcur.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      array (t := i8) h.mark mrk ⋆ array (t := i32) h.work_stk1 ws1 ⋆
      array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
      array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.arena arrs.arena ⋆
      Phase1Rem h arrs R) m := by
  have hcfg := hfr.cfg
  dsimp only [Phase1Rem]
  unfold BumpMem at hm
  rw [show hcur.values = h.values from congrArg FullHdrCfg.values hcfg,
    show hcur.mark = h.mark from congrArg FullHdrCfg.mark hcfg,
    show hcur.flags = h.flags from congrArg FullHdrCfg.flags hcfg,
    show hcur.level = h.level from congrArg FullHdrCfg.level hcfg,
    show hcur.reason = h.reason from congrArg FullHdrCfg.reason hcfg,
    show hcur.tmp_lits = h.tmp_lits from congrArg FullHdrCfg.tmp_lits hcfg,
    show hcur.repr = h.repr from congrArg FullHdrCfg.repr hcfg,
    show hcur.arena = h.arena from congrArg FullHdrCfg.arena hcfg,
    show hcur.heap = h.heap from congrArg FullHdrCfg.heap hcfg,
    show hcur.pos = h.pos from congrArg FullHdrCfg.pos hcfg,
    show hcur.q_prev = h.q_prev from congrArg FullHdrCfg.q_prev hcfg,
    show hcur.q_next = h.q_next from congrArg FullHdrCfg.q_next hcfg,
    show hcur.q_stamp = h.q_stamp from congrArg FullHdrCfg.q_stamp hcfg,
    show hcur.wsort = h.wsort from congrArg FullHdrCfg.wsort hcfg,
    show hcur.work_stk1 = h.work_stk1 from congrArg FullHdrCfg.work_stk1 hcfg,
    show hcur.score = h.score from congrArg FullHdrCfg.score hcfg,
    show hcur.scratch_buf = h.scratch_buf from congrArg FullHdrCfg.scratch_buf hcfg] at hm
  framecalc

public theorem phase1Rem_close (hp : BitVec 64) (h hcur : FullHdr) (ext : List (BitVec 64))
    (arrs : BumpArrs) (mrk : List (BitVec 8)) (ws1 : List (BitVec 32))
    (hfr : BumpHdrFrame h hcur) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (hcur.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      array (t := i8) h.mark mrk ⋆ array (t := i32) h.work_stk1 ws1 ⋆
      array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
      array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.arena arrs.arena ⋆
      Phase1Rem h arrs R) m) :
    (BumpMem hp hcur ext { arrs with mark := mrk, work_stk1 := ws1 } ⋆ R) m := by
  have hcfg := hfr.cfg
  dsimp only [Phase1Rem] at hm
  unfold BumpMem
  rw [show hcur.values = h.values from congrArg FullHdrCfg.values hcfg,
    show hcur.mark = h.mark from congrArg FullHdrCfg.mark hcfg,
    show hcur.flags = h.flags from congrArg FullHdrCfg.flags hcfg,
    show hcur.level = h.level from congrArg FullHdrCfg.level hcfg,
    show hcur.reason = h.reason from congrArg FullHdrCfg.reason hcfg,
    show hcur.tmp_lits = h.tmp_lits from congrArg FullHdrCfg.tmp_lits hcfg,
    show hcur.repr = h.repr from congrArg FullHdrCfg.repr hcfg,
    show hcur.arena = h.arena from congrArg FullHdrCfg.arena hcfg,
    show hcur.heap = h.heap from congrArg FullHdrCfg.heap hcfg,
    show hcur.pos = h.pos from congrArg FullHdrCfg.pos hcfg,
    show hcur.q_prev = h.q_prev from congrArg FullHdrCfg.q_prev hcfg,
    show hcur.q_next = h.q_next from congrArg FullHdrCfg.q_next hcfg,
    show hcur.q_stamp = h.q_stamp from congrArg FullHdrCfg.q_stamp hcfg,
    show hcur.wsort = h.wsort from congrArg FullHdrCfg.wsort hcfg,
    show hcur.work_stk1 = h.work_stk1 from congrArg FullHdrCfg.work_stk1 hcfg,
    show hcur.score = h.score from congrArg FullHdrCfg.score hcfg,
    show hcur.scratch_buf = h.scratch_buf from congrArg FullHdrCfg.scratch_buf hcfg]
  framecalc

private theorem bump_analyzed_push_ov_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {ov : BitVec 32} {h hcur : FullHdr} {arrs : BumpArrs}
    {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
    {Js : Cont []} {Rem : Mem 64 → Prop} {m : Mem 64}
    (hl0 : BumpLengthsOk h arrs) (hfr : BumpHdrFrame h hcur)
    (hmrk_len : mrk.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hcov : BumpMarksCov hcur mrk ws1)
    (hm : (Eq (hcur.At hp) ⋆ array (t := i32) h.level arrs.level ⋆
      array (t := i8) h.mark mrk ⋆ array (t := i32) h.work_stk1 ws1 ⋆ Rem) m)
    (hJs : ∀ (hcur' : FullHdr) (mrk' : List (BitVec 8)) (ws1' : List (BitVec 32)) (m' : Mem 64),
      BumpHdrFrame h hcur' → mrk'.length = h.max_vars.toNat →
      ws1'.length = 2 * h.max_vars.toNat → BumpMarksCov hcur' mrk' ws1' →
      (Eq (hcur'.At hp) ⋆ array (t := i32) h.level arrs.level ⋆
        array (t := i8) h.mark mrk' ⋆ array (t := i32) h.work_stk1 ws1' ⋆ Rem) m' →
      Js () m') :
    wp Γ Q X
      (.let_ { sig := [i32], code := .zext 32 64, args := (.var ov, ()) } fun p_5 =>
       .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
               args := (.var p_5.fst, .var h.cur_vars, ()) } fun p_6 =>
       .jnz (.var p_6.fst)
         (.let_ { sig := [i32], code := .zext 32 64, args := (.var ov, ()) } fun p_7 =>
          .let_ { sig := [i64, i64], code := .mul i64,
                  args := (.var p_7.fst, .imm 4, ()) } fun p_8 =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var h.level, .var p_8.fst, ()) } fun p_9 =>
          .load i32 (.var p_9.fst) fun ld =>
          .let_ { sig := [i32, i32], code := .cmp .ugt i32 .bool (by decide),
                  args := (.var ld, .imm 0, ()) } fun p_10 =>
          .jnz (.var p_10.fst)
            (.let_ { sig := [i32], code := .zext 32 64, args := (.var ov, ()) } fun p_11 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var h.mark, .var p_11.fst, ()) } fun p_12 =>
             .load i8 (.var p_12.fst) fun ld =>
             .let_ { sig := [i32], code := .trunc 32 8, args := (.imm 0, ()) } fun p_13 =>
             .let_ { sig := [i8], code := .zext 8 32, args := (.var ld, ()) } fun p_14 =>
             .let_ { sig := [i8], code := .zext 8 32, args := (.var p_13.fst, ()) } fun p_15 =>
             .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool (by decide),
                     args := (.var p_14.fst, .var p_15.fst, ()) } fun p_16 =>
             .jnz (.var p_16.fst)
               (.let_ { sig := [i64, i64], code := .add i64,
                        args := (.var hp, .imm 272, ()) } fun p_17 =>
                .load i64 (.var p_17.fst) fun ld =>
                .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                        args := (.var ld, .var h.cur_vars, ()) } fun p_18 =>
                .jnz (.var p_18.fst)
                  (.let_ { sig := [i32], code := .zext 32 64, args := (.var ov, ()) } fun p_19 =>
                   .let_ { sig := [i64, i64], code := .add i64,
                           args := (.var h.mark, .var p_19.fst, ()) } fun p_20 =>
                   .let_ { sig := [i32], code := .trunc 32 8, args := (.imm 1, ()) } fun p_21 =>
                   .store (.var p_21.fst) (.var p_20.fst)
                     (.let_ { sig := [i64, i64], code := .add i64,
                              args := (.var hp, .imm 272, ()) } fun p_22 =>
                      .load i64 (.var p_22.fst) fun ld =>
                      .let_ { sig := [i64, i64], code := .mul i64,
                              args := (.var ld, .imm 4, ()) } fun p_23 =>
                      .let_ { sig := [i64, i64], code := .add i64,
                              args := (.var h.work_stk1, .var p_23.fst, ()) } fun p_24 =>
                      .store (t := i32) (.var ov) (.var p_24.fst)
                        (.let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var hp, .imm 272, ()) } fun p =>
                         .load i64 (.var p.fst) fun ld =>
                         .let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var ld, .imm 1, ()) } fun p =>
                         .let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var hp, .imm 272, ()) } fun p_25 =>
                         .store (.var p.fst) (.var p_25.fst)
                           (.jump (Js, ()).fst ()))))
                  (.jump (Js, ()).fst ()))
               (.jump (Js, ()).fst ()))
            (.jump (Js, ()).fst ()))
         (.jump (Js, ()).fst ())) m := by
  have hmv29 : h.max_vars.toNat < 2 ^ 29 := hl0.max_vars_lt
  have hcv_le := hl0.cur_vars_le
  have hcv : hcur.cur_vars = h.cur_vars := congrArg BumpCoreHdrExceptMcl.cur_vars hfr.core
  have hmv : hcur.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hlvl_lt : arrs.level.length < 2 ^ 62 := by rw [hl0.level_len]; omega
  have hmrk_lt : mrk.length < 2 ^ 63 := by rw [hmrk_len]; omega
  have hws1_lt : ws1.length < 2 ^ 62 := by rw [hws1_len]; omega
  have hcv_le_mv : hcur.cur_vars.toNat ≤ h.max_vars.toNat := by rw [hcv]; exact hcv_le
  have hmcl_cv_le : hcur.min_clr_len.toNat ≤ hcur.cur_vars.toNat := hcov.1
  have hmcl_ws1 : hcur.min_clr_len.toNat < hcur.cur_vars.toNat →
      hcur.min_clr_len.toNat < ws1.length := by intro hlt; rw [hws1_len]; omega
  have hov_lt_len : ov.toNat < h.cur_vars.toNat →
      ov.toNat < arrs.level.length ∧ ov.toNat < mrk.length := by
    intro hlt; rw [hl0.level_len, hmrk_len]; exact ⟨by omega, by omega⟩
  rw [← hcv]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hov_cv : ov.toNat < hcur.cur_vars.toNat := by bv_alg
        have hmcl_cv : hcur.min_clr_len.toNat < hcur.cur_vars.toNat := by bv_alg
        have hov_mrk : ov.toNat < mrk.length := by rw [hmrk_len]; omega
        have hmrk0 : mrk[ov.toNat]? = some 0#8 := by
          rw [List.getElem?_eq_getElem hov_mrk]
          refine congrArg some (BitVec.eq_of_toNat_eq ?_)
          have hset : ((mrk[ov.toNat]'hov_mrk).setWidth 32) = 0#32 := by assumption
          have h1 := (mrk[ov.toNat]'hov_mrk).isLt
          have h2 : ((mrk[ov.toNat]'hov_mrk).setWidth 32).toNat =
              (mrk[ov.toNat]'hov_mrk).toNat := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
          rw [← h2, hset]; rfl
        have hcov' := bumpMarksCov_push (by rw [hmrk_len, hmv]) (by rw [hws1_len, hmv])
          (by rw [hmv]; exact hcv_le_mv) hcov hov_cv hmrk0 hmcl_cv
        have hfr' := BumpHdrFrame.trans hfr (bumpHdrFrame_set_min_clr_len hcur
          (hcur.min_clr_len + 1#64))
        exact hJs _ _ _ _ hfr' (by simp [hmrk_len]) (by simp [hws1_len]) hcov' (by framecalc)
    · ftactic => exact hJs hcur mrk ws1 m hfr hmrk_len hws1_len hcov hm
    · ftactic => exact hJs hcur mrk ws1 m hfr hmrk_len hws1_len hcov hm
    · ftactic => exact hJs hcur mrk ws1 m hfr hmrk_len hws1_len hcov hm
    · ftactic => exact hJs hcur mrk ws1 m hfr hmrk_len hws1_len hcov hm

private def UnwindTail (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (arrs : BumpArrs)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext ⋆ array (t := i32) h.level arrs.level ⋆
    array (t := i32) h.reason arrs.reason ⋆ array (t := i32) h.tmp_lits arrs.tmp_lits ⋆
    array (t := i32) h.arena arrs.arena ⋆ Phase1Rem h arrs R

private theorem bump_analyzed_unwind_wp {Γ : Env} {Q : Post []} {X : XPost}
    {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    {P : BitVec 64 → FullHdr → BumpArrs → (Mem 64 → Prop) → Prop}
    {hp : BitVec 64} {h hcur : FullHdr} {ext : List (BitVec 64)} {arrs : BumpArrs}
    {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
    {Js : Cont []} {R : Mem 64 → Prop} {m : Mem 64}
    (hBumpD : Γ.Has "kissat_bump_delay" (BumpTiersCallSpecW W2b [i64] [] P))
    (hRedD : Γ.Has "kissat_reduce_delay" (BumpTiersCallSpecW W2b [i64] [] P))
    (hl0 : BumpLengthsOk h arrs) (hfr : BumpHdrFrame h hcur) (hm6 : M6Geom hp ext)
    (hmrk_len : mrk.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hcov : BumpMarksCov hcur mrk ws1)
    (hP_upd : ∀ {h1 : FullHdr} {mrk1 : List (BitVec 8)},
      BumpHdrFrame h h1 → h1.min_clr_len.toNat ≤ h.cur_vars.toNat →
      mrk1.length = h.max_vars.toNat → P hp h1 { arrs with mark := mrk1, work_stk1 := ws1 } R)
    (hm : (Eq (hcur.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      array (t := i8) h.mark mrk ⋆ array (t := i32) h.work_stk1 ws1 ⋆
      array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
      array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.arena arrs.arena ⋆
      Phase1Rem h arrs R) m)
    (hJs : ∀ (hcur' : FullHdr) (ext' : List (BitVec 64)) (arrs' : BumpArrs)
      (R' : Mem 64 → Prop) (m' : Mem 64),
      BumpHdrFrame h hcur' → M6Geom hp ext' →
      (M6ExtInitOk ext → M6ExtInitOk ext' ∧ W2b ext ext') →
      BumpLengthsOk hcur' arrs' →
      arrs'.values = arrs.values → arrs'.flags = arrs.flags →
      arrs'.level = arrs.level → arrs'.reason = arrs.reason →
      arrs'.tmp_lits = arrs.tmp_lits → arrs'.arena = arrs.arena →
      BumpMarksCov hcur' arrs'.mark arrs'.work_stk1 → P hp hcur' arrs' R' →
      (BumpMem hp hcur' ext' arrs' ⋆ R') m' →
      Js () m') :
    wp Γ Q X
      (.group (sig := [[]]) (fun _Js_4 => .cons (fun _ => .jump (Js, ()).fst ()) .nil) fun Js_out =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var hp, .imm 272, ()) } fun p =>
       .load i64 (.var p.fst) fun ld =>
       .let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool (by decide),
               args := (.var ld, .var (h.min_clr_len * 10, ()).fst, ()) } fun p =>
       .jnz (.var p.fst)
         (.group (sig := [[]]) (fun Js_4 => .cons (fun _ =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var hp, .imm 272, ()) } fun p =>
            .load i64 (.var p.fst) fun ld =>
            .let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool (by decide),
                    args := (.var ld, .var h.min_clr_len, ()) } fun p =>
            .jnz (.var p.fst)
              (.let_ { sig := [i64, i64], code := .add i64,
                       args := (.var hp, .imm 272, ()) } fun p =>
               .load i64 (.var p.fst) fun ld =>
               .let_ { sig := [i64, i64], code := .sub i64,
                       args := (.var ld, .imm 1, ()) } fun p =>
               .let_ { sig := [i64, i64], code := .add i64,
                       args := (.var hp, .imm 272, ()) } fun p_2 =>
               .store (.var p.fst) (.var p_2.fst)
                 (.let_ { sig := [i64, i64], code := .add i64,
                          args := (.var hp, .imm 272, ()) } fun p =>
                  .load i64 (.var p.fst) fun ld =>
                  .let_ { sig := [i64, i64], code := .mul i64,
                          args := (.var ld, .imm 4, ()) } fun p =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var h.work_stk1, .var p.fst, ()) } fun p =>
                  .load i32 (.var p.fst) fun ld =>
                  .group (sig := [[]]) (fun _Js => .cons (fun _ =>
                    .jump Js_4.fst ()) .nil) fun Js_in =>
                  .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p =>
                  .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                          args := (.var p.fst, .var h.cur_vars, ()) } fun p =>
                  .jnz (.var p.fst)
                    (.let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p =>
                     .let_ { sig := [i64, i64], code := .add i64,
                             args := (.var h.mark, .var p.fst, ()) } fun p =>
                     .let_ { sig := [i32], code := .trunc 32 8, args := (.imm 0, ()) } fun p_3 =>
                     .store (.var p_3.fst) (.var p.fst) (.jump Js_in.fst ()))
                    (.jump Js_in.fst ())))
              (.call (as := [i64, i64]) (bs := []) "kissat_bump_delay"
                 (.var hp, .imm 0, ()) fun _ => .jump Js_out.fst ())) .nil)
            fun Js_in => .jump Js_in.fst ())
         (.call (as := [i64, i64]) (bs := []) "kissat_reduce_delay"
            (.var hp, .imm 0, ()) fun _ => .jump Js_out.fst ())) m := by
  have hmv29 : h.max_vars.toNat < 2 ^ 29 := hl0.max_vars_lt
  have hcv_le := hl0.cur_vars_le
  have hws1_lt : ws1.length < 2 ^ 62 := by rw [hws1_len]; omega
  have hmrk_lt : mrk.length < 2 ^ 63 := by rw [hmrk_len]; omega
  have hm_tail : (Eq (hcur.At hp) ⋆ array (t := i8) h.mark mrk ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ UnwindTail hp h ext arrs R) m := by
    dsimp only [UnwindTail]; framecalc
  clear hm
  refine wp_join_group (ts := []) (fun _ m' =>
    ∃ (hcur' : FullHdr) (ext' : List (BitVec 64)) (arrs' : BumpArrs) (R' : Mem 64 → Prop),
      BumpHdrFrame h hcur' ∧ M6Geom hp ext' ∧
      (M6ExtInitOk ext → M6ExtInitOk ext' ∧ W2b ext ext') ∧
      BumpLengthsOk hcur' arrs' ∧
      arrs'.values = arrs.values ∧ arrs'.flags = arrs.flags ∧
      arrs'.level = arrs.level ∧ arrs'.reason = arrs.reason ∧
      arrs'.tmp_lits = arrs.tmp_lits ∧ arrs'.arena = arrs.arena ∧
      BumpMarksCov hcur' arrs'.mark arrs'.work_stk1 ∧ P hp hcur' arrs' R' ∧
      (BumpMem hp hcur' ext' arrs' ⋆ R') m') ?_ ?_
  · intro _ _ m' ⟨hcur', ext', arrs', R', hfr', hm6', hext', hl', hva, hfl, hlv, hrs, htp, har,
      hcov', hP', hm'⟩
    rw [Blocks.get_here]; simp only [wp]
    exact hJs hcur' ext' arrs' R' m' hfr' hm6' hext' hl' hva hfl hlv hrs htp har hcov' hP' hm'
  · intro Js_out hJs_out
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_loop_group (ts := [])
            (fun n _ m1 => ∃ (h1 : FullHdr) (mrk1 : List (BitVec 8)),
              n = h1.min_clr_len.toNat ∧ BumpHdrFrame h h1 ∧
              mrk1.length = h.max_vars.toNat ∧ BumpMarksCov h1 mrk1 ws1 ∧
              (Eq (h1.At hp) ⋆ array (t := i8) h.mark mrk1 ⋆
                array (t := i32) h.work_stk1 ws1 ⋆ UnwindTail hp h ext arrs R) m1) ?_ ?_
          · intro Js_4 n _ m1 ih ⟨h1, mrk1, hn, hfr1, hmrk1_len, hcov1, hm1⟩
            rw [Blocks.get_here]; dsimp only
            have hcv1 : h1.cur_vars = h.cur_vars := congrArg BumpCoreHdrExceptMcl.cur_vars hfr1.core
            have hmv1 : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr1.cfg
            have hmcl_cv1 : h1.min_clr_len.toNat ≤ h.cur_vars.toNat := by
              rw [← hcv1]; exact hcov1.1
            have hmcl_m1_ws1 : 0 < h1.min_clr_len.toNat →
                (h1.min_clr_len - 1#64).toNat < ws1.length := by
              intro hgt; rw [hws1_len]; bv_alg
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hgt : 0 < h1.min_clr_len.toNat := by bv_alg
                  have hpop := bumpMarksCov_pop (by rw [hmrk1_len, hmv1])
                    (by rw [hws1_len, hmv1]) (by rw [hmv1, hcv1]; exact hcv_le) hcov1 hgt
                  have hmcl_m1_toNat : (h1.min_clr_len - 1#64).toNat =
                      h1.min_clr_len.toNat - 1 := bv64_sub1_toNat_of_pos hgt
                  have hidx_eq : ((h1.min_clr_len - 1#64) * 4#64).toNat / 4 =
                      h1.min_clr_len.toNat - 1 := by bv_alg
                  have hws_idx :
                      ws1[((h1.min_clr_len - 1#64) * 4#64).toNat / 4]'(by
                        have := hmcl_m1_ws1 hgt; bv_alg) =
                      ws1[h1.min_clr_len.toNat - 1]'(by rw [hws1_len]; omega) :=
                    list_getElem_idx_eq ws1 hidx_eq _ _
                  have hrv_lt : (ws1[((h1.min_clr_len - 1#64) * 4#64).toNat / 4]'(by
                      have := hmcl_m1_ws1 hgt; bv_alg)).toNat < h.cur_vars.toNat := by
                    rw [hws_idx, ← hcv1]; exact hpop.1
                  refine wp_join_group (ts := [])
                    (fun _ m2 => ∃ (h2 : FullHdr) (mrk2 : List (BitVec 8)),
                      h2.min_clr_len.toNat < n ∧ BumpHdrFrame h h2 ∧
                      mrk2.length = h.max_vars.toNat ∧ BumpMarksCov h2 mrk2 ws1 ∧
                      (Eq (h2.At hp) ⋆ array (t := i8) h.mark mrk2 ⋆
                        array (t := i32) h.work_stk1 ws1 ⋆
                        UnwindTail hp h ext arrs R) m2) ?_ ?_
                  · intro _ _ m2 ⟨h2, mrk2, hlt, hfr2, hmrk2, hcov2, hm2⟩
                    rw [Blocks.get_here]; simp only [wp]
                    exact ih h2.min_clr_len.toNat () m2 hlt
                      ⟨h2, mrk2, rfl, hfr2, hmrk2, hcov2, hm2⟩
                  · intro Js_in hJs_in
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hmcl2 := hpop.2
                        rw [← hws_idx] at hmcl2
                        refine ⟨_, _, ?_,
                          BumpHdrFrame.trans hfr1
                            (bumpHdrFrame_set_min_clr_len h1 (h1.min_clr_len - 1#64)),
                          by simp [hmrk1_len], hmcl2, ?_⟩
                        · change (h1.min_clr_len - 1#64).toNat < n; omega
                        · framecalc
              · ftactic =>
                  have hm1_mem :
                      (BumpMem hp h1 ext { arrs with mark := mrk1, work_stk1 := ws1 } ⋆ R) m1 := by
                    dsimp only [UnwindTail] at hm1
                    exact phase1Rem_close hp h h1 ext arrs mrk1 ws1 hfr1 R m1 (by framecalc)
                  have hmcl_le1 : h1.min_clr_len.toNat ≤ h1.max_vars.toNat := by
                    have := hl0.cur_vars_le; rw [hmv1]; omega
                  have hl1 := bumpLengthsOk_upd_mrk_ws1 hl0 hfr1 hmcl_le1 hmrk1_len hws1_len
                  have hP1 := hP_upd hfr1 hmcl_cv1 hmrk1_len
                  c0_hcall hBumpD
                  refine ⟨h1, ext, { arrs with mark := mrk1, work_stk1 := ws1 }, R, hm6, hl1,
                    hP1, hm1_mem, fun _ h2 ext' arrs2 R' m' hs hm' => ?_⟩
                  have hcov1' : BumpMarksCov h1 arrs2.mark arrs2.work_stk1 := by
                    have hmk : arrs2.mark = mrk1 := hs.mark_eq
                    have hws : arrs2.work_stk1 = ws1 := hs.work_stk1_eq
                    rwa [hmk, hws]
                  have hcov2 := bumpMarksCov_congr_hdr
                    (congrArg BumpCoreHdrExceptMcl.cur_vars hs.hdr.core)
                    (congrArg FullHdrCfg.max_vars hs.hdr.cfg) hs.mcl hcov1'
                  dsimp only; simp only [wp]
                  exact hJs_out () m' ⟨h2, ext', arrs2, R', BumpHdrFrame.trans hfr1 hs.hdr,
                    hs.m6, hs.ext_w2a, hs.lengths, hs.values_eq, hs.flags_eq, hs.level_eq,
                    hs.reason_eq, hs.tmp_lits_eq, hs.arena_eq, hcov2, hs.ok, hm'⟩
          · intro Js_in hJs_in
            simp only [wp]
            exact hJs_in hcur.min_clr_len.toNat () m
              ⟨hcur, mrk, rfl, hfr, hmrk_len, hcov, hm_tail⟩
      · ftactic =>
          have hcv_cur : hcur.cur_vars = h.cur_vars :=
            congrArg BumpCoreHdrExceptMcl.cur_vars hfr.core
          have hmv_cur : hcur.max_vars = h.max_vars :=
            congrArg FullHdrCfg.max_vars hfr.cfg
          have hmcl_cv : hcur.min_clr_len.toNat ≤ h.cur_vars.toNat := by
            rw [← hcv_cur]; exact hcov.1
          have hmcl_le0 : hcur.min_clr_len.toNat ≤ hcur.max_vars.toNat := by
            have := hl0.cur_vars_le; rw [hmv_cur]; omega
          have hm_mem :
              (BumpMem hp hcur ext { arrs with mark := mrk, work_stk1 := ws1 } ⋆ R) m := by
            dsimp only [UnwindTail] at hm_tail
            exact phase1Rem_close hp h hcur ext arrs mrk ws1 hfr R m (by framecalc)
          have hl1 := bumpLengthsOk_upd_mrk_ws1 hl0 hfr hmcl_le0 hmrk_len hws1_len
          have hP1 := hP_upd hfr hmcl_cv hmrk_len
          c0_hcall hRedD
          refine ⟨hcur, ext, { arrs with mark := mrk, work_stk1 := ws1 }, R, hm6, hl1,
            hP1, hm_mem, fun _ h2 ext' arrs2 R' m' hs hm' => ?_⟩
          have hcov1' : BumpMarksCov hcur arrs2.mark arrs2.work_stk1 := by
            have hmk : arrs2.mark = mrk := hs.mark_eq
            have hws : arrs2.work_stk1 = ws1 := hs.work_stk1_eq
            rwa [hmk, hws]
          have hcov2 := bumpMarksCov_congr_hdr
            (congrArg BumpCoreHdrExceptMcl.cur_vars hs.hdr.core)
            (congrArg FullHdrCfg.max_vars hs.hdr.cfg) hs.mcl hcov1'
          dsimp only; simp only [wp]
          exact hJs_out () m' ⟨h2, ext', arrs2, R', BumpHdrFrame.trans hfr hs.hdr,
            hs.m6, hs.ext_w2a, hs.lengths, hs.values_eq, hs.flags_eq, hs.level_eq,
            hs.reason_eq, hs.tmp_lits_eq, hs.arena_eq, hcov2, hs.ok, hm'⟩

public noncomputable abbrev bumpClauseLoopStmt (hp lim : BitVec 64) (h : FullHdr)
    (rsn sz : BitVec 32) (Js_out : Cont []) : Expr Val Cont [] :=
  .group (sig := [[i32]]) (fun Js_4 => .cons (fun p_22 =>
    .let_ { sig := [i32, i32], code := .cmp .ult i32 .bool (by decide),
            args := (.var p_22.fst, .var sz, ()) } fun p_23 =>
    .jnz (.var p_23.fst)
      (.let_ { sig := [i64, i64], code := .add i64,
               args := (.var hp, .imm 272, ()) } fun p_24 =>
       .load i64 (.var p_24.fst) fun ld =>
       .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool (by decide),
               args := (.var ld, .var lim, ()) } fun p_25 =>
       .jnz (.var p_25.fst)
         (.let_ { sig := [i32], code := .zext 32 64, args := (.var rsn, ()) } fun p =>
          .let_ { sig := [i64, i64], code := .add i64, args := (.var p.fst, .imm 3, ()) } fun p =>
          .let_ { sig := [i32], code := .zext 32 64, args := (.var p_22.fst, ()) } fun p_26 =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var p.fst, .var p_26.fst, ()) } fun p =>
          .let_ { sig := [i64, i64], code := .mul i64, args := (.var p.fst, .imm 4, ()) } fun p =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var h.arena, .var p.fst, ()) } fun p =>
          .load i32 (.var p.fst) fun ld =>
          .let_ { sig := [i32, i32], code := .lshr i32, args := (.var ld, .imm 1, ()) } fun p =>
          .group (sig := [[]]) (fun _Js => .cons (fun _ =>
            .let_ { sig := [i32, i32], code := .add i32,
                    args := (.var p_22.fst, .imm 1, ()) } fun p =>
            .jump Js_4.fst (.var p.fst, ())) .nil) fun Js =>
          .let_ { sig := [i32], code := .zext 32 64, args := (.var p.fst, ()) } fun p_27 =>
          .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                  args := (.var p_27.fst, .var h.cur_vars, ()) } fun p_28 =>
          .jnz (.var p_28.fst)
            (.let_ { sig := [i32], code := .zext 32 64, args := (.var p.fst, ()) } fun p_29 =>
             .let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var p_29.fst, .imm 4, ()) } fun p_30 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var h.level, .var p_30.fst, ()) } fun p_31 =>
             .load i32 (.var p_31.fst) fun ld =>
             .let_ { sig := [i32, i32], code := .cmp .ugt i32 .bool (by decide),
                     args := (.var ld, .imm 0, ()) } fun p_32 =>
             .jnz (.var p_32.fst)
               (.let_ { sig := [i32], code := .zext 32 64, args := (.var p.fst, ()) } fun p_33 =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var h.mark, .var p_33.fst, ()) } fun p_34 =>
                .load i8 (.var p_34.fst) fun ld =>
                .let_ { sig := [i32], code := .trunc 32 8, args := (.imm 0, ()) } fun p_35 =>
                .let_ { sig := [i8], code := .zext 8 32, args := (.var ld, ()) } fun p_36 =>
                .let_ { sig := [i8], code := .zext 8 32, args := (.var p_35.fst, ()) } fun p_37 =>
                .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool (by decide),
                        args := (.var p_36.fst, .var p_37.fst, ()) } fun p_38 =>
                .jnz (.var p_38.fst)
                  (.let_ { sig := [i64, i64], code := .add i64,
                           args := (.var hp, .imm 272, ()) } fun p_39 =>
                   .load i64 (.var p_39.fst) fun ld =>
                   .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                           args := (.var ld, .var h.cur_vars, ()) } fun p_40 =>
                   .jnz (.var p_40.fst)
                     (.let_ { sig := [i32], code := .zext 32 64,
                              args := (.var p.fst, ()) } fun p_41 =>
                      .let_ { sig := [i64, i64], code := .add i64,
                              args := (.var h.mark, .var p_41.fst, ()) } fun p_42 =>
                      .let_ { sig := [i32], code := .trunc 32 8, args := (.imm 1, ()) } fun p_43 =>
                      .store (.var p_43.fst) (.var p_42.fst)
                        (.let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var hp, .imm 272, ()) } fun p_44 =>
                         .load i64 (.var p_44.fst) fun ld =>
                         .let_ { sig := [i64, i64], code := .mul i64,
                                 args := (.var ld, .imm 4, ()) } fun p_45 =>
                         .let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var h.work_stk1, .var p_45.fst, ()) } fun p_46 =>
                         .store (.var p.fst) (.var p_46.fst)
                           (.let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var hp, .imm 272, ()) } fun p =>
                            .load i64 (.var p.fst) fun ld =>
                            .let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var ld, .imm 1, ()) } fun p =>
                            .let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var hp, .imm 272, ()) } fun p_47 =>
                            .store (.var p.fst) (.var p_47.fst) (.jump Js.fst ()))))
                     (.jump Js.fst ()))
                  (.jump Js.fst ()))
               (.jump Js.fst ()))
            (.jump Js.fst ()))
         (.jump Js_out ()))
      (.jump Js_out ())) .nil)
    fun Js => .jump Js.fst (.imm 0, ())

private theorem bump_analyzed_clause_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp lim : BitVec 64} {rsn sz : BitVec 32} {h hcur : FullHdr} {arrs : BumpArrs}
    {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
    {Js_inc : Cont []} {Rem : Mem 64 → Prop} {m : Mem 64}
    (hl0 : BumpLengthsOk h arrs) (hfr : BumpHdrFrame h hcur)
    (hrsn_bnd : rsn.toNat + 3 + sz.toNat ≤ h.arena_len.toNat)
    (hmrk_len : mrk.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hcov : BumpMarksCov hcur mrk ws1)
    (hm : (Eq (hcur.At hp) ⋆ array (t := i32) h.arena arrs.arena ⋆
      array (t := i32) h.level arrs.level ⋆ array (t := i8) h.mark mrk ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ Rem) m)
    (hJs : ∀ (hcur' : FullHdr) (mrk' : List (BitVec 8)) (ws1' : List (BitVec 32)) (m' : Mem 64),
      BumpHdrFrame h hcur' → mrk'.length = h.max_vars.toNat →
      ws1'.length = 2 * h.max_vars.toNat → BumpMarksCov hcur' mrk' ws1' →
      (Eq (hcur'.At hp) ⋆ array (t := i32) h.arena arrs.arena ⋆
        array (t := i32) h.level arrs.level ⋆ array (t := i8) h.mark mrk' ⋆
        array (t := i32) h.work_stk1 ws1' ⋆ Rem) m' →
      Js_inc () m') :
    wp Γ Q X
      (.group (sig := [[i32]]) (fun Js_4 => .cons (fun p_22 =>
         .let_ { sig := [i32, i32], code := .cmp .ult i32 .bool (by decide),
                 args := (.var p_22.fst, .var sz, ()) } fun p_23 =>
         .jnz (.var p_23.fst)
           (.let_ { sig := [i64, i64], code := .add i64,
                    args := (.var hp, .imm 272, ()) } fun p_24 =>
            .load i64 (.var p_24.fst) fun ld =>
            .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool (by decide),
                    args := (.var ld, .var lim, ()) } fun p_25 =>
            .jnz (.var p_25.fst)
              (.let_ { sig := [i32], code := .zext 32 64, args := (.var rsn, ()) } fun p =>
               .let_ { sig := [i64, i64], code := .add i64,
                       args := (.var p.fst, .imm 3, ()) } fun p =>
               .let_ { sig := [i32], code := .zext 32 64, args := (.var p_22.fst, ()) } fun p_26 =>
               .let_ { sig := [i64, i64], code := .add i64,
                       args := (.var p.fst, .var p_26.fst, ()) } fun p =>
               .let_ { sig := [i64, i64], code := .mul i64,
                       args := (.var p.fst, .imm 4, ()) } fun p =>
               .let_ { sig := [i64, i64], code := .add i64,
                       args := (.var h.arena, .var p.fst, ()) } fun p =>
               .load i32 (.var p.fst) fun ld =>
               .let_ { sig := [i32, i32], code := .lshr i32,
                       args := (.var ld, .imm 1, ()) } fun p =>
               .group (sig := [[]]) (fun _Js => .cons (fun _ =>
                 .let_ { sig := [i32, i32], code := .add i32,
                         args := (.var p_22.fst, .imm 1, ()) } fun p =>
                 .jump Js_4.fst (.var p.fst, ())) .nil) fun Js =>
               .let_ { sig := [i32], code := .zext 32 64, args := (.var p.fst, ()) } fun p_27 =>
               .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                       args := (.var p_27.fst, .var h.cur_vars, ()) } fun p_28 =>
               .jnz (.var p_28.fst)
                 (.let_ { sig := [i32], code := .zext 32 64, args := (.var p.fst, ()) } fun p_29 =>
                  .let_ { sig := [i64, i64], code := .mul i64,
                          args := (.var p_29.fst, .imm 4, ()) } fun p_30 =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var h.level, .var p_30.fst, ()) } fun p_31 =>
                  .load i32 (.var p_31.fst) fun ld =>
                  .let_ { sig := [i32, i32], code := .cmp .ugt i32 .bool (by decide),
                          args := (.var ld, .imm 0, ()) } fun p_32 =>
                  .jnz (.var p_32.fst)
                    (.let_ { sig := [i32], code := .zext 32 64,
                             args := (.var p.fst, ()) } fun p_33 =>
                     .let_ { sig := [i64, i64], code := .add i64,
                             args := (.var h.mark, .var p_33.fst, ()) } fun p_34 =>
                     .load i8 (.var p_34.fst) fun ld =>
                     .let_ { sig := [i32], code := .trunc 32 8, args := (.imm 0, ()) } fun p_35 =>
                     .let_ { sig := [i8], code := .zext 8 32, args := (.var ld, ()) } fun p_36 =>
                     .let_ { sig := [i8], code := .zext 8 32,
                             args := (.var p_35.fst, ()) } fun p_37 =>
                     .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool (by decide),
                             args := (.var p_36.fst, .var p_37.fst, ()) } fun p_38 =>
                     .jnz (.var p_38.fst)
                       (.let_ { sig := [i64, i64], code := .add i64,
                                args := (.var hp, .imm 272, ()) } fun p_39 =>
                        .load i64 (.var p_39.fst) fun ld =>
                        .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                                args := (.var ld, .var h.cur_vars, ()) } fun p_40 =>
                        .jnz (.var p_40.fst)
                          (.let_ { sig := [i32], code := .zext 32 64,
                                   args := (.var p.fst, ()) } fun p_41 =>
                           .let_ { sig := [i64, i64], code := .add i64,
                                   args := (.var h.mark, .var p_41.fst, ()) } fun p_42 =>
                           .let_ { sig := [i32], code := .trunc 32 8,
                                   args := (.imm 1, ()) } fun p_43 =>
                           .store (.var p_43.fst) (.var p_42.fst)
                             (.let_ { sig := [i64, i64], code := .add i64,
                                      args := (.var hp, .imm 272, ()) } fun p_44 =>
                              .load i64 (.var p_44.fst) fun ld =>
                              .let_ { sig := [i64, i64], code := .mul i64,
                                      args := (.var ld, .imm 4, ()) } fun p_45 =>
                              .let_ { sig := [i64, i64], code := .add i64,
                                      args := (.var h.work_stk1, .var p_45.fst, ()) } fun p_46 =>
                              .store (.var p.fst) (.var p_46.fst)
                                (.let_ { sig := [i64, i64], code := .add i64,
                                         args := (.var hp, .imm 272, ()) } fun p =>
                                 .load i64 (.var p.fst) fun ld =>
                                 .let_ { sig := [i64, i64], code := .add i64,
                                         args := (.var ld, .imm 1, ()) } fun p =>
                                 .let_ { sig := [i64, i64], code := .add i64,
                                         args := (.var hp, .imm 272, ()) } fun p_47 =>
                                 .store (.var p.fst) (.var p_47.fst)
                                   (.jump Js.fst ()))))
                          (.jump Js.fst ()))
                       (.jump Js.fst ()))
                    (.jump Js.fst ()))
                 (.jump Js.fst ()))
              (.jump (Js_inc, ()).fst ()))
           (.jump (Js_inc, ()).fst ())) .nil)
        fun Js => .jump Js.fst (.imm 0, ())) m := by
  have hac_lt := hl0.arena_cap_lt
  have har_len := hl0.arena_len_arr
  have hal_le := hl0.arena_len_le
  have har_lt : arrs.arena.length < 2 ^ 62 := by
    rw [har_len]; have : dimacsBound = 2 ^ 28 := rfl; omega
  refine wp_loop_inv (ts := [i32])
    (fun (j, ()) m1 => ∃ (h1 : FullHdr) (mrk1 : List (BitVec 8)) (ws1' : List (BitVec 32)),
      BumpHdrFrame h h1 ∧ mrk1.length = h.max_vars.toNat ∧
      ws1'.length = 2 * h.max_vars.toNat ∧ BumpMarksCov h1 mrk1 ws1' ∧
      j.toNat ≤ sz.toNat ∧
      (Eq (h1.At hp) ⋆ array (t := i32) h.arena arrs.arena ⋆
        array (t := i32) h.level arrs.level ⋆ array (t := i8) h.mark mrk1 ⋆
        array (t := i32) h.work_stk1 ws1' ⋆ Rem) m1)
    (fun (j, ()) _ => sz.toNat - j.toNat)
    (fun Jj hJj => by
      simp only [wp]
      exact hJj (0#32, ()) m ⟨hcur, mrk, ws1, hfr, hmrk_len, hws1_len, hcov, Nat.zero_le _, hm⟩)
    (fun Jj (j, ()) m1 ⟨h1, mrk1, ws1', hfr1, hmrk1, hws1', hcov1, hj_le, hm1⟩ ihj => ?_)
  rw [Blocks.get_here]; dsimp only
  have hidx_lt : j.toNat < sz.toNat →
      ((rsn.setWidth 64 + 3#64 + j.setWidth 64) * 4#64).toNat / 4 < arrs.arena.length := by
    intro hj
    have h1 := hrsn_bnd; have h2 := hal_le; have h3 := har_len; have h4 := hac_lt
    have : dimacsBound = 2 ^ 28 := rfl
    bv_alg
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_group (ts := [])
          (fun _ m2 => ∃ (h2 : FullHdr) (mrk2 : List (BitVec 8)) (ws2 : List (BitVec 32)),
            BumpHdrFrame h h2 ∧ mrk2.length = h.max_vars.toNat ∧
            ws2.length = 2 * h.max_vars.toNat ∧ BumpMarksCov h2 mrk2 ws2 ∧
            (Eq (h2.At hp) ⋆ array (t := i32) h.arena arrs.arena ⋆
              array (t := i32) h.level arrs.level ⋆ array (t := i8) h.mark mrk2 ⋆
              array (t := i32) h.work_stk1 ws2 ⋆ Rem) m2) ?_ ?_
        · intro _ _ m2 ⟨h2, mrk2, ws2, hfr2, hmrk2, hws2, hcov2, hm2⟩
          rw [Blocks.get_here]
          have hj_lt : j.toNat < sz.toNat := by bv_alg
          sym =>
            fsteps_nogrp
            · ftactic => bv_alg
            · ftactic =>
                exact ⟨h2, mrk2, ws2, hfr2, hmrk2, hws2, hcov2, by bv_alg, hm2⟩
        · intro Js hJs_in
          have hm1' : (Eq (h1.At hp) ⋆ array (t := i32) h.level arrs.level ⋆
              array (t := i8) h.mark mrk1 ⋆ array (t := i32) h.work_stk1 ws1' ⋆
              (array (t := i32) h.arena arrs.arena ⋆ Rem)) m1 := by
            framecalc
          exact bump_analyzed_push_ov_wp hl0 hfr1 hmrk1 hws1' hcov1 hm1'
            (fun h2 mrk2 ws2 m2 hfr2 hmrk2 hws2 hcov2 hm2' =>
              hJs_in () m2 ⟨h2, mrk2, ws2, hfr2, hmrk2, hws2, hcov2, by framecalc⟩)
    · ftactic =>
        exact hJs h1 mrk1 ws1' m1 hfr1 hmrk1 hws1' hcov1 hm1
    · ftactic =>
        exact hJs h1 mrk1 ws1' m1 hfr1 hmrk1 hws1' hcov1 hm1

private theorem bump_analyzed_reason_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp lim : BitVec 64} {rsn : BitVec 32} {h h1 : FullHdr} {arrs : BumpArrs}
    {mrk1 : List (BitVec 8)} {ws1' : List (BitVec 32)}
    {Js_inc : Cont []} {Rem : Mem 64 → Prop} {m1 : Mem 64}
    (hl0 : BumpLengthsOk h arrs) (hfr1 : BumpHdrFrame h h1)
    (hmrk1 : mrk1.length = h.max_vars.toNat)
    (hws1' : ws1'.length = 2 * h.max_vars.toNat)
    (hcov1 : BumpMarksCov h1 mrk1 ws1')
    (hm1 : (Eq (h1.At hp) ⋆ array (t := i32) h.arena arrs.arena ⋆
      array (t := i32) h.level arrs.level ⋆ array (t := i8) h.mark mrk1 ⋆
      array (t := i32) h.work_stk1 ws1' ⋆ Rem) m1)
    (hJs : ∀ (h2 : FullHdr) (mrk2 : List (BitVec 8)) (ws2 : List (BitVec 32)) (m2 : Mem 64),
      BumpHdrFrame h h2 → mrk2.length = h.max_vars.toNat →
      ws2.length = 2 * h.max_vars.toNat → BumpMarksCov h2 mrk2 ws2 →
      (Eq (h2.At hp) ⋆ array (t := i32) h.arena arrs.arena ⋆
        array (t := i32) h.level arrs.level ⋆ array (t := i8) h.mark mrk2 ⋆
        array (t := i32) h.work_stk1 ws2 ⋆ Rem) m2 →
      Js_inc () m2) :
    wp Γ Q X
      (.group (sig := [[]]) (fun _Js_3 => .cons (fun _ =>
         .group (sig := [[]]) (fun _Js_4 => .cons (fun _ =>
            .jump (Js_inc, ()).fst ()) .nil) fun Js =>
         .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                 args := (.var rsn, .imm 4294967295, ()) } fun p_3 =>
         .jnz (.var p_3.fst)
           (.let_ { sig := [i32], code := .zext 32 64, args := (.var rsn, ()) } fun p_4 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var p_4.fst, .imm 3, ()) } fun p_5 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var hp, .imm 48, ()) } fun p_6 =>
            .load i64 (.var p_6.fst) fun ld =>
            .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool (by decide),
                    args := (.var p_5.fst, .var ld, ()) } fun p_7 =>
            .jnz (.var p_7.fst)
              (.let_ { sig := [i32], code := .zext 32 64, args := (.var rsn, ()) } fun p_8 =>
               .let_ { sig := [i64, i64], code := .add i64,
                       args := (.var p_8.fst, .imm 2, ()) } fun p_9 =>
               .let_ { sig := [i64, i64], code := .mul i64,
                       args := (.var p_9.fst, .imm 4, ()) } fun p_10 =>
               .let_ { sig := [i64, i64], code := .add i64,
                       args := (.var h.arena, .var p_10.fst, ()) } fun p_11 =>
               .load i32 (.var p_11.fst) fun ld =>
               .group (sig := [[]]) (fun _Js_4 => .cons (fun _ =>
                 .jump Js.fst ()) .nil) fun Js =>
               .let_ { sig := [i32, i32], code := .cmp .uge i32 .bool (by decide),
                       args := (.var ld, .imm 3, ()) } fun p_12 =>
               .jnz (.var p_12.fst)
                 (.let_ { sig := [i32], code := .zext 32 64, args := (.var rsn, ()) } fun p_13 =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var p_13.fst, .imm 3, ()) } fun p_14 =>
                  .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p_15 =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var p_14.fst, .var p_15.fst, ()) } fun p_16 =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var hp, .imm 48, ()) } fun p_17 =>
                  .load i64 (.var p_17.fst) fun ld_1 =>
                  .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool (by decide),
                          args := (.var p_16.fst, .var ld_1, ()) } fun p_18 =>
                  .jnz (.var p_18.fst)
                    (.let_ { sig := [i64, i64], code := .add i64,
                             args := (.var hp, .imm 600, ()) } fun p_19 =>
                     .load i64 (.var p_19.fst) fun ld_2 =>
                     .let_ { sig := [i64, i64], code := .add i64,
                             args := (.var ld_2, .imm 1, ()) } fun p_20 =>
                     .let_ { sig := [i64, i64], code := .add i64,
                             args := (.var hp, .imm 600, ()) } fun p_21 =>
                     .store (.var p_20.fst) (.var p_21.fst)
                       (.group (sig := [[i32]]) (fun Js_4 => .cons (fun p_22 =>
                          .let_ { sig := [i32, i32], code := .cmp .ult i32 .bool (by decide),
                                  args := (.var p_22.fst, .var ld, ()) } fun p_23 =>
                          .jnz (.var p_23.fst)
                            (.let_ { sig := [i64, i64], code := .add i64,
                                     args := (.var hp, .imm 272, ()) } fun p_24 =>
                             .load i64 (.var p_24.fst) fun ld =>
                             .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool (by decide),
                                     args := (.var ld, .var lim, ()) } fun p_25 =>
                             .jnz (.var p_25.fst)
                               (.let_ { sig := [i32], code := .zext 32 64,
                                        args := (.var rsn, ()) } fun p =>
                                .let_ { sig := [i64, i64], code := .add i64,
                                        args := (.var p.fst, .imm 3, ()) } fun p =>
                                .let_ { sig := [i32], code := .zext 32 64,
                                        args := (.var p_22.fst, ()) } fun p_26 =>
                                .let_ { sig := [i64, i64], code := .add i64,
                                        args := (.var p.fst, .var p_26.fst, ()) } fun p =>
                                .let_ { sig := [i64, i64], code := .mul i64,
                                        args := (.var p.fst, .imm 4, ()) } fun p =>
                                .let_ { sig := [i64, i64], code := .add i64,
                                        args := (.var h.arena, .var p.fst, ()) } fun p =>
                                .load i32 (.var p.fst) fun ld =>
                                .let_ { sig := [i32, i32], code := .lshr i32,
                                        args := (.var ld, .imm 1, ()) } fun p =>
                                .group (sig := [[]]) (fun _Js => .cons (fun _ =>
                                  .let_ { sig := [i32, i32], code := .add i32,
                                          args := (.var p_22.fst, .imm 1, ()) } fun p =>
                                  .jump Js_4.fst (.var p.fst, ())) .nil) fun Js =>
                                .let_ { sig := [i32], code := .zext 32 64,
                                        args := (.var p.fst, ()) } fun p_27 =>
                                .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                                        args := (.var p_27.fst, .var h.cur_vars, ()) } fun p_28 =>
                                .jnz (.var p_28.fst)
                                  (.let_ { sig := [i32], code := .zext 32 64,
                                           args := (.var p.fst, ()) } fun p_29 =>
                                   .let_ { sig := [i64, i64], code := .mul i64,
                                           args := (.var p_29.fst, .imm 4, ()) } fun p_30 =>
                                   .let_ { sig := [i64, i64], code := .add i64,
                                           args := (.var h.level, .var p_30.fst, ()) } fun p_31 =>
                                   .load i32 (.var p_31.fst) fun ld =>
                                   .let_ { sig := [i32, i32],
                                           code := .cmp .ugt i32 .bool (by decide),
                                           args := (.var ld, .imm 0, ()) } fun p_32 =>
                                   .jnz (.var p_32.fst)
                                     (.let_ { sig := [i32], code := .zext 32 64,
                                              args := (.var p.fst, ()) } fun p_33 =>
                                      .let_ { sig := [i64, i64], code := .add i64,
                                              args := (.var h.mark, .var p_33.fst, ()) } fun p_34 =>
                                      .load i8 (.var p_34.fst) fun ld =>
                                      .let_ { sig := [i32], code := .trunc 32 8,
                                              args := (.imm 0, ()) } fun p_35 =>
                                      .let_ { sig := [i8], code := .zext 8 32,
                                              args := (.var ld, ()) } fun p_36 =>
                                      .let_ { sig := [i8], code := .zext 8 32,
                                              args := (.var p_35.fst, ()) } fun p_37 =>
                                      .let_ { sig := [i32, i32],
                                              code := .cmp .eq i32 .bool (by decide),
                                              args := (.var p_36.fst,
                                                       .var p_37.fst, ()) } fun p_38 =>
                                      .jnz (.var p_38.fst)
                                        (.let_ { sig := [i64, i64], code := .add i64,
                                                 args := (.var hp, .imm 272, ()) } fun p_39 =>
                                         .load i64 (.var p_39.fst) fun ld =>
                                         .let_ { sig := [i64, i64],
                                                 code := .cmp .ult i64 .bool (by decide),
                                                 args := (.var ld,
                                                          .var h.cur_vars, ()) } fun p_40 =>
                                         .jnz (.var p_40.fst)
                                           (.let_ { sig := [i32], code := .zext 32 64,
                                                    args := (.var p.fst, ()) } fun p_41 =>
                                            .let_ { sig := [i64, i64], code := .add i64,
                                                    args := (.var h.mark,
                                                             .var p_41.fst, ()) } fun p_42 =>
                                            .let_ { sig := [i32], code := .trunc 32 8,
                                                    args := (.imm 1, ()) } fun p_43 =>
                                            .store (.var p_43.fst) (.var p_42.fst)
                                              (.let_ { sig := [i64, i64], code := .add i64,
                                                       args := (.var hp, .imm 272, ()) } fun p_44 =>
                                               .load i64 (.var p_44.fst) fun ld =>
                                               .let_ { sig := [i64, i64], code := .mul i64,
                                                       args := (.var ld, .imm 4, ()) } fun p_45 =>
                                               .let_ { sig := [i64, i64], code := .add i64,
                                                       args := (.var h.work_stk1,
                                                                .var p_45.fst, ()) } fun p_46 =>
                                               .store (.var p.fst) (.var p_46.fst)
                                                 (.let_ { sig := [i64, i64], code := .add i64,
                                                          args := (.var hp, .imm 272, ()) } fun p =>
                                                  .load i64 (.var p.fst) fun ld =>
                                                  .let_ { sig := [i64, i64], code := .add i64,
                                                          args := (.var ld, .imm 1, ()) } fun p =>
                                                  .let_ { sig := [i64, i64], code := .add i64,
                                                          args := (.var hp,
                                                                   .imm 272, ()) } fun p_47 =>
                                                  .store (.var p.fst) (.var p_47.fst)
                                                    (.jump Js.fst ()))))
                                           (.jump Js.fst ()))
                                        (.jump Js.fst ()))
                                     (.jump Js.fst ()))
                                  (.jump Js.fst ()))
                               (.jump Js.fst ()))
                            (.jump Js.fst ())) .nil)
                         fun Js => .jump Js.fst (.imm 0, ())))
                    (.jump Js.fst ()))
                 (.jump Js.fst ()))
              (.jump Js.fst ()))
           (.jump Js.fst ())) .nil) fun Js_3 =>
       .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
               args := (.var rsn, .imm 4294967295, ()) } fun p_2 =>
       .jnz (.var p_2.fst)
         (.let_ { sig := [i32, i32], code := .and i32,
                  args := (.var rsn, .imm 2147483648, ()) } fun p_3 =>
          .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                  args := (.var p_3.fst, .imm 0, ()) } fun p_4 =>
          .jnz (.var p_4.fst)
            (.let_ { sig := [i32, i32], code := .and i32,
                     args := (.var rsn, .imm 2147483647, ()) } fun p =>
             .let_ { sig := [i32, i32], code := .lshr i32,
                     args := (.var p.fst, .imm 1, ()) } fun p =>
             .group (sig := [[]]) (fun _Js_4 => .cons (fun _ =>
               .jump (Js_inc, ()).fst ()) .nil) fun Js =>
             .let_ { sig := [i32], code := .zext 32 64, args := (.var p.fst, ()) } fun p_5 =>
             .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                     args := (.var p_5.fst, .var h.cur_vars, ()) } fun p_6 =>
             .jnz (.var p_6.fst)
               (.let_ { sig := [i32], code := .zext 32 64, args := (.var p.fst, ()) } fun p_7 =>
                .let_ { sig := [i64, i64], code := .mul i64,
                        args := (.var p_7.fst, .imm 4, ()) } fun p_8 =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var h.level, .var p_8.fst, ()) } fun p_9 =>
                .load i32 (.var p_9.fst) fun ld =>
                .let_ { sig := [i32, i32], code := .cmp .ugt i32 .bool (by decide),
                        args := (.var ld, .imm 0, ()) } fun p_10 =>
                .jnz (.var p_10.fst)
                  (.let_ { sig := [i32], code := .zext 32 64, args := (.var p.fst, ()) } fun p_11 =>
                   .let_ { sig := [i64, i64], code := .add i64,
                           args := (.var h.mark, .var p_11.fst, ()) } fun p_12 =>
                   .load i8 (.var p_12.fst) fun ld =>
                   .let_ { sig := [i32], code := .trunc 32 8, args := (.imm 0, ()) } fun p_13 =>
                   .let_ { sig := [i8], code := .zext 8 32, args := (.var ld, ()) } fun p_14 =>
                   .let_ { sig := [i8], code := .zext 8 32,
                           args := (.var p_13.fst, ()) } fun p_15 =>
                   .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool (by decide),
                           args := (.var p_14.fst, .var p_15.fst, ()) } fun p_16 =>
                   .jnz (.var p_16.fst)
                     (.let_ { sig := [i64, i64], code := .add i64,
                              args := (.var hp, .imm 272, ()) } fun p_17 =>
                      .load i64 (.var p_17.fst) fun ld =>
                      .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                              args := (.var ld, .var h.cur_vars, ()) } fun p_18 =>
                      .jnz (.var p_18.fst)
                        (.let_ { sig := [i32], code := .zext 32 64,
                                 args := (.var p.fst, ()) } fun p_19 =>
                         .let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var h.mark, .var p_19.fst, ()) } fun p_20 =>
                         .let_ { sig := [i32], code := .trunc 32 8,
                                 args := (.imm 1, ()) } fun p_21 =>
                         .store (.var p_21.fst) (.var p_20.fst)
                           (.let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var hp, .imm 272, ()) } fun p_22 =>
                            .load i64 (.var p_22.fst) fun ld =>
                            .let_ { sig := [i64, i64], code := .mul i64,
                                    args := (.var ld, .imm 4, ()) } fun p_23 =>
                            .let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var h.work_stk1, .var p_23.fst, ()) } fun p_24 =>
                            .store (.var p.fst) (.var p_24.fst)
                              (.let_ { sig := [i64, i64], code := .add i64,
                                       args := (.var hp, .imm 272, ()) } fun p =>
                               .load i64 (.var p.fst) fun ld =>
                               .let_ { sig := [i64, i64], code := .add i64,
                                       args := (.var ld, .imm 1, ()) } fun p =>
                               .let_ { sig := [i64, i64], code := .add i64,
                                       args := (.var hp, .imm 272, ()) } fun p_25 =>
                               .store (.var p.fst) (.var p_25.fst)
                                 (.jump Js.fst ()))))
                        (.jump Js.fst ()))
                     (.jump Js.fst ()))
                  (.jump Js.fst ()))
               (.jump Js.fst ()))
            (.jump Js_3.fst ()))
         (.jump Js_3.fst ())) m1 := by
  have hac_lt := hl0.arena_cap_lt
  have har_len := hl0.arena_len_arr
  have hal_le := hl0.arena_len_le
  have har_lt : arrs.arena.length < 2 ^ 62 := by
    rw [har_len]; have : dimacsBound = 2 ^ 28 := rfl; omega
  have hal1 : h1.arena_len = h.arena_len := congrArg BumpCoreHdrExceptMcl.arena_len hfr1.core
  refine wp_join_group (ts := []) (fun _ m_r => m_r = m1) ?_ ?_
  · intro _ _ m_r hm_r
    subst m_r
    rw [Blocks.get_here]; dsimp only
    refine wp_join_group (ts := [])
      (fun _ m2 => ∃ (h2 : FullHdr) (mrk2 : List (BitVec 8)) (ws2 : List (BitVec 32)),
        BumpHdrFrame h h2 ∧ mrk2.length = h.max_vars.toNat ∧
        ws2.length = 2 * h.max_vars.toNat ∧ BumpMarksCov h2 mrk2 ws2 ∧
        (Eq (h2.At hp) ⋆ array (t := i32) h.arena arrs.arena ⋆
          array (t := i32) h.level arrs.level ⋆ array (t := i8) h.mark mrk2 ⋆
          array (t := i32) h.work_stk1 ws2 ⋆ Rem) m2) ?_ ?_
    · intro _ _ m2 ⟨h2, mrk2, ws2, hfr2, hmrk2, hws2, hcov2, hm2⟩
      rw [Blocks.get_here]; simp only [wp]
      exact hJs h2 mrk2 ws2 m2 hfr2 hmrk2 hws2 hcov2 hm2
    · intro Js hJs_in
      have har_idx2 : (rsn.setWidth 64 + 3#64).toNat ≤ h1.arena_len.toNat →
          ((rsn.setWidth 64 + 2#64) * 4#64).toNat / 4 < arrs.arena.length := by
        intro hle; rw [hal1] at hle
        have : dimacsBound = 2 ^ 28 := rfl
        bv_alg
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_join_group (ts := [])
              (fun _ m2 => ∃ (h2 : FullHdr) (mrk2 : List (BitVec 8)) (ws2 : List (BitVec 32)),
                BumpHdrFrame h h2 ∧ mrk2.length = h.max_vars.toNat ∧
                ws2.length = 2 * h.max_vars.toNat ∧ BumpMarksCov h2 mrk2 ws2 ∧
                (Eq (h2.At hp) ⋆ array (t := i32) h.arena arrs.arena ⋆
                  array (t := i32) h.level arrs.level ⋆ array (t := i8) h.mark mrk2 ⋆
                  array (t := i32) h.work_stk1 ws2 ⋆ Rem) m2) ?_ ?_
            · intro _ _ m2 ⟨h2, mrk2, ws2, hfr2, hmrk2, hws2, hcov2, hm2⟩
              rw [Blocks.get_here]; simp only [wp]
              exact hJs_in () m2 ⟨h2, mrk2, ws2, hfr2, hmrk2, hws2, hcov2, hm2⟩
            · intro Js_mid hJs_mid
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have har_r2 : rsn.toNat + 2 < arrs.arena.length := by
                      rw [har_len]; have := hal1; bv_alg
                    refine bump_analyzed_clause_loop_wp hl0
                      (BumpHdrFrame.trans hfr1
                        (bumpHdrFrame_set_search_ticks h1 (h1.search_ticks + 1#64)))
                      ?_ hmrk1 hws1' hcov1 (by framecalc)
                      (fun h2 mrk2 ws2 m2 hfr2 hmrk2 hws2 hcov2 hm2' =>
                        hJs_mid () m2 ⟨h2, mrk2, ws2, hfr2, hmrk2, hws2, hcov2, hm2'⟩)
                    rw [list_getElem_idx_eq arrs.arena (by bv_alg) _ har_r2]
                    have hle : (rsn.toNat + (3#64).toNat +
                        (arrs.arena[(rsn.toNat + (2#64).toNat) % 2 ^ 64 *
                          (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by bv_alg)).toNat) % 2 ^ 64 ≤
                        h1.arena_len.toNat := by assumption
                    rw [list_getElem_idx_eq arrs.arena (by bv_alg) _ har_r2] at hle
                    have := rsn.isLt; have := (arrs.arena[rsn.toNat + 2]'har_r2).isLt
                    have := hal1
                    bv_alg
                · ftactic => exact ⟨h1, mrk1, ws1', hfr1, hmrk1, hws1', hcov1, hm1⟩
                · ftactic => exact ⟨h1, mrk1, ws1', hfr1, hmrk1, hws1', hcov1, hm1⟩
        · ftactic => exact ⟨h1, mrk1, ws1', hfr1, hmrk1, hws1', hcov1, hm1⟩
        · ftactic => exact ⟨h1, mrk1, ws1', hfr1, hmrk1, hws1', hcov1, hm1⟩
  · intro Js_3 hJs_3
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_join_group (ts := [])
            (fun _ m2 => ∃ (h2 : FullHdr) (mrk2 : List (BitVec 8)) (ws2 : List (BitVec 32)),
              BumpHdrFrame h h2 ∧ mrk2.length = h.max_vars.toNat ∧
              ws2.length = 2 * h.max_vars.toNat ∧ BumpMarksCov h2 mrk2 ws2 ∧
              (Eq (h2.At hp) ⋆ array (t := i32) h.arena arrs.arena ⋆
                array (t := i32) h.level arrs.level ⋆ array (t := i8) h.mark mrk2 ⋆
                array (t := i32) h.work_stk1 ws2 ⋆ Rem) m2) ?_ ?_
          · intro _ _ m2 ⟨h2, mrk2, ws2, hfr2, hmrk2, hws2, hcov2, hm2⟩
            rw [Blocks.get_here]; simp only [wp]
            exact hJs h2 mrk2 ws2 m2 hfr2 hmrk2 hws2 hcov2 hm2
          · intro Js hJs_in
            have hm1' : (Eq (h1.At hp) ⋆ array (t := i32) h.level arrs.level ⋆
                array (t := i8) h.mark mrk1 ⋆ array (t := i32) h.work_stk1 ws1' ⋆
                (array (t := i32) h.arena arrs.arena ⋆ Rem)) m1 := by
              framecalc
            exact bump_analyzed_push_ov_wp hl0 hfr1 hmrk1 hws1' hcov1 hm1'
              (fun h2 mrk2 ws2 m2 hfr2 hmrk2 hws2 hcov2 hm2' =>
                hJs_in () m2 ⟨h2, mrk2, ws2, hfr2, hmrk2, hws2, hcov2, by framecalc⟩)
      · ftactic => rfl
      · ftactic => rfl

public theorem bump_analyzed_reason_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    {P : BitVec 64 → FullHdr → BumpArrs → (Mem 64 → Prop) → Prop}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {arrs : BumpArrs}
    {Js_out : Cont []} {R : Mem 64 → Prop} {m : Mem 64}
    (hBumpD : Γ.Has "kissat_bump_delay" (BumpTiersCallSpecW W2b [i64] [] P))
    (hRedD : Γ.Has "kissat_reduce_delay" (BumpTiersCallSpecW W2b [i64] [] P))
    (hl0 : BumpLengthsOk h arrs) (hm6 : M6Geom hp ext)
    (hcov0 : BumpMarksCov h arrs.mark arrs.work_stk1)
    (hP_upd : ∀ {h1 : FullHdr} {mrk1 : List (BitVec 8)} {ws1 : List (BitVec 32)},
      BumpHdrFrame h h1 → h1.min_clr_len.toNat ≤ h.cur_vars.toNat →
      mrk1.length = h.max_vars.toNat → ws1.length = 2 * h.max_vars.toNat →
      P hp h1 { arrs with mark := mrk1, work_stk1 := ws1 } R)
    (hm : (BumpMem hp h ext arrs ⋆ R) m)
    (hJs : ∀ (h1 : FullHdr) (ext1 : List (BitVec 64)) (arrs1 : BumpArrs)
      (R1 : Mem 64 → Prop) (m1 : Mem 64),
      BumpHdrFrame h h1 → M6Geom hp ext1 →
      (M6ExtInitOk ext → M6ExtInitOk ext1 ∧ W2b ext ext1) →
      BumpLengthsOk h1 arrs1 →
      arrs1.values = arrs.values → arrs1.flags = arrs.flags →
      arrs1.level = arrs.level → arrs1.reason = arrs.reason →
      arrs1.tmp_lits = arrs.tmp_lits → arrs1.arena = arrs.arena →
      BumpMarksCov h1 arrs1.mark arrs1.work_stk1 → P hp h1 arrs1 R1 →
      (BumpMem hp h1 ext1 arrs1 ⋆ R1) m1 →
      Js_out () m1) :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun _Js_1 => .cons (fun p =>
         .group (sig := [[i64]]) (fun Js_2 => .cons (fun p_1 =>
           .group (sig := [[]]) (fun _Js_3 => .cons (fun _ =>
             .group (sig := [[]]) (fun _Js_4 => .cons (fun _ =>
               .jump (Js_out, ()).fst ()) .nil) fun Js =>
             .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var hp, .imm 272, ()) } fun p =>
             .load i64 (.var p.fst) fun ld =>
             .let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool (by decide),
                     args := (.var ld, .var (h.min_clr_len * 10, ()).fst, ()) } fun p =>
             .jnz (.var p.fst)
               (.group (sig := [[]]) (fun Js_4 => .cons (fun _ =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var hp, .imm 272, ()) } fun p =>
                  .load i64 (.var p.fst) fun ld =>
                  .let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool (by decide),
                          args := (.var ld, .var h.min_clr_len, ()) } fun p =>
                  .jnz (.var p.fst)
                    (.let_ { sig := [i64, i64], code := .add i64,
                             args := (.var hp, .imm 272, ()) } fun p =>
                     .load i64 (.var p.fst) fun ld =>
                     .let_ { sig := [i64, i64], code := .sub i64,
                             args := (.var ld, .imm 1, ()) } fun p =>
                     .let_ { sig := [i64, i64], code := .add i64,
                             args := (.var hp, .imm 272, ()) } fun p_2 =>
                     .store (.var p.fst) (.var p_2.fst)
                       (.let_ { sig := [i64, i64], code := .add i64,
                                args := (.var hp, .imm 272, ()) } fun p =>
                        .load i64 (.var p.fst) fun ld =>
                        .let_ { sig := [i64, i64], code := .mul i64,
                                args := (.var ld, .imm 4, ()) } fun p =>
                        .let_ { sig := [i64, i64], code := .add i64,
                                args := (.var h.work_stk1, .var p.fst, ()) } fun p =>
                        .load i32 (.var p.fst) fun ld =>
                        .group (sig := [[]]) (fun _Js => .cons (fun _ =>
                          .jump Js_4.fst ()) .nil) fun Js_in =>
                        .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p =>
                        .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                                args := (.var p.fst, .var h.cur_vars, ()) } fun p =>
                        .jnz (.var p.fst)
                          (.let_ { sig := [i32], code := .zext 32 64,
                                   args := (.var ld, ()) } fun p =>
                           .let_ { sig := [i64, i64], code := .add i64,
                                   args := (.var h.mark, .var p.fst, ()) } fun p =>
                           .let_ { sig := [i32], code := .trunc 32 8,
                                   args := (.imm 0, ()) } fun p_3 =>
                           .store (.var p_3.fst) (.var p.fst) (.jump Js_in.fst ()))
                          (.jump Js_in.fst ())))
                    (.call (as := [i64, i64]) (bs := []) "kissat_bump_delay"
                       (.var hp, .imm 0, ()) fun _ => .jump Js.fst ())) .nil)
                  fun Js_in => .jump Js_in.fst ())
               (.call (as := [i64, i64]) (bs := []) "kissat_reduce_delay"
                  (.var hp, .imm 0, ()) fun _ => .jump Js.fst ())) .nil) fun Js_done =>
           .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                   args := (.var p_1.fst, .var p.fst, ()) } fun p_4 =>
           .jnz (.var p_4.fst)
             (.let_ { sig := [i64, i64], code := .add i64,
                      args := (.var hp, .imm 272, ()) } fun p_5 =>
              .load i64 (.var p_5.fst) fun ld =>
              .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool (by decide),
                      args := (.var ld, .var (h.min_clr_len * 10, ()).fst, ()) } fun p_6 =>
              .jnz (.var p_6.fst)
                (.let_ { sig := [i64, i64], code := .mul i64,
                         args := (.var p_1.fst, .imm 4, ()) } fun p_7 =>
                 .let_ { sig := [i64, i64], code := .add i64,
                         args := (.var h.tmp_lits, .var p_7.fst, ()) } fun p_8 =>
                 .load i32 (.var p_8.fst) fun ld =>
                 .let_ { sig := [i32, i32], code := .lshr i32,
                         args := (.var ld, .imm 1, ()) } fun p_9 =>
                 .group (sig := [[i32]]) (fun _Js_rsn => .cons (fun p_rsn =>
                    .group (sig := [[]]) (fun _Js_inc => .cons (fun _ =>
                      .let_ { sig := [i64, i64], code := .add i64,
                              args := (.var p_1.fst, .imm 1, ()) } fun p =>
                      .jump Js_2.fst (.var p.fst, ())) .nil) fun Js_inc =>
                    .group (sig := [[]]) (fun _Js_3 => .cons (fun _ =>
                      .group (sig := [[]]) (fun _Js_4 => .cons (fun _ =>
                        .jump Js_inc.fst ()) .nil) fun Js =>
                      .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                              args := (.var p_rsn.fst, .imm 4294967295, ()) } fun p_3 =>
                      .jnz (.var p_3.fst)
                        (.let_ { sig := [i32], code := .zext 32 64,
                                 args := (.var p_rsn.fst, ()) } fun p_4 =>
                         .let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var p_4.fst, .imm 3, ()) } fun p_5 =>
                         .let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var hp, .imm 48, ()) } fun p_6 =>
                         .load i64 (.var p_6.fst) fun ld =>
                         .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool (by decide),
                                 args := (.var p_5.fst, .var ld, ()) } fun p_7 =>
                         .jnz (.var p_7.fst)
                           (.let_ { sig := [i32], code := .zext 32 64,
                                    args := (.var p_rsn.fst, ()) } fun p_8 =>
                            .let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var p_8.fst, .imm 2, ()) } fun p_9 =>
                            .let_ { sig := [i64, i64], code := .mul i64,
                                    args := (.var p_9.fst, .imm 4, ()) } fun p_10 =>
                            .let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var h.arena, .var p_10.fst, ()) } fun p_11 =>
                            .load i32 (.var p_11.fst) fun ld =>
                            .group (sig := [[]]) (fun _Js_4 => .cons (fun _ =>
                              .jump Js.fst ()) .nil) fun Js =>
                            .let_ { sig := [i32, i32], code := .cmp .uge i32 .bool (by decide),
                                    args := (.var ld, .imm 3, ()) } fun p_12 =>
                            .jnz (.var p_12.fst)
                              (.let_ { sig := [i32], code := .zext 32 64,
                                       args := (.var p_rsn.fst, ()) } fun p_13 =>
                               .let_ { sig := [i64, i64], code := .add i64,
                                       args := (.var p_13.fst, .imm 3, ()) } fun p_14 =>
                               .let_ { sig := [i32], code := .zext 32 64,
                                       args := (.var ld, ()) } fun p_15 =>
                               .let_ { sig := [i64, i64], code := .add i64,
                                       args := (.var p_14.fst, .var p_15.fst, ()) } fun p_16 =>
                               .let_ { sig := [i64, i64], code := .add i64,
                                       args := (.var hp, .imm 48, ()) } fun p_17 =>
                               .load i64 (.var p_17.fst) fun ld_1 =>
                               .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool (by decide),
                                       args := (.var p_16.fst, .var ld_1, ()) } fun p_18 =>
                               .jnz (.var p_18.fst)
                                 (.let_ { sig := [i64, i64], code := .add i64,
                                          args := (.var hp, .imm 600, ()) } fun p_19 =>
                                  .load i64 (.var p_19.fst) fun ld_2 =>
                                  .let_ { sig := [i64, i64], code := .add i64,
                                          args := (.var ld_2, .imm 1, ()) } fun p_20 =>
                                  .let_ { sig := [i64, i64], code := .add i64,
                                          args := (.var hp, .imm 600, ()) } fun p_21 =>
                                  .store (.var p_20.fst) (.var p_21.fst)
                                    (bumpClauseLoopStmt hp (h.min_clr_len * 10, ()).fst h
                                      p_rsn.fst ld Js.fst))
                                 (.jump Js.fst ()))
                              (.jump Js.fst ()))
                           (.jump Js.fst ()))
                        (.jump Js.fst ())) .nil) fun Js_3 =>
                    .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                            args := (.var p_rsn.fst, .imm 4294967295, ()) } fun p_2 =>
                    .jnz (.var p_2.fst)
                      (.let_ { sig := [i32, i32], code := .and i32,
                               args := (.var p_rsn.fst, .imm 2147483648, ()) } fun p_3 =>
                       .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                               args := (.var p_3.fst, .imm 0, ()) } fun p_4 =>
                       .jnz (.var p_4.fst)
                         (.let_ { sig := [i32, i32], code := .and i32,
                                  args := (.var p_rsn.fst, .imm 2147483647, ()) } fun p =>
                          .let_ { sig := [i32, i32], code := .lshr i32,
                                  args := (.var p.fst, .imm 1, ()) } fun p =>
                          .group (sig := [[]]) (fun _Js_4 => .cons (fun _ =>
                            .jump Js_inc.fst ()) .nil) fun Js =>
                          .let_ { sig := [i32], code := .zext 32 64,
                                  args := (.var p.fst, ()) } fun p_5 =>
                          .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                                  args := (.var p_5.fst, .var h.cur_vars, ()) } fun p_6 =>
                          .jnz (.var p_6.fst)
                            (.let_ { sig := [i32], code := .zext 32 64,
                                     args := (.var p.fst, ()) } fun p_7 =>
                             .let_ { sig := [i64, i64], code := .mul i64,
                                     args := (.var p_7.fst, .imm 4, ()) } fun p_8 =>
                             .let_ { sig := [i64, i64], code := .add i64,
                                     args := (.var h.level, .var p_8.fst, ()) } fun p_9 =>
                             .load i32 (.var p_9.fst) fun ld =>
                             .let_ { sig := [i32, i32], code := .cmp .ugt i32 .bool (by decide),
                                     args := (.var ld, .imm 0, ()) } fun p_10 =>
                             .jnz (.var p_10.fst)
                               (.let_ { sig := [i32], code := .zext 32 64,
                                        args := (.var p.fst, ()) } fun p_11 =>
                                .let_ { sig := [i64, i64], code := .add i64,
                                        args := (.var h.mark, .var p_11.fst, ()) } fun p_12 =>
                                .load i8 (.var p_12.fst) fun ld =>
                                .let_ { sig := [i32], code := .trunc 32 8,
                                        args := (.imm 0, ()) } fun p_13 =>
                                .let_ { sig := [i8], code := .zext 8 32,
                                        args := (.var ld, ()) } fun p_14 =>
                                .let_ { sig := [i8], code := .zext 8 32,
                                        args := (.var p_13.fst, ()) } fun p_15 =>
                                .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool (by decide),
                                        args := (.var p_14.fst, .var p_15.fst, ()) } fun p_16 =>
                                .jnz (.var p_16.fst)
                                  (.let_ { sig := [i64, i64], code := .add i64,
                                           args := (.var hp, .imm 272, ()) } fun p_17 =>
                                   .load i64 (.var p_17.fst) fun ld =>
                                   .let_ { sig := [i64, i64],
                                           code := .cmp .ult i64 .bool (by decide),
                                           args := (.var ld, .var h.cur_vars, ()) } fun p_18 =>
                                   .jnz (.var p_18.fst)
                                     (.let_ { sig := [i32], code := .zext 32 64,
                                              args := (.var p.fst, ()) } fun p_19 =>
                                      .let_ { sig := [i64, i64], code := .add i64,
                                              args := (.var h.mark, .var p_19.fst, ()) } fun p_20 =>
                                      .let_ { sig := [i32], code := .trunc 32 8,
                                              args := (.imm 1, ()) } fun p_21 =>
                                      .store (.var p_21.fst) (.var p_20.fst)
                                        (.let_ { sig := [i64, i64], code := .add i64,
                                                 args := (.var hp, .imm 272, ()) } fun p_22 =>
                                         .load i64 (.var p_22.fst) fun ld =>
                                         .let_ { sig := [i64, i64], code := .mul i64,
                                                 args := (.var ld, .imm 4, ()) } fun p_23 =>
                                         .let_ { sig := [i64, i64], code := .add i64,
                                                 args := (.var h.work_stk1,
                                                          .var p_23.fst, ()) } fun p_24 =>
                                         .store (.var p.fst) (.var p_24.fst)
                                           (.let_ { sig := [i64, i64], code := .add i64,
                                                    args := (.var hp, .imm 272, ()) } fun p =>
                                            .load i64 (.var p.fst) fun ld =>
                                            .let_ { sig := [i64, i64], code := .add i64,
                                                    args := (.var ld, .imm 1, ()) } fun p =>
                                            .let_ { sig := [i64, i64], code := .add i64,
                                                    args := (.var hp, .imm 272, ()) } fun p_25 =>
                                            .store (.var p.fst) (.var p_25.fst)
                                              (.jump Js.fst ()))))
                                     (.jump Js.fst ()))
                                  (.jump Js.fst ()))
                               (.jump Js.fst ()))
                            (.jump Js.fst ()))
                         (.jump Js_3.fst ()))
                      (.jump Js_3.fst ())) .nil) fun Js =>
                 .let_ { sig := [i32], code := .zext 32 64, args := (.var p_9.fst, ()) } fun p_2 =>
                 .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                         args := (.var p_2.fst, .var h.cur_vars, ()) } fun p_3 =>
                 .jnz (.var p_3.fst)
                   (.let_ { sig := [i32], code := .zext 32 64, args := (.var p_9.fst, ()) } fun p =>
                    .let_ { sig := [i64, i64], code := .mul i64,
                            args := (.var p.fst, .imm 4, ()) } fun p =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var h.reason, .var p.fst, ()) } fun p =>
                    .load i32 (.var p.fst) fun ld =>
                    .jump Js.fst (.var ld, ()))
                   (.jump Js.fst (.imm 4294967295, ())))
                (.jump Js_done.fst ()))
             (.jump Js_done.fst ())) .nil)
           fun Js => .jump Js.fst (.imm 0, ())) .nil) fun Js =>
       .let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool (by decide),
               args := (.var h.tmp_len, .var h.cur_vars, ()) } fun p =>
       .jnz (.var p.fst)
         (.jump Js.fst (.var h.cur_vars, ()))
         (.jump Js.fst (.var h.tmp_len, ()))) m := by
  have hmv29 : h.max_vars.toNat < 2 ^ 29 := hl0.max_vars_lt
  have hcv_le := hl0.cur_vars_le
  have htl_lt : arrs.tmp_lits.length < 2 ^ 62 := by rw [hl0.tmp_lits_len]; omega
  have hrs_lt : arrs.reason.length < 2 ^ 62 := by rw [hl0.reason_len]; omega
  have hm_open :=
    phase1Rem_open hp h h ext arrs arrs.mark arrs.work_stk1 (BumpHdrFrame.refl h) R m hm
  clear hm
  refine wp_join_group (ts := [i64])
    (fun (tlen, ()) m0 => tlen.toNat ≤ h.cur_vars.toNat ∧ m0 = m) ?_ ?_
  · intro _ (tlen, ()) m0 ⟨htlen_le, hm0⟩
    subst hm0
    rw [Blocks.get_here]; dsimp only
    refine wp_loop_inv (ts := [i64])
      (fun (i, ()) m1 => ∃ (h1 : FullHdr) (mrk1 : List (BitVec 8)) (ws1 : List (BitVec 32)),
        BumpHdrFrame h h1 ∧ mrk1.length = h.max_vars.toNat ∧
        ws1.length = 2 * h.max_vars.toNat ∧ BumpMarksCov h1 mrk1 ws1 ∧
        i.toNat ≤ tlen.toNat ∧
        (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
          array (t := i8) h.mark mrk1 ⋆ array (t := i32) h.work_stk1 ws1 ⋆
          array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
          array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.arena arrs.arena ⋆
          Phase1Rem h arrs R) m1)
      (fun (i, ()) _ => tlen.toNat - i.toNat)
      (fun Ji hJi => by
        sym =>
          fsteps_nogrp
          ftactic =>
            exact ⟨h, arrs.mark, arrs.work_stk1, BumpHdrFrame.refl h, hl0.mark_len,
              hl0.work_stk1_len, hcov0, Nat.zero_le _, hm_open⟩)
      (fun Ji (i, ()) m1 ⟨h1, mrk1, ws1, hfr1, hmrk1, hws1, hcov1, hi_le, hm1⟩ ihi => ?_)
    rw [Blocks.get_here]; dsimp only
    refine wp_join_group (ts := [])
      (fun _ m1' => ∃ (h1' : FullHdr) (mrk1' : List (BitVec 8)) (ws1' : List (BitVec 32)),
        BumpHdrFrame h h1' ∧ mrk1'.length = h.max_vars.toNat ∧
        ws1'.length = 2 * h.max_vars.toNat ∧ BumpMarksCov h1' mrk1' ws1' ∧
        (Eq (h1'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
          array (t := i8) h.mark mrk1' ⋆ array (t := i32) h.work_stk1 ws1' ⋆
          array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
          array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.arena arrs.arena ⋆
          Phase1Rem h arrs R) m1') ?_ ?_
    · intro _ _ m1' ⟨h1', mrk1', ws1', hfr1', hmrk1', hws1', hcov1', hm1'⟩
      rw [Blocks.get_here]
      exact bump_analyzed_unwind_wp hBumpD hRedD hl0 hfr1' hm6 hmrk1' hws1' hcov1'
        (fun hfr_k hmcl_k hmrk_k => hP_upd hfr_k hmcl_k hmrk_k hws1') hm1'
        (fun h2 ext2 arrs2 R2 m2 hfr2 hm62 hext2 hl2 hva hfl hlv hrs htp har hcov2 hP2 hm2 =>
          hJs h2 ext2 arrs2 R2 m2 hfr2 hm62 hext2 hl2 hva hfl hlv hrs htp har hcov2 hP2 hm2)
    · intro Js_done hJs_done
      have htl_idx : i.toNat < tlen.toNat → (i * 4#64).toNat / 4 < arrs.tmp_lits.length := by
        intro hi; rw [hl0.tmp_lits_len]; bv_alg
      sym =>
        fsteps_nogrp
        · ftactic =>
            let uv := (arrs.tmp_lits[(i * 4#64).toNat / 4]'(by
              apply htl_idx; bv_alg)) >>> 1#32
            refine wp_join_group (ts := [i32])
              (fun _ m_r => m_r = m1) ?_ ?_
            · intro _ (rsn, ()) m_r hm_r
              subst m_r
              rw [Blocks.get_here]
              refine wp_join_group (ts := [])
                (fun _ m2 => ∃ (h2 : FullHdr) (mrk2 : List (BitVec 8)) (ws2 : List (BitVec 32)),
                  BumpHdrFrame h h2 ∧ mrk2.length = h.max_vars.toNat ∧
                  ws2.length = 2 * h.max_vars.toNat ∧ BumpMarksCov h2 mrk2 ws2 ∧
                  (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
                    array (t := i8) h.mark mrk2 ⋆ array (t := i32) h.work_stk1 ws2 ⋆
                    array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
                    array (t := i32) h.tmp_lits arrs.tmp_lits ⋆
                    array (t := i32) h.arena arrs.arena ⋆ Phase1Rem h arrs R) m2) ?_ ?_
              · intro _ _ m2 ⟨h2, mrk2, ws2, hfr2, hmrk2, hws2, hcov2, hm2⟩
                rw [Blocks.get_here]
                have hi_lt : i.toNat < tlen.toNat := by bv_alg
                sym =>
                  fsteps_nogrp
                  · ftactic => bv_alg
                  · ftactic =>
                      exact ⟨h2, mrk2, ws2, hfr2, hmrk2, hws2, hcov2, by bv_alg, hm2⟩
              · intro Js_inc hJs_inc
                have hm1' : (Eq (h1.At hp) ⋆ array (t := i32) h.arena arrs.arena ⋆
                    array (t := i32) h.level arrs.level ⋆ array (t := i8) h.mark mrk1 ⋆
                    array (t := i32) h.work_stk1 ws1 ⋆
                    (array64 (hp - 2304#64) ext ⋆ array (t := i32) h.reason arrs.reason ⋆
                      array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ Phase1Rem h arrs R)) m1 := by
                  framecalc
                exact bump_analyzed_reason_step_wp hl0 hfr1 hmrk1 hws1 hcov1 hm1'
                  (fun h2 mrk2 ws2 m2 hfr2 hmrk2 hws2 hcov2 hm2' =>
                    hJs_inc () m2 ⟨h2, mrk2, ws2, hfr2, hmrk2, hws2, hcov2, by framecalc⟩)
            · intro Js_rsn hJs_rsn
              have huv_len : uv.toNat < h.cur_vars.toNat →
                  (uv.setWidth 64 * 4#64).toNat / 4 < arrs.reason.length := by
                intro huv; rw [hl0.reason_len]; bv_alg
              sym =>
                fsteps_nogrp
                · ftactic => rfl
                · ftactic => rfl
        · ftactic => exact ⟨h1, mrk1, ws1, hfr1, hmrk1, hws1, hcov1, hm1⟩
        · ftactic => exact ⟨h1, mrk1, ws1, hfr1, hmrk1, hws1, hcov1, hm1⟩
  · intro Js_1 hJs_1
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨Nat.le_refl _, rfl⟩
      · ftactic => exact ⟨by bv_alg, rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Bump
