/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_clause_lines
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_scan_candidates
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Factor.FilterHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.ScanHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# Verification of `kissat_factor_scan_candidates` (`Proofs.Factor`)

FrameCalc V2 proof of `kissat_factor_scan_candidates_wp` against `factorScanCandidatesSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Src.Factor

private noncomputable abbrev eZextAdd {rs : List Ty} (base : Arg Val i64) (idx : Arg Val i32)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (Op.mk (.zext 32 64) (idx, ())) fun p =>
  Expr.let_ (Op.mk (.add i64) (base, Arg.var p.fst, ())) fun p => k p.fst

private noncomputable abbrev eZextMulAdd {rs : List Ty} (base : Arg Val i64) (idx : Arg Val i32)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (Op.mk (.zext 32 64) (idx, ())) fun p =>
  Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4#64, ())) fun p =>
  Expr.let_ (Op.mk (.add i64) (base, Arg.var p.fst, ())) fun p => k p.fst

private noncomputable abbrev eMulAdd {rs : List Ty} (base : Arg Val i64) (idx : Arg Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (Op.mk (.mul i64) (idx, Arg.imm 4#64, ())) fun p =>
  Expr.let_ (Op.mk (.add i64) (base, Arg.var p.fst, ())) fun p => k p.fst

private noncomputable abbrev eBit8Op {rs : List Ty} (op : OpCode [i32, i32] [i32])
    (v : Arg Val i8) (mask : BitVec 32) (k : Val i8 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm mask, ())) fun p =>
  Expr.let_ (Op.mk (.zext 8 32) (v, ())) fun p_1 =>
  Expr.let_ (Op.mk (.zext 8 32) (Arg.var p.fst, ())) fun p_2 =>
  Expr.let_ (Op.mk op (Arg.var p_1.fst, Arg.var p_2.fst, ())) fun p_3 =>
  Expr.let_ (Op.mk (.trunc 32 8) (Arg.var p_3.fst, ())) fun p_4 => k p_4.fst

private noncomputable abbrev eBit8Cmp {rs : List Ty} (op : CmpOp) (v : Arg Val i8)
    (mask : BitVec 32) (k : Val Ty.bool → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm mask, ())) fun p =>
  Expr.let_ (Op.mk (.zext 8 32) (v, ())) fun p_1 =>
  Expr.let_ (Op.mk (.zext 8 32) (Arg.var p.fst, ())) fun p =>
  Expr.let_ (Op.mk (.and i32) (Arg.var p_1.fst, Arg.var p.fst, ())) fun p =>
  Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0#32, ())) fun p_2 =>
  Expr.let_ (Op.mk (.zext 8 32) (Arg.var p_2.fst, ())) fun p_3 =>
  Expr.let_ (Op.mk (.cmp op i32 .bool) (Arg.var p.fst, Arg.var p_3.fst, ())) fun p => k p.fst

private noncomputable def SM (hp ant' : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (lm : List (BitVec 8)) (ar ws ws1 ws2 : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq ((h.set_ant_sz ant').At hp) ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.flags vs.flags ⋆
    array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.repr vs.repr ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
    array (t := i32) h.wsort ws ⋆ array (t := i32) h.work_stk1 ws1 ⋆
    array (t := i32) h.work_stk2 ws2 ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R) m

private theorem sm_of_scanMem {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ScanMem hp h vs.values vs.lit_mark vs.flags vs.watch_vec vs.repr vs.arena
      vs.watch_stk vs.wsort vs.work_stk1 vs.work_stk2 vs.scratch_buf R m) :
    SM hp h.ant_sz h vs vs.lit_mark vs.arena vs.wsort vs.work_stk1 vs.work_stk2 R m := by
  cases h; exact hm

private theorem sm_to_scanMem {hp ant' : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar ws ws1 ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : SM hp ant' h vs vs.lit_mark ar ws ws1 ws2 R m) :
    ScanMem hp (h.set_ant_sz ant') vs.values vs.lit_mark vs.flags vs.watch_vec vs.repr
      ar vs.watch_stk ws ws1 ws2 vs.scratch_buf R m := by
  cases h; exact hm

private noncomputable def ScanCpMem (h : FullHdr) (ws ws1 : List (BitVec 32))
    (R_cp : Mem 64 → Prop) (mx : Mem 64) : Prop :=
  (array (t := i32) h.wsort ws ⋆ array (t := i32) h.work_stk1 ws1 ⋆ R_cp) mx

private noncomputable def ScanClMem (hp ant' : BitVec 64) (h : FullHdr)
    (ar ws2 : List (BitVec 32)) (R_cl : Mem 64 → Prop) (mx : Mem 64) : Prop :=
  (Eq ((h.set_ant_sz ant').At hp) ⋆ array (t := i32) h.arena ar ⋆
    array (t := i32) h.work_stk2 ws2 ⋆ R_cl) mx

private noncomputable def ScanBinMem (h : FullHdr) (vs : ArrVals)
    (ws ws1 : List (BitVec 32)) (R_bn : Mem 64 → Prop) (mx : Mem 64) : Prop :=
  (array (t := i8) h.lit_mark vs.lit_mark ⋆ array (t := i32) h.flags vs.flags ⋆
    array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort ws ⋆
    array (t := i32) h.work_stk1 ws1 ⋆ R_bn) mx

private noncomputable def ScanBinInv2 (init_lits : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R_bn : Mem 64 → Prop) (nc' : BitVec 32) (m'' : Mem 64) : Prop :=
  ∃ ws'' ws1'',
    ScanCandsOk h init_lits nc'.toNat ws1'' ∧ ws''.length = 2 * h.max_vars.toNat ∧
    ScanBinMem h vs ws'' ws1'' R_bn m''

private noncomputable def ScanMarkMem (h : FullHdr) (vs : ArrVals) (ar' : List (BitVec 32))
    (lm_x : List (BitVec 8)) (R_mk : Mem 64 → Prop) (mx : Mem 64) : Prop :=
  (array (t := i32) h.arena ar' ⋆ array (t := i8) h.lit_mark lm_x ⋆
    array (t := i32) h.repr vs.repr ⋆ R_mk) mx

private noncomputable def ScanMpPushMem (h : FullHdr) (fl : List (BitVec 32))
    (lm_x : List (BitVec 8)) (ar_x ws_x ws1_x ws2_x : List (BitVec 32))
    (R_mp : Mem 64 → Prop) (mx : Mem 64) : Prop :=
  (array (t := i8) h.lit_mark lm_x ⋆ array (t := i32) h.flags fl ⋆
    array (t := i32) h.arena ar_x ⋆ array (t := i32) h.wsort ws_x ⋆
    array (t := i32) h.work_stk1 ws1_x ⋆ array (t := i32) h.work_stk2 ws2_x ⋆ R_mp) mx

private c0_subexpr_slice! scanHdrLoadsSlice from kissat_factor_scan_candidates_body at
  []
  cut [kCall at [to_call]]

private c0_subexpr! scanQiIterSub from kissat_factor_scan_candidates_body at
  [to_group, entry, body 0]

private c0_subexpr! scanQiAntTailSub from scanQiIterSub at
  [to_jnz, jnzT, to_group, body 0]

private c0_subexpr_slice! scanQiIterSlice from scanQiIterSub at
  []
  cut [kAntTail at [to_jnz, jnzT, to_group, body 0],
       kBin at [to_jnz, jnzT, to_group, entry, to_jnz, jnzT],
       kLarge at [to_jnz, jnzT, to_group, entry, to_jnz, jnzF]]

private c0_subexpr! scanQiBinSub from scanQiIterSub at
  [to_jnz, jnzT, to_group, entry, to_jnz, jnzT]

private c0_subexpr_slice! scanQiBinSlice from scanQiBinSub at
  []
  cut [kBinLoop at [to_group]]

private c0_subexpr! scanQiLargeSub from scanQiIterSub at
  [to_jnz, jnzT, to_group, entry, to_jnz, jnzF]

private c0_subexpr_slice! scanQiLargeHeadSlice from scanQiLargeSub at
  []
  cut [kMarkLoop at [to_group]]

private c0_subexpr! scanQiPostMarkSub from scanQiLargeSub at
  [to_group, body 0, entry]

private c0_subexpr_slice! scanQiPostMarkSlice from scanQiPostMarkSub at
  []
  cut [kMpLoop at [to_jnz, jnzT, to_jnz, jnzT, to_group]]

private c0_subexpr! scanMpRoot from kissat_factor_scan_candidates_body at
  [to_group, entry, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzF, to_group, body 0,
   entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0]
private c0_subexpr! scanMpClr4Sub from scanMpRoot at [to_jnz, jnzF]
private c0_subexpr! scanMpDjSub from scanMpRoot at [to_jnz, jnzT, to_jnz 4, jnzF, entry]
private c0_subexpr! scanMpPushSub from scanMpRoot at [to_jnz, jnzT, to_jnz 4, jnzF, body 0]
private c0_subexpr_slice! scanCandPushSub from scanMpPushSub at
  [entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, body 0, to_group, body 0]
  cut [onDone at [body 0, body 0]]

private noncomputable def scanCandPushBody (h : FullHdr) (maxLits : Val i64)
    (ncntd cand : Val i32) (onDone : Val i32 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  scanCandPushSub h.wsort h.work_stk1 maxLits ncntd cand onDone

private theorem scan_cand_push_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {init_lits maxLits : BitVec 64} {h : FullHdr} {R_cp : Mem 64 → Prop}
    {ws ws1 : List (BitVec 32)} {ncntd cand : BitVec 32}
    {mp : Mem 64} {onDone : Val i32 → Expr Val Cont [i32]}
    (hhb : FactorHdrBounds h) (hml : maxLits.toNat = 2 * h.max_vars.toNat)
    (hws_l : ws.length = 2 * h.max_vars.toNat)
    (hcands : ScanCandsOk h init_lits ncntd.toNat ws1)
    (hcand_cv : cand.toNat < 2 * h.cur_vars.toNat) (hule : cand.toNat ≤ init_lits.toNat)
    (hm_cp : (array (t := i32) h.wsort ws ⋆ array (t := i32) h.work_stk1 ws1 ⋆ R_cp) mp)
    (honDone : ∀ (nc' : BitVec 32) (ws' ws1' : List (BitVec 32)) (m' : Mem 64),
      ScanCandsOk h init_lits nc'.toNat ws1' → ws'.length = 2 * h.max_vars.toNat →
      (array (t := i32) h.wsort ws' ⋆ array (t := i32) h.work_stk1 ws1' ⋆ R_cp) m' →
      wp Γ Q X (onDone nc') m')
    (e : Expr Val Cont [i32]) (he : e = scanCandPushBody h maxLits ncntd cand onDone) :
    wp Γ Q X e mp := by
  subst he
  unfold scanCandPushBody
  have hmv_lt := hhb.max_vars_lt; have hcv_le := hhb.cur_vars_le
  unfold dimacsBound at hmv_lt
  have hcand_mv : cand.toNat < 2 * h.max_vars.toNat := by omega
  apply wp_join_state1 (id : Val i32 → _) (fun nc' m2 => ∃ ws1',
    ScanCandsOk h init_lits nc'.toNat ws1' ∧ ScanCpMem h ws ws1' R_cp m2) ?_ ?_
  · intro _ nc' m2 ⟨ws1', hc', hm2⟩
    unfold ScanCpMem at hm2
    dsimp only [id_eq, Blocks.get] at hm2 ⊢
    apply wp_join0 (fun m3 => ∃ ws', ws'.length = 2 * h.max_vars.toNat ∧
      ScanCpMem h ws' ws1' R_cp m3) ?_ ?_
    · intro _ m3 ⟨ws', hws', hm3⟩
      dsimp only [Blocks.get]
      exact honDone nc' ws' ws1' m3 hc' hws' hm3
    · intro _ _; sym =>
        fsteps_nogrp
        · ftactic =>
            refine ⟨ws.set cand.toNat (ws[cand.toNat]'(by rw [hws_l]; exact hcand_mv) + 1#32),
              by simp [hws_l], by unfold ScanCpMem; framecalc⟩
        · ftactic => exact ⟨ws, hws_l, hm2⟩
  · intro _ _; sym =>
      fsteps_nogrp
      · ftactic =>
          apply wp_join_state1 (id : Val i32 → _) (fun nc' m2 => ∃ ws1',
            ScanCandsOk h init_lits nc'.toNat ws1' ∧ ScanCpMem h ws ws1' R_cp m2) ?_ ?_
          · intro _ nc' m2 h2
            dsimp only [id_eq, Blocks.get] at h2 ⊢; sym =>
              fsteps_nogrp
              · ftactic => exact h2
          · intro _ _; sym =>
              fsteps_nogrp
              · ftactic =>
                  have hnc_lt : ncntd.toNat < 2 * h.max_vars.toNat := by
                    have := hc; rw [← hml]; exact this
                  have hnc_sw : (BitVec.setWidth 64 ncntd).toNat = ncntd.toNat := by
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := ncntd.isLt; omega)]
                  have hnc_ws1 : (BitVec.setWidth 64 ncntd).toNat < ws1.length := by
                    rw [hnc_sw, hcands.2.1]; exact hnc_lt
                  have hpush := scanCandsOk_push hcands hnc_lt hule hcand_cv
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine ⟨ws1.set ncntd.toNat cand, ?_, by
                          rw [← hnc_sw]; unfold ScanCpMem; framecalc⟩
                        simpa [BitVec.toNat_add,
                          Nat.mod_eq_of_lt (by omega : ncntd.toNat + 1 < 2 ^ 32),
                          List.getElem?_eq_getElem (by rw [hcands.2.1]; omega)] using hpush
              · ftactic => exact ⟨ws1, hcands, hm_cp⟩
      · ftactic => exact ⟨ws1, hcands, hm_cp⟩

private def ScanCleanupInv (hp init_lits : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (st : Tup Val [i32, i32, i32, i64]) (m : Mem 64) : Prop :=
  ∃ ant' ar' ws' ws1' ws2',
    ScanArState h vs st.1.toNat ws2' ar' ∧
    ScanCandsOk h init_lits st.2.1.toNat ws1' ∧ ws'.length = 2 * h.max_vars.toNat ∧
    SM hp ant' h vs vs.lit_mark ar' ws' ws1' ws2' R m

private def ScanAntInv (hp init_lits : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (st : Tup Val [i32, i32, i64]) (m : Mem 64) : Prop :=
  ∃ ant' ar' ws' ws1' ws2',
    ScanArState h vs st.1.toNat ws2' ar' ∧
    ScanCandsOk h init_lits st.2.1.toNat ws1' ∧ ws'.length = 2 * h.max_vars.toNat ∧
    SM hp ant' h vs vs.lit_mark ar' ws' ws1' ws2' R m

private noncomputable def scanCleanupBody (hp : BitVec 64) (h : FullHdr)
    (nql ncntd : BitVec 32) : Expr Val Cont [i32] :=
  Expr.group (sig := [[]]) (fun _Js_ret => Blocks.cons (fun _ =>
      Expr.ret (Arg.var ncntd, ())) Blocks.nil) (fun Js_ret =>
    Expr.let_ (Op.mk (.zext 32 64) (Arg.var nql, ())) fun p_1 =>
    Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 768#64, ())) fun p_2 =>
    Expr.load i64 (Arg.var p_2.fst) fun ld =>
    Expr.let_ (Op.mk (.cmp .ule i64 .bool) (Arg.var p_1.fst, Arg.var ld, ())) fun p_3 =>
    Expr.jnz (Arg.var p_3.fst)
      (Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p_1 =>
        Expr.let_ (Op.mk (.cmp .ult i32 .bool) (Arg.var p_1.fst, Arg.var nql, ())) fun p_2 =>
        Expr.jnz (Arg.var p_2.fst)
          (eZextMulAdd (Arg.var h.work_stk2) (Arg.var p_1.fst) fun p =>
           Expr.load i32 (Arg.var p) fun ld =>
           eZextMulAdd (Arg.var h.arena) (Arg.var ld) fun p =>
           eZextMulAdd (Arg.var h.work_stk2) (Arg.var p_1.fst) fun p_5 =>
           Expr.load i32 (Arg.var p_5) fun ld =>
           eZextMulAdd (Arg.var h.arena) (Arg.var ld) fun p_8 =>
           Expr.load i32 (Arg.var p_8) fun ld =>
           Expr.let_ (Op.mk (.not i32) (Arg.imm 33554432#32, ())) fun p_9 =>
           Expr.let_ (Op.mk (.and i32) (Arg.var ld, Arg.var p_9.fst, ())) fun p_10 =>
           Expr.store (Arg.var p_10.fst) (Arg.var p)
             (Expr.let_ (Op.mk (.add i32) (Arg.var p_1.fst, Arg.imm 1#32, ())) fun p =>
              Expr.jump Js.fst (Arg.var p.fst, ())))
          (Expr.jump Js_ret.fst ())) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0#32, ())))
      (Expr.group (sig := [[i64]]) (fun _Js_brk => Blocks.cons (fun _ =>
          Expr.jump Js_ret.fst ()) Blocks.nil) (fun Js_brk =>
        Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p_cp =>
          Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 48#64, ())) fun p_2 =>
          Expr.load i64 (Arg.var p_2.fst) fun ld_al =>
          Expr.let_ (Op.mk (.cmp .ult i64 .bool) (Arg.var p_cp.fst, Arg.var ld_al, ()))
            fun p_3 =>
          Expr.jnz (Arg.var p_3.fst)
            (eMulAdd (Arg.var h.arena) (Arg.var p_cp.fst) fun p =>
             eMulAdd (Arg.var h.arena) (Arg.var p_cp.fst) fun p_5 =>
             Expr.load i32 (Arg.var p_5) fun ld =>
             Expr.let_ (Op.mk (.not i32) (Arg.imm 33554432#32, ())) fun p_9 =>
             Expr.let_ (Op.mk (.and i32) (Arg.var ld, Arg.var p_9.fst, ())) fun p_10 =>
             Expr.store (Arg.var p_10.fst) (Arg.var p)
               (Expr.let_ (Op.mk (.trunc 64 32) (Arg.var p_cp.fst, ())) fun p_tr =>
                Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
                  (Arg.var hp, Arg.var p_tr.fst, ()) fun p_nxt =>
                Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_nxt.fst, ())) fun p_cnp =>
                Expr.let_ (Op.mk (.cmp .ule i64 .bool) (Arg.var p_cnp.fst, Arg.var p_cp.fst, ()))
                  fun p_le =>
                Expr.jnz (Arg.var p_le.fst)
                  (Expr.jump Js_brk.fst (Arg.var p_cp.fst, ()))
                  (Expr.jump Js.fst (Arg.var p_cnp.fst, ()))))
            (Expr.jump Js_brk.fst (Arg.var p_cp.fst, ()))) Blocks.nil)
          (fun Js => Expr.jump Js.fst (Arg.imm 0#64, ())))))

private theorem scan_cleanup_core_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F_cur : List (List Nat)} {hp ant' : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R_cl : Mem 64 → Prop} {nql ncntd : BitVec 32} {ar' ws2' : List (BitVec 32)} {mp : Mem 64}
    (hhb : FactorHdrBounds h) (har_len : vs.arena.length = h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (har : ScanArState h vs nql.toNat ws2' ar')
    (hm_cl : ScanClMem hp ant' h ar' ws2' R_cl mp)
    (hDone : ∀ (ar_f : List (BitVec 32)) (m' : Mem 64),
      ar_f.length = h.arena_cap.toNat →
      (∀ i < h.arena_cap.toNat,
        ar_f[i]? = vs.arena[i]? ∨
        (i ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
          ar_f[i]? = some (vs.arena[i]?.getD 0#32 &&& ~~~0x02000000#32))) →
      ScanClMem hp ant' h ar_f ws2' R_cl m' → Q (ncntd, ()) m') :
    wp Γ Q X (scanCleanupBody hp h nql ncntd) mp := by
  unfold scanCleanupBody
  have hmv_lt := hhb.max_vars_lt; have har_lt := hhb.arena_cap_lt
  have hal_le := hhb.arena_len_le
  unfold dimacsBound at hmv_lt har_lt
  have hql_l : ws2'.length = 2 * h.max_vars.toNat := har.2.1
  apply wp_join0 (fun m' => ∃ ar_f, ar_f.length = h.arena_cap.toNat ∧
    (∀ i < h.arena_cap.toNat,
      ar_f[i]? = vs.arena[i]? ∨
      (i ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
        ar_f[i]? = some (vs.arena[i]?.getD 0#32 &&& ~~~0x02000000#32))) ∧
    ScanClMem hp ant' h ar_f ws2' R_cl m')
  · intro _ m' ⟨ar_f, har_f_l, har_f_pt, hm'⟩
    unfold ScanClMem at hm'
    dsimp only [Blocks.get, FullHdr.set_ant_sz] at hm' ⊢
    sym =>
      fsteps_nogrp
      · ftactic => exact hDone ar_f m' har_f_l har_f_pt hm'
  · intro Js_ret hJs_ret
    unfold ScanClMem at hm_cl
    dsimp only [FullHdr.set_ant_sz] at hm_cl
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hnql_le : nql.toNat ≤ h.max_vars.toNat := by omega
          have har0 := har.2.2.2.1 hnql_le
          apply wp_while_state (fun ci : BitVec 32 => (ci, ())) (fun ci => nql.toNat - ci.toNat)
            (fun ci m' => ∃ ar0, ci.toNat ≤ nql.toNat ∧
              ScanArBvaqInv h vs ci.toNat nql.toNat ws2' ar0 ∧
              ScanClMem hp ant' h ar0 ws2' R_cl m')
          · exact fun J hJ => hJ 0#32 mp ⟨ar', Nat.zero_le _, har0, hm_cl⟩
          · intro J ci m' ⟨ar0, hci_le, har_i, hm0⟩ hrec
            unfold ScanClMem at hm0
            dsimp only [Blocks.get, FullHdr.set_ant_sz] at hm0 ⊢
            have har0_l := har_i.1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hci_ql : ci.toNat < ws2'.length := by rw [hql_l]; omega
                  have hstep := scanArBvaqInv_clear_step har_len har_i hc; dsimp only at hstep
                  have hw_lt : (ws2'[ci.toNat]).toNat < ar0.length := by
                    simpa [List.getElem?_eq_getElem hci_ql] using hstep.1
                  sym =>
                    fsteps_nogrp
                    · ftactic => simp [BitVec.toNat_add]; omega
                    · ftactic =>
                        refine ⟨ar0.set (ws2'[ci.toNat]).toNat
                            (ar0[(ws2'[ci.toNat]).toNat] &&& ~~~33554432#32),
                          by simp [BitVec.toNat_add]; omega, ?_, by
                            unfold ScanClMem; dsimp only [FullHdr.set_ant_sz]; framecalc⟩
                        simpa [BitVec.toNat_add,
                          Nat.mod_eq_of_lt (by omega : ci.toNat + 1 < 2 ^ 32),
                          List.getElem?_eq_getElem hci_ql, List.getElem?_eq_getElem hw_lt]
                          using hstep.2
              · ftactic =>
                  have hci_eq : ci = nql := BitVec.eq_of_toNat_eq (by omega)
                  subst hci_eq; have har_done := scanArBvaqInv_done har_len har_i; subst har_done
                  exact ⟨vs.arena, har_len, fun _ _ => Or.inl rfl, hm0⟩
      · ftactic =>
          apply wp_join_state1 (fun x : BitVec 64 => x) (fun _ m' => ∃ ar_f,
            ar_f.length = h.arena_cap.toNat ∧
            (∀ i < h.arena_cap.toNat,
              ar_f[i]? = vs.arena[i]? ∨
              (i ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
                ar_f[i]? = some (vs.arena[i]?.getD 0#32 &&& ~~~0x02000000#32))) ∧
            ScanClMem hp ant' h ar_f ws2' R_cl m')
          · intro _ _ m' hdone
            dsimp only [Blocks.get] at hdone ⊢
            sym =>
              fsteps_nogrp
              · ftactic => exact hdone
          · intro Js_brk hJs_brk
            have hsw0 := scanBvaqSweepInv_init ha har
            apply wp_while_state (fun cp : BitVec 64 => (cp, ()))
              (fun cp => h.arena_len.toNat - cp.toNat)
              (fun cp m' => ∃ ar0, ScanBvaqSweepInv h vs cp.toNat ar0 ∧
                ScanClMem hp ant' h ar0 ws2' R_cl m')
            · exact fun J hJ => hJ 0#64 mp ⟨ar', hsw0, hm_cl⟩
            · intro J cp m' ⟨ar0, hsw, hm0⟩ hrec
              unfold ScanClMem at hm0
              dsimp only [Blocks.get, FullHdr.set_ant_sz] at hm0 ⊢
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hcp_lt : cp.toNat < h.arena_len.toNat := hc
                    have hstep := scanBvaqSweepInv_step ha hal_le hsw hcp_lt
                    have hcp_cap := hstep.1
                    have hcp_ar := hstep.2.1
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          rename_i m1 ar1 har1_eq _ hm1
                          have har1_eq' : ar1 =
                              ar0.set cp.toNat (ar0[cp.toNat]?.getD 0#32 &&& ~~~0x02000000#32) := by
                            rw [har1_eq, List.getElem?_eq_getElem hcp_ar, Option.getD_some]
                          have harena_ok : ArenaOk (h.set_ant_sz ant') ar1 :=
                            ⟨hal_le, by rw [har1_eq']; exact hstep.2.2.2.2.2.2.1,
                              by change h.arena_cap.toNat < 2 ^ 62; omega⟩
                          have hm_next : (Eq ((h.set_ant_sz ant').At hp) ⋆
                              array (t := i32) (h.set_ant_sz ant').arena ar1 ⋆
                              (array (t := i32) h.work_stk2 ws2' ⋆ R_cl)) m1 := by
                            dsimp only [FullHdr.set_ant_sz] at hm1 ⊢
                            framecalc
                          refine wp_call_of_spec _ _
                            (hNext (hp, BitVec.setWidth 32 cp, ()) m1 _ _
                              ⟨h.set_ant_sz ant', ar1, _, harena_ok, hm_next, ?_⟩)
                          have hcp32 : (BitVec.setWidth 32 cp).toNat = cp.toNat := by
                            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                          have hnxt_eq : (BitVec.setWidth 64 (BitVec.ofNat 32
                              (arenaNextOff ar1 (h.set_ant_sz ant').arena_len.toNat
                                (BitVec.setWidth 32 cp).toNat))).toNat =
                              arenaNextOff ar1 h.arena_len.toNat cp.toNat := by
                            rw [hcp32]
                            change (BitVec.setWidth 64 (BitVec.ofNat 32
                              (arenaNextOff ar1 h.arena_len.toNat cp.toNat))).toNat = _
                            have hbd := hstep.2.2.2.1
                            rw [← har1_eq'] at hbd
                            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega),
                              Nat.mod_eq_of_lt (by omega)]
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hlt := hstep.2.2.1
                                rw [← har1_eq'] at hlt
                                rw [← hnxt_eq] at hlt
                                omega
                            · ftactic =>
                                refine ⟨ar1, ?_, ?_⟩
                                · rw [hnxt_eq, har1_eq']
                                  exact hstep.2.2.2.2
                                · clear hm0 hm_next
                                  unfold ScanClMem; dsimp only [FullHdr.set_ant_sz] at hm1 ⊢
                                  framecalc
                · ftactic =>
                    have hcp_eq : cp = h.arena_len :=
                      BitVec.eq_of_toNat_eq (by have := hsw.1; omega)
                    exact ⟨ar0, hsw.2.2.1, scanBvaqSweepInv_done hsw (congrArg BitVec.toNat hcp_eq),
                      hm0⟩

private theorem scan_cleanup_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F_cur : List (List Nat)}
    {hp init_lits : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {nql ncntd qi : BitVec 32} {ticks : BitVec 64} {mp : Mem 64}
    (hhb : FactorHdrBounds h) (hlen : ArrLensOk h factorScanArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hinv : ScanCleanupInv hp init_lits h vs R (nql, ncntd, qi, ticks, ()) mp)
    (hQ : ∀ (ncntd' : BitVec 32) (ar' ws' ws1' ws2' : List (BitVec 32)) (ant' : BitVec 64)
        (m' : Mem 64),
      have h' := h.set_ant_sz ant'
      have vs' := (((vs.set .arena ar').set .wsort ws').set .work_stk1 ws1').set .work_stk2 ws2'
      ArrLensOk h' factorScanArrs vs' →
        (∀ i < h.arena_cap.toNat,
          ar'[i]? = vs.arena[i]? ∨
          (i ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
            ar'[i]? = some (vs.arena[i]?.getD 0#32 &&& ~~~0x02000000#32))) →
        ncntd'.toNat ≤ 2 * h.max_vars.toNat →
        (∀ i < ncntd'.toNat, (ws1'[i]?.getD 0#32).toNat ≤ init_lits.toNat ∧
          (ws1'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
        (Eq (h'.At hp) ⋆ ArrSet h' factorScanArrs vs' ⋆ R) m' → Q (ncntd', ()) m')
    (e : Expr Val Cont [i32])
    (he : e = scanCleanupBody hp h nql ncntd) : wp Γ Q X e mp := by
  subst he
  rcases hinv with ⟨ant', ar', ws', ws1', ws2', har, hcands, hws_l, hm⟩
  refine scan_cleanup_core_wp hNext hhb (hlen .arena (by decide)) ha har
    (R_cl := array (t := i8) h.values vs.values ⋆ array (t := i8) h.lit_mark vs.lit_mark ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.repr vs.repr ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
      array (t := i32) h.wsort ws' ⋆ array (t := i32) h.work_stk1 ws1' ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R)
    (by unfold ScanClMem; unfold SM at hm; framecalc)
    fun ar_f m' har_f_l har_f_pt hm' =>
      hQ ncntd ar_f ws' ws1' ws2' ant' m'
        (scan_arrLensOk_set_ar hlen har_f_l hws_l hcands.2.1 har.2.1)
        har_f_pt hcands.1 hcands.2.2 (scanMem_to_arrSet_ar (R := R)
          (sm_to_scanMem (by unfold SM; unfold ScanClMem at hm'; framecalc)))

private noncomputable def scanBinBody (init_lits maxLits : BitVec 64) (h : FullHdr)
    (nql ncntd : BitVec 32) (wp0 qend ticks' : BitVec 64)
    (J_end : Cont [i32, i32, i64]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i64]]) (fun Js_2 => Blocks.cons (fun p_45 =>
    Expr.let_ (Op.mk (.cmp .ult i64 .bool) (Arg.var p_45.snd.fst, Arg.var qend, ())) fun p_46 =>
    Expr.jnz (Arg.var p_46.fst)
      (eMulAdd (Arg.var h.watch_stk) (Arg.var p_45.snd.fst) fun p_48 =>
       Expr.load i32 (Arg.var p_48) fun ld_15 =>
       Expr.let_ (Op.mk (.add i64) (Arg.var p_45.snd.fst, Arg.imm 1#64, ())) fun p_49 =>
       Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p =>
         Expr.jump Js_2.fst (Arg.var p.fst, Arg.var p_49.fst, ())) Blocks.nil) fun Js =>
       Expr.let_ (Op.mk (.and i32) (Arg.var ld_15, Arg.imm 2147483648#32, ())) fun p_50 =>
       Expr.let_ (Op.mk (.cmp .ne i32 .bool) (Arg.var p_50.fst, Arg.imm 0#32, ())) fun p_51 =>
       Expr.jnz (Arg.var p_51.fst)
         (Expr.let_ (Op.mk (.and i32) (Arg.var ld_15, Arg.imm 2147483647#32, ())) fun p_52 =>
          Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p =>
            Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
          Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_52.fst, ())) fun p_53 =>
          Expr.let_ (Op.mk (.cmp .ule i64 .bool) (Arg.var p_53.fst, Arg.var init_lits, ()))
            fun p_54 => Expr.jnz (Arg.var p_54.fst)
            (eZextAdd (Arg.var h.lit_mark) (Arg.var p_52.fst) fun p_56 =>
             Expr.load i8 (Arg.var p_56) fun ld_16 =>
             eBit8Cmp .eq (Arg.var ld_16) 1#32 fun p_63 =>
             Expr.jnz (Arg.var p_63)
               (Expr.let_ (Op.mk (.lshr i32) (Arg.var p_52.fst, Arg.imm 1#32, ())) fun p_64 =>
                eZextMulAdd (Arg.var h.flags) (Arg.var p_64.fst) fun p_67 =>
                Expr.load i32 (Arg.var p_67) fun ld_17 =>
                Expr.let_ (Op.mk (.and i32) (Arg.var ld_17, Arg.imm 1#32, ())) fun p_68 =>
                Expr.let_ (Op.mk (.cmp .ne i32 .bool) (Arg.var p_68.fst, Arg.imm 0#32, ()))
                  fun p_69 => Expr.jnz (Arg.var p_69.fst)
                  (scanCandPushBody h maxLits p_45.fst p_52.fst
                     (fun p => Expr.jump Js.fst (Arg.var p, ())))
                  (Expr.jump Js.fst (Arg.var p_45.fst, ())))
               (Expr.jump Js.fst (Arg.var p_45.fst, ())))
            (Expr.jump Js.fst (Arg.var p_45.fst, ())))
         (Expr.jump Js.fst (Arg.var p_45.fst, ())))
      (Expr.jump J_end (Arg.var nql, Arg.var p_45.fst, Arg.var ticks', ()))) Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.var ncntd, Arg.var wp0, ()))

private noncomputable def ScanBinLoopInv (F_cur : List (List Nat)) (init_lits : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (q : BitVec 32) (wp0 qend : BitVec 64)
    (R_bn : Mem 64 → Prop) : Tup Val [i32, i64] → Mem 64 → Prop :=
  fun st m' => wp0.toNat ≤ st.2.1.toNat ∧ st.2.1.toNat ≤ qend.toNat ∧
    FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      q.toNat st.2.1.toNat (qend.toNat - st.2.1.toNat) ∧ ScanBinInv2 init_lits h vs R_bn st.1 m'

private theorem scan_bin_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {init_lits maxLits : BitVec 64} {h : FullHdr} {vs : ArrVals} {R_bn : Mem 64 → Prop}
    {F_cur : List (List Nat)} {q nql ncntd : BitVec 32}
    {wp0 qend ticks' : BitVec 64} {ws1 ws1_1 : List (BitVec 32)}
    {m_qi : Mem 64} {J_end : Cont [i32, i32, i64]}
    (hhb : FactorHdrBounds h) (hlen : ArrLensOk h factorScanArrs vs)
    (hml : maxLits.toNat = 2 * h.max_vars.toNat)
    (hws1_l : ws1.length = 2 * h.max_vars.toNat)
    (hcands1 : ScanCandsOk h init_lits ncntd.toNat ws1_1)
    (hw_end : wp0.toNat ≤ qend.toNat ∧ qend.toNat ≤ h.wlen.toNat)
    (hslice : FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      q.toNat wp0.toNat (qend.toNat - wp0.toNat))
    (hm_bn : ScanBinMem h vs ws1 ws1_1 R_bn m_qi)
    (hJ : ∀ (ncntd' : BitVec 32) (ws' ws1' : List (BitVec 32)) (m' : Mem 64),
      ScanCandsOk h init_lits ncntd'.toNat ws1' → ws'.length = 2 * h.max_vars.toNat →
      ScanBinMem h vs ws' ws1' R_bn m' → J_end (nql, ncntd', ticks', ()) m')
    (e : Expr Val Cont [i32])
    (he : e = scanBinBody init_lits maxLits h nql ncntd wp0 qend ticks' J_end) :
    wp Γ Q X e m_qi := by
  subst he
  unfold scanBinBody
  have hlm_l : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hfl_l : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hwsk_l : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hmv_lt := hhb.max_vars_lt; have hcv_le := hhb.cur_vars_le
  have hwcap_lt := hhb.wcap_lt; have hwlen_le := hhb.wlen_le
  unfold dimacsBound at hmv_lt hwcap_lt
  apply wp_while_state (id : Tup Val [i32, i64] → _) (fun st => qend.toNat - st.2.1.toNat)
    (ScanBinLoopInv F_cur init_lits h vs q wp0 qend R_bn)
  · intro J hJ; sym =>
      fsteps_nogrp
      · ftactic =>
          exact ⟨Nat.le_refl _, hw_end.1, hslice, ws1, ws1_1, hcands1, hws1_l, hm_bn⟩
  · intro J ⟨nc_c, wpos, ⟨⟩⟩ m' ⟨hlo, hhi, hms, ws', ws1', hcands', hws_l', hm'⟩ hrec
    unfold ScanBinMem at hm'
    dsimp only [id_eq, Blocks.get] at hlo hhi hms hcands' hm' ⊢
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hwpos_lt : wpos.toNat < qend.toNat := hc
          have hstk_lt : wpos.toNat < vs.watch_stk.length := by rw [hwsk_l]; omega
          have hw_succ := scan_add1_64 (x := wpos) (by have := qend.isLt; omega)
          have hstep := scan_bin_slice_step hms hwpos_lt hstk_lt
          sym =>
            fsteps_nogrp
            · ftactic =>
                apply wp_join_state1 (id : BitVec 32 → _) (ScanBinInv2 init_lits h vs R_bn)
                · intro _ nc' m'' ⟨ws'', ws1'', hcands'', hws_l'', hm''⟩
                  dsimp only [id_eq, Blocks.get] at hm'' ⊢
                  sym =>
                    fsteps_nogrp
                    · ftactic => simp [hw_succ]; omega
                    · ftactic =>
                        exact ⟨by rw [hw_succ]; omega, by rw [hw_succ]; omega,
                          by rw [hw_succ]; exact hstep.1, ws'', ws1'', hcands'', hws_l'', hm''⟩
                · intro J_next hJ_next; sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hother_cv := (hstep.2 hc).2
                        apply wp_join_state1 (id : BitVec 32 → _) (ScanBinInv2 init_lits h vs R_bn)
                        · intro _ nc' m'' hinv''
                          dsimp only [id_eq, Blocks.get] at hinv'' ⊢
                          exact hJ_next nc' m'' hinv''
                        · intro Js_3 hJs_3
                          dsimp only [id_eq]
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have hule : (vs.watch_stk[wpos.toNat] &&&
                                  0x7FFFFFFF#32).toNat ≤ init_lits.toNat := by
                                have hle : vs.watch_stk[wpos.toNat].toNat % 2 ^ 31 ≤
                                    init_lits.toNat := by assumption
                                rw [show (vs.watch_stk[wpos.toNat] &&& 0x7FFFFFFF#32).toNat =
                                    vs.watch_stk[wpos.toNat].toNat % 2 ^ 31 from by
                                  rw [BitVec.toNat_and]
                                  exact Nat.and_two_pow_sub_one_eq_mod _ 31]
                                exact hle
                              refine scan_cand_push_wp
                                (R_cp := array (t := i8) h.lit_mark vs.lit_mark ⋆
                                  array (t := i32) h.flags vs.flags ⋆
                                  array (t := i32) h.watch_stk vs.watch_stk ⋆ R_bn)
                                (onDone := fun nc =>
                                  Expr.jump (ts := [i32]) (Js_3, ()).fst (Arg.var nc, ()))
                                hhb hml hws_l' hcands' hother_cv hule (by framecalc using hm')
                                (fun nc' ws'' ws1'' m'' hc'' hws'' hm'' => by
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact ⟨ws'', ws1'', hc'', hws'',
                                          by unfold ScanBinMem; framecalc using hm''⟩)
                                _ rfl
                            · ftactic => exact ⟨ws', ws1', hcands', hws_l', hm'⟩
                            · ftactic => exact ⟨ws', ws1', hcands', hws_l', hm'⟩
                            · ftactic => exact ⟨ws', ws1', hcands', hws_l', hm'⟩
                    · ftactic => exact ⟨ws', ws1', hcands', hws_l', hm'⟩
      · ftactic => exact hJ nc_c ws' ws1' _ hcands' hws_l' hm'

private noncomputable def scanClrLm2Body {rs : List Ty} (h : FullHdr) (qw csz : BitVec 32)
    (J_end : Cont [i32, i32, i64])
    (entry_clr : Tup Cont [[i32, i32, i64, i32]] → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.group (sig := [[i32, i32, i64, i32]]) (fun _Js => Blocks.cons (fun p =>
    Expr.group (sig := [[i32]]) (fun Js_1 => Blocks.cons (fun p_1 =>
      Expr.let_ (Op.mk (.cmp .ult i32 .bool) (Arg.var p_1.fst, Arg.var csz, ())) fun p_2 =>
      Expr.jnz (Arg.var p_2.fst)
        (Expr.let_ (Op.mk (.zext 32 64) (Arg.var qw, ())) fun p =>
         Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 3#64, ())) fun p =>
         Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_1.fst, ())) fun p_3 =>
         Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.var p_3.fst, ())) fun p =>
         eMulAdd (Arg.var h.arena) (Arg.var p.fst) fun p =>
         Expr.load i32 (Arg.var p) fun ld =>
         eZextAdd (Arg.var h.lit_mark) (Arg.var ld) fun p =>
         eZextAdd (Arg.var h.lit_mark) (Arg.var ld) fun p_5 =>
         Expr.load i8 (Arg.var p_5) fun ld =>
         eBit8Op (.and i32) (Arg.var ld) 253#32 fun p_10 =>
         Expr.store (t := i8) (Arg.var p_10) (Arg.var p)
           (Expr.let_ (Op.mk (.add i32) (Arg.var p_1.fst, Arg.imm 1#32, ())) fun p =>
            Expr.jump Js_1.fst (Arg.var p.fst, ())))
        (Expr.jump J_end (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, ())))
    Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0#32, ())) Blocks.nil) entry_clr

private theorem scan_clr_lm2_loop_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {h : FullHdr} {vs : ArrVals} {R_c2 : Mem 64 → Prop}
    {F_cur : List (List Nat)} {nql' ncntd' qw csz : BitVec 32} {tk' : BitVec 64}
    {ar' : List (BitVec 32)} {lm' : List (BitVec 8)} {m' : Mem 64}
    {J_end : Cont [i32, i32, i64]}
    (hhb : FactorHdrBounds h) (hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hlm2 : ∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 2#8) = 0#8)
    (hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hqw_garb : arenaClauseGarb vs.arena qw.toNat = false)
    (hcsz_eq : csz.toNat = arenaClauseSize vs.arena qw.toNat)
    (har'_len : ar'.length = h.arena_cap.toNat)
    (har'_eq : ar'[qw.toNat + 2]? = vs.arena[qw.toNat + 2]? ∧
      ∀ j < arenaClauseSize vs.arena qw.toNat, ar'[qw.toNat + 3 + j]? = vs.arena[qw.toNat + 3 + j]?)
    (hlm' : ScanLmBit2ClrInv h ar' vs.lit_mark qw.toNat 0 csz.toNat lm')
    (hm_c2 : (array (t := i32) h.arena ar' ⋆ array (t := i8) h.lit_mark lm' ⋆ R_c2) m')
    (hDone : ∀ mj, (array (t := i32) h.arena ar' ⋆ array (t := i8) h.lit_mark vs.lit_mark ⋆ R_c2)
      mj → J_end (nql', ncntd', tk', ()) mj) :
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun Js_1 => Blocks.cons (fun p_1 =>
        Expr.let_ (Op.mk (.cmp .ult i32 .bool) (Arg.var p_1.fst, Arg.var csz, ())) fun p_2 =>
        Expr.jnz (Arg.var p_2.fst)
          (Expr.let_ (Op.mk (.zext 32 64) (Arg.var qw, ())) fun p =>
           Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 3#64, ())) fun p =>
           Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_1.fst, ())) fun p_3 =>
           Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.var p_3.fst, ())) fun p =>
           eMulAdd (Arg.var h.arena) (Arg.var p.fst) fun p =>
           Expr.load i32 (Arg.var p) fun ld =>
           eZextAdd (Arg.var h.lit_mark) (Arg.var ld) fun p =>
           eZextAdd (Arg.var h.lit_mark) (Arg.var ld) fun p_5 =>
           Expr.load i8 (Arg.var p_5) fun ld =>
           eBit8Op (.and i32) (Arg.var ld) 253#32 fun p_10 =>
           Expr.store (t := i8) (Arg.var p_10) (Arg.var p)
             (Expr.let_ (Op.mk (.add i32) (Arg.var p_1.fst, Arg.imm 1#32, ())) fun p =>
              Expr.jump Js_1.fst (Arg.var p.fst, ())))
          (Expr.jump J_end (Arg.var nql', Arg.var ncntd', Arg.var tk', ())))
      Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0#32, ())) m' := by
  have har_le := hhb.arena_len_le; have har_lt := hhb.arena_cap_lt
  have hmv_lt := hhb.max_vars_lt; have hcv_le := hhb.cur_vars_le
  unfold dimacsBound at har_lt hmv_lt
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
    (fun (j, _) => (j, ())) (fun (j, _) => csz.toNat - j.toNat)
    (fun (j, lmj) mj => j.toNat ≤ csz.toNat ∧
      ScanLmBit2ClrInv h ar' vs.lit_mark qw.toNat j.toNat csz.toNat lmj ∧
      (array (t := i32) h.arena ar' ⋆ array (t := i8) h.lit_mark lmj ⋆ R_c2) mj) ?_ ?_
  · intro Jj hJj; sym =>
      fsteps_nogrp
      · ftactic => exact hJj (0#32, lm') m' ⟨Nat.zero_le _, hlm', hm_c2⟩
  · intro Jj ⟨j, lmj⟩ mj ⟨hj_le, hlmj, hmj⟩ ih_j
    dsimp only [Blocks.get, id_eq] at hmj ⊢
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j.toNat < csz.toNat := hc
          have hlmj_len : lmj.length = 2 * h.max_vars.toNat := hlmj.1
          have ⟨hk_ar, har_j_lt, har_norm_lt, hl_get, hl_norm, _, hl_lt_mv, hj1, har'_j⟩ :=
            scan_clause_lit_step hhb har_len ha har'_len hqw_ref hqw_garb hcsz_eq
              (fun t ht => har'_eq.2 t (hcsz_eq ▸ ht)) hj_lt
          let l := ar'[(BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 j).toNat]'hk_ar
          have hl_lm : (BitVec.setWidth 64
              (ar'[(BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 j).toNat])).toNat <
              lmj.length := by
            rw [BitVec.toNat_setWidth, hlmj_len, Nat.mod_eq_of_lt (by have := l.isLt; omega)]
            exact hl_lt_mv
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i lm_nxt hlm_nxt_eq _ hm_nxt
                have hidx_eq : (ar'[qw.toNat + j.toNat + 3]'har_norm_lt).toNat =
                    (ar'[qw.toNat + 3 + j.toNat]?.getD 0#32).toNat := by
                  rw [List.getElem?_eq_getElem har_j_lt, Option.getD_some, ← hl_norm, hl_get]
                have hlm_eq' : lm_nxt = lmj.set (ar'[qw.toNat + 3 + j.toNat]?.getD 0#32).toNat
                    ((lmj[(ar'[qw.toNat + 3 + j.toNat]?.getD 0#32).toNat]?.getD 0#8) &&&
                      ~~~2#8) := by
                  rw [hlm_nxt_eq]
                  exact scan_lm_set_eq_of_idx hidx_eq scan_bv8_and_fd
                    (by rw [hidx_eq, hlmj_len]; exact har'_j) (by rw [hlmj_len]; exact har'_j)
                refine ih_j (j + 1#32, lm_nxt) _ (by dsimp only; rw [hj1]; omega)
                  ⟨by rw [hj1]; omega, ?_, by framecalc⟩
                rw [hj1, hlm_eq']; exact scanLmBit2ClrInv_step hlmj hj_lt har'_j
      · ftactic =>
          have hdone : j.toNat = csz.toNat := by omega
          rw [hdone] at hlmj; rw [scanLmBit2ClrInv_done hlm_len hlm2 hlmj] at hmj
          exact hmj

private noncomputable def ScanClrJoinInv (hp init_lits : BitVec 64) (h : FullHdr)
    (vs : ArrVals) (qw csz : BitVec 32) (R : Mem 64 → Prop) :
    (BitVec 32 × BitVec 32 × BitVec 64 × BitVec 32 × BitVec 64 ×
      List (BitVec 32) × List (BitVec 32) × List (BitVec 32) ×
      List (BitVec 32) × List (BitVec 8)) → Mem 64 → Prop :=
  fun (nql', ncntd', _tk', _, ant', ar', ws', ws1', ws2', lm') m' =>
    ScanArState h vs nql'.toNat ws2' ar' ∧ ScanCandsOk h init_lits ncntd'.toNat ws1' ∧
    ws'.length = 2 * h.max_vars.toNat ∧
    ScanLmBit2ClrInv h ar' vs.lit_mark qw.toNat 0 csz.toNat lm' ∧
    SM hp ant' h vs lm' ar' ws' ws1' ws2' R m'

private theorem scan_clr_lm2_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp init_lits : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {F_cur : List (List Nat)} {qw csz : BitVec 32} {mp : Mem 64}
    {J_end : Cont [i32, i32, i64]}
    {entry_clr : Tup Cont [[i32, i32, i64, i32]] → Expr Val Cont rs}
    (hhb : FactorHdrBounds h) (hlen : ArrLensOk h factorScanArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hlm2 : ∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 2#8) = 0#8)
    (hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hqw_garb : arenaClauseGarb vs.arena qw.toNat = false)
    (hcsz_eq : csz.toNat = arenaClauseSize vs.arena qw.toNat)
    (hJclr_pre : ∀ (Jclr : Cont [i32, i32, i64, i32]),
      (∀ (nql' ncntd' : BitVec 32) (tk' : BitVec 64) (j_u : BitVec 32) (ant' : BitVec 64)
        (ar' ws' ws1' ws2' : List (BitVec 32)) (lm' : List (BitVec 8)) (m' : Mem 64),
        ScanArState h vs nql'.toNat ws2' ar' → ScanCandsOk h init_lits ncntd'.toNat ws1' →
        ws'.length = 2 * h.max_vars.toNat →
        ScanLmBit2ClrInv h ar' vs.lit_mark qw.toNat 0 csz.toNat lm' →
        SM hp ant' h vs lm' ar' ws' ws1' ws2' R m' → Jclr (nql', ncntd', tk', j_u, ()) m') →
      wp Γ Q X (entry_clr (Jclr, ())) mp)
    (hJ_end : ∀ (nql' ncntd' : BitVec 32) (tk' ant' : BitVec 64)
      (ar' ws' ws1' ws2' : List (BitVec 32)) (m' : Mem 64),
      ScanArState h vs nql'.toNat ws2' ar' → ScanCandsOk h init_lits ncntd'.toNat ws1' →
      ws'.length = 2 * h.max_vars.toNat →
      SM hp ant' h vs vs.lit_mark ar' ws' ws1' ws2' R m' → J_end (nql', ncntd', tk', ()) m')
    (e : Expr Val Cont rs)
    (he : e = scanClrLm2Body h qw csz J_end entry_clr) :
    wp Γ Q X e mp := by
  subst he
  unfold scanClrLm2Body
  refine wp_join_state (ts := [i32, i32, i64, i32])
    (α := BitVec 32 × BitVec 32 × BitVec 64 × BitVec 32 × BitVec 64 ×
      List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 8))
    (fun (nql', ncntd', tk', j_u, _, _, _, _, _, _) => (nql', ncntd', tk', j_u, ()))
    (ScanClrJoinInv hp init_lits h vs qw csz R)
    ?_ (fun Jclr hJ => hJclr_pre Jclr fun nql' ncntd' tk' j_u ant' ar' ws' ws1' ws2' lm' m'
        har hc hws hlm hm =>
      hJ (nql', ncntd', tk', j_u, ant', ar', ws', ws1', ws2', lm') m' ⟨har, hc, hws, hlm, hm⟩)
  intro _ ⟨nql', ncntd', tk', _, ant', ar', ws', ws1', ws2', lm'⟩ m' ⟨har', hc', hws', hlm', hm'⟩
  dsimp only [Blocks.get, id_eq]
  refine scan_clr_lm2_loop_wp hhb (hlen .lit_mark (by decide)) (hlen .arena (by decide))
    ha hlm2 hqw_ref hqw_garb hcsz_eq har'.1 (scanArState_clause_eq ha hhb.arena_len_le har' hqw_ref)
    hlm'
    (R_c2 := Eq ((h.set_ant_sz ant').At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.repr vs.repr ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
      array (t := i32) h.wsort ws' ⋆ array (t := i32) h.work_stk1 ws1' ⋆
      array (t := i32) h.work_stk2 ws2' ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R)
    (by unfold SM at hm'; framecalc)
    fun mj hmj => hJ_end nql' ncntd' tk' ant' ar' ws' ws1' ws2' mj har' hc' hws'
      (by unfold SM; framecalc)

private noncomputable def scanMpClr4Body (h : FullHdr) (nql ncntd : BitVec 32) (tk : BitVec 64)
    (nnou : BitVec 32) (J_clr2 : Cont [i32, i32, i64, i32]) : Expr Val Cont [i32] :=
  scanMpClr4Sub h.lit_mark h.work_stk2 (J_clr2, ()) h.max_vars nql ncntd tk nnou

private theorem scan_clr_lm4_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {h : FullHdr} {R_c4 : Mem 64 → Prop}
    {nql ncntd nnou : BitVec 32} {tk : BitVec 64}
    {ws2' : List (BitVec 32)} {lm0 lm' : List (BitVec 8)}
    {mp : Mem 64} {J_clr2 : Cont [i32, i32, i64, i32]}
    (hhb : FactorHdrBounds h) (hlm0_len : lm0.length = 2 * h.max_vars.toNat)
    (hlm0_b4 : ∀ l < 2 * h.max_vars.toNat, (lm0[l]?.getD 0#8 &&& 4#8) = 0#8)
    (hlm4 : ScanLmBit4Inv h lm0 ws2' 0 nnou.toNat lm')
    (hm_c4 : (array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.work_stk2 ws2' ⋆ R_c4) mp)
    (hJ_clr2 : ∀ (j_u : BitVec 32) (m' : Mem 64),
      (array (t := i8) h.lit_mark lm0 ⋆ array (t := i32) h.work_stk2 ws2' ⋆ R_c4) m' →
      J_clr2 (nql, ncntd, tk, j_u, ()) m')
    (e : Expr Val Cont [i32])
    (he : e = scanMpClr4Body h nql ncntd tk nnou J_clr2) : wp Γ Q X e mp := by
  subst he
  unfold scanMpClr4Body
  have hmv_lt := hhb.max_vars_lt; unfold dimacsBound at hmv_lt
  have hql_l : ws2'.length = 2 * h.max_vars.toNat := hlm4.2.1
  have hnn_le : nnou.toNat ≤ h.max_vars.toNat := hlm4.2.2.2.1
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
    (fun (j, _) => (j, ())) (fun (j, _) => nnou.toNat - j.toNat)
    (fun (j, lmj) mj => j.toNat ≤ nnou.toNat ∧ ScanLmBit4Inv h lm0 ws2' j.toNat nnou.toNat lmj ∧
      (array (t := i8) h.lit_mark lmj ⋆ array (t := i32) h.work_stk2 ws2' ⋆ R_c4) mj) ?_ ?_
  · intro Jj hJj; sym =>
      fsteps_nogrp
      · ftactic => exact hJj (0#32, lm') mp ⟨Nat.zero_le _, hlm4, hm_c4⟩
  · intro Jj ⟨j, lmj⟩ mj ⟨hj_le, hlmj, hmj⟩ ih_j
    dsimp only [Blocks.get, id_eq] at hmj ⊢
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j.toNat < nnou.toNat := hc
          have hlmj_len : lmj.length = 2 * h.max_vars.toNat := hlmj.1
          have hidx_nat : (h.max_vars + BitVec.setWidth 64 j).toNat =
              h.max_vars.toNat + j.toNat := by
            rw [BitVec.toNat_add, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
          have hidx_ws2 : (h.max_vars + BitVec.setWidth 64 j).toNat < ws2'.length := by
            rw [hql_l, hidx_nat]; omega
          have hstep := scanLmBit4Inv_clear_step hlm0_len hlm0_b4 hlmj hj_lt
          dsimp only at hstep
          have hcl_lt : (ws2'[(h.max_vars + BitVec.setWidth 64 j).toNat]).toNat <
              lmj.length := by
            have hcl_eq : ws2'[(h.max_vars + BitVec.setWidth 64 j).toNat] =
                ws2'[h.max_vars.toNat + j.toNat]?.getD 0#32 := by
              rw [List.getElem?_eq_getElem (by rw [hql_l]; omega), Option.getD_some]
              apply Option.some.inj; rw [← List.getElem?_eq_getElem hidx_ws2,
                ← List.getElem?_eq_getElem (by rw [hql_l]; omega), hidx_nat]
            rw [hcl_eq]; exact hstep.1
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i lm_nxt hlm_nxt_eq _ hm_nxt
                have hj1 := scan_add1_32 (x := j) (by omega)
                have hidx_eq' : (ws2'[h.max_vars.toNat + j.toNat]'(by rw [hql_l]; omega)).toNat =
                    (ws2'[h.max_vars.toNat + j.toNat]?.getD 0#32).toNat := by
                  rw [List.getElem?_eq_getElem (by rw [hql_l]; omega), Option.getD_some]
                have hcl_lt' : (ws2'[h.max_vars.toNat + j.toNat]'(by rw [hql_l]; omega)).toNat <
                    lmj.length := by rw [hidx_eq']; exact hstep.1
                have hlm_eq' : lm_nxt =
                    lmj.set (ws2'[h.max_vars.toNat + j.toNat]?.getD 0#32).toNat
                      ((lmj[(ws2'[h.max_vars.toNat + j.toNat]?.getD 0#32).toNat]?.getD 0#8) &&&
                        ~~~4#8) := by
                  rw [hlm_nxt_eq]
                  exact scan_lm_set_eq_of_idx hidx_eq' scan_bv8_and_fb hcl_lt' hstep.1
                refine ih_j (j + 1#32, lm_nxt) _ (by dsimp only; rw [hj1]; omega)
                  ⟨by rw [hj1]; omega, ?_, by framecalc⟩
                rw [hj1, hlm_eq']; exact hstep.2
      · ftactic =>
          have hdone : j.toNat = nnou.toNat := by omega
          rw [hdone] at hlmj; rw [scanLmBit4Inv_done hlm0_len hlmj] at hmj
          exact hmj

private noncomputable def ScanMarkPostInv (h : FullHdr) (vs : ArrVals) (qw csz : BitVec 32)
    (ar' : List (BitVec 32)) (R_mk : Mem 64 → Prop) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8) → Mem 64 → Prop :=
  fun (ml, _, fc, k, lm) m' => k.toNat ≤ csz.toNat ∧
    LmBit2Inv h ar' vs.lit_mark qw.toNat 0 k.toNat lm ∧ (fc = 1#32 → k.toNat = csz.toNat) ∧
    (ml ≠ 0xFFFFFFFF#32 → ml.toNat < 2 * h.cur_vars.toNat) ∧
    ScanMarkMem h vs ar' lm R_mk m'

private noncomputable def ScanMarkIterInv (h : FullHdr) (vs : ArrVals) (qw csz : BitVec 32)
    (ar' : List (BitVec 32)) (R_mk : Mem 64 → Prop) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8) → Mem 64 → Prop :=
  fun (ml, _, fc, k, lm) m' => k.toNat ≤ csz.toNat ∧ fc.toNat ≤ 1 ∧
    (ml ≠ 0xFFFFFFFF#32 → ml.toNat < 2 * h.cur_vars.toNat) ∧
    LmBit2Inv h ar' vs.lit_mark qw.toNat 0 k.toNat lm ∧ ScanMarkMem h vs ar' lm R_mk m'

private noncomputable def ScanMarkStepInv (h : FullHdr) (vs : ArrVals) (qw : BitVec 32)
    (k_next : Nat) (ar' : List (BitVec 32)) (R_mk : Mem 64 → Prop) :
    BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8) → Mem 64 → Prop :=
  fun (ml', _, fc', lm') m'' => fc'.toNat ≤ 1 ∧
    (ml' ≠ 0xFFFFFFFF#32 → ml'.toNat < 2 * h.cur_vars.toNat) ∧
    LmBit2Inv h ar' vs.lit_mark qw.toNat 0 k_next lm' ∧
    ScanMarkMem h vs ar' lm' R_mk m''

private noncomputable def scanMarkLoopBody {rs : List Ty} (h : FullHdr) (qw csz : BitVec 32)
    (bodies : Tup Cont [[i32, i32, i32, i32]] → Blocks Val Cont rs [[i32, i32, i32, i32]]) :
    Expr Val Cont rs :=
  Expr.group (sig := [[i32, i32, i32, i32]]) bodies fun Jpost =>
    Expr.group (sig := [[i32, i32, i32, i32]]) (fun Jm => Blocks.cons (fun p =>
      Expr.let_ (Op.mk (.cmp .ult i32 .bool) (Arg.var p.snd.snd.snd.fst, Arg.var csz, ()))
        fun p_1 => Expr.jnz (Arg.var p_1.fst)
        (Expr.let_ (Op.mk (.zext 32 64) (Arg.var qw, ())) fun p_2 =>
         Expr.let_ (Op.mk (.add i64) (Arg.var p_2.fst, Arg.imm 3#64, ())) fun p_3 =>
         Expr.let_ (Op.mk (.zext 32 64) (Arg.var p.snd.snd.snd.fst, ())) fun p_4 =>
         Expr.let_ (Op.mk (.add i64) (Arg.var p_3.fst, Arg.var p_4.fst, ())) fun p_5 =>
         eMulAdd (Arg.var h.arena) (Arg.var p_5.fst) fun p_7 =>
         Expr.load i32 (Arg.var p_7) fun ld =>
         Expr.group (sig := [[i32, i32, i32]]) (fun _Js => Blocks.cons (fun p_8 =>
           Expr.let_ (Op.mk (.add i32) (Arg.var p.snd.snd.snd.fst, Arg.imm 1#32, ())) fun p =>
           Expr.jump Jm.fst (Arg.var p_8.fst, Arg.var p_8.snd.fst, Arg.var p_8.snd.snd.fst,
             Arg.var p.fst, ())) Blocks.nil) fun Jinc =>
           eZextAdd (Arg.var h.lit_mark) (Arg.var ld) fun p_9 =>
           Expr.load i8 (Arg.var p_9) fun ld_1 =>
           eBit8Cmp .ne (Arg.var ld_1) 1#32 fun p_16 =>
           Expr.jnz (Arg.var p_16)
             (Expr.let_ (Op.mk (.add i32) (Arg.var p.snd.snd.fst, Arg.imm 1#32, ())) fun p_17 =>
              Expr.let_ (Op.mk (.cmp .ugt i32 .bool) (Arg.var p_17.fst, Arg.imm 1#32, ()))
                fun p_18 => Expr.jnz (Arg.var p_18.fst)
                (Expr.jump Jpost.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p_17.fst,
                  Arg.var p.snd.snd.snd.fst, ()))
                (Expr.jump Jinc.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p_17.fst, ())))
             (eZextAdd (Arg.var h.lit_mark) (Arg.var ld) fun p_18 =>
              eZextAdd (Arg.var h.lit_mark) (Arg.var ld) fun p_20 =>
              Expr.load i8 (Arg.var p_20) fun ld_2 =>
              eBit8Op (.or i32) (Arg.var ld_2) 2#32 fun p_25 =>
              Expr.store (t := i8) (Arg.var p_25) (Arg.var p_18)
                (eZextMulAdd (Arg.var h.repr) (Arg.var ld) fun p_28 =>
                 Expr.load i32 (Arg.var p_28) fun ld_3 =>
                 Expr.group (sig := [[i32, i32]]) (fun _Js => Blocks.cons (fun p_29 =>
                   Expr.jump Jinc.fst (Arg.var p_29.fst, Arg.var p_29.snd.fst,
                     Arg.var p.snd.snd.fst, ())) Blocks.nil) fun Jupd =>
                   Expr.let_ (Op.mk (.cmp .eq i32 .bool) (Arg.var p.fst, Arg.imm 4294967295#32,
                     ())) fun p_29 => Expr.jnz (Arg.var p_29.fst)
                     (Expr.jump Jupd.fst (Arg.var ld, Arg.var ld_3, ()))
                     (Expr.let_ (Op.mk (.cmp .ult i32 .bool) (Arg.var ld_3, Arg.var p.snd.fst,
                       ())) fun p_30 => Expr.jnz (Arg.var p_30.fst)
                       (Expr.jump Jupd.fst (Arg.var ld, Arg.var ld_3, ()))
                       (Expr.jump Jupd.fst (Arg.var p.fst, Arg.var p.snd.fst, ()))))))
        (Expr.jump Jpost.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
          Arg.var p.snd.snd.snd.fst, ()))) Blocks.nil)
      fun Jm => Expr.jump Jm.fst (Arg.imm 4294967295#32, Arg.imm 4294967295#32, Arg.imm 0#32,
        Arg.imm 0#32, ())

private theorem scan_mark_loop_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {h : FullHdr} {vs : ArrVals} {R_mk : Mem 64 → Prop}
    {F_cur : List (List Nat)} {ar' : List (BitVec 32)} {qw csz : BitVec 32}
    {mp : Mem 64}
    {bodies : Tup Cont [[i32, i32, i32, i32]] → Blocks Val Cont rs [[i32, i32, i32, i32]]}
    (hhb : FactorHdrBounds h) (hlen : ArrLensOk h factorScanArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hlm2 : ∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 2#8) = 0#8)
    (har'_l : ar'.length = h.arena_cap.toNat)
    (har_ce : ar'[qw.toNat + 2]? = vs.arena[qw.toNat + 2]? ∧
      ∀ j < arenaClauseSize vs.arena qw.toNat,
        ar'[qw.toNat + 3 + j]? = vs.arena[qw.toNat + 3 + j]?)
    (hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hqw_garb : arenaClauseGarb vs.arena qw.toNat = false)
    (hcsz_eq : csz.toNat = arenaClauseSize vs.arena qw.toNat)
    (hm_mk : ScanMarkMem h vs ar' vs.lit_mark R_mk mp)
    (hBodies : ∀ (Jpost : Cont [i32, i32, i32, i32]) (min_l min_d fc k : BitVec 32)
      (lm : List (BitVec 8)) (m' : Mem 64),
      k.toNat ≤ csz.toNat → LmBit2Inv h ar' vs.lit_mark qw.toNat 0 k.toNat lm →
      (fc = 1#32 → k.toNat = csz.toNat) →
      (min_l ≠ 0xFFFFFFFF#32 → min_l.toNat < 2 * h.cur_vars.toNat) →
      ScanMarkMem h vs ar' lm R_mk m' →
      wp Γ Q X (Blocks.get (bodies (Jpost, ())) .here (min_l, min_d, fc, k, ())) m')
    (e : Expr Val Cont rs)
    (he : e = scanMarkLoopBody h qw csz bodies) : wp Γ Q X e mp := by
  subst he
  unfold scanMarkLoopBody
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have har_le := hhb.arena_len_le; have har_lt := hhb.arena_cap_lt
  have hmv_lt := hhb.max_vars_lt; have hcv_le := hhb.cur_vars_le
  unfold dimacsBound at har_lt hmv_lt
  have hwf := ha.refs_wf qw.toNat hqw_ref
  refine wp_join_state (ts := [i32, i32, i32, i32])
    (α := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8))
    (fun (ml, md, fc, k, _) => (ml, md, fc, k, ()))
    (ScanMarkPostInv h vs qw csz ar' R_mk) ?_ ?_
  · intro Jpost ⟨ml, md, fc, k, lm⟩ m' ⟨hk_le, hlm, hfc_ok, hml_ok, hm'⟩
    exact hBodies Jpost ml md fc k lm m' hk_le hlm hfc_ok hml_ok hm'
  · intro Jpost hJpost
    refine wp_while_state (ts := [i32, i32, i32, i32])
      (α := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8))
      (fun (ml, md, fc, k, _) => (ml, md, fc, k, ())) (fun (_, _, _, k, _) => csz.toNat - k.toNat)
      (ScanMarkIterInv h vs qw csz ar' R_mk) ?_ ?_
    · intro Jm hJm; sym =>
        fsteps_nogrp
        · ftactic =>
            exact hJm (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32, 0#32, vs.lit_mark) mp
              ⟨Nat.zero_le _, Nat.zero_le _, fun hne => absurd rfl hne,
                lmBit2Inv_init hlm_len hlm2, hm_mk⟩
    · intro Jm ⟨ml, md, fc, k, lm⟩ m' ⟨hk_le, hfc_le, hml_lt, hlm, hm'⟩ ih_m
      unfold ScanMarkMem at hm'
      dsimp only [Blocks.get, id_eq] at hm' ⊢
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hk_lt : k.toNat < csz.toNat := hc
            have hlm_cur_len : lm.length = 2 * h.max_vars.toNat := hlm.1
            have ⟨hk_ar, hkj_lt, har_norm_lt, hl_get, hl_norm, hl_lt_cv', hl_lt_mv, hk1, _⟩ :=
              scan_clause_lit_step hhb har_len ha har'_l hqw_ref hqw_garb hcsz_eq
                (fun t ht => har_ce.2 t (hcsz_eq ▸ ht)) hk_lt
            let l := ar'[(BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 k).toNat]'hk_ar
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_join_state (ts := [i32, i32, i32])
                    (α := BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8))
                    (fun (ml', md', fc', _) => (ml', md', fc', ()))
                    (ScanMarkStepInv h vs qw (k.toNat + 1) ar' R_mk) ?_ ?_
                  · intro _ ⟨ml', md', fc', lm'⟩ m'' ⟨hfc', hml', hlm', hm''⟩
                    dsimp only [Blocks.get, id_eq]; sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact ih_m (ml', md', fc', k + 1#32, lm') m''
                            (by dsimp only; rw [hk1]; omega)
                            ⟨by rw [hk1]; omega, hfc', hml', by rw [hk1]; exact hlm', hm''⟩
                  · intro Jinc hJinc
                    have hl_lm : (BitVec.setWidth 64 l).toNat < lm.length := by
                      rw [hlm_cur_len, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                      exact hl_lt_mv
                    have har_idx_eq : ar'[qw.toNat + 3 + k.toNat]?.getD 0#32 = l := by
                      rw [List.getElem?_eq_getElem hkj_lt, Option.getD_some, ← hl_get]
                    have hlk_lt : (ar'[qw.toNat + k.toNat + 3]'har_norm_lt).toNat < lm.length := by
                      rw [← hl_norm, hlm_cur_len]; exact hl_lt_mv
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hfc1_ne1 : fc + 1#32 ≠ 1#32 := by have := hc; bv_omega
                          exact hJpost (ml, md, fc + 1#32, k, lm) m'
                            ⟨Nat.le_of_lt hk_lt, hlm, fun h1 => absurd h1 hfc1_ne1, hml_lt, hm'⟩
                      · ftactic =>
                          have hnz : (BitVec.setWidth 32 lm[l.toNat] &&& 1#32) ≠ 0#32 := by
                            simpa only [← hl_norm] using (by assumption : (BitVec.setWidth 32
                              lm[(ar'[qw.toNat + k.toNat + 3]'har_norm_lt).toNat] &&& 1#32) ≠ 0#32)
                          have hlm0_b0 : (vs.lit_mark[(ar'[qw.toNat + 3 + k.toNat]?.getD
                              0#32).toNat]?.getD 0#8 &&& 1#8) ≠ 0#8 := by
                            rw [har_idx_eq, ← lmBit2Inv_preserves_bit0 hlm hl_lt_mv]
                            apply scan_bv8_bit0_ne_u32
                            rw [List.getElem?_eq_getElem (by rw [hlm_cur_len]; exact hl_lt_mv),
                              Option.getD_some]; exact hnz
                          have hfc1_le : (fc + 1#32).toNat ≤ 1 := by
                            have : fc.toNat + 1 ≤ 1 := hc; bv_omega
                          exact hJinc (ml, md, fc + 1#32, lm) m'
                            ⟨hfc1_le, hml_lt, lmBit2Inv_skip hlm hlm0_b0, hm'⟩
                      · ftactic =>
                          have hl_lm' : (BitVec.setWidth 64 ar'[qw.toNat + k.toNat + 3]).toNat <
                              lm.length := by rw [← hl_norm]; exact hl_lm
                          have hb0_u32 : (BitVec.setWidth 32 lm[l.toNat] &&& 1#32) = 0#32 := by
                            simpa only [← hl_norm] using (hc : (BitVec.setWidth 32
                              lm[(ar'[qw.toNat + k.toNat + 3]'har_norm_lt).toNat] &&& 1#32) = 0#32)
                          have hlm0_b0 : (vs.lit_mark[(ar'[qw.toNat + 3 + k.toNat]?.getD
                              0#32).toNat]?.getD 0#8 &&& 1#8) = 0#8 := by
                            rw [har_idx_eq, ← lmBit2Inv_preserves_bit0 hlm hl_lt_mv,
                              List.getElem?_eq_getElem (by rw [hlm_cur_len]; exact hl_lt_mv),
                              Option.getD_some]
                            exact filter_bv8_bit0_zero_of_u32 hb0_u32
                          have hl_rp : (BitVec.setWidth 64 ar'[qw.toNat + k.toNat + 3]).toNat <
                              vs.repr.length := by
                            rw [← hl_norm, hrp_len, BitVec.toNat_setWidth,
                              Nat.mod_eq_of_lt (by omega)]; exact hl_lt_mv
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i lm_or hlm_or_eq _ hm_or
                                have hidx_eq : (ar'[qw.toNat + k.toNat + 3]'har_norm_lt).toNat =
                                    (ar'[qw.toNat + 3 + k.toNat]?.getD 0#32).toNat := by
                                  rw [← hl_norm, har_idx_eq]
                                have hk_lt_mv : (ar'[qw.toNat + 3 + k.toNat]?.getD 0#32).toNat <
                                    2 * h.max_vars.toNat := by rw [har_idx_eq]; exact hl_lt_mv
                                have hlm_or_inv : LmBit2Inv h ar' vs.lit_mark qw.toNat 0
                                    (k.toNat + 1) lm_or := by
                                  rw [hlm_or_eq, scan_lm_set_eq_of_idx hidx_eq scan_bv8_or2 hlk_lt
                                    (by rw [hlm_cur_len]; exact hk_lt_mv)]
                                  exact lmBit2Inv_or2 hlm hk_lt_mv hlm0_b0
                                refine wp_join_state (ts := [i32, i32])
                                  (α := BitVec 32 × BitVec 32) (fun (ml', md') => (ml', md', ()))
                                  (fun (ml', _) m'' => ScanMarkMem h vs ar' lm_or R_mk m'' ∧
                                    (ml' ≠ 0xFFFFFFFF#32 → ml'.toNat < 2 * h.cur_vars.toNat))
                                  ?_ ?_
                                · intro _ ⟨ml', md'⟩ m'' ⟨hm'', hml'⟩
                                  dsimp only [Blocks.get, id_eq] at hm'' ⊢; sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact hJinc (ml', md', fc, lm_or) _
                                          ⟨hfc_le, hml', hlm_or_inv, hm''⟩
                                · intro _ hJupd; sym =>
                                    fsteps_nogrp
                                    all_goals ftactic =>
                                      first
                                      | exact hJupd (ml, md) _
                                          ⟨by unfold ScanMarkMem; framecalc, hml_lt⟩
                                      | exact hJupd (_, _) _ ⟨by unfold ScanMarkMem; framecalc,
                                          fun _ => by rw [← hl_norm]; exact hl_lt_cv'⟩
        · ftactic =>
            exact hJpost (ml, md, fc, k, lm) m'
              ⟨hk_le, hlm, fun _ => (by omega : k.toNat = csz.toNat), hml_lt, hm'⟩

private noncomputable def scanMpDjBody (h : FullHdr) (csz dr : BitVec 32)
    (J_dj_post : Cont [i32, Ty.bool, i32]) : Expr Val Cont [i32] :=
  scanMpDjSub h.arena h.lit_mark csz dr (J_dj_post, ())

private theorem scan_dj_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {h : FullHdr} {vs : ArrVals} {R_dj : Mem 64 → Prop}
    {F_cur : List (List Nat)} {ar' : List (BitVec 32)} {lm : List (BitVec 8)}
    {dr csz : BitVec 32} {mp : Mem 64} {J_dj_post : Cont [i32, Ty.bool, i32]}
    (hhb : FactorHdrBounds h) (har_len : vs.arena.length = h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (har'_l : ar'.length = h.arena_cap.toNat) (hlm_l : lm.length = 2 * h.max_vars.toNat)
    (har_ce : ar'[dr.toNat + 2]? = vs.arena[dr.toNat + 2]? ∧
      ∀ j < arenaClauseSize vs.arena dr.toNat,
        ar'[dr.toNat + 3 + j]? = vs.arena[dr.toNat + 3 + j]?)
    (hdr_ref : dr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hdr_ng : arenaClauseGarb vs.arena dr.toNat = false)
    (hcsz_dr : csz.toNat = arenaClauseSize vs.arena dr.toNat)
    (hm_dj : (array (t := i32) h.arena ar' ⋆ array (t := i8) h.lit_mark lm ⋆ R_dj) mp)
    (hJ_post : ∀ (cand : BitVec 32) (ok : Bool) (dj : BitVec 32),
      (ok = true → cand ≠ 0xFFFFFFFF#32 → cand.toNat < 2 * h.cur_vars.toNat ∧
        (lm[cand.toNat]?.getD 0#8 &&& 5#8) = 0#8) → J_dj_post (cand, ok, dj, ()) mp)
    (e : Expr Val Cont [i32])
    (he : e = scanMpDjBody h csz dr J_dj_post) : wp Γ Q X e mp := by
  subst he
  unfold scanMpDjBody
  have har_le := hhb.arena_len_le; have har_lt := hhb.arena_cap_lt
  have hmv_lt := hhb.max_vars_lt; have hcv_le := hhb.cur_vars_le
  unfold dimacsBound at har_lt hmv_lt
  have hwf := ha.refs_wf dr.toNat hdr_ref
  refine wp_while_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
    (fun (cand, dj) => (cand, dj, ())) (fun (_, dj) => csz.toNat - dj.toNat)
    (fun (cand, dj) m' => m' = mp ∧ dj.toNat ≤ csz.toNat ∧
      (cand ≠ 0xFFFFFFFF#32 → cand.toNat < 2 * h.cur_vars.toNat ∧
        (lm[cand.toNat]?.getD 0#8 &&& 5#8) = 0#8)) ?_ ?_
  · intro J_dj hJ_dj; sym =>
      fsteps_nogrp
      · ftactic =>
          exact hJ_dj (0xFFFFFFFF#32, 0#32) mp ⟨rfl, Nat.zero_le _, fun hne => absurd rfl hne⟩
  · intro J_dj ⟨cand, dj⟩ m' ⟨hm', hdj_le, hcand_ok⟩ ih_dj
    rcases hm' with rfl; dsimp only [Blocks.get, id_eq] at hm_dj ⊢
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hdj_lt : dj.toNat < csz.toNat := hc
          have ⟨hk_ar, har_j_lt, har_norm_lt, hdl_get, hdl_norm, hdl_cv', hdl_mv, hdj1, _⟩ :=
            scan_clause_lit_step hhb har_len ha har'_l hdr_ref hdr_ng hcsz_dr
              (fun t ht => har_ce.2 t (hcsz_dr ▸ ht)) hdj_lt
          let dl := ar'[(BitVec.setWidth 64 dr + 3#64 + BitVec.setWidth 64 dj).toNat]'hk_ar
          have hdl_lm : (BitVec.setWidth 64 dl).toNat < lm.length := by
            rw [hlm_l, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hdl_mv
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join_state (ts := [i32, Ty.bool]) (α := BitVec 32 × Bool)
                  (fun (cand', ok') => (cand', ok', ()))
                  (fun (cand', _) m'' => m'' = m' ∧
                    (cand' ≠ 0xFFFFFFFF#32 → cand'.toNat < 2 * h.cur_vars.toNat ∧
                      (lm[cand'.toNat]?.getD 0#8 &&& 5#8) = 0#8)) ?_ ?_
                · intro _ ⟨cand', ok'⟩ m'' ⟨hm'', hok'⟩
                  rcases hm'' with rfl; dsimp only [Blocks.get, id_eq]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact ih_dj (cand', dj + 1#32) m'' (by dsimp only; rw [hdj1]; omega)
                          ⟨rfl, by rw [hdj1]; omega, hok'⟩
                · intro J_next hJ_next; sym =>
                    fsteps_nogrp
                    · ftactic => exact fun hf => absurd hf (by decide)
                    · ftactic => exact fun hf => absurd hf (by decide)
                    · ftactic =>
                        have hlm_dl' : (ar'[dr.toNat + dj.toNat + 3]'har_norm_lt).toNat <
                            lm.length := by rw [← hdl_norm, hlm_l]; exact hdl_mv
                        have h5z : (BitVec.setWidth 32 lm[dl.toNat] &&& 5#32) = 0#32 := by
                          simpa only [← hdl_norm] using (by assumption : (BitVec.setWidth 32
                            lm[(ar'[dr.toNat + dj.toNat + 3]'har_norm_lt).toNat] &&& 5#32) = 0#32)
                        have h5_8 : (lm[dl.toNat]?.getD 0#8 &&& 5#8) = 0#8 := by
                          rw [List.getElem?_eq_getElem (by rw [hlm_l]; exact hdl_mv),
                            Option.getD_some]
                          exact (by decide : ∀ x : BitVec 8,
                            (BitVec.setWidth 32 x &&& 5#32) = 0#32 → (x &&& 5#8) = 0#8) _ h5z
                        exact hJ_next (ar'[dr.toNat + dj.toNat + 3], true) m'
                          ⟨rfl, fun _ => by rw [← hdl_norm]; exact ⟨hdl_cv', h5_8⟩⟩
                    · ftactic => exact hJ_next (cand, true) m' ⟨rfl, hcand_ok⟩
      · ftactic => exact fun _ => hcand_ok

private noncomputable def scanMpPushBody (h : FullHdr) (maxLits init_lits : BitVec 64)
    (tk1 mp1 : BitVec 64) (nql_m ncntd_m nnou_m dr cand : BitVec 32) (ok : Bool)
    (J_mp : Cont [i32, i32, i64, i64, i32]) : Expr Val Cont [i32] :=
  scanMpPushSub init_lits h.arena h.lit_mark h.wsort h.work_stk1 h.flags h.work_stk2
    maxLits h.max_vars (J_mp, ()) nql_m ncntd_m nnou_m dr mp1 tk1 cand ok

private noncomputable def ScanMpPushFinInv (init_lits : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (lm0 : List (BitVec 8)) (R_mp : Mem 64 → Prop) :
    BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 32) × List (BitVec 32) ×
      List (BitVec 32) × List (BitVec 32) × List (BitVec 8) → Mem 64 → Prop :=
  fun (nq, nc, nn, ar', ws', ws1', ws2', lm') m' =>
    ScanArState h vs nq.toNat ws2' ar' ∧ ScanCandsOk h init_lits nc.toNat ws1' ∧
    ws'.length = 2 * h.max_vars.toNat ∧ ScanLmBit4Inv h lm0 ws2' 0 nn.toNat lm' ∧
    ScanMpPushMem h vs.flags lm' ar' ws' ws1' ws2' R_mp m'

private theorem scan_mp_push_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {maxLits init_lits : BitVec 64} {h : FullHdr} {vs : ArrVals} {R_mp : Mem 64 → Prop}
    {F_cur : List (List Nat)} {ar_m ws_m ws1_m ws2_m : List (BitVec 32)}
    {lm0 lm_m : List (BitVec 8)} {nql_m ncntd_m nnou_m dr cand : BitVec 32} {ok : Bool}
    {tk1 mp1 : BitVec 64} {mp : Mem 64} {J_mp : Cont [i32, i32, i64, i64, i32]}
    (hhb : FactorHdrBounds h) (hfl_l : vs.flags.length = h.max_vars.toNat)
    (hml : maxLits.toNat = 2 * h.max_vars.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (har_m : ScanArState h vs nql_m.toNat ws2_m ar_m)
    (hcands_m : ScanCandsOk h init_lits ncntd_m.toNat ws1_m)
    (hws_m : ws_m.length = 2 * h.max_vars.toNat)
    (hlm4_m : ScanLmBit4Inv h lm0 ws2_m 0 nnou_m.toNat lm_m)
    (hdr_ref : dr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hdr_nbvaq : (ar_m[dr.toNat]?.getD 0#32 &&& 0x02000000#32) = 0#32)
    (hcand_ok : ok = true → cand ≠ 0xFFFFFFFF#32 → cand.toNat < 2 * h.cur_vars.toNat ∧
      (lm_m[cand.toNat]?.getD 0#8 &&& 5#8) = 0#8)
    (hm_mp : ScanMpPushMem h vs.flags lm_m ar_m ws_m ws1_m ws2_m R_mp mp)
    (hJ_mp : ∀ (nql' ncntd' nnou' : BitVec 32) (ar' ws' ws1' ws2' : List (BitVec 32))
      (lm' : List (BitVec 8)) (m' : Mem 64),
      ScanArState h vs nql'.toNat ws2' ar' → ScanCandsOk h init_lits ncntd'.toNat ws1' →
      ws'.length = 2 * h.max_vars.toNat → ScanLmBit4Inv h lm0 ws2' 0 nnou'.toNat lm' →
      ScanMpPushMem h vs.flags lm' ar' ws' ws1' ws2' R_mp m' →
      J_mp (nql', ncntd', tk1, mp1, nnou', ()) m')
    (e : Expr Val Cont [i32])
    (he : e = scanMpPushBody h maxLits init_lits tk1 mp1 nql_m ncntd_m nnou_m dr cand ok J_mp) :
    wp Γ Q X e mp := by
  subst he
  unfold scanMpPushBody
  have hmv_lt := hhb.max_vars_lt; have hcv_le := hhb.cur_vars_le
  have har_le := hhb.arena_len_le; have har_lt := hhb.arena_cap_lt
  unfold dimacsBound at hmv_lt har_lt
  have hwf := ha.refs_wf dr.toNat hdr_ref
  refine wp_join_state (ts := [i32, i32, i32]) (α := BitVec 32 × BitVec 32 × BitVec 32 ×
      List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 8))
    (fun (nq, nc, nn, _, _, _, _, _) => (nq, nc, nn, ()))
    (ScanMpPushFinInv init_lits h vs lm0 R_mp) ?_ ?_
  · intro _ ⟨nq, nc, nn, ar', ws', ws1', ws2', lm'⟩ m' ⟨har', hc', hws', hlm', hm'⟩
    dsimp only [Blocks.get, id_eq]; sym =>
      fsteps_nogrp
      · ftactic => exact hJ_mp nq nc nn ar' ws' ws1' ws2' lm' m' har' hc' hws' hlm' hm'
  · intro Js_fin hJs_fin; unfold ScanMpPushMem at hm_mp; sym =>
      fsteps_nogrp
      · ftactic =>
          have hok_t : ok = true := by assumption
          have hcand_ne : cand ≠ 0xFFFFFFFF#32 := by assumption
          have ⟨hcand_cv, hcand_b5⟩ := hcand_ok hok_t hcand_ne
          have hcand_mv : cand.toNat < 2 * h.max_vars.toNat := by omega
          have hfl_lt : (cand >>> 1#32).toNat < vs.flags.length := by
            rw [hfl_l]; exact scan_bv32_shr1_lt hcand_mv
          have hule : cand.toNat ≤ init_lits.toNat := by have := cand.isLt; omega
          apply wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32) × List (BitVec 8))
            (fun (nn', _, _) => (nn', ())) (fun (nn', ws2_1, lm_1) m1 =>
              ScanArState h vs nql_m.toNat ws2_1 ar_m ∧
              ScanLmBit4Inv h lm0 ws2_1 0 nn'.toNat lm_1 ∧
              ScanMpPushMem h vs.flags lm_1 ar_m ws_m ws1_m ws2_1 R_mp m1) ?_ ?_
          · intro _ ⟨nn', ws2_1, lm_1⟩ m1 ⟨har_1, hlm4_1, hm1⟩
            unfold ScanMpPushMem at hm1
            dsimp only [Blocks.get, id_eq] at hm1 ⊢
            have hdr_cap : dr.toNat < h.arena_cap.toNat := by omega
            have hdr_ar : dr.toNat < ar_m.length := by rw [har_1.1]; exact hdr_cap
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i _ ar_bvaq har_bvaq _ hm1_b
                  have har_bvaq_eq : ar_bvaq =
                      ar_m.set dr.toNat (ar_m[dr.toNat]?.getD 0#32 ||| 0x02000000#32) := by
                    rw [har_bvaq, scan_ar_set_bvaq_eq rfl hdr_ar hdr_ar]
                  have hm1_b' := hm1_b; rw [har_bvaq_eq] at hm1_b'; clear hm1_b
                  apply wp_join_state (ts := [i32])
                    (α := BitVec 32 × List (BitVec 32) × List (BitVec 32))
                    (fun (nq', _, _) => (nq', ())) (fun (nq', ar_2, ws2_2) m2 =>
                      ScanArState h vs nq'.toNat ws2_2 ar_2 ∧
                      ScanLmBit4Inv h lm0 ws2_2 0 nn'.toNat lm_1 ∧
                      ScanMpPushMem h vs.flags lm_1 ar_2 ws_m ws1_m ws2_2 R_mp m2) ?_ ?_
                  · intro _ ⟨nq', ar_2, ws2_2⟩ m2 ⟨har_2, hlm4_2, hm2⟩
                    unfold ScanMpPushMem at hm2
                    dsimp only [Blocks.get, id_eq] at hm2 ⊢
                    refine scan_cand_push_wp
                      (R_cp := array (t := i8) h.lit_mark lm_1 ⋆ array (t := i32) h.flags vs.flags ⋆
                        array (t := i32) h.arena ar_2 ⋆ array (t := i32) h.work_stk2 ws2_2 ⋆ R_mp)
                      (onDone := fun nc =>
                        Expr.jump (ts := [i32, i32, i32]) Js_fin
                          (Arg.var nq', Arg.var nc, Arg.var nn', ()))
                      hhb hml hws_m hcands_m hcand_cv hule (by framecalc using hm2) ?_ _ rfl
                    intro nc' ws_4 ws1_3 m4 hc_3 hws_4 hm4
                    have hm4_mp : ScanMpPushMem h vs.flags lm_1 ar_2 ws_4 ws1_3 ws2_2 R_mp m4 := by
                      unfold ScanMpPushMem; framecalc using hm4
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact hJs_fin (nq', nc', nn', ar_2, ws_4, ws1_3, ws2_2, lm_1) m4
                            ⟨har_2, hc_3, hws_4, hlm4_2, hm4_mp⟩
                  · intro Js_5 hJs_5; sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hnq_lt : nql_m.toNat < h.max_vars.toNat := by
                            have := nql_m.isLt; omega
                          have hnq_sw : (BitVec.setWidth 64 nql_m).toNat = nql_m.toNat := by
                            rw [BitVec.toNat_setWidth,
                              Nat.mod_eq_of_lt (by have := nql_m.isLt; omega)]
                          have hnq_ws2 : (BitVec.setWidth 64 nql_m).toNat < ws2_1.length := by
                            rw [hnq_sw, hlm4_1.2.1]; omega
                          have hnq1 := scan_add1_32 (x := nql_m) (by omega)
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i hm_ws2
                                refine hJs_5 (nql_m + 1#32, ar_bvaq, ws2_1.set nql_m.toNat dr) _
                                  ⟨?_, scanLmBit4Inv_set_ql_lo hlm4_1 hnq_lt dr, ?_⟩
                                · rw [hnq1, har_bvaq_eq]
                                  exact scanArState_push_lt har_1 hnq_lt hdr_ref hdr_cap hdr_nbvaq
                                · unfold ScanMpPushMem; rw [har_bvaq_eq, ← hnq_sw]
                                  framecalc using hm_ws2
                      · ftactic =>
                          have hnq_ge : h.max_vars.toNat ≤ nql_m.toNat := by omega
                          have hmv1 : (BitVec.setWidth 32 (h.max_vars + 1#64)).toNat =
                              h.max_vars.toNat + 1 := by
                            rw [BitVec.toNat_setWidth, BitVec.toNat_add,
                              show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega),
                              Nat.mod_eq_of_lt (by omega)]
                          refine hJs_5 (BitVec.setWidth 32 (h.max_vars + 1#64), ar_bvaq, ws2_1)
                            _ ⟨?_, hlm4_1, ?_⟩
                          · rw [hmv1, har_bvaq_eq]
                            exact scanArState_push_overflow har_1 hnq_ge hdr_ref hdr_cap hdr_nbvaq
                          · unfold ScanMpPushMem; rw [har_bvaq_eq]; framecalc using hm1_b'
          · intro Js_4 hJs_4; sym =>
              fsteps_nogrp
              · ftactic =>
                  have hnn_lt : nnou_m.toNat < h.max_vars.toNat := by have := nnou_m.isLt; omega
                  have hcand_lm : cand.toNat < lm_m.length := by rw [hlm4_m.1]; exact hcand_mv
                  have hidx_nn : (h.max_vars + BitVec.setWidth 64 nnou_m).toNat =
                      h.max_vars.toNat + nnou_m.toNat := by
                    rw [BitVec.toNat_add, BitVec.toNat_setWidth,
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                  have hws2_lt : (h.max_vars + BitVec.setWidth 64 nnou_m).toNat <
                      ws2_m.length := by rw [hlm4_m.2.1, hidx_nn]; omega
                  have hnn1 := scan_add1_32 (x := nnou_m) (by omega)
                  have hcand_b4 := (by decide : ∀ x : BitVec 8,
                    (x &&& 5#8) = 0#8 → (x &&& 4#8) = 0#8) _ hcand_b5
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i lm_nxt hlm_nxt _ _ _ _ _ _ _
                        refine hJs_4 (nnou_m + 1#32,
                            ws2_m.set (h.max_vars.toNat + nnou_m.toNat) cand, lm_nxt) _
                          ⟨scanArState_set_ql_hi har_m (by omega) cand,
                            ?_, by unfold ScanMpPushMem; rw [← hidx_nn]; framecalc⟩
                        rw [hnn1, hlm_nxt, scan_lm_set_eq_of_idx rfl scan_bv8_or4 hcand_lm hcand_lm]
                        exact scanLmBit4Inv_push hlm4_m hnn_lt hcand_mv hcand_b4
              · ftactic => exact hJs_4 (nnou_m, ws2_m, lm_m) _ ⟨har_m, hlm4_m, hm_mp⟩
      all_goals ftactic =>
        exact hJs_fin (nql_m, ncntd_m, nnou_m, ar_m, ws_m, ws1_m, ws2_m, lm_m) mp
          ⟨har_m, hcands_m, hws_m, hlm4_m, hm_mp⟩

private noncomputable def scanMpBody (maxLits init_lits tk0 moff mend : BitVec 64) (h : FullHdr)
    (qw csz nql0 ncntd0 : BitVec 32)
    (J_clr2 : Cont [i32, i32, i64, i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i32, i64, i64, i32]]) (fun Js_mp => Blocks.cons (fun p =>
    Expr.let_ (Op.mk (.cmp .ult i64 .bool) (Arg.var p.snd.snd.snd.fst, Arg.var mend, ()))
      fun p_1 => Expr.jnz (Arg.var p_1.fst)
      (eMulAdd (Arg.var h.watch_stk) (Arg.var p.snd.snd.snd.fst) fun p_3 =>
       Expr.load i32 (Arg.var p_3) fun dr =>
       Expr.let_ (Op.mk (.add i64) (Arg.var p.snd.snd.snd.fst, Arg.imm 1#64, ())) fun p_4 =>
       Expr.let_ (Op.mk (.and i32) (Arg.var dr, Arg.imm 2147483648#32, ())) fun p_5 =>
       Expr.let_ (Op.mk (.cmp .ne i32 .bool) (Arg.var p_5.fst, Arg.imm 0#32, ())) fun p_6 =>
       Expr.jnz (Arg.var p_6.fst)
         (Expr.jump Js_mp.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
           Arg.var p_4.fst, Arg.var p.snd.snd.snd.snd.fst, ()))
         (Expr.let_ (Op.mk (.cmp .eq i32 .bool) (Arg.var dr, Arg.var qw, ())) fun p_7 =>
          Expr.jnz (Arg.var p_7.fst)
            (Expr.jump Js_mp.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
              Arg.var p_4.fst, Arg.var p.snd.snd.snd.snd.fst, ()))
            (Expr.let_ (Op.mk (.add i64) (Arg.var p.snd.snd.fst, Arg.imm 1#64, ())) fun p_8 =>
             eZextMulAdd (Arg.var h.arena) (Arg.var dr) fun p_11 =>
             Expr.load i32 (Arg.var p_11) fun ld_1 =>
             Expr.let_ (Op.mk (.or i32) (Arg.imm 524288#32, Arg.imm 4194304#32, ())) fun p_12 =>
             Expr.let_ (Op.mk (.or i32) (Arg.var p_12.fst, Arg.imm 33554432#32, ())) fun p_13 =>
             Expr.let_ (Op.mk (.and i32) (Arg.var ld_1, Arg.var p_13.fst, ())) fun p_14 =>
             Expr.let_ (Op.mk (.cmp .ne i32 .bool) (Arg.var p_14.fst, Arg.imm 0#32, ()))
               fun p_15 => Expr.jnz (Arg.var p_15.fst)
               (Expr.jump Js_mp.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p_8.fst,
                 Arg.var p_4.fst, Arg.var p.snd.snd.snd.snd.fst, ()))
               (Expr.let_ (Op.mk (.zext 32 64) (Arg.var dr, ())) fun p_16 =>
                Expr.let_ (Op.mk (.add i64) (Arg.var p_16.fst, Arg.imm 2#64, ())) fun p_17 =>
                eMulAdd (Arg.var h.arena) (Arg.var p_17.fst) fun p_19 =>
                Expr.load i32 (Arg.var p_19) fun ld_18 =>
                Expr.let_ (Op.mk (.cmp .ne i32 .bool) (Arg.var ld_18, Arg.var csz, ()))
                  fun p_70 => Expr.jnz (Arg.var p_70.fst)
                  (Expr.jump Js_mp.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p_8.fst,
                    Arg.var p_4.fst, Arg.var p.snd.snd.snd.snd.fst, ()))
                  (Expr.group (sig := [[i32, Ty.bool, i32]]) (fun _Js_dj_post => Blocks.cons
                     (fun p_71 => scanMpPushBody h maxLits init_lits p_8.fst p_4.fst p.fst
                       p.snd.fst p.snd.snd.snd.snd.fst dr p_71.fst p_71.snd.fst Js_mp.fst)
                     Blocks.nil)
                     (fun Js_dj_post => scanMpDjBody h csz dr Js_dj_post.fst))))))
      (scanMpClr4Body h p.fst p.snd.fst p.snd.snd.fst p.snd.snd.snd.snd.fst J_clr2))
    Blocks.nil) (fun Js_mp => Expr.jump Js_mp.fst (Arg.var nql0, Arg.var ncntd0, Arg.var tk0,
    Arg.var moff, Arg.imm 0#32, ()))

private noncomputable def ScanMpLoopInv (F_cur : List (List Nat)) (hp ant' init_lits moff mend :
    BitVec 64) (h : FullHdr) (vs : ArrVals) (min_l : Nat) (lm0 : List (BitVec 8))
    (R : Mem 64 → Prop) :
    BitVec 32 × BitVec 32 × BitVec 64 × BitVec 64 × BitVec 32 × List (BitVec 32) ×
      List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 8) → Mem 64 → Prop :=
  fun (nq, nc, _, mp_o, nn, ar_m, ws_m, ws1_m, ws2_m, lm_m) mj =>
    moff.toNat ≤ mp_o.toNat ∧ mp_o.toNat ≤ mend.toNat ∧
    FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk min_l
      mp_o.toNat (mend.toNat - mp_o.toNat) ∧
    ScanArState h vs nq.toNat ws2_m ar_m ∧ ScanCandsOk h init_lits nc.toNat ws1_m ∧
    ws_m.length = 2 * h.max_vars.toNat ∧ ScanLmBit4Inv h lm0 ws2_m 0 nn.toNat lm_m ∧
    SM hp ant' h vs lm_m ar_m ws_m ws1_m ws2_m R mj

private theorem scan_mp_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp ant' maxLits init_lits tk0 moff mend : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop}
    {F_cur : List (List Nat)} {ar0 ws0 ws1_0 ws2_0 : List (BitVec 32)} {lm0 : List (BitVec 8)}
    {min_l : Nat} {qw csz nql0 ncntd0 : BitVec 32} {mp : Mem 64}
    {J_clr2 : Cont [i32, i32, i64, i32]}
    (hhb : FactorHdrBounds h) (hlen : ArrLensOk h factorScanArrs vs)
    (hml : maxLits.toNat = 2 * h.max_vars.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hmend_le : mend.toNat ≤ h.wlen.toNat) (hmoff_le : moff.toNat ≤ mend.toNat)
    (hs_init : FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      min_l moff.toNat (mend.toNat - moff.toNat))
    (har0 : ScanArState h vs nql0.toNat ws2_0 ar0)
    (hcands0 : ScanCandsOk h init_lits ncntd0.toNat ws1_0)
    (hws0 : ws0.length = 2 * h.max_vars.toNat)
    (hlm0_len : lm0.length = 2 * h.max_vars.toNat)
    (hlm0_b4 : ∀ l < 2 * h.max_vars.toNat, (lm0[l]?.getD 0#8 &&& 4#8) = 0#8)
    (hmp : SM hp ant' h vs lm0 ar0 ws0 ws1_0 ws2_0 R mp)
    (hJ_clr2 : ∀ (nql' ncntd' : BitVec 32) (tk' : BitVec 64) (j_u : BitVec 32)
      (ar' ws' ws1' ws2' : List (BitVec 32)) (m' : Mem 64),
      ScanArState h vs nql'.toNat ws2' ar' → ScanCandsOk h init_lits ncntd'.toNat ws1' →
      ws'.length = 2 * h.max_vars.toNat →
      SM hp ant' h vs lm0 ar' ws' ws1' ws2' R m' → J_clr2 (nql', ncntd', tk', j_u, ()) m')
    (e : Expr Val Cont [i32])
    (he : e = scanMpBody maxLits init_lits tk0 moff mend h qw csz nql0 ncntd0 J_clr2) :
    wp Γ Q X e mp := by
  subst he
  unfold scanMpBody
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hws_k_l : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have har_le := hhb.arena_len_le; have har_lt := hhb.arena_cap_lt
  have hwlen_le := hhb.wlen_le; have hwcap_lt := hhb.wcap_lt
  unfold dimacsBound at har_lt hwcap_lt
  refine wp_while_state (ts := [i32, i32, i64, i64, i32])
    (α := BitVec 32 × BitVec 32 × BitVec 64 × BitVec 64 × BitVec 32 × List (BitVec 32) ×
      List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 8))
    (fun (nq, nc, tk, mp_o, nn, _, _, _, _, _) => (nq, nc, tk, mp_o, nn, ()))
    (fun (_, _, _, mp_o, _, _, _, _, _, _) => mend.toNat - mp_o.toNat)
    (ScanMpLoopInv F_cur hp ant' init_lits moff mend h vs min_l lm0 R) ?_ ?_
  · intro J_mp hJ_mp; sym =>
      fsteps_nogrp
      · ftactic =>
          exact hJ_mp (nql0, ncntd0, tk0, moff, 0#32, ar0, ws0, ws1_0, ws2_0, lm0) mp
            ⟨Nat.le_refl _, hmoff_le, hs_init, har0, hcands0, hws0,
              scanLmBit4Inv_init hlm0_len har0.2.1, hmp⟩
  · intro J_mp ⟨nql_m, ncntd_m, tk_m, mp_m, nnou_m, ar_m, ws_m, ws1_m, ws2_m, lm_m⟩ mj
      ⟨hmp_lo, hmp_hi, hs, har_m, hcands_m, hws_m, hlm4_m, hm_m⟩ ih_mp
    dsimp only [Blocks.get, id_eq]
    have hm_m_wa : (array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena ar_m ⋆
        (Eq ((h.set_ant_sz ant').At hp) ⋆ array (t := i8) h.values vs.values ⋆
          array (t := i8) h.lit_mark lm_m ⋆ array (t := i32) h.flags vs.flags ⋆
          array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.repr vs.repr ⋆
          array (t := i32) h.wsort ws_m ⋆ array (t := i32) h.work_stk1 ws1_m ⋆
          array (t := i32) h.work_stk2 ws2_m ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
          R)) mj := by
      unfold SM at hm_m; framecalc
    have step_skip : ∀ (tk' : BitVec 64), mp_m.toNat < mend.toNat →
        FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk min_l
          (mp_m.toNat + 1) (mend.toNat - (mp_m.toNat + 1)) →
        J_mp (nql_m, ncntd_m, tk', mp_m + 1#64, nnou_m, ()) mj := by
      intro tk' _ hs'
      have h1 := scan_add1_64 (x := mp_m) (by have := mend.isLt; omega)
      exact ih_mp (nql_m, ncntd_m, tk', mp_m + 1#64, nnou_m, ar_m, ws_m, ws1_m, ws2_m, lm_m) mj
        (by dsimp only; rw [h1]; omega)
        ⟨by rw [h1]; omega, by rw [h1]; omega, by rw [h1]; exact hs',
          har_m, hcands_m, hws_m, hlm4_m, hm_m⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hmp_lt : mp_m.toNat < mend.toNat := by assumption
          exact step_skip tk_m hmp_lt (scan_bin_slice_next hs hmp_lt (by rw [hws_k_l]; omega) hc)
      · ftactic =>
          have hmp_lt : mp_m.toNat < mend.toNat := by assumption
          exact step_skip tk_m hmp_lt
            (scan_occ_slice_info hs hmp_lt (by rw [hws_k_l]; omega) (by assumption)).2
      · ftactic =>
          have hmp_lt : mp_m.toNat < mend.toNat := by assumption
          have hmp_ws : mp_m.toNat < vs.watch_stk.length := by rw [hws_k_l]; omega
          have hmp1 := scan_add1_64 (x := mp_m) (by have := mend.isLt; omega)
          have ⟨hdr_ref, hs_nxt⟩ := scan_occ_slice_info hs hmp_lt hmp_ws (by assumption)
          have hwf := ha.refs_wf _ hdr_ref
          have hsw : (BitVec.setWidth 64 vs.watch_stk[mp_m.toNat]).toNat =
              vs.watch_stk[mp_m.toNat].toNat := by
            rw [BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (by have := vs.watch_stk[mp_m.toNat].isLt; omega)]
          have hdr_ar : (BitVec.setWidth 64 vs.watch_stk[mp_m.toNat]).toNat < ar_m.length := by
            rw [har_m.1, hsw]; omega
          sym =>
            fsteps_nogrp
            · ftactic => exact step_skip (tk_m + 1#64) hmp_lt hs_nxt
            · ftactic =>
                have hand0_raw : (ar_m[(BitVec.setWidth 64 vs.watch_stk[mp_m.toNat]).toNat] &&&
                    0x02480000#32) = 0#32 := by assumption
                have hand0 : (ar_m[vs.watch_stk[mp_m.toNat].toNat]?.getD 0#32 &&&
                    0x02480000#32) = 0#32 := by
                  rw [List.getElem?_eq_getElem (by rw [← hsw]; exact hdr_ar), Option.getD_some]
                  simpa only [hsw] using hand0_raw
                have ⟨hdr_ng, hdr_nbvaq⟩ :=
                  scanArState_garb_false_of_and_0248 har_len har_le ha har_m hdr_ref hand0
                have hdr_ar2 : (BitVec.setWidth 64 vs.watch_stk[mp_m.toNat] + 2#64).toNat <
                    ar_m.length := by
                  rw [har_m.1, BitVec.toNat_add, hsw, show (2#64).toNat = 2 from rfl,
                    Nat.mod_eq_of_lt (by omega)]; omega
                sym =>
                  fsteps_nogrp
                  · ftactic => exact step_skip (tk_m + 1#64) hmp_lt hs_nxt
                  · ftactic =>
                      clear hm_m_wa
                      have hget_ar : ar_m[vs.watch_stk[mp_m.toNat].toNat + 2]?.getD 0#32 = csz := by
                        rw [List.getElem?_eq_getElem (by rw [har_m.1]; omega), Option.getD_some]
                        exact hc
                      have har_ce := scanArState_clause_eq ha har_le har_m hdr_ref
                      have hcsz_dr : csz.toNat =
                          arenaClauseSize vs.arena vs.watch_stk[mp_m.toNat].toNat := by
                        unfold arenaClauseSize; rw [← har_ce.1, hget_ar]
                      refine wp_join_state (ts := [i32, Ty.bool, i32])
                        (α := BitVec 32 × Bool × BitVec 32) (fun (c, ok, d) => (c, ok, d, ()))
                        (fun (c, ok, _) m' => m' = mj ∧ (ok = true → c ≠ 0xFFFFFFFF#32 →
                          c.toNat < 2 * h.cur_vars.toNat ∧
                          (lm_m[c.toNat]?.getD 0#8 &&& 5#8) = 0#8)) ?_ ?_
                      · intro _ ⟨cand, ok, _⟩ m' ⟨hm_eq, hcand_ok⟩
                        subst hm_eq; dsimp only [Blocks.get, id_eq]
                        refine scan_mp_push_wp
                          (R_mp := Eq ((h.set_ant_sz ant').At hp) ⋆
                            array (t := i8) h.values vs.values ⋆
                            array (t := i32) h.watch_vec vs.watch_vec ⋆
                            array (t := i32) h.repr vs.repr ⋆
                            array (t := i32) h.watch_stk vs.watch_stk ⋆
                            array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R)
                          hhb hfl_len hml ha har_m hcands_m hws_m hlm4_m hdr_ref
                          hdr_nbvaq hcand_ok
                          (by unfold ScanMpPushMem; unfold SM at hm_m; framecalc)
                          (fun nql' ncntd' nnou' ar' ws' ws1' ws2' lm' m' har' hc' hws' hlm' hm' =>
                            ih_mp (nql', ncntd', tk_m + 1#64, mp_m + 1#64, nnou', ar', ws', ws1',
                              ws2', lm') m' (by dsimp only; rw [hmp1]; omega)
                              ⟨by rw [hmp1]; omega, by rw [hmp1]; omega,
                                by rw [hmp1]; exact hs_nxt, har', hc', hws', hlm',
                                by unfold SM; unfold ScanMpPushMem at hm'; framecalc⟩)
                          _ rfl
                      · intro Js_dj_post hJs_dj_post; dsimp only [Blocks.get, id_eq]
                        refine scan_dj_loop_wp
                          (R_dj := Eq ((h.set_ant_sz ant').At hp) ⋆
                            array (t := i8) h.values vs.values ⋆
                            array (t := i32) h.flags vs.flags ⋆
                            array (t := i32) h.watch_vec vs.watch_vec ⋆
                            array (t := i32) h.repr vs.repr ⋆
                            array (t := i32) h.watch_stk vs.watch_stk ⋆
                            array (t := i32) h.wsort ws_m ⋆
                            array (t := i32) h.work_stk1 ws1_m ⋆
                            array (t := i32) h.work_stk2 ws2_m ⋆
                            array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R)
                          hhb har_len ha har_m.1 hlm4_m.1 har_ce hdr_ref hdr_ng
                          hcsz_dr
                          (by unfold SM at hm_m; framecalc)
                          (fun cand ok dj hcand_ok =>
                            hJs_dj_post (cand, ok, dj) mj ⟨rfl, hcand_ok⟩) _ rfl
      · ftactic =>
          clear hm_m_wa
          refine scan_clr_lm4_wp
            (R_c4 := Eq ((h.set_ant_sz ant').At hp) ⋆ array (t := i8) h.values vs.values ⋆
              array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
              array (t := i32) h.repr vs.repr ⋆ array (t := i32) h.arena ar_m ⋆
              array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort ws_m ⋆
              array (t := i32) h.work_stk1 ws1_m ⋆
              array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R)
            hhb hlm0_len hlm0_b4 hlm4_m
            (by unfold SM at hm_m; framecalc)
            (fun j_u m' hm' =>
              hJ_clr2 nql_m ncntd_m tk_m j_u ar_m ws_m ws1_m ws2_m m' har_m hcands_m hws_m
                (by unfold SM; framecalc))
            _ rfl

private theorem scan_max_lits_toNat {h : FullHdr} (hb : FactorHdrBounds h) :
    (h.max_vars <<< 1#64).toNat = 2 * h.max_vars.toNat := by
  have hmv := hb.max_vars_lt; unfold dimacsBound at hmv
  change (h.max_vars <<< (1 : Nat)).toNat = 2 * h.max_vars.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem scan_qi_ant_tail_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp ant1 tu' : BitVec 64} {nql' ncntd' qi : BitVec 32}
    {h : FullHdr} {R_ant : Mem 64 → Prop} {m_e : Mem 64}
    {J_clean J_qi : Cont [i32, i32, i32, i64]}
    (hm1 : (Eq ((h.set_ant_sz ant1).At hp) ⋆ R_ant) m_e)
    (hBrk : ∀ ant2 m_s, (Eq ((h.set_ant_sz ant2).At hp) ⋆ R_ant) m_s →
      J_clean (nql', ncntd', qi, 0#64, ()) m_s)
    (hNxt : ∀ ant2 m_s, (Eq ((h.set_ant_sz ant2).At hp) ⋆ R_ant) m_s →
      J_qi (nql', ncntd', qi + 1#32, 0#64, ()) m_s) :
    wp Γ Q X (scanQiAntTailSub hp (J_clean, ()) (J_qi, ()) qi nql' ncntd' tu') m_e := by
  unfold scanQiAntTailSub
  apply wp_join_state1 (id : BitVec 64 → _)
    (fun _ m'' => (Eq ((h.set_ant_sz ant1).At hp) ⋆ R_ant) m'')
  · intro _ ant2 m'' hm2
    dsimp only [id_eq, Blocks.get]
    dsimp only [FullHdr.set_ant_sz] at hm2
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i m_s hm_s
          exact hBrk ant2 m_s (by dsimp only [FullHdr.set_ant_sz]; framecalc using hm_s)
      · ftactic =>
          rename_i m_s hm_s
          exact hNxt ant2 m_s (by dsimp only [FullHdr.set_ant_sz]; framecalc using hm_s)
  · intro _ _
    dsimp only [FullHdr.set_ant_sz] at hm1
    sym =>
      fsteps_nogrp
      all_goals ftactic => exact hm1

private theorem scan_qi_iter_slice_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp init_lits scr_p ticks : BitVec 64} {row_off cur_qn nql ncntd qi : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R R_sb : Mem 64 → Prop} {m_qi : Mem 64}
    {J_clean : Cont [i32, i32, i32, i64]}
    {kAntTail : BitVec 32 → BitVec 32 → BitVec 64 → Expr Val Cont [i32]}
    {kBin kLarge : BitVec 32 → Tup Cont [[i32, i32, i64]] → Expr Val Cont [i32]}
    (hsb_l : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hsc_lt : h.scratch_cap.toNat < 2 ^ 30)
    (hsc_bd : row_off.toNat + cur_qn.toNat ≤ h.scratch_cap.toNat)
    (hm_sb : (array (t := i32) scr_p vs.scratch_buf ⋆ R_sb) m_qi)
    (hEnd : Unit → J_clean (nql, ncntd, qi, ticks, ()) m_qi)
    (hAnt : qi.toNat < cur_qn.toNat → ∀ (nql' ncntd' : BitVec 32)
      (tu' : BitVec 64) (m_e : Mem 64),
      ScanAntInv hp init_lits h vs R (nql', ncntd', tu', ()) m_e →
      wp Γ Q X (kAntTail nql' ncntd' tu') m_e)
    (hBin : qi.toNat < cur_qn.toNat → ∀ (hidx_lt : row_off.toNat + qi.toNat <
        vs.scratch_buf.length) (J_end : Cont [i32, i32, i64]),
      (∀ (st : Tup Val [i32, i32, i64]) (m_e : Mem 64),
        ScanAntInv hp init_lits h vs R st m_e → J_end st m_e) →
      (vs.scratch_buf[row_off.toNat + qi.toNat]'hidx_lt &&& 2147483648#32) ≠ 0#32 →
      wp Γ Q X (kBin (vs.scratch_buf[row_off.toNat + qi.toNat]'hidx_lt) (J_end, ())) m_qi)
    (hLarge : qi.toNat < cur_qn.toNat → ∀ (hidx_lt : row_off.toNat + qi.toNat <
        vs.scratch_buf.length) (J_end : Cont [i32, i32, i64]),
      (∀ (st : Tup Val [i32, i32, i64]) (m_e : Mem 64),
        ScanAntInv hp init_lits h vs R st m_e → J_end st m_e) →
      (vs.scratch_buf[row_off.toNat + qi.toNat]'hidx_lt &&& 2147483648#32) = 0#32 →
      wp Γ Q X (kLarge (vs.scratch_buf[row_off.toNat + qi.toNat]'hidx_lt) (J_end, ())) m_qi) :
    wp Γ Q X (scanQiIterSlice row_off cur_qn scr_p (J_clean, ()) nql ncntd qi ticks
      kAntTail kBin kLarge) m_qi := by
  unfold scanQiIterSlice
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hqi_lt : qi.toNat < cur_qn.toNat := hc
        have hidx_lt : row_off.toNat + qi.toNat < vs.scratch_buf.length := by
          rw [hsb_l]; omega
        have hadd_eq : (row_off + qi).toNat = row_off.toNat + qi.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        have hadd_lt : (row_off + qi).toNat < vs.scratch_buf.length := by
          rw [hadd_eq]; exact hidx_lt
        sym =>
          fsteps_nogrp
          · ftactic =>
              apply wp_join_state (id : Tup Val [i32, i32, i64] → _)
                (ScanAntInv hp init_lits h vs R)
              · intro _ ⟨nql', ncntd', tu', ⟨⟩⟩ m_e hinv_e
                dsimp only [id_eq, Blocks.get]
                exact hAnt hqi_lt nql' ncntd' tu' m_e hinv_e
              · intro J_end hJ_end
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hBin hqi_lt hidx_lt J_end hJ_end hc
                  · ftactic =>
                      exact hLarge hqi_lt hidx_lt J_end hJ_end hc
    · ftactic => exact hEnd ()

private theorem scan_qi_bin_slice_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec)
    {ticks : BitVec 64} {qw : BitVec 32} {h : FullHdr} {vs : ArrVals}
    {R_br : Mem 64 → Prop} {m_qi : Mem 64}
    {kBinLoop : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hb : FactorHdrBounds h) (hlen : ArrLensOk h factorScanArrs vs)
    (hq_cv : (qw &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hlay_q : watchOff vs.watch_vec (qw &&& 0x7FFFFFFF#32).toNat +
      watchSize vs.watch_vec (qw &&& 0x7FFFFFFF#32).toNat ≤ h.wlen.toNat)
    (hm_br : (array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.repr vs.repr ⋆ R_br) m_qi)
    (hk : ∀ (wp0 qend tk' : BitVec 64),
      wp0.toNat = watchOff vs.watch_vec (qw &&& 0x7FFFFFFF#32).toNat →
      qend.toNat = watchOff vs.watch_vec (qw &&& 0x7FFFFFFF#32).toNat +
        watchSize vs.watch_vec (qw &&& 0x7FFFFFFF#32).toNat →
      wp Γ Q X (kBinLoop wp0 qend tk') m_qi) :
    wp Γ Q X (scanQiBinSlice h.watch_vec h.repr ticks qw kBinLoop) m_qi := by
  unfold scanQiBinSlice
  have hwv_l : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hrp_l : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have hmv_lt := hb.max_vars_lt; have hcv_le := hb.cur_vars_le
  have hwcap_lt := hb.wcap_lt; have hwlen_le := hb.wlen_le
  unfold dimacsBound at hmv_lt hwcap_lt
  rcases scan_watch_shl_bounds hcv_le hmv_lt hwv_l hq_cv with ⟨_, _, _, _, h_lt3, _⟩
  have h_lt1 : (BitVec.setWidth 64 (qw &&& 0x7FFFFFFF#32) <<< (1#64)).toNat <
      vs.watch_vec.length := by
    simpa [BitVec.toNat_shiftLeft] using h_lt3
  have hq_lt : (qw &&& 0x7FFFFFFF#32).toNat < vs.repr.length := by rw [hrp_l]; omega
  have hmod := scan_bv32_mask31 qw
  have hq_cv' : qw.toNat % 2 ^ 31 < 2 * h.cur_vars.toNat := by simpa [hmod] using hq_cv
  have hlay_q' : watchOff vs.watch_vec (qw.toNat % 2 ^ 31) +
      watchSize vs.watch_vec (qw.toNat % 2 ^ 31) ≤ h.wlen.toNat := by
    simpa [hmod] using hlay_q
  have hwe' := scan_watch_vec_ends hwv_l hcv_le hwcap_lt hwlen_le hq_cv' hlay_q'
  sym =>
    fsteps_nogrp
    fcall! hClines
    fsteps_nogrp
    · ftactic =>
        refine hk _ _ _ ?_ ?_
        · rw [hwe'.1, hmod]
        · rw [hwe'.2.2, hmod]

private theorem scan_qi_bin_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec)
    {F_cur : List (List Nat)} {hp ant' init_lits ticks : BitVec 64}
    {nql ncntd qw : BitVec 32} {h : FullHdr} {vs : ArrVals}
    {ar' ws' ws1' ws2' : List (BitVec 32)} {R : Mem 64 → Prop} {m_qi : Mem 64}
    {J_end : Cont [i32, i32, i64]}
    (hb : FactorHdrBounds h) (hlen : ArrLensOk h factorScanArrs vs)
    (hw : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hq_cv : (qw &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (har' : ScanArState h vs nql.toNat ws2' ar')
    (hcands' : ScanCandsOk h init_lits ncntd.toNat ws1')
    (hws_l' : ws'.length = 2 * h.max_vars.toNat)
    (hm_cur : SM hp ant' h vs vs.lit_mark ar' ws' ws1' ws2' R m_qi)
    (hJ_end : ∀ (st : Tup Val [i32, i32, i64]) (m_e : Mem 64),
      ScanAntInv hp init_lits h vs R st m_e → J_end st m_e) :
    wp Γ Q X (scanQiBinSub init_lits h.watch_vec h.watch_stk h.lit_mark h.wsort
      h.work_stk1 h.flags h.repr (h.max_vars <<< 1#64) nql ncntd ticks qw (J_end, ())) m_qi := by
  have hm_br : (array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.repr vs.repr ⋆
      (Eq ((h.set_ant_sz ant').At hp) ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i8) h.lit_mark vs.lit_mark ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.arena ar' ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.wsort ws' ⋆ array (t := i32) h.work_stk1 ws1' ⋆
        array (t := i32) h.work_stk2 ws2' ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R)) m_qi := by
    unfold SM at hm_cur; framecalc
  fsplit_wp (scan_qi_bin_slice_wp hClines hb hlen hq_cv (hw.layout.bounds _ hq_cv) hm_br
    (fun wp0 qend tk' hwp0 hqend => by
      clear hm_br
      have hlay_q := hw.layout.bounds _ hq_cv
      exact scan_bin_wp (F_cur := F_cur)
        (R_bn := Eq ((h.set_ant_sz ant').At hp) ⋆
          array (t := i8) h.values vs.values ⋆
          array (t := i32) h.watch_vec vs.watch_vec ⋆
          array (t := i32) h.repr vs.repr ⋆
          array (t := i32) h.arena ar' ⋆
          array (t := i32) h.work_stk2 ws2' ⋆
          array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R)
        (q := qw &&& 0x7FFFFFFF#32)
        hb hlen (scan_max_lits_toNat hb) hws_l' hcands'
        ⟨by rw [hwp0, hqend]; omega, by rw [hqend]; exact hlay_q⟩
        (by rw [hwp0, hqend, Nat.add_sub_cancel_left]; exact hw.slices _ hq_cv)
        (by unfold ScanBinMem; unfold SM at hm_cur; framecalc)
        (fun nc' ws'' ws1'' m'' hc'' hws_l'' hm'' =>
          hJ_end (nql, nc', tk', ()) m'' ⟨ant', ar', ws'', ws1'', ws2',
            har', hc'', hws_l'',
            by unfold SM; unfold ScanBinMem at hm''; framecalc⟩)
        _ rfl))

private theorem scan_qi_large_head_slice_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {ar_p ticks : BitVec 64} {qw : BitVec 32} {ar' : List (BitVec 32)}
    {R_ar : Mem 64 → Prop} {m_qi : Mem 64}
    {kMarkLoop : BitVec 32 → BitVec 64 → Expr Val Cont [i32]}
    (hqw_lt2 : (BitVec.setWidth 64 qw + 2#64).toNat < ar'.length)
    (hqw_add2 : (BitVec.setWidth 64 qw + 2#64).toNat = qw.toNat + 2)
    (hm_ar : (array (t := i32) ar_p ar' ⋆ R_ar) m_qi)
    (hk : ∀ (hidx : qw.toNat + 2 < ar'.length),
      wp Γ Q X (kMarkLoop (ar'[qw.toNat + 2]'hidx) (ticks + 1#64)) m_qi) :
    wp Γ Q X (scanQiLargeHeadSlice ar_p ticks qw kMarkLoop) m_qi := by
  unfold scanQiLargeHeadSlice
  have hidx : qw.toNat + 2 < ar'.length := by rw [← hqw_add2]; exact hqw_lt2
  sym =>
    fsteps_nogrp
    · ftactic => exact hk hidx

private theorem scan_qi_post_mark_slice_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec)
    {hp ant' tk1 : BitVec 64} {nql ncntd min_l min_d fc k : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R_wv : Mem 64 → Prop} {m1 : Mem 64}
    {J_clr2 : Cont [i32, i32, i64, i32]}
    {kMpLoop : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hb : FactorHdrBounds h) (hwv_l : vs.watch_vec.length = 4 * h.max_vars.toNat)
    (hml_ok : min_l ≠ 0xFFFFFFFF#32 → min_l.toNat < 2 * h.cur_vars.toNat)
    (hm1_wv : (Eq ((h.set_ant_sz ant').At hp) ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆ R_wv) m1)
    (hSkip : J_clr2 (nql, ncntd, tk1, k, ()) m1)
    (hGo : ∀ (hml_cv : min_l.toNat < 2 * h.cur_vars.toNat) (moff mend tk0 : BitVec 64),
      moff = BitVec.setWidth 64 (vs.watch_vec[2 * min_l.toNat]'(by
        have := hb.cur_vars_le; rw [hwv_l]; omega)) →
      mend = moff + BitVec.setWidth 64
        (vs.watch_vec[2 * min_l.toNat + 1]'(by
          have := hb.cur_vars_le; rw [hwv_l]; omega)) →
      wp Γ Q X (kMpLoop moff mend h.max_vars tk0) m1) :
    wp Γ Q X (scanQiPostMarkSlice hp h.watch_vec nql ncntd tk1 min_l min_d fc k
      (J_clr2, ()) kMpLoop) m1 := by
  unfold scanQiPostMarkSlice
  have hmv_lt := hb.max_vars_lt; have hcv_le := hb.cur_vars_le
  unfold dimacsBound at hmv_lt
  dsimp only [FullHdr.set_ant_sz] at hm1_wv
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hml_cv := hml_ok hc
        have ⟨_, hml0_bv, _, _, _, _⟩ := scan_watch_shl_bounds hcv_le hmv_lt hwv_l hml_cv
        sym =>
          fsteps_nogrp
          fcall! hClines
          fsteps_nogrp
          · ftactic => exact hGo hml_cv _ _ _ rfl rfl
    all_goals ftactic => exact hSkip

private theorem scan_qi_post_mark_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec)
    {F_cur : List (List Nat)} {hp ant' init_lits tk1 : BitVec 64}
    {nql ncntd qw csz min_l min_d fc k : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {ar' ws' ws1' ws2' : List (BitVec 32)}
    {lm : List (BitVec 8)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {J_clr2 : Cont [i32, i32, i64, i32]}
    (hb : FactorHdrBounds h) (hlen : ArrLensOk h factorScanArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hw : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hlm0 : ∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 0xFE#8) = 0#8)
    (hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcsz_eq : csz.toNat = arenaClauseSize vs.arena qw.toNat)
    (har' : ScanArState h vs nql.toNat ws2' ar')
    (hcands' : ScanCandsOk h init_lits ncntd.toNat ws1')
    (hws_l' : ws'.length = 2 * h.max_vars.toNat)
    (hk_le : k.toNat ≤ csz.toNat)
    (hlm_k : LmBit2Inv h ar' vs.lit_mark qw.toNat 0 k.toNat lm)
    (hml_ok : min_l ≠ 0xFFFFFFFF#32 → min_l.toNat < 2 * h.cur_vars.toNat)
    (hm1_sm : SM hp ant' h vs lm ar' ws' ws1' ws2' R m1)
    (hJ_clr2 : ∀ (nql' ncntd' : BitVec 32) (tk' : BitVec 64) (j_u : BitVec 32)
      (ant1 : BitVec 64) (ar1 ws1 ws1_1 ws2_1 : List (BitVec 32)) (lm1 : List (BitVec 8))
      (m' : Mem 64),
      ScanArState h vs nql'.toNat ws2_1 ar1 → ScanCandsOk h init_lits ncntd'.toNat ws1_1 →
      ws1.length = 2 * h.max_vars.toNat →
      ScanLmBit2ClrInv h ar1 vs.lit_mark qw.toNat 0 csz.toNat lm1 →
      SM hp ant1 h vs lm1 ar1 ws1 ws1_1 ws2_1 R m' → J_clr2 (nql', ncntd', tk', j_u, ()) m') :
    wp Γ Q X (scanQiPostMarkSub hp init_lits h.watch_vec h.watch_stk h.arena h.lit_mark
      h.wsort h.work_stk1 h.flags h.work_stk2 (h.max_vars <<< 1#64) nql ncntd qw csz tk1
      min_l min_d fc k (J_clr2, ())) m1 := by
  have hwv_l : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hcv_le := hb.cur_vars_le; have hwcap_lt := hb.wcap_lt; have hwlen_le := hb.wlen_le
  unfold dimacsBound at hwcap_lt
  have har_ce := scanArState_clause_eq ha hb.arena_len_le har' hqw_ref
  have hclr2_base := fun t ht => har_ce.2 t (hcsz_eq ▸ ht)
  have hm1_wv : (Eq ((h.set_ant_sz ant').At hp) ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆
      (array (t := i8) h.values vs.values ⋆ array (t := i8) h.lit_mark lm ⋆
        array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.repr vs.repr ⋆
        array (t := i32) h.arena ar' ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.wsort ws' ⋆ array (t := i32) h.work_stk1 ws1' ⋆
        array (t := i32) h.work_stk2 ws2' ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R)) m1 := by
    unfold SM at hm1_sm; framecalc
  fsplit_wp (scan_qi_post_mark_slice_wp hClines hb hwv_l hml_ok hm1_wv
    (hJ_clr2 nql ncntd tk1 k ant' ar' ws' ws1' ws2' lm m1 har' hcands' hws_l'
      (scanLmBit2ClrInv_of_lmBit2Inv hlm_k hk_le hclr2_base hclr2_base) hm1_sm) ?_)
  intro hml_cv moff mend tk0 hmoff hmend
  clear hm1_wv
  have ⟨hmend_le, hmoff_le, hs_init⟩ :=
    scan_watch_slice_of_ends hwv_l hcv_le hwcap_lt hwlen_le hml_cv hw
  rw [← hmoff] at hmend_le hmoff_le hs_init
  rw [← hmend] at hmend_le hmoff_le hs_init
  exact scan_mp_wp hb hlen (scan_max_lits_toNat hb) ha
    hmend_le hmoff_le hs_init har' hcands' hws_l' hlm_k.1
    (scan_lm_bit4_zero_of_bit2 hlm0 hlm_k) hm1_sm
    (fun nql' ncntd' tk' j_u ar'' ws'' ws1'' ws2'' m'' har'' hc'' hws'' hm'' =>
      have har''_ce := scanArState_clause_eq ha hb.arena_len_le har'' hqw_ref
      hJ_clr2 nql' ncntd' tk' j_u ant' ar'' ws'' ws1'' ws2'' lm m'' har'' hc'' hws''
        (scanLmBit2ClrInv_of_lmBit2Inv hlm_k hk_le
          hclr2_base (fun t ht => har''_ce.2 t (hcsz_eq ▸ ht))) hm'') _ rfl

private theorem scan_qi_large_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec)
    {F_cur : List (List Nat)} {hp ant' init_lits ticks : BitVec 64}
    {nql ncntd qw : BitVec 32} {h : FullHdr} {vs : ArrVals}
    {ar' ws' ws1' ws2' : List (BitVec 32)} {R : Mem 64 → Prop} {m_qi : Mem 64}
    {J_end : Cont [i32, i32, i64]}
    (hb : FactorHdrBounds h) (hlen : ArrLensOk h factorScanArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hw : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hlm0 : ∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 0xFE#8) = 0#8)
    (hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hqw_ng : arenaClauseGarb vs.arena qw.toNat = false)
    (har' : ScanArState h vs nql.toNat ws2' ar')
    (hcands' : ScanCandsOk h init_lits ncntd.toNat ws1')
    (hws_l' : ws'.length = 2 * h.max_vars.toNat)
    (hm_cur : SM hp ant' h vs vs.lit_mark ar' ws' ws1' ws2' R m_qi)
    (hJ_end : ∀ (st : Tup Val [i32, i32, i64]) (m_e : Mem 64),
      ScanAntInv hp init_lits h vs R st m_e → J_end st m_e) :
    wp Γ Q X (scanQiLargeSub hp init_lits h.watch_vec h.watch_stk h.arena h.lit_mark
      h.wsort h.work_stk1 h.flags h.work_stk2 h.repr (h.max_vars <<< 1#64) nql ncntd
      ticks qw (J_end, ())) m_qi := by
  have hwf := ha.refs_wf _ hqw_ref
  have har_ce := scanArState_clause_eq ha hb.arena_len_le har' hqw_ref
  have har_le := hb.arena_len_le; have har_cap_lt := hb.arena_cap_lt
  unfold dimacsBound at har_cap_lt
  have hqw_add2 : (BitVec.setWidth 64 qw + 2#64).toNat = qw.toNat + 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, show (2#64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hqw_lt2 : (BitVec.setWidth 64 qw + 2#64).toNat < ar'.length := by
    rw [har'.1, hqw_add2]; omega
  have hhlm2 : ∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 2#8) = 0#8 := by
    intro l hl
    have hfe : (2#8 : BitVec 8) = 0xFE#8 &&& 2#8 := rfl
    rw [hfe, ← BitVec.and_assoc, hlm0 l hl, BitVec.zero_and]
  have hm_ar : (array (t := i32) h.arena ar' ⋆
      (Eq ((h.set_ant_sz ant').At hp) ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i8) h.lit_mark vs.lit_mark ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.repr vs.repr ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort ws' ⋆
        array (t := i32) h.work_stk1 ws1' ⋆ array (t := i32) h.work_stk2 ws2' ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R)) m_qi := by
    unfold SM at hm_cur; framecalc
  fsplit_wp (scan_qi_large_head_slice_wp hqw_lt2 hqw_add2 hm_ar
    (fun hidx => by
      clear hm_ar
      have hcsz_eq : (ar'[qw.toNat + 2]'hidx).toNat = arenaClauseSize vs.arena qw.toNat := by
        unfold arenaClauseSize
        rw [← har_ce.1, List.getElem?_eq_getElem hidx, Option.getD_some]
      refine scan_mark_loop_wp
        (R_mk := Eq ((h.set_ant_sz ant').At hp) ⋆
          array (t := i8) h.values vs.values ⋆
          array (t := i32) h.flags vs.flags ⋆
          array (t := i32) h.watch_vec vs.watch_vec ⋆
          array (t := i32) h.watch_stk vs.watch_stk ⋆
          array (t := i32) h.wsort ws' ⋆
          array (t := i32) h.work_stk1 ws1' ⋆
          array (t := i32) h.work_stk2 ws2' ⋆
          array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R)
        hb hlen ha hhlm2 har'.1 har_ce hqw_ref hqw_ng hcsz_eq
        (by unfold ScanMarkMem; unfold SM at hm_cur; framecalc) ?_ _ rfl
      intro Jpost min_l min_d fc k lm m1 hk_le hlm_k _hfc1 hml_ok hm1
      have hm1_sm : SM hp ant' h vs lm ar' ws' ws1' ws2' R m1 := by
        unfold SM; unfold ScanMarkMem at hm1; framecalc
      clear hm1
      dsimp only [Blocks.get, id_eq]
      refine scan_clr_lm2_wp (hp := hp) (R := R) hb hlen ha hhlm2
        hqw_ref hqw_ng hcsz_eq ?_
        (fun nql1 ncntd1 tk1 ant1 ar1 ws_1 ws1_1 ws2_1 m1' har1 hc1 hws1 hm1' =>
          hJ_end (nql1, ncntd1, tk1, ()) m1'
            ⟨ant1, ar1, ws_1, ws1_1, ws2_1, har1, hc1, hws1, hm1'⟩) _ rfl
      intro J_clr2 hJ_clr2
      exact scan_qi_post_mark_wp hClines hb hlen ha hw hlm0 hqw_ref hcsz_eq
        har' hcands' hws_l' hk_le hlm_k hml_ok hm1_sm hJ_clr2))

private theorem scan_qi_iter_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec)
    {F_cur : List (List Nat)} {hp init_lits ticks : BitVec 64}
    {row_off cur_qn nql ncntd qi : BitVec 32} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m_qi : Mem 64}
    {J_clean J_qi : Cont [i32, i32, i32, i64]}
    (hb : FactorHdrBounds h) (hlen : ArrLensOk h factorScanArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hw : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hlm0 : ∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 0xFE#8) = 0#8)
    (hsc_bd : row_off.toNat + cur_qn.toNat ≤ h.scratch_cap.toNat)
    (hsc_ok : ∀ i < cur_qn.toNat,
      let w := vs.scratch_buf[row_off.toNat + i]?.getD 0#32
      if (w &&& 0x80000000#32) ≠ 0#32 then (w &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat
      else w.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
        arenaClauseGarb vs.arena w.toNat = false)
    (_hqi_le : qi.toNat ≤ cur_qn.toNat)
    (hcln : ScanCleanupInv hp init_lits h vs R (nql, ncntd, qi, ticks, ()) m_qi)
    (hJ_clean : ∀ (st : Tup Val [i32, i32, i32, i64]) (m' : Mem 64),
      ScanCleanupInv hp init_lits h vs R st m' → J_clean st m')
    (hrec : ∀ (st : Tup Val [i32, i32, i32, i64]) (m' : Mem 64),
      cur_qn.toNat - st.2.2.1.toNat < cur_qn.toNat - qi.toNat →
      st.2.2.1.toNat ≤ cur_qn.toNat ∧ ScanCleanupInv hp init_lits h vs R st m' →
      J_qi st m') :
    wp Γ Q X (scanQiIterSub hp row_off cur_qn init_lits h.watch_vec h.watch_stk h.arena
      h.lit_mark h.scratch_buf h.wsort h.work_stk1 h.flags h.work_stk2 h.repr
      (h.max_vars <<< 1#64) (J_clean, ()) (J_qi, ()) nql ncntd qi ticks) m_qi := by
  have hsb_l : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hsc_lt := hb.scratch_cap_lt; unfold dimacsBound at hsc_lt
  rcases hcln with ⟨ant', ar', ws', ws1', ws2', har', hcands', hws_l', hm_cur⟩
  have hm_sb : (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (Eq ((h.set_ant_sz ant').At hp) ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i8) h.lit_mark vs.lit_mark ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.repr vs.repr ⋆
        array (t := i32) h.arena ar' ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.wsort ws' ⋆ array (t := i32) h.work_stk1 ws1' ⋆
        array (t := i32) h.work_stk2 ws2' ⋆ R)) m_qi := by
    unfold SM at hm_cur; framecalc
  fsplit_wp (scan_qi_iter_slice_wp (hp := hp) (init_lits := init_lits) (h := h) (R := R)
    hsb_l (by omega) hsc_bd hm_sb
    (fun _ => hJ_clean _ m_qi ⟨ant', ar', ws', ws1', ws2', har', hcands', hws_l', hm_cur⟩)
    (fun hqi_lt nql' ncntd' tu' m_e
        ⟨ant1, ar1, ws1, ws1_1, ws2_1, har1, hcands1, hws1_l, hm1⟩ => by
      clear hm_sb
      have hm1_hdr : (Eq ((h.set_ant_sz ant1).At hp) ⋆
          (array (t := i8) h.values vs.values ⋆ array (t := i8) h.lit_mark vs.lit_mark ⋆
            array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
            array (t := i32) h.repr vs.repr ⋆ array (t := i32) h.arena ar1 ⋆
            array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort ws1 ⋆
            array (t := i32) h.work_stk1 ws1_1 ⋆ array (t := i32) h.work_stk2 ws2_1 ⋆
            array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R)) m_e := by
        unfold SM at hm1; simpa only [Std.ExtHashMap.sep_assoc] using hm1
      clear hm1
      have hqi1 : (qi + 1#32).toNat = qi.toNat + 1 :=
        scan_add1_32 (by have := cur_qn.isLt; omega)
      exact scan_qi_ant_tail_wp hm1_hdr
        (fun ant2 m_s hm_s => hJ_clean _ m_s ⟨ant2, ar1, ws1, ws1_1, ws2_1,
          har1, hcands1, hws1_l,
          by unfold SM; simpa only [Std.ExtHashMap.sep_assoc] using hm_s⟩)
        (fun ant2 m_s hm_s => hrec _ m_s (by dsimp only; rw [hqi1]; omega)
          ⟨by dsimp only; rw [hqi1]; omega, ant2, ar1, ws1, ws1_1,
          ws2_1, har1, hcands1, hws1_l,
          by unfold SM; simpa only [Std.ExtHashMap.sep_assoc] using hm_s⟩))
    (fun hqi_lt hidx_lt J_end hJ_end hc => by
      clear hm_sb
      have hqw_ok := hsc_ok qi.toNat hqi_lt
      rw [List.getElem?_eq_getElem hidx_lt, Option.getD_some] at hqw_ok
      exact scan_qi_bin_wp hClines hb hlen hw (scan_entry_bin hqw_ok hc)
        har' hcands' hws_l' hm_cur hJ_end)
    (fun hqi_lt hidx_lt J_end hJ_end hc => by
      clear hm_sb
      have hqw_ok := hsc_ok qi.toNat hqi_lt
      rw [List.getElem?_eq_getElem hidx_lt, Option.getD_some] at hqw_ok
      have ⟨hqw_ref, hqw_ng⟩ := scan_entry_occ hqw_ok hc
      exact scan_qi_large_wp hClines hb hlen ha hw hlm0 hqw_ref hqw_ng
        har' hcands' hws_l' hm_cur hJ_end))

private noncomputable def ScanMainLoopInv (hp init_lits : BitVec 64) (cur_qn : BitVec 32)
    (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) :
    Tup Val [i32, i32, i32, i64] → Mem 64 → Prop :=
  fun st m' => st.2.2.1.toNat ≤ cur_qn.toNat ∧ ScanCleanupInv hp init_lits h vs R st m'

private theorem scan_hdr_loads_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp : BitVec 64} {cur_qn : BitVec 32} {h : FullHdr}
    {R_hdr : Mem 64 → Prop} {m : Mem 64}
    {kCall : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val Cont [i32]}
    (hm : (Eq (h.At hp) ⋆ R_hdr) m)
    (hk : wp Γ Q X (kCall h.watch_vec h.watch_stk h.arena h.lit_mark h.scratch_buf h.wsort
      h.work_stk1 h.flags h.work_stk2 h.repr (h.max_vars <<< 1#64)
      (BitVec.setWidth 64 cur_qn)) m) :
    wp Γ Q X (scanHdrLoadsSlice hp cur_qn kCall) m := by
  unfold scanHdrLoadsSlice
  sym => fsteps_nogrp; ftactic => exact hk

public theorem kissat_factor_scan_candidates_wp {Γ : Env}
    (hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    ∀ a m Q X, factorScanCandidatesSpec a m Q X →
      Func.wp Γ kissat_factor_scan_candidates_body a m Q X := by
  rintro ⟨hp, row_off, cur_qn, init_lits, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, hb, hlen, ha, hw, hcl, hdm, hlm0, hsc_bd, hsc_ok, hm, hQ⟩
  have hm_hdr : (Eq (h.At hp) ⋆ (ArrSet h factorScanArrs vs ⋆ R)) m := by
    simpa only [Std.ExtHashMap.sep_assoc] using hm
  have hm' := sm_of_scanMem (scanMem_of_arrSet hm); clear hm
  unfold Func.wp
  fsplit_wp (scan_hdr_loads_wp hm_hdr)
  clear hm_hdr
  refine LeanQbe.T.wp_call_of_spec _ _ (hClines _ m _ X ?_)
  unfold factorClauseLinesSpec; dsimp only
  rw [wp_let_add_eq]
  apply wp_join_state (id : Tup Val [i32, i32, i32, i64] → _)
    (ScanCleanupInv hp init_lits h vs R)
  · intro J ⟨nql, ncntd, qi, ticks, ⟨⟩⟩ m' hcln
    dsimp only [id_eq, Blocks.get]
    exact scan_cleanup_wp hNext hb hlen ha hcln hQ _ rfl
  · intro J_clean hJ_clean
    have har_l : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
    have hws_l : vs.wsort.length = 2 * h.max_vars.toNat := hlen .wsort (by decide)
    have hws1_l : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
    have hws2_l : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
    apply wp_while_state (id : Tup Val [i32, i32, i32, i64] → _)
      (fun st => cur_qn.toNat - st.2.2.1.toNat)
      (ScanMainLoopInv hp init_lits cur_qn h vs R)
    · intro J_qi hJ_qi; sym =>
        fsteps_nogrp
        · ftactic =>
            exact ⟨Nat.zero_le _, h.ant_sz, vs.arena, vs.wsort, vs.work_stk1, vs.work_stk2,
              scanArState_init har_l hws2_l, scanCandsOk_init hws1_l, hws_l, hm'⟩
    · intro J_qi ⟨nql, ncntd, qi, ticks, ⟨⟩⟩ m_qi ⟨hqi_le, hcln⟩ hrec
      dsimp only [id_eq, Blocks.get]
      fsplit_wp (scan_qi_iter_wp hClines hb hlen ha hw hlm0 hsc_bd hsc_ok hqi_le hcln
        hJ_clean hrec)

end LeanQbe.T.Examples.Kissat.Proofs.Factor
