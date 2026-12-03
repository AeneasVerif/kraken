/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_filter_row
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_clause_lines
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_match_large
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Factor.BvaHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.FilterHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_factor_filter_row`
(`Proofs.Factor.kissat_factor_filter_row`)

Verifies `Src.Factor.kissat_factor_filter_row_body` against
`Spec.Factor.factorFilterRowSpec`.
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

private theorem filter_cleanup_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {nrow_off par_off new_qn : BitVec 32} {ticks : BitVec 64}
    {F_cur : List (List Nat)} {step cur_qn row_off best_lit : Nat}
    {ar sb : List (BitVec 32)} {mp : Mem 64}
    (hhb : FactorHdrBounds h) (hlen : ArrLensOk h factorFilterRowArrs vs)
    (hno_le : nrow_off.toNat ≤ par_off.toNat)
    (hpo_fit : par_off.toNat + (par_off.toNat - nrow_off.toNat) ≤ h.scratch_cap.toNat)
    (hnew_le : new_qn.toNat ≤ par_off.toNat - nrow_off.toNat)
    (hout : FilterOutInv F_cur h vs step row_off nrow_off.toNat par_off.toNat cur_qn best_lit
      new_qn.toNat sb)
    (har_inv : FilterArInv h vs nrow_off.toNat 0 new_qn.toNat sb ar)
    (hm : FilterMem hp h vs.lit_mark vs.watch_vec vs.repr ar vs.watch_stk sb R mp)
    (hQ : ∀ (ant' : BitVec 64) (m' : Mem 64),
      FilterMem hp (h.set_ant_sz ant') vs.lit_mark vs.watch_vec vs.repr vs.arena
        vs.watch_stk sb R m' →
      Q (new_qn, ()) m')
    (e : Expr Val Cont [i32])
    (he : e = Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p_2 =>
      Expr.let_ (Op.mk (.cmp .ult i32 .bool) (Arg.var p_2.fst, Arg.var new_qn, ())) fun p_3 =>
      Expr.jnz (Arg.var p_3.fst)
        (Expr.let_ (Op.mk (.add i32) (Arg.var nrow_off, Arg.var p_2.fst, ())) fun p =>
         Expr.let_ (Op.mk (.zext 32 64) (Arg.var p.fst, ())) fun p =>
         Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4#64, ())) fun p =>
         Expr.let_ (Op.mk (.add i64) (Arg.var h.scratch_buf, Arg.var p.fst, ())) fun p =>
         Expr.load i32 (Arg.var p.fst) fun ld =>
         Expr.group (sig := [[]]) (fun _Js_1 => Blocks.cons (fun _ =>
           Expr.let_ (Op.mk (.add i32) (Arg.var p_2.fst, Arg.imm 1#32, ())) fun p =>
           Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
         Expr.let_ (Op.mk (.and i32) (Arg.var ld, Arg.imm 2147483648#32, ())) fun p =>
         Expr.let_ (Op.mk (.cmp .eq i32 .bool) (Arg.var p.fst, Arg.imm 0#32, ())) fun p =>
         Expr.jnz (Arg.var p.fst)
           (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
            Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4#64, ())) fun p =>
            Expr.let_ (Op.mk (.add i64) (Arg.var h.arena, Arg.var p.fst, ())) fun p =>
            Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p_4 =>
            Expr.let_ (Op.mk (.mul i64) (Arg.var p_4.fst, Arg.imm 4#64, ())) fun p_5 =>
            Expr.let_ (Op.mk (.add i64) (Arg.var h.arena, Arg.var p_5.fst, ())) fun p_6 =>
            Expr.load i32 (Arg.var p_6.fst) fun ld_1 =>
            Expr.let_ (Op.mk (.not i32) (Arg.imm 33554432#32, ())) fun p_7 =>
            Expr.let_ (Op.mk (.and i32) (Arg.var ld_1, Arg.var p_7.fst, ())) fun p_8 =>
            Expr.store (Arg.var p_8.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))
           (Expr.jump Js.fst ()))
        (Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p_4 =>
           Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 1136#64, ())) fun p_5 =>
           Expr.store (Arg.var p_4.fst) (Arg.var p_5.fst) (Expr.ret (Arg.var new_qn, ())))
           Blocks.nil) fun Js =>
         Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 1136#64, ())) fun p_4 =>
         Expr.load i64 (Arg.var p_4.fst) fun ld =>
         Expr.let_ (Op.mk (.cmp .ugt i64 .bool) (Arg.var ld, Arg.var ticks, ())) fun p_5 =>
         Expr.jnz (Arg.var p_5.fst)
           (Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 1136#64, ())) fun p_6 =>
            Expr.load i64 (Arg.var p_6.fst) fun ld =>
            Expr.let_ (Op.mk (.sub i64) (Arg.var ld, Arg.var ticks, ())) fun p =>
            Expr.jump Js.fst (Arg.var p.fst, ()))
           (Expr.jump Js.fst (Arg.imm 0#64, ())))) Blocks.nil)
      (fun Js => Expr.jump Js.fst (Arg.imm 0#32, ()))) :
    wp Γ Q X e mp := by
  subst he
  have har_s : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hsb_len : sb.length = h.scratch_cap.toNat := hout.1
  have hsc_lt := hhb.scratch_cap_lt; have har_lt := hhb.arena_cap_lt
  unfold dimacsBound at hsc_lt har_lt; dsimp only [FilterMem] at hm
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
    (fun (ci, _) => (ci, ())) (fun (ci, _) => new_qn.toNat - ci.toNat)
    (fun (ci, ar') m' => ci.toNat ≤ new_qn.toNat ∧
      FilterArInv h vs nrow_off.toNat ci.toNat new_qn.toNat sb ar' ∧
      FilterMem hp h vs.lit_mark vs.watch_vec vs.repr ar' vs.watch_stk sb R m') ?_ ?_
  · intro J hJ; sym =>
      fsteps_nogrp
      · ftactic => exact hJ (0#32, ar) mp ⟨Nat.zero_le _, har_inv, hm⟩
  · intro J ⟨ci, ar'⟩ m' ⟨hci_le, har_ci, hm'⟩ ih
    dsimp only [Blocks.get, vals]; dsimp only [FilterMem] at hm'
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hci_lt : ci.toNat < new_qn.toNat := hc
          have hidx_sb : (nrow_off + ci).toNat = nrow_off.toNat + ci.toNat := by
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          have hci1 : (ci + 1#32).toNat = ci.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
          apply wp_join0 (fun m'' => ∃ ar'',
            FilterArInv h vs nrow_off.toNat (ci.toNat + 1) new_qn.toNat sb ar'' ∧
            FilterMem hp h vs.lit_mark vs.watch_vec vs.repr ar'' vs.watch_stk sb R m'')
          · intro J1 m1 ⟨ar1, har1, hm1⟩
            dsimp only [Blocks.get]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact ih (ci + 1#32, ar1) m1 (by dsimp only; rw [hci1]; omega)
                    ⟨by rw [hci1]; omega, by rw [hci1]; exact har1, hm1⟩
          · intro J1 hJ1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hidx_get : (sb[nrow_off.toNat + ci.toNat]?.getD 0#32).toNat =
                      (sb[nrow_off.toNat + ci.toNat]'(by rw [hsb_len]; omega)).toNat := by
                    rw [List.getElem?_eq_getElem (by rw [hsb_len]; omega), Option.getD_some]
                  have hsb_b0 :
                      (sb[nrow_off.toNat + ci.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 := by
                    rw [List.getElem?_eq_getElem (by rw [hsb_len]; omega), Option.getD_some]
                    exact hc
                  obtain ⟨hidx_lt, har_next⟩ :=
                    filterArInv_clear_step har_s har_ci hci_lt hsb_b0
                  have har_ci_len : ar'.length = h.arena_cap.toNat := har_ci.1
                  have hidx_ar :
                      (sb[nrow_off.toNat + ci.toNat]'(by rw [hsb_len]; omega)).toNat <
                        ar'.length := by rw [har_ci_len, ← hidx_get]; exact hidx_lt
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i _ ar_next har_eq _ hm_next
                        refine ⟨ar_next, by
                          subst har_eq; simp only [← hidx_get]; exact har_next, by framecalc⟩
              · ftactic =>
                  have hne0 :
                      (sb[nrow_off.toNat + ci.toNat]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 := by
                    intro hz; apply hc
                    rwa [List.getElem?_eq_getElem (by rw [hsb_len]; omega), Option.getD_some] at hz
                  exact ⟨ar', filterArInv_clear_skip har_ci hci_lt hne0, hm'⟩
      · ftactic =>
          have hci_eq : ci.toNat = new_qn.toNat := by omega
          rw [hci_eq] at har_ci; rw [filterArInv_done har_s har_ci] at hm'
          apply wp_join_state1 (id : BitVec 64 → BitVec 64)
            (fun _ m'' => FilterMem hp h vs.lit_mark vs.watch_vec vs.repr vs.arena
              vs.watch_stk sb R m'')
          · intro J2 ant' m2 hm2
            dsimp [Blocks.get, vals]; dsimp only [FilterMem] at hm2
            sym =>
              fsteps_nogrp
              · ftactic => apply hQ ant' _; simp only [FullHdr.set_ant_sz]; framecalc
          · intro J2 hJ2
            sym =>
              fsteps_nogrp
              · ftactic => exact hm'
              · ftactic => exact hm'

private theorem filter_bin_slice_step {F_cur : List (List Nat)} {cv al : Nat}
    {ar ws : List (BitVec 32)} {qNat p endNat : Nat}
    (hs : FactorWatchSliceOk F_cur cv al ar ws qNat p (endNat - p))
    (hp : p < endNat) (hw : p < ws.length) :
    FactorWatchSliceOk F_cur cv al ar ws qNat (p + 1) (endNat - (p + 1)) ∧
    ((ws[p] &&& 0x80000000#32) ≠ 0#32 →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [qNat, (ws[p] &&& 0x7FFFFFFF#32).toNat])) := by
  have hrem_eq : ∀ rem', endNat - p = rem' + 1 → rem' = endNat - (p + 1) :=
    fun _ h => by omega
  generalize hrem : endNat - p = rem at hs
  cases hs with
  | empty => omega
  | bin hw0 hnz _ _ hent hrest =>
    rw [List.getElem?_eq_getElem hw] at hw0
    have heq := Option.some.inj hw0
    subst heq
    exact ⟨(hrem_eq _ hrem) ▸ hrest, fun _ => hent⟩
  | occ hw0 hz _ _ hrest =>
    rw [List.getElem?_eq_getElem hw] at hw0
    have heq := Option.some.inj hw0
    subst heq
    exact ⟨(hrem_eq _ hrem) ▸ hrest, fun hnz => absurd hz hnz⟩

private theorem filter_occ_slice_info {F_cur : List (List Nat)} {cv al : Nat}
    {ar ws : List (BitVec 32)} {lit p endNat : Nat}
    (hs : FactorWatchSliceOk F_cur cv al ar ws lit p (endNat - p))
    (hp : p < endNat) (hw : p < ws.length) (hz : (ws[p] &&& 0x80000000#32) = 0#32) :
    (ws[p]).toNat ∈ arenaClauseRefs ar al ∧
    FactorWatchSliceOk F_cur cv al ar ws lit (p + 1) (endNat - (p + 1)) := by
  have hrem_eq : ∀ rem', endNat - p = rem' + 1 → rem' = endNat - (p + 1) :=
    fun _ h => by omega
  generalize hrem : endNat - p = rem at hs
  cases hs with
  | empty => omega
  | bin hw0 hnz _ _ _ _ =>
    rw [List.getElem?_eq_getElem hw] at hw0
    have heq := Option.some.inj hw0
    subst heq
    exact absurd hz hnz
  | occ hw0 _ _ href hrest =>
    rw [List.getElem?_eq_getElem hw] at hw0
    have heq := Option.some.inj hw0
    subst heq
    exact ⟨href, (hrem_eq _ hrem) ▸ hrest⟩

private theorem filter_bv8_or2 (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x ||| 2#32) = x ||| 2#8 := by
  revert x; decide

private theorem filter_bv8_and_fd (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x &&& 253#32) = x &&& ~~~2#8 := by
  revert x; decide

private theorem filter_bin_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {row_off nrow_off par_off cur_qn best_lit nq qi qw : BitVec 32}
    {tk' qoff endP : BitVec 64} {F_cur : List (List Nat)} {step : Nat}
    {ar sb : List (BitVec 32)} {mp : Mem 64}
    {Jstep : Cont [i32, i64]}
    (hhb : FactorHdrBounds h) (hlen : ArrLensOk h factorFilterRowArrs vs)
    (hw : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (_hro : row_off.toNat =
      (vs.scratch_buf[factorStepsCap h.scratch_cap.toNat + (step - 1)]?.getD 0#32).toNat)
    (hno_po : nrow_off.toNat ≤ par_off.toNat)
    (hpo_fit : par_off.toNat + (par_off.toNat - nrow_off.toNat) ≤ h.scratch_cap.toNat)
    (hnq_lt : nq.toNat < par_off.toNat - nrow_off.toNat)
    (hqi_lt : qi.toNat < cur_qn.toNat)
    (hsb_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hsb_cur_len : sb.length = h.scratch_cap.toNat)
    (hout : FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat
      cur_qn.toNat best_lit.toNat nq.toNat sb)
    (har_inv : FilterArInv h vs nrow_off.toNat 0 nq.toNat sb ar)
    (hqw_orig : qw = vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32)
    (hbin_flg : (vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32)
    (hq_lt : ((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat <
      2 * h.cur_vars.toNat)
    (hent_prev : ∀ t < step, (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs.scratch_buf[t]?.getD 0#32).toNat ::
        [((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat])))
    (hent_f_q : (cnfOfClauses F_cur).EntailsClause (cnfClause
      [(vs.scratch_buf[step - 1]?.getD 0#32).toNat,
       ((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat]))
    (hqoff_nat : qoff.toNat = watchOff vs.watch_vec
      ((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat)
    (hqend_nat : endP.toNat =
      watchOff vs.watch_vec
        ((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat +
      watchSize vs.watch_vec
        ((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat)
    (hmp : FilterMem hp h vs.lit_mark vs.watch_vec vs.repr ar vs.watch_stk sb R mp)
    (hJstep : ∀ (nq' : BitVec 32) (sb' : List (BitVec 32)) (m' : Mem 64),
      nq'.toNat ≤ par_off.toNat - nrow_off.toNat →
      FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat
        cur_qn.toNat best_lit.toNat nq'.toNat sb' →
      FilterArInv h vs nrow_off.toNat 0 nq'.toNat sb' ar →
      FilterMem hp h vs.lit_mark vs.watch_vec vs.repr ar vs.watch_stk sb' R m' →
      Jstep (nq', tk', ()) m')
    (e : Expr Val Cont [i32])
    (he : e = Expr.group (sig := [[i32, i64]]) (fun _Js => Blocks.cons (fun p =>
      Expr.jump Jstep (Arg.var p.fst, Arg.var tk', ())) Blocks.nil)
      fun Js => Expr.group (sig := [[i64]]) (fun Js_1 => Blocks.cons (fun p =>
        Expr.let_ (Op.mk (.cmp .ult i64 .bool) (Arg.var p.fst, Arg.var endP, ())) fun p_1 =>
        Expr.jnz (Arg.var p_1.fst)
          (Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4#64, ())) fun p_2 =>
           Expr.let_ (Op.mk (.add i64) (Arg.var h.watch_stk, Arg.var p_2.fst, ())) fun p_3 =>
           Expr.load i32 (Arg.var p_3.fst) fun ld =>
           Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 1#64, ())) fun p =>
           Expr.group (sig := [[i32]]) (fun _Js => Blocks.cons (fun _ =>
             Expr.jump Js_1.fst (Arg.var p.fst, ())) Blocks.nil) fun Js_2 =>
           Expr.let_ (Op.mk (.and i32) (Arg.var ld, Arg.imm 2147483648#32, ())) fun p_4 =>
           Expr.let_ (Op.mk (.cmp .ne i32 .bool) (Arg.var p_4.fst, Arg.imm 0#32, ())) fun p_5 =>
           Expr.jnz (Arg.var p_5.fst)
             (Expr.let_ (Op.mk (.and i32) (Arg.var ld, Arg.imm 2147483647#32, ())) fun p_6 =>
              Expr.let_ (Op.mk (.cmp .eq i32 .bool) (Arg.var p_6.fst, Arg.var best_lit, ()))
                fun p_7 => Expr.jnz (Arg.var p_7.fst)
                (Expr.let_ (Op.mk (.add i32) (Arg.var nrow_off, Arg.var nq, ())) fun p_8 =>
                 Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_8.fst, ())) fun p_9 =>
                 Expr.let_ (Op.mk (.mul i64) (Arg.var p_9.fst, Arg.imm 4#64, ())) fun p_10 =>
                 Expr.let_ (Op.mk (.add i64) (Arg.var h.scratch_buf, Arg.var p_10.fst, ()))
                   fun p_11 => Expr.store (t := i32) (Arg.var qw) (Arg.var p_11.fst)
                   (Expr.let_ (Op.mk (.add i32) (Arg.var par_off, Arg.var nq, ())) fun p_12 =>
                    Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_12.fst, ())) fun p_13 =>
                    Expr.let_ (Op.mk (.mul i64) (Arg.var p_13.fst, Arg.imm 4#64, ())) fun p_14 =>
                    Expr.let_ (Op.mk (.add i64) (Arg.var h.scratch_buf, Arg.var p_14.fst, ()))
                      fun p_15 => Expr.store (t := i32) (Arg.var qi) (Arg.var p_15.fst)
                      (Expr.let_ (Op.mk (.add i32) (Arg.var nq, Arg.imm 1#32, ())) fun p_16 =>
                       Expr.jump Js.fst (Arg.var p_16.fst, Arg.var p.fst, ()))))
                (Expr.jump Js_2.fst (Arg.var nq, ())))
             (Expr.jump Js_2.fst (Arg.var nq, ())))
          (Expr.jump Js.fst (Arg.var nq, Arg.var p.fst, ()))) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var qoff, ())) :
    wp Γ Q X e mp := by
  subst he
  let qNat := ((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat
  have hqNat_lt : qNat < 2 * h.cur_vars.toNat := hq_lt
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hwcap_lt := hhb.wcap_lt; have hwlen_le := hhb.wlen_le; have hsc_lt := hhb.scratch_cap_lt
  unfold dimacsBound at hwcap_lt hsc_lt
  have hq_bd := hw.layout.bounds qNat hqNat_lt; have hq_sl := hw.slices qNat hqNat_lt
  have hqoff_q : qoff.toNat = watchOff vs.watch_vec qNat := hqoff_nat
  have hqend_q : endP.toNat = watchOff vs.watch_vec qNat + watchSize vs.watch_vec qNat :=
    hqend_nat
  dsimp only [FilterMem] at hmp
  refine wp_join_state (ts := [i32, i64])
    (α := BitVec 32 × BitVec 64 × List (BitVec 32)) (fun (nq', qp', _) => (nq', qp', ()))
    (fun (nq', _, sb') m'' => nq'.toNat ≤ par_off.toNat - nrow_off.toNat ∧
      FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat cur_qn.toNat
        best_lit.toNat nq'.toNat sb' ∧
      FilterArInv h vs nrow_off.toNat 0 nq'.toNat sb' ar ∧
      FilterMem hp h vs.lit_mark vs.watch_vec vs.repr ar vs.watch_stk sb' R m'') ?_ ?_
  · intro _ ⟨nq', qp', sb'⟩ m'' ⟨hnq', ho', ha', hm'⟩
    dsimp [Blocks.get, vals]; sym =>
      fsteps_nogrp
      · ftactic => exact hJstep nq' sb' m'' hnq' ho' ha' hm'
  · intro Jbin hJbin
    let BinSliceInv (qp : BitVec 64) : Prop :=
      watchOff vs.watch_vec qNat ≤ qp.toNat ∧ qp.toNat ≤ endP.toNat ∧
      FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
        qNat qp.toNat (endP.toNat - qp.toNat)
    refine wp_while_state (ts := [i64]) (α := BitVec 64) (fun qp => (qp, ()))
      (fun qp => endP.toNat - qp.toNat) (fun qp m'' => m'' = mp ∧ BinSliceInv qp) ?_ ?_
    · intro Jlp hJlp; sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, by rw [hqoff_q]; omega, by rw [hqoff_q, hqend_q]; omega,
            by rw [hqoff_q, hqend_q, Nat.add_sub_cancel_left]; exact hq_sl⟩
    · intro Jlp qp m'' ⟨hm_eq, hlo, hhi, hslice⟩ ih_lp
      subst hm_eq; dsimp [Blocks.get, vals]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hqp_lt : qp.toNat < endP.toNat := hc
            have hqp_ws : qp.toNat < vs.watch_stk.length := by
              rw [hws_len]; rw [hqend_q] at hqp_lt; omega
            have hqp1 : (qp + 1#64).toNat = qp.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt]
              rw [hqend_q] at hqp_lt; omega
            have hstep := filter_bin_slice_step hslice hqp_lt hqp_ws
            have hnext_inv : BinSliceInv (qp + 1#64) :=
              ⟨by rw [hqp1]; omega, by rw [hqp1]; omega, by rw [hqp1]; exact hstep.1⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_join_group (ts := [i32])
                    (fun _ m''' => m''' = m'' ∧ BinSliceInv (qp + 1#64)) ?_ ?_
                  · intro _ _ m''' ⟨hm3, hinv3⟩
                    subst hm3; exact ih_lp (qp + 1#64) m''' (by rw [hqp1]; omega) ⟨rfl, hinv3⟩
                  · intro Jnxt hJnxt
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hw_eq : (vs.watch_stk[qp.toNat] &&& 2147483647#32) = best_lit := hc
                          have hbin_w : (vs.watch_stk[qp.toNat] &&& 0x80000000#32) ≠ 0#32 := by
                            assumption
                          have hent_q_best : (cnfOfClauses F_cur).EntailsClause
                              (cnfClause [qNat, best_lit.toNat]) := by
                            have hbl : (vs.watch_stk[qp.toNat] &&& 0x7FFFFFFF#32).toNat =
                                best_lit.toNat := by simpa using congrArg BitVec.toNat hw_eq
                            simpa [hbl] using hstep.2 hbin_w
                          have hent_best_q : (cnfOfClauses F_cur).EntailsClause
                              (cnfClause [best_lit.toNat, qNat]) :=
                            entailsClause_of_perm (List.Perm.swap _ _ []) hent_q_best
                          have hok_new : FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat
                              vs.arena best_lit.toNat
                              (vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) [qNat] := by
                            dsimp only [FactorRowEntryOk]; rw [ite_eq_left hbin_flg]
                            exact ⟨hq_lt, rfl, hent_best_q⟩
                          have hok_old' : FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat
                              vs.arena (vs.scratch_buf[step - 1]?.getD 0#32).toNat
                              (vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) [qNat] := by
                            dsimp only [FactorRowEntryOk]; rw [ite_eq_left hbin_flg]
                            exact ⟨hq_lt, rfl, hent_f_q⟩
                          have hno_nq_lt : (nrow_off + nq).toNat < sb.length := by
                            rw [hsb_cur_len, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
                          have hpo_nq_lt : (par_off + nq).toNat < sb.length + 1 := by
                            rw [hsb_cur_len, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i _ sb1 hsb1_eq _ _ _ sb2 hsb2_eq _ hm_bin
                                have hnq1 : (nq + 1#32).toNat = nq.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                have hres_lt : ∀ x ∈ [qNat], x < 2 * h.cur_vars.toNat := by
                                  intro x hx; rw [List.mem_singleton] at hx; exact hx ▸ hq_lt
                                have hres_nd : (([qNat] : List Nat).map (· / 2)).Nodup := by simp
                                have ho_push := filterOutInv_push hout hno_po hpo_fit hnq_lt
                                  hqi_lt qi.isLt
                                  (nw := vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32)
                                  hres_lt hres_nd hok_old' hok_new hent_prev hent_best_q
                                have ha_push := filterArInv_push_bin har_inv
                                  (par_off := par_off.toNat) (by omega) (by omega)
                                  (par_idx := qi) hbin_flg
                                have hqi_bv : BitVec.ofNat 32 qi.toNat = qi :=
                                  BitVec.eq_of_toNat_eq (by simp)
                                have hsb2_eq' : sb2 =
                                    (sb.set (nrow_off.toNat + nq.toNat)
                                      (vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32)).set
                                      (par_off.toNat + nq.toNat) (BitVec.ofNat 32 qi.toNat) := by
                                  rw [hsb2_eq, hsb1_eq, hqw_orig, hqi_bv]
                                refine hJbin (nq + 1#32, qp + 1#64, sb2) _
                                  ⟨by rw [hnq1]; omega, by rw [hnq1, hsb2_eq']; exact ho_push,
                                   by rw [hnq1, hsb2_eq']; simpa [hqw_orig] using ha_push,
                                   by framecalc⟩
                      · ftactic => exact ⟨rfl, hnext_inv⟩
                      · ftactic => exact ⟨rfl, hnext_inv⟩
        · ftactic => exact hJbin (nq, qp, sb) m'' ⟨Nat.le_of_lt hnq_lt, hout, har_inv, hmp⟩

private theorem filter_clr_lm_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {nrow_off : BitVec 32} {F_cur : List (List Nat)}
    {qw csz : BitVec 32} {mp : Mem 64} {Jstep : Cont [i32, i64]}
    {P_out : BitVec 32 → List (BitVec 32) → Nat → Prop}
    {entry_clr : Tup Cont [[i32, i64]] → Expr Val Cont [i32]}
    (hhb : FactorHdrBounds h) (hlen : ArrLensOk h factorFilterRowArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hlm2 : ∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 2#8) = 0#8)
    (hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hqw_garb : arenaClauseGarb vs.arena qw.toNat = false)
    (_hcsz_eq : csz.toNat = arenaClauseSize vs.arena qw.toNat)
    (hJclr_pre : ∀ (Jclr : Cont [i32, i64]),
      (∀ (nq' : BitVec 32) (tk' : BitVec 64) (ar' sb' : List (BitVec 32))
        (lm' : List (BitVec 8)) (hi' : Nat) (m' : Mem 64),
        P_out nq' sb' hi' →
        FilterArInv h vs nrow_off.toNat 0 hi' sb' ar' →
        LmBit2ClrInv h ar' vs.lit_mark qw.toNat 0 csz.toNat lm' →
        FilterMem hp h lm' vs.watch_vec vs.repr ar' vs.watch_stk sb' R m' →
        Jclr (nq', tk', ()) m') →
      wp Γ Q X (entry_clr (Jclr, ())) mp)
    (hJstep : ∀ (nq' : BitVec 32) (tk' : BitVec 64) (ar' sb' : List (BitVec 32))
      (hi' : Nat) (m' : Mem 64),
      P_out nq' sb' hi' →
      FilterArInv h vs nrow_off.toNat 0 hi' sb' ar' →
      FilterMem hp h vs.lit_mark vs.watch_vec vs.repr ar' vs.watch_stk sb' R m' →
      Jstep (nq', tk', ()) m')
    (e : Expr Val Cont [i32])
    (he : e = Expr.group (sig := [[i32, i64]]) (fun _Js => Blocks.cons (fun p =>
      Expr.group (sig := [[i32]]) (fun Js_1 => Blocks.cons (fun p_1 =>
        Expr.let_ (Op.mk (.cmp .ult i32 .bool) (Arg.var p_1.fst, Arg.var csz, ())) fun p_2 =>
        Expr.jnz (Arg.var p_2.fst)
          (Expr.let_ (Op.mk (.zext 32 64) (Arg.var qw, ())) fun p =>
           Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 3#64, ())) fun p =>
           Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_1.fst, ())) fun p_3 =>
           Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.var p_3.fst, ())) fun p =>
           Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4#64, ())) fun p =>
           Expr.let_ (Op.mk (.add i64) (Arg.var h.arena, Arg.var p.fst, ())) fun p =>
           Expr.load i32 (Arg.var p.fst) fun ld =>
           Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p =>
           Expr.let_ (Op.mk (.add i64) (Arg.var h.lit_mark, Arg.var p.fst, ())) fun p =>
           Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p_4 =>
           Expr.let_ (Op.mk (.add i64) (Arg.var h.lit_mark, Arg.var p_4.fst, ())) fun p_5 =>
           Expr.load i8 (Arg.var p_5.fst) fun ld =>
           Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 253#32, ())) fun p_6 =>
           Expr.let_ (Op.mk (.zext 8 32) (Arg.var ld, ())) fun p_7 =>
           Expr.let_ (Op.mk (.zext 8 32) (Arg.var p_6.fst, ())) fun p_8 =>
           Expr.let_ (Op.mk (.and i32) (Arg.var p_7.fst, Arg.var p_8.fst, ())) fun p_9 =>
           Expr.let_ (Op.mk (.trunc 32 8) (Arg.var p_9.fst, ())) fun p_10 =>
           Expr.store (t := i8) (Arg.var p_10.fst) (Arg.var p.fst)
             (Expr.let_ (Op.mk (.add i32) (Arg.var p_1.fst, Arg.imm 1#32, ())) fun p =>
              Expr.jump Js_1.fst (Arg.var p.fst, ())))
          (Expr.jump Jstep (Arg.var p.fst, Arg.var p.snd.fst, ())))
      Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0#32, ())) Blocks.nil) entry_clr) :
    wp Γ Q X e mp := by
  subst he
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have har_le := hhb.arena_len_le; have har_lt := hhb.arena_cap_lt
  have hmv_lt := hhb.max_vars_lt; have hcv_le := hhb.cur_vars_le
  unfold dimacsBound at har_lt hmv_lt
  have hwf := ha.refs_wf qw.toNat hqw_ref
  refine wp_join_state (ts := [i32, i64])
    (α := BitVec 32 × BitVec 64 × List (BitVec 32) × List (BitVec 32) × List (BitVec 8) × Nat)
    (fun (nq', tk', _, _, _, _) => (nq', tk', ()))
    (fun (nq', _, ar', sb', lm', hi') m' => P_out nq' sb' hi' ∧
      FilterArInv h vs nrow_off.toNat 0 hi' sb' ar' ∧
      LmBit2ClrInv h ar' vs.lit_mark qw.toNat 0 csz.toNat lm' ∧
      FilterMem hp h lm' vs.watch_vec vs.repr ar' vs.watch_stk sb' R m')
    ?_ (fun Jclr hJ => hJclr_pre Jclr fun nq' tk' ar' sb' lm' hi' m' hp' ha' hl' hm' =>
      hJ (nq', tk', ar', sb', lm', hi') m' ⟨hp', ha', hl', hm'⟩)
  intro _ ⟨nq', tk', ar', sb', lm', hi'⟩ m' ⟨hp_out, har_inv', hlm_inv', hm'⟩
  dsimp [Blocks.get, vals]
  have har'_eq := filterArInv_clause_eq ha har_le har_inv' hqw_ref
  have hnodup_qw := filter_arena_nodup har_len har_le ha hnd hqw_ref hqw_garb
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
    (fun (j, _) => (j, ())) (fun (j, _) => csz.toNat - j.toNat)
    (fun (j, lmj) mj => j.toNat ≤ csz.toNat ∧
      LmBit2ClrInv h ar' vs.lit_mark qw.toNat j.toNat csz.toNat lmj ∧
      FilterMem hp h lmj vs.watch_vec vs.repr ar' vs.watch_stk sb' R mj) ?_ ?_
  · intro Jj hJj; sym =>
      fsteps_nogrp
      · ftactic => exact hJj (0#32, lm') m' ⟨Nat.zero_le _, hlm_inv', hm'⟩
  · intro Jj ⟨j, lmj⟩ mj ⟨hj_le, hlmj, hmj⟩ ih_j
    dsimp [Blocks.get, vals]; dsimp only [FilterMem] at hmj
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j.toNat < csz.toNat := hc
          have har'_len : ar'.length = h.arena_cap.toNat := har_inv'.1
          have hlmj_len : lmj.length = 2 * h.max_vars.toNat := hlmj.1
          have hidx_nat : (BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 j).toNat =
              qw.toNat + 3 + j.toNat := by
            rw [BitVec.toNat_add, BitVec.toNat_add, show (3#64).toNat = 3 from rfl,
              BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hidx_ar : (BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 j).toNat <
              ar'.length := by rw [har'_len, hidx_nat]; omega
          have hget : ar'[(BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 j).toNat] =
              ar'[qw.toNat + 3 + j.toNat]'(by rw [har'_len]; omega) := by
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem hidx_ar,
              ← List.getElem?_eq_getElem (by rw [har'_len]; omega), hidx_nat]
          have hl_eq : ar'[qw.toNat + 3 + j.toNat]'(by rw [har'_len]; omega) =
              vs.arena[qw.toNat + 3 + j.toNat]'(by rw [har_len]; omega) := by
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem (by rw [har'_len]; omega),
              har'_eq.2 j.toNat (by omega), List.getElem?_eq_getElem (by rw [har_len]; omega)]
          have hl_nat_lt : (ar'[qw.toNat + 3 + j.toNat]'(by rw [har'_len]; omega)).toNat <
              2 * h.max_vars.toNat := by
            have hl_lt_cv := ha.lits_lt qw.toNat hqw_ref hqw_garb _
              (filter_arena_lit_mem har_len har_le ha hqw_ref (j := j.toNat) (by omega))
            rw [List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some,
              ← hl_eq] at hl_lt_cv; omega
          have hl_lm : (BitVec.setWidth 64
              (ar'[(BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 j).toNat])).toNat <
              lmj.length := by rw [BitVec.toNat_setWidth, hlmj_len, hget]; omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i lm_nxt hlm_nxt_eq _ hm_nxt
                have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
                have har'_j : (ar'[qw.toNat + 3 + j.toNat]?.getD 0#32).toNat <
                    2 * h.max_vars.toNat := by
                  rw [List.getElem?_eq_getElem (by rw [har'_len]; omega), Option.getD_some]
                  exact hl_nat_lt
                have hnj : ∀ t, j.toNat < t → t < csz.toNat →
                    ar'[qw.toNat + 3 + t]?.getD 0#32 ≠ ar'[qw.toNat + 3 + j.toNat]?.getD 0#32 := by
                  intro t ht1 ht2
                  rw [har'_eq.2 t (by omega), har'_eq.2 j.toNat (by omega)]
                  exact hnodup_qw j.toNat t ht1 (by omega)
                have hlm_eq' : lm_nxt =
                    lmj.set (ar'[qw.toNat + 3 + j.toNat]?.getD 0#32).toNat
                      ((lmj[(ar'[qw.toNat + 3 + j.toNat]?.getD 0#32).toNat]?.getD 0#8) &&&
                        ~~~2#8) := by
                  have hidx_eq : (ar'[qw.toNat + j.toNat + 3]'(by rw [har'_len]; omega)).toNat =
                      (ar'[qw.toNat + 3 + j.toNat]?.getD 0#32).toNat := by
                    rw [List.getElem?_eq_getElem (by rw [har'_len]; omega), Option.getD_some]
                    exact congrArg BitVec.toNat (Option.some.inj (by
                      rw [← List.getElem?_eq_getElem (by rw [har'_len]; omega),
                        ← List.getElem?_eq_getElem (by rw [har'_len]; omega),
                        show qw.toNat + j.toNat + 3 = qw.toNat + 3 + j.toNat from by omega]))
                  rw [hlm_nxt_eq]; congr 1 <;> first
                  | exact hidx_eq
                  | simp only [hidx_eq, filter_bv8_and_fd, List.getElem?_eq_getElem (by
                      rw [hlmj_len]; exact har'_j : (ar'[qw.toNat + 3 + j.toNat]?.getD
                        0#32).toNat < lmj.length), Option.getD_some]
                refine ih_j (j + 1#32, lm_nxt) _ (by dsimp only; rw [hj1]; omega)
                  ⟨by rw [hj1]; omega, ?_, by framecalc⟩
                rw [hj1, hlm_eq']; exact lmBit2ClrInv_step hlmj hj_lt har'_j hnj
      · ftactic =>
          have hdone : j.toNat = csz.toNat := by omega
          rw [hdone] at hlmj; rw [lmBit2ClrInv_done hlm_len hlm2 hlmj] at hmj
          exact hJstep nq' tk' ar' sb' hi' mj hp_out har_inv' hmj

private theorem filter_mark_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {F_cur : List (List Nat)} {ar sb : List (BitVec 32)} {qw csz : BitVec 32}
    {mp : Mem 64} {step : Nat} {nrow_off : BitVec 32}
    {bodies : Tup Cont [[i32, i32, i32, i32]] → Blocks Val Cont [i32] [[i32, i32, i32, i32]]}
    (hhb : FactorHdrBounds h) (hlen : ArrLensOk h factorFilterRowArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hlm2 : ∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 2#8) = 0#8)
    (har_inv : FilterArInv h vs nrow_off.toNat 0 step sb ar)
    (hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hqw_garb : arenaClauseGarb vs.arena qw.toNat = false)
    (hcsz_eq : csz.toNat = arenaClauseSize vs.arena qw.toNat)
    (hmp : FilterMem hp h vs.lit_mark vs.watch_vec vs.repr ar vs.watch_stk sb R mp)
    (hBodies : ∀ (Jpost : Cont [i32, i32, i32, i32]) (min_l min_d fc k : BitVec 32)
      (lm : List (BitVec 8)) (m' : Mem 64),
      k.toNat ≤ csz.toNat →
      LmBit2Inv h ar vs.lit_mark qw.toNat 0 k.toNat lm →
      (fc = 1#32 → k.toNat = csz.toNat) →
      (min_l ≠ 0xFFFFFFFF#32 → min_l.toNat < 2 * h.cur_vars.toNat) →
      FilterMem hp h lm vs.watch_vec vs.repr ar vs.watch_stk sb R m' →
      wp Γ Q X (Blocks.get (bodies (Jpost, ())) .here (min_l, min_d, fc, k, ())) m')
    (e : Expr Val Cont [i32])
    (he : e = Expr.group (sig := [[i32, i32, i32, i32]]) bodies fun Jpost =>
      Expr.group (sig := [[i32, i32, i32, i32]]) (fun Jm => Blocks.cons (fun p =>
        Expr.let_ (Op.mk (.cmp .ult i32 .bool) (Arg.var p.snd.snd.snd.fst, Arg.var csz, ()))
          fun p_1 => Expr.jnz (Arg.var p_1.fst)
          (Expr.let_ (Op.mk (.zext 32 64) (Arg.var qw, ())) fun p_2 =>
           Expr.let_ (Op.mk (.add i64) (Arg.var p_2.fst, Arg.imm 3#64, ())) fun p_3 =>
           Expr.let_ (Op.mk (.zext 32 64) (Arg.var p.snd.snd.snd.fst, ())) fun p_4 =>
           Expr.let_ (Op.mk (.add i64) (Arg.var p_3.fst, Arg.var p_4.fst, ())) fun p_5 =>
           Expr.let_ (Op.mk (.mul i64) (Arg.var p_5.fst, Arg.imm 4#64, ())) fun p_6 =>
           Expr.let_ (Op.mk (.add i64) (Arg.var h.arena, Arg.var p_6.fst, ())) fun p_7 =>
           Expr.load i32 (Arg.var p_7.fst) fun ld =>
           Expr.group (sig := [[i32, i32, i32]]) (fun _Js => Blocks.cons (fun p_8 =>
             Expr.let_ (Op.mk (.add i32) (Arg.var p.snd.snd.snd.fst, Arg.imm 1#32, ())) fun p =>
             Expr.jump Jm.fst (Arg.var p_8.fst, Arg.var p_8.snd.fst, Arg.var p_8.snd.snd.fst,
               Arg.var p.fst, ())) Blocks.nil)
             fun Jinc =>
             Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p_8 =>
             Expr.let_ (Op.mk (.add i64) (Arg.var h.lit_mark, Arg.var p_8.fst, ())) fun p_9 =>
             Expr.load i8 (Arg.var p_9.fst) fun ld_1 =>
             Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 1#32, ())) fun p_10 =>
             Expr.let_ (Op.mk (.zext 8 32) (Arg.var ld_1, ())) fun p_11 =>
             Expr.let_ (Op.mk (.zext 8 32) (Arg.var p_10.fst, ())) fun p_12 =>
             Expr.let_ (Op.mk (.and i32) (Arg.var p_11.fst, Arg.var p_12.fst, ())) fun p_13 =>
             Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0#32, ())) fun p_14 =>
             Expr.let_ (Op.mk (.zext 8 32) (Arg.var p_14.fst, ())) fun p_15 =>
             Expr.let_ (Op.mk (.cmp .ne i32 .bool) (Arg.var p_13.fst, Arg.var p_15.fst, ()))
               fun p_16 => Expr.jnz (Arg.var p_16.fst)
               (Expr.let_ (Op.mk (.add i32) (Arg.var p.snd.snd.fst, Arg.imm 1#32, ())) fun p_17 =>
                Expr.let_ (Op.mk (.cmp .ugt i32 .bool) (Arg.var p_17.fst, Arg.imm 1#32, ()))
                  fun p_18 => Expr.jnz (Arg.var p_18.fst)
                  (Expr.jump Jpost.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p_17.fst,
                    Arg.var p.snd.snd.snd.fst, ()))
                  (Expr.jump Jinc.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p_17.fst, ())))
               (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p_17 =>
                Expr.let_ (Op.mk (.add i64) (Arg.var h.lit_mark, Arg.var p_17.fst, ())) fun p_18 =>
                Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p_19 =>
                Expr.let_ (Op.mk (.add i64) (Arg.var h.lit_mark, Arg.var p_19.fst, ())) fun p_20 =>
                Expr.load i8 (Arg.var p_20.fst) fun ld_2 =>
                Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 2#32, ())) fun p_21 =>
                Expr.let_ (Op.mk (.zext 8 32) (Arg.var ld_2, ())) fun p_22 =>
                Expr.let_ (Op.mk (.zext 8 32) (Arg.var p_21.fst, ())) fun p_23 =>
                Expr.let_ (Op.mk (.or i32) (Arg.var p_22.fst, Arg.var p_23.fst, ())) fun p_24 =>
                Expr.let_ (Op.mk (.trunc 32 8) (Arg.var p_24.fst, ())) fun p_25 =>
                Expr.store (t := i8) (Arg.var p_25.fst) (Arg.var p_18.fst)
                  (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p_26 =>
                   Expr.let_ (Op.mk (.mul i64) (Arg.var p_26.fst, Arg.imm 4#64, ())) fun p_27 =>
                   Expr.let_ (Op.mk (.add i64) (Arg.var h.repr, Arg.var p_27.fst, ())) fun p_28 =>
                   Expr.load i32 (Arg.var p_28.fst) fun ld_3 =>
                   Expr.group (sig := [[i32, i32]]) (fun _Js => Blocks.cons (fun p_29 =>
                     Expr.jump Jinc.fst (Arg.var p_29.fst, Arg.var p_29.snd.fst,
                       Arg.var p.snd.snd.fst, ())) Blocks.nil)
                     fun Jupd =>
                     Expr.let_ (Op.mk (.cmp .eq i32 .bool) (Arg.var p.fst, Arg.imm 4294967295#32,
                       ())) fun p_29 => Expr.jnz (Arg.var p_29.fst)
                       (Expr.jump Jupd.fst (Arg.var ld, Arg.var ld_3, ()))
                       (Expr.let_ (Op.mk (.cmp .ult i32 .bool) (Arg.var ld_3, Arg.var p.snd.fst,
                         ())) fun p_30 => Expr.jnz (Arg.var p_30.fst)
                         (Expr.jump Jupd.fst (Arg.var ld, Arg.var ld_3, ()))
                         (Expr.jump Jupd.fst (Arg.var p.fst, Arg.var p.snd.fst, ()))))))
          (Expr.jump Jpost.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
            Arg.var p.snd.snd.snd.fst, ())))
        Blocks.nil)
        fun Jm => Expr.jump Jm.fst (Arg.imm 4294967295#32, Arg.imm 4294967295#32, Arg.imm 0#32,
          Arg.imm 0#32, ())) :
    wp Γ Q X e mp := by
  subst he
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have har_le := hhb.arena_len_le; have har_lt := hhb.arena_cap_lt
  have hmv_lt := hhb.max_vars_lt; have hcv_le := hhb.cur_vars_le
  unfold dimacsBound at har_lt hmv_lt
  have hwf := ha.refs_wf qw.toNat hqw_ref
  have har_eq := filterArInv_clause_eq ha har_le har_inv hqw_ref
  have har_cur_len : ar.length = h.arena_cap.toNat := har_inv.1
  dsimp only [FilterMem] at hmp
  refine wp_join_state (ts := [i32, i32, i32, i32])
    (α := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8))
    (fun (ml, md, fc, k, _) => (ml, md, fc, k, ()))
    (fun (ml, md, fc, k, lm) m' => k.toNat ≤ csz.toNat ∧
      LmBit2Inv h ar vs.lit_mark qw.toNat 0 k.toNat lm ∧ (fc = 1#32 → k.toNat = csz.toNat) ∧
      (ml ≠ 0xFFFFFFFF#32 → ml.toNat < 2 * h.cur_vars.toNat) ∧
      FilterMem hp h lm vs.watch_vec vs.repr ar vs.watch_stk sb R m') ?_ ?_
  · intro Jpost ⟨ml, md, fc, k, lm⟩ m' ⟨hk_le, hlm, hfc_ok, hml_ok, hm'⟩
    exact hBodies Jpost ml md fc k lm m' hk_le hlm hfc_ok hml_ok hm'
  · intro Jpost hJpost
    refine wp_while_state (ts := [i32, i32, i32, i32])
      (α := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8))
      (fun (ml, md, fc, k, _) => (ml, md, fc, k, ())) (fun (_, _, _, k, _) => csz.toNat - k.toNat)
      (fun (ml, md, fc, k, lm) m' => k.toNat ≤ csz.toNat ∧ fc.toNat ≤ 1 ∧
        (ml ≠ 0xFFFFFFFF#32 → ml.toNat < 2 * h.cur_vars.toNat) ∧
        LmBit2Inv h ar vs.lit_mark qw.toNat 0 k.toNat lm ∧
        FilterMem hp h lm vs.watch_vec vs.repr ar vs.watch_stk sb R m') ?_ ?_
    · intro Jm hJm; sym =>
        fsteps_nogrp
        · ftactic =>
            exact hJm (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32, 0#32, vs.lit_mark) mp
              ⟨Nat.zero_le _, Nat.zero_le _, fun hne => absurd rfl hne,
                lmBit2Inv_init hlm_len hlm2, hmp⟩
    · intro Jm ⟨ml, md, fc, k, lm⟩ m' ⟨hk_le, hfc_le, hml_lt, hlm, hm'⟩ ih_m
      dsimp [Blocks.get, vals]; dsimp only [FilterMem] at hm'
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hk_lt : k.toNat < csz.toNat := hc
            have hlm_cur_len : lm.length = 2 * h.max_vars.toNat := hlm.1
            have hk_idx : (BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 k).toNat =
                qw.toNat + 3 + k.toNat := by
              rw [BitVec.toNat_add, BitVec.toNat_add, show (3#64).toNat = 3 from rfl,
                BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
            have hk_ar : (BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 k).toNat <
                ar.length := by rw [har_cur_len, hk_idx]; omega
            have hl_eq : ar[qw.toNat + 3 + k.toNat]'(by rw [har_cur_len]; omega) =
                vs.arena[qw.toNat + 3 + k.toNat]'(by rw [har_len]; omega) := by
              apply Option.some.inj
              rw [← List.getElem?_eq_getElem (by rw [har_cur_len]; omega),
                har_eq.2 k.toNat (by omega), List.getElem?_eq_getElem (by rw [har_len]; omega)]
            let l := ar[(BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 k).toNat]
            have hl_get : l = ar[qw.toNat + 3 + k.toNat]'(by rw [har_cur_len]; omega) := by
              dsimp only [l]; apply Option.some.inj
              rw [← List.getElem?_eq_getElem hk_ar,
                ← List.getElem?_eq_getElem (by rw [har_cur_len]; omega), hk_idx]
            have hl_norm : l = ar[qw.toNat + k.toNat + 3]'(by rw [har_cur_len]; omega) := by
              rw [hl_get]; apply Option.some.inj
              rw [← List.getElem?_eq_getElem (by rw [har_cur_len]; omega),
                ← List.getElem?_eq_getElem (by rw [har_cur_len]; omega),
                show qw.toNat + 3 + k.toNat = qw.toNat + k.toNat + 3 from by omega]
            have hl_lt_cv : l.toNat < 2 * h.cur_vars.toNat := by
              have hl' := ha.lits_lt qw.toNat hqw_ref hqw_garb _
                (filter_arena_lit_mem har_len har_le ha hqw_ref (j := k.toNat) (by omega))
              have hvs_eq : vs.arena[qw.toNat + 3 + k.toNat]?.getD 0#32 = l := by
                rw [List.getElem?_eq_getElem (by rw [har_len]; omega), Option.getD_some,
                  ← hl_eq, hl_get]
              rwa [hvs_eq] at hl'
            have hl_lt_mv : l.toNat < 2 * h.max_vars.toNat := by omega
            have hk1 : (k + 1#32).toNat = k.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_join_state (ts := [i32, i32, i32])
                    (α := BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8))
                    (fun (ml', md', fc', _) => (ml', md', fc', ()))
                    (fun (ml', _, fc', lm') m'' => fc'.toNat ≤ 1 ∧
                      (ml' ≠ 0xFFFFFFFF#32 → ml'.toNat < 2 * h.cur_vars.toNat) ∧
                      LmBit2Inv h ar vs.lit_mark qw.toNat 0 (k.toNat + 1) lm' ∧
                      FilterMem hp h lm' vs.watch_vec vs.repr ar vs.watch_stk sb R m'') ?_ ?_
                  · intro _ ⟨ml', md', fc', lm'⟩ m'' ⟨hfc', hml', hlm', hm''⟩
                    dsimp [Blocks.get, vals]; sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact ih_m (ml', md', fc', k + 1#32, lm') m''
                            (by dsimp only; rw [hk1]; omega)
                            ⟨by rw [hk1]; omega, hfc', hml', by rw [hk1]; exact hlm', hm''⟩
                  · intro Jinc hJinc
                    have hl_lm : (BitVec.setWidth 64 l).toNat < lm.length := by
                      rw [hlm_cur_len, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                      exact hl_lt_mv
                    have har_idx_eq : ar[qw.toNat + 3 + k.toNat]?.getD 0#32 = l := by
                      rw [List.getElem?_eq_getElem (by rw [har_cur_len]; omega),
                        Option.getD_some, hl_get]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hfc1_gt : 1 < (fc + 1#32).toNat := hc
                          have hfc1_ne1 : fc + 1#32 ≠ 1#32 := by
                            intro h1; rw [h1] at hfc1_gt; revert hfc1_gt; decide
                          exact hJpost (ml, md, fc + 1#32, k, lm) m'
                            ⟨Nat.le_of_lt hk_lt, hlm, fun h1 => absurd h1 hfc1_ne1, hml_lt, hm'⟩
                      · ftactic =>
                          have hlk_lt : (ar[qw.toNat + k.toNat + 3]'(by
                              rw [har_cur_len]; omega)).toNat < lm.length := by
                            rw [← hl_norm, hlm_cur_len]; exact hl_lt_mv
                          have hnz : (BitVec.setWidth 32 lm[l.toNat] &&& 1#32) ≠ 0#32 := by
                            have h0 : (BitVec.setWidth 32 lm[(ar[qw.toNat + k.toNat + 3]'(by
                                rw [har_cur_len]; omega)).toNat] &&& 1#32) ≠ 0#32 := by assumption
                            simpa only [← hl_norm] using h0
                          have hb0_ne : (lm[l.toNat]?.getD 0#8 &&& 1#8) ≠ 0#8 := by
                            intro hz; apply hnz
                            have h0 : (lm[l.toNat] &&& 1#8) = 0#8 := by
                              simpa [List.getElem?_eq_getElem (by rw [hlm_cur_len]; exact hl_lt_mv)]
                                using hz
                            exact (by decide : ∀ x : BitVec 8, (x &&& 1#8) = 0#8 →
                              (BitVec.setWidth 32 x &&& 1#32) = 0#32) _ h0
                          have hlm0_b0 : (vs.lit_mark[(ar[qw.toNat + 3 + k.toNat]?.getD
                              0#32).toNat]?.getD 0#8 &&& 1#8) ≠ 0#8 := by
                            rw [har_idx_eq, ← lmBit2Inv_preserves_bit0 hlm hl_lt_mv]; exact hb0_ne
                          have hfc1_le : (fc + 1#32).toNat ≤ 1 := by
                            have : ¬ 1 < (fc + 1#32).toNat := hc; omega
                          exact hJinc (ml, md, fc + 1#32, lm) m'
                            ⟨hfc1_le, hml_lt, lmBit2Inv_skip hlm hlm0_b0, hm'⟩
                      · ftactic =>
                          have hl_lm' : (BitVec.setWidth 64 ar[qw.toNat + k.toNat + 3]).toNat <
                              lm.length := by rw [← hl_norm]; exact hl_lm
                          have hlk_lt : (ar[qw.toNat + k.toNat + 3]'(by
                              rw [har_cur_len]; omega)).toNat < lm.length := by
                            rw [← hl_norm, hlm_cur_len]; exact hl_lt_mv
                          have hb0_u32 : (BitVec.setWidth 32 lm[l.toNat] &&& 1#32) = 0#32 := by
                            have h0 : (BitVec.setWidth 32 lm[(ar[qw.toNat + k.toNat + 3]'(by
                                rw [har_cur_len]; omega)).toNat] &&& 1#32) = 0#32 := hc
                            simpa only [← hl_norm] using h0
                          have hb0_lm : (lm[l.toNat]?.getD 0#8 &&& 1#8) = 0#8 := by
                            rw [List.getElem?_eq_getElem (by rw [hlm_cur_len]; exact hl_lt_mv),
                              Option.getD_some]
                            exact filter_bv8_bit0_zero_of_u32 hb0_u32
                          have hlm0_b0 : (vs.lit_mark[(ar[qw.toNat + 3 + k.toNat]?.getD
                              0#32).toNat]?.getD 0#8 &&& 1#8) = 0#8 := by
                            rw [har_idx_eq, ← lmBit2Inv_preserves_bit0 hlm hl_lt_mv]; exact hb0_lm
                          have hl_rp : (BitVec.setWidth 64 ar[qw.toNat + k.toNat + 3]).toNat <
                              vs.repr.length := by
                            rw [← hl_norm, hrp_len, BitVec.toNat_setWidth,
                              Nat.mod_eq_of_lt (by omega)]; exact hl_lt_mv
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i lm_or hlm_or_eq _ hm_or
                                have hlm_or_inv : LmBit2Inv h ar vs.lit_mark qw.toNat 0
                                    (k.toNat + 1) lm_or := by
                                  have hk_lt_mv : (ar[qw.toNat + 3 + k.toNat]?.getD 0#32).toNat <
                                      2 * h.max_vars.toNat := by rw [har_idx_eq]; exact hl_lt_mv
                                  have hidx_eq : (ar[qw.toNat + k.toNat + 3]'(by
                                      rw [har_cur_len]; omega)).toNat =
                                      (ar[qw.toNat + 3 + k.toNat]?.getD 0#32).toNat := by
                                    rw [← hl_norm, har_idx_eq]
                                  have hval_lt' : (ar[qw.toNat + 3 + k.toNat]?.getD 0#32).toNat <
                                      lm.length := by rw [hlm_cur_len]; exact hk_lt_mv
                                  have hlm_eq' : lm_or =
                                      lm.set (ar[qw.toNat + 3 + k.toNat]?.getD 0#32).toNat
                                        ((lm[(ar[qw.toNat + 3 + k.toNat]?.getD 0#32).toNat]?.getD
                                          0#8) ||| 2#8) := by
                                    rw [hlm_or_eq]; congr 1 <;> first
                                    | exact hidx_eq
                                    | simp only [hidx_eq, filter_bv8_or2,
                                        List.getElem?_eq_getElem hval_lt', Option.getD_some]
                                  rw [hlm_eq']; exact lmBit2Inv_or2 hlm hk_lt_mv hlm0_b0
                                refine wp_join_state (ts := [i32, i32])
                                  (α := BitVec 32 × BitVec 32) (fun (ml', md') => (ml', md', ()))
                                  (fun (ml', _) m'' => FilterMem hp h lm_or vs.watch_vec vs.repr
                                    ar vs.watch_stk sb R m'' ∧
                                    (ml' ≠ 0xFFFFFFFF#32 → ml'.toNat < 2 * h.cur_vars.toNat)) ?_ ?_
                                · intro _ ⟨ml', md'⟩ m'' ⟨hm'', hml'⟩
                                  dsimp [Blocks.get, vals]; dsimp only [FilterMem] at hm''
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact hJinc (ml', md', fc, lm_or) _
                                          ⟨hfc_le, hml', hlm_or_inv, by framecalc⟩
                                · intro Jupd hJupd; sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact hJupd (_, _) _ ⟨by framecalc, fun _ => by
                                          rw [← hl_norm]; exact hl_lt_cv⟩
                                    · ftactic =>
                                        exact hJupd (_, _) _ ⟨by framecalc, fun _ => by
                                          rw [← hl_norm]; exact hl_lt_cv⟩
                                    · ftactic => exact hJupd (ml, md) _ ⟨by framecalc, hml_lt⟩
        · ftactic =>
            exact hJpost (ml, md, fc, k, lm) m'
              ⟨hk_le, hlm, fun _ => (by omega : k.toNat = csz.toNat), hml_lt, hm'⟩

private theorem filter_match_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hMatch : Γ.Has "kissat_factor_match_large" factorMatchLargeSpec)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {row_off nrow_off par_off cur_qn best_lit nq qi min_l qw csz : BitVec 32}
    {tk2 qoff endM : BitVec 64} {F_cur : List (List Nat)} {step : Nat}
    {ar sb : List (BitVec 32)} {lm : List (BitVec 8)} {mp : Mem 64}
    {Jclr : Cont [i32, i64]}
    (hhb : FactorHdrBounds h) (hlen : ArrLensOk h factorFilterRowArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hw : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (_hro : row_off.toNat =
      (vs.scratch_buf[factorStepsCap h.scratch_cap.toNat + (step - 1)]?.getD 0#32).toNat)
    (hno_po : nrow_off.toNat ≤ par_off.toNat)
    (hpo_fit : par_off.toNat + (par_off.toNat - nrow_off.toNat) ≤ h.scratch_cap.toNat)
    (hnq_lt : nq.toNat < par_off.toNat - nrow_off.toNat)
    (hqi_lt : qi.toNat < cur_qn.toNat)
    (hsb_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hsb_cur_len : sb.length = h.scratch_cap.toNat)
    (hout : FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat
      cur_qn.toNat best_lit.toNat nq.toNat sb)
    (har_inv : FilterArInv h vs nrow_off.toNat 0 nq.toNat sb ar)
    (hlm_inv : LmBit2Inv h ar vs.lit_mark qw.toNat 0 csz.toNat lm)
    (_hlm2 : ∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 2#8) = 0#8)
    (hlm1_r : (vs.lit_mark[(vs.scratch_buf[step - 1]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) ≠ 0#8)
    (hmin_lt : min_l.toNat < 2 * h.cur_vars.toNat)
    (hqw_orig : qw = vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32)
    (hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hqw_garb : arenaClauseGarb vs.arena qw.toNat = false)
    (hqw_sz3 : 3 ≤ arenaClauseSize vs.arena qw.toNat)
    (hqw_sz5 : arenaClauseSize vs.arena qw.toNat ≤ 5)
    (hcsz_eq : csz.toNat = arenaClauseSize vs.arena qw.toNat)
    {res : List Nat} (hres_lt : ∀ x ∈ res, x < 2 * h.cur_vars.toNat)
    (hres_nd : (res.map (· / 2)).Nodup)
    (hok_old : FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
      (vs.scratch_buf[step - 1]?.getD 0#32).toNat qw res)
    (hent_prev : ∀ t < step, (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs.scratch_buf[t]?.getD 0#32).toNat :: res)))
    (hres_perm : res.Perm ((arenaClauseLits vs.arena qw.toNat).filter
      (· != (vs.scratch_buf[step - 1]?.getD 0#32).toNat)))
    (hlits_perm : (arenaClauseLits vs.arena qw.toNat).Perm
      ((vs.scratch_buf[step - 1]?.getD 0#32).toNat :: res))
    (hqoff_nat : qoff.toNat = watchOff vs.watch_vec min_l.toNat) (hqend_nat : endM.toNat =
      watchOff vs.watch_vec min_l.toNat + watchSize vs.watch_vec min_l.toNat)
    (hmp : FilterMem hp h lm vs.watch_vec vs.repr ar vs.watch_stk sb R mp)
    (hJclr : ∀ (nq' : BitVec 32) (tk' : BitVec 64) (ar' sb' : List (BitVec 32)) (m' : Mem 64),
      nq'.toNat ≤ par_off.toNat - nrow_off.toNat → FilterOutInv F_cur h vs step row_off.toNat
        nrow_off.toNat par_off.toNat cur_qn.toNat best_lit.toNat nq'.toNat sb' →
      FilterArInv h vs nrow_off.toNat 0 nq'.toNat sb' ar' →
      FilterMem hp h lm vs.watch_vec vs.repr ar' vs.watch_stk sb' R m' → Jclr (nq', tk', ()) m')
    (e : Expr Val Cont [i32])
    (he : e = Expr.group (sig := [[i32, i64, i64]]) (fun _Js => Blocks.cons (fun pm =>
      Expr.jump Jclr (Arg.var pm.fst, Arg.var pm.snd.fst, ())) Blocks.nil)
      fun Jmexit => Expr.group (sig := [[i64, i64]]) (fun Jmlp => Blocks.cons (fun pm =>
        Expr.let_ (Op.mk (.cmp .ult i64 .bool) (Arg.var pm.snd.fst, Arg.var endM, ())) fun p18 =>
        Expr.jnz (Arg.var p18.fst)
          (Expr.let_ (Op.mk (.mul i64) (Arg.var pm.snd.fst, Arg.imm 4#64, ())) fun p19 =>
           Expr.let_ (Op.mk (.add i64) (Arg.var h.watch_stk, Arg.var p19.fst, ())) fun p20 =>
           Expr.load i32 (Arg.var p20.fst) fun ld =>
           Expr.let_ (Op.mk (.add i64) (Arg.var pm.snd.fst, Arg.imm 1#64, ())) fun p21 =>
           Expr.let_ (Op.mk (.and i32) (Arg.var ld, Arg.imm 2147483648#32, ())) fun p22 =>
           Expr.let_ (Op.mk (.cmp .ne i32 .bool) (Arg.var p22.fst, Arg.imm 0#32, ())) fun p23 =>
           Expr.jnz (Arg.var p23.fst) (Expr.jump Jmlp.fst (Arg.var pm.fst, Arg.var p21.fst, ()))
             (Expr.let_ (Op.mk (.cmp .eq i32 .bool) (Arg.var ld, Arg.var qw, ())) fun p24 =>
              Expr.jnz (Arg.var p24.fst)
                (Expr.jump Jmlp.fst (Arg.var pm.fst, Arg.var p21.fst, ()))
                (Expr.let_ (Op.mk (.add i64) (Arg.var pm.fst, Arg.imm 1#64, ())) fun tk' =>
                 Expr.call "kissat_factor_match_large" (as := [i64, i32, i32, i32]) (bs := [.bool])
                   (Arg.var hp, Arg.var qw, Arg.var best_lit, Arg.var ld, ()) fun ok =>
                 Expr.jnz (Arg.var ok.fst)
                   (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p26 =>
                    Expr.let_ (Op.mk (.mul i64) (Arg.var p26.fst, Arg.imm 4#64, ())) fun p27 =>
                    Expr.let_ (Op.mk (.add i64) (Arg.var h.arena, Arg.var p27.fst, ())) fun p28 =>
                    Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p29 =>
                    Expr.let_ (Op.mk (.mul i64) (Arg.var p29.fst, Arg.imm 4#64, ())) fun p30 =>
                    Expr.let_ (Op.mk (.add i64) (Arg.var h.arena, Arg.var p30.fst, ())) fun p31 =>
                    Expr.load i32 (Arg.var p31.fst) fun ld1 =>
                    Expr.let_ (Op.mk (.or i32) (Arg.var ld1, Arg.imm 33554432#32, ())) fun p32 =>
                    Expr.store (t := i32) (Arg.var p32.fst) (Arg.var p28.fst)
                      (Expr.let_ (Op.mk (.add i32) (Arg.var nrow_off, Arg.var nq, ())) fun p33 =>
                       Expr.let_ (Op.mk (.zext 32 64) (Arg.var p33.fst, ())) fun p34 =>
                       Expr.let_ (Op.mk (.mul i64) (Arg.var p34.fst, Arg.imm 4#64, ())) fun p35 =>
                       Expr.let_ (Op.mk (.add i64) (Arg.var h.scratch_buf, Arg.var p35.fst, ()))
                         fun p36 => Expr.store (t := i32) (Arg.var ld) (Arg.var p36.fst)
                         (Expr.let_ (Op.mk (.add i32) (Arg.var par_off, Arg.var nq, ())) fun p37 =>
                          Expr.let_ (Op.mk (.zext 32 64) (Arg.var p37.fst, ())) fun p38 =>
                          Expr.let_ (Op.mk (.mul i64) (Arg.var p38.fst, Arg.imm 4#64, ()))
                            fun p39 => Expr.let_ (Op.mk (.add i64) (Arg.var h.scratch_buf,
                              Arg.var p39.fst, ())) fun p40 =>
                            Expr.store (t := i32) (Arg.var qi) (Arg.var p40.fst)
                            (Expr.let_ (Op.mk (.add i32) (Arg.var nq, Arg.imm 1#32, ())) fun p41 =>
                             Expr.jump Jmexit.fst (Arg.var p41.fst, Arg.var tk'.fst,
                               Arg.var p21.fst, ())))))
                   (Expr.jump Jmlp.fst (Arg.var tk'.fst, Arg.var p21.fst, ())))))
          (Expr.jump Jmexit.fst (Arg.var nq, Arg.var pm.fst, Arg.var pm.snd.fst, ()))) Blocks.nil)
      fun Jmlp => Expr.jump Jmlp.fst (Arg.var tk2, Arg.var qoff, ())) :
    wp Γ Q X e mp := by
  subst he
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have har_cur_len : ar.length = h.arena_cap.toNat := har_inv.1
  have hlm_cur_len : lm.length = 2 * h.max_vars.toNat := hlm_inv.1
  have har_le := hhb.arena_len_le; have har_lt := hhb.arena_cap_lt
  have hwcap_lt := hhb.wcap_lt; have hwlen_le := hhb.wlen_le
  have hmv_lt := hhb.max_vars_lt; have hcv_le := hhb.cur_vars_le
  have hsc_lt := hhb.scratch_cap_lt
  unfold dimacsBound at har_lt hwcap_lt hmv_lt hsc_lt
  have hbd := hw.layout.bounds min_l.toNat hmin_lt; have hsl := hw.slices min_l.toNat hmin_lt
  have hcongr := filterArBvaq_congr har_le har_len ha hnd har_cur_len (filterArInv_congr_pt har_inv)
  have har_eq_qw := filterArInv_clause_eq ha har_le har_inv hqw_ref
  have hqw_wf := ha.refs_wf qw.toNat hqw_ref
  have hlen_ml : ArrLensOk h factorMatchLargeArrs ((vs.set .lit_mark lm).set .arena ar) := by
    intro a ha_mem
    cases a <;> simp only [ArrVals.set, factorMatchLargeArrs, List.mem_cons,
      List.not_mem_nil, or_false] at ha_mem ⊢
    all_goals first | exact hlm_cur_len | exact har_cur_len | exact hlen _ ha_mem | contradiction
  have hqw_ref_ar : qw.toNat ∈ arenaClauseRefs ar h.arena_len.toNat := hcongr.1 ▸ hqw_ref
  have hqw_garb_ar : arenaClauseGarb ar qw.toNat = false :=
    (hcongr.2.1 qw.toNat hqw_ref).1 ▸ hqw_garb
  have hqw_sz_ar : arenaClauseSize ar qw.toNat = res.length + 1 := by
    rw [(hcongr.2.1 qw.toNat hqw_ref).2.1]
    have hl_len : (arenaClauseLits vs.arena qw.toNat).length = arenaClauseSize vs.arena qw.toNat :=
      by unfold arenaClauseLits; rw [List.length_map, List.length_take, List.length_drop, har_len]
         exact Nat.min_eq_left (by omega)
    have hp := hlits_perm.length_eq; simp only [List.length_cons] at hp; omega
  have hres_nodup : res.Nodup := filter_nodup_of_map hres_nd
  have hlm_sub_res : ∀ l < 2 * h.cur_vars.toNat,
      (((vs.set .lit_mark lm).set .arena ar).lit_mark[l]?.getD 0#8 &&& 2#8) ≠ 0#8 → l ∈ res := by
    intro l hl hl_b2; dsimp only [ArrVals.set] at hl_b2
    have hl_mv : l < 2 * h.max_vars.toNat := by omega
    obtain ⟨k, _, hk_lt, hk_eq, _⟩ := (hlm_inv.2.2 l hl_mv).mp hl_b2
    have hk_vs : (vs.arena[qw.toNat + 3 + k]?.getD 0#32).toNat = l := by
      rw [← hk_eq]; congr 2; exact (har_eq_qw.2 k (hcsz_eq ▸ hk_lt)).symm
    have hmem_qw : l ∈ arenaClauseLits vs.arena qw.toNat := by
      rw [← hk_vs]; exact filter_arena_lit_mem har_len har_le ha hqw_ref (hcsz_eq ▸ hk_lt)
    have hne_f : l ≠ (vs.scratch_buf[step - 1]?.getD 0#32).toNat := by
      intro heq; obtain ⟨_, _, _, _, hb0⟩ := (hlm_inv.2.2 l hl_mv).mp hl_b2
      rw [heq] at hb0; exact hlm1_r hb0
    exact hres_perm.symm.subset (List.mem_filter.mpr ⟨hmem_qw, bne_iff_ne.mpr hne_f⟩)
  dsimp only [FilterMem] at hmp
  refine wp_join_state (ts := [i32, i64, i64])
    (α := BitVec 32 × BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32))
    (fun (nq', tk', qp', _, _) => (nq', tk', qp', ()))
    (fun (nq', _, _, ar', sb') m' => nq'.toNat ≤ par_off.toNat - nrow_off.toNat ∧
      FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat cur_qn.toNat
        best_lit.toNat nq'.toNat sb' ∧ FilterArInv h vs nrow_off.toNat 0 nq'.toNat sb' ar' ∧
      FilterMem hp h lm vs.watch_vec vs.repr ar' vs.watch_stk sb' R m') ?_ ?_
  · intro _ ⟨nq', tk', qp', ar', sb'⟩ m' ⟨hnq', ho', ha', hm'⟩
    dsimp [Blocks.get, vals]; sym =>
      fsteps_nogrp
      · ftactic => exact hJclr nq' tk' ar' sb' m' hnq' ho' ha' hm'
  · intro Jmexit hJmexit
    refine wp_while_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
      (fun (tk_m, qp) => (tk_m, qp, ())) (fun (_, qp) => endM.toNat - qp.toNat)
      (fun (_, qp) m' => watchOff vs.watch_vec min_l.toNat ≤ qp.toNat ∧ qp.toNat ≤ endM.toNat ∧
        FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
          min_l.toNat qp.toNat (endM.toNat - qp.toNat) ∧
        FilterMem hp h lm vs.watch_vec vs.repr ar vs.watch_stk sb R m') ?_ ?_
    · intro Jmlp hJmlp; sym =>
        fsteps_nogrp
        · ftactic =>
            exact hJmlp (tk2, qoff) mp ⟨by rw [hqoff_nat]; omega,
              by rw [hqoff_nat, hqend_nat]; omega,
              by rw [hqoff_nat, hqend_nat, Nat.add_sub_cancel_left]; exact hsl, hmp⟩
    · intro Jmlp ⟨tk_m, qp⟩ m' ⟨hlo, hhi, hslice, hm'⟩ ih_mlp
      dsimp [Blocks.get, vals]; dsimp only [FilterMem] at hm'
      have hws_lt : ∀ qp' : BitVec 64, qp'.toNat < endM.toNat →
          qp'.toNat < vs.watch_stk.length ∧ (qp' + 1#64).toNat = qp'.toNat + 1 := by
        intro qp' hlt; rw [hqend_nat] at hlt
        exact ⟨by rw [hws_len]; omega, by
          rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hqp_lt : qp.toNat < endM.toNat := by assumption
            obtain ⟨hqp_ws, hqp1⟩ := hws_lt qp hqp_lt
            have hstep := filter_bin_slice_step hslice hqp_lt hqp_ws
            exact ih_mlp (tk_m, qp + 1#64) m' (by dsimp only; rw [hqp1]; omega)
              ⟨by rw [hqp1]; omega, by rw [hqp1]; omega, by rw [hqp1]; exact hstep.1, hm'⟩
        · ftactic =>
            have hqp_lt : qp.toNat < endM.toNat := by assumption
            obtain ⟨hqp_ws, hqp1⟩ := hws_lt qp hqp_lt
            have hocc := filter_occ_slice_info hslice hqp_lt hqp_ws (by simpa using (by assumption :
              (vs.watch_stk[qp.toNat] &&& 2147483648#32) = 0#32))
            exact ih_mlp (tk_m, qp + 1#64) m' (by dsimp only; rw [hqp1]; omega)
              ⟨by rw [hqp1]; omega, by rw [hqp1]; omega, by rw [hqp1]; exact hocc.2, hm'⟩
        · ftactic =>
            have hqp_lt : qp.toNat < endM.toNat := by assumption
            obtain ⟨hqp_ws, hqp1⟩ := hws_lt qp hqp_lt
            have hocc := filter_occ_slice_info hslice hqp_lt hqp_ws (by simpa using (by assumption :
              (vs.watch_stk[qp.toNat] &&& 2147483648#32) = 0#32))
            have hdr_ref_ar : vs.watch_stk[qp.toNat].toNat ∈
                arenaClauseRefs ar h.arena_len.toNat := hcongr.1 ▸ hocc.1
            have hm_ml := filterMem_to_matchLarge hm'
            refine wp_call_of_spec _ _ (hMatch _ _ _ _
              ⟨F_cur, h, ((vs.set .lit_mark lm).set .arena ar), res, _, hhb.max_vars_lt, hcv_le,
                hhb.arena_cap_lt, har_le, hlen_ml, hcongr.2.2.1, hcongr.2.2.2, hqw_ref_ar,
                hqw_garb_ar, hdr_ref_ar, hres_nodup, hres_lt, hqw_sz_ar, hlm_sub_res, hm_ml,
                fun r hr => ?_⟩)
            cases r
            · simp at hr; sym =>
                fsteps_nogrp
                · ftactic =>
                    exact ih_mlp (tk_m + 1#64, qp + 1#64) m' (by dsimp only; rw [hqp1]; omega)
                      ⟨by rw [hqp1]; omega, by rw [hqp1]; omega, by rw [hqp1]; exact hocc.2, hm'⟩
            · obtain ⟨hdr_g_ar, hdr_nbvaq_ar, hdr_sz_ar, hbl_mem_ar, hdr_perm_ar, hdr_filt_ar,
                hdr_ent_ar⟩ := hr rfl
              have hdr_wf := ha.refs_wf _ hocc.1
              have hdr_lt_cap : vs.watch_stk[qp.toNat].toNat < h.arena_cap.toNat := by omega
              have hdr_ar_len : (BitVec.setWidth 64 vs.watch_stk[qp.toNat]).toNat <
                  ar.length := by
                rw [har_cur_len, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                exact hdr_lt_cap
              have hno_nq_lt : (nrow_off + nq).toNat < sb.length := by
                rw [hsb_cur_len, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
              have hpo_nq_lt : (par_off + nq).toNat < sb.length + 1 := by
                rw [hsb_cur_len, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i _ ar' har'_eq _ _ _ sb1 hsb1_eq _ _ _ sb2 hsb2_eq _ hm_ok
                    let dr := vs.watch_stk[qp.toNat]
                    have hdr_bin0 : (dr &&& 0x80000000#32) = 0#32 := by simpa using (by assumption :
                      (vs.watch_stk[qp.toNat] &&& 2147483648#32) = 0#32)
                    have hdr_nbvaq : (ar[dr.toNat]'(by rw [har_cur_len]; exact hdr_lt_cap) &&&
                        0x02000000#32) = 0#32 := by
                      dsimp only [ArrVals.set] at hdr_nbvaq_ar
                      rwa [List.getElem?_eq_getElem (by rw [har_cur_len]; exact hdr_lt_cap),
                        Option.getD_some] at hdr_nbvaq_ar
                    have hdr_eq_vs := hcongr.2.1 dr.toNat hocc.1
                    have hqw_eq_vs := hcongr.2.1 qw.toNat hqw_ref
                    have hok_new : FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat
                        vs.arena best_lit.toNat dr res := by
                      dsimp only [FactorRowEntryOk]; rw [ite_eq_right (fun h => h hdr_bin0)]
                      dsimp only [ArrVals.set, Arg.val] at hdr_g_ar hdr_sz_ar hbl_mem_ar
                      dsimp only [ArrVals.set, Arg.val] at hdr_perm_ar hdr_filt_ar
                      dsimp only [dr]
                      refine ⟨hocc.1, hdr_eq_vs.1 ▸ hdr_g_ar, ?_, ?_, ?_, ?_, ?_⟩
                      · rw [← hdr_eq_vs.2.1, hdr_sz_ar, hqw_eq_vs.2.1]; exact hqw_sz3
                      · rw [← hdr_eq_vs.2.1, hdr_sz_ar, hqw_eq_vs.2.1]; exact hqw_sz5
                      · rw [← hdr_eq_vs.2.2]; exact hbl_mem_ar
                      · rw [← hdr_eq_vs.2.2]; exact hdr_filt_ar
                      · rw [← hdr_eq_vs.2.2]; exact hdr_perm_ar
                    have hnq1 : (nq + 1#32).toNat = nq.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    have hqi_bv : BitVec.ofNat 32 qi.toNat = qi :=
                      BitVec.eq_of_toNat_eq (by simp)
                    have hho_push := filterOutInv_push hout hno_po hpo_fit hnq_lt hqi_lt
                      qi.isLt (nw := dr) hres_lt hres_nd (hqw_orig ▸ hok_old) hok_new
                      (fun t ht => hent_prev t (by omega)) hdr_ent_ar
                    have hha_push := filterArInv_push_large har_inv (par_off := par_off.toNat)
                      (par_idx := qi.toNat) (by omega) (by omega) hdr_bin0 hocc.1 hdr_lt_cap
                      hdr_nbvaq
                    have hsb2_eq' : sb2 = (sb.set (nrow_off.toNat + nq.toNat) dr).set
                        (par_off.toNat + nq.toNat) (BitVec.ofNat 32 qi.toNat) := by
                      rw [hsb2_eq, hsb1_eq, hqi_bv]
                    have har'_eq' : ar' = ar.set dr.toNat (ar[dr.toNat] ||| 0x02000000#32) := by
                      rw [har'_eq]
                    refine hJmexit (nq + 1#32, tk_m + 1#64, qp + 1#64, ar', sb2) _
                      ⟨by rw [hnq1]; omega, by rw [hnq1, hsb2_eq']; exact hho_push,
                       by rw [hnq1, hsb2_eq', har'_eq']; exact hha_push.2, by framecalc⟩
        · ftactic =>
            exact hJmexit (nq, tk_m, qp, ar, sb) m' ⟨Nat.le_of_lt hnq_lt, hout, har_inv, hm'⟩

private theorem filter_watch_shl_bounds {h : FullHdr} {wv : List (BitVec 32)} {x : BitVec 32}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hwv_len : wv.length = 4 * h.max_vars.toNat) (hx : x.toNat < 2 * h.cur_vars.toNat) :
    (BitVec.setWidth 64 x <<< (1 : Nat)).toNat = 2 * x.toNat ∧
    (BitVec.setWidth 64 x <<< (1 : Nat)).toNat < wv.length ∧
    (BitVec.setWidth 64 x <<< 1#64 + 1#64).toNat < wv.length ∧
    (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32).toNat = 2 * x.toNat ∧
    (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32).toNat < wv.length ∧
    (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32 + 1#64).toNat < wv.length := by
  unfold dimacsBound at hmv_lt
  have hshl : (BitVec.setWidth 64 x <<< (1 : Nat)).toNat = 2 * x.toNat := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
    have : x.toNat < 2 ^ 63 := by omega
    omega
  have hshl_bv : (BitVec.setWidth 64 x <<< 1#64).toNat = 2 * x.toNat := by
    change (BitVec.setWidth 64 x <<< (1 : Nat)).toNat = _; exact hshl
  have hshl_se : (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32).toNat = 2 * x.toNat :=
    hshl_bv
  have hlt1 : (BitVec.setWidth 64 x <<< 1#64 + 1#64).toNat < wv.length := by
    rw [hwv_len, BitVec.toNat_add, hshl_bv, show (1#64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨hshl, by rw [hwv_len, hshl]; omega, hlt1, hshl_se,
    by rw [hwv_len, hshl_se]; omega, hlt1⟩

private theorem filter_watch_vec_ends {h : FullHdr} {wv : List (BitVec 32)} {q : Nat}
    (hwv_len : wv.length = 4 * h.max_vars.toNat) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwcap_lt : h.wcap.toNat < 2 * dimacsBound) (hwlen_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hq : q < 2 * h.cur_vars.toNat) (hbd : watchOff wv q + watchSize wv q ≤ h.wlen.toNat) :
    (BitVec.setWidth 64 (wv[2 * q]'(by rw [hwv_len]; omega))).toNat = watchOff wv q ∧
    (BitVec.setWidth 64 (wv[2 * q + 1]'(by rw [hwv_len]; omega))).toNat = watchSize wv q ∧
    (BitVec.setWidth 64 (wv[2 * q]'(by rw [hwv_len]; omega)) +
      BitVec.setWidth 64 (wv[2 * q + 1]'(by rw [hwv_len]; omega))).toNat =
      watchOff wv q + watchSize wv q := by
  unfold dimacsBound at hwcap_lt
  have h0 : (BitVec.setWidth 64 (wv[2 * q]'(by rw [hwv_len]; omega))).toNat = watchOff wv q := by
    rw [BitVec.toNat_setWidth, watchOff, List.getElem?_eq_getElem (by rw [hwv_len]; omega),
      Option.getD_some, Nat.mod_eq_of_lt (by
        have := (wv[2 * q]'(by rw [hwv_len]; omega)).isLt; omega)]
  have h1 : (BitVec.setWidth 64 (wv[2 * q + 1]'(by rw [hwv_len]; omega))).toNat =
      watchSize wv q := by
    rw [BitVec.toNat_setWidth, watchSize, List.getElem?_eq_getElem (by rw [hwv_len]; omega),
      Option.getD_some, Nat.mod_eq_of_lt (by
        have := (wv[2 * q + 1]'(by rw [hwv_len]; omega)).isLt; omega)]
  exact ⟨h0, h1, by rw [BitVec.toNat_add, h0, h1, Nat.mod_eq_of_lt (by omega)]⟩

private theorem filter_clr_lm_transfer {h : FullHdr} {ar ar0 ar' : List (BitVec 32)}
    {lm0 lm : List (BitVec 8)} {qw csz k : Nat}
    (hlm : LmBit2Inv h ar0 lm0 qw 0 k lm) (hk : k ≤ csz)
    (har : ∀ t, t < csz → ar0[qw + 3 + t]? = ar[qw + 3 + t]?)
    (har' : ∀ t, t < csz → ar'[qw + 3 + t]? = ar[qw + 3 + t]?) :
    LmBit2ClrInv h ar' lm0 qw 0 csz lm := by
  have h0 := lmBit2ClrInv_of_lmBit2Inv hlm hk
  refine ⟨h0.1, h0.2.1, fun l hl hb2 => ?_⟩
  obtain ⟨t, ht1, ht2, hteq⟩ := h0.2.2 l hl hb2
  refine ⟨t, ht1, ht2, ?_⟩
  rw [← hteq]; congr 2; exact (har' t ht2).trans (har t ht2).symm

public theorem kissat_factor_filter_row_wp {Γ : Env}
    (hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec)
    (hMatch : Γ.Has "kissat_factor_match_large" factorMatchLargeSpec) :
    ∀ a m Q X, factorFilterRowSpec a m Q X →
      Func.wp Γ kissat_factor_filter_row_body a m Q X := by
  rintro ⟨hp, row_off, nrow_off, par_off, cur_qn, best_lit, ⟨⟩⟩ m Q X hPre
  rcases hPre with ⟨F_cur, h, vs, step, bump, R, hhb, hlen, ha, hw, hnd, hl0, hdm, hscap,
    hs1, hslt, hro, hcqn, hnro, hno_po, hpo_fit, hbest, hmat, hlm2, hlm1, hm, hQ⟩
  dsimp only [Func.wp, kissat_factor_filter_row_body, vals]
  have hm0 := filterMem_of_arrSet hm; clear hm; dsimp only [FilterMem] at hm0
  have hsb_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hsc_lt := hhb.scratch_cap_lt; unfold dimacsBound at hsc_lt
  sym =>
    fsteps_nogrp
    · ftactic =>
        fcall! hClines; sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_while_state (ts := [i32, i32, i64])
                (α := BitVec 32 × BitVec 32 × BitVec 64 × List (BitVec 32) × List (BitVec 32))
                (fun (nq, qi, tk, _, _) => (nq, qi, tk, ()))
                (fun (_, qi, _, _, _) => cur_qn.toNat - qi.toNat)
                (fun (nq, qi, tk, ar, sb) mp => qi.toNat ≤ cur_qn.toNat ∧
                  nq.toNat ≤ par_off.toNat - nrow_off.toNat ∧
                  FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat
                    cur_qn.toNat best_lit.toNat nq.toNat sb ∧
                  FilterArInv h vs nrow_off.toNat 0 nq.toNat sb ar ∧
                  FilterMem hp h vs.lit_mark vs.watch_vec vs.repr ar vs.watch_stk sb R mp) ?_ ?_
              · intro J hJ; sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hJ (0#32, 0#32, 1#64 + factorClauseLines (BitVec.setWidth 64 cur_qn),
                        vs.arena, vs.scratch_buf) m
                        ⟨Nat.zero_le _, Nat.zero_le _, filterOutInv_init hsb_len,
                         filterArInv_init har_len hsb_len (by omega), hm0⟩
              · intro J ⟨nq, qi, tk, ar, sb⟩ mp ⟨hqi_le, hnq_le, hout, har_inv, hmp⟩ ih
                dsimp only [Blocks.get, vals]
                apply wp_join0 (fun m' =>
                  FilterMem hp h vs.lit_mark vs.watch_vec vs.repr ar vs.watch_stk sb R m')
                · intro _ m' hm'
                  dsimp only [Blocks.get, vals]
                  refine filter_cleanup_wp hhb hlen hno_po hpo_fit hnq_le hout har_inv hm'
                    (fun ant' m'' hm'' => hQ nq sb ant' m'' hout.1 hnq_le hout.2.2.1
                      hout.2.2.2 (filterMem_to_arrSet hm'')) _ rfl
                · intro Jcond hJcond; sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hqi_lt : qi.toNat < cur_qn.toNat := by assumption
                        have hnq_lt : nq.toNat < par_off.toNat - nrow_off.toNat := by
                          have hsub : (par_off - nrow_off).toNat =
                              par_off.toNat - nrow_off.toNat := by
                            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hno_po)]
                          rw [← hsub]; exact hc
                        have hsb_cur_len : sb.length = h.scratch_cap.toNat := hout.1
                        have hm_r := hmat.2.2.2.2.2 (step - 1) (by omega)
                        have hro_qi : (row_off + qi).toNat = row_off.toNat + qi.toNat := by
                          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                        have hro_qi_lt : (row_off + qi).toNat < sb.length := by
                          rw [hro_qi, hsb_cur_len]; omega
                        dsimp only [FilterMem] at hmp; sym =>
                          fsteps_nogrp
                          · ftactic =>
                              apply wp_join_state (ts := [i32, i64])
                                (α := BitVec 32 × BitVec 64 × List (BitVec 32) × List (BitVec 32))
                                (fun (nq', tk', _, _) => (nq', tk', ()))
                                (fun (nq', tk', ar', sb') m'' =>
                                  nq'.toNat ≤ par_off.toNat - nrow_off.toNat ∧
                                  FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat
                                    par_off.toNat cur_qn.toNat best_lit.toNat nq'.toNat sb' ∧
                                  FilterArInv h vs nrow_off.toNat 0 nq'.toNat sb' ar' ∧
                                  FilterMem hp h vs.lit_mark vs.watch_vec vs.repr ar' vs.watch_stk
                                    sb' R m'') ?_ ?_
                              · intro Jstep ⟨nq', tk', ar', sb'⟩ m'' ⟨hnq', ho', ha', hm'⟩
                                dsimp [Blocks.get, vals]
                                have hqi1 : (qi + 1#32).toNat = qi.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact ih (nq', qi + 1#32, tk', ar', sb') m''
                                        (by dsimp only; rw [hqi1]; omega)
                                        ⟨by rw [hqi1]; omega, hnq', ho', ha', hm'⟩
                              · intro Jstep hJstep; sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hro_bound :
                                          row_off.toNat + qi.toNat < nrow_off.toNat := by
                                        rw [← hro, ← hcqn] at hm_r; omega
                                      have hqw_orig : sb[row_off.toNat + qi.toNat] =
                                          vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32 := by
                                        have hp_eq := hout.2.2.1 (row_off.toNat + qi.toNat)
                                          (by omega) (by omega) (by omega)
                                        rw [← Option.some_inj,
                                          ← List.getElem?_eq_getElem (by rw [hsb_cur_len]; omega),
                                          hp_eq, List.getElem?_eq_getElem (by rw [hsb_len]; omega),
                                          Option.getD_some]
                                      have hbin_flg :
                                          (vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32 &&&
                                            0x80000000#32) ≠ 0#32 := by
                                        rw [← hqw_orig]; exact hc
                                      obtain ⟨res, _, _, hok_old, hent_prev, _⟩ :=
                                        hm_r.2.2.2.2.2 qi.toNat (hcqn ▸ hqi_lt)
                                      rw [← hro] at hok_old
                                      dsimp only [FactorRowEntryOk] at hok_old
                                      rw [ite_eq_left hbin_flg] at hok_old
                                      rcases hok_old with ⟨hq_lt, hres_eq, hent_q⟩
                                      have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat :=
                                        hlen .watch_vec (by decide)
                                      have hrp_len : vs.repr.length = 2 * h.max_vars.toNat :=
                                        hlen .repr (by decide)
                                      have hws_len : vs.watch_stk.length = h.wcap.toNat :=
                                        hlen .watch_stk (by decide)
                                      have hq_eq : (sb[row_off.toNat + qi.toNat] &&&
                                          2147483647#32).toNat = ((vs.scratch_buf[row_off.toNat +
                                          qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat := by
                                        rw [hqw_orig]
                                      have ⟨hq_shl_val, hq_shl0, hq_shl1, _, _, _⟩ :=
                                        filter_watch_shl_bounds
                                          (x := sb[row_off.toNat + qi.toNat] &&& 2147483647#32)
                                          hhb.cur_vars_le hhb.max_vars_lt hwv_len
                                          (by rw [hq_eq]; exact hq_lt)
                                      have hq_rp : (sb[row_off.toNat + qi.toNat] &&&
                                          2147483647#32).toNat < vs.repr.length := by
                                        rw [hrp_len, hq_eq]; have := hhb.cur_vars_le; omega
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            fcall! hClines; sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  let qNat :=
                                                    sb[row_off.toNat + qi.toNat].toNat % 2 ^ 31
                                                  have hqNat_eq : qNat =
                                                      ((vs.scratch_buf[row_off.toNat +
                                                        qi.toNat]?.getD 0#32) &&&
                                                        0x7FFFFFFF#32).toNat := by
                                                    dsimp only [qNat]; rw [← hq_eq]; grind
                                                  have hq_lt_cv : qNat < 2 * h.cur_vars.toNat := by
                                                    rw [hqNat_eq]; exact hq_lt
                                                  have ⟨hq0, _, hqe⟩ := filter_watch_vec_ends
                                                    hwv_len hhb.cur_vars_le hhb.wcap_lt hhb.wlen_le
                                                    hq_lt_cv (hw.layout.bounds qNat hq_lt_cv)
                                                  refine filter_bin_wp hhb hlen hw hro hno_po
                                                    hpo_fit hnq_lt hqi_lt hsb_len hsb_cur_len hout
                                                    har_inv hqw_orig hbin_flg hq_lt
                                                    (fun t ht => hres_eq ▸ hent_prev t (by omega))
                                                    hent_q (hq0.trans (congrArg (watchOff
                                                      vs.watch_vec) hqNat_eq)) (hqe.trans (congrArg
                                                      (fun k => watchOff vs.watch_vec k +
                                                        watchSize vs.watch_vec k) hqNat_eq))
                                                    (by dsimp only [FilterMem]; exact hmp)
                                                    (fun nq' sb' m' hnq' ho' ha' hm' =>
                                                      hJstep (nq', _, _, sb') m'
                                                        ⟨hnq', ho', ha', hm'⟩) _ rfl
                                  · ftactic =>
                                      have hro_bound :
                                          row_off.toNat + qi.toNat < nrow_off.toNat := by
                                        have hm_r := hmat.2.2.2.2.2 (step - 1) (by omega)
                                        rw [← hro, ← hcqn] at hm_r; omega
                                      have hqw_orig : sb[row_off.toNat + qi.toNat] =
                                          vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32 := by
                                        have hp_eq := hout.2.2.1 (row_off.toNat + qi.toNat)
                                          (by omega) (by omega) (by omega)
                                        rw [← Option.some_inj,
                                          ← List.getElem?_eq_getElem (by rw [hsb_cur_len]; omega),
                                          hp_eq, List.getElem?_eq_getElem (by rw [hsb_len]; omega),
                                          Option.getD_some]
                                      have hbin0 : (vs.scratch_buf[row_off.toNat + qi.toNat]?.getD
                                          0#32 &&& 0x80000000#32) = 0#32 := by
                                        rw [← hqw_orig]; exact hc
                                      have hm_r := hmat.2.2.2.2.2 (step - 1) (by omega)
                                      obtain ⟨res, hres_lt, hres_nd, hok_old, hent_prev, _⟩ :=
                                        hm_r.2.2.2.2.2 qi.toNat (hcqn ▸ hqi_lt)
                                      rw [← hro] at hok_old; have hok_old_r := hok_old
                                      dsimp only [FactorRowEntryOk] at hok_old
                                      rw [ite_eq_right (fun h => h hbin0)] at hok_old
                                      rcases hok_old with ⟨hqw_ref, hqw_garb, hsz3, hsz5, hf_mem,
                                        hres_perm, hlits_perm⟩
                                      have hqw_ref' : sb[row_off.toNat + qi.toNat].toNat ∈
                                          arenaClauseRefs vs.arena h.arena_len.toNat :=
                                        hqw_orig ▸ hqw_ref
                                      have hqw_garb' : arenaClauseGarb vs.arena
                                          sb[row_off.toNat + qi.toNat].toNat = false :=
                                        hqw_orig ▸ hqw_garb
                                      have hwf := ha.refs_wf _ hqw_ref'
                                      have har_cur_len : ar.length = h.arena_cap.toNat := har_inv.1
                                      have har_len_le := hhb.arena_len_le
                                      have har_cap_lt := hhb.arena_cap_lt
                                      unfold dimacsBound at har_cap_lt
                                      have hqw2_lt : (BitVec.setWidth 64 sb[row_off.toNat +
                                          qi.toNat] + 2#64).toNat < ar.length := by
                                        rw [har_cur_len, BitVec.toNat_add, BitVec.toNat_setWidth,
                                          show (2#64).toNat = 2 from rfl]; omega
                                      have har_eq :=
                                        filterArInv_clause_eq ha har_len_le har_inv hqw_ref'
                                      have hcsz_eq :
                                          (ar[sb[row_off.toNat + qi.toNat].toNat + 2]).toNat =
                                            arenaClauseSize vs.arena
                                              sb[row_off.toNat + qi.toNat].toNat := by
                                        unfold arenaClauseSize
                                        rw [← har_eq.1, List.getElem?_eq_getElem
                                          (by rw [har_cur_len]; omega), Option.getD_some]
                                      have hlm1_step : (vs.lit_mark[(vs.scratch_buf[step - 1]?.getD
                                          0#32).toNat]?.getD 0#8 &&& 1#8) ≠ 0#8 :=
                                        hlm1 (step - 1) (by omega)
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            refine filter_mark_loop_wp (step := nq.toNat)
                                              (nrow_off := nrow_off) hhb hlen ha hlm2 har_inv
                                              hqw_ref' hqw_garb' hcsz_eq hmp ?_ _ rfl
                                            intro Jp ml md fc k lm m1 hk_le hlm1_k hfc1 hml_ok hm1
                                            dsimp [Blocks.get, vals]
                                            refine filter_clr_lm_wp (hp := hp) (R := R)
                                              (nrow_off := nrow_off)
                                              (P_out := fun nq' sb' hi' =>
                                                hi' = nq'.toNat ∧
                                                nq'.toNat ≤ par_off.toNat - nrow_off.toNat ∧
                                                FilterOutInv F_cur h vs step row_off.toNat
                                                  nrow_off.toNat par_off.toNat cur_qn.toNat
                                                  best_lit.toNat nq'.toNat sb')
                                              hhb hlen ha hnd hlm2 hqw_ref' hqw_garb' hcsz_eq
                                              ?_ ?_ _ rfl
                                            · intro Jclr hJclr_cb
                                              dsimp only [FilterMem] at hm1
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hfc_eq : fc = 1#32 := by assumption
                                                    have hml_ne : ml ≠ 0xFFFFFFFF#32 := hc
                                                    have hml_cv := hml_ok hml_ne
                                                    have hwv_len : vs.watch_vec.length =
                                                        4 * h.max_vars.toNat :=
                                                      hlen .watch_vec (by decide)
                                                    have ⟨_, _, _, hshl1, hml0_wv, hml1_wv⟩ :=
                                                      filter_watch_shl_bounds hhb.cur_vars_le
                                                        hhb.max_vars_lt hwv_len hml_cv
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          fcall! hClines
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic =>
                                                                have hlm_full : LmBit2Inv h ar
                                                                    vs.lit_mark sb[row_off.toNat +
                                                                    qi.toNat].toNat 0
                                                                    (ar[sb[row_off.toNat +
                                                                      qi.toNat].toNat + 2]).toNat
                                                                    lm := hfc1 hfc_eq ▸ hlm1_k
                                                                have hml_bd :=
                                                                  hw.layout.bounds _ hml_cv
                                                                have ⟨hqoff_nat, _, hqend_nat⟩ :=
                                                                  filter_watch_vec_ends hwv_len
                                                                    hhb.cur_vars_le hhb.wcap_lt
                                                                    hhb.wlen_le hml_cv hml_bd
                                                                refine filter_match_loop_wp hMatch
                                                                  hhb hlen ha hw hnd hro hno_po
                                                                  hpo_fit hnq_lt hqi_lt hsb_len
                                                                  hsb_cur_len hout har_inv hlm_full
                                                                  hlm2 hlm1_step hml_cv hqw_orig
                                                                  hqw_ref' hqw_garb'
                                                                  (hqw_orig ▸ hsz3)
                                                                  (hqw_orig ▸ hsz5)
                                                                  hcsz_eq hres_lt hres_nd
                                                                  (hqw_orig ▸ hok_old_r)
                                                                  (fun t ht => hent_prev t
                                                                    (by omega))
                                                                  (hqw_orig ▸ hres_perm)
                                                                  (hqw_orig ▸ hlits_perm) hqoff_nat
                                                                  hqend_nat hm1 ?_ _ rfl
                                                                intro nq' tk' ar' sb' m2 hnq' ho'
                                                                  ha' hm2
                                                                have har'_eq :=
                                                                  filterArInv_clause_eq ha
                                                                    har_len_le ha' hqw_ref'
                                                                exact hJclr_cb nq' tk' ar' sb' lm
                                                                  nq'.toNat m2 ⟨rfl, hnq', ho'⟩
                                                                  ha' (filter_clr_lm_transfer
                                                                    hlm1_k hk_le
                                                                    (fun t ht => har_eq.2 t
                                                                      (hcsz_eq ▸ ht))
                                                                    (fun t ht => har'_eq.2 t
                                                                      (hcsz_eq ▸ ht))) hm2
                                                · ftactic =>
                                                    exact hJclr_cb nq (tk + 1#64) ar sb lm nq.toNat
                                                      m1 ⟨rfl, Nat.le_of_lt hnq_lt, hout⟩ har_inv
                                                      (lmBit2ClrInv_of_lmBit2Inv hlm1_k hk_le) hm1
                                                · ftactic =>
                                                    exact hJclr_cb nq (tk + 1#64) ar sb lm nq.toNat
                                                      m1 ⟨rfl, Nat.le_of_lt hnq_lt, hout⟩ har_inv
                                                      (lmBit2ClrInv_of_lmBit2Inv hlm1_k hk_le) hm1
                                            · intro nq' tk' ar' sb' hi' m2 ⟨hhi', hnq', ho'⟩
                                                ha' hm2; subst hhi'
                                              exact hJstep (nq', tk', ar', sb') m2
                                                ⟨hnq', ho', ha', hm2⟩
                    · ftactic => exact hmp
                    · ftactic => exact hmp

end LeanQbe.T.Examples.Kissat.Proofs.Factor
