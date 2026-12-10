/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute_clauses
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteArHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteArLoops
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Canonical FrameCalc WP Proof for `kissat_substitute_clauses`
(`Proofs.Substitute.kissat_substitute_clauses`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Substitute
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common hiding bv64_mul4_div4 bv32_setWidth64_toNat

private theorem ra_wp_call {Γ : Env} {rs ps rets : List Ty} {Q : Post rs} {X : XPost}
    {f : String} {args : Tup (Arg Val) ps} {k : Tup Val rets → Expr Val Cont rs}
    {m : Mem 64} {S : Spec ps rets}
    (hf : Γ.Has f S) (hcall : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f args k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, hf (vals args) m _ X hcall,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem ra_m6_focus {F : SubstExtraFrame} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstM6Mem hp h ext substClausesArrs vs ⋆ F hp h ⋆ R) m) :
    (SubstMem hp h substClausesArrs vs ⋆ F hp h ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m := by
  unfold SubstM6Mem at hm; unfold SubstMem; framecalc using hm

private theorem ra_m6_unfocus {F : SubstExtraFrame} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstMem hp h substClausesArrs vs ⋆ F hp h ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m) :
    (SubstM6Mem hp h ext substClausesArrs vs ⋆ F hp h ⋆ R) m := by
  unfold SubstMem at hm; unfold SubstM6Mem; framecalc using hm

private structure RaEmitPure (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 h : FullHdr) (vs0 vs_t vs : ArrVals) (un k : Nat) : Prop where
  fr : DenseHdrFrame h0 h
  hb : SubstHdrBounds h
  len : ArrLensOk h substClausesArrs vs
  inv : SubstRewriteInvW F0 F_cur h vs
  wat_oom : DenseWatchLargeOk (h.set_oom 1#64) vs
  nol : RaNoLargePres h0 h vs0 vs
  fl_eq : h.fuel = h0.fuel
  al_eq : h.arena_len = h0.arena_len
  fred_eq : h.first_reducible = h0.first_reducible
  ar_eq : vs.arena = vs_t.arena
  rp_eq : vs.repr = vs0.repr
  lm_eq : vs.lit_mark = vs_t.lit_mark
  ws1_eq : vs.work_stk1 = vs_t.work_stk1
  un_le : un ≤ 2 * h.max_vars.toNat
  ustk_ok : UnitsSoundInv F_cur h.cur_vars.toNat vs_t.work_stk1 un
  k_le : k ≤ un
  gu_eq : vs.glue_used[23]? = vs0.glue_used[23]?

private theorem ra_emit_after_unit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h7 h8 : FullHdr} {vs0 vs_t vs7 vs8 : ArrVals} {un k : Nat}
    (he : RaEmitPure F0 F_cur h0 h7 vs0 vs_t vs7 un k) (hk_lt : k < un)
    (hfr8 : DenseHdrFrame h7 h8) (hb8 : SubstHdrBounds h8)
    (hlen8 : ArrLensOk h8 substClausesArrs vs8) (hw8 : CoreWitnessInv F0 F_cur h8 vs8)
    (hwat_o8 : DenseWatchLargeOk (h8.set_oom 1#64) vs8)
    (hl08 : h8.cur_level = 0#64) (hdm8 : h8.dense_mode = 0#64)
    (hfl8 : h8.fuel = h7.fuel) (hal8 : h8.arena_len = h7.arena_len)
    (hfrd8 : h8.first_reducible = h7.first_reducible) (har8 : vs8.arena = vs7.arena)
    (hpres8 : ∀ a ∈ substClausesArrs, a ∉ Spec.Clause.assignUnitArrs → vs8 a = vs7 a) :
    RaEmitPure F0 F_cur h0 h8 vs0 vs_t vs8 un (k + 1) := by
  have hcv78 : h8.cur_vars = h7.cur_vars := hfr8.cur_vars
  have hmv78 : h8.max_vars = h7.max_vars := congrArg FullHdrCfg.max_vars hfr8.cfg
  have hrp8 : vs8.repr = vs7.repr := hpres8 .repr (by decide) (by decide)
  have hlm8 : vs8.lit_mark = vs7.lit_mark := hpres8 .lit_mark (by decide) (by decide)
  have hws1_8 : vs8.work_stk1 = vs7.work_stk1 := hpres8 .work_stk1 (by decide) (by decide)
  have hwv8 : vs8.watch_vec = vs7.watch_vec := hpres8 .watch_vec (by decide) (by decide)
  have hws8 : vs8.watch_stk = vs7.watch_stk := hpres8 .watch_stk (by decide) (by decide)
  have hinv8 : SubstRewriteInvW F0 F_cur h8 vs8 :=
    ⟨⟨hw8, hl08, by rw [hal8, har8]; exact he.inv.core.arena_nodup, hdm8⟩,
     fun x hx => by rw [hlm8]; exact he.inv.lit_mark_zero x (by rw [← hmv78]; exact hx)⟩
  have hnol78 : RaNoLargePres h7 h8 vs7 vs8 :=
    raNoLargePres_congr_wv_ws (raNoLargePres_refl h7 vs7) hcv78 hwv8 hws8
  exact
    ⟨DenseHdrFrame.trans he.fr hfr8, hb8, hlen8, hinv8, hwat_o8,
     raNoLargePres_trans he.nol hnol78, hfl8.trans he.fl_eq, hal8.trans he.al_eq,
     hfrd8.trans he.fred_eq,
     har8.trans he.ar_eq, hrp8.trans he.rp_eq, hlm8.trans he.lm_eq, hws1_8.trans he.ws1_eq,
     by rw [hmv78]; exact he.un_le, by rw [hcv78]; exact he.ustk_ok, by omega,
     (congrArg (·[23]?) (hpres8 .glue_used (by decide) (by decide))).trans he.gu_eq⟩

private theorem ra_emit_neg_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h7 : FullHdr} {vs0 vs_t vs7 : ArrVals} {un k : Nat} {u : BitVec 32}
    (he : RaEmitPure F0 F_cur h0 h7 vs0 vs_t vs7 un k)
    (hu_lt7 : u.toNat < 2 * h7.cur_vars.toNat) (hu_va : u.toNat < vs7.values.length)
    (hu_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [u.toNat]))
    (hneg_bv : BitVec.slt (BitVec.signExtend 32 (vs7.values[u.toNat]'hu_va)) 0#32) :
    F0.Unsat ∧
    DenseHdrFrame h0 (h7.set_inconsistent 1#64) ∧ SubstHdrBounds (h7.set_inconsistent 1#64) ∧
    ArrLensOk (h7.set_inconsistent 1#64) substClausesArrs vs7 ∧
    SubstRewriteInvW F0 F_cur (h7.set_inconsistent 1#64) vs7 ∧
    DenseWatchLargeOk ((h7.set_inconsistent 1#64).set_oom 1#64) vs7 ∧
    RaNoLargePres h0 (h7.set_inconsistent 1#64) vs0 vs7 := by
  have hv_ff : vs7.values[u.toNat]?.getD 0#8 = 0xFF#8 := by
    rw [List.getElem?_eq_getElem hu_va, Option.getD_some]
    rcases he.inv.core.witness.vals_domain u.toNat hu_lt7 with hv0 | hv1 | hvff
    · rw [List.getElem?_eq_getElem hu_va, Option.getD_some] at hv0
      rw [hv0] at hneg_bv; cases hneg_bv
    · rw [List.getElem?_eq_getElem hu_va, Option.getD_some] at hv1
      rw [hv1] at hneg_bv; cases hneg_bv
    · rw [List.getElem?_eq_getElem hu_va, Option.getD_some] at hvff; exact hvff
  have hnl_lt : litNeg u.toNat < 2 * h7.cur_vars.toNat := litNeg_lt_two_mul hu_lt7
  have hnl_pos : vs7.values[litNeg u.toNat]?.getD 0#8 = 1#8 :=
    (he.inv.core.witness.vals_neg_iff u.toNat hu_lt7).mp hv_ff
  have hnl_lvl : (vs7.level[litNeg u.toNat / 2]?.getD 0#32).toNat = 0 := by
    have hle := he.inv.core.witness.vals_lvl_le (litNeg u.toNat) hnl_lt hnl_pos
    rw [he.inv.core.cur_level_zero] at hle; exact Nat.le_zero.mp hle
  have hnl_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [litNeg u.toNat]) :=
    he.inv.core.witness.vals_level0_sound (litNeg u.toNat) hnl_lt hnl_pos hnl_lvl
  have hunsat_cur : (cnfOfClauses F_cur).Unsat := by
    rw [CNF.unsat_iff_not_sat]; intro σ hσ
    have hhu := hu_ent; rw [CNF.entails_clause_def] at hhu
    have hhn := hnl_ent; rw [CNF.entails_clause_def] at hhn
    have h1 := (sat_cnfClause_singleton σ u.toNat).mp (hhu σ hσ)
    have h2 := (sat_cnfClause_singleton σ (litNeg u.toNat)).mp (hhn σ hσ)
    rw [litVar_litNeg, litSign_litNeg] at h2; simp [h1] at h2
  have hunsat0 : F0.Unsat := he.inv.core.witness.ext_sound.2 hunsat_cur
  have hfr_inc : DenseHdrFrame h7 (h7.set_inconsistent 1#64) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hw_inc : CoreWitnessInv F0 F_cur (h7.set_inconsistent 1#64) vs7 :=
    { he.inv.core.witness with inconsistent_sound := fun _ => hunsat_cur }
  have hb_inc : SubstHdrBounds (h7.set_inconsistent 1#64) :=
    substHdrBounds_of_denseFrame hfr_inc { he.hb.dense with } he.hb
  have hlen_inc : ArrLensOk (h7.set_inconsistent 1#64) substClausesArrs vs7 := fun a ha => by
    rw [expectedArrLen_congr_hdr (h := h7) (h' := h7.set_inconsistent 1#64) rfl]
    exact he.len a ha
  have hinv_inc : SubstRewriteInvW F0 F_cur (h7.set_inconsistent 1#64) vs7 :=
    { core := ⟨hw_inc, he.inv.core.cur_level_zero, he.inv.core.arena_nodup,
        he.inv.core.dense_zero⟩
      lit_mark_zero := he.inv.lit_mark_zero }
  have hwat_inc : DenseWatchLargeOk ((h7.set_inconsistent 1#64).set_oom 1#64) vs7 :=
    denseWatchLargeOk_set_oom_congr he.wat_oom rfl rfl rfl rfl rfl
  have hnol_inc : RaNoLargePres h0 (h7.set_inconsistent 1#64) vs0 vs7 :=
    raNoLargePres_trans he.nol (raNoLargePres_congr_wv_ws (raNoLargePres_refl h7 vs7) rfl rfl rfl)
  exact ⟨hunsat0, DenseHdrFrame.trans he.fr hfr_inc, hb_inc, hlen_inc, hinv_inc, hwat_inc, hnol_inc⟩

private abbrev raClearTmkAst (ustk_ptr tmk_ptr un : BitVec 64)
    (k_cont : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p_18 =>
    Expr.let_ (raOp2 (.cmp .ult i64 .bool (by decide)) (.var p_18.fst) (.var un)) fun p_19 =>
    Expr.jnz (Arg.var p_19.fst) (
      Expr.let_ (raOp2 (.mul i64) (.var p_18.fst) (.imm 4)) fun p =>
      Expr.let_ (raOp2 (.add i64) (.var ustk_ptr) (.var p.fst)) fun p =>
      Expr.load i32 (Arg.var p.fst) fun ld =>
      Expr.let_ (raOp2 (.lshr i32) (.var ld) (.imm 1)) fun p =>
      Expr.let_ (raOp1 (.zext 32 64) (.var p.fst)) fun p =>
      Expr.let_ (raOp2 (.mul i64) (.var p.fst) (.imm 4)) fun p =>
      Expr.let_ (raOp2 (.add i64) (.var tmk_ptr) (.var p.fst)) fun p =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst) (
      Expr.let_ (raOp2 (.add i64) (.var p_18.fst) (.imm 1)) fun p =>
      Expr.jump Js.fst (Arg.var p.fst, ())))
    k_cont) Blocks.nil)
  (fun Js => Expr.jump Js.fst (.imm 0, ()))

private abbrev raEmitUnitsAst (hp vals_ptr ustk_ptr un : BitVec 64)
    (k_cont : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p_20 =>
    Expr.let_ (raOp2 (.cmp .ult i64 .bool (by decide)) (.var p_20.fst) (.var un)) fun p_21 =>
    Expr.jnz (Arg.var p_21.fst) (
      Expr.let_ (raOp2 (.mul i64) (.var p_20.fst) (.imm 4)) fun p_22 =>
      Expr.let_ (raOp2 (.add i64) (.var ustk_ptr) (.var p_22.fst)) fun p_23 =>
      Expr.load i32 (Arg.var p_23.fst) fun ld =>
      Expr.let_ (raOp1 (.zext 32 64) (.var ld)) fun p_24 =>
      Expr.let_ (raOp2 (.add i64) (.var vals_ptr) (.var p_24.fst)) fun p_25 =>
      Expr.load i8 (Arg.var p_25.fst) fun ld_9 =>
      Expr.let_ (raOp1 (.trunc 32 8) (.imm 0)) fun p_26 =>
      Expr.let_ (raOp1 (.sext 8 32) (.var ld_9)) fun p_27 =>
      Expr.let_ (raOp1 (.sext 8 32) (.var p_26.fst)) fun p_28 =>
      Expr.let_ (raOp2 (.cmp .slt i32 .bool (by decide)) (.var p_27.fst) (.var p_28.fst))
        fun p_29 =>
      Expr.jnz (Arg.var p_29.fst) (
        Expr.let_ (raOp2 (.add i64) (.var hp) (.imm 1024)) fun p =>
        Expr.store (t := i64) (.imm 1) (.var p.fst) (Expr.ret (.imm false, ()))) (
        Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
          Expr.let_ (raOp2 (.add i64) (.var p_20.fst) (.imm 1)) fun p =>
          Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
        (fun Js_1 =>
          Expr.let_ (raOp1 (.zext 32 64) (.var ld)) fun p_30 =>
          Expr.let_ (raOp2 (.add i64) (.var vals_ptr) (.var p_30.fst)) fun p_31 =>
          Expr.load i8 (Arg.var p_31.fst) fun ld_10 =>
          Expr.let_ (raOp1 (.trunc 32 8) (.imm 0)) fun p_32 =>
          Expr.let_ (raOp1 (.sext 8 32) (.var ld_10)) fun p_33 =>
          Expr.let_ (raOp1 (.sext 8 32) (.var p_32.fst)) fun p_34 =>
          Expr.let_ (raOp2 (.cmp .eq i32 .bool (by decide)) (.var p_33.fst) (.var p_34.fst))
            fun p_35 =>
          Expr.jnz (Arg.var p_35.fst) (
            Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
              (.var hp, .var ld, ()) fun p =>
            Expr.jnz (.var p.fst) (Expr.jump Js_1.fst ()) (Expr.ret (.imm false, ())))
          (Expr.jump Js_1.fst ()))))
    k_cont) Blocks.nil)
  (fun Js => Expr.jump Js.fst (.imm 0, ()))

private theorem ra_clear_tmk_loop {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp un : BitVec 64} {h0 h_out : FullHdr} {ext : List (BitVec 64)}
    {vs0 vs_out : ArrVals} {p : Nat} {R : Mem 64 → Prop} {ml : Mem 64}
    {k_cont : Expr Val Cont [.bool]}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p un.toNat)
    (hml : (SubstMem hp h_out substClausesArrs vs_out ⋆ F hp h_out ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) ml)
    (hCont : ∀ tmk' mk, tmk'.length = 2 * h_out.max_vars.toNat →
      (SubstMem hp h_out substClausesArrs { vs_out with tarjan_mark := tmk' } ⋆ F hp h_out ⋆
        (array64 (hp - 2304#64) ext ⋆ R)) mk →
      wp Γ Q X k_cont mk) :
    wp Γ Q X (raClearTmkAst h0.work_stk1 h0.tarjan_mark un k_cont) ml := by
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars ho.fr.cfg
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := by
    rw [← hmv_out]; exact ho.hb.dense.max_vars_lt
  unfold dimacsBound at hmx0
  have htmkl_o : vs_out.tarjan_mark.length = 2 * h_out.max_vars.toNat :=
    ho.len .tarjan_mark (by decide)
  have hws1l_o : vs_out.work_stk1.length = 2 * h_out.max_vars.toNat :=
    ho.len .work_stk1 (by decide)
  have hcv_le_o : h_out.cur_vars.toNat ≤ h_out.max_vars.toNat := ho.hb.dense.cur_vars_le
  have hun_le := ho.un_le
  unfold raClearTmkAst
  refine wp_loop_inv (ts := [i64])
    (fun (k, ()) mk => ∃ tmk',
      tmk'.length = 2 * h_out.max_vars.toNat ∧
      k.toNat ≤ un.toNat ∧
      (SubstMem hp h_out substClausesArrs { vs_out with tarjan_mark := tmk' } ⋆
        F hp h_out ⋆ (array64 (hp - 2304#64) ext ⋆ R)) mk)
    (fun (k, ()) _ => un.toNat - k.toNat) ?_ ?_
  · intro _ hJt
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨vs_out.tarjan_mark, htmkl_o, Nat.zero_le _, by cases vs_out; exact hml⟩
  rintro _ ⟨k1, ⟨⟩⟩ mk ⟨tmk', htmk'_len, hk1_le, hmk⟩ hJt
  have hmk_open := ra_open_mem0 hF ho.fr (raHdrEq_refl h_out) hmk
  rw [Blocks.get_here]; dsimp only
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hk1_lt : k1.toNat < un.toNat := by assumption
        have hk1_1 : (k1 + 1).toNat = k1.toNat + 1 :=
          bv64_add1_toNat (by rw [hmv_out] at hun_le; omega)
        have hk1_div : (k1 * 4#64).toNat / 4 = k1.toNat :=
          bv64_mul4_div4 k1 (by rw [hmv_out] at hun_le; omega)
        have hk1_ws1 : k1.toNat < vs_out.work_stk1.length := by rw [hws1l_o]; omega
        have hk1_ws1' : (k1 * 4#64).toNat / 4 < vs_out.work_stk1.length := by
          rw [hk1_div]; exact hk1_ws1
        have hu_lt := (ho.ustk_ok k1.toNat hk1_lt).1
        let u := vs_out.work_stk1[(k1 * 4#64).toNat / 4]'hk1_ws1'
        have hu_eq : u = vs_out.work_stk1[k1.toNat]?.getD 0#32 := by
          dsimp only [u]
          rw [getElem_congr_idx _ _ hk1_div, List.getElem?_eq_getElem hk1_ws1, Option.getD_some]
        have hu_shr : (BitVec.setWidth 64 (u >>> 1#32)).toNat = u.toNat / 2 := by grind
        have hu_tmk : ((BitVec.setWidth 64 (u >>> 1#32)) * 4#64).toNat / 4 < tmk'.length := by
          have : ((BitVec.setWidth 64 (u >>> 1#32)) * 4#64).toNat / 4 = u.toNat / 2 := by
            rw [bv64_mul4_div4 _ (by rw [hu_shr, hu_eq]; omega), hu_shr]
          rw [this, hu_eq, htmk'_len]; omega
        sym =>
          fsteps_nogrp
          · ftactic => rw [hk1_1]; omega
          · ftactic =>
              rename_i mk' tmk'' htmk''_h _ hm_next
              have hm_sr :
                  (Eq (h_out.At hp) ⋆ array (t := i32) h0.arena vs_out.arena ⋆
                    array (t := i32) h0.repr vs_out.repr ⋆
                    array (t := i8) h0.lit_mark vs_out.lit_mark ⋆
                    array (t := i8) h0.values vs_out.values ⋆
                    array (t := i32) h0.work_stk1 vs_out.work_stk1 ⋆
                    array (t := i32) h0.tarjan_mark tmk'' ⋆
                    array (t := i32) h0.flags vs_out.flags ⋆
                    array (t := i32) h0.scratch_buf vs_out.scratch_buf ⋆
                    ArrSet h_out raScanRest { vs_out with tarjan_mark := tmk' } ⋆
                    F hp h_out ⋆ (array64 (hp - 2304#64) ext ⋆ R)) mk' := by
                simpa only [sep_assoc] using hm_next
              rw [ra_scanRest_eq] at hm_sr
              refine ⟨tmk'', by rw [htmk''_h, List.length_set, htmk'_len],
                by rw [hk1_1]; omega, ?_⟩
              refine ra_close_mem0 hF ho.fr (raHdrEq_refl h_out) ?_
              unfold RaScanMem0; rw [ra_scanRest_eq]; framecalc using hm_sr
    · ftactic => exact hCont tmk' mk htmk'_len hmk

private theorem ra_emit_units_loop {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost}
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substClausesArrs F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp un : BitVec 64}
    {h0 h_out : FullHdr} {ext : List (BitVec 64)} {vs0 vs_out : ArrVals}
    {p : Nat} {tmk' : List (BitVec 32)} {R : Mem 64 → Prop} {mk : Mem 64}
    {k_cont : Expr Val Cont [.bool]}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p un.toNat)
    (hrepr0 : ReprEquiv F_cur h0.cur_vars.toNat vs0.repr)
    (htmk'_len : tmk'.length = 2 * h_out.max_vars.toNat)
    (hm_ext : M6Geom hp ext)
    (hmk : (SubstMem hp h_out substClausesArrs { vs_out with tarjan_mark := tmk' } ⋆ F hp h_out ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) mk)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      M6Geom hp ext' → M6ExtW2aRel ext ext' → DenseHdrFrame h0 h' → SubstHdrBounds h' →
      ArrLensOk h' substClausesArrs vs' →
      SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
      h'.fuel.toNat ≤ h0.fuel.toNat → h'.arena_len = h0.arena_len →
      h'.first_reducible = h0.first_reducible →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      ReprEquiv F_cur h'.cur_vars.toNat vs'.repr →
      (ok = false → F0.Unsat) →
      ((∀ l < 2 * h0.cur_vars.toNat,
        arenaWatchLargePairs vs0.watch_stk
          (watchOff vs0.watch_vec l) (watchSize vs0.watch_vec l) = []) →
        ∀ l < 2 * h'.cur_vars.toNat,
          arenaWatchLargePairs vs'.watch_stk
            (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) = []) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstM6Mem hp h' ext' substClausesArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m')
    (hCont : ∀ h7 vs7 me,
      RaEmitPure F0 F_cur h0 h7 vs0 { vs_out with tarjan_mark := tmk' } vs7
        un.toNat un.toNat →
      (SubstMem hp h7 substClausesArrs vs7 ⋆ F hp h7 ⋆ (array64 (hp - 2304#64) ext ⋆ R)) me →
      wp Γ Q X k_cont me) :
    wp Γ Q X (raEmitUnitsAst hp h0.values h0.work_stk1 un k_cont) mk := by
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars ho.fr.cfg
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := by
    rw [← hmv_out]; exact ho.hb.dense.max_vars_lt
  unfold dimacsBound at hmx0
  let vs_t : ArrVals := { vs_out with tarjan_mark := tmk' }
  have hlen_t : ArrLensOk h_out substClausesArrs vs_t := fun a ha => by
    cases a with
    | tarjan_mark => exact htmk'_len
    | _ => exact ho.len _ ha
  have hinv_t : SubstRewriteInvW F0 F_cur h_out vs_t :=
    ⟨⟨{ ho.inv.core.witness with }, ho.inv.core.cur_level_zero, ho.inv.core.arena_nodup,
      ho.inv.core.dense_zero⟩, ho.inv.lit_mark_zero⟩
  have hwat_t : DenseWatchLargeOk (h_out.set_oom 1#64) vs_t :=
    denseWatchLargeOk_set_oom_congr ho.wat rfl rfl rfl rfl rfl
  have hnol_t : RaNoLargePres h0 h_out vs0 vs_t :=
    raNoLargePres_trans ho.nol (raNoLargePres_congr_wv_ws
      (raNoLargePres_refl h_out vs_out) rfl rfl rfl)
  have he0 : RaEmitPure F0 F_cur h0 h_out vs0 vs_t vs_t un.toNat 0 :=
    ⟨ho.fr, ho.hb, hlen_t, hinv_t, hwat_t, hnol_t, ho.fuel_eq, ho.alen_eq, ho.fred_eq, rfl,
     ho.repr_eq, rfl, rfl, ho.un_le, ho.ustk_ok, Nat.zero_le _, ho.gu_eq⟩
  unfold raEmitUnitsAst
  refine wp_loop_inv (ts := [i64])
    (fun (k2, ()) me => ∃ h7 vs7,
      RaEmitPure F0 F_cur h0 h7 vs0 vs_t vs7 un.toNat k2.toNat ∧
      (SubstMem hp h7 substClausesArrs vs7 ⋆ F hp h7 ⋆ (array64 (hp - 2304#64) ext ⋆ R)) me)
    (fun (k2, ()) _ => un.toNat - k2.toNat) ?_ ?_
  · intro _ hJe
    sym => fsteps_nogrp; ftactic => exact ⟨h_out, vs_t, he0, hmk⟩
  rintro _ ⟨k2, ⟨⟩⟩ me ⟨h7, vs7, he7, hme⟩ hJe
  have hcv7 : h7.cur_vars = h0.cur_vars := he7.fr.cur_vars
  have hmv7 : h7.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars he7.fr.cfg
  have hws1_7 : h7.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 he7.fr.cfg
  have hva7 : h7.values = h0.values := congrArg FullHdrCfg.values he7.fr.cfg
  have hws1l7 : vs7.work_stk1.length = 2 * h0.max_vars.toNat := by
    rw [← hmv7]; exact he7.len .work_stk1 (by decide)
  have hval7 : vs7.values.length = 2 * h0.max_vars.toNat := by
    rw [← hmv7]; exact he7.len .values (by decide)
  have hcv_le7 := he7.hb.dense.cur_vars_le
  have hun_le7 : un.toNat ≤ 2 * h0.max_vars.toNat := by rw [← hmv7]; exact he7.un_le
  rw [Blocks.get_here]; dsimp only
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hk2_lt : k2.toNat < un.toNat := by assumption
        have hk2_1 : (k2 + 1).toNat = k2.toNat + 1 := bv64_add1_toNat (by omega)
        have hk2_div : (k2 * 4#64).toNat / 4 = k2.toNat := bv64_mul4_div4 k2 (by omega)
        have hk2_ws1 : k2.toNat < vs7.work_stk1.length := by rw [hws1l7]; omega
        obtain ⟨hu_lt, hu_ent⟩ := he7.ustk_ok k2.toNat hk2_lt
        let u := vs7.work_stk1[(k2 * 4#64).toNat / 4]'(by rw [hk2_div]; exact hk2_ws1)
        have hu_eq : u = vs_t.work_stk1[k2.toNat]?.getD 0#32 := by
          dsimp only [u]
          rw [getElem_congr_idx _ _ hk2_div, ← he7.ws1_eq,
            List.getElem?_eq_getElem hk2_ws1, Option.getD_some]
        have hu_lt7 : u.toNat < 2 * h7.cur_vars.toNat := by rw [hu_eq]; exact hu_lt
        have hu_va : u.toNat < vs7.values.length := by rw [hval7, ← hmv7]; omega
        have hu_zext : (BitVec.setWidth 64 u).toNat = u.toNat := FC.bv32_setWidth64_toNat u
        have hme_s : (Eq (h7.At hp) ⋆ array (t := i32) h0.work_stk1 vs7.work_stk1 ⋆
            array (t := i8) h0.values vs7.values ⋆
            ArrSet h7 (substClausesArrs.filter (· ∉ [.work_stk1, .values])) vs7 ⋆
            F hp h7 ⋆ (array64 (hp - 2304#64) ext ⋆ R)) me := by
          have h1 := substMem_carve_sub substClausesArrs_nodup (sub := [.work_stk1, .values])
            (by decide) (by decide) hp h7 vs7 (F hp h7 ⋆ (array64 (hp - 2304#64) ext ⋆ R))
            (by simpa only [sep_assoc] using hme)
          unfold SubstMem at h1
          simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc, hws1_7, hva7] at h1
          framecalc using h1
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i m_ret hm_s
              have hneg_bv :
                  BitVec.slt (BitVec.signExtend 32 (vs7.values[u.toNat]'hu_va)) 0#32 := by
                have hraw : BitVec.slt (BitVec.signExtend 32
                    (vs7.values[(BitVec.setWidth 64 u).toNat]'(by rw [hu_zext]; exact hu_va)))
                    0#32 := by assumption
                simpa only [hu_zext] using hraw
              obtain ⟨hunsat0, hfr0_inc, hb_inc, hlen_inc, hinv_inc, hwat_inc, hnol_inc⟩ :=
                ra_emit_neg_unsat he7 hu_lt7 hu_va (by rw [hu_eq]; exact hu_ent) hneg_bv
              refine hQ false (h7.set_inconsistent 1#64) ext vs7 m_ret hm_ext
                (m6ExtW2aRel_refl ext) hfr0_inc hb_inc hlen_inc hinv_inc hwat_inc
                (by change h7.fuel.toNat ≤ _; rw [he7.fl_eq]; exact Nat.le_refl _)
                he7.al_eq he7.fred_eq
                (by change arenaClauseRefs vs7.arena h7.arena_len.toNat = _
                    have href := ho.refs_eq; rw [ho.alen_eq] at href
                    rw [he7.al_eq, he7.ar_eq]; exact href)
                (by rw [hfr0_inc.cur_vars, he7.rp_eq]; exact hrepr0)
                (fun _ => hunsat0) (fun h => hnol_inc h) he7.gu_eq ?_
              have hfr_i : DenseHdrFrame h7 (h7.set_inconsistent 1#64) :=
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              rw [← hF hp h7 (h7.set_inconsistent 1#64) hfr_i]
              have hm_id : mergeArrVals [.work_stk1, .values] vs7 vs7 = vs7 := by cases vs7; rfl
              have h2 : (SubstMem hp (h7.set_inconsistent 1#64) [.work_stk1, .values] vs7 ⋆
                  ArrSet h7 (substClausesArrs.filter (· ∉ [.work_stk1, .values])) vs7 ⋆
                  (F hp h7 ⋆ (array64 (hp - 2304#64) ext ⋆ R))) m_ret := by
                unfold SubstMem; simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
                  sep_assoc]
                rw [show (h7.set_inconsistent 1#64).work_stk1 = h0.work_stk1 from hws1_7,
                  show (h7.set_inconsistent 1#64).values = h0.values from hva7]
                framecalc using hm_s
              have hsub := substMem_merge_sub substClausesArrs_nodup (sub := [.work_stk1, .values])
                (by decide) (by decide) hp (h := h7) (h' := h7.set_inconsistent 1#64) rfl h2
              rw [hm_id] at hsub
              unfold SubstM6Mem; unfold SubstMem at hsub; framecalc using hsub
          · ftactic =>
              refine wp_join_group (ts := [])
                (fun _ me2 => ∃ h8 vs8,
                  RaEmitPure F0 F_cur h0 h8 vs0 vs_t vs8 un.toNat (k2 + 1).toNat ∧
                  (SubstMem hp h8 substClausesArrs vs8 ⋆ F hp h8 ⋆
                    (array64 (hp - 2304#64) ext ⋆ R)) me2)
                (fun _ _ me2 ⟨h8, vs8, he8, hme2⟩ => by
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [hk2_1]; omega
                    · ftactic => exact ⟨h8, vs8, he8, hme2⟩)
                (fun _ hJn => by
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine ra_wp_call hAddUnit ?_
                        dsimp only [vals, Arg.val]
                        refine ⟨F0, F_cur, h7, vs7, array64 (hp - 2304#64) ext ⋆ R,
                          he7.hb, he7.len, he7.inv.core.witness, he7.wat_oom,
                          he7.inv.core.cur_level_zero, he7.inv.core.dense_zero,
                          fun _ => (by
                            change (cnfOfClauses F_cur).EntailsClause (cnfClause [u.toNat])
                            rw [hu_eq]; exact hu_ent),
                          hme, ?_⟩
                        intro ok1 h8 vs8 m8 hfr8 hb8 hlen8 hw8 _ hwat_o8 hl08 hdm8 hfl8 hal8
                          hfrd8 har8 hpres8 hfail8 hm8
                        have he8 := ra_emit_after_unit he7 hk2_lt hfr8 hb8 hlen8 hw8
                          (hwat_o8 he7.wat_oom) hl08 hdm8 hfl8 hal8 hfrd8 har8 hpres8
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact ⟨h8, vs8, by rw [hk2_1]; exact he8, hm8⟩
                          · ftactic =>
                              exact hQ false h8 ext vs8 m8 hm_ext (m6ExtW2aRel_refl ext) he8.fr
                                he8.hb he8.len he8.inv he8.wat_oom
                                (by rw [he8.fl_eq]; exact Nat.le_refl _) he8.al_eq he8.fred_eq
                                (by have href := ho.refs_eq; rw [ho.alen_eq] at href
                                    rw [he8.al_eq, he8.ar_eq]; exact href)
                                (by rw [he8.fr.cur_vars, he8.rp_eq]; exact hrepr0)
                                (fun _ => (hfail8 hu_lt7 (by assumption)).1)
                                (fun h => he8.nol h) he8.gu_eq
                                (ra_m6_unfocus hm8)
                    · ftactic =>
                        exact ⟨h7, vs7, { he7 with k_le := by rw [hk2_1]; omega }, hme⟩)
    · ftactic =>
        have hk2_ge : ¬ k2.toNat < un.toNat := by assumption
        exact hCont h7 vs7 me { he7 with k_le := by omega } hme

/-- Framed `substClausesArrs` + `M6HdrExt` WP proof for `kissat_substitute_clauses`. -/
public theorem kissat_substitute_clauses_wp_framed (F : SubstExtraFrame)
    (hF : SubstExtraFrameOk F) (Γ : Env)
    (hArenaNext : Γ.Has "kissat_arena_next" (arenaNextSpecWith substClausesArrs F))
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substClausesArrs F))
    (hAddBin : Γ.Has "kissat_new_binary_clause_raw" (addBinRawSpecWith substClausesArrs F))
    (hProp : Γ.Has "kissat_search_propagate" (propSearchSpecWith substClausesArrs F)) :
    ∀ args m Q X, (substClausesSpecWith F) args m Q X →
      Func.wp Γ kissat_substitute_clauses_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, ext, vs0, R, hm_ext, hb0, hlen0, hinv0, hwat0, hnol0, hrepr0, hm0, hQ⟩
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := hb0.dense.max_vars_lt
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hb0.dense.cur_vars_le
  have hac0 : h0.arena_cap.toNat < 2 * dimacsBound := hb0.dense.arena_cap_lt
  have hale0 : h0.arena_len.toNat ≤ h0.arena_cap.toNat := hb0.dense.arena_len_le
  unfold dimacsBound at hmx0 hac0
  unfold Func.wp kissat_substitute_clauses_body
  have hm0_u : (Eq (h0.At hp) ⋆ ArrSet h0 substClausesArrs vs0 ⋆ array64 (hp - 2304#64) ext ⋆
      F hp h0 ⋆ R) m := by
    unfold SubstM6Mem at hm0; framecalc using hm0
  dsimp only [FullHdr.At] at hm0_u
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ true h0 ext vs0 m hm_ext (m6ExtW2aRel_refl ext) (DenseHdrFrame.refl h0) hb0
          hlen0 hinv0 hwat0 (Nat.le_refl _) rfl rfl rfl hrepr0 (fun h => by cases h)
          (fun h l hl => h l hl) rfl hm0
    · ftactic =>
        have hoom0 : h0.oom = 0#64 := by assumption
        have hnol0_act : ∀ l < 2 * h0.cur_vars.toNat,
            arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec l)
              (watchSize vs0.watch_vec l) = [] := hnol0 hoom0
        clear hm0_u
        have hm0_sub := ra_m6_focus hm0
        have hnlits : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat :=
          ra_u64_shl1_toNat h0.cur_vars (by omega)
        have hucap : (h0.max_vars <<< (1 : Nat)).toNat = 2 * h0.max_vars.toNat :=
          ra_u64_shl1_toNat h0.max_vars (by omega)
        have hp0_pos : 0 = h0.arena_len.toNat ∨
            0 ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat := by
          by_cases h0z : h0.arena_len.toNat = 0
          · exact Or.inl h0z.symm
          · exact Or.inr (arenaClauseRefs_zero_mem hinv0.core.witness.arena (by omega))
        refine wp_loop_inv (ts := [i64, i64])
          (fun (un, p, ()) ml => ∃ h_out vs_out,
            RaOuterPure F0 F_cur h0 h_out vs0 vs_out p.toNat un.toNat ∧
            (SubstMem hp h_out substClausesArrs vs_out ⋆ F hp h_out ⋆
              (array64 (hp - 2304#64) ext ⋆ R)) ml)
          (fun (_, p, ()) _ => h0.arena_len.toNat - p.toNat) ?_ ?_
        · intro _ hJ
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ⟨h0, vs0, ⟨DenseHdrFrame.refl h0, hb0, hlen0, hinv0, hwat0,
                raNoLargePres_refl h0 vs0, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _,
                fun _ hk => by simp at hk, hp0_pos, rfl⟩, hm0_sub⟩
        rintro _ ⟨un, p, ⟨⟩⟩ ml ⟨h_out, vs_out, ho, hml⟩ hJ
        have hcv_out : h_out.cur_vars = h0.cur_vars := ho.fr.cur_vars
        have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars ho.fr.cfg
        have hac_out : h_out.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap ho.fr.cfg
        have halen_out : h_out.arena_len = h0.arena_len := ho.alen_eq
        have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
        have hrpl_o : vs_out.repr.length = 2 * h_out.max_vars.toNat := ho.len .repr (by decide)
        have hvall_o : vs_out.values.length = 2 * h_out.max_vars.toNat := ho.len .values (by decide)
        have hml_open := ra_open_mem0 hF ho.fr (raHdrEq_refl h_out) hml
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hc_lt : p.toNat < h_out.arena_len.toNat := by assumption
              have hp_ref : p.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat := by
                rcases ho.p_pos with heq | href
                · omega
                · exact href
              have hwf := ho.inv.core.witness.arena.refs_wf p.toNat hp_ref
              have hale_o := ho.hb.dense.arena_len_le
              have hp_lt_ar : p.toNat < vs_out.arena.length := by rw [harl_o]; omega
              have hp2_lt_ar : p.toNat + 2 < vs_out.arena.length := by rw [harl_o]; omega
              have hp_div : (p * 4#64).toNat / 4 = p.toNat :=
                bv64_mul4_div4 p (by rw [hac_out] at hale_o; omega)
              have hp2_div : ((p + 2#64) * 4#64).toNat / 4 = p.toNat + 2 := by grind
              have hp_ar' : (p * 4#64).toNat / 4 < vs_out.arena.length := by
                rw [hp_div]; exact hp_lt_ar
              have hp2_ar' : ((p + 2#64) * 4#64).toNat / 4 < vs_out.arena.length := by
                rw [hp2_div]; exact hp2_lt_ar
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine ra_wp_call hArenaNext ?_
                  dsimp only [vals, Arg.val]
                  refine ⟨h_out, vs_out, array64 (hp - 2304#64) ext ⋆ R, ho.hb.dense, ho.len, hml,
                    ?_⟩
                  let hdr := vs_out.arena[(p * 4#64).toNat / 4]'hp_ar'
                  let sz := vs_out.arena[((p + 2#64) * 4#64).toNat / 4]'hp2_ar'
                  have hhdr_eq : hdr = arenaHdr vs_out.arena p.toNat := by
                    dsimp only [hdr, arenaHdr]
                    rw [getElem_congr_idx _ _ hp_div, List.getElem?_eq_getElem hp_lt_ar,
                      Option.getD_some]
                  have hsz_eq : sz.toNat = arenaClauseSize vs_out.arena p.toNat := by
                    dsimp only [sz, arenaClauseSize]
                    rw [getElem_congr_idx _ _ hp2_div, List.getElem?_eq_getElem hp2_lt_ar,
                      Option.getD_some]
                  let np_nat := arenaNextOff vs_out.arena h_out.arena_len.toNat p.toNat
                  have hnp_lt32 : np_nat < 2 ^ 32 := by
                    have := hwf.2.2.2.1; rw [hac_out] at hale_o; omega
                  have hnp_bv : (BitVec.setWidth 64
                      (BitVec.ofNat 32 (arenaNextOff vs_out.arena h_out.arena_len.toNat
                        (BitVec.setWidth 32 p).toNat))).toNat = np_nat := by grind
                  have hnp_pos : np_nat = h_out.arena_len.toNat ∨
                      np_nat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat :=
                    arenaClauseRefs_next_or_end ho.inv.core.witness.arena hp_ref
                  have hp_lt_np : p.toNat < np_nat := by omega
                  have hsz3 : 3 ≤ sz.toNat := by rw [hsz_eq]; exact hwf.2.1
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [hnp_bv, ← halen_out]; omega
                    · ftactic =>
                        exact ⟨h_out, vs_out, ⟨ho.fr, ho.hb, ho.len, ho.inv, ho.wat, ho.nol,
                          ho.fuel_eq, ho.alen_eq, ho.fred_eq, ho.repr_eq, ho.refs_eq, ho.un_le,
                          ho.ustk_ok, by rw [hnp_bv]; exact hnp_pos, ho.gu_eq⟩, hml⟩
                    · ftactic =>
                        -- Not garb and sz >= 3: Loop 1 (check if any literal changes)
                        have hng_bv : (hdr &&& 0x00080000#32) = 0#32 := by assumption
                        have hng : arenaClauseGarb vs_out.arena p.toNat = false := by
                          unfold arenaClauseGarb; rw [← hhdr_eq, bne_eq_false_iff_eq]; exact hng_bv
                        refine wp_join_group (ts := [.bool, i32])
                          (fun (_, _, ()) m1 => m1 = ml)
                          (fun _ ⟨chg, _k1, ⟨⟩⟩ m1 hm1_eq => by
                            subst hm1_eq; rw [Blocks.get_here]; dsimp only
                            cases chg
                            · -- chg = false: skip clause
                              sym =>
                                fsteps_nogrp
                                · ftactic => rw [hnp_bv, ← halen_out]; omega
                                · ftactic =>
                                    exact ⟨h_out, vs_out, ⟨ho.fr, ho.hb, ho.len, ho.inv, ho.wat,
                                      ho.nol, ho.fuel_eq, ho.alen_eq, ho.fred_eq, ho.repr_eq,
                                      ho.refs_eq, ho.un_le, ho.ustk_ok,
                                      by rw [hnp_bv]; exact hnp_pos,
                                      ho.gu_eq⟩, hml⟩
                            · -- chg = true: save orig if irredundant & fits, then rewrite clause
                              have hp2_get : vs_out.arena[p.toNat + 2]? = some sz := by
                                dsimp only [sz]
                                rw [getElem_congr_idx _ _ hp2_div,
                                  List.getElem?_eq_getElem hp2_lt_ar]
                              have hsc_out : h_out.scratch_cap = h0.scratch_cap :=
                                congrArg FullHdrCfg.scratch_cap ho.fr.cfg
                              have hsbl_o : vs_out.scratch_buf.length = h_out.scratch_cap.toNat :=
                                ho.len .scratch_buf (by decide)
                              have hp_blk : p.toNat + 3 + sz.toNat ≤ vs_out.arena.length := by
                                rw [harl_o, hsz_eq]; omega
                              refine wp_jnz_true rfl ?_
                              refine wp_join_group (ts := [.bool])
                                (fun (saved, ()) ms => ms = m1 ∧
                                  (saved = true → sz.toNat ≤ h_out.scratch_cap.toNat)) ?_ ?_
                              · rintro _ ⟨saved, ⟨⟩⟩ ms ⟨rfl, hsaved⟩
                                rw [Blocks.get_here]; dsimp only
                                refine wp_join_group (ts := [i32])
                                  (fun _ m_s => ∃ sb', sb'.length = vs_out.scratch_buf.length ∧
                                    RaScanMem0 F hp h0 h_out h_out
                                      { vs_out with scratch_buf := sb' }
                                      (array64 (hp - 2304#64) ext ⋆ R) m_s) ?_ ?_
                                · rintro _ ⟨_, ⟨⟩⟩ m_s ⟨sb', hsb'_len, hm_s⟩
                                  rw [Blocks.get_here]
                                  let vs_s : ArrVals := { vs_out with scratch_buf := sb' }
                                  have ho_s := ra_outer_set_scratch ho hsb'_len
                                  exact ra_rewrite_clause hF hAddBin ho_s
                                    (by rw [hmv_out]; exact hucap) hrepr0
                                    hp_ref hng hhdr_eq.symm hsz_eq hp2_get hsaved hm_s
                                    (fun ok h' vs' m' hfr' hb' hlen' hinv' hwat' hnol' hfl' hal'
                                        hfrd' hrefs' hrp' hfail hgu' hm' =>
                                      hQ ok h' ext vs' m' hm_ext (m6ExtW2aRel_refl ext) hfr' hb'
                                        hlen' hinv' hwat' (by rw [hfl']; exact Nat.le_refl _) hal'
                                        hfrd' hrefs' (by rw [hfr'.cur_vars, hrp']; exact hrepr0)
                                        hfail (fun h => hnol' h) hgu'
                                        (ra_m6_unfocus hm'))
                                    (fun un' h5 vs5 m5 hd5 hm5 =>
                                      hJ (un', BitVec.setWidth 64 (BitVec.ofNat 32 (arenaNextOff
                                          vs_out.arena h_out.arena_len.toNat
                                          (BitVec.setWidth 32 p).toNat)), ()) m5
                                        (by dsimp only; rw [hnp_bv, ← halen_out]; omega)
                                        ⟨h5, vs5, ⟨hd5.fr, hd5.hb, hd5.len, hd5.inv, hd5.wat,
                                          hd5.nol, hd5.fuel_eq, hd5.alen_eq, hd5.fred_eq,
                                          hd5.repr_eq, hd5.refs_eq.trans ho_s.refs_eq, hd5.un_le,
                                          hd5.ustk_ok,
                                          by rw [hnp_bv, hd5.refs_eq, hd5.alen_eq, ← halen_out]
                                             exact hnp_pos,
                                          hd5.gu_eq.trans ho_s.gu_eq⟩, hm5⟩)
                                · intro _ _
                                  cases hs : saved
                                  · sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact ⟨vs_out.scratch_buf, rfl, by
                                          cases vs_out; exact hml_open⟩
                                  · have hsz_sc : sz.toNat ≤ vs_out.scratch_buf.length := by
                                      rw [hsbl_o]; exact hsaved hs
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        let CInv : BitVec 32 × List (BitVec 32) → Mem 64 → Prop :=
                                          fun st mC =>
                                          st.1.toNat ≤ sz.toNat ∧
                                          st.2.length = vs_out.scratch_buf.length ∧
                                          RaScanMem0 F hp h0 h_out h_out
                                            { vs_out with scratch_buf := st.2 }
                                            (array64 (hp - 2304#64) ext ⋆ R) mC
                                        refine wp_while_state1 (t := i32)
                                          (α := BitVec 32 × List (BitVec 32))
                                          (fun st => st.1) (fun st => sz.toNat - st.1.toNat)
                                          CInv ?_ ?_
                                        · intro _ hCLoop
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              exact hCLoop (0#32, vs_out.scratch_buf) ms
                                                ⟨Nat.zero_le _, rfl,
                                                  by cases vs_out; exact hml_open⟩
                                        · rintro _ ⟨kc, sbC⟩ mC ⟨hkc_le, hsbC_len, hmC⟩ hCLoop
                                          rw [Blocks.get_here]; dsimp only
                                          unfold RaScanMem0 at hmC
                                          rw [ra_scanRest_eq] at hmC
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hkc_lt : kc.toNat < sz.toNat := by assumption
                                                have hkc1 : (kc + 1#32).toNat = kc.toNat + 1 :=
                                                  ra_bv32_add1_toNat (by have := sz.isLt; omega)
                                                refine hCLoop (kc + 1#32, _) _
                                                  (by change sz.toNat - (kc + 1#32).toNat <
                                                        sz.toNat - kc.toNat
                                                      rw [hkc1]; omega)
                                                  ⟨by rw [hkc1]; omega,
                                                    Eq.trans (by assumption) hsbC_len, ?_⟩
                                                dsimp only
                                                rw [ra_scanRest_eq]
                                                framecalc
                                            · ftactic =>
                                                refine ⟨sbC, hsbC_len, ?_⟩
                                                rw [ra_scanRest_eq]; exact hmC
                              · intro _ _
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      refine ⟨rfl, fun _ => ?_⟩
                                      have hle : sz.toNat % 2 ^ 64 ≤ h0.scratch_cap.toNat := by
                                        dsimp only [sz]; assumption
                                      rw [Nat.mod_eq_of_lt (by have := sz.isLt; omega), ← hsc_out]
                                        at hle
                                      exact hle
                                  · ftactic => exact ⟨rfl, fun h => by cases h⟩
                                  · ftactic => exact ⟨rfl, fun h => by cases h⟩)
                          (fun _ hB1 => ?_)
                        refine wp_loop_inv (ts := [i32])
                          (fun (k, ()) m1 => m1 = ml ∧ k.toNat ≤ sz.toNat)
                          (fun (k, ()) _ => sz.toNat - k.toNat) ?_ ?_
                        · intro _ hL1
                          sym =>
                            fsteps_nogrp
                            ftactic => exact ⟨rfl, Nat.zero_le _⟩
                        rintro _ ⟨k1, ⟨⟩⟩ m1 ⟨rfl, hk1_le⟩ hL1
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hk1_lt : k1.toNat < sz.toNat := by assumption
                              have hp_blk : p.toNat + 3 + sz.toNat ≤ h_out.arena_cap.toNat := by
                                rw [hsz_eq]; omega
                              have hk1_1 : (k1 + 1).toNat = k1.toNat + 1 :=
                                ra_bv32_add1_toNat (by
                                  have := sz.isLt; rw [hac_out] at hp_blk; omega)
                              have hoff3_lt : p.toNat + 3 + k1.toNat < vs_out.arena.length := by
                                rw [harl_o]; omega
                              have hoff3_div :
                                  ((p + 3#64 + BitVec.setWidth 64 k1) * 4#64).toNat / 4 =
                                  p.toNat + 3 + k1.toNat := by grind
                              have hoff3_ar' :
                                  ((p + 3#64 + BitVec.setWidth 64 k1) * 4#64).toNat / 4 <
                                  vs_out.arena.length := by
                                rw [hoff3_div]; exact hoff3_lt
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_join0 (fun m2 => m2 = m1)
                                    (fun _ m2 hm2 => by
                                      subst hm2; rw [Blocks.get_here]
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => rw [hk1_1]; omega
                                        · ftactic => exact ⟨rfl, by rw [hk1_1]; omega⟩)
                                    (fun _ hCont => ?_)
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => rfl
                                    · ftactic => rfl
                                    · ftactic => rfl
                                    · ftactic => rfl
                          · ftactic => rfl
          · ftactic =>
              -- Outer loop exit (`p >= arena_len`): clear `tmk`, emit units, propagate
              refine ra_clear_tmk_loop hF ho hml fun tmk' mk htmk'_len hmk => ?_
              refine ra_emit_units_loop hF hAddUnit ho hrepr0 htmk'_len hm_ext hmk hQ
                fun h7 vs7 me he7 hme => ?_
              have he_nol : ∀ l < 2 * h7.cur_vars.toNat,
                  arenaWatchLargePairs vs7.watch_stk (watchOff vs7.watch_vec l)
                    (watchSize vs7.watch_vec l) = [] := he7.nol hnol0_act
              have hme_m6 := ra_m6_unfocus hme
              refine wp_join0
                (fun mf => ∃ h8 ext8 vs8,
                  M6Geom hp ext8 ∧ M6ExtW2aRel ext ext8 ∧ DenseHdrFrame h0 h8 ∧
                  SubstHdrBounds h8 ∧ ArrLensOk h8 substClausesArrs vs8 ∧
                  SubstRewriteInvW F0 F_cur h8 vs8 ∧
                  DenseWatchLargeOk (h8.set_oom 1#64) vs8 ∧
                  h8.fuel.toNat ≤ h0.fuel.toNat ∧ h8.arena_len = h0.arena_len ∧
                  h8.first_reducible = h0.first_reducible ∧
                  arenaClauseRefs vs8.arena h8.arena_len.toNat =
                    arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
                  vs8.repr = vs0.repr ∧
                  (∀ l < 2 * h8.cur_vars.toNat,
                    arenaWatchLargePairs vs8.watch_stk (watchOff vs8.watch_vec l)
                      (watchSize vs8.watch_vec l) = []) ∧
                  vs8.glue_used[23]? = vs0.glue_used[23]? ∧
                  (SubstM6Mem hp h8 ext8 substClausesArrs vs8 ⋆ F hp h8 ⋆ R) mf)
                (fun _ mf ⟨h8, ext8, vs8, hm8_g, hm8_r, hfr8, hb8, hlen8, hinv8, hwat8,
                    hfl8, hal8, hfrd8, hrefs8, hrp8, hnol8, hgu8, hm8⟩ => by
                  rw [Blocks.get_here]
                  have hm8_u : (Eq (h8.At hp) ⋆ array64 (hp - 2304#64) ext8 ⋆
                      ArrSet h8 substClausesArrs vs8 ⋆ F hp h8 ⋆ R) mf := by
                    unfold SubstM6Mem at hm8; framecalc using hm8
                  dsimp only [FullHdr.At] at hm8_u
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine hQ _ h8 ext8 vs8 mf hm8_g hm8_r hfr8 hb8 hlen8 hinv8
                        hwat8 hfl8 hal8 hfrd8 hrefs8
                        (by rw [hfr8.cur_vars, hrp8]; exact hrepr0) (fun hret => ?_)
                        (fun _ => hnol8) hgu8 hm8
                      have hinc_nz : h8.inconsistent ≠ 0#64 := by
                        intro hz; simp [hz] at hret
                      exact hinv8.core.witness.ext_sound.2
                        (hinv8.core.witness.inconsistent_sound hinc_nz))
                (fun _ hPr => by
                  have hme_u : (Eq (h7.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
                      ArrSet h7 substClausesArrs vs7 ⋆ F hp h7 ⋆ R) me := by
                    unfold SubstM6Mem at hme_m6; framecalc using hme_m6
                  dsimp only [FullHdr.At] at hme_u
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine ra_wp_call hProp ?_
                        dsimp only [vals, Arg.val]
                        refine ⟨F0, F_cur, h7, ext, vs7, R, hm_ext, he7.hb, he7.len,
                          he7.inv.core.witness,
                          Proofs.Dense.denseWatchLargeOk_of_no_large (fun _ => he_nol),
                          he7.inv.core.arena_nodup, he7.inv.core.cur_level_zero,
                          he7.inv.core.dense_zero, hme_m6, ?_⟩
                        intro r h8 ext8 vs8 m8 hm8_g hm8_r hfr8 hb8 hlen8 hw8 hwat8
                          hl08 hdm8 hal8 hfrd8 hperm8 hrp8 hlm8 _ hgu8 hfl8 _ hr1 hnol8 hm8
                        have hmv7' : h8.max_vars = h7.max_vars :=
                          congrArg FullHdrCfg.max_vars hfr8.cfg
                        have hinv8 : SubstRewriteInvW F0 F_cur h8 vs8 :=
                          ⟨⟨hw8, hl08, by
                              rw [hal8]
                              exact arenaPermEq_pres_nodup hperm8 he7.inv.core.arena_nodup,
                            hdm8⟩,
                           fun x hx => by
                             rw [hlm8 (by decide)]
                             exact he7.inv.lit_mark_zero x (by rw [← hmv7']; exact hx)⟩
                        have hwat_oom8 := denseWatchLargeOk_set_oom hwat8
                        have hal8' : h8.arena_len = h0.arena_len := hal8.trans he7.al_eq
                        have hfrd8' : h8.first_reducible = h0.first_reducible :=
                          hfrd8.trans he7.fred_eq
                        have hrefs8' : arenaClauseRefs vs8.arena h8.arena_len.toNat =
                            arenaClauseRefs vs0.arena h0.arena_len.toNat := by
                          have href := ho.refs_eq; rw [ho.alen_eq] at href
                          rw [hal8, hperm8.1, he7.al_eq, he7.ar_eq]; exact href
                        have hrp8' : vs8.repr = vs0.repr :=
                          (hrp8 (by decide)).trans he7.rp_eq
                        have hfl8' : h8.fuel.toNat ≤ h0.fuel.toNat := by
                          rw [← he7.fl_eq]; exact hfl8
                        have hnol8' := hnol8 he_nol
                        have hgu8' : vs8.glue_used[23]? = vs0.glue_used[23]? :=
                          (hgu8 (by decide)).trans he7.gu_eq
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hfr08 := DenseHdrFrame.trans he7.fr hfr8
                              exact hQ false h8 ext8 vs8 m8 hm8_g hm8_r hfr08 hb8 hlen8 hinv8
                                hwat_oom8 hfl8' hal8' hfrd8' hrefs8'
                                (by rw [hfr08.cur_vars, hrp8']; exact hrepr0)
                                (fun _ => hr1 (by assumption)) (fun _ => hnol8') hgu8' hm8
                          · ftactic =>
                              exact ⟨h8, ext8, vs8, hm8_g, hm8_r,
                                DenseHdrFrame.trans he7.fr hfr8, hb8, hlen8, hinv8,
                                hwat_oom8, hfl8', hal8', hfrd8', hrefs8', hrp8', hnol8', hgu8',
                                hm8⟩
                    · ftactic =>
                        exact ⟨h7, ext, vs7, hm_ext, m6ExtW2aRel_refl ext, he7.fr,
                          he7.hb, he7.len, he7.inv, he7.wat_oom,
                          by rw [he7.fl_eq]; exact Nat.le_refl _, he7.al_eq, he7.fred_eq,
                          (by have href := ho.refs_eq; rw [ho.alen_eq] at href
                              rw [he7.al_eq, he7.ar_eq]; exact href),
                          he7.rp_eq, he_nol, he7.gu_eq, hme_m6⟩)

/-- Canonical standalone WP soundness theorem for `kissat_substitute_clauses` against
`Spec.Substitute.substClausesSpec`. -/
public theorem kissat_substitute_clauses_wp (Γ : Env)
    (hArenaNext : Γ.Has "kissat_arena_next" (arenaNextSpecWith substClausesArrs substEmpFrame))
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substClausesArrs substEmpFrame))
    (hAddBin : Γ.Has "kissat_new_binary_clause_raw"
      (addBinRawSpecWith substClausesArrs substEmpFrame))
    (hProp : Γ.Has "kissat_search_propagate"
      (propSearchSpecWith substClausesArrs substEmpFrame)) :
    ∀ args m Q X, substClausesSpec args m Q X →
      Func.wp Γ kissat_substitute_clauses_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, ext, vs0, R, hm_ext, hb0, hlen0, hinv0, hwat0, hnol0, hrepr0, hm0, hQ⟩
  exact kissat_substitute_clauses_wp_framed substEmpFrame substEmpFrame_ok Γ hArenaNext hAddUnit
    hAddBin hProp (hp, ()) m Q X ⟨F0, F_cur, h0, ext, vs0, R, hm_ext, hb0, hlen0, hinv0, hwat0,
      hnol0, hrepr0, by unfold substEmpFrame; framecalc using hm0,
      fun ok h' ext' vs' m' hm_g hm_r hfr hb' hlen' hinv' hwat' hfl hal hfred har hrp hfail hnol
          hgu hm' =>
        hQ ok h' ext' vs' m' hm_g hm_r hfr hb' hlen' hinv' hwat' hfl hal hfred har hrp hfail hnol
          hgu
          (by unfold substEmpFrame at hm'; framecalc using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
