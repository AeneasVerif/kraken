/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_determine_new_level
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_one_literal_on_conflict_level
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.OneLitHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.OneLitCtx
public import LeanQbe.T.Examples.Kissat.Src.Learn
import LeanQbe.T.Examples.Kissat.Proofs.Learn.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Learn.InvHelpers
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Large-Clause Branch for `kissat_one_literal_on_conflict_level`

Pure FrameCalc (`framecalc.check = true`) proof of the large-clause branch (`h.confl_type ≠ 1#64`)
of `kissat_one_literal_on_conflict_level`, factored into modular tail, watch-ensure, watch-swap,
and scan+pos-loop theorems.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Src.Learn
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure Arithmetic & Small Postcondition Helpers -/

private theorem bv32_and_c0_mask : ∀ j : Fin 32, j.1 < 30 → (0xC0000000#32)[j.1] = false := by
  decide

private theorem bv32_and_c0_of_lt {x : BitVec 32} (h : x.toNat < 2 ^ 30) :
    (x &&& 0xC0000000#32) = 0#32 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases h30 : i < 30
  · simp [bv32_and_c0_mask ⟨i, hi⟩ h30]
  · have hx : x[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))]
      rfl
    simp [hx]

private theorem oneLit_large_off3_bds {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut1 csz_val idx_n : Nat} {h_c : FullHdr} {vs_c : ArrVals} {cref : BitVec 32}
    (hlen : OneLitLengthsOk h_c vs_c) (hw : LearnCutCoreInvW F0 F_cur cut1 h_c vs_c)
    (href : cref.toNat ∈ arenaClauseRefs h_c vs_c.arena)
    (hng : arenaClauseGarb vs_c.arena cref.toNat = false)
    (hsz : arenaClauseSize vs_c.arena cref.toNat = csz_val)
    (hidx_lt : idx_n < csz_val) (hcr32 : cref.toNat < 2 ^ 31 - 1)
    (hcsz_bd : cref.toNat + 3 + csz_val ≤ h_c.arena_len.toNat) :
    let idx := ((cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 idx_n).setWidth 64) * 4#64).toNat / 4
    idx = cref.toNat + 3 + idx_n ∧
    idx < vs_c.arena.length ∧
    (vs_c.arena[cref.toNat + 3 + idx_n]?.getD 0#32).toNat < 2 * h_c.cur_vars.toNat ∧
    (vs_c.arena[cref.toNat + 3 + idx_n]?.getD 0#32).toNat / 2 < vs_c.level.length := by
  have har_len := hlen.arena_len_arr; have har_le := hlen.arena_len_le
  have hlvl_len := hlen.level_len; have hcv_le := hlen.cur_vars_le
  have hmv := hlen.max_vars_lt; have hac := hlen.arena_cap_lt
  unfold dimacsBound at hmv hac
  have hidx_eq : ((cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 idx_n).setWidth 64) *
      4#64).toNat / 4 = cref.toNat + 3 + idx_n := by
    have h1 : (BitVec.ofNat 32 idx_n).toNat = idx_n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h2 : (cref.setWidth 64).toNat = cref.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have h3 : ((BitVec.ofNat 32 idx_n).setWidth 64).toNat = idx_n := by
      rw [BitVec.toNat_setWidth, h1, Nat.mod_eq_of_lt (by omega)]
    have h4 : (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 idx_n).setWidth 64).toNat =
        cref.toNat + 3 + idx_n := by
      rw [BitVec.toNat_add, BitVec.toNat_add, h2, h3]
      simp only [BitVec.reduceToNat]; omega
    rw [BitVec.toNat_mul, h4]; simp only [BitVec.reduceToNat]; omega
  have hbd : cref.toNat + 3 + idx_n < vs_c.arena.length := by omega
  have hm : (vs_c.arena[cref.toNat + 3 + idx_n]?.getD 0#32).toNat ∈
      arenaClauseLits vs_c.arena cref.toNat :=
    mem_arenaClauseLits (by rw [hsz]; exact hidx_lt) (by omega)
  have hlt := hw.arena.lits_lt cref.toNat href hng _ hm
  exact ⟨hidx_eq, by rw [hidx_eq]; exact hbd, hlt, by rw [hlvl_len]; omega⟩

private theorem oneLit_large_ret20_post {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals}
    (hlen : OneLitLengthsOk h vs) (hw : LearnCutCoreInvW F0 F_cur cut h vs)
    (hunsat : F0.Unsat) :
    OneLitConflPost F0 F_cur h h vs vs 20#64 :=
  { cfg_eq := rfl, lengths := hlen, ret_cases := Or.inr (Or.inr (Or.inr rfl)),
    cur_vars_eq := rfl, arena_len_eq := rfl, fuel_eq := rfl, probing_eq := rfl,
    tmp_len_eq := rfl, min_clr_len_eq := rfl, extend_len_eq := rfl,
    cur_level_le := Nat.le_refl _, arena_refs_eq := rfl, first_reducible_eq := rfl,
    on_20 := fun _ => ⟨hunsat, hw.toLearnOtfsCoreInvW, rfl⟩,
    on_1 := fun hc => by cases hc
    on_2 := fun hc => by cases hc
    on_0 := fun hc => by cases hc }

private theorem oneLit_large_ret0_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut1 csz_val : Nat} {cref : BitVec 32} {clvlv : BitVec 64}
    {h h1 h_cur : FullHdr} {vs vs1 vs_cur : ArrVals}
    (hbin : h.confl_type ≠ 1#64) (hobt : OneLitBtInv F0 F_cur h h1 vs vs1 cut1 clvlv.toNat)
    (hcref_eq : cref.toNat = h.confl_ref.toNat)
    (hpi : OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_cur vs vs1 vs_cur)
    (hcl_pos : 0 < clvlv.toNat) (hcl_le : clvlv.toNat ≤ h.cur_level.toNat) :
    OneLitConflPost F0 F_cur h h_cur vs vs_cur 0#64 :=
  { cfg_eq := hpi.cfg_eq, lengths := hpi.len, ret_cases := Or.inl rfl,
    cur_vars_eq := hpi.cv, arena_len_eq := hpi.al, fuel_eq := hpi.fuel,
    probing_eq := hpi.prob, tmp_len_eq := hpi.tl, min_clr_len_eq := hpi.mcl,
    extend_len_eq := hpi.el, cur_level_le := hpi.cl.symm ▸ hcl_le,
    arena_refs_eq := hpi.refs_eq, first_reducible_eq := hpi.fr,
    on_20 := fun hc => by cases hc
    on_1 := fun hc => by cases hc
    on_2 := fun hc => by cases hc
    on_0 := fun _ => ⟨cut1, hpi.te.symm ▸ hobt.hw1.cut_le, hpi.hw, hpi.cl.symm ▸ hcl_pos,
      oneLit_large_exit0_confl hbin hobt hcref_eq hpi, fun _ => hpi.lp0⟩ }

private theorem oneLit_bv32_add1 {k : Nat} : BitVec.ofNat 32 k + 1 = BitVec.ofNat 32 (k + 1) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]; omega)

private theorem oneLit_bv64_pos {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)

/-! ## 2. Large-Clause Tail: `detNewLevel` -> `backtrack` -> `assign_at_level` -> `return 1` -/

private abbrev oneLitLargeTailAst (hp jlvlv : BitVec 64) (forcedv cref : BitVec 32) :
    Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64]) (bs := [i64]) "kissat_determine_new_level"
    (Arg.var hp, Arg.var jlvlv, ()) fun p =>
      Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack_after_conflict"
        (Arg.var hp, Arg.var p.fst, ()) fun _ =>
          Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var jlvlv, ()) }
            fun p_1 =>
              Expr.call (as := [i64, i32, i32, i32]) (bs := []) "kissat_assign_at_level"
                (Arg.var hp, Arg.var forcedv, Arg.var cref, Arg.var p_1.fst, ()) fun _ =>
                  Expr.ret (Arg.imm 1#64, ())

private theorem oneLit_large_tail_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut1 csz_val : Nat} {hp clvlv jlvlv : BitVec 64} {cref forcedv : BitVec 32}
    {h h1 h_c : FullHdr} {vs vs1 vs_c : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m_c : Mem 64} {F : OneLitExtraFrame}
    (hDet : ∀ a m Q X, oneLitDetSpecWith F a m Q X →
      Γ "kissat_determine_new_level" [i64, i64] [i64] a m Q X)
    (hBt : ∀ a m Q X, oneLitBtSpecWith F a m Q X →
      Γ "kissat_backtrack_after_conflict" [i64, i64] [] a m Q X)
    (hAss : ∀ a m Q X, oneLitAsgnSpecWith F a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hpi : OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_c vs vs1 vs_c)
    (hcl_pos : 0 < clvlv.toNat) (hcl_le : clvlv.toNat ≤ h.cur_level.toNat)
    (hjl_lt : jlvlv.toNat < clvlv.toNat) (hcr32 : cref.toNat < 2 ^ 31 - 1)
    (hfm_c : forcedv.toNat ∈ arenaClauseLits vs_c.arena cref.toNat)
    (hoth_c : ∀ q ∈ arenaClauseLits vs_c.arena cref.toNat,
      q = forcedv.toNat ∨ (vs_c.values[q]?.getD 0#8 = 0xFF#8 ∧
        (vs_c.level[q / 2]?.getD 0#32).toNat ≤ jlvlv.toNat))
    (hflv_c : (vs_c.level[forcedv.toNat / 2]?.getD 0#32).toNat = clvlv.toNat)
    (hfm_lt : forcedv.toNat < 2 * h_c.cur_vars.toNat)
    (hm_c : (OneLitMem hp h_c vs_c ⋆ (F hp h_c ⋆ R)) m_c)
    (hQ : OneLitPostF F0 F_cur hp h vs F R Q) :
    wp Γ Q X (oneLitLargeTailAst hp jlvlv forcedv cref) m_c := by
  dsimp only [oneLitLargeTailAst]
  apply wp_call_of_spec; apply hDet
  dsimp only [vals, Arg.val]
  refine ⟨h_c, vs_c, R, hpi.len, hm_c, fun nlvl m_c' _ hnlvl_bds hm_c' => ?_⟩
  obtain ⟨hjl_le_nl, hnl_lt⟩ := hnlvl_bds (hpi.cl.symm ▸ hcl_pos) (hpi.cl.symm ▸ hjl_lt)
  rw [hpi.cl] at hnl_lt
  apply wp_call_of_spec; apply hBt
  dsimp only [vals, Arg.val]
  refine ⟨F0, F_cur, h_c, vs_c, R, hpi.len, hpi.hw.toLearnOtfsCoreInvW,
    fun hlt => by
      have := hpi.hw.cur_level_le; have := hpi.len.trail_end_le
      have := hpi.len.cur_vars_le; omega,
    hm_c',
    fun te2 prop2 cl2 unass2 ta2 ba2 hl2 qsi2 qss2 vs2 m2 hbt2 hm2 => ?_⟩
  dsimp only [Arg.val] at hbt2 hm2 ⊢
  let h2 := backtrackHdr h_c te2 prop2 cl2 unass2 ta2 ba2 hl2 qsi2 qss2
  have hlen2 : OneLitLengthsOk h2 vs2 := oneLitLengths_of_backtrack hpi.len hbt2
  have hcref_ne : cref ≠ 0xFFFFFFFF#32 := bv32_lit_neq_ff hcr32
  have hcref_lg : (cref &&& 0x80000000#32) = 0#32 :=
    (bv32_lit_lo31_msb0 (Nat.lt_trans hcr32 (by omega))).2.2
  let hpre : OneLitTailPre F0 F_cur h h_c vs vs_c cut1 clvlv.toNat jlvlv.toNat forcedv cref :=
    { cfg_eq := hpi.cfg_eq, len := hpi.len, hw := hpi.hw, cl_eq := hpi.cl, cl_le := hcl_le,
      cv_eq := hpi.cv, al_eq := hpi.al, fuel_eq := hpi.fuel, prob_eq := hpi.prob,
      tl_eq := hpi.tl, mcl_eq := hpi.mcl, el_eq := hpi.el, fr_eq := hpi.fr,
      refs_eq := hpi.refs_eq,
      forced_lt := hfm_lt, forced_lvl := hflv_c, rsn_ne := hcref_ne,
      rsn_pre := by
        rw [ite_eq_right (fun hc => absurd hcref_lg hc)]
        exact ⟨hpi.cref_mem, hpi.ng, hfm_c, hoth_c⟩ }
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hAss
      dsimp only [vals, Arg.val]
      refine ⟨h2, vs2, R, hlen2, hm2, ?_⟩
      dsimp only [Arg.val]
      have hng : ¬ (h2.cur_vars.toNat ≤ forcedv.toNat / 2 ∨
          h2.max_vars.toNat ≤ h2.trail_end.toNat ∨ vs2.values[forcedv.toNat]?.getD 0#8 ≠ 0#8) :=
        (oneLit_assign_ret1_post hpre rfl hjl_le_nl hnl_lt hbt2
          (flags3 := vs2.flags) (qp3 := vs2.q_prev) (qn3 := vs2.q_next)
          (hp3 := vs2.heap) (ps3 := vs2.pos) (phases3 := vs2.phases)
          (unass3 := h2.unassigned) (unfl3 := h2.unflushed) (qsi3 := h2.q_search_idx)
          (qss3 := h2.q_search_stamp) (qf3 := h2.q_first) (ql3 := h2.q_last) (hl3 := h2.heap_len)
          hlen2.flags_len hlen2.phases_len hlen2.q_prev_len hlen2.q_next_len
          hlen2.heap_len_arr hlen2.pos_len).1
      simp only [hng, ↓reduceIte]
      intro unass3 unfl3 qsi3 qss3 qf3 ql3 hl3 flags3 qp3 qn3 hp3 ps3 phases3 m3
        hfl3 hph3 hqp3 hqn3 hhp3 hps3 _ hm3
      have hpost := (oneLit_assign_ret1_post hpre rfl hjl_le_nl hnl_lt hbt2
        (unass3 := unass3) (unfl3 := unfl3) (qsi3 := qsi3) (qss3 := qss3)
        (qf3 := qf3) (ql3 := ql3) (hl3 := hl3) hfl3 hph3 hqp3 hqn3 hhp3 hps3).2
      sym =>
        fsteps_nogrp
        ftactic => exact hQ 1#64 _ _ m3 hpost hm3

/-! ## 3. Watch-Stack Ensure-2 & Swap-Push Branch -/

private structure OneLitWState (F_cur : List (List Nat)) (h_in : FullHdr) (vs_in : ArrVals)
    (h_w : FullHdr) (vs_w : ArrVals) : Prop where
  cfg_eq : h_in.CfgEq h_w
  cv_eq : h_w.cur_vars = h_in.cur_vars
  inc_eq : h_w.inconsistent = h_in.inconsistent
  dm_eq : h_w.dense_mode = h_in.dense_mode
  al_eq : h_w.arena_len = h_in.arena_len
  cl_eq : h_w.cur_level = h_in.cur_level
  te_eq : h_w.trail_end = h_in.trail_end
  fuel_eq : h_w.fuel = h_in.fuel
  prob_eq : h_w.probing = h_in.probing
  tl_eq : h_w.tmp_len = h_in.tmp_len
  mcl_eq : h_w.min_clr_len = h_in.min_clr_len
  el_eq : h_w.extend_len = h_in.extend_len
  fr_eq : h_w.first_reducible = h_in.first_reducible
  ct_eq : h_w.confl_type = h_in.confl_type
  cr_eq : h_w.confl_ref = h_in.confl_ref
  ar_eq : vs_w.arena = vs_in.arena
  trl_eq : vs_w.trail = vs_in.trail
  vals_eq : vs_w.values = vs_in.values
  lvl_eq : vs_w.level = vs_in.level
  rsn_eq : vs_w.reason = vs_in.reason
  tp_eq : vs_w.trail_pos = vs_in.trail_pos
  ft_eq : vs_w.frame_trail = vs_in.frame_trail
  len : OneLitLengthsOk h_w vs_w
  watches : SparseWatchesInv F_cur h_w vs_w.arena vs_w.watch_vec vs_w.watch_stk

private abbrev oneLitEnsure2Ast (hp : BitVec 64) (Jd : Cont []) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 40, ()) }
    fun p_49 =>
  Expr.load i64 (Arg.var p_49.fst) fun ld =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 56, ()) }
    fun p_50 =>
  Expr.load i64 (Arg.var p_50.fst) fun ld_9 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var ld, Arg.var ld_9, ()) }
    fun p_51 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
              args := (Arg.var p_51.fst, Arg.imm 2, ()) } fun p_52 =>
  Expr.jnz (Arg.var p_52.fst)
    (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var hp, Arg.imm 40, ()) } fun p_54 =>
        Expr.load i64 (Arg.var p_54.fst) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var hp, Arg.imm 56, ()) } fun p_55 =>
        Expr.load i64 (Arg.var p_55.fst) fun ld_10 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                    args := (Arg.var ld, Arg.var ld_10, ()) } fun p_56 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                    args := (Arg.var p_56.fst, Arg.imm 2, ()) } fun p_57 =>
        Expr.jnz (Arg.var p_57.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var hp, Arg.imm 760, ()) } fun p =>
           Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 2#64, ())))
          (Expr.jump Jd ())) Blocks.nil)
      fun Js =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var hp, Arg.imm 464, ()) } fun p_53 =>
        Expr.load i64 (Arg.var p_53.fst) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
                    args := (Arg.var ld, Arg.imm 0, ()) } fun p_54 =>
        Expr.jnz (Arg.var p_54.fst)
          (Expr.call (as := [i64]) (bs := []) "kissat_defrag_vectors" (Arg.var hp, ())
            fun _ => Expr.jump Js.fst ())
          (Expr.jump Js.fst ()))
    (Expr.jump Jd ())

private theorem oneLit_wstack_ensure2_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut1 csz_val : Nat} {hp clvlv : BitVec 64} {cref : BitVec 32}
    {h h1 h_in : FullHdr} {vs vs1 vs_in : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]}
    {X : XPost} {Jd : Cont []} {m_in : Mem 64} {F : OneLitExtraFrame}
    (hF : ∀ hp h₁ h₂, OneLitFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    (hDefrag : ∀ a m Q X, oneLitDefragSpecWith F a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hpi : OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_in vs vs1 vs_in)
    (hcl_le : clvlv.toNat ≤ h.cur_level.toNat)
    (hm_in : (OneLitMem hp h_in vs_in ⋆ (F hp h_in ⋆ R)) m_in)
    (hQ : OneLitPostF F0 F_cur hp h vs F R Q)
    (hJd : ∀ (h_d : FullHdr) (vs_d : ArrVals) (m_d : Mem 64),
      OneLitWState F_cur h_in vs_in h_d vs_d →
      SparseWatchLargePairs0 h_d vs_d →
      (OneLitMem hp h_d vs_d ⋆ (F hp h_d ⋆ R)) m_d → Jd () m_d) :
    wp Γ Q X (oneLitEnsure2Ast hp Jd) m_in := by
  dsimp only [oneLitEnsure2Ast]
  have hws0 : OneLitWState F_cur h_in vs_in h_in vs_in :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, hpi.len, hpi.hw.watches⟩
  dsimp only [OneLitMem] at hm_in
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_state0 (fun st : FullHdr × ArrVals => fun m_i =>
          OneLitWState F_cur h_in vs_in st.1 st.2 ∧
          SparseWatchLargePairs0 st.1 st.2 ∧
          (OneLitMem hp st.1 st.2 ⋆ (F hp st.1 ⋆ R)) m_i) ?_ ?_
        · intro _ ⟨h_i, vs_i⟩ m_i ⟨hwi, _, hm_i⟩
          dsimp only [OneLitMem] at hwi hm_i; rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hpost := oneLit_oom2_post hpi hcl_le hwi.cfg_eq hwi.cv_eq hwi.inc_eq hwi.dm_eq
                  hwi.al_eq hwi.cl_eq hwi.te_eq hwi.fuel_eq hwi.prob_eq hwi.tl_eq hwi.mcl_eq
                  hwi.el_eq hwi.fr_eq hwi.ar_eq hwi.trl_eq hwi.vals_eq hwi.lvl_eq hwi.rsn_eq
                  hwi.tp_eq hwi.ft_eq hwi.len hwi.watches
                exact hQ 2#64 (h_i.set_oom 1#64) vs_i _ hpost (by
                  rw [← hF hp h_i (h_i.set_oom 1#64) ⟨rfl, rfl, rfl, rfl, rfl⟩,
                    ← ArrSet.congr_hdr (h := h_i) (h' := h_i.set_oom 1#64) rfl]
                  framecalc)
            · ftactic => exact hJd h_i vs_i m_i hwi (by assumption) hm_i
        · intro Ji hJi
          sym =>
            fsteps_nogrp
            · ftactic =>
                apply wp_call_of_spec; apply hDefrag
                dsimp only [vals, Arg.val]
                refine ⟨h_in, vs_in, R, hpi.len, SparseWatchesInv.toLayout hpi.hw.watches, hm_in,
                  fun wv' ws' wso' wl' m' hlen' hlay' _ hsame hm' => ?_⟩
                let h' := defragHdr h_in wl'
                let vs' := { vs_in with watch_vec := wv', watch_stk := ws', wsort := wso' }
                have hsw' := sparseWatches_of_same_slices (h' := h') hpi.hw.watches rfl hlay'
                  (fun _ hr => hr) hsame hpi.hw.watches.srch_ok
                  (fun _ _ h0 hng => ⟨h0, hng, rfl, rfl⟩)
                have hlp' := sparseWatchLargePairs0_of_same_slices (h' := h') (vs' := vs')
                  hpi.lp0 rfl rfl (fun _ hr => hr) hsame (fun _ _ hng => ⟨hng, rfl, rfl⟩)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hJi (h', vs') m'
                      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                        rfl, rfl, rfl, rfl, rfl, rfl, rfl, oneLitLengths_of_defrag hpi.len hlen',
                        hsw'⟩, hlp', hm'⟩
            · ftactic => exact hJi (h_in, vs_in) m_in ⟨hws0, hpi.lp0, hm_in⟩
    · ftactic => exact hJd h_in vs_in m_in hws0 hpi.lp0 hm_in

private abbrev oneLitLargeSwapAst (hp ar_ptr : BitVec 64)
    (cref lit_pos high_lit posv hpv : BitVec 32)
    (Js_out : Cont []) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp .ugt i32 .bool rfl,
              args := (Arg.var hpv, Arg.imm 1, ()) } fun p_42 =>
  Expr.jnz (Arg.var p_42.fst)
    (Expr.let_ { sig := [i32, i32], code := OpCode.xor i32,
                 args := (Arg.var posv, Arg.imm 1, ()) } fun p_43 =>
     Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cref, ()) } fun p_44 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var p_44.fst, Arg.imm 3, ()) } fun p_45 =>
     Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                 args := (Arg.var p_43.fst, ()) } fun p_46 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var p_45.fst, Arg.var p_46.fst, ()) } fun p_47 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var p_47.fst, Arg.imm 4, ()) } fun p_48 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var ar_ptr, Arg.var p_48.fst, ()) } fun p_49 =>
     Expr.load i32 (Arg.var p_49.fst) fun oth =>
     Expr.group (sig := [[]])
       (fun _ => Blocks.cons (fun _ =>
         Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                     args := (Arg.var oth, Arg.imm 2147483647, ()) } fun p_50 =>
         Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
           (Arg.var hp, Arg.var high_lit, Arg.var p_50.fst, Arg.var cref, Arg.imm 2, ())
           fun p_51 =>
         Expr.jnz (Arg.var p_51.fst)
           (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var cref, ()) } fun p_52 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p_52.fst, Arg.imm 3, ()) } fun p_53 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var posv, ()) } fun p_54 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p_53.fst, Arg.var p_54.fst, ()) } fun p_55 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_55.fst, Arg.imm 4, ()) } fun p_56 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var ar_ptr, Arg.var p_56.fst, ()) } fun p_57 =>
            Expr.store (t := i32) (Arg.var high_lit) (Arg.var p_57.fst)
              (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                           args := (Arg.var cref, ()) } fun p_58 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var p_58.fst, Arg.imm 3, ()) } fun p_59 =>
               Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                           args := (Arg.var hpv, ()) } fun p_60 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var p_59.fst, Arg.var p_60.fst, ()) } fun p_61 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var p_61.fst, Arg.imm 4, ()) } fun p_62 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var ar_ptr, Arg.var p_62.fst, ()) } fun p_63 =>
               Expr.store (t := i32) (Arg.var lit_pos) (Arg.var p_63.fst)
                 (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
                   (Arg.var hp, Arg.var lit_pos, Arg.var cref, ()) fun _ =>
                   Expr.jump Js_out ())))
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var hp, Arg.imm 760, ()) } fun p =>
            Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 2, ())))
       ) Blocks.nil)
       fun Js => oneLitEnsure2Ast hp Js.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cref, ()) } fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var p.fst, Arg.imm 3, ()) } fun p =>
     Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var posv, ()) } fun p_42 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var p.fst, Arg.var p_42.fst, ()) } fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var ar_ptr, Arg.var p.fst, ()) } fun p =>
     Expr.store (t := i32) (Arg.var high_lit) (Arg.var p.fst)
       (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cref, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p.fst, Arg.imm 3, ()) } fun p =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var hpv, ()) } fun p_43 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p.fst, Arg.var p_43.fst, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var ar_ptr, Arg.var p.fst, ()) } fun p =>
        Expr.store (t := i32) (Arg.var lit_pos) (Arg.var p.fst) (Expr.jump Js_out ())))

private theorem oneLit_posInv_of_wstate {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut1 csz_val : Nat} {cref : BitVec 32} {clvlv : BitVec 64}
    {h h1 h_in h_w : FullHdr} {vs vs1 vs_in vs_w : ArrVals}
    (hpi : OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_in vs vs1 vs_in)
    (hw : OneLitWState F_cur h_in vs_in h_w vs_w)
    (hlp_w : SparseWatchLargePairs0 h_w vs_w) :
    OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_w vs vs1 vs_w :=
  { cfg_eq := hpi.cfg_eq.trans hw.cfg_eq
    len := hw.len
    hw := oneLit_cut_with_watches hpi.hw hw.cv_eq hw.inc_eq hw.dm_eq hw.al_eq hw.cl_eq hw.te_eq
      hw.ar_eq hw.trl_eq hw.vals_eq hw.lvl_eq hw.rsn_eq hw.tp_eq hw.ft_eq hw.watches
    lp0 := hlp_w
    cv := hw.cv_eq.trans hpi.cv
    cl := by rw [hw.cl_eq]; exact hpi.cl
    al := hw.al_eq.trans hpi.al
    fuel := hw.fuel_eq.trans hpi.fuel
    prob := hw.prob_eq.trans hpi.prob
    tl := hw.tl_eq.trans hpi.tl
    mcl := hw.mcl_eq.trans hpi.mcl
    el := hw.el_eq.trans hpi.el
    fr := hw.fr_eq.trans hpi.fr
    vals := hw.vals_eq.trans hpi.vals
    lvl := hw.lvl_eq.trans hpi.lvl
    trl := hw.trl_eq.trans hpi.trl
    te := hw.te_eq.trans hpi.te
    ct := hw.ct_eq.trans hpi.ct
    cr := hw.cr_eq.trans hpi.cr
    refs_eq := by unfold arenaClauseRefs; rw [hw.al_eq, hw.ar_eq]; exact hpi.refs_eq
    cref_mem := by unfold arenaClauseRefs; rw [hw.al_eq, hw.ar_eq]; exact hpi.cref_mem
    ng := hw.ar_eq.symm ▸ hpi.ng
    sz := hw.ar_eq.symm ▸ hpi.sz
    lits := fun q => hw.ar_eq.symm ▸ hpi.lits q }

private theorem oneLit_large_swap_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut1 csz_val pos_n hp_n : Nat} {hp clvlv : BitVec 64} {cref lit_pos high_lit : BitVec 32}
    {h h1 h_in : FullHdr} {vs vs1 vs_in : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]}
    {X : XPost} {Js_out : Cont []} {m_in : Mem 64} {F : OneLitExtraFrame}
    (hF : ∀ hp h₁ h₂, OneLitFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    (hDefrag : ∀ a m Q X, oneLitDefragSpecWith F a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hPush : ∀ a m Q X, oneLitPushSpecWith F a m Q X →
      Γ "kissat_push_watch" [i64, i32, i32, i32, i32] [.bool] a m Q X)
    (hUnw : ∀ a m Q X, oneLitUnwSpecWith F a m Q X →
      Γ "kissat_unwatch_large" [i64, i32, i32] [] a m Q X)
    (hpi : OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_in vs vs1 vs_in)
    (hcl_le : clvlv.toNat ≤ h.cur_level.toNat)
    (hcr32 : cref.toNat < 2 ^ 31 - 1) (hcsz_ge3 : 3 ≤ csz_val)
    (hpos_lt2 : pos_n < 2) (hhp_lt : hp_n < csz_val)
    (hcsz_bd : cref.toNat + 3 + csz_val ≤ h_in.arena_len.toNat)
    (hlit_pos : lit_pos = vs_in.arena[cref.toNat + 3 + pos_n]?.getD 0#32)
    (hhigh : high_lit = vs_in.arena[cref.toNat + 3 + hp_n]?.getD 0#32)
    (hhi_lt : high_lit.toNat < 2 * h_in.cur_vars.toNat)
    (hm_in : (OneLitMem hp h_in vs_in ⋆ (F hp h_in ⋆ R)) m_in)
    (hQ : OneLitPostF F0 F_cur hp h vs F R Q)
    (hJs : ∀ (h_out : FullHdr) (vs_out : ArrVals) (m_out : Mem 64),
      OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_out vs vs1 vs_out →
      (OneLitMem hp h_out vs_out ⋆ (F hp h_out ⋆ R)) m_out → Js_out () m_out) :
    wp Γ Q X
      (oneLitLargeSwapAst hp h_in.arena cref lit_pos high_lit (BitVec.ofNat 32 pos_n)
        (BitVec.ofNat 32 hp_n) Js_out) m_in := by
  dsimp only [oneLitLargeSwapAst]
  have hmv := hpi.len.max_vars_lt; have hac := hpi.len.arena_cap_lt
  unfold dimacsBound at hmv hac
  obtain ⟨hpos_idx, hpos_bd, _, _⟩ := oneLit_large_off3_bds hpi.len hpi.hw hpi.cref_mem hpi.ng
    hpi.sz (show pos_n < csz_val by omega) hcr32 hcsz_bd
  obtain ⟨hhp_idx, hhp_bd, _, _⟩ := oneLit_large_off3_bds hpi.len hpi.hw hpi.cref_mem hpi.ng
    hpi.sz hhp_lt hcr32 hcsz_bd
  let oth_n := pos_n ^^^ 1
  have hoth_lt2 : oth_n < 2 := by
    rcases (by omega : pos_n = 0 ∨ pos_n = 1) with rfl | rfl <;> decide
  have hxor_bv : (BitVec.ofNat 32 pos_n ^^^ 1#32) = BitVec.ofNat 32 oth_n := by
    apply BitVec.eq_of_toNat_eq
    rcases (by omega : pos_n = 0 ∨ pos_n = 1) with rfl | rfl <;> decide
  obtain ⟨hoth_idx, hoth_bd, hoth_lt, _⟩ := oneLit_large_off3_bds hpi.len hpi.hw hpi.cref_mem
    hpi.ng hpi.sz (show oth_n < csz_val by omega) hcr32 hcsz_bd
  have hoth_idx' : ((cref.setWidth 64 + 3#64 +
      ((BitVec.ofNat 32 pos_n) ^^^ 1#32).setWidth 64) * 4#64).toNat / 4 =
      cref.toNat + 3 + oth_n := by rw [hxor_bv]; exact hoth_idx
  have hoth_bd' : ((cref.setWidth 64 + 3#64 +
      ((BitVec.ofNat 32 pos_n) ^^^ 1#32).setWidth 64) * 4#64).toNat / 4 <
      vs_in.arena.length := by rw [hoth_idx']; omega
  replace hm_in := oneLitMem_extract_arena_level hm_in
  have hhp_gt1_or : (1 < hp_n) ∨ (hp_n < 2) := by omega
  obtain ⟨_, hpos_lt, _⟩ := (oneLit_large_off3_bds hpi.len hpi.hw hpi.cref_mem hpi.ng hpi.sz
    (show pos_n < csz_val by omega) hcr32 hcsz_bd).2
  have hcr_30 : (cref &&& 0xC0000000#32) = 0#32 :=
    bv32_and_c0_of_lt (by have := hpi.len.arena_len_le; omega)
  sym =>
    fsteps_nogrp
    · ftactic =>
        let oth := vs_in.arena[((cref.setWidth 64 + 3#64 +
          ((BitVec.ofNat 32 pos_n) ^^^ 1#32).setWidth 64) * 4#64).toNat / 4]'hoth_bd'
        have hoth_eq : oth = vs_in.arena[cref.toNat + 3 + oth_n]?.getD 0#32 := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact getElem_congr_idx hoth_idx'
        have hoth_31 : oth.toNat < 2 ^ 31 - 1 := by
          rw [hoth_eq]; have := hpi.len.cur_vars_le; omega
        have hoth_m := bv32_lit_lo31_msb0 (Nat.lt_trans hoth_31 (by omega))
        have hoth_m_ne : (oth &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
          rw [hoth_m.1]; exact bv32_lit_neq_ff hoth_31
        have hcr_ne : cref ≠ 0xFFFFFFFF#32 := bv32_lit_neq_ff hcr32
        replace hm_in := oneLitMem_repack_arena_level hm_in
        refine wp_join_state0 (fun st : FullHdr × ArrVals => fun m_d =>
          OneLitWState F_cur h_in vs_in st.1 st.2 ∧
          SparseWatchLargePairs0 st.1 st.2 ∧
          (OneLitMem hp st.1 st.2 ⋆ (F hp st.1 ⋆ R)) m_d) ?_ ?_
        · intro _ ⟨h_d, vs_d⟩ m_d ⟨hwd, hlp_d, hm_d⟩
          dsimp only at hwd hlp_d hm_d; rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hPush
              dsimp only [vals, Arg.val]
              refine ⟨h_d, vs_d, R, hwd.len, SparseWatchesInv.toLayout hwd.watches,
                fun hc => absurd hc (by decide), fun _ => ⟨hoth_m_ne, hcr_ne⟩, hm_d,
                fun ok_p wv_p ws_p wso_p wl_p wu_p m_p hlen_p hlay_p hoth_p hT hF_p hm_p => ?_⟩
              dsimp only [Arg.val] at hT hF_p ⊢
              let h_p := pushWatchHdr h_d wl_p wu_p
              let vs_p := { vs_d with watch_vec := wv_p, watch_stk := ws_p, wsort := wso_p }
              change (OneLitMem hp h_p vs_p ⋆ (F hp h_p ⋆ R)) m_p at hm_p
              have hlen_p' : OneLitLengthsOk h_p vs_p := oneLitLengths_of_pushWatch hwd.len hlen_p
              have hcref_d : cref.toNat ∈ arenaClauseRefs h_d vs_d.arena := by
                unfold arenaClauseRefs; rw [hwd.al_eq, hwd.ar_eq]; exact hpi.cref_mem
              have hng_d : arenaClauseGarb vs_d.arena cref.toNat = false := by
                rw [hwd.ar_eq]; exact hpi.ng
              have hw_cut_d : LearnCutCoreInvW F0 F_cur cut1 h_d vs_d :=
                oneLit_cut_with_watches hpi.hw hwd.cv_eq hwd.inc_eq hwd.dm_eq hwd.al_eq hwd.cl_eq
                  hwd.te_eq hwd.ar_eq hwd.trl_eq hwd.vals_eq hwd.lvl_eq hwd.rsn_eq hwd.tp_eq
                  hwd.ft_eq hwd.watches
              dsimp only [OneLitMem] at hm_p
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hok_t : ok_p = true := by assumption
                    have hhp_gt1 : 1 < hp_n := by
                      have hg1 : (1#32).toNat < (BitVec.ofNat 32 hp_n).toNat := by assumption
                      have hall := hpi.len.arena_len_le
                      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : hp_n < 2 ^ 32),
                        Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32)] at hg1
                      exact hg1
                    obtain ⟨_, _, hsz_p, hsame_p, hw0_p, hw1_p⟩ := hT hok_t
                    obtain ⟨hsl_sw, hsrch_sw, hrefs_sw, hsz_sw, hng_sw, hperm_sw, hother_sw,
                      hbuild_sw⟩ :=
                      swapCl_preserves_slices_parts (i := pos_n) (j := hp_n)
                        (by rw [hwd.len.arena_len_arr]; exact hwd.len.arena_len_le) hw_cut_d
                        hcref_d (by
                            rw [hwd.ar_eq, hpi.sz]; omega) (by rw [hwd.ar_eq, hpi.sz]; exact hhp_lt)
                    have hlit_pos_d : lit_pos = vs_d.arena[cref.toNat + 3 + pos_n]?.getD 0#32 := by
                      rw [hwd.ar_eq]; exact hlit_pos
                    have hhigh_d : high_lit = vs_d.arena[cref.toNat + 3 + hp_n]?.getD 0#32 := by
                      rw [hwd.ar_eq]; exact hhigh
                    have hsw_sl_sw_p : SparseWatchSlicesInv F_cur h_p
                        ((vs_d.arena.set (cref.toNat + 3 + pos_n) high_lit).set
                          (cref.toNat + 3 + hp_n) lit_pos) wv_p ws_p := by
                      rw [← hlit_pos_d, ← hhigh_d] at hsl_sw hrefs_sw
                      exact sparseWatchSlices_of_push_large hsl_sw rfl rfl hlay_p
                        (fun l hl hne => by
                          rcases hoth_p l hl hne with ⟨hszl, hsl⟩
                          exact ⟨hszl, hsl⟩)
                        hsz_p hsame_p hw0_p (hw1_p rfl) hoth_m.2.1 (by omega)
                        (hrefs_sw.symm ▸ hcref_d)
                    have har_p_ptr : h_p.arena = h_in.arena :=
                      congrArg FullHdrCfg.arena (hwd.cfg_eq)
                    replace hm_p := oneLitMem_extract_arena_level hm_p
                    rw [har_p_ptr] at hm_p
                    have hpos_bd_p : ((cref.setWidth 64 + 3#64 +
                        (BitVec.ofNat 32 pos_n).setWidth 64) * 4#64).toNat / 4 <
                        vs_p.arena.length := by rw [hwd.ar_eq]; exact hpos_bd
                    have hhp_bd_p : ((cref.setWidth 64 + 3#64 +
                        (BitVec.ofNat 32 hp_n).setWidth 64) * 4#64).toNat / 4 <
                        (vs_p.arena.set (((cref.setWidth 64 + 3#64 +
                          (BitVec.ofNat 32 pos_n).setWidth 64) * 4#64).toNat / 4)
                          high_lit).length := by
                      rw [List.length_set, hwd.ar_eq]; exact hhp_bd
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        let ar_sw := (vs_d.arena.set (cref.toNat + 3 + pos_n) high_lit).set
                          (cref.toNat + 3 + hp_n) lit_pos
                        let vs_sw := { vs_p with arena := ar_sw }
                        have hlen_sw : OneLitLengthsOk h_p vs_sw :=
                          oneLitLengths_with_arena hlen_p' (by
                              simp [ar_sw, vs_p, hlen_p'.arena_len_arr])
                        apply wp_call_of_spec; apply hUnw
                        dsimp only [vals, Arg.val]
                        refine ⟨F_cur, h_p, vs_sw, R, hlen_sw, hw_cut_d.dense_zero,
                          hsw_sl_sw_p,
                          oneLitMem_repack_arena_level (by
                            rw [har_p_ptr]; dsimp only [ar_sw, vs_sw, vs_p]
                            rw [← hpos_idx, ← hhp_idx]
                            framecalc),
                          fun wv_u ws_u wu_u m_u hwv_u hws_u hlay_u hsl_u hsub_u hnot_u hm_u => ?_⟩
                        let h_u := h_p.set_wusable wu_u
                        let vs_u := { vs_sw with watch_vec := wv_u, watch_stk := ws_u }
                        have hpos_lt' : lit_pos.toNat < 2 * h_d.cur_vars.toNat := by
                          rw [hlit_pos, hwd.cv_eq]; exact hpos_lt
                        have hnot_u' : ∀ pr ∈ arenaWatchLargePairs ws_u
                          (watchOff wv_u lit_pos.toNat)
                            (watchSize wv_u lit_pos.toNat), pr.2 ≠ cref :=
                          hnot_u hpos_lt' hcr_30
                            (by
                              have hlp_d0 := (hwd.watches.large_pairs_ok lit_pos.toNat hpos_lt').1
                              have hne_pos_hi : lit_pos.toNat ≠ high_lit.toNat := by
                                intro heq; have hne_idx : pos_n ≠ hp_n := by omega
                                apply hne_idx
                                have hndc := hw_cut_d.arena_nodup cref.toNat hcref_d hng_d
                                have hbd_c : cref.toNat + 3 + arenaClauseSize vs_d.arena cref.toNat
                                  ≤
                                    vs_d.arena.length := by
                                  have hc := hw_cut_d.arena.refs_wf cref.toNat hcref_d
                                  have hal_bd : h_d.arena_len.toNat ≤ vs_d.arena.length := by
                                    rw [hwd.len.arena_len_arr]; exact hwd.len.arena_len_le
                                  have := hc.2.2.1; have := hc.2.2.2.1; omega
                                have hsz_c : arenaClauseSize vs_d.arena cref.toNat = csz_val := by
                                  rw [hwd.ar_eq]; exact hpi.sz
                                let xs := (arenaClauseLits vs_d.arena cref.toNat).map (· / 2)
                                have hxs_len : xs.length = arenaClauseSize vs_d.arena cref.toNat :=
                                  by
                                  simp [xs, arenaClauseLits, List.length_take, List.length_drop]
                                  omega
                                change xs.Nodup at hndc
                                have h1 : xs[pos_n]'(by omega) = lit_pos.toNat / 2 := by
                                  simp [xs, arenaClauseLits, hlit_pos_d,
                                    List.getElem?_eq_getElem (by
                                        omega : cref.toNat + 3 + pos_n < vs_d.arena.length)]
                                have h2 : xs[hp_n]'(by omega) = high_lit.toNat / 2 := by
                                  simp [xs, arenaClauseLits, hhigh_d,
                                    List.getElem?_eq_getElem (by
                                        omega : cref.toNat + 3 + hp_n < vs_d.arena.length)]
                                exact (List.Nodup.getElem_inj hndc (i := pos_n) (j := hp_n)
                                  (hi := by omega) (hj := by omega)).mp (by simp only [h1, h2, heq])
                              obtain ⟨hsz_p0, hsl_p0⟩ := hoth_p lit_pos.toNat hpos_lt' hne_pos_hi
                              dsimp only [vs_sw, vs_p]
                              rw [hsz_p0, arenaWatchLargePairs_congr_slice hsl_p0]; exact hlp_d0)
                        have ⟨hwat_u, hlp_u⟩ := oneLit_push_swap_unw_watches
                          (h_p := h_p) (ar_sw := ar_sw) (wu_u := wu_u)
                          hwd.watches hlp_d hw_cut_d.arena hw_cut_d.arena_nodup
                          (by rw [hwd.len.arena_len_arr]; exact hwd.len.arena_len_le)
                          hw_cut_d.dense_zero rfl rfl rfl rfl
                          hoth_p hsz_p hsame_p hw0_p (hw1_p rfl) hoth_m.2.1
                          (by rw [hoth_m.1, hoth_eq, hwd.cv_eq]; exact hoth_lt)
                          (hwd.cv_eq ▸ hpi.cv ▸ hhi_lt) hcref_d hng_d hpos_lt2 hhp_gt1
                          (by rw [hwd.ar_eq, hpi.sz]; exact hhp_lt) hlit_pos_d hhigh_d rfl
                          (by simpa [vs_sw, vs_p, ar_sw, hlit_pos_d, hhigh_d] using hsl_u)
                          (by simpa [arenaClauseRefs, h_p, pushWatchHdr, FullHdr.set_wlen,
                            FullHdr.set_wusable, ar_sw, hlit_pos_d, hhigh_d] using hsrch_sw)
                          (by simpa [arenaClauseRefs, h_p, pushWatchHdr, FullHdr.set_wlen,
                            FullHdr.set_wusable, ar_sw, hlit_pos_d, hhigh_d] using hrefs_sw)
                          (by simpa [ar_sw, hlit_pos_d, hhigh_d, hng_d] using hng_sw)
                          (by simpa [ar_sw, hlit_pos_d, hhigh_d] using hother_sw)
                          hsub_u hnot_u'
                        have hw_u0 : LearnCutCoreInvW F0 F_cur cut1 h_u
                            { vs_d with arena := ar_sw, watch_vec := wv_u, watch_stk := ws_u } := by
                          rw [← hlit_pos_d, ← hhigh_d] at hbuild_sw
                          exact hbuild_sw rfl rfl rfl rfl rfl rfl hwat_u
                        have hw_u : LearnCutCoreInvW F0 F_cur cut1 h_u vs_u :=
                          oneLit_cut_with_watches hw_u0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                            rfl rfl (by simpa [vs_u, vs_sw] using hwat_u)
                        have hlp_u' : SparseWatchLargePairs0 h_u vs_u :=
                          SparseWatchLargePairs0.congr rfl rfl rfl rfl rfl rfl hlp_u
                        have hpi_u : OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_u vs vs1
                          vs_u :=
                          { cfg_eq := hpi.cfg_eq.trans hwd.cfg_eq
                            len := oneLitLengths_of_unwatchLarge hlen_sw hwv_u hws_u
                            hw := hw_u
                            lp0 := hlp_u'
                            cv := hwd.cv_eq.trans hpi.cv
                            cl := by change h_d.cur_level.toNat = _; rw [hwd.cl_eq]; exact hpi.cl
                            al := hwd.al_eq.trans hpi.al
                            fuel := hwd.fuel_eq.trans hpi.fuel
                            prob := hwd.prob_eq.trans hpi.prob
                            tl := hwd.tl_eq.trans hpi.tl
                            mcl := hwd.mcl_eq.trans hpi.mcl
                            el := hwd.el_eq.trans hpi.el
                            fr := hwd.fr_eq.trans hpi.fr
                            vals := hwd.vals_eq.trans hpi.vals
                            lvl := hwd.lvl_eq.trans hpi.lvl
                            trl := hwd.trl_eq.trans hpi.trl
                            te := hwd.te_eq.trans hpi.te
                            ct := hwd.ct_eq.trans hpi.ct
                            cr := hwd.cr_eq.trans hpi.cr
                            refs_eq := by
                              rw [show arenaClauseRefs h_u vs_u.arena = arenaClauseRefs h_d
                                vs_d.arena from
                                by simpa [arenaClauseRefs, h_u, h_p, pushWatchHdr, FullHdr.set_wlen,
                                  FullHdr.set_wusable, vs_u, vs_sw, vs_p, ar_sw, hlit_pos_d,
                                    hhigh_d] using hrefs_sw]
                              unfold arenaClauseRefs; rw [hwd.al_eq, hwd.ar_eq]; exact hpi.refs_eq
                            cref_mem := by
                              rw [show arenaClauseRefs h_u vs_u.arena = arenaClauseRefs h_d
                                vs_d.arena from
                                by simpa [arenaClauseRefs, h_u, h_p, pushWatchHdr, FullHdr.set_wlen,
                                  FullHdr.set_wusable, vs_u, vs_sw, vs_p, ar_sw, hlit_pos_d,
                                    hhigh_d] using hrefs_sw]
                              exact hcref_d
                            ng := by
                              simpa [vs_u, vs_sw, vs_p, ar_sw, hlit_pos_d, hhigh_d,
                                hng_d] using hng_sw
                            sz := by
                              have hsz_eq : arenaClauseSize ar_sw cref.toNat =
                                  arenaClauseSize vs_d.arena cref.toNat := by
                                simpa [ar_sw, hlit_pos_d, hhigh_d] using hsz_sw
                              dsimp only [vs_u, vs_sw]; rw [hsz_eq, hwd.ar_eq]; exact hpi.sz
                            lits := fun q => by
                              have hpe : (arenaClauseLits ar_sw cref.toNat).Perm
                                  (arenaClauseLits vs_d.arena cref.toNat) := by
                                simpa [ar_sw, hlit_pos_d, hhigh_d] using hperm_sw
                              dsimp only [vs_u, vs_sw]
                              exact hpe.mem_iff.trans (by rw [hwd.ar_eq]; exact hpi.lits q) }
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hJs h_u vs_u m_u hpi_u hm_u
                · ftactic =>
                    have hok_f : ok_p = false := by
                      first | assumption | exact Bool.eq_false_iff.mpr (by assumption)
                    have hsame_f := hF_p hok_f
                    have hsw_pf := sparseWatches_of_same_slices (h' := h_p) hwd.watches rfl hlay_p
                      (fun _ hr => hr) (fun l hl =>
                        if hle : l = high_lit.toNat then hle ▸ hsame_f (hwd.cv_eq ▸ hhi_lt)
                        else hoth_p l hl hle)
                      hwd.watches.srch_ok (fun _ _ h0 hng => ⟨h0, hng, rfl, rfl⟩)
                    have hpost := oneLit_oom2_post (h_w := h_p) (vs_w := vs_p) hpi hcl_le
                      hwd.cfg_eq hwd.cv_eq hwd.inc_eq hwd.dm_eq hwd.al_eq hwd.cl_eq hwd.te_eq
                      hwd.fuel_eq hwd.prob_eq hwd.tl_eq hwd.mcl_eq hwd.el_eq hwd.fr_eq hwd.ar_eq
                      hwd.trl_eq hwd.vals_eq hwd.lvl_eq hwd.rsn_eq hwd.tp_eq hwd.ft_eq hlen_p'
                      hsw_pf
                    exact hQ 2#64 (h_p.set_oom 1#64) vs_p _ hpost (by
                      rw [← hF hp h_p (h_p.set_oom 1#64) ⟨rfl, rfl, rfl, rfl, rfl⟩,
                        ← ArrSet.congr_hdr (h := h_p) (h' := h_p.set_oom 1#64) rfl]
                      framecalc)
        · intro Jd hJd
          exact oneLit_wstack_ensure2_wp hF hDefrag hpi hcl_le hm_in hQ fun h_d vs_d m_d hwd hlp_d
            hm_d =>
            hJd (h_d, vs_d) m_d ⟨hwd, hlp_d, hm_d⟩
    · ftactic =>
        have hhp_lt2 : hp_n < 2 := by
          have hnot : ¬ (1#32).toNat < (BitVec.ofNat 32 hp_n).toNat := by assumption
          have hall := hpi.len.arena_len_le
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : hp_n < 2 ^ 32),
            Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32)] at hnot
          omega
        have hpi_sw := oneLit_swap_arena_inv hpi (show pos_n < csz_val by omega) hhp_lt hpos_lt2
          hhp_lt2 hlit_pos hhigh
        sym =>
          fsteps_nogrp
          ftactic =>
            refine hJs h_in _ _ hpi_sw (oneLitMem_repack_arena_level ?_)
            rw [← hpos_idx, ← hhp_idx]; framecalc

/-! ## 4. Position-Swap Loop (`pos < 2`) + Exit Dispatch -/

private abbrev oneLitLargePosLoopAst (hp ar_ptr lvl_ptr jlvlv cntv : BitVec 64)
    (cref csz forcedv : BitVec 32) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]])
    (fun Js => Blocks.cons (fun p =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp .ult i32 .bool rfl,
                  args := (Arg.var p.fst, Arg.imm 2, ()) } fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                     args := (Arg.var cref, ()) } fun p_2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p_2.fst, Arg.imm 3, ()) } fun p_3 =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                     args := (Arg.var p.fst, ()) } fun p_4 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p_3.fst, Arg.var p_4.fst, ()) } fun p_5 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p_5.fst, Arg.imm 4, ()) } fun p_6 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var ar_ptr, Arg.var p_6.fst, ()) } fun p_7 =>
         Expr.load i32 (Arg.var p_7.fst) fun ld =>
         Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                     args := (Arg.var ld, Arg.imm 1, ()) } fun p_8 =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                     args := (Arg.var p_8.fst, ()) } fun p_9 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p_9.fst, Arg.imm 4, ()) } fun p_10 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var lvl_ptr, Arg.var p_10.fst, ()) } fun p_11 =>
         Expr.load i32 (Arg.var p_11.fst) fun ld_1 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_12 =>
         Expr.group (sig := [[i32, i32, i32]])
           (fun Js_1 => Blocks.cons (fun p_13 =>
             Expr.let_ { sig := [i32, i32], code := OpCode.cmp .ult i32 .bool rfl,
                         args := (Arg.var p_13.snd.snd.fst, Arg.var csz, ()) } fun p_14 =>
             Expr.jnz (Arg.var p_14.fst)
               (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var cref, ()) } fun p_c =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p_c.fst, Arg.imm 3, ()) } fun p_c =>
                Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var p_13.snd.snd.fst, ()) } fun p_15 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p_c.fst, Arg.var p_15.fst, ()) } fun p_c =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_c.fst, Arg.imm 4, ()) } fun p_c =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var ar_ptr, Arg.var p_c.fst, ()) } fun p_c =>
                Expr.load i32 (Arg.var p_c.fst) fun ld_c =>
                Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                            args := (Arg.var ld_c, Arg.imm 1, ()) } fun p_c =>
                Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var p_c.fst, ()) } fun p_c =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_c.fst, Arg.imm 4, ()) } fun p_c =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var lvl_ptr, Arg.var p_c.fst, ()) } fun p_c =>
                Expr.load i32 (Arg.var p_c.fst) fun ld_cl =>
                Expr.group (sig := [[i32, i32]])
                  (fun _ => Blocks.cons (fun p_hl =>
                    Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                args := (Arg.var p_13.snd.snd.fst, Arg.imm 1, ()) } fun p_j =>
                    Expr.jump Js_1.fst
                      (Arg.var p_hl.fst, Arg.var p_hl.snd.fst, Arg.var p_j.fst, ())) Blocks.nil)
                  fun Js_hl =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.cmp .ugt i32 .bool rfl,
                              args := (Arg.var ld_cl, Arg.var p_13.fst, ()) } fun p_g =>
                  Expr.jnz (Arg.var p_g.fst)
                    (Expr.jump Js_hl.fst (Arg.var ld_cl, Arg.var p_13.snd.snd.fst, ()))
                    (Expr.jump Js_hl.fst (Arg.var p_13.fst, Arg.var p_13.snd.fst, ())))
               (Expr.group (sig := [[]])
                 (fun _ => Blocks.cons (fun _ =>
                   Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                               args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_n =>
                   Expr.jump Js.fst (Arg.var p_n.fst, ())) Blocks.nil)
                 fun Js_inc =>
                 Expr.let_ { sig := [i32, i32], code := OpCode.cmp .ne i32 .bool rfl,
                             args := (Arg.var p_13.snd.fst, Arg.var p.fst, ()) } fun p_15 =>
                 Expr.jnz (Arg.var p_15.fst)
                   (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                args := (Arg.var cref, ()) } fun p_16 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var p_16.fst, Arg.imm 3, ()) } fun p_17 =>
                    Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                args := (Arg.var p_13.snd.fst, ()) } fun p_18 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var p_17.fst, Arg.var p_18.fst, ()) } fun p_19 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p_19.fst, Arg.imm 4, ()) } fun p_20 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var ar_ptr, Arg.var p_20.fst, ()) } fun p_21 =>
                    Expr.load i32 (Arg.var p_21.fst) fun ld_2 =>
                    Expr.group (sig := [[]])
                      (fun _ => Blocks.cons (fun _ => Expr.jump Js_inc.fst ()) Blocks.nil)
                      fun Js_sw =>
                      oneLitLargeSwapAst hp ar_ptr cref ld ld_2 p.fst p_13.snd.fst Js_sw.fst)
                   (Expr.jump Js_inc.fst ()))) Blocks.nil)
           fun Js_1 =>
             Expr.jump Js_1.fst (Arg.var ld_1, Arg.var p.fst, Arg.var p_12.fst, ()))
        (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
                     args := (Arg.var cntv, Arg.imm 1, ()) } fun p =>
         Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
           (oneLitLargeTailAst hp jlvlv forcedv cref))) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem oneLit_large_pos_loop_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut1 csz_val : Nat} {hp clvlv jlvlv cntv : BitVec 64} {cref forcedv : BitVec 32}
    {h h1 : FullHdr} {vs vs1 : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m1 : Mem 64} {F : OneLitExtraFrame}
    (hF : ∀ hp h₁ h₂, OneLitFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    (hDefrag : ∀ a m Q X, oneLitDefragSpecWith F a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hDet : ∀ a m Q X, oneLitDetSpecWith F a m Q X →
      Γ "kissat_determine_new_level" [i64, i64] [i64] a m Q X)
    (hBt : ∀ a m Q X, oneLitBtSpecWith F a m Q X →
      Γ "kissat_backtrack_after_conflict" [i64, i64] [] a m Q X)
    (hAss : ∀ a m Q X, oneLitAsgnSpecWith F a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hUnw : ∀ a m Q X, oneLitUnwSpecWith F a m Q X →
      Γ "kissat_unwatch_large" [i64, i32, i32] [] a m Q X)
    (hPush : ∀ a m Q X, oneLitPushSpecWith F a m Q X →
      Γ "kissat_push_watch" [i64, i32, i32, i32, i32] [.bool] a m Q X)
    (hbin : h.confl_type ≠ 1#64) (hobt : OneLitBtInv F0 F_cur h h1 vs vs1 cut1 clvlv.toNat)
    (hlp : SparseWatchLargePairs0 h vs)
    (hcr_ref : h.confl_ref.toNat ∈ arenaClauseRefs h vs.arena)
    (hcr_ng : arenaClauseGarb vs.arena h.confl_ref.toNat = false)
    (hcr_f : ∀ l ∈ arenaClauseLits vs.arena h.confl_ref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8)
    (hcref_eq : cref.toNat = h.confl_ref.toNat) (hcr32 : cref.toNat < 2 ^ 31 - 1)
    (hcsz_val : csz_val = arenaClauseSize vs.arena cref.toNat)
    (hcsz_ge3 : 3 ≤ csz_val) (hcsz_bd : cref.toNat + 3 + csz_val ≤ h.arena_len.toNat)
    (hcsz_lt32 : csz_val < 2 ^ 32)
    (hscan_lits : ∀ q < csz_val,
      let l := vs.arena[cref.toNat + 3 + q]?.getD 0#32
      l.toNat ∈ arenaClauseLits vs.arena cref.toNat ∧ l.toNat < 2 * h.cur_vars.toNat ∧
      (vs.level[l.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat)
    (hcl_pos : 0 < clvlv.toNat) (hcl_le : clvlv.toNat ≤ h.cur_level.toNat)
    (hcnt_ge1 : 1 ≤ cntv.toNat)
    (huniq1 : cntv = 1#64 → ∃ q_f < csz_val,
      forcedv = vs.arena[cref.toNat + 3 + q_f]?.getD 0#32 ∧
      (vs.level[forcedv.toNat / 2]?.getD 0#32).toNat = clvlv.toNat ∧
      (0 < clvlv.toNat → jlvlv.toNat < clvlv.toNat) ∧
      ∀ q' < csz_val, q' ≠ q_f →
        (vs.level[(vs.arena[cref.toNat + 3 + q']?.getD 0#32).toNat / 2]?.getD
          0#32).toNat ≤ jlvlv.toNat)
    (hm1 : (OneLitMem hp h1 vs1 ⋆ (F hp h1 ⋆ R)) m1)
    (hQ : OneLitPostF F0 F_cur hp h vs F R Q) :
    wp Γ Q X (oneLitLargePosLoopAst hp h.arena h.level jlvlv cntv cref (BitVec.ofNat 32 csz_val)
      forcedv) m1 := by
  dsimp only [oneLitLargePosLoopAst]
  have hpi0 : OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h1 vs vs1 vs1 :=
    { cfg_eq := hobt.cfg_eq, len := hobt.len1, hw := hobt.hw1,
      lp0 := SparseWatchLargePairs0.congr hobt.cv_eq hobt.al_eq hobt.dm_eq
        hobt.ar_eq hobt.wv_eq hobt.ws_eq hlp,
      cv := hobt.cv_eq, cl := hobt.cl1_eq, al := hobt.al_eq,
      fuel := hobt.fuel_eq, prob := hobt.prob_eq, tl := hobt.tl_eq,
      mcl := hobt.mcl_eq, el := hobt.el_eq, fr := hobt.fr_eq,
      vals := rfl, lvl := rfl, trl := rfl, te := rfl, ct := rfl, cr := rfl,
      refs_eq := by unfold arenaClauseRefs; rw [hobt.al_eq, hobt.ar_eq],
      cref_mem := by
        unfold arenaClauseRefs; rw [hobt.al_eq, hobt.ar_eq, hcref_eq]; exact hcr_ref,
      ng := by rw [hobt.ar_eq, hcref_eq]; exact hcr_ng,
      sz := by unfold arenaClauseSize; rw [hobt.ar_eq]; exact hcsz_val.symm,
      lits := fun q => by
        unfold arenaClauseLits arenaClauseSize; rw [hobt.ar_eq, hcref_eq] }
  refine wp_while_state (ts := [i32])
    (fun st : Nat × FullHdr × ArrVals => (BitVec.ofNat 32 st.1, ()))
    (fun st => 2 - st.1)
    (fun (pos_n, h_c, vs_c) m_c =>
      pos_n ≤ 2 ∧
      OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 h_c vs vs1 vs_c ∧
      (OneLitMem hp h_c vs_c ⋆ (F hp h_c ⋆ R)) m_c) ?_ ?_
  · intro _ hLp
    sym =>
      fsteps_nogrp
      ftactic => exact hLp (0, h1, vs1) m1 ⟨Nat.zero_le _, hpi0, hm1⟩
  · intro _ ⟨pos_n, h_c, vs_c⟩ m_c ⟨hpos_le2, hpi, hm_c⟩ ih_p
    dsimp only at ih_p; rw [Blocks.get_here]
    have hcsz_bd_c : cref.toNat + 3 + csz_val ≤ h_c.arena_len.toNat := by
      rw [hpi.al]; exact hcsz_bd
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hpos_lt2 : pos_n < 2 := by
            have hb : (BitVec.ofNat 32 pos_n).toNat < (2#32).toNat := by assumption
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb; exact hb
          obtain ⟨hpos_idx, hpos_bd, _, hpos_lvl⟩ := oneLit_large_off3_bds hpi.len
            hpi.hw hpi.cref_mem hpi.ng hpi.sz (show pos_n < csz_val by omega)
            hcr32 hcsz_bd_c
          let lit_pos := vs_c.arena[cref.toNat + 3 + pos_n]'(by
            rw [← hpos_idx]; exact hpos_bd)
          have hlit_pos_eq : lit_pos = vs_c.arena[cref.toNat + 3 + pos_n]?.getD 0#32 := by
            rw [List.getElem?_eq_getElem (by rw [← hpos_idx]; exact hpos_bd), Option.getD_some]
          have hlit_raw : vs_c.arena[((cref.setWidth 64 + 3#64 +
              (BitVec.ofNat 32 pos_n).setWidth 64) * 4#64).toNat / 4]'hpos_bd =
              lit_pos := getElem_congr_idx hpos_idx
          have hlit_lvl_raw : vs_c.level[(vs_c.arena[((cref.setWidth 64 + 3#64 +
              (BitVec.ofNat 32 pos_n).setWidth 64) * 4#64).toNat / 4]'hpos_bd >>>
              (1 : Nat)).toNat]'(by
                rw [hlit_raw]; change (lit_pos >>> 1#32).toNat < vs_c.level.length
                rw [bv32_lshr_1]; rwa [← hlit_pos_eq] at hpos_lvl) =
              vs_c.level[lit_pos.toNat / 2]'(by rwa [← hlit_pos_eq] at hpos_lvl) :=
            getElem_congr_idx (by rw [hlit_raw]; exact bv32_lshr_1 lit_pos)
          have hca_ptr : h_c.arena = h.arena := congrArg FullHdrCfg.arena hpi.cfg_eq
          have hcl_ptr : h_c.level = h.level := congrArg FullHdrCfg.level hpi.cfg_eq
          replace hm_c := oneLitMem_extract_arena_level hm_c
          rw [hca_ptr, hcl_ptr] at hm_c
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [hlit_lvl_raw, hlit_raw]
              refine wp_while_state (ts := [i32, i32, i32])
                (fun st : BitVec 32 × Nat × Nat =>
                  (st.1, BitVec.ofNat 32 st.2.1, BitVec.ofNat 32 st.2.2, ()))
                (fun st => csz_val - st.2.2)
                (fun (_, hp_n, j_n) m_j =>
                  m_j = m_c ∧ pos_n + 1 ≤ j_n ∧ j_n ≤ csz_val ∧ pos_n ≤ hp_n ∧ hp_n < j_n) ?_ ?_
              · intro _ hLj
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rw [oneLit_bv32_add1]
                    exact hLj (_, pos_n, pos_n + 1) m_c
                      ⟨rfl, Nat.le_refl _, by omega, Nat.le_refl _, Nat.lt_succ_self _⟩
              · intro _ ⟨hlv, hp_n, j_n⟩ m_j ⟨hmj, hj_lo, hj_le, hhp_lo, hhp_lt⟩ ih_j
                rcases hmj.symm with rfl; dsimp only at ih_j; rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hj_lt : j_n < csz_val := by
                        have hb : (BitVec.ofNat 32 j_n).toNat <
                            (BitVec.ofNat 32 csz_val).toNat := by assumption
                        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcsz_lt32] at hb
                        exact hb
                      obtain ⟨hj_idx, hj_bd, _, hj_lvl⟩ := oneLit_large_off3_bds
                        hpi.len hpi.hw hpi.cref_mem hpi.ng hpi.sz hj_lt hcr32 hcsz_bd_c
                      have hj_lvl_raw : (vs_c.arena[((cref.setWidth 64 + 3#64 +
                          (BitVec.ofNat 32 j_n).setWidth 64) * 4#64).toNat / 4]'hj_bd >>>
                          (1 : Nat)).toNat < vs_c.level.length := by
                        have hj_bd' : cref.toNat + 3 + j_n < vs_c.arena.length := by
                          rwa [← hj_idx]
                        rw [getElem_congr_idx (hj := hj_bd') hj_idx]
                        have hget : vs_c.arena[cref.toNat + 3 + j_n]?.getD 0#32 =
                            vs_c.arena[cref.toNat + 3 + j_n]'hj_bd' := by
                          rw [List.getElem?_eq_getElem hj_bd', Option.getD_some]
                        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
                          ← hget]
                        exact hj_lvl
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_state (ts := [i32, i32])
                            (fun st : BitVec 32 × Nat => (st.1, BitVec.ofNat 32 st.2, ()))
                            (fun (_, hp'') m3 =>
                              m3 = m_c ∧ pos_n ≤ hp'' ∧ hp'' < j_n + 1) ?_ ?_
                          · intro _ ⟨hl', hp''⟩ m3 ⟨hm3, hlo'', hlt''⟩
                            rcases hm3.symm with rfl; rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rw [oneLit_bv32_add1]
                                exact ih_j (hl', hp'', j_n + 1) m_c (by dsimp only; omega)
                                  ⟨rfl, by dsimp only; omega, by dsimp only; omega, hlo'', hlt''⟩
                          · intro Jhl hJhl
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact hJhl (_, j_n) m_c ⟨rfl, by omega, by omega⟩
                              · ftactic => exact hJhl (_, hp_n) m_c ⟨rfl, hhp_lo, by omega⟩
                  · ftactic =>
                      have hj_eq : j_n = csz_val := by
                        have hnot : ¬ (BitVec.ofNat 32 j_n).toNat <
                            (BitVec.ofNat 32 csz_val).toNat := by assumption
                        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcsz_lt32] at hnot
                        omega
                      rcases hj_eq.symm with rfl
                      refine wp_join_state0 (fun st : FullHdr × ArrVals => fun mb =>
                        OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 st.1 vs vs1 st.2 ∧
                        (OneLitMem hp st.1 st.2 ⋆ (F hp st.1 ⋆ R)) mb) ?_ ?_
                      · intro _ ⟨h_x, vs_x⟩ mb ⟨hpi_x, hm_x⟩
                        dsimp only at hpi_x hm_x; rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rw [oneLit_bv32_add1]
                            exact ih_p (pos_n + 1, h_x, vs_x) mb (by dsimp only; omega)
                              ⟨by omega, hpi_x, hm_x⟩
                      · intro Jinc hJinc
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              obtain ⟨hhp_idx, hhp_bd, hhi_lt, _⟩ := oneLit_large_off3_bds
                                hpi.len hpi.hw hpi.cref_mem hpi.ng hpi.sz hhp_lt hcr32 hcsz_bd_c
                              let high_lit := vs_c.arena[cref.toNat + 3 + hp_n]'(
                                by rw [← hhp_idx]; exact hhp_bd)
                              have hhi_eq : high_lit =
                                  vs_c.arena[cref.toNat + 3 + hp_n]?.getD 0#32 := by
                                rw [List.getElem?_eq_getElem (by rw [← hhp_idx]; exact hhp_bd),
                                  Option.getD_some]
                              have hhi_raw : vs_c.arena[((cref.setWidth 64 + 3#64 +
                                  (BitVec.ofNat 32 hp_n).setWidth 64) * 4#64).toNat / 4]'hhp_bd =
                                  high_lit := getElem_congr_idx hhp_idx
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rw [hhi_raw]
                                  refine wp_join_state0 (fun st : FullHdr × ArrVals => fun mb =>
                                    OneLitPosInv F0 F_cur cut1 csz_val cref clvlv h h1 st.1
                                      vs vs1 st.2 ∧ (OneLitMem hp st.1 st.2 ⋆ (F hp st.1 ⋆ R)) mb)
                                    ?_ ?_
                                  · intro _ st mb hst
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      ftactic => exact hJinc st mb hst
                                  · intro Jsw hJsw
                                    rw [← hca_ptr]
                                    exact oneLit_large_swap_wp hF hDefrag hPush hUnw hpi hcl_le
                                      hcr32 hcsz_ge3 hpos_lt2 hhp_lt hcsz_bd_c hlit_pos_eq
                                      hhi_eq (by rwa [hhi_eq])
                                      (oneLitMem_repack_arena_level (by
                                        rw [hca_ptr, hcl_ptr]; exact hm_c)) hQ
                                      fun h_o vs_o m_o hpo hmo => hJsw (h_o, vs_o) m_o ⟨hpo, hmo⟩
                          · ftactic =>
                              exact hJinc (h_c, vs_c) m_c
                                ⟨hpi, oneLitMem_repack_arena_level (by
                                  rw [hca_ptr, hcl_ptr]; exact hm_c)⟩
      · ftactic =>
          exact hQ 0#64 h_c vs_c m_c
            (oneLit_large_ret0_post hbin hobt hcref_eq hpi hcl_pos hcl_le) hm_c
      · ftactic =>
          have hcnt_eq1 : cntv = 1#64 := by
            have hnot : ¬ (1#64).toNat < cntv.toNat := by assumption
            exact BitVec.eq_of_toNat_eq (by simp only [BitVec.reduceToNat] at hnot ⊢; omega)
          obtain ⟨q_f, hqf_lt, hfq_eq, hfq_lv, hjl_lt, hoth⟩ := huniq1 hcnt_eq1
          obtain ⟨hfm_c, hoth_c, hflv_c, hfm_lt⟩ := oneLit_large_exit1_prep hobt hcr_f hcref_eq
            hcsz_val hscan_lits hcl_pos hqf_lt hfq_eq hfq_lv hjl_lt hoth hpi
          exact oneLit_large_tail_wp hDet hBt hAss hpi hcl_pos hcl_le (hjl_lt hcl_pos) hcr32
            hfm_c hoth_c hflv_c hfm_lt hm_c hQ

/-! ## 5. Main Large-Clause Branch Theorem -/

/-- FrameCalc WP proof of the large-clause branch (`h.confl_type ≠ 1#64`) of
`kissat_one_literal_on_conflict_level`. -/
public theorem oneLit_large_branch_wp (Γ : Env) (F : OneLitExtraFrame)
    (hF : ∀ hp h₁ h₂, OneLitFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    (hDefrag : ∀ a m Q X, oneLitDefragSpecWith F a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hDet : ∀ a m Q X, oneLitDetSpecWith F a m Q X →
      Γ "kissat_determine_new_level" [i64, i64] [i64] a m Q X)
    (hBt : ∀ a m Q X, oneLitBtSpecWith F a m Q X →
      Γ "kissat_backtrack_after_conflict" [i64, i64] [] a m Q X)
    (hAss : ∀ a m Q X, oneLitAsgnSpecWith F a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hUnw : ∀ a m Q X, oneLitUnwSpecWith F a m Q X →
      Γ "kissat_unwatch_large" [i64, i32, i32] [] a m Q X)
    (hPush : ∀ a m Q X, oneLitPushSpecWith F a m Q X →
      Γ "kissat_push_watch" [i64, i32, i32, i32, i32] [.bool] a m Q X)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {hp : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hlen : OneLitLengthsOk h vs) (hw : LearnCutCoreInvW F0 F_cur cut h vs)
    (hlp : SparseWatchLargePairs0 h vs)
    (hconfl : LearnConflictOkCut F_cur cut h vs) (hbin : h.confl_type ≠ 1#64)
    (hm : (OneLitMem hp h vs ⋆ (F hp h ⋆ R)) m)
    (hQ : OneLitPostF F0 F_cur hp h vs F R Q) :
    Func.wp Γ kissat_one_literal_on_conflict_level_body (hp, ()) m Q X := by
  have hmv := hlen.max_vars_lt; have hac := hlen.arena_cap_lt
  unfold dimacsBound at hmv hac
  have hcv_le := hlen.cur_vars_le; have har_le := hlen.arena_len_le
  have har_len := hlen.arena_len_arr; have hlvl_len := hlen.level_len
  have hcr_lg : h.confl_ref.toNat ∈ arenaClauseRefs h vs.arena ∧
      arenaClauseGarb vs.arena h.confl_ref.toNat = false ∧
      ∀ l ∈ arenaClauseLits vs.arena h.confl_ref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 := by
    rcases hconfl.1 with ⟨h1, _⟩ | ⟨_, href, hng, hf⟩
    · exact absurd h1 hbin
    · exact ⟨href, hng, hf⟩
  obtain ⟨hcr_ref, hcr_ng, hcr_f⟩ := hcr_lg
  have hwf := hw.arena.refs_wf h.confl_ref.toNat hcr_ref
  have hwf_bd : h.confl_ref.toNat + 3 + arenaClauseSize vs.arena h.confl_ref.toNat ≤
      h.arena_len.toNat := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
  have hwf21 := hwf.2.1; clear hwf
  let cref : BitVec 32 := h.confl_ref.setWidth 32
  have hcref_eq : cref.toNat = h.confl_ref.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hcr32 : cref.toNat < 2 ^ 31 - 1 := by omega
  let csz_val := arenaClauseSize vs.arena cref.toNat
  have hcsz_ge3 : 3 ≤ csz_val := by dsimp only [csz_val]; rw [hcref_eq]; exact hwf21
  have hcsz_bd : cref.toNat + 3 + csz_val ≤ h.arena_len.toNat := by
    dsimp only [csz_val]; rw [hcref_eq]; exact hwf_bd
  have hcsz_lt32 : csz_val < 2 ^ 32 := by omega
  have hcr2_idx : ((cref.setWidth 64 + 2#64) * 4#64).toNat / 4 = cref.toNat + 2 := by
    have := cref.isLt; bv_omega
  have hcr2_bd : ((cref.setWidth 64 + 2#64) * 4#64).toNat / 4 < vs.arena.length := by
    rw [hcr2_idx]; omega
  have hcsz_raw : vs.arena[((cref.setWidth 64 + 2#64) * 4#64).toNat / 4]'hcr2_bd =
      BitVec.ofNat 32 csz_val := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcsz_lt32, getElem_congr_idx hcr2_idx]
    dsimp only [csz_val]; unfold arenaClauseSize
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hscan_lits := oneLit_scan_lits_ok hw hcr_ref hcr_ng hcr_f hcref_eq rfl hcsz_bd har_le har_len
  replace hm := oneLitMem_extract_arena_level hm
  unfold Func.wp kissat_one_literal_on_conflict_level_body
  sym =>
    fsteps_nogrp
    ftactic =>
        rw [hcsz_raw]
        refine wp_while_state (ts := [i64, i64, i64, i32, i32])
          (fun st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × Nat =>
            (st.1, st.2.1, st.2.2.1, st.2.2.2.1, BitVec.ofNat 32 st.2.2.2.2, ()))
          (fun st => csz_val - st.2.2.2.2)
          (fun (clvlv, jlvlv, cntv, forcedv, i) ml =>
            ml = m ∧ OneLitScanInv h vs cref forcedv csz_val i clvlv jlvlv cntv) ?_ ?_
        · intro _ hLs
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hLs (0#64, 0#64, 0#64, 0xFFFFFFFF#32, 0) m ⟨rfl, ?_⟩
              unfold OneLitScanInv
              exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.le_refl _,
                fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => by omega, fun h => by omega⟩
        · intro _ ⟨clvlv, jlvlv, cntv, forcedv, i⟩ ml ⟨hml, hscan_inv⟩ ih
          obtain ⟨hile, hcl_le, hjl_le, hcnt_le, hi0, hipos, huniq⟩ := hscan_inv
          rcases hml.symm with rfl; dsimp only at ih; rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hilt : i < csz_val := by
                  have hlt : (BitVec.ofNat 32 i).toNat < (BitVec.ofNat 32 csz_val).toNat := by
                    assumption
                  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcsz_lt32] at hlt
                  exact hlt
                obtain ⟨hri_idx, hri_bd, hri_lt, hri_lvl⟩ := oneLit_large_off3_bds hlen hw
                  (hcref_eq.symm ▸ hcr_ref) (hcref_eq.symm ▸ hcr_ng) rfl hilt hcr32 hcsz_bd
                let li := vs.arena[cref.toNat + 3 + i]'(by omega)
                have hli_get : vs.arena[cref.toNat + 3 + i]?.getD 0#32 = li := by
                  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                have hli_raw : vs.arena[((cref.setWidth 64 + 3#64 +
                    (BitVec.ofNat 32 i).setWidth 64) * 4#64).toNat / 4]'hri_bd = li :=
                  getElem_congr_idx hri_idx
                let ll : BitVec 64 :=
                  (vs.level[li.toNat / 2]'(by rwa [hli_get] at hri_lvl)).setWidth 64
                have hll_mod : (vs.level[li.toNat / 2]'(by rwa [hli_get] at hri_lvl)).toNat %
                    2 ^ 64 = ll.toNat :=
                  (BitVec.toNat_setWidth 64 (vs.level[li.toNat / 2]'(by
                    rwa [hli_get] at hri_lvl))).symm
                have hll_val : ll.toNat = (vs.level[(vs.arena[cref.toNat + 3 + i]?.getD
                    0#32).toNat / 2]?.getD 0#32).toNat := by
                  rw [hli_get, List.getElem?_eq_getElem (by rwa [hli_get] at hri_lvl),
                    Option.getD_some]
                  dsimp only [ll]
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _)
                    (by decide))]
                have hll_le : ll.toNat ≤ h.cur_level.toNat := by
                  rw [hll_val]; exact (hscan_lits i hilt).2.2
                have hll_raw0 : vs.level[(vs.arena[((cref.setWidth 64 + 3#64 +
                    (BitVec.ofNat 32 i).setWidth 64) * 4#64).toNat / 4]'hri_bd >>>
                    (1 : Nat)).toNat]'(by
                      rw [hli_raw]; change (li >>> 1#32).toNat < vs.level.length
                      rw [bv32_lshr_1]; rwa [hli_get] at hri_lvl) =
                    vs.level[li.toNat / 2]'(by rwa [hli_get] at hri_lvl) :=
                  getElem_congr_idx (by rw [hli_raw]; exact bv32_lshr_1 li)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rw [hll_raw0, hli_raw]
                    refine wp_join_state (ts := [i64, i64, i64, i32])
                      (fun st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 =>
                        (st.1, st.2.1, st.2.2.1, st.2.2.2, ()))
                      (fun (cl', jl', cnt', f') ml2 =>
                        ml2 = m ∧ cl'.toNat ≤ h.cur_level.toNat ∧ jl'.toNat ≤ h.cur_level.toNat ∧
                        1 ≤ cnt'.toNat ∧ cnt'.toNat ≤ i + 1 ∧
                        (∀ q < i + 1, (vs.level[(vs.arena[cref.toNat + 3 + q]?.getD 0#32).toNat /
                          2]?.getD 0#32).toNat ≤ cl'.toNat) ∧
                        (∃ q < i + 1, (vs.level[(vs.arena[cref.toNat + 3 + q]?.getD 0#32).toNat /
                          2]?.getD 0#32).toNat = cl'.toNat) ∧
                        (cnt' = 1#64 → ∃ q_f < i + 1,
                          f' = vs.arena[cref.toNat + 3 + q_f]?.getD 0#32 ∧
                          (vs.level[f'.toNat / 2]?.getD 0#32).toNat = cl'.toNat ∧
                          (0 < cl'.toNat → jl'.toNat < cl'.toNat) ∧
                          ∀ q' < i + 1, q' ≠ q_f →
                            (vs.level[(vs.arena[cref.toNat + 3 + q']?.getD 0#32).toNat /
                              2]?.getD 0#32).toNat ≤ jl'.toNat)) ?_ ?_
                    · intro _ ⟨cl', jl', cnt', f'⟩ ml2
                        ⟨hml2, hcl', hjl', hcnt1, hcnt_le', hall', hex', hu'⟩
                      rcases hml2.symm with rfl; rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rw [oneLit_bv32_add1]
                          exact ih (cl', jl', cnt', f', i + 1) m (by dsimp only; omega)
                            ⟨rfl, hilt, hcl', hjl', hcnt_le', fun h0 => Nat.noConfusion h0,
                             fun _ => ⟨hcnt1, hall', hex'⟩, fun _ => hu'⟩
                    · intro Js1 hJs1
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_state0 (fun (_ : Unit) ml2 =>
                            ml2 = m ∧ (cntv = 0#64 ∨ (cntv ≠ 0#64 ∧ clvlv.toNat < ll.toNat)))
                            ?_ ?_
                          · intro _ _ ml2 ⟨hml2, hjcond⟩
                            rcases hml2.symm with rfl; rw [Blocks.get_here]
                            refine wp_join_state1 (t := i64) (fun jl' : BitVec 64 => jl')
                              (fun jl' ml3 =>
                                ml3 = m ∧ jl' = if cntv = 0#64 then 0#64 else clvlv) ?_ ?_
                            · intro _ jl' ml3 ⟨hml3, hje⟩
                              rcases hml3.symm with rfl; subst hje; rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact hJs1 (ll, _, 1#64, li) m
                                    ⟨rfl, oneLit_scan_take_hi hcl_le hi0 hipos hli_get hll_val
                                      hll_le hjcond⟩
                            · intro Jjl hJjl
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hc0 : cntv = 0#64 := by assumption
                                    exact ⟨rfl, by rw [ite_eq_left hc0]; rfl⟩
                                · ftactic =>
                                    have hne : cntv ≠ 0#64 := by assumption
                                    exact ⟨rfl, by rw [ite_eq_right hne]⟩
                          · intro Jif hJif
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact hJif () m ⟨rfl, Or.inl (by assumption)⟩
                              · ftactic =>
                                  have hne0 : cntv ≠ 0#64 := by assumption
                                  have hlt_raw : clvlv.toNat <
                                      (vs.level[li.toNat / 2]'(by
                                        rwa [hli_get] at hri_lvl)).toNat % 2 ^ 64 := by assumption
                                  rw [hll_mod] at hlt_raw
                                  exact hJif () m ⟨rfl, Or.inr ⟨hne0, hlt_raw⟩⟩
                              · ftactic =>
                                  have hne0 : cntv ≠ 0#64 := by assumption
                                  have hpi : 0 < i := Nat.lt_of_le_of_ne (Nat.zero_le _) fun he =>
                                    hne0 (hi0 he.symm).2.2.1
                                  have hle_ll : ll.toNat ≤ clvlv.toNat := by
                                    have hnot : ¬ clvlv.toNat <
                                        (vs.level[li.toNat / 2]'(by
                                          rwa [hli_get] at hri_lvl)).toNat % 2 ^ 64 := by assumption
                                    rw [hll_mod] at hnot; omega
                                  refine wp_join_state (ts := [i64, i64])
                                    (fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
                                    (fun (jl', cnt') ml2 =>
                                      ml2 = m ∧ jl'.toNat ≤ h.cur_level.toNat ∧ 1 ≤ cnt'.toNat ∧
                                      cnt'.toNat ≤ i + 1 ∧
                                      (cnt' = 1#64 → ∃ q_f < i + 1,
                                        forcedv = vs.arena[cref.toNat + 3 + q_f]?.getD 0#32 ∧
                                        (vs.level[forcedv.toNat / 2]?.getD 0#32).toNat =
                                          clvlv.toNat ∧
                                        (0 < clvlv.toNat → jl'.toNat < clvlv.toNat) ∧
                                        ∀ q' < i + 1, q' ≠ q_f →
                                          (vs.level[(vs.arena[cref.toNat + 3 + q']?.getD
                                            0#32).toNat / 2]?.getD 0#32).toNat ≤ jl'.toNat)) ?_ ?_
                                  · intro _ ⟨jl', cnt'⟩ ml2 ⟨hml2, hjl', hc1, hcle, hu'⟩
                                    rcases hml2.symm with rfl; rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hJs1 (clvlv, jl', cnt', forcedv) m
                                          ⟨rfl, hcl_le, hjl', hc1, hcle, fun q hq => by
                                             by_cases hqi : q = i
                                             · subst hqi; rw [← hll_val]; exact hle_ll
                                             · exact (hipos hpi).2.1 q (by omega),
                                           (hipos hpi).2.2.imp fun q ⟨hq, hqe⟩ => ⟨by omega, hqe⟩,
                                           hu'⟩
                                  · intro Js2 hJs2
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          refine wp_join_state1 (t := i64)
                                            (fun jl' : BitVec 64 => jl')
                                            (fun jl' ml2 =>
                                              ml2 = m ∧ jl'.toNat ≤ h.cur_level.toNat) ?_ ?_
                                          · intro _ jl' ml2 ⟨hml2, hjl'⟩
                                            rcases hml2.symm with rfl; rw [Blocks.get_here]
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                have hcnt_lt : cntv.toNat + 1 < 2 ^ 64 :=
                                                  Nat.lt_trans (Nat.succ_lt_succ
                                                    (Nat.lt_of_le_of_lt
                                                      (Nat.le_trans hcnt_le hile) hcsz_lt32))
                                                    (by decide)
                                                have hcnt1 : (cntv + 1#64).toNat =
                                                    cntv.toNat + 1 := by
                                                  rw [BitVec.toNat_add]
                                                  simp only [BitVec.reduceToNat]
                                                  exact Nat.mod_eq_of_lt hcnt_lt
                                                have h1 := (hipos hpi).1
                                                exact hJs2 (jl', cntv + 1#64) m
                                                  ⟨rfl, hjl', by omega, by omega, fun heq => by
                                                    have h2 := congrArg BitVec.toNat heq
                                                    simp only [BitVec.reduceToNat] at h2; omega⟩
                                          · intro Jj hJj
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic => exact ⟨rfl, hll_le⟩
                                              · ftactic => exact ⟨rfl, hjl_le⟩
                                      · ftactic =>
                                          have hne_ll : ll ≠ clvlv := by assumption
                                          have hlt_ll : ll.toNat < clvlv.toNat :=
                                            Nat.lt_of_le_of_ne hle_ll fun he =>
                                              hne_ll (BitVec.eq_of_toNat_eq he)
                                          refine wp_join_state1 (t := i64)
                                            (fun jl' : BitVec 64 => jl')
                                            (fun jl' ml2 =>
                                              ml2 = m ∧ jl'.toNat ≤ h.cur_level.toNat ∧
                                              (cntv = 1#64 → 0 < clvlv.toNat →
                                                jl'.toNat < clvlv.toNat) ∧
                                              ll.toNat ≤ jl'.toNat ∧ jlvlv.toNat ≤ jl'.toNat) ?_ ?_
                                          · intro _ jl' ml2 ⟨hml2, hjl', hj_lt, hll_j, hj_j⟩
                                            rcases hml2.symm with rfl; rw [Blocks.get_here]
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine hJs2 (jl', cntv) m
                                                  ⟨rfl, hjl', (hipos hpi).1, by omega, fun h1 => ?_⟩
                                                obtain ⟨q_f, hqf_lt, hf_eq, hf_lv, _, hoth⟩ :=
                                                  huniq hpi h1
                                                refine ⟨q_f, by omega, hf_eq, hf_lv, hj_lt h1,
                                                  fun q' hq' hq'n => ?_⟩
                                                by_cases hqi : q' = i
                                                · subst hqi; rw [← hll_val]; exact hll_j
                                                · exact Nat.le_trans
                                                    (hoth q' (by omega) hq'n) hj_j
                                          · intro Jj hJj
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hgt : jlvlv.toNat <
                                                      (vs.level[li.toNat / 2]'(by
                                                        rwa [hli_get] at hri_lvl)).toNat %
                                                        2 ^ 64 := by assumption
                                                  rw [hll_mod] at hgt
                                                  exact ⟨rfl, hll_le, fun _ _ => hlt_ll,
                                                    Nat.le_refl _, Nat.le_of_lt hgt⟩
                                              · ftactic =>
                                                  have hng : ¬ jlvlv.toNat <
                                                      (vs.level[li.toNat / 2]'(by
                                                        rwa [hli_get] at hri_lvl)).toNat %
                                                        2 ^ 64 := by assumption
                                                  rw [hll_mod] at hng
                                                  exact ⟨rfl, hjl_le,
                                                    fun h1 hpos =>
                                                      let ⟨_, _, _, _, hjl_lt, _⟩ := huniq hpi h1
                                                      hjl_lt hpos,
                                                    by omega, Nat.le_refl _⟩
            · ftactic =>
                have hi_eq : i = csz_val := by
                  have hnot : ¬ (BitVec.ofNat 32 i).toNat < (BitVec.ofNat 32 csz_val).toNat := by
                    assumption
                  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcsz_lt32] at hnot
                  omega
                subst hi_eq
                have hcl0 : clvlv = 0#64 := by assumption
                obtain ⟨_, hall_le, _⟩ := hipos (by omega)
                have hunsat := oneLit_scan_unsat hw hcr_ref hcr_ng hcr_f hcref_eq rfl
                  fun q hq => by have := hall_le q hq; rwa [hcl0] at this
                exact hQ 20#64 h vs m (oneLit_large_ret20_post hlen hw hunsat)
                  (oneLitMem_repack_arena_level hm)
            · ftactic =>
                have hi_eq : i = csz_val := by
                  have hnot : ¬ (BitVec.ofNat 32 i).toNat < (BitVec.ofNat 32 csz_val).toNat := by
                    assumption
                  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcsz_lt32] at hnot
                  omega
                subst hi_eq
                have hcl_pos : 0 < clvlv.toNat := oneLit_bv64_pos (by assumption)
                obtain ⟨_, hall_le, _⟩ := hipos (by omega)
                have hbt_lt := oneLit_large_bt_lt hbin hcref_eq rfl hall_le
                refine wp_join_state0 (fun st : FullHdr × ArrVals × Nat => fun m1 =>
                  OneLitBtInv F0 F_cur h st.1 vs st.2.1 st.2.2 clvlv.toNat ∧
                  (OneLitMem hp st.1 st.2.1 ⋆ (F hp st.1 ⋆ R)) m1) ?_ ?_
                · intro _ ⟨h1, vs1, cut1⟩ m1 ⟨hobt, hm1⟩
                  dsimp only at hobt hm1; rw [Blocks.get_here]
                  exact oneLit_large_pos_loop_wp hF hDefrag hDet hBt hAss hUnw hPush hbin hobt hlp
                    hcr_ref hcr_ng hcr_f hcref_eq hcr32 rfl hcsz_ge3 hcsz_bd hcsz_lt32 hscan_lits
                    hcl_pos hcl_le (hipos (by omega)).1 (huniq (by omega)) hm1 hQ
                · intro Jbt hJbt
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hlt_cl : clvlv.toNat < h.cur_level.toNat := by assumption
                        apply wp_call_of_spec; apply hBt
                        dsimp only [vals, Arg.val]
                        refine ⟨F0, F_cur, h, vs, R, hlen, hw.toLearnOtfsCoreInvW,
                          fun _ => by
                            have := hw.cur_level_le; have := hlen.trail_end_le; omega,
                          oneLitMem_repack_arena_level hm,
                          fun te1 prop1 cl1 unass1 ta1 ba1 hl1 qsi1 qss1 vs1 m1 hbt1 hm1_c => ?_⟩
                        obtain ⟨cut1, hobt⟩ := oneLit_after_bt_call hlen hw hconfl rfl hcl_pos
                          hlt_cl hbt_lt hbt1
                        sym =>
                          fsteps_nogrp
                          ftactic => exact hJbt (_, vs1, cut1) m1 ⟨hobt, hm1_c⟩
                    · ftactic =>
                        have hle_cl : h.cur_level.toNat ≤ clvlv.toNat := by
                          have hnot : ¬ clvlv.toNat < h.cur_level.toNat := by assumption
                          omega
                        obtain ⟨cut1, hobt⟩ := oneLit_after_bt_keep hlen hw hconfl hcl_pos hcl_le
                          hle_cl
                        exact hJbt (h, vs, cut1) m ⟨hobt, oneLitMem_repack_arena_level hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Learn
