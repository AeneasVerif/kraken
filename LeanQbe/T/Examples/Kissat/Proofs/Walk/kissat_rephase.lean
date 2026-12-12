/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_rephase
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.RephaseHelpers
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_rephase` (`Proofs.Walk.kissat_rephase`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Src.Walk
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Vivify

private structure RephaseIdxSt where
  k : BitVec 64
  vs : ArrVals

private theorem walk_rephase_fill_expr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h2 : FullHdr} {hp : BitVec 64}
    {ext2 : List (BitVec 64)} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {ph0 cv0 : BitVec 64} {immVal : Fin (2 ^ 64)} {J_tail : Cont []}
    (hph : ph0 = h2.phases) (hcv : cv0 = h2.cur_vars)
    (inv2 : RephaseInv F0 F_cur h0 h2 hp ext2 vs0 vs2)
    (hm2 : RephaseMem h2 hp ext2 vs2 R m2)
    (hJ_tail : ∀ (vs' : ArrVals) (m' : Mem 64),
      RephaseInv F0 F_cur h0 h2 hp ext2 vs0 vs' →
      RephaseMem h2 hp ext2 vs' R m' → J_tail () m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js_3 =>
          Blocks.cons
            (fun p_v =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                  args := (Arg.var p_v.fst, Arg.var cv0, ()) } fun pc =>
              Expr.jnz (Arg.var pc.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var ph0, Arg.var p_v.fst, ()) } fun pa =>
                 Expr.let_
                   { sig := [i32], code := OpCode.trunc 32 8,
                     args := (Arg.imm immVal, ()) } fun pv =>
                 Expr.store (t := i8) (Arg.var pv.fst) (Arg.var pa.fst)
                   (Expr.let_
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var p_v.fst, Arg.imm 1, ()) } fun nv =>
                    Expr.jump Js_3.fst (Arg.var nv.fst, ())))
                (Expr.jump J_tail ()))
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m2 := by
  have hm_arr := walk_rephase_enter_arr hm2
  clear hm2
  refine wp_while_state1 (α := RephaseIdxSt) RephaseIdxSt.k
    (fun st => h2.cur_vars.toNat - st.k.toNat)
    (fun st mL =>
      st.k.toNat ≤ h2.cur_vars.toNat ∧
      (∀ a, a ∉ walkRephaseArrs → st.vs a = vs2 a) ∧
      RephaseInv F0 F_cur h0 h2 hp ext2 vs0 st.vs ∧
      RephaseArrMem h2 hp ext2 vs2 st.vs R mL) ?_ ?_
  · intro _ hJ0
    sym =>
     fsteps_nogrp; ftactic =>
     exact hJ0 ⟨0#64, vs2⟩ m2 ⟨Nat.zero_le _, fun _ _ => rfl, inv2, hm_arr⟩
  · intro L ⟨v, vsL⟩ mL ⟨hv_le, hunL, invL, hmL⟩ ihL
    rw [Blocks.get_here]
    unfold RephaseArrMem at hmL
    have hv_mx := invL.bounds.dense.max_vars_lt; unfold dimacsBound at hv_mx
    have hcv_le := invL.bounds.dense.cur_vars_le
    have hph_len : vsL.phases.length = h2.max_vars.toNat := invL.lens .phases (by decide)
    rw [hph, hcv]
    sym =>
     fsteps_nogrp
     · ftactic =>
       rename_i m_next ph' hph_eq hph_len' hm_next
       have hv_lt : v.toNat < h2.cur_vars.toNat := by assumption
       have hv1 : (v + 1#64).toNat = v.toNat + 1 := bv64_add1_lt hv_lt (by omega)
       let vs' : ArrVals := { vsL with phases := ph' }
       have hm' : RephaseArrMem h2 hp ext2 vs2 vs' R m_next := by
         unfold RephaseArrMem FullHdr.At; exact by framecalc using hm_next
       have hun' : ∀ a, a ∉ walkRephaseArrs → vs' a = vs2 a := fun a ha => by
         have heq : vs' a = vsL a := by cases a <;> first | rfl | exact absurd (by decide) ha
         exact heq.trans (hunL a ha)
       have inv' := walkRephase_set_phases invL hph_len'
       exact ihL ⟨v + 1#64, vs'⟩ m_next (by dsimp only; rw [hv1]; omega)
         ⟨by dsimp only; rw [hv1]; omega, hun', inv', hm'⟩
     · ftactic =>
       exact hJ_tail vsL mL invL (walk_rephase_exit_arr (FullHdr.CfgEq.refl h2) hunL hmL)

private theorem walk_rephase_best_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h2 : FullHdr} {hp : BitVec 64}
    {ext2 : List (BitVec 64)} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {ph0 pb0 cv0 : BitVec 64} {J_tail : Cont []}
    (hph : ph0 = h2.phases) (hpb : pb0 = h2.phases_best) (hcv : cv0 = h2.cur_vars)
    (inv2 : RephaseInv F0 F_cur h0 h2 hp ext2 vs0 vs2)
    (hm2 : RephaseMem h2 hp ext2 vs2 R m2)
    (hJ_tail : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h'.cur_level = h2.cur_level → h'.phases = h2.phases → h'.cur_vars = h2.cur_vars →
      RephaseInv F0 F_cur h0 h' hp ext2 vs0 vs' →
      RephaseMem h' hp ext2 vs' R m' → J_tail () m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js_2 =>
          Blocks.cons
            (fun p_v =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                  args := (Arg.var p_v.fst, Arg.var cv0, ()) } fun pc =>
              Expr.jnz (Arg.var pc.fst)
                (Expr.group (sig := [[]])
                  (fun _Js =>
                    Blocks.cons
                      (fun (_ : Tup Val []) =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p_v.fst, Arg.imm 1, ()) } fun nv =>
                        Expr.jump Js_2.fst (Arg.var nv.fst, ()))
                      Blocks.nil)
                  (fun Js =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var pb0, Arg.var p_v.fst, ()) } fun p =>
                    Expr.load i8 (Arg.var p.fst) fun ld_3 =>
                    Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                      fun p =>
                    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_3, ()) }
                      fun p_16 =>
                    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p.fst, ()) }
                      fun p =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp .ne i32 .bool rfl,
                        args := (Arg.var p_16.fst, Arg.var p.fst, ()) } fun p =>
                    Expr.jnz (Arg.var p.fst)
                      (Expr.let_
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var ph0, Arg.var p_v.fst, ()) } fun p =>
                       Expr.let_
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var pb0, Arg.var p_v.fst, ()) } fun p_17 =>
                       Expr.load i8 (Arg.var p_17.fst) fun ld =>
                       Expr.store (t := i8) (Arg.var ld) (Arg.var p.fst) (Expr.jump Js.fst ()))
                      (Expr.jump Js.fst ())))
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var hp, Arg.imm 656, ()) } fun p =>
                 Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst) (Expr.jump J_tail ())))
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m2 := by
  have hm_arr := walk_rephase_enter_arr hm2
  clear hm2
  refine wp_while_state1 (α := RephaseIdxSt) RephaseIdxSt.k
    (fun st => h2.cur_vars.toNat - st.k.toNat)
    (fun st mL =>
      st.k.toNat ≤ h2.cur_vars.toNat ∧
      (∀ a, a ∉ walkRephaseArrs → st.vs a = vs2 a) ∧
      RephaseInv F0 F_cur h0 h2 hp ext2 vs0 st.vs ∧
      RephaseArrMem h2 hp ext2 vs2 st.vs R mL) ?_ ?_
  · intro _ hJ0
    sym =>
     fsteps_nogrp; ftactic =>
     exact hJ0 ⟨0#64, vs2⟩ m2 ⟨Nat.zero_le _, fun _ _ => rfl, inv2, hm_arr⟩
  · intro L ⟨v, vsL⟩ mL ⟨hv_le, hunL, invL, hmL⟩ ihL
    rw [Blocks.get_here]
    unfold RephaseArrMem at hmL
    have hv_mx := invL.bounds.dense.max_vars_lt; unfold dimacsBound at hv_mx
    have hcv_le := invL.bounds.dense.cur_vars_le
    have hpb_len : vsL.phases_best.length = h2.max_vars.toNat :=
      invL.lens .phases_best (by decide)
    have hph_len : vsL.phases.length = h2.max_vars.toNat := invL.lens .phases (by decide)
    rw [hph, hpb, hcv]
    sym =>
     fsteps_nogrp
     · ftactic =>
       have hv_lt : v.toNat < h2.cur_vars.toNat := by assumption
       have hv1 : (v + 1#64).toNat = v.toNat + 1 := bv64_add1_lt hv_lt (by omega)
       refine wp_join_group (ts := [])
         (fun _ m' => ∃ vs', (∀ a, a ∉ walkRephaseArrs → vs' a = vs2 a) ∧
           RephaseInv F0 F_cur h0 h2 hp ext2 vs0 vs' ∧ RephaseArrMem h2 hp ext2 vs2 vs' R m') ?_ ?_
       · intro _ ⟨⟩ m' ⟨vs', hun', inv', hm'⟩
         unfold RephaseArrMem at hm'
         sym =>
          fsteps_nogrp; ftactic =>
          exact ihL ⟨v + 1#64, vs'⟩ m' (by dsimp only; rw [hv1]; omega)
            ⟨by dsimp only; rw [hv1]; omega, hun', inv', hm'⟩
       · intro _ hJs
         sym =>
          fsteps_nogrp
          · ftactic =>
            rename_i m_next ph' hph_eq hph_len' hm_next
            let vs' : ArrVals := { vsL with phases := ph' }
            have hm' : RephaseArrMem h2 hp ext2 vs2 vs' R m_next := by
              unfold RephaseArrMem FullHdr.At; exact by framecalc using hm_next
            have hun' : ∀ a, a ∉ walkRephaseArrs → vs' a = vs2 a := fun a ha => by
              have heq : vs' a = vsL a := by cases a <;> first | rfl | exact absurd (by decide) ha
              exact heq.trans (hunL a ha)
            exact ⟨vs', hun', walkRephase_set_phases invL hph_len', hm'⟩
          · ftactic => exact ⟨vsL, hunL, invL, hmL⟩
     · ftactic =>
       rename_i m_post hm_post
       let h3 := h2.set_best_assigned 0#64
       have hcfg : h2.CfgEq h3 := by cases h2; rfl
       have h3_eq : h3 = rephaseHdr h0 h3.unassigned h3.trail_end h3.propagated h3.cur_level
           h3.unflushed h3.wlen h3.wusable h3.num_binary h3.heap_len h3.q_search_idx
           h3.q_search_stamp h3.q_first h3.q_last h3.target_assigned h3.best_assigned h3.oom
           h3.fuel h3.confl_type h3.confl_ref h3.confl_lit0 h3.confl_lit1 h3.search_ticks
           h3.arena_garbage h3.num_irred h3.conflicts h3.inconsistent h3.walk_cnt_stat h3.rephased
           h3.rephase_limit := by
         have hu := congrArg (·.set_best_assigned 0#64) invL.hdr_eq
         change h3 = _ at hu; rw [hu]; cases h2; cases h0; rfl
       have inv3 := walkRephase_set_hdr invL hcfg h3_eq
         (by cases h2; rfl) (by cases h2; rfl) (by cases h2; rfl) (by cases h2; rfl)
         (by cases h2; rfl) (by cases h2; rfl) (by cases h2; rfl) (by cases h2; rfl)
         (by cases h2; rfl) (by cases h2; rfl)
       have hm3_arr : RephaseArrMem h3 hp ext2 vs2 vsL R m_post := by
         unfold RephaseArrMem FullHdr.At
         rw [show h3.phases = h2.phases from by cases h2; rfl,
           show h3.phases_target = h2.phases_target from by cases h2; rfl,
           show h3.phases_best = h2.phases_best from by cases h2; rfl]
         exact by framecalc using hm_post
       have hm3 := walk_rephase_exit_arr hcfg hunL hm3_arr
       exact hJ_tail h3 vsL m_post (by cases h2; rfl) (by cases h2; rfl) (by cases h2; rfl)
         inv3 hm3

private theorem walk_rephase_tail_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hNlog : Γ.Has "kissat_nlogpown" kissatNlogpownSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hTo : Γ.Has "f64u_to_u64" f64uToU64Spec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h3 : FullHdr} {hp ph0 cv0 : BitVec 64}
    {ext3 : List (BitVec 64)} {vs0 vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hstable : h0.stable ≠ 0#64) (hcl0 : h3.cur_level = 0#64)
    (hph : ph0 = h3.phases) (hcv : cv0 = h3.cur_vars)
    (inv3 : RephaseInv F0 F_cur h0 h3 hp ext3 vs0 vs3)
    (hm3 : RephaseMem h3 hp ext3 vs3 R m3)
    (hQ : RephasePostQ F0 F_cur h0 hp vs0 R Q) :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 392, ()) }
        fun p_14 =>
       Expr.load i64 (Arg.var p_14.fst) fun pt =>
       Expr.group (sig := [[i64]])
         (fun Js_k =>
           Blocks.cons
             (fun p_15 =>
               Expr.let_
                 { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                   args := (Arg.var p_15.fst, Arg.var cv0, ()) } fun p_16 =>
               Expr.jnz (Arg.var p_16.fst)
                 (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var pt, Arg.var p_15.fst, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var ph0, Arg.var p_15.fst, ()) } fun p_17 =>
                  Expr.load i8 (Arg.var p_17.fst) fun ld =>
                  Expr.store (t := i8) (Arg.var ld) (Arg.var p.fst)
                    (Expr.let_
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p_15.fst, Arg.imm 1, ()) } fun p =>
                     Expr.jump Js_k.fst (Arg.var p.fst, ())))
                 (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var hp, Arg.imm 648, ()) } fun p_17 =>
                  Expr.store (t := i64) (Arg.imm 0) (Arg.var p_17.fst)
                    (Expr.let_
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var hp, Arg.imm 672, ()) } fun p_18 =>
                     Expr.load i64 (Arg.var p_18.fst) fun ld =>
                     @Expr.call Val Cont _ "kissat_nlogpown" [i64, i64] [i64]
                       (Arg.var ld, Arg.imm 3, PUnit.unit) (fun p_19 =>
                     @Expr.call Val Cont _ "f64u_mul" [i64, i64] [i64]
                       (Arg.imm 4652007308841189376, Arg.var p_19.fst, PUnit.unit) (fun p_20 =>
                     @Expr.call Val Cont _ "f64u_to_u64" [i64] [i64]
                       (Arg.var p_20.fst, PUnit.unit) (fun p_21 =>
                     Expr.let_
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var hp, Arg.imm 336, ()) } fun p_22 =>
                     Expr.load i64 (Arg.var p_22.fst) fun ld =>
                     Expr.let_
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var ld, Arg.var p_21.fst, ()) } fun p_23 =>
                     Expr.let_
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var hp, Arg.imm 664, ()) } fun p =>
                     Expr.store (t := i64) (Arg.var p_23.fst) (Arg.var p.fst) (Expr.ret ()))
                       .auto) .auto) .auto)))
             Blocks.nil)
         (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m3 := by
  have hm_arr := walk_rephase_enter_arr hm3
  clear hm3
  unfold RephaseArrMem at hm_arr
  sym =>
   fsteps_nogrp; ftactic =>
   refine wp_while_state1 (α := RephaseIdxSt) RephaseIdxSt.k
     (fun st => h3.cur_vars.toNat - st.k.toNat)
     (fun st mL =>
       st.k.toNat ≤ h3.cur_vars.toNat ∧
       (∀ a, a ∉ walkRephaseArrs → st.vs a = vs3 a) ∧
       RephaseInv F0 F_cur h0 h3 hp ext3 vs0 st.vs ∧
       RephaseArrMem h3 hp ext3 vs3 st.vs R mL) ?_ ?_
   · intro _ hJ0
     sym =>
      fsteps_nogrp; ftactic =>
      exact hJ0 ⟨0#64, vs3⟩ m3 ⟨Nat.zero_le _, fun _ _ => rfl, inv3, hm_arr⟩
   · intro L ⟨k, vsL⟩ mL ⟨hk_le, hunL, invL, hmL⟩ ihL
     rw [Blocks.get_here]
     unfold RephaseArrMem at hmL
     have hv_mx := invL.bounds.dense.max_vars_lt; unfold dimacsBound at hv_mx
     have hcv_le := invL.bounds.dense.cur_vars_le
     have hph_len : vsL.phases.length = h3.max_vars.toNat := invL.lens .phases (by decide)
     have hpt_len : vsL.phases_target.length = h3.max_vars.toNat :=
       invL.lens .phases_target (by decide)
     rw [hph, hcv]
     sym =>
      fsteps_nogrp
      · ftactic =>
        rename_i m_next pt' hpt_eq hpt_len' hm_next
        have hk_lt : k.toNat < h3.cur_vars.toNat := by assumption
        have hk1 : (k + 1#64).toNat = k.toNat + 1 := bv64_add1_lt hk_lt (by omega)
        let vs' : ArrVals := { vsL with phases_target := pt' }
        have hm' : RephaseArrMem h3 hp ext3 vs3 vs' R m_next := by
          unfold RephaseArrMem FullHdr.At; exact by framecalc using hm_next
        have hun' : ∀ a, a ∉ walkRephaseArrs → vs' a = vs3 a := fun a ha => by
          have heq : vs' a = vsL a := by cases a <;> first | rfl | exact absurd (by decide) ha
          exact heq.trans (hunL a ha)
        exact ihL ⟨k + 1#64, vs'⟩ m_next (by dsimp only; rw [hk1]; omega)
          ⟨by dsimp only; rw [hk1]; omega, hun', walkRephase_set_phases_target invL hpt_len', hm'⟩
      · ftactic =>
        refine walkRephase_call_nlogpown hNlog fun _ => ?_
        refine walkRephase_call_f64mul hMul fun _ => ?_
        refine walkRephase_call_f64tou64 hTo fun scaled => ?_
        rename_i m_ta hm_ta
        sym =>
         fsteps_nogrp; ftactic =>
         rename_i m_end hm_end
         let h4 := (h3.set_target_assigned 0#64).set_rephase_limit (h3.conflicts + scaled)
         have hcfg : h3.CfgEq h4 := by cases h3; rfl
         have h4_eq : h4 = rephaseHdr h0 h4.unassigned h4.trail_end h4.propagated h4.cur_level
             h4.unflushed h4.wlen h4.wusable h4.num_binary h4.heap_len h4.q_search_idx
             h4.q_search_stamp h4.q_first h4.q_last h4.target_assigned h4.best_assigned h4.oom
             h4.fuel h4.confl_type h4.confl_ref h4.confl_lit0 h4.confl_lit1 h4.search_ticks
             h4.arena_garbage h4.num_irred h4.conflicts h4.inconsistent h4.walk_cnt_stat
             h4.rephased h4.rephase_limit := by
           have hu := congrArg (fun x =>
             (x.set_target_assigned 0#64).set_rephase_limit (h3.conflicts + scaled)) invL.hdr_eq
           change h4 = _ at hu; rw [hu]; cases h3; cases h0; rfl
         have inv4 := walkRephase_set_hdr invL hcfg h4_eq
           (by cases h3; rfl) (by cases h3; rfl) (by cases h3; rfl) (by cases h3; rfl)
           (by cases h3; rfl) (by cases h3; rfl) (by cases h3; rfl) (by cases h3; rfl)
           (by cases h3; rfl) (by cases h3; rfl)
         have hm4_arr : RephaseArrMem h4 hp ext3 vs3 vsL R m_end := by
           unfold RephaseArrMem FullHdr.At
           rw [show h4.phases = h3.phases from by cases h3; rfl,
             show h4.phases_target = h3.phases_target from by cases h3; rfl,
             show h4.phases_best = h3.phases_best from by cases h3; rfl]
           exact by framecalc using hm_end
         have hm4 := walk_rephase_exit_arr hcfg hunL hm4_arr
         exact walkRephase_apply_ret inv4 hm4 (fun _ => by cases h3; exact hcl0)
           (fun hne => absurd (by cases h3; exact hcl0) hne) hQ

public theorem kissat_rephase_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" (backtrackArrSetSpec walkArrs))
    (hFlush : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec)
    (hWalk : Γ.Has "kissat_walk" walkSpec)
    (hNlog : Γ.Has "kissat_nlogpown" kissatNlogpownSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hTo : Γ.Has "f64u_to_u64" f64uToU64Spec) :
    ∀ a m Q X, rephaseSpec a m Q X → Func.wp Γ kissat_rephase_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h0, F0, F_cur, ext0, vs0, R, hg0, hb0, hdel0, hlen0, hcw0, hwat0, hlm0,
    hnd0, hdm0, hm0, hQ⟩
  unfold Func.wp kissat_rephase_body
  sym =>
   fsteps_nogrp
   · ftactic =>
     have hst0 : h0.stable = 0#64 := by bv_omega
     rename_i m_ret hm_ret
     exact walkRephase_ret_unstable hg0 hb0 hlen0 hcw0 hwat0 hlm0 hnd0 hst0 hm_ret hQ
   · ftactic =>
     have hst_ne : h0.stable ≠ 0#64 := by assumption
     have inv0 := walkRephaseInv_of_init hg0 hb0 hdel0 hlen0 hcw0 hwat0 hlm0 hnd0
     refine wp_join_group (ts := [])
       (fun _ m' => ∃ h1 vs1, h1.cur_level = 0#64 ∧
         RephaseInv F0 F_cur h0 h1 hp ext0 vs0 vs1 ∧ RephaseMem h1 hp ext0 vs1 R m') ?_ ?_
     · intro _ ⟨⟩ m1_b ⟨h1_b, vs1_b, h1_cl0_b, inv1_b, hm1_b⟩
       rw [Blocks.get_here]
       clear hm0
       have hdm1_b : h1_b.dense_mode = 0#64 := (walkRephaseInv_fields inv1_b hdm0).2.2.2.2
       refine walkRephase_call_flushTrail hFlush (hp := hp) rfl inv1_b hdm1_b h1_cl0_b hm1_b
         fun _ h1 ext1 vs1 m1 h1_cl0 inv1 hm1 => ?_
       clear hm1_b
       unfold RephaseMem at hm1
       have hdm1 : h1.dense_mode = 0#64 := (walkRephaseInv_fields inv1 hdm0).2.2.2.2
       sym =>
        fsteps_nogrp; ftactic =>
        rename_i m2 hm2_pre
        let h2 := h1.set_rephased (h1.rephased + 1#64)
        have hcfg12 : h1.CfgEq h2 := by cases h1; rfl
        have h2_eq : h2 = rephaseHdr h0 h2.unassigned h2.trail_end h2.propagated h2.cur_level
            h2.unflushed h2.wlen h2.wusable h2.num_binary h2.heap_len h2.q_search_idx
            h2.q_search_stamp h2.q_first h2.q_last h2.target_assigned h2.best_assigned h2.oom
            h2.fuel h2.confl_type h2.confl_ref h2.confl_lit0 h2.confl_lit1 h2.search_ticks
            h2.arena_garbage h2.num_irred h2.conflicts h2.inconsistent h2.walk_cnt_stat h2.rephased
            h2.rephase_limit := by
          have hu := congrArg (·.set_rephased (h1.rephased + 1#64)) inv1.hdr_eq
          change h2 = _ at hu; rw [hu]; cases h1; cases h0; rfl
        have inv2 := walkRephase_set_hdr inv1 hcfg12 h2_eq
          (by cases h1; rfl) (by cases h1; rfl) (by cases h1; rfl) (by cases h1; rfl)
          (by cases h1; rfl) (by cases h1; rfl) (by cases h1; rfl) (by cases h1; rfl)
          (by cases h1; rfl) (by cases h1; rfl)
        have h2_cl0 : h2.cur_level = 0#64 := by cases h1; exact h1_cl0
        have hdm2 : h2.dense_mode = 0#64 := by cases h1; exact hdm1
        have hm2 : RephaseMem h2 hp ext1 vs1 R m2 := by
          unfold RephaseMem; rw [← ArrSet.congr_hdr hcfg12]; exact by framecalc using hm2_pre
        have hph_ptr : h1.phases = h2.phases := by cases h1; rfl
        have hpb_ptr : h1.phases_best = h2.phases_best := by cases h1; rfl
        have hcv_ptr : h1.cur_vars = h2.cur_vars := by cases h1; rfl
        let TailPost : Mem 64 → Prop := fun m' =>
          ∃ (h3 : FullHdr) (ext3 : List (BitVec 64)) (vs3 : ArrVals),
            h3.phases = h1.phases ∧ h3.cur_vars = h1.cur_vars ∧ h3.cur_level = 0#64 ∧
            RephaseInv F0 F_cur h0 h3 hp ext3 vs0 vs3 ∧ RephaseMem h3 hp ext3 vs3 R m'
        refine wp_join_group (ts := []) (fun _ m' => TailPost m') ?_ ?_
        · intro _ ⟨⟩ m3 ⟨h3, ext3, vs3, hph3, hcv3, h3_cl0, inv3, hm3⟩
          rw [Blocks.get_here]
          exact walk_rephase_tail_wp hNlog hMul hTo hst_ne h3_cl0 hph3.symm hcv3.symm inv3 hm3 hQ
        · intro J_tail hJ_tail
          refine wp_join_group (ts := []) (fun _ m' => RephaseMem h2 hp ext1 vs1 R m') ?_ ?_
          · intro _ ⟨⟩ m' hm'
            exact walk_rephase_best_wp hph_ptr hpb_ptr hcv_ptr inv2 hm'
              fun h3 vs3 m3 hcl3 hph32 hcv32 inv3 hm3 =>
                hJ_tail () m3 ⟨h3, ext1, vs3, hph32.trans hph_ptr.symm,
                  hcv32.trans hcv_ptr.symm, hcl3.trans h2_cl0, inv3, hm3⟩
          · intro J_best hJ_best
            sym =>
             fsteps_nogrp
             · ftactic => exact hm2
             · ftactic => exact hm2
             · ftactic =>
               refine wp_join_group (ts := []) (fun _ m' => TailPost m') ?_ ?_
               · intro _ ⟨⟩ m' h
                 rw [Blocks.get_here]
                 sym => fsteps_nogrp
               · intro D1 hD1
                 refine wp_join_group (ts := [])
                   (fun _ m' => RephaseMem h2 hp ext1 vs1 R m') ?_ ?_
                 · intro _ ⟨⟩ m' hm'
                   rw [Blocks.get_here]
                   exact walkRephase_call_walk hWalk rfl inv2 hdm2 h2_cl0 hm'
                     fun h3 ext3 vs3 m3 hcl3 hph32 hcv32 inv3 hm3 => by
                       sym =>
                        fsteps_nogrp; ftactic =>
                        exact ⟨h3, ext3, vs3, hph32.trans hph_ptr.symm,
                          hcv32.trans hcv_ptr.symm, hcl3.trans h2_cl0, inv3, hm3⟩
                 · intro J_walk hJ_walk
                   sym =>
                    fsteps_nogrp
                    · ftactic => exact hm2
                    · ftactic => exact hm2
                    · ftactic =>
                      refine wp_join_group (ts := []) (fun _ m' => TailPost m') ?_ ?_
                      · intro _ ⟨⟩ m' h
                        rw [Blocks.get_here]
                        sym => fsteps_nogrp
                      · intro D2 hD2
                        sym =>
                         fsteps_nogrp
                         · ftactic =>
                           exact walk_rephase_fill_expr_wp (immVal := ⟨255, by decide⟩)
                             hph_ptr hcv_ptr inv2 hm2 fun vs' m' inv' hm' =>
                               hD2 () m' ⟨h2, ext1, vs', hph_ptr.symm, hcv_ptr.symm,
                                 h2_cl0, inv', hm'⟩
                         · ftactic =>
                           exact walk_rephase_fill_expr_wp (immVal := ⟨1, by decide⟩)
                             hph_ptr hcv_ptr inv2 hm2 fun vs' m' inv' hm' =>
                               hD2 () m' ⟨h2, ext1, vs', hph_ptr.symm, hcv_ptr.symm,
                                 h2_cl0, inv', hm'⟩
     · intro J_main hJ_main
       sym =>
        fsteps_nogrp
        · ftactic =>
          exact walkRephase_call_backtrack0 hBt rfl inv0 hdm0 hm0 fun h1 vs1 m1 hcl1 inv1 hm1 => by
            sym => fsteps_nogrp; ftactic => exact ⟨h1, vs1, hcl1, inv1, hm1⟩
        · ftactic =>
          have hcl0 : h0.cur_level = 0#64 := by bv_omega
          exact ⟨h0, vs0, hcl0, inv0, hm0⟩
