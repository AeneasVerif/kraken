/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_warmup
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.WarmupHelpers
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_warmup` (`Proofs.Walk.kissat_warmup`)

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
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Decide
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Src.Walk

private structure WarmupLoopSt where
  h : FullHdr
  ext : List (BitVec 64)
  vs : ArrVals
  steps : BitVec 64

@[reducible] private def WarmupLoopSt.proj (st : WarmupLoopSt) : Tup Val [i64] :=
  (st.steps, ())

private structure WarmupPropSt where
  h : FullHdr
  ext : List (BitVec 64)
  vs : ArrVals

@[reducible] private def WarmupPropSt.proj (_ : WarmupPropSt) : Tup Val [] :=
  ()

private structure WarmupBrkSt where
  h : FullHdr
  ext : List (BitVec 64)
  vs : ArrVals
  steps : BitVec 64

@[reducible] private def WarmupBrkSt.proj (bst : WarmupBrkSt) : Tup Val [i64] :=
  (bst.steps, ())

private def WarmupBrkPost (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 : FullHdr)
    (hp : BitVec 64) (vs0 : ArrVals) (R : Mem 64 → Prop) (bst : WarmupBrkSt) (m : Mem 64) :
    Prop :=
  WarmupInv F0 F_cur h0 bst.h hp bst.ext vs0 bst.vs ∧ WarmupMem bst.h hp bst.ext bst.vs R m

private def WarmupPropBrkPost (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 : FullHdr)
    (hp : BitVec 64) (vs0 : ArrVals) (R : Mem 64 → Prop) : Post [] :=
  fun _ m =>
    ∃ h ext vs, h.cur_vars = h0.cur_vars ∧
      WarmupInv F0 F_cur h0 h hp ext vs0 vs ∧ WarmupMem h hp ext vs R m

private def WarmupLoopInv (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 : FullHdr)
    (hp : BitVec 64) (vs0 : ArrVals) (R : Mem 64 → Prop) (st : WarmupLoopSt) (m : Mem 64) :
    Prop :=
  st.steps.toNat ≤ h0.cur_vars.toNat ∧ st.h.dense_mode = 0#64 ∧
  WarmupInv F0 F_cur h0 st.h hp st.ext vs0 st.vs ∧ WarmupMem st.h hp st.ext st.vs R m

private theorem walk_warmup_after_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hBt : Γ.Has "kissat_backtrack" (backtrackArrSetSpec walkWarmupArrs))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {hp : BitVec 64}
    {vs0 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcl0 : h0.cur_level = 0#64) (hdm0 : h0.dense_mode = 0#64)
    {bst : WarmupBrkSt} (hBrk : WarmupBrkPost F0 F_cur h0 hp vs0 R bst m)
    (hQ : ∀ (unass' te' prop' unfl' wlen' wu' hl' qsi' qss' qf' ql' ta' ba' oom'
        fuel' : BitVec 64)
      (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      let h' := warmupHdr h0 unass' te' prop' unfl' wlen' wu' hl' qsi' qss' qf' ql' ta' ba'
        oom' fuel'
      M6Geom hp ext' → WalkHdrBounds h' → ArrLensOk h' walkWarmupArrs vs' →
      (∀ a, a ∉ walkWarmupArrs → vs' a = vs0 a) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      CoreWitnessInv F0 F_cur h' vs' →
      DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena →
      h'.fuel.toNat ≤ h0.fuel.toNat →
      (h'.cur_level ≠ 0#64 → vs'.frame_dec = vs0.frame_dec) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
        ArrSet h' walkWarmupArrs vs' ⋆ R) m' →
      Q () m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 520, ()) }
        fun p_24 =>
       Expr.store (t := i64) (Arg.imm 1) (Arg.var p_24.fst)
         (@Expr.call Val Cont [] "kissat_backtrack" [i64, i64] []
           (Arg.var hp, Arg.imm 0, PUnit.unit) (fun _ =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 520, ()) }
            fun p_26 =>
           Expr.store (t := i64) (Arg.var h0.probing) (Arg.var p_26.fst)
             (Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var hp, Arg.imm 600, ()) } fun p =>
              Expr.store (t := i64) (Arg.var h0.search_ticks) (Arg.var p.fst)
                (Expr.ret PUnit.unit))) .auto)) m := by
  obtain ⟨invB, hmB⟩ := hBrk
  let hB := bst.h; let extB := bst.ext; let vsB := bst.vs
  unfold WarmupMem at hmB
  sym =>
   fsteps_nogrp; ftactic =>
   rename_i m1 hm1
   have hdmB : hB.dense_mode = 0#64 := (walkWarmupInv_fields invB hdm0).2.2.2.2
   have inv_pb := walkWarmup_set_probing (pb' := 1#64) invB
   have hm_pb := walkWarmup_mem_set_probing hm1
   have hdm_pb : (hB.set_probing 1#64).dense_mode = 0#64 := by
     rw [show (hB.set_probing 1#64).dense_mode = hB.dense_mode from by cases hB; rfl]
     exact hdmB
   refine walkWarmup_call_backtrack0 hBt rfl inv_pb hdm_pb hm_pb
     fun h2 vs2 m2 hcl2 inv2 hm2 => ?_
   unfold WarmupMem at hm2
   dsimp only [Arg.val, Prod.fst] at inv2 hm2 ⊢
   sym =>
    fsteps_nogrp; ftactic =>
    rename_i hm3
    exact walkWarmupInv_apply_ret inv2 hcl2 hcl0 hm3 hQ

private def walkWarmupPropGroupExpr {rs : List Ty} (hp : BitVec 64)
    (B_prop : Cont []) : Expr Val Cont rs :=
  Expr.group (sig := [[]])
    (fun Js_4 =>
      Blocks.cons
        (fun (_ : Tup Val []) =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var hp, Arg.imm 152, ()) } fun p_48 =>
          Expr.load i64 (Arg.var p_48.fst) fun ld =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var hp, Arg.imm 144, ()) } fun p_49 =>
          Expr.load i64 (Arg.var p_49.fst) fun ld_8 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
              args := (Arg.var ld, Arg.var ld_8, ()) } fun p_50 =>
          Expr.jnz (Arg.var p_50.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 760, ()) } fun p_51 =>
             Expr.load i64 (Arg.var p_51.fst) fun ld =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                 args := (Arg.var ld, Arg.imm 0, ()) } fun p_52 =>
             Expr.jnz (Arg.var p_52.fst)
               (Expr.let_
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var hp, Arg.imm 168, ()) } fun p_53 =>
                Expr.load i64 (Arg.var p_53.fst) fun ld =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
                    args := (Arg.var ld, Arg.imm 0, ()) } fun p_54 =>
                Expr.jnz (Arg.var p_54.fst)
                  (@Expr.call Val Cont _ "kissat_propagate_beyond_conflicts" [i64] [i64]
                    (Arg.var hp, PUnit.unit) (fun pr =>
                   Expr.let_
                     { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                       args := (Arg.var pr.fst, Arg.imm 2, ()) } fun p =>
                   Expr.jnz (Arg.var p.fst) (Expr.jump B_prop PUnit.unit)
                     (Expr.jump Js_4.fst PUnit.unit)) .auto)
                  (Expr.jump B_prop PUnit.unit))
               (Expr.jump B_prop PUnit.unit))
            (Expr.jump B_prop PUnit.unit))
        Blocks.nil)
    (fun Js_4 => Expr.jump Js_4.fst PUnit.unit)

private theorem walk_warmup_prop_loop_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hProp : Γ.Has "kissat_propagate_beyond_conflicts" walkPropBeyondSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h2 : FullHdr} {hp : BitVec 64}
    {ext2 : List (BitVec 64)} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {B_prop : Cont []}
    (hcv2 : h2.cur_vars = h0.cur_vars) (hdm0 : h0.dense_mode = 0#64)
    (inv2 : WarmupInv F0 F_cur h0 h2 hp ext2 vs0 vs2)
    (hm2 : WarmupMem h2 hp ext2 vs2 R m2)
    (hB_prop : ∀ m', WarmupPropBrkPost F0 F_cur h0 hp vs0 R () m' → B_prop () m') :
    wp Γ Q X (walkWarmupPropGroupExpr hp B_prop) m2 := by
  unfold walkWarmupPropGroupExpr
  refine wp_while_state0 (α := WarmupPropSt)
    (fun st => if st.h.propagated.toNat < st.h.trail_end.toNat then 1 else 0)
    (fun st m => st.h.cur_vars = h0.cur_vars ∧
      WarmupInv F0 F_cur h0 st.h hp st.ext vs0 st.vs ∧ WarmupMem st.h hp st.ext st.vs R m)
    (fun L hL => hL ⟨h2, ext2, vs2⟩ m2 ⟨hcv2, inv2, hm2⟩) ?_
  · intro L ⟨h, ext, vs⟩ m ⟨hcv, inv, hm⟩ hL
    simp only [Blocks.get]
    unfold WarmupMem at hm
    sym =>
     fsteps_nogrp
     · ftactic =>
       have hdm : h.dense_mode = 0#64 := (walkWarmupInv_fields inv hdm0).2.2.2.2
       refine walkWarmup_call_prop_beyond hProp rfl inv hdm hm
         fun r h' ext' vs' m' hr hpr inv' hm' => ?_
       have hcv' : h'.cur_vars = h0.cur_vars := (walkWarmupInv_fields inv' hdm0).2.1
       sym =>
        fsteps_nogrp
        · ftactic => exact ⟨h', ext', vs', hcv', inv', hm'⟩
        · ftactic =>
          rcases hr with rfl | rfl
          · have hpe := hpr rfl
            have hm_dec : (if h'.propagated.toNat < h'.trail_end.toNat then 1 else 0) <
                (if h.propagated.toNat < h.trail_end.toNat then 1 else 0) := by
              rw [hpe]; split <;> omega
            exact hL ⟨h', ext', vs'⟩ m' hm_dec ⟨hcv', inv', hm'⟩
          · contradiction
     · ftactic => exact ⟨h, ext, vs, hcv, inv, hm⟩
     · ftactic => exact ⟨h, ext, vs, hcv, inv, hm⟩
     · ftactic => exact ⟨h, ext, vs, hcv, inv, hm⟩

private theorem walk_warmup_assign_and_prop_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hAssign : Γ.Has "kissat_assign" (assignArrSetSpec walkWarmupArrs))
    (hProp : Γ.Has "kissat_propagate_beyond_conflicts" walkPropBeyondSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h1 : FullHdr} {hp chosen steps : BitVec 64}
    {lit : BitVec 32} {extL : List (BitVec 64)} {vs0 vs1 : ArrVals} {R : Mem 64 → Prop}
    {m1 : Mem 64} {B_out : Cont [i64]} {L_out : Cont [i64]}
    (hsteps_lt : steps.toNat < h0.cur_vars.toNat) (hdm0 : h0.dense_mode = 0#64)
    (hchosen : chosen.toNat < h1.cur_vars.toNat)
    (hval0 : vs1.values[2 * chosen.toNat]?.getD 0#8 = 0#8)
    (hlit_cases : lit.toNat = 2 * chosen.toNat ∨ lit.toNat = 2 * chosen.toNat + 1)
    (inv1 : WarmupInv F0 F_cur h0 h1 hp extL vs0 vs1)
    (hm1 : WarmupMem h1 hp extL vs1 R m1)
    (hL : ∀ (st : WarmupLoopSt) (m' : Mem 64),
      h0.cur_vars.toNat - st.steps.toNat < h0.cur_vars.toNat - steps.toNat →
      WarmupLoopInv F0 F_cur h0 hp vs0 R st m' →
      L_out (st.steps, ()) m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 160, ()) }
        fun p_36 =>
       Expr.load i64 (Arg.var p_36.fst) fun ld =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 1, ()) }
         fun nlvl =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
           args := (Arg.var nlvl.fst, Arg.var h0.max_vars, ()) } fun p_38 =>
       Expr.jnz (Arg.var p_38.fst) (Expr.jump B_out (Arg.var steps, PUnit.unit))
         (Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var nlvl.fst, Arg.imm 4, ()) }
           fun p_39 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var h0.frame_trail, Arg.var p_39.fst, ()) } fun p_40 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 144, ()) }
            fun p_41 =>
          Expr.load i64 (Arg.var p_41.fst) fun ld_te =>
          Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var ld_te, ()) }
            fun p_42 =>
          Expr.store (t := i32) (Arg.var p_42.fst) (Arg.var p_40.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var nlvl.fst, Arg.imm 4, ()) } fun p_43 =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var h0.frame_dec, Arg.var p_43.fst, ()) } fun p_44 =>
             Expr.store (t := i32) (Arg.var lit) (Arg.var p_44.fst)
               (Expr.let_
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var hp, Arg.imm 160, ()) } fun p_45 =>
                Expr.store (t := i64) (Arg.var nlvl.fst) (Arg.var p_45.fst)
                  (@Expr.call Val Cont _ "kissat_assign" [i64, i32, i32] []
                    (Arg.var hp, Arg.var lit, Arg.imm 4294967295, PUnit.unit) (fun _ =>
                    Expr.group (sig := [[]])
                      (fun _Js =>
                        Blocks.cons
                          (fun (_ : Tup Val []) =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var steps, Arg.imm 1, ()) } fun ns =>
                            Expr.jump L_out (Arg.var ns.fst, ()))
                          Blocks.nil)
                      (fun Js => walkWarmupPropGroupExpr hp Js.fst)) .auto))))) m1 := by
  obtain ⟨hcfg10, hcv1, hmx1, hal1, _⟩ := walkWarmupInv_fields inv1 hdm0
  have hph_ptr : h1.phases = h0.phases := congrArg FullHdrCfg.phases hcfg10.symm
  have hpt_ptr : h1.phases_target = h0.phases_target :=
    congrArg FullHdrCfg.phases_target hcfg10.symm
  have hftrl_ptr : h1.frame_trail = h0.frame_trail := congrArg FullHdrCfg.frame_trail hcfg10.symm
  have hfdec_ptr : h1.frame_dec = h0.frame_dec := congrArg FullHdrCfg.frame_dec hcfg10.symm
  have hmx0 := inv1.bounds.dense.max_vars_lt; unfold dimacsBound at hmx0
  have hcv_le1 := inv1.bounds.dense.cur_vars_le
  have hlit_lt : lit.toNat < 2 * h1.cur_vars.toNat := by
    rcases hlit_cases with h | h <;> rw [h] <;> omega
  have hval_lit : vs1.values[lit.toNat]?.getD 0#8 = 0#8 := by
    rcases hlit_cases with he | ho
    · rw [he]; exact hval0
    · rw [ho]; exact walk_vals_opp_zero_of_core inv1.core hchosen hval0
  obtain ⟨hnl_eq, hnl_le, hte_lt, hbd', hcfg_a, hlen', hcw'⟩ :=
    walk_decide_assign inv1.bounds inv1.lens inv1.core hlit_lt hval_lit
  have hnl_cmp : ¬ ((h1.cur_level + 1#64).toNat > h0.max_vars.toNat) := by rw [← hmx1]; omega
  have hft_len : vs1.frame_trail.length = h1.max_vars.toNat + 1 :=
    inv1.lens .frame_trail (by decide)
  have hfd_len : vs1.frame_dec.length = h1.max_vars.toNat + 1 :=
    inv1.lens .frame_dec (by decide)
  have hft_lt : (h1.cur_level + 1#64).toNat < vs1.frame_trail.length := by
    rw [hft_len]; exact Nat.lt_succ_of_le hnl_le
  have hfd_lt : (h1.cur_level + 1#64).toNat < vs1.frame_dec.length := by
    rw [hfd_len]; exact Nat.lt_succ_of_le hnl_le
  have hm_dec := walk_warmup_enter_dec hm1
  clear hm1
  unfold WarmupDecMem at hm_dec
  rw [hph_ptr, hpt_ptr, hftrl_ptr, hfdec_ptr] at hm_dec
  sym =>
   fsteps_nogrp; ftactic =>
   rename_i _ ft' hft_eq _ _ _ fd' hfd_eq _ _ m_dec hm_dec_post
   let nlvl := h1.cur_level + 1#64
   let h1_cur := h1.set_cur_level nlvl
   let vs1_dec : ArrVals :=
     { vs1 with
       frame_trail := vs1.frame_trail.set nlvl.toNat (h1.trail_end.setWidth 32)
       frame_dec := vs1.frame_dec.set nlvl.toNat lit }
   have hm_dec_mem : WarmupDecMem h1_cur hp extL vs1 vs1_dec R m_dec := by
     unfold WarmupDecMem FullHdr.At
     rw [show h1_cur.phases = h0.phases from by cases h1; exact hph_ptr,
       show h1_cur.phases_target = h0.phases_target from by cases h1; exact hpt_ptr,
       show h1_cur.frame_trail = h0.frame_trail from by cases h1; exact hftrl_ptr,
       show h1_cur.frame_dec = h0.frame_dec from by cases h1; exact hfdec_ptr]
     rw [hft_eq, hfd_eq] at hm_dec_post
     rw [← hnl_eq] at hm_dec_post
     exact by framecalc using hm_dec_post
   have hcfg_1c : h1.CfgEq h1_cur := by cases h1; rfl
   have hun_dec : ∀ a, a ∉ walkWarmupDecArrs → vs1_dec a = vs1 a := fun a ha => by
     cases a <;> first | rfl | exact absurd (by decide) ha
   have hm_pre_a := walk_warmup_exit_dec hcfg_1c hun_dec hm_dec_mem
   have hbd1_dec : WalkHdrBounds h1_cur :=
     walkHdrBounds_of_cfgEq hcfg_1c inv1.bounds (by cases h1; rfl) (by cases h1; rfl)
       (by cases h1; rfl) (by cases h1; rfl) (by cases h1; rfl)
   have hlen1_dec : ArrLensOk h1_cur walkWarmupArrs vs1_dec := fun a ha => by
     have hl := arrLensOk_congr_hdr hcfg_1c inv1.lens a ha
     cases a <;> first | exact absurd (by decide) ha | exact hl |
       (dsimp only [vs1_dec, ArrVals.get, ArrayFieldTag.elemTy, Val];
         rw [List.length_set]; exact hl)
   have hun1_dec : ∀ a, a ∉ walkWarmupArrs → vs1_dec a = vs0 a :=
     walk_unowned_trans inv1.unowned (walk_unowned_mono walkWarmupDecArrs_sub hun_dec)
   have hgu1_dec : vs1_dec.glue_used[23]? = vs0.glue_used[23]? :=
     (congrArg (·[23]?) (hun_dec .glue_used (by decide))).trans inv1.gu23
   have hcur_hdr : h1_cur = (((((warmupHdr h0 h1_cur.unassigned h1_cur.trail_end
       h1_cur.propagated h1_cur.unflushed h1_cur.wlen h1_cur.wusable h1_cur.heap_len
       h1_cur.q_search_idx h1_cur.q_search_stamp h1_cur.q_first h1_cur.q_last
       h1_cur.target_assigned h1_cur.best_assigned h1_cur.oom h1_cur.fuel).set_cur_level
       h1_cur.cur_level).set_probing h1_cur.probing).set_search_ticks
       h1_cur.search_ticks)) := by
     have h_u := congrArg (·.set_cur_level nlvl) inv1.hdr_eq
     change h1_cur = _ at h_u; rw [h_u]; cases h1; cases h0; rfl
   have hte_cur_lt : h1_cur.trail_end.toNat < h1_cur.max_vars.toNat := by
     have : h1_cur.trail_end = h1.trail_end := by cases h1; rfl
     have hmx_c : h1_cur.max_vars = h1.max_vars := by cases h1; rfl
     rw [this, hmx_c]; exact Nat.lt_of_lt_of_le hte_lt hcv_le1
   have hlit_cur : lit.toNat < 2 * h1_cur.cur_vars.toNat := by
     have : h1_cur.cur_vars = h1.cur_vars := by cases h1; rfl
     rw [this]; exact hlit_lt
   have hval_cur : vs1_dec.values[lit.toNat]?.getD 0#8 = 0#8 := hval_lit
   have hnd1_cur : ArenaVarsNodup h1_cur.arena_len.toNat vs1_dec.arena := by
     have har : h1_cur.arena_len = h1.arena_len := by cases h1; rfl
     rw [har]; exact inv1.nodup
   have hdel1_cur : h1_cur.delayed_cap.toNat < dimacsBound := by
     have : h1_cur.delayed_cap = h1.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg_1c
     rw [this]; exact inv1.del_lt
   have hfu1_cur : h1_cur.fuel.toNat ≤ h0.fuel.toNat := by
     have : h1_cur.fuel = h1.fuel := by cases h1; rfl
     rw [this]; exact inv1.fuel_le
   have hwat1_cur : DenseWatchLargeOk h1_cur vs1_dec :=
     denseWatchLargeOk_congr inv1.wlok (by cases h1; rfl) (by cases h1; rfl)
       (by cases h1; rfl) (by cases h1; rfl) rfl rfl rfl
   have hcur_nz : BitVec.ofNat 32 h1_cur.cur_level.toNat ≠ 0#32 := by
     have hlv : h1_cur.cur_level = nlvl := by cases h1; rfl
     rw [hlv, hnl_eq]
     intro h0_bv
     have h0_nat := congrArg BitVec.toNat h0_bv
     simp only [BitVec.toNat_ofNat] at h0_nat
     rw [Nat.mod_eq_of_lt (by omega)] at h0_nat
     omega
   refine walkWarmup_call_assign hAssign rfl hbd1_dec hlen1_dec hun1_dec hgu1_dec hnd1_cur
     hwat1_cur inv1.perm hfu1_cur inv1.geom hdel1_cur hcur_hdr hlit_cur hval_cur hcur_nz hte_cur_lt
     hbd' hlen' hcw' hm_pre_a rfl fun h2 vs2 m2 hcv2 inv2 hm2 => ?_
   have hcv2_0 : h2.cur_vars = h0.cur_vars := hcv2.trans (by cases h1; exact hcv1)
   refine wp_join_group (ts := []) (fun _ m' =>
       ∃ h ext vs, h.cur_vars = h0.cur_vars ∧
         WarmupInv F0 F_cur h0 h hp ext vs0 vs ∧ WarmupMem h hp ext vs R m') ?_ ?_
   · intro _ ⟨⟩ m' ⟨h3, ext3, vs3, hcv3, inv3, hm3⟩
     sym =>
      fsteps_nogrp; ftactic =>
      have hsteps1 : (steps + 1#64).toNat = steps.toNat + 1 :=
        bv64_add1_lt hsteps_lt (by rw [← hcv1]; omega)
      have hsteps1_le : (steps + 1#64).toNat ≤ h0.cur_vars.toNat := by omega
      have hdm3 : h3.dense_mode = 0#64 := (walkWarmupInv_fields inv3 hdm0).2.2.2.2
      exact cont_of_eq (proj := WarmupLoopSt.proj) ⟨h3, ext3, vs3, steps + 1#64⟩ rfl
        (hL _ m' (by rw [hsteps1]; omega) ⟨hsteps1_le, hdm3, inv3, hm3⟩)
   · intro B_prop hB_prop
     exact walk_warmup_prop_loop_wp hProp hcv2_0 hdm0 inv2 hm2
       (fun m' hm' => hB_prop () m' hm')

private theorem walk_warmup_dec_step_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hAssign : Γ.Has "kissat_assign" (assignArrSetSpec walkWarmupArrs))
    (hProp : Γ.Has "kissat_propagate_beyond_conflicts" walkPropBeyondSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h1 : FullHdr} {hp chosen steps : BitVec 64}
    {extL : List (BitVec 64)} {vs0 vs1 : ArrVals} {R : Mem 64 → Prop} {m1 : Mem 64}
    {B_out : Cont [i64]} {L_out : Cont [i64]}
    (hsteps_lt : steps.toNat < h0.cur_vars.toNat)
    (hdm0 : h0.dense_mode = 0#64) (hchosen : chosen.toNat < h1.cur_vars.toNat)
    (hval0 : vs1.values[2 * chosen.toNat]?.getD 0#8 = 0#8)
    (inv1 : WarmupInv F0 F_cur h0 h1 hp extL vs0 vs1)
    (hm1 : WarmupMem h1 hp extL vs1 R m1)
    (hL : ∀ (st : WarmupLoopSt) (m' : Mem 64),
      h0.cur_vars.toNat - st.steps.toNat < h0.cur_vars.toNat - steps.toNat →
      WarmupLoopInv F0 F_cur h0 hp vs0 R st m' →
      L_out (st.steps, ()) m') :
    wp Γ Q X
      (Expr.load i8 (Arg.var (h0.phases + chosen)) fun dph0 =>
       Expr.group (sig := [[i8]])
         (fun _Js_2 =>
           Blocks.cons
             (fun (p_34 : Tup Val [i8]) =>
               Expr.group (sig := [[i32]])
                 (fun _Js_3 =>
                   Blocks.cons
                     (fun (p_35 : Tup Val [i32]) =>
                       Expr.let_
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var hp, Arg.imm 160, ()) } fun p_36 =>
                       Expr.load i64 (Arg.var p_36.fst) fun ld =>
                       Expr.let_
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var ld, Arg.imm 1, ()) } fun nlvl =>
                       Expr.let_
                         { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
                           args := (Arg.var nlvl.fst, Arg.var h0.max_vars, ()) } fun p_38 =>
                       Expr.jnz (Arg.var p_38.fst) (Expr.jump B_out (Arg.var steps, PUnit.unit))
                         (Expr.let_
                           { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var nlvl.fst, Arg.imm 4, ()) } fun p_39 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var h0.frame_trail, Arg.var p_39.fst, ()) } fun p_40 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var hp, Arg.imm 144, ()) } fun p_41 =>
                          Expr.load i64 (Arg.var p_41.fst) fun ld_te =>
                          Expr.let_
                            { sig := [i64], code := OpCode.trunc 64 32,
                              args := (Arg.var ld_te, ()) } fun p_42 =>
                          Expr.store (t := i32) (Arg.var p_42.fst) (Arg.var p_40.fst)
                            (Expr.let_
                              { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var nlvl.fst, Arg.imm 4, ()) } fun p_43 =>
                             Expr.let_
                               { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var h0.frame_dec, Arg.var p_43.fst, ()) } fun p_44 =>
                             Expr.store (t := i32) (Arg.var p_35.fst) (Arg.var p_44.fst)
                               (Expr.let_
                                 { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var hp, Arg.imm 160, ()) } fun p_45 =>
                                Expr.store (t := i64) (Arg.var nlvl.fst) (Arg.var p_45.fst)
                                  (@Expr.call Val Cont _ "kissat_assign" [i64, i32, i32] []
                                    (Arg.var hp, Arg.var p_35.fst, Arg.imm 4294967295, PUnit.unit)
                                    (fun _ =>
                                    Expr.group (sig := [[]])
                                      (fun _Js =>
                                        Blocks.cons
                                          (fun (_ : Tup Val []) =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.add i64,
                                                args := (Arg.var steps, Arg.imm 1, ()) } fun ns =>
                                            Expr.jump L_out (Arg.var ns.fst, ()))
                                          Blocks.nil)
                                      (fun Js => walkWarmupPropGroupExpr hp Js.fst)) .auto)))))
                     Blocks.nil)
                 (fun Js_3 =>
                   Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                     fun p0 =>
                   Expr.let_
                     { sig := [i8], code := OpCode.sext 8 32,
                       args := (Arg.var p_34.fst, ()) } fun p_35 =>
                   Expr.let_
                     { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p0.fst, ()) }
                     fun p1 =>
                   Expr.let_
                     { sig := [i32, i32], code := OpCode.cmp .slt i32 .bool rfl,
                       args := (Arg.var p_35.fst, Arg.var p1.fst, ()) } fun pc =>
                   Expr.jnz (Arg.var pc.fst)
                     (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) }
                        fun ps =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.shl i64,
                          args := (Arg.var chosen, Arg.var ps.fst, ()) } fun psh =>
                      Expr.let_
                        { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var psh.fst, ()) }
                        fun ptr =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.or i32,
                          args := (Arg.var ptr.fst, Arg.imm 1, ()) } fun por =>
                      Expr.jump Js_3.fst (Arg.var por.fst, ()))
                     (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) }
                        fun ps =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.shl i64,
                          args := (Arg.var chosen, Arg.var ps.fst, ()) } fun psh =>
                      Expr.let_
                        { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var psh.fst, ()) }
                        fun ptr =>
                      Expr.jump Js_3.fst (Arg.var ptr.fst, ()))))
             Blocks.nil)
         (fun Js_2 =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 552, ()) }
             fun p =>
           Expr.load i64 (Arg.var p.fst) fun ld_8 =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl,
               args := (Arg.var ld_8, Arg.imm 0, ()) } fun p =>
           Expr.jnz (Arg.var p.fst)
             (Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var h0.phases_target, Arg.var chosen, ()) } fun p =>
              Expr.load i8 (Arg.var p.fst) fun ld_9 =>
              Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                fun p =>
              Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_9, ()) }
                fun p_34 =>
              Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p.fst, ()) }
                fun p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp .ne i32 .bool rfl,
                  args := (Arg.var p_34.fst, Arg.var p.fst, ()) } fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var h0.phases_target, Arg.var chosen, ()) } fun p =>
                 Expr.load i8 (Arg.var p.fst) fun ld_10 =>
                 Expr.jump Js_2.fst (Arg.var ld_10, ()))
                (Expr.jump Js_2.fst (Arg.var dph0, ())))
             (Expr.jump Js_2.fst (Arg.var dph0, ())))) m1 := by
  obtain ⟨hcfg10, _, _, _, _⟩ := walkWarmupInv_fields inv1 hdm0
  have hph_ptr : h1.phases = h0.phases := congrArg FullHdrCfg.phases hcfg10.symm
  have hpt_ptr : h1.phases_target = h0.phases_target :=
    congrArg FullHdrCfg.phases_target hcfg10.symm
  have hmx0 := inv1.bounds.dense.max_vars_lt; unfold dimacsBound at hmx0
  have hcv_le1 := inv1.bounds.dense.cur_vars_le
  have hch_ph : chosen.toNat < vs1.phases.length := by
    have h : vs1.phases.length = h1.max_vars.toNat := inv1.lens .phases (by decide)
    omega
  have hch_pt : chosen.toNat < vs1.phases_target.length := by
    have h : vs1.phases_target.length = h1.max_vars.toNat := inv1.lens .phases_target (by decide)
    omega
  have hm_dph : (Eq (h1.At hp) ⋆ (array (t := i8) h0.phases vs1.phases ⋆
      (array (t := i8) h0.phases_target vs1.phases_target ⋆
        (array64 (hp - 2304#64) extL ⋆
          (ArrSet h1 (walkWarmupArrs.filter (· ∉ [.phases, .phases_target])) vs1 ⋆ R))))) m1 := by
    have hsub : ([.phases, .phases_target] : List ArrayFieldTag) ⊆ walkWarmupArrs := by decide
    have hnd : ([.phases, .phases_target] : List ArrayFieldTag).Nodup := by decide
    have hm_c := walk_carve_x hsub walkWarmupArrs_nodup hnd hm1
    simp only [ArrSet, List.map, ArrSet.sepL, arrset_simp, sep_emp, sep_assoc] at hm_c
    rw [hph_ptr, hpt_ptr] at hm_c
    exact hm_c
  sym =>
   fsteps_nogrp; ftactic =>
   refine wp_join_group (ts := [i8]) (fun _ m => m = m1) ?_ ?_
   · intro _ ⟨dph, ⟨⟩⟩ m hm_eq
     subst m
     simp only [Blocks.get]
     sym =>
      fsteps_nogrp; ftactic =>
      refine wp_join_group (ts := [i32])
        (fun q m => m = m1 ∧
          (q.fst.toNat = 2 * chosen.toNat ∨ q.fst.toNat = 2 * chosen.toNat + 1)) ?_ ?_
      · intro _ ⟨lit, ⟨⟩⟩ m ⟨hm_eq, hlit_cases⟩
        subst m
        simp only [Blocks.get]
        exact walk_warmup_assign_and_prop_wp hAssign hProp hsteps_lt hdm0 hchosen hval0
          hlit_cases inv1 hm1 hL
      · intro J3 hJ3
        sym =>
         fsteps_nogrp
         · ftactic =>
           exact ⟨rfl, Or.inr (lit_neg_shl64 (r := chosen) (by unfold dimacsBound; omega))⟩
         · ftactic =>
           exact ⟨rfl, Or.inl (lit_pos_shl64 (r := chosen) (by unfold dimacsBound; omega))⟩
   · intro J2 hJ2
     clear hm_dph
     have hm_dph := walk_carve_x (sub := [.phases, .phases_target]) (by decide)
       walkWarmupArrs_nodup (by decide) hm1
     clear hm1
     have hm_dph' : (Eq (h1.At hp) ⋆ (array (t := i8) h0.phases vs1.phases ⋆
         (array (t := i8) h0.phases_target vs1.phases_target ⋆
           (array64 (hp - 2304#64) extL ⋆
             (ArrSet h1 (walkWarmupArrs.filter (· ∉ [.phases, .phases_target])) vs1 ⋆ R)))))
         m1 := by
       simp only [ArrSet, List.map, ArrSet.sepL, arrset_simp, sep_emp, sep_assoc] at hm_dph
       rw [hph_ptr, hpt_ptr] at hm_dph
       exact hm_dph
     clear hm_dph
     sym =>
      fsteps_nogrp
      · ftactic => exact rfl
      · ftactic => exact rfl
      · ftactic => exact rfl

public theorem kissat_warmup_wp {Γ : Env}
    (hNdv : Γ.Has "kissat_next_decision_variable" nextDecVarSpec)
    (hAssign : Γ.Has "kissat_assign" (assignArrSetSpec walkWarmupArrs))
    (hProp : Γ.Has "kissat_propagate_beyond_conflicts" walkPropBeyondSpec)
    (hBt : Γ.Has "kissat_backtrack" (backtrackArrSetSpec walkWarmupArrs)) :
    ∀ a m Q X, warmupSpec a m Q X → Func.wp Γ kissat_warmup_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, ext, vs0, R, hg, hb, hdel, hlen, hcw, hwat, hnd, hdm0, hm, hQ⟩
  unfold Func.wp kissat_warmup_body
  sym =>
   fsteps_nogrp
   · ftactic => exact walkWarmup_ret0 hg hb hlen hcw hwat hnd hm hQ
   · ftactic => exact walkWarmup_ret0 hg hb hlen hcw hwat hnd hm hQ
   · ftactic => exact walkWarmup_ret0 hg hb hlen hcw hwat hnd hm hQ
   · ftactic => exact walkWarmup_ret0 hg hb hlen hcw hwat hnd hm hQ
   · ftactic => exact walkWarmup_ret0 hg hb hlen hcw hwat hnd hm hQ
   · ftactic => exact walkWarmup_ret0 hg hb hlen hcw hwat hnd hm hQ
   · ftactic => exact walkWarmup_ret0 hg hb hlen hcw hwat hnd hm hQ
   · ftactic =>
     rename_i hcl_eq _ _ _ _ _ _
     have hcl0 : h0.cur_level = 0#64 := by bv_omega
     refine wp_while_break_state (brkTs := [i64]) (lpTs := [i64])
       (β := WarmupBrkSt) (α := WarmupLoopSt)
       (projBrk := WarmupBrkSt.proj) (BrkPost := WarmupBrkPost F0 F_cur h0 hp vs0 R)
       (projLp := WarmupLoopSt.proj) (μ := fun st => h0.cur_vars.toNat - st.steps.toNat)
       (Inv := WarmupLoopInv F0 F_cur h0 hp vs0 R) ?_ ?_ ?_ (m := m)
     · intro _ bst mBrk hBrk
       exact walk_warmup_after_loop_wp hBt hcl0 hdm0 hBrk hQ
     · intro B L ⟨h, extL, vs, steps⟩ mL hB hL ⟨hsteps_le, hdm, inv, hmL⟩
       simp only [Blocks.get]
       clear hm hg hb hdel hlen hcw hnd hQ
       unfold WarmupMem at hmL
       sym =>
        fsteps_nogrp
        · ftactic =>
          refine walkWarmup_call_ndv hNdv rfl inv hmL
            fun chosen h1 vs1 m1 hr1 h1_hdr inv1 hm1 => ?_
          unfold WarmupMem at hm1
          sym =>
           fsteps_nogrp
           · ftactic =>
             exact cont_of_eq (proj := WarmupBrkSt.proj) ⟨h1, extL, vs1, steps⟩ rfl
               (hB ⟨h1, extL, vs1, steps⟩ m1 ⟨inv1, hm1⟩)
           · ftactic =>
             rcases hr1 with rfl | ⟨hchosen, hval0⟩
             · contradiction
             · rename_i hsteps_lt _ _ _
               have hcv1 : h1.cur_vars = h0.cur_vars := (walkWarmupInv_fields inv1 hdm0).2.1
               have hcv_cur : h.cur_vars = h0.cur_vars := (walkWarmupInv_fields inv hdm0).2.1
               exact walk_warmup_dec_step_wp hAssign hProp hsteps_lt hdm0
                 (by rw [hcv1, ← hcv_cur]; exact hchosen) hval0 inv1 hm1 hL
        · ftactic =>
          exact cont_of_eq (proj := WarmupBrkSt.proj) ⟨h, extL, vs, steps⟩ rfl
            (hB ⟨h, extL, vs, steps⟩ mL ⟨inv, hmL⟩)
        · ftactic =>
          exact cont_of_eq (proj := WarmupBrkSt.proj) ⟨h, extL, vs, steps⟩ rfl
            (hB ⟨h, extL, vs, steps⟩ mL ⟨inv, hmL⟩)
        · ftactic =>
          exact cont_of_eq (proj := WarmupBrkSt.proj) ⟨h, extL, vs, steps⟩ rfl
            (hB ⟨h, extL, vs, steps⟩ mL ⟨inv, hmL⟩)
        · ftactic =>
          exact cont_of_eq (proj := WarmupBrkSt.proj) ⟨h, extL, vs, steps⟩ rfl
            (hB ⟨h, extL, vs, steps⟩ mL ⟨inv, hmL⟩)
     · intro _ L _ hL
       exact cont_of_eq (proj := WarmupLoopSt.proj) ⟨h0, ext, vs0, 0#64⟩ rfl
         (hL ⟨h0, ext, vs0, 0#64⟩ m ⟨Nat.zero_le _, hdm0, walkWarmupInv_of_init hg hb hdel hlen
           hcw hwat hnd, hm⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Walk
