/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_eliminate_variables
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarsHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_eliminate_variables`
(`Proofs.Eliminate.kissat_eliminate_variables`)

Proves `kissat_eliminate_variables_wp_framed` (over any `ElimFrameOk F`) and the canonical
`Spec.Eliminate.eliminateVariablesSpec` soundness theorem `kissat_eliminate_variables_wp`
with `0` `public section`, `set_option framecalc.check true`, and
`set_option framecalc.canonAddr true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate

/-- Factored post-loop `complete` / `!complete` flags-update & return block for
`kissat_eliminate_variables_wp_framed`. -/
private theorem elimVars_post_loop_wp (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp res_lim : BitVec 64)
    (h0 hb : FullHdr) (vs0 vsb : ArrVals) (R : Mem 64 → Prop)
    (fc hl : Bool) (hln : BitVec 64) (lre : Bool) (rd : BitVec 64) (mb : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' →
      ArrLensOk h' elimVarsArrs vs' → CoreWitnessInv F0 F_cur h' vs' →
      LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hsb : ElimVarsInv F F0 F_cur hp h0 vs0 R hb vsb mb) :
    wp Γ Q X
      ((Blocks.cons (fun (p : Tup Val [.bool, .bool, i64, .bool, i64]) =>
        Expr.group (fun (_Js : Tup Cont [[]]) =>
          Blocks.cons (fun (_p : Tup Val []) =>
            Expr.group (fun (_Js : Tup Cont [[i64]]) =>
              Blocks.cons (fun (p : Tup Val [i64]) => Expr.ret (Arg.var p.fst, ()))
                Blocks.nil) fun Js =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1024, ())) fun p =>
            Expr.load i64 (Arg.var p.fst) fun ld =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool (by decide))
              (Arg.var ld, Arg.imm 0, ())) fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 20, ()))
              (Expr.jump Js.fst (Arg.imm 1, ()))) Blocks.nil) fun Js =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1024, ())) fun p_1 =>
        Expr.load i64 (Arg.var p_1.fst) fun ld =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
          (Arg.var ld, Arg.imm 0, ())) fun p_2 =>
        Expr.jnz (Arg.var p_2.fst)
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 776, ())) fun p_3 =>
          Expr.load i64 (Arg.var p_3.fst) fun ld =>
          Expr.group (fun (_Js_1 : Tup Cont [[.bool]]) =>
            Blocks.cons (fun (p : Tup Val [.bool]) =>
              Expr.group (fun (_Js_2 : Tup Cont [[]]) =>
                Blocks.cons (fun (_p : Tup Val []) => Expr.jump Js.fst ()) Blocks.nil) fun Js =>
              Expr.jnz (Arg.var p.fst)
                (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1008, ())) fun p =>
                Expr.load i64 (Arg.var p.fst) fun ld_1 =>
                Expr.group (fun (_Js_2 : Tup Cont [[]]) =>
                  Blocks.cons (fun (_p : Tup Val []) => Expr.jump Js.fst ()) Blocks.nil) fun Js =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
                  (Arg.var ld_1, Arg.imm 16, ())) fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.group (fun (_Js_2 : Tup Cont [[i64]]) =>
                    Blocks.cons (fun (p : Tup Val [i64]) =>
                      Expr.group (fun (_Js_3 : Tup Cont [[i64]]) =>
                        Blocks.cons (fun (p : Tup Val [i64]) =>
                          Expr.let_ (Op.mk (OpCode.add i64)
                            (Arg.var hp, Arg.imm 1008, ())) fun p_4 =>
                          Expr.store (Arg.var p.fst) (Arg.var p_4.fst)
                            (Expr.group (fun (Js_4 : Tup Cont [[i64]]) =>
                              Blocks.cons (fun (p : Tup Val [i64]) =>
                                Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
                                  (Arg.var p.fst, Arg.var ld, ())) fun p_5 =>
                                Expr.jnz (Arg.var p_5.fst)
                                  (Expr.let_ (Op.mk (OpCode.mul i64)
                                    (Arg.var p.fst, Arg.imm 4, ())) fun p_6 =>
                                  Expr.let_ (Op.mk (OpCode.add i64)
                                    (Arg.var h0.flags, Arg.var p_6.fst, ())) fun p_7 =>
                                  Expr.let_ (Op.mk (OpCode.mul i64)
                                    (Arg.var p.fst, Arg.imm 4, ())) fun p_8 =>
                                  Expr.let_ (Op.mk (OpCode.add i64)
                                    (Arg.var h0.flags, Arg.var p_8.fst, ())) fun p_9 =>
                                  Expr.load i32 (Arg.var p_9.fst) fun ld =>
                                  Expr.let_ (Op.mk (OpCode.or i32)
                                    (Arg.var ld, Arg.imm 16, ())) fun p_10 =>
                                  Expr.store (Arg.var p_10.fst) (Arg.var p_7.fst)
                                    (Expr.let_ (Op.mk (OpCode.add i64)
                                      (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                                    Expr.jump Js_4.fst (Arg.var p.fst, ())))
                                  (Expr.jump Js.fst ())) Blocks.nil) fun Js =>
                            Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil) fun Js =>
                      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide))
                        (Arg.var p.fst, Arg.imm 16, ())) fun p_4 =>
                      Expr.jnz (Arg.var p_4.fst) (Expr.jump Js.fst (Arg.imm 16, ()))
                        (Expr.jump Js.fst (Arg.var p.fst, ()))) Blocks.nil) fun Js =>
                  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
                    (Arg.var ld_1, Arg.imm 0, ())) fun p =>
                  Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
                    (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p =>
                    Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var ld_1, Arg.var p.fst, ())) fun p =>
                    Expr.jump Js.fst (Arg.var p.fst, ()))) (Expr.jump Js.fst ()))
                (Expr.group (fun (Js_2 : Tup Cont [[i64]]) =>
                  Blocks.cons (fun (p : Tup Val [i64]) =>
                    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
                      (Arg.var p.fst, Arg.var ld, ())) fun p_4 =>
                    Expr.jnz (Arg.var p_4.fst)
                      (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p_5 =>
                      Expr.let_ (Op.mk (OpCode.add i64)
                        (Arg.var h0.flags, Arg.var p_5.fst, ())) fun p_6 =>
                      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p_7 =>
                      Expr.let_ (Op.mk (OpCode.add i64)
                        (Arg.var h0.flags, Arg.var p_7.fst, ())) fun p_8 =>
                      Expr.load i32 (Arg.var p_8.fst) fun ld =>
                      Expr.let_ (Op.mk (OpCode.not i32) (Arg.imm 16, ())) fun p_9 =>
                      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld, Arg.var p_9.fst, ()))
                        fun p_10 =>
                      Expr.store (Arg.var p_10.fst) (Arg.var p_6.fst)
                        (Expr.let_ (Op.mk (OpCode.add i64)
                          (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                        Expr.jump Js_2.fst (Arg.var p.fst, ()))) (Expr.jump Js.fst ()))
                    Blocks.nil) fun Js =>
                Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil) fun Js =>
          Expr.jnz (Arg.var p.snd.fst) (Expr.jump Js.fst (Arg.imm false, ()))
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1144, ())) fun p_4 =>
            Expr.load i64 (Arg.var p_4.fst) fun ld =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.ule i64 Ty.bool (by decide))
              (Arg.var ld, Arg.var res_lim, ())) fun p_5 =>
            Expr.jnz (Arg.var p_5.fst)
              (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
                (Arg.var p.snd.snd.fst, Arg.imm 0, ())) fun p_6 =>
              Expr.jnz (Arg.var p_6.fst)
                (Expr.jnz (Arg.var p.snd.snd.snd.fst) (Expr.jump Js.fst (Arg.imm false, ()))
                  (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 760, ())) fun p =>
                  Expr.load i64 (Arg.var p.fst) fun ld =>
                  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
                    (Arg.var ld, Arg.imm 0, ())) fun p =>
                  Expr.jnz (Arg.var p.fst)
                    (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 168, ())) fun p =>
                    Expr.load i64 (Arg.var p.fst) fun ld =>
                    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide))
                      (Arg.var ld, Arg.imm 0, ())) fun p =>
                    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, ()))
                      (Expr.jump Js.fst (Arg.imm false, ())))
                    (Expr.jump Js.fst (Arg.imm false, ()))))
                (Expr.jump Js.fst (Arg.imm false, ())))
              (Expr.jump Js.fst (Arg.imm false, ()))))
          (Expr.jump Js.fst ())) Blocks.nil).get Member.here (fc, hl, hln, lre, rd, ())) mb := by
  rw [Blocks.get_here]; dsimp only
  have hmb := hsb.mem
  have hcvb : hb.cur_vars = h0.cur_vars := hsb.frame.cur_vars
  have hmvb : hb.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hsb.frame.cfg
  have hmv0 : h0.max_vars.toNat < 2 * dimacsBound := by
    rw [← hmvb]; exact hsb.bounds.max_vars_lt
  have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := by
    rw [← hcvb, ← hmvb]; exact hsb.bounds.cur_vars_le
  unfold dimacsBound at hmv0
  let FlEndInv : (FullHdr × ArrVals) → Mem 64 → Prop :=
    fun (hf, vsf) mf => ElimVarsInv F F0 F_cur hp h0 vs0 R hf vsf mf
  refine wp_join_state0 (α := FullHdr × ArrVals) FlEndInv ?_ ?_
  · rintro _ ⟨hf, vsf⟩ mf hsf
    rw [Blocks.get_here]
    have hmf := hsf.mem
    refine wp_join_state1 (t := i64) (α := BitVec 64) id
      (fun r m' => m' = mf ∧ (r = 1#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat)) ?_ ?_
    · rintro _ r _ ⟨rfl, hr, huns⟩
      rw [Blocks.get_here]
      sym => fsteps_nogrp; ftactic => exact elimVars_finish hQ hsf r hr huns
    · intro _ _
      sym =>
       fsteps_nogrp
       · ftactic =>
           exact ⟨rfl, Or.inr rfl, fun _ => elimVars_unsat_of_inc hsf (by assumption)⟩
       · ftactic => exact ⟨rfl, Or.inl rfl, fun h => by cases h⟩
  intro _ hJe
  sym =>
   fsteps_nogrp
   · ftactic =>
      refine wp_join_state1 (t := .bool) (α := Bool) id (fun _ m' => m' = mb) ?_ ?_
      · rintro _ comp mb0 rfl
        rw [Blocks.get_here]
        refine wp_join_state0 (α := FullHdr × ArrVals) FlEndInv ?_ ?_
        · rintro _ ⟨hf, vsf⟩ mf hsf
          rw [Blocks.get_here]; exact hJe (hf, vsf) mf hsf
        intro _ hJc
        sym =>
         fsteps_nogrp
         · ftactic =>
            refine wp_join_state0 (α := FullHdr × ArrVals) FlEndInv ?_ ?_
            · rintro _ ⟨hf, vsf⟩ mf hsf
              rw [Blocks.get_here]; exact hJc (hf, vsf) mf hsf
            intro _ hJb
            sym =>
             fsteps_nogrp
             · ftactic =>
                refine wp_join_state1 (t := i64) (α := BitVec 64) id (fun _ m' => m' = mb0) ?_ ?_
                · rintro _ nb1 mb1 rfl
                  rw [Blocks.get_here]
                  refine wp_join_state1 (t := i64) (α := BitVec 64) id (fun _ m' => m' = mb1) ?_ ?_
                  · rintro _ nb2 mb2 rfl
                    rw [Blocks.get_here]
                    sym =>
                     fsteps_nogrp
                     ftactic =>
                      rename_i mb3 hmb3
                      have hsb1 := elimVars_set_scalar (h' := hb.set_elim_bound nb2) hF hsb rfl rfl
                        rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl hmb3
                      let flRest := elimVarsArrs.filter (· ∉ elimFlArrs)
                      have hfl_eq : hb.flags = h0.flags := congrArg FullHdrCfg.flags hsb.frame.cfg
                      have hm_fl0 := elimVars_carve_fl hsb1
                      rw [show (hb.set_elim_bound nb2).flags = h0.flags from hfl_eq] at hm_fl0
                      have hfll0 : vsb.flags.length = h0.max_vars.toNat := by
                        rw [← hmvb]; exact hsb.lens .flags (by decide)
                      let FlOrInv : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
                        fun (ki, fl) mL =>
                          ki.toNat ≤ h0.cur_vars.toNat ∧ fl.length = h0.max_vars.toNat ∧
                          (Eq ((hb.set_elim_bound nb2).At hp) ⋆ (array (t := i32) h0.flags fl ⋆
                            (ArrSet (hb.set_elim_bound nb2) flRest vsb ⋆
                              (F hp (hb.set_elim_bound nb2) ⋆ R)))) mL
                      refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
                        (fun s => (s.1, ())) (fun s => h0.cur_vars.toNat - s.1.toNat) FlOrInv ?_ ?_
                      · intro _ hJ
                        exact hJ (0#64, vsb.flags) mb3 ⟨Nat.zero_le _, hfll0, hm_fl0⟩
                      rintro _ ⟨ki, fl⟩ mL ⟨hki_le, hfll, hmL⟩ hJ
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                       fsteps_nogrp
                       · ftactic =>
                          rename_i mL' pk _ hpk_len hmL'
                          have hki_lt : ki.toNat < h0.cur_vars.toNat := by rw [← hcvb]; assumption
                          have hinc := elimVars_bv_inc hki_lt (by omega)
                          exact hJ (ki + 1#64, pk) mL' (by dsimp only; omega)
                            ⟨by omega, hpk_len.trans hfll, hmL'⟩
                       · ftactic =>
                          rw [← hfl_eq] at hmL
                          have hfl_b : fl.length = (hb.set_elim_bound nb2).max_vars.toNat := by
                            change fl.length = hb.max_vars.toNat; rw [hmvb]; exact hfll
                          exact hJb (hb.set_elim_bound nb2, { vsb with flags := fl }) mL
                            (elimVars_update_flags hsb1 hfl_b hmL)
                  · intro _ _
                    sym => fsteps_nogrp; (· ftactic => rfl); (· ftactic => rfl)
                · intro _ _
                  sym => fsteps_nogrp; (· ftactic => rfl); (· ftactic => rfl)
             · ftactic => exact hJb (hb, vsb) mb0 hsb
         · ftactic =>
            let flRest := elimVarsArrs.filter (· ∉ elimFlArrs)
            have hfl_eq : hb.flags = h0.flags := congrArg FullHdrCfg.flags hsb.frame.cfg
            have hm_fl0 := elimVars_carve_fl hsb
            rw [hfl_eq] at hm_fl0
            have hfll0 : vsb.flags.length = h0.max_vars.toNat := by
              rw [← hmvb]; exact hsb.lens .flags (by decide)
            let FlAndInv : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop := fun (ki, fl) mL =>
              ki.toNat ≤ h0.cur_vars.toNat ∧ fl.length = h0.max_vars.toNat ∧
              (Eq (hb.At hp) ⋆ (array (t := i32) h0.flags fl ⋆
                (ArrSet hb flRest vsb ⋆ (F hp hb ⋆ R)))) mL
            refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
              (fun s => (s.1, ())) (fun s => h0.cur_vars.toNat - s.1.toNat) FlAndInv ?_ ?_
            · intro _ hJ
              exact hJ (0#64, vsb.flags) mb0 ⟨Nat.zero_le _, hfll0, hm_fl0⟩
            rintro _ ⟨ki, fl⟩ mL ⟨hki_le, hfll, hmL⟩ hJ
            rw [Blocks.get_here]; dsimp only
            sym =>
             fsteps_nogrp
             · ftactic =>
                rename_i mL' pk _ hpk_len hmL'
                have hki_lt : ki.toNat < h0.cur_vars.toNat := by rw [← hcvb]; assumption
                have hinc := elimVars_bv_inc hki_lt (by omega)
                exact hJ (ki + 1#64, pk) mL' (by dsimp only; omega)
                  ⟨by omega, hpk_len.trans hfll, hmL'⟩
             · ftactic =>
                rw [← hfl_eq] at hmL
                exact hJc (hb, { vsb with flags := fl }) mL
                  (elimVars_update_flags hsb (by rw [hmvb]; exact hfll) hmL)
      · intro _ _
        sym =>
         fsteps_nogrp
         all_goals ftactic => rfl
   · ftactic => exact hJe (hb, vsb) mb hsb

/-- Factored `if (h->bve_cnt > b0)` neighbor re-push loop for
`kissat_eliminate_variables_wp_framed`. -/
private theorem elimVars_bve_nbr_wp (Γ : Env) (F : ElimExtraFrame)
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 hf_h : FullHdr) (vs0 vsf_v : ArrVals) (R : Mem 64 → Prop)
    (okf : Bool) (b0 nn hli1 : BitVec 64) (rei : Bool) (mf_v : Mem 64)
    (Q : Post [i64]) (X : XPost) (J : Cont [i64, .bool])
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' →
      ArrLensOk h' elimVarsArrs vs' → CoreWitnessInv F0 F_cur h' vs' →
      LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hJ : ∀ (hln_e : BitVec 64) (re_e : Bool) (vs_e : ArrVals) (mk : Mem 64),
      hln_e.toNat ≤ h0.cur_vars.toNat →
      ElimVarsInv F F0 F_cur hp h0 vs0 R hf_h vs_e mk → J (hln_e, re_e, ()) mk)
    (hnn : nn.toNat ≤ h0.cur_vars.toNat)
    (hhli1 : hli1.toNat ≤ h0.cur_vars.toNat)
    (hunsf : okf = false → F0.Unsat)
    (hsf_v : ElimVarsInv F F0 F_cur hp h0 vs0 R hf_h vsf_v mf_v) :
    wp Γ Q X
      (Expr.jnz (Arg.var okf)
        (Expr.group (fun (_Js : Tup Cont [[i64, .bool]]) =>
          Blocks.cons (fun (p : Tup Val [i64, .bool]) =>
            Expr.jump J (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil) fun Js =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1088, ())) fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide))
          (Arg.var ld, Arg.var b0, ())) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 776, ())) fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.group (fun (Js_1 : Tup Cont [[i64, i64]]) =>
            Blocks.cons (fun (p : Tup Val [i64, i64]) =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
                (Arg.var p.snd.fst, Arg.var nn, ())) fun p_1 =>
              Expr.jnz (Arg.var p_1.fst)
                (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.snd.fst, Arg.imm 4, ())) fun p_2 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.work_stk2, Arg.var p_2.fst, ()))
                  fun p_3 =>
                Expr.load i32 (Arg.var p_3.fst) fun ld_1 =>
                Expr.group (fun (_Js : Tup Cont [[i64]]) =>
                  Blocks.cons (fun (p_4 : Tup Val [i64]) =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.snd.fst, Arg.imm 1, ())) fun p =>
                    Expr.jump Js_1.fst (Arg.var p_4.fst, Arg.var p.fst, ())) Blocks.nil) fun Js =>
                Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_1, ())) fun p_4 =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
                  (Arg.var p_4.fst, Arg.var ld, ())) fun p_5 =>
                Expr.jnz (Arg.var p_5.fst)
                  (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_1, ())) fun p_6 =>
                  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_6.fst, Arg.imm 4, ())) fun p_7 =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.flags, Arg.var p_7.fst, ()))
                    fun p_8 =>
                  Expr.load i32 (Arg.var p_8.fst) fun ld =>
                  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld, Arg.imm 1, ())) fun p_9 =>
                  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
                    (Arg.var p_9.fst, Arg.imm 0, ())) fun p_10 =>
                  Expr.jnz (Arg.var p_10.fst)
                    (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_1, ())) fun p_11 =>
                    Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1, ())) fun p_12 =>
                    Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p_11.fst, Arg.var p_12.fst, ()))
                      fun p_13 =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.values, Arg.var p_13.fst, ()))
                      fun p_14 =>
                    Expr.load i8 (Arg.var p_14.fst) fun ld =>
                    Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p_15 =>
                    Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var ld, ())) fun p_16 =>
                    Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_15.fst, ())) fun p_17 =>
                    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide))
                      (Arg.var p_16.fst, Arg.var p_17.fst, ())) fun p_18 =>
                    Expr.jnz (Arg.var p_18.fst)
                      (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_1, ())) fun p_19 =>
                      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_19.fst, Arg.imm 4, ()))
                        fun p_20 =>
                      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.flags, Arg.var p_20.fst, ()))
                        fun p_21 =>
                      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var ld_1, ())) fun p_22 =>
                      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_22.fst, Arg.imm 4, ()))
                        fun p_23 =>
                      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var h0.flags, Arg.var p_23.fst, ()))
                        fun p_24 =>
                      Expr.load i32 (Arg.var p_24.fst) fun ld =>
                      Expr.let_ (Op.mk (OpCode.or i32) (Arg.var ld, Arg.imm 16, ())) fun p_25 =>
                      Expr.store (Arg.var p_25.fst) (Arg.var p_21.fst)
                        (Expr.call (as := [i64, i64, i32]) (bs := [i64]) "kissat_elim_heap_push"
                          (Arg.var hp, Arg.var p.fst, Arg.var ld_1, ()) fun p =>
                        Expr.jump Js.fst (Arg.var p.fst, ())))
                      (Expr.jump Js.fst (Arg.var p.fst, ())))
                    (Expr.jump Js.fst (Arg.var p.fst, ())))
                  (Expr.jump Js.fst (Arg.var p.fst, ())))
                (Expr.jump Js.fst (Arg.var p.fst, Arg.imm true, ()))) Blocks.nil) fun Js =>
          Expr.jump Js.fst (Arg.var hli1, Arg.imm 0, ()))
          (Expr.jump Js.fst (Arg.var hli1, Arg.var rei, ())))
        (Expr.ret (Arg.imm 20, ()))) mf_v := by
  have hmf_m := hsf_v.mem
  have hcvf : hf_h.cur_vars = h0.cur_vars := hsf_v.frame.cur_vars
  have hmvf : hf_h.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hsf_v.frame.cfg
  have hmv0 : h0.max_vars.toNat < 2 * dimacsBound := by
    rw [← hmvf]; exact hsf_v.bounds.max_vars_lt
  have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := by
    rw [← hcvf, ← hmvf]; exact hsf_v.bounds.cur_vars_le
  unfold dimacsBound at hmv0
  sym =>
   fsteps_nogrp
   · ftactic =>
      refine wp_join_state (ts := [i64, .bool]) (α := BitVec 64 × Bool × ArrVals)
        (fun s => (s.1, s.2.1, ()))
        (fun s mk => s.1.toNat ≤ h0.cur_vars.toNat ∧
          ElimVarsInv F F0 F_cur hp h0 vs0 R hf_h s.2.2 mk) ?_ ?_
      · rintro _ ⟨hln_e, re_e, vs_e⟩ mk ⟨hhln_e, hs_e⟩
        rw [Blocks.get_here]; dsimp only
        sym => fsteps_nogrp; ftactic => exact hJ hln_e re_e vs_e mk hhln_e hs_e
      intro _ hJbve
      sym =>
       fsteps_nogrp
       · ftactic =>
          let NbrInv : (BitVec 64 × BitVec 64 × ArrVals) → Mem 64 → Prop :=
            fun (hln_k, ki, vsk) mk =>
              ki.toNat ≤ nn.toNat ∧ hln_k.toNat ≤ h0.cur_vars.toNat ∧
              ElimVarsInv F F0 F_cur hp h0 vs0 R hf_h vsk mk
          refine wp_while_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × ArrVals)
            (fun s => (s.1, s.2.1, ())) (fun s => nn.toNat - s.2.1.toNat) NbrInv ?_ ?_
          · intro _ hJn
            exact hJn (hli1, 0#64, vsf_v) mf_v ⟨Nat.zero_le _, hhli1, hsf_v⟩
          rintro _ ⟨hln_k, ki, vsk⟩ mk ⟨hki_le, hhln_le, hsk⟩ hJn
          rw [Blocks.get_here]; dsimp only
          have hmk_3 := elimVars_carve_nbr3 hsk
          have hws2_f : hf_h.work_stk2 = h0.work_stk2 :=
            congrArg FullHdrCfg.work_stk2 hsf_v.frame.cfg
          have hfl_f : hf_h.flags = h0.flags := congrArg FullHdrCfg.flags hsf_v.frame.cfg
          have hval_f : hf_h.values = h0.values := congrArg FullHdrCfg.values hsf_v.frame.cfg
          rw [hws2_f, hfl_f, hval_f] at hmk_3
          have hws2l : vsk.work_stk2.length = 2 * h0.max_vars.toNat := by
            rw [← hmvf]; exact hsk.lens .work_stk2 (by decide)
          have hfllk : vsk.flags.length = h0.max_vars.toNat := by
            rw [← hmvf]; exact hsk.lens .flags (by decide)
          have hvallk : vsk.values.length = 2 * h0.max_vars.toNat := by
            rw [← hmvf]; exact hsk.lens .values (by decide)
          sym =>
           fsteps_nogrp
           · ftactic =>
              have hki_lt : ki.toNat < nn.toNat := by assumption
              have hinc := elimVars_bv_inc hki_lt (by omega)
              refine wp_join_state (ts := [i64]) (α := BitVec 64 × ArrVals) (fun s => (s.1, ()))
                (fun s mk' => s.1.toNat ≤ h0.cur_vars.toNat ∧
                  ElimVarsInv F F0 F_cur hp h0 vs0 R hf_h s.2 mk') ?_ ?_
              · rintro _ ⟨hln', vsk'⟩ mk' ⟨hhln', hsk'⟩
                rw [Blocks.get_here]; dsimp only
                sym => fsteps_nogrp; ftactic =>
                  exact hJn (hln', ki + 1#64, vsk') mk' (by dsimp only; omega)
                    ⟨by omega, hhln', hsk'⟩
              · intro _ hJnk
                sym =>
                 fsteps_nogrp
                 · ftactic =>
                    rename_i mk1 pk _ hpk_len hmk1
                    rw [← hws2_f, ← hfl_f, ← hval_f] at hmk1
                    have hsk1 := elimVars_update_nbr_flags hsk
                      (by rw [hmvf]; exact hpk_len.trans hfllk) hmk1
                    clear hmk_3 hmk1
                    refine elimVars_call_push hPush hsk1 (by rw [hcvf]; exact hhln_le) ?_
                    intro hln' vsk' mk' hhln' hsk' _
                    exact hJnk (hln', vsk') mk' ⟨by rw [← hcvf]; exact hhln', hsk'⟩
                 · ftactic => exact hJnk (hln_k, vsk) mk ⟨hhln_le, hsk⟩
                 · ftactic => exact hJnk (hln_k, vsk) mk ⟨hhln_le, hsk⟩
                 · ftactic => exact hJnk (hln_k, vsk) mk ⟨hhln_le, hsk⟩
           · ftactic => exact hJbve (hln_k, true, vsk) mk ⟨hhln_le, hsk⟩
       · ftactic => exact hJbve (hli1, rei, vsf_v) mf_v ⟨hhli1, hsf_v⟩
   · ftactic =>
       exact elimVars_finish hQ hsf_v 20#64 (Or.inr rfl) (fun _ => hunsf (by assumption))

/-- Framed FrameCalc WP soundness proof for `kissat_eliminate_variables`. -/
public theorem kissat_eliminate_variables_wp_framed (Γ : Env) (F : ElimExtraFrame)
    (hF : ElimFrameOk F)
    (hFwd : Γ.Has "kissat_forward_subsume_during_elimination"
      (forwardSubsumeDuringEliminationSpecWith F))
    (hFl : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (hPop : Γ.Has "kissat_elim_heap_pop" elimHeapPopSpec)
    (hNbrs : Γ.Has "kissat_elim_collect_neighbors" elimCollectNeighborsSpec)
    (hVar : Γ.Has "kissat_eliminate_variable" (eliminateVariableSpecWith F)) :
    ∀ a m Q X, eliminateVariablesSpecWith F a m Q X →
      Func.wp Γ kissat_eliminate_variables_body a m Q X := by
  rintro ⟨hp, res_lim, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, vs0, R, hb0, hcap0, hl0, hw0, hlm0, htmk0, hnd0, hcl0, hdm0, hm0, hQ⟩
  have hs0 : ElimVarsInv F F0 F_cur hp h0 vs0 R h0 vs0 m :=
    ⟨ElimVarFrame.refl hcap0.elim.extend_len_le hcap0.elim.tmp_len_le hcl0,
     hb0, hcap0, hl0, hw0, hlm0, htmk0, hnd0, fun _ hcr => hcr, hdm0, hm0⟩
  have hmv0 : h0.max_vars.toNat < 2 * dimacsBound := hb0.max_vars_lt
  have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hb0.cur_vars_le
  unfold dimacsBound at hmv0
  unfold Func.wp kissat_eliminate_variables_body
  dsimp only [vals, Arg.val]
  sym =>
   fsteps_nogrp
   ftactic =>
    let mclrRest := elimVarsArrs.filter (· ∉ elimMclrArrs)
    have hm_mc0 := elimVars_carve_mclr hs0
    have hmcl0 : vs0.min_clr.length = h0.max_vars.toNat := hs0.lens .min_clr (by decide)
    let MclrInv : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop := fun (ci, mc) mL =>
      ci.toNat ≤ h0.cur_vars.toNat ∧ mc.length = h0.max_vars.toNat ∧
      (Eq (h0.At hp) ⋆ (array (t := i32) h0.min_clr mc ⋆
        (ArrSet h0 mclrRest vs0 ⋆ (F hp h0 ⋆ R)))) mL
    refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
      (fun s => (s.1, ())) (fun s => h0.cur_vars.toNat - s.1.toNat) MclrInv ?_ ?_
    · intro _ hJ
      exact hJ (0#64, vs0.min_clr) m ⟨Nat.zero_le _, hmcl0, hm_mc0⟩
    rintro _ ⟨ci, mc⟩ mL ⟨hci_le, hmcl, hmL⟩ hJ
    rw [Blocks.get_here]; dsimp only
    sym =>
     fsteps_nogrp
     · ftactic =>
        rename_i mL' pk hpk_eq _ hmL'
        have hci_lt : ci.toNat < h0.cur_vars.toNat := by assumption
        subst hpk_eq
        have hinc := elimVars_bv_inc hci_lt (by omega)
        exact hJ (ci + 1#64, mc.set ci.toNat 0#32) mL' (by dsimp only; omega)
          ⟨by omega, by rw [List.length_set]; exact hmcl, hmL'⟩
     · ftactic =>
        rename_i m1a hm1a
        let h1 := (h0.set_res_sz 0#64).set_ant_sz 0#64
        have hs1_mc := elimVars_update_mclr hs0 hmcl hmL
        have hm1_r : (Eq (h1.At hp) ⋆ (ArrSet h0 elimVarsArrs { vs0 with min_clr := mc } ⋆
            (F hp h0 ⋆ R))) m1a := by
          have hcv_m : ArrSet h0 elimVarsArrs { vs0 with min_clr := mc } =
              (array (t := i32) h0.min_clr mc ⋆ emp) ⋆ ArrSet h0 mclrRest vs0 := by
            rw [ArrSet.carve (h := h0) (vs := { vs0 with min_clr := mc }) elimMclrArrs
              elimMclrArrs_sub elimVarsArrs_nodup elimMclrArrs_nodup]
            have hrest : ArrSet h0 mclrRest { vs0 with min_clr := mc } = ArrSet h0 mclrRest vs0 :=
              ArrSet.congr_vals fun a ha => by
                simp only [mclrRest, List.mem_filter, decide_eq_true_eq, elimMclrArrs,
                  List.mem_singleton] at ha
                cases a <;> first | rfl | exact absurd rfl ha.2
            exact congrArg ((array (t := i32) h0.min_clr mc ⋆ emp) ⋆ ·) hrest
          rw [hcv_m]; simpa only [sep_emp, sep_assoc] using hm1a
        have hs1a := elimVars_set_scalar (h' := h1) hF hs1_mc rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (Nat.le_refl _) rfl rfl rfl rfl rfl rfl hm1_r
        clear hmL hm_mc0 hm1a hm1_r
        let OutBrInv : (Bool × Bool × BitVec 64 × Bool × BitVec 64 × FullHdr × ArrVals) →
            Mem 64 → Prop :=
          fun (_, _, _, _, _, hb, vsb) mb => ElimVarsInv F F0 F_cur hp h0 vs0 R hb vsb mb
        refine wp_join_state (ts := [.bool, .bool, i64, .bool, i64])
          (α := Bool × Bool × BitVec 64 × Bool × BitVec 64 × FullHdr × ArrVals)
          (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ())) OutBrInv ?_ ?_
        · rintro _ ⟨fc, hl, hln, lre, rd, hb, vsb⟩ mb hsb
          exact elimVars_post_loop_wp Γ F hF F0 F_cur hp res_lim h0 hb vs0 vsb R
            fc hl hln lre rd mb Q X hQ hsb
        intro _ hOutBr
        let OutLoopInv : (Bool × Bool × BitVec 64 × Bool × BitVec 64 × FullHdr × ArrVals) →
            Mem 64 → Prop :=
          fun (_, _, _, _, rd, hr, vsr) mr =>
            rd.toNat ≤ 2 ∧ ElimVarsInv F F0 F_cur hp h0 vs0 R hr vsr mr
        refine wp_while_state (ts := [.bool, .bool, i64, .bool, i64])
          (α := Bool × Bool × BitVec 64 × Bool × BitVec 64 × FullHdr × ArrVals)
          (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
          (fun s => 2 - s.2.2.2.2.1.toNat) OutLoopInv ?_ ?_
        · intro _ hJout
          exact hJout (decide (h0.ant_sz ≠ 0#64), false, 0#64, false, 0#64, h1,
            { vs0 with min_clr := mc }) m1a ⟨by decide, hs1a⟩
        rintro _ ⟨fc, hl, hln, lre, rd, hr, vsr⟩ mr ⟨hrd_le, hsr⟩ hJout
        rw [Blocks.get_here]; dsimp only
        have hmr := hsr.mem
        sym =>
         fsteps_nogrp
         · ftactic => exact hOutBr (fc, hl, hln, lre, rd, hr, vsr) mr hsr
         · ftactic =>
            have hrd_lt : rd.toNat < 2 := by
              have hlt : rd.toNat < (2#64).toNat := by assumption
              simpa only [BitVec.toNat_ofNat] using hlt
            let FwdJoinInv : (Bool × FullHdr × ArrVals) → Mem 64 → Prop :=
              fun (_, hf, vsf) mf => ElimVarsInv F F0 F_cur hp h0 vs0 R hf vsf mf
            refine wp_join_state (ts := [.bool]) (α := Bool × FullHdr × ArrVals)
              (fun s => (s.1, ())) FwdJoinInv ?_ ?_
            rotate_left 1
            · intro _ hJfwd
              sym =>
               fsteps_nogrp
               · ftactic =>
                  clear hmr
                  refine elimVars_call_fwd hFwd hsr ?_
                  intro fs hf vsf mf hsf huns_fs
                  have hmf := hsf.mem
                  sym =>
                   fsteps_nogrp
                   · ftactic =>
                      have hsfa := elimVars_set_scalar (h' := hf.set_fwd_sub_cnt hr.fwd_sub_cnt)
                        hF hsf rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) rfl rfl rfl
                        rfl rfl rfl (by assumption)
                      exact elimVars_finish hQ hsfa 20#64 (Or.inr rfl)
                        (fun _ => huns_fs (by assumption))
                   · ftactic =>
                      have hsfa := elimVars_set_scalar (h' := hf.set_fwd_sub_cnt hr.fwd_sub_cnt)
                        hF hsf rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) rfl rfl rfl
                        rfl rfl rfl (by assumption)
                      exact elimVars_finish hQ hsfa 20#64 (Or.inr rfl)
                        (fun _ => elimVars_unsat_of_inc hsfa (by assumption))
                   · ftactic =>
                      have hsfa := elimVars_set_scalar (h' := hf.set_fwd_sub_cnt hr.fwd_sub_cnt)
                        hF hsf rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) rfl rfl rfl
                        rfl rfl rfl (by assumption)
                      exact hOutBr (fc, hl, hln, lre, rd, hf.set_fwd_sub_cnt hr.fwd_sub_cnt, vsf)
                        _ hsfa
                   · ftactic =>
                      have hsfa := elimVars_set_scalar (h' := hf.set_fwd_sub_cnt hr.fwd_sub_cnt)
                        hF hsf rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) rfl rfl rfl
                        rfl rfl rfl (by assumption)
                      exact hJfwd (decide (fs = 2#64), hf.set_fwd_sub_cnt hr.fwd_sub_cnt, vsf)
                        _ hsfa
               · ftactic => exact hJfwd (fc, hr, vsr) mr hsr
            rintro _ ⟨fc1, hf, vsf⟩ mf hsf
            rw [Blocks.get_here]; dsimp only
            refine elimVars_call_flush hFl hsf ?_
            intro ok1 h2 vs2 m2 hs2 huns1 _
            have hm2 := hs2.mem
            sym =>
             fsteps_nogrp
             · ftactic =>
                have hcv2 : h2.cur_vars = h0.cur_vars := hs2.frame.cur_vars
                have hmv2 : h2.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hs2.frame.cfg
                have hws1_eq : h2.work_stk1 = h0.work_stk1 :=
                  congrArg FullHdrCfg.work_stk1 hs2.frame.cfg
                have hfl2_eq : h2.flags = h0.flags := congrArg FullHdrCfg.flags hs2.frame.cfg
                have hval2_eq : h2.values = h0.values := congrArg FullHdrCfg.values hs2.frame.cfg
                let ws1Rest := elimVarsArrs.filter (· ∉ elimWs1Arrs)
                have hm_w0 := elimVars_carve_ws1 hs2
                rw [hws1_eq] at hm_w0
                have hwsl0 : vs2.work_stk1.length = 2 * h0.max_vars.toNat := by
                  rw [← hmv2]; exact hs2.lens .work_stk1 (by decide)
                let HpInitInv : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
                  fun (ii, ws1) mL =>
                    ii.toNat ≤ h0.cur_vars.toNat ∧ ws1.length = 2 * h0.max_vars.toNat ∧
                    (Eq (h2.At hp) ⋆ (array (t := i32) h0.work_stk1 ws1 ⋆
                      (ArrSet h2 ws1Rest vs2 ⋆ (F hp h2 ⋆ R)))) mL
                refine wp_while_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
                  (fun s => (s.1, ())) (fun s => h0.cur_vars.toNat - s.1.toNat) HpInitInv ?_ ?_
                · intro _ hJ
                  exact hJ (0#64, vs2.work_stk1) m2 ⟨Nat.zero_le _, hwsl0, hm_w0⟩
                rintro _ ⟨ii, ws1⟩ mL ⟨hii_le, hwsl, hmL⟩ hJ
                rw [Blocks.get_here]; dsimp only
                sym =>
                 fsteps_nogrp
                 · ftactic =>
                    rename_i mL' pk _ hpk_len hmL'
                    have hii_lt : ii.toNat < h0.cur_vars.toNat := by rw [← hcv2]; assumption
                    have hinc := elimVars_bv_inc hii_lt (by omega)
                    exact hJ (ii + 1#64, pk) mL' (by dsimp only; omega)
                      ⟨by omega, hpk_len.trans hwsl, hmL'⟩
                 · ftactic =>
                    rw [← hws1_eq] at hmL
                    have hs2w := elimVars_update_ws1 hs2 (by rw [hmv2]; exact hwsl) hmL
                    clear hmL hm_w0
                    let PushScanInv : (BitVec 64 × BitVec 64 × ArrVals) → Mem 64 → Prop :=
                      fun (hlp, ii, vsp) mp =>
                        ii.toNat ≤ h0.cur_vars.toNat ∧ hlp.toNat ≤ h0.cur_vars.toNat ∧
                        ElimVarsInv F F0 F_cur hp h0 vs0 R h2 vsp mp
                    refine wp_while_state (ts := [i64, i64])
                      (α := BitVec 64 × BitVec 64 × ArrVals) (fun s => (s.1, s.2.1, ()))
                      (fun s => h0.cur_vars.toNat - s.2.1.toNat) PushScanInv ?_ ?_
                    · intro _ hJ
                      exact hJ (0#64, 0#64, _) mL ⟨Nat.zero_le _, Nat.zero_le _, hs2w⟩
                    rintro _ ⟨hlp, ii, vsp⟩ mp ⟨hii_le, hhlp_le, hsp⟩ hJp
                    rw [Blocks.get_here]; dsimp only
                    have hmp_fv := elimVars_carve_fv hsp
                    rw [hfl2_eq, hval2_eq] at hmp_fv
                    have hfll_p : vsp.flags.length = h0.max_vars.toNat := by
                      rw [← hmv2]; exact hsp.lens .flags (by decide)
                    have hvall_p : vsp.values.length = 2 * h0.max_vars.toNat := by
                      rw [← hmv2]; exact hsp.lens .values (by decide)
                    sym =>
                     fsteps_nogrp
                     · ftactic =>
                        have hii_lt : ii.toNat < h0.cur_vars.toNat := by rw [← hcv2]; assumption
                        have hinc := elimVars_bv_inc hii_lt (by omega)
                        refine wp_join_state (ts := [i64]) (α := BitVec 64 × ArrVals)
                          (fun s => (s.1, ()))
                          (fun s mp' => s.1.toNat ≤ h0.cur_vars.toNat ∧
                            ElimVarsInv F F0 F_cur hp h0 vs0 R h2 s.2 mp') ?_ ?_
                        · rintro _ ⟨hlp', vsp'⟩ mp' ⟨hhlp', hsp'⟩
                          rw [Blocks.get_here]; dsimp only
                          sym => fsteps_nogrp; ftactic =>
                            exact hJp (hlp', ii + 1#64, vsp') mp' (by dsimp only; omega)
                              ⟨by omega, hhlp', hsp'⟩
                        · intro _ hJstep
                          sym =>
                           fsteps_nogrp
                           · ftactic =>
                              clear hmp_fv
                              refine elimVars_call_push hPush hsp (by rw [hcv2]; exact hhlp_le) ?_
                              intro hlp' vsp' mp' hhlp' hsp' _
                              exact hJstep (hlp', vsp') mp' ⟨by rw [← hcv2]; exact hhlp', hsp'⟩
                           · ftactic => exact hJstep (hlp, vsp) mp ⟨hhlp_le, hsp⟩
                           · ftactic => exact hJstep (hlp, vsp) mp ⟨hhlp_le, hsp⟩
                     · ftactic =>
                        clear hmp_fv
                        let InBrInv : (Bool × BitVec 64 × Bool × FullHdr × ArrVals) →
                            Mem 64 → Prop :=
                          fun (_, _, _, hi, vsi) mi =>
                            ElimVarsInv F F0 F_cur hp h0 vs0 R hi vsi mi
                        refine wp_join_state (ts := [.bool, i64, .bool])
                          (α := Bool × BitVec 64 × Bool × FullHdr × ArrVals)
                          (fun s => (s.1, s.2.1, s.2.2.1, ())) InBrInv ?_ ?_
                        · rintro _ ⟨hl1, hln1, re1, h3, vs3⟩ m3 hs3
                          rw [Blocks.get_here]; dsimp only
                          have hm3 := hs3.mem
                          refine wp_join_state1 (t := .bool) (α := Bool) id
                            (fun _ m' => m' = m3) ?_ ?_
                          rotate_left 1
                          · intro _ _; sym => fsteps_nogrp; all_goals ftactic => rfl
                          rintro _ fc2 m3' rfl
                          rw [Blocks.get_here]
                          sym =>
                           fsteps_nogrp
                           · ftactic => exact hOutBr (fc2, hl1, hln1, re1, rd, h3, vs3) m3' hs3
                           · ftactic =>
                              have hrd_inc := elimVars_bv_inc hrd_lt (by omega)
                              exact hJout (fc2, hl1, hln1, re1, rd + 1#64, h3, vs3) m3'
                                (by dsimp only; omega) ⟨by omega, hs3⟩
                        intro _ hInBr
                        let InLoopInv : (BitVec 64 × Bool × FullHdr × ArrVals) →
                            Mem 64 → Prop :=
                          fun (hli, _, hi, vsi) mi =>
                            hli.toNat ≤ h0.cur_vars.toNat ∧
                            ElimVarsInv F F0 F_cur hp h0 vs0 R hi vsi mi
                        refine wp_while_state (ts := [i64, .bool])
                          (α := BitVec 64 × Bool × FullHdr × ArrVals)
                          (fun s => (s.1, s.2.1, ()))
                          (fun s => s.2.2.1.fuel.toNat * (h0.cur_vars.toNat + 1) + s.1.toNat)
                          InLoopInv ?_ ?_
                        · intro _ hJin
                          exact hJin (hlp, false, h2, vsp) mp ⟨hhlp_le, hsp⟩
                        rintro _ ⟨hli, rei, hi, vsi⟩ mi ⟨hhli_le, hsi⟩ hJin
                        rw [Blocks.get_here]; dsimp only
                        have hmi := hsi.mem
                        have hcvi : hi.cur_vars = h0.cur_vars := hsi.frame.cur_vars
                        have hmvi : hi.max_vars = h0.max_vars :=
                          congrArg FullHdrCfg.max_vars hsi.frame.cfg
                        sym =>
                         fsteps_nogrp
                         · ftactic => exact hInBr (true, hli, rei, hi, vsi) mi hsi
                         · ftactic =>
                            have hhli_pos : 0 < hli.toNat := by
                              have h1 : (0#64).toNat < hli.toNat := by assumption
                              simpa only [BitVec.toNat_ofNat] using h1
                            have hfu_pos : 0 < hi.fuel.toNat := by
                              have h1 : (0#64).toNat < hi.fuel.toNat := by assumption
                              simpa only [BitVec.toNat_ofNat] using h1
                            have hhli_dec := elimVars_bv_dec hhli_pos
                            clear hmi
                            refine elimVars_call_pop hPop hsi ?_
                            intro v vsp1 mp1 hsp1
                            have hfl_i : hi.flags = h0.flags :=
                              congrArg FullHdrCfg.flags hsi.frame.cfg
                            have hval_i : hi.values = h0.values :=
                              congrArg FullHdrCfg.values hsi.frame.cfg
                            have hmp1_fv := elimVars_carve_fv hsp1
                            rw [hfl_i, hval_i] at hmp1_fv
                            have hfll1 : vsp1.flags.length = h0.max_vars.toNat := by
                              rw [← hmvi]; exact hsp1.lens .flags (by decide)
                            have hvall1 : vsp1.values.length = 2 * h0.max_vars.toNat := by
                              rw [← hmvi]; exact hsp1.lens .values (by decide)
                            sym =>
                             fsteps_nogrp
                             · ftactic =>
                                 exact hJin (hli - 1#64, rei, hi, vsp1) mp1
                                   (by dsimp only; omega) ⟨by omega, hsp1⟩
                             · ftactic =>
                                 exact hJin (hli - 1#64, rei, hi, vsp1) mp1
                                   (by dsimp only; omega) ⟨by omega, hsp1⟩
                             · ftactic =>
                                 exact hJin (hli - 1#64, rei, hi, vsp1) mp1
                                   (by dsimp only; omega) ⟨by omega, hsp1⟩
                             · ftactic =>
                                 exact hJin (hli - 1#64, rei, hi, vsp1) mp1
                                   (by dsimp only; omega) ⟨by omega, hsp1⟩
                             · ftactic =>
                                rename_i pk _ hpk_len _ mpf hmpf
                                have hv_lt : v.toNat < hi.cur_vars.toNat := by
                                  have h1 : ¬ hi.cur_vars.toNat ≤ v.toNat % 2 ^ 64 := by assumption
                                  have := v.isLt; omega
                                have hfu_dec := elimVars_bv_dec hfu_pos
                                rw [← hfl_i, ← hval_i] at hmpf
                                have hspf := elimVars_update_flags_fuel hF hsp1
                                  (by rw [hmvi]; exact hpk_len.trans hfll1) (by omega) hmpf
                                clear hmp1_fv hmpf
                                refine elimVars_call_nbrs hNbrs hspf ?_
                                intro nn vsn mn hnn hsn
                                have hmn := hsn.mem
                                sym =>
                                 fsteps_nogrp
                                 ftactic =>
                                  clear hmn
                                  refine elimVars_call_elimVar hVar hsn hv_lt ?_
                                  intro st hv_h vsv mv hsv hunsv hfu_v
                                  have hmv_m := hsv.mem
                                  sym =>
                                   fsteps_nogrp
                                   · ftactic =>
                                       exact elimVars_finish hQ hsv 20#64 (Or.inr rfl)
                                         (fun _ => hunsv (by assumption))
                                   · ftactic =>
                                       exact elimVars_finish hQ hsv 20#64 (Or.inr rfl)
                                         (fun _ => elimVars_unsat_of_inc hsv (by assumption))
                                   · ftactic =>
                                       exact hInBr (hl, hli - 1#64, rei, hv_h, vsv)
                                         mv hsv
                                   · ftactic =>
                                      clear hmv_m
                                      refine elimVars_call_flush hFl hsv ?_
                                      intro okf hf_h vsf_v mf_v hsf_v hunsf hfu_fl
                                      have hfu_le' : hf_h.fuel.toNat + 1 ≤ hi.fuel.toNat := by
                                        change hv_h.fuel.toNat ≤ (hi.fuel - 1#64).toNat at hfu_v
                                        rw [hfu_fl]; omega
                                      exact elimVars_bve_nbr_wp Γ F hPush F0 F_cur hp h0 hf_h vs0
                                        vsf_v R okf hi.bve_cnt nn (hli - 1#64) rei mf_v Q X _ hQ
                                        (fun hln_e re_e vs_e mk hhln_e hs_e =>
                                          hJin (hln_e, re_e, hf_h, vs_e) mk
                                            (elimVars_lex_dec hfu_le' hhln_e) ⟨hhln_e, hs_e⟩)
                                        (by change nn.toNat ≤ hi.cur_vars.toNat at hnn
                                            rw [← hcvi]; exact hnn)
                                        (by omega) hunsf hsf_v
                         · ftactic => exact hInBr (hl, hli, rei, hi, vsi) mi hsi
                         · ftactic => exact hInBr (hl, hli, rei, hi, vsi) mi hsi
                         · ftactic => exact hInBr (hl, hli, rei, hi, vsi) mi hsi
                         · ftactic => exact hInBr (hl, hli, rei, hi, vsi) mi hsi
             · ftactic =>
                 exact elimVars_finish hQ hs2 20#64 (Or.inr rfl)
                   (fun _ => huns1 (by assumption))
         · ftactic => exact hOutBr (fc, hl, hln, lre, rd, hr, vsr) mr hsr
         · ftactic => exact hOutBr (fc, hl, hln, lre, rd, hr, vsr) mr hsr
         · ftactic => exact hOutBr (fc, hl, hln, lre, rd, hr, vsr) mr hsr
         · ftactic => exact hOutBr (fc, hl, hln, lre, rd, hr, vsr) mr hsr
         · ftactic => exact hOutBr (fc, hl, hln, lre, rd, hr, vsr) mr hsr

/-- Canonical FrameCalc WP soundness proof for `kissat_eliminate_variables`. -/
public theorem kissat_eliminate_variables_wp (Γ : Env)
    (hFwd : Γ.Has "kissat_forward_subsume_during_elimination" forwardSubsumeDuringEliminationSpec)
    (hFl : Γ.Has "kissat_dense_flush_units" denseFlushUnitsSpec)
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (hPop : Γ.Has "kissat_elim_heap_pop" elimHeapPopSpec)
    (hNbrs : Γ.Has "kissat_elim_collect_neighbors" elimCollectNeighborsSpec)
    (hVar : Γ.Has "kissat_eliminate_variable" eliminateVariableSpec) :
    ∀ a m Q X, eliminateVariablesSpec a m Q X →
      Func.wp Γ kissat_eliminate_variables_body a m Q X := by
  rintro ⟨hp, res_lim, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hcap, hl, hw, hlm, htmk, hnd, hcl, hdm, hm, hQ⟩
  exact kissat_eliminate_variables_wp_framed Γ elimEmpFrame elimEmpFrame_ok
    (forwardSubsumeDuringEliminationSpecWith_emp_of_spec hFwd)
    (denseFlushUnitsSpecWith_emp_of_spec hFl) hPush hPop hNbrs
    (eliminateVariableSpecWith_emp_of_spec hVar)
    (hp, res_lim, ()) m Q X
    ⟨h, F0, F_cur, vs, R, hb, hcap, hl, hw, hlm, htmk, hnd, hcl, hdm,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun r h' vs' m' hfr' hb' hl' hw' hlm' htmk' hnd' hmono hr huns hm' =>
        hQ r h' vs' m' hfr' hb' hl' hw' hlm' htmk' hnd' hmono hr huns
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
