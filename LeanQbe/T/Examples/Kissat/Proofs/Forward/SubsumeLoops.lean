/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.SubsumeHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Extracted Loop & Epilogue WP Lemmas for `kissat_forward_subsume_during_elimination`
(`Proofs.Forward.SubsumeLoops`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `public section`.
Provides AST-extracted FrameCalc WP lemmas for the inline flag-clearing, candidate-reactivation,
arena-reactivation, and post-reactivation epilogue blocks of
`kissat_forward_subsume_during_elimination`, with `framecalc.check true` and
`framecalc.canonAddr true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Separation, Uncarve & Postcondition Helpers -/

private theorem sub_sep_swap_fl {P0 P1 P2 P3 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3) m ↔ (P1 ⋆ (P0 ⋆ P2 ⋆ P3)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3) = (P1 ⋆ (P0 ⋆ P2 ⋆ P3)) := by ac_rfl
  rw [heq]

public theorem sub_sep_lr {P0 P1 P2 P3 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ (P1 ⋆ (P2 ⋆ P3))) m ↔ (P0 ⋆ P1 ⋆ P2 ⋆ P3) m := by
  have heq : (P0 ⋆ (P1 ⋆ (P2 ⋆ P3))) = (P0 ⋆ P1 ⋆ P2 ⋆ P3) := by ac_rfl
  rw [heq]

public theorem sub_sep_lr5 {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ (P1 ⋆ (P2 ⋆ (P3 ⋆ P4)))) m ↔ (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4) m := by
  have heq : (P0 ⋆ (P1 ⋆ (P2 ⋆ (P3 ⋆ P4)))) = (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4) := by ac_rfl
  rw [heq]

private theorem sub_sep_fl_first {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4) m ↔ (P1 ⋆ (P0 ⋆ P2 ⋆ P3 ⋆ P4)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4) = (P1 ⋆ (P0 ⋆ P2 ⋆ P3 ⋆ P4)) := by ac_rfl
  rw [heq]

public theorem sub_sep_rr3 {P0 P1 P2 P3 P4 P5 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5) m ↔ (P1 ⋆ P2 ⋆ P3 ⋆ (P0 ⋆ P4 ⋆ P5)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5) = (P1 ⋆ P2 ⋆ P3 ⋆ (P0 ⋆ P4 ⋆ P5)) := by ac_rfl
  rw [heq]

private theorem sub_sep_occ2 {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4) m ↔ (P1 ⋆ P2 ⋆ (P0 ⋆ P3 ⋆ P4)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4) = (P1 ⋆ P2 ⋆ (P0 ⋆ P3 ⋆ P4)) := by ac_rfl
  rw [heq]

private theorem sub_sep_trl3 {P0 P1 P2 P3 P4 P5 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5) m ↔ (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ (P4 ⋆ P5)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5) = (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ (P4 ⋆ P5)) := by ac_rfl
  rw [heq]

public theorem sub_set_flags_from_fl_rr_ar {F : FwdExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} {fl' : List (BitVec 32)}
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hfl' : fl'.length = h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ array (t := i32) h.flags fl' ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆ array (t := i32) h.arena vs.arena ⋆
      F hp h ⋆ (ArrSet h (forwardSubArrs.filter (· ∉ subFlRrArArrs)) vs ⋆ R)) m') :
    SubsumeInv F F0 F_cur hp h0 vs0 R h { vs with flags := fl' } m' := by
  let vs' := { vs with flags := fl' }
  have hmem1 : (Eq (h.At hp) ⋆ ArrSet h forwardSubArrs vs' ⋆ F hp h ⋆ R) m' := by
    rw [ArrSet.carve (h := h) (as := forwardSubArrs) (vs := vs') subFlRrArArrs
      subFlRrArArrs_sub forwardSubArrs_nodup subFlRrArArrs_nodup]
    have hrest : ArrSet h (forwardSubArrs.filter (· ∉ subFlRrArArrs)) vs' =
        ArrSet h (forwardSubArrs.filter (· ∉ subFlRrArArrs)) vs :=
      ArrSet.congr_vals fun a ha => by
        have hnot : a ∉ subFlRrArArrs := by
          simpa [List.mem_filter] using (List.mem_filter.mp ha).2
        cases a <;> first | rfl | exact absurd (by decide) hnot
    rw [hrest]; simp only [subFlRrArArrs, ArrSet.cons, ArrSet.nil, arrset_simp]
    exact sub_sep_arr3.mpr hm'
  rw [ArrSet.carve (h := h) (as := forwardSubArrs) (vs := vs') subFlagsArrs
    subFlagsArrs_sub forwardSubArrs_nodup subFlagsArrs_nodup] at hmem1
  have hrest2 : ArrSet h (forwardSubArrs.filter (· ∉ subFlagsArrs)) vs' =
      ArrSet h (forwardSubArrs.filter (· ∉ subFlagsArrs)) vs :=
    ArrSet.congr_vals fun a ha => by
      have hnot : a ∉ subFlagsArrs := by
        simpa [List.mem_filter] using (List.mem_filter.mp ha).2
      cases a <;> first | rfl | exact absurd (by decide) hnot
  rw [hrest2] at hmem1; simp only [subFlagsArrs, ArrSet.cons, ArrSet.nil, arrset_simp] at hmem1
  exact sub_set_flags hs hfl' (sub_sep_arr1.mp hmem1)

public theorem sub_finish {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]}
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ForwardDenseFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' forwardSubArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' forwardSubArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (r : BitVec 64)
    (hr : r = 1#64 ∨ r = 2#64 ∨ r = 20#64) (huns : r = 20#64 → F0.Unsat) :
    Q (r, ()) m :=
  hQ r h vs m hs.frame hs.bounds hs.lens hs.wit hs.lm hs.nodup hs.refs hr huns hs.gu23 hs.mem

/-! ## 2. Helper 1: `while (v < cv) { fl[v] = fl[v] & (~FL_SUBSUME); v++; }` -/

@[expose] public noncomputable def subClearFlagsAst (flPtr cv : BitVec 64)
    (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js =>
      Blocks.cons
        (fun p =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 .bool (by decide),
            (Arg.var p.fst, Arg.var cv, PUnit.unit)⟩ fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ ⟨OpCode.mul i64,
              (Arg.var p.fst, Arg.imm 4, PUnit.unit)⟩ fun p_2 =>
            Expr.let_ ⟨OpCode.add i64,
              (Arg.var flPtr, Arg.var p_2.fst, PUnit.unit)⟩ fun p_3 =>
            Expr.let_ ⟨OpCode.mul i64,
              (Arg.var p.fst, Arg.imm 4, PUnit.unit)⟩ fun p_4 =>
            Expr.let_ ⟨OpCode.add i64,
              (Arg.var flPtr, Arg.var p_4.fst, PUnit.unit)⟩ fun p_5 =>
            Expr.load (t := i32) (Arg.var p_5.fst) fun ld =>
            Expr.let_ ⟨OpCode.not i32, (Arg.imm 8, PUnit.unit)⟩ fun p_6 =>
            Expr.let_ ⟨OpCode.and i32,
              (Arg.var ld, Arg.var p_6.fst, PUnit.unit)⟩ fun p_7 =>
            Expr.store (t := i32) (Arg.var p_7.fst) (Arg.var p_3.fst)
              (Expr.let_ ⟨OpCode.add i64,
                (Arg.var p.fst, Arg.imm 1, PUnit.unit)⟩ fun p_8 =>
              Expr.jump Js.fst (Arg.var p_8.fst, PUnit.unit)))
            cont)
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, PUnit.unit)

private theorem sub_clear_flags_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (flPtr cv : BitVec 64) (fl0 : List (BitVec 32)) (R_sub : Mem 64 → Prop)
    (cont : Expr Val Cont [i64]) (m0 : Mem 64)
    (hcv : cv.toNat ≤ fl0.length) (hm0 : (array (t := i32) flPtr fl0 ⋆ R_sub) m0)
    (hCont : ∀ (fl' : List (BitVec 32)) (m' : Mem 64),
      fl'.length = fl0.length → (array (t := i32) flPtr fl' ⋆ R_sub) m' → wp Γ Q X cont m') :
    wp Γ Q X (subClearFlagsAst flPtr cv cont) m0 := by
  unfold subClearFlagsAst
  let Inv : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop := fun (v, fl) m =>
    v.toNat ≤ cv.toNat ∧ fl.length = fl0.length ∧ (array (t := i32) flPtr fl ⋆ R_sub) m
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32)) (fun s => s.1)
    (fun s => cv.toNat - s.1.toNat) Inv ?_ ?_
  · intro _ hJ
    sym =>
      fsteps_nogrp
      ftactic => exact hJ (0#64, fl0) m0 ⟨by simp, rfl, hm0⟩
  · rintro _ ⟨v, fl⟩ m ⟨hv_le, hlen, hm⟩ hJ
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hv_lt : v.toNat < cv.toNat := by assumption
          have hv1 : (v + 1).toNat = v.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m' fl' fl'_h _ hm'
              refine hJ (v + 1, fl') m' (by dsimp only; rw [hv1]; omega)
                ⟨by rw [hv1]; omega, by rw [fl'_h, List.length_set]; exact hlen, hm'⟩
      · ftactic => exact hCont fl m hlen hm

public theorem sub_clear_flags_inv {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont [i64]}
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m)
    (hK : ∀ (fl' : List (BitVec 32)) (m' : Mem 64),
      SubsumeInv F F0 F_cur hp h0 vs0 R h { vs with flags := fl' } m' → wp Γ Q X cont m') :
    wp Γ Q X (subClearFlagsAst h.flags h.cur_vars cont) m := by
  have hfl_len : vs.flags.length = h.max_vars.toNat := hs.lens .flags (by decide)
  have hcv : h.cur_vars.toNat ≤ vs.flags.length := by rw [hfl_len]; exact hs.bounds.cur_vars_le
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (as := forwardSubArrs) (vs := vs) subFlagsArrs
    subFlagsArrs_sub forwardSubArrs_nodup subFlagsArrs_nodup] at hm
  simp only [subFlagsArrs, ArrSet.cons, ArrSet.nil, arrset_simp] at hm
  refine sub_clear_flags_wp Γ Q X h.flags h.cur_vars vs.flags _ cont m hcv
    (sub_sep_swap_fl.mp (sub_sep_arr1.mp hm)) ?_
  intro fl' m' hlen' hm'
  exact hK fl' m' (sub_set_flags hs (hlen'.trans hfl_len) (sub_sep_swap_fl.mpr hm'))

/-! ## 3. Helper 2: Post-Reactivation Epilogue (Lines 716-722) -/

@[expose] public noncomputable def subEpilogueAst (hp saved_prop : BitVec 64) (react : Bool) :
    Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 1024, PUnit.unit)⟩ fun p_9 =>
  Expr.load i64 (Arg.var p_9.fst) fun ld_3 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i64 .bool (by decide),
    (Arg.var ld_3, Arg.imm 0, PUnit.unit)⟩ fun p_10 =>
  Expr.jnz (Arg.var p_10.fst) (Expr.ret (Arg.imm 20, PUnit.unit))
    (Expr.call (as := [i64]) (bs := []) "kissat_forward_reconnect_irredundant"
      (Arg.var hp, PUnit.unit) fun _ =>
    Expr.group (sig := [[]])
      (fun _ =>
        Blocks.cons
          (fun _ =>
            Expr.call (as := [i64]) (bs := [.bool]) "kissat_dense_flush_units"
              (Arg.var hp, PUnit.unit) fun p_13 =>
            Expr.jnz (Arg.var p_13.fst)
              (Expr.group (sig := [[i64]])
                (fun _ => Blocks.cons (fun p => Expr.ret (Arg.var p.fst, PUnit.unit)) Blocks.nil)
                fun Js =>
                  Expr.let_ ⟨OpCode.add i64,
                    (Arg.var hp, Arg.imm 1024, PUnit.unit)⟩ fun p_14 =>
                  Expr.load i64 (Arg.var p_14.fst) fun ld =>
                  Expr.let_ ⟨OpCode.cmp CmpOp.ne i64 .bool (by decide),
                    (Arg.var ld, Arg.imm 0, PUnit.unit)⟩ fun p_15 =>
                  Expr.jnz (Arg.var p_15.fst) (Expr.jump Js.fst (Arg.imm 20, PUnit.unit))
                    (Expr.group (sig := [[i64]])
                      (fun _ =>
                        Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, PUnit.unit))
                          Blocks.nil)
                      fun Js =>
                        Expr.jnz (Arg.var react) (Expr.jump Js.fst (Arg.imm 1, PUnit.unit))
                          (Expr.jump Js.fst (Arg.imm 2, PUnit.unit))))
              (Expr.ret (Arg.imm 20, PUnit.unit)))
          Blocks.nil)
      fun Js =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 152, PUnit.unit)⟩ fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld_4 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 .bool (by decide),
          (Arg.var saved_prop, Arg.var ld_4, PUnit.unit)⟩ fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 144, PUnit.unit)⟩ fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld_5 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ule i64 .bool (by decide),
            (Arg.var saved_prop, Arg.var ld_5, PUnit.unit)⟩ fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 152, PUnit.unit)⟩ fun p =>
            Expr.store (t := i64) (Arg.var saved_prop) (Arg.var p.fst)
              (Expr.jump Js.fst PUnit.unit))
            (Expr.jump Js.fst PUnit.unit))
          (Expr.jump Js.fst PUnit.unit))

public theorem sub_epilogue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : FwdExtraFrame} (hF : FwdFrameOk F) {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp saved_prop : BitVec 64} {react : Bool} {h0 hP : FullHdr} {vs0 vsP : ArrVals}
    {R : Mem 64 → Prop} {mP : Mem 64}
    (hRec : Γ.Has "kissat_forward_reconnect_irredundant" (forwardReconnectIrredundantSpecWith F))
    (hFlushU : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    (hdm0 : h0.dense_mode ≠ 0#64)
    (hsP : SubsumeInv F F0 F_cur hp h0 vs0 R hP vsP mP)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ForwardDenseFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' forwardSubArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' forwardSubArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (subEpilogueAst hp saved_prop react) mP := by
  unfold subEpilogueAst
  have hmP := hsP.mem
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact sub_finish hQ hsP 20#64 (Or.inr (Or.inr rfl))
          (fun _ => hsP.unsat_of_inc (by assumption))
    · ftactic =>
        clear hmP
        refine sub_call_reconnect hRec hsP hdm0 ?_
        intro hP1 vsP1 mP1 hsP1 _
        let SpInv : (FullHdr × ArrVals) → Mem 64 → Prop := fun (hS, vsS) mS =>
          SubsumeInv F F0 F_cur hp h0 vs0 R hS vsS mS
        refine wp_join_state0 (α := FullHdr × ArrVals) SpInv ?_ ?_
        · rintro _ ⟨hS, vsS⟩ mS hsS
          rw [Blocks.get_here]
          refine sub_call_flush_units hFlushU hsS hdm0 ?_
          intro ok3 hF1 vsF1 mF1 hsF1 huns3
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join_state1 (t := i64) (α := BitVec 64) id
                  (fun r m' => m' = mF1 ∧ (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) ∧
                    (r = 20#64 → F0.Unsat)) ?_ ?_
                · rintro _ r m' ⟨rfl, hr, huns⟩
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic => exact sub_finish hQ hsF1 r hr huns
                · intro _ _
                  have hmF1 := hsF1.mem
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact ⟨rfl, Or.inr (Or.inr rfl),
                          fun _ => hsF1.unsat_of_inc (by assumption)⟩
                    · ftactic =>
                        refine wp_join_state1 (t := i64) (α := BitVec 64) id
                          (fun r m' => m' = mF1 ∧ (r = 1#64 ∨ r = 2#64)) ?_ ?_
                        · rintro _ r m' ⟨hm', hr⟩
                          cases hm'; rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact ⟨rfl, by
                                rcases hr with rfl | rfl
                                · exact Or.inl rfl
                                · exact Or.inr (Or.inl rfl),
                               fun h => by rcases hr with rfl | rfl <;> cases h⟩
                        · intro _ _
                          cases react with
                          | true =>
                              sym =>
                                fsteps_nogrp
                                ftactic => exact ⟨rfl, Or.inl rfl⟩
                          | false =>
                              sym =>
                                fsteps_nogrp
                                ftactic => exact ⟨rfl, Or.inr rfl⟩
            · ftactic =>
                have hf : ok3 = false := by
                  cases ok3 with | false => rfl | true => contradiction
                exact sub_finish hQ hsF1 20#64 (Or.inr (Or.inr rfl)) (fun _ => huns3 hf)
        · intro _ hSp
          have hmP1 := hsP1.mem
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i mP1' hmP1'
                have hsp_le : saved_prop.toNat ≤ hP1.trail_end.toNat := by assumption
                exact hSp (hP1.set_propagated saved_prop, vsP1) mP1'
                  (sub_set_propagated hF saved_prop hsP1 hsp_le (sub_sep_lr.mp hmP1'))
            · ftactic => exact hSp (hP1, vsP1) mP1 hsP1
            · ftactic => exact hSp (hP1, vsP1) mP1 hsP1

/-! ## 4. Helper 3: Candidate Reactivation Loop `q < ncand` (Lines 658-674) -/

@[expose] public noncomputable def subReactRrAst (flPtr rrPtr arPtr cv ncand i_init : BitVec 64)
    (react_init : Bool) (cont : Bool → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[.bool, i64]])
    (fun Js_3 =>
      Blocks.cons
        (fun p_18 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 .bool (by decide),
            (Arg.var p_18.snd.fst, Arg.var ncand, PUnit.unit)⟩ fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ ⟨OpCode.mul i64,
              (Arg.var p_18.snd.fst, Arg.imm 4, PUnit.unit)⟩ fun p =>
            Expr.let_ ⟨OpCode.add i64,
              (Arg.var rrPtr, Arg.var p.fst, PUnit.unit)⟩ fun p =>
            Expr.load i32 (Arg.var p.fst) fun ld_4 =>
            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_4, PUnit.unit)⟩ fun p =>
            Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, PUnit.unit)⟩ fun p =>
            Expr.let_ ⟨OpCode.add i64,
              (Arg.var arPtr, Arg.var p.fst, PUnit.unit)⟩ fun p =>
            Expr.load i32 (Arg.var p.fst) fun ld_5 =>
            Expr.group (sig := [[.bool]])
              (fun _ =>
                Blocks.cons
                  (fun p =>
                    Expr.let_ ⟨OpCode.add i64,
                      (Arg.var p_18.snd.fst, Arg.imm 1, PUnit.unit)⟩ fun p_19 =>
                    Expr.jump Js_3.fst (Arg.var p.fst, Arg.var p_19.fst, PUnit.unit))
                  Blocks.nil)
              fun Js =>
                Expr.let_ ⟨OpCode.and i32,
                  (Arg.var ld_5, Arg.imm 524288, PUnit.unit)⟩ fun p =>
                Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 .bool (by decide),
                  (Arg.var p.fst, Arg.imm 0, PUnit.unit)⟩ fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_4, PUnit.unit)⟩ fun p =>
                  Expr.let_ ⟨OpCode.add i64,
                    (Arg.var p.fst, Arg.imm 2, PUnit.unit)⟩ fun p =>
                  Expr.let_ ⟨OpCode.mul i64,
                    (Arg.var p.fst, Arg.imm 4, PUnit.unit)⟩ fun p =>
                  Expr.let_ ⟨OpCode.add i64,
                    (Arg.var arPtr, Arg.var p.fst, PUnit.unit)⟩ fun p =>
                  Expr.load i32 (Arg.var p.fst) fun ld_6 =>
                  Expr.group (sig := [[.bool, i32]])
                    (fun Js_4 =>
                      Blocks.cons
                        (fun p =>
                          Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 .bool (by decide),
                            (Arg.var p.snd.fst, Arg.var ld_6, PUnit.unit)⟩ fun p_19 =>
                          Expr.jnz (Arg.var p_19.fst)
                            (Expr.let_ ⟨OpCode.zext 32 64,
                              (Arg.var ld_4, PUnit.unit)⟩ fun p_20 =>
                            Expr.let_ ⟨OpCode.add i64,
                              (Arg.var p_20.fst, Arg.imm 3, PUnit.unit)⟩ fun p_21 =>
                            Expr.let_ ⟨OpCode.zext 32 64,
                              (Arg.var p.snd.fst, PUnit.unit)⟩ fun p_22 =>
                            Expr.let_ ⟨OpCode.add i64,
                              (Arg.var p_21.fst, Arg.var p_22.fst, PUnit.unit)⟩ fun p_23 =>
                            Expr.let_ ⟨OpCode.mul i64,
                              (Arg.var p_23.fst, Arg.imm 4, PUnit.unit)⟩ fun p_24 =>
                            Expr.let_ ⟨OpCode.add i64,
                              (Arg.var arPtr, Arg.var p_24.fst, PUnit.unit)⟩ fun p_25 =>
                            Expr.load i32 (Arg.var p_25.fst) fun ld_7 =>
                            Expr.let_ ⟨OpCode.lshr i32,
                              (Arg.var ld_7, Arg.imm 1, PUnit.unit)⟩ fun p_26 =>
                            Expr.group (sig := [[.bool]])
                              (fun _ =>
                                Blocks.cons
                                  (fun p_27 =>
                                    Expr.let_ ⟨OpCode.add i32,
                                      (Arg.var p.snd.fst, Arg.imm 1, PUnit.unit)⟩ fun p =>
                                    Expr.jump Js_4.fst (Arg.var p_27.fst, Arg.var p.fst,
                                      PUnit.unit))
                                  Blocks.nil)
                              fun Js =>
                                Expr.let_ ⟨OpCode.zext 32 64,
                                  (Arg.var p_26.fst, PUnit.unit)⟩ fun p_27 =>
                                Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 .bool (by decide),
                                  (Arg.var p_27.fst, Arg.var cv, PUnit.unit)⟩ fun p_28 =>
                                Expr.jnz (Arg.var p_28.fst)
                                  (Expr.let_ ⟨OpCode.zext 32 64,
                                    (Arg.var p_26.fst, PUnit.unit)⟩ fun p_29 =>
                                  Expr.let_ ⟨OpCode.mul i64,
                                    (Arg.var p_29.fst, Arg.imm 4, PUnit.unit)⟩ fun p_30 =>
                                  Expr.let_ ⟨OpCode.add i64,
                                    (Arg.var flPtr, Arg.var p_30.fst, PUnit.unit)⟩
                                    fun p_31 =>
                                  Expr.load i32 (Arg.var p_31.fst) fun ld_8 =>
                                  Expr.let_ ⟨OpCode.and i32,
                                    (Arg.var ld_8, Arg.imm 8, PUnit.unit)⟩ fun p_32 =>
                                  Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 .bool (by decide),
                                    (Arg.var p_32.fst, Arg.imm 0, PUnit.unit)⟩ fun p_33 =>
                                  Expr.jnz (Arg.var p_33.fst)
                                    (Expr.let_ ⟨OpCode.zext 32 64,
                                      (Arg.var p_26.fst, PUnit.unit)⟩ fun p =>
                                    Expr.let_ ⟨OpCode.mul i64,
                                      (Arg.var p.fst, Arg.imm 4, PUnit.unit)⟩ fun p =>
                                    Expr.let_ ⟨OpCode.add i64,
                                      (Arg.var flPtr, Arg.var p.fst, PUnit.unit)⟩ fun p =>
                                    Expr.let_ ⟨OpCode.zext 32 64,
                                      (Arg.var p_26.fst, PUnit.unit)⟩ fun p_34 =>
                                    Expr.let_ ⟨OpCode.mul i64,
                                      (Arg.var p_34.fst, Arg.imm 4, PUnit.unit)⟩
                                      fun p_35 =>
                                    Expr.let_ ⟨OpCode.add i64,
                                      (Arg.var flPtr, Arg.var p_35.fst, PUnit.unit)⟩
                                      fun p_36 =>
                                    Expr.load i32 (Arg.var p_36.fst) fun ld =>
                                    Expr.let_ ⟨OpCode.or i32,
                                      (Arg.var ld, Arg.imm 8, PUnit.unit)⟩ fun p_37 =>
                                    Expr.store (t := i32) (Arg.var p_37.fst) (Arg.var p.fst)
                                      (Expr.jump Js.fst (Arg.imm true, PUnit.unit)))
                                    (Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
                                  (Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
                            (Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
                        Blocks.nil)
                    fun Js => Expr.jump Js.fst (Arg.var p_18.fst, Arg.imm 0, PUnit.unit))
                  (Expr.jump Js.fst (Arg.var p_18.fst, PUnit.unit)))
            (cont p_18.fst))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.var react_init, Arg.var i_init, PUnit.unit)

public theorem sub_react_rr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {flPtr rrPtr arPtr cv ncand i_init : BitVec 64} {react_init : Bool}
    {fl0 rr ar : List (BitVec 32)} {alen : Nat} {R_sub : Mem 64 → Prop}
    {cont : Bool → Expr Val Cont [i64]} {m0 : Mem 64}
    (hcv : cv.toNat ≤ fl0.length) (hi_le : i_init.toNat ≤ ncand.toNat)
    (hnc_rr : ncand.toNat ≤ rr.length) (hnc_lt : ncand.toNat < 2 ^ 62)
    (hal_ar : alen ≤ ar.length)
    (hrefs : ∀ i < ncand.toNat,
      (rr[i]?.getD 0#32).toNat + 3 ≤ alen ∧
      (rr[i]?.getD 0#32).toNat + 3 + arenaClauseSize ar (rr[i]?.getD 0#32).toNat ≤ alen)
    (hm0 : (array (t := i32) flPtr fl0 ⋆ array (t := i32) rrPtr rr ⋆
      array (t := i32) arPtr ar ⋆ R_sub) m0)
    (hCont : ∀ (react' : Bool) (fl' : List (BitVec 32)) (m' : Mem 64),
      fl'.length = fl0.length →
      (array (t := i32) flPtr fl' ⋆ array (t := i32) rrPtr rr ⋆
        array (t := i32) arPtr ar ⋆ R_sub) m' →
      wp Γ Q X (cont react') m') :
    wp Γ Q X (subReactRrAst flPtr rrPtr arPtr cv ncand i_init react_init cont) m0 := by
  unfold subReactRrAst
  let Inv : (Bool × BitVec 64 × List (BitVec 32)) → Mem 64 → Prop := fun (_r, qv, flQ) mQ =>
    qv.toNat ≤ ncand.toNat ∧ flQ.length = fl0.length ∧
    (array (t := i32) flPtr flQ ⋆ array (t := i32) rrPtr rr ⋆
      array (t := i32) arPtr ar ⋆ R_sub) mQ
  let JInv : (Bool × List (BitVec 32)) → Mem 64 → Prop := fun (_r, flJ) mJ =>
    flJ.length = fl0.length ∧
    (array (t := i32) flPtr flJ ⋆ array (t := i32) rrPtr rr ⋆
      array (t := i32) arPtr ar ⋆ R_sub) mJ
  refine wp_while_state (ts := [.bool, i64]) (α := Bool × BitVec 64 × List (BitVec 32))
    (fun s => (s.1, s.2.1, ())) (fun s => ncand.toNat - s.2.1.toNat) Inv ?_ ?_
  · intro _ hJ
    sym =>
      fsteps_nogrp
      ftactic => exact hJ (react_init, i_init, fl0) m0 ⟨hi_le, rfl, hm0⟩
  · rintro _ ⟨reactQ, qv, flQ⟩ mQ ⟨hqv_le, hflQ_len, hmQ⟩ hJ
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hqv_lt : qv.toNat < ncand.toNat := by assumption
          have hqv_rr : qv.toNat < rr.length := by omega
          have hqwf := hrefs qv.toNat hqv_lt
          rw [List.getElem?_eq_getElem hqv_rr, Option.getD_some] at hqwf
          have hqcr_lt : (rr[qv.toNat]).toNat < ar.length := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state1 (t := .bool) (α := Bool × List (BitVec 32))
                (fun s => s.1) JInv ?_ ?_
              · rintro _ ⟨reactQ', flQ'⟩ mQ' ⟨hflQ'_len, hmQ'⟩
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have hqv1 : (qv + 1).toNat = qv.toNat + 1 := by grind (instances := 0)
                    exact hJ (reactQ', qv + 1, flQ') mQ' (by dsimp only; rw [hqv1]; omega)
                      ⟨by rw [hqv1]; omega, hflQ'_len, hmQ'⟩
              · intro _ hQJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hqsz_lt : (rr[qv.toNat]).toNat + 2 < ar.length := by omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          let qsz := ar[(rr[qv.toNat]).toNat + 2]
                          have hqsz_eq : qsz.toNat = arenaClauseSize ar (rr[qv.toNat]).toNat := by
                            unfold arenaClauseSize
                            rw [List.getElem?_eq_getElem hqsz_lt, Option.getD_some]
                          let KInv : (Bool × BitVec 32 × List (BitVec 32)) → Mem 64 → Prop :=
                            fun (_r, qk, flK) mK =>
                              qk.toNat ≤ qsz.toNat ∧ JInv (_r, flK) mK
                          refine wp_while_state (ts := [.bool, i32])
                            (α := Bool × BitVec 32 × List (BitVec 32))
                            (fun s => (s.1, s.2.1, ())) (fun s => qsz.toNat - s.2.1.toNat)
                            KInv ?_ ?_
                          · intro _ hQk
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact hQk (reactQ, 0#32, flQ) mQ ⟨Nat.zero_le _, hflQ_len, hmQ⟩
                          · rintro _ ⟨reactK, qk, flK⟩ mK ⟨hqk_le, hflK_len, hmK⟩ hQk
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hqk_lt : qk.toNat < qsz.toNat := by assumption
                                  have hl_lt : (rr[qv.toNat]).toNat + 3 + qk.toNat < ar.length :=
                                    by omega
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_join_state1 (t := .bool)
                                        (α := Bool × List (BitVec 32)) (fun s => s.1) JInv ?_ ?_
                                      · rintro _ ⟨reactK', flK'⟩ mK' ⟨hflK'_len, hmK'⟩
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            have hqk1 : (qk + 1).toNat = qk.toNat + 1 := by
                                              grind (instances := 0)
                                            exact hQk (reactK', qk + 1, flK') mK'
                                              (by dsimp only; rw [hqk1]; omega)
                                              ⟨by rw [hqk1]; omega, hflK'_len, hmK'⟩
                                      · intro _ hK1
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              rename_i mK' flK' flK'_h _ hmK'
                                              exact hK1 (true, flK') mK'
                                                ⟨by rw [flK'_h, List.length_set]; exact hflK_len,
                                                 sub_sep_lr.mp hmK'⟩
                                          · ftactic =>
                                              exact hK1 (reactK, flK) mK ⟨hflK_len, hmK⟩
                                          · ftactic =>
                                              exact hK1 (reactK, flK) mK ⟨hflK_len, hmK⟩
                              · ftactic => exact hQJ (reactK, flK) mK ⟨hflK_len, hmK⟩
                  · ftactic => exact hQJ (reactQ, flQ) mQ ⟨hflQ_len, hmQ⟩
      · ftactic => exact hCont reactQ flQ mQ hflQ_len hmQ

/-! ## 5. Helper 4: Literal-Flag Reactivation & Arena `PH_SUBSUME` Loop (Lines 675-712) -/

@[expose] public noncomputable def subReactLitFlagAst
    (flPtr cv : BitVec 64) (_lk lv : BitVec 32) (react : Bool)
    (cont : Bool → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[.bool]])
    (fun _ => Blocks.cons (fun p => cont p.fst) Blocks.nil)
    fun Js =>
      Expr.let_ ⟨OpCode.zext 32 64, (Arg.var lv, PUnit.unit)⟩ fun p_46 =>
      Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 .bool (by decide),
        (Arg.var p_46.fst, Arg.var cv, PUnit.unit)⟩ fun p_47 =>
      Expr.jnz (Arg.var p_47.fst)
        (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var lv, PUnit.unit)⟩ fun p_48 =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var p_48.fst, Arg.imm 4, PUnit.unit)⟩ fun p_49 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var flPtr, Arg.var p_49.fst, PUnit.unit)⟩ fun p_50 =>
        Expr.load i32 (Arg.var p_50.fst) fun ld =>
        Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 8, PUnit.unit)⟩ fun p_51 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 .bool (by decide),
          (Arg.var p_51.fst, Arg.imm 0, PUnit.unit)⟩ fun p_52 =>
        Expr.jnz (Arg.var p_52.fst)
          (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var lv, PUnit.unit)⟩ fun p =>
          Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, PUnit.unit)⟩ fun p =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var flPtr, Arg.var p.fst, PUnit.unit)⟩ fun p =>
          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var lv, PUnit.unit)⟩ fun p_53 =>
          Expr.let_ ⟨OpCode.mul i64, (Arg.var p_53.fst, Arg.imm 4, PUnit.unit)⟩ fun p_54 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var flPtr, Arg.var p_54.fst, PUnit.unit)⟩ fun p_55 =>
          Expr.load i32 (Arg.var p_55.fst) fun ld2 =>
          Expr.let_ ⟨OpCode.or i32, (Arg.var ld2, Arg.imm 8, PUnit.unit)⟩ fun p_56 =>
          Expr.store (t := i32) (Arg.var p_56.fst) (Arg.var p.fst)
            (Expr.jump Js.fst (Arg.imm true, PUnit.unit)))
          (Expr.jump Js.fst (Arg.var react, PUnit.unit)))
        (Expr.jump Js.fst (Arg.var react, PUnit.unit))

private theorem sub_react_lit_flag_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {flPtr cv : BitVec 64} {lk lv : BitVec 32} {react : Bool}
    {fl : List (BitVec 32)} {R_sub : Mem 64 → Prop}
    {cont : Bool → Expr Val Cont [i64]} {m : Mem 64}
    (hcv : cv.toNat ≤ fl.length) (hm : (array (t := i32) flPtr fl ⋆ R_sub) m)
    (hCont : ∀ (react' : Bool) (fl' : List (BitVec 32)) (m' : Mem 64),
      fl'.length = fl.length → (array (t := i32) flPtr fl' ⋆ R_sub) m' →
      wp Γ Q X (cont react') m') :
    wp Γ Q X (subReactLitFlagAst flPtr cv lk lv react cont) m := by
  unfold subReactLitFlagAst
  let OutInv : (Bool × List (BitVec 32)) → Mem 64 → Prop := fun (_r, fl') m' =>
    fl'.length = fl.length ∧ (array (t := i32) flPtr fl' ⋆ R_sub) m'
  refine wp_join_state1 (t := .bool) (α := Bool × List (BitVec 32)) (fun s => s.1) OutInv ?_ ?_
  · rintro _ ⟨react', fl'⟩ m' ⟨hlen', hm'⟩
    rw [Blocks.get_here]; dsimp only
    exact hCont react' fl' m' hlen' hm'
  · intro _ hOut
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i m' fl' fl'_h _ hm'
          exact hOut (true, fl') m' ⟨by rw [fl'_h, List.length_set], hm'⟩
      · ftactic => exact hOut (react, fl) m ⟨rfl, hm⟩
      · ftactic => exact hOut (react, fl) m ⟨rfl, hm⟩

@[expose] public noncomputable def subReactArenaAst
    (hp flPtr arPtr cv : BitVec 64) (react_init : Bool)
    (cont : Bool → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[.bool, i64]])
    (fun Js_4 =>
      Blocks.cons
        (fun p =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 48, PUnit.unit)⟩ fun p_19 =>
          Expr.load i64 (Arg.var p_19.fst) fun ld_4 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 .bool (by decide),
            (Arg.var p.snd.fst, Arg.var ld_4, PUnit.unit)⟩ fun p_20 =>
          Expr.jnz (Arg.var p_20.fst)
            (Expr.let_ ⟨OpCode.mul i64,
              (Arg.var p.snd.fst, Arg.imm 4, PUnit.unit)⟩ fun p_21 =>
            Expr.let_ ⟨OpCode.add i64,
              (Arg.var arPtr, Arg.var p_21.fst, PUnit.unit)⟩ fun p_22 =>
            Expr.load i32 (Arg.var p_22.fst) fun ld_5 =>
            Expr.let_ ⟨OpCode.add i64,
              (Arg.var p.snd.fst, Arg.imm 2, PUnit.unit)⟩ fun p_23 =>
            Expr.let_ ⟨OpCode.mul i64,
              (Arg.var p_23.fst, Arg.imm 4, PUnit.unit)⟩ fun p_24 =>
            Expr.let_ ⟨OpCode.add i64,
              (Arg.var arPtr, Arg.var p_24.fst, PUnit.unit)⟩ fun p_25 =>
            Expr.load i32 (Arg.var p_25.fst) fun ld_6 =>
            Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p.snd.fst, PUnit.unit)⟩ fun p_26 =>
            Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
              (Arg.var hp, Arg.var p_26.fst, PUnit.unit) fun p_27 =>
            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_27.fst, PUnit.unit)⟩ fun p_28 =>
            Expr.group (sig := [[.bool]])
              (fun _ =>
                Blocks.cons
                  (fun p_r => Expr.jump Js_4.fst (Arg.var p_r.fst, Arg.var p_28.fst, PUnit.unit))
                  Blocks.nil)
              fun Js =>
                Expr.let_ ⟨OpCode.and i32,
                  (Arg.var ld_5, Arg.imm 16777216, PUnit.unit)⟩ fun p_29 =>
                Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 .bool (by decide),
                  (Arg.var p_29.fst, Arg.imm 0, PUnit.unit)⟩ fun p_30 =>
                Expr.jnz (Arg.var p_30.fst)
                  (Expr.let_ ⟨OpCode.mul i64,
                    (Arg.var p.snd.fst, Arg.imm 4, PUnit.unit)⟩ fun p_31 =>
                  Expr.let_ ⟨OpCode.add i64,
                    (Arg.var arPtr, Arg.var p_31.fst, PUnit.unit)⟩ fun p_32 =>
                  Expr.let_ ⟨OpCode.not i32, (Arg.imm 16777216, PUnit.unit)⟩ fun p_33 =>
                  Expr.let_ ⟨OpCode.and i32,
                    (Arg.var ld_5, Arg.var p_33.fst, PUnit.unit)⟩ fun p_34 =>
                  Expr.store (t := i32) (Arg.var p_34.fst) (Arg.var p_32.fst)
                    (Expr.group (sig := [[.bool]])
                      (fun _ =>
                        Blocks.cons (fun p_g => Expr.jump Js.fst (Arg.var p_g.fst, PUnit.unit))
                          Blocks.nil)
                      fun Js_g =>
                        Expr.let_ ⟨OpCode.and i32,
                          (Arg.var ld_5, Arg.imm 524288, PUnit.unit)⟩ fun p_35 =>
                        Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 .bool (by decide),
                          (Arg.var p_35.fst, Arg.imm 0, PUnit.unit)⟩ fun p_36 =>
                        Expr.jnz (Arg.var p_36.fst)
                          (Expr.group (sig := [[.bool, i32]])
                            (fun Js_5 =>
                              Blocks.cons
                                (fun p_37 =>
                                  Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 .bool (by decide),
                                    (Arg.var p_37.snd.fst, Arg.var ld_6, PUnit.unit)⟩
                                    fun p_38 =>
                                  Expr.jnz (Arg.var p_38.fst)
                                    (Expr.let_ ⟨OpCode.add i64,
                                      (Arg.var p.snd.fst, Arg.imm 3, PUnit.unit)⟩
                                      fun p_a =>
                                    Expr.let_ ⟨OpCode.zext 32 64,
                                      (Arg.var p_37.snd.fst, PUnit.unit)⟩ fun p_39 =>
                                    Expr.let_ ⟨OpCode.add i64,
                                      (Arg.var p_a.fst, Arg.var p_39.fst, PUnit.unit)⟩
                                      fun p_b =>
                                    Expr.let_ ⟨OpCode.mul i64,
                                      (Arg.var p_b.fst, Arg.imm 4, PUnit.unit)⟩ fun p_c =>
                                    Expr.let_ ⟨OpCode.add i64,
                                      (Arg.var arPtr, Arg.var p_c.fst, PUnit.unit)⟩
                                      fun p_d =>
                                    Expr.load i32 (Arg.var p_d.fst) fun ld_7 =>
                                    Expr.let_ ⟨OpCode.lshr i32,
                                      (Arg.var ld_7, Arg.imm 1, PUnit.unit)⟩ fun p_lv =>
                                    subReactLitFlagAst flPtr cv ld_7 p_lv.fst p_37.fst fun r' =>
                                      Expr.let_ ⟨OpCode.add i32,
                                        (Arg.var p_37.snd.fst, Arg.imm 1, PUnit.unit)⟩
                                        fun p_40 =>
                                      Expr.jump Js_5.fst (Arg.var r', Arg.var p_40.fst, PUnit.unit))
                                    (Expr.jump Js_g.fst (Arg.var p_37.fst, PUnit.unit)))
                                Blocks.nil)
                            fun Js_5 =>
                              Expr.jump Js_5.fst (Arg.var p.fst, Arg.imm 0, PUnit.unit))
                          (Expr.group (sig := [[.bool]])
                            (fun _ =>
                              Blocks.cons (fun p_e => Expr.jump Js_g.fst (Arg.var p_e.fst,
                                PUnit.unit)) Blocks.nil)
                            fun Js_e =>
                              Expr.let_ ⟨OpCode.cmp CmpOp.uge i32 .bool (by decide),
                                (Arg.var ld_6, Arg.imm 2, PUnit.unit)⟩ fun p_37 =>
                              Expr.jnz (Arg.var p_37.fst)
                                (Expr.let_ ⟨OpCode.add i64,
                                  (Arg.var p.snd.fst, Arg.imm 3, PUnit.unit)⟩ fun p_38 =>
                                Expr.let_ ⟨OpCode.mul i64,
                                  (Arg.var p_38.fst, Arg.imm 4, PUnit.unit)⟩ fun p_39 =>
                                Expr.let_ ⟨OpCode.add i64,
                                  (Arg.var arPtr, Arg.var p_39.fst, PUnit.unit)⟩
                                  fun p_40 =>
                                Expr.load i32 (Arg.var p_40.fst) fun ld_7 =>
                                Expr.let_ ⟨OpCode.add i64,
                                  (Arg.var p.snd.fst, Arg.imm 4, PUnit.unit)⟩ fun p_41 =>
                                Expr.let_ ⟨OpCode.mul i64,
                                  (Arg.var p_41.fst, Arg.imm 4, PUnit.unit)⟩ fun p_42 =>
                                Expr.let_ ⟨OpCode.add i64,
                                  (Arg.var arPtr, Arg.var p_42.fst, PUnit.unit)⟩
                                  fun p_43 =>
                                Expr.load i32 (Arg.var p_43.fst) fun ld_8 =>
                                Expr.let_ ⟨OpCode.lshr i32,
                                  (Arg.var ld_7, Arg.imm 1, PUnit.unit)⟩ fun p_44 =>
                                Expr.let_ ⟨OpCode.lshr i32,
                                  (Arg.var ld_8, Arg.imm 1, PUnit.unit)⟩ fun p_45 =>
                                subReactLitFlagAst flPtr cv ld_7 p_44.fst p.fst fun r1 =>
                                  subReactLitFlagAst flPtr cv ld_8 p_45.fst r1 fun r2 =>
                                    Expr.jump Js_e.fst (Arg.var r2, PUnit.unit))
                                (Expr.jump Js_e.fst (Arg.var p.fst, PUnit.unit)))))
                  (Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
            (cont p.fst))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.var react_init, Arg.imm 0, PUnit.unit)

public theorem sub_react_arena_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {react_init : Bool} {h0 hE : FullHdr} {vs0 vs1 : ArrVals}
    {R : Mem 64 → Prop} {cont : Bool → Expr Val Cont [i64]} {m1 : Mem 64}
    (hNext : Γ.Has "kissat_arena_next" (arenaNextSpecWith F))
    (hs1 : SubsumeInv F F0 F_cur hp h0 vs0 R hE vs1 m1)
    (hCont : ∀ (react' : Bool) (vs' : ArrVals) (m' : Mem 64),
      SubsumeInv F F0 F_cur hp h0 vs0 R hE vs' m' → wp Γ Q X (cont react') m') :
    wp Γ Q X (subReactArenaAst hp hE.flags hE.arena hE.cur_vars react_init cont) m1 := by
  unfold subReactArenaAst
  let ArInv : (Bool × BitVec 64 × ArrVals) → Mem 64 → Prop := fun (_r, pv, vsA) mA =>
    pv.toNat ≤ hE.arena_len.toNat ∧
    (pv.toNat < hE.arena_len.toNat → pv.toNat ∈ arenaClauseRefs vsA.arena hE.arena_len.toNat) ∧
    SubsumeInv F F0 F_cur hp h0 vs0 R hE vsA mA
  refine wp_while_state (ts := [.bool, i64]) (α := Bool × BitVec 64 × ArrVals)
    (fun s => (s.1, s.2.1, ())) (fun s => hE.arena_len.toNat - s.2.1.toNat) ArInv ?_ ?_
  · intro _ hA
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hA (react_init, 0#64, vs1) m1
          ⟨Nat.zero_le _, fun hpos => arenaClauseRefs_zero_mem hs1.wit.arena hpos, hs1⟩
  · rintro _ ⟨reactA, pv, vsA⟩ mA ⟨hpv_le, hpv_mem, hsA⟩ hA
    rw [Blocks.get_here]; dsimp only
    have hmA := hsA.mem
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hpv_lt : pv.toNat < hE.arena_len.toNat := by assumption
          have hpv_ref := hpv_mem hpv_lt
          have hpwf := hsA.wit.arena.refs_wf _ hpv_ref
          have harA_len : vsA.arena.length = hE.arena_cap.toNat := hsA.lens .arena (by decide)
          have hflA_len : vsA.flags.length = hE.max_vars.toNat := hsA.lens .flags (by decide)
          have hcvA : hE.cur_vars.toNat ≤ hE.max_vars.toNat := hsA.bounds.cur_vars_le
          have hale := hsA.bounds.arena_len_le
          have hpv_ar : pv.toNat < vsA.arena.length := by omega
          have hpv2_ar : pv.toNat + 2 < vsA.arena.length := by omega
          have hmA_c := hsA.mem
          rw [ArrSet.carve (h := hE) (as := forwardSubArrs) (vs := vsA) subFlArArrs
            subFlArArrs_sub forwardSubArrs_nodup subFlArArrs_nodup] at hmA_c
          simp only [subFlArArrs, ArrSet.cons, ArrSet.nil, arrset_simp] at hmA_c
          have hmA_2 := sub_sep_arr2.mp hmA_c
          clear hmA hmA_c
          sym =>
            fsteps_nogrp
            ftactic =>
              clear hmA_2
              refine sub_call_arena_next hNext hsA ?_
              have hpv32 : (pv.setWidth 32).toNat = pv.toNat := bv64_setWidth32_toNat (by
                have hcap := hsA.bounds.arena_cap_lt; unfold dimacsBound at hcap; omega)
              have hnp_lt32 :
                  arenaNextOff vsA.arena hE.arena_len.toNat (pv.setWidth 32).toNat < 2 ^ 32 := by
                rw [hpv32]; have hcap := hsA.bounds.arena_cap_lt; unfold dimacsBound at hcap; omega
              have hnp_bv : (BitVec.ofNat 32 (arenaNextOff vsA.arena hE.arena_len.toNat
                  (pv.setWidth 32).toNat)).toNat =
                  arenaNextOff vsA.arena hE.arena_len.toNat pv.toNat := by
                rw [bv32_ofNat_toNat hnp_lt32, hpv32]
              have hnp_mem : arenaNextOff vsA.arena hE.arena_len.toNat pv.toNat =
                  hE.arena_len.toNat ∨
                  arenaNextOff vsA.arena hE.arena_len.toNat pv.toNat ∈
                    arenaClauseRefs vsA.arena hE.arena_len.toNat :=
                arenaScanRefs_next_mem (by omega) hpv_ref
                  (fun x hx => (hsA.wit.arena.refs_wf x hx).2.2.2.2)
              sym =>
                fsteps_nogrp
                ftactic =>
                  let AJInv : (Bool × ArrVals) → Mem 64 → Prop := fun (_r, vsA') mA' =>
                    SubsumeInv F F0 F_cur hp h0 vs0 R hE vsA' mA'
                  refine wp_join_state1 (t := .bool) (α := Bool × ArrVals) (fun s => s.1)
                    AJInv ?_ ?_
                  · rintro _ ⟨reactA', vsA'⟩ mA' hsA'
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine hA (reactA', _, vsA') mA' (by
                          dsimp only
                          change hE.arena_len.toNat - (BitVec.ofNat 32 _).toNat < _
                          rw [hnp_bv]; omega)
                          ⟨by
                             change (BitVec.ofNat 32 _).toNat ≤ _
                             rw [hnp_bv]; exact hpwf.2.2.2.1,
                           fun hlt' => by
                             change (BitVec.ofNat 32 _).toNat < _ at hlt'
                             change (BitVec.ofNat 32 _).toNat ∈ _
                             rw [hnp_bv] at hlt' ⊢
                             rcases hnp_mem with heq | hmem
                             · omega
                             · rwa [hsA'.refs, ← hsA.refs],
                           hsA'⟩
                  · intro _ hAJ
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hmA_c2 := hsA.mem
                          rw [ArrSet.carve (h := hE) (as := forwardSubArrs) (vs := vsA) subFlArArrs
                            subFlArArrs_sub forwardSubArrs_nodup subFlArArrs_nodup] at hmA_c2
                          simp only [subFlArArrs, ArrSet.cons, ArrSet.nil, arrset_simp] at hmA_c2
                          have hmA_2b := sub_sep_arr2.mp hmA_c2
                          clear hmA_c2
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i mA1 ar1 ar1_h _ hmA1
                              have har1_eq : ar1 = vsA.arena.set pv.toNat
                                  (arenaHdr vsA.arena pv.toNat &&& ~~~0x01000000#32) := by
                                rw [ar1_h]; congr 1; unfold arenaHdr
                                rw [List.getElem?_eq_getElem hpv_ar, Option.getD_some]; rfl
                              have har1_len : ar1.length = vsA.arena.length := by
                                rw [ar1_h, List.length_set]
                              let AInInv : (Bool × List (BitVec 32)) → Mem 64 → Prop :=
                                fun (_r, flI) mI =>
                                  flI.length = hE.max_vars.toNat ∧
                                  (Eq (hE.At hp) ⋆ array (t := i32) hE.flags flI ⋆
                                    array (t := i32) hE.arena ar1 ⋆ F hp hE ⋆
                                    (ArrSet hE (forwardSubArrs.filter (· ∉ subFlArArrs))
                                      vsA ⋆ R)) mI
                              have hmA1' := sub_sep_lr5.mp hmA1
                              clear hmA1 hmA_2b
                              refine wp_join_state1 (t := .bool) (α := Bool × List (BitVec 32))
                                (fun s => s.1) AInInv ?_ ?_
                              · rintro _ ⟨reactG, flG⟩ mG ⟨hflG_len, hmG⟩
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rw [har1_eq] at hmG
                                    let arNew := vsA.arena.set pv.toNat
                                      (arenaHdr vsA.arena pv.toNat &&& ~~~0x01000000#32)
                                    exact hAJ (reactG, { vsA with flags := flG, arena := arNew })
                                      mG (sub_clear_subsume_bit hsA hpv_ref hflG_len hmG)
                              · intro _ hG
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      let szv := vsA.arena[pv.toNat + 2]
                                      have hszv_eq : szv.toNat =
                                          arenaClauseSize vsA.arena pv.toNat := by
                                        unfold arenaClauseSize
                                        rw [List.getElem?_eq_getElem hpv2_ar, Option.getD_some]
                                      let KInv : (Bool × BitVec 32 × List (BitVec 32)) →
                                          Mem 64 → Prop := fun (_r, kv, flK) mK =>
                                        kv.toNat ≤ szv.toNat ∧ AInInv (_r, flK) mK
                                      refine wp_while_state (ts := [.bool, i32])
                                        (α := Bool × BitVec 32 × List (BitVec 32))
                                        (fun s => (s.1, s.2.1, ()))
                                        (fun s => szv.toNat - s.2.1.toNat) KInv ?_ ?_
                                      · intro _ hK
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            exact hK (reactA, 0#32, vsA.flags) mA1
                                              ⟨Nat.zero_le _, hflA_len, hmA1'⟩
                                      · rintro _ ⟨reactK, kv, flK⟩ mK
                                          ⟨hkv_le, hflK_len, hmK⟩ hK
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hkv_lt : kv.toNat < szv.toNat := by assumption
                                              have hlk_lt : pv.toNat + 3 + kv.toNat < ar1.length :=
                                                by omega
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  refine sub_react_lit_flag_wp (by omega)
                                                    (sub_sep_fl_first.mp hmK) ?_
                                                  intro reactK' flK' mK' hlen' hmK'
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      have hkv1 : (kv + 1).toNat = kv.toNat + 1 :=
                                                        by grind (instances := 0)
                                                      exact hK (reactK', kv + 1, flK') mK'
                                                        (by dsimp only; rw [hkv1]; omega)
                                                        ⟨by rw [hkv1]; omega, hlen'.trans hflK_len,
                                                         sub_sep_fl_first.mpr hmK'⟩
                                          · ftactic => exact hG (reactK, flK) mK ⟨hflK_len, hmK⟩
                                  · ftactic =>
                                      refine wp_join_state1 (t := .bool)
                                        (α := Bool × List (BitVec 32)) (fun s => s.1) AInInv ?_ ?_
                                      · rintro _ ⟨reactE, flE⟩ mE ⟨hflE_len, hmE⟩
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => exact hG (reactE, flE) mE ⟨hflE_len, hmE⟩
                                      · intro _ hE2
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hpv3_ar : pv.toNat + 3 < ar1.length := by omega
                                              have hpv4_ar : pv.toNat + 4 < ar1.length := by omega
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  refine sub_react_lit_flag_wp (by omega)
                                                    (sub_sep_fl_first.mp hmA1') ?_
                                                  intro r1 fl1 m1 hlen1 hm1
                                                  refine sub_react_lit_flag_wp (by omega) hm1 ?_
                                                  intro r2 fl2 m2 hlen2 hm2
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      exact hE2 (r2, fl2) m2
                                                        ⟨hlen2.trans (hlen1.trans hflA_len),
                                                         sub_sep_fl_first.mpr hm2⟩
                                          · ftactic =>
                                              exact hE2 (reactA, vsA.flags) mA1 ⟨hflA_len, hmA1'⟩
                      · ftactic => exact hAJ (reactA, vsA) mA hsA
      · ftactic => exact hCont reactA vsA mA hsA

/-! ## 6. Helper 5: `occ` Cache Init & Flushed-Unit Sync Loops -/

@[expose] public noncomputable def subInitOccAst (occPtr wvPtr nlits : BitVec 64)
    (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js =>
      Blocks.cons
        (fun p =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 .bool (by decide),
            (Arg.var p.fst, Arg.var nlits, PUnit.unit)⟩ fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ ⟨OpCode.mul i64,
              (Arg.var p.fst, Arg.imm 4, PUnit.unit)⟩ fun p_2 =>
            Expr.let_ ⟨OpCode.add i64,
              (Arg.var occPtr, Arg.var p_2.fst, PUnit.unit)⟩ fun p_3 =>
            Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, PUnit.unit)⟩ fun p_4 =>
            Expr.let_ ⟨OpCode.shl i64,
              (Arg.var p.fst, Arg.var p_4.fst, PUnit.unit)⟩ fun p_5 =>
            Expr.let_ ⟨OpCode.add i64,
              (Arg.var p_5.fst, Arg.imm 1, PUnit.unit)⟩ fun p_6 =>
            Expr.let_ ⟨OpCode.mul i64,
              (Arg.var p_6.fst, Arg.imm 4, PUnit.unit)⟩ fun p_7 =>
            Expr.let_ ⟨OpCode.add i64,
              (Arg.var wvPtr, Arg.var p_7.fst, PUnit.unit)⟩ fun p_8 =>
            Expr.load (t := i32) (Arg.var p_8.fst) fun ld =>
            Expr.store (t := i32) (Arg.var ld) (Arg.var p_3.fst)
              (Expr.let_ ⟨OpCode.add i64,
                (Arg.var p.fst, Arg.imm 1, PUnit.unit)⟩ fun p_9 =>
              Expr.jump Js.fst (Arg.var p_9.fst, PUnit.unit)))
            cont)
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, PUnit.unit)

private theorem sub_init_occ_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (occPtr wvPtr nlits : BitVec 64) (occ0 wv : List (BitVec 32)) (R_sub : Mem 64 → Prop)
    (cont : Expr Val Cont [i64]) (m0 : Mem 64)
    (hnl_occ : nlits.toNat ≤ occ0.length) (hnl_wv : 2 * nlits.toNat ≤ wv.length)
    (hocc_lt : occ0.length < 2 ^ 62)
    (hm0 : (array (t := i32) occPtr occ0 ⋆ array (t := i32) wvPtr wv ⋆ R_sub) m0)
    (hCont : ∀ (occ' : List (BitVec 32)) (m' : Mem 64),
      occ'.length = occ0.length →
      (array (t := i32) occPtr occ' ⋆ array (t := i32) wvPtr wv ⋆ R_sub) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (subInitOccAst occPtr wvPtr nlits cont) m0 := by
  unfold subInitOccAst
  let Inv : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop := fun (li, occ) m =>
    li.toNat ≤ nlits.toNat ∧ occ.length = occ0.length ∧
    (array (t := i32) occPtr occ ⋆ array (t := i32) wvPtr wv ⋆ R_sub) m
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32)) (fun s => s.1)
    (fun s => nlits.toNat - s.1.toNat) Inv ?_ ?_
  · intro _ hJ
    sym =>
      fsteps_nogrp
      ftactic => exact hJ (0#64, occ0) m0 ⟨Nat.zero_le _, rfl, hm0⟩
  · rintro _ ⟨li, occ⟩ m ⟨hli_le, hlen, hm⟩ hJ
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hli_lt : li.toNat < nlits.toNat := by assumption
          have hli_occ : li.toNat < occ.length := by omega
          have hli_wv : 2 * li.toNat + 1 < wv.length := by omega
          have hli1 : (li + 1).toNat = li.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m' occ' _ hocc'_len hm'
              refine hJ (li + 1, occ') m' (by dsimp only; rw [hli1]; omega)
                ⟨by rw [hli1]; omega, hocc'_len.trans hlen, by framecalc using hm'⟩
      · ftactic => exact hCont occ m hlen hm

public theorem sub_init_occ_inv {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp nlits : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont [i64]}
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m)
    (hnlits : nlits.toNat = 2 * h.cur_vars.toNat)
    (hK : ∀ (occ' : List (BitVec 32)) (m' : Mem 64),
      SubsumeInv F F0 F_cur hp h0 vs0 R h { vs with work_stk2 := occ' } m' →
      wp Γ Q X cont m') :
    wp Γ Q X (subInitOccAst h.work_stk2 h.watch_vec nlits cont) m := by
  have hocc_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hs.lens .work_stk2 (by decide)
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hs.lens .watch_vec (by decide)
  have hmv_lt := hs.bounds.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := hs.bounds.cur_vars_le
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (as := forwardSubArrs) (vs := vs) subOccWvArrs
    subOccWvArrs_sub forwardSubArrs_nodup subOccWvArrs_nodup] at hm
  simp only [subOccWvArrs, ArrSet.cons, ArrSet.nil, arrset_simp] at hm
  refine sub_init_occ_wp Γ Q X h.work_stk2 h.watch_vec nlits vs.work_stk2 vs.watch_vec _ cont m
    (by omega) (by omega) (by omega) (sub_sep_occ2.mp (sub_sep_arr2.mp hm)) ?_
  intro occ' m' hlen' hm'
  exact hK occ' m' (sub_set_occ hs (hlen'.trans hocc_len) (sub_sep_occ2.mpr hm'))

@[expose] public noncomputable def subSyncPropOccAst
    (hp trlPtr occPtr wvPtr nlits p0_init : BitVec 64)
    (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js =>
      Blocks.cons
        (fun p =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 152, PUnit.unit)⟩ fun p_1 =>
          Expr.load i64 (Arg.var p_1.fst) fun ld_prop =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 .bool (by decide),
            (Arg.var p.fst, Arg.var ld_prop, PUnit.unit)⟩ fun p_2 =>
          Expr.jnz (Arg.var p_2.fst)
            (Expr.let_ ⟨OpCode.mul i64,
              (Arg.var p.fst, Arg.imm 4, PUnit.unit)⟩ fun p_3 =>
            Expr.let_ ⟨OpCode.add i64,
              (Arg.var trlPtr, Arg.var p_3.fst, PUnit.unit)⟩ fun p_4 =>
            Expr.load i32 (Arg.var p_4.fst) fun ul =>
            Expr.group (sig := [[]])
              (fun _ =>
                Blocks.cons
                  (fun _ =>
                    Expr.let_ ⟨OpCode.add i64,
                      (Arg.var p.fst, Arg.imm 1, PUnit.unit)⟩ fun p_5 =>
                    Expr.jump Js.fst (Arg.var p_5.fst, PUnit.unit))
                  Blocks.nil)
              fun Js_if =>
                Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ul, PUnit.unit)⟩ fun p_6 =>
                Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 .bool (by decide),
                  (Arg.var p_6.fst, Arg.var nlits, PUnit.unit)⟩ fun p_7 =>
                Expr.jnz (Arg.var p_7.fst)
                  (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ul, PUnit.unit)⟩ fun p_8 =>
                  Expr.let_ ⟨OpCode.mul i64,
                    (Arg.var p_8.fst, Arg.imm 4, PUnit.unit)⟩ fun p_9 =>
                  Expr.let_ ⟨OpCode.add i64,
                    (Arg.var occPtr, Arg.var p_9.fst, PUnit.unit)⟩ fun p_10 =>
                  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ul, PUnit.unit)⟩ fun p_11 =>
                  Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, PUnit.unit)⟩ fun p_12 =>
                  Expr.let_ ⟨OpCode.shl i64,
                    (Arg.var p_11.fst, Arg.var p_12.fst, PUnit.unit)⟩ fun p_13 =>
                  Expr.let_ ⟨OpCode.add i64,
                    (Arg.var p_13.fst, Arg.imm 1, PUnit.unit)⟩ fun p_14 =>
                  Expr.let_ ⟨OpCode.mul i64,
                    (Arg.var p_14.fst, Arg.imm 4, PUnit.unit)⟩ fun p_15 =>
                  Expr.let_ ⟨OpCode.add i64,
                    (Arg.var wvPtr, Arg.var p_15.fst, PUnit.unit)⟩ fun p_16 =>
                  Expr.load i32 (Arg.var p_16.fst) fun ld_wv =>
                  Expr.store (t := i32) (Arg.var ld_wv) (Arg.var p_10.fst)
                    (Expr.jump Js_if.fst PUnit.unit))
                  (Expr.jump Js_if.fst PUnit.unit))
            cont)
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.var p0_init, PUnit.unit)

private theorem sub_sync_prop_occ_wp (Γ : Env) (Q : Post [i64]) (X : XPost)
    (hp trlPtr occPtr wvPtr nlits p0_init : BitVec 64) (h : FullHdr)
    (trl occ0 wv : List (BitVec 32)) (R_sub : Mem 64 → Prop)
    (cont : Expr Val Cont [i64]) (m0 : Mem 64)
    (hprop_trl : h.propagated.toNat ≤ trl.length) (htrl_lt : trl.length < 2 ^ 62)
    (hnl_occ : nlits.toNat ≤ occ0.length) (hnl_wv : 2 * nlits.toNat ≤ wv.length)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) trlPtr trl ⋆ array (t := i32) occPtr occ0 ⋆
      array (t := i32) wvPtr wv ⋆ R_sub) m0)
    (hCont : ∀ (occ' : List (BitVec 32)) (m' : Mem 64),
      occ'.length = occ0.length →
      (Eq (h.At hp) ⋆ array (t := i32) trlPtr trl ⋆ array (t := i32) occPtr occ' ⋆
        array (t := i32) wvPtr wv ⋆ R_sub) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (subSyncPropOccAst hp trlPtr occPtr wvPtr nlits p0_init cont) m0 := by
  unfold subSyncPropOccAst
  let JInv : List (BitVec 32) → Mem 64 → Prop := fun occ m =>
    occ.length = occ0.length ∧
    (Eq (h.At hp) ⋆ array (t := i32) trlPtr trl ⋆ array (t := i32) occPtr occ ⋆
      array (t := i32) wvPtr wv ⋆ R_sub) m
  let Inv : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop := fun (_pv, occ) m => JInv occ m
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32)) (fun s => s.1)
    (fun s => h.propagated.toNat - s.1.toNat) Inv ?_ ?_
  · intro _ hJ
    sym =>
      fsteps_nogrp
      ftactic => exact hJ (p0_init, occ0) m0 ⟨rfl, hm0⟩
  · rintro _ ⟨pv, occ⟩ m ⟨hlen, hm⟩ hJ
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hpv_lt : pv.toNat < h.propagated.toNat := by assumption
          have hpv_trl : pv.toNat < trl.length := by omega
          have hpv1 : (pv + 1).toNat = pv.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state0 (α := List (BitVec 32)) JInv ?_ ?_
              · intro _ occ' m' ⟨hlen', hm'⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hJ (pv + 1, occ') m' (by dsimp only; rw [hpv1]; omega) ⟨hlen', hm'⟩
              · intro _ hIf
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hul_lt : trl[pv.toNat].toNat < nlits.toNat := by
                        grind [Common.bv32_setWidth64_toNat]
                      have hul_occ : trl[pv.toNat].toNat < occ.length := by omega
                      have hul_wv : 2 * trl[pv.toNat].toNat + 1 < wv.length := by omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i m' occ' _ hocc'_len hm'
                          exact hIf occ' m' ⟨hocc'_len.trans hlen, by framecalc using hm'⟩
                  · ftactic => exact hIf occ m ⟨hlen, hm⟩
      · ftactic => exact hCont occ m hlen hm

public theorem sub_sync_prop_occ_inv {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp trlPtr occPtr wvPtr nlits p0_init : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont [i64]}
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m)
    (htrl : trlPtr = h.trail) (hocc : occPtr = h.work_stk2) (hwv : wvPtr = h.watch_vec)
    (hnlits : nlits.toNat = 2 * h.cur_vars.toNat)
    (hK : ∀ (vs' : ArrVals) (m' : Mem 64),
      vs'.red_refs = vs.red_refs →
      SubsumeInv F F0 F_cur hp h0 vs0 R h vs' m' → wp Γ Q X cont m') :
    wp Γ Q X (subSyncPropOccAst hp trlPtr occPtr wvPtr nlits p0_init cont) m := by
  subst htrl; subst hocc; subst hwv
  have htrl_len : vs.trail.length = h.max_vars.toNat := hs.lens .trail (by decide)
  have hocc_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hs.lens .work_stk2 (by decide)
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hs.lens .watch_vec (by decide)
  have hmv_lt := hs.bounds.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := hs.bounds.cur_vars_le
  have hte_le := hs.bounds.trail_end_le
  have hpr_le := hs.bounds.propagated_le
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (as := forwardSubArrs) (vs := vs) subTrlOccWvArrs
    subTrlOccWvArrs_sub forwardSubArrs_nodup subTrlOccWvArrs_nodup] at hm
  simp only [subTrlOccWvArrs, ArrSet.cons, ArrSet.nil, arrset_simp] at hm
  refine sub_sync_prop_occ_wp Γ Q X hp h.trail h.work_stk2 h.watch_vec nlits p0_init h
    vs.trail vs.work_stk2 vs.watch_vec _ cont m (by omega) (by omega) (by omega) (by omega)
    (sub_sep_trl3.mp (sub_sep_arr3.mp hm)) ?_
  intro occ' m' hlen' hm'
  exact hK { vs with work_stk2 := occ' } m' rfl
    (sub_set_occ_trl hs (hlen'.trans hocc_len) (sub_sep_trl3.mpr hm'))

end LeanQbe.T.Examples.Kissat.Proofs.Forward
