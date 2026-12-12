/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_eliminate_variable
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarResHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarPureFast
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarTail
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarResC0Sat
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarResLoops
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Soundness Proof for `kissat_eliminate_variable`
(`Proofs.Eliminate.kissat_eliminate_variable`)

Proves `kissat_eliminate_variable_wp_framed` (over any `ElimFrameOk F`) and the canonical
`Spec.Eliminate.eliminateVariableSpec` soundness theorem `kissat_eliminate_variable_wp`
with `0` `public section`, `set_option framecalc.check true`, and
`set_option framecalc.canonAddr true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem ev_two_mul_or_one (n : Nat) : (2 * n) ||| 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    simp [show (2 * n + 1) % 2 = 1 by omega]
  | succ k =>
    have h1 : (2 * n).testBit (k + 1) = n.testBit k := by
      rw [Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)]
    have h2 : (2 * n + 1).testBit (k + 1) = n.testBit k := by
      rw [Nat.testBit_succ, show (2 * n + 1) / 2 = n by omega]
    have h3 : (1 : Nat).testBit (k + 1) = false := by
      rw [Nat.testBit_succ]; simp
    rw [Nat.testBit_or, h1, h2, h3, Bool.or_false]

private theorem ev_finish_hhi {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hhi : 2048 ≤ h.scratch_cap.toNat →
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (r : BitVec 64) (hr : r = 1#64 ∨ r = 2#64 ∨ r = 20#64) (huns : r = 20#64 → F0.Unsat) :
    Q (r, ()) m :=
  hQ r h vs m hs.frame hs.bounds hs.lens hs.wit hs.lm hs.tmk hs.nodup hhi hs.refs_mono
    hr huns hs.gu23 hs.mem

private noncomputable def evPureWeakenExpr (p : Tup Val [i64, i32])
    (pl nl neg_off np nn : BitVec 32)
    (ext_ok : Bool) (kRest : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (fun _Js => Blocks.cons (fun (_p_37 : Tup Val []) =>
    Expr.jnz (Arg.var ext_ok)
    (Expr.group (fun _Js => Blocks.cons (fun (_p_38 : Tup Val []) => Expr.let_ (Op.mk (OpCode.add
    i64) (Arg.var p.fst, Arg.imm 760, ())) fun p => Expr.store (t := i64) (Arg.imm 1) (Arg.var
    p.fst) (Expr.ret (Arg.imm 2, ()))) Blocks.nil) fun Js => Expr.group (fun _Js_2 => Blocks.cons
    (fun (_p_38 : Tup Val []) => Expr.group (fun _Js => Blocks.cons (fun (_p_39 : Tup Val []) =>
    Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_deactivate_variable" (Arg.var p.fst,
    Arg.var p.snd.fst, Arg.imm 2, ()) fun _p_40 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var
    p.fst, Arg.imm 1088, ())) fun p_41 => Expr.load i64 (Arg.var p_41.fst) fun ld => Expr.let_
    (Op.mk (OpCode.add i64) (Arg.var ld, Arg.imm 1, ())) fun p_42 => Expr.let_ (Op.mk (OpCode.add
    i64) (Arg.var p.fst, Arg.imm 1088, ())) fun p => Expr.store (Arg.var p_42.fst) (Arg.var p.fst)
    (Expr.ret (Arg.imm 1, ()))) Blocks.nil) fun Js_3 => Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i32
    Ty.bool rfl) (Arg.var nn, Arg.imm 0, ())) fun p_39 => Expr.jnz (Arg.var p_39.fst) (Expr.call
    (as := [i64, i32, i32, i32]) (bs := [.bool]) "kissat_bve_weaken_unit" (Arg.var p.fst, Arg.var
    nl, Arg.var neg_off, Arg.var nn, ()) fun p => Expr.jnz (Arg.var p.fst) (Expr.jump Js_3.fst ())
    (Expr.jump Js.fst ())) (Expr.jump Js_3.fst ())) Blocks.nil) fun Js_2 => Expr.let_ (Op.mk
    (OpCode.cmp CmpOp.ugt i32 Ty.bool rfl) (Arg.var np, Arg.imm 0, ())) fun p_38 => Expr.jnz
    (Arg.var p_38.fst) (Expr.call (as := [i64, i32, i32, i32]) (bs := [.bool])
    "kissat_bve_weaken_unit" (Arg.var p.fst, Arg.var pl, Arg.imm 0, Arg.var np, ()) fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js_2.fst ()) (Expr.jump Js.fst ())) (Expr.jump Js_2.fst
    ()))
    (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 760, ())) fun p =>
     Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 2, ())))) Blocks.nil)
  fun Js_2 => Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl) (Arg.var
    np, Arg.imm 0, ())) fun p => Expr.jnz (Arg.var p.fst) (Expr.jump Js_2.fst ()) (Expr.let_
    (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl) (Arg.var nn, Arg.imm 0, ())) fun p => Expr.jnz
    (Arg.var p.fst) (Expr.jump Js_2.fst ()) kRest)

private noncomputable def EvOomInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) : (FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (hO, vsO) mO =>
    ElimVarInv F F0 F_cur hp h0 vs0 R hO vsO mO ∧
    (vsO.scratch_buf[bveHeapIdx hO]?.getD 0#32).toNat ≤ hO.cur_vars.toNat

private noncomputable def EvMidInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 h2 : FullHdr) (vs0 vs2 : ArrVals)
    (R : Mem 64 → Prop) : (FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (hM, vsM) mM =>
    ElimVarInv F F0 F_cur hp h0 vs0 R hM vsM mM ∧
    ScrFrame vs2.scratch_buf vsM.scratch_buf (bveHeapIdx h2) (bveHeapIdx h2 + 1) ∧
    (vsM.scratch_buf[bveHeapIdx hM]?.getD 0#32).toNat ≤ hM.cur_vars.toNat ∧
    arenaClauseRefs vsM.arena hM.arena_len.toNat =
      arenaClauseRefs vs2.arena h0.arena_len.toNat ∧
    hM.cur_vars = h0.cur_vars ∧ hM.scratch_cap = h0.scratch_cap

private theorem ev_pure_weaken_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {v pl nl neg_off np nn : BitVec 32}
    {ext_ok : Bool} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost} {kRest : Expr Val Cont [i64]}
    (hWU : Γ.Has "kissat_bve_weaken_unit" (bveWeakenUnitSpecWith F))
    (hDeact : Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith F))
    (hs2 : ElimVarInv F F0 F_cur hp h0 vs0 R h2 vs2 m2)
    (hal2 : h2.arena_len = h0.arena_len) (hcv2 : h2.cur_vars = h0.cur_vars)
    (hsc2 : h2.scratch_cap = h0.scratch_cap)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat)
    (hhi2 : (vs2.scratch_buf[bveHeapIdx h2]?.getD 0#32).toNat ≤ h2.cur_vars.toNat)
    (hv0 : v.toNat < h0.cur_vars.toNat)
    (hpl_lt : pl.toNat < 2 * h0.cur_vars.toNat) (hnl_lt : nl.toNat < 2 * h0.cur_vars.toNat)
    (hnp_bd : np.toNat ≤ h0.scratch_cap.toNat)
    (hnn_bd : neg_off.toNat + nn.toNat ≤ h0.scratch_cap.toNat)
    (hnp_hi : np.toNat ≤ bveHeapIdx h0)
    (hnn_hi : neg_off.toNat + nn.toNat ≤ bveHeapIdx h0)
    (hpos : ∀ i < np.toNat,
      BveWeakItemOk h0.cur_vars.toNat h0.arena_len.toNat vs2.arena (vs2.scratch_buf[i]?.getD 0#32))
    (hneg : ∀ j < nn.toNat,
      BveWeakItemOk h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
        (vs2.scratch_buf[neg_off.toNat + j]?.getD 0#32))
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hRest : wp Γ Q X kRest m2) :
    wp Γ Q X (evPureWeakenExpr (hp, v, ()) pl nl neg_off np nn ext_ok kRest) m2 := by
  dsimp only [evPureWeakenExpr]
  have hbhi2 : bveHeapIdx h2 = bveHeapIdx h0 := by simp only [bveHeapIdx, hsc2]
  have hscr_len2 : vs2.scratch_buf.length = h2.scratch_cap.toNat :=
    hs2.lens .scratch_buf (by decide)
  refine wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ m' => m' = m2) ?_ ?_
  · rintro _ ⟨⟩ m' hm'
    subst m'; rw [Blocks.get_here]
    cases ext_ok with
    | false =>
      have hm2_4 := ev_sep_lr4.mpr hs2.mem
      sym =>
       fsteps_nogrp
       ftactic =>
        rename_i mFin hmFin
        exact ev_finish_hhi hQ (ev_set_oom hF hs2 hmFin) (fun _ => hhi2) 2#64
          (Or.inr (Or.inl rfl)) (fun h => by cases h)
    | true =>
      sym =>
       fsteps_nogrp
       ftactic =>
        refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
          (EvOomInv F F0 F_cur hp h0 vs0 R) ?_ ?_
        · rintro _ ⟨hO, vsO⟩ mO ⟨hsO, hhiO⟩
          rw [Blocks.get_here]
          have hmO4 := ev_sep_lr4.mpr hsO.mem
          sym =>
           fsteps_nogrp
           ftactic =>
            rename_i mFin hmFin
            exact ev_finish_hhi hQ (ev_set_oom hF hsO hmFin) (fun _ => hhiO) 2#64
              (Or.inr (Or.inl rfl)) (fun h => by cases h)
        · intro _ hJoom
          refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
            (EvMidInv F F0 F_cur hp h0 h2 vs0 vs2 R) ?_ ?_
          · rintro _ ⟨hM, vsM⟩ mM ⟨hsM, hscrM, hhiM, hrefM, hcvM, hscM⟩
            rw [Blocks.get_here]
            refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
              (EvOomInv F F0 F_cur hp h0 vs0 R) ?_ ?_
            · rintro _ ⟨hW, vsW⟩ mW ⟨hsW, hhiW⟩
              rw [Blocks.get_here]
              refine elimVar_call_deactivate hDeact hsW (by rw [hsW.frame.cur_vars]; exact hv0) ?_
              intro hD vsD mD hsD _ _ hscrD hcvD hscD
              have hbhiD : bveHeapIdx hD = bveHeapIdx hW := by simp only [bveHeapIdx, hscD]
              have hhiD : (vsD.scratch_buf[bveHeapIdx hD]?.getD 0#32).toNat ≤
                  hD.cur_vars.toNat := by
                rw [hbhiD, hcvD, hscrD]; exact hhiW
              have hmD4 := ev_sep_lr4.mpr hsD.mem
              sym =>
               fsteps_nogrp
               ftactic =>
                rename_i mFin hmFin
                exact ev_finish_hhi hQ (ev_set_bve_cnt hF hsD hmFin) (fun _ => hhiD) 1#64
                  (Or.inl rfl) (fun h => by cases h)
            · intro _ hJdeact
              sym =>
               fsteps_nogrp
               · ftactic =>
                  have hbhiM : bveHeapIdx hM = bveHeapIdx h0 := by simp only [bveHeapIdx, hscM]
                  refine elimVar_call_weaken_unit hWU hsM (by rw [hcvM]; exact hnl_lt)
                    (by rw [hscM]; omega) (by rw [hscM]; exact hnn_bd)
                    (by rw [hbhiM]; exact hnn_hi) hhiM (fun j hj => by
                      have hget : vsM.scratch_buf[neg_off.toNat + j]? =
                          vs2.scratch_buf[neg_off.toNat + j]? :=
                        hscrM.2 (neg_off.toNat + j)
                          (by rw [hscr_len2, hsc2]; exact Nat.lt_of_lt_of_le (by omega) hnn_bd)
                          (Or.inl (by rw [hbhi2]; omega))
                      rw [hcvM, hget]
                      exact bveWeakItemOk_congr_refs (hneg j hj) hrefM) ?_
                  intro ok hN vsN mN hsN _ hhiN _ _ _
                  cases ok with
                  | true =>
                    sym => fsteps_nogrp; ftactic => exact hJdeact (hN, vsN) mN ⟨hsN, hhiN⟩
                  | false =>
                    sym => fsteps_nogrp; ftactic => exact hJoom (hN, vsN) mN ⟨hsN, hhiN⟩
               · ftactic => exact hJdeact (hM, vsM) mM ⟨hsM, hhiM⟩
          · intro _ hJmid
            sym =>
             fsteps_nogrp
             · ftactic =>
                refine elimVar_call_weaken_unit hWU hs2 (by rw [hcv2]; exact hpl_lt)
                  (by rw [hsc2]; omega)
                  (by
                    change 0 + np.toNat ≤ h2.scratch_cap.toNat
                    rw [Nat.zero_add, hsc2]; exact hnp_bd)
                  (by change 0 + np.toNat ≤ bveHeapIdx h2; rw [Nat.zero_add, hbhi2]; exact hnp_hi)
                  hhi2 (fun i hi => by
                    change BveWeakItemOk h2.cur_vars.toNat h2.arena_len.toNat vs2.arena
                      (vs2.scratch_buf[0 + i]?.getD 0#32)
                    rw [Nat.zero_add, hcv2, hal2]; exact hpos i hi) ?_
                intro ok hP vsP mP hsP hscrP hhiP hrefP hcvP hscP
                cases ok with
                | true =>
                  sym =>
                   fsteps_nogrp
                   ftactic =>
                    exact hJmid (hP, vsP) mP
                      ⟨hsP, hscrP, hhiP, by rw [hrefP, hal2], hcvP.trans hcv2, hscP.trans hsc2⟩
                | false =>
                  sym => fsteps_nogrp; ftactic => exact hJoom (hP, vsP) mP ⟨hsP, hhiP⟩
             · ftactic =>
                exact hJmid (h2, vs2) m2
                  ⟨hs2, ⟨rfl, fun _ _ _ => rfl⟩, hhi2, by rw [hal2], hcv2, hsc2⟩
  · intro _ hJdo
    sym =>
     fsteps_nogrp
     · ftactic => exact hJdo () m2 rfl
     · ftactic => exact hJdo () m2 rfl
     · ftactic => exact hRest

private noncomputable def evGatesAndResExpr (p : Tup Val [i64, i32]) (ld scr vals tmp : BitVec 64)
    (pl nl neg_off pos_mask neg_mask gf_idx rg_idx np nn : BitVec 32)
    (r_off cv2 lim_cls : BitVec 64) (use_m8 : Bool)
    (Jtail : Cont [i64, i64, i64, .bool]) : Expr Val Cont [i64] :=
  Expr.jnz (Arg.imm true)
    (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i32 Ty.bool rfl) (Arg.var np, Arg.var nn, ()))
      fun p345 =>
    Expr.group (fun _Js_2 => Blocks.cons (fun (_p_43 : Tup Val []) =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 1024, ())) fun p_44 =>
      Expr.load i64 (Arg.var p_44.fst) fun ld_9 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var ld_9, Arg.imm 0, ()))
        fun p_45 =>
      Expr.jnz (Arg.var p_45.fst) (Expr.ret (Arg.imm 20, ()))
        (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var pl, ())) fun p_46 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var vals, Arg.var p_46.fst, ())) fun p_47 =>
        Expr.load i8 (Arg.var p_47.fst) fun ld_10 =>
        Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p_48 =>
        Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var ld_10, ())) fun p_49 =>
        Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_48.fst, ())) fun p_50 =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl) (Arg.var p_49.fst, Arg.var p_50.fst,
          ())) fun p_51 =>
        Expr.jnz (Arg.var p_51.fst) (Expr.ret (Arg.imm 1, ()))
          (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var gf_idx, ())) fun p_52 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_52.fst, Arg.imm 4, ())) fun p_53 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p_53.fst, ())) fun p_54 =>
          Expr.load i32 (Arg.var p_54.fst) fun ld_11 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl) (Arg.var ld_11, Arg.imm 0, ()))
            fun p_55 =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var rg_idx, ())) fun p_56 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_56.fst, Arg.imm 4, ())) fun p_57 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p_57.fst, ())) fun p_58 =>
          Expr.load i32 (Arg.var p_58.fst) fun ld_12 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool rfl) (Arg.var ld_12, Arg.imm 0, ()))
            fun p_59 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 1144, ())) fun p_60 =>
          Expr.load i64 (Arg.var p_60.fst) fun ld_13 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 112, ())) fun p_61 =>
          Expr.load i64 (Arg.var p_61.fst) fun ld_14 =>
          evResLoopsExpr p.fst ld scr vals tmp ld_14 ld_13 r_off cv2 lim_cls pl nl np nn
            neg_off pos_mask neg_mask p345.fst p_55.fst p_59.fst Jtail))) Blocks.nil)
      fun Js =>
      Expr.jnz (Arg.var use_m8)
        (Expr.call (as := [i64, i32, i32, i32, .bool]) (bs := []) "kissat_find_gates_dir"
          (Arg.var p.fst, Arg.var p.snd.fst, Arg.var np, Arg.var nn, Arg.var p345.fst, ())
          fun _p => Expr.jump Js.fst ())
        (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 1056, ())) fun p_fa =>
         Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_fa.fst, Arg.imm 4, ())) fun p_fb =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p_fb.fst, ())) fun p_fc =>
         Expr.store (Arg.imm (t := i32) 0) (Arg.var p_fc.fst)
          (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 1057, ())) fun p_fd =>
           Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_fd.fst, Arg.imm 4, ())) fun p_fe =>
           Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p_fe.fst, ())) fun p_ff =>
           Expr.store (Arg.imm (t := i32) 0) (Arg.var p_ff.fst) (Expr.jump Js.fst ()))))
    (Expr.jump Jtail (Arg.var r_off, Arg.imm 0, Arg.imm 0, Arg.imm true, ()))

private noncomputable def EvGInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr) (vs0 vs2 : ArrVals)
    (R : Mem 64 → Prop) (neg_off np nn : BitVec 32) :
    (FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (hG, vsG) mG =>
    ElimVarInv F F0 F_cur hp h0 vs0 R hG vsG mG ∧
    arenaClauseRefs vsG.arena hG.arena_len.toNat =
      arenaClauseRefs vs2.arena h0.arena_len.toNat ∧
    hG.arena_len = h0.arena_len ∧
    hG.cur_vars = h0.cur_vars ∧ hG.scratch_cap = h0.scratch_cap ∧
    (vsG.scratch_buf[bveHeapIdx hG]?.getD 0#32).toNat ≤ hG.cur_vars.toNat ∧
    (∀ i < np.toNat, vsG.scratch_buf[i]? = vs2.scratch_buf[i]?) ∧
    (∀ j < nn.toNat,
      vsG.scratch_buf[neg_off.toNat + j]? = vs2.scratch_buf[neg_off.toNat + j]?)

private theorem ev_gates_and_res_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp lim_cls : BitVec 64} {v pl nl np nn : BitVec 32}
    {use_m8 : Bool} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jtail : Cont [i64, i64, i64, .bool]}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hFGD : Γ.Has "kissat_find_gates_dir" (findGatesDirSpecWith F))
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hs2 : ElimVarInv F F0 F_cur hp h0 vs0 R h2 vs2 m2)
    (hal2 : h2.arena_len = h0.arena_len) (hcv2 : h2.cur_vars = h0.cur_vars)
    (hsc2 : h2.scratch_cap = h0.scratch_cap)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat)
    (huse_bounds : if use_m8 then 16384 ≤ h0.scratch_cap.toNat else h0.scratch_cap.toNat < 16384)
    (hhi2 : (vs2.scratch_buf[bveHeapIdx h2]?.getD 0#32).toNat ≤ h2.cur_vars.toNat)
    (hv0 : v.toNat < h0.cur_vars.toNat)
    (hpl_eq : pl.toNat = 2 * v.toNat) (hnl_eq : nl.toNat = 2 * v.toNat + 1)
    (hnp_le : np.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat)
    (hnn_le : nn.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat)
    (hpos2 : ∀ i < np.toNat,
      BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena (2 * v.toNat)
        (vs2.scratch_buf[i]?.getD 0#32))
    (hneg2 : ∀ j < nn.toNat,
      BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena (2 * v.toNat + 1)
        (vs2.scratch_buf[(if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat + j]?.getD
          0#32))
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hJtail : ∀ (rp r_cnt w_est : BitVec 64) (fit : Bool) (hT : FullHdr) (vsT : ArrVals)
      (mT : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R hT vsT mT →
      arenaClauseRefs vsT.arena hT.arena_len.toNat =
        arenaClauseRefs vs2.arena h0.arena_len.toNat →
      hT.arena_len = h0.arena_len → hT.cur_vars = h0.cur_vars →
      hT.scratch_cap = h0.scratch_cap →
      (∀ i < np.toNat, vsT.scratch_buf[i]? = vs2.scratch_buf[i]?) →
      (∀ j < nn.toNat,
        vsT.scratch_buf[(if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat + j]? =
          vs2.scratch_buf[(if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat + j]?) →
      (vsT.scratch_buf[bveHeapIdx hT]?.getD 0#32).toNat ≤ hT.cur_vars.toNat →
      (if use_m8 then (4192#32 : BitVec 32).setWidth 64 else 1088#64).toNat ≤ rp.toNat →
      rp.toNat ≤ h0.scratch_cap.toNat →
      ResBufOk F_cur h0.cur_vars.toNat vsT.scratch_buf rp.toNat
        (if use_m8 then (4192#32 : BitVec 32).setWidth 64 else 1088#64).toNat →
      Jtail (rp, r_cnt, w_est, fit, ()) mT) :
    wp Γ Q X (evGatesAndResExpr (hp, v, ()) h0.scratch_cap h0.scratch_buf h0.values h0.tmp_lits
      pl nl (if use_m8 then 2001#32 else 512#32)
      (if use_m8 then 4002#32 else 1024#32) (if use_m8 then 4066#32 else 1040#32)
      (if use_m8 then 4130#32 else 1056#32) (if use_m8 then 4131#32 else 1057#32) np nn
      (if use_m8 then (4192#32).setWidth 64 else 1088#64) (h0.cur_vars <<< (1 : Nat))
      lim_cls use_m8 Jtail) m2 := by
  dsimp only [evGatesAndResExpr]
  let neg_off : BitVec 32 := if use_m8 then 2001#32 else 512#32
  sym =>
   fsteps_nogrp
   ftactic =>
      refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
        (EvGInv F F0 F_cur hp h0 vs0 vs2 R neg_off np nn) ?_ ?_
      · rintro _ ⟨hG, vsG⟩ mG ⟨hsG, hrefsG, halG, hcvG, hscG, hhiG, hpsG, hnsG⟩
        rw [Blocks.get_here]
        have hmG_4 := ev_sep_lr4.mpr hsG.mem
        sym =>
         fsteps_nogrp
         · ftactic =>
            exact ev_finish_hhi hQ hsG (fun _ => hhiG) 20#64 (Or.inr (Or.inr rfl))
              (fun _ => elimVar_unsat_of_inc hsG (by assumption))
         · ftactic =>
            have hmG_v := elimVar_carve_val hsG
            have hvpG : hG.values = h0.values := congrArg FullHdrCfg.values hsG.frame.cfg
            rw [hvpG] at hmG_v
            have hvlG : vsG.values.length = 2 * hG.max_vars.toNat := hsG.lens .values (by decide)
            have hmvG := hsG.bounds.max_vars_lt
            have hcvG_le := hsG.bounds.cur_vars_le
            have hpl_lt : pl.toNat < 2 * hG.cur_vars.toNat := by rw [hcvG]; omega
            clear hmG_4
            sym =>
             fsteps_nogrp
             · ftactic =>
                exact ev_finish_hhi hQ hsG (fun _ => hhiG) 1#64 (Or.inl rfl) (fun h => by cases h)
             · ftactic =>
                have hmG_s := elimVar_carve_scr hsG
                have hspG : hG.scratch_buf = h0.scratch_buf :=
                  congrArg FullHdrCfg.scratch_buf hsG.frame.cfg
                rw [hspG] at hmG_s
                have hslG : vsG.scratch_buf.length = hG.scratch_cap.toNat :=
                  hsG.lens .scratch_buf (by decide)
                have hscG_lt := hsG.cap.scratch_cap_lt
                have hgf_lt : (if use_m8 then (4130#32 : BitVec 32) else 1056#32).toNat <
                    h0.scratch_cap.toNat := by
                  cases hm8 : use_m8 <;>
                    simp only [hm8, ↓reduceIte, Bool.false_eq_true] at huse_bounds ⊢
                  · change 1056 < _; omega
                  · change 4130 < _; omega
                have hrg_lt : (if use_m8 then (4131#32 : BitVec 32) else 1057#32).toNat <
                    h0.scratch_cap.toNat := by
                  cases hm8 : use_m8 <;>
                    simp only [hm8, ↓reduceIte, Bool.false_eq_true] at huse_bounds ⊢
                  · change 1057 < _; omega
                  · change 4131 < _; omega
                have har_pG : hG.arena = h0.arena := congrArg FullHdrCfg.arena hsG.frame.cfg
                clear hmG_v
                sym =>
                 fsteps_nogrp
                 ftactic =>
                  rw [har_pG]
                  have hbhi0 : bveHeapIdx h0 = if use_m8 then 4133 else 1059 := by
                    unfold bveHeapIdx
                    cases hm8 : use_m8 with
                    | true =>
                      simp only [hm8, ↓reduceIte] at huse_bounds ⊢
                      simp [huse_bounds]
                    | false =>
                      simp only [hm8, Bool.false_eq_true, ↓reduceIte] at huse_bounds ⊢
                      simp [Nat.not_le.mpr huse_bounds]
                  exact elimVar_res_loops_wp hF hDec hPush hGP hAsn hsG hv0 hpl_eq hnl_eq
                    hrefsG halG hcvG hscG hscap_ge hhiG
                    (by rw [hbhi0]; cases hm8 : use_m8 <;>
                      simp only [hm8, ↓reduceIte, Bool.false_eq_true] at hnp_le ⊢
                        · change np.toNat ≤ 512 at hnp_le; omega
                        · change np.toNat ≤ 2001 at hnp_le; omega)
                    (by rw [hbhi0]; cases hm8 : use_m8 <;>
                      simp only [hm8, ↓reduceIte, Bool.false_eq_true] at hnn_le ⊢
                        · change nn.toNat ≤ 512 at hnn_le; change 512 + nn.toNat ≤ 1059; omega
                        · change nn.toNat ≤ 2001 at hnn_le; change 2001 + nn.toNat ≤ 4133; omega)
                    (by rw [hbhi0]; cases hm8 : use_m8 <;>
                      simp only [hm8, ↓reduceIte, Bool.false_eq_true] at hnp_le ⊢
                        · change np.toNat ≤ 512 at hnp_le
                          change 1024 + (np.toNat + 31) / 32 ≤ 1059; omega
                        · change np.toNat ≤ 2001 at hnp_le
                          change 4002 + (np.toNat + 31) / 32 ≤ 4133; omega)
                    (by rw [hbhi0]; cases hm8 : use_m8 <;>
                      simp only [hm8, ↓reduceIte, Bool.false_eq_true] at hnn_le ⊢
                        · change nn.toNat ≤ 512 at hnn_le
                          change 1040 + (nn.toNat + 31) / 32 ≤ 1059; omega
                        · change nn.toNat ≤ 2001 at hnn_le
                          change 4066 + (nn.toNat + 31) / 32 ≤ 4133; omega)
                    (by rw [hbhi0]; cases use_m8 <;> decide)
                    (by cases hm8 : use_m8 <;>
                      simp only [hm8, ↓reduceIte, Bool.false_eq_true] at huse_bounds ⊢
                        · change 1088 ≤ _; omega
                        · rw [FC.bv32_setWidth64_toNat]; change 4192 ≤ _; omega)
                    hpos2 hneg2 hpsG hnsG hQ hJtail
      · intro _ hJg
        cases hm8 : use_m8 with
        | true =>
          sym =>
           fsteps_nogrp
           ftactic =>
            have hm8_cap : m8MinCap ≤ h2.scratch_cap.toNat := by
              rw [hsc2]; simp only [m8MinCap, hm8, ↓reduceIte] at huse_bounds ⊢; exact huse_bounds
            refine elimVar_call_find_gates_dir hFGD hs2 hm8_cap hhi2
              (by rw [hcv2]; exact hv0)
              (by simpa [m8NegOff, hm8] using hnp_le) (by simpa [m8NegOff, hm8] using hnn_le)
              (by rw [hcv2, hal2]; exact hpos2)
              (by rw [hcv2, hal2]; simpa [m8NegOff, hm8] using hneg2) ?_
            intro hG vsG mG hsG hrefsG halG hcvG hscG hhiG hpsG hnsG
            exact hJg (hG, vsG) mG
              ⟨hsG, by rw [hrefsG, hal2], halG.trans hal2, hcvG.trans hcv2, hscG.trans hsc2,
               hhiG, hpsG, by simpa [m8NegOff, neg_off, hm8] using hnsG⟩
        | false =>
          have hsc2_lt16 : h2.scratch_cap.toNat < 16384 := by
            rw [hsc2]
            simp only [hm8, Bool.false_eq_true, ↓reduceIte] at huse_bounds
            exact huse_bounds
          have hscr_len : vs2.scratch_buf.length = h2.scratch_cap.toNat :=
            hs2.lens .scratch_buf (by decide)
          have h1056_lt : 1056 < vs2.scratch_buf.length := by rw [hscr_len, hsc2]; omega
          have h1057_lt : 1057 < vs2.scratch_buf.length := by rw [hscr_len, hsc2]; omega
          have hsp_eq : h2.scratch_buf = h0.scratch_buf :=
            congrArg FullHdrCfg.scratch_buf hs2.frame.cfg
          have hm_c := elimVar_carve_res_wr hs2
          rw [hsp_eq] at hm_c
          sym =>
           fsteps_nogrp
           ftactic =>
            let scr' := (vs2.scratch_buf.set 1056 0#32).set 1057 0#32
            have hbhi2_eq : bveHeapIdx h2 = 1059 := by
              unfold bveHeapIdx; simp [Nat.not_le.mpr hsc2_lt16]
            have hhiG : (scr'[bveHeapIdx h2]?.getD 0#32).toNat ≤ h2.cur_vars.toNat := by
              rw [hbhi2_eq]
              have hne1 : 1057 ≠ 1059 := by omega
              have hne2 : 1056 ≠ 1059 := by omega
              simpa [scr', List.getElem?_set_ne hne1, List.getElem?_set_ne hne2, hbhi2_eq]
                using hhi2
            refine hJg (h2, { vs2 with scratch_buf := scr' }) _
              ⟨elimVar_update_scr_res hs2 (by simp [scr', hscr_len]) (by rw [hsp_eq]; framecalc),
               by rw [hal2], hal2, hcv2, hsc2, hhiG,
               fun i hi => by
                 have hlt : i < 512 := by simpa [hm8] using Nat.lt_of_lt_of_le hi hnp_le
                 dsimp only [scr']
                 rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)],
               fun j hj => by
                 have hlt : j < 512 := by simpa [hm8] using Nat.lt_of_lt_of_le hj hnn_le
                 have hne1 : 1057 ≠ neg_off.toNat + j := by simp [neg_off, hm8]; omega
                 have hne2 : 1056 ≠ neg_off.toNat + j := by simp [neg_off, hm8]; omega
                 dsimp only [scr']
                 rw [List.getElem?_set_ne hne1, List.getElem?_set_ne hne2]⟩

private theorem ev_wp_let_add64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {args : Tup (Arg Val) [i64, i64]} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (args.1.val + args.2.1.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) args) k) m := by
  rw [wp_let_add_eq]; exact h

private c0_subexpr_slice! evEntryTernSlice from kissat_eliminate_variable_body at
  []
  cut [kAfterTern at [to_jnz, jnzF, to_group 7, body 0]]

private c0_subexpr! evAfterTernSub from kissat_eliminate_variable_body at
  [to_jnz, jnzF, to_group 7, body 0]

private c0_subexpr_slice! evCollectSlice from evAfterTernSub at
  []
  cut [kPost at [to_call "kissat_bve_collect_occurrences" 2, callSkip]]

private c0_subexpr! evPostCollectSub from evAfterTernSub at
  [to_call "kissat_bve_collect_occurrences" 2, callSkip]

private c0_subexpr_slice! evPostDispatchSlice from evPostCollectSub at
  []
  cut [kPure at [body 0],
       kAfterExtOk at [entry, body 0, body 0, to_jnz 2, jnzF, body 0,
                       to_group, body 0, to_group, body 0]]

private noncomputable def EvPreTailInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr) (vs0 vs2 : ArrVals)
    (R : Mem 64 → Prop) (neg_off np nn : BitVec 32) (r_off : BitVec 64) :
    (BitVec 64 × BitVec 64 × BitVec 64 × Bool × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (rp, _r_cnt, _w_est, _fit, hT, vsT) mT =>
    ElimVarInv F F0 F_cur hp h0 vs0 R hT vsT mT ∧
    arenaClauseRefs vsT.arena hT.arena_len.toNat =
      arenaClauseRefs vs2.arena h0.arena_len.toNat ∧
    hT.arena_len = h0.arena_len ∧
    hT.cur_vars = h0.cur_vars ∧
    hT.scratch_cap = h0.scratch_cap ∧
    (∀ i < np.toNat, vsT.scratch_buf[i]? = vs2.scratch_buf[i]?) ∧
    (∀ j < nn.toNat,
      vsT.scratch_buf[neg_off.toNat + j]? = vs2.scratch_buf[neg_off.toNat + j]?) ∧
    (vsT.scratch_buf[bveHeapIdx hT]?.getD 0#32).toNat ≤ hT.cur_vars.toNat ∧
    r_off.toNat ≤ rp.toNat ∧
    rp.toNat ≤ h0.scratch_cap.toNat ∧
    ResBufOk F_cur h0.cur_vars.toNat vsT.scratch_buf rp.toNat r_off.toNat

private theorem ev_entry_tern_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h0 : FullHdr} {R_hdr : Mem 64 → Prop} {m : Mem 64}
    {kAfterTern : BitVec 64 → Bool → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 32 → BitVec 32 → BitVec 32 → BitVec 64 → Expr Val Cont [i64]}
    (hm : (Eq (h0.At hp) ⋆ R_hdr) m)
    (hSmall : Unit → Q (1#64, ()) m)
    (hGe : 2048 ≤ h0.scratch_cap.toNat →
      let use_m8 := BitVec.ule 16384#64 h0.scratch_cap
      wp Γ Q X (kAfterTern h0.scratch_cap use_m8
        (if use_m8 then 2001#32 else 512#32) (if use_m8 then 2001#32 else 512#32)
        (if use_m8 then 4002#32 else 1024#32) (if use_m8 then 4066#32 else 1040#32)
        (if use_m8 then 4130#32 else 1056#32) (if use_m8 then 4131#32 else 1057#32)
        (if use_m8 then (4192#32).setWidth 64 else 1088#64)) m) :
    wp Γ Q X (evEntryTernSlice hp kAfterTern) m := by
  unfold evEntryTernSlice
  have h_sc_load : loadVal m i64 (hp + 928#64) = some h0.scratch_cap := by
    have hm_sc : (bytes hp h0.toBytes ⋆ R_hdr) m := hm
    rw [FC.bytes_slice hp h0.toBytes 928 8 (by rw [FullHdr.toBytes_length]; decide)
      (by rw [FullHdr.toBytes_length]; decide), FullHdr.slice_scratch_cap, sep_assoc] at hm_sc
    exact FC.C0Stepper.loadVal_toBytes_bv_of_sep (n := 64) hm_sc (by decide)
  refine ev_wp_let_add64 ?_
  refine wp_load_of (v := h0.scratch_cap) (by dsimp only [Arg.val]; exact h_sc_load) ?_
  refine wp_let_cmp _ _ _ _ _ _ rfl ?_
  refine wp_jnz_of (fun _ => ?_) (fun hlt => ?_)
  · sym =>
      fsteps_nogrp
      ftactic => exact hSmall ()
  · refine wp_let_cmp _ _ _ _ _ _ rfl ?_
    have hscap_ge : 2048 ≤ h0.scratch_cap.toNat := by
      have hlt' : ¬ h0.scratch_cap.toNat < 2048 := by
        simpa [cast_eq, liftCmp, CmpOp.evalBits, BitVec.ult] using hlt
      omega
    let use_m8 := BitVec.ule 16384#64 h0.scratch_cap
    refine wp_ternary_u32 use_m8 2001#32 512#32 _ ?_
    refine wp_ternary_u32 use_m8 2001#32 512#32 _ ?_
    refine wp_ternary_u32 use_m8 4002#32 1024#32 _ ?_
    refine wp_ternary_u32 use_m8 4066#32 1040#32 _ ?_
    refine wp_ternary_u32 use_m8 4130#32 1056#32 _ ?_
    refine wp_ternary_u32 use_m8 4131#32 1057#32 _ ?_
    refine wp_ternary_u64_zext use_m8 4192#32 1088#64 _ ?_
    dsimp only
    exact hGe hscap_ge

private theorem ev_collect_slice_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {v : BitVec 32}
    {use_m8 : Bool} {h0 : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    {kPost : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      Expr Val Cont [i64]}
    (hCol : Γ.Has "kissat_bve_collect_occurrences" bveCollectOccurrencesSpec)
    (hs0 : ElimVarInv F F0 F_cur hp h0 vs0 R h0 vs0 m)
    (hv0 : v.toNat < h0.cur_vars.toNat)
    (hval0 : vs0.values[2 * v.toNat]?.getD 0#8 = 0#8)
    (hval_nl0 : vs0.values[2 * v.toNat + 1]?.getD 0#8 = 0#8)
    (hhi0 : 2048 ≤ h0.scratch_cap.toNat →
      (vs0.scratch_buf[bveHeapIdx h0]?.getD 0#32).toNat ≤ h0.cur_vars.toNat)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat)
    (hpl_toNat : (v <<< (1 : Nat)).toNat = 2 * v.toNat)
    (hnl_toNat : ((v <<< (1 : Nat)) ||| (1 : BitVec 32)).toNat = 2 * v.toNat + 1)
    (huse_eq : use_m8 = BitVec.ule 16384#64 h0.scratch_cap)
    (hk : ∀ (cv2 : BitVec 64) (pl nl np nn : BitVec 32) (h2 : FullHdr) (vs2 : ArrVals)
        (m2 : Mem 64),
      cv2 = h0.cur_vars <<< (1 : Nat) →
      pl.toNat = 2 * v.toNat → nl.toNat = 2 * v.toNat + 1 →
      (if use_m8 then 16384 ≤ h0.scratch_cap.toNat else h0.scratch_cap.toNat < 16384) →
      bveHeapIdx h0 = (if use_m8 then 4133 else 1059) →
      ElimVarInv F F0 F_cur hp h0 vs0 R h2 vs2 m2 →
      h2.arena_len = h0.arena_len → h2.cur_vars = h0.cur_vars →
      h2.scratch_cap = h0.scratch_cap →
      (vs2.scratch_buf[bveHeapIdx h2]?.getD 0#32).toNat ≤ h2.cur_vars.toNat →
      ((np = 0xFFFFFFFF#32) ∨
        (np.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat ∧
         ∀ i < np.toNat,
           BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
             (2 * v.toNat) (vs2.scratch_buf[i]?.getD 0#32))) →
      ((nn = 0xFFFFFFFF#32) ∨
        (nn.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat ∧
         ∀ j < nn.toNat,
           BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
             (2 * v.toNat + 1)
             (vs2.scratch_buf[(if use_m8 then (2001#32 : BitVec 32)
               else 512#32).toNat + j]?.getD 0#32))) →
      wp Γ Q X (kPost h0.scratch_buf h0.values h0.tmp_lits h0.watch_vec cv2
        h0.arena_cap h0.wcap pl nl np nn) m2) :
    wp Γ Q X (evCollectSlice hp v (if use_m8 then 2001#32 else 512#32)
      (if use_m8 then 2001#32 else 512#32) kPost) m := by
  unfold evCollectSlice
  have hm0_4 := ev_sep_lr4.mpr hs0.mem
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hm0_4
      have huse_bounds :
          (if use_m8 then 16384 ≤ h0.scratch_cap.toNat else h0.scratch_cap.toNat < 16384) := by
        cases hm8 : use_m8 with
        | true =>
          simp only [↓reduceIte]
          have : (16384#64 : BitVec 64).toNat ≤ h0.scratch_cap.toNat := by
            rw [huse_eq] at hm8; simpa [BitVec.ule] using hm8
          simpa using this
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have : ¬ (16384#64 : BitVec 64).toNat ≤ h0.scratch_cap.toNat := fun hle => by
            have : use_m8 = true := by rw [huse_eq]; simpa [BitVec.ule] using hle
            rw [hm8] at this; cases this
          change ¬ 16384 ≤ h0.scratch_cap.toNat at this; omega
      have hbhi0 : bveHeapIdx h0 = if use_m8 then 4133 else 1059 := by
        unfold bveHeapIdx
        cases hm8 : use_m8 with
        | true =>
          simp only [hm8, ↓reduceIte] at huse_bounds ⊢
          simp [huse_bounds]
        | false =>
          simp only [hm8, Bool.false_eq_true, ↓reduceIte] at huse_bounds ⊢
          simp [Nat.not_le.mpr huse_bounds]
      refine elimVar_call_collect hF hCol hs0 (out_off := 0)
        (by dsimp only; rw [hpl_toNat]; omega) (by simp)
        (by cases hm8 : use_m8 <;>
          simp only [hm8, ↓reduceIte, Bool.false_eq_true] at huse_bounds ⊢
            · change 0 + 512 ≤ _; omega
            · change 0 + 2001 ≤ _; omega)
        (fun _ => by rw [hbhi0]; cases use_m8 <;> decide)
        (by rw [hpl_toNat]; exact hval0) hhi0 ?_
      intro np h1 vs1 m1 hs1 hcfg1 hal1 hcv1 hsc1 hval1 _ hhi1 hnp_post har1
      have hscr_p1 : h1.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg1
      have hbhi1 : bveHeapIdx h1 = bveHeapIdx h0 := by simp only [bveHeapIdx, hsc1]
      sym =>
        fsteps_nogrp
        ftactic =>
          have hneg_ptr :
              h0.scratch_buf +
                (if use_m8 then (2001#32 : BitVec 32) else 512#32).setWidth 64 * 4#64 =
              h1.scratch_buf + BitVec.ofNat 64
                (4 * (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat) := by
            rw [hscr_p1]
            exact congrArg (h0.scratch_buf + ·) (by cases use_m8 <;> decide)
          refine elimVar_call_collect hF hCol hs1
            (out_off := (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat)
            (by dsimp only; rw [hcv1, hnl_toNat]; omega) hneg_ptr
            (by rw [hsc1]; cases hm8 : use_m8 <;>
              simp only [hm8, ↓reduceIte, Bool.false_eq_true] at huse_bounds ⊢
                · change 512 + 512 ≤ _; omega
                · change 2001 + 2001 ≤ _; omega)
            (fun _ => by rw [hbhi1, hbhi0]; cases use_m8 <;> decide)
            (by rw [hnl_toNat, hval1]; exact hval_nl0)
            (fun h => hhi1 (by rw [← hsc1]; exact h)) ?_
          intro nn h2 vs2 m2 hs2 _ hal2 hcv2 hsc2 _ hpres2 hhi2 hnn_post har2
          have hal20 : h2.arena_len = h0.arena_len := hal2.trans hal1
          have hcv20 : h2.cur_vars = h0.cur_vars := hcv2.trans hcv1
          have hsc20 : h2.scratch_cap = h0.scratch_cap := hsc2.trans hsc1
          have hhi2' : (vs2.scratch_buf[bveHeapIdx h2]?.getD 0#32).toNat ≤ h2.cur_vars.toNat :=
            hhi2 (by rw [hsc1]; exact hscap_ge)
          have hnp_post2 : (np = 0xFFFFFFFF#32) ∨
              (np.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat ∧
               ∀ i < np.toNat,
                 BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
                   (2 * v.toNat) (vs2.scratch_buf[i]?.getD 0#32)) := by
            rcases hnp_post with hff | ⟨hle, hent⟩
            · exact Or.inl hff
            · refine Or.inr ⟨hle, fun i hi => ?_⟩
              have hp_eq := hpres2 i
                (by
                  rw [hsc1]; cases hm8 : use_m8 <;>
                    simp only [hm8, ↓reduceIte, Bool.false_eq_true] at hle huse_bounds ⊢
                  · change np.toNat ≤ 512 at hle; omega
                  · change np.toNat ≤ 2001 at hle; omega)
                (Or.inl (by omega))
                (fun _ => by
                  rw [hbhi1, hbhi0]; cases hm8 : use_m8 <;>
                    simp only [hm8, ↓reduceIte, Bool.false_eq_true] at hle ⊢
                  · change np.toNat ≤ 512 at hle; omega
                  · change np.toNat ≤ 2001 at hle; omega)
              have h1i := hent i hi
              rw [Nat.zero_add] at h1i
              rw [hp_eq, har2, har1]
              simpa only [hpl_toNat] using h1i
          have hnn_post2 : (nn = 0xFFFFFFFF#32) ∨
              (nn.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat ∧
               ∀ j < nn.toNat,
                 BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
                   (2 * v.toNat + 1)
                   (vs2.scratch_buf[(if use_m8 then (2001#32 : BitVec 32)
                     else 512#32).toNat + j]?.getD 0#32)) := by
            rcases hnn_post with hff | ⟨hle, hent⟩
            · exact Or.inl hff
            · refine Or.inr ⟨hle, fun j hj => ?_⟩
              have h1j := hent j hj
              rw [hal1, hcv1] at h1j
              rw [har2]
              simpa only [hnl_toNat] using h1j
          exact hk _ _ _ np nn h2 vs2 m2 rfl hpl_toNat hnl_toNat huse_bounds hbhi0
            hs2 hal20 hcv20 hsc20 hhi2' hnp_post2 hnn_post2

private theorem ev_post_dispatch_slice_wp {Γ : Env} {F : ElimExtraFrame}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {v np nn : BitVec 32}
    {use_m8 : Bool} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    {kPure : Expr Val Cont [i64]} {kAfterExtOk : Bool → Bool → Expr Val Cont [i64]}
    (hNeed : Γ.Has "kissat_bve_extend_need" bveExtendNeedSpec)
    (hs2 : ElimVarInv F F0 F_cur hp h0 vs0 R h2 vs2 m2)
    (hal20 : h2.arena_len = h0.arena_len) (hcv20 : h2.cur_vars = h0.cur_vars)
    (hsc20 : h2.scratch_cap = h0.scratch_cap)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat)
    (huse_bounds : if use_m8 then 16384 ≤ h0.scratch_cap.toNat else h0.scratch_cap.toNat < 16384)
    (hhi2' : (vs2.scratch_buf[bveHeapIdx h2]?.getD 0#32).toNat ≤ h2.cur_vars.toNat)
    (hnp_post2 : (np = 0xFFFFFFFF#32) ∨
      (np.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat ∧
       ∀ i < np.toNat,
         BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
           (2 * v.toNat) (vs2.scratch_buf[i]?.getD 0#32)))
    (hnn_post2 : (nn = 0xFFFFFFFF#32) ∨
      (nn.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat ∧
       ∀ j < nn.toNat,
         BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
           (2 * v.toNat + 1)
           (vs2.scratch_buf[(if use_m8 then (2001#32 : BitVec 32)
             else 512#32).toNat + j]?.getD 0#32)))
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hPure : wp Γ Q X kPure m2)
    (hAfter : np ≠ 0xFFFFFFFF#32 → nn ≠ 0xFFFFFFFF#32 →
      ∀ (push_pos ext_ok : Bool), wp Γ Q X (kAfterExtOk push_pos ext_ok) m2) :
    wp Γ Q X (evPostDispatchSlice hp (if use_m8 then 2001#32 else 512#32) np nn
      kPure kAfterExtOk) m2 := by
  unfold evPostDispatchSlice
  let neg_off : BitVec 32 := if use_m8 then 2001#32 else 512#32
  refine wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ m' => m' = m2) ?_ ?_
  · rintro _ ⟨⟩ m' hm'; subst m'; rw [Blocks.get_here]; exact hPure
  · intro _ hJpure
    refine wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ m' => m' = m2) ?_ ?_
    · rintro _ ⟨⟩ m' hm'; subst m'; rw [Blocks.get_here]
      refine wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ m' => m' = m2) ?_ ?_
      · rintro _ ⟨⟩ m' hm'; subst m'; rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact ev_finish_hhi hQ hs2 (fun _ => hhi2') 1#64 (Or.inl rfl)
                (fun h => by cases h)
          · ftactic =>
              exact ev_finish_hhi hQ hs2 (fun _ => hhi2') 1#64 (Or.inl rfl)
                (fun h => by cases h)
          · ftactic =>
              have hnp_ne : np ≠ 0xFFFFFFFF#32 := by assumption
              have hnn_ne : nn ≠ 0xFFFFFFFF#32 := by assumption
              have hnp_ok : np.toNat ≤ neg_off.toNat ∧
                  ∀ i < np.toNat,
                    BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
                      (2 * v.toNat) (vs2.scratch_buf[i]?.getD 0#32) :=
                hnp_post2.resolve_left hnp_ne
              have hnn_ok : nn.toNat ≤ neg_off.toNat ∧
                  ∀ j < nn.toNat,
                    BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
                      (2 * v.toNat + 1) (vs2.scratch_buf[neg_off.toNat + j]?.getD 0#32) :=
                hnn_post2.resolve_left hnn_ne
              have hnp_bd : np.toNat ≤ h0.scratch_cap.toNat := by
                have h1 := hnp_ok.1
                cases hm8 : use_m8 <;>
                  simp only [neg_off, hm8, ↓reduceIte, Bool.false_eq_true] at h1 huse_bounds
                · change np.toNat ≤ 512 at h1; omega
                · change np.toNat ≤ 2001 at h1; omega
              have hnn_bd : neg_off.toNat + nn.toNat ≤ h0.scratch_cap.toNat := by
                have h1 := hnn_ok.1
                cases hm8 : use_m8 <;>
                  simp only [neg_off, hm8, ↓reduceIte, Bool.false_eq_true] at h1 huse_bounds ⊢
                · change nn.toNat ≤ 512 at h1; change 512 + nn.toNat ≤ _; omega
                · change nn.toNat ≤ 2001 at h1; change 2001 + nn.toNat ≤ _; omega
              refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
                (fun _ m' => m' = m2) ?_ ?_
              · rintro _ ⟨⟩ m' hm'; subst m'; rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_state (ts := [i64]) (α := BitVec 64) (fun x => (x, ()))
                      (fun _ m' => m' = m2) ?_ ?_
                    · rintro _ _ext_need m' hm'; subst m'; rw [Blocks.get_here]
                      have hm2_4 := ev_sep_lr4.mpr hs2.mem
                      refine wp_join_state (ts := [.bool]) (α := Bool) (fun x => (x, ()))
                        (fun _ m' => m' = m2) ?_ ?_
                      · rintro _ ext_ok m' hm'; subst m'; rw [Blocks.get_here]
                        exact hAfter hnp_ne hnn_ne _ ext_ok
                      · intro _ _hJek
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact rfl
                          · ftactic => exact rfl
                          · ftactic => exact rfl
                    · intro _ hJen
                      refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
                        (fun _ m' => m' = m2) ?_ ?_
                      · rintro _ ⟨⟩ m' hm'; subst m'; rw [Blocks.get_here]
                        refine wp_join_state (ts := [i64]) (α := BitVec 64)
                          (fun x => (x, ())) (fun _ m' => m' = m2) ?_ ?_
                        · rintro _ x m' hm'; subst m'; rw [Blocks.get_here]; exact hJen x m2 rfl
                        · intro _ _hJen2
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact rfl
                            · ftactic => exact rfl
                            · ftactic => exact rfl
                      · intro _ hJen1
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact hJen1 () m2 rfl
                          · ftactic => exact hJen1 () m2 rfl
                          · ftactic =>
                              refine wp_join_state (ts := [i64]) (α := BitVec 64)
                                (fun x => (x, ())) (fun _ m' => m' = m2) ?_ ?_
                              · rintro _ _x m' hm'; subst m'; rw [Blocks.get_here]
                                sym => fsteps_nogrp; ftactic => exact rfl
                              · intro _ hJen3
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      refine elimVar_call_extend_need hNeed hs2
                                        (by change 0 + np.toNat ≤ h2.scratch_cap.toNat
                                            rw [Nat.zero_add, hsc20]; exact hnp_bd)
                                        (fun i hi => by
                                          change BveWeakItemOk h2.cur_vars.toNat
                                            h2.arena_len.toNat vs2.arena
                                            (vs2.scratch_buf[0 + i]?.getD 0#32)
                                          rw [Nat.zero_add, hcv20, hal20]
                                          exact bveWeakItemOk_of_entry (hnp_ok.2 i hi)) ?_
                                      intro r; exact hJen3 r m2 rfl
                                  · ftactic =>
                                      refine elimVar_call_extend_need hNeed hs2
                                        (by rw [hsc20]; exact hnn_bd)
                                        (fun j hj => by
                                          rw [hcv20, hal20]
                                          exact bveWeakItemOk_of_entry (hnn_ok.2 j hj)) ?_
                                      intro r; exact hJen3 r m2 rfl
              · intro _ hJ2k
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact ev_finish_hhi hQ hs2 (fun _ => hhi2') 1#64 (Or.inl rfl)
                        (fun h => by cases h)
                  · ftactic => exact hJ2k () m2 rfl
                  · ftactic => exact hJ2k () m2 rfl
                  · ftactic => exact hJ2k () m2 rfl
      · intro _ hJrest
        sym =>
          fsteps_nogrp
          · ftactic => exact hJpure () m2 rfl
          · ftactic => exact hJrest () m2 rfl
          · ftactic => exact hJrest () m2 rfl
    · intro _ hJ1
      sym =>
        fsteps_nogrp
        · ftactic => exact hJpure () m2 rfl
        · ftactic => exact hJ1 () m2 rfl
        · ftactic => exact hJ1 () m2 rfl

private theorem ev_post_collect_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp cv2 : BitVec 64} {v pl nl np nn : BitVec 32}
    {use_m8 : Bool} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hRem : Γ.Has "kissat_remove_binary_watch" (removeBinaryWatchSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hDeact : Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith F))
    (hNeed : Γ.Has "kissat_bve_extend_need" bveExtendNeedSpec)
    (hWU : Γ.Has "kissat_bve_weaken_unit" (bveWeakenUnitSpecWith F))
    (hWC : Γ.Has "kissat_bve_weaken_clauses" (bveWeakenClausesSpecWith F))
    (hFGD : Γ.Has "kissat_find_gates_dir" (findGatesDirSpecWith F))
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hDef : Γ.Has "kissat_defrag_vectors" (defragVectorsSpecWith F))
    (hCom : Γ.Has "kissat_bve_commit_resolvents" (bveCommitResolventsSpecWith F))
    (hs2 : ElimVarInv F F0 F_cur hp h0 vs0 R h2 vs2 m2)
    (hal20 : h2.arena_len = h0.arena_len) (hcv20 : h2.cur_vars = h0.cur_vars)
    (hsc20 : h2.scratch_cap = h0.scratch_cap)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat)
    (huse_bounds : if use_m8 then 16384 ≤ h0.scratch_cap.toNat else h0.scratch_cap.toNat < 16384)
    (hbhi0 : bveHeapIdx h0 = if use_m8 then 4133 else 1059)
    (hhi2' : (vs2.scratch_buf[bveHeapIdx h2]?.getD 0#32).toNat ≤ h2.cur_vars.toNat)
    (hv0 : v.toNat < h0.cur_vars.toNat)
    (hcv2_eq : cv2 = h0.cur_vars <<< (1 : Nat))
    (hpl_toNat : pl.toNat = 2 * v.toNat) (hnl_toNat : nl.toNat = 2 * v.toNat + 1)
    (hnp_post2 : (np = 0xFFFFFFFF#32) ∨
      (np.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat ∧
       ∀ i < np.toNat,
         BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
           (2 * v.toNat) (vs2.scratch_buf[i]?.getD 0#32)))
    (hnn_post2 : (nn = 0xFFFFFFFF#32) ∨
      (nn.toNat ≤ (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat ∧
       ∀ j < nn.toNat,
         BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
           (2 * v.toNat + 1)
           (vs2.scratch_buf[(if use_m8 then (2001#32 : BitVec 32)
             else 512#32).toNat + j]?.getD 0#32)))
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (evPostCollectSub hp v h0.scratch_cap use_m8
      (if use_m8 then 2001#32 else 512#32)
      (if use_m8 then 4002#32 else 1024#32) (if use_m8 then 4066#32 else 1040#32)
      (if use_m8 then 4130#32 else 1056#32) (if use_m8 then 4131#32 else 1057#32)
      (if use_m8 then (4192#32).setWidth 64 else 1088#64)
      h0.scratch_buf h0.values h0.tmp_lits h0.watch_vec cv2 h0.arena_cap h0.wcap
      pl nl np nn) m2 := by
  subst hcv2_eq
  fsplit_wp (ev_post_dispatch_slice_wp (v := v) hNeed hs2 hal20 hcv20 hsc20
    hscap_ge huse_bounds hhi2' hnp_post2 hnn_post2 hQ
    (by
      have hwv_p2 : h2.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hs2.frame.cfg
      have hval_p2 : h2.values = h0.values := congrArg FullHdrCfg.values hs2.frame.cfg
      have hscr_p2 : h2.scratch_buf = h0.scratch_buf :=
        congrArg FullHdrCfg.scratch_buf hs2.frame.cfg
      rw [← hwv_p2, ← hval_p2, ← hscr_p2]
      have hs2_self : ElimVarInv F F0 F_cur hp h2 vs2 R h2 vs2 m2 :=
        ⟨ElimVarFrame.refl hs2.cap.extend_len_le hs2.cap.tmp_len_le hs2.frame.cur_level_zero,
         hs2.bounds, hs2.cap, hs2.lens, hs2.wit, hs2.lm, hs2.tmk, hs2.nodup,
         fun _ h => h, hs2.dense, rfl, hs2.mem⟩
      exact elimVar_pure_fast_wp hF hRem hDeact hDec hPush hs2_self
        (by rw [hsc20]; exact hscap_ge) hhi2'
        (by rw [hcv20]; exact hv0) (by rw [hcv20, hpl_toNat]; omega)
        (by rw [hcv20, hnl_toNat]; omega)
        fun r h' vs' m' hfr' hb' hl' hw' hlm' htmk' hnd' hhi' hrm' hrdom huns hgu23' hm' =>
          hQ r h' vs' m' (hs2.frame.trans hfr') hb' hl' hw' hlm' htmk' hnd' hhi'
            (fun cr hcr => hrm' cr (hs2.refs_mono cr hcr)) hrdom huns
            (hgu23'.trans hs2.gu23) hm')
    (fun hnp_ne hnn_ne _push_pos ext_ok => by
      let neg_off : BitVec 32 := if use_m8 then 2001#32 else 512#32
      let r_off : BitVec 64 := if use_m8 then (4192#32).setWidth 64 else 1088#64
      have hnp_ok := hnp_post2.resolve_left hnp_ne
      have hnn_ok := hnn_post2.resolve_left hnn_ne
      have hnp_bd : np.toNat ≤ h0.scratch_cap.toNat := by
        have h1 := hnp_ok.1
        cases hm8 : use_m8 <;>
          simp only [hm8, ↓reduceIte, Bool.false_eq_true] at h1 huse_bounds
        · change np.toNat ≤ 512 at h1; omega
        · change np.toNat ≤ 2001 at h1; omega
      have hnn_bd : neg_off.toNat + nn.toNat ≤ h0.scratch_cap.toNat := by
        have h1 := hnn_ok.1
        cases hm8 : use_m8 <;>
          simp only [neg_off, hm8, ↓reduceIte, Bool.false_eq_true] at h1 huse_bounds ⊢
        · change nn.toNat ≤ 512 at h1; change 512 + nn.toNat ≤ _; omega
        · change nn.toNat ≤ 2001 at h1; change 2001 + nn.toNat ≤ _; omega
      have hnp_hi : np.toNat ≤ bveHeapIdx h0 := by
        have h1 := hnp_ok.1; rw [hbhi0]
        cases hm8 : use_m8 <;>
          simp only [hm8, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
        · change np.toNat ≤ 512 at h1; omega
        · change np.toNat ≤ 2001 at h1; omega
      have hnn_hi : neg_off.toNat + nn.toNat ≤ bveHeapIdx h0 := by
        have h1 := hnn_ok.1; rw [hbhi0]
        cases hm8 : use_m8 <;>
          simp only [neg_off, hm8, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
        · change nn.toNat ≤ 512 at h1; change 512 + nn.toNat ≤ 1059; omega
        · change nn.toNat ≤ 2001 at h1; change 2001 + nn.toNat ≤ 4133; omega
      refine ev_pure_weaken_wp hF hWU hDeact hs2 hal20 hcv20 hsc20
        hscap_ge hhi2' hv0 (by rw [hpl_toNat]; omega)
        (by rw [hnl_toNat]; omega) hnp_bd hnn_bd hnp_hi hnn_hi
        (fun i hi => bveWeakItemOk_of_entry (hnp_ok.2 i hi))
        (fun j hj => bveWeakItemOk_of_entry (hnn_ok.2 j hj)) hQ ?_
      have hm2_4b := ev_sep_lr4.mpr hs2.mem
      sym =>
        fsteps_nogrp
        ftactic =>
          clear hm2_4b
          refine wp_join_state (ts := [i64, i64, i64, .bool])
            (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool × FullHdr × ArrVals)
            (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
            (EvPreTailInv F F0 F_cur hp h0 vs0 vs2 R neg_off np nn r_off) ?_ ?_
          · rintro _ ⟨rp, _r_cnt, _w_est, _fit, hT, vsT⟩ mT
              ⟨hsT, hrefsT, halT, hcvT, hscT, hpsT, hnsT, hhiT, hr_lo, hr_hi, hresT⟩
            rw [Blocks.get_here]; dsimp only
            have hbhiT : bveHeapIdx hT = bveHeapIdx h0 := by simp only [bveHeapIdx, hscT]
            exact elimVar_tail_wp (ext_ok := ext_ok) hF hDef hWC hWU
              hDeact hCom hsT (by rw [hscT]; omega) hhiT hv0
              (by rw [hpl_toNat]; omega) (by rw [hnl_toNat]; omega)
              (by rw [hscT]; exact hnp_bd) (by rw [hscT]; exact hnn_bd)
              (by rw [hbhiT]; exact hnp_hi) (by rw [hbhiT]; exact hnn_hi)
              (fun i hi => by
                rw [hcvT, hpsT i hi]
                exact bveWeakItemOk_congr_refs
                  (bveWeakItemOk_of_entry (hnp_ok.2 i hi)) hrefsT)
              (fun j hj => by
                rw [hcvT, hnsT j hj]
                exact bveWeakItemOk_congr_refs
                  (bveWeakItemOk_of_entry (hnn_ok.2 j hj)) hrefsT)
              hr_lo (by rw [hscT]; exact hr_hi) (by rw [hcvT]; exact hresT) hQ
          · intro _ hJtail
            refine ev_gates_and_res_wp hF hDec hPush hFGD hGP hAsn
              hs2 hal20 hcv20 hsc20 hscap_ge huse_bounds hhi2' hv0
              hpl_toNat hnl_toNat hnp_ok.1 hnn_ok.1 hnp_ok.2 hnn_ok.2 hQ ?_
            intro rp r_cnt w_est fit hT vsT mT hsT hrefsT halT hcvT hscT
              hpsT hnsT hhiT hr_lo hr_hi hresT
            exact hJtail (rp, r_cnt, w_est, fit, hT, vsT) mT
              ⟨hsT, hrefsT, halT, hcvT, hscT, hpsT, hnsT, hhiT, hr_lo, hr_hi, hresT⟩))

/-- Framing-parametric WP soundness theorem for `kissat_eliminate_variable`. -/
private theorem kissat_eliminate_variable_wp_framed {Γ : Env} {F : ElimExtraFrame}
    (hF : ElimFrameOk F)
    (hCol : Γ.Has "kissat_bve_collect_occurrences" bveCollectOccurrencesSpec)
    (hRem : Γ.Has "kissat_remove_binary_watch" (removeBinaryWatchSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hDeact : Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith F))
    (hNeed : Γ.Has "kissat_bve_extend_need" bveExtendNeedSpec)
    (hWU : Γ.Has "kissat_bve_weaken_unit" (bveWeakenUnitSpecWith F))
    (hWC : Γ.Has "kissat_bve_weaken_clauses" (bveWeakenClausesSpecWith F))
    (hFGD : Γ.Has "kissat_find_gates_dir" (findGatesDirSpecWith F))
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hDef : Γ.Has "kissat_defrag_vectors" (defragVectorsSpecWith F))
    (hCom : Γ.Has "kissat_bve_commit_resolvents" (bveCommitResolventsSpecWith F)) :
    ∀ a m Q X, eliminateVariableSpecWith F a m Q X →
      Func.wp Γ kissat_eliminate_variable_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, vs0, R, hb0, hcap0, hlen0, hw0, hlm0, htmk0, hnd0, hl00, hd0, hv0,
     hval0, hhi0, hm0, hQ⟩
  have hs0 : ElimVarInv F F0 F_cur hp h0 vs0 R h0 vs0 m :=
    ⟨ElimVarFrame.refl hcap0.extend_len_le hcap0.tmp_len_le hl00,
     hb0, hcap0, hlen0, hw0, hlm0, htmk0, hnd0, fun _ h => h, hd0, rfl, hm0⟩
  have hmv0 : h0.max_vars.toNat < 2 * dimacsBound := hb0.max_vars_lt
  have _hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hb0.cur_vars_le
  have hpl_toNat : (v <<< (1 : Nat)).toNat = 2 * v.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by unfold dimacsBound at hmv0; omega)]
    omega
  have hnl_toNat : ((v <<< (1 : Nat)) ||| (1 : BitVec 32)).toNat = 2 * v.toNat + 1 := by
    rw [BitVec.toNat_or, hpl_toNat, show (1 : BitVec 32).toNat = 1 from rfl]
    exact ev_two_mul_or_one v.toNat
  have hval_nl0 : vs0.values[2 * v.toNat + 1]?.getD 0#8 = 0#8 := by
    have hdom := hw0.vals_domain (2 * v.toNat + 1) (by omega)
    have h1 := hw0.vals_neg_iff (2 * v.toNat) (by omega)
    have h2 := hw0.vals_neg_iff (2 * v.toNat + 1) (by omega)
    have h2x : (2 * v.toNat + 1) ^^^ 1 = 2 * v.toNat := by
      rw [← nat_two_mul_xor1, nat_xor1_xor1]
    rw [nat_two_mul_xor1] at h1
    rw [h2x] at h2
    rcases hdom with h0v | h1v | hfv
    · exact h0v
    · have := h1.mpr h1v; rw [hval0] at this; cases this
    · have := h2.mp hfv; rw [hval0] at this; cases this
  have hm_hdr0 : (Eq (h0.At hp) ⋆ (ArrSet h0 elimVarArrs vs0 ⋆ (F hp h0 ⋆ R))) m := by
    simpa only [sep_assoc] using hm0
  unfold Func.wp
  fsplit_wp (ev_entry_tern_slice_wp hm_hdr0
    (fun _ => ev_finish_hhi hQ hs0 hhi0 1#64 (Or.inl rfl) (fun h => by cases h))
    (fun hscap_ge => by
      clear hm_hdr0
      fsplit_wp (ev_collect_slice_wp hF hCol hs0 hv0 hval0 hval_nl0 hhi0 hscap_ge
        hpl_toNat hnl_toNat rfl
        (fun cv2 pl nl np nn h2 vs2 m2 hcv2_eq hpl_eq hnl_eq huse_bounds hbhi0
            hs2 hal20 hcv20 hsc20 hhi2' hnp_post2 hnn_post2 =>
          ev_post_collect_wp hF hRem hDec hPush hDeact hNeed hWU hWC hFGD hGP hAsn hDef hCom
            hs2 hal20 hcv20 hsc20 hscap_ge huse_bounds hbhi0 hhi2' hv0 hcv2_eq hpl_eq hnl_eq
            hnp_post2 hnn_post2 hQ))))

/-- Canonical `Spec.Eliminate.eliminateVariableSpec` soundness theorem for
`kissat_eliminate_variable`. -/
public theorem kissat_eliminate_variable_wp {Γ : Env}
    (hCol : Γ.Has "kissat_bve_collect_occurrences" bveCollectOccurrencesSpec)
    (hRem : Γ.Has "kissat_remove_binary_watch" removeBinaryWatchSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec)
    (hDeact : Γ.Has "kissat_deactivate_variable" Spec.Backtrack.kissatDeactivateVariableSpec)
    (hNeed : Γ.Has "kissat_bve_extend_need" bveExtendNeedSpec)
    (hWU : Γ.Has "kissat_bve_weaken_unit" bveWeakenUnitSpec)
    (hWC : Γ.Has "kissat_bve_weaken_clauses" bveWeakenClausesSpec)
    (hFGD : Γ.Has "kissat_find_gates_dir" findGatesDirSpec)
    (hGP : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" Spec.Backtrack.assignAtLevelSpec)
    (hDef : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hCom : Γ.Has "kissat_bve_commit_resolvents" bveCommitResolventsSpec) :
    ∀ a m Q X, eliminateVariableSpec a m Q X →
      Func.wp Γ kissat_eliminate_variable_body a m Q X := by
  intro a m Q X hspec
  refine kissat_eliminate_variable_wp_framed elimEmpFrame_ok
    hCol
    hRem
    (decClauseCountSpecWith_emp_of_spec hDec)
    (elimHeapPushSpecWith_emp_of_spec hPush)
    (deactivateVariableSpecWith_emp_of_spec hDeact)
    hNeed
    (bveWeakenUnitSpecWith_emp_of_spec hWU)
    (bveWeakenClausesSpecWith_emp_of_spec hWC)
    (findGatesDirSpecWith_emp_of_spec hFGD)
    hGP
    (assignAtLevelSpecWith_emp_of_spec hAsn)
    hDef
    (bveCommitResolventsSpecWith_emp_of_spec hCom) a m Q X ?_
  rcases a with ⟨hp, v, ⟨⟩⟩
  rcases hspec with
    ⟨h0, F0, F_cur, vs0, R, hb0, hcap0, hlen0, hw0, hlm0, htmk0, hnd0, hl00, hd0, hv0,
     hval0, hhi0, hm0, hQ⟩
  refine ⟨h0, F0, F_cur, vs0, R, hb0, hcap0, hlen0, hw0, hlm0, htmk0, hnd0, hl00, hd0, hv0,
    hval0, hhi0, ?_, fun r h' vs' m' hfr hb hl hw hlm htmk hnd hhi hrefs hr huns hgu23 hm' =>
      hQ r h' vs' m' hfr hb hl hw hlm htmk hnd hhi hrefs hr huns hgu23 ?_⟩
  · simpa only [elimEmpFrame, sep_emp] using hm0
  · simpa only [elimEmpFrame, sep_emp] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
