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
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarResLoops
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas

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
open LeanQbe.T.Examples.Kissat.Proofs.Dense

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

private abbrev evPureWeakenExpr (p : Tup Val [i64, i32]) (pl nl neg_off np nn : BitVec 32)
    (ext_ok : Bool) (Jnonpure : Cont []) : Expr Val Cont [i64] :=
  Expr.jnz (Arg.var ext_ok) (Expr.group (fun _Js => Blocks.cons (fun (_p_37 : Tup Val []) =>
    Expr.group (fun _Js => Blocks.cons (fun (_p_38 : Tup Val []) => Expr.let_ (Op.mk (OpCode.add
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
    ())) Blocks.nil) fun Js_2 => Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl) (Arg.var
    np, Arg.imm 0, ())) fun p => Expr.jnz (Arg.var p.fst) (Expr.jump Js_2.fst ()) (Expr.let_
    (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool rfl) (Arg.var nn, Arg.imm 0, ())) fun p => Expr.jnz
    (Arg.var p.fst) (Expr.jump Js_2.fst ()) (Expr.jump Jnonpure ()))) (Expr.jump Jnonpure ())

private theorem ev_pure_weaken_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {v pl nl neg_off np nn : BitVec 32}
    {ext_ok : Bool} {h0 : FullHdr} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jnonpure : Cont []}
    (hWU : Γ.Has "kissat_bve_weaken_unit" (bveWeakenUnitSpecWith F))
    (hDeact : Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith F))
    (hs2 : ElimVarInv F F0 F_cur hp h0 vs0 R h0 vs2 m2)
    (hv0 : v.toNat < h0.cur_vars.toNat)
    (hpl_lt : pl.toNat < 2 * h0.cur_vars.toNat) (hnl_lt : nl.toNat < 2 * h0.cur_vars.toNat)
    (hnp_bd : np.toNat ≤ h0.scratch_cap.toNat)
    (hnn_bd : neg_off.toNat + nn.toNat ≤ h0.scratch_cap.toNat)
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
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hJnp : Jnonpure () m2) :
    wp Γ Q X (evPureWeakenExpr (hp, v, ()) pl nl neg_off np nn ext_ok Jnonpure) m2 := by
  dsimp only [evPureWeakenExpr]
  cases ext_ok with
  | false => sym => fsteps_nogrp
  | true =>
    sym =>
     fsteps_nogrp
     ftactic =>
      refine wp_join_state (ts := []) (α := Unit) (fun _ => ()) (fun _ m' => m' = m2) ?_ ?_
      · rintro _ ⟨⟩ m' hm'
        subst m'; rw [Blocks.get_here]
        refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
          (fun (hO, vsO) mO => ElimVarInv F F0 F_cur hp h0 vs0 R hO vsO mO) ?_ ?_
        · rintro _ ⟨hO, vsO⟩ mO hsO
          rw [Blocks.get_here]
          have hmO4 := ev_sep_lr4.mpr hsO.mem
          sym =>
           fsteps_nogrp
           ftactic =>
            rename_i mFin hmFin
            exact elimVar_finish hQ (ev_set_oom hF hsO hmFin) 2#64 (Or.inr (Or.inl rfl))
              (fun h => by cases h)
        · intro _ hJoom
          let MidInv : (FullHdr × ArrVals) → Mem 64 → Prop :=
            fun (hM, vsM) mM =>
              ElimVarInv F F0 F_cur hp h0 vs0 R hM vsM mM ∧
              vsM.scratch_buf = vs2.scratch_buf ∧
              arenaClauseRefs vsM.arena hM.arena_len.toNat =
                arenaClauseRefs vs2.arena h0.arena_len.toNat ∧
              hM.cur_vars = h0.cur_vars ∧ hM.scratch_cap = h0.scratch_cap
          refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ()) MidInv ?_ ?_
          · rintro _ ⟨hM, vsM⟩ mM ⟨hsM, hscrM, hrefM, hcvM, hscM⟩
            rw [Blocks.get_here]
            refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
              (fun (hW, vsW) mW => ElimVarInv F F0 F_cur hp h0 vs0 R hW vsW mW) ?_ ?_
            · rintro _ ⟨hW, vsW⟩ mW hsW
              rw [Blocks.get_here]
              refine elimVar_call_deactivate hDeact hsW (by rw [hsW.frame.cur_vars]; exact hv0) ?_
              intro hD vsD mD hsD _ _ _
              have hmD4 := ev_sep_lr4.mpr hsD.mem
              sym =>
               fsteps_nogrp
               ftactic =>
                rename_i mFin hmFin
                exact elimVar_finish hQ (ev_set_bve_cnt hF hsD hmFin) 1#64 (Or.inl rfl)
                  (fun h => by cases h)
            · intro _ hJdeact
              sym =>
               fsteps_nogrp
               · ftactic =>
                  refine elimVar_call_weaken_unit hWU hsM (by rw [hcvM]; exact hnl_lt)
                    (by rw [hscM]; exact hnn_bd) (fun j hj => by
                      rw [hcvM, hscrM]
                      exact bveWeakItemOk_congr_refs (hneg j hj) hrefM) ?_
                  intro ok hN vsN mN hsN _ _ _ _
                  cases ok with
                  | true => sym => fsteps_nogrp; ftactic => exact hJdeact (hN, vsN) mN hsN
                  | false => sym => fsteps_nogrp; ftactic => exact hJoom (hN, vsN) mN hsN
               · ftactic => exact hJdeact (hM, vsM) mM hsM
          · intro _ hJmid
            sym =>
             fsteps_nogrp
             · ftactic =>
                refine elimVar_call_weaken_unit hWU hs2 hpl_lt
                  (by change 0 + np.toNat ≤ h0.scratch_cap.toNat; omega) (fun i hi => by
                    change BveWeakItemOk _ _ _ (vs2.scratch_buf[0 + i]?.getD 0#32)
                    rw [Nat.zero_add]; exact hpos i hi) ?_
                intro ok hP vsP mP hsP hscrP hrefP hcvP hscP
                cases ok with
                | true =>
                  sym =>
                   fsteps_nogrp
                   ftactic => exact hJmid (hP, vsP) mP ⟨hsP, hscrP, hrefP, hcvP, hscP⟩
                | false => sym => fsteps_nogrp; ftactic => exact hJoom (hP, vsP) mP hsP
             · ftactic => exact hJmid (h0, vs2) m2 ⟨hs2, rfl, rfl, rfl, rfl⟩
      · intro _ hJdo
        sym =>
         fsteps_nogrp
         · ftactic => exact hJdo () m2 rfl
         · ftactic => exact hJdo () m2 rfl

private abbrev evGatesAndResExpr (p : Tup Val [i64, i32]) (ld scr vals tmp wvec : BitVec 64)
    (pl neg_off pos_mask neg_mask gf_idx rg_idx np nn : BitVec 32)
    (r_off cv2 lim_cls : BitVec 64) (use_m8 ext_ok : Bool)
    (Jtail : Cont [i64, i64, i64, .bool]) : Expr Val Cont [i64] :=
  Expr.jnz (Arg.var ext_ok)
    (Expr.group (fun _Js_2 => Blocks.cons (fun (_p_43 : Tup Val []) =>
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
          evResLoopsExpr p ld scr vals tmp wvec ld_13 neg_off pos_mask neg_mask np nn r_off cv2
            lim_cls ext_ok p_55.fst p_59.fst Jtail))) Blocks.nil) fun Js =>
      Expr.jnz (Arg.var use_m8)
        (Expr.call (as := [i64, i32, i32, i32]) (bs := []) "kissat_find_gates"
          (Arg.var p.fst, Arg.var p.snd.fst, Arg.var np, Arg.var nn, ()) fun _p =>
          Expr.jump Js.fst ())
        (Expr.call (as := [i64, i32, i32, i32]) (bs := []) "kissat_find_gates_fallback"
          (Arg.var p.fst, Arg.var p.snd.fst, Arg.var np, Arg.var nn, ()) fun _p =>
          Expr.jump Js.fst ()))
    (Expr.jump Jtail (Arg.var r_off, Arg.imm 0, Arg.imm 0, Arg.var ext_ok, ()))

private theorem ev_gates_and_res_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp lim_cls : BitVec 64} {v pl np nn : BitVec 32}
    {use_m8 ext_ok : Bool} {h0 : FullHdr} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jtail : Cont [i64, i64, i64, .bool]}
    (hFG : Γ.Has "kissat_find_gates" (findGatesSpecWith F))
    (hFGF : Γ.Has "kissat_find_gates_fallback" (findGatesFallbackSpecWith F))
    (hGP : Γ.Has "kissat_generate_resolvent_pair" generateResolventPairSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hs2 : ElimVarInv F F0 F_cur hp h0 vs0 R h0 vs2 m2)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat)
    (huse_bounds : if use_m8 then 16384 ≤ h0.scratch_cap.toNat else True)
    (hv0 : v.toNat < h0.cur_vars.toNat) (hpl_lt : pl.toNat < 2 * h0.cur_vars.toNat)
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
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hJtail : ∀ (rp r_cnt w_est : BitVec 64) (fit : Bool) (hT : FullHdr) (vsT : ArrVals)
      (mT : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R hT vsT mT →
      vsT.arena = vs2.arena → hT.arena_len = h0.arena_len →
      hT.cur_vars = h0.cur_vars → hT.scratch_cap = h0.scratch_cap →
      (∀ i < np.toNat, vsT.scratch_buf[i]? = vs2.scratch_buf[i]?) →
      (∀ j < nn.toNat,
        vsT.scratch_buf[(if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat + j]? =
          vs2.scratch_buf[(if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat + j]?) →
      (if use_m8 then (4192#32 : BitVec 32).setWidth 64 else 1088#64).toNat ≤ rp.toNat →
      rp.toNat ≤ h0.scratch_cap.toNat →
      ResBufOk F_cur h0.cur_vars.toNat vsT.scratch_buf rp.toNat
        (if use_m8 then (4192#32 : BitVec 32).setWidth 64 else 1088#64).toNat →
      Jtail (rp, r_cnt, w_est, fit, ()) mT) :
    wp Γ Q X (evGatesAndResExpr (hp, v, ()) h0.scratch_cap h0.scratch_buf h0.values h0.tmp_lits
      h0.watch_vec pl (if use_m8 then 2001#32 else 512#32)
      (if use_m8 then 4002#32 else 1024#32) (if use_m8 then 4066#32 else 1040#32)
      (if use_m8 then 4130#32 else 1056#32) (if use_m8 then 4131#32 else 1057#32) np nn
      (if use_m8 then (4192#32).setWidth 64 else 1088#64) (h0.cur_vars <<< (1 : Nat))
      lim_cls use_m8 ext_ok Jtail) m2 := by
  dsimp only [evGatesAndResExpr]
  let neg_off : BitVec 32 := if use_m8 then 2001#32 else 512#32
  let r_off : BitVec 64 := if use_m8 then (4192#32).setWidth 64 else 1088#64
  cases ext_ok with
  | false =>
    sym =>
     fsteps_nogrp
     ftactic =>
      have hr_off_le : r_off.toNat ≤ h0.scratch_cap.toNat := by
        cases hm8 : use_m8 <;> simp_all [r_off] <;> omega
      exact hJtail r_off 0#64 0#64 false h0 vs2 m2 hs2 rfl rfl rfl rfl (fun _ _ => rfl)
        (fun _ _ => rfl) (Nat.le_refl _) hr_off_le .nil
  | true =>
    sym =>
     fsteps_nogrp
     ftactic =>
      let GInv : (FullHdr × ArrVals) → Mem 64 → Prop :=
        fun (hG, vsG) mG =>
          ElimVarInv F F0 F_cur hp h0 vs0 R hG vsG mG ∧
          vsG.arena = vs2.arena ∧ hG.arena_len = h0.arena_len ∧
          hG.cur_vars = h0.cur_vars ∧ hG.scratch_cap = h0.scratch_cap ∧
          (∀ i < np.toNat, vsG.scratch_buf[i]? = vs2.scratch_buf[i]?) ∧
          (∀ j < nn.toNat,
            vsG.scratch_buf[neg_off.toNat + j]? = vs2.scratch_buf[neg_off.toNat + j]?)
      refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ()) GInv ?_ ?_
      · rintro _ ⟨hG, vsG⟩ mG ⟨hsG, harG, halG, hcvG, hscG, hpsG, hnsG⟩
        rw [Blocks.get_here]
        have hmG_4 := ev_sep_lr4.mpr hsG.mem
        sym =>
         fsteps_nogrp
         · ftactic =>
            exact elimVar_finish hQ hsG 20#64 (Or.inr (Or.inr rfl))
              (fun _ => elimVar_unsat_of_inc hsG (by assumption))
         · ftactic =>
            have hmG_v := elimVar_carve_val hsG
            have hvpG : hG.values = h0.values := congrArg FullHdrCfg.values hsG.frame.cfg
            rw [hvpG] at hmG_v
            have hvlG : vsG.values.length = 2 * hG.max_vars.toNat := hsG.lens .values (by decide)
            have hmvG := hsG.bounds.max_vars_lt
            have hcvG_le := hsG.bounds.cur_vars_le
            clear hmG_4
            sym =>
             fsteps_nogrp
             · ftactic =>
                exact elimVar_finish hQ hsG 1#64 (Or.inl rfl) (fun h => by cases h)
             · ftactic =>
                have hmG_s := elimVar_carve_scr hsG
                have hspG : hG.scratch_buf = h0.scratch_buf :=
                  congrArg FullHdrCfg.scratch_buf hsG.frame.cfg
                rw [hspG] at hmG_s
                have hslG : vsG.scratch_buf.length = hG.scratch_cap.toNat :=
                  hsG.lens .scratch_buf (by decide)
                have hscG_lt := hsG.cap.scratch_cap_lt
                have hgf_lt : (if use_m8 then (4130#32 : BitVec 32) else 1056#32).toNat <
                    h0.scratch_cap.toNat := by cases hm8 : use_m8 <;> simp_all <;> omega
                have hrg_lt : (if use_m8 then (4131#32 : BitVec 32) else 1057#32).toNat <
                    h0.scratch_cap.toNat := by cases hm8 : use_m8 <;> simp_all <;> omega
                clear hmG_v
                sym =>
                 fsteps_nogrp
                 ftactic =>
                  exact elimVar_res_loops_wp hF hGP hAsn hsG hv0 harG halG hcvG hscG hnp_le hnn_le
                    (by cases hm8 : use_m8 <;> simp_all <;> omega)
                    (by cases hm8 : use_m8 <;> simp_all <;> omega)
                    (by cases hm8 : use_m8 <;> simp_all [neg_off] <;> omega)
                    (by cases hm8 : use_m8 <;> simp_all <;> omega)
                    hpos2 hneg2 hpsG hnsG hQ hJtail
      · intro _ hJg
        cases hm8 : use_m8 with
        | true =>
          sym =>
           fsteps_nogrp
           ftactic =>
            have hm8_cap : m8MinCap ≤ h0.scratch_cap.toNat := by
              simp only [m8MinCap, hm8, ↓reduceIte] at huse_bounds ⊢; exact huse_bounds
            refine elimVar_call_find_gates hFG hs2 hm8_cap hv0
              (by simpa [m8NegOff, hm8] using hnp_le) (by simpa [m8NegOff, hm8] using hnn_le)
              hpos2 (by simpa [m8NegOff, hm8] using hneg2) ?_
            intro hG vsG mG hsG harG halG hcvG hscG hpsG hnsG
            exact hJg (hG, vsG) mG
              ⟨hsG, harG, halG, hcvG, hscG, hpsG, by simpa [m8NegOff, neg_off, hm8] using hnsG⟩
        | false =>
          sym =>
           fsteps_nogrp
           ftactic =>
            refine elimVar_call_find_gates_fallback hFGF hs2
              (by unfold m7MinCap; omega) hv0
              (by simpa [m7NegOff, hm8] using hnp_le) (by simpa [m7NegOff, hm8] using hnn_le)
              hpos2 (by simpa [m7NegOff, hm8] using hneg2) ?_
            intro hG vsG mG hsG harG halG hcvG hscG hpsG hnsG
            exact hJg (hG, vsG) mG
              ⟨hsG, harG, halG, hcvG, hscG, hpsG, by simpa [m7NegOff, neg_off, hm8] using hnsG⟩

/-- Framing-parametric WP soundness theorem for `kissat_eliminate_variable`. -/
public theorem kissat_eliminate_variable_wp_framed {Γ : Env} {F : ElimExtraFrame}
    (hF : ElimFrameOk F)
    (hCol : Γ.Has "kissat_bve_collect_occurrences" bveCollectOccurrencesSpec)
    (hRem : Γ.Has "kissat_remove_binary_watch" (removeBinaryWatchSpecWith F))
    (hDeact : Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith F))
    (hNeed : Γ.Has "kissat_bve_extend_need" bveExtendNeedSpec)
    (hWU : Γ.Has "kissat_bve_weaken_unit" (bveWeakenUnitSpecWith F))
    (hWC : Γ.Has "kissat_bve_weaken_clauses" (bveWeakenClausesSpecWith F))
    (hFG : Γ.Has "kissat_find_gates" (findGatesSpecWith F))
    (hFGF : Γ.Has "kissat_find_gates_fallback" (findGatesFallbackSpecWith F))
    (hGP : Γ.Has "kissat_generate_resolvent_pair" generateResolventPairSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hDef : Γ.Has "kissat_defrag_vectors" (defragVectorsSpecWith F))
    (hCom : Γ.Has "kissat_bve_commit_resolvents" (bveCommitResolventsSpecWith F))
    (hFl : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWith F)) :
    ∀ a m Q X, eliminateVariableSpecWith F a m Q X →
      Func.wp Γ kissat_eliminate_variable_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, vs0, R, hb0, hcap0, hlen0, hw0, hlm0, htmk0, hnd0, hl00, hd0, hv0, hm0, hQ⟩
  have hs0 : ElimVarInv F F0 F_cur hp h0 vs0 R h0 vs0 m :=
    ⟨ElimVarFrame.refl hcap0.extend_len_le hcap0.tmp_len_le hl00,
     hb0, hcap0, hlen0, hw0, hlm0, htmk0, hnd0, fun _ h => h, hd0, hm0⟩
  have hmv0 : h0.max_vars.toNat < 2 * dimacsBound := hb0.max_vars_lt
  have hcv0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hb0.cur_vars_le
  have hpl_toNat : (v <<< (1 : Nat)).toNat = 2 * v.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by unfold dimacsBound at hmv0; omega)]
    omega
  have hnl_toNat : ((v <<< (1 : Nat)) ||| (1 : BitVec 32)).toNat = 2 * v.toNat + 1 := by
    rw [BitVec.toNat_or, hpl_toNat, show (1 : BitVec 32).toNat = 1 from rfl]
    exact ev_two_mul_or_one v.toNat
  unfold Func.wp kissat_eliminate_variable_body
  dsimp only [vals, Arg.val]
  sym =>
   fsteps_nogrp
   · ftactic =>
      exact elimVar_finish hQ hs0 1#64 (Or.inl rfl) (fun h => by cases h)
   · ftactic =>
      have hscap_ge : 2048 ≤ h0.scratch_cap.toNat := by
        have hlt : ¬ h0.scratch_cap.toNat < (2048 : BitVec 64).toNat := by assumption
        change ¬ h0.scratch_cap.toNat < 2048 at hlt; omega
      let use_m8 := BitVec.ule 16384#64 h0.scratch_cap
      refine wp_ternary_u32 use_m8 2001#32 512#32 _ ?_
      refine wp_ternary_u32 use_m8 2001#32 512#32 _ ?_
      refine wp_ternary_u32 use_m8 4002#32 1024#32 _ ?_
      refine wp_ternary_u32 use_m8 4066#32 1040#32 _ ?_
      refine wp_ternary_u32 use_m8 4130#32 1056#32 _ ?_
      refine wp_ternary_u32 use_m8 4131#32 1057#32 _ ?_
      refine wp_ternary_u64_zext use_m8 4192#32 1088#64 _ ?_
      dsimp only
      sym =>
       fsteps_nogrp
       ftactic =>
        have huse_bounds :
            (if use_m8 then 16384 ≤ h0.scratch_cap.toNat else True) := by
          by_cases hm8 : use_m8 = true
          · simp only [hm8, ↓reduceIte]
            have : (16384#64 : BitVec 64).toNat ≤ h0.scratch_cap.toNat := by
              simpa [use_m8, BitVec.ule] using hm8
            simpa using this
          · simp [hm8]
        refine elimVar_call_collect hCol hs0 (out_off := 0) (by dsimp only; rw [hpl_toNat]; omega)
          (by simp) (by cases hm8 : use_m8 <;> simp_all <;> omega) ?_
        intro np vs1 m1 hs1 _ hnp_post har1
        sym =>
         fsteps_nogrp
         ftactic =>
          have hneg_ptr :
              h0.scratch_buf +
                (if use_m8 then (2001#32 : BitVec 32) else 512#32).setWidth 64 * 4#64 =
              h0.scratch_buf +
                BitVec.ofNat 64 (4 * (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat) :=
            congrArg (h0.scratch_buf + ·) (by cases use_m8 <;> decide)
          refine elimVar_call_collect hCol hs1
            (out_off := (if use_m8 then (2001#32 : BitVec 32) else 512#32).toNat)
            (by dsimp only; rw [hnl_toNat]; omega) hneg_ptr
            (by cases hm8 : use_m8 <;> simp_all <;> omega) ?_
          intro nn vs2 m2 hs2 hpres2 hnn_post har2
          let neg_off : BitVec 32 := if use_m8 then 2001#32 else 512#32
          let r_off : BitVec 64 := if use_m8 then (4192#32).setWidth 64 else 1088#64
          refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
            (fun _ m' => m' = m2) ?_ ?_
          · rintro _ ⟨⟩ m' hm'
            subst m'
            rw [Blocks.get_here]; dsimp only
            exact elimVar_pure_fast_wp hF hRem hDeact hs2 hv0
              (by rw [hpl_toNat]; omega) (by rw [hnl_toNat]; omega) hQ
          · intro _ hJpure
            refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
              (fun _ m' => m' = m2) ?_ ?_
            · rintro _ ⟨⟩ m' hm'
              subst m'
              rw [Blocks.get_here]; dsimp only
              refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
                (fun _ m' => m' = m2) ?_ ?_
              · rintro _ ⟨⟩ m' hm'
                subst m'
                rw [Blocks.get_here]
                sym =>
                 fsteps_nogrp
                 · ftactic =>
                    exact elimVar_finish hQ hs2 1#64 (Or.inl rfl) (fun h => by cases h)
                 · ftactic =>
                    exact elimVar_finish hQ hs2 1#64 (Or.inl rfl) (fun h => by cases h)
                 · ftactic =>
                    have hnp_ne : np ≠ 0xFFFFFFFF#32 := by assumption
                    have hnn_ne : nn ≠ 0xFFFFFFFF#32 := by assumption
                    have hnp_ok : np.toNat ≤ neg_off.toNat ∧
                        ∀ i < np.toNat,
                          BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
                            (2 * v.toNat) (vs2.scratch_buf[i]?.getD 0#32) := by
                      rcases hnp_post with hff | ⟨hle, hent⟩
                      · exact absurd hff hnp_ne
                      · refine ⟨hle, fun i hi => ?_⟩
                        have hp := hpres2 i (by cases hm8 : use_m8 <;> simp_all <;> omega)
                          (Or.inl (by omega))
                        have h1 := hent i hi
                        rw [Nat.zero_add] at h1
                        rw [hp, har2, har1]
                        simpa only [hpl_toNat] using h1
                    have hnn_ok : nn.toNat ≤ neg_off.toNat ∧
                        ∀ j < nn.toNat,
                          BveEntryOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs2.arena
                            (2 * v.toNat + 1) (vs2.scratch_buf[neg_off.toNat + j]?.getD 0#32) := by
                      rcases hnn_post with hff | ⟨hle, hent⟩
                      · exact absurd hff hnn_ne
                      · refine ⟨hle, fun j hj => ?_⟩
                        have h1 := hent j hj
                        rw [har2]
                        simpa only [hnl_toNat] using h1
                    have hnp_bd : np.toNat ≤ h0.scratch_cap.toNat := by
                      cases hm8 : use_m8 <;> simp_all [neg_off] <;> omega
                    have hnn_bd : neg_off.toNat + nn.toNat ≤ h0.scratch_cap.toNat := by
                      cases hm8 : use_m8 <;> simp_all [neg_off] <;> omega
                    refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
                      (fun _ m' => m' = m2) ?_ ?_
                    · rintro _ ⟨⟩ m' hm'
                      subst m'
                      rw [Blocks.get_here]
                      refine wp_join_state (ts := [i64]) (α := BitVec 64) (fun x => (x, ()))
                        (fun _ m' => m' = m2) ?_ ?_
                      · rintro _ ext_p m' hm'
                        subst m'
                        rw [Blocks.get_here]
                        refine wp_join_state (ts := [i64]) (α := BitVec 64) (fun x => (x, ()))
                          (fun _ m' => m' = m2) ?_ ?_
                        · rintro _ ext_n m' hm'
                          subst m'
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                           fsteps_nogrp
                           ftactic =>
                            refine wp_join_state (ts := [i64]) (α := BitVec 64) (fun x => (x, ()))
                              (fun _ m' => m' = m2) ?_ ?_
                            · rintro _ ext_need m' hm'
                              subst m'
                              rw [Blocks.get_here]
                              have hm2_4 := ev_sep_lr4.mpr hs2.mem
                              sym =>
                               fsteps_nogrp
                               ftactic =>
                                refine wp_join_state (ts := [.bool]) (α := Bool) (fun x => (x, ()))
                                  (fun _ m' => m' = m2) ?_ ?_
                                · rintro _ ext_ok m' hm'
                                  subst m'
                                  rw [Blocks.get_here]
                                  refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
                                    (fun _ m' => m' = m2) ?_ ?_
                                  · rintro _ ⟨⟩ m' hm'
                                    subst m'
                                    rw [Blocks.get_here]
                                    have hm2_4b := ev_sep_lr4.mpr hs2.mem
                                    sym =>
                                     fsteps_nogrp
                                     ftactic =>
                                      let PreTailInv : (BitVec 64 × BitVec 64 × BitVec 64 × Bool ×
                                          FullHdr × ArrVals) → Mem 64 → Prop :=
                                        fun (rp, r_cnt, w_est, fit, hT, vsT) mT =>
                                          ElimVarInv F F0 F_cur hp h0 vs0 R hT vsT mT ∧
                                          vsT.arena = vs2.arena ∧
                                          hT.arena_len = h0.arena_len ∧
                                          hT.cur_vars = h0.cur_vars ∧
                                          hT.scratch_cap = h0.scratch_cap ∧
                                          (∀ i < np.toNat,
                                            vsT.scratch_buf[i]? = vs2.scratch_buf[i]?) ∧
                                          (∀ j < nn.toNat,
                                            vsT.scratch_buf[neg_off.toNat + j]? =
                                              vs2.scratch_buf[neg_off.toNat + j]?) ∧
                                          r_off.toNat ≤ rp.toNat ∧
                                          rp.toNat ≤ h0.scratch_cap.toNat ∧
                                          ResBufOk F_cur h0.cur_vars.toNat vsT.scratch_buf
                                            rp.toNat r_off.toNat
                                      refine wp_join_state (ts := [i64, i64, i64, .bool])
                                        (α := BitVec 64 × BitVec 64 × BitVec 64 × Bool ×
                                          FullHdr × ArrVals)
                                        (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
                                        PreTailInv ?_ ?_
                                      · rintro _ ⟨rp, r_cnt, w_est, fit, hT, vsT⟩ mT
                                          ⟨hsT, harT, halT, hcvT, hscT, hpsT, hnsT,
                                           hr_lo, hr_hi, hresT⟩
                                        rw [Blocks.get_here]; dsimp only
                                        refine elimVar_tail_wp hF hDef hWC hWU hDeact hCom hFl hsT
                                          hv0 (by rw [hpl_toNat]; omega)
                                          (by rw [hnl_toNat]; omega)
                                          (by rw [hscT]; exact hnp_bd)
                                          (by rw [hscT]; exact hnn_bd)
                                          (fun i hi => by
                                            rw [hcvT, halT, harT, hpsT i hi]
                                            exact bveWeakItemOk_of_entry (hnp_ok.2 i hi))
                                          (fun j hj => by
                                            rw [hcvT, halT, harT, hnsT j hj]
                                            exact bveWeakItemOk_of_entry (hnn_ok.2 j hj))
                                          hr_lo (by rw [hscT]; exact hr_hi)
                                          (by rw [hcvT]; exact hresT) hQ
                                      · intro _ hJtail
                                        refine ev_gates_and_res_wp hF hFG hFGF hGP hAsn hs2
                                          hscap_ge huse_bounds hv0 (by rw [hpl_toNat]; omega)
                                          hnp_ok.1 hnn_ok.1 hnp_ok.2 hnn_ok.2 hQ ?_
                                        intro rp r_cnt w_est fit hT vsT mT hsT harT halT hcvT hscT
                                          hpsT hnsT hr_lo hr_hi hresT
                                        exact hJtail (rp, r_cnt, w_est, fit, hT, vsT) mT
                                          ⟨hsT, harT, halT, hcvT, hscT, hpsT, hnsT, hr_lo, hr_hi,
                                           hresT⟩
                                  · intro _ hJnonpure
                                    exact ev_pure_weaken_wp hF hWU hDeact hs2 hv0
                                      (by rw [hpl_toNat]; omega) (by rw [hnl_toNat]; omega)
                                      hnp_bd hnn_bd
                                      (fun i hi => bveWeakItemOk_of_entry (hnp_ok.2 i hi))
                                      (fun j hj => bveWeakItemOk_of_entry (hnn_ok.2 j hj))
                                      hQ (hJnonpure () m2 rfl)
                                · intro _ hJek
                                  sym =>
                                   fsteps_nogrp
                                   · ftactic => exact rfl
                                   · ftactic => exact rfl
                                   · ftactic => exact rfl
                            · intro _ hJen
                              refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
                                (fun _ m' => m' = m2) ?_ ?_
                              · rintro _ ⟨⟩ m' hm'
                                subst m'; rw [Blocks.get_here]
                                refine wp_join_state (ts := [i64]) (α := BitVec 64)
                                  (fun x => (x, ())) (fun _ m' => m' = m2) ?_ ?_
                                · rintro _ x m' hm'
                                  subst m'; rw [Blocks.get_here]; exact hJen x m2 rfl
                                · intro _ hJen2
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
                                    · rintro _ x m' hm'
                                      subst m'; rw [Blocks.get_here]
                                      sym =>
                                       fsteps_nogrp
                                       ftactic => exact rfl
                                    · intro _ hJen3
                                      sym =>
                                       fsteps_nogrp
                                       · ftactic => exact rfl
                                       · ftactic => exact rfl
                        · intro _ hJxn
                          sym =>
                           fsteps_nogrp
                           · ftactic =>
                              refine elimVar_call_extend_need hNeed hs2 hnn_bd
                                (fun j hj => bveWeakItemOk_of_entry (hnn_ok.2 j hj)) ?_
                              intro r
                              exact hJxn r m2 rfl
                           · ftactic => exact rfl
                      · intro _ hJxp
                        sym =>
                         fsteps_nogrp
                         · ftactic =>
                            refine elimVar_call_extend_need hNeed hs2
                              (by change 0 + np.toNat ≤ h0.scratch_cap.toNat; omega)
                              (fun i hi => by
                                change BveWeakItemOk _ _ _ (vs2.scratch_buf[0 + i]?.getD 0#32)
                                rw [Nat.zero_add]; exact bveWeakItemOk_of_entry (hnp_ok.2 i hi)) ?_
                            intro r
                            exact hJxp r m2 rfl
                         · ftactic => exact rfl
                    · intro _ hJ2k
                      sym =>
                       fsteps_nogrp
                       · ftactic =>
                          exact elimVar_finish hQ hs2 1#64 (Or.inl rfl) (fun h => by cases h)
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

/-- Canonical `Spec.Eliminate.eliminateVariableSpec` soundness theorem for
`kissat_eliminate_variable`. -/
public theorem kissat_eliminate_variable_wp {Γ : Env}
    (hCol : Γ.Has "kissat_bve_collect_occurrences" bveCollectOccurrencesSpec)
    (hRem : Γ.Has "kissat_remove_binary_watch" removeBinaryWatchSpec)
    (hDeact : Γ.Has "kissat_deactivate_variable" Spec.Internal.kissatDeactivateVariableSpec)
    (hNeed : Γ.Has "kissat_bve_extend_need" bveExtendNeedSpec)
    (hWU : Γ.Has "kissat_bve_weaken_unit" bveWeakenUnitSpec)
    (hWC : Γ.Has "kissat_bve_weaken_clauses" bveWeakenClausesSpec)
    (hFG : Γ.Has "kissat_find_gates" findGatesSpec)
    (hFGF : Γ.Has "kissat_find_gates_fallback" findGatesFallbackSpec)
    (hGP : Γ.Has "kissat_generate_resolvent_pair" generateResolventPairSpec)
    (hAsn : Γ.Has "kissat_assign_at_level" Spec.Backtrack.assignAtLevelSpec)
    (hDef : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hCom : Γ.Has "kissat_bve_commit_resolvents" bveCommitResolventsSpec)
    (hFl : Γ.Has "kissat_dense_flush_units" denseFlushUnitsSpec) :
    ∀ a m Q X, eliminateVariableSpec a m Q X →
      Func.wp Γ kissat_eliminate_variable_body a m Q X := by
  intro a m Q X hspec
  refine kissat_eliminate_variable_wp_framed elimEmpFrame_ok
    hCol
    hRem
    (deactivateVariableSpecWith_emp_of_spec hDeact)
    hNeed
    (bveWeakenUnitSpecWith_emp_of_spec hWU)
    (bveWeakenClausesSpecWith_emp_of_spec hWC)
    (findGatesSpecWith_emp_of_spec hFG)
    (findGatesFallbackSpecWith_emp_of_spec hFGF)
    hGP
    (assignAtLevelSpecWith_emp_of_spec hAsn)
    hDef
    (bveCommitResolventsSpecWith_emp_of_spec hCom)
    (denseFlushUnitsSpecWith_emp_of_spec hFl) a m Q X ?_
  rcases a with ⟨hp, v, ⟨⟩⟩
  rcases hspec with
    ⟨h0, F0, F_cur, vs0, R, hb0, hcap0, hlen0, hw0, hlm0, htmk0, hnd0, hl00, hd0, hv0, hm0, hQ⟩
  refine ⟨h0, F0, F_cur, vs0, R, hb0, hcap0, hlen0, hw0, hlm0, htmk0, hnd0, hl00, hd0, hv0,
    ?_, fun r h' vs' m' hfr hb hl hw hlm htmk hnd hrefs hr huns hm' =>
      hQ r h' vs' m' hfr hb hl hw hlm htmk hnd hrefs hr huns ?_⟩
  · simpa only [elimEmpFrame, sep_emp] using hm0
  · simpa only [elimEmpFrame, sep_emp] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
