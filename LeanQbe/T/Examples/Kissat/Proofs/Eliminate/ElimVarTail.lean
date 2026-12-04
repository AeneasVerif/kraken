/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarResHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarPureFast
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas

/-!
# Tail Commit / Weaken / Defrag WP Proof for `kissat_eliminate_variable`
(`Proofs.Eliminate.ElimVarTail`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `public section`,
`set_option framecalc.check true`, `set_option framecalc.canonAddr true`.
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
open LeanQbe.T.Examples.Kissat.Proofs.Dense

public abbrev evTailExpr (p : Tup Val [i64, i32]) (acap wcap r_off : BitVec 64)
    (pl nl np nn neg_off : BitVec 32) (push_pos : Bool)
    (p_43 : Tup Val [i64, i64, i64, .bool]) : Expr Val Cont [i64] :=
  Expr.group (fun _Js => Blocks.cons (fun (p_44 : Tup Val [.bool]) => Expr.jnz (Arg.var p_44.fst)
    (Expr.group (fun _Js => Blocks.cons (fun (p_45 : Tup Val [.bool]) => Expr.jnz (Arg.var
    p_45.fst) (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_deactivate_variable" (Arg.var
    p.fst, Arg.var p.snd.fst, Arg.imm 2, ()) fun _p_46 => Expr.let_ (Op.mk (OpCode.add i64)
    (Arg.var p.fst, Arg.imm 1088, ())) fun p_47 => Expr.load i64 (Arg.var p_47.fst) fun ld =>
    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.imm 1, ())) fun p_48 => Expr.let_ (Op.mk
    (OpCode.add i64) (Arg.var p.fst, Arg.imm 1088, ())) fun p_49 => Expr.store (Arg.var p_48.fst)
    (Arg.var p_49.fst) (Expr.call (as := [i64, i64, i64]) (bs := [i64])
    "kissat_bve_commit_resolvents" (Arg.var p.fst, Arg.var r_off, Arg.var p_43.fst, ()) fun p_50
    => Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p_50.fst, Arg.imm 20, ()))
    fun p_51 => Expr.jnz (Arg.var p_51.fst) (Expr.ret (Arg.imm 20, ())) (Expr.let_ (Op.mk
    (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p_50.fst, Arg.imm 1, ())) fun p_52 => Expr.jnz
    (Arg.var p_52.fst) (Expr.call (as := [i64]) (bs := [.bool]) "kissat_dense_flush_units"
    (Arg.var p.fst, ()) fun p => Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.var p_50.fst, ()))
    (Expr.ret (Arg.imm 20, ()))) (Expr.ret (Arg.var p_50.fst, ()))))) (Expr.let_ (Op.mk
    (OpCode.add i64) (Arg.var p.fst, Arg.imm 760, ())) fun p => Expr.store (t := i64) (Arg.imm 1)
    (Arg.var p.fst) (Expr.ret (Arg.imm 2, ())))) Blocks.nil) fun Js => Expr.jnz (Arg.var push_pos)
    (Expr.group (fun _Js_2 => Blocks.cons (fun (p : Tup Val [.bool]) => Expr.jump Js.fst (Arg.var
    p.fst, ())) Blocks.nil) fun Js => Expr.call (as := [i64, i32, i32, i32]) (bs := [.bool])
    "kissat_bve_weaken_clauses" (Arg.var p.fst, Arg.var pl, Arg.imm 0, Arg.var np, ()) fun p_45 =>
    Expr.jnz (Arg.var p_45.fst) (Expr.call (as := [i64, i32, i32, i32]) (bs := [.bool])
    "kissat_bve_weaken_unit" (Arg.var p.fst, Arg.var nl, Arg.var neg_off, Arg.var nn, ()) fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, ())) (Expr.jump Js.fst (Arg.imm
    false, ()))) (Expr.jump Js.fst (Arg.imm false, ()))) (Expr.group (fun _Js_2 => Blocks.cons (fun
    (p : Tup Val [.bool]) => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.call
    (as := [i64, i32, i32, i32]) (bs := [.bool]) "kissat_bve_weaken_clauses" (Arg.var p.fst,
    Arg.var nl, Arg.var neg_off, Arg.var nn, ()) fun p_45 => Expr.jnz (Arg.var p_45.fst)
    (Expr.call (as := [i64, i32, i32, i32]) (bs := [.bool]) "kissat_bve_weaken_unit" (Arg.var
    p.fst, Arg.var pl, Arg.imm 0, Arg.var np, ()) fun p => Expr.jnz (Arg.var p.fst) (Expr.jump
    Js.fst (Arg.imm true, ())) (Expr.jump Js.fst (Arg.imm false, ()))) (Expr.jump Js.fst (Arg.imm
    false, ())))) (Expr.ret (Arg.imm 1, ()))) Blocks.nil) fun Js => Expr.jnz (Arg.var
    p_43.snd.snd.snd.fst) (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var p_43.fst, Arg.var r_off,
    ())) fun p_44 => Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_43.snd.fst, Arg.imm 2, ())) fun
    p_45 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_44.fst, Arg.var p_45.fst, ())) fun p_46
    => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_46.fst, Arg.imm 16, ())) fun p_47 => Expr.let_
    (Op.mk (OpCode.mul i64) (Arg.var p_43.snd.fst, Arg.imm 4, ())) fun p_48 => Expr.let_ (Op.mk
    (OpCode.add i64) (Arg.var p_43.snd.snd.fst, Arg.var p_48.fst, ())) fun p_49 => Expr.let_
    (Op.mk (OpCode.add i64) (Arg.var p_49.fst, Arg.imm 16, ())) fun p_50 => Expr.group (fun _Js_2
    => Blocks.cons (fun (p : Tup Val [.bool]) => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
    fun Js => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 48, ())) fun p_51 =>
    Expr.load i64 (Arg.var p_51.fst) fun ld => Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var acap,
    Arg.var ld, ())) fun p_52 => Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl) (Arg.var
    p_47.fst, Arg.var p_52.fst, ())) fun p_53 => Expr.jnz (Arg.var p_53.fst) (Expr.jump Js.fst
    (Arg.imm false, ())) (Expr.group (fun _Js_2 => Blocks.cons (fun (p : Tup Val [.bool]) =>
    Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.let_ (Op.mk (OpCode.add i64)
    (Arg.var p.fst, Arg.imm 56, ())) fun p_54 => Expr.load i64 (Arg.var p_54.fst) fun ld =>
    Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var wcap, Arg.var ld, ())) fun p_55 => Expr.let_ (Op.mk
    (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl) (Arg.var p_50.fst, Arg.var p_55.fst, ())) fun p_56 =>
    Expr.jnz (Arg.var p_56.fst) (Expr.group (fun _Js_2 => Blocks.cons (fun (_p_57 : Tup Val []) =>
    Expr.group (fun _Js_3 => Blocks.cons (fun (p : Tup Val [.bool]) => Expr.jump Js.fst (Arg.var
    p.fst, ())) Blocks.nil) fun Js => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm
    56, ())) fun p => Expr.load i64 (Arg.var p.fst) fun ld => Expr.let_ (Op.mk (OpCode.sub i64)
    (Arg.var wcap, Arg.var ld, ())) fun p => Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool
    rfl) (Arg.var p_50.fst, Arg.var p.fst, ())) fun p => Expr.jnz (Arg.var p.fst) (Expr.jump
    Js.fst (Arg.imm false, ())) (Expr.jump Js.fst (Arg.var p_43.snd.snd.snd.fst, ()))) Blocks.nil)
    fun Js => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 464, ())) fun p_57 =>
    Expr.load i64 (Arg.var p_57.fst) fun ld => Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool
    rfl) (Arg.var ld, Arg.imm 0, ())) fun p_58 => Expr.jnz (Arg.var p_58.fst) (Expr.call (as :=
    [i64]) (bs := []) "kissat_defrag_vectors" (Arg.var p.fst, ()) fun _p => Expr.jump Js.fst ())
    (Expr.jump Js.fst ())) (Expr.jump Js.fst (Arg.var p_43.snd.snd.snd.fst, ())))) (Expr.jump
    Js.fst (Arg.var p_43.snd.snd.snd.fst, ()))

public theorem bveWeakItemOk_of_entry {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {lit : Nat} {w : BitVec 32}
    (h : BveEntryOk F_cur cv al ar lit w) : BveWeakItemOk cv al ar w := by
  unfold BveEntryOk at h
  unfold BveWeakItemOk
  split at h <;> simp_all

public theorem bveWeakItemOk_congr_refs {cv al al' : Nat} {ar ar' : List (BitVec 32)}
    {w : BitVec 32} (h : BveWeakItemOk cv al ar w)
    (hrefs : arenaClauseRefs ar' al' = arenaClauseRefs ar al) :
    BveWeakItemOk cv al' ar' w := by
  unfold BveWeakItemOk at h ⊢
  split at h <;> simp_all

public theorem elimVar_tail_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp acap wcap r_off rp r_cnt w_est : BitVec 64}
    {v pl nl np nn neg_off : BitVec 32} {push_pos fit : Bool}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hDef : Γ.Has "kissat_defrag_vectors" (defragVectorsSpecWith F))
    (hWC : Γ.Has "kissat_bve_weaken_clauses" (bveWeakenClausesSpecWith F))
    (hWU : Γ.Has "kissat_bve_weaken_unit" (bveWeakenUnitSpecWith F))
    (hDeact : Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith F))
    (hCom : Γ.Has "kissat_bve_commit_resolvents" (bveCommitResolventsSpecWith F))
    (hFl : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hv0 : v.toNat < h0.cur_vars.toNat)
    (hpl_lt : pl.toNat < 2 * h0.cur_vars.toNat) (hnl_lt : nl.toNat < 2 * h0.cur_vars.toNat)
    (hnp_bd : np.toNat ≤ h.scratch_cap.toNat)
    (hnn_bd : neg_off.toNat + nn.toNat ≤ h.scratch_cap.toNat)
    (hpos : ∀ i < np.toNat,
      BveWeakItemOk h.cur_vars.toNat h.arena_len.toNat vs.arena (vs.scratch_buf[i]?.getD 0#32))
    (hneg : ∀ j < nn.toNat,
      BveWeakItemOk h.cur_vars.toNat h.arena_len.toNat vs.arena
        (vs.scratch_buf[neg_off.toNat + j]?.getD 0#32))
    (hr_lo : r_off.toNat ≤ rp.toNat) (hr_hi : rp.toNat ≤ h.scratch_cap.toNat)
    (hres : ResBufOk F_cur h.cur_vars.toNat vs.scratch_buf rp.toNat r_off.toNat)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (evTailExpr (hp, v, ()) acap wcap r_off pl nl np nn neg_off push_pos
      (rp, r_cnt, w_est, fit, ())) m := by
  dsimp only [evTailExpr]
  let FitInv : (Bool × FullHdr × ArrVals) → Mem 64 → Prop := fun (_, h1, vs1) m1 =>
    ElimVarInv F F0 F_cur hp h0 vs0 R h1 vs1 m1 ∧
    vs1.arena = vs.arena ∧ vs1.scratch_buf = vs.scratch_buf ∧
    h1.arena_len = h.arena_len ∧ h1.cur_vars = h.cur_vars ∧ h1.scratch_cap = h.scratch_cap
  refine wp_join_state (ts := [.bool]) (α := Bool × FullHdr × ArrVals)
    (fun s => (s.1, ())) FitInv ?_ ?_
  · rintro _ ⟨fit1, h1, vs1⟩ m1 ⟨hs1, har1, hscr1, hal1, hcv1, hsc1⟩
    rw [Blocks.get_here]; dsimp only
    cases fit1 with
    | false =>
      sym =>
       fsteps_nogrp
       ftactic => exact elimVar_finish hQ hs1 1#64 (Or.inl rfl) (fun h => by cases h)
    | true =>
      sym =>
       fsteps_nogrp
       ftactic =>
        let WokInv : (Bool × FullHdr × ArrVals) → Mem 64 → Prop := fun (_, h2, vs2) m2 =>
          ElimVarInv F F0 F_cur hp h0 vs0 R h2 vs2 m2 ∧
          vs2.scratch_buf = vs.scratch_buf ∧ h2.cur_vars = h.cur_vars ∧
          h2.scratch_cap = h.scratch_cap
        refine wp_join_state (ts := [.bool]) (α := Bool × FullHdr × ArrVals)
          (fun s => (s.1, ())) WokInv ?_ ?_
        · rintro _ ⟨wok, h2, vs2⟩ m2 ⟨hs2, hscr2, hcv2, hsc2⟩
          rw [Blocks.get_here]; dsimp only
          cases wok with
          | false =>
            have hm2_4 := ev_sep_lr4.mpr hs2.mem
            sym =>
             fsteps_nogrp
             ftactic =>
              rename_i mOom hmOom
              exact elimVar_finish hQ (ev_set_oom hF hs2 hmOom) 2#64 (Or.inr (Or.inl rfl))
                (fun h => by cases h)
          | true =>
            sym =>
             fsteps_nogrp
             ftactic =>
              refine elimVar_call_deactivate hDeact hs2
                (by rw [hs2.frame.cur_vars]; exact hv0) ?_
              intro h3 vs3 m3 hs3 hscr3 hcv3 hsc3
              have hm3_4 := ev_sep_lr4.mpr hs3.mem
              sym =>
               fsteps_nogrp
               ftactic =>
                rename_i mB hmB
                have hs3b := ev_set_bve_cnt hF hs3 hmB
                refine elimVar_call_commit hCom hs3b hr_lo
                  (by change rp.toNat ≤ h3.scratch_cap.toNat; rw [hsc3, hsc2]; exact hr_hi)
                  (by change ResBufOk F_cur h3.cur_vars.toNat vs3.scratch_buf rp.toNat r_off.toNat
                      rw [hcv3, hcv2, hscr3, hscr2]; exact hres) ?_
                intro cr h4 vs4 m4 hs4 hcr_dom hcr_uns
                sym =>
                 fsteps_nogrp
                 · ftactic =>
                    exact elimVar_finish hQ hs4 20#64 (Or.inr (Or.inr rfl))
                      (fun _ => hcr_uns (by assumption))
                 · ftactic =>
                    refine elimVar_call_flush hFl hs4 ?_
                    intro fl_ok h5 vs5 m5 hs5 hfl_uns
                    cases fl_ok with
                    | true =>
                      sym =>
                       fsteps_nogrp
                       ftactic => exact elimVar_finish hQ hs5 cr hcr_dom hcr_uns
                    | false =>
                      sym =>
                       fsteps_nogrp
                       ftactic =>
                        exact elimVar_finish hQ hs5 20#64 (Or.inr (Or.inr rfl))
                          (fun _ => hfl_uns rfl)
                 · ftactic => exact elimVar_finish hQ hs4 cr hcr_dom hcr_uns
        · intro _ hJwok
          have hpos1 : ∀ i < np.toNat,
              BveWeakItemOk h1.cur_vars.toNat h1.arena_len.toNat vs1.arena
                (vs1.scratch_buf[0 + i]?.getD 0#32) := fun i hi => by
            simpa only [Nat.zero_add, hcv1, hal1, har1, hscr1] using hpos i hi
          have hneg1 : ∀ j < nn.toNat,
              BveWeakItemOk h1.cur_vars.toNat h1.arena_len.toNat vs1.arena
                (vs1.scratch_buf[neg_off.toNat + j]?.getD 0#32) := fun j hj => by
            simpa only [hcv1, hal1, har1, hscr1] using hneg j hj
          cases push_pos with
          | true =>
            sym =>
             fsteps_nogrp
             ftactic =>
              refine wp_join_state (ts := [.bool]) (α := Bool × FullHdr × ArrVals)
                (fun s => (s.1, ())) WokInv ?_ ?_
              · rintro _ s m' hinv
                rw [Blocks.get_here]; dsimp only
                exact hJwok s m' hinv
              · intro _ hJpp
                refine elimVar_call_weaken_clauses hWC hs1
                  (by rw [hs1.frame.cur_vars]; exact hpl_lt)
                  (by change 0 + np.toNat ≤ h1.scratch_cap.toNat; rw [Nat.zero_add, hsc1]
                      exact hnp_bd)
                  hpos1 ?_
                intro w1 h2 vs2 m2 hs2 hscr2 hrefs2 hcv2 hsc2
                cases w1 with
                | false =>
                  sym =>
                   fsteps_nogrp
                   ftactic =>
                    exact hJpp (false, h2, vs2) m2 ⟨hs2, hscr2.trans hscr1, hcv2.trans hcv1,
                      hsc2.trans hsc1⟩
                | true =>
                  sym =>
                   fsteps_nogrp
                   ftactic =>
                    refine elimVar_call_weaken_unit hWU hs2
                      (by rw [hs2.frame.cur_vars]; exact hnl_lt)
                      (by rw [hsc2, hsc1]; exact hnn_bd)
                      (fun j hj => by
                        rw [hscr2, hcv2]
                        exact bveWeakItemOk_congr_refs (hneg1 j hj) hrefs2) ?_
                    intro w2 h3 vs3 m3 hs3 hscr3 _ hcv3 hsc3
                    cases w2 <;> sym =>
                     fsteps_nogrp
                     ftactic =>
                      exact hJpp (_, h3, vs3) m3
                        ⟨hs3, hscr3.trans (hscr2.trans hscr1), hcv3.trans (hcv2.trans hcv1),
                         hsc3.trans (hsc2.trans hsc1)⟩
          | false =>
            sym =>
             fsteps_nogrp
             ftactic =>
              refine wp_join_state (ts := [.bool]) (α := Bool × FullHdr × ArrVals)
                (fun s => (s.1, ())) WokInv ?_ ?_
              · rintro _ s m' hinv
                rw [Blocks.get_here]; dsimp only
                exact hJwok s m' hinv
              · intro _ hJpn
                refine elimVar_call_weaken_clauses hWC hs1
                  (by rw [hs1.frame.cur_vars]; exact hnl_lt)
                  (by rw [hsc1]; exact hnn_bd) hneg1 ?_
                intro w1 h2 vs2 m2 hs2 hscr2 hrefs2 hcv2 hsc2
                cases w1 with
                | false =>
                  sym =>
                   fsteps_nogrp
                   ftactic =>
                    exact hJpn (false, h2, vs2) m2 ⟨hs2, hscr2.trans hscr1, hcv2.trans hcv1,
                      hsc2.trans hsc1⟩
                | true =>
                  sym =>
                   fsteps_nogrp
                   ftactic =>
                    refine elimVar_call_weaken_unit hWU hs2
                      (by rw [hs2.frame.cur_vars]; exact hpl_lt)
                      (by change 0 + np.toNat ≤ h2.scratch_cap.toNat
                          rw [Nat.zero_add, hsc2, hsc1]; exact hnp_bd)
                      (fun i hi => by
                        rw [hscr2, hcv2]
                        exact bveWeakItemOk_congr_refs (hpos1 i hi) hrefs2) ?_
                    intro w2 h3 vs3 m3 hs3 hscr3 _ hcv3 hsc3
                    cases w2 <;> sym =>
                     fsteps_nogrp
                     ftactic =>
                      exact hJpn (_, h3, vs3) m3
                        ⟨hs3, hscr3.trans (hscr2.trans hscr1), hcv3.trans (hcv2.trans hcv1),
                         hsc3.trans (hsc2.trans hsc1)⟩
  · intro _ hJfit
    cases fit with
    | false =>
      sym =>
       fsteps_nogrp
       ftactic => exact hJfit (false, h, vs) m ⟨hs, rfl, rfl, rfl, rfl, rfl⟩
    | true =>
      have hm4 := ev_sep_lr4.mpr hs.mem
      sym =>
       fsteps_nogrp
       ftactic =>
        refine wp_join_state (ts := [.bool]) (α := Bool × FullHdr × ArrVals)
          (fun s => (s.1, ())) FitInv ?_ ?_
        · rintro _ s m' hinv
          rw [Blocks.get_here]; dsimp only
          exact hJfit s m' hinv
        · intro _ hJfit2
          sym =>
           fsteps_nogrp
           · ftactic => exact hJfit2 (false, h, vs) m ⟨hs, rfl, rfl, rfl, rfl, rfl⟩
           · ftactic =>
              refine wp_join_state (ts := [.bool]) (α := Bool × FullHdr × ArrVals)
                (fun s => (s.1, ())) FitInv ?_ ?_
              · rintro _ s m' hinv
                rw [Blocks.get_here]; dsimp only
                exact hJfit2 s m' hinv
              · intro _ hJfit3
                sym =>
                 fsteps_nogrp
                 · ftactic =>
                    refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
                      (fun (h1, vs1) m1 => FitInv (true, h1, vs1) m1) ?_ ?_
                    · rintro _ ⟨h1, vs1⟩ m1 ⟨hs1, har1, hscr1, hal1, hcv1, hsc1⟩
                      rw [Blocks.get_here]; dsimp only
                      have hm1_4 := ev_sep_lr4.mpr hs1.mem
                      sym =>
                       fsteps_nogrp
                       ftactic =>
                        refine wp_join_state (ts := [.bool]) (α := Bool × FullHdr × ArrVals)
                          (fun s => (s.1, ())) FitInv ?_ ?_
                        · rintro _ s m' hinv
                          rw [Blocks.get_here]; dsimp only
                          exact hJfit3 s m' hinv
                        · intro _ hJfit4
                          sym =>
                           fsteps_nogrp
                           · ftactic =>
                              exact hJfit4 (false, h1, vs1) m1
                                ⟨hs1, har1, hscr1, hal1, hcv1, hsc1⟩
                           · ftactic =>
                              exact hJfit4 (true, h1, vs1) m1
                                ⟨hs1, har1, hscr1, hal1, hcv1, hsc1⟩
                    · intro _ hJdef
                      sym =>
                       fsteps_nogrp
                       · ftactic =>
                          refine elimVar_call_defrag hDef hs ?_
                          intro h1 vs1 m1 hs1 har1 hscr1 hal1 hcv1 hsc1
                          exact hJdef (h1, vs1) m1 ⟨hs1, har1, hscr1, hal1, hcv1, hsc1⟩
                       · ftactic =>
                          exact hJdef (h, vs) m ⟨hs, rfl, rfl, rfl, rfl, rfl⟩
                 · ftactic =>
                    exact hJfit3 (true, h, vs) m ⟨hs, rfl, rfl, rfl, rfl, rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
