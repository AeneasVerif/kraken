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
import LeanQbe.T.Logic.ControlComb

/-!
# Tail Commit / Weaken / Defrag WP Proof for `kissat_eliminate_variable`
(`Proofs.Eliminate.ElimVarTail`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `public section`,
`set_option framecalc.check true`, `set_option framecalc.canonAddr true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense

@[expose] public noncomputable def evTailExpr (p : Tup Val [i64, i32])
    (acap wcap r_off : BitVec 64)
    (pl nl np nn neg_off : BitVec 32) (push_pos ext_ok : Bool)
    (p_43 : Tup Val [i64, i64, i64, .bool]) : Expr Val Cont [i64] :=
  Expr.group (fun _Js => Blocks.cons (fun (_p_44 : Tup Val []) =>
    Expr.jnz (Arg.var p_43.snd.snd.snd.fst)
    (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "kissat_bve_commit_resolvents"
      (Arg.var p.fst, Arg.var r_off, Arg.var p_43.fst, ()) fun p_50 => Expr.let_ (Op.mk
      (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var p_50.fst, Arg.imm 1, ())) fun p_51 =>
      Expr.jnz (Arg.var p_51.fst) (Expr.ret (Arg.var p_50.fst, ()))
      (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_deactivate_variable" (Arg.var p.fst,
      Arg.var p.snd.fst, Arg.imm 2, ()) fun _p_46 => Expr.let_ (Op.mk (OpCode.add i64) (Arg.var
      p.fst, Arg.imm 1088, ())) fun p_47 => Expr.load i64 (Arg.var p_47.fst) fun ld => Expr.let_
      (Op.mk (OpCode.add i64) (Arg.var ld, Arg.imm 1, ())) fun p_48 => Expr.let_ (Op.mk
      (OpCode.add i64) (Arg.var p.fst, Arg.imm 1088, ())) fun p_49 => Expr.store (Arg.var
      p_48.fst) (Arg.var p_49.fst) (Expr.group (fun _Js => Blocks.cons (fun (p_45 : Tup Val
      [.bool]) => Expr.jnz (Arg.var p_45.fst) (Expr.ret (Arg.imm 1, ())) (Expr.let_ (Op.mk
      (OpCode.add i64) (Arg.var p.fst, Arg.imm 760, ())) fun p => Expr.store (t := i64) (Arg.imm 1)
      (Arg.var p.fst) (Expr.ret (Arg.imm 2, ())))) Blocks.nil) fun Js => Expr.jnz (Arg.var
      push_pos) (Expr.group (fun _Js_2 => Blocks.cons (fun (p : Tup Val [.bool]) => Expr.jump
      Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.call (as := [i64, i32, i32, i32])
      (bs := [.bool]) "kissat_bve_weaken_clauses" (Arg.var p.fst, Arg.var pl, Arg.imm 0, Arg.var
      np, ()) fun p_45 => Expr.jnz (Arg.var p_45.fst) (Expr.call (as := [i64, i32, i32, i32]) (bs :=
      [.bool]) "kissat_bve_weaken_unit" (Arg.var p.fst, Arg.var nl, Arg.var neg_off, Arg.var nn, ())
      fun p => Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm true, ())) (Expr.jump Js.fst
      (Arg.imm false, ()))) (Expr.jump Js.fst (Arg.imm false, ()))) (Expr.group (fun _Js_2 =>
      Blocks.cons (fun (p : Tup Val [.bool]) => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
      fun Js => Expr.call (as := [i64, i32, i32, i32]) (bs := [.bool]) "kissat_bve_weaken_clauses"
      (Arg.var p.fst, Arg.var nl, Arg.var neg_off, Arg.var nn, ()) fun p_45 => Expr.jnz (Arg.var
      p_45.fst) (Expr.call (as := [i64, i32, i32, i32]) (bs := [.bool]) "kissat_bve_weaken_unit"
      (Arg.var p.fst, Arg.var pl, Arg.imm 0, Arg.var np, ()) fun p => Expr.jnz (Arg.var p.fst)
      (Expr.jump Js.fst (Arg.imm true, ())) (Expr.jump Js.fst (Arg.imm false, ()))) (Expr.jump
      Js.fst (Arg.imm false, ())))))) (Expr.ret (Arg.imm 1, ()))) Blocks.nil) fun Js => Expr.jnz
    (Arg.var p_43.snd.snd.snd.fst)
    (Expr.jnz (Arg.var ext_ok)
      (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var p_43.fst, Arg.var r_off, ())) fun p_44 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_43.snd.fst, Arg.imm 2, ())) fun p_45 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_44.fst, Arg.var p_45.fst, ())) fun p_46 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_46.fst, Arg.imm 16, ())) fun p_47 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_43.snd.fst, Arg.imm 4, ())) fun p_48 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_43.snd.snd.fst, Arg.var p_48.fst, ()))
        fun p_49 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_49.fst, Arg.imm 16, ())) fun p_50 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 48, ())) fun p_51 =>
      Expr.load i64 (Arg.var p_51.fst) fun ld =>
      Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var acap, Arg.var ld, ())) fun p_52 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl) (Arg.var p_47.fst, Arg.var p_52.fst,
        ())) fun p_53 =>
      Expr.jnz (Arg.var p_53.fst)
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 760, ())) fun p =>
         Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 2, ())))
        (Expr.group (fun _Js_2 => Blocks.cons (fun (_ : Tup Val []) => Expr.jump Js.fst ())
           Blocks.nil) fun Js =>
         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 56, ())) fun p_54 =>
         Expr.load i64 (Arg.var p_54.fst) fun ld =>
         Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var wcap, Arg.var ld, ())) fun p_55 =>
         Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl)
           (Arg.var p_50.fst, Arg.var p_55.fst, ())) fun p_56 =>
         Expr.jnz (Arg.var p_56.fst)
           (Expr.group (fun _Js_2 => Blocks.cons (fun (_p_57 : Tup Val []) =>
             Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 56, ())) fun p_a =>
             Expr.load i64 (Arg.var p_a.fst) fun ld =>
             Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var wcap, Arg.var ld, ())) fun p_b =>
             Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl)
               (Arg.var p_50.fst, Arg.var p_b.fst, ())) fun p_c =>
             Expr.jnz (Arg.var p_c.fst)
               (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 760, ())) fun p_o =>
                Expr.store (t := i64) (Arg.imm 1) (Arg.var p_o.fst) (Expr.ret (Arg.imm 2, ())))
               (Expr.jump Js.fst ())) Blocks.nil)
            fun Js =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 464, ())) fun p_57 =>
              Expr.load i64 (Arg.var p_57.fst) fun ld =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl)
                (Arg.var ld, Arg.imm 0, ())) fun p_58 =>
              Expr.jnz (Arg.var p_58.fst)
                (Expr.call (as := [i64]) (bs := []) "kissat_defrag_vectors" (Arg.var p.fst, ())
                  fun _p => Expr.jump Js.fst ())
                (Expr.jump Js.fst ()))
           (Expr.jump Js.fst ())))
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 760, ())) fun p =>
       Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm 2, ()))))
    (Expr.jump Js.fst ())

public theorem bveWeakItemOk_of_entry {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {lit : Nat} {w : BitVec 32}
    (h : BveEntryOk F_cur cv al ar lit w) : BveWeakItemOk cv al ar w := by
  unfold BveEntryOk at h; unfold BveWeakItemOk
  by_cases hc : (w &&& 0x80000000#32) ≠ 0#32
  · simp only [eq_true hc, ↓reduceIte] at h ⊢; exact h.1
  · simp only [eq_false hc, ↓reduceIte] at h ⊢; exact h.1

public theorem bveWeakItemOk_congr_refs {cv al al' : Nat} {ar ar' : List (BitVec 32)}
    {w : BitVec 32} (h : BveWeakItemOk cv al ar w)
    (hrefs : arenaClauseRefs ar' al' = arenaClauseRefs ar al) :
    BveWeakItemOk cv al' ar' w := by
  unfold BveWeakItemOk; rwa [hrefs]

private theorem bveWeakItemOk_mono_refs {cv al al' : Nat} {ar ar' : List (BitVec 32)}
    {w : BitVec 32} (h : BveWeakItemOk cv al ar w)
    (hrefs : ∀ cr ∈ arenaClauseRefs ar al, cr ∈ arenaClauseRefs ar' al') :
    BveWeakItemOk cv al' ar' w := by
  unfold BveWeakItemOk at h ⊢
  by_cases hbin : (w &&& 0x80000000#32) ≠ 0#32
  · simp only [eq_true hbin, ↓reduceIte] at h ⊢; exact h
  · simp only [eq_false hbin, ↓reduceIte] at h ⊢; exact hrefs _ h

public theorem elimVar_tail_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp acap wcap r_off rp r_cnt w_est : BitVec 64}
    {v pl nl np nn neg_off : BitVec 32} {push_pos ext_ok fit : Bool}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hDef : Γ.Has "kissat_defrag_vectors" (defragVectorsSpecWith F))
    (hWC : Γ.Has "kissat_bve_weaken_clauses" (bveWeakenClausesSpecWith F))
    (hWU : Γ.Has "kissat_bve_weaken_unit" (bveWeakenUnitSpecWith F))
    (hDeact : Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith F))
    (hCom : Γ.Has "kissat_bve_commit_resolvents" (bveCommitResolventsSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hscr_min : 1060 ≤ h.scratch_cap.toNat)
    (hhi_ok : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hv0 : v.toNat < h0.cur_vars.toNat)
    (hpl_lt : pl.toNat < 2 * h0.cur_vars.toNat) (hnl_lt : nl.toNat < 2 * h0.cur_vars.toNat)
    (hnp_bd : np.toNat ≤ h.scratch_cap.toNat)
    (hnn_bd : neg_off.toNat + nn.toNat ≤ h.scratch_cap.toNat)
    (hnp_hi : np.toNat ≤ bveHeapIdx h)
    (hnn_hi : neg_off.toNat + nn.toNat ≤ bveHeapIdx h)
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
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (evTailExpr (hp, v, ()) acap wcap r_off pl nl np nn neg_off push_pos ext_ok
      (rp, r_cnt, w_est, fit, ())) m := by
  dsimp only [evTailExpr]
  let FitInv : (FullHdr × ArrVals) → Mem 64 → Prop := fun (h1, vs1) m1 =>
    ElimVarInv F F0 F_cur hp h0 vs0 R h1 vs1 m1 ∧
    vs1.arena = vs.arena ∧ vs1.scratch_buf = vs.scratch_buf ∧
    h1.arena_len = h.arena_len ∧ h1.cur_vars = h.cur_vars ∧ h1.scratch_cap = h.scratch_cap
  refine wp_join_state (ts := []) (α := FullHdr × ArrVals)
    (fun _ => ()) FitInv ?_ ?_
  · rintro _ ⟨h1, vs1⟩ m1 ⟨hs1, har1, hscr1, hal1, hcv1, hsc1⟩
    rw [Blocks.get_here]
    have hbhi1 : bveHeapIdx h1 = bveHeapIdx h := by simp only [bveHeapIdx, hsc1]
    have hhi1 : (vs1.scratch_buf[bveHeapIdx h1]?.getD 0#32).toNat ≤ h1.cur_vars.toNat := by
      rw [hbhi1, hcv1, hscr1]; exact hhi_ok
    cases fit with
    | false =>
      sym =>
       fsteps_nogrp
       ftactic =>
        exact hQ 1#64 _ _ _ hs1.frame hs1.bounds hs1.lens hs1.wit hs1.lm hs1.tmk hs1.nodup
          (fun _ => hhi1) hs1.refs_mono (Or.inl rfl) (fun h => by cases h) hs1.gu23 hs1.mem
    | true =>
      sym =>
       fsteps_nogrp
       ftactic =>
        refine elimVar_call_commit hCom hs1
          (by rw [hsc1]; exact hscr_min)
          hhi1
          hr_lo (by rw [hsc1]; exact hr_hi)
          (by rw [hcv1, hscr1]; exact hres) ?_
        intro cr h2 vs2 m2 hs2 hscr2 href_mono2 hcv2 hsc2 hcr_dom hcr_uns
        have hbhi2 : bveHeapIdx h2 = bveHeapIdx h1 := by simp only [bveHeapIdx, hsc2]
        have hhi2 : (vs2.scratch_buf[bveHeapIdx h2]?.getD 0#32).toNat ≤ h2.cur_vars.toNat := by
          rw [hbhi2, hcv2, hscr2]; exact hhi1
        sym =>
         fsteps_nogrp
         · ftactic =>
            exact hQ cr _ _ _ hs2.frame hs2.bounds hs2.lens hs2.wit hs2.lm hs2.tmk hs2.nodup
              (fun _ => hhi2) hs2.refs_mono hcr_dom hcr_uns hs2.gu23 hs2.mem
         · ftactic =>
            refine elimVar_call_deactivate hDeact hs2
              (by rw [hs2.frame.cur_vars]; exact hv0) ?_
            intro h3 vs3 m3 hs3 har3 hal3 hscr3 hcv3 hsc3
            have hm3_4 := ev_sep_lr4.mpr hs3.mem
            sym =>
             fsteps_nogrp
             ftactic =>
              rename_i mB hmB
              have hs3b := ev_set_bve_cnt hF hs3 hmB
              let WokInv : (Bool × FullHdr × ArrVals) → Mem 64 → Prop := fun (_, hW, vsW) mW =>
                ElimVarInv F F0 F_cur hp h0 vs0 R hW vsW mW ∧
                (vsW.scratch_buf[bveHeapIdx hW]?.getD 0#32).toNat ≤ hW.cur_vars.toNat
              refine wp_join_state (ts := [.bool]) (α := Bool × FullHdr × ArrVals)
                (fun s => (s.1, ())) WokInv ?_ ?_
              · rintro _ ⟨wok, hW, vsW⟩ mW ⟨hsW, hhiW⟩
                rw [Blocks.get_here]; dsimp only
                cases wok with
                | true =>
                  sym =>
                   fsteps_nogrp
                   ftactic =>
                    exact hQ 1#64 _ _ _ hsW.frame hsW.bounds hsW.lens hsW.wit hsW.lm hsW.tmk
                      hsW.nodup (fun _ => hhiW) hsW.refs_mono (Or.inl rfl) (fun h => by cases h)
                      hsW.gu23 hsW.mem
                | false =>
                  have hmW_4 := ev_sep_lr4.mpr hsW.mem
                  sym =>
                   fsteps_nogrp
                   ftactic =>
                    rename_i mOom hmOom
                    have hsOom := ev_set_oom hF hsW hmOom
                    exact hQ 2#64 _ _ _ hsOom.frame hsOom.bounds hsOom.lens hsOom.wit hsOom.lm
                      hsOom.tmk hsOom.nodup (fun _ => hhiW) hsOom.refs_mono (Or.inr (Or.inl rfl))
                      (fun h => by cases h) hsOom.gu23 hsOom.mem
              · intro _ hJwok
                let h3b := h3.set_bve_cnt (h3.bve_cnt + 1#64)
                have href_mono3 : ∀ c ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
                    c ∈ arenaClauseRefs vs3.arena h3b.arena_len.toNat := by
                  intro c hc
                  change c ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat
                  rw [har3, hal3]
                  exact href_mono2 c (by rw [har1, hal1]; exact hc)
                have hsc3b : h3b.scratch_cap = h.scratch_cap :=
                  hsc3.trans (hsc2.trans hsc1)
                have hbhi3 : bveHeapIdx h3b = bveHeapIdx h := by
                  simp only [bveHeapIdx, hsc3b]
                have hscr_min3 : 1060 ≤ h3b.scratch_cap.toNat := by
                  rw [hsc3b]; exact hscr_min
                have hhi3 :
                    (vs3.scratch_buf[bveHeapIdx h3b]?.getD 0#32).toNat ≤ h3b.cur_vars.toNat := by
                  change (vs3.scratch_buf[bveHeapIdx h3b]?.getD 0#32).toNat ≤ h3.cur_vars.toNat
                  rw [hbhi3, hcv3, hcv2, hcv1, hscr3, hscr2, hscr1]; exact hhi_ok
                have hscr_len3 : vs3.scratch_buf.length = h3b.scratch_cap.toNat :=
                  hs3b.lens .scratch_buf (by decide)
                have hpos3 : ∀ i < np.toNat,
                    BveWeakItemOk h3b.cur_vars.toNat h3b.arena_len.toNat vs3.arena
                      (vs3.scratch_buf[0 + i]?.getD 0#32) := fun i hi => by
                  change BveWeakItemOk h3.cur_vars.toNat h3b.arena_len.toNat vs3.arena _
                  rw [Nat.zero_add, hcv3, hcv2, hcv1, hscr3, hscr2, hscr1]
                  exact bveWeakItemOk_mono_refs (hpos i hi) href_mono3
                have hneg3 : ∀ j < nn.toNat,
                    BveWeakItemOk h3b.cur_vars.toNat h3b.arena_len.toNat vs3.arena
                      (vs3.scratch_buf[neg_off.toNat + j]?.getD 0#32) := fun j hj => by
                  change BveWeakItemOk h3.cur_vars.toNat h3b.arena_len.toNat vs3.arena _
                  rw [hcv3, hcv2, hcv1, hscr3, hscr2, hscr1]
                  exact bveWeakItemOk_mono_refs (hneg j hj) href_mono3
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
                      refine elimVar_call_weaken_clauses hWC hs3b
                        (by rw [hs3b.frame.cur_vars]; exact hpl_lt)
                        hscr_min3
                        (by change 0 + np.toNat ≤ h3b.scratch_cap.toNat
                            rw [Nat.zero_add, hsc3b]; exact hnp_bd)
                        (by change 0 + np.toNat ≤ bveHeapIdx h3b
                            rw [Nat.zero_add, hbhi3]; exact hnp_hi)
                        hhi3 hpos3 ?_
                      intro w1 h4 vs4 m4 hs4 hscr4 hhi4 hrefs4 hcv4 hsc4
                      cases w1 with
                      | false =>
                        sym =>
                         fsteps_nogrp
                         ftactic => exact hJpp (false, h4, vs4) m4 ⟨hs4, hhi4⟩
                      | true =>
                        sym =>
                         fsteps_nogrp
                         ftactic =>
                          have hsc4_eq : h4.scratch_cap = h.scratch_cap := hsc4.trans hsc3b
                          have hbhi4 : bveHeapIdx h4 = bveHeapIdx h := by
                            simp only [bveHeapIdx, hsc4_eq]
                          refine elimVar_call_weaken_unit hWU hs4
                            (by rw [hs4.frame.cur_vars]; exact hnl_lt)
                            (by rw [hsc4]; exact hscr_min3)
                            (by rw [hsc4_eq]; exact hnn_bd)
                            (by rw [hbhi4]; exact hnn_hi)
                            hhi4
                            (fun j hj => by
                              have hget : vs4.scratch_buf[neg_off.toNat + j]? =
                                  vs3.scratch_buf[neg_off.toNat + j]? :=
                                hscr4.2 (neg_off.toNat + j)
                                  (by rw [hscr_len3, hsc3b]
                                      exact Nat.lt_of_lt_of_le (by omega) hnn_bd)
                                  (Or.inl (by rw [hbhi3]; omega))
                              rw [hget, hcv4]
                              exact bveWeakItemOk_congr_refs (hneg3 j hj) hrefs4) ?_
                          intro w2 h5 vs5 m5 hs5 _ hhi5 _ _ _
                          cases w2 <;> sym =>
                           fsteps_nogrp
                           ftactic => exact hJpp (_, h5, vs5) m5 ⟨hs5, hhi5⟩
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
                      refine elimVar_call_weaken_clauses hWC hs3b
                        (by rw [hs3b.frame.cur_vars]; exact hnl_lt)
                        hscr_min3
                        (by rw [hsc3b]; exact hnn_bd)
                        (by rw [hbhi3]; exact hnn_hi)
                        hhi3 hneg3 ?_
                      intro w1 h4 vs4 m4 hs4 hscr4 hhi4 hrefs4 hcv4 hsc4
                      cases w1 with
                      | false =>
                        sym =>
                         fsteps_nogrp
                         ftactic => exact hJpn (false, h4, vs4) m4 ⟨hs4, hhi4⟩
                      | true =>
                        sym =>
                         fsteps_nogrp
                         ftactic =>
                          have hsc4_eq : h4.scratch_cap = h.scratch_cap := hsc4.trans hsc3b
                          have hbhi4 : bveHeapIdx h4 = bveHeapIdx h := by
                            simp only [bveHeapIdx, hsc4_eq]
                          refine elimVar_call_weaken_unit hWU hs4
                            (by rw [hs4.frame.cur_vars]; exact hpl_lt)
                            (by rw [hsc4]; exact hscr_min3)
                            (by change 0 + np.toNat ≤ h4.scratch_cap.toNat
                                rw [Nat.zero_add, hsc4_eq]; exact hnp_bd)
                            (by change 0 + np.toNat ≤ bveHeapIdx h4
                                rw [Nat.zero_add, hbhi4]; exact hnp_hi)
                            hhi4
                            (fun i hi => by
                              have hget : vs4.scratch_buf[0 + i]? =
                                  vs3.scratch_buf[0 + i]? :=
                                hscr4.2 (0 + i)
                                  (by rw [hscr_len3, hsc3b]
                                      exact Nat.lt_of_lt_of_le (by omega) hnp_bd)
                                  (Or.inl (by rw [hbhi3]; omega))
                              change BveWeakItemOk h4.cur_vars.toNat h4.arena_len.toNat vs4.arena
                                (vs4.scratch_buf[0 + i]?.getD 0#32)
                              rw [hget, hcv4]
                              exact bveWeakItemOk_congr_refs (hpos3 i hi) hrefs4) ?_
                          intro w2 h5 vs5 m5 hs5 _ hhi5 _ _ _
                          cases w2 <;> sym =>
                           fsteps_nogrp
                           ftactic => exact hJpn (_, h5, vs5) m5 ⟨hs5, hhi5⟩
  · intro _ hJfit
    cases fit with
    | false =>
      sym =>
       fsteps_nogrp
       ftactic => exact hJfit (h, vs) m ⟨hs, rfl, rfl, rfl, rfl, rfl⟩
    | true =>
      have hm4 := ev_sep_lr4.mpr hs.mem
      cases ext_ok with
      | false =>
        sym =>
         fsteps_nogrp
         ftactic =>
          rename_i mOom hmOom
          have hsOom := ev_set_oom hF hs hmOom
          exact hQ 2#64 _ _ _ hsOom.frame hsOom.bounds hsOom.lens hsOom.wit hsOom.lm
            hsOom.tmk hsOom.nodup (fun _ => hhi_ok) hsOom.refs_mono (Or.inr (Or.inl rfl))
            (fun h => by cases h) hsOom.gu23 hsOom.mem
      | true =>
        sym =>
         fsteps_nogrp
         · ftactic =>
            rename_i mOom hmOom
            have hsOom := ev_set_oom hF hs hmOom
            exact hQ 2#64 _ _ _ hsOom.frame hsOom.bounds hsOom.lens hsOom.wit hsOom.lm
              hsOom.tmk hsOom.nodup (fun _ => hhi_ok) hsOom.refs_mono (Or.inr (Or.inl rfl))
              (fun h => by cases h) hsOom.gu23 hsOom.mem
         · ftactic =>
            refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ()) FitInv ?_ ?_
            · rintro _ s m' hinv
              rw [Blocks.get_here]; exact hJfit s m' hinv
            · intro _ hJfit2
              sym =>
               fsteps_nogrp
               · ftactic =>
                  refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
                    FitInv ?_ ?_
                  · rintro _ ⟨h1, vs1⟩ m1 ⟨hs1, har1, hscr1, hal1, hcv1, hsc1⟩
                    rw [Blocks.get_here]; dsimp only
                    have hm1_4 := ev_sep_lr4.mpr hs1.mem
                    have hbhi1 : bveHeapIdx h1 = bveHeapIdx h := by simp only [bveHeapIdx, hsc1]
                    have hhi1 : (vs1.scratch_buf[bveHeapIdx h1]?.getD 0#32).toNat ≤
                        h1.cur_vars.toNat := by
                      rw [hbhi1, hcv1, hscr1]; exact hhi_ok
                    sym =>
                     fsteps_nogrp
                     · ftactic =>
                        rename_i mOom hmOom
                        have hsOom := ev_set_oom hF hs1 hmOom
                        exact hQ 2#64 _ _ _ hsOom.frame hsOom.bounds hsOom.lens hsOom.wit hsOom.lm
                          hsOom.tmk hsOom.nodup (fun _ => hhi1) hsOom.refs_mono
                          (Or.inr (Or.inl rfl)) (fun h => by cases h) hsOom.gu23 hsOom.mem
                     · ftactic =>
                        exact hJfit2 (h1, vs1) m1 ⟨hs1, har1, hscr1, hal1, hcv1, hsc1⟩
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
                  exact hJfit2 (h, vs) m ⟨hs, rfl, rfl, rfl, rfl, rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
