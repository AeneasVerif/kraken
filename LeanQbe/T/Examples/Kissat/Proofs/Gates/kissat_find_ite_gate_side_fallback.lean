/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_ite_gate_side_fallback
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_get_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_match_ternary_clause_fallback
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.XorHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_find_ite_gate_side_fallback`
(`Proofs.Gates.kissat_find_ite_gate_side_fallback`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Gates
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates

local macro "ite_sel_grp" inv:term : tactic =>
  `(tactic| (
    refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun x => (x, ())) ($inv) ?_
      (fun _ hJ => by
        sym =>
          fsteps
          · ftactic => (symm; exact ite_eq_left (by assumption))
          · ftactic => (
              symm
              exact ite_eq_right fun h =>
                Bool.false_ne_true ((by assumption : _ = false).symm.trans h)))))

local macro "ite_pick_step" hPrev:ident : tactic =>
  `(tactic| (
    refine wp_join_state_pure (ts := [.bool, i32, i32, i32])
      (α := Bool × BitVec 32 × BitVec 32 × BitVec 32)
      (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2, ())) (fun _ => True)
      (fun _ p _ => by
        rw [Blocks.get_here]; dsimp only; simp only [wp_jump]; exact $hPrev p trivial)
      ?_))

local macro "ite_pick_chain" hJk:ident : tactic =>
  `(tactic| (
    sym =>
      fsteps_nogrp
      · ftactic => exact $hJk (_, _, _, _) trivial
      · ftactic => (
          ite_pick_step $hJk
          intro _ hJk2
          sym =>
            fsteps_nogrp
            · ftactic => exact hJk2 (_, _, _, _) trivial
            · ftactic => (
                ite_pick_step hJk2
                intro _ hJk3
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hJk3 (_, _, _, _) trivial
                  · ftactic => (
                      ite_pick_step hJk3
                      intro _ hJk4
                      sym =>
                        fsteps
                        · ftactic => exact hJk4 (_, _, _, _) trivial
                        · ftactic => exact hJk4 (_, _, _, _) trivial)))))

private def m7FinishIteExpr (pScr : BitVec 64) (r0 r1 : BitVec 32) :
    Expr Val Cont [.bool] :=
  Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm (t := i32) 1056, ())⟩ fun p0 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p0.fst, Arg.imm 4, ())⟩ fun p1 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p1.fst, ())⟩ fun p2 =>
  Expr.store (Arg.imm (t := i32) 1) (Arg.var p2.fst) (
  Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm (t := i32) 1057, ())⟩ fun q0 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var q0.fst, Arg.imm 4, ())⟩ fun q1 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var q1.fst, ())⟩ fun q2 =>
  Expr.group (sig := [[i32]])
    (fun _lbls =>
      Blocks.cons (fun arg =>
        Expr.store (Arg.var arg.fst) (Arg.var q2.fst)
          (Expr.ret (Arg.imm (t := .bool) true, ())))
        Blocks.nil)
    (fun lbls =>
      Expr.let_ ⟨OpCode.or i32, (Arg.var r0, Arg.var r1, ())⟩ fun t0 =>
      Expr.let_ ⟨OpCode.and i32, (Arg.var t0.fst, Arg.imm 0x80000000#32, ())⟩ fun t1 =>
      Expr.let_ ⟨OpCode.ne i32, (Arg.var t1.fst, Arg.imm 0, ())⟩ fun t2 =>
      Expr.jnz (Arg.var t2.fst) (Expr.jump lbls.1 (Arg.imm 1, ()))
        (Expr.jump lbls.1 (Arg.imm 0, ()))))

private def m7IteHitExpr (pScr : BitVec 64) (litMask oppMask i0 i1 r0 r1 : BitVec 32) :
    Expr Val Cont [.bool] :=
  m7SetMaskBitExpr pScr litMask i0
    (m7SetMaskBitExpr pScr litMask i1
      (m7SetMaskBitExpr pScr oppMask (r0 &&& 0x7FFFFFFF#32)
        (m7SetMaskBitExpr pScr oppMask (r1 &&& 0x7FFFFFFF#32)
          (m7FinishIteExpr pScr r0 r1))))

private theorem m7_setMaskBit_nolm_wp (Γ : Env) (hp : BitVec 64) (h : FullHdr)
    (ar : List (BitVec 32)) (vals : List (BitVec 8)) (scr : List (BitVec 32))
    (R : Mem 64 → Prop) (base idx : BitVec 32) (m : Mem 64)
    (Q : Post [.bool]) (X : XPost) (k : Expr Val Cont [.bool])
    (h1056 : 1056 ≤ scr.length)
    (hbase : base.toNat = 1024 ∨ base.toNat = 1040) (hidx : idx.toNat < 512)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hk : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr scr' 1024 1056 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (m7SetMaskBitExpr h.scratch_buf base idx k) m := by
  have hmi := m7_mask_idx_lo base idx hbase hidx
  unfold m7SetMaskBitExpr
  sym =>
    fsteps_nogrp
    ftactic => (
      refine hk _ _ ?_ (by simp only [sep_assoc]; assumption)
      subst_vars
      exact scrFrame_set (by omega) (by omega))

private theorem m7_ite_hit_wp (Γ : Env) (hp : BitVec 64) (h : FullHdr)
    (ar : List (BitVec 32)) (vals : List (BitVec 8)) (scr scr6 : List (BitVec 32))
    (R : Mem 64 → Prop) (litMask oppMask i0 i1 r0 r1 : BitVec 32)
    (m6 : Mem 64) (Q : Post [.bool]) (X : XPost)
    (h1066 : 1066 ≤ scr.length) (hf6 : ScrFrame scr scr6 1024 1066)
    (hlm_bd : litMask.toNat = 1024 ∨ litMask.toNat = 1040)
    (hom_bd : oppMask.toNat = 1024 ∨ oppMask.toNat = 1040)
    (hi0_lt : i0.toNat < 512) (hi1_lt : i1.toNat < 512)
    (hr0_lt : (r0 &&& 0x7FFFFFFF#32).toNat < 512)
    (hr1_lt : (r1 &&& 0x7FFFFFFF#32).toNat < 512)
    (hm6 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.scratch_buf scr6 ⋆ R) m6)
    (hQ : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr scr' 1024 1066 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (m7IteHitExpr h.scratch_buf litMask oppMask i0 i1 r0 r1) m6 := by
  have hQw : False ∨
      ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr scr' 1024 1066 →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m' := Or.inr hQ
  clear hQ
  unfold m7IteHitExpr
  refine m7_setMaskBit_nolm_wp Γ hp h ar vals scr6 R litMask i0 m6 Q X _
    (by rw [hf6.1]; omega) hlm_bd hi0_lt hm6 ?_
  intro scr7 m7 hf67 hm7
  have hf7 : ScrFrame scr scr7 1024 1066 :=
    scrFrame_trans hf6 (scrFrame_weaken (by omega) (by omega) hf67)
  clear hf6 hf67 hm6
  refine m7_setMaskBit_nolm_wp Γ hp h ar vals scr7 R litMask i1 m7 Q X _
    (by rw [hf7.1]; omega) hlm_bd hi1_lt hm7 ?_
  intro scr8 m8 hf78 hm8
  have hf8 : ScrFrame scr scr8 1024 1066 :=
    scrFrame_trans hf7 (scrFrame_weaken (by omega) (by omega) hf78)
  clear hf7 hf78 hm7
  refine m7_setMaskBit_nolm_wp Γ hp h ar vals scr8 R oppMask (r0 &&& 0x7FFFFFFF#32) m8 Q X _
    (by rw [hf8.1]; omega) hom_bd hr0_lt hm8 ?_
  intro scr9 m9 hf89 hm9
  have hf9 : ScrFrame scr scr9 1024 1066 :=
    scrFrame_trans hf8 (scrFrame_weaken (by omega) (by omega) hf89)
  clear hf8 hf89 hm8
  refine m7_setMaskBit_nolm_wp Γ hp h ar vals scr9 R oppMask (r1 &&& 0x7FFFFFFF#32) m9 Q X _
    (by rw [hf9.1]; omega) hom_bd hr1_lt hm9 ?_
  intro scr10 m10 hf910 hm10
  have hf10 : ScrFrame scr scr10 1024 1066 :=
    scrFrame_trans hf9 (scrFrame_weaken (by omega) (by omega) hf910)
  have hsc10 : 1066 ≤ scr10.length := by rw [hf10.1]; omega
  clear hf9 hf910 hm9
  unfold m7FinishIteExpr
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
        (fun _ => True) ?_ ?_
      · rintro _ tag _
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps
          ftactic => (
            rcases hQw with hF | hQ
            · exact hF.elim
            refine hQ true _ _ ?_ (by simp only [sep_assoc]; assumption)
            subst_vars
            exact scrFrame_set_trans (scrFrame_set_trans hf10 (by omega) (by omega))
              (by omega) (by omega))
      · intro _ hJtag
        sym =>
          fsteps
          · ftactic => exact trivial
          · ftactic => exact trivial)

private def m7IteMatchExpr (hp pScr : BitVec 64)
    (oppLit oppOff oppN litMask oppMask i0 i1 cond u w : BitVec 32) (ok_c : Bool)
    (onSkip : Cont []) : Expr Val Cont [.bool] :=
  Expr.jnz (Arg.var ok_c)
    (Expr.let_ ⟨OpCode.lshr i32, (Arg.var u, Arg.imm 1, ())⟩ fun pu =>
     Expr.let_ ⟨OpCode.lshr i32, (Arg.var w, Arg.imm 1, ())⟩ fun pw =>
     Expr.let_ ⟨OpCode.ne i32, (Arg.var pu.fst, Arg.var pw.fst, ())⟩ fun p0 =>
     Expr.jnz (Arg.var p0.fst)
       (Expr.let_ ⟨OpCode.xor i32, (Arg.var u, Arg.imm 1, ())⟩ fun p1 =>
        Expr.call "kissat_match_ternary_clause_fallback"
          (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32])
          (Arg.var hp, Arg.var oppLit, Arg.var cond, Arg.var p1.fst, Arg.var oppOff, Arg.var oppN,
            ())
          fun r0 =>
        Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun _ => Expr.jump onSkip ()) Blocks.nil)
          (fun Jm0 =>
            Expr.let_ ⟨OpCode.ne i32, (Arg.var r0.fst, Arg.imm 0xFFFFFFFF#32, ())⟩ fun p2 =>
            Expr.jnz (Arg.var p2.fst)
              (Expr.let_ ⟨OpCode.xor i32, (Arg.var cond, Arg.imm 1, ())⟩ fun p3 =>
               Expr.let_ ⟨OpCode.xor i32, (Arg.var w, Arg.imm 1, ())⟩ fun p4 =>
               Expr.call "kissat_match_ternary_clause_fallback"
                (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32])
                (Arg.var hp, Arg.var oppLit, Arg.var p3.fst, Arg.var p4.fst, Arg.var oppOff,
                  Arg.var oppN, ())
                fun r1 =>
              Expr.group (sig := [[]])
                (fun _ => Blocks.cons (fun _ => Expr.jump Jm0.1 ()) Blocks.nil)
                (fun Jm1 =>
                  Expr.let_ ⟨OpCode.ne i32, (Arg.var r1.fst, Arg.imm 0xFFFFFFFF#32, ())⟩ fun p5 =>
                  Expr.jnz (Arg.var p5.fst)
                    (Expr.let_ ⟨OpCode.and i32, (Arg.var r0.fst, Arg.imm 0x7FFFFFFF#32, ())⟩
                      fun j0 =>
                     Expr.let_ ⟨OpCode.and i32, (Arg.var r1.fst, Arg.imm 0x7FFFFFFF#32, ())⟩
                       fun j1 =>
                     Expr.let_ ⟨OpCode.ne i32, (Arg.var j0.fst, Arg.var j1.fst, ())⟩ fun p6 =>
                     Expr.jnz (Arg.var p6.fst)
                       (m7SetMaskBitExpr pScr litMask i0
                         (m7SetMaskBitExpr pScr litMask i1
                           (m7SetMaskBitExpr pScr oppMask j0.fst
                             (m7SetMaskBitExpr pScr oppMask j1.fst
                               (m7FinishIteExpr pScr r0.fst r1.fst)))))
                       (Expr.jump Jm1.1 ()))
                    (Expr.jump Jm1.1 ())))
              (Expr.jump Jm0.1 ())))
       (Expr.jump onSkip ()))
    (Expr.jump onSkip ())

private theorem m7_ite_match_wp (Γ : Env) (hp : BitVec 64) (h : FullHdr)
    (ar : List (BitVec 32)) (vals : List (BitVec 8)) (scr scr4 : List (BitVec 32))
    (R : Mem 64 → Prop)
    (oppLit oppOff oppN litMask oppMask i0 i1 cond u w : BitVec 32) (ok_c : Bool)
    (m4 : Mem 64) (Q : Post [.bool]) (X : XPost) (onSkip : Cont [])
    (h1066 : 1066 ≤ scr.length) (hf4 : ScrFrame scr scr4 1024 1066)
    (hon : oppN.toNat ≤ 512)
    (hlm_bd : litMask.toNat = 1024 ∨ litMask.toNat = 1040)
    (hom_bd : oppMask.toNat = 1024 ∨ oppMask.toNat = 1040)
    (hi0_lt : i0.toNat < 512) (hi1_lt : i1.toNat < 512)
    (hm4 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.scratch_buf scr4 ⋆ R) m4)
    (hMatchTern : ∀ (x y : BitVec 32) (scr_c : List (BitVec 32)) (m_c : Mem 64)
      (Qc : Post [i32]) (Xc : XPost),
      ScrFrame scr scr_c 1024 1066 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
      (∀ (r : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr_c scr' 1058 1059 →
        (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < oppN.toNat) →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Qc (r, ()) m') →
      Γ "kissat_match_ternary_clause_fallback" [i64, i32, i32, i32, i32, i32] [i32]
        (hp, oppLit, x, y, oppOff, oppN, ()) m_c Qc Xc)
    (hSkip : ∀ (scr_e : List (BitVec 32)) (m_e : Mem 64),
      ScrFrame scr scr_e 1024 1066 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_e ⋆ R) m_e →
      onSkip () m_e)
    (hQ : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr scr' 1024 1066 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (m7IteMatchExpr hp h.scratch_buf oppLit oppOff oppN litMask oppMask
      i0 i1 cond u w ok_c onSkip) m4 := by
  unfold m7IteMatchExpr
  sym =>
    fsteps_nogrp
    · ftactic => (
        refine wp_call_of_spec _ _ (hMatchTern cond (u ^^^ 1#32) scr4 m4 _ X hf4 hm4 ?_)
        intro r0 scr5 m5 hf45 hr0_bd hm5
        have hf5 : ScrFrame scr scr5 1024 1066 :=
          scrFrame_trans hf4 (scrFrame_weaken (by omega) (by omega) hf45)
        refine wp_join_group (ts := [])
          (fun _ m5' => ∃ scr_e, ScrFrame scr scr_e 1024 1066 ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
              array (t := i32) h.scratch_buf scr_e ⋆ R) m5')
          ?_ ?_
        · rintro _ ⟨⟩ m5' ⟨scr_e, hfe, hme⟩
          rw [Blocks.get_here]; simp only [wp_jump]; exact hSkip scr_e m5' hfe hme
        · intro _ hJm0
          sym =>
            fsteps_nogrp
            · ftactic => (
                have hr0_lt : (r0 &&& 0x7FFFFFFF#32).toNat < 512 := by
                  have := u32_and7fff_lt r0 hr0_bd (by assumption); omega
                refine wp_call_of_spec _ _ (hMatchTern (cond ^^^ 1#32) (w ^^^ 1#32) scr5 m5 _ X
                  hf5 hm5 ?_)
                intro r1 scr6 m6 hf56 hr1_bd hm6
                have hf6 : ScrFrame scr scr6 1024 1066 :=
                  scrFrame_trans hf5 (scrFrame_weaken (by omega) (by omega) hf56)
                refine wp_join_group (ts := [])
                  (fun _ mf' => ∃ scr_e, ScrFrame scr scr_e 1024 1066 ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
                      array (t := i32) h.scratch_buf scr_e ⋆ R) mf')
                  ?_ ?_
                · rintro _ ⟨⟩ mf' hmf'
                  rw [Blocks.get_here]; simp only [wp_jump]; exact hJm0 () mf' hmf'
                · intro _ hJm1
                  sym =>
                    fsteps_nogrp
                    · ftactic => (
                        have hr1_lt : (r1 &&& 0x7FFFFFFF#32).toNat < 512 := by
                          have := u32_and7fff_lt r1 hr1_bd (by assumption); omega
                        exact m7_ite_hit_wp Γ hp h ar vals scr scr6 R litMask oppMask
                          i0 i1 r0 r1 m6 Q X h1066 hf6 hlm_bd hom_bd hi0_lt hi1_lt
                          hr0_lt hr1_lt hm6 hQ)
                    · ftactic => exact ⟨scr6, hf6, hm6⟩
                    · ftactic => exact ⟨scr6, hf6, hm6⟩)
            · ftactic => exact ⟨scr5, hf5, hm5⟩)
    · ftactic => exact hSkip scr4 m4 hf4 hm4
    · ftactic => exact hSkip scr4 m4 hf4 hm4

public theorem kissat_find_ite_gate_side_fallback_wp_framed (Γ : Env)
    (hp : BitVec 64) (v np nn : BitVec 32) (neg : Bool) (m0 : Mem 64)
    (Q : Post [.bool]) (X : XPost)
    (h : FullHdr) (ar : List (BitVec 32)) (vals : List (BitVec 8)) (scr : List (BitVec 32))
    (nv : Nat) (R : Mem 64 → Prop)
    (hscr : 1066 ≤ scr.length) (hnp : np.toNat ≤ 512) (hnn : nn.toNat ≤ 512)
    (hp_ok : ∀ i < np.toNat, GateEntryOk ar nv (scr[i]?.getD 0#32))
    (hn_ok : ∀ j < nn.toNat, GateEntryOk ar nv (scr[512 + j]?.getD 0#32))
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.scratch_buf scr ⋆ R) m0)
    (hGetTern : ∀ (v_lit cr out_off : BitVec 32) (scr_c : List (BitVec 32)) (m_c : Mem 64)
      (Qc : Post [.bool]) (Xc : XPost),
      (∃ i < (if neg then nn else np).toNat,
        cr = scr[(if neg then 512#32 else 0#32).toNat + i]?.getD 0#32) →
      (cr &&& 0x80000000#32) = 0#32 → GateClauseOk ar nv cr.toNat →
      out_off.toNat = 1060 ∨ out_off.toNat = 1062 →
      ScrFrame scr scr_c 1024 1066 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
      (∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr_c scr' out_off.toNat (out_off.toNat + 2) →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Qc (ok, ()) m') →
      Γ "kissat_get_ternary_clause" [i64, i32, i32, i32] [.bool]
        (hp, v_lit, cr, out_off, ()) m_c Qc Xc)
    (hMatchTern : ∀ (opp_lit x y : BitVec 32) (scr_c : List (BitVec 32)) (m_c : Mem 64)
      (Qc : Post [i32]) (Xc : XPost),
      opp_lit = (((v <<< (1 : Nat)) ||| (if neg then 1#32 else 0#32)) ^^^ 1#32) →
      ScrFrame scr scr_c 1024 1066 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
      (∀ (r : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr_c scr' 1058 1059 →
        (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < (if neg then np else nn).toNat) →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Qc (r, ()) m') →
      Γ "kissat_match_ternary_clause_fallback" [i64, i32, i32, i32, i32, i32] [i32]
        (hp, opp_lit, x, y, if neg then 0#32 else 512#32, if neg then np else nn, ()) m_c Qc Xc)
    (hQ : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr scr' 1024 1066 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    Func.wp Γ kissat_find_ite_gate_side_fallback_body (hp, v, np, nn, neg, ()) m0 Q X := by
  have hQw : False ∨
      ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr scr' 1024 1066 →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m' := Or.inr hQ
  clear hQ
  unfold Func.wp kissat_find_ite_gate_side_fallback_body
  sym =>
    fsteps_nogrp
    ftactic => (
      ite_sel_grp (fun x => x = if neg then 1#32 else 0#32)
      rintro _ _ rfl; rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        ftactic => (
          ite_sel_grp (fun x => x = if neg then 512#32 else 0#32)
          rintro _ _ rfl; rw [Blocks.get_here]; dsimp only
          ite_sel_grp (fun x => x = if neg then nn else np)
          rintro _ _ rfl; rw [Blocks.get_here]; dsimp only
          ite_sel_grp (fun x => x = if neg then 0#32 else 512#32)
          rintro _ _ rfl; rw [Blocks.get_here]; dsimp only
          ite_sel_grp (fun x => x = if neg then np else nn)
          rintro _ _ rfl; rw [Blocks.get_here]; dsimp only
          ite_sel_grp (fun x => x = if neg then 1040#32 else 1024#32)
          rintro _ _ rfl; rw [Blocks.get_here]; dsimp only
          ite_sel_grp (fun x => x = if neg then 1024#32 else 1040#32)
          rintro _ _ rfl; rw [Blocks.get_here]; dsimp only
          have hln_le : (if neg then nn else np).toNat ≤ 512 := by cases neg <;> simp <;> omega
          have hon_le : (if neg then np else nn).toNat ≤ 512 := by cases neg <;> simp <;> omega
          have hlo_bd : (if neg then 512#32 else 0#32).toNat +
              (if neg then nn else np).toNat ≤ 1024 := by cases neg <;> simp <;> omega
          have hlm_bd : (if neg then 1040#32 else 1024#32).toNat = 1024 ∨
              (if neg then 1040#32 else 1024#32).toNat = 1040 := by cases neg <;> simp
          have hom_bd : (if neg then 1024#32 else 1040#32).toNat = 1024 ∨
              (if neg then 1024#32 else 1040#32).toNat = 1040 := by cases neg <;> simp
          have hlit_ent : ∀ i < (if neg then nn else np).toNat,
              GateEntryOk ar nv (scr[(if neg then 512#32 else 0#32).toNat + i]?.getD 0#32) := by
            intro i hi; cases neg
            · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod,
                Nat.zero_add] at hi ⊢; exact hp_ok i hi
            · simp only [↓reduceIte, BitVec.toNat_ofNat] at hi ⊢; exact hn_ok i hi
          sym =>
            fsteps_nogrp
            · ftactic => (rcases hQw with hF | hQ; · exact hF.elim
                          exact hQ false scr m0 (scrFrame_refl scr _ _) hm0)
            · ftactic => (rcases hQw with hF | hQ; · exact hF.elim
                          exact hQ false scr m0 (scrFrame_refl scr _ _) hm0)
            · ftactic => (
                refine wp_loop_group (ts := [i64, i32])
                  (fun rem (lc, idx, ()) mi => mi = m0 ∧
                    idx.toNat ≤ (if neg then nn else np).toNat ∧
                    rem = (if neg then nn else np).toNat - idx.toNat)
                  ?_ ?_
                · rintro L rem ⟨lc, idx, ⟨⟩⟩ mi hL ⟨rfl, hi_le, rfl⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic => (
                        have hi_lt : idx.toNat < (if neg then nn else np).toNat := by assumption
                        have hi1 : (idx + 1#32).toNat = idx.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        refine wp_join_state_pure (ts := [i64]) (α := BitVec 64)
                          (fun x => (x, ())) (fun _ => True) ?_ ?_
                        · rintro _ lc' _
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps
                            ftactic => (
                              exact hL ((if neg then nn else np).toNat - (idx + 1#32).toNat)
                                (lc', idx + 1#32, ()) mi (by omega) ⟨rfl, by omega, rfl⟩)
                        · intro _ hJlc
                          sym =>
                            fsteps
                            · ftactic => exact trivial
                            · ftactic => exact trivial)
                    · ftactic => (rcases hQw with hF | hQ; · exact hF.elim
                                  exact hQ false scr mi (scrFrame_refl scr _ _) hm0)
                    · ftactic => (rcases hQw with hF | hQ; · exact hF.elim
                                  exact hQ false scr mi (scrFrame_refl scr _ _) hm0)
                    · ftactic => (
                        refine wp_loop_group (ts := [i32])
                          (fun rem0 (i0, ()) m1 => ∃ scr1 : List (BitVec 32),
                            ScrFrame scr scr1 1024 1066 ∧
                            i0.toNat ≤ (if neg then nn else np).toNat ∧
                            rem0 = (if neg then nn else np).toNat - i0.toNat ∧
                            (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                              array (t := i8) h.values vals ⋆
                              array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
                          ?_ ?_
                        · rintro L0 rem0 ⟨i0, ⟨⟩⟩ m1 hL0 ⟨scr1, hf1, hi0_le, rfl, hm1⟩
                          have h1058 : 1058 < scr1.length := by rw [hf1.1]; omega
                          sym =>
                            fsteps_nogrp
                            · ftactic => (
                                have hi01_lt :
                                    (i0 + 1#32).toNat < (if neg then nn else np).toNat := by
                                  assumption
                                have hi0_lt : i0.toNat < (if neg then nn else np).toNat := by
                                  have h1 : (i0 + 1#32).toNat = i0.toNat + 1 := by
                                    rw [BitVec.toNat_add,
                                      show (1#32 : BitVec 32).toNat = 1 from rfl,
                                      Nat.mod_eq_of_lt (by omega)]
                                  omega
                                have hi01 : (i0 + 1#32).toNat = i0.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                have hi0_eq : ((if neg then 512#32 else 0#32) + i0).toNat =
                                    (if neg then 512#32 else 0#32).toNat + i0.toNat := by
                                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                                have hi0_sc : ((if neg then 512#32 else 0#32) + i0).toNat <
                                    scr1.length := by rw [hf1.1]; omega
                                let w0 := scr1[((if neg then 512#32 else 0#32) + i0).toNat]'hi0_sc
                                have hw0_orig : w0 =
                                    scr[(if neg then 512#32 else 0#32).toNat +
                                      i0.toNat]?.getD 0#32 := by
                                  have hg := hf1.2 ((if neg then 512#32 else 0#32).toNat + i0.toNat)
                                    (by omega) (Or.inl (by omega))
                                  rw [List.getElem?_eq_getElem (by rw [hf1.1]; omega)] at hg
                                  rw [← hg, Option.getD_some]
                                  exact getElem_congr hi0_eq _ _
                                refine wp_join_group (ts := [])
                                  (fun _ m2 => ∃ scr2, ScrFrame scr scr2 1024 1066 ∧
                                    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                                      array (t := i8) h.values vals ⋆
                                      array (t := i32) h.scratch_buf scr2 ⋆ R) m2)
                                  ?_ ?_
                                · rintro _ ⟨⟩ m2' ⟨scr2, hf2, hm2'⟩
                                  rw [Blocks.get_here]
                                  sym =>
                                    fsteps
                                    ftactic => (
                                      exact hL0 ((if neg then nn else np).toNat - (i0 + 1#32).toNat)
                                        (i0 + 1#32, ()) m2' (by omega)
                                        ⟨scr2, hf2, by omega, rfl, hm2'⟩)
                                · intro _ hJ0
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => (
                                        have hw0_nb : (w0 &&& 0x80000000#32) = 0#32 := by assumption
                                        have hcl0 : GateClauseOk ar nv w0.toNat := by
                                          have hent := hlit_ent i0.toNat (by omega)
                                          rw [← hw0_orig] at hent
                                          exact gateEntryOk_clause hent hw0_nb
                                        refine wp_call_of_spec _ _
                                          (hGetTern _ w0 1060#32 scr1 m1 _ X ⟨i0.toNat, hi0_lt,
                                            hw0_orig⟩ hw0_nb hcl0 (Or.inl rfl) hf1 hm1 ?_)
                                        intro ok0 scr2 m2 hf12 hm2
                                        have hf2 : ScrFrame scr scr2 1024 1066 :=
                                          scrFrame_trans hf1
                                            (scrFrame_weaken (by simp) (by simp) hf12)
                                        have hscr2_len : 1066 ≤ scr2.length := by
                                          rw [hf2.1]; exact hscr
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => (
                                              refine wp_loop_group (ts := [i32])
                                                (fun rem1 (i1, ()) m3 =>
                                                  ∃ scr3 : List (BitVec 32),
                                                    ScrFrame scr scr3 1024 1066 ∧
                                                    i1.toNat ≤ (if neg then nn else np).toNat ∧
                                                    rem1 =
                                                      (if neg then nn else np).toNat - i1.toNat ∧
                                                    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                                                      array (t := i8) h.values vals ⋆
                                                      array (t := i32) h.scratch_buf scr3 ⋆ R) m3)
                                                ?_ ?_
                                              · rintro L1 rem1 ⟨i1, ⟨⟩⟩ m3 hL1
                                                  ⟨scr3, hf3, hi1_le, rfl, hm3⟩
                                                have h1058_3 : 1058 < scr3.length := by
                                                  rw [hf3.1]; omega
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic => (
                                                      have hi1_lt :
                                                          i1.toNat <
                                                            (if neg then nn else np).toNat := by
                                                        assumption
                                                      have hi11 : (i1 + 1#32).toNat =
                                                          i1.toNat + 1 := by
                                                        rw [BitVec.toNat_add,
                                                          show (1#32 : BitVec 32).toNat = 1 from
                                                            rfl,
                                                          Nat.mod_eq_of_lt (by omega)]
                                                      have hi1_eq :
                                                          ((if neg then 512#32 else 0#32) +
                                                            i1).toNat =
                                                          (if neg then 512#32 else 0#32).toNat +
                                                            i1.toNat := by
                                                        rw [BitVec.toNat_add,
                                                          Nat.mod_eq_of_lt (by omega)]
                                                      have hi1_sc :
                                                          ((if neg then 512#32 else 0#32) +
                                                            i1).toNat < scr3.length := by
                                                        rw [hf3.1]; omega
                                                      let w1 :=
                                                        scr3[((if neg then 512#32 else 0#32) +
                                                          i1).toNat]'hi1_sc
                                                      have hw1_orig : w1 =
                                                          scr[(if neg then 512#32 else 0#32).toNat +
                                                            i1.toNat]?.getD 0#32 := by
                                                        have hg := hf3.2
                                                          ((if neg then 512#32 else 0#32).toNat +
                                                            i1.toNat)
                                                          (by omega) (Or.inl (by omega))
                                                        rw [List.getElem?_eq_getElem
                                                          (by rw [hf3.1]; omega)] at hg
                                                        rw [← hg, Option.getD_some]
                                                        exact getElem_congr hi1_eq _ _
                                                      refine wp_join_group (ts := [])
                                                        (fun _ m4' => ∃ scr4,
                                                          ScrFrame scr scr4 1024 1066 ∧
                                                          (Eq (h.At hp) ⋆
                                                            array (t := i32) h.arena ar ⋆
                                                            array (t := i8) h.values vals ⋆
                                                            array (t := i32) h.scratch_buf scr4 ⋆
                                                            R) m4')
                                                        ?_ ?_
                                                      · rintro _ ⟨⟩ m4' ⟨scr4, hf4, hm4'⟩
                                                        rw [Blocks.get_here]
                                                        sym =>
                                                          fsteps
                                                          ftactic => (
                                                            exact hL1
                                                              ((if neg then nn else np).toNat -
                                                                (i1 + 1#32).toNat)
                                                              (i1 + 1#32, ()) m4' (by omega)
                                                              ⟨scr4, hf4, by omega, rfl, hm4'⟩)
                                                      · intro _ hJ1
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic => (
                                                              have hw1_nb :
                                                                  (w1 &&& 0x80000000#32) = 0#32 :=
                                                                by assumption
                                                              have hcl1 : GateClauseOk ar nv
                                                                  w1.toNat := by
                                                                have hent := hlit_ent i1.toNat
                                                                  (by omega)
                                                                rw [← hw1_orig] at hent
                                                                exact gateEntryOk_clause hent hw1_nb
                                                              refine wp_call_of_spec _ _
                                                                (hGetTern _ w1 1062#32 scr3 m3 _ X
                                                                  ⟨i1.toNat, hi1_lt, hw1_orig⟩
                                                                  hw1_nb hcl1 (Or.inr rfl) hf3
                                                                  hm3 ?_)
                                                              intro ok1 scr4 m4 hf34 hm4
                                                              have hf4 : ScrFrame scr scr4 1024
                                                                  1066 :=
                                                                scrFrame_trans hf3
                                                                  (scrFrame_weaken (by simp)
                                                                    (by simp) hf34)
                                                              have hscr4_len : 1066 ≤
                                                                  scr4.length := by
                                                                rw [hf4.1]; exact hscr
                                                              sym =>
                                                                fsteps_nogrp
                                                                · ftactic => (
                                                                    refine wp_join_state_pure
                                                                      (ts := [.bool, i32, i32, i32])
                                                                      (α := Bool × BitVec 32 ×
                                                                        BitVec 32 × BitVec 32)
                                                                      (fun x => (x.1, x.2.1,
                                                                        x.2.2.1, x.2.2.2, ()))
                                                                      (fun _ => True) ?_ ?_
                                                                    · rintro _ ⟨ok_c, cond, u, w⟩ _
                                                                      rw [Blocks.get_here]
                                                                      dsimp only
                                                                      sym =>
                                                                        fsteps_nogrp
                                                                        ftactic => (
                                                                          refine wp_join_group
                                                                            (ts := [])
                                                                            (fun _ mf => ∃ scr_e,
                                                                              ScrFrame scr scr_e
                                                                                1024 1066 ∧
                                                                              (Eq (h.At hp) ⋆
                                                                                array (t := i32)
                                                                                  h.arena ar ⋆
                                                                                array (t := i8)
                                                                                  h.values vals ⋆
                                                                                array (t := i32)
                                                                                  h.scratch_buf
                                                                                  scr_e ⋆ R) mf)
                                                                            ?_ ?_
                                                                          · rintro _ ⟨⟩ mf hmf
                                                                            rw [Blocks.get_here]
                                                                            simp only [wp_jump]
                                                                            exact hJ1 () mf hmf
                                                                          · intro _ hJno
                                                                            rcases hQw with hF | hQ
                                                                            · exact hF.elim
                                                                            exact m7_ite_match_wp
                                                                              Γ hp h ar vals scr
                                                                              scr4 R _ _ _ _ _
                                                                              i0 i1 cond u w ok_c
                                                                              m4 Q X _ hscr hf4
                                                                              hon_le hlm_bd hom_bd
                                                                              (by omega) (by omega)
                                                                              hm4
                                                                              (fun x y sc mc Qc Xc
                                                                                  hfc hmc hQc =>
                                                                                hMatchTern _ x y sc
                                                                                  mc Qc Xc rfl hfc
                                                                                  hmc hQc)
                                                                              (fun se me hfe hme =>
                                                                                hJno () me
                                                                                  ⟨se, hfe, hme⟩)
                                                                              hQ)
                                                                    · intro _ hJk
                                                                      ite_pick_chain hJk)
                                                                · ftactic => exact ⟨scr4, hf4, hm4⟩)
                                                          · ftactic => exact ⟨scr3, hf3, hm3⟩)
                                                  · ftactic => exact ⟨scr3, hf3, hm3⟩
                                                  · ftactic => exact ⟨scr3, hf3, hm3⟩
                                              · intro L1 hL1
                                                simp only [wp_jump]
                                                exact hL1
                                                  ((if neg then nn else np).toNat -
                                                    (i0 + 1#32).toNat)
                                                  (i0 + 1#32, ()) m2
                                                  ⟨scr2, hf2, by omega, rfl, hm2⟩)
                                          · ftactic => exact ⟨scr2, hf2, hm2⟩)
                                    · ftactic => exact ⟨scr1, hf1, hm1⟩)
                            · ftactic => (rcases hQw with hF | hQ; · exact hF.elim
                                          exact hQ false scr1 m1 hf1 hm1)
                            · ftactic => (rcases hQw with hF | hQ; · exact hF.elim
                                          exact hQ false scr1 m1 hf1 hm1)
                        · intro L0 hL0
                          simp only [wp_jump]
                          refine hL0 (if neg then nn else np).toNat (0#32, ()) _
                            ⟨_, ?_, Nat.zero_le _, by simp, by simp only [sep_assoc]; assumption⟩
                          subst_vars
                          exact scrFrame_set (by omega) (by omega))
                · intro L hL
                  simp only [wp_jump]
                  exact hL (if neg then nn else np).toNat (0#64, 0#32, ()) m0
                    ⟨rfl, Nat.zero_le _, by simp⟩)))

public theorem kissat_find_ite_gate_side_fallback_wp (Γ : Env)
    (hGetTern : Γ.Has "kissat_get_ternary_clause" getTernaryClauseSpec)
    (hMatchTern : Γ.Has "kissat_match_ternary_clause_fallback" matchTernaryClauseFallbackSpec) :
    ∀ a m Q X, findIteGateSideFallbackSpec a m Q X →
      Func.wp Γ kissat_find_ite_gate_side_fallback_body a m Q X := by
  intro (hp, v, np, nn, neg, ()) m0 Q X
    ⟨h, ar, vals, scr, nv, R, hvals, hscr, hnp, hnn, hp_ok, hn_ok, hm0, hQ⟩
  have hoo_bd : (if neg then 0#32 else 512#32).toNat + (if neg then np else nn).toNat ≤ 1024 := by
    cases neg <;> simp <;> omega
  have hon_le : (if neg then np else nn).toNat ≤ 512 := by cases neg <;> simp <;> omega
  have hopp_ent : ∀ j < (if neg then np else nn).toNat,
      GateEntryOk ar nv (scr[(if neg then 0#32 else 512#32).toNat + j]?.getD 0#32) := by
    intro j hj; cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat] at hj ⊢; exact hn_ok j hj
    · simp only [↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add] at hj ⊢
      exact hp_ok j hj
  exact kissat_find_ite_gate_side_fallback_wp_framed Γ hp v np nn neg m0 Q X h ar vals scr nv R
    hscr hnp hnn hp_ok hn_ok hm0
    (fun v_lit cr out_off scr_c m_c Qc Xc _ _ hcl hout hf hm_c hQc =>
      hGetTern (hp, v_lit, cr, out_off, ()) m_c Qc Xc
        ⟨h, ar, vals, scr_c, nv, R, hvals, hcl, by rw [hf.1]; rcases hout with h1 | h1 <;> omega,
          by rcases hout with h1 | h1 <;> omega, hm_c, hQc⟩)
    (fun opp_lit x y scr_c m_c Qc Xc _ hf hm_c hQc =>
      hMatchTern (hp, opp_lit, x, y, if neg then 0#32 else 512#32, if neg then np else nn, ())
        m_c Qc Xc
        ⟨h, ar, vals, scr_c, nv, R, hvals, by rw [hf.1]; omega, hoo_bd, hon_le,
          fun j hj => by rw [hf.2 _ (by omega) (Or.inl (by omega))]; exact hopp_ent j hj,
          hm_c, hQc⟩)
    hQ

end LeanQbe.T.Examples.Kissat.Proofs.Gates
