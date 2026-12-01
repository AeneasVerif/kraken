/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_get_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_match_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_ite_gate_side
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_find_ite_gate_side`
(`Proofs.Gates.kissat_find_ite_gate_side`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Src.Gates

private theorem bv32_ite_idx_mul4 (off idx : BitVec 32)
    (hoff : off = 0#32 ∨ off = 2001#32) (hi : idx.toNat < 2001) :
    (((off + idx).setWidth 64) * 4#64).toNat / 4 = off.toNat + idx.toNat := by
  rcases hoff with rfl | rfl <;> bv_omega

private theorem bv32_ite_add_toNat (off idx : BitVec 32)
    (hoff : off = 0#32 ∨ off = 2001#32) (hi : idx.toNat < 2001) :
    (off + idx).toNat = off.toNat + idx.toNat := by
  rcases hoff with rfl | rfl <;> bv_omega

private theorem bv32_ite_mask_mul4 (base idx : BitVec 32)
    (hb : base = 4002#32 ∨ base = 4066#32) (hi : idx.toNat < 2001) :
    (((base + (idx >>> (5 : Nat))).setWidth 64) * 4#64).toNat / 4 =
      base.toNat + idx.toNat / 32 := by
  have hbd := m8_mask_idx_lo base idx hb hi
  have hba : (base + (idx >>> (5 : Nat))).toNat = base.toNat + idx.toNat / 32 := hbd.1
  have hlt : base.toNat + idx.toNat / 32 < 2 ^ 32 := by
    have := hbd.2.2; omega
  bv_omega

private theorem bv32_ite_imm_mul4 (k : BitVec 32) (hk : k.toNat < 16384) :
    ((k.setWidth 64) * 4#64).toNat / 4 = k.toNat := by
  bv_omega

private theorem bv32_ite_add4134_1_mul4 :
    (((4134#32 + 1#32).setWidth 64) * 4#64).toNat / 4 = 4135 := by
  bv_omega

private theorem bv32_ite_add4136_1_mul4 :
    (((4136#32 + 1#32).setWidth 64) * 4#64).toNat / 4 = 4137 := by
  bv_omega

private theorem bv32_succ_of_lt {x n : BitVec 32} (hx : x.toNat < n.toNat) (hn : n.toNat ≤ 2001) :
    (x + 1#32).toNat = x.toNat + 1 ∧ (x + 1#32).toNat ≤ n.toNat ∧
    n.toNat - (x + 1#32).toNat < n.toNat - x.toNat := by
  have h : (x + 1#32).toNat = x.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨h, by omega, by omega⟩

private theorem bv32_of_succ_lt {x n : BitVec 32} (hle : x.toNat ≤ n.toNat)
    (hx : (x + 1#32).toNat < n.toNat) (hn : n.toNat ≤ 2001) :
    x.toNat < n.toNat ∧ (x + 1#32).toNat = x.toNat + 1 ∧ (x + 1#32).toNat ≤ n.toNat ∧
    n.toNat - (x + 1#32).toNat < n.toNat - x.toNat := by
  have h : (x + 1#32).toNat = x.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, h, by omega, by omega⟩

private theorem gateEntry_clause_ok {ar : List (BitVec 32)} {nv : Nat} {w : BitVec 32}
    (hent : GateEntryOk ar nv w) (hnb : (w &&& 0x80000000#32) = 0#32) :
    GateClauseOk ar nv w.toNat := by
  unfold GateEntryOk at hent
  rwa [ite_eq_right (fun h => h hnb)] at hent

private theorem scrFrame_get_lo {scr0 scr1 : List (BitVec 32)} {i : Nat}
    (hfr : ScrFrame scr0 scr1 4002 4138) (hi_lt : i < scr0.length) (hi : i < 4002) :
    scr1[i]?.getD 0#32 = scr0[i]?.getD 0#32 := by
  rw [hfr.2 i hi_lt (Or.inl hi)]

private def iteFinishExpr (pScr : BitVec 64) (r0 r1 : BitVec 32) :
    Expr Val Cont [.bool] :=
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.imm (t := i32) 4130, ())⟩ fun p0 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p0.fst, Arg.imm 4, ())⟩ fun p1 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p1.fst, ())⟩ fun p2 =>
  Expr.store (Arg.imm (t := i32) 1) (Arg.var p2.fst) (
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.imm (t := i32) 4131, ())⟩ fun q0 =>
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

private def iteHitExpr (pScr : BitVec 64) (litMask oppMask i0 i1 j0 j1 r0 r1 : BitVec 32) :
    Expr Val Cont [.bool] :=
  m8SetMaskBitVarExpr pScr litMask i0
    (m8SetMaskBitVarExpr pScr litMask i1
      (m8SetMaskBitVarExpr pScr oppMask j0
        (m8SetMaskBitVarExpr pScr oppMask j1
          (iteFinishExpr pScr r0 r1))))

private theorem ite_side_hit_wp (Γ : Env) (h : FullHdr) (hp : BitVec 64)
    (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (scr scr0 : List (BitVec 32)) (R : Mem 64 → Prop)
    (litMask oppMask i0 i1 j0 j1 r0 r1 : BitVec 32) (m0 : Mem 64) (Q : Post [.bool]) (X : XPost)
    (hfr0 : ScrFrame scr scr0 4002 4138) (hsc16 : 16384 ≤ scr.length)
    (hlm_k : litMask = 4002#32 ∨ litMask = 4066#32)
    (hom_k : oppMask = 4002#32 ∨ oppMask = 4066#32)
    (hi0_lt : i0.toNat < 2001) (hi1_lt : i1.toNat < 2001)
    (hj0_lt : j0.toNat < 2001) (hj1_lt : j1.toNat < 2001)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.scratch_buf scr0 ⋆ R) m0)
    (hQ : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr scr' 4002 4138 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (iteHitExpr h.scratch_buf litMask oppMask i0 i1 j0 j1 r0 r1) m0 := by
  let R_scr := Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆ R
  have hm0' : (array (t := i32) h.scratch_buf scr0 ⋆ R_scr) m0 := by
    dsimp only [R_scr]; framecalc
  unfold iteHitExpr
  refine m8_setMaskBit_var_wp Γ h.scratch_buf scr scr0 R_scr litMask i0 m0 Q X _
    hfr0 hsc16 hlm_k hi0_lt hm0' ?_
  intro scr1 m1 hfr1 hm1
  refine m8_setMaskBit_var_wp Γ h.scratch_buf scr scr1 R_scr litMask i1 m1 Q X _
    hfr1 hsc16 hlm_k hi1_lt hm1 ?_
  intro scr2 m2 hfr2 hm2
  refine m8_setMaskBit_var_wp Γ h.scratch_buf scr scr2 R_scr oppMask j0
    m2 Q X _ hfr2 hsc16 hom_k hj0_lt hm2 ?_
  intro scr3 m3 hfr3 hm3
  refine m8_setMaskBit_var_wp Γ h.scratch_buf scr scr3 R_scr oppMask j1
    m3 Q X _ hfr3 hsc16 hom_k hj1_lt hm3 ?_
  intro scr4 m4 hfr4 hm4
  unfold iteFinishExpr
  have hlen4 : scr4.length = scr.length := hfr4.1
  have h4130_eq : (((4130#32).setWidth 64) * 4#64).toNat / 4 = 4130 := by bv_omega
  have h4130_lt : 4130 < scr4.length := by omega
  sym => fsteps_nogrp; ftactic =>
  rename_i m_p pk_p pk_hp _ _
  have hfr_p : ScrFrame scr pk_p 4002 4138 :=
    scrFrame_trans hfr4 (by rw [pk_hp]; exact scrFrame_set (by decide) (by decide))
  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
    (fun x => (x, ())) (fun _ => True) ?_ ?_
  · intro J tag _; rw [Blocks.get_here]
    have hlen_p : pk_p.length = scr.length := hfr_p.1
    have h4131_eq : (((4131#32).setWidth 64) * 4#64).toNat / 4 = 4131 := by bv_omega
    have h4131_lt : 4131 < pk_p.length := by omega
    sym => fsteps_nogrp; ftactic =>
    rename_i m_f pk_f pk_hf _ _
    have hfr_f : ScrFrame scr pk_f 4002 4138 :=
      scrFrame_trans hfr_p (by rw [pk_hf]; exact scrFrame_set (by decide) (by decide))
    dsimp only [R_scr] at *
    exact hQ true pk_f m_f hfr_f (by framecalc)
  · intro J hJ
    sym => fsteps_nogrp <;> (ftactic => first | trivial | exact hJ _ trivial)

private def itePickExpr (a0 a1 b0 b1 : BitVec 32)
    (body : Tup Val [.bool, i32, i32, i32] → Expr Val Cont [.bool]) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[.bool, i32, i32, i32]])
    (fun _ => Blocks.cons body Blocks.nil)
    (fun Js =>
      Expr.let_ ⟨OpCode.xor i32, (Arg.var b0, Arg.imm 1, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.eq i32, (Arg.var a0, Arg.var p.fst, ())⟩ fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.jump Js.1 (Arg.imm true, Arg.var a0, Arg.var a1, Arg.var b1, ()))
        (Expr.group (sig := [[.bool, i32, i32, i32]])
          (fun _ => Blocks.cons (fun p => Expr.jump Js.1 (Arg.var p.1, Arg.var p.2.1,
            Arg.var p.2.2.1, Arg.var p.2.2.2.fst, ())) Blocks.nil)
          (fun Js =>
            Expr.let_ ⟨OpCode.xor i32, (Arg.var b1, Arg.imm 1, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.eq i32, (Arg.var a0, Arg.var p.fst, ())⟩ fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.jump Js.1 (Arg.imm true, Arg.var a0, Arg.var a1, Arg.var b0, ()))
              (Expr.group (sig := [[.bool, i32, i32, i32]])
                (fun _ => Blocks.cons (fun p => Expr.jump Js.1 (Arg.var p.1, Arg.var p.2.1,
                  Arg.var p.2.2.1, Arg.var p.2.2.2.fst, ())) Blocks.nil)
                (fun Js =>
                  Expr.let_ ⟨OpCode.xor i32, (Arg.var b0, Arg.imm 1, ())⟩ fun p =>
                  Expr.let_ ⟨OpCode.eq i32, (Arg.var a1, Arg.var p.fst, ())⟩ fun p =>
                  Expr.jnz (Arg.var p.fst)
                    (Expr.jump Js.1 (Arg.imm true, Arg.var a1, Arg.var a0, Arg.var b1, ()))
                    (Expr.group (sig := [[.bool, i32, i32, i32]])
                      (fun _ => Blocks.cons (fun p => Expr.jump Js.1 (Arg.var p.1, Arg.var p.2.1,
                        Arg.var p.2.2.1, Arg.var p.2.2.2.fst, ())) Blocks.nil)
                      (fun Js =>
                        Expr.let_ ⟨OpCode.xor i32, (Arg.var b1, Arg.imm 1, ())⟩ fun p =>
                        Expr.let_ ⟨OpCode.eq i32, (Arg.var a1, Arg.var p.fst, ())⟩ fun p =>
                        Expr.jnz (Arg.var p.fst)
                          (Expr.jump Js.1 (Arg.imm true, Arg.var a1, Arg.var a0, Arg.var b0, ()))
                          (Expr.jump Js.1 (Arg.imm false, Arg.imm 0, Arg.imm 0, Arg.imm 0,
                            ())))))))))

private theorem ite_side_pick_wp (Γ : Env) (Q : Post [.bool]) (X : XPost)
    (a0 a1 b0 b1 : BitVec 32) (m : Mem 64)
    (body : Tup Val [.bool, i32, i32, i32] → Expr Val Cont [.bool])
    (hBody : ∀ (ok : Bool) (c u w : BitVec 32), wp Γ Q X (body (ok, c, u, w, ())) m) :
    wp Γ Q X (itePickExpr a0 a1 b0 b1 body) m := by
  unfold itePickExpr
  refine wp_join_state_pure (ts := [.bool, i32, i32, i32])
    (α := Bool × BitVec 32 × BitVec 32 × BitVec 32)
    (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2, ())) (fun _ => True) ?_ ?_
  · rintro _ ⟨ok, c, u, w⟩ _; rw [Blocks.get_here]; exact hBody ok c u w
  · intro J1 hJ1; sym =>
    fsteps_nogrp
    · ftactic => first | trivial | exact hJ1 (_, _, _, _) trivial
    · ftactic => {
    refine wp_join_state_pure (ts := [.bool, i32, i32, i32])
      (α := Bool × BitVec 32 × BitVec 32 × BitVec 32)
      (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2, ())) (fun _ => True) ?_ ?_
    · rintro _ ⟨ok, c, u, w⟩ _; rw [Blocks.get_here]
      sym => fsteps_nogrp; ftactic => first | trivial | exact hJ1 (_, _, _, _) trivial
    · intro J2 hJ2; sym =>
      fsteps_nogrp
      · ftactic => first | trivial | exact hJ2 (_, _, _, _) trivial
      · ftactic => {
      refine wp_join_state_pure (ts := [.bool, i32, i32, i32])
        (α := Bool × BitVec 32 × BitVec 32 × BitVec 32)
        (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2, ())) (fun _ => True) ?_ ?_
      · rintro _ ⟨ok, c, u, w⟩ _; rw [Blocks.get_here]
        sym => fsteps_nogrp; ftactic => first | trivial | exact hJ2 (_, _, _, _) trivial
      · intro J3 hJ3; sym =>
        fsteps_nogrp
        · ftactic => first | trivial | exact hJ3 (_, _, _, _) trivial
        · ftactic => {
        refine wp_join_state_pure (ts := [.bool, i32, i32, i32])
          (α := Bool × BitVec 32 × BitVec 32 × BitVec 32)
          (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2, ())) (fun _ => True) ?_ ?_
        · rintro _ ⟨ok, c, u, w⟩ _; rw [Blocks.get_here]
          sym => fsteps_nogrp; ftactic => first | trivial | exact hJ3 (_, _, _, _) trivial
        · intro J4 hJ4; sym =>
          fsteps_nogrp <;> (ftactic => first | trivial | exact hJ4 (_, _, _, _) trivial) } } }

private def iteMatchTailExpr (hp : BitVec 64) (opp opp_off opp_n : BitVec 32)
    (ok_c : Bool) (cond u w : BitVec 32) (J_ret : Cont [])
    (hit : Tup Val [i32] → Tup Val [i32] → Tup Val [i32] → Tup Val [i32] →
      Expr Val Cont [.bool]) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump J_ret ()) Blocks.nil)
    fun Js =>
    Expr.jnz (Arg.var ok_c)
      (Expr.let_ ⟨OpCode.lshr i32, (Arg.var u, Arg.imm 1, ())⟩ fun p =>
       Expr.let_ ⟨OpCode.lshr i32, (Arg.var w, Arg.imm 1, ())⟩ fun p_1 =>
       Expr.let_ ⟨OpCode.ne i32, (Arg.var p.fst, Arg.var p_1.fst, ())⟩ fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.let_ ⟨OpCode.xor i32, (Arg.var u, Arg.imm 1, ())⟩ fun p =>
          Expr.call (as := [i64, i32, i32, i32, i32, i32])
            "kissat_match_ternary_clause"
            (Arg.var hp, Arg.var opp, Arg.var cond, Arg.var p.fst,
             Arg.var opp_off, Arg.var opp_n, ()) fun (p : Tup Val [i32]) =>
          Expr.group (sig := [[]]) (rs := [.bool])
            (fun _ => Blocks.cons (fun _ => Expr.jump Js.1 ()) Blocks.nil)
            fun Js =>
            Expr.let_ ⟨OpCode.ne i32, (Arg.var p.fst, Arg.imm 4294967295, ())⟩ fun p_2 =>
            Expr.jnz (Arg.var p_2.fst)
              (Expr.let_ ⟨OpCode.xor i32, (Arg.var cond, Arg.imm 1, ())⟩ fun p_3 =>
               Expr.let_ ⟨OpCode.xor i32, (Arg.var w, Arg.imm 1, ())⟩ fun p_4 =>
               Expr.call (as := [i64, i32, i32, i32, i32, i32])
                 "kissat_match_ternary_clause"
                 (Arg.var hp, Arg.var opp, Arg.var p_3.fst, Arg.var p_4.fst,
                  Arg.var opp_off, Arg.var opp_n, ()) fun (p_5 : Tup Val [i32]) =>
               Expr.group (sig := [[]]) (rs := [.bool])
                 (fun _ => Blocks.cons (fun _ => Expr.jump Js.1 ()) Blocks.nil) fun Js =>
                 Expr.let_ ⟨OpCode.ne i32, (Arg.var p_5.fst, Arg.imm 4294967295, ())⟩ fun p_6 =>
                 Expr.jnz (Arg.var p_6.fst)
                   (Expr.let_ ⟨OpCode.and i32, (Arg.var p.fst, Arg.imm 2147483647, ())⟩ fun p_7 =>
                    Expr.let_ ⟨OpCode.and i32, (Arg.var p_5.fst, Arg.imm 2147483647, ())⟩ fun p_8 =>
                    Expr.let_ ⟨OpCode.ne i32, (Arg.var p_7.fst, Arg.var p_8.fst, ())⟩ fun p_9 =>
                    Expr.jnz (Arg.var p_9.fst)
                      (hit p p_5 p_7 p_8)
                      (Expr.jump Js.1 ()))
                   (Expr.jump Js.1 ()))
              (Expr.jump Js.1 ()))
         (Expr.jump Js.1 ()))
      (Expr.jump Js.1 ())

private theorem ite_side_match_wp (Γ : Env)
    (h : FullHdr) (hp : BitVec 64) (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (scr scr3 : List (BitVec 32)) (R : Mem 64 → Prop)
    (opp opp_off opp_n : BitVec 32) (ok_c : Bool) (cond u w : BitVec 32)
    (m3 : Mem 64) (Q : Post [.bool]) (X : XPost) (J1 : Cont [])
    (hit : Tup Val [i32] → Tup Val [i32] → Tup Val [i32] → Tup Val [i32] →
      Expr Val Cont [.bool])
    (hMatchCall : ∀ (x y : BitVec 32) (scr_c : List (BitVec 32)) (m_c : Mem 64)
      (Qc : Post [i32]) (Xc : XPost),
      ScrFrame scr scr_c 4002 4138 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
      (∀ (r : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr_c scr' 4132 4133 →
        (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < opp_n.toNat) →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Qc (r, ()) m') →
      Γ "kissat_match_ternary_clause" [i64, i32, i32, i32, i32, i32] [i32]
        (hp, opp, x, y, opp_off, opp_n, ()) m_c Qc Xc)
    (hfr3 : ScrFrame scr scr3 4002 4138)
    (hm3 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.scratch_buf scr3 ⋆ R) m3)
    (hJ1 : ∀ m', (∃ scr_j, ScrFrame scr scr_j 4002 4138 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_j ⋆ R) m') → J1 () m')
    (hHit : ∀ (m0_res m1_res : BitVec 32) (scr5 : List (BitVec 32)) (m5 : Mem 64),
      ScrFrame scr scr5 4002 4138 →
      (m0_res &&& 0x7FFFFFFF#32).toNat < opp_n.toNat →
      (m1_res &&& 0x7FFFFFFF#32).toNat < opp_n.toNat →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr5 ⋆ R) m5 →
      wp Γ Q X (hit (m0_res, ()) (m1_res, ())
        (m0_res &&& 0x7FFFFFFF#32, ()) (m1_res &&& 0x7FFFFFFF#32, ())) m5) :
    wp Γ Q X (iteMatchTailExpr hp opp opp_off opp_n ok_c cond u w J1 hit) m3 := by
  unfold iteMatchTailExpr
  refine wp_join0 (fun m_no => ∃ scr_no, ScrFrame scr scr_no 4002 4138 ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.scratch_buf scr_no ⋆ R) m_no) ?_ ?_
  { rintro _ m_no ⟨scr_no, hfr_no, hm_no⟩
    rw [Blocks.get_here]
    sym => fsteps_nogrp; ftactic => exact ⟨scr_no, hfr_no, hm_no⟩ }
  intro J_no hJ_no
  sym =>
    fsteps_nogrp
    · ftactic => {
    refine wp_call_of_spec _ _ (hMatchCall _ _ scr3 m3 _ X hfr3 hm3 ?_)
    intro m0_res scr4 m4 hfr_m0 hm0_bd hm4
    have hfr4 := scrFrame_trans_sub hfr3 hfr_m0 (by decide) (by decide)
    refine wp_join0 (fun m_no => ∃ scr_no, ScrFrame scr scr_no 4002 4138 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_no ⋆ R) m_no) ?_ ?_
    { rintro _ m_no ⟨scr_no, hfr_no, hm_no⟩
      rw [Blocks.get_here]
      sym => fsteps_nogrp; ftactic => exact ⟨scr_no, hfr_no, hm_no⟩ }
    intro J_m0 hJ_m0
    sym =>
      fsteps_nogrp
      · ftactic => {
      have hm0_lt : (m0_res &&& 0x7FFFFFFF#32).toNat < opp_n.toNat :=
        hm0_bd.resolve_left (by assumption)
      refine wp_call_of_spec _ _ (hMatchCall _ _ scr4 m4 _ X hfr4 hm4 ?_)
      intro m1_res scr5 m5 hfr_m1 hm1_bd hm5
      have hfr5 := scrFrame_trans_sub hfr4 hfr_m1 (by decide) (by decide)
      refine wp_join0 (fun m_no => ∃ scr_no, ScrFrame scr scr_no 4002 4138 ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr_no ⋆ R) m_no) ?_ ?_
      { rintro _ m_no ⟨scr_no, hfr_no, hm_no⟩
        rw [Blocks.get_here]
        sym => fsteps_nogrp; ftactic => exact ⟨scr_no, hfr_no, hm_no⟩ }
      intro J_m1 hJ_m1
      sym =>
        fsteps_nogrp
        · ftactic => {
        have hm1_lt : (m1_res &&& 0x7FFFFFFF#32).toNat < opp_n.toNat :=
          hm1_bd.resolve_left (by assumption)
        exact hHit m0_res m1_res scr5 m5 hfr5 hm0_lt hm1_lt hm5 }
        · ftactic => exact ⟨scr5, hfr5, hm5⟩
        · ftactic => exact ⟨scr5, hfr5, hm5⟩ }
      · ftactic => exact ⟨scr4, hfr4, hm4⟩ }
    · ftactic => exact ⟨scr3, hfr3, hm3⟩
    · ftactic => exact ⟨scr3, hfr3, hm3⟩

private theorem ite_side_pair_wp (Γ : Env)
    (h : FullHdr) (hp : BitVec 64) (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (scr scr3 : List (BitVec 32)) (R : Mem 64 → Prop)
    (opp opp_off opp_n a0 a1 b0 b1 : BitVec 32)
    (m3 : Mem 64) (Q : Post [.bool]) (X : XPost) (J1 : Cont [])
    (hit : Tup Val [i32] → Tup Val [i32] → Tup Val [i32] → Tup Val [i32] →
      Expr Val Cont [.bool])
    (hMatchCall : ∀ (x y : BitVec 32) (scr_c : List (BitVec 32)) (m_c : Mem 64)
      (Qc : Post [i32]) (Xc : XPost),
      ScrFrame scr scr_c 4002 4138 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
      (∀ (r : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr_c scr' 4132 4133 →
        (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < opp_n.toNat) →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Qc (r, ()) m') →
      Γ "kissat_match_ternary_clause" [i64, i32, i32, i32, i32, i32] [i32]
        (hp, opp, x, y, opp_off, opp_n, ()) m_c Qc Xc)
    (hfr3 : ScrFrame scr scr3 4002 4138)
    (hm3 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.scratch_buf scr3 ⋆ R) m3)
    (hJ1 : ∀ m', (∃ scr_j, ScrFrame scr scr_j 4002 4138 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_j ⋆ R) m') → J1 () m')
    (hHit : ∀ (m0_res m1_res : BitVec 32) (scr5 : List (BitVec 32)) (m5 : Mem 64),
      ScrFrame scr scr5 4002 4138 →
      (m0_res &&& 0x7FFFFFFF#32).toNat < opp_n.toNat →
      (m1_res &&& 0x7FFFFFFF#32).toNat < opp_n.toNat →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr5 ⋆ R) m5 →
      wp Γ Q X (hit (m0_res, ()) (m1_res, ())
        (m0_res &&& 0x7FFFFFFF#32, ()) (m1_res &&& 0x7FFFFFFF#32, ())) m5) :
    wp Γ Q X (itePickExpr a0 a1 b0 b1 (fun q =>
      iteMatchTailExpr hp opp opp_off opp_n q.1 q.2.1 q.2.2.1 q.2.2.2.fst J1 hit)) m3 := by
  refine ite_side_pick_wp Γ Q X a0 a1 b0 b1 m3 _ ?_
  intro ok_c c u w
  exact ite_side_match_wp Γ h hp ar vals scr scr3 R opp opp_off opp_n
    ok_c c u w m3 Q X J1 hit hMatchCall hfr3 hm3 hJ1 hHit

private def iteI1LoopExpr (pScr : BitVec 64) (hp : BitVec 64)
    (lit lit_off lit_n i0 : BitVec 32) (J0 : Cont [])
    (inner : Tup Val [i32] → Val i32 → Val i32 → Tup Cont [[]] → Expr Val Cont [.bool]) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32]]) (fun Js =>
    Blocks.cons (fun (p_lp : Tup Val [i32]) =>
      Expr.let_ ⟨OpCode.ult i32, (Arg.var p_lp.fst, Arg.var lit_n, ())⟩ fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.let_ ⟨OpCode.zext 32 64, (Arg.imm (t := i32) 4132, ())⟩ fun p_2 =>
         Expr.let_ ⟨OpCode.mul i64, (Arg.var p_2.fst, Arg.imm 4, ())⟩ fun p_3 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p_3.fst, ())⟩ fun p_4 =>
         Expr.load i32 (Arg.var p_4.fst) fun ld =>
         Expr.let_ ⟨OpCode.ult i32, (Arg.var ld, Arg.imm 2000, ())⟩ fun p_5 =>
         Expr.jnz (Arg.var p_5.fst)
           (Expr.let_ ⟨OpCode.add i32, (Arg.var lit_off, Arg.var p_lp.fst, ())⟩ fun p_6 =>
            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_6.fst, ())⟩ fun p_7 =>
            Expr.let_ ⟨OpCode.mul i64, (Arg.var p_7.fst, Arg.imm 4, ())⟩ fun p_8 =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p_8.fst, ())⟩ fun p_9 =>
            Expr.load i32 (Arg.var p_9.fst) fun ld =>
            Expr.group (sig := [[]]) (rs := [.bool]) (fun _ =>
              Blocks.cons (fun _ =>
                Expr.let_ ⟨OpCode.add i32, (Arg.var p_lp.fst, Arg.imm 1, ())⟩ fun p =>
                Expr.jump Js.1 (Arg.var p.fst, ())) Blocks.nil)
            fun Js =>
              Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 2147483648, ())⟩ fun p_10 =>
              Expr.let_ ⟨OpCode.eq i32, (Arg.var p_10.fst, Arg.imm 0, ())⟩ fun p_11 =>
              Expr.jnz (Arg.var p_11.fst)
                (Expr.let_ ⟨OpCode.add i32, (Arg.imm 4134, Arg.imm 2, ())⟩ fun p_12 =>
                 Expr.call (as := [i64, i32, i32, i32]) "kissat_get_ternary_clause"
                   (Arg.var hp, Arg.var lit, Arg.var ld, Arg.var p_12.fst, ())
                   fun (p_13 : Tup Val [.bool]) =>
                 Expr.jnz (Arg.var p_13.fst)
                   (Expr.let_ ⟨OpCode.add i32, (Arg.imm 4134, Arg.imm 2, ())⟩ fun p =>
                    Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
                    Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
                    Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
                    Expr.load i32 (Arg.var p.fst) fun ld =>
                    Expr.let_ ⟨OpCode.add i32, (Arg.imm 4134, Arg.imm 3, ())⟩ fun p =>
                    Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
                    Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
                    Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
                    Expr.load i32 (Arg.var p.fst) fun ld_1 =>
                    inner p_lp ld ld_1 Js)
                   (Expr.jump Js.1 ()))
                (Expr.jump Js.1 ()))
           (Expr.jump J0 ()))
        (Expr.jump J0 ()))
    Blocks.nil)
    fun Js => Expr.jump Js.1 (Arg.var (i0 + 1#32), ())

private theorem ite_side_i1_loop_wp (Γ : Env)
    (h : FullHdr) (hp : BitVec 64) (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (scr scr1 : List (BitVec 32)) (R : Mem 64 → Prop)
    (lit lit_off lit_n i0 : BitVec 32)
    (m1 : Mem 64) (Q : Post [.bool]) (X : XPost) (J0 : Cont [])
    (inner : Tup Val [i32] → Val i32 → Val i32 → Tup Cont [[]] → Expr Val Cont [.bool])
    (hGetCall : ∀ (cr out_off : BitVec 32) (scr_c : List (BitVec 32)) (m_c : Mem 64)
      (Qc : Post [.bool]) (Xc : XPost),
      (∃ i < lit_n.toNat, scr[lit_off.toNat + i]?.getD 0#32 = cr) →
      (cr &&& 0x80000000#32) = 0#32 →
      out_off = 4134#32 ∨ out_off = 4136#32 →
      ScrFrame scr scr_c 4002 4138 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
      (∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr_c scr' out_off.toNat (out_off.toNat + 2) →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Qc (ok, ()) m') →
      Γ "kissat_get_ternary_clause" [i64, i32, i32, i32] [.bool]
        (hp, lit, cr, out_off, ()) m_c Qc Xc)
    (hscr_ge : 16384 ≤ scr.length) (hlit_n_le : lit_n.toNat ≤ 2001)
    (hlit_off_cases : lit_off = 0#32 ∨ lit_off = 2001#32)
    (hi0_1_lt : (i0 + 1#32).toNat < lit_n.toNat)
    (hfr1 : ScrFrame scr scr1 4002 4138)
    (hm1 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (hJ0 : ∀ m', (∃ scr_j0, ScrFrame scr scr_j0 4002 4138 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_j0 ⋆ R) m') → J0 () m')
    (hInner : ∀ (i1 b0 b1 : BitVec 32) (scr3 : List (BitVec 32)) (m3 : Mem 64) (J1 : Cont []),
      i1.toNat < lit_n.toNat → ScrFrame scr scr3 4002 4138 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr3 ⋆ R) m3 →
      (∀ m', (∃ scr_j, ScrFrame scr scr_j 4002 4138 ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr_j ⋆ R) m') → J1 () m') →
      wp Γ Q X (inner (i1, ()) b0 b1 (J1, ())) m3) :
    wp Γ Q X (iteI1LoopExpr h.scratch_buf hp lit lit_off lit_n i0 J0 inner) m1 := by
  unfold iteI1LoopExpr
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
    (fun st => (st.1, ())) (fun st => lit_n.toNat - st.1.toNat)
    (fun (i1, scr2) m_i1 =>
      i1.toNat ≤ lit_n.toNat ∧ ScrFrame scr scr2 4002 4138 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr2 ⋆ R) m_i1) ?_ ?_
  { intro L1 hL1
    sym => fsteps_nogrp; ftactic => exact hL1 (i0 + 1#32, scr1) m1 ⟨by bv_omega, hfr1, hm1⟩ }
  rintro L1 ⟨i1, scr2⟩ m_i1 ⟨hi1_le, hfr2, hm_i1⟩ hRec1
  rw [Blocks.get_here]; dsimp only
  have hlen2 : scr2.length = scr.length := hfr2.1
  have h4132_m2 := bv32_ite_imm_mul4 4132#32 (by decide)
  have h4132_2 : 4132 < scr2.length := by omega
  sym =>
    fsteps_nogrp
    · ftactic => {
    have hi1_lt : i1.toNat < lit_n.toNat := by assumption
    have hsc_i1 := bv32_ite_idx_mul4 lit_off i1 hlit_off_cases (by omega)
    have hadd1 := bv32_ite_add_toNat lit_off i1 hlit_off_cases (by omega)
    have hi1_sc : lit_off.toNat + i1.toNat < scr2.length := by
      rcases hlit_off_cases with h0 | h0 <;> rw [h0] <;> simp <;> omega
    sym => fsteps_nogrp; ftactic => {
    refine wp_join0 (fun m_j1 => ∃ scr_j1, ScrFrame scr scr_j1 4002 4138 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_j1 ⋆ R) m_j1) ?_ ?_
    { rintro J1 m_j1 ⟨scr_j1, hfr_j1, hm_j1⟩
      rw [Blocks.get_here]
      sym => fsteps_nogrp; ftactic =>
      exact hRec1 (i1 + 1#32, scr_j1) m_j1 (by bv_omega) ⟨by bv_omega, hfr_j1, hm_j1⟩ }
    intro J1 hJ1
    sym =>
      fsteps_nogrp
      · ftactic => {
      have hmod1 : (lit_off.toNat + i1.toNat) % 2 ^ 32 = lit_off.toNat + i1.toNat :=
        Nat.mod_eq_of_lt (by rcases hlit_off_cases with h0 | h0 <;> rw [h0] <;> simp <;> omega)
      have hw1_nb : (scr2[lit_off.toNat + i1.toNat]'hi1_sc &&& 0x80000000#32) = 0#32 := by
        have hc1 : scr2[(lit_off.toNat + i1.toNat) % 2 ^ 32] &&& 0x80000000#32 = 0#32 := by
          assumption
        simpa only [hmod1] using hc1
      have hw1_eq : scr[lit_off.toNat + i1.toNat]?.getD 0#32 =
          scr2[lit_off.toNat + i1.toNat]'hi1_sc := by
        rw [← scrFrame_get_lo hfr2 (by omega)
          (by rcases hlit_off_cases with h0 | h0 <;> rw [h0] <;> simp <;> omega),
          getElem?_getD_eq scr2 hi1_sc 0#32]
      have hw1_bv : (scr2[(lit_off + i1).toNat]'(by rw [hadd1]; exact hi1_sc)) =
          scr2[lit_off.toNat + i1.toNat]'hi1_sc := by simp only [hadd1]
      refine wp_call_of_spec _ _ (hGetCall _ _ scr2 m_i1 _ X
        ⟨i1.toNat, hi1_lt, by rw [hw1_bv]; exact hw1_eq⟩ (by rw [hw1_bv]; exact hw1_nb)
        (Or.inr rfl) hfr2 hm_i1 ?_)
      intro ok_g1 scr3 m3 hfr_g1 hm3
      have hfr3 := scrFrame_trans_sub hfr2 hfr_g1 (by decide) (by decide)
      have hlen3 : scr3.length = scr.length := hfr3.1
      sym =>
        fsteps_nogrp
        · ftactic => {
        have h4136 := bv32_ite_imm_mul4 4136#32 (by decide)
        have h4137 := bv32_ite_add4136_1_mul4
        have h4136_lt : 4136 < scr3.length := by omega
        have h4137_lt : 4137 < scr3.length := by omega
        sym => fsteps_nogrp; ftactic =>
        exact hInner i1 _ _ scr3 m3 J1 hi1_lt hfr3 hm3 hJ1 }
        · ftactic => exact ⟨scr3, hfr3, hm3⟩ }
      · ftactic => exact ⟨scr2, hfr2, hm_i1⟩ } }
    · ftactic => exact ⟨scr2, hfr2, hm_i1⟩
    · ftactic => exact ⟨scr2, hfr2, hm_i1⟩

private def iteI0LoopExpr (pScr : BitVec 64) (hp : BitVec 64)
    (lit lit_off lit_n : BitVec 32)
    (inner : Tup Val [i32] → Val i32 → Val i32 → Tup Cont [[]] → Expr Val Cont [.bool]) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32]]) (fun Js =>
    Blocks.cons (fun (p_lp : Tup Val [i32]) =>
      Expr.let_ ⟨OpCode.add i32, (Arg.var p_lp.fst, Arg.imm 1, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.ult i32, (Arg.var p.fst, Arg.var lit_n, ())⟩ fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ ⟨OpCode.zext 32 64, (Arg.imm (t := i32) 4132, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
         Expr.load i32 (Arg.var p.fst) fun ld =>
         Expr.let_ ⟨OpCode.ult i32, (Arg.var ld, Arg.imm 2000, ())⟩ fun p =>
         Expr.jnz (Arg.var p.fst)
           (Expr.let_ ⟨OpCode.add i32, (Arg.var lit_off, Arg.var p_lp.fst, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
            Expr.load i32 (Arg.var p.fst) fun ld =>
            Expr.group (sig := [[]]) (rs := [.bool]) (fun _ =>
              Blocks.cons (fun _ =>
                Expr.let_ ⟨OpCode.add i32, (Arg.var p_lp.fst, Arg.imm 1, ())⟩ fun p =>
                Expr.jump Js.1 (Arg.var p.fst, ())) Blocks.nil)
            fun Js =>
              Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 2147483648, ())⟩ fun p =>
              Expr.let_ ⟨OpCode.eq i32, (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.call (as := [i64, i32, i32, i32]) "kissat_get_ternary_clause"
                   (Arg.var hp, Arg.var lit, Arg.var ld, Arg.imm 4134, ())
                   fun (p : Tup Val [.bool]) =>
                 Expr.jnz (Arg.var p.fst)
                   (Expr.let_ ⟨OpCode.zext 32 64, (Arg.imm (t := i32) 4134, ())⟩ fun p =>
                    Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
                    Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
                    Expr.load i32 (Arg.var p.fst) fun ld =>
                    Expr.let_ ⟨OpCode.add i32, (Arg.imm 4134, Arg.imm 1, ())⟩ fun p =>
                    Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
                    Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
                    Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p.fst, ())⟩ fun p =>
                    Expr.load i32 (Arg.var p.fst) fun ld_1 =>
                    inner p_lp ld ld_1 Js)
                   (Expr.jump Js.1 ()))
                (Expr.jump Js.1 ()))
           (Expr.ret (Arg.imm false, ())))
        (Expr.ret (Arg.imm false, ())))
    Blocks.nil)
    fun Js => Expr.jump Js.1 (Arg.imm 0, ())

private theorem ite_side_i0_loop_wp (Γ : Env)
    (h : FullHdr) (hp : BitVec 64) (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (scr scr_init : List (BitVec 32)) (R : Mem 64 → Prop)
    (lit lit_off lit_n : BitVec 32)
    (m_s : Mem 64) (Q : Post [.bool]) (X : XPost)
    (inner : Tup Val [i32] → Val i32 → Val i32 → Tup Cont [[]] → Expr Val Cont [.bool])
    (hGetCall : ∀ (cr out_off : BitVec 32) (scr_c : List (BitVec 32)) (m_c : Mem 64)
      (Qc : Post [.bool]) (Xc : XPost),
      (∃ i < lit_n.toNat, scr[lit_off.toNat + i]?.getD 0#32 = cr) →
      (cr &&& 0x80000000#32) = 0#32 →
      out_off = 4134#32 ∨ out_off = 4136#32 →
      ScrFrame scr scr_c 4002 4138 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
      (∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr_c scr' out_off.toNat (out_off.toNat + 2) →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Qc (ok, ()) m') →
      Γ "kissat_get_ternary_clause" [i64, i32, i32, i32] [.bool]
        (hp, lit, cr, out_off, ()) m_c Qc Xc)
    (hscr_ge : 16384 ≤ scr.length) (hlit_n_le : lit_n.toNat ≤ 2001)
    (hlit_off_cases : lit_off = 0#32 ∨ lit_off = 2001#32)
    (hfr_init : ScrFrame scr scr_init 4002 4138)
    (hm_s : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.scratch_buf scr_init ⋆ R) m_s)
    (hQ : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr scr' gatesM8Ite.winLo gatesM8Ite.winHi →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q (ok, ()) m')
    (hInner : ∀ (i0 a0 a1 : BitVec 32) (scr1 : List (BitVec 32)) (m1 : Mem 64) (J0 : Cont []),
      i0.toNat < lit_n.toNat → (i0 + 1#32).toNat < lit_n.toNat → ScrFrame scr scr1 4002 4138 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr1 ⋆ R) m1 →
      (∀ m', (∃ scr_j, ScrFrame scr scr_j 4002 4138 ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr_j ⋆ R) m') → J0 () m') →
      wp Γ Q X (inner (i0, ()) a0 a1 (J0, ())) m1) :
    wp Γ Q X (iteI0LoopExpr h.scratch_buf hp lit lit_off lit_n inner) m_s := by
  unfold iteI0LoopExpr
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
    (fun st => (st.1, ())) (fun st => lit_n.toNat - st.1.toNat)
    (fun (i0, scr0) m_i0 =>
      i0.toNat ≤ lit_n.toNat ∧ ScrFrame scr scr0 4002 4138 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr0 ⋆ R) m_i0) ?_ ?_
  { intro L0 hL0
    sym => fsteps_nogrp; ftactic => exact hL0 (0#32, scr_init) m_s ⟨Nat.zero_le _, hfr_init, hm_s⟩ }
  rintro L0 ⟨i0, scr0⟩ m_i0 ⟨hi0_le, hfr0, hm_i0⟩ hRec0
  rw [Blocks.get_here]; dsimp only
  have hlen0 : scr0.length = scr.length := hfr0.1
  have h4132_m := bv32_ite_imm_mul4 4132#32 (by decide)
  have h4132_0 : 4132 < scr0.length := by omega
  sym =>
    fsteps_nogrp
    · ftactic => {
    have hi0_1_lt : (i0 + 1#32).toNat < lit_n.toNat := by assumption
    have hi0_inc := bv32_of_succ_lt hi0_le hi0_1_lt hlit_n_le
    have hi0_lt : i0.toNat < lit_n.toNat := hi0_inc.1
    have hsc_i0 := bv32_ite_idx_mul4 lit_off i0 hlit_off_cases (by omega)
    have hadd0 := bv32_ite_add_toNat lit_off i0 hlit_off_cases (by omega)
    have hi0_sc : lit_off.toNat + i0.toNat < scr0.length := by
      rcases hlit_off_cases with h0 | h0 <;> rw [h0] <;> simp <;> omega
    sym => fsteps_nogrp; ftactic => {
    refine wp_join0 (fun m_j0 => ∃ scr_j0, ScrFrame scr scr_j0 4002 4138 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_j0 ⋆ R) m_j0) ?_ ?_
    { rintro J0 m_j0 ⟨scr_j0, hfr_j0, hm_j0⟩
      rw [Blocks.get_here]
      sym => fsteps_nogrp; ftactic =>
      exact hRec0 (i0 + 1#32, scr_j0) m_j0 hi0_inc.2.2.2 ⟨hi0_inc.2.2.1, hfr_j0, hm_j0⟩ }
    intro J0 hJ0
    sym =>
      fsteps_nogrp
      · ftactic => {
      have hmod0 : (lit_off.toNat + i0.toNat) % 2 ^ 32 = lit_off.toNat + i0.toNat :=
        Nat.mod_eq_of_lt (by rcases hlit_off_cases with h0 | h0 <;> rw [h0] <;> simp <;> omega)
      have hw0_nb : (scr0[lit_off.toNat + i0.toNat]'hi0_sc &&& 0x80000000#32) = 0#32 := by
        have hc0 : scr0[(lit_off.toNat + i0.toNat) % 2 ^ 32] &&& 0x80000000#32 = 0#32 := by
          assumption
        simpa only [hmod0] using hc0
      have hw0_eq : scr[lit_off.toNat + i0.toNat]?.getD 0#32 =
          scr0[lit_off.toNat + i0.toNat]'hi0_sc := by
        rw [← scrFrame_get_lo hfr0 (by omega)
          (by rcases hlit_off_cases with h0 | h0 <;> rw [h0] <;> simp <;> omega),
          getElem?_getD_eq scr0 hi0_sc 0#32]
      have hw0_bv : (scr0[(lit_off + i0).toNat]'(by rw [hadd0]; exact hi0_sc)) =
          scr0[lit_off.toNat + i0.toNat]'hi0_sc := by simp only [hadd0]
      refine wp_call_of_spec _ _ (hGetCall _ _ scr0 m_i0 _ X
        ⟨i0.toNat, hi0_lt, by rw [hw0_bv]; exact hw0_eq⟩ (by rw [hw0_bv]; exact hw0_nb)
        (Or.inl rfl) hfr0 hm_i0 ?_)
      intro ok_g0 scr1 m1 hfr_g0 hm1
      have hfr1 := scrFrame_trans_sub hfr0 hfr_g0 (by decide) (by decide)
      have hlen1 : scr1.length = scr.length := hfr1.1
      sym =>
        fsteps_nogrp
        · ftactic => {
        have h4134 := bv32_ite_imm_mul4 4134#32 (by decide)
        have h4135 := bv32_ite_add4134_1_mul4
        have h4134_lt : 4134 < scr1.length := by omega
        have h4135_lt : 4135 < scr1.length := by omega
        sym => fsteps_nogrp; ftactic => {
        exact hInner i0 _ _ scr1 m1 J0 hi0_lt hi0_1_lt hfr1 hm1 hJ0 } }
        · ftactic => exact ⟨scr1, hfr1, hm1⟩ }
      · ftactic => exact ⟨scr0, hfr0, hm_i0⟩ } }
    · ftactic => exact hQ false scr0 m_i0 hfr0 hm_i0
    · ftactic => exact hQ false scr0 m_i0 hfr0 hm_i0

private def iteCountExpr (pScr : BitVec 64) (lit_off lit_n : BitVec 32)
    (after : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i64, i32]]) (fun Js =>
    Blocks.cons (fun (p : Tup Val [i64, i32]) =>
      Expr.let_ ⟨OpCode.ult i32, (Arg.var p.snd.fst, Arg.var lit_n, ())⟩ fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.group (sig := [[i64]]) (fun _ =>
           Blocks.cons (fun (p_2 : Tup Val [i64]) =>
             Expr.let_ ⟨OpCode.add i32, (Arg.var p.snd.fst, Arg.imm 1, ())⟩ fun p_3 =>
             Expr.jump Js.1 (Arg.var p_2.fst, Arg.var p_3.fst, ())) Blocks.nil)
           fun Js =>
           Expr.let_ ⟨OpCode.add i32, (Arg.var lit_off, Arg.var p.snd.fst, ())⟩ fun p_2 =>
           Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_2.fst, ())⟩ fun p_3 =>
           Expr.let_ ⟨OpCode.mul i64, (Arg.var p_3.fst, Arg.imm 4, ())⟩ fun p_4 =>
           Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p_4.fst, ())⟩ fun p_5 =>
           Expr.load i32 (Arg.var p_5.fst) fun ld =>
           Expr.let_ ⟨OpCode.and i32, (Arg.var ld, Arg.imm 2147483648, ())⟩ fun p_6 =>
           Expr.let_ ⟨OpCode.eq i32, (Arg.var p_6.fst, Arg.imm 0, ())⟩ fun p_7 =>
           Expr.jnz (Arg.var p_7.fst)
             (Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p_8 =>
              Expr.jump Js.1 (Arg.var p_8.fst, ()))
             (Expr.jump Js.1 (Arg.var p.fst, ())))
        (Expr.let_ ⟨OpCode.ult i64, (Arg.var p.fst, Arg.imm 2, ())⟩ fun p_2 =>
         Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm false, ()))
           (Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.var p.fst, ())⟩ fun p_3 =>
            Expr.let_ ⟨OpCode.ugt i64, (Arg.var p_3.fst, Arg.imm 2000, ())⟩ fun p_4 =>
            Expr.jnz (Arg.var p_4.fst) (Expr.ret (Arg.imm false, ()))
              (Expr.let_ ⟨OpCode.zext 32 64, (Arg.imm (t := i32) 4132, ())⟩ fun p_5 =>
               Expr.let_ ⟨OpCode.mul i64, (Arg.var p_5.fst, Arg.imm 4, ())⟩ fun p_6 =>
               Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p_6.fst, ())⟩ fun p_7 =>
               Expr.store (Arg.imm (t := i32) 0) (Arg.var p_7.fst) after))))
    Blocks.nil)
    fun Js => Expr.jump Js.1 (Arg.imm 0, Arg.imm 0, ())

private theorem ite_side_count_wp (Γ : Env)
    (h : FullHdr) (hp : BitVec 64) (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (scr : List (BitVec 32)) (R : Mem 64 → Prop)
    (lit_off lit_n : BitVec 32) (m0 : Mem 64) (Q : Post [.bool]) (X : XPost)
    (after : Expr Val Cont [.bool])
    (hscr_ge : 16384 ≤ scr.length) (hlit_n_le : lit_n.toNat ≤ 2001)
    (hlit_off_cases : lit_off = 0#32 ∨ lit_off = 2001#32)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.scratch_buf scr ⋆ R) m0)
    (hQ : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr scr' gatesM8Ite.winLo gatesM8Ite.winHi →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q (ok, ()) m')
    (hAfter : ∀ (scr_init : List (BitVec 32)) (m_s : Mem 64),
      ScrFrame scr scr_init 4002 4138 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_init ⋆ R) m_s →
      wp Γ Q X after m_s) :
    wp Γ Q X (iteCountExpr h.scratch_buf lit_off lit_n after) m0 := by
  unfold iteCountExpr
  refine wp_while_state_pure (ts := [i64, i32]) (α := BitVec 64 × BitVec 32)
    (fun st => (st.1, st.2, ())) (fun st => lit_n.toNat - st.2.toNat)
    (fun (_, idx) => idx.toNat ≤ lit_n.toNat) ?_ ?_
  { intro Ll hLl
    sym => fsteps_nogrp; ftactic => exact hLl (0#64, 0#32) (Nat.zero_le _) }
  rintro Ll ⟨lc, idx⟩ hidx_le hRecl
  rw [Blocks.get_here]
  sym =>
    fsteps_nogrp
    · ftactic => {
    have hidx_lt : idx.toNat < lit_n.toNat := by assumption
    have hsc_idx := bv32_ite_idx_mul4 lit_off idx hlit_off_cases (by omega)
    have hidx_sc : lit_off.toNat + idx.toNat < scr.length := by
      rcases hlit_off_cases with h0 | h0 <;> rw [h0] <;> simp <;> omega
    sym => fsteps_nogrp; ftactic => {
    refine wp_join_state_pure (ts := [i64]) (fun x => (x, ())) (fun _ => True) ?_ ?_
    rotate_left; {
      intro _ hJl; sym => fsteps_nogrp <;> (ftactic => first | trivial | exact hJl _ trivial) }
    rintro Jl lc' _; rw [Blocks.get_here]
    have hinc := bv32_succ_of_lt hidx_lt hlit_n_le
    sym => fsteps_nogrp; ftactic =>
    exact hRecl (lc', idx + 1#32) hinc.2.2 hinc.2.1 } }
    · ftactic => exact hQ false scr m0 (scrFrame_refl scr _ _) hm0
    · ftactic => exact hQ false scr m0 (scrFrame_refl scr _ _) hm0
    · ftactic => {
    have h4132 := bv32_ite_imm_mul4 4132#32 (by decide)
    have h4132_lt : 4132 < scr.length := by omega
    let scr_init := scr.set (16528 / 4) 0#32
    have hfr_init : ScrFrame scr scr_init 4002 4138 := scrFrame_set (by decide) (by decide)
    sym => fsteps_nogrp; ftactic => {
    rename_i m_s pk_s pk_hs _ hm_s
    have hm_init : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_init ⋆ R) m_s := by
      rw [show scr_init = pk_s from pk_hs.symm]; framecalc
    exact hAfter scr_init m_s hfr_init hm_init } }

/-- Framed FrameCalc WP proof for `kissat_find_ite_gate_side`. -/
public theorem kissat_find_ite_gate_side_wp_framed (Γ : Env)
    (hp : BitVec 64) (v np nn : BitVec 32) (neg : Bool) (m0 : Mem 64)
    (Q : Post [.bool]) (X : XPost) (h : FullHdr)
    (ar : List (BitVec 32)) (vals : List (BitVec 8)) (scr : List (BitVec 32))
    (R : Mem 64 → Prop) (hscr : 16384 ≤ scr.length) (hnp : np.toNat ≤ 2001) (hnn : nn.toNat ≤ 2001)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.scratch_buf scr ⋆ R) m0)
    (hGetCall : ∀ (v_lit cr out_off : BitVec 32) (scr_c : List (BitVec 32)) (m_c : Mem 64)
      (Qc : Post [.bool]) (Xc : XPost),
      v_lit = ((v <<< (1#32 : BitVec 32)) ||| if neg then 1#32 else 0#32) →
      (∃ i < (if neg then nn else np).toNat,
        scr[(if neg then 2001 else 0) + i]?.getD 0#32 = cr) →
      (cr &&& 0x80000000#32) = 0#32 →
      out_off = 4134#32 ∨ out_off = 4136#32 →
      ScrFrame scr scr_c 4002 4138 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
      (∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr_c scr' out_off.toNat (out_off.toNat + 2) →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Qc (ok, ()) m') →
      Γ "kissat_get_ternary_clause" [i64, i32, i32, i32] [.bool]
        (hp, v_lit, cr, out_off, ()) m_c Qc Xc)
    (hMatchCall : ∀ (opp_lit x y : BitVec 32) (scr_c : List (BitVec 32)) (m_c : Mem 64)
      (Qc : Post [i32]) (Xc : XPost),
      opp_lit = (((v <<< (1#32 : BitVec 32)) ||| if neg then 1#32 else 0#32) ^^^ 1#32) →
      ScrFrame scr scr_c 4002 4138 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
      (∀ (r : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr_c scr' 4132 4133 →
        (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < (if neg then np else nn).toNat) →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Qc (r, ()) m') →
      Γ "kissat_match_ternary_clause" [i64, i32, i32, i32, i32, i32] [i32]
        (hp, opp_lit, x, y, if neg then 0#32 else 2001#32,
          if neg then np else nn, ()) m_c Qc Xc)
    (hQ : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr scr' gatesM8Ite.winLo gatesM8Ite.winHi →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    Func.wp Γ kissat_find_ite_gate_side_body (hp, v, np, nn, neg, ()) m0 Q X := by
  have hscr_ge : 16384 ≤ scr.length := hscr
  have hnp_le : np.toNat ≤ 2001 := hnp
  have hnn_le : nn.toNat ≤ 2001 := hnn
  unfold Func.wp kissat_find_ite_gate_side_body
  let lit_off : BitVec 32 := if neg then 2001#32 else 0#32
  let lit_n : BitVec 32 := if neg then nn else np
  let opp_off : BitVec 32 := if neg then 0#32 else 2001#32
  let opp_n : BitVec 32 := if neg then np else nn
  let lit_mask : BitVec 32 := if neg then 4066#32 else 4002#32
  let opp_mask : BitVec 32 := if neg then 4002#32 else 4066#32
  have hlit_n_le : lit_n.toNat ≤ 2001 := by cases neg <;> simp [lit_n] <;> omega
  have hopp_n_le : opp_n.toNat ≤ 2001 := by cases neg <;> simp [opp_n] <;> omega
  have hlit_off_cases : lit_off = 0#32 ∨ lit_off = 2001#32 := by cases neg <;> simp [lit_off]
  have hlit_mask_cases : lit_mask = 4002#32 ∨ lit_mask = 4066#32 := by
    cases neg <;> simp [lit_mask]
  have hopp_mask_cases : opp_mask = 4002#32 ∨ opp_mask = 4066#32 := by
    cases neg <;> simp [opp_mask]
  clear hnp hnn hnp_le hnn_le hscr
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state_pure (ts := [i32]) (fun x => (x, ()))
    (fun x => x = if neg then 1#32 else 0#32) ?_ ?_
  rotate_left; { intro _ _; sym => fsteps_nogrp <;> (ftactic =>
    cases neg <;> first | rfl | exact absurd (by assumption) (by decide)) }
  rintro _ neg_bit hnb; rw [Blocks.get_here]
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state_pure (ts := [i32]) (fun x => (x, ())) (fun x => x = lit_off) ?_ ?_
  rotate_left; { intro _ _; sym => fsteps_nogrp <;> (ftactic =>
    cases neg <;> first | rfl | exact absurd (by assumption) (by decide)) }
  rintro _ r1 hr1; subst r1; rw [Blocks.get_here]
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state_pure (ts := [i32]) (fun x => (x, ())) (fun x => x = lit_n) ?_ ?_
  rotate_left; { intro _ _; sym => fsteps_nogrp <;> (ftactic =>
    cases neg <;> first | rfl | exact absurd (by assumption) (by decide)) }
  rintro _ r2 hr2; subst r2; rw [Blocks.get_here]
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state_pure (ts := [i32]) (fun x => (x, ())) (fun x => x = opp_off) ?_ ?_
  rotate_left; { intro _ _; sym => fsteps_nogrp <;> (ftactic =>
    cases neg <;> first | rfl | exact absurd (by assumption) (by decide)) }
  rintro _ r3 hr3; subst r3; rw [Blocks.get_here]
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state_pure (ts := [i32]) (fun x => (x, ())) (fun x => x = opp_n) ?_ ?_
  rotate_left; { intro _ _; sym => fsteps_nogrp <;> (ftactic =>
    cases neg <;> first | rfl | exact absurd (by assumption) (by decide)) }
  rintro _ r4 hr4; subst r4; rw [Blocks.get_here]
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state_pure (ts := [i32]) (fun x => (x, ())) (fun x => x = lit_mask) ?_ ?_
  rotate_left; { intro _ _; sym => fsteps_nogrp <;> (ftactic =>
    cases neg <;> first | rfl | exact absurd (by assumption) (by decide)) }
  rintro _ r5 hr5; subst r5; rw [Blocks.get_here]
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state_pure (ts := [i32]) (fun x => (x, ())) (fun x => x = opp_mask) ?_ ?_
  rotate_left; { intro _ _; sym => fsteps_nogrp <;> (ftactic =>
    cases neg <;> first | rfl | exact absurd (by assumption) (by decide)) }
  rintro _ r6 hr6; subst r6; rw [Blocks.get_here]
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ false scr m0 (scrFrame_refl scr _ _) hm0
    · ftactic => exact hQ false scr m0 (scrFrame_refl scr _ _) hm0
    · ftactic => {
    let lit_c : BitVec 32 := (v <<< (1#32 : BitVec 32)) ||| neg_bit
    let opp_c : BitVec 32 := lit_c ^^^ 1#32
    have hGetLit : ∀ (cr out_off : BitVec 32) (scr_c : List (BitVec 32)) (m_c : Mem 64)
        (Qc : Post [.bool]) (Xc : XPost),
        (∃ i < lit_n.toNat, scr[lit_off.toNat + i]?.getD 0#32 = cr) →
        (cr &&& 0x80000000#32) = 0#32 → out_off = 4134#32 ∨ out_off = 4136#32 →
        ScrFrame scr scr_c 4002 4138 →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
        (∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
          ScrFrame scr_c scr' out_off.toNat (out_off.toNat + 2) →
          (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
            array (t := i32) h.scratch_buf scr' ⋆ R) m' →
          Qc (ok, ()) m') →
        Γ "kissat_get_ternary_clause" [i64, i32, i32, i32] [.bool]
          (hp, lit_c, cr, out_off, ()) m_c Qc Xc := by
      intro cr out_off scr_c m_c Qc Xc hex hnb_c hoo hf hm_c hQc
      refine hGetCall lit_c cr out_off scr_c m_c Qc Xc (by simp [lit_c, hnb]) ?_ hnb_c hoo
        hf hm_c hQc
      rcases hex with ⟨i, hi, hcr⟩
      refine ⟨i, by cases neg <;> exact hi, ?_⟩
      cases neg <;> simpa [lit_off] using hcr
    refine ite_side_count_wp Γ h hp ar vals scr R lit_off lit_n m0 Q X _
      hscr_ge hlit_n_le hlit_off_cases hm0 hQ ?_
    intro scr_init m_s hfr_init hm_init
    refine ite_side_i0_loop_wp Γ h hp ar vals scr scr_init R lit_c lit_off lit_n
      m_s Q X _ hGetLit hscr_ge hlit_n_le hlit_off_cases hfr_init hm_init hQ ?_
    intro i0 a0 a1 scr1 m1 J0 hi0_lt hi0_1_lt hfr1 hm1 hJ0
    sym => fsteps_nogrp; ftactic =>
    refine ite_side_i1_loop_wp Γ h hp ar vals scr scr1 R lit_c lit_off lit_n
      i0 m1 Q X J0 _ hGetLit hscr_ge hlit_n_le hlit_off_cases hi0_1_lt hfr1 hm1 hJ0 ?_
    intro i1 b0 b1 scr3 m3 J1 hi1_lt hfr3 hm3 hJ1
    refine ite_side_pair_wp Γ h hp ar vals scr scr3 R opp_c opp_off opp_n a0 a1 b0 b1
      m3 Q X J1 _
      (fun x y scr_c m_c Qc Xc hf hm_c hQc =>
        hMatchCall opp_c x y scr_c m_c Qc Xc (by simp [opp_c, lit_c, hnb]) hf hm_c hQc)
      hfr3 hm3 hJ1 ?_
    intro m0_res m1_res scr5 m5 hfr5 hm0_lt hm1_lt hm5
    dsimp only
    exact ite_side_hit_wp Γ h hp ar vals scr scr5 R lit_mask opp_mask i0 i1
      (m0_res &&& 0x7FFFFFFF#32) (m1_res &&& 0x7FFFFFFF#32) m0_res m1_res m5 Q X
      hfr5 hscr_ge hlit_mask_cases hopp_mask_cases
      (Nat.lt_of_lt_of_le hi0_lt hlit_n_le) (Nat.lt_of_lt_of_le hi1_lt hlit_n_le)
      (by omega) (by omega) hm5 hQ }

/-- Canonical FrameCalc WP proof for `kissat_find_ite_gate_side`. -/
public theorem kissat_find_ite_gate_side_wp (Γ : Env)
    (hGet : Γ.Has "kissat_get_ternary_clause" getTernaryClauseSpec)
    (hMatch : Γ.Has "kissat_match_ternary_clause" matchTernaryClauseSpec) :
    ∀ a m Q X, findIteGateSideSpec a m Q X →
      Func.wp Γ kissat_find_ite_gate_side_body a m Q X := by
  rintro ⟨hp, v, np, nn, neg, ⟨⟩⟩ m0 Q X
    ⟨h, ar, scr, vals, nv, R, hvals, _hnv, _hv, hscr, hnp, hnn, hp_ok, hn_ok, hm0, hQ⟩
  have hscr_ge : 16384 ≤ scr.length := hscr
  have hnp_le : np.toNat ≤ 2001 := hnp
  have hnn_le : nn.toNat ≤ 2001 := hnn
  have hlit_ok : ∀ i < (if neg then nn else np).toNat,
      GateEntryOk ar nv (scr[(if neg then 2001 else 0) + i]?.getD 0#32) := by
    intro i hi; cases neg
    · simpa [gatesM8Ite] using hp_ok i (by simpa using hi)
    · simpa [gatesM8Ite] using hn_ok i (by simpa using hi)
  have hopp_ok : ∀ j < (if neg then np else nn).toNat,
      GateEntryOk ar nv (scr[(if neg then 0#32 else 2001#32).toNat + j]?.getD 0#32) := by
    intro j hj; cases neg
    · simpa [gatesM8Ite] using hn_ok j (by simpa using hj)
    · simpa [gatesM8Ite] using hp_ok j (by simpa using hj)
  have hopp_win : (if neg then 0#32 else 2001#32).toNat + (if neg then np else nn).toNat ≤
      4002 := by
    cases neg <;> simp <;> omega
  have hon_le : (if neg then np else nn).toNat ≤ 2001 := by cases neg <;> simp <;> omega
  exact kissat_find_ite_gate_side_wp_framed Γ hp v np nn neg m0 Q X h ar vals scr R
    hscr_ge hnp_le hnn_le hm0
    (fun v_lit cr out_off scr_c m_c Qc Xc _ ⟨i, hi, hcr⟩ hnb hoo hf hm_c hQc =>
      hGet (hp, v_lit, cr, out_off, ()) m_c Qc Xc
        ⟨h, ar, vals, scr_c, nv, R, hvals,
          gateEntry_clause_ok (hcr ▸ hlit_ok i hi) hnb,
          by rw [hf.1]; rcases hoo with rfl | rfl <;> (simp; omega),
          by rcases hoo with rfl | rfl <;> decide,
          hm_c, hQc⟩)
    (fun opp_lit x y scr_c m_c Qc Xc _ hf hm_c hQc =>
      hMatch (hp, opp_lit, x, y, if neg then 0#32 else 2001#32, if neg then np else nn, ())
        m_c Qc Xc
        ⟨h, ar, scr_c, vals, nv, R, hvals, by rw [hf.1]; exact hscr_ge,
          hopp_win, hon_le,
          fun j hj => by
            have hj4 : (if neg then 0#32 else 2001#32).toNat + j < 4002 := by omega
            rw [scrFrame_get_lo hf (Nat.lt_of_lt_of_le hj4 (by omega)) hj4]
            exact hopp_ok j hj,
          hm_c, hQc⟩)
    hQ

end LeanQbe.T.Examples.Kissat.Proofs.Gates
