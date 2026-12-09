/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_bve_get_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_match_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_ite_gate_side
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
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
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Src.Gates

private theorem bv32_ite_idx_mul4 (off idx : BitVec 32)
    (hoff : off = 0#32 ∨ off = 2001#32) (hi : idx.toNat < 2001) :
    (((off + idx).setWidth 64) * 4#64).toNat / 4 = off.toNat + idx.toNat := by grind

private theorem bv32_ite_add_toNat (off idx : BitVec 32)
    (hoff : off = 0#32 ∨ off = 2001#32) (hi : idx.toNat < 2001) :
    (off + idx).toNat = off.toNat + idx.toNat := by grind

private theorem bv32_ite_mask_mul4 (base idx : BitVec 32)
    (hb : base = 4002#32 ∨ base = 4066#32) (hi : idx.toNat < 2001) :
    (((base + (idx >>> (5 : Nat))).setWidth 64) * 4#64).toNat / 4 =
      base.toNat + idx.toNat / 32 := by grind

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
    n.toNat - (x + 1#32).toNat < n.toNat - x.toNat := by grind

private theorem bv32_of_succ_lt {x n : BitVec 32} (hle : x.toNat ≤ n.toNat)
    (hx : (x + 1#32).toNat < n.toNat) (hn : n.toNat ≤ 2001) :
    x.toNat < n.toNat ∧ (x + 1#32).toNat = x.toNat + 1 ∧ (x + 1#32).toNat ≤ n.toNat ∧
    n.toNat - (x + 1#32).toNat < n.toNat - x.toNat := by grind

private def iteRestArrs : List ArrayFieldTag :=
  [.arena, .values, .flags, .watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .sim_sig]

private theorem arrSet_bveElim_ite_split (h : FullHdr) (vs : ArrVals) :
    ArrSet h bveElimClauseArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h iteRestArrs vs) := by
  rw [bveElimClauseArrs, iteRestArrs]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp]
  funext m
  exact propext ⟨fun hm => by framecalc, fun hm => by framecalc⟩

private theorem gatesBveHdrRel_scr {h h' : FullHdr} (hr : GatesBveHdrRel h h') :
    h'.scratch_buf = h.scratch_buf ∧ h'.cur_vars = h.cur_vars ∧
    h'.wlen = h.wlen ∧ h'.scratch_cap = h.scratch_cap := by
  rcases hr with ⟨ag, ni, nr, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

private structure IteState (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (np nn : BitVec 32)
    (R : Mem 64 → Prop) (hc : FullHdr) (vsc : ArrVals) (mc : Mem 64) : Prop where
  hdr_rel : GatesBveHdrRel h hc
  lens : ArrLensOk hc bveElimClauseArrs vsc
  vals_eq : vsc.values = vs.values
  wv_eq : vsc.watch_vec = vs.watch_vec
  ws_eq : vsc.watch_stk = vs.watch_stk
  qs_eq : vsc.q_stamp = vs.q_stamp
  sc_eq : vsc.score = vs.score
  fl_rel : BveFlagsRel vs.values vs.flags vsc.flags
  garb : GateClausesMarkedGarb (ScrMaskNonBinBoth vs.scratch_buf np.toNat nn.toNat)
    vs.arena vsc.arena
  scr_fr : ScrFrame vs.scratch_buf vsc.scratch_buf 4002 4138
  hidx_le : (vsc.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat
  mem : (Eq (hc.At hp) ⋆ array (t := i32) h.scratch_buf vsc.scratch_buf ⋆
    ArrSet hc iteRestArrs vsc ⋆ R) mc

private theorem iteState_set_scr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {np nn : BitVec 32}
    {R : Mem 64 → Prop} {hc : FullHdr} {vsc : ArrVals} {mc : Mem 64}
    (hs : IteState h hp vs np nn R hc vsc mc)
    (scr' : List (BitVec 32)) (hfr' : ScrFrame vs.scratch_buf scr' 4002 4138)
    (hidx' : (scr'[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (mc' : Mem 64)
    (hm' : (Eq (hc.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
      ArrSet hc iteRestArrs vsc ⋆ R) mc') :
    IteState h hp vs np nn R hc (vsc.set .scratch_buf scr') mc' := by
  have hscr_len : vsc.scratch_buf.length = hc.scratch_cap.toNat := hs.lens .scratch_buf (by decide)
  have hlen' : scr'.length = hc.scratch_cap.toNat := (hfr'.1.trans hs.scr_fr.1.symm).trans hscr_len
  have hrest : ArrSet hc iteRestArrs (vsc.set .scratch_buf scr') = ArrSet hc iteRestArrs vsc := by
    refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .scratch_buf := fun heq => by subst heq; exact absurd ha (by decide)
    exact ArrVals.get_set_ne vsc hne scr'
  refine ⟨hs.hdr_rel, fun a ha => ?_,
    hs.vals_eq, hs.wv_eq, hs.ws_eq, hs.qs_eq, hs.sc_eq, hs.fl_rel, hs.garb, hfr', hidx', ?_⟩
  · cases a <;> first
      | exact hlen'
      | exact hs.lens _ ha
  · rw [hrest]; exact hm'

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

private theorem ite_setMaskBit_wp {τ : List Ty} (Γ : Env) (pScr : BitVec 64)
    (scr0 scr : List (BitVec 32)) (R_scr : Mem 64 → Prop) (base idx : BitVec 32)
    (m : Mem 64) (Q : Post τ) (X : XPost) (k : Expr Val Cont τ)
    (hfr0 : ScrFrame scr0 scr 4002 4132) (hsc16 : 16384 ≤ scr0.length)
    (hbase : base = 4002#32 ∨ base = 4066#32) (hidx_lt : idx.toNat < 2001)
    (hm : (array (t := i32) pScr scr ⋆ R_scr) m)
    (hk : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr0 scr' 4002 4132 →
      (array (t := i32) pScr scr' ⋆ R_scr) m' →
      wp Γ Q X k m') :
    wp Γ Q X (m8SetMaskBitVarExpr pScr base idx k) m := by
  have hlen : scr.length = scr0.length := hfr0.1
  have hm_idx := m8_mask_idx_lo base idx hbase hidx_lt
  have hz1 : ((base + (idx >>> (5 : Nat))).setWidth 64).toNat = base.toNat + idx.toNat / 32 := by
    grind
  have hz2 : (((base + (idx >>> (5 : Nat))).setWidth 64) * 4#64).toNat / 4 =
      base.toNat + idx.toNat / 32 := by grind
  have hoff_lt : (base + (idx >>> (5 : Nat))).toNat < scr.length := by grind
  unfold m8SetMaskBitVarExpr
  sym => fsteps_nogrp; ftactic =>
  rename_i m' scr' hscr' _ hm'
  refine hk scr' m' (scrFrame_trans hfr0 (by
    rw [hscr']; exact scrFrame_set hm_idx.2.1 (Nat.lt_trans hm_idx.2.2 (by decide)))) hm'

private theorem ite_side_hit_wp (Γ : Env) (pScr : BitVec 64)
    (scr scr0 : List (BitVec 32)) (R_scr : Mem 64 → Prop)
    (litMask oppMask i0 i1 j0 j1 r0 r1 : BitVec 32) (m0 : Mem 64) (Q : Post [.bool]) (X : XPost)
    (hfr0 : ScrFrame scr scr0 4002 4138) (hsc16 : 16384 ≤ scr.length)
    (hlm_k : litMask = 4002#32 ∨ litMask = 4066#32)
    (hom_k : oppMask = 4002#32 ∨ oppMask = 4066#32)
    (hi0_lt : i0.toNat < 2001) (hi1_lt : i1.toNat < 2001)
    (hj0_lt : j0.toNat < 2001) (hj1_lt : j1.toNat < 2001)
    (hm0 : (array (t := i32) pScr scr0 ⋆ R_scr) m0)
    (hQ : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr scr' 4002 4138 → scr'[4133]? = scr0[4133]? →
      (array (t := i32) pScr scr' ⋆ R_scr) m' →
      Q (ok, ()) m') :
    wp Γ Q X (iteHitExpr pScr litMask oppMask i0 i1 j0 j1 r0 r1) m0 := by
  unfold iteHitExpr
  refine ite_setMaskBit_wp Γ pScr scr0 scr0 R_scr litMask i0 m0 Q X _
    (scrFrame_refl scr0 4002 4132) (by rw [hfr0.1]; exact hsc16) hlm_k hi0_lt hm0 ?_
  intro scr1 m1 hfr1 hm1
  refine ite_setMaskBit_wp Γ pScr scr0 scr1 R_scr litMask i1 m1 Q X _
    hfr1 (by rw [hfr0.1]; exact hsc16) hlm_k hi1_lt hm1 ?_
  intro scr2 m2 hfr2 hm2
  refine ite_setMaskBit_wp Γ pScr scr0 scr2 R_scr oppMask j0 m2 Q X _
    hfr2 (by rw [hfr0.1]; exact hsc16) hom_k hj0_lt hm2 ?_
  intro scr3 m3 hfr3 hm3
  refine ite_setMaskBit_wp Γ pScr scr0 scr3 R_scr oppMask j1 m3 Q X _
    hfr3 (by rw [hfr0.1]; exact hsc16) hom_k hj1_lt hm3 ?_
  intro scr4 m4 hfr4 hm4
  unfold iteFinishExpr
  have hlen4 : scr4.length = scr0.length := hfr4.1
  have h4130_eq : (((4130#32).setWidth 64) * 4#64).toNat / 4 = 4130 := by bv_omega
  have h4130_lt : 4130 < scr4.length := by rw [hlen4, hfr0.1]; omega
  sym => fsteps_nogrp; ftactic =>
  rename_i m_p pk_p pk_hp _ _
  have hfr_p : ScrFrame scr0 pk_p 4002 4132 :=
    scrFrame_trans hfr4 (by rw [pk_hp]; exact scrFrame_set (by decide) (by decide))
  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
    (fun x => (x, ())) (fun _ => True) ?_ ?_
  · intro J tag _; rw [Blocks.get_here]
    have hlen_p : pk_p.length = scr0.length := hfr_p.1
    have h4131_eq : (((4131#32).setWidth 64) * 4#64).toNat / 4 = 4131 := by bv_omega
    have h4131_lt : 4131 < pk_p.length := by rw [hlen_p, hfr0.1]; omega
    sym => fsteps_nogrp; ftactic =>
    rename_i m_f pk_f pk_hf _ _
    have hfr_f : ScrFrame scr0 pk_f 4002 4132 :=
      scrFrame_trans hfr_p (by rw [pk_hf]; exact scrFrame_set (by decide) (by decide))
    have h4133_eq : pk_f[4133]? = scr0[4133]? :=
      hfr_f.2 4133 (by rw [hfr0.1]; omega) (Or.inr (by decide))
    exact hQ true pk_f m_f (scrFrame_trans_sub hfr0 hfr_f (by decide) (by decide))
      h4133_eq (by framecalc)
  · intro J hJ
    sym => fsteps_nogrp <;> (ftactic => first | trivial | exact hJ _ trivial)

private def iteSwapExpr (a0 b0 b1 : BitVec 32)
    (body : Tup Val [i32, i32] → Expr Val Cont [.bool]) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons body Blocks.nil)
    (fun Js =>
      Expr.let_ ⟨OpCode.lshr i32, (Arg.var a0, Arg.imm 1, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.lshr i32, (Arg.var b1, Arg.imm 1, ())⟩ fun p_1 =>
      Expr.let_ ⟨OpCode.eq i32, (Arg.var p.fst, Arg.var p_1.fst, ())⟩ fun p =>
      Expr.jnz (Arg.var p.fst) (Expr.jump Js.1 (Arg.var b1, Arg.var b0, ()))
        (Expr.jump Js.1 (Arg.var b0, Arg.var b1, ())))

private theorem ite_side_swap_wp (Γ : Env) (Q : Post [.bool]) (X : XPost)
    (a0 b0 b1 : BitVec 32) (m : Mem 64)
    (body : Tup Val [i32, i32] → Expr Val Cont [.bool])
    (hBody : ∀ (ib2 ic2 : BitVec 32), wp Γ Q X (body (ib2, ic2, ())) m) :
    wp Γ Q X (iteSwapExpr a0 b0 b1 body) m := by
  unfold iteSwapExpr
  refine wp_join_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
    (fun p => (p.1, p.2, ())) (fun _ => True) ?_ ?_
  · rintro _ ⟨ib2, ic2⟩ _; rw [Blocks.get_here]; exact hBody ib2 ic2
  · intro J hJ; sym =>
    fsteps_nogrp <;> (ftactic => first | trivial | exact hJ (_, _) trivial)

private def iteMatchTailExpr (hp : BitVec 64) (opp opp_off opp_n : BitVec 32)
    (a0 a1 ib2 ic2 : BitVec 32) (J_ret : Cont [])
    (hit : Tup Val [i32] → Tup Val [i32] → Tup Val [i32] → Tup Val [i32] →
      Expr Val Cont [.bool]) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump J_ret ()) Blocks.nil)
    fun Js =>
    Expr.let_ ⟨OpCode.lshr i32, (Arg.var a1, Arg.imm 1, ())⟩ fun p_1 =>
    Expr.let_ ⟨OpCode.lshr i32, (Arg.var ic2, Arg.imm 1, ())⟩ fun p_2 =>
    Expr.let_ ⟨OpCode.ne i32, (Arg.var p_1.fst, Arg.var p_2.fst, ())⟩ fun p_3 =>
    Expr.jnz (Arg.var p_3.fst)
      (Expr.let_ ⟨OpCode.xor i32, (Arg.var ib2, Arg.imm 1, ())⟩ fun p_4 =>
       Expr.let_ ⟨OpCode.eq i32, (Arg.var a0, Arg.var p_4.fst, ())⟩ fun p_5 =>
       Expr.jnz (Arg.var p_5.fst)
         (Expr.let_ ⟨OpCode.xor i32, (Arg.var a1, Arg.imm 1, ())⟩ fun p_6 =>
          Expr.call (as := [i64, i32, i32, i32, i32, i32])
            "kissat_match_ternary_clause"
            (Arg.var hp, Arg.var opp, Arg.var a0, Arg.var p_6.fst,
             Arg.var opp_off, Arg.var opp_n, ()) fun (p_7 : Tup Val [i32]) =>
          Expr.group (sig := [[]]) (rs := [.bool])
            (fun _ => Blocks.cons (fun _ => Expr.jump Js.1 ()) Blocks.nil)
            fun Js =>
            Expr.let_ ⟨OpCode.ne i32, (Arg.var p_7.fst, Arg.imm 4294967295, ())⟩ fun p_8 =>
            Expr.jnz (Arg.var p_8.fst)
              (Expr.let_ ⟨OpCode.xor i32, (Arg.var a0, Arg.imm 1, ())⟩ fun p_9 =>
               Expr.let_ ⟨OpCode.xor i32, (Arg.var ic2, Arg.imm 1, ())⟩ fun p =>
               Expr.call (as := [i64, i32, i32, i32, i32, i32])
                 "kissat_match_ternary_clause"
                 (Arg.var hp, Arg.var opp, Arg.var p_9.fst, Arg.var p.fst,
                  Arg.var opp_off, Arg.var opp_n, ()) fun (p : Tup Val [i32]) =>
               Expr.group (sig := [[]]) (rs := [.bool])
                 (fun _ => Blocks.cons (fun _ => Expr.jump Js.1 ()) Blocks.nil) fun Js =>
                 Expr.let_ ⟨OpCode.ne i32, (Arg.var p.fst, Arg.imm 4294967295, ())⟩ fun p_10 =>
                 Expr.jnz (Arg.var p_10.fst)
                   (Expr.let_ ⟨OpCode.and i32, (Arg.var p_7.fst, Arg.imm 2147483647, ())⟩
                     fun p_11 =>
                    Expr.let_ ⟨OpCode.and i32, (Arg.var p.fst, Arg.imm 2147483647, ())⟩
                      fun p_12 =>
                    Expr.let_ ⟨OpCode.ne i32, (Arg.var p_11.fst, Arg.var p_12.fst, ())⟩
                      fun p_13 =>
                    Expr.jnz (Arg.var p_13.fst)
                      (hit p_7 p p_11 p_12)
                      (Expr.jump Js.1 ()))
                   (Expr.jump Js.1 ()))
              (Expr.jump Js.1 ()))
         (Expr.jump Js.1 ()))
      (Expr.jump Js.1 ())

private theorem ite_side_match_wp (Γ : Env)
    (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (np nn : BitVec 32)
    (R : Mem 64 → Prop) (opp opp_off opp_n : BitVec 32)
    (a0 a1 ib2 ic2 : BitVec 32) (hc3 : FullHdr) (vsc3 : ArrVals)
    (m3 : Mem 64) (Q : Post [.bool]) (X : XPost) (J1 : Cont [])
    (hit : Tup Val [i32] → Tup Val [i32] → Tup Val [i32] → Tup Val [i32] →
      Expr Val Cont [.bool])
    (hMatchCall : ∀ (x y : BitVec 32) (hc_c : FullHdr) (vsc_c : ArrVals) (mc : Mem 64)
      (Qc : Post [i32]) (Xc : XPost),
      IteState h hp vs np nn R hc_c vsc_c mc →
      (∀ (r : BitVec 32) (hc' : FullHdr) (vsc' : ArrVals) (mc' : Mem 64),
        IteState h hp vs np nn R hc' vsc' mc' →
        (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < opp_n.toNat) →
        Qc (r, ()) mc') →
      Γ "kissat_match_ternary_clause" [i64, i32, i32, i32, i32, i32] [i32]
        (hp, opp, x, y, opp_off, opp_n, ()) mc Qc Xc)
    (hst3 : IteState h hp vs np nn R hc3 vsc3 m3)
    (hJ1 : ∀ m', (∃ hc_j vsc_j, IteState h hp vs np nn R hc_j vsc_j m') → J1 () m')
    (hHit : ∀ (m0_res m1_res : BitVec 32) (hc5 : FullHdr) (vsc5 : ArrVals) (m5 : Mem 64),
      IteState h hp vs np nn R hc5 vsc5 m5 →
      (m0_res &&& 0x7FFFFFFF#32).toNat < opp_n.toNat →
      (m1_res &&& 0x7FFFFFFF#32).toNat < opp_n.toNat →
      wp Γ Q X (hit (m0_res, ()) (m1_res, ())
        (m0_res &&& 0x7FFFFFFF#32, ()) (m1_res &&& 0x7FFFFFFF#32, ())) m5) :
    wp Γ Q X (iteMatchTailExpr hp opp opp_off opp_n a0 a1 ib2 ic2 J1 hit) m3 := by
  unfold iteMatchTailExpr
  refine wp_join0 (fun m_no => ∃ hc_no vsc_no, IteState h hp vs np nn R hc_no vsc_no m_no) ?_ ?_
  { rintro _ m_no ⟨hc_no, vsc_no, hst_no⟩
    rw [Blocks.get_here]
    sym => fsteps_nogrp; ftactic => exact ⟨hc_no, vsc_no, hst_no⟩ }
  intro J_no hJ_no
  sym =>
    fsteps_nogrp
    · ftactic => {
    refine wp_call_of_spec _ _ (hMatchCall _ _ hc3 vsc3 m3 _ X hst3 ?_)
    intro m0_res hc4 vsc4 m4 hst4 hm0_bd
    refine wp_join0
      (fun m_no => ∃ hc_no vsc_no, IteState h hp vs np nn R hc_no vsc_no m_no) ?_ ?_
    { rintro _ m_no ⟨hc_no, vsc_no, hst_no⟩
      rw [Blocks.get_here]
      sym => fsteps_nogrp; ftactic => exact ⟨hc_no, vsc_no, hst_no⟩ }
    intro J_m0 hJ_m0
    sym =>
      fsteps_nogrp
      · ftactic => {
      have hm0_lt : (m0_res &&& 0x7FFFFFFF#32).toNat < opp_n.toNat :=
        hm0_bd.resolve_left (by assumption)
      refine wp_call_of_spec _ _ (hMatchCall _ _ hc4 vsc4 m4 _ X hst4 ?_)
      intro m1_res hc5 vsc5 m5 hst5 hm1_bd
      refine wp_join0
        (fun m_no => ∃ hc_no vsc_no, IteState h hp vs np nn R hc_no vsc_no m_no) ?_ ?_
      { rintro _ m_no ⟨hc_no, vsc_no, hst_no⟩
        rw [Blocks.get_here]
        sym => fsteps_nogrp; ftactic => exact ⟨hc_no, vsc_no, hst_no⟩ }
      intro J_m1 hJ_m1
      sym =>
        fsteps_nogrp
        · ftactic => {
        have hm1_lt : (m1_res &&& 0x7FFFFFFF#32).toNat < opp_n.toNat :=
          hm1_bd.resolve_left (by assumption)
        exact hHit m0_res m1_res hc5 vsc5 m5 hst5 hm0_lt hm1_lt }
        · ftactic => exact ⟨hc5, vsc5, hst5⟩
        · ftactic => exact ⟨hc5, vsc5, hst5⟩ }
      · ftactic => exact ⟨hc4, vsc4, hst4⟩ }
    · ftactic => exact ⟨hc3, vsc3, hst3⟩
    · ftactic => exact ⟨hc3, vsc3, hst3⟩

private theorem ite_side_pair_wp (Γ : Env)
    (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (np nn : BitVec 32)
    (R : Mem 64 → Prop) (opp opp_off opp_n a0 a1 b0 b1 : BitVec 32)
    (hc3 : FullHdr) (vsc3 : ArrVals) (m3 : Mem 64)
    (Q : Post [.bool]) (X : XPost) (J1 : Cont [])
    (hit : Tup Val [i32] → Tup Val [i32] → Tup Val [i32] → Tup Val [i32] →
      Expr Val Cont [.bool])
    (hMatchCall : ∀ (x y : BitVec 32) (hc_c : FullHdr) (vsc_c : ArrVals) (mc : Mem 64)
      (Qc : Post [i32]) (Xc : XPost),
      IteState h hp vs np nn R hc_c vsc_c mc →
      (∀ (r : BitVec 32) (hc' : FullHdr) (vsc' : ArrVals) (mc' : Mem 64),
        IteState h hp vs np nn R hc' vsc' mc' →
        (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < opp_n.toNat) →
        Qc (r, ()) mc') →
      Γ "kissat_match_ternary_clause" [i64, i32, i32, i32, i32, i32] [i32]
        (hp, opp, x, y, opp_off, opp_n, ()) mc Qc Xc)
    (hst3 : IteState h hp vs np nn R hc3 vsc3 m3)
    (hJ1 : ∀ m', (∃ hc_j vsc_j, IteState h hp vs np nn R hc_j vsc_j m') → J1 () m')
    (hHit : ∀ (m0_res m1_res : BitVec 32) (hc5 : FullHdr) (vsc5 : ArrVals) (m5 : Mem 64),
      IteState h hp vs np nn R hc5 vsc5 m5 →
      (m0_res &&& 0x7FFFFFFF#32).toNat < opp_n.toNat →
      (m1_res &&& 0x7FFFFFFF#32).toNat < opp_n.toNat →
      wp Γ Q X (hit (m0_res, ()) (m1_res, ())
        (m0_res &&& 0x7FFFFFFF#32, ()) (m1_res &&& 0x7FFFFFFF#32, ())) m5) :
    wp Γ Q X (iteSwapExpr a0 b0 b1 (fun q =>
      iteMatchTailExpr hp opp opp_off opp_n a0 a1 q.1 q.2.fst J1 hit)) m3 := by
  refine ite_side_swap_wp Γ Q X a0 b0 b1 m3 _ ?_
  intro ib2 ic2
  exact ite_side_match_wp Γ h hp vs np nn R opp opp_off opp_n
    a0 a1 ib2 ic2 hc3 vsc3 m3 Q X J1 hit hMatchCall hst3 hJ1 hHit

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
                 Expr.call (as := [i64, i32, i32, i32]) "kissat_bve_get_ternary_clause"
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
    (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (np nn : BitVec 32)
    (R : Mem 64 → Prop) (lit lit_off lit_n i0 : BitVec 32) (hc1 : FullHdr) (vsc1 : ArrVals)
    (m1 : Mem 64) (Q : Post [.bool]) (X : XPost) (J0 : Cont [])
    (inner : Tup Val [i32] → Val i32 → Val i32 → Tup Cont [[]] → Expr Val Cont [.bool])
    (hGetCall : ∀ (cr out_off : BitVec 32) (hc_c : FullHdr) (vsc_c : ArrVals) (m_c : Mem 64)
      (Qc : Post [.bool]) (Xc : XPost),
      (∃ i < lit_n.toNat, vs.scratch_buf[lit_off.toNat + i]?.getD 0#32 = cr) →
      (cr &&& 0x80000000#32) = 0#32 →
      out_off = 4134#32 ∨ out_off = 4136#32 →
      IteState h hp vs np nn R hc_c vsc_c m_c →
      (∀ (ok : Bool) (hc' : FullHdr) (vsc' : ArrVals) (m' : Mem 64),
        IteState h hp vs np nn R hc' vsc' m' →
        Qc (ok, ()) m') →
      Γ "kissat_bve_get_ternary_clause" [i64, i32, i32, i32] [.bool]
        (hp, lit, cr, out_off, ()) m_c Qc Xc)
    (hscr_ge : 16384 ≤ vs.scratch_buf.length) (hlit_n_le : lit_n.toNat ≤ 2001)
    (hlit_off_cases : lit_off = 0#32 ∨ lit_off = 2001#32)
    (hi0_1_lt : (i0 + 1#32).toNat < lit_n.toNat)
    (hst1 : IteState h hp vs np nn R hc1 vsc1 m1)
    (hJ0 : ∀ m', (∃ hc_j vsc_j, IteState h hp vs np nn R hc_j vsc_j m') → J0 () m')
    (hInner : ∀ (i1 b0 b1 : BitVec 32) (hc3 : FullHdr) (vsc3 : ArrVals) (m3 : Mem 64)
      (J1 : Cont []),
      i1.toNat < lit_n.toNat → IteState h hp vs np nn R hc3 vsc3 m3 →
      (∀ m', (∃ hc_j vsc_j, IteState h hp vs np nn R hc_j vsc_j m') → J1 () m') →
      wp Γ Q X (inner (i1, ()) b0 b1 (J1, ())) m3) :
    wp Γ Q X (iteI1LoopExpr h.scratch_buf hp lit lit_off lit_n i0 J0 inner) m1 := by
  unfold iteI1LoopExpr
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × FullHdr × ArrVals)
    (fun st => (st.1, ())) (fun st => lit_n.toNat - st.1.toNat)
    (fun (i1, hc2, vsc2) m_i1 =>
      i1.toNat ≤ lit_n.toNat ∧ IteState h hp vs np nn R hc2 vsc2 m_i1) ?_ ?_
  { intro L1 hL1
    sym => fsteps_nogrp; ftactic => exact hL1 (i0 + 1#32, hc1, vsc1) m1 ⟨by bv_omega, hst1⟩ }
  rintro L1 ⟨i1, hc2, vsc2⟩ m_i1 ⟨hi1_le, hst2⟩ hRec1
  rw [Blocks.get_here]; dsimp only
  have hm_i1 := hst2.mem
  have hfr2 := hst2.scr_fr
  have hlen2 : vsc2.scratch_buf.length = vs.scratch_buf.length := hfr2.1
  have h4132_m2 := bv32_ite_imm_mul4 4132#32 (by decide)
  have h4132_2 : 4132 < vsc2.scratch_buf.length := by omega
  sym =>
    fsteps_nogrp
    · ftactic => {
    have hi1_lt : i1.toNat < lit_n.toNat := by assumption
    have hsc_i1 := bv32_ite_idx_mul4 lit_off i1 hlit_off_cases (by omega)
    have hadd1 := bv32_ite_add_toNat lit_off i1 hlit_off_cases (by omega)
    have hi1_sc : lit_off.toNat + i1.toNat < vsc2.scratch_buf.length := by grind
    sym => fsteps_nogrp; ftactic => {
    refine wp_join0 (fun m_j1 => ∃ hc_j1 vsc_j1, IteState h hp vs np nn R hc_j1 vsc_j1 m_j1) ?_ ?_
    { rintro J1 m_j1 ⟨hc_j1, vsc_j1, hst_j1⟩
      rw [Blocks.get_here]
      sym => fsteps_nogrp; ftactic =>
      exact hRec1 (i1 + 1#32, hc_j1, vsc_j1) m_j1 (by bv_omega) ⟨by bv_omega, hst_j1⟩ }
    intro J1 hJ1
    sym =>
      fsteps_nogrp
      · ftactic => {
      have hmod1 : (lit_off.toNat + i1.toNat) % 2 ^ 32 = lit_off.toNat + i1.toNat := by grind
      have hw1_nb : (vsc2.scratch_buf[lit_off.toNat + i1.toNat]'hi1_sc &&&
          0x80000000#32) = 0#32 := by
        have hc1 : vsc2.scratch_buf[(lit_off.toNat + i1.toNat) % 2 ^ 32] &&&
            0x80000000#32 = 0#32 := by
          assumption
        simpa only [hmod1] using hc1
      have hw1_eq : vs.scratch_buf[lit_off.toNat + i1.toNat]?.getD 0#32 =
          vsc2.scratch_buf[lit_off.toNat + i1.toNat]'hi1_sc := by
        rw [← scrFrame_get_lo hfr2 (by omega) (by grind),
          getElem?_getD_eq vsc2.scratch_buf hi1_sc 0#32]
      have hw1_bv : (vsc2.scratch_buf[(lit_off + i1).toNat]'(by rw [hadd1]; exact hi1_sc)) =
          vsc2.scratch_buf[lit_off.toNat + i1.toNat]'hi1_sc := by simp only [hadd1]
      refine wp_call_of_spec _ _ (hGetCall _ _ hc2 vsc2 m_i1 _ X
        ⟨i1.toNat, hi1_lt, by rw [hw1_bv]; exact hw1_eq⟩ (by rw [hw1_bv]; exact hw1_nb)
        (Or.inr rfl) hst2 ?_)
      intro ok_g1 hc3 vsc3 m3 hst3
      have hm3 := hst3.mem
      have hlen3 : vsc3.scratch_buf.length = vs.scratch_buf.length := hst3.scr_fr.1
      sym =>
        fsteps_nogrp
        · ftactic => {
        have h4136 := bv32_ite_imm_mul4 4136#32 (by decide)
        have h4137 := bv32_ite_add4136_1_mul4
        have h4136_lt : 4136 < vsc3.scratch_buf.length := by omega
        have h4137_lt : 4137 < vsc3.scratch_buf.length := by omega
        sym => fsteps_nogrp; ftactic =>
        exact hInner i1 _ _ hc3 vsc3 m3 J1 hi1_lt hst3 hJ1 }
        · ftactic => exact ⟨hc3, vsc3, hst3⟩ }
      · ftactic => exact ⟨hc2, vsc2, hst2⟩ } }
    · ftactic => exact ⟨hc2, vsc2, hst2⟩
    · ftactic => exact ⟨hc2, vsc2, hst2⟩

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
                (Expr.call (as := [i64, i32, i32, i32]) "kissat_bve_get_ternary_clause"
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
    (h : FullHdr) (hp : BitVec 64) (vs vs_init : ArrVals) (np nn : BitVec 32)
    (R : Mem 64 → Prop) (lit lit_off lit_n : BitVec 32)
    (m_s : Mem 64) (Q : Post [.bool]) (X : XPost)
    (inner : Tup Val [i32] → Val i32 → Val i32 → Tup Cont [[]] → Expr Val Cont [.bool])
    (hGetCall : ∀ (cr out_off : BitVec 32) (hc_c : FullHdr) (vsc_c : ArrVals) (m_c : Mem 64)
      (Qc : Post [.bool]) (Xc : XPost),
      (∃ i < lit_n.toNat, vs.scratch_buf[lit_off.toNat + i]?.getD 0#32 = cr) →
      (cr &&& 0x80000000#32) = 0#32 →
      out_off = 4134#32 ∨ out_off = 4136#32 →
      IteState h hp vs np nn R hc_c vsc_c m_c →
      (∀ (ok : Bool) (hc' : FullHdr) (vsc' : ArrVals) (m' : Mem 64),
        IteState h hp vs np nn R hc' vsc' m' →
        Qc (ok, ()) m') →
      Γ "kissat_bve_get_ternary_clause" [i64, i32, i32, i32] [.bool]
        (hp, lit, cr, out_off, ()) m_c Qc Xc)
    (hscr_ge : 16384 ≤ vs.scratch_buf.length) (hlit_n_le : lit_n.toNat ≤ 2001)
    (hlit_off_cases : lit_off = 0#32 ∨ lit_off = 2001#32)
    (hst_init : IteState h hp vs np nn R h vs_init m_s)
    (hQ : ∀ (ok : Bool) (hc' : FullHdr) (vsc' : ArrVals) (m' : Mem 64),
      IteState h hp vs np nn R hc' vsc' m' → Q (ok, ()) m')
    (hInner : ∀ (i0 a0 a1 : BitVec 32) (hc1 : FullHdr) (vsc1 : ArrVals) (m1 : Mem 64)
      (J0 : Cont []),
      i0.toNat < lit_n.toNat → (i0 + 1#32).toNat < lit_n.toNat →
      IteState h hp vs np nn R hc1 vsc1 m1 →
      (∀ m', (∃ hc_j vsc_j, IteState h hp vs np nn R hc_j vsc_j m') → J0 () m') →
      wp Γ Q X (inner (i0, ()) a0 a1 (J0, ())) m1) :
    wp Γ Q X (iteI0LoopExpr h.scratch_buf hp lit lit_off lit_n inner) m_s := by
  unfold iteI0LoopExpr
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × FullHdr × ArrVals)
    (fun st => (st.1, ())) (fun st => lit_n.toNat - st.1.toNat)
    (fun (i0, hc0, vsc0) m_i0 =>
      i0.toNat ≤ lit_n.toNat ∧ IteState h hp vs np nn R hc0 vsc0 m_i0) ?_ ?_
  { intro L0 hL0
    sym => fsteps_nogrp; ftactic => exact hL0 (0#32, h, vs_init) m_s ⟨Nat.zero_le _, hst_init⟩ }
  rintro L0 ⟨i0, hc0, vsc0⟩ m_i0 ⟨hi0_le, hst0⟩ hRec0
  rw [Blocks.get_here]; dsimp only
  have hm_i0 := hst0.mem
  have hfr0 := hst0.scr_fr
  have hlen0 : vsc0.scratch_buf.length = vs.scratch_buf.length := hfr0.1
  have h4132_m := bv32_ite_imm_mul4 4132#32 (by decide)
  have h4132_0 : 4132 < vsc0.scratch_buf.length := by omega
  sym =>
    fsteps_nogrp
    · ftactic => {
    have hi0_1_lt : (i0 + 1#32).toNat < lit_n.toNat := by assumption
    have hi0_inc := bv32_of_succ_lt hi0_le hi0_1_lt hlit_n_le
    have hi0_lt : i0.toNat < lit_n.toNat := hi0_inc.1
    have hsc_i0 := bv32_ite_idx_mul4 lit_off i0 hlit_off_cases (by omega)
    have hadd0 := bv32_ite_add_toNat lit_off i0 hlit_off_cases (by omega)
    have hi0_sc : lit_off.toNat + i0.toNat < vsc0.scratch_buf.length := by grind
    sym => fsteps_nogrp; ftactic => {
    refine wp_join0 (fun m_j0 => ∃ hc_j0 vsc_j0, IteState h hp vs np nn R hc_j0 vsc_j0 m_j0) ?_ ?_
    { rintro J0 m_j0 ⟨hc_j0, vsc_j0, hst_j0⟩
      rw [Blocks.get_here]
      sym => fsteps_nogrp; ftactic =>
      exact hRec0 (i0 + 1#32, hc_j0, vsc_j0) m_j0 hi0_inc.2.2.2 ⟨hi0_inc.2.2.1, hst_j0⟩ }
    intro J0 hJ0
    sym =>
      fsteps_nogrp
      · ftactic => {
      have hmod0 : (lit_off.toNat + i0.toNat) % 2 ^ 32 = lit_off.toNat + i0.toNat := by grind
      have hw0_nb : (vsc0.scratch_buf[lit_off.toNat + i0.toNat]'hi0_sc &&&
          0x80000000#32) = 0#32 := by
        have hc0 : vsc0.scratch_buf[(lit_off.toNat + i0.toNat) % 2 ^ 32] &&&
            0x80000000#32 = 0#32 := by
          assumption
        simpa only [hmod0] using hc0
      have hw0_eq : vs.scratch_buf[lit_off.toNat + i0.toNat]?.getD 0#32 =
          vsc0.scratch_buf[lit_off.toNat + i0.toNat]'hi0_sc := by
        rw [← scrFrame_get_lo hfr0 (by omega) (by grind),
          getElem?_getD_eq vsc0.scratch_buf hi0_sc 0#32]
      have hw0_bv : (vsc0.scratch_buf[(lit_off + i0).toNat]'(by rw [hadd0]; exact hi0_sc)) =
          vsc0.scratch_buf[lit_off.toNat + i0.toNat]'hi0_sc := by simp only [hadd0]
      refine wp_call_of_spec _ _ (hGetCall _ _ hc0 vsc0 m_i0 _ X
        ⟨i0.toNat, hi0_lt, by rw [hw0_bv]; exact hw0_eq⟩ (by rw [hw0_bv]; exact hw0_nb)
        (Or.inl rfl) hst0 ?_)
      intro ok_g0 hc1 vsc1 m1 hst1
      have hm1 := hst1.mem
      have hlen1 : vsc1.scratch_buf.length = vs.scratch_buf.length := hst1.scr_fr.1
      sym =>
        fsteps_nogrp
        · ftactic => {
        have h4134 := bv32_ite_imm_mul4 4134#32 (by decide)
        have h4135 := bv32_ite_add4134_1_mul4
        have h4134_lt : 4134 < vsc1.scratch_buf.length := by omega
        have h4135_lt : 4135 < vsc1.scratch_buf.length := by omega
        sym => fsteps_nogrp; ftactic => {
        exact hInner i0 _ _ hc1 vsc1 m1 J0 hi0_lt hi0_1_lt hst1 hJ0 } }
        · ftactic => exact ⟨hc1, vsc1, hst1⟩ }
      · ftactic => exact ⟨hc0, vsc0, hst0⟩ } }
    · ftactic => exact hQ false hc0 vsc0 m_i0 hst0
    · ftactic => exact hQ false hc0 vsc0 m_i0 hst0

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

private theorem ite_side_count_wp (Γ : Env) (pScr : BitVec 64)
    (scr : List (BitVec 32)) (R_scr : Mem 64 → Prop)
    (lit_off lit_n : BitVec 32) (m0 : Mem 64) (Q : Post [.bool]) (X : XPost)
    (after : Expr Val Cont [.bool])
    (hscr_ge : 16384 ≤ scr.length) (hlit_n_le : lit_n.toNat ≤ 2001)
    (hlit_off_cases : lit_off = 0#32 ∨ lit_off = 2001#32)
    (hm0 : (array (t := i32) pScr scr ⋆ R_scr) m0)
    (hQ : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr scr' 4002 4138 → scr'[4133]? = scr[4133]? →
      (array (t := i32) pScr scr' ⋆ R_scr) m' → Q (ok, ()) m')
    (hAfter : ∀ (scr_init : List (BitVec 32)) (m_s : Mem 64),
      ScrFrame scr scr_init 4002 4138 → scr_init[4133]? = scr[4133]? →
      (array (t := i32) pScr scr_init ⋆ R_scr) m_s →
      wp Γ Q X after m_s) :
    wp Γ Q X (iteCountExpr pScr lit_off lit_n after) m0 := by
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
    have hidx_sc : lit_off.toNat + idx.toNat < scr.length := by grind
    sym => fsteps_nogrp; ftactic => {
    refine wp_join_state_pure (ts := [i64]) (fun x => (x, ())) (fun _ => True) ?_ ?_
    rotate_left; {
      intro _ hJl; sym => fsteps_nogrp <;> (ftactic => first | trivial | exact hJl _ trivial) }
    rintro Jl lc' _; rw [Blocks.get_here]
    have hinc := bv32_succ_of_lt hidx_lt hlit_n_le
    sym => fsteps_nogrp; ftactic =>
    exact hRecl (lc', idx + 1#32) hinc.2.2 hinc.2.1 } }
    · ftactic => exact hQ false scr m0 (scrFrame_refl scr _ _) rfl hm0
    · ftactic => exact hQ false scr m0 (scrFrame_refl scr _ _) rfl hm0
    · ftactic => {
    have h4132 := bv32_ite_imm_mul4 4132#32 (by decide)
    have h4132_lt : 4132 < scr.length := by omega
    let scr_init := scr.set (16528 / 4) 0#32
    have hfr_init : ScrFrame scr scr_init 4002 4138 := scrFrame_set (by decide) (by decide)
    have h4133_init : scr_init[4133]? = scr[4133]? :=
      List.getElem?_set_ne (l := scr) (i := 16528 / 4) (j := 4133) (a := 0#32) (by decide)
    sym => fsteps_nogrp; ftactic => {
    rename_i m_s pk_s pk_hs _ hm_s
    have hm_init : (array (t := i32) pScr scr_init ⋆ R_scr) m_s := by
      rw [show scr_init = pk_s from pk_hs.symm]; framecalc
    exact hAfter scr_init m_s hfr_init h4133_init hm_init } }

/-- Framed FrameCalc WP proof for `kissat_find_ite_gate_side`. -/
private theorem kissat_find_ite_gate_side_wp_framed (Γ : Env)
    (hp : BitVec 64) (v np nn : BitVec 32) (neg : Bool) (m0 : Mem 64)
    (Q : Post [.bool]) (X : XPost) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (hlen : ArrLensOk h bveElimClauseArrs vs) (hcap : 16384 ≤ h.scratch_cap.toNat)
    (hnp : np.toNat ≤ 2001) (hnn : nn.toNat ≤ 2001)
    (hhidx : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hm0 : (Eq (h.At hp) ⋆ ArrSet h bveElimClauseArrs vs ⋆ R) m0)
    (hGetCall : ∀ (v_lit cr out_off : BitVec 32) (hc_c : FullHdr) (vsc_c : ArrVals)
      (m_c : Mem 64) (Qc : Post [.bool]) (Xc : XPost),
      v_lit = ((v <<< (1#32 : BitVec 32)) ||| if neg then 1#32 else 0#32) →
      (∃ i < (if neg then nn else np).toNat,
        vs.scratch_buf[(if neg then 2001 else 0) + i]?.getD 0#32 = cr) →
      (cr &&& 0x80000000#32) = 0#32 →
      out_off = 4134#32 ∨ out_off = 4136#32 →
      IteState h hp vs np nn R hc_c vsc_c m_c →
      (∀ (ok : Bool) (hc' : FullHdr) (vsc' : ArrVals) (m' : Mem 64),
        IteState h hp vs np nn R hc' vsc' m' → Qc (ok, ()) m') →
      Γ "kissat_bve_get_ternary_clause" [i64, i32, i32, i32] [.bool]
        (hp, v_lit, cr, out_off, ()) m_c Qc Xc)
    (hMatchCall : ∀ (opp_lit x y : BitVec 32) (hc_c : FullHdr) (vsc_c : ArrVals)
      (m_c : Mem 64) (Qc : Post [i32]) (Xc : XPost),
      opp_lit = (((v <<< (1#32 : BitVec 32)) ||| if neg then 1#32 else 0#32) ^^^ 1#32) →
      IteState h hp vs np nn R hc_c vsc_c m_c →
      (∀ (r : BitVec 32) (hc' : FullHdr) (vsc' : ArrVals) (m' : Mem 64),
        IteState h hp vs np nn R hc' vsc' m' →
        (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < (if neg then np else nn).toNat) →
        Qc (r, ()) m') →
      Γ "kissat_match_ternary_clause" [i64, i32, i32, i32, i32, i32] [i32]
        (hp, opp_lit, x, y, if neg then 0#32 else 2001#32,
          if neg then np else nn, ()) m_c Qc Xc)
    (hQ : ∀ (ok : Bool) (hc' : FullHdr) (vsc' : ArrVals) (m' : Mem 64),
      IteState h hp vs np nn R hc' vsc' m' →
      Q (ok, ()) m') :
    Func.wp Γ kissat_find_ite_gate_side_body (hp, v, np, nn, neg, ()) m0 Q X := by
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hscr_ge : 16384 ≤ vs.scratch_buf.length := by omega
  have hb_idx : bveHeapIdx h = 4133 := bveHeapIdx_m8 hcap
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
  clear hnp hnn hnp_le hnn_le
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
    · ftactic =>
        exact hQ false h vs m0 ⟨gatesBveHdrRel_refl h, hlen, rfl, rfl, rfl, rfl, rfl,
          bveFlagsRel_refl _ _, gateClausesMarkedGarb_refl _ _, scrFrame_refl _ _ _, hhidx,
          by rw [arrSet_bveElim_ite_split] at hm0; framecalc⟩
    · ftactic =>
        exact hQ false h vs m0 ⟨gatesBveHdrRel_refl h, hlen, rfl, rfl, rfl, rfl, rfl,
          bveFlagsRel_refl _ _, gateClausesMarkedGarb_refl _ _, scrFrame_refl _ _ _, hhidx,
          by rw [arrSet_bveElim_ite_split] at hm0; framecalc⟩
    · ftactic => {
    have hm0_split : (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        (Eq (h.At hp) ⋆ ArrSet h iteRestArrs vs ⋆ R)) m0 := by
      rw [arrSet_bveElim_ite_split] at hm0; framecalc
    have hst0 : IteState h hp vs np nn R h vs m0 :=
      ⟨gatesBveHdrRel_refl h, hlen, rfl, rfl, rfl, rfl, rfl, bveFlagsRel_refl _ _,
        gateClausesMarkedGarb_refl _ _, scrFrame_refl _ _ _, hhidx, by framecalc⟩
    let lit_c : BitVec 32 := (v <<< (1#32 : BitVec 32)) ||| neg_bit
    let opp_c : BitVec 32 := lit_c ^^^ 1#32
    have hGetLit : ∀ (cr out_off : BitVec 32) (hc_c : FullHdr) (vsc_c : ArrVals) (m_c : Mem 64)
        (Qc : Post [.bool]) (Xc : XPost),
        (∃ i < lit_n.toNat, vs.scratch_buf[lit_off.toNat + i]?.getD 0#32 = cr) →
        (cr &&& 0x80000000#32) = 0#32 → out_off = 4134#32 ∨ out_off = 4136#32 →
        IteState h hp vs np nn R hc_c vsc_c m_c →
        (∀ (ok : Bool) (hc' : FullHdr) (vsc' : ArrVals) (m' : Mem 64),
          IteState h hp vs np nn R hc' vsc' m' → Qc (ok, ()) m') →
        Γ "kissat_bve_get_ternary_clause" [i64, i32, i32, i32] [.bool]
          (hp, lit_c, cr, out_off, ()) m_c Qc Xc := by
      intro cr out_off hc_c vsc_c m_c Qc Xc hex hnb_c hoo hf hm_c
      refine hGetCall lit_c cr out_off hc_c vsc_c m_c Qc Xc (by simp [lit_c, hnb]) ?_ hnb_c hoo
        hf hm_c
      rcases hex with ⟨i, hi, hcr⟩
      refine ⟨i, by cases neg <;> exact hi, ?_⟩
      cases neg <;> simpa [lit_off] using hcr
    refine ite_side_count_wp Γ h.scratch_buf vs.scratch_buf
      (Eq (h.At hp) ⋆ ArrSet h iteRestArrs vs ⋆ R) lit_off lit_n m0 Q X _
      hscr_ge hlit_n_le hlit_off_cases hm0_split
      (fun ok scr' m' hfr' h4133' hm' =>
        hQ ok h (vs.set .scratch_buf scr') m' (iteState_set_scr hst0 scr' hfr'
          (by rw [hb_idx, h4133', ← hb_idx]; exact hhidx) m' (by framecalc))) ?_
    intro scr_init m_s hfr_init h4133_init hm_init
    have hst_init := iteState_set_scr hst0 scr_init hfr_init
      (by rw [hb_idx, h4133_init, ← hb_idx]; exact hhidx) m_s (by framecalc)
    refine ite_side_i0_loop_wp Γ h hp vs (vs.set .scratch_buf scr_init) np nn R
      lit_c lit_off lit_n m_s Q X _ hGetLit hscr_ge hlit_n_le hlit_off_cases hst_init hQ ?_
    intro i0 a0 a1 hc1 vsc1 m1 J0 hi0_lt hi0_1_lt hst1 hJ0
    sym => fsteps_nogrp; ftactic =>
    refine ite_side_i1_loop_wp Γ h hp vs np nn R lit_c lit_off lit_n
      i0 hc1 vsc1 m1 Q X J0 _ hGetLit hscr_ge hlit_n_le hlit_off_cases hi0_1_lt hst1 hJ0 ?_
    intro i1 b0 b1 hc3 vsc3 m3 J1 hi1_lt hst3 hJ1
    refine ite_side_pair_wp Γ h hp vs np nn R opp_c opp_off opp_n a0 a1 b0 b1
      hc3 vsc3 m3 Q X J1 _
      (fun x y hc_c vsc_c m_c Qc Xc hf hm_c =>
        hMatchCall opp_c x y hc_c vsc_c m_c Qc Xc (by simp [opp_c, lit_c, hnb]) hf hm_c)
      hst3 hJ1 ?_
    intro m0_res m1_res hc5 vsc5 m5 hst5 hm0_lt hm1_lt
    dsimp only
    have hm5_split : (array (t := i32) h.scratch_buf vsc5.scratch_buf ⋆
        (Eq (hc5.At hp) ⋆ ArrSet hc5 iteRestArrs vsc5 ⋆ R)) m5 := by
      have := hst5.mem; framecalc
    exact ite_side_hit_wp Γ h.scratch_buf vs.scratch_buf vsc5.scratch_buf
      (Eq (hc5.At hp) ⋆ ArrSet hc5 iteRestArrs vsc5 ⋆ R) lit_mask opp_mask i0 i1
      (m0_res &&& 0x7FFFFFFF#32) (m1_res &&& 0x7FFFFFFF#32) m0_res m1_res m5 Q X
      hst5.scr_fr hscr_ge hlit_mask_cases hopp_mask_cases
      (Nat.lt_of_lt_of_le hi0_lt hlit_n_le) (Nat.lt_of_lt_of_le hi1_lt hlit_n_le)
      (by omega) (by omega) hm5_split
      (fun ok scr' m' hfr' h4133' hm' =>
        hQ ok hc5 (vsc5.set .scratch_buf scr') m' (iteState_set_scr hst5 scr' hfr'
          (by rw [hb_idx, h4133', ← hb_idx]; exact hst5.hidx_le) m' (by framecalc))) }

/-- Canonical FrameCalc WP proof for `kissat_find_ite_gate_side`. -/
public theorem kissat_find_ite_gate_side_wp (Γ : Env)
    (hGet : Γ.Has "kissat_bve_get_ternary_clause" bveGetTernaryClauseSpec)
    (hMatch : Γ.Has "kissat_match_ternary_clause" matchTernaryClauseSpec) :
    ∀ a m Q X, findIteGateSideSpec a m Q X →
      Func.wp Γ kissat_find_ite_gate_side_body a m Q X := by
  rintro ⟨hp, v, np, nn, neg, ⟨⟩⟩ m0 Q X
    ⟨h, vs, R, hb, hcap, hlen, hlay, _hv, hnp, hnn, hp_ok, hn_ok, hhidx, hm0, hQ⟩
  have hnp_le : np.toNat ≤ 2001 := hnp
  have hnn_le : nn.toNat ≤ 2001 := hnn
  have hb_idx : bveHeapIdx h = 4133 := bveHeapIdx_m8 hcap
  have hlit_ok : ∀ i < (if neg then nn else np).toNat,
      GateHdrEntryOk vs.arena (vs.scratch_buf[(if neg then 2001 else 0) + i]?.getD 0#32) := by
    intro i hi; cases neg
    · simpa [gatesM8Ite] using hp_ok i (by simpa using hi)
    · simpa [gatesM8Ite] using hn_ok i (by simpa using hi)
  have hopp_ok : ∀ j < (if neg then np else nn).toNat,
      GateHdrEntryOk vs.arena
        (vs.scratch_buf[(if neg then 0#32 else 2001#32).toNat + j]?.getD 0#32) := by
    intro j hj; cases neg
    · simpa [gatesM8Ite] using hn_ok j (by simpa using hj)
    · simpa [gatesM8Ite] using hp_ok j (by simpa using hj)
  have hopp_win : (if neg then 0#32 else 2001#32).toNat + (if neg then np else nn).toNat ≤
      4002 := by
    cases neg <;> simp <;> omega
  have hon_le : (if neg then np else nn).toNat ≤ 2001 := by cases neg <;> simp <;> omega
  refine kissat_find_ite_gate_side_wp_framed Γ hp v np nn neg m0 Q X h vs R hlen hcap
    hnp_le hnn_le hhidx hm0 ?_ ?_ ?_
  · intro v_lit cr out_off hc_c vsc_c m_c Qc Xc _ ⟨i, hi, hcr⟩ hnb hoo hst_c hQc
    have hflds := gatesBveHdrRel_scr hst_c.hdr_rel
    have hbhc : bveHeapIdx hc_c = 4133 := bveHeapIdx_eq_of_hdrRel hst_c.hdr_rel ▸ hb_idx
    have hlay_c : WatchStackLayout hc_c.cur_vars.toNat hc_c.wlen.toNat
        vsc_c.watch_vec vsc_c.watch_stk := by
      rw [hflds.2.1, hflds.2.2.1, hst_c.wv_eq, hst_c.ws_eq]; exact hlay
    refine hGet (hp, v_lit, cr, out_off, ()) m_c Qc Xc
      ⟨hc_c, vsc_c, R, gatesBveHdrRel_bounds hb hst_c.hdr_rel, hst_c.lens, hlay_c,
        by rw [hflds.2.2.2]; rcases hoo with rfl | rfl <;> exact Nat.le_trans (by decide) hcap,
        by rcases hoo with rfl | rfl <;> decide,
        by rw [hbhc]; rcases hoo with rfl | rfl <;> decide,
        by rw [hbhc]; rcases hoo with rfl | rfl <;> decide,
        by rw [bveHeapIdx_eq_of_hdrRel hst_c.hdr_rel, hflds.2.1]; exact hst_c.hidx_le,
        by rw [arrSet_bveElim_ite_split, hflds.1]; have := hst_c.mem; framecalc, ?_⟩
    intro ok h' vs' m' hrel' hlen' hval' hwv' hws' hqs' hsc' hfl' hgarb' hslen' hscr_fr'
      hhidx' hm'
    have hgb_cr : ScrMaskNonBinBoth vs.scratch_buf np.toNat nn.toNat cr.toNat := by
      rw [← hcr]; cases neg
      · exact Or.inl ⟨i, hi, hcr ▸ hnb, rfl⟩
      · exact Or.inr ⟨i, hi, hcr ▸ hnb, rfl⟩
    have hfr' : ScrFrame vs.scratch_buf vs'.scratch_buf 4002 4138 := by
      refine ⟨hslen'.trans hst_c.scr_fr.1, fun k hk hor => ?_⟩
      have hk_c : k < vsc_c.scratch_buf.length := hst_c.scr_fr.1 ▸ hk
      have hne_out : k < out_off.toNat ∨ out_off.toNat + 2 ≤ k := by
        rcases hoo with rfl | rfl <;> bv_omega
      have hne_idx : k ≠ bveHeapIdx hc_c := by rw [hbhc]; omega
      exact (hscr_fr' k hk_c hne_out hne_idx).trans (hst_c.scr_fr.2 k hk hor)
    have hflds' := gatesBveHdrRel_scr hrel'
    refine hQc ok h' vs' m'
      ⟨gatesBveHdrRel_trans hst_c.hdr_rel hrel', hlen',
        hval'.trans hst_c.vals_eq, hwv'.trans hst_c.wv_eq, hws'.trans hst_c.ws_eq,
        hqs'.trans hst_c.qs_eq, hsc'.trans hst_c.sc_eq,
        bveFlagsRel_trans hst_c.fl_rel (hst_c.vals_eq ▸ hfl'),
        gateClausesMarkedGarb_trans hst_c.garb
          (gateClausesMarkedGarb_mono hgarb' (fun x hx => hx ▸ hgb_cr)),
        hfr', by rw [← bveHeapIdx_eq_of_hdrRel hst_c.hdr_rel, ← hflds.2.1]; exact hhidx',
        by rw [arrSet_bveElim_ite_split, hflds'.1, hflds.1] at hm'; framecalc⟩
  · intro opp_lit x y hc_c vsc_c m_c Qc Xc _ hst_c hQc
    have hflds := gatesBveHdrRel_scr hst_c.hdr_rel
    have hbhc : bveHeapIdx hc_c = 4133 := bveHeapIdx_eq_of_hdrRel hst_c.hdr_rel ▸ hb_idx
    have hlay_c : WatchStackLayout hc_c.cur_vars.toNat hc_c.wlen.toNat
        vsc_c.watch_vec vsc_c.watch_stk := by
      rw [hflds.2.1, hflds.2.2.1, hst_c.wv_eq, hst_c.ws_eq]; exact hlay
    have hscr_l : vsc_c.scratch_buf.length = hc_c.scratch_cap.toNat :=
      hst_c.lens .scratch_buf (by decide)
    have h16_vs : 16384 ≤ vs.scratch_buf.length := by
      rw [← hst_c.scr_fr.1, hscr_l, hflds.2.2.2]; exact hcap
    have hopp_ok_c : ∀ j < (if neg then np else nn).toNat,
        GateHdrEntryOk vsc_c.arena
          (vsc_c.scratch_buf[(if neg then 0#32 else 2001#32).toNat + j]?.getD 0#32) := by
      intro j hj
      have hj4 : (if neg then 0#32 else 2001#32).toNat + j < 4002 := by omega
      have hj_len : (if neg then 0#32 else 2001#32).toNat + j < vs.scratch_buf.length := by omega
      rw [scrFrame_get_lo hst_c.scr_fr hj_len hj4]
      exact gateHdrEntryOk_garb hst_c.garb (hopp_ok j hj)
    refine hMatch (hp, opp_lit, x, y, if neg then 0#32 else 2001#32, if neg then np else nn, ())
      m_c Qc Xc
      ⟨hc_c, vsc_c, R, gatesBveHdrRel_bounds hb hst_c.hdr_rel,
        by rw [hflds.2.2.2]; exact hcap,
        hst_c.lens, hlay_c, hopp_win, hon_le, hopp_ok_c,
        by rw [bveHeapIdx_eq_of_hdrRel hst_c.hdr_rel, hflds.2.1]; exact hst_c.hidx_le,
        by rw [arrSet_bveElim_ite_split, hflds.1]; have := hst_c.mem; framecalc, ?_⟩
    intro r h' vs' m' hrel' hlen' hval' hwv' hws' hqs' hsc' hfl' hgarb' hscr_fr'
      hhidx' hr_bd hm'
    have hgarb_mono : GateClausesMarkedGarb
        (ScrMaskNonBinBoth vs.scratch_buf np.toNat nn.toNat) vsc_c.arena vs'.arena := by
      refine gateClausesMarkedGarb_mono hgarb' fun z hz => ?_
      rcases hz with ⟨j, hj, hnbj, hzj⟩
      have hj4 : (if neg then 0#32 else 2001#32).toNat + j < 4002 := by omega
      have hj_len : (if neg then 0#32 else 2001#32).toNat + j < vs.scratch_buf.length := by omega
      have heq_scr := scrFrame_get_lo hst_c.scr_fr hj_len hj4
      rw [heq_scr] at hnbj hzj
      cases neg
      · exact Or.inr ⟨j, hj, hnbj, hzj⟩
      · exact Or.inl ⟨j, hj, hnbj, hzj⟩
    have hflds' := gatesBveHdrRel_scr hrel'
    refine hQc r h' vs' m'
      ⟨gatesBveHdrRel_trans hst_c.hdr_rel hrel', hlen',
        hval'.trans hst_c.vals_eq, hwv'.trans hst_c.wv_eq, hws'.trans hst_c.ws_eq,
        hqs'.trans hst_c.qs_eq, hsc'.trans hst_c.sc_eq,
        bveFlagsRel_trans hst_c.fl_rel (hst_c.vals_eq ▸ hfl'),
        gateClausesMarkedGarb_trans hst_c.garb hgarb_mono,
        scrFrame_trans_sub hst_c.scr_fr hscr_fr' (by decide) (by decide),
        by rw [← bveHeapIdx_eq_of_hdrRel hst_c.hdr_rel, ← hflds.2.1]; exact hhidx',
        by rw [arrSet_bveElim_ite_split, hflds'.1, hflds.1] at hm'; framecalc⟩ hr_bd
  · intro ok hc' vsc' m' hst'
    have hflds' := gatesBveHdrRel_scr hst'.hdr_rel
    exact hQ ok hc' vsc' m' hst'.hdr_rel hst'.lens hst'.vals_eq hst'.wv_eq hst'.ws_eq
      hst'.qs_eq hst'.sc_eq hst'.fl_rel hst'.garb hst'.scr_fr hst'.hidx_le
      (by rw [arrSet_bveElim_ite_split, hflds'.1]; have := hst'.mem; framecalc)

end LeanQbe.T.Examples.Kissat.Proofs.Gates
