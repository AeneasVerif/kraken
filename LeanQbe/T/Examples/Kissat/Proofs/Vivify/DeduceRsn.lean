/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DeduceSeed
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Large-Reason BFS Step for `kissat_vivify_deduce` (`Proofs.Vivify.DeduceRsn`)

- `dedRsnLoopGrp` / `ded_rsn_loop_wp`: queue the other variables of large reason `rsn`,
- `dedLargeRsnExpr` / `ded_large_rsn_wp`: optional glue promotion, clause subsumption check
  (exit with `ant_sz = rsn`), else the reason loop.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify

/-! ## 1. Reason-Literal Loop -/

/-- Loop over the literals of large reason `rsn_bv` (size `rsz` already loaded), queueing each
variable `≠ v_bv`. -/
public noncomputable abbrev dedRsnLoopGrp
    (hp pVars pMark pLevel pArena pWs1 : Val i64)
    (rsn_bv v_bv ld_rsz : Val i32) (qlen : Val i64) (Jnext : Cont [i64]) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i32]]) (fun J66 => Blocks.cons (fun p_38 =>
    dfv (OpCode.cmp .ult i32 .bool (by decide))
      (Arg.var p_38.snd.fst, Arg.var ld_rsz, ()) fun p =>
    Expr.jnz (Arg.var p.fst)
      (dfv (OpCode.zext 32 64) (Arg.var rsn_bv, ()) fun p =>
       dfv (OpCode.add i64) (Arg.var p.fst, Arg.imm 3, ()) fun p =>
       dfv (OpCode.zext 32 64) (Arg.var ld_rsz, ()) fun pz =>
       dfv (OpCode.add i64) (Arg.var p.fst, Arg.var pz.fst, ()) fun p =>
       dfv (OpCode.add i64) (Arg.var hp, Arg.imm 48, ()) fun p48 =>
       Expr.load i64 (Arg.var p48.fst) fun ld_15 =>
       dfv (OpCode.cmp .ule i64 .bool (by decide))
         (Arg.var p.fst, Arg.var ld_15, ()) fun p =>
       Expr.jnz (Arg.var p.fst)
         (dfv (OpCode.zext 32 64) (Arg.var rsn_bv, ()) fun p =>
          dfv (OpCode.add i64) (Arg.var p.fst, Arg.imm 3, ()) fun p =>
          dfv (OpCode.zext 32 64) (Arg.var p_38.snd.fst, ()) fun pz =>
          dfv (OpCode.add i64) (Arg.var p.fst, Arg.var pz.fst, ()) fun p =>
          dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
          dfv (OpCode.add i64) (Arg.var pArena, Arg.var p.fst, ()) fun p =>
          Expr.load i32 (Arg.var p.fst) fun ld =>
          dfv (OpCode.lshr i32) (Arg.var ld, Arg.imm 1, ()) fun p_ov =>
          Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
            dfv (OpCode.add i32) (Arg.var p_38.snd.fst, Arg.imm 1, ()) fun pj =>
            Expr.jump J66.fst (Arg.var p.fst, Arg.var pj.fst, ())) Blocks.nil) fun J85 =>
          dfv (OpCode.cmp .ne i32 .bool (by decide))
            (Arg.var p_ov.fst, Arg.var v_bv, ()) fun p =>
          Expr.jnz (Arg.var p.fst)
            (dedPushExpr pVars pMark pLevel pWs1 p_ov.fst p_38.fst J85.fst)
            (Expr.jump J85.fst (Arg.var p_38.fst, ())))
         (Expr.jump Jnext (Arg.var p_38.fst, ())))
      (Expr.jump Jnext (Arg.var p_38.fst, ()))) Blocks.nil)
    fun J66 => Expr.jump J66.fst (Arg.var qlen, Arg.imm 0, ())

private structure DedRsnSt where
  qlen : BitVec 64
  j : BitVec 32
  mrk : List (BitVec 8)
  ws1 : List (BitVec 32)

private theorem ded_rsn_loop_wp (Γ : Env) {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {a r : BitVec 64}
    {ar mclr ws1 ws2 : List (BitVec 32)} {mrk lm : List (BitVec 8)} {R : Mem 64 → Prop}
    {rsn_bv v_bv rsz : Val i32} {qlen : Val i64} {idx0 : Nat} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {Jnext : Cont [i64]}
    (hbd : DenseHdrBounds h) (hlen : ArrLensOk h vivDeduceArrs vs)
    (hw : VivDeduceCoreOk F0 F_cur h vs) (har : DedArOk F_cur h vs ar)
    (hrsz : rsz.toNat = arenaClauseSize ar rsn_bv.toNat)
    (href : rsn_bv.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena rsn_bv.toNat = false)
    (hidx0 : idx0 < h.trail_end.toNat)
    (htrl0 : (vs.trail[idx0]?.getD 0#32).toNat / 2 = v_bv.toNat)
    (hlits_r : ∀ q ∈ arenaClauseLits vs.arena rsn_bv.toNat,
      q = (vs.trail[idx0]?.getD 0#32).toNat ∨
      ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
      ∃ k < idx0, (vs.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
        (vs.level[q / 2]?.getD 0#32).toNat ≤
          (vs.level[(vs.trail[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hq : VivQueueOk h vs mrk ws1 qlen.toNat)
    (hm : (DedMem hp h a r vs ar mclr ws1 ws2 mrk lm ⋆ R) m)
    (hJ : ∀ (qlen' : Val i64) (mrk' : List (BitVec 8)) (ws1' : List (BitVec 32)) (m' : Mem 64),
      qlen.toNat ≤ qlen'.toNat → (∀ k < qlen.toNat, ws1'[k]? = ws1[k]?) →
      VivQueueOk h vs mrk' ws1' qlen'.toNat →
      (∀ q ∈ arenaClauseLits vs.arena rsn_bv.toNat, q / 2 ≠ v_bv.toNat →
        (vs.level[q / 2]?.getD 0#32).toNat = 0 ∨
        q / 2 ∈ (ws1'.take qlen'.toNat).map BitVec.toNat) →
      (DedMem hp h a r vs ar mclr ws1' ws2 mrk' lm ⋆ R) m' → Jnext (qlen', ()) m') :
    wp Γ Q X (dedRsnLoopGrp hp h.cur_vars h.mark h.level h.arena h.work_stk1 rsn_bv v_bv rsz
      qlen Jnext) m := by
  have hmx := hbd.max_vars_lt; have hcv_le := hbd.cur_vars_le; have hal := hbd.arena_len_le
  have hlvl_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  obtain ⟨hr3, hbd_ar⟩ := har.bd hal href
  have hlits_eq := har.lits href
  have hal_len : h.arena_len.toNat ≤ ar.length := by have := har.len; omega
  have hbd_alen : rsn_bv.toNat + 3 + arenaClauseSize ar rsn_bv.toNat ≤ h.arena_len.toNat := by
    have hr' : rsn_bv.toNat ∈ arenaClauseRefs ar h.arena_len.toNat := by rw [har.refs]; exact href
    have hwf := har.inv.refs_wf _ hr'
    omega
  have hmx' := hmx; unfold dimacsBound at hmx'
  have hac := hbd.arena_cap_lt; unfold dimacsBound at hac
  have hq_lt64 : qlen.toNat < 2 ^ 64 := qlen.isLt
  dsimp only [dedRsnLoopGrp, dfv]
  refine wp_while_state (ts := [i64, i32]) (α := DedRsnSt)
    (fun st => (st.qlen, st.j, ()))
    (fun st => arenaClauseSize ar rsn_bv.toNat - st.j.toNat)
    (fun st mi => st.j.toNat ≤ arenaClauseSize ar rsn_bv.toNat ∧ qlen.toNat ≤ st.qlen.toNat ∧
      (∀ k < qlen.toNat, st.ws1[k]? = ws1[k]?) ∧
      VivQueueOk h vs st.mrk st.ws1 st.qlen.toNat ∧
      (∀ t < st.j.toNat,
        (ar[rsn_bv.toNat + 3 + t]?.getD 0#32).toNat / 2 ≠ v_bv.toNat →
        (vs.level[(ar[rsn_bv.toNat + 3 + t]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 ∨
        (ar[rsn_bv.toNat + 3 + t]?.getD 0#32).toNat / 2 ∈
          (st.ws1.take st.qlen.toNat).map BitVec.toNat) ∧
      (DedMem hp h a r vs ar mclr st.ws1 ws2 st.mrk lm ⋆ R) mi)
    ?_ ?_
  · intro J hJ0
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJ0 ⟨qlen, 0#32, mrk, ws1⟩ m
          ⟨Nat.zero_le _, Nat.le_refl _, fun _ _ => rfl, hq,
            fun t ht => absurd ht (Nat.not_lt_zero _), hm⟩
  · intro J st mi ⟨hj_le, hq_le, heq, hqj, hcov, hmi⟩ ih
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : st.j.toNat < arenaClauseSize ar rsn_bv.toNat := by
            rw [← hrsz]; assumption
          have hidx : rsn_bv.toNat + st.j.toNat + 3 < ar.length := by omega
          have hj1 : (st.j + 1#32).toNat = st.j.toNat + 1 := by
            rw [BitVec.toNat_add]; simp; omega
          have hl_mem : (ar[rsn_bv.toNat + st.j.toNat + 3]'hidx).toNat ∈
              arenaClauseLits vs.arena rsn_bv.toNat := by
            rw [← hlits_eq, Dense.arenaClauseLits_mem_iff hbd_ar]
            exact ⟨st.j.toNat, hj_lt, by
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
              simp only [Nat.add_right_comm]⟩
          have hl_lt : (ar[rsn_bv.toNat + st.j.toNat + 3]'hidx).toNat <
              2 * h.cur_vars.toNat := hw.arena.lits_lt _ href hng _ hl_mem
          have hov_val : ((ar[rsn_bv.toNat + st.j.toNat + 3]'hidx) >>> 1#32).toNat =
              (ar[rsn_bv.toNat + st.j.toNat + 3]'hidx).toNat / 2 := ded_bv32_lshr1_toNat _
          have hov_cv : ((ar[rsn_bv.toNat + st.j.toNat + 3]'hidx) >>> 1#32).toNat <
              h.cur_vars.toNat := by rw [hov_val]; omega
          have hleq : (ar[rsn_bv.toNat + 3 + st.j.toNat]?.getD 0#32).toNat / 2 =
              ((ar[rsn_bv.toNat + st.j.toNat + 3]'hidx) >>> 1#32).toNat := by
            rw [hov_val, List.getElem?_eq_getElem (by omega), Option.getD_some]
            simp only [Nat.add_right_comm]
          refine wp_join_group (ts := [i64])
            (fun (q', ()) mo => ∃ (mrk_o : List (BitVec 8)) (ws1_o : List (BitVec 32)),
              st.qlen.toNat ≤ q'.toNat ∧ (∀ k < st.qlen.toNat, ws1_o[k]? = st.ws1[k]?) ∧
              VivQueueOk h vs mrk_o ws1_o q'.toNat ∧
              (((ar[rsn_bv.toNat + st.j.toNat + 3]'hidx) >>> 1#32).toNat ≠ v_bv.toNat →
                (vs.level[((ar[rsn_bv.toNat + st.j.toNat + 3]'hidx) >>> 1#32).toNat]?.getD
                  0#32).toNat = 0 ∨
                ((ar[rsn_bv.toNat + st.j.toNat + 3]'hidx) >>> 1#32).toNat ∈
                  (ws1_o.take q'.toNat).map BitVec.toNat) ∧
              (DedMem hp h a r vs ar mclr ws1_o ws2 mrk_o lm ⋆ R) mo)
            (fun _ (q', ()) mo ⟨mrk_o, ws1_o, hq_le', heq_o, hqo, hcov_ov, hmo⟩ => by
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine ih ⟨q', st.j + 1#32, mrk_o, ws1_o⟩ mo (by dsimp only; omega)
                    ⟨by dsimp only; omega, by dsimp only; omega,
                     fun k hk => (heq_o k (by omega)).trans (heq k hk), hqo,
                     fun t ht hne => ?_, hmo⟩
                  dsimp only at ht hne ⊢
                  rcases (by omega : t < st.j.toNat ∨ t = st.j.toNat) with ht' | rfl
                  · refine (hcov t ht' hne).elim Or.inl fun hm' => Or.inr ?_
                    obtain ⟨k, hk, hkeq⟩ := (ded_mem_map_take_iff (by
                      have := hqj.ws1_len; have := hqj.qlen_le; have := hqj.cv_le
                      omega)).mp hm'
                    exact (ded_mem_map_take_iff (by
                      have := hqo.ws1_len; have := hqo.qlen_le; have := hqo.cv_le
                      omega)).mpr ⟨k, by omega, by rw [heq_o k hk, hkeq]⟩
                  · rw [hleq] at hne ⊢; exact hcov_ov hne)
            (fun _ hJo => ?_)
          sym =>
            fstep; fstep
            · ftactic =>
                have hne_bv : (ar[rsn_bv.toNat + st.j.toNat + 3]'hidx) >>> 1#32 ≠ v_bv := by
                  assumption
                have hov_ne : ((ar[rsn_bv.toNat + st.j.toNat + 3]'hidx) >>> 1#32).toNat ≠
                    v_bv.toNat := fun he => hne_bv (BitVec.eq_of_toNat_eq he)
                have hov_trl :
                    0 < (vs.level[((ar[rsn_bv.toNat + st.j.toNat + 3]'hidx) >>> 1#32).toNat]?.getD
                      0#32).toNat →
                    ∃ idx < h.trail_end.toNat, (vs.trail[idx]?.getD 0#32).toNat / 2 =
                      ((ar[rsn_bv.toNat + st.j.toNat + 3]'hidx) >>> 1#32).toNat := fun hpos => by
                  rcases hlits_r _ hl_mem with hsame | ⟨hl0, _⟩ | ⟨k, hk_lt, hkeq, _⟩
                  · exact absurd (by rw [hov_val, hsame, htrl0]) hov_ne
                  · rw [hov_val] at hpos; omega
                  · exact ⟨k, by omega, by rw [hkeq, ded_xor1_div2, hov_val]⟩
                exact ded_push_wp Γ hmx hlvl_len hqj hov_cv hov_trl hmi
                  fun q' mrk_o ws1_o mo hq_le' _ heq_o hqo hcov_ov hmo =>
                    hJo (q', ()) mo ⟨mrk_o, ws1_o, hq_le', heq_o, hqo, fun _ => hcov_ov, hmo⟩
            · ftactic =>
                have heq_bv : (ar[rsn_bv.toNat + st.j.toNat + 3]'hidx) >>> 1#32 = v_bv := by
                  assumption
                exact hJo (st.qlen, ()) mi ⟨st.mrk, st.ws1, Nat.le_refl _, fun _ _ => rfl, hqj,
                  fun hne => absurd (congrArg BitVec.toNat heq_bv) hne, hmi⟩
      · ftactic =>
          have hj_ge : arenaClauseSize ar rsn_bv.toNat ≤ st.j.toNat := by
            have : ¬st.j.toNat < rsz.toNat := by assumption
            omega
          refine hJ st.qlen st.mrk st.ws1 mi hq_le heq hqj (fun q hq hne => ?_) hmi
          rw [← hlits_eq, Dense.arenaClauseLits_mem_iff hbd_ar] at hq
          obtain ⟨k, hk, hkeq⟩ := hq
          have hc' := hcov k (by omega) (by rw [hkeq]; exact hne)
          rwa [hkeq] at hc'

/-! ## 2. Large-Reason Step -/

/-- BFS step on a large reason `rsn_bv` of queued variable `v_bv`. -/
@[expose] public noncomputable def dedLargeRsnExpr
    (hp pVars pMark pLevel pArena pWs1 : Val i64)
    (cref _sz rsn_bv v_bv : Val i32) (qlen qi1 : Val i64) (olen : Val i32) (taut : Val .bool)
    (Jexit : Cont [i64, i64, i32, .bool]) (Jnext : Cont [i64]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
    Expr.jump Jnext (Arg.var p.fst, ())) Blocks.nil) fun J53 =>
  dfv (OpCode.zext 32 64) (Arg.var rsn_bv, ()) fun p =>
  dfv (OpCode.add i64) (Arg.var p.fst, Arg.imm 3, ()) fun p3 =>
  dfv (OpCode.add i64) (Arg.var hp, Arg.imm 48, ()) fun p48 =>
  Expr.load i64 (Arg.var p48.fst) fun ld_len =>
  dfv (OpCode.cmp .ule i64 .bool (by decide)) (Arg.var p3.fst, Arg.var ld_len, ()) fun pb =>
  Expr.jnz (Arg.var pb.fst)
    (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
        dfv (OpCode.zext 32 64) (Arg.var rsn_bv, ()) fun p =>
        dfv (OpCode.add i64) (Arg.var p.fst, Arg.imm 2, ()) fun p =>
        dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
        dfv (OpCode.add i64) (Arg.var pArena, Arg.var p.fst, ()) fun p =>
        Expr.load i32 (Arg.var p.fst) fun ld_rsz =>
        dedRsnLoopGrp hp pVars pMark pLevel pArena pWs1 rsn_bv v_bv ld_rsz qlen J53.fst)
        Blocks.nil)
        fun J60 =>
        dfv (OpCode.cmp .ne i32 .bool (by decide)) (Arg.var rsn_bv, Arg.var cref, ()) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.call "kissat_vivify_subsumes_clause" (as := [i64, i32, .bool]) (bs := [.bool])
             (Arg.var hp, Arg.var rsn_bv, Arg.imm false, ()) fun ok =>
           Expr.jnz (Arg.var ok.fst)
             (dfv (OpCode.zext 32 64) (Arg.var rsn_bv, ()) fun pr =>
              dfv (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ()) fun p =>
              Expr.store (Arg.var pr.fst) (Arg.var p.fst)
                (Expr.jump Jexit (Arg.var qlen, Arg.var qi1, Arg.var olen, Arg.var taut, ())))
             (Expr.jump J60.fst ()))
          (Expr.jump J60.fst ())) Blocks.nil)
      fun J59 =>
      dfv (OpCode.zext 32 64) (Arg.var rsn_bv, ()) fun p =>
      dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
      dfv (OpCode.add i64) (Arg.var pArena, Arg.var p.fst, ()) fun p =>
      Expr.load i32 (Arg.var p.fst) fun ld =>
      dfv (OpCode.and i32) (Arg.var ld, Arg.imm 4194304, ()) fun p =>
      dfv (OpCode.cmp .ne i32 .bool (by decide)) (Arg.var p.fst, Arg.imm 0, ()) fun p =>
      Expr.jnz (Arg.var p.fst)
        (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 1144, ()) fun p =>
         Expr.store (Arg.imm (t := i64) 1) (Arg.var p.fst)
           (Expr.call "kissat_recompute_and_promote" (as := [i64, i32]) (bs := [])
              (Arg.var hp, Arg.var rsn_bv, ()) fun _ => Expr.jump J59.fst ()))
        (Expr.jump J59.fst ()))
    (Expr.jump J53.fst (Arg.var qlen, ()))

private theorem ded_r2l {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (P0 ⋆ (P1 ⋆ (P2 ⋆ (P3 ⋆ (P4 ⋆ (P5 ⋆ (P6 ⋆ (P7 ⋆ (P8 ⋆ (P9 ⋆ (P10 ⋆ (P11 ⋆ (P12 ⋆
      (P13 ⋆ R)))))))))))))) m) :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9 ⋆ P10 ⋆ P11 ⋆ P12 ⋆ P13 ⋆ R) m :=
  fperm% h

public theorem ded_large_rsn_wp (Γ : Env)
    (hPromote : Γ.Has "kissat_recompute_and_promote" vivRecomputePromoteSpec)
    (hSubCl : Γ.Has "kissat_vivify_subsumes_clause" vivSubsumesClSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar mclr ws1 ws2 : List (BitVec 32)} {mrk lm : List (BitVec 8)} {rsz : BitVec 64}
    {R : Mem 64 → Prop} {cref sz rsn_bv v_bv olen : Val i32} {qlen qi1 : Val i64}
    {taut : Val .bool} {idx0 : Nat} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    {Jexit : Cont [i64, i64, i32, .bool]} {Jnext : Cont [i64]}
    (hbd : DenseHdrBounds h) (hlen : ArrLensOk h vivDeduceArrs vs)
    (hw : VivDeduceCoreOk F0 F_cur h vs) (har : DedArOk F_cur h vs ar)
    (hmclr : mclr.length = h.max_vars.toNat)
    (hlm_len : lm.length = 2 * h.max_vars.toNat)
    (hlm_dom : ∀ l < 2 * h.max_vars.toNat, lm[l]?.getD 0#8 ≠ 0#8 →
      ∃ t < sz.toNat, (vs.tmp_lits[t]?.getD 0#32).toNat = l)
    (href : rsn_bv.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena rsn_bv.toNat = false)
    (hrsn_ne : rsn_bv ≠ 0xFFFFFFFF#32)
    (hidx0 : idx0 < h.trail_end.toNat)
    (htrl0 : (vs.trail[idx0]?.getD 0#32).toNat / 2 = v_bv.toNat)
    (hrsn_eq : vs.reason[v_bv.toNat]?.getD 0xFFFFFFFF#32 = rsn_bv)
    (hlits_r : ∀ q ∈ arenaClauseLits vs.arena rsn_bv.toNat,
      q = (vs.trail[idx0]?.getD 0#32).toNat ∨
      ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
      ∃ k < idx0, (vs.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
        (vs.level[q / 2]?.getD 0#32).toNat ≤
          (vs.level[(vs.trail[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hq : VivQueueOk h vs mrk ws1 qlen.toNat)
    (hm : (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 rsz vs ar mclr ws1 ws2 mrk lm ⋆ R) m)
    (hJexit : ∀ (ar' mclr' : List (BitVec 32)) (rsz' : BitVec 64) (m' : Mem 64),
      DedArOk F_cur h vs ar' → mclr'.length = h.max_vars.toNat →
      DedSubOk h vs (rsn_bv.setWidth 64) → VivDeduceSubWitness F_cur h vs sz.toNat →
      (DedMem hp h (rsn_bv.setWidth 64) rsz' vs ar' mclr' ws1 ws2 mrk lm ⋆ R) m' →
      Jexit (qlen, qi1, olen, taut, ()) m')
    (hJnext : ∀ (ar' mclr' : List (BitVec 32)) (qlen' : Val i64) (mrk' : List (BitVec 8))
        (ws1' : List (BitVec 32)) (rsz' : BitVec 64) (m' : Mem 64),
      DedArOk F_cur h vs ar' → mclr'.length = h.max_vars.toNat →
      qlen.toNat ≤ qlen'.toNat → (∀ k < qlen.toNat, ws1'[k]? = ws1[k]?) →
      VivQueueOk h vs mrk' ws1' qlen'.toNat →
      (∀ q ∈ arenaClauseLits vs.arena rsn_bv.toNat, q / 2 ≠ v_bv.toNat →
        (vs.level[q / 2]?.getD 0#32).toNat = 0 ∨
        q / 2 ∈ (ws1'.take qlen'.toNat).map BitVec.toNat) →
      (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 rsz' vs ar' mclr' ws1' ws2 mrk' lm ⋆ R) m' →
      Jnext (qlen', ()) m') :
    wp Γ Q X (dedLargeRsnExpr hp h.cur_vars h.mark h.level h.arena h.work_stk1 cref sz rsn_bv
      v_bv qlen qi1 olen taut Jexit Jnext) m := by
  have hmx := hbd.max_vars_lt; have hcv_le := hbd.cur_vars_le; have hal := hbd.arena_len_le
  have hac := hbd.arena_cap_lt
  have hmx' := hmx; unfold dimacsBound at hmx' hac
  have hwf := hw.arena.refs_wf _ href
  have hset_ant : ∀ (a r x : BitVec 64),
      ((h.set_ant_sz a).set_res_sz r).set_ant_sz x = (h.set_ant_sz x).set_res_sz r :=
    fun _ _ _ => by cases h; rfl
  have hset_res : ∀ (a r x : BitVec 64),
      ((h.set_ant_sz a).set_res_sz r).set_res_sz x = (h.set_ant_sz a).set_res_sz x :=
    fun _ _ _ => by cases h; rfl
  have hcl_mv : h.cur_level.toNat ≤ h.max_vars.toNat := by
    have := hw.cur_level_le; have := hbd.trail_end_le; omega
  dsimp only [dedLargeRsnExpr, dfv]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64])
        (fun (q', ()) mq => ∃ (ar' mclr' : List (BitVec 32)) (mrk' : List (BitVec 8))
            (ws1' : List (BitVec 32)) (rsz' : BitVec 64),
          DedArOk F_cur h vs ar' ∧ mclr'.length = h.max_vars.toNat ∧
          qlen.toNat ≤ q'.toNat ∧ (∀ k < qlen.toNat, ws1'[k]? = ws1[k]?) ∧
          VivQueueOk h vs mrk' ws1' q'.toNat ∧
          (∀ q ∈ arenaClauseLits vs.arena rsn_bv.toNat, q / 2 ≠ v_bv.toNat →
            (vs.level[q / 2]?.getD 0#32).toNat = 0 ∨
            q / 2 ∈ (ws1'.take q'.toNat).map BitVec.toNat) ∧
          (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 rsz' vs ar' mclr' ws1' ws2 mrk' lm ⋆ R) mq)
        (fun _ (q', ()) mq ⟨ar', mclr', mrk', ws1', rsz', h1, h2, h3, h4, h5, h6, hmq⟩ => by
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic => exact hJnext ar' mclr' q' mrk' ws1' rsz' mq h1 h2 h3 h4 h5 h6 hmq)
        (fun _ hJ53 => ?_)
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (ts := [])
            (fun () mp => ∃ (ar' mclr' : List (BitVec 32)) (rsz' : BitVec 64),
              DedArOk F_cur h vs ar' ∧ mclr'.length = h.max_vars.toNat ∧
              (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 rsz' vs ar' mclr' ws1 ws2 mrk lm ⋆ R) mp)
            (fun _ () mp ⟨ar', mclr', rsz', har', hmclr', hmp⟩ => by
              rw [Blocks.get_here]
              have hlits_ar := har'.lits href
              have href_ar : rsn_bv.toNat ∈ arenaClauseRefs ar' h.arena_len.toNat := by
                rw [har'.refs]; exact href
              have hng_ar : arenaClauseGarb ar' rsn_bv.toNat = false := by
                rw [har'.garb href]; exact hng
              have hbd_ar := (har'.bd hal href).2
              have hrsn2 : rsn_bv.toNat + 2 < ar'.length := by omega
              refine wp_join_group (ts := [])
                (fun () mq =>
                  (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 rsz' vs ar' mclr' ws1 ws2 mrk lm ⋆ R) mq)
                (fun _ () mq hmq => by
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ded_rsn_loop_wp Γ hbd hlen hw har' (rsz := ar'[rsn_bv.toNat + 2]'hrsn2)
                        (by unfold arenaClauseSize
                            rw [List.getElem?_eq_getElem hrsn2, Option.getD_some])
                        href hng hidx0 htrl0 hlits_r hq hmq
                        fun q' mrk' ws1' m' h1 h2 h3 h4 hm' => ?_
                      exact hJ53 (q', ()) m' ⟨ar', mclr', mrk', ws1', rsz', har', hmclr', h1, h2,
                        h3, h4, hm'⟩)
                (fun _ hJ60 => ?_)
              have hlens_sc : ArrLensOk (dedHdr h 0xFFFFFFFFFFFFFFFF#64 rsz')
                  vivSubsumesClArrs { vs with arena := ar', lit_mark := lm } := by
                refine viv_arrLensOk_of_cfgEq (dedHdr_cfg h _ _) fun t ht => ?_
                simp only [vivSubsumesClArrs, List.mem_cons, List.not_mem_nil, or_false] at ht
                rcases ht with rfl | rfl | rfl | rfl
                · exact har'.len
                · exact hlm_len
                · exact hlen .values (by decide)
                · exact hlen .level (by decide)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_call_of_spec _ _ (hSubCl _ mp _ X ?_)
                    refine ⟨F_cur, dedHdr h 0xFFFFFFFFFFFFFFFF#64 rsz',
                      { vs with arena := ar', lit_mark := lm }, _, hmx, hbd.arena_cap_lt, hcv_le,
                      hal, hlens_sc, har'.inv, hw.vals_domain, href_ar, hng_ar,
                      ded_mem_subCl hmp, fun ok hok => ?_⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hok' := hok (by assumption)
                          have hsw : VivDeduceSubWitness F_cur h vs sz.toNat := by
                            refine ded_subWitness_of_cover hcv_le (hw.arena.entails _ href hng)
                              (fun l hl => by
                                have hok_l := hok' l (by
                                  show l ∈ arenaClauseLits ar' rsn_bv.toNat
                                  rw [hlits_ar]; exact hl)
                                exact ⟨hok_l.1,
                                  hok_l.2.elim Or.inl (fun h => absurd h.1 (by decide))⟩)
                              (fun l hl => ?_) hlm_dom
                            rcases hlits_r l hl with hsame | ⟨_, hff⟩ | ⟨k, hk_lt, hkeq, _⟩
                            · right
                              have hv : l / 2 = v_bv.toNat := by rw [hsame]; exact htrl0
                              rw [hv, hrsn_eq]; exact hrsn_ne
                            · left; rw [hff]; decide
                            · left
                              have hl_lt := hw.arena.lits_lt _ href hng l hl
                              have hv1 := hw.trail_vals_true k (by omega)
                              rw [hkeq] at hv1
                              have hvf := (hw.vals_neg_iff l hl_lt).mpr hv1
                              rw [hvf]; decide
                          rename_i hm'; rw [hset_ant] at hm'
                          exact hJexit ar' mclr' rsz' _ har' hmclr'
                            (dedSubOk_ref href hng) hsw (ded_r2l hm')
                      · ftactic => exact hmp
                · ftactic => exact hmp)
            (fun _ hJ59 => ?_)
          have hrsn0 : rsn_bv.toNat < ar.length := by
            have := (har.bd hal href).2; omega
          have hlens_rec : ArrLensOk (dedHdr h 0xFFFFFFFFFFFFFFFF#64 1#64) vivRecomputeArrs
              { vs with arena := ar, min_clr := mclr } := by
            refine viv_arrLensOk_of_cfgEq (dedHdr_cfg h _ _) fun t ht => ?_
            simp only [vivRecomputeArrs, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl | rfl
            · exact har.len
            · exact hlen .level (by decide)
            · exact hlen .frame_trail (by decide)
            · exact hmclr
          have href_ar : rsn_bv.toNat ∈ arenaClauseRefs ar h.arena_len.toNat := by
            rw [har.refs]; exact href
          have hng_ar : arenaClauseGarb ar rsn_bv.toNat = false := by
            rw [har.garb href]; exact hng
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i hm'; rw [hset_res] at hm'
                refine wp_call_of_spec _ _ (hPromote _ _ _ X ?_)
                refine ⟨F_cur, dedHdr h 0xFFFFFFFFFFFFFFFF#64 1#64,
                  { vs with arena := ar, min_clr := mclr }, _, hmx, hbd.arena_cap_lt,
                  hcv_le, hal, hcl_mv, hlens_rec, har.inv, har.nodup, href_ar, hng_ar,
                  ded_mem_rec (ws1 := ws1) (ws2 := ws2) (mrk := mrk)
                    (lm := lm) (R := R) (ded_r2l hm'),
                  fun ar' mclr' m'' hlen' hmclr' hinv' hnd' hpres' hm'' => ?_⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact ⟨ar', mclr', 1#64, har.trans hlen' hinv' hnd' hpres', hmclr',
                      ded_mem_rec_back hm''⟩
            · ftactic =>
                exact ⟨ar, mclr, rsz, har, hmclr, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
