/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_by_counts
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_best_implied
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_finish
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_mark_garbage
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.ClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.VivRel
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_vivify_clause`
(`Proofs.Vivify.kissat_vivify_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Loop & Break Invariants -/

private abbrev VivClausePostQ (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (ext0 : List (BitVec 64)) (R : Mem 64 → Prop)
    (Q : Post [i64]) : Prop :=
  ∀ (rv : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    h0.CfgEq h' → M6Geom hp ext' → VivM6Rel ext0 ext' → DenseHdrBounds h' →
    ArrLensOk h' vivFullArrs vs' → CoreWitnessInv F0 F_cur h' vs' →
    VivFrameDecOk h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
    VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
    VivMrkZero h'.max_vars.toNat vs'.mark → h'.dense_mode = 0#64 →
    h'.cur_vars = h0.cur_vars → h'.probing = h0.probing → h'.fuel.toNat ≤ h0.fuel.toNat →
    h'.arena_len = h0.arena_len → h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
    h'.extend_len = h0.extend_len → (DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h' vs') →
    arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat →
    vs'.red_refs = vs0.red_refs → (∀ a, a ∉ vivFullArrs → vs' a = vs0 a) →
    vs'.glue_used[23]? = vs0.glue_used[23]? →
    (rv = 1#64 ∨ rv = 2#64 ∨ rv = 20#64) → (rv = 20#64 → F0.Unsat) →
    (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
    Q (rv, ()) m'

private def vivClauseBrkPost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (cref nsz : BitVec 32) (h0 : FullHdr) (vs0 : ArrVals) (ext0 : List (BitVec 64))
    (R : Mem 64 → Prop) : BitVec 32 × Bool × BitVec 32 × BitVec 64 → Mem 64 → Prop
  | (i_b, confl, implied, _), mb =>
    ∃ (hb : FullHdr) (vsb : ArrVals) (extb : List (BitVec 64)),
      VivRel F0 F_cur hp h0 vs0 ext0 hb vsb extb ∧
      hb.oom = 0#64 ∧
      cref.toNat ∈ arenaClauseRefs vsb.arena hb.arena_len.toNat ∧
      arenaClauseGarb vsb.arena cref.toNat = false ∧
      nsz.toNat ≤ arenaClauseSize vsb.arena cref.toNat ∧
      ((vsb.tmp_lits.take nsz.toNat).map fun x => x.toNat / 2).Nodup ∧
      (∀ l ∈ (vsb.tmp_lits.take nsz.toNat).map BitVec.toNat,
        l ∈ arenaClauseLits vsb.arena cref.toNat) ∧
      (∀ l ∈ arenaClauseLits vsb.arena cref.toNat,
        l ∈ (vsb.tmp_lits.take nsz.toNat).map BitVec.toNat ∨
        (vsb.values[l]?.getD 0#8 = 0xFF#8 ∧ (vsb.level[l / 2]?.getD 0#32).toNat = 0)) ∧
      (hb.cur_level.toNat = nsz.toNat →
        ∀ L, 1 ≤ L → L ≤ hb.cur_level.toNat →
          (vsb.frame_dec[L]?.getD 0#32).toNat ^^^ 1 ∈ arenaClauseLits vsb.arena cref.toNat) ∧
      (implied ≠ 0xFFFFFFFF#32 → i_b ≠ nsz) ∧
      (confl = true → VivConflictOk F_cur hb vsb) ∧
      (confl = false → implied ≠ 0xFFFFFFFF#32 →
        implied.toNat < 2 * hb.cur_vars.toNat ∧ vsb.values[implied.toNat]?.getD 0#8 = 1#8) ∧
      (confl = false → implied = 0xFFFFFFFF#32 → i_b = nsz →
        hb.confl_type = 0#64 ∧
        ∀ l ∈ arenaClauseLits vsb.arena cref.toNat, vsb.values[l]?.getD 0#8 = 0xFF#8) ∧
      (Eq (hb.At hp) ⋆ array64 (hp - 2304#64) extb ⋆ ArrSet hb vivFullArrs vsb ⋆ R) mb

private def vivClauseLoopInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (cref nsz : BitVec 32) (h0 : FullHdr) (vs0 : ArrVals) (ext0 : List (BitVec 64))
    (R : Mem 64 → Prop) : BitVec 32 × BitVec 32 × BitVec 64 → Mem 64 → Prop
  | (i, implied, rlvl), mi =>
    ∃ (hb : FullHdr) (vsb : ArrVals) (extb : List (BitVec 64)),
      VivRel F0 F_cur hp h0 vs0 ext0 hb vsb extb ∧
      hb.oom = 0#64 ∧
      i.toNat ≤ nsz.toNat ∧
      implied = 0xFFFFFFFF#32 ∧
      rlvl.toNat = i.toNat ∧
      hb.confl_type = 0#64 ∧
      cref.toNat ∈ arenaClauseRefs vsb.arena hb.arena_len.toNat ∧
      arenaClauseGarb vsb.arena cref.toNat = false ∧
      nsz.toNat ≤ arenaClauseSize vsb.arena cref.toNat ∧
      ((vsb.tmp_lits.take nsz.toNat).map fun x => x.toNat / 2).Nodup ∧
      (∀ l ∈ (vsb.tmp_lits.take nsz.toNat).map BitVec.toNat,
        l ∈ arenaClauseLits vsb.arena cref.toNat) ∧
      (∀ l ∈ arenaClauseLits vsb.arena cref.toNat,
        l ∈ (vsb.tmp_lits.take nsz.toNat).map BitVec.toNat ∨
        (vsb.values[l]?.getD 0#8 = 0xFF#8 ∧ (vsb.level[l / 2]?.getD 0#32).toNat = 0)) ∧
      (∀ L, 1 ≤ L → L ≤ min hb.cur_level.toNat rlvl.toNat →
        (vsb.frame_dec[L]?.getD 0#32).toNat ^^^ 1 ∈ arenaClauseLits vsb.arena cref.toNat) ∧
      (∀ k < i.toNat, vsb.values[(vsb.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 ∧
        (rlvl.toNat < hb.cur_level.toNat →
          (vsb.level[(vsb.tmp_lits[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ rlvl.toNat)) ∧
      (Eq (hb.At hp) ⋆ array64 (hp - 2304#64) extb ⋆ ArrSet hb vivFullArrs vsb ⋆ R) mi

/-! ## 2. Post-Loop (`best_implied` + `finish` + clear `PH_VIV`) -/

private def vivClauseAfterLoopExpr (hp arPtr : BitVec 64) (cref nsz i_b : BitVec 32)
    (confl : Bool) (implied : BitVec 32) : Expr Val Cont [i64] :=
  @Expr.group Val Cont [i64] [[i32]]
    (fun _ => Blocks.cons
      (fun p_31 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
            args := (Arg.var i_b, Arg.var nsz, ()) }
          fun p_32 =>
          @Expr.call Val Cont [i64] "kissat_vivify_finish"
            [i64, i32, i32, .bool, i32, .bool] [i64]
            (Arg.var hp, Arg.var cref, Arg.var nsz, Arg.var confl, Arg.var p_31.fst,
              Arg.var p_32.fst, ())
            fun p_33 =>
            @Expr.group Val Cont [i64] [[]]
              (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.var p_33.fst, ())) Blocks.nil)
              fun Js =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                  args := (Arg.var p_33.fst, Arg.imm 2, ()) }
                fun p_2 =>
                Expr.jnz (Arg.var p_2.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                      args := (Arg.var p_33.fst, Arg.imm 20, ()) }
                    fun p =>
                    Expr.jnz (Arg.var p.fst)
                      (Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cref, ()) }
                        fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) }
                          fun p =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var arPtr, Arg.var p.fst, ()) }
                            fun p =>
                            Expr.load i32 (Arg.var p.fst) fun ld =>
                              Expr.let_
                                { sig := [i32, i32], code := OpCode.and i32,
                                  args := (Arg.var ld, Arg.imm 524288, ()) }
                                fun p =>
                                Expr.let_
                                  { sig := [i32, i32],
                                    code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                    args := (Arg.var p.fst, Arg.imm 0, ()) }
                                  fun p =>
                                  Expr.jnz (Arg.var p.fst)
                                    (Expr.let_
                                      { sig := [i32], code := OpCode.zext 32 64,
                                        args := (Arg.var cref, ()) }
                                      fun p =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.mul i64,
                                          args := (Arg.var p.fst, Arg.imm 4, ()) }
                                        fun p =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var arPtr, Arg.var p.fst, ()) }
                                          fun p =>
                                          Expr.let_
                                            { sig := [i32], code := OpCode.zext 32 64,
                                              args := (Arg.var cref, ()) }
                                            fun p_3 =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.mul i64,
                                                args := (Arg.var p_3.fst, Arg.imm 4, ()) }
                                              fun p_4 =>
                                              Expr.let_
                                                { sig := [i64, i64], code := OpCode.add i64,
                                                  args := (Arg.var arPtr, Arg.var p_4.fst, ()) }
                                                fun p_5 =>
                                                Expr.load i32 (Arg.var p_5.fst) fun ld =>
                                                  Expr.let_
                                                    { sig := [i32], code := OpCode.not i32,
                                                      args := (Arg.imm 1048576, ()) }
                                                    fun p_6 =>
                                                    Expr.let_
                                                      { sig := [i32, i32], code := OpCode.and i32,
                                                        args := (Arg.var ld, Arg.var p_6.fst, ()) }
                                                      fun p_7 =>
                                                      Expr.store (t := i32) (Arg.var p_7.fst)
                                                        (Arg.var p.fst)
                                                        (Expr.jump Js.fst ()))
                                    (Expr.jump Js.fst ()))
                      (Expr.jump Js.fst ()))
                  (Expr.jump Js.fst ()))
      Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
        args := (Arg.var implied, Arg.imm 4294967295, ()) }
      fun p_31 =>
      Expr.jnz (Arg.var p_31.fst)
        (@Expr.call Val Cont [i64] "kissat_vivify_best_implied" [i64, i32] [i32]
          (Arg.var hp, Arg.var nsz, ()) fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
        (Expr.jump Js.fst (Arg.var implied, ()))

private theorem viv_clause_after_loop_wp {Γ : Env}
    (hBest : Γ.Has "kissat_vivify_best_implied" vivBestImpliedSpec)
    (hFinish : Γ.Has "kissat_vivify_finish" vivFinishSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {cref nsz : BitVec 32}
    {h0 : FullHdr} {vs0 : ArrVals} {ext0 : List (BitVec 64)} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost}
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (hcr0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hsz_le0 : nsz.toNat ≤ h0.max_vars.toNat)
    (hQ : VivClausePostQ F0 F_cur hp h0 vs0 ext0 R Q)
    {i_b : BitVec 32} {confl : Bool} {implied : BitVec 32} {rlvl : BitVec 64} {mb : Mem 64}
    (hb_post : vivClauseBrkPost F0 F_cur hp cref nsz h0 vs0 ext0 R
      (i_b, confl, implied, rlvl) mb) :
    wp Γ Q X (vivClauseAfterLoopExpr hp h0.arena cref nsz i_b confl implied) mb := by
  rcases hb_post with ⟨hb, vsb, extb, rb, hoomb, hcr_b, hng_b, hsz_ar_b, hnd_tmp_b, htmp_sub_b,
    har_sub_b, hdec_b, hne_imp_b, hcok_b, himp_b, hall_b, hmb⟩
  have hmv_b : hb.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars rb.cfg
  have hsz_le_b : nsz.toNat ≤ hb.max_vars.toNat := by rw [hmv_b]; exact hsz_le0
  have htl_b : vsb.tmp_lits.length = hb.max_vars.toNat := rb.lens .tmp_lits (by decide)
  unfold vivClauseAfterLoopExpr
  refine wp_join_state (fun imp_f : BitVec 32 => (imp_f, ()))
    (fun imp_f m_f =>
      m_f = mb ∧
      (confl = false → imp_f ≠ 0xFFFFFFFF#32 →
        imp_f.toNat < 2 * hb.cur_vars.toNat ∧ vsb.values[imp_f.toNat]?.getD 0#8 = 1#8) ∧
      (confl = false → imp_f = 0xFFFFFFFF#32 → i_b = nsz →
        hb.confl_type = 0#64 ∧
        ∀ l ∈ arenaClauseLits vsb.arena cref.toNat, vsb.values[l]?.getD 0#8 = 0xFF#8)) ?_ ?_
  · intro _ imp_f m_f ⟨hm_eq, himp_f, hall_f⟩
    subst hm_eq
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hall' : confl = false → imp_f = 0xFFFFFFFF#32 → (i_b == nsz) = true →
              hb.confl_type = 0#64 ∧
              ∀ l ∈ arenaClauseLits vsb.arena cref.toNat, vsb.values[l]?.getD 0#8 = 0xFF#8 :=
            fun hc hi heq => hall_f hc hi (beq_iff_eq.mp heq)
          have hdec_f : imp_f = 0xFFFFFFFF#32 → hb.cur_level.toNat = nsz.toNat →
              ∀ i < hb.trail_end.toNat,
                let p := (vsb.trail[i]?.getD 0#32).toNat
                0 < (vsb.level[p / 2]?.getD 0#32).toNat →
                (vsb.level[p / 2]?.getD 0#32).toNat < hb.cur_level.toNat →
                vsb.reason[p / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
                p ^^^ 1 ∈ arenaClauseLits vsb.arena cref.toNat :=
            fun _ hcl => viv_clause_fdec_to_trail_dec rb.core rb.fdec (hdec_b hcl)
          refine viv_rel_finish_call hFinish hdw0 rb hoomb hsz_le_b hcr_b hng_b hsz_ar_b hnd_tmp_b
            htmp_sub_b har_sub_b hdec_f hcok_b himp_f hall' hmb _ ?_
          intro rv extf hf vsf mf rf hretf hunsf hmf
          dsimp only
          refine wp_join_state (fun _ : Unit => ()) (fun _ mend => Q (rv, ()) mend) ?_ ?_
          · intro _ _ mend hm_end
            sym => fsteps_nogrp; · ftactic => exact hm_end
          · intro Jf hJf
            have har_f : hf.arena = h0.arena := congrArg FullHdrCfg.arena rf.cfg
            have hcr_f : cref.toNat ∈ arenaClauseRefs vsf.arena hf.arena_len.toNat := by
              rw [rf.refs]; exact hcr0
            have hcref_f_wf := rf.core.arena.refs_wf cref.toNat hcr_f
            have har_f_len : vsf.arena.length = hf.arena_cap.toNat := rf.lens .arena (by decide)
            have hcref_f_lt : cref.toNat < vsf.arena.length := by
              have := rf.bounds.arena_len_le; omega
            replace hmf := viv_arena_carve hmf
            rw [har_f] at hmf
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine hJf () _ (viv_rel_ret_done (viv_rel_clear_viv rf hcr_f hcref_f_lt)
                    hretf hunsf Q hQ (viv_arena_merge ?_))
                  rw [har_f]; framecalc
              · ftactic =>
                  exact hJf () _ (viv_rel_ret_done rf hretf hunsf Q hQ
                    (viv_arena_uncarve (by rw [← har_f] at hmf; framecalc using hmf)))
              · ftactic =>
                  exact hJf () _ (viv_rel_ret_done rf hretf hunsf Q hQ
                    (viv_arena_uncarve (by rw [← har_f] at hmf; framecalc using hmf)))
              · ftactic =>
                  exact hJf () _ (viv_rel_ret_done rf hretf hunsf Q hQ
                    (viv_arena_uncarve (by rw [← har_f] at hmf; framecalc using hmf)))
  · intro J_imp hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hne_imp : implied ≠ 0xFFFFFFFF#32 := by assumption
          have htmp_lt_b : ∀ k < nsz.toNat,
              (vsb.tmp_lits[k]?.getD 0#32).toNat < 2 * hb.cur_vars.toNat := fun k hk =>
            rb.core.arena.lits_lt cref.toNat hcr_b hng_b _
              (htmp_sub_b _ (viv_clause_tmp_mem_take (by omega) hk))
          refine viv_rel_best_call hBest rb hsz_le_b htmp_lt_b hmb _ ?_
          intro bi hbi
          dsimp only
          exact hJ bi mb ⟨rfl, fun _ hne => hbi hne,
            fun _ _ heq => absurd heq (hne_imp_b hne_imp)⟩
      · ftactic =>
          exact ⟨rfl, himp_b, hall_b⟩

/-! ## 3. Decision Assign, Propagate & Implied-Literal Scan -/

private abbrev clOp {ts : List Ty} (sig : List Ty) (code : OpCode sig ts)
    (args : Tup (Arg Val) sig) : Op Val ts :=
  { sig := sig, code := code, args := args }

private theorem bv32_shr1_toNat (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  rw [show (x >>> 1#32) = x >>> 1 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private def vivClauseAssignPropExpr (hp arPtr tmpPtr valsPtr : BitVec 64)
    (cref nsz i dlit imp_l : BitVec 32) (rlvl_n : BitVec 64)
    (B : Cont [i32, .bool, i32, i64]) (L : Cont [i32, i32, i64]) : Expr Val Cont [i64] :=
  @Expr.call Val Cont [i64] "kissat_assign" [i64, i32, i32] []
    (Arg.var hp, Arg.var dlit, Arg.imm 4294967295, ()) fun _ =>
  Expr.let_ (clOp [i64, i64] (OpCode.add i64) (Arg.var hp, Arg.imm 152, ())) fun p_60 =>
  Expr.load i64 (Arg.var p_60.fst) fun ld_15 =>
  Expr.let_ (clOp [i32] (OpCode.zext 32 64) (Arg.var cref, ())) fun p_61 =>
  @Expr.call Val Cont [i64] "kissat_propagate_ignore" [i64, i64] [i64]
    (Arg.var hp, Arg.var p_61.fst, ()) fun p_62 =>
  Expr.let_ (clOp [i64, i64] (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
    (Arg.var p_62.fst, Arg.imm 2, ())) fun p_63 =>
  Expr.jnz (Arg.var p_63.fst)
    (@Expr.call Val Cont [i64] "kissat_backtrack" [i64, i64] []
      (Arg.var hp, Arg.imm 0, ()) fun _ =>
      Expr.let_ (clOp [i32] (OpCode.zext 32 64) (Arg.var cref, ())) fun p_65 =>
      Expr.let_ (clOp [i64, i64] (OpCode.mul i64) (Arg.var p_65.fst, Arg.imm 4, ())) fun p_66 =>
      Expr.let_ (clOp [i64, i64] (OpCode.add i64) (Arg.var arPtr, Arg.var p_66.fst, ())) fun p_67 =>
      Expr.let_ (clOp [i32] (OpCode.zext 32 64) (Arg.var cref, ())) fun p =>
      Expr.let_ (clOp [i64, i64] (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
      Expr.let_ (clOp [i64, i64] (OpCode.add i64) (Arg.var arPtr, Arg.var p.fst, ())) fun p =>
      Expr.load i32 (Arg.var p.fst) fun ld =>
      Expr.let_ (clOp [i32] (OpCode.not i32) (Arg.imm 1048576, ())) fun p =>
      Expr.let_ (clOp [i32, i32] (OpCode.and i32) (Arg.var ld, Arg.var p.fst, ())) fun p =>
      Expr.store (t := i32) (Arg.var p.fst) (Arg.var p_67.fst) (Expr.ret (Arg.imm 2, ())))
    (Expr.let_ (clOp [i64, i64] (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
      (Arg.var p_62.fst, Arg.imm 1, ())) fun p_64 =>
    Expr.jnz (Arg.var p_64.fst)
      (Expr.jump B (Arg.var i, Arg.imm true, Arg.var imp_l, Arg.var rlvl_n, ()))
      (Expr.let_ (clOp [i64, i64] (OpCode.add i64) (Arg.var hp, Arg.imm 360, ())) fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld_tp =>
      @Expr.group Val Cont [i64] [[i32, i32]]
        (fun _ => Blocks.cons
          (fun p =>
            Expr.let_ (clOp [i32, i32] (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
              (Arg.var p.fst, Arg.imm 4294967295, ())) fun p_65 =>
            Expr.jnz (Arg.var p_65.fst)
              (Expr.jump B (Arg.var i, Arg.imm false, Arg.var p.fst, Arg.var rlvl_n, ()))
              (Expr.let_ (clOp [i32, i32] (OpCode.add i32) (Arg.var i, Arg.imm 1, ())) fun p_66 =>
                Expr.jump L (Arg.var p_66.fst, Arg.var p.fst, Arg.var rlvl_n, ())))
          Blocks.nil)
        fun Js_b =>
        @Expr.group Val Cont [i64] [[i32]]
          (fun Js_3 => Blocks.cons
            (fun p =>
              Expr.let_ (clOp [i32, i32] (OpCode.cmp CmpOp.ult i32 Ty.bool (by decide))
                (Arg.var p.fst, Arg.var nsz, ())) fun p_65 =>
              Expr.jnz (Arg.var p_65.fst)
                (Expr.let_ (clOp [i32] (OpCode.zext 32 64) (Arg.var p.fst, ())) fun p_66 =>
                Expr.let_ (clOp [i64, i64] (OpCode.mul i64) (Arg.var p_66.fst, Arg.imm 4, ()))
                  fun p_67 =>
                Expr.let_ (clOp [i64, i64] (OpCode.add i64) (Arg.var tmpPtr, Arg.var p_67.fst, ()))
                  fun p_68 =>
                Expr.load i32 (Arg.var p_68.fst) fun ld_16 =>
                @Expr.group Val Cont [i64] [[]]
                  (fun _ => Blocks.cons
                    (fun _ =>
                      Expr.let_ (clOp [i32, i32] (OpCode.add i32) (Arg.var p.fst, Arg.imm 1, ()))
                        fun p =>
                      Expr.jump Js_3.fst (Arg.var p.fst, ()))
                    Blocks.nil)
                  fun Js_4 =>
                  Expr.let_ (clOp [i32] (OpCode.zext 32 64) (Arg.var ld_16, ())) fun p_69 =>
                  Expr.let_ (clOp [i64, i64] (OpCode.add i64)
                    (Arg.var valsPtr, Arg.var p_69.fst, ())) fun p_70 =>
                  Expr.load i8 (Arg.var p_70.fst) fun ld_17 =>
                  Expr.let_ (clOp [i32] (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p_71 =>
                  Expr.let_ (clOp [i8] (OpCode.sext 8 32) (Arg.var ld_17, ())) fun p_72 =>
                  Expr.let_ (clOp [i8] (OpCode.sext 8 32) (Arg.var p_71.fst, ())) fun p_73 =>
                  Expr.let_ (clOp [i32, i32] (OpCode.cmp CmpOp.sgt i32 Ty.bool (by decide))
                    (Arg.var p_72.fst, Arg.var p_73.fst, ())) fun p_74 =>
                  Expr.jnz (Arg.var p_74.fst)
                    (Expr.let_ (clOp [i32, i32] (OpCode.lshr i32) (Arg.var ld_16, Arg.imm 1, ()))
                      fun p_75 =>
                    Expr.let_ (clOp [i32] (OpCode.zext 32 64) (Arg.var p_75.fst, ())) fun p_76 =>
                    Expr.let_ (clOp [i64, i64] (OpCode.mul i64) (Arg.var p_76.fst, Arg.imm 4, ()))
                      fun p_77 =>
                    Expr.let_ (clOp [i64, i64] (OpCode.add i64)
                      (Arg.var ld_tp, Arg.var p_77.fst, ())) fun p_78 =>
                    Expr.load i32 (Arg.var p_78.fst) fun ld_v =>
                    Expr.let_ (clOp [i32] (OpCode.zext 32 64) (Arg.var ld_v, ())) fun p_79 =>
                    Expr.let_ (clOp [i64, i64] (OpCode.cmp CmpOp.uge i64 Ty.bool (by decide))
                      (Arg.var p_79.fst, Arg.var ld_15, ())) fun p_80 =>
                    Expr.jnz (Arg.var p_80.fst)
                      (Expr.jump Js_b.fst (Arg.var ld_16, Arg.var p.fst, ()))
                      (Expr.jump Js_4.fst ()))
                    (Expr.jump Js_4.fst ()))
                (Expr.jump Js_b.fst (Arg.var imp_l, Arg.var p.fst, ())))
            Blocks.nil)
          fun Js => Expr.jump Js.fst (Arg.imm 0, ())))

private theorem viv_clause_assign_prop_wp {Γ : Env}
    (hAssign : Γ.Has "kissat_assign" Backtrack.assignSpec)
    (hProp : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {cref nsz i lit : BitVec 32}
    {rlvl_n : BitVec 64}
    {h0 hb : FullHdr} {vs0 vsb : ArrVals} {ext0 extb : List (BitVec 64)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {B : Cont [i32, .bool, i32, i64]} {L : Cont [i32, i32, i64]}
    (hQ : VivClausePostQ F0 F_cur hp h0 vs0 ext0 R Q)
    (hB : ∀ bst m', vivClauseBrkPost F0 F_cur hp cref nsz h0 vs0 ext0 R bst m' →
      B (bst.1, bst.2.1, bst.2.2.1, bst.2.2.2, ()) m')
    (hL : ∀ lst m', lst.1 = i + 1#32 →
      vivClauseLoopInv F0 F_cur hp cref nsz h0 vs0 ext0 R lst m' →
      L (lst.1, lst.2.1, lst.2.2, ()) m')
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (rb : VivRel F0 F_cur hp h0 vs0 ext0 hb vsb extb) (hoomb : hb.oom = 0#64)
    (hconfl0 : hb.confl_type = 0#64)
    (hi_lt : i.toNat < nsz.toNat) (hrl_n : rlvl_n.toNat = i.toNat + 1)
    (hcl_le : hb.cur_level.toNat ≤ i.toNat)
    (hsz_le : nsz.toNat ≤ hb.max_vars.toNat)
    (hcr_b : cref.toNat ∈ arenaClauseRefs vsb.arena hb.arena_len.toNat)
    (hng_b : arenaClauseGarb vsb.arena cref.toNat = false)
    (hsz_ar_b : nsz.toNat ≤ arenaClauseSize vsb.arena cref.toNat)
    (hnd_tmp_b : ((vsb.tmp_lits.take nsz.toNat).map fun x => x.toNat / 2).Nodup)
    (htmp_sub_b : ∀ l ∈ (vsb.tmp_lits.take nsz.toNat).map BitVec.toNat,
      l ∈ arenaClauseLits vsb.arena cref.toNat)
    (har_sub_b : ∀ l ∈ arenaClauseLits vsb.arena cref.toNat,
      l ∈ (vsb.tmp_lits.take nsz.toNat).map BitVec.toNat ∨
      (vsb.values[l]?.getD 0#8 = 0xFF#8 ∧ (vsb.level[l / 2]?.getD 0#32).toNat = 0))
    (hdec_b : ∀ L, 1 ≤ L → L ≤ hb.cur_level.toNat →
      (vsb.frame_dec[L]?.getD 0#32).toNat ^^^ 1 ∈ arenaClauseLits vsb.arena cref.toNat)
    (hff_b : ∀ k < i.toNat, vsb.values[(vsb.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8)
    (hlit_eq : vsb.tmp_lits[i.toNat]?.getD 0#32 = lit)
    (hbv0 : vsb.values[lit.toNat]?.getD 0#8 = 0#8)
    {m_as : Mem 64}
    (hm_pre : (Eq ((hb.set_cur_level (hb.cur_level + 1#64)).At hp) ⋆ array64 (hp - 2304#64) extb ⋆
      ArrSet (hb.set_cur_level (hb.cur_level + 1#64)) vivFullArrs
        { vsb with
          frame_trail := vsb.frame_trail.set (hb.cur_level + 1#64).toNat
            (BitVec.setWidth 32 hb.trail_end)
          frame_dec := vsb.frame_dec.set (hb.cur_level + 1#64).toNat (lit ^^^ 1#32) } ⋆ R) m_as) :
    wp Γ Q X (vivClauseAssignPropExpr hp h0.arena h0.tmp_lits h0.values cref nsz i (lit ^^^ 1#32)
      0xFFFFFFFF#32 rlvl_n B L) m_as := by
  unfold vivClauseAssignPropExpr
  have htl_b : vsb.tmp_lits.length = hb.max_vars.toNat := rb.lens .tmp_lits (by decide)
  have hvl_b : vsb.values.length = 2 * hb.max_vars.toNat := rb.lens .values (by decide)
  have hfd_b : vsb.frame_dec.length = hb.max_vars.toNat + 1 := rb.lens .frame_dec (by decide)
  have hlit_mem : lit.toNat ∈ arenaClauseLits vsb.arena cref.toNat := by
    have hm := viv_clause_tmp_mem_take (tmp := vsb.tmp_lits) (by omega) hi_lt
    rw [hlit_eq] at hm; exact htmp_sub_b _ hm
  have hlit_lt : lit.toNat < 2 * hb.cur_vars.toNat :=
    rb.core.arena.lits_lt cref.toNat hcr_b hng_b _ hlit_mem
  have hxor_lt : (lit ^^^ 1#32).toNat < 2 * hb.cur_vars.toNat := by
    rw [bv32_xor1_toNat]; exact xor1_lt_two_mul hlit_lt
  refine viv_rel_assign_call hAssign (Arg.var (t := i32) (lit ^^^ 1#32))
    (Arg.imm (t := i32) 4294967295) rb rfl hxor_lt (viv_clause_val0_xor1 rb.core hlit_lt hbv0)
    hm_pre _ ?_
  intro m_a
  dsimp only
  intro r_a hnl1 hm_a
  let h1 := hb.set_cur_level (hb.cur_level + 1#64)
  let vs1 : ArrVals :=
    { vsb with
      frame_trail := vsb.frame_trail.set (hb.cur_level + 1#64).toNat
        (BitVec.setWidth 32 hb.trail_end)
      frame_dec := vsb.frame_dec.set (hb.cur_level + 1#64).toNat (lit ^^^ 1#32) }
  let ha := assignHdrSet h1 (lit ^^^ 1#32) vs1.flags (BitVec.ofNat 32 h1.cur_level.toNat)
  let vsa := assignVals h1 vs1 (lit ^^^ 1#32) 0xFFFFFFFF#32
  have hvl_lt : lit.toNat < vsb.values.length := by have := rb.bounds.cur_vars_le; omega
  obtain ⟨hdec_lit, hdec_pres, hdec_lvl0⟩ := viv_clause_decide_pres rb.core hlit_lt hvl_lt hbv0
  have hconfl_a : ha.confl_type = 0#64 := by
    have : ha.confl_type = hb.confl_type := by cases hb; rfl
    exact this.trans hconfl0
  have hcl_a : ha.cur_level.toNat = hb.cur_level.toNat + 1 := by
    show (hb.cur_level + 1#64).toNat = _; exact hnl1
  have hdec_a : ∀ Lv, 1 ≤ Lv → Lv ≤ ha.cur_level.toNat →
      (vsa.frame_dec[Lv]?.getD 0#32).toNat ^^^ 1 ∈ arenaClauseLits vsa.arena cref.toNat := by
    intro Lv h1L hL
    have har_eq : vsa.arena = vsb.arena := rfl
    rw [har_eq]
    rw [hcl_a] at hL
    by_cases htop : Lv = hb.cur_level.toNat + 1
    · have hget : vsa.frame_dec[Lv]?.getD 0#32 = lit ^^^ 1#32 := by
        show (vsb.frame_dec.set (hb.cur_level + 1#64).toNat (lit ^^^ 1#32))[Lv]?.getD 0#32 = _
        rw [hnl1, htop, List.getElem?_set_self (by omega)]; rfl
      rw [hget, bv32_xor1_toNat, nat_xor1_xor1]; exact hlit_mem
    · have hget : vsa.frame_dec[Lv]?.getD 0#32 = vsb.frame_dec[Lv]?.getD 0#32 := by
        show (vsb.frame_dec.set (hb.cur_level + 1#64).toNat (lit ^^^ 1#32))[Lv]?.getD 0#32 = _
        rw [hnl1, List.getElem?_set_ne (by omega)]
      rw [hget]; exact hdec_b Lv h1L (by omega)
  have har_sub_a : ∀ l ∈ arenaClauseLits vsa.arena cref.toNat,
      l ∈ (vsa.tmp_lits.take nsz.toNat).map BitVec.toNat ∨
      (vsa.values[l]?.getD 0#8 = 0xFF#8 ∧ (vsa.level[l / 2]?.getD 0#32).toNat = 0) := by
    intro l hl
    rcases har_sub_b l hl with hmem | ⟨hff, hlv0⟩
    · exact Or.inl hmem
    · have hlt_l := rb.core.arena.lits_lt cref.toNat hcr_b hng_b l hl
      exact Or.inr ⟨hdec_pres l hlt_l hff, hdec_lvl0 l hlt_l hff hlv0⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine viv_rel_prop_call hProp (Arg.var (t := i64) (BitVec.setWidth 64 cref)) r_a hdw0
          hm_a _ ?_
        intro pr ext_p hp_r vs_p m_p r_p hprop _ hm_p
        dsimp only
        have har_a_eq : vsa.arena = vsb.arena := rfl
        have htl_p_eq : vs_p.tmp_lits = vsa.tmp_lits := hprop.unowned .tmp_lits (by decide)
        have htl_a_eq : vsa.tmp_lits = vsb.tmp_lits := rfl
        have hfd_p_eq : vs_p.frame_dec = vsa.frame_dec := hprop.unowned .frame_dec (by decide)
        have hal_a : ha.arena_len = hb.arena_len := by cases hb; rfl
        have hcv_a : ha.cur_vars = hb.cur_vars := by cases hb; rfl
        have hcr_a : cref.toNat ∈ arenaClauseRefs vsa.arena ha.arena_len.toNat := by
          rw [hal_a, har_a_eq]; exact hcr_b
        have hcr_p : cref.toNat ∈ arenaClauseRefs vs_p.arena hp_r.arena_len.toNat := by
          rw [r_p.refs, ← rb.refs]; exact hcr_b
        have hng_p : arenaClauseGarb vs_p.arena cref.toNat = false :=
          (hprop.arena_perm.2 cref.toNat hcr_a).2.1.trans hng_b
        have hsz_ar_p : nsz.toNat ≤ arenaClauseSize vs_p.arena cref.toNat := by
          have h := (hprop.arena_perm.2 cref.toNat hcr_a).1
          change arenaClauseSize vs_p.arena cref.toNat = arenaClauseSize vsb.arena cref.toNat at h
          omega
        have hlits_p : (arenaClauseLits vs_p.arena cref.toNat).Perm
            (arenaClauseLits vsa.arena cref.toNat) := (hprop.arena_perm.2 cref.toNat hcr_a).2.2
        have hnd_tmp_p : ((vs_p.tmp_lits.take nsz.toNat).map fun x => x.toNat / 2).Nodup := by
          rw [htl_p_eq, htl_a_eq]; exact hnd_tmp_b
        have htmp_sub_p : ∀ l ∈ (vs_p.tmp_lits.take nsz.toNat).map BitVec.toNat,
            l ∈ arenaClauseLits vs_p.arena cref.toNat := fun l hl => by
          rw [htl_p_eq] at hl
          exact hlits_p.mem_iff.mpr (htmp_sub_b l hl)
        have har_sub_p : ∀ l ∈ arenaClauseLits vs_p.arena cref.toNat,
            l ∈ (vs_p.tmp_lits.take nsz.toNat).map BitVec.toNat ∨
            (vs_p.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs_p.level[l / 2]?.getD 0#32).toNat = 0) := by
          intro l hl
          have hl_a := hlits_p.mem_iff.mp hl
          rcases har_sub_a l hl_a with hmem | ⟨hff, hlv0⟩
          · exact Or.inl (by rw [htl_p_eq]; exact hmem)
          · have hlt_l : l < 2 * ha.cur_vars.toNat := by
              rw [hcv_a]; exact rb.core.arena.lits_lt cref.toNat hcr_b hng_b l hl_a
            have hne0 : vsa.values[l]?.getD 0#8 ≠ 0#8 := by rw [hff]; decide
            exact Or.inr ⟨by rw [hprop.values_pres l hlt_l hne0]; exact hff,
              by rw [hprop.level_pres_vals l hlt_l hne0]; exact hlv0⟩
        have hcl_p : hp_r.cur_level = ha.cur_level := hprop.cur_level
        have hdec_p : ∀ Lv, 1 ≤ Lv → Lv ≤ hp_r.cur_level.toNat →
            (vs_p.frame_dec[Lv]?.getD 0#32).toNat ^^^ 1 ∈
              arenaClauseLits vs_p.arena cref.toNat := by
          intro Lv h1L hL
          rw [hfd_p_eq]
          rw [hcl_p] at hL
          exact hlits_p.mem_iff.mpr (hdec_a Lv h1L hL)
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine viv_rel_bt_call hBt (Arg.imm (t := i64) 0) r_p hm_p _ ?_
              intro hbt vsbt mbt rbt _ _ _ hmbt
              have har_bt : hbt.arena = h0.arena := congrArg FullHdrCfg.arena rbt.cfg
              have hcr_bt : cref.toNat ∈ arenaClauseRefs vsbt.arena hbt.arena_len.toNat := by
                rw [rbt.refs, ← rb.refs]; exact hcr_b
              have hwf_bt := rbt.core.arena.refs_wf cref.toNat hcr_bt
              have har_bt_len : vsbt.arena.length = hbt.arena_cap.toNat :=
                rbt.lens .arena (by decide)
              have hcref_bt_lt : cref.toNat < vsbt.arena.length := by
                have := rbt.bounds.arena_len_le; omega
              replace hmbt := viv_arena_carve hmbt
              rw [har_bt] at hmbt
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine viv_rel_ret_done (viv_rel_clear_viv rbt hcr_bt hcref_bt_lt)
                      (Or.inr (Or.inl rfl)) (fun h => by cases h) Q hQ (viv_arena_merge ?_)
                    rw [har_bt]; framecalc
          · ftactic =>
              have hpr1 : pr = 1#64 := by assumption
              exact hB (i, true, 0xFFFFFFFF#32, rlvl_n) m_p
                ⟨hp_r, vs_p, ext_p, r_p, (hprop.on_1 hpr1).1, hcr_p, hng_p, hsz_ar_p, hnd_tmp_p,
                  htmp_sub_p, har_sub_p, fun _ => hdec_p, fun h => absurd rfl h,
                  fun _ => (hprop.on_1 hpr1).2, fun h => Bool.noConfusion h,
                  fun _ _ hiz => absurd (congrArg BitVec.toNat hiz) (by omega), hm_p⟩
          · ftactic =>
              have hpr_ne2 : pr ≠ 2#64 := by assumption
              have hpr_ne1 : pr ≠ 1#64 := by assumption
              have hpr0 : pr = 0#64 := by
                rcases hprop.ret with rfl | rfl | rfl
                · rfl
                · exact absurd rfl hpr_ne1
                · exact absurd rfl hpr_ne2
              have hoom_a : ha.oom = 0#64 := by cases hb; exact hoomb
              have hoom_p : hp_r.oom = 0#64 := (hprop.on_0 hpr0).2.2 hoom_a
              have hconfl_p : hp_r.confl_type = 0#64 := (hprop.on_0 hpr0).2.1 hconfl_a
              have htl_p_len : vs_p.tmp_lits.length = hp_r.max_vars.toNat :=
                r_p.lens .tmp_lits (by decide)
              have hvl_p_len : vs_p.values.length = 2 * hp_r.max_vars.toNat :=
                r_p.lens .values (by decide)
              have htp_p_len : vs_p.trail_pos.length = hp_r.max_vars.toNat :=
                r_p.lens .trail_pos (by decide)
              have hmv_p : hp_r.max_vars = hb.max_vars := by
                have := congrArg FullHdrCfg.max_vars (r_p.cfg.symm.trans rb.cfg)
                exact this.symm
              have hsz_le_p : nsz.toNat ≤ hp_r.max_vars.toNat := by rw [hmv_p]; exact hsz_le
              have htmp_pt : hp_r.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits r_p.cfg
              have hval_pt : hp_r.values = h0.values := congrArg FullHdrCfg.values r_p.cfg
              have h132 : (1 : BitVec 32).toNat = 1 := rfl
              have hmx_p := r_p.bounds.max_vars_lt; unfold dimacsBound at hmx_p
              refine wp_while_break_state
                (fun b : BitVec 32 × BitVec 32 => (b.1, b.2, ()))
                (fun b m_e =>
                  m_e = m_p ∧
                  (b.1 ≠ 0xFFFFFFFF#32 →
                    b.1.toNat < 2 * hp_r.cur_vars.toNat ∧
                    vs_p.values[b.1.toNat]?.getD 0#8 = 1#8))
                (fun mi : BitVec 32 => (mi, ()))
                (fun mi : BitVec 32 => nsz.toNat - mi.toNat)
                (fun mi m_i => m_i = m_p ∧ mi.toNat ≤ nsz.toNat) ?_ ?_ ?_
              · intro _ ⟨imp_m, _⟩ m_e ⟨hm_eq, himp_m⟩
                subst m_e
                dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hne_m : imp_m ≠ 0xFFFFFFFF#32 := by assumption
                      exact hB (i, false, imp_m, rlvl_n) m_p
                        ⟨hp_r, vs_p, ext_p, r_p, hoom_p, hcr_p, hng_p, hsz_ar_p, hnd_tmp_p,
                          htmp_sub_p, har_sub_p, fun _ => hdec_p,
                          fun _ heq => absurd (congrArg BitVec.toNat heq) (by omega),
                          fun h => Bool.noConfusion h, fun _ hne => himp_m hne,
                          fun _ heq _ => absurd heq hne_m, hm_p⟩
                  · ftactic =>
                      have heq_m : imp_m = 0xFFFFFFFF#32 := by assumption
                      have h132' : (1#32 : BitVec 32).toNat = 1 := rfl
                      refine hL (i + 1#32, imp_m, rlvl_n) m_p rfl
                        ⟨hp_r, vs_p, ext_p, r_p, hoom_p,
                          by rw [BitVec.toNat_add, h132']; omega, heq_m,
                          by rw [BitVec.toNat_add, h132']; omega, hconfl_p, hcr_p, hng_p,
                          hsz_ar_p, hnd_tmp_p, htmp_sub_p, har_sub_p,
                          fun Lv h1L hL => hdec_p Lv h1L (Nat.le_trans hL (Nat.min_le_left _ _)),
                          fun k hk => ⟨?_, fun hlt => by rw [hcl_p, hcl_a] at hlt; omega⟩, hm_p⟩
                      rw [htl_p_eq, htl_a_eq]
                      rw [BitVec.toNat_add, h132'] at hk
                      have hk' : k < i.toNat + 1 := by omega
                      by_cases hki : k = i.toNat
                      · subst hki
                        rw [hlit_eq]
                        have hvp := hprop.values_pres lit.toNat
                          (show lit.toNat < 2 * hb.cur_vars.toNat from hlit_lt)
                          (by change vsa.values[lit.toNat]?.getD 0#8 ≠ 0#8; rw [hdec_lit]; decide)
                        rw [hvp]; exact hdec_lit
                      · have hk_lt : k < i.toNat := by omega
                        have hk_mem := htmp_sub_b _
                          (viv_clause_tmp_mem_take (tmp := vsb.tmp_lits) (k := k)
                            (by omega) (by omega))
                        have hk_lt_cv := rb.core.arena.lits_lt cref.toNat hcr_b hng_b _ hk_mem
                        have hff_a := hdec_pres _ hk_lt_cv (hff_b k hk_lt)
                        have hvp := hprop.values_pres (vsb.tmp_lits[k]?.getD 0#32).toNat
                          (show (vsb.tmp_lits[k]?.getD 0#32).toNat < 2 * hb.cur_vars.toNat from
                            hk_lt_cv)
                          (by change vsa.values[_]?.getD 0#8 ≠ 0#8; rw [hff_a]; decide)
                        rw [hvp]; exact hff_a
              · intro B_mi L_mi mi m_i hB_mi hRec_mi ⟨hm_eq, hmi_le⟩
                subst m_i
                dsimp only at hRec_mi ⊢
                have hm_c := viv_mi_carve hm_p
                rw [htmp_pt, hval_pt] at hm_c
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hmi_lt : mi.toNat < nsz.toNat := by assumption
                      have hmi_tl : mi.toNat < vs_p.tmp_lits.length := by omega
                      have hol_mem : vs_p.tmp_lits[mi.toNat].toNat ∈
                          arenaClauseLits vs_p.arena cref.toNat := by
                        have h := viv_clause_tmp_mem_take (tmp := vs_p.tmp_lits) (by omega) hmi_lt
                        rw [List.getElem?_eq_getElem hmi_tl, Option.getD_some] at h
                        exact htmp_sub_p _ h
                      have hol_lt : vs_p.tmp_lits[mi.toNat].toNat < 2 * hp_r.cur_vars.toNat :=
                        r_p.core.arena.lits_lt cref.toNat hcr_p hng_p _ hol_mem
                      have hol_vl : vs_p.tmp_lits[mi.toNat].toNat < vs_p.values.length := by
                        have := r_p.bounds.cur_vars_le; omega
                      have hol_tp : (vs_p.tmp_lits[mi.toNat] >>> 1#32).toNat <
                          vs_p.trail_pos.length := by
                        rw [bv32_shr1_toNat]
                        have := r_p.bounds.cur_vars_le; omega
                      refine wp_join_state (fun _ : Unit => ()) (fun _ mj => mj = m_p) ?_ ?_
                      · intro _ _ mj hmj
                        subst mj
                        dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rw [BitVec.toNat_add, h132]; omega
                          · ftactic =>
                              exact ⟨rfl, by rw [BitVec.toNat_add, h132]; omega⟩
                      · intro J_mi hJ_mi
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hsgt : (0#32).slt ((vs_p.values[
                                  vs_p.tmp_lits[mi.toNat].toNat]).signExtend 32) = true := by
                                assumption
                              have hval1 := viv_clause_vals_one_of_sgt0 r_p.core hol_lt hol_vl hsgt
                              exact hB_mi (vs_p.tmp_lits[mi.toNat], mi) m_p
                                ⟨rfl, fun _ => ⟨hol_lt, hval1⟩⟩
                          · ftactic => exact hJ_mi () m_p rfl
                          · ftactic => exact hJ_mi () m_p rfl
                  · ftactic =>
                      exact hB_mi (0xFFFFFFFF#32, mi) m_p ⟨rfl, fun h => absurd rfl h⟩
              · intro _ _ _ hL_mi
                exact hL_mi 0#32 m_p ⟨rfl, Nat.zero_le _⟩

/-! ## 4. Main Phase (`sort_by_counts` + Reuse/Decide Loop + `after_loop`) -/

private def vivClauseMainPhaseExpr (hp arPtr tmpPtr valsPtr : BitVec 64)
    (cref nsz : BitVec 32) : Expr Val Cont [i64] :=
  @Expr.call Val Cont [i64] "kissat_vivify_sort_by_counts" [i64, i32] []
    (Arg.var hp, Arg.var nsz, ()) fun _ =>
  Expr.let_ (clOp [i64, i64] (OpCode.add i64) (Arg.var hp, Arg.imm 832, ())) fun p_26 =>
  Expr.load i64 (Arg.var p_26.fst) fun ld_8 =>
  Expr.let_ (clOp [i64, i64] (OpCode.add i64) (Arg.var hp, Arg.imm 840, ())) fun p_27 =>
  Expr.load i64 (Arg.var p_27.fst) fun ld_9 =>
  Expr.let_ (clOp [i64, i64] (OpCode.add i64) (Arg.var hp, Arg.imm 528, ())) fun p_28 =>
  Expr.store (t := i64) (Arg.imm 0) (Arg.var p_28.fst)
    (Expr.let_ (clOp [i64, i64] (OpCode.add i64) (Arg.var hp, Arg.imm 176, ())) fun p_29 =>
    Expr.store (t := i64) (Arg.imm 4294967295) (Arg.var p_29.fst)
      (@Expr.group Val Cont [i64] [[i32, .bool, i32, i64]]
        (fun _ => Blocks.cons
          (fun p_30 =>
            vivClauseAfterLoopExpr hp arPtr cref nsz p_30.fst p_30.snd.fst p_30.snd.snd.fst)
          Blocks.nil)
        fun Js =>
        @Expr.group Val Cont [i64] [[i32, i32, i64]]
          (fun Js_1 => Blocks.cons
            (fun p_30 =>
              Expr.let_ (clOp [i32, i32] (OpCode.cmp CmpOp.ult i32 Ty.bool (by decide))
                (Arg.var p_30.fst, Arg.var nsz, ())) fun p_31 =>
              Expr.jnz (Arg.var p_31.fst)
                (Expr.let_ (clOp [i32] (OpCode.zext 32 64) (Arg.var p_30.fst, ())) fun p_32 =>
                Expr.let_ (clOp [i64, i64] (OpCode.mul i64) (Arg.var p_32.fst, Arg.imm 4, ()))
                  fun p_33 =>
                Expr.let_ (clOp [i64, i64] (OpCode.add i64) (Arg.var tmpPtr, Arg.var p_33.fst, ()))
                  fun p_34 =>
                Expr.load i32 (Arg.var p_34.fst) fun ld_10 =>
                @Expr.group Val Cont [i64] [[i32, i64]]
                  (fun _ => Blocks.cons
                    (fun p_35 =>
                      Expr.let_ (clOp [i32] (OpCode.zext 32 64) (Arg.var ld_10, ())) fun p_36 =>
                      Expr.let_ (clOp [i64, i64] (OpCode.add i64)
                        (Arg.var valsPtr, Arg.var p_36.fst, ())) fun p_37 =>
                      Expr.load i8 (Arg.var p_37.fst) fun ld_11 =>
                      Expr.let_ (clOp [i32] (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p_38 =>
                      Expr.let_ (clOp [i8] (OpCode.sext 8 32) (Arg.var ld_11, ())) fun p_39 =>
                      Expr.let_ (clOp [i8] (OpCode.sext 8 32) (Arg.var p_38.fst, ())) fun p_40 =>
                      Expr.let_ (clOp [i32, i32] (OpCode.cmp CmpOp.slt i32 Ty.bool (by decide))
                        (Arg.var p_39.fst, Arg.var p_40.fst, ())) fun p_41 =>
                      Expr.jnz (Arg.var p_41.fst)
                        (Expr.let_ (clOp [i32, i32] (OpCode.add i32)
                          (Arg.var p_35.fst, Arg.imm 1, ())) fun p =>
                        Expr.jump Js_1.fst
                          (Arg.var p.fst, Arg.var p_30.snd.fst, Arg.var p_35.snd.fst, ()))
                        (Expr.let_ (clOp [i32] (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p_42 =>
                        Expr.let_ (clOp [i8] (OpCode.sext 8 32) (Arg.var ld_11, ())) fun p_43 =>
                        Expr.let_ (clOp [i8] (OpCode.sext 8 32) (Arg.var p_42.fst, ())) fun p_44 =>
                        Expr.let_ (clOp [i32, i32] (OpCode.cmp CmpOp.sgt i32 Ty.bool (by decide))
                          (Arg.var p_43.fst, Arg.var p_44.fst, ())) fun p_45 =>
                        Expr.jnz (Arg.var p_45.fst)
                          (Expr.jump Js.fst
                            (Arg.var p_35.fst, Arg.imm false, Arg.var ld_10,
                              Arg.var p_35.snd.fst, ()))
                          (Expr.let_ (clOp [i64, i64] (OpCode.add i64)
                            (Arg.var hp, Arg.imm 160, ())) fun p_46 =>
                          Expr.load i64 (Arg.var p_46.fst) fun ld_12 =>
                          Expr.let_ (clOp [i64, i64] (OpCode.add i64)
                            (Arg.var ld_12, Arg.imm 1, ())) fun p_47 =>
                          Expr.let_ (clOp [i64, i64] (OpCode.add i64)
                            (Arg.var hp, Arg.imm 768, ())) fun p_48 =>
                          Expr.load i64 (Arg.var p_48.fst) fun ld_13 =>
                          Expr.let_ (clOp [i64, i64] (OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide))
                            (Arg.var p_47.fst, Arg.var ld_13, ())) fun p_49 =>
                          Expr.jnz (Arg.var p_49.fst)
                            (Expr.jump Js.fst
                              (Arg.var p_35.fst, Arg.imm false, Arg.var p_30.snd.fst,
                                Arg.var p_35.snd.fst, ()))
                            (Expr.let_ (clOp [i64, i64] (OpCode.mul i64)
                              (Arg.var p_47.fst, Arg.imm 4, ())) fun p_50 =>
                            Expr.let_ (clOp [i64, i64] (OpCode.add i64)
                              (Arg.var ld_8, Arg.var p_50.fst, ())) fun p_51 =>
                            Expr.let_ (clOp [i64, i64] (OpCode.add i64)
                              (Arg.var hp, Arg.imm 144, ())) fun p_52 =>
                            Expr.load i64 (Arg.var p_52.fst) fun ld_14 =>
                            Expr.let_ (clOp [i64] (OpCode.trunc 64 32) (Arg.var ld_14, ()))
                              fun p_53 =>
                            Expr.store (t := i32) (Arg.var p_53.fst) (Arg.var p_51.fst)
                              (Expr.let_ (clOp [i64, i64] (OpCode.mul i64)
                                (Arg.var p_47.fst, Arg.imm 4, ())) fun p_54 =>
                              Expr.let_ (clOp [i64, i64] (OpCode.add i64)
                                (Arg.var ld_9, Arg.var p_54.fst, ())) fun p_55 =>
                              Expr.let_ (clOp [i32, i32] (OpCode.xor i32)
                                (Arg.var ld_10, Arg.imm 1, ())) fun p_56 =>
                              Expr.store (t := i32) (Arg.var p_56.fst) (Arg.var p_55.fst)
                                (Expr.let_ (clOp [i64, i64] (OpCode.add i64)
                                  (Arg.var hp, Arg.imm 160, ())) fun p_57 =>
                                Expr.store (t := i64) (Arg.var p_47.fst) (Arg.var p_57.fst)
                                  (Expr.let_ (clOp [i32, i32] (OpCode.xor i32)
                                    (Arg.var ld_10, Arg.imm 1, ())) fun p_58 =>
                                  vivClauseAssignPropExpr hp arPtr tmpPtr valsPtr cref nsz
                                    p_35.fst p_58.fst p_30.snd.fst p_35.snd.fst
                                    Js.fst Js_1.fst)))))))
                    Blocks.nil)
                  fun Js_2 =>
                  Expr.let_ (clOp [i64, i64] (OpCode.add i64) (Arg.var hp, Arg.imm 160, ()))
                    fun p_35 =>
                  Expr.load i64 (Arg.var p_35.fst) fun ld =>
                  Expr.let_ (clOp [i64, i64] (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
                    (Arg.var p_30.snd.snd.fst, Arg.var ld, ())) fun p_36 =>
                  Expr.jnz (Arg.var p_36.fst)
                    (Expr.let_ (clOp [i64, i64] (OpCode.add i64)
                      (Arg.var p_30.snd.snd.fst, Arg.imm 1, ())) fun p_37 =>
                    Expr.let_ (clOp [i64, i64] (OpCode.mul i64) (Arg.var p_37.fst, Arg.imm 4, ()))
                      fun p_38 =>
                    Expr.let_ (clOp [i64, i64] (OpCode.add i64)
                      (Arg.var ld_9, Arg.var p_38.fst, ())) fun p_39 =>
                    Expr.load i32 (Arg.var p_39.fst) fun ld =>
                    Expr.let_ (clOp [i32, i32] (OpCode.xor i32) (Arg.var ld_10, Arg.imm 1, ()))
                      fun p_40 =>
                    Expr.let_ (clOp [i32, i32] (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide))
                      (Arg.var ld, Arg.var p_40.fst, ())) fun p_41 =>
                    Expr.jnz (Arg.var p_41.fst)
                      (Expr.let_ (clOp [i32, i32] (OpCode.add i32)
                        (Arg.var p_30.fst, Arg.imm 1, ())) fun p =>
                      Expr.jump Js_1.fst
                        (Arg.var p.fst, Arg.var p_30.snd.fst, Arg.var p_37.fst, ()))
                      (Expr.let_ (clOp [i64, i64] (OpCode.sub i64)
                        (Arg.var p_37.fst, Arg.imm 1, ())) fun p_42 =>
                      @Expr.call Val Cont [i64] "kissat_backtrack" [i64, i64] []
                        (Arg.var hp, Arg.var p_42.fst, ()) fun _ =>
                      Expr.jump Js_2.fst (Arg.var p_30.fst, Arg.var p_37.fst, ())))
                    (Expr.let_ (clOp [i64, i64] (OpCode.add i64)
                      (Arg.var p_30.snd.snd.fst, Arg.imm 1, ())) fun p =>
                    Expr.jump Js_2.fst (Arg.var p_30.fst, Arg.var p.fst, ())))
                (Expr.jump Js.fst
                  (Arg.var p_30.fst, Arg.imm false, Arg.var p_30.snd.fst,
                    Arg.var p_30.snd.snd.fst, ())))
            Blocks.nil)
          fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 4294967295, Arg.imm 0, ())))
private theorem viv_clause_main_phase_wp {Γ : Env}
    (hSort : Γ.Has "kissat_vivify_sort_by_counts" vivSortCountsSpec)
    (hAssign : Γ.Has "kissat_assign" Backtrack.assignSpec)
    (hProp : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    (hBest : Γ.Has "kissat_vivify_best_implied" vivBestImpliedSpec)
    (hFinish : Γ.Has "kissat_vivify_finish" vivFinishSpec)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {cref nsz : BitVec 32}
    {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {ext0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m2 : Mem 64}
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (hcr0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hQ : VivClausePostQ F0 F_cur hp h0 vs0 ext0 R Q)
    (r2 : VivRel F0 F_cur hp h0 vs0 ext0 h2 vs2 ext0)
    (hoom2 : h2.oom = 0#64)
    (hsz_le2 : nsz.toNat ≤ h2.max_vars.toNat)
    (hcr2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hng2 : arenaClauseGarb vs2.arena cref.toNat = false)
    (hsz_ar2 : nsz.toNat ≤ arenaClauseSize vs2.arena cref.toNat)
    (hnd_tmp2 : ((vs2.tmp_lits.take nsz.toNat).map fun x => x.toNat / 2).Nodup)
    (htmp_sub2 : ∀ l ∈ (vs2.tmp_lits.take nsz.toNat).map BitVec.toNat,
      l ∈ arenaClauseLits vs2.arena cref.toNat)
    (har_sub2 : ∀ l ∈ arenaClauseLits vs2.arena cref.toNat,
      l ∈ (vs2.tmp_lits.take nsz.toNat).map BitVec.toNat ∨
      (vs2.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs2.level[l / 2]?.getD 0#32).toNat = 0))
    (hm2 : (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h2 vivFullArrs vs2 ⋆ R) m2) :
    wp Γ Q X (vivClauseMainPhaseExpr hp h0.arena h0.tmp_lits h0.values cref nsz) m2 := by
  unfold vivClauseMainPhaseExpr
  have htl2 : vs2.tmp_lits.length = h2.max_vars.toNat := r2.lens .tmp_lits (by decide)
  have htmp_lt2 : ∀ k < nsz.toNat, (vs2.tmp_lits[k]?.getD 0#32).toNat < 2 * h2.max_vars.toNat :=
    fun k hk => Nat.lt_of_lt_of_le
      (r2.core.arena.lits_lt cref.toNat hcr2 hng2 _
        (htmp_sub2 _ (viv_clause_tmp_mem_take (by omega) hk)))
      (by have := r2.bounds.cur_vars_le; omega)
  refine viv_rel_sort_call hSort r2 hsz_le2 htmp_lt2 hm2 _ ?_
  intro tmp3 m3 r3 hperm3 hm3
  obtain ⟨hnd_tmp3, htmp_sub3, har_sub3⟩ := viv_clause_perm_pres hperm3 hnd_tmp2 htmp_sub2 har_sub2
  let vs3 : ArrVals := { vs2 with tmp_lits := tmp3 }
  sym =>
    fsteps_nogrp
    · ftactic =>
        obtain ⟨r4, hcfg34⟩ := viv_rel_of_confl_clear r3
        let h4 := (h2.set_confl_type 0#64).set_confl_ref 0xFFFFFFFF#64
        have hoom4 : h4.oom = 0#64 := by cases h2; exact hoom2
        have hcr4 : cref.toNat ∈ arenaClauseRefs vs3.arena h4.arena_len.toNat := by
          rw [r4.refs]; exact hcr0
        have hsz_le0 : nsz.toNat ≤ h0.max_vars.toNat := by
          have := congrArg FullHdrCfg.max_vars r2.cfg
          change h2.max_vars = h0.max_vars at this
          rw [← this]; exact hsz_le2
        refine wp_while_break_state
          (fun b : BitVec 32 × Bool × BitVec 32 × BitVec 64 =>
            (b.1, b.2.1, b.2.2.1, b.2.2.2, ()))
          (vivClauseBrkPost F0 F_cur hp cref nsz h0 vs0 ext0 R)
          (fun s : BitVec 32 × BitVec 32 × BitVec 64 => (s.1, s.2.1, s.2.2, ()))
          (fun s : BitVec 32 × BitVec 32 × BitVec 64 => nsz.toNat - s.1.toNat)
          (vivClauseLoopInv F0 F_cur hp cref nsz h0 vs0 ext0 R) ?_ ?_ ?_
        · intro _ ⟨i_b, confl, implied, rlvl⟩ mb hbrk
          dsimp only
          have H := viv_clause_after_loop_wp (X := X) hBest hFinish hdw0 hcr0 hsz_le0 hQ hbrk
          exact H
        · intro B L ⟨i, imp_l, rlvl⟩ mi hB hRec
            ⟨hb, vsb, extb, rb, hoomb, hi_le, himp_eq, hrl_eq, hconfl0, hcr_b, hng_b, hsz_ar_b,
              hnd_tmp_b, htmp_sub_b, har_sub_b, hdec_b, hff_b, hmi⟩
          subst himp_eq
          dsimp only at hRec ⊢
          have htl_b : vsb.tmp_lits.length = hb.max_vars.toNat := rb.lens .tmp_lits (by decide)
          have hvl_b : vsb.values.length = 2 * hb.max_vars.toNat := rb.lens .values (by decide)
          have hfd_b : vsb.frame_dec.length = hb.max_vars.toNat + 1 :=
            rb.lens .frame_dec (by decide)
          have hmv_b : hb.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars rb.cfg
          have hsz_le_b : nsz.toNat ≤ hb.max_vars.toNat := by rw [hmv_b]; exact hsz_le0
          have htmp_pt : hb.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits rb.cfg
          have hval_pt : hb.values = h0.values := congrArg FullHdrCfg.values rb.cfg
          have hfd_pt : hb.frame_dec = h2.frame_dec :=
            (congrArg FullHdrCfg.frame_dec (rb.cfg.symm.trans r2.cfg)).symm
          have hft_pt : hb.frame_trail = h2.frame_trail :=
            (congrArg FullHdrCfg.frame_trail (rb.cfg.symm.trans r2.cfg)).symm
          have h132 : (1 : BitVec 32).toNat = 1 := rfl
          have h132' : (1#32 : BitVec 32).toNat = 1 := rfl
          have h164 : (1 : BitVec 64).toNat = 1 := rfl
          have h164' : (1#64 : BitVec 64).toNat = 1 := rfl
          have hmx_b := rb.bounds.max_vars_lt; unfold dimacsBound at hmx_b
          replace hmi := viv_loop_carve hmi
          rw [htmp_pt, hval_pt, hfd_pt] at hmi
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hi_lt : i.toNat < nsz.toNat := by assumption
                have hi_tl : i.toNat < vsb.tmp_lits.length := by omega
                let lit := vsb.tmp_lits[i.toNat]'hi_tl
                have hlit_get : vsb.tmp_lits[i.toNat]?.getD 0#32 = lit := by
                  rw [List.getElem?_eq_getElem hi_tl, Option.getD_some]
                have hlit_mem : lit.toNat ∈ arenaClauseLits vsb.arena cref.toNat := by
                  have h := viv_clause_tmp_mem_take (tmp := vsb.tmp_lits) (by omega) hi_lt
                  rw [hlit_get] at h; exact htmp_sub_b _ h
                have hrl_add : (rlvl + 1#64).toNat = rlvl.toNat + 1 := by
                  rw [BitVec.toNat_add, h164']; omega
                refine wp_join_state (fun s : BitVec 32 × BitVec 64 => (s.1, s.2, ()))
                  (fun s mj =>
                    s.1 = i ∧ s.2 = rlvl + 1#64 ∧
                    ∃ (hj : FullHdr) (vsj : ArrVals) (extj : List (BitVec 64)),
                      VivRel F0 F_cur hp h0 vs0 ext0 hj vsj extj ∧
                      hj.oom = 0#64 ∧ hj.confl_type = 0#64 ∧ hj.cur_level.toNat ≤ i.toNat ∧
                      cref.toNat ∈ arenaClauseRefs vsj.arena hj.arena_len.toNat ∧
                      arenaClauseGarb vsj.arena cref.toNat = false ∧
                      nsz.toNat ≤ arenaClauseSize vsj.arena cref.toNat ∧
                      ((vsj.tmp_lits.take nsz.toNat).map fun x => x.toNat / 2).Nodup ∧
                      (∀ l ∈ (vsj.tmp_lits.take nsz.toNat).map BitVec.toNat,
                        l ∈ arenaClauseLits vsj.arena cref.toNat) ∧
                      (∀ l ∈ arenaClauseLits vsj.arena cref.toNat,
                        l ∈ (vsj.tmp_lits.take nsz.toNat).map BitVec.toNat ∨
                        (vsj.values[l]?.getD 0#8 = 0xFF#8 ∧
                          (vsj.level[l / 2]?.getD 0#32).toNat = 0)) ∧
                      (∀ Lv, 1 ≤ Lv → Lv ≤ hj.cur_level.toNat →
                        (vsj.frame_dec[Lv]?.getD 0#32).toNat ^^^ 1 ∈
                          arenaClauseLits vsj.arena cref.toNat) ∧
                      (∀ k < i.toNat,
                        vsj.values[(vsj.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) ∧
                      vsj.tmp_lits[i.toNat]?.getD 0#32 = lit ∧
                      (Eq (hj.At hp) ⋆ array64 (hp - 2304#64) extj ⋆
                        ArrSet hj vivFullArrs vsj ⋆ R) mj) ?_ ?_
                · intro _ ⟨i_j, rlvl_n⟩ mj ⟨hi_jeq, hrl_jeq, hj, vsj, extj, rj, hoomj, hcfj,
                    hcl_j, hcr_j, hng_j, hsz_ar_j, hnd_tmp_j, htmp_sub_j, har_sub_j, hdec_j,
                    hff_j, hlit_j, hmj⟩
                  dsimp only at hi_jeq hrl_jeq
                  subst i_j rlvl_n
                  have hvl_j : vsj.values.length = 2 * hj.max_vars.toNat :=
                    rj.lens .values (by decide)
                  have htl_j : vsj.tmp_lits.length = hj.max_vars.toNat :=
                    rj.lens .tmp_lits (by decide)
                  have hmv_j : hj.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars rj.cfg
                  have hsz_le_j : nsz.toNat ≤ hj.max_vars.toNat := by rw [hmv_j]; exact hsz_le0
                  have hlit_mem_j : lit.toNat ∈ arenaClauseLits vsj.arena cref.toNat := by
                    have h := viv_clause_tmp_mem_take (tmp := vsj.tmp_lits) (by omega) hi_lt
                    rw [hlit_j] at h; exact htmp_sub_j _ h
                  have hlit_lt_j : lit.toNat < 2 * hj.cur_vars.toNat :=
                    rj.core.arena.lits_lt cref.toNat hcr_j hng_j _ hlit_mem_j
                  have hlit_vl_j : lit.toNat < vsj.values.length := by
                    have := rj.bounds.cur_vars_le; omega
                  have hval_pt_j : hj.values = h0.values := congrArg FullHdrCfg.values rj.cfg
                  have htmp_pt_j : hj.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits rj.cfg
                  have hfd_pt_j : hj.frame_dec = h2.frame_dec :=
                    (congrArg FullHdrCfg.frame_dec (rj.cfg.symm.trans r2.cfg)).symm
                  have hft_pt_j : hj.frame_trail = h2.frame_trail :=
                    (congrArg FullHdrCfg.frame_trail (rj.cfg.symm.trans r2.cfg)).symm
                  have hmj_c := viv_loop_carve hmj
                  rw [htmp_pt_j, hval_pt_j, hfd_pt_j] at hmj_c
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hslt : ((vsj.values[lit.toNat]).signExtend 32).slt 0#32 = true := by
                          assumption
                        have hff_lit := viv_clause_vals_ff_of_slt0 rj.core hlit_lt_j hlit_vl_j hslt
                        refine hRec (i + 1#32, 0xFFFFFFFF#32, rlvl + 1#64) mj
                          (by rw [BitVec.toNat_add, h132']; omega)
                          ⟨hj, vsj, extj, rj, hoomj,
                            by rw [BitVec.toNat_add, h132']; omega, rfl,
                            by rw [BitVec.toNat_add, h164', BitVec.toNat_add, h132']; omega,
                            hcfj, hcr_j, hng_j,
                            hsz_ar_j, hnd_tmp_j, htmp_sub_j, har_sub_j,
                            fun Lv h1L hL =>
                              hdec_j Lv h1L (Nat.le_trans hL (Nat.min_le_left _ _)),
                            fun k hk => ⟨?_, fun hlt => by omega⟩, hmj⟩
                        rw [BitVec.toNat_add, h132'] at hk
                        by_cases hki : k = i.toNat
                        · subst hki; rw [hlit_j]; exact hff_lit
                        · exact hff_j k (by omega)
                    · ftactic =>
                        have hsgt : (0#32).slt ((vsj.values[lit.toNat]).signExtend 32) = true := by
                          assumption
                        have hv1 := viv_clause_vals_one_of_sgt0 rj.core hlit_lt_j hlit_vl_j hsgt
                        exact hB (i, false, lit, rlvl + 1#64) mj
                          ⟨hj, vsj, extj, rj, hoomj, hcr_j, hng_j, hsz_ar_j, hnd_tmp_j, htmp_sub_j,
                            har_sub_j, fun hcl => by omega,
                            fun _ heq => absurd (congrArg BitVec.toNat heq) (by omega),
                            fun h => Bool.noConfusion h, fun _ _ => ⟨hlit_lt_j, hv1⟩,
                            fun _ _ heq => absurd (congrArg BitVec.toNat heq) (by omega), hmj⟩
                    · ftactic =>
                        have hnlt : ((vsj.values[lit.toNat]).signExtend 32).slt 0#32 = false := by
                          assumption
                        have hngt : (0#32).slt ((vsj.values[lit.toNat]).signExtend 32) = false := by
                          assumption
                        have hbv0 := viv_clause_vals_zero_of_nlt_ngt rj.core hlit_lt_j hlit_vl_j
                          hnlt hngt
                        have hmx_j := rj.bounds.max_vars_lt; unfold dimacsBound at hmx_j
                        have hnlvl_add : (hj.cur_level + 1#64).toNat = hj.cur_level.toNat + 1 := by
                          rw [BitVec.toNat_add, h164']; omega
                        have hnlvl_le : (hj.cur_level + 1#64).toNat ≤ hj.max_vars.toNat := by omega
                        have hft_len : vsj.frame_trail.length = hj.max_vars.toNat + 1 :=
                          rj.lens .frame_trail (by decide)
                        have hfd_len : vsj.frame_dec.length = hj.max_vars.toNat + 1 :=
                          rj.lens .frame_dec (by decide)
                        have hnlvl_ft : (hj.cur_level + 1#64).toNat < vsj.frame_trail.length := by
                          omega
                        have hnlvl_fd : (hj.cur_level + 1#64).toNat < vsj.frame_dec.length := by
                          omega
                        clear hmj_c
                        have hmj_f := viv_frame_carve hmj
                        rw [hft_pt_j, hfd_pt_j] at hmj_f
                        clear hmj
                        dsimp only [Prod.fst]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hcfg_nlvl : hj.CfgEq (hj.set_cur_level (hj.cur_level + 1#64)) :=
                                by cases hj; rfl
                              refine viv_clause_assign_prop_wp (X := X) hAssign hProp hBt hQ
                                hB (fun lst m' h1 h => hRec lst m'
                                  (by rw [h1, BitVec.toNat_add, h132']; omega) h)
                                hdw0 rj hoomj hcfj hi_lt (by rw [hrl_add, hrl_eq]) hcl_j hsz_le_j
                                hcr_j hng_j hsz_ar_j hnd_tmp_j htmp_sub_j har_sub_j hdec_j hff_j
                                hlit_j hbv0
                                (viv_frame_merge hcfg_nlvl
                                  (ft := vsj.frame_trail.set (hj.cur_level + 1#64).toNat
                                    (BitVec.setWidth 32 hj.trail_end))
                                  (fd := vsj.frame_dec.set (hj.cur_level + 1#64).toNat
                                    (lit ^^^ 1#32))
                                  ?_)
                              rw [hft_pt_j, hfd_pt_j, hnlvl_add]; framecalc
                · intro J_re hJ_re
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hrl_lt : rlvl.toNat < hb.cur_level.toNat := by assumption
                        have hrl1_le : (rlvl + 1#64).toNat ≤ hb.cur_level.toNat := by omega
                        have hrl1_fd : (rlvl + 1#64).toNat < vsb.frame_dec.length := by
                          have := rb.core.cur_level_le; have := rb.bounds.trail_end_le
                          have := rb.bounds.cur_vars_le; omega
                        have hfd_eq : vsb.frame_dec[rlvl.toNat + 1] = lit ^^^ 1#32 := by
                          assumption
                        have hfd_get : vsb.frame_dec[(rlvl + 1#64).toNat]?.getD 0#32 =
                            lit ^^^ 1#32 := by
                          rw [List.getElem?_eq_getElem hrl1_fd, Option.getD_some]
                          simp only [hrl_add]; exact hfd_eq
                        obtain ⟨hff_lit, hlvl_lit⟩ := viv_clause_fdec_reuse_ff rb.core
                          rb.fdec (by omega) hrl1_le hfd_get
                        rw [← htmp_pt, ← hval_pt, ← hfd_pt] at hmi
                        refine hRec (i + 1#32, 0xFFFFFFFF#32, rlvl + 1#64) mi
                          (by rw [BitVec.toNat_add, h132']; omega)
                          ⟨hb, vsb, extb, rb, hoomb,
                            by rw [BitVec.toNat_add, h132']; omega, rfl,
                            by rw [BitVec.toNat_add, h164', BitVec.toNat_add, h132']; omega,
                            hconfl0, hcr_b, hng_b, hsz_ar_b, hnd_tmp_b, htmp_sub_b, har_sub_b,
                            fun Lv h1L hL => ?_, fun k hk => ?_, viv_loop_uncarve hmi⟩
                        · by_cases htop : Lv = (rlvl + 1#64).toNat
                          · rw [htop, hfd_get, bv32_xor1_toNat, nat_xor1_xor1]
                            exact hlit_mem
                          · exact hdec_b Lv h1L (by omega)
                        · rw [BitVec.toNat_add, h132'] at hk
                          by_cases hki : k = i.toNat
                          · subst hki
                            rw [hlit_get]
                            exact ⟨hff_lit, fun _ => by omega⟩
                          · have ⟨hf, hlv⟩ := hff_b k (by omega)
                            exact ⟨hf, fun _ => Nat.le_trans (hlv hrl_lt) (by omega)⟩
                    · ftactic =>
                        have hrl_lt : rlvl.toNat < hb.cur_level.toNat := by assumption
                        rw [← htmp_pt, ← hval_pt, ← hfd_pt] at hmi
                        have hmi_u := viv_loop_uncarve hmi
                        have hsub_eq : (rlvl + 1#64 - 1#64).toNat = rlvl.toNat := by
                          rw [BitVec.toNat_sub, hrl_add, h164']; omega
                        refine viv_rel_bt_pres_call hBt
                          (Arg.var (t := i64) (rlvl + 1#64 - 1#64)) rb hmi_u _ ?_
                        intro hbt vsbt mbt rbt hcl_bt hoom_bt hcf_bt hun_bt hpres_bt hmbt
                        dsimp only
                        have hcl_bt' : hbt.cur_level.toNat = rlvl.toNat := by
                          dsimp only [Arg.val] at hcl_bt
                          rw [hcl_bt, hsub_eq]; exact Nat.min_eq_right (by omega)
                        have har_bt : vsbt.arena = vsb.arena := hun_bt .arena (by decide)
                        have htmp_bt : vsbt.tmp_lits = vsb.tmp_lits :=
                          hun_bt .tmp_lits (by decide)
                        have hfd_bt : vsbt.frame_dec = vsb.frame_dec :=
                          hun_bt .frame_dec (by decide)
                        have hcr_bt : cref.toNat ∈
                            arenaClauseRefs vsbt.arena hbt.arena_len.toNat := by
                          rw [rbt.refs, ← rb.refs]; exact hcr_b
                        refine hJ_re (i, rlvl + 1#64) mbt
                          ⟨rfl, rfl, hbt, vsbt, extb, rbt, hoom_bt.trans hoomb,
                            hcf_bt.trans hconfl0, by omega, hcr_bt,
                            by rw [har_bt]; exact hng_b, by rw [har_bt]; exact hsz_ar_b,
                            by rw [htmp_bt]; exact hnd_tmp_b,
                            by rw [htmp_bt, har_bt]; exact htmp_sub_b,
                            fun l hl => ?_, fun Lv h1L hL => ?_, fun k hk => ?_,
                            by rw [htmp_bt]; exact hlit_get, hmbt⟩
                        · rw [har_bt] at hl
                          rcases har_sub_b l hl with hmem | ⟨hff, hlv0⟩
                          · exact Or.inl (by rw [htmp_bt]; exact hmem)
                          · have hlt_l := rb.core.arena.lits_lt cref.toNat hcr_b hng_b l hl
                            have ⟨hv_p, hlv_p⟩ := hpres_bt l hlt_l (by omega)
                            exact Or.inr ⟨hv_p.trans hff, hlv_p.trans hlv0⟩
                        · rw [hfd_bt, har_bt]
                          exact hdec_b Lv h1L (by omega)
                        · rw [htmp_bt]
                          have ⟨hff_k, hlv_k⟩ := hff_b k hk
                          have hk_mem := htmp_sub_b _
                            (viv_clause_tmp_mem_take (tmp := vsb.tmp_lits) (k := k)
                              (by omega) (by omega))
                          have hk_lt := rb.core.arena.lits_lt cref.toNat hcr_b hng_b _ hk_mem
                          have ⟨hv_p, _⟩ := hpres_bt _ hk_lt
                            (by dsimp only [Arg.val]; rw [hsub_eq]; exact hlv_k hrl_lt)
                          exact hv_p.trans hff_k
                    · ftactic =>
                        have hrl_nlt : ¬ rlvl.toNat < hb.cur_level.toNat := by assumption
                        rw [← htmp_pt, ← hval_pt, ← hfd_pt] at hmi
                        exact hJ_re (i, rlvl + 1#64) mi
                          ⟨rfl, rfl, hb, vsb, extb, rb, hoomb, hconfl0, by omega, hcr_b, hng_b,
                            hsz_ar_b, hnd_tmp_b, htmp_sub_b, har_sub_b,
                            fun Lv h1L hL => hdec_b Lv h1L (by omega),
                            fun k hk => (hff_b k hk).1, hlit_get, viv_loop_uncarve hmi⟩
            · ftactic =>
                have hi_nlt : ¬ i.toNat < nsz.toNat := by assumption
                have hi_eq : i = nsz := BitVec.eq_of_toNat_eq (by omega)
                rw [← htmp_pt, ← hval_pt, ← hfd_pt] at hmi
                exact hB (i, false, 0xFFFFFFFF#32, rlvl) mi
                  ⟨hb, vsb, extb, rb, hoomb, hcr_b, hng_b, hsz_ar_b, hnd_tmp_b, htmp_sub_b,
                    har_sub_b, fun hcl Lv h1L hL => hdec_b Lv h1L (by omega),
                    fun h => absurd rfl h, fun h => Bool.noConfusion h, fun _ h => absurd rfl h,
                    fun _ _ _ => ⟨hconfl0, fun l hl => by
                      rcases har_sub_b l hl with hmem | ⟨hff, _⟩
                      · obtain ⟨k, hk, hkl⟩ := viv_clause_mem_take_idx (by omega) hmem
                        rw [← hkl]; exact (hff_b k (by omega)).1
                      · exact hff⟩,
                    viv_loop_uncarve hmi⟩
        · intro _ _ _ hL
          exact hL (0#32, 0xFFFFFFFF#32, 0#64) _
            ⟨h4, vs3, ext0, r4, hoom4, Nat.zero_le _, rfl, rfl, rfl, hcr4, hng2, hsz_ar2,
              hnd_tmp3, htmp_sub3, har_sub3, fun _ h1L hL => by simp at hL; omega,
              fun k hk => absurd hk (Nat.not_lt_zero _),
              by rw [← ArrSet.congr_hdr hcfg34]; framecalc⟩

/-! ## 5. Unit-Reason Check Phase (`unit_ok` loop + optional backtrack + `main_phase`) -/

private def vivClauseUnitPhaseExpr (hp arPtr tmpPtr valsPtr lvlPtr rsnPtr : BitVec 64)
    (cref sz nsz : BitVec 32) : Expr Val Cont [i64] :=
  @Expr.group Val Cont [i64] [[i32, i32, .bool]]
    (fun _ => Blocks.cons
      (fun p_23 =>
        @Expr.group Val Cont [i64] [[]]
          (fun _ => Blocks.cons
            (fun _ => vivClauseMainPhaseExpr hp arPtr tmpPtr valsPtr cref nsz)
            Blocks.nil)
          fun Js =>
          Expr.jnz (Arg.var p_23.snd.snd.fst)
            (Expr.let_ (clOp [i32, i32] (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
              (Arg.var p_23.snd.fst, Arg.imm 4294967295, ())) fun p_24 =>
            Expr.jnz (Arg.var p_24.fst)
              (Expr.let_ (clOp [i32, i32] (OpCode.lshr i32) (Arg.var p_23.snd.fst, Arg.imm 1, ()))
                fun p_25 =>
              @Expr.group Val Cont [i64] [[]]
                (fun _ => Blocks.cons (fun _ => Expr.jump Js.fst ()) Blocks.nil)
                fun Js_bt =>
                Expr.let_ (clOp [i32] (OpCode.zext 32 64) (Arg.var p_25.fst, ())) fun p_26 =>
                Expr.let_ (clOp [i64, i64] (OpCode.mul i64) (Arg.var p_26.fst, Arg.imm 4, ()))
                  fun p_27 =>
                Expr.let_ (clOp [i64, i64] (OpCode.add i64) (Arg.var lvlPtr, Arg.var p_27.fst, ()))
                  fun p_28 =>
                Expr.load i32 (Arg.var p_28.fst) fun ld =>
                Expr.let_ (clOp [i32, i32] (OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide))
                  (Arg.var ld, Arg.imm 0, ())) fun p_29 =>
                Expr.jnz (Arg.var p_29.fst)
                  (Expr.let_ (clOp [i32] (OpCode.zext 32 64) (Arg.var p_25.fst, ())) fun p_30 =>
                  Expr.let_ (clOp [i64, i64] (OpCode.mul i64) (Arg.var p_30.fst, Arg.imm 4, ()))
                    fun p_31 =>
                  Expr.let_ (clOp [i64, i64] (OpCode.add i64)
                    (Arg.var rsnPtr, Arg.var p_31.fst, ())) fun p_32 =>
                  Expr.load i32 (Arg.var p_32.fst) fun ld =>
                  Expr.let_ (clOp [i32, i32] (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide))
                    (Arg.var ld, Arg.var cref, ())) fun p_33 =>
                  Expr.jnz (Arg.var p_33.fst)
                    (Expr.let_ (clOp [i32] (OpCode.zext 32 64) (Arg.var p_25.fst, ())) fun p_34 =>
                    Expr.let_ (clOp [i64, i64] (OpCode.mul i64) (Arg.var p_34.fst, Arg.imm 4, ()))
                      fun p_35 =>
                    Expr.let_ (clOp [i64, i64] (OpCode.add i64)
                      (Arg.var lvlPtr, Arg.var p_35.fst, ())) fun p_36 =>
                    Expr.load i32 (Arg.var p_36.fst) fun ld =>
                    Expr.let_ (clOp [i32] (OpCode.zext 32 64) (Arg.var ld, ())) fun p_37 =>
                    Expr.let_ (clOp [i64, i64] (OpCode.sub i64) (Arg.var p_37.fst, Arg.imm 1, ()))
                      fun p_38 =>
                    @Expr.call Val Cont [i64] "kissat_backtrack" [i64, i64] []
                      (Arg.var hp, Arg.var p_38.fst, ()) fun _ => Expr.jump Js_bt.fst ())
                    (Expr.jump Js_bt.fst ()))
                  (Expr.jump Js_bt.fst ()))
              (Expr.jump Js.fst ()))
            (Expr.jump Js.fst ()))
      Blocks.nil)
    fun Js =>
    @Expr.group Val Cont [i64] [[i32, i32]]
      (fun Js_1 => Blocks.cons
        (fun p_23 =>
          Expr.let_ (clOp [i32, i32] (OpCode.cmp CmpOp.ult i32 Ty.bool (by decide))
            (Arg.var p_23.fst, Arg.var sz, ())) fun p_24 =>
          Expr.jnz (Arg.var p_24.fst)
            (Expr.let_ (clOp [i32] (OpCode.zext 32 64) (Arg.var cref, ())) fun p =>
            Expr.let_ (clOp [i64, i64] (OpCode.add i64) (Arg.var p.fst, Arg.imm 3, ())) fun p =>
            Expr.let_ (clOp [i32] (OpCode.zext 32 64) (Arg.var p_23.fst, ())) fun p_25 =>
            Expr.let_ (clOp [i64, i64] (OpCode.add i64) (Arg.var p.fst, Arg.var p_25.fst, ()))
              fun p =>
            Expr.let_ (clOp [i64, i64] (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
            Expr.let_ (clOp [i64, i64] (OpCode.add i64) (Arg.var arPtr, Arg.var p.fst, ())) fun p =>
            Expr.load i32 (Arg.var p.fst) fun ld =>
            Expr.let_ (clOp [i32] (OpCode.zext 32 64) (Arg.var ld, ())) fun p =>
            Expr.let_ (clOp [i64, i64] (OpCode.add i64) (Arg.var valsPtr, Arg.var p.fst, ()))
              fun p =>
            Expr.load i8 (Arg.var p.fst) fun ld_8 =>
            Expr.let_ (clOp [i32] (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p =>
            Expr.let_ (clOp [i8] (OpCode.sext 8 32) (Arg.var ld_8, ())) fun p_26 =>
            Expr.let_ (clOp [i8] (OpCode.sext 8 32) (Arg.var p.fst, ())) fun p =>
            Expr.let_ (clOp [i32, i32] (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide))
              (Arg.var p_26.fst, Arg.var p.fst, ())) fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.jump Js.fst (Arg.var p_23.fst, Arg.var p_23.snd.fst, Arg.imm false, ()))
              (@Expr.group Val Cont [i64] [[i32, .bool]]
                (fun _ => Blocks.cons
                  (fun p =>
                    Expr.let_ (clOp [i32, i32] (OpCode.add i32) (Arg.var p_23.fst, Arg.imm 1, ()))
                      fun p_27 =>
                    Expr.jump Js_1.fst (Arg.var p_27.fst, Arg.var p.fst, ()))
                  Blocks.nil)
                fun Js_2 =>
                Expr.let_ (clOp [i32] (OpCode.trunc 32 8) (Arg.imm 0, ())) fun p =>
                Expr.let_ (clOp [i8] (OpCode.sext 8 32) (Arg.var ld_8, ())) fun p_27 =>
                Expr.let_ (clOp [i8] (OpCode.sext 8 32) (Arg.var p.fst, ())) fun p =>
                Expr.let_ (clOp [i32, i32] (OpCode.cmp CmpOp.sgt i32 Ty.bool (by decide))
                  (Arg.var p_27.fst, Arg.var p.fst, ())) fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.let_ (clOp [i32, i32] (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
                    (Arg.var p_23.snd.fst, Arg.imm 4294967295, ())) fun p =>
                  Expr.jnz (Arg.var p.fst)
                    (Expr.jump Js.fst (Arg.var p_23.fst, Arg.var p_23.snd.fst, Arg.imm false, ()))
                    (Expr.jump Js_2.fst (Arg.var ld, Arg.imm true, ())))
                  (Expr.jump Js_2.fst (Arg.var p_23.snd.fst, Arg.imm true, ()))))
            (Expr.jump Js.fst (Arg.var p_23.fst, Arg.var p_23.snd.fst, Arg.imm true, ())))
        Blocks.nil)
      fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 4294967295, ())

private theorem viv_clause_unit_phase_wp {Γ : Env}
    (hSort : Γ.Has "kissat_vivify_sort_by_counts" vivSortCountsSpec)
    (hAssign : Γ.Has "kissat_assign" Backtrack.assignSpec)
    (hProp : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    (hBest : Γ.Has "kissat_vivify_best_implied" vivBestImpliedSpec)
    (hFinish : Γ.Has "kissat_vivify_finish" vivFinishSpec)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {cref sz nsz : BitVec 32}
    {h0 : FullHdr} {vs0 : ArrVals} {ext0 : List (BitVec 64)} {tmp : List (BitVec 32)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m1 : Mem 64}
    (hdw0 : DenseWatchLargeOk h0 vs0) (hoom0 : h0.oom = 0#64)
    (hcr0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hng0 : arenaClauseGarb vs0.arena cref.toNat = false)
    (hsz_eq : arenaClauseSize vs0.arena cref.toNat = sz.toNat)
    (hsz_le_mv : sz.toNat ≤ h0.max_vars.toNat) (hnsz_le_sz : nsz.toNat ≤ sz.toNat)
    (hQ : VivClausePostQ F0 F_cur hp h0 vs0 ext0 R Q)
    (r1 : VivRel F0 F_cur hp h0 vs0 ext0 h0 { vs0 with tmp_lits := tmp } ext0)
    (hnd_t : ((tmp.take nsz.toNat).map fun x => x.toNat / 2).Nodup)
    (htmp_sub1 : ∀ l ∈ (tmp.take nsz.toNat).map BitVec.toNat,
      l ∈ arenaClauseLits vs0.arena cref.toNat)
    (har_sub1 : ∀ l ∈ arenaClauseLits vs0.arena cref.toNat,
      l ∈ (tmp.take nsz.toNat).map BitVec.toNat ∨
      (vs0.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs0.level[l / 2]?.getD 0#32).toNat = 0))
    (hm1 : (Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
      ArrSet h0 vivFullArrs { vs0 with tmp_lits := tmp } ⋆ R) m1) :
    wp Γ Q X (vivClauseUnitPhaseExpr hp h0.arena h0.tmp_lits h0.values h0.level h0.reason
      cref sz nsz) m1 := by
  unfold vivClauseUnitPhaseExpr
  let vs1 : ArrVals := { vs0 with tmp_lits := tmp }
  have hdb := r1.bounds
  have hw := r1.core
  have hlen := r1.lens
  have har_len : vs0.arena.length = h0.arena_cap.toNat := hlen .arena (by decide)
  have hval_len : vs0.values.length = 2 * h0.max_vars.toNat := hlen .values (by decide)
  have hlvl_len : vs0.level.length = h0.max_vars.toNat := hlen .level (by decide)
  have hrsn_len : vs0.reason.length = h0.max_vars.toNat := hlen .reason (by decide)
  have hcref_wf := hw.arena.refs_wf cref.toNat hcr0
  have hbd0 : cref.toNat + 3 + sz.toNat ≤ vs0.arena.length := by
    have := hdb.arena_len_le
    have h1 := hcref_wf.2.2.1
    have h2 := hcref_wf.2.2.2.1
    change cref.toNat + 3 + arenaClauseSize vs0.arena cref.toNat ≤ _ at h1
    rw [hsz_eq] at h1
    omega
  have hnsz_le_mv : nsz.toNat ≤ h0.max_vars.toNat := Nat.le_trans hnsz_le_sz hsz_le_mv
  have hsz_ar1 : nsz.toNat ≤ arenaClauseSize vs1.arena cref.toNat := by
    change nsz.toNat ≤ arenaClauseSize vs0.arena cref.toNat; rw [hsz_eq]; exact hnsz_le_sz
  have h132' : (1#32 : BitVec 32).toNat = 1 := rfl
  have hmx0 := hdb.max_vars_lt; unfold dimacsBound at hmx0
  refine wp_while_break_state
    (fun b : BitVec 32 × BitVec 32 × Bool => (b.1, b.2.1, b.2.2, ()))
    (fun b m_u => m_u = m1 ∧ (b.2.1 ≠ 0xFFFFFFFF#32 → b.2.1.toNat < 2 * h0.cur_vars.toNat))
    (fun s : BitVec 32 × BitVec 32 => (s.1, s.2, ()))
    (fun s : BitVec 32 × BitVec 32 => sz.toNat - s.1.toNat)
    (fun s m_s => m_s = m1 ∧ s.1.toNat ≤ sz.toNat ∧
      (s.2 ≠ 0xFFFFFFFF#32 → s.2.toNat < 2 * h0.cur_vars.toNat)) ?_ ?_ ?_
  · intro _ ⟨_, unit, uok⟩ m_u ⟨hm_eq, hunit_lt⟩
    subst m_u
    dsimp only at hunit_lt ⊢
    refine wp_join_state (fun _ : Unit => ())
      (fun _ m2 =>
        ∃ (h2 : FullHdr) (vs2 : ArrVals),
          VivRel F0 F_cur hp h0 vs0 ext0 h2 vs2 ext0 ∧ h2.oom = 0#64 ∧
          nsz.toNat ≤ h2.max_vars.toNat ∧
          cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat ∧
          arenaClauseGarb vs2.arena cref.toNat = false ∧
          nsz.toNat ≤ arenaClauseSize vs2.arena cref.toNat ∧
          ((vs2.tmp_lits.take nsz.toNat).map fun x => x.toNat / 2).Nodup ∧
          (∀ l ∈ (vs2.tmp_lits.take nsz.toNat).map BitVec.toNat,
            l ∈ arenaClauseLits vs2.arena cref.toNat) ∧
          (∀ l ∈ arenaClauseLits vs2.arena cref.toNat,
            l ∈ (vs2.tmp_lits.take nsz.toNat).map BitVec.toNat ∨
            (vs2.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs2.level[l / 2]?.getD 0#32).toNat = 0)) ∧
          (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h2 vivFullArrs vs2 ⋆ R) m2) ?_ ?_
    · intro _ _ m2 ⟨h2, vs2, r2, hoom2, hsz_le2, hcr2, hng2, hsz_ar2,
        hnd_tmp2, htmp_sub2, har_sub2, hm2⟩
      have H := viv_clause_main_phase_wp (X := X) hSort hAssign hProp hBest hFinish hBt
        hdw0 hcr0 hQ r2 hoom2 hsz_le2 hcr2 hng2 hsz_ar2 hnd_tmp2 htmp_sub2 har_sub2 hm2
      exact H
    · intro J_post hJ_post
      have hpost_same : J_post () m1 :=
        hJ_post () m1 ⟨h0, vs1, r1, hoom0, hnsz_le_mv, hcr0, hng0, hsz_ar1, hnd_t, htmp_sub1,
          har_sub1, hm1⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hne_u : unit ≠ 0xFFFFFFFF#32 := by assumption
            have hu_lt := hunit_lt hne_u
            have huv_lv : (unit >>> 1#32).toNat < vs0.level.length := by
              rw [bv32_shr1_toNat]; have := hdb.cur_vars_le; omega
            have huv_rs : (unit >>> 1#32).toNat < vs0.reason.length := by
              rw [bv32_shr1_toNat]; have := hdb.cur_vars_le; omega
            have hm1_uc := viv_unit_chk_carve hm1
            dsimp only [vs1] at hm1_uc
            refine wp_join_state (fun _ : Unit => ())
              (fun _ m2 =>
                ∃ (h2 : FullHdr) (vs2 : ArrVals),
                  VivRel F0 F_cur hp h0 vs0 ext0 h2 vs2 ext0 ∧ h2.oom = 0#64 ∧
                  nsz.toNat ≤ h2.max_vars.toNat ∧
                  cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat ∧
                  arenaClauseGarb vs2.arena cref.toNat = false ∧
                  nsz.toNat ≤ arenaClauseSize vs2.arena cref.toNat ∧
                  ((vs2.tmp_lits.take nsz.toNat).map fun x => x.toNat / 2).Nodup ∧
                  (∀ l ∈ (vs2.tmp_lits.take nsz.toNat).map BitVec.toNat,
                    l ∈ arenaClauseLits vs2.arena cref.toNat) ∧
                  (∀ l ∈ arenaClauseLits vs2.arena cref.toNat,
                    l ∈ (vs2.tmp_lits.take nsz.toNat).map BitVec.toNat ∨
                    (vs2.values[l]?.getD 0#8 = 0xFF#8 ∧ (vs2.level[l / 2]?.getD 0#32).toNat = 0)) ∧
                  (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h2 vivFullArrs vs2 ⋆ R) m2)
              (fun _ _ m2 h => hJ_post () m2 h) ?_
            intro J_bt hJ_bt
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine viv_rel_bt_pres_call hBt
                    (Arg.var (t := i64)
                      (BitVec.setWidth 64 (vs0.level[(unit >>> 1#32).toNat]'huv_lv) - 1#64))
                    r1 hm1 _ ?_
                  intro hbt vsbt mbt rbt _ hoom_bt _ hun_bt hpres_bt hmbt
                  have har_bt : vsbt.arena = vs0.arena := hun_bt .arena (by decide)
                  have htmp_bt : vsbt.tmp_lits = tmp := hun_bt .tmp_lits (by decide)
                  have hmv_bt : hbt.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars rbt.cfg
                  have hcr_bt : cref.toNat ∈ arenaClauseRefs vsbt.arena hbt.arena_len.toNat := by
                    rw [rbt.refs]; exact hcr0
                  refine hJ_bt () mbt
                    ⟨hbt, vsbt, rbt, hoom_bt.trans hoom0, by rw [hmv_bt]; exact hnsz_le_mv, hcr_bt,
                      by rw [har_bt]; exact hng0, by rw [har_bt]; exact hsz_ar1,
                      by rw [htmp_bt]; exact hnd_t, by rw [htmp_bt, har_bt]; exact htmp_sub1,
                      fun l hl => ?_, hmbt⟩
                  rw [har_bt] at hl
                  rcases har_sub1 l hl with hmem | ⟨hff, hlv0⟩
                  · exact Or.inl (by rw [htmp_bt]; exact hmem)
                  · have hlt_l := hw.arena.lits_lt cref.toNat hcr0 hng0 l hl
                    have ⟨hv_p, hlv_p⟩ := hpres_bt l hlt_l (by rw [hlv0]; exact Nat.zero_le _)
                    exact Or.inr ⟨hv_p.trans hff, hlv_p.trans hlv0⟩
              · ftactic =>
                  exact hJ_bt () m1 ⟨h0, vs1, r1, hoom0, hnsz_le_mv, hcr0, hng0, hsz_ar1, hnd_t,
                    htmp_sub1, har_sub1, hm1⟩
              · ftactic =>
                  exact hJ_bt () m1 ⟨h0, vs1, r1, hoom0, hnsz_le_mv, hcr0, hng0, hsz_ar1, hnd_t,
                    htmp_sub1, har_sub1, hm1⟩
        · ftactic => exact hpost_same
        · ftactic => exact hpost_same
  · intro B_u L_u ⟨iu, unit_u⟩ m_s hB_u hRec_u ⟨hm_eq, hiu_le, hunit_lt⟩
    subst m_s
    dsimp only at hiu_le hunit_lt hRec_u ⊢
    have hm1_uc := viv_unit_chk_carve hm1
    dsimp only [vs1] at hm1_uc
    clear hm1
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hiu_lt : iu.toNat < sz.toNat := by assumption
          have hcr_u : cref.toNat + 3 + iu.toNat < vs0.arena.length := by omega
          have hcr_u' : cref.toNat + iu.toNat + 3 < vs0.arena.length := by omega
          have heq_u : cref.toNat + iu.toNat + 3 = cref.toNat + 3 + iu.toNat := by omega
          have hlu_mem : (vs0.arena[cref.toNat + 3 + iu.toNat]'hcr_u).toNat ∈
              arenaClauseLits vs0.arena cref.toNat := by
            unfold arenaClauseLits
            rw [hsz_eq, List.mem_iff_getElem]
            refine ⟨iu.toNat, by simp [Nat.min_eq_left
                (show sz.toNat ≤ vs0.arena.length - (cref.toNat + 3) by omega), hiu_lt], ?_⟩
            rw [List.getElem_map, List.getElem_take, List.getElem_drop]
          have hlu_lt : (vs0.arena[cref.toNat + 3 + iu.toNat]'hcr_u).toNat <
              2 * h0.cur_vars.toNat := hw.arena.lits_lt cref.toNat hcr0 hng0 _ hlu_mem
          have hlu_vl : (vs0.arena[cref.toNat + 3 + iu.toNat]'hcr_u).toNat < vs0.values.length := by
            have := hdb.cur_vars_le; omega
          have hlu_vl' : (vs0.arena[cref.toNat + iu.toNat + 3]'hcr_u').toNat <
              vs0.values.length := by simpa [heq_u] using hlu_vl
          sym =>
            fsteps_nogrp
            · ftactic => exact hB_u (iu, unit_u, false) m1 ⟨rfl, hunit_lt⟩
            · ftactic =>
                refine wp_join_state (fun s : BitVec 32 × Bool => (s.1, s.2, ()))
                  (fun s mj => mj = m1 ∧ (s.1 ≠ 0xFFFFFFFF#32 → s.1.toNat < 2 * h0.cur_vars.toNat))
                  ?_ ?_
                · intro _ ⟨unit_n, _⟩ mj ⟨hmj, hun_n⟩
                  subst mj
                  dsimp only at hun_n ⊢
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact hRec_u (iu + 1#32, unit_n) m1
                          (by rw [BitVec.toNat_add, h132']; omega)
                          ⟨rfl, by rw [BitVec.toNat_add, h132']; omega, hun_n⟩
                · intro J_u hJ_u
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hB_u (iu, unit_u, false) m1 ⟨rfl, hunit_lt⟩
                    · ftactic =>
                        exact hJ_u (vs0.arena[cref.toNat + iu.toNat + 3]'hcr_u', true) m1
                          ⟨rfl, fun _ => by simp only [heq_u]; exact hlu_lt⟩
                    · ftactic => exact hJ_u (unit_u, true) m1 ⟨rfl, hunit_lt⟩
      · ftactic => exact hB_u (iu, unit_u, true) m1 ⟨rfl, hunit_lt⟩
  · intro _ _ _ hL_u
    exact hL_u (0#32, 0xFFFFFFFF#32) m1 ⟨rfl, Nat.zero_le _, fun h => absurd rfl h⟩

/-! ## 6. Top-Level `kissat_vivify_clause_wp` -/

/-- WP soundness proof for `kissat_vivify_clause` against `vivClauseSpec`. -/
public theorem kissat_vivify_clause_wp (Γ : Env)
    (hSort : Γ.Has "kissat_vivify_sort_by_counts" vivSortCountsSpec)
    (hAssign : Γ.Has "kissat_assign" Backtrack.assignSpec)
    (hProp : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    (hBest : Γ.Has "kissat_vivify_best_implied" vivBestImpliedSpec)
    (hFinish : Γ.Has "kissat_vivify_finish" vivFinishSpec)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hMark : Γ.Has "kissat_vivify_mark_garbage" vivMarkGarbSpec)
    (hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec) :
    ∀ a m Q X, vivClauseSpec a m Q X → Func.wp Γ kissat_vivify_clause_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, ext0, h0, vs0, R, hm6, hdb, hcb, hlen, hw, hfd0, hnd, hdw0, hlm, hmrk, hdm, hoom0,
      hcr0, hm, hQ⟩
  unfold Func.wp kissat_vivify_clause_body
  dsimp only [Prod.fst, Prod.snd]
  have r0 : VivRel F0 F_cur hp h0 vs0 ext0 h0 vs0 ext0 :=
    VivRel.refl hm6 hdb hcb hlen hw hfd0 hnd hlm hmrk hdm
  have har_len : vs0.arena.length = h0.arena_cap.toNat := hlen .arena (by decide)
  have hcref_wf := hw.arena.refs_wf cref.toNat hcr0
  have hcref_lt0 : cref.toNat < vs0.arena.length := by have := hdb.arena_len_le; omega
  have hcref_lt2 : cref.toNat + 2 < vs0.arena.length := by have := hdb.arena_len_le; omega
  replace hm := viv_arena_carve hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact viv_rel_ret_done r0 (Or.inl rfl) (fun h => by cases h) Q hQ (viv_arena_uncarve hm)
    · ftactic =>
        have hgarb0 : vs0.arena[cref.toNat] &&& 0x00080000#32 = 0#32 := by assumption
        have hng0 : arenaClauseGarb vs0.arena cref.toNat = false := by
          unfold arenaClauseGarb arenaHdr
          rw [List.getElem?_eq_getElem hcref_lt0, Option.getD_some, hgarb0]; decide
        let sz : BitVec 32 := vs0.arena[cref.toNat + 2]
        have hsz_eq : arenaClauseSize vs0.arena cref.toNat = sz.toNat := by
          unfold arenaClauseSize
          rw [List.getElem?_eq_getElem hcref_lt2, Option.getD_some]
        refine wp_join_state (fun _ : Unit => ()) (fun _ m_clr =>
          (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
            (array64 (hp - 2304#64) ext0 ⋆
              ArrSet h0 (vivFullArrs.filter (· ∉ [ArrayFieldTag.arena])) vs0 ⋆ R)) m_clr) ?_ ?_
        · intro _ _ m_clr hm_clr
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact viv_rel_ret_done (viv_rel_clear_viv r0 hcr0 hcref_lt0) (Or.inl rfl)
                  (fun h => by cases h) Q hQ (viv_arena_merge (by framecalc))
        · intro J_clr hJ_clr
          sym =>
            fsteps_nogrp
            · ftactic => exact hJ_clr () m hm
            · ftactic =>
                have hsz_le_cv : sz.toNat ≤ h0.cur_vars.toNat := by
                  have hngt : ¬ h0.cur_vars.toNat < sz.toNat % 2 ^ 64 := by assumption
                  omega
                have hsz_le_mv : sz.toNat ≤ h0.max_vars.toNat :=
                  Nat.le_trans hsz_le_cv hdb.cur_vars_le
                have htmp_len0 : vs0.tmp_lits.length = h0.max_vars.toNat :=
                  hlen .tmp_lits (by decide)
                have hval_len0 : vs0.values.length = 2 * h0.max_vars.toNat :=
                  hlen .values (by decide)
                have hlvl_len0 : vs0.level.length = h0.max_vars.toNat := hlen .level (by decide)
                have hbd0 : cref.toNat + 3 + sz.toNat ≤ vs0.arena.length := by
                  have := hdb.arena_len_le; omega
                have hnd_ar0 : ((arenaClauseLits vs0.arena cref.toNat).map (· / 2)).Nodup :=
                  hnd cref.toNat hcr0 hng0
                have h132 : (1 : BitVec 32).toNat = 1 := rfl
                have h132' : (1#32 : BitVec 32).toNat = 1 := rfl
                have hmx0 := hdb.max_vars_lt; unfold dimacsBound at hmx0
                have hm_u := viv_arena_uncarve hm
                refine wp_while_state (fun s : BitVec 32 × BitVec 32 => (s.1, s.2, ()))
                  (fun s : BitVec 32 × BitVec 32 => sz.toNat - s.2.toNat)
                  (fun s mi =>
                    ∃ tmp : List (BitVec 32),
                      tmp.length = h0.max_vars.toNat ∧
                      s.2.toNat ≤ sz.toNat ∧ s.1.toNat ≤ s.2.toNat ∧
                      ((tmp.take s.1.toNat).map fun x => x.toNat / 2).Nodup ∧
                      (∀ k < s.1.toNat, ∃ j < s.2.toNat, tmp[k]? = vs0.arena[cref.toNat + 3 + j]?) ∧
                      (∀ j < s.2.toNat,
                        (vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat ∈
                          (tmp.take s.1.toNat).map BitVec.toNat ∨
                        (vs0.values[(vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat]?.getD 0#8 =
                            0xFF#8 ∧
                         (vs0.level[(vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat / 2]?.getD
                            0#32).toNat = 0)) ∧
                      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
                        array (t := i32) h0.tmp_lits tmp ⋆ array (t := i8) h0.values vs0.values ⋆
                        array (t := i32) h0.level vs0.level ⋆
                        (array64 (hp - 2304#64) ext0 ⋆
                          ArrSet h0 (vivFullArrs.filter
                            (· ∉ [ArrayFieldTag.arena, .tmp_lits, .values, .level])) vs0 ⋆ R)) mi)
                  ?_ ?_
                · intro _ hL
                  exact hL (0#32, 0#32) m ⟨vs0.tmp_lits, htmp_len0, Nat.zero_le _, Nat.zero_le _,
                    by simp, fun _ hk => absurd hk (Nat.not_lt_zero _),
                    fun _ hj => absurd hj (Nat.not_lt_zero _), viv_filter_carve hm_u⟩
                · intro L ⟨nsz, i⟩ mi ⟨tmp, htl, hi_le, hnsz_le, hnd_t, hsrc, hcov, hmi⟩ hRec
                  rw [Blocks.get_here]
                  dsimp only at hi_le hnsz_le hnd_t hsrc hcov hRec ⊢
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hi_lt : i.toNat < sz.toNat := by assumption
                        have hcr_i : cref.toNat + 3 + i.toNat < vs0.arena.length := by omega
                        have hcr_i' : cref.toNat + i.toNat + 3 < vs0.arena.length := by omega
                        have heq_idx : cref.toNat + i.toNat + 3 = cref.toNat + 3 + i.toNat := by
                          omega
                        have hl_mem : (vs0.arena[cref.toNat + 3 + i.toNat]'hcr_i).toNat ∈
                            arenaClauseLits vs0.arena cref.toNat := by
                          unfold arenaClauseLits
                          rw [hsz_eq, List.mem_iff_getElem]
                          refine ⟨i.toNat, by simp [Nat.min_eq_left
                              (show sz.toNat ≤ vs0.arena.length - (cref.toNat + 3) by omega),
                              hi_lt], ?_⟩
                          rw [List.getElem_map, List.getElem_take, List.getElem_drop]
                        have hl_lt : (vs0.arena[cref.toNat + 3 + i.toNat]'hcr_i).toNat <
                            2 * h0.cur_vars.toNat := hw.arena.lits_lt cref.toNat hcr0 hng0 _ hl_mem
                        have hl_vl : (vs0.arena[cref.toNat + 3 + i.toNat]'hcr_i).toNat <
                            vs0.values.length := by have := hdb.cur_vars_le; omega
                        have hl_vl' : (vs0.arena[cref.toNat + i.toNat + 3]'hcr_i').toNat <
                            vs0.values.length := by simpa [heq_idx] using hl_vl
                        have hl_lv : ((vs0.arena[cref.toNat + 3 + i.toNat]'hcr_i) >>> 1#32).toNat <
                            vs0.level.length := by
                          rw [bv32_shr1_toNat]; have := hdb.cur_vars_le; omega
                        have hl_lv' : ((vs0.arena[cref.toNat + i.toNat + 3]'hcr_i') >>>
                            1#32).toNat < vs0.level.length := by simpa [heq_idx] using hl_lv
                        have hdiv_shift :
                            ((vs0.arena[cref.toNat + 3 + i.toNat]'hcr_i) >>> 1#32).toNat =
                            (vs0.arena[cref.toNat + 3 + i.toNat]'hcr_i).toNat / 2 :=
                          bv32_shr1_toNat _
                        refine wp_join_state (fun nsz' : BitVec 32 => (nsz', ()))
                          (fun nsz' m_n =>
                            ∃ tmp' : List (BitVec 32),
                              tmp'.length = h0.max_vars.toNat ∧ nsz'.toNat ≤ i.toNat + 1 ∧
                              ((tmp'.take nsz'.toNat).map fun x => x.toNat / 2).Nodup ∧
                              (∀ k < nsz'.toNat,
                                ∃ j < i.toNat + 1, tmp'[k]? = vs0.arena[cref.toNat + 3 + j]?) ∧
                              (∀ j < i.toNat + 1,
                                (vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat ∈
                                  (tmp'.take nsz'.toNat).map BitVec.toNat ∨
                                (vs0.values[(vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat]?.getD
                                    0#8 = 0xFF#8 ∧
                                 (vs0.level[(vs0.arena[cref.toNat + 3 + j]?.getD 0#32).toNat /
                                    2]?.getD 0#32).toNat = 0)) ∧
                              (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
                                array (t := i32) h0.tmp_lits tmp' ⋆
                                array (t := i8) h0.values vs0.values ⋆
                                array (t := i32) h0.level vs0.level ⋆
                                (array64 (hp - 2304#64) ext0 ⋆
                                  ArrSet h0 (vivFullArrs.filter
                                    (· ∉ [ArrayFieldTag.arena, .tmp_lits, .values, .level]))
                                    vs0 ⋆ R)) m_n) ?_ ?_
                        · intro _ nsz' m_n ⟨tmp', htl', hnsz', hnd', hsrc', hcov', hm_n⟩
                          have hi_add : (i + 1#32).toNat = i.toNat + 1 := by
                            rw [BitVec.toNat_add, h132']; omega
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact hRec (nsz', i + 1#32) m_n (by rw [hi_add]; omega)
                                  ⟨tmp', htl', by rw [hi_add]; omega, by rw [hi_add]; omega, hnd',
                                    by rw [hi_add]; exact hsrc', by rw [hi_add]; exact hcov', hm_n⟩
                        · intro J_next hJ_next
                          refine wp_join_state (fun _ : Unit => ()) (fun _ m_p => m_p = mi) ?_ ?_
                          · intro _ _ m_p hm_p
                            subst m_p
                            have hnsz_tl : nsz.toNat < tmp.length := by omega
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hadd_n : (nsz + 1).toNat = nsz.toNat + 1 := by
                                    rw [BitVec.toNat_add, h132]; omega
                                  let l_cur := vs0.arena[cref.toNat + 3 + i.toNat]'hcr_i
                                  have hl_idx : vs0.arena[cref.toNat + i.toNat + 3]'hcr_i' =
                                      l_cur := by congr 1
                                  have hnd_push : (((tmp.set nsz.toNat l_cur).take
                                      (nsz + 1).toNat).map fun x => x.toNat / 2).Nodup := by
                                    rw [hadd_n]
                                    exact viv_clause_filter_push_nodup hsz_eq hbd0 hnd_ar0 hi_lt
                                      hnsz_tl hnd_t hsrc
                                  refine ⟨tmp.set nsz.toNat l_cur, by simp [htl], by omega,
                                    hnd_push, fun k hk => ?_, fun j hj => ?_, ?_⟩
                                  · rw [hadd_n] at hk
                                    by_cases hkn : k = nsz.toNat
                                    · subst hkn
                                      refine ⟨i.toNat, by omega, ?_⟩
                                      rw [List.getElem?_set_self hnsz_tl,
                                        List.getElem?_eq_getElem hcr_i]
                                    · obtain ⟨j, hj, hkj⟩ := hsrc k (by omega)
                                      refine ⟨j, by omega, ?_⟩
                                      rw [List.getElem?_set_ne (by omega)]
                                      exact hkj
                                  · rw [hadd_n, viv_clause_take_set_succ hnsz_tl, List.map_append,
                                      List.map_singleton]
                                    by_cases hji : j = i.toNat
                                    · subst hji
                                      left
                                      rw [List.getElem?_eq_getElem hcr_i, Option.getD_some]
                                      exact List.mem_append_right _ (List.mem_singleton_self _)
                                    · rcases hcov j (by omega) with hm_j | hf_j
                                      · exact Or.inl (List.mem_append_left _ hm_j)
                                      · exact Or.inr hf_j
                                  · rw [← hl_idx]; framecalc
                          · intro J_push hJ_push
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hm_m := viv_filter_merge hmi
                                  have r_m := viv_rel_of_tmp r0 htl
                                  refine viv_rel_markgarb_tmp_call hMark (Arg.var (t := i32) cref)
                                    r_m hcr0 hm_m _ ?_
                                  intro h_g vs_g m_g r_g _ hm_g
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact viv_rel_ret_done r_g (Or.inl rfl)
                                          (fun h => by cases h) Q hQ hm_g
                              · ftactic =>
                                  have hlv0_bv : vs0.level[((vs0.arena[cref.toNat + i.toNat +
                                      3]'hcr_i') >>> 1#32).toNat]'hl_lv' = 0#32 := by assumption
                                  have hne0_bv : (vs0.values[(vs0.arena[cref.toNat + i.toNat +
                                      3]'hcr_i').toNat]'hl_vl').signExtend 32 ≠
                                      (0#8 : BitVec 8).signExtend 32 := by assumption
                                  have hnslt_bv : (0#32).slt ((vs0.values[(vs0.arena[cref.toNat +
                                      i.toNat + 3]'hcr_i').toNat]'hl_vl').signExtend 32) = false :=
                                    by assumption
                                  have hff_cur : vs0.values[(vs0.arena[cref.toNat + 3 +
                                      i.toNat]'hcr_i).toNat]?.getD 0#8 = 0xFF#8 :=
                                    viv_clause_vals_ff_of_ne hw hl_lt hl_vl
                                      (by simpa [heq_idx] using hne0_bv)
                                      (by simpa [heq_idx] using hnslt_bv)
                                  have hlv0_cur : (vs0.level[(vs0.arena[cref.toNat + 3 +
                                      i.toNat]'hcr_i).toNat / 2]?.getD 0#32).toNat = 0 := by
                                    rw [← hdiv_shift, List.getElem?_eq_getElem hl_lv,
                                      Option.getD_some]
                                    simp only [heq_idx] at hlv0_bv
                                    rw [hlv0_bv]; rfl
                                  refine ⟨tmp, htl, by omega, hnd_t,
                                    fun k hk => let ⟨j, hj, hkj⟩ := hsrc k hk; ⟨j, by omega, hkj⟩,
                                    fun j hj => ?_, hmi⟩
                                  by_cases hji : j = i.toNat
                                  · subst hji
                                    right
                                    rw [List.getElem?_eq_getElem hcr_i, Option.getD_some]
                                    exact ⟨hff_cur, hlv0_cur⟩
                                  · exact hcov j (by omega)
                              · ftactic => exact hJ_push () mi rfl
                              · ftactic => exact hJ_push () mi rfl
                    · ftactic =>
                        have hi_nlt : ¬ i.toNat < sz.toNat := by assumption
                        have hi_eq : i.toNat = sz.toNat := by omega
                        have hnsz_lt2 : nsz.toNat < 2 := by assumption
                        have hm1 := viv_filter_merge hmi
                        let vs1 : ArrVals := { vs0 with tmp_lits := tmp }
                        have r1 := viv_rel_of_tmp r0 htl
                        obtain ⟨htmp_sub1, har_sub1⟩ := viv_clause_filter_exit
                          (tmp := tmp) (nsz := nsz.toNat) hsz_eq hbd0 (by omega)
                          (by rw [hi_eq] at hsrc; exact hsrc) (by rw [hi_eq] at hcov; exact hcov)
                        have hent1 := viv_clause_entails_tmp (vs := vs1) r1.core hcr0 hng0 har_sub1
                        refine viv_rel_markgarb_tmp_call hMark (Arg.var (t := i32) cref)
                          r1 hcr0 hm1 _ ?_
                        intro h_g vs_g m_g r_g htmp_g hm_g
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hnsz0 : nsz = 0#32 := by assumption
                              have hnil : (cnfOfClauses F_cur).EntailsClause (cnfClause []) := by
                                rw [hnsz0] at hent1; simpa using hent1
                              obtain ⟨huns_cur, huns0⟩ := viv_unsat_of_entails_nil r_g.core hnil
                              obtain ⟨r_inc, hcfg_inc⟩ := viv_rel_of_inconsistent r_g huns_cur
                              exact viv_rel_ret_done r_inc (Or.inr (Or.inr rfl)) (fun _ => huns0)
                                Q hQ (by rw [← ArrSet.congr_hdr hcfg_inc]; framecalc)
                          · ftactic =>
                              have hnsz_ne0 : nsz ≠ 0#32 := by assumption
                              have hnsz1 : nsz.toNat = 1 := by
                                have : nsz.toNat ≠ 0 := fun h => hnsz_ne0 (BitVec.eq_of_toNat_eq h)
                                omega
                              have h0_tl : 0 < vs_g.tmp_lits.length := by
                                rw [htmp_g]; change 0 < tmp.length; omega
                              have htmp_pt_g : h_g.tmp_lits = h0.tmp_lits :=
                                congrArg FullHdrCfg.tmp_lits r_g.cfg
                              have hm_gt := viv_tmp_carve hm_g
                              rw [htmp_pt_g] at hm_gt
                              have hlit0_mem : (vs_g.tmp_lits[0]'h0_tl).toNat ∈
                                  arenaClauseLits vs0.arena cref.toNat := by
                                have h := viv_clause_tmp_mem_take (tmp := tmp)
                                  (nsz := nsz.toNat) (k := 0) (by omega) (by omega)
                                rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
                                have h0eq : vs_g.tmp_lits[0]'h0_tl = tmp[0]'(by omega) := by
                                  simp only [htmp_g]
                                rw [h0eq]; exact htmp_sub1 _ h
                              have hlit0_lt : (vs_g.tmp_lits[0]'h0_tl).toNat <
                                  2 * h_g.cur_vars.toNat := by
                                rw [r_g.cv]
                                exact hw.arena.lits_lt cref.toNat hcr0 hng0 _ hlit0_mem
                              have hent_l0 : (cnfOfClauses F_cur).EntailsClause
                                  (cnfClause [(vs_g.tmp_lits[0]'h0_tl).toNat]) := by
                                have htk : tmp.take nsz.toNat = [tmp[0]'(by omega)] := by
                                  rw [hnsz1]
                                  cases tmp with
                                  | nil => simp at htl; omega
                                  | cons x xs => rfl
                                rw [show vs1.tmp_lits = tmp from rfl, htk] at hent1
                                have h0eq : vs_g.tmp_lits[0]'h0_tl = tmp[0]'(by omega) := by
                                  simp only [htmp_g]
                                simpa [h0eq] using hent1
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine viv_rel_unit_call hUnit r_g hlit0_lt hent_l0 hm_g _ ?_
                                    intro ok h_u vs_u m_u r_u huns_u hm_u
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact viv_rel_ret_done r_u (Or.inl rfl)
                                            (fun h => by cases h) Q hQ hm_u
                                      · ftactic =>
                                          have hok_f : ok = false := by assumption
                                          exact viv_rel_ret_done r_u (Or.inr (Or.inr rfl))
                                            (fun _ => huns_u hok_f) Q hQ hm_u
                    · ftactic =>
                        have r1 := viv_rel_of_tmp r0 htl
                        refine viv_rel_ret_done (viv_rel_clear_viv r1 hcr0 hcref_lt0) (Or.inl rfl)
                          (fun h => by cases h) Q hQ ?_
                        refine viv_rel_merge_tags (vs := vs0)
                          [ArrayFieldTag.arena, .tmp_lits, .values, .level] (by decide) (by decide)
                          (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)
                          R ?_
                        have h4 : ArrSet h0 [ArrayFieldTag.arena, .tmp_lits, .values, .level]
                            { vs0 with
                              arena := vs0.arena.set cref.toNat
                                (vs0.arena[cref.toNat] &&& ~~~1048576#32)
                              tmp_lits := tmp } =
                            (array (t := i32) h0.arena
                              (vs0.arena.set cref.toNat
                                (vs0.arena[cref.toNat] &&& ~~~1048576#32)) ⋆
                              (array (t := i32) h0.tmp_lits tmp ⋆
                                (array (t := i8) h0.values vs0.values ⋆
                                  array (t := i32) h0.level vs0.level))) := by
                          simp only [ArrSet, List.map, ArrSet.sepL, sep_emp, arrAtom]
                        change (Eq (h0.At hp) ⋆
                          ArrSet h0 [ArrayFieldTag.arena, .tmp_lits, .values, .level]
                            { vs0 with
                              arena := vs0.arena.set cref.toNat
                                (vs0.arena[cref.toNat] &&& ~~~1048576#32)
                              tmp_lits := tmp } ⋆ _) _
                        rw [h4]
                        framecalc
                    · ftactic =>
                        have hi_nlt : ¬ i.toNat < sz.toNat := by assumption
                        have hi_eq : i.toNat = sz.toNat := by omega
                        have hm1 := viv_filter_merge hmi
                        have r1 := viv_rel_of_tmp r0 htl
                        obtain ⟨htmp_sub1, har_sub1⟩ := viv_clause_filter_exit
                          (tmp := tmp) (nsz := nsz.toNat) hsz_eq hbd0 (by omega)
                          (by rw [hi_eq] at hsrc; exact hsrc) (by rw [hi_eq] at hcov; exact hcov)
                        have H := viv_clause_unit_phase_wp (X := X) hSort hAssign hProp hBest
                          hFinish hBt hdw0 hoom0 hcr0 hng0 hsz_eq hsz_le_mv (by omega) hQ r1
                          hnd_t htmp_sub1 har_sub1 hm1
                        exact H

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
