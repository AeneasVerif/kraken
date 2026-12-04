/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_root_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_by_counts
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_reuse_prefix
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_best_implied
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_finish
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.ClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.VivRel
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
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
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private def vivClauseBrkPost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (cref sz : BitVec 32) (h0 : FullHdr) (vs0 : ArrVals) (ext0 : List (BitVec 64))
    (R : Mem 64 → Prop) : BitVec 32 × Bool × BitVec 32 → Mem 64 → Prop
  | (i_b, confl, implied), mb =>
    ∃ (hb : FullHdr) (vsb : ArrVals) (extb : List (BitVec 64)),
      VivRel F0 F_cur hp h0 vs0 ext0 hb vsb extb ∧
      hb.oom = 0#64 ∧
      cref.toNat ∈ arenaClauseRefs vsb.arena hb.arena_len.toNat ∧
      arenaClauseGarb vsb.arena cref.toNat = false ∧
      arenaClauseSize vsb.arena cref.toNat = sz.toNat ∧
      ((vsb.tmp_lits.take sz.toNat).map BitVec.toNat).Perm
        (arenaClauseLits vsb.arena cref.toNat) ∧
      (confl = true → VivConflictOk F_cur hb vsb) ∧
      (confl = false → implied ≠ 0xFFFFFFFF#32 →
        implied.toNat < 2 * hb.cur_vars.toNat ∧ vsb.values[implied.toNat]?.getD 0#8 = 1#8) ∧
      (confl = false → implied = 0xFFFFFFFF#32 → i_b = sz →
        hb.confl_type = 0#64 ∧
        ∀ l ∈ arenaClauseLits vsb.arena cref.toNat, vsb.values[l]?.getD 0#8 = 0xFF#8) ∧
      (Eq (hb.At hp) ⋆ array64 (hp - 2304#64) extb ⋆ ArrSet hb vivFullArrs vsb ⋆ R) mb

private def vivClauseLoopInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (cref sz : BitVec 32) (h0 : FullHdr) (vs0 : ArrVals) (ext0 : List (BitVec 64))
    (R : Mem 64 → Prop) (i : BitVec 32) (mi : Mem 64) : Prop :=
  ∃ (hb : FullHdr) (vsb : ArrVals) (extb : List (BitVec 64)),
    VivRel F0 F_cur hp h0 vs0 ext0 hb vsb extb ∧
    hb.oom = 0#64 ∧
    i.toNat ≤ sz.toNat ∧
    hb.confl_type = 0#64 ∧
    cref.toNat ∈ arenaClauseRefs vsb.arena hb.arena_len.toNat ∧
    arenaClauseGarb vsb.arena cref.toNat = false ∧
    arenaClauseSize vsb.arena cref.toNat = sz.toNat ∧
    ((vsb.tmp_lits.take sz.toNat).map BitVec.toNat).Perm
      (arenaClauseLits vsb.arena cref.toNat) ∧
    (∀ k < i.toNat, vsb.values[(vsb.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) ∧
    (Eq (hb.At hp) ⋆ array64 (hp - 2304#64) extb ⋆ ArrSet hb vivFullArrs vsb ⋆ R) mi

private def vivClauseFinishExpr (hp arPtr : BitVec 64) (cref sz i_b : BitVec 32)
    (confl : Bool) (implied : BitVec 32) : Expr Val Cont [i64] :=
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
      args := (Arg.var i_b, Arg.var sz, ()) }
    fun p_1 =>
    @Expr.call Val Cont [i64] "kissat_vivify_finish"
      [i64, i32, i32, .bool, i32, .bool] [i64]
      (Arg.var hp, Arg.var cref, Arg.var sz, Arg.var confl, Arg.var implied, Arg.var p_1.fst, ())
      fun p =>
      @Expr.group Val Cont [i64] [[]]
        (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.var p.fst, ())) Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
            args := (Arg.var p.fst, Arg.imm 2, ()) }
          fun p_2 =>
          Expr.jnz (Arg.var p_2.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                args := (Arg.var p.fst, Arg.imm 20, ()) }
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
                                                Expr.store (Arg.var p_7.fst) (Arg.var p.fst)
                                                  (Expr.jump Js.fst PUnit.unit))
                              (Expr.jump Js.fst PUnit.unit))
                (Expr.jump Js.fst PUnit.unit))
            (Expr.jump Js.fst PUnit.unit)

private theorem viv_clause_finish_wp {Γ : Env}
    (hFinish : Γ.Has "kissat_vivify_finish" vivFinishSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {cref sz : BitVec 32}
    {h0 : FullHdr} {vs0 : ArrVals} {ext0 : List (BitVec 64)} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost}
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (hcr0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hsz_le0 : sz.toNat ≤ h0.max_vars.toNat)
    (hQ : ∀ (rv : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64),
      h0.CfgEq h' → M6Geom hp ext' → VivM6Rel ext0 ext' → DenseHdrBounds h' →
      ArrLensOk h' vivFullArrs vs' → CoreWitnessInv F0 F_cur h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      VivMrkZero h'.max_vars.toNat vs'.mark → h'.dense_mode = 0#64 →
      h'.cur_vars = h0.cur_vars → h'.probing = h0.probing →
      h'.fuel.toNat ≤ h0.fuel.toNat → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len → h'.extend_len = h0.extend_len →
      (DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h' vs') →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      vs'.red_refs = vs0.red_refs → (∀ a, a ∉ vivFullArrs → vs' a = vs0 a) →
      (rv = 1#64 ∨ rv = 2#64 ∨ rv = 20#64) → (rv = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      Q (rv, ()) m')
    {i_b : BitVec 32} {confl : Bool} {implied : BitVec 32} {mb : Mem 64}
    (hb : vivClauseBrkPost F0 F_cur hp cref sz h0 vs0 ext0 R (i_b, confl, implied) mb) :
    wp Γ Q X (vivClauseFinishExpr hp h0.arena cref sz i_b confl implied) mb := by
  rcases hb with ⟨hb, vsb, extb, rb, hoomb, hcr_b, hng_b, hsz_b, hperm_b, hcok_b, himp_b, hall_b,
    hmb⟩
  unfold vivClauseFinishExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hall' : confl = false → implied = 0xFFFFFFFF#32 → (i_b == sz) = true →
            hb.confl_type = 0#64 ∧
            ∀ l ∈ arenaClauseLits vsb.arena cref.toNat, vsb.values[l]?.getD 0#8 = 0xFF#8 :=
          fun hc hi heq => hall_b hc hi (beq_iff_eq.mp heq)
        have hmv_b : hb.max_vars = h0.max_vars := by
          have := congrArg FullHdrCfg.max_vars rb.cfg
          exact this
        have hsz_le_b : sz.toNat ≤ hb.max_vars.toNat := by rw [hmv_b]; exact hsz_le0
        refine viv_rel_finish_call hFinish hdw0 rb hoomb hsz_le_b hcr_b hng_b hsz_b hperm_b
          hcok_b himp_b hall' hmb _ ?_
        intro rv extf hf vsf mf rf hretf hunsf hmf
        dsimp only
        refine wp_join_state (fun _ : Unit => ()) (fun _ mend => Q (rv, ()) mend) ?_ ?_
        · intro _ _ mend hm_end
          sym => fsteps_nogrp; · ftactic => exact hm_end
        · intro Jf hJf
          have har_f : hf.arena = h0.arena := by
            have := congrArg FullHdrCfg.arena rf.cfg
            exact this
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

private def vivClauseNextInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (cref sz i : BitVec 32) (h0 : FullHdr) (vs0 : ArrVals) (ext0 : List (BitVec 64))
    (R : Mem 64 → Prop) (mi' : Mem 64) : Prop :=
  ∃ (hn : FullHdr) (vsn : ArrVals) (extn : List (BitVec 64)),
    VivRel F0 F_cur hp h0 vs0 ext0 hn vsn extn ∧
    hn.oom = 0#64 ∧
    hn.confl_type = 0#64 ∧
    cref.toNat ∈ arenaClauseRefs vsn.arena hn.arena_len.toNat ∧
    arenaClauseGarb vsn.arena cref.toNat = false ∧
    arenaClauseSize vsn.arena cref.toNat = sz.toNat ∧
    ((vsn.tmp_lits.take sz.toNat).map BitVec.toNat).Perm
      (arenaClauseLits vsn.arena cref.toNat) ∧
    (∀ k < (i + 1#32).toNat, vsn.values[(vsn.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) ∧
    (Eq (hn.At hp) ⋆ array64 (hp - 2304#64) extn ⋆ ArrSet hn vivFullArrs vsn ⋆ R) mi'

private def vivClauseAssignPropExpr (hp : BitVec 64) (cref sz i lit : BitVec 32)
    (B : Cont [i32, .bool, i32]) (Js2 : Cont [.bool, i32]) : Expr Val Cont [i64] :=
  @Expr.call Val Cont [i64] "kissat_assign" [i64, i32, i32] []
    (Arg.var hp, Arg.var (lit ^^^ 1#32), Arg.imm 0xFFFFFFFF#32, ()) fun _ =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cref, ()) } fun p =>
  @Expr.call Val Cont [i64] "kissat_propagate_ignore" [i64, i64] [i64]
    (Arg.var hp, Arg.var p.fst, ()) fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
      args := (Arg.var p.fst, Arg.imm 2, ()) } fun p_1 =>
  Expr.jnz (Arg.var p_1.fst)
    (@Expr.call Val Cont [i64] "kissat_backtrack" [i64, i64] []
      (Arg.var hp, Arg.imm 0, ()) fun _ => Expr.ret (Arg.imm 2, ()))
    (Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
        args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.jump B (Arg.var i, Arg.imm true, Arg.imm 0xFFFFFFFF#32, ()))
      (@Expr.call Val Cont [i64] "kissat_vivify_best_implied" [i64, i32] [i32]
        (Arg.var hp, Arg.var sz, ()) fun p =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
          args := (Arg.var p.fst, Arg.imm 0xFFFFFFFF#32, ()) } fun p_2 =>
      Expr.jnz (Arg.var p_2.fst)
        (Expr.jump B (Arg.var i, Arg.imm false, Arg.var p.fst, ()))
        (Expr.jump Js2 (Arg.imm false, Arg.imm 0xFFFFFFFF#32, ()))))

private theorem viv_clause_assign_prop_wp {Γ : Env}
    (hAssign : Γ.Has "kissat_assign" Backtrack.assignSpec)
    (hProp : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    (hBest : Γ.Has "kissat_vivify_best_implied" vivBestImpliedSpec)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {cref sz i : BitVec 32}
    {h0 hb : FullHdr} {vs0 vsb : ArrVals} {ext0 extb : List (BitVec 64)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {B : Cont [i32, .bool, i32]} {Js2 : Cont [.bool, i32]}
    (hQ : ∀ (rv : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64),
      h0.CfgEq h' → M6Geom hp ext' → VivM6Rel ext0 ext' → DenseHdrBounds h' →
      ArrLensOk h' vivFullArrs vs' → CoreWitnessInv F0 F_cur h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      VivMrkZero h'.max_vars.toNat vs'.mark → h'.dense_mode = 0#64 →
      h'.cur_vars = h0.cur_vars → h'.probing = h0.probing →
      h'.fuel.toNat ≤ h0.fuel.toNat → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len → h'.extend_len = h0.extend_len →
      (DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h' vs') →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      vs'.red_refs = vs0.red_refs → (∀ a, a ∉ vivFullArrs → vs' a = vs0 a) →
      (rv = 1#64 ∨ rv = 2#64 ∨ rv = 20#64) → (rv = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      Q (rv, ()) m')
    (hB : ∀ bst m', vivClauseBrkPost F0 F_cur hp cref sz h0 vs0 ext0 R bst m' →
      B (bst.1, bst.2.1, bst.2.2, ()) m')
    (hJs2 : ∀ a m', vivClauseNextInv F0 F_cur hp cref sz i h0 vs0 ext0 R m' → Js2 a m')
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (rb : VivRel F0 F_cur hp h0 vs0 ext0 hb vsb extb) (hoomb : hb.oom = 0#64)
    (hconfl0 : hb.confl_type = 0#64)
    (hi_lt : i.toNat < sz.toNat) (hi_tl : i.toNat < vsb.tmp_lits.length)
    (hsz_le : sz.toNat ≤ hb.max_vars.toNat)
    (hcr_b : cref.toNat ∈ arenaClauseRefs vsb.arena hb.arena_len.toNat)
    (hng_b : arenaClauseGarb vsb.arena cref.toNat = false)
    (hsz_b : arenaClauseSize vsb.arena cref.toNat = sz.toNat)
    (hperm_b : ((vsb.tmp_lits.take sz.toNat).map BitVec.toNat).Perm
      (arenaClauseLits vsb.arena cref.toNat))
    (hff_b : ∀ k < i.toNat, vsb.values[(vsb.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8)
    (hlit_lt : vsb.tmp_lits[i.toNat].toNat < 2 * hb.cur_vars.toNat)
    (hbv0 : vsb.values[vsb.tmp_lits[i.toNat].toNat]?.getD 0#8 = 0#8)
    {m_as : Mem 64}
    (hm_pre : (Eq ((hb.set_cur_level (hb.cur_level + 1#64)).At hp) ⋆ array64 (hp - 2304#64) extb ⋆
      ArrSet (hb.set_cur_level (hb.cur_level + 1#64)) vivFullArrs
        { vsb with
          frame_trail := vsb.frame_trail.set (hb.cur_level + 1#64).toNat
            (BitVec.setWidth 32 hb.trail_end)
          frame_dec := vsb.frame_dec.set (hb.cur_level + 1#64).toNat
            (vsb.tmp_lits[i.toNat] ^^^ 1#32) } ⋆ R) m_as) :
    wp Γ Q X (vivClauseAssignPropExpr hp cref sz i vsb.tmp_lits[i.toNat] B Js2) m_as := by
  unfold vivClauseAssignPropExpr
  have hxor_lt : (vsb.tmp_lits[i.toNat] ^^^ 1#32).toNat < 2 * hb.cur_vars.toNat := by
    rw [bv32_xor1_toNat]; change litNeg _ < _; rw [litNeg_eq]; split <;> omega
  refine viv_rel_assign_call hAssign (Arg.var (vsb.tmp_lits[i.toNat] ^^^ 1#32))
    (Arg.imm 0xFFFFFFFF#32) rb rfl hxor_lt (viv_clause_val0_xor1 rb.core hlit_lt hbv0)
    hm_pre _ ?_
  intro m_a
  dsimp only
  intro r_a hnl1 hm_a
  let h1 := hb.set_cur_level (hb.cur_level + 1#64)
  let vs1 : ArrVals :=
    { vsb with
      frame_trail := vsb.frame_trail.set (hb.cur_level + 1#64).toNat
        (BitVec.setWidth 32 hb.trail_end)
      frame_dec := vsb.frame_dec.set (hb.cur_level + 1#64).toNat
        (vsb.tmp_lits[i.toNat] ^^^ 1#32) }
  let ha := assignHdrSet h1 (vsb.tmp_lits[i.toNat] ^^^ 1#32) vs1.flags
    (BitVec.ofNat 32 h1.cur_level.toNat)
  let vsa := assignVals h1 vs1 (vsb.tmp_lits[i.toNat] ^^^ 1#32) 0xFFFFFFFF#32
  have hte_lt_mv : hb.trail_end.toNat < hb.max_vars.toNat := by
    have hte_a : ha.trail_end = hb.trail_end + 1#64 := by cases hb; rfl
    have hte_le : ha.trail_end.toNat ≤ ha.cur_vars.toNat := r_a.bounds.trail_end_le
    have hcv_le : ha.cur_vars.toNat ≤ ha.max_vars.toNat := r_a.bounds.cur_vars_le
    have hmx_b := rb.bounds.max_vars_lt; unfold dimacsBound at hmx_b
    have hcv_eq : ha.cur_vars = hb.cur_vars := by cases hb; rfl
    have hmv_eq : ha.max_vars = hb.max_vars := by
      have := congrArg FullHdrCfg.max_vars (r_a.cfg.symm.trans rb.cfg)
      exact this.symm
    have hte_b : hb.trail_end.toNat ≤ hb.max_vars.toNat :=
      Nat.le_trans rb.bounds.trail_end_le rb.bounds.cur_vars_le
    have h164 : (1#64 : BitVec 64).toNat = 1 := rfl
    have hte_add : ha.trail_end.toNat = hb.trail_end.toNat + 1 := by
      rw [hte_a, BitVec.toNat_add, h164]; omega
    rw [hmv_eq] at hcv_le
    omega
  have htr_lt : hb.trail_end.toNat < vsb.trail.length := by
    have htr_len : vsb.trail.length = hb.max_vars.toNat := rb.lens .trail (by decide)
    rw [htr_len]; exact hte_lt_mv
  obtain ⟨hdec_lit, hdec_pres⟩ := viv_clause_decide_pres rb.core hlit_lt htr_lt hte_lt_mv
    rb.bounds.max_vars_lt r_a.core
  have hconfl_a : ha.confl_type = 0#64 := by
    have : ha.confl_type = hb.confl_type := by cases hb; rfl
    exact this.trans hconfl0
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine viv_rel_prop_call hProp (Arg.var (BitVec.setWidth 64 cref)) r_a hdw0 hm_a _ ?_
        intro pr ext_p hp_r vs_p m_p r_p hprop _ hm_p
        dsimp only
        let hun_p := hprop.unowned
        let hap_p := hprop.arena_perm
        let hte_p := hprop.trail_end_ge
        let htr_p := hprop.trail_pres
        let hret_p := hprop.ret
        let h0_p := hprop.on_0
        let h1_p := hprop.on_1
        have har_a_eq : vsa.arena = vsb.arena := rfl
        have htl_p_eq : vs_p.tmp_lits = vsa.tmp_lits := hun_p .tmp_lits (by decide)
        have htl_a_eq : vsa.tmp_lits = vsb.tmp_lits := rfl
        have hal_a : ha.arena_len = hb.arena_len := by cases hb; rfl
        have hcr_a : cref.toNat ∈ arenaClauseRefs vsa.arena ha.arena_len.toNat := by
          rw [hal_a, har_a_eq]; exact hcr_b
        have hcr_p : cref.toNat ∈ arenaClauseRefs vs_p.arena hp_r.arena_len.toNat := by
          rw [r_p.refs, ← rb.refs]; exact hcr_b
        have hng_p : arenaClauseGarb vs_p.arena cref.toNat = false := by
          have h := (hap_p.2 cref.toNat hcr_a).2.1
          change arenaClauseGarb vs_p.arena cref.toNat = arenaClauseGarb vsb.arena cref.toNat at h
          exact h.trans hng_b
        have hsz_p : arenaClauseSize vs_p.arena cref.toNat = sz.toNat := by
          have h := (hap_p.2 cref.toNat hcr_a).1
          change arenaClauseSize vs_p.arena cref.toNat = arenaClauseSize vsb.arena cref.toNat at h
          exact h.trans hsz_b
        have hperm_p : ((vs_p.tmp_lits.take sz.toNat).map BitVec.toNat).Perm
            (arenaClauseLits vs_p.arena cref.toNat) := by
          have hlits : (arenaClauseLits vs_p.arena cref.toNat).Perm
              (arenaClauseLits vsb.arena cref.toNat) := (hap_p.2 cref.toNat hcr_a).2.2
          rw [htl_p_eq, htl_a_eq]
          exact hperm_b.trans hlits.symm
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine viv_rel_bt_call hBt (Arg.imm 0#64) r_p hm_p _ ?_
              intro hbt vsbt mbt rbt _ _ _ hmbt
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact viv_rel_ret_done rbt (Or.inr (Or.inl rfl)) (fun h => by cases h)
                      Q hQ hmbt
          · ftactic =>
              have hpr1 : pr = 1#64 := by assumption
              exact hB (i, true, 0xFFFFFFFF#32) _ ⟨hp_r, vs_p, ext_p, r_p, (h1_p hpr1).1, hcr_p,
                hng_p, hsz_p, hperm_p, fun _ => (h1_p hpr1).2,
                fun h => Bool.noConfusion h,
                fun _ _ hiz => absurd (congrArg BitVec.toNat hiz) (by omega), hm_p⟩
          · ftactic =>
              have hpr_ne2 : pr ≠ 2#64 := by assumption
              have hpr_ne1 : pr ≠ 1#64 := by assumption
              have hpr0 : pr = 0#64 := by
                rcases hret_p with rfl | rfl | rfl
                · rfl
                · exact absurd rfl hpr_ne1
                · exact absurd rfl hpr_ne2
              have hoom_a : ha.oom = 0#64 := by cases hb; exact hoomb
              have hoom_p : hp_r.oom = 0#64 := (h0_p hpr0).2.2 hoom_a
              have hsz_le_p : sz.toNat ≤ hp_r.max_vars.toNat := by
                have hmv : hp_r.max_vars = hb.max_vars := by
                  have := congrArg FullHdrCfg.max_vars (r_p.cfg.symm.trans rb.cfg)
                  exact this.symm
                rw [hmv]; exact hsz_le
              have htl_p : vs_p.tmp_lits.length = hp_r.max_vars.toNat :=
                r_p.lens .tmp_lits (by decide)
              have htmp_lt_p : ∀ k < sz.toNat,
                  (vs_p.tmp_lits[k]?.getD 0#32).toNat < 2 * hp_r.cur_vars.toNat := fun k hk =>
                r_p.core.arena.lits_lt cref.toNat hcr_p hng_p _
                  ((viv_clause_tmp_mem_of_perm (by omega) hperm_p).1 k hk)
              refine viv_rel_best_call hBest r_p hsz_le_p htmp_lt_p hm_p _ ?_
              intro bi hbi
              dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact hB (i, false, bi) _ ⟨hp_r, vs_p, ext_p, r_p, hoom_p, hcr_p, hng_p,
                      hsz_p, hperm_p, fun h => Bool.noConfusion h, fun _ hne => hbi hne,
                      fun _ _ hiz => absurd (congrArg BitVec.toNat hiz) (by omega), hm_p⟩
                · ftactic =>
                    have hconfl_p : hp_r.confl_type = 0#64 := (h0_p hpr0).2.1.trans hconfl_a
                    have hcv_p : hp_r.cur_vars = ha.cur_vars := (r_p.cv).trans (r_a.cv).symm
                    refine ⟨hp_r, vs_p, ext_p, r_p, hoom_p, hconfl_p, hcr_p, hng_p, hsz_p, hperm_p,
                      fun k hk => ?_, hm_p⟩
                    rw [htl_p_eq, htl_a_eq]
                    have h132' : (1#32 : BitVec 32).toNat = 1 := rfl
                    rw [BitVec.toNat_add, h132'] at hk
                    have hk' : k < i.toNat + 1 := by
                      have := rb.bounds.max_vars_lt; unfold dimacsBound at this; omega
                    have hcv_ab : ha.cur_vars = hb.cur_vars := by cases hb; rfl
                    by_cases hki : k = i.toNat
                    · subst hki
                      rw [List.getElem?_eq_getElem hi_tl, Option.getD_some]
                      exact viv_clause_falsified_pres r_a.core r_p.core hcv_p hte_p htr_p
                        (by change vsb.tmp_lits[i.toNat].toNat < 2 * ha.cur_vars.toNat
                            rw [hcv_ab]; exact hlit_lt)
                        hdec_lit
                    · have hk_lt : k < i.toNat := by omega
                      have htl_b : vsb.tmp_lits.length = hb.max_vars.toNat := by
                        have := rb.lens .tmp_lits (by decide)
                        dsimp only [ArrVals.get, expectedArrLen] at this
                        exact this
                      have hk_mem := (viv_clause_tmp_mem_of_perm (by omega) hperm_b).1
                        k (by omega)
                      have hk_lt_cv := rb.core.arena.lits_lt cref.toNat hcr_b hng_b _ hk_mem
                      refine viv_clause_falsified_pres r_a.core r_p.core hcv_p hte_p htr_p ?_ ?_
                      · change (vsb.tmp_lits[k]?.getD 0#32).toNat < 2 * ha.cur_vars.toNat
                        rw [hcv_ab]; exact hk_lt_cv
                      · exact hdec_pres _ hk_lt_cv (hff_b k hk_lt)

/-- WP soundness proof for `kissat_vivify_clause` against `vivClauseSpec`. -/
public theorem kissat_vivify_clause_wp (Γ : Env)
    (hRoot : Γ.Has "kissat_vivify_root_simplify" vivL0SimpSpec)
    (hSort : Γ.Has "kissat_vivify_sort_by_counts" vivSortCountsSpec)
    (hReuse : Γ.Has "kissat_vivify_reuse_prefix" vivReusePrefixSpec)
    (hAssign : Γ.Has "kissat_assign" Backtrack.assignSpec)
    (hProp : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    (hBest : Γ.Has "kissat_vivify_best_implied" vivBestImpliedSpec)
    (hFinish : Γ.Has "kissat_vivify_finish" vivFinishSpec)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec) :
    ∀ a m Q X, vivClauseSpec a m Q X → Func.wp Γ kissat_vivify_clause_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, ext0, h0, vs0, R, hm6, hdb, hcb, hlen, hw, hnd, hdw0, hlm, hmrk, hdm, hoom0,
      hcr0, hm, hQ⟩
  unfold Func.wp kissat_vivify_clause_body
  dsimp only [Prod.fst, Prod.snd]
  have r0 : VivRel F0 F_cur hp h0 vs0 ext0 h0 vs0 ext0 :=
    VivRel.refl hm6 hdb hcb hlen hw hnd hlm hmrk hdm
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
        exact viv_rel_ret_done r0 (Or.inl rfl) (fun h => by cases h) Q hQ (viv_arena_uncarve hm)
    · ftactic =>
        exact viv_rel_ret_done r0 (Or.inl rfl) (fun h => by cases h) Q hQ (viv_arena_uncarve hm)
    · ftactic =>
        have hgarb0 : vs0.arena[cref.toNat] &&& 0x00080000#32 = 0#32 := by assumption
        have hng0 : arenaClauseGarb vs0.arena cref.toNat = false := by
          unfold arenaClauseGarb arenaHdr
          rw [List.getElem?_eq_getElem hcref_lt0, Option.getD_some, hgarb0]
          decide
        have hsz0 : vs0.arena[cref.toNat + 2].toNat = arenaClauseSize vs0.arena cref.toNat := by
          unfold arenaClauseSize
          rw [List.getElem?_eq_getElem hcref_lt2, Option.getD_some]
        refine viv_rel_root_call hRoot r0 hoom0 hcr0 hng0 hsz0 (viv_arena_uncarve hm) _ ?_
        intro rv h1 vs1 m1 r1 hoom1 hret huns hr0 hm1
        dsimp only
        have har_len1 : vs1.arena.length = h1.arena_cap.toNat := r1.lens .arena (by decide)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hrv_ne : rv ≠ 0#64 := by assumption
              have hret' : rv = 1#64 ∨ rv = 2#64 ∨ rv = 20#64 := by
                rcases hret with rfl | rfl | rfl | rfl
                · exact absurd rfl hrv_ne
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
              exact viv_rel_ret_done r1 hret' huns Q hQ hm1
          · ftactic =>
              have hrv0 : rv = 0#64 := by assumption
              have hoom1' : h1.oom = 0#64 := hoom1 hrv0
              obtain ⟨hcr1, hng1⟩ := hr0 hrv0
              have hcref1_wf := r1.core.arena.refs_wf cref.toNat hcr1
              have hcref1_lt2 : cref.toNat + 2 < vs1.arena.length := by
                have := r1.bounds.arena_len_le; omega
              have har_eq : h1.arena = h0.arena := congrArg FullHdrCfg.arena r1.cfg
              replace hm1 := viv_arena_carve hm1
              rw [har_eq] at hm1
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rw [← har_eq] at hm1
                    exact viv_rel_ret_done r1 (Or.inl rfl) (fun h => by cases h) Q hQ
                      (viv_arena_uncarve hm1)
                · ftactic =>
                    rw [← har_eq] at hm1
                    exact viv_rel_ret_done r1 (Or.inl rfl) (fun h => by cases h) Q hQ
                      (viv_arena_uncarve hm1)
                · ftactic =>
                    rw [← har_eq] at hm1
                    replace hm1 := viv_arena_uncarve hm1
                    let sz : BitVec 32 := vs1.arena[cref.toNat + 2]
                    have hsz_lt_cv : ¬ h1.cur_vars.toNat < sz.toNat % 2 ^ 64 := by assumption
                    have hsz_ge3 : ¬ sz.toNat < 3 := by assumption
                    have hsz_le_cv : sz.toNat ≤ h1.cur_vars.toNat := by omega
                    have hsz_le_mv : sz.toNat ≤ h1.max_vars.toNat :=
                      Nat.le_trans hsz_le_cv r1.bounds.cur_vars_le
                    have hsz_eq : arenaClauseSize vs1.arena cref.toNat = sz.toNat := by
                      unfold arenaClauseSize
                      rw [List.getElem?_eq_getElem hcref1_lt2, Option.getD_some]
                    have htmp_len1 : vs1.tmp_lits.length = h1.max_vars.toNat :=
                      r1.lens .tmp_lits (by decide)
                    refine wp_while_state (fun i : BitVec 32 => (i, ()))
                      (fun i : BitVec 32 => sz.toNat - i.toNat)
                      (fun i mi => ∃ tmp : List (BitVec 32),
                        tmp.length = h1.max_vars.toNat ∧ i.toNat ≤ sz.toNat ∧
                        (∀ k < i.toNat, tmp[k]? = vs1.arena[cref.toNat + 3 + k]?) ∧
                        (Eq (h1.At hp) ⋆ array (t := i32) h0.arena vs1.arena ⋆
                          array (t := i32) h1.tmp_lits tmp ⋆
                          (array64 (hp - 2304#64) ext0 ⋆
                            ArrSet h1 (vivFullArrs.filter
                              (· ∉ [ArrayFieldTag.arena, .tmp_lits])) vs1 ⋆ R)) mi)
                      ?_ ?_
                    · intro J hJ
                      exact hJ 0#32 m1 ⟨vs1.tmp_lits, htmp_len1, Nat.zero_le _,
                        fun k hk => absurd hk (Nat.not_lt_zero _),
                        by
                          have hm1' := viv_copy_carve hm1
                          rw [har_eq] at hm1'
                          exact hm1'⟩
                    · intro J i mi ⟨tmp, htl, hi_le, hcp, hmi⟩ hRec
                      dsimp only at hRec ⊢
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hi_lt : i.toNat < sz.toNat := by assumption
                            have hi_tl : i.toNat < tmp.length := by omega
                            have hcr_idx : cref.toNat + 3 + i.toNat < vs1.arena.length := by
                              have := r1.bounds.arena_len_le; omega
                            have h132 : (1 : BitVec 32).toNat = 1 := rfl
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rw [BitVec.toNat_add, h132]
                                  have := r1.bounds.max_vars_lt; unfold dimacsBound at this; omega
                              · ftactic =>
                                  refine ⟨tmp.set i.toNat vs1.arena[cref.toNat + i.toNat + 3],
                                    by simp [htl], ?_, fun k hk => ?_, by framecalc⟩
                                  · rw [BitVec.toNat_add, h132]
                                    have := r1.bounds.max_vars_lt; unfold dimacsBound at this; omega
                                  · rw [BitVec.toNat_add, h132] at hk
                                    by_cases hki : k = i.toNat
                                    · subst hki
                                      rw [List.getElem?_set_self hi_tl,
                                        List.getElem?_eq_getElem hcr_idx]
                                      congr 2; omega
                                    · rw [List.getElem?_set_ne (Ne.symm hki)]
                                      exact hcp k (by omega)
                        · ftactic =>
                            have hi_nlt : ¬ i.toNat < sz.toNat := by assumption
                            have hi_eq : i.toNat = sz.toNat := by omega
                            rw [← har_eq] at hmi
                            have hm2 := viv_copy_merge hmi
                            let vs2 : ArrVals := { vs1 with tmp_lits := tmp }
                            have r2 := viv_rel_of_tmp r1 htl
                            have hperm2 : ((tmp.take sz.toNat).map BitVec.toNat).Perm
                                (arenaClauseLits vs1.arena cref.toNat) :=
                              viv_clause_copy_perm_lits hsz_eq
                                (by have := r1.bounds.arena_len_le; omega) (by omega)
                                fun k hk => hcp k (by omega)
                            have htmp_lt2 : ∀ k < sz.toNat,
                                (tmp[k]?.getD 0#32).toNat < 2 * h1.cur_vars.toNat := fun k hk =>
                              r1.core.arena.lits_lt cref.toNat hcr1 hng1 _
                                ((viv_clause_tmp_mem_of_perm (by omega) hperm2).1 k hk)
                            refine viv_rel_sort_call hSort r2 hsz_le_mv
                              (fun k hk => Nat.lt_of_lt_of_le (htmp_lt2 k hk)
                                (by have := r1.bounds.cur_vars_le; omega)) hm2 _ ?_
                            intro tmp3 m3 r3 hperm3 hm3
                            have htmp3_len : tmp3.length = h1.max_vars.toNat :=
                              r3.lens .tmp_lits (by decide)
                            have hperm3_lits : ((tmp3.take sz.toNat).map BitVec.toNat).Perm
                                (arenaClauseLits vs1.arena cref.toNat) :=
                              (hperm3.map BitVec.toNat).trans hperm2
                            have htmp3_lt : ∀ k < sz.toNat,
                                (tmp3[k]?.getD 0#32).toNat < 2 * h1.cur_vars.toNat := fun k hk =>
                              r1.core.arena.lits_lt cref.toNat hcr1 hng1 _
                                ((viv_clause_tmp_mem_of_perm (by omega) hperm3_lits).1 k hk)
                            refine viv_rel_reuse_call hReuse r3 hsz_le_mv htmp3_lt hm3 _ ?_
                            intro h4 vs4 m4 r4 hoom4 htmp4 har4 hm4
                            have hoom4' : h4.oom = 0#64 := hoom4.trans hoom1'
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  obtain ⟨r5, hcfg45⟩ := viv_rel_of_confl_clear r4
                                  let h5 := (h4.set_confl_type 0#64).set_confl_ref 0xFFFFFFFF#64
                                  have hoom5 : h5.oom = 0#64 := by cases h4; exact hoom4'
                                  have hcr5 : cref.toNat ∈
                                      arenaClauseRefs vs4.arena h5.arena_len.toNat := by
                                    rw [r5.refs]; exact hcr0
                                  refine wp_while_break_state
                                    (fun b : BitVec 32 × Bool × BitVec 32 =>
                                      (b.1, b.2.1, b.2.2, ()))
                                    (vivClauseBrkPost F0 F_cur hp cref sz h0 vs0 ext0 R)
                                    (fun i : BitVec 32 => (i, ()))
                                    (fun i : BitVec 32 => sz.toNat - i.toNat)
                                    (vivClauseLoopInv F0 F_cur hp cref sz h0 vs0 ext0 R)
                                    ?_ ?_ ?_
                                  · intro B ⟨i_b, confl, implied⟩ mb hbrk
                                    rw [Blocks.get_here]
                                    dsimp only
                                    have hsz_le0 : sz.toNat ≤ h0.max_vars.toNat := by
                                      have := congrArg FullHdrCfg.max_vars r1.cfg
                                      change h1.max_vars = h0.max_vars at this
                                      rw [← this]; exact hsz_le_mv
                                    exact viv_clause_finish_wp hFinish hdw0 hcr0 hsz_le0 hQ hbrk
                                  · intro B L i mi hB hRec
                                      ⟨hb, vsb, extb, rb, hoomb, hi_le, hconfl0, hcr_b, hng_b,
                                        hsz_b, hperm_b, hff_b, hmi⟩
                                    dsimp only at hRec ⊢
                                    have htl_b : vsb.tmp_lits.length = hb.max_vars.toNat :=
                                      rb.lens .tmp_lits (by decide)
                                    have hvl_b : vsb.values.length = 2 * hb.max_vars.toNat :=
                                      rb.lens .values (by decide)
                                    have hcfg_br := rb.cfg.symm.trans r1.cfg
                                    have hmv_b : hb.max_vars = h1.max_vars :=
                                      (congrArg FullHdrCfg.max_vars hcfg_br).symm
                                    have hsz_le_b : sz.toNat ≤ hb.max_vars.toNat := by
                                      rw [hmv_b]; exact hsz_le_mv
                                    have htmp_pt : hb.tmp_lits = h1.tmp_lits :=
                                      (congrArg FullHdrCfg.tmp_lits hcfg_br).symm
                                    have hval_pt : hb.values = h1.values :=
                                      (congrArg FullHdrCfg.values hcfg_br).symm
                                    replace hmi := viv_tv_carve hmi
                                    rw [htmp_pt, hval_pt] at hmi
                                    have h132 : (1 : BitVec 32).toNat = 1 := rfl
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hi_lt : i.toNat < sz.toNat := by assumption
                                          have hi_tl : i.toNat < vsb.tmp_lits.length := by omega
                                          have hlit_mem :=
                                            (viv_clause_tmp_mem_of_perm (by omega) hperm_b).1
                                              i.toNat hi_lt
                                          have hlit_lt : vsb.tmp_lits[i.toNat].toNat <
                                              2 * hb.cur_vars.toNat := by
                                            have := rb.core.arena.lits_lt cref.toNat hcr_b hng_b _
                                              (by rw [List.getElem?_eq_getElem hi_tl,
                                                Option.getD_some] at hlit_mem; exact hlit_mem)
                                            exact this
                                          have hlit_vl :
                                              vsb.tmp_lits[i.toNat].toNat < vsb.values.length := by
                                            have := rb.bounds.cur_vars_le; omega
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                rw [← htmp_pt, ← hval_pt] at hmi
                                                replace hmi := viv_tv_uncarve hmi
                                                have htmp_lt_b : ∀ k < sz.toNat,
                                                    (vsb.tmp_lits[k]?.getD 0#32).toNat <
                                                      2 * hb.cur_vars.toNat := fun k hk =>
                                                  rb.core.arena.lits_lt cref.toNat hcr_b hng_b _
                                                    ((viv_clause_tmp_mem_of_perm
                                                      (by omega) hperm_b).1 k hk)
                                                refine viv_rel_best_call hBest rb hsz_le_b
                                                  htmp_lt_b hmi _ ?_
                                                intro bi hbi
                                                dsimp only
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact hB (i, false, bi) _ ⟨hb, vsb, extb, rb,
                                                        hoomb, hcr_b, hng_b, hsz_b, hperm_b,
                                                        fun h => Bool.noConfusion h,
                                                        fun _ hne => hbi hne,
                                                        fun _ _ hiz => absurd
                                                          (congrArg BitVec.toNat hiz) (by omega),
                                                        hmi⟩
                                            · ftactic =>
                                                have hnslt : (0#32).slt ((vsb.values[
                                                    vsb.tmp_lits[i.toNat].toNat]).signExtend 32) =
                                                    false := by
                                                  assumption
                                                rw [← htmp_pt, ← hval_pt] at hmi
                                                replace hmi := viv_tv_uncarve hmi
                                                refine wp_join_group (ts := [.bool, i32])
                                                  (fun _ mi' =>
                                                    vivClauseNextInv F0 F_cur hp cref sz i h0 vs0
                                                      ext0 R mi')
                                                  (fun _ _ mi' ⟨hn, vsn, extn, rn, hoomn, hcfn,
                                                      hcrn, hngn, hszn, hpermn, hffn, hmin⟩ => by
                                                    rw [Blocks.get_here]
                                                    dsimp only
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          rw [BitVec.toNat_add, h132]
                                                          have := rb.bounds.max_vars_lt
                                                          unfold dimacsBound at this; omega
                                                      · ftactic =>
                                                          refine ⟨hn, vsn, extn, rn, hoomn, ?_,
                                                            hcfn, hcrn, hngn, hszn, hpermn,
                                                            hffn, hmin⟩
                                                          rw [BitVec.toNat_add, h132]
                                                          have := rb.bounds.max_vars_lt
                                                          unfold dimacsBound at this; omega)
                                                  (fun Js2 hJs2 => ?_)
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact hB (i, false, 0xFFFFFFFF#32) _
                                                        ⟨hb, vsb, extb, rb, hoomb, hcr_b, hng_b,
                                                          hsz_b, hperm_b,
                                                          fun h => Bool.noConfusion h,
                                                          fun _ hne => absurd rfl hne,
                                                          fun _ _ hiz => absurd
                                                            (congrArg BitVec.toNat hiz) (by omega),
                                                          hmi⟩
                                                  · ftactic =>
                                                      have heq0 : (vsb.values[
                                                          vsb.tmp_lits[i.toNat].toNat
                                                          ].signExtend 32) =
                                                          (0#8 : BitVec 8).signExtend 32 := by
                                                        assumption
                                                      have hbv0 : vsb.values[
                                                          vsb.tmp_lits[i.toNat].toNat
                                                          ]?.getD 0#8 = 0#8 := by
                                                        have hv_dom := rb.core.vals_domain
                                                          vsb.tmp_lits[i.toNat].toNat hlit_lt
                                                        rw [List.getElem?_eq_getElem hlit_vl,
                                                          Option.getD_some] at hv_dom ⊢
                                                        rcases hv_dom with h0v | h1v | hffv
                                                        · exact h0v
                                                        · rw [h1v] at hnslt; cases hnslt
                                                        · rw [hffv] at heq0; cases heq0
                                                      have h164 :
                                                          (1#64 : BitVec 64).toNat = 1 := rfl
                                                      have hmx := rb.bounds.max_vars_lt
                                                      have hcv_le := rb.bounds.cur_vars_le
                                                      have hte_le := rb.bounds.trail_end_le
                                                      have hcl := rb.core.cur_level_le
                                                      have hnlvl_add :
                                                          (hb.cur_level + 1#64).toNat =
                                                            hb.cur_level.toNat + 1 := by
                                                        unfold dimacsBound at hmx
                                                        rw [BitVec.toNat_add, h164]
                                                        omega
                                                      have hnlvl_le :
                                                          (hb.cur_level + 1#64).toNat ≤
                                                            hb.max_vars.toNat := by
                                                        have hnlv_ngt : ¬ hb.max_vars.toNat <
                                                            (hb.cur_level.toNat +
                                                              (1#64 : BitVec 64).toNat) %
                                                              2 ^ 64 := by
                                                          assumption
                                                        rw [h164] at hnlv_ngt
                                                        omega
                                                      have hft_len : vsb.frame_trail.length =
                                                          hb.max_vars.toNat + 1 :=
                                                        rb.lens .frame_trail (by decide)
                                                      have hfd_len : vsb.frame_dec.length =
                                                          hb.max_vars.toNat + 1 :=
                                                        rb.lens .frame_dec (by decide)
                                                      have hnlvl_ft :
                                                          (hb.cur_level + 1#64).toNat <
                                                            vsb.frame_trail.length := by omega
                                                      have hnlvl_fd :
                                                          (hb.cur_level + 1#64).toNat <
                                                            vsb.frame_dec.length := by omega
                                                      have hft_pt : hb.frame_trail =
                                                          h1.frame_trail :=
                                                        (congrArg FullHdrCfg.frame_trail
                                                          hcfg_br).symm
                                                      have hfd_pt : hb.frame_dec =
                                                          h1.frame_dec :=
                                                        (congrArg FullHdrCfg.frame_dec
                                                          hcfg_br).symm
                                                      replace hmi := viv_frame_carve hmi
                                                      rw [hft_pt, hfd_pt] at hmi
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            dsimp only
                                                            have hcfg_nlvl : hb.CfgEq
                                                                (hb.set_cur_level
                                                                  (hb.cur_level + 1#64)) := by
                                                              cases hb; rfl
                                                            refine viv_clause_assign_prop_wp
                                                              hAssign hProp hBest hBt hQ hB
                                                              (fun a m' h => hJs2 a m' h) hdw0 rb
                                                              hoomb
                                                              hconfl0 hi_lt hi_tl hsz_le_b hcr_b
                                                              hng_b hsz_b hperm_b hff_b hlit_lt
                                                              hbv0
                                                              (viv_frame_merge hcfg_nlvl
                                                                (ft := vsb.frame_trail.set
                                                                  (hb.cur_level + 1#64).toNat
                                                                  (BitVec.setWidth 32 hb.trail_end))
                                                                (fd := vsb.frame_dec.set
                                                                  (hb.cur_level + 1#64).toNat
                                                                  (vsb.tmp_lits[i.toNat] ^^^ 1#32))
                                                                ?_)
                                                            rw [hft_pt, hfd_pt, hnlvl_add]
                                                            framecalc
                                                  · ftactic =>
                                                      have hne0 : (vsb.values[
                                                          vsb.tmp_lits[i.toNat].toNat
                                                          ].signExtend 32) ≠ 0#32 := by
                                                        have hc_ne : (vsb.values[
                                                            vsb.tmp_lits[i.toNat].toNat
                                                            ].signExtend 32) ≠
                                                            (0#8 : BitVec 8).signExtend 32 := by
                                                          assumption
                                                        simpa using hc_ne
                                                      have hff_lit := viv_clause_vals_ff_of_ne
                                                        rb.core hlit_lt hlit_vl hne0 hnslt
                                                      refine ⟨hb, vsb, extb, rb, hoomb, hconfl0,
                                                        hcr_b, hng_b, hsz_b, hperm_b,
                                                        fun k hk => ?_, hmi⟩
                                                      have h132' :
                                                          (1#32 : BitVec 32).toNat = 1 := rfl
                                                      rw [BitVec.toNat_add, h132'] at hk
                                                      have hk' : k < i.toNat + 1 := by
                                                        have := rb.bounds.max_vars_lt
                                                        unfold dimacsBound at this; omega
                                                      by_cases hki : k = i.toNat
                                                      · subst hki
                                                        rw [List.getElem?_eq_getElem hi_tl,
                                                          Option.getD_some]
                                                        exact hff_lit
                                                      · exact hff_b k (by omega)
                                      · ftactic =>
                                          have hi_nlt : ¬ i.toNat < sz.toNat := by assumption
                                          have hi_eq : i = sz := BitVec.eq_of_toNat_eq (by omega)
                                          rw [← htmp_pt, ← hval_pt] at hmi
                                          replace hmi := viv_tv_uncarve hmi
                                          exact hB (i, false, 0xFFFFFFFF#32) _ ⟨hb, vsb, extb, rb,
                                            hoomb, hcr_b, hng_b, hsz_b, hperm_b,
                                            fun h => Bool.noConfusion h,
                                            fun _ hne => absurd rfl hne, fun _ _ _ => ⟨hconfl0,
                                              fun l hl => by
                                                obtain ⟨k, hk, hkl⟩ :=
                                                  (viv_clause_tmp_mem_of_perm
                                                    (by omega) hperm_b).2 l hl
                                                rw [← hkl]; exact hff_b k (by omega)⟩,
                                            hmi⟩
                                  · intro B L _ hL
                                    exact hL 0#32 _ ⟨h5, vs4, ext0, r5, hoom5, Nat.zero_le _, rfl,
                                      hcr5, by rw [har4]; exact hng1, by rw [har4]; exact hsz_eq,
                                      by rw [htmp4, har4]; exact hperm3_lits,
                                      fun k hk => absurd hk (Nat.not_lt_zero _),
                                      by rw [← ArrSet.congr_hdr hcfg45]; framecalc⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
