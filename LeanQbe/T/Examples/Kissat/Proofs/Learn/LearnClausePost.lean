/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Learn.LearnClauseHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Add-Clause & Post-Add-Clause Phases for `kissat_learn_clause` (`Proofs.Learn.LearnClausePost`)

FrameCalc (`framecalc.check = true`) proofs for:
1. `learn_add_call_wp`: calls `newClauseSpec` for binary (`tmp_len = 2`) and large (`tmp_len ≥ 3`)
   clauses, preserving `LcAddClPre` and establishing `LcNrSpec`.
2. `learn_post_ac_wp`: OOM / already-assigned checks, `used = 31` header update
   (`orUsed31_preserves_reduceSparse`), binary `jumpreasons` (`bin_resolve`),
   `assignAtLevelSpec`, and `eagerSubsumeSpec`.

Zero `Proof.*` imports, zero `FullMem`, zero `public section`, zero hub imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn

/-! ## 1. `kissat_new_clause` Call Wrapper (`learn_add_call_wp`) -/

public theorem learn_add_call_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp nlvl glue te_bt : BitVec 64}
    {h h_g : FullHdr} {vs vs_g : ArrVals} {ext_g : List (BitVec 64)}
    {uip wm : BitVec 32} {tmp_sw lvl_bt trl_bt : List (BitVec 32)} {vals_bt : List (BitVec 8)}
    {R : Mem 64 → Prop} {m_g : Mem 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hAddCl : ∀ a m Q X, newClauseSpec a m Q X →
      Γ "kissat_new_clause" [i64, i32, i32, .bool] [i64] a m Q X)
    (htl_2 : 2 ≤ h.tmp_len.toNat) (htl_cv : h.tmp_len.toNat ≤ h.cur_vars.toNat)
    (hsw_0 : tmp_sw[0]? = some uip) (hsw_1 : tmp_sw[1]? = some wm)
    (hsw_lits_lt : ∀ l ∈ (tmp_sw.take h.tmp_len.toNat).map BitVec.toNat, l < 2 * h.cur_vars.toNat)
    (hsw_nd : ((tmp_sw.take h.tmp_len.toNat).map fun x => x.toNat / 2).Nodup)
    (hent_sw : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((tmp_sw.take h.tmp_len.toNat).map BitVec.toNat)))
    (hpre : LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt h_g ext_g vs_g)
    (hm_g : (LearnClauseMem hp h_g ext_g vs_g ⋆ R) m_g)
    (hk : ∀ new_ref64 h_ac vs_ac m_ac,
      LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt h_ac ext_g vs_ac →
      LcNrSpec F_cur h uip wm tmp_sw h_ac vs_ac new_ref64 →
      (LearnClauseMem hp h_ac ext_g vs_ac ⋆ R) m_ac →
      wp Γ Q X (k (new_ref64, ())) m_ac) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32, .bool]) (bs := [i64]) (rs := [i64])
        "kissat_new_clause"
        (Arg.var hp, Arg.var (h_g.tmp_len.setWidth 32), Arg.var (glue.setWidth 32),
          Arg.imm true, ()) k) m_g := by
  have hlen := hpre.sparse.lengths
  have hmv := hlen.max_vars_lt; unfold dimacsBound at hmv
  have har_cap := hlen.arena_cap_lt; unfold dimacsBound at har_cap
  have hcv_le := hlen.cur_vars_le
  have hcv_g := hpre.cur_vars_eq
  rw [hcv_g] at hcv_le
  have htl_tr32 : (h_g.tmp_len.setWidth 32).toNat = h.tmp_len.toNat := by
    rw [hpre.tmp_len_eq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hm_c := learnMem_carve_sub newClauseArrays_subset_learn newClauseArrays_nodup hm_g
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  refine hAddCl _ _ _ _ ⟨F_cur, h_g, vs_g, _,
    LearnClauseLengthsOk.toNewClause hlen, hpre.sparse.core.dense_zero,
    hpre.sparse.core.arena, hpre.sparse.core.arena_nodup, hpre.sparse.core.watches,
    by rw [htl_tr32]; omega,
    fun _ => by rw [htl_tr32, hpre.tmp_eq, hpre.cur_vars_eq]; exact ⟨hsw_lits_lt, hsw_nd, hent_sw⟩,
    hm_c, ?_⟩
  rw [htl_tr32]
  simp only [show ¬ h.tmp_len.toNat < 2 by omega, ↓reduceIte]
  by_cases htl2 : h.tmp_len.toNat = 2
  · simp only [htl2, ↓reduceIte]
    intro r_ac wlen' wu' nb' flags' wvec' wstk' wsort' m_ac hr_ac hnl' hw' hm_ac
    let h_ac := newClauseBinHdr h_g wlen' wu' nb'
    let vs_ac : ArrVals :=
      { vs_g with flags := flags', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
    have hm_ac' : (LearnClauseMem hp h_ac ext_g vs_ac ⋆ R) m_ac :=
      learnMem_merge_sub newClauseArrays_subset_learn newClauseArrays_nodup rfl
        (fun a ha => by cases a <;> first | (exfalso; exact ha (by decide)) | rfl) hm_ac
    have hsp' := learnSparse_of_newClauseBin hpre.sparse hnl' hw'
    have hnr : LcNrSpec F_cur h uip wm tmp_sw h_ac vs_ac r_ac := by
      rcases hr_ac with rfl | rfl
      · exact Or.inl rfl
      · right; refine ⟨by decide, ?_⟩; simp only [↓reduceIte]
        have hlen2 : 2 ≤ tmp_sw.length := by
          have := hlen.tmp_lits_len; rw [hpre.tmp_eq] at this; omega
        rwa [htl2, list_take2_eq hlen2 hsw_0 hsw_1] at hent_sw
    exact hk r_ac h_ac vs_ac m_ac
      ⟨hpre.cfg_eq, hsp', hpre.cur_level_eq, hpre.cur_vars_eq, hpre.fuel_le, hpre.tmp_eq,
        hpre.tmp_len_eq, hpre.vals_eq, hpre.lvl_eq, hpre.trl_eq, hpre.te_eq, hpre.probing_eq,
        hpre.min_clr_len_eq, hpre.work_stk1_eq, hpre.work_stk2_eq⟩
      hnr hm_ac'
  · simp only [htl2, ↓reduceIte]
    intro r_ac alen' wlen' wu' fred' ni' nr' ar' wvec' wstk' wsort' m_ac
      hr_ac hnl' ha' hnd' hw' hpres hok_a hm_ac
    let h_ac := newClauseLargeHdr h_g alen' wlen' wu' fred' ni' nr'
    let vs_ac : ArrVals :=
      { vs_g with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
    have hm_ac' : (LearnClauseMem hp h_ac ext_g vs_ac ⋆ R) m_ac :=
      learnMem_merge_sub newClauseArrays_subset_learn newClauseArrays_nodup rfl
        (fun a ha => by cases a <;> first | (exfalso; exact ha (by decide)) | rfl) hm_ac
    have hsp' := learnSparse_of_newClauseLarge hpre.sparse hnl' ha' hnd' hw' hpres
    have hnr : LcNrSpec F_cur h uip wm tmp_sw h_ac vs_ac r_ac := by
      rcases hr_ac with rfl | rfl
      · exact Or.inl rfl
      · obtain ⟨_, href_a, hng_a, hlits_a⟩ := hok_a rfl
        have hal_lt31 : h_g.arena_len.toNat < 2 ^ 31 - 1 := by
          have := hlen.arena_len_le; omega
        have hne_ff : h_g.arena_len ≠ 0xFFFFFFFF#64 := fun heq => by
          have h1 := congrArg BitVec.toNat heq
          have hff : (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
          rw [hff] at h1; omega
        have hne_fe : h_g.arena_len ≠ 0xFFFFFFFE#64 := fun heq => by
          have h1 := congrArg BitVec.toNat heq
          have hfe : (0xFFFFFFFE#64 : BitVec 64).toNat = 2 ^ 32 - 2 := rfl
          rw [hfe] at h1; omega
        right; refine ⟨hne_ff, ?_⟩; simp only [hne_fe, ↓reduceIte]
        have hlits_eq : arenaClauseLits ar' h_g.arena_len.toNat =
            (tmp_sw.take h.tmp_len.toNat).map BitVec.toNat := by
          rwa [hpre.tmp_eq] at hlits_a
        refine ⟨hal_lt31, href_a, hng_a, fun q hq => by rwa [hlits_eq] at hq, ?_⟩
        rw [hlits_eq, List.mem_map]
        have h0_sw : 0 < tmp_sw.length := by
          have := hlen.tmp_lits_len; rw [hpre.tmp_eq] at this; omega
        have hu_sw : tmp_sw[0]'h0_sw = uip :=
          (Option.some.inj (by rw [← List.getElem?_eq_getElem h0_sw, hsw_0])).symm
        exact ⟨uip, List.mem_iff_getElem.mpr ⟨0, by rw [List.length_take]; omega,
          by rw [List.getElem_take]; exact hu_sw⟩, rfl⟩
    exact hk r_ac h_ac vs_ac m_ac
      ⟨hpre.cfg_eq, hsp', hpre.cur_level_eq, hpre.cur_vars_eq, hpre.fuel_le, hpre.tmp_eq,
        hpre.tmp_len_eq, hpre.vals_eq, hpre.lvl_eq, hpre.trl_eq, hpre.te_eq, hpre.probing_eq,
        hpre.min_clr_len_eq, hpre.work_stk1_eq, hpre.work_stk2_eq⟩
      hnr hm_ac'

/-! ## 2. Post-Add-Clause AST & Proof (`learnPostAcAst`, `learn_post_ac_wp`) -/

/-- Exact C0 AST for lines 249–266 of `kissat_learn_clause`. -/
@[expose] public def learnPostAcAst (hp pVals pTmp : Val i64) (uip_lit : Val i32)
    (new_ref64 max_lvl : Val i64) : Expr Val Cont [i64] :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var new_ref64, Arg.imm 4294967295, ()) } fun p36 =>
  Expr.jnz (Arg.var p36.1)
    (Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var hp, Arg.imm 760, ()) } fun p_oom =>
      Expr.store (t := i64) (Arg.imm 1) (Arg.var p_oom.1) (Expr.ret (Arg.imm 0, ())))
    (Expr.let_
      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var uip_lit, ()) } fun p37 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var pVals, Arg.var p37.1, ()) } fun p38 =>
    Expr.load i8 (Arg.var p38.1) fun ld =>
    Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p39 =>
    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, ()) } fun p40 =>
    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p39.1, ()) } fun p41 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
        args := (Arg.var p40.1, Arg.var p41.1, ()) } fun p42 =>
    Expr.jnz (Arg.var p42.1) (Expr.ret (Arg.imm 0, ()))
      (Expr.group (sig := [[]])
        (fun _Ju =>
          Blocks.cons
            (fun _ =>
              Expr.let_
                { sig := [i64], code := OpCode.trunc 64 32,
                  args := (Arg.var new_ref64, ()) } fun rsn0 =>
              Expr.group (sig := [[i32]])
                (fun _Jol =>
                  Blocks.cons
                    (fun p43 =>
                      Expr.let_
                        { sig := [i64], code := OpCode.trunc 64 32,
                          args := (Arg.var max_lvl, ()) } fun p44 =>
                      Expr.call (as := [i64, i32, i32, i32]) (bs := []) (rs := [i64])
                        "kissat_assign_at_level"
                        (Arg.var hp, Arg.var uip_lit, Arg.var p43.1, Arg.var p44.1, ())
                        fun (_ : Tup Val []) =>
                        Expr.call (as := [i64, i64]) (bs := []) (rs := [i64])
                          "kissat_eagerly_subsume_last_learned" (Arg.var hp, Arg.var new_ref64, ())
                          fun (_ : Tup Val []) => Expr.ret (rs := [i64]) (Arg.imm 1, ()))
                    Blocks.nil)
                fun Jol =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var new_ref64, Arg.imm 4294967294, ()) } fun p =>
                Expr.jnz (Arg.var p.1)
                  (Expr.let_
                    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.1, Arg.imm 4, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var pTmp, Arg.var p.1, ()) } fun p =>
                  Expr.load i32 (Arg.var p.1) fun ld =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.and i32,
                      args := (Arg.var ld, Arg.imm 2147483647, ()) } fun p =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.or i32,
                      args := (Arg.var p.1, Arg.imm 2147483648, ()) } fun rsn1 =>
                  Expr.group (sig := [[i32]])
                    (fun _Js2 => Blocks.cons (fun p =>
                      Expr.jump Jol.1 (Arg.var p.1, ())) Blocks.nil)
                    fun Js2 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                        args := (Arg.var max_lvl, Arg.imm 0, ()) } fun pm =>
                    Expr.jnz (Arg.var pm.1)
                      (Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var hp, Arg.imm 88, ()) } fun prs =>
                      Expr.load i64 (Arg.var prs.1) fun rsns_lc =>
                      Expr.let_
                        { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 1, ()) } fun p1a =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p1a.1, Arg.imm 4, ()) } fun p1b =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var pTmp, Arg.var p1b.1, ()) } fun p1c =>
                      Expr.load i32 (Arg.var p1c.1) fun t1b =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.lshr i32,
                          args := (Arg.var t1b, Arg.imm 1, ()) } fun t1s =>
                      Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.var t1s.1, ()) } fun t1s64 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var t1s64.1, Arg.imm 4, ()) } fun t1off =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var rsns_lc, Arg.var t1off.1, ()) } fun t1p =>
                      Expr.load i32 (Arg.var t1p.1) fun nr_lc =>
                      Expr.group (sig := [[i32]])
                        (fun _Js3 => Blocks.cons (fun jr =>
                          Expr.jump Js2.1 (Arg.var jr.1, ())) Blocks.nil)
                        fun Js3 =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                            args := (Arg.var nr_lc, Arg.imm 4294967295, ()) } fun cne =>
                        Expr.jnz (Arg.var cne.1)
                          (Expr.let_
                            { sig := [i32, i32], code := OpCode.and i32,
                              args := (Arg.var nr_lc, Arg.imm 2147483648, ()) } fun chi =>
                          Expr.let_
                            { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                              args := (Arg.var chi.1, Arg.imm 0, ()) } fun chib =>
                          Expr.jnz (Arg.var chib.1)
                            (Expr.jump Js3.1 (Arg.var nr_lc, ()))
                            (Expr.jump Js3.1 (Arg.var rsn1.1, ())))
                          (Expr.jump Js3.1 (Arg.var rsn1.1, ())))
                      (Expr.jump Js2.1 (Arg.var rsn1.1, ())))
                  (Expr.jump Jol.1 (Arg.var rsn0.1, ())))
            Blocks.nil)
        fun Ju =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
            args := (Arg.var new_ref64, Arg.imm 4294967294, ()) } fun p =>
        Expr.jnz (Arg.var p.1)
          (Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var hp, Arg.imm 48, ()) } fun p =>
          Expr.load i64 (Arg.var p.1) fun ld =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
              args := (Arg.var new_ref64, Arg.var ld, ()) } fun p =>
          Expr.jnz (Arg.var p.1)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 112, ()) } fun p =>
            Expr.load i64 (Arg.var p.1) fun ld_ar =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var new_ref64, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var ld_ar, Arg.var p.1, ()) } fun p_st =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var new_ref64, Arg.imm 4, ()) } fun p2 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var ld_ar, Arg.var p2.1, ()) } fun p_el =>
            Expr.load i32 (Arg.var p_el.1) fun ld_h =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.shl i32,
                args := (Arg.imm 31, Arg.imm 27, ()) } fun p_sh =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.or i32,
                args := (Arg.var ld_h, Arg.var p_sh.1, ()) } fun p_nh =>
            Expr.store (Arg.var p_nh.1) (Arg.var p_st.1) (Expr.jump Ju.1 ()))
            (Expr.jump Ju.1 ()))
          (Expr.jump Ju.1 ())))

/-- Reason-validity invariant joining the binary (`jumpreasons`) and large-clause paths. -/
private def LcRsnOk (F_cur : List (List Nat)) (h_u : FullHdr) (vs_u : ArrVals)
    (uip_lit : BitVec 32) (max_lvl : BitVec 64) (rsn_bv : BitVec 32) : Prop :=
  rsn_bv ≠ 0xFFFFFFFF#32 ∧
  if (rsn_bv &&& 0x80000000#32) ≠ 0#32 then
    let ot := (rsn_bv &&& 0x7FFFFFFF#32).toNat
    ot < 2 * h_u.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [uip_lit.toNat, ot]) ∧
    ∃ m < h_u.trail_end.toNat, (vs_u.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
      (vs_u.level[ot / 2]?.getD 0#32).toNat ≤ max_lvl.toNat
  else
    rsn_bv.toNat ∈ arenaClauseRefs h_u vs_u.arena ∧
    arenaClauseGarb vs_u.arena rsn_bv.toNat = false ∧
    (∀ q ∈ arenaClauseLits vs_u.arena rsn_bv.toNat,
      q = uip_lit.toNat ∨ ∃ m < h_u.trail_end.toNat, (vs_u.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
        (vs_u.level[q / 2]?.getD 0#32).toNat ≤ max_lvl.toNat) ∧
    uip_lit.toNat ∈ arenaClauseLits vs_u.arena rsn_bv.toNat

/-- Helper for the `assign_at_level` + `eagerly_subsume_last_learned` + `ret 1` tail. -/
private theorem learn_post_assign_esub_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp new_ref64 max_lvl : BitVec 64}
    {h h_u : FullHdr} {ext_u : List (BitVec 64)} {vs vs_u : ArrVals}
    {uip_lit : BitVec 32} {rsn_bv : BitVec 32} {R : Mem 64 → Prop} {m_u : Mem 64}
    (hAsgn : ∀ a m Q X, assignAtLevelSpec a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hEsub : ∀ a m Q X, eagerSubsumeSpec a m Q X →
      Γ "kissat_eagerly_subsume_last_learned" [i64, i64] [] a m Q X)
    (hcfg : h.CfgEq h_u) (hsp : LearnClauseSparseInvW F0 F_cur hp h_u ext_u vs_u)
    (hcur_lt : h_u.cur_level.toNat < h.cur_level.toNat)
    (hml_pos : 0 < max_lvl.toNat) (hml_le : max_lvl.toNat ≤ h_u.cur_level.toNat)
    (hcv_eq : h_u.cur_vars = h.cur_vars) (hfu_le : h_u.fuel.toNat ≤ h.fuel.toNat)
    (hprb : h_u.probing = h.probing) (hmcl : h_u.min_clr_len = h.min_clr_len)
    (hws1 : vs_u.work_stk1 = vs.work_stk1) (hws2 : vs_u.work_stk2 = vs.work_stk2)
    (huip_lt : uip_lit.toNat < 2 * h.cur_vars.toNat)
    (huip_z : vs_u.values[uip_lit.toNat]?.getD 0#8 = 0#8)
    (htmp_lt : ∀ k < h_u.tmp_len.toNat,
      (vs_u.tmp_lits[k]?.getD 0#32).toNat < 2 * h_u.max_vars.toNat)
    (hnr_esub : new_ref64.toNat < 0x80000000 → new_ref64.toNat ∈ arenaClauseRefs h_u vs_u.arena)
    (hrsn_ok : LcRsnOk F_cur h_u vs_u uip_lit max_lvl rsn_bv)
    (hm_u : (LearnClauseMem hp h_u ext_u vs_u ⋆ R) m_u)
    (hQ : ∀ r h' ext' vs' m', LearnClausePost F0 F_cur hp h h' ext' vs vs' r →
      (LearnClauseMem hp h' ext' vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32, i32]) (bs := []) (rs := [i64])
        "kissat_assign_at_level"
        (Arg.var hp, Arg.var uip_lit, Arg.var rsn_bv, Arg.var (max_lvl.setWidth 32), ())
        fun (_ : Tup Val []) =>
        Expr.call (as := [i64, i64]) (bs := []) (rs := [i64])
          "kissat_eagerly_subsume_last_learned" (Arg.var hp, Arg.var new_ref64, ())
          fun (_ : Tup Val []) => Expr.ret (rs := [i64]) (Arg.imm 1, ())) m_u := by
  have hlen := hsp.lengths
  have hmv := hlen.max_vars_lt; unfold dimacsBound at hmv
  have hcv_le := hlen.cur_vars_le
  have hte_lt : h_u.trail_end.toNat < h_u.cur_vars.toNat :=
    learnOtfs_trail_end_lt_of_unassigned
      (ReduceSparseCoreInvW.toLearnSparse hsp.core).toLearnOtfsCoreInvW
      (hcv_eq ▸ huip_lt) huip_z
  have hcl_lt32 : h_u.cur_level.toNat < 2 ^ 32 := by
    have := hsp.core.cur_level_le; have := hlen.trail_end_le; omega
  have hml_tr : (max_lvl.setWidth 32).toNat = max_lvl.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hml_nz : max_lvl.setWidth 32 ≠ 0#32 := fun heq => by
    have h0 := congrArg BitVec.toNat heq; rw [hml_tr] at h0
    have hz : (0#32 : BitVec 32).toNat = 0 := rfl; omega
  have hm_as_in := learnMem_carve_sub assignLvlArrays_subset_learn assignLvlArrays_nodup hm_u
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  refine hAsgn _ _ _ _ ⟨h_u, vs_u, _, LearnClauseLengthsOk.toAssignLvl hlen, hm_as_in, ?_⟩
  rw [ite_eq_right (fun hbad => by
    simp only [huip_z, ne_eq, not_true_eq_false, or_false] at hbad
    rw [hcv_eq] at hbad hte_lt hcv_le; omega)]
  intro flags' unass' phases' m_as hfl' hph' _ _ hm_as
  let h_as := assignLvlHdr h_u (max_lvl.setWidth 32) unass'
  let vs_as := assignLvlArrVals h_u vs_u uip_lit rsn_bv (max_lvl.setWidth 32) flags' phases'
  have hm_as' : (LearnClauseMem hp h_as ext_u vs_as ⋆ R) m_as :=
    learnMem_merge_sub assignLvlArrays_subset_learn assignLvlArrays_nodup rfl
      (fun a ha => by cases a <;> first | (exfalso; exact ha (by decide)) | rfl) hm_as
  have has_sp : LearnClauseSparseInvW F0 F_cur hp h_as ext_u vs_as :=
    learnSparse_of_assignLvl hsp hfl' hph' (hcv_eq ▸ huip_lt) huip_z (by rw [hml_tr]; exact hml_le)
      (fun _ => hrsn_ok.1) (fun h0 => absurd h0 hml_nz)
      (fun _ _ => by
        have hp := hrsn_ok.2; dsimp only at hp ⊢
        rw [hml_tr]
        split
        · rename_i hbin; rw [ite_eq_left hbin] at hp; exact hp
        · rename_i hlg; rw [ite_eq_right hlg] at hp; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩)
      (fun _ _ hlg => by
        have hp := hrsn_ok.2; dsimp only at hp
        rw [ite_eq_right (fun hc => hc hlg)] at hp; exact hp.2.2.2)
  have hm_es_in := learnMem_open_eagerSub hm_as'
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  refine hEsub _ _ _ _ ⟨h_as, vs_as.lit_mark, vs_as.values, vs_as.tmp_lits, vs_as.arena,
    vs_as.last_learned, vs_as.level, vs_as.reason, _,
    LearnClauseSparseInvW.toEagerPre has_sp htmp_lt hnr_esub, hm_es_in, ?_⟩
  intro ag' nr' es' ar' ll' m_fin _ hrel hll_len hll_wf hm_fin
  let h_fin := eagerSubsumeHdr h_as ag' nr' es'
  let vs_fin : ArrVals := { vs_as with arena := ar', last_learned := ll' }
  have hfin_sp := learnSparse_of_eagerSubsume has_sp hrel hll_len hll_wf
  have hm_fin' : (LearnClauseMem hp h_fin ext_u vs_fin ⋆ R) m_fin :=
    learnMem_close_eagerSub rfl hm_fin
  sym =>
    fsteps_nogrp
    ftactic =>
      exact hQ 1#64 h_fin ext_u vs_fin m_fin
        ⟨hcfg, Or.inr (Or.inl rfl), hcv_eq, hfu_le, hprb, hmcl, hws1, hws2,
          (fun hc => by cases hc), (fun hc => by cases hc), (fun _ => ⟨hfin_sp, hcur_lt⟩)⟩
        hm_fin'

/-- FrameCalc proof for `learnPostAcAst` (lines 249–266 of `kissat_learn_clause`). -/
public theorem learn_post_ac_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp new_ref64 max_lvl : BitVec 64}
    {h h_ac : FullHdr} {ext_ac : List (BitVec 64)} {vs vs_ac : ArrVals}
    {uip_lit wm : BitVec 32} {tmp_sw : List (BitVec 32)} {R : Mem 64 → Prop} {m_ac : Mem 64}
    (hAsgn : ∀ a m Q X, assignAtLevelSpec a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hEsub : ∀ a m Q X, eagerSubsumeSpec a m Q X →
      Γ "kissat_eagerly_subsume_last_learned" [i64, i64] [] a m Q X)
    (hcfg : h.CfgEq h_ac) (hac_sp : LearnClauseSparseInvW F0 F_cur hp h_ac ext_ac vs_ac)
    (hcur_lt : h_ac.cur_level.toNat < h.cur_level.toNat)
    (hml_pos : 0 < max_lvl.toNat) (hml_le : max_lvl.toNat ≤ h_ac.cur_level.toNat)
    (hcv_eq : h_ac.cur_vars = h.cur_vars) (hfu_le : h_ac.fuel.toNat ≤ h.fuel.toNat)
    (hprb : h_ac.probing = h.probing) (hmcl : h_ac.min_clr_len = h.min_clr_len)
    (hws1 : vs_ac.work_stk1 = vs.work_stk1) (hws2 : vs_ac.work_stk2 = vs.work_stk2)
    (htmp_eq : vs_ac.tmp_lits = tmp_sw) (htlen_eq : h_ac.tmp_len = h.tmp_len)
    (hsw_1 : tmp_sw[1]? = some wm)
    (htl_2 : 2 ≤ h.tmp_len.toNat) (htl_cv : h.tmp_len.toNat ≤ h.cur_vars.toNat)
    (huip_lt : uip_lit.toNat < 2 * h.cur_vars.toNat) (hwm_lt : wm.toNat < 2 * h.cur_vars.toNat)
    (htmp_lt : ∀ k < h.tmp_len.toNat, (tmp_sw[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat)
    (hwm_on_bt : ∃ idx < h_ac.trail_end.toNat,
      (vs_ac.trail[idx]?.getD 0#32).toNat = wm.toNat ^^^ 1 ∧
      (vs_ac.level[wm.toNat / 2]?.getD 0#32).toNat ≤ max_lvl.toNat)
    (hlow : ∀ q ∈ (tmp_sw.take h.tmp_len.toNat).map BitVec.toNat,
      q = uip_lit.toNat ∨ ∃ idx < h_ac.trail_end.toNat,
        (vs_ac.trail[idx]?.getD 0#32).toNat = q ^^^ 1 ∧
        (vs_ac.level[q / 2]?.getD 0#32).toNat ≤ max_lvl.toNat)
    (hr_spec : LcNrSpec F_cur h uip_lit wm tmp_sw h_ac vs_ac new_ref64)
    (hm_ac : (LearnClauseMem hp h_ac ext_ac vs_ac ⋆ R) m_ac)
    (hQ : ∀ r h' ext' vs' m', LearnClausePost F0 F_cur hp h h' ext' vs vs' r →
      (LearnClauseMem hp h' ext' vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (learnPostAcAst hp h.values h.tmp_lits uip_lit new_ref64 max_lvl) m_ac := by
  unfold learnPostAcAst
  have hlen := hac_sp.lengths
  have hmv := hlen.max_vars_lt; unfold dimacsBound at hmv
  have hmv_eq : h_ac.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hvals_ptr : h_ac.values = h.values := congrArg FullHdrCfg.values hcfg
  have htmp_ptr : h_ac.tmp_lits = h.tmp_lits := congrArg FullHdrCfg.tmp_lits hcfg
  have huip_vbd : (uip_lit.setWidth 64).toNat < vs_ac.values.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := uip_lit.isLt; omega),
      hlen.values_len]
    have hcv_le := hlen.cur_vars_le; rw [hcv_eq] at hcv_le; omega
  sym =>
    fsteps_nogrp
    · ftactic =>
        replace hm_ac := learnMem_focus_hdr hm_ac
        sym =>
          fsteps_nogrp
          ftactic =>
            refine hQ 0#64 (h_ac.set_oom 1#64) ext_ac vs_ac _
              ⟨hcfg, Or.inl rfl, hcv_eq, hfu_le, hprb, hmcl, hws1, hws2,
                (fun hc => by cases hc), (fun _ => learnSparse_of_set_oom hac_sp 1#64),
                (fun hc => by cases hc)⟩
              (learnMem_unfocus_hdr ?_)
            change (Eq ((h_ac.set_oom 1#64).toBytes.At hp) ⋆
              (array64 (hp - 2304#64) ext_ac ⋆ ArrSet h_ac learnClauseArrays vs_ac ⋆ R)) _
            clear hm_ac; simp only [sep_assoc]; assumption
    · ftactic =>
        have hne_ff : new_ref64 ≠ 0xFFFFFFFF#64 := by assumption
        have hnr_ok := (hr_spec.resolve_left hne_ff).2
        replace hm_ac := learnMem_extract_values hm_ac
        rw [hvals_ptr] at hm_ac
        sym =>
          fsteps_nogrp
          · ftactic =>
              rw [← hvals_ptr] at hm_ac
              exact hQ 0#64 h_ac ext_ac vs_ac m_ac
                ⟨hcfg, Or.inl rfl, hcv_eq, hfu_le, hprb, hmcl, hws1, hws2,
                  (fun hc => by cases hc), (fun _ => hac_sp), (fun hc => by cases hc)⟩
                (learnMem_repack_values hm_ac)
          · ftactic =>
              have huip_z : vs_ac.values[uip_lit.toNat]?.getD 0#8 = 0#8 := by
                have hraw : (vs_ac.values[(uip_lit.setWidth 64).toNat]'huip_vbd).signExtend 32 =
                    0#32 := by assumption
                have h0 := (i8_sext32_eq0 _).mp hraw
                have hidx : (uip_lit.setWidth 64).toNat = uip_lit.toNat := by
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := uip_lit.isLt; omega)]
                rw [List.getElem?_eq_getElem (by rwa [← hidx]), Option.getD_some]
                rwa [getElem_congr_idx hidx] at h0
              rw [← hvals_ptr] at hm_ac
              replace hm_ac := learnMem_repack_values hm_ac
              refine wp_join_state0 (fun ar_u : List (BitVec 32) => fun m_u =>
                let vs_u := vs_ac.set .arena ar_u
                LearnClauseSparseInvW F0 F_cur hp h_ac ext_ac vs_u ∧
                arenaClauseRefs h_ac ar_u = arenaClauseRefs h_ac vs_ac.arena ∧
                (∀ r ∈ arenaClauseRefs h_ac vs_ac.arena,
                  arenaClauseGarb ar_u r = arenaClauseGarb vs_ac.arena r ∧
                  arenaClauseLits ar_u r = arenaClauseLits vs_ac.arena r) ∧
                (LearnClauseMem hp h_ac ext_ac vs_u ⋆ R) m_u) ?_ ?_
              · intro _ ar_u m_u ⟨hu_sp, hrefs_u, hprops_u, hm_u⟩
                rw [Blocks.get_here]
                let vs_u := vs_ac.set .arena ar_u
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_state1 (t := i32) (fun rsn_bv : BitVec 32 => rsn_bv)
                      (fun rsn_bv m_r => m_r = m_u ∧
                        LcRsnOk F_cur h_ac vs_u uip_lit max_lvl rsn_bv) ?_ ?_
                    · intro _ rsn_bv m_r ⟨hmr, hrsn_ok⟩
                      rcases hmr.symm with rfl; rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact learn_post_assign_esub_wp hAsgn hEsub hcfg hu_sp hcur_lt hml_pos
                            hml_le hcv_eq hfu_le hprb hmcl hws1 hws2 huip_lt huip_z
                            (fun k hk => by
                              change (vs_ac.tmp_lits[k]?.getD 0#32).toNat < 2 * h_ac.max_vars.toNat
                              rw [htmp_eq, hmv_eq]; exact htmp_lt k (htlen_eq ▸ hk))
                            (fun hlt => by
                              by_cases hfe : new_ref64 = 0xFFFFFFFE#64
                              · subst hfe; exact absurd hlt (by decide)
                              · simp only [hfe, ↓reduceIte] at hnr_ok
                                change new_ref64.toNat ∈ arenaClauseRefs h_ac ar_u
                                rw [hrefs_u]; exact hnr_ok.2.1)
                            hrsn_ok hm_u hQ
                    · intro Jrsn hJrsn
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hfe : new_ref64 = 0xFFFFFFFE#64 := by assumption
                            simp only [hfe, ↓reduceIte] at hnr_ok
                            have hcv_le := hlen.cur_vars_le
                            rw [hcv_eq] at hcv_le
                            have hmask := bin_rsn_mask_props (l := wm) (by omega)
                            have h1_lt : 1 < vs_u.tmp_lits.length := by
                              change 1 < vs_ac.tmp_lits.length; rw [hlen.tmp_lits_len]; omega
                            have htmp1_eq : vs_u.tmp_lits[1]'h1_lt = wm :=
                              Option.some.inj (by
                                rw [← List.getElem?_eq_getElem h1_lt]
                                change vs_ac.tmp_lits[1]? = some wm; rw [htmp_eq]; exact hsw_1)
                            have h_wm_ok : LcRsnOk F_cur h_ac vs_u uip_lit max_lvl
                                ((wm &&& 0x7FFFFFFF#32) ||| 0x80000000#32) := by
                              refine ⟨hmask.1, ?_⟩
                              rw [ite_eq_left hmask.2.1, hmask.2.2]
                              exact ⟨hcv_eq ▸ hwm_lt, hnr_ok, hwm_on_bt⟩
                            replace hm_u := learnMem_extract_tmp_reason hm_u
                            rw [htmp_ptr] at hm_u
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rw [htmp1_eq]
                                refine wp_join_state1 (t := i32) (fun jr1 : BitVec 32 => jr1)
                                  (fun jr1 m_j1 => m_j1 = m_u ∧
                                    LcRsnOk F_cur h_ac vs_u uip_lit max_lvl jr1) ?_ ?_
                                · intro _ jr1 m_j1 ⟨hmj1, hok1⟩
                                  rcases hmj1.symm with rfl; rw [Blocks.get_here]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic => exact ⟨rfl, hok1⟩
                                · intro Js2 hJs2
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hwm_v_lt : wm.toNat / 2 < vs_u.reason.length := by
                                          change wm.toNat / 2 < vs_ac.reason.length
                                          rw [hlen.reason_len]; omega
                                        have hidx_r : (vs_u.tmp_lits[1]'h1_lt >>> (1 : Nat)).toNat =
                                            wm.toNat / 2 := by
                                          rw [htmp1_eq, BitVec.toNat_ushiftRight,
                                            Nat.shiftRight_eq_div_pow, Nat.pow_one]
                                        have hrbd : (vs_u.tmp_lits[1]'h1_lt >>> (1 : Nat)).toNat <
                                            vs_u.reason.length := by rwa [hidx_r]
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            let nr_lc :=
                                              vs_u.reason[(vs_u.tmp_lits[1]'h1_lt >>>
                                                (1 : Nat)).toNat]'hrbd
                                            have hnr_get : vs_u.reason[wm.toNat / 2]?.getD
                                                0xFFFFFFFF#32 = nr_lc := by
                                              rw [List.getElem?_eq_getElem hwm_v_lt,
                                                Option.getD_some]
                                              exact (getElem_congr_idx (hj := hwm_v_lt) hidx_r).symm
                                            refine wp_join_state1 (t := i32)
                                              (fun jr2 : BitVec 32 => jr2)
                                              (fun jr2 m_j2 => m_j2 = m_u ∧
                                                LcRsnOk F_cur h_ac vs_u uip_lit max_lvl jr2)
                                              ?_ ?_
                                            · intro _ jr2 m_j2 ⟨hmj2, hok2⟩
                                              rcases hmj2.symm with rfl; rw [Blocks.get_here]
                                              sym =>
                                                fsteps_nogrp
                                                ftactic => exact ⟨rfl, hok2⟩
                                            · intro Js3 hJs3
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hnr_ne : nr_lc ≠ 0xFFFFFFFF#32 := by
                                                      assumption
                                                    have hnr_hi :
                                                        (nr_lc &&& 0x80000000#32) ≠ 0#32 := by
                                                      assumption
                                                    obtain ⟨m_o, hm_o, hm_oeq, hwm_lv⟩ := hwm_on_bt
                                                    have hm_oeq' :
                                                        (vs_u.trail[m_o]?.getD 0#32).toNat =
                                                          wm.toNat ^^^ 1 := hm_oeq
                                                    have hvar_o :
                                                        (vs_u.trail[m_o]?.getD 0#32).toNat / 2 =
                                                          wm.toNat / 2 := by
                                                      rw [hm_oeq', nat_xor1_div2]
                                                    have hinv_r :=
                                                      hu_sp.core.reason_inv m_o hm_o
                                                        (by rw [hvar_o, hnr_get]; exact hnr_ne)
                                                    dsimp only at hinv_r
                                                    rw [hvar_o, hnr_get,
                                                      ite_eq_left hnr_hi] at hinv_r
                                                    obtain ⟨hot_lt, hent_ot, m_t, hm_t, hmt_eq,
                                                      hot_lv⟩ := hinv_r
                                                    rw [hm_oeq'] at hent_ot
                                                    have hent_res :=
                                                      lc_bin_resolve_entails hent_ot hnr_ok
                                                    refine ⟨rfl, hnr_ne, ?_⟩
                                                    rw [ite_eq_left hnr_hi]
                                                    exact ⟨hot_lt, hent_res, m_t,
                                                      Nat.lt_trans hm_t hm_o, hmt_eq,
                                                      Nat.le_trans (hvar_o ▸ hot_lv) hwm_lv⟩
                                                · ftactic => exact ⟨rfl, h_wm_ok⟩
                                                · ftactic => exact ⟨rfl, h_wm_ok⟩
                        · ftactic =>
                            have hne_fe : new_ref64 ≠ 0xFFFFFFFE#64 := by assumption
                            simp only [hne_fe, ↓reduceIte] at hnr_ok
                            obtain ⟨hlt31, href, hng, hlits_sub, huip_in⟩ := hnr_ok
                            obtain ⟨hto, hne32, hmsb0⟩ := lc_nat_lt31_bv32_msb0 hlt31
                            obtain ⟨hgu, hlu⟩ := hprops_u new_ref64.toNat href
                            refine ⟨rfl, hne32, ?_⟩
                            rw [ite_eq_right (fun hc => hc hmsb0), hto]
                            exact ⟨by change new_ref64.toNat ∈ arenaClauseRefs h_ac ar_u
                                      rw [hrefs_u]; exact href,
                              hgu.trans hng,
                              fun q hq => hlow q (hlits_sub q (by
                                change q ∈ arenaClauseLits ar_u _ at hq; rwa [hlu] at hq)),
                              by change uip_lit.toNat ∈ arenaClauseLits ar_u _
                                 rw [hlu]; exact huip_in⟩
              · intro Ju hJu
                replace hm_ac := learnMem_focus_hdr hm_ac
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hne_fe : new_ref64 ≠ 0xFFFFFFFE#64 := by assumption
                      simp only [hne_fe, ↓reduceIte] at hnr_ok
                      obtain ⟨hlt31, href, hng, _, _⟩ := hnr_ok
                      have hnr_lt : new_ref64.toNat < h_ac.arena_len.toNat := by assumption
                      have hnr_ar : new_ref64.toNat < vs_ac.arena.length := by
                        rw [hlen.arena_len_arr]; have := hlen.arena_len_le; omega
                      have hnr_idx : (new_ref64 * 4#64).toNat / 4 = new_ref64.toNat := by
                        have h4 : (new_ref64 * 4#64).toNat = 4 * new_ref64.toNat := by
                          rw [BitVec.toNat_mul]
                          simp only [BitVec.reduceToNat]
                          rw [Nat.mod_eq_of_lt (by omega)]; omega
                        rw [h4]; omega
                      have hnr_bd : (new_ref64 * 4#64).toNat / 4 < vs_ac.arena.length := by
                        rwa [hnr_idx]
                      have hhdr_raw : vs_ac.arena[(new_ref64 * 4#64).toNat / 4]'hnr_bd =
                          arenaHdr vs_ac.arena new_ref64.toNat := by
                        rw [getElem_congr_idx (hj := hnr_ar) hnr_idx]
                        unfold arenaHdr
                        rw [List.getElem?_eq_getElem hnr_ar, Option.getD_some]
                      replace hm_ac := learnMem_extract_arena (learnMem_unfocus_hdr hm_ac)
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          obtain ⟨hu_sp, hrefs_u, hprops_u⟩ :=
                            learnSparse_of_orUsed31 hac_sp href hng
                          refine hJu _ _
                            ⟨hu_sp, hrefs_u, hprops_u, learnMem_repack_arena ?_⟩
                          rw [← hhdr_raw, ← hnr_idx]
                          change (Eq (h_ac.toBytes.At hp) ⋆
                            array (t := i32) h_ac.arena
                              (vs_ac.arena.set ((new_ref64 * 4#64).toNat / 4)
                                (vs_ac.arena[(new_ref64 * 4#64).toNat / 4]'hnr_bd |||
                                  4160749568#32)) ⋆
                            (ArrSet h_ac (learnClauseArrays.erase .arena) vs_ac ⋆
                              (array64 (hp - 2304#64) ext_ac ⋆ R))) _
                          framecalc
                  · ftactic =>
                      have hse : vs_ac.set .arena vs_ac.arena = vs_ac := by cases vs_ac; rfl
                      exact hJu vs_ac.arena m_ac
                        ⟨hse.symm ▸ hac_sp, rfl, fun _ _ => ⟨rfl, rfl⟩,
                          hse.symm ▸ learnMem_unfocus_hdr hm_ac⟩
                  · ftactic =>
                      have hse : vs_ac.set .arena vs_ac.arena = vs_ac := by cases vs_ac; rfl
                      exact hJu vs_ac.arena m_ac
                        ⟨hse.symm ▸ hac_sp, rfl, fun _ _ => ⟨rfl, rfl⟩,
                          hse.symm ▸ learnMem_unfocus_hdr hm_ac⟩

end LeanQbe.T.Examples.Kissat.Proofs.Learn
