/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.FailedLitTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc Helpers for `kissat_analyze_failed_literal` — Part 0 (`FailedLitSteps0.lean`)

Provides:
- `FlFocusMem`: focused view of `FailedLitMem` with stable base pointers from the entry header `h`.
- Shared pure helpers (`fl_hdr_void_preserves_sparse`, `fl_arena_clause_sz`, `fl_arena_clause_lit`,
  `fl_mark_lit_skip`, `fl_take_succ_list`).
- `flPostLoopBlock` & `fl_post_loop_wp` (post-loop bump/reset/backtrack/assign/stats phase).
- `flSeedBinExpr` & `fl_seed_bin_wp` (binary conflict seeding).
- `flSeedLargeExpr` & `fl_seed_large_wp` (large-clause conflict seeding).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Focused Memory View & Shared Pure Helpers -/

/-- Focused view of `FailedLitMem hp h' ext vs` using base pointers from the entry header `h_ptr`.
Matches `FailedLitMem hp h' ext vs` whenever `h_ptr.CfgEq h'`. -/
@[expose] public def FlFocusMem (hp : BitVec 64) (h_ptr h' : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
    array (t := i8) h_ptr.values vs.values ⋆ array (t := i8) h_ptr.mark vs.mark ⋆
    array (t := i32) h_ptr.level vs.level ⋆ array (t := i32) h_ptr.reason vs.reason ⋆
    array (t := i32) h_ptr.trail vs.trail ⋆ array (t := i32) h_ptr.tmp_lits vs.tmp_lits ⋆
    array (t := i32) h_ptr.frame_dec vs.frame_dec ⋆ array (t := i32) h_ptr.arena vs.arena ⋆
    array (t := i32) h_ptr.work_stk1 vs.work_stk1 ⋆ ArrSet h_ptr failedLitRestTags vs

public theorem flFocusMem_eq_failedLitMem {hp : BitVec 64} {h_ptr h' : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (hcfg : h_ptr.CfgEq h') :
    FlFocusMem hp h_ptr h' ext vs = FailedLitMem hp h' ext vs := by
  have h1 : h'.values = h_ptr.values := congrArg FullHdrCfg.values hcfg
  have h2 : h'.mark = h_ptr.mark := congrArg FullHdrCfg.mark hcfg
  have h3 : h'.level = h_ptr.level := congrArg FullHdrCfg.level hcfg
  have h4 : h'.reason = h_ptr.reason := congrArg FullHdrCfg.reason hcfg
  have h5 : h'.trail = h_ptr.trail := congrArg FullHdrCfg.trail hcfg
  have h6 : h'.tmp_lits = h_ptr.tmp_lits := congrArg FullHdrCfg.tmp_lits hcfg
  have h7 : h'.frame_dec = h_ptr.frame_dec := congrArg FullHdrCfg.frame_dec hcfg
  have h8 : h'.arena = h_ptr.arena := congrArg FullHdrCfg.arena hcfg
  have h9 : h'.work_stk1 = h_ptr.work_stk1 := congrArg FullHdrCfg.work_stk1 hcfg
  dsimp only [FlFocusMem]
  rw [failedLitMem_carve_focus, ArrSet.congr_hdr hcfg, h1, h2, h3, h4, h5, h6, h7, h8, h9]

public theorem flRest_set_mark_ws1 (h : FullHdr) (vs : ArrVals) (mrk : List (BitVec 8))
    (ws1 : List (BitVec 32)) :
    ArrSet h failedLitRestTags { vs with mark := mrk, work_stk1 := ws1 } =
      ArrSet h failedLitRestTags vs :=
  ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)

public theorem flRest_set_tmp (h : FullHdr) (vs : ArrVals) (tmp : List (BitVec 32)) :
    ArrSet h failedLitRestTags { vs with tmp_lits := tmp } = ArrSet h failedLitRestTags vs :=
  ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)

public theorem fl_bv32_lshr1 (x : BitVec 32) : (x >>> 1).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem fl_bv64_mul4_mod4 {x : BitVec 64} (hx : 4 * x.toNat < 2 ^ 64) :
    (x * 4#64).toNat % 4 = 0 := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega : x.toNat * 4 < 2 ^ 64)]
  omega

public theorem fl_list_getElem_congr {α : Type} {xs ys : List α} (h : xs = ys) {i j : Nat}
    (hi : i < xs.length) (hj : j < ys.length) (hij : i = j) : xs[i]'hi = ys[j]'hj := by
  subst h; subst hij; rfl

public theorem fl_mark_lit_skip {F0 : CNF Nat} {F_cur : List (List Nat)} {cut t q : Nat}
    {h : FullHdr} {vs : ArrVals} {mrk : List (BitVec 8)}
    (hw : FailedLitCutCoreInvW F0 F_cur cut h vs) (_hcl1 : h.cur_level.toNat = 1)
    (_ht_le : t ≤ h.trail_end.toNat) (hq_lt : q < 2 * h.cur_vars.toNat)
    (hzero : (vs.level[q / 2]?.getD 0#32).toNat = 0 → vs.values[q]?.getD 0#8 = 0xFF#8)
    (hpos : 0 < (vs.level[q / 2]?.getD 0#32).toNat →
      mrk[q / 2]?.getD 0#8 ≠ 0#8 ∧ ∃ m < t, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [q ^^^ 1]) ∨ q ∈ flLits mrk vs.trail t := by
  by_cases hlv0 : (vs.level[q / 2]?.getD 0#32).toNat = 0
  · exact Or.inl (hw.vals_level0_sound _ (litNeg_lt_two_mul hq_lt)
      ((hw.vals_neg_iff _ hq_lt).mp (hzero hlv0)) (by rw [fl_xor1_div2]; exact hlv0))
  · obtain ⟨hmrk, m, hm_t, hm_eq⟩ := hpos (Nat.pos_of_ne_zero hlv0)
    have hmem : m ∈ flIdxs mrk vs.trail t :=
      (flIdxs_mem_iff.mpr ⟨hm_t, by rw [hm_eq, fl_xor1_div2]; exact hmrk⟩)
    refine Or.inr (List.mem_map.mpr ⟨m, hmem, ?_⟩)
    rw [hm_eq, fl_xor1_xor1]

public theorem fl_arena_clause_sz {h h1 : FullHdr} {vs vs1 : ArrVals} {ref32 : BitVec 32}
    {cref : Nat} (hlen0 : FailedLitLengthsOk h vs) (_hlen1 : FailedLitLengthsOk h1 vs1)
    (har : vs1.arena = vs.arena) (_hal : h1.arena_len = h.arena_len) (href : ref32.toNat = cref)
    (hwf : cref + 3 ≤ h.arena_len.toNat ∧ 3 ≤ arenaClauseSize vs.arena cref ∧
      cref + 3 + arenaClauseSize vs.arena cref ≤ h.arena_len.toNat) :
    ∃ (hlt : (ref32.setWidth 64 + 2#64).toNat < vs1.arena.length),
      (vs1.arena[(ref32.setWidth 64 + 2#64).toNat]'hlt).toNat = arenaClauseSize vs.arena cref ∧
      cref + 3 + arenaClauseSize vs.arena cref ≤ vs.arena.length ∧
      (arenaClauseLits vs.arena cref).length = arenaClauseSize vs.arena cref := by
  have hac_lt := hlen0.arena_cap_lt; unfold dimacsBound at hac_lt
  have hal_le := hlen0.arena_len_le
  have h1_len : vs1.arena.length = h.arena_cap.toNat := by rw [har, hlen0.arena_len_arr]
  have href64 : (ref32.setWidth 64).toNat = cref := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := ref32.isLt; omega), href]
  have hidx : (ref32.setWidth 64 + 2#64).toNat = cref + 2 := by
    rw [BitVec.toNat_add, href64, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hlt : (ref32.setWidth 64 + 2#64).toNat < vs1.arena.length := by rw [hidx, h1_len]; omega
  have hbd : cref + 3 + arenaClauseSize vs.arena cref ≤ vs.arena.length := by
    rw [hlen0.arena_len_arr]; omega
  refine ⟨hlt, ?_, hbd, arenaClauseLits_length hbd⟩
  have h2 : cref + 2 < vs.arena.length := by omega
  unfold arenaClauseSize
  rw [List.getElem?_eq_getElem h2, Option.getD_some]
  rw [fl_list_getElem_congr har hlt h2 hidx]

public theorem fl_arena_clause_lit {h h1 : FullHdr} {vs vs1 : ArrVals} {ref32 i : BitVec 32}
    {cref : Nat} (hlen0 : FailedLitLengthsOk h vs) (_hlen1 : FailedLitLengthsOk h1 vs1)
    (har : vs1.arena = vs.arena) (href : ref32.toNat = cref)
    (hbd : cref + 3 + arenaClauseSize vs.arena cref ≤ vs.arena.length)
    (hi : i.toNat < arenaClauseSize vs.arena cref) :
    ∃ (hlt : (ref32.setWidth 64 + 3#64 + i.setWidth 64).toNat < vs1.arena.length)
      (hl_len : i.toNat < (arenaClauseLits vs.arena cref).length),
      (arenaClauseLits vs.arena cref)[i.toNat]'hl_len =
        (vs1.arena[(ref32.setWidth 64 + 3#64 + i.setWidth 64).toNat]'hlt).toNat ∧
      (vs1.arena[(ref32.setWidth 64 + 3#64 + i.setWidth 64).toNat]'hlt).toNat ∈
        arenaClauseLits vs.arena cref := by
  have hac_lt := hlen0.arena_cap_lt; unfold dimacsBound at hac_lt
  have h1_len : vs1.arena.length = vs.arena.length := congrArg List.length har
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen0.arena_len_arr
  have href64 : (ref32.setWidth 64).toNat = cref := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := ref32.isLt; omega), href]
  have hi64 : (i.setWidth 64).toNat = i.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  have hidx3 : (ref32.setWidth 64 + 3#64).toNat = cref + 3 := by
    rw [BitVec.toNat_add, href64, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hidx : (ref32.setWidth 64 + 3#64 + i.setWidth 64).toNat = cref + 3 + i.toNat := by
    rw [BitVec.toNat_add, hidx3, hi64, Nat.mod_eq_of_lt (by omega)]
  have hlt : (ref32.setWidth 64 + 3#64 + i.setWidth 64).toNat < vs1.arena.length := by
    rw [hidx, h1_len]; omega
  have hl_len : i.toNat < (arenaClauseLits vs.arena cref).length := by
    rw [arenaClauseLits_length hbd]; exact hi
  have hget_lit := arenaClauseLits_getElem hbd hi hl_len (by omega)
  have hget := fl_list_getElem_congr har hlt (by omega : cref + 3 + i.toNat < vs.arena.length) hidx
  rw [← hget] at hget_lit
  exact ⟨hlt, hl_len, hget_lit, hget_lit ▸ List.getElem_mem hl_len⟩

private theorem fl_sparse_congr_hdr_void {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hfr : RestoreBumpHdrFrame h h')
    (hvals : vs'.values = vs.values) (hlvl : vs'.level = vs.level)
    (hrsn : vs'.reason = vs.reason) (htrl : vs'.trail = vs.trail)
    (htp : vs'.trail_pos = vs.trail_pos) (hft : vs'.frame_trail = vs.frame_trail)
    (har : vs'.arena = vs.arena)
    (hsp : FailedLitSparseCoreInvW F0 F_cur h vs) :
    FailedLitSparseCoreInvW F0 F_cur h' vs' := by
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hfr.core
  have hte : h'.trail_end = h.trail_end := congrArg CoreHdrExceptMcl.trail_end hfr.core
  have hcl : h'.cur_level = h.cur_level := congrArg CoreHdrExceptMcl.cur_level hfr.core
  have hal : h'.arena_len = h.arena_len := congrArg CoreHdrExceptMcl.arena_len hfr.core
  have hdm : h'.dense_mode = h.dense_mode := congrArg CoreHdrExceptMcl.dense_mode hfr.core
  have hinc : h'.inconsistent = h.inconsistent := congrArg CoreHdrExceptMcl.inconsistent hfr.core
  have hrefs : arenaClauseRefs h' vs.arena = arenaClauseRefs h vs.arena := by
    unfold arenaClauseRefs; rw [hal]
  refine
    { ext_sound := by rw [hcv]; exact hsp.ext_sound
      inconsistent_sound := by rw [hinc]; exact hsp.inconsistent_sound
      dense_zero := hdm.trans hsp.dense_zero
      arena := har ▸ arenaClausesInv_congr_hdr hcv hal hsp.arena
      cur_level_le := by rw [hcl, hte]; exact hsp.cur_level_le
      trail_lits_lt := by rw [hte, htrl, hcv]; exact hsp.trail_lits_lt
      trail_vars_nodup := by rw [hte, htrl]; exact hsp.trail_vars_nodup
      vals_domain := by rw [hcv, hvals]; exact hsp.vals_domain
      vals_neg_iff := by rw [hcv, hvals]; exact hsp.vals_neg_iff
      trail_vals_true := by rw [hte, htrl, hvals]; exact hsp.trail_vals_true
      vals_pos_on_trail := by rw [hcv, hvals, hlvl, hte, htrl]; exact hsp.vals_pos_on_trail
      vals_lvl_le := by rw [hcv, hvals, hlvl, hcl]; exact hsp.vals_lvl_le
      dec_earliest := by rw [hte, htrl, hlvl, hrsn]; exact hsp.dec_earliest
      levels_inhabited := by rw [hcl, hte, htrl, hlvl]; exact hsp.levels_inhabited
      vals_level0_sound := by rw [hcv, hvals, hlvl]; exact hsp.vals_level0_sound
      trail_pos_inv := by rw [hte, htrl, htp]; exact hsp.trail_pos_inv
      vals_level0_rsn_none := by rw [hcv, hvals, hlvl, hrsn]; exact hsp.vals_level0_rsn_none
      frame_trail_lt := by rw [hcl, hft, hte]; exact hsp.frame_trail_lt
      frame_trail_mono := by rw [hcl, hft]; exact hsp.frame_trail_mono
      frame_trail_before_lt := by rw [hcl, hft, htrl, hlvl]; exact hsp.frame_trail_before_lt
      reason_inv_below := ?_
      reason_lit_mem_below := by
        intro idx hidx; dsimp only; rw [hte] at hidx
        rw [htrl, hrsn, hlvl, hcl, har]; exact hsp.reason_lit_mem_below idx hidx
      reason_inv := ?_
      reason_lit_mem := by
        intro idx hidx; dsimp only; rw [hte] at hidx
        rw [htrl, hrsn, har]; exact hsp.reason_lit_mem idx hidx }
  · intro idx hidx; dsimp only; rw [hte] at hidx
    rw [htrl, hrsn, hlvl, hcl, har, hvals]
    have h1 := hsp.reason_inv_below idx hidx; dsimp only at h1
    intro hlv hne; have h2 := h1 hlv hne
    by_cases hbin : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
        0x80000000#32) ≠ 0#32
    · rw [ite_eq_left hbin] at h2 ⊢; rw [hcv]; exact h2
    · rw [ite_eq_right hbin] at h2 ⊢; rw [hrefs]; exact h2
  · intro idx hidx; dsimp only; rw [hte] at hidx
    rw [htrl, hrsn, hlvl, har, hvals]
    have h1 := hsp.reason_inv idx hidx; dsimp only at h1
    intro hne; have h2 := h1 hne
    by_cases hbin : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
        0x80000000#32) ≠ 0#32
    · rw [ite_eq_left hbin] at h2 ⊢; rw [hcv]; exact h2
    · rw [ite_eq_right hbin] at h2 ⊢; rw [hrefs]; exact h2

private theorem fl_hdr_set_stats_frame (h : FullHdr) (v : BitVec 64) :
    RestoreBumpHdrFrame h (h.set_conflicts v) ∧
    RestoreBumpHdrFrame h (h.set_learned_lits v) ∧
    RestoreBumpHdrFrame h (h.set_iterating v) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

private theorem fl_lengths_set_stats {h : FullHdr} {vs : ArrVals} (hl : FailedLitLengthsOk h vs)
    (v : BitVec 64) :
    FailedLitLengthsOk (h.set_conflicts v) vs ∧
    FailedLitLengthsOk (h.set_learned_lits v) vs ∧
    FailedLitLengthsOk (h.set_iterating v) vs := by
  refine ⟨failedLitLengthsOk_congr_hdr (h := h) rfl rfl hl.min_clr_len_le hl,
    failedLitLengthsOk_congr_hdr (h := h) rfl rfl hl.min_clr_len_le hl,
    failedLitLengthsOk_congr_hdr (h := h) rfl rfl hl.min_clr_len_le hl⟩

/-! ## 2. Post-Loop Block (`flPostLoopBlock`, `fl_post_loop_wp`) -/

@[expose] public noncomputable def flPostAssignStepExpr (hp pVals pTmp k : BitVec 64) (Jlp
    : Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (.mul i64) (Arg.var k, Arg.imm 4, ())) fun p_m =>
  Expr.let_ (Op.mk (.add i64) (Arg.var pTmp, Arg.var p_m.fst, ())) fun p_a =>
  Expr.load i32 (Arg.var p_a.fst) fun ld =>
  Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p_z =>
  Expr.let_ (Op.mk (.add i64) (Arg.var pVals, Arg.var p_z.fst, ())) fun p_v =>
  Expr.load i8 (Arg.var p_v.fst) fun ld_1 =>
  Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) fun p_t0 =>
  Expr.let_ (Op.mk (.sext 8 32) (Arg.var ld_1, ())) fun p_9 =>
  Expr.let_ (Op.mk (.sext 8 32) (Arg.var p_t0.fst, ())) fun p_z0 =>
  Expr.let_ (Op.mk (.cmp .slt i32 .bool rfl) (Arg.var p_9.fst, Arg.var p_z0.fst, ())) fun p_s =>
  Expr.jnz (Arg.var p_s.fst)
    (Expr.call (as := [i64]) (bs := []) "kissat_reset_analyzed" (Arg.var hp, ()) fun _ =>
     @Expr.group Val Cont [i64] [[]] (fun _ =>
      Blocks.cons (fun _ => Expr.ret (Arg.imm 20, ()))
      Blocks.nil) fun Js_cfl =>
      Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 520, ())) fun p_pr =>
      Expr.load i64 (Arg.var p_pr.fst) fun ld_pr =>
      Expr.let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var ld_pr, Arg.imm 0, ())) fun p_peq =>
      Expr.jnz (Arg.var p_peq.fst)
        (Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 336, ())) fun p_c1 =>
         Expr.load i64 (Arg.var p_c1.fst) fun ld_c =>
         Expr.let_ (Op.mk (.add i64) (Arg.var ld_c, Arg.imm 1, ())) fun p_c2 =>
         Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 336, ())) fun p_c3 =>
         Expr.store (t := i64) (Arg.var p_c2.fst) (Arg.var p_c3.fst) (Expr.jump Js_cfl.fst ()))
        (Expr.jump Js_cfl.fst ()))
    (@Expr.group Val Cont [i64] [[]] (fun _ =>
      Blocks.cons (fun _ =>
        Expr.let_ (Op.mk (.add i64) (Arg.var k, Arg.imm 1, ())) fun p_k1 =>
        Expr.jump Jlp (Arg.var p_k1.fst, ()))
      Blocks.nil) fun Js_nxt =>
    Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun p_z2 =>
    Expr.let_ (Op.mk (.add i64) (Arg.var pVals, Arg.var p_z2.fst, ())) fun p_v2 =>
    Expr.load i8 (Arg.var p_v2.fst) fun ld_2 =>
    Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) fun p_t1 =>
    Expr.let_ (Op.mk (.sext 8 32) (Arg.var ld_2, ())) fun p_10 =>
    Expr.let_ (Op.mk (.sext 8 32) (Arg.var p_t1.fst, ())) fun p_z1 =>
    Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var p_10.fst, Arg.var p_z1.fst, ())) fun p_eq =>
    Expr.jnz (Arg.var p_eq.fst)
      (Expr.call (as := [i64, i32, i32, i32]) (bs := []) "kissat_assign_at_level"
        (Arg.var hp, Arg.var ld, Arg.imm 0xFFFFFFFF, Arg.imm 0, ())
        fun _ => Expr.jump Js_nxt.fst ())
      (Expr.jump Js_nxt.fst ()))

@[expose] public noncomputable def flPostExitExpr (hp : BitVec 64) : Expr Val Cont [i64] :=
  @Expr.group Val Cont [i64] [[]] (fun _ =>
    Blocks.cons (fun _ =>
      @Expr.group Val Cont [i64] [[]] (fun _ =>
        Blocks.cons (fun _ =>
          Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 344, ())) fun p_l1 =>
          Expr.load i64 (Arg.var p_l1.fst) fun ld_1 =>
          Expr.let_ (Op.mk (.add i64) (Arg.var ld_1, Arg.imm 1, ())) fun p_l2 =>
          Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 344, ())) fun p_10 =>
          Expr.store (t := i64) (Arg.var p_l2.fst) (Arg.var p_10.fst) (
          Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 1032, ())) fun p_it =>
          Expr.store (t := i64) (Arg.imm 1) (Arg.var p_it.fst)
            (Expr.ret (Arg.imm 1, ()))))
        Blocks.nil) fun Js_em =>
        Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 520, ())) fun p_pr =>
        Expr.load i64 (Arg.var p_pr.fst) fun ld_pr =>
        Expr.let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var ld_pr, Arg.imm 0, ())) fun p_peq =>
        Expr.jnz (Arg.var p_peq.fst)
          (Expr.call (as := [i64]) (bs := []) "kissat_tick_reluctant" (Arg.var hp, ()) fun _ =>
          Expr.call (as := [i64, i64]) (bs := []) "kissat_update_smooth"
            (Arg.var hp, Arg.imm 0, ()) fun _ =>
            Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 336, ())) fun p_c1 =>
            Expr.load i64 (Arg.var p_c1.fst) fun ld =>
            Expr.let_ (Op.mk (.add i64) (Arg.var ld, Arg.imm 1, ())) fun p_c2 =>
            Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 336, ())) fun p_9 =>
            Expr.store (t := i64) (Arg.var p_c2.fst) (Arg.var p_9.fst) (Expr.jump Js_em.fst ()))
          (Expr.jump Js_em.fst ()))
    Blocks.nil) fun Js_bm =>
    Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 272, ())) fun p_mcl =>
    Expr.load i64 (Arg.var p_mcl.fst) fun ld_mcl =>
    Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ld_mcl, Arg.imm 0, ())) fun p_gt =>
    Expr.jnz (Arg.var p_gt.fst)
      (Expr.call (as := [i64, .bool]) (bs := []) "kissat_bump_analyzed"
        (Arg.var hp, Arg.imm false, ()) fun _ =>
       Expr.call (as := [i64]) (bs := []) "kissat_reset_analyzed" (Arg.var hp, ()) fun _ =>
         Expr.jump Js_bm.fst ())
      (Expr.jump Js_bm.fst ())

@[expose] public noncomputable def flPostLoopBlock (hp pVals pTmp cv : BitVec 64) (nf : BitVec 32) :
    Blocks Val Cont [i64] [[i64, i64, .bool, i64, i32, .bool]] :=
  Blocks.cons (fun (p : Tup Val [i64, i64, .bool, i64, i32, .bool]) =>
    Expr.jnz (Arg.var p.snd.snd.snd.snd.snd.fst)
      (Expr.call (as := [i64]) (bs := []) "kissat_reset_analyzed" (Arg.var hp, ()) fun _ =>
        Expr.ret (Arg.imm 0, ()))
      (Expr.let_ (Op.mk (.cmp .uge i64 .bool rfl) (Arg.var p.snd.fst, Arg.var cv, ()))
        fun p_1 =>
        Expr.jnz (Arg.var p_1.fst)
          (Expr.call (as := [i64]) (bs := []) "kissat_reset_analyzed" (Arg.var hp, ()) fun _ =>
            Expr.ret (Arg.imm 0, ()))
          (Expr.let_ (Op.mk (.mul i64) (Arg.var p.snd.fst, Arg.imm 4, ())) fun p_2 =>
            Expr.let_ (Op.mk (.add i64) (Arg.var pTmp, Arg.var p_2.fst, ())) fun p_3 =>
            Expr.store (t := i32) (Arg.var nf) (Arg.var p_3.fst) (
            Expr.let_ (Op.mk (.add i64) (Arg.var p.snd.fst, Arg.imm 1, ())) fun p =>
            Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 192, ())) fun p_4 =>
            Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_4.fst) (
            Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack_without_updating_phases"
              (Arg.var hp, Arg.imm 0, ()) fun _ =>
            @Expr.group Val Cont [i64] [[i64]] (fun Js_lp =>
              Blocks.cons (fun (p_8 : Tup Val [i64]) =>
                Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl)
                    (Arg.var p_8.fst, Arg.var p.fst, ())) fun p_c =>
                Expr.jnz (Arg.var p_c.fst)
                  (flPostAssignStepExpr hp pVals pTmp p_8.fst Js_lp.fst)
                  (flPostExitExpr hp))
              Blocks.nil) fun Js_lp => Expr.jump Js_lp.fst (Arg.imm 0, ()))))))
    Blocks.nil

/-- Helper invariant for the post-backtrack level-0 unit-assignment loop (`done = false`,
carrying `AnaMarksCov`) and post-reset exit (`done = true`, carrying `MrkZero`). -/
private structure FlAssignInv (done : Bool) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h h_k : FullHdr) (ext' : List (BitVec 64)) (vs vs_k : ArrVals)
    (tmp_t : List (BitVec 32)) : Prop where
  cfg : h.CfgEq h_k
  len : FailedLitLengthsOk h_k vs_k
  sp : FailedLitSparseCoreInvW F0 F_cur h_k vs_k
  cl0 : h_k.cur_level = 0#64
  cv : h_k.cur_vars = h.cur_vars
  al : h_k.arena_len = h.arena_len
  wl : h_k.wlen = h.wlen
  fu : h_k.fuel = h.fuel
  pb : h_k.probing = h.probing
  dm : h_k.dense_mode = h.dense_mode
  om : h_k.oom = h.oom
  ex : h_k.extend_len = h.extend_len
  fr : h_k.first_reducible = h.first_reducible
  ar : vs_k.arena = vs.arena
  fd : vs_k.frame_dec = vs.frame_dec
  marks : if done then MrkZero h_k vs_k.mark else AnaMarksCov h_k vs_k.mark vs_k.work_stk1
  tmp : vs_k.tmp_lits = tmp_t

private theorem fl_assignInv_of_bt {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h h_t h_bt : FullHdr} {ext : List (BitVec 64)}
    {vs vs_t vs_bt : ArrVals}
    (hok_t : FailedStateOk h h_t vs vs_t cut)
    (hbt : BtAfterConfl0Post F0 F_cur h_t h_bt vs_t vs_bt) :
    FlAssignInv false F0 F_cur hp h h_bt ext vs vs_bt vs_t.tmp_lits := by
  have hcfg_t : h.CfgEq h_t := by rw [hok_t.hdr]; rfl
  have hmv_bt : h_bt.max_vars = h_t.max_vars := congrArg FullHdrCfg.max_vars hbt.cfg_eq
  have hmrk_bt : vs_bt.mark = vs_t.mark := hbt.unowned_eq .mark (by decide)
  have hws1_bt : vs_bt.work_stk1 = vs_t.work_stk1 := hbt.unowned_eq .work_stk1 (by decide)
  exact
    { cfg := hcfg_t.trans hbt.cfg_eq
      len := hbt.lengths
      sp := hbt.core
      cl0 := hbt.cur_level_zero
      cv := hbt.cur_vars_eq.trans (by rw [hok_t.hdr]; rfl)
      al := hbt.arena_len_eq.trans (by rw [hok_t.hdr]; rfl)
      wl := hbt.wlen_eq.trans (by rw [hok_t.hdr]; rfl)
      fu := hbt.fuel_eq.trans (by rw [hok_t.hdr]; rfl)
      pb := hbt.probing_eq.trans (by rw [hok_t.hdr]; rfl)
      dm := hbt.dense_mode_eq.trans (by rw [hok_t.hdr]; rfl)
      om := hbt.oom_eq.trans (by rw [hok_t.hdr]; rfl)
      ex := hbt.extend_len_eq.trans (by rw [hok_t.hdr]; rfl)
      fr := hbt.first_reducible_eq.trans (by rw [hok_t.hdr]; rfl)
      ar := (hbt.unowned_eq .arena (by decide)).trans
        (show vs_t.arena = vs.arena by rw [hok_t.vals])
      fd := (hbt.unowned_eq .frame_dec (by decide)).trans
        (show vs_t.frame_dec = vs.frame_dec by rw [hok_t.vals])
      marks := by
        rw [hmrk_bt, hws1_bt]
        exact anaMarksCov_congr_hdr hmv_bt hbt.cur_vars_eq hbt.min_clr_len_eq hok_t.cov
      tmp := hbt.unowned_eq .tmp_lits (by decide) }

private theorem fl_assignInv_of_void {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h h_k h' : FullHdr} {ext' : List (BitVec 64)} {vs vs_k vs' : ArrVals}
    {tmp_t : List (BitVec 32)}
    (hk : FlAssignInv true F0 F_cur hp h h_k ext' vs vs_k tmp_t)
    (hfr : RestoreBumpHdrFrame h_k h') (hlen' : FailedLitLengthsOk h' vs')
    (hvals : vs'.values = vs_k.values) (hmrk : vs'.mark = vs_k.mark)
    (hlvl : vs'.level = vs_k.level) (hrsn : vs'.reason = vs_k.reason)
    (htrl : vs'.trail = vs_k.trail) (htp : vs'.trail_pos = vs_k.trail_pos)
    (hft : vs'.frame_trail = vs_k.frame_trail) (hfd : vs'.frame_dec = vs_k.frame_dec)
    (har : vs'.arena = vs_k.arena) :
    FlAssignInv true F0 F_cur hp h h' ext' vs vs' vs'.tmp_lits :=
  { cfg := hk.cfg.trans hfr.cfg
    len := hlen'
    sp := fl_sparse_congr_hdr_void hfr hvals hlvl hrsn htrl htp hft har hk.sp
    cl0 := (congrArg CoreHdrExceptMcl.cur_level hfr.core).trans hk.cl0
    cv := (congrArg CoreHdrExceptMcl.cur_vars hfr.core).trans hk.cv
    al := (congrArg CoreHdrExceptMcl.arena_len hfr.core).trans hk.al
    wl := (congrArg CoreHdrExceptMcl.wlen hfr.core).trans hk.wl
    fu := (congrArg CoreHdrExceptMcl.fuel hfr.core).trans hk.fu
    pb := (congrArg CoreHdrExceptMcl.probing hfr.core).trans hk.pb
    dm := (congrArg CoreHdrExceptMcl.dense_mode hfr.core).trans hk.dm
    om := (congrArg CoreHdrExceptMcl.oom hfr.core).trans hk.om
    ex := hfr.extend_len.trans hk.ex
    fr := (congrArg CoreHdrExceptMcl.first_reducible hfr.core).trans hk.fr
    ar := har.trans hk.ar
    fd := hfd.trans hk.fd
    marks := fun v hv => by
      have hmv : h'.max_vars = h_k.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
      rw [hmrk]; exact hk.marks v (hmv ▸ hv)
    tmp := rfl }

private theorem fl_assignInv_of_reset {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h h_k : FullHdr} {ext' : List (BitVec 64)} {vs vs_k : ArrVals}
    {tmp_t : List (BitVec 32)} {mrk' : List (BitVec 8)}
    (hk : FlAssignInv false F0 F_cur hp h h_k ext' vs vs_k tmp_t)
    (hml' : mrk'.length = h_k.max_vars.toNat) (hmz' : MrkZero h_k mrk') :
    FlAssignInv true F0 F_cur hp h (h_k.set_min_clr_len 0#64) ext' vs
      { vs_k with mark := mrk' } vs_k.tmp_lits :=
  let h' := h_k.set_min_clr_len 0#64
  let vs' : ArrVals := { vs_k with mark := mrk' }
  { cfg := hk.cfg
    len := { hk.len with
      min_clr_len_le := by change (0#64 : BitVec 64).toNat ≤ _; exact Nat.zero_le _
      mark_len := hml' }
    sp := fl_sparse_congr_hdr_void (h := h_k) (h' := h') (vs := vs_k) (vs' := vs')
      ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl hk.sp
    cl0 := hk.cl0
    cv := hk.cv
    al := hk.al
    wl := hk.wl
    fu := hk.fu
    pb := hk.pb
    dm := hk.dm
    om := hk.om
    ex := hk.ex
    fr := hk.fr
    ar := hk.ar
    fd := hk.fd
    marks := hmz'
    tmp := rfl }

private theorem fl_assignInv_of_bump_reset {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h h_k h_b : FullHdr} {ext ext_b : List (BitVec 64)} {vs vs_k vs_b : ArrVals}
    {tmp_t : List (BitVec 32)} {mrk_c : List (BitVec 8)}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hk : FlAssignInv false F0 F_cur hp h h_k ext vs vs_k tmp_t)
    (hbp : BumpPost false hp h_k h_b ext ext_b vs_k vs_b ExtRel)
    (hlen_b : FailedLitLengthsOk h_b vs_b)
    (htrl_b : vs_b.trail = vs_k.trail) (htp_b : vs_b.trail_pos = vs_k.trail_pos)
    (hft_b : vs_b.frame_trail = vs_k.frame_trail) (hfd_b : vs_b.frame_dec = vs_k.frame_dec)
    (hml_c : mrk_c.length = h_b.max_vars.toNat) (hmz_c : MrkZero h_b mrk_c) :
    FlAssignInv true F0 F_cur hp h (h_b.set_min_clr_len 0#64) ext_b vs
      { vs_b with mark := mrk_c } vs_b.tmp_lits :=
  let h_c := h_b.set_min_clr_len 0#64
  let vs_c : ArrVals := { vs_b with mark := mrk_c }
  let hfr : RestoreBumpHdrFrame h_k h_c := RestoreBumpHdrFrame.trans hbp.hdr ⟨rfl, rfl, rfl⟩
  { cfg := hk.cfg.trans hfr.cfg
    len := { hlen_b with
      min_clr_len_le := by change (0#64 : BitVec 64).toNat ≤ _; exact Nat.zero_le _
      mark_len := hml_c }
    sp := fl_sparse_congr_hdr_void hfr hbp.values_eq hbp.level_eq hbp.reason_eq
      htrl_b htp_b hft_b hbp.arena_eq hk.sp
    cl0 := (congrArg CoreHdrExceptMcl.cur_level hfr.core).trans hk.cl0
    cv := (congrArg CoreHdrExceptMcl.cur_vars hfr.core).trans hk.cv
    al := (congrArg CoreHdrExceptMcl.arena_len hfr.core).trans hk.al
    wl := (congrArg CoreHdrExceptMcl.wlen hfr.core).trans hk.wl
    fu := (congrArg CoreHdrExceptMcl.fuel hfr.core).trans hk.fu
    pb := (congrArg CoreHdrExceptMcl.probing hfr.core).trans hk.pb
    dm := (congrArg CoreHdrExceptMcl.dense_mode hfr.core).trans hk.dm
    om := (congrArg CoreHdrExceptMcl.oom hfr.core).trans hk.om
    ex := hfr.extend_len.trans hk.ex
    fr := (congrArg CoreHdrExceptMcl.first_reducible hfr.core).trans hk.fr
    ar := hbp.arena_eq.trans hk.ar
    fd := hfd_b.trans hk.fd
    marks := hmz_c
    tmp := rfl }

private theorem fl_post_assign_step_wp {Γ Q X}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hExtRefl : ∀ e, ExtRel e e)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    (hReset : ∀ a m Q X, flResetSpecWith F a m Q X →
      Γ "kissat_reset_analyzed" [i64] [] a m Q X)
    (hAssign : ∀ a m Q X, flAssign0SpecWith F a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h h_k : FullHdr} {ext : List (BitVec 64)}
    {vs vs_k : ArrVals} {tmp_t : List (BitVec 32)} {R : Mem 64 → Prop}
    {ucnt_f k : BitVec 64} {m_k : Mem 64} {Jlp : Cont [i64]}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hucnt_lt : ucnt_f.toNat < h.cur_vars.toNat)
    (hucnt1_to : (ucnt_f + 1).toNat = ucnt_f.toNat + 1)
    (hk_lt : k.toNat < (ucnt_f + 1).toNat)
    (hm6 : M6Geom hp ext)
    (htmp_t : ∀ j < (ucnt_f + 1).toNat,
      (tmp_t[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(tmp_t[j]?.getD 0#32).toNat]))
    (hinv_k : FlAssignInv false F0 F_cur hp h h_k ext vs vs_k tmp_t)
    (hm_k : (FlFocusMem hp h h_k ext vs_k ⋆ F hp h_k ⋆ R) m_k)
    (hJlp : ∀ h_n vs_n m_n,
      FlAssignInv false F0 F_cur hp h h_n ext vs vs_n tmp_t →
      (FailedLitMem hp h_n ext vs_n ⋆ F hp h_n ⋆ R) m_n → Jlp (k + 1, ()) m_n)
    (hQ : ∀ r h' ext' vs' m',
      FailedLitPostRel ExtRel F0 F_cur hp h h' ext ext' vs vs' r →
      (FailedLitMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (flPostAssignStepExpr hp h.values h.tmp_lits k Jlp) m_k := by
  unfold dimacsBound at hmv_lt
  have hmv_k : h_k.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hinv_k.cfg
  have hk_tmp : k.toNat < vs_k.tmp_lits.length := by rw [hinv_k.len.tmp_lits_len, hmv_k]; omega
  have hk_mod4 : (k * 4#64).toNat % 4 = 0 := fl_bv64_mul4_mod4 (by omega)
  have hk_div4 : (k * 4#64).toNat / 4 = k.toNat := bv64_mul4_div4_mul (by omega)
  let u := vs_k.tmp_lits[k.toNat]'hk_tmp
  have hu_eq : u.toNat = (tmp_t[k.toNat]?.getD 0#32).toNat := by
    have hk_t : k.toNat < tmp_t.length := by rw [← hinv_k.tmp]; exact hk_tmp
    rw [List.getElem?_eq_getElem hk_t, Option.getD_some]
    exact congrArg BitVec.toNat (fl_list_getElem_congr hinv_k.tmp hk_tmp hk_t rfl)
  have hu_prop := htmp_t k.toNat hk_lt
  have hu_lt : u.toNat < 2 * h_k.cur_vars.toNat := by rw [hu_eq, hinv_k.cv]; exact hu_prop.1
  have hu_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [u.toNat]) := hu_eq ▸ hu_prop.2
  have hu_val : (u.setWidth 64).toNat < vs_k.values.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := u.isLt; omega), hinv_k.len.values_len]
    have := hinv_k.len.cur_vars_le; omega
  have hu_val' : u.toNat < vs_k.values.length := by
    rw [hinv_k.len.values_len]; have := hinv_k.len.cur_vars_le; omega
  have hu_z64 : (u.setWidth 64).toNat = u.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := u.isLt; omega)]
  have hm_k_f : (FailedLitMem hp h_k ext vs_k ⋆ F hp h_k ⋆ R) m_k := by
    rw [← flFocusMem_eq_failedLitMem hinv_k.cfg]; exact hm_k
  have hu_get : vs_k.tmp_lits[(k * 4#64).toNat / 4]'(by rw [hk_div4]; exact hk_tmp) = u := by
    simp only [hk_div4, u]
  dsimp only [flPostAssignStepExpr, FlFocusMem] at hm_k ⊢
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hslt : BitVec.slt ((vs_k.values[u.toNat]'hu_val').signExtend 32) 0#32 = true := by
          have h1 : BitVec.slt
              ((vs_k.values[((vs_k.tmp_lits[(k * 4#64).toNat / 4]'(by
                rw [hk_div4]; exact hk_tmp)).setWidth 64).toNat]'(by
                rw [hu_get, hu_z64]; exact hu_val')).signExtend 32)
              0#32 = true := by assumption
          simpa only [hu_get, hu_z64] using h1
        have hu_ff : vs_k.values[u.toNat]?.getD 0#8 = 0xFF#8 := by
          have hdom := hinv_k.sp.vals_domain u.toNat hu_lt
          rw [List.getElem?_eq_getElem hu_val', Option.getD_some] at hdom ⊢
          exact bv8_eqff_of_slt0 hdom hslt
        have hu_opp_true := (hinv_k.sp.vals_neg_iff u.toNat hu_lt).mp hu_ff
        have hu_opp_lt : u.toNat ^^^ 1 < 2 * h_k.cur_vars.toNat := by
          have := fl_xor1_div2 u.toNat; omega
        have hu_opp_lvl0 : (vs_k.level[(u.toNat ^^^ 1) / 2]?.getD 0#32).toNat = 0 := by
          have hle := hinv_k.sp.vals_lvl_le _ hu_opp_lt hu_opp_true
          rw [hinv_k.cl0] at hle; exact Nat.le_zero.mp hle
        have hnu_ent := hinv_k.sp.vals_level0_sound _ hu_opp_lt hu_opp_true hu_opp_lvl0
        have hunsat : F0.Unsat := fl_unsat_of_unit_pair hinv_k.sp.ext_sound.2 hu_ent hnu_ent
        clear hm_k
        refine wp_call_of_spec _ _ (hReset _ _ _ _ ⟨h_k, ext, vs_k, R, hm6, hinv_k.len, hm_k_f, ?_⟩)
        intro mrk_c m_c; dsimp only; intro hml_c _ hcov_c hm_c
        let h_c := h_k.set_min_clr_len 0#64
        let vs_c : ArrVals := { vs_k with mark := mrk_c }
        have hinv_c : FlAssignInv true F0 F_cur hp h h_c ext vs vs_c vs_k.tmp_lits :=
          fl_assignInv_of_reset hinv_k hml_c (hcov_c hinv_k.marks)
        refine wp_join_group (ts := [])
          (fun () m_r => ∃ h_r, FlAssignInv true F0 F_cur hp h h_r ext vs vs_c vs_c.tmp_lits ∧
            (FailedLitMem hp h_r ext vs_c ⋆ F hp h_r ⋆ R) m_r)
          (fun _ ⟨⟩ m_r ⟨h_r, hinv_r, hm_r⟩ => by
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hQ 20#64 h_r ext vs_c m_r
                  { cfg_eq := hinv_r.cfg, m6 := hm6, ext_w2a := hExtRefl ext, lengths := hinv_r.len
                    ret_cases := Or.inr (Or.inr rfl), cur_vars_eq := hinv_r.cv
                    arena_len_eq := hinv_r.al, wlen_eq := hinv_r.wl, fuel_eq := hinv_r.fu
                    probing_eq := hinv_r.pb, dense_mode_eq := hinv_r.dm, oom_eq := hinv_r.om
                    extend_len_eq := hinv_r.ex, first_reducible_eq := hinv_r.fr
                    arena_eq := hinv_r.ar, frame_dec_eq := hinv_r.fd
                    mrk_zero := hinv_r.marks
                    cur_level_le := by rw [hinv_r.cl0]; exact Nat.zero_le _
                    on_20 := fun _ => ⟨hunsat, hinv_r.sp.toFailedLitOtfsCoreInvW⟩
                    on_0 := (fun h => by cases h), on_1 := (fun h => by cases h) } hm_r)
          (fun _ _ => by
            have hm_c_foc : (FlFocusMem hp h h_c ext vs_c ⋆ F hp h_c ⋆ R) m_c := by
              rw [flFocusMem_eq_failedLitMem hinv_c.cfg]; exact hm_c
            dsimp only [FlFocusMem] at hm_c_foc
            clear hm_c
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i m_ec hm_ec
                  let h_ec := h_c.set_conflicts (h_c.conflicts + 1)
                  have hfr_ec := (fl_hdr_set_stats_frame h_c (h_c.conflicts + 1)).1
                  have hlen_ec := (fl_lengths_set_stats hinv_c.len (h_c.conflicts + 1)).1
                  have hinv_ec := fl_assignInv_of_void hinv_c hfr_ec hlen_ec
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  have hF_ec : F hp h_c = F hp h_ec :=
                    hF hp h_c h_ec hfr_ec.cfg (congrArg CoreHdrExceptMcl.cur_vars hfr_ec.core)
                      (congrArg CoreHdrExceptMcl.wlen hfr_ec.core)
                  have hm_ec' : (FailedLitMem hp h_ec ext vs_c ⋆ F hp h_ec ⋆ R) m_ec := by
                    rw [← flFocusMem_eq_failedLitMem hinv_ec.cfg, ← hF_ec]
                    dsimp only [FlFocusMem, h_ec]; framecalc
                  exact ⟨h_ec, hinv_ec, hm_ec'⟩
              · ftactic =>
                  have hm_c' : (FailedLitMem hp h_c ext vs_c ⋆ F hp h_c ⋆ R) m_c := by
                    rw [← flFocusMem_eq_failedLitMem hinv_c.cfg]; exact hm_c_foc
                  exact ⟨h_c, { hinv_c with tmp := rfl }, hm_c'⟩)
    · ftactic =>
        refine wp_join_group (ts := [])
          (fun () m_n => ∃ h_n vs_n, FlAssignInv false F0 F_cur hp h h_n ext vs vs_n tmp_t ∧
            (FailedLitMem hp h_n ext vs_n ⋆ F hp h_n ⋆ R) m_n)
          (fun _ ⟨⟩ m_n ⟨h_n, vs_n, hinv_n, hm_n⟩ => by
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic => exact hJlp h_n vs_n m_n hinv_n hm_n)
          (fun _ _ => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have heq0 : (vs_k.values[u.toNat]'hu_val').signExtend 32 = 0#32 := by
                    have h1 : (vs_k.values[((vs_k.tmp_lits[(k * 4#64).toNat / 4]'(by
                        rw [hk_div4]; exact hk_tmp)).setWidth 64).toNat]'(by
                        rw [hu_get, hu_z64]; exact hu_val')).signExtend 32 = 0#32 := by assumption
                    simpa only [hu_get, hu_z64] using h1
                  have hu_z : vs_k.values[u.toNat]?.getD 0#8 = 0#8 := by
                    rw [List.getElem?_eq_getElem hu_val', Option.getD_some]
                    exact (bv8_sext32_eq0_iff_all _).mp heq0
                  have hte_lt : h_k.trail_end.toNat < h_k.max_vars.toNat := by
                    have := failedLitOtfs_trail_end_lt_of_unassigned
                      hinv_k.sp.toFailedLitOtfsCoreInvW hu_lt hu_z
                    have := hinv_k.len.cur_vars_le; omega
                  clear hm_k
                  refine wp_call_of_spec _ _ (hAssign _ _ _ _
                    ⟨h_k, ext, vs_k, R, hm6, hinv_k.len, rfl,
                     by rw [hu_get]; exact Nat.div_lt_of_lt_mul hu_lt,
                     hte_lt, by rw [hu_get]; exact hu_z, hm_k_f, ?_⟩)
                  intro flags' qp' qn' hp' ps' phases' unass' unfl' qsi' qss' qf' ql' hl' m_n
                    hfll' hphl' hqpl' hqnl' hhpl' hpsl'
                  dsimp only; intro hm_n
                  simp only [hu_get] at hm_n
                  let h_n : FullHdr :=
                    { h_k with trail_end := h_k.trail_end + 1#64, unassigned := unass',
                               unflushed := unfl', q_search_idx := qsi', q_search_stamp := qss',
                               q_first := qf', q_last := ql', heap_len := hl' }
                  let vs_n : ArrVals :=
                    { vs_k with
                      values := (vs_k.values.set u.toNat 1#8).set (u.toNat ^^^ 1) 0xFF#8
                      flags := flags', level := vs_k.level.set (u.toNat / 2) 0#32
                      reason := vs_k.reason.set (u.toNat / 2) 0xFFFFFFFF#32
                      trail := vs_k.trail.set h_k.trail_end.toNat u
                      trail_pos := vs_k.trail_pos.set (u.toNat / 2) (h_k.trail_end.setWidth 32)
                      phases := phases', q_prev := qp', q_next := qn', heap := hp', pos := ps' }
                  have ⟨hlen_n, hsp_n⟩ :=
                    fl_assign0_deact_preserves_failedLitSparse hinv_k.len hinv_k.sp hinv_k.cl0
                      hu_lt hu_z hu_ent hfll' hphl' hqpl' hqnl' hhpl' hpsl'
                      (unass' := unass') (unfl' := unfl') (qsi' := qsi') (qss' := qss')
                      (qf' := qf') (ql' := ql') (hl' := hl')
                  sym =>
                    fsteps_nogrp
                    ftactic => exact ⟨h_n, vs_n, { hinv_k with len := hlen_n, sp := hsp_n }, hm_n⟩
              · ftactic => exact ⟨h_k, vs_k, hinv_k, hm_k_f⟩)

private theorem fl_post_exit_wp {Γ Q X}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hExtRefl : ∀ e, ExtRel e e)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    (hReset : ∀ a m Q X, flResetSpecWith F a m Q X →
      Γ "kissat_reset_analyzed" [i64] [] a m Q X)
    (hBump : ∀ a m Q X, flBumpSpecWith F ExtRel a m Q X →
      Γ "kissat_bump_analyzed" [i64, .bool] [] a m Q X)
    (hTick : ∀ a m Q X, flHdrVoidSpecWith F [] a m Q X →
      Γ "kissat_tick_reluctant" [i64] [] a m Q X)
    (hEma : ∀ a m Q X, flHdrVoidSpecWith F [i64] a m Q X →
      Γ "kissat_update_smooth" [i64, i64] [] a m Q X)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h h_k : FullHdr} {ext : List (BitVec 64)}
    {vs vs_k : ArrVals} {tmp_t : List (BitVec 32)} {R : Mem 64 → Prop} {m_k : Mem 64}
    (hcl1 : h.cur_level.toNat = 1) (hm6 : M6Geom hp ext)
    (hinv_k : FlAssignInv false F0 F_cur hp h h_k ext vs vs_k tmp_t)
    (hm_k : (FlFocusMem hp h h_k ext vs_k ⋆ F hp h_k ⋆ R) m_k)
    (hQ : ∀ r h' ext' vs' m',
      FailedLitPostRel ExtRel F0 F_cur hp h h' ext ext' vs vs' r →
      (FailedLitMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (flPostExitExpr hp) m_k := by
  dsimp only [flPostExitExpr]
  refine wp_join_group (ts := [])
    (fun () m_c => ∃ h_c ext_b vs_c, M6Geom hp ext_b ∧ ExtRel ext ext_b ∧
      FlAssignInv true F0 F_cur hp h h_c ext_b vs vs_c vs_c.tmp_lits ∧
      (FailedLitMem hp h_c ext_b vs_c ⋆ F hp h_c ⋆ R) m_c)
    (fun _ ⟨⟩ m_c ⟨h_c, ext_b, vs_c, hm6_b, hw2a_b, hinv_c, hm_c⟩ => by
      rw [Blocks.get_here]
      refine wp_join_group (ts := [])
        (fun () m_e => ∃ h_e vs_e, FlAssignInv true F0 F_cur hp h h_e ext_b vs vs_e vs_e.tmp_lits ∧
          (FailedLitMem hp h_e ext_b vs_e ⋆ F hp h_e ⋆ R) m_e)
        (fun _ ⟨⟩ m_e ⟨h_e, vs_e, hinv_e, hm_e⟩ => by
          rw [Blocks.get_here]
          rw [← flFocusMem_eq_failedLitMem hinv_e.cfg] at hm_e
          dsimp only [FlFocusMem] at hm_e
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m_fin hm_fin
              let h_1 := h_e.set_learned_lits (h_e.learned_lits + 1)
              let h_fin := h_1.set_iterating 1
              have hfr1 := (fl_hdr_set_stats_frame h_e (h_e.learned_lits + 1)).2.1
              have hfr2 := (fl_hdr_set_stats_frame h_1 1).2.2
              have hfr := RestoreBumpHdrFrame.trans hfr1 hfr2
              have hlen1 := (fl_lengths_set_stats hinv_e.len (h_e.learned_lits + 1)).2.1
              have hlen_fin := (fl_lengths_set_stats hlen1 1).2.2
              have hinv_fin := fl_assignInv_of_void hinv_e hfr hlen_fin
                rfl rfl rfl rfl rfl rfl rfl rfl rfl
              have hF_fin : F hp h_e = F hp h_fin :=
                hF hp h_e h_fin hfr.cfg (congrArg CoreHdrExceptMcl.cur_vars hfr.core)
                  (congrArg CoreHdrExceptMcl.wlen hfr.core)
              have hm_fin' : (FailedLitMem hp h_fin ext_b vs_e ⋆ F hp h_fin ⋆ R) m_fin := by
                rw [← flFocusMem_eq_failedLitMem hinv_fin.cfg, ← hF_fin]
                dsimp only [FlFocusMem, h_fin, h_1]; framecalc
              refine hQ 1#64 h_fin ext_b vs_e m_fin
                { cfg_eq := hinv_fin.cfg, m6 := hm6_b, ext_w2a := hw2a_b, lengths := hinv_fin.len
                  ret_cases := Or.inr (Or.inl rfl), cur_vars_eq := hinv_fin.cv
                  arena_len_eq := hinv_fin.al, wlen_eq := hinv_fin.wl, fuel_eq := hinv_fin.fu
                  probing_eq := hinv_fin.pb, dense_mode_eq := hinv_fin.dm, oom_eq := hinv_fin.om,
                  extend_len_eq := hinv_fin.ex, first_reducible_eq := hinv_fin.fr
                  arena_eq := hinv_fin.ar, frame_dec_eq := hinv_fin.fd, mrk_zero := hinv_fin.marks
                  cur_level_le := hinv_fin.cl0.symm ▸ Nat.zero_le _
                  on_20 := (fun h => by cases h), on_0 := (fun h => by cases h)
                  on_1 := fun _ => ⟨hinv_fin.sp, by
                    rw [hinv_fin.cl0]; change 0 < h.cur_level.toNat; omega⟩ } hm_fin')
        (fun _ _ => by
          rw [← flFocusMem_eq_failedLitMem hinv_c.cfg] at hm_c
          dsimp only [FlFocusMem] at hm_c
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hm_c_f : (FailedLitMem hp h_c ext_b vs_c ⋆ F hp h_c ⋆ R) m_c := by
                  rw [← flFocusMem_eq_failedLitMem hinv_c.cfg]; exact hm_c
                clear hm_c
                refine wp_call_of_spec _ _ (hTick _ _ _ _
                  ⟨h_c, ext_b, vs_c, R, hm6_b, hinv_c.len, hm_c_f, ?_⟩)
                intro h_t1 vs_t1 m_t1 hfr_t1 _ hlen_t1 hv1 hm1 hl1 hr1 htr1 htp1 hft1 hfd1 har1
                  hm_t1
                have hinv_t1 := fl_assignInv_of_void hinv_c hfr_t1 hlen_t1
                  hv1 hm1 hl1 hr1 htr1 htp1 hft1 hfd1 har1
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_of_spec _ _ (hEma _ _ _ _
                      ⟨h_t1, ext_b, vs_t1, R, hm6_b, hinv_t1.len, hm_t1, ?_⟩)
                    intro h_e1 vs_e1 m_e1 hfr_e1 _ hlen_e1 hv2 hm2 hl2 hr2 htr2 htp2 hft2 hfd2 har2
                      hm_e1
                    have hinv_e1 := fl_assignInv_of_void hinv_t1 hfr_e1 hlen_e1
                      hv2 hm2 hl2 hr2 htr2 htp2 hft2 hfd2 har2
                    change (FailedLitMem hp h_e1 ext_b vs_e1 ⋆ F hp h_e1 ⋆ R) m_e1 at hm_e1
                    rw [← flFocusMem_eq_failedLitMem hinv_e1.cfg] at hm_e1
                    dsimp only [FlFocusMem] at hm_e1
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i m_ec hm_ec
                        let h_ec := h_e1.set_conflicts (h_e1.conflicts + 1)
                        have hfr_ec := (fl_hdr_set_stats_frame h_e1 (h_e1.conflicts + 1)).1
                        have hlen_ec := (fl_lengths_set_stats hinv_e1.len (h_e1.conflicts + 1)).1
                        have hinv_ec := fl_assignInv_of_void hinv_e1 hfr_ec hlen_ec
                          rfl rfl rfl rfl rfl rfl rfl rfl rfl
                        have hF_ec : F hp h_e1 = F hp h_ec :=
                          hF hp h_e1 h_ec hfr_ec.cfg
                            (congrArg CoreHdrExceptMcl.cur_vars hfr_ec.core)
                            (congrArg CoreHdrExceptMcl.wlen hfr_ec.core)
                        have hm_ec' : (FailedLitMem hp h_ec ext_b vs_e1 ⋆ F hp h_ec ⋆ R) m_ec := by
                          rw [← flFocusMem_eq_failedLitMem hinv_ec.cfg, ← hF_ec]
                          dsimp only [FlFocusMem, h_ec]; framecalc
                        exact ⟨h_ec, vs_e1, hinv_ec, hm_ec'⟩
            · ftactic =>
                have hm_c_f : (FailedLitMem hp h_c ext_b vs_c ⋆ F hp h_c ⋆ R) m_c := by
                  rw [← flFocusMem_eq_failedLitMem hinv_c.cfg]; exact hm_c
                exact ⟨h_c, vs_c, { hinv_c with tmp := rfl }, hm_c_f⟩))
    (fun _ _ => by
      dsimp only [FlFocusMem] at hm_k
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hm_k_f : (FailedLitMem hp h_k ext vs_k ⋆ F hp h_k ⋆ R) m_k := by
              rw [← flFocusMem_eq_failedLitMem hinv_k.cfg]; exact hm_k
            clear hm_k
            refine wp_call_of_spec _ _ (hBump _ _ _ _ ⟨h_k, ext, vs_k, R, hm6, hinv_k.len,
              ⟨hinv_k.marks.1, fun j hj => (hinv_k.marks.2.2.1 j hj).1⟩, hm_k_f, ?_⟩)
            intro h_b ext_b vs_b m_b hbp hlen_b htrl_b htp_b hft_b hfd_b hm_b
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_call_of_spec _ _ (hReset _ _ _ _
                  ⟨h_b, ext_b, vs_b, R, hbp.m6, hlen_b, hm_b, ?_⟩)
                intro mrk_c m_c; dsimp only; intro hml_c _ hcov_c hm_c
                have hcov_b : AnaMarksCov h_b vs_b.mark vs_b.work_stk1 :=
                  hbp.cov_pres hinv_k.marks
                have hmz_c : MrkZero h_b mrk_c := hcov_c hcov_b
                have hinv_c := fl_assignInv_of_bump_reset hinv_k hbp hlen_b
                  htrl_b htp_b hft_b hfd_b hml_c hmz_c
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact ⟨h_b.set_min_clr_len 0#64, ext_b, { vs_b with mark := mrk_c },
                      hbp.m6, hbp.ext_w2a, hinv_c, hm_c⟩
        · ftactic =>
            have hmcl0 : h_k.min_clr_len = 0#64 := by
              have hle : ¬ (0#64 : BitVec 64) < h_k.min_clr_len := by assumption
              bv_omega
            have hmz : MrkZero h_k vs_k.mark := mrkZero_of_anaMarksCov_zero hinv_k.marks hmcl0
            have hm_k_f : (FailedLitMem hp h_k ext vs_k ⋆ F hp h_k ⋆ R) m_k := by
              rw [← flFocusMem_eq_failedLitMem hinv_k.cfg]; exact hm_k
            exact ⟨h_k, ext, vs_k, hm6, hExtRefl ext,
              { hinv_k with marks := hmz, tmp := rfl }, hm_k_f⟩)

public theorem fl_post_loop_wp {Γ Q X}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {P_w : List (List Nat) → FullHdr → List (BitVec 32) → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hExtRefl : ∀ e, ExtRel e e)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → h2.wlen = h1.wlen →
      F hp h1 = F hp h2)
    (hPw_hdr : ∀ F_cur h1 h2 ar, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars →
      h2.arena_len = h1.arena_len → h2.wlen = h1.wlen → h2.oom = h1.oom →
      P_w F_cur h1 ar → P_w F_cur h2 ar)
    (hReset : ∀ a m Q X, flResetSpecWith F a m Q X →
      Γ "kissat_reset_analyzed" [i64] [] a m Q X)
    (hBump : ∀ a m Q X, flBumpSpecWith F ExtRel a m Q X →
      Γ "kissat_bump_analyzed" [i64, .bool] [] a m Q X)
    (hBt : ∀ a m Q X, flBacktrack0SpecWith F P_w a m Q X →
      Γ "kissat_backtrack_without_updating_phases" [i64, i64] [] a m Q X)
    (hAssign : ∀ a m Q X, flAssign0SpecWith F a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hTick : ∀ a m Q X, flHdrVoidSpecWith F [] a m Q X →
      Γ "kissat_tick_reluctant" [i64] [] a m Q X)
    (hEma : ∀ a m Q X, flHdrVoidSpecWith F [i64] a m Q X →
      Γ "kissat_update_smooth" [i64, i64] [] a m Q X)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {nf : BitVec 32}
    (hpre : FailedLitPre F0 F_cur cut hp h ext vs) (hPw : P_w F_cur h vs.arena)
    (hcl1 : h.cur_level.toNat = 1)
    (hnf_lt : nf.toNat < 2 * h.cur_vars.toNat)
    (hnf_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [nf.toNat]))
    (hQ : ∀ r h' ext' vs' m',
      FailedLitPostRel ExtRel F0 F_cur hp h h' ext ext' vs vs' r →
      (FailedLitMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    {unres_f ucnt_f t_f : BitVec 64} {done_f err_f : Bool} {unit_f : BitVec 32}
    {h_f : FullHdr} {vs_f : ArrVals} {m_f : Mem 64}
    (hok_f : FailedStateOk h h_f vs vs_f cut)
    (_hucnt_le : ucnt_f.toNat ≤ h.cur_vars.toNat)
    (htmp_f : ∀ k < ucnt_f.toNat, (vs_f.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs_f.tmp_lits[k]?.getD 0#32).toNat]))
    (hm_f : (FlFocusMem hp h h_f ext vs_f ⋆ F hp h_f ⋆ R) m_f) :
    wp Γ Q X ((flPostLoopBlock hp h.values h.tmp_lits h.cur_vars nf).get
      Member.here (unres_f, ucnt_f, done_f, t_f, unit_f, err_f, ())) m_f := by
  have hmv_lt := hpre.lengths.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := hpre.lengths.cur_vars_le
  have hcfg_f : h.CfgEq h_f := by rw [hok_f.hdr]; rfl
  have hmv_f : h_f.max_vars = h.max_vars := by rw [hok_f.hdr]; rfl
  have hret0 : ∀ (m0 : Mem 64), (FlFocusMem hp h h_f ext vs_f ⋆ F hp h_f ⋆ R) m0 →
      wp Γ Q X (Expr.call (as := [i64]) (bs := []) "kissat_reset_analyzed" (Arg.var hp, ())
        fun _ => Expr.ret (Arg.imm 0, ())) m0 := fun m0 hm0 => by
    rw [flFocusMem_eq_failedLitMem hcfg_f] at hm0
    refine wp_call_of_spec _ _ (hReset _ _ _ _ ⟨h_f, ext, vs_f, R, hpre.m6, hok_f.len, hm0, ?_⟩)
    intro mrk' m_c; dsimp only; intro hml' _ hcov_c hm_c
    sym =>
      fsteps_nogrp
      ftactic =>
        have hmz' : MrkZero h mrk' := fun v hv => hcov_c hok_f.cov v (hmv_f.symm ▸ hv)
        have hok_c := fl_stateOk_clear hok_f (hmv_f ▸ hml') hmz'
        have hhdr_c := hok_c.hdr
        have hvals_c := hok_c.vals
        refine hQ 0#64 (h_f.set_min_clr_len 0#64) ext { vs_f with mark := mrk' } m_c
          { cfg_eq := by rw [hhdr_c]; rfl
            m6 := hpre.m6
            ext_w2a := hExtRefl ext
            lengths := hok_c.len
            ret_cases := Or.inl rfl
            cur_vars_eq := by rw [hhdr_c]; rfl
            arena_len_eq := by rw [hhdr_c]; rfl
            wlen_eq := by rw [hhdr_c]; rfl
            fuel_eq := by rw [hhdr_c]; rfl
            probing_eq := by rw [hhdr_c]; rfl
            dense_mode_eq := by rw [hhdr_c]; rfl
            oom_eq := by rw [hhdr_c]; rfl
            extend_len_eq := by rw [hhdr_c]; rfl
            first_reducible_eq := by rw [hhdr_c]; rfl
            arena_eq := by rw [hvals_c]
            frame_dec_eq := by rw [hvals_c]
            mrk_zero := hcov_c hok_f.cov
            cur_level_le := by rw [hhdr_c]; exact Nat.le_refl _
            on_20 := fun h => by cases h
            on_0 := fun _ => fl_otfsCoreInvW_of_ok hpre.core hok_c
            on_1 := fun h => by cases h } hm_c
  dsimp only [flPostLoopBlock]; rw [Blocks.get_here]
  sym =>
    fsteps_nogrp
    · ftactic => exact hret0 m_f hm_f
    · ftactic => exact hret0 m_f hm_f
    · ftactic =>
        have hucnt_lt : ucnt_f.toNat < h.cur_vars.toNat := by
          have : ¬ h.cur_vars ≤ ucnt_f := by assumption
          bv_omega
        have hucnt_tmp : ucnt_f.toNat < vs_f.tmp_lits.length := by
          rw [hok_f.len.tmp_lits_len, hmv_f]; omega
        have hucnt_mod4 : (ucnt_f * 4#64).toNat % 4 = 0 := fl_bv64_mul4_mod4 (by omega)
        have hucnt_idx : ucnt_f.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = ucnt_f.toNat :=
          idx_mul4_div4 (by omega)
        have hucnt1_to : (ucnt_f + 1).toNat = ucnt_f.toNat + 1 := bv64_add1_toNat_lt hucnt_lt
        dsimp only [FlFocusMem] at hm_f
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i pk_t hpt _ _ m_t hm_t
            let h_t : FullHdr := h_f.set_tmp_len (ucnt_f + 1)
            let vs_t : ArrVals := { vs_f with tmp_lits := vs_f.tmp_lits.set ucnt_f.toNat nf }
            have hok_t : FailedStateOk h h_t vs vs_t cut :=
              fl_stateOk_set_tmp_len hok_f
                (by rw [List.length_set, hok_f.len.tmp_lits_len, hmv_f]) (by omega)
            have hcfg_t : h.CfgEq h_t := by rw [hok_t.hdr]; rfl
            have hcl_t : h_t.cur_level = h.cur_level := by rw [hok_t.hdr]; rfl
            have hcv_t : h_t.cur_vars = h.cur_vars := by rw [hok_t.hdr]; rfl
            have hal_t : h_t.arena_len = h.arena_len := by rw [hok_t.hdr]; rfl
            have hwl_t : h_t.wlen = h.wlen := by rw [hok_t.hdr]; rfl
            have hoom_t : h_t.oom = h.oom := by rw [hok_t.hdr]; rfl
            have har_t : vs_t.arena = vs.arena := by rw [hok_t.vals]
            have hfd_t : vs_t.frame_dec = vs.frame_dec := by rw [hok_t.vals]
            have htmp_t : ∀ k < (ucnt_f + 1).toNat,
                (vs_t.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
                (cnfOfClauses F_cur).EntailsClause
                  (cnfClause [(vs_t.tmp_lits[k]?.getD 0#32).toNat]) := fun k hk => by
              rw [hucnt1_to] at hk
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
              · dsimp only [vs_t]; rw [List.getElem?_set_ne (by omega)]; exact htmp_f k hlt
              · dsimp only [vs_t]; rw [List.getElem?_set_self hucnt_tmp, Option.getD_some]
                exact ⟨hnf_lt, hnf_ent⟩
            have hF_ft : F hp h_f = F hp h_t := hF hp h_f h_t rfl rfl rfl
            have hm_t' : (FailedLitMem hp h_t ext vs_t ⋆ F hp h_t ⋆ R) m_t := by
              rw [← flFocusMem_eq_failedLitMem hcfg_t, ← hF_ft]
              dsimp only [FlFocusMem, vs_t, h_t]
              rw [flRest_set_tmp]; rw [hpt] at hm_t; framecalc
            clear hm_f hm_t
            refine wp_call_of_spec _ _ (hBt _ _ _ _ ⟨F0, F_cur, h_t, ext, vs_t, R, hpre.m6,
              hok_t.len, fl_otfsCoreInvW_of_ok hpre.core hok_t,
              fun L h1 hL => by rw [hfd_t, hcv_t]; exact hpre.frame_dec_ok L h1 (hcl_t ▸ hL),
              by rw [har_t]; exact hPw_hdr F_cur h _ vs.arena hcfg_t hcv_t hal_t hwl_t hoom_t hPw,
              by rw [hcl_t]; omega, rfl, hm_t', ?_⟩)
            intro h_bt vs_bt m_bt hbt hm_bt
            have hinv_bt := fl_assignInv_of_bt (hp := hp) (ext := ext) hok_t hbt
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_loop_inv (ts := [i64])
                  (fun (k, ()) m_k => ∃ h_k vs_k, k.toNat ≤ (ucnt_f + 1).toNat ∧
                    FlAssignInv false F0 F_cur hp h h_k ext vs vs_k vs_t.tmp_lits ∧
                    (FailedLitMem hp h_k ext vs_k ⋆ F hp h_k ⋆ R) m_k)
                  (fun (k, ()) _ => (ucnt_f + 1).toNat - k.toNat)
                  (by
                    intro _ _
                    sym =>
                      fsteps_nogrp
                      ftactic => exact ⟨h_bt, vs_bt, Nat.zero_le _, hinv_bt, hm_bt⟩)
                  (by
                    rintro _ ⟨k, ⟨⟩⟩ m_k ⟨h_k, vs_k, hk_le, hinv_k, hm_k⟩ ih_k
                    rw [Blocks.get_here]
                    rw [← flFocusMem_eq_failedLitMem hinv_k.cfg] at hm_k
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hk_lt : k.toNat < (ucnt_f + 1).toNat := by assumption
                          have hk1 : (k + 1).toNat = k.toNat + 1 :=
                            bv64_add1_toNat_lt (by omega)
                          exact fl_post_assign_step_wp hExtRefl hF hReset hAssign
                            hpre.lengths.max_vars_lt hcv_le hucnt_lt hucnt1_to hk_lt hpre.m6
                            htmp_t hinv_k hm_k
                            (fun h_n vs_n m_n hinv_n hm_n =>
                              ih_k (k + 1, ()) m_n (by dsimp only; omega)
                                ⟨h_n, vs_n, by omega, hinv_n, hm_n⟩)
                            hQ
                      · ftactic =>
                          exact fl_post_exit_wp hExtRefl hF hReset hBump hTick hEma hcl1 hpre.m6
                            hinv_k hm_k hQ)

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
