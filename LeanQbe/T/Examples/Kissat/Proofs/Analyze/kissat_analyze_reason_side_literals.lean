/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze_reason_side_literals
public import LeanQbe.T.Examples.Kissat.Src.Analyze
public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_analyze_reason_side_literals`
(`Proofs.Analyze.kissat_analyze_reason_side_literals`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Src.Analyze
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure Header-Frame & Mark-Coverage Helpers -/

private theorem analyzeReasonsHdr_idem (h : FullHdr) (m1 t1 m2 t2 : BitVec 64) :
    analyzeReasonsHdr (analyzeReasonsHdr h m1 t1) m2 t2 = analyzeReasonsHdr h m2 t2 := by
  cases h; rfl

private theorem set_mcl_eq_analyzeReasonsHdr (h : FullHdr) (w : BitVec 64) :
    h.set_min_clr_len w = analyzeReasonsHdr h w h.search_ticks := by
  cases h; rfl

private theorem analyzeReasonsHdr_set_mcl (h : FullHdr) (m t m' : BitVec 64) :
    (analyzeReasonsHdr h m t).set_min_clr_len m' = analyzeReasonsHdr h m' t := by
  cases h; rfl

private theorem analyzeReasonsHdr_set_ticks (h : FullHdr) (m t t' : BitVec 64) :
    (analyzeReasonsHdr h m t).set_search_ticks t' = analyzeReasonsHdr h m t' := by
  cases h; rfl

private theorem reasonsOutHdrRel_frame {exactHdr : Bool} {h h' : FullHdr} {mcl' : BitVec 64}
    (hr : reasonsOutHdrRel exactHdr h h' mcl') : RestoreBumpHdrFrame h h' := by
  cases exactHdr
  · exact hr.1
  · rcases hr with ⟨t', rfl⟩; exact ⟨rfl, rfl, rfl⟩

private theorem reasonsOutHdrRel_mcl {exactHdr : Bool} {h h' : FullHdr} {mcl' : BitVec 64}
    (hr : reasonsOutHdrRel exactHdr h h' mcl') : h'.min_clr_len = mcl' := by
  cases exactHdr
  · exact hr.2
  · rcases hr with ⟨t', rfl⟩; rfl

private theorem reasonsOutHdrRel_of_set_mcl (exactHdr : Bool) (h : FullHdr) (w : BitVec 64) :
    reasonsOutHdrRel exactHdr h (h.set_min_clr_len w) w := by
  cases exactHdr
  · exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  · exact ⟨h.search_ticks, set_mcl_eq_analyzeReasonsHdr h w⟩

private theorem reasonsOutHdrRel_trans_call {exactHdr : Bool} {h h1 h2 : FullHdr} {m1 : BitVec 64}
    (h01 : reasonsOutHdrRel exactHdr h h1 m1) (h12 : reasonsCallHdrRel exactHdr h1 h2) :
    reasonsOutHdrRel exactHdr h h2 m1 := by
  cases exactHdr
  · exact ⟨RestoreBumpHdrFrame.trans h01.1 h12.1, h12.2.trans h01.2⟩
  · subst h12; exact h01

private theorem reasonsOutHdrRel_upd {exactHdr : Bool} {h h1 : FullHdr} {m1 m2 t2 : BitVec 64}
    (h01 : reasonsOutHdrRel exactHdr h h1 m1) :
    reasonsOutHdrRel exactHdr h (analyzeReasonsHdr h1 m2 t2) m2 := by
  cases exactHdr
  · exact ⟨RestoreBumpHdrFrame.trans h01.1 ⟨rfl, rfl, rfl⟩, rfl⟩
  · rcases h01 with ⟨t1, rfl⟩; exact ⟨t2, analyzeReasonsHdr_idem h m1 t1 m2 t2⟩

private structure ReasonsHdrEq (h1 h2 : FullHdr) : Prop where
  mark : h2.mark = h1.mark
  level : h2.level = h1.level
  reason : h2.reason = h1.reason
  tmp_lits : h2.tmp_lits = h1.tmp_lits
  arena : h2.arena = h1.arena
  work_stk1 : h2.work_stk1 = h1.work_stk1
  max_vars : h2.max_vars = h1.max_vars
  cur_vars : h2.cur_vars = h1.cur_vars
  arena_len : h2.arena_len = h1.arena_len
  tmp_len : h2.tmp_len = h1.tmp_len

private theorem reasons_hdr_ptrs_eq {h1 h2 : FullHdr} (hfr : RestoreBumpHdrFrame h1 h2) :
    ReasonsHdrEq h1 h2 :=
  ⟨congrArg FullHdrCfg.mark hfr.cfg, congrArg FullHdrCfg.level hfr.cfg,
   congrArg FullHdrCfg.reason hfr.cfg, congrArg FullHdrCfg.tmp_lits hfr.cfg,
   congrArg FullHdrCfg.arena hfr.cfg, congrArg FullHdrCfg.work_stk1 hfr.cfg,
   congrArg FullHdrCfg.max_vars hfr.cfg, congrArg CoreHdrExceptMcl.cur_vars hfr.core,
   congrArg CoreHdrExceptMcl.arena_len hfr.core, congrArg CoreHdrExceptMcl.tmp_len hfr.core⟩

private theorem reasonsBounds_of_frame {hp : BitVec 64} {h h' : FullHdr}
    {ext ext' : List (BitVec 64)} {mrk mrk' : List (BitVec 8)}
    {lvl rsns tmp ar ws1 ws1' : List (BitVec 32)}
    (hpre : AnalyzeReasonsPre hp h ext mrk lvl rsns tmp ar ws1)
    (hfr : RestoreBumpHdrFrame h h') (hm6 : M6Geom hp ext')
    (hmrk : mrk'.length = h.max_vars.toNat) (hws1 : ws1'.length = 2 * h.max_vars.toNat)
    (hmcl : h'.min_clr_len.toNat ≤ h.max_vars.toNat) :
    AnalyzeReasonsBounds hp h' ext' mrk' lvl rsns tmp ar ws1' := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hfr.cfg
  have hcv : h'.cur_vars = h.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hfr.core
  have hal : h'.arena_len = h.arena_len := congrArg CoreHdrExceptMcl.arena_len hfr.core
  have htl : h'.tmp_len = h.tmp_len := congrArg CoreHdrExceptMcl.tmp_len hfr.core
  exact
    { m6 := hm6
      max_vars_lt := hmv ▸ hpre.max_vars_lt
      arena_cap_lt := hac ▸ hpre.arena_cap_lt
      cur_vars_le := hcv ▸ hmv ▸ hpre.cur_vars_le
      arena_len_le := hal ▸ hac ▸ hpre.arena_len_le
      tmp_len_le := htl ▸ hmv ▸ hpre.tmp_len_le
      min_clr_len_le := hmv ▸ hmcl
      mrk_len := hmv ▸ hmrk
      lvl_len := hmv ▸ hpre.lvl_len
      rsns_len := hmv ▸ hpre.rsns_len
      tmp_len_arr := hmv ▸ hpre.tmp_len_arr
      ar_len := hac ▸ hpre.ar_len
      ws1_len := hmv ▸ hws1 }

private theorem reasons_push_cov {h h_a : FullHdr} {mrk : List (BitVec 8)}
    {ws1 : List (BitVec 32)} {ov : BitVec 32}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hfr : RestoreBumpHdrFrame h h_a) (hml : mrk.length = h.max_vars.toNat)
    (hwl : ws1.length = 2 * h.max_vars.toNat) (hcov : AnaMarksCov h_a mrk ws1)
    (hov_lt : ov.toNat < h.cur_vars.toNat) (hmrk0 : mrk[ov.toNat]?.getD 0#8 = 0#8) :
    h_a.min_clr_len.toNat < h.cur_vars.toNat ∧
    AnaMarksCov (h_a.set_min_clr_len (h_a.min_clr_len + 1)) (mrk.set ov.toNat 1#8)
      (ws1.set h_a.min_clr_len.toNat ov) := by
  have hp := reasons_hdr_ptrs_eq hfr
  have hpush := anaMarksCov_push (hp.max_vars ▸ hmv_lt)
    (hp.cur_vars ▸ hp.max_vars ▸ hcv_le)
    (hp.max_vars ▸ hml) (hp.max_vars ▸ hwl) hcov
    (hp.cur_vars ▸ hov_lt) hmrk0 (by decide : (1#8 : BitVec 8) ≠ 0#8)
  have hov_bv : BitVec.ofNat 32 ov.toNat = ov :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ov.isLt])
  refine ⟨hp.cur_vars ▸ hpush.1, ?_⟩
  have h2 := hpush.2; rw [hov_bv] at h2; exact h2

private theorem reasons_clear_step {h_p : FullHdr} {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
    {ci : BitVec 64} {cvi : BitVec 32}
    (hrem : ∀ v < h_p.max_vars.toNat, mrk[v]?.getD 0#8 ≠ 0#8 →
      ∃ k, ci.toNat ≤ k ∧ k < h_p.min_clr_len.toNat ∧ (ws1[k]?.getD 0#32).toNat = v)
    (hci_lt : ci.toNat < h_p.min_clr_len.toNat)
    (hcvi_eq : cvi.toNat = (ws1[ci.toNat]?.getD 0#32).toNat)
    (hcvi_ml : cvi.toNat < mrk.length) :
    ∀ v < h_p.max_vars.toNat, (mrk.set cvi.toNat 0#8)[v]?.getD 0#8 ≠ 0#8 →
      ∃ k, (ci + 1).toNat ≤ k ∧ k < h_p.min_clr_len.toNat ∧ (ws1[k]?.getD 0#32).toNat = v := by
  have hci1 : (ci + 1).toNat = ci.toNat + 1 := bv64_add1_toNat_lt hci_lt
  intro v hv hnz
  by_cases hvc : v = cvi.toNat
  · subst hvc; rw [List.getElem?_set_self hcvi_ml, Option.getD_some] at hnz
    exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm hvc)] at hnz
    obtain ⟨k, hge, hlt, heq⟩ := hrem v hv hnz
    have hne : k ≠ ci.toNat := fun hk => hvc (by subst hk; exact heq.symm.trans hcvi_eq.symm)
    exact ⟨k, by wnf_omega, hlt, heq⟩

private theorem bv32_zext_add2_toNat (x : BitVec 32) :
    (x.setWidth 64 + 2#64).toNat = x.toNat + 2 := by
  have hx := x.isLt
  rw [BitVec.toNat_add, Common.bv32_setWidth64_toNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
    Nat.mod_eq_of_lt (by wnf_omega)]

private theorem bv32_zext_add3_toNat (x : BitVec 32) :
    (x.setWidth 64 + 3#64).toNat = x.toNat + 3 := by
  have hx := x.isLt
  rw [BitVec.toNat_add, Common.bv32_setWidth64_toNat, show (3#64 : BitVec 64).toNat = 3 from rfl,
    Nat.mod_eq_of_lt (by wnf_omega)]

private theorem bv32_zext_add3_add_toNat (x y : BitVec 32) :
    (x.setWidth 64 + 3#64 + y.setWidth 64).toNat = x.toNat + 3 + y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.toNat_add, bv32_zext_add3_toNat x, Common.bv32_setWidth64_toNat,
    Nat.mod_eq_of_lt (by wnf_omega)]

private theorem bv64_mul4_mod4 {x : BitVec 64} (hx : x.toNat * 4 < 2 ^ 64) :
    (x * 4#64).toNat % 4 = 0 := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hx]
  wnf_omega

private def ReasonsAllowInv (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hp : BitVec 64) (h h1 : FullHdr) (ext1 : List (BitVec 64))
    (lvl rsns tmp ar : List (BitVec 32)) (R : Mem 64 → Prop) (ma : Mem 64) : Prop :=
  ∃ (mcl_a tk_a : BitVec 64) (mrk_a : List (BitVec 8)) (ws1_a : List (BitVec 32)),
    let h_a := analyzeReasonsHdr h1 mcl_a tk_a
    mrk_a.length = h.max_vars.toNat ∧ ws1_a.length = 2 * h.max_vars.toNat ∧
    AnaMarksCov h_a mrk_a ws1_a ∧
    (AnalyzeReasonsMem hp h_a ext1 mrk_a lvl rsns tmp ar ws1_a ⋆ F hp h_a ⋆ R) ma

private def PushInv (hp : BitVec 64) (h h1 : FullHdr) (lvl : List (BitVec 32))
    (Rest : Mem 64 → Prop) (ma : Mem 64) : Prop :=
  ∃ (mcl_a tk_a : BitVec 64) (mrk_a : List (BitVec 8)) (ws1_a : List (BitVec 32)),
    let h_a := analyzeReasonsHdr h1 mcl_a tk_a
    mrk_a.length = h.max_vars.toNat ∧ ws1_a.length = 2 * h.max_vars.toNat ∧
    AnaMarksCov h_a mrk_a ws1_a ∧
    (Eq (h_a.At hp) ⋆ array (t := i8) h.mark mrk_a ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.work_stk1 ws1_a ⋆ Rest) ma

private def RsnInv (hp : BitVec 64) (h h1 : FullHdr) (lvl ar : List (BitVec 32))
    (Rest : Mem 64 → Prop) (ma : Mem 64) : Prop :=
  ∃ (mcl_a tk_a : BitVec 64) (mrk_a : List (BitVec 8)) (ws1_a : List (BitVec 32)),
    let h_a := analyzeReasonsHdr h1 mcl_a tk_a
    mrk_a.length = h.max_vars.toNat ∧ ws1_a.length = 2 * h.max_vars.toNat ∧
    AnaMarksCov h_a mrk_a ws1_a ∧
    (Eq (h_a.At hp) ⋆ array (t := i8) h.mark mrk_a ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws1_a ⋆ Rest) ma

private theorem rsnInv_to_pushInv {hp : BitVec 64} {h h1 : FullHdr} {lvl ar : List (BitVec 32)}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hinv : RsnInv hp h h1 lvl ar Rest m) :
    PushInv hp h h1 lvl (array (t := i32) h.arena ar ⋆ Rest) m := by
  rcases hinv with ⟨mcl, tk, mrk, ws1, hml, hwl, hcov, hm⟩
  exact ⟨mcl, tk, mrk, ws1, hml, hwl, hcov, by framecalc⟩

private theorem pushInv_to_rsnInv {hp : BitVec 64} {h h1 : FullHdr} {lvl ar : List (BitVec 32)}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hinv : PushInv hp h h1 lvl (array (t := i32) h.arena ar ⋆ Rest) m) :
    RsnInv hp h h1 lvl ar Rest m := by
  rcases hinv with ⟨mcl, tk, mrk, ws1, hml, hwl, hcov, hm⟩
  exact ⟨mcl, tk, mrk, ws1, hml, hwl, hcov, by framecalc⟩

private theorem allowInv_to_rsnInv {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {hp : BitVec 64} {h h1 : FullHdr} {ext1 : List (BitVec 64)}
    {lvl rsns tmp ar : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hF : ∀ hp h h', RestoreBumpHdrFrame h h' → F hp h = F hp h')
    (hfr1 : RestoreBumpHdrFrame h h1)
    (hinv : ReasonsAllowInv F hp h h1 ext1 lvl rsns tmp ar R m) :
    RsnInv hp h h1 lvl ar (array64 (hp - 2304#64) ext1 ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.tmp_lits tmp ⋆ F hp h ⋆ R) m := by
  rcases hinv with ⟨mcl, tk, mrk, ws1, hml, hwl, hcov, hm⟩
  have hfr_a : RestoreBumpHdrFrame h (analyzeReasonsHdr h1 mcl tk) :=
    RestoreBumpHdrFrame.trans hfr1 ⟨rfl, rfl, rfl⟩
  have hp_a := reasons_hdr_ptrs_eq hfr_a
  rw [← hF hp h _ hfr_a] at hm
  dsimp only [AnalyzeReasonsMem] at hm
  rw [hp_a.mark, hp_a.level, hp_a.reason, hp_a.tmp_lits, hp_a.arena, hp_a.work_stk1] at hm
  exact ⟨mcl, tk, mrk, ws1, hml, hwl, hcov, by framecalc⟩

private theorem rsnInv_to_allowInv {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {hp : BitVec 64} {h h1 : FullHdr} {ext1 : List (BitVec 64)}
    {lvl rsns tmp ar : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hF : ∀ hp h h', RestoreBumpHdrFrame h h' → F hp h = F hp h')
    (hfr1 : RestoreBumpHdrFrame h h1)
    (hinv : RsnInv hp h h1 lvl ar (array64 (hp - 2304#64) ext1 ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.tmp_lits tmp ⋆ F hp h ⋆ R) m) :
    ReasonsAllowInv F hp h h1 ext1 lvl rsns tmp ar R m := by
  rcases hinv with ⟨mcl, tk, mrk, ws1, hml, hwl, hcov, hm⟩
  refine ⟨mcl, tk, mrk, ws1, hml, hwl, hcov, ?_⟩
  have hfr_a : RestoreBumpHdrFrame h (analyzeReasonsHdr h1 mcl tk) :=
    RestoreBumpHdrFrame.trans hfr1 ⟨rfl, rfl, rfl⟩
  have hp_a := reasons_hdr_ptrs_eq hfr_a
  rw [← hF hp h _ hfr_a]
  dsimp only [AnalyzeReasonsMem]
  rw [hp_a.mark, hp_a.level, hp_a.reason, hp_a.tmp_lits, hp_a.arena, hp_a.work_stk1]
  framecalc

private def ReasonsPostInv (exactHdr : Bool) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (lvl rsns tmp ar : List (BitVec 32)) (R : Mem 64 → Prop) (mp : Mem 64) : Prop :=
  ∃ (h_p : FullHdr) (ext_p : List (BitVec 64)) (mrk_p : List (BitVec 8))
    (ws1_p : List (BitVec 32)),
    reasonsOutHdrRel exactHdr h h_p h_p.min_clr_len ∧ M6Geom hp ext_p ∧ ExtRel ext ext_p ∧
    mrk_p.length = h.max_vars.toNat ∧ ws1_p.length = 2 * h.max_vars.toNat ∧
    AnaMarksCov h_p mrk_p ws1_p ∧
    (AnalyzeReasonsMem hp h_p ext_p mrk_p lvl rsns tmp ar ws1_p ⋆ F hp h_p ⋆ R) mp

/-! ## 2. Factored Phase Sub-WP Lemmas -/

private noncomputable def arPushOvExpr {V : Ty → Type} {C : List Ty → Type}
    (hp pMrk pAna pLvl cv : V i64) (ov : V i32) (Jout : C []) : Expr V C [] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .let_ (Op.mk (.zext 32 64) (.var ov, ())) fun p1 =>
  .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p1.fst, .var cv, ())) fun p2 =>
  .jnz (.var p2.fst)
    (.let_ (Op.mk (.zext 32 64) (.var ov, ())) fun p3 =>
     .let_ (op64 (.mul i64) (.var p3.fst) (.imm 4)) fun p4 =>
     .let_ (op64 (.add i64) (.var pLvl) (.var p4.fst)) fun p5 =>
     .load i32 (.var p5.fst) fun ld1 =>
     .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var ld1, .imm 0, ())) fun p6 =>
     .jnz (.var p6.fst)
       (.let_ (Op.mk (.zext 32 64) (.var ov, ())) fun p7 =>
        .let_ (op64 (.add i64) (.var pMrk) (.var p7.fst)) fun p8 =>
        .load i8 (.var p8.fst) fun ld2 =>
        .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun p9 =>
        .let_ (Op.mk (.zext 8 32) (.var ld2, ())) fun p10 =>
        .let_ (Op.mk (.zext 8 32) (.var p9.fst, ())) fun p11 =>
        .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p10.fst, .var p11.fst, ())) fun p12 =>
        .jnz (.var p12.fst)
          (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun p13 =>
           .load i64 (.var p13.fst) fun ld3 =>
           .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var ld3, .var cv, ())) fun p14 =>
           .jnz (.var p14.fst)
             (.let_ (Op.mk (.zext 32 64) (.var ov, ())) fun p15 =>
              .let_ (op64 (.add i64) (.var pMrk) (.var p15.fst)) fun p16 =>
              .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun p17 =>
              .store (.var p17.fst) (.var p16.fst)
                (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun p18 =>
                 .load i64 (.var p18.fst) fun ld4 =>
                 .let_ (op64 (.mul i64) (.var ld4) (.imm 4)) fun p19 =>
                 .let_ (op64 (.add i64) (.var pAna) (.var p19.fst)) fun p20 =>
                 .store (.var ov) (.var p20.fst)
                   (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun p21 =>
                    .load i64 (.var p21.fst) fun ld5 =>
                    .let_ (op64 (.add i64) (.var ld5) (.imm 1)) fun p22 =>
                    .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun p23 =>
                    .store (.var p22.fst) (.var p23.fst) (.jump Jout ()))))
             (.jump Jout ()))
          (.jump Jout ()))
       (.jump Jout ()))
    (.jump Jout ())

private theorem reasons_push_ov_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h h1 : FullHdr} {lvl : List (BitVec 32)}
    {Rest : Mem 64 → Prop} {ov : BitVec 32} {m0 : Mem 64} {Jout : Cont []}
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hlvl0 : lvl.length = h.max_vars.toNat)
    (hfr1 : RestoreBumpHdrFrame h h1)
    (hinv : PushInv hp h h1 lvl Rest m0)
    (hJ : ∀ m', PushInv hp h h1 lvl Rest m' → Jout () m') :
    wp Γ Q X (arPushOvExpr hp h.mark h.work_stk1 h.level h.cur_vars ov Jout) m0 := by
  rcases hinv with ⟨mcl_a, tk_a, mrk_a, ws1_a, hml_a, hwl_a, hcov_a, hm0⟩
  generalize hh_a : analyzeReasonsHdr h1 mcl_a tk_a = h_a at hcov_a hm0
  have hfr_a : RestoreBumpHdrFrame h h_a := hh_a ▸ RestoreBumpHdrFrame.trans hfr1 ⟨rfl, rfl, rfl⟩
  have hmcl_eq : h_a.min_clr_len = mcl_a := by rw [← hh_a]; rfl
  dsimp only [arPushOvExpr]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i pk_m hpm hpk_m _ _ pk_w hpw hpk_w _ _ _
        have hov_lt : ov.toNat < h.cur_vars.toNat := by
          have h1' : ov.toNat % 2 ^ 64 < h.cur_vars.toNat := by assumption
          have := ov.isLt; wnf_omega
        have hov_ml : ov.toNat < mrk_a.length := by wnf_omega
        have hmrk_eq0 : mrk_a[ov.toNat]?.getD 0#8 = 0#8 := by
          have h1' : BitVec.setWidth 32 (mrk_a[ov.toNat]'hov_ml) = 0#32 := by assumption
          rw [List.getElem?_eq_getElem hov_ml, Option.getD_some]
          exact (bv8_zext32_eq0_iff _).mp h1'
        have hpush := reasons_push_cov hmv_lt hcv_le hfr_a hml_a hwl_a hcov_a hov_lt hmrk_eq0
        refine ⟨mcl_a + 1, tk_a, pk_m, pk_w, hpk_m.trans hml_a, hpk_w.trans hwl_a, ?_, ?_⟩
        · rw [hpm, hpw]
          have h2 := hpush.2
          rw [← hh_a, analyzeReasonsHdr_set_mcl] at h2
          have hm0' : (analyzeReasonsHdr h1 mcl_a tk_a).min_clr_len = mcl_a := rfl
          rw [hm0'] at h2
          rw [hmcl_eq]; exact h2
        · have hsm : h_a.set_min_clr_len (h_a.min_clr_len + 1) =
              analyzeReasonsHdr h1 (mcl_a + 1) tk_a := by
            rw [← hh_a, analyzeReasonsHdr_set_mcl]; rfl
          rw [← hsm]; framecalc
    · ftactic => exact ⟨mcl_a, tk_a, mrk_a, ws1_a, hml_a, hwl_a, hh_a ▸ hcov_a, hh_a ▸ hm0⟩
    · ftactic => exact ⟨mcl_a, tk_a, mrk_a, ws1_a, hml_a, hwl_a, hh_a ▸ hcov_a, hh_a ▸ hm0⟩
    · ftactic => exact ⟨mcl_a, tk_a, mrk_a, ws1_a, hml_a, hwl_a, hh_a ▸ hcov_a, hh_a ▸ hm0⟩
    · ftactic => exact ⟨mcl_a, tk_a, mrk_a, ws1_a, hml_a, hwl_a, hh_a ▸ hcov_a, hh_a ▸ hm0⟩

private noncomputable def arClearExpr {V : Ty → Type} {C : List Ty → Type}
    (hp pMrk pAna cv : V i64) : Expr V C [] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .group (sig := [[i64]]) (fun Jc => .cons (fun (xs : Tup V [i64]) =>
    let ci := xs.fst
    .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun p1 =>
    .load i64 (.var p1.fst) fun mcl =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var ci, .var mcl, ())) fun p2 =>
    .jnz (.var p2.fst)
      (.let_ (op64 (.mul i64) (.var ci) (.imm 4)) fun p3 =>
       .let_ (op64 (.add i64) (.var pAna) (.var p3.fst)) fun p4 =>
       .load i32 (.var p4.fst) fun cvi =>
       .group (sig := [[]]) (fun _ => .cons (fun _ =>
         .let_ (op64 (.add i64) (.var ci) (.imm 1)) fun ci1 =>
         .jump Jc.fst (.var ci1.fst, ())) .nil)
         fun J18 =>
           .let_ (Op.mk (.zext 32 64) (.var cvi, ())) fun p5 =>
           .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p5.fst, .var cv, ())) fun p6 =>
           .jnz (.var p6.fst)
             (.let_ (Op.mk (.zext 32 64) (.var cvi, ())) fun p7 =>
              .let_ (op64 (.add i64) (.var pMrk) (.var p7.fst)) fun p8 =>
              .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun p9 =>
              .store (.var p9.fst) (.var p8.fst) (.jump J18.fst ()))
             (.jump J18.fst ()))
      (.ret ())) .nil)
    fun Jc => .jump Jc.fst (.imm 0, ())

private theorem reasons_clear_wp {Γ : Env} {Q : Post []} {X : XPost} {exactHdr : Bool}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {mrk : List (BitVec 8)} {lvl rsns tmp ar ws1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {mp : Mem 64}
    (hpre : AnalyzeReasonsPre hp h ext mrk lvl rsns tmp ar ws1) (hprob0 : h.probing = 0#64)
    (hpost : ReasonsPostInv exactHdr F ExtRel hp h ext lvl rsns tmp ar R mp)
    (hQ : ∀ h' mcl' ext' mrk' ws1' m',
      reasonsOutHdrRel exactHdr h h' mcl' →
      AnalyzeReasonsPostRel ExtRel hp h ext ext' mrk mrk' ws1 ws1' mcl' →
      (AnalyzeReasonsMem hp h' ext' mrk' lvl rsns tmp ar ws1' ⋆ F hp h' ⋆ R) m' → Q () m') :
    wp Γ Q X (arClearExpr hp h.mark h.work_stk1 h.cur_vars) mp := by
  rcases hpost with ⟨h_p, ext_p, mrk_p, ws1_p, hout_p, hm6_p, hw2a_p, hml_p, hwl_p, hcov_p, hm_p⟩
  have hfr_p := reasonsOutHdrRel_frame hout_p
  have hp_p := reasons_hdr_ptrs_eq hfr_p
  have hmv_lt := hpre.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := hpre.cur_vars_le
  have hmcl_p_cv : h_p.min_clr_len.toNat ≤ h.cur_vars.toNat := hp_p.cur_vars ▸ hcov_p.1
  let Rest : Mem 64 → Prop :=
    array64 (hp - 2304#64) ext_p ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i32) h.arena ar ⋆ F hp h_p ⋆ R
  have hm_p' :
      (Eq (h_p.At hp) ⋆ array (t := i8) h.mark mrk_p ⋆ array (t := i32) h.work_stk1 ws1_p ⋆ Rest)
        mp := by
    dsimp only [AnalyzeReasonsMem] at hm_p
    rw [hp_p.mark, hp_p.level, hp_p.reason, hp_p.tmp_lits, hp_p.arena, hp_p.work_stk1] at hm_p
    dsimp only [Rest]; framecalc
  dsimp only [arClearExpr]
  refine wp_loop_inv (ts := [i64])
    (fun (ci, ()) mc => ci.toNat ≤ h_p.min_clr_len.toNat ∧
      ∃ mrkC : List (BitVec 8), mrkC.length = h.max_vars.toNat ∧
        (∀ v < h_p.max_vars.toNat, mrkC[v]?.getD 0#8 ≠ 0#8 →
          ∃ k, ci.toNat ≤ k ∧ k < h_p.min_clr_len.toNat ∧ (ws1_p[k]?.getD 0#32).toNat = v) ∧
        (Eq (h_p.At hp) ⋆ array (t := i8) h.mark mrkC ⋆
          array (t := i32) h.work_stk1 ws1_p ⋆ Rest) mc)
    (fun (ci, ()) _ => h_p.min_clr_len.toNat - ci.toNat) ?_ ?_
  · intro _ _
    sym =>
      fsteps_nogrp
      ftactic =>
        refine ⟨Nat.zero_le _, mrk_p, hml_p, fun v hv hnz => ?_, hm_p'⟩
        obtain ⟨k, hk, heq⟩ := hcov_p.2.2.2 v hv hnz
        exact ⟨k, Nat.zero_le _, hk, heq⟩
  · rintro _ ⟨ci, ⟨⟩⟩ mc ⟨hci_le, mrkC, hmlC, hremC, hmc⟩ _
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hci_lt : ci.toNat < h_p.min_clr_len.toNat := by assumption
          have hci_ws : ci.toNat < ws1_p.length := by wnf_omega
          have hcvi_eq : (ws1_p[ci.toNat]'hci_ws).toNat = (ws1_p[ci.toNat]?.getD 0#32).toNat := by
            rw [List.getElem?_eq_getElem hci_ws, Option.getD_some]
          have hcvi_cv : (ws1_p[ci.toNat]'hci_ws).toNat < h.cur_vars.toNat :=
            hp_p.cur_vars ▸ (hcvi_eq ▸ (hcov_p.2.2.1 ci.toNat hci_lt).1)
          have hcvi_ml : (ws1_p[ci.toNat]'hci_ws).toNat < mrkC.length := by wnf_omega
          refine wp_join_group (ts := [])
            (fun () mc' => ∃ mrk' : List (BitVec 8), mrk'.length = h.max_vars.toNat ∧
              (∀ v < h_p.max_vars.toNat, mrk'[v]?.getD 0#8 ≠ 0#8 →
                ∃ k, (ci + 1).toNat ≤ k ∧ k < h_p.min_clr_len.toNat ∧
                  (ws1_p[k]?.getD 0#32).toNat = v) ∧
              (Eq (h_p.At hp) ⋆ array (t := i8) h.mark mrk' ⋆
                array (t := i32) h.work_stk1 ws1_p ⋆ Rest) mc') ?_ ?_
          · rintro _ ⟨⟩ mc' ⟨mrk', hml', hrem', hmc'⟩
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic =>
                have hci1 : (ci + 1).toNat = ci.toNat + 1 := bv64_add1_toNat_lt hci_lt; wnf_omega
              ftactic =>
                have hci1 : (ci + 1).toNat = ci.toNat + 1 := bv64_add1_toNat_lt hci_lt
                exact ⟨by wnf_omega, mrk', hml', hrem', hmc'⟩
          · intro _ _
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i pk_m hpm hpk_m _
                refine ⟨pk_m, hpk_m.trans hmlC, ?_, ?_⟩
                · rw [hpm]
                  exact reasons_clear_step hremC hci_lt hcvi_eq hcvi_ml
                · framecalc
      · ftactic =>
          have hci_eq : ci.toNat = h_p.min_clr_len.toNat := by
            have h1' : ¬ ci.toNat < h_p.min_clr_len.toNat := by assumption
            wnf_omega
          have hmz : MrkZero h mrkC := fun v hv =>
            Classical.byContradiction fun hnz => by
              obtain ⟨k, hge, hlt, _⟩ := hremC v (hp_p.max_vars.symm ▸ hv) hnz; wnf_omega
          refine hQ h_p h_p.min_clr_len ext_p mrkC ws1_p mc hout_p
            ⟨hm6_p, hw2a_p, hmlC.trans hpre.mrk_len.symm, hwl_p.trans hpre.ws1_len.symm,
              Nat.le_trans hmcl_p_cv hcv_le, hmz,
              fun _ => ⟨hmcl_p_cv, fun k hk => hp_p.cur_vars ▸ (hcov_p.2.2.1 k hk).1⟩,
              fun hne => absurd hprob0 hne⟩ ?_
          dsimp only [AnalyzeReasonsMem, Rest] at hmc ⊢
          rw [hp_p.mark, hp_p.level, hp_p.reason, hp_p.tmp_lits, hp_p.arena, hp_p.work_stk1]
          framecalc

private noncomputable def arRollbackExpr {V : Ty → Type} {C : List Ty → Type}
    (hp pMrk pAna cv saved lim : V i64) (Jpost : C []) : Expr V C [] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .group (sig := [[]]) (fun _ => .cons (fun _ => .jump Jpost ()) .nil)
    fun J24 =>
      .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun p1 =>
      .load i64 (.var p1.fst) fun mcl =>
      .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var mcl, .var lim, ())) fun p2 =>
      .jnz (.var p2.fst)
        (.group (sig := [[]]) (fun J28 => .cons (fun _ =>
          .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun p3 =>
          .load i64 (.var p3.fst) fun mcl2 =>
          .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var mcl2, .var saved, ())) fun p4 =>
          .jnz (.var p4.fst)
            (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun p5 =>
             .load i64 (.var p5.fst) fun mcl3 =>
             .let_ (op64 (.sub i64) (.var mcl3) (.imm 1)) fun m1 =>
             .let_ (op64 (.add i64) (.var hp) (.imm 272)) fun p6 =>
             .store (.var m1.fst) (.var p6.fst)
               (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun p7 =>
                .load i64 (.var p7.fst) fun mcl4 =>
                .let_ (op64 (.mul i64) (.var mcl4) (.imm 4)) fun p8 =>
                .let_ (op64 (.add i64) (.var pAna) (.var p8.fst)) fun p9 =>
                .load i32 (.var p9.fst) fun rv =>
                .group (sig := [[]]) (fun _ => .cons (fun _ => .jump J28.fst ()) .nil)
                  fun J32 =>
                    .let_ (Op.mk (.zext 32 64) (.var rv, ())) fun p10 =>
                    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p10.fst, .var cv, ())) fun p11 =>
                    .jnz (.var p11.fst)
                      (.let_ (Op.mk (.zext 32 64) (.var rv, ())) fun p12 =>
                       .let_ (op64 (.add i64) (.var pMrk) (.var p12.fst)) fun p13 =>
                       .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun p14 =>
                       .store (.var p14.fst) (.var p13.fst) (.jump J32.fst ()))
                      (.jump J32.fst ())))
            (.call "kissat_bump_delay" (as := [i64, i64]) (bs := []) (.var hp, .imm 0, ())
              fun _ => .jump J24.fst ())) .nil)
          fun J28 => .jump J28.fst ())
        (.call "kissat_reduce_delay" (as := [i64, i64]) (bs := []) (.var hp, .imm 0, ())
          fun _ => .jump J24.fst ())

private theorem reasons_rollback_wp {Γ : Env} {Q : Post []} {X : XPost} {exactHdr : Bool}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    {hp : BitVec 64} {h h1 : FullHdr} {ext ext1 : List (BitVec 64)}
    {mrk : List (BitVec 8)} {lvl rsns tmp ar ws1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {w2 lim : BitVec 64} {mr : Mem 64} {Jpost : Cont []}
    (hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    (hF : ∀ hp h h', RestoreBumpHdrFrame h h' → F hp h = F hp h')
    (hBumpDelay : Γ.Has "kissat_bump_delay" (reasonsM6CallSpecWith exactHdr F [i64] [] ExtRel))
    (hReduceDelay : Γ.Has "kissat_reduce_delay" (reasonsM6CallSpecWith exactHdr F [i64] [] ExtRel))
    (hpre : AnalyzeReasonsPre hp h ext mrk lvl rsns tmp ar ws1)
    (hout1 : reasonsOutHdrRel exactHdr h h1 w2)
    (hm6_1 : M6Geom hp ext1) (hw2a_01 : ExtRel ext ext1)
    (hinv_a : ReasonsAllowInv F hp h h1 ext1 lvl rsns tmp ar R mr)
    (hJpost : ∀ mp, ReasonsPostInv exactHdr F ExtRel hp h ext lvl rsns tmp ar R mp → Jpost () mp) :
    wp Γ Q X (arRollbackExpr hp h.mark h.work_stk1 h.cur_vars w2 lim Jpost) mr := by
  have hfr1 := reasonsOutHdrRel_frame hout1
  have hp1 := reasons_hdr_ptrs_eq hfr1
  have hmv_lt := hpre.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := hpre.cur_vars_le
  let callDelay : ∀ (name : String),
      Γ.Has name (reasonsM6CallSpecWith exactHdr F [i64] [] ExtRel) →
      ∀ (mcl_d tk_d : BitVec 64) (mrk_d : List (BitVec 8)) (ws1_d : List (BitVec 32))
        (md : Mem 64) (J24 : Cont []),
      let h_d := analyzeReasonsHdr h1 mcl_d tk_d
      mrk_d.length = h.max_vars.toNat → ws1_d.length = 2 * h.max_vars.toNat →
      AnaMarksCov h_d mrk_d ws1_d →
      (AnalyzeReasonsMem hp h_d ext1 mrk_d lvl rsns tmp ar ws1_d ⋆ F hp h_d ⋆ R) md →
      (∀ mp, ReasonsPostInv exactHdr F ExtRel hp h ext lvl rsns tmp ar R mp → J24 () mp) →
      wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) name (.var hp, .imm 0, ())
        fun _ => .jump J24 ()) md := by
    intro name hCall mcl_d tk_d mrk_d ws1_d md J24 h_d hml_d hwl_d hcov_d hmd hJ24
    have hfr_d : RestoreBumpHdrFrame h h_d := RestoreBumpHdrFrame.trans hfr1 ⟨rfl, rfl, rfl⟩
    have hp_d := reasons_hdr_ptrs_eq hfr_d
    have hout_d : reasonsOutHdrRel exactHdr h h_d mcl_d := reasonsOutHdrRel_upd hout1
    have hb_d := reasonsBounds_of_frame hpre hfr_d hm6_1 hml_d hwl_d
      (Nat.le_trans (hp_d.cur_vars ▸ hcov_d.1) hcv_le)
    refine wp_call_of_spec _ _ (hCall (hp, 0#64, ()) md _ X ?_)
    refine ⟨h_d, ext1, mrk_d, lvl, rsns, tmp, ar, ws1_d, R, hb_d, hmd,
      fun () h2 ext2 m2 hr2 hm6_2 hw2a_2 hm2 => ?_⟩
    have hout2 := reasonsOutHdrRel_trans_call hout_d hr2
    have hfr2 := reasonsOutHdrRel_frame hout2
    have hp2 := reasons_hdr_ptrs_eq hfr2
    have hcov2 := anaMarksCov_congr_hdr (h := h_d) (h' := h2)
      (hp2.max_vars.trans hp_d.max_vars.symm)
      (hp2.cur_vars.trans hp_d.cur_vars.symm)
      (reasonsOutHdrRel_mcl hout2) hcov_d
    exact hJ24 m2 ⟨h2, ext2, mrk_d, ws1_d, (reasonsOutHdrRel_mcl hout2).symm ▸ hout2,
      hm6_2, hExtTrans hw2a_01 hw2a_2, hml_d, hwl_d, hcov2, hm2⟩
  dsimp only [arRollbackExpr]
  refine wp_join_group (ts := [])
    (fun () mp => ReasonsPostInv exactHdr F ExtRel hp h ext lvl rsns tmp ar R mp)
    (fun _ ⟨⟩ mp hpp => by rw [Blocks.get_here]; exact hJpost mp hpp) (fun J24 hJ24 => ?_)
  rcases hinv_a with ⟨mcl_a, tk_a, mrk_a, ws1_a, hml_a, hwl_a, hcov_a, hmr⟩
  generalize hh_a : analyzeReasonsHdr h1 mcl_a tk_a = h_a at hcov_a hmr
  let RestR : Mem 64 → Prop :=
    array64 (hp - 2304#64) ext1 ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i32) h.arena ar ⋆ F hp h ⋆ R
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_while_state0
          (α := BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 32))
          (μ := fun st => st.1.toNat)
          (Inv := fun st mr' =>
            let h_r := analyzeReasonsHdr h1 st.1 st.2.1
            st.2.2.1.length = h.max_vars.toNat ∧ st.2.2.2.length = 2 * h.max_vars.toNat ∧
            AnaMarksCov h_r st.2.2.1 st.2.2.2 ∧
            (Eq (h_r.At hp) ⋆ array (t := i8) h.mark st.2.2.1 ⋆
              array (t := i32) h.work_stk1 st.2.2.2 ⋆ RestR) mr')
          (fun Jr hJr => by
            sym =>
              fsteps_nogrp
              ftactic =>
                refine hJr (mcl_a, tk_a, mrk_a, ws1_a) mr
                  ⟨hml_a, hwl_a, hh_a ▸ hcov_a, ?_⟩
                have hfa : RestoreBumpHdrFrame h h_a :=
                  hh_a ▸ RestoreBumpHdrFrame.trans hfr1 ⟨rfl, rfl, rfl⟩
                have hpa := reasons_hdr_ptrs_eq hfa
                rw [← hF hp h h_a hfa] at hmr
                rw [hpa.mark, hpa.level, hpa.reason, hpa.tmp_lits, hpa.arena, hpa.work_stk1] at hmr
                rw [hh_a]; dsimp only [RestR]; framecalc)
          (fun Jr ⟨mcl_r, tk_r, mrk_r, ws1_r⟩ mr' ⟨hml_r, hwl_r, hcov_r, hmr'⟩ ihr => ?_)
        rw [Blocks.get_here]; dsimp only at hml_r hwl_r hcov_r hmr' ⊢
        generalize hh_r : analyzeReasonsHdr h1 mcl_r tk_r = h_r at hcov_r hmr'
        have hfr_r : RestoreBumpHdrFrame h h_r :=
          hh_r ▸ RestoreBumpHdrFrame.trans hfr1 ⟨rfl, rfl, rfl⟩
        have hp_r := reasons_hdr_ptrs_eq hfr_r
        have hmcl_r_eq : h_r.min_clr_len = mcl_r := by rw [← hh_r]; rfl
        have hmcl_r_cv : mcl_r.toNat ≤ h.cur_vars.toNat := hmcl_r_eq ▸ (hp_r.cur_vars ▸ hcov_r.1)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hmcl_pos : 0 < mcl_r.toNat := by
                have h1' : w2.toNat < h_r.min_clr_len.toNat := by assumption
                rw [hmcl_r_eq] at h1'; wnf_omega
              have hm1_toNat : (mcl_r - 1).toNat = mcl_r.toNat - 1 :=
                bv64_sub1_toNat_of_pos hmcl_pos
              have hm1_ws : (mcl_r - 1).toNat < ws1_r.length := by wnf_omega
              have hpop := anaMarksCov_pop (hp_r.cur_vars ▸ hp_r.max_vars ▸ hcv_le)
                (hp_r.max_vars ▸ hml_r) (hp_r.max_vars ▸ hwl_r) hcov_r (hmcl_r_eq.symm ▸ hmcl_pos)
              have hrv_cv : (ws1_r[(mcl_r - 1).toNat]'hm1_ws).toNat < h.cur_vars.toNat := by
                have h1' := hp_r.cur_vars ▸ hpop.1
                rw [hmcl_r_eq] at h1'
                change (ws1_r[(mcl_r - 1).toNat]?.getD 0#32).toNat < h.cur_vars.toNat at h1'
                rwa [List.getElem?_eq_getElem hm1_ws, Option.getD_some] at h1'
              have hrv_ml : (ws1_r[(mcl_r - 1).toNat]'hm1_ws).toNat < mrk_r.length := by wnf_omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group (ts := [])
                    (fun () mr'' => ∃ mrk'' : List (BitVec 8), mrk''.length = h.max_vars.toNat ∧
                      AnaMarksCov (analyzeReasonsHdr h1 (mcl_r - 1) tk_r) mrk'' ws1_r ∧
                      (Eq ((analyzeReasonsHdr h1 (mcl_r - 1) tk_r).At hp) ⋆
                        array (t := i8) h.mark mrk'' ⋆ array (t := i32) h.work_stk1 ws1_r ⋆
                        RestR) mr'') ?_ ?_
                  · rintro _ ⟨⟩ mr'' ⟨mrk'', hml'', hcov'', hmr''⟩
                    rw [Blocks.get_here]
                    exact ihr (mcl_r - 1, tk_r, mrk'', ws1_r) mr''
                      (hm1_toNat ▸ Nat.sub_lt hmcl_pos Nat.one_pos)
                      ⟨hml'', hwl_r, hcov'', hmr''⟩
                  · intro _ _
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i pk_m hpm hpk_m _
                          refine ⟨pk_m, hpk_m.trans hml_r, ?_, ?_⟩
                          · rw [hpm]
                            have hsub_idx : h_r.min_clr_len.toNat - 1 = (mcl_r - 1).toNat := by
                              rw [hmcl_r_eq, hm1_toNat]
                            simp only [hsub_idx]
                            have h2 := hpop.2
                            rw [hmcl_r_eq] at h2
                            change AnaMarksCov (h_r.set_min_clr_len (mcl_r - 1))
                              (mrk_r.set (ws1_r[(mcl_r - 1).toNat]?.getD 0#32).toNat 0#8)
                              ws1_r at h2
                            rw [List.getElem?_eq_getElem hm1_ws, Option.getD_some,
                              ← hh_r, analyzeReasonsHdr_set_mcl] at h2
                            exact h2
                          · have hsm : h_r.set_min_clr_len (h_r.min_clr_len - 1) =
                                analyzeReasonsHdr h1 (mcl_r - 1) tk_r := by
                              rw [← hh_r, analyzeReasonsHdr_set_mcl]; rfl
                            rw [← hsm]; framecalc
                      · ftactic =>
                          exfalso
                          have h1' : ¬ (ws1_r[h_r.min_clr_len.toNat - 1]'(by
                              rw [hmcl_r_eq, ← hm1_toNat]; exact hm1_ws)).toNat % 2 ^ 64 <
                              h.cur_vars.toNat := by
                            assumption
                          have hlt_cur : (ws1_r[h_r.min_clr_len.toNat - 1]'(by
                              rw [hmcl_r_eq, ← hm1_toNat]; exact hm1_ws)).toNat <
                              h.cur_vars.toNat := by
                            have heq_el : ws1_r[h_r.min_clr_len.toNat - 1]'(by
                                rw [hmcl_r_eq, ← hm1_toNat]; exact hm1_ws) =
                                ws1_r[(mcl_r - 1).toNat]'hm1_ws :=
                              getElem_congr_idx (by rw [hmcl_r_eq, hm1_toNat])
                            rw [heq_el]; exact hrv_cv
                          have h32 := (ws1_r[h_r.min_clr_len.toNat - 1]'(by
                              rw [hmcl_r_eq, ← hm1_toNat]; exact hm1_ws)).isLt
                          rw [Nat.mod_eq_of_lt
                            (Nat.lt_trans h32 (by decide : 2 ^ 32 < 2 ^ 64))] at h1'
                          exact h1' hlt_cur
          · ftactic =>
              refine callDelay "kissat_bump_delay" hBumpDelay mcl_r tk_r mrk_r ws1_r mr' J24
                hml_r hwl_r (hh_r ▸ hcov_r) ?_ (fun mp hpp => hJ24 () mp hpp)
              rw [hh_r]; rw [← hF hp h h_r hfr_r]
              dsimp only [AnalyzeReasonsMem, RestR] at hmr' ⊢
              rw [hp_r.mark, hp_r.level, hp_r.reason, hp_r.tmp_lits, hp_r.arena, hp_r.work_stk1]
              framecalc
    · ftactic =>
        exact callDelay "kissat_reduce_delay" hReduceDelay mcl_a tk_a mrk_a ws1_a mr J24
          hml_a hwl_a (hh_a ▸ hcov_a) (hh_a ▸ hmr) (fun mp hpp => hJ24 () mp hpp)

private noncomputable def arRsnBodyExpr {V : Ty → Type} {C : List Ty → Type}
    (hp pMrk pAna pLvl pAr cv lim : V i64) (rsn : V i32) (Jrs : C []) : Expr V C [] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .group (sig := [[]]) (fun _ => .cons (fun _ => .jump Jrs ()) .nil)
      fun J34 =>
        .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var rsn, .imm 4294967295, ())) fun q1 =>
        .jnz (.var q1.fst)
          (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun q2 =>
           .let_ (op64 (.add i64) (.var q2.fst) (.imm 3)) fun q3 =>
           .let_ (op64 (.add i64) (.var hp) (.imm 48)) fun q4 =>
           .load i64 (.var q4.fst) fun al1 =>
           .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var q3.fst, .var al1, ())) fun q5 =>
           .jnz (.var q5.fst)
             (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun q6 =>
              .let_ (op64 (.add i64) (.var q6.fst) (.imm 2)) fun q7 =>
              .let_ (op64 (.mul i64) (.var q7.fst) (.imm 4)) fun q8 =>
              .let_ (op64 (.add i64) (.var pAr) (.var q8.fst)) fun q9 =>
              .load i32 (.var q9.fst) fun sz =>
              .group (sig := [[]]) (fun _ => .cons (fun _ => .jump J34.fst ()) .nil)
                fun J40 =>
                  .let_ (Op.mk (.cmp .uge i32 .bool rfl) (.var sz, .imm 3, ())) fun q10 =>
                  .jnz (.var q10.fst)
                    (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun q11 =>
                     .let_ (op64 (.add i64) (.var q11.fst) (.imm 3)) fun q12 =>
                     .let_ (Op.mk (.zext 32 64) (.var sz, ())) fun q13 =>
                     .let_ (op64 (.add i64) (.var q12.fst) (.var q13.fst)) fun q14 =>
                     .let_ (op64 (.add i64) (.var hp) (.imm 48)) fun q15 =>
                     .load i64 (.var q15.fst) fun al2 =>
                     .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var q14.fst, .var al2, ())) fun q16 =>
                     .jnz (.var q16.fst)
                       (.let_ (op64 (.add i64) (.var hp) (.imm 600)) fun t1 =>
                        .load i64 (.var t1.fst) fun tk =>
                        .let_ (op64 (.add i64) (.var tk) (.imm 1)) fun tk1 =>
                        .let_ (op64 (.add i64) (.var hp) (.imm 600)) fun t2 =>
                        .store (.var tk1.fst) (.var t2.fst)
                          (.group (sig := [[i32]]) (fun J46 => .cons (fun (j_t : Tup V [i32]) =>
                            let j := j_t.fst
                            .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var j, .var sz, ())) fun r1 =>
                            .jnz (.var r1.fst)
                              (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun r2 =>
                               .load i64 (.var r2.fst) fun mcl =>
                               .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var mcl, .var lim, ()))
                                 fun r3 =>
                               .jnz (.var r3.fst)
                                 (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun r4 =>
                                  .let_ (op64 (.add i64) (.var r4.fst) (.imm 3)) fun r5 =>
                                  .let_ (Op.mk (.zext 32 64) (.var j, ())) fun r6 =>
                                  .let_ (op64 (.add i64) (.var r5.fst) (.var r6.fst)) fun r7 =>
                                  .let_ (op64 (.mul i64) (.var r7.fst) (.imm 4)) fun r8 =>
                                  .let_ (op64 (.add i64) (.var pAr) (.var r8.fst)) fun r9 =>
                                  .load i32 (.var r9.fst) fun lit =>
                                  .let_ (Op.mk (.lshr i32) (.var lit, .imm 1, ())) fun ov =>
                                  .group (sig := [[]]) (fun _ => .cons (fun _ =>
                                    .let_ (Op.mk (.add i32) (.var j, .imm 1, ())) fun j1 =>
                                    .jump J46.fst (.var j1.fst, ())) .nil)
                                    fun J52 =>
                                      arPushOvExpr hp pMrk pAna pLvl cv ov.fst J52.fst)
                                 (.jump J40.fst ()))
                              (.jump J40.fst ())) .nil)
                            fun J46 => .jump J46.fst (.imm 0, ())))
                       (.jump J40.fst ()))
                    (.jump J40.fst ()))
             (.jump J34.fst ()))
          (.jump J34.fst ())) .nil)
    fun J32 =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var rsn, .imm 4294967295, ())) fun b1 =>
      .jnz (.var b1.fst)
        (.let_ (Op.mk (.and i32) (.var rsn, .imm 2147483648, ())) fun b2 =>
         .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var b2.fst, .imm 0, ())) fun b3 =>
         .jnz (.var b3.fst)
           (.let_ (Op.mk (.and i32) (.var rsn, .imm 2147483647, ())) fun b4 =>
            .let_ (Op.mk (.lshr i32) (.var b4.fst, .imm 1, ())) fun ov =>
            .group (sig := [[]]) (fun _ => .cons (fun _ => .jump Jrs ()) .nil)
              fun J38 => arPushOvExpr hp pMrk pAna pLvl cv ov.fst J38.fst)
           (.jump J32.fst ()))
        (.jump J32.fst ())

private theorem reasons_rsn_body_wp_core {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h h1 : FullHdr} {lvl ar : List (BitVec 32)}
    {Rest : Mem 64 → Prop} {lim : BitVec 64} {rsn : BitVec 32} {mi : Mem 64} {Jrs : Cont []}
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (har0 : ar.length = h.arena_cap.toNat)
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hlvl0 : lvl.length = h.max_vars.toNat)
    (hfr1 : RestoreBumpHdrFrame h h1)
    (hinv_i : RsnInv hp h h1 lvl ar Rest mi)
    (hJrs : ∀ m', RsnInv hp h h1 lvl ar Rest m' → Jrs () m') :
    wp Γ Q X (arRsnBodyExpr hp h.mark h.work_stk1 h.level h.arena h.cur_vars lim rsn Jrs) mi := by
  dsimp only [arRsnBodyExpr]
  refine wp_join_group (ts := []) (fun () m' => mi = m') ?_ ?_
  · rintro _ ⟨⟩ m' hm'
    subst m'
    rw [Blocks.get_here]
    rcases hinv_i with ⟨mcl_i, tk_i, mrk_i, ws1_i, hml_i, hwl_i, hcov_i, hmi⟩
    generalize hh_i : analyzeReasonsHdr h1 mcl_i tk_i = h_i at hcov_i hmi
    have hfr_i : RestoreBumpHdrFrame h h_i :=
      hh_i ▸ RestoreBumpHdrFrame.trans hfr1 ⟨rfl, rfl, rfl⟩
    have hp_i := reasons_hdr_ptrs_eq hfr_i
    have hal_i : h_i.arena_len = h.arena_len := hp_i.arena_len
    refine wp_join_group (ts := [])
      (fun () m' => RsnInv hp h h1 lvl ar Rest m')
      (fun _ ⟨⟩ m' hst => by rw [Blocks.get_here]; exact hJrs m' hst) (fun J34 hJ34 => ?_)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hrsn3 : rsn.toNat + 3 ≤ h.arena_len.toNat := by
            have h1' : (rsn.setWidth 64 + 3#64).toNat ≤ h_i.arena_len.toNat := by assumption
            rw [bv32_zext_add3_toNat, hal_i] at h1'; exact h1'
          have hsz_lt : (rsn.setWidth 64 + 2#64).toNat < ar.length := by
            rw [bv32_zext_add2_toNat, har0]; wnf_omega
          have hsz_idx : (rsn.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = rsn.toNat + 2 := by
            have := rsn.isLt
            rw [Nat.mod_eq_of_lt (by wnf_omega : rsn.toNat + 2 < 2 ^ 64)]
            exact idx_mul4_div4 (by wnf_omega)
          have hsz_mul4 : ((rsn.setWidth 64 + 2#64) * 4#64).toNat / 4 = rsn.toNat + 2 := by
            rw [BitVec.toNat_mul, bv32_zext_add2_toNat]; exact idx_mul4_div4 (by wnf_omega)
          have hsz_mod4 : ((rsn.setWidth 64 + 2#64) * 4#64).toNat % 4 = 0 :=
            bv64_mul4_mod4 (by rw [bv32_zext_add2_toNat]; wnf_omega)
          dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              let sz := ar[rsn.toNat + 2]'(by rw [har0]; wnf_omega)
              refine wp_join_group (ts := [])
                (fun () m' => RsnInv hp h h1 lvl ar Rest m')
                (fun _ ⟨⟩ m' hst => by rw [Blocks.get_here]; exact hJ34 () m' hst)
                (fun J40 hJ40 => ?_)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hfit : rsn.toNat + 3 + sz.toNat ≤ h.arena_len.toNat := by
                      have h1' : (rsn.toNat + BitVec.toNat (3#64) +
                          (ar[rsn.toNat + 2]'(by rw [har0]; wnf_omega)).toNat) % 2 ^ 64 ≤
                          h_i.arena_len.toNat := by assumption
                      have := rsn.isLt; have := sz.isLt
                      have hal_nat : h_i.arena_len.toNat = h.arena_len.toNat :=
                        congrArg BitVec.toNat hal_i
                      change (rsn.toNat + 3 + sz.toNat) % 2 ^ 64 ≤ h_i.arena_len.toNat at h1'
                      rw [hal_nat] at h1'
                      wnf_omega
                    have htk_hdr : h_i.set_search_ticks (h_i.search_ticks + 1) =
                        analyzeReasonsHdr h1 mcl_i (tk_i + 1) := by
                      rw [← hh_i, analyzeReasonsHdr_set_ticks]; rfl
                    refine wp_loop_inv (ts := [i32])
                      (fun (j, ()) mj => j.toNat ≤ sz.toNat ∧
                        RsnInv hp h h1 lvl ar Rest mj)
                      (fun (j, ()) _ => sz.toNat - j.toNat) ?_ ?_
                    · intro _ _
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine ⟨Nat.zero_le _, mcl_i, tk_i + 1, mrk_i, ws1_i, hml_i, hwl_i,
                            anaMarksCov_congr_hdr (h := h_i)
                              (h' := analyzeReasonsHdr h1 mcl_i (tk_i + 1))
                              (by rw [← hh_i]; rfl) (by rw [← hh_i]; rfl) (by rw [← hh_i]; rfl)
                              hcov_i, ?_⟩
                          rw [← htk_hdr]; framecalc
                    · rintro _ ⟨j, ⟨⟩⟩ mj ⟨hj_le, mcl_j, tk_j, mrk_j, ws1_j, hml_j, hwl_j,
                          hcov_j, hmj⟩ _
                      rw [Blocks.get_here]; dsimp only
                      generalize hh_j : analyzeReasonsHdr h1 mcl_j tk_j = h_j at hcov_j hmj
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hj_lt : j.toNat < sz.toNat := by
                              have h1' : j.toNat < (ar[rsn.toNat + 2]'(by
                                  rw [har0]; wnf_omega)).toNat := by
                                assumption
                              exact h1'
                            have hj_ar : (rsn.setWidth 64 + 3#64 + j.setWidth 64).toNat <
                                ar.length := by
                              rw [bv32_zext_add3_add_toNat, har0]; wnf_omega
                            have hj_mul4 : ((rsn.setWidth 64 + 3#64 + j.setWidth 64) *
                                4#64).toNat / 4 = rsn.toNat + 3 + j.toNat := by
                              rw [BitVec.toNat_mul, bv32_zext_add3_add_toNat]
                              exact idx_mul4_div4 (by wnf_omega)
                            have hj_mod4 : ((rsn.setWidth 64 + 3#64 + j.setWidth 64) *
                                4#64).toNat % 4 = 0 :=
                              bv64_mul4_mod4 (by rw [bv32_zext_add3_add_toNat]; wnf_omega)
                            dsimp only
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_group (ts := [])
                                  (fun () mj' => RsnInv hp h h1 lvl ar Rest mj') ?_ ?_
                                · rintro _ ⟨⟩ mj' hst'
                                  rw [Blocks.get_here]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      have hj1 : (j + 1).toNat = j.toNat + 1 :=
                                        bv32_add1_toNat hj_lt sz.isLt
                                      wnf_omega
                                    ftactic =>
                                      have hj1 : (j + 1).toNat = j.toNat + 1 :=
                                        bv32_add1_toNat hj_lt sz.isLt
                                      exact ⟨by wnf_omega, hst'⟩
                                · intro J52 hJ52
                                  exact reasons_push_ov_wp hmv_lt hcv_le hlvl0 hfr1
                                    (rsnInv_to_pushInv ⟨mcl_j, tk_j, mrk_j, ws1_j, hml_j, hwl_j,
                                      hh_j ▸ hcov_j, hh_j ▸ hmj⟩)
                                    (fun m' hst => hJ52 () m' (pushInv_to_rsnInv hst))
                        · ftactic =>
                            exact ⟨mcl_j, tk_j, mrk_j, ws1_j, hml_j, hwl_j, hh_j ▸ hcov_j,
                              hh_j ▸ hmj⟩
                        · ftactic =>
                            exact ⟨mcl_j, tk_j, mrk_j, ws1_j, hml_j, hwl_j, hh_j ▸ hcov_j,
                              hh_j ▸ hmj⟩
                · ftactic =>
                    exact ⟨mcl_i, tk_i, mrk_i, ws1_i, hml_i, hwl_i, hh_i ▸ hcov_i, hh_i ▸ hmi⟩
                · ftactic =>
                    exact ⟨mcl_i, tk_i, mrk_i, ws1_i, hml_i, hwl_i, hh_i ▸ hcov_i, hh_i ▸ hmi⟩
      · ftactic =>
          exact ⟨mcl_i, tk_i, mrk_i, ws1_i, hml_i, hwl_i, hh_i ▸ hcov_i, hh_i ▸ hmi⟩
      · ftactic =>
          exact ⟨mcl_i, tk_i, mrk_i, ws1_i, hml_i, hwl_i, hh_i ▸ hcov_i, hh_i ▸ hmi⟩
  · intro _ _
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_join_group (ts := [])
            (fun () m'' => RsnInv hp h h1 lvl ar Rest m'')
            (fun _ ⟨⟩ m'' hst => by rw [Blocks.get_here]; exact hJrs m'' hst)
            (fun J38 hJ38 => reasons_push_ov_wp hmv_lt hcv_le hlvl0 hfr1
              (rsnInv_to_pushInv hinv_i)
              (fun m' hst => hJ38 () m' (pushInv_to_rsnInv hst)))
      · ftactic => rfl
      · ftactic => rfl

private theorem reasons_rsn_body_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {hp : BitVec 64} {h h1 : FullHdr} {ext ext1 : List (BitVec 64)}
    {mrk : List (BitVec 8)} {lvl rsns tmp ar ws1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {lim : BitVec 64} {rsn : BitVec 32} {mi : Mem 64} {Jrs : Cont []}
    (hF : ∀ hp h h', RestoreBumpHdrFrame h h' → F hp h = F hp h')
    (hpre : AnalyzeReasonsPre hp h ext mrk lvl rsns tmp ar ws1)
    (hfr1 : RestoreBumpHdrFrame h h1)
    (hinv_i : ReasonsAllowInv F hp h h1 ext1 lvl rsns tmp ar R mi)
    (hJrs : ∀ m', ReasonsAllowInv F hp h h1 ext1 lvl rsns tmp ar R m' → Jrs () m') :
    wp Γ Q X (arRsnBodyExpr hp h.mark h.work_stk1 h.level h.arena h.cur_vars lim rsn Jrs) mi :=
  reasons_rsn_body_wp_core hpre.arena_len_le hpre.ar_len hpre.max_vars_lt hpre.cur_vars_le
    hpre.lvl_len hfr1 (allowInv_to_rsnInv hF hfr1 hinv_i)
    (fun m' hst => hJrs m' (rsnInv_to_allowInv hF hfr1 hst))

private noncomputable def arMarkStepExpr {V : Ty → Type} {C : List Ty → Type}
    (pMrk pAna cv w : V i64) (av : V i32) (J : C [i64]) : Expr V C [] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .let_ (Op.mk (.zext 32 64) (.var av, ())) fun p1 =>
  .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p1.fst, .var cv, ())) fun p2 =>
  .jnz (.var p2.fst)
    (.let_ (Op.mk (.zext 32 64) (.var av, ())) fun p3 =>
     .let_ (op64 (.add i64) (.var pMrk) (.var p3.fst)) fun p4 =>
     .load i8 (.var p4.fst) fun ld =>
     .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun p5 =>
     .let_ (Op.mk (.zext 8 32) (.var ld, ())) fun p6 =>
     .let_ (Op.mk (.zext 8 32) (.var p5.fst, ())) fun p7 =>
     .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p6.fst, .var p7.fst, ())) fun p8 =>
     .jnz (.var p8.fst)
       (.let_ (Op.mk (.zext 32 64) (.var av, ())) fun p9 =>
        .let_ (op64 (.add i64) (.var pMrk) (.var p9.fst)) fun p10 =>
        .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun p11 =>
        .store (.var p11.fst) (.var p10.fst)
          (.let_ (op64 (.mul i64) (.var w) (.imm 4)) fun p12 =>
           .let_ (op64 (.add i64) (.var pAna) (.var p12.fst)) fun p13 =>
           .store (.var av) (.var p13.fst)
             (.let_ (op64 (.add i64) (.var w) (.imm 1)) fun w1 =>
              .jump J (.var w1.fst, ()))))
       (.jump J (.var w, ())))
    (.jump J (.var w, ()))

private theorem reasons_mark_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {h : FullHdr} {mrk1 : List (BitVec 8)} {ws1_1 : List (BitVec 32)}
    {Rest : Mem 64 → Prop} {w : BitVec 64} {av : BitVec 32} {ml : Mem 64} {J : Cont [i64]}
    (hmv_lt : h.max_vars.toNat < 2 * 2 ^ 28)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hml1 : mrk1.length = h.max_vars.toNat) (hwl1 : ws1_1.length = 2 * h.max_vars.toNat)
    (hcov1 : AnaMarksCov (h.set_min_clr_len w) mrk1 ws1_1)
    (hm : (array (t := i8) h.mark mrk1 ⋆ array (t := i32) h.work_stk1 ws1_1 ⋆ Rest) ml)
    (hJ : ∀ w' mrk' ws1' ml',
      mrk'.length = h.max_vars.toNat → ws1'.length = 2 * h.max_vars.toNat →
      AnaMarksCov (h.set_min_clr_len w') mrk' ws1' →
      (array (t := i8) h.mark mrk' ⋆ array (t := i32) h.work_stk1 ws1' ⋆ Rest) ml' →
      J (w', ()) ml') :
    wp Γ Q X (arMarkStepExpr h.mark h.work_stk1 h.cur_vars w av J) ml := by
  dsimp only [arMarkStepExpr]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i pk_m hpm hpk_m _
        have hav_lt : av.toNat < h.cur_vars.toNat := by
          have h1 : av.toNat % 2 ^ 64 < h.cur_vars.toNat := by assumption
          have := av.isLt; wnf_omega
        have hav_ml : av.toNat < mrk1.length := by wnf_omega
        have hmrk_eq0 : mrk1[av.toNat]?.getD 0#8 = 0#8 := by
          have h1 : BitVec.setWidth 32 (mrk1[av.toNat]'hav_ml) = 0#32 := by assumption
          rw [List.getElem?_eq_getElem hav_ml, Option.getD_some]
          exact (bv8_zext32_eq0_iff _).mp h1
        have hpush := reasons_push_cov hmv_lt hcv_le (h_a := h.set_min_clr_len w) ⟨rfl, rfl, rfl⟩
          hml1 hwl1 hcov1 hav_lt hmrk_eq0
        have hw_lt : w.toNat < h.cur_vars.toNat := hpush.1
        have hw_ws1 : w.toNat < ws1_1.length := by wnf_omega
        dsimp only
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i pk_w hpw hpk_w _
            refine hJ (w + 1) pk_m pk_w _ (hpk_m.trans hml1) (hpk_w.trans hwl1) ?_ (by framecalc)
            rw [hpm, hpw]
            have hcov2 := hpush.2
            have hsh :
                (h.set_min_clr_len w).set_min_clr_len ((h.set_min_clr_len w).min_clr_len + 1) =
                h.set_min_clr_len (w + 1) := by cases h; rfl
            have hmw : (h.set_min_clr_len w).min_clr_len = w := rfl
            rw [hsh, hmw] at hcov2; exact hcov2
    · ftactic => exact hJ w mrk1 ws1_1 ml hml1 hwl1 hcov1 hm
    · ftactic => exact hJ w mrk1 ws1_1 ml hml1 hwl1 hcov1 hm

private noncomputable def arTmpStepExpr {V : Ty → Type} {C : List Ty → Type}
    (pMrk pLvl pAna cv w : V i64) (tv : V i32) (J : C [i64]) : Expr V C [] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .let_ (Op.mk (.zext 32 64) (.var tv, ())) fun p1 =>
  .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p1.fst, .var cv, ())) fun p2 =>
  .jnz (.var p2.fst)
    (.let_ (Op.mk (.zext 32 64) (.var tv, ())) fun p3 =>
     .let_ (op64 (.mul i64) (.var p3.fst) (.imm 4)) fun p4 =>
     .let_ (op64 (.add i64) (.var pLvl) (.var p4.fst)) fun p5 =>
     .load i32 (.var p5.fst) fun lval =>
     .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var lval, .imm 0, ())) fun p6 =>
     .jnz (.var p6.fst)
       (.let_ (Op.mk (.zext 32 64) (.var tv, ())) fun p7 =>
        .let_ (op64 (.add i64) (.var pMrk) (.var p7.fst)) fun p8 =>
        .load i8 (.var p8.fst) fun ld =>
        .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun p9 =>
        .let_ (Op.mk (.zext 8 32) (.var ld, ())) fun p10 =>
        .let_ (Op.mk (.zext 8 32) (.var p9.fst, ())) fun p11 =>
        .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p10.fst, .var p11.fst, ())) fun p12 =>
        .jnz (.var p12.fst)
          (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var w, .var cv, ())) fun p13 =>
           .jnz (.var p13.fst)
             (.let_ (Op.mk (.zext 32 64) (.var tv, ())) fun p14 =>
              .let_ (op64 (.add i64) (.var pMrk) (.var p14.fst)) fun p15 =>
              .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun p16 =>
              .store (.var p16.fst) (.var p15.fst)
                (.let_ (op64 (.mul i64) (.var w) (.imm 4)) fun p17 =>
                 .let_ (op64 (.add i64) (.var pAna) (.var p17.fst)) fun p18 =>
                 .store (.var tv) (.var p18.fst)
                   (.let_ (op64 (.add i64) (.var w) (.imm 1)) fun w1 =>
                    .jump J (.var w1.fst, ()))))
             (.jump J (.var w, ())))
          (.jump J (.var w, ())))
       (.jump J (.var w, ())))
    (.jump J (.var w, ()))

private theorem reasons_tmp_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {h : FullHdr} {mrk2 : List (BitVec 8)} {lvl ws1_2 : List (BitVec 32)}
    {Rest : Mem 64 → Prop} {w2 : BitVec 64} {tv : BitVec 32} {m2 : Mem 64} {J : Cont [i64]}
    (hmv_lt : h.max_vars.toNat < 2 * 2 ^ 28)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hlvl0 : lvl.length = h.max_vars.toNat)
    (hml2 : mrk2.length = h.max_vars.toNat) (hwl2 : ws1_2.length = 2 * h.max_vars.toNat)
    (hcov2 : AnaMarksCov (h.set_min_clr_len w2) mrk2 ws1_2)
    (hm : (array (t := i8) h.mark mrk2 ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.work_stk1 ws1_2 ⋆ Rest) m2)
    (hJ : ∀ w' mrk' ws1' m',
      mrk'.length = h.max_vars.toNat → ws1'.length = 2 * h.max_vars.toNat →
      AnaMarksCov (h.set_min_clr_len w') mrk' ws1' →
      (array (t := i8) h.mark mrk' ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.work_stk1 ws1' ⋆ Rest) m' →
      J (w', ()) m') :
    wp Γ Q X (arTmpStepExpr h.mark h.level h.work_stk1 h.cur_vars w2 tv J) m2 := by
  dsimp only [arTmpStepExpr]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i pk_m hpm hpk_m _ _ pk_w hpw hpk_w _
        have htv_lt : tv.toNat < h.cur_vars.toNat := by
          have h1 : tv.toNat % 2 ^ 64 < h.cur_vars.toNat := by assumption
          have := tv.isLt; wnf_omega
        have htv_ml : tv.toNat < mrk2.length := by wnf_omega
        have hmrk_eq0 : mrk2[tv.toNat]?.getD 0#8 = 0#8 := by
          have h1 : BitVec.setWidth 32 (mrk2[tv.toNat]'htv_ml) = 0#32 := by assumption
          rw [List.getElem?_eq_getElem htv_ml, Option.getD_some]
          exact (bv8_zext32_eq0_iff _).mp h1
        have hpush := reasons_push_cov hmv_lt hcv_le (h_a := h.set_min_clr_len w2) ⟨rfl, rfl, rfl⟩
          hml2 hwl2 hcov2 htv_lt hmrk_eq0
        have hw2_lt : w2.toNat < h.cur_vars.toNat := hpush.1
        refine hJ (w2 + 1) pk_m pk_w _ (hpk_m.trans hml2) (hpk_w.trans hwl2) ?_ (by framecalc)
        rw [hpm, hpw]
        have hcov3 := hpush.2
        have hsh : (h.set_min_clr_len w2).set_min_clr_len ((h.set_min_clr_len w2).min_clr_len + 1) =
            h.set_min_clr_len (w2 + 1) := by cases h; rfl
        have hmw : (h.set_min_clr_len w2).min_clr_len = w2 := rfl
        rw [hsh, hmw] at hcov3; exact hcov3
    · ftactic => exact hJ w2 mrk2 ws1_2 m2 hml2 hwl2 hcov2 hm
    · ftactic => exact hJ w2 mrk2 ws1_2 m2 hml2 hwl2 hcov2 hm
    · ftactic => exact hJ w2 mrk2 ws1_2 m2 hml2 hwl2 hcov2 hm
    · ftactic => exact hJ w2 mrk2 ws1_2 m2 hml2 hwl2 hcov2 hm

private noncomputable def arAllowLoopExpr {V : Ty → Type} {C : List Ty → Type}
    (hp pMrk pAna pLvl pTmp pRsn pAr cv tlen_r w2 lim : V i64) (Jpost : C []) : Expr V C [] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .group (sig := [[i64]]) (fun Jloop => .cons (fun (xs : Tup V [i64]) =>
    let i := xs.fst
    .group (sig := [[]]) (fun _ => .cons (fun _ =>
      arRollbackExpr hp pMrk pAna cv w2 lim Jpost) .nil)
      fun Jr =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var i, .var tlen_r, ())) fun p1 =>
      .jnz (.var p1.fst)
        (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun p2 =>
         .load i64 (.var p2.fst) fun mcl =>
         .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var mcl, .var lim, ())) fun p3 =>
         .jnz (.var p3.fst)
           (.let_ (op64 (.mul i64) (.var i) (.imm 4)) fun p4 =>
            .let_ (op64 (.add i64) (.var pTmp) (.var p4.fst)) fun p5 =>
            .load i32 (.var p5.fst) fun raw =>
            .let_ (Op.mk (.lshr i32) (.var raw, .imm 1, ())) fun uv =>
            .group (sig := [[i32]]) (fun _ => .cons (fun (rsn_t : Tup V [i32]) =>
              .group (sig := [[]]) (fun _ => .cons (fun _ =>
                .let_ (op64 (.add i64) (.var i) (.imm 1)) fun i1 =>
                .jump Jloop.fst (.var i1.fst, ())) .nil)
                fun Jrs => arRsnBodyExpr hp pMrk pAna pLvl pAr cv lim rsn_t.fst Jrs.fst) .nil)
              fun Jgot =>
              .let_ (Op.mk (.zext 32 64) (.var uv.fst, ())) fun p6 =>
              .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p6.fst, .var cv, ())) fun p7 =>
              .jnz (.var p7.fst)
                (.let_ (Op.mk (.zext 32 64) (.var uv.fst, ())) fun p8 =>
                 .let_ (op64 (.mul i64) (.var p8.fst) (.imm 4)) fun p9 =>
                 .let_ (op64 (.add i64) (.var pRsn) (.var p9.fst)) fun p10 =>
                 .load i32 (.var p10.fst) fun rsn =>
                 .jump Jgot.fst (.var rsn, ()))
                (.jump Jgot.fst (.imm 4294967295, ())))
           (.jump Jr.fst ()))
        (.jump Jr.fst ())) .nil)
    fun Jloop => .jump Jloop.fst (.imm 0, ())

private theorem reasons_allow_loop_wp {Γ : Env} {Q : Post []} {X : XPost} {exactHdr : Bool}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    {hp : BitVec 64} {h h1 : FullHdr} {ext ext1 : List (BitVec 64)}
    {mrk : List (BitVec 8)} {lvl rsns tmp ar ws1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {mrk2 : List (BitVec 8)} {ws1_2 : List (BitVec 32)}
    {tlen_r w2 : BitVec 64} {m1 : Mem 64} {Jpost : Cont []}
    (hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    (hF : ∀ hp h h', RestoreBumpHdrFrame h h' → F hp h = F hp h')
    (hBumpDelay : Γ.Has "kissat_bump_delay" (reasonsM6CallSpecWith exactHdr F [i64] [] ExtRel))
    (hReduceDelay : Γ.Has "kissat_reduce_delay" (reasonsM6CallSpecWith exactHdr F [i64] [] ExtRel))
    (hpre : AnalyzeReasonsPre hp h ext mrk lvl rsns tmp ar ws1)
    (hout1 : reasonsOutHdrRel exactHdr h h1 w2)
    (hm6_1 : M6Geom hp ext1) (hw2a_01 : ExtRel ext ext1)
    (hml2 : mrk2.length = h.max_vars.toNat) (hwl2 : ws1_2.length = 2 * h.max_vars.toNat)
    (hcov1' : AnaMarksCov h1 mrk2 ws1_2)
    (hm1 : (AnalyzeReasonsMem hp h1 ext1 mrk2 lvl rsns tmp ar ws1_2 ⋆ F hp h1 ⋆ R) m1)
    (htr_le : tlen_r.toNat ≤ h.cur_vars.toNat)
    (hJpost : ∀ mp, ReasonsPostInv exactHdr F ExtRel hp h ext lvl rsns tmp ar R mp → Jpost () mp) :
    wp Γ Q X (arAllowLoopExpr hp h.mark h.work_stk1 h.level h.tmp_lits h.reason h.arena h.cur_vars
      tlen_r w2 (w2 * 10#64) Jpost) m1 := by
  have hfr1 := reasonsOutHdrRel_frame hout1
  have hmv_lt := hpre.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := hpre.cur_vars_le; have hrsn0 := hpre.rsns_len; have htmp0 := hpre.tmp_len_arr
  dsimp only [arAllowLoopExpr]
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) mi => i.toNat ≤ tlen_r.toNat ∧
      ReasonsAllowInv F hp h h1 ext1 lvl rsns tmp ar R mi)
    (fun (i, ()) _ => tlen_r.toNat - i.toNat) ?_ ?_
  · intro _ _
    sym =>
      fsteps_nogrp
      ftactic =>
        have heq1 : analyzeReasonsHdr h1 h1.min_clr_len h1.search_ticks = h1 := by cases h1; rfl
        exact ⟨Nat.zero_le _, h1.min_clr_len, h1.search_ticks, mrk2, ws1_2, hml2, hwl2,
          heq1.symm ▸ hcov1', heq1.symm ▸ hm1⟩
  · rintro _ ⟨i, ⟨⟩⟩ mi ⟨hi_le, mcl_i, tk_i, mrk_i, ws1_i, hml_i, hwl_i, hcov_i, hmi⟩ _
    rw [Blocks.get_here]; dsimp only
    generalize hh_i : analyzeReasonsHdr h1 mcl_i tk_i = h_i at hcov_i hmi
    have hfr_i : RestoreBumpHdrFrame h h_i := hh_i ▸ RestoreBumpHdrFrame.trans hfr1 ⟨rfl, rfl, rfl⟩
    have hp_i := reasons_hdr_ptrs_eq hfr_i
    refine wp_join_group (ts := [])
      (fun () mr => ReasonsAllowInv F hp h h1 ext1 lvl rsns tmp ar R mr)
      (fun _ ⟨⟩ mr hinv_a => by
        rw [Blocks.get_here]
        exact reasons_rollback_wp (ExtRel := ExtRel) (fun {_ _ _} h1 h2 => hExtTrans h1 h2)
          hF hBumpDelay hReduceDelay hpre hout1 hm6_1 hw2a_01 hinv_a hJpost)
      (fun _ _ => ?_)
    have htmp_i : h_i.tmp_lits = h.tmp_lits := hp_i.tmp_lits
    have hrsn_i : h_i.reason = h.reason := hp_i.reason
    dsimp only [AnalyzeReasonsMem] at hmi
    rw [htmp_i, hrsn_i] at hmi
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i.toNat < tlen_r.toNat := by assumption
          have hi_tmp : i.toNat < tmp.length := by wnf_omega
          have hidx_i : i.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i.toNat :=
            idx_mul4_div4 (by wnf_omega)
          refine wp_join_group (ts := [i32]) (fun (_, ()) m' => mi = m') ?_ ?_
          · rintro _ ⟨rsn, ⟨⟩⟩ m' hm'
            subst m'
            rw [Blocks.get_here]
            refine wp_join_group (ts := [])
              (fun () mi' => ReasonsAllowInv F hp h h1 ext1 lvl rsns tmp ar R mi')
              (fun _ ⟨⟩ mi' hst => by
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat_lt hi_lt; wnf_omega
                  ftactic =>
                    have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat_lt hi_lt
                    exact ⟨by wnf_omega, hst⟩)
              (fun Jrs hJrs =>
                reasons_rsn_body_wp hF hpre hfr1
                  ⟨mcl_i, tk_i, mrk_i, ws1_i, hml_i, hwl_i, hh_i ▸ hcov_i, by
                    rw [hh_i]; dsimp only [AnalyzeReasonsMem]; rw [htmp_i, hrsn_i]; exact hmi⟩
                  (fun m' hst => hJrs () m' hst))
          · intro _ _
            sym =>
              fsteps_nogrp
              · ftactic => rfl
              · ftactic => rfl
      · ftactic =>
          refine ⟨mcl_i, tk_i, mrk_i, ws1_i, hml_i, hwl_i, hh_i ▸ hcov_i, ?_⟩
          rw [hh_i]; dsimp only [AnalyzeReasonsMem]; rw [htmp_i, hrsn_i]; exact hmi
      · ftactic =>
          refine ⟨mcl_i, tk_i, mrk_i, ws1_i, hml_i, hwl_i, hh_i ▸ hcov_i, ?_⟩
          rw [hh_i]; dsimp only [AnalyzeReasonsMem]; rw [htmp_i, hrsn_i]; exact hmi

/-! ## 3. Main Framed & Pure WP Theorems -/

public theorem kissat_analyze_reason_side_literals_wp_framed (Γ : Env) (exactHdr : Bool)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hExtRefl : ∀ e, ExtRel e e)
    (hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    (hF : ∀ hp h h', RestoreBumpHdrFrame h h' → F hp h = F hp h')
    (hDelaying : Γ.Has "kissat_delaying" (reasonsM6CallSpecWith exactHdr F [i64] [.bool] ExtRel))
    (hDrAllow : Γ.Has "kissat_decision_rate_allow"
      (reasonsM6CallSpecWith exactHdr F [] [.bool] ExtRel))
    (hBumpDelay : Γ.Has "kissat_bump_delay" (reasonsM6CallSpecWith exactHdr F [i64] [] ExtRel))
    (hReduceDelay : Γ.Has "kissat_reduce_delay"
      (reasonsM6CallSpecWith exactHdr F [i64] [] ExtRel)) :
    ∀ a m Q X, reasonsCallSpecWith exactHdr F ExtRel a m Q X →
      Func.wp Γ kissat_analyze_reason_side_literals_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, mrk, lvl, rsns, tmp, ar, ws1, R, hpre, hm, hQ⟩
  have hmv_lt := hpre.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := hpre.cur_vars_le
  have hmrk0 := hpre.mrk_len; have hlvl0 := hpre.lvl_len; have hrsn0 := hpre.rsns_len
  have htmp0 := hpre.tmp_len_arr; have hws10 := hpre.ws1_len
  let RestLoop : Mem 64 → Prop :=
    array64 (hp - 2304#64) ext ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.arena ar ⋆ F hp h ⋆ R
  let LoopState : BitVec 64 → Mem 64 → Prop := fun w ml =>
    ∃ (mrk1 : List (BitVec 8)) (ws1_1 : List (BitVec 32)),
      mrk1.length = h.max_vars.toNat ∧ ws1_1.length = 2 * h.max_vars.toNat ∧
      AnaMarksCov (h.set_min_clr_len w) mrk1 ws1_1 ∧
      (Eq (h.toBytes.At hp) ⋆ array (t := i8) h.mark mrk1 ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.work_stk1 ws1_1 ⋆ RestLoop) ml
  unfold Func.wp kissat_analyze_reason_side_literals_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hpnz : h.probing ≠ 0#64 := by assumption
        have hout : reasonsOutHdrRel exactHdr h h h.min_clr_len := by
          cases exactHdr
          · exact ⟨RestoreBumpHdrFrame.refl h, rfl⟩
          · exact ⟨h.search_ticks, by cases h; rfl⟩
        exact hQ h h.min_clr_len ext mrk ws1 m hout
          ⟨hpre.m6, hExtRefl ext, rfl, rfl, hpre.min_clr_len_le, hpre.mrk_zero,
            fun h0 => absurd h0 hpnz, fun _ => rfl⟩ hm
    · ftactic =>
        have hprob0 : h.probing = 0#64 := by assumption
        refine wp_join_group (ts := [i64])
          (fun (ana_n, ()) m1 => ana_n.toNat ≤ h.cur_vars.toNat ∧ m1 = m) ?_ ?_
        · rintro _ ⟨ana_n, ⟨⟩⟩ _ ⟨hana_le, rfl⟩
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_loop_inv (ts := [i64, i64])
                (fun (w, k, ()) ml => k.toNat ≤ ana_n.toNat ∧ LoopState w ml)
                (fun (_, k, ()) _ => ana_n.toNat - k.toNat) ?_ ?_
              · intro _ _
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine ⟨Nat.zero_le _, mrk, ws1, hmrk0, hws10,
                      anaMarksCov_empty hpre.mrk_zero rfl, ?_⟩
                    dsimp only [RestLoop]; framecalc
              · rintro _ ⟨w, k, ⟨⟩⟩ ml ⟨hk_le, mrk1, ws1_1, hml1, hwl1, hcov1, hm1⟩ _
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hk_lt : k.toNat < ana_n.toNat := by assumption
                      have hk_ws1 : k.toNat < ws1_1.length := by wnf_omega
                      have hidx_k : k.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = k.toNat :=
                        idx_mul4_div4 (by wnf_omega)
                      refine wp_join_group (ts := [i64]) (fun (w', ()) m2 => LoopState w' m2) ?_ ?_
                      · rintro _ ⟨w', ⟨⟩⟩ m2 hst2
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_toNat_lt hk_lt
                            wnf_omega
                          ftactic =>
                            have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_toNat_lt hk_lt
                            exact ⟨by wnf_omega, hst2⟩
                      · intro _ hJ
                        refine reasons_mark_step_wp hmv_lt hcv_le hml1 hwl1 hcov1
                          (Rest := Eq (h.toBytes.At hp) ⋆ array (t := i32) h.level lvl ⋆
                            array (t := i32) h.tmp_lits tmp ⋆ RestLoop)
                          (by framecalc)
                          fun w' mrk' ws1' ml' hml' hwl' hcov' hm' => by
                            refine hJ (w', ()) ml' ⟨mrk', ws1', hml', hwl', hcov', ?_⟩
                            framecalc
                  · ftactic =>
                      refine wp_join_group (ts := [i64]) (fun (w2, ()) m2 => LoopState w2 m2) ?_ ?_
                      · rintro _ ⟨w2, ⟨⟩⟩ m2 ⟨mrk2, ws1_2, hml2, hwl2, hcov2, hm2⟩
                        rw [Blocks.get_here]; dsimp only
                        dsimp only [RestLoop] at hm2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hw2_0 : w2 = 0#64 := by assumption
                              subst hw2_0
                              let h1 := h.set_min_clr_len 0#64
                              refine hQ h1 0#64 ext mrk2 ws1_2 _
                                (reasonsOutHdrRel_of_set_mcl exactHdr h 0#64)
                                ⟨hpre.m6, hExtRefl ext, hml2.trans hmrk0.symm,
                                  hwl2.trans hws10.symm,
                                  by change (0#64 : BitVec 64).toNat ≤ _; exact Nat.zero_le _,
                                  (mrkZero_of_anaMarksCov_zero (h := h.set_min_clr_len 0#64)
                                    hcov2 rfl),
                                  fun _ => ⟨by change (0#64 : BitVec 64).toNat ≤ _
                                               exact Nat.zero_le _,
                                    fun k hk => by change k < 0 at hk; wnf_omega⟩,
                                  fun hne => absurd hprob0 hne⟩ ?_
                              rw [← hF hp h h1 ⟨rfl, rfl, rfl⟩]
                              dsimp only [AnalyzeReasonsMem, h1]; framecalc
                          · ftactic =>
                              refine wp_join_group (ts := [])
                                (fun () mp =>
                                  ReasonsPostInv exactHdr F ExtRel hp h ext lvl rsns tmp ar R mp)
                                (fun _ ⟨⟩ mp hpost => by
                                  rw [Blocks.get_here]
                                  exact reasons_clear_wp hpre hprob0 hpost hQ)
                                (fun Jpost hJpost => ?_)
                              let h_w2 := h.set_min_clr_len w2
                              have hw2_cv : w2.toNat ≤ h.cur_vars.toNat := hcov2.1
                              have hb_w2 := reasonsBounds_of_frame hpre (h' := h_w2) ⟨rfl, rfl, rfl⟩
                                hpre.m6 hml2 hwl2
                                (show h_w2.min_clr_len.toNat ≤ h.max_vars.toNat from
                                  Nat.le_trans hw2_cv hcv_le)
                              refine wp_call_of_spec _ _ (hDelaying (hp, 0#64, ()) _ _ X ?_)
                              refine ⟨h_w2, ext, mrk2, lvl, rsns, tmp, ar, ws1_2, R, hb_w2, ?_,
                                fun ⟨dl, ⟨⟩⟩ h0 ext0 m0 hr0 hm6_0 hw2a_0 hm0 => ?_⟩
                              · rw [← hF hp h h_w2 ⟨rfl, rfl, rfl⟩]
                                dsimp only [AnalyzeReasonsMem, h_w2]; framecalc
                              · have hout0 := reasonsOutHdrRel_trans_call
                                  (reasonsOutHdrRel_of_set_mcl exactHdr h w2) hr0
                                have hfr0 := reasonsOutHdrRel_frame hout0
                                have hp0 := reasons_hdr_ptrs_eq hfr0
                                have hcov0 := anaMarksCov_congr_hdr (h := h_w2) (h' := h0)
                                  hp0.max_vars hp0.cur_vars
                                  (reasonsOutHdrRel_mcl hout0) hcov2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact ⟨h0, ext0, mrk2, ws1_2,
                                        (reasonsOutHdrRel_mcl hout0).symm ▸ hout0,
                                        hm6_0, hw2a_0, hml2, hwl2, hcov0, hm0⟩
                                  · ftactic =>
                                      have hb0 := reasonsBounds_of_frame hpre hfr0 hm6_0 hml2 hwl2
                                        ((reasonsOutHdrRel_mcl hout0).symm ▸
                                          Nat.le_trans hw2_cv hcv_le)
                                      refine wp_call_of_spec _ _ (hDrAllow (hp, ()) m0 _ X ?_)
                                      refine ⟨h0, ext0, mrk2, lvl, rsns, tmp, ar, ws1_2, R, hb0,
                                        hm0, fun ⟨allow, ⟨⟩⟩ h1 ext1 m1 hr1 hm6_1 hw2a_1 hm1 => ?_⟩
                                      have hout1 := reasonsOutHdrRel_trans_call hout0 hr1
                                      have hfr1 := reasonsOutHdrRel_frame hout1
                                      have hp1 := reasons_hdr_ptrs_eq hfr1
                                      have hw2a_01 := hExtTrans hw2a_0 hw2a_1
                                      have hcov1' := anaMarksCov_congr_hdr (h := h_w2) (h' := h1)
                                        hp1.max_vars hp1.cur_vars
                                        (reasonsOutHdrRel_mcl hout1) hcov2
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            refine wp_join_group (ts := [i64])
                                              (fun (tlen_r, ()) mt =>
                                                tlen_r.toNat ≤ h.cur_vars.toNat ∧ mt = m1) ?_ ?_
                                            · rintro _ ⟨tlen_r, ⟨⟩⟩ _ ⟨htr_le, rfl⟩
                                              rw [Blocks.get_here]; dsimp only
                                              exact reasons_allow_loop_wp (ExtRel := ExtRel)
                                                (fun {_ _ _} h1 h2 => hExtTrans h1 h2) hF
                                                hBumpDelay hReduceDelay hpre hout1 hm6_1 hw2a_01
                                                hml2 hwl2 hcov1' hm1 htr_le
                                                (fun mp hpp => hJpost () mp hpp)
                                            · intro _ _
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic => exact ⟨Nat.le_refl _, rfl⟩
                                                · ftactic =>
                                                    have hle : h1.tmp_len.toNat ≤
                                                        h.cur_vars.toNat := by
                                                      have h1' : ¬ h.cur_vars < h1.tmp_len := by
                                                        assumption
                                                      wnf_omega
                                                    exact ⟨hle, rfl⟩
                                        · ftactic =>
                                            exact ⟨h1, ext1, mrk2, ws1_2,
                                              (reasonsOutHdrRel_mcl hout1).symm ▸ hout1,
                                              hm6_1, hw2a_01, hml2, hwl2, hcov1', hm1⟩
                      · intro _ _
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have htlen_le : h.tmp_len.toNat ≤ h.cur_vars.toNat := by assumption
                              refine wp_loop_inv (ts := [i64, i64])
                                (fun (w2, ti, ()) m2 => ti.toNat ≤ h.tmp_len.toNat ∧
                                  LoopState w2 m2)
                                (fun (_, ti, ()) _ => ti.toNat) ?_ ?_
                              · intro _ _
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact ⟨Nat.le_refl _, mrk1, ws1_1, hml1, hwl1, hcov1, hm1⟩
                              · rintro _ ⟨w2, ti, ⟨⟩⟩ m2 ⟨hti_le, mrk2, ws1_2, hml2, hwl2, hcov2,
                                  hm2⟩ _
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hti_pos : 0 < ti.toNat := by
                                        have h1 : (0#64 : BitVec 64).toNat < ti.toNat := by
                                          assumption
                                        exact h1
                                      have hti1_to : (ti - 1#64).toNat = ti.toNat - 1 :=
                                        bv64_sub1_toNat_of_pos hti_pos
                                      have hti1_lt : (ti - 1#64).toNat < h.tmp_len.toNat :=
                                        hti1_to ▸ Nat.lt_of_lt_of_le
                                          (Nat.sub_lt hti_pos Nat.one_pos) hti_le
                                      have hti1_tmp : (ti - 1#64).toNat < tmp.length := by
                                        rw [htmp0]; exact Nat.lt_of_lt_of_le hti1_lt hpre.tmp_len_le
                                      have hidx_ti :
                                          (ti - 1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                            (ti - 1#64).toNat := by
                                        have hbound : (ti - 1#64).toNat < 2 * 2 ^ 28 :=
                                          Nat.lt_of_lt_of_le hti1_lt
                                            (Nat.le_trans hpre.tmp_len_le (Nat.le_of_lt hmv_lt))
                                        exact idx_mul4_div4 (Nat.lt_of_le_of_lt
                                          (Nat.mul_le_mul_left 4 (Nat.le_of_lt hbound))
                                          (by decide : 4 * (2 * 2 ^ 28) < 2 ^ 64))
                                      refine wp_join_group (ts := [i64])
                                        (fun (w3, ()) m3 => LoopState w3 m3) ?_ ?_
                                      · rintro _ ⟨w3, ⟨⟩⟩ m3 hst3
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            have hti1 : (ti - 1).toNat = ti.toNat - 1 := hti1_to
                                            rw [hti1]; exact Nat.sub_lt hti_pos Nat.one_pos
                                          ftactic =>
                                            have hti1 : (ti - 1).toNat = ti.toNat - 1 := hti1_to
                                            rw [hti1]
                                            exact ⟨Nat.le_trans (Nat.sub_le _ _) hti_le, hst3⟩
                                      · intro _ hJ
                                        refine reasons_tmp_step_wp hmv_lt hcv_le hlvl0 hml2 hwl2
                                          hcov2 (Rest := Eq (h.toBytes.At hp) ⋆
                                            array (t := i32) h.tmp_lits tmp ⋆ RestLoop)
                                          (by framecalc)
                                          fun w' mrk' ws1' m' hml' hwl' hcov' hm' => by
                                            refine hJ (w', ()) m'
                                              ⟨mrk', ws1', hml', hwl', hcov', ?_⟩
                                            framecalc
                                  · ftactic => exact ⟨mrk2, ws1_2, hml2, hwl2, hcov2, hm2⟩
                          · ftactic => exact ⟨mrk1, ws1_1, hml1, hwl1, hcov1, hm1⟩
        · intro _ _
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨Nat.le_refl _, rfl⟩
            · ftactic =>
                have hle : h.res_sz.toNat ≤ h.cur_vars.toNat := by
                  have h1 : ¬ h.cur_vars < h.res_sz := by assumption
                  wnf_omega
                exact ⟨hle, rfl⟩

public theorem kissat_analyze_reason_side_literals_wp (Γ : Env)
    (hDelaying : Γ.Has "kissat_delaying" (m6DelayW2aSpec [i64] [.bool]))
    (hDrAllow : Γ.Has "kissat_decision_rate_allow" (m6DelayW2aSpec [] [.bool]))
    (hBumpDelay : Γ.Has "kissat_bump_delay" (m6DelayW2aSpec [i64] []))
    (hReduceDelay : Γ.Has "kissat_reduce_delay" (m6DelayW2aSpec [i64] [])) :
    ∀ a m Q X, Spec.Analyze.analyzeReasonsSpec a m Q X →
      Func.wp Γ kissat_analyze_reason_side_literals_body a m Q X :=
  fun a m Q X hs =>
    kissat_analyze_reason_side_literals_wp_framed Γ true analyzeEmpFrame (ExtRel := M6ExtW2aRel)
      M6ExtW2aRel.refl M6ExtW2aRel.trans (fun _ _ _ _ => rfl)
      (hDelaying.of_le reasonsM6CallSpecWith_of_spec)
      (hDrAllow.of_le reasonsM6CallSpecWith_of_spec)
      (hBumpDelay.of_le reasonsM6CallSpecWith_of_spec)
      (hReduceDelay.of_le reasonsM6CallSpecWith_of_spec)
      a m Q X (analyzeReasonsSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
