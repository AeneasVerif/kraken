/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.ReductionHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.kissat_transitive_sort_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_reduction
public import LeanQbe.T.Examples.Kissat.Src.Transitive
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch

/-!
# Soundness Proof for `kissat_transitive_reduction`
(`Proofs.Transitive.kissat_transitive_reduction`)

Proves `kissat_transitive_reduction_wp_ctx` (`TransRedCtxOk Ctx` ->
`transitiveReductionCtxSpec Ctx`) and `kissat_transitive_reduction_wp` (`EmpCtx` ->
`Spec.Transitive.transitiveReductionSpec`) for
`Src.Transitive.kissat_transitive_reduction_body` via FrameCalc
(`set_option framecalc.check true`, `0` `Proof.*` imports, `0` module-wide `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Transitive

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Transitive
open LeanQbe.T.Examples.Kissat.Src.Transitive

/-! ## 1. Candidate Collection & Sort (`trRedCollectSortExpr`) -/

private abbrev trRedCollectSortExpr (V : Ty → Type) (L : List Ty → Type)
    (k_done : V i64 → Expr V L [i64]) (hp ld ld_3 ld_5 : V i64) : Expr V L [i64] :=
  Expr.group (fun (Js_c : Tup L [[i64, i64]]) => Blocks.cons (fun (p_13 : Tup V [i64, i64]) =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 .bool rfl
        args := (Arg.var p_13.snd.fst, Arg.var ld, ()) } fun p_14 =>
    Expr.jnz (Arg.var p_14.fst) (
      Expr.group (fun (_Js : Tup L [[i64]]) => Blocks.cons (fun (p : Tup V [i64]) =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64
            args := (Arg.var p_13.snd.fst, Arg.imm 1, ()) } fun p_15 =>
        Expr.jump Js_c.fst (Arg.var p.fst, Arg.var p_15.fst, ())) Blocks.nil) fun Js =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64
          args := (Arg.var p_13.snd.fst, Arg.imm 4, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_3, Arg.var p.fst, ()) }
        fun p =>
      Expr.load i32 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var ld, Arg.imm 1, ()) }
        fun p =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 .bool rfl
          args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
      Expr.jnz (Arg.var p.fst) (
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_13.fst, Arg.imm 4, ()) }
          fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64
            args := (Arg.var ld_5, Arg.var p.fst, ()) } fun p =>
        Expr.let_
          { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p_13.snd.fst, ()) }
          fun p_15 =>
        Expr.store (Arg.var p_15.fst) (Arg.var p.fst) (
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_13.fst, Arg.imm 1, ()) }
          fun p =>
        Expr.jump Js.fst (Arg.var p.fst, ())))
        (Expr.jump Js.fst (Arg.var p_13.fst, ()))) (
      Expr.group (fun (_Js : Tup L [[]]) => Blocks.cons (fun (_p_15 : Tup V []) =>
        k_done p_13.fst) Blocks.nil) fun Js =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl
          args := (Arg.var p_13.fst, Arg.imm 1, ()) } fun p_15 =>
      Expr.jnz (Arg.var p_15.fst)
        (Expr.call (as := [i64, i64]) (bs := []) "kissat_transitive_sort_candidates"
          (Arg.var hp, Arg.var p_13.fst, ()) fun _p =>
          Expr.jump Js.fst ())
        (Expr.jump Js.fst ()))) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ())

private theorem tr_red_collect_sort_wp {Γ : Env}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransRedCtxOk Ctx)
    (hSort : Γ.Has "kissat_transitive_sort_candidates" (transitiveSortCandidatesCtxSpec Ctx))
    {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_c : FullHdr} {ext0 : List (BitVec 64)} {vs_c : ArrVals}
    {k_done : BitVec 64 → Expr Val Cont [i64]}
    {R_ctx_c R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m_c : Mem 64}
    (_hfr : TransRedLoopFrame h0 h_c) (hb : DenseHdrBounds h_c)
    (hl : ArrLensOk h_c transReductionArrs vs_c)
    (hw : CoreWitnessInv F0 F_cur h_c vs_c)
    (hwat : h_c.oom = 0#64 → DenseWatchLargeOk h_c vs_c)
    (hcv_eq : h_c.cur_vars = h0.cur_vars)
    (hflg_eq : h_c.flags = h0.flags)
    (hws1_eq : h_c.work_stk1 = h0.work_stk1)
    (hcx : Ctx hp h_c vs_c R_ctx_c) (hm : RedMem hp h_c ext0 vs_c R_ctx_c R m_c)
    (hDone : ∀ pn_bv ws1' ws2' m',
      pn_bv.toNat ≤ h_c.cur_vars.toNat →
      ws1'.length = vs_c.work_stk1.length →
      ws2'.length = vs_c.work_stk2.length →
      (∀ idx < pn_bv.toNat, (ws1'[idx]?.getD 0#32).toNat < h_c.cur_vars.toNat) →
      RedMem hp h_c ext0 ((vs_c.set .work_stk1 ws1').set .work_stk2 ws2') R_ctx_c R m' →
      wp Γ Q X (k_done pn_bv) m') :
    wp Γ Q X (trRedCollectSortExpr Val Cont k_done hp h0.cur_vars h0.flags h0.work_stk1) m_c := by
  have hmv := hb.max_vars_lt; unfold dimacsBound at hmv
  have hcv := hb.cur_vars_le
  have hws1_len0 : vs_c.work_stk1.length = 2 * h_c.max_vars.toNat := by
    change (vs_c.get .work_stk1).length = _; rw [hl .work_stk1 (by decide)]; simp [expectedArrLen]
  dsimp only [trRedCollectSortExpr]
  refine wp_while_state
    (α := BitVec 64 × BitVec 64 × List (BitVec 32))
    (fun (pn, v, _) => (pn, v, ()))
    (fun (_, v, _) => h_c.cur_vars.toNat - v.toNat)
    (fun (pn, v, ws1) mv =>
      v.toNat ≤ h_c.cur_vars.toNat ∧ pn.toNat ≤ v.toNat ∧ ws1.length = vs_c.work_stk1.length ∧
      (∀ idx < pn.toNat, (ws1[idx]?.getD 0#32).toNat < h_c.cur_vars.toNat) ∧
      RedMem hp h_c ext0 (vs_c.set .work_stk1 ws1) R_ctx_c R mv)
    ?_ ?_
  · intro Jc hJc
    sym =>
      fsteps
      ftactic =>
        exact hJc (0#64, 0#64, vs_c.work_stk1) m_c
          ⟨Nat.zero_le _, Nat.zero_le _, rfl, fun _ h => by simp at h, by
            have : vs_c.set .work_stk1 vs_c.work_stk1 = vs_c := by
              apply ArrVals.ext; intro a; cases a <;> rfl
            rwa [this]⟩
  · rintro Jc ⟨pn, v, ws1⟩ mv ⟨hv_le, hpn_le, hlen_ws1, hlt_ws1, hmv_mem⟩ ihc
    rw [Blocks.get_here]
    have hws1_eq' : h_c.work_stk1 = h0.work_stk1 := hws1_eq
    have hflg_eq' : h_c.flags = h0.flags := hflg_eq
    have h_cv_bnd : h0.cur_vars.toNat = h_c.cur_vars.toNat := congrArg BitVec.toNat hcv_eq.symm
    have hl_cur : ArrLensOk h_c transReductionArrs (vs_c.set .work_stk1 ws1) :=
      arrLensOk_set hl hlen_ws1
    have hcx_cur : Ctx hp h_c (vs_c.set .work_stk1 ws1) R_ctx_c :=
      hCtx.set_work_stk1 hlen_ws1 hcx
    dsimp only [RedMem] at hmv_mem
    rw [ArrSet.carve [.flags, .work_stk1] (by decide) transReductionArrs_nodup (by decide)]
      at hmv_mem
    simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hmv_mem
    rw [hflg_eq', hws1_eq'] at hmv_mem
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hv_lt : v.toNat < h_c.cur_vars.toNat := by
            have h1 : v.toNat < h0.cur_vars.toNat := by assumption
            omega
          have hv1_bv : (v + 1#64).toNat = v.toNat + 1 := tr_bv64_add1 (by omega)
          have hpn1_bv : (pn + 1#64).toNat = pn.toNat + 1 := tr_bv64_add1 (by omega)
          have hv_flen : v.toNat < vs_c.flags.length := by
            change v.toNat < (vs_c.get .flags).length
            rw [hl .flags (by decide)]; simp [expectedArrLen]; omega
          have hv_idx : (v * 4#64).toNat / 4 = v.toNat := by bv_omega
          have hpn_wlen : pn.toNat < ws1.length := by omega
          have hpn_idx : (pn * 4#64).toNat / 4 = pn.toNat := by bv_omega
          refine wp_join_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
            (fun (pn', _) => pn')
            (fun (pn', ws1') mn =>
              pn'.toNat ≤ v.toNat + 1 ∧ ws1'.length = vs_c.work_stk1.length ∧
              (∀ idx < pn'.toNat, (ws1'[idx]?.getD 0#32).toNat < h_c.cur_vars.toNat) ∧
              RedMem hp h_c ext0 (vs_c.set .work_stk1 ws1') R_ctx_c R mn) ?_ ?_
          · rintro _ ⟨pn', ws1'⟩ mn ⟨hpn'_le, hlen', hlt', hmn⟩
            rw [Blocks.get_here]
            sym =>
              fsteps
              ftactic =>
                refine ihc (pn', v + 1#64, ws1') mn (by dsimp only; rw [hv1_bv]; omega)
                  ⟨by rw [hv1_bv]; exact hv_lt, by rw [hv1_bv]; exact hpn'_le, hlen', hlt', hmn⟩
          · intro Jnext hJnext
            have h_mem_back : RedMem hp h_c ext0 (vs_c.set .work_stk1 ws1) R_ctx_c R mv := by
              dsimp only [RedMem]
              rw [ArrSet.carve [.flags, .work_stk1] (by decide) transReductionArrs_nodup
                (by decide)]
              simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
              rw [hflg_eq', hws1_eq']
              exact hmv_mem
            have h_arr_f : (vs_c.set .work_stk1 ws1).flags = vs_c.flags := rfl
            have h_arr_w : (vs_c.set .work_stk1 ws1).work_stk1 = ws1 := rfl
            have h_arr_rest :
                ArrSet h_c (transReductionArrs.filter (· ∉ [.flags, .work_stk1]))
                  (vs_c.set .work_stk1 ws1) =
                ArrSet h_c (transReductionArrs.filter (· ∉ [.flags, .work_stk1])) vs_c :=
              ArrSet.set_of_not_mem (h := h_c)
                (as := transReductionArrs.filter (· ∉ [.flags, .work_stk1]))
                (vs := vs_c) (a := .work_stk1) (by decide) ws1
            rw [h_arr_f, h_arr_w, h_arr_rest] at hmv_mem
            dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i m_w pk_w hpk_w _ hm_w'
                  let ws1' := ws1.set pn.toNat (BitVec.setWidth 32 v)
                  have hpk_eq : pk_w = ws1' := by rw [hpk_w, hpn_idx]
                  have hlen' : ws1'.length = vs_c.work_stk1.length := by
                    dsimp only [ws1']; rw [List.length_set, hlen_ws1]
                  have hv32 : (BitVec.setWidth 32 v).toNat = v.toNat := by
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                  have hlt' : ∀ idx < (pn + 1#64).toNat,
                      (ws1'[idx]?.getD 0#32).toNat < h_c.cur_vars.toNat := by
                    intro idx hidx; rw [hpn1_bv] at hidx
                    by_cases hq : idx = pn.toNat
                    · subst hq; dsimp only [ws1']
                      simpa only [List.getElem?_set_self hpn_wlen, Option.getD_some, hv32]
                        using hv_lt
                    · dsimp only [ws1']; rw [List.getElem?_set_ne (Ne.symm hq)]
                      exact hlt_ws1 idx (by omega)
                  have h_rest_w' :
                      ArrSet h_c (transReductionArrs.filter (· ∉ [.flags, .work_stk1]))
                        (vs_c.set .work_stk1 ws1') =
                      ArrSet h_c (transReductionArrs.filter (· ∉ [.flags, .work_stk1])) vs_c :=
                    ArrSet.set_of_not_mem (h := h_c)
                      (as := transReductionArrs.filter (· ∉ [.flags, .work_stk1]))
                      (vs := vs_c) (a := .work_stk1) (by decide) ws1'
                  exact hJnext (pn + 1#64, ws1') m_w ⟨by rw [hpn1_bv]; omega, hlen', hlt', by
                    dsimp only [RedMem]
                    rw [ArrSet.carve [.flags, .work_stk1] (by decide)
                      transReductionArrs_nodup (by decide)]
                    simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
                    rw [hflg_eq', hws1_eq', h_rest_w']
                    rw [hpk_eq] at hm_w'
                    simp only [FullHdr.At, ArrVals.set] at hm_w' ⊢
                    exact hm_w'⟩
              · ftactic =>
                  exact hJnext (pn, ws1) mv ⟨by omega, hlen_ws1, hlt_ws1, h_mem_back⟩
      · ftactic =>
          have h_mem_back : RedMem hp h_c ext0 (vs_c.set .work_stk1 ws1) R_ctx_c R mv := by
            dsimp only [RedMem]
            rw [ArrSet.carve [.flags, .work_stk1] (by decide) transReductionArrs_nodup (by decide)]
            simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
            rw [hflg_eq', hws1_eq']
            exact hmv_mem
          have hv_eq : v.toNat = h_c.cur_vars.toNat := by
            have h1 : ¬ v.toNat < h0.cur_vars.toNat := by assumption
            omega
          have hpn_le_cv : pn.toNat ≤ h_c.cur_vars.toNat := hv_eq ▸ hpn_le
          refine wp_join0 (fun m_s => ∃ ws1_s ws2_s,
            ws1_s.length = vs_c.work_stk1.length ∧ ws2_s.length = vs_c.work_stk2.length ∧
            (∀ idx < pn.toNat, (ws1_s[idx]?.getD 0#32).toNat < h_c.cur_vars.toNat) ∧
            RedMem hp h_c ext0 ((vs_c.set .work_stk1 ws1_s).set .work_stk2 ws2_s)
              R_ctx_c R m_s) ?_ ?_
          · rintro _ m_s ⟨ws1_s, ws2_s, hlen1_s, hlen2_s, hlt_s, hm_s⟩
            rw [Blocks.get_here]
            exact hDone pn ws1_s ws2_s m_s hpn_le_cv hlen1_s hlen2_s hlt_s hm_s
          · intro Js hJs
            dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hm_sort : (Eq (h_c.At hp) ⋆
                      ArrSet h_c transReductionArrs (vs_c.set .work_stk1 ws1) ⋆ R_ctx_c ⋆
                      (array64 (hp - 2304#64) ext0 ⋆ R)) mv := by
                    dsimp only [RedMem] at h_mem_back
                    framecalc
                  apply wp_call_of_spec
                  have hw_cur : CoreWitnessInv F0 F_cur h_c (vs_c.set .work_stk1 ws1) :=
                    coreWitnessInv_congr_arrs hw rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  refine hSort (hp, pn, ()) mv _ _ ⟨h_c, vs_c.set .work_stk1 ws1, R_ctx_c,
                    array64 (hp - 2304#64) ext0 ⋆ R, hb, hl_cur, ⟨F0, F_cur, hw_cur, hwat⟩,
                    hpn_le_cv, hlt_ws1, hcx_cur, hm_sort,
                    fun ws1' ws2' m' hlen1' hlen2' hlt' _ hm' => ?_⟩
                  have hset_eq : ((vs_c.set .work_stk1 ws1).set .work_stk1 ws1').set .work_stk2
                      ws2' = (vs_c.set .work_stk1 ws1').set .work_stk2 ws2' := by
                    apply ArrVals.ext; intro a; cases a <;> rfl
                  rw [hset_eq] at hm'
                  exact hJs m' ⟨ws1', ws2', hlen1'.trans hlen_ws1, hlen2', hlt', by
                    dsimp only [RedMem]; framecalc⟩
              · ftactic =>
                  have hset_eq : (vs_c.set .work_stk1 ws1).set .work_stk2 vs_c.work_stk2 =
                      vs_c.set .work_stk1 ws1 := by
                    apply ArrVals.ext; intro a; cases a <;> rfl
                  exact ⟨ws1, vs_c.work_stk2, hlen_ws1, rfl, hlt_ws1, hset_eq ▸ h_mem_back⟩

private theorem tr_call_prio_wp {Γ : Env}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} {useCap : Bool}
    (hPri : if useCap then Γ.Has "kissat_prioritize_binaries" (prioritizeBinariesCapCtxSpec Ctx)
      else Γ.Has "kissat_prioritize_binaries" (prioritizeBinariesCtxSpec Ctx))
    {hp : BitVec 64} {m : Mem 64} {rs : List Ty} {k : Tup Val [.bool] → Expr Val Cont rs}
    {Q : Post rs} {X : XPost}
    {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals}
    {R_ctx R : Mem 64 → Prop}
    (hb : DenseHdrBounds h) (hcap : DenseM6CapBounds h)
    (hl : ArrLensOk h transReductionArrs vs) (hw : CoreWitnessInv F0 F_cur h vs)
    (hwat : h.oom = 0#64 → DenseWatchLargeOk h vs) (hcl0 : h.cur_level = 0#64)
      (hdm : h.dense_mode = 0#64)
    (hcx : Ctx hp h vs R_ctx)
    (hm : (Eq (h.At hp) ⋆ ArrSet h transReductionArrs vs ⋆ R_ctx ⋆ R) m)
    (hK : ∀ (ok : Bool) (vs' : ArrVals) (R_ctx' : Mem 64 → Prop) (m' : Mem 64),
      vs'.arena = vs.arena → vs'.values = vs.values →
      vs'.flags = vs.flags → vs'.work_stk1 = vs.work_stk1 →
      ArrLensOk h transReductionArrs vs' → CoreWitnessInv F0 F_cur h vs' →
      (h.oom = 0#64 → DenseWatchLargeOk h vs') → vs'.glue_used[23]? = vs.glue_used[23]? →
      Ctx hp h vs' R_ctx' →
      (Eq (h.At hp) ⋆ ArrSet h transReductionArrs vs' ⋆ R_ctx' ⋆ R) m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [.bool]) "kissat_prioritize_binaries"
      (Arg.var hp, ()) k) m := by
  cases useCap
  · simp only [Bool.false_eq_true, ↓reduceIte] at hPri
    refine wp_call_of_spec _ _ ?_
    dsimp only [LeanQbe.T.vals, Arg.val]
    exact hPri _ _ _ _ ⟨h, F0, F_cur, vs, R_ctx, R, hb, hl, hw, hwat, hcl0, hdm, hcx, hm, hK⟩
  · simp only [↓reduceIte] at hPri
    refine wp_call_of_spec _ _ ?_
    dsimp only [LeanQbe.T.vals, Arg.val]
    exact hPri _ _ _ _ ⟨h, F0, F_cur, vs, R_ctx, R, hb, hcap, hl, hw, hwat, hcl0, hdm, hcx, hm, hK⟩

/-! ## 2. Main Theorem (`kissat_transitive_reduction_wp_mode`, `_ctx` & `_wp`) -/

private theorem kissat_transitive_reduction_wp_mode_aux {Γ : Env} {strict : Bool}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} (useCap useNodup : Bool)
    (hExtRefl : ∀ e, ExtRel e e)
    (hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    (hExtW2a : ∀ {e1 e2}, M6ExtW2aRel e1 e2 → ExtRel e1 e2)
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransRedCtxOk Ctx)
    (hBt : Γ.Has "kissat_backtrack" (backtrackCtxSpec Ctx))
    (hPri : if useCap then Γ.Has "kissat_prioritize_binaries" (prioritizeBinariesCapCtxSpec Ctx)
      else Γ.Has "kissat_prioritize_binaries" (prioritizeBinariesCtxSpec Ctx))
    (hSort : Γ.Has "kissat_transitive_sort_candidates" (transitiveSortCandidatesCtxSpec Ctx))
    (hLit : ∀ vs_ref, Γ.Has "kissat_transitive_reduce_literal"
      (transitiveReduceLiteralModeCtxSpec strict Ctx vs_ref))
    (hProp : if useNodup then
        Γ.Has "kissat_search_propagate" (searchPropagateStrictRelCtxSpec ExtRel Ctx)
      else Γ.Has "kissat_search_propagate" (searchPropagateRelCtxSpec ExtRel Ctx))
    (hDefrag : Γ.Has "kissat_defrag_vectors" (defragVectorsCtxSpec Ctx))
    (hFlush : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec)
    {hp tick_lim : BitVec 64} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {h0 : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext0 : List (BitVec 64)}
    {vs0 : ArrVals} {R_ctx0 R : Mem 64 → Prop}
    (hm6 : M6Geom hp ext0) (hb0 : DenseHdrBounds h0) (hcap0 : DenseM6CapBounds h0)
    (hl0 : ArrLensOk h0 transReductionArrs vs0) (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hwat0 : h0.oom = 0#64 → DenseWatchLargeOk h0 vs0)
    (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hdm0 : h0.dense_mode = 0#64) (hcx0 : Ctx hp h0 vs0 R_ctx0)
    (hm0 : (Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
      ArrSet h0 transReductionArrs vs0 ⋆ R_ctx0 ⋆ R) m0)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (F_cur' : List (List Nat)) (R_ctx' : Mem 64 → Prop) (m' : Mem 64),
      M6Geom hp ext' → ExtRel ext0 ext' → TransRedLoopBase h0 h' → h'.probing = h0.probing →
      (strict = true → TransReductionFrame h0 h' ∧
        ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena ∧ F_cur' = F_cur) →
      DenseHdrBounds h' → ArrLensOk h' transReductionArrs vs' →
      CoreWitnessInv F0 F_cur' h' vs' → (h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? → Ctx hp h' vs' R_ctx' →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
        ArrSet h' transReductionArrs vs' ⋆ R_ctx' ⋆ R) m' →
      Q (r, ()) m') :
    Func.wp Γ kissat_transitive_reduction_body (hp, tick_lim, ()) m0 Q X := by
  have hrm0 : RedMem hp h0 ext0 vs0 R_ctx0 R m0 := hm0
  unfold Func.wp kissat_transitive_reduction_body
  refine wp_join0 (fun m_bt => ∃ h_bt vs_bt R_ctx_bt,
    TransReductionFrame h0 h_bt ∧ DenseHdrBounds h_bt ∧ DenseM6CapBounds h_bt ∧
    ArrLensOk h_bt transReductionArrs vs_bt ∧
    CoreWitnessInv F0 F_cur h_bt vs_bt ∧ (h_bt.oom = 0#64 → DenseWatchLargeOk h_bt vs_bt) ∧
    ArenaVarsNodup h_bt.arena_len.toNat vs_bt.arena ∧
    ArenaPermEq h0.arena_len.toNat vs0.arena vs_bt.arena ∧
    vs_bt.glue_used[23]? = vs0.glue_used[23]? ∧
    Ctx hp h_bt vs_bt R_ctx_bt ∧ RedMem hp h_bt ext0 vs_bt R_ctx_bt R m_bt) ?_ ?_
  · rintro _ m_bt ⟨h_bt, vs_bt, R_ctx_bt, hfr_bt, hb_bt, hcap_bt, hl_bt, hw_bt, hwat_bt, hnd_bt,
      hperm_bt, hgu_bt, hcx_bt, hm_bt⟩
    rw [Blocks.get_here]
    have hfr_lbt := transRedLoopFrame_of_transReductionFrame hfr_bt
    have hbase_bt := TransRedLoopBase.of_transReductionFrame hfr_bt
    have hm_bt_s := hm_bt
    dsimp only [RedMem] at hm_bt
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hQ 1#64 h_bt ext0 vs_bt F_cur R_ctx_bt m_bt hm6 (hExtRefl ext0)
            hbase_bt hfr_bt.probing (fun _ => ⟨hfr_bt, hperm_bt, rfl⟩) hb_bt hl_bt hw_bt hwat_bt
            hnd_bt (Or.inl rfl) (fun h => by cases h) hgu_bt hcx_bt hm_bt_s
      · ftactic =>
          exact hQ 1#64 h_bt ext0 vs_bt F_cur R_ctx_bt m_bt hm6 (hExtRefl ext0)
            hbase_bt hfr_bt.probing (fun _ => ⟨hfr_bt, hperm_bt, rfl⟩) hb_bt hl_bt hw_bt hwat_bt
            hnd_bt (Or.inl rfl) (fun h => by cases h) hgu_bt hcx_bt hm_bt_s
      · ftactic =>
          exact hQ 1#64 h_bt ext0 vs_bt F_cur R_ctx_bt m_bt hm6 (hExtRefl ext0)
            hbase_bt hfr_bt.probing (fun _ => ⟨hfr_bt, hperm_bt, rfl⟩) hb_bt hl_bt hw_bt hwat_bt
            hnd_bt (Or.inl rfl) (fun h => by cases h) hgu_bt hcx_bt hm_bt_s
      · ftactic =>
          rename_i m_pr hm_pr
          let h_pr := h_bt.set_probing 1#64
          have hstep_pr := transRedHdrStep_probing h_bt 1#64
          have hfr_pr : TransRedLoopFrame h0 h_pr :=
            { hdr := hfr_lbt.hdr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              arena_len := hfr_lbt.arena_len
              dense_mode := hfr_lbt.dense_mode
              cur_level_zero := hfr_lbt.cur_level_zero
              fuel_le := hfr_lbt.fuel_le }
          have hb_pr := denseHdrBounds_of_transRedHdrStep hstep_pr hb_bt
          have hcap_pr := denseM6CapBounds_of_cfgEq hcap_bt (transRedHdrStep_cfgEq hstep_pr)
          have hl_pr := arrLensOk_congr_hdr (transRedHdrStep_cfgEq hstep_pr) hl_bt
          have hw_pr : CoreWitnessInv F0 F_cur h_pr vs_bt :=
            coreWitnessInv_congr_hdr hw_bt rfl rfl rfl rfl rfl rfl fun h => h
          have hwat_pr : h_pr.oom = 0#64 → DenseWatchLargeOk h_pr vs_bt := fun hoom' =>
            Proofs.Dense.denseWatchLargeOk_congr (hwat_bt hoom') rfl rfl rfl rfl rfl rfl rfl
          have hcx_pr := hCtx.hdr_step hstep_pr hcx_bt
          have h_rest_pr : ArrSet h_pr transReductionArrs vs_bt =
              ArrSet h_bt transReductionArrs vs_bt := ArrSet.congr_hdr (by cases h_bt; rfl)
          have hm_pr' : (Eq (h_pr.At hp) ⋆ ArrSet h_pr transReductionArrs vs_bt ⋆ R_ctx_bt ⋆
              (array64 (hp - 2304#64) ext0 ⋆ R)) m_pr := by
            rw [h_rest_pr]; dsimp only [h_pr]
            simp only [FullHdr.At] at hm_pr ⊢
            framecalc
          refine tr_call_prio_wp hPri hb_pr hcap_pr hl_pr hw_pr hwat_pr
            hfr_pr.cur_level_zero hfr_pr.dense_mode hcx_pr hm_pr' ?_
          intro stop_early vs_pb R_ctx_pb m_pb h_ar _ _ _ hl_pb hw_pb hwat_pb hgu_pb hcx_pb
            hm_pb
          have hperm_pb : ArenaPermEq h0.arena_len.toNat vs0.arena vs_pb.arena := by
            rw [h_ar]; exact hperm_bt
          have hnd_pb : ArenaVarsNodup h_pr.arena_len.toNat vs_pb.arena := by
            rw [h_ar]; exact hnd_bt
          have hgu_0pb : vs_pb.glue_used[23]? = vs0.glue_used[23]? := hgu_pb.trans hgu_bt
          have hm_pb' : RedMem hp h_pr ext0 vs_pb R_ctx_pb R m_pb := by
            dsimp only [RedMem]; framecalc
          have hcv_pr : h_pr.cur_vars = h0.cur_vars := hfr_pr.hdr.cur_vars
          have hcv_bt : h_bt.cur_vars = h0.cur_vars := hfr_lbt.hdr.cur_vars
          have hval_pr : h_pr.values = h0.values := congrArg FullHdrCfg.values hfr_pr.hdr.cfg
          have hflg_pr : h_pr.flags = h0.flags := congrArg FullHdrCfg.flags hfr_pr.hdr.cfg
          have hws1_pr : h_pr.work_stk1 = h0.work_stk1 :=
            congrArg FullHdrCfg.work_stk1 hfr_pr.hdr.cfg
          have hval_bt : h_bt.values = h0.values := hval_pr
          have hflg_bt : h_bt.flags = h0.flags := hflg_pr
          have hws1_bt : h_bt.work_stk1 = h0.work_stk1 := hws1_pr
          sym =>
              fsteps_nogrp
              ftactic =>
                rw [hcv_bt, hval_bt, hflg_bt, hws1_bt]
                refine tr_red_collect_sort_wp (k_done := fun pn =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64
                      args := (Arg.var tick_lim, Arg.imm 1, ()) } fun p_16 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64
                      args := (Arg.var hp, Arg.imm 1136, ()) } fun p_17 =>
                  Expr.store (Arg.var p_16.fst) (Arg.var p_17.fst)
                    (Expr.group (fun _Js => Blocks.cons (fun p_18 =>
                      trRedPostExpr Val Cont hp h_bt.probing p_18) Blocks.nil) fun Js =>
                      trRedLoop2Expr Val Cont Js.fst hp stop_early h0.flags h0.values h0.work_stk1
                        (pn, 0#64, ())))
                  hCtx hSort hfr_pr hb_pr hl_pb hw_pb hwat_pb hcv_pr hflg_pr
                  hws1_pr hcx_pb hm_pb' ?_
                intro pn ws1' ws2' m_cs hpn_le hlen1' hlen2' hlt' hm_cs
                let vs_cs := (vs_pb.set .work_stk1 ws1').set .work_stk2 ws2'
                have hl_cs := arrLensOk_set (arrLensOk_set hl_pb hlen1') hlen2'
                have hw_cs : CoreWitnessInv F0 F_cur h_pr vs_cs :=
                  coreWitnessInv_congr_arrs hw_pb rfl rfl rfl rfl rfl rfl rfl rfl rfl
                have hwat_cs : h_pr.oom = 0#64 → DenseWatchLargeOk h_pr vs_cs := fun hoom' =>
                  Proofs.Dense.denseWatchLargeOk_congr (hwat_pb hoom') rfl rfl rfl rfl rfl rfl rfl
                have hnd_cs : ArenaVarsNodup h_pr.arena_len.toNat vs_cs.arena := hnd_pb
                have hgu_cs : vs_cs.glue_used[23]? = vs0.glue_used[23]? := hgu_0pb
                have hcx_cs : Ctx hp h_pr vs_cs R_ctx_pb :=
                  hCtx.set_work_stk2 (by exact hlen2') (hCtx.set_work_stk1 hlen1' hcx_pb)
                dsimp only [RedMem] at hm_cs
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i m_as hm_as
                    let ant1 := tick_lim + 1#64
                    let h_as := h_pr.set_ant_sz ant1
                    have hstep_as := transRedHdrStep_ant_sz h_pr ant1
                    have hfr_as := transRedLoopFrame_trans hfr_pr
                      (transRedLoopFrame_hdrStep (as' := ant1) hfr_pr.dense_mode
                        hfr_pr.cur_level_zero)
                    have hbase_as : TransRedLoopBase h0 h_as :=
                      { cfg := hfr_as.hdr.cfg
                        cur_vars := hfr_as.hdr.cur_vars
                        dense_mode := hfr_as.dense_mode
                        cur_level_zero := hfr_as.cur_level_zero
                        fuel_le := hfr_as.fuel_le }
                    have hb_as := denseHdrBounds_of_transRedHdrStep hstep_as hb_pr
                    have hcap_as := denseM6CapBounds_of_cfgEq hcap_pr
                      (transRedHdrStep_cfgEq hstep_as)
                    have hl_as := arrLensOk_congr_hdr (transRedHdrStep_cfgEq hstep_as) hl_cs
                    have hw_as : CoreWitnessInv F0 F_cur h_as vs_cs :=
                      coreWitnessInv_congr_hdr hw_cs rfl rfl rfl rfl rfl rfl fun h => h
                    have hwat_as : h_as.oom = 0#64 → DenseWatchLargeOk h_as vs_cs := fun hoom' =>
                      Proofs.Dense.denseWatchLargeOk_congr (hwat_cs hoom') rfl rfl rfl rfl rfl rfl
                        rfl
                    have hnd_as : ArenaVarsNodup h_as.arena_len.toNat vs_cs.arena := hnd_cs
                    have hcx_as := hCtx.hdr_step hstep_as hcx_cs
                    have hperm_as : ArenaPermEq h0.arena_len.toNat vs0.arena vs_cs.arena := hperm_pb
                    have h_rest_as : ArrSet h_as transReductionArrs vs_cs =
                        ArrSet h_pr transReductionArrs vs_cs :=
                      ArrSet.congr_hdr (transRedHdrStep_cfgEq hstep_as).symm
                    have hm_as' : RedMem hp h_as ext0 vs_cs R_ctx_pb R m_as := by
                      dsimp only [RedMem]; rw [h_rest_as]; dsimp only [h_as]
                      simp only [FullHdr.At] at hm_as ⊢
                      simp only [sep_assoc] at hm_as ⊢; exact hm_as
                    refine wp_join_state (ts := [i64, i64])
                      (α := BitVec 64 × BitVec 64 × List (BitVec 64) × FullHdr × ArrVals ×
                        List (List Nat) × (Mem 64 → Prop))
                      (fun (res, pi_b, _) => (res, pi_b, ()))
                      (fun (res, _, ext_ex, h_ex, vs_ex, F_cur_ex, R_ctx_ex) m_ex =>
                        M6Geom hp ext_ex ∧ ExtRel ext0 ext_ex ∧
                        TransRedLoopBase h0 h_ex ∧ DenseHdrBounds h_ex ∧
                        DenseM6CapBounds h_ex ∧ ArrLensOk h_ex transReductionArrs vs_ex ∧
                        CoreWitnessInv F0 F_cur_ex h_ex vs_ex ∧
                        (h_ex.oom = 0#64 → DenseWatchLargeOk h_ex vs_ex) ∧
                        ArenaVarsNodup h_ex.arena_len.toNat vs_ex.arena ∧
                        (strict = true → F_cur_ex = F_cur ∧ TransRedLoopFrame h0 h_ex ∧
                          ArenaPermEq h0.arena_len.toNat vs0.arena vs_ex.arena) ∧
                        (res = 1#64 ∨ res = 20#64) ∧ (res = 20#64 → F0.Unsat) ∧
                        vs_ex.glue_used[23]? = vs0.glue_used[23]? ∧
                        Ctx hp h_ex vs_ex R_ctx_ex ∧
                        RedMem hp h_ex ext_ex vs_ex R_ctx_ex R m_ex) ?_ ?_
                    · rintro _ ⟨res, pi_b, ext_ex, h_ex, vs_ex, F_cur_ex, R_ctx_ex⟩ m_ex
                        ⟨hm6_e, hrel_e, hbase_e, hb_e, hcap_e, hl_e, hw_e, hwat_e, hnd_e, hstr_e,
                          hres_e, hu_e, hgu_e, hcx_e, hm_e⟩
                      rw [Blocks.get_here]
                      exact tr_red_post_wp (ExtRel := ExtRel) hExtTrans hExtW2a hCtx hDefrag hFlush
                        (by rw [hfr_bt.probing]) hm6_e hrel_e hbase_e hb_e hcap_e hl_e hw_e hwat_e
                        hnd_e hstr_e hres_e hu_e hcx_e hm_e
                        fun r h' ext' vs' F_cur' R_ctx' m' hm6' hrel' hbase' hpr' hstr' hb' hl'
                          hw' hwat' hnd' hr' hu' hgu' hcx' hm' =>
                        hQ r h' ext' vs' F_cur' R_ctx' m' hm6' hrel' hbase' hpr' hstr' hb' hl' hw'
                          hwat' hnd' hr' hu' (hgu'.trans hgu_e) hcx' hm'
                    · intro Jbrk hJbrk
                      exact tr_red_loop2_wp hExtRefl hExtTrans hExtW2a hCtx hLit hProp rfl
                        (hcv_pr ▸ hpn_le) hm6 hbase_as hb_as hcap_as hl_as hw_as hwat_as hnd_as
                        (fun _ => ⟨rfl, hfr_as, hperm_as⟩) hlt' hcx_as hm_as'
                        (fun res pi_b ext' h' vs' F_cur' R_ctx' m' hm6' hrel' hbase' hb' hl' hw'
                          hwat' hnd' hstr' hr' hu' hgu' hcx' hm' =>
                          hJbrk (res, pi_b, ext', h', vs', F_cur', R_ctx') m'
                            ⟨hm6', hrel', hbase', hb',
                              denseM6CapBounds_of_cfgEq hcap0 hbase'.cfg, hl', hw', hwat', hnd',
                              hstr', hr', hu', hgu'.trans hgu_cs, hcx', hm'⟩)
  · intro J0 hJ0
    sym =>
      fsteps_nogrp
      · ftactic =>
          apply wp_call_of_spec
          refine hBt (hp, 0#64, ()) m0 _ _ ⟨h0, F0, F_cur, vs0, R_ctx0,
            array64 (hp - 2304#64) ext0 ⋆ R, hb0, hl0, hw0, hwat0, hdm0, rfl, hcx0,
            by framecalc,
            fun h_bt vs_bt R_ctx_bt m_bt htf h_ar _ _ _ hb_bt hl_bt hw_bt hwat_bt hgu_bt hcx_bt
              hm_bt => ?_⟩
          exact hJ0 m_bt ⟨h_bt, vs_bt, R_ctx_bt, htf, hb_bt,
            denseM6CapBounds_of_cfgEq hcap0 htf.hdr.cfg, hl_bt, hw_bt, hwat_bt,
            by rw [htf.arena_len, h_ar]; exact hnd0,
            h_ar ▸ arenaPermEq_refl _ _, hgu_bt, hcx_bt, by dsimp only [RedMem]; framecalc⟩
      · ftactic =>
          exact ⟨h0, vs0, R_ctx0, TransReductionFrame.refl hdm0 (by assumption),
            hb0, hcap0, hl0, hw0, hwat0, hnd0, arenaPermEq_refl _ _, rfl, hcx0, hrm0⟩

/-- Mode- and context-parameterized soundness proof for `kissat_transitive_reduction`. -/
public theorem kissat_transitive_reduction_wp_mode {Γ : Env} {strict : Bool}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hExtRefl : ∀ e, ExtRel e e)
    (hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    (hExtW2a : ∀ {e1 e2}, M6ExtW2aRel e1 e2 → ExtRel e1 e2)
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransRedCtxOk Ctx)
    (hBt : Γ.Has "kissat_backtrack" (backtrackCtxSpec Ctx))
    (hPri : Γ.Has "kissat_prioritize_binaries" (prioritizeBinariesCtxSpec Ctx))
    (hSort : Γ.Has "kissat_transitive_sort_candidates" (transitiveSortCandidatesCtxSpec Ctx))
    (hLit : ∀ vs_ref, Γ.Has "kissat_transitive_reduce_literal"
      (transitiveReduceLiteralModeCtxSpec strict Ctx vs_ref))
    (hProp : Γ.Has "kissat_search_propagate" (searchPropagateRelCtxSpec ExtRel Ctx))
    (hDefrag : Γ.Has "kissat_defrag_vectors" (defragVectorsCtxSpec Ctx))
    (hFlush : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec) :
    ∀ a m Q X, transitiveReductionModeCtxSpec strict ExtRel Ctx a m Q X →
      Func.wp Γ kissat_transitive_reduction_body a m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, ext0, vs0, R_ctx0, R, hm6, hb0, hcap0, hl0, hw0, hwat0, hnd0, hdm0, hcx0,
      hm0, hQ⟩
  exact kissat_transitive_reduction_wp_mode_aux false false hExtRefl hExtTrans hExtW2a hCtx hBt hPri
    hSort hLit hProp hDefrag hFlush hm6 hb0 hcap0 hl0 hw0 hwat0 hnd0 hdm0 hcx0 hm0 hQ

private theorem kissat_transitive_reduction_wp_ctx_aux {Γ : Env}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (useCap : Bool)
    (hCtx : TransRedCtxOk Ctx)
    (hBt : Γ.Has "kissat_backtrack" (backtrackCtxSpec Ctx))
    (hPri : if useCap then Γ.Has "kissat_prioritize_binaries" (prioritizeBinariesCapCtxSpec Ctx)
      else Γ.Has "kissat_prioritize_binaries" (prioritizeBinariesCtxSpec Ctx))
    (hSort : Γ.Has "kissat_transitive_sort_candidates" transitiveSortCandidatesSpec)
    (hLit : ∀ vs_ref, Γ.Has "kissat_transitive_reduce_literal"
      (transitiveReduceLiteralCtxSpec (liftTransLitCtxAt Ctx vs_ref)))
    (hProp : Γ.Has "kissat_search_propagate" (searchPropagateCtxSpec Ctx))
    (hDefrag : Γ.Has "kissat_defrag_vectors" (defragVectorsCtxSpec Ctx))
    (hFlush : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec) :
    ∀ a m Q X, transitiveReductionCtxSpec Ctx a m Q X →
      Func.wp Γ kissat_transitive_reduction_body a m Q X := by
  have hSort_ctx : Γ.Has "kissat_transitive_sort_candidates"
      (transitiveSortCandidatesCtxSpec Ctx) := by
    rintro ⟨hp, n, ⟨⟩⟩ m Q X ⟨h, vs, R_ctx, R, hb, hl, _, hn, hcands, hcx, hm, hQ⟩
    have hts := transSortOk_of_bounds hb hl hn hcands
    rw [arrSet_transRed_split_sort] at hm
    refine hSort (hp, n, ()) m Q X ⟨h, vs.work_stk1, vs.work_stk2, vs.flags, vs.score, vs.q_stamp,
      ArrSet h (transReductionArrs.filter (· ∉ transSortArrs)) vs ⋆ R_ctx ⋆ R,
      hts, by framecalc, fun ws1' ws2' m' hlen1' hlen2' hsub' hm' => ?_⟩
    refine hQ ws1' ws2' m' hlen1' hlen2' (hsub'.lt_bound hcands)
      (hCtx.set_work_stk2 hlen2' (hCtx.set_work_stk1 hlen1' hcx)) ?_
    rw [arrSet_transRed_split_sort]
    have h1 : ((vs.set .work_stk1 ws1').set .work_stk2 ws2').work_stk1 = ws1' := rfl
    have h2 : ((vs.set .work_stk1 ws1').set .work_stk2 ws2').work_stk2 = ws2' := rfl
    have h3 : ((vs.set .work_stk1 ws1').set .work_stk2 ws2').flags = vs.flags := rfl
    have h4 : ((vs.set .work_stk1 ws1').set .work_stk2 ws2').score = vs.score := rfl
    have h5 : ((vs.set .work_stk1 ws1').set .work_stk2 ws2').q_stamp = vs.q_stamp := rfl
    have h6 :
        ArrSet h (transReductionArrs.filter (· ∉ transSortArrs))
          ((vs.set .work_stk1 ws1').set .work_stk2 ws2') =
        ArrSet h (transReductionArrs.filter (· ∉ transSortArrs)) vs := by
      rw [ArrSet.set_of_not_mem (h := h) (as := transReductionArrs.filter (· ∉ transSortArrs))
        (vs := vs.set .work_stk1 ws1') (a := .work_stk2) (by decide) ws2']
      exact ArrSet.set_of_not_mem (h := h) (as := transReductionArrs.filter (· ∉ transSortArrs))
        (vs := vs) (a := .work_stk1) (by decide) ws1'
    rw [h1, h2, h3, h4, h5, h6]
    framecalc
  have hLit_mode : ∀ vs_ref, Γ.Has "kissat_transitive_reduce_literal"
      (transitiveReduceLiteralModeCtxSpec true Ctx vs_ref) := by
    intro vs_ref a_l m_l Q_l X_l
      ⟨h_l, F0_l, F_c_l, ext_l, vs_l, R_l, R_rest, hm6_l, hb_l, hl_l, hw_l, hwat_l, hnd_l,
        hcl_l, hdm_l, hsrc_l, hvs_ar_eq, ⟨vs_f, R_r, hagr, har, hws1, hgu, hl_ex, hcx_f,
          hR_l_eq⟩, hm_l, hQ_l⟩
    rw [hR_l_eq] at hm_l
    refine hLit vs_ref a_l m_l Q_l X_l ⟨h_l, F0_l, F_c_l, ext_l, vs_l,
      ArrSet h_l transRedExtraArrs vs_f ⋆ R_r, R_rest, hm6_l, hb_l, hl_l, hw_l, hwat_l, hcl_l,
      hdm_l, hsrc_l, ⟨vs_f, R_r, hagr, har vs_ref.arena rfl, hws1, hgu, hl_ex, hcx_f, rfl⟩,
      hm_l, fun ok h' ext' vs' R_l' m' hm6' hrel' htf har' hb' hl' hw' hwat' hu hcx' hm' => ?_⟩
    rcases hcx' with ⟨vs_f', R_r', hagr', har_f', hws1', hgu', hl_ex', hcx_r', rfl⟩
    refine hQ_l ok h' ext' vs' vs_l.arena F_c_l (ArrSet h' transRedExtraArrs vs_f' ⋆ R_r') m'
      hm6' hrel' (TransRedLoopBase.of_transLitFrame htf) (fun _ => ⟨htf, rfl, rfl⟩) hb' hl'
      (by
        refine coreWitnessInv_congr_arrs hw' rfl rfl rfl rfl rfl rfl rfl ?_ rfl
        show (vs'.set .arena vs_l.arena).arena = vs'.arena
        exact har'.symm)
      (Proofs.Dense.denseWatchLargeOk_congr hwat' rfl rfl rfl rfl har'.symm rfl rfl)
      (by rw [htf.arena_len]; exact hnd_l)
      hu ⟨vs_f', R_r', hagr',
        fun ar har_eq => (Option.some.inj har_eq) ▸ har_f'.trans hvs_ar_eq.symm,
        hws1', hgu', hl_ex', hcx_r', rfl⟩ hm'
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, ext, vs, R_ctx, R, hm6, hb, hcap, hl, hw, hwat, hnd, hdm, hcx, hm, hQ⟩
  refine kissat_transitive_reduction_wp_mode_aux useCap true m6ExtW2aRel_refl m6ExtW2aRel_trans
    (fun h => h) hCtx hBt hPri hSort_ctx hLit_mode hProp hDefrag hFlush
    hm6 hb hcap hl hw hwat hnd hdm hcx hm
    fun r h' ext' vs' F_cur' R_ctx' m' hm6' hrel _hbase _ hstr hb' hl' hw' hwat' _hnd' hr hu
      hgu hcx' hm' => ?_
  obtain ⟨hfr', hperm', rfl⟩ := hstr rfl
  exact hQ r h' ext' vs' R_ctx' m' hm6' hrel hfr' hb' hl' hw' hwat' hperm' hr hu hgu hcx' hm'

/-- Context-parameterized soundness proof for `kissat_transitive_reduction`. -/
public theorem kissat_transitive_reduction_wp_ctx {Γ : Env}
    {Ctx : BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop} (hCtx : TransRedCtxOk Ctx)
    (hBt : Γ.Has "kissat_backtrack" (backtrackCtxSpec Ctx))
    (hPri : Γ.Has "kissat_prioritize_binaries" (prioritizeBinariesCtxSpec Ctx))
    (hSort : Γ.Has "kissat_transitive_sort_candidates" transitiveSortCandidatesSpec)
    (hLit : ∀ vs_ref, Γ.Has "kissat_transitive_reduce_literal"
      (transitiveReduceLiteralCtxSpec (liftTransLitCtxAt Ctx vs_ref)))
    (hProp : Γ.Has "kissat_search_propagate" (searchPropagateCtxSpec Ctx))
    (hDefrag : Γ.Has "kissat_defrag_vectors" (defragVectorsCtxSpec Ctx))
    (hFlush : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec) :
    ∀ a m Q X, transitiveReductionCtxSpec Ctx a m Q X →
      Func.wp Γ kissat_transitive_reduction_body a m Q X :=
  kissat_transitive_reduction_wp_ctx_aux false hCtx hBt hPri hSort hLit hProp hDefrag hFlush

/-- Standalone soundness proof for `kissat_transitive_reduction` against
`Spec.Transitive.transitiveReductionSpec`. -/
public theorem kissat_transitive_reduction_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" (backtrackCtxSpec EmpCtx))
    (hPri : Γ.Has "kissat_prioritize_binaries" (prioritizeBinariesCapCtxSpec EmpCtx))
    (hSort : Γ.Has "kissat_transitive_sort_candidates" transitiveSortCandidatesSpec)
    (hLit : Γ.Has "kissat_transitive_reduce_literal" transitiveReduceLiteralSpec)
    (hProp : Γ.Has "kissat_search_propagate" (searchPropagateCtxSpec EmpCtx))
    (hDefrag : Γ.Has "kissat_defrag_vectors" (defragVectorsCtxSpec EmpCtx))
    (hFlush : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec) :
    ∀ a m Q X, transitiveReductionSpec a m Q X →
      Func.wp Γ kissat_transitive_reduction_body a m Q X := by
  rintro a m Q X ⟨h, F0, F_cur, ext, vs, R, hm6, hb, hcap, hl, hw, hwat, hnd, hdm, hm, hQ⟩
  have hLit_ctx : ∀ vs_ref, Γ.Has "kissat_transitive_reduce_literal"
      (transitiveReduceLiteralCtxSpec (liftTransLitCtxAt EmpCtx vs_ref)) := by
    intro vs_ref a_l m_l Q_l X_l
      ⟨h_l, F0_l, F_c_l, ext_l, vs_l, R_lit_l, R_l, hm6_l, hb_l, hl_l, hw_l, hwat_l, hcl_l,
        hdm_l, hsrc_l, ⟨vs_full, R_red, hagr, har, hws1, hgu, hl_ex, hred_emp, hrl⟩, hm_l,
        hQ_l⟩
    have hr_emp : R_red = emp := hred_emp
    subst hr_emp; subst hrl
    refine hLit a_l m_l Q_l X_l ⟨h_l, F0_l, F_c_l, ext_l, vs_l,
      ArrSet h_l transRedExtraArrs vs_full ⋆ emp ⋆ R_l, hm6_l, hb_l, hl_l, hw_l, hwat_l, hcl_l,
      hdm_l, hsrc_l, by framecalc,
      fun ok h' ext' vs' m' hm6' hrel' htf har' hb' hl' hw' hwat' hu hmem' => ?_⟩
    have hc : h_l.CfgEq h' := htf.hdr.cfg
    let vs_full' : ArrVals :=
      { vs' with
        arena := vs_full.arena
        wsort := vs_full.wsort
        work_stk1 := vs_full.work_stk1
        work_stk2 := vs_full.work_stk2
        glue_used := vs_full.glue_used
        delayed := vs_full.delayed
        scratch_buf := vs_full.scratch_buf }
    have hagr' : ∀ b ∈ transLitArrs, vs_full' b = vs' b := fun b hb_m => by
      cases b <;> first | rfl | exact absurd hb_m (by decide)
    have har_f' : vs_full'.arena = vs_ref.arena := har
    have hws1_f' : vs_full'.work_stk1 = vs_ref.work_stk1 := hws1
    have hgu_f' : vs_full'.glue_used[23]? = vs_ref.glue_used[23]? := hgu
    have hl_ex' : ArrLensOk h' transRedExtraArrs vs_full' := by
      intro b hb_e
      rw [expectedArrLen_congr_hdr hc b]
      have hsame : vs_full' b = vs_full b := by
        cases b <;> first | rfl | exact absurd hb_e (by decide)
      rw [hsame]; exact hl_ex b hb_e
    have h_ex_eq : ArrSet h' transRedExtraArrs vs_full' = ArrSet h_l transRedExtraArrs vs_full := by
      rw [ArrSet.congr_hdr hc.symm]
      refine ArrSet.congr_vals fun b hb_e => ?_
      cases b <;> first | rfl | exact absurd hb_e (by decide)
    refine hQ_l ok h' ext' vs' (ArrSet h' transRedExtraArrs vs_full' ⋆ emp) m'
      hm6' hrel' htf har' hb' hl' hw' hwat' hu
      ⟨vs_full', emp, hagr', har_f', hws1_f', hgu_f', hl_ex', rfl, rfl⟩ ?_
    rw [h_ex_eq]
    simp only [sep_assoc] at hmem' ⊢
    exact hmem'
  refine kissat_transitive_reduction_wp_ctx_aux true transRedCtxOk_emp hBt hPri hSort hLit_ctx hProp
    hDefrag hFlush a m Q X ⟨h, F0, F_cur, ext, vs, emp, R, hm6, hb, hcap, hl, hw, hwat, hnd, hdm,
      rfl, by framecalc,
      fun r h' ext' vs' R' m' hm6' hrel hfr hb' hl' hw' hwat' hperm hr hu hgu hcx' hm' => ?_⟩
  unfold RedMem at hm'
  have h_emp : R' = emp := hcx'
  subst h_emp
  exact hQ r h' ext' vs' m' hm6' hrel hfr hb' hl' hw' hwat' hperm hr hu hgu (by framecalc)

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
