/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find_units_equivs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_equiv
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_sort_u32
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FindUnitsHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_congruence_find_units_equivs`
(`Proofs.Congruence.kissat_congruence_find_units_equivs`)

Certifies `Src.Congruence.kissat_congruence_find_units_equivs` against canonical
`Spec.Congruence.congFindUnitsEquivsSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Watch
open LeanQbe.T.Examples.Kissat.Proofs.Dense


private noncomputable def fueUnLet64 (v : BitVec 64) :
    Expr Val Cont [Ty.bits 64] → Expr Val Cont [Ty.bits 64]
  | .let_ (ts := [Ty.bits 64]) _ k => k (v, ())
  | e => e

private noncomputable def fueUnLet32 (v : BitVec 32) :
    Expr Val Cont [Ty.bits 64] → Expr Val Cont [Ty.bits 64]
  | .let_ (ts := [Ty.bits 32]) _ k => k (v, ())
  | e => e

private noncomputable def fueUnLet8 (v : BitVec 8) :
    Expr Val Cont [Ty.bits 64] → Expr Val Cont [Ty.bits 64]
  | .let_ (ts := [Ty.bits 8]) _ k => k (v, ())
  | e => e

private noncomputable def fueUnLetBool (v : Bool) :
    Expr Val Cont [Ty.bits 64] → Expr Val Cont [Ty.bits 64]
  | .let_ (ts := [.bool]) _ k => k (v, ())
  | e => e

private noncomputable def fueUnLoad64 (v : BitVec 64) :
    Expr Val Cont [Ty.bits 64] → Expr Val Cont [Ty.bits 64]
  | .load (Ty.bits 64) _ k => k v
  | e => e

private noncomputable def fueUnLoad32 (v : BitVec 32) :
    Expr Val Cont [Ty.bits 64] → Expr Val Cont [Ty.bits 64]
  | .load (Ty.bits 32) _ k => k v
  | e => e

private noncomputable def fueUnLoad8 (v : BitVec 8) :
    Expr Val Cont [Ty.bits 64] → Expr Val Cont [Ty.bits 64]
  | .load (Ty.bits 8) _ k => k v
  | e => e

private noncomputable def fueJnzT : Expr Val Cont [Ty.bits 64] → Expr Val Cont [Ty.bits 64]
  | .jnz _ t _ => t
  | e => e

private noncomputable def fueJnzF : Expr Val Cont [Ty.bits 64] → Expr Val Cont [Ty.bits 64]
  | .jnz _ _ f => f
  | e => e

private noncomputable def fueAfterPrologue
    (hp ctrl_off cv nl pWvec pWstk pLm pVals pTmp pFlags : BitVec 64) :
    Expr Val Cont [Ty.bits 64] :=
  fueUnLoad64 pFlags <| fueUnLet64 0#64 <|
  fueUnLoad64 pTmp <| fueUnLet64 0#64 <|
  fueUnLoad64 pVals <| fueUnLet64 0#64 <|
  fueUnLoad64 pLm <| fueUnLet64 0#64 <|
  fueUnLoad64 pWstk <| fueUnLet64 0#64 <|
  fueUnLoad64 pWvec <| fueUnLet64 0#64 <|
  fueUnLet64 nl <| fueUnLet64 1#64 <|
  fueUnLoad64 cv <| fueUnLet64 0#64 <|
  kissat_congruence_find_units_equivs_body Val Cont (hp, (ctrl_off, ()))

private noncomputable def fuePass2Expr
    (hp ctrl_off cv nl pWvec pWstk pLm pVals pTmp pFlags : BitVec 64) :
    Expr Val Cont [Ty.bits 64] :=
  match fueAfterPrologue hp ctrl_off cv nl pWvec pWstk pLm pVals pTmp pFlags with
  | .group (sig := [[Ty.bits 64]]) blks _ =>
    match blks ((fun _ _ => True), ()) with
    | .cons b1 .nil =>
      match b1 (0#64, ()) with
      | .group (sig := [[]]) blks2 _ =>
        match blks2 ((fun _ _ => True), ()) with
        | .cons b2 .nil => b2 ()
      | _ => .ret (.imm 0#64, ())
  | _ => .ret (.imm 0#64, ())

private noncomputable def fuePass2MarkExpr
    (hp ctrl_off cv nl pWvec pWstk pLm pVals pTmp pFlags : BitVec 64)
    (Jp2_l : Cont [Ty.bits 64]) (v2 : BitVec 64) (lit2 : BitVec 32) (off0 end0 : BitVec 64) :
    Expr Val Cont [Ty.bits 64] :=
  let e_v := match fuePass2Expr hp ctrl_off cv nl pWvec pWstk pLm pVals pTmp pFlags with
    | .group (sig := [[Ty.bits 64]]) blks _ =>
      match blks (Jp2_l, ()) with
      | .cons b1 .nil => b1 (v2, ())
    | _ => .ret (.imm 0#64, ())
  let e_chk := match e_v with
    | .group (sig := [[]]) _ k => k ((fun _ _ => True), ())
    | _ => .ret (.imm 0#64, ())
  let e_act := fueJnzT <| fueUnLetBool true <| fueUnLoad64 0#64 <| fueUnLet64 0#64 <|
    fueJnzT <| fueUnLetBool true e_chk
  let e_fv := match e_act with
    | .group (sig := [[]]) _ k => k ((fun _ _ => True), ())
    | _ => .ret (.imm 0#64, ())
  let e_fl := fueJnzF <| fueUnLetBool false <| fueUnLet32 0#32 <| fueUnLoad32 0#32 <|
    fueUnLet64 0#64 <| fueUnLet64 0#64 e_fv
  let e_vl := fueJnzF <| fueUnLetBool false <| fueUnLet32 0#32 <| fueUnLet32 0#32 <|
    fueUnLet8 0#8 <| fueUnLoad8 0#8 <| fueUnLet64 0#64 <| fueUnLet64 0#64 <|
    fueUnLet64 0#64 e_fl
  let e_lit := fueUnLet32 lit2 <| fueUnLet64 0#64 <| fueUnLet64 0#64 e_vl
  let e_off := fueUnLet64 off0 <| fueUnLoad32 0#32 <| fueUnLet64 0#64 <| fueUnLet64 0#64 <|
    fueUnLet64 0#64 <| fueUnLet64 0#64 <| fueUnLet64 0#64 e_lit
  fueUnLet64 end0 <| fueUnLet64 0#64 <| fueUnLoad32 0#32 <| fueUnLet64 0#64 <|
    fueUnLet64 0#64 <| fueUnLet64 0#64 <| fueUnLet64 0#64 <| fueUnLet64 0#64 <|
    fueUnLet64 0#64 e_off

private noncomputable def fuePass2SceProj
    (hp ctrl_off cv nl pWvec pWstk pLm pVals pTmp pFlags : BitVec 64)
    (Jp2_l : Cont [Ty.bits 64]) (v2 : BitVec 64) (lit2 : BitVec 32)
    (off0 end0 off1 nend : BitVec 64) (Jc_p2 : Cont [Ty.bits 64, Ty.bits 64]) :
    Expr Val Cont [Ty.bits 64] :=
  let e_m := match fuePass2MarkExpr hp ctrl_off cv nl pWvec pWstk pLm pVals pTmp pFlags
      Jp2_l v2 lit2 off0 end0 with
    | .group (sig := [[Ty.bits 64, .bool]]) blks _ =>
      match blks ((fun _ _ => True), ()) with
      | .cons bm .nil => bm (0#64, (true, ()))
    | _ => .ret (.imm 0#64, ())
  let e_mex := fueJnzF <| fueUnLetBool false e_m
  let e_jnz := match e_mex with
    | .group (sig := [[Ty.bits 64, Ty.bits 64]]) _ k => k (Jc_p2, ())
    | _ => .ret (.imm 0#64, ())
  let e_nlit := fueUnLet32 0#32 <| fueJnzT e_jnz
  let e_off1 := fueUnLet64 off1 <| fueUnLoad32 0#32 <| fueUnLet64 0#64 <| fueUnLet64 0#64 <|
    fueUnLet64 0#64 <| fueUnLet64 0#64 <| fueUnLet64 0#64 e_nlit
  fueUnLet64 nend <| fueUnLet64 0#64 <| fueUnLoad32 0#32 <| fueUnLet64 0#64 <|
    fueUnLet64 0#64 <| fueUnLet64 0#64 <| fueUnLet64 0#64 <| fueUnLet64 0#64 <|
    fueUnLet64 0#64 e_off1

private noncomputable def fuePass1BodyExpr
    (hp ctrl_off cv nl pWvec pWstk pLm pVals pTmp pFlags : BitVec 64)
    (Jp1 : Cont [Ty.bits 64]) (Jp2 : Cont []) (v1 : BitVec 64) : Expr Val Cont [Ty.bits 64] :=
  match fueAfterPrologue hp ctrl_off cv nl pWvec pWstk pLm pVals pTmp pFlags with
  | .group (sig := [[Ty.bits 64]]) blks _ =>
    match blks (Jp1, ()) with
    | .cons b1 .nil =>
      match b1 (v1, ()) with
      | .group (sig := [[]]) _ body => body (Jp2, ())
      | _ => .ret (.imm 0#64, ())
  | _ => .ret (.imm 0#64, ())

private noncomputable def fuePass1SgnExpr
    (hp ctrl_off cv nl pWvec pWstk pLm pVals pTmp pFlags : BitVec 64)
    (Jp1 : Cont [Ty.bits 64]) (Jp2 : Cont []) (v1 : BitVec 64) (Jc1 : Cont []) :
    Expr Val Cont [Ty.bits 64] :=
  let e_v := fueJnzT <| fueUnLetBool true <|
    fuePass1BodyExpr hp ctrl_off cv nl pWvec pWstk pLm pVals pTmp pFlags Jp1 Jp2 v1
  let e_inc := fueJnzT <| fueUnLetBool true <| fueUnLoad64 0#64 <| fueUnLet64 0#64 e_v
  let e_fv := match e_inc with
    | .group (sig := [[]]) _ k => k (Jc1, ())
    | _ => .ret (.imm 0#64, ())
  let e_fl := fueJnzF <| fueUnLetBool false <| fueUnLet32 0#32 <| fueUnLoad32 0#32 <|
    fueUnLet64 0#64 <| fueUnLet64 0#64 e_fv
  fueJnzF <| fueUnLetBool false <| fueUnLet32 0#32 <| fueUnLet32 0#32 <|
    fueUnLet8 0#8 <| fueUnLoad8 0#8 <| fueUnLet64 0#64 <| fueUnLet64 0#64 <|
    fueUnLet64 0#64 e_fl

private theorem fue_sort_u32_tmp_ok {F_cur : List (List Nat)} {cv v2 n : Nat}
    {tmp tmp' : List (BitVec 32)} (hn_le : n ≤ tmp.length)
    (hperm : List.Perm (tmp'.take n) (tmp.take n))
    (hold : ∀ k < n, (tmp[k]?.getD 0#32).toNat < 2 * cv ∧
      LitEquiv (cnfOfClauses F_cur) (2 * v2) (tmp[k]?.getD 0#32).toNat) :
    ∀ k < n, (tmp'[k]?.getD 0#32).toNat < 2 * cv ∧
      LitEquiv (cnfOfClauses F_cur) (2 * v2) (tmp'[k]?.getD 0#32).toNat := by
  intro k hk
  have hk_take : k < (tmp'.take n).length := by
    rw [hperm.length_eq, List.length_take]; omega
  have hmem := hperm.mem_iff.mp (List.getElem_mem hk_take)
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨j, hj, heq⟩
  have hj_n : j < n := by rw [List.length_take] at hj; omega
  have hlen' : n ≤ tmp'.length := by
    have := hperm.length_eq
    rw [List.length_take, List.length_take] at this
    omega
  have heq' : tmp'[k]? = tmp[j]? := by
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    congr 1
    simpa [List.getElem_take] using heq.symm
  rw [heq']
  exact hold j hj_n

private theorem fue_p2_sce_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hEval : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {hp ctrl_off : BitVec 64} {g_len ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h hp2p : FullHdr} {vs0 vp2p : ArrVals} {v2 : BitVec 64}
    {off0 sz0 off1 sz1 : Nat}
    {off1_bv nend_bv nlits_bv off0_bv end0_bv : BitVec 64} {lit2_bv : BitVec 32}
    {lm' : List (BitVec 8)} {R : Mem 64 → Prop} {mm : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jp2_l : Cont [i64]} {Jc_p2 : Cont [i64, i64]}
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h h' vs0 vs' →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFindUnitsArrs vs' ⋆ R) m' → Q (r, ()) m')
    (hJc_p2 : ∀ xs m, (∃ hst vst,
      FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hst vs0 vst ∧
      (Eq (hst.At hp) ⋆ ArrSet hst congFindUnitsArrs vst ⋆ R) m) → Jc_p2 xs m)
    (hst2p : FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hp2p vs0 vp2p)
    (hcfg2 : h.CfgEq hp2p)
    (hlit2_bv : lit2_bv.toNat = 2 * v2.toNat)
    (hlit2_lt : 2 * v2.toNat < 2 * hp2p.cur_vars.toNat)
    (hoff1_bv : off1_bv.toNat = off1) (hnend_bv : nend_bv.toNat = off1 + sz1)
    (hoff0_bv : off0_bv.toNat = off0) (hend0_bv : end0_bv.toNat = off0 + sz0)
    (hnlits_bv : nlits_bv.toNat = 2 * hp2p.cur_vars.toNat)
    (hb2_0 : off0 + sz0 ≤ hp2p.wcap.toNat) (hb2_1 : off1 + sz1 ≤ hp2p.wcap.toNat)
    (hsl2_0 : DenseWatchSliceOk F_cur hp2p.cur_vars.toNat hp2p.arena_len.toNat
      vp2p.arena vp2p.watch_stk (2 * v2.toNat) off0 sz0)
    (hsl2_1 : DenseWatchSliceOk F_cur hp2p.cur_vars.toNat hp2p.arena_len.toNat
      vp2p.arena vp2p.watch_stk (2 * v2.toNat + 1) off1 sz1)
    (hlml : lm'.length = 2 * hp2p.max_vars.toNat)
    (hpref : FueMarkPrefix vp2p.watch_stk off0 (off0 + sz0) hp2p.max_vars.toNat
      hp2p.cur_vars.toNat (2 * v2.toNat) (fun l => v2.toNat < l / 2) F_cur lm')
    (hmm : (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p lm' vp2p.tmp_lits ⋆ R) mm) :
    wp Γ Q X (fuePass2SceProj hp ctrl_off h.cur_vars nlits_bv h.watch_vec h.watch_stk
      h.lit_mark h.values h.tmp_lits h.flags Jp2_l v2 lit2_bv off0_bv end0_bv
      off1_bv nend_bv Jc_p2) mm := by
  have hmx2 := hst2p.coreSt.core.bounds.max_vars_lt
  have hwc2 := hst2p.coreSt.core.bounds.wcap_lt
  unfold dimacsBound at hmx2 hwc2
  have hcv2_le := hst2p.coreSt.core.bounds.cur_vars_le
  have hws_len : vp2p.watch_stk.length = hp2p.wcap.toNat :=
    hst2p.coreSt.arr_lens .watch_stk (by decide)
  have htmp2_len : vp2p.tmp_lits.length = hp2p.max_vars.toNat :=
    hst2p.coreSt.arr_lens .tmp_lits (by decide)
  unfold fuePass2SceProj fuePass2MarkExpr fuePass2Expr fueAfterPrologue
    fueUnLoad64 fueUnLoad32 fueUnLoad8 fueUnLet64 fueUnLet32 fueUnLet8 fueUnLetBool fueJnzT fueJnzF
  refine wp_loop_inv (FueS2Inv hp F_cur h hp2p vp2p v2 off0 sz0 off1 sz1 R)
    (fun xs _ => off1 + sz1 - xs.1.toNat) ?_ ?_
  · intro Js2 hJs2
    sym =>
      fsteps
      ftactic =>
        refine ⟨lm', vp2p.tmp_lits, hlml, htmp2_len,
          by rw [hoff1_bv]; exact Nat.le_refl _, by rw [hoff1_bv]; omega,
          Nat.zero_le _, by rw [hoff1_bv, Nat.add_sub_cancel_left]; exact hsl2_1,
          hpref, fun _ hk => absurd hk (Nat.not_lt_zero _), hmm⟩
  · rintro Js2 ⟨is2, mcnt, ⟨⟩⟩ ms
      ⟨lm_s, tmp_s, hlms, htmps, his_lo, his_hi, hmc_le, hsl_s, hpref_s, htmp_eq, hms⟩ ihs2
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have his_lt : is2.toNat < off1 + sz1 := by rw [← hnend_bv]; bv_omega
          bv_omega
      · ftactic =>
          have his_lt : is2.toNat < off1 + sz1 := by rw [← hnend_bv]; bv_omega
          have his2_2 : (is2 + 2).toNat = is2.toNat + 2 := by bv_omega
          have ⟨his_len, _, hstep_o⟩ := fue_denseSlice_step his_lt hb2_1 hws_len hsl_s
          have ⟨_, _, hsl_r⟩ := hstep_o (by assumption)
          exact ⟨lm_s, tmp_s, hlms, htmps, by rw [his2_2]; omega,
            by rw [his2_2]; omega, hmc_le, by rw [his2_2]; exact hsl_r,
            hpref_s, htmp_eq, hms⟩
      · ftactic =>
          have his_lt : is2.toNat < off1 + sz1 := by rw [← hnend_bv]; bv_omega
          have his2_1 : (is2 + 1).toNat = is2.toNat + 1 := by bv_omega
          have ⟨his_len, hstep_b, _⟩ := fue_denseSlice_step his_lt hb2_1 hws_len hsl_s
          have ⟨hot_lt, hent_b, hsl_r⟩ := hstep_b (by assumption)
          refine wp_join_group (ts := [i64]) (fun (nmc, ⟨⟩) ms' =>
            ∃ lm_n tmp_n, lm_n.length = 2 * hp2p.max_vars.toNat ∧
              tmp_n.length = hp2p.max_vars.toNat ∧
              nmc.toNat ≤ hp2p.cur_vars.toNat ∧
              FueMarkPrefix vp2p.watch_stk off0 (off0 + sz0) hp2p.max_vars.toNat
                hp2p.cur_vars.toNat (2 * v2.toNat) (fun l => v2.toNat < l / 2)
                F_cur lm_n ∧
              (∀ k < nmc.toNat, (tmp_n[k]?.getD 0#32).toNat < 2 * hp2p.cur_vars.toNat ∧
                LitEquiv (cnfOfClauses F_cur) (2 * v2.toNat)
                  (tmp_n[k]?.getD 0#32).toNat) ∧
              (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p lm_n tmp_n ⋆ R) ms') ?_ ?_
          · rintro _ ⟨nmc, ⟨⟩⟩ ms'
              ⟨lm_n, tmp_n, hlmn, htmpn, hnmc_le, hpref_n, htmp_n, hms'⟩
            rw [Blocks.get_here]
            sym =>
              fsteps
              · ftactic => rw [his2_1]; omega
              · ftactic =>
                  exact ⟨lm_n, tmp_n, hlmn, htmpn, by rw [his2_1]; omega,
                    by rw [his2_1]; omega, hnmc_le, by rw [his2_1]; exact hsl_r,
                    hpref_n, htmp_n, hms'⟩
          · intro Js1 hJs1
            let ot := vp2p.watch_stk[is2.toNat]'his_len &&& 2147483647#32
            have hot_x_lt : (ot ^^^ 1#32).toNat < 2 * hp2p.cur_vars.toNat := by
              rw [cg_bv32_xor1_eq_litNeg]; exact fue_nat_xor_one_lt hot_lt
            have hot_x_lm : (ot ^^^ 1#32).toNat < lm_s.length := by rw [hlms]; omega
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i m_pk pk hpk_eq hpk_len hpk_mem
                  subst hpk_eq
                  have hnz_old : lm_s[(ot ^^^ 1#32).toNat]?.getD 0#8 ≠ 0#8 := by
                    rw [List.getElem?_eq_getElem hot_x_lm, Option.getD_some]
                    have h1_bv : (lm_s[(ot ^^^ 1#32).toNat]'hot_x_lm).setWidth 32 = 1#32 := by
                      simpa [ot] using ‹_›
                    intro hz
                    have : (1#32 : BitVec 32).toNat = 0 := by rw [← h1_bv, hz]; decide
                    exact absurd this (by decide)
                  have ⟨_, _, hent_mark, _⟩ := hpref_s.2 (ot ^^^ 1#32).toNat (by omega) hnz_old
                  have hle_eq : LitEquiv (cnfOfClauses F_cur) (2 * v2.toNat) ot.toNat := by
                    rw [cg_bv32_xor1_eq_litNeg] at hent_mark
                    change (cnfOfClauses F_cur).EntailsClause
                      (cnfClause [litNeg (2 * v2.toNat), ot.toNat]) ∧
                      (cnfOfClauses F_cur).EntailsClause
                        (cnfClause [2 * v2.toNat, litNeg ot.toNat])
                    rw [show litNeg (2 * v2.toNat) = 2 * v2.toNat + 1 from
                      fue_two_mul_xor_one v2.toNat]
                    exact ⟨hent_b, hent_mark⟩
                  have hpref3 := fueMarkPrefix_set_nz hpref_s
                    (by rw [← hlms]; exact hot_x_lm) hnz_old 3#8
                  refine wp_join_group (ts := [i64]) (fun (nmc, ⟨⟩) ms' =>
                    ∃ tmp_n, tmp_n.length = hp2p.max_vars.toNat ∧
                      nmc.toNat ≤ hp2p.cur_vars.toNat ∧
                      (∀ k < nmc.toNat,
                        (tmp_n[k]?.getD 0#32).toNat < 2 * hp2p.cur_vars.toNat ∧
                        LitEquiv (cnfOfClauses F_cur) (2 * v2.toNat)
                          (tmp_n[k]?.getD 0#32).toNat) ∧
                      (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p
                        (lm_s.set (ot ^^^ 1#32).toNat 3#8) tmp_n ⋆ R) ms') ?_ ?_
                  · rintro _ ⟨nmc, ⟨⟩⟩ ms' ⟨tmp_n, htmpn, hnmc_le, htmp_n, hms'⟩
                    rw [Blocks.get_here]
                    sym =>
                      fsteps
                      ftactic =>
                        exact ⟨_, tmp_n, by rw [List.length_set, hlms], htmpn, hnmc_le,
                          hpref3, htmp_n, hms'⟩
                  · intro Js2_m hJs2_m
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hmc_cur : mcnt.toNat < hp2p.cur_vars.toNat := by
                            rw [hst2p.coreSt.hdr.cur_vars]; assumption
                          have hmc_lt : mcnt.toNat < tmp_s.length := by rw [htmps]; omega
                          have hmc1 : (mcnt + 1).toNat = mcnt.toNat + 1 := by bv_omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i pk1 hpk1_eq _ pk2 hpk2_eq _ hm2
                              subst hpk1_eq hpk2_eq
                              refine ⟨tmp_s.set mcnt.toNat ot, by rw [List.length_set, htmps],
                                by rw [hmc1]; omega,
                                fun k hk => fue_s2_tmp_set hmc_lt hot_lt hle_eq htmp_eq k
                                  (by rwa [hmc1] at hk),
                                ?_⟩
                              rw [show ot ^^^ 1#32 =
                                    1#32 ^^^ 2147483647#32 &&& vp2p.watch_stk[is2.toNat] by
                                  simp [ot, BitVec.xor_comm, BitVec.and_comm],
                                show ot = 2147483647#32 &&& vp2p.watch_stk[is2.toNat] by
                                  simp [ot, BitVec.and_comm]]
                              exact sep_cast hm2 (by ac_rfl)
                      · ftactic =>
                          refine ⟨tmp_s, htmps, hmc_le, htmp_eq, ?_⟩
                          rw [show ot ^^^ 1#32 =
                                1#32 ^^^ 2147483647#32 &&& vp2p.watch_stk[is2.toNat] by
                              simp [ot, BitVec.xor_comm, BitVec.and_comm]]
                          exact sep_cast hpk_mem (by ac_rfl)
              · ftactic => exact ⟨lm_s, tmp_s, hlms, htmps, hmc_le, hpref_s, htmp_eq, hms⟩
              · ftactic => exact ⟨lm_s, tmp_s, hlms, htmps, hmc_le, hpref_s, htmp_eq, hms⟩
      · ftactic =>
          have his_eq : is2.toNat = off1 + sz1 := by rw [← hnend_bv]; omega
          refine wp_loop_inv (FueC2Inv hp F_cur h hp2p vp2p v2 off0 sz0 tmp_s R)
            (fun xs _ => off0 + sz0 - xs.1.toNat) ?_ ?_
          · intro Jc2 hJc2
            sym =>
              fsteps
              ftactic =>
                refine ⟨lm_s, hlms, by rw [hoff0_bv]; exact Nat.le_refl _,
                  by rw [hoff0_bv]; omega,
                  by rw [hoff0_bv, Nat.add_sub_cancel_left]; exact hsl2_0,
                  by rw [hoff0_bv]; exact hpref_s, hms⟩
          · rintro Jc2 ⟨ic2, ⟨⟩⟩ mc2
              ⟨lm_c, hlmc, hic_lo, hic_hi, hsl_c, hpref_c, hmc2⟩ ihc2
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hic_lt : ic2.toNat < off0 + sz0 := by rw [← hend0_bv]; bv_omega
                  bv_omega
              · ftactic =>
                  have hic_lt : ic2.toNat < off0 + sz0 := by rw [← hend0_bv]; bv_omega
                  have hic2_2 : (ic2 + 2).toNat = ic2.toNat + 2 := by bv_omega
                  have ⟨hic_len, _, hstep_o⟩ := fue_denseSlice_step hic_lt hb2_0 hws_len hsl_c
                  have ⟨_, hms1, hsl_r⟩ := hstep_o (by assumption)
                  have hpref_r := fueClear_step_occ hpref_c
                    (by rw [List.getElem?_eq_getElem hic_len, Option.getD_some]; assumption) hms1
                  exact ⟨lm_c, hlmc, by rw [hic2_2]; omega, by rw [hic2_2]; omega,
                    by rw [hic2_2]; exact hsl_r, by rw [hic2_2]; exact hpref_r, hmc2⟩
              · ftactic =>
                  have hic_lt : ic2.toNat < off0 + sz0 := by rw [← hend0_bv]; bv_omega
                  have hic2_1 : (ic2 + 1).toNat = ic2.toNat + 1 := by bv_omega
                  have ⟨hic_len, hstep_b, _⟩ := fue_denseSlice_step hic_lt hb2_0 hws_len hsl_c
                  have ⟨hot_lt, _, hsl_r⟩ := hstep_b (by assumption)
                  refine wp_join_group (ts := []) (fun _ mc2' =>
                    ∃ lm_c', lm_c'.length = 2 * hp2p.max_vars.toNat ∧
                      FueMarkPrefix vp2p.watch_stk (ic2.toNat + 1) (off0 + sz0)
                        hp2p.max_vars.toNat hp2p.cur_vars.toNat (2 * v2.toNat)
                        (fun l => v2.toNat < l / 2) F_cur lm_c' ∧
                      (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p lm_c' tmp_s ⋆ R) mc2') ?_ ?_
                  · rintro _ ⟨⟩ mc2' ⟨lm_c', hlmc', hpref_c', hmc2'⟩
                    rw [Blocks.get_here]
                    sym =>
                      fsteps
                      · ftactic => rw [hic2_1]; omega
                      · ftactic =>
                          exact ⟨lm_c', hlmc', by rw [hic2_1]; omega, by rw [hic2_1]; omega,
                            by rw [hic2_1]; exact hsl_r, by rw [hic2_1]; exact hpref_c', hmc2'⟩
                  · intro Jcc hJcc
                    let ot := vp2p.watch_stk[ic2.toNat]'hic_len &&& 2147483647#32
                    have hot_lt' : ot.toNat < 2 * hp2p.cur_vars.toNat := hot_lt
                    have hot_lm : ot.toNat < lm_c.length := by rw [hlmc]; omega
                    have hand_mod :
                        (vp2p.watch_stk[ic2.toNat]'hic_len &&& 2147483647#32).toNat =
                          vp2p.watch_stk[ic2.toNat].toNat % 2 ^ 31 := by
                      rw [BitVec.toNat_and, show (2147483647#32).toNat = 2 ^ 31 - 1 from rfl,
                        Nat.and_two_pow_sub_one_eq_mod]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i m_pk pk hpk_eq hpk_len hpk_mem
                          subst hpk_eq
                          refine ⟨_, by rw [List.length_set, hlmc],
                            fueClear_step_bin_set0 hpref_c (List.getElem?_eq_getElem hic_len),
                            ?_⟩
                          rw [hand_mod]
                          exact sep_cast hpk_mem (by ac_rfl)
                      · ftactic =>
                          exact ⟨lm_c, hlmc, fueClear_step_bin_skip hpref_c
                            (List.getElem?_eq_getElem hic_len) (by
                              change ¬ v2.toNat <
                                (vp2p.watch_stk[ic2.toNat]'hic_len &&& 2147483647#32).toNat / 2
                              rw [hand_mod]; exact Nat.not_lt.mpr ‹_›), hmc2⟩
              · ftactic =>
                  have hmc2_base := hmc2
                  refine wp_join_group (ts := []) (fun _ ms => ∃ tmp_s',
                    tmp_s'.length = hp2p.max_vars.toNat ∧
                    (∀ k < mcnt.toNat,
                      (tmp_s'[k]?.getD 0#32).toNat < 2 * hp2p.cur_vars.toNat ∧
                      LitEquiv (cnfOfClauses F_cur) (2 * v2.toNat)
                        (tmp_s'[k]?.getD 0#32).toNat) ∧
                    (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p lm_c tmp_s' ⋆ R) ms) ?_ ?_
                  · rintro _ ⟨⟩ ms ⟨tmp_s', htmps', htmp_eq', hms⟩
                    rw [Blocks.get_here]
                    have hic_eq : ic2.toNat = off0 + sz0 := by rw [← hend0_bv]; omega
                    rw [hic_eq] at hpref_c
                    have hmc2_pack : (Eq (hp2p.At hp) ⋆
                        ArrSet hp2p congFindUnitsArrs
                          ((vp2p.set .lit_mark lm_c).set .tmp_lits tmp_s') ⋆
                        R) ms := by
                      rw [← ArrSet.congr_hdr hcfg2, ← fue_merge_watch]; exact hms
                    have hst_c := fue_state_with_tmp_lm hst2p hlmc htmps' (fueClear_done hpref_c)
                    let I_eq : Tup Val [i64] → Mem 64 → Prop := fun xs meq =>
                      ∃ heq veq,
                        FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h heq vs0 veq ∧
                        heq.cur_vars = hp2p.cur_vars ∧ veq.tmp_lits = tmp_s' ∧
                        xs.1.toNat ≤ mcnt.toNat ∧
                        (Eq (heq.At hp) ⋆ ArrSet heq congFindUnitsArrs veq ⋆ R) meq
                    refine wp_loop_inv I_eq (fun xs _ => mcnt.toNat - xs.1.toNat) ?_ ?_
                    · intro Jeq hJeq
                      sym =>
                        fsteps
                        ftactic => exact ⟨hp2p, _, hst_c, rfl, rfl, Nat.zero_le _, hmc2_pack⟩
                    · rintro Jeq ⟨k, ⟨⟩⟩ meq ⟨heq, veq, hste, hcv_e, htmp_e, hk_le, hmeq⟩ iheq
                      rw [Blocks.get_here]
                      rw [← ArrSet.congr_hdr hste.coreSt.hdr.cfg, fue_carve_watch] at hmeq
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hk_lt : k.toNat < mcnt.toNat := by assumption
                            have hveq_len := hste.coreSt.arr_lens .tmp_lits (by decide)
                            change veq.tmp_lits.length = heq.max_vars.toNat at hveq_len
                            have hmx_e : heq.max_vars = h.max_vars :=
                              congrArg FullHdrCfg.max_vars hste.coreSt.hdr.cfg
                            have hmx_p : hp2p.max_vars = h.max_vars :=
                              congrArg FullHdrCfg.max_vars hst2p.coreSt.hdr.cfg
                            have hktmp : k.toNat < veq.tmp_lits.length := by
                              rw [hveq_len, hmx_e, ← hmx_p]; omega
                            let ek := veq.tmp_lits[k.toNat]'hktmp
                            have hek_eq : ek = tmp_s'[k.toNat]'(by omega) := by
                              dsimp only [ek]; simp only [htmp_e]
                            have ⟨hek_lt, hek_eqv⟩ := htmp_eq' k.toNat hk_lt
                            rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
                              ← hek_eq] at hek_lt hek_eqv
                            rw [← hcv_e] at hek_lt
                            have hlit_lt_e : lit2_bv.toNat < 2 * heq.cur_vars.toNat := by
                              rw [hlit2_bv, hcv_e]; exact hlit2_lt
                            rw [← hlit2_bv] at hek_eqv
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rw [← fue_carve_watch,
                                  ArrSet.congr_hdr hste.coreSt.hdr.cfg] at hmeq
                                refine fue_call_evalEquiv hEval hste hlit_lt_e hek_lt hek_eqv
                                  hmeq fun r h' vs' m' hst' hcv htmp_keep hr2 hm_pack => ?_
                                have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact hQ 20#64 h' vs' m' hst' (Or.inr rfl)
                                        (fun _ => hr2 (by assumption)) hm_pack
                                  · ftactic => rw [hk1]; omega
                                  · ftactic =>
                                      exact ⟨h', vs', hst', by rw [hcv, hcv_e],
                                        htmp_keep.trans htmp_e, by rw [hk1]; omega, hm_pack⟩
                        · ftactic =>
                            rw [← fue_carve_watch, ArrSet.congr_hdr hste.coreSt.hdr.cfg] at hmeq
                            exact ⟨heq, veq, hste, hmeq⟩
                        · ftactic =>
                            rw [← fue_carve_watch, ArrSet.congr_hdr hste.coreSt.hdr.cfg] at hmeq
                            exact ⟨heq, veq, hste, hmeq⟩
                  · intro Jsort hJsort
                    unfold fue_watch_mem at hmc2_base
                    let R_sort : Mem 64 → Prop :=
                      Eq (hp2p.At hp) ⋆
                        ArrSet h (List.filter (fun x => decide ¬x ∈ fueWatchTags)
                          congFindUnitsArrs) vp2p ⋆
                        array (t := i8) h.lit_mark lm_c ⋆
                        array (t := i32) h.watch_stk vp2p.watch_stk ⋆
                        array (t := i32) h.watch_vec vp2p.watch_vec ⋆ R
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hSort
                          have hmc_tr : (mcnt.setWidth 32).toNat = mcnt.toNat :=
                            Proofs.Common.bv64_setWidth32_toNat (by omega)
                          refine ⟨tmp_s, R_sort, by rw [hmc_tr, htmps]; omega, ?_, ?_⟩
                          · dsimp only [R_sort]
                            exact sep_cast hmc2_base (by
                              simp only [sep_assoc]
                              rw [← sep_assoc (array (t := i8) h.lit_mark lm_c)
                                (array (t := i32) h.tmp_lits tmp_s),
                                sep_comm (array (t := i8) h.lit_mark lm_c)]
                              ac_rfl)
                          · intro tmp_s' m' hlen' hperm' _ hm'
                            rw [hmc_tr] at hperm'
                            dsimp only [R_sort] at hm'
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact ⟨tmp_s', by rw [hlen', htmps],
                                  fue_sort_u32_tmp_ok (by omega) hperm' htmp_eq,
                                  sep_cast hm' (by ac_rfl)⟩
                      · ftactic =>
                          exact ⟨tmp_s, htmps, htmp_eq, sep_cast hmc2_base (by ac_rfl)⟩
                      · ftactic =>
                          exact ⟨tmp_s, htmps, htmp_eq, sep_cast hmc2_base (by ac_rfl)⟩

private theorem fue_p2_mark_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hEval : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {hp ctrl_off : BitVec 64} {g_len ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h hp2p : FullHdr} {vs0 vp2p : ArrVals} {v2 : BitVec 64}
    {off0 sz0 off1 sz1 : Nat} {off0_bv end0_bv nlits_bv : BitVec 64} {lit2_bv : BitVec 32}
    {R : Mem 64 → Prop} {mp2 : Mem 64} {Q : Post [i64]} {X : XPost} {Jp2_l : Cont [i64]}
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h h' vs0 vs' →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFindUnitsArrs vs' ⋆ R) m' → Q (r, ()) m')
    (ihp2 : ∀ (ys : Tup Val [i64]) (m' : Mem 64),
      h.cur_vars.toNat - ys.1.toNat < h.cur_vars.toNat - v2.toNat →
      (∃ hp2q vp2q,
        FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hp2q vs0 vp2q ∧
        ys.1.toNat ≤ hp2q.cur_vars.toNat ∧
        (Eq (hp2q.At hp) ⋆ ArrSet hp2q congFindUnitsArrs vp2q ⋆ R) m') →
      Jp2_l ys m')
    (hst2p : FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hp2p vs0 vp2p)
    (hcfg2 : h.CfgEq hp2p)
    (hv2_lt_h : v2.toNat < h.cur_vars.toNat)
    (hv2_shl_eq : (v2 <<< (1 : Nat)) = BitVec.ofNat 64 (2 * v2.toNat))
    (hlit2_bv : lit2_bv = BitVec.setWidth 32 (v2 <<< (1 : Nat)))
    (hoff0_bv : off0_bv.toNat = off0) (hend0_bv : end0_bv.toNat = off0 + sz0)
    (hnl_eq : nlits_bv = BitVec.ofNat 64 (2 * h.cur_vars.toNat))
    (hnl_toNat : nlits_bv.toNat = 2 * hp2p.cur_vars.toNat)
    (hb2_0 : off0 + sz0 ≤ hp2p.wcap.toNat) (hb2_1 : off1 + sz1 ≤ hp2p.wcap.toNat)
    (hwv2_2 : 2 * (2 * v2.toNat + 1) < vp2p.watch_vec.length)
    (hwv2_3 : 2 * (2 * v2.toNat + 1) + 1 < vp2p.watch_vec.length)
    (hoff1_bv : (BitVec.setWidth 64 (vp2p.watch_vec[2 * (2 * v2.toNat + 1)]'hwv2_2)).toNat = off1)
    (hnend_bv : (BitVec.setWidth 64 (vp2p.watch_vec[2 * (2 * v2.toNat + 1)]'hwv2_2) +
      BitVec.setWidth 64 (vp2p.watch_vec[2 * (2 * v2.toNat + 1) + 1]'hwv2_3)).toNat =
      off1 + sz1)
    (hsl2_0 : DenseWatchSliceOk F_cur hp2p.cur_vars.toNat hp2p.arena_len.toNat
      vp2p.arena vp2p.watch_stk (2 * v2.toNat) off0 sz0)
    (hsl2_1 : DenseWatchSliceOk F_cur hp2p.cur_vars.toNat hp2p.arena_len.toNat
      vp2p.arena vp2p.watch_stk (2 * v2.toNat + 1) off1 sz1)
    (hmp2p_w : (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p vp2p.lit_mark vp2p.tmp_lits ⋆ R) mp2) :
    wp Γ Q X (fuePass2MarkExpr hp ctrl_off h.cur_vars nlits_bv h.watch_vec h.watch_stk h.lit_mark
      h.values h.tmp_lits h.flags Jp2_l v2 lit2_bv off0_bv end0_bv) mp2 := by
  have hmx2 := hst2p.coreSt.core.bounds.max_vars_lt
  have hwc2 := hst2p.coreSt.core.bounds.wcap_lt
  unfold dimacsBound at hmx2 hwc2
  have hcv2_le := hst2p.coreSt.core.bounds.cur_vars_le
  have hws2_len : vp2p.watch_stk.length = hp2p.wcap.toNat :=
    hst2p.coreSt.arr_lens .watch_stk (by decide)
  have hlm2_len : vp2p.lit_mark.length = 2 * hp2p.max_vars.toNat :=
    hst2p.coreSt.arr_lens .lit_mark (by decide)
  have htmp2_len : vp2p.tmp_lits.length = hp2p.max_vars.toNat :=
    hst2p.coreSt.arr_lens .tmp_lits (by decide)
  have hv2_lt : v2.toNat < hp2p.cur_vars.toNat := by
    rw [hst2p.coreSt.hdr.cur_vars]; exact hv2_lt_h
  have hv2_1 : (v2 + 1#64).toNat = v2.toNat + 1 := by bv_omega
  have hlit2_nat : lit2_bv.toNat = 2 * v2.toNat := by
    rw [hlit2_bv, hv2_shl_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hnlit2_nat : (lit2_bv ^^^ 1#32).toNat = 2 * v2.toNat + 1 := by
    rw [cg_bv32_xor1_eq_litNeg]; change lit2_bv.toNat ^^^ 1 = _
    rw [hlit2_nat, fue_two_mul_xor_one]
  let P_st : Tup Val [] → Mem 64 → Prop := fun _ mst =>
    ∃ hst vst, FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hst vs0 vst ∧
      (Eq (hst.At hp) ⋆ ArrSet hst congFindUnitsArrs vst ⋆ R) mst
  unfold fuePass2MarkExpr fuePass2Expr fueAfterPrologue
    fueUnLoad64 fueUnLoad32 fueUnLoad8 fueUnLet64 fueUnLet32 fueUnLet8 fueUnLetBool fueJnzT fueJnzF
  refine wp_loop_inv (FueM2Inv hp F_cur h hp2p vp2p v2 off0 sz0 R)
    (fun (im2, _, _) _ => off0 + sz0 - im2.toNat) ?_ ?_
  · intro Jm2 hJm2
    sym =>
      fsteps
      ftactic =>
        refine ⟨vp2p.lit_mark, hlm2_len,
          by rw [hoff0_bv]; exact Nat.le_refl _, by rw [hoff0_bv]; omega,
          ?_, ?_, fun _ => hst2p.marks, hmp2p_w⟩
        · rw [hoff0_bv, Nat.add_sub_cancel_left]; exact hsl2_0
        · rw [hoff0_bv]; exact fueMarkPrefix_init hlm2_len hst2p.marks
  · rintro Jm2 ⟨im2, mkd, ⟨⟩⟩ mm ⟨lm', hlml, him_lo, him_hi, hslm, hpref, hmkf, hmm⟩ ihm2
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have him_lt : im2.toNat < off0 + sz0 := by
            rw [← hend0_bv]; exact ‹BitVec.toNat im2 < end0_bv.toNat›
          have him2_2 : (im2 + 2).toNat = im2.toNat + 2 := by bv_omega
          bv_omega
      · ftactic =>
          have him_lt : im2.toNat < off0 + sz0 := by
            rw [← hend0_bv]; exact ‹BitVec.toNat im2 < end0_bv.toNat›
          have him2_2 : (im2 + 2).toNat = im2.toNat + 2 := by bv_omega
          have ⟨hi_len, _, hstep_o⟩ := fue_denseSlice_step him_lt hb2_0 hws2_len hslm
          have ⟨_, _, hsl_r⟩ := hstep_o ‹_›
          refine ⟨lm', hlml, by rw [him2_2]; omega, by rw [him2_2]; omega,
            by rw [him2_2]; exact hsl_r, fueMarkPrefix_mono (by rw [him2_2]; omega) hpref,
            hmkf, hmm⟩
      · ftactic =>
          have him_lt : im2.toNat < off0 + sz0 := by
            rw [← hend0_bv]; exact ‹BitVec.toNat im2 < end0_bv.toNat›
          have him2_1 : (im2 + 1).toNat = im2.toNat + 1 := by bv_omega
          have ⟨hi_len, hstep_b, _⟩ := fue_denseSlice_step him_lt hb2_0 hws2_len hslm
          have ⟨hot_lt, hent_b, hsl_r⟩ := hstep_b ‹_›
          let Pm_step : Tup Val [.bool] → Mem 64 → Prop := fun (nmk, _) mm' =>
            ∃ lm'', lm''.length = 2 * hp2p.max_vars.toNat ∧
              FueMarkPrefix vp2p.watch_stk off0 (im2.toNat + 1) hp2p.max_vars.toNat
                hp2p.cur_vars.toNat (2 * v2.toNat) (fun l => v2.toNat < l / 2) F_cur lm'' ∧
              (nmk = false → ∀ l < 2 * hp2p.max_vars.toNat, lm''[l]?.getD 0#8 = 0#8) ∧
              (Eq (hp2p.At hp) ⋆ fue_watch_mem h vp2p lm'' vp2p.tmp_lits ⋆ R) mm'
          refine wp_join_group (ts := [.bool]) Pm_step ?_ ?_
          · rintro _ ⟨nmk, ⟨⟩⟩ mm' ⟨lm'', hlml'', hpref'', hmkf'', hmm'⟩
            rw [Blocks.get_here]
            sym =>
              fsteps
              · ftactic => bv_omega
              · ftactic =>
                  refine ⟨lm'', hlml'', by rw [him2_1]; omega, by rw [him2_1]; omega,
                    by rw [him2_1]; exact hsl_r, by rw [him2_1]; exact hpref'', hmkf'', hmm'⟩
          · intro Jm2c hJm2c
            let ot := vp2p.watch_stk[im2.toNat]'hi_len &&& 0x7FFFFFFF#32
            have hot_lm : ot.toNat < lm'.length := by dsimp only [ot]; rw [hlml]; omega
            rw [hnl_eq]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hand_mod : ot.toNat = vp2p.watch_stk[im2.toNat].toNat % 2 ^ 31 := by
                    dsimp only [ot]
                    rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1
                      from rfl, Nat.and_two_pow_sub_one_eq_mod]
                  have hot_div : v2.toNat < ot.toNat / 2 := by
                    rw [hand_mod]; exact ‹v2.toNat < vp2p.watch_stk[im2.toNat].toNat % 2 ^ 31 / 2›
                  rename_i m_pk pk hpk_eq hpk_len hpk_mem
                  subst hpk_eq
                  refine ⟨lm'.set (vp2p.watch_stk[im2.toNat].toNat % 2 ^ 31) 1#8,
                    by rw [List.length_set, hlml], ?_, fun hf => Bool.noConfusion hf,
                    sep_cast hpk_mem (by ac_rfl)⟩
                  rw [← hand_mod]
                  exact fueMarkPrefix_set hpref him_lo (List.getElem?_eq_getElem hi_len)
                    ‹_› hot_lt hcv2_le hot_div hent_b 1#8
              · ftactic =>
                  exact ⟨lm', hlml, fueMarkPrefix_mono (by omega) hpref, hmkf, hmm⟩
      · ftactic =>
          have him_eq : im2.toNat = off0 + sz0 := by
            rw [hend0_bv] at hc; rw [← hend0_bv]; omega
          rw [him_eq] at hpref
          refine wp_join_group (ts := [i64, i64]) (fun _ mc' => P_st () mc') ?_ ?_
          · rintro _ ⟨_, _, ⟨⟩⟩ mc' ⟨hc', vc', hstc', hmc'⟩
            rw [Blocks.get_here]
            sym =>
              fsteps
              · ftactic => bv_omega
              · ftactic =>
                  refine ⟨hc', vc', hstc', ?_, hmc'⟩
                  change (v2 + 1).toNat ≤ hc'.cur_vars.toNat
                  rw [show (v2 + 1).toNat = v2.toNat + 1 from hv2_1, hstc'.coreSt.hdr.cur_vars,
                    ← hst2p.coreSt.hdr.cur_vars]
                  omega
          · intro Jc_p2 hJc_p2
            have hwv2_2 : (2 * (lit2_bv ^^^ 1#32).toNat) < vp2p.watch_vec.length := by
              rw [hnlit2_nat]; omega
            have hwv2_3 : (2 * (lit2_bv ^^^ 1#32).toNat + 1) < vp2p.watch_vec.length := by
              rw [hnlit2_nat]; omega
            have hoff1_eq : (BitVec.setWidth 64 (vp2p.watch_vec[2 *
                (lit2_bv ^^^ 1#32).toNat]'hwv2_2)).toNat = off1 := by
              simpa only [hnlit2_nat] using hoff1_bv
            have hnend_eq : (BitVec.setWidth 64 (vp2p.watch_vec[2 *
                (lit2_bv ^^^ 1#32).toNat]'hwv2_2) +
                BitVec.setWidth 64
                  (vp2p.watch_vec[2 * (lit2_bv ^^^ 1#32).toNat + 1]'hwv2_3)).toNat =
                off1 + sz1 := by
              simpa only [hnlit2_nat] using hnend_bv
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact fue_p2_sce_wp (Jp2_l := Jp2_l) (lit2_bv := lit2_bv) Γ hSort hEval hQ
                    (fun xs m ⟨hst, vst, hst_s, hm_s⟩ =>
                      hJc_p2 xs m ⟨hst, vst, hst_s, hm_s⟩)
                    hst2p hcfg2 hlit2_nat (by omega)
                    hoff1_eq hnend_eq hoff0_bv hend0_bv hnl_toNat
                    hb2_0 hb2_1 hsl2_0 hsl2_1 hlml hpref hmm
              · ftactic =>
                  have hmkf_eq : mkd = false := by assumption
                  have hmm_pack : (Eq (hp2p.At hp) ⋆
                      ArrSet hp2p congFindUnitsArrs
                        ((vp2p.set .lit_mark lm').set .tmp_lits vp2p.tmp_lits) ⋆ R) mm := by
                    rw [← ArrSet.congr_hdr hcfg2, ← fue_merge_watch]
                    exact hmm
                  exact ⟨hp2p, _, fue_state_with_tmp_lm hst2p hlml htmp2_len (hmkf hmkf_eq),
                    hmm_pack⟩

private theorem fue_p2_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hEval : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {hp ctrl_off : BitVec 64} {g_len ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h hp2 : FullHdr} {vs0 vp2 : ArrVals} {R : Mem 64 → Prop} {mp2_0 : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hQ : ∀ r h' vs' m',
      FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h h' vs0 vs' →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFindUnitsArrs vs' ⋆ R) m' → Q (r, ()) m')
    (hst2 : FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hp2 vs0 vp2)
    (hmp2 : (Eq (hp2.At hp) ⋆ ArrSet hp2 congFindUnitsArrs vp2 ⋆ R) mp2_0) :
    wp Γ Q X (fuePass2Expr hp ctrl_off h.cur_vars (h.cur_vars <<< (1 : Nat))
      h.watch_vec h.watch_stk h.lit_mark h.values h.tmp_lits h.flags) mp2_0 := by
  unfold fuePass2Expr fueAfterPrologue fueUnLoad64 fueUnLet64
  let I_p2 : Tup Val [i64] → Mem 64 → Prop := fun xs mp2 =>
    ∃ hp2p vp2p,
      FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hp2p vs0 vp2p ∧
      xs.1.toNat ≤ hp2p.cur_vars.toNat ∧
      (Eq (hp2p.At hp) ⋆ ArrSet hp2p congFindUnitsArrs vp2p ⋆ R) mp2
  let P_st : Tup Val [] → Mem 64 → Prop := fun _ mst =>
    ∃ hst vst, FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hst vs0 vst ∧
      (Eq (hst.At hp) ⋆ ArrSet hst congFindUnitsArrs vst ⋆ R) mst
  refine wp_loop_inv I_p2 (fun xs _ => h.cur_vars.toNat - xs.1.toNat) ?_ ?_
  · intro Jp2_l hJp2_l
    sym =>
      fsteps
      ftactic => exact ⟨hp2, vp2, hst2, Nat.zero_le _, hmp2⟩
  · rintro Jp2_l ⟨v2, ⟨⟩⟩ mp2 ⟨hp2p, vp2p, hst2p, hv2_le, hmp2p⟩ ihp2
    refine wp_join_group (ts := []) P_st ?_ ?_
    · rintro _ ⟨⟩ me ⟨he, ve, hste, hme⟩
      rw [Blocks.get_here]
      let P_ret : Tup Val [i64] → Mem 64 → Prop := fun xs mf =>
        ∃ hf vf, FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hf vs0 vf ∧
          (xs.1 = 1#64 ∨ xs.1 = 20#64) ∧ (xs.1 = 20#64 → F0.Unsat) ∧
          (Eq (hf.At hp) ⋆ ArrSet hf congFindUnitsArrs vf ⋆ R) mf
      refine wp_join_group (ts := [i64]) P_ret ?_ ?_
      · rintro _ ⟨r, ⟨⟩⟩ mf ⟨hf, vf, hstf, hr, h20, hmf⟩
        rw [Blocks.get_here]
        sym =>
          fsteps
          ftactic => exact hQ r hf vf mf hstf hr h20 hmf
      · intro Jret hJret
        sym =>
          fsteps
          · ftactic =>
              exact ⟨he, ve, hste, Or.inr rfl, fun _ =>
                cg_unsat_of_inconsistent hste.coreSt.core.witness ‹_›, hme⟩
          · ftactic =>
              exact ⟨he, ve, hste, Or.inl rfl,
                fun hbad => absurd hbad (by decide), hme⟩
    · intro Jex2 hJex2
      have hmx2 := hst2p.coreSt.core.bounds.max_vars_lt
      have hwc2 := hst2p.coreSt.core.bounds.wcap_lt
      unfold dimacsBound at hmx2 hwc2
      have hcv2_le := hst2p.coreSt.core.bounds.cur_vars_le
      have hfl2_len : vp2p.flags.length = hp2p.max_vars.toNat :=
        hst2p.coreSt.arr_lens .flags (by decide)
      have hval2_len : vp2p.values.length = 2 * hp2p.max_vars.toNat :=
        hst2p.coreSt.arr_lens .values (by decide)
      have hwv2_len : vp2p.watch_vec.length = 4 * hp2p.max_vars.toNat :=
        hst2p.coreSt.arr_lens .watch_vec (by decide)
      have hws2_len : vp2p.watch_stk.length = hp2p.wcap.toNat :=
        hst2p.coreSt.arr_lens .watch_stk (by decide)
      have hlm2_len : vp2p.lit_mark.length = 2 * hp2p.max_vars.toNat :=
        hst2p.coreSt.arr_lens .lit_mark (by decide)
      have htmp2_len : vp2p.tmp_lits.length = hp2p.max_vars.toNat :=
        hst2p.coreSt.arr_lens .tmp_lits (by decide)
      have hcfg2 := hst2p.coreSt.hdr.cfg
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hv2_lt : v2.toNat < hp2p.cur_vars.toNat := by
              rw [hst2p.coreSt.hdr.cur_vars]; exact ‹BitVec.toNat v2 < h.cur_vars.toNat›
            have hv2_1 : (v2 + 1#64).toNat = v2.toNat + 1 := by bv_omega
            have hfl2_bd : v2.toNat < vp2p.flags.length := by omega
            have hv2_shl : (v2 <<< (1 : BitVec 64)).toNat = 2 * v2.toNat := by
              simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
            have hval2_bd : (v2 <<< (1 : BitVec 64)).toNat < vp2p.values.length := by
              rw [hv2_shl]; omega
            refine wp_join_group (ts := []) P_st ?_ ?_
            · rintro _ ⟨⟩ mc2 ⟨hc2, vc2, hstc2, hmc2⟩
              sym =>
                fsteps
                · ftactic => bv_omega
                · ftactic =>
                    refine ⟨hc2, vc2, hstc2, ?_, hmc2⟩
                    change (v2 + 1#64).toNat ≤ hc2.cur_vars.toNat
                    rw [hv2_1, hstc2.coreSt.hdr.cur_vars, ← hst2p.coreSt.hdr.cur_vars]
                    omega
            · intro Jc2 hJc2
              have hv2_shl_eq : (v2 <<< (1 : Nat)) = BitVec.ofNat 64 (2 * v2.toNat) :=
                fue_bv64_shl1_nat_eq (by omega)
              rw [← ArrSet.congr_hdr hcfg2, fue_carve_fv] at hmp2p
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rw [← fue_carve_fv, ArrSet.congr_hdr hcfg2] at hmp2p
                    exact ⟨hp2p, vp2p, hst2p, hmp2p⟩
                · ftactic =>
                    rw [← fue_carve_fv, ArrSet.congr_hdr hcfg2] at hmp2p
                    exact ⟨hp2p, vp2p, hst2p, hmp2p⟩
                · ftactic =>
                          rw [← fue_carve_fv, ArrSet.congr_hdr hcfg2] at hmp2p
                          let lit2 := (BitVec.ofNat 64 (2 * v2.toNat)).setWidth 32
                          have hlit2_nat : lit2.toNat = 2 * v2.toNat := by
                            dsimp only [lit2]
                            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                          have hlit2_lt : lit2.toNat < 2 * hp2p.cur_vars.toNat := by
                            rw [hlit2_nat]; omega
                          have hlit2_shl_eq : (lit2.setWidth 64 <<< (1 : Nat)) =
                              BitVec.ofNat 64 (2 * lit2.toNat) :=
                            fue_bv64_shl1_nat_eq (by
                              rw [BitVec.toNat_setWidth,
                                Nat.mod_eq_of_lt (Nat.lt_trans lit2.isLt (by decide))]
                              omega)
                          have hlit2_shl : (lit2.setWidth 64 <<< 1#64).toNat =
                              2 * lit2.toNat := by
                            change (lit2.setWidth 64 <<< (1 : Nat)).toNat = 2 * lit2.toNat
                            rw [hlit2_shl_eq, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega)]
                          have hwv2_0 : (lit2.setWidth 64 <<< 1#64).toNat <
                              vp2p.watch_vec.length := by
                            rw [hlit2_shl, hlit2_nat]; omega
                          have hwv2_1 : ((lit2.setWidth 64 <<< 1#64) + 1#64).toNat <
                              vp2p.watch_vec.length := by
                            have hadd : ((lit2.setWidth 64 <<< 1#64) + 1#64).toNat =
                                2 * lit2.toNat + 1 := by
                              rw [BitVec.toNat_add, hlit2_shl,
                                show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            rw [hadd, hlit2_nat]; omega
                          obtain ⟨hb2_0, hsl2_0⟩ :=
                            fue_dense_slices hst2p.coreSt.core hlit2_lt
                          rw [hlit2_nat] at hb2_0 hsl2_0
                          have hnlit2_nat : (lit2 ^^^ 1#32).toNat = 2 * v2.toNat + 1 := by
                            rw [cg_bv32_xor1_eq_litNeg]; change lit2.toNat ^^^ 1 = _
                            rw [hlit2_nat, fue_two_mul_xor_one]
                          have hnlit2_lt : (lit2 ^^^ 1#32).toNat <
                              2 * hp2p.cur_vars.toNat := by
                            rw [hnlit2_nat]; omega
                          obtain ⟨hb2_1, hsl2_1⟩ :=
                            fue_dense_slices hst2p.coreSt.core hnlit2_lt
                          rw [hnlit2_nat] at hb2_1 hsl2_1
                          have hwv2_2 : (2 * (lit2 ^^^ 1#32).toNat) <
                              vp2p.watch_vec.length := by
                            rw [hnlit2_nat]; omega
                          have hwv2_3 : (2 * (lit2 ^^^ 1#32).toNat + 1) <
                              vp2p.watch_vec.length := by
                            rw [hnlit2_nat]; omega
                          let off0 := watchOff vp2p.watch_vec (2 * v2.toNat)
                          let sz0 := watchSize vp2p.watch_vec (2 * v2.toNat)
                          let off1 := watchOff vp2p.watch_vec (2 * v2.toNat + 1)
                          let sz1 := watchSize vp2p.watch_vec (2 * v2.toNat + 1)
                          have hoff0_eq :
                              (BitVec.setWidth 64 (vp2p.watch_vec[4 * v2.toNat]'
                                (by omega))).toNat = off0 :=
                            fue_wvec_off (by omega) (by omega)
                          have hend0_eq :
                              (vp2p.watch_vec[4 * v2.toNat]' (by omega)).toNat +
                                (vp2p.watch_vec[4 * v2.toNat + 1]' (by omega)).toNat =
                                  off0 + sz0 :=
                            fue_wvec_add_toNat (by omega) (by omega) (by omega) (by omega)
                          have hmp2p_w : (Eq (hp2p.At hp) ⋆
                              fue_watch_mem h vp2p vp2p.lit_mark vp2p.tmp_lits ⋆ R) mp2 := by
                            have hw := hmp2p
                            rw [← ArrSet.congr_hdr hcfg2] at hw
                            rw [fue_carve_watch] at hw
                            exact hw
                          have hnl_eq : (h.cur_vars <<< (1 : Nat)) =
                              BitVec.ofNat 64 (2 * h.cur_vars.toNat) :=
                            fue_bv64_shl1_nat_eq (by rw [← hst2p.coreSt.hdr.cur_vars]; omega)
                          have hnl_toNat : (h.cur_vars <<< (1 : Nat)).toNat =
                              2 * hp2p.cur_vars.toNat := by
                            rw [hnl_eq, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by rw [← hst2p.coreSt.hdr.cur_vars]; omega),
                              hst2p.coreSt.hdr.cur_vars]
                          have hoff1_bv : (BitVec.setWidth 64 (vp2p.watch_vec[2 *
                              (2 * v2.toNat + 1)]'(by rw [← hnlit2_nat]; exact hwv2_2))).toNat =
                              off1 :=
                            fue_wvec_off rfl (by rw [← hnlit2_nat]; exact hwv2_2)
                          have hnend_sum := fue_wvec_add_toNat (l := 2 * v2.toNat + 1) rfl rfl
                            (by rw [← hnlit2_nat]; exact hwv2_2)
                            (by rw [← hnlit2_nat]; exact hwv2_3)
                          have hnend_bv : (BitVec.setWidth 64 (vp2p.watch_vec[2 *
                              (2 * v2.toNat + 1)]'(by rw [← hnlit2_nat]; exact hwv2_2)) +
                              BitVec.setWidth 64 (vp2p.watch_vec[2 * (2 * v2.toNat + 1) + 1]'(by
                                rw [← hnlit2_nat]; exact hwv2_3))).toNat = off1 + sz1 := by
                            have hb1 : off1 + sz1 < 2 ^ 64 := by omega
                            bv_omega
                          have hend0_bv : (BitVec.setWidth 64 (vp2p.watch_vec[4 *
                              v2.toNat]'(by omega)) +
                              BitVec.setWidth 64 (vp2p.watch_vec[4 * v2.toNat + 1]'(by
                                omega))).toNat = off0 + sz0 := by
                            have hb0 : off0 + sz0 < 2 ^ 64 := by omega
                            bv_omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact fue_p2_mark_wp Γ hSort hEval hQ
                                (fun ys m' hdec hy => ihp2 ys m' hdec hy)
                                hst2p hcfg2 ‹BitVec.toNat v2 < h.cur_vars.toNat›
                                hv2_shl_eq rfl hoff0_eq hend0_bv hnl_eq hnl_toNat
                                hb2_0 hb2_1 (by rw [← hnlit2_nat]; exact hwv2_2)
                                (by rw [← hnlit2_nat]; exact hwv2_3) hoff1_bv hnend_bv
                                hsl2_0 hsl2_1 hmp2p_w
        · ftactic => exact ⟨hp2p, vp2p, hst2p, hmp2p⟩
        · ftactic => exact ⟨hp2p, vp2p, hst2p, hmp2p⟩

private theorem fue_p1_sgn_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    {hp ctrl_off : BitVec 64} {g_len ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h hp1 : FullHdr} {vs0 vp1 : ArrVals} {v1 : BitVec 64}
    {R : Mem 64 → Prop} {mp1 : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jp1 : Cont [i64]} {Jp2 : Cont []} {Jc1 : Cont []}
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h h' vs0 vs' →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFindUnitsArrs vs' ⋆ R) m' → Q (r, ()) m')
    (ihp1 : ∀ (ys : Tup Val [i64]) (m' : Mem 64),
      h.cur_vars.toNat - ys.1.toNat < h.cur_vars.toNat - v1.toNat →
      (∃ hp1q vp1q,
        FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hp1q vs0 vp1q ∧
        ys.1.toNat ≤ hp1q.cur_vars.toNat ∧
        (Eq (hp1q.At hp) ⋆ ArrSet hp1q congFindUnitsArrs vp1q ⋆ R) m') →
      Jp1 ys m')
    (hst1 : FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hp1 vs0 vp1)
    (hv1_lt_h : v1.toNat < h.cur_vars.toNat)
    (hmp1 : (Eq (hp1.At hp) ⋆ ArrSet hp1 congFindUnitsArrs vp1 ⋆ R) mp1) :
    wp Γ Q X (fuePass1SgnExpr hp ctrl_off h.cur_vars (h.cur_vars <<< (1 : Nat))
      h.watch_vec h.watch_stk h.lit_mark h.values h.tmp_lits h.flags Jp1 Jp2 v1 Jc1) mp1 := by
  let I_sgn : Tup Val [i64] → Mem 64 → Prop := fun xs ms =>
    ∃ hs vs_s, FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hs vs0 vs_s ∧
      xs.1.toNat ≤ 2 ∧
      (Eq (hs.At hp) ⋆ ArrSet hs congFindUnitsArrs vs_s ⋆ R) ms
  let P_st : Tup Val [] → Mem 64 → Prop := fun _ mst =>
    ∃ hst vst, FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hst vs0 vst ∧
      (Eq (hst.At hp) ⋆ ArrSet hst congFindUnitsArrs vst ⋆ R) mst
  unfold fuePass1SgnExpr fuePass1BodyExpr fueAfterPrologue
    fueUnLoad64 fueUnLoad32 fueUnLoad8 fueUnLet64 fueUnLet32 fueUnLet8 fueUnLetBool fueJnzT fueJnzF
  refine wp_loop_inv I_sgn (fun xs _ => 2 - xs.1.toNat) ?_ ?_
  · intro Jsgn hJsgn
    sym =>
      fsteps
      ftactic => exact ⟨hp1, vp1, hst1, Nat.zero_le _, hmp1⟩
  · rintro Jsgn ⟨sgn, ⟨⟩⟩ ms ⟨hs, vs_s, hss, hsgn_le, hms⟩ ihsgn
    rw [Blocks.get_here]
    have hv1_lt_hs : v1.toNat < hs.cur_vars.toNat := by
      rw [hss.coreSt.hdr.cur_vars]; exact hv1_lt_h
    have hv1_1 : (v1 + 1).toNat = v1.toNat + 1 := by
      have hmxs := hss.coreSt.core.bounds.max_vars_lt
      have hcvs_le := hss.coreSt.core.bounds.cur_vars_le
      unfold dimacsBound at hmxs; bv_omega
    refine wp_join_group (ts := []) P_st ?_ ?_
    · rintro _ ⟨⟩ msb ⟨hsb, vsb, hssb, hmsb⟩
      rw [Blocks.get_here]
      sym =>
        fsteps
        · ftactic => bv_omega
        · ftactic =>
            refine ⟨hsb, vsb, hssb, ?_, hmsb⟩
            change (v1 + 1).toNat ≤ hsb.cur_vars.toNat
            rw [hv1_1, hssb.coreSt.hdr.cur_vars, ← hss.coreSt.hdr.cur_vars]; omega
    · intro Jsbrk hJsbrk
      have hmxs := hss.coreSt.core.bounds.max_vars_lt
      have hwcs := hss.coreSt.core.bounds.wcap_lt
      unfold dimacsBound at hmxs hwcs
      have hcvs_le := hss.coreSt.core.bounds.cur_vars_le
      have hcfgs := hss.coreSt.hdr.cfg
      have hval_len : vs_s.values.length = 2 * hs.max_vars.toNat :=
        hss.coreSt.arr_lens .values (by decide)
      have hwv_len : vs_s.watch_vec.length = 4 * hs.max_vars.toNat :=
        hss.coreSt.arr_lens .watch_vec (by decide)
      have hws_len : vs_s.watch_stk.length = hs.wcap.toNat :=
        hss.coreSt.arr_lens .watch_stk (by decide)
      have hlm_len : vs_s.lit_mark.length = 2 * hs.max_vars.toNat :=
        hss.coreSt.arr_lens .lit_mark (by decide)
      have htmp_len : vs_s.tmp_lits.length = hs.max_vars.toNat :=
        hss.coreSt.arr_lens .tmp_lits (by decide)
      have hv1_lt : v1.toNat < hs.cur_vars.toNat := hv1_lt_hs
      have hv1_shl_eq : (v1 <<< (1 : Nat)) = BitVec.ofNat 64 (2 * v1.toNat) :=
        fue_bv64_shl1_nat_eq (by omega)
      have hval_bd : (v1 <<< (1 : Nat)).toNat < vs_s.values.length := by
        rw [hv1_shl_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [← ArrSet.congr_hdr hcfgs, fue_carve_fv] at hms
      sym =>
        fsteps_nogrp
        · ftactic =>
            rw [← fue_carve_fv, ArrSet.congr_hdr hcfgs] at hms
            have hsgn_lt : sgn.toNat < 2 := by
              have hlt : sgn.toNat < (2 : BitVec 64).toNat := by assumption
              simpa using hlt
            have hsgn_1 : (sgn + 1).toNat = sgn.toNat + 1 := by bv_omega
            have hlit_or : ((v1 <<< (1 : Nat)) ||| sgn).toNat = 2 * v1.toNat + sgn.toNat := by
              rw [BitVec.toNat_or, hv1_shl_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              exact fue_two_mul_or_bit v1.toNat sgn.toNat hsgn_lt
            let lit := ((v1 <<< (1 : Nat)) ||| sgn).setWidth 32
            have hlit_nat : lit.toNat = 2 * v1.toNat + sgn.toNat := by
              dsimp only [lit]
              rw [BitVec.toNat_setWidth, hlit_or, Nat.mod_eq_of_lt (by omega)]
            have hlit_wv : (v1 <<< (1 : Nat) ||| sgn).toNat = lit.toNat :=
              hlit_or.trans hlit_nat.symm
            have hlit_lt : lit.toNat < 2 * hs.cur_vars.toNat := by rw [hlit_nat]; omega
            have hlit_shl_eq : (lit.setWidth 64 <<< (1 : Nat)) =
                BitVec.ofNat 64 (2 * lit.toNat) :=
              fue_bv64_shl1_nat_eq (by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans lit.isLt (by decide))]
                omega)
            have hlit_shl : (lit.setWidth 64 <<< (1 : Nat)).toNat = 2 * lit.toNat := by
              rw [hlit_shl_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hwv_0 : 2 * lit.toNat < vs_s.watch_vec.length := by omega
            have hwv_1 : 2 * lit.toNat + 1 < vs_s.watch_vec.length := by omega
            have hwv_0' : 2 * (v1 <<< (1 : Nat) ||| sgn).toNat < vs_s.watch_vec.length := by
              rw [hlit_wv]; exact hwv_0
            have hwv_1' : 2 * (v1 <<< (1 : Nat) ||| sgn).toNat + 1 < vs_s.watch_vec.length := by
              rw [hlit_wv]; exact hwv_1
            obtain ⟨hb_s, hsl_s⟩ := fue_dense_slices hss.coreSt.core hlit_lt
            let off := watchOff vs_s.watch_vec lit.toNat
            let sz := watchSize vs_s.watch_vec lit.toNat
            have hoff_eq :
                (BitVec.setWidth 64 (vs_s.watch_vec[2 * (v1 <<< (1 : Nat) ||| sgn).toNat]'
                  hwv_0')).toNat = off := by
              simp only [hlit_wv]; exact fue_wvec_off rfl hwv_0
            have hend_sum := fue_wvec_add_toNat (l := lit.toNat) rfl rfl hwv_0 hwv_1
            have hend_bv :
                (BitVec.setWidth 64 (vs_s.watch_vec[2 * (v1 <<< (1 : Nat) ||| sgn).toNat]'hwv_0') +
                  BitVec.setWidth 64
                    (vs_s.watch_vec[2 * (v1 <<< (1 : Nat) ||| sgn).toNat + 1]'hwv_1')).toNat =
                off + sz := by
              simp only [hlit_wv]
              have hb : off + sz < 2 ^ 64 := by omega
              bv_omega
            have hms_w : (Eq (hs.At hp) ⋆ fue_watch_mem h vs_s vs_s.lit_mark vs_s.tmp_lits ⋆ R)
                ms := by
              have hw := hms
              rw [← ArrSet.congr_hdr hcfgs, fue_carve_watch] at hw
              exact hw
            have hnl_eq : (h.cur_vars <<< (1 : Nat)) = BitVec.ofNat 64 (2 * h.cur_vars.toNat) :=
              fue_bv64_shl1_nat_eq (by rw [← hss.coreSt.hdr.cur_vars]; omega)
            let P_postMk : Tup Val [.bool, i64] → Mem 64 → Prop := fun (fu, _istop, _) mpm =>
              ∃ lm', lm'.length = 2 * hs.max_vars.toNat ∧
                FueMarkPrefix vs_s.watch_stk off (off + sz) hs.max_vars.toNat hs.cur_vars.toNat
                  lit.toNat (fun _ => True) F_cur lm' ∧
                (fu = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat])) ∧
                (Eq (hs.At hp) ⋆ fue_watch_mem h vs_s lm' vs_s.tmp_lits ⋆ R) mpm
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [.bool, i64]) P_postMk ?_ ?_
                · rintro _ ⟨fu, _ist, ⟨⟩⟩ mpm ⟨lm_m, hlmm, hpref_m, hfu_ent, hmpm⟩
                  rw [Blocks.get_here]
                  refine wp_loop_inv (FueC1Inv hp F_cur h hs vs_s lit off sz R)
                    (fun xs _ => off + sz - xs.1.toNat) ?_ ?_
                  · intro Jc1_l hJc1_l
                    sym =>
                      fsteps
                      ftactic =>
                        refine ⟨lm_m, hlmm, by rw [hoff_eq]; exact Nat.le_refl _,
                          by rw [hoff_eq]; omega,
                          by rw [hoff_eq, Nat.add_sub_cancel_left]; exact hsl_s,
                          by rw [hoff_eq]; exact hpref_m, hmpm⟩
                  · rintro Jc1_l ⟨ic1, ⟨⟩⟩ mc1
                        ⟨lm_c, hlmc, hic_lo, hic_hi, hsl_c, hpref_c, hmc1⟩ ihc1
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hic_lt : ic1.toNat < off + sz := by rw [← hend_bv]; bv_omega
                          bv_omega
                      · ftactic =>
                          have hic_lt : ic1.toNat < off + sz := by rw [← hend_bv]; bv_omega
                          have hic1_2 : (ic1 + 2).toNat = ic1.toNat + 2 := by bv_omega
                          have ⟨hic_len, _, hstep_o⟩ :=
                            fue_denseSlice_step hic_lt hb_s hws_len hsl_c
                          have ⟨_, hms1, hsl_r⟩ := hstep_o (by assumption)
                          have hpref_r := fueClear_step_occ hpref_c
                            (by rw [List.getElem?_eq_getElem hic_len, Option.getD_some]; assumption)
                            hms1
                          exact ⟨lm_c, hlmc, by rw [hic1_2]; omega, by rw [hic1_2]; omega,
                            by rw [hic1_2]; exact hsl_r, by rw [hic1_2]; exact hpref_r, hmc1⟩
                      · ftactic =>
                          have hic_lt : ic1.toNat < off + sz := by rw [← hend_bv]; bv_omega
                          have hic1_1 : (ic1 + 1).toNat = ic1.toNat + 1 := by bv_omega
                          have ⟨hic_len, hstep_b, _⟩ :=
                            fue_denseSlice_step hic_lt hb_s hws_len hsl_c
                          have ⟨hot_lt, _, hsl_r⟩ := hstep_b (by assumption)
                          refine wp_join_group (ts := []) (fun _ mc1' =>
                            ∃ lm_c', lm_c'.length = 2 * hs.max_vars.toNat ∧
                              FueMarkPrefix vs_s.watch_stk (ic1.toNat + 1) (off + sz)
                                hs.max_vars.toNat hs.cur_vars.toNat lit.toNat (fun _ => True)
                                F_cur lm_c' ∧
                              (Eq (hs.At hp) ⋆ fue_watch_mem h vs_s lm_c' vs_s.tmp_lits ⋆ R) mc1')
                            ?_ ?_
                          · rintro _ ⟨⟩ mc1' ⟨lm_c', hlmc', hpref_c', hmc1'⟩
                            rw [Blocks.get_here]
                            sym =>
                              fsteps
                              · ftactic => rw [hic1_1]; omega
                              · ftactic =>
                                  exact ⟨lm_c', hlmc', by rw [hic1_1]; omega,
                                    by rw [hic1_1]; omega, by rw [hic1_1]; exact hsl_r,
                                    by rw [hic1_1]; exact hpref_c', hmc1'⟩
                          · intro Jcc1 hJcc1
                            have hot_lt_h :
                                (vs_s.watch_stk[ic1.toNat]'hic_len &&& 2147483647#32).toNat <
                                  2 * h.cur_vars.toNat := by
                              rw [← hss.coreSt.hdr.cur_vars]; exact hot_lt
                            have hot_lm :
                                (vs_s.watch_stk[ic1.toNat]'hic_len &&& 2147483647#32).toNat <
                                  lm_c.length := by
                              rw [hlmc]; exact Nat.lt_of_lt_of_le hot_lt (by omega)
                            have hand_mod :
                                (vs_s.watch_stk[ic1.toNat]'hic_len &&& 2147483647#32).toNat =
                                  vs_s.watch_stk[ic1.toNat].toNat % 2 ^ 31 := by
                              rw [BitVec.toNat_and,
                                show (2147483647#32).toNat = 2 ^ 31 - 1 from rfl,
                                Nat.and_two_pow_sub_one_eq_mod]
                            rw [hand_mod] at hot_lt_h hot_lm
                            rw [hnl_eq]
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i m_pk pk hpk_eq hpk_len hpk_mem
                                  subst hpk_eq
                                  refine ⟨_, by rw [List.length_set, hlmc],
                                    fueClear_step_bin_set0 hpref_c
                                      (List.getElem?_eq_getElem hic_len),
                                    ?_⟩
                                  rw [hand_mod]
                                  exact sep_cast hpk_mem (by ac_rfl)
                              · ftactic =>
                                  exfalso
                                  have hcv_h := congrArg BitVec.toNat hss.coreSt.hdr.cur_vars
                                  omega
                      · ftactic =>
                          have hic_ge :
                              (BitVec.setWidth 64
                                  (vs_s.watch_vec[2 * (v1 <<< (1 : Nat) ||| sgn).toNat]'hwv_0') +
                                BitVec.setWidth 64
                                  (vs_s.watch_vec[2 * (v1 <<< (1 : Nat) ||| sgn).toNat + 1]'
                                    hwv_1')).toNat ≤ ic1.toNat := by
                            bv_omega
                          have hic_eq : ic1.toNat = off + sz := by
                            rw [hend_bv] at hic_ge; omega
                          rw [hic_eq] at hpref_c
                          have hmc1_pack : (Eq (hs.At hp) ⋆
                              ArrSet hs congFindUnitsArrs
                                ((vs_s.set .lit_mark lm_c).set .tmp_lits vs_s.tmp_lits) ⋆ R) mc1 :=
                            by rw [← ArrSet.congr_hdr hcfgs, ← fue_merge_watch]; exact hmc1
                          have hss_c := fue_state_with_tmp_lm hss hlmc htmp_len
                            (fueClear_done hpref_c)
                          let vs_c := (vs_s.set .lit_mark lm_c).set .tmp_lits vs_s.tmp_lits
                          refine wp_join_group (ts := []) P_st ?_ ?_
                          · rintro _ ⟨⟩ mn ⟨hn, vsn, hstn, hmn⟩
                            rw [Blocks.get_here]
                            sym =>
                              fsteps
                              · ftactic => rw [hsgn_1]; omega
                              · ftactic =>
                                  exact ⟨hn, vsn, hstn, by rw [hsgn_1]; omega, hmn⟩
                          · intro Jsn hJsn
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hfu_t : fu = true := by
                                    cases fu
                                    · exact absurd (by assumption : false = true) (by decide)
                                    · rfl
                                  have hlit_lt_c : lit.toNat < 2 * hs.cur_vars.toNat := hlit_lt
                                  exact fue_call_assignUnit hAddUnit hss_c hlit_lt_c (hfu_ent hfu_t)
                                    hmc1_pack fun ok h2 vs2 m2 hst2 h20 hm2 => by
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            exact fue_call_unitFold hUnit hst2 hm2
                                              fun r3 h3 vs3 m3 hst3 hr2 hm3 => by
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact hQ 20#64 h3 vs3 m3 hst3 (Or.inr rfl)
                                                        (fun _ => hr2 (by assumption)) hm3
                                                  · ftactic => exact ⟨h3, vs3, hst3, hm3⟩
                                        · ftactic =>
                                            exact hQ 20#64 h2 vs2 m2 hst2 (Or.inr rfl)
                                              (fun _ => (h20 (by assumption)).2) hm2
                              · ftactic => exact ⟨hs, vs_c, hss_c, hmc1_pack⟩
                · intro Jpm hJpm
                  refine wp_loop_inv (FueM1Inv hp F_cur h hs vs_s lit off sz R)
                    (fun xs _ => off + sz - xs.1.toNat) ?_ ?_
                  · intro Jm1 hJm1
                    sym =>
                      fsteps
                      ftactic =>
                        refine ⟨vs_s.lit_mark, hlm_len,
                          by rw [hoff_eq]; exact Nat.le_refl _, by rw [hoff_eq]; omega,
                          by rw [hoff_eq, Nat.add_sub_cancel_left]; exact hsl_s,
                          by rw [hoff_eq]; exact fueMarkPrefix_init hlm_len hss.marks, hms_w⟩
                  · rintro Jm1 ⟨im1, ⟨⟩⟩ mm ⟨lm', hlml, him_lo, him_hi, hslm, hpref, hmm⟩ ihm1
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have him_lt : im1.toNat < off + sz := by rw [← hend_bv]; bv_omega
                          bv_omega
                      · ftactic =>
                          have him_lt : im1.toNat < off + sz := by rw [← hend_bv]; bv_omega
                          have him1_2 : (im1 + 2).toNat = im1.toNat + 2 := by bv_omega
                          have ⟨hi_len, _, hstep_o⟩ := fue_denseSlice_step him_lt hb_s hws_len hslm
                          have ⟨_, _, hsl_r⟩ := hstep_o (by assumption)
                          exact ⟨lm', hlml, by rw [him1_2]; omega, by rw [him1_2]; omega,
                            by rw [him1_2]; exact hsl_r,
                            fueMarkPrefix_mono (by rw [him1_2]; omega) hpref, hmm⟩
                      · ftactic =>
                          have him_lt : im1.toNat < off + sz := by rw [← hend_bv]; bv_omega
                          have him1_1 : (im1 + 1).toNat = im1.toNat + 1 := by bv_omega
                          have ⟨hi_len, hstep_b, _⟩ := fue_denseSlice_step him_lt hb_s hws_len hslm
                          have ⟨hot_lt, hent_b, hsl_r⟩ := hstep_b (by assumption)
                          refine wp_join_group (ts := [.bool]) (fun _ mm' =>
                            ∃ lm'', lm''.length = 2 * hs.max_vars.toNat ∧
                              FueMarkPrefix vs_s.watch_stk off (im1.toNat + 1) hs.max_vars.toNat
                                hs.cur_vars.toNat lit.toNat (fun _ => True) F_cur lm'' ∧
                              (Eq (hs.At hp) ⋆ fue_watch_mem h vs_s lm'' vs_s.tmp_lits ⋆ R) mm')
                            ?_ ?_
                          · rintro _ ⟨_stp, ⟨⟩⟩ mm' ⟨lm'', hlml'', hpref'', hmm'⟩
                            rw [Blocks.get_here]
                            sym =>
                              fsteps
                              · ftactic => rw [him1_1]; omega
                              · ftactic =>
                                  exact ⟨lm'', hlml'', by rw [him1_1]; omega,
                                    by rw [him1_1]; omega, by rw [him1_1]; exact hsl_r,
                                    by rw [him1_1]; exact hpref'', hmm'⟩
                          · intro Jm1c hJm1c
                            let ot := vs_s.watch_stk[im1.toNat]'hi_len &&& 2147483647#32
                            have hot_lt_h :
                                (vs_s.watch_stk[im1.toNat]'hi_len &&& 2147483647#32).toNat <
                                  2 * h.cur_vars.toNat := by
                              rw [← hss.coreSt.hdr.cur_vars]; exact hot_lt
                            have hot_lm :
                                (vs_s.watch_stk[im1.toNat]'hi_len &&& 2147483647#32).toNat <
                                  lm'.length := by
                              rw [hlml]; exact Nat.lt_of_lt_of_le hot_lt (by omega)
                            have hot_x_lt : (ot ^^^ 1#32).toNat < 2 * hs.cur_vars.toNat := by
                              rw [cg_bv32_xor1_eq_litNeg]; exact fue_nat_xor_one_lt hot_lt
                            have hot_x_lm :
                                ((vs_s.watch_stk[im1.toNat]'hi_len &&& 2147483647#32) ^^^
                                    1#32).toNat < lm'.length := by
                              change (ot ^^^ 1#32).toNat < lm'.length; rw [hlml]; omega
                            have hand_mod :
                                ot.toNat = vs_s.watch_stk[im1.toNat].toNat % 2 ^ 31 := by
                              dsimp only [ot]
                              rw [BitVec.toNat_and,
                                show (2147483647#32).toNat = 2 ^ 31 - 1 from rfl,
                                Nat.and_two_pow_sub_one_eq_mod]
                            have hand_x_mod :
                                ((vs_s.watch_stk[im1.toNat]'hi_len &&& 2147483647#32) ^^^
                                    1#32).toNat =
                                  vs_s.watch_stk[im1.toNat].toNat % 2 ^ 31 ^^^ 1 := by
                              rw [BitVec.toNat_xor]; change ot.toNat ^^^ 1 = _
                              rw [hand_mod]
                            rw [show (vs_s.watch_stk[im1.toNat]'hi_len &&& 2147483647#32).toNat =
                                vs_s.watch_stk[im1.toNat].toNat % 2 ^ 31 from hand_mod]
                              at hot_lt_h hot_lm
                            rw [hand_x_mod] at hot_x_lm
                            rw [hnl_eq]
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have heq_l : ot.toNat = lit.toNat := by
                                    dsimp only [ot]; rw [← show ot = lit from by assumption]
                                  rw [heq_l] at hent_b
                                  exact ⟨lm', hlml, fueMarkPrefix_mono (by omega) hpref,
                                    fun _ => fue_self_unit hent_b, hmm⟩
                              · ftactic =>
                                  have hnz_o : lm'[(ot ^^^ 1#32).toNat]?.getD 0#8 ≠ 0#8 := by
                                    have hot_x_lm0 : (ot ^^^ 1#32).toNat < lm'.length := by
                                      rw [hlml]; omega
                                    rw [List.getElem?_eq_getElem hot_x_lm0, Option.getD_some]
                                    intro hz
                                    have hc0 : BitVec.setWidth 32
                                        (lm'[(ot ^^^ 1#32).toNat]'hot_x_lm0) = 0#32 := by
                                      rw [hz]; rfl
                                    exact absurd hc0 ‹_›
                                  have ⟨_, _, hent_mark, _⟩ :=
                                    hpref.2 (ot ^^^ 1#32).toNat (by omega) hnz_o
                                  rw [cg_bv32_xor1_eq_litNeg] at hent_mark
                                  exact ⟨lm', hlml, fueMarkPrefix_mono (by omega) hpref,
                                    fun _ => fue_resolve_unit hent_b hent_mark, hmm⟩
                              · ftactic =>
                                  rename_i m_pk pk hpk_eq hpk_len hpk_mem
                                  subst hpk_eq
                                  refine ⟨lm'.set (vs_s.watch_stk[im1.toNat].toNat % 2 ^ 31) 1#8,
                                    by rw [List.length_set, hlml], ?_, ?_⟩
                                  · rw [← hand_mod]
                                    exact fueMarkPrefix_set hpref him_lo
                                      (List.getElem?_eq_getElem hi_len) ‹_› hot_lt hcvs_le trivial
                                      hent_b 1#8
                                  · exact sep_cast hpk_mem (by ac_rfl)
                              · ftactic =>
                                  exfalso
                                  have hcv_h := congrArg BitVec.toNat hss.coreSt.hdr.cur_vars
                                  omega
                      · ftactic =>
                          have him_ge :
                              (BitVec.setWidth 64
                                  (vs_s.watch_vec[2 * (v1 <<< (1 : Nat) ||| sgn).toNat]'hwv_0') +
                                BitVec.setWidth 64
                                  (vs_s.watch_vec[2 * (v1 <<< (1 : Nat) ||| sgn).toNat + 1]'
                                    hwv_1')).toNat ≤ im1.toNat := by
                            bv_omega
                          have him_eq : im1.toNat = off + sz := by
                            rw [hend_bv] at him_ge; omega
                          rw [him_eq] at hpref
                          exact ⟨lm', hlml, hpref, fun hf => Bool.noConfusion hf, hmm⟩
        · ftactic =>
            rw [← fue_carve_fv, ArrSet.congr_hdr hcfgs] at hms
            exact ⟨hs, vs_s, hss, hms⟩
        · ftactic =>
            rw [← fue_carve_fv, ArrSet.congr_hdr hcfgs] at hms
            exact ⟨hs, vs_s, hss, hms⟩
        · ftactic =>
            rw [← fue_carve_fv, ArrSet.congr_hdr hcfgs] at hms
            exact ⟨hs, vs_s, hss, hms⟩

private theorem fue_p1_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    {hp ctrl_off : BitVec 64} {g_len ht_off ht_sz : Nat}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h hp1 : FullHdr} {vs0 vp1 : ArrVals} {v1 : BitVec 64}
    {R : Mem 64 → Prop} {mp1 : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jp1 : Cont [i64]} {Jp2 : Cont []}
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h h' vs0 vs' →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFindUnitsArrs vs' ⋆ R) m' → Q (r, ()) m')
    (ihp1 : ∀ (ys : Tup Val [i64]) (m' : Mem 64),
      h.cur_vars.toNat - ys.1.toNat < h.cur_vars.toNat - v1.toNat →
      (∃ hp1q vp1q,
        FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hp1q vs0 vp1q ∧
        ys.1.toNat ≤ hp1q.cur_vars.toNat ∧
        (Eq (hp1q.At hp) ⋆ ArrSet hp1q congFindUnitsArrs vp1q ⋆ R) m') →
      Jp1 ys m')
    (hJp2 : ∀ xs m, (∃ hst vst,
      FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hst vs0 vst ∧
      (Eq (hst.At hp) ⋆ ArrSet hst congFindUnitsArrs vst ⋆ R) m) → Jp2 xs m)
    (hst1 : FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hp1 vs0 vp1)
    (_hv1_le : v1.toNat ≤ hp1.cur_vars.toNat)
    (hmp1 : (Eq (hp1.At hp) ⋆ ArrSet hp1 congFindUnitsArrs vp1 ⋆ R) mp1) :
    wp Γ Q X (fuePass1BodyExpr hp ctrl_off h.cur_vars (h.cur_vars <<< (1 : Nat))
      h.watch_vec h.watch_stk h.lit_mark h.values h.tmp_lits h.flags Jp1 Jp2 v1) mp1 := by
  have hmxs := hst1.coreSt.core.bounds.max_vars_lt
  unfold dimacsBound at hmxs
  have hcv_le := hst1.coreSt.core.bounds.cur_vars_le
  have hcfg1 := hst1.coreSt.hdr.cfg
  have hfl_len : vp1.flags.length = hp1.max_vars.toNat :=
    hst1.coreSt.arr_lens .flags (by decide)
  have hval_len : vp1.values.length = 2 * hp1.max_vars.toNat :=
    hst1.coreSt.arr_lens .values (by decide)
  let P_st : Tup Val [] → Mem 64 → Prop := fun _ mst =>
    ∃ hst vst, FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hst vs0 vst ∧
      (Eq (hst.At hp) ⋆ ArrSet hst congFindUnitsArrs vst ⋆ R) mst
  unfold fuePass1BodyExpr fueAfterPrologue fueUnLoad64 fueUnLet64
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hv1_lt : v1.toNat < hp1.cur_vars.toNat := by
          rw [hst1.coreSt.hdr.cur_vars]; exact ‹BitVec.toNat v1 < h.cur_vars.toNat›
        have hv1_1 : (v1 + 1#64).toNat = v1.toNat + 1 := by bv_omega
        have hfl_bd : v1.toNat < vp1.flags.length := by omega
        have hv1_shl : (v1 <<< (1 : Nat)).toNat = 2 * v1.toNat := by
          rw [fue_bv64_shl1_nat_eq (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hval_bd : (v1 <<< (1 : Nat)).toNat < vp1.values.length := by rw [hv1_shl]; omega
        refine wp_join_group (ts := []) P_st ?_ ?_
        · rintro _ ⟨⟩ mc ⟨hc1, vc1, hstc1, hmc⟩
          sym =>
            fsteps
            · ftactic => bv_omega
            · ftactic =>
                refine ⟨hc1, vc1, hstc1, ?_, hmc⟩
                change (v1 + 1#64).toNat ≤ hc1.cur_vars.toNat
                rw [hv1_1, hstc1.coreSt.hdr.cur_vars, ← hst1.coreSt.hdr.cur_vars]
                omega
        · intro Jc1 hJc1
          rw [← ArrSet.congr_hdr hcfg1, fue_carve_fv] at hmp1
          sym =>
            fsteps_nogrp
            · ftactic =>
                rw [← fue_carve_fv, ArrSet.congr_hdr hcfg1] at hmp1
                exact ⟨hp1, vp1, hst1, hmp1⟩
            · ftactic =>
                rw [← fue_carve_fv, ArrSet.congr_hdr hcfg1] at hmp1
                exact ⟨hp1, vp1, hst1, hmp1⟩
            · ftactic =>
                rw [← fue_carve_fv, ArrSet.congr_hdr hcfg1] at hmp1
                exact fue_p1_sgn_wp (Jp2 := Jp2) (Jc1 := Jc1) Γ hAddUnit hUnit hQ
                  (fun ys m' hdec hy => ihp1 ys m' hdec hy)
                  hst1 ‹BitVec.toNat v1 < h.cur_vars.toNat› hmp1
    · ftactic => exact ⟨hp1, vp1, hst1, hmp1⟩
    · ftactic => exact ⟨hp1, vp1, hst1, hmp1⟩

public theorem kissat_congruence_find_units_equivs_wp (Γ : Env)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hEval : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec) :
    ∀ a m Q X, congFindUnitsEquivsSpec a m Q X →
      Func.wp Γ kissat_congruence_find_units_equivs_body a m Q X := by
  rintro ⟨hp, ctrl_off, ⟨⟩⟩ m0 Q X
    ⟨F0, F_cur, h, vs, g_len, ht_off, ht_sz, R, hlen, hdc, hlm, hrepr, hqctx, hm0, hQ⟩
  have hst0 : FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h h vs vs :=
    ⟨cg_coreState_init hlen hdc hrepr, hlm,
     fue_queuePreserved_init (hlen .scratch_buf (by decide)) hqctx⟩
  let I_p1 : Tup Val [i64] → Mem 64 → Prop := fun xs mp1 =>
    ∃ hp1 vp1, FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hp1 vs vp1 ∧
      xs.1.toNat ≤ hp1.cur_vars.toNat ∧
      (Eq (hp1.At hp) ⋆ ArrSet hp1 congFindUnitsArrs vp1 ⋆ R) mp1
  let P_st : Tup Val [] → Mem 64 → Prop := fun _ mst =>
    ∃ hst vst, FueState g_len ctrl_off.toNat ht_off ht_sz F0 F_cur h hst vs vst ∧
      (Eq (hst.At hp) ⋆ ArrSet hst congFindUnitsArrs vst ⋆ R) mst
  unfold Func.wp kissat_congruence_find_units_equivs_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv I_p1 (fun xs _ => h.cur_vars.toNat - xs.1.toNat) ?_ ?_
      · intro Jp1 hJp1
        sym =>
          fsteps
          ftactic => exact ⟨h, vs, hst0, Nat.zero_le _, hm0⟩
      · rintro Jp1 ⟨v1, ⟨⟩⟩ mp1 ⟨hp1, vp1, hst1, hv1_le, hmp1⟩ ihp1
        refine wp_join_group (ts := []) P_st ?_ ?_
        · rintro _ ⟨⟩ mp2_0 ⟨hp2, vp2, hst2, hmp2⟩
          rw [Blocks.get_here]
          exact fue_p2_wp Γ hSort hEval (fun _ _ _ _ hst hr h20 hm => fue_finish hst hr h20 hm hQ)
            hst2 hmp2
        · intro Jp2 hJp2
          exact fue_p1_wp Γ hAddUnit hUnit
            (fun _ _ _ _ hst hr h20 hm => fue_finish hst hr h20 hm hQ)
            (fun ys m' hdec hy => ihp1 ys m' hdec hy) hJp2 hst1 hv1_le hmp1

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
