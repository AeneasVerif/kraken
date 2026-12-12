/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_update_literal
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_count_literal_degree
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_up
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_down
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_factor_update_literal`
(`Proofs.Factor.kissat_factor_update_literal`)

Verifies `Src.Factor.kissat_factor_update_literal_body` against
`Spec.Factor.factorUpdateLiteralSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Src.Factor
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

private noncomputable def UpdCore (h : FullHdr) (rp tm tr : List (BitVec 32))
    (R_u : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.repr rp ⋆
    (array (t := i32) h.tarjan_mark tm ⋆ (array (t := i32) h.tarjan_reach tr ⋆ R_u))

private noncomputable def UpdInv (h : FullHdr) (R_u : Mem 64 → Prop)
    (hsz' : BitVec 32) (m' : Mem 64) : Prop :=
  ∃ rp' tm' tr',
    rp'.length = 2 * h.max_vars.toNat ∧
    tm'.length = 2 * h.max_vars.toNat ∧
    tr'.length = 2 * h.max_vars.toNat ∧
    hsz'.toNat ≤ 2 * h.cur_vars.toNat ∧
    (∀ i < hsz'.toNat, (tm'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
    UpdCore h rp' tm' tr' R_u m'

private c0_subexpr! updLitGt1Sub from kissat_factor_update_literal_body at
  [to_group, entry, to_jnz, jnzT]
private c0_subexpr! updLitLe1Sub from kissat_factor_update_literal_body at
  [to_group, entry, to_jnz, jnzF]

private theorem updCore_to_heap {C D E R_u : Mem 64 → Prop} {m : Mem 64}
    (hm : (C ⋆ (D ⋆ (E ⋆ R_u))) m) : (D ⋆ E ⋆ C ⋆ R_u) m := by
  rwa [show (C ⋆ (D ⋆ (E ⋆ R_u))) = (D ⋆ E ⋆ C ⋆ R_u) by ac_rfl] at hm

private theorem updCore_from_heap {C D E R_u : Mem 64 → Prop} {m : Mem 64}
    (hm : (D ⋆ E ⋆ C ⋆ R_u) m) : (C ⋆ (D ⋆ (E ⋆ R_u))) m := by
  rwa [show (D ⋆ E ⋆ C ⋆ R_u) = (C ⋆ (D ⋆ (E ⋆ R_u))) by ac_rfl] at hm

private theorem heapUp_upd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec)
    {h : FullHdr} {rp tm tr : List (BitVec 32)} {R_u : Mem 64 → Prop}
    {m' : Mem 64} {p : BitVec 32} {bnd : Nat}
    {k : Tup Val [] → Expr Val Cont rs}
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hrp : rp.length = 2 * h.max_vars.toNat) (htm : tm.length = 2 * h.max_vars.toNat)
    (htr : tr.length = 2 * h.max_vars.toNat) (hbnd : bnd ≤ 2 * h.cur_vars.toNat)
    (hp_lt : p.toNat < bnd) (htm_lt : ∀ i < bnd, (tm[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : UpdCore h rp tm tr R_u m')
    (hk : ∀ tm' tr' m'',
      tm'.length = 2 * h.max_vars.toNat → tr'.length = 2 * h.max_vars.toNat →
      (∀ i < bnd, (tm'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
      UpdCore h rp tm' tr' R_u m'' → wp Γ Q X (k ()) m'') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i32]) (bs := []) "kissat_factor_heap_up"
      (Arg.var h.tarjan_mark, Arg.var h.tarjan_reach, Arg.var h.repr, Arg.var p, ()) k) m' := by
  apply wp_call_of_spec
  dsimp only [vals, Arg.val]
  apply hUp
  refine ⟨2 * h.cur_vars.toNat, tm, tr, rp, R_u,
    by omega, by omega, by omega, by omega, by omega, ?_, updCore_to_heap hm, ?_⟩
  · intro i hi
    exact htm_lt i (Nat.lt_of_le_of_lt hi hp_lt)
  · intro tm' tr' m'' htm' htr' hperm_lo hperm_hi hm''
    refine hk tm' tr' m'' (htm'.trans htm) (htr'.trans htr) ?_ (updCore_from_heap hm'')
    intro i hi
    by_cases hle : i ≤ p.toNat
    · rcases hperm_lo i hle with ⟨j, hj, hji⟩
      rw [hji]
      exact htm_lt j (Nat.lt_of_le_of_lt hj hp_lt)
    · have hgt : p.toNat < i := Nat.lt_of_not_ge hle
      rw [hperm_hi i hgt]
      exact htm_lt i hi

private theorem heapDown_upd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec)
    {h : FullHdr} {rp tm tr : List (BitVec 32)} {R_u : Mem 64 → Prop}
    {m' : Mem 64} {p n : BitVec 32}
    {k : Tup Val [] → Expr Val Cont rs}
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hrp : rp.length = 2 * h.max_vars.toNat) (htm : tm.length = 2 * h.max_vars.toNat)
    (htr : tr.length = 2 * h.max_vars.toNat) (hn : n.toNat ≤ 2 * h.cur_vars.toNat)
    (hp_lt : p.toNat < n.toNat)
    (htm_lt : ∀ i < n.toNat, (tm[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : UpdCore h rp tm tr R_u m')
    (hk : ∀ tm' tr' m'',
      tm'.length = 2 * h.max_vars.toNat → tr'.length = 2 * h.max_vars.toNat →
      (∀ i < n.toNat, (tm'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
      UpdCore h rp tm' tr' R_u m'' → wp Γ Q X (k ()) m'') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i32, i32]) (bs := []) "kissat_factor_heap_down"
      (Arg.var h.tarjan_mark, Arg.var h.tarjan_reach, Arg.var h.repr, Arg.var p, Arg.var n, ())
      k) m' := by
  apply wp_call_of_spec
  dsimp only [vals, Arg.val]
  apply hDown
  refine ⟨2 * h.cur_vars.toNat, tm, tr, rp, R_u,
    by omega, by omega, by omega, by omega, hp_lt, hn, htm_lt, updCore_to_heap hm, ?_⟩
  intro tm' tr' m'' htm' htr' hperm_lo _ hm''
  refine hk tm' tr' m'' (htm'.trans htm) (htr'.trans htr) ?_ (updCore_from_heap hm'')
  intro i hi
  rcases hperm_lo i hi with ⟨j, hj, hji⟩
  rw [hji]
  exact htm_lt j hj

private theorem updLit_gt1_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec)
    (hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec)
    {h : FullHdr} {vs : ArrVals} {R_u : Mem 64 → Prop} {m : Mem 64}
    {cur_nl hsz_tl : BitVec 64} {nd od : BitVec 32} {J : Cont [i32]}
    (hmx2 : h.max_vars.toNat < 2 * 2 ^ 28) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hcnl : cur_nl.toNat = 2 * h.cur_vars.toNat)
    (htl : (BitVec.setWidth 32 hsz_tl).toNat < 2 * h.cur_vars.toNat)
    (hdiv : (BitVec.setWidth 32 (hsz_tl >>> 32#64)).toNat = hsz_tl.toNat / 2 ^ 32)
    (hhsz : (BitVec.setWidth 32 (hsz_tl >>> 32#64)).toNat ≤ 2 * h.cur_vars.toNat)
    (hhp : ∀ i < (BitVec.setWidth 32 (hsz_tl >>> 32#64)).toNat,
      (vs.tarjan_mark[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hrp_len : vs.repr.length = 2 * h.max_vars.toNat)
    (htm_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat)
    (htr_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hm_u : UpdCore h vs.repr vs.tarjan_mark vs.tarjan_reach R_u m)
    (hJ : ∀ r m', UpdInv h R_u r m' → J (r, ()) m') :
    wp Γ Q X (updLitGt1Sub h.tarjan_mark h.tarjan_reach h.repr cur_nl
      (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat)))
      (BitVec.setWidth 32 hsz_tl) nd od (J, ())) m := by
  unfold updLitGt1Sub
  unfold UpdCore at hm_u
  have hsh : (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat = hsz_tl.toNat / 2 ^ 32 := by
    have : hsz_tl.toNat < 2 ^ 64 := hsz_tl.isLt; simp; omega
  apply wp_join0 (UpdInv h R_u (BitVec.setWidth 32 (hsz_tl >>> 32#64)))
  · intro J2 m2 ⟨rp2, tm2, tr2, hrp2, htm2, htr2, hhsz2, htm2_lt, hm2⟩
    unfold UpdCore at hm2
    dsimp only [Blocks.get]
    apply wp_join_state1 (id : BitVec 32 → BitVec 32) (UpdInv h R_u)
    · intro J3 r3 m3 hr3; dsimp only [Blocks.get, id]; exact hJ r3 m3 hr3
    · intro J3 hJ3
      sym =>
        fsteps_nogrp
        · ftactic =>
            rename_i _ tm_upd htm_eq htm_len_eq _ _ tr_upd _ htr_len_eq hm_upd
            have hl_lt := hc
            have htm_len2 : tm_upd.length = 2 * h.max_vars.toNat := htm_len_eq.trans htm2
            have htr_len2 : tr_upd.length = 2 * h.max_vars.toNat := htr_len_eq.trans htr2
            have htm_lt2 : ∀ i < (BitVec.setWidth 32 (hsz_tl >>> 32#64)).toNat + 1,
                (tm_upd[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat := by
              intro i hi; subst htm_eq
              by_cases heq : i = hsz_tl.toNat / 2 ^ 32
              · subst heq
                have hlen_lt : hsz_tl.toNat / 2 ^ 32 < tm2.length := by omega
                simp only [List.getElem?_set_self, hlen_lt, Option.getD_some]; exact htl
              · rw [List.getElem?_set_ne (h := Ne.symm heq)]; exact htm2_lt i (by omega)
            have hsz_add : (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat)) + (1 : BitVec 32)).toNat =
                (BitVec.setWidth 32 (hsz_tl >>> 32#64)).toNat + 1 := by
              rw [BitVec.toNat_add, show ((1 : BitVec 32)).toNat = 1 from rfl, hsh, hdiv]; omega
            apply heapUp_upd hUp hmx2 hcv hrp2 htm_len2 htr_len2
              (bnd := (BitVec.setWidth 32 (hsz_tl >>> 32#64)).toNat + 1)
              (by omega) (by rw [hsh, hdiv]; omega) htm_lt2 hm_upd
            intro tm4 tr4 m4 htm4 htr4 htm4_lt hm4
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact ⟨rp2, tm4, tr4, hrp2, htm4, htr4, by rw [hsz_add]; omega,
                    fun i hi => htm4_lt i (by rw [hsz_add] at hi; exact hi), hm4⟩
        · ftactic =>
            exact ⟨rp2, tm2, tr2, hrp2, htm2, htr2,
              by change (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat ≤ _;
                 rw [hsh, ← hdiv]; exact hhsz2,
              fun i hi => htm2_lt i (by
                change i < (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat at hi;
                rw [hsh, ← hdiv] at hi; exact hi), hm2⟩
        · ftactic =>
            exact ⟨rp2, tm2, tr2, hrp2, htm2, htr2,
              by change (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat ≤ _;
                 rw [hsh, ← hdiv]; exact hhsz2,
              fun i hi => htm2_lt i (by
                change i < (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat at hi;
                rw [hsh, ← hdiv] at hi; exact hi), hm2⟩
  · intro J2 hJ2
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i _ rp_upd _ hrp_len_eq hm_upd
          have hrp_upd_len : rp_upd.length = 2 * h.max_vars.toNat := hrp_len_eq.trans hrp_len
          apply wp_join0 (UpdInv h R_u (BitVec.setWidth 32 (hsz_tl >>> 32#64)))
          · intro J3 m3 h3; dsimp only [Blocks.get]; exact hJ2 m3 h3
          · intro J3 hJ3
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hpos_lt := hc
                  apply wp_join0 (UpdInv h R_u (BitVec.setWidth 32 (hsz_tl >>> 32#64)))
                  · intro J4 m4 h4; dsimp only [Blocks.get]; exact hJ3 m4 h4
                  · intro J4 hJ4
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          apply heapUp_upd hUp hmx2 hcv hrp_upd_len htm_len htr_len hhsz
                            (by rw [hdiv]; exact hpos_lt) hhp hm_upd
                          intro tm' tr' m'' htm' htr' htm'_lt hm''
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact ⟨rp_upd, tm', tr', hrp_upd_len, htm', htr', hhsz, htm'_lt,
                                  hm''⟩
                      · ftactic =>
                          apply heapDown_upd hDown hmx2 hcv hrp_upd_len htm_len htr_len hhsz
                            (by rw [hdiv]; exact hpos_lt) hhp hm_upd
                          intro tm' tr' m'' htm' htr' htm'_lt hm''
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact ⟨rp_upd, tm', tr', hrp_upd_len, htm', htr', hhsz, htm'_lt,
                                  hm''⟩
              · ftactic =>
                  exact ⟨rp_upd, vs.tarjan_mark, vs.tarjan_reach, hrp_upd_len, htm_len, htr_len,
                    hhsz, hhp, hm_upd⟩
      · ftactic =>
          exact ⟨vs.repr, vs.tarjan_mark, vs.tarjan_reach, hrp_len, htm_len, htr_len, hhsz, hhp,
            hm_u⟩

private theorem updLit_le1_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec)
    (hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec)
    {h : FullHdr} {vs : ArrVals} {R_u : Mem 64 → Prop} {m : Mem 64}
    {hsz_tl : BitVec 64} {nd : BitVec 32} {J : Cont [i32]}
    (hmx2 : h.max_vars.toNat < 2 * 2 ^ 28) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (htl : (BitVec.setWidth 32 hsz_tl).toNat < 2 * h.cur_vars.toNat)
    (hdiv : (BitVec.setWidth 32 (hsz_tl >>> 32#64)).toNat = hsz_tl.toNat / 2 ^ 32)
    (hhsz : (BitVec.setWidth 32 (hsz_tl >>> 32#64)).toNat ≤ 2 * h.cur_vars.toNat)
    (hhp : ∀ i < (BitVec.setWidth 32 (hsz_tl >>> 32#64)).toNat,
      (vs.tarjan_mark[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hrp_len : vs.repr.length = 2 * h.max_vars.toNat)
    (htm_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat)
    (htr_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hm_u : UpdCore h vs.repr vs.tarjan_mark vs.tarjan_reach R_u m)
    (hJ : ∀ r m', UpdInv h R_u r m' → J (r, ()) m') :
    wp Γ Q X (updLitLe1Sub h.tarjan_mark h.tarjan_reach h.repr
      (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat)))
      (BitVec.setWidth 32 hsz_tl) nd (J, ())) m := by
  unfold updLitLe1Sub
  unfold UpdCore at hm_u
  have htl_mod : hsz_tl.toNat % 2 ^ 32 = (BitVec.setWidth 32 hsz_tl).toNat := by
    rw [BitVec.toNat_setWidth]
  have htl_rp : (BitVec.setWidth 32 hsz_tl).toNat < vs.repr.length := by rw [hrp_len]; omega
  have htl_tr : hsz_tl.toNat % 2 ^ 32 < vs.tarjan_reach.length := by rw [htl_mod, htr_len]; omega
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i _ rp_upd _ hrp_len0 hm_upd0
        have hrp_upd_len : rp_upd.length = 2 * h.max_vars.toNat := hrp_len0.trans hrp_len
        apply wp_join_state1 (id : BitVec 32 → BitVec 32) (UpdInv h R_u)
        · intro J2 r2 m2 hr2; dsimp only [Blocks.get, vals, Arg.val, id]; exact hJ r2 m2 hr2
        · intro J2 hJ2
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hpos_lt := hc
                have hsz_pos : (1#32).toNat ≤ (BitVec.setWidth 32 (hsz_tl >>> 32#64)).toNat := by
                  rw [show (1#32).toNat = 1 from rfl, hdiv]; omega
                have hsub_toNat : (BitVec.setWidth 32 (hsz_tl >>> 32#64) - 1#32).toNat =
                    hsz_tl.toNat / 2 ^ 32 - 1 := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hsz_pos), hdiv]; rfl
                have hsh_sub : (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat)) - 1#32).toNat =
                    hsz_tl.toNat / 2 ^ 32 - 1 := by
                  have hsh : (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat =
                      hsz_tl.toNat / 2 ^ 32 := by
                    have : hsz_tl.toNat < 2 ^ 64 := hsz_tl.isLt; simp; omega
                  have hsz_pos' : (1#32).toNat ≤
                      (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat := by
                    rw [show (1#32).toNat = 1 from rfl, hsh]; omega
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hsz_pos'), hsh]; rfl
                have hlast : (vs.tarjan_mark[hsz_tl.toNat / 2 ^ 32 - 1]'(by
                    rw [htm_len]; rw [hdiv] at hhsz; omega)).toNat <
                    2 * h.cur_vars.toNat := by
                  have := hhp (hsz_tl.toNat / 2 ^ 32 - 1) (by rw [hdiv]; omega)
                  rwa [List.getElem?_eq_getElem (by
                    rw [htm_len]; rw [hdiv] at hhsz; omega), Option.getD_some] at this
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i _ tr_tmp _ htr_tmp_len _ _ tr_upd0 _ htr_upd0_len hm_upd2
                      have htr_upd0_len' : tr_upd0.length = 2 * h.max_vars.toNat :=
                        htr_upd0_len.trans (htr_tmp_len.trans htr_len)
                      apply wp_join0 (UpdInv h R_u (BitVec.setWidth 32 (hsz_tl >>> 32#64) - 1#32))
                      · intro J3 m3 ⟨rp3, tm3, tr3, hrp3, htm3, htr3, hhsz3, htm3_lt, hm3⟩
                        dsimp only [Blocks.get, vals, Arg.val]
                        refine hJ2 _ m3 ⟨rp3, tm3, tr3, hrp3, htm3, htr3, ?_, ?_, hm3⟩
                        · change (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat)) - 1#32).toNat ≤ _
                          rw [hsh_sub, ← hsub_toNat]; exact hhsz3
                        · intro i hi
                          change i < (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat)) - 1#32).toNat at hi
                          rw [hsh_sub, ← hsub_toNat] at hi; exact htm3_lt i hi
                      · intro J3 hJ3
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rename_i _ tm_upd htm_eq htm_len_eq _ _ tr_upd2 _ htr_len_eq hm_upd3
                              have hpos_lt2 := hc
                              have htm_upd_len : tm_upd.length = 2 * h.max_vars.toNat :=
                                htm_len_eq.trans htm_len
                              have htr_upd_len : tr_upd2.length = 2 * h.max_vars.toNat :=
                                htr_len_eq.trans htr_upd0_len'
                              have hpos_lt_nat : vs.tarjan_reach[hsz_tl.toNat % 2 ^ 32].toNat <
                                  hsz_tl.toNat / 2 ^ 32 - 1 := by omega
                              have htm_lt2 : ∀ i <
                                  (BitVec.setWidth 32 (hsz_tl >>> 32#64) - 1#32).toNat,
                                  (tm_upd[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat := by
                                intro i hi; subst htm_eq
                                by_cases heq : i = vs.tarjan_reach[hsz_tl.toNat % 2 ^ 32].toNat
                                · rw [heq]
                                  have hlen_lt : vs.tarjan_reach[hsz_tl.toNat % 2 ^ 32].toNat <
                                      vs.tarjan_mark.length := by
                                    rw [htm_len]; rw [hdiv] at hhsz; omega
                                  simp only [List.getElem?_set_self, hlen_lt, Option.getD_some]
                                  exact hlast
                                · rw [List.getElem?_set_ne (h := Ne.symm heq)]
                                  exact hhp i (by rw [hdiv]; rw [hsub_toNat] at hi; omega)
                              apply heapUp_upd hUp hmx2 hcv hrp_upd_len htm_upd_len htr_upd_len
                                (bnd := (BitVec.setWidth 32 (hsz_tl >>> 32#64) - 1#32).toNat)
                                (by rw [hsub_toNat, ← hdiv]
                                    exact Nat.le_trans (Nat.sub_le _ _) hhsz)
                                (by rw [hsub_toNat]; exact hpos_lt_nat) htm_lt2 hm_upd3
                              intro tm4 tr4 m4 htm4 htr4 htm4_lt hm4
                              unfold UpdCore at hm4
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    apply wp_join0
                                      (UpdInv h R_u (BitVec.setWidth 32 (hsz_tl >>> 32#64) - 1#32))
                                    · intro J4 m4' h4'; dsimp only [Blocks.get]; exact hJ3 m4' h4'
                                    · intro J4 hJ4
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hld_lt := hc
                                            apply heapDown_upd hDown hmx2 hcv hrp_upd_len htm4 htr4
                                              (by change (BitVec.setWidth 32 (hsz_tl >>>
                                                    (32 : Nat)) - 1#32).toNat ≤ _
                                                  rw [hsh_sub, ← hdiv]; omega)
                                              (by change _ < (BitVec.setWidth 32 (hsz_tl >>>
                                                    (32 : Nat)) - 1#32).toNat
                                                  rw [hsh_sub]; rw [hdiv] at hhsz; omega)
                                              (fun i hi => htm4_lt i (by
                                                change i < (BitVec.setWidth 32 (hsz_tl >>>
                                                  (32 : Nat)) - 1#32).toNat at hi
                                                rw [hsub_toNat, ← hsh_sub]; exact hi)) hm4
                                            intro tm5 tr5 m5 htm5 htr5 htm5_lt hm5
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  exact ⟨rp_upd, tm5, tr5, hrp_upd_len, htm5, htr5,
                                                    by rw [hsub_toNat, ← hdiv]
                                                       exact Nat.le_trans (Nat.sub_le _ _) hhsz,
                                                    fun i hi => htm5_lt i (by
                                                      change i < (BitVec.setWidth 32 (hsz_tl >>>
                                                        (32 : Nat)) - 1#32).toNat
                                                      rw [hsh_sub, ← hsub_toNat]; exact hi), hm5⟩
                                        · ftactic =>
                                            exact ⟨rp_upd, tm4, tr4, hrp_upd_len, htm4, htr4,
                                              by rw [hsub_toNat, ← hdiv]
                                                 exact Nat.le_trans (Nat.sub_le _ _) hhsz,
                                              htm4_lt, hm4⟩
                          · ftactic =>
                              exact ⟨rp_upd, vs.tarjan_mark, tr_upd0, hrp_upd_len, htm_len,
                                htr_upd0_len',
                                by
                                  rw [hsub_toNat, ← hdiv]
                                  exact Nat.le_trans (Nat.sub_le _ _) hhsz,
                                fun i hi => hhp i (by rw [hsub_toNat] at hi; rw [hdiv]; omega),
                                hm_upd2⟩
            · ftactic =>
                have hsh : (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat =
                    hsz_tl.toNat / 2 ^ 32 := by
                  have : hsz_tl.toNat < 2 ^ 64 := hsz_tl.isLt; simp; omega
                exact ⟨rp_upd, vs.tarjan_mark, vs.tarjan_reach, hrp_upd_len, htm_len, htr_len,
                  by change (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat ≤ _;
                     rw [hsh, ← hdiv]; exact hhsz,
                  fun i hi => hhp i (by
                    change i < (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat at hi;
                    rw [hsh, ← hdiv] at hi; exact hi), hm_upd0⟩

/-- FrameCalc WP soundness proof for `kissat_factor_update_literal`. -/
public theorem kissat_factor_update_literal_wp (Γ : Env)
    (hCount : Γ.Has "kissat_factor_count_literal_degree" factorCountLitDegSpec)
    (hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec)
    (hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec) :
    ∀ a m Q X, factorUpdateLiteralSpec a m Q X →
      Func.wp Γ kissat_factor_update_literal_body a m Q X := by
  rintro ⟨hp, fp_hp, fp_ps, fp_deg, cur_nl, hsz_tl, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmx, hcv, hlen, rfl, rfl, rfl, hcnl, htl, hhsz, hhp, hm, hQ⟩
  unfold Func.wp kissat_factor_update_literal_body
  have hmx2 : h.max_vars.toNat < 2 * 2 ^ 28 := hmx
  have hdiv : (BitVec.setWidth 32 (hsz_tl >>> 32#64)).toNat = hsz_tl.toNat / 2 ^ 32 := by
    have : hsz_tl.toNat < 2 ^ 64 := hsz_tl.isLt
    simp; omega
  have hmask : BitVec.setWidth 32 (hsz_tl &&& 4294967295) = BitVec.setWidth 32 hsz_tl := by
    rw [BitVec.setWidth_and]
    have : BitVec.setWidth 32 (4294967295 : BitVec 64) = BitVec.allOnes 32 := by decide
    rw [this, BitVec.and_allOnes]
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have htm_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat := hlen .tarjan_mark (by decide)
  have htr_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  sym =>
    fsteps_nogrp
    · ftactic =>
        rw [hmask]
        fcall! hCount
        simp only [factorUpdLitArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp, sep_assoc]
          at hm
        have hm_u : UpdCore h vs.repr vs.tarjan_mark vs.tarjan_reach
            (Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆ R)) m := by
          unfold UpdCore
          rwa [show (Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆
              (array (t := i32) h.repr vs.repr ⋆ (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
                (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ R))))) =
            (array (t := i32) h.repr vs.repr ⋆ (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
              (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
                (Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆ R))))) by ac_rfl]
            at hm
        clear hm
        have hm_rp : (array (t := i32) h.repr vs.repr ⋆ _) m := hm_u
        sym =>
          fsteps_nogrp
          · ftactic =>
              clear hm_rp
              apply wp_join_state1 (id : BitVec 32 → BitVec 32)
                (UpdInv h (Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆ R)))
              · intro J r m' ⟨rp', tm', tr', hrp', htm', htr', hhsz', htm_lt, hm'⟩
                dsimp only [Blocks.get, id]
                refine hQ r rp' tm' tr' m' ?_ hhsz' htm_lt ?_
                · simp only [ArrLensOk, factorUpdLitArrs, List.mem_cons, List.not_mem_nil,
                    or_false]
                  rintro tag (rfl | rfl | rfl | rfl)
                  · exact hlen .watch_vec (by decide)
                  · exact hrp'
                  · exact htm'
                  · exact htr'
                · have harr : ArrSet h factorUpdLitArrs
                      (((vs.set .repr rp').set .tarjan_mark tm').set .tarjan_reach tr') =
                      (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.repr rp' ⋆
                        (array (t := i32) h.tarjan_mark tm' ⋆
                          array (t := i32) h.tarjan_reach tr'))) := by
                    simp only [factorUpdLitArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
                      sep_emp]
                  rw [harr]
                  unfold UpdCore at hm'
                  rwa [show (array (t := i32) h.repr rp' ⋆
                      (array (t := i32) h.tarjan_mark tm' ⋆
                        (array (t := i32) h.tarjan_reach tr' ⋆
                          (Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆ R))))) =
                    (Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec vs.watch_vec ⋆
                      (array (t := i32) h.repr rp' ⋆ (array (t := i32) h.tarjan_mark tm' ⋆
                        array (t := i32) h.tarjan_reach tr'))) ⋆ R) by ac_rfl] at hm'
              · intro J hJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      fsplit_wp (updLit_gt1_wp hUp hDown hmx2 hcv hcnl htl hdiv hhsz hhp
                        hrp_len htm_len htr_len hm_u hJ)
                  · ftactic =>
                      fsplit_wp (updLit_le1_wp hUp hDown hmx2 hcv htl hdiv hhsz hhp
                        hrp_len htm_len htr_len hm_u hJ)
