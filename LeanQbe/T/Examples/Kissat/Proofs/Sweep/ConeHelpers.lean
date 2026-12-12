/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_add_cone
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_add_imported_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SimHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.ConeBase
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Witness
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Cone Sub-Block C0 Expressions & FrameCalc WP Proofs (`Proofs.Sweep.ConeHelpers`)

V2 small-footprint `ArrSet h sweepConeArrs vs` WP helpers for `kissat_sweep_add_cone`:
`cone_call_add_imp_wp`, `coneRollbackLoopExpr`, `coneBinUnitCallExpr`,
`coneAddClauseBlockExpr`, `coneOccAddClauseBlockExpr`, and `coneBinWatchBodyExpr`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Kitten
open LeanQbe.T.Examples.Kissat.Proofs.Lib

/-! ## 1. Pure Address, `lim = true` Weakening, & `kissat_sweep_add_imported_clause` Call -/

private theorem cone_arrSet_sub_addImp (h : FullHdr) (vs : ArrVals)
    (gu' scr' xs' : List (BitVec 32)) :
    ArrSet h sweepAddImportedArrs ((vs.set .glue_used gu').set .scratch_buf scr') =
      ArrSet h sweepAddImportedArrs
        (((vs.set .glue_used gu').set .scratch_buf scr').set .tmp_lits xs') := by
  simp only [sweepAddImportedArrs, ArrSet.cons, ArrSet.nil, arrset_simp]

private theorem cone_arrSet_rest_addImp (h : FullHdr) (vs : ArrVals)
    (gu' scr' xs' : List (BitVec 32)) :
    ArrSet h [.values, .flags, .watch_vec, .repr, .arena, .watch_stk,
        .shrink_stk, .tarjan_mark]
      (((vs.set .glue_used gu').set .scratch_buf scr').set .tmp_lits xs') =
    ArrSet h [.values, .flags, .watch_vec, .repr, .arena, .watch_stk,
        .shrink_stk, .tarjan_mark] vs := by
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp]

private theorem cone_arrSet_erase_set (h : FullHdr) (vs : ArrVals)
    (t : ArrayFieldTag) (xs : List (Val t.elemTy)) :
    ArrSet h (sweepConeArrs.erase t) (vs.set t xs) = ArrSet h (sweepConeArrs.erase t) vs :=
  ArrSet.congr_vals fun a ha =>
    have hne : a ≠ t := fun heq =>
      (sweepConeArrs_nodup.not_mem_erase (a := t)) (heq ▸ ha)
    ArrVals.get_set_ne vs hne xs

private theorem cone_arrSet_filter_ws1_tmk (h : FullHdr) (vs : ArrVals)
    (xs : List (BitVec 32)) :
    ArrSet h (sweepConeArrs.filter (· ∉ [.work_stk1, .tarjan_mark]))
      (vs.set .tarjan_mark xs) =
    ArrSet h (sweepConeArrs.filter (· ∉ [.work_stk1, .tarjan_mark])) vs :=
  ArrSet.congr_vals fun a ha => by
    have hnot : a ∉ ([.work_stk1, .tarjan_mark] : List ArrayFieldTag) := by
      simpa [List.mem_filter] using (List.mem_filter.mp ha).2
    exact arrVals_get_set_ne_of_not_mem hnot
      (by decide : .tarjan_mark ∈ ([.work_stk1, .tarjan_mark] : List ArrayFieldTag)) xs

private theorem cone_kPtr_add24 {L : KittenLayout} (hL : L.Valid) (pScr : BitVec 64) :
    L.kPtr pScr + 24#64 = pScr + BitVec.ofNat 64 (4 * (L.k6Base + 6)) := by
  have := kittenLayout_scr_lt hL
  unfold KittenLayout.kPtr dimacsBound KittenLayout.scrLen KittenLayout.k6Base
    KittenLayout.k6Fixed at *
  bv_omega

public theorem cone_kImpPtr_add {L : KittenLayout} (hL : L.Valid) (pScr : BitVec 64)
    {nv : BitVec 32} (_hnv : nv.toNat < L.maxV) :
    pScr + BitVec.ofNat 64 (4 * 1280) + BitVec.setWidth 64 nv * 4#64 =
      pScr + BitVec.ofNat 64 (4 * (1280 + nv.toNat)) := by
  have := kittenLayout_scr_lt hL
  unfold KittenLayout.scrLen KittenLayout.k6Base KittenLayout.k6Fixed dimacsBound at *
  bv_omega

public theorem ConeBase.toLimTrue {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {cv qi_l : BitVec 32} {nv : Nat} {sw_n : BitVec 64} {lim : Bool}
    (hb : ConeBase F0 F_cur h0 vs0 h vs cv qi_l nv sw_n lim) :
    ConeBase F0 F_cur h0 vs0 h vs cv qi_l nv sw_n true :=
  { hb with hcone := hb.hcone.toLimTrue }

private theorem cone_entails_fst_of_snd_false {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {l1 l2 : Nat}
    (hl0 : Level0WitnessInv F0 F_cur h vs) (hl2 : l2 < 2 * h.cur_vars.toNat)
    (h255 : vs.values[l2]?.getD 0#8 = 0xFF#8)
    (hbin : (cnfOfClauses F_cur).EntailsClause (cnfClause [l1, l2])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l1]) := by
  have hf := dense_vals_false_entails hl0 hl2 h255
  have hr := dense_resolve_bin_unit hbin (Or.inr rfl) hf
  by_cases h12 : l1 = l2
  · subst h12; simpa only [↓reduceIte] using hr
  · simpa only [h12, ↓reduceIte] using hr

private theorem cone_call_add_imp_wp {Γ : Env}
    (hAddImp : Γ.Has "kissat_sweep_add_imported_clause" sweepAddImportedSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp : BitVec 64}
    {nv : Nat} {sz : BitVec 32} {aSz : Arg Val i32} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [.bool] → Expr Val Cont [i64]}
    (haSz : aSz.val = sz) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hb : SweepHdrBounds h0) (hlen : ArrLensOk h0 sweepConeArrs vs) (hro : ConeRoEq vs0 vs)
    (hgu : ConeGuOk h0 vs0 vs) (hcone : ConeInv F0 F_cur h0 vs0 h vs nv false)
    (hsz28 : sz.toNat < 2 ^ 28) (hsz_tmp : sz.toNat ≤ vs.tmp_lits.length)
    (hlts : ∀ j < sz.toNat, (vs.tmp_lits[j]?.getD 0#32).toNat < 2 * nv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause ((vs.tmp_lits.take sz.toNat).map fun l =>
      2 * (vs.work_stk1[l.toNat / 2]?.getD 0#32).toNat + l.toNat % 2)))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m)
    (hCont : ∀ (ok : Bool) (vs' : ArrVals) (m' : Mem 64),
      ArrLensOk h0 sweepConeArrs vs' → ConeRoEq vs0 vs' → ConeGuOk h0 vs0 vs' →
      ConeInv F0 F_cur h0 vs0 h vs' nv false →
      vs'.tarjan_mark = vs.tarjan_mark → vs'.work_stk1 = vs.work_stk1 →
      vs'.arena = vs.arena → vs'.shrink_stk = vs.shrink_stk →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i32]) (bs := [.bool])
      "kissat_sweep_add_imported_clause" (Arg.var hp, Arg.var h.tmp_lits, aSz, ()) k) m := by
  have hh := hcone.hhdr
  have hsc_eq : h.scratch_cap = h0.scratch_cap := hh.scratch_cap
  have hcv_eq : h.cur_vars = h0.cur_vars := hh.cur_vars
  have hlen_h : ArrLensOk h sweepConeArrs vs := (hh.arrLens_iff _ _).mpr hlen
  have hlen_sub : ArrLensOk h sweepAddImportedArrs vs := arrLensOk_subset (by decide) hlen_h
  have htmp_lt61 : vs.tmp_lits.length < 2 ^ 61 := by
    rw [cone_len_tmp hlen]; have := hb.dense.max_vars_lt; unfold dimacsBound at *; omega
  obtain ⟨hcnt0, hsurj0⟩ := hcone.kimp_live rfl
  have hnd_ws := hcone.cone_nodup hb hlen
  rw [cone_arrSet_carve_addImp h vs] at hm
  apply wp_call_of_spec; dsimp only [vals]; simp only [Arg.val_var]
  apply hAddImp
  refine ⟨h, F_cur, vs, nv, vs.tmp_lits,
    ArrSet h [.values, .flags, .watch_vec, .repr, .arena, .watch_stk,
      .shrink_stk, .tarjan_mark] vs ⋆ R,
    ⟨hh.hdrBounds hb, hsc_eq ▸ hmin⟩, hlen_sub,
    by rw [hsc_eq]; exact hcone.nv_le_maxV,
    by rw [hcv_eq]; exact hcone.nv_le_cv,
    fun i hi => by rw [hcv_eq]; exact (hcone.fwd i hi).1,
    hnd_ws, hcnt0, hsurj0,
    by
      rw [hsc_eq, hcone.k_nv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have := (sweepConeMvAlloc_bounds (vs0 := vs0) hmin).2
        have := (kittenMaxVars_bounds hmin).2.1; omega)]
      exact hcone.nv_le_mvA,
    fun i hi => by rw [hsc_eq]; exact hcone.kimp_ok i hi,
    fun ki hki => by rw [hsc_eq, hcv_eq]; exact hcone.kext_lt ki hki,
    fun a ha b hb' hab => by rw [hsc_eq]; exact hcone.kext_nodup a ha b hb' hab,
    by rw [hsc_eq]; exact hcone.k_inv,
    by rw [hsc_eq]; exact hcone.k_sync,
    by rw [hsc_eq]; exact hcone.k_lvl,
    by rw [hsc_eq]; exact hcone.k_na,
    by rw [hsc_eq]; exact hcone.k_bdd,
    by rw [hsc_eq]; exact hcone.k_trl_bdd,
    by rw [hsc_eq]; exact hgu.hwm_clean,
    hgu.hwm_ge,
    haSz ▸ hsz_tmp, htmp_lt61, haSz ▸ hsz28, haSz ▸ hlts, haSz ▸ hent,
    sep_cast hm (by simp only [sep_assoc]), ?_⟩
  intro ok gu' scr' xs' m'; dsimp only
  intro hgu_l hscr_l hxs_l hgu_o hcnt' hsurj' hknv' hkimp' hkext_lt' hkext_nd' hkpost hm'
  let vs' : ArrVals := ((vs.set .glue_used gu').set .scratch_buf scr').set .tmp_lits xs'
  have hsub_eq := cone_arrSet_sub_addImp h vs gu' scr' xs'
  have hrest_eq := cone_arrSet_rest_addImp h vs gu' scr' xs'
  have hm'' : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' := by
    rw [cone_arrSet_carve_addImp h vs', hrest_eq, ← hsub_eq]
    exact sep_cast hm' (by dsimp only [vs', ArrVals.set]; simp only [sep_assoc])
  rw [hsc_eq] at hscr_l hknv' hkimp' hkext_lt' hkext_nd' hkpost
  rw [hcv_eq] at hkext_lt'
  obtain ⟨hlen', hro', hgu', hcone'⟩ := cone_addImp_post_step hlen hro hgu hcone hgu_l hscr_l hxs_l
    hgu_o hcnt' hsurj' hknv' hkimp' hkext_lt' hkext_nd' hkpost
  exact hCont ok vs' m' hlen' hro' hgu' hcone' rfl rfl rfl rfl hm''

/-! ## 2. Rollback Loop (`coneRollbackLoopExpr`) -/

@[expose] public noncomputable def coneRollbackLoopExpr
    (pWs pTmk : Val i64) (aSavedNv aNv : Arg Val i32)
    (k_done : Val i32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group
    (fun Js => Blocks.cons
      (fun p : Tup Val [i32] =>
        Expr.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (Arg.var p.fst, aSavedNv, ())) fun pc =>
        Expr.jnz (Arg.var pc.fst)
          (Expr.let_ (Op.mk (.sub i32) (Arg.var p.fst, Arg.imm 1, ())) fun pnv1 =>
           Expr.let_ (Op.mk (.zext 32 64) (Arg.var pnv1.fst, ())) fun pz1 =>
           Expr.let_ (Op.mk (.mul i64) (Arg.var pz1.fst, Arg.imm 4, ())) fun pm1 =>
           Expr.let_ (Op.mk (.add i64) (Arg.var pWs, Arg.var pm1.fst, ())) fun pws =>
           Expr.load i32 (Arg.var pws.fst) fun ld =>
           Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun pz2 =>
           Expr.let_ (Op.mk (.mul i64) (Arg.var pz2.fst, Arg.imm 4, ())) fun pm2 =>
           Expr.let_ (Op.mk (.add i64) (Arg.var pTmk, Arg.var pm2.fst, ())) fun pt =>
           Expr.store (t := i32) (Arg.imm 0) (Arg.var pt.fst)
             (Expr.jump Js.fst (Arg.var pnv1.fst, ())))
          (k_done p.fst))
      Blocks.nil)
    fun Js => Expr.jump Js.fst (aNv, ())

public theorem cone_rollback_loop_wp {Γ : Env}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp64 : BitVec 64}
    {vs0 vs_i : ArrVals} {ws0 : List (BitVec 32)}
    {cv qi_l savedNv nv0 : BitVec 32} {aSavedNv aNv : Arg Val i32}
    {sw_n : BitVec 64} {lim : Bool}
    {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_done : Val i32 → Expr Val Cont [i64]}
    (hsav_eq : aSavedNv.val = savedNv) (hanv : aNv.val = nv0)
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hqi_sav : qi_l.toNat < savedNv.toNat) (hsav_ge1 : 1 ≤ savedNv.toNat)
    (hsb0 : ConeSavedBase F0 F_cur h0 vs0 h vs_i cv qi_l savedNv ws0 nv0.toNat sw_n lim)
    (hm0 : (Eq (h.At hp64) ⋆ ArrSet h sweepConeArrs vs_i ⋆ R) m0)
    (hDone : ∀ (vs' : ArrVals) (m' : Mem 64),
      ConeSavedBase F0 F_cur h0 vs0 h vs' cv qi_l savedNv ws0 savedNv.toNat sw_n lim →
      (Eq (h.At hp64) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_done savedNv) m') :
    wp Γ Q X (coneRollbackLoopExpr h0.work_stk1 h0.tarjan_mark aSavedNv aNv k_done) m0 := by
  have hh := hsb0.hcone.hhdr
  have hptrs := hh.ptrs
  rw [← hptrs.2.2.2.2.2.2.2.2.1, ← hptrs.2.2.2.2.2.2.2.2.2.1]
  unfold coneRollbackLoopExpr
  refine wp_loop_inv (ts := [i32])
    (fun (nv_r, ()) mr => savedNv.toNat ≤ nv_r.toNat ∧ nv_r.toNat ≤ nv0.toNat ∧
      ∃ vs_r : ArrVals,
        ConeSavedBase F0 F_cur h0 vs0 h vs_r cv qi_l savedNv ws0 nv_r.toNat sw_n lim ∧
        (Eq (h.At hp64) ⋆ ArrSet h sweepConeArrs vs_r ⋆ R) mr)
    (fun (nv_r, ()) _ => nv_r.toNat - savedNv.toNat) ?_ ?_
  · intro Jl hJl
    sym =>
      fsteps_nogrp
      ftactic => rw [hanv]; exact ⟨hsb0.hsav_le, le_refl _, vs_i, hsb0, hm0⟩
  · rintro Jl ⟨nv_r, ⟨⟩⟩ mr ⟨hsav_le_r, hle_nv0, vs_r, hsb_r, hmr⟩ ih
    clear hm0
    have hcarve := ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs_r)
      [.work_stk1, .tarjan_mark] (by decide) sweepConeArrs_nodup (by decide)
    rw [hcarve] at hmr
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hmr
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hsav_lt : savedNv.toNat < nv_r.toNat := by
            have hlt : aSavedNv.val.toNat < nv_r.toNat := ‹_›
            rwa [hsav_eq] at hlt
          obtain ⟨hnv1, hvr_bd, hsb'⟩ := cone_pop_var_ok hb hmin hsb_r hsav_ge1 hsav_lt hqi_sav
          have hws_len := cone_len_ws1 hsb_r.hlen
          have hnv1_lt : (nv_r - 1#32).toNat < vs_r.work_stk1.length := by
            rw [hws_len, hnv1]; have := hsb_r.hcone.nv_ge1; have := hsb_r.hcone.nv_le_cv
            have := hb.dense.cur_vars_le; omega
          have hidx_ws : (BitVec.setWidth 64 (nv_r - 1#32)).toNat < vs_r.work_stk1.length := by
            simpa only [bv_c0_zext32_64] using hnv1_lt
          have hvr_c0 :
              (BitVec.setWidth 64 (vs_r.work_stk1[(nv_r - 1#32).toNat]'hnv1_lt)).toNat <
                vs_r.tarjan_mark.length := by
            rw [bv_c0_zext32_64, ← Option.getD_some (b := 0#32)
                (a := vs_r.work_stk1[(nv_r - 1#32).toNat]'hnv1_lt),
              ← List.getElem?_eq_getElem hnv1_lt]
            exact hvr_bd
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hnv1' : (nv_r - 1 : BitVec 32).toNat = nv_r.toNat - 1 := hnv1
                rw [hnv1']; omega
            · ftactic =>
                rename_i m_st pk hpk _ hm_st
                let vs' : ArrVals :=
                  { vs_r with
                    tarjan_mark := vs_r.tarjan_mark.set
                      (vs_r.work_stk1[(nv_r - 1#32).toNat]?.getD 0#32).toNat 0#32 }
                have hm' : (Eq (h.At hp64) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m_st := by
                  have hrest :
                      ArrSet h (sweepConeArrs.filter (· ∉ [.work_stk1, .tarjan_mark])) vs' =
                      ArrSet h (sweepConeArrs.filter (· ∉ [.work_stk1, .tarjan_mark])) vs_r :=
                    cone_arrSet_filter_ws1_tmk h vs_r _
                  have hpk_eq : pk = vs'.tarjan_mark := by
                    rw [hpk]; dsimp only [vs']
                    rw [List.getElem?_eq_getElem hnv1_lt, Option.getD_some,
                      cone_getElem_congr hnv1.symm (by rw [← hnv1]; exact hnv1_lt) hnv1_lt]
                  rw [ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs')
                      [.work_stk1, .tarjan_mark] (by decide) sweepConeArrs_nodup (by decide),
                    hrest]
                  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
                  rw [← hpk_eq]; exact sep_cast hm_st (by ac_rfl)
                have hnv1' : (nv_r - 1 : BitVec 32).toNat = nv_r.toNat - 1 := hnv1
                exact ⟨by rw [hnv1']; omega, by rw [hnv1']; omega, vs',
                  (by simpa only [show (nv_r - 1 : BitVec 32) = nv_r - 1#32 from rfl] using hsb'),
                  hm'⟩
      · ftactic =>
          have hge : ¬ savedNv.toNat < nv_r.toNat := by
            have hnh : ¬ aSavedNv.val.toNat < nv_r.toNat := ‹_›
            rwa [hsav_eq] at hnh
          have hnv_eq : nv_r = savedNv := BitVec.eq_of_toNat_eq (by omega)
          have hnv_to : nv_r.toNat = savedNv.toNat := congrArg BitVec.toNat hnv_eq
          have hmr' : (Eq (h.At hp64) ⋆ ArrSet h sweepConeArrs vs_r ⋆ R) mr := by
            rw [hcarve]; simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
            exact hmr
          change wp Γ Q X (k_done nv_r) mr
          rw [hnv_eq]
          exact hDone vs_r mr (hnv_to ▸ hsb_r) hmr'

/-! ## 3. Binary Unit Call (`coneBinUnitCallExpr`) -/

@[expose] public noncomputable def coneBinUnitCallExpr (pHdr pTmp pK : Val i64)
    (aMapC aPol aNc : Arg Val i32) (aLim : Arg Val .bool)
    (k_done : Val i32 → Val .bool → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun p0 =>
  Expr.let_ (Op.mk (.mul i64) (Arg.var p0.fst, Arg.imm 4, ())) fun p1 =>
  Expr.let_ (Op.mk (.add i64) (Arg.var pTmp, Arg.var p1.fst, ())) fun pAddr =>
  Expr.let_ (Op.mk (.shl i32) (aMapC, Arg.imm 1, ())) fun pSh =>
  Expr.let_ (Op.mk (.or i32) (Arg.var pSh.fst, aPol, ())) fun pLit =>
  Expr.store (Arg.var pLit.fst) (Arg.var pAddr.fst)
    (Expr.group (fun _ => Blocks.cons
        (fun p : Tup Val [i32, .bool] => k_done p.fst p.snd.fst) Blocks.nil) fun Js =>
      Expr.call (as := [i64, i64, i32]) (bs := [.bool]) "kissat_sweep_add_imported_clause"
        (Arg.var pHdr, Arg.var pTmp, Arg.imm 1, ()) fun pOk =>
      Expr.jnz (Arg.var pOk.fst)
        (Expr.let_ (Op.mk (.add i32) (aNc, Arg.imm 1, ())) fun pNc1 =>
          Expr.group (fun _ => Blocks.cons (fun pL : Tup Val [.bool] =>
            Expr.jump Js.fst (Arg.var pNc1.fst, Arg.var pL.fst, ())) Blocks.nil) fun Js2 =>
          Expr.let_ (Op.mk (.zext 32 64) (Arg.imm 6, ())) fun p6 =>
          Expr.let_ (Op.mk (.mul i64) (Arg.var p6.fst, Arg.imm 4, ())) fun p24 =>
          Expr.let_ (Op.mk (.add i64) (Arg.var pK, Arg.var p24.fst, ())) fun pK6 =>
          Expr.load i32 (Arg.var pK6.fst) fun ld =>
          Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun pNe =>
          Expr.jnz (Arg.var pNe.fst)
            (Expr.jump Js2.fst (Arg.imm true, ()))
            (Expr.jump Js2.fst (aLim, ())))
        (Expr.jump Js.fst (aNc, Arg.imm true, ())))

private theorem cone_bin_unit_call_wp {Γ : Env}
    (hAddImp : Γ.Has "kissat_sweep_add_imported_clause" sweepAddImportedSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp pK : BitVec 64}
    {vs0 vs : ArrVals} {cv qi_l nv nc mapC pol : BitVec 32} {sw_n : BitVec 64}
    {aMapC aPol aNc : Arg Val i32} {lim : Bool} {aLim : Arg Val .bool}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_done : Val i32 → Val .bool → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hpK : pK = (kittenLayoutOfCap h0.scratch_cap.toNat).kPtr h0.scratch_buf)
    (ham : aMapC.val = mapC) (hap : aPol.val = pol) (_hanc : aNc.val = nc) (_halim : aLim.val = lim)
    (hsb : ConeBase F0 F_cur h0 vs0 h vs cv qi_l nv.toNat sw_n false)
    (_hlim0 : lim = false) (hpol : pol = 0#32 ∨ pol = 1#32)
    (hmap_lt : mapC.toNat < nv.toNat)
    (hmap_cv : (vs.work_stk1[mapC.toNat]?.getD 0#32).toNat = cv.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [2 * cv.toNat + pol.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m)
    (hCont : ∀ (nc' : BitVec 32) (lim' : Bool) (vs' : ArrVals) (m' : Mem 64),
      ConeBase F0 F_cur h0 vs0 h vs' cv qi_l nv.toNat sw_n lim' →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_done nc' lim') m') :
    wp Γ Q X (coneBinUnitCallExpr hp h0.tmp_lits pK aMapC aPol aNc aLim k_done) m := by
  let L := kittenLayoutOfCap h0.scratch_cap.toNat
  have hL : L.Valid := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hL_scr : L.scrLen = h0.scratch_cap.toNat := kittenLayoutOfCap_scrLen hmin
  have hh := hsb.hcone.hhdr
  have hptrs := hh.ptrs
  have hmv_ub := (kittenMaxVars_bounds hmin).2.1
  have hnv_mv := hsb.hcone.nv_le_maxV
  have hnv_cv := hsb.hcone.nv_le_cv
  have hcv_le := hb.dense.cur_vars_le
  have htmp_len := cone_len_tmp hsb.hlen
  have h0_lt : 0 < vs.tmp_lits.length := by rw [htmp_len]; have := hsb.hcone.nv_ge1; omega
  have hpol_lt : pol.toNat < 2 := by rcases hpol with rfl | rfl <;> decide
  let lit32 : BitVec 32 := (mapC <<< 1) ||| pol
  have hlit32_to : lit32.toNat = 2 * mapC.toNat + pol.toNat :=
    cone_bv32_shl1_or_pol mapC pol (by omega) hpol_lt
  let vs0_t : ArrVals := vs.set .tmp_lits (vs.tmp_lits.set 0 lit32)
  have hsb_t : ConeBase F0 F_cur h0 vs0 h vs0_t cv qi_l nv.toNat sw_n false :=
    cone_set_tmp_base hsb List.length_set
  have h1_le_t : 1 ≤ vs0_t.tmp_lits.length := by
    rw [cone_len_tmp hsb_t.hlen]; have := hsb.hcone.nv_ge1; omega
  have hlts_t : ∀ j < (1#32 : BitVec 32).toNat,
      (vs0_t.tmp_lits[j]?.getD 0#32).toNat < 2 * nv.toNat := by
    intro j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; dsimp only [vs0_t, ArrVals.set]
    rw [List.getElem?_set_self h0_lt, Option.getD_some, hlit32_to]; omega
  have hent_t : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((vs0_t.tmp_lits.take (1#32 : BitVec 32).toNat).map fun l =>
        2 * (vs0_t.work_stk1[l.toNat / 2]?.getD 0#32).toNat + l.toNat % 2)) := by
    have htake : vs0_t.tmp_lits.take 1 = [lit32] := by
      apply List.ext_getElem (by simp [List.length_take]; omega)
      intro j hj _
      have hj0 : j = 0 := by simp [List.length_take] at hj; omega
      subst hj0; simp [vs0_t, arrset_simp]
    change (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs0_t.tmp_lits.take 1).map fun l => _))
    rw [htake]; simp only [List.map_cons, List.map_nil]
    have hdiv : lit32.toNat / 2 = mapC.toNat := by omega
    have hmod : lit32.toNat % 2 = pol.toNat := by omega
    dsimp only [vs0_t, ArrVals.set]; rwa [hdiv, hmod, hmap_cv]
  rw [← hptrs.2.2.1]
  rw [ArrSet.extract (a := .tmp_lits) (by decide : .tmp_lits ∈ sweepConeArrs)] at hm
  dsimp only [arrAtom] at hm
  unfold coneBinUnitCallExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_t pk_t hpk_t _ hm_raw
      have hm_t : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs0_t ⋆ R) m_t := by
        have hrest :
            ArrSet h (sweepConeArrs.erase .tmp_lits) vs0_t =
            ArrSet h (sweepConeArrs.erase .tmp_lits) vs :=
          cone_arrSet_erase_set h vs .tmp_lits _
        have hpk_eq : pk_t = vs0_t.tmp_lits := by rw [hpk_t, ham, hap]; rfl
        rw [ArrSet.extract (h := h) (a := .tmp_lits) (by decide : .tmp_lits ∈ sweepConeArrs),
          hrest]
        simp only [arrset_simp, ← hpk_eq]; exact sep_cast hm_raw (by ac_rfl)
      refine wp_join_group (ts := [i32, .bool])
        (fun (nc', lim', ()) m' => ∃ vs' : ArrVals,
          ConeBase F0 F_cur h0 vs0 h vs' cv qi_l nv.toNat sw_n lim' ∧
          (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m')
        ?_ ?_
      · rintro _ ⟨nc', lim', ⟨⟩⟩ m' ⟨vs', hsb', hm'⟩
        exact hCont nc' lim' vs' m' hsb' hm'
      · intro Js hJs
        refine cone_call_add_imp_wp hAddImp (aSz := Arg.imm 1) (sz := 1#32) rfl hmin hb
          hsb_t.hlen hsb_t.hro hsb_t.hgu hsb_t.hcone (by decide) h1_le_t hlts_t hent_t hm_t ?_
        intro ok vs1 m1 hlen1 hro1 hgu1 hcone1 htmk1 hws1 _ hsw1 hm1
        have hsb1_f : ConeBase F0 F_cur h0 vs0 h vs1 cv qi_l nv.toNat sw_n false :=
          ⟨hlen1, hro1, hgu1,
           ⟨hsb.hsw.le_max, fun i hi => by rw [hsw1]; exact hsb.hsw.mem_refs i hi⟩,
           hcone1, by rw [htmk1]; exact hsb.htmk, by rw [hws1]; exact hsb.hwk⟩
        cases ok
        · sym =>
            fsteps_nogrp
            ftactic => exact ⟨vs1, hsb1_f.toLimTrue, hm1⟩
        · have hscr1_L : vs1.scratch_buf.length = L.scrLen := hcone1.scr_len.trans hL_scr.symm
          obtain ⟨hb6, _⟩ := cone_scr_get_hdr hL hscr1_L (idx := 6) (by decide)
          have hk6_addr : pK + 24#64 = h.scratch_buf + BitVec.ofNat 64 (4 * (L.k6Base + 6)) := by
            rw [hpK, hptrs.2.2.2.2.2.2.2.2.2.2.2]; exact cone_kPtr_add24 hL h0.scratch_buf
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [.bool]) (fun (lim', ()) mJ => mJ = m1) ?_ ?_
              · rintro _ ⟨lim', ⟨⟩⟩ mJ hmJ; subst hmJ
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    cases lim'
                    · exact ⟨vs1, hsb1_f, hm1⟩
                    · exact ⟨vs1, hsb1_f.toLimTrue, hm1⟩
              · intro Js2 hJs2
                have hm1_ex := hm1
                rw [ArrSet.extract (a := .scratch_buf)
                  (by decide : .scratch_buf ∈ sweepConeArrs)] at hm1_ex
                dsimp only [arrAtom] at hm1_ex
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    dsimp only
                    rw [show (BitVec.ofNat 64 6 * 4 : BitVec 64) = 24#64 from rfl, hk6_addr]
                    sym =>
                      fsteps_nogrp
                      · ftactic => rfl
                      · ftactic => rfl

/-! ## 4. Binary & Occ Add-Clause Blocks (`coneAddClauseBlockExpr`, `coneOccAddClauseBlockExpr`) -/

@[expose] public noncomputable def coneAddClauseBlockExpr (pHdr pTmp pK pWs pTmk : Val i64)
    (aSz aSavedNv aNv aNc aMvC : Arg Val i32) (aLim : Arg Val .bool)
    (k_done : Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group
    (fun _ => Blocks.cons
      (fun p : Tup Val [i32, i32, .bool] => k_done p.fst p.snd.fst p.snd.snd.fst)
      Blocks.nil)
    fun Js =>
      Expr.call (as := [i64, i64, i32]) (bs := [.bool]) "kissat_sweep_add_imported_clause"
        (Arg.var pHdr, Arg.var pTmp, aSz, ()) fun pok =>
      Expr.jnz (Arg.var pok.fst)
        (Expr.let_ (Op.mk (.add i32) (aNc, Arg.imm 1, ())) fun pnc1 =>
          Expr.group
            (fun _ => Blocks.cons
              (fun pl : Tup Val [.bool] =>
                Expr.jump Js.fst (aNv, Arg.var pnc1.fst, Arg.var pl.fst, ()))
              Blocks.nil)
            fun Js2 =>
              Expr.let_ (Op.mk (.zext 32 64) (Arg.imm 6, ())) fun p6 =>
              Expr.let_ (Op.mk (.mul i64) (Arg.var p6.fst, Arg.imm 4, ())) fun p24 =>
              Expr.let_ (Op.mk (.add i64) (Arg.var pK, Arg.var p24.fst, ())) fun pk6 =>
              Expr.load i32 (Arg.var pk6.fst) fun ld =>
              Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun pne =>
              Expr.jnz (Arg.var pne.fst)
                (Expr.jump Js2.fst (Arg.imm true, ()))
                (Expr.let_ (Op.mk (.cmp .uge i32 .bool rfl) (aNv, aMvC, ())) fun puge =>
                  Expr.jnz (Arg.var puge.fst)
                    (Expr.jump Js2.fst (Arg.imm true, ()))
                    (Expr.jump Js2.fst (aLim, ()))))
        (coneRollbackLoopExpr pWs pTmk aSavedNv aNv fun nvr =>
          Expr.jump Js.fst (Arg.var nvr, aNc, Arg.imm true, ()))

private theorem cone_add_clause_block_wp {Γ : Env}
    (hAddImp : Γ.Has "kissat_sweep_add_imported_clause" sweepAddImportedSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp pK : BitVec 64}
    {cv qi_l savedNv nv nc sz : BitVec 32} {sw_n : BitVec 64}
    {aSz aSavedNv aNv aNc aMvC : Arg Val i32} {lim : Bool} {aLim : Arg Val .bool}
    {vs0 vs : ArrVals} {ws0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_done : Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hpK : pK = (kittenLayoutOfCap h0.scratch_cap.toNat).kPtr h0.scratch_buf)
    (haSz : aSz.val = sz) (hasav : aSavedNv.val = savedNv) (hanv : aNv.val = nv)
    (_hanc : aNc.val = nc) (_halim : aLim.val = lim)
    (hsb : ConeSavedBase F0 F_cur h0 vs0 h vs cv qi_l savedNv ws0 nv.toNat sw_n false)
    (hqi_sav : qi_l.toNat < savedNv.toNat) (hsav_ge1 : 1 ≤ savedNv.toNat)
    (hsz28 : sz.toNat < 2 ^ 28) (hsz_tmp : sz.toNat ≤ vs.tmp_lits.length)
    (hlts : ∀ j < sz.toNat, (vs.tmp_lits[j]?.getD 0#32).toNat < 2 * nv.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause ((vs.tmp_lits.take sz.toNat).map fun l =>
      2 * (vs.work_stk1[l.toNat / 2]?.getD 0#32).toNat + l.toNat % 2)))
    (_hlim0 : lim = false) (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m)
    (hCont : ∀ (nv' nc' : BitVec 32) (lim' : Bool) (vs' : ArrVals) (m' : Mem 64),
      savedNv.toNat ≤ nv'.toNat →
      ConeBase F0 F_cur h0 vs0 h vs' cv qi_l nv'.toNat sw_n lim' →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_done nv' nc' lim') m') :
    wp Γ Q X (coneAddClauseBlockExpr hp h0.tmp_lits pK h0.work_stk1 h0.tarjan_mark
      aSz aSavedNv aNv aNc aMvC aLim k_done) m := by
  let L := kittenLayoutOfCap h0.scratch_cap.toNat
  have hL : L.Valid := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hL_scr : L.scrLen = h0.scratch_cap.toNat := kittenLayoutOfCap_scrLen hmin
  have hh := hsb.hcone.hhdr
  have hptrs := hh.ptrs
  rw [← hptrs.2.2.1]
  unfold coneAddClauseBlockExpr
  refine wp_join_group (ts := [i32, i32, .bool])
    (fun (nv', nc', lim', ()) m' => savedNv.toNat ≤ nv'.toNat ∧
      ∃ vs' : ArrVals,
        ConeBase F0 F_cur h0 vs0 h vs' cv qi_l nv'.toNat sw_n lim' ∧
        (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m')
    ?_ ?_
  · rintro _ ⟨nv', nc', lim', ⟨⟩⟩ m' ⟨hle_s, vs', hsb', hm'⟩
    exact hCont nv' nc' lim' vs' m' hle_s hsb' hm'
  · intro Js hJs
    refine cone_call_add_imp_wp hAddImp haSz hmin hb hsb.hlen hsb.hro hsb.hgu hsb.hcone
      hsz28 hsz_tmp hlts hent hm ?_
    intro ok vs1 m1 hlen1 hro1 hgu1 hcone1 htmk1 hws1 _ hsw1 hm1
    have hsw1' : ConeSwRefsOk h0 vs0 vs1 sw_n :=
      ⟨hsb.hsw.le_max, fun i hi => by rw [hsw1]; exact hsb.hsw.mem_refs i hi⟩
    cases ok
    · have hsb1 : ConeSavedBase F0 F_cur h0 vs0 h vs1 cv qi_l savedNv ws0 nv.toNat sw_n true :=
        ⟨hlen1, hro1, hgu1, hsw1', hcone1.toLimTrue, by rw [htmk1]; exact hsb.htmk,
         by rw [hws1]; exact hsb.hwk, hsb.hsav_le,
         fun j hj => by rw [hws1]; exact hsb.hws j hj, fun h => absurd h (by decide)⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          refine cone_rollback_loop_wp hasav hanv hb hmin hqi_sav hsav_ge1 hsb1 hm1 ?_
          intro vsR mR hsbR hmR
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨le_refl _, vsR, hsbR.toConeBase, hmR⟩
    · have hsb1_f : ConeBase F0 F_cur h0 vs0 h vs1 cv qi_l nv.toNat sw_n false :=
        ⟨hlen1, hro1, hgu1, hsw1', hcone1, by rw [htmk1]; exact hsb.htmk,
         by rw [hws1]; exact hsb.hwk⟩
      have hscr1_L : vs1.scratch_buf.length = L.scrLen := hcone1.scr_len.trans hL_scr.symm
      obtain ⟨hb6, _⟩ := cone_scr_get_hdr hL hscr1_L (idx := 6) (by decide)
      have hk6_addr : pK + 24#64 = h.scratch_buf + BitVec.ofNat 64 (4 * (L.k6Base + 6)) := by
        rw [hpK, hptrs.2.2.2.2.2.2.2.2.2.2.2]; exact cone_kPtr_add24 hL h0.scratch_buf
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (ts := [.bool]) (fun (lim', ()) mJ => mJ = m1) ?_ ?_
          · rintro _ ⟨lim', ⟨⟩⟩ mJ hmJ; subst hmJ
            sym =>
              fsteps_nogrp
              ftactic =>
                rw [hanv]
                cases lim'
                · exact ⟨hsb.hsav_le, vs1, hsb1_f, hm1⟩
                · exact ⟨hsb.hsav_le, vs1, hsb1_f.toLimTrue, hm1⟩
          · intro Js2 hJs2
            have hm1_ex := hm1
            rw [ArrSet.extract (a := .scratch_buf)
              (by decide : .scratch_buf ∈ sweepConeArrs)] at hm1_ex
            dsimp only [arrAtom] at hm1_ex
            sym =>
              fsteps_nogrp
              ftactic =>
                dsimp only
                rw [show (BitVec.ofNat 64 6 * 4 : BitVec 64) = 24#64 from rfl, hk6_addr]
                sym =>
                  fsteps_nogrp
                  · ftactic => rfl
                  · ftactic => rfl
                  · ftactic => rfl

@[expose] public noncomputable def coneOccAddClauseBlockExpr
    (pHdr pTmp pAr pSwRefs pK pWs pTmk : Val i64) (aSwMax : Arg Val i64)
    (aSwN : Arg Val i64) (aSwOvf : Arg Val .bool) (aCr aSz aSavedNv aNv aNc aMvC : Arg Val i32)
    (aLim : Arg Val .bool)
    (k_done : Val i64 → Val .bool → Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.group
    (fun _ => Blocks.cons
      (fun p : Tup Val [i64, .bool, i32, i32, .bool] =>
        k_done p.fst p.snd.fst p.snd.snd.fst p.snd.snd.snd.fst p.snd.snd.snd.snd.fst)
      Blocks.nil)
    fun Js =>
      Expr.call (as := [i64, i64, i32]) (bs := [.bool]) "kissat_sweep_add_imported_clause"
        (Arg.var pHdr, Arg.var pTmp, aSz, ()) fun pok =>
      Expr.jnz (Arg.var pok.fst)
        (Expr.let_ (Op.mk (.zext 32 64) (aCr, ())) fun crz1 =>
         Expr.let_ (Op.mk (.mul i64) (Arg.var crz1.fst, Arg.imm 4, ())) fun crm1 =>
         Expr.let_ (Op.mk (.add i64) (Arg.var pAr, Arg.var crm1.fst, ())) fun pa1 =>
         Expr.let_ (Op.mk (.zext 32 64) (aCr, ())) fun crz2 =>
         Expr.let_ (Op.mk (.mul i64) (Arg.var crz2.fst, Arg.imm 4, ())) fun crm2 =>
         Expr.let_ (Op.mk (.add i64) (Arg.var pAr, Arg.var crm2.fst, ())) fun pa2 =>
         Expr.load i32 (Arg.var pa2.fst) fun hdr =>
         Expr.let_ (Op.mk (.or i32) (Arg.var hdr, Arg.imm 67108864, ())) fun nhdr =>
         Expr.store (Arg.var nhdr.fst) (Arg.var pa1.fst)
           (Expr.group
             (fun _ => Blocks.cons
               (fun psw : Tup Val [i64, .bool] =>
                 Expr.let_ (Op.mk (.add i32) (aNc, Arg.imm 1, ())) fun pnc1 =>
                 Expr.group
                   (fun _ => Blocks.cons
                     (fun pl : Tup Val [.bool] =>
                       Expr.jump Js.fst (Arg.var psw.fst, Arg.var psw.snd.fst, aNv,
                         Arg.var pnc1.fst, Arg.var pl.fst, ()))
                     Blocks.nil)
                   fun Js2 =>
                     Expr.let_ (Op.mk (.zext 32 64) (Arg.imm 6, ())) fun p6 =>
                     Expr.let_ (Op.mk (.mul i64) (Arg.var p6.fst, Arg.imm 4, ())) fun p24 =>
                     Expr.let_ (Op.mk (.add i64) (Arg.var pK, Arg.var p24.fst, ())) fun pk6 =>
                     Expr.load i32 (Arg.var pk6.fst) fun ld =>
                     Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var ld, Arg.imm 0, ()))
                       fun pne =>
                     Expr.jnz (Arg.var pne.fst)
                       (Expr.jump Js2.fst (Arg.imm true, ()))
                       (Expr.let_ (Op.mk (.cmp .uge i32 .bool rfl) (aNv, aMvC, ())) fun puge =>
                         Expr.jnz (Arg.var puge.fst)
                           (Expr.jump Js2.fst (Arg.imm true, ()))
                           (Expr.jump Js2.fst (aLim, ()))))
               Blocks.nil)
             fun JsSw =>
               Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (aSwN, aSwMax, ())) fun plt =>
               Expr.jnz (Arg.var plt.fst)
                 (Expr.let_ (Op.mk (.mul i64) (aSwN, Arg.imm 4, ())) fun swm =>
                  Expr.let_ (Op.mk (.add i64) (Arg.var pSwRefs, Arg.var swm.fst, ())) fun psw =>
                  Expr.store aCr (Arg.var psw.fst)
                    (Expr.let_ (Op.mk (.add i64) (aSwN, Arg.imm 1, ())) fun swn1 =>
                     Expr.jump JsSw.fst (Arg.var swn1.fst, aSwOvf, ())))
                 (Expr.jump JsSw.fst (aSwN, Arg.imm true, ()))))
        (coneRollbackLoopExpr pWs pTmk aSavedNv aNv fun nvr =>
          Expr.jump Js.fst (aSwN, aSwOvf, Arg.var nvr, aNc, Arg.imm true, ()))

public theorem cone_occ_add_clause_block_wp {Γ : Env}
    (hAddImp : Γ.Has "kissat_sweep_add_imported_clause" sweepAddImportedSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp pK : BitVec 64}
    {cv qi_l savedNv nv nc cr sz : BitVec 32} {sw_n : BitVec 64} {sw_ovf lim : Bool}
    {aSwMax aSwN : Arg Val i64} {aSwOvf aLim : Arg Val .bool}
    {aCr aSz aSavedNv aNv aNc aMvC : Arg Val i32}
    {vs0 vs : ArrVals} {ws0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_done : Val i64 → Val .bool → Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hpK : pK = (kittenLayoutOfCap h0.scratch_cap.toNat).kPtr h0.scratch_buf)
    (haswmax : aSwMax.val = h0.max_vars) (haswn : aSwN.val = sw_n) (_haswovf : aSwOvf.val = sw_ovf)
    (hacr : aCr.val = cr) (haSz : aSz.val = sz) (hasav : aSavedNv.val = savedNv)
    (hanv : aNv.val = nv) (_hanc : aNc.val = nc) (_halim : aLim.val = lim)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hsb : ConeSavedBase F0 F_cur h0 vs0 h vs cv qi_l savedNv ws0 nv.toNat sw_n false)
    (hqi_sav : qi_l.toNat < savedNv.toNat) (hsav_ge1 : 1 ≤ savedNv.toNat)
    (hsz28 : sz.toNat < 2 ^ 28) (hsz_tmp : sz.toNat ≤ vs.tmp_lits.length)
    (hlts : ∀ j < sz.toNat, (vs.tmp_lits[j]?.getD 0#32).toNat < 2 * nv.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause ((vs.tmp_lits.take sz.toNat).map fun l =>
      2 * (vs.work_stk1[l.toNat / 2]?.getD 0#32).toNat + l.toNat % 2)))
    (_hlim0 : lim = false) (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m)
    (hCont : ∀ (sw_n' : BitVec 64) (sw_ovf' : Bool) (nv' nc' : BitVec 32) (lim' : Bool)
      (vs' : ArrVals) (m' : Mem 64),
      savedNv.toNat ≤ nv'.toNat →
      ConeBase F0 F_cur h0 vs0 h vs' cv qi_l nv'.toNat sw_n' lim' →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_done sw_n' sw_ovf' nv' nc' lim') m') :
    wp Γ Q X (coneOccAddClauseBlockExpr hp h0.tmp_lits h0.arena h0.shrink_stk pK
      h0.work_stk1 h0.tarjan_mark aSwMax aSwN aSwOvf aCr aSz aSavedNv aNv aNc aMvC aLim
      k_done) m := by
  let L := kittenLayoutOfCap h0.scratch_cap.toNat
  have hL : L.Valid := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hL_scr : L.scrLen = h0.scratch_cap.toNat := kittenLayoutOfCap_scrLen hmin
  have hh := hsb.hcone.hhdr
  have hptrs := hh.ptrs
  rw [← hptrs.2.2.1, ← hptrs.2.2.2.2.2.1, ← hptrs.2.2.2.2.2.2.2.1]
  unfold coneOccAddClauseBlockExpr
  refine wp_join_group (ts := [i64, .bool, i32, i32, .bool])
    (fun (sw_n', sw_ovf', nv', nc', lim', ()) m' => savedNv.toNat ≤ nv'.toNat ∧
      ∃ vs' : ArrVals,
        ConeBase F0 F_cur h0 vs0 h vs' cv qi_l nv'.toNat sw_n' lim' ∧
        (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m')
    ?_ ?_
  · rintro _ ⟨sw_n', sw_ovf', nv', nc', lim', ⟨⟩⟩ m' ⟨hle_s, vs', hsb', hm'⟩
    exact hCont sw_n' sw_ovf' nv' nc' lim' vs' m' hle_s hsb' hm'
  · intro Js hJs
    refine cone_call_add_imp_wp hAddImp haSz hmin hb hsb.hlen hsb.hro hsb.hgu hsb.hcone
      hsz28 hsz_tmp hlts hent hm ?_
    intro ok vs1 m1 hlen1 hro1 hgu1 hcone1 htmk1 hws1 _ hsw1 hm1
    have hsw1' : ConeSwRefsOk h0 vs0 vs1 sw_n :=
      ⟨hsb.hsw.le_max, fun i hi => by rw [hsw1]; exact hsb.hsw.mem_refs i hi⟩
    cases ok
    · have hsb1 : ConeSavedBase F0 F_cur h0 vs0 h vs1 cv qi_l savedNv ws0 nv.toNat sw_n true :=
        ⟨hlen1, hro1, hgu1, hsw1', hcone1.toLimTrue, by rw [htmk1]; exact hsb.htmk,
         by rw [hws1]; exact hsb.hwk, hsb.hsav_le,
         fun j hj => by rw [hws1]; exact hsb.hws j hj, fun h => absurd h (by decide)⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          refine cone_rollback_loop_wp hasav hanv hb hmin hqi_sav hsav_ge1 hsb1 hm1 ?_
          intro vsR mR hsbR hmR
          sym =>
            fsteps_nogrp
            ftactic => rw [haswn]; exact ⟨le_refl _, vsR, hsbR.toConeBase, hmR⟩
    · obtain ⟨hcr_lt, hlen2, hrefs2, hdense2⟩ := cone_update_swept_dense true hb hcone1.hhdr hlen1
        hcone1.hdense hcone1.hrefs hcr_ref
      let ar2 := vs1.arena.set cr.toNat (arenaHdr vs1.arena cr.toNat ||| 0x04000000#32)
      let vs2 := vs1.set .arena ar2
      have hro2 : ConeRoEq vs0 vs2 :=
        coneRoEq_set hro1 .arena (by decide) ⟨by decide, by decide, by decide, by decide⟩ ar2
      have hsb2 : ConeBase F0 F_cur h0 vs0 h vs2 cv qi_l nv.toNat sw_n false :=
        ⟨hlen2, hro2, ⟨hgu1.gu_len, hgu1.gu_other, hgu1.hwm_clean, hgu1.hwm_ge⟩,
         ⟨hsw1'.le_max, hsw1'.mem_refs⟩,
         { hcone1 with hdense := hdense2, hrefs := hrefs2 },
         by dsimp only [vs2, ArrVals.set]; rw [htmk1]; exact hsb.htmk,
         by dsimp only [vs2, ArrVals.set]; rw [hws1]; exact hsb.hwk⟩
      have hcr_c0 : (BitVec.setWidth 64 aCr.val).toNat < vs1.arena.length := by
        rw [hacr, bv_c0_zext32_64]; exact hcr_lt
      rw [ArrSet.extract (a := .arena) (by decide : .arena ∈ sweepConeArrs)] at hm1
      dsimp only [arrAtom] at hm1
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m2 pk2 hpk2 _ hm2_raw
          have hm2 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs2 ⋆ R) m2 := by
            have hrest :
                ArrSet h (sweepConeArrs.erase .arena) vs2 =
                ArrSet h (sweepConeArrs.erase .arena) vs1 :=
              cone_arrSet_erase_set h vs1 .arena _
            have hpk_eq : pk2 = ar2 := by
              rw [hpk2]; dsimp only [ar2, arenaHdr]
              rw [List.getElem?_eq_getElem hcr_lt, Option.getD_some]
              simp only [hacr]
            rw [ArrSet.extract (h := h) (a := .arena) (by decide : .arena ∈ sweepConeArrs), hrest]
            simp only [arrset_simp, show vs2.arena = ar2 from rfl, ← hpk_eq]
            exact sep_cast hm2_raw (by ac_rfl)
          refine wp_join_group (ts := [i64, .bool])
            (fun (sw_n', sw_ovf', ()) mS => ∃ vsS : ArrVals,
              ConeBase F0 F_cur h0 vs0 h vsS cv qi_l nv.toNat sw_n' false ∧
              (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vsS ⋆ R) mS)
            ?_ ?_
          · rintro _ ⟨sw_n', sw_ovf', ⟨⟩⟩ mS ⟨vsS, hsbS, hmS⟩
            have hscrS_L : vsS.scratch_buf.length = L.scrLen :=
              hsbS.hcone.scr_len.trans hL_scr.symm
            obtain ⟨hb6, _⟩ := cone_scr_get_hdr hL hscrS_L (idx := 6) (by decide)
            have hk6_addr : pK + 24#64 = h.scratch_buf + BitVec.ofNat 64 (4 * (L.k6Base + 6)) := by
              rw [hpK, hptrs.2.2.2.2.2.2.2.2.2.2.2]; exact cone_kPtr_add24 hL h0.scratch_buf
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [.bool]) (fun (lim', ()) mJ => mJ = mS) ?_ ?_
                · rintro _ ⟨lim', ⟨⟩⟩ mJ hmJ; subst hmJ
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [hanv]
                      cases lim'
                      · exact ⟨hsb.hsav_le, vsS, hsbS, hmS⟩
                      · exact ⟨hsb.hsav_le, vsS, hsbS.toLimTrue, hmS⟩
                · intro Js2 hJs2
                  have hmS_ex := hmS
                  rw [ArrSet.extract (a := .scratch_buf)
                    (by decide : .scratch_buf ∈ sweepConeArrs)] at hmS_ex
                  dsimp only [arrAtom] at hmS_ex
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      dsimp only
                      rw [show (BitVec.ofNat 64 6 * 4 : BitVec 64) = 24#64 from rfl, hk6_addr]
                      sym =>
                        fsteps_nogrp
                        · ftactic => rfl
                        · ftactic => rfl
                        · ftactic => rfl
          · intro JsSw hJsSw
            have hm2_ex := hm2
            rw [ArrSet.extract (a := .shrink_stk)
              (by decide : .shrink_stk ∈ sweepConeArrs)] at hm2_ex
            dsimp only [arrAtom] at hm2_ex
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hlt_sw : sw_n.toNat < h0.max_vars.toNat := by
                    have hlt : aSwN.val.toNat < aSwMax.val.toNat := ‹_›
                    rwa [haswn, haswmax] at hlt
                  have hsw_len := cone_len_shrk hsb2.hlen
                  have hsw_bd : aSwN.val.toNat < vs2.shrink_stk.length := by
                    rw [haswn, hsw_len]; exact hlt_sw
                  obtain ⟨_, hsw3⟩ := coneSwRefsOk_push hb hsb2.hlen hsb2.hsw hlt_sw hcr_ref
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i m3 pk3 hpk3 _ hm3_raw
                      let vs3 := vs2.set .shrink_stk (vs2.shrink_stk.set sw_n.toNat cr)
                      have hlen3 : ArrLensOk h0 sweepConeArrs vs3 :=
                        arrLensOk_set hsb2.hlen .shrink_stk _ ((List.length_set).trans hsw_len)
                      have hro3 : ConeRoEq vs0 vs3 := coneRoEq_set hsb2.hro .shrink_stk (by decide)
                        ⟨by decide, by decide, by decide, by decide⟩ _
                      have hdense3 : SweepDenseInvW F0 F_cur h vs3 :=
                        sweepDenseInvW_congr hsb2.hcone.hdense rfl rfl rfl rfl
                          hsb2.hcone.hdense.cur_level_zero rfl
                          hsb2.hcone.hdense.witness.inconsistent_sound
                          rfl rfl rfl rfl rfl rfl rfl rfl rfl hsb2.hcone.hdense.lit_marks_clear
                      have hsb3 : ConeBase F0 F_cur h0 vs0 h vs3 cv qi_l nv.toNat
                          (sw_n + 1#64) false :=
                        ⟨hlen3, hro3,
                         ⟨hsb2.hgu.gu_len, hsb2.hgu.gu_other, hsb2.hgu.hwm_clean, hsb2.hgu.hwm_ge⟩,
                         hsw3, { hsb2.hcone with hdense := hdense3 }, hsb2.htmk, hsb2.hwk⟩
                      have hm3 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs3 ⋆ R) m3 := by
                        have hrest :
                            ArrSet h (sweepConeArrs.erase .shrink_stk) vs3 =
                            ArrSet h (sweepConeArrs.erase .shrink_stk) vs2 :=
                          cone_arrSet_erase_set h vs2 .shrink_stk _
                        have hpk_eq : pk3 = vs3.shrink_stk := by
                          rw [hpk3]; dsimp only [vs3, ArrVals.set]; simp only [haswn]
                          change vs2.shrink_stk.set sw_n.toNat aCr.val = _; rw [hacr]
                        rw [ArrSet.extract (h := h) (a := .shrink_stk)
                          (by decide : .shrink_stk ∈ sweepConeArrs), hrest]
                        simp only [arrset_simp, ← hpk_eq]; exact sep_cast hm3_raw (by ac_rfl)
                      rw [haswn]
                      exact ⟨vs3, hsb3, hm3⟩
              · ftactic => rw [haswn]; exact ⟨vs2, hsb2, hm2⟩

/-! ## 5. Binary Watch-Entry Body (`coneBinWatchBodyExpr`) -/

@[expose] public noncomputable def coneBinWatchAdd2Expr
    (pH pTmk pTmp pWs pKimp pK : Val i64) (ot ov : Val i32)
    (aPol aCurTmk aMvAlloc aMvC aLayerStart : Arg Val i32)
    (nvW ncW : Val i32) (limW : Val .bool)
    (k_cont k_add2 : Val i32 → Val i32 → Val .bool → Expr Val Cont [i64])
    (k_brk : Val i32 → Val i32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (fun _ =>
    Blocks.cons (fun (_ : Tup Val []) =>
      Expr.group (fun _ =>
        Blocks.cons (fun (pb : Tup Val [i32, .bool]) =>
          Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun i0 =>
          Expr.let_ (Op.mk (.mul i64) (Arg.var i0.fst, Arg.imm 4, ())) fun i04 =>
          Expr.let_ (Op.mk (.add i64) (Arg.var pTmp, Arg.var i04.fst, ())) fun pa0 =>
          Expr.let_ (Op.mk (.shl i32) (aCurTmk, Arg.imm 1, ())) fun c1 =>
          Expr.let_ (Op.mk (.or i32) (Arg.var c1.fst, aPol, ())) fun l0 =>
          Expr.store (Arg.var l0.fst) (Arg.var pa0.fst)
            (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun i1 =>
            Expr.let_ (Op.mk (.mul i64) (Arg.var i1.fst, Arg.imm 4, ())) fun i14 =>
            Expr.let_ (Op.mk (.add i64) (Arg.var pTmp, Arg.var i14.fst, ())) fun pa1 =>
            Expr.let_ (Op.mk (.zext 32 64) (Arg.var ov, ())) fun ovz4 =>
            Expr.let_ (Op.mk (.mul i64) (Arg.var ovz4.fst, Arg.imm 4, ())) fun ov4_4 =>
            Expr.let_ (Op.mk (.add i64) (Arg.var pTmk, Arg.var ov4_4.fst, ())) fun pta4 =>
            Expr.load i32 (Arg.var pta4.fst) fun ld2 =>
            Expr.let_ (Op.mk (.sub i32) (Arg.var ld2, Arg.imm 1, ())) fun lm1 =>
            Expr.let_ (Op.mk (.shl i32) (Arg.var lm1.fst, Arg.imm 1, ())) fun lm1s =>
            Expr.let_ (Op.mk (.and i32) (Arg.var ot, Arg.imm 1, ())) fun ot1 =>
            Expr.let_ (Op.mk (.or i32) (Arg.var lm1s.fst, Arg.var ot1.fst, ())) fun l1 =>
            Expr.store (Arg.var l1.fst) (Arg.var pa1.fst)
              (coneAddClauseBlockExpr pH pTmp pK pWs pTmk
                (Arg.imm 2) (Arg.var nvW) (Arg.var pb.fst)
                (Arg.var ncW) aMvC (Arg.var pb.snd.fst) k_add2)))
        Blocks.nil)
        fun Jb =>
        Expr.let_ (Op.mk (.zext 32 64) (Arg.var ov, ())) fun ovz3 =>
        Expr.let_ (Op.mk (.mul i64) (Arg.var ovz3.fst, Arg.imm 4, ())) fun ov4_3 =>
        Expr.let_ (Op.mk (.add i64) (Arg.var pTmk, Arg.var ov4_3.fst, ())) fun pta3 =>
        Expr.load i32 (Arg.var pta3.fst) fun t0 =>
        Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var t0, Arg.imm 0, ())) fun ht0 =>
        Expr.jnz (Arg.var ht0.fst)
          (Expr.let_ (Op.mk (.cmp .uge i32 .bool rfl) (Arg.var nvW, aMvAlloc, ())) fun hmv =>
            Expr.jnz (Arg.var hmv.fst)
              (k_brk nvW ncW)
              (Expr.let_ (Op.mk (.zext 32 64) (Arg.var nvW, ())) fun nvz =>
                Expr.let_ (Op.mk (.mul i64) (Arg.var nvz.fst, Arg.imm 4, ())) fun nv4 =>
                Expr.let_ (Op.mk (.add i64) (Arg.var pWs, Arg.var nv4.fst, ())) fun pwsa =>
                Expr.store (Arg.var ov) (Arg.var pwsa.fst)
                  (Expr.let_ (Op.mk (.zext 32 64) (Arg.var nvW, ())) fun nvzk =>
                  Expr.let_ (Op.mk (.mul i64) (Arg.var nvzk.fst, Arg.imm 4, ())) fun nv4k =>
                  Expr.let_ (Op.mk (.add i64) (Arg.var pKimp, Arg.var nv4k.fst, ())) fun pka =>
                  Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var pka.fst)
                    (Expr.let_ (Op.mk (.add i32) (Arg.var nvW, Arg.imm 1, ())) fun nv1 =>
                    Expr.let_ (Op.mk (.zext 32 64) (Arg.var ov, ())) fun ovz3b =>
                    Expr.let_ (Op.mk (.mul i64) (Arg.var ovz3b.fst, Arg.imm 4, ())) fun ov4_3b =>
                    Expr.let_ (Op.mk (.add i64) (Arg.var pTmk, Arg.var ov4_3b.fst, ())) fun pta3b =>
                    Expr.store (Arg.var nv1.fst) (Arg.var pta3b.fst)
                      (Expr.jump Jb.fst (Arg.var nv1.fst, Arg.var limW, ()))))))
          (Expr.jump Jb.fst (Arg.var nvW, Arg.var limW, ())))
      Blocks.nil)
    fun Ja =>
    Expr.let_ (Op.mk (.zext 32 64) (Arg.var ov, ())) fun ovz2 =>
    Expr.let_ (Op.mk (.mul i64) (Arg.var ovz2.fst, Arg.imm 4, ())) fun ov4_2 =>
    Expr.let_ (Op.mk (.add i64) (Arg.var pTmk, Arg.var ov4_2.fst, ())) fun pta2 =>
    Expr.load i32 (Arg.var pta2.fst) fun old =>
    Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var old, Arg.imm 0, ())) fun hnz =>
    Expr.jnz (Arg.var hnz.fst)
      (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ov, ())) fun ovz2b =>
        Expr.let_ (Op.mk (.mul i64) (Arg.var ovz2b.fst, Arg.imm 4, ())) fun ov4_2b =>
        Expr.let_ (Op.mk (.add i64) (Arg.var pTmk, Arg.var ov4_2b.fst, ())) fun pta2b =>
        Expr.load i32 (Arg.var pta2b.fst) fun old2 =>
        Expr.let_ (Op.mk (.sub i32) (Arg.var old2, Arg.imm 1, ())) fun old1 =>
        Expr.let_ (Op.mk (.cmp .ult i32 .bool rfl) (Arg.var old1.fst, aLayerStart, ())) fun hls =>
        Expr.jnz (Arg.var hls.fst)
          (k_cont nvW ncW limW)
          (Expr.jump Ja.fst ()))
      (Expr.jump Ja.fst ())

@[expose] public noncomputable def coneBinWatchBodyExpr
    (pH pVals pFl pRepr pTmk pTmp pWs pKimp pK : Val i64)
    (w0 : Val i32) (_p1 : Val i64)
    (aPol aLit aCv aCurTmk aMvAlloc aMvC aLayerStart : Arg Val i32)
    (nvW ncW : Val i32) (limW : Val .bool)
    (k_cont k_add2 : Val i32 → Val i32 → Val .bool → Expr Val Cont [i64])
    (k_brk : Val i32 → Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (.and i32) (Arg.var w0, Arg.imm 2147483647, ())) fun ot =>
  Expr.let_ (Op.mk (.lshr i32) (Arg.var ot.fst, Arg.imm 1, ())) fun ov =>
  Expr.let_ (Op.mk (.zext 32 64) (Arg.var ov.fst, ())) fun ovz =>
  Expr.let_ (Op.mk (.add i64) (Arg.var pH, Arg.imm 776, ())) fun pcva =>
  Expr.load i64 (Arg.var pcva.fst) fun cv64 =>
  Expr.let_ (Op.mk (.cmp .uge i64 .bool rfl) (Arg.var ovz.fst, Arg.var cv64, ())) fun hov =>
  Expr.jnz (Arg.var hov.fst)
    (k_cont nvW ncW limW)
    (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ov.fst, ())) fun ovz2 =>
      Expr.let_ (Op.mk (.mul i64) (Arg.var ovz2.fst, Arg.imm 4, ())) fun ov4 =>
      Expr.let_ (Op.mk (.add i64) (Arg.var pFl, Arg.var ov4.fst, ())) fun pfa =>
      Expr.load i32 (Arg.var pfa.fst) fun fl =>
      Expr.let_ (Op.mk (.and i32) (Arg.var fl, Arg.imm 1, ())) fun fl1 =>
      Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var fl1.fst, Arg.imm 0, ())) fun hfl0 =>
      Expr.jnz (Arg.var hfl0.fst)
        (k_cont nvW ncW limW)
        (Expr.let_ (Op.mk (.shl i32) (Arg.var ov.fst, Arg.imm 1, ())) fun ovsh1 =>
          Expr.let_ (Op.mk (.zext 32 64) (Arg.var ovsh1.fst, ())) fun ovshz =>
          Expr.let_ (Op.mk (.mul i64) (Arg.var ovshz.fst, Arg.imm 4, ())) fun ovsh4 =>
          Expr.let_ (Op.mk (.add i64) (Arg.var pRepr, Arg.var ovsh4.fst, ())) fun pra =>
          Expr.load i32 (Arg.var pra.fst) fun rep =>
          Expr.let_ (Op.mk (.shl i32) (Arg.var ov.fst, Arg.imm 1, ())) fun ovsh2 =>
          Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var rep, Arg.var ovsh2.fst, ()))
            fun hrep =>
          Expr.jnz (Arg.var hrep.fst)
            (k_cont nvW ncW limW)
            (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ot.fst, ())) fun otz =>
              Expr.let_ (Op.mk (.add i64) (Arg.var pVals, Arg.var otz.fst, ())) fun pva =>
              Expr.load i8 (Arg.var pva.fst) fun ovv =>
              Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) fun z8 =>
              Expr.let_ (Op.mk (.sext 8 32) (Arg.var ovv, ())) fun ovs =>
              Expr.let_ (Op.mk (.sext 8 32) (Arg.var z8.fst, ())) fun zs =>
              Expr.let_ (Op.mk (.cmp .sgt i32 .bool rfl) (Arg.var ovs.fst, Arg.var zs.fst, ()))
                fun hsgt =>
              Expr.jnz (Arg.var hsgt.fst)
                (k_cont nvW ncW limW)
                (Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var ov.fst, aCv, ())) fun heqcv =>
                  Expr.jnz (Arg.var heqcv.fst)
                    (Expr.group (fun _ =>
                      Blocks.cons (fun (pb : Tup Val [i32, .bool]) =>
                        k_cont nvW pb.fst pb.snd.fst) Blocks.nil)
                      fun Jb =>
                      Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var ot.fst, aLit, ()))
                        fun heqlit =>
                      Expr.jnz (Arg.var heqlit.fst)
                        (coneBinUnitCallExpr pH pTmp pK aCurTmk aPol
                          (Arg.var ncW) (Arg.var limW)
                          (fun nc' lim' => Expr.jump Jb.fst (Arg.var nc', Arg.var lim', ())))
                        (Expr.jump Jb.fst (Arg.var ncW, Arg.var limW, ())))
                    (Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) fun z8b =>
                      Expr.let_ (Op.mk (.sext 8 32) (Arg.var ovv, ())) fun ovsb =>
                      Expr.let_ (Op.mk (.sext 8 32) (Arg.var z8b.fst, ())) fun zsb =>
                      Expr.let_ (Op.mk (.cmp .slt i32 .bool rfl)
                        (Arg.var ovsb.fst, Arg.var zsb.fst, ())) fun hslt =>
                      Expr.jnz (Arg.var hslt.fst)
                        (coneBinUnitCallExpr pH pTmp pK aCurTmk aPol
                          (Arg.var ncW) (Arg.var limW)
                          (fun nc' lim' => k_cont nvW nc' lim'))
                        (coneBinWatchAdd2Expr pH pTmk pTmp pWs pKimp pK ot.fst ov.fst
                          aPol aCurTmk aMvAlloc aMvC aLayerStart nvW ncW limW
                          k_cont k_add2 k_brk))))))

set_option framecalc.foldPk false in
private theorem cone_bin_watch_add2_wp {Γ : Env}
    (hAddImp : Γ.Has "kissat_sweep_add_imported_clause" sweepAddImportedSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp pKimp pK : BitVec 64}
    {pol cv curTmk nv_w nc_w layerEnd ot ov qi_l : BitVec 32} {sw_n : BitVec 64}
    {aPol aCurTmk aMvAlloc aMvC aLayerStart : Arg Val i32}
    {vs0 vs_w : ArrVals} {R : Mem 64 → Prop} {mw : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_cont k_add2 : Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]}
    {k_brk : Val i32 → Val i32 → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hpKimp : pKimp = h0.scratch_buf + BitVec.ofNat 64 (4 * 1280))
    (hpK : pK = (kittenLayoutOfCap h0.scratch_cap.toNat).kPtr h0.scratch_buf)
    (hap : aPol.val = pol) (hact : aCurTmk.val = curTmk)
    (hamva : aMvAlloc.val.toNat = sweepConeMvAlloc h0 vs0)
    (hov_def : ov = ot >>> (1 : Nat)) (hpol : pol = 0#32 ∨ pol = 1#32)
    (hov_lt_cv : ov.toNat < h0.cur_vars.toNat) (hov_ne_cv : ov ≠ cv)
    (hcv_lt : cv.toNat < h0.cur_vars.toNat)
    (hent_bin : (cnfOfClauses F_cur).EntailsClause (cnfClause [2 * cv.toNat + pol.toNat, ot.toNat]))
    (hqi_le : qi_l.toNat < layerEnd.toNat) (hle_nv : layerEnd.toNat ≤ nv_w.toNat)
    (hcurTmk_w : curTmk = vs_w.tarjan_mark[cv.toNat]?.getD 0#32 - 1#32)
    (hb_w : ConeBase F0 F_cur h0 vs0 h vs_w cv qi_l nv_w.toNat sw_n false)
    (hmw0 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_w ⋆ R) mw)
    (hCont : wp Γ Q X (k_cont nv_w nc_w false) mw)
    (hAdd2 : ∀ {vs1 : ArrVals} {nv1 nc1 : BitVec 32} {lim1 : Bool} {m1 : Mem 64},
      layerEnd.toNat ≤ nv1.toNat →
      ConeBase F0 F_cur h0 vs0 h vs1 cv qi_l nv1.toNat sw_n lim1 →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs1 ⋆ R) m1 →
      wp Γ Q X (k_add2 nv1 nc1 lim1) m1)
    (hBrk : wp Γ Q X (k_brk nv_w nc_w) mw) :
    wp Γ Q X (coneBinWatchAdd2Expr hp h.tarjan_mark h.tmp_lits h.work_stk1 pKimp pK ot ov
      aPol aCurTmk aMvAlloc aMvC aLayerStart nv_w nc_w false k_cont k_add2 k_brk) mw := by
  let L := kittenLayoutOfCap h0.scratch_cap.toNat
  have hL : L.Valid := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hlen_w := hb_w.hlen; have hro_w := hb_w.hro; have hcone_w := hb_w.hcone
  have hh := hcone_w.hhdr; have hptrs := hh.ptrs
  have hcv_le := hb.dense.cur_vars_le
  have hpol_lt : pol.toNat < 2 := by rcases hpol with rfl | rfl <;> decide
  have htm_len := cone_len_tmk hlen_w
  have hov_tm : ov.toNat < vs_w.tarjan_mark.length := by rw [htm_len]; omega
  have hct : curTmk = qi_l := by rw [hcurTmk_w, hb_w.htmk]; bv_omega
  have hmap_lt : curTmk.toNat < nv_w.toNat := by rw [hct]; exact Nat.lt_of_lt_of_le hqi_le hle_nv
  let ws0 := vs_w.work_stk1
  have hsb0 : ConeSavedBase F0 F_cur h0 vs0 h vs_w cv qi_l nv_w ws0 nv_w.toNat sw_n false :=
    ⟨hlen_w, hro_w, hb_w.hgu, hb_w.hsw, hcone_w, hb_w.htmk, hb_w.hwk, le_refl _,
     fun _ _ => rfl, fun _ _ hj1 hj2 => by omega⟩
  unfold coneBinWatchAdd2Expr
  refine wp_join_group (ts := []) (fun () ma => ma = mw) ?_ ?_
  · rintro _ ⟨⟩ ma hma; subst ma
    refine wp_join_group (ts := [i32, .bool])
      (fun (nv_b, lim_b, ()) mB => ∃ vs_b : ArrVals,
        lim_b = false ∧ layerEnd.toNat ≤ nv_b.toNat ∧ nv_w.toNat ≤ nv_b.toNat ∧
        vs_b.tarjan_mark[ov.toNat]?.getD 0#32 ≠ 0#32 ∧
        (vs_b.tarjan_mark[ov.toNat]?.getD 0#32 - 1#32).toNat < nv_b.toNat ∧
        (vs_b.work_stk1[(vs_b.tarjan_mark[ov.toNat]?.getD 0#32 -
          1#32).toNat]?.getD 0#32).toNat = ov.toNat ∧
        ConeSavedBase F0 F_cur h0 vs0 h vs_b cv qi_l nv_w ws0 nv_b.toNat sw_n false ∧
        (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_b ⋆ R) mB) ?_ ?_
    · rintro _ ⟨nv_b, lim_b, ⟨⟩⟩ mB
        ⟨vs_b, hlim_b, hle_b, _hnv_wb, hov_nz, hov_lt_nb, hov_wk, hsb_b, hmB⟩
      subst hlim_b
      have htm_b_len := cone_len_tmk hsb_b.hlen
      have htmp_b_len := cone_len_tmp hsb_b.hlen
      have hhm_tmp : 2 ≤ vs_b.tmp_lits.length := by
        rw [htmp_b_len]
        have hne_nat : ov.toNat ≠ cv.toNat := fun h => hov_ne_cv (BitVec.eq_of_toNat_eq h)
        omega
      have hov_tmk_b : ov.toNat < vs_b.tarjan_mark.length := by rw [htm_b_len]; omega
      have hmv_ub := (kittenMaxVars_bounds hmin).2.1
      have hnv_b_mv := hsb_b.hcone.nv_le_maxV
      let l0 := (curTmk <<< (1 : Nat)) ||| pol
      let idx_ov := vs_b.tarjan_mark[ov.toNat]?.getD 0#32 - 1#32
      let l1 := (idx_ov <<< (1 : Nat)) ||| (ot &&& 1#32)
      have hidx_lt : idx_ov.toNat < nv_b.toNat := hov_lt_nb
      have hl0_to : l0.toNat = 2 * curTmk.toNat + pol.toNat :=
        cone_bv32_shl1_or_pol curTmk pol (by omega) hpol_lt
      have hot1_lt : (ot &&& 1#32).toNat < 2 := by
        rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have hl1_to : l1.toNat = 2 * idx_ov.toNat + (ot &&& 1#32).toNat :=
        cone_bv32_shl1_or_pol idx_ov (ot &&& 1#32) (by omega) hot1_lt
      let vs_t : ArrVals := vs_b.set .tmp_lits ((vs_b.tmp_lits.set 0 l0).set 1 l1)
      have hsb_t : ConeSavedBase F0 F_cur h0 vs0 h vs_t cv qi_l nv_w ws0 nv_b.toNat sw_n false :=
        cone_set_tmp_saved hsb_b (by rw [List.length_set, List.length_set])
      have hlts_t : ∀ j < (2#32 : BitVec 32).toNat,
          (vs_t.tmp_lits[j]?.getD 0#32).toNat < 2 * nv_b.toNat := fun j hj => by
        have hj2 : j = 0 ∨ j = 1 := by simp at hj; omega
        dsimp only [vs_t, ArrVals.set]
        rcases hj2 with rfl | rfl
        · rw [List.getElem?_set_ne (by decide), List.getElem?_set_self (by omega),
            Option.getD_some, hl0_to]
          have := hsb_b.hsav_le; omega
        · rw [List.getElem?_set_self (by rw [List.length_set]; omega), Option.getD_some,
            hl1_to]; omega
      have hent_t : (cnfOfClauses F_cur).EntailsClause (cnfClause
          ((vs_t.tmp_lits.take (2#32 : BitVec 32).toNat).map fun l =>
            2 * (vs_t.work_stk1[l.toNat / 2]?.getD 0#32).toNat + l.toNat % 2)) := by
        have htake : vs_t.tmp_lits.take 2 = [l0, l1] := by
          apply List.ext_getElem (by simp [List.length_take, vs_t, arrset_simp]; omega)
          intro j hj _
          have hj2 : j = 0 ∨ j = 1 := by
            simp [List.length_take, vs_t, arrset_simp] at hj; omega
          rcases hj2 with rfl | rfl <;> simp [vs_t, arrset_simp]
        change (cnfOfClauses F_cur).EntailsClause
          (cnfClause ((vs_t.tmp_lits.take 2).map fun l => _))
        rw [htake]; simp only [List.map_cons, List.map_nil]
        have hd0 : l0.toNat / 2 = curTmk.toNat := by omega
        have hm0' : l0.toNat % 2 = pol.toNat := by omega
        have hd1 : l1.toNat / 2 = idx_ov.toNat := by omega
        have hm1' : l1.toNat % 2 = (ot &&& 1#32).toNat := by omega
        have hot_eq2 : 2 * ov.toNat + (ot &&& 1#32).toNat = ot.toNat := by
          have h1 : (ot &&& 1#32).toNat = ot.toNat % 2 := by
            rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
          have h2 : ov.toNat = ot.toNat / 2 := by
            rw [hov_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          omega
        have hcur_wk : (vs_b.work_stk1[curTmk.toNat]?.getD 0#32).toNat = cv.toNat := by
          rw [hct]; exact hsb_b.hwk
        dsimp only [vs_t, ArrVals.set]
        rwa [hd0, hm0', hd1, hm1', hcur_wk, hov_wk, hot_eq2]
      rw [cone_arrSet_unfold] at hmB
      have hov_tmk_b64 : (BitVec.setWidth 64 ov).toNat < vs_b.tarjan_mark.length := by
        rw [bv_c0_zext32_64]; exact hov_tmk_b
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i _ pk0 hpk0 _ _ m_t pk1 hpk1 _ hm_t
          have hm_t' : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_t ⋆ R) m_t := by
            have hcongr : vs_b.tarjan_mark[ov.toNat]'hov_tmk_b =
                vs_b.tarjan_mark[ov.toNat]?.getD 0#32 := by
              rw [List.getElem?_eq_getElem hov_tmk_b, Option.getD_some]
            have hpk_eq : pk1 = vs_t.tmp_lits := by
              dsimp only [vs_t, ArrVals.set, l0, l1, idx_ov]
              rw [hpk1, hpk0, hact, hap, hcongr]
            rw [cone_arrSet_unfold, ← hpk_eq]; dsimp only [FullHdr.At, vs_t, ArrVals.set]
            exact sep_cast hm_t (by simp only [sep_assoc])
          have hqi_w : qi_l.toNat < nv_w.toNat := Nat.lt_of_lt_of_le hqi_le hle_nv
          rw [hptrs.2.2.1, hptrs.2.2.2.2.2.2.2.2.1, hptrs.2.2.2.2.2.2.2.2.2.1]
          refine cone_add_clause_block_wp hAddImp hb hmin hpK rfl rfl rfl rfl rfl
            hsb_t hqi_w (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hqi_w))
            (by decide) (by simpa [vs_t, arrset_simp] using hhm_tmp)
            hlts_t hent_t rfl hm_t' ?_
          intro nv'' nc'' lim'' vs'' m'' hnw_le hb'' hm''
          exact hAdd2 (le_trans hle_nv hnw_le) hb'' hm''
    · intro Jb hJb
      have hmw_u := hmw0; rw [cone_arrSet_unfold] at hmw_u
      have hov_tmk_w64 : (BitVec.setWidth 64 ov).toNat < vs_w.tarjan_mark.length := by
        rw [bv_c0_zext32_64]; exact hov_tm
      sym =>
        fsteps_nogrp
        · ftactic => exact hBrk
        · ftactic =>
            have htmk_0 : vs_w.tarjan_mark[ov.toNat]?.getD 0#32 = 0#32 := by
              have h0 : vs_w.tarjan_mark[ov.toNat]'hov_tm = 0#32 := ‹_›
              rw [List.getElem?_eq_getElem hov_tm, Option.getD_some]; exact h0
            have hnv_lt : nv_w.toNat < sweepConeMvAlloc h0 vs0 := by
              have hng : ¬ aMvAlloc.val.toNat ≤ nv_w.toNat := ‹_›; omega
            have hnv_lt_maxV : nv_w.toNat < kittenMaxVars h0.scratch_cap.toNat :=
              Nat.lt_of_lt_of_le hnv_lt (sweepConeMvAlloc_bounds (vs0 := vs0) hmin).2
            obtain ⟨h1280_lt, hnv_cv, hnv1_to, hsb_p, hpush_wk⟩ :=
              cone_push_var_ok hb hmin hsb0 hnv_lt hov_lt_cv htmk_0
                (Nat.lt_of_lt_of_le hqi_le hle_nv)
            have hws_len := cone_len_ws1 hlen_w
            have hnv_ws : (BitVec.setWidth 64 nv_w).toNat < vs_w.work_stk1.length := by
              rw [hws_len, bv_c0_zext32_64]; omega
            have hkimp_addr : pKimp + BitVec.setWidth 64 nv_w * 4#64 =
                h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + nv_w.toNat)) := by
              rw [hpKimp, hptrs.2.2.2.2.2.2.2.2.2.2.2]
              exact cone_kImpPtr_add hL h0.scratch_buf hnv_lt_maxV
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i m_w pk_w hpk_w _ hm_w
                dsimp only
                rw [show pKimp + BitVec.setWidth 64 nv_w * 4 =
                  h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + nv_w.toNat)) from hkimp_addr]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i _ pk_k hpk_k _ _ m_p pk_t hpk_t _ hm_p
                    let vs_p : ArrVals :=
                      { vs_w with
                        work_stk1 := vs_w.work_stk1.set nv_w.toNat ov
                        scratch_buf := vs_w.scratch_buf.set (1280 + nv_w.toNat) 0xFFFFFFFF#32
                        tarjan_mark := vs_w.tarjan_mark.set ov.toNat (nv_w + 1#32) }
                    have hm_p' : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_p ⋆ R) m_p := by
                      rw [cone_arrSet_unfold]; dsimp only [FullHdr.At, vs_p]
                      rw [Nat.add_comm 1280 nv_w.toNat, ← hpk_w, ← hpk_k, ← hpk_t]
                      exact sep_cast hm_p (by simp only [sep_assoc])
                    have htmk'_ov : vs_p.tarjan_mark[ov.toNat]?.getD 0#32 = nv_w + 1#32 := by
                      have h1 : ov.toNat < vs_p.tarjan_mark.length := by simp [vs_p, hov_tm]
                      rw [List.getElem?_eq_getElem h1, Option.getD_some]; simp [vs_p]
                    have hidx_eq : (vs_p.tarjan_mark[ov.toNat]?.getD 0#32 - 1#32).toNat =
                        nv_w.toNat := by rw [htmk'_ov]; bv_omega
                    have hnv1' : (nv_w + 1 : BitVec 32).toNat = nv_w.toNat + 1 := hnv1_to
                    refine ⟨vs_p, rfl, by omega, by omega, ?_,
                      by rw [hidx_eq, hnv1']; omega, by rw [hidx_eq]; exact hpush_wk,
                      hsb_p, hm_p'⟩
                    rw [htmk'_ov]; intro h0
                    have h1 : (nv_w + 1#32).toNat = 0 := by rw [h0]; rfl
                    rw [hnv1_to] at h1; omega
        · ftactic =>
            have htmk_nz : vs_w.tarjan_mark[ov.toNat]?.getD 0#32 ≠ 0#32 := by
              have hne : ¬ vs_w.tarjan_mark[ov.toNat]'hov_tm = 0#32 := ‹_›
              rw [List.getElem?_eq_getElem hov_tm, Option.getD_some]; exact hne
            obtain ⟨i_ov, hi_lt, hi_wk, hi_tmk⟩ : ∃ i < nv_w.toNat,
                (vs_w.work_stk1[i]?.getD 0#32).toNat = ov.toNat ∧
                vs_w.tarjan_mark[ov.toNat]?.getD 0#32 = BitVec.ofNat 32 (i + 1) :=
              (hcone_w.rev ov.toNat hov_lt_cv).elim (fun h0 => absurd h0 htmk_nz) id
            have hi_eq : (vs_w.tarjan_mark[ov.toNat]?.getD 0#32 - 1#32).toNat = i_ov := by
              rw [hi_tmk]; have := hcone_w.nv_le_cv; bv_omega
            exact ⟨vs_w, rfl, hle_nv, le_refl _, htmk_nz,
              by rw [hi_eq]; exact hi_lt, by rw [hi_eq]; exact hi_wk, hsb0, hmw0⟩
  · intro Ja hJa
    have hmw_t := hmw0
    rw [ArrSet.extract (a := .tarjan_mark)
      (by decide : .tarjan_mark ∈ sweepConeArrs)] at hmw_t
    dsimp only [arrAtom] at hmw_t
    have hov_tmk_w64 : (BitVec.setWidth 64 ov).toNat < vs_w.tarjan_mark.length := by
      rw [bv_c0_zext32_64]; exact hov_tm
    sym =>
      fsteps_nogrp
      · ftactic => exact hCont
      · ftactic => rfl
      · ftactic => rfl

public theorem cone_bin_watch_body_wp {Γ : Env}
    (hAddImp : Γ.Has "kissat_sweep_add_imported_clause" sweepAddImportedSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp : BitVec 64}
    {pH pVals pFl pRepr pTmk pTmp pWs pKimp pK : Val i64}
    {pol cv curTmk nv_w nc_w layerEnd lit w0 : BitVec 32} {sw_n : BitVec 64}
    {aPol aLit aCv aCurTmk aMvAlloc aMvC aLayerStart : Arg Val i32} {lim_w : Bool}
    {pw p1 pWEnd : BitVec 64} {qi_l : BitVec 32} {vs0 vs_w : ArrVals}
    {R : Mem 64 → Prop} {mw : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_cont k_add2 : Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]}
    {k_brk : Val i32 → Val i32 → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hpH : pH = hp) (hpVals : pVals = h0.values) (hpFl : pFl = h0.flags)
    (hpRepr : pRepr = h0.repr) (hpTmk : pTmk = h0.tarjan_mark) (hpTmp : pTmp = h0.tmp_lits)
    (hpWs : pWs = h0.work_stk1)
    (hpKimp : pKimp = h0.scratch_buf + BitVec.ofNat 64 (4 * 1280))
    (hpK : pK = (kittenLayoutOfCap h0.scratch_cap.toNat).kPtr h0.scratch_buf)
    (hap : aPol.val = pol) (hlit : aLit.val = lit) (hacv : aCv.val = cv)
    (hact : aCurTmk.val = curTmk)
    (hamva : aMvAlloc.val.toNat = sweepConeMvAlloc h0 vs0)
    (hlim_f : lim_w = false) (hp1_eq : p1 = pw + 1#64) (hp_lt : pw.toNat < pWEnd.toNat)
    (hslice : DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.watch_stk
      lit.toNat pw.toNat (pWEnd.toNat - pw.toNat))
    (hw0_s : vs0.watch_stk[pw.toNat]? = some w0)
    (hw0_bin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hlit_def : lit = (cv <<< (1 : Nat)) ||| pol) (hpol : pol = 0#32 ∨ pol = 1#32)
    (hqi_le : qi_l.toNat < layerEnd.toNat) (hle_nv : layerEnd.toNat ≤ nv_w.toNat)
    (hcurTmk_w : curTmk = vs_w.tarjan_mark[cv.toNat]?.getD 0#32 - 1#32)
    (hb_w : ConeBase F0 F_cur h0 vs0 h vs_w cv qi_l nv_w.toNat sw_n false)
    (hmw : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_w ⋆ R) mw)
    (hCont : ∀ {vs1 : ArrVals} {nv1 nc1 : BitVec 32} {lim1 : Bool} {m1 : Mem 64},
      layerEnd.toNat ≤ nv1.toNat →
      DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.watch_stk
        lit.toNat (pw.toNat + 1) (pWEnd.toNat - (pw.toNat + 1)) →
      pw.toNat + 1 ≤ pWEnd.toNat →
      ConeBase F0 F_cur h0 vs0 h vs1 cv qi_l nv1.toNat sw_n lim1 →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs1 ⋆ R) m1 →
      wp Γ Q X (k_cont nv1 nc1 lim1) m1)
    (hAdd2 : ∀ {vs1 : ArrVals} {nv1 nc1 : BitVec 32} {lim1 : Bool} {m1 : Mem 64},
      layerEnd.toNat ≤ nv1.toNat →
      DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.watch_stk
        lit.toNat (pw.toNat + 1) (pWEnd.toNat - (pw.toNat + 1)) →
      pw.toNat + 1 ≤ pWEnd.toNat →
      ConeBase F0 F_cur h0 vs0 h vs1 cv qi_l nv1.toNat sw_n lim1 →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs1 ⋆ R) m1 →
      wp Γ Q X (k_add2 nv1 nc1 lim1) m1)
    (hBrk : wp Γ Q X (k_brk nv_w nc_w) mw) :
    wp Γ Q X (coneBinWatchBodyExpr pH pVals pFl pRepr pTmk pTmp pWs pKimp pK w0 p1
      aPol aLit aCv aCurTmk aMvAlloc aMvC aLayerStart nv_w nc_w lim_w k_cont k_add2 k_brk) mw := by
  let L := kittenLayoutOfCap h0.scratch_cap.toNat
  have hL : L.Valid := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hh := hb_w.hcone.hhdr; have hptrs := hh.ptrs
  subst hlim_f
  rw [hpH, hpVals, hpFl, hpRepr, hpTmk, hpTmp, hpWs, hp1_eq]
  rw [← hptrs.1, ← hptrs.2.1, ← hptrs.2.2.2.2.1, ← hptrs.2.2.2.2.2.2.2.2.2.1,
    ← hptrs.2.2.1, ← hptrs.2.2.2.2.2.2.2.2.1]
  unfold coneBinWatchBodyExpr
  have hlen_w := hb_w.hlen; have hro_w := hb_w.hro; have hcone_w := hb_w.hcone
  have hdense := hcone_w.hdense
  have hvl_eq : vs_w.values = vs0.values := hro_w.1
  obtain ⟨_, hot_lt, hbin_ent, hbin_slice⟩ :=
    denseSlice_step_bin hslice (Nat.sub_pos_of_lt hp_lt) hw0_s hw0_bin
  let ot := w0 &&& 2147483647#32; let ov := ot >>> (1 : Nat)
  have hot_eq : w0.toNat % 2 ^ 31 = ot.toNat := by
    dsimp only [ot]; rw [BitVec.toNat_and, show (2147483647#32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hov_eq : w0.toNat % 2 ^ 31 / 2 = ov.toNat := by
    dsimp only [ov]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hot_eq]
  have hslice1 : DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena
      vs0.watch_stk lit.toNat (pw.toNat + 1) (pWEnd.toNat - (pw.toNat + 1)) := by
    simpa only [show pWEnd.toNat - pw.toNat - 1 = pWEnd.toNat - (pw.toNat + 1) by omega]
      using hbin_slice
  have hcv_lt : cv.toNat < h0.cur_vars.toNat := by
    have h1 := (hcone_w.fwd qi_l.toNat (Nat.lt_of_lt_of_le hqi_le hle_nv)).1
    rwa [hb_w.hwk] at h1
  have hpol_lt : pol.toNat < 2 := by rcases hpol with rfl | rfl <;> decide
  have hcv_le := hb.dense.cur_vars_le; have hmv_lt := hb.dense.max_vars_lt
  unfold dimacsBound at hmv_lt
  have hlit_to : lit.toNat = 2 * cv.toNat + pol.toNat := by
    rw [hlit_def]; simpa only [show (1#32 : BitVec 32) = 1 from rfl] using
      cone_bv32_shl1_or_pol cv pol (by omega) hpol_lt
  have hent_bin : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [2 * cv.toNat + pol.toNat, ot.toNat]) := by rwa [hlit_to] at hbin_ent
  have hov_lt_cv : ov.toNat < h0.cur_vars.toNat := by
    dsimp only [ov, ot]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul hot_lt
  have hfl_len := cone_len_fl hlen_w; have hvl_len := cone_len_vals hlen_w
  have htm_len := cone_len_tmk hlen_w; have hrep_len := cone_len_repr hlen_w
  have hov_fl : ov.toNat < vs_w.flags.length := by rw [hfl_len]; omega
  have hot_vl : ot.toNat < vs_w.values.length := by rw [hvl_len]; omega
  have hov_tm : ov.toNat < vs_w.tarjan_mark.length := by rw [htm_len]; omega
  have hov_31 : ov.toNat < 2 ^ 31 := by omega
  have hov_sh1 : (ov <<< 1#32).toNat = 2 * ov.toNat := by
    change (ov <<< (1 : Nat)).toNat = 2 * ov.toNat
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]; omega
  have hov_rep : (ov <<< 1#32).toNat < vs_w.repr.length := by rw [hov_sh1, hrep_len]; omega
  have hfl_fl64 : (BitVec.setWidth 64 ov).toNat < vs_w.flags.length := by
    rw [bv_c0_zext32_64]; exact hov_fl
  have hrep_64 : (BitVec.setWidth 64 (ov <<< 1#32)).toNat < vs_w.repr.length := by
    rw [bv_c0_zext32_64]; exact hov_rep
  have hot_vl64 : (BitVec.setWidth 64 ot).toNat < vs_w.values.length := by
    rw [bv_c0_zext32_64]; exact hot_vl
  have hct : curTmk = qi_l := by rw [hcurTmk_w, hb_w.htmk]; bv_omega
  have hmap_cv : (vs_w.work_stk1[curTmk.toNat]?.getD 0#32).toNat = cv.toNat := by
    rw [hct]; exact hb_w.hwk
  have hmap_lt : curTmk.toNat < nv_w.toNat := by rw [hct]; exact Nat.lt_of_lt_of_le hqi_le hle_nv
  rw [cone_arrSet_unfold] at hmw
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hge : h.cur_vars.toNat ≤ ov.toNat % 2 ^ 64 := ‹_›
        rw [hh.cur_vars, Nat.mod_eq_of_lt (Nat.lt_trans ov.isLt (by decide))] at hge; omega
    · ftactic =>
        exact hCont hle_nv hslice1 (by omega) hb_w (by rw [cone_arrSet_unfold]; exact hmw)
    · ftactic =>
        exact hCont hle_nv hslice1 (by omega) hb_w (by rw [cone_arrSet_unfold]; exact hmw)
    · ftactic =>
        exact hCont hle_nv hslice1 (by omega) hb_w (by rw [cone_arrSet_unfold]; exact hmw)
    · ftactic =>
        have hov_eq_cv : ov = cv := by rw [← hacv]; exact ‹_›
        have hmw0 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_w ⋆ R) mw := by
          rw [cone_arrSet_unfold]; exact hmw
        clear hmw
        refine wp_join_group (ts := [i32, .bool])
          (fun (nc', lim', ()) mJ => ∃ vsJ : ArrVals,
            ConeBase F0 F_cur h0 vs0 h vsJ cv qi_l nv_w.toNat sw_n lim' ∧
            (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vsJ ⋆ R) mJ) ?_ ?_
        · rintro _ ⟨nc', lim', ⟨⟩⟩ mJ ⟨vsJ, hbJ, hmJ⟩
          exact hCont hle_nv hslice1 (by omega) hbJ hmJ
        · intro Jb hJb
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hent_u : (cnfOfClauses F_cur).EntailsClause
                    (cnfClause [2 * cv.toNat + pol.toNat]) := by
                  have heql : ot = lit := by rw [← hlit]; exact ‹_›
                  rw [heql, hlit_to] at hent_bin; exact cone_entails_singleton_of_dup hent_bin
                rw [hptrs.2.2.1]
                refine cone_bin_unit_call_wp hAddImp hb hmin hpK hact hap rfl rfl
                  hb_w rfl hpol hmap_lt hmap_cv hent_u hmw0 ?_
                intro nc' lim' vs' m' hb' hm'
                exact hJb (nc', lim', ()) m' ⟨vs', hb', hm'⟩
            · ftactic => exact ⟨vs_w, hb_w, hmw0⟩
    · ftactic =>
        have hmw0 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_w ⋆ R) mw := by
          rw [cone_arrSet_unfold]; exact hmw
        clear hmw
        have hs_slt : (BitVec.signExtend 32 (vs_w.values[ot.toNat]?.getD 0#8)).slt 0#32 = true := by
          rw [List.getElem?_eq_getElem hot_vl, Option.getD_some]
          have hot_vl31 : w0.toNat % 2 ^ 31 < vs_w.values.length := by rw [hot_eq]; exact hot_vl
          have hc' : (BitVec.signExtend 32 (vs_w.values[w0.toNat % 2 ^ 31]'hot_vl31)).slt
              0#32 = true := ‹_›
          rwa [cone_getElem_congr hot_eq hot_vl31 hot_vl] at hc'
        have hot_lt_h : ot.toNat < 2 * h.cur_vars.toNat := by rw [hh.cur_vars]; exact hot_lt
        have h255 : vs_w.values[ot.toNat]?.getD 0#8 = 255#8 :=
          cone_vals_slt_neg (hdense.witness.vals_domain ot.toNat hot_lt_h) hs_slt
        have hent_u : (cnfOfClauses F_cur).EntailsClause
            (cnfClause [2 * cv.toNat + pol.toNat]) :=
          cone_entails_fst_of_snd_false (hdense.witness.toLevel0 hdense.cur_level_zero)
            hot_lt_h h255 hent_bin
        rw [hptrs.2.2.1]
        refine cone_bin_unit_call_wp hAddImp hb hmin hpK hact hap rfl rfl
          hb_w rfl hpol hmap_lt hmap_cv hent_u hmw0 ?_
        intro nc' lim' vs' m' hb' hm'
        exact hCont hle_nv hslice1 (by omega) hb' hm'
    · ftactic =>
        have hov_ne_cv : ov ≠ cv := by
          have hne : ¬ (w0 &&& 2147483647#32) >>> 1 = aCv.val := ‹_›
          rw [hacv] at hne; exact hne
        have hmw0 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_w ⋆ R) mw := by
          rw [cone_arrSet_unfold]; exact hmw
        exact cone_bin_watch_add2_wp hAddImp hb hmin hpKimp hpK hap hact hamva rfl hpol
          hov_lt_cv hov_ne_cv hcv_lt hent_bin hqi_le hle_nv hcurTmk_w hb_w hmw0
          (hCont hle_nv hslice1 (by omega) hb_w hmw0)
          (fun hle1 hb1 hm1 => hAdd2 hle1 hslice1 (by omega) hb1 hm1) hBrk

/-! ## 6. Right-Sized `mv_alloc` Sizing Sub-Expression & WP Proof (`cone_mvAlloc_wp`) -/

@[expose] public noncomputable def coneMvAllocExpr (hp : Val i64) (mv vlim : Val i32)
    (k : Val i32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  let c32 (op : CmpOp) (a b : Arg Val i32) := Op.mk (.cmp op i32 .bool rfl) (a, b, ())
  .let_ (Op.mk (.add i64) (.var hp, .imm 776, ())) fun pcv0 =>
  .load i64 (.var pcv0.1) fun ld_cv =>
  .group (sig := [[i32]]) (fun _J => .cons (fun v_cv =>
    .let_ (Op.mk (.add i32) (.var vlim, .imm 64, ())) fun v_vl64 =>
    .group (sig := [[i32]]) (fun _J => .cons (fun v_cc =>
      .group (sig := [[i32]]) (fun Jw => .cons (fun pm =>
        .group (sig := [[]]) (fun _J => .cons (fun _ =>
          .group (sig := [[i32]]) (fun _J => .cons (fun v_ma => k v_ma.1) .nil) fun Jcl =>
          .let_ (c32 .ugt (.var pm.1) (.var mv)) fun pg =>
          .jnz (.var pg.1) (.jump Jcl.1 (.var mv, ())) (.jump Jcl.1 (.var pm.1, ()))) .nil)
          fun Jex =>
        .let_ (c32 .ult (.var pm.1) (.var v_cc.1)) fun pc1 =>
        .jnz (.var pc1.1)
          (.let_ (c32 .ult (.var pm.1) (.var mv)) fun pc2 =>
           .jnz (.var pc2.1)
             (.let_ (Op.mk (.shl i32) (.var pm.1, .imm 1, ())) fun sh =>
              .jump Jw.1 (.var sh.1, ()))
             (.jump Jex.1 ()))
          (.jump Jex.1 ())) .nil) fun Jw =>
      .jump Jw.1 (.imm 256, ())) .nil) fun Jcc =>
    .let_ (c32 .ult (.var v_vl64.1) (.var v_cv.1)) fun pcc =>
    .jnz (.var pcc.1) (.jump Jcc.1 (.var v_vl64.1, ())) (.jump Jcc.1 (.var v_cv.1, ()))) .nil)
    fun Jcv =>
  .let_ (Op.mk (.zext 32 64) (.var mv, ())) fun mv64 =>
  .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var ld_cv, .var mv64.1, ())) fun pcv =>
  .jnz (.var pcv.1)
    (.let_ (Op.mk (.trunc 64 32) (.var ld_cv, ())) fun cv32 => .jump Jcv.1 (.var cv32.1, ()))
    (.jump Jcv.1 (.var mv, ()))

public theorem cone_mvAlloc_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h : FullHdr} {hp : BitVec 64} {vs0 : ArrVals} {R_rem : Mem 64 → Prop} {m_gu : Mem 64}
    {comp : BitVec 32} {k : Val i32 → Expr Val Cont [i64]}
    (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hL : (kittenLayoutOfCap h.scratch_cap.toNat).Valid)
    (hcomp_eq : comp.toNat = min (vs0.glue_used[swpGuCompleted]?.getD 0#32).toNat 5)
    (hm_gu : (Eq (h.toBytes.At hp) ⋆ R_rem) m_gu)
    (hCont : ∀ mvAlloc : BitVec 32, mvAlloc.toNat = sweepConeMvAlloc h vs0 →
      wp Γ Q X (k mvAlloc) m_gu) :
    let mv := (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32
    let vlim := (256 : BitVec 32) <<< (comp.toNat % 32)
    wp Γ Q X (coneMvAllocExpr hp mv vlim k) m_gu := by
  intro mv vlim
  have hmv_bounds := kittenMaxVars_bounds hmin
  have hmv_nat : (kittenLayoutOfCap h.scratch_cap.toNat).mv32.toNat =
      kittenMaxVars h.scratch_cap.toNat := kittenLayout_mv32_toNat hL
  have hmv_eq : mv = (kittenLayoutOfCap h.scratch_cap.toNat).mv32 := sim_mv32_eq hmin
  have hmv_val : mv.toNat = kittenMaxVars h.scratch_cap.toNat := by rw [hmv_eq, hmv_nat]
  have hc5 : comp.toNat ≤ 5 := by rw [hcomp_eq]; exact Nat.min_le_right _ _
  have hpow : 2 ^ comp.toNat ≤ 32 := Nat.pow_le_pow_right (by decide) hc5
  have hvlim_eq : vlim.toNat =
      256 * 2 ^ (min (vs0.glue_used[swpGuCompleted]?.getD 0#32).toNat 5) := by
    dsimp only [vlim]
    rw [Nat.mod_eq_of_lt (by omega : comp.toNat < 32), BitVec.toNat_shiftLeft,
      show (256 : BitVec 32).toNat = 256 from rfl, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega), hcomp_eq]
  have hvl64_eq : (vlim + (64 : BitVec 32)).toNat =
      256 * 2 ^ (min (vs0.glue_used[swpGuCompleted]?.getD 0#32).toNat 5) + 64 := by
    rw [BitVec.toNat_add, hvlim_eq, show (64 : BitVec 32).toNat = 64 from rfl,
      Nat.mod_eq_of_lt (by rw [← hcomp_eq]; omega)]
  unfold coneMvAllocExpr
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (ts := [i32])
    (fun (cvc, ()) m5 => cvc.toNat = min h.cur_vars.toNat (kittenMaxVars h.scratch_cap.toNat) ∧
      m5 = m_gu) ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hub := hmv_bounds.2.1
            have hlt : h.cur_vars.toNat < kittenMaxVars h.scratch_cap.toNat := by omega
            exact ⟨by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
              Nat.min_eq_left (by omega)], rfl⟩
        · ftactic =>
            have hub := hmv_bounds.2.1
            have hge : kittenMaxVars h.scratch_cap.toNat ≤ h.cur_vars.toNat := by omega
            exact ⟨by rw [hmv_eq, hmv_nat, Nat.min_eq_right hge], rfl⟩)
  rintro _ ⟨cv_cap, ⟨⟩⟩ m5 ⟨hcvc_eq, hm5⟩; subst m5; sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (ts := [i32])
    (fun (cc, ()) m6 => cc.toNat =
      min (256 * 2 ^ (min (vs0.glue_used[swpGuCompleted]?.getD 0#32).toNat 5) + 64)
        (min h.cur_vars.toNat (kittenMaxVars h.scratch_cap.toNat)) ∧ m6 = m_gu) ?_
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt : (vlim + (64 : BitVec 32)).toNat < cv_cap.toNat := by
              rw [BitVec.toNat_add]; exact hc
            rw [hvl64_eq, hcvc_eq] at hlt
            exact ⟨by rw [hvl64_eq, Nat.min_eq_left (Nat.le_of_lt hlt)], rfl⟩
        · ftactic =>
            have hge : cv_cap.toNat ≤ (vlim + (64 : BitVec 32)).toNat := by
              have hnc : ¬ (vlim + (64 : BitVec 32)).toNat < cv_cap.toNat := by
                rw [BitVec.toNat_add]; exact hc
              omega
            rw [hvl64_eq, hcvc_eq] at hge
            exact ⟨by rw [hcvc_eq, Nat.min_eq_right hge], rfl⟩)
  rintro _ ⟨cone_cap, ⟨⟩⟩ m6 ⟨hcc_eq, hm6⟩; subst m6
  refine wp_while_record_mem (ts := [i32]) (α := BitVec 32) (fun mva => (mva, ()))
    (fun mva => kittenMaxVars h.scratch_cap.toNat - mva.toNat)
    (fun mva mW => 0 < mva.toNat ∧
      sweepConeNextPow2 cone_cap.toNat (kittenMaxVars h.scratch_cap.toNat) mva.toNat =
        sweepConeMvAlloc h vs0 ∧ mW = m_gu) ?_ ?_
  · intro Jw hJw
    exact hJw 256#32 m_gu ⟨by decide, by rw [hcc_eq]; rfl, rfl⟩
  · intro Jw mva mW ⟨hmva_pos, hmva_eq, hmW_eq⟩ ih
    subst mW
    rw [Blocks.get_here]; dsimp only
    refine wp_join0 (fun m7 =>
      (if kittenMaxVars h.scratch_cap.toNat < mva.toNat then kittenMaxVars h.scratch_cap.toNat
        else mva.toNat) = sweepConeMvAlloc h vs0 ∧ m7 = m_gu) ?_ ?_
    · rintro _ m7 ⟨hmva0_eq, hm7⟩; subst m7
      refine wp_join_group (ts := [i32])
        (fun (mva', ()) m8 => mva'.toNat = sweepConeMvAlloc h vs0 ∧ m8 = m_gu) ?_
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hub := hmv_bounds.2.1
                have hgt : kittenMaxVars h.scratch_cap.toNat < mva.toNat := by
                  have h1 : mv.toNat < mva.toNat := by assumption
                  omega
                rw [ite_eq_left hgt] at hmva0_eq
                exact ⟨by rw [hmv_eq, hmv_nat, hmva0_eq], rfl⟩
            · ftactic =>
                have hub := hmv_bounds.2.1
                have hle : ¬ kittenMaxVars h.scratch_cap.toNat < mva.toNat := by
                  have h1 : ¬ mv.toNat < mva.toNat := by assumption
                  omega
                rw [ite_eq_right hle] at hmva0_eq
                exact ⟨hmva0_eq, rfl⟩)
      rintro _ ⟨mvAlloc, ⟨⟩⟩ m8 ⟨hmvAlloc_nat, hm8⟩; subst m8
      exact hCont mvAlloc hmvAlloc_nat
    · intro Jex hJex
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hub := hmv_bounds.2.1
            have hlt2 : mva.toNat < kittenMaxVars h.scratch_cap.toNat := by
              have h1 : mva.toNat < mv.toNat := by assumption
              omega
            have hsh : (mva <<< (1 : Nat)).toNat = mva.toNat * 2 := by
              rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
                Nat.mod_eq_of_lt (by omega)]
            rw [hsh]; omega
        · ftactic =>
            have hub := hmv_bounds.2.1
            have hlt1 : mva.toNat < cone_cap.toNat := by assumption
            have hlt2 : mva.toNat < kittenMaxVars h.scratch_cap.toNat := by
              have h1 : mva.toNat < mv.toNat := by assumption
              omega
            have hsh : (mva <<< (1 : Nat)).toNat = mva.toNat * 2 := by
              rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
                Nat.mod_eq_of_lt (by omega)]
            have hunf : sweepConeNextPow2 cone_cap.toNat (kittenMaxVars h.scratch_cap.toNat)
                (mva.toNat * 2) = sweepConeMvAlloc h vs0 := by
              rw [← hmva_eq]; symm
              exact sweepConeNextPow2_step _ _ _ ⟨hmva_pos, hlt1, hlt2⟩
            rw [hsh]
            exact ⟨by omega, hunf, rfl⟩
        · ftactic =>
            have hge1 : ¬ mva.toNat < cone_cap.toNat := by assumption
            have hunf : (if kittenMaxVars h.scratch_cap.toNat < mva.toNat then
                kittenMaxVars h.scratch_cap.toNat else mva.toNat) = sweepConeMvAlloc h vs0 := by
              rw [← hmva_eq]; symm
              exact sweepConeNextPow2_stop _ _ _ (fun h => hge1 h.2.1)
            exact ⟨hunf, rfl⟩

public theorem cone_occ_hdr_ok {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs : ArrVals} {cr sz : BitVec 32} (hbd : cr.toNat < vs.arena.length)
    (hb : SweepHdrBounds h0) (hh : ConeHdrState h0 h) (hlen : ArrLensOk h0 sweepConeArrs vs)
    (hw : SweepDenseInvW F0 F_cur h vs)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs.arena h0.arena_len.toNat)
    (hsz_eq : sz.toNat = arenaClauseSize vs.arena cr.toNat)
    (hgr0 : vs.arena[cr.toNat]'hbd &&& ((0x00080000#32 ||| 0x00400000#32) ||| 0x04000000#32) =
      0#32) :
    arenaClauseGarb vs.arena cr.toNat = false ∧ cr.toNat + 3 + sz.toNat ≤ vs.arena.length ∧
    sz.toNat ≤ h0.cur_vars.toNat ∧ cr.toNat + 3 + sz.toNat ≤ h0.arena_len.toNat := by
  have hal_eq := hh.arena_len; have hcv_eq := hh.cur_vars
  have ha0 : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat vs.arena := by
    rw [← hcv_eq, ← hal_eq]; exact hw.witness.arena
  have hwf := ha0.refs_wf cr.toNat hcr_ref; have hal_le := cone_len_ar hlen
  have hlen_al : cr.toNat + 3 + sz.toNat ≤ h0.arena_len.toNat := by
    rw [hsz_eq]; have := hwf.2.2.1; have := hwf.2.2.2.1; omega
  have hlen_ar : cr.toNat + 3 + sz.toNat ≤ vs.arena.length := by
    have := hb.dense.arena_len_le; omega
  have hhdr_at : arenaHdr vs.arena cr.toNat = vs.arena[cr.toNat]'hbd := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hbd, Option.getD_some]
  have hng : arenaClauseGarb vs.arena cr.toNat = false := by
    unfold arenaClauseGarb; rw [hhdr_at]
    have hbit : vs.arena[cr.toNat]'hbd &&& 0x00080000#32 = 0#32 := by
      have h1 : (vs.arena[cr.toNat]'hbd &&&
          ((0x00080000#32 ||| 0x00400000#32) ||| 0x04000000#32)) &&& 0x00080000#32 = 0#32 := by
        rw [hgr0]; rfl
      rw [BitVec.and_assoc] at h1; exact h1
    simp [hbit]
  have hnd_cl := (hal_eq ▸ hw.arena_nodup) cr.toNat hcr_ref hng
  have hlits_eq : arenaClauseLits vs.arena cr.toNat =
      (List.range sz.toNat).map fun i => (vs.arena[cr.toNat + 3 + i]?.getD 0#32).toNat := by
    rw [arenaClauseLits, ← hsz_eq]; apply List.ext_getElem
    · simp [List.length_take, List.length_drop]; omega
    · intro i _ h2; have hi : i < sz.toNat := by simpa using h2
      have hbi : cr.toNat + 3 + i < vs.arena.length := by omega
      simp [List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem hbi]
  have hf_lt : ∀ i < sz.toNat,
      (vs.arena[cr.toNat + 3 + i]?.getD 0#32).toNat / 2 < h0.cur_vars.toNat := fun i hi => by
    have hm := ha0.lits_lt cr.toNat hcr_ref hng _
      (by rw [hlits_eq]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩); omega
  have hnd_vars : ((List.range sz.toNat).map fun i =>
      (vs.arena[cr.toNat + 3 + i]?.getD 0#32).toNat / 2).Nodup := by
    rw [hlits_eq, List.map_map] at hnd_cl; simpa only [Function.comp_def] using hnd_cl
  have hsz_le_cv : sz.toNat ≤ h0.cur_vars.toNat := by
    simpa using cone_nodup_subset_length (n := h0.cur_vars.toNat) hnd_vars fun v hv => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv; exact hf_lt i (by simpa using hi)
  exact ⟨hng, hlen_ar, hsz_le_cv, hlen_al⟩

public theorem cone_occ_clause_entails_filtered {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {cr : BitVec 32} {ws tmp : List (BitVec 32)} {cnt : Nat}
    (hh : ConeHdrState h0 h) (hw : SweepDenseInvW F0 F_cur h vs)
    (hvl : vs.values = vs0.values)
    (hcr : cr.toNat ∈ arenaClauseRefs vs.arena h0.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cr.toNat = false)
    (hcov : ∀ l ∈ arenaClauseLits vs.arena cr.toNat,
      vs0.values[l]?.getD 0#8 = 255#8 ∨ l ∈ (tmp.take cnt).map (coneLift ws ·.toNat)) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause ((tmp.take cnt).map (coneLift ws ·.toNat))) := by
  have hcr' : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
    rw [hh.arena_len]; exact hcr
  rw [CNF.entails_clause_def]; intro α hα; have hent := hw.witness.arena.entails cr.toNat hcr' hng
  rw [CNF.entails_clause_def] at hent; have hcl := (clauseEvalVal_iff α _).mpr (hent α hα)
  rw [← clauseEvalVal_iff]; simp only [clauseEvalVal, List.any_eq_true] at hcl ⊢
  obtain ⟨l, hl_mem, hl_sat⟩ := hcl; rcases hcov l hl_mem with hf | hl_in
  · have hfent := dense_vals_false_entails (hw.witness.toLevel0 hw.cur_level_zero)
      (hw.witness.arena.lits_lt cr.toNat hcr' hng l hl_mem) (hvl.symm ▸ hf)
    have hnsat := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hfent α hα)
    simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false,
      show l ^^^ 1 = litNeg l from rfl, evalLitVal_litNeg] at hnsat
    cases hs : evalLitVal α l <;> simp_all
  · exact ⟨l, hl_in, hl_sat⟩

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
