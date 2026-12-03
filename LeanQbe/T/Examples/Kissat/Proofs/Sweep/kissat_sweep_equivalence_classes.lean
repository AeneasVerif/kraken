/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_equivalence_classes
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_build_partition_table
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_extract_partition_table
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_refine_signatures
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_refine_partition
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_solve
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_rearm
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_flip_literal
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_live_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.DriverHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-! # FrameCalc WP Proof for `kissat_sweep_equivalence_classes` -/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat LeanQbe.T LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep LeanQbe.T.Examples.Kissat.Src.Sweep LeanQbe.T.FC
open scoped LeanQbe.T.FC

private structure ClsEnv (Γ : Env) (Q : Post [i64]) (X : XPost) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (h₀ : FullHdr) (hp tlim : BitVec 64) (nv : BitVec 32)
    (vs₀ : ArrVals) (R : Mem 64 → Prop) : Prop where
  hQ : ClassesPost F0 F_cur h₀ hp nv vs₀ R Q
  hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralSpec
  hSig : Γ.Has "kissat_sweep_refine_signatures" sweepRefineSigSpec
  hRefPart : Γ.Has "kissat_sweep_refine_partition" sweepRefinePartSpec
  hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec
  hAddLive : Γ.Has "kitten_add_live_clause" kittenAddLiveClauseSpec
  hRearm : Γ.Has "kissat_sweep_rearm" sweepRearmSpec
private structure ClsCont {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h₀ : FullHdr} {hp : BitVec 64} {nv : BitVec 32} {vs₀ : ArrVals}
    {R : Mem 64 → Prop} (rbit neq ncls a c : BitVec 32) (h_sb : BitVec 64)
    (k_ref k_nxt : BitVec 32 → BitVec 32 → Expr Val Cont [i64])
    (k_unl : BitVec 32 → Expr Val Cont [i64]) : Prop where
  hk_ref : ∀ {h' : FullHdr} vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' rbit neq →
    ncls.toNat ≤ h'.max_vars.toNat → SweepPartitionOk nv.toNat ncls.toNat vs'.scratch_buf
      vs'.shrink_stk → (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
    wp Γ Q X (k_ref ncls rbit) m'
  hk_unl : ∀ {h' : FullHdr} vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' rbit neq →
    ncls.toNat ≤ h'.max_vars.toNat → SweepPartitionOk nv.toNat ncls.toNat vs'.scratch_buf
      vs'.shrink_stk → h'.scratch_buf = h_sb →
    vs'.scratch_buf[swpPhtNext + a.toNat]?.getD 0xFFFFFFFF#32 = c →
    (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' → wp Γ Q X (k_unl ncls) m'
  hk_nxt : ∀ (nc' eq' : BitVec 32) h' vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' rbit
      eq' → nc'.toNat ≤ h'.max_vars.toNat → SweepPartitionOk nv.toNat nc'.toNat vs'.scratch_buf
      vs'.shrink_stk → (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
    wp Γ Q X (k_nxt nc' eq') m'
private theorem classes_build_pht_wp {Γ rs Q X F0 F_cur h₀ h hp smask nv rbit neq vs₀ vs R m}
    (hBuild : Γ.Has "kissat_sweep_build_partition_table" sweepBuildPhtSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m) (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit neq →
      SweepPhtOk nv.toNat vs'.scratch_buf →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i32, i64]) (bs := []) "kissat_sweep_build_partition_table"
      (Arg.var hp, Arg.var nv, Arg.var smask, ()) k) m := by
  have hL_scr := sweep_layout_scrLen hu.cone.scr_ge; have hcv_le := hu.bounds.dense.cur_vars_le
  have hnv_2mv : nv.toNat ≤ 2 * h.max_vars.toNat := by have := hu.cone.nv_le_cv; omega
  rw [ArrSet.carve sweepBuildPhtArrs sweepBuildPhtArrs_sub_sweepClasses sweepClassesArrs_nodup
    sweepBuildPhtArrs_nodup] at hm; c0_hcall hBuild
  refine ⟨h, vs, _, hu.bounds.dense.max_vars_lt, hu.bounds.scratch_cap_lt, hcv_le,
    arrLensOk_subset sweepBuildPhtArrs_sub_sweepClasses hu.lens,
    Nat.lt_of_lt_of_le (by decide) (sweep_maxV_bounds hu.cone.scr_ge).1,
    hu.cone.nv_le_maxV, hnv_2mv, hu.cone.cone_lt, by framecalc,
    fun scr' m' hlen' hpre' hpht' hm' => ?_⟩
  let vs_sub := { vs with scratch_buf := scr' }
  obtain ⟨hm_m', h_in, _⟩ := arrSet_merge_call sweepBuildPhtArrs_sub_sweepClasses
    sweepClassesArrs_nodup sweepBuildPhtArrs_nodup (rfl : h.CfgEq h) (vs_sub := vs_sub)
    (R := R) (m := m') (by framecalc)
  have hks' := kittenStateOfScratch_congr ((hu.lens .scratch_buf (by decide)).trans hL_scr.symm)
    (hlen'.trans hL_scr.symm) fun i hi hkb => hpre' i (hL_scr ▸ hi) (Or.inr (by
      dsimp only [KittenLayout.phtMerged, KittenLayout.k6Base] at hkb ⊢; omega))
  refine hk _ m' (classesInv_upd_meta (vs_sub := vs_sub) hu sweepBuildPhtArrs_sub_sweepClasses
    (fun a ha => by cases a <;> first | exact hlen' |
      exact hu.lens _ (sweepBuildPhtArrs_sub_sweepClasses ha))
    (fun a _ => by cases a <;> first | exact Or.inl (by decide) | exact Or.inr rfl)
    (by simp only [show ArrayFieldTag.scratch_buf ∈ sweepBuildPhtArrs by decide, ↓reduceIte]
        exact hks')
    (by simp [vs_sub, hu.eqb_ok]) hu.rbit_le)
    (by rw [show (ArrVals.ofFn fun a => if a ∈ sweepBuildPhtArrs then vs_sub a else
      vs a).scratch_buf = scr' from h_in .scratch_buf (by decide)]; exact hpht') hm_m'

private theorem classes_extract_pht_wp {Γ rs Q X F0 F_cur h₀ h hp smask nv rbit neq vs₀ vs R m}
    (hExt : Γ.Has "kissat_sweep_extract_partition_table" sweepExtractPhtSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hpht : SweepPhtOk nv.toNat vs.scratch_buf)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (k : Tup Val [i32] → Expr Val Cont rs)
    (hk : ∀ ncls vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit neq →
      ncls.toNat ≤ h.max_vars.toNat → SweepPartitionOk nv.toNat ncls.toNat vs'.scratch_buf
        vs'.shrink_stk → (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      wp Γ Q X (k (ncls, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i64]) (bs := [i32]) "kissat_sweep_extract_partition_table"
      (Arg.var hp, Arg.var nv, Arg.var smask, ()) k) m := by
  have hL_scr := sweep_layout_scrLen hu.cone.scr_ge; have hcv_le := hu.bounds.dense.cur_vars_le
  have hnv_mv : nv.toNat ≤ h.max_vars.toNat := by have := hu.cone.nv_le_cv; omega
  rw [ArrSet.carve sweepExtractPhtArrs sweepExtractPhtArrs_sub_sweepClasses sweepClassesArrs_nodup
    sweepExtractPhtArrs_nodup] at hm; c0_hcall hExt
  refine ⟨h, vs, _, hu.bounds.dense.max_vars_lt, hu.bounds.scratch_cap_lt, hcv_le,
    arrLensOk_subset sweepExtractPhtArrs_sub_sweepClasses hu.lens, hu.cone.nv_le_maxV, hnv_mv,
    hu.cone.cone_lt, hpht, by framecalc, fun ncls scr' sstk' mclr' m' hlen_s hlen_st hlen_mc
      hpre' hncls hpart hm' => ?_⟩
  let vs_sub := { vs with scratch_buf := scr', shrink_stk := sstk', min_clr := mclr' }
  obtain ⟨hm_m', h_in, _⟩ := arrSet_merge_call sweepExtractPhtArrs_sub_sweepClasses
    sweepClassesArrs_nodup sweepExtractPhtArrs_nodup (rfl : h.CfgEq h) (vs_sub := vs_sub)
    (R := R) (m := m') (by framecalc)
  have hks' := kittenStateOfScratch_congr ((hu.lens .scratch_buf (by decide)).trans hL_scr.symm)
    (hlen_s.trans hL_scr.symm) fun i hi hkb => hpre' i (hL_scr ▸ hi) (Or.inr (by
      dsimp only [KittenLayout.phtMerged, KittenLayout.k6Base] at hkb ⊢; omega))
  refine hk ncls _ m' (classesInv_upd_meta (vs_sub := vs_sub) hu
    sweepExtractPhtArrs_sub_sweepClasses
    (fun a ha => by cases a <;> first | exact hlen_mc | exact hlen_st | exact hlen_s |
      exact hu.lens _ (sweepExtractPhtArrs_sub_sweepClasses ha))
    (fun a _ => by cases a <;> first | exact Or.inl (by decide) | exact Or.inr rfl)
    (by simp only [show ArrayFieldTag.scratch_buf ∈ sweepExtractPhtArrs by decide, ↓reduceIte]
        exact hks') (by simp [vs_sub, hu.eqb_ok]) hu.rbit_le) hncls
    (by rw [show (ArrVals.ofFn fun a => if a ∈ sweepExtractPhtArrs then vs_sub a else
        vs a).scratch_buf = scr' from h_in .scratch_buf (by decide), show (ArrVals.ofFn fun a =>
        if a ∈ sweepExtractPhtArrs then vs_sub a else vs a).shrink_stk = sstk' from
        h_in .shrink_stk (by decide)]; exact hpart) hm_m'

private theorem classes_refine_sig_wp {Γ rs Q X F0 F_cur h₀ h hp nv rbit neq vs₀ vs R m}
    (hSig : Γ.Has "kissat_sweep_refine_signatures" sweepRefineSigSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq) (hr : rbit.toNat < 64)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m) (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' (rbit + 1#32) neq →
      vs'.scratch_buf = vs.scratch_buf → vs'.shrink_stk = vs.shrink_stk →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := []) "kissat_sweep_refine_signatures"
      (Arg.var hp, Arg.var nv, Arg.var rbit, ()) k) m := by
  have hcv_le := hu.bounds.dense.cur_vars_le
  have hnv_2mv : nv.toNat ≤ 2 * h.max_vars.toNat := by have := hu.cone.nv_le_cv; omega
  rw [ArrSet.carve sweepSimArrs sweepSimArrs_sub_sweepClasses sweepClassesArrs_nodup
    sweepSimArrs_nodup] at hm; c0_hcall hSig
  refine ⟨h, vs, _, hu.bounds.dense.max_vars_lt, hu.bounds.scratch_cap_lt, hcv_le,
    arrLensOk_subset sweepSimArrs_sub_sweepClasses hu.lens, hu.cone.inv.heff,
    (classes_nv_le_kmv hu.cone).1, hnv_2mv, hu.cone.cone_lt, by framecalc,
    fun sig' m' hsig' hm' => ?_⟩
  let vs_sub := { vs with sim_sig := sig' }
  obtain ⟨hm_m', h_in, h_out⟩ := arrSet_merge_call sweepSimArrs_sub_sweepClasses
    sweepClassesArrs_nodup sweepSimArrs_nodup (rfl : h.CfgEq h) (vs_sub := vs_sub)
    (R := R) (m := m') (by framecalc)
  have hu' := classesInv_upd_meta (rbit' := rbit + 1#32) (vs_sub := vs_sub) hu
    sweepSimArrs_sub_sweepClasses
    (fun a ha => by cases a <;> first | exact hsig' |
      exact hu.lens _ (sweepSimArrs_sub_sweepClasses ha))
    (fun a _ => by cases a <;> first | exact Or.inl (by decide) | exact Or.inr rfl)
    (by simp [vs_sub]) (by simp [vs_sub, hu.eqb_ok]) (by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega)
  exact hk _ m' hu' (h_in .scratch_buf (by decide)) (h_out .shrink_stk (by decide)) hm_m'

private theorem classes_refine_part_wp {Γ rs Q X F0 F_cur h₀ h hp nv ncls rbit neq vs₀ vs R m}
    (hRefPart : Γ.Has "kissat_sweep_refine_partition" sweepRefinePartSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hncls : ncls.toNat ≤ h.max_vars.toNat)
    (hpart : SweepPartitionOk nv.toNat ncls.toNat vs.scratch_buf vs.shrink_stk)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (k : Tup Val [i32] → Expr Val Cont rs)
    (hk : ∀ new_n vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit neq →
      new_n.toNat ≤ h.max_vars.toNat → SweepPartitionOk nv.toNat new_n.toNat vs'.scratch_buf
        vs'.shrink_stk → (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      wp Γ Q X (k (new_n, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [i32]) "kissat_sweep_refine_partition"
      (Arg.var hp, Arg.var nv, Arg.var ncls, ()) k) m := by
  have hL_scr := sweep_layout_scrLen hu.cone.scr_ge; have hcv_le := hu.bounds.dense.cur_vars_le
  have hnv_m : nv.toNat ≤ h.max_vars.toNat := by have := hu.cone.nv_le_cv; omega
  rw [ArrSet.carve sweepRefinePartArrs sweepRefinePartArrs_sub_sweepClasses sweepClassesArrs_nodup
    sweepRefinePartArrs_nodup] at hm; c0_hcall hRefPart
  refine ⟨h, vs, _, hu.bounds.dense.max_vars_lt, hu.bounds.scratch_cap_lt, hcv_le,
    arrLensOk_subset sweepRefinePartArrs_sub_sweepClasses hu.lens, hu.cone.inv.heff,
    (classes_nv_le_kmv hu.cone).1, hnv_m, hncls, hu.cone.cone_lt, hpart, by framecalc,
    fun new_n scr' sstk' wsrt' m' hlen_s hlen_st hlen_ws hpre' hnn hpart' hm' => ?_⟩
  let vs_sub := { vs with scratch_buf := scr', shrink_stk := sstk', wsort := wsrt' }
  obtain ⟨hm_m', h_in, _⟩ := arrSet_merge_call sweepRefinePartArrs_sub_sweepClasses
    sweepClassesArrs_nodup sweepRefinePartArrs_nodup (rfl : h.CfgEq h) (vs_sub := vs_sub)
    (R := R) (m := m') (by framecalc)
  have hks' := kittenStateOfScratch_congr ((hu.lens .scratch_buf (by decide)).trans hL_scr.symm)
    (hlen_s.trans hL_scr.symm) fun i hi hkb => hpre' i (hL_scr ▸ hi) (Or.inr (by
      dsimp only [KittenLayout.phtMerged, KittenLayout.k6Base] at hkb ⊢; omega))
  refine hk new_n _ m' (classesInv_upd_meta (vs_sub := vs_sub) hu
    sweepRefinePartArrs_sub_sweepClasses
    (fun a ha => by cases a <;> first | exact hlen_st | exact hlen_ws | exact hlen_s |
      exact hu.lens _ (sweepRefinePartArrs_sub_sweepClasses ha))
    (fun a _ => by cases a <;> first | exact Or.inl (by decide) | exact Or.inr rfl)
    (by simp only [show ArrayFieldTag.scratch_buf ∈ sweepRefinePartArrs by decide, ↓reduceIte]
        exact hks') (by simp [vs_sub, hu.eqb_ok]) hu.rbit_le) hnn
    (by rw [show (ArrVals.ofFn fun a => if a ∈ sweepRefinePartArrs then vs_sub a else
        vs a).scratch_buf = scr' from h_in .scratch_buf (by decide), show (ArrVals.ofFn fun a =>
        if a ∈ sweepRefinePartArrs then vs_sub a else vs a).shrink_stk = sstk' from
        h_in .shrink_stk (by decide)]; exact hpart') hm_m'

private theorem classes_flip_wp {Γ rs Q X F0 F_cur h₀ h hp nv rbit neq a_lit vs₀ vs R m}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hlit : a_lit.val.toNat < 2 * nv.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (k : Tup Val [.bool] → Expr Val Cont rs)
    (hk : ∀ (ok : Bool) vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit neq →
      (∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base,
        vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
      vs'.shrink_stk = vs.shrink_stk → (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
      (Arg.var hp, a_lit, ()) k) m := by
  have hscr_ge := hu.cone.scr_ge
  have hlen_scr : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hflip_lit : a_lit.val.toNat < 2 * (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat := by
    rw [hu.cone.nv_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have := hu.cone.nv_le_maxV; have := (sweep_maxV_bounds hscr_ge).2.1; omega)]; exact hlit
  rcases hu.khdr with ⟨avail', maxV', hkh'⟩; rw [sweepClasses_carve_scr h vs] at hm; c0_hcall hFlip
  refine ⟨ConeModelSet F_cur vs.work_stk1 nv.toNat, h, avail', maxV', vs.scratch_buf, _,
    ⟨hkh', hlen_scr, hu.cone.inv, hflip_lit⟩, by framecalc, fun ok scr' m' hpost hm' => ?_⟩
  exact hk ok (vs.set .scratch_buf scr') m' (classesInv_scr_meta hu hpost.scr_len hpost.inv
    hpost.nv_eq hpost.tail_eq hpost.neq_eq) hpost.prefix_eq rfl
    (sweepClasses_set_scr_mem rfl rfl (by framecalc))

private theorem classes_solve_wp {Γ rs Q X F0 F_cur h₀ h hp rem nv rbit neq}
    {a0 a1 : BitVec 32} {vs₀ vs R m} (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hprep : let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L vs.scratch_buf
      KittenInv L (ConeModelSet F_cur vs.work_stk1 nv.toNat) ks ∧ ks.nv = nv ∧
      kittenAssumpLits ks = [a0.toNat, a1.toNat] ∧ SweepHwmOk h vs.glue_used vs.scratch_buf)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (d fuel' : BitVec 64) scr' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀
        (h.set_fuel fuel') (vs.set .scratch_buf scr') rbit neq →
      (d = 0#64 ∨ d = 10#64 ∨ d = 20#64) →
      (∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = vs.scratch_buf[i]?) →
      (d = 20#64 → kittenSemEntails (ConeModelSet F_cur vs.work_stk1 nv.toNat)
        [a0.toNat ^^^ 1, a1.toNat ^^^ 1] ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause
          [2 * (vs.work_stk1[(a0.toNat ^^^ 1) / 2]?.getD 0#32).toNat + (a0.toNat ^^^ 1) % 2,
           2 * (vs.work_stk1[(a1.toNat ^^^ 1) / 2]?.getD 0#32).toNat + (a1.toNat ^^^ 1) % 2])) →
      (Eq ((h.set_fuel fuel').At hp) ⋆ ArrSet (h.set_fuel fuel') sweepClassesArrs
        (vs.set .scratch_buf scr') ⋆ R) m' → wp Γ Q X (k (d, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_sweep_solve"
      (Arg.var hp, Arg.var nv, Arg.var rem, ()) k) m := by
  have hlen_scr : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  rw [sweepClasses_carve_scr h vs] at hm; c0_hcall hSolve
  refine ⟨h, vs.scratch_buf, ConeModelSet F_cur vs.work_stk1 nv.toNat, _, hu.bounds.scratch_cap_lt,
    hlen_scr, hprep.1, hprep.2.1, by framecalc,
    fun d fuel' scr' m' hlen' hfl' hpre' hinv' _ hnv' htail _ hass hneq hd_disj huns hm' => ?_⟩
  let h' := h.set_fuel fuel'
  have hnv_32 : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').nv =
      BitVec.ofNat 32 nv.toNat := by
    change (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv = _; rw [hnv']
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nv.isLt])
  have hu' := classesInv_scr_upd hu (rfl : h.CfgEq h')
    (sweepDenseFrame_set_fuel hu.fr.cur_level_zero fuel') rfl rfl rfl rfl hfl'
    (sweepHdrBounds_set_fuel hu.bounds fuel') (sweepKittenHdr_set_fuel hu.khdr fuel') hu.inc hlen'
    hinv' hnv_32 htail.2.1 (hneq.trans hu.neq_eq) (sweepHwmOk_of_tailEq hprep.2.2.2 rfl htail
      (hnv'.trans hprep.2.1.symm))
  have hd_ent : d = 20#64 → _ := fun hd20 => by
    have h1 := huns hd20; rw [hass, hprep.2.2.1] at h1; exact coneModelSet_unsat_bin h1
  exact hk d fuel' scr' m' hu' hd_disj hpre' hd_ent (sweepClasses_set_scr_mem (h := h) (h' := h')
    rfl rfl (by framecalc))

private theorem classes_add_live_wp {Γ rs Q X F0 F_cur h₀ h hp nv rbit neq a b vs₀ vs R m}
    (hAddLive : Γ.Has "kitten_add_live_clause" kittenAddLiveClauseSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (ha : a.toNat < 2 * nv.toNat) (hb : b.toNat < 2 * nv.toNat)
    (hsem : kittenSemEntails (ConeModelSet F_cur vs.work_stk1 nv.toNat) [a.toNat, b.toNat])
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m) (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit neq →
      (∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base,
        vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
      vs'.shrink_stk = vs.shrink_stk → (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := []) "kitten_add_live_clause"
      (Arg.var hp, Arg.var a, Arg.var b, ()) k) m := by
  have hnv_8192 : nv.toNat ≤ 8192 := Nat.le_trans hu.cone.nv_le_maxV (sweep_maxV_bounds
    hu.cone.scr_ge).2.1
  have hnv_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      vs.scratch_buf).nv.toNat = nv.toNat := by
    rw [hu.cone.nv_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen_scr : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  rcases hu.khdr with ⟨avail', maxV', hkh'⟩
  rw [sweepClasses_carve_scr h vs] at hm; c0_hcall hAddLive
  refine ⟨ConeModelSet F_cur vs.work_stk1 nv.toNat, h, avail', maxV', vs.scratch_buf, _, ⟨hkh',
    hlen_scr, hu.cone.inv, by rw [hnv_eq]; exact ha, fun heq => by subst heq; simp at hb; omega,
    fun _ => ⟨by rw [hnv_eq]; exact hb, hsem⟩⟩, by framecalc, fun scr' m' hpost hm' => ?_⟩
  exact hk (vs.set .scratch_buf scr') m' (classesInv_scr_meta hu hpost.scr_len hpost.inv
    hpost.nv_eq hpost.tail_eq hpost.neq_eq) hpost.prefix_eq rfl
    (sweepClasses_set_scr_mem rfl rfl (by framecalc))

private theorem classes_rearm_wp {Γ rs Q X F0 F_cur h₀ h hp nv rbit neq gv vs₀ vs R m}
    (hRearm : Γ.Has "kissat_sweep_rearm" sweepRearmSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m) (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit neq →
      vs'.scratch_buf = vs.scratch_buf → vs'.shrink_stk = vs.shrink_stk →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := []) "kissat_sweep_rearm"
      (Arg.var hp, Arg.var gv, ()) k) m := by
  rw [ArrSet.carve sweepRearmArrs sweepRearmArrs_sub_sweepClasses sweepClassesArrs_nodup
    sweepRearmArrs_nodup] at hm; c0_hcall hRearm
  refine ⟨h, F_cur, vs, _, hu.bounds.dense,
    arrLensOk_subset sweepRearmArrs_sub_sweepClasses hu.lens, hu.arena, hu.watches, by framecalc,
    fun flags' m' hfl' hm' => ?_⟩
  let vs_sub := { vs with flags := flags' }
  obtain ⟨hm_m', _, h_out⟩ := arrSet_merge_call sweepRearmArrs_sub_sweepClasses
    sweepClassesArrs_nodup sweepRearmArrs_nodup (rfl : h.CfgEq h) (vs_sub := vs_sub)
    (R := R) (m := m') (by framecalc)
  exact hk _ m' (classesInv_upd_meta (vs_sub := vs_sub) hu sweepRearmArrs_sub_sweepClasses
    (fun a ha => by cases a <;> first | exact hfl' |
      exact hu.lens _ (sweepRearmArrs_sub_sweepClasses ha))
    (fun a _ => by cases a <;> first | exact Or.inl (by decide) | exact Or.inr rfl)
    (by simp [vs_sub]) (by simp [vs_sub, hu.eqb_ok]) hu.rbit_le)
    (h_out .scratch_buf (by decide)) (h_out .shrink_stk (by decide)) hm_m'

private theorem classes_refine_continue_wp {Γ Q X F0 F_cur h₀ h hp nv ncls rbit neq vs₀ vs R m}
    (hSig : Γ.Has "kissat_sweep_refine_signatures" sweepRefineSigSpec)
    (hRefPart : Γ.Has "kissat_sweep_refine_partition" sweepRefinePartSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hncls : ncls.toNat ≤ h.max_vars.toNat)
    (hpart : SweepPartitionOk nv.toNat ncls.toNat vs.scratch_buf vs.shrink_stk)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (k_nxt : BitVec 32 → BitVec 32 → Expr Val Cont [i64])
    (hk : ∀ (nc' rb' : BitVec 32) vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' rb' neq →
      nc'.toNat ≤ h.max_vars.toNat → SweepPartitionOk nv.toNat nc'.toNat vs'.scratch_buf
        vs'.shrink_stk → (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      wp Γ Q X (k_nxt nc' rb') m') :
    wp Γ Q X (swClsRefineAst k_nxt hp nv ncls rbit) m := by
  let JrInv : (BitVec 32 × ArrVals) → Mem 64 → Prop := fun (rb', vs') m' =>
    ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' rb' neq ∧ SweepPartitionOk nv.toNat ncls.toNat
      vs'.scratch_buf vs'.shrink_stk ∧ (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m'
  refine wp_join_state1 (t := i32) (fun st => st.1) JrInv ?_ ?_
  · intro _Jr ⟨rb', vs'⟩ m' ⟨hu', hpart', hm'⟩; rw [Blocks.get_here]; dsimp only
    exact classes_refine_part_wp hRefPart hu' hncls hpart' hm' _
      fun new_n vs'' m'' hu'' hnn hpart'' hm'' => hk new_n rb' vs'' m'' hu'' hnn hpart'' hm''
  · intro _Jr hJr
    sym =>
      fsteps_nogrp
      · ftactic => refine classes_refine_sig_wp hSig hu (by assumption) hm _ fun vs' m' hu' hscr
          hsstk hm' => by sym => (fsteps_nogrp; ftactic => exact hJr (rbit + 1#32, vs') m' ⟨hu',
            hscr ▸ hsstk ▸ hpart, hm'⟩)
      · ftactic => exact hJr (rbit, vs) m ⟨hu, hpart, hm⟩

private theorem classes_unlink_continue_wp {Γ Q X F0 F_cur h₀ h hp pht_next nv ncls rbit neq a c
    vs₀ vs R m} (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hncls_pos : 0 < ncls.toNat) (hncls : ncls.toNat ≤ h.max_vars.toNat)
    (hpart : SweepPartitionOk nv.toNat ncls.toNat vs.scratch_buf vs.shrink_stk)
    (hpht_ptr : pht_next = h.scratch_buf + 1280#64 * 4#64) (ha : a.toNat < nv.toNat)
    (hc : c.toNat < nv.toNat) (hc_eq : vs.scratch_buf[swpPhtNext + a.toNat]?.getD 0xFFFFFFFF#32 = c)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (k_nxt : BitVec 32 → Expr Val Cont [i64])
    (hk : ∀ (nc' : BitVec 32) vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit neq →
      nc'.toNat ≤ h.max_vars.toNat → SweepPartitionOk nv.toNat nc'.toNat vs'.scratch_buf
        vs'.shrink_stk → (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      wp Γ Q X (k_nxt nc') m') :
    wp Γ Q X (swClsUnlinkAst k_nxt pht_next nv ncls a c) m := by
  subst hpht_ptr; have hscr_ge := hu.cone.scr_ge; have hscr_lt := hu.bounds.scratch_cap_lt
  have hlen_s : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hnv_L : nv.toNat ≤ (kittenLayoutOfCap h.scratch_cap.toNat).maxV := hu.cone.nv_le_maxV
  have hmv_le : (kittenLayoutOfCap h.scratch_cap.toNat).maxV ≤ 8192 := (sweep_maxV_bounds
    hscr_ge).2.1
  have hkb_le : 1280 + 2 * (kittenLayoutOfCap h.scratch_cap.toNat).maxV + 32 ≤
      vs.scratch_buf.length := (classes_k6_scr_le h vs.scratch_buf.length nv.toNat hscr_ge
        hscr_lt hlen_s).1
  have ha_kb : swpPhtNext + a.toNat < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base := by
    unfold KittenLayout.k6Base swpPhtNext; omega
  have ha_bd : swpPhtNext + a.toNat < vs.scratch_buf.length := by
    unfold KittenLayout.k6Base at ha_kb; omega
  have hc_bd : swpPhtNext + c.toNat < vs.scratch_buf.length := by
    unfold KittenLayout.k6Base swpPhtNext at *; omega
  let nx := vs.scratch_buf[swpPhtNext + c.toNat]?.getD 0xFFFFFFFF#32
  let scr' := vs.scratch_buf.set (swpPhtNext + a.toNat) nx
  have hpart' := sweepPartitionOk_unlink hpart (by omega) ha hc (by
    rw [hc_eq]; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.isLt]))
    ha_bd
  have hu' := classesInv_set_scr_prefix hu (idx := swpPhtNext + a.toNat) (v := nx) ha_kb
  rw [sweepClasses_carve_scr h vs] at hm; sym => (fsteps_nogrp; ftactic =>
    rename_i pk hpk _len hmp
    have hpk_scr : pk = scr' := by
      rw [hpk]; dsimp only [scr', nx, swpPhtNext]
      rw [Nat.add_comm a.toNat 1280, ← Option.getD_some (b := 0xFFFFFFFF#32)
        (a := vs.scratch_buf[c.toNat + 1280]), ← List.getElem?_eq_getElem
          (by omega : c.toNat + 1280 < vs.scratch_buf.length), Nat.add_comm c.toNat 1280]
    rw [hpk_scr] at hmp
    refine wp_join_state1 (t := i32) (fun x => x) (fun nc' m' => nc'.toNat ≤ h.max_vars.toNat ∧
      SweepPartitionOk nv.toNat nc'.toNat scr' vs.shrink_stk ∧ (Eq (h.At hp) ⋆ array (t := i32)
        h.scratch_buf scr' ⋆ ArrSet h (sweepClassesArrs.erase .scratch_buf) vs ⋆ R) m') ?_ ?_
    · intro _Jn pn m' ⟨hnn, hpn, hmp'⟩; rw [Blocks.get_here]; dsimp only
      exact hk pn _ m' hu' hnn hpn (sweepClasses_set_scr_mem rfl rfl hmp')
    · intro _Jn hJn
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hsub1 : (ncls - 1#32).toNat = ncls.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le ((BitVec.le_def (x := 1#32)).mpr hncls_pos)]; rfl
            change (ncls - 1#32).toNat ≤ _ ∧ _ ∧ _
            exact ⟨by rw [hsub1]; omega, hsub1 ▸ sweepPartitionOk_pop hpart', by framecalc⟩
        · ftactic => exact ⟨hncls, hpart', by framecalc⟩)

private theorem classes_merge_add_live_wp {Γ Q X F0 F_cur h₀ h hp nv}
    {nc1 rbit neq la lb : BitVec 32} {vs₀ vs R m}
    (hQ : ClassesPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hAddLive : Γ.Has "kitten_add_live_clause" kittenAddLiveClauseSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hpart : SweepPartitionOk nv.toNat nc1.toNat vs.scratch_buf vs.shrink_stk)
    (ha : la.toNat < 2 * nv.toNat) (hb : lb.toNat < 2 * nv.toNat)
    (hsem : kittenSemEntails (ConeModelSet F_cur vs.work_stk1 nv.toNat) [la.toNat, lb.toNat])
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m) (k : Expr Val Cont [i64])
    (hk : ∀ vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit neq →
      SweepPartitionOk nv.toNat nc1.toNat vs'.scratch_buf vs'.shrink_stk →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := []) "kitten_add_live_clause"
        (Arg.var hp, Arg.var la, Arg.var lb, ()) fun _ =>
      swLoad32 (Arg.var (h.scratch_buf + BitVec.setWidth 64 (1280#32 + (kittenLayoutOfCap
        h.scratch_cap.toNat).mv32 <<< 1) * 4#64)) (Arg.imm 6) fun ldi =>
      swC32 .ne (Arg.var ldi) (Arg.imm 0) fun pi => Expr.jnz (Arg.var pi.1) (swA64 (Arg.var hp)
        (Arg.imm 1024) fun p1 => Expr.store (t := i64) (Arg.imm 1) (Arg.var p1.1)
        (Expr.ret (Arg.imm 20, ()))) k) m := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hscr_ge := hu.cone.scr_ge; have hscr_lt := hu.bounds.scratch_cap_lt
  have ⟨hk64, hk32⟩ := classes_k6_base_toNat L (sweep_layout_valid hscr_ge hscr_lt)
    (sweep_maxV_bounds hscr_ge).2.1
  have hnv_L : nv.toNat ≤ L.maxV := hu.cone.nv_le_maxV
  refine classes_add_live_wp hAddLive hu ha hb hsem hm _ fun vs' m' hu' hpre' hsstk' hm' => ?_
  have hpart' : SweepPartitionOk nv.toNat nc1.toNat vs'.scratch_buf vs'.shrink_stk := by
    rw [hsstk']; exact sweepPartitionOk_of_prefix hpart (by
      change swpPhtNext + nv.toNat ≤ L.k6Base; dsimp only [swpPhtNext, KittenLayout.k6Base]; omega)
      hpre'
  have hlen' : vs'.scratch_buf.length = h.scratch_cap.toNat := hu'.lens .scratch_buf (by decide)
  have hkb' := (classes_k6_scr_le h vs'.scratch_buf.length nv.toNat hscr_ge hscr_lt hlen').1
  have hk_bd : (1280#32 + (kittenLayoutOfCap h.scratch_cap.toNat).mv32 <<< 1).toNat + 6 <
      vs'.scratch_buf.length := by
    change (1280#32 + L.mv32 <<< 1).toNat + 6 < vs'.scratch_buf.length
    rw [hk32]; dsimp only [L, KittenLayout.k6Base] at hkb' ⊢; omega
  rw [sweepClasses_carve_scr h vs'] at hm'
  sym =>
    fsteps_nogrp
    · ftactic => exact classes_k6_inc_exit hQ hu' hlen' hk_bd (by assumption) (by framecalc)
    · ftactic => rw [← sweepClasses_carve_scr h vs'] at hm'; exact hk vs' m' hu' hpart' hm'

private theorem classes_merge_eqb_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv nc1 rbit neq a c gv_a gv_c pol : BitVec 32} {vs₀ vs5 R m5}
    (hu5 : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs5 rbit neq)
    (hpart5 : SweepPartitionOk nv.toNat nc1.toNat vs5.scratch_buf vs5.shrink_stk)
    (ha : a.toNat < nv.toNat) (hc : c.toNat < nv.toNat)
    (hgva : vs5.work_stk1[a.toNat]?.getD 0#32 = gv_a)
    (hgvc : vs5.work_stk1[c.toNat]?.getD 0#32 = gv_c) (hpol : pol = 0#32 ∨ pol = 1#32)
    (hent1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [2 * gv_a.toNat + 1,
      2 * gv_c.toNat + pol.toNat])) (hent2 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [2 * gv_a.toNat, 2 * gv_c.toNat + (1 - pol.toNat)]))
    (hm5 : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs5 ⋆ R) m5) (Jeq : Cont [i32])
    (hJeq : ∀ (eq' : BitVec 32) vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit eq' →
      SweepPartitionOk nv.toNat nc1.toNat vs'.scratch_buf vs'.shrink_stk →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' → Jeq (eq', ()) m') :
    wp Γ Q X (swZ32 (Arg.var neq) fun pn64 => swA64 (Arg.var hp) (Arg.imm 776) fun pcv =>
      Expr.load i64 (Arg.var pcv.1) fun ldcv => swC64 .ult (Arg.var pn64.1) (Arg.var ldcv)
        fun pcmp => Expr.jnz (Arg.var pcmp.1)
        (swShl32 (Arg.var neq) (Arg.imm 1) fun ps0 => swOff4 (Arg.var h.work_stk2) (Arg.var ps0.1)
          fun pe0 => swShl32 (Arg.var gv_a) (Arg.imm 1) fun pga => Expr.store (t := i32)
          (Arg.var pga.1) (Arg.var pe0.1) (swShl32 (Arg.var neq) (Arg.imm 1) fun ps1 =>
          swA32 (Arg.var ps1.1) (Arg.imm 1) fun ps1 => swOff4 (Arg.var h.work_stk2) (Arg.var ps1.1)
          fun pe1 => swShl32 (Arg.var gv_c) (Arg.imm 1) fun pgc => swO32 (Arg.var pgc.1)
          (Arg.var pol) fun pgcp => Expr.store (t := i32) (Arg.var pgcp.1) (Arg.var pe1.1)
          (swA32 (Arg.var neq) (Arg.imm 1) fun pnq1 => swOff4 (Arg.var (h.scratch_buf +
            BitVec.setWidth 64 (1280#32 + (kittenLayoutOfCap h.scratch_cap.toNat).mv32 <<< 1) *
            4#64)) (Arg.imm 24) fun pk24 => Expr.store (t := i32) (Arg.var pnq1.1) (Arg.var pk24.1)
            (Expr.jump Jeq (Arg.var pnq1.1, ()))))) (Expr.jump Jeq (Arg.var neq, ()))) m5 := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hscr_ge := hu5.cone.scr_ge; have hscr_lt := hu5.bounds.scratch_cap_lt
  have ⟨_, hk32⟩ := classes_k6_base_toNat L (sweep_layout_valid hscr_ge hscr_lt)
    (sweep_maxV_bounds hscr_ge).2.1
  have hnv_L : nv.toNat ≤ L.maxV := hu5.cone.nv_le_maxV
  have hcv_le := hu5.bounds.dense.cur_vars_le
  have hws2_len : vs5.work_stk2.length = 2 * h.max_vars.toNat := hu5.lens .work_stk2 (by decide)
  have hlen5 : vs5.scratch_buf.length = h.scratch_cap.toNat := hu5.lens .scratch_buf (by decide)
  have hgva_cv : gv_a.toNat < h.cur_vars.toNat := by
    have h1 := hu5.cone.cone_lt a.toNat ha; rwa [hgva] at h1
  have hgvc_cv : gv_c.toNat < h.cur_vars.toNat := by
    have h1 := hu5.cone.cone_lt c.toNat hc; rwa [hgvc] at h1
  have hpol_lt : pol.toNat < 2 := by rcases hpol with rfl | rfl <;> decide
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt_cv : neq.toNat < h.cur_vars.toNat := by
          have hbv : neq.toNat % 2 ^ 64 < h.cur_vars.toNat := by assumption
          rwa [Nat.mod_eq_of_lt (Nat.lt_trans neq.isLt (by decide))] at hbv
        have hmv_lt30 : h.max_vars.toNat < 2 ^ 30 := by
          have := hu5.bounds.dense.max_vars_lt; unfold dimacsBound at *; omega
        have hneq2 : (neq <<< 1 : BitVec 32).toNat = 2 * neq.toNat := bv32_shl1_0 (by omega)
        have hneq2_1 : ((neq <<< 1) + 1 : BitVec 32).toNat = 2 * neq.toNat + 1 := by
          rw [BitVec.toNat_add, hneq2, show (1 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hneq2_bd : (neq <<< 1 : BitVec 32).toNat < vs5.work_stk2.length := by rw [hneq2]; omega
        have hneq21_bd : ((neq <<< 1) + 1 : BitVec 32).toNat < vs5.work_stk2.length := by
          rw [hneq2_1]; omega
        have hkb5 := (classes_k6_scr_le h vs5.scratch_buf.length nv.toNat hscr_ge hscr_lt hlen5).1
        have hk24_bd : (1280#32 + (kittenLayoutOfCap h.scratch_cap.toNat).mv32 <<< 1).toNat + 24 <
            vs5.scratch_buf.length := by
          change (1280#32 + L.mv32 <<< 1).toNat + 24 < vs5.scratch_buf.length; rw [hk32]
          dsimp only [L, KittenLayout.k6Base] at hkb5 ⊢; omega
        rw [ArrSet.extract (a := .work_stk2) (by decide),
          ArrSet.extract (a := .scratch_buf) (by decide)] at hm5; dsimp only [arrAtom] at hm5
        sym => (fsteps_nogrp; ftactic =>
          rename_i ws2_0 hws2_0 _lw0 _l0 _m1 ws2_new hws2_new _hl_w _l1 _m2 scr_new hscr_new _hl_s
            hm6
          let la : BitVec 32 := gv_a <<< 1; let lc : BitVec 32 := (gv_c <<< 1) ||| pol
          have hla_nat : la.toNat = 2 * gv_a.toNat := bv32_shl1_0 (by omega)
          have hlc_nat : lc.toNat = 2 * gv_c.toNat + pol.toNat := by
            change ((gv_c <<< 1#32) ||| pol).toNat = _
            exact bv32_shl1_or_bit gv_c pol (by omega) hpol_lt
          have heqb' := sweepEqBufOk_push hu5.eqb_ok hlt_cv (by omega) (by omega)
            (by rw [hla_nat]; omega) (by rw [hlc_nat]; omega)
            (by rw [hla_nat, hlc_nat]; exact litEquiv_of_sweep_unsat hpol_lt hent1 hent2)
          have hws2_match : ws2_new =
              (vs5.work_stk2.set (2 * neq.toNat) la).set (2 * neq.toNat + 1) lc := by
            rw [hws2_new, hws2_0, hneq2, show (neq <<< 1 + 1#32 : BitVec 32) =
              neq <<< 1 + 1 from rfl, hneq2_1]
          have hscr_match : scr_new = vs5.scratch_buf.set (L.k6Base + 24) (neq + 1) := by
            rw [hscr_new, hk32]; rfl
          have heqb'' : SweepEqBufOk F_cur h.cur_vars.toNat ws2_new (neq + 1#32).toNat := by
            rw [hws2_match, show (neq + 1#32).toNat = neq.toNat + 1 from by
              rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]]; exact heqb'
          have hu6 := classesInv_set_neq hu5 (ws2' := ws2_new) (neq' := neq + 1#32)
            (by rw [_hl_w, _lw0, hws2_len]) heqb''
          let vs6 := (vs5.set .work_stk2 ws2_new).set .scratch_buf
            (vs5.scratch_buf.set (L.k6Base + 24) (neq + 1#32))
          have hpart6 := sweepPartitionOk_set_merged hpart5 (by
            change swpPhtNext + nv.toNat ≤ L.k6Base + 24
            dsimp only [swpPhtNext, KittenLayout.k6Base]; omega) (neq + 1#32)
          have hm6' : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs6 ⋆ R) _m2 := by
            rw [ArrSet.extract (a := .work_stk2) (by decide),
              ArrSet.extract (a := .scratch_buf) (by decide)]
            have hrest : ArrSet h ((sweepClassesArrs.erase .work_stk2).erase .scratch_buf) vs5 =
                ArrSet h ((sweepClassesArrs.erase .work_stk2).erase .scratch_buf) vs6 :=
              ArrSet.congr_vals fun b hb => by cases b <;> first | exact absurd hb (by decide) | rfl
            dsimp only [arrAtom]; rw [← hrest, show vs6.work_stk2 = ws2_new from rfl,
              show vs6.scratch_buf = vs5.scratch_buf.set (L.k6Base + 24) (neq + 1#32) from rfl,
              show neq + 1#32 = neq + 1 from rfl, ← hscr_match]; framecalc
          exact hJeq (neq + 1#32) vs6 _ hu6 hpart6 hm6')
    · ftactic => exact hJeq neq vs5 m5 hu5 hpart5 hm5

private theorem classes_merge_wp {Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R}
    {h : FullHdr} {pht_next pht_merged k_ptr assump_ptr kvals fl eqb heads ws1 pols : BitVec 64}
    {ncls rbit neq a c gv_a gv_c pol : BitVec 32} {vs : ArrVals} {m : Mem 64}
    (E : ClsEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (P : ClsPtrs h vs pht_next pht_merged k_ptr assump_ptr kvals fl eqb heads ws1 pols)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq) (hncls_pos : 0 < ncls.toNat)
    (hncls : ncls.toNat ≤ h.max_vars.toNat)
    (hpart : SweepPartitionOk nv.toNat ncls.toNat vs.scratch_buf vs.shrink_stk)
    (ha : a.toNat < nv.toNat) (hc : c.toNat < nv.toNat)
    (hc_eq : vs.scratch_buf[swpPhtNext + a.toNat]?.getD 0xFFFFFFFF#32 = c)
    (hgva : vs.work_stk1[a.toNat]?.getD 0#32 = gv_a)
    (hgvc : vs.work_stk1[c.toNat]?.getD 0#32 = gv_c) (hpol : pol = 0#32 ∨ pol = 1#32)
    (hsem1 : kittenSemEntails (ConeModelSet F_cur vs.work_stk1 nv.toNat) [2 * a.toNat + 1,
      2 * c.toNat + pol.toNat]) (hsem2 : kittenSemEntails (ConeModelSet F_cur vs.work_stk1 nv.toNat)
      [2 * a.toNat, 2 * c.toNat + (1 - pol.toNat)])
    (hent1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [2 * gv_a.toNat + 1,
      2 * gv_c.toNat + pol.toNat])) (hent2 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [2 * gv_a.toNat, 2 * gv_c.toNat + (1 - pol.toNat)]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (k_nxt : BitVec 32 → BitVec 32 → Expr Val Cont [i64])
    (hk : ∀ (nc' eq' : BitVec 32) h' vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' rbit eq' →
      nc'.toNat ≤ h'.max_vars.toNat → SweepPartitionOk nv.toNat nc'.toNat vs'.scratch_buf
        vs'.shrink_stk → (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      wp Γ Q X (k_nxt nc' eq') m') :
    wp Γ Q X (swClsMergeAst k_nxt hp pht_next pht_merged k_ptr fl eqb nv ncls neq a c
      gv_a gv_c pol) m := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hscr_ge := hu.cone.scr_ge; have hscr_lt := hu.bounds.scratch_cap_lt
  have hL := sweep_layout_valid hscr_ge hscr_lt
  have hmv_le : L.maxV ≤ 8192 := (sweep_maxV_bounds hscr_ge).2.1
  have hnv_L : nv.toNat ≤ L.maxV := hu.cone.nv_le_maxV
  have hlen_s : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hkb_le : 1280 + 2 * L.maxV + 32 ≤ vs.scratch_buf.length :=
    (classes_k6_scr_le h vs.scratch_buf.length nv.toNat hscr_ge hscr_lt hlen_s).1
  have ⟨hpm64, hpm32⟩ := classes_pm_base_toNat L hL hmv_le
  have hpm_kb : L.phtMerged + c.toNat < L.k6Base := by
    dsimp only [KittenLayout.phtMerged, KittenLayout.k6Base]; omega
  have ha_kb : swpPhtNext + a.toNat < L.k6Base := by
    dsimp only [KittenLayout.k6Base, swpPhtNext]; omega
  have hpm_bd : (BitVec.setWidth 64 (1280#32 + L.mv32)).toNat + c.toNat <
      vs.scratch_buf.length := by
    rw [hpm64]; dsimp only [KittenLayout.phtMerged, KittenLayout.k6Base] at hpm_kb hkb_le ⊢; omega
  have ha_bd1 : swpPhtNext + a.toNat < (vs.scratch_buf.set (L.phtMerged + c.toNat) 1#32).length :=
    by rw [List.length_set]; dsimp only [KittenLayout.k6Base, swpPhtNext] at *; omega
  have ha_bd : 1280 + a.toNat < (vs.scratch_buf.set (L.phtMerged + c.toNat) 1#32).length := ha_bd1
  have hc_bd : 1280 + c.toNat < (vs.scratch_buf.set (L.phtMerged + c.toNat) 1#32).length := by
    rw [List.length_set]; dsimp only [KittenLayout.k6Base, swpPhtNext] at *; omega
  have hnv_32 : nv.toNat < 2 ^ 32 - 1 := by omega
  let scr1 := vs.scratch_buf.set (L.phtMerged + c.toNat) 1#32
  let nx := scr1[swpPhtNext + c.toNat]?.getD 0xFFFFFFFF#32
  let scr2 := scr1.set (swpPhtNext + a.toNat) nx
  have hpart1 := sweepPartitionOk_set_merged hpart (by
    change swpPhtNext + nv.toNat ≤ L.phtMerged + c.toNat
    dsimp only [swpPhtNext, KittenLayout.phtMerged]; omega) 1#32
  have hca_ne : swpPhtNext + a.toNat ≠ L.phtMerged + c.toNat := by
    dsimp only [swpPhtNext, KittenLayout.phtMerged]; omega
  have hpart2 := sweepPartitionOk_unlink hpart1 hnv_32 ha hc (by
    rw [List.getElem?_set_ne hca_ne.symm, hc_eq]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.isLt])) ha_bd1
  have hu2 := classesInv_set_scr_prefix (v := nx) (classesInv_set_scr_prefix (v := 1#32) hu hpm_kb)
    ha_kb
  let JncInv : (BitVec 32 × ArrVals) → Mem 64 → Prop := fun (nc', vs') m' =>
    ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit neq ∧ nc'.toNat ≤ h.max_vars.toNat ∧
    SweepPartitionOk nv.toNat nc'.toNat vs'.scratch_buf vs'.shrink_stk ∧
    (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m'
  rw [sweepClasses_carve_scr h vs] at hm; rw [P.pht_n, P.pht_m, P.k_p, P.fl_p, P.eqb_p]
  sym => (fsteps_nogrp; ftactic =>
    rename_i pk0 hpk0 _len0 _l0 _m2 pk hpk _len hmp
    have hpk_scr : pk = scr2 := by
      have hval : pk0[c.toNat + 1280] = nx := by
        dsimp only [nx, swpPhtNext]
        rw [Nat.add_comm 1280 c.toNat, ← Option.getD_some (b := 0xFFFFFFFF#32)
          (a := pk0[c.toNat + 1280]), ← List.getElem?_eq_getElem
            (by omega : c.toNat + 1280 < pk0.length), hpk0, hpm32, Nat.add_comm c.toNat L.phtMerged]
      rw [hpk, hval, hpk0, hpm32]; dsimp only [scr2, scr1, nx, swpPhtNext]
      rw [Nat.add_comm c.toNat L.phtMerged, Nat.add_comm a.toNat 1280]
    rw [hpk_scr] at hmp
    refine wp_join_state1 (t := i32) (fun st => st.1) JncInv ?_ ?_
    · intro _Jnc ⟨nc1, vs2⟩ m2 ⟨hu2', hnc1, hpart2', hm2⟩; rw [Blocks.get_here]; dsimp only
      have hfl_len : vs2.flags.length = h.max_vars.toNat := hu2'.lens .flags (by decide)
      have hgvc_cv : gv_c.toNat < h.cur_vars.toNat := by
        have h1 := hu2'.cone.cone_lt c.toNat hc
        have hws1 : vs2.work_stk1 = vs.work_stk1 := hu2'.ws1_eq.trans hu.ws1_eq.symm
        rwa [hws1, hgvc] at h1
      have hcv_le := hu2'.bounds.dense.cur_vars_le
      rw [ArrSet.extract (a := .flags) (by decide)] at hm2; dsimp only [arrAtom] at hm2
      sym => (fsteps_nogrp; ftactic =>
        rename_i m3 fl' _hfl'_eq hfl'_len hm3
        let vs3 := vs2.set .flags fl'
        have hm3' : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs3 ⋆ R) m3 := by
          have hrest : ArrSet h (sweepClassesArrs.erase .flags) vs2 =
              ArrSet h (sweepClassesArrs.erase .flags) vs3 :=
            ArrSet.congr_vals fun b hb => by cases b <;> first | exact absurd hb (by decide) | rfl
          rw [ArrSet.extract (a := .flags) (by decide)]; dsimp only [arrAtom]
          rw [← hrest, show vs3.flags = fl' from rfl]; framecalc
        have hu3 : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs3 rbit neq := by
          have hm := classesInv_upd_meta (vs_sub := vs3) hu2'
            (by decide : [.flags] ⊆ sweepClassesArrs)
            (fun b hb => by cases b <;> first | exact hfl'_len.trans hfl_len |
              exact absurd hb (by decide))
            (fun b _ => by cases b <;> first | exact Or.inl (by decide) | exact Or.inr rfl)
            (by simp) (by simp [hu2'.eqb_ok]) hu2'.rbit_le
          rwa [((ArrVals.ext fun b => by cases b <;> rfl) :
            (ArrVals.ofFn fun b => if b ∈ [ArrayFieldTag.flags] then vs3 b else vs2 b) = vs3)] at hm
        have hpol_lt : pol.toNat < 2 := by rcases hpol with rfl | rfl <;> decide
        have ha_lt30 : a.toNat < 2 ^ 30 := by omega
        have hc_lt30 : c.toNat < 2 ^ 30 := by omega
        have hla1_nat : ((a <<< 1) ^^^ 1 : BitVec 32).toNat = 2 * a.toNat + 1 := by
          rw [show ((a <<< 1) ^^^ 1 : BitVec 32) = (a <<< 1) ^^^ 1#32 from rfl, bv32_lit_xor1,
            bv32_shl1_0 ha_lt30, ← Nat.add_zero (2 * a.toNat), nat_xor1_lit2 a.toNat 0 (by decide)]
        have hlc1_nat : ((c <<< 1) ||| pol : BitVec 32).toNat = 2 * c.toNat + pol.toNat := by
          rw [show (c <<< 1 : BitVec 32) = c <<< 1#32 from rfl]
          exact bv32_shl1_or_bit c pol hc_lt30 hpol_lt
        have hws1_3 : vs3.work_stk1 = vs.work_stk1 := hu3.ws1_eq.trans hu.ws1_eq.symm
        refine classes_merge_add_live_wp E.hQ E.hAddLive hu3 hpart2'
          (by dsimp only; rw [hla1_nat]; omega) (by dsimp only; rw [hlc1_nat]; omega)
          (by dsimp only; rw [hws1_3, hla1_nat, hlc1_nat]; exact hsem1) hm3' _
          fun vs4 m4 hu4 hpart4 hm4 => ?_
        have hla2_nat : (a <<< 1 : BitVec 32).toNat = 2 * a.toNat := bv32_shl1_0 ha_lt30
        have hlc2_nat : (((c <<< 1) ||| pol) ^^^ 1 : BitVec 32).toNat =
            2 * c.toNat + (1 - pol.toNat) := by
          rw [show (((c <<< 1) ||| pol) ^^^ 1 : BitVec 32) = ((c <<< 1) ||| pol) ^^^ 1#32 from rfl,
            bv32_lit_xor1, hlc1_nat, nat_xor1_lit2 c.toNat pol.toNat hpol_lt]
        have hws1_4 : vs4.work_stk1 = vs.work_stk1 := hu4.ws1_eq.trans hu.ws1_eq.symm
        sym => (fsteps_nogrp; ftactic =>
          refine classes_merge_add_live_wp E.hQ E.hAddLive hu4 hpart4
            (by change (a <<< 1 : BitVec 32).toNat < 2 * nv.toNat; rw [hla2_nat]; omega)
            (by change (((c <<< 1) ||| pol) ^^^ 1 : BitVec 32).toNat < 2 * nv.toNat
                rw [hlc2_nat]; omega)
            (by change kittenSemEntails (ConeModelSet F_cur vs4.work_stk1 nv.toNat)
                  [(a <<< 1 : BitVec 32).toNat, (((c <<< 1) ||| pol) ^^^ 1 : BitVec 32).toNat]
                rw [hws1_4, hla2_nat, hlc2_nat]; exact hsem2)
            hm4 _ fun vs5 m5 hu5 hpart5 hm5 =>
          wp_join_state1 (t := i32) (fun st => st.1) (fun (eq', vs') m' =>
            ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit eq' ∧
            SweepPartitionOk nv.toNat nc1.toNat vs'.scratch_buf vs'.shrink_stk ∧
            (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m')
            (fun _Jeq ⟨eq', vs6⟩ m6 ⟨hu6, hpart6, hm6⟩ => by
              rw [Blocks.get_here]; dsimp only
              refine classes_rearm_wp E.hRearm hu6 hm6 _ fun vs7 m7 hu7 hscr7 hsstk7 hm7 => ?_
              refine classes_rearm_wp E.hRearm hu7 hm7 _ fun vs8 m8 hu8 hscr8 hsstk8 hm8 => ?_
              sym => (fsteps_nogrp; ftactic =>
                refine hk nc1 eq' (h.set_sweep_cnt (h.sweep_cnt + 1#64)) vs8 _
                  (classesInv_sweepCnt_upd hu8) hnc1
                  (by rw [hsstk8, hsstk7, hscr8, hscr7]; exact hpart6) ?_
                have harr : ArrSet (h.set_sweep_cnt (h.sweep_cnt + 1#64)) sweepClassesArrs vs8 =
                    ArrSet h sweepClassesArrs vs8 :=
                  ArrSet.congr_hdr (rfl : (h.set_sweep_cnt (h.sweep_cnt + 1#64)).CfgEq h)
                rw [harr]; framecalc))
            (fun Jeq hJeq => by
              have hws1_5 : vs5.work_stk1 = vs.work_stk1 := hu5.ws1_eq.trans hu.ws1_eq.symm
              exact classes_merge_eqb_wp hu5 hpart5 ha hc (by rw [hws1_5]; exact hgva)
                (by rw [hws1_5]; exact hgvc) hpol hent1 hent2 hm5 Jeq
                fun eq' vs' m' hu' hp' hm' => hJeq (eq', vs') m' ⟨hu', hp', hm'⟩)))
    · intro _Jnc hJnc
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hsub1 : (ncls - 1#32).toNat = ncls.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le ((BitVec.le_def (x := 1#32)).mpr hncls_pos)]; rfl
            exact hJnc (ncls - 1#32, vs.set .scratch_buf scr2) _ ⟨hu2, by omega,
              hsub1 ▸ sweepPartitionOk_pop hpart2, sweepClasses_set_scr_mem rfl rfl (by framecalc)⟩
        · ftactic =>
            exact hJnc (ncls, vs.set .scratch_buf scr2) _
              ⟨hu2, hncls, hpart2, sweepClasses_set_scr_mem rfl rfl (by framecalc)⟩)

private theorem classes_prep_solve2_wp {Γ Q X F0 F_cur h₀ h hp}
    {k_ptr assump_ptr tlim : BitVec 64} {nv ncls rbit neq a c pol : BitVec 32} {vs₀ vs R m}
    (is_first : Bool) (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hpart : SweepPartitionOk nv.toNat ncls.toNat vs.scratch_buf vs.shrink_stk)
    (hk_p : k_ptr = h.scratch_buf +
      BitVec.setWidth 64 (1280#32 + (kittenLayoutOfCap h.scratch_cap.toNat).mv32 <<< 1) * 4#64)
    (hass_p : assump_ptr = k_ptr + BitVec.setWidth 64 (32#32 + 9#32 * (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v) * 4#64)
    (ha : a.toNat < nv.toNat) (hc : c.toNat < nv.toNat) (hpol : pol = 0#32 ∨ pol = 1#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m) (k : BitVec 64 → Expr Val Cont [i64])
    (hk : ∀ (rem : BitVec 64) vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit neq →
      SweepPartitionOk nv.toNat ncls.toNat vs'.scratch_buf vs'.shrink_stk →
      (∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base,
        vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
      (let L := kittenLayoutOfCap h.scratch_cap.toNat
       let ks := kittenStateOfScratch L vs'.scratch_buf
       let a0 : BitVec 32 := if is_first then a <<< 1#32 else (a <<< 1#32) ||| 1#32
       let a1 : BitVec 32 := if is_first then (c <<< 1#32) ||| (1#32 ^^^ pol) else
         (c <<< 1#32) ||| pol
       KittenInv L (ConeModelSet F_cur vs'.work_stk1 nv.toNat) ks ∧ ks.nv = nv ∧
       kittenAssumpLits ks = [a0.toNat, a1.toNat] ∧ SweepHwmOk h vs'.glue_used vs'.scratch_buf) →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' → wp Γ Q X (k rem) m') :
    wp Γ Q X (swClsSolvePrepAst is_first k_ptr assump_ptr tlim a c pol k) m := by
  subst hk_p hass_p
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks := kittenStateOfScratch L vs.scratch_buf; let E := kittenSubOf L ks.max_v.toNat
  have hscr_ge := hu.cone.scr_ge; have hscr_lt := hu.bounds.scratch_cap_lt
  have hL := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hlen_s : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hkmv_8192 : ks.max_v.toNat ≤ 8192 := (classes_nv_le_kmv hu.cone).2
  have heff := Proofs.Kitten.kittenSubOf_effV hu.cone.inv.heff
  have hmv_le : L.maxV ≤ 8192 := (sweep_maxV_bounds hscr_ge).2.1
  have ⟨hk64, hk32⟩ := classes_k6_base_toNat L hL hmv_le
  have hk_scr := (classes_k6_scr_le h vs.scratch_buf.length nv.toNat hscr_ge hscr_lt hlen_s).1
  have hnv_L : nv.toNat ≤ L.maxV := hu.cone.nv_le_maxV
  have hscr_k : (BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1)).toNat + 32 ≤
      vs.scratch_buf.length := by rw [hk64]; dsimp only [KittenLayout.k6Base]; omega
  have hk_rd := sweep_scr_k6_read hL (hlen_s.trans hL_scr.symm) hu.cone.inv
  have hoa_scr : L.k6Base + (E.oAssump + 1) < vs.scratch_buf.length := by
    have hff : E.effFixed < L.k6Fixed := (Proofs.Kitten.kittenSubOf_cap L ks.max_v.toNat) ▸
      Proofs.Kitten.kittenSub_effFixed_lt_k6Fixed (Proofs.Kitten.kittenSubOf_valid hL
        ks.max_v.toNat)
    have heff_le : E.effV ≤ 8192 := heff ▸ hkmv_8192
    have heff_ge : 256 ≤ E.effV := heff ▸ hu.cone.inv.heff.1
    have hoa_ef : E.oAssump + 1 < E.effFixed := by
      unfold KittenSub.effFixed KittenSub.oAssump; omega
    have h1 : L.scrLen = vs.scratch_buf.length := hL_scr.trans hlen_s.symm
    dsimp only [KittenLayout.scrLen, KittenLayout.k6Base] at h1 ⊢; omega
  have hoa_idx : (BitVec.setWidth 64 (32#32 + 9#32 * ks.max_v)).toNat = E.oAssump := by
    have heff_ge := hu.cone.inv.heff.1
    have h9 : (9#32 * ks.max_v : BitVec 32).toNat = 9 * ks.max_v.toNat := by
      rw [BitVec.toNat_mul, show (9#32 : BitVec 32).toNat = 9 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hadd : (32#32 + 9#32 * ks.max_v : BitVec 32).toNat = E.oAssump := by
      unfold KittenSub.oAssump
      rw [BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 from rfl, h9, heff,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_setWidth, hadd,
      Nat.mod_eq_of_lt (by unfold KittenSub.oAssump; rw [heff]; omega)]
  have ha_lt30 : a.toNat < 2 ^ 30 := by omega
  have hc_lt30 : c.toNat < 2 ^ 30 := by omega
  have hpol_lt : pol.toNat < 2 := by rcases hpol with rfl | rfl <;> decide
  have hxp : (1#32 ^^^ pol : BitVec 32).toNat < 2 := by rcases hpol with rfl | rfl <;> decide
  let a0 : BitVec 32 := if is_first then a <<< 1#32 else (a <<< 1#32) ||| 1#32
  let a1 : BitVec 32 := if is_first then (c <<< 1#32) ||| (1#32 ^^^ pol) else (c <<< 1#32) ||| pol
  have ha0 : a0.toNat < 2 * nv.toNat := by
    cases is_first <;> simp only [a0, Bool.false_eq_true, ↓reduceIte]
    · rw [bv32_shl1_or_bit a 1#32 ha_lt30 (by decide),
        show (1#32 : BitVec 32).toNat = 1 from rfl]; omega
    · rw [show (a <<< 1#32) = a <<< 1 from rfl, bv32_shl1_0 ha_lt30]; omega
  have ha1 : a1.toNat < 2 * nv.toNat := by
    cases is_first <;> simp only [a1, Bool.false_eq_true, ↓reduceIte]
    · rw [bv32_shl1_or_bit c pol hc_lt30 hpol_lt]; omega
    · rw [bv32_shl1_or_bit c (1#32 ^^^ pol) hc_lt30 hxp]; omega
  have hprep := sweep_prep_solve2 hscr_ge hscr_lt hlen_s hu.cone.inv hu.cone.nv_eq hu.hwm ha0 ha1
  have h_finish : ∀ (pk2 : List (BitVec 32)) (rem : BitVec 64) {m_cur : Mem 64},
      pk2 = ((vs.scratch_buf.set ((1280#32 + L.mv32 <<< 1).toNat + 15) 2#32).set
        ((0#64 : BitVec 64).toNat + ((BitVec.setWidth 64 (32#32 + 9#32 * ks.max_v)).toNat +
          (1280#32 + L.mv32 <<< 1).toNat)) a0).set
        ((1#64 : BitVec 64).toNat + ((BitVec.setWidth 64 (32#32 + 9#32 * ks.max_v)).toNat +
          (1280#32 + L.mv32 <<< 1).toNat)) a1 →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk2 ⋆
        ArrSet h (sweepClassesArrs.erase .scratch_buf) vs ⋆ R) m_cur → wp Γ Q X (k rem) m_cur := by
    intro pk2 rem m_cur hpk2 hm_cur
    let scr1 := vs.scratch_buf.set (L.k6Base + 15) 2#32
    let scr2 := scr1.set (L.k6Base + E.oAssump) a0
    let scr3 := scr2.set (L.k6Base + (E.oAssump + 1)) a1
    have hscr3_rd := sweep_scr_k6_read hL (hprep.1.trans hL_scr.symm) hprep.2.1
    have hmv3 : (kittenStateOfScratch L scr3).max_v = ks.max_v := by
      rw [← hscr3_rd.2.2.2.2.1, List.getElem?_set_ne (by unfold KittenSub.oAssump; omega),
        List.getElem?_set_ne (by unfold KittenSub.oAssump; omega), List.getElem?_set_ne (by omega),
        hk_rd.2.2.2.2.1]
    have hneq3 : (kittenStateOfScratch L scr3).neq = neq := by
      rw [← hscr3_rd.2.2.2.2.2.1, List.getElem?_set_ne (by unfold KittenSub.oAssump; omega),
        List.getElem?_set_ne (by unfold KittenSub.oAssump; omega), List.getElem?_set_ne (by omega),
        hk_rd.2.2.2.2.2.1, hu.neq_eq]
    have hnv3 : (kittenStateOfScratch L scr3).nv = BitVec.ofNat 32 nv.toNat := by
      rw [hprep.2.2.1]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nv.isLt])
    have hu3 := classesInv_scr_upd hu rfl (SweepDenseFrame.refl hu.fr.cur_level_zero) rfl rfl rfl
      rfl (Nat.le_refl _) hu.bounds hu.khdr hu.inc hprep.1 hprep.2.1 hnv3 hmv3 hneq3 hprep.2.2.2.2
    have hpart3 : SweepPartitionOk nv.toNat ncls.toNat scr3 vs.shrink_stk :=
      sweepPartitionOk_set_merged (sweepPartitionOk_set_merged (sweepPartitionOk_set_merged hpart
        (by change swpPhtNext + nv.toNat ≤ L.k6Base + 15
            dsimp only [swpPhtNext, KittenLayout.k6Base]; omega) 2#32)
        (by change swpPhtNext + nv.toNat ≤ L.k6Base + E.oAssump
            dsimp only [swpPhtNext, KittenLayout.k6Base, KittenSub.oAssump]; omega) a0)
        (by change swpPhtNext + nv.toNat ≤ L.k6Base + (E.oAssump + 1)
            dsimp only [swpPhtNext, KittenLayout.k6Base, KittenSub.oAssump]; omega) a1
    have hpre3 : ∀ i < L.k6Base, scr3[i]? = vs.scratch_buf[i]? := fun i hi => by
      dsimp only [scr3, scr2, scr1]
      rw [List.getElem?_set_ne (by unfold KittenSub.oAssump; omega),
        List.getElem?_set_ne (by unfold KittenSub.oAssump; omega), List.getElem?_set_ne (by omega)]
    have hpk_eq : pk2 = scr3 := by
      rw [hpk2, hk32, hoa_idx, show (0#64 : BitVec 64).toNat = 0 from rfl,
        show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.add_comm E.oAssump L.k6Base,
        Nat.zero_add, show 1 + (L.k6Base + E.oAssump) = L.k6Base + (E.oAssump + 1) from by omega]
    refine hk _ (vs.set .scratch_buf scr3) _ hu3 hpart3 hpre3
      ⟨hprep.2.1, hprep.2.2.1, hprep.2.2.2.1, hprep.2.2.2.2⟩
      (sweepClasses_set_scr_mem rfl rfl (by rw [← hpk_eq]; framecalc))
  rw [sweepClasses_carve_scr h vs] at hm
  cases is_first <;> simp only [swClsSolvePrepAst, Bool.false_eq_true, ↓reduceIte] <;>
    sym => (fsteps_nogrp; ftactic => refine h_finish _ _ rfl ?_; framecalc)

private theorem classes_lit_flip_val_wp {Γ Q X F0 F_cur h₀ h hp k_ptr kvals nv rbit neq v
    vs₀ vs R m} (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hk_p : k_ptr = h.scratch_buf +
      BitVec.setWidth 64 (1280#32 + (kittenLayoutOfCap h.scratch_cap.toNat).mv32 <<< 1) * 4#64)
    (hkv_p : kvals = k_ptr + BitVec.setWidth 64 (32#32 + 10#32 * (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v) * 4#64)
    (hv : v.toNat < nv.toNat) (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    {J_lit : Cont [i32]} (hJ : ∀ (pv : BitVec 32), pv.toNat < 2 * nv.toNat → J_lit (pv, ()) m) :
    wp Γ Q X (swClsLitFlipValAst J_lit kvals v) m := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks := kittenStateOfScratch L vs.scratch_buf; let E := kittenSubOf L ks.max_v.toNat
  have hscr_ge := hu.cone.scr_ge; have hscr_lt := hu.bounds.scratch_cap_lt
  have hL := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hlen_s : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have ⟨hnv_kmv, hkmv_le⟩ := classes_nv_le_kmv hu.cone
  have heff : E.effV = ks.max_v.toNat := Proofs.Kitten.kittenSubOf_effV hu.cone.inv.heff
  have hvals_len : ks.vals.length = 2 * ks.max_v.toNat := by rw [hu.cone.inv.shapes.vals_len, heff]
  have hmv_le : L.maxV ≤ 8192 := (sweep_maxV_bounds hscr_ge).2.1
  have hv_lt30 : v.toNat < 2 ^ 30 := by have := hu.cone.nv_le_maxV; omega
  have hv2_eq : (v <<< 1 : BitVec 32).toNat = 2 * v.toNat := bv32_shl1_0 hv_lt30
  have hv2_bd : (v <<< 1 : BitVec 32).toNat < ks.vals.length := by
    rw [hv2_eq, hvals_len]; change nv.toNat ≤ ks.max_v.toNat at hnv_kmv; omega
  rw [sweepClasses_carve_scr h vs,
    sweep_expose_kvals hL (hlen_s.trans hL_scr.symm) hu.cone.inv] at hm
  dsimp only at hm
  rw [show kvals = L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals) by
    rw [hkv_p, hk_p]; exact classes_kvals_ptr_eq hscr_ge hscr_lt hkmv_le heff]
  sym =>
    fsteps_nogrp
    · ftactic => rw [hv2_eq]; omega
    · ftactic => rw [show ((v <<< 1) ||| 1 : BitVec 32).toNat = 2 * v.toNat + 1 from
        bv32_shl1_or_bit v 1#32 hv_lt30 (by decide)]; omega

private theorem classes_solve2_step_wp {Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R h k_ptr assump_ptr}
    {ncls rbit neq a c gv_a gv_c pol : BitVec 32} {vs m} (is_first : Bool)
    (E : ClsEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (_hncls : ncls.toNat ≤ h.max_vars.toNat)
    (hpart : SweepPartitionOk nv.toNat ncls.toNat vs.scratch_buf vs.shrink_stk)
    (hk_p : k_ptr = h.scratch_buf +
      BitVec.setWidth 64 (1280#32 + (kittenLayoutOfCap h.scratch_cap.toNat).mv32 <<< 1) * 4#64)
    (hass_p : assump_ptr = k_ptr + BitVec.setWidth 64 (32#32 + 9#32 * (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v) * 4#64)
    (ha_bd : a.toNat < nv.toNat) (hc_bd : c.toNat < nv.toNat) (hpol : pol = 0#32 ∨ pol = 1#32)
    (hc_eq : vs.scratch_buf[swpPhtNext + a.toNat]?.getD 0xFFFFFFFF#32 = c)
    (hgva : vs.work_stk1[a.toNat]?.getD 0#32 = gv_a)
    (hgvc : vs.work_stk1[c.toNat]?.getD 0#32 = gv_c)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (k_ref : Expr Val Cont [i64]) (k_ne10 : Val i64 → Expr Val Cont [i64])
    (href : ∀ {h' : FullHdr} vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' rbit neq →
      SweepPartitionOk nv.toNat ncls.toNat vs'.scratch_buf vs'.shrink_stk →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' → wp Γ Q X k_ref m')
    (hne10 : ∀ (d : BitVec 64) fuel' vs' m', let h' := h.set_fuel fuel'
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' rbit neq → (d = 0#64 ∨ d = 20#64) →
      SweepPartitionOk nv.toNat ncls.toNat vs'.scratch_buf vs'.shrink_stk →
      vs'.work_stk1 = vs.work_stk1 →
      vs'.scratch_buf[swpPhtNext + a.toNat]?.getD 0xFFFFFFFF#32 = c →
      (d = 20#64 →
        let b0 := if is_first then 2 * a.toNat + 1 else 2 * a.toNat
        let b1 := if is_first then 2 * c.toNat + pol.toNat else 2 * c.toNat + (1 - pol.toNat)
        let gb0 := if is_first then 2 * gv_a.toNat + 1 else 2 * gv_a.toNat
        let gb1 := if is_first then 2 * gv_c.toNat + pol.toNat else 2 * gv_c.toNat + (1 - pol.toNat)
        kittenSemEntails (ConeModelSet F_cur vs'.work_stk1 nv.toNat) [b0, b1] ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [gb0, gb1])) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' → wp Γ Q X (k_ne10 d) m') :
    wp Γ Q X (swClsSolvePrepAst is_first k_ptr assump_ptr tlim a c pol fun rem =>
      Expr.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_sweep_solve"
        (Arg.var hp, Arg.var nv, Arg.var rem, ()) fun d =>
      swC64 .eq (Arg.var d.1) (Arg.imm 10) fun pd10 =>
        Expr.jnz (Arg.var pd10.1) k_ref (k_ne10 d.1)) m := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hmv_le : L.maxV ≤ 8192 := (sweep_maxV_bounds hu.cone.scr_ge).2.1
  have hnv_L : nv.toNat ≤ L.maxV := hu.cone.nv_le_maxV
  have hswp_k6 : swpPhtNext + nv.toNat ≤ L.k6Base := by unfold KittenLayout.k6Base swpPhtNext; omega
  have ha_lt_k6 : swpPhtNext + a.toNat < L.k6Base := by unfold KittenLayout.k6Base swpPhtNext; omega
  have ha_lt30 : a.toNat < 2 ^ 30 := by omega
  have hc_lt30 : c.toNat < 2 ^ 30 := by omega
  have hpl : pol.toNat < 2 := by rcases hpol with rfl | rfl <;> decide
  have hxp : (1#32 ^^^ pol : BitVec 32).toNat = 1 - pol.toNat := by rcases hpol with h0 | h0 <;>
    rw [h0] <;> decide
  refine classes_prep_solve2_wp is_first hu hpart hk_p hass_p ha_bd hc_bd hpol hm _
    fun rem vsp mp hup hpartp hprep hki hmp => ?_
  refine classes_solve_wp E.hSolve hup hki hmp _ fun d fuel' scr' m' hu' hd hpre' h20d hms => ?_
  have hpart' := sweepPartitionOk_of_prefix hpartp hswp_k6 hpre'
  let vs' := vsp.set .scratch_buf scr'
  have hc_eq' : vs'.scratch_buf[swpPhtNext + a.toNat]?.getD 0xFFFFFFFF#32 = c := by
    change scr'[swpPhtNext + a.toNat]?.getD 0xFFFFFFFF#32 = c
    rw [hpre' _ ha_lt_k6, hprep _ ha_lt_k6]; exact hc_eq
  sym =>
    fstep; fstep
    · ftactic => exact href vs' m' hu' hpart' hms
    · ftactic =>
        have hd_ne : d = 0#64 ∨ d = 20#64 := by rcases hd with rfl | rfl | rfl <;> simp_all
        have hws1_eq : vs'.work_stk1 = vs.work_stk1 := hu'.ws1_eq.trans hu.ws1_eq.symm
        have hws1_p : vs'.work_stk1 = vsp.work_stk1 := rfl
        refine hne10 d fuel' vs' m' hu' hd_ne hpart' hws1_eq hc_eq' (fun hd20 => ?_) hms
        obtain ⟨hsem, hent⟩ := h20d hd20
        cases is_first <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsem hent ⊢
        · have hxa : (((a <<< 1#32) ||| 1#32).toNat ^^^ 1) = 2 * a.toNat := by
            rw [bv32_shl1_or_bit a 1#32 ha_lt30 (by decide),
              show (1#32 : BitVec 32).toNat = 1 from rfl, nat_xor1_lit2 a.toNat 1 (by decide),
              Nat.sub_self, Nat.add_zero]
          have hxc : (((c <<< 1#32) ||| pol).toNat ^^^ 1) = 2 * c.toNat + (1 - pol.toNat) := by
            rw [bv32_shl1_or_bit c pol hc_lt30 hpl, nat_xor1_lit2 c.toNat pol.toNat hpl]
          rw [← hws1_p, hxa, hxc] at hsem
          rw [← hws1_p, hxa, hxc, show (2 * a.toNat) / 2 = a.toNat from by omega,
            show (2 * a.toNat) % 2 = 0 from by omega,
            show (2 * c.toNat + (1 - pol.toNat)) / 2 = c.toNat from by omega,
            show (2 * c.toNat + (1 - pol.toNat)) % 2 = 1 - pol.toNat from by omega,
            hws1_eq, hgva, hgvc] at hent; exact ⟨hsem, hent⟩
        · have hxa : ((a <<< 1#32).toNat ^^^ 1) = 2 * a.toNat + 1 := by
            rw [show (a <<< 1#32 : BitVec 32) = a <<< 1 from rfl, bv32_shl1_0 ha_lt30,
              ← Nat.add_zero (2 * a.toNat), nat_xor1_lit2 a.toNat 0 (by decide)]
          have hxc : (((c <<< 1#32) ||| (1#32 ^^^ pol)).toNat ^^^ 1) = 2 * c.toNat + pol.toNat := by
            rw [bv32_shl1_or_bit c _ hc_lt30 (by omega), hxp, nat_xor1_lit2 c.toNat _ (by omega)]
            congr 1; omega
          rw [← hws1_p, hxa, hxc] at hsem
          rw [← hws1_p, hxa, hxc, show (2 * a.toNat + 1) / 2 = a.toNat from by omega,
            show (2 * a.toNat + 1) % 2 = 1 from by omega,
            show (2 * c.toNat + pol.toNat) / 2 = c.toNat from by omega,
            show (2 * c.toNat + pol.toNat) % 2 = pol.toNat from by omega,
            hws1_eq, hgva, hgvc] at hent; exact ⟨hsem, hent⟩

private theorem classes_prove_tail_wp {Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R h3 pht_next pht_merged
    k_ptr assump_ptr kvals fl eqb heads ws1 pols ncls rbit neq a c gv_a gv_c pol vs3 m3}
    (E : ClsEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (P : ClsPtrs h3 vs3 pht_next pht_merged k_ptr assump_ptr kvals fl eqb heads ws1 pols)
    (hu3 : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h3 vs3 rbit neq) (hncls_pos : 0 < ncls.toNat)
    (hncls : ncls.toNat ≤ h3.max_vars.toNat)
    (hpart3 : SweepPartitionOk nv.toNat ncls.toNat vs3.scratch_buf vs3.shrink_stk)
    (ha_bd : a.toNat < nv.toNat) (hc_bd : c.toNat < nv.toNat)
    (hc_eq3 : vs3.scratch_buf[swpPhtNext + a.toNat]?.getD 0xFFFFFFFF#32 = c)
    (hgva : vs3.work_stk1[a.toNat]?.getD 0#32 = gv_a)
    (hgvc : vs3.work_stk1[c.toNat]?.getD 0#32 = gv_c) (hpol_disj : pol = 0#32 ∨ pol = 1#32)
    (hsem1 : kittenSemEntails (ConeModelSet F_cur vs3.work_stk1 nv.toNat)
      [2 * a.toNat + 1, 2 * c.toNat + pol.toNat]) (hent1 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [2 * gv_a.toNat + 1, 2 * gv_c.toNat + pol.toNat]))
    (hm3 : (Eq (h3.At hp) ⋆ ArrSet h3 sweepClassesArrs vs3 ⋆ R) m3) {k_ref k_nxt k_unl}
    (Ju1 : Cont [])
    (C : ClsCont (Γ := Γ) (Q := Q) (X := X) (F0 := F0) (F_cur := F_cur) (h₀ := h₀) (hp := hp)
      (nv := nv) (vs₀ := vs₀) (R := R) rbit neq ncls a c h3.scratch_buf k_ref k_nxt k_unl)
    (hJu1 : ∀ {h' : FullHdr} vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' rbit neq →
      ncls.toNat ≤ h'.max_vars.toNat → SweepPartitionOk nv.toNat ncls.toNat vs'.scratch_buf
        vs'.shrink_stk → h'.scratch_buf = h3.scratch_buf →
      vs'.scratch_buf[swpPhtNext + a.toNat]?.getD 0xFFFFFFFF#32 = c →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' → Ju1 () m') :
    wp Γ Q X (swClsSolveTailAst k_ref k_nxt k_unl Ju1 hp pht_next pht_merged k_ptr assump_ptr fl eqb
      tlim nv ncls rbit neq a c gv_a gv_c pol) m3 := by
  let L := kittenLayoutOfCap h3.scratch_cap.toNat
  have hscr_ge3 := hu3.cone.scr_ge; have hscr_lt3 := hu3.bounds.scratch_cap_lt
  have ⟨hk64, _⟩ := classes_k6_base_toNat L (sweep_layout_valid hscr_ge3 hscr_lt3)
    (sweep_maxV_bounds hscr_ge3).2.1
  have hnv_L : nv.toNat ≤ L.maxV := hu3.cone.nv_le_maxV
  have hlen3 : vs3.scratch_buf.length = h3.scratch_cap.toNat := hu3.lens .scratch_buf (by decide)
  have hk3_scr := (classes_k6_scr_le h3 vs3.scratch_buf.length nv.toNat hscr_ge3 hscr_lt3 hlen3).1
  have hk3_11 : (BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1)).toNat + 11 <
      vs3.scratch_buf.length := by
    rw [hk64]; dsimp only [L, KittenLayout.k6Base] at hk3_scr ⊢; omega
  rw [sweepClasses_carve_scr h3 vs3] at hm3; rw [P.k_p]
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep; fstep
    · fstep; ftactic => exact hJu1 vs3 m3 hu3 hncls hpart3 rfl hc_eq3 (by
        rwa [sweepClasses_carve_scr h3 vs3])
    · ftactic =>
        rw [← sweepClasses_carve_scr h3 vs3] at hm3
        let kp3 := h3.scratch_buf +
          BitVec.setWidth 64 (1280#32 + (kittenLayoutOfCap h3.scratch_cap.toNat).mv32 <<< 1) * 4#64
        have hass3 : assump_ptr = kp3 + BitVec.setWidth 64 (32#32 + 9#32 * (kittenStateOfScratch
            (kittenLayoutOfCap h3.scratch_cap.toNat) vs3.scratch_buf).max_v) * 4#64 := by
          dsimp only [kp3]; rw [← P.k_p]; exact P.ass_p
        exact classes_solve2_step_wp false E hu3 hncls hpart3 (rfl : kp3 = kp3) hass3 ha_bd hc_bd
          hpol_disj hc_eq3 hgva hgvc hm3 (k_ref ncls rbit)
          (fun d => swC64 .ne (Arg.var d) (Arg.imm 20) fun pdn => Expr.jnz (Arg.var pdn.1)
            (k_unl ncls) (swClsMergeAst k_nxt hp pht_next pht_merged kp3 fl eqb nv ncls neq a c
              gv_a gv_c pol)) (fun {h'} vs' m' hu' hpart' hm' =>
            C.hk_ref vs' m' hu' (congrArg BitVec.toNat (congrArg FullHdrCfg.max_vars
              (hu3.fr.hdr.cfg.symm.trans hu'.fr.hdr.cfg)) ▸ hncls) hpart' hm')
          (fun d fuel' vs' m' hu' hd hpart' hws1 hce' h20d hms => by
            sym =>
              fstep; fstep
              · ftactic => exact C.hk_unl vs' m' hu' hncls hpart' rfl hce' hms
              · ftactic =>
                  have hd20 : d = 20#64 := by
                    rcases hd with rfl | rfl <;> first | rfl | contradiction
                  obtain ⟨hsem2, hent2⟩ := h20d hd20
                  let P' : ClsPtrs (h3.set_fuel fuel') vs' pht_next pht_merged kp3 assump_ptr kvals
                    fl eqb heads ws1 pols := ⟨P.pht_n, P.pht_m, rfl,
                      by dsimp only [kp3]; change assump_ptr = _
                         rw [hu'.mv_eq.trans hu3.mv_eq.symm, ← P.k_p]; exact P.ass_p,
                      by dsimp only [kp3]; change kvals = _
                         rw [hu'.mv_eq.trans hu3.mv_eq.symm, ← P.k_p]; exact P.kv_p,
                      P.fl_p, P.eqb_p, P.heads_p, P.ws1_p, P.pols_p⟩
                  exact classes_merge_wp E P' hu' hncls_pos hncls hpart' ha_bd hc_bd hce'
                    (by rw [hws1]; exact hgva) (by rw [hws1]; exact hgvc) hpol_disj
                    (by rw [hws1]; exact hsem1) hsem2 hent1 hent2 hms k_nxt C.hk_nxt)

private theorem classes_prove_solve_stage_wp {Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R h pht_next
    pht_merged k_ptr assump_ptr kvals fl eqb heads ws1 pols ncls rbit neq a c gv_a gv_c pol vs2 m2}
    (E : ClsEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (P : ClsPtrs h vs2 pht_next pht_merged k_ptr assump_ptr kvals fl eqb heads ws1 pols)
    (hu2 : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs2 rbit neq) (hncls_pos : 0 < ncls.toNat)
    (hncls : ncls.toNat ≤ h.max_vars.toNat)
    (hpart2 : SweepPartitionOk nv.toNat ncls.toNat vs2.scratch_buf vs2.shrink_stk)
    (ha_bd : a.toNat < nv.toNat) (hc_bd : c.toNat < nv.toNat) (hpol_disj : pol = 0#32 ∨ pol = 1#32)
    (hc_eq2 : vs2.scratch_buf[swpPhtNext + a.toNat]?.getD 0xFFFFFFFF#32 = c)
    (hgva2 : vs2.work_stk1[a.toNat]?.getD 0#32 = gv_a)
    (hgvc2 : vs2.work_stk1[c.toNat]?.getD 0#32 = gv_c)
    (hm2 : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs2 ⋆ R) m2) {k_ref k_nxt k_unl}
    (C : ClsCont (Γ := Γ) (Q := Q) (X := X) (F0 := F0) (F_cur := F_cur) (h₀ := h₀) (hp := hp)
      (nv := nv) (vs₀ := vs₀) (R := R) rbit neq ncls a c h.scratch_buf k_ref k_nxt k_unl) :
    wp Γ Q X (swClsSolveStageAst k_ref k_nxt k_unl hp pht_next pht_merged k_ptr assump_ptr fl eqb
      tlim nv ncls rbit neq a c gv_a gv_c pol) m2 := by
  refine classes_solve2_step_wp true E hu2 hncls hpart2 P.k_p P.ass_p ha_bd hc_bd hpol_disj hc_eq2
    hgva2 hgvc2 hm2 (k_ref ncls rbit) (fun d1 => Expr.group (sig := [[]])
      (fun _Ju1 => Blocks.cons (fun _ => k_unl ncls) Blocks.nil) fun Ju1 =>
      swC64 .ne (Arg.var d1) (Arg.imm 20) fun pdn => Expr.jnz (Arg.var pdn.1) (Expr.jump Ju1.1 ())
        (swClsSolveTailAst k_ref k_nxt k_unl Ju1.1 hp pht_next pht_merged k_ptr assump_ptr fl eqb
          tlim nv ncls rbit neq a c gv_a gv_c pol))
    (fun {h'} vs' m' hu' hpart' hm' =>
      C.hk_ref vs' m' hu' (congrArg BitVec.toNat (congrArg FullHdrCfg.max_vars
        (hu2.fr.hdr.cfg.symm.trans hu'.fr.hdr.cfg)) ▸ hncls) hpart' hm')
    (fun d1 fuel1 vs3 m3p hu3_s hd1 hpart3 hws1_eq1 hc_eq3 h20d hms_s => by
      refine wp_join0 (fun m' => ∃ h' vs', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' rbit neq ∧
        ncls.toNat ≤ h'.max_vars.toNat ∧ SweepPartitionOk nv.toNat ncls.toNat vs'.scratch_buf
          vs'.shrink_stk ∧ h'.scratch_buf = h.scratch_buf ∧
        vs'.scratch_buf[swpPhtNext + a.toNat]?.getD 0xFFFFFFFF#32 = c ∧
        (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m') ?_ ?_
      · intro _Ju1 _ ⟨h', vs', hu', hnc', hpart', hsb', hce', hm'⟩
        rw [Blocks.get_here]; exact C.hk_unl vs' _ hu' hnc' hpart' hsb' hce' hm'
      · intro _Ju1 hJu1
        sym =>
          fstep; fstep
          · fstep; ftactic => exact hJu1 _ ⟨_, vs3, hu3_s, hncls, hpart3, rfl, hc_eq3, hms_s⟩
          · ftactic =>
              have hd20 : d1 = 20#64 := by rcases hd1 with rfl | rfl <;> first | rfl | contradiction
              obtain ⟨hsem1, hent1⟩ := h20d hd20
              exact classes_prove_tail_wp E (P.congr_fuel fuel1 (hu3_s.mv_eq.trans hu2.mv_eq.symm))
                hu3_s hncls_pos hncls hpart3 ha_bd hc_bd hc_eq3 (by rw [hws1_eq1]; exact hgva2)
                (by rw [hws1_eq1]; exact hgvc2) hpol_disj hsem1 hent1 hms_s _
                ⟨C.hk_ref, C.hk_unl, C.hk_nxt⟩ (fun vs' m' hu' hnc' hpart' hsb' hce' hm' =>
                  hJu1 _ ⟨_, vs', hu', hnc', hpart', hsb', hce', hm'⟩))

private theorem classes_prove_wp {Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R h pht_next pht_merged
    k_ptr assump_ptr kvals fl eqb heads ws1 pols ncls rbit neq a c gv_a gv_c vs m}
    (E : ClsEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (P : ClsPtrs h vs pht_next pht_merged k_ptr assump_ptr kvals fl eqb heads ws1 pols)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq) (hncls_pos : 0 < ncls.toNat)
    (hncls : ncls.toNat ≤ h.max_vars.toNat)
    (hpart : SweepPartitionOk nv.toNat ncls.toNat vs.scratch_buf vs.shrink_stk)
    (ha_bd : a.toNat < nv.toNat) (hc_bd : c.toNat < nv.toNat)
    (hc_eq : vs.scratch_buf[swpPhtNext + a.toNat]?.getD 0xFFFFFFFF#32 = c)
    (hgva : vs.work_stk1[a.toNat]?.getD 0#32 = gv_a)
    (hgvc : vs.work_stk1[c.toNat]?.getD 0#32 = gv_c)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m) {k_ref k_nxt k_unl}
    (C : ClsCont (Γ := Γ) (Q := Q) (X := X) (F0 := F0) (F_cur := F_cur) (h₀ := h₀) (hp := hp)
      (nv := nv) (vs₀ := vs₀) (R := R) rbit neq ncls a c h.scratch_buf k_ref k_nxt k_unl) :
    wp Γ Q X (swClsProveAst k_ref k_nxt k_unl hp pht_next pht_merged k_ptr assump_ptr kvals fl eqb
      pols tlim nv ncls rbit neq a c gv_a gv_c) m := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hmv_le : L.maxV ≤ 8192 := (sweep_maxV_bounds hu.cone.scr_ge).2.1
  have hnv_L : nv.toNat ≤ L.maxV := hu.cone.nv_le_maxV
  have hswp_k6 : swpPhtNext + nv.toNat ≤ L.k6Base := by
    dsimp only [swpPhtNext, KittenLayout.k6Base]; omega
  have ha_lt_k6 : swpPhtNext + a.toNat < L.k6Base := by
    dsimp only [swpPhtNext, KittenLayout.k6Base]; omega
  have hlen_mc : vs.min_clr.length = h.max_vars.toNat := hu.lens .min_clr (by decide)
  have hnv_cv := hu.cone.nv_le_cv; have hcv_le := hu.bounds.dense.cur_vars_le
  have ha_mc : a.toNat < vs.min_clr.length := by omega
  have hc_mc : c.toNat < vs.min_clr.length := by omega
  have hpa_lt : (vs.min_clr[a.toNat] &&& 1#32).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hpc_lt : (vs.min_clr[c.toNat] &&& 1#32).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  let pol := (vs.min_clr[a.toNat] &&& 1#32) ^^^ (vs.min_clr[c.toNat] &&& 1#32)
  have hpol_lt : pol.toNat < 2 := by
    change ((vs.min_clr[a.toNat] &&& 1#32) ^^^ (vs.min_clr[c.toNat] &&& 1#32)).toNat < 2
    rw [BitVec.toNat_xor]; exact Nat.xor_lt_two_pow (n := 1) hpa_lt hpc_lt
  have hpol_disj : pol = 0#32 ∨ pol = 1#32 := by
    rcases (by omega : pol.toNat = 0 ∨ pol.toNat = 1) with h0 | h1
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq h1)
  have h_after : wp Γ Q X (Expr.group (sig := [[i32]]) (fun _Jfa => Blocks.cons (fun pfa =>
      Expr.group (sig := [[i32]]) (fun _Jfc => Blocks.cons (fun pfc =>
        Expr.group (sig := [[]]) (fun _Jrf => Blocks.cons (fun _ => k_ref ncls rbit) Blocks.nil)
          fun Jrf => Expr.call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
            (Arg.var hp, Arg.var pfa.1, ()) fun ok1 => Expr.jnz (Arg.var ok1.1) (Expr.jump Jrf.1 ())
            (Expr.call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
              (Arg.var hp, Arg.var pfc.1, ()) fun ok2 => Expr.jnz (Arg.var ok2.1)
              (Expr.jump Jrf.1 ()) (swClsSolveStageAst k_ref k_nxt k_unl hp pht_next pht_merged
                k_ptr assump_ptr fl eqb tlim nv ncls rbit neq a c gv_a gv_c pol)))
        Blocks.nil) fun Jfc => swClsLitFlipValAst Jfc.1 kvals c) Blocks.nil) fun Jfa =>
      swClsLitFlipValAst Jfa.1 kvals a) m := by
    refine wp_join_state1 (t := i32) (fun x => x) (fun pfa m' => m = m' ∧ pfa.toNat < 2 * nv.toNat)
      ?_ ?_
    · intro _Jfa pfa _ ⟨rfl, hpfa_lt⟩; rw [Blocks.get_here]; dsimp only
      refine wp_join_state1 (t := i32) (fun x => x)
        (fun pfc m' => m = m' ∧ pfc.toNat < 2 * nv.toNat) ?_ ?_
      · intro _Jfc pfc _ ⟨rfl, hpfc_lt⟩; rw [Blocks.get_here]; dsimp only
        refine wp_join0 (fun m' => ∃ vs', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit neq ∧
          SweepPartitionOk nv.toNat ncls.toNat vs'.scratch_buf vs'.shrink_stk ∧
          (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m') ?_ ?_
        · intro _Jrf _ ⟨vs', hu', hpart', hm'⟩
          rw [Blocks.get_here]; exact C.hk_ref vs' _ hu' hncls hpart' hm'
        · intro _Jrf hJrf
          refine classes_flip_wp E.hFlip hu (a_lit := Arg.var pfa) hpfa_lt hm _
            fun ok1 vs1 m1 hu1 hpre1 hsstk1 hm1 => ?_
          have hpart1 : SweepPartitionOk nv.toNat ncls.toNat vs1.scratch_buf vs1.shrink_stk := by
            rw [hsstk1]; exact sweepPartitionOk_of_prefix hpart hswp_k6 hpre1
          cases ok1
          · set_option maxRecDepth 4096 in sym => (fstep; ftactic =>
              refine classes_flip_wp E.hFlip hu1 (a_lit := Arg.var pfc) hpfc_lt hm1 _
                fun ok2 vs2 m2 hu2 hpre2 hsstk2 hm2 => ?_
              have hpart2 : SweepPartitionOk nv.toNat ncls.toNat vs2.scratch_buf
                  vs2.shrink_stk := by
                rw [hsstk2]; exact sweepPartitionOk_of_prefix hpart1 hswp_k6 hpre2
              cases ok2
              · have hc_eq2 : vs2.scratch_buf[swpPhtNext + a.toNat]?.getD 0xFFFFFFFF#32 = c := by
                  rw [hpre2 _ ha_lt_k6, hpre1 _ ha_lt_k6]; exact hc_eq
                have hgva2 : vs2.work_stk1[a.toNat]?.getD 0#32 = gv_a := by
                  rw [hu2.ws1_eq.trans hu.ws1_eq.symm]; exact hgva
                have hgvc2 : vs2.work_stk1[c.toNat]?.getD 0#32 = gv_c := by
                  rw [hu2.ws1_eq.trans hu.ws1_eq.symm]; exact hgvc
                set_option maxRecDepth 4096 in sym => (fstep; ftactic =>
                  exact classes_prove_solve_stage_wp E (P.congr_scr (hu2.mv_eq.trans hu.mv_eq.symm))
                    hu2 hncls_pos hncls hpart2 ha_bd hc_bd hpol_disj hc_eq2 hgva2 hgvc2 hm2 C)
              · set_option maxRecDepth 8192 in sym => (fstep; fstep; ftactic =>
                  exact hJrf _ ⟨vs2, hu2, hpart2, hm2⟩))
          · set_option maxRecDepth 8192 in sym => (fstep; fstep; ftactic =>
              exact hJrf _ ⟨vs1, hu1, hpart1, hm1⟩)
      · intro _Jfc hJfc
        exact classes_lit_flip_val_wp hu P.k_p P.kv_p hc_bd hm fun pv hpv => hJfc pv m ⟨rfl, hpv⟩
    · intro _Jfa hJfa
      exact classes_lit_flip_val_wp hu P.k_p P.kv_p ha_bd hm fun pv hpv => hJfa pv m ⟨rfl, hpv⟩
  rw [ArrSet.extract (a := .min_clr) (by decide)] at hm; dsimp only [arrAtom] at hm
  rw [P.pols_p]; set_option maxRecDepth 4096 in sym => (fsteps_nogrp; ftactic => exact h_after)

private theorem classes_exit_wp {Γ Q X F0 F_cur h₀} {h : FullHdr} {hp : BitVec 64}
    {nv rbit neq : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hQ : ClassesPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m) : wp Γ Q X (swClsExitAst hp) m := by
  refine wp_join_state1 (t := i64) (fun x => x) (fun r m' => m' = m ∧ (r = 1#64 ∨ r = 20#64) ∧
    (r = 1#64 → h.inconsistent = 0#64) ∧ (r = 20#64 → h.inconsistent ≠ 0#64)) ?_ ?_
  · intro _Js r mr ⟨hmr, hd, h1, hne1⟩; rw [Blocks.get_here]; dsimp only; subst hmr
    sym => (fstep; ftactic => exact classes_ret_from_inv Q hQ hu r hd h1 hne1 hm)
  · intro _Js hJs
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨rfl, Or.inr rfl, fun he => absurd he (by decide), fun _ => by assumption⟩
      · ftactic => exact ⟨rfl, Or.inl rfl, fun _ => by assumption, fun he => absurd he (by decide)⟩

private theorem classes_loop_body_inner_wp {Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R}
    {h : FullHdr} {pht_next pht_merged k_ptr assump_ptr kvals fl eqb heads ws1 pols : BitVec 64}
    {rbit ncls neq steps a c gv_a gv_c : BitVec 32} {vs : ArrVals} {m : Mem 64}
    (E : ClsEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (P : ClsPtrs h vs pht_next pht_merged k_ptr assump_ptr kvals fl eqb heads ws1 pols)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq) (hncls_pos : 0 < ncls.toNat)
    (hncls : ncls.toNat ≤ h.max_vars.toNat)
    (hpart : SweepPartitionOk nv.toNat ncls.toNat vs.scratch_buf vs.shrink_stk)
    (ha_bd : a.toNat < nv.toNat) (hc_bd : c.toNat < nv.toNat)
    (hc_eq : vs.scratch_buf[swpPhtNext + a.toNat]?.getD 0xFFFFFFFF#32 = c)
    (hgva : vs.work_stk1[a.toNat]?.getD 0#32 = gv_a)
    (hgvc : vs.work_stk1[c.toNat]?.getD 0#32 = gv_c) (hsteps_pos : 0 < steps.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m) (J_loop : Cont [i32, i32, i32, i32])
    (hJ_loop : ∀ (rb' nc' nq' stp' : BitVec 32) {h' : FullHdr} vs' m',
      stp'.toNat < steps.toNat → ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' rb' nq' →
      nc'.toNat ≤ h'.max_vars.toNat → SweepPartitionOk nv.toNat nc'.toNat vs'.scratch_buf
        vs'.shrink_stk →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
        J_loop (rb', nc', nq', stp', ()) m') :
    wp Γ Q X (swClsLoopInnerAst J_loop hp pht_next pht_merged k_ptr assump_ptr kvals fl eqb pols
      tlim nv rbit ncls neq (steps - 1) a c gv_a gv_c) m := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hscr_ge := hu.cone.scr_ge; have hscr_lt := hu.bounds.scratch_cap_lt
  have ⟨hpm64, _⟩ := classes_pm_base_toNat L (sweep_layout_valid hscr_ge hscr_lt)
    (sweep_maxV_bounds hscr_ge).2.1
  have hlen_s : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hlen_fl : vs.flags.length = h.max_vars.toNat := hu.lens .flags (by decide)
  have hpm_k6 := (classes_k6_scr_le h vs.scratch_buf.length nv.toNat hscr_ge hscr_lt
    hlen_s).2 hu.cone.nv_le_maxV
  have hk_scr := (classes_k6_scr_le h vs.scratch_buf.length nv.toNat hscr_ge hscr_lt hlen_s).1
  have hpm_a : (BitVec.setWidth 64 (1280#32 + L.mv32)).toNat + a.toNat < vs.scratch_buf.length :=
    by rw [hpm64]; dsimp only [L, KittenLayout.phtMerged, KittenLayout.k6Base] at *; omega
  have hpm_c : (BitVec.setWidth 64 (1280#32 + L.mv32)).toNat + c.toNat < vs.scratch_buf.length :=
    by rw [hpm64]; dsimp only [L, KittenLayout.phtMerged, KittenLayout.k6Base] at *; omega
  have hgv_a_cv : gv_a.toNat < h.cur_vars.toNat := by
    have h1 := hu.cone.cone_lt a.toNat ha_bd; rwa [hgva] at h1
  have hgv_c_cv : gv_c.toNat < h.cur_vars.toNat := by
    have h1 := hu.cone.cone_lt c.toNat hc_bd; rwa [hgvc] at h1
  have hcv_le := hu.bounds.dense.cur_vars_le
  have hle_st : (1#32 : BitVec 32) ≤ steps := BitVec.le_def.mpr hsteps_pos
  have hsub_st : (steps - 1 : BitVec 32).toNat = steps.toNat - 1 := by
    change (steps - 1#32).toNat = _; rw [BitVec.toNat_sub_of_le hle_st]; rfl
  refine wp_join0 (fun m' => m' = m) ?_ ?_
  · intro _J_u _ rfl; rw [Blocks.get_here]
    exact classes_unlink_continue_wp hu hncls_pos hncls hpart P.pht_n ha_bd hc_bd hc_eq hm _
      fun nc' vs' m' hu' hnc' hpart' hm' => C0HeadStep.head_wp_jump rfl rfl
        (hJ_loop rbit nc' neq (steps - 1) vs' m' (by rw [hsub_st]; omega) hu' hnc' hpart' hm')
  · intro J_u hJ_u
    have hC : ClsCont (Γ := Γ) (Q := Q) (X := X) (F0 := F0) (F_cur := F_cur) (h₀ := h₀)
        (hp := hp) (nv := nv) (vs₀ := vs₀) (R := R) rbit neq ncls a c h.scratch_buf
        (fun nc' rb' => swClsRefineAst (fun nc'' rb'' => Expr.jump J_loop (Arg.var rb'',
          Arg.var nc'', Arg.var neq, Arg.var (steps - 1), ())) hp nv nc' rb')
        (fun nc' eq' => Expr.jump J_loop (Arg.var rbit, Arg.var nc', Arg.var eq',
          Arg.var (steps - 1), ()))
        (fun nc' => swClsUnlinkAst (fun nc'' => Expr.jump J_loop (Arg.var rbit, Arg.var nc'',
          Arg.var neq, Arg.var (steps - 1), ())) pht_next nv nc' a c) :=
      ⟨fun {h'} vs' m' hu' hnc' hpart' hm' => classes_refine_continue_wp E.hSig E.hRefPart hu' hnc'
          hpart' hm' _ fun nc'' rb'' vs'' m'' hu'' hnc'' hpart'' hm'' => C0HeadStep.head_wp_jump
            rfl rfl (hJ_loop rb'' nc'' neq (steps - 1) vs'' m'' (by rw [hsub_st]; omega) hu'' hnc''
            hpart'' hm''),
        fun {h'} vs' m' hu' hnc' hpart' hsb' hce' hm' => classes_unlink_continue_wp hu' hncls_pos
          hnc' hpart' (hsb'.symm ▸ P.pht_n) ha_bd hc_bd hce' hm' _ fun nc'' vs'' m'' hu'' hnc''
            hpart'' hm'' => C0HeadStep.head_wp_jump rfl rfl (hJ_loop rbit nc'' neq (steps - 1)
            vs'' m'' (by rw [hsub_st]; omega) hu'' hnc'' hpart'' hm''),
        fun nc' eq' h' vs' m' hu' hnc' hpart' hm' => C0HeadStep.head_wp_jump rfl rfl (hJ_loop rbit
          nc' eq' (steps - 1) vs' m' (by rw [hsub_st]; omega) hu' hnc' hpart' hm')⟩
    have hprove := classes_prove_wp E P hu hncls_pos hncls hpart ha_bd hc_bd hc_eq hgva hgvc hm hC
    rw [ArrSet.extract (a := .scratch_buf) (by decide), ArrSet.extract (a := .flags) (by decide)]
      at hm; dsimp only [arrAtom] at hm
    rw [P.pht_m, P.fl_p]; set_option maxRecDepth 4096 in sym =>
    · fstep; fstep; fstep; fstep; fstep; fstep
      · ftactic => exact C0HeadStep.head_wp_jump rfl rfl (hJ_u _ rfl)
      · fstep; fstep; fstep; fstep; fstep; fstep
        · ftactic => exact C0HeadStep.head_wp_jump rfl rfl (hJ_u _ rfl)
        · fstep; fstep; fstep; fstep; fstep; fstep; fstep
          · ftactic => exact C0HeadStep.head_wp_jump rfl rfl (hJ_u _ rfl)
          · fstep; fstep; fstep; fstep; fstep; fstep; fstep
            · ftactic => exact C0HeadStep.head_wp_jump rfl rfl (hJ_u _ rfl)
            · ftactic => rw [← P.pht_m, ← P.fl_p]; exact hprove

private theorem classes_loop_body_wp {Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R}
    {h : FullHdr} {pht_next pht_merged k_ptr assump_ptr kvals fl eqb heads ws1 pols : BitVec 64}
    {rbit ncls neq steps : BitVec 32} {vs : ArrVals} {m : Mem 64}
    (E : ClsEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (P : ClsPtrs h vs pht_next pht_merged k_ptr assump_ptr kvals fl eqb heads ws1 pols)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hncls : ncls.toNat ≤ h.max_vars.toNat)
    (hpart : SweepPartitionOk nv.toNat ncls.toNat vs.scratch_buf vs.shrink_stk)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m) (J_loop : Cont [i32, i32, i32, i32])
    (hJ_loop : ∀ (rb' nc' nq' stp' : BitVec 32) {h' : FullHdr} vs' m',
      stp'.toNat < steps.toNat → ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' rb' nq' →
      nc'.toNat ≤ h'.max_vars.toNat → SweepPartitionOk nv.toNat nc'.toNat vs'.scratch_buf
        vs'.shrink_stk →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
        J_loop (rb', nc', nq', stp', ()) m') :
    wp Γ Q X (swClsLoopBodyAst J_loop hp pht_next pht_merged k_ptr assump_ptr kvals fl eqb heads
      ws1 pols tlim nv rbit ncls neq steps) m := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hscr_ge := hu.cone.scr_ge; have hscr_lt := hu.bounds.scratch_cap_lt
  have ⟨hk64, _⟩ := classes_k6_base_toNat L (sweep_layout_valid hscr_ge hscr_lt)
    (sweep_maxV_bounds hscr_ge).2.1
  have hlen_s : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hlen_hs : vs.shrink_stk.length = h.max_vars.toNat := hu.lens .shrink_stk (by decide)
  have hlen_ws1 : vs.work_stk1.length = 2 * h.max_vars.toNat := hu.lens .work_stk1 (by decide)
  have hlen_fl : vs.flags.length = h.max_vars.toNat := hu.lens .flags (by decide)
  have ⟨hk_scr, _⟩ := classes_k6_scr_le h vs.scratch_buf.length nv.toNat hscr_ge hscr_lt hlen_s
  have hk11 : (BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1)).toNat + 11 <
      vs.scratch_buf.length := by rw [hk64]; dsimp only [L, KittenLayout.k6Base] at hk_scr ⊢; omega
  have hnv_cv := hu.cone.nv_le_cv; have hcv_le := hu.bounds.dense.cur_vars_le
  have hnv_L : nv.toNat ≤ L.maxV := hu.cone.nv_le_maxV
  refine wp_join0 (fun m' => m' = m) ?_ ?_
  · intro _J_ex _ rfl; rw [Blocks.get_here]; exact classes_exit_wp E.hQ hu hm
  · intro J_ex hJ_ex
    have hm4 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        array (t := i32) h.shrink_stk vs.shrink_stk ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
        array (t := i32) h.flags vs.flags ⋆ ArrSet h [.values, .min_clr, .watch_vec, .arena,
          .watch_stk, .wsort, .work_stk2, .sim_sig] vs ⋆ R) m := by
      rw [sweepClasses_carve4 h vs] at hm; exact sep_cast hm (by ac_rfl)
    have hrest : ∀ {m'}, (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        array (t := i32) h.shrink_stk vs.shrink_stk ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
        array (t := i32) h.flags vs.flags ⋆ ArrSet h [.values, .min_clr, .watch_vec, .arena,
          .watch_stk, .wsort, .work_stk2, .sim_sig] vs ⋆ R) m' →
        (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m' := by
      intro m' hm'; rw [sweepClasses_carve4 h vs]; exact sep_cast hm' (by ac_rfl)
    clear hm; rw [P.pht_n, P.k_p, P.heads_p, P.ws1_p]; set_option maxRecDepth 4096 in
    sym => fsteps_nogrp <;> (ftactic => first | rfl | (
      have hncls_pos : 0 < ncls.toNat := by assumption
      have hsteps_pos : 0 < steps.toNat := by assumption
      have hsub_nc : (ncls - 1#32 : BitVec 32).toNat = ncls.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le ((BitVec.le_def (x := 1#32)).mpr hncls_pos)]; rfl
      have hsub_st : (steps - 1 : BitVec 32).toNat = steps.toNat - 1 := by
        change (steps - 1#32).toNat = _
        rw [BitVec.toNat_sub_of_le ((BitVec.le_def (x := 1#32)).mpr hsteps_pos)]; rfl
      have ha_lt_nv : vs.shrink_stk[(ncls - 1#32).toNat].toNat < nv.toNat := by
        have h1 := hpart.2.2 (ncls.toNat - 1) (by omega); rw [← hsub_nc] at h1
        rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
      have hswp_a_lt : vs.shrink_stk[(ncls - 1#32).toNat].toNat + 1280 < vs.scratch_buf.length :=
        by dsimp only [L] at hnv_L; omega
      sym => (fsteps_nogrp <;> ftactic => first
        | exact hJ_loop rbit (ncls - 1#32) neq (steps - 1) vs m (by rw [hsub_st]; omega)
            hu (by rw [hsub_nc]; omega) (hsub_nc ▸ sweepPartitionOk_pop hpart) (hrest hm4)
        | (have hidx_eq : (2 ^ 32 - 1 % 2 ^ 32 + ncls.toNat) % 2 ^ 32 = (ncls - 1#32).toNat := by
             rw [hsub_nc]; omega
           have hc_lt_nv : (vs.scratch_buf[vs.shrink_stk[(ncls - 1#32).toNat].toNat +
               1280]).toNat < nv.toNat := by
             have hs_lt : (ncls - 1#32).toNat < vs.shrink_stk.length := by rw [hsub_nc]; omega
             have hs_eq : vs.shrink_stk[(2 ^ 32 - 1 % 2 ^ 32 + ncls.toNat) % 2 ^ 32]'(by
                 rw [hidx_eq]; exact hs_lt) = vs.shrink_stk[(ncls - 1#32).toNat] := Option.some.inj
               (by rw [← List.getElem?_eq_getElem (hidx_eq.symm ▸ hs_lt),
                 ← List.getElem?_eq_getElem hs_lt, hidx_eq])
             have hsc_lt : vs.shrink_stk[(2 ^ 32 - 1 % 2 ^ 32 + ncls.toNat) % 2 ^ 32].toNat +
                 1280 < vs.scratch_buf.length := by rw [hs_eq]; exact hswp_a_lt
             have hc_eq' : vs.scratch_buf[vs.shrink_stk[(2 ^ 32 - 1 % 2 ^ 32 + ncls.toNat) %
                 2 ^ 32].toNat + 1280] = vs.scratch_buf[vs.shrink_stk[(ncls - 1#32).toNat].toNat +
                 1280] := Option.some.inj (by rw [← List.getElem?_eq_getElem hsc_lt,
                   ← List.getElem?_eq_getElem hswp_a_lt, hs_eq])
             rw [← hc_eq']; exact Nat.lt_of_not_ge hc
           have hc_eq : vs.scratch_buf[swpPhtNext +
               vs.shrink_stk[(ncls - 1#32).toNat].toNat]?.getD 0xFFFFFFFF#32 =
               vs.scratch_buf[vs.shrink_stk[(ncls - 1#32).toNat].toNat + 1280] := by
             change vs.scratch_buf[1280 +
               vs.shrink_stk[(ncls - 1#32).toNat].toNat]?.getD 0xFFFFFFFF#32 = _
             rw [Nat.add_comm 1280 _, List.getElem?_eq_getElem hswp_a_lt, Option.getD_some]
           have hgva : vs.work_stk1[vs.shrink_stk[(ncls - 1#32).toNat].toNat]?.getD 0#32 =
               vs.work_stk1[vs.shrink_stk[(ncls - 1#32).toNat].toNat] := by
             rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
           have hgvc : vs.work_stk1[(vs.scratch_buf[vs.shrink_stk[(ncls - 1#32).toNat].toNat +
               1280]).toNat]?.getD 0#32 = vs.work_stk1[(vs.scratch_buf[vs.shrink_stk[(ncls -
               1#32).toNat].toNat + 1280]).toNat] := by
             rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
           have hinner := classes_loop_body_inner_wp E P hu hncls_pos hncls hpart ha_lt_nv hc_lt_nv
             hc_eq hgva hgvc hsteps_pos (hrest hm4) J_loop hJ_loop
           clear hm4; sym => (fsteps_nogrp; ftactic => rw [← P.pht_n, ← P.k_p]; exact hinner)))))

private theorem classes_main_wp {Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R}
    {h : FullHdr} {pht_next pht_merged k_ptr assump_ptr kvals fl eqb heads ws1 pols : BitVec 64}
    {rbit0 ncls0 steps0 : BitVec 32} {vs : ArrVals} {m : Mem 64}
    (E : ClsEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (P : ClsPtrs h vs pht_next pht_merged k_ptr assump_ptr kvals fl eqb heads ws1 pols)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit0 0#32)
    (hncls0 : ncls0.toNat ≤ h.max_vars.toNat)
    (hpart0 : SweepPartitionOk nv.toNat ncls0.toNat vs.scratch_buf vs.shrink_stk)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m) :
    wp Γ Q X (swClsLoopAst hp pht_next pht_merged k_ptr assump_ptr kvals fl eqb heads ws1 pols
      tlim nv rbit0 ncls0 steps0) m := by
  unfold swClsLoopAst
  refine wp_while_state (ts := [i32, i32, i32, i32]) (fun st : BitVec 32 × BitVec 32 ×
      BitVec 32 × BitVec 32 × FullHdr × ArrVals => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()))
    (fun st => st.2.2.2.1.toNat) (fun (rb, nc, nq, _stp, hm, vsm) mm =>
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ hm vsm rb nq ∧ nc.toNat ≤ hm.max_vars.toNat ∧
      SweepPartitionOk nv.toNat nc.toNat vsm.scratch_buf vsm.shrink_stk ∧
      (Eq (hm.At hp) ⋆ ArrSet hm sweepClassesArrs vsm ⋆ R) mm) ?_ ?_
  · intro _ hJl
    sym => (fstep; ftactic => exact hJl (rbit0, ncls0, 0#32, steps0, h, vs) m ⟨hu, hncls0,
      hpart0, hm⟩)
  · rintro J_l ⟨rb, nc, nq, stp, hm_cur, vs_cur⟩ m_cur ⟨hu_c, hnc_c, hpart_c, hm_c⟩ hJl
    rw [Blocks.get_here]; dsimp only
    exact classes_loop_body_wp E (P.congr_cfg (hu.fr.hdr.cfg.symm.trans hu_c.fr.hdr.cfg)
      (hu.mv_eq.trans hu_c.mv_eq.symm)) hu_c hnc_c hpart_c hm_c J_l
      (fun rb' nc' nq' stp' h' vs' m' hlt hu' hnc' hpart' hm' =>
        hJl (rb', nc', nq', stp', h', vs') m' hlt ⟨hu', hnc', hpart', hm'⟩)

private theorem classes_top_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {h : FullHdr} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp tlim : BitVec 64} {nv rbit_in : BitVec 32} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hBuild : Γ.Has "kissat_sweep_build_partition_table" sweepBuildPhtSpec)
    (hExt : Γ.Has "kissat_sweep_extract_partition_table" sweepExtractPhtSpec)
    (E : ClsEnv Γ Q X F0 F_cur h hp tlim nv vs R) (hkh : SweepKittenHdr h hp)
    (hl0 : h.cur_level = 0#64)
    (hlens : ArrLensOk h sweepClassesArrs vs) (hext : ExtUnsatSound F0 h.cur_vars.toNat F_cur)
    (hinc : h.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hwat : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk) (hvsd : SweepValsSound F_cur h.cur_vars.toNat vs.values)
    (hcone : SweepConeOk F_cur h vs nv.toNat) (hrbit0 : rbit_in.toNat ≤ 64)
    (hhwm : SweepHwmOk h vs.glue_used vs.scratch_buf)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m) :
    Func.wp Γ kissat_sweep_equivalence_classes_body (hp, nv, rbit_in, tlim, ()) m Q X := by
  have hrfl : kissat_sweep_equivalence_classes_body Val Cont (hp, nv, rbit_in, tlim, ()) =
      swClsTopAst hp nv rbit_in tlim := by set_option maxRecDepth 4096 in rfl
  rw [Func.wp, hrfl]
  let L := kittenLayoutOfCap h.scratch_cap.toNat; let ks := kittenStateOfScratch L vs.scratch_buf
  have hb := hkh.toBounds; have hscr_ge := hcone.scr_ge; have hscr_lt := hb.scratch_cap_lt
  have hL := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hmv_bds := sweep_maxV_bounds hscr_ge
  have hlen_s : vs.scratch_buf.length = h.scratch_cap.toNat := hlens .scratch_buf (by decide)
  have ⟨hk64, hk32⟩ := classes_k6_base_toNat L hL hmv_bds.2.1
  have hk_scr := (classes_k6_scr_le h vs.scratch_buf.length nv.toNat hscr_ge hscr_lt hlen_s).1
  have hk_rd := sweep_scr_k6_read hL (hlen_s.trans hL_scr.symm) hcone.inv
  have hk_bd24 : (BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1)).toNat + 24 <
      vs.scratch_buf.length := by rw [hk64]; dsimp only [L, KittenLayout.k6Base] at hk_scr ⊢; omega
  have hk_bd21 : (BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1)).toNat + 21 <
      vs.scratch_buf.length := by omega
  have hmv_eq : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 := by
    have h2 : L.maxV ≤ 8192 := hmv_bds.2.1
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Proofs.Kitten.kittenLayout_mv32_toNat hL, hmv_bds.2.2, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)])
  unfold swClsTopAst; sym => (fsteps_nogrp; ftactic =>
    c0_hcall hMaxV; dsimp only [kittenMaxVarsSpec]; sym => (fstep; ftactic =>
      have hmv_nat := Proofs.Kitten.kittenLayout_mv32_toNat hL
      have h1 : kittenMaxVars h.scratch_cap.toNat ≤ 8192 := hmv_bds.2.2 ▸ hmv_bds.2.1
      have hmin_mv : 512 ≤ L.mv32.toNat := hmv_nat ▸ hmv_bds.1
      have hnv_mv32 : nv.toNat ≤ L.mv32.toNat := hmv_nat ▸ hcone.nv_le_maxV
      simp only [hmv_eq]; sym => (fsteps_nogrp; ftactic =>
        rw [sweepClasses_carve_scr h vs] at hm; sym => (fsteps_nogrp; ftactic =>
          let scr1 := vs.scratch_buf.set (L.k6Base + 24) 0#32
          obtain ⟨hlen1, _, hks1⟩ := kittenStateOfScratch_set_neq hL (hlen_s.trans hL_scr.symm)
            hcone.inv 0#32
          have hsb1 : (vs.set .scratch_buf scr1).scratch_buf = scr1 := rfl
          have hnv1 : (kittenStateOfScratch L scr1).nv = BitVec.ofNat 32 nv.toNat := by
            rw [hks1]; exact hcone.nv_eq
          have hu1 : ClassesStateInv F0 F_cur h hp nv vs h (vs.set .scratch_buf scr1) rbit_in
              0#32 := ⟨SweepDenseFrame.refl hl0, rfl, rfl, rfl, rfl, Nat.le_refl _, hext, hinc,
            hb, hkh, arrLensOk_set hlens .scratch_buf scr1 (hlen1.trans hL_scr),
            fun a ha => by have hne : a ≠ .scratch_buf := fun he => ha (by subst he; decide)
                           rw [ArrVals.get_set_ne vs hne scr1],
            rfl, rfl, rfl, rfl, rfl, har, hwat, hvsd, sweepConeOk_congr hcone rfl rfl rfl
              (by rw [hsb1, hks1]; exact kittenInv_set_neq 0#32 hcone.inv) (hsb1 ▸ hnv1),
            sweepHwmOk_of_tailEq hhwm rfl (by rw [hsb1, hks1]; exact ⟨rfl, rfl, fun _ _ _ => ⟨rfl,
              rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) ((hsb1 ▸ hnv1).trans hcone.nv_eq.symm), hrbit0,
            by rw [hsb1, hks1], ⟨Nat.zero_le _, fun i hi => by
              simp only [BitVec.toNat_ofNat] at hi; omega⟩, by rw [hsb1, hks1]⟩
          have hkmv_eq : vs.scratch_buf[(1280#32 + L.mv32 <<< 1).toNat + 21] = ks.max_v := by
            have h1 := hk_rd.2.2.2.2.1; rw [List.getElem?_eq_getElem (hk_rd.1 21 (by decide)),
              Option.getD_some] at h1; simpa [hk32] using h1
          refine wp_join_state1 (t := i64) (fun x => x) (fun _ m' => (Eq (h.At hp) ⋆ ArrSet h
            sweepClassesArrs (vs.set .scratch_buf scr1) ⋆ R) m') ?_ ?_
          · intro _Js smask m_sm hm_sm; rw [Blocks.get_here]; dsimp only
            refine classes_build_pht_wp hBuild hu1 hm_sm _ fun vs2 m2 hu2 hpht2 hm2 =>
              classes_extract_pht_wp hExt hu2 hpht2 hm2 _ fun ncls0 vs3 m3 hu3 hncls3 hpart3 hm3 =>
              ?_
            sym => (fsteps_nogrp; ftactic =>
              rw [hkmv_eq, ← hu3.mv_eq]
              exact classes_main_wp E ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hu3 hncls3
                hpart3 hm3)
          · intro _Js hJs; sym => fsteps_nogrp <;> ftactic => first
              | exact sweepClasses_set_scr_mem rfl rfl (by framecalc)
              | exact hJs _ _ (sweepClasses_set_scr_mem rfl rfl (by framecalc))))))

public theorem kissat_sweep_equivalence_classes_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hBuild : Γ.Has "kissat_sweep_build_partition_table" sweepBuildPhtSpec)
    (hExt : Γ.Has "kissat_sweep_extract_partition_table" sweepExtractPhtSpec)
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralSpec)
    (hSig : Γ.Has "kissat_sweep_refine_signatures" sweepRefineSigSpec)
    (hRefPart : Γ.Has "kissat_sweep_refine_partition" sweepRefinePartSpec)
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hAddLive : Γ.Has "kitten_add_live_clause" kittenAddLiveClauseSpec)
    (hRearm : Γ.Has "kissat_sweep_rearm" sweepRearmSpec) :
    ∀ args m Q X, sweepClassesSpec args m Q X →
      Func.wp Γ kissat_sweep_equivalence_classes_body args m Q X := by
  rintro ⟨hp, nv, rbit_in, tlim, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hkh, hl0, hlens, hext, hinc, har,
    hwat, hvsd, hcone, hrbit0, hhwm, hm, hQ⟩
  exact classes_top_wp hMaxV hBuild hExt ⟨hQ, hFlip, hSig, hRefPart, hSolve, hAddLive, hRearm⟩
    hkh hl0 hlens hext hinc har hwat hvsd hcone hrbit0 hhwm hm

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
