/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.PartHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.DriverHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2SaveCore
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SimHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# Shared State Invariants & Helpers for `kissat_sweep_equivalence_classes`
(`Proofs.Sweep.ClassesHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Kitten LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Sweep LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
  LeanQbe.T.Examples.Kissat.Proofs.Common
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

c0_arr_set_lens!

/-! ## 1. Loop State Invariant, Partition Compaction, & Pure Helpers -/

public structure ClassesEnv (Γ : Env) (Q : Post [i64]) (X : XPost) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (h₀ : FullHdr) (hp tlim : BitVec 64) (nv : BitVec 32)
    (vs₀ : ArrVals) (R : Mem 64 → Prop) : Prop where
  hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    let L' := kittenLayoutOfCap h'.scratch_cap.toNat
    let ks' := kittenStateOfScratch L' vs'.scratch_buf
    SweepDenseFrame h₀ h' → h'.cur_vars = h₀.cur_vars → h'.fuel.toNat ≤ h₀.fuel.toNat →
    SweepHdrBounds h' → SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepClassesArrs vs' →
    (∀ a : ArrayFieldTag, a ∉ sweepClassesArrs → vs' a = vs₀ a) →
    vs'.work_stk1 = vs₀.work_stk1 →
    arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs₀.arena h₀.arena_len.toNat →
    CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
    (∀ i < 64, i ≠ 2 → i ≠ 3 → i ≠ 24 → i ≠ 25 → i ≠ swpGuHwm →
      vs'.glue_used[i]? = vs₀.glue_used[i]?) →
    KittenHwmClean L' (vs'.glue_used[swpGuHwm]?.getD 0#32) ks' →
    (r = 1#64 ∨ r = 20#64) →
    (r = 1#64 → h'.inconsistent = 0#64 ∧
      SweepEqBufOk F_cur h'.cur_vars.toNat vs'.work_stk2 ks'.neq.toNat) →
    (r = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
    (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' → Q (r, ()) m'
  hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec
  hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec
  hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec
  hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec
  hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec
  hAddBin : Γ.Has "kissat_new_binary_clause_raw" Clause.addBinRawSpec
  hSubLit : Γ.Has "kissat_sweep_substitute_literal" sweepElsLitSpec

public structure ClassesStateInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h₀ : FullHdr) (hp : BitVec 64) (nv : BitVec 32) (vs₀ : ArrVals)
    (h' : FullHdr) (vs' : ArrVals) (part_n neq : BitVec 32) : Prop where
  fr : SweepDenseFrame h₀ h'
  cv : h'.cur_vars = h₀.cur_vars
  fuel : h'.fuel.toNat ≤ h₀.fuel.toNat
  bounds : SweepHdrBounds h'
  khdr : SweepKittenHdr h' hp
  dense : SweepDenseInvW F0 F_cur h' vs'
  lens : ArrLensOk h' sweepClassesArrs vs'
  out : ∀ a : ArrayFieldTag, a ∉ sweepClassesArrs → vs' a = vs₀ a
  ws1 : vs'.work_stk1 = vs₀.work_stk1
  refs : arenaClauseRefs vs'.arena h'.arena_len.toNat =
    arenaClauseRefs vs₀.arena h₀.arena_len.toNat
  repr_ok : CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr
  gu_other : ∀ i < 64, i ≠ 2 → i ≠ 3 → i ≠ 24 → i ≠ 25 →
    vs'.glue_used[i]? = vs₀.glue_used[i]?
  cone : SweepConeOk F_cur h' vs' nv.toNat
  hwm : SweepHwmOk h' vs'.glue_used vs'.scratch_buf
  mv_eq : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).max_v =
    (kittenStateOfScratch (kittenLayoutOfCap h₀.scratch_cap.toNat) vs₀.scratch_buf).max_v
  nv_eq : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).nv =
    (kittenStateOfScratch (kittenLayoutOfCap h₀.scratch_cap.toNat) vs₀.scratch_buf).nv
  neq_eq : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).neq = neq
  eqb_ok : SweepEqBufOk F_cur h'.cur_vars.toNat vs'.work_stk2 neq.toNat
  part_ok : SweepPartStackOk
    (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).nv.toNat
    h'.max_vars.toNat part_n.toNat vs'.sim_sig

public theorem classes_finish_post {Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R h vs part_n neq m}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (r : BitVec 64) (hr : r = 1#64 ∨ r = 20#64)
    (hr1 : r = 1#64 → h.inconsistent = 0#64)
    (hr20 : r = 20#64 → h.inconsistent ≠ 0#64)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m) : Q (r, ()) m :=
  E.hQ r h vs m hu.fr hu.cv hu.fuel hu.bounds hu.dense hu.lens hu.out hu.ws1 hu.refs
    hu.repr_ok (fun i hi h2 h3 h24 h25 _ => hu.gu_other i hi h2 h3 h24 h25)
    hu.hwm.1 hr
    (fun he => ⟨hr1 he, by rw [hu.neq_eq]; exact hu.eqb_ok⟩)
    (fun he => ⟨sweepDenseInvW_unsat_of_inconsistent hu.dense (hr20 he), hr20 he⟩)
    hm

private theorem le1280_add2 (a b : Nat) : 1280 ≤ 1280 + a + b := by
  rw [Nat.add_assoc]; exact Nat.le_add_right 1280 _

private theorem sweepConeOk_congr_ge1280 {F_cur : List (List Nat)} {h h' : FullHdr}
    {vs vs' : ArrVals} {nv : Nat}
    (hc : SweepConeOk F_cur h vs nv) (hsc : h'.scratch_cap = h.scratch_cap)
    (hcv : h'.cur_vars = h.cur_vars) (hws : vs'.work_stk1 = vs.work_stk1)
    (hge : ∀ idx, 1280 ≤ idx → vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?)
    (hinv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
      (ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs'.scratch_buf))
    (hnv : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs'.scratch_buf).nv =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv) :
    SweepConeOk F_cur h' vs' nv := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hkext : sweepKExt L vs'.scratch_buf = sweepKExt L vs.scratch_buf := by
    apply List.ext_getElem?; intro j; unfold sweepKExt
    rw [List.getElem?_take, List.getElem?_take]; split
    · rw [List.getElem?_drop, List.getElem?_drop]; exact hge _ (le1280_add2 _ _)
    · rfl
  refine
    { nv_pos := hc.nv_pos
      nv_le_maxV := hsc ▸ hc.nv_le_maxV
      nv_le_cv := hcv ▸ hc.nv_le_cv
      ks_nv_le_cv := by rw [hsc, hcv, hnv]; exact hc.ks_nv_le_cv
      cone_lt := fun i hi => by rw [hws, hcv]; exact hc.cone_lt i hi
      cone_nodup := fun i hi j hj hne => by rw [hws]; exact hc.cone_nodup i hi j hj hne
      kimp_ok := fun i hi => by
        dsimp only
        rw [hsc, hws, hge (1280 + i) (Nat.le_add_right 1280 i), hnv]
        rcases hc.kimp_ok i hi with hff | ⟨hlt, heq⟩
        · exact Or.inl hff
        · refine Or.inr ⟨hlt, ?_⟩; rw [hge _ (le1280_add2 _ _)]; exact heq
      kext_lt := fun ki hki => by
        rw [hsc] at hki ⊢; rw [hnv] at hki
        rw [hcv, hge _ (le1280_add2 _ _)]; exact hc.kext_lt ki hki
      kext_nodup := fun a ha b hb hne => by
        rw [hsc] at ha hb ⊢; rw [hnv] at ha hb
        rw [hge _ (le1280_add2 _ _), hge _ (le1280_add2 _ _)]
        exact hc.kext_nodup a ha b hb hne
      scr_ge := hsc ▸ hc.scr_ge
      inv := by rw [hsc, hkext, hnv]; exact hinv }

private theorem classes_kittenState_drop_eq {L : KittenLayout} {scr scr' : List (BitVec 32)}
    (hge : ∀ idx, 1280 ≤ idx → scr'[idx]? = scr[idx]?) :
    kittenStateOfScratch L scr' = kittenStateOfScratch L scr := by
  have hdrop : scr'.drop L.k6Base = scr.drop L.k6Base := by
    apply List.ext_getElem?; intro j
    rw [List.getElem?_drop, List.getElem?_drop]
    exact hge (L.k6Base + j) (le1280_add2 (2 * L.maxV) j)
  unfold kittenStateOfScratch; rw [hdrop]

public theorem classes_bv32_lshr1_toNat (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 :=
  Common.bv32_lshr1_toNat x

public theorem classes_compact_inner_step {ks_nv max_vars dst src end_src part_n p q sz : Nat}
    {part0 part : List (BitVec 32)}
    (hp0 : SweepPartU32Ok ks_nv max_vars part_n part0)
    (hp_le : p < end_src) (hend_lt : end_src < part_n) (_hdst_q : dst ≤ q) (_hq_p : q ≤ p)
    (hlen : part.length = 2 * max_vars)
    (htail : ∀ i, p ≤ i → part[i]? = part0[i]?)
    (hne_seg : ∀ i, src ≤ i → i < end_src → part0[i]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (hsrc_le : src ≤ p)
    (hval : ∀ i < q, part[i]?.getD 0#32 = 0xFFFFFFFF#32 ∨ (part[i]?.getD 0#32).toNat < 2 * ks_nv)
    (hnonsent : ∀ i, dst ≤ i → i < q → part[i]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (horig : ∀ i < q, part[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
      ∃ k < p, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧ part[i]?.getD 0#32 = part0[k]?.getD 0#32)
    (hnd : ∀ i < q, ∀ j < q, i ≠ j →
      part[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 → part[j]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
      (part[i]?.getD 0#32).toNat / 2 ≠ (part[j]?.getD 0#32).toNat / 2)
    (_hsz : sz = (end_src - p) + (q - dst)) :
    let lit := part[p]?.getD 0#32
    let part' := part.set q lit
    lit = part0[p]?.getD 0#32 ∧ lit ≠ 0xFFFFFFFF#32 ∧ lit.toNat < 2 * ks_nv ∧
    part'.length = 2 * max_vars ∧
    (∀ i, p + 1 ≤ i → part'[i]? = part0[i]?) ∧
    (∀ i < q + 1, part'[i]?.getD 0#32 = 0xFFFFFFFF#32 ∨ (part'[i]?.getD 0#32).toNat < 2 * ks_nv) ∧
    (∀ i, dst ≤ i → i < q + 1 → part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32) ∧
    (∀ i < q + 1, part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
      ∃ k < p + 1, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
        part'[i]?.getD 0#32 = part0[k]?.getD 0#32) ∧
    (∀ i < q + 1, ∀ j < q + 1, i ≠ j →
      part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 → part'[j]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
      (part'[i]?.getD 0#32).toNat / 2 ≠ (part'[j]?.getD 0#32).toNat / 2) := by
  intro lit part'
  have hp_pn : p < part_n := Nat.lt_trans hp_le hend_lt
  have hlit_eq : lit = part0[p]?.getD 0#32 := by dsimp only [lit]; rw [htail p (Nat.le_refl p)]
  have hlit_ne : lit ≠ 0xFFFFFFFF#32 := hlit_eq ▸ hne_seg p hsrc_le hp_le
  have hlit_lt : lit.toNat < 2 * ks_nv := by
    rw [hlit_eq]; exact (hp0.2.1 p hp_pn).elim (absurd · (hlit_eq ▸ hlit_ne)) id
  have hq_lt : q < part.length :=
    hlen.symm ▸ Nat.lt_of_le_of_lt _hq_p (Nat.lt_of_lt_of_le hp_pn hp0.1)
  have hget : ∀ k, part'[k]?.getD 0#32 = if k = q then lit else part[k]?.getD 0#32 := fun k => by
    dsimp only [part']; split
    · next heq => subst heq; rw [List.getElem?_set_self hq_lt, Option.getD_some]
    · next hne => rw [List.getElem?_set_ne (Ne.symm hne)]
  refine ⟨hlit_eq, hlit_ne, hlit_lt, by simp [part', hlen], fun i hi => ?_, fun i hi => ?_,
    fun i hi1 hi2 => ?_, fun i hi hni => ?_, fun i hi j hj hne hni hnj => ?_⟩
  · dsimp only [part']
    rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt _hq_p hi))]
    exact htail i (Nat.le_of_lt hi)
  · rw [hget i]; split
    · exact Or.inr hlit_lt
    · next hne => exact hval i (sweep_lt_of_lt_succ_ne hi hne)
  · rw [hget i]; split
    · exact hlit_ne
    · next hne => exact hnonsent i hi1 (sweep_lt_of_lt_succ_ne hi2 hne)
  · by_cases hiq : i = q
    · rcases hiq with rfl
      rw [hget i]; simp only [↓reduceIte]
      exact ⟨p, Nat.lt_succ_self p, hlit_eq ▸ hlit_ne, hlit_eq⟩
    · rw [hget i] at hni ⊢; simp only [hiq, ↓reduceIte] at hni ⊢
      obtain ⟨k, hk_lt, hk_ne, hk_eq⟩ := horig i (sweep_lt_of_lt_succ_ne hi hiq) hni
      exact ⟨k, Nat.lt_succ_of_lt hk_lt, hk_ne, hk_eq⟩
  · rw [hget i] at hni ⊢; rw [hget j] at hnj ⊢
    by_cases hiq : i = q
    · have hjq : j ≠ q := fun h => hne (hiq.trans h.symm)
      simp only [hiq, hjq, ↓reduceIte] at hni hnj ⊢
      obtain ⟨k, hk_lt, hk_ne, hk_eq⟩ := horig j (sweep_lt_of_lt_succ_ne hj hjq) hnj
      rw [hlit_eq, hk_eq]
      exact hp0.2.2.2.2 p hp_pn k (Nat.lt_trans hk_lt hp_pn) (Nat.ne_of_gt hk_lt)
        (hlit_eq ▸ hlit_ne) hk_ne
    · by_cases hjq : j = q
      · simp only [hiq, hjq, ↓reduceIte] at hni hnj ⊢
        obtain ⟨k, hk_lt, hk_ne, hk_eq⟩ := horig i (sweep_lt_of_lt_succ_ne hi hiq) hni
        rw [hk_eq, hlit_eq]
        exact hp0.2.2.2.2 k (Nat.lt_trans hk_lt hp_pn) p hp_pn (Nat.ne_of_lt hk_lt)
          hk_ne (hlit_eq ▸ hlit_ne)
      · simp only [hiq, hjq, ↓reduceIte] at hni hnj ⊢
        exact hnd i (sweep_lt_of_lt_succ_ne hi hiq) j (sweep_lt_of_lt_succ_ne hj hjq) hne hni hnj

public theorem classes_compact_close_seg {ks_nv max_vars dst end_src part_n q : Nat}
    {part0 part : List (BitVec 32)}
    (hp0 : SweepPartU32Ok ks_nv max_vars part_n part0)
    (hp_dst : SweepPartU32Ok ks_nv max_vars dst part)
    (hdst_ge : dst = 0 ∨ 2 < dst) (hend_lt : end_src < part_n) (hq_end : q ≤ end_src)
    (hsize_ge2 : 2 ≤ q - dst) (hlen : part.length = 2 * max_vars)
    (htail : ∀ i, end_src ≤ i → part[i]? = part0[i]?)
    (hval : ∀ i < q, part[i]?.getD 0#32 = 0xFFFFFFFF#32 ∨ (part[i]?.getD 0#32).toNat < 2 * ks_nv)
    (hnonsent : ∀ i, dst ≤ i → i < q → part[i]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (horig : ∀ i < q, part[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
      ∃ k < end_src, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧ part[i]?.getD 0#32 = part0[k]?.getD 0#32)
    (hnd : ∀ i < q, ∀ j < q, i ≠ j →
      part[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 → part[j]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
      (part[i]?.getD 0#32).toNat / 2 ≠ (part[j]?.getD 0#32).toNat / 2) :
    let part' := part.set q 0xFFFFFFFF#32
    part'.length = 2 * max_vars ∧ q + 1 ≤ end_src + 1 ∧ 2 < q + 1 ∧
    (∀ i, end_src + 1 ≤ i → part'[i]? = part0[i]?) ∧
    SweepPartU32Ok ks_nv max_vars (q + 1) part' ∧
    (∀ i < q + 1, part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
      ∃ k < end_src + 1, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
        part'[i]?.getD 0#32 = part0[k]?.getD 0#32) := by
  intro part'
  have hq_pn : q < part_n := Nat.lt_of_le_of_lt hq_end hend_lt
  have hq_lt : q < part.length := hlen.symm ▸ Nat.lt_of_lt_of_le hq_pn hp0.1
  have hdst_q : dst ≤ q := Nat.le_of_not_lt fun h =>
    absurd (Nat.sub_eq_zero_of_le (Nat.le_of_lt h) ▸ hsize_ge2) (by decide)
  have hd2 : dst + 2 ≤ q := Nat.add_comm 2 dst ▸ (Nat.le_sub_iff_add_le hdst_q).mp hsize_ge2
  have h2q : 2 ≤ q := Nat.le_trans (Nat.le_add_left 2 dst) hd2
  have hq_pos : 0 < q := Nat.lt_of_lt_of_le Nat.zero_lt_two h2q
  have hget : ∀ k, part'[k]?.getD 0#32 = if k = q then 0xFFFFFFFF#32 else part[k]?.getD 0#32 :=
    fun k => by
      dsimp only [part']; split
      · next heq => subst heq; rw [List.getElem?_set_self hq_lt, Option.getD_some]
      · next hne => rw [List.getElem?_set_ne (Ne.symm hne)]
  refine ⟨by simp [part', hlen], Nat.succ_le_succ hq_end, Nat.lt_succ_of_le h2q,
    fun i hi => ?_, ?_, fun i hi hni => ?_⟩
  · dsimp only [part']
    rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt hq_end hi))]
    exact htail i (Nat.le_of_lt hi)
  · refine ⟨Nat.le_trans hq_pn hp0.1, fun i hi => ?_, fun _ => ?_, fun _ i hi hff => ?_,
      fun i hi j hj hne hni hnj => ?_⟩
    · rw [hget i]; split
      · exact Or.inl rfl
      · next hne => exact hval i (sweep_lt_of_lt_succ_ne hi hne)
    · change part'[q]?.getD 0#32 = _; rw [hget q]; simp
    · rw [hget i] at hff
      by_cases hiq : i = q
      · rcases hiq with rfl
        have hm1 : i - 1 < i := Nat.sub_lt hq_pos Nat.zero_lt_one
        have hm2 : i - 2 < i := Nat.sub_lt hq_pos Nat.zero_lt_two
        have hd_m2 : dst ≤ i - 2 := Nat.le_sub_of_add_le hd2
        refine ⟨h2q, ?_, ?_⟩
        · rw [hget (i - 1), ite_eq_right (Nat.ne_of_lt hm1)]
          exact hnonsent (i - 1) (Nat.le_trans hd_m2 (Nat.sub_le_sub_left (by decide) i)) hm1
        · rw [hget (i - 2), ite_eq_right (Nat.ne_of_lt hm2)]
          exact hnonsent (i - 2) hd_m2 hm2
      · rw [ite_eq_right hiq] at hff
        have hi_q : i < q := sweep_lt_of_lt_succ_ne hi hiq
        have hi_dst : i < dst := Nat.lt_of_not_ge fun hge => hnonsent i hge hi_q hff
        rcases hdst_ge with rfl | h2dst
        · exact absurd hi_dst (Nat.not_lt_zero _)
        · have hprev := hp_dst.2.2.2.1 h2dst i hi_dst hff
          have ne1 : i - 1 ≠ q := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi_q)
          have ne2 : i - 2 ≠ q := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le i 2) hi_q)
          refine ⟨hprev.1, ?_, ?_⟩
          · rw [hget (i - 1), ite_eq_right ne1]; exact hprev.2.1
          · rw [hget (i - 2), ite_eq_right ne2]; exact hprev.2.2
    · rw [hget i] at hni ⊢; rw [hget j] at hnj ⊢
      have hiq : i ≠ q := fun h => by subst h; simp at hni
      have hjq : j ≠ q := fun h => by subst h; simp at hnj
      rw [ite_eq_right hiq] at hni ⊢; rw [ite_eq_right hjq] at hnj ⊢
      exact hnd i (sweep_lt_of_lt_succ_ne hi hiq) j (sweep_lt_of_lt_succ_ne hj hjq) hne hni hnj
  · rw [hget i] at hni ⊢; have hiq : i ≠ q := fun h => by subst h; simp at hni
    rw [ite_eq_right hiq] at hni ⊢
    obtain ⟨k, hk_lt, hk_ne, hk_eq⟩ := horig i (sweep_lt_of_lt_succ_ne hi hiq) hni
    exact ⟨k, Nat.lt_succ_of_lt hk_lt, hk_ne, hk_eq⟩

private theorem part_m3_m2_props {ks_nv max_vars part_n : Nat} {part : List (BitVec 32)}
    (hp : SweepPartU32Ok ks_nv max_vars part_n part) (hpart3 : 3 ≤ part_n) :
    let lit := part[part_n - 3]?.getD 0#32; let other := part[part_n - 2]?.getD 0#32
    lit ≠ 0xFFFFFFFF#32 ∧ other ≠ 0xFFFFFFFF#32 ∧
    lit.toNat < 2 * ks_nv ∧ other.toNat < 2 * ks_nv ∧
    lit.toNat / 2 ≠ other.toNat / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, part_n = m + 3 := ⟨part_n - 3, (Nat.sub_add_cancel hpart3).symm⟩
  have h2 : 2 < m + 3 := Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left 3 m)
  have hm2 : m + 2 < m + 3 := Nat.lt_succ_self (m + 2)
  have hm1 : m + 1 < m + 3 := Nat.lt_trans (Nat.lt_succ_self _) hm2
  have hm0 : m < m + 3 := Nat.lt_trans (Nat.lt_succ_self _) hm1
  have hne := hp.2.2.2.1 h2 (m + 2) hm2 (hp.2.2.1 (Nat.lt_trans (by decide) h2))
  exact ⟨hne.2.2, hne.2.1,
    (hp.2.1 m hm0).elim (absurd · hne.2.2) id,
    (hp.2.1 (m + 1) hm1).elim (absurd · hne.2.1) id,
    hp.2.2.2.2 m hm0 (m + 1) hm1 (Nat.ne_of_lt (Nat.lt_succ_self m)) hne.2.2 hne.2.1⟩

private theorem mul2_mod2_div2 (x a : Nat) : (2 * x + a % 2) / 2 = x := by
  have hm := Nat.mod_lt a Nat.zero_lt_two
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ Nat.zero_lt_two, Nat.div_eq_of_lt hm, Nat.zero_add]

public theorem classes_var_ne_exact {ks_nv max_vars part_n : Nat} {part : List (BitVec 32)}
    {L : KittenLayout} {scr : List (BitVec 32)}
    (hp : SweepPartU32Ok ks_nv max_vars part_n part) (hpart3 : 3 ≤ part_n)
    (hscr_len : 1280 + L.maxV + ks_nv ≤ scr.length)
    (hkext_nd : ∀ a < ks_nv, ∀ b < ks_nv, a ≠ b →
      scr[1280 + L.maxV + a]? ≠ scr[1280 + L.maxV + b]?)
    (hkext_lt : ∀ ki < ks_nv, (scr[1280 + L.maxV + ki]?.getD 0#32).toNat < 2 ^ 30) :
    let lit := part[part_n - 3]?.getD 0#32
    let other := part[part_n - 2]?.getD 0#32
    let gv_l := scr[1280 + L.maxV + lit.toNat / 2]?.getD 0#32
    let gv_o := scr[1280 + L.maxV + other.toNat / 2]?.getD 0#32
    let gl := BitVec.ofNat 32 (2 * gv_l.toNat + lit.toNat % 2)
    let go := BitVec.ofNat 32 (2 * gv_o.toNat + other.toNat % 2)
    lit ≠ 0xFFFFFFFF#32 ∧ other ≠ 0xFFFFFFFF#32 ∧
    lit.toNat < 2 * ks_nv ∧ other.toNat < 2 * ks_nv ∧
    gv_l ≠ gv_o ∧ gl.toNat / 2 ≠ go.toNat / 2 ∧ gl ≠ go := by
  intro lit other gv_l gv_o gl go
  obtain ⟨hlit_ne, hoth_ne, hlit_lt, hoth_lt, hdiv_ne⟩ := part_m3_m2_props hp hpart3
  have hld : lit.toNat / 2 < ks_nv := sweep_div2_lt hlit_lt
  have hod : other.toNat / 2 < ks_nv := sweep_div2_lt hoth_lt
  have hl_bd : 1280 + L.maxV + lit.toNat / 2 < scr.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hld _) hscr_len
  have ho_bd : 1280 + L.maxV + other.toNat / 2 < scr.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hod _) hscr_len
  have hgv_ne : gv_l ≠ gv_o := fun heq => by
    apply hkext_nd _ hld _ hod hdiv_ne
    dsimp only [gv_l, gv_o] at heq
    rw [List.getElem?_eq_getElem hl_bd, List.getElem?_eq_getElem ho_bd, Option.getD_some,
      Option.getD_some] at heq
    rw [List.getElem?_eq_getElem hl_bd, List.getElem?_eq_getElem ho_bd, heq]
  have hgl_nat : gl.toNat = 2 * gv_l.toNat + lit.toNat % 2 :=
    Common.bv32_ofNat_toNat (Nat.lt_trans
      (sweep_2mul_lt_of_lt (hkext_lt _ hld) _ (Nat.mod_lt _ Nat.zero_lt_two)) (by decide))
  have hgo_nat : go.toNat = 2 * gv_o.toNat + other.toNat % 2 :=
    Common.bv32_ofNat_toNat (Nat.lt_trans
      (sweep_2mul_lt_of_lt (hkext_lt _ hod) _ (Nat.mod_lt _ Nat.zero_lt_two)) (by decide))
  have hvar_ne : gl.toNat / 2 ≠ go.toNat / 2 := fun heq => by
    rw [hgl_nat, hgo_nat, mul2_mod2_div2, mul2_mod2_div2] at heq
    exact hgv_ne (BitVec.eq_of_toNat_eq heq)
  exact ⟨hlit_ne, hoth_ne, hlit_lt, hoth_lt, hgv_ne, hvar_ne, fun heq => hvar_ne (by rw [heq])⟩

/-! ## 2. `ArrSet` Carve/Merge Helpers & Callee WP Wrappers -/

public theorem sweepClasses_carve_sig (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepClassesArrs vs =
      (array (t := i64) h.sim_sig vs.sim_sig ⋆
       ArrSet h (sweepClassesArrs.filter (· ∉ [.sim_sig])) vs) := by
  rw [ArrSet.carve [.sim_sig] (by decide) sweepClassesArrs_nodup (by decide)]
  change (array64 h.sim_sig vs.sim_sig ⋆ emp) ⋆
    ArrSet h (sweepClassesArrs.filter (· ∉ [.sim_sig])) vs = _
  rw [array64_eq_array, sep_emp]

public theorem sweepClasses_carve_minClr (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepClassesArrs vs =
      (array (t := i32) h.min_clr vs.min_clr ⋆
       ArrSet h (sweepClassesArrs.filter (· ∉ [.min_clr])) vs) := by
  rw [ArrSet.carve [.min_clr] (by decide) sweepClassesArrs_nodup (by decide)]
  dsimp only [ArrSet, ArrSet.cons, ArrSet.nil, arrAtom]; rw [sep_emp]

public theorem sweepClasses_carve_reprFlags (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepClassesArrs vs =
      (array (t := i32) h.repr vs.repr ⋆ array (t := i32) h.flags vs.flags ⋆
       ArrSet h (sweepClassesArrs.filter (· ∉ [.repr, .flags])) vs) := by
  rw [ArrSet.carve [.repr, .flags] (by decide) sweepClassesArrs_nodup (by decide)]
  dsimp only [ArrSet, ArrSet.cons, ArrSet.nil, arrAtom]; fperm

public theorem sweepClasses_carve_valsFlags (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepClassesArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
       ArrSet h (sweepClassesArrs.filter (· ∉ [.values, .flags])) vs) := by
  rw [ArrSet.carve [.values, .flags] (by decide) sweepClassesArrs_nodup (by decide)]
  dsimp only [ArrSet, ArrSet.cons, ArrSet.nil, arrAtom]; fperm

public theorem sweepClasses_carve_ws2Scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepClassesArrs vs =
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
       ArrSet h (sweepClassesArrs.filter (· ∉ [.work_stk2, .scratch_buf])) vs) := by
  rw [ArrSet.carve [.work_stk2, .scratch_buf] (by decide) sweepClassesArrs_nodup (by decide)]
  dsimp only [ArrSet, ArrSet.cons, ArrSet.nil, arrAtom]; fperm

private theorem classesInv_scr_upd {F0 F_cur h₀ hp nv vs₀ h h' vs part_n neq}
    {gu' scr' : List (BitVec 32)}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hcfg : h.CfgEq h') (hfr' : SweepDenseFrame h h') (hcv' : h'.cur_vars = h.cur_vars)
    (hal' : h'.arena_len = h.arena_len) (hwl' : h'.wlen = h.wlen)
    (hdm' : h'.dense_mode = h.dense_mode) (hte' : h'.trail_end = h.trail_end)
    (hfuel' : h'.fuel.toNat ≤ h.fuel.toNat) (hb' : SweepHdrBounds h') (hkh' : SweepKittenHdr h' hp)
    (hinc' : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (hgu' : gu'.length = 64)
    (hgu_eq : ∀ i < 64, i ≠ 2 → i ≠ 3 → gu'[i]? = vs.glue_used[i]?)
    (hscr' : scr'.length = h'.scratch_cap.toNat)
    (hscr_pre : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base,
      scr'[i]? = vs.scratch_buf[i]?)
    (hinv' : KittenInv (kittenLayoutOfCap h'.scratch_cap.toNat)
      (ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h'.scratch_cap.toNat) vs.scratch_buf)
        (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr'))
    (hnv' : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').nv =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv)
    (hmv' : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').max_v =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v)
    (hneq' : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').neq = neq)
    (hhwm' : SweepHwmOk h' gu' scr') :
    ClassesStateInv F0 F_cur h₀ hp nv vs₀ h'
      ((vs.set .glue_used gu').set .scratch_buf scr') part_n neq := by
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hmv0 : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  let vs' := (vs.set .glue_used gu').set .scratch_buf scr'
  have hlen' : ArrLensOk h' sweepClassesArrs vs' :=
    arrLensOk_set (arrLensOk_set (arrLensOk_congr_hdr hcfg hu.lens) .glue_used gu' hgu')
      .scratch_buf scr' hscr'
  have hgu_o : ∀ i < 64, i ≠ 2 → i ≠ 3 → i ≠ 24 → i ≠ 25 →
      vs'.glue_used[i]? = vs₀.glue_used[i]? := fun i hi h2 h3 h24 h25 => by
    change gu'[i]? = vs₀.glue_used[i]?
    exact (hgu_eq i hi h2 h3).trans (hu.gu_other i hi h2 h3 h24 h25)
  have hlm' : ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8 := by
    have hlm_eq : vs'.lit_mark = vs.lit_mark := rfl
    rw [hlm_eq, hmv0]; exact hu.dense.lit_marks_clear
  refine
    { fr := hu.fr.trans hfr', cv := hcv'.trans hu.cv, fuel := Nat.le_trans hfuel' hu.fuel
      bounds := hb', khdr := hkh'
      dense := sweepDenseInvW_congr hu.dense hcv' hal' hwl' hdm' hfr'.cur_level_zero hte' hinc'
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hlm'
      lens := hlen'
      out := fun a ha => ((by dsimp only [vs']; arr_congr :
        ∀ a ∉ sweepClassesArrs, vs' a = vs a) a ha).trans (hu.out a ha)
      ws1 := hu.ws1, refs := hal' ▸ hu.refs, repr_ok := hcv' ▸ hu.repr_ok, gu_other := hgu_o
      cone := sweepConeOk_congr hu.cone hsc hcv' rfl hscr_pre (hsc ▸ hinv') (hsc ▸ hnv')
      hwm := hhwm', mv_eq := hmv'.trans hu.mv_eq, nv_eq := hnv'.trans hu.nv_eq, neq_eq := hneq'
      eqb_ok := hcv' ▸ hu.eqb_ok
      part_ok := by
        change SweepPartStackOk
          (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').nv.toNat
          h'.max_vars.toNat part_n.toNat vs.sim_sig
        rw [hnv', hmv0]; exact hu.part_ok }

public theorem classesInv_scr_only_upd {F0 F_cur h₀ hp nv vs₀ h vs part_n neq}
    {scr' : List (BitVec 32)}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hscr' : scr'.length = h.scratch_cap.toNat)
    (hscr_pre : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base,
      scr'[i]? = vs.scratch_buf[i]?)
    (hinv' : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
      (ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr'))
    (hnv' : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv)
    (hmv' : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').max_v =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v)
    (hneq' : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').neq = neq)
    (hhwm' : SweepHwmOk h vs.glue_used scr') :
    ClassesStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .scratch_buf scr') part_n neq := by
  have hgu_len : vs.glue_used.length = 64 := hu.lens .glue_used (by decide)
  have hupd := classesInv_scr_upd hu rfl (SweepDenseFrame.refl hu.dense.cur_level_zero) rfl rfl rfl
    rfl rfl (Nat.le_refl _) hu.bounds hu.khdr hu.dense.witness.inconsistent_sound hgu_len
    (fun _ _ _ _ => rfl) hscr' hscr_pre hinv' hnv' hmv' hneq' hhwm'
  have hset_id : vs.set .glue_used vs.glue_used = vs := by cases vs; rfl
  rwa [hset_id] at hupd

public theorem classesInv_set_sig {F0 F_cur h₀ hp nv vs₀ h vs part_n part_n' neq}
    {sig' : List (BitVec 64)}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hlen : sig'.length = h.max_vars.toNat)
    (hpart' : SweepPartStackOk
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat
      h.max_vars.toNat part_n'.toNat sig') :
    ClassesStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .sim_sig sig') part_n' neq :=
  { fr := hu.fr, cv := hu.cv, fuel := hu.fuel, bounds := hu.bounds, khdr := hu.khdr
    dense := sweepDenseInvW_congr hu.dense rfl rfl rfl rfl hu.dense.cur_level_zero rfl
      hu.dense.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hu.dense.lit_marks_clear
    lens := arrLensOk_set hu.lens .sim_sig sig' hlen
    out := fun a ha => ((by arr_congr :
      ∀ a ∉ sweepClassesArrs, (vs.set .sim_sig sig') a = vs a) a ha).trans (hu.out a ha)
    ws1 := hu.ws1, refs := hu.refs, repr_ok := hu.repr_ok, gu_other := hu.gu_other
    cone := sweepConeOk_congr hu.cone rfl rfl rfl (fun _ _ => rfl) hu.cone.inv rfl
    hwm := hu.hwm, mv_eq := hu.mv_eq, nv_eq := hu.nv_eq, neq_eq := hu.neq_eq
    eqb_ok := hu.eqb_ok, part_ok := hpart' }

public theorem classes_kext_eq_of_pre {L : KittenLayout} {scr1 scr2 : List (BitVec 32)}
    (hpre : ∀ i < L.k6Base, scr1[i]? = scr2[i]?) :
    sweepKExt L scr1 = sweepKExt L scr2 :=
  sweepKExt_congr_prefix hpre

public theorem classes_flip_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv part_n neq bl : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hlit : bl.toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (k : Tup Val [.bool] → Expr Val Cont rs)
    (hk : ∀ (ok : Bool) vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' part_n neq →
      vs'.sim_sig = vs.sim_sig →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
      (Arg.var hp, Arg.var bl, ()) k) m := by
  rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm
  focus_slice [.scratch_buf] at hm
  try (dsimp only [ArrVals.get, id] at hm)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFlip
  refine ⟨ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat,
    h, vs.scratch_buf, _,
    ⟨hu.cone.scr_ge, hu.bounds.scratch_cap_lt, hu.lens .scratch_buf (by decide), hu.cone.inv, hlit⟩,
    by framecalc, fun ok scr' m' hpost hm' => ?_⟩
  (try (fold_pk at hm'); try (fold_pk at hm'); try (fold_pk at hm')
   unfocus_slice at hm'; try (rw [wsAt_eq_arrSet] at hm')
   try (dsimp only [SetLens.set, arrSetLens, id] at hm'))
  exact hk ok (vs.set .scratch_buf scr') m'
    (classesInv_scr_only_upd hu hpost.scr_len hpost.prefix_eq hpost.inv hpost.nv_eq
      hpost.tail_eq.2.1 (hpost.neq_eq.trans hu.neq_eq)
      (sweepHwmOk_of_tailEq hu.hwm rfl hpost.tail_eq hpost.nv_eq))
    rfl (by framecalc)

public theorem classes_solve_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp rem : BitVec 64}
    {nv part_n neq a0 a1 : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hass : kittenAssumpLits
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf) =
      [a0.toNat, a1.toNat])
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (d fuel' : BitVec 64) (gu' scr' : List (BitVec 32)) m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ (h.set_fuel fuel')
        ((vs.set .glue_used gu').set .scratch_buf scr') part_n neq →
      (d = 0#64 ∨ d = 10#64 ∨ d = 20#64) →
      sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) scr' =
        sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf →
      (d = 20#64 → ∀ β, ConeModelSet F_cur
        (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat β →
        ¬ (unitsCnf [a0.toNat, a1.toNat]).Sat β) →
      (Eq ((h.set_fuel fuel').At hp) ⋆ ArrSet (h.set_fuel fuel') sweepClassesArrs
        ((vs.set .glue_used gu').set .scratch_buf scr') ⋆ R) m' → wp Γ Q X (k (d, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_sweep_solve"
      (Arg.var hp, Arg.var nv, Arg.var rem, ()) k) m := by
  rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm
  focus_slice [.glue_used, .scratch_buf] at hm
  try (dsimp only [ArrVals.get, id] at hm)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSolve
  refine ⟨h, vs.glue_used, vs.scratch_buf,
    ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat,
    _, hu.bounds.scratch_cap_lt, hu.lens .glue_used (by decide), hu.lens .scratch_buf (by decide),
    hu.cone.inv, hu.cone.nv_le_maxV, by framecalc,
    fun d fuel' gu' scr' m' hgu' hscr' hfuel' hgu_eq hscr_pre hinv' _ hnv' htl' _ hass' hneq'
      hd h20 hm' => ?_⟩
  have hhwm' : SweepHwmOk (h.set_fuel fuel') gu' scr' := by
    have h1 := sweepHwmOk_of_tailEq (h' := h.set_fuel fuel') hu.hwm rfl htl' hnv'
    have h33 : gu'[swpGuHwm]? = vs.glue_used[swpGuHwm]? :=
      hgu_eq 33 (by decide) (by decide) (by decide)
    dsimp only [SweepHwmOk] at h1 ⊢; rwa [h33]
  have hcfg : h.CfgEq (h.set_fuel fuel') := rfl
  have hu' := classesInv_scr_upd hu hcfg
    (sweepDenseFrame_set_fuel hu.dense.cur_level_zero fuel') rfl rfl rfl rfl rfl hfuel'
    (sweepHdrBounds_set_fuel hu.bounds fuel') (sweepKittenHdr_set_fuel hu.khdr fuel')
    hu.dense.witness.inconsistent_sound hgu' hgu_eq hscr' hscr_pre hinv' hnv' htl'.2.1
    (hneq'.trans hu.neq_eq) hhwm'
  (try (fold_pk at hm'); try (fold_pk at hm'); try (fold_pk at hm')
   unfocus_slice at hm'; try (rw [wsAt_eq_arrSet] at hm')
   try (dsimp only [SetLens.set, arrSetLens, id] at hm'))
  exact hk d fuel' gu' scr' m' hu' hd (classes_kext_eq_of_pre hscr_pre)
    (fun h20_eq => by have hu20 := h20 h20_eq; rwa [hass', hass] at hu20) (by framecalc)

public theorem classes_refine_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv part_n neq : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (k : Tup Val [i32] → Expr Val Cont rs)
    (hk : ∀ (out_n : BitVec 32) vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' out_n neq →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' → wp Γ Q X (k (out_n, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [i32]) "kissat_sweep_refine_partition_stack"
      (Arg.var hp, Arg.var nv, Arg.var part_n, ()) k) m := by
  have hks := sweep_ks_nv_le_kmv hu.cone
  have hks_mv : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      vs.scratch_buf).nv.toNat ≤ h.max_vars.toNat :=
    Nat.le_trans hu.cone.ks_nv_le_cv hu.bounds.dense.cur_vars_le
  fcarve for sweepRefinePartStackArrs at hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRefine
  refine ⟨h, vs, _, hu.khdr, arrLensOk_subset sweepRefinePartStackArrs_sub_sweepClasses hu.lens,
    hu.cone.nv_le_maxV, hks.2.2.2, hks.1, hks_mv, hu.cone.kext_lt, hu.part_ok,
    by framecalc, fun out_n wsrt' sig' m' hwsrt' hsig' hpart' hm' => ?_⟩
  let vs_sub := (vs.set .wsort wsrt').set .sim_sig sig'
  have hu' : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs_sub out_n neq :=
    { fr := hu.fr, cv := hu.cv, fuel := hu.fuel, bounds := hu.bounds, khdr := hu.khdr
      dense := sweepDenseInvW_congr hu.dense rfl rfl rfl rfl hu.dense.cur_level_zero rfl
        hu.dense.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hu.dense.lit_marks_clear
      lens := arrLensOk_set (arrLensOk_set hu.lens .wsort wsrt' hwsrt') .sim_sig sig' hsig'
      out := fun a ha => ((by dsimp only [vs_sub]; arr_congr :
        ∀ a ∉ sweepClassesArrs, vs_sub a = vs a) a ha).trans (hu.out a ha)
      ws1 := hu.ws1, refs := hu.refs, repr_ok := hu.repr_ok, gu_other := hu.gu_other
      cone := sweepConeOk_congr hu.cone rfl rfl rfl (fun _ _ => rfl) hu.cone.inv rfl
      hwm := hu.hwm, mv_eq := hu.mv_eq, nv_eq := hu.nv_eq, neq_eq := hu.neq_eq
      eqb_ok := hu.eqb_ok, part_ok := hpart' }
  exact hk out_n vs_sub m' hu' (by
    fcarve for sweepRefinePartStackArrs
    rw [show ArrSet h (sweepClassesArrs.filter (· ∉ sweepRefinePartStackArrs)) vs_sub =
      ArrSet h (sweepClassesArrs.filter (· ∉ sweepRefinePartStackArrs)) vs by
      dsimp only [vs_sub]; arr_congr]
    framecalc)

public theorem classes_saveCore_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv part_n neq acap : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hSave : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hacap : acap.toNat ≤
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).acap.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (k : Tup Val [i32] → Expr Val Cont rs)
    (hk : ∀ (c_cnt : BitVec 32) (scr' : List (BitVec 32)) m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .scratch_buf scr') part_n neq →
      c_cnt.toNat ≤ acap.toNat →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').acap =
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).acap →
      sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) scr' =
        sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf →
      (0 < c_cnt.toNat →
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').alen.toNat ≤
          acap.toNat - c_cnt.toNat) →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs (vs.set .scratch_buf scr') ⋆ R) m' →
      wp Γ Q X (k (c_cnt, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [i32]) "kitten_save_core_to_top"
      (Arg.var hp, Arg.var acap, ()) k) m := by
  rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm
  focus_slice [.scratch_buf] at hm
  try (dsimp only [ArrVals.get, id] at hm)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSave
  refine ⟨ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat,
    h, vs.scratch_buf, _,
    ⟨hu.cone.scr_ge, hu.bounds.scratch_cap_lt, hu.lens .scratch_buf (by decide), hu.cone.inv,
      hacap⟩,
    by framecalc, fun c_cnt scr' m' hpost hm' => ?_⟩
  (try (fold_pk at hm'); try (fold_pk at hm'); try (fold_pk at hm')
   unfocus_slice at hm'; try (rw [wsAt_eq_arrSet] at hm')
   try (dsimp only [SetLens.set, arrSetLens, id] at hm'))
  exact hk c_cnt scr' m'
    (classesInv_scr_only_upd hu hpost.scr_len hpost.prefix_eq hpost.inv hpost.nv_eq
      hpost.max_v_eq (hpost.neq_eq.trans hu.neq_eq)
      (sweepHwmOk_of_tailEq hu.hwm rfl hpost.tail_eq hpost.nv_eq))
    hpost.core_le hpost.acap_eq (classes_kext_eq_of_pre hpost.prefix_eq)
    (fun hpos => by rw [hpost.alen_eq]; exact hpost.alen_le_off hpos) (by framecalc)

private theorem classesInv_merge_sub {F0 F_cur h₀ hp nv vs₀ h h' vs vs_sub part_n neq}
    {sub : List ArrayFieldTag}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hsub : sub ⊆ sweepClassesArrs) (hfr1 : SweepDenseFrame h h')
    (hcv1 : h'.cur_vars = h.cur_vars) (hfl1 : h'.fuel.toNat ≤ h.fuel.toNat)
    (hb1 : SweepHdrBounds h') (hd1 : SweepDenseInvW F0 F_cur h' vs_sub)
    (hlens1 : ArrLensOk h' sub vs_sub) (hout1 : ∀ a, a ∉ sub → vs_sub a = vs a)
    (hws1 : vs_sub.work_stk1 = vs.work_stk1) (hws2 : vs_sub.work_stk2 = vs.work_stk2)
    (hsig : vs_sub.sim_sig = vs.sim_sig) (hrep1 : vs_sub.repr = vs.repr)
    (hrefs1 : arenaClauseRefs vs_sub.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hgu1 : ∀ i < 64, i ≠ 2 → i ≠ 3 → i ≠ 24 → i ≠ 25 →
      vs_sub.glue_used[i]? = vs.glue_used[i]?)
    (hscr1 : ∀ idx, 1280 ≤ idx → vs_sub.scratch_buf[idx]? = vs.scratch_buf[idx]?) :
    ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs_sub part_n neq := by
  have hcfg : h.CfgEq h' := hfr1.hdr.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hks_eq := classes_kittenState_drop_eq (L := kittenLayoutOfCap h.scratch_cap.toNat) hscr1
  have h33 := hgu1 swpGuHwm (by decide) (by decide) (by decide) (by decide) (by decide)
  exact
    { fr := hu.fr.trans hfr1, cv := hcv1.trans hu.cv, fuel := Nat.le_trans hfl1 hu.fuel
      bounds := hb1, khdr := sweepKittenHdr_of_frame hu.khdr hb1 hcfg, dense := hd1
      lens := arrLensOk_merge hcfg hu.lens hlens1 hout1
      out := fun a ha => (hout1 a fun hm => ha (hsub hm)).trans (hu.out a ha)
      ws1 := hws1.trans hu.ws1, refs := hrefs1.trans hu.refs
      repr_ok := by rw [hrep1, hcv1]; exact hu.repr_ok
      gu_other := fun i hi h2 h3 h24 h25 =>
        (hgu1 i hi h2 h3 h24 h25).trans (hu.gu_other i hi h2 h3 h24 h25)
      cone := sweepConeOk_congr_ge1280 hu.cone hsc hcv1 hws1 hscr1
        (by rw [hks_eq]; exact hu.cone.inv) (by rw [hks_eq])
      hwm := by dsimp only [SweepHwmOk] at *; rw [hsc, h33, hks_eq]; exact hu.hwm
      mv_eq := by rw [hsc, hks_eq]; exact hu.mv_eq, nv_eq := by rw [hsc, hks_eq]; exact hu.nv_eq
      neq_eq := by rw [hsc, hks_eq]; exact hu.neq_eq, eqb_ok := by rw [hws2, hcv1]; exact hu.eqb_ok
      part_ok := by rw [hsc, hks_eq, hmv, hsig]; exact hu.part_ok }

public theorem classes_applyCore_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv part_n neq off cnt : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hApply : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hbd : off.toNat + cnt.toNat ≤
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).acap.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (k : Tup Val [.bool] → Expr Val Cont rs)
    (hk : ∀ (ok : Bool) h' vs' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n neq →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) → (ok = true → h'.inconsistent = 0#64) →
      vs'.scratch_buf = vs.scratch_buf → vs'.sim_sig = vs.sim_sig →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_sweep_apply_core"
      (Arg.var hp, Arg.var off, Arg.var cnt, ()) k) m := by
  fcarve for sweepApplyCoreArrs at hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hApply
  refine ⟨h, F0, F_cur, vs, _, hu.khdr, hu.dense.toCoreInvW,
    arrLensOk_subset sweepApplyCoreArrs_sub_sweepClasses hu.lens, hu.cone.inv, hu.cone.kext_lt,
    hbd, by framecalc,
    fun ok h' vs_sub m' hfr1 hcv1 hfuel1 hb1 hcore1 hlens1 hout1 hscr1 hfail hsucc hm' => ?_⟩
  have hgu_eq : vs_sub.glue_used = vs.glue_used := hout1 .glue_used (by decide)
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr1.hdr.cfg
  have hlm' : ∀ l < 2 * h'.max_vars.toNat, vs_sub.lit_mark[l]?.getD 0#8 = 0#8 := by
    rw [show vs_sub.lit_mark = vs.lit_mark from hout1 .lit_mark (by decide), hmv]
    exact hu.dense.lit_marks_clear
  have hsig' : vs_sub.sim_sig = vs.sim_sig := hout1 .sim_sig (by decide)
  have har' : vs_sub.arena = vs.arena := hout1 .arena (by decide)
  have hu' := classesInv_merge_sub hu sweepApplyCoreArrs_sub_sweepClasses hfr1 hcv1
    (hfuel1 ▸ Nat.le_refl _) hb1 (hcore1.toDenseInvW hlm') hlens1 hout1
    (hout1 .work_stk1 (by decide)) (hout1 .work_stk2 (by decide)) hsig'
    (hout1 .repr (by decide)) (by rw [har', hfr1.arena_len])
    (fun _ _ _ _ _ _ => by rw [hgu_eq]) (fun _ _ => by rw [hscr1])
  exact hk ok h' vs_sub m' hu' hfail hsucc hscr1 hsig' (by
    fcarve for sweepApplyCoreArrs
    rw [arrSet_congr_hdr_vals (as := sweepClassesArrs.filter (· ∉ sweepApplyCoreArrs))
      hfr1.hdr.cfg fun a ha => hout1 a (by simpa using (List.mem_filter.mp ha).2)]
    framecalc)

public theorem classes_addBinRaw_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv part_n neq gla glb : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hAddBin : Γ.Has "kissat_new_binary_clause_raw" Clause.addBinRawSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (_hgla : gla.toNat < 2 * h.cur_vars.toNat) (_hglb : glb.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [gla.toNat, glb.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (r : BitVec 64) h' vs' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n neq →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) → (r = 2#64 → h'.oom ≠ 0#64) →
      h'.inconsistent = h.inconsistent → vs'.scratch_buf = vs.scratch_buf →
      vs'.sim_sig = vs.sim_sig →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause_raw"
      (Arg.var hp, Arg.var gla, Arg.var glb, ()) k) m := by
  have hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
    have hw := hu.dense.witness.watches
    unfold ModeWatchesInv at hw; simp only [hu.dense.dense_nz, ↓reduceIte] at hw; exact hw.layout
  have hok : AddBinRawOk h vs :=
    ⟨hu.bounds.dense.max_vars_lt, hu.bounds.dense.wcap_lt, hu.bounds.dense.cur_vars_le,
     hu.bounds.dense.wlen_le, arrLensOk_subset addBinRawArrs_sub_sweepClasses hu.lens, hlay⟩
  fcarve for addBinRawArrs at hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddBin
  refine ⟨F_cur, h, vs, _, hok, ⟨F_cur, h.arena_len.toNat, vs.arena, hu.dense.witness.watches⟩,
    fun _ _ => hent, by framecalc, fun r wlen' wu' nb' oom' vs_sub m' hab hm' => ?_⟩
  let h' := addBinRawHdr h wlen' wu' nb' oom'
  have hcfg : h.CfgEq h' := rfl
  have hfr1 : SweepDenseFrame h h' := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
    hu.dense.cur_level_zero⟩
  have hb1 : SweepHdrBounds h' :=
    { dense := { hu.bounds.dense with wlen_le := hab.ok.wlen_le }
      scratch_cap_lt := hu.bounds.scratch_cap_lt, tmp_len_le := hu.bounds.tmp_len_le
      min_clr_len_le := hu.bounds.min_clr_len_le }
  have hval : vs_sub.values = vs.values := hab.unowned_eq .values (by decide)
  have hlvl : vs_sub.level = vs.level := hab.unowned_eq .level (by decide)
  have hrsn : vs_sub.reason = vs.reason := hab.unowned_eq .reason (by decide)
  have htrl : vs_sub.trail = vs.trail := hab.unowned_eq .trail (by decide)
  have htp : vs_sub.trail_pos = vs.trail_pos := hab.unowned_eq .trail_pos (by decide)
  have hft : vs_sub.frame_trail = vs.frame_trail := hab.unowned_eq .frame_trail (by decide)
  have har : vs_sub.arena = vs.arena := hab.unowned_eq .arena (by decide)
  have hlm : ∀ l < 2 * h'.max_vars.toNat, vs_sub.lit_mark[l]?.getD 0#8 = 0#8 := by
    rw [show vs_sub.lit_mark = vs.lit_mark from hab.unowned_eq .lit_mark (by decide)]
    exact hu.dense.lit_marks_clear
  have hws1 : vs_sub.work_stk1 = vs.work_stk1 := hab.unowned_eq .work_stk1 (by decide)
  have hws2 : vs_sub.work_stk2 = vs.work_stk2 := hab.unowned_eq .work_stk2 (by decide)
  have hrep : vs_sub.repr = vs.repr := hab.unowned_eq .repr (by decide)
  have hsig : vs_sub.sim_sig = vs.sim_sig := hab.unowned_eq .sim_sig (by decide)
  have hscr : vs_sub.scratch_buf = vs.scratch_buf := hab.unowned_eq .scratch_buf (by decide)
  have w := hu.dense.witness
  have htr' : ClauseTrailOk F0 F_cur h' vs_sub :=
    { ext_sound := w.ext_sound, inconsistent_sound := w.inconsistent_sound
      cur_level_le := w.cur_level_le, trail_lits_lt := htrl ▸ w.trail_lits_lt
      trail_vars_nodup := htrl ▸ w.trail_vars_nodup, vals_domain := hval ▸ w.vals_domain
      vals_neg_iff := hval ▸ w.vals_neg_iff, trail_vals_true := hval ▸ htrl ▸ w.trail_vals_true
      vals_pos_on_trail := hval ▸ hlvl ▸ htrl ▸ w.vals_pos_on_trail
      vals_lvl_le := hval ▸ hlvl ▸ w.vals_lvl_le
      dec_earliest := hlvl ▸ hrsn ▸ htrl ▸ w.dec_earliest
      levels_inhabited := hlvl ▸ htrl ▸ w.levels_inhabited
      vals_level0_sound := hval ▸ hlvl ▸ w.vals_level0_sound
      trail_pos_inv := htp ▸ htrl ▸ w.trail_pos_inv
      vals_level0_rsn_none := hval ▸ hlvl ▸ hrsn ▸ w.vals_level0_rsn_none
      frame_trail_lt := hft ▸ w.frame_trail_lt, frame_trail_mono := hft ▸ w.frame_trail_mono
      frame_trail_before_lt := hft ▸ hlvl ▸ htrl ▸ w.frame_trail_before_lt }
  have hwat' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs_sub.arena vs_sub.watch_vec vs_sub.watch_stk := by
    change ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h'.wlen.toNat h.dense_mode
      vs_sub.arena vs_sub.watch_vec vs_sub.watch_stk
    rw [har]; exact modeWatchesInv_of_bin_extend w.watches hab.ok.layout hab.watch_ext
  have hd' : SweepDenseInvW F0 F_cur h' vs_sub :=
    { witness := coreWitnessInv_of_clauseTrailOk_lvl0 htr' hu.dense.cur_level_zero
        (har ▸ w.arena) hwat' (har ▸ w.srch_ok)
      cur_level_zero := hu.dense.cur_level_zero, lit_marks_clear := hlm
      arena_nodup := har ▸ hu.dense.arena_nodup, dense_nz := hu.dense.dense_nz }
  have hu' := classesInv_merge_sub hu addBinRawArrs_sub_sweepClasses hfr1 rfl (Nat.le_refl _)
    hb1 hd' hab.ok.arr_lens hab.unowned_eq hws1 hws2 hsig hrep (by rw [har]; rfl)
    (fun i hi _ _ h24 h25 => hab.gu_other i hi h24 h25) (fun _ _ => by rw [hscr])
  exact hk r h' vs_sub m' hu' hab.ret hab.on_2 rfl hscr hsig (by
    fcarve for addBinRawArrs
    rw [arrSet_congr_hdr_vals (as := sweepClassesArrs.filter (· ∉ addBinRawArrs))
      hcfg fun a ha => hab.unowned_eq a (by simpa using (List.mem_filter.mp ha).2)]
    framecalc)

public theorem classes_subLit_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv part_n neq l rl : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hSub : Γ.Has "kissat_sweep_substitute_literal" sweepElsLitSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hl : l.toNat < 2 * h.cur_vars.toNat) (hrl : rl.toNat < 2 * h.cur_vars.toNat)
    (hne : l.toNat / 2 ≠ rl.toNat / 2)
    (heq : LitEquiv (cnfOfClauses F_cur) l.toNat rl.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (k : Tup Val [.bool] → Expr Val Cont rs)
    (hk : ∀ (ok : Bool) h' vs' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n neq →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_sweep_substitute_literal"
      (Arg.var hp, Arg.var l, Arg.var rl, ()) k) m := by
  fcarve for sweepElsArArrs at hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSub
  refine ⟨h, F0, F_cur, vs, _, hu.bounds, hu.dense,
    arrLensOk_subset sweepElsArArrs_sub_sweepClasses hu.lens, hl, hrl, hne, heq, by framecalc,
    fun ok h' vs_sub m' hfr1 hcv1 hfuel1 hb1 hd1 hlens1 hout1 hrep1 _ hscr1 hgu1 hrefs1
      hfail hm' => ?_⟩
  have hu' := classesInv_merge_sub hu sweepElsArArrs_sub_sweepClasses hfr1 hcv1
    (hfuel1 ▸ Nat.le_refl _) hb1 hd1 hlens1 hout1 (hout1 .work_stk1 (by decide))
    (hout1 .work_stk2 (by decide)) (hout1 .sim_sig (by decide)) hrep1 hrefs1
    (fun i hi _ _ h24 h25 => hgu1 i hi h24 h25) hscr1
  exact hk ok h' vs_sub m' hu' hfail (by
    fcarve for sweepElsArArrs
    rw [arrSet_congr_hdr_vals (as := sweepClassesArrs.filter (· ∉ sweepElsArArrs))
      hfr1.hdr.cfg fun a ha => hout1 a (by simpa using (List.mem_filter.mp ha).2)]
    framecalc)

public structure ClassesPtrs (h₀ h : FullHdr) (vs₀ : ArrVals)
    (k assump k_ext : BitVec 64) : Prop where
  k_eq : k = h.scratch_buf +
    BitVec.setWidth 64 (BitVec.ofNat 32 (kittenLayoutOfCap h.scratch_cap.toNat).k6Base) * 4#64
  assump_eq : assump = h.scratch_buf +
    BitVec.setWidth 64 (BitVec.ofNat 32
      ((kittenLayoutOfCap h.scratch_cap.toNat).k6Base +
       (kittenSubOf (kittenLayoutOfCap h.scratch_cap.toNat)
         (kittenStateOfScratch (kittenLayoutOfCap h₀.scratch_cap.toNat)
           vs₀.scratch_buf).max_v.toNat).oAssump)) * 4#64
  kext_eq : k_ext = h.scratch_buf +
    BitVec.setWidth 64 (BitVec.ofNat 32
      (1280 + (kittenLayoutOfCap h.scratch_cap.toNat).maxV)) * 4#64

public theorem classesPtrs_congr {h₀ h h' : FullHdr} {vs₀ k assump k_ext}
    (hp : ClassesPtrs h₀ h vs₀ k assump k_ext) (hc : h.CfgEq h') :
    ClassesPtrs h₀ h' vs₀ k assump k_ext := by
  have hsb : h'.scratch_buf = h.scratch_buf := congrArg FullHdrCfg.scratch_buf hc
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hc
  exact ⟨hsb ▸ hsc ▸ hp.k_eq, hsb ▸ hsc ▸ hp.assump_eq, hsb ▸ hsc ▸ hp.kext_eq⟩

public theorem classes_k6Base_lt {h : FullHdr} (hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat)
    (hcap_lt : h.scratch_cap.toNat < dimacsBound) :
    (kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 32 ≤
      (kittenLayoutOfCap h.scratch_cap.toNat).scrLen ∧
    (kittenLayoutOfCap h.scratch_cap.toNat).scrLen = h.scratch_cap.toNat ∧
    (kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 32 < 2 ^ 32 := by
  have hscr : (kittenLayoutOfCap h.scratch_cap.toNat).scrLen = h.scratch_cap.toNat :=
    kittenLayoutOfCap_scrLen hscr_ge
  have hkb : (kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 32 ≤
      (kittenLayoutOfCap h.scratch_cap.toNat).scrLen :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right 32 _) _) (Nat.le_add_right _ _)
  have hlt : (kittenLayoutOfCap h.scratch_cap.toNat).scrLen < 2 ^ 32 := by
    rw [hscr]; exact Nat.lt_trans hcap_lt (by decide)
  exact ⟨hkb, hscr, Nat.lt_of_le_of_lt hkb hlt⟩

public theorem classes_k_ptrs_ofNat {h₀ h : FullHdr} {vs₀ vs : ArrVals}
    {k assump k_ext : BitVec 64}
    (hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat) (hcap_lt : h.scratch_cap.toNat < dimacsBound)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    L.k6Base + 25 ≤ vs.scratch_buf.length ∧
    k = h.scratch_buf + BitVec.ofNat 64 (4 * L.k6Base) ∧
    k_ext = h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)) := by
  intro L
  obtain ⟨hkb_le, hscr_L, hkb32⟩ := classes_k6Base_lt hscr_ge hcap_lt
  have hk_lt32 : L.k6Base < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_right _ 32) hkb32
  have hkext_le : 1280 + L.maxV ≤ L.k6Base := by
    unfold KittenLayout.k6Base; rw [Nat.two_mul, ← Nat.add_assoc]; exact Nat.le_add_right _ _
  exact ⟨hscr_len.symm ▸ hscr_L ▸
      Nat.le_trans (Nat.add_le_add_left (by decide : 25 ≤ 32) _) hkb_le,
    hpt.k_eq.trans (sweep_addr_u32 _ _ (Common.bv32_ofNat_toNat hk_lt32)),
    hpt.kext_eq.trans (sweep_addr_u32 _ _
      (Common.bv32_ofNat_toNat (Nat.lt_of_le_of_lt hkext_le hk_lt32)))⟩

public theorem classes_ks_hdr_words {L : KittenLayout} {scr : List (BitVec 32)}
    (_hL : L.Valid) (hlen : scr.length = L.scrLen) :
    let ks := kittenStateOfScratch L scr
    scr[L.k6Base + 11]? = some ks.ticks ∧ scr[L.k6Base + 14]? = some ks.acap ∧
    scr[L.k6Base + 18]? = some ks.status ∧ scr[L.k6Base + 21]? = some ks.max_v ∧
    scr[L.k6Base + 24]? = some ks.neq := by
  have h32 : 32 ≤ (scr.drop L.k6Base).length := by
    rw [List.length_drop, hlen, KittenLayout.scrLen, KittenLayout.k6Fixed,
      Nat.add_assoc L.k6Base, Nat.add_sub_cancel_left, Nat.add_assoc]
    exact Nat.le_add_right 32 _
  have hg : ∀ j < 25, scr[L.k6Base + j]? = some ((scr.drop L.k6Base)[j]?.getD 0#32) :=
    fun j hj => by
      rw [← List.getElem?_drop,
        List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (Nat.lt_trans hj (by decide)) h32),
        Option.getD_some]
  exact ⟨hg 11 (by decide), hg 14 (by decide), hg 18 (by decide), hg 21 (by decide),
    hg 24 (by decide)⟩

public theorem sweepPartU32Ok_prefix_eq {ks_nv max_vars dst : Nat} {p1 p2 : List (BitVec 32)}
    (hp1 : SweepPartU32Ok ks_nv max_vars dst p1) (hpre : ∀ i < dst, p2[i]? = p1[i]?) :
    SweepPartU32Ok ks_nv max_vars dst p2 :=
  ⟨hp1.1, fun i hi => by rw [hpre i hi]; exact hp1.2.1 i hi,
    fun hgt => by rw [hpre (dst - 1) (Nat.sub_lt hgt Nat.zero_lt_one)]; exact hp1.2.2.1 hgt,
    fun hgt i hi => by
      rw [hpre i hi, hpre (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi),
        hpre (i - 2) (Nat.lt_of_le_of_lt (Nat.sub_le i 2) hi)]
      exact hp1.2.2.2.1 hgt i hi,
    fun i hi j hj => by rw [hpre i hi, hpre j hj]; exact hp1.2.2.2.2 i hi j hj⟩

public theorem classesInv_set_cfg_same {F0 F_cur h₀ hp nv vs₀ h h' vs part_n neq}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hcfg : h.CfgEq h') (hfr : SweepDenseFrame h h') (hcv : h'.cur_vars = h.cur_vars)
    (hfl : h'.fuel.toNat ≤ h.fuel.toNat) (hb : SweepHdrBounds h')
    (hal : h'.arena_len = h.arena_len) (hwl : h'.wlen = h.wlen)
    (hdm : h'.dense_mode = h.dense_mode) (hte : h'.trail_end = h.trail_end)
    (hinc : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat) :
    ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs part_n neq :=
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  { hu with
    fr := hu.fr.trans hfr, cv := hcv.trans hu.cv
    fuel := Nat.le_trans hfl hu.fuel, bounds := hb
    khdr := sweepKittenHdr_of_frame hu.khdr hb hcfg
    dense := sweepDenseInvW_congr hu.dense hcv hal hwl hdm hfr.cur_level_zero hte hinc
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun l hl => hu.dense.lit_marks_clear l (hmv ▸ hl))
    lens := arrLensOk_congr_hdr hcfg hu.lens
    refs := by rw [hal]; exact hu.refs
    repr_ok := by rw [hcv]; exact hu.repr_ok
    cone := sweepConeOk_congr hu.cone hsc hcv rfl (fun _ _ => rfl) (hsc ▸ hu.cone.inv) (hsc ▸ rfl)
    hwm := by dsimp only [SweepHwmOk] at *; rw [hsc]; exact hu.hwm
    mv_eq := by rw [hsc]; exact hu.mv_eq, nv_eq := by rw [hsc]; exact hu.nv_eq
    neq_eq := by rw [hsc]; exact hu.neq_eq, eqb_ok := by rw [hcv]; exact hu.eqb_ok
    part_ok := by rw [hsc, hmv]; exact hu.part_ok }

public theorem classes_part_upd_inv {F0 F_cur h₀ hp nv vs₀ h vs part_n dst neq}
    {part_u32' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hlen : part_u32'.length = 2 * h.max_vars.toNat)
    (hp_ok : SweepPartU32Ok
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat
      h.max_vars.toNat dst.toNat part_u32')
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.sim_sig part_u32' ⋆
      ArrSet h (sweepClassesArrs.filter (· ∉ [.sim_sig])) vs ⋆ R) m) :
    let sig' := swpPackU32List part_u32'
    ClassesStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .sim_sig sig') dst neq ∧
    (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs (vs.set .sim_sig sig') ⋆ R) m := by
  intro sig'
  have hmv := hu.bounds.dense.max_vars_lt
  have hpeq : part_u32'.length % 2 = 0 := by rw [hlen]; exact Nat.mul_mod_right 2 _
  have hp_fit : 4 * part_u32'.length ≤ 2 ^ 64 := by
    rw [hlen]
    exact Nat.le_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left hmv Nat.zero_lt_two) (by decide)) (by decide))
  have hsig_len : sig'.length = h.max_vars.toNat := by
    dsimp only [sig']; rw [swpPackU32List_length, hlen, Nat.mul_div_right _ Nat.zero_lt_two]
  have hu' := classesInv_set_sig hu hsig_len (sweepPartStackOk_of_u32 hpeq hp_ok)
  refine ⟨hu', ?_⟩
  rw [sweepClasses_carve_sig h (vs.set .sim_sig sig'),
    show ArrSet h (sweepClassesArrs.filter (· ∉ [.sim_sig])) (vs.set .sim_sig sig') =
      ArrSet h (sweepClassesArrs.filter (· ∉ [.sim_sig])) vs by arr_congr,
    show (vs.set .sim_sig sig').sim_sig = sig' from rfl,
    swp_array_i64_pack_eq_i32 h.sim_sig part_u32' hpeq hp_fit]
  framecalc

public theorem classes_xor1_lt {x : BitVec 32} {n : Nat} (hx : x.toNat < 2 * n) :
    (x ^^^ 1#32).toNat < 2 * n := by
  rw [Common.bv32_xor1_toNat]; exact Common.nat_xor1_lt hx

public theorem classes_assump_bounds {h₀ h : FullHdr} {vs₀ vs : ArrVals}
    {k assump k_ext : BitVec 64}
    (hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat) (hcap_lt : h.scratch_cap.toNat < dimacsBound)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hcfg : h₀.CfgEq h)
    (hmv_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v =
      (kittenStateOfScratch (kittenLayoutOfCap h₀.scratch_cap.toNat) vs₀.scratch_buf).max_v)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let E := kittenSubOf L (kittenStateOfScratch L vs.scratch_buf).max_v.toNat
    L.k6Base + 25 ≤ vs.scratch_buf.length ∧
    L.k6Base + E.oAssump + 1 < vs.scratch_buf.length ∧
    k = h.scratch_buf + BitVec.ofNat 64 (4 * L.k6Base) ∧
    assump = h.scratch_buf + BitVec.ofNat 64 (4 * (L.k6Base + E.oAssump)) ∧
    k_ext = h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)) := by
  intro L E
  have hsc0 : h.scratch_cap = h₀.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hL : L.Valid := kittenLayoutOfCap_valid hscr_ge hcap_lt
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hscr_ge
  have hE := Proofs.Kitten.kittenSubOf_valid hL
    (kittenStateOfScratch L vs.scratch_buf).max_v.toNat
  have hE_le : E.effV ≤ L.maxV := by
    rw [← kittenSubOf_cap L (kittenStateOfScratch L vs.scratch_buf).max_v.toNat]; exact hE.2.2.1
  have ho_le : E.oAssump + 1 < L.k6Fixed := by
    unfold KittenSub.oAssump KittenLayout.k6Fixed
    rw [Nat.add_assoc 32]
    refine Nat.add_lt_add_left (Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hE_le) 1)
      (Nat.lt_of_lt_of_le (m := 9 * L.maxV + L.maxV) ?_ ?_)) 32
    · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 1 < 512) hL.1) (9 * L.maxV)
    · rw [show 9 * L.maxV + L.maxV = 10 * L.maxV by
        rw [show (10 : Nat) = 9 + 1 from rfl, Nat.add_mul, Nat.one_mul]]
      exact Nat.mul_le_mul_right L.maxV (by decide)
  have hla1 : L.k6Base + E.oAssump + 1 < vs.scratch_buf.length := by
    rw [hscr_len, ← hL_scr, Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ho_le L.k6Base) (Nat.le_add_right _ L.acap)
  obtain ⟨hkb25, hk_eq, hkext_eq⟩ := classes_k_ptrs_ofNat hscr_ge hcap_lt hscr_len hpt
  have hass_eq : assump = h.scratch_buf + BitVec.ofNat 64 (4 * (L.k6Base + E.oAssump)) := by
    have hE_eq : (kittenSubOf L
        (kittenStateOfScratch (kittenLayoutOfCap h₀.scratch_cap.toNat)
          vs₀.scratch_buf).max_v.toNat).oAssump = E.oAssump := by
      dsimp only [E, L]; rw [hmv_eq, hsc0]
    have ha32 : L.k6Base + E.oAssump < 2 ^ 32 := Nat.lt_trans
      (Nat.lt_of_le_of_lt (Nat.le_succ _) (hscr_len ▸ hla1)) (Nat.lt_trans hcap_lt (by decide))
    rw [hpt.assump_eq, hE_eq]; exact sweep_addr_u32 _ _ (Common.bv32_ofNat_toNat ha32)
  exact ⟨hkb25, hla1, hk_eq, hass_eq, hkext_eq⟩

public theorem classes_prep_solve2_inv {F0 F_cur h₀ hp nv vs₀ h vs part_n neq}
    {a0 a1 : BitVec 32} (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (ha0 : a0.toNat < 2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      vs.scratch_buf).nv.toNat)
    (ha1 : a1.toNat < 2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      vs.scratch_buf).nv.toNat) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let E := kittenSubOf L (kittenStateOfScratch L vs.scratch_buf).max_v.toNat
    let scr3 := ((vs.scratch_buf.set (L.k6Base + 15) 2#32).set (L.k6Base + E.oAssump) a0).set
      (L.k6Base + (E.oAssump + 1)) a1
    scr3.length = h.scratch_cap.toNat ∧
    (∀ i < L.k6Base, scr3[i]? = vs.scratch_buf[i]?) ∧
    kittenAssumpLits (kittenStateOfScratch L scr3) = [a0.toNat, a1.toNat] ∧
    ClassesStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .scratch_buf scr3) part_n neq := by
  intro L E scr3
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  obtain ⟨hlen3, hpre3, hinv3, hnv3, hmv3, hneq3, hass3, hhwm3⟩ := sweep_prep_solve2
    hu.cone.scr_ge hu.bounds.scratch_cap_lt hscr_len hu.cone.inv hu.hwm ha0 ha1
  exact ⟨hlen3, hpre3, hass3,
    classesInv_scr_only_upd hu hlen3 hpre3 hinv3 hnv3 hmv3 (hneq3.trans hu.neq_eq) hhwm3⟩

public theorem classes_gl_eq (gv l : BitVec 32) (hgv : gv.toNat < 2 ^ 30) :
    (gv <<< 1#32) ||| (l &&& 1#32) = BitVec.ofNat 32 (2 * gv.toNat + l.toNat % 2) := by
  have hand : (l &&& 1#32).toNat = l.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hm := Nat.mod_lt l.toNat Nat.zero_lt_two
  have hlt : 2 * gv.toNat + l.toNat % 2 < 2 ^ 32 :=
    Nat.lt_trans (sweep_2mul_lt_of_lt hgv _ hm) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [bv32_shl1_or_bit gv _ hgv (hand ▸ hm), hand, Common.bv32_ofNat_toNat hlt]

public theorem classes_go_xor1_eq (gv_o other : BitVec 32) (hgv : gv_o.toNat < 2 ^ 30) :
    2 * gv_o.toNat + (other.toNat ^^^ 1) % 2 =
      ((BitVec.ofNat 32 (2 * gv_o.toNat + other.toNat % 2)) ^^^ 1#32).toNat := by
  have hm := Nat.mod_lt other.toNat Nat.zero_lt_two
  have hx := nat_xor1_lit2 (other.toNat / 2) (other.toNat % 2) hm
  rw [Nat.div_add_mod other.toNat 2] at hx
  have hlt : 2 * gv_o.toNat + other.toNat % 2 < 2 ^ 32 :=
    Nat.lt_trans (sweep_2mul_lt_of_lt hgv _ hm) (by decide)
  have hsub_lt : 1 - other.toNat % 2 < 2 := Nat.lt_of_le_of_lt (Nat.sub_le 1 _) (by decide)
  rw [bv32_lit_xor1, Common.bv32_ofNat_toNat hlt, nat_xor1_lit2 gv_o.toNat _ hm, hx,
    Nat.add_comm (2 * (other.toNat / 2)), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub_lt]

public theorem classes_sweepKExt_get {L : KittenLayout} {scr : List (BitVec 32)} {i : Nat}
    (hi : i < L.maxV) : (sweepKExt L scr)[i]? = scr[1280 + L.maxV + i]? :=
  sweepKExt_getElem? hi

public theorem classes_acap_eq_of_mv {L : KittenLayout} {P1 P2 : (Nat → Bool) → Prop}
    {scr1 scr2 : List (BitVec 32)}
    (h1 : KittenInv L P1 (kittenStateOfScratch L scr1))
    (h2 : KittenInv L P2 (kittenStateOfScratch L scr2))
    (hmv : (kittenStateOfScratch L scr1).max_v = (kittenStateOfScratch L scr2).max_v) :
    (kittenStateOfScratch L scr1).acap = (kittenStateOfScratch L scr2).acap := by
  rw [h1.clauses.acap_eq, h2.clauses.acap_eq, hmv]

public theorem classes_part_m3_m2_lt {ks_nv max_vars part_n : Nat} {part : List (BitVec 32)}
    (hp : SweepPartU32Ok ks_nv max_vars part_n part) (hpart3 : 3 ≤ part_n) :
    (part[part_n - 3]?.getD 0#32).toNat < 2 * ks_nv ∧
    (part[part_n - 2]?.getD 0#32).toNat < 2 * ks_nv :=
  let h := part_m3_m2_props hp hpart3; ⟨h.2.2.1, h.2.2.2.1⟩

/-! ## Shared Inline Core-Filter WP Proof (`D4a`) -/

section CoreFilter
set_option framecalc.normIdx false
set_option framecalc.foldPk false

-- Exact C0 AST of the inline core-filter block `if (c_cnt > 0u) { ... }` extracted from
-- `kissat_sweep_backbone_units_body`. Identical at all `save_core` sites.
c0_subexpr! swFilterCoreSub from kissat_sweep_backbone_units_body at
  [to_jnz 2, jnzF, to_group, body 0, to_jnz, jnzF, to_group, entry, body 0, to_jnz, jnzT,
   to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, body 0, to_jnz 3, jnzF, body 0, body 0, body 0,
   to_group, entry, to_jnz, jnzF, entry, to_jnz, jnzT, to_call "kitten_save_core_to_top",
   callSkip 1, letSkip 1, entry]

private c0_subexpr! swFilterInnerSub from swFilterCoreSub at
  [to_jnz, jnzT, to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT, to_group, entry]

private c0_subexpr_slice! swFilterCoreSlice from swFilterCoreSub at []
  cut [k_in at [to_jnz, jnzT, to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
    to_group, entry]]

private theorem swFilterCoreSub_decomp (hp pK pExt : Val i64) (c_cnt c_off : Val i32)
    (Jdone : Tup Cont [[]]) :
    swFilterCoreSub hp pK pExt c_cnt c_off Jdone =
      swFilterCoreSlice hp pK c_cnt c_off Jdone
        (fun pAr pVals learned sz32 off32 Jex =>
          swFilterInnerSub pExt pAr pVals learned sz32 off32 Jex) := rfl

private theorem swf_gl_step {L : KittenLayout} {scr k_ext_sl : List (BitVec 32)}
    {cv mv nv : Nat} {il : BitVec 32}
    (hnv : nv ≤ L.maxV) (hcv : cv ≤ mv) (hmv30 : mv < 2 ^ 30)
    (hkext_len : k_ext_sl.length = L.maxV)
    (hkext_get : ∀ ki < L.maxV, k_ext_sl[ki]?.getD 0#32 = scr[1280 + L.maxV + ki]?.getD 0#32)
    (hkext_lt : ∀ ki < nv, (scr[1280 + L.maxV + ki]?.getD 0#32).toNat < cv)
    (hil : il.toNat < 2 * nv) :
    let ki := (il >>> (1#32 : BitVec 32)).toNat
    have hki : ki < k_ext_sl.length := by
      dsimp only [ki]; rw [hkext_len, Common.bv32_lshr1_toNat]
      exact Nat.lt_of_lt_of_le (sweep_div2_lt hil) hnv
    let gl := (k_ext_sl[ki]'hki <<< (1#32 : BitVec 32)) ||| (il &&& 1#32)
    gl.toNat < 2 * mv := by
  intro ki hki gl
  have hd_nv : il.toNat / 2 < nv := sweep_div2_lt hil
  have hgv_eq : k_ext_sl[ki]'hki = scr[1280 + L.maxV + il.toNat / 2]?.getD 0#32 := by
    rw [← hkext_get (il.toNat / 2) (Nat.lt_of_lt_of_le hd_nv hnv), ← Common.bv32_lshr1_toNat il,
      List.getElem?_eq_getElem hki, Option.getD_some]
  have hgv_mv : (k_ext_sl[ki]'hki).toNat < mv :=
    Nat.lt_of_lt_of_le (hgv_eq ▸ hkext_lt (il.toNat / 2) hd_nv) hcv
  have hlt : 2 * (k_ext_sl[ki]'hki).toNat + il.toNat % 2 < 2 * mv :=
    sweep_2mul_lt_of_lt hgv_mv _ (Nat.mod_lt _ Nat.zero_lt_two)
  dsimp only [gl]
  rw [classes_gl_eq _ il (Nat.lt_trans hgv_mv hmv30),
    Common.bv32_ofNat_toNat (Nat.lt_trans hlt
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv30 Nat.zero_lt_two) (by decide)))]
  exact hlt

private theorem swf_il_mem_lits {ks : KittenState} {cid off_nat j : Nat}
    (hoff : off_nat = kittenClauseOff ks cid) (hj : j < kittenClauseSize ks cid)
    (har : off_nat + j < ks.arena.length) :
    (ks.arena[off_nat + j]'har).toNat ∈ kittenClauseLits ks cid := by
  unfold kittenClauseLits; rw [List.mem_map]
  refine ⟨ks.arena[off_nat + j]'har, List.mem_take_iff_getElem.mpr ?_, rfl⟩
  exact ⟨j, by
    rw [List.length_drop, ← hoff]
    exact Nat.lt_min.mpr ⟨hj, Nat.lt_sub_of_add_lt (Nat.add_comm off_nat j ▸ har)⟩,
    by simp [List.getElem_drop, hoff]⟩

private theorem swf_split_core_mem {H0 V0 Kp Kx Hd Co Cs Ar Cr R0 : Mem 64 → Prop} {m : Mem 64}
    (hm : (H0 ⋆ ((Kp ⋆ Kx) ⋆ (Hd ⋆ Co ⋆ Cs ⋆ Ar ⋆ Cr)) ⋆ V0 ⋆ R0) m) :
    (H0 ⋆ V0 ⋆ Kx ⋆ Co ⋆ Cs ⋆ Ar ⋆ (Kp ⋆ Hd ⋆ Cr ⋆ R0)) m :=
  by fperm hm

private theorem swf_join_core_mem {H0 V0 Kp Kx Hd Co Cs Ar Cr R0 : Mem 64 → Prop} {m : Mem 64}
    (hm : (H0 ⋆ V0 ⋆ Kx ⋆ Co ⋆ Cs ⋆ Ar ⋆ (Kp ⋆ Hd ⋆ Cr ⋆ R0)) m) :
    ((Kp ⋆ Kx) ⋆ (Hd ⋆ Co ⋆ Cs ⋆ Ar ⋆ Cr) ⋆ (H0 ⋆ V0 ⋆ R0)) m :=
  by fperm hm

private theorem swf_inner_mem_cast {H0 V0 Kx C1 C2 Ar R0 : Mem 64 → Prop} {m : Mem 64}
    (hm : (H0 ⋆ V0 ⋆ Kx ⋆ C1 ⋆ C2 ⋆ Ar ⋆ R0) m) :
    (Ar ⋆ Kx ⋆ V0 ⋆ (H0 ⋆ C1 ⋆ C2 ⋆ R0)) m :=
  by fperm hm

private theorem swf_repack_arr {H0 S0 V0 R0 : Mem 64 → Prop} {m : Mem 64}
    (hm : (S0 ⋆ (H0 ⋆ V0 ⋆ R0)) m) : (H0 ⋆ S0 ⋆ V0 ⋆ R0) m :=
  by fperm hm

private theorem swf_inner_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F_cur : List (List Nat)} {L : KittenLayout} {E : KittenSub} {ks : KittenState}
    {scr k_ext_sl ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {pExt pArena pVals : BitVec 64} {learned : Bool} {sz32 off32 : BitVec 32}
    {cv mv cid : Nat} {Jex : Tup Cont [[.bool, i32, i32]]} {R_in : Mem 64 → Prop} {ml : Mem 64}
    (hE_acap_lt : E.acap < dimacsBound) (_hE_cap : E.cap = L)
    (hmv_30 : mv < 2 ^ 30) (hcv_le : cv ≤ mv) (hval_len : vals.length = 2 * mv)
    (har_len : ar.length = E.acap) (harena_len : ks.arena.length = E.acap)
    (har_old : ∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?)
    (hknv_le : ks.nv.toNat ≤ L.maxV) (hkext_len : k_ext_sl.length = L.maxV)
    (hkext_get : ∀ ki < L.maxV, k_ext_sl[ki]?.getD 0#32 = scr[1280 + L.maxV + ki]?.getD 0#32)
    (hkext_lt : ∀ ki < ks.nv.toNat, (scr[1280 + L.maxV + ki]?.getD 0#32).toNat < cv)
    (hE : E.Valid) (hmv : ks.max_v = E.mv32)
    (hinv : KittenInv E.cap (ConeModelSet F_cur (sweepKExt L scr) ks.nv.toNat) ks)
    (hcid_lt : cid < ks.nc.toNat)
    (hcsz_eq : sz32.toNat = kittenClauseSize ks cid)
    (hoff_eq : off32.toNat = kittenClauseOff ks cid)
    (hml : (array (t := i32) pArena ar ⋆ array (t := i32) pExt k_ext_sl ⋆
      array (t := i8) pVals vals ⋆ R_in) ml)
    (hJex : ∀ (drop : Bool) (nz fj : BitVec 32), Jex.fst (drop, nz, fj, ()) ml) :
    wp Γ Q X (swFilterInnerSub pExt pArena pVals learned sz32 off32 Jex) ml := by
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hwf := hcl.cl_wf cid hcid_lt
  have hwf1 : off32.toNat + sz32.toNat ≤ ks.alen.toNat := by rw [hoff_eq, hcsz_eq]; exact hwf.1
  have hal_le : ks.alen.toNat ≤ E.acap := hcl.alen_le
  unfold swFilterInnerSub
  refine wp_loop_inv (ts := [i32, i32])
    (fun (_, fj, ()) me => me = ml ∧ fj.toNat ≤ sz32.toNat)
    (fun (_, fj, ()) _ => sz32.toNat - fj.toNat) ?_ ?_
  · intro _ hJi
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, Nat.zero_le _⟩
  · rintro _ ⟨nz, fj, ⟨⟩⟩ me ⟨hme, hfj_le⟩ hJi
    rw [Blocks.get_here]; subst me
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hfj_lt : fj.toNat < sz32.toNat := by assumption
          have hacap32 : E.acap < 2 ^ 32 := Nat.lt_trans hE_acap_lt (by decide)
          have hoffj_al : off32.toNat + fj.toNat < ks.alen.toNat :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hfj_lt _) hwf1
          have hoffj_cap : off32.toNat + fj.toNat < E.acap := Nat.lt_of_lt_of_le hoffj_al hal_le
          have hoffj_eq : (off32 + fj).toNat = off32.toNat + fj.toNat :=
            Common.bv32_add_toNat (Nat.lt_trans hoffj_cap hacap32)
          have hoffj_ar : off32.toNat + fj.toNat < ar.length := har_len.symm ▸ hoffj_cap
          have hoffj_ks : off32.toNat + fj.toNat < ks.arena.length := harena_len.symm ▸ hoffj_cap
          have hoffj_lt : (off32 + fj).toNat < ar.length := hoffj_eq ▸ hoffj_ar
          have hoffj_64 := Lib.KissatBvKit.bv32_zext64_lt hoffj_lt
          have har_eq_ks : ar[off32.toNat + fj.toNat]'hoffj_ar =
              ks.arena[off32.toNat + fj.toNat]'hoffj_ks := by
            have h := har_old _ hoffj_al
            rw [List.getElem?_eq_getElem hoffj_ar, List.getElem?_eq_getElem hoffj_ks,
              Option.some.injEq] at h
            exact h
          have hil_lt : (ar[off32.toNat + fj.toNat]'hoffj_ar).toNat < 2 * ks.nv.toNat := by
            rw [har_eq_ks]
            exact hwf.2.1 _ (swf_il_mem_lits hoff_eq (hcsz_eq ▸ hfj_lt) hoffj_ks)
          have hki_inb :
              ((ar[off32.toNat + fj.toNat]'hoffj_ar) >>> (1 : Nat)).toNat < k_ext_sl.length := by
            rw [hkext_len]
            exact Lib.KissatBvKit.bv32_shr1_nat_lt
              (Nat.lt_of_lt_of_le hil_lt (Nat.mul_le_mul_left 2 hknv_le))
          have hki_64 := Lib.KissatBvKit.bv32_zext64_lt hki_inb
          have hgl_mv := swf_gl_step hknv_le hcv_le hmv_30 hkext_len hkext_get hkext_lt hil_lt
          have hgl_inb :
              ((k_ext_sl[((ar[off32.toNat + fj.toNat]'hoffj_ar) >>> (1#32 : BitVec 32)).toNat]'
                hki_inb <<< (1#32 : BitVec 32)) |||
                ((ar[off32.toNat + fj.toNat]'hoffj_ar) &&& 1#32)).toNat < vals.length :=
            hval_len.symm ▸ hgl_mv
          have hgl_64 := Lib.KissatBvKit.bv32_zext64_lt hgl_inb
          have hfj1 : (fj + 1).toNat = fj.toNat + 1 :=
            Common.bv32_add_toNat (Nat.lt_of_le_of_lt (Nat.le_trans hfj_lt
              (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hwf1 hal_le))) hacap32)
          sym =>
            fsteps_nogrp
            · ftactic => exact hJex true nz fj
            · ftactic =>
                refine wp_join_state (fun x : Bool × BitVec 32 => (x.1, x.2, ()))
                  (fun _ me => me = ml) ?_ ?_
                · rintro _ ⟨_, nz'⟩ me hme
                  rw [Blocks.get_here]; subst me
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [hfj1]; exact sweep_sub_lt_sub (Nat.lt_succ_self _) hfj_lt
                    · ftactic => exact ⟨rfl, by rw [hfj1]; exact hfj_lt⟩
                · intro Jnx hJnx
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hJnx (false, nz + 1) ml rfl
                    · ftactic => exact hJex true (nz + 1) fj
                    · ftactic => exact hJnx (false, nz + 1) ml rfl
                    · ftactic => exact hJnx (false, nz) ml rfl
      · ftactic => exact hJex false nz fj

private theorem swf_core_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {hp : BitVec 64}
    {scr : List (BitVec 32)} {vals : List (BitVec 8)}
    {c_off c_cnt : BitVec 32} {Jdone : Tup Cont [[]]} {R : Mem 64 → Prop} {m : Mem 64}
    {k_in : Val i64 → Val i64 → Val Ty.bool → Val i32 → Val i32 →
      Tup Cont [[.bool, i32, i32]] → Expr Val Cont [i64]}
    (hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat)
    (hcap_lt : h.scratch_cap.toNat < dimacsBound)
    (hscr_len : scr.length = h.scratch_cap.toNat)
    (hinv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
      (ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) scr)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr))
    (hbd : c_off.toNat + c_cnt.toNat ≤
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).acap.toNat)
    (halen : 0 < c_cnt.toNat →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).alen.toNat ≤ c_off.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆
      array (t := i8) h.values vals ⋆ R) m)
    (hk_in : ∀ (L : KittenLayout) (E : KittenSub) (ks : KittenState)
        (k_ext_sl ar : List (BitVec 32)) (learned : Bool) (sz32 off32 : BitVec 32)
        (cid : Nat) (Jex : Tup Cont [[.bool, i32, i32]]) (R_in : Mem 64 → Prop) (ml : Mem 64),
      L = kittenLayoutOfCap h.scratch_cap.toNat →
      ks = kittenStateOfScratch L scr →
      E.Valid → E.cap = L → E.acap < dimacsBound → ks.max_v = E.mv32 →
      ks.nv.toNat ≤ L.maxV → ks.arena.length = E.acap → ar.length = E.acap →
      (∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) →
      k_ext_sl.length = L.maxV →
      (∀ ki < L.maxV, k_ext_sl[ki]?.getD 0#32 = scr[1280 + L.maxV + ki]?.getD 0#32) →
      KittenInv E.cap (ConeModelSet F_cur (sweepKExt L scr) ks.nv.toNat) ks →
      cid < ks.nc.toNat →
      sz32.toNat = kittenClauseSize ks cid →
      off32.toNat = kittenClauseOff ks cid →
      (array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆
        array (t := i32) (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV))) k_ext_sl ⋆
        array (t := i8) h.values vals ⋆ R_in) ml →
      (∀ (drop : Bool) (nz fj : BitVec 32), Jex.fst (drop, nz, fj, ()) ml) →
      wp Γ Q X (k_in (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oArena))
        h.values learned sz32 off32 Jex) ml)
    (hDone : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L scr
      let ks' := kittenStateOfScratch L scr'
      scr'.length = h.scratch_cap.toNat →
      (∀ i < L.k6Base, scr'[i]? = scr[i]?) →
      KittenInv L (ConeModelSet F_cur (sweepKExt L scr) ks.nv.toNat) ks' →
      ks'.nv = ks.nv → ks'.max_v = ks.max_v → ks'.acap = ks.acap →
      ks'.neq = ks.neq → kittenTailEq L ks ks' →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
        array (t := i8) h.values vals ⋆ R) m' →
      Jdone.fst () m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swFilterCoreSlice hp (L.kPtr h.scratch_buf) c_cnt c_off Jdone k_in) m := by
  obtain ⟨L, hL_eq⟩ : ∃ L, kittenLayoutOfCap h.scratch_cap.toNat = L := ⟨_, rfl⟩
  obtain ⟨ks, hks_eq⟩ : ∃ ks, kittenStateOfScratch L scr = ks := ⟨_, rfl⟩
  obtain ⟨E, hE_eq⟩ : ∃ E, kittenSubOf L ks.max_v.toNat = E := ⟨_, rfl⟩
  dsimp only; rw [hL_eq]
  rw [hL_eq, hks_eq] at hinv hbd halen
  have hL : L.Valid := hL_eq ▸ kittenLayoutOfCap_valid hscr_ge hcap_lt
  have hL_scr : L.scrLen = h.scratch_cap.toNat := hL_eq ▸ kittenLayoutOfCap_scrLen hscr_ge
  have hscr_L : scr.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hE : E.Valid := hE_eq ▸ kittenSubOf_valid hL ks.max_v.toNat
  have hE_cap : E.cap = L := hE_eq ▸ kittenSubOf_cap L ks.max_v.toNat
  have hE_eff : E.effV = ks.max_v.toNat := hE_eq ▸ kittenSubOf_effV hinv.heff
  have hE_mv : ks.max_v = E.mv32 := by dsimp only [KittenSub.mv32]; rw [hE_eff]; simp
  have hE_slab : kittenSubOfSlab L (scr.drop L.k6Base) = E := by
    rw [← hE_eq, ← hks_eq]; rfl
  have hE_acap_lt : E.acap < dimacsBound := (kittenSub_acap_bounds hE).2
  have hinvE : KittenInv E.cap (ConeModelSet F_cur (sweepKExt L scr) ks.nv.toNat) ks :=
    hE_cap.symm ▸ hinv
  have hsh : ks.ShapesOk E := hE_eq ▸ hinv.shapes
  have hcl := kittenInv_clauses_at hE hinvE hE_mv
  have hkh_len : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  unfold swFilterCoreSlice
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hcnt_pos : 0 < c_cnt.toNat := by assumption
        have halen_le : ks.alen.toNat ≤ c_off.toNat := halen hcnt_pos
        have hacap32 : E.acap < 2 ^ 32 := Nat.lt_trans hE_acap_lt (by decide)
        have hacap_eq : ks.acap.toNat = E.acap := by
          rw [hcl.acap_eq, Common.bv32_ofNat_toNat hacap32]
        have hbd_E : c_off.toNat + c_cnt.toNat ≤ E.acap := hacap_eq ▸ hbd
        have h21 : (kittenHdrWords ks)[21]'(hkh_len.symm ▸ (by decide)) = E.mv32 := hE_mv
        have h23 : (kittenHdrWords ks)[23]'(hkh_len.symm ▸ (by decide)) = E.mc32 := hcl.max_cl_eq
        have h1 : (kittenHdrWords ks)[1]'(hkh_len.symm ▸ (by decide)) = ks.nc := rfl
        have hknv_le : ks.nv.toNat ≤ L.maxV := Nat.le_trans hcl.nv_le (hE_cap ▸ hE.2.2.1)
        have hnc_le : ks.nc.toNat ≤ E.maxCl := hcl.nc_le
        have hclSz_len : ks.clSz.length = E.maxCl := hsh.clSz_len
        have hclOff_len : ks.clOff.length = E.maxCl := hsh.clOff_len
        have harena_len : ks.arena.length = E.acap := hsh.arena_len
        let k_pre := (scr.take L.k6Base).take (1280 + L.maxV)
        let k_ext_sl := (scr.take L.k6Base).drop (1280 + L.maxV)
        have htake_len : (scr.take L.k6Base).length = L.k6Base :=
          List.length_take_of_le (hscr_L.symm ▸
            Nat.le_trans (Nat.le_add_right L.k6Base L.k6Fixed) (Nat.le_add_right _ L.acap))
        have hkpre_le : 1280 + L.maxV ≤ L.k6Base := by
          unfold KittenLayout.k6Base; rw [Nat.two_mul, ← Nat.add_assoc]; exact Nat.le_add_right _ _
        have hkpre_len : k_pre.length = 1280 + L.maxV :=
          List.length_take_of_le (htake_len.symm ▸ hkpre_le)
        have hkext_len : k_ext_sl.length = L.maxV := by
          dsimp only [k_ext_sl]
          rw [List.length_drop, htake_len, KittenLayout.k6Base, Nat.two_mul, ← Nat.add_assoc,
            Nat.add_sub_cancel_left]
        have hkext_get : ∀ ki < L.maxV,
            k_ext_sl[ki]?.getD 0#32 = scr[1280 + L.maxV + ki]?.getD 0#32 := fun ki hki => by
          dsimp only [k_ext_sl]
          rw [List.getElem?_drop,
            List.getElem?_take_of_lt (sweep_k6_sub_add_lt hki (Nat.le_refl L.k6Base))]
        have hpre_split : array (t := i32) h.scratch_buf (scr.take L.k6Base) =
            (array (t := i32) h.scratch_buf k_pre ⋆
              array (t := i32) (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)))
                k_ext_sl) := by
          have heq := List.take_append_drop (1280 + L.maxV) (scr.take L.k6Base)
          rw [← heq, array_append, hkpre_len]; rfl
        have hks_slab : KittenState.ofSlab L (scr.drop L.k6Base) = ks := hks_eq
        have hm_split :
            (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
              array (t := i32) (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV))) k_ext_sl ⋆
              array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
              array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
              array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
              (array (t := i32) h.scratch_buf k_pre ⋆
                array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
                kittenCoreRest E (L.kPtr h.scratch_buf) ks ⋆ R)) m := by
          rw [array_scratch_eq_kitten hL hscr_L, hE_slab, hks_slab, kittenMem_eq_core,
            hpre_split] at hm
          exact swf_split_core_mem hm
        clear hm
        let Rrest : Mem 64 → Prop :=
          array (t := i32) h.scratch_buf k_pre ⋆
          array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
          kittenCoreRest E (L.kPtr h.scratch_buf) ks ⋆ R
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [h21, h23, h1, swp_ptr_clOff (L.kPtr h.scratch_buf) hE,
              swp_ptr_clSz_step (L.kPtr h.scratch_buf) hE,
              swp_ptr_arena_step (L.kPtr h.scratch_buf) hE]
            refine wp_loop_inv (ts := [i32])
              (fun (fi, ()) ml => fi.toNat ≤ c_cnt.toNat ∧
                ∃ ar : List (BitVec 32), ar.length = E.acap ∧
                  (∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) ∧
                  (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                    array (t := i32) (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)))
                      k_ext_sl ⋆
                    array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oClOff))
                      ks.clOff ⋆
                    array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oClSz))
                      ks.clSz ⋆
                    array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆
                    Rrest) ml)
              (fun (fi, ()) _ => c_cnt.toNat - fi.toNat) ?_ ?_
            · intro _ hJ
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact ⟨Nat.zero_le _, ks.arena, harena_len, fun _ _ => rfl, hm_split⟩
            · rintro _ ⟨fi, ⟨⟩⟩ ml ⟨hfi_le, ar, har_len, har_old, hml⟩ hJ
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hfi_lt : fi.toNat < c_cnt.toNat := by assumption
                    have hpos_cap : c_off.toNat + fi.toNat < E.acap :=
                      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hfi_lt _) hbd_E
                    have hfi1 : (fi + 1).toNat = fi.toNat + 1 :=
                      Common.bv32_add_toNat (Nat.lt_of_le_of_lt
                        (Nat.le_trans hfi_lt (Nat.le_trans (Nat.le_add_left _ _) hbd_E)) hacap32)
                    have hpos_eq : (c_off + fi).toNat = c_off.toNat + fi.toNat :=
                      Common.bv32_add_toNat (Nat.lt_trans hpos_cap hacap32)
                    have hpos_lt : (c_off + fi).toNat < ar.length := by
                      rw [har_len, hpos_eq]; exact hpos_cap
                    have hpos_inb64 := Lib.KissatBvKit.bv32_zext64_lt hpos_lt
                    refine wp_join_state (fun _ : Unit => ())
                      (fun _ m1 => ∃ ar1 : List (BitVec 32), ar1.length = E.acap ∧
                        (∀ i < ks.alen.toNat, ar1[i]? = ks.arena[i]?) ∧
                        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                          array (t := i32) (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)))
                            k_ext_sl ⋆
                          array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oClOff))
                            ks.clOff ⋆
                          array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oClSz))
                            ks.clSz ⋆
                          array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oArena))
                            ar1 ⋆ Rrest) m1) ?_ ?_
                    · rintro _ _ m1 ⟨ar1, har1_len, har1_old, hm1⟩
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        · ftactic => rw [hfi1]; exact sweep_sub_lt_sub (Nat.lt_succ_self _) hfi_lt
                        · ftactic =>
                            exact ⟨by rw [hfi1]; exact hfi_lt, ar1, har1_len, har1_old, hm1⟩
                    · intro Jfi hJfi
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hpos_nat : c_off.toNat + fi.toNat < ar.length := by
                              rw [← hpos_eq]; exact hpos_lt
                            let cid := ar[c_off.toNat + fi.toNat]'hpos_nat
                            have hcid_lt : cid.toNat < ks.nc.toNat := by assumption
                            have hcid_clSz : cid.toNat < ks.clSz.length := by
                              rw [hclSz_len]; exact Nat.lt_of_lt_of_le hcid_lt hnc_le
                            have hcid_clOff : cid.toNat < ks.clOff.length := by
                              rw [hclOff_len]; exact Nat.lt_of_lt_of_le hcid_lt hnc_le
                            have hcid_s64 :
                                ((ar[c_off.toNat + fi.toNat]'hpos_nat).setWidth 64).toNat <
                                  ks.clSz.length := Lib.KissatBvKit.bv32_zext64_lt hcid_clSz
                            have hcid_o64 :
                                ((ar[c_off.toNat + fi.toNat]'hpos_nat).setWidth 64).toNat <
                                  ks.clOff.length := Lib.KissatBvKit.bv32_zext64_lt hcid_clOff
                            have hcsz_eq : ((ks.clSz[cid.toNat]'hcid_clSz) &&& 0x3FFF#32).toNat =
                                kittenClauseSize ks cid.toNat := by
                              unfold kittenClauseSize
                              rw [List.getElem?_eq_getElem hcid_clSz, Option.getD_some]
                            have hoff_eq : (ks.clOff[cid.toNat]'hcid_clOff).toNat =
                                kittenClauseOff ks cid.toNat := by
                              unfold kittenClauseOff
                              rw [List.getElem?_eq_getElem hcid_clOff, Option.getD_some]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_state
                                  (fun x : Bool × BitVec 32 × BitVec 32 => (x.1, x.2.1, x.2.2, ()))
                                  (fun _ me => me = ml) ?_ ?_
                                · rintro _ ⟨drop, _, _⟩ me hme
                                  rw [Blocks.get_here]; subst me
                                  refine wp_unroll_group fun JsD hJsD => ?_
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        rename_i _ par hpar _ hm_st
                                        exact hJfi () _ ⟨par, by rw [hpar]; simp [har_len],
                                          fun i hi => by
                                            rw [hpar, List.getElem?_set_ne (Nat.ne_of_gt
                                              (Nat.lt_of_lt_of_le hi (Nat.le_trans halen_le
                                                (Nat.le_add_right _ _))))]
                                            exact har_old i hi,
                                          by fperm hm_st⟩
                                    · ftactic => exact hJfi () ml ⟨ar, har_len, har_old, hml⟩
                                · intro Jex hJex
                                  exact hk_in L E ks k_ext_sl ar _ _ _ cid.toNat (Jex, ()) _ ml
                                    hL_eq.symm hks_eq.symm hE hE_cap hE_acap_lt hE_mv hknv_le
                                    harena_len har_len har_old hkext_len hkext_get hinvE hcid_lt
                                    hcsz_eq hoff_eq (swf_inner_mem_cast hml)
                                    (fun d nz fj => hJex (d, nz, fj) ml rfl)
                        · ftactic => exact hJfi () ml ⟨ar, har_len, har_old, hml⟩
                · ftactic =>
                    let ks' : KittenState := { ks with arena := ar }
                    have hsh' : ks'.ShapesOk E := { hsh with arena_len := har_len }
                    have hinv' : KittenInv L
                        (ConeModelSet F_cur (sweepKExt L scr) ks.nv.toNat) ks' :=
                      hE_cap ▸ ksc_inv_of_arena_eq
                        (P := ConeModelSet F_cur (sweepKExt L scr) ks.nv.toNat)
                        hE hinvE hE_mv har_len har_old
                    have htl' : kittenTailEq L ks ks' :=
                      ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
                    have hm_k :
                        (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆
                          kittenMem E (L.kPtr h.scratch_buf) ks' ⋆
                          (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ R)) ml := by
                      rw [hpre_split, kittenMem_eq_core]
                      exact swf_join_core_mem hml
                    obtain ⟨hscr'_len, hpre', hof', hm_arr⟩ := sim_join_scratch
                      (R0 := Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ R)
                      hL_scr hscr_len hE hE_cap hsh' hE_mv hm_k
                    have hDone' := hDone (scr.take L.k6Base ++ kittenToSlab ks') ml hscr'_len
                      (hL_eq.symm ▸ hpre') (by rw [hL_eq, hks_eq, hof']; exact hinv')
                      (by rw [hL_eq, hks_eq, hof']) (by rw [hL_eq, hks_eq, hof'])
                      (by rw [hL_eq, hks_eq, hof']) (by rw [hL_eq, hks_eq, hof'])
                      (by rw [hL_eq, hks_eq, hof']; exact htl')
                      (swf_repack_arr hm_arr)
                    exact hDone'
    · ftactic =>
        exact hDone scr m hscr_len (fun _ _ => rfl) (by rw [hL_eq, hks_eq]; exact hinv)
          rfl rfl rfl rfl (Kitten.kittenTailEq_refl _ _) hm

/-- Reusable FrameCalc WP proof for the inline `if (c_cnt > 0u) { ... }` core-filter block.
Only modifies `arena[c_off .. c_off + c_cnt)` (above `ks.alen`), preserving `KittenInv`,
`kittenTailEq`, `scr[0 ..< L.k6Base)`, `nv`, `max_v`, `acap`, `neq`, and `arena` above
`c_off + c_cnt`. -/
public theorem sweep_filter_core_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {hp : BitVec 64}
    {scr : List (BitVec 32)} {vals : List (BitVec 8)}
    {c_off c_cnt : BitVec 32} {Jdone : Tup Cont [[]]} {R : Mem 64 → Prop} {m : Mem 64}
    (hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat)
    (hcap_lt : h.scratch_cap.toNat < dimacsBound)
    (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hscr_len : scr.length = h.scratch_cap.toNat)
    (hval_len : vals.length = 2 * h.max_vars.toNat)
    (hinv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
      (ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) scr)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr))
    (hkext_lt : ∀ ki < (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat,
      (scr[1280 + kittenMaxVars h.scratch_cap.toNat + ki]?.getD 0#32).toNat < h.cur_vars.toNat)
    (hbd : c_off.toNat + c_cnt.toNat ≤
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).acap.toNat)
    (halen : 0 < c_cnt.toNat →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).alen.toNat ≤ c_off.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆
      array (t := i8) h.values vals ⋆ R) m)
    (hDone : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L scr
      let ks' := kittenStateOfScratch L scr'
      scr'.length = h.scratch_cap.toNat →
      (∀ i < L.k6Base, scr'[i]? = scr[i]?) →
      KittenInv L (ConeModelSet F_cur (sweepKExt L scr) ks.nv.toNat) ks' →
      ks'.nv = ks.nv → ks'.max_v = ks.max_v → ks'.acap = ks.acap →
      ks'.neq = ks.neq → kittenTailEq L ks ks' →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
        array (t := i8) h.values vals ⋆ R) m' →
      Jdone.fst () m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swFilterCoreSub hp (L.kPtr h.scratch_buf)
      (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV))) c_cnt c_off Jdone) m := by
  dsimp only
  rw [swFilterCoreSub_decomp]
  have hmv_30 : h.max_vars.toNat < 2 ^ 30 := sweep_lt30_of_db hmv_lt
  refine swf_core_slice_wp hscr_ge hcap_lt hscr_len hinv hbd halen hm ?_ hDone
  intro L E ks k_ext_sl ar learned sz32 off32 cid Jex R_in ml hL_eq hks_eq hE hE_cap hE_acap_lt
    hE_mv hknv_le harena_len har_len har_old hkext_len hkext_get hinvE hcid_lt hcsz_eq hoff_eq
    hml hJex
  have hkext_lt' : ∀ ki < ks.nv.toNat,
      (scr[1280 + L.maxV + ki]?.getD 0#32).toNat < h.cur_vars.toNat := by
    rw [hks_eq, hL_eq]; exact hkext_lt
  rw [← hL_eq]
  exact swf_inner_loop_wp hE_acap_lt hE_cap hmv_30 hcv_le hval_len har_len harena_len har_old
    hknv_le hkext_len hkext_get hkext_lt' hE hE_mv hinvE hcid_lt hcsz_eq hoff_eq hml hJex

end CoreFilter

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
