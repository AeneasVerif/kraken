/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_backbone_units
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_solve
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_refine_partition_stack
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_apply_core
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_flip_literal
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_save_core_to_top
public import LeanQbe.T.Examples.Kissat.Spec.Lib.KittenFull
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.PartHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.DriverHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-! # FrameCalc WP Proof for `kissat_sweep_backbone_units` -/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat LeanQbe.T LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Clause LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

/-! ## 1. Loop State Invariant & `ArrSet` Carve/Merge Lemmas -/

private structure UnitsStateInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h₀ : FullHdr) (hp : BitVec 64) (nv : BitVec 32) (vs₀ : ArrVals)
    (h' : FullHdr) (vs' : ArrVals) (bb_n part_n : BitVec 32) : Prop where
  fr : SweepDenseFrame h₀ h'
  cv : h'.cur_vars = h₀.cur_vars
  fuel : h'.fuel.toNat ≤ h₀.fuel.toNat
  bounds : SweepHdrBounds h'
  khdr : SweepKittenHdr h' hp
  core : SweepCoreInvW F0 F_cur h' vs'
  lens : ArrLensOk h' sweepUnitsArrs vs'
  out : ∀ a : ArrayFieldTag, a ∉ sweepUnitsArrs → vs' a = vs₀ a
  ar : vs'.arena = vs₀.arena
  ws1 : vs'.work_stk1 = vs₀.work_stk1
  gu_other : ∀ i < 64, i ≠ 2 → i ≠ 3 → vs'.glue_used[i]? = vs₀.glue_used[i]?
  scr_pre : ∀ i < (kittenLayoutOfCap h₀.scratch_cap.toNat).k6Base,
    vs'.scratch_buf[i]? = vs₀.scratch_buf[i]?
  cone : SweepConeOk F_cur h' vs' nv.toNat
  hwm : SweepHwmOk h' vs'.glue_used vs'.scratch_buf
  mv_eq : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).max_v =
    (kittenStateOfScratch (kittenLayoutOfCap h₀.scratch_cap.toNat) vs₀.scratch_buf).max_v
  nv_eq : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).nv =
    (kittenStateOfScratch (kittenLayoutOfCap h₀.scratch_cap.toNat) vs₀.scratch_buf).nv
  bb_n_le : bb_n.toNat ≤ h'.max_vars.toNat
  bb_ok : ∀ idx < bb_n.toNat,
    (vs'.shrink_stk[idx]?.getD 0#32).toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).nv.toNat
  part_ok : SweepPartStackOk
    (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).nv.toNat
    h'.max_vars.toNat part_n.toNat vs'.sim_sig

private def sweepKvalsRest (E : KittenSub) (kp : BitVec 64) (ks : KittenState) : Mem 64 → Prop :=
  let off := fun k => kp + BitVec.ofNat 64 (4 * k)
  array (t := i32) kp (kittenHdrWords ks) ⋆ array (t := i32) (off E.oLvl) ks.lvlArr ⋆
  array (t := i32) (off E.oRsn) ks.rsn ⋆ array (t := i32) (off E.oQPrev) ks.qprev ⋆
  array (t := i32) (off E.oQNext) ks.qnext ⋆ array (t := i32) (off E.oQStamp) ks.qstampArr ⋆
  array (t := i32) (off E.oTrl) ks.trl ⋆ array (t := i32) (off E.oFlags) ks.flags ⋆
  array (t := i32) (off E.oAna) ks.ana ⋆ array (t := i32) (off E.oKl) ks.kl ⋆
  array (t := i32) (off E.oAssump) ks.assump ⋆ array (t := i32) (off E.oWHead) ks.whead ⋆
  array (t := i32) (off E.oWLink) (kittenInterleave ks.wnext ks.wblit) ⋆
  array (t := i32) (off E.oClOff) ks.clOff ⋆ array (t := i32) (off E.oClSz) ks.clSz ⋆
  array (t := i32) (off E.oWTail) ks.wtail ⋆ array (t := i32) (off E.oUnits) ks.units ⋆
  array (t := i32) (off E.oArena) ks.arena

private def sweepKvalsLvlRest (E : KittenSub) (kp : BitVec 64) (ks : KittenState) :
    Mem 64 → Prop :=
  let off := fun k => kp + BitVec.ofNat 64 (4 * k)
  array (t := i32) kp (kittenHdrWords ks) ⋆
  array (t := i32) (off E.oRsn) ks.rsn ⋆ array (t := i32) (off E.oQPrev) ks.qprev ⋆
  array (t := i32) (off E.oQNext) ks.qnext ⋆ array (t := i32) (off E.oQStamp) ks.qstampArr ⋆
  array (t := i32) (off E.oTrl) ks.trl ⋆ array (t := i32) (off E.oFlags) ks.flags ⋆
  array (t := i32) (off E.oAna) ks.ana ⋆ array (t := i32) (off E.oKl) ks.kl ⋆
  array (t := i32) (off E.oAssump) ks.assump ⋆ array (t := i32) (off E.oWHead) ks.whead ⋆
  array (t := i32) (off E.oWLink) (kittenInterleave ks.wnext ks.wblit) ⋆
  array (t := i32) (off E.oClOff) ks.clOff ⋆ array (t := i32) (off E.oClSz) ks.clSz ⋆
  array (t := i32) (off E.oWTail) ks.wtail ⋆ array (t := i32) (off E.oUnits) ks.units ⋆
  array (t := i32) (off E.oArena) ks.arena

private theorem sweep_expose_kvals_op {L : KittenLayout} {P : (Nat → Bool) → Prop} {p : BitVec 64}
    {scr : List (BitVec 32)} (hL : L.Valid) (hlen : scr.length = L.scrLen)
    (hinv : KittenInv L P (kittenStateOfScratch L scr)) :
    let ks := kittenStateOfScratch L scr; let E := kittenSubOf L ks.max_v.toNat
    array (t := i32) p scr = (array (t := i32) p (scr.take L.k6Base) ⋆
      array (t := i8) (L.kPtr p + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
      sweepKvalsRest E (L.kPtr p) ks) :=
  sweep_expose_kvals hL hlen hinv

private theorem sweep_expose_kvals_lvl_op {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {p : BitVec 64} {scr : List (BitVec 32)} (hL : L.Valid) (hlen : scr.length = L.scrLen)
    (hinv : KittenInv L P (kittenStateOfScratch L scr)) :
    let ks := kittenStateOfScratch L scr; let E := kittenSubOf L ks.max_v.toNat
    array (t := i32) p scr = (array (t := i32) p (scr.take L.k6Base) ⋆
      array (t := i32) (L.kPtr p + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
      array (t := i8) (L.kPtr p + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
      sweepKvalsLvlRest E (L.kPtr p) ks) :=
  sweep_expose_kvals_lvl hL hlen hinv

attribute [irreducible] sweepKvalsRest sweepKvalsLvlRest

private theorem sweepUnits_carve_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepUnitsArrs vs = (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h (sweepUnitsArrs.erase .scratch_buf) vs) := by
  simpa only [arrAtom] using ArrSet.extract (h := h) (as := sweepUnitsArrs) (vs := vs)
    (a := .scratch_buf) (by decide)

private theorem sweepUnits_carve_gu_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepUnitsArrs vs = (array (t := i32) h.glue_used vs.glue_used ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h (sweepUnitsArrs.filter (· ∉ [.glue_used, .scratch_buf])) vs) := by
  rw [ArrSet.carve [.glue_used, .scratch_buf] (by decide) sweepUnitsArrs_nodup (by decide)]
  simp only [ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp, arrAtom]

private theorem sweepUnits_carve_init (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepUnitsArrs vs = (array (t := i32) h.min_clr vs.min_clr ⋆
      array (t := i32) h.shrink_stk vs.shrink_stk ⋆ array (t := i64) h.sim_sig vs.sim_sig ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h (sweepUnitsArrs.filter (· ∉
        [.min_clr, .shrink_stk, .sim_sig, .work_stk1, .flags, .values, .scratch_buf])) vs) := by
  rw [ArrSet.carve [.min_clr, .shrink_stk, .sim_sig, .work_stk1, .flags, .values, .scratch_buf]
    (by decide) sweepUnitsArrs_nodup (by decide)]
  simp only [ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp, arrAtom, array64_eq_array]
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem sweepUnits_carve_body (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepUnitsArrs vs = (array (t := i32) h.shrink_stk vs.shrink_stk ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h (sweepUnitsArrs.filter
        (· ∉ [.shrink_stk, .flags, .values, .scratch_buf])) vs) := by
  rw [ArrSet.carve [.shrink_stk, .flags, .values, .scratch_buf]
    (by decide) sweepUnitsArrs_nodup (by decide)]
  simp only [ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp, arrAtom]
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem sweepUnits_carve_bb (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepUnitsArrs vs = (array (t := i32) h.shrink_stk vs.shrink_stk ⋆
      ArrSet h (sweepUnitsArrs.erase .shrink_stk) vs) := by
  simpa only [arrAtom] using ArrSet.extract (h := h) (as := sweepUnitsArrs) (vs := vs)
    (a := .shrink_stk) (by decide)

private theorem sweepUnits_set_scr_mem {h h' : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h.CfgEq h') (hscr_ptr : h'.scratch_buf = h.scratch_buf)
    (hm : (Eq (h'.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
      ArrSet h (sweepUnitsArrs.erase .scratch_buf) vs ⋆ R) m) :
    (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs (vs.set .scratch_buf scr') ⋆ R) m := by
  have hrest : ArrSet h (sweepUnitsArrs.erase .scratch_buf) vs =
      ArrSet h' (sweepUnitsArrs.erase .scratch_buf) (vs.set .scratch_buf scr') := by
    rw [ArrSet.congr_hdr hcfg]; arr_congr
  rw [hrest] at hm; rw [sweepUnits_carve_scr h' (vs.set .scratch_buf scr'), hscr_ptr]
  change (Eq (h'.At hp) ⋆ (array (t := i32) h.scratch_buf scr' ⋆
    ArrSet h' (sweepUnitsArrs.erase .scratch_buf) (vs.set .scratch_buf scr')) ⋆ R) m
  framecalc

private theorem sweepUnits_set_gu_scr_mem {h h' : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {gu' scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h.CfgEq h') (hgu_ptr : h'.glue_used = h.glue_used)
    (hscr_ptr : h'.scratch_buf = h.scratch_buf)
    (hm : (Eq (h'.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
      array (t := i32) h.scratch_buf scr' ⋆
      ArrSet h (sweepUnitsArrs.filter (· ∉ [.glue_used, .scratch_buf])) vs ⋆ R) m) :
    (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs
      ((vs.set .glue_used gu').set .scratch_buf scr') ⋆ R) m := by
  let vs' := (vs.set .glue_used gu').set .scratch_buf scr'
  have hrest : ArrSet h (sweepUnitsArrs.filter (· ∉ [.glue_used, .scratch_buf])) vs =
      ArrSet h' (sweepUnitsArrs.filter (· ∉ [.glue_used, .scratch_buf])) vs' := by
    rw [ArrSet.congr_hdr hcfg]; arr_congr
  rw [hrest] at hm; rw [sweepUnits_carve_gu_scr h' vs', hgu_ptr, hscr_ptr]
  change (Eq (h'.At hp) ⋆ (array (t := i32) h.glue_used gu' ⋆
    array (t := i32) h.scratch_buf scr' ⋆
    ArrSet h' (sweepUnitsArrs.filter (· ∉ [.glue_used, .scratch_buf])) vs') ⋆ R) m
  framecalc

private theorem sweepUnits_set_bb_mem {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {bb' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.shrink_stk bb' ⋆
      ArrSet h (sweepUnitsArrs.erase .shrink_stk) vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs (vs.set .shrink_stk bb') ⋆ R) m := by
  have hrest : ArrSet h (sweepUnitsArrs.erase .shrink_stk) vs =
      ArrSet h (sweepUnitsArrs.erase .shrink_stk) (vs.set .shrink_stk bb') := by arr_congr
  rw [hrest] at hm; rw [sweepUnits_carve_bb h (vs.set .shrink_stk bb')]
  change (Eq (h.At hp) ⋆ (array (t := i32) h.shrink_stk bb' ⋆
    ArrSet h (sweepUnitsArrs.erase .shrink_stk) (vs.set .shrink_stk bb')) ⋆ R) m
  framecalc

private theorem sweepUnits_set_init_mem {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {ce' bb' : List (BitVec 32)} {sig' : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.min_clr ce' ⋆
      array (t := i32) h.shrink_stk bb' ⋆ array (t := i64) h.sim_sig sig' ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h (sweepUnitsArrs.filter
        (· ∉ [.min_clr, .shrink_stk, .sim_sig, .work_stk1, .flags, .values, .scratch_buf])) vs ⋆
      R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs
      (((vs.set .min_clr ce').set .shrink_stk bb').set .sim_sig sig') ⋆ R) m := by
  let vs' := ((vs.set .min_clr ce').set .shrink_stk bb').set .sim_sig sig'
  have hrest : ArrSet h (sweepUnitsArrs.filter
      (· ∉ [.min_clr, .shrink_stk, .sim_sig, .work_stk1, .flags, .values, .scratch_buf])) vs =
      ArrSet h (sweepUnitsArrs.filter
      (· ∉ [.min_clr, .shrink_stk, .sim_sig, .work_stk1, .flags, .values, .scratch_buf])) vs' := by
    arr_congr
  rw [hrest] at hm; rw [sweepUnits_carve_init h vs']
  change (Eq (h.At hp) ⋆ (array (t := i32) h.min_clr ce' ⋆
    array (t := i32) h.shrink_stk bb' ⋆ array (t := i64) h.sim_sig sig' ⋆
    array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.flags vs.flags ⋆
    array (t := i8) h.values vs.values ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
    ArrSet h (sweepUnitsArrs.filter
      (· ∉ [.min_clr, .shrink_stk, .sim_sig, .work_stk1, .flags, .values, .scratch_buf])) vs') ⋆
    R) m
  framecalc

/-! ## 2. Pure State-Update & Init-Loop Helpers -/

private abbrev UnitsPost (F0 : CNF Nat) (F_cur : List (List Nat)) (h₀ : FullHdr)
    (hp : BitVec 64) (nv : BitVec 32) (vs₀ : ArrVals) (R : Mem 64 → Prop)
    (Q : BitVec 64 × PUnit → Mem 64 → Prop) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    let L := kittenLayoutOfCap h'.scratch_cap.toNat
    let ks' := kittenStateOfScratch L vs'.scratch_buf
    SweepDenseFrame h₀ h' → h'.cur_vars = h₀.cur_vars → h'.fuel.toNat ≤ h₀.fuel.toNat →
    SweepHdrBounds h' → SweepCoreInvW F0 F_cur h' vs' → ArrLensOk h' sweepUnitsArrs vs' →
    (∀ a : ArrayFieldTag, a ∉ sweepUnitsArrs → vs' a = vs₀ a) →
    vs'.arena = vs₀.arena → vs'.work_stk1 = vs₀.work_stk1 →
    (∀ i < 64, i ≠ 2 → i ≠ 3 → vs'.glue_used[i]? = vs₀.glue_used[i]?) →
    (∀ i < L.k6Base, vs'.scratch_buf[i]? = vs₀.scratch_buf[i]?) →
    SweepConeOk F_cur h' vs' nv.toNat →
    SweepHwmOk h' vs'.glue_used vs'.scratch_buf →
    (r = 0xFFFFFFFFFFFFFFFF#64 → F0.Unsat) →
    (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
      r.toNat ≤ 2 * h'.max_vars.toNat ∧
      SweepPartStackOk ks'.nv.toNat h'.max_vars.toNat r.toNat vs'.sim_sig) →
    (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' → Q (r, ()) m'

private theorem units_ret_unsat {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hQ : UnitsPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n) (huns : F0.Unsat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) m :=
  have hsc : h.scratch_cap = h₀.scratch_cap := congrArg FullHdrCfg.scratch_cap hu.fr.hdr.cfg
  hQ 0xFFFFFFFFFFFFFFFF#64 h vs m hu.fr hu.cv hu.fuel hu.bounds hu.core hu.lens hu.out hu.ar hu.ws1
    hu.gu_other (by rw [hsc]; exact hu.scr_pre)
    hu.cone hu.hwm (fun _ => huns) (fun hne => absurd rfl hne) hm

private theorem units_ret_part {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hQ : UnitsPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m) :
    Q (BitVec.setWidth 64 part_n, ()) m := by
  have hsc : h.scratch_cap = h₀.scratch_cap := congrArg FullHdrCfg.scratch_cap hu.fr.hdr.cfg
  have hsw : (BitVec.setWidth 64 part_n).toNat = part_n.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans part_n.isLt (by decide))]
  have hne : BitVec.setWidth 64 part_n ≠ 0xFFFFFFFFFFFFFFFF#64 := fun he => by
    have h1 := congrArg BitVec.toNat he; rw [hsw] at h1
    have h2 := part_n.isLt; simp at h1; omega
  exact hQ (BitVec.setWidth 64 part_n) h vs m hu.fr hu.cv hu.fuel hu.bounds hu.core hu.lens hu.out
    hu.ar hu.ws1 hu.gu_other (by rw [hsc]; exact hu.scr_pre)
    hu.cone hu.hwm (fun he => absurd he hne)
    (fun _ => by rw [hsw]; exact ⟨hu.part_ok.1, hu.part_ok⟩) hm

private theorem unitsInv_scr_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h₀ h h' : FullHdr} {hp : BitVec 64} {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals}
    {gu' scr' : List (BitVec 32)}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hcfg : h.CfgEq h') (hfr' : SweepDenseFrame h h') (hcv' : h'.cur_vars = h.cur_vars)
    (hwl' : h'.wlen = h.wlen) (hte' : h'.trail_end = h.trail_end)
    (hfuel' : h'.fuel.toNat ≤ h.fuel.toNat) (hb' : SweepHdrBounds h') (hk' : SweepKittenHdr h' hp)
    (hinc' : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (hgu_len : gu'.length = 64)
    (hgu_other : ∀ i < 64, i ≠ 2 → i ≠ 3 → gu'[i]? = vs.glue_used[i]?)
    (hlen' : scr'.length = h'.scratch_cap.toNat)
    (hpre' : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base,
      scr'[i]? = vs.scratch_buf[i]?)
    (hinv' : KittenInv (kittenLayoutOfCap h'.scratch_cap.toNat)
      (ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr'))
    (hnv' : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').nv =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv)
    (hmv' : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').max_v =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v)
    (hhwm' : SweepHwmOk h' gu' scr') :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h'
      ((vs.set .glue_used gu').set .scratch_buf scr') bb_n part_n := by
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hsc0 : h.scratch_cap = h₀.scratch_cap := congrArg FullHdrCfg.scratch_cap hu.fr.hdr.cfg
  have hmv0 : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  let vs' := (vs.set .glue_used gu').set .scratch_buf scr'
  have hlens' : ArrLensOk h' sweepUnitsArrs vs' :=
    arrLensOk_set (arrLensOk_set (arrLensOk_congr_hdr hcfg hu.lens) .glue_used gu' hgu_len)
      .scratch_buf scr' hlen'
  have hne_out : ∀ a : ArrayFieldTag, a ∉ sweepUnitsArrs → vs' a = vs a := fun a ha => by
    dsimp only [vs']
    rw [ArrVals.get_set_ne (vs.set .glue_used gu') (a := .scratch_buf) (b := a)
        (fun he => ha (by subst he; decide)) scr',
      ArrVals.get_set_ne vs (a := .glue_used) (b := a)
        (fun he => ha (by subst he; decide)) gu']
  exact
    { fr := hu.fr.trans hfr', cv := hcv'.trans hu.cv, fuel := Nat.le_trans hfuel' hu.fuel
      bounds := hb', khdr := hk'
      core := sweepCoreInvW_congr hu.core hcv' hfr'.arena_len hwl' hfr'.dense_mode
        hfr'.cur_level_zero hte' hinc' rfl rfl rfl rfl rfl rfl rfl rfl rfl
      lens := hlens'
      out := fun a ha => (hne_out a ha).trans (hu.out a ha)
      ar := hu.ar, ws1 := hu.ws1
      gu_other := fun i hi h2 h3 => (hgu_other i hi h2 h3).trans (hu.gu_other i hi h2 h3)
      scr_pre := fun i hi => (hpre' i (hsc0 ▸ hi)).trans (hu.scr_pre i hi)
      cone := sweepConeOk_congr hu.cone hsc hcv' rfl hpre' (hsc ▸ hinv') (hsc ▸ hnv')
      hwm := hhwm', mv_eq := hmv'.trans hu.mv_eq, nv_eq := hnv'.trans hu.nv_eq
      bb_n_le := hmv0 ▸ hu.bb_n_le
      bb_ok := fun idx hi => by
        change (vs.shrink_stk[idx]?.getD 0#32).toNat <
          2 * (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').nv.toNat
        rw [hnv']; exact hu.bb_ok idx hi
      part_ok := by
        change SweepPartStackOk
          (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').nv.toNat
          h'.max_vars.toNat part_n.toNat vs.sim_sig
        rw [hnv', hmv0]; exact hu.part_ok }

private theorem unitsInv_scr_only_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h₀ h : FullHdr} {hp : BitVec 64} {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals}
    {scr' : List (BitVec 32)}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hlen' : scr'.length = h.scratch_cap.toNat)
    (hpre' : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base,
      scr'[i]? = vs.scratch_buf[i]?)
    (hinv' : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
      (ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr'))
    (hnv' : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv)
    (hmv' : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').max_v =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v)
    (hhwm' : SweepHwmOk h vs.glue_used scr') :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .scratch_buf scr') bb_n part_n := by
  have hgu_len : vs.glue_used.length = 64 := hu.lens .glue_used (by decide)
  have hupd := unitsInv_scr_upd hu rfl (SweepDenseFrame.refl hu.core.cur_level_zero) rfl rfl rfl
    (Nat.le_refl _) hu.bounds hu.khdr hu.core.witness.inconsistent_sound hgu_len
    (fun _ _ _ _ => rfl) hlen' hpre' hinv' hnv' hmv' hhwm'
  have hset_id : vs.set .glue_used vs.glue_used = vs := by
    cases vs; rfl
  rwa [hset_id] at hupd

private theorem unitsInv_set_bb {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv bb_n bb_n' part_n : BitVec 32} {vs₀ vs : ArrVals}
    {bb' : List (BitVec 32)}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hlen : bb'.length = h.max_vars.toNat) (hle : bb_n'.toNat ≤ h.max_vars.toNat)
    (hok : ∀ idx < bb_n'.toNat,
      (bb'[idx]?.getD 0#32).toNat <
        2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
          vs.scratch_buf).nv.toNat) :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .shrink_stk bb') bb_n' part_n :=
  { fr := hu.fr, cv := hu.cv, fuel := hu.fuel, bounds := hu.bounds, khdr := hu.khdr
    core := sweepCoreInvW_congr hu.core rfl rfl rfl rfl hu.core.cur_level_zero rfl
      hu.core.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
    lens := arrLensOk_set hu.lens .shrink_stk bb' hlen
    out := fun a ha => by
      rw [ArrVals.get_set_ne vs (a := .shrink_stk) (b := a)
        (fun he => ha (by subst he; decide)) bb']
      exact hu.out a ha
    ar := hu.ar, ws1 := hu.ws1, gu_other := hu.gu_other, scr_pre := hu.scr_pre
    cone := sweepConeOk_congr hu.cone rfl rfl rfl (fun _ _ => rfl) hu.cone.inv rfl
    hwm := hu.hwm, mv_eq := hu.mv_eq, nv_eq := hu.nv_eq
    bb_n_le := hle, bb_ok := hok, part_ok := hu.part_ok }

private theorem unitsInv_refine_upd {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv bb_n part_n part_n' : BitVec 32} {vs₀ vs : ArrVals}
    {wsrt' : List (BitVec 32)} {sig' : List (BitVec 64)}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hwsrt : wsrt'.length = 2 * h.max_vars.toNat) (hsig : sig'.length = h.max_vars.toNat)
    (hpart' : SweepPartStackOk
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat
      h.max_vars.toNat part_n'.toNat sig') :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h
      ((vs.set .wsort wsrt').set .sim_sig sig') bb_n part_n' :=
  { fr := hu.fr, cv := hu.cv, fuel := hu.fuel, bounds := hu.bounds, khdr := hu.khdr
    core := sweepCoreInvW_congr hu.core rfl rfl rfl rfl hu.core.cur_level_zero rfl
      hu.core.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
    lens := arrLensOk_set (arrLensOk_set hu.lens .wsort wsrt' hwsrt) .sim_sig sig' hsig
    out := fun a ha => by
      rw [ArrVals.get_set_ne (vs.set .wsort wsrt') (a := .sim_sig) (b := a)
          (fun he => ha (by subst he; decide)) sig',
        ArrVals.get_set_ne vs (a := .wsort) (b := a)
          (fun he => ha (by subst he; decide)) wsrt']
      exact hu.out a ha
    ar := hu.ar, ws1 := hu.ws1, gu_other := hu.gu_other, scr_pre := hu.scr_pre
    cone := sweepConeOk_congr hu.cone rfl rfl rfl (fun _ _ => rfl) hu.cone.inv rfl
    hwm := hu.hwm, mv_eq := hu.mv_eq, nv_eq := hu.nv_eq
    bb_n_le := hu.bb_n_le, bb_ok := hu.bb_ok, part_ok := hpart' }

private theorem unitsInv_applyCore_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h₀ h h' : FullHdr} {hp : BitVec 64} {nv bb_n part_n : BitVec 32} {vs₀ vs vs' : ArrVals}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hfr1 : SweepDenseFrame h h') (hcv1 : h'.cur_vars = h.cur_vars)
    (hfuel1 : h'.fuel = h.fuel) (hb1 : SweepHdrBounds h')
    (hcore1 : SweepCoreInvW F0 F_cur h' vs') (hlens1 : ArrLensOk h' sweepApplyCoreArrs vs')
    (hout1 : ∀ a : ArrayFieldTag, a ∉ sweepApplyCoreArrs → vs' a = vs a)
    (hscr1 : vs'.scratch_buf = vs.scratch_buf) :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n := by
  have hcfg : h.CfgEq h' := hfr1.hdr.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hws1 : vs'.work_stk1 = vs.work_stk1 := hout1 .work_stk1 (by decide)
  have hgu : vs'.glue_used = vs.glue_used := hout1 .glue_used (by decide)
  have hbb : vs'.shrink_stk = vs.shrink_stk := hout1 .shrink_stk (by decide)
  have hsig : vs'.sim_sig = vs.sim_sig := hout1 .sim_sig (by decide)
  exact
    { fr := hu.fr.trans hfr1, cv := hcv1.trans hu.cv, fuel := hfuel1 ▸ hu.fuel
      bounds := hb1, khdr := ⟨hb1, hsc ▸ hu.khdr.2⟩, core := hcore1
      lens := arrLensOk_merge hcfg hu.lens hlens1 hout1
      out := fun a ha => by
        rw [hout1 a (fun hm => ha (sweepApplyCoreArrs_sub_sweepUnits hm))]; exact hu.out a ha
      ar := (hout1 .arena (by decide)).trans hu.ar, ws1 := hws1.trans hu.ws1
      gu_other := hgu ▸ hu.gu_other, scr_pre := hscr1 ▸ hu.scr_pre
      cone := sweepConeOk_congr hu.cone hsc hcv1 hws1 (by rw [hscr1]; exact fun _ _ => rfl)
        (by rw [hscr1]; exact hu.cone.inv) (by rw [hscr1])
      hwm := by dsimp only [SweepHwmOk]; rw [hsc, hgu, hscr1]; exact hu.hwm
      mv_eq := by rw [hsc, hscr1]; exact hu.mv_eq
      nv_eq := by rw [hsc, hscr1]; exact hu.nv_eq
      bb_n_le := hmv ▸ hu.bb_n_le
      bb_ok := by rw [hbb, hsc, hscr1]; exact hu.bb_ok
      part_ok := by rw [hsc, hscr1, hmv, hsig]; exact hu.part_ok }

private theorem unitsInv_assign_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h₀ h h1 : FullHdr} {hp : BitVec 64} {nv bb_n part_n lit : BitVec 32} {vs₀ vs vs1 : ArrVals}
    {ok : Bool} (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n) (hcfg : h.CfgEq h1)
    (hfr1 : SweepDenseFrame h h1) (hcv1 : h1.cur_vars = h.cur_vars) (hwl1 : h1.wlen = h.wlen)
    (hfuel1 : h1.fuel = h.fuel) (hb1 : SweepHdrBounds h1)
    (hau : AssignUnitPost F0 F_cur h h1 vs vs1 lit ok)
    (h1_out : ∀ a, a ∉ assignUnitArrs → vs1 a = vs a) :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h1 vs1 bb_n part_n := by
  have hsc : h1.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hmv : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hws1 : vs1.work_stk1 = vs.work_stk1 := h1_out .work_stk1 (by decide)
  have hgu : vs1.glue_used = vs.glue_used := h1_out .glue_used (by decide)
  have hscr : vs1.scratch_buf = vs.scratch_buf := h1_out .scratch_buf (by decide)
  have hbb : vs1.shrink_stk = vs.shrink_stk := h1_out .shrink_stk (by decide)
  have hsig : vs1.sim_sig = vs.sim_sig := h1_out .sim_sig (by decide)
  exact
    { fr := hu.fr.trans hfr1, cv := hcv1.trans hu.cv, fuel := hfuel1 ▸ hu.fuel
      bounds := hb1, khdr := ⟨hb1, hsc ▸ hu.khdr.2⟩
      core := sweepCoreInvW_of_assignUnit hu.core ok hfr1 hcv1 hwl1 hau
        (h1_out .arena (by decide)) (h1_out .watch_vec (by decide)) (h1_out .watch_stk (by decide))
      lens := arrLensOk_merge hcfg hu.lens hau.ok_post.arr_lens h1_out
      out := fun a ha => by
        rw [h1_out a (fun hm => ha (assignUnitArrs_sub_sweepUnits hm))]; exact hu.out a ha
      ar := (h1_out .arena (by decide)).trans hu.ar, ws1 := hws1.trans hu.ws1
      gu_other := hgu ▸ hu.gu_other, scr_pre := hscr ▸ hu.scr_pre
      cone := sweepConeOk_congr hu.cone hsc hcv1 hws1 (by rw [hscr]; exact fun _ _ => rfl)
        (by rw [hscr]; exact hu.cone.inv) (by rw [hscr])
      hwm := by dsimp only [SweepHwmOk]; rw [hsc, hgu, hscr]; exact hu.hwm
      mv_eq := by rw [hsc, hscr]; exact hu.mv_eq
      nv_eq := by rw [hsc, hscr]; exact hu.nv_eq
      bb_n_le := hmv ▸ hu.bb_n_le
      bb_ok := by rw [hbb, hsc, hscr]; exact hu.bb_ok
      part_ok := by rw [hsc, hscr, hmv, hsig]; exact hu.part_ok }

private theorem unitsInv_sweepCnt_upd {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n) :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ (h.set_sweep_cnt (h.sweep_cnt + 1#64)) vs bb_n part_n :=
  { fr := hu.fr.trans (sweepDenseFrame_set_sweep_cnt hu.core.cur_level_zero _)
    cv := hu.cv, fuel := hu.fuel, bounds := sweepHdrBounds_set_sweep_cnt hu.bounds _
    khdr := sweepKittenHdr_set_sweep_cnt hu.khdr _
    core := sweepCoreInvW_congr hu.core rfl rfl rfl rfl hu.core.cur_level_zero rfl
      hu.core.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
    lens := arrLensOk_congr_hdr rfl hu.lens, out := hu.out, ar := hu.ar, ws1 := hu.ws1
    gu_other := hu.gu_other, scr_pre := hu.scr_pre
    cone := sweepConeOk_congr hu.cone rfl rfl rfl (fun _ _ => rfl) hu.cone.inv rfl
    hwm := hu.hwm, mv_eq := hu.mv_eq, nv_eq := hu.nv_eq
    bb_n_le := hu.bb_n_le, bb_ok := hu.bb_ok, part_ok := hu.part_ok }

private theorem units_kimp_ne {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {nv j i : Nat} (hc : SweepConeOk F_cur h vs nv) (hj : j < nv) (hi : i < nv) (hne : j ≠ i)
    (hj_ne : vs.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hi_ne : vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    (vs.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32).toNat ≠
      (vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32).toNat := by
  intro heq
  rcases hc.kimp_ok j hj with hff | ⟨_, hkj⟩
  · exact hj_ne hff
  · rcases hc.kimp_ok i hi with hff | ⟨_, hki⟩
    · exact hi_ne hff
    · exact hc.cone_nodup j hj i hi hne (hkj.symm.trans (by rw [heq]; exact hki))

private theorem units_init_to_part_ok {ks_nv max_vars part_n : Nat} {part : List (BitVec 32)}
    (hpos : 1 ≤ max_vars) (hle : part_n ≤ max_vars) (hlen : part.length = 2 * max_vars)
    (hlt : ∀ idx < part_n, (part[idx]?.getD 0#32).toNat < 2 * ks_nv ∧
      part[idx]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (hnd : ∀ a < part_n, ∀ b < part_n, a ≠ b →
      (part[a]?.getD 0#32).toNat / 2 ≠ (part[b]?.getD 0#32).toNat / 2) :
    let part1 := part.set part_n 0xFFFFFFFF#32
    SweepPartStackOk ks_nv max_vars (part_n + 1) (swpPackU32List part1) := by
  intro part1
  have hbd : part_n < part.length := by omega
  have hev : part1.length % 2 = 0 := by simp [part1, hlen]
  refine sweepPartStackOk_of_u32 hev ⟨by omega, fun idx hidx => ?_, fun _ => ?_,
    fun hgt idx hidx hff => ?_, fun a ha b hb hne hna hnb => ?_⟩
  · by_cases hEq : idx = part_n
    · subst hEq; left; rw [List.getElem?_set_self hbd, Option.getD_some]
    · right; rw [List.getElem?_set_ne (Ne.symm hEq)]; exact (hlt idx (by omega)).1
  · rw [show part_n + 1 - 1 = part_n by omega, List.getElem?_set_self hbd, Option.getD_some]
  · by_cases hEq : idx = part_n
    · subst hEq; refine ⟨by omega, ?_, ?_⟩
      · rw [List.getElem?_set_ne (by omega)]; exact (hlt (idx - 1) (by omega)).2
      · rw [List.getElem?_set_ne (by omega)]; exact (hlt (idx - 2) (by omega)).2
    · rw [List.getElem?_set_ne (Ne.symm hEq)] at hff
      exact absurd hff (hlt idx (by omega)).2
  · have ha_ne : a ≠ part_n := fun h => by
      subst h; rw [List.getElem?_set_self hbd, Option.getD_some] at hna; exact hna rfl
    have hb_ne : b ≠ part_n := fun h => by
      subst h; rw [List.getElem?_set_self hbd, Option.getD_some] at hnb; exact hnb rfl
    rw [List.getElem?_set_ne (Ne.symm ha_ne), List.getElem?_set_ne (Ne.symm hb_ne)]
    exact hnd a (by omega) b (by omega) hne

private theorem units_d20_entails {F_cur : List (List Nat)} {h : FullHdr} {scr : List (BitVec 32)}
    {blit gv gl : BitVec 32}
    (hge : kittenMinScr ≤ h.scratch_cap.toNat)
    (hlt_nv : blit.toNat < 2 * (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat)
    (hks_le : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat ≤
      kittenMaxVars h.scratch_cap.toNat)
    (hgv_eq : scr[1280 + kittenMaxVars h.scratch_cap.toNat + blit.toNat / 2]?.getD 0#32 = gv)
    (hgv_lt : gv.toNat < 2 ^ 30)
    (hgl_eq : gl = (gv <<< 1#32) ||| (blit &&& 1#32))
    (huns : ∀ β, ConeModelSet F_cur
      (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) scr)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat β →
      ¬ (unitsCnf [(blit ^^^ 1#32).toNat]).Sat β) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [gl.toNat]) := by
  have _ := hge
  have hent := (coneModelSet_unsat_unit huns).2
  have hxor : (blit ^^^ 1#32).toNat ^^^ 1 = blit.toNat := by
    rw [bv32_lit_xor1, Nat.xor_assoc, show (1 : Nat) ^^^ 1 = 0 by decide, Nat.xor_zero]
  have hki_lt : blit.toNat / 2 < (kittenLayoutOfCap h.scratch_cap.toNat).maxV := by
    change blit.toNat / 2 < kittenMaxVars h.scratch_cap.toNat; omega
  have hext : (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) scr)[blit.toNat / 2]?.getD 0#32 =
      gv := by
    rw [sweepKExt_getElem? hki_lt]; exact hgv_eq
  have hbit : (blit &&& 1#32).toNat = blit.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hgl_nat : gl.toNat = 2 * gv.toNat + blit.toNat % 2 := by
    rw [hgl_eq, bv32_shl1_or_bit gv (blit &&& 1#32) hgv_lt (by rw [hbit]; omega), hbit]
  rwa [hxor, hext, ← hgl_nat] at hent

private theorem units_bb_compact_step {n bq bp ks_nv : Nat} {bb : List (BitVec 32)} {bl : BitVec 32}
    (hbq : bq ≤ bp) (hbp : bp < n) (hlen : n ≤ bb.length)
    (hlo : ∀ idx < bq, (bb[idx]?.getD 0#32).toNat < 2 * ks_nv)
    (hhi : ∀ idx, bp + 1 ≤ idx → idx < n → (bb[idx]?.getD 0#32).toNat < 2 * ks_nv)
    (hbl : bl.toNat < 2 * ks_nv) :
    (∀ idx < bq + 1, ((bb.set bq bl)[idx]?.getD 0#32).toNat < 2 * ks_nv) ∧
    (∀ idx, bp + 1 ≤ idx → idx < n → ((bb.set bq bl)[idx]?.getD 0#32).toNat < 2 * ks_nv) := by
  have hbd : bq < bb.length := by omega
  refine ⟨fun idx hidx => ?_, fun idx h1 h2 => ?_⟩
  · by_cases he : idx = bq
    · subst he; rw [List.getElem?_set_self hbd, Option.getD_some]; exact hbl
    · rw [List.getElem?_set_ne (Ne.symm he)]; exact hlo idx (by omega)
  · rw [List.getElem?_set_ne (by omega)]; exact hhi idx h1 h2

private theorem units_prep_solve1_inv {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h₀ h : FullHdr} {hp : BitVec 64} {nv bb_n part_n blit : BitVec 32} {vs₀ vs : ArrVals}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hblit : blit.toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let E := kittenSubOf L (kittenStateOfScratch L vs.scratch_buf).max_v.toNat
    let scr2 := (vs.scratch_buf.set (L.k6Base + 15) 1#32).set (L.k6Base + E.oAssump) (blit ^^^ 1#32)
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .scratch_buf scr2) bb_n part_n ∧
    kittenAssumpLits (kittenStateOfScratch L scr2) = [(blit ^^^ 1#32).toNat] := by
  intro L E scr2
  have hlen : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have ha0 : (blit ^^^ 1#32).toNat < 2 * (kittenStateOfScratch L vs.scratch_buf).nv.toNat := by
    dsimp only [L]; rw [bv32_lit_xor1]
    have hx := nat_xor1_lit2 (blit.toNat / 2) (blit.toNat % 2) (Nat.mod_lt _ (by decide))
    rw [show 2 * (blit.toNat / 2) + blit.toNat % 2 = blit.toNat by omega] at hx
    rw [hx]; omega
  obtain ⟨hlen2, hpre2, hinv2, hnv2, hmv2, _, hass2, hhwm2⟩ :=
    sweep_prep_solve1 hu.cone.scr_ge hu.bounds.scratch_cap_lt hlen hu.cone.inv hu.hwm ha0
  exact ⟨unitsInv_scr_only_upd hu hlen2 hpre2 hinv2 hnv2 hmv2 hhwm2, hass2⟩

private theorem units_init_push_inv {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {nv i bb_n part_n : Nat} {bb part : List (BitVec 32)} {cand : BitVec 32}
    (hc : SweepConeOk F_cur h vs nv) (hi_lt : i < nv) (hbb_le : bb_n ≤ i) (hpt_le : part_n ≤ i)
    (hbb_len : bb.length = h.max_vars.toNat) (hpt_len : part.length = 2 * h.max_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hbb_ok : ∀ idx < bb_n, (bb[idx]?.getD 0#32).toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
    (hpt_ok : ∀ idx < part_n,
      (part[idx]?.getD 0#32).toNat <
        2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat ∧
      part[idx]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
      ∃ j < i, vs.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
        (part[idx]?.getD 0#32).toNat / 2 = (vs.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32).toNat)
    (hpt_nd : ∀ a < part_n, ∀ b < part_n, a ≠ b →
      (part[a]?.getD 0#32).toNat / 2 ≠ (part[b]?.getD 0#32).toNat / 2)
    (hki_ne : vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hcand_lt : cand.toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
    (hcand_div : cand.toNat / 2 = (vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32).toNat) :
    (∀ idx < bb_n + 1, ((bb.set bb_n cand)[idx]?.getD 0#32).toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat) ∧
    (∀ idx < part_n + 1,
      ((part.set part_n cand)[idx]?.getD 0#32).toNat <
        2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat ∧
      (part.set part_n cand)[idx]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
      ∃ j < i + 1, vs.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
        ((part.set part_n cand)[idx]?.getD 0#32).toNat / 2 =
          (vs.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32).toNat) ∧
    (∀ a < part_n + 1, ∀ b < part_n + 1, a ≠ b →
      ((part.set part_n cand)[a]?.getD 0#32).toNat / 2 ≠
        ((part.set part_n cand)[b]?.getD 0#32).toNat / 2) := by
  have hnv_cv := hc.nv_le_cv
  have hbb_bd : bb_n < bb.length := by omega
  have hpt_bd : part_n < part.length := by omega
  have hks_le := (sweep_ks_nv_le_kmv hc).1
  have hkmv_le := (sweep_ks_nv_le_kmv hc).2.2.1
  have hcand_ne : cand ≠ 0xFFFFFFFF#32 := fun he => by
    have h1 := congrArg BitVec.toNat he; simp at h1; omega
  refine ⟨fun idx hidx => ?_, fun idx hidx => ?_, fun a ha b hb hne => ?_⟩
  · by_cases he : idx = bb_n
    · subst he; rw [List.getElem?_set_self hbb_bd, Option.getD_some]; exact hcand_lt
    · rw [List.getElem?_set_ne (Ne.symm he)]; exact hbb_ok idx (by omega)
  · by_cases he : idx = part_n
    · subst he; rw [List.getElem?_set_self hpt_bd, Option.getD_some]
      exact ⟨hcand_lt, hcand_ne, i, Nat.lt_succ_self i, hki_ne, hcand_div⟩
    · rw [List.getElem?_set_ne (Ne.symm he)]
      obtain ⟨h1, h2, j, hj, h3, h4⟩ := hpt_ok idx (by omega)
      exact ⟨h1, h2, j, by omega, h3, h4⟩
  · by_cases ha_eq : a = part_n
    · subst a
      have hb_lt : b < part_n := by omega
      rw [List.getElem?_set_self hpt_bd, Option.getD_some, List.getElem?_set_ne hne]
      obtain ⟨_, _, j, hj, hj_ne, hj_eq⟩ := hpt_ok b hb_lt
      rw [hcand_div, hj_eq]
      exact (units_kimp_ne hc (by omega) hi_lt (by omega) hj_ne hki_ne).symm
    · by_cases hb_eq : b = part_n
      · subst b
        have ha_lt : a < part_n := by omega
        rw [List.getElem?_set_ne (Ne.symm ha_eq), List.getElem?_set_self hpt_bd, Option.getD_some]
        obtain ⟨_, _, j, hj, hj_ne, hj_eq⟩ := hpt_ok a ha_lt
        rw [hcand_div, hj_eq]
        exact units_kimp_ne hc (by omega) hi_lt (by omega) hj_ne hki_ne
      · rw [List.getElem?_set_ne (Ne.symm ha_eq), List.getElem?_set_ne (Ne.symm hb_eq)]
        exact hpt_nd a (by omega) b (by omega) hne

/-! ## 3. Small-Footprint Callee Call Wrappers -/

private theorem units_flip_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv bb_n part_n bl : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hlit : bl.toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (k : Tup Val [.bool] → Expr Val Cont rs)
    (hk : ∀ (ok : Bool) vs' m', UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs' bb_n part_n →
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs' ⋆ R) m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
      (Arg.var hp, Arg.var bl, ()) k) m := by
  have hlen_scr : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  rw [sweepUnits_carve_scr h vs] at hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFlip
  refine ⟨ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat,
    h, vs.scratch_buf, _, ⟨hu.cone.scr_ge, hu.bounds.scratch_cap_lt, hlen_scr, hu.cone.inv, hlit⟩,
    by framecalc, fun ok scr' m' hpost hm' => ?_⟩
  exact hk ok (vs.set .scratch_buf scr') m'
    (unitsInv_scr_only_upd hu hpost.scr_len hpost.prefix_eq hpost.inv hpost.nv_eq
      hpost.tail_eq.2.1 (sweepHwmOk_of_tailEq hu.hwm rfl hpost.tail_eq hpost.nv_eq))
    (sweepUnits_set_scr_mem rfl rfl (by framecalc))

private theorem units_solve_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp rem : BitVec 64}
    {nv bb_n part_n test_lit : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hass : kittenAssumpLits
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf) =
      [test_lit.toNat])
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (d fuel' : BitVec 64) (gu' scr' : List (BitVec 32)) m',
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ (h.set_fuel fuel')
        ((vs.set .glue_used gu').set .scratch_buf scr') bb_n part_n →
      (d = 0#64 ∨ d = 10#64 ∨ d = 20#64) →
      (d = 20#64 → ∀ β, ConeModelSet F_cur
        (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat β →
        ¬ (unitsCnf [test_lit.toNat]).Sat β) →
      (Eq ((h.set_fuel fuel').At hp) ⋆ ArrSet (h.set_fuel fuel') sweepUnitsArrs
        ((vs.set .glue_used gu').set .scratch_buf scr') ⋆ R) m' → wp Γ Q X (k (d, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_sweep_solve"
      (Arg.var hp, Arg.var nv, Arg.var rem, ()) k) m := by
  have hgu_len : vs.glue_used.length = 64 := hu.lens .glue_used (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  rw [sweepUnits_carve_gu_scr h vs] at hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSolve
  refine ⟨h, vs.glue_used, vs.scratch_buf,
    ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat,
    _, hu.bounds.scratch_cap_lt, hgu_len, hscr_len, hu.cone.inv, hu.cone.nv_le_maxV,
    by framecalc,
    fun d fuel' gu' scr' m' hgu' hscr' hfuel' hgu_eq hscr_pre hinv' _ hnv' htl' _ hass' _
      hd h20 hm' => ?_⟩
  have hhwm' : SweepHwmOk (h.set_fuel fuel') gu' scr' := by
    have h1 := sweepHwmOk_of_tailEq (h' := h.set_fuel fuel') hu.hwm rfl htl' hnv'
    have h33 : gu'[swpGuHwm]? = vs.glue_used[swpGuHwm]? :=
      hgu_eq 33 (by decide) (by decide) (by decide)
    dsimp only [SweepHwmOk] at h1 ⊢; rwa [h33]
  have hu' := unitsInv_scr_upd hu (by rfl : h.CfgEq (h.set_fuel fuel'))
    (sweepDenseFrame_set_fuel hu.core.cur_level_zero fuel') rfl rfl rfl hfuel'
    (sweepHdrBounds_set_fuel hu.bounds fuel') (sweepKittenHdr_set_fuel hu.khdr fuel')
    hu.core.witness.inconsistent_sound hgu' hgu_eq hscr' hscr_pre hinv' hnv' htl'.2.1 hhwm'
  have hm_m' := sweepUnits_set_gu_scr_mem (h := h) (h' := h.set_fuel fuel') (R := R) (m := m')
    rfl rfl rfl (by framecalc)
  exact hk d fuel' gu' scr' m' hu' hd (fun h20_eq => by
    have hu20 := h20 h20_eq; rwa [hass', hass] at hu20) hm_m'

private theorem units_refine_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (k : Tup Val [i32] → Expr Val Cont rs)
    (hk : ∀ (out_n : BitVec 32) vs' m', UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs' bb_n out_n →
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs' ⋆ R) m' → wp Γ Q X (k (out_n, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [i32]) "kissat_sweep_refine_partition_stack"
      (Arg.var hp, Arg.var nv, Arg.var part_n, ()) k) m := by
  have hks := sweep_ks_nv_le_kmv hu.cone
  have hks_mv : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      vs.scratch_buf).nv.toNat ≤ h.max_vars.toNat :=
    Nat.le_trans hu.cone.ks_nv_le_cv hu.bounds.dense.cur_vars_le
  rw [ArrSet.carve sweepRefinePartStackArrs sweepRefinePartStackArrs_sub_sweepUnits
    sweepUnitsArrs_nodup sweepRefinePartStackArrs_nodup] at hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRefine
  refine ⟨h, vs, _, hu.khdr, arrLensOk_subset sweepRefinePartStackArrs_sub_sweepUnits hu.lens,
    hu.cone.nv_le_maxV, hks.2.2.2, hks.1, hks_mv, hu.cone.kext_lt, hu.part_ok,
    by framecalc, fun out_n wsrt' sig' m' hwsrt' hsig' hpart' hm' => ?_⟩
  let vs_sub := (vs.set .wsort wsrt').set .sim_sig sig'
  obtain ⟨hm_m', _, _⟩ := arrSet_merge_call sweepRefinePartStackArrs_sub_sweepUnits
    sweepUnitsArrs_nodup sweepRefinePartStackArrs_nodup (rfl : h.CfgEq h)
    (vs := vs) (vs_sub := vs_sub) (R := R) (m := m') (by framecalc)
  have hvs_eq : ArrVals.ofFn (fun a => if a ∈ sweepRefinePartStackArrs then vs_sub a else vs a) =
      vs_sub := by
    cases vs; dsimp only [vs_sub, ArrVals.set, ArrVals.ofFn]; congr 1
  rw [hvs_eq] at hm_m'
  exact hk out_n vs_sub m' (unitsInv_refine_upd hu hwsrt' hsig' hpart') hm_m'

private theorem units_saveCore_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv bb_n part_n acap : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hSave : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hacap : acap.toNat ≤
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).acap.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (k : Tup Val [i32] → Expr Val Cont rs)
    (hk : ∀ (c_cnt : BitVec 32) (scr' : List (BitVec 32)) m',
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .scratch_buf scr') bb_n part_n →
      c_cnt.toNat ≤ acap.toNat →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').acap =
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).acap →
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs (vs.set .scratch_buf scr') ⋆ R) m' →
      wp Γ Q X (k (c_cnt, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [i32]) "kitten_save_core_to_top"
      (Arg.var hp, Arg.var acap, ()) k) m := by
  have hlen_scr : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  rw [sweepUnits_carve_scr h vs] at hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSave
  refine ⟨ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat,
    h, vs.scratch_buf, _, ⟨hu.cone.scr_ge, hu.bounds.scratch_cap_lt, hlen_scr, hu.cone.inv, hacap⟩,
    by framecalc, fun c_cnt scr' m' hpost hm' => ?_⟩
  exact hk c_cnt scr' m'
    (unitsInv_scr_only_upd hu hpost.scr_len hpost.prefix_eq hpost.inv hpost.nv_eq
      hpost.max_v_eq (sweepHwmOk_of_tailEq hu.hwm rfl hpost.tail_eq hpost.nv_eq))
    hpost.core_le hpost.acap_eq (sweepUnits_set_scr_mem rfl rfl (by framecalc))

private theorem units_applyCore_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv bb_n part_n off cnt : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hApply : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hbd : off.toNat + cnt.toNat ≤
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).acap.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (k : Tup Val [.bool] → Expr Val Cont rs)
    (hk : ∀ (ok : Bool) h' vs' m',
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n →
      (ok = false → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_sweep_apply_core"
      (Arg.var hp, Arg.var off, Arg.var cnt, ()) k) m := by
  rw [ArrSet.carve sweepApplyCoreArrs sweepApplyCoreArrs_sub_sweepUnits
    sweepUnitsArrs_nodup sweepApplyCoreArrs_nodup] at hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hApply
  refine ⟨h, F0, F_cur, vs, _, hu.khdr, hu.core,
    arrLensOk_subset sweepApplyCoreArrs_sub_sweepUnits hu.lens, hu.cone.inv, hu.cone.kext_lt,
    hbd, by framecalc,
    fun ok h' vs_sub m' hfr1 hcv1 hfuel1 hb1 hcore1 hlens1 hout1 hscr1 hfail _ hm' => ?_⟩
  have hrest : ArrSet h (sweepUnitsArrs.filter (· ∉ sweepApplyCoreArrs)) vs =
      ArrSet h' (sweepUnitsArrs.filter (· ∉ sweepApplyCoreArrs)) vs_sub := by
    rw [ArrSet.congr_hdr hfr1.hdr.cfg]
    refine ArrSet.congr_vals fun a ha => (hout1 a (by simp at ha; exact ha.2)).symm
  have hm_m' : (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs_sub ⋆ R) m' := by
    rw [ArrSet.carve sweepApplyCoreArrs sweepApplyCoreArrs_sub_sweepUnits
      sweepUnitsArrs_nodup sweepApplyCoreArrs_nodup, ← hrest]
    framecalc
  exact hk ok h' vs_sub m'
    (unitsInv_applyCore_upd hu hfr1 hcv1 hfuel1 hb1 hcore1 hlens1 hout1 hscr1)
    (fun hf => (hfail hf).1) hm_m'

private theorem units_assign_unit_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv bb_n part_n gl : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hgl_lt : gl.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [gl.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (k : Tup Val [.bool] → Expr Val Cont rs)
    (hk : ∀ (ok : Bool) h' vs' m',
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n →
      (ok = false → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
      (Arg.var hp, Arg.var gl, ()) k) m := by
  let w := hu.core.witness
  have hau_ok : AssignUnitOk F0 F_cur h vs :=
    { max_vars_lt := hu.bounds.dense.max_vars_lt
      cur_vars_le := hu.bounds.dense.cur_vars_le
      trail_end_le := hu.bounds.dense.trail_end_le
      propagated_le := hu.bounds.dense.propagated_le
      cur_level_lt := h.cur_level.isLt
      arr_lens := arrLensOk_subset assignUnitArrs_sub_sweepUnits hu.lens
      trail_ok :=
        { ext_sound := w.ext_sound, cur_level_le := w.cur_level_le
          inconsistent_sound := w.inconsistent_sound, trail_lits_lt := w.trail_lits_lt
          trail_vars_nodup := w.trail_vars_nodup, vals_domain := w.vals_domain
          vals_neg_iff := w.vals_neg_iff, trail_vals_true := w.trail_vals_true
          vals_pos_on_trail := w.vals_pos_on_trail, vals_lvl_le := w.vals_lvl_le
          dec_earliest := w.dec_earliest, levels_inhabited := w.levels_inhabited
          vals_level0_sound := w.vals_level0_sound, trail_pos_inv := w.trail_pos_inv
          vals_level0_rsn_none := w.vals_level0_rsn_none, frame_trail_lt := w.frame_trail_lt
          frame_trail_mono := w.frame_trail_mono
          frame_trail_before_lt := w.frame_trail_before_lt } }
  rw [ArrSet.carve assignUnitArrs assignUnitArrs_sub_sweepUnits sweepUnitsArrs_nodup (by decide)]
    at hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hUnit
  refine ⟨F0, F_cur, h, vs, _, hau_ok, fun _ => hent, by framecalc,
    fun ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs_sub m' hau hm' => ?_⟩
  let h1 := assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
  have hfr1 := sweepDenseFrame_of_assignUnitHdr (h := h) te' prop' cl' unass' unfl' inc' ta' ba'
    hl' qsi' qss' qf' ql' hau.cur_level_zero
  have hb1 := sweepHdrBounds_of_assignUnitHdr hu.bounds te' prop' cl' unass' unfl' inc' ta' ba'
    hl' qsi' qss' qf' ql' hau.ok_post.trail_end_le hau.ok_post.propagated_le
  have hrest : ArrSet h (sweepUnitsArrs.filter (· ∉ assignUnitArrs)) vs =
      ArrSet h1 (sweepUnitsArrs.filter (· ∉ assignUnitArrs)) vs_sub := by
    rw [ArrSet.congr_hdr hfr1.hdr.cfg]
    refine ArrSet.congr_vals fun a ha => (hau.unowned_eq a (by simp at ha; exact ha.2)).symm
  have hm_m' : (Eq (h1.At hp) ⋆ ArrSet h1 sweepUnitsArrs vs_sub ⋆ R) m' := by
    rw [ArrSet.carve assignUnitArrs assignUnitArrs_sub_sweepUnits sweepUnitsArrs_nodup (by decide),
      ← hrest]
    framecalc
  have hu' := unitsInv_assign_upd hu hfr1.hdr.cfg hfr1 rfl rfl rfl hb1 hau hau.unowned_eq
  exact hk ok h1 vs_sub m' hu' (fun hf => (hau.on_false_lt hgl_lt hf).1) hm_m'

private theorem unitsInv_shrink_bb_n {F0 F_cur h₀ hp nv vs₀ h vs bb_n bb_n' part_n}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hle : bb_n'.toNat ≤ bb_n.toNat) :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n' part_n :=
  { fr := hu.fr, cv := hu.cv, fuel := hu.fuel, bounds := hu.bounds, khdr := hu.khdr
    core := hu.core, lens := hu.lens, out := hu.out, ar := hu.ar, ws1 := hu.ws1
    gu_other := hu.gu_other, scr_pre := hu.scr_pre, cone := hu.cone, hwm := hu.hwm
    mv_eq := hu.mv_eq, nv_eq := hu.nv_eq
    bb_n_le := Nat.le_trans hle hu.bb_n_le
    bb_ok := fun idx hi => hu.bb_ok idx (Nat.lt_of_lt_of_le hi hle)
    part_ok := hu.part_ok }

/-! ## 4. Modular C0 AST Shorthands -/

private def swUnitsInitLoopAst (nv : Val i32) (ce k_imp cone_v fl vals bb part kvals : Val i64)
    (cont : Val i32 → Val i32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32, i32, i32]]) (fun Js => Blocks.cons (fun p =>
    swC32 .ult (Arg.var p.2.2.1) (Arg.var nv) fun c => Expr.jnz (Arg.var c.1)
      (swOff4 (Arg.var ce) (Arg.var p.2.2.1) fun pa =>
        Expr.store (t := i32) (Arg.imm 0) (Arg.var pa.1)
          (swLoad32 (Arg.var k_imp) (Arg.var p.2.2.1) fun ki =>
            swLoad32 (Arg.var cone_v) (Arg.var p.2.2.1) fun gv =>
            Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun p1 =>
              swA32 (Arg.var p.2.2.1) (Arg.imm 1) fun i1 =>
              Expr.jump Js.1 (Arg.var p1.1, Arg.var p1.2.1, Arg.var i1.1, ())) Blocks.nil)
              fun Jif =>
            swC32 .ne (Arg.var ki) (Arg.imm 0xFFFFFFFF#32) fun c1 => Expr.jnz (Arg.var c1.1)
              (swLoad32 (Arg.var fl) (Arg.var gv) fun flv =>
                swN32 (Arg.var flv) (Arg.imm 1) fun fa =>
                swC32 .ne (Arg.var fa.1) (Arg.imm 0) fun c2 => Expr.jnz (Arg.var c2.1)
                  (swShl32 (Arg.var gv) (Arg.imm 1) fun g2 =>
                    swZ32 (Arg.var g2.1) fun g2z => swA64 (Arg.var vals) (Arg.var g2z.1) fun vp =>
                    Expr.load i8 (Arg.var vp.1) fun v8 => swTr8 (Arg.imm 0) fun z8 =>
                    swSx8 (Arg.var v8) fun s1 => swSx8 (Arg.var z8.1) fun s2 =>
                    swC32 .eq (Arg.var s1.1) (Arg.var s2.1) fun c3 => Expr.jnz (Arg.var c3.1)
                      (swShl32 (Arg.var ki) (Arg.imm 1) fun l0 =>
                        Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pc =>
                          swOff4 (Arg.var bb) (Arg.var p.1) fun bp =>
                          Expr.store (t := i32) (Arg.var pc.1) (Arg.var bp.1)
                            (swA32 (Arg.var p.1) (Arg.imm 1) fun bn1 =>
                              swOff4 (Arg.var part) (Arg.var p.2.1) fun pp =>
                              Expr.store (t := i32) (Arg.var pc.1) (Arg.var pp.1)
                                (swA32 (Arg.var p.2.1) (Arg.imm 1) fun pn1 =>
                                  Expr.jump Jif.1 (Arg.var bn1.1, Arg.var pn1.1, ())))) Blocks.nil)
                          fun Jc =>
                        swZ32 (Arg.var l0.1) fun l0z =>
                        swA64 (Arg.var kvals) (Arg.var l0z.1) fun kvp =>
                        Expr.load i8 (Arg.var kvp.1) fun kv => swTr8 (Arg.imm 2) fun t2 =>
                        swZx8 (Arg.var kv) fun z1 => swZx8 (Arg.var t2.1) fun z2 =>
                        swC32 .eq (Arg.var z1.1) (Arg.var z2.1) fun ck => Expr.jnz (Arg.var ck.1)
                          (swO32 (Arg.var l0.1) (Arg.imm 1) fun l1 =>
                            Expr.jump Jc.1 (Arg.var l1.1, ()))
                          (Expr.jump Jc.1 (Arg.var l0.1, ())))
                      (Expr.jump Jif.1 (Arg.var p.1, Arg.var p.2.1, ())))
                  (Expr.jump Jif.1 (Arg.var p.1, Arg.var p.2.1, ())))
              (Expr.jump Jif.1 (Arg.var p.1, Arg.var p.2.1, ()))))
      (swOff4 (Arg.var part) (Arg.var p.2.1) fun pp =>
        Expr.store (t := i32) (Arg.imm 0xFFFFFFFF#32) (Arg.var pp.1)
          (swA32 (Arg.var p.2.1) (Arg.imm 1) fun pn1 => cont p.1 pn1.1))) Blocks.nil)
    (fun Js => Expr.jump Js.1 (Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))

private def swUnitsFlipAst (hp k bb tlim : Val i64) (bb_n part_n : Val i32)
    (J_out : Cont [i32, i32]) (J_after : Cont [i32]) : Expr Val Cont [i64] :=
  swLoad32 (Arg.var k) (Arg.imm 18) fun st =>
  swC32 .eq (Arg.var st) (Arg.imm 10) fun c => Expr.jnz (Arg.var c.1)
    (Expr.group (sig := [[i32, i32]]) (fun Js3 => Blocks.cons (fun q =>
      swC32 .ult (Arg.var q.2.1) (Arg.var bb_n) fun cl => Expr.jnz (Arg.var cl.1)
        (swLoad32 (Arg.var bb) (Arg.var q.2.1) fun bl =>
          swA32 (Arg.var q.2.1) (Arg.imm 1) fun bp1 =>
          Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pbq =>
            Expr.jump Js3.1 (Arg.var pbq.1, Arg.var bp1.1, ())) Blocks.nil) fun Jf =>
          Expr.call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
            (Arg.var hp, Arg.var bl, ()) fun ok => Expr.jnz (Arg.var ok.1)
            (Expr.jump Jf.1 (Arg.var q.1, ()))
            (swOff4 (Arg.var bb) (Arg.var q.1) fun pa =>
              Expr.store (t := i32) (Arg.var bl) (Arg.var pa.1)
                (swA32 (Arg.var q.1) (Arg.imm 1) fun bq1 =>
                  Expr.jump Jf.1 (Arg.var bq1.1, ()))))
        (swLoad32 (Arg.var k) (Arg.imm 11) fun tk => swZ32 (Arg.var tk) fun tkz =>
          swC64 .uge (Arg.var tkz.1) (Arg.var tlim) fun ct => Expr.jnz (Arg.var ct.1)
            (Expr.jump J_out (Arg.var q.1, Arg.var part_n, ()))
            (swA64 (Arg.var hp) (Arg.imm 168) fun fp => Expr.load i64 (Arg.var fp.1) fun fl =>
              swC64 .eq (Arg.var fl) (Arg.imm 0) fun cf => Expr.jnz (Arg.var cf.1)
                (Expr.jump J_out (Arg.var q.1, Arg.var part_n, ()))
                (Expr.jump J_after (Arg.var q.1, ()))))) Blocks.nil)
      (fun Js3 => Expr.jump Js3.1 (Arg.imm 0, Arg.imm 0, ())))
    (Expr.jump J_after (Arg.var bb_n, ()))

private def swUnitsFilterAst (hp bb k_ext vals kvals : Val i64) (nv bb_n part_n : Val i32)
    (J_after : Cont [i32, i32]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32, i32]]) (fun Js3 => Blocks.cons (fun q =>
    swC32 .ult (Arg.var q.2.1) (Arg.var bb_n) fun cl => Expr.jnz (Arg.var cl.1)
      (swLoad32 (Arg.var bb) (Arg.var q.2.1) fun b2 =>
        swA32 (Arg.var q.2.1) (Arg.imm 1) fun bp1 =>
        swLshr32 (Arg.var b2) (Arg.imm 1) fun b2v =>
        swLoad32 (Arg.var k_ext) (Arg.var b2v.1) fun g2v =>
        swShl32 (Arg.var g2v) (Arg.imm 1) fun g2s =>
        swN32 (Arg.var b2) (Arg.imm 1) fun b2b =>
        swO32 (Arg.var g2s.1) (Arg.var b2b.1) fun g2 =>
        swZ32 (Arg.var g2.1) fun g2z => swA64 (Arg.var vals) (Arg.var g2z.1) fun vp =>
        Expr.load i8 (Arg.var vp.1) fun v8 => swTr8 (Arg.imm 0) fun z8 =>
        swSx8 (Arg.var v8) fun s1 => swSx8 (Arg.var z8.1) fun s2 =>
        swC32 .ne (Arg.var s1.1) (Arg.var s2.1) fun cv => Expr.jnz (Arg.var cv.1)
          (Expr.jump Js3.1 (Arg.var q.1, Arg.var bp1.1, ()))
          (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pbq =>
            Expr.jump Js3.1 (Arg.var pbq.1, Arg.var bp1.1, ())) Blocks.nil) fun Jk =>
            swZ32 (Arg.var b2) fun b2z => swA64 (Arg.var kvals) (Arg.var b2z.1) fun kvp =>
            Expr.load i8 (Arg.var kvp.1) fun kv => swTr8 (Arg.imm 1) fun t1 =>
            swZx8 (Arg.var kv) fun z1 => swZx8 (Arg.var t1.1) fun z2 =>
            swC32 .eq (Arg.var z1.1) (Arg.var z2.1) fun ck => Expr.jnz (Arg.var ck.1)
              (swOff4 (Arg.var bb) (Arg.var q.1) fun pa =>
                Expr.store (t := i32) (Arg.var b2) (Arg.var pa.1)
                  (swA32 (Arg.var q.1) (Arg.imm 1) fun bq1 =>
                    Expr.jump Jk.1 (Arg.var bq1.1, ())))
              (Expr.jump Jk.1 (Arg.var q.1, ()))))
      (Expr.call (as := [i64, i32, i32]) (bs := [i32]) "kissat_sweep_refine_partition_stack"
        (Arg.var hp, Arg.var nv, Arg.var part_n, ()) fun pn' =>
        Expr.jump J_after (Arg.var q.1, Arg.var pn'.1, ()))) Blocks.nil)
    (fun Js3 => Expr.jump Js3.1 (Arg.imm 0, Arg.imm 0, ()))

private def swUnitsD20Ast (hp k vals d : Val i64) (bb_n part_n gl : Val i32)
    (J_after : Cont [i32, i32]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.jump J_after (Arg.var bb_n, Arg.var part_n, ())) Blocks.nil) fun J20 =>
  swC64 .eq (Arg.var d) (Arg.imm 20) fun c20 => Expr.jnz (Arg.var c20.1)
    (swLoad32 (Arg.var k) (Arg.imm 14) fun acap =>
      Expr.call (as := [i64, i32]) (bs := [i32]) "kitten_save_core_to_top"
        (Arg.var hp, Arg.var acap, ()) fun ccnt =>
      swS32 (Arg.var acap) (Arg.var ccnt.1) fun coff =>
      Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_sweep_apply_core"
        (Arg.var hp, Arg.var coff.1, Arg.var ccnt.1, ()) fun ok1 => Expr.jnz (Arg.var ok1.1)
        (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
          Expr.jump J20.1 ()) Blocks.nil) fun Ju =>
          swZ32 (Arg.var gl) fun glz => swA64 (Arg.var vals) (Arg.var glz.1) fun vp =>
          Expr.load i8 (Arg.var vp.1) fun v8 => swTr8 (Arg.imm 0) fun z8 =>
          swSx8 (Arg.var v8) fun s1 => swSx8 (Arg.var z8.1) fun s2 =>
          swC32 .eq (Arg.var s1.1) (Arg.var s2.1) fun cv => Expr.jnz (Arg.var cv.1)
            (Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
              (Arg.var hp, Arg.var gl, ()) fun ok2 => Expr.jnz (Arg.var ok2.1)
              (swA64 (Arg.var hp) (Arg.imm 1080) fun sp1 =>
                Expr.load i64 (Arg.var sp1.1) fun sc =>
                swA64 (Arg.var sc) (Arg.imm 1) fun sc1 =>
                swA64 (Arg.var hp) (Arg.imm 1080) fun sp2 =>
                Expr.store (t := i64) (Arg.var sc1.1) (Arg.var sp2.1) (Expr.jump Ju.1 ()))
              (Expr.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())))
            (Expr.jump Ju.1 ()))
        (Expr.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())))
    (Expr.jump J20.1 ())

private def swUnitsSolveDispatchAst (hp k assump kvals k_ext vals bb rem : Val i64)
    (nv b1 part_n blit gl : Val i32) (J_lp : Cont [i32, i32]) : Expr Val Cont [i64] :=
  swOff4 (Arg.var k) (Arg.imm 15) fun p15 =>
  Expr.store (t := i32) (Arg.imm 1) (Arg.var p15.1)
    (swSext32 (Arg.imm 0) fun z0 => swM64 (Arg.var z0.1) (Arg.imm 4) fun o0 =>
      swA64 (Arg.var assump) (Arg.var o0.1) fun pa0 =>
      swX32 (Arg.var blit) (Arg.imm 1) fun bx =>
      Expr.store (t := i32) (Arg.var bx.1) (Arg.var pa0.1)
        (Expr.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_sweep_solve"
          (Arg.var hp, Arg.var nv, Arg.var rem, ()) fun pd =>
          Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun p =>
            Expr.jump J_lp (Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil) fun Ja =>
          swC64 .eq (Arg.var pd.1) (Arg.imm 10) fun c10 => Expr.jnz (Arg.var c10.1)
            (swUnitsFilterAst hp bb k_ext vals kvals nv b1 part_n Ja.1)
            (swUnitsD20Ast hp k vals pd.1 b1 part_n gl Ja.1)))

private def swUnitsFlipRemAst (hp tlim k assump kvals k_ext vals bb : Val i64)
    (nv b1 part_n blit gl : Val i32) (J_lp : Cont [i32, i32]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun prem =>
      swUnitsSolveDispatchAst hp k assump kvals k_ext vals bb prem.1
        nv b1 part_n blit gl J_lp) Blocks.nil)
      fun Jrem =>
    swLoad32 (Arg.var k) (Arg.imm 11) fun tk => swZ32 (Arg.var tk) fun tkz =>
    swC64 .ult (Arg.var tkz.1) (Arg.var tlim) fun ct => Expr.jnz (Arg.var ct.1)
      (swLoad32 (Arg.var k) (Arg.imm 11) fun tk2 => swZ32 (Arg.var tk2) fun tkz2 =>
        swS64 (Arg.var tlim) (Arg.var tkz2.1) fun diff =>
        Expr.jump Jrem.1 (Arg.var diff.1, ()))
      (Expr.jump Jrem.1 (Arg.imm 0, ()))) Blocks.nil) fun Jf2 =>
  swLoad32 (Arg.var k) (Arg.imm 18) fun st =>
  swC32 .eq (Arg.var st) (Arg.imm 10) fun cs => Expr.jnz (Arg.var cs.1)
    (Expr.call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
      (Arg.var hp, Arg.var blit, ()) fun ok => Expr.jnz (Arg.var ok.1)
      (Expr.jump J_lp (Arg.var b1, Arg.var part_n, ())) (Expr.jump Jf2.1 ()))
    (Expr.jump Jf2.1 ())

private def swUnitsAfterFlipAst (hp tlim k lvl assump kvals k_ext vals fl bb : Val i64)
    (nv bb_n part_n : Val i32) (J_out J_lp : Cont [i32, i32]) : Expr Val Cont [i64] :=
  swC32 .eq (Arg.var bb_n) (Arg.imm 0) fun c0 => Expr.jnz (Arg.var c0.1)
    (Expr.jump J_out (Arg.var bb_n, Arg.var part_n, ()))
    (swS32 (Arg.var bb_n) (Arg.imm 1) fun b1 =>
      swLoad32 (Arg.var bb) (Arg.var b1.1) fun blit =>
      swLshr32 (Arg.var blit) (Arg.imm 1) fun bvar =>
      swLoad32 (Arg.var k_ext) (Arg.var bvar.1) fun gv =>
      swShl32 (Arg.var gv) (Arg.imm 1) fun gvs =>
      swN32 (Arg.var blit) (Arg.imm 1) fun bbit =>
      swO32 (Arg.var gvs.1) (Arg.var bbit.1) fun gl =>
      swLoad32 (Arg.var fl) (Arg.var gv) fun flv =>
      swN32 (Arg.var flv) (Arg.imm 1) fun fa =>
      swC32 .eq (Arg.var fa.1) (Arg.imm 0) fun cfa => Expr.jnz (Arg.var cfa.1)
        (Expr.jump J_lp (Arg.var b1.1, Arg.var part_n, ()))
        (swZ32 (Arg.var gl.1) fun glz => swA64 (Arg.var vals) (Arg.var glz.1) fun vp =>
          Expr.load i8 (Arg.var vp.1) fun v8 => swTr8 (Arg.imm 0) fun z8 =>
          swSx8 (Arg.var v8) fun s1 => swSx8 (Arg.var z8.1) fun s2 =>
          swC32 .ne (Arg.var s1.1) (Arg.var s2.1) fun cv => Expr.jnz (Arg.var cv.1)
            (Expr.jump J_lp (Arg.var b1.1, Arg.var part_n, ()))
            (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
              swUnitsFlipRemAst hp tlim k assump kvals k_ext vals bb
                nv b1.1 part_n blit gl.1 J_lp) Blocks.nil) fun Jl0 =>
            swLshr32 (Arg.var blit) (Arg.imm 1) fun bv2 =>
            swLoad32 (Arg.var lvl) (Arg.var bv2.1) fun lv =>
            swC32 .eq (Arg.var lv) (Arg.imm 0) fun cl0 => Expr.jnz (Arg.var cl0.1)
              (swZ32 (Arg.var blit) fun bz => swA64 (Arg.var kvals) (Arg.var bz.1) fun kvp =>
                Expr.load i8 (Arg.var kvp.1) fun kv => swTr8 (Arg.imm 0) fun z8 =>
                swZx8 (Arg.var kv) fun z1 => swZx8 (Arg.var z8.1) fun z2 =>
                swC32 .ne (Arg.var z1.1) (Arg.var z2.1) fun ckv => Expr.jnz (Arg.var ckv.1)
                  (Expr.jump J_lp (Arg.var b1.1, Arg.var part_n, ())) (Expr.jump Jl0.1 ()))
              (Expr.jump Jl0.1 ()))))

private def swUnitsOuterAst (hp tlim k lvl assump kvals k_ext vals fl bb : Val i64)
    (nv bb_n part_n : Val i32) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun po =>
    Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pr =>
      Expr.ret (Arg.var pr.1, ())) Blocks.nil) fun Jr =>
    swA64 (Arg.var hp) (Arg.imm 1024) fun pi => Expr.load i64 (Arg.var pi.1) fun inc =>
    swC64 .ne (Arg.var inc) (Arg.imm 0) fun ci => Expr.jnz (Arg.var ci.1)
      (Expr.jump Jr.1 (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
      (swZ32 (Arg.var po.2.1) fun pz => Expr.jump Jr.1 (Arg.var pz.1, ()))) Blocks.nil)
    fun J_out =>
  Expr.group (sig := [[i32, i32]]) (fun J_lp => Blocks.cons (fun pl =>
    swC32 .ugt (Arg.var pl.1) (Arg.imm 0) fun c1 => Expr.jnz (Arg.var c1.1)
      (swA64 (Arg.var hp) (Arg.imm 1024) fun pi => Expr.load i64 (Arg.var pi.1) fun inc =>
        swC64 .eq (Arg.var inc) (Arg.imm 0) fun c2 => Expr.jnz (Arg.var c2.1)
          (swA64 (Arg.var hp) (Arg.imm 168) fun pf => Expr.load i64 (Arg.var pf.1) fun fuel =>
            swC64 .ugt (Arg.var fuel) (Arg.imm 0) fun c3 => Expr.jnz (Arg.var c3.1)
              (swLoad32 (Arg.var k) (Arg.imm 11) fun tk => swZ32 (Arg.var tk) fun tkz =>
                swC64 .ult (Arg.var tkz.1) (Arg.var tlim) fun c4 => Expr.jnz (Arg.var c4.1)
                  (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pb =>
                    swUnitsAfterFlipAst hp tlim k lvl assump kvals k_ext vals fl bb nv pb.1
                      pl.2.1 J_out.1 J_lp.1) Blocks.nil) fun J_after =>
                    swUnitsFlipAst hp k bb tlim pl.1 pl.2.1 J_out.1 J_after.1)
                  (Expr.jump J_out.1 (Arg.var pl.1, Arg.var pl.2.1, ())))
              (Expr.jump J_out.1 (Arg.var pl.1, Arg.var pl.2.1, ())))
          (Expr.jump J_out.1 (Arg.var pl.1, Arg.var pl.2.1, ())))
      (Expr.jump J_out.1 (Arg.var pl.1, Arg.var pl.2.1, ()))) Blocks.nil)
    (fun J_lp => Expr.jump J_lp.1 (Arg.var bb_n, Arg.var part_n, ()))

attribute [irreducible] swUnitsInitLoopAst swUnitsFlipAst swUnitsFilterAst swUnitsD20Ast
  swUnitsSolveDispatchAst swUnitsFlipRemAst swUnitsAfterFlipAst swUnitsOuterAst

private theorem wp_expr_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {e₁ e₂ : Expr Val Cont rs} (he : e₁ = e₂) (h : wp Γ Q X e₁ m) : wp Γ Q X e₂ m :=
  he ▸ h

/-! ## 5. Modular Sub-WP Proofs -/

private theorem units_init_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ : FullHdr} {hp : BitVec 64}
    {nv : BitVec 32} {vs₀ : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hkhdr₀ : SweepKittenHdr h₀ hp) (hcore₀ : SweepCoreInvW F0 F_cur h₀ vs₀)
    (hlens₀ : ArrLensOk h₀ sweepUnitsArrs vs₀) (hcone₀ : SweepConeOk F_cur h₀ vs₀ nv.toNat)
    (hhwm₀ : SweepHwmOk h₀ vs₀.glue_used vs₀.scratch_buf)
    (hm₀ : (Eq (h₀.At hp) ⋆ ArrSet h₀ sweepUnitsArrs vs₀ ⋆ R) m)
    (cont : Val i32 → Val i32 → Expr Val Cont [i64])
    (hCont : ∀ (bb_n part_n : BitVec 32) (vs₁ : ArrVals) (m₁ : Mem 64),
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h₀ vs₁ bb_n part_n →
      (Eq (h₀.At hp) ⋆ ArrSet h₀ sweepUnitsArrs vs₁ ⋆ R) m₁ →
      wp Γ Q X (cont bb_n part_n) m₁) :
    let L := kittenLayoutOfCap h₀.scratch_cap.toNat
    let ks₀ := kittenStateOfScratch L vs₀.scratch_buf
    let E₀ := kittenSubOf L ks₀.max_v.toNat
    wp Γ Q X (swUnitsInitLoopAst nv h₀.min_clr (h₀.scratch_buf + 5120#64) h₀.work_stk1 h₀.flags
      h₀.values h₀.shrink_stk h₀.sim_sig (L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oVals))
      cont) m := by
  intro L ks₀ E₀
  have hscr_ge := hcone₀.scr_ge; have hscr_lt := hkhdr₀.1.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hscr_len₀ : vs₀.scratch_buf.length = h₀.scratch_cap.toNat := hlens₀ .scratch_buf (by decide)
  have hscr_L₀ : vs₀.scratch_buf.length = L.scrLen := hscr_len₀.trans hL_scr.symm
  have hks₀_bds := sweep_ks_nv_le_kmv hcone₀
  have hk6_le₀ := (classes_k6_scr_le h₀ vs₀.scratch_buf.length nv.toNat hscr_ge hscr_lt
    hscr_len₀).1
  have hcv_le₀ := hkhdr₀.1.dense.cur_vars_le; have hmv_lt₀ := hkhdr₀.1.dense.max_vars_lt
  have hsig_len₀ : vs₀.sim_sig.length = h₀.max_vars.toNat := hlens₀ .sim_sig (by decide)
  have hmc_len₀ : vs₀.min_clr.length = h₀.max_vars.toNat := hlens₀ .min_clr (by decide)
  have hbb_len₀ : vs₀.shrink_stk.length = h₀.max_vars.toNat := hlens₀ .shrink_stk (by decide)
  have hws1_len₀ : vs₀.work_stk1.length = 2 * h₀.max_vars.toNat := hlens₀ .work_stk1 (by decide)
  have hfl_len₀ : vs₀.flags.length = h₀.max_vars.toNat := hlens₀ .flags (by decide)
  have hval_len₀ : vs₀.values.length = 2 * h₀.max_vars.toNat := hlens₀ .values (by decide)
  have hmv_30 : h₀.max_vars.toNat < 2 ^ 30 := by unfold dimacsBound at hmv_lt₀; omega
  have hnv_cv₀ := hcone₀.nv_le_cv; have hnv_pos₀ := hcone₀.nv_pos
  have hmv_pos₀ : 1 ≤ h₀.max_vars.toNat := by omega
  have hpart_init_len : (swpUnpackU64List vs₀.sim_sig).length = 2 * h₀.max_vars.toNat := by
    rw [swpUnpackU64List_length, hsig_len₀]
  have htake_len : (vs₀.scratch_buf.take L.k6Base).length = L.k6Base := by
    rw [List.length_take, Nat.min_eq_left (by dsimp only [L, KittenLayout.k6Base]; omega)]
  have hkvals_len : ks₀.vals.length = 2 * E₀.effV := hcone₀.inv.shapes.vals_len
  have heff₀ : E₀.effV = ks₀.max_v.toNat := Proofs.Kitten.kittenSubOf_effV hcone₀.inv.heff
  rw [sweepUnits_carve_init h₀ vs₀,
    swp_array_i64_eq_i32_unpack h₀.sim_sig vs₀.sim_sig (by omega),
    sweep_expose_kvals_op hL_valid hscr_L₀ hcone₀.inv] at hm₀
  let rest₀ := sweepKvalsRest E₀ (L.kPtr h₀.scratch_buf) ks₀ ⋆
    ArrSet h₀ (sweepUnitsArrs.filter
      (· ∉ [.min_clr, .shrink_stk, .sim_sig, .work_stk1, .flags, .values, .scratch_buf])) vs₀ ⋆ R
  let InitSt := BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 32) ×
    List (BitVec 32) × List (BitVec 32)
  let InitInv : InitSt → Mem 64 → Prop := fun (bn, pn, ii, ce, bb, part) ml =>
    ii.toNat ≤ nv.toNat ∧ bn.toNat ≤ ii.toNat ∧ pn.toNat ≤ ii.toNat ∧
    ce.length = h₀.max_vars.toNat ∧ bb.length = h₀.max_vars.toNat ∧
    part.length = 2 * h₀.max_vars.toNat ∧
    (∀ idx < bn.toNat, (bb[idx]?.getD 0#32).toNat < 2 * ks₀.nv.toNat) ∧
    (∀ idx < pn.toNat,
      (part[idx]?.getD 0#32).toNat < 2 * ks₀.nv.toNat ∧
      part[idx]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
      ∃ j < ii.toNat, vs₀.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
        (part[idx]?.getD 0#32).toNat / 2 =
          (vs₀.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32).toNat) ∧
    (∀ a < pn.toNat, ∀ b < pn.toNat, a ≠ b →
      (part[a]?.getD 0#32).toNat / 2 ≠ (part[b]?.getD 0#32).toNat / 2) ∧
    (Eq (h₀.At hp) ⋆ array (t := i32) h₀.min_clr ce ⋆ array (t := i32) h₀.shrink_stk bb ⋆
      array (t := i32) h₀.sim_sig part ⋆ array (t := i32) h₀.work_stk1 vs₀.work_stk1 ⋆
      array (t := i32) h₀.flags vs₀.flags ⋆ array (t := i8) h₀.values vs₀.values ⋆
      array (t := i32) h₀.scratch_buf (vs₀.scratch_buf.take L.k6Base) ⋆
      array (t := i8) (L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oVals)) ks₀.vals ⋆
      rest₀) ml
  unfold swUnitsInitLoopAst
  refine wp_while_record_mem (ts := [i32, i32, i32])
    (fun st : InitSt => (st.1, st.2.1, st.2.2.1, ()))
    (fun st => nv.toNat - st.2.2.1.toNat) InitInv ?_ ?_
  · intro _ hLp
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hLp (0#32, 0#32, 0#32, vs₀.min_clr, vs₀.shrink_stk, swpUnpackU64List vs₀.sim_sig) m
          ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hmc_len₀, hbb_len₀, hpart_init_len,
           fun _ h => absurd h (Nat.not_lt_zero _),
           fun _ h => absurd h (Nat.not_lt_zero _),
           fun _ h => absurd h (Nat.not_lt_zero _),
           sep_cast hm₀ (by dsimp only [FullHdr.At, rest₀, L, ks₀, E₀]; ac_rfl)⟩
  · rintro _ ⟨bn, pn, ii, ce, bb, part⟩ ml
      ⟨hii_le, hbn_le, hpn_le, hce_len, hbb_len, hpt_len, hbb_ok, hpt_ok, hpt_nd, hml⟩ hLp
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hii_lt : ii.toNat < nv.toNat := by assumption
          have hii_k6 : 1280 + ii.toNat < L.k6Base := by
            have := hcone₀.nv_le_maxV; dsimp only [L, KittenLayout.k6Base, kittenLayoutOfCap]; omega
          have htake_i : 1280 + ii.toNat < (vs₀.scratch_buf.take L.k6Base).length := by omega
          have hii_ws1 : ii.toNat < vs₀.work_stk1.length := by omega
          have hii_ce : ii.toNat < ce.length := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m_ce pk_ce hpk_ce _ hm_ce
              rw [hpk_ce] at hm_ce
              clear hml
              let IfSt := BitVec 32 × BitVec 32 × List (BitVec 32) × List (BitVec 32)
              let IfInv : IfSt → Mem 64 → Prop := fun (bn', pn', bb', part') m1 =>
                bn'.toNat ≤ ii.toNat + 1 ∧ pn'.toNat ≤ ii.toNat + 1 ∧
                bb'.length = h₀.max_vars.toNat ∧ part'.length = 2 * h₀.max_vars.toNat ∧
                (∀ idx < bn'.toNat, (bb'[idx]?.getD 0#32).toNat < 2 * ks₀.nv.toNat) ∧
                (∀ idx < pn'.toNat,
                  (part'[idx]?.getD 0#32).toNat < 2 * ks₀.nv.toNat ∧
                  part'[idx]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                  ∃ j < ii.toNat + 1,
                    vs₀.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
                    (part'[idx]?.getD 0#32).toNat / 2 =
                      (vs₀.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32).toNat) ∧
                (∀ a < pn'.toNat, ∀ b < pn'.toNat, a ≠ b →
                  (part'[a]?.getD 0#32).toNat / 2 ≠ (part'[b]?.getD 0#32).toNat / 2) ∧
                (Eq (h₀.At hp) ⋆ array (t := i32) h₀.min_clr (ce.set ii.toNat 0#32) ⋆
                  array (t := i32) h₀.shrink_stk bb' ⋆ array (t := i32) h₀.sim_sig part' ⋆
                  array (t := i32) h₀.work_stk1 vs₀.work_stk1 ⋆
                  array (t := i32) h₀.flags vs₀.flags ⋆ array (t := i8) h₀.values vs₀.values ⋆
                  array (t := i32) h₀.scratch_buf (vs₀.scratch_buf.take L.k6Base) ⋆
                  array (t := i8) (L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oVals))
                    ks₀.vals ⋆ rest₀) m1
              refine wp_join_state (ts := [i32, i32]) (fun st : IfSt => (st.1, st.2.1, ()))
                IfInv ?_ ?_
              · rintro _ ⟨bn', pn', bb', part'⟩ m1 ⟨h1, h2, h3, h4, h5, h6, h7, hm1⟩
                rw [Blocks.get_here]; dsimp only
                have hii1 : (ii + 1#32).toNat = ii.toNat + 1 := by
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := hcone₀.nv_le_maxV; omega
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hLp (bn', pn', ii + 1#32, ce.set ii.toNat 0#32, bb', part') m1
                      (by dsimp only; rw [hii1]; omega)
                      ⟨by rw [hii1]; exact hii_lt, by rw [hii1]; exact h1, by rw [hii1]; exact h2,
                       by rw [List.length_set, hce_len], h3, h4, h5, by rw [hii1]; exact h6, h7,
                       hm1⟩
              · intro J_if hJ_if
                have hskip : J_if (bn, pn, ()) m_ce :=
                  hJ_if (bn, pn, bb, part) m_ce ⟨by omega, by omega, hbb_len, hpt_len, hbb_ok,
                    fun idx hidx => by
                      obtain ⟨a1, a2, j, hj, a3, a4⟩ := hpt_ok idx hidx
                      exact ⟨a1, a2, j, by omega, a3, a4⟩, hpt_nd,
                    by dsimp only [FullHdr.At, rest₀, L, ks₀, E₀] at hm_ce ⊢; framecalc⟩
                have hgv_lt : (vs₀.work_stk1[ii.toNat]'hii_ws1).toNat < h₀.cur_vars.toNat := by
                  have h1 := hcone₀.cone_lt ii.toNat hii_lt
                  rwa [List.getElem?_eq_getElem hii_ws1, Option.getD_some] at h1
                have hgv_fl : (vs₀.work_stk1[ii.toNat]'hii_ws1).toNat < vs₀.flags.length := by omega
                have hgv_val : 2 * (vs₀.work_stk1[ii.toNat]'hii_ws1).toNat < vs₀.values.length := by
                  omega
                have htake_i' : ii.toNat + 1280 < (vs₀.scratch_buf.take L.k6Base).length := by omega
                have hki_eq : (vs₀.scratch_buf.take L.k6Base)[ii.toNat + 1280]'htake_i' =
                    vs₀.scratch_buf[1280 + ii.toNat]?.getD 0xFFFFFFFF#32 := by
                  have hscr_i : 1280 + ii.toNat < vs₀.scratch_buf.length := by
                    have hle : L.k6Base ≤ vs₀.scratch_buf.length := by
                      dsimp only [L, KittenLayout.k6Base, kittenLayoutOfCap] at hk6_le₀ ⊢; omega
                    omega
                  have hcomm : ii.toNat + 1280 = 1280 + ii.toNat := by omega
                  simp only [hcomm, List.getElem_take, List.getElem?_eq_getElem hscr_i,
                    Option.getD_some]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hki_ne_take :
                          (vs₀.scratch_buf.take L.k6Base)[ii.toNat + 1280]'htake_i' ≠
                            0xFFFFFFFF#32 := by assumption
                      have hki_ne : vs₀.scratch_buf[1280 + ii.toNat]?.getD 0xFFFFFFFF#32 ≠
                          0xFFFFFFFF#32 := hki_eq ▸ hki_ne_take
                      have hki_lt : (vs₀.scratch_buf[1280 + ii.toNat]?.getD 0xFFFFFFFF#32).toNat <
                          ks₀.nv.toNat := by
                        rcases hcone₀.kimp_ok ii.toNat hii_lt with hff | ⟨hlt, _⟩
                        · exact absurd hff hki_ne
                        · exact hlt
                      have hknv_le_kmv₀ : ks₀.nv.toNat ≤ ks₀.max_v.toNat := hks₀_bds.1
                      have hkmv_le8₀ : ks₀.max_v.toNat ≤ 8192 := hks₀_bds.2.2.1
                      let ki_v := (vs₀.scratch_buf.take L.k6Base)[ii.toNat + 1280]'htake_i'
                      have hl0_lt : 2 * ki_v.toNat < ks₀.vals.length := by
                        dsimp only [ki_v]; rw [hki_eq, hkvals_len, heff₀]; omega
                      refine wp_join_state1 (t := i32) (α := BitVec 32) (fun c => c)
                        (fun c m1 => m1 = m_ce ∧ c.toNat < 2 * ks₀.nv.toNat ∧
                          c.toNat / 2 =
                            (vs₀.scratch_buf[1280 + ii.toNat]?.getD 0xFFFFFFFF#32).toNat) ?_ ?_
                      · rintro _ cand m1 ⟨rfl, hcand_lt, hcand_div⟩
                        rw [Blocks.get_here]; dsimp only
                        have hbn_bd : bn.toNat < bb.length := by omega
                        have hpn_bd : pn.toNat < part.length := by omega
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hbn1 : (bn + 1#32).toNat = bn.toNat + 1 := by
                              rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                              have := hcone₀.nv_le_maxV; omega
                            have hpn1 : (pn + 1#32).toNat = pn.toNat + 1 := by
                              rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                              have := hcone₀.nv_le_maxV; omega
                            obtain ⟨hb', hp', hnd'⟩ := units_init_push_inv hcone₀ hii_lt hbn_le
                              hpn_le hbb_len hpt_len hcv_le₀ hbb_ok hpt_ok hpt_nd hki_ne
                              hcand_lt hcand_div
                            exact hJ_if (bn + 1#32, pn + 1#32, bb.set bn.toNat cand,
                              part.set pn.toNat cand) _
                              ⟨by rw [hbn1]; omega, by rw [hpn1]; omega,
                               by rw [List.length_set, hbb_len], by rw [List.length_set, hpt_len],
                               by rw [hbn1]; exact hb', by rw [hpn1]; exact hp',
                               by rw [hpn1]; exact hnd', by framecalc⟩
                      · intro J_c hJ_c
                        have hki_30 : ki_v.toNat < 2 ^ 30 := by
                          dsimp only [ki_v]; rw [hki_eq]; omega
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hsh1 := bv32_shl1_or_bit ki_v 1#32 hki_30 (by decide)
                              refine ⟨rfl, ?_, ?_⟩
                              · change ((ki_v <<< 1#32) ||| 1#32).toNat < _
                                rw [hsh1]; dsimp only [ki_v]; rw [hki_eq]; simp; omega
                              · change ((ki_v <<< 1#32) ||| 1#32).toNat / 2 = _
                                rw [hsh1]; dsimp only [ki_v]; rw [hki_eq]; simp; omega
                          · ftactic =>
                              have hsh0 := bv32_shl1_0 hki_30
                              refine ⟨rfl, ?_, ?_⟩
                              · change (ki_v <<< 1).toNat < _
                                rw [hsh0]; dsimp only [ki_v]; rw [hki_eq]; omega
                              · change (ki_v <<< 1).toNat / 2 = _
                                rw [hsh0]; dsimp only [ki_v]; rw [hki_eq]; omega
                  · ftactic => exact hskip
                  · ftactic => exact hskip
                  · ftactic => exact hskip
      · ftactic =>
          have hpn_bd : pn.toNat < part.length := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m1 pk_pt hpk_pt _ hm1
              rw [hpk_pt] at hm1
              clear hml
              let part1 := part.set pn.toNat 0xFFFFFFFF#32
              let sig1 := swpPackU32List part1
              let vs₁ := ((vs₀.set .min_clr ce).set .shrink_stk bb).set .sim_sig sig1
              have hpt1_len : part1.length = 2 * h₀.max_vars.toNat := by simp [part1, hpt_len]
              have hpt1_ev : part1.length % 2 = 0 := by rw [hpt1_len]; omega
              have hsig1_len : sig1.length = h₀.max_vars.toNat := by
                rw [swpPackU32List_length, hpt1_len]; omega
              have hpn1 : (pn + 1#32).toNat = pn.toNat + 1 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := hcone₀.nv_le_maxV; omega
              have hpart_ok := units_init_to_part_ok hmv_pos₀ (by omega) hpt_len
                (fun idx hi => ⟨(hpt_ok idx hi).1, (hpt_ok idx hi).2.1⟩) hpt_nd
              have hhm1 : (Eq (h₀.At hp) ⋆ ArrSet h₀ sweepUnitsArrs vs₁ ⋆ R) m1 := by
                apply sweepUnits_set_init_mem
                rw [swp_array_i64_pack_eq_i32 h₀.sim_sig part1 hpt1_ev (by omega),
                  sweep_expose_kvals_op hL_valid hscr_L₀ hcone₀.inv]
                dsimp only [part1, FullHdr.At, rest₀, L, ks₀, E₀] at hm1 ⊢
                framecalc
              have hu₁ : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h₀ vs₁ bn (pn + 1#32) :=
                { fr := SweepDenseFrame.refl hcore₀.cur_level_zero, cv := rfl
                  fuel := Nat.le_refl _, bounds := hkhdr₀.1, khdr := hkhdr₀
                  core := sweepCoreInvW_congr hcore₀ rfl rfl rfl rfl hcore₀.cur_level_zero rfl
                    hcore₀.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  lens := arrLensOk_set (arrLensOk_set (arrLensOk_set hlens₀ .min_clr ce hce_len)
                    .shrink_stk bb hbb_len) .sim_sig sig1 hsig1_len
                  out := fun a ha => by
                    dsimp only [vs₁]
                    rw [ArrVals.get_set_ne ((vs₀.set .min_clr ce).set .shrink_stk bb)
                        (a := .sim_sig) (b := a) (fun he => ha (by subst he; decide)) sig1,
                      ArrVals.get_set_ne (vs₀.set .min_clr ce)
                        (a := .shrink_stk) (b := a) (fun he => ha (by subst he; decide)) bb,
                      ArrVals.get_set_ne vs₀
                        (a := .min_clr) (b := a) (fun he => ha (by subst he; decide)) ce]
                  ar := rfl, ws1 := rfl, gu_other := fun _ _ _ _ => rfl
                  scr_pre := fun _ _ => rfl
                  cone := sweepConeOk_congr hcone₀ rfl rfl rfl (fun _ _ => rfl) hcone₀.inv rfl
                  hwm := hhwm₀, mv_eq := rfl, nv_eq := rfl
                  bb_n_le := by omega, bb_ok := hbb_ok
                  part_ok := by rw [hpn1]; exact hpart_ok }
              exact hCont bn (pn + 1#32) vs₁ m1 hu₁ hhm1

private theorem units_flip_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim : BitVec 64}
    {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (J_out : Cont [i32, i32]) (J_after : Cont [i32])
    (hJ_out : ∀ (bn' : BitVec 32) (vs' : ArrVals) (m' : Mem 64),
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs' bn' part_n →
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs' ⋆ R) m' →
      J_out (bn', part_n, ()) m')
    (hJ_after : ∀ (bn' : BitVec 32) (vs' : ArrVals) (m' : Mem 64),
      bn'.toNat ≤ bb_n.toNat →
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs' bn' part_n →
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs' ⋆ R) m' →
      J_after (bn', ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swUnitsFlipAst hp (L.kPtr h.scratch_buf) h.shrink_stk tlim bb_n part_n
      J_out J_after) m := by
  intro L
  have hscr_ge := hu.cone.scr_ge; have hscr_lt := hu.bounds.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hscr_L : vs.scratch_buf.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hkrd := sweep_scr_k6_read hL_valid hscr_L hu.cone.inv
  have h18_lt : L.k6Base + 18 < vs.scratch_buf.length := hkrd.1 18 (by decide)
  have hkptr_eq : L.kPtr h.scratch_buf = h.scratch_buf + BitVec.ofNat 64 (4 * L.k6Base) := rfl
  have hmv_lt := hu.bounds.dense.max_vars_lt
  have hbb_le := hu.bb_n_le
  rw [sweepUnits_carve_scr h vs] at hm
  unfold swUnitsFlipAst
  rw [hkptr_eq]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rw [← sweepUnits_carve_scr h vs] at hm
        let FlSt := BitVec 32 × BitVec 32 × ArrVals
        let FlInv : FlSt → Mem 64 → Prop := fun (bq, bp, vs_l) ml =>
          bq.toNat ≤ bp.toNat ∧ bp.toNat ≤ bb_n.toNat ∧
          UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs_l bb_n part_n ∧
          (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs_l ⋆ R) ml
        refine wp_while_record_mem (ts := [i32, i32]) (fun st : FlSt => (st.1, st.2.1, ()))
          (fun st => bb_n.toNat - st.2.1.toNat) FlInv ?_ ?_
        · intro _ hLp
          sym => (fsteps_nogrp; ftactic =>
            exact hLp (0#32, 0#32, vs) m ⟨Nat.zero_le _, Nat.zero_le _, hu, hm⟩)
        · rintro _ ⟨bq, bp, vs_l⟩ ml ⟨hbq_le, hbp_le, hu_l, hml⟩ hLp
          rw [Blocks.get_here]; dsimp only
          have hbb_l_len : vs_l.shrink_stk.length = h.max_vars.toNat :=
            hu_l.lens .shrink_stk (by decide)
          have hscr_l_len : vs_l.scratch_buf.length = h.scratch_cap.toNat :=
            hu_l.lens .scratch_buf (by decide)
          have hscr_l_L : vs_l.scratch_buf.length = L.scrLen := hscr_l_len.trans hL_scr.symm
          have hkrd_l := sweep_scr_k6_read hL_valid hscr_l_L hu_l.cone.inv
          have h11_l : L.k6Base + 11 < vs_l.scratch_buf.length := hkrd_l.1 11 (by decide)
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hbp_lt : bp.toNat < bb_n.toNat := by assumption
                have hbp_bd : bp.toNat < vs_l.shrink_stk.length := by omega
                rw [sweepUnits_carve_bb h vs_l] at hml
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rw [← sweepUnits_carve_bb h vs_l] at hml
                    have hbp1 : (bp + 1#32).toNat = bp.toNat + 1 := by
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold dimacsBound at hmv_lt; omega
                    let bl := vs_l.shrink_stk[bp.toNat]'hbp_bd
                    have hbl_lt : bl.toNat < 2 * (kittenStateOfScratch L
                        vs_l.scratch_buf).nv.toNat := by
                      have h1 := hu_l.bb_ok bp.toNat hbp_lt
                      rwa [List.getElem?_eq_getElem hbp_bd, Option.getD_some] at h1
                    let JfSt := BitVec 32 × ArrVals
                    let JfInv : JfSt → Mem 64 → Prop := fun (bq', vs_f) mf =>
                      bq'.toNat ≤ bp.toNat + 1 ∧
                      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs_f bb_n part_n ∧
                      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs_f ⋆ R) mf
                    refine wp_join_state (ts := [i32]) (fun st : JfSt => (st.1, ())) JfInv ?_ ?_
                    · rintro _ ⟨bq', vs_f⟩ mf ⟨hbq', hu_f, hmf⟩
                      rw [Blocks.get_here]; dsimp only
                      sym => (fsteps_nogrp; ftactic =>
                        exact hLp (bq', bp + 1#32, vs_f) mf (by dsimp only; rw [hbp1]; omega)
                          ⟨by rw [hbp1]; exact hbq', by rw [hbp1]; exact hbp_lt, hu_f, hmf⟩)
                    · intro J_f hJ_f
                      refine units_flip_wp hFlip hu_l hbl_lt hml _ fun ok vs_f mf hu_f hmf => ?_
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact hJ_f (bq, vs_f) mf ⟨by omega, hu_f, hmf⟩
                        · ftactic =>
                            have hbb_f_len : vs_f.shrink_stk.length = h.max_vars.toNat :=
                              hu_f.lens .shrink_stk (by decide)
                            have hbq_bd : bq.toNat < vs_f.shrink_stk.length := by omega
                            rw [sweepUnits_carve_bb h vs_f] at hmf
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i mf2 _ _ _ hmf2
                                clear hmf
                                have hbq1 : (bq + 1#32).toNat = bq.toNat + 1 := by
                                  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                                  unfold dimacsBound at hmv_lt; omega
                                have hnv_f : (kittenStateOfScratch L vs_f.scratch_buf).nv =
                                    (kittenStateOfScratch L vs_l.scratch_buf).nv :=
                                  hu_f.nv_eq.trans hu_l.nv_eq.symm
                                have hbl_f : bl.toNat < 2 * (kittenStateOfScratch L
                                    vs_f.scratch_buf).nv.toNat := by rw [hnv_f]; exact hbl_lt
                                have hok_f : ∀ idx < bb_n.toNat,
                                    ((vs_f.shrink_stk.set bq.toNat bl)[idx]?.getD 0#32).toNat <
                                      2 * (kittenStateOfScratch L vs_f.scratch_buf).nv.toNat := by
                                  intro idx hidx
                                  by_cases he : idx = bq.toNat
                                  · subst he; rw [List.getElem?_set_self hbq_bd, Option.getD_some]
                                    exact hbl_f
                                  · rw [List.getElem?_set_ne (Ne.symm he)]
                                    exact hu_f.bb_ok idx hidx
                                exact hJ_f (bq + 1#32, vs_f.set .shrink_stk
                                    (vs_f.shrink_stk.set bq.toNat bl)) mf2
                                  ⟨by rw [hbq1]; omega,
                                   unitsInv_set_bb hu_f (by rw [List.length_set, hbb_f_len])
                                     hu_f.bb_n_le hok_f,
                                   sweepUnits_set_bb_mem (by framecalc)⟩
            · ftactic =>
                have hu_bq : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs_l bq part_n :=
                  unitsInv_shrink_bb_n hu_l (by omega)
                rw [sweepUnits_carve_scr h vs_l] at hml
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rw [← sweepUnits_carve_scr h vs_l] at hml
                      exact hJ_out bq vs_l ml hu_bq hml
                  · ftactic =>
                      rw [← sweepUnits_carve_scr h vs_l] at hml
                      exact hJ_out bq vs_l ml hu_bq hml
                  · ftactic =>
                      rw [← sweepUnits_carve_scr h vs_l] at hml
                      exact hJ_after bq vs_l ml (by omega) hu_bq hml
    · ftactic =>
        rw [← sweepUnits_carve_scr h vs] at hm
        exact hJ_after bb_n vs m (Nat.le_refl _) hu hm

private theorem units_filter_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (J_after : Cont [i32, i32])
    (hJ_after : ∀ (bn' pn' : BitVec 32) (vs' : ArrVals) (m' : Mem 64),
      bn'.toNat ≤ bb_n.toNat →
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs' bn' pn' →
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs' ⋆ R) m' →
      J_after (bn', pn', ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks := kittenStateOfScratch L vs.scratch_buf
    let E := kittenSubOf L ks.max_v.toNat
    wp Γ Q X (swUnitsFilterAst hp h.shrink_stk
      (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV))) h.values
      (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals)) nv bb_n part_n J_after) m := by
  intro L ks E
  have hscr_ge := hu.cone.scr_ge; have hscr_lt := hu.bounds.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hscr_L : vs.scratch_buf.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hbb_len : vs.shrink_stk.length = h.max_vars.toNat := hu.lens .shrink_stk (by decide)
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hu.lens .values (by decide)
  have hks_bds := sweep_ks_nv_le_kmv hu.cone
  have hknv_le_kmv : ks.nv.toNat ≤ ks.max_v.toNat := hks_bds.1
  have hkmv_le_mv : ks.max_v.toNat ≤ L.maxV := hks_bds.2.1
  have hk6_le := (classes_k6_scr_le h vs.scratch_buf.length nv.toNat hscr_ge hscr_lt hscr_len).1
  have htake_len : (vs.scratch_buf.take L.k6Base).length = L.k6Base := by
    rw [List.length_take, Nat.min_eq_left (by dsimp only [L, KittenLayout.k6Base]; omega)]
  have hkvals_len : ks.vals.length = 2 * E.effV := hu.cone.inv.shapes.vals_len
  have heff : E.effV = ks.max_v.toNat := Proofs.Kitten.kittenSubOf_effV hu.cone.inv.heff
  have hcv_le := hu.bounds.dense.cur_vars_le; have hmv_lt := hu.bounds.dense.max_vars_lt
  have hmv_30 : h.max_vars.toNat < 2 ^ 30 := by unfold dimacsBound at hmv_lt; omega
  have hbb_le := hu.bb_n_le
  rw [sweepUnits_carve_body h vs, sweep_expose_kvals_op hL_valid hscr_L hu.cone.inv] at hm
  let rest := sweepKvalsRest E (L.kPtr h.scratch_buf) ks ⋆
    ArrSet h (sweepUnitsArrs.filter (· ∉ [.shrink_stk, .flags, .values, .scratch_buf])) vs ⋆ R
  let FltSt := BitVec 32 × BitVec 32 × List (BitVec 32)
  let FltInv : FltSt → Mem 64 → Prop := fun (bq, bp, bb) ml =>
    bq.toNat ≤ bp.toNat ∧ bp.toNat ≤ bb_n.toNat ∧ bb.length = h.max_vars.toNat ∧
    (∀ idx < bb_n.toNat, (bb[idx]?.getD 0#32).toNat < 2 * ks.nv.toNat) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.shrink_stk bb ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i8) h.values vs.values ⋆
      array (t := i32) h.scratch_buf (vs.scratch_buf.take L.k6Base) ⋆
      array (t := i8) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆ rest) ml
  unfold swUnitsFilterAst
  refine wp_while_record_mem (ts := [i32, i32]) (fun st : FltSt => (st.1, st.2.1, ()))
    (fun st => bb_n.toNat - st.2.1.toNat) FltInv ?_ ?_
  · intro _ hLp
    sym => (fsteps_nogrp; ftactic =>
      exact hLp (0#32, 0#32, vs.shrink_stk) m ⟨Nat.zero_le _, Nat.zero_le _, hbb_len, hu.bb_ok,
        sep_cast hm (by dsimp only [FullHdr.At, rest, L, ks, E]; ac_rfl)⟩)
  · rintro _ ⟨bq, bp, bb⟩ ml ⟨hbq_le, hbp_le, hblen, hbok, hml⟩ hLp
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hbp_lt : bp.toNat < bb_n.toNat := by assumption
          have hbp_bd : bp.toNat < bb.length := by omega
          have hbp1 : (bp + 1#32).toNat = bp.toNat + 1 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hb2_lt : (bb[bp.toNat]'hbp_bd).toNat < 2 * ks.nv.toNat := by
            have h1 := hbok bp.toNat hbp_lt
            rwa [List.getElem?_eq_getElem hbp_bd, Option.getD_some] at h1
          have hb2_k6 : 1280 + L.maxV + (bb[bp.toNat]'hbp_bd).toNat / 2 < L.k6Base := by
            have hdef : L.k6Base = 1280 + 2 * L.maxV := rfl; omega
          have hb2_take_bd : 1280 + L.maxV + (bb[bp.toNat]'hbp_bd).toNat / 2 <
              (vs.scratch_buf.take L.k6Base).length := by omega
          have hb2_take : (vs.scratch_buf.take L.k6Base)[1280 + L.maxV +
              (bb[bp.toNat]'hbp_bd).toNat / 2]'hb2_take_bd =
              vs.scratch_buf[1280 + L.maxV + (bb[bp.toNat]'hbp_bd).toNat / 2]?.getD 0#32 := by
            have hscr_bd : 1280 + L.maxV + (bb[bp.toNat]'hbp_bd).toNat / 2 <
                vs.scratch_buf.length := by
              have hdef : L.k6Base = 1280 + 2 * L.maxV := rfl
              have hle : L.k6Base ≤ vs.scratch_buf.length := by
                dsimp only [L, KittenLayout.k6Base, kittenLayoutOfCap] at hk6_le ⊢; omega
              omega
            rw [List.getElem_take, List.getElem?_eq_getElem hscr_bd, Option.getD_some]
          have hg2v_lt : ((vs.scratch_buf.take L.k6Base)[1280 + L.maxV +
              (bb[bp.toNat]'hbp_bd).toNat / 2]'hb2_take_bd).toNat < h.cur_vars.toNat := by
            rw [hb2_take]
            exact hu.cone.kext_lt _ (by dsimp only [ks, L] at hb2_lt; omega)
          have hg2_lt : (((vs.scratch_buf.take L.k6Base)[1280 + L.maxV +
              (bb[bp.toNat]'hbp_bd).toNat / 2]'hb2_take_bd <<< 1#32) |||
              ((bb[bp.toNat]'hbp_bd) &&& 1#32)).toNat < vs.values.length := by
            have hbit : ((bb[bp.toNat]'hbp_bd) &&& 1#32).toNat =
                (bb[bp.toNat]'hbp_bd).toNat % 2 := by
              rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
            rw [bv32_shl1_or_bit _ _ (by omega) (by rw [hbit]; omega), hbit]; omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hLp (bq, bp + 1#32, bb) ml (by dsimp only; rw [hbp1]; omega)
                  ⟨by rw [hbp1]; omega, by rw [hbp1]; exact hbp_lt, hblen, hbok, hml⟩
            · ftactic =>
                let JkSt := BitVec 32 × List (BitVec 32)
                let JkInv : JkSt → Mem 64 → Prop := fun (bq', bb') m1 =>
                  bq'.toNat ≤ bp.toNat + 1 ∧ bb'.length = h.max_vars.toNat ∧
                  (∀ idx < bb_n.toNat, (bb'[idx]?.getD 0#32).toNat < 2 * ks.nv.toNat) ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.shrink_stk bb' ⋆
                    array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.values vs.values ⋆
                    array (t := i32) h.scratch_buf (vs.scratch_buf.take L.k6Base) ⋆
                    array (t := i8) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals))
                      ks.vals ⋆ rest) m1
                refine wp_join_state (ts := [i32]) (fun st : JkSt => (st.1, ())) JkInv ?_ ?_
                · rintro _ ⟨bq', bb'⟩ m1 ⟨hbq', hbl', hbo', hm1⟩
                  rw [Blocks.get_here]; dsimp only
                  sym => (fsteps_nogrp; ftactic =>
                    exact hLp (bq', bp + 1#32, bb') m1 (by dsimp only; rw [hbp1]; omega)
                      ⟨by rw [hbp1]; exact hbq', by rw [hbp1]; exact hbp_lt, hbl', hbo', hm1⟩)
                · intro J_k hJ_k
                  have hb2_kv : (bb[bp.toNat]'hbp_bd).toNat < ks.vals.length := by
                    rw [hkvals_len, heff]; omega
                  have hbq_bd : bq.toNat < bb.length := by omega
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hbq1 : (bq + 1#32).toNat = bq.toNat + 1 := by
                          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                        refine hJ_k (bq + 1#32, bb.set bq.toNat (bb[bp.toNat]'hbp_bd)) _
                          ⟨by rw [hbq1]; omega, by rw [List.length_set, hblen],
                           fun idx hidx => by
                             by_cases he : idx = bq.toNat
                             · subst he; rw [List.getElem?_set_self hbq_bd, Option.getD_some]
                               exact hb2_lt
                             · rw [List.getElem?_set_ne (Ne.symm he)]; exact hbok idx hidx,
                           by framecalc⟩
                    · ftactic => exact hJ_k (bq, bb) ml ⟨by omega, hblen, hbok, hml⟩
      · ftactic =>
          let vs_b := vs.set .shrink_stk bb
          have hml_full : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs_b ⋆ R) ml := by
            have hrest_eq : ArrSet h (sweepUnitsArrs.filter
                (· ∉ [.shrink_stk, .flags, .values, .scratch_buf])) vs =
                ArrSet h (sweepUnitsArrs.filter
                (· ∉ [.shrink_stk, .flags, .values, .scratch_buf])) vs_b := by arr_congr
            rw [sweepUnits_carve_body h vs_b, ← hrest_eq]
            change (Eq (h.At hp) ⋆ (array (t := i32) h.shrink_stk bb ⋆
              array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.values vs.values ⋆
              array (t := i32) h.scratch_buf vs.scratch_buf ⋆
              ArrSet h (sweepUnitsArrs.filter
                (· ∉ [.shrink_stk, .flags, .values, .scratch_buf])) vs) ⋆ R) ml
            rw [sweep_expose_kvals_op hL_valid hscr_L hu.cone.inv]
            dsimp only [FullHdr.At, rest, L, ks, E] at hml ⊢
            framecalc
          have hu_b := unitsInv_set_bb hu hblen (by omega : bq.toNat ≤ h.max_vars.toNat)
            (fun idx hi => hbok idx (by omega))
          refine units_refine_wp hRefine hu_b hml_full _ fun pn' vs' m' hu' hm' => ?_
          sym => (fsteps_nogrp; ftactic => exact hJ_after bq pn' vs' m' (by omega) hu' hm')

private theorem units_d20_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp d : BitVec 64}
    {nv bb_n part_n gl : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hQ : UnitsPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hgl_lt : gl.toNat < 2 * h.cur_vars.toNat)
    (hent : d = 20#64 → (cnfOfClauses F_cur).EntailsClause (cnfClause [gl.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (J_after : Cont [i32, i32])
    (hJ_after : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' →
      J_after (bb_n, part_n, ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swUnitsD20Ast hp (L.kPtr h.scratch_buf) h.values d bb_n part_n gl J_after) m := by
  intro L
  have hscr_ge := hu.cone.scr_ge; have hscr_lt := hu.bounds.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hscr_L : vs.scratch_buf.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hkrd := sweep_scr_k6_read hL_valid hscr_L hu.cone.inv
  have h14_lt : L.k6Base + 14 < vs.scratch_buf.length := hkrd.1 14 (by decide)
  have hkptr_eq : L.kPtr h.scratch_buf = h.scratch_buf + BitVec.ofNat 64 (4 * L.k6Base) := rfl
  unfold swUnitsD20Ast
  let J20St := FullHdr × ArrVals
  let J20Inv : J20St → Mem 64 → Prop := fun (h', vs') m' =>
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n ∧
    (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m'
  refine wp_join_state (ts := []) (fun _ : J20St => ()) J20Inv ?_ ?_
  · rintro _ ⟨h', vs'⟩ m' ⟨hu', hm'⟩
    rw [Blocks.get_here]
    sym => (fsteps_nogrp; ftactic => exact hJ_after h' vs' m' hu' hm')
  · intro J20 hJ20
    rw [sweepUnits_carve_scr h vs] at hm
    rw [hkptr_eq]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hd20 : d = 20#64 := by assumption
          have hacap_eq : vs.scratch_buf[L.k6Base + 14]'h14_lt =
              (kittenStateOfScratch L vs.scratch_buf).acap := by
            have h1 := hkrd.2.2.2.2.1
            rwa [List.getElem?_eq_getElem h14_lt, Option.getD_some] at h1
          rw [← sweepUnits_carve_scr h vs] at hm
          refine units_saveCore_wp hSaveCore hu (by rw [hacap_eq]; exact Nat.le_refl _) hm _
            fun c_cnt scr1 m1 hu1 hcle hacap1 hm1 => ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              have hsub_bd : (vs.scratch_buf[L.k6Base + 14]'h14_lt - c_cnt).toNat + c_cnt.toNat ≤
                  (kittenStateOfScratch L scr1).acap.toNat := by
                rw [hacap1, ← hacap_eq, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcle)]
                exact Nat.le_of_eq (Nat.sub_add_cancel hcle)
              refine units_applyCore_wp hApplyCore hu1 hsub_bd hm1 _
                fun ok1 h2 vs2 m2 hu2 hfail1 hm2 => ?_
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join_state (ts := []) (fun _ : J20St => ()) J20Inv ?_ ?_
                    · rintro _ ⟨h', vs'⟩ m' ⟨hu', hm'⟩
                      rw [Blocks.get_here]
                      sym => (fsteps_nogrp; ftactic => exact hJ20 (h', vs') m' ⟨hu', hm'⟩)
                    · intro Ju hJu
                      have hval2_len : vs2.values.length = 2 * h2.max_vars.toNat :=
                        hu2.lens .values (by decide)
                      have hgl2_lt : gl.toNat < 2 * h2.cur_vars.toNat := by
                        rw [hu2.cv, ← hu.cv]; exact hgl_lt
                      have hgl2_bd : gl.toNat < vs2.values.length := by
                        have := hu2.bounds.dense.cur_vars_le; omega
                      have hval2_ptr : h2.values = h.values :=
                        congrArg FullHdrCfg.values (hu2.fr.hdr.cfg.symm.trans hu.fr.hdr.cfg).symm
                      rw [ArrSet.extract (a := .values) (by decide)] at hm2
                      dsimp only [arrAtom] at hm2
                      rw [hval2_ptr] at hm2
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rw [← hval2_ptr] at hm2
                            change (Eq (h2.At hp) ⋆ (arrAtom h2 .values vs2 ⋆ _) ⋆ R) m2 at hm2
                            rw [← ArrSet.extract (a := .values) (by decide)] at hm2
                            refine units_assign_unit_wp hUnit hu2 hgl2_lt (hent hd20) hm2 _
                              fun ok2 h3 vs3 m3 hu3 hfail2 hm3 => ?_
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i m4 hm4
                                  have hm4' : (Eq ((h3.set_sweep_cnt (h3.sweep_cnt + 1#64)).At hp) ⋆
                                      ArrSet (h3.set_sweep_cnt (h3.sweep_cnt + 1#64))
                                        sweepUnitsArrs vs3 ⋆ R) m4 := by
                                    rw [ArrSet.congr_hdr (rfl : h3.CfgEq _)] at hm4
                                    exact sep_cast hm4 (by ac_rfl)
                                  exact hJu (h3.set_sweep_cnt (h3.sweep_cnt + 1#64), vs3) m4
                                    ⟨unitsInv_sweepCnt_upd hu3, hm4'⟩
                              · ftactic =>
                                  exact units_ret_unsat hQ hu3 (hfail2 (by assumption)) hm3
                        · ftactic =>
                            rw [← hval2_ptr] at hm2
                            change (Eq (h2.At hp) ⋆ (arrAtom h2 .values vs2 ⋆ _) ⋆ R) m2 at hm2
                            rw [← ArrSet.extract (a := .values) (by decide)] at hm2
                            exact hJu (h2, vs2) m2 ⟨hu2, hm2⟩
                · ftactic =>
                    exact units_ret_unsat hQ hu2 (hfail1 (by assumption)) hm2
      · ftactic =>
          rw [← sweepUnits_carve_scr h vs] at hm
          exact hJ20 (h, vs) m ⟨hu, hm⟩

private theorem units_solve_dispatch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp rem : BitVec 64}
    {nv bb_n part_n blit gv gl : BitVec 32} {vs₀ vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec)
    (hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hQ : UnitsPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu2 : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs2 (bb_n - 1#32) part_n)
    (hbb_pos : 0 < bb_n.toNat)
    (hblit_lt : blit.toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs2.scratch_buf).nv.toNat)
    (hgv_eq : vs2.scratch_buf[1280 + kittenMaxVars h.scratch_cap.toNat +
      blit.toNat / 2]?.getD 0#32 = gv)
    (hgv_lt : gv.toNat < h.cur_vars.toNat)
    (hgl_def : gl = (gv <<< 1#32) ||| (blit &&& 1#32))
    (hgl_lt : gl.toNat < 2 * h.cur_vars.toNat)
    (hm2 : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs2 ⋆ R) m2)
    (J_lp : Cont [i32, i32])
    (hJ_lp : ∀ (bn' pn' : BitVec 32) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      bn'.toNat < bb_n.toNat →
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bn' pn' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' →
      J_lp (bn', pn', ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks2 := kittenStateOfScratch L vs2.scratch_buf
    let E2 := kittenSubOf L ks2.max_v.toNat
    wp Γ Q X (swUnitsSolveDispatchAst hp (L.kPtr h.scratch_buf)
      (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E2.oAssump))
      (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E2.oVals))
      (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)))
      h.values h.shrink_stk rem nv (bb_n - 1#32) part_n blit gl J_lp) m2 := by
  intro L ks2 E2
  have hscr_ge := hu2.cone.scr_ge; have hscr_lt := hu2.bounds.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hscr2_len : vs2.scratch_buf.length = h.scratch_cap.toNat :=
    hu2.lens .scratch_buf (by decide)
  have hscr2_L : vs2.scratch_buf.length = L.scrLen := hscr2_len.trans hL_scr.symm
  have hkrd2 := sweep_scr_k6_read hL_valid hscr2_L hu2.cone.inv
  have hks2_bds := sweep_ks_nv_le_kmv hu2.cone
  have h15_2 : L.k6Base + 15 < vs2.scratch_buf.length := hkrd2.1 15 (by decide)
  have heff2 : E2.effV = ks2.max_v.toNat := Proofs.Kitten.kittenSubOf_effV hu2.cone.inv.heff
  have hass0_2 : L.k6Base + E2.oAssump < vs2.scratch_buf.length := by
    have h1 := hks2_bds.2.1
    have h2 := (sweep_maxV_bounds hscr_ge).1
    have h3 : E2.oAssump = 32 + 9 * E2.effV := rfl
    have h4 : L.scrLen = L.k6Base + (32 + 40 * L.maxV) + L.acap := rfl
    dsimp only [L, ks2, E2] at hscr2_L h1 h2 h3 h4 heff2 ⊢; omega
  have hb1_nat : (bb_n - 1#32).toNat = bb_n.toNat - 1 := by
    have hle : (1#32 : BitVec 32).toNat ≤ bb_n.toNat := Nat.succ_le_of_lt hbb_pos
    simpa using BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)
  have hkptr_eq : L.kPtr h.scratch_buf = h.scratch_buf + BitVec.ofNat 64 (4 * L.k6Base) := rfl
  have hass_ptr : L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E2.oAssump) =
      h.scratch_buf + BitVec.ofNat 64 (4 * (L.k6Base + E2.oAssump)) := by
    rw [hkptr_eq, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]
  unfold swUnitsSolveDispatchAst
  rw [sweepUnits_carve_scr h vs2] at hm2
  rw [hass_ptr, hkptr_eq]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m4 _ _ _ hm4
      clear hm2
      obtain ⟨hu_p, hass_p⟩ := units_prep_solve1_inv hu2 hblit_lt
      let scr_p := (vs2.scratch_buf.set (L.k6Base + 15) 1#32).set
        (L.k6Base + E2.oAssump) (blit ^^^ 1#32)
      have hm4_full : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs
          (vs2.set .scratch_buf scr_p) ⋆ R) m4 :=
        sweepUnits_set_scr_mem rfl rfl (by framecalc)
      refine units_solve_wp hSolve hu_p hass_p hm4_full _
        fun d fuel' gu' scr' m5 hu5 hd h20 hm5 => ?_
      let h5 := h.set_fuel fuel'
      let vs5 := ((vs2.set .scratch_buf scr_p).set .glue_used gu').set .scratch_buf scr'
      have hmv5_eq : (kittenStateOfScratch (kittenLayoutOfCap h5.scratch_cap.toNat)
          vs5.scratch_buf).max_v = ks2.max_v := hu5.mv_eq.trans hu2.mv_eq.symm
      let JaSt := BitVec 32 × BitVec 32 × FullHdr × ArrVals
      let JaInv : JaSt → Mem 64 → Prop := fun (bn', pn', h', vs') m' =>
        bn'.toNat < bb_n.toNat ∧
        UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bn' pn' ∧
        (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m'
      refine wp_join_state (ts := [i32, i32]) (fun st : JaSt => (st.1, st.2.1, ())) JaInv ?_ ?_
      · rintro _ ⟨bn', pn', h', vs'⟩ m' ⟨hlt, hu', hm'⟩
        rw [Blocks.get_here]; dsimp only
        sym => (fsteps_nogrp; ftactic => exact hJ_lp bn' pn' h' vs' m' hlt hu' hm')
      · intro Ja hJa
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hflt := units_filter_loop_wp (Q := Q) (X := X) hRefine hu5 hm5 Ja
                (fun bn' pn' vs' m' hle' hu' hm' =>
                  hJa (bn', pn', h5, vs') m' ⟨by omega, hu', hm'⟩)
              dsimp only at hflt
              refine wp_expr_eq ?_ hflt
              have h5_cap : h5.scratch_cap = h.scratch_cap := rfl
              have h5_scr : h5.scratch_buf = h.scratch_buf := rfl
              have h5_val : h5.values = h.values := rfl
              have h5_bb : h5.shrink_stk = h.shrink_stk := rfl
              dsimp only [L, ks2, E2, h5, vs5] at hmv5_eq hkptr_eq h5_cap h5_scr h5_val h5_bb ⊢
              rw [hmv5_eq, h5_cap, h5_scr, h5_val, h5_bb, hkptr_eq]
          · ftactic =>
              have hent20 : d = 20#64 →
                  (cnfOfClauses F_cur).EntailsClause (cnfClause [gl.toNat]) := by
                intro hd20
                have hsc : h₀.scratch_cap = h.scratch_cap :=
                  (congrArg FullHdrCfg.scratch_cap hu2.fr.hdr.cfg).symm
                have hidx : 1280 + kittenMaxVars h.scratch_cap.toNat + blit.toNat / 2 <
                    (kittenLayoutOfCap h₀.scratch_cap.toNat).k6Base := by
                  rw [hsc]
                  have h1 := hks2_bds.1; have h2 := hks2_bds.2.1
                  dsimp only [L, ks2, KittenLayout.k6Base, kittenLayoutOfCap] at hblit_lt h1 h2 ⊢
                  omega
                have hgv_p : scr_p[1280 + kittenMaxVars h.scratch_cap.toNat +
                    blit.toNat / 2]?.getD 0#32 = gv := by
                  have hpre := (hu_p.scr_pre _ hidx).trans (hu2.scr_pre _ hidx).symm
                  simp only [ArrVals.set] at hpre
                  dsimp only [scr_p, L, E2, ks2] at hpre ⊢; rw [hpre]; exact hgv_eq
                have hnv_p : (kittenStateOfScratch L scr_p).nv = ks2.nv :=
                  hu_p.nv_eq.trans hu2.nv_eq.symm
                have hgv_30 : gv.toNat < 2 ^ 30 := by
                  have := hu2.bounds.dense.cur_vars_le; have := hu2.bounds.dense.max_vars_lt
                  unfold dimacsBound at *; omega
                exact units_d20_entails hscr_ge (by rw [hnv_p]; exact hblit_lt)
                  (by rw [hnv_p]; exact Nat.le_trans hks2_bds.1 hks2_bds.2.1)
                  hgv_p hgv_30 hgl_def (h20 hd20)
              have hd20_wp := units_d20_wp (X := X) hSaveCore hApplyCore hUnit hQ hu5
                hgl_lt hent20 hm5 Ja
                (fun h' vs' m' hu' hm' =>
                  hJa (bb_n - 1#32, part_n, h', vs') m' ⟨by omega, hu', hm'⟩)
              dsimp only at hd20_wp
              refine wp_expr_eq ?_ hd20_wp
              have h5_cap : h5.scratch_cap = h.scratch_cap := rfl
              have h5_scr : h5.scratch_buf = h.scratch_buf := rfl
              have h5_val : h5.values = h.values := rfl
              dsimp only [L, h5] at hkptr_eq h5_cap h5_scr h5_val ⊢
              rw [h5_cap, h5_scr, h5_val, hkptr_eq]

private theorem units_flip_rem_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim : BitVec 64}
    {nv bb_n part_n blit gv gl : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec)
    (hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hQ : UnitsPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu_b1 : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs (bb_n - 1#32) part_n)
    (hbb_pos : 0 < bb_n.toNat)
    (hblit_lt : blit.toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
    (hgv_eq : vs.scratch_buf[1280 + kittenMaxVars h.scratch_cap.toNat +
      blit.toNat / 2]?.getD 0#32 = gv)
    (hgv_lt : gv.toNat < h.cur_vars.toNat)
    (hgl_def : gl = (gv <<< 1#32) ||| (blit &&& 1#32))
    (hgl_lt : gl.toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (J_lp : Cont [i32, i32])
    (hJ_lp : ∀ (bn' pn' : BitVec 32) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      bn'.toNat < bb_n.toNat →
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bn' pn' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' →
      J_lp (bn', pn', ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks := kittenStateOfScratch L vs.scratch_buf
    let E := kittenSubOf L ks.max_v.toNat
    wp Γ Q X (swUnitsFlipRemAst hp tlim (L.kPtr h.scratch_buf)
      (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oAssump))
      (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals))
      (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)))
      h.values h.shrink_stk nv (bb_n - 1#32) part_n blit gl J_lp) m := by
  intro L ks E
  have hscr_ge := hu_b1.cone.scr_ge; have hscr_lt := hu_b1.bounds.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
    hu_b1.lens .scratch_buf (by decide)
  have hscr_L : vs.scratch_buf.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hks_bds := sweep_ks_nv_le_kmv hu_b1.cone
  have hb1_nat : (bb_n - 1#32).toNat = bb_n.toNat - 1 := by
    have hle : (1#32 : BitVec 32).toNat ≤ bb_n.toNat := Nat.succ_le_of_lt hbb_pos
    simpa using BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)
  unfold swUnitsFlipRemAst
  let Jf2St := ArrVals
  let Jf2Inv : Jf2St → Mem 64 → Prop := fun vs2 m2 =>
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs2 (bb_n - 1#32) part_n ∧
    (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs2 ⋆ R) m2
  refine wp_join_state (ts := []) (fun _ : Jf2St => ()) Jf2Inv ?_ ?_
  · rintro _ vs2 m2 ⟨hu2, hm2⟩; rw [Blocks.get_here]
    have hscr2_len : vs2.scratch_buf.length = h.scratch_cap.toNat :=
      hu2.lens .scratch_buf (by decide)
    have hscr2_L : vs2.scratch_buf.length = L.scrLen := hscr2_len.trans hL_scr.symm
    have hkrd2 := sweep_scr_k6_read hL_valid hscr2_L hu2.cone.inv
    have h11_2 : L.k6Base + 11 < vs2.scratch_buf.length := hkrd2.1 11 (by decide)
    have hmv2_eq : (kittenStateOfScratch L vs2.scratch_buf).max_v = ks.max_v :=
      hu2.mv_eq.trans hu_b1.mv_eq.symm
    have hnv2_eq : (kittenStateOfScratch L vs2.scratch_buf).nv = ks.nv :=
      hu2.nv_eq.trans hu_b1.nv_eq.symm
    refine wp_join_state1 (t := i64) (α := BitVec 64) (fun r => r)
      (fun _ m3 => m2 = m3) ?_ ?_
    · rintro _ rem _ rfl; rw [Blocks.get_here]; dsimp only
      have hgv2 : vs2.scratch_buf[1280 + kittenMaxVars h.scratch_cap.toNat +
          blit.toNat / 2]?.getD 0#32 = gv := by
        have hsc : h₀.scratch_cap = h.scratch_cap :=
          (congrArg FullHdrCfg.scratch_cap hu_b1.fr.hdr.cfg).symm
        have hidx : 1280 + kittenMaxVars h.scratch_cap.toNat + blit.toNat / 2 <
            (kittenLayoutOfCap h₀.scratch_cap.toNat).k6Base := by
          rw [hsc]
          have h1 := hks_bds.1; have h2 := hks_bds.2.1
          dsimp only [L, ks, KittenLayout.k6Base, kittenLayoutOfCap] at hblit_lt h1 h2 ⊢; omega
        rw [(hu2.scr_pre _ hidx).trans (hu_b1.scr_pre _ hidx).symm]; exact hgv_eq
      have hsd := units_solve_dispatch_wp (X := X) (rem := rem)
        hSolve hRefine hSaveCore hApplyCore hUnit hQ hu2 hbb_pos
        (by rw [hnv2_eq]; exact hblit_lt) hgv2 hgv_lt hgl_def hgl_lt hm2 J_lp hJ_lp
      dsimp only at hsd
      refine wp_expr_eq ?_ hsd
      dsimp only [E, ks, L] at hmv2_eq ⊢; rw [hmv2_eq]
    · intro Jrem hJrem
      rw [sweepUnits_carve_scr h vs2] at hm2
      have hkptr_eq : L.kPtr h.scratch_buf = h.scratch_buf + BitVec.ofNat 64 (4 * L.k6Base) := rfl
      rw [hkptr_eq]
      sym =>
        fsteps_nogrp
        · ftactic => exact rfl
        · ftactic => exact rfl
  · intro Jf2 hJf2
    have hkrd := sweep_scr_k6_read hL_valid hscr_L hu_b1.cone.inv
    have h18 : L.k6Base + 18 < vs.scratch_buf.length := hkrd.1 18 (by decide)
    have hkptr_eq : L.kPtr h.scratch_buf = h.scratch_buf + BitVec.ofNat 64 (4 * L.k6Base) := rfl
    rw [sweepUnits_carve_scr h vs] at hm
    rw [hkptr_eq]
    sym =>
      fsteps_nogrp
      · ftactic =>
          rw [← sweepUnits_carve_scr h vs] at hm
          refine units_flip_wp hFlip hu_b1 hblit_lt hm _ fun ok vs2 m2 hu2 hm2 => ?_
          sym =>
            fsteps_nogrp
            · ftactic => exact hJ_lp (bb_n - 1#32) part_n h vs2 m2 (by omega) hu2 hm2
            · ftactic => exact hJf2 vs2 m2 ⟨hu2, hm2⟩
      · ftactic =>
          rw [← sweepUnits_carve_scr h vs] at hm
          exact hJf2 vs m ⟨hu_b1, hm⟩

private theorem units_after_flip_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim : BitVec 64}
    {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec)
    (hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hQ : UnitsPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (J_out J_lp : Cont [i32, i32])
    (hJ_out : ∀ (bn' : BitVec 32) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bn' part_n →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' →
      J_out (bn', part_n, ()) m')
    (hJ_lp : ∀ (bn' pn' : BitVec 32) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      bn'.toNat < bb_n.toNat →
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bn' pn' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' →
      J_lp (bn', pn', ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks := kittenStateOfScratch L vs.scratch_buf
    let E := kittenSubOf L ks.max_v.toNat
    wp Γ Q X (swUnitsAfterFlipAst hp tlim (L.kPtr h.scratch_buf)
      (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oLvl))
      (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oAssump))
      (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals))
      (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)))
      h.values h.flags h.shrink_stk nv bb_n part_n J_out J_lp) m := by
  intro L ks E
  have hscr_ge := hu.cone.scr_ge; have hscr_lt := hu.bounds.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hscr_L : vs.scratch_buf.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hbb_len : vs.shrink_stk.length = h.max_vars.toNat := hu.lens .shrink_stk (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hu.lens .flags (by decide)
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hu.lens .values (by decide)
  have hks_bds := sweep_ks_nv_le_kmv hu.cone
  have hknv_le_kmv : ks.nv.toNat ≤ ks.max_v.toNat := hks_bds.1
  have hkmv_le_mv : ks.max_v.toNat ≤ L.maxV := hks_bds.2.1
  have hk6_le := (classes_k6_scr_le h vs.scratch_buf.length nv.toNat hscr_ge hscr_lt hscr_len).1
  have hcv_le := hu.bounds.dense.cur_vars_le; have hmv_lt := hu.bounds.dense.max_vars_lt
  have hmv_30 : h.max_vars.toNat < 2 ^ 30 := by unfold dimacsBound at hmv_lt; omega
  have hbb_le := hu.bb_n_le
  unfold swUnitsAfterFlipAst
  sym =>
    fsteps_nogrp
    · ftactic => exact hJ_out bb_n h vs m hu hm
    · ftactic =>
        have hbb_ne0 : bb_n ≠ 0#32 := by assumption
        have hbb_pos : 0 < bb_n.toNat :=
          Nat.pos_of_ne_zero fun h0 => hbb_ne0 (BitVec.eq_of_toNat_eq (by simp [h0]))
        have hb1_nat : (bb_n - 1#32).toNat = bb_n.toNat - 1 := by
          have hle : (1#32 : BitVec 32).toNat ≤ bb_n.toNat := Nat.succ_le_of_lt hbb_pos
          simpa using BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)
        have hb1_bd : bb_n.toNat - 1 < vs.shrink_stk.length := by omega
        have hu_b1 := unitsInv_shrink_bb_n hu (by omega : (bb_n - 1#32).toNat ≤ bb_n.toNat)
        let blit := vs.shrink_stk[bb_n.toNat - 1]'hb1_bd
        have hblit_lt : blit.toNat < 2 * ks.nv.toNat := by
          have h1 := hu.bb_ok (bb_n.toNat - 1) (by omega)
          rwa [List.getElem?_eq_getElem hb1_bd, Option.getD_some] at h1
        have hblit_k6 : 1280 + L.maxV + blit.toNat / 2 < vs.scratch_buf.length := by
          have hdef : L.k6Base = 1280 + 2 * L.maxV := rfl
          have hle : L.k6Base ≤ vs.scratch_buf.length := by
            dsimp only [L, KittenLayout.k6Base, kittenLayoutOfCap] at hk6_le ⊢; omega
          omega
        have hblit_k6' : L.maxV + blit.toNat / 2 + 1280 < vs.scratch_buf.length := by omega
        let gv := vs.scratch_buf[L.maxV + blit.toNat / 2 + 1280]'hblit_k6'
        have hgv_eq0 : gv = vs.scratch_buf[1280 + L.maxV + blit.toNat / 2]'hblit_k6 := by
          have hidx_eq : L.maxV + blit.toNat / 2 + 1280 = 1280 + L.maxV + blit.toNat / 2 := by omega
          simp only [gv, hidx_eq]
        have hgv_eq : vs.scratch_buf[1280 + kittenMaxVars h.scratch_cap.toNat +
            blit.toNat / 2]?.getD 0#32 = gv := by
          have h2 : 1280 + kittenMaxVars h.scratch_cap.toNat + blit.toNat / 2 =
              1280 + L.maxV + blit.toNat / 2 := rfl
          rw [hgv_eq0, h2, List.getElem?_eq_getElem hblit_k6, Option.getD_some]
        have hgv_lt : gv.toNat < h.cur_vars.toNat := by
          have h1 := hu.cone.kext_lt (blit.toNat / 2) (by dsimp only [ks, L] at hblit_lt; omega)
          rwa [hgv_eq] at h1
        have hgv_fl : gv.toNat < vs.flags.length := by omega
        let gl := (gv <<< (1 : Nat)) ||| (blit &&& (1 : BitVec 32))
        have hgl_def : gl = (gv <<< 1#32) ||| (blit &&& 1#32) := rfl
        have hgl_lt : gl.toNat < 2 * h.cur_vars.toNat := by
          rw [hgl_def]
          have hbit : (blit &&& 1#32).toNat = blit.toNat % 2 := by
            rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
          rw [bv32_shl1_or_bit _ _ (by omega) (by rw [hbit]; omega), hbit]; omega
        have hgl_val : gl.toNat < vs.values.length := by omega
        rw [sweepUnits_carve_body h vs] at hm
        sym =>
          fsteps_nogrp
          · ftactic =>
              rw [← sweepUnits_carve_body h vs] at hm
              exact hJ_lp (bb_n - 1#32) part_n h vs m (by omega) hu_b1 hm
          · ftactic =>
              rw [← sweepUnits_carve_body h vs] at hm
              exact hJ_lp (bb_n - 1#32) part_n h vs m (by omega) hu_b1 hm
          · ftactic =>
              rw [← sweepUnits_carve_body h vs] at hm
              refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m1 => m = m1) ?_ ?_
              · rintro _ _ _ rfl; rw [Blocks.get_here]
                have hfr := units_flip_rem_wp (X := X) (tlim := tlim) hFlip hSolve hRefine
                  hSaveCore hApplyCore hUnit hQ hu_b1 hbb_pos hblit_lt hgv_eq hgv_lt hgl_def
                  hgl_lt hm J_lp hJ_lp
                dsimp only at hfr
                refine wp_expr_eq ?_ hfr
                dsimp only [L, ks, E, blit, gv, gl]; rfl
              · intro Jl0 hJl0
                have hlvl_len : ks.lvlArr.length = E.effV := hu.cone.inv.shapes.lvlArr_len
                have hkvals_len : ks.vals.length = 2 * E.effV := hu.cone.inv.shapes.vals_len
                have heff : E.effV = ks.max_v.toNat :=
                  Proofs.Kitten.kittenSubOf_effV hu.cone.inv.heff
                have hbv_lt : blit.toNat / 2 < ks.lvlArr.length := by
                  rw [hlvl_len, heff]; omega
                have hbl_kv : blit.toNat < ks.vals.length := by
                  rw [hkvals_len, heff]; omega
                have hm_orig := hm
                rw [sweepUnits_carve_scr h vs,
                  sweep_expose_kvals_lvl_op hL_valid hscr_L hu.cone.inv] at hm
                change (Eq (h.At hp) ⋆ ((array (t := i32) h.scratch_buf
                    (vs.scratch_buf.take L.k6Base) ⋆
                  array (t := i32) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
                  array (t := i8) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
                  sweepKvalsLvlRest E (L.kPtr h.scratch_buf) ks) ⋆
                  ArrSet h (sweepUnitsArrs.erase .scratch_buf) vs) ⋆ R) m at hm
                dsimp only [blit] at hbv_lt hbl_kv
                generalize L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oLvl) = p_lvl at hm ⊢
                generalize L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals) = p_kv at hm ⊢
                generalize ks.lvlArr = lv_arr at hm hbv_lt
                generalize ks.vals = kv_arr at hm hbl_kv
                generalize vs.shrink_stk[bb_n.toNat - 1]'hb1_bd = bl_v at hbv_lt hbl_kv ⊢
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hJ_lp (bb_n - 1#32) part_n h vs m (by omega) hu_b1 hm_orig
                  · ftactic => exact hJl0 () m rfl
                  · ftactic => exact hJl0 () m rfl

private theorem units_outer_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ : FullHdr} {hp tlim : BitVec 64}
    {nv bb_n part_n : BitVec 32} {vs₀ vs₁ : ArrVals} {R : Mem 64 → Prop} {m₁ : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec)
    (hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hQ : UnitsPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu₁ : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h₀ vs₁ bb_n part_n)
    (hm₁ : (Eq (h₀.At hp) ⋆ ArrSet h₀ sweepUnitsArrs vs₁ ⋆ R) m₁) :
    let L := kittenLayoutOfCap h₀.scratch_cap.toNat
    let ks₀ := kittenStateOfScratch L vs₀.scratch_buf
    let E₀ := kittenSubOf L ks₀.max_v.toNat
    wp Γ Q X (swUnitsOuterAst hp tlim (L.kPtr h₀.scratch_buf)
      (L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oLvl))
      (L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oAssump))
      (L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oVals))
      (h₀.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)))
      h₀.values h₀.flags h₀.shrink_stk nv bb_n part_n) m₁ := by
  intro L ks₀ E₀
  unfold swUnitsOuterAst
  let OutSt := BitVec 32 × BitVec 32 × FullHdr × ArrVals
  let OutInv : OutSt → Mem 64 → Prop := fun (bn, pn, h', vs') m' =>
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bn pn ∧
    (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m'
  refine wp_join_state (ts := [i32, i32]) (fun st : OutSt => (st.1, st.2.1, ())) OutInv ?_ ?_
  · rintro _ ⟨bn, pn, h', vs'⟩ m' ⟨hu', hm'⟩
    rw [Blocks.get_here]; dsimp only
    refine wp_join_state1 (t := i64) (α := BitVec 64) (fun r => r)
      (fun r m2 => m2 = m' ∧ ((r = 0xFFFFFFFFFFFFFFFF#64 ∧ F0.Unsat) ∨
        r = BitVec.setWidth 64 pn)) ?_ ?_
    · rintro _ r m2 ⟨rfl, hr⟩
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        ftactic =>
          rcases hr with ⟨rfl, huns⟩ | rfl
          · exact units_ret_unsat hQ hu' huns hm'
          · exact units_ret_part hQ hu' hm'
    · intro Jr hJr
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hinc : h'.inconsistent ≠ 0#64 := by assumption
            exact ⟨rfl, Or.inl ⟨rfl, sweepCoreInvW_unsat_of_inconsistent hu'.core hinc⟩⟩
        · ftactic => exact ⟨rfl, Or.inr rfl⟩
  · intro J_out hJ_out
    refine wp_while_record_mem (ts := [i32, i32]) (fun st : OutSt => (st.1, st.2.1, ()))
      (fun st => st.1.toNat) OutInv ?_ ?_
    · intro _ hLp
      sym => (fsteps_nogrp; ftactic => exact hLp (bb_n, part_n, h₀, vs₁) m₁ ⟨hu₁, hm₁⟩)
    · rintro J_lp ⟨bn, pn, h', vs'⟩ ml ⟨hu', hml⟩ hLp
      rw [Blocks.get_here]; dsimp only
      have hcfg : h₀.CfgEq h' := hu'.fr.hdr.cfg
      have hsc_eq : h'.scratch_cap = h₀.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
      have hscr_ptr : h'.scratch_buf = h₀.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg
      have hval_ptr : h'.values = h₀.values := congrArg FullHdrCfg.values hcfg
      have hfl_ptr : h'.flags = h₀.flags := congrArg FullHdrCfg.flags hcfg
      have hbb_ptr : h'.shrink_stk = h₀.shrink_stk := congrArg FullHdrCfg.shrink_stk hcfg
      have hmv_eq : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat)
          vs'.scratch_buf).max_v = ks₀.max_v := hu'.mv_eq
      have hscr_ge := hu'.cone.scr_ge; have hscr_lt := hu'.bounds.scratch_cap_lt
      have hL_valid := sweep_layout_valid hscr_ge hscr_lt
      have hL_scr := sweep_layout_scrLen hscr_ge
      have hscr_len : vs'.scratch_buf.length = h'.scratch_cap.toNat :=
        hu'.lens .scratch_buf (by decide)
      have hscr_L : vs'.scratch_buf.length = (kittenLayoutOfCap h'.scratch_cap.toNat).scrLen :=
        hscr_len.trans hL_scr.symm
      have hkrd := sweep_scr_k6_read hL_valid hscr_L hu'.cone.inv
      have h11_lt : L.k6Base + 11 < vs'.scratch_buf.length := by
        have := hkrd.1 11 (by decide); simpa only [L, ← hsc_eq] using this
      rw [sweepUnits_carve_scr h' vs', hscr_ptr] at hml
      have hkptr_eq : L.kPtr h₀.scratch_buf = h₀.scratch_buf + BitVec.ofNat 64 (4 * L.k6Base) := rfl
      rw [hkptr_eq]
      sym =>
        fsteps_nogrp
        · ftactic =>
            rw [← hscr_ptr, ← sweepUnits_carve_scr h' vs'] at hml
            let AfSt := BitVec 32 × ArrVals
            let AfInv : AfSt → Mem 64 → Prop := fun (bn_a, vs_a) ma =>
              bn_a.toNat ≤ bn.toNat ∧
              UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs_a bn_a pn ∧
              (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs_a ⋆ R) ma
            refine wp_join_state (ts := [i32]) (fun st : AfSt => (st.1, ())) AfInv ?_ ?_
            · rintro _ ⟨bn_a, vs_a⟩ ma ⟨hle_a, hu_a, hma⟩
              rw [Blocks.get_here]; dsimp only
              have hmv_a : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat)
                  vs_a.scratch_buf).max_v = ks₀.max_v := hu_a.mv_eq
              have hwp := units_after_flip_wp (X := X) (tlim := tlim) hFlip hSolve hRefine
                hSaveCore hApplyCore hUnit hQ hu_a hma J_out J_lp
                (fun bn' h2 vs2 m2 hu2 hm2 => hJ_out (bn', pn, h2, vs2) m2 ⟨hu2, hm2⟩)
                (fun bn' pn' h2 vs2 m2 hlt2 hu2 hm2 =>
                  hLp (bn', pn', h2, vs2) m2 (by dsimp only; omega) ⟨hu2, hm2⟩)
              dsimp only at hwp
              refine wp_expr_eq ?_ hwp
              dsimp only [L, ks₀, E₀] at hmv_a hkptr_eq ⊢
              rw [hmv_a, hsc_eq, hscr_ptr, hval_ptr, hfl_ptr, hbb_ptr, hkptr_eq]
            · intro J_after hJ_after
              have hwp := units_flip_loop_wp (Q := Q) (X := X) (tlim := tlim) hFlip hu' hml
                J_out J_after
                (fun bn' vs' m' hu2 hm2 => hJ_out (bn', pn, h', vs') m' ⟨hu2, hm2⟩)
                (fun bn' vs' m' hle' hu2 hm2 => hJ_after (bn', vs') m' ⟨hle', hu2, hm2⟩)
              dsimp only at hwp
              refine wp_expr_eq ?_ hwp
              dsimp only [L] at hkptr_eq ⊢
              rw [hsc_eq, hscr_ptr, hbb_ptr, hkptr_eq]
        · ftactic =>
            rw [← hscr_ptr, ← sweepUnits_carve_scr h' vs'] at hml
            exact hJ_out (bn, pn, h', vs') ml ⟨hu', hml⟩
        · ftactic =>
            rw [← hscr_ptr, ← sweepUnits_carve_scr h' vs'] at hml
            exact hJ_out (bn, pn, h', vs') ml ⟨hu', hml⟩
        · ftactic =>
            rw [← hscr_ptr, ← sweepUnits_carve_scr h' vs'] at hml
            exact hJ_out (bn, pn, h', vs') ml ⟨hu', hml⟩
        · ftactic =>
            rw [← hscr_ptr, ← sweepUnits_carve_scr h' vs'] at hml
            exact hJ_out (bn, pn, h', vs') ml ⟨hu', hml⟩

private theorem bu_ptr_off (p : BitVec 64) (a : BitVec 32) (n : Nat) (ha : a.toNat = n)
    (_hn : 4 * n < 2 ^ 64) :
    p + BitVec.setWidth 64 a * (4 : BitVec 64) = p + BitVec.ofNat 64 (4 * n) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    show (4 : BitVec 64).toNat = 4 from rfl, ha]; omega

private theorem bu_ptr_off2 (p : BitVec 64) (a : BitVec 32) (n : Nat) (ha : a.toNat = n)
    (_hn : 4 * (1280 + n) < 2 ^ 64) :
    p + 5120#64 + BitVec.setWidth 64 a * (4 : BitVec 64) =
      p + BitVec.ofNat 64 (4 * (1280 + n)) := by
  rw [BitVec.add_assoc]; congr 1
  have h1 := bu_ptr_off 5120#64 a n ha (by omega)
  rwa [show (5120#64 : BitVec 64) + BitVec.ofNat 64 (4 * n) =
    BitVec.ofNat 64 (4 * (1280 + n)) from by apply BitVec.eq_of_toNat_eq; bv_omega] at h1

/-! ## 6. Main WP Theorem (`kissat_sweep_backbone_units_wp`) -/

private theorem bu_e_let {V L rs ts} {op₁ op₂ : Op V ts} {k₁ k₂ : Tup V ts → Expr V L rs}
    (ho : op₁ = op₂) (hk : ∀ x, k₁ x = k₂ x) : Expr.let_ op₁ k₁ = Expr.let_ op₂ k₂ := by
  subst ho; exact congrArg (Expr.let_ op₁) (funext hk)
private theorem bu_e_load {V L rs t} {a₁ a₂ : Arg V i64} {k₁ k₂ : V t → Expr V L rs}
    (ha : a₁ = a₂) (hk : ∀ x, k₁ x = k₂ x) : Expr.load t a₁ k₁ = Expr.load t a₂ k₂ := by
  subst ha; exact congrArg (Expr.load t a₁) (funext hk)
private theorem bu_e_store {V L rs t} {v₁ v₂ : Arg V t} {a₁ a₂ : Arg V i64}
    {k₁ k₂ : Expr V L rs} (hv : v₁ = v₂) (ha : a₁ = a₂) (hk : k₁ = k₂) :
    Expr.store v₁ a₁ k₁ = Expr.store v₂ a₂ k₂ := by subst hv; subst ha; subst hk; rfl
private theorem bu_e_call {V L rs} (f : Sym) {as bs : List Ty}
    {a₁ a₂ : Tup (Arg V) as} {k₁ k₂ : Tup V bs → Expr V L rs}
    (ha : a₁ = a₂) (hk : ∀ x, k₁ x = k₂ x) : Expr.call f a₁ k₁ = Expr.call f a₂ k₂ := by
  subst ha; exact congrArg (Expr.call f a₁) (funext hk)
private theorem bu_e_jnz {V L rs} {c₁ c₂ : Arg V Ty.bool} {t₁ t₂ e₁ e₂ : Expr V L rs}
    (hc : c₁ = c₂) (ht : t₁ = t₂) (he : e₁ = e₂) : Expr.jnz c₁ t₁ e₁ = Expr.jnz c₂ t₂ e₂ := by
  subst hc; subst ht; subst he; rfl
private theorem bu_e_grp {V L rs sig} {b₁ b₂ : Tup L sig → Blocks V L rs sig}
    {k₁ k₂ : Tup L sig → Expr V L rs} (hb : ∀ j, b₁ j = b₂ j) (hk : ∀ j, k₁ j = k₂ j) :
    Expr.group b₁ k₁ = Expr.group b₂ k₂ := by rw [funext hb, funext hk]
private theorem bu_e_cons {V L rs ts sig} {h₁ h₂ : Tup V ts → Expr V L rs}
    {t₁ t₂ : Blocks V L rs sig} (hh : ∀ x, h₁ x = h₂ x) (ht : t₁ = t₂) :
    Blocks.cons h₁ t₁ = Blocks.cons h₂ t₂ := by rw [funext hh, ht]

local syntax "bu_p1" : tactic
local macro_rules
  | `(tactic| bu_p1) => `(tactic| first
      | refine bu_e_let rfl (fun _ => ?_) | refine bu_e_load rfl (fun _ => ?_)
      | refine bu_e_store rfl rfl ?_ | refine bu_e_call _ rfl (fun _ => ?_)
      | refine bu_e_jnz rfl ?_ ?_ | refine bu_e_grp (fun _ => ?_) (fun _ => ?_)
      | refine bu_e_cons (fun _ => ?_) ?_ | exact rfl)
local syntax "bu_p4" : tactic
local macro_rules | `(tactic| bu_p4) => `(tactic|
  (all_goals try bu_p1); (all_goals try bu_p1); (all_goals try bu_p1); (all_goals try bu_p1))
local syntax "bu_p16" : tactic
local macro_rules | `(tactic| bu_p16) => `(tactic| bu_p4; bu_p4; bu_p4; bu_p4)
local syntax "bu_p64" : tactic
local macro_rules | `(tactic| bu_p64) => `(tactic| bu_p16; bu_p16; bu_p16; bu_p16)

/-- FrameCalc WP proof for `kissat_sweep_backbone_units`: tests cone variable backbones,
installs level-0 units while preserving `SweepCoreInvW`, and builds the initial
`SweepPartStackOk` equivalence partition in `sim_sig`. -/
public theorem kissat_sweep_backbone_units_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec)
    (hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec) :
    ∀ args m Q X, sweepUnitsSpec args m Q X →
      Func.wp Γ kissat_sweep_backbone_units_body args m Q X := by
  rintro ⟨hp, nv, rbit_in, tlim, ⟨⟩⟩ m Q X
    ⟨h₀, F0, F_cur, vs₀, R, hkhdr₀, hcore₀, hlens₀, hcone₀, hhwm₀, hm₀, hQ⟩
  unfold Func.wp
  rw [kissat_sweep_backbone_units_body.eq_def]
  let L := kittenLayoutOfCap h₀.scratch_cap.toNat
  let ks₀ := kittenStateOfScratch L vs₀.scratch_buf
  let E₀ := kittenSubOf L ks₀.max_v.toNat
  have hscr_ge := hcone₀.scr_ge; have hscr_lt := hkhdr₀.1.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hmv_bds := sweep_maxV_bounds hscr_ge
  have hmv_le : L.maxV ≤ 8192 := hmv_bds.2.1
  have hmv_pos : 0 < L.maxV := by have := hmv_bds.1; dsimp only [L] at *; omega
  have hmv_toNat : L.mv32.toNat = L.maxV := Proofs.Kitten.kittenLayout_mv32_toNat hL_valid
  have hscr_len₀ : vs₀.scratch_buf.length = h₀.scratch_cap.toNat := hlens₀ .scratch_buf (by decide)
  have hscr_L₀ : vs₀.scratch_buf.length = L.scrLen := hscr_len₀.trans hL_scr.symm
  have hkrd₀ := sweep_scr_k6_read hL_valid hscr_L₀ hcone₀.inv
  have hks₀_bds := sweep_ks_nv_le_kmv hcone₀
  have hkb_toNat := classes_k6_base_toNat L hL_valid hmv_le
  have hk6_le₀ := (classes_k6_scr_le h₀ vs₀.scratch_buf.length nv.toNat hscr_ge hscr_lt
    hscr_len₀).1
  have heff₀ : E₀.effV = ks₀.max_v.toNat := Proofs.Kitten.kittenSubOf_effV hcone₀.inv.heff
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMaxV
      dsimp only [kittenMaxVarsSpec]
      have hmv32 : (BitVec.ofNat 64 (kittenMaxVars h₀.scratch_cap.toNat)).setWidth 32 = L.mv32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hmv_toNat]
        have : L.maxV = kittenMaxVars h₀.scratch_cap.toNat := rfl; omega
      have hmv_ne0 : (BitVec.ofNat 64 (kittenMaxVars h₀.scratch_cap.toNat)).setWidth 32 ≠ 0#32 := by
        rw [hmv32]; exact fun he => by
          have : L.mv32.toNat = 0 := congrArg BitVec.toNat he; rw [hmv_toNat] at this; omega
      have hnv_le32 :
          ¬ (BitVec.ofNat 64 (kittenMaxVars h₀.scratch_cap.toNat)).setWidth 32 < nv := by
        rw [hmv32]; exact fun hlt => by
          have h1 : L.mv32.toNat < nv.toNat := hlt; rw [hmv_toNat] at h1
          have h2 : nv.toNat ≤ L.maxV := hcone₀.nv_le_maxV; omega
      sym =>
        fsteps_nogrp
        ftactic =>
          have hkmv_rd : vs₀.scratch_buf[L.k6Base + 21]'(hkrd₀.1 21 (by decide)) = ks₀.max_v := by
            have h1 := hkrd₀.2.2.2.2.2.2.1
            rwa [List.getElem?_eq_getElem (hkrd₀.1 21 (by decide)), Option.getD_some] at h1
          have hkmv_le8 : ks₀.max_v.toNat ≤ 8192 := hks₀_bds.2.2.1
          have hkptr_ofnat : h₀.scratch_buf +
              BitVec.setWidth 64 ((1280 : BitVec 32) + L.mv32 <<< (1 : Nat)) *
                (4 : BitVec 64) =
              L.kPtr h₀.scratch_buf := by
            refine bu_ptr_off _ _ L.k6Base ?_ (by unfold KittenLayout.k6Base; omega)
            rw [BitVec.toNat_add, BitVec.toNat_shiftLeft,
              show (1280 : BitVec 32).toNat = 1280 from rfl, hmv_toNat, Nat.shiftLeft_eq]
            dsimp only [L, KittenLayout.k6Base] at *; omega
          have hkptr_def : L.kPtr h₀.scratch_buf =
              h₀.scratch_buf + BitVec.ofNat 64 (4 * L.k6Base) := rfl
          rw [hmv32, hkptr_ofnat, hkptr_def]
          rw [sweepUnits_carve_scr h₀ vs₀] at hm₀
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [← sweepUnits_carve_scr h₀ vs₀] at hm₀
              have hlvl_ptr : L.kPtr h₀.scratch_buf + BitVec.ofNat 64 32 * (4 : BitVec 64) =
                  L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oLvl) := rfl
              have hass_ptr : L.kPtr h₀.scratch_buf +
                  BitVec.setWidth 64 ((32 : BitVec 32) + (9 : BitVec 32) * ks₀.max_v) *
                    (4 : BitVec 64) =
                  L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oAssump) := by
                refine bu_ptr_off _ _ _ ?_ (by unfold KittenSub.oAssump; omega)
                unfold KittenSub.oAssump
                rw [BitVec.toNat_add, BitVec.toNat_mul, show (32 : BitVec 32).toNat = 32 from rfl,
                  show (9 : BitVec 32).toNat = 9 from rfl, heff₀]; omega
              have hkvals_ptr : L.kPtr h₀.scratch_buf +
                  BitVec.setWidth 64 ((32 : BitVec 32) + (10 : BitVec 32) * ks₀.max_v) *
                    (4 : BitVec 64) =
                  L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oVals) := by
                refine bu_ptr_off _ _ _ ?_ (by unfold KittenSub.oVals; omega)
                unfold KittenSub.oVals
                rw [BitVec.toNat_add, BitVec.toNat_mul, show (32 : BitVec 32).toNat = 32 from rfl,
                  show (10 : BitVec 32).toNat = 10 from rfl, heff₀]; omega
              have hkimp_ptr : h₀.scratch_buf + BitVec.ofNat 64 1280 * (4 : BitVec 64) =
                  h₀.scratch_buf + 5120#64 := rfl
              have hkext_ptr : h₀.scratch_buf + 5120#64 +
                  BitVec.setWidth 64 L.mv32 * (4 : BitVec 64) =
                  h₀.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)) :=
                bu_ptr_off2 h₀.scratch_buf L.mv32 L.maxV hmv_toNat (by omega)
              rw [hkmv_rd, ← hkptr_def, hlvl_ptr, hass_ptr, hkvals_ptr, hkimp_ptr, hkext_ptr]
              refine (congrArg (fun e => wp Γ Q X e m) ?_).mpr
                (units_init_loop_wp (X := X) hkhdr₀ hcore₀ hlens₀ hcone₀ hhwm₀ hm₀ _
                  fun bb_n part_n vs₁ m₁ hu₁ hm₁ =>
                    units_outer_wp (X := X) (tlim := tlim) hFlip hSolve hRefine hSaveCore hApplyCore
                      hUnit hQ hu₁ hm₁)
              unfold swUnitsInitLoopAst swUnitsOuterAst swUnitsFlipAst swUnitsAfterFlipAst
                swUnitsFlipRemAst swUnitsSolveDispatchAst swUnitsFilterAst swUnitsD20Ast
              bu_p64; bu_p64; bu_p64; bu_p64; bu_p64; bu_p64; bu_p64; bu_p64

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
