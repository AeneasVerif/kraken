/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_backbone_units
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_refine_signatures
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_solve
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_rearm
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_flip_literal
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_live_clause
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.DriverHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-! # FrameCalc WP Proof for `kissat_sweep_backbone_units` -/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat LeanQbe.T LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Clause LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep LeanQbe.T.FC
open scoped LeanQbe.T.FC

private structure UnitsStateInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h₀ : FullHdr) (hp : BitVec 64) (nv : BitVec 32) (vs₀ : ArrVals)
    (h' : FullHdr) (vs' : ArrVals) (rbit : BitVec 32) : Prop where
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
  cone : SweepConeOk F_cur h' vs' nv.toNat
  hwm : SweepHwmOk h' vs'.glue_used vs'.scratch_buf
  rbit_le : rbit.toNat ≤ 64
  mv_eq : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).max_v =
    (kittenStateOfScratch (kittenLayoutOfCap h₀.scratch_cap.toNat) vs₀.scratch_buf).max_v

private theorem sweepUnits_carve_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepUnitsArrs vs = (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h (sweepUnitsArrs.erase .scratch_buf) vs) := by
  simpa only [arrAtom] using ArrSet.extract (h := h) (as := sweepUnitsArrs) (vs := vs)
    (a := .scratch_buf) (by decide)

private theorem sweepUnits_carve_read5 (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepUnitsArrs vs = (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i64) h.sim_sig vs.sim_sig ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h (sweepUnitsArrs.filter
        (· ∉ [.work_stk1, .flags, .values, .sim_sig, .scratch_buf])) vs) := by
  rw [ArrSet.carve [.work_stk1, .flags, .values, .sim_sig, .scratch_buf]
    (by decide) sweepUnitsArrs_nodup (by decide)]
  simp only [ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp, arrAtom, array64_eq_array]
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem sweepUnits_set_scr_mem {h h' : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h.CfgEq h') (hscr_ptr : h'.scratch_buf = h.scratch_buf)
    (hm : (Eq (h'.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
      ArrSet h (sweepUnitsArrs.erase .scratch_buf) vs ⋆ R) m) :
    (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs (vs.set .scratch_buf scr') ⋆ R) m := by
  have hnot : ArrayFieldTag.scratch_buf ∉ sweepUnitsArrs.erase .scratch_buf := by decide
  have hrest : ArrSet h (sweepUnitsArrs.erase .scratch_buf) vs =
      ArrSet h' (sweepUnitsArrs.erase .scratch_buf) (vs.set .scratch_buf scr') := by
    rw [ArrSet.congr_hdr hcfg]
    refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .scratch_buf := fun he => hnot (he ▸ ha)
    exact (ArrVals.get_set_ne vs hne scr').symm
  have hscr_eq : (vs.set .scratch_buf scr').scratch_buf = scr' := rfl
  rw [hrest] at hm; rw [sweepUnits_carve_scr h' (vs.set .scratch_buf scr'), hscr_eq, hscr_ptr]
  framecalc

private theorem unitsInv_scr_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h₀ h h' : FullHdr} {hp : BitVec 64} {nv rbit : BitVec 32} {vs₀ vs : ArrVals}
    {scr' : List (BitVec 32)} (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit)
    (hcfg : h.CfgEq h') (hfr' : SweepDenseFrame h h') (hcv' : h'.cur_vars = h.cur_vars)
    (hwl' : h'.wlen = h.wlen) (hte' : h'.trail_end = h.trail_end)
    (hfuel' : h'.fuel.toNat ≤ h.fuel.toNat) (hb' : SweepHdrBounds h') (hk' : SweepKittenHdr h' hp)
    (hinc' : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (hlen' : scr'.length = h'.scratch_cap.toNat)
    (hinv' : KittenInv (kittenLayoutOfCap h'.scratch_cap.toNat)
      (ConeModelSet F_cur vs.work_stk1 nv.toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr'))
    (hnv' : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').nv =
      BitVec.ofNat 32 nv.toNat)
    (hmv' : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').max_v =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v)
    (hhwm' : SweepHwmOk h' vs.glue_used scr') :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' (vs.set .scratch_buf scr') rbit := by
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  exact
    { fr := hu.fr.trans hfr', cv := hcv'.trans hu.cv, fuel := Nat.le_trans hfuel' hu.fuel
      bounds := hb', khdr := hk'
      core := sweepCoreInvW_congr hu.core hcv' hfr'.arena_len hwl' hfr'.dense_mode
        hfr'.cur_level_zero hte' hinc' rfl rfl rfl rfl rfl rfl rfl rfl rfl
      lens := arrLensOk_set (arrLensOk_congr_hdr hcfg hu.lens) .scratch_buf scr' hlen'
      out := fun a ha => by
        rw [ArrVals.get_set_ne vs (a := .scratch_buf) (b := a)
          (fun he => ha (by subst he; decide)) scr']
        exact hu.out a ha
      ws1 := hu.ws1, ar := hu.ar
      cone := sweepConeOk_congr hu.cone hsc hcv' rfl (hsc ▸ hinv') (hsc ▸ hnv')
      hwm := hhwm', rbit_le := hu.rbit_le, mv_eq := hmv'.trans hu.mv_eq }

private theorem unitsInv_set_scr_prefix {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h₀ h : FullHdr} {hp : BitVec 64} {nv rbit : BitVec 32} {vs₀ vs : ArrVals}
    {idx : Nat} {v : BitVec 32} (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit)
    (hidx : idx < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base) :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h
      (vs.set .scratch_buf (vs.scratch_buf.set idx v)) rbit := by
  have hscr_len : (vs.scratch_buf.set idx v).length = h.scratch_cap.toNat := by
    have hl := hu.lens .scratch_buf (by decide)
    change vs.scratch_buf.length = h.scratch_cap.toNat at hl; rw [List.length_set, hl]
  have hks := kittenStateOfScratch_set_prefix (L := kittenLayoutOfCap h.scratch_cap.toNat)
    (scr := vs.scratch_buf) (v := v) hidx
  exact unitsInv_scr_upd hu rfl (SweepDenseFrame.refl hu.core.cur_level_zero) rfl rfl rfl
    (Nat.le_refl _) hu.bounds hu.khdr hu.core.witness.inconsistent_sound hscr_len
    (hks ▸ hu.cone.inv) (hks ▸ hu.cone.nv_eq) (by rw [hks]) (sweepHwmOk_congr_scr hu.hwm rfl hks)

private theorem unitsInv_upd_meta {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv rbit rbit' : BitVec 32} {vs₀ vs vs_sub : ArrVals}
    {sub : List ArrayFieldTag} (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit)
    (_hsub : sub ⊆ sweepUnitsArrs) (hsub_len : ArrLensOk h sub vs_sub)
    (heq_sub : ∀ a, a ∈ sub → a = .flags ∨ a = .sim_sig ∨ vs_sub a = vs a)
    (hr : rbit'.toNat ≤ 64) :
    let vs' := ArrVals.ofFn fun a => if a ∈ sub then vs_sub a else vs a
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit' := by
  intro vs'
  have heq : ∀ a, a ≠ .flags → a ≠ .sim_sig → vs' a = vs a := fun a hfl hsg => by
    dsimp only [vs']; rw [ArrVals.get_ofFn]
    by_cases hm : a ∈ sub
    · simp only [hm, ↓reduceIte]
      rcases heq_sub a hm with rfl | rfl | he <;>
        first | exact absurd rfl hfl | exact absurd rfl hsg | exact he
    · simp only [hm, ↓reduceIte]
  have hws1 : vs'.work_stk1 = vs.work_stk1 := heq .work_stk1 (by decide) (by decide)
  have hscr : vs'.scratch_buf = vs.scratch_buf := heq .scratch_buf (by decide) (by decide)
  have hgu : vs'.glue_used = vs.glue_used := heq .glue_used (by decide) (by decide)
  exact
    { fr := hu.fr, cv := hu.cv, fuel := hu.fuel, bounds := hu.bounds, khdr := hu.khdr
      core := sweepCoreInvW_congr hu.core rfl rfl rfl rfl hu.core.cur_level_zero rfl
        hu.core.witness.inconsistent_sound (heq .values (by decide) (by decide))
        (heq .level (by decide) (by decide)) (heq .reason (by decide) (by decide))
        (heq .trail (by decide) (by decide)) (heq .trail_pos (by decide) (by decide))
        (heq .frame_trail (by decide) (by decide)) (heq .arena (by decide) (by decide))
        (heq .watch_vec (by decide) (by decide)) (heq .watch_stk (by decide) (by decide))
      lens := arrLensOk_merge rfl hu.lens
        (fun a ha => by
          dsimp only [vs']; rw [ArrVals.get_ofFn]
          by_cases hm : a ∈ sub; simp only [hm, ↓reduceIte]; exact hsub_len a hm
          exact absurd ha hm)
        (fun a ha => by
          dsimp only [vs']; rw [ArrVals.get_ofFn]
          by_cases hm : a ∈ sub; exact absurd hm ha; simp only [hm, ↓reduceIte])
      out := fun a ha => by
        rw [heq a (fun he => ha (he ▸ by decide)) (fun he => ha (he ▸ by decide))]
        exact hu.out a ha
      ws1 := hws1.trans hu.ws1, ar := (heq .arena (by decide) (by decide)).trans hu.ar
      cone := sweepConeOk_congr hu.cone rfl rfl hws1 (hscr ▸ hu.cone.inv) (hscr ▸ hu.cone.nv_eq)
      hwm := hgu ▸ hscr ▸ hu.hwm, rbit_le := hr, mv_eq := hscr ▸ hu.mv_eq }

private theorem unitsInv_flip_upd {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv rbit : BitVec 32} {vs₀ vs : ArrVals} {scr' : List (BitVec 32)}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit)
    (hpost : KittenFlipLiteralPost (ConeModelSet F_cur vs.work_stk1 nv.toNat)
      h vs.scratch_buf scr') :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .scratch_buf scr') rbit :=
  unitsInv_scr_upd hu rfl (SweepDenseFrame.refl hu.core.cur_level_zero) rfl rfl rfl
    (Nat.le_refl _) hu.bounds hu.khdr hu.core.witness.inconsistent_sound hpost.scr_len hpost.inv
    (hpost.nv_eq.trans hu.cone.nv_eq) hpost.tail_eq.2.1
    (sweepHwmOk_of_tailEq hu.hwm rfl hpost.tail_eq hpost.nv_eq)

private theorem unitsInv_assign_upd {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h h1 : FullHdr}
    {hp : BitVec 64} {nv rbit lit : BitVec 32} {vs₀ vs vs1 : ArrVals} {ok : Bool}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit) (hcfg : h.CfgEq h1)
    (hfr1 : SweepDenseFrame h h1) (hcv1 : h1.cur_vars = h.cur_vars) (hwl1 : h1.wlen = h.wlen)
    (hfuel1 : h1.fuel = h.fuel) (hb1 : SweepHdrBounds h1)
    (hau : AssignUnitPost F0 F_cur h h1 vs vs1 lit ok)
    (h1_out : ∀ a, a ∉ assignUnitArrs → vs1 a = vs a) :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h1 vs1 rbit := by
  have hws1 : vs1.work_stk1 = vs.work_stk1 := h1_out .work_stk1 (by decide)
  have hgu : vs1.glue_used = vs.glue_used := h1_out .glue_used (by decide)
  have hscr : vs1.scratch_buf = vs.scratch_buf := h1_out .scratch_buf (by decide)
  have hsc : h1.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  exact
    { fr := hu.fr.trans hfr1, cv := hcv1.trans hu.cv, fuel := by rw [hfuel1]; exact hu.fuel
      bounds := hb1, khdr := sweepKittenHdr_of_frame hu.khdr hb1 hcfg
      core := sweepCoreInvW_of_assignUnit hu.core ok hfr1 hcv1 hwl1 hau
        (h1_out .arena (by decide)) (h1_out .watch_vec (by decide)) (h1_out .watch_stk (by decide))
      lens := arrLensOk_merge hcfg hu.lens hau.ok_post.arr_lens h1_out
      out := fun a ha => by
        rw [h1_out a (fun hm => ha (assignUnitArrs_sub_sweepUnits hm))]; exact hu.out a ha
      ws1 := hws1.trans hu.ws1, ar := (h1_out .arena (by decide)).trans hu.ar
      cone := sweepConeOk_congr hu.cone hsc hcv1 hws1
        (by rw [hscr]; exact hu.cone.inv) (by rw [hscr]; exact hu.cone.nv_eq)
      hwm := by dsimp only [SweepHwmOk]; rw [hsc, hgu, hscr]; exact hu.hwm
      rbit_le := hu.rbit_le, mv_eq := by rw [hsc, hscr]; exact hu.mv_eq }

private theorem unitsInv_addLive_upd {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv rbit : BitVec 32} {vs₀ vs : ArrVals} {scr' : List (BitVec 32)}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit)
    (hpost :
      KittenAddLiveClausePost (ConeModelSet F_cur vs.work_stk1 nv.toNat) h vs.scratch_buf scr') :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .scratch_buf scr') rbit :=
  unitsInv_scr_upd hu rfl (SweepDenseFrame.refl hu.core.cur_level_zero) rfl rfl rfl
    (Nat.le_refl _) hu.bounds hu.khdr hu.core.witness.inconsistent_sound hpost.scr_len hpost.inv
    (hpost.nv_eq.trans hu.cone.nv_eq) hpost.tail_eq.2.1
    (sweepHwmOk_of_tailEq hu.hwm rfl hpost.tail_eq hpost.nv_eq)

private theorem unitsInv_sweepCnt_upd {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv rbit : BitVec 32} {vs₀ vs : ArrVals}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit) :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ (h.set_sweep_cnt (h.sweep_cnt + 1#64)) vs rbit :=
  { fr := hu.fr.trans (sweepDenseFrame_set_sweep_cnt hu.core.cur_level_zero _)
    cv := hu.cv, fuel := hu.fuel, bounds := sweepHdrBounds_set_sweep_cnt hu.bounds _
    khdr := sweepKittenHdr_set_sweep_cnt hu.khdr _
    core := sweepCoreInvW_congr hu.core rfl rfl rfl rfl hu.core.cur_level_zero rfl
      hu.core.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
    lens := arrLensOk_congr_hdr rfl hu.lens, out := hu.out, ar := hu.ar, ws1 := hu.ws1
    cone := sweepConeOk_congr hu.cone rfl rfl rfl hu.cone.inv hu.cone.nv_eq
    hwm := hu.hwm, rbit_le := hu.rbit_le, mv_eq := hu.mv_eq }

private theorem unitsInv_set_incons_unsat {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv rbit : BitVec 32} {vs₀ vs : ArrVals}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit)
    (hinc : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).incons ≠
      0#32) : F0.Unsat ∧ UnitsStateInv F0 F_cur h₀ hp nv vs₀ (h.set_inconsistent 1#64) vs rbit := by
  have hcur := coneModelSet_unsat_of_empty (hu.cone.inv.clauses.incons_ok hinc)
  exact ⟨hu.core.witness.ext_sound.2 hcur,
    { fr := hu.fr.trans (sweepDenseFrame_set_inconsistent hu.core.cur_level_zero _)
      cv := hu.cv, fuel := hu.fuel, bounds := sweepHdrBounds_set_inconsistent hu.bounds _
      khdr := sweepKittenHdr_set_inconsistent hu.khdr _
      core := sweepCoreInvW_congr hu.core rfl rfl rfl rfl hu.core.cur_level_zero rfl
        (fun _ => hcur) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      lens := arrLensOk_congr_hdr rfl hu.lens, out := hu.out, ar := hu.ar, ws1 := hu.ws1
      cone := sweepConeOk_congr hu.cone rfl rfl rfl hu.cone.inv hu.cone.nv_eq
      hwm := hu.hwm, rbit_le := hu.rbit_le, mv_eq := hu.mv_eq }⟩

private theorem units_scrLen_ge (L : KittenLayout) :
    L.k6Base + L.k6Fixed ≤ L.scrLen ∧ L.phtMerged + L.maxV ≤ L.k6Base := by
  unfold KittenLayout.scrLen KittenLayout.k6Fixed KittenLayout.phtMerged KittenLayout.k6Base; omega

private theorem units_k6_scr_le (h : FullHdr) (len nv : Nat)
    (hge : kittenMinScr ≤ h.scratch_cap.toNat) (_hlt : h.scratch_cap.toNat < dimacsBound)
    (hlen : len = h.scratch_cap.toNat) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    1280 + 2 * L.maxV + 32 ≤ len ∧ (nv ≤ L.maxV → L.phtMerged + nv ≤ L.k6Base) := by
  intro L
  have hs : L.scrLen = h.scratch_cap.toNat := sweep_layout_scrLen hge
  dsimp only [KittenLayout.scrLen, KittenLayout.k6Fixed, KittenLayout.phtMerged,
    KittenLayout.k6Base] at hs ⊢
  exact ⟨by omega, fun _ => by omega⟩

private theorem units_lit_xor1_lt (il wf nv : BitVec 32) (hil : il.toNat < nv.toNat)
    (hnv : nv.toNat ≤ 8192) (hwf : wf = 0#32 ∨ wf = 1#32) :
    ((((il <<< 1#32) ||| wf) ^^^ 1#32) : BitVec 32).toNat < 2 * nv.toNat := by
  have hw2 : wf.toNat < 2 := hwf.elim (fun h => by subst h; decide) (fun h => by subst h; decide)
  rw [bv32_lit_xor1, bv32_shl1_or_bit il wf (by omega) hw2, nat_xor1_lit2 il.toNat wf.toNat hw2]
  omega

private abbrev UnitsPost (F0 : CNF Nat) (F_cur : List (List Nat)) (h₀ : FullHdr) (hp : BitVec 64)
    (nv : BitVec 32) (vs₀ : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    SweepDenseFrame h₀ h' → h'.cur_vars = h₀.cur_vars → h'.fuel.toNat ≤ h₀.fuel.toNat →
    SweepHdrBounds h' → SweepCoreInvW F0 F_cur h' vs' → ArrLensOk h' sweepUnitsArrs vs' →
    (∀ a : ArrayFieldTag, a ∉ sweepUnitsArrs → vs' a = vs₀ a) →
    vs'.arena = vs₀.arena → vs'.work_stk1 = vs₀.work_stk1 → SweepConeOk F_cur h' vs' nv.toNat →
    SweepHwmOk h' vs'.glue_used vs'.scratch_buf → (r = 0xFFFFFFFFFFFFFFFF#64 → F0.Unsat) →
    (r ≠ 0xFFFFFFFFFFFFFFFF#64 → r.toNat ≤ 64) →
    (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' → Q (r, ()) m'

private theorem units_lens5 {h : FullHdr} {vs : ArrVals} (hl : ArrLensOk h sweepUnitsArrs vs) :
    vs.scratch_buf.length = h.scratch_cap.toNat ∧ vs.work_stk1.length = 2 * h.max_vars.toNat ∧
    vs.flags.length = h.max_vars.toNat ∧ vs.values.length = 2 * h.max_vars.toNat ∧
    vs.sim_sig.length = h.max_vars.toNat :=
  ⟨hl .scratch_buf (by decide), hl .work_stk1 (by decide),
   hl .flags (by decide), hl .values (by decide), hl .sim_sig (by decide)⟩
private theorem units_ret_from_inv {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv rbit : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (Q : BitVec 64 × PUnit → Mem 64 → Prop) (hQ : UnitsPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit)
    (r : BitVec 64) (hr_unsat : r = 0xFFFFFFFFFFFFFFFF#64 → F0.Unsat)
    (hr_bd : r ≠ 0xFFFFFFFFFFFFFFFF#64 → r.toNat ≤ 64)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m) : Q (r, ()) m :=
  hQ r h vs m hu.fr hu.cv hu.fuel hu.bounds hu.core hu.lens hu.out hu.ar hu.ws1 hu.cone hu.hwm
    hr_unsat hr_bd hm

private theorem units_flip_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv rbit : BitVec 32} {a_lit : Arg Val i32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit)
    (hlit : a_lit.val.toNat < 2 * nv.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (k : Tup Val [.bool] → Expr Val Cont rs)
    (hk : ∀ (ok : Bool) vs' m', UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit →
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs' ⋆ R) m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
      (Arg.var hp, a_lit, ()) k) m := by
  have hscr_ge := hu.cone.scr_ge
  have hscr_lt := hu.bounds.scratch_cap_lt
  have hlen_scr : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hflip_lit : a_lit.val.toNat <
      2 * (kittenStateOfScratch
        (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat := by
    rw [hu.cone.nv_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by
        have := hu.cone.nv_le_maxV; have := (sweep_maxV_bounds hscr_ge).2.1; omega)]
    exact hlit
  rcases hu.khdr with ⟨avail', maxV', hkh'⟩
  rw [sweepUnits_carve_scr h vs] at hm
  c0_hcall hFlip
  refine ⟨ConeModelSet F_cur vs.work_stk1 nv.toNat, h, avail', maxV', vs.scratch_buf, _,
    ⟨hkh', hlen_scr, hu.cone.inv, hflip_lit⟩, by framecalc, fun ok scr' m' hpost hm' => ?_⟩
  exact hk ok (vs.set .scratch_buf scr') m' (unitsInv_flip_upd hu hpost)
    (sweepUnits_set_scr_mem rfl rfl (by framecalc))

private theorem units_refine_sig_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv rbit : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hSig : Γ.Has "kissat_sweep_refine_signatures" sweepRefineSigSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit) (hr_lt : rbit.toNat < 64)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ vs' m', UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs' (rbit + 1#32) →
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs' ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := []) "kissat_sweep_refine_signatures"
      (Arg.var hp, Arg.var nv, Arg.var rbit, ()) k) m := by
  have hscr_ge := hu.cone.scr_ge; have hscr_lt := hu.bounds.scratch_cap_lt
  have hmv_lt := hu.bounds.dense.max_vars_lt; have hcv_le := hu.bounds.dense.cur_vars_le
  have hveff : swpValidEffV (kittenLayoutOfCap h.scratch_cap.toNat).maxV (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v.toNat :=
    ⟨hu.cone.inv.heff.1, hu.cone.inv.heff.2.1, hu.cone.inv.heff.2.2⟩
  have hnv_mv : nv.toNat ≤ (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      vs.scratch_buf).max_v.toNat := by
    have := hu.cone.inv.clauses.nv_le
    rw [Proofs.Kitten.kittenSubOf_effV hu.cone.inv.heff, hu.cone.nv_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hu.cone.nv_le_maxV; have := (sweep_maxV_bounds hscr_ge).2.1
                           omega)] at this
    exact this
  have hnv_8192 : nv.toNat ≤ 8192 := Nat.le_trans hu.cone.nv_le_maxV (sweep_maxV_bounds hscr_ge).2.1
  have hnv_2mv : nv.toNat ≤ 2 * h.max_vars.toNat := by have h1 := hu.cone.nv_le_cv; omega
  rw [ArrSet.carve sweepSimArrs sweepSimArrs_sub_sweepUnits sweepUnitsArrs_nodup sweepSimArrs_nodup]
    at hm; c0_hcall hSig
  refine ⟨h, vs, _, hmv_lt, hscr_lt, hcv_le, arrLensOk_subset sweepSimArrs_sub_sweepUnits hu.lens,
    hveff, hnv_mv, hnv_2mv, hu.cone.cone_lt, by framecalc, fun sig' m' hsig' hm' => ?_⟩
  obtain ⟨hm_m', _, _⟩ := arrSet_merge_call sweepSimArrs_sub_sweepUnits sweepUnitsArrs_nodup
    sweepSimArrs_nodup (rfl : h.CfgEq h) (R := R) (m := m') (by framecalc)
  exact hk _ m' (unitsInv_upd_meta (vs_sub := { vs with sim_sig := sig' }) hu
    sweepSimArrs_sub_sweepUnits
    (fun a ha => by
      have hm := sweepSimArrs_sub_sweepUnits ha
      rcases (by simpa [sweepSimArrs] using ha : a = .work_stk1 ∨ a = .sim_sig ∨ a = .scratch_buf)
        with rfl | rfl | rfl
      · exact hu.lens .work_stk1 hm
      · change sig'.length = h.max_vars.toNat; exact hsig'
      · exact hu.lens .scratch_buf hm)
    (fun a ha => by
      rcases (by simpa [sweepSimArrs] using ha : a = .work_stk1 ∨ a = .sim_sig ∨ a = .scratch_buf)
        with rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := hu.rbit_le; omega)) hm_m'

private theorem units_solve_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp rem : BitVec 64}
    {nv rbit test_lit : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit) (htl : test_lit.toNat < 2 * nv.toNat)
    (hprep : let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L vs.scratch_buf
      KittenInv L (ConeModelSet F_cur vs.work_stk1 nv.toNat) ks ∧
      ks.nv = nv ∧ kittenAssumpLits ks = [test_lit.toNat] ∧
      SweepHwmOk h vs.glue_used vs.scratch_buf)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m) (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (d fuel' : BitVec 64) (scr' : List (BitVec 32)) m',
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ (h.set_fuel fuel') (vs.set .scratch_buf scr') rbit →
      (d = 0#64 ∨ d = 10#64 ∨ d = 20#64) → (d = 20#64 →
        kittenSemEntails (ConeModelSet F_cur vs.work_stk1 nv.toNat) [(test_lit ^^^ 1#32).toNat] ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause
          [2 * (vs.work_stk1[(test_lit.toNat ^^^ 1) / 2]?.getD 0#32).toNat +
            (test_lit.toNat ^^^ 1) % 2])) →
      (Eq ((h.set_fuel fuel').At hp) ⋆ ArrSet (h.set_fuel fuel') sweepUnitsArrs
        (vs.set .scratch_buf scr') ⋆ R) m' → wp Γ Q X (k (d, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_sweep_solve"
      (Arg.var hp, Arg.var nv, Arg.var rem, ()) k) m := by
  have _ := htl; have hlen_scr := hu.lens .scratch_buf (by decide)
  change vs.scratch_buf.length = h.scratch_cap.toNat at hlen_scr
  rw [sweepUnits_carve_scr h vs] at hm; c0_hcall hSolve
  refine ⟨h, vs.scratch_buf, ConeModelSet F_cur vs.work_stk1 nv.toNat, _, hu.bounds.scratch_cap_lt,
    hlen_scr, hprep.1, hprep.2.1, by framecalc,
    fun d fuel' scr' m' hlen' hfuel' _ hinv' _ hnv' htl' _ hass' _ hd h20 hm' => ?_⟩
  have hu' := unitsInv_scr_upd hu (by rfl : h.CfgEq (h.set_fuel fuel'))
    (sweepDenseFrame_set_fuel hu.core.cur_level_zero fuel') rfl rfl rfl hfuel'
    (sweepHdrBounds_set_fuel hu.bounds fuel') (sweepKittenHdr_set_fuel hu.khdr fuel')
    hu.core.witness.inconsistent_sound hlen' hinv' (by
      change (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv =
        BitVec.ofNat 32 nv.toNat; rw [hnv']; simp)
    htl'.2.1 (sweepHwmOk_of_tailEq hprep.2.2.2 rfl htl' (by rw [hnv', hprep.2.1]))
  have hm_m' := sweepUnits_set_scr_mem (h := h) (h' := h.set_fuel fuel') (R := R) (m := m')
    rfl rfl (by framecalc)
  refine hk d fuel' scr' m' hu' hd (fun h20_eq => ?_) hm_m'
  have huns := h20 h20_eq; rw [hass', hprep.2.2.1] at huns; exact coneModelSet_unsat_unit huns

private theorem units_assign_unit_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv rbit gl : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit)
    (hgl_lt : gl.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [gl.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (k : Tup Val [.bool] → Expr Val Cont rs)
    (hk : ∀ (ok : Bool) h' vs' m',
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' rbit →
      (ok = false → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
      (Arg.var hp, Arg.var gl, ()) k) m := by
  have htr0 : ClauseTrailOk F0 F_cur h vs :=
    { ext_sound := hu.core.witness.ext_sound, cur_level_le := hu.core.witness.cur_level_le
      inconsistent_sound := hu.core.witness.inconsistent_sound
      trail_lits_lt := hu.core.witness.trail_lits_lt, lvl_le := hu.core.witness.lvl_le
      trail_vars_nodup := hu.core.witness.trail_vars_nodup
      vals_domain := hu.core.witness.vals_domain, vals_true_iff := hu.core.witness.vals_true_iff
      vals_false_iff := hu.core.witness.vals_false_iff
      dec_earliest := hu.core.witness.dec_earliest
      levels_inhabited := hu.core.witness.levels_inhabited
      level0_sound := hu.core.witness.level0_sound, trail_pos_inv := hu.core.witness.trail_pos_inv
      level0_rsn_none := hu.core.witness.level0_rsn_none
      frame_trail_lt := hu.core.witness.frame_trail_lt
      frame_trail_mono := hu.core.witness.frame_trail_mono
      frame_trail_before_lt := hu.core.witness.frame_trail_before_lt }
  have hau_ok : AssignUnitOk F0 F_cur h vs :=
    ⟨hu.bounds.dense.max_vars_lt, hu.bounds.dense.cur_vars_le, hu.bounds.dense.trail_end_le,
     hu.bounds.dense.propagated_le, h.cur_level.isLt,
     arrLensOk_subset assignUnitArrs_sub_sweepUnits hu.lens, htr0⟩
  rw [ArrSet.carve assignUnitArrs assignUnitArrs_sub_sweepUnits sweepUnitsArrs_nodup (by decide)]
    at hm; c0_hcall hUnit
  refine ⟨F0, F_cur, h, vs, _, hau_ok, fun _ => hent, by framecalc,
    fun ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' vs_sub m' hau hm' => ?_⟩
  let h1 := assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss'
  obtain ⟨hm_m', h_in, h_out⟩ := arrSet_merge_call assignUnitArrs_sub_sweepUnits
    sweepUnitsArrs_nodup (by decide) (by rfl : h.CfgEq h1) (R := R) (m := m') (by framecalc)
  let vs1 := ArrVals.ofFn fun a => if a ∈ assignUnitArrs then vs_sub a else vs a
  have h1_lens : ArrLensOk h1 assignUnitArrs vs1 := fun a ha => by
    rw [h_in a ha]; exact hau.ok_post.arr_lens a ha
  have hv : vs1.values = vs_sub.values := h_in .values (by decide)
  have htr : vs1.trail = vs_sub.trail := h_in .trail (by decide)
  have hlvl : vs1.level = vs_sub.level := h_in .level (by decide)
  have hrsn : vs1.reason = vs_sub.reason := h_in .reason (by decide)
  have htp : vs1.trail_pos = vs_sub.trail_pos := h_in .trail_pos (by decide)
  have hft : vs1.frame_trail = vs_sub.frame_trail := h_in .frame_trail (by decide)
  have ht := hau.ok_post.trail_ok
  have hto : ClauseTrailOk F0 F_cur h1 vs1 :=
    { ht with
      trail_lits_lt := fun i hi => htr ▸ ht.trail_lits_lt i hi
      vals_domain := fun l hl => hv ▸ ht.vals_domain l hl
      trail_vars_nodup := fun i j hi hj h => ht.trail_vars_nodup i j hi hj (by simpa [htr] using h)
      vals_true_iff := fun l hl => by simpa [hv, htr] using ht.vals_true_iff l hl
      vals_false_iff := fun l hl => by simpa [hv, htr] using ht.vals_false_iff l hl
      lvl_le := fun i hi => by simpa [hlvl, htr] using ht.lvl_le i hi
      dec_earliest := fun i j hi hj h1 h2 => ht.dec_earliest i j hi hj
        (by simpa [hlvl, htr] using h1) (by simpa [hlvl, hrsn, htr] using h2)
      levels_inhabited := fun L h1 h2 => by simpa [hlvl, htr] using ht.levels_inhabited L h1 h2
      level0_sound := fun i hi h0 => by
        simpa [htr] using ht.level0_sound i hi (by simpa [hlvl, htr] using h0)
      trail_pos_inv := fun i hi => by simpa [htp, htr] using ht.trail_pos_inv i hi
      level0_rsn_none := fun i hi h0 => by
        simpa [hrsn, htr] using ht.level0_rsn_none i hi (by simpa [hlvl, htr] using h0)
      frame_trail_lt := fun L hL => hft ▸ ht.frame_trail_lt L hL
      frame_trail_mono := fun L1 L2 h12 h2 => hft ▸ ht.frame_trail_mono L1 L2 h12 h2
      frame_trail_before_lt := fun L h1 h2 i hi => by
        simpa [hlvl, htr] using ht.frame_trail_before_lt L h1 h2 i (hft ▸ hi) }
  have hau' : AssignUnitPost F0 F_cur h h1 vs vs1 gl ok :=
    { ok_post := { hau.ok_post with arr_lens := h1_lens, trail_ok := hto }
      cur_level_zero := hau.cur_level_zero, unowned_eq := h_out
      on_false_lt := hau.on_false_lt, on_false := hau.on_false }
  have hfr1 := sweepDenseFrame_of_assignUnitHdr (h := h) te' prop' cl' unass' unfl' inc' ta' ba'
    hl' qsi' qss' hau.cur_level_zero
  have hb1 := sweepHdrBounds_of_assignUnitHdr hu.bounds te' prop' cl' unass' unfl' inc' ta' ba'
    hl' qsi' qss' hau.ok_post.trail_end_le hau.ok_post.propagated_le
  exact hk ok h1 vs1 m' (unitsInv_assign_upd hu rfl hfr1 rfl rfl rfl hb1 hau' h_out)
    (fun hfls => (hau.on_false_lt hgl_lt hfls).1) hm_m'

private theorem units_add_live_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv rbit lit : BitVec 32} {a_b : Arg Val i32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hAddLive : Γ.Has "kitten_add_live_clause" kittenAddLiveClauseSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit)
    (hlit : lit.toNat < 2 * nv.toNat) (hb : a_b.val = 0xFFFFFFFF#32)
    (hsem : kittenSemEntails (ConeModelSet F_cur vs.work_stk1 nv.toNat) [lit.toNat])
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ vs' m', UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit →
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs' ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := []) "kitten_add_live_clause"
      (Arg.var hp, Arg.var lit, a_b, ()) k) m := by
  have hscr_ge := hu.cone.scr_ge
  have hlen_scr : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hlit' : lit.toNat < 2 *
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat := by
    rw [hu.cone.nv_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by
        have := hu.cone.nv_le_maxV; have := (sweep_maxV_bounds hscr_ge).2.1; omega)]
    exact hlit
  rcases hu.khdr with ⟨avail', maxV', hkh'⟩
  rw [sweepUnits_carve_scr h vs] at hm
  c0_hcall hAddLive
  refine ⟨ConeModelSet F_cur vs.work_stk1 nv.toNat, h, avail', maxV', vs.scratch_buf, _,
    ⟨hkh', hlen_scr, hu.cone.inv, hlit', fun _ => hsem, fun hne => absurd hb hne⟩,
    by framecalc, fun scr' m' hpost hm' => ?_⟩
  exact hk (vs.set .scratch_buf scr') m' (unitsInv_addLive_upd hu hpost)
    (sweepUnits_set_scr_mem rfl rfl (by framecalc))

private theorem units_rearm_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv rbit gv : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hRearm : Γ.Has "kissat_sweep_rearm" sweepRearmSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ vs' m', UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit →
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs' ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := []) "kissat_sweep_rearm"
      (Arg.var hp, Arg.var gv, ()) k) m := by
  rw [ArrSet.carve sweepRearmArrs sweepRearmArrs_sub_sweepUnits sweepUnitsArrs_nodup
    sweepRearmArrs_nodup] at hm
  c0_hcall hRearm
  refine ⟨h, F_cur, vs, _, hu.bounds.dense, arrLensOk_subset sweepRearmArrs_sub_sweepUnits hu.lens,
    hu.core.witness.arena, hu.core.witness.watches, by framecalc, fun flags' m' hfl' hm' => ?_⟩
  obtain ⟨hm_m', _, _⟩ := arrSet_merge_call sweepRearmArrs_sub_sweepUnits sweepUnitsArrs_nodup
    sweepRearmArrs_nodup (rfl : h.CfgEq h) (R := R) (m := m') (by framecalc)
  exact hk _ m' (unitsInv_upd_meta (vs_sub := { vs with flags := flags' }) hu
    sweepRearmArrs_sub_sweepUnits
    (fun a ha => by
      have hm := sweepRearmArrs_sub_sweepUnits ha
      rcases (by simpa [sweepRearmArrs] using ha :
          a = .flags ∨ a = .watch_vec ∨ a = .arena ∨ a = .watch_stk) with
        rfl | rfl | rfl | rfl
      · change flags'.length = h.max_vars.toNat; exact hfl'
      · exact hu.lens .watch_vec hm
      · exact hu.lens .arena hm
      · exact hu.lens .watch_stk hm)
    (fun a ha => by
      rcases (by simpa [sweepRearmArrs] using ha :
          a = .flags ∨ a = .watch_vec ∨ a = .arena ∨ a = .watch_stk) with
        rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    hu.rbit_le) hm_m'

private abbrev swPreExitAst (J_pre : Cont [i32, i32, i64]) (hp : BitVec 64)
    (nv rbit_in il bflip : BitVec 32) (smask0 : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32, i64]]) (fun _Js => Blocks.cons
    (fun p => Expr.jump J_pre (Arg.var il, Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil)
    fun Js => swC32 .ugt (Arg.var bflip) (Arg.imm 0) fun p => Expr.jnz (Arg.var p.1)
      (swC32 .ult (Arg.var rbit_in) (Arg.imm 64) fun p => Expr.jnz (Arg.var p.1)
        (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_sweep_refine_signatures"
          (Arg.var hp, Arg.var nv, Arg.var rbit_in, ()) fun _ => swZ32 (Arg.var rbit_in)
          fun p => swShl64 (Arg.imm 1) (Arg.var p.1) fun p => swO64 (Arg.var smask0) (Arg.var p.1)
          fun p => swA32 (Arg.var rbit_in) (Arg.imm 1) fun p1 =>
          Expr.jump Js.1 (Arg.var p1.1, Arg.var p.1, ()))
        (Expr.jump Js.1 (Arg.var rbit_in, Arg.var smask0, ())))
      (Expr.jump Js.1 (Arg.var rbit_in, Arg.var smask0, ()))

private abbrev swPreStepAst (hp ws1 fl val sig : BitVec 64) (il bflip : BitVec 32)
    (smask0 : BitVec 64) (J_lp : Cont [i32, i32]) : Expr Val Cont [i64] :=
  swZ32 (Arg.var il) fun p1 => swM64 (Arg.var p1.1) (Arg.imm 4) fun p1 => swA64 (Arg.var ws1)
    (Arg.var p1.1) fun p1 => Expr.load i32 (Arg.var p1.1) fun ld => Expr.group (sig := [[i32]])
    (fun _Js_b => Blocks.cons (fun p_b => swA32 (Arg.var il) (Arg.imm 1) fun p1 => Expr.jump J_lp
      (Arg.var p1.1, Arg.var p_b.1, ())) Blocks.nil) fun Js_b => swZ32 (Arg.var ld) fun p1 =>
    swM64 (Arg.var p1.1) (Arg.imm 4) fun p1 => swA64 (Arg.var fl) (Arg.var p1.1) fun p1 =>
    Expr.load i32 (Arg.var p1.1) fun ld1 => swN32 (Arg.var ld1) (Arg.imm 1) fun p1 => swC32 .ne
    (Arg.var p1.1) (Arg.imm 0) fun p1 => Expr.jnz (Arg.var p1.1) (swShl32 (Arg.var ld) (Arg.imm 1)
      fun p1 => swZ32 (Arg.var p1.1) fun p1 => swA64 (Arg.var val) (Arg.var p1.1) fun p1 =>
      Expr.load i8 (Arg.var p1.1) fun ld2 => swTr8 (Arg.imm 0) fun p0 => swSx8 (Arg.var ld2)
      fun p1 => swSx8 (Arg.var p0.1) fun p0 => swC32 .eq (Arg.var p1.1) (Arg.var p0.1) fun p1 =>
      Expr.jnz (Arg.var p1.1) (swZ32 (Arg.var ld) fun p1 => swM64 (Arg.var p1.1) (Arg.imm 8)
        fun p1 => swA64 (Arg.var sig) (Arg.var p1.1) fun p1 => Expr.load i64 (Arg.var p1.1)
        fun ld3 => swN64 (Arg.var ld3) (Arg.var smask0) fun ps0 => Expr.group (sig := [[i32]])
        (fun _Js_s => Blocks.cons (fun ps => Expr.jump Js_b.1 (Arg.var ps.1, ())) Blocks.nil)
        fun Js_s => Expr.group (sig := [[]]) (fun _Js_or => Blocks.cons (fun _ => Expr.group
          (sig := [[i32]]) (fun _Js_wf => Blocks.cons (fun pwf => Expr.group (sig := [[i32]])
            (fun _Js_f => Blocks.cons (fun pf => Expr.jump Js_s.1 (Arg.var pf.1, ())) Blocks.nil)
            fun Js_f => swShl32 (Arg.var il) (Arg.imm 1) fun pl => swO32 (Arg.var pl.1)
            (Arg.var pwf.1) fun pl => swX32 (Arg.var pl.1) (Arg.imm 1) fun pl => Expr.call
              (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
              (Arg.var hp, Arg.var pl.1, ()) fun ok => Expr.jnz (Arg.var ok.1) (swA32
                (Arg.var bflip) (Arg.imm 1) fun pb => Expr.jump Js_f.1 (Arg.var pb.1, ()))
              (Expr.jump Js_f.1 (Arg.var bflip, ()))) Blocks.nil) fun Js_wf => swC64 .eq
            (Arg.var ps0.1) (Arg.imm 0) fun pc => Expr.jnz (Arg.var pc.1) (Expr.jump Js_wf.1
            (Arg.imm 0, ())) (Expr.jump Js_wf.1 (Arg.imm 1, ()))) Blocks.nil) fun Js_or => swC64
          .eq (Arg.var ps0.1) (Arg.imm 0) fun pc => Expr.jnz (Arg.var pc.1) (Expr.jump Js_or.1 ())
          (swC64 .eq (Arg.var ps0.1) (Arg.var smask0) fun pc => Expr.jnz (Arg.var pc.1)
            (Expr.jump Js_or.1 ()) (Expr.jump Js_s.1 (Arg.var bflip, ()))))
        (Expr.jump Js_b.1 (Arg.var bflip, ()))) (Expr.jump Js_b.1 (Arg.var bflip, ()))

private abbrev swPreAst (J_pre : Cont [i32, i32, i64]) (hp k_ptr tlim : BitVec 64)
    (nv rbit_in i_in : BitVec 32) (smask0 : BitVec 64) (ws1 fl val sig : BitVec 64) :
    Expr Val Cont [i64] :=
  swZ32 (Arg.imm 18) fun p => swM64 (Arg.var p.1) (Arg.imm 4) fun p => swA64 (Arg.var k_ptr)
    (Arg.var p.1) fun p => Expr.load i32 (Arg.var p.1) fun ld => swC32 .eq (Arg.var ld)
    (Arg.imm 10) fun p => Expr.jnz (Arg.var p.1) (swZ32 (Arg.imm 11) fun p => swM64 (Arg.var p.1)
      (Arg.imm 4) fun p => swA64 (Arg.var k_ptr) (Arg.var p.1) fun p => Expr.load i32 (Arg.var p.1)
      fun ld => swZ32 (Arg.var ld) fun p => swC64 .ult (Arg.var p.1) (Arg.var tlim) fun p =>
      Expr.jnz (Arg.var p.1) (swA64 (Arg.var hp) (Arg.imm 168) fun p => Expr.load i64 (Arg.var p.1)
        fun ld => swC64 .ugt (Arg.var ld) (Arg.imm 0) fun p => Expr.jnz (Arg.var p.1) (Expr.group
          (sig := [[i32, i32]]) (fun Js => Blocks.cons (fun p => Expr.group (sig := [[]])
            (fun _Js_ex => Blocks.cons (fun _ => swPreExitAst J_pre hp nv rbit_in p.1 p.2.1 smask0)
              Blocks.nil) fun Js_ex => swC32 .ult (Arg.var p.1) (Arg.var nv) fun p1 => Expr.jnz
            (Arg.var p1.1) (swZ32 (Arg.imm 11) fun p1 => swM64 (Arg.var p1.1) (Arg.imm 4) fun p1 =>
            swA64 (Arg.var k_ptr) (Arg.var p1.1) fun p1 => Expr.load i32 (Arg.var p1.1) fun ld =>
            swZ32 (Arg.var ld) fun p1 => swC64 .ult (Arg.var p1.1) (Arg.var tlim) fun p1 =>
            Expr.jnz (Arg.var p1.1) (swPreStepAst hp ws1 fl val sig p.1 p.2.1 smask0 Js.1)
              (Expr.jump Js_ex.1 ())) (Expr.jump Js_ex.1 ())) Blocks.nil) fun Js => Expr.jump Js.1
          (Arg.imm 0, Arg.imm 0, ())) (Expr.jump J_pre (Arg.var i_in, Arg.var rbit_in,
          Arg.var smask0, ()))) (Expr.jump J_pre (Arg.var i_in, Arg.var rbit_in, Arg.var smask0,
        ()))) (Expr.jump J_pre (Arg.var i_in, Arg.var rbit_in, Arg.var smask0, ()))

private theorem units_prepass_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {hp k_ptr tlim smask0 : BitVec 64}
    {nv rbit_in i_in : BitVec 32} {vs₀ vs_z : ArrVals} {R : Mem 64 → Prop} {m_sm : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralSpec)
    (hSig : Γ.Has "kissat_sweep_refine_signatures" sweepRefineSigSpec)
    (huz : UnitsStateInv F0 F_cur h hp nv vs₀ h vs_z rbit_in)
    (hk_ptr : k_ptr = h.scratch_buf +
      BitVec.setWidth 64 (1280#32 + (kittenLayoutOfCap h.scratch_cap.toNat).mv32 <<< 1) * 4#64)
    (hmz : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs_z ⋆ R) m_sm)
    (J_pre : Cont [i32, i32, i64])
    (hJ_pre : ∀ (_ip rbit_p : BitVec 32) (smask_p : BitVec 64) (vs_p : ArrVals) (mp : Mem 64),
      UnitsStateInv F0 F_cur h hp nv vs₀ h vs_p rbit_p →
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs_p ⋆ R) mp →
      J_pre (_ip, rbit_p, smask_p, ()) mp) :
    wp Γ Q X (swPreAst J_pre hp k_ptr tlim nv rbit_in i_in smask0
      h.work_stk1 h.flags h.values h.sim_sig) m_sm := by
  subst hk_ptr
  have hscr_ge := huz.cone.scr_ge; have hscr_lt := huz.bounds.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hmv_bds := sweep_maxV_bounds hscr_ge
  have hmaxv_hi : (kittenLayoutOfCap h.scratch_cap.toNat).maxV ≤ 8192 := hmv_bds.2.1
  have hnv_8192 : nv.toNat ≤ 8192 := Nat.le_trans huz.cone.nv_le_maxV hmv_bds.2.1
  have hmv32_toNat : (kittenLayoutOfCap h.scratch_cap.toNat).mv32.toNat =
      (kittenLayoutOfCap h.scratch_cap.toNat).maxV := Proofs.Kitten.kittenLayout_mv32_toNat hL_valid
  have hlen_z : vs_z.scratch_buf.length = h.scratch_cap.toNat := huz.lens .scratch_buf (by decide)
  have hk_scr_z := (units_k6_scr_le h vs_z.scratch_buf.length nv.toNat hscr_ge hscr_lt hlen_z).1
  rw [sweepUnits_carve_scr h vs_z] at hmz
  sym =>
    fsteps_nogrp
    · ftactic =>
        let PreLpSt := BitVec 32 × BitVec 32 × ArrVals
        let PreLpInv : PreLpSt → Mem 64 → Prop := fun (il, _, vs_l) ml =>
          il.toNat ≤ nv.toNat ∧ UnitsStateInv F0 F_cur h hp nv vs₀ h vs_l rbit_in ∧
          (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs_l ⋆ R) ml
        refine wp_while_state (ts := [i32, i32]) (fun st : PreLpSt => (st.1, st.2.1, ()))
          (fun st => nv.toNat - st.1.toNat) PreLpInv ?_ ?_
        · intro _ hLp2
          sym => (fsteps_nogrp; ftactic =>
            rw [← sweepUnits_carve_scr h vs_z] at hmz
            exact hLp2 (0#32, 0#32, vs_z) _ ⟨Nat.zero_le _, huz, hmz⟩)
        · rintro J_lp ⟨il, bflip, vs_l⟩ ml ⟨hil_le, hu_l, hml⟩ hLp2
          rw [Blocks.get_here]; dsimp only
          have ⟨hlen_l_scr, hlen_ws1, hlen_fl, hlen_val, hlen_sig⟩ := units_lens5 hu_l.lens
          have hk_scr_l :=
            (units_k6_scr_le h vs_l.scratch_buf.length nv.toNat hscr_ge hscr_lt hlen_l_scr).1
          have hcv_le := hu_l.bounds.dense.cur_vars_le; have hnv_cv := hu_l.cone.nv_le_cv
          rw [sweepUnits_carve_read5 h vs_l] at hml
          refine wp_join0 (fun m' => m' = ml) ?_ ?_
          · intro _J_br m_br hm_br; subst hm_br
            have hm_exit : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs_l ⋆ R) m_br := by
              rw [sweepUnits_carve_read5 h vs_l]; framecalc
            let ExitSt := BitVec 32 × BitVec 64 × ArrVals
            let ExitInv : ExitSt → Mem 64 → Prop := fun (r', _, vs') m' =>
              UnitsStateInv F0 F_cur h hp nv vs₀ h vs' r' ∧
              (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs' ⋆ R) m'
            refine wp_join_state (ts := [i32, i64]) (fun st : ExitSt => (st.1, st.2.1, ()))
              ExitInv ?_ ?_
            · intro _J_ex ⟨r', s', vs'⟩ m' ⟨hu', hm'⟩; rw [Blocks.get_here]; dsimp only
              sym => (fsteps_nogrp; ftactic => exact hJ_pre il r' s' vs' m' hu' hm')
            · intro _J_ex hJ_ex
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hr_lt : rbit_in.toNat < 64 := by assumption
                    exact units_refine_sig_wp hSig hu_l hr_lt hm_exit _
                      fun vs_l' m' hu_l' hm' => by
                      sym => (fsteps_nogrp; ftactic =>
                        exact hJ_ex (rbit_in + 1#32, _, vs_l') m' ⟨hu_l', hm'⟩)
                · ftactic => exact hJ_ex (rbit_in, smask0, vs_l) m_br ⟨hu_l, hm_exit⟩
                · ftactic => exact hJ_ex (rbit_in, smask0, vs_l) m_br ⟨hu_l, hm_exit⟩
          · intro _J_br _hJ_br
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hil_lt : il.toNat < nv.toNat := by assumption
                  let BodySt := BitVec 32 × ArrVals
                  let BodyInv : BodySt → Mem 64 → Prop := fun (_b, vs_b) mb =>
                    UnitsStateInv F0 F_cur h hp nv vs₀ h vs_b rbit_in ∧
                    (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs_b ⋆ R) mb
                  refine wp_join_state1 (t := i32) (fun st : BodySt => st.1) BodyInv ?_ ?_
                  · intro _J_b ⟨bflip', vs_b⟩ mb ⟨hu_b, hmb⟩; rw [Blocks.get_here]; dsimp only
                    have hi1_eq : (il + 1#32).toNat = il.toNat + 1 := by
                      have := il.isLt
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    sym => (fsteps_nogrp; ftactic =>
                      exact hLp2 (il + 1#32, bflip', vs_b) mb (by
                        dsimp only; rw [hi1_eq]
                        exact Nat.sub_lt_sub_left hil_lt (Nat.lt_succ_self _))
                        ⟨by rw [hi1_eq]; exact hil_lt, hu_b, hmb⟩)
                  · intro _J_b hJ_b
                    have hml' : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs_l ⋆ R) ml := by
                      rw [sweepUnits_carve_read5 h vs_l]; framecalc
                    sym => (fsteps_nogrp; ftactic =>
                      have hil_ws1 : il.toNat < vs_l.work_stk1.length := by omega
                      have hgv_lt : vs_l.work_stk1[il.toNat].toNat < h.max_vars.toNat := by
                        have h1 := hu_l.cone.cone_lt il.toNat hil_lt
                        rw [List.getElem?_eq_getElem hil_ws1, Option.getD_some] at h1; omega
                      have hgv_lt2 :
                          2 * vs_l.work_stk1[il.toNat].toNat < 2 * h.max_vars.toNat := by omega
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine wp_join_state1 (t := i32) (fun st : BodySt => st.1) BodyInv ?_ ?_
                            · intro _J_s ⟨bs, vs_s⟩ ms ⟨hu_s, hms⟩; rw [Blocks.get_here]; dsimp only
                              sym => (fsteps_nogrp; ftactic => exact hJ_b (bs, vs_s) ms ⟨hu_s, hms⟩)
                            · intro _J_s hJ_s
                              refine wp_join0 (fun m' => m' = ml) ?_ ?_
                              · intro _J_or m_or hm_or; subst hm_or
                                refine wp_join_state1 (t := i32) (α := BitVec 32) (fun wf => wf)
                                  (fun wf m' => m' = m_or ∧ (wf = 0#32 ∨ wf = 1#32)) ?_ ?_
                                · intro _J_wf wf m_wf ⟨hm_wf, hwf_bd⟩
                                  rw [Blocks.get_here]; dsimp only; subst hm_wf
                                  have harg_lt := units_lit_xor1_lt il wf nv hil_lt hnv_8192 hwf_bd
                                  refine wp_join_state1 (t := i32) (fun st : BodySt => st.1)
                                    BodyInv ?_ ?_
                                  · intro _J_f ⟨bf, vs_f⟩ mf ⟨hu_f, hmf⟩
                                    rw [Blocks.get_here]; dsimp only
                                    sym => (fsteps_nogrp; ftactic =>
                                      exact hJ_s (bf, vs_f) mf ⟨hu_f, hmf⟩)
                                  · intro _J_f hJ_f
                                    sym => (fsteps_nogrp; ftactic =>
                                      refine units_flip_wp hFlip hu_l ?_ hml' _
                                        (fun ok vs_l' m' hu_l' hm' => by
                                          cases ok
                                          · sym => (fsteps_nogrp; ftactic =>
                                              exact hJ_f (bflip, vs_l') m' ⟨hu_l', hm'⟩)
                                          · sym => (fsteps_nogrp; ftactic =>
                                              exact hJ_f (bflip + 1#32, vs_l') m' ⟨hu_l', hm'⟩))
                                      <;> exact harg_lt)
                                · intro _J_wf _hJ_wf
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact ⟨rfl, Or.inl rfl⟩
                                    · ftactic => exact ⟨rfl, Or.inr rfl⟩
                              · intro _J_or _hJ_or
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rfl
                                  · ftactic => rfl
                                  · ftactic => exact hJ_s (bflip, vs_l) ml ⟨hu_l, hml'⟩
                        · ftactic => exact hJ_b (bflip, vs_l) ml ⟨hu_l, hml'⟩
                        · ftactic => exact hJ_b (bflip, vs_l) ml ⟨hu_l, hml'⟩)
              · ftactic => rfl
              · ftactic => rfl
    · ftactic => rw [← sweepUnits_carve_scr h vs_z] at hmz
                 exact hJ_pre i_in rbit_in smask0 vs_z m_sm huz hmz
    · ftactic => rw [← sweepUnits_carve_scr h vs_z] at hmz
                 exact hJ_pre i_in rbit_in smask0 vs_z m_sm huz hmz
    · ftactic => rw [← sweepUnits_carve_scr h vs_z] at hmz
                 exact hJ_pre i_in rbit_in smask0 vs_z m_sm huz hmz

private theorem units_k6_base_toNat (L : KittenLayout) (hL : L.Valid) (hmax : L.maxV ≤ 8192) :
    (BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1)).toNat = L.k6Base ∧
    (1280#32 + L.mv32 <<< 1 : BitVec 32).toNat = L.k6Base := by
  have hmv := Proofs.Kitten.kittenLayout_mv32_toNat hL
  have hsh : (L.mv32 <<< 1 : BitVec 32).toNat = 2 * L.maxV := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, hmv, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have h32 : (1280#32 + L.mv32 <<< 1 : BitVec 32).toNat = L.k6Base := by
    unfold KittenLayout.k6Base
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsh, Nat.mod_eq_of_lt (by omega)]
  have hlt_kb : L.k6Base < 2 ^ 64 := by unfold KittenLayout.k6Base; omega
  exact ⟨by rw [BitVec.toNat_setWidth, h32, Nat.mod_eq_of_lt hlt_kb], h32⟩

private theorem units_pm_base_toNat (L : KittenLayout) (hL : L.Valid) (hmax : L.maxV ≤ 8192) :
    (BitVec.setWidth 64 (1280#32 + L.mv32)).toNat = L.phtMerged ∧
    (1280#32 + L.mv32 : BitVec 32).toNat = L.phtMerged := by
  have hmv := Proofs.Kitten.kittenLayout_mv32_toNat hL
  have h32 : (1280#32 + L.mv32 : BitVec 32).toNat = L.phtMerged := by
    unfold KittenLayout.phtMerged
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hmv, Nat.mod_eq_of_lt (by omega)]
  have hlt_pm : L.phtMerged < 2 ^ 64 := by unfold KittenLayout.phtMerged; omega
  exact ⟨by rw [BitVec.toNat_setWidth, h32, Nat.mod_eq_of_lt hlt_pm], h32⟩

private abbrev swMainSolveAst (J_nxt : Cont [i32, i64])
    (hp pm_ptr k_ptr assump_ptr tlim : BitVec 64) (nv rm : BitVec 32)
    (sm : BitVec 64) (im wf tl gv : BitVec 32) : Expr Val Cont [i64] :=
  swZ32 (Arg.imm 11) fun p => swM64 (Arg.var p.1) (Arg.imm 4) fun p =>
  swA64 (Arg.var k_ptr) (Arg.var p.1) fun p => Expr.load i32 (Arg.var p.1) fun ld =>
  swZ32 (Arg.var ld) fun p => swS64 (Arg.var tlim) (Arg.var p.1) fun prem =>
  swZ32 (Arg.imm 15) fun p => swM64 (Arg.var p.1) (Arg.imm 4) fun p =>
  swA64 (Arg.var k_ptr) (Arg.var p.1) fun p => Expr.store (t := i32) (Arg.imm 1) (Arg.var p.1)
    (swL (OpCode.sext 32 64) (Arg.imm 0, ()) fun p => swM64 (Arg.var p.1) (Arg.imm 4) fun p =>
    swA64 (Arg.var assump_ptr) (Arg.var p.1) fun p =>
    Expr.store (t := i32) (Arg.var tl) (Arg.var p.1) (Expr.call (as := [i64, i32, i64])
      (bs := [i64]) "kissat_sweep_solve" (Arg.var hp, Arg.var nv, Arg.var prem.1, ()) fun d =>
      Expr.group (sig := [[i32, i64]]) (fun _Js5 => Blocks.cons
        (fun p5 => Expr.jump J_nxt (Arg.var p5.1, Arg.var p5.2.1, ())) Blocks.nil)
        fun Js5 => swC64 .eq (Arg.var d.1) (Arg.imm 20) fun pd => Expr.jnz (Arg.var pd.1)
          (swShl32 (Arg.var gv) (Arg.imm 1) fun pg => swS32 (Arg.imm 1) (Arg.var wf) fun pw =>
          swO32 (Arg.var pg.1) (Arg.var pw.1) fun pgl =>
          Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
            (Arg.var hp, Arg.var pgl.1, ()) fun ok => Expr.jnz (Arg.var ok.1)
            (swZ32 (Arg.var im) fun p => swM64 (Arg.var p.1) (Arg.imm 4) fun p =>
            swA64 (Arg.var pm_ptr) (Arg.var p.1) fun p => Expr.store (t := i32) (Arg.imm 1)
              (Arg.var p.1) (swX32 (Arg.var tl) (Arg.imm 1) fun ptl1 =>
              Expr.call (as := [i64, i32, i32]) (bs := []) "kitten_add_live_clause"
                (Arg.var hp, Arg.var ptl1.1, Arg.imm 4294967295, ()) fun _ =>
              swZ32 (Arg.imm 6) fun p => swM64 (Arg.var p.1) (Arg.imm 4) fun p =>
              swA64 (Arg.var k_ptr) (Arg.var p.1) fun p => Expr.load i32 (Arg.var p.1) fun ldi =>
              swC32 .ne (Arg.var ldi) (Arg.imm 0) fun pi => Expr.jnz (Arg.var pi.1)
                (swA64 (Arg.var hp) (Arg.imm 1024) fun p => Expr.store (t := i64) (Arg.imm 1)
                  (Arg.var p.1) (Expr.ret (Arg.imm 18446744073709551615, ())))
                (Expr.call (as := [i64, i32]) (bs := []) "kissat_sweep_rearm"
                  (Arg.var hp, Arg.var gv, ()) fun _ =>
                swA64 (Arg.var hp) (Arg.imm 1080) fun p => Expr.load i64 (Arg.var p.1) fun ldc =>
                swA64 (Arg.var ldc) (Arg.imm 1) fun pc => swA64 (Arg.var hp) (Arg.imm 1080) fun p =>
                Expr.store (t := i64) (Arg.var pc.1) (Arg.var p.1)
                  (Expr.jump Js5.1 (Arg.var rm, Arg.var sm, ())))))
            (Expr.ret (Arg.imm 18446744073709551615, ())))
          (Expr.group (sig := [[i32, i64]]) (fun _Jd10 => Blocks.cons
            (fun pd1 => Expr.jump Js5.1 (Arg.var pd1.1, Arg.var pd1.2.1, ())) Blocks.nil)
            fun Jd10 => swC64 .eq (Arg.var d.1) (Arg.imm 10) fun pd10 => Expr.jnz (Arg.var pd10.1)
              (swC32 .ult (Arg.var rm) (Arg.imm 64) fun pr => Expr.jnz (Arg.var pr.1)
                (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_sweep_refine_signatures"
                  (Arg.var hp, Arg.var nv, Arg.var rm, ()) fun _ =>
                swZ32 (Arg.var rm) fun p => swShl64 (Arg.imm 1) (Arg.var p.1) fun p =>
                swO64 (Arg.var sm) (Arg.var p.1) fun psm => swA32 (Arg.var rm) (Arg.imm 1)
                  fun pr1 => Expr.jump Jd10.1 (Arg.var pr1.1, Arg.var psm.1, ()))
                (Expr.jump Jd10.1 (Arg.var rm, Arg.var sm, ())))
              (Expr.jump Jd10.1 (Arg.var rm, Arg.var sm, ())))))

private theorem units_main_solve_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp pm_ptr : BitVec 64}
    {k_ptr assump_ptr tlim sm : BitVec 64} {nv rm im wf gv : BitVec 32} {vs₀ vs : ArrVals}
    {R : Mem 64 → Prop} {mm : Mem 64}
    (hSig : Γ.Has "kissat_sweep_refine_signatures" sweepRefineSigSpec)
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hAddLive : Γ.Has "kitten_add_live_clause" kittenAddLiveClauseSpec)
    (hRearm : Γ.Has "kissat_sweep_rearm" sweepRearmSpec) (hQ : UnitsPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hum : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs rm) (him : im.toNat < nv.toNat)
    (hwf : wf = 0#32 ∨ wf = 1#32) (hgv : vs.work_stk1[im.toNat]? = some gv)
    (hpm_ptr : pm_ptr = h.scratch_buf +
      BitVec.setWidth 64 (1280#32 + (kittenLayoutOfCap h.scratch_cap.toNat).mv32) * 4#64)
    (hk_ptr : k_ptr = h.scratch_buf +
      BitVec.setWidth 64 (1280#32 + (kittenLayoutOfCap h.scratch_cap.toNat).mv32 <<< 1) * 4#64)
    (hass_ptr : assump_ptr = k_ptr + BitVec.setWidth 64
      (32#32 + 9#32 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
        vs.scratch_buf).max_v) * 4#64)
    (hmm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) mm)
    (J_nxt : Cont [i32, i64])
    (hJ_nxt : ∀ (rn : BitVec 32) (sn : BitVec 64) (vs' : ArrVals) (h' : FullHdr) (m' : Mem 64),
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' rn →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' → J_nxt (rn, sn, ()) m') :
    wp Γ Q X (swMainSolveAst J_nxt hp pm_ptr k_ptr assump_ptr tlim nv rm sm
      im wf ((im <<< 1#32) ||| wf) gv) mm := by
  subst hpm_ptr hk_ptr hass_ptr
  have hscr_ge := hum.cone.scr_ge; have hscr_lt := hum.bounds.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hmv_bds := sweep_maxV_bounds hscr_ge
  have hmaxv_hi : (kittenLayoutOfCap h.scratch_cap.toNat).maxV ≤ 8192 := hmv_bds.2.1
  have hnv_8192 : nv.toNat ≤ 8192 := Nat.le_trans hum.cone.nv_le_maxV hmv_bds.2.1
  have hmv32_toNat := Proofs.Kitten.kittenLayout_mv32_toNat hL_valid
  have hlen_m := hum.lens .scratch_buf (by decide)
  change (kittenLayoutOfCap h.scratch_cap.toNat).mv32.toNat =
    (kittenLayoutOfCap h.scratch_cap.toNat).maxV at hmv32_toNat
  change vs.scratch_buf.length = h.scratch_cap.toNat at hlen_m
  have hwf_lt2 : wf.toNat < 2 :=
    hwf.elim (fun h => by subst h; decide) (fun h => by subst h; decide)
  let tl : BitVec 32 := (im <<< 1#32) ||| wf
  have htl_nat : tl.toNat = 2 * im.toNat + wf.toNat := bv32_shl1_or_bit im wf (by omega) hwf_lt2
  have htl_lt : tl.toNat < 2 * nv.toNat := by rw [htl_nat]; omega
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks := kittenStateOfScratch L vs.scratch_buf; let E := kittenSubOf L ks.max_v.toNat
  have hk_rd := sweep_scr_k6_read hL_valid (hlen_m.trans hL_scr.symm) hum.cone.inv
  have hE_eff : E.effV = ks.max_v.toNat := Proofs.Kitten.kittenSubOf_effV hum.cone.inv.heff
  have hE_min : 256 ≤ E.effV := (Proofs.Kitten.kittenSubOf_valid hL_valid ks.max_v.toNat).2.1
  have hE_lt : E.effV ≤ L.maxV := hE_eff ▸ hum.cone.inv.heff.2.1
  have hkmv_toNat : ks.max_v.toNat = E.effV := hE_eff.symm; have hL_ge := units_scrLen_ge L
  have hk_scr : L.k6Base + 32 ≤ vs.scratch_buf.length :=
    (units_k6_scr_le h vs.scratch_buf.length nv.toNat hscr_ge hscr_lt hlen_m).1
  have hoa_scr : L.k6Base + E.oAssump < vs.scratch_buf.length := by
    have hff := (Proofs.Kitten.kittenSubOf_cap L ks.max_v.toNat) ▸
      Proofs.Kitten.kittenSub_effFixed_lt_k6Fixed
        (Proofs.Kitten.kittenSubOf_valid hL_valid ks.max_v.toNat)
    have hoa_ef : E.oAssump < E.effFixed := by simp [KittenSub.effFixed, KittenSub.oAssump]; omega
    have h1 : L.scrLen = vs.scratch_buf.length := hL_scr.trans hlen_m.symm
    have h2 := hL_ge.1; change E.effFixed < L.k6Fixed at hff; omega
  have hks_hi : ks.max_v.toNat ≤ 8192 := by rw [hkmv_toNat]; exact Nat.le_trans hE_lt hmaxv_hi
  have hadd : (32#32 + 9#32 * ks.max_v : BitVec 32).toNat = 32 + 9 * ks.max_v.toNat := by
    have h9 : (9#32 * ks.max_v : BitVec 32).toNat = 9 * ks.max_v.toNat := by
      rw [BitVec.toNat_mul, show (9#32 : BitVec 32).toNat = 9 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 from rfl, h9,
      Nat.mod_eq_of_lt (by omega)]
  have hoa_idx32 : (32#32 + 9#32 * ks.max_v : BitVec 32).toNat = E.oAssump := by
    simp only [E, KittenSub.oAssump]; rw [hadd, hE_eff]
  have hoa_idx : (BitVec.setWidth 64 (32#32 + 9#32 * ks.max_v)).toNat = E.oAssump := by
    rw [BitVec.toNat_setWidth, hoa_idx32,
      Nat.mod_eq_of_lt (by unfold KittenSub.oAssump at *; omega)]
  have ⟨hk64, hk32⟩ := units_k6_base_toNat L hL_valid hmaxv_hi
  have ⟨hpm64, hpm32⟩ := units_pm_base_toNat L hL_valid hmaxv_hi
  have hprep := sweep_prep_solve1 hscr_ge hscr_lt hlen_m hum.cone.inv hum.cone.nv_eq hum.hwm htl_lt
  rw [sweepUnits_carve_scr h vs] at hmm
  sym =>
    fsteps_nogrp
    ftactic =>
      let scr2 := (vs.scratch_buf.set (L.k6Base + 15) 1#32).set (L.k6Base + E.oAssump) tl
      have hmv2 : (kittenStateOfScratch L scr2).max_v = ks.max_v := by
        have hk21 := hk_rd.2.2.2.2.1
        have hscr2_rd := sweep_scr_k6_read hL_valid (hprep.1.trans hL_scr.symm) hprep.2.1
        have h21_eq : scr2[L.k6Base + 21]? = vs.scratch_buf[L.k6Base + 21]? := by
          have hne_a : L.k6Base + E.oAssump ≠ L.k6Base + 21 := by unfold KittenSub.oAssump; omega
          dsimp only [scr2]; rw [List.getElem?_set_ne hne_a, List.getElem?_set_ne (by omega)]
        rw [← hscr2_rd.2.2.2.2.1, h21_eq, hk21]
      have hu2 : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .scratch_buf scr2) rm :=
        unitsInv_scr_upd hum rfl (SweepDenseFrame.refl hum.core.cur_level_zero) rfl rfl
          rfl (Nat.le_refl _) hum.bounds hum.khdr hum.core.witness.inconsistent_sound hprep.1
          hprep.2.1 (by change (kittenStateOfScratch L scr2).nv = _; rw [hprep.2.2.1]; simp)
          hmv2 hprep.2.2.2.2
      refine units_solve_wp (R := R) hSolve hu2 htl_lt
        ⟨hprep.2.1, hprep.2.2.1, hprep.2.2.2.1, hprep.2.2.2.2⟩ ?_ _
        fun d fuel' scr3 m3 hu3 hd h20 hm3 => ?_
      · have hpk_eq :
            (vs.scratch_buf.set ((1280#32 + L.mv32 <<< 1).toNat + 15) 1#32).set
              ((32#32 + 9#32 * ks.max_v).toNat + (1280#32 + L.mv32 <<< 1).toNat) tl = scr2 := by
          rw [Nat.add_comm (32#32 + 9#32 * ks.max_v).toNat _, hk32, hoa_idx32]
        refine sweepUnits_set_scr_mem (h := h) (h' := h) rfl rfl ?_
        rw [← hpk_eq]; clear hmm; framecalc
      have hnv_ws : (vs.set .scratch_buf scr2).work_stk1 = vs.work_stk1 := rfl
      let JsSt := BitVec 32 × BitVec 64 × ArrVals × FullHdr
      let JsInv : JsSt → Mem 64 → Prop := fun (rn, _sn, vsn, hn) mn =>
        UnitsStateInv F0 F_cur h₀ hp nv vs₀ hn vsn rn ∧
        (Eq (hn.At hp) ⋆ ArrSet hn sweepUnitsArrs vsn ⋆ R) mn
      refine wp_join_state (ts := [i32, i64]) (fun st : JsSt => (st.1, st.2.1, ())) JsInv
        (fun _ st mn ⟨hun, hmn⟩ => by
          rw [Blocks.get_here]; exact hJ_nxt st.1 st.2.1 st.2.2.1 st.2.2.2 mn hun hmn)
        fun Js5 hJs5 => ?_
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt_gv : gv.toNat < h.cur_vars.toNat := by
              have h1 := hum.cone.cone_lt im.toNat him; rw [hgv, Option.getD_some] at h1; exact h1
            have hsub_eq : (1#32 - wf : BitVec 32).toNat = 1 - wf.toNat := by
              rcases hwf with rfl | rfl <;> decide
            have hgl_nat : (((gv <<< 1#32) ||| (1#32 - wf)) : BitVec 32).toNat =
                2 * gv.toNat + (1 - wf.toNat) := by
              have hcv_lt : h.cur_vars.toNat < 2 ^ 30 := by
                have := hum.bounds.dense.cur_vars_le; have := hum.bounds.dense.max_vars_lt
                unfold dimacsBound at *; omega
              rw [bv32_shl1_or_bit gv (1#32 - wf) (by omega) (by rw [hsub_eq]; omega), hsub_eq]
            have hgl_lt : (((gv <<< 1#32) ||| (1#32 - wf)) : BitVec 32).toNat <
                2 * (h.set_fuel fuel').cur_vars.toNat := by
              rw [hgl_nat]; change _ < 2 * h.cur_vars.toNat; omega
            have htl1 : (tl ^^^ 1#32).toNat = 2 * im.toNat + (1 - wf.toNat) := by
              rw [bv32_lit_xor1, htl_nat, nat_xor1_lit2 im.toNat wf.toNat hwf_lt2]
            have htl1_nat : tl.toNat ^^^ 1 = 2 * im.toNat + (1 - wf.toNat) := by
              rw [htl_nat, nat_xor1_lit2 im.toNat wf.toNat hwf_lt2]
            have hent_both := h20 (by assumption)
            rw [hnv_ws, htl1, htl1_nat,
              show (2 * im.toNat + (1 - wf.toNat)) / 2 = im.toNat by omega,
              show (2 * im.toNat + (1 - wf.toNat)) % 2 = 1 - wf.toNat by omega,
              hgv, Option.getD_some] at hent_both
            refine units_assign_unit_wp hUnit hu3 hgl_lt (by rw [hgl_nat]; exact hent_both.2) hm3 _
              fun ok h4 vs4 m4 hu4 hok_f hm4 => ?_
            cases ok
            · sym => (fsteps_nogrp; ftactic =>
                exact units_ret_from_inv Q hQ hu4 0xFFFFFFFFFFFFFFFF#64
                  (fun _ => hok_f rfl) (fun hne => absurd rfl hne) hm4)
            · have hsc4 : h4.scratch_cap = h.scratch_cap :=
                congrArg FullHdrCfg.scratch_cap (hum.fr.hdr.cfg.symm.trans hu4.fr.hdr.cfg)
              have hlen4 := hu4.lens .scratch_buf (by decide)
              change vs4.scratch_buf.length = h4.scratch_cap.toNat at hlen4
              have hnv_L : nv.toNat ≤ L.maxV := hum.cone.nv_le_maxV
              have hpm_bd_nat : L.phtMerged + im.toNat < L.k6Base := by have := hL_ge.2; omega
              have hk_lt_scr : L.k6Base ≤ vs4.scratch_buf.length := by
                have h_le := (units_k6_scr_le h vs4.scratch_buf.length nv.toNat
                  hscr_ge hscr_lt (hsc4 ▸ hlen4)).1
                dsimp only [L] at h_le ⊢; unfold KittenLayout.k6Base; omega
              have hpm_bd4 : (BitVec.setWidth 64 (1280#32 + L.mv32)).toNat + im.toNat <
                  vs4.scratch_buf.length := by rw [hpm64]; omega
              have hsb4 : h4.scratch_buf = h.scratch_buf :=
                congrArg FullHdrCfg.scratch_buf (hum.fr.hdr.cfg.symm.trans hu4.fr.hdr.cfg)
              rw [sweepUnits_carve_scr h4 vs4, hsb4] at hm4
              sym => (fsteps_nogrp; ftactic =>
                have hu4_pm := unitsInv_set_scr_prefix hu4 (idx := L.phtMerged + im.toNat)
                  (v := 1#32) (by rw [hsc4]; exact hpm_bd_nat)
                let vs4' :=
                  vs4.set .scratch_buf (vs4.scratch_buf.set (L.phtMerged + im.toNat) 1#32)
                have htl1_lt : (tl ^^^ 1#32).toNat < 2 * nv.toNat := by rw [htl1]; omega
                have hsem4 : kittenSemEntails (ConeModelSet F_cur vs4'.work_stk1 nv.toNat)
                    [(tl ^^^ 1#32).toNat] := by
                  have hws4 : vs4'.work_stk1 = vs.work_stk1 := by
                    change vs4.work_stk1 = vs.work_stk1; exact hu4.ws1.trans hum.ws1.symm
                  rw [hws4, htl1]; exact hent_both.1
                refine units_add_live_wp (R := R) hAddLive hu4_pm htl1_lt
                  (by decide : (Arg.imm (t := i32) 4294967295).val = 0xFFFFFFFF#32)
                  hsem4 ?_ _ fun vs5 m5 hu5 hm5 => ?_
                · refine sweepUnits_set_scr_mem (h := h4) (h' := h4) rfl rfl ?_
                  rw [← hpm32, hsb4]; clear hm4; framecalc
                have hsc5 : h4.scratch_cap = h.scratch_cap := hsc4
                have hlen5 := hu5.lens .scratch_buf (by decide)
                change vs5.scratch_buf.length = h4.scratch_cap.toNat at hlen5
                have hk_scr5 : (BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1)).toNat + 32 ≤
                    vs5.scratch_buf.length := by
                  have := (units_k6_scr_le h vs5.scratch_buf.length nv.toNat
                    hscr_ge hscr_lt (hsc5 ▸ hlen5)).1
                  rw [hk64]; exact this
                have hk5_rd := sweep_scr_k6_read (hsc5 ▸ hL_valid)
                  (hlen5.trans (hsc5 ▸ hL_scr).symm) hu5.cone.inv
                rw [sweepUnits_carve_scr h4 vs5, hsb4] at hm5
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hinc5 : (kittenStateOfScratch (kittenLayoutOfCap h4.scratch_cap.toNat)
                          vs5.scratch_buf).incons ≠ 0#32 := by
                        have hidx32 : (1280#32 + L.mv32 <<< 1).toNat =
                            (1280 + (L.mv32 <<< 1).toNat) % 2 ^ 32 := by
                          rw [BitVec.toNat_add]; rfl
                        have hbd6_nat : (1280 + (L.mv32 <<< 1).toNat) % 2 ^ 32 + 6 <
                            vs5.scratch_buf.length := by
                          rw [← hidx32, hk32]; dsimp only [L]; rw [← hsc5]
                          exact hk5_rd.1 6 (by decide)
                        have hne_opt : vs5.scratch_buf[L.k6Base + 6]? ≠ some 0#32 := by
                          rw [← hk32, hidx32, List.getElem?_eq_getElem hbd6_nat]
                          exact fun h0 => hc (Option.some.inj h0)
                        rw [← hk5_rd.2.1, List.getElem?_eq_getElem (hk5_rd.1 6 (by decide)),
                          Option.getD_some]
                        intro h0; exact hne_opt (by
                          dsimp only [L]
                          rw [← hsc5, List.getElem?_eq_getElem (hk5_rd.1 6 (by decide)), h0])
                      obtain ⟨hf0_uns, hu5_inc⟩ := unitsInv_set_incons_unsat hu5 hinc5
                      refine units_ret_from_inv Q hQ hu5_inc 0xFFFFFFFFFFFFFFFF#64
                        (fun _ => hf0_uns) (fun hne => absurd rfl hne) ?_
                      have harr5 : ArrSet (h4.set_inconsistent 1#64)
                          (sweepUnitsArrs.erase .scratch_buf) vs5 =
                          ArrSet h4 (sweepUnitsArrs.erase .scratch_buf) vs5 :=
                        ArrSet.congr_hdr (rfl : (h4.set_inconsistent 1#64).CfgEq h4)
                      rw [sweepUnits_carve_scr (h4.set_inconsistent 1#64) vs5,
                        show (h4.set_inconsistent 1#64).scratch_buf = h.scratch_buf from hsb4,
                        harr5]
                      clear hm5; framecalc
                  · ftactic =>
                      rw [← hsb4, ← sweepUnits_carve_scr h4 vs5] at hm5
                      refine units_rearm_wp hRearm hu5 hm5 _ fun vs6 m6 hu6 hm6 => ?_
                      sym => (fsteps_nogrp; ftactic =>
                        refine hJs5 (rm, sm, vs6, h4.set_sweep_cnt (h4.sweep_cnt + 1#64)) _
                          ⟨unitsInv_sweepCnt_upd hu6, ?_⟩
                        have harr6 : ArrSet (h4.set_sweep_cnt (h4.sweep_cnt + 1#64))
                            sweepUnitsArrs vs6 = ArrSet h4 sweepUnitsArrs vs6 :=
                          ArrSet.congr_hdr
                            (rfl : (h4.set_sweep_cnt (h4.sweep_cnt + 1#64)).CfgEq h4)
                        rw [harr6]; clear hm6; framecalc))
        · ftactic =>
            refine wp_join_state (ts := [i32, i64]) (fun st : JsSt => (st.1, st.2.1, ())) JsInv
              (fun _ st mn ⟨hun, hmn⟩ => by rw [Blocks.get_here]; exact hJs5 st mn ⟨hun, hmn⟩)
              fun Jd10 hJd10 => ?_
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hr_lt : rm.toNat < 64 := by assumption
                  refine units_refine_sig_wp hSig hu3 hr_lt hm3 _ fun vs_r m_r hu_r hm_r => ?_
                  sym => (fsteps_nogrp; ftactic =>
                    exact hJd10 (rm + 1#32, _, vs_r, h.set_fuel fuel') m_r ⟨hu_r, hm_r⟩)
              · ftactic => exact hJd10 (rm, sm, _, h.set_fuel fuel') m3 ⟨hu3, hm3⟩
              · ftactic => exact hJd10 (rm, sm, _, h.set_fuel fuel') m3 ⟨hu3, hm3⟩

private abbrev swMainAst (hp ws1 fl val sig pm_ptr k_ptr assump_ptr tlim : BitVec 64)
    (nv rbit_in : BitVec 32) (smask0 : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32, i32, i64]]) (fun Jm => Blocks.cons (fun p =>
    Expr.group (sig := [[]]) (fun _Je => Blocks.cons (fun _ => Expr.group (sig := [[i64]])
      (fun _Jr => Blocks.cons (fun pr => Expr.ret (Arg.var pr.1, ())) Blocks.nil) fun Jr =>
      swA64 (Arg.var hp) (Arg.imm 1024) fun p1 => Expr.load i64 (Arg.var p1.1) fun ld =>
      swC64 .ne (Arg.var ld) (Arg.imm 0) fun p1 => Expr.jnz (Arg.var p1.1)
        (Expr.jump Jr.1 (Arg.imm 18446744073709551615, ()))
        (swZ32 (Arg.var p.2.1) fun p1 => Expr.jump Jr.1 (Arg.var p1.1, ()))) Blocks.nil)
      fun Je => swC32 .ult (Arg.var p.1) (Arg.var nv) fun p1 => Expr.jnz (Arg.var p1.1)
        (swA64 (Arg.var hp) (Arg.imm 1024) fun p1 => Expr.load i64 (Arg.var p1.1) fun ld =>
        swC64 .eq (Arg.var ld) (Arg.imm 0) fun p1 => Expr.jnz (Arg.var p1.1)
          (swA64 (Arg.var hp) (Arg.imm 168) fun p1 => Expr.load i64 (Arg.var p1.1) fun ld =>
          swC64 .ugt (Arg.var ld) (Arg.imm 0) fun p1 => Expr.jnz (Arg.var p1.1)
            (swZ32 (Arg.imm 11) fun p1 => swM64 (Arg.var p1.1) (Arg.imm 4) fun p1 => swA64
              (Arg.var k_ptr) (Arg.var p1.1) fun p1 => Expr.load i32 (Arg.var p1.1) fun ld =>
            swZ32 (Arg.var ld) fun p1 => swC64 .ult (Arg.var p1.1) (Arg.var tlim) fun p1 =>
            Expr.jnz (Arg.var p1.1) (swZ32 (Arg.var p.1) fun p1 => swM64 (Arg.var p1.1) (Arg.imm 4)
              fun p1 => swA64 (Arg.var ws1) (Arg.var p1.1) fun p1 => Expr.load i32 (Arg.var p1.1)
              fun gv => Expr.group (sig := [[]]) (fun _Jsk => Blocks.cons (fun _ => swZ32
                (Arg.var p.1) fun p1 => swM64 (Arg.var p1.1) (Arg.imm 4) fun p1 => swA64
                (Arg.var pm_ptr) (Arg.var p1.1) fun p1 => Expr.store (t := i32) (Arg.imm 1)
                (Arg.var p1.1) (swA32 (Arg.var p.1) (Arg.imm 1) fun pi1 =>
                Expr.jump Jm.1 (Arg.var pi1.1, Arg.var p.2.1, Arg.var p.2.2.1, ()))) Blocks.nil)
                fun Jsk => swZ32 (Arg.var gv) fun p1 => swM64 (Arg.var p1.1) (Arg.imm 4) fun p1 =>
                swA64 (Arg.var fl) (Arg.var p1.1) fun p1 => Expr.load i32 (Arg.var p1.1) fun ldf =>
                swN32 (Arg.var ldf) (Arg.imm 1) fun p1 => swC32 .eq (Arg.var p1.1) (Arg.imm 0)
                fun p1 => Expr.jnz (Arg.var p1.1) (Expr.jump Jsk.1 ()) (swShl32 (Arg.var gv)
                  (Arg.imm 1) fun p1 => swZ32 (Arg.var p1.1) fun p1 => swA64 (Arg.var val)
                  (Arg.var p1.1) fun p1 => Expr.load i8 (Arg.var p1.1) fun ldv => swTr8 (Arg.imm 0)
                  fun p0 => swSx8 (Arg.var ldv) fun p1 => swSx8 (Arg.var p0.1) fun p0 => swC32 .ne
                  (Arg.var p1.1) (Arg.var p0.1) fun p1 => Expr.jnz (Arg.var p1.1)
                  (Expr.jump Jsk.1 ()) (swZ32 (Arg.var gv) fun p1 => swM64 (Arg.var p1.1)
                    (Arg.imm 8) fun p1 => swA64 (Arg.var sig) (Arg.var p1.1) fun p1 =>
                    Expr.load i64 (Arg.var p1.1) fun lds => swN64 (Arg.var lds) (Arg.var p.2.2.1)
                    fun ps0 => Expr.group (sig := [[i32, i64]]) (fun _Jnxt => Blocks.cons (fun pn =>
                      swA32 (Arg.var p.1) (Arg.imm 1) fun pi1 => Expr.jump Jm.1
                        (Arg.var pi1.1, Arg.var pn.1, Arg.var pn.2.1, ())) Blocks.nil) fun Jnxt =>
                      Expr.group (sig := [[]]) (fun _Jor => Blocks.cons (fun _ => Expr.group
                        (sig := [[i32]]) (fun _Jwf => Blocks.cons (fun pwf => swShl32 (Arg.var p.1)
                          (Arg.imm 1) fun pt => swO32 (Arg.var pt.1) (Arg.var pwf.1) fun ptl =>
                          Expr.group (sig := [[i32, i64]]) (fun _Jflp => Blocks.cons (fun pf =>
                            Expr.jump Jnxt.1 (Arg.var pf.1, Arg.var pf.2.1, ())) Blocks.nil)
                            fun Jflp => swX32 (Arg.var ptl.1) (Arg.imm 1) fun ptl1 => Expr.call
                              (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
                              (Arg.var hp, Arg.var ptl1.1, ()) fun ok => Expr.jnz (Arg.var ok.1)
                              (Expr.group (sig := [[i32, i64]]) (fun _Jref => Blocks.cons
                                (fun prf => Expr.jump Jflp.1 (Arg.var prf.1, Arg.var prf.2.1, ()))
                                Blocks.nil) fun Jref => swC32 .ult (Arg.var p.2.1) (Arg.imm 64)
                                fun pr => Expr.jnz (Arg.var pr.1) (Expr.call (as := [i64, i32, i32])
                                  (bs := []) "kissat_sweep_refine_signatures"
                                  (Arg.var hp, Arg.var nv, Arg.var p.2.1, ()) fun _ =>
                                  swZ32 (Arg.var p.2.1) fun q1 => swShl64 (Arg.imm 1) (Arg.var q1.1)
                                  fun q1 => swO64 (Arg.var p.2.2.1) (Arg.var q1.1) fun qsm =>
                                  swA32 (Arg.var p.2.1) (Arg.imm 1) fun qr1 =>
                                  Expr.jump Jref.1 (Arg.var qr1.1, Arg.var qsm.1, ()))
                                  (Expr.jump Jref.1 (Arg.var p.2.1, Arg.var p.2.2.1, ())))
                              (swMainSolveAst Jflp.1 hp pm_ptr k_ptr assump_ptr tlim
                                nv p.2.1 p.2.2.1 p.1 pwf.1 ptl.1 gv)) Blocks.nil) fun Jwf =>
                          swC64 .eq (Arg.var ps0.1) (Arg.imm 0) fun pc => Expr.jnz (Arg.var pc.1)
                            (Expr.jump Jwf.1 (Arg.imm 0, ())) (Expr.jump Jwf.1 (Arg.imm 1, ())))
                        Blocks.nil) fun Jor => swC64 .eq (Arg.var ps0.1) (Arg.imm 0) fun pc =>
                        Expr.jnz (Arg.var pc.1) (Expr.jump Jor.1 ()) (swC64 .eq (Arg.var ps0.1)
                          (Arg.var p.2.2.1) fun pc => Expr.jnz (Arg.var pc.1) (Expr.jump Jor.1 ())
                          (Expr.jump Jnxt.1 (Arg.var p.2.1, Arg.var p.2.2.1, ()))))))
              (Expr.jump Je.1 ())) (Expr.jump Je.1 ())) (Expr.jump Je.1 ()))
        (Expr.jump Je.1 ())) Blocks.nil)
    fun Jm => Expr.jump Jm.1 (Arg.imm 0, Arg.var rbit_in, Arg.var smask0, ())

private theorem units_main_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h₀ hp_h : FullHdr} {hp pm_ptr k_ptr assump_ptr tlim : BitVec 64}
    {smask0 : BitVec 64} {nv rbit_p : BitVec 32} {vs₀ vs_p : ArrVals} {R : Mem 64 → Prop}
    {mp : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralSpec)
    (hSig : Γ.Has "kissat_sweep_refine_signatures" sweepRefineSigSpec)
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hAddLive : Γ.Has "kitten_add_live_clause" kittenAddLiveClauseSpec)
    (hRearm : Γ.Has "kissat_sweep_rearm" sweepRearmSpec) (hQ : UnitsPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hup : UnitsStateInv F0 F_cur h₀ hp nv vs₀ hp_h vs_p rbit_p)
    (hpm_ptr : pm_ptr = hp_h.scratch_buf +
      BitVec.setWidth 64 (1280#32 + (kittenLayoutOfCap hp_h.scratch_cap.toNat).mv32) * 4#64)
    (hk_ptr : k_ptr = hp_h.scratch_buf +
      BitVec.setWidth 64 (1280#32 + (kittenLayoutOfCap hp_h.scratch_cap.toNat).mv32 <<< 1) * 4#64)
    (hass_ptr : assump_ptr = k_ptr + BitVec.setWidth 64
      (32#32 + 9#32 * (kittenStateOfScratch (kittenLayoutOfCap h₀.scratch_cap.toNat)
        vs₀.scratch_buf).max_v) * 4#64)
    (hmp : (Eq (hp_h.At hp) ⋆ ArrSet hp_h sweepUnitsArrs vs_p ⋆ R) mp) :
    wp Γ Q X (swMainAst hp hp_h.work_stk1 hp_h.flags hp_h.values hp_h.sim_sig
      pm_ptr k_ptr assump_ptr tlim nv rbit_p smask0) mp := by
  subst hpm_ptr hk_ptr hass_ptr
  let MainSt := BitVec 32 × BitVec 32 × BitVec 64 × FullHdr × ArrVals
  let MainInv : MainSt → Mem 64 → Prop := fun (im, rm, _sm, hm, vsm) mm =>
    im.toNat ≤ nv.toNat ∧
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ hm vsm rm ∧
    (Eq (hm.At hp) ⋆ ArrSet hm sweepUnitsArrs vsm ⋆ R) mm
  refine wp_while_state (ts := [i32, i32, i64]) (fun st : MainSt => (st.1, st.2.1, st.2.2.1, ()))
    (fun st => nv.toNat - st.1.toNat) MainInv ?_ ?_
  · intro _ hJm
    sym => (fsteps_nogrp; ftactic =>
      exact hJm (0#32, rbit_p, smask0, hp_h, vs_p) mp ⟨Nat.zero_le _, hup, hmp⟩)
  · rintro _Jm ⟨im, rm, sm, hm, vsm⟩ mm ⟨him_le, hum, hmm⟩ hJm; rw [Blocks.get_here]; dsimp only
    have hcfg_m : hp_h.CfgEq hm := hup.fr.hdr.cfg.symm.trans hum.fr.hdr.cfg
    have hws1_p : hp_h.work_stk1 = hm.work_stk1 := (congrArg FullHdrCfg.work_stk1 hcfg_m).symm
    have hfl_p : hp_h.flags = hm.flags := (congrArg FullHdrCfg.flags hcfg_m).symm
    have hval_p : hp_h.values = hm.values := (congrArg FullHdrCfg.values hcfg_m).symm
    have hsig_p : hp_h.sim_sig = hm.sim_sig := (congrArg FullHdrCfg.sim_sig hcfg_m).symm
    have hscr_buf : hp_h.scratch_buf = hm.scratch_buf :=
      (congrArg FullHdrCfg.scratch_buf hcfg_m).symm
    have hscr_eq : hm.scratch_cap = hp_h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg_m
    have hscr_ge := hum.cone.scr_ge; have hscr_lt := hum.bounds.scratch_cap_lt
    have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
    have hmv_bds := sweep_maxV_bounds hscr_ge
    have hmaxv_hi : (kittenLayoutOfCap hm.scratch_cap.toNat).maxV ≤ 8192 := hmv_bds.2.1
    have hnv_8192 : nv.toNat ≤ 8192 := Nat.le_trans hum.cone.nv_le_maxV hmv_bds.2.1
    have ⟨hk64, _⟩ := units_k6_base_toNat (kittenLayoutOfCap hm.scratch_cap.toNat) hL_valid hmaxv_hi
    have ⟨hpm64, _⟩ :=
      units_pm_base_toNat (kittenLayoutOfCap hm.scratch_cap.toNat) hL_valid hmaxv_hi
    have ⟨hlen_m_scr, hlen_ws1, hlen_fl, hlen_val, hlen_sig⟩ := units_lens5 hum.lens
    have hk_scr_m : (BitVec.setWidth 64 (1280#32 +
        (kittenLayoutOfCap hm.scratch_cap.toNat).mv32 <<< 1)).toNat + 32 ≤
        vsm.scratch_buf.length := by
      have := (units_k6_scr_le hm vsm.scratch_buf.length nv.toNat hscr_ge hscr_lt hlen_m_scr).1
      rw [hk64]; exact this
    have hcv_le := hum.bounds.dense.cur_vars_le; have hnv_cv := hum.cone.nv_le_cv
    rw [sweepUnits_carve_read5 hm vsm] at hmm
    rw [hws1_p, hfl_p, hval_p, hsig_p, hscr_buf, ← hscr_eq]
    refine wp_join0 (fun m' => m' = mm) ?_ ?_
    · intro _Je m_e hm_e; subst hm_e
      refine wp_join_state1 (t := i64) (α := BitVec 64) (fun r => r)
        (fun r m' => m' = m_e ∧ (r = 0xFFFFFFFFFFFFFFFF#64 → F0.Unsat) ∧
          (r ≠ 0xFFFFFFFFFFFFFFFF#64 → r.toNat ≤ 64)) ?_ ?_
      · intro _Jr r mr ⟨hmr, hr_uns, hr_bd⟩; rw [Blocks.get_here]; dsimp only; subst hmr
        sym =>
          fsteps_nogrp
          ftactic =>
            exact units_ret_from_inv Q hQ hum r hr_uns hr_bd
              (by rw [sweepUnits_carve_read5 hm vsm]; framecalc)
      · intro _Jr hJr
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨rfl, fun _ =>
              hum.core.witness.ext_sound.2 (hum.core.witness.inconsistent_sound (by assumption)),
              fun hne => absurd rfl hne⟩
          · ftactic =>
              refine ⟨rfl, fun heq => ?_, fun _ => ?_⟩
              · have hto := congrArg BitVec.toNat heq
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans rm.isLt (by decide)),
                  show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl] at hto
                have := rm.isLt; omega
              · rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans rm.isLt (by decide))]
                exact hum.rbit_le
    · intro _Je _hJe
      sym =>
        fsteps_nogrp
        · ftactic =>
            have him_lt : im.toNat < nv.toNat := by assumption
            have hpm_nv := (units_k6_scr_le hm vsm.scratch_buf.length nv.toNat
              hscr_ge hscr_lt hlen_m_scr).2 hum.cone.nv_le_maxV
            have hi1_eq : (im + 1#32).toNat = im.toNat + 1 := by
              have := im.isLt
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hi1_le : (im + 1#32).toNat ≤ nv.toNat := by omega
            have hmu : nv.toNat - (im + 1#32).toNat < nv.toNat - im.toNat := by omega
            refine wp_join0 (fun m' => m' = mm) ?_ ?_
            · intro _Jsk m_sk hm_sk; subst hm_sk
              have hpm_bd : (BitVec.setWidth 64 (1280#32 +
                    (kittenLayoutOfCap hm.scratch_cap.toNat).mv32)).toNat + im.toNat <
                  vsm.scratch_buf.length := by
                have := hL_scr.trans hlen_m_scr.symm; rw [hpm64]; omega
              sym => (fsteps_nogrp; ftactic =>
                have hu_pm := unitsInv_set_scr_prefix hum
                  (idx := (kittenLayoutOfCap hm.scratch_cap.toNat).phtMerged + im.toNat)
                  (v := 1#32) (by omega)
                refine hJm (im + 1#32, rm, sm, hm, _) _ hmu ⟨hi1_le, hu_pm, ?_⟩
                refine sweepUnits_set_scr_mem (h := hm) (h' := hm) rfl rfl ?_
                rw [ArrSet.carve [.work_stk1, .flags, .values, .sim_sig]
                  (by decide) (by decide) (by decide)]
                simp only [ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp,
                  arrAtom, array64_eq_array]
                have hrest_eq : ArrSet hm (List.filter
                    (fun x => decide ¬x ∈ [ArrayFieldTag.work_stk1, .flags, .values, .sim_sig])
                    (sweepUnitsArrs.erase .scratch_buf)) vsm =
                  ArrSet hm (List.filter
                    (fun x => decide ¬x ∈ [ArrayFieldTag.work_stk1, .flags, .values, .sim_sig,
                      .scratch_buf]) sweepUnitsArrs) vsm := rfl
                rw [hrest_eq, ← hpm64]; clear hmm; framecalc)
            · intro _Jsk _hJsk
              sym => (fsteps_nogrp; ftactic =>
                have him_ws1 : im.toNat < vsm.work_stk1.length := by omega
                have hgv_lt : vsm.work_stk1[im.toNat].toNat < hm.max_vars.toNat := by
                  have h1 := hum.cone.cone_lt im.toNat him_lt
                  rw [List.getElem?_eq_getElem him_ws1, Option.getD_some] at h1; omega
                have hgv_lt2 : 2 * vsm.work_stk1[im.toNat].toNat < 2 * hm.max_vars.toNat := by omega
                let NxtSt := BitVec 32 × BitVec 64 × FullHdr × ArrVals
                let NxtInv : NxtSt → Mem 64 → Prop := fun (rn, _sn, hn, vsn) mn =>
                  UnitsStateInv F0 F_cur h₀ hp nv vs₀ hn vsn rn ∧
                  (Eq (hn.At hp) ⋆ ArrSet hn sweepUnitsArrs vsn ⋆ R) mn
                sym =>
                  fsteps_nogrp
                  · ftactic => rfl
                  · ftactic => rfl
                  · ftactic =>
                      have hm_cur : (Eq (hm.At hp) ⋆ ArrSet hm sweepUnitsArrs vsm ⋆ R) mm := by
                        rw [sweepUnits_carve_read5 hm vsm]; framecalc
                      refine wp_join_state (ts := [i32, i64])
                        (fun st : NxtSt => (st.1, st.2.1, ())) NxtInv ?_ ?_
                      · intro _Jnxt ⟨rn, sn, hn, vsn⟩ mn ⟨hun, hmn⟩
                        rw [Blocks.get_here]; dsimp only
                        sym => (fsteps_nogrp; ftactic =>
                          exact hJm (im + 1#32, rn, sn, hn, vsn) mn hmu ⟨hi1_le, hun, hmn⟩)
                      · intro Jnxt hJnxt
                        refine wp_join0 (fun m' => m' = mm) ?_ ?_
                        · intro _Jor m_or hm_or; subst hm_or
                          refine wp_join_state1 (t := i32) (α := BitVec 32) (fun wf => wf)
                            (fun wf m' => m' = m_or ∧ (wf = 0#32 ∨ wf = 1#32)) ?_ ?_
                          · intro _Jwf wf m_wf ⟨hm_wf, hwf_bd⟩
                            rw [Blocks.get_here]; dsimp only; subst hm_wf
                            have htl_lt := units_lit_xor1_lt im wf nv him_lt hnv_8192 hwf_bd
                            refine wp_join_state (ts := [i32, i64])
                              (fun st : NxtSt => (st.1, st.2.1, ())) NxtInv
                              (fun _ st mn ⟨hun, hmn⟩ => by
                                rw [Blocks.get_here]; exact hJnxt st mn ⟨hun, hmn⟩)
                              fun Jflp hJflp => ?_
                            sym => (fsteps_nogrp; ftactic =>
                              refine units_flip_wp hFlip hum ?_ hm_cur _
                                fun ok vs_f m_f hu_f hm_f => by
                                cases ok
                                · have hgv_m := List.getElem?_eq_getElem him_ws1
                                  have hvs_f_ws1 : vs_f.work_stk1 = vsm.work_stk1 :=
                                    hu_f.ws1.trans hum.ws1.symm
                                  have hvs_f_mv := hu_f.mv_eq; rw [← hvs_f_mv]
                                  sym => (fstep; ftactic =>
                                    exact units_main_solve_wp hSig hSolve hUnit hAddLive hRearm hQ
                                      hu_f him_lt hwf_bd (by rw [hvs_f_ws1]; exact hgv_m)
                                      rfl rfl rfl hm_f Jflp fun rn sn vsn hn mn hun hmn =>
                                      hJflp (rn, sn, hn, vsn) mn ⟨hun, hmn⟩)
                                · sym => (fstep; ftactic =>
                                    refine wp_join_state (ts := [i32, i64])
                                      (fun st : NxtSt => (st.1, st.2.1, ())) NxtInv
                                      (fun _ st mn ⟨hun, hmn⟩ => by
                                        rw [Blocks.get_here]; exact hJflp st mn ⟨hun, hmn⟩)
                                      fun Jref hJref => ?_
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hr_lt : rm.toNat < 64 := by assumption
                                          exact units_refine_sig_wp hSig hu_f hr_lt hm_f _
                                            fun vs_r m_r hu_r hm_r => by
                                            sym => (fsteps_nogrp; ftactic =>
                                              exact hJref (rm + 1#32, _, hm, vs_r) m_r ⟨hu_r, hm_r⟩)
                                      · ftactic => exact hJref (rm, sm, hm, vs_f) m_f ⟨hu_f, hm_f⟩)
                              · exact htl_lt)
                          · intro _Jwf _hJwf
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact ⟨rfl, Or.inl rfl⟩
                              · ftactic => exact ⟨rfl, Or.inr rfl⟩
                        · intro _Jor _hJor
                          sym =>
                            fsteps_nogrp
                            · ftactic => rfl
                            · ftactic => rfl
                            · ftactic => exact hJnxt (rm, sm, hm, vsm) mm ⟨hum, hm_cur⟩)
        · ftactic => rfl
        · ftactic => rfl
        · ftactic => rfl
        · ftactic => rfl

public theorem kissat_sweep_backbone_units_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralSpec)
    (hSig : Γ.Has "kissat_sweep_refine_signatures" sweepRefineSigSpec)
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hAddLive : Γ.Has "kitten_add_live_clause" kittenAddLiveClauseSpec)
    (hRearm : Γ.Has "kissat_sweep_rearm" sweepRearmSpec) :
    ∀ args m Q X, sweepUnitsSpec args m Q X →
      Func.wp Γ kissat_sweep_backbone_units_body args m Q X := by
  intro ⟨hp, nv, rbit_in, tlim, ()⟩ m Q X
  rintro ⟨h, F0, F_cur, vs, R, hkh, hcore, hlens, hcone, hrbit0, hhwm, hm, hQ⟩
  unfold kissat_sweep_backbone_units_body Func.wp
  have hb := hkh.toBounds; have hscr_ge := hcone.scr_ge; have hscr_lt := hb.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hmv_bds := sweep_maxV_bounds hscr_ge
  have hu0 : UnitsStateInv F0 F_cur h hp nv vs h vs rbit_in :=
    { fr := SweepDenseFrame.refl hcore.cur_level_zero, cv := rfl, fuel := Nat.le_refl _
      bounds := hb, khdr := hkh, core := hcore, lens := hlens, out := fun _ _ => rfl
      ar := rfl, ws1 := rfl, cone := hcone, hwm := hhwm, rbit_le := hrbit0, mv_eq := rfl }
  have hlen_scr := hlens .scratch_buf (by decide)
  change vs.scratch_buf.length = h.scratch_cap.toNat at hlen_scr
  have hscr_bd := (units_k6_scr_le h vs.scratch_buf.length nv.toNat hscr_ge hscr_lt hlen_scr).1
  have hnv_le_mv := hcone.nv_le_maxV
  have hmv_eq : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 =
      (kittenLayoutOfCap h.scratch_cap.toNat).mv32 := by
    have h1 := Proofs.Kitten.kittenLayout_mv32_toNat hL_valid; grind
  rw [sweepUnits_carve_scr h vs] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hMaxV; dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        ftactic =>
          dsimp only; rw [hmv_eq]
          have hmv32_toNat := Proofs.Kitten.kittenLayout_mv32_toNat hL_valid
          have hmv32_ne0 : (kittenLayoutOfCap h.scratch_cap.toNat).mv32 ≠ 0#32 := by
            intro h0; have := congrArg BitVec.toNat h0
            rw [hmv32_toNat, BitVec.toNat_zero] at this; omega
          have hnv_not_gt : ¬ (nv > (kittenLayoutOfCap h.scratch_cap.toNat).mv32) := fun hgt =>
            have h1 : (kittenLayoutOfCap h.scratch_cap.toNat).mv32.toNat < nv.toNat := hgt
            by rw [hmv32_toNat, hmv_bds.2.2] at h1; omega
          refine wp_join0 (fun _ => False) (fun _ _ hp => False.elim hp) ?_
          intro J hJ
          sym =>
            fsteps_nogrp
            ftactic =>
              let Inv1 : (BitVec 32 × List (BitVec 32)) → Mem 64 → Prop := fun (i, scr_i) mi =>
                i.toNat ≤ nv.toNat ∧
                UnitsStateInv F0 F_cur h hp nv vs h (vs.set .scratch_buf scr_i) rbit_in ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_i ⋆
                  ArrSet h (sweepUnitsArrs.erase .scratch_buf) vs ⋆ R) mi
              refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
                (fun st => st.1) (fun st => nv.toNat - st.1.toNat) Inv1 ?_ ?_
              · intro _ hLoop1
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have huv : vs.set .scratch_buf vs.scratch_buf = vs := by cases vs; rfl
                    exact hLoop1 (0#32, vs.scratch_buf) m
                      ⟨Nat.zero_le _, huv ▸ hu0, by framecalc⟩
              · rintro J1 ⟨i, scr_i⟩ mi ⟨hi_le, hu_i, hmi⟩ hLoop1
                rw [Blocks.get_here]; dsimp only
                let L := kittenLayoutOfCap h.scratch_cap.toNat
                have hlen_i : scr_i.length = h.scratch_cap.toNat :=
                  hu_i.lens .scratch_buf (by decide)
                have ⟨hk_scr_bd, hpm_nv_fn⟩ :=
                  units_k6_scr_le h scr_i.length nv.toNat hscr_ge hscr_lt hlen_i
                have hk_scr_bd : L.k6Base ≤ scr_i.length := by
                  dsimp only [L] at hk_scr_bd ⊢; unfold KittenLayout.k6Base; omega
                have hpm_nv := hpm_nv_fn hcone.nv_le_maxV
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hi_lt : i.toNat < nv.toNat := by assumption
                      have hu' := unitsInv_set_scr_prefix hu_i (idx := L.phtMerged + i.toNat)
                        (v := 0#32) (by dsimp only [L]; omega)
                      have hidx_eq :
                          i.toNat + (1280#32 + L.mv32).toNat = L.phtMerged + i.toNat := by
                        dsimp only [L]; unfold KittenLayout.phtMerged
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hmv32_toNat,
                          Nat.mod_eq_of_lt (by have := hL_valid.2.1; omega)]; omega
                      have hupd : (vs.set .scratch_buf scr_i).set .scratch_buf
                          ((vs.set .scratch_buf scr_i).scratch_buf.set (L.phtMerged + i.toNat)
                            0#32) =
                          vs.set .scratch_buf (scr_i.set (L.phtMerged + i.toNat) 0#32) := by
                        cases vs; rfl
                      rw [hupd, ← hidx_eq] at hu'
                      have hnv_lt32 : nv.toNat < 2 ^ 32 := nv.isLt
                      have hi1_eq : (i + 1#32).toNat = i.toNat + 1 := by
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      refine hLoop1 (i + 1#32, scr_i.set (i.toNat + (1280#32 + L.mv32).toNat) 0#32)
                        _ (by
                          dsimp only; rw [hi1_eq]
                          exact Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _))
                        ⟨by rw [hi1_eq]; exact hi_lt, hu', by framecalc⟩
                  · ftactic =>
                      let vs_z := vs.set .scratch_buf scr_i
                      have hmz := sweepUnits_set_scr_mem (R := R) (h := h) (h' := h) rfl rfl hmi
                      refine wp_join_state1 (t := i64) (α := BitVec 64)
                        (fun x => x) (fun _ m' => m' = mi) ?_ ?_
                      · intro J_sm smask0 m_sm hm_sm; rw [Blocks.get_here]; dsimp only; subst hm_sm
                        let PInv : (BitVec 32 × BitVec 32 × BitVec 64 × ArrVals) → Mem 64 → Prop :=
                          fun (_ip, rbit_p, _smask_p, vs_p) mp =>
                          UnitsStateInv F0 F_cur h hp nv vs h vs_p rbit_p ∧
                          (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs_p ⋆ R) mp
                        refine wp_join_state (ts := [i32, i32, i64])
                          (fun st => (st.1, st.2.1, st.2.2.1, ())) PInv ?_ ?_
                        · intro _J_pre ⟨_ip, rbit_p, smask_p, vs_p⟩ mp ⟨hup, hmp⟩
                          rw [Blocks.get_here]; dsimp only
                          let L := kittenLayoutOfCap h.scratch_cap.toNat
                          have hk_rd0 :=
                            sweep_scr_k6_read hL_valid (hlen_scr.trans hL_scr.symm) hcone.inv
                          have ⟨hk64_0, hk32_0⟩ := units_k6_base_toNat L hL_valid hmv_bds.2.1
                          have hk21 := hk_rd0.2.2.2.2.1
                          rw [List.getElem?_eq_getElem (hk_rd0.1 21 (by decide)), Option.getD_some]
                            at hk21
                          let mv0 := (kittenStateOfScratch L vs.scratch_buf).max_v
                          have hkmv0 : vs.scratch_buf[(1280#32 + L.mv32 <<< 1).toNat + 21]'(by
                              rw [hk32_0]; exact hk_rd0.1 21 (by decide)) = mv0 := by
                            simpa [hk32_0] using hk21
                          have hkmv0' : vs.scratch_buf[(BitVec.setWidth 64
                              (1280#32 + L.mv32 <<< 1)).toNat + 21]'(by
                                rw [hk64_0]; exact hk_rd0.1 21 (by decide)) = mv0 := by
                            simpa [hk64_0] using hk21
                          try rw [hkmv0]; try rw [hkmv0']
                          exact units_main_wp (X := X) (tlim := tlim) (smask0 := smask_p)
                            hFlip hSig hSolve hUnit hAddLive hRearm hQ hup rfl rfl rfl hmp
                        · intro J_pre hJ_pre
                          exact units_prepass_wp hFlip hSig hu_i rfl hmz J_pre
                            (fun ip rp sp vp mp hup hmp => hJ_pre (ip, rp, sp, vp) mp ⟨hup, hmp⟩)
                      · intro J_sm hJ_sm; sym => fsteps_nogrp <;> (ftactic => rfl)
