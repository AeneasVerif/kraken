/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_eliminate_variable
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Core Invariant & First-Half Callee Bridges for `kissat_eliminate_variable`
(`Proofs.Eliminate.ElimVarHelpers`)

Zero `public section`, zero `Src.*` imports, zero `Proof.*` imports.
Provides `ElimVarInv`, scalar/inconsistent/pure-literal transitions, and `ArrSet` bridges for
`bve_collect_occurrences`, `remove_binary_watch`, `deactivate_variable`, `bve_extend_need`,
`bve_weaken_unit`, and `bve_weaken_clauses`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Subset Tags & Separation-Logic Reassociation Helpers -/

public def evMergeArrVals (sub : List ArrayFieldTag) (vsNew vsOld : ArrVals) : ArrVals :=
  ArrVals.ofFn fun a => if a ∈ sub then vsNew a else vsOld a

public theorem evMergeArrVals_mem {sub : List ArrayFieldTag} {vsNew vsOld : ArrVals}
    {a : ArrayFieldTag} (h : a ∈ sub) : (evMergeArrVals sub vsNew vsOld) a = vsNew a := by
  simp only [evMergeArrVals, ArrVals.get_ofFn, h, ↓reduceIte]

public theorem evMergeArrVals_not_mem {sub : List ArrayFieldTag} {vsNew vsOld : ArrVals}
    {a : ArrayFieldTag} (h : a ∉ sub) : (evMergeArrVals sub vsNew vsOld) a = vsOld a := by
  simp only [evMergeArrVals, ArrVals.get_ofFn, h, ↓reduceIte]

public theorem ev_weaken_sub : bveWeakenArrs ⊆ elimVarArrs := bveWeakenArrs_subset_elimVarArrs
public theorem ev_collect_sub : bveCollectArrs ⊆ elimVarArrs := by decide
public theorem ev_collect_nodup : bveCollectArrs.Nodup := by decide
public theorem ev_weakenUnit_sub : bveWeakenUnitArrs ⊆ elimVarArrs :=
  bveWeakenUnitArrs_subset_elimVarArrs
public theorem ev_commit_sub : bveCommitArrs ⊆ elimVarArrs := bveCommitArrs_subset_elimVarArrs
public theorem ev_def_sub : defGatesArrs ⊆ elimVarArrs := defGatesArrs_subset_elimVarArrs
public theorem ev_unit_sub : denseUnitArrs ⊆ elimVarArrs := denseUnitArrs_subset_elimVarArrs

@[expose] public def evCollectArrs : List ArrayFieldTag :=
  [.values, .arena, .watch_vec, .watch_stk, .scratch_buf]
@[expose] public def evExtNeedArrs : List ArrayFieldTag := [.arena, .scratch_buf]
@[expose] public def evRemBinArrs : List ArrayFieldTag := [.watch_vec, .watch_stk]
@[expose] public def evPureArrs : List ArrayFieldTag := [.arena, .watch_vec, .watch_stk]
@[expose] public def evExtArrs : List ArrayFieldTag := [.extend_stk]
@[expose] public def evDeactArrs : List ArrayFieldTag :=
  [.values, .flags, .q_prev, .q_next, .q_stamp, .heap, .pos, .score]

public theorem evCollectArrs_sub : evCollectArrs ⊆ elimVarArrs := by decide
public theorem evCollectArrs_nodup : evCollectArrs.Nodup := by decide
public theorem evExtNeedArrs_sub : evExtNeedArrs ⊆ elimVarArrs := by decide
public theorem evExtNeedArrs_nodup : evExtNeedArrs.Nodup := by decide
public theorem evRemBinArrs_sub : evRemBinArrs ⊆ elimVarArrs := by decide
public theorem evRemBinArrs_nodup : evRemBinArrs.Nodup := by decide
public theorem evPureArrs_sub : evPureArrs ⊆ elimVarArrs := by decide
public theorem evPureArrs_nodup : evPureArrs.Nodup := by decide
public theorem evExtArrs_sub : evExtArrs ⊆ elimVarArrs := by decide
public theorem evExtArrs_nodup : evExtArrs.Nodup := by decide
public theorem evDeactArrs_sub : evDeactArrs ⊆ elimVarArrs := by decide
public theorem evDeactArrs_nodup : evDeactArrs.Nodup := by decide

public theorem ev_sep_carve_sub {H A1 A2 F R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ (A1 ⋆ A2) ⋆ F ⋆ R) m ↔ (H ⋆ A1 ⋆ F ⋆ (A2 ⋆ R)) m := by
  have h : (H ⋆ (A1 ⋆ A2) ⋆ F ⋆ R) = (H ⋆ A1 ⋆ F ⋆ (A2 ⋆ R)) := by ac_rfl
  rw [h]

public theorem ev_sep_lr4 {P0 P1 P2 P3 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ (P1 ⋆ (P2 ⋆ P3))) m ↔ (P0 ⋆ P1 ⋆ P2 ⋆ P3) m := by
  have h : (P0 ⋆ (P1 ⋆ (P2 ⋆ P3))) = (P0 ⋆ P1 ⋆ P2 ⋆ P3) := by ac_rfl
  rw [h]

public theorem ev_sep_carve1 {H A1 Rest F R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ ((A1 ⋆ emp) ⋆ Rest) ⋆ F ⋆ R) m ↔ (H ⋆ (A1 ⋆ (Rest ⋆ (F ⋆ R)))) m := by
  simp only [sep_emp]
  have h : (H ⋆ (A1 ⋆ Rest) ⋆ F ⋆ R) = (H ⋆ (A1 ⋆ (Rest ⋆ (F ⋆ R)))) := by ac_rfl
  rw [h]

public theorem ev_sep_carve2_spec {H A1 A2 Rest F R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ ((A1 ⋆ (A2 ⋆ emp)) ⋆ Rest) ⋆ F ⋆ R) m ↔ (H ⋆ A1 ⋆ A2 ⋆ (Rest ⋆ F ⋆ R)) m := by
  simp only [sep_emp]
  have h : (H ⋆ ((A1 ⋆ A2) ⋆ Rest) ⋆ F ⋆ R) = (H ⋆ A1 ⋆ A2 ⋆ (Rest ⋆ F ⋆ R)) := by ac_rfl
  rw [h]

public theorem ev_sep_carve2_f {H A1 A2 Rest F R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ ((A1 ⋆ (A2 ⋆ emp)) ⋆ Rest) ⋆ F ⋆ R) m ↔ (H ⋆ A1 ⋆ A2 ⋆ F ⋆ (Rest ⋆ R)) m := by
  simp only [sep_emp]
  have h : (H ⋆ ((A1 ⋆ A2) ⋆ Rest) ⋆ F ⋆ R) = (H ⋆ A1 ⋆ A2 ⋆ F ⋆ (Rest ⋆ R)) := by ac_rfl
  rw [h]

public theorem ev_sep_carve3 {H A1 A2 A3 Rest F R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ emp))) ⋆ Rest) ⋆ F ⋆ R) m ↔
      (H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (Rest ⋆ (F ⋆ R)))))) m := by
  simp only [sep_emp]
  have h : (H ⋆ ((A1 ⋆ (A2 ⋆ A3)) ⋆ Rest) ⋆ F ⋆ R) =
      (H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (Rest ⋆ (F ⋆ R)))))) := by ac_rfl
  rw [h]

public theorem ev_sep_carve5_spec {H A1 A2 A3 A4 A5 Rest F R : Mem 64 → Prop} {m : Mem 64} :
    (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ emp))))) ⋆ Rest) ⋆ F ⋆ R) m ↔
      (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ (Rest ⋆ F ⋆ R)) m := by
  simp only [sep_emp]
  have h : (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ A5)))) ⋆ Rest) ⋆ F ⋆ R) =
      (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ (Rest ⋆ F ⋆ R)) := by ac_rfl
  rw [h]

public theorem ev_sep_carve8_deact {H A1 A2 A3 A4 A5 A6 A7 A8 Rest F R : Mem 64 → Prop}
    {m : Mem 64} :
    (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ emp)))))))) ⋆ Rest) ⋆ F ⋆ R) m ↔
      ((H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8) ⋆ F ⋆ (Rest ⋆ R)) m := by
  simp only [sep_emp]
  have h : (H ⋆ ((A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ A8))))))) ⋆ Rest) ⋆ F ⋆ R) =
      ((H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8) ⋆ F ⋆ (Rest ⋆ R)) := by ac_rfl
  rw [h]

public theorem ev_rest_congr {h : FullHdr} {sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (heq : ∀ a, a ∉ sub → vs' a = vs a) :
    ArrSet h (elimVarArrs.filter (· ∉ sub)) vs' =
      ArrSet h (elimVarArrs.filter (· ∉ sub)) vs :=
  ArrSet.congr_vals fun a ha => by
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact heq a ha.2

/-! ## 2. Bundled `ElimVarInv` State & Scalar/Pure-Literal Helpers -/

public structure ElimVarInv (F : ElimExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (h : FullHdr) (vs : ArrVals) (m : Mem 64) : Prop where
  frame : ElimVarFrame h0 h
  bounds : DenseHdrBounds h
  cap : ElimCapBounds h
  lens : ArrLensOk h elimVarArrs vs
  wit : CoreWitnessInv F0 F_cur h vs
  lm : LitMarksClear h.max_vars.toNat vs.lit_mark
  tmk : TmkZeroArr vs.tarjan_mark h.cur_vars.toNat
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  refs_mono : ∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
    cr ∈ arenaClauseRefs vs.arena h.arena_len.toNat
  dense : h.dense_mode ≠ 0#64
  gu23 : vs.glue_used[23]? = vs0.glue_used[23]?
  mem : (Eq (h.At hp) ⋆ ArrSet h elimVarArrs vs ⋆ F hp h ⋆ R) m

public theorem elimVar_unsat_of_inc {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hinc : h.inconsistent ≠ 0#64) : F0.Unsat :=
  coreWitnessInv_inconsistent_unsat hs.wit hinc

public theorem elimVar_dense_watches {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m) :
    DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
  have hmw := hs.wit.watches
  unfold ModeWatchesInv at hmw
  rw [ite_eq_right_iff.mpr (fun hd => absurd hd hs.dense)] at hmw
  exact hmw

public theorem elimVar_finish {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' →
      ArrLensOk h' elimVarArrs vs' → CoreWitnessInv F0 F_cur h' vs' →
      LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m')
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (r : BitVec 64) (hr : r = 1#64 ∨ r = 2#64 ∨ r = 20#64) (huns : r = 20#64 → F0.Unsat) :
    Q (r, ()) m :=
  hQ r h vs m hs.frame hs.bounds hs.lens hs.wit hs.lm hs.tmk hs.nodup hs.refs_mono hr huns
    hs.gu23 hs.mem

public theorem elimVar_set_scalar {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h h' : FullHdr}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hwl : h'.wlen = h.wlen)
    (hte : h'.trail_end = h.trail_end) (hpr : h'.propagated = h.propagated)
    (hcl : h'.cur_level = h.cur_level) (hdm : h'.dense_mode = h.dense_mode)
    (hinc : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (hfu : h'.fuel.toNat ≤ h.fuel.toNat)
    (hmcl : h'.min_clr_len = h.min_clr_len) (hdel : h'.delayed_len = h.delayed_len)
    (hel : h'.extend_len.toNat ≤ h'.extend_cap.toNat)
    (htl : h'.tmp_len.toNat ≤ h'.max_vars.toNat)
    (hdc : h'.d.cur = h.d.cur) (hdv : h'.d.val = h.d.val)
    (hfr : h'.first_reducible = h.first_reducible)
    (hm' : (Eq (h'.At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R h' vs m' := by
  have hm_l := ev_sep_lr4.mp hm'
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hfr' : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg.trans hcfg, hcv.trans hs.frame.cur_vars, hmcl.trans hs.frame.min_clr_len,
     hdel.trans hs.frame.delayed_len, hdc.trans hs.frame.d_cur, hdv.trans hs.frame.d_val,
     hel, htl, Nat.le_trans hfu hs.frame.fuel_le, hdm.trans hs.frame.dense_mode,
     hcl.trans hs.frame.cur_level_zero, hfr.trans hs.frame.first_reducible⟩
  have hb' : DenseHdrBounds h' :=
    ⟨by rw [hmv]; exact hs.bounds.max_vars_lt, by rw [hac]; exact hs.bounds.arena_cap_lt,
     by rw [hwc]; exact hs.bounds.wcap_lt, by rw [hcv, hmv]; exact hs.bounds.cur_vars_le,
     by rw [hal, hac]; exact hs.bounds.arena_len_le, by rw [hwl, hwc]; exact hs.bounds.wlen_le,
     by rw [hte, hcv]; exact hs.bounds.trail_end_le,
     by rw [hpr, hte]; exact hs.bounds.propagated_le⟩
  have hcap' : ElimCapBounds h' :=
    ⟨by rw [hsc]; exact hs.cap.scratch_cap_lt, by rw [hec]; exact hs.cap.extend_cap_lt, hel, htl⟩
  have hl' : ArrLensOk h' elimVarArrs vs := fun a ha => by
    rw [expectedArrLen_congr_hdr hcfg]; exact hs.lens a ha
  have hw' : CoreWitnessInv F0 F_cur h' vs :=
    coreWitnessInv_congr hs.wit hcv hal hwl hdm hcl hte hinc rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs ⋆ F hp h' ⋆ R) m' := by
    rw [← ArrSet.congr_hdr hcfg, ← hF hp h h' hcfg]; exact hm_l
  exact ⟨hfr', hb', hcap', hl', hw', by rw [hmv]; exact hs.lm, by rw [hcv]; exact hs.tmk,
    by rw [hal]; exact hs.nodup, by rw [hal]; exact hs.refs_mono,
    by rw [hdm]; exact hs.dense, hs.gu23, hmem'⟩

public theorem elimVar_carve_pure {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.arena vs.arena ⋆
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
        (ArrSet h (elimVarArrs.filter (· ∉ evPureArrs)) vs ⋆ (F hp h ⋆ R)))))) m := by
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) evPureArrs evPureArrs_sub
    elimVarArrs_nodup evPureArrs_nodup] at hm
  exact ev_sep_carve3.mp hm

public theorem elimVar_carve_ext {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m) :
    (Eq (h.At hp) ⋆ (array (t := i32) h.extend_stk vs.extend_stk ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ evExtArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) evExtArrs evExtArrs_sub
    elimVarArrs_nodup evExtArrs_nodup] at hm
  exact ev_sep_carve1.mp hm

public theorem elimVar_update_ext {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {ext' : List (BitVec 32)} (hlen : ext'.length = h.extend_cap.toNat)
    {el' : BitVec 64} (hel : el'.toNat ≤ h.extend_cap.toNat)
    (hm' : (Eq ((h.set_extend_len el').At hp) ⋆ (array (t := i32) h.extend_stk ext' ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ evExtArrs)) vs ⋆ (F hp h ⋆ R)))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_extend_len el') { vs with extend_stk := ext' } m' := by
  let h' := h.set_extend_len el'
  let vs' : ArrVals := { vs with extend_stk := ext' }
  have hcfg : h.CfgEq h' := rfl
  have hl' : ArrLensOk h' elimVarArrs vs' := fun a ha => by
    cases a <;> first | exact hs.lens _ ha | exact hlen
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hfr' : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg, hs.frame.cur_vars, hs.frame.min_clr_len, hs.frame.delayed_len,
     hs.frame.d_cur, hs.frame.d_val, hel, hs.frame.tmp_len_le, hs.frame.fuel_le,
     hs.frame.dense_mode, hs.frame.cur_level_zero, hs.frame.first_reducible⟩
  have hb' : DenseHdrBounds h' :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hs.bounds.wlen_le, hs.bounds.trail_end_le, hs.bounds.propagated_le⟩
  have hcap' : ElimCapBounds h' :=
    ⟨hs.cap.scratch_cap_lt, hs.cap.extend_cap_lt, hel, hs.cap.tmp_len_le⟩
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' := by
    rw [← ArrSet.congr_hdr hcfg, ← hF hp h h' hcfg,
      ArrSet.carve (h := h) (vs := vs') evExtArrs evExtArrs_sub
        elimVarArrs_nodup evExtArrs_nodup,
      ev_rest_congr (sub := evExtArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact ev_sep_carve1.mpr hm'
  exact ⟨hfr', hb', hcap', hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono, hs.dense,
    hs.gu23, hmem'⟩

public theorem elimVar_mark_garb {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {cr : BitVec 32} (hcr : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    {ag' : BitVec 64}
    (hm' : (Eq ((h.set_arena_garbage ag').At hp) ⋆
      (array (t := i32) h.arena
        (vs.arena.set cr.toNat (vs.arena[cr.toNat]?.getD 0#32 ||| 0x00080000#32)) ⋆
        (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
          (ArrSet h (elimVarArrs.filter (· ∉ evPureArrs)) vs ⋆ (F hp h ⋆ R)))))) m') :
    let ar' := vs.arena.set cr.toNat (vs.arena[cr.toNat]?.getD 0#32 ||| 0x00080000#32)
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_arena_garbage ag') { vs with arena := ar' } m' := by
  dsimp only
  let h' := h.set_arena_garbage ag'
  let ar' := vs.arena.set cr.toNat (vs.arena[cr.toNat]?.getD 0#32 ||| 0x00080000#32)
  let vs' : ArrVals := { vs with arena := ar' }
  have hcfg : h.CfgEq h' := rfl
  have har_len : vs.arena.length = h.arena_cap.toNat := hs.lens .arena (by decide)
  have hal_le : h.arena_len.toNat ≤ vs.arena.length := by
    rw [har_len]; exact hs.bounds.arena_len_le
  have hmark := arenaClausesInv_markGarb hal_le hs.wit.arena hcr
  have hnd' : ArenaVarsNodup h.arena_len.toNat ar' := hmark.2.2.1 hs.nodup
  have hrefs' : ∀ r ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
      r ∈ arenaClauseRefs ar' h.arena_len.toNat := by
    have hre : arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat :=
      hmark.1
    rw [hre]; exact hs.refs_mono
  have hmw' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode ar' vs.watch_vec vs.watch_stk := by
    have hmw := hs.wit.watches
    unfold ModeWatchesInv at hmw ⊢
    rw [ite_eq_right_iff.mpr (fun hd => absurd hd hs.dense)] at hmw ⊢
    refine ⟨hmw.layout, fun l hl => ?_⟩
    have hent : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
      rw [CNF.entails_def]; exact fun _ h => h
    exact denseWatchSliceOk_mono hent (Nat.le_refl _) (fun r hr => hmark.1 ▸ hr)
      (fun _ _ => rfl) (hmw.slices l hl)
  have hl' : ArrLensOk h' elimVarArrs vs' := fun a ha => by
    cases a <;> first
      | exact hs.lens _ ha
      | (change ar'.length = h.arena_cap.toNat; rw [List.length_set]; exact har_len)
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
      hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound rfl rfl rfl rfl rfl rfl
      hmark.2.1 hmw' (arenaLargeSrchOk_markGarb hal_le hs.wit.arena hcr hs.wit.srch_ok)
  have hfr' : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg, hs.frame.cur_vars, hs.frame.min_clr_len, hs.frame.delayed_len,
     hs.frame.d_cur, hs.frame.d_val, hs.frame.extend_len_le, hs.frame.tmp_len_le,
     hs.frame.fuel_le, hs.frame.dense_mode, hs.frame.cur_level_zero,
     hs.frame.first_reducible⟩
  have hb' : DenseHdrBounds h' :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hs.bounds.wlen_le, hs.bounds.trail_end_le, hs.bounds.propagated_le⟩
  have hcap' : ElimCapBounds h' :=
    ⟨hs.cap.scratch_cap_lt, hs.cap.extend_cap_lt, hs.cap.extend_len_le, hs.cap.tmp_len_le⟩
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' := by
    rw [← ArrSet.congr_hdr hcfg, ← hF hp h h' hcfg,
      ArrSet.carve (h := h) (vs := vs') evPureArrs evPureArrs_sub
        elimVarArrs_nodup evPureArrs_nodup,
      ev_rest_congr (sub := evPureArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact ev_sep_carve3.mpr hm'
  exact ⟨hfr', hb', hcap', hl', hw', hs.lm, hs.tmk, hnd', hrefs', hs.dense, hs.gu23, hmem'⟩

public theorem elimVar_clear_pure_watches {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {lit : Nat} (hlit : lit < 2 * h.cur_vars.toNat)
    {wstk' : List (BitVec 32)} (hwsl : wstk'.length = h.wcap.toNat)
    (hoth : ∀ idx < h.wcap.toNat,
      (idx < watchOff vs.watch_vec lit ∨
        watchOff vs.watch_vec lit + watchSize vs.watch_vec lit ≤ idx) →
      wstk'[idx]? = vs.watch_stk[idx]?)
    {wu' : BitVec 64}
    (hm' : (Eq ((h.set_wusable wu').At hp) ⋆ (array (t := i32) h.arena vs.arena ⋆
      (array (t := i32) h.watch_vec (vs.watch_vec.set (2 * lit + 1) 0#32) ⋆
        (array (t := i32) h.watch_stk wstk' ⋆
          (ArrSet h (elimVarArrs.filter (· ∉ evPureArrs)) vs ⋆ (F hp h ⋆ R)))))) m') :
    let wvec' := vs.watch_vec.set (2 * lit + 1) 0#32
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_wusable wu')
      { vs with watch_vec := wvec', watch_stk := wstk' } m' := by
  dsimp only
  let h' := h.set_wusable wu'
  let wvec' := vs.watch_vec.set (2 * lit + 1) 0#32
  let vs' : ArrVals := { vs with watch_vec := wvec', watch_stk := wstk' }
  have hcfg : h.CfgEq h' := rfl
  have hwvl : vs.watch_vec.length = 4 * h.max_vars.toNat := hs.lens .watch_vec (by decide)
  have hwsl0 : vs.watch_stk.length = h.wcap.toNat := hs.lens .watch_stk (by decide)
  have hcv := hs.bounds.cur_vars_le
  have hdw := elimVar_dense_watches hs
  have hdw' := denseWatchesInv_clear_lit hdw hlit (by omega) fun idx ho => by
    by_cases hlt : idx < h.wcap.toNat
    · exact hoth idx hlt ho
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hmw' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena wvec' wstk' := by
    unfold ModeWatchesInv
    rw [ite_eq_right_iff.mpr (fun hd => absurd hd hs.dense)]
    exact hdw'
  have hl' : ArrLensOk h' elimVarArrs vs' := fun a ha => by
    cases a <;> first
      | exact hs.lens _ ha
      | (change wvec'.length = 4 * h.max_vars.toNat; rw [List.length_set]; exact hwvl)
      | exact hwsl
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
      hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound rfl rfl rfl rfl rfl rfl
      hs.wit.arena hmw' hs.wit.srch_ok
  have hfr' : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg, hs.frame.cur_vars, hs.frame.min_clr_len, hs.frame.delayed_len,
     hs.frame.d_cur, hs.frame.d_val, hs.frame.extend_len_le, hs.frame.tmp_len_le,
     hs.frame.fuel_le, hs.frame.dense_mode, hs.frame.cur_level_zero,
     hs.frame.first_reducible⟩
  have hb' : DenseHdrBounds h' :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hs.bounds.wlen_le, hs.bounds.trail_end_le, hs.bounds.propagated_le⟩
  have hcap' : ElimCapBounds h' :=
    ⟨hs.cap.scratch_cap_lt, hs.cap.extend_cap_lt, hs.cap.extend_len_le, hs.cap.tmp_len_le⟩
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' := by
    rw [← ArrSet.congr_hdr hcfg, ← hF hp h h' hcfg,
      ArrSet.carve (h := h) (vs := vs') evPureArrs evPureArrs_sub
        elimVarArrs_nodup evPureArrs_nodup,
      ev_rest_congr (sub := evPureArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact ev_sep_carve3.mpr hm'
  exact ⟨hfr', hb', hcap', hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono, hs.dense,
    hs.gu23, hmem'⟩

/-! ## 3. First-Half Callee Transition Bridges on `ElimVarInv` -/

public theorem elimVar_call_collect {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp out_ptr : BitVec 64} {lit cap : BitVec 32}
    {out_off : Nat} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i32] → Expr Val Cont [i64]}
    (hCol : Γ.Has "kissat_bve_collect_occurrences" bveCollectOccurrencesSpec)
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hout : out_ptr = h.scratch_buf + BitVec.ofNat 64 (4 * out_off))
    (hbd : out_off + cap.toNat ≤ h.scratch_cap.toNat)
    (hhi_bd : 2048 ≤ h.scratch_cap.toNat → out_off + cap.toNat ≤ bveHeapIdx h)
    (hval0 : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    (hhi_ok : 2048 ≤ h.scratch_cap.toNat →
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hK : ∀ (r : BitVec 32) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      h.CfgEq h' → h'.arena_len = h.arena_len → h'.cur_vars = h.cur_vars →
      h'.scratch_cap = h.scratch_cap → vs'.values = vs.values →
      (∀ i < h.scratch_cap.toNat, (i < out_off ∨ out_off + cap.toNat ≤ i) →
        (2048 ≤ h.scratch_cap.toNat → i ≠ bveHeapIdx h) →
        vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
      (2048 ≤ h.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (r = 0xFFFFFFFF#32 ∨
        (r.toNat ≤ cap.toNat ∧
          ∀ i < r.toNat,
            BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena lit.toNat
              (vs'.scratch_buf[out_off + i]?.getD 0#32))) →
      vs'.arena = vs.arena → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i64, i32]) "kissat_bve_collect_occurrences"
      (Arg.var hp, Arg.var lit, Arg.var out_ptr, Arg.var cap, ()) k) m := by
  refine wp_call_of_spec _ _ (hCol (hp, lit, out_ptr, cap, ()) m _ _ ?_)
  dsimp only [bveCollectOccurrencesSpec, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) bveCollectArrs ev_collect_sub
    elimVarArrs_nodup ev_collect_nodup] at hm_c
  refine ⟨h, F_cur, vs, out_off, ArrSet h (elimVarArrs.filter (· ∉ bveCollectArrs)) vs ⋆ F hp h ⋆ R,
    hs.bounds, hs.cap.scratch_cap_lt, fun a ha => hs.lens a (ev_collect_sub ha),
    hs.wit.arena, hs.wit.srch_ok, hs.nodup, hs.wit.watches, hlit, hout, hbd,
    hhi_bd, hval0, hhi_ok,
    by rw [show (Eq (h.At hp) ⋆ ArrSet h bveCollectArrs vs ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ bveCollectArrs)) vs ⋆ F hp h ⋆ R)) =
      (Eq (h.At hp) ⋆ (ArrSet h bveCollectArrs vs ⋆
        ArrSet h (elimVarArrs.filter (· ∉ bveCollectArrs)) vs) ⋆ F hp h ⋆ R) by ac_rfl]; exact hm_c,
    fun r wu' nb' vs' m' hl' hval' har' _ _ _ hmw' hpres' hhi' hent hm' => ?_⟩
  let h' : FullHdr := (h.set_wusable wu').set_num_binary nb'
  have hcfg : h.CfgEq h' := rfl
  let vsU : ArrVals := evMergeArrVals bveCollectArrs vs' vs
  have hlU : ArrLensOk h' elimVarArrs vsU := fun a ha => by
    by_cases hm : a ∈ bveCollectArrs
    · simp only [vsU, evMergeArrVals_mem hm]; exact hl' a hm
    · simp only [vsU, evMergeArrVals_not_mem hm, expectedArrLen_congr_hdr hcfg]
      exact hs.lens a ha
  have hvalU : vsU.values = vs.values := by
    have : vsU.values = vs'.values := evMergeArrVals_mem (a := .values) (by decide)
    rw [this, hval']
  have harU : vsU.arena = vs.arena := by
    have : vsU.arena = vs'.arena := evMergeArrVals_mem (a := .arena) (by decide)
    rw [this, har']
  have hscrU : vsU.scratch_buf = vs'.scratch_buf :=
    evMergeArrVals_mem (a := .scratch_buf) (by decide)
  have hwU : CoreWitnessInv F0 F_cur h' vsU := by
    have hwvU : vsU.watch_vec = vs'.watch_vec := evMergeArrVals_mem (a := .watch_vec) (by decide)
    have hwsU : vsU.watch_stk = vs'.watch_stk := evMergeArrVals_mem (a := .watch_stk) (by decide)
    have hmwU : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
        h'.dense_mode vsU.arena vsU.watch_vec vsU.watch_stk := by
      dsimp only [h', FullHdr.set_wusable, FullHdr.set_num_binary] at hmw' ⊢
      rw [harU, hwvU, hwsU, ← har']
      exact hmw'
    exact coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
      hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound hvalU
      (evMergeArrVals_not_mem (a := .level) (by decide))
      (evMergeArrVals_not_mem (a := .reason) (by decide))
      (evMergeArrVals_not_mem (a := .trail) (by decide))
      (evMergeArrVals_not_mem (a := .trail_pos) (by decide))
      (evMergeArrVals_not_mem (a := .frame_trail) (by decide))
      (harU ▸ hs.wit.arena) hmwU (harU ▸ hs.wit.srch_ok)
  have hlmU : LitMarksClear h'.max_vars.toNat vsU.lit_mark := by
    have : vsU.lit_mark = vs.lit_mark := evMergeArrVals_not_mem (a := .lit_mark) (by decide)
    rw [this]; exact hs.lm
  have htmkU : TmkZeroArr vsU.tarjan_mark h'.cur_vars.toNat := by
    have : vsU.tarjan_mark = vs.tarjan_mark :=
      evMergeArrVals_not_mem (a := .tarjan_mark) (by decide)
    rw [this]; exact hs.tmk
  have hfrU : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg.trans hcfg, hs.frame.cur_vars, hs.frame.min_clr_len, hs.frame.delayed_len,
     hs.frame.d_cur, hs.frame.d_val, hs.frame.extend_len_le, hs.frame.tmp_len_le,
     hs.frame.fuel_le, hs.frame.dense_mode, hs.frame.cur_level_zero,
     hs.frame.first_reducible⟩
  have hbU : DenseHdrBounds h' :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hs.bounds.wlen_le, hs.bounds.trail_end_le, hs.bounds.propagated_le⟩
  have hcapU : ElimCapBounds h' :=
    ⟨hs.cap.scratch_cap_lt, hs.cap.extend_cap_lt, hs.cap.extend_len_le, hs.cap.tmp_len_le⟩
  have hmemU : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vsU ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (vs := vsU) bveCollectArrs ev_collect_sub
      elimVarArrs_nodup ev_collect_nodup]
    have h1 : ArrSet h' bveCollectArrs vsU = ArrSet h' bveCollectArrs vs' :=
      ArrSet.congr_vals fun a ha => evMergeArrVals_mem ha
    have h2 : ArrSet h' (elimVarArrs.filter (· ∉ bveCollectArrs)) vsU =
        ArrSet h (elimVarArrs.filter (· ∉ bveCollectArrs)) vs := by
      rw [ArrSet.congr_hdr hcfg.symm]
      exact ArrSet.congr_vals fun a ha =>
        evMergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1, h2, ← hF hp h h' hcfg]
    rw [show (Eq (h'.At hp) ⋆ (ArrSet h' bveCollectArrs vs' ⋆
      ArrSet h (elimVarArrs.filter (· ∉ bveCollectArrs)) vs) ⋆ F hp h ⋆ R) =
      (Eq (h'.At hp) ⋆ ArrSet h' bveCollectArrs vs' ⋆
        (ArrSet h (elimVarArrs.filter (· ∉ bveCollectArrs)) vs ⋆ F hp h ⋆ R)) by ac_rfl]
    exact hm'
  have hguU : vsU.glue_used = vs.glue_used := evMergeArrVals_not_mem (a := .glue_used) (by decide)
  exact hK r h' vsU m'
    ⟨hfrU, hbU, hcapU, hlU, hwU, hlmU, htmkU, harU ▸ hs.nodup,
     harU ▸ hs.refs_mono, hs.dense, hguU ▸ hs.gu23, hmemU⟩
    hcfg rfl rfl rfl hvalU (fun i hi hnr hnb => by rw [hscrU]; exact hpres' i hi hnr hnb)
    (fun hsc => by rw [hscrU]; exact hhi' hsc)
    (har' ▸ hscrU ▸ hent) harU

public theorem elimVar_call_remove_bin {Γ : Env} {F : ElimExtraFrame}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {ot plit : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [] → Expr Val Cont [i64]}
    (hRem : Γ.Has "kissat_remove_binary_watch" (removeBinaryWatchSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hne : ot ≠ plit) (hplit : plit.toNat < 2 * h.cur_vars.toNat)
    (hK : ∀ (wu' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_wusable wu') vs' m' →
      vs'.arena = vs.arena →
      vs'.flags = vs.flags →
      vs'.values = vs.values →
      vs'.scratch_buf = vs.scratch_buf →
      watchOff vs'.watch_vec plit.toNat = watchOff vs.watch_vec plit.toNat →
      watchSize vs'.watch_vec plit.toNat = watchSize vs.watch_vec plit.toNat →
      (∀ idx < h.wcap.toNat,
        watchOff vs.watch_vec plit.toNat ≤ idx →
        idx < watchOff vs.watch_vec plit.toNat + watchSize vs.watch_vec plit.toNat →
        vs'.watch_stk[idx]? = vs.watch_stk[idx]?) →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) "kissat_remove_binary_watch"
      (Arg.var hp, Arg.var ot, Arg.var plit, ()) k) m := by
  refine wp_call_of_spec _ _ (hRem (hp, ot, plit, ()) m _ _ ?_)
  dsimp only [removeBinaryWatchSpecWith, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) evRemBinArrs evRemBinArrs_sub
    elimVarArrs_nodup evRemBinArrs_nodup] at hm_c
  have hdw := elimVar_dense_watches hs
  refine ⟨h, vs.watch_vec, vs.watch_stk, ArrSet h (elimVarArrs.filter (· ∉ evRemBinArrs)) vs ⋆ R,
    hs.bounds.max_vars_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le, hs.bounds.wlen_le,
    hs.lens .watch_vec (by decide), hs.lens .watch_stk (by decide), hdw.layout,
    ev_sep_carve2_f.mp hm_c,
    fun wu' wvec' wstk' m' hwvl hwsl _ _ hoth hstk hmw_pres hm' => ?_⟩
  let h' := h.set_wusable wu'
  let vs' : ArrVals := { vs with watch_vec := wvec', watch_stk := wstk' }
  have hcfg : h.CfgEq h' := rfl
  have hl' : ArrLensOk h' elimVarArrs vs' := fun a ha => by
    cases a <;> first | exact hs.lens _ ha | exact hwvl | exact hwsl
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
      hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound rfl rfl rfl rfl rfl rfl
      hs.wit.arena (hmw_pres F_cur h.arena_len.toNat vs.arena hs.wit.watches) hs.wit.srch_ok
  have hfr' : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg, hs.frame.cur_vars, hs.frame.min_clr_len, hs.frame.delayed_len,
     hs.frame.d_cur, hs.frame.d_val, hs.frame.extend_len_le, hs.frame.tmp_len_le,
     hs.frame.fuel_le, hs.frame.dense_mode, hs.frame.cur_level_zero,
     hs.frame.first_reducible⟩
  have hb' : DenseHdrBounds h' :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hs.bounds.wlen_le, hs.bounds.trail_end_le, hs.bounds.propagated_le⟩
  have hcap' : ElimCapBounds h' :=
    ⟨hs.cap.scratch_cap_lt, hs.cap.extend_cap_lt, hs.cap.extend_len_le, hs.cap.tmp_len_le⟩
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' := by
    rw [← ArrSet.congr_hdr hcfg,
      ArrSet.carve (h := h) (vs := vs') evRemBinArrs evRemBinArrs_sub
        elimVarArrs_nodup evRemBinArrs_nodup,
      ev_rest_congr (sub := evRemBinArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact ev_sep_carve2_f.mpr hm'
  have hne_nat : plit.toNat ≠ ot.toNat := fun heq => hne (BitVec.eq_of_toNat_eq heq.symm)
  have hps := hoth plit.toNat hplit hne_nat
  refine hK wu' vs' m'
    ⟨hfr', hb', hcap', hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono, hs.dense,
     hs.gu23, hmem'⟩
    rfl rfl rfl rfl hps.1 hps.2 fun idx hidx hlo hhi => ?_
  refine hstk idx hidx fun hot_lt => ?_
  by_cases hpos_ot : 0 < watchSize vs.watch_vec ot.toNat
  · have hdisj := hdw.layout.disjoint plit.toNat ot.toNat hplit hot_lt hne_nat (by omega) hpos_ot
    omega
  · omega

public theorem elimVar_call_extend_need {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {off cnt : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hNeed : Γ.Has "kissat_bve_extend_need" bveExtendNeedSpec)
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hbd : off.toNat + cnt.toNat ≤ h.scratch_cap.toNat)
    (hit : ∀ i < cnt.toNat,
      BveWeakItemOk h.cur_vars.toNat h.arena_len.toNat vs.arena
        (vs.scratch_buf[off.toNat + i]?.getD 0#32))
    (hK : ∀ r : BitVec 64, wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) "kissat_bve_extend_need"
      (Arg.var hp, Arg.var off, Arg.var cnt, ()) k) m := by
  refine wp_call_of_spec _ _ (hNeed (hp, off, cnt, ()) m _ _ ?_)
  dsimp only [bveExtendNeedSpec, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) evExtNeedArrs evExtNeedArrs_sub
    elimVarArrs_nodup evExtNeedArrs_nodup] at hm_c
  refine ⟨h, vs.arena, vs.scratch_buf,
    ArrSet h (elimVarArrs.filter (· ∉ evExtNeedArrs)) vs ⋆ F hp h ⋆ R,
    ⟨hs.bounds.arena_cap_lt, hs.cap.scratch_cap_lt,
     hs.lens .arena (by decide), hs.lens .scratch_buf (by decide)⟩,
    hbd, fun i hi => ?_, ev_sep_carve2_spec.mp hm_c, hK⟩
  have hw := hit i hi
  unfold BveWeakItemOk at hw
  by_cases hbin : (vs.scratch_buf[off.toNat + i]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32
  · exact Or.inl hbin
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hbin)] at hw
    have hwf := hs.wit.arena.refs_wf _ hw
    have hal := hs.bounds.arena_len_le
    exact Or.inr (by have := hwf.2.2.1; omega)

public theorem elimVar_call_deactivate {Γ : Env} {F : ElimExtraFrame}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {v flg : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [] → Expr Val Cont [i64]}
    (hDeact : Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hv : v.toNat < h.cur_vars.toNat)
    (hK : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      vs'.arena = vs.arena → h'.arena_len = h.arena_len →
      vs'.scratch_buf = vs.scratch_buf → h'.cur_vars = h.cur_vars →
      h'.scratch_cap = h.scratch_cap → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) "kissat_deactivate_variable"
      (Arg.var hp, Arg.var v, Arg.var flg, ()) k) m := by
  refine wp_call_of_spec _ _ (hDeact (hp, v, flg, ()) m _ _ ?_)
  dsimp only [deactivateVariableSpecWith, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) evDeactArrs evDeactArrs_sub
    elimVarArrs_nodup evDeactArrs_nodup] at hm_c
  have hmv := hs.bounds.max_vars_lt; unfold dimacsBound at hmv
  have hcv := hs.bounds.cur_vars_le
  have hl_val : vs.values.length = 2 * h.max_vars.toNat := hs.lens .values (by decide)
  have hl_fl : vs.flags.length = h.max_vars.toNat := hs.lens .flags (by decide)
  have hl_qp : vs.q_prev.length = h.max_vars.toNat := hs.lens .q_prev (by decide)
  have hl_qn : vs.q_next.length = h.max_vars.toNat := hs.lens .q_next (by decide)
  have hl_qs : vs.q_stamp.length = h.max_vars.toNat := hs.lens .q_stamp (by decide)
  have hl_hp : vs.heap.length = h.max_vars.toNat := hs.lens .heap (by decide)
  have hl_ps : vs.pos.length = h.max_vars.toNat := hs.lens .pos (by decide)
  have hl_sc : vs.score.length = h.max_vars.toNat := hs.lens .score (by decide)
  refine ⟨h, vs.values, vs.flags, vs.q_prev, vs.q_next, vs.q_stamp, vs.heap, vs.pos, vs.score,
    ArrSet h (elimVarArrs.filter (· ∉ evDeactArrs)) vs ⋆ R,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    ev_sep_carve8_deact.mp hm_c, ?_⟩
  rw [ite_eq_right_iff.mpr (fun hle => by omega)]
  intro u qsi qss qf ql hl fl' qp' qn' hp' ps' m' hfl' hqp' hqn' hhp' hps' hm'
  let h' := (((((h.set_unassigned u).set_q_search_idx qsi).set_q_search_stamp qss).set_q_first
    qf).set_q_last ql).set_heap_len hl
  let vs' : ArrVals :=
    { vs with flags := fl', q_prev := qp', q_next := qn', heap := hp', pos := ps' }
  have hcfg : h.CfgEq h' := rfl
  have hl' : ArrLensOk h' elimVarArrs vs' := fun a ha => by
    cases a <;> first
      | exact hs.lens _ ha
      | exact hfl'.trans hl_fl
      | exact hqp'.trans hl_qp
      | exact hqn'.trans hl_qn
      | exact hhp'.trans hl_hp
      | exact hps'.trans hl_ps
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hfr' : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg, hs.frame.cur_vars, hs.frame.min_clr_len, hs.frame.delayed_len,
     hs.frame.d_cur, hs.frame.d_val, hs.frame.extend_len_le, hs.frame.tmp_len_le,
     hs.frame.fuel_le, hs.frame.dense_mode, hs.frame.cur_level_zero,
     hs.frame.first_reducible⟩
  have hb' : DenseHdrBounds h' :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hs.bounds.wlen_le, hs.bounds.trail_end_le, hs.bounds.propagated_le⟩
  have hcap' : ElimCapBounds h' :=
    ⟨hs.cap.scratch_cap_lt, hs.cap.extend_cap_lt, hs.cap.extend_len_le, hs.cap.tmp_len_le⟩
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' := by
    rw [← ArrSet.congr_hdr hcfg,
      ArrSet.carve (h := h) (vs := vs') evDeactArrs evDeactArrs_sub
        elimVarArrs_nodup evDeactArrs_nodup,
      ev_rest_congr (sub := evDeactArrs) (vs := vs) (vs' := vs') (fun a ha => by
        cases a <;> first | rfl | exact absurd (by decide) ha)]
    exact ev_sep_carve8_deact.mpr hm'
  exact hK h' vs' m'
    ⟨hfr', hb', hcap', hl', hw', hs.lm, hs.tmk, hs.nodup, hs.refs_mono, hs.dense,
     hs.gu23, hmem'⟩
    rfl rfl rfl rfl rfl

public theorem elimVar_call_weaken_unit {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {blk off cnt : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [.bool] → Expr Val Cont [i64]}
    (hWU : Γ.Has "kissat_bve_weaken_unit" (bveWeakenUnitSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hblk : blk.toNat < 2 * h.cur_vars.toNat)
    (hscr_min : 1060 ≤ h.scratch_cap.toNat)
    (hbd : off.toNat + cnt.toNat ≤ h.scratch_cap.toNat)
    (hhi_bd : off.toNat + cnt.toNat ≤ bveHeapIdx h)
    (hhi_ok : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hit : ∀ i < cnt.toNat,
      BveWeakItemOk h.cur_vars.toNat h.arena_len.toNat vs.arena
        (vs.scratch_buf[off.toNat + i]?.getD 0#32))
    (hK : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) →
      (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
      h'.cur_vars = h.cur_vars → h'.scratch_cap = h.scratch_cap →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32]) "kissat_bve_weaken_unit"
      (Arg.var hp, Arg.var blk, Arg.var off, Arg.var cnt, ()) k) m := by
  refine wp_call_of_spec _ _ (hWU (hp, blk, off, cnt, ()) m _ _ ?_)
  dsimp only [bveWeakenUnitSpecWith, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) bveWeakenUnitArrs ev_weakenUnit_sub
    elimVarArrs_nodup bveWeakenUnitArrs_nodup] at hm_c
  refine ⟨h, F_cur, vs, ArrSet h (elimVarArrs.filter (· ∉ bveWeakenUnitArrs)) vs ⋆ R,
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.cap.scratch_cap_lt,
     hscr_min, hs.bounds.cur_vars_le, hs.bounds.arena_len_le, hs.bounds.wlen_le,
     hs.cap.extend_cap_lt, hs.cap.extend_len_le⟩,
    fun a ha => hs.lens a (ev_weakenUnit_sub ha), hs.wit.arena, hs.wit.srch_ok, hs.nodup,
    hs.wit.watches, hblk, hbd, hhi_bd, hhi_ok, hit, ev_sep_carve_sub.mp hm_c,
    fun ok h' vs' m' hfr' hl' hval' _qs' _sc' hscr' hhi' ha' hsrch' hnd' hmw' hrefs' hm' => ?_⟩
  let vsU := evMergeArrVals bveWeakenUnitArrs vs' vs
  have hlU : ArrLensOk h' elimVarArrs vsU := fun a ha => by
    by_cases hm : a ∈ bveWeakenUnitArrs
    · simp only [vsU, evMergeArrVals_mem hm]; exact hl' a hm
    · simp only [vsU, evMergeArrVals_not_mem hm, expectedArrLen_congr_hdr hfr'.cfg]
      exact hs.lens a ha
  have hmemU : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vsU ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (vs := vsU) bveWeakenUnitArrs ev_weakenUnit_sub
      elimVarArrs_nodup bveWeakenUnitArrs_nodup]
    have h1 : ArrSet h' bveWeakenUnitArrs vsU = ArrSet h' bveWeakenUnitArrs vs' :=
      ArrSet.congr_vals fun a ha => evMergeArrVals_mem ha
    have h2 : ArrSet h' (elimVarArrs.filter (· ∉ bveWeakenUnitArrs)) vsU =
        ArrSet h (elimVarArrs.filter (· ∉ bveWeakenUnitArrs)) vs := by
      rw [ArrSet.congr_hdr hfr'.cfg.symm]
      exact ArrSet.congr_vals fun a ha =>
        evMergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1, h2]; exact ev_sep_carve_sub.mpr hm'
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr'.cfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hfr'.cfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hfr'.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr'.cfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr'.cfg
  have harU : vsU.arena = vs'.arena := evMergeArrVals_mem (a := .arena) (by decide)
  have hscrU : vsU.scratch_buf = vs'.scratch_buf :=
    evMergeArrVals_mem (a := .scratch_buf) (by decide)
  have hlmU : LitMarksClear h'.max_vars.toNat vsU.lit_mark := by
    have : vsU.lit_mark = vs.lit_mark := evMergeArrVals_not_mem (a := .lit_mark) (by decide)
    rw [this, hmv]; exact hs.lm
  have htmkU : TmkZeroArr vsU.tarjan_mark h'.cur_vars.toNat := by
    have : vsU.tarjan_mark = vs.tarjan_mark :=
      evMergeArrVals_not_mem (a := .tarjan_mark) (by decide)
    rw [this, hfr'.cur_vars]; exact hs.tmk
  have hvalU : vsU.values = vs.values := by
    have : vsU.values = vs'.values := evMergeArrVals_mem (a := .values) (by decide)
    rw [this, hval']
  have hwU : CoreWitnessInv F0 F_cur h' vsU := by
    have hwvU : vsU.watch_vec = vs'.watch_vec := evMergeArrVals_mem (a := .watch_vec) (by decide)
    have hwsU : vsU.watch_stk = vs'.watch_stk := evMergeArrVals_mem (a := .watch_stk) (by decide)
    exact coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero hfr'.cur_vars
      (hfr'.cur_level.trans hs.frame.cur_level_zero) hfr'.trail_end
      (by rw [hfr'.inconsistent]; exact hs.wit.inconsistent_sound)
      hvalU
      (evMergeArrVals_not_mem (a := .level) (by decide))
      (evMergeArrVals_not_mem (a := .reason) (by decide))
      (evMergeArrVals_not_mem (a := .trail) (by decide))
      (evMergeArrVals_not_mem (a := .trail_pos) (by decide))
      (evMergeArrVals_not_mem (a := .frame_trail) (by decide))
      (harU ▸ ha') (harU ▸ hwvU ▸ hwsU ▸ hmw') (harU ▸ hsrch')
  have hfrU : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg.trans hfr'.cfg, hfr'.cur_vars.trans hs.frame.cur_vars,
     hfr'.min_clr_len.trans hs.frame.min_clr_len, hfr'.delayed_len.trans hs.frame.delayed_len,
     hfr'.d_cur.trans hs.frame.d_cur, hfr'.d_val.trans hs.frame.d_val,
     hfr'.extend_len_le, by rw [hfr'.tmp_len, hmv]; exact hs.frame.tmp_len_le,
     by rw [hfr'.fuel]; exact hs.frame.fuel_le,
     hfr'.dense_mode.trans hs.frame.dense_mode, hfr'.cur_level.trans hs.frame.cur_level_zero,
     hfr'.first_reducible.trans hs.frame.first_reducible⟩
  have hbU : DenseHdrBounds h' :=
    ⟨by rw [hmv]; exact hs.bounds.max_vars_lt, by rw [hac]; exact hs.bounds.arena_cap_lt,
     by rw [hwc]; exact hs.bounds.wcap_lt, by rw [hfr'.cur_vars, hmv]; exact hs.bounds.cur_vars_le,
     by rw [hfr'.arena_len, hac]; exact hs.bounds.arena_len_le,
     by rw [hfr'.wlen, hwc]; exact hs.bounds.wlen_le,
     by rw [hfr'.trail_end, hfr'.cur_vars]; exact hs.bounds.trail_end_le,
     by rw [hfr'.propagated, hfr'.trail_end]; exact hs.bounds.propagated_le⟩
  have hcapU : ElimCapBounds h' :=
    ⟨by rw [hsc]; exact hs.cap.scratch_cap_lt, by rw [hec]; exact hs.cap.extend_cap_lt,
     hfr'.extend_len_le, by rw [hfr'.tmp_len, hmv]; exact hs.cap.tmp_len_le⟩
  have hguU : vsU.glue_used = vs.glue_used := evMergeArrVals_not_mem (a := .glue_used) (by decide)
  exact hK ok h' vsU m'
    ⟨hfrU, hbU, hcapU, hlU, hwU, hlmU, htmkU, harU ▸ hnd',
     by rw [harU, hrefs']; exact hs.refs_mono,
     by rw [hfr'.dense_mode]; exact hs.dense, hguU ▸ hs.gu23, hmemU⟩ (hscrU ▸ hscr') (hscrU ▸ hhi')
    (by rw [harU]; exact hrefs') hfr'.cur_vars hsc

public theorem elimVar_call_weaken_clauses {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {blk off cnt : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [.bool] → Expr Val Cont [i64]}
    (hWC : Γ.Has "kissat_bve_weaken_clauses" (bveWeakenClausesSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hblk : blk.toNat < 2 * h.cur_vars.toNat)
    (hscr_min : 1060 ≤ h.scratch_cap.toNat)
    (hbd : off.toNat + cnt.toNat ≤ h.scratch_cap.toNat)
    (hhi_bd : off.toNat + cnt.toNat ≤ bveHeapIdx h)
    (hhi_ok : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hit : ∀ i < cnt.toNat,
      BveWeakItemOk h.cur_vars.toNat h.arena_len.toNat vs.arena
        (vs.scratch_buf[off.toNat + i]?.getD 0#32))
    (hK : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) →
      (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
      h'.cur_vars = h.cur_vars → h'.scratch_cap = h.scratch_cap →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32]) "kissat_bve_weaken_clauses"
      (Arg.var hp, Arg.var blk, Arg.var off, Arg.var cnt, ()) k) m := by
  refine wp_call_of_spec _ _ (hWC (hp, blk, off, cnt, ()) m _ _ ?_)
  dsimp only [bveWeakenClausesSpecWith, vals, Arg.val]
  have hm_c := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) bveWeakenArrs ev_weaken_sub
    elimVarArrs_nodup bveWeakenArrs_nodup] at hm_c
  refine ⟨h, F_cur, vs, ArrSet h (elimVarArrs.filter (· ∉ bveWeakenArrs)) vs ⋆ R,
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.cap.scratch_cap_lt,
     hscr_min, hs.bounds.cur_vars_le, hs.bounds.arena_len_le, hs.bounds.wlen_le,
     hs.cap.extend_cap_lt, hs.cap.extend_len_le⟩,
    fun a ha => hs.lens a (ev_weaken_sub ha), hs.wit.arena, hs.wit.srch_ok, hs.nodup,
    hs.wit.watches, hblk, hbd, hhi_bd, hhi_ok, hit, ev_sep_carve_sub.mp hm_c,
    fun ok h' vs' m' hfr' hl' hval' hlvl' _qs' _sc' hscr' hhi' ha' hsrch' hnd' hmw' hrefs'
        hm' => ?_⟩
  let vsU := evMergeArrVals bveWeakenArrs vs' vs
  have hlU : ArrLensOk h' elimVarArrs vsU := fun a ha => by
    by_cases hm : a ∈ bveWeakenArrs
    · simp only [vsU, evMergeArrVals_mem hm]; exact hl' a hm
    · simp only [vsU, evMergeArrVals_not_mem hm, expectedArrLen_congr_hdr hfr'.cfg]
      exact hs.lens a ha
  have hmemU : (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vsU ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (vs := vsU) bveWeakenArrs ev_weaken_sub
      elimVarArrs_nodup bveWeakenArrs_nodup]
    have h1 : ArrSet h' bveWeakenArrs vsU = ArrSet h' bveWeakenArrs vs' :=
      ArrSet.congr_vals fun a ha => evMergeArrVals_mem ha
    have h2 : ArrSet h' (elimVarArrs.filter (· ∉ bveWeakenArrs)) vsU =
        ArrSet h (elimVarArrs.filter (· ∉ bveWeakenArrs)) vs := by
      rw [ArrSet.congr_hdr hfr'.cfg.symm]
      exact ArrSet.congr_vals fun a ha =>
        evMergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1, h2]; exact ev_sep_carve_sub.mpr hm'
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr'.cfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hfr'.cfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hfr'.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr'.cfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr'.cfg
  have harU : vsU.arena = vs'.arena := evMergeArrVals_mem (a := .arena) (by decide)
  have hscrU : vsU.scratch_buf = vs'.scratch_buf :=
    evMergeArrVals_mem (a := .scratch_buf) (by decide)
  have hvalU : vsU.values = vs.values := by
    have : vsU.values = vs'.values := evMergeArrVals_mem (a := .values) (by decide)
    rw [this, hval']
  have hlvlU : vsU.level = vs.level := by
    have : vsU.level = vs'.level := evMergeArrVals_mem (a := .level) (by decide)
    rw [this, hlvl']
  have hlmU : LitMarksClear h'.max_vars.toNat vsU.lit_mark := by
    have : vsU.lit_mark = vs.lit_mark := evMergeArrVals_not_mem (a := .lit_mark) (by decide)
    rw [this, hmv]; exact hs.lm
  have htmkU : TmkZeroArr vsU.tarjan_mark h'.cur_vars.toNat := by
    have : vsU.tarjan_mark = vs.tarjan_mark :=
      evMergeArrVals_not_mem (a := .tarjan_mark) (by decide)
    rw [this, hfr'.cur_vars]; exact hs.tmk
  have hwU : CoreWitnessInv F0 F_cur h' vsU := by
    have hwvU : vsU.watch_vec = vs'.watch_vec := evMergeArrVals_mem (a := .watch_vec) (by decide)
    have hwsU : vsU.watch_stk = vs'.watch_stk := evMergeArrVals_mem (a := .watch_stk) (by decide)
    exact coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero hfr'.cur_vars
      (hfr'.cur_level.trans hs.frame.cur_level_zero) hfr'.trail_end
      (by rw [hfr'.inconsistent]; exact hs.wit.inconsistent_sound)
      hvalU hlvlU
      (evMergeArrVals_not_mem (a := .reason) (by decide))
      (evMergeArrVals_not_mem (a := .trail) (by decide))
      (evMergeArrVals_not_mem (a := .trail_pos) (by decide))
      (evMergeArrVals_not_mem (a := .frame_trail) (by decide))
      (harU ▸ ha') (harU ▸ hwvU ▸ hwsU ▸ hmw') (harU ▸ hsrch')
  have hfrU : ElimVarFrame h0 h' :=
    ⟨hs.frame.cfg.trans hfr'.cfg, hfr'.cur_vars.trans hs.frame.cur_vars,
     hfr'.min_clr_len.trans hs.frame.min_clr_len, hfr'.delayed_len.trans hs.frame.delayed_len,
     hfr'.d_cur.trans hs.frame.d_cur, hfr'.d_val.trans hs.frame.d_val,
     hfr'.extend_len_le, by rw [hfr'.tmp_len, hmv]; exact hs.frame.tmp_len_le,
     by rw [hfr'.fuel]; exact hs.frame.fuel_le,
     hfr'.dense_mode.trans hs.frame.dense_mode, hfr'.cur_level.trans hs.frame.cur_level_zero,
     hfr'.first_reducible.trans hs.frame.first_reducible⟩
  have hbU : DenseHdrBounds h' :=
    ⟨by rw [hmv]; exact hs.bounds.max_vars_lt, by rw [hac]; exact hs.bounds.arena_cap_lt,
     by rw [hwc]; exact hs.bounds.wcap_lt, by rw [hfr'.cur_vars, hmv]; exact hs.bounds.cur_vars_le,
     by rw [hfr'.arena_len, hac]; exact hs.bounds.arena_len_le,
     by rw [hfr'.wlen, hwc]; exact hs.bounds.wlen_le,
     by rw [hfr'.trail_end, hfr'.cur_vars]; exact hs.bounds.trail_end_le,
     by rw [hfr'.propagated, hfr'.trail_end]; exact hs.bounds.propagated_le⟩
  have hcapU : ElimCapBounds h' :=
    ⟨by rw [hsc]; exact hs.cap.scratch_cap_lt, by rw [hec]; exact hs.cap.extend_cap_lt,
     hfr'.extend_len_le, by rw [hfr'.tmp_len, hmv]; exact hs.cap.tmp_len_le⟩
  have hguU : vsU.glue_used = vs.glue_used := evMergeArrVals_not_mem (a := .glue_used) (by decide)
  exact hK ok h' vsU m'
    ⟨hfrU, hbU, hcapU, hlU, hwU, hlmU, htmkU, harU ▸ hnd',
     by rw [harU, hrefs']; exact hs.refs_mono,
     by rw [hfr'.dense_mode]; exact hs.dense, hguU ▸ hs.gu23, hmemU⟩ (hscrU ▸ hscr') (hscrU ▸ hhi')
    (by rw [harU]; exact hrefs') hfr'.cur_vars hsc

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
