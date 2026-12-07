/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_eliminate
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Proof of `kissat_eliminate` (`Proofs.Eliminate.kissat_eliminate`)

Proves `kissat_eliminate_wp_framed` (parameterized by an arbitrary `F : ElimExtraFrame` with
`ElimFrameOk F`) and the canonical M6 + `ArrSet` (`33` arrays) contract `kissat_eliminate_wp`
with `0` `public section`, `set_option framecalc.check true`, and
`set_option framecalc.canonAddr true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

private def mergeArrVals (sub : List ArrayFieldTag) (vsNew vsOld : ArrVals) : ArrVals :=
  ArrVals.ofFn fun a => if a ∈ sub then vsNew a else vsOld a

private theorem mergeArrVals_mem {sub : List ArrayFieldTag} {vsNew vsOld : ArrVals}
    {a : ArrayFieldTag} (h : a ∈ sub) : (mergeArrVals sub vsNew vsOld) a = vsNew a := by
  simp only [mergeArrVals, ArrVals.get_ofFn, h, ↓reduceIte]

private theorem mergeArrVals_not_mem {sub : List ArrayFieldTag} {vsNew vsOld : ArrVals}
    {a : ArrayFieldTag} (h : a ∉ sub) : (mergeArrVals sub vsNew vsOld) a = vsOld a := by
  simp only [mergeArrVals, ArrVals.get_ofFn, h, ↓reduceIte]

private def elimCandsArrs : List ArrayFieldTag := [.flags, .values]
private def elimTmkArrs : List ArrayFieldTag := [.tarjan_mark]

private theorem elimCandsArrs_sub : elimCandsArrs ⊆ eliminateArrs := by decide
private theorem elimCandsArrs_nodup : elimCandsArrs.Nodup := by decide
private theorem elimTmkArrs_sub : elimTmkArrs ⊆ eliminateArrs := by decide
private theorem elimTmkArrs_nodup : elimTmkArrs.Nodup := by decide
private theorem elimEnter_sub : enterDenseArrs ⊆ eliminateArrs :=
  enterDenseArrs_subset_eliminateArrs
private theorem elimFwd_sub : forwardSubArrs ⊆ eliminateArrs := by decide
private theorem elimVars_sub : elimVarsArrs ⊆ eliminateArrs := elimVarsArrs_subset_eliminateArrs
private theorem elimResume_sub : resumeSparseArrs ⊆ eliminateArrs :=
  resumeSparseArrs_subset_eliminateArrs

/-- Unified state invariant threaded across `kissat_eliminate`. -/
private structure ElimTopInv (F : ElimExtraFrame) (F0 : CNF Nat) (hp : BitVec 64)
    (h0 : FullHdr) (ext0 : List (BitVec 64)) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (m : Mem 64) : Prop where
  geom : M6Geom hp ext
  extRel : M6ExtW2aRel ext0 ext
  cfg : h0.CfgEq h
  cur_vars : h.cur_vars = h0.cur_vars
  min_clr_len : h.min_clr_len = h0.min_clr_len
  delayed_len : h.delayed_len = h0.delayed_len
  d_cur : h.d.cur = h0.d.cur
  d_val : h.d.val = h0.d.val
  fuel_le : h.fuel.toNat ≤ h0.fuel.toNat
  cur_level_zero : h.cur_level = 0#64
  bounds : DenseHdrBounds h
  cap : ElimM6CapBounds h
  lens : ArrLensOk h eliminateArrs vs
  wit : ∃ F_cur, CoreWitnessInv F0 F_cur h vs
  lm : LitMarksClear h.max_vars.toNat vs.lit_mark
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  ll : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned
  gu23 : vs.glue_used[23]? = vs0.glue_used[23]?
  mem : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h eliminateArrs vs ⋆ F hp h ⋆ R) m

private theorem elimTop_cap_of_cfg {h h' : FullHdr} (hc : h.CfgEq h')
    (hcap : ElimM6CapBounds h)
    (hel : h'.extend_len.toNat ≤ h'.extend_cap.toNat)
    (htl : h'.tmp_len.toNat ≤ h'.max_vars.toNat) : ElimM6CapBounds h' := by
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hc
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hc
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hc
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hc
  exact ⟨⟨⟨by rw [hsc]; exact hcap.vars.elim.scratch_cap_lt,
    by rw [hec]; exact hcap.vars.elim.extend_cap_lt, hel, htl⟩,
    by rw [hrc]; exact hcap.vars.red_cap_lt⟩,
    by rw [hdc]; exact hcap.delayed_cap_lt⟩

private theorem elimTop_to_frame {F : ElimExtraFrame} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {ext0 ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (hs : ElimTopInv F F0 hp h0 ext0 vs0 R h ext vs m) (hdm : h.dense_mode = 0#64) :
    EliminateFrame h0 h :=
  ⟨hs.cfg, hs.cur_vars, hs.min_clr_len, hs.delayed_len, hs.d_cur, hs.d_val,
   hs.cap.vars.elim.extend_len_le, hs.cap.vars.elim.tmp_len_le, hs.fuel_le, hdm, hs.cur_level_zero⟩

private theorem elimTop_unsat_of_inc {F : ElimExtraFrame} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {ext0 ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (hs : ElimTopInv F F0 hp h0 ext0 vs0 R h ext vs m) (hinc : h.inconsistent ≠ 0#64) :
    F0.Unsat := by
  obtain ⟨F_cur, hw⟩ := hs.wit
  exact coreWitnessInv_inconsistent_unsat hw hinc

private theorem elimTop_finish {F : ElimExtraFrame} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {ext0 ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64),
      M6Geom hp ext' → M6ExtW2aRel ext0 ext' →
      EliminateFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' eliminateArrs vs' →
      (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
      (r = 1#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
      LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' eliminateArrs vs' ⋆
        F hp h' ⋆ R) m' → Q (r, ()) m')
    (hs : ElimTopInv F F0 hp h0 ext0 vs0 R h ext vs m) (hdm : h.dense_mode = 0#64)
    (r : BitVec 64)
    (hwat : r = 1#64 → h.oom = 0#64 → DenseWatchLargeOk h vs)
    (hr : r = 1#64 ∨ r = 20#64) (huns : r = 20#64 → F0.Unsat) :
    Q (r, ()) m :=
  hQ r h ext vs m hs.geom hs.extRel (elimTop_to_frame hs hdm) hs.bounds hs.lens hs.wit
    hwat hs.lm hs.nodup hs.ll hr huns hs.gu23 hs.mem

private theorem sep_lr5 {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ (P1 ⋆ (P2 ⋆ (P3 ⋆ P4)))) m ↔ (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4) m := by
  have h : (P0 ⋆ (P1 ⋆ (P2 ⋆ (P3 ⋆ P4)))) = (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4) := by ac_rfl
  rw [h]

private theorem elimTop_set_scalar {F : ElimExtraFrame} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 h h' : FullHdr} {ext0 ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m m' : Mem 64} (hF : ElimFrameOk F)
    (hs : ElimTopInv F F0 hp h0 ext0 vs0 R h ext vs m)
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hwl : h'.wlen = h.wlen)
    (hte : h'.trail_end = h.trail_end) (hpr : h'.propagated = h.propagated)
    (hcl : h'.cur_level = h.cur_level) (hdm : h'.dense_mode = h.dense_mode)
    (hfl : h'.fuel = h.fuel) (hinc : h'.inconsistent = h.inconsistent)
    (hel : h'.extend_len = h.extend_len) (htl : h'.tmp_len = h.tmp_len)
    (hmcl : h'.min_clr_len = h.min_clr_len) (hdl : h'.delayed_len = h.delayed_len)
    (hdc : h'.d.cur = h.d.cur) (hdv : h'.d.val = h.d.val)
    (hm' : (Eq (h'.At hp) ⋆ (array64 (hp - 2304#64) ext ⋆ (ArrSet h eliminateArrs vs ⋆
      (F hp h ⋆ R)))) m') :
    ElimTopInv F F0 hp h0 ext0 vs0 R h' ext vs m' := by
  have hm_l := sep_lr5.mp hm'
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hb' : DenseHdrBounds h' :=
    ⟨by rw [hmv]; exact hs.bounds.max_vars_lt,
     by rw [hac]; exact hs.bounds.arena_cap_lt,
     by rw [hwc]; exact hs.bounds.wcap_lt,
     by rw [hcv, hmv]; exact hs.bounds.cur_vars_le,
     by rw [hal, hac]; exact hs.bounds.arena_len_le,
     by rw [hwl, hwc]; exact hs.bounds.wlen_le,
     by rw [hte, hcv]; exact hs.bounds.trail_end_le,
     by rw [hpr, hte]; exact hs.bounds.propagated_le⟩
  have hcap' := elimTop_cap_of_cfg hcfg hs.cap
    (by rw [hel, hec]; exact hs.cap.vars.elim.extend_len_le)
    (by rw [htl, hmv]; exact hs.cap.vars.elim.tmp_len_le)
  obtain ⟨F_cur, hw⟩ := hs.wit
  have hw' : CoreWitnessInv F0 F_cur h' vs :=
    coreWitnessInv_congr hw hcv hal hwl hdm hcl hte (by rw [hinc]; exact hw.inconsistent_sound)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hm'' : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' eliminateArrs vs ⋆
      F hp h' ⋆ R) m' := by
    rw [← ArrSet.congr_hdr hcfg, ← hF hp h h' hcfg]; exact hm_l
  exact ⟨hs.geom, hs.extRel, hs.cfg.trans hcfg, hcv.trans hs.cur_vars,
    hmcl.trans hs.min_clr_len, hdl.trans hs.delayed_len, hdc.trans hs.d_cur, hdv.trans hs.d_val,
    by rw [hfl]; exact hs.fuel_le, hcl.trans hs.cur_level_zero, hb', hcap',
    arrLensOk_congr_hdr hcfg hs.lens, ⟨F_cur, hw'⟩,
    by rw [hmv]; exact hs.lm,
    by rw [hal]; exact hs.nodup, by rw [hal]; exact hs.ll, hs.gu23, hm''⟩

private theorem sep_reassoc_hdr {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4) m ↔ (P0 ⋆ P3 ⋆ (P1 ⋆ P2 ⋆ P4)) m := by
  have h : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4) = (P0 ⋆ P3 ⋆ (P1 ⋆ P2 ⋆ P4)) := by ac_rfl
  rw [h]

private theorem sep_reassoc_m6_arr {P0 P1 P2 P3 P4 P5 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ (P2 ⋆ P3) ⋆ P4 ⋆ P5) m ↔ (P0 ⋆ P1 ⋆ P2 ⋆ P4 ⋆ (P3 ⋆ P5)) m := by
  have h : (P0 ⋆ P1 ⋆ (P2 ⋆ P3) ⋆ P4 ⋆ P5) = (P0 ⋆ P1 ⋆ P2 ⋆ P4 ⋆ (P3 ⋆ P5)) := by ac_rfl
  rw [h]

private theorem sep_reassoc_arr {P0 P1 P2 P3 P4 P5 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ (P2 ⋆ P3) ⋆ P4 ⋆ P5) m ↔ (P0 ⋆ P2 ⋆ P4 ⋆ (P1 ⋆ P3 ⋆ P5)) m := by
  have h : (P0 ⋆ P1 ⋆ (P2 ⋆ P3) ⋆ P4 ⋆ P5) = (P0 ⋆ P2 ⋆ P4 ⋆ (P1 ⋆ P3 ⋆ P5)) := by ac_rfl
  rw [h]

private theorem sep_reassoc_cands {P0 P1 P2 P3 P4 P5 P6 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ ((P2 ⋆ (P3 ⋆ emp)) ⋆ P4) ⋆ P5 ⋆ P6) m ↔
    (P0 ⋆ P2 ⋆ P3 ⋆ (P1 ⋆ P4 ⋆ P5 ⋆ P6)) m := by
  have h : (P0 ⋆ P1 ⋆ ((P2 ⋆ (P3 ⋆ emp)) ⋆ P4) ⋆ P5 ⋆ P6) =
      (P0 ⋆ P2 ⋆ P3 ⋆ (P1 ⋆ P4 ⋆ P5 ⋆ P6)) := by simp only [sep_emp]; ac_rfl
  rw [h]

private theorem sep_reassoc_tmk {P0 P1 P2 P3 P4 P5 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ ((P2 ⋆ emp) ⋆ P3) ⋆ P4 ⋆ P5) m ↔ (P0 ⋆ P2 ⋆ (P1 ⋆ P3 ⋆ P4 ⋆ P5)) m := by
  have h : (P0 ⋆ P1 ⋆ ((P2 ⋆ emp) ⋆ P3) ⋆ P4 ⋆ P5) = (P0 ⋆ P2 ⋆ (P1 ⋆ P3 ⋆ P4 ⋆ P5)) := by
    simp only [sep_emp]; ac_rfl
  rw [h]

private theorem sep_reassoc_classify {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4) m ↔ (P0 ⋆ P1 ⋆ P3 ⋆ (P2 ⋆ P4)) m := by
  have h : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4) = (P0 ⋆ P1 ⋆ P3 ⋆ (P2 ⋆ P4)) := by ac_rfl
  rw [h]

private theorem elimTop_call_enter {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {ext0 ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {rs : List Ty} {k : Tup Val [.bool] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    {bArg : Arg Val .bool}
    (hEnter : Γ.Has "kissat_enter_dense_mode_extended" (enterDenseModeExtendedSpecWith F))
    (hs : ElimTopInv F F0 hp h0 ext0 vs0 R h ext vs m) (hdm0 : h.dense_mode = 0#64)
    (hwat : h.oom = 0#64 → DenseWatchLargeOk h vs)
    (hK : ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      ElimTopInv F F0 hp h0 ext0 vs0 R h' ext' vs' m' →
      (ok = true → h'.dense_mode ≠ 0#64) → (ok = false → h'.dense_mode = 0#64) →
      (ok = false → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, .bool]) "kissat_enter_dense_mode_extended"
      (Arg.var hp, bArg, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hEnter _ m _ X ?_)
  dsimp only [enterDenseModeExtendedSpecWith, vals, Arg.val]
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) enterDenseArrs elimEnter_sub eliminateArrs_nodup
    enterDenseArrs_nodup] at hm
  refine ⟨h, F0, ext, vs,
    ArrSet h (eliminateArrs.filter (· ∉ enterDenseArrs)) vs ⋆ R,
    hs.geom, hs.bounds, ⟨hs.cap.delayed_cap_lt, hs.cap.vars.elim.scratch_cap_lt⟩,
    arrLensOk_mono elimEnter_sub hs.lens, hs.wit, hwat, hs.nodup, hs.ll,
    (fun hne => absurd hdm0 hne), sep_reassoc_m6_arr.mp hm, ?_⟩
  intro ok h' ext' vs' m' hmg' hex' hfr' hb' hl' hnd' hll' hfl' hcl' hw' ht hf hwat' hgu23'
    hlm_p hm'
  let vsM := mergeArrVals enterDenseArrs vs' vs
  have hmv' : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr'.cfg
  have hec' : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr'.cfg
  have hcap' := elimTop_cap_of_cfg hfr'.cfg hs.cap
    (by rw [hfr'.extend_len, hec']; exact hs.cap.vars.elim.extend_len_le)
    (by rw [hfr'.tmp_len, hmv']; exact hs.cap.vars.elim.tmp_len_le)
  have hlensM : ArrLensOk h' eliminateArrs vsM := by
    intro a ha
    by_cases hmem : a ∈ enterDenseArrs
    · simp only [vsM, mergeArrVals_mem hmem]; exact hl' a hmem
    · simp only [vsM, mergeArrVals_not_mem hmem, expectedArrLen_congr_hdr hfr'.cfg]
      exact hs.lens a ha
  have hmemM : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' eliminateArrs vsM ⋆
      F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (vs := vsM) enterDenseArrs elimEnter_sub eliminateArrs_nodup
      enterDenseArrs_nodup]
    have h1 : ArrSet h' enterDenseArrs vsM = ArrSet h' enterDenseArrs vs' :=
      ArrSet.congr_vals fun a ha => mergeArrVals_mem ha
    have h2 : ArrSet h' (eliminateArrs.filter (· ∉ enterDenseArrs)) vsM =
        ArrSet h (eliminateArrs.filter (· ∉ enterDenseArrs)) vs := by
      rw [ArrSet.congr_hdr hfr'.cfg.symm]
      exact ArrSet.congr_vals fun a ha =>
        mergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1, h2]
    exact sep_reassoc_m6_arr.mpr hm'
  have hlmM : LitMarksClear h'.max_vars.toNat vsM.lit_mark := by
    have heq : vsM.lit_mark = vs'.lit_mark := mergeArrVals_mem (a := .lit_mark) (by decide)
    rw [heq]; exact hlm_p hs.lm
  have har_eq : vsM.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have hwv_eq : vsM.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have hws_eq : vsM.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have hll_eq : vsM.last_learned = vs'.last_learned :=
    mergeArrVals_mem (a := .last_learned) (by decide)
  have hguM : vsM.glue_used[23]? = vs0.glue_used[23]? := by
    have heq : vsM.glue_used = vs'.glue_used := mergeArrVals_mem (a := .glue_used) (by decide)
    rw [heq, hgu23']; exact hs.gu23
  obtain ⟨F_cur', hw'⟩ := hw'
  have hwM : CoreWitnessInv F0 F_cur' h' vsM :=
    coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
      (mergeArrVals_mem (a := .values) (by decide))
      (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide))
      (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide))
      har_eq hwv_eq hws_eq
  have hwatM : ok = false → h'.oom = 0#64 → DenseWatchLargeOk h' vsM := by
    intro hof hoom' hdm0 l hl
    rw [har_eq, hwv_eq, hws_eq]; exact hwat' hof hoom' hdm0 l hl
  refine hK ok h' ext' vsM m'
    ⟨hmg', m6ExtW2aRel_trans hs.extRel hex', hs.cfg.trans hfr'.cfg, hfr'.cur_vars.trans hs.cur_vars,
     hfr'.min_clr_len.trans hs.min_clr_len, hfr'.delayed_len.trans hs.delayed_len,
     hfr'.d_cur.trans hs.d_cur, hfr'.d_val.trans hs.d_val, Nat.le_trans hfl' hs.fuel_le,
     hcl', hb', hcap', hlensM, ⟨F_cur', hwM⟩, hlmM, har_eq.symm ▸ hnd',
     har_eq.symm ▸ hll_eq.symm ▸ hll', hguM, hmemM⟩ ht hf hwatM

private theorem elimTop_call_fwd {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {ext0 ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {bud : Arg Val i64} {rs : List Ty} {k : Tup Val [i64] → Expr Val Cont rs}
    {Q : Post rs} {X : XPost}
    (hFwd : Γ.Has "kissat_forward_subsume_during_elimination"
      (forwardSubsumeDuringEliminationSpecWith F))
    (hs : ElimTopInv F F0 hp h0 ext0 vs0 R h ext vs m) (hdm : h.dense_mode ≠ 0#64)
    (hK : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimTopInv F F0 hp h0 ext0 vs0 R h' ext vs' m' →
      h'.dense_mode ≠ 0#64 → (r = 20#64 → F0.Unsat) → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) "kissat_forward_subsume_during_elimination"
      (Arg.var hp, bud, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hFwd _ m _ X ?_)
  dsimp only [forwardSubsumeDuringEliminationSpecWith, vals, Arg.val]
  obtain ⟨F_cur, hw⟩ := hs.wit
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) forwardSubArrs elimFwd_sub eliminateArrs_nodup
    forwardSubArrs_nodup] at hm
  refine ⟨h, F0, F_cur, vs,
    array64 (hp - 2304#64) ext ⋆ ArrSet h (eliminateArrs.filter (· ∉ forwardSubArrs)) vs ⋆ R,
    hs.bounds, ⟨hs.cap.vars.red_cap_lt, hs.cap.vars.elim.scratch_cap_lt⟩,
    arrLensOk_mono elimFwd_sub hs.lens, hw, hs.lm, hs.nodup, hs.cur_level_zero, hdm,
    sep_reassoc_arr.mp hm, ?_⟩
  intro r h' vs' m' hfr' hb' hl' hw' hlm' hnd' hrefs' _ huns' hgu23' hm'
  let vsM := mergeArrVals forwardSubArrs vs' vs
  have hmv' : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr'.hdr.cfg
  have hec' : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr'.hdr.cfg
  have hcap' := elimTop_cap_of_cfg hfr'.hdr.cfg hs.cap
    (by rw [hfr'.hdr.extend_len, hec']; exact hs.cap.vars.elim.extend_len_le)
    (by rw [hfr'.hdr.tmp_len, hmv']; exact hs.cap.vars.elim.tmp_len_le)
  have hlensM : ArrLensOk h' eliminateArrs vsM := by
    intro a ha
    by_cases hmem : a ∈ forwardSubArrs
    · simp only [vsM, mergeArrVals_mem hmem]; exact hl' a hmem
    · simp only [vsM, mergeArrVals_not_mem hmem, expectedArrLen_congr_hdr hfr'.hdr.cfg]
      exact hs.lens a ha
  have hmemM : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' eliminateArrs vsM ⋆
      F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (vs := vsM) forwardSubArrs elimFwd_sub eliminateArrs_nodup
      forwardSubArrs_nodup]
    have h1 : ArrSet h' forwardSubArrs vsM = ArrSet h' forwardSubArrs vs' :=
      ArrSet.congr_vals fun a ha => mergeArrVals_mem ha
    have h2 : ArrSet h' (eliminateArrs.filter (· ∉ forwardSubArrs)) vsM =
        ArrSet h (eliminateArrs.filter (· ∉ forwardSubArrs)) vs := by
      rw [ArrSet.congr_hdr hfr'.hdr.cfg.symm]
      exact ArrSet.congr_vals fun a ha =>
        mergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1, h2]
    exact sep_reassoc_arr.mpr hm'
  have har_eq : vsM.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have hlm_eq : vsM.lit_mark = vs'.lit_mark := mergeArrVals_mem (a := .lit_mark) (by decide)
  have hll_eq : vsM.last_learned = vs.last_learned :=
    mergeArrVals_not_mem (a := .last_learned) (by decide)
  have hgu_eq : vsM.glue_used[23]? = vs0.glue_used[23]? := by
    have h1 : vsM.glue_used = vs'.glue_used := mergeArrVals_mem (a := .glue_used) (by decide)
    rw [h1, hgu23']; exact hs.gu23
  have hwM : CoreWitnessInv F0 F_cur h' vsM :=
    coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
      (mergeArrVals_mem (a := .values) (by decide))
      (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide))
      (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide))
      har_eq
      (mergeArrVals_mem (a := .watch_vec) (by decide))
      (mergeArrVals_mem (a := .watch_stk) (by decide))
  have hllM : LastLearnedWf h'.arena_len.toNat vsM.arena vsM.last_learned :=
    lastLearnedWf_mono hs.ll fun cr hcr => by rw [har_eq, hrefs']; exact hcr
  refine hK r h' vsM m'
    ⟨hs.geom, hs.extRel, hs.cfg.trans hfr'.hdr.cfg, hfr'.hdr.cur_vars.trans hs.cur_vars,
     hfr'.hdr.min_clr_len.trans hs.min_clr_len, hfr'.hdr.delayed_len.trans hs.delayed_len,
     hfr'.hdr.d_cur.trans hs.d_cur, hfr'.hdr.d_val.trans hs.d_val,
     by rw [hfr'.fuel]; exact hs.fuel_le, hfr'.cur_level_zero, hb', hcap', hlensM, ⟨F_cur, hwM⟩,
     hlm_eq.symm ▸ hlm', har_eq.symm ▸ hnd', hll_eq.symm ▸ hllM,
     hgu_eq, hmemM⟩
    (by rw [hfr'.dense_mode]; exact hdm) huns'

private theorem elimTop_call_vars {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {ext0 ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {lim : Arg Val i64} {rs : List Ty} {k : Tup Val [i64] → Expr Val Cont rs}
    {Q : Post rs} {X : XPost}
    (hVars : Γ.Has "kissat_eliminate_variables" (eliminateVariablesSpecWith F))
    (hs : ElimTopInv F F0 hp h0 ext0 vs0 R h ext vs m) (hdm : h.dense_mode ≠ 0#64)
    (htmk : TmkZeroArr vs.tarjan_mark h.cur_vars.toNat)
    (hK : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimTopInv F F0 hp h0 ext0 vs0 R h' ext vs' m' →
      h'.dense_mode ≠ 0#64 → (r = 20#64 → F0.Unsat) → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) "kissat_eliminate_variables"
      (Arg.var hp, lim, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hVars _ m _ X ?_)
  dsimp only [eliminateVariablesSpecWith, vals, Arg.val]
  obtain ⟨F_cur, hw⟩ := hs.wit
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) elimVarsArrs elimVars_sub eliminateArrs_nodup
    elimVarsArrs_nodup] at hm
  refine ⟨h, F0, F_cur, vs,
    array64 (hp - 2304#64) ext ⋆ ArrSet h (eliminateArrs.filter (· ∉ elimVarsArrs)) vs ⋆ R,
    hs.bounds, hs.cap.vars, arrLensOk_mono elimVars_sub hs.lens, hw, hs.lm, htmk, hs.nodup,
    hs.ll, hs.cur_level_zero, hdm, sep_reassoc_arr.mp hm, ?_⟩
  intro r h' vs' m' hfr' hb' hl' hw' hlm' _ hnd' hll' _ huns' hgu23' hm'
  let vsM := mergeArrVals elimVarsArrs vs' vs
  have hcap' := elimTop_cap_of_cfg hfr'.cfg hs.cap hfr'.extend_len_le hfr'.tmp_len_le
  have hlensM : ArrLensOk h' eliminateArrs vsM := by
    intro a ha
    by_cases hmem : a ∈ elimVarsArrs
    · simp only [vsM, mergeArrVals_mem hmem]; exact hl' a hmem
    · simp only [vsM, mergeArrVals_not_mem hmem, expectedArrLen_congr_hdr hfr'.cfg]
      exact hs.lens a ha
  have hmemM : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' eliminateArrs vsM ⋆
      F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (vs := vsM) elimVarsArrs elimVars_sub eliminateArrs_nodup
      elimVarsArrs_nodup]
    have h1 : ArrSet h' elimVarsArrs vsM = ArrSet h' elimVarsArrs vs' :=
      ArrSet.congr_vals fun a ha => mergeArrVals_mem ha
    have h2 : ArrSet h' (eliminateArrs.filter (· ∉ elimVarsArrs)) vsM =
        ArrSet h (eliminateArrs.filter (· ∉ elimVarsArrs)) vs := by
      rw [ArrSet.congr_hdr hfr'.cfg.symm]
      exact ArrSet.congr_vals fun a ha =>
        mergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1, h2]
    exact sep_reassoc_arr.mpr hm'
  have har_eq : vsM.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have hlm_eq : vsM.lit_mark = vs'.lit_mark := mergeArrVals_mem (a := .lit_mark) (by decide)
  have hll_eq : vsM.last_learned = vs'.last_learned :=
    mergeArrVals_mem (a := .last_learned) (by decide)
  have hguM : vsM.glue_used[23]? = vs0.glue_used[23]? := by
    have heq : vsM.glue_used = vs'.glue_used := mergeArrVals_mem (a := .glue_used) (by decide)
    rw [heq, hgu23']; exact hs.gu23
  have hwM : CoreWitnessInv F0 F_cur h' vsM :=
    coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
      (mergeArrVals_mem (a := .values) (by decide))
      (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide))
      (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide))
      har_eq
      (mergeArrVals_mem (a := .watch_vec) (by decide))
      (mergeArrVals_mem (a := .watch_stk) (by decide))
  refine hK r h' vsM m'
    ⟨hs.geom, hs.extRel, hs.cfg.trans hfr'.cfg, hfr'.cur_vars.trans hs.cur_vars,
     hfr'.min_clr_len.trans hs.min_clr_len, hfr'.delayed_len.trans hs.delayed_len,
     hfr'.d_cur.trans hs.d_cur, hfr'.d_val.trans hs.d_val, Nat.le_trans hfr'.fuel_le hs.fuel_le,
     hfr'.cur_level_zero, hb', hcap', hlensM, ⟨F_cur, hwM⟩, hlm_eq.symm ▸ hlm',
     har_eq.symm ▸ hnd', har_eq.symm ▸ hll_eq.symm ▸ hll', hguM, hmemM⟩
    (by rw [hfr'.dense_mode]; exact hdm) huns'

private theorem elimTop_call_resume {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {ext0 ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {rs : List Ty} {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hRes : Γ.Has "kissat_resume_sparse_mode" (resumeSparseModeSpecWith F))
    (hs : ElimTopInv F F0 hp h0 ext0 vs0 R h ext vs m) (hdm : h.dense_mode ≠ 0#64)
    (hK : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64),
      ElimTopInv F F0 hp h0 ext0 vs0 R h' ext' vs' m' →
      h'.dense_mode = 0#64 →
      (r ≠ 20#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
      (r = 20#64 → F0.Unsat) → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64]) "kissat_resume_sparse_mode" (Arg.var hp, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hRes _ m _ X ?_)
  dsimp only [resumeSparseModeSpecWith, vals, Arg.val]
  obtain ⟨F_cur, hw⟩ := hs.wit
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (vs := vs) resumeSparseArrs elimResume_sub eliminateArrs_nodup
    resumeSparseArrs_nodup] at hm
  refine ⟨h, F0, ext, vs,
    ArrSet h (eliminateArrs.filter (· ∉ resumeSparseArrs)) vs ⋆ R,
    hs.geom, hs.bounds, ⟨hs.cap.delayed_cap_lt, hs.cap.vars.elim.scratch_cap_lt⟩,
    arrLensOk_mono elimResume_sub hs.lens, ⟨F_cur, hw.toLevel0 hs.cur_level_zero⟩,
    hs.nodup, hs.ll, hdm, sep_reassoc_m6_arr.mp hm, ?_⟩
  intro r h' ext' vs' m' hmg' hex' hfr' hb' hl' hwl0' hnd' hll' hdm' hwat' hfl' _ huns'
    hgu23' hm'
  let vsM := mergeArrVals resumeSparseArrs vs' vs
  have hmv' : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr'.cfg
  have hec' : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfr'.cfg
  have hcap' := elimTop_cap_of_cfg hfr'.cfg hs.cap
    (by rw [hfr'.extend_len, hec']; exact hs.cap.vars.elim.extend_len_le)
    (by rw [hfr'.tmp_len, hmv']; exact hs.cap.vars.elim.tmp_len_le)
  have hlensM : ArrLensOk h' eliminateArrs vsM := by
    intro a ha
    by_cases hmem : a ∈ resumeSparseArrs
    · simp only [vsM, mergeArrVals_mem hmem]; exact hl' a hmem
    · simp only [vsM, mergeArrVals_not_mem hmem, expectedArrLen_congr_hdr hfr'.cfg]
      exact hs.lens a ha
  have hmemM : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' eliminateArrs vsM ⋆
      F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (vs := vsM) resumeSparseArrs elimResume_sub eliminateArrs_nodup
      resumeSparseArrs_nodup]
    have h1 : ArrSet h' resumeSparseArrs vsM = ArrSet h' resumeSparseArrs vs' :=
      ArrSet.congr_vals fun a ha => mergeArrVals_mem ha
    have h2 : ArrSet h' (eliminateArrs.filter (· ∉ resumeSparseArrs)) vsM =
        ArrSet h (eliminateArrs.filter (· ∉ resumeSparseArrs)) vs := by
      rw [ArrSet.congr_hdr hfr'.cfg.symm]
      exact ArrSet.congr_vals fun a ha =>
        mergeArrVals_not_mem (by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    rw [h1, h2]
    exact sep_reassoc_m6_arr.mpr hm'
  have har_eq : vsM.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have hll_eq : vsM.last_learned = vs'.last_learned :=
    mergeArrVals_mem (a := .last_learned) (by decide)
  have hlm_eq : vsM.lit_mark = vs.lit_mark :=
    mergeArrVals_not_mem (a := .lit_mark) (by decide)
  have hwv_eq : vsM.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have hws_eq : vsM.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have htr_eq : vsM.trail = vs'.trail := mergeArrVals_mem (a := .trail) (by decide)
  have hva_eq : vsM.values = vs'.values := mergeArrVals_mem (a := .values) (by decide)
  have hlv_eq : vsM.level = vs'.level := mergeArrVals_mem (a := .level) (by decide)
  have htp_eq : vsM.trail_pos = vs'.trail_pos := mergeArrVals_mem (a := .trail_pos) (by decide)
  have hrs_eq : vsM.reason = vs'.reason := mergeArrVals_mem (a := .reason) (by decide)
  have hguM : vsM.glue_used[23]? = vs0.glue_used[23]? := by
    have heq : vsM.glue_used = vs'.glue_used := mergeArrVals_mem (a := .glue_used) (by decide)
    rw [heq, hgu23']; exact hs.gu23
  obtain ⟨F_cur', hwl0'⟩ := hwl0'
  have hwl0M : Level0WitnessInv F0 F_cur' h' vsM :=
    { cur_level_zero := hwl0'.cur_level_zero
      ext_sound := hwl0'.ext_sound
      inconsistent_sound := hwl0'.inconsistent_sound
      arena := har_eq.symm ▸ hwl0'.arena
      watches := har_eq.symm ▸ hwv_eq.symm ▸ hws_eq.symm ▸ hwl0'.watches
      trail_lits_lt := htr_eq.symm ▸ hwl0'.trail_lits_lt
      trail_vars_nodup := htr_eq.symm ▸ hwl0'.trail_vars_nodup
      vals_domain := hva_eq.symm ▸ hwl0'.vals_domain
      vals_neg_iff := hva_eq.symm ▸ hwl0'.vals_neg_iff
      trail_vals_true := hva_eq.symm ▸ htr_eq.symm ▸ hwl0'.trail_vals_true
      vals_lvl_zero := hva_eq.symm ▸ hlv_eq.symm ▸ hwl0'.vals_lvl_zero
      vals_level0_sound := hva_eq.symm ▸ hwl0'.vals_level0_sound
      trail_pos_inv := htp_eq.symm ▸ htr_eq.symm ▸ hwl0'.trail_pos_inv
      vals_level0_rsn_none := hva_eq.symm ▸ hrs_eq.symm ▸ hwl0'.vals_level0_rsn_none
      srch_ok := har_eq.symm ▸ hwl0'.srch_ok }
  have hwM : CoreWitnessInv F0 F_cur' h' vsM :=
    hwl0M.toCore0
  have hwatM : r ≠ 20#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vsM := by
    intro hne hoom hdm0 l hl
    rw [har_eq, hwv_eq, hws_eq]; exact hwat' hne hoom hdm0 l hl
  refine hK r h' ext' vsM m'
    ⟨hmg', m6ExtW2aRel_trans hs.extRel hex', hs.cfg.trans hfr'.cfg, hfr'.cur_vars.trans hs.cur_vars,
     hfr'.min_clr_len.trans hs.min_clr_len, hfr'.delayed_len.trans hs.delayed_len,
     hfr'.d_cur.trans hs.d_cur, hfr'.d_val.trans hs.d_val, Nat.le_trans hfl' hs.fuel_le,
     hwl0'.cur_level_zero, hb', hcap', hlensM, ⟨F_cur', hwM⟩,
     by rw [hlm_eq, hmv']; exact hs.lm, har_eq.symm ▸ hnd', har_eq.symm ▸ hll_eq.symm ▸ hll',
     hguM, hmemM⟩ hdm' hwatM huns'

private theorem elimTop_call_classify {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {ext0 ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {rs : List Ty} {k : Tup Val [] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hCls : Γ.Has "kissat_classify" (classifySpecWith F))
    (hs : ElimTopInv F F0 hp h0 ext0 vs0 R h ext vs m)
    (hK : ∀ ext' m', ElimTopInv F F0 hp h0 ext0 vs0 R h ext' vs m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64]) "kissat_classify" (Arg.var hp, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hCls _ m _ X ?_)
  dsimp only [classifySpecWith, vals, Arg.val]
  refine ⟨h, ext, ArrSet h eliminateArrs vs ⋆ R, hs.geom, sep_reassoc_classify.mp hs.mem,
    fun ext' m' heq hm' => by
      subst heq
      exact hK _ m'
        ⟨m6Geom_wm4Write _ hs.geom, m6ExtW2aRel_trans hs.extRel (m6ExtW2aRel_wm4Write _ _),
         hs.cfg, hs.cur_vars, hs.min_clr_len, hs.delayed_len, hs.d_cur, hs.d_val, hs.fuel_le,
         hs.cur_level_zero, hs.bounds, hs.cap, hs.lens, hs.wit, hs.lm, hs.nodup,
         hs.ll, hs.gu23, sep_reassoc_classify.mpr hm'⟩⟩

private theorem elimTop_call_set_wm {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {ext0 ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {kind val : BitVec 64} {rs : List Ty}
    {k : Tup Val [] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hSetWm : Γ.Has "kissat_set_watermark" setWatermarkSpec)
    (hs : ElimTopInv F F0 hp h0 ext0 vs0 R h ext vs m) (hk : kind.toNat < 8)
    (hK : ∀ ext' m', ElimTopInv F F0 hp h0 ext0 vs0 R h ext' vs m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) "kissat_set_watermark"
      (Arg.var hp, Arg.imm kind, Arg.var val, PUnit.unit) k) m := by
  have hm_wm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      (ArrSet h eliminateArrs vs ⋆ F hp h ⋆ R)) m := by
    have h0 := hs.mem; simpa only [sep_assoc] using h0
  rw [Proofs.Tiers.hdr_ext_to_wmMem_false h hp ext
    (ArrSet h eliminateArrs vs ⋆ F hp h ⋆ R)] at hm_wm
  refine wp_call_of_spec _ _ (by
    have hsp := hSetWm (hp, kind, val, ()) m (fun r m' => wp Γ Q X (k r) m') X
    dsimp only [setWatermarkSpec] at hsp
    simp only [hk, ↓reduceIte] at hsp
    exact hsp ⟨false, ext, h.switched, _, hk, hs.geom.len, (fun hc => by cases hc), hm_wm,
      fun ext' m' hinit' heq _ hm' => by
        rw [← Proofs.Tiers.hdr_ext_to_wmMem_false h hp ext'
          (ArrSet h eliminateArrs vs ⋆ F hp h ⋆ R)] at hm'
        have hmg' : M6Geom hp ext' := ⟨hs.geom.cfg, hinit'.1⟩
        have hrel' : M6ExtW2aRel ext ext' := fun hci => by
          refine ⟨hinit', fun j hj1 hj8 => ?_⟩
          rw [heq hci, List.getElem?_set_ne (by unfold Config.m6WWmBase; omega)]
        exact hK ext' m'
          ⟨hmg', m6ExtW2aRel_trans hs.extRel hrel', hs.cfg, hs.cur_vars, hs.min_clr_len,
           hs.delayed_len, hs.d_cur, hs.d_val, hs.fuel_le, hs.cur_level_zero, hs.bounds,
           hs.cap, hs.lens, hs.wit, hs.lm, hs.nodup, hs.ll, hs.gu23,
           by simpa only [sep_assoc] using hm'⟩⟩)

private theorem elimTop_zero_tmk_inv {F : ElimExtraFrame} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {ext0 ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m m' : Mem 64} (hs : ElimTopInv F F0 hp h0 ext0 vs0 R h ext vs m)
    {tmk' : List (BitVec 32)} (htlen : tmk'.length = 2 * h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_mark tmk' ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (eliminateArrs.filter (· ∉ elimTmkArrs)) vs ⋆ F hp h ⋆ R)) m') :
    ElimTopInv F F0 hp h0 ext0 vs0 R h ext { vs with tarjan_mark := tmk' } m' := by
  let vs' : ArrVals := { vs with tarjan_mark := tmk' }
  have hlens' : ArrLensOk h eliminateArrs vs' := by
    intro a ha
    cases a <;> first | exact hs.lens _ ha | exact htlen
  obtain ⟨F_cur, hw⟩ := hs.wit
  have hw' : CoreWitnessInv F0 F_cur h vs' :=
    coreWitnessInv_congr hw rfl rfl rfl rfl rfl rfl hw.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmem' : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h eliminateArrs vs' ⋆
      F hp h ⋆ R) m' := by
    rw [ArrSet.carve (h := h) (vs := vs') elimTmkArrs elimTmkArrs_sub eliminateArrs_nodup
      elimTmkArrs_nodup]
    have h2 : ArrSet h (eliminateArrs.filter (· ∉ elimTmkArrs)) vs' =
        ArrSet h (eliminateArrs.filter (· ∉ elimTmkArrs)) vs :=
      ArrSet.congr_vals fun a ha => by
        have hne : a ≠ .tarjan_mark := by
          simp only [List.mem_filter, decide_eq_true_eq, elimTmkArrs, List.mem_singleton] at ha
          exact ha.2
        cases a <;> first | rfl | exact absurd rfl hne
    rw [h2]
    exact sep_reassoc_tmk.mpr hm'
  exact ⟨hs.geom, hs.extRel, hs.cfg, hs.cur_vars, hs.min_clr_len, hs.delayed_len, hs.d_cur,
    hs.d_val, hs.fuel_le, hs.cur_level_zero, hs.bounds, hs.cap, hlens', ⟨F_cur, hw'⟩,
    hs.lm, hs.nodup, hs.ll, hs.gu23, hmem'⟩

/-- Framed FrameCalc WP soundness proof for `kissat_eliminate`. -/
public theorem kissat_eliminate_wp_framed (Γ : Env) (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hDticks : Γ.Has "kissat_elim_delta_ticks" (elimDeltaTicksSpecWith F))
    (hNlog : Γ.Has "kissat_nlogpown" kissatNlogpownSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hToU64 : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hScale : Γ.Has "kissat_scale_delta" (scaleDeltaSpecWith F))
    (hCands : Γ.Has "kissat_has_elim_candidates" hasElimCandidatesSpec)
    (hEnter : Γ.Has "kissat_enter_dense_mode_extended" (enterDenseModeExtendedSpecWith F))
    (hFwd : Γ.Has "kissat_forward_subsume_during_elimination"
      (forwardSubsumeDuringEliminationSpecWith F))
    (hRes : Γ.Has "kissat_resume_sparse_mode" (resumeSparseModeSpecWith F))
    (hVars : Γ.Has "kissat_eliminate_variables" (eliminateVariablesSpecWith F))
    (hCls : Γ.Has "kissat_classify" (classifySpecWith F))
    (hSetWm : Γ.Has "kissat_set_watermark" setWatermarkSpec) :
    ∀ a m Q X, eliminateSpecWith F a m Q X → Func.wp Γ kissat_eliminate_body a m Q X := by
  rintro ⟨hp, initial, ⟨⟩⟩ m Q X
    ⟨h0, F0, ext0, vs0, R, hmg0, hb0, hcap0, hl0, hw0, hwat0, hlm0, hnd0, hll0, hcl0, hdm0, hm0,
      hQ⟩
  have hs0 : ElimTopInv F F0 hp h0 ext0 vs0 R h0 ext0 vs0 m :=
    ⟨hmg0, m6ExtW2aRel_refl ext0, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, hcl0,
     hb0, hcap0, hl0, hw0, hlm0, hnd0, hll0, rfl, hm0⟩
  unfold Func.wp kissat_eliminate_body
  dsimp only [vals, Arg.val]
  refine wp_join_state0 (α := Unit) (fun _ m1 => m1 = m) ?_ ?_
  · rintro _ _ m1 rfl
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_call_of_spec _ _ (hDticks _ m1 _ _ ?_)
        dsimp only [elimDeltaTicksSpecWith, vals, Arg.val]
        refine ⟨h0, ext0, ArrSet h0 eliminateArrs vs0 ⋆ R, hs0.geom,
          sep_reassoc_classify.mp hs0.mem, ?_⟩
        refine wp_join_state0 (α := FullHdr)
          (fun h1 m1 => h1.dense_mode = 0#64 ∧ (h1.oom = 0#64 → DenseWatchLargeOk h1 vs0) ∧
            ElimTopInv F F0 hp h0 ext0 vs0 R h1 ext0 vs0 m1) ?_ ?_
        · rintro _ h1 m1 ⟨hdm1, hwat1, hs1⟩
          rw [Blocks.get_here]
          refine elimTop_call_enter hEnter hs1 hdm1 hwat1 ?_
          intro ok h2 ext2 vs2 m2 hs2 hokT hokF hwat_enter
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hdm2 := hokT (by assumption)
                have hm2 := hs2.mem
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    clear hm2
                    refine wp_join_state1 (t := i64) (α := BitVec 64) id
                      (fun _ m' => m' = m2) ?_ ?_
                    · rintro _ fbase _ rfl
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine elimTop_call_fwd hFwd hs2 hdm2 ?_
                          intro fs h3 vs3 m3 hs3 hdm3 huns_fs
                          have hm3 := hs3.mem
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i m3' hm3'
                                have hs3' := elimTop_set_scalar
                                  (h' := h3.set_fwd_sub_cnt h2.fwd_sub_cnt)
                                  hF hs3 rfl rfl rfl rfl rfl rfl rfl rfl
                                  rfl rfl rfl rfl rfl rfl rfl rfl hm3'
                                clear hm3 hm3'
                                refine elimTop_call_resume hRes hs3' hdm3 ?_
                                intro _ h4 ext4 vs4 m4 hs4 hdm4 _ _
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact elimTop_finish hQ hs4 hdm4 20#64 (fun h => by cases h)
                                      (Or.inr rfl) (fun _ => huns_fs (by assumption))
                            · ftactic =>
                                rename_i m3' hm3'
                                have hs3' := elimTop_set_scalar
                                  (h' := h3.set_fwd_sub_cnt h2.fwd_sub_cnt)
                                  hF hs3 rfl rfl rfl rfl rfl rfl rfl rfl
                                  rfl rfl rfl rfl rfl rfl rfl rfl hm3'
                                clear hm3 hm3'
                                have hm_t : (Eq ((h3.set_fwd_sub_cnt h2.fwd_sub_cnt).At hp) ⋆
                                    array (t := i32) h3.tarjan_mark vs3.tarjan_mark ⋆
                                    (array64 (hp - 2304#64) ext2 ⋆
                                      ArrSet (h3.set_fwd_sub_cnt h2.fwd_sub_cnt)
                                        (eliminateArrs.filter (· ∉ elimTmkArrs)) vs3 ⋆
                                      F hp (h3.set_fwd_sub_cnt h2.fwd_sub_cnt) ⋆ R)) m3' := by
                                  have hm_c := hs3'.mem
                                  rw [ArrSet.carve (h := h3.set_fwd_sub_cnt h2.fwd_sub_cnt)
                                    (vs := vs3) elimTmkArrs elimTmkArrs_sub eliminateArrs_nodup
                                    elimTmkArrs_nodup] at hm_c
                                  exact sep_reassoc_tmk.mp hm_c
                                have htlen3 : vs3.tarjan_mark.length = 2 * h3.max_vars.toNat :=
                                  hs3'.lens .tarjan_mark (by decide)
                                have hmv3 : h3.max_vars.toNat < 2 * dimacsBound :=
                                  hs3'.bounds.max_vars_lt
                                have hcv3 : h3.cur_vars.toNat ≤ h3.max_vars.toNat :=
                                  hs3'.bounds.cur_vars_le
                                unfold dimacsBound at hmv3
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    let h3s := h3.set_fwd_sub_cnt h2.fwd_sub_cnt
                                    let tmkRest := eliminateArrs.filter (· ∉ elimTmkArrs)
                                    let TmkInv : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
                                      fun (ti, tmk) mL =>
                                        ti.toNat ≤ h3.cur_vars.toNat ∧
                                        tmk.length = 2 * h3.max_vars.toNat ∧
                                        (∀ k < ti.toNat, tmk[k]?.getD 0#32 = 0#32) ∧
                                        (Eq (h3s.At hp) ⋆ (array (t := i32) h3.tarjan_mark tmk ⋆
                                          (array64 (hp - 2304#64) ext2 ⋆
                                            (ArrSet h3s tmkRest vs3 ⋆ (F hp h3s ⋆ R))))) mL
                                    refine wp_while_state (ts := [i64])
                                      (α := BitVec 64 × List (BitVec 32)) (fun s => (s.1, ()))
                                      (fun s => h3.cur_vars.toNat - s.1.toNat) TmkInv ?_ ?_
                                    · intro _ hJ
                                      exact hJ (0#64, vs3.tarjan_mark) m3'
                                        ⟨Nat.zero_le _, htlen3, fun _ hk => by
                                          simp only [BitVec.toNat_ofNat] at hk; omega,
                                         by simp only [sep_assoc] at hm_t ⊢; exact hm_t⟩
                                    · rintro _ ⟨ti, tmk⟩ mL ⟨hti_le, htlen, htzero, hmL⟩ hJ
                                      rw [Blocks.get_here]; dsimp only
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            rename_i hti_lt mL' pk hpk_eq hpk_len hmL'
                                            subst hpk_eq
                                            have hti_inc : (ti + 1#64).toNat = ti.toNat + 1 := by
                                              rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                                                Nat.mod_eq_of_lt (by omega)]
                                            refine hJ (ti + 1#64, tmk.set ti.toNat 0#32) mL'
                                              (by dsimp only; omega)
                                              ⟨by omega, by rw [List.length_set]; exact htlen,
                                               fun k hk => ?_, hmL'⟩
                                            by_cases hkt : k = ti.toNat
                                            · subst hkt
                                              rw [List.getElem?_set_self (by omega)]; rfl
                                            · rw [List.getElem?_set_ne (Ne.symm hkt)]
                                              exact htzero k (by omega)
                                        · ftactic =>
                                            rename_i hti_ge
                                            have hti_eq : ti.toNat = h3.cur_vars.toNat := by omega
                                            have hs3t := elimTop_zero_tmk_inv hs3' htlen
                                              (by simp only [sep_assoc] at hmL ⊢; exact hmL)
                                            have htmk_z : TmkZeroArr tmk h3.cur_vars.toNat :=
                                              fun k hk => htzero k (by omega)
                                            clear hmL hm_t
                                            refine wp_join_state1 (t := i64) (α := BitVec 64) id
                                              (fun _ m' => m' = mL) ?_ ?_
                                            · rintro _ base_t mL1 rfl
                                              rw [Blocks.get_here]
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  refine wp_join_state1 (t := i64) (α := BitVec 64)
                                                    id (fun _ m' => m' = mL1) ?_ ?_
                                                  · rintro _ antv mL2 rfl
                                                    rw [Blocks.get_here]
                                                    have hm3t := hs3t.mem
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        rename_i m3a hm3a
                                                        have hs3a := elimTop_set_scalar
                                                          (h' := h3s.set_ant_sz antv)
                                                          hF hs3t rfl rfl rfl rfl rfl rfl rfl rfl
                                                          rfl rfl rfl rfl rfl rfl rfl rfl hm3a
                                                        clear hm3t hm3a
                                                        refine elimTop_call_vars hVars hs3a hdm3
                                                          htmk_z ?_
                                                        intro res h4 vs4 m4 hs4 hdm4 huns_res
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            refine elimTop_call_resume hRes hs4
                                                              hdm4 ?_
                                                            intro rr h5 ext5 vs5 m5 hs5 hdm5
                                                              hwat_res huns_rr
                                                            have hm5 := hs5.mem
                                                            sym =>
                                                              fsteps_nogrp
                                                              ftactic =>
                                                                rename_i m5a hm5a
                                                                have hs5a := elimTop_set_scalar
                                                                  (h' := h5.set_search_ticks
                                                                    h0.search_ticks)
                                                                  hF hs5 rfl rfl rfl rfl rfl rfl rfl
                                                                  rfl rfl rfl rfl rfl rfl rfl rfl
                                                                  rfl hm5a
                                                                clear hm5 hm5a
                                                                refine elimTop_call_classify hCls
                                                                  hs5a ?_
                                                                intro ext6 m6 hs6
                                                                refine wp_join_state0 (α := FullHdr)
                                                                  (fun h6' m6' =>
                                                                    h6'.dense_mode = 0#64 ∧
                                                                    (rr ≠ 20#64 → h6'.oom = 0#64 →
                                                                      DenseWatchLargeOk h6' vs5) ∧
                                                                    ElimTopInv F F0 hp h0 ext0 vs0 R
                                                                      h6' ext6 vs5 m6') ?_ ?_
                                                                · rintro _ h6' m6'
                                                                    ⟨hdm6', hwat6', hs6'⟩
                                                                  rw [Blocks.get_here]
                                                                  have hm6' := hs6'.mem
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    ftactic =>
                                                                      clear hm6'
                                                                      refine elimTop_call_set_wm
                                                                        hSetWm hs6' (by decide) ?_
                                                                      intro ext7 m7 hs7
                                                                      have hm7 := hs7.mem
                                                                      sym =>
                                                                        fsteps_nogrp
                                                                        · ftactic =>
                                                                            exact elimTop_finish hQ
                                                                              hs7 hdm6' 20#64
                                                                              (fun h => by cases h)
                                                                              (Or.inr rfl)
                                                                              (fun _ => huns_res
                                                                                (by assumption))
                                                                        · ftactic =>
                                                                            exact elimTop_finish hQ
                                                                              hs7 hdm6' 20#64
                                                                              (fun h => by cases h)
                                                                              (Or.inr rfl)
                                                                              (fun _ => huns_rr
                                                                                (by assumption))
                                                                        · ftactic =>
                                                                            exact elimTop_finish hQ
                                                                              hs7 hdm6' 20#64
                                                                              (fun h => by cases h)
                                                                              (Or.inr rfl)
                                                                              (fun _ =>
                                                                                elimTop_unsat_of_inc
                                                                                  hs7
                                                                                  (by assumption))
                                                                        · ftactic =>
                                                                            have hrr_ne :
                                                                                rr ≠ 20#64 :=
                                                                              by assumption
                                                                            exact elimTop_finish hQ
                                                                              hs7 hdm6' 1#64
                                                                              (fun _ hoom =>
                                                                                hwat6' hrr_ne hoom)
                                                                              (Or.inl rfl)
                                                                              (fun h => by cases h)
                                                                · intro _ hJlim
                                                                  have hm6 := hs6.mem
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    · ftactic =>
                                                                        exact hJlim
                                                                          (h5.set_search_ticks
                                                                            h0.search_ticks) m6
                                                                          ⟨hdm5, hwat_res, hs6⟩
                                                                    · ftactic =>
                                                                        let h5s :=
                                                                          h5.set_search_ticks
                                                                            h0.search_ticks
                                                                        refine wp_call_of_spec _ _
                                                                          (hNlog
                                                                            (h5s.eliminations,
                                                                              2#64, ()) m6 _ _
                                                                            fun r_nl => ?_)
                                                                        sym =>
                                                                          fsteps_nogrp; ftactic =>
                                                                        refine wp_call_of_spec _ _
                                                                          (hMul
                                                                            (0x407F400000000000#64,
                                                                              r_nl, ()) m6 _ _
                                                                            fun r_mul => ?_)
                                                                        sym =>
                                                                          fsteps_nogrp; ftactic =>
                                                                        refine wp_call_of_spec _ _
                                                                          (hToU64 (r_mul, ()) m6
                                                                            _ _ fun nloge => ?_)
                                                                        sym =>
                                                                          fsteps_nogrp; ftactic =>
                                                                        refine wp_call_of_spec _ _
                                                                          (hScale (hp, nloge, ())
                                                                            m6 _ _
                                                                            ⟨h5s,
                                                                              array64 (hp -
                                                                                2304#64) ext6 ⋆
                                                                                ArrSet h5s
                                                                                  eliminateArrs
                                                                                  vs5 ⋆ R,
                                                                              sep_reassoc_hdr.mp
                                                                                hs6.mem,
                                                                              fun delta => ?_⟩)
                                                                        clear hm6
                                                                        have hm6b := hs6.mem
                                                                        sym =>
                                                                          fsteps_nogrp; ftactic =>
                                                                        rename_i m6b hm6b'
                                                                        let h6' :=
                                                                          h5s.set_elim_limit
                                                                            (h5s.conflicts + delta)
                                                                        have hs6' :=
                                                                          elimTop_set_scalar
                                                                            (h' := h6') hF hs6
                                                                            rfl rfl rfl rfl rfl
                                                                            rfl rfl rfl rfl rfl
                                                                            rfl rfl rfl rfl rfl
                                                                            rfl hm6b'
                                                                        exact hJlim h6' m6b
                                                                          ⟨hdm5, hwat_res, hs6'⟩
                                                  · intro _ hJ2
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic => rfl
                                                      · ftactic => rfl
                                            · intro _ hJ1
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic => rfl
                                                · ftactic => rfl
                    · intro _ hJf
                      sym =>
                        fsteps_nogrp
                        · ftactic => rfl
                        · ftactic => rfl
            · ftactic =>
                have hdm2 := hokF (by assumption)
                have hwat2 := hwat_enter (by assumption)
                have hm2 := hs2.mem
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    clear hm2
                    refine elimTop_call_set_wm hSetWm hs2 (by decide) ?_
                    intro ext2' m2' hs2'
                    refine wp_join_state1 (t := i64) (α := BitVec 64) id
                      (fun r m' => m' = m2' ∧ (r = 1#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat))
                      ?_ ?_
                    · rintro _ r _ ⟨rfl, hr, huns⟩
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact elimTop_finish hQ hs2' hdm2 r (fun _ hoom' => hwat2 hoom') hr huns
                    · intro _ hJr
                      have hm2s := hs2'.mem
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact ⟨rfl, Or.inr rfl,
                              fun _ => elimTop_unsat_of_inc hs2' (by assumption)⟩
                        · ftactic =>
                            exact ⟨rfl, Or.inl rfl, fun h => by cases h⟩
        · intro _ hJ
          sym =>
            fsteps_nogrp
            · ftactic => exact hJ h0 m1 ⟨hdm0, hwat0, hs0⟩
            · ftactic =>
                rename_i m0a hm0a
                have hs0a := elimTop_set_scalar (h' := h0.set_eliminations (h0.eliminations + 1#64))
                  hF hs0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hm0a
                exact hJ (h0.set_eliminations (h0.eliminations + 1#64)) m0a ⟨hdm0, hwat0, hs0a⟩
  · intro _ hJ
    sym =>
      fsteps_nogrp
      · ftactic => exact hJ () m rfl
      · ftactic =>
          refine wp_call_of_spec _ _ (hCands (hp, ()) m _ _
            ⟨h0, vs0.flags, vs0.values,
              array64 (hp - 2304#64) ext0 ⋆
                ArrSet h0 (eliminateArrs.filter (· ∉ elimCandsArrs)) vs0 ⋆ F hp h0 ⋆ R,
              ⟨hs0.bounds.max_vars_lt, hs0.bounds.cur_vars_le,
               hs0.lens .flags (by decide), hs0.lens .values (by decide)⟩,
              by
                have hmc := hs0.mem
                rw [ArrSet.carve (h := h0) (vs := vs0) elimCandsArrs elimCandsArrs_sub
                  eliminateArrs_nodup elimCandsArrs_nodup] at hmc
                exact sep_reassoc_cands.mp hmc, ?_⟩)
          intro hasC
          sym =>
            fsteps_nogrp
            · ftactic => exact hJ () m rfl
            · ftactic =>
                exact elimTop_finish hQ hs0 hdm0 1#64 (fun _ => hwat0) (Or.inl rfl)
                  (fun h => by cases h)

/-- Canonical FrameCalc WP soundness proof for `kissat_eliminate`. -/
public theorem kissat_eliminate_wp (Γ : Env)
    (hDticks : Γ.Has "kissat_elim_delta_ticks" elimDeltaTicksSpec)
    (hNlog : Γ.Has "kissat_nlogpown" kissatNlogpownSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hToU64 : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hScale : Γ.Has "kissat_scale_delta" scaleDeltaSpec)
    (hCands : Γ.Has "kissat_has_elim_candidates" hasElimCandidatesSpec)
    (hEnter : Γ.Has "kissat_enter_dense_mode_extended" enterDenseModeExtendedSpec)
    (hFwd : Γ.Has "kissat_forward_subsume_during_elimination" forwardSubsumeDuringEliminationSpec)
    (hRes : Γ.Has "kissat_resume_sparse_mode" resumeSparseModeSpec)
    (hVars : Γ.Has "kissat_eliminate_variables" eliminateVariablesSpec)
    (hCls : Γ.Has "kissat_classify" kissatClassifySpec)
    (hSetWm : Γ.Has "kissat_set_watermark" setWatermarkSpec) :
    ∀ a m Q X, eliminateSpec a m Q X → Func.wp Γ kissat_eliminate_body a m Q X := by
  rintro ⟨hp, initial, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hmg, hb, hcap, hl, hw, hwat, hlm, hnd, hll, hcl, hdm, hm, hQ⟩
  exact kissat_eliminate_wp_framed Γ elimEmpFrame elimEmpFrame_ok
    (elimDeltaTicksSpecWith_emp_of_spec hDticks) hNlog hMul hToU64
    (scaleDeltaSpecWith_emp_of_spec hScale) hCands
    (enterDenseModeExtendedSpecWith_emp_of_spec hEnter)
    (forwardSubsumeDuringEliminationSpecWith_emp_of_spec hFwd)
    (resumeSparseModeSpecWith_emp_of_spec hRes)
    (eliminateVariablesSpecWith_emp_of_spec hVars)
    (classifySpecWith_emp_of_spec hCls) hSetWm
    (hp, initial, ()) m Q X
    ⟨h, F0, ext, vs, R, hmg, hb, hcap, hl, hw, fun _ => hwat, hlm, hnd, hll, hcl, hdm,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun r h' ext' vs' m' hmg' hex' hfr' hb' hl' hw' hwat' hlm' hnd' hll' hrdom huns hgu23' hm' =>
        hQ r h' ext' vs' m' hmg' hex' hfr' hb' hl' hw' hwat' hlm' hnd' hll' hrdom huns hgu23'
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
