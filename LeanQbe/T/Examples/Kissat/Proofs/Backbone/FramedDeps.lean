/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_schedule_backbone_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_keep_backbone_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_analyze
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_round
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_binary_clauses_backbone
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_get_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_set_watermark4
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Full-Footprint Framed Callee Specs for `Round` & `Top` (`Proofs.Backbone.FramedDeps`)

Extends `Proofs.Backbone.Deps` with `F : BackboneExtraFrame`-framed callee specs over
`bbRoundArrs` (for `kissat_backbone_round_wp_framed`) and `bbTopArrs` (for
`kissat_binary_clauses_backbone_wp_framed`), plus specialization lemmas to `backboneEmpFrame`
via `ArrContractLemmas` (`0` `FrameCalc`, `0` 41-way `cases`, `0` `FullMem`, `0` `Kissat.Proof.*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Backbone

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Backbone

/-! ## 1. `ArrSet` Carve & Reassembly Helpers -/

public theorem arrSet_carve_sub_congr {h h' : FullHdr} {sub as : List ArrayFieldTag}
    {vs vs' : ArrVals} (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hcfg : h.CfgEq h') (hout : ∀ a, a ∉ sub → vs' a = vs a) :
    ArrSet h as vs = (ArrSet h sub vs ⋆ ArrSet h' (as.filter (· ∉ sub)) vs') ∧
    ArrSet h' as vs' = (ArrSet h' sub vs' ⋆ ArrSet h' (as.filter (· ∉ sub)) vs') :=
  ArrSet.carve_sub_congr hsub hnd_as hnd_sub hcfg hout

/-! ## 2. Framed Callee Contracts for `kissat_backbone_round_wp_framed` (`bbRoundArrs`) -/

/-- Round-entry witness context passed verbatim from `backboneRoundSpecWith` into
round callees (`bbUnwindRoundSpecWith`, `bbPropRoundSpecWith`, `bbAnalyzeRoundSpecWith`). -/
public abbrev BbRoundCtx := List (List Nat) → FullHdr → ArrVals → Prop

/-- Shared round-callee invariant linking the evolving `(h, vs)` back to round entry
`(F_cur, h0, vs0)` and caller context `RCtx`. -/
public structure BbRoundEntryRel (RCtx : BbRoundCtx) (F_cur : List (List Nat))
    (h0 h : FullHdr) (vs0 vs : ArrVals) : Prop where
  ctx : RCtx F_cur h0 vs0
  hdr_ok : BbRoundHdrOk h0 vs0
  cl0 : h0.cur_level = 0#64
  mrk0 : ∀ v < h0.max_vars.toNat, vs0.mark[v]?.getD 0#8 = 0#8
  rel : ∃ t l a c0 c1 r st,
    h = (((((((h0.set_trail_end t).set_cur_level l).set_ant_sz a).set_confl_lit0
      c0).set_confl_lit1 c1).set_res_sz r).set_search_ticks st)
  mrk_zero : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8
  wvec_eq : vs.watch_vec = vs0.watch_vec
  wstk_eq : vs.watch_stk = vs0.watch_stk

/-- `F`-framed `kissat_backbone_backtrack` contract carrying `bbRoundArrs`. -/
@[expose] public def bbUnwindRoundSpecWith (F : BackboneExtraFrame)
    (RCtx : BbRoundCtx := fun _ _ _ => True)
    (UBnd : FullHdr → BitVec 64 → Prop := fun _ _ => True) : Spec [i64, i64, i64] [] :=
  fun (hp, saved, target_lvl, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h0 h : FullHdr) (vs0 vs : ArrVals) (max_lvl : Nat)
      (R : Mem 64 → Prop),
      BbUnwindOk h saved.toNat vs.values vs.trail ∧
      ArrLensOk h bbRoundArrs vs ∧
      BbRoundEntryRel RCtx F_cur h0 h vs0 vs ∧
      BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat max_lvl
        vs0.values vs0.level vs0.reason vs0.trail
        h.trail_end.toNat h.cur_level.toNat vs.values vs.level vs.reason vs.trail ∧
      h0.trail_end.toNat ≤ saved.toNat ∧
      target_lvl.toNat ≤ max_lvl ∧
      UBnd h target_lvl ∧
      (∀ i < saved.toNat,
        (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h bbRoundArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (vals' : List (BitVec 8)) (m' : Mem 64),
        let h' := (h.set_trail_end saved).set_cur_level target_lvl
        BbUnwindValsEq saved.toNat h.trail_end.toNat vs.trail vs.values vals' →
        (Eq (h'.At hp) ⋆ ArrSet h' bbRoundArrs { vs with values := vals' } ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- `F`-framed `kissat_backbone_propagate` contract carrying `bbRoundArrs`. -/
@[expose] public def bbPropRoundSpecWith (F : BackboneExtraFrame)
    (RCtx : BbRoundCtx := fun _ _ _ => True) : Spec [i64, i64, .bool] [.bool] :=
  fun (hp, prop_start, _stop_early, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h0 h : FullHdr) (vs0 vs : ArrVals)
      (saved0 max_lvl : Nat) (vals0 : List (BitVec 8))
      (lvl0 rsns0 trl0 : List (BitVec 32)) (R : Mem 64 → Prop),
      BbPropPre F_cur h vs prop_start.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0 ∧
      ArrLensOk h bbRoundArrs vs ∧
      BbRoundEntryRel RCtx F_cur h0 h vs0 vs ∧
      saved0 = h0.trail_end.toNat ∧
      vals0 = vs0.values ∧ lvl0 = vs0.level ∧ rsns0 = vs0.reason ∧ trl0 = vs0.trail ∧
      (Eq (h.At hp) ⋆ ArrSet h bbRoundArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BbPropPost F_cur h h' vs vs' prop_start.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0 ok →
        (Eq (h'.At hp) ⋆ ArrSet h' bbRoundArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- `F`-framed `kissat_backbone_analyze` contract carrying `bbRoundArrs`. -/
@[expose] public def bbAnalyzeRoundSpecWith (F : BackboneExtraFrame)
    (RCtx : BbRoundCtx := fun _ _ _ => True)
    (ABnd : FullHdr → FullHdr → Prop := fun _ _ => True) :
    Spec [i64, i32, i32, i64] [i32] :=
  fun (hp, c0, c1, saved, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h0 h : FullHdr) (vs0 vs : ArrVals) (max_lvl : Nat)
      (R : Mem 64 → Prop),
      BbAnalyzePre F_cur h vs c0 c1 saved.toNat ∧
      ArrLensOk h bbRoundArrs vs ∧
      BbRoundEntryRel RCtx F_cur h0 h vs0 vs ∧
      ABnd h0 h ∧
      BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat max_lvl
        vs0.values vs0.level vs0.reason vs0.trail
        h.trail_end.toNat h.cur_level.toNat vs.values vs.level vs.reason vs.trail ∧
      (Eq (h.At hp) ⋆ ArrSet h bbRoundArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (uip : BitVec 32) (mrk' : List (BitVec 8)) (m' : Mem 64),
        BbAnalyzePost F_cur h uip mrk' →
        (Eq (h.At hp) ⋆ ArrSet h bbRoundArrs { vs with mark := mrk' } ⋆ F hp h ⋆ R) m' →
        Q (uip, ()) m'

/-- `F`-framed `kissat_backbone_round` contract over `bbRoundArrs`. -/
@[expose] public def backboneRoundSpecWith (F : BackboneExtraFrame)
    (RCtx : BbRoundCtx := fun _ _ _ => True) : Spec [i64, i64, .bool] [i64] :=
  fun (hp, cand_n, _stop_early, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      BbRoundPre F_cur h vs cand_n.toNat ∧
      RCtx F_cur h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h bbRoundArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (keep' : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BbRoundPost F_cur h h' vs vs' keep'.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' bbRoundArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (keep', ()) m'

public theorem bbUnwindRoundSpecWith_le (F : BackboneExtraFrame)
    (hF : ∀ {hp h1 h2}, BbHdrFrame h1 h2 → F hp h1 = F hp h2) :
    (bbUnwindRoundSpecWith F).Le backboneBacktrackSpec := by
  rintro ⟨hp, saved, target_lvl, ⟨⟩⟩ m Q _ ⟨_, _, h, _, vs, _, R, hok, _, _, _, _, _, _, _, hm, hQ⟩
  let tail := bbRoundArrs.filter (· ∉ bbUnwindArrs)
  have hsub : bbUnwindArrs ⊆ bbRoundArrs := by decide
  have hm1 := ArrSet.carve_mem hsub bbRoundArrs_nodup bbUnwindArrs_nodup hp h vs
    (sep_cast hm (by ac_rfl) : (Eq (h.At hp) ⋆ ArrSet h bbRoundArrs vs ⋆ (F hp h ⋆ R)) m)
  rw [arrSet_bbUnwind] at hm1
  refine ⟨h, vs.values, vs.trail, ArrSet h tail vs ⋆ (F hp h ⋆ R), hok,
    sep_cast hm1 (by ac_rfl), fun vals' m' hu hm' => ?_⟩
  let h' := (h.set_trail_end saved).set_cur_level target_lvl
  let vs' := vs.set .values vals'
  have hm_sub : (Eq (h'.At hp) ⋆ ArrSet h' bbUnwindArrs vs' ⋆
      (ArrSet h tail vs ⋆ (F hp h ⋆ R))) m' := by
    rw [arrSet_bbUnwind]
    exact sep_cast hm'
      (by dsimp only [h', vs', FullHdr.set_trail_end, FullHdr.set_cur_level]; ac_rfl)
  have hm_out := ArrSet.merge_eq_mem hsub bbRoundArrs_nodup bbUnwindArrs_nodup hp (rfl : h.CfgEq h')
    (fun _ hn => ArrVals.get_set_of_not_mem (a := .values) (by decide) hn) hm_sub
  rw [hF (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : BbHdrFrame h h')] at hm_out
  exact hQ vals' m' hu (sep_cast hm_out (by ac_rfl))

public theorem bbPropRoundSpecWith_le_ext (ext0 : List (BitVec 64)) :
    (bbPropRoundSpecWith (bbExtFrame ext0)).Le backbonePropagateSpec := by
  rintro ⟨hp, ps, se, ⟨⟩⟩ m Q _
    ⟨F_cur, _, h, _, vs, s0, ml, v0, l0, r0, t0, R, hpre, _, _, _, _, _, _, _, hm, hQ⟩
  let tail := bbRoundArrs.filter (· ∉ bbPropArrs)
  have hsub : bbPropArrs ⊆ bbRoundArrs := by decide
  have hc := ArrSet.carve (h := h) (vs := vs) bbPropArrs hsub bbRoundArrs_nodup bbPropArrs_nodup
  rw [hc] at hm
  unfold bbExtFrame at hm
  have hm_e : ((Eq (h.At hp) ⋆ ArrSet h bbPropArrs vs ⋆ ArrSet h tail vs) ⋆
      bbExtInv hp ext0 ⋆ R) m := by
    dsimp only [tail]; exact sep_cast hm (by ac_rfl)
  obtain ⟨ext1, hm6_1, hrel_1, hm1⟩ := sep_bbExtInv_elim hm_e
  refine ⟨F_cur, h, ext1, vs, s0, ml, v0, l0, r0, t0, ArrSet h tail vs ⋆ R, hm6_1, hpre,
    sep_cast hm1 (by ac_rfl), fun ok h' ext2 vs' m' hm6_2 hrel_12 hpost hm' => ?_⟩
  rcases hpost.hdr_eq with ⟨te', c0', c1', asz', st', hhe⟩
  rcases hpost.arrs_eq with ⟨va', lv', rs', tr', hva⟩
  have hc_hh' : h.CfgEq h' := by rw [hhe]; rfl
  have hm_sub : (Eq (h'.At hp) ⋆ ArrSet h' bbPropArrs vs' ⋆
      (ArrSet h tail vs ⋆ (array64 (hp - 2304#64) ext2 ⋆ R))) m' := sep_cast hm' (by ac_rfl)
  have hm_mrg := ArrSet.merge_eq_mem hsub bbRoundArrs_nodup bbPropArrs_nodup hp hc_hh'
    (fun a hn => by
      rw [hva]
      show ((((vs.set .values va').set .level lv').set .reason rs').set .trail tr').get a = vs.get a
      exact (ArrVals.get_set_of_not_mem (a := .trail) (by decide) hn).trans <|
        (ArrVals.get_set_of_not_mem (a := .reason) (by decide) hn).trans <|
        (ArrVals.get_set_of_not_mem (a := .level) (by decide) hn).trans <|
          ArrVals.get_set_of_not_mem (a := .values) (by decide) hn)
    hm_sub
  have hrel_02 := m6ExtW2aRel_trans hrel_1 hrel_12
  refine hQ ok h' vs' m' hpost ?_
  have hm_p := sep_bbExtInv_intro (m := m') hm6_2 hrel_02
    (A := Eq (h'.At hp) ⋆ ArrSet h' bbRoundArrs vs')
    (R := R) (sep_cast hm_mrg (by ac_rfl))
  unfold bbExtFrame
  exact sep_cast hm_p (by ac_rfl)

public theorem bbAnalyzeRoundSpecWith_le (F : BackboneExtraFrame) :
    (bbAnalyzeRoundSpecWith F).Le backboneAnalyzeSpec := by
  rintro ⟨hp, c0, c1, saved, ⟨⟩⟩ m Q _ ⟨F_cur, _, h, _, vs, _, R, hpre, _, _, _, _, hm, hQ⟩
  let tail := bbRoundArrs.filter (· ∉ bbAnalyzeArrs)
  have hsub : bbAnalyzeArrs ⊆ bbRoundArrs := by decide
  have hm1 := ArrSet.carve_mem hsub bbRoundArrs_nodup bbAnalyzeArrs_nodup hp h vs
    (sep_cast hm (by ac_rfl) : (Eq (h.At hp) ⋆ ArrSet h bbRoundArrs vs ⋆ (F hp h ⋆ R)) m)
  refine ⟨F_cur, h, vs, ArrSet h tail vs ⋆ (F hp h ⋆ R), hpre, hm1,
    fun uip mrk' m' hpost hm' => ?_⟩
  let vs' := vs.set .mark mrk'
  have hm_out := ArrSet.merge_eq_mem hsub bbRoundArrs_nodup bbAnalyzeArrs_nodup hp (rfl : h.CfgEq h)
    (fun _ hn => ArrVals.get_set_of_not_mem (a := .mark) (by decide) hn)
    (by exact hm' : (Eq (h.At hp) ⋆ ArrSet h bbAnalyzeArrs vs' ⋆
      (ArrSet h tail vs ⋆ (F hp h ⋆ R))) m')
  exact hQ uip mrk' m' hpost (sep_cast hm_out (by ac_rfl))

/-! ## 3. Framed Callee Contracts for `kissat_binary_clauses_backbone_wp_framed` (`bbTopArrs`) -/

/-- Operations required on a parametric header frame `HFr` for
`kissat_binary_clauses_backbone_wp_framed`. -/
public structure BbHdrFrameOps (HFr : FullHdr → FullHdr → Prop) : Prop where
  refl : ∀ h, HFr h h
  trans : ∀ {h1 h2 h3}, HFr h1 h2 → HFr h2 h3 → HFr h1 h3
  cfg : ∀ {h1 h2}, HFr h1 h2 → h1.CfgEq h2
  cur_vars : ∀ {h1 h2}, HFr h1 h2 → h2.cur_vars = h1.cur_vars
  of_bb : ∀ {h1 h2}, BbHdrFrame h1 h2 → HFr h1 h2
  set_delayed_len : ∀ {h1 h2 v}, HFr h1 h2 → HFr h1 (h2.set_delayed_len v)

public theorem bbHdrFrame_ops : BbHdrFrameOps BbHdrFrame :=
  ⟨bbHdrFrame_refl, bbHdrFrame_trans, fun h => h.cfg, fun h => h.cur_vars, id,
   fun {h1 h2 v} h =>
     ⟨h.cfg, by simp [FullHdr.set_delayed_len, h.cur_vars],
      by simp [FullHdr.set_delayed_len, h.tmp_len],
      by simp [FullHdr.set_delayed_len, h.min_clr_len],
      by simp [FullHdr.set_delayed_len, h.extend_len],
      by simp [FullHdr.set_delayed_len, h.d_cur],
      by simp [FullHdr.set_delayed_len, h.d_val],
      by simp [FullHdr.set_delayed_len, h.first_reducible]⟩⟩

/-- Operations required on an abstract M6 extension relation `ExtRel` for
`kissat_binary_clauses_backbone_wp_framed`. -/
public structure BbExtRelOps (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop) : Prop where
  refl : ∀ ext, ExtRel ext ext
  trans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3

public theorem bbExtRel_ops : BbExtRelOps M6ExtW2aRel :=
  ⟨m6ExtW2aRel_refl, m6ExtW2aRel_trans⟩

/-- Generalized postcondition for `kissat_backbone_round` over `bbTopArrs` parameterized by header
frame `HFr` (`BbHdrFrame` canonically, `CfgEq ∧ cur_vars` in legacy `Shim`). -/
public structure BbTopRoundPost (F0 : CNF Nat) (F_cur : List (List Nat))
    (HFr : FullHdr → FullHdr → Prop) (h h' : FullHdr) (vs vs' : ArrVals) (keep : Nat) : Prop where
  hdr_fr : HFr h h'
  bounds : DenseHdrBounds h'
  arrs_ok : ArrLensOk h' bbTopArrs vs'
  witness : CoreWitnessInv F0 F_cur h' vs'
  watch_ok : DenseWatchLargeOk h' vs'
  mrk_zero : ∀ v < h'.max_vars.toNat, vs'.mark[v]?.getD 0#8 = 0#8
  arena_nodup : ArenaVarsNodup h'.arena_len.toNat vs'.arena
  last_learned_wf : LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned
  first_red_ok : FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena
  cur_level_zero : h'.cur_level = 0#64
  dense_zero : h'.dense_mode = 0#64
  fuel_eq : h'.fuel = h.fuel
  lit_mark_eq : vs'.lit_mark = vs.lit_mark
  glue_used23_eq : vs'.glue_used[23]? = vs.glue_used[23]?
  keep_le : keep ≤ 2 * h'.cur_vars.toNat
  keep_lt : ∀ i < keep, (vs'.work_stk1[i]?.getD 0#32).toNat < 2 * h'.cur_vars.toNat
  ucnt_le : (h'.res_sz &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≤ 2 * h'.cur_vars.toNat
  ucnt_ok : ∀ i < (h'.res_sz &&& 0x7FFFFFFFFFFFFFFF#64).toNat,
    (vs'.work_stk2[i]?.getD 0#32).toNat < 2 * h'.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs'.work_stk2[i]?.getD 0#32).toNat])

/-- Parameterized `BbTopPost` with abstract header frame `HFr` and extension relation `ExtRel`. -/
public structure BbTopPostWith (HFr : FullHdr → FullHdr → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) (hp : BitVec 64)
    (h h' : FullHdr) (F0 : CNF Nat) (ext ext' : List (BitVec 64))
    (vs vs' : ArrVals) (r : BitVec 64) : Prop where
  top_ok : BbTopOk hp h' F0 ext' vs'
  hdr_fr : HFr h h'
  ext_rel : ExtRel ext ext'
  cur_level_zero : h'.cur_level = 0#64
  probing_eq : h'.probing = h.probing
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat
  lit_mark_eq : vs'.lit_mark = vs.lit_mark
  glue_used23_eq : vs'.glue_used[23]? = vs.glue_used[23]?
  res_cases : r = 1#64 ∨ r = 20#64
  unsat_on_20 : r = 20#64 → F0.Unsat

public theorem BbTopPostWith.toBbTopPost {hp : BitVec 64} {h h' : FullHdr} {F0 : CNF Nat}
    {ext ext' : List (BitVec 64)} {vs vs' : ArrVals} {r : BitVec 64}
    (p : BbTopPostWith BbHdrFrame M6ExtW2aRel hp h h' F0 ext ext' vs vs' r) :
    BbTopPost hp h h' F0 ext ext' vs vs' r :=
  { top_ok := p.top_ok, hdr_fr := p.hdr_fr, ext_rel := p.ext_rel,
    cur_level_zero := p.cur_level_zero, probing_eq := p.probing_eq,
    fuel_le := p.fuel_le, lit_mark_eq := p.lit_mark_eq, glue_used23_eq := p.glue_used23_eq,
    res_cases := p.res_cases, unsat_on_20 := p.unsat_on_20 }

/-- `F`-framed `kissat_backtrack(h, 0)` contract carrying `bbTopArrs`. -/
@[expose] public def bbTopBacktrackSpecWith (F : BackboneExtraFrame) : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h bbTopArrs vs ∧ CoreWitnessInv F0 F_cur h vs ∧
      (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧ target_lvl = 0#64 ∧ h.cur_level ≠ 0#64 ∧
      h.dense_mode = 0#64 ∧ ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      (Eq (h.At hp) ⋆ ArrSet h bbTopArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs_ed : ArrVals) (m' : Mem 64),
        let vs' : ArrVals :=
          { vs_ed with mark := vs.mark, work_stk1 := vs.work_stk1, work_stk2 := vs.work_stk2 }
        BbHdrFrame h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs_ed →
        CoreWitnessInv F0 F_cur h' vs_ed → (h'.oom = 0#64 → DenseWatchLargeOk h' vs_ed) →
        h'.cur_level = 0#64 → h'.dense_mode = h.dense_mode → h'.probing = h.probing →
        h'.oom = h.oom → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        vs_ed.arena = vs.arena → vs_ed.last_learned = vs.last_learned →
        vs_ed.lit_mark = vs.lit_mark → vs_ed.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' bbTopArrs vs' ⋆ F hp h' ⋆ R) m' → Q () m'

/-- `F`-framed `kissat_search_propagate` contract carrying `bbTopArrs` + M6 extension. -/
@[expose] public def bbTopSearchPropSpecWith (F : BackboneExtraFrame)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) :
    Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧ ArrLensOk h bbTopArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbTopArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs_ed : ArrVals)
        (m' : Mem 64),
        let vs' : ArrVals :=
          { vs_ed with mark := vs.mark, work_stk1 := vs.work_stk1, work_stk2 := vs.work_stk2 }
        M6Geom hp ext' → ExtRel ext ext' → BbHdrFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' enterDenseArrs vs_ed → CoreWitnessInv F0 F_cur h' vs_ed →
        (h'.oom = 0#64 → DenseWatchLargeOk h' vs_ed) →
        ArenaVarsNodup h'.arena_len.toNat vs_ed.arena →
        LastLearnedWf h'.arena_len.toNat vs_ed.arena vs_ed.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs_ed.arena →
        h'.cur_level = 0#64 → h'.dense_mode = 0#64 → h'.probing = h.probing →
        h'.fuel.toNat ≤ h.fuel.toNat → (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (r = 1#64 → F0.Unsat) →
        vs_ed.lit_mark = vs.lit_mark → vs_ed.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' bbTopArrs vs' ⋆ F hp h' ⋆
          R) m' →
        Q (r, ()) m'

/-- `F`-framed `kissat_flush_trail` contract carrying `bbTopArrs` + M6 extension. -/
@[expose] public def bbTopFlushTrailSpecWith (F : BackboneExtraFrame)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) :
    Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧ ArrLensOk h bbTopArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧ DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbTopArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs_ed : ArrVals)
        (m' : Mem 64),
        let vs' : ArrVals :=
          { vs_ed with mark := vs.mark, work_stk1 := vs.work_stk1, work_stk2 := vs.work_stk2 }
        M6Geom hp ext' → ExtRel ext ext' → BbHdrFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' enterDenseArrs vs_ed → (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs_ed) →
        DenseWatchLargeOk h' vs_ed →
        ArenaVarsNodup h'.arena_len.toNat vs_ed.arena →
        LastLearnedWf h'.arena_len.toNat vs_ed.arena vs_ed.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs_ed.arena →
        h'.cur_level = 0#64 → h'.dense_mode = 0#64 → h'.probing = h.probing →
        h'.fuel.toNat ≤ h.fuel.toNat → (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs_ed.lit_mark = vs.lit_mark → vs_ed.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' bbTopArrs vs' ⋆ F hp h' ⋆
          R) m' →
        Q (r, ()) m'

/-- `F`-framed `kissat_assign_unit` contract carrying `bbTopArrs`. -/
@[expose] public def bbTopAssignUnitSpecWith (F : BackboneExtraFrame) :
    Spec [i64, i32] [.bool] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h bbTopArrs vs ∧ CoreWitnessInv F0 F_cur h vs ∧
      (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧ ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]) ∧
      (Eq (h.At hp) ⋆ ArrSet h bbTopArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs_ed : ArrVals) (m' : Mem 64),
        let vs' : ArrVals :=
          { vs_ed with mark := vs.mark, work_stk1 := vs.work_stk1, work_stk2 := vs.work_stk2 }
        BbHdrFrame h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs_ed →
        CoreWitnessInv F0 F_cur h' vs_ed → (h'.oom = 0#64 → DenseWatchLargeOk h' vs_ed) →
        h'.cur_level = 0#64 → h'.dense_mode = 0#64 →
        h'.probing = h.probing → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        vs_ed.arena = vs.arena → vs_ed.last_learned = vs.last_learned →
        vs_ed.lit_mark = vs.lit_mark → vs_ed.glue_used[23]? = vs.glue_used[23]? →
        (ok = false → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' bbTopArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- Shared canonical witness invariants available at `kissat_schedule_backbone_candidates` and
`kissat_keep_backbone_candidates` call sites inside `kissat_binary_clauses_backbone`. -/
public structure BbTopStateWitness (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  bounds : DenseHdrBounds h
  witness : CoreWitnessInv F0 F_cur h vs
  watch_ok : h.oom = 0#64 → DenseWatchLargeOk h vs
  arena_nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  last_learned_wf : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned
  mrk_zero : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8
  cur_level_zero : h.cur_level = 0#64
  dense_zero : h.dense_mode = 0#64

/-- `F`-framed `kissat_schedule_backbone_candidates` contract carrying `bbTopArrs`. -/
@[expose] public def bbTopSchedSpecWith (F : BackboneExtraFrame)
    (FlEq : List (BitVec 32) → List (BitVec 32) → Prop := Eq) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      BbSchedOk h vs.flags vs.values vs.work_stk1 ∧
      ArrLensOk h bbTopArrs vs ∧
      BbTopStateWitness F0 F_cur h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h bbTopArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (cand_n : BitVec 64) (fl' ws1' : List (BitVec 32)) (m' : Mem 64),
        let vs' : ArrVals := { vs with flags := fl', work_stk1 := ws1' }
        fl'.length = vs.flags.length →
        FlEq vs.flags fl' →
        ws1'.length = vs.work_stk1.length →
        cand_n.toNat ≤ 2 * h.cur_vars.toNat →
        (∀ i < cand_n.toNat, (ws1'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
        (Eq (h.At hp) ⋆ ArrSet h bbTopArrs vs' ⋆ F hp h ⋆ R) m' →
        Q (cand_n, ()) m'

/-- `F`-framed `kissat_keep_backbone_candidates` contract carrying `bbTopArrs`. -/
@[expose] public def bbTopKeepSpecWith (F : BackboneExtraFrame)
    (KBnd : FullHdr → ArrVals → BitVec 64 → Prop := fun _ _ _ => True) :
    Spec [i64, i64] [] :=
  fun (hp, cand_n, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      BbKeepOk cand_n.toNat vs.flags vs.work_stk1 ∧
      KBnd h vs cand_n ∧
      ArrLensOk h bbTopArrs vs ∧
      BbTopStateWitness F0 F_cur h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h bbTopArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (fl' : List (BitVec 32)) (m' : Mem 64),
        let vs' : ArrVals := { vs with flags := fl' }
        fl'.length = vs.flags.length →
        (Eq (h.At hp) ⋆ ArrSet h bbTopArrs vs' ⋆ F hp h ⋆ R) m' →
        Q () m'

/-- `F`-framed `kissat_backbone_round` contract carrying `bbTopArrs`, abstract header frame
`HFr`, and M6 extension relation `ExtRel`. -/
@[expose] public def bbTopRoundSpecWith (F : BackboneExtraFrame)
    (HFr : FullHdr → FullHdr → Prop := BbHdrFrame)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) :
    Spec [i64, i64, .bool] [i64] :=
  fun (hp, cand_n, _stop_early, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ BbRoundPre F_cur h vs cand_n.toNat ∧
      DenseHdrBounds h ∧ ArrLensOk h bbTopArrs vs ∧ CoreWitnessInv F0 F_cur h vs ∧
      DenseWatchLargeOk h vs ∧ ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbTopArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (keep' : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' →
        BbTopRoundPost F0 F_cur HFr h h' vs vs' keep'.toNat →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' bbTopArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (keep', ()) m'

/-- `F`-framed `kissat_get_watermark4` contract carrying `bbTopArrs`. -/
@[expose] public def bbTopWm4GetSpecWith (F : BackboneExtraFrame) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ ArrLensOk h bbTopArrs vs ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbTopArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (wm4 : BitVec 64) (m' : Mem 64),
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbTopArrs vs ⋆ F hp h ⋆ R) m' →
        Q (wm4, ()) m'

/-- `F`-framed `kissat_set_watermark4` contract carrying `bbTopArrs` and preserving all core,
backbone, and `M6HdrScratchPres` fields across legacy `m6HdrW2aSpec` adapters. -/
@[expose] public def bbTopWm4SetSpecWith (F : BackboneExtraFrame)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) :
    Spec [i64, i64] [] :=
  fun (hp, _val, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ ArrLensOk h bbTopArrs vs ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbTopArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (vs_ed : ArrVals) (m' : Mem 64),
        let vs' : ArrVals :=
          { vs with
            phases := vs_ed.phases, phases_target := vs_ed.phases_target,
            phases_best := vs_ed.phases_best, heap := vs_ed.heap, pos := vs_ed.pos,
            q_stamp := vs_ed.q_stamp, score := vs_ed.score, wsort := vs_ed.wsort }
        M6Geom hp ext' → ExtRel ext ext' → BbHdrFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' bbTopArrs vs' →
        h'.cur_level = h.cur_level → h'.trail_end = h.trail_end →
        h'.propagated = h.propagated → h'.arena_len = h.arena_len →
        h'.wlen = h.wlen → h'.dense_mode = h.dense_mode →
        h'.inconsistent = h.inconsistent → h'.fuel = h.fuel → h'.probing = h.probing →
        h'.oom = h.oom →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' bbTopArrs vs' ⋆
          F hp h' ⋆ R) m' → Q () m'

/-- Full parametric `F`-framed specification of `kissat_binary_clauses_backbone` with header frame
`HFr` and extension relation `ExtRel`. -/
@[expose] public def binaryClausesBackboneFullSpecWith (F : BackboneExtraFrame)
    (HFr : FullHdr → FullHdr → Prop := BbHdrFrame)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel) :
    Spec [i64, i64] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      BbTopOk hp h F0 ext vs ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbTopArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
        BbTopPostWith HFr ExtRel hp h h' F0 ext ext' vs vs' r →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' bbTopArrs vs' ⋆
          F hp h' ⋆ R) m' → Q (r, ()) m'

/-! ## 4. Specialization Bridges to `backboneEmpFrame` -/

private theorem arrSet_bbTop_enterDense_merge {h h' : FullHdr} {vs vs_ed : ArrVals}
    (hcfg : h.CfgEq h') :
    ArrSet h bbTopArrs vs =
      (ArrSet h enterDenseArrs vs ⋆ ArrSet h [.mark, .work_stk1, .work_stk2] vs) ∧
    ArrSet h' bbTopArrs
      { vs_ed with mark := vs.mark, work_stk1 := vs.work_stk1, work_stk2 := vs.work_stk2 } =
      (ArrSet h' enterDenseArrs vs_ed ⋆ ArrSet h [.mark, .work_stk1, .work_stk2] vs) := by
  let vs' : ArrVals :=
    ((vs_ed.set .mark vs.mark).set .work_stk1 vs.work_stk1).set .work_stk2 vs.work_stk2
  have h1 := arrSet_carve_bbTop_enterDense h vs
  have h2 := arrSet_carve_bbTop_enterDense h' vs'
  have hed : ArrSet h' enterDenseArrs vs' = ArrSet h' enterDenseArrs vs_ed :=
    ArrSet.congr_vals fun a ha =>
      have hn : a ∉ ([.mark, .work_stk1, .work_stk2] : List ArrayFieldTag) := by
        revert a ha; decide
      (ArrVals.get_set_of_not_mem (a := .work_stk2) (by decide) hn).trans <|
      (ArrVals.get_set_of_not_mem (a := .work_stk1) (by decide) hn).trans <|
        ArrVals.get_set_of_not_mem (a := .mark) (by decide) hn
  have htl : ArrSet h' [.mark, .work_stk1, .work_stk2] vs' =
      ArrSet h [.mark, .work_stk1, .work_stk2] vs := by
    rw [← ArrSet.congr_hdr hcfg]
    exact ArrSet.congr_vals (forall_mem_cons rfl (forall_mem_cons rfl (forall_mem_cons rfl
      forall_mem_nil)))
  rw [hed, htl] at h2
  exact ⟨h1, h2⟩

public theorem bbTopBacktrackSpecWith_le_emp :
    (bbTopBacktrackSpecWith backboneEmpFrame).Le bbBacktrackSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q _ ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hwat, htl, hne, hdm, hnd, hll, hm,
    hQ⟩
  dsimp only [bbBacktrackSpec, bbBacktrackSpecWith, backboneEmpFrame] at hm ⊢
  have hmerge := arrSet_bbTop_enterDense_merge (h' := h) (vs := vs) (vs_ed := vs) rfl
  rw [hmerge.1] at hm
  refine ⟨h, F0, F_cur, vs, ArrSet h [.mark, .work_stk1, .work_stk2] vs ⋆ R,
    hb, arrLensOk_mono (by decide) hlen, hw, hwat, htl, hne, hdm, hnd, hll,
    sep_cast hm (by ac_rfl),
    fun h' vs_ed m' hfr hb' hlen' hw' hwat' hcl' hdm' hpr' hoo' hfu' hal' har' hll' hlm' hgu' hm' =>
      ?_⟩
  have hm2 := arrSet_bbTop_enterDense_merge (vs := vs) (vs_ed := vs_ed) hfr.cfg
  refine hQ h' vs_ed m' hfr hb' hlen' hw' hwat' hcl' hdm' hpr' hoo' hfu' hal' har' hll' hlm' hgu' ?_
  rw [hm2.2]; simp only [backboneEmpFrame]; exact sep_cast hm' (by ac_rfl)

public theorem bbTopSearchPropSpecWith_le_emp :
    (bbTopSearchPropSpecWith backboneEmpFrame).Le bbSearchPropSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q _ ⟨h, F0, F_cur, ext, vs, R, hmg, hb, hmc, hlen, hw, hwat, hnd, hll, hfrok,
    hcl, hdm, hm, hQ⟩
  dsimp only [bbSearchPropSpec, bbSearchPropSpecWith, backboneEmpFrame] at hm ⊢
  have hmerge := arrSet_bbTop_enterDense_merge (h' := h) (vs := vs) (vs_ed := vs) rfl
  rw [hmerge.1] at hm
  refine ⟨h, F0, F_cur, ext, vs, ArrSet h [.mark, .work_stk1, .work_stk2] vs ⋆ R,
    hmg, hb, hmc, arrLensOk_mono (by decide) hlen, hw, hwat, hnd, hll, hfrok, hcl, hdm,
    sep_cast hm (by ac_rfl),
    fun r h' ext' vs_ed m' hmg' hextr hfr hb' hlen' hw' hwat' hnd' hll' hfrok' hcl' hdm' hpr' hfu'
      hr huns hlm' hgu' hm' => ?_⟩
  have hm2 := arrSet_bbTop_enterDense_merge (vs := vs) (vs_ed := vs_ed) hfr.cfg
  refine hQ r h' ext' vs_ed m' hmg' hextr hfr hb' hlen' hw' hwat' hnd' hll' hfrok' hcl' hdm' hpr'
    hfu' hr huns hlm' hgu' ?_
  rw [hm2.2]; simp only [backboneEmpFrame]; exact sep_cast hm' (by ac_rfl)

public theorem bbTopFlushTrailSpecWith_le_emp :
    (bbTopFlushTrailSpecWith backboneEmpFrame).Le bbFlushTrailSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q _ ⟨h, F0, ext, vs, R, hmg, hb, hmc, hlen, hw, hwat, hnd, hll, hfrok, hcl, hdm,
    hm, hQ⟩
  dsimp only [bbFlushTrailSpec, bbFlushTrailSpecWith, backboneEmpFrame] at hm ⊢
  have hmerge := arrSet_bbTop_enterDense_merge (h' := h) (vs := vs) (vs_ed := vs) rfl
  rw [hmerge.1] at hm
  refine ⟨h, F0, ext, vs, ArrSet h [.mark, .work_stk1, .work_stk2] vs ⋆ R,
    hmg, hb, hmc, arrLensOk_mono (by decide) hlen, hw, hwat, hnd, hll, hfrok, hcl, hdm,
    sep_cast hm (by ac_rfl),
    fun r h' ext' vs_ed m' hmg' hextr hfr hb' hlen' hw' hwat' hnd' hll' hfrok' hcl' hdm' hpr' hfu'
      hr huns hlm' hgu' hm' => ?_⟩
  have hm2 := arrSet_bbTop_enterDense_merge (vs := vs) (vs_ed := vs_ed) hfr.cfg
  refine hQ r h' ext' vs_ed m' hmg' hextr hfr hb' hlen' hw' hwat' hnd' hll' hfrok' hcl' hdm' hpr'
    hfu' hr huns hlm' hgu' ?_
  rw [hm2.2]; simp only [backboneEmpFrame]; exact sep_cast hm' (by ac_rfl)

public theorem bbTopAssignUnitSpecWith_le_emp :
    (bbTopAssignUnitSpecWith backboneEmpFrame).Le bbAssignUnitSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q _ ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hwat, hnd, hll, hcl, hdm, hlt,
    hent, hm, hQ⟩
  dsimp only [bbAssignUnitSpec, bbAssignUnitSpecWith, backboneEmpFrame] at hm ⊢
  have hmerge := arrSet_bbTop_enterDense_merge (h' := h) (vs := vs) (vs_ed := vs) rfl
  rw [hmerge.1] at hm
  refine ⟨h, F0, F_cur, vs, ArrSet h [.mark, .work_stk1, .work_stk2] vs ⋆ R,
    hb, arrLensOk_mono (by decide) hlen, hw, hwat, hnd, hll, hcl, hdm, hlt, hent,
    sep_cast hm (by ac_rfl),
    fun ok h' vs_ed m' hfr hb' hlen' hw' hwat' hcl' hdm' hpr' hfu' hal' har' hll' hlm' hgu' huns hm'
      => ?_⟩
  have hm2 := arrSet_bbTop_enterDense_merge (vs := vs) (vs_ed := vs_ed) hfr.cfg
  refine hQ ok h' vs_ed m' hfr hb' hlen' hw' hwat' hcl' hdm' hpr' hfu' hal' har' hll' hlm' hgu' huns
    ?_
  rw [hm2.2]; simp only [backboneEmpFrame]; exact sep_cast hm' (by ac_rfl)

public theorem bbTopSchedSpecWith_le_emp :
    (bbTopSchedSpecWith backboneEmpFrame).Le scheduleBackboneCandidatesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q _ ⟨_, _, h, vs, R, hok, _, _, hm, hQ⟩
  let tail := bbTopArrs.filter (· ∉ bbSchedArrs)
  have hsub : bbSchedArrs ⊆ bbTopArrs := by decide
  have hm1 := ArrSet.carve_mem hsub bbTopArrs_nodup bbSchedArrs_nodup hp h vs
    (by simpa only [backboneEmpFrame, sep_emp, sep_assoc] using hm :
      (Eq (h.At hp) ⋆ ArrSet h bbTopArrs vs ⋆ R) m)
  rw [arrSet_bbSched] at hm1
  refine ⟨h, vs.flags, vs.values, vs.work_stk1, ArrSet h tail vs ⋆ R, hok,
    sep_cast hm1 (by ac_rfl), fun cn ws1' m' hcn hws hlt hm' => ?_⟩
  let vs' := vs.set .work_stk1 ws1'
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h bbSchedArrs vs' ⋆ (ArrSet h tail vs ⋆ R)) m' := by
    rw [arrSet_bbSched]; exact sep_cast hm' (by ac_rfl)
  have hm_out := ArrSet.merge_eq_mem hsub bbTopArrs_nodup bbSchedArrs_nodup hp (rfl : h.CfgEq h)
    (fun _ hn => ArrVals.get_set_of_not_mem (a := .work_stk1) (by decide) hn) hm_sub
  exact hQ cn vs.flags ws1' m' rfl rfl hws hcn hlt
    (by simpa only [backboneEmpFrame, arrset_simp, sep_emp, sep_assoc] using hm_out)

public theorem bbTopKeepSpecWith_le_emp :
    (bbTopKeepSpecWith backboneEmpFrame).Le keepBackboneCandidatesSpec := by
  rintro ⟨hp, cn, ⟨⟩⟩ m Q _ ⟨_, _, h, vs, R, hok, _, _, _, hm, hQ⟩
  let tail := bbTopArrs.filter (· ∉ bbKeepArrs)
  have hsub : bbKeepArrs ⊆ bbTopArrs := by decide
  have hm1 := ArrSet.carve_mem hsub bbTopArrs_nodup bbKeepArrs_nodup hp h vs
    (by simpa only [backboneEmpFrame, sep_emp, sep_assoc] using hm :
      (Eq (h.At hp) ⋆ ArrSet h bbTopArrs vs ⋆ R) m)
  rw [arrSet_bbKeep] at hm1
  refine ⟨h, vs.flags, vs.work_stk1, ArrSet h tail vs ⋆ R, hok,
    sep_cast hm1 (by ac_rfl), fun fl' m' hfl hm' => ?_⟩
  let vs' := vs.set .flags fl'
  have hm_sub : (Eq (h.At hp) ⋆ ArrSet h bbKeepArrs vs' ⋆ (ArrSet h tail vs ⋆ R)) m' := by
    rw [arrSet_bbKeep]; exact sep_cast hm' (by ac_rfl)
  have hm_out := ArrSet.merge_eq_mem hsub bbTopArrs_nodup bbKeepArrs_nodup hp (rfl : h.CfgEq h)
    (fun _ hn => ArrVals.get_set_of_not_mem (a := .flags) (by decide) hn) hm_sub
  exact hQ fl' m' hfl
    (by simpa only [backboneEmpFrame, arrset_simp, sep_emp, sep_assoc] using hm_out)

public theorem bbTopRoundSpecWith_le_emp :
    (bbTopRoundSpecWith backboneEmpFrame BbHdrFrame M6ExtW2aRel).Le backboneRoundSpec := by
  rintro ⟨hp, cn, se, ⟨⟩⟩ m Q _
    ⟨F0, F_cur, h, ext, vs, R, hm6, hpre, hb, hlen, hw, hwat, hnd, hll, hfrok, hdm, hm, hQ⟩
  let tail := bbTopArrs.filter (· ∉ bbRoundArrs)
  have hsub : bbRoundArrs ⊆ bbTopArrs := by decide
  have hm1 := ArrSet.carve_mem hsub bbTopArrs_nodup bbRoundArrs_nodup hp h vs
    (by
      dsimp only [backboneEmpFrame] at hm
      exact sep_cast hm (by simp only [sep_emp, sep_assoc]; ac_rfl) :
      (Eq (h.At hp) ⋆ ArrSet h bbTopArrs vs ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m)
  refine ⟨F_cur, h, ext, vs, ArrSet h tail vs ⋆ R, hm6, hpre,
    sep_cast hm1 (by dsimp only [tail]; ac_rfl),
    fun kp' h' ext' vs_r' m' hm6' hextr hpost hm' => ?_⟩
  rcases hpost.hdr_rel with ⟨asz', c0', c1', rsz', st', rfl⟩
  let h_n :=
    ((((h.set_ant_sz asz').set_confl_lit0 c0').set_confl_lit1 c1').set_res_sz rsz').set_search_ticks
      st'
  have hfr_n : BbHdrFrame h h_n := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let vs' : ArrVals := ArrVals.patch bbRoundArrs vs vs_r'
  have hm_out := ArrSet.merge_patch_mem hsub bbTopArrs_nodup bbRoundArrs_nodup hp hfr_n.cfg
    (sep_cast hm' (by dsimp only [tail]; ac_rfl) :
      (Eq (h_n.At hp) ⋆ ArrSet h_n bbRoundArrs vs_r' ⋆
        (ArrSet h (bbTopArrs.filter (· ∉ bbRoundArrs)) vs ⋆
          (array64 (hp - 2304#64) ext' ⋆ R))) m')
  have hb_n : DenseHdrBounds h_n :=
    { max_vars_lt := hb.max_vars_lt, arena_cap_lt := hb.arena_cap_lt
      wcap_lt := hpost.hdr_ok.wcap_lt, cur_vars_le := hpost.hdr_ok.cur_vars_le
      arena_len_le := hb.arena_len_le, wlen_le := hpost.hdr_ok.wlen_le
      trail_end_le := hpost.hdr_ok.trail_end_le, propagated_le := hb.propagated_le }
  have hlen_n : ArrLensOk h_n bbTopArrs vs' := ArrLensOk.patch hfr_n.cfg hlen hpost.hdr_ok.arrs_ok
  have e_va : vs'.values = vs_r'.values := ArrVals.patch_get_of_mem (a := .values) (by decide)
  have e_lv : vs'.level = vs_r'.level := ArrVals.patch_get_of_mem (a := .level) (by decide)
  have e_rs : vs'.reason = vs_r'.reason := ArrVals.patch_get_of_mem (a := .reason) (by decide)
  have e_tr : vs'.trail = vs_r'.trail := ArrVals.patch_get_of_mem (a := .trail) (by decide)
  have e_mk : vs'.mark = vs_r'.mark := ArrVals.patch_get_of_mem (a := .mark) (by decide)
  have e_wv : vs'.watch_vec = vs.watch_vec :=
    (ArrVals.patch_get_of_mem (a := .watch_vec) (by decide)).trans hpost.watch_vec_eq
  have e_ws : vs'.watch_stk = vs.watch_stk :=
    (ArrVals.patch_get_of_mem (a := .watch_stk) (by decide)).trans hpost.watch_stk_eq
  have e_w1 : vs'.work_stk1 = vs_r'.work_stk1 :=
    ArrVals.patch_get_of_mem (a := .work_stk1) (by decide)
  have e_w2 : vs'.work_stk2 = vs_r'.work_stk2 :=
    ArrVals.patch_get_of_mem (a := .work_stk2) (by decide)
  have e_ar : vs'.arena = vs.arena := ArrVals.patch_get_of_not_mem (a := .arena) (by decide)
  have e_tp : vs'.trail_pos = vs.trail_pos :=
    ArrVals.patch_get_of_not_mem (a := .trail_pos) (by decide)
  have e_ft : vs'.frame_trail = vs.frame_trail :=
    ArrVals.patch_get_of_not_mem (a := .frame_trail) (by decide)
  have e_ll : vs'.last_learned = vs.last_learned :=
    ArrVals.patch_get_of_not_mem (a := .last_learned) (by decide)
  have hw_n : CoreWitnessInv F0 F_cur h_n vs' :=
    CoreWitnessInv.of_bbRound hw hpre.cur_level_zero rfl
      rfl hpre.cur_level_zero rfl rfl rfl rfl
      e_ar e_wv e_ws e_tp e_ft
      (by rw [e_va, e_lv, e_rs, e_tr]; exact hpost.trail_inv)
  have hpr_n : BbTopRoundPost F0 F_cur BbHdrFrame h h_n vs vs' kp'.toNat :=
    { hdr_fr := hfr_n
      bounds := hb_n
      arrs_ok := hlen_n
      witness := hw_n
      watch_ok := Proofs.Dense.denseWatchLargeOk_congr hwat rfl rfl rfl rfl e_ar e_wv e_ws
      mrk_zero := by rw [e_mk]; exact hpost.mrk_zero
      arena_nodup := by rw [e_ar]; exact hnd
      last_learned_wf := by rw [e_ar, e_ll]; exact hll
      first_red_ok := by rw [FirstReducibleOk, e_ar]; exact hfrok
      cur_level_zero := hpre.cur_level_zero
      dense_zero := hdm
      fuel_eq := rfl
      lit_mark_eq := ArrVals.patch_get_of_not_mem (a := .lit_mark) (by decide)
      glue_used23_eq :=
        congrArg (·[23]?) (ArrVals.patch_get_of_not_mem (a := .glue_used) (by decide))
      keep_le := hpost.keep_le
      keep_lt := by rw [e_w1]; exact hpost.keep_lt
      ucnt_le := hpost.ucnt_le
      ucnt_ok := by rw [e_w2]; exact hpost.ucnt_ok }
  refine hQ kp' h_n ext' vs' m' hm6' hextr hpr_n ?_
  dsimp only [backboneEmpFrame]
  exact sep_cast hm_out (by simp only [sep_emp, sep_assoc]; ac_rfl)

public theorem bbTopWm4GetSpecWith_le_emp :
    (bbTopWm4GetSpecWith backboneEmpFrame).Le getWatermark4Spec := by
  rintro ⟨hp, ⟨⟩⟩ m Q _ ⟨h, ext, vs, R, hmg, _, _, hm, hQ⟩
  simp only [backboneEmpFrame] at hm
  refine ⟨ext, Eq (h.At hp) ⋆ ArrSet h bbTopArrs vs ⋆ R, hmg,
    sep_cast hm (by simp only [sep_emp, sep_assoc]; ac_rfl), fun wm4 _ hm' => ?_⟩
  refine hQ wm4 m ?_
  simp only [backboneEmpFrame]
  exact sep_cast hm' (by simp only [sep_emp, sep_assoc]; ac_rfl)

public theorem bbTopWm4SetSpecWith_le_emp :
    (bbTopWm4SetSpecWith backboneEmpFrame).Le setWatermark4Spec := by
  rintro ⟨hp, val, ⟨⟩⟩ m Q _ ⟨h, ext, vs, R, hmg, hb, hl, hm, hQ⟩
  simp only [backboneEmpFrame] at hm
  refine ⟨ext, Eq (h.At hp) ⋆ ArrSet h bbTopArrs vs ⋆ R, hmg,
    sep_cast hm (by simp only [sep_emp, sep_assoc]; ac_rfl),
    fun ext' m' hex hm' => ?_⟩
  have hvs : ({ vs with
      phases := vs.phases, phases_target := vs.phases_target, phases_best := vs.phases_best,
      heap := vs.heap, pos := vs.pos, q_stamp := vs.q_stamp, score := vs.score,
      wsort := vs.wsort } : ArrVals) = vs := by cases vs; rfl
  refine hQ h ext' vs m' (hex ▸ m6Geom_wm4Write hmg val) (hex ▸ m6ExtW2aRel_wm4Write ext val)
    (bbHdrFrame_refl h) hb (by simpa only [hvs] using hl) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl ?_
  simp only [backboneEmpFrame]
  rw [hvs]
  exact sep_cast hm' (by simp only [sep_emp, sep_assoc]; ac_rfl)

end LeanQbe.T.Examples.Kissat.Proofs.Backbone
