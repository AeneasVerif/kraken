/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_schedule_backbone_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_keep_backbone_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_analyze
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_round
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_binary_clauses_backbone
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas

/-!
# Framed Callee Contracts & Extra-Frame Bridges for `Proofs.Backbone` (`Proofs.Backbone.Deps`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
Defines:
1. `BackboneExtraFrame`, `backboneEmpFrame`, and `BbHdrFrame` / `M6ExtW2aRel` composition helpers.
2. Small-footprint framed external callee contracts (`bbBacktrackSpecWith`, `bbSearchPropSpecWith`,
   `bbPrioritizeBinSpecWith`, `bbAssignUnitSpecWith`) and their `backboneEmpFrame` specializations.
3. Frame-parameterized top-level contract `binaryClausesBackboneSpecWith` (reused by
   `Proof.Backbone.Shim` with legacy `denseExtraFrame`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backbone

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Backbone

/-! ## 1. Extra-Frame Type, `BbHdrFrame` & `wm4Write` Lemmas -/

/-- Extra heap frame parameterized by `(hp, h)` (instantiated to `emp` in `Proofs.Backbone` and
to the `17`-array `FullMem` hole in `Proof.Backbone.Shim`). -/
public abbrev BackboneExtraFrame := BitVec 64 → FullHdr → Mem 64 → Prop

/-- Empty extra frame for pure canonical `Spec.Backbone` proofs. -/
@[expose] public def backboneEmpFrame : BackboneExtraFrame := fun _ _ => emp

public theorem backboneEmpFrame_pres :
    ∀ {hp h1 h2}, BbHdrFrame h1 h2 → backboneEmpFrame hp h1 = backboneEmpFrame hp h2 :=
  fun _ => rfl

public theorem bbHdrFrame_refl (h : FullHdr) : BbHdrFrame h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem bbHdrFrame_trans {h1 h2 h3 : FullHdr}
    (h12 : BbHdrFrame h1 h2) (h23 : BbHdrFrame h2 h3) : BbHdrFrame h1 h3 :=
  ⟨h12.cfg.trans h23.cfg, h23.cur_vars.trans h12.cur_vars, h23.tmp_len.trans h12.tmp_len,
   h23.min_clr_len.trans h12.min_clr_len, h23.extend_len.trans h12.extend_len,
   h23.d_cur.trans h12.d_cur, h23.d_val.trans h12.d_val⟩

public theorem bbHdrFrame_of_roundRel {h h' : FullHdr} (hr : BbRoundHdrRel h h') :
    BbHdrFrame h h' := by
  rcases hr with ⟨asz', c0', c1', rsz', st', rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem denseM6CapBounds_of_cfg {h h' : FullHdr} (hc : h.CfgEq h')
    (hb : DenseM6CapBounds h) : DenseM6CapBounds h' := by
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hc
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hc
  exact
    { delayed_cap_lt := by simpa only [hdc] using hb.delayed_cap_lt
      scratch_cap_lt := by simpa only [hsc] using hb.scratch_cap_lt }

public theorem m6ExtW2aRel_refl (ext : List (BitVec 64)) : M6ExtW2aRel ext ext :=
  fun hi => ⟨hi, fun _ _ _ => rfl⟩

public theorem m6ExtW2aRel_trans {e0 e1 e2 : List (BitVec 64)}
    (h01 : M6ExtW2aRel e0 e1) (h12 : M6ExtW2aRel e1 e2) : M6ExtW2aRel e0 e2 :=
  fun hi0 =>
    let ⟨hi1, hp01⟩ := h01 hi0
    let ⟨hi2, hp12⟩ := h12 hi1
    ⟨hi2, fun k h1 h8 => (hp12 k h1 h8).trans (hp01 k h1 h8)⟩

public theorem m6Geom_wm4Write {hp : BitVec 64} {ext : List (BitVec 64)} (hg : M6Geom hp ext)
    (v : BitVec 64) : M6Geom hp (wm4Write ext v) := by
  unfold wm4Write
  split
  · exact hg.set wm4Word _
  · exact hg

public theorem m6ExtW2aRel_wm4Write (ext : List (BitVec 64)) (v : BitVec 64) :
    M6ExtW2aRel ext (wm4Write ext v) := by
  intro ⟨hlen, h0⟩
  unfold wm4Write
  rw [ite_eq_left h0]
  refine ⟨⟨by rw [List.length_set]; exact hlen, ?_⟩, fun k hk1 _ => ?_⟩
  · rw [List.getElem?_set_ne (by decide : wm4Word ≠ 0)]; exact h0
  · rw [List.getElem?_set_ne (by unfold wm4Word; omega)]

/-! ## 2. Framed External Callee Contracts (`backtrack`, `search_prop`, `prioritize`, `assign_unit`)
-/

/-- Framed `enterDenseArrs` contract for `kissat_backtrack(h, 0)`. -/
@[expose] public def bbBacktrackSpecWith (F : BackboneExtraFrame) : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h enterDenseArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      target_lvl = 0#64 ∧ h.cur_level ≠ 0#64 ∧
      h.dense_mode = 0#64 ∧ ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      (Eq (h.At hp) ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BbHdrFrame h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → (h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        h'.cur_level = 0#64 → h'.dense_mode = h.dense_mode → h'.probing = h.probing →
        h'.oom = h.oom → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        vs'.arena = vs.arena → vs'.last_learned = vs.last_learned →
        vs'.lit_mark = vs.lit_mark → vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' enterDenseArrs vs' ⋆ F hp h' ⋆ R) m' → Q () m'

public abbrev bbBacktrackSpec : Spec [i64, i64] [] :=
  bbBacktrackSpecWith backboneEmpFrame

public theorem bbBacktrackSpec_xfree : Spec.XFree bbBacktrackSpec := by xfree

/-- Framed `enterDenseArrs` + `M6HdrExt` contract for root-level `kissat_search_propagate(h)`. -/
@[expose] public def bbSearchPropSpecWith (F : BackboneExtraFrame) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h enterDenseArrs vs ∧ CoreWitnessInv F0 F_cur h vs ∧
      (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧ ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' → BbHdrFrame h h' →
        DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → (h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        h'.cur_level = 0#64 → h'.dense_mode = 0#64 → h'.probing = h.probing →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) → (r = 1#64 → F0.Unsat) →
        vs'.lit_mark = vs.lit_mark → vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' enterDenseArrs vs' ⋆
          F hp h' ⋆ R) m' → Q (r, ()) m'

public abbrev bbSearchPropSpec : Spec [i64] [i64] :=
  bbSearchPropSpecWith backboneEmpFrame

public theorem bbSearchPropSpec_xfree : Spec.XFree bbSearchPropSpec := by xfree

/-- Framed `enterDenseArrs` contract for `kissat_prioritize_binaries(h)`. -/
@[expose] public def bbPrioritizeBinSpecWith (F : BackboneExtraFrame) : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h enterDenseArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (wstk' scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with watch_stk := wstk', scratch_buf := scr' }
        ArrLensOk h enterDenseArrs vs' → CoreWitnessInv F0 F_cur h vs' →
        DenseWatchLargeOk h vs' →
        (Eq (h.At hp) ⋆ ArrSet h enterDenseArrs vs' ⋆ F hp h ⋆ R) m' → Q (ok, ()) m'

public abbrev bbPrioritizeBinSpec : Spec [i64] [.bool] :=
  bbPrioritizeBinSpecWith backboneEmpFrame

public theorem bbPrioritizeBinSpec_xfree : Spec.XFree bbPrioritizeBinSpec := by xfree

/-- Canonical `enterDenseArrs` + `DenseM6CapBounds` contract for `kissat_prioritize_binaries(h)`. -/
@[expose] public def bbPrioritizeBinCapSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ DenseM6CapBounds h ∧ ArrLensOk h enterDenseArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h enterDenseArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (wstk' scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with watch_stk := wstk', scratch_buf := scr' }
        ArrLensOk h enterDenseArrs vs' → CoreWitnessInv F0 F_cur h vs' →
        DenseWatchLargeOk h vs' →
        (Eq (h.At hp) ⋆ ArrSet h enterDenseArrs vs' ⋆ R) m' → Q (ok, ()) m'

public theorem bbPrioritizeBinCapSpec_xfree : Spec.XFree bbPrioritizeBinCapSpec := by xfree

/-- Framed `enterDenseArrs` contract for root-level sparse `kissat_assign_unit(h, lit)`. -/
@[expose] public def bbAssignUnitSpecWith (F : BackboneExtraFrame) : Spec [i64, i32] [.bool] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h enterDenseArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]) ∧
      (Eq (h.At hp) ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BbHdrFrame h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → (h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        h'.cur_level = 0#64 → h'.dense_mode = 0#64 → h'.probing = h.probing →
        h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        vs'.arena = vs.arena → vs'.last_learned = vs.last_learned →
        vs'.lit_mark = vs.lit_mark → vs'.glue_used[23]? = vs.glue_used[23]? →
        (ok = false → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' enterDenseArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m'

public abbrev bbAssignUnitSpec : Spec [i64, i32] [.bool] :=
  bbAssignUnitSpecWith backboneEmpFrame

public theorem bbAssignUnitSpec_xfree : Spec.XFree bbAssignUnitSpec := by xfree

/-- Canonical `Spec.Tiers.addTicksSpec` (`M6HdrExt` + `search_ticks`) for `kissat_add_ticks`. -/
public abbrev bbAddTicksSpec : Spec [i64, i64] [] :=
  Spec.Tiers.addTicksSpec

public theorem bbAddTicksSpec_xfree : Spec.XFree bbAddTicksSpec :=
  Spec.Tiers.addTicksSpec_xfree

/-- Existential `M6HdrExt` invariant threaded through `kissat_backbone_propagate` and
`kissat_backbone_round` so `kissat_add_ticks` can mutate words `29..31` while preserving
`M6Geom` and `M6ExtW2aRel ext0 ext`. -/
@[expose] public def bbExtInv (hp : BitVec 64) (ext0 : List (BitVec 64)) (m : Mem 64) : Prop :=
  ∃ ext, M6Geom hp ext ∧ M6ExtW2aRel ext0 ext ∧ array64 (hp - 2304#64) ext m

/-- Constant-header `BackboneExtraFrame` packaging `bbExtInv hp ext0`. -/
public abbrev bbExtFrame (ext0 : List (BitVec 64)) : BackboneExtraFrame :=
  fun hp _ => bbExtInv hp ext0

public theorem sep_bbExtInv_elim {A R : Mem 64 → Prop} {hp : BitVec 64} {ext0 : List (BitVec 64)}
    {m : Mem 64} (hm : (A ⋆ bbExtInv hp ext0 ⋆ R) m) :
    ∃ ext, M6Geom hp ext ∧ M6ExtW2aRel ext0 ext ∧ (A ⋆ array64 (hp - 2304#64) ext ⋆ R) m := by
  have hm1 : (bbExtInv hp ext0 ⋆ (A ⋆ R)) m := sep_cast hm (by ac_rfl)
  unfold bbExtInv at hm1
  obtain ⟨ext, hm2⟩ := sep_ex_l.mp hm1
  obtain ⟨hm6, hm3⟩ := sep_pure_l.mp hm2
  obtain ⟨hrel, hm4⟩ := sep_pure_l.mp hm3
  exact ⟨ext, hm6, hrel, sep_cast hm4 (by ac_rfl)⟩

public theorem sep_bbExtInv_intro {A R : Mem 64 → Prop} {hp : BitVec 64}
    {ext0 ext : List (BitVec 64)} {m : Mem 64} (hm6 : M6Geom hp ext) (hrel : M6ExtW2aRel ext0 ext)
    (hm : (A ⋆ array64 (hp - 2304#64) ext ⋆ R) m) :
    (A ⋆ bbExtInv hp ext0 ⋆ R) m := by
  have hm1 : (array64 (hp - 2304#64) ext ⋆ (A ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hm2 : (bbExtInv hp ext0 ⋆ (A ⋆ R)) m := by
    unfold bbExtInv
    exact sep_ex_l.mpr ⟨ext, sep_pure_l.mpr ⟨hm6, sep_pure_l.mpr ⟨hrel, hm1⟩⟩⟩
  exact sep_cast hm2 (by ac_rfl)

/-- Framed `enterDenseArrs` + `M6HdrExt` contract for level-0 `kissat_flush_trail(h)`. -/
@[expose] public def bbFlushTrailSpecWith (F : BackboneExtraFrame) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h enterDenseArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      DenseWatchLargeOk h vs ∧ ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' → BbHdrFrame h h' →
        DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') → DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        h'.cur_level = 0#64 → h'.dense_mode = 0#64 → h'.probing = h.probing →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        vs'.lit_mark = vs.lit_mark → vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' enterDenseArrs vs' ⋆
          F hp h' ⋆ R) m' → Q (r, ()) m'

public abbrev bbFlushTrailSpec : Spec [i64] [i64] :=
  bbFlushTrailSpecWith backboneEmpFrame

public theorem bbFlushTrailSpec_xfree : Spec.XFree bbFlushTrailSpec := by xfree

/-! ## 3. Framed Top-Level Contract for `kissat_binary_clauses_backbone` -/

/-- Frame-parameterized contract for `kissat_binary_clauses_backbone(h, tick_lim)`, specialized at
`backboneEmpFrame` in `Proofs.Backbone` and at legacy `denseExtraFrame` in `Proof.Backbone.Shim`.
-/
@[expose] public def binaryClausesBackboneSpecWith (F : BackboneExtraFrame) :
    Spec [i64, i64] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      BbTopOk hp h F0 ext vs ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbTopArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
        BbTopPost hp h h' F0 ext ext' vs vs' r →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' bbTopArrs vs' ⋆
          F hp h' ⋆ R) m' → Q (r, ()) m'

public theorem binaryClausesBackboneSpecWith_le_emp :
    (binaryClausesBackboneSpecWith backboneEmpFrame).Le binaryClausesBackboneSpec := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m Q X ⟨h, F0, ext, vs, R, hok, hm, hQ⟩
  simp only [backboneEmpFrame, sep_emp] at hm
  refine ⟨h, F0, ext, vs, R, hok, hm, fun r h' ext' vs' m' hpost hm' => ?_⟩
  exact hQ r h' ext' vs' m' hpost (by simpa only [backboneEmpFrame, sep_emp] using hm')

end LeanQbe.T.Examples.Kissat.Proofs.Backbone
