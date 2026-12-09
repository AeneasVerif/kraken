/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_warmup
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Deps
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Memory, Witness & Callee Wrappers for `kissat_warmup`
(`Proofs.Walk.WarmupHelpers`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports, `0` `Src.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Decide
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Vivify

/-! ## 1. `WarmupMem` & `WarmupDecMem` -/

/-- `ArrSet`-indexed `21`-array (`+ M6HdrExt`) memory predicate for `kissat_warmup`. -/
public abbrev WarmupMem (h : FullHdr) (hp : BitVec 64) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h walkWarmupArrs vs ⋆ R) m

/-- The `4` arrays directly accessed in `kissat_warmup`'s decision-setup block
(`phases`, `phases_target`, `frame_trail`, `frame_dec`). -/
@[expose] public def walkWarmupDecArrs : List ArrayFieldTag :=
  [.phases, .phases_target, .frame_trail, .frame_dec]

public theorem walkWarmupDecArrs_nodup : walkWarmupDecArrs.Nodup := by decide
public theorem walkWarmupDecArrs_sub : walkWarmupDecArrs ⊆ walkWarmupArrs := by decide

/-- Unfolded memory predicate exposing `phases`, `phases_target`, `frame_trail`, `frame_dec`. -/
public abbrev WarmupDecMem (h : FullHdr) (hp : BitVec 64) (ext : List (BitVec 64))
    (vsBase vs : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆
    array (t := i8) h.phases vs.phases ⋆
    array (t := i8) h.phases_target vs.phases_target ⋆
    array (t := i32) h.frame_trail vs.frame_trail ⋆
    array (t := i32) h.frame_dec vs.frame_dec ⋆
    (array64 (hp - 2304#64) ext ⋆
      ArrSet h (walkWarmupArrs.filter (· ∉ walkWarmupDecArrs)) vsBase ⋆ R)) m

private theorem walkWarmupDecArrs_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h walkWarmupDecArrs vs =
      (array (t := i8) h.phases vs.phases ⋆
        array (t := i8) h.phases_target vs.phases_target ⋆
        array (t := i32) h.frame_trail vs.frame_trail ⋆
        array (t := i32) h.frame_dec vs.frame_dec ⋆ emp) := by
  simp only [ArrSet, walkWarmupDecArrs, List.map, ArrSet.sepL, arrset_simp, sep_emp]
  ac_rfl

public theorem walk_warmup_enter_dec {h : FullHdr} {hp : BitVec 64} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : WarmupMem h hp ext vs R m) :
    WarmupDecMem h hp ext vs vs R m := by
  have hc := walk_carve_x walkWarmupDecArrs_sub walkWarmupArrs_nodup walkWarmupDecArrs_nodup hm
  rw [walkWarmupDecArrs_eq] at hc
  unfold WarmupDecMem
  exact by framecalc using hc

public theorem walk_warmup_exit_dec {h0 h : FullHdr} {hp : BitVec 64} {ext : List (BitVec 64)}
    {vsBase vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h)
    (hun : ∀ a, a ∉ walkWarmupDecArrs → vs a = vsBase a)
    (hm : WarmupDecMem h hp ext vsBase vs R m) :
    WarmupMem h hp ext vs R m := by
  have hc : (Eq (h.At hp) ⋆ ArrSet h walkWarmupDecArrs vs ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h0 (walkWarmupArrs.filter (· ∉ walkWarmupDecArrs)) vsBase ⋆ R)) m := by
    rw [walkWarmupDecArrs_eq, ArrSet.congr_hdr hcfg]
    unfold WarmupDecMem at hm
    exact by framecalc using hm
  exact walk_merge_x walkWarmupDecArrs_sub walkWarmupArrs_nodup walkWarmupDecArrs_nodup hcfg hun hc

/-! ## 2. `WarmupInv`, Initialization & Exit Packaging -/

/-- Full invariant carried across `kissat_warmup`'s outer step loop and inner propagation loop. -/
public structure WarmupInv (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 h : FullHdr)
    (hp : BitVec 64) (ext : List (BitVec 64)) (vs0 vs : ArrVals) : Prop where
  hdr_eq : h =
    (((warmupHdr h0 h.unassigned h.trail_end h.propagated h.unflushed h.wlen h.wusable
      h.heap_len h.q_search_idx h.q_search_stamp h.q_first h.q_last h.target_assigned
      h.best_assigned h.oom h.fuel).set_cur_level h.cur_level).set_probing
      h.probing).set_search_ticks h.search_ticks
  geom : M6Geom hp ext
  bounds : WalkHdrBounds h
  del_lt : h.delayed_cap.toNat < dimacsBound
  lens : ArrLensOk h walkWarmupArrs vs
  unowned : ∀ a, a ∉ walkWarmupArrs → vs a = vs0 a
  gu23 : vs.glue_used[23]? = vs0.glue_used[23]?
  core : CoreWitnessInv F0 F_cur h vs
  wlok : DenseWatchLargeOk h vs
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  perm : ArenaPermEq h0.arena_len.toNat vs0.arena vs.arena
  fuel_le : h.fuel.toNat ≤ h0.fuel.toNat

public theorem walkWarmupInv_of_init {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {hp : BitVec 64} {ext : List (BitVec 64)} {vs0 : ArrVals}
    (hg : M6Geom hp ext) (hb : WalkHdrBounds h0) (hdel : h0.delayed_cap.toNat < dimacsBound)
    (hlen : ArrLensOk h0 walkWarmupArrs vs0) (hcw : CoreWitnessInv F0 F_cur h0 vs0)
    (hwat : DenseWatchLargeOk h0 vs0)
    (hnd : ArenaVarsNodup h0.arena_len.toNat vs0.arena) :
    WarmupInv F0 F_cur h0 h0 hp ext vs0 vs0 :=
  { hdr_eq := by cases h0; rfl
    geom := hg
    bounds := hb
    del_lt := hdel
    lens := hlen
    unowned := fun _ _ => rfl
    gu23 := rfl
    core := hcw
    wlok := hwat
    nodup := hnd
    perm := ⟨rfl, fun _ _ => ⟨rfl, rfl, List.Perm.refl _⟩⟩
    fuel_le := Nat.le_refl _ }

public theorem walkWarmupInv_fields {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {hp : BitVec 64} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    (inv : WarmupInv F0 F_cur h0 h hp ext vs0 vs) (hdm0 : h0.dense_mode = 0#64) :
    h.CfgEq h0 ∧ h.cur_vars = h0.cur_vars ∧ h.max_vars = h0.max_vars ∧
    h.arena_len = h0.arena_len ∧ h.dense_mode = 0#64 := by
  have hcfg : h.CfgEq h0 := by rw [inv.hdr_eq]; cases h0; rfl
  have hcv : h.cur_vars = h0.cur_vars := by rw [inv.hdr_eq]; cases h0; rfl
  have hmx : h.max_vars = h0.max_vars := by rw [inv.hdr_eq]; cases h0; rfl
  have hal : h.arena_len = h0.arena_len := by rw [inv.hdr_eq]; cases h0; rfl
  have hdm : h.dense_mode = 0#64 := by rw [inv.hdr_eq]; cases h0; exact hdm0
  exact ⟨hcfg, hcv, hmx, hal, hdm⟩

public theorem walkWarmup_set_probing {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {hp pb' : BitVec 64} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    (inv : WarmupInv F0 F_cur h0 h hp ext vs0 vs) :
    let h' := h.set_probing pb'
    WarmupInv F0 F_cur h0 h' hp ext vs0 vs := by
  let h' := h.set_probing pb'
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hcv : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hal : h'.arena_len = h.arena_len := by cases h; rfl
  have hwl : h'.wlen = h.wlen := by cases h; rfl
  have hdm : h'.dense_mode = h.dense_mode := by cases h; rfl
  have hte : h'.trail_end = h.trail_end := by cases h; rfl
  have hpr : h'.propagated = h.propagated := by cases h; rfl
  have hcl : h'.cur_level = h.cur_level := by cases h; rfl
  have hin : h'.inconsistent = h.inconsistent := by cases h; rfl
  have hoom : h'.oom = h.oom := by cases h; rfl
  have hdel : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  exact
    { hdr_eq := by
        have h1 : h' = (((warmupHdr h0 h.unassigned h.trail_end h.propagated h.unflushed h.wlen
            h.wusable h.heap_len h.q_search_idx h.q_search_stamp h.q_first h.q_last
            h.target_assigned h.best_assigned h.oom h.fuel).set_cur_level h.cur_level).set_probing
            pb').set_search_ticks h.search_ticks :=
          congrArg (·.set_probing pb') inv.hdr_eq
        change h' = _
        rw [h1]; cases h; cases h0; rfl
      geom := inv.geom
      bounds := walkHdrBounds_of_cfgEq hcfg inv.bounds hcv hal hwl hte hpr
      del_lt := hdel ▸ inv.del_lt
      lens := arrLensOk_congr_hdr hcfg inv.lens
      unowned := inv.unowned
      gu23 := inv.gu23
      core := walk_coreWitnessInv_congr inv.core hcv hal hwl hte hcl hdm hin
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
      wlok := denseWatchLargeOk_congr inv.wlok hdm hcv hal hoom rfl rfl rfl
      nodup := hal ▸ inv.nodup
      perm := inv.perm
      fuel_le := inv.fuel_le }

public theorem walkWarmup_mem_set_probing {h : FullHdr} {hp pb' : BitVec 64}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((h.set_probing pb').At hp) ⋆ (array64 (hp - 2304#64) ext ⋆
      (ArrSet h walkWarmupArrs vs ⋆ R))) m) :
    WarmupMem (h.set_probing pb') hp ext vs R m := by
  have hcfg : h.CfgEq (h.set_probing pb') := by cases h; rfl
  unfold WarmupMem
  rw [← ArrSet.congr_hdr hcfg]
  exact by framecalc using hm

public theorem walkWarmupInv_apply_ret {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {hp : BitVec 64} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Tup Val [] → Mem 64 → Prop} {m : Mem 64}
    (inv : WarmupInv F0 F_cur h0 h hp ext vs0 vs)
    (hcl : h.cur_level = 0#64) (hcl0 : h0.cur_level = 0#64)
    (hm : (Eq (((h.set_probing h0.probing).set_search_ticks h0.search_ticks).At hp) ⋆
      (array64 (hp - 2304#64) ext ⋆ (ArrSet h walkWarmupArrs vs ⋆ R))) m)
    (hQ : ∀ (unass' te' prop' unfl' wlen' wu' hl' qsi' qss' qf' ql' ta' ba' oom'
        fuel' : BitVec 64)
      (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      let h' := warmupHdr h0 unass' te' prop' unfl' wlen' wu' hl' qsi' qss' qf' ql' ta' ba'
        oom' fuel'
      M6Geom hp ext' → WalkHdrBounds h' → ArrLensOk h' walkWarmupArrs vs' →
      (∀ a, a ∉ walkWarmupArrs → vs' a = vs0 a) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      CoreWitnessInv F0 F_cur h' vs' →
      DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena →
      h'.fuel.toNat ≤ h0.fuel.toNat →
      (h'.cur_level ≠ 0#64 → vs'.frame_dec = vs0.frame_dec) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' walkWarmupArrs vs' ⋆ R) m' →
      Q () m') :
    Q () m := by
  let hFin := (h.set_probing h0.probing).set_search_ticks h0.search_ticks
  let hSpec := warmupHdr h0 h.unassigned h.trail_end h.propagated h.unflushed h.wlen h.wusable
    h.heap_len h.q_search_idx h.q_search_stamp h.q_first h.q_last h.target_assigned
    h.best_assigned h.oom h.fuel
  have hSpec_eq : hFin = hSpec := by
    dsimp only [hFin, hSpec]
    have h1 := congrArg (fun x => (x.set_probing h0.probing).set_search_ticks h0.search_ticks)
      inv.hdr_eq
    rw [hcl] at h1
    rw [h1, ← hcl0]
    cases h0; rfl
  have hcfg : h.CfgEq hSpec := by rw [← hSpec_eq]; cases h; rfl
  have hm' : WarmupMem hSpec hp ext vs R m := by
    unfold WarmupMem
    rw [← hSpec_eq, ← ArrSet.congr_hdr (by cases h; rfl : h.CfgEq hFin)]
    exact by framecalc using hm
  have hcv : hSpec.cur_vars = h.cur_vars := by rw [← hSpec_eq]; cases h; rfl
  have hal : hSpec.arena_len = h.arena_len := by rw [← hSpec_eq]; cases h; rfl
  have hwl : hSpec.wlen = h.wlen := by rw [← hSpec_eq]; cases h; rfl
  have hdm : hSpec.dense_mode = h.dense_mode := by rw [← hSpec_eq]; cases h; rfl
  have hoom : hSpec.oom = h.oom := by rw [← hSpec_eq]; cases h; rfl
  have hte : hSpec.trail_end = h.trail_end := by rw [← hSpec_eq]; cases h; rfl
  have hpr : hSpec.propagated = h.propagated := by rw [← hSpec_eq]; cases h; rfl
  have hcl_eq : hSpec.cur_level = h.cur_level := by
    dsimp only [hSpec]; rw [hcl]; cases h0; exact hcl0
  have hin : hSpec.inconsistent = h.inconsistent := by rw [← hSpec_eq]; cases h; rfl
  have hfu : hSpec.fuel = h.fuel := by dsimp only [hSpec]; cases h0; rfl
  exact hQ h.unassigned h.trail_end h.propagated h.unflushed h.wlen h.wusable h.heap_len
    h.q_search_idx h.q_search_stamp h.q_first h.q_last h.target_assigned h.best_assigned
    h.oom h.fuel ext vs m
    inv.geom (walkHdrBounds_of_cfgEq hcfg inv.bounds hcv hal hwl hte hpr)
    (arrLensOk_congr_hdr hcfg inv.lens) inv.unowned inv.gu23
    (walk_coreWitnessInv_congr inv.core hcv hal hwl hte hcl_eq hdm hin
      rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (denseWatchLargeOk_congr inv.wlok hdm hcv hal hoom rfl rfl rfl)
    (hal ▸ inv.nodup) inv.perm (hfu ▸ inv.fuel_le) (fun hne => absurd (hcl_eq.trans hcl) hne) hm'

public theorem walkWarmup_ret0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {hp : BitVec 64} {ext : List (BitVec 64)} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {Q : Tup Val [] → Mem 64 → Prop} {m : Mem 64}
    (hg : M6Geom hp ext) (hb : WalkHdrBounds h0) (hlen : ArrLensOk h0 walkWarmupArrs vs0)
    (hcw : CoreWitnessInv F0 F_cur h0 vs0) (hwat : DenseWatchLargeOk h0 vs0)
    (hnd : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hm : WarmupMem h0 hp ext vs0 R m)
    (hQ : ∀ (unass' te' prop' unfl' wlen' wu' hl' qsi' qss' qf' ql' ta' ba' oom'
        fuel' : BitVec 64)
      (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      let h' := warmupHdr h0 unass' te' prop' unfl' wlen' wu' hl' qsi' qss' qf' ql' ta' ba'
        oom' fuel'
      M6Geom hp ext' → WalkHdrBounds h' → ArrLensOk h' walkWarmupArrs vs' →
      (∀ a, a ∉ walkWarmupArrs → vs' a = vs0 a) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      CoreWitnessInv F0 F_cur h' vs' →
      DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      ArenaPermEq h0.arena_len.toNat vs0.arena vs'.arena →
      h'.fuel.toNat ≤ h0.fuel.toNat →
      (h'.cur_level ≠ 0#64 → vs'.frame_dec = vs0.frame_dec) →
      WarmupMem h' hp ext' vs' R m' → Q () m') :
    Q () m := by
  have heq : h0 = warmupHdr h0 h0.unassigned h0.trail_end h0.propagated h0.unflushed h0.wlen
      h0.wusable h0.heap_len h0.q_search_idx h0.q_search_stamp h0.q_first h0.q_last
      h0.target_assigned h0.best_assigned h0.oom h0.fuel := by cases h0; rfl
  rw [heq] at hm
  exact hQ h0.unassigned h0.trail_end h0.propagated h0.unflushed h0.wlen h0.wusable h0.heap_len
    h0.q_search_idx h0.q_search_stamp h0.q_first h0.q_last h0.target_assigned h0.best_assigned
    h0.oom h0.fuel ext vs0 m
    hg (by rw [← heq]; exact hb) (by rw [← heq]; exact hlen) (fun _ _ => rfl) rfl
    (by rw [← heq]; exact hcw) (by rw [← heq]; exact hwat) (by rw [← heq]; exact hnd)
    ⟨rfl, fun _ _ => ⟨rfl, rfl, List.Perm.refl _⟩⟩ (Nat.le_refl _) (fun _ => rfl) hm

/-! ## 3. Small-Footprint Callee Call Wrappers for `kissat_warmup` -/

private theorem nextDecVarArrs_nodup : nextDecVarArrs.Nodup := by decide

public theorem walkWarmup_call_ndv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64]} {k : Tup Val [i64] → Expr Val Cont rs}
    (hNdv : Γ.Has "kissat_next_decision_variable" nextDecVarSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp : BitVec 64}
    {ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    (hargs : vals args = (hp, ())) (inv : WarmupInv F0 F_cur h0 h hp ext vs0 vs)
    (hm : WarmupMem h hp ext vs R m)
    (hk : ∀ r (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      (r = 0xFFFFFFFFFFFFFFFF#64 ∨
        (r.toNat < h.cur_vars.toNat ∧ vs'.values[2 * r.toNat]?.getD 0#8 = 0#8)) →
      h' = nextDecVarHdr h h'.heap_len h'.q_search_idx h'.q_search_stamp →
      WarmupInv F0 F_cur h0 h' hp ext vs0 vs' →
      WarmupMem h' hp ext vs' R m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "kissat_next_decision_variable" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  have hm1 := walk_carve_x nextDecVarArrs_sub_warmup walkWarmupArrs_nodup nextDecVarArrs_nodup hm
  have hmx := inv.bounds.dense.max_vars_lt; unfold dimacsBound at hmx
  have hcv := inv.bounds.dense.cur_vars_le
  have hnok : NextDecVarOk h vs :=
    { cur_vars_lt := by omega
      values_le :=
        have hlen : vs.values.length = 2 * h.max_vars.toNat := inv.lens .values (by decide)
        by rw [hlen]; exact Nat.mul_le_mul_left 2 hcv
      flags_le :=
        have hlen : vs.flags.length = h.max_vars.toNat := inv.lens .flags (by decide)
        by rw [hlen]; exact hcv
      heap_le :=
        have hlen : vs.heap.length = h.max_vars.toNat := inv.lens .heap (by decide)
        by rw [hlen]; exact hcv
      pos_le :=
        have hlen : vs.pos.length = h.max_vars.toNat := inv.lens .pos (by decide)
        by rw [hlen]; exact hcv
      score_le :=
        have hlen : vs.score.length = h.max_vars.toNat := inv.lens .score (by decide)
        by rw [hlen]; exact hcv
      q_prev_le :=
        have hlen : vs.q_prev.length = h.max_vars.toNat := inv.lens .q_prev (by decide)
        by rw [hlen]; exact hcv
      q_stamp_le :=
        have hlen : vs.q_stamp.length = h.max_vars.toNat := inv.lens .q_stamp (by decide)
        by rw [hlen]; exact hcv }
  refine hNdv (hp, ()) m _ X
    ⟨h, vs, array64 (hp - 2304#64) ext ⋆
      ArrSet h (walkWarmupArrs.filter (· ∉ nextDecVarArrs)) vs ⋆ R,
      hnok, by simpa only [sep_assoc] using hm1,
      fun hl' qsi' qss' hp' ps' r m' hhp hps hr hm' => ?_⟩
  let h' := nextDecVarHdr h hl' qsi' qss'
  let vs' : ArrVals := { vs with heap := hp', pos := ps' }
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hun : ∀ a, a ∉ nextDecVarArrs → vs' a = vs a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hlen' : ArrLensOk h' walkWarmupArrs vs' := fun a ha => by
    have hl := arrLensOk_congr_hdr hcfg inv.lens a ha
    cases a <;> first | exact absurd (by decide) ha | exact hl |
      (dsimp only [vs', ArrVals.get, ArrayFieldTag.elemTy, Val]; first | rw [hhp]; exact hl |
        rw [hps]; exact hl)
  have hcv' : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hal' : h'.arena_len = h.arena_len := by cases h; rfl
  have hwl' : h'.wlen = h.wlen := by cases h; rfl
  have hdm' : h'.dense_mode = h.dense_mode := by cases h; rfl
  have hte' : h'.trail_end = h.trail_end := by cases h; rfl
  have hpr' : h'.propagated = h.propagated := by cases h; rfl
  have hcl' : h'.cur_level = h.cur_level := by cases h; rfl
  have hin' : h'.inconsistent = h.inconsistent := by cases h; rfl
  have hoom' : h'.oom = h.oom := by cases h; rfl
  have hdel' : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have inv' : WarmupInv F0 F_cur h0 h' hp ext vs0 vs' :=
    { hdr_eq := by
        have h1 := congrArg (fun x =>
          ((x.set_heap_len hl').set_q_search_idx qsi').set_q_search_stamp qss') inv.hdr_eq
        change h' = _ at h1; rw [h1]; cases h0; rfl
      geom := inv.geom
      bounds := walkHdrBounds_of_cfgEq hcfg inv.bounds hcv' hal' hwl' hte' hpr'
      del_lt := hdel' ▸ inv.del_lt
      lens := hlen'
      unowned := walk_unowned_trans inv.unowned (walk_unowned_mono nextDecVarArrs_sub_warmup hun)
      gu23 := (congrArg (·[23]?) (hun .glue_used (by decide))).trans inv.gu23
      core := walk_coreWitnessInv_congr inv.core hcv' hal' hwl' hte' hcl' hdm' hin'
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
      wlok := denseWatchLargeOk_congr inv.wlok hdm' hcv' hal' hoom' rfl rfl rfl
      nodup := hal' ▸ inv.nodup
      perm := inv.perm
      fuel_le := by change h'.fuel.toNat ≤ h0.fuel.toNat; exact inv.fuel_le }
  refine hk r h' vs' m' hr (by cases h; rfl) inv' ?_
  exact walk_merge_x nextDecVarArrs_sub_warmup walkWarmupArrs_nodup nextDecVarArrs_nodup hcfg hun
    (by simpa only [sep_assoc] using hm')

private theorem walk_arenaPermEq_trans {alen : Nat} {a b c : List (BitVec 32)}
    (h12 : ArenaPermEq alen a b) (h23 : ArenaPermEq alen b c) : ArenaPermEq alen a c :=
  ⟨h23.1.trans h12.1, fun r hr =>
    let hm1 := h12.2 r hr
    let hm2 := h23.2 r (h12.1 ▸ hr)
    ⟨hm2.1.trans hm1.1, hm2.2.1.trans hm1.2.1, hm2.2.2.trans hm1.2.2⟩⟩

public theorem walkWarmup_call_assign {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i32, i32]} {k : Tup Val [] → Expr Val Cont rs}
    (hAssign : Γ.Has "kissat_assign" (assignArrSetSpec walkWarmupArrs))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h1 : FullHdr} {hp : BitVec 64}
    {lit : BitVec 32} {ext : List (BitVec 64)} {vs0 vs vs1 : ArrVals} {R : Mem 64 → Prop}
    (hargs : vals args = (hp, lit, 0xFFFFFFFF#32, ()))
    (hbd1 : WalkHdrBounds h1) (hlen1 : ArrLensOk h1 walkWarmupArrs vs1)
    (hun1 : ∀ a, a ∉ walkWarmupArrs → vs1 a = vs0 a)
    (hgu1 : vs1.glue_used[23]? = vs0.glue_used[23]?)
    (hnd1 : ArenaVarsNodup h1.arena_len.toNat vs1.arena)
    (hwat1 : DenseWatchLargeOk h1 vs1)
    (hperm1 : ArenaPermEq h0.arena_len.toNat vs0.arena vs1.arena)
    (hfu1 : h1.fuel.toNat ≤ h0.fuel.toNat) (hg : M6Geom hp ext)
    (hdel1 : h1.delayed_cap.toNat < dimacsBound)
    (h1_hdr : h1 = (((((warmupHdr h0 h1.unassigned h1.trail_end h1.propagated h1.unflushed h1.wlen
      h1.wusable h1.heap_len h1.q_search_idx h1.q_search_stamp h1.q_first h1.q_last
      h1.target_assigned h1.best_assigned h1.oom h1.fuel).set_cur_level h1.cur_level).set_probing
      h1.probing).set_search_ticks h1.search_ticks)))
    (hlit : lit.toNat < 2 * h1.cur_vars.toNat) (hval0 : vs1.values[lit.toNat]?.getD 0#8 = 0#8)
    (hcur_nz : BitVec.ofNat 32 h1.cur_level.toNat ≠ 0#32)
    (hte_lt : h1.trail_end.toNat < h1.max_vars.toNat)
    (hbd' : WalkHdrBounds (assignHdrSet h1 lit vs1.flags (BitVec.ofNat 32 h1.cur_level.toNat)))
    (hlen' : ArrLensOk (assignHdrSet h1 lit vs1.flags (BitVec.ofNat 32 h1.cur_level.toNat))
      walkWarmupArrs (walkAssignVals h1 vs1 lit 0xFFFFFFFF#32))
    (hcw' : CoreWitnessInv F0 F_cur
      (assignHdrSet h1 lit vs1.flags (BitVec.ofNat 32 h1.cur_level.toNat))
      (walkAssignVals h1 vs1 lit 0xFFFFFFFF#32))
    (hm : WarmupMem h1 hp ext vs R m) (hvs1 : vs = vs1)
    (hk : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h'.cur_vars = h1.cur_vars →
      WarmupInv F0 F_cur h0 h' hp ext vs0 vs' →
      WarmupMem h' hp ext vs' R m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "kissat_assign" args k) m := by
  rw [hvs1] at hm
  refine wp_call_of_spec args k ?_; rw [hargs]
  have hmx := hbd1.dense.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hbd1.dense.cur_vars_le
  have hok : AssignOk h1 vs1.values vs1.phases vs1.flags vs1.level vs1.reason vs1.trail
      vs1.trail_pos :=
    { cur_vars_le := hcv, max_vars_lt := by omega
      vals_len :=
        have hlen : vs1.values.length = 2 * h1.max_vars.toNat := hlen1 .values (by decide)
        by rw [hlen]; exact Nat.mul_le_mul_left 2 hcv
      ph_len :=
        have hlen : vs1.phases.length = h1.max_vars.toNat := hlen1 .phases (by decide)
        by rw [hlen]; exact hcv
      fl_len :=
        have hlen : vs1.flags.length = h1.max_vars.toNat := hlen1 .flags (by decide)
        by rw [hlen]; exact hcv
      lvl_len :=
        have hlen : vs1.level.length = h1.max_vars.toNat := hlen1 .level (by decide)
        by rw [hlen]; exact hcv
      rsns_len :=
        have hlen : vs1.reason.length = h1.max_vars.toNat := hlen1 .reason (by decide)
        by rw [hlen]; exact hcv
      tpos_len :=
        have hlen : vs1.trail_pos.length = h1.max_vars.toNat := hlen1 .trail_pos (by decide)
        by rw [hlen]; exact hcv
      trl_len :=
        have hlen : vs1.trail.length = h1.max_vars.toNat := hlen1 .trail (by decide)
        by rw [hlen]; exact Nat.le_refl _ }
  have hnc : ¬ (h1.cur_vars.toNat ≤ lit.toNat / 2 ∨ h1.max_vars.toNat ≤ h1.trail_end.toNat ∨
      vs1.values[lit.toNat]?.getD 0#8 ≠ 0#8) := fun hbad => by
    rcases hbad with hle | hte | hne
    · omega
    · exact absurd hte (by omega)
    · exact hne hval0
  have hm1 : (Eq (h1.At hp) ⋆ ArrSet h1 walkWarmupArrs vs1 ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) m := by
    unfold WarmupMem at hm; exact by framecalc using hm
  refine hAssign (hp, lit, 0xFFFFFFFF#32, ()) m _ X
    ⟨h1, vs1, array64 (hp - 2304#64) ext ⋆ R, hok, hcur_nz, hm1, ?_⟩
  simp only [hnc, ↓reduceIte]
  intro m' hm'
  let h' := assignHdrSet h1 lit vs1.flags (BitVec.ofNat 32 h1.cur_level.toNat)
  let vs' := walkAssignVals h1 vs1 lit 0xFFFFFFFF#32
  have hcfg : h1.CfgEq h' := by cases h1; rfl
  have hcv' : h'.cur_vars = h1.cur_vars := by cases h1; rfl
  have hal' : h'.arena_len = h1.arena_len := by cases h1; rfl
  have hfu' : h'.fuel = h1.fuel := by cases h1; rfl
  have hdel' : h'.delayed_cap = h1.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hun' : ∀ a, a ∉ walkWarmupArrs → vs' a = vs0 a := fun a ha => by
    have heq : vs' a = vs1 a := by
      cases a <;> first | rfl | exact absurd (by decide) ha
    exact heq.trans (hun1 a ha)
  have inv' : WarmupInv F0 F_cur h0 h' hp ext vs0 vs' :=
    { hdr_eq := by
        have h_u := congrArg (fun x => ((x.set_trail_end h'.trail_end).set_unassigned
          h'.unassigned).set_unflushed h'.unflushed) h1_hdr
        have h_eq : h' = ((h1.set_trail_end h'.trail_end).set_unassigned
            h'.unassigned).set_unflushed h'.unflushed := by cases h1; rfl
        change h' = _
        rw [h_eq, h_u]; cases h1; cases h0; rfl
      geom := hg
      bounds := hbd'
      del_lt := hdel' ▸ hdel1
      lens := hlen'
      unowned := hun'
      gu23 := hgu1
      core := hcw'
      wlok := denseWatchLargeOk_congr hwat1 (by cases h1; rfl) (by cases h1; rfl)
        (by cases h1; rfl) (by cases h1; rfl) rfl rfl rfl
      nodup := by have har : vs'.arena = vs1.arena := rfl; rw [hal', har]; exact hnd1
      perm := by
        have har : vs'.arena = vs1.arena := rfl
        rw [har]; exact hperm1
      fuel_le := hfu' ▸ hfu1 }
  have hm_post : WarmupMem h' hp ext vs' R m' := by
    unfold WarmupMem; exact by framecalc using hm'
  exact hk h' vs' m' hcv' inv' hm_post

public theorem walkWarmup_call_prop_beyond {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64]} {k : Tup Val [i64] → Expr Val Cont rs}
    (hProp : Γ.Has "kissat_propagate_beyond_conflicts" walkPropBeyondSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp : BitVec 64}
    {ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    (hargs : vals args = (hp, ())) (inv : WarmupInv F0 F_cur h0 h hp ext vs0 vs)
    (hdm : h.dense_mode = 0#64) (hm : WarmupMem h hp ext vs R m)
    (hk : ∀ r (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      (r = 0#64 ∨ r = 2#64) → (r = 0#64 → h'.propagated = h'.trail_end) →
      WarmupInv F0 F_cur h0 h' hp ext' vs0 vs' →
      WarmupMem h' hp ext' vs' R m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "kissat_propagate_beyond_conflicts" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  have hm1 := walk_carve_xin walkPropBeyondArrs_sub_warmup walkWarmupArrs_nodup
    walkPropBeyondArrs_nodup hm
  refine hProp (hp, ()) m _ X
    ⟨F0, F_cur, ext, h, vs, ArrSet h (walkWarmupArrs.filter (· ∉ walkPropBeyondArrs)) vs ⋆ R,
      inv.geom, inv.bounds.dense, inv.del_lt,
      (fun a ha => inv.lens a (walkPropBeyondArrs_sub_warmup ha)), inv.core, inv.wlok,
      inv.nodup, hdm,
      hm1, fun te' prop' unass' unfl' wlen' wu' fuel' oom' st' qsi' qss' qf' ql' hl' r ext' vs' m'
        hg' hdb' hlen' hun' hgu' hcw' hwat' hnd' hperm' hfu' hr hpr hm' => ?_⟩
  let h' := walkPropBeyondHdr h te' prop' unass' unfl' wlen' wu' fuel' oom' st' qsi' qss' qf' ql'
    hl'
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hdel : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hal : h'.arena_len = h.arena_len := by cases h; rfl
  have inv' : WarmupInv F0 F_cur h0 h' hp ext' vs0 vs' :=
    { hdr_eq := by
        have h1 := congrArg (fun x =>
          (((((((((((((x.set_trail_end te').set_propagated prop').set_unassigned
            unass').set_unflushed unfl').set_wlen wlen').set_wusable wu').set_fuel
            fuel').set_oom oom').set_search_ticks st').set_q_search_idx qsi').set_q_search_stamp
            qss').set_q_first qf').set_q_last ql').set_heap_len hl') inv.hdr_eq
        change h' = _ at h1; rw [h1]; cases h; cases h0; rfl
      geom := hg'
      bounds := ⟨hdb', hsc ▸ inv.bounds.scratch_cap_lt⟩
      del_lt := hdel ▸ inv.del_lt
      lens := walk_arrLensOk_merge hcfg inv.lens hlen' hun'
      unowned := walk_unowned_trans inv.unowned
        (walk_unowned_mono walkPropBeyondArrs_sub_warmup hun')
      gu23 := hgu'.trans inv.gu23
      core := hcw'
      wlok := hwat'
      nodup := hnd'
      perm :=
        have hal0 : h.arena_len = h0.arena_len := by rw [inv.hdr_eq]; cases h0; rfl
        walk_arenaPermEq_trans inv.perm (hal0 ▸ hperm')
      fuel_le := Nat.le_trans hfu' inv.fuel_le }
  refine hk r h' ext' vs' m' hr hpr inv' ?_
  exact walk_merge_xin walkPropBeyondArrs_sub_warmup walkWarmupArrs_nodup walkPropBeyondArrs_nodup
    hcfg hun' hm'

public theorem walkWarmup_call_backtrack0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64]} {k : Tup Val [] → Expr Val Cont rs}
    (hBt : Γ.Has "kissat_backtrack" (backtrackArrSetSpec walkWarmupArrs))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp : BitVec 64}
    {ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    (hargs : vals args = (hp, 0#64, ()))
    (inv : WarmupInv F0 F_cur h0 h hp ext vs0 vs)
    (hdm : h.dense_mode = 0#64) (hm : WarmupMem h hp ext vs R m)
    (hk : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h'.cur_level = 0#64 →
      WarmupInv F0 F_cur h0 h' hp ext vs0 vs' →
      WarmupMem h' hp ext vs' R m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "kissat_backtrack" args k) m := by
  refine wp_call_of_spec args k ?_; rw [hargs]
  have hmx := inv.bounds.dense.max_vars_lt; unfold dimacsBound at hmx
  have hcv := inv.bounds.dense.cur_vars_le
  have hte := inv.bounds.dense.trail_end_le
  have hok : BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags vs.level vs.reason
      vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score 0#64 :=
    { cur_vars_le := hcv, max_vars_lt := by omega
      trail_end_le := hte
      target_lvl_lt := fun hlt => by
        change 0 < h.cur_level.toNat at hlt
        change 0 < h.max_vars.toNat
        have hcl := inv.core.cur_level_le; omega
      vals_len :=
        have hlen : vs.values.length = 2 * h.max_vars.toNat := inv.lens .values (by decide)
        by rw [hlen]; exact Nat.mul_le_mul_left 2 hcv
      ptgt_len :=
        have hlen : vs.phases_target.length = h.max_vars.toNat :=
          inv.lens .phases_target (by decide)
        by rw [hlen]; exact hcv
      pbst_len :=
        have hlen : vs.phases_best.length = h.max_vars.toNat := inv.lens .phases_best (by decide)
        by rw [hlen]; exact hcv
      fl_len :=
        have hlen : vs.flags.length = h.max_vars.toNat := inv.lens .flags (by decide)
        by rw [hlen]; exact hcv
      lvl_len :=
        have hlen : vs.level.length = h.max_vars.toNat := inv.lens .level (by decide)
        by rw [hlen]; exact hcv
      rsns_len :=
        have hlen : vs.reason.length = h.max_vars.toNat := inv.lens .reason (by decide)
        by rw [hlen]; exact hcv
      trl_len :=
        have hlen : vs.trail.length = h.max_vars.toNat := inv.lens .trail (by decide)
        by rw [hlen]; exact hcv
      tpos_len :=
        have hlen : vs.trail_pos.length = h.max_vars.toNat := inv.lens .trail_pos (by decide)
        by rw [hlen]; exact hcv
      qs_len :=
        have hlen : vs.q_stamp.length = h.max_vars.toNat := inv.lens .q_stamp (by decide)
        by rw [hlen]; exact hcv
      ftrl_len :=
        have hlen : vs.frame_trail.length = h.max_vars.toNat + 1 :=
          inv.lens .frame_trail (by decide)
        by rw [hlen]; exact Nat.le_refl _
      hp_len :=
        have hlen : vs.heap.length = h.max_vars.toNat := inv.lens .heap (by decide)
        by rw [hlen]; exact hcv
      ps_len :=
        have hlen : vs.pos.length = h.max_vars.toNat := inv.lens .pos (by decide)
        by rw [hlen]; exact hcv
      sc_len :=
        have hlen : vs.score.length = h.max_vars.toNat := inv.lens .score (by decide)
        by rw [hlen]; exact hcv }
  have hm1 : (Eq (h.At hp) ⋆ ArrSet h walkWarmupArrs vs ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m := by
    unfold WarmupMem at hm; exact by framecalc using hm
  refine hBt (hp, 0#64, ()) m _ X ⟨h, vs, array64 (hp - 2304#64) ext ⋆ R, hok, hm1, ?_⟩
  dsimp only
  split
  · rename_i hcl_le
    have hcl0 : h.cur_level = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      have : (0#64 : BitVec 64).toNat = 0 := rfl
      omega
    exact hk h vs m hcl0 inv hm
  · rename_i hcl_gt
    have hlt : (0#64 : BitVec 64).toNat < h.cur_level.toNat := by
      have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
    intro ta' ba' hl' unass' qsi' qss' te' prop' vals' ptgt' pbst' lvl' rsns' trl' tpos' hp' ps'
      m' hpost hm'
    let h' := backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' 0#64
    let vs' : ArrVals :=
      { vs with
        values := vals', phases_target := ptgt', phases_best := pbst',
        level := lvl', reason := rsns', trail := trl', trail_pos := tpos',
        heap := hp', pos := ps' }
    have hpost_all := hpost
    obtain ⟨hpt_len, hpb_len, hraw⟩ := hpost_all
    obtain ⟨hvl, hll, hrl, htrl, htpl, hhpl, hpsl, hte_le, hpr_le, _⟩ := hraw
    have hcfg : h.CfgEq h' := by cases h; rfl
    have hmx' : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg.symm
    have hac' : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg.symm
    have hwc' : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg.symm
    have hsc' : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg.symm
    have hcv' : h'.cur_vars = h.cur_vars := by cases h; rfl
    have hal' : h'.arena_len = h.arena_len := by cases h; rfl
    have hwl' : h'.wlen = h.wlen := by cases h; rfl
    have hdm' : h'.dense_mode = h.dense_mode := by cases h; rfl
    have hinc' : h'.inconsistent = h.inconsistent := by cases h; rfl
    have hcl' : h'.cur_level = 0#64 := by cases h; rfl
    have hfu' : h'.fuel = h.fuel := by cases h; rfl
    have hoom' : h'.oom = h.oom := by cases h; rfl
    have hdel' : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
    have hbd' : WalkHdrBounds h' :=
      { dense :=
          { max_vars_lt := by rw [hmx']; exact inv.bounds.dense.max_vars_lt
            arena_cap_lt := by rw [hac']; exact inv.bounds.dense.arena_cap_lt
            wcap_lt := by rw [hwc']; exact inv.bounds.dense.wcap_lt
            cur_vars_le := by rw [hcv']; exact inv.bounds.dense.cur_vars_le
            arena_len_le := by rw [hal']; exact inv.bounds.dense.arena_len_le
            wlen_le := by rw [hwl']; exact inv.bounds.dense.wlen_le
            trail_end_le := by rw [hcv']; exact Nat.le_trans hte_le inv.bounds.dense.trail_end_le
            propagated_le := hpr_le }
        scratch_cap_lt := by rw [hsc']; exact inv.bounds.scratch_cap_lt }
    have hlen' : ArrLensOk h' walkWarmupArrs vs' := fun a ha => by
      have hl := arrLensOk_congr_hdr hcfg inv.lens a ha
      cases a <;> first | exact absurd (by decide) ha | exact hl |
        (dsimp only [vs', ArrVals.get, ArrayFieldTag.elemTy, Val] at hl ⊢;
          first | rwa [hvl] | rwa [hpt_len] | rwa [hpb_len] | rwa [hll] | rwa [hrl] |
            rwa [htrl] | rwa [htpl] | rwa [hhpl] | rwa [hpsl])
    have hun' : ∀ a, a ∉ walkWarmupArrs → vs' a = vs0 a := fun a ha => by
      have heq : vs' a = vs a := by
        cases a <;> first | rfl | exact absurd (by decide) ha
      exact heq.trans (inv.unowned a ha)
    have hcw' : CoreWitnessInv F0 F_cur h' vs' :=
      have htrl_len : vs.trail.length = h.max_vars.toNat := inv.lens .trail (by decide)
      coreWitnessInv_of_backtrack inv.core (by rw [htrl_len]; exact Nat.le_trans hte hcv)
        hlt hcv' hal' hwl' hdm' hinc' hcl' rfl rfl rfl rfl hpost
    have inv' : WarmupInv F0 F_cur h0 h' hp ext vs0 vs' :=
      { hdr_eq := by
          have h1 := congrArg (fun x =>
            (((((((((x.set_heap_len hl').set_unassigned unass').set_q_search_idx
              qsi').set_q_search_stamp qss').set_trail_end te').set_propagated
              prop').set_cur_level 0#64).set_target_assigned ta').set_best_assigned ba'))
            inv.hdr_eq
          change h' = _ at h1
          change h' = _
          rw [h1]; cases h; cases h0; rfl
        geom := inv.geom
        bounds := hbd'
        del_lt := hdel' ▸ inv.del_lt
        lens := hlen'
        unowned := hun'
        gu23 := inv.gu23
        core := hcw'
        wlok := denseWatchLargeOk_congr inv.wlok hdm' hcv' hal' hoom' rfl rfl rfl
        nodup := hal' ▸ inv.nodup
        perm := inv.perm
        fuel_le := hfu' ▸ inv.fuel_le }
    have hm_post : WarmupMem h' hp ext vs' R m' := by
      unfold WarmupMem; exact by framecalc using hm'
    exact hk h' vs' m' hcl' inv' hm_post

end LeanQbe.T.Examples.Kissat.Proofs.Walk