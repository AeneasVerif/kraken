/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_assign
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_watch_large_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_large_watches_dedup
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_watermark
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_tier1_limit
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_tier2_limit
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_delaying
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_bump_delay
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_reduce_delay
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_sync_tier_limits
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_best_watch_slice
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_commit
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_deduce
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_instantiate
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_finish
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_has_root_lit
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_root_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_reuse_prefix
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_clause
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_tier
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas

/-!
# Framed V2 Callee Contracts & `ArrSet` Carving Helpers for `Proofs.Vivify` (`Proofs.Vivify.DepsV2`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`framecalc.check = true`. Leaves `Proofs.Vivify.Deps` and all `17` V1 leaves untouched.

Defines:
1. Generic `ArrSet` carve / merge lemmas (`viv_carve`, `viv_merge`, and the `M6HdrExt`-framed
   `viv_carve_x`, `viv_merge_x`, `viv_carve_xin`, `viv_merge_xin`) used at every V2 call site:
   every `Spec.Vivify`, `Spec.Clause`, `Spec.Backtrack`, and `Spec.Tiers` callee contract quantifies
   its frame `R`, so carving `sub ⊆ as` into `ArrSet h sub vs ⋆ (ArrSet h (as \ sub) vs ⋆ R)` and
   merging back under `FullHdr.CfgEq` + unowned-tag preservation is all that is needed.
2. Small-footprint `M6HdrExt + propSearchArrs` contracts for the `PropSearch` externs
   `kissat_propagate_ignore` (`vivPropIgnoreSpec`) and `kissat_search_propagate`
   (`vivSearchPropSpec`), sharing the `VivPropPost` postcondition package.
3. `ArrSet`-indexed wrapper `assignArrSetSpec` for `Spec.Backtrack.assignSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Generic `ArrSet` Carve / Merge Lemmas -/

/-- Carve `sub ⊆ as` out of `ArrSet h as vs`, framing the remainder into the callee frame. -/
public theorem viv_carve {hp : BitVec 64} {h : FullHdr} {as sub : List ArrayFieldTag}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ as) (hnd : as.Nodup) (hnds : sub.Nodup)
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆ (ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) m := by
  rw [ArrSet.carve sub hsub hnd hnds] at hm
  simpa only [sep_assoc] using hm

/-- Merge a callee post-state `ArrSet h' sub vs'` back with the framed remainder. -/
public theorem viv_merge {hp : BitVec 64} {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ as) (hnd : as.Nodup) (hnds : sub.Nodup) (hcfg : h.CfgEq h')
    (hun : ∀ a, a ∉ sub → vs' a = vs a)
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆ (ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) m) :
    (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m := by
  rw [viv_arrSet_congr_unowned (as := as) hcfg hun] at hm
  rw [ArrSet.carve sub hsub hnd hnds]
  simpa only [sep_assoc] using hm

/-- Carve `sub ⊆ as` for a callee that does not own `M6HdrExt` (framing `array64 ext`). -/
public theorem viv_carve_x {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {as sub : List ArrayFieldTag} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ as) (hnd : as.Nodup) (hnds : sub.Nodup)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h as vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
      (array64 (hp - 2304#64) ext ⋆ ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) m := by
  rw [ArrSet.carve sub hsub hnd hnds] at hm
  have hc : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      (ArrSet h sub vs ⋆ ArrSet h (as.filter (· ∉ sub)) vs) ⋆ R) =
      (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
        (array64 (hp - 2304#64) ext ⋆ ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) := by
    ac_rfl
  rw [hc] at hm
  exact hm

/-- Merge back after a callee that does not own `M6HdrExt`. -/
public theorem viv_merge_x {hp : BitVec 64} {h h' : FullHdr} {ext : List (BitVec 64)}
    {as sub : List ArrayFieldTag} {vs vs' : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ as) (hnd : as.Nodup) (hnds : sub.Nodup) (hcfg : h.CfgEq h')
    (hun : ∀ a, a ∉ sub → vs' a = vs a)
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (array64 (hp - 2304#64) ext ⋆ ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) m) :
    (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' as vs' ⋆ R) m := by
  rw [viv_arrSet_congr_unowned (as := as) hcfg hun] at hm
  rw [ArrSet.carve sub hsub hnd hnds]
  have hc : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (array64 (hp - 2304#64) ext ⋆ ArrSet h' (as.filter (· ∉ sub)) vs' ⋆ R)) =
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        (ArrSet h' sub vs' ⋆ ArrSet h' (as.filter (· ∉ sub)) vs') ⋆ R) := by
    ac_rfl
  rw [← hc]
  exact hm

/-- Carve `sub ⊆ as` for a callee that also owns `M6HdrExt`. -/
public theorem viv_carve_xin {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {as sub : List ArrayFieldTag} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ as) (hnd : as.Nodup) (hnds : sub.Nodup)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h as vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h sub vs ⋆
      (ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) m := by
  rw [ArrSet.carve sub hsub hnd hnds] at hm
  simpa only [sep_assoc] using hm

/-- Merge back after a callee that also owns `M6HdrExt`. -/
public theorem viv_merge_xin {hp : BitVec 64} {h h' : FullHdr} {ext : List (BitVec 64)}
    {as sub : List ArrayFieldTag} {vs vs' : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ as) (hnd : as.Nodup) (hnds : sub.Nodup) (hcfg : h.CfgEq h')
    (hun : ∀ a, a ∉ sub → vs' a = vs a)
    (hm : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) m) :
    (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' as vs' ⋆ R) m := by
  rw [viv_arrSet_congr_unowned (as := as) hcfg hun] at hm
  rw [ArrSet.carve sub hsub hnd hnds]
  simpa only [sep_assoc] using hm

/-- Unowned-tag preservation is monotone in the owned footprint. -/
public theorem viv_unowned_mono {sub as : List ArrayFieldTag} {vs vs' : ArrVals}
    (hsub : sub ⊆ as) (hun : ∀ a, a ∉ sub → vs' a = vs a) :
    ∀ a, a ∉ as → vs' a = vs a :=
  fun a ha => hun a (fun hs => ha (hsub hs))

/-- Unowned-tag preservation is transitive. -/
public theorem viv_unowned_trans {as : List ArrayFieldTag} {vs₁ vs₂ vs₃ : ArrVals}
    (h₁₂ : ∀ a, a ∉ as → vs₂ a = vs₁ a) (h₂₃ : ∀ a, a ∉ as → vs₃ a = vs₂ a) :
    ∀ a, a ∉ as → vs₃ a = vs₁ a :=
  fun a ha => (h₂₃ a ha).trans (h₁₂ a ha)

/-- `ArrLensOk` over `as` from a lengths-preserving update on `sub ⊆ as` with `vs'` agreeing with
`vs` outside `sub`. -/
public theorem viv_arrLensOk_merge {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hcfg : h.CfgEq h') (hlen : ArrLensOk h as vs)
    (hlen' : ArrLensOk h' sub vs') (hun : ∀ a, a ∉ sub → vs' a = vs a) :
    ArrLensOk h' as vs' := fun a ha => by
  by_cases hs : a ∈ sub
  · exact hlen' a hs
  · have hl := viv_arrLensOk_of_cfgEq hcfg hlen a ha
    rw [hun a hs]; exact hl

/-! ## 2. Small-Footprint `PropSearch` Extern Contracts -/

/-- Shared postcondition package of `kissat_propagate_ignore(h, ignore_ref)` and
`kissat_search_propagate(h)` over `M6HdrExt + propSearchArrs` (`12` arrays). -/
public structure VivPropPost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h h' : FullHdr) (ext ext' : List (BitVec 64)) (vs vs' : ArrVals) (r : BitVec 64)
    (canFlush : Bool := false) :
    Prop where
  m6 : M6Geom hp ext'
  ext_rel : M6ExtInitOk ext → M6ExtInitOk ext' ∧ Tiers.M6ExtW2bPres ext ext'
  hdr : DenseHdrFrame h h'
  bounds : DenseHdrBounds h'
  lens : ArrLensOk h' Proofs.Dense.propSearchArrs vs'
  core : CoreWitnessInv F0 F_cur h' vs'
  unowned : ∀ a, a ∉ Proofs.Dense.propSearchArrs → vs' a = vs a
  glue_used_23_eq : vs'.glue_used[23]? = vs.glue_used[23]?
  values_pres : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?
  level_pres_vals : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.level[l / 2]? = vs.level[l / 2]?
  cur_level : h'.cur_level = h.cur_level
  probing : h'.probing = h.probing
  dense_mode : h'.dense_mode = h.dense_mode
  inconsistent : h'.inconsistent = h.inconsistent
  arena_len : h'.arena_len = h.arena_len
  arena_perm : ArenaPermEq h.arena_len.toNat vs.arena vs'.arena
  nodup_pres : ArenaVarsNodup h.arena_len.toNat vs.arena →
    ArenaVarsNodup h'.arena_len.toNat vs'.arena
  trail_end_ge : (canFlush = false ∨ h.cur_level ≠ 0#64 ∨ h.probing ≠ 0#64) →
    h.trail_end.toNat ≤ h'.trail_end.toNat
  trail_pres : (canFlush = false ∨ h.cur_level ≠ 0#64 ∨ h.probing ≠ 0#64) →
    ∀ i < h.trail_end.toNat, vs'.trail[i]? = vs.trail[i]?
  level_pres : (canFlush = false ∨ h.cur_level ≠ 0#64 ∨ h.probing ≠ 0#64) →
    ∀ i < h.trail_end.toNat,
      vs'.level[(vs.trail[i]?.getD 0#32).toNat / 2]? =
        vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?
  reason_pres : (canFlush = false ∨ h.cur_level ≠ 0#64 ∨ h.probing ≠ 0#64) →
    ∀ i < h.trail_end.toNat,
      vs'.reason[(vs.trail[i]?.getD 0#32).toNat / 2]? =
        vs.reason[(vs.trail[i]?.getD 0#32).toNat / 2]?
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat
  watch_ok : DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs'
  ret : r = 0#64 ∨ r = 1#64 ∨ r = 2#64
  on_0 : r = 0#64 → h'.propagated = h'.trail_end ∧ (h.confl_type = 0#64 → h'.confl_type = 0#64) ∧
    (h.oom = 0#64 → h'.oom = 0#64)
  on_1 : r = 1#64 → h'.oom = 0#64 ∧ VivConflictOk F_cur h' vs'
  on_1_root : r = 1#64 → h.cur_level = 0#64 → F0.Unsat
  on_2 : r = 2#64 → h'.oom ≠ 0#64 ∨ h'.fuel = 0#64
  noop : (canFlush = false ∨ h.cur_level ≠ 0#64 ∨ h.unflushed = 0#64 ∨ h.probing ≠ 0#64) →
    h.propagated = h.trail_end → r = 0#64 ∧ ext' = ext ∧ h' = h ∧ vs' = vs

/-- Small-footprint `M6HdrExt + propSearchArrs` contract for
`kissat_propagate_ignore(h, ignore_ref)`: BCP skipping large clause `ignore_ref`. -/
@[expose] public def vivPropIgnoreSpec : Spec [i64, i64] [i64] :=
  fun (hp, ignore_ref, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64)) (h : FullHdr)
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ VivCapBounds h ∧
      ArrLensOk h Proofs.Dense.propSearchArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h Proofs.Dense.propSearchArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        VivPropPost F0 F_cur hp h h' ext ext' vs vs' r (canFlush := false) →
        (r = 1#64 → h'.confl_type = 2#64 → h'.confl_ref ≠ ignore_ref) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' Proofs.Dense.propSearchArrs vs' ⋆ R) m' →
        Q (r, ()) m'

public theorem vivPropIgnoreSpec_xfree : Spec.XFree vivPropIgnoreSpec := by xfree

/-- Small-footprint `M6HdrExt + propSearchArrs` contract for `kissat_search_propagate(h)`. -/
@[expose] public def vivSearchPropSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64)) (h : FullHdr)
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ VivCapBounds h ∧
      ArrLensOk h Proofs.Dense.propSearchArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h Proofs.Dense.propSearchArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        VivPropPost F0 F_cur hp h h' ext ext' vs vs' r (canFlush := true) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' Proofs.Dense.propSearchArrs vs' ⋆ R) m' →
        Q (r, ()) m'

public theorem vivSearchPropSpec_xfree : Spec.XFree vivSearchPropSpec := by xfree

public theorem propSearchArrs_sub_full : Proofs.Dense.propSearchArrs ⊆ vivFullArrs := by decide
public theorem collectFlushLargeDedupArrs_sub_full :
    collectFlushLargeDedupArrs ⊆ vivFullArrs := by decide
public theorem flushTrailArrs_sub_full : flushTrailArrs ⊆ vivFullArrs := by decide
public theorem vivBestWatchSliceArrs_sub_commit :
    vivBestWatchSliceArrs ⊆ vivCommitArrs := by decide
public theorem vivBestWatchSliceArrs_sub_full :
    vivBestWatchSliceArrs ⊆ vivFullArrs := by decide

/-! ## 3. `ArrSet` Wrapper for `Spec.Backtrack.assignSpec` -/

/-- Exact `7`-array footprint of `kissat_assign` (`AssignMem`). -/
@[expose] public def vivAssignArrs : List ArrayFieldTag :=
  [.values, .phases, .flags, .level, .reason, .trail, .trail_pos]

public theorem vivAssignArrs_nodup : vivAssignArrs.Nodup := by decide

public theorem vivAssignArrs_sub_full : vivAssignArrs ⊆ vivFullArrs := by decide

/-- Post-state array values on the active branch of `kissat_assign(h, lit, rsn)`. -/
@[expose] public def assignVals (h : FullHdr) (vs : ArrVals) (lit rsn : BitVec 32) : ArrVals :=
  let alvl := BitVec.ofNat 32 h.cur_level.toNat
  let v := lit.toNat / 2
  { vs with
    values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
    phases := if h.probing = 0#64 then
        vs.phases.set v (if (lit &&& 1#32) ≠ 0#32 then 0xFF#8 else 1#8)
      else vs.phases
    flags := if alvl = 0#32 then vs.flags.set v (vs.flags[v]?.getD 0#32 &&& ~~~1#32)
      else vs.flags
    level := vs.level.set v alvl
    reason := vs.reason.set v (if alvl = 0#32 then 0xFFFFFFFF#32 else rsn)
    trail := vs.trail.set h.trail_end.toNat lit
    trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat) }

/-- `ArrSet`-indexed wrapper for `Spec.Backtrack.assignSpec` over any `as ⊇ vivAssignArrs`. -/
@[expose] public def assignArrSetSpec (as : List ArrayFieldTag) : Spec [i64, i32, i32] [] :=
  fun (hp, lit, rsn, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      0 < h.cur_level.toNat ∧
      h.cur_level.toNat < 2 ^ 32 ∧
      AssignOk h vs.values vs.phases vs.flags vs.level vs.reason vs.trail vs.trail_pos ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
          vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 then
        Q () m
      else
        ∀ m',
          (Eq ((assignHdrSet h lit vs.flags (BitVec.ofNat 32 h.cur_level.toNat)).At hp) ⋆
            ArrSet (assignHdrSet h lit vs.flags (BitVec.ofNat 32 h.cur_level.toNat)) as
              (assignVals h vs lit rsn) ⋆ R) m' →
          Q () m'

private theorem assignMem_eq_arrSet (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) :
    (AssignMem hp h vs.values vs.phases vs.flags vs.level vs.reason vs.trail vs.trail_pos ⋆ R) =
    (Eq (h.At hp) ⋆ ArrSet h vivAssignArrs vs ⋆ R) := by
  simp only [AssignMem, ArrSet, vivAssignArrs, List.map, ArrSet.sepL, arrAtom, sep_emp]
  ac_rfl

public theorem assignArrSetSpec_of_spec {Γ : Env} {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : vivAssignArrs ⊆ as)
    (h : Γ.Has "kissat_assign" Backtrack.assignSpec) :
    Γ.Has "kissat_assign" (assignArrSetSpec as) := by
  rintro ⟨hp, lit, rsn, ⟨⟩⟩ m Q X ⟨hdr, vs, R, hpos, hlt, hok, hm, hQ⟩
  have hm1 := viv_carve hsub hnd vivAssignArrs_nodup hm
  rw [← assignMem_eq_arrSet hp hdr vs] at hm1
  have halvl : BitVec.ofNat 32 hdr.cur_level.toNat ≠ 0#32 := by
    intro heq
    have hnat := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_zero] at hnat
    omega
  refine h (hp, lit, rsn, ()) m Q X
    ⟨hdr, vs.values, vs.phases, vs.flags, vs.level, vs.reason, vs.trail, vs.trail_pos,
      ArrSet hdr (as.filter (· ∉ vivAssignArrs)) vs ⋆ R, hok, ?_⟩
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr (Or.inr (Or.inr halvl))))]
  refine ⟨by simpa only [sep_assoc] using hm1, ?_⟩
  split
  · simp only [*, ↓reduceIte] at hQ ⊢; exact hQ
  · rename_i hcond
    simp only [hcond, ↓reduceIte] at hQ
    intro m' hm'
    refine hQ m' ?_
    have hcfg : hdr.CfgEq (assignHdrSet hdr lit vs.flags
        (BitVec.ofNat 32 hdr.cur_level.toNat)) := by
      cases hdr; rfl
    refine viv_merge hsub hnd vivAssignArrs_nodup hcfg (vs := vs)
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
    unfold assignPostMem at hm'
    rw [← assignMem_eq_arrSet]
    exact hm'

/-! ## 4. V2 Wrappers (`mark_added_literal`, `watch_large_clauses`, `best_watch_slice`) -/

/-- Exact `2`-array footprint of `kissat_mark_added_literal`. -/
@[expose] public def vivMarkAddedLitArrs : List ArrayFieldTag :=
  [.flags, .glue_used]

public theorem vivMarkAddedLitArrs_nodup : vivMarkAddedLitArrs.Nodup := by decide
public theorem vivMarkAddedLitArrs_sub_commit :
    vivMarkAddedLitArrs ⊆ vivCommitArrs := by decide
public theorem vivMarkAddedLitArrs_sub_full :
    vivMarkAddedLitArrs ⊆ vivFullArrs := by decide

/-- `ArrSet`-indexed wrapper for `Spec.Limits.markAddedLiteralSpec` over any
`as ⊇ vivMarkAddedLitArrs`. -/
@[expose] public def vivMarkAddedLitArrSetSpec (as : List ArrayFieldTag) :
    Spec [i64, i32] [] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.cur_vars.toNat < 2 ^ 32 ∧
      h.cur_vars.toNat ≤ vs.flags.length ∧
      vs.glue_used.length = 64 ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 then
        Q () m
      else
        ∀ m',
          let v := lit.toNat / 2
          let fv := vs.flags[v]?.getD 0#32
          let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
          let fl' := vs.flags.set v (fv ||| 8#32 ||| fbit)
          let gu' := if (fv &&& fbit) = 0#32 then
              extSet64List vs.glue_used 24 (extGet64Val vs.glue_used 24 + 1#64)
            else vs.glue_used
          (Eq (h.At hp) ⋆ ArrSet h as { vs with flags := fl', glue_used := gu' } ⋆ R) m' →
          Q () m'

public theorem vivMarkAddedLitArrSetSpec_of_spec {Γ : Env} {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : vivMarkAddedLitArrs ⊆ as)
    (h : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec) :
    Γ.Has "kissat_mark_added_literal" (vivMarkAddedLitArrSetSpec as) := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨hdr, vs, R, h1, h2, h3, hm, hQ⟩
  have hm1 := viv_carve hsub hnd vivMarkAddedLitArrs_nodup hm
  have heq : ArrSet hdr vivMarkAddedLitArrs vs =
      (array (t := i32) hdr.flags vs.flags ⋆ array (t := i32) hdr.glue_used vs.glue_used) := by
    simp only [ArrSet, vivMarkAddedLitArrs, List.map, ArrSet.sepL, arrAtom, sep_emp]
  rw [heq] at hm1
  refine h (hp, lit, ()) m Q X
    ⟨hdr, vs.flags, vs.glue_used,
      ArrSet hdr (as.filter (· ∉ vivMarkAddedLitArrs)) vs ⋆ R,
      h1, h2, h3, by simpa only [sep_assoc] using hm1, ?_⟩
  dsimp only
  split
  · simp only [*, ↓reduceIte] at hQ ⊢; exact hQ
  · rename_i hcond
    simp only [hcond, ↓reduceIte] at hQ
    intro m' hm'
    refine hQ m' ?_
    let v := lit.toNat / 2
    let fv := vs.flags[v]?.getD 0#32
    let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
    let fl' := vs.flags.set v (fv ||| 8#32 ||| fbit)
    let gu' := if (fv &&& fbit) = 0#32 then
        extSet64List vs.glue_used 24 (extGet64Val vs.glue_used 24 + 1#64)
      else vs.glue_used
    refine viv_merge hsub hnd vivMarkAddedLitArrs_nodup rfl (vs := vs)
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
    have heq' : ArrSet hdr vivMarkAddedLitArrs { vs with flags := fl', glue_used := gu' } =
        (array (t := i32) hdr.flags fl' ⋆ array (t := i32) hdr.glue_used gu') := by
      simp only [ArrSet, vivMarkAddedLitArrs, List.map, ArrSet.sepL, arrAtom, sep_emp]
    rw [heq']
    simpa only [sep_assoc] using hm'

/-- Exact `6`-array footprint of `Spec.Collect.watchLargeClausesSpec`. -/
@[expose] public def vivWatchLargeArrs : List ArrayFieldTag :=
  [.arena, .values, .level, .watch_vec, .watch_stk, .wsort]

public theorem vivWatchLargeArrs_nodup : vivWatchLargeArrs.Nodup := by decide
public theorem vivWatchLargeArrs_sub_full : vivWatchLargeArrs ⊆ vivFullArrs := by decide

/-- `ArrSet`-indexed wrapper for `Spec.Collect.watchLargeClausesSpec` over any
`as ⊇ vivWatchLargeArrs`. -/
@[expose] public def vivWatchLargeArrSetSpec (as : List ArrayFieldTag) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchLargeOk h vs.arena vs.values vs.level vs.watch_vec vs.watch_stk vs.wsort ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        vs.arena vs.watch_vec vs.watch_stk ∧
      (∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairs vs.watch_stk
          (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) ∧
      (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m ∧
      ∀ (oom' wlen' wusable' : BitVec 64) (ar' wvec' wstk' wsort' : List (BitVec 32))
        (m' : Mem 64),
        let h' := ((h.set_oom oom').set_wlen wlen').set_wusable wusable'
        let vs' := { vs with
          arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
        WatchLargeOk h' ar' vs.values vs.level wvec' wstk' wsort' →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
        WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar' wvec' wstk' →
        (h'.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
          arenaWatchLargePairsOk (arenaClauseRefs ar' h.arena_len.toNat) ar' oom'
            h.cur_vars.toNat l (arenaWatchLargePairs wstk' (watchOff wvec' l)
              (watchSize wvec' l))) →
        ArenaPermEq h.arena_len.toNat vs.arena ar' →
        (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m' →
        Q () m'

public theorem vivWatchLargeArrSetSpec_of_spec {Γ : Env} {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : vivWatchLargeArrs ⊆ as)
    (h : Γ.Has "kissat_watch_large_clauses" Collect.watchLargeClausesSpec) :
    Γ.Has "kissat_watch_large_clauses" (vivWatchLargeArrSetSpec as) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨hdr, F_cur, vs, R, hok, har, hndv, hsrch, hw, he, hm, hQ⟩
  have hm1 := viv_carve hsub hnd vivWatchLargeArrs_nodup hm
  have heq : ArrSet hdr vivWatchLargeArrs vs =
      (array (t := i32) hdr.arena vs.arena ⋆ array (t := i8) hdr.values vs.values ⋆
        array (t := i32) hdr.level vs.level ⋆ array (t := i32) hdr.watch_vec vs.watch_vec ⋆
        array (t := i32) hdr.watch_stk vs.watch_stk ⋆ array (t := i32) hdr.wsort vs.wsort) := by
    simp only [ArrSet, vivWatchLargeArrs, List.map, ArrSet.sepL, arrAtom, sep_emp, sep_assoc]
  rw [heq] at hm1
  refine h (hp, ()) m Q X
    ⟨hdr, F_cur, vs.arena, vs.values, vs.level, vs.watch_vec, vs.watch_stk, vs.wsort,
      ArrSet hdr (as.filter (· ∉ vivWatchLargeArrs)) vs ⋆ R,
      hok, har, hndv, hsrch, hw, he, by simpa only [sep_assoc] using hm1,
      fun oom' wlen' wu' ar' wvec' wstk' wsort' m' h1 h2 h3 h4 h5 h6 hm' => ?_⟩
  refine hQ oom' wlen' wu' ar' wvec' wstk' wsort' m' h1 h2 h3 h4 h5 h6 ?_
  have hcfg : hdr.CfgEq (((hdr.set_oom oom').set_wlen wlen').set_wusable wu') := by
    cases hdr; rfl
  refine viv_merge hsub hnd vivWatchLargeArrs_nodup hcfg (vs := vs)
    (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
  have heq' : ArrSet (((hdr.set_oom oom').set_wlen wlen').set_wusable wu') vivWatchLargeArrs
        { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' } =
      (array (t := i32) hdr.arena ar' ⋆ array (t := i8) hdr.values vs.values ⋆
        array (t := i32) hdr.level vs.level ⋆ array (t := i32) hdr.watch_vec wvec' ⋆
        array (t := i32) hdr.watch_stk wstk' ⋆ array (t := i32) hdr.wsort wsort') := by
    simp only [ArrSet, vivWatchLargeArrs, List.map, ArrSet.sepL, arrAtom, sep_emp, sep_assoc]
    rfl
  rw [heq']
  simpa only [sep_assoc] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
