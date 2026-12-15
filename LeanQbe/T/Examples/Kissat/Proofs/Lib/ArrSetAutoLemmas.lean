/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Core
import LeanQbe.T.Logic.MemLemmas

/-!
# Pure `ArrSet` Carving, Merge, & Lens-Predicate Lemmas (`Proofs.Lib.ArrSetAutoLemmas`)

Zero-`meta` kernel lemmas split out of `ArrSetAuto.lean` so downstream Kissat and Vibesat proofs
import the congruence/carving/merge bridge theorems and `ArrSet.pred` without pulling in `meta`
tactic IR.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec

open Std.ExtHashMap
open LeanQbe.T

namespace FullHdr.CfgEq

public theorem refl (h : FullHdr) : h.CfgEq h := rfl

public theorem symm {h₁ h₂ : FullHdr} (h : h₁.CfgEq h₂) : h₂.CfgEq h₁ := Eq.symm h

public theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : h₁.CfgEq h₂) (h₂₃ : h₂.CfgEq h₃) : h₁.CfgEq h₃ :=
  Eq.trans h₂₃ h₁₂

end FullHdr.CfgEq

public theorem M6Geom.set {hp : BitVec 64} {ext : List (BitVec 64)}
    (h : M6Geom hp ext) (k : Nat) (v : BitVec 64) : M6Geom hp (ext.set k v) :=
  ⟨h.cfg, by rw [List.length_set]; exact h.len⟩

namespace ArrayFieldTag

public theorem coreArrays_length : coreArrays.length = 17 := by decide
public theorem scratchArrays_length : scratchArrays.length = 24 := by decide
public theorem all_length : all.length = 41 := by decide
public theorem all_nodup : all.Nodup := by decide

public theorem mem_all (a : ArrayFieldTag) : a ∈ all := by
  cases a <;> decide


public theorem ptr_congr_hdr {h h' : FullHdr} (hc : h.CfgEq h') (a : ArrayFieldTag) :
    ptr h' a = ptr h a := by
  cases a
  · exact congrArg FullHdrCfg.values hc
  · exact congrArg FullHdrCfg.lit_mark hc
  · exact congrArg FullHdrCfg.mark hc
  · exact congrArg FullHdrCfg.flags hc
  · exact congrArg FullHdrCfg.level hc
  · exact congrArg FullHdrCfg.reason hc
  · exact congrArg FullHdrCfg.trail hc
  · exact congrArg FullHdrCfg.trail_pos hc
  · exact congrArg FullHdrCfg.tmp_lits hc
  · exact congrArg FullHdrCfg.min_clr hc
  · exact congrArg FullHdrCfg.frame_trail hc
  · exact congrArg FullHdrCfg.frame_dec hc
  · exact congrArg FullHdrCfg.watch_vec hc
  · exact congrArg FullHdrCfg.repr hc
  · exact congrArg FullHdrCfg.min_stk hc
  · exact congrArg FullHdrCfg.arena hc
  · exact congrArg FullHdrCfg.watch_stk hc
  · exact congrArg FullHdrCfg.walk_vals hc
  · exact congrArg FullHdrCfg.phases hc
  · exact congrArg FullHdrCfg.phases_target hc
  · exact congrArg FullHdrCfg.phases_best hc
  · exact congrArg FullHdrCfg.walk_best hc
  · exact congrArg FullHdrCfg.heap hc
  · exact congrArg FullHdrCfg.pos hc
  · exact congrArg FullHdrCfg.shrink_stk hc
  · exact congrArg FullHdrCfg.q_prev hc
  · exact congrArg FullHdrCfg.q_next hc
  · exact congrArg FullHdrCfg.q_stamp hc
  · exact congrArg FullHdrCfg.wsort hc
  · exact congrArg FullHdrCfg.work_stk1 hc
  · exact congrArg FullHdrCfg.work_stk2 hc
  · exact congrArg FullHdrCfg.tarjan_mark hc
  · exact congrArg FullHdrCfg.tarjan_reach hc
  · exact congrArg FullHdrCfg.score hc
  · exact congrArg FullHdrCfg.sim_sig hc
  · exact congrArg FullHdrCfg.glue_used hc
  · exact congrArg FullHdrCfg.last_learned hc
  · exact congrArg FullHdrCfg.delayed hc
  · exact congrArg FullHdrCfg.red_refs hc
  · exact congrArg FullHdrCfg.extend_stk hc
  · exact congrArg FullHdrCfg.scratch_buf hc

end ArrayFieldTag

namespace ArrVals

/-- Normalize `CoeFun` application `vs a` to canonical `vs.get a` in both `simp` and `dsimp`
(definitional `rfl`, so `dsimp` fires it automatically!). -/
@[simp, grind =] public theorem coe_eq_get (vs : ArrVals) (a : ArrayFieldTag) :
    vs a = vs.get a := rfl

@[simp, grind =] public theorem get_set_self_get (vs : ArrVals) (a : ArrayFieldTag)
    (xs : List (Val a.elemTy)) : (vs.set a xs).get a = xs := by cases a <;> rfl

@[simp, grind =] public theorem get_set_ne_get (vs : ArrVals) {a b : ArrayFieldTag} (hne : b ≠ a)
    (xs : List (Val a.elemTy)) : (vs.set a xs).get b = vs.get b := by
  cases a <;> cases b <;> first | exact absurd rfl hne | rfl

@[simp, grind =] public theorem get_ofFn_get (f : (a : ArrayFieldTag) → List (Val a.elemTy))
    (a : ArrayFieldTag) : (ofFn f).get a = f a := by cases a <;> rfl

-- Backwards-compatible non-`@[simp]` aliases (zero `simpNF` warnings, zero caller breakage):
public theorem get_set_self (vs : ArrVals) (a : ArrayFieldTag)
    (xs : List (Val a.elemTy)) : (vs.set a xs) a = xs := get_set_self_get vs a xs
public theorem get_set_ne (vs : ArrVals) {a b : ArrayFieldTag} (hne : b ≠ a)
    (xs : List (Val a.elemTy)) : (vs.set a xs) b = vs b := get_set_ne_get vs hne xs
public theorem get_ofFn (f : (a : ArrayFieldTag) → List (Val a.elemTy))
    (a : ArrayFieldTag) : (ofFn f) a = f a := get_ofFn_get f a

@[ext] public theorem ext {vs₁ vs₂ : ArrVals} (h : ∀ a, vs₁ a = vs₂ a) : vs₁ = vs₂ := by
  cases vs₁; cases vs₂
  congr 1
  · exact h .values
  · exact h .lit_mark
  · exact h .mark
  · exact h .flags
  · exact h .level
  · exact h .reason
  · exact h .trail
  · exact h .trail_pos
  · exact h .tmp_lits
  · exact h .min_clr
  · exact h .frame_trail
  · exact h .frame_dec
  · exact h .watch_vec
  · exact h .repr
  · exact h .min_stk
  · exact h .arena
  · exact h .watch_stk
  · exact h .walk_vals
  · exact h .phases
  · exact h .phases_target
  · exact h .phases_best
  · exact h .walk_best
  · exact h .heap
  · exact h .pos
  · exact h .shrink_stk
  · exact h .q_prev
  · exact h .q_next
  · exact h .q_stamp
  · exact h .wsort
  · exact h .work_stk1
  · exact h .work_stk2
  · exact h .tarjan_mark
  · exact h .tarjan_reach
  · exact h .score
  · exact h .sim_sig
  · exact h .glue_used
  · exact h .last_learned
  · exact h .delayed
  · exact h .red_refs
  · exact h .extend_stk
  · exact h .scratch_buf

end ArrVals

public theorem arrAtom_eq_array (h : FullHdr) (a : ArrayFieldTag) (vs : ArrVals) :
    arrAtom h a vs = array (t := a.elemTy) (ArrayFieldTag.ptr h a) (vs a) := by
  cases a <;> first | rfl | exact array64_eq_array _ _

public theorem arrAtom_congr_hdr {h h' : FullHdr} (hc : h.CfgEq h')
    (a : ArrayFieldTag) (vs : ArrVals) :
    arrAtom h' a vs = arrAtom h a vs := by
  simp only [arrAtom_eq_array, ArrayFieldTag.ptr_congr_hdr hc a]

public theorem arrAtom_congr_vals {h : FullHdr} {a : ArrayFieldTag} {vs vs' : ArrVals}
    (heq : vs' a = vs a) :
    arrAtom h a vs' = arrAtom h a vs := by
  simp only [arrAtom_eq_array, heq]


namespace ArrSet

private theorem sepL_append (xs ys : List (Mem 64 → Prop)) :
    ArrSet.sepL (xs ++ ys) = (ArrSet.sepL xs ⋆ ArrSet.sepL ys) := by
  induction xs with
  | nil => simp only [List.nil_append, ArrSet.sepL, emp_sep]
  | cons x xs ih => simp only [List.cons_append, ArrSet.sepL, ih, sep_assoc]

private theorem sepL_perm {xs ys : List (Mem 64 → Prop)} (hp : xs.Perm ys) :
    ArrSet.sepL xs = ArrSet.sepL ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [ArrSet.sepL, ih]
  | swap x y l =>
    simp only [ArrSet.sepL]
    rw [← sep_assoc, sep_comm y x, sep_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem list_perm_filter_partition {α : Type _} (p : α → Bool) :
    ∀ (xs : List α), xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => by simp
  | x :: xs => by
    have ih := list_perm_filter_partition p xs
    by_cases hx : p x = true
    · simp only [List.filter_cons, hx, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact .cons x ih
    · have hxf : p x = false := Bool.eq_false_iff.mpr hx
      simp only [List.filter_cons, hxf, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.Perm.cons x ih).trans List.perm_middle.symm

private theorem list_perm_of_nodup_mem_iff {α : Type _} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ a, a ∈ xs ↔ a ∈ ys) → xs.Perm ys
  | [], [], _, _, _ => .nil
  | [], y :: _, _, _, h => by
    have : y ∈ ([] : List α) := (h y).mpr List.mem_cons_self
    cases this
  | x :: xs, ys, hndx, hndy, h => by
    have hx_mem : x ∈ ys := (h x).mp List.mem_cons_self
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hndx).2
    have hx_nin : x ∉ xs := (List.nodup_cons.mp hndx).1
    have hnd_er : (ys.erase x).Nodup := hndy.erase x
    have hiff : ∀ a, a ∈ xs ↔ a ∈ ys.erase x := by
      intro a
      rw [hndy.mem_erase_iff]
      constructor
      · intro ha
        have hne : a ≠ x := fun heq => hx_nin (heq ▸ ha)
        exact ⟨hne, (h a).mp (List.mem_cons_of_mem x ha)⟩
      · rintro ⟨hne, hay⟩
        rcases List.mem_cons.mp ((h a).mpr hay) with rfl | hxs
        · exact absurd rfl hne
        · exact hxs
    have ih := list_perm_of_nodup_mem_iff hnd_xs hnd_er hiff
    exact (List.Perm.cons x ih).trans (List.perm_cons_erase hx_mem).symm

@[simp] public theorem nil (h : FullHdr) (vs : ArrVals) : ArrSet h [] vs = emp := rfl

@[simp] public theorem cons (h : FullHdr) (a : ArrayFieldTag) (as : List ArrayFieldTag)
    (vs : ArrVals) :
    ArrSet h (a :: as) vs = (arrAtom h a vs ⋆ ArrSet h as vs) := rfl

public theorem append (h : FullHdr) (as bs : List ArrayFieldTag) (vs : ArrVals) :
    ArrSet h (as ++ bs) vs = (ArrSet h as vs ⋆ ArrSet h bs vs) := by
  unfold ArrSet
  rw [List.map_append, sepL_append]

public theorem perm {h : FullHdr} {as bs : List ArrayFieldTag} {vs : ArrVals}
    (hp : as.Perm bs) : ArrSet h as vs = ArrSet h bs vs :=
  sepL_perm (hp.map (arrAtom h · vs))

/-- Split any `Nodup` subset `sub ⊆ as` out of a `Nodup` list `as`. -/
public theorem carve {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (sub : List ArrayFieldTag) (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup) :
    ArrSet h as vs = (ArrSet h sub vs ⋆ ArrSet h (as.filter (· ∉ sub)) vs) := by
  have hpart := list_perm_filter_partition (fun a => decide (a ∈ sub)) as
  have hfilt : (as.filter (fun a => decide (a ∈ sub))).Perm sub := by
    refine list_perm_of_nodup_mem_iff (hnd_as.filter _) hnd_sub ?_
    intro a
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ha => ha.2, fun ha => ⟨hsub ha, ha⟩⟩
  have hperm : as.Perm (sub ++ as.filter (· ∉ sub)) := by
    refine hpart.trans (List.Perm.append hfilt ?_)
    have hnot : as.filter (fun x => !decide (x ∈ sub)) = as.filter (· ∉ sub) := by
      simp only [decide_not]
    rw [hnot]
  rw [perm hperm, append]

/-- Symmetric merge form of `ArrSet.carve`. -/
public theorem merge {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (sub : List ArrayFieldTag) (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup) :
    (ArrSet h sub vs ⋆ ArrSet h (as.filter (· ∉ sub)) vs) = ArrSet h as vs :=
  (carve sub hsub hnd_as hnd_sub).symm

/-- Carve a single array tag `a ∈ as` out of `ArrSet h as vs`. -/
public theorem extract {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ as) :
    ArrSet h as vs = (arrAtom h a vs ⋆ ArrSet h (as.erase a) vs) :=
  perm (List.perm_cons_erase ha)

/-- Re-insert a single array tag `a ∈ as` back into `ArrSet h as vs`. -/
public theorem insert {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ as) :
    (arrAtom h a vs ⋆ ArrSet h (as.erase a) vs) = ArrSet h as vs :=
  (extract ha).symm

/-- Filter form of single-element extraction for `Nodup` lists. -/
public theorem extract_filter {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ as) (hnd : as.Nodup) :
    ArrSet h as vs = (arrAtom h a vs ⋆ ArrSet h (as.filter (· ≠ a)) vs) := by
  have hsub : [a] ⊆ as := by simp [ha]
  have hnd1 : ([a] : List ArrayFieldTag).Nodup := by simp
  have hc := carve (h := h) (as := as) (vs := vs) [a] hsub hnd hnd1
  simpa only [cons, nil, sep_emp, List.mem_singleton, decide_not] using hc

/-- Any `FullHdr.CfgEq`-preserving header update leaves `ArrSet` unchanged. -/
public theorem congr_hdr {h h' : FullHdr} (hc : h.CfgEq h')
    {as : List ArrayFieldTag} {vs : ArrVals} :
    ArrSet h as vs = ArrSet h' as vs := by
  unfold ArrSet
  congr 1
  apply List.map_congr_left
  intro a _
  exact (arrAtom_congr_hdr hc a vs).symm

/-- `ArrSet h as` depends only on values of tags `a ∈ as`. -/
public theorem congr_vals {h : FullHdr} {as : List ArrayFieldTag} {vs vs' : ArrVals}
    (heq : ∀ a ∈ as, vs' a = vs a) :
    ArrSet h as vs' = ArrSet h as vs := by
  unfold ArrSet
  congr 1
  apply List.map_congr_left
  intro a ha
  exact arrAtom_congr_vals (heq a ha)

/-- Setting a tag `a ∉ as` leaves `ArrSet h as` unchanged. -/
public theorem set_of_not_mem {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∉ as) (xs : List (Val a.elemTy)) :
    ArrSet h as (vs.set a xs) = ArrSet h as vs :=
  congr_vals fun b hb => ArrVals.get_set_ne vs (fun heq => ha (by subst heq; exact hb)) xs

/-- Split `ArrSet h ArrayFieldTag.all vs` into `coreArrays` and `scratchArrays`. -/
public theorem all_eq_core_sep_scratch (h : FullHdr) (vs : ArrVals) :
    ArrSet h ArrayFieldTag.all vs =
      (ArrSet h ArrayFieldTag.coreArrays vs ⋆ ArrSet h ArrayFieldTag.scratchArrays vs) :=
  append h ArrayFieldTag.coreArrays ArrayFieldTag.scratchArrays vs

end ArrSet

public theorem swpSchedRegion_congr {h h' : FullHdr}
    (ha : h'.arena = h.arena) (hm : h'.max_vars = h.max_vars) :
    swpSchedRegion h' = swpSchedRegion h := by
  unfold swpSchedRegion swpSchedBytes
  rw [ha, hm]

public theorem swpSchedRegion_cfgEq {h h' : FullHdr} (hc : h.CfgEq h') :
    swpSchedRegion h' = swpSchedRegion h :=
  swpSchedRegion_congr (congrArg FullHdrCfg.arena hc) (congrArg FullHdrCfg.max_vars hc)


end LeanQbe.T.Examples.Kissat.Spec

namespace LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

public theorem arrSet_congr_vals_nil (h : FullHdr) (vs vs' : ArrVals) :
    ArrSet h [] vs = ArrSet h [] vs' := rfl

public theorem arrSet_congr_vals_cons (h : FullHdr) (a : ArrayFieldTag)
    (as : List ArrayFieldTag) (vs vs' : ArrVals)
    (ha : ArrVals.get vs a = ArrVals.get vs' a) (has : ArrSet h as vs = ArrSet h as vs') :
    ArrSet h (a :: as) vs = ArrSet h (a :: as) vs' := by
  rw [ArrSet.cons, ArrSet.cons, arrAtom_congr_vals ha.symm, has]

public theorem arrSet_carve_empty_rem {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hrem : as.filter (· ∉ sub) = [])
    (hCon : ArrSet h sub vs = ArrSet h' sub vs') :
    ArrSet h as vs = ArrSet h' sub vs' := by
  rw [ArrSet.carve sub hsub hnd_as hnd_sub, hrem, ArrSet.nil, sep_emp, hCon]

public theorem arrSet_carve_congr_left {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hL : ArrSet h sub vs = ArrSet h' sub vs') :
    ArrSet h as vs = (ArrSet h' sub vs' ⋆ ArrSet h (as.filter (· ∉ sub)) vs) := by
  rw [ArrSet.carve sub hsub hnd_as hnd_sub, hL]

public theorem arrSet_merge_congr {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hRem : ArrSet h (as.filter (· ∉ sub)) vs = ArrSet h' (as.filter (· ∉ sub)) vs') :
    (ArrSet h' sub vs' ⋆ ArrSet h (as.filter (· ∉ sub)) vs) = ArrSet h' as vs' := by
  rw [hRem, ArrSet.merge sub hsub hnd_as hnd_sub]

public theorem arrSet_merge_congr_both {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' vsMerged : ArrVals}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hIn : ArrSet h' sub vs' = ArrSet h' sub vsMerged)
    (hOut : ArrSet h (as.filter (· ∉ sub)) vs =
      ArrSet h' (as.filter (· ∉ sub)) vsMerged) :
    (ArrSet h' sub vs' ⋆ ArrSet h (as.filter (· ∉ sub)) vs) =
      ArrSet h' as vsMerged := by
  rw [hIn, hOut, ArrSet.merge sub hsub hnd_as hnd_sub]

public theorem arrSet_merge_ofFn {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hc : h.CfgEq h')
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup) :
    let vsMerged := ArrVals.ofFn fun a => if a ∈ sub then vs' a else vs a
    (ArrSet h' sub vs' ⋆ ArrSet h (as.filter (· ∉ sub)) vs) = ArrSet h' as vsMerged := by
  intro vsMerged
  have hIn : ArrSet h' sub vs' = ArrSet h' sub vsMerged :=
    ArrSet.congr_vals fun a ha => by simp [vsMerged, ha]
  have hOut : ArrSet h (as.filter (· ∉ sub)) vs =
      ArrSet h' (as.filter (· ∉ sub)) vsMerged := by
    rw [ArrSet.congr_hdr hc]
    exact ArrSet.congr_vals fun a ha => by
      have hnin : a ∉ sub := by
        simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp ha).2
      simp [vsMerged, hnin]
  exact arrSet_merge_congr_both hsub hnd_as hnd_sub hIn hOut

public theorem arrSet_extract_congr {h : FullHdr} {as : List ArrayFieldTag}
    {vs : ArrVals} {a : ArrayFieldTag} {atom : Mem 64 → Prop}
    (ha : a ∈ as) (hnd : as.Nodup) (hat : arrAtom h a vs = atom) :
    ArrSet h as vs = (atom ⋆ ArrSet h (as.filter (· ≠ a)) vs) := by
  rw [ArrSet.extract_filter ha hnd, hat]

public theorem arrSet_insert_filter_congr {h h' : FullHdr} {as : List ArrayFieldTag}
    {vs vs' : ArrVals} {a : ArrayFieldTag} {atom : Mem 64 → Prop}
    (ha : a ∈ as) (hnd : as.Nodup) (hat : atom = arrAtom h' a vs')
    (hRem : ArrSet h (as.filter (· ≠ a)) vs = ArrSet h' (as.filter (· ≠ a)) vs') :
    (atom ⋆ ArrSet h (as.filter (· ≠ a)) vs) = ArrSet h' as vs' := by
  rw [hat, hRem, ← ArrSet.extract_filter ha hnd]

public theorem arrSet_perm_eq {h : FullHdr} {as bs : List ArrayFieldTag} {vs : ArrVals}
    (hsub : bs ⊆ as) (hnd_as : as.Nodup) (hnd_bs : bs.Nodup)
    (hrem : as.filter (· ∉ bs) = []) :
    ArrSet h as vs = ArrSet h bs vs :=
  arrSet_carve_empty_rem hsub hnd_as hnd_bs hrem rfl

public theorem arrSet_carve_perm {h : FullHdr} {as sub rem : List ArrayFieldTag} {vs : ArrVals}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hrem : as.filter (· ∉ sub) = rem) :
    ArrSet h as vs = (ArrSet h sub vs ⋆ ArrSet h rem vs) := by
  rw [ArrSet.carve sub hsub hnd_as hnd_sub, hrem]

public theorem sep_iff_of_eq {w : Nat} {P Q : Mem w → Prop} {m : Mem w} (h : P = Q) :
    P m ↔ Q m :=
  Iff.of_eq (congrFun h m)

public theorem sep_mp_of_eq {w : Nat} {P Q : Mem w → Prop} {m : Mem w} (h : P = Q)
    (hp : P m) : Q m :=
  Eq.mp (congrFun h m) hp

end LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

namespace LeanQbe.T.Examples.Kissat.Spec

open LeanQbe.T

/-- Per-tag spatial predicate for `ArrSet.lens`, reducing directly to `array` / `array64`
on concrete `ArrayFieldTag` constructors. -/
@[expose] public def ArrSet.pred (h : FullHdr) :
    (a : ArrayFieldTag) → List (Val a.elemTy) → Mem 64 → Prop
  | .values, xs => array (t := i8) h.values xs
  | .lit_mark, xs => array (t := i8) h.lit_mark xs
  | .mark, xs => array (t := i8) h.mark xs
  | .flags, xs => array (t := i32) h.flags xs
  | .level, xs => array (t := i32) h.level xs
  | .reason, xs => array (t := i32) h.reason xs
  | .trail, xs => array (t := i32) h.trail xs
  | .trail_pos, xs => array (t := i32) h.trail_pos xs
  | .tmp_lits, xs => array (t := i32) h.tmp_lits xs
  | .min_clr, xs => array (t := i32) h.min_clr xs
  | .frame_trail, xs => array (t := i32) h.frame_trail xs
  | .frame_dec, xs => array (t := i32) h.frame_dec xs
  | .watch_vec, xs => array (t := i32) h.watch_vec xs
  | .repr, xs => array (t := i32) h.repr xs
  | .min_stk, xs => array (t := i32) h.min_stk xs
  | .arena, xs => array (t := i32) h.arena xs
  | .watch_stk, xs => array (t := i32) h.watch_stk xs
  | .walk_vals, xs => array (t := i8) h.walk_vals xs
  | .phases, xs => array (t := i8) h.phases xs
  | .phases_target, xs => array (t := i8) h.phases_target xs
  | .phases_best, xs => array (t := i8) h.phases_best xs
  | .walk_best, xs => array (t := i8) h.walk_best xs
  | .heap, xs => array (t := i32) h.heap xs
  | .pos, xs => array (t := i32) h.pos xs
  | .shrink_stk, xs => array (t := i32) h.shrink_stk xs
  | .q_prev, xs => array (t := i32) h.q_prev xs
  | .q_next, xs => array (t := i32) h.q_next xs
  | .q_stamp, xs => array (t := i32) h.q_stamp xs
  | .wsort, xs => array (t := i32) h.wsort xs
  | .work_stk1, xs => array (t := i32) h.work_stk1 xs
  | .work_stk2, xs => array (t := i32) h.work_stk2 xs
  | .tarjan_mark, xs => array (t := i32) h.tarjan_mark xs
  | .tarjan_reach, xs => array (t := i32) h.tarjan_reach xs
  | .score, xs => array64 h.score xs
  | .sim_sig, xs => array64 h.sim_sig xs
  | .glue_used, xs => array (t := i32) h.glue_used xs
  | .last_learned, xs => array (t := i32) h.last_learned xs
  | .delayed, xs => array (t := i32) h.delayed xs
  | .red_refs, xs => array (t := i32) h.red_refs xs
  | .extend_stk, xs => array (t := i32) h.extend_stk xs
  | .scratch_buf, xs => array (t := i32) h.scratch_buf xs

public theorem ArrSet.pred_get_eq_arrAtom (h : FullHdr) (a : ArrayFieldTag) (vs : ArrVals) :
    ArrSet.pred h a (vs.get a) = arrAtom h a vs := by
  cases a <;> rfl

public theorem ArrSet.pred_congr_hdr {h h' : FullHdr} (hc : h.CfgEq h') :
    ArrSet.pred h' = ArrSet.pred h := by
  funext a xs
  have hp := ArrayFieldTag.ptr_congr_hdr hc a
  cases a <;> dsimp only [ArrSet.pred, ArrayFieldTag.ptr] at hp ⊢ <;> rw [hp]

public theorem ArrSet.sepL_pred_eq (sepL' : List (Mem 64 → Prop) → Mem 64 → Prop)
    (hnil : sepL' [] = Std.ExtHashMap.emp)
    (hcons : ∀ p ps, sepL' (p :: ps) = Std.ExtHashMap.sep p (sepL' ps))
    (h : FullHdr) (as : List ArrayFieldTag) (vs : ArrVals) :
    ArrSet h as vs = sepL' (as.map fun a => ArrSet.pred h a (vs.get a)) := by
  unfold ArrSet
  induction as with
  | nil => simp only [List.map_nil, ArrSet.sepL, hnil]
  | cons a tl ih =>
    simp only [List.map_cons, ArrSet.sepL, hcons, ArrSet.pred_get_eq_arrAtom, ih]

end LeanQbe.T.Examples.Kissat.Spec
