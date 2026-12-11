/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.ArrSet

/-!
# Pure `ArrSet` Carving, Merge, & Lens-Predicate Lemmas (`Proofs.Lib.ArrSetAutoLemmas`)

Zero-`meta` kernel lemmas split out of `ArrSetAuto.lean` so downstream Kissat and Vibesat proofs
import the congruence/carving/merge bridge theorems and `ArrSet.pred` without pulling in `meta`
tactic IR.
-/

set_option autoImplicit false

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
