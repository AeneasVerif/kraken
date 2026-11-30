/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.Base
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared `kissat_compact` Call Wrapper over `SearchPrepMem`
(`Proofs.Search.CompactCall`)

Adapts `Spec.Compact.compactSpec` (`27` arrays) to `SearchPrepMem` (`39` arrays) for
`kissat_simplify` and `kissat_preprocess` (`set_option framecalc.check true`, zero `Proof.*`
imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Search

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Search

private theorem compactArrs_subset_preprocessArrs : compactArrs ⊆ preprocessArrs := by decide

/-- Discharges a `kissat_compact(hp)` call site against `compactSpec`, carving and merging
`compactArrs` within `SearchPrepMem`. -/
public theorem call_compact_prep {Γ : Env}
    (hCompact : Γ.Has "kissat_compact" compactSpec)
    {hp : BitVec 64} {F0 : CNF Nat} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
    (hsp : SearchSparseInv F0 h vs)
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m)
    {rs : List Ty} {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hk : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
      M6Geom hp ext' → CompactCfgCompat h h' → SearchHdrBounds h' →
      ArrLensOk h' preprocessArrs vs' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
      (SearchPrepMem hp h' ext' vs' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "kissat_compact" (Arg.var hp, ()) k) m := by
  obtain ⟨F_cur, hw⟩ := hsp
  unfold SearchPrepMem at hm
  rw [ArrSet.carve compactArrs compactArrs_subset_preprocessArrs preprocessArrs_nodup
    compactArrs_nodup] at hm
  have hm_carved : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h compactArrs vs ⋆
      (ArrSet h (preprocessArrs.filter (· ∉ compactArrs)) vs ⋆ R)) m := by
    simpa only [sep_assoc] using hm
  c0_hcall hCompact
  refine ⟨h, F0, ext, vs, ArrSet h (preprocessArrs.filter (· ∉ compactArrs)) vs ⋆ R,
    hm6, hb.toCompactHdrBounds hw.extend_len_le,
    arrLensOk_subset compactArrs_subset_preprocessArrs hl, ⟨F_cur, hw.witness⟩, hw.arena_nodup,
    hw.last_learned, hw.dense_zero, hm_carved, ?_⟩
  intro r h' ext' vs' m' hm6' _ hfrm hcb hl' hw' hnd' hll' hdm' _ hr _ hfl' h20 h1 hm'
  let vs'' : ArrVals := ArrVals.ofFn fun a => if a ∈ compactArrs then vs' a else vs a
  have hcomp : CompactCfgCompat h h' := hfrm.compat
  have heq_sub : ∀ a ∈ compactArrs, vs'' a = vs' a := fun _ ha => arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ compactArrs, vs'' a = vs a := fun _ ha => arrVals_merge_eq_right ha
  have hset_in : ArrSet h' compactArrs vs' = ArrSet h' compactArrs vs'' :=
    ArrSet.congr_vals fun a ha => (heq_sub a ha).symm
  have hset_rest : ArrSet h (preprocessArrs.filter (· ∉ compactArrs)) vs =
      ArrSet h' (preprocessArrs.filter (· ∉ compactArrs)) vs'' := by
    rw [hcomp.arrSet_congr]
    exact ArrSet.congr_vals fun a ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact (heq_out a ha.2).symm
  have hm_prep : (SearchPrepMem hp h' ext' vs'' ⋆ R) m' := by
    unfold SearchPrepMem
    rw [← ArrSet.merge compactArrs compactArrs_subset_preprocessArrs preprocessArrs_nodup
      compactArrs_nodup]
    rw [← hset_in, ← hset_rest]
    simpa only [sep_assoc] using hm'
  have hl'' : ArrLensOk h' preprocessArrs vs'' :=
    arrLensOk_compat_merge hcomp (fun a ha => by rw [heq_sub a ha]; exact hl' a ha) hl heq_out
  have hb' : SearchHdrBounds h' := searchHdrBounds_of_compact hb hfrm hcb
  refine hk r h' ext' vs'' m' hm6' hcomp hb' hl'' hr hfl' h20 (fun eq1 => ?_) hm_prep
  have hl0' := h1 eq1
  obtain ⟨Fc, hwc⟩ := hw'
  have har_eq : vs''.arena = vs'.arena := heq_sub .arena (by decide)
  have hll_eq : vs''.last_learned = vs'.last_learned := heq_sub .last_learned (by decide)
  have hsp'' : SearchSparseInv F0 h' vs'' :=
    searchSparseInv_of_compact hcomp hw.marks_clear heq_out hcb
      ⟨Fc, coreWitnessInv_congr_compact heq_sub hwc⟩
      (har_eq ▸ hnd') (har_eq ▸ hll_eq ▸ hll') hdm' hl0'
  exact ⟨hsp'', hl0'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Search