/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.Base
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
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
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Search

private theorem compactArrs_subset_preprocessArrs : compactArrs ⊆ preprocessArrs := by decide

/-- Refines `prepCompactSpecWith F` into `Spec.Compact.compactSpec` for any `CompactCfgFrame F`. -/
public theorem prepCompactSpecWith_of_spec
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F) :
    (prepCompactSpecWith F).Le compactSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  obtain ⟨F_cur, hw⟩ := hsp
  unfold SearchPrepMem at hm
  rw [ArrSet.carve compactArrs compactArrs_subset_preprocessArrs preprocessArrs_nodup
    compactArrs_nodup] at hm
  have hm_carved : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h compactArrs vs ⋆
      swpSchedRegion h ⋆
      (ArrSet h (preprocessArrs.filter (· ∉ compactArrs)) vs ⋆ F hp h ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  refine ⟨h, F0, ext, vs, ArrSet h (preprocessArrs.filter (· ∉ compactArrs)) vs ⋆ F hp h ⋆ R,
    hm6, hb.toCompactHdrBounds hw.extend_len_le,
    arrLensOk_subset compactArrs_subset_preprocessArrs hl, ⟨F_cur, hw.witness⟩, hw.watch_ok,
    hw.arena_nodup, hw.last_learned, hw.first_red_ok, hw.frame_dec_ok, hw.dense_zero, hm_carved, ?_⟩
  intro r h' ext' vs' m' hm6' _ hfrm hcb hl' hw' hwat' hnd' hll' hfrok' hfd' hdm' hcl' hr _ hfl'
    h20 hgu hm'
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
  have hm_prep : (SearchPrepMem hp h' ext' vs'' ⋆ F hp h' ⋆ R) m' := by
    have hm1 : (SearchPrepMem hp h' ext' vs'' ⋆ (F hp h ⋆ R)) m' := by
      unfold SearchPrepMem
      rw [← ArrSet.merge compactArrs compactArrs_subset_preprocessArrs preprocessArrs_nodup
        compactArrs_nodup, ← hset_in, ← hset_rest]
      exact sep_cast hm' (by ac_rfl)
    exact sep_cast (sep_mono_r (P := SearchPrepMem hp h' ext' vs'') (Q := F hp h ⋆ R)
      (Q' := F hp h' ⋆ R) (fun _ hx => sep_mono (fun _ hy => hF hp h h' hcomp _ hy) hx) hm1)
      (by ac_rfl)
  have hl'' : ArrLensOk h' preprocessArrs vs'' :=
    arrLensOk_compat_merge hcomp (fun a ha => by rw [heq_sub a ha]; exact hl' a ha) hl heq_out
  have hb' : SearchHdrBounds h' := searchHdrBounds_of_compact hb hfrm hcb
  refine hQ r h' ext' vs'' m' hm6' hcomp hb' hl'' hr hfl' h20 (fun _ => ?_) hm_prep
  obtain ⟨Fc, hwc⟩ := hw'
  have har_eq : vs''.arena = vs'.arena := heq_sub .arena (by decide)
  have hwv_eq : vs''.watch_vec = vs'.watch_vec := heq_sub .watch_vec (by decide)
  have hws_eq : vs''.watch_stk = vs'.watch_stk := heq_sub .watch_stk (by decide)
  have hll_eq : vs''.last_learned = vs'.last_learned := heq_sub .last_learned (by decide)
  have hfd_eq : vs''.frame_dec = vs'.frame_dec := heq_sub .frame_dec (by decide)
  have hgu_eq : vs''.glue_used = vs'.glue_used := heq_sub .glue_used (by decide)
  have hmk_eq : vs''.mark = vs.mark := heq_out .mark (by decide)
  have hlm_eq : vs''.lit_mark = vs.lit_mark := heq_out .lit_mark (by decide)
  have hmax : h'.max_vars = h.max_vars := hcomp.max_vars_eq
  have hwat'' : DenseWatchLargeOk h' vs'' :=
    Proofs.Dense.denseWatchLargeOk_congr hwat' rfl rfl rfl rfl har_eq hwv_eq hws_eq
  have hsp'' : SearchSparseInv F0 h' vs'' :=
    ⟨Fc,
      { witness := coreWitnessInv_congr_compact heq_sub hwc
        watch_ok := hwat''
        frame_dec_ok := hfd_eq ▸ hfd'
        marks_clear := ⟨fun v hv => by rw [hmk_eq]; exact hw.marks_clear.1 v (hmax ▸ hv),
          fun l hl => by rw [hlm_eq]; exact hw.marks_clear.2 l (hmax ▸ hl)⟩
        arena_nodup := har_eq ▸ hnd'
        last_learned := har_eq ▸ hll_eq ▸ hll'
        first_red_ok := har_eq ▸ hfrok'
        extend_len_le := hcb.extend_len_le
        dense_zero := hdm'
        swp_sched_len_le := hgu_eq ▸ hgu hw.swp_sched_len_le }⟩
  exact ⟨hsp'', hcl'⟩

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
      (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level.toNat ≤ h.cur_level.toNat) →
      (SearchPrepMem hp h' ext' vs' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "kissat_compact" (Arg.var hp, ()) k) m := by
  have hm0 : (SearchPrepMem hp h ext vs ⋆ empHdrFrame hp h ⋆ R) m := by
    unfold empHdrFrame
    rw [sep_assoc, sep_comm emp R, ← sep_assoc, sep_emp]
    exact hm
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  apply (hCompact.of_le (prepCompactSpecWith_of_spec empHdrFrame_ok))
  exact ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm0,
    fun r h' ext' vs' m' hm6' hcomp hb' hl' hr hfl h20 h1 hm' =>
      hk r h' ext' vs' m' hm6' hcomp hb' hl' hr hfl h20 h1 (by
        unfold empHdrFrame at hm'
        rw [sep_emp] at hm'
        exact hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Search
