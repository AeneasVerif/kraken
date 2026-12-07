/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.BoundaryHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_extend
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_check_model
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Examples.Kissat.Proofs.Search.SeededStages
public import LeanQbe.T.Examples.Kissat.Proofs.Search.SolveBytesHelpers
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.ModelSound
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.ControlComb

/-!
# Relocation-Aware Post-Init WP Adapter (`Kissat.DetReloc.DetSeededWP`)

Threads `AllDataArrsInRData ρ₁ h` cleanly through the post-`kissat_init_workspace` pipeline of
`kissat_solve_bytes_seeded` into `detExtendSpec ρ₁` (`AllDataArrsInRData ρ₁ h`) and
`detCheckModelSpec ρ₁` (`InRData ρ₁ vals_ptr valsBytes.length`). Zero `Kissat.Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.DetReloc

open Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0HeadStep LeanQbe.T.C0Step
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Proofs.Search

/-! ## 1. `detExtendSpec` and `detCheckModelSpec` -/

@[expose] public def detExtendSpec (ρ₁ : Placement) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (fl ext : List (BitVec 32))
      (R : Mem 64 → Prop),
      AllDataArrsInRData ρ₁ h ∧
      ExtendStackOk h vals fl ext ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.flags fl ⋆ array (t := i32) h.extend_stk ext ⋆ R) m ∧
      ∀ (vals' : List (BitVec 8)) (m' : Mem 64),
        vals'.length = vals.length →
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals' ⋆
          array (t := i32) h.flags fl ⋆ array (t := i32) h.extend_stk ext ⋆ R) m' →
        Q () m'

public theorem detExtendSpec_le (ρ₁ : Placement) : (detExtendSpec ρ₁).Le extendSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vals, fl, ext, R, _, hok, hm, hQ⟩
  exact ⟨h, vals, fl, ext, R, hok, hm, hQ⟩

@[expose] public def detCheckModelSpec (ρ₁ : Placement) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cend, d_ptr, vals_ptr, mv_max_v, ()) m Q _ =>
    ∃ (d : KissatDimacs) (cnfBytes valsBytes : List UInt8) (R : Mem 64 → Prop),
      InRData ρ₁ vals_ptr valsBytes.length ∧
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      2 * mv_max_v.toNat ≤ valsBytes.length ∧
      valsBytes.length ≤ 2 ^ 64 ∧
      (bytes cnf_ptr cnfBytes ⋆ Eq (d.At d_ptr) ⋆ bytes vals_ptr valsBytes ⋆ R) m ∧
      ∀ (r : BitVec 64) (d' : KissatDimacs) (m' : Mem 64),
        r = (if runKissatCheckModel cnfBytes valsBytes mv_max_v.toNat then 1#64 else 0#64) →
        (bytes cnf_ptr cnfBytes ⋆ Eq (d'.At d_ptr) ⋆ bytes vals_ptr valsBytes ⋆ R) m' →
        Q (r, ()) m'

public theorem detCheckModelSpec_le (ρ₁ : Placement) :
    (detCheckModelSpec ρ₁).Le kissatCheckModelSpec := by
  rintro ⟨cp, ce, dp, vp, mv, ⟨⟩⟩ m Q X ⟨d, cbs, vbs, R, _, h1, h2, h3, h4, hm, hQ⟩
  exact ⟨d, cbs, vbs, R, h1, h2, h3, h4, hm, hQ⟩

/-! ## 2. Private Stage Adapters (Mirroring `SeededStages` & `SolveBytesHelpers`) -/

private theorem preprocessArrs_subset_all : preprocessArrs ⊆ ArrayFieldTag.all := by decide
private theorem searchArrs_subset_all : searchArrs ⊆ ArrayFieldTag.all := by decide

private theorem det_fullHdr_load_mv {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (h.At hp) ⋆ R) m) : loadVal m i64 hp = some h.d.mv := by
  have htake : h.toBytes.take 32 = h.d.toBytes := FullHdr.slice_d h
  have hlen : h.toBytes.length = 1152 := FullHdr.toBytes_length h
  have hsep := Mem.At_append_sep (h.toBytes.take 32) (h.toBytes.drop 32) hp (by simp [hlen])
  rw [List.take_append_drop, htake, KissatDimacs.toBytes_length] at hsep
  have hm_d : (Eq (h.d.At hp) ⋆ (bytes (hp + 32#64) (h.toBytes.drop 32) ⋆ R)) m :=
    sep_cast (sep_mono (fun _ ht => (congrFun hsep _).mp ht) hm) (by ac_rfl)
  have hcell : ∃ F : Mem 64 → Prop, (cell64 hp h.d.mv ⋆ F) m := by
    framecalc using hm_d
  obtain ⟨_, hF⟩ := hcell
  exact loadVal_cell64 hF

private theorem det_searchSparseInv_congr_prep {F0 : CNF Nat} {h : FullHdr} {vs vs' : ArrVals}
    (heq : ∀ a ∈ preprocessArrs, vs' a = vs a) (hsp : SearchSparseInv F0 h vs) :
    SearchSparseInv F0 h vs' := by
  obtain ⟨F_cur, hw⟩ := hsp
  have hc : ∀ a ∈ compactArrs, vs' a = vs a := fun a ha =>
    heq a (compactArrs_subset_preprocessArrs ha)
  have hfd : vs'.frame_dec = vs.frame_dec := heq .frame_dec (by decide)
  have hmk : vs'.mark = vs.mark := heq .mark (by decide)
  have hlm : vs'.lit_mark = vs.lit_mark := heq .lit_mark (by decide)
  have har : vs'.arena = vs.arena := heq .arena (by decide)
  have hll : vs'.last_learned = vs.last_learned := heq .last_learned (by decide)
  have hgu : vs'.glue_used = vs.glue_used := heq .glue_used (by decide)
  exact ⟨F_cur,
    { witness := coreWitnessInv_congr_compact hc hw.witness
      watch_ok := Proofs.Dense.denseWatchLargeOk_congr hw.watch_ok rfl rfl rfl rfl har
        (heq .watch_vec (by decide)) (heq .watch_stk (by decide))
      frame_dec_ok := hfd ▸ hw.frame_dec_ok
      marks_clear := ⟨hmk ▸ hw.marks_clear.1, hlm ▸ hw.marks_clear.2⟩
      arena_nodup := har ▸ hw.arena_nodup
      last_learned := har ▸ hll ▸ hw.last_learned
      extend_len_le := hw.extend_len_le
      dense_zero := hw.dense_zero
      swp_sched_len_le := hgu ▸ hw.swp_sched_len_le }⟩

private theorem det_seeded_merge_prep {hp : BitVec 64} {h' : FullHdr} {ext' : List (BitVec 64)}
    {vs_ex vs' : ArrVals} {Pre R : Mem 64 → Prop} {m' : Mem 64}
    (hl_ex : ArrLensOk h' (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex)
    (hl' : ArrLensOk h' preprocessArrs vs')
    (hm : (Pre ⋆ SearchPrepMem hp h' ext' vs' ⋆
      (ArrSet h' (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ R)) m') :
    let vs'' := ArrVals.ofFn fun a => if a ∈ preprocessArrs then vs' a else vs_ex a
    (∀ a ∈ preprocessArrs, vs'' a = vs' a) ∧
    ArrLensOk h' ArrayFieldTag.all vs'' ∧
    (Pre ⋆ Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
      ArrSet h' ArrayFieldTag.all vs'' ⋆ swpSchedRegion h' ⋆ R) m' := by
  intro vs''
  have heq_in : ∀ a ∈ preprocessArrs, vs'' a = vs' a := fun _ ha => arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ preprocessArrs, vs'' a = vs_ex a := fun _ ha => arrVals_merge_eq_right ha
  have hset_in : ArrSet h' preprocessArrs vs' = ArrSet h' preprocessArrs vs'' :=
    ArrSet.congr_vals fun a ha => (heq_in a ha).symm
  have hset_rest : ArrSet h' (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex =
      ArrSet h' (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs'' := by
    refine ArrSet.congr_vals fun a ha => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact (heq_out a ha.2).symm
  refine ⟨heq_in, ?_, ?_⟩
  · intro a _
    by_cases ha : a ∈ preprocessArrs
    · rw [heq_in a ha]; exact hl' a ha
    · rw [heq_out a ha]; exact hl_ex a (by
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨ArrayFieldTag.mem_all a, ha⟩)
  · unfold SearchPrepMem at hm
    rw [hset_in, hset_rest] at hm
    rw [ArrSet.carve preprocessArrs preprocessArrs_subset_all
      ArrayFieldTag.all_nodup preprocessArrs_nodup]
    framecalc using hm

private theorem det_seeded_call_preprocess {Γ : Env}
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop} (hOk : CompactOkFrame Ok)
    (Pad : Mem 64 → Prop)
    (hPrep : Γ.Has "kissat_preprocess"
      (preprocessSpecWith (extraArrFrame Ok preprocessArrs Pad)))
    {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {cnf : CNF Nat}
    {h0 h1 : FullHdr} {ext1 : List (BitVec 64)} {vs1 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hok1 : Ok hp h1 Pad)
    (hm61 : M6Geom hp ext1) (hcomp1 : CompactCfgCompat h0 h1) (hb1 : SearchHdrBounds h1)
    (hl1 : ArrLensOk h1 ArrayFieldTag.all vs1) (hsp1 : SearchSparseInv (shiftDownCnf cnf) h1 vs1)
    (hlvl1 : h1.cur_level = 0#64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
      ArrSet h1 ArrayFieldTag.all vs1 ⋆ swpSchedRegion h0 ⋆ (Pad ⋆ R)) m)
    {rs : List Ty} {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hk : ∀ (r : BitVec 64) (h2 : FullHdr) (ext2 : List (BitVec 64)) (vs2 : ArrVals)
        (m2 : Mem 64),
      Ok hp h2 Pad → M6Geom hp ext2 → CompactCfgCompat h0 h2 → SearchHdrBounds h2 →
      ArrLensOk h2 ArrayFieldTag.all vs2 →
      (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
      (r = 20#64 → (shiftDownCnf cnf).Unsat) →
      (r = 1#64 → SearchSparseInv (shiftDownCnf cnf) h2 vs2 ∧ h2.cur_level = 0#64) →
      (r = 10#64 → h2.extend_len.toNat ≤ h2.extend_cap.toNat) →
      (bytes cnf_ptr cnfBytes ⋆ Eq (h2.At hp) ⋆ array64 (hp - 2304#64) ext2 ⋆
        ArrSet h2 ArrayFieldTag.all vs2 ⋆ swpSchedRegion h0 ⋆ (Pad ⋆ R)) m2 →
      wp Γ Q X (k (r, ())) m2) :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "kissat_preprocess" (Arg.var hp, ()) k) m := by
  rw [ArrSet.carve preprocessArrs preprocessArrs_subset_all
    ArrayFieldTag.all_nodup preprocessArrs_nodup] at hm
  have hm_prep : (SearchPrepMem hp h1 ext1 vs1 ⋆
      extraArrFrame Ok preprocessArrs Pad hp h1 ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m := by
    refine sep_cast (sep_mono_r (P := SearchPrepMem hp h1 ext1 vs1)
      (Q := (ArrSet h1 (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs1 ⋆ Pad) ⋆
        (bytes cnf_ptr cnfBytes ⋆ R))
      (Q' := extraArrFrame Ok preprocessArrs Pad hp h1 ⋆ (bytes cnf_ptr cnfBytes ⋆ R))
      (fun _ hx => sep_mono (fun _ hy => ⟨hok1, vs1,
        fun a ha => hl1 a (List.mem_filter.mp ha).1, hy⟩) hx) ?_) (by ac_rfl)
    unfold SearchPrepMem
    rw [hcomp1.swpSchedRegion_eq]
    exact sep_cast hm (by ac_rfl)
  c0_hcall hPrep
  refine ⟨shiftDownCnf cnf, h1, ext1, vs1, bytes cnf_ptr cnfBytes ⋆ R,
    hm61, hb1, arrLensOk_subset preprocessArrs_subset_all hl1, hsp1, hlvl1, hm_prep, ?_⟩
  intro r h2 ext2 vs2 m2 hm62 hcomp2 hb2 hl2 hr _ h20 h1p h10 hm2
  have hok2 : Ok hp h2 Pad := hOk hp h1 h2 Pad hcomp2 hok1
  rw [sep_iff] at hm2
  rcases hm2 with ⟨m_ab, m_r, hu_o, hd_o, hm_ab, h_r⟩
  rw [sep_iff] at hm_ab
  rcases hm_ab with ⟨m_p, m_ex, hu_i, hd_i, hm_p, ⟨_, vs_ex, hl_ex, hm_ex⟩⟩
  have hm2_raw : (SearchPrepMem hp h2 ext2 vs2 ⋆
      (ArrSet h2 (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ Pad) ⋆
      (bytes cnf_ptr cnfBytes ⋆ R)) m2 :=
    sep_iff.mpr ⟨m_ab, m_r, hu_o, hd_o, sep_iff.mpr ⟨m_p, m_ex, hu_i, hd_i, hm_p, hm_ex⟩, h_r⟩
  have hm2' : (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h2 ext2 vs2 ⋆
      (ArrSet h2 (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ (Pad ⋆ R))) m2 :=
    sep_cast hm2_raw (by ac_rfl)
  obtain ⟨heq_in, hl2', hm2''⟩ := det_seeded_merge_prep hl_ex hl2 hm2'
  rw [(hcomp1.trans hcomp2).swpSchedRegion_eq] at hm2''
  refine hk r h2 ext2 _ m2 hok2 hm62 (hcomp1.trans hcomp2) hb2 hl2' hr h20
    (fun eq1 => ⟨det_searchSparseInv_congr_prep heq_in (h1p eq1).1, (h1p eq1).2⟩)
    h10 hm2''

private theorem det_seeded_call_search {Γ : Env}
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop} (_hOk : CompactOkFrame Ok)
    (Pad : Mem 64 → Prop)
    (hSearch : Γ.Has "kissat_search" (searchSpecWith (extraArrFrame Ok searchArrs Pad)))
    {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {cnf : CNF Nat}
    {h0 h2 : FullHdr} {ext2 : List (BitVec 64)} {vs2 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hok2 : Ok hp h2 Pad)
    (hm62 : M6Geom hp ext2) (hcomp2 : CompactCfgCompat h0 h2) (hb2 : SearchHdrBounds h2)
    (hl2 : ArrLensOk h2 ArrayFieldTag.all vs2) (hsp2 : SearchSparseInv (shiftDownCnf cnf) h2 vs2)
    (hlvl2 : h2.cur_level = 0#64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ Eq (h2.At hp) ⋆ array64 (hp - 2304#64) ext2 ⋆
      ArrSet h2 ArrayFieldTag.all vs2 ⋆ swpSchedRegion h0 ⋆ (Pad ⋆ R)) m)
    {rs : List Ty} {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hk : ∀ (r : BitVec 64) (h3 : FullHdr) (ext3 : List (BitVec 64)) (vs3 : ArrVals)
        (m3 : Mem 64),
      M6Geom hp ext3 → CompactCfgCompat h0 h3 → SearchHdrBounds h3 →
      ArrLensOk h3 ArrayFieldTag.all vs3 →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (r = 20#64 → (shiftDownCnf cnf).Unsat) →
      (r = 10#64 → h3.extend_len.toNat ≤ h3.extend_cap.toNat) →
      (bytes cnf_ptr cnfBytes ⋆ Eq (h3.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆
        ArrSet h3 ArrayFieldTag.all vs3 ⋆ swpSchedRegion h0 ⋆ (Pad ⋆ R)) m3 →
      wp Γ Q X (k (r, ())) m3) :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "kissat_search" (Arg.var hp, ()) k) m := by
  rw [ArrSet.carve searchArrs searchArrs_subset_all
    ArrayFieldTag.all_nodup searchArrs_nodup] at hm
  have hm_s : (SearchMem hp h2 ext2 vs2 ⋆
      extraArrFrame Ok searchArrs Pad hp h2 ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m := by
    refine sep_cast (sep_mono_r (P := SearchMem hp h2 ext2 vs2)
      (Q := (ArrSet h2 (ArrayFieldTag.all.filter (· ∉ searchArrs)) vs2 ⋆ Pad) ⋆
        (bytes cnf_ptr cnfBytes ⋆ R))
      (Q' := extraArrFrame Ok searchArrs Pad hp h2 ⋆ (bytes cnf_ptr cnfBytes ⋆ R))
      (fun _ hx => sep_mono (fun _ hy => ⟨hok2, vs2,
        fun a ha => hl2 a (List.mem_filter.mp ha).1, hy⟩) hx) ?_) (by ac_rfl)
    unfold SearchMem
    rw [hcomp2.swpSchedRegion_eq]
    exact sep_cast hm (by ac_rfl)
  c0_hcall hSearch
  refine ⟨shiftDownCnf cnf, h2, ext2, vs2, bytes cnf_ptr cnfBytes ⋆ R,
    hm62, hb2, arrLensOk_subset searchArrs_subset_all hl2, hsp2, hlvl2, hm_s, ?_⟩
  intro r h3 ext3 vs3 m3 hm63 hcomp3 hb3 hl3 hr h20 h10 hm3
  rw [sep_iff] at hm3
  rcases hm3 with ⟨m_ab, m_r, hu_o, hd_o, hm_ab, h_r⟩
  rw [sep_iff] at hm_ab
  rcases hm_ab with ⟨m_s, m_ex, hu_i, hd_i, hm_s, ⟨_, vs_ex, hl_ex, hm_ex⟩⟩
  have hm3_raw : (SearchMem hp h3 ext3 vs3 ⋆
      (ArrSet h3 (ArrayFieldTag.all.filter (· ∉ searchArrs)) vs_ex ⋆ Pad) ⋆
      (bytes cnf_ptr cnfBytes ⋆ R)) m3 :=
    sep_iff.mpr ⟨m_ab, m_r, hu_o, hd_o, sep_iff.mpr ⟨m_s, m_ex, hu_i, hd_i, hm_s, hm_ex⟩, h_r⟩
  let vs3' := ArrVals.ofFn fun a => if a ∈ searchArrs then vs3 a else vs_ex a
  have heq_in : ∀ a ∈ searchArrs, vs3' a = vs3 a := fun _ ha => arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ searchArrs, vs3' a = vs_ex a := fun _ ha => arrVals_merge_eq_right ha
  have hset_in : ArrSet h3 searchArrs vs3 = ArrSet h3 searchArrs vs3' :=
    ArrSet.congr_vals fun a ha => (heq_in a ha).symm
  have hset_rest : ArrSet h3 (ArrayFieldTag.all.filter (· ∉ searchArrs)) vs_ex =
      ArrSet h3 (ArrayFieldTag.all.filter (· ∉ searchArrs)) vs3' := by
    refine ArrSet.congr_vals fun a ha => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact (heq_out a ha.2).symm
  have hl3' : ArrLensOk h3 ArrayFieldTag.all vs3' := by
    intro a _
    by_cases ha : a ∈ searchArrs
    · rw [heq_in a ha]; exact hl3 a ha
    · rw [heq_out a ha]; exact hl_ex a (by
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨ArrayFieldTag.mem_all a, ha⟩)
  have hm3' : (bytes cnf_ptr cnfBytes ⋆ Eq (h3.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆
      ArrSet h3 ArrayFieldTag.all vs3' ⋆ swpSchedRegion h0 ⋆ (Pad ⋆ R)) m3 := by
    unfold SearchMem at hm3_raw
    rw [hset_in, hset_rest, (hcomp2.trans hcomp3).swpSchedRegion_eq] at hm3_raw
    rw [ArrSet.carve searchArrs searchArrs_subset_all
      ArrayFieldTag.all_nodup searchArrs_nodup]
    exact sep_cast hm3_raw (by ac_rfl)
  exact hk r h3 ext3 vs3' m3 hm63 (hcomp2.trans hcomp3) hb3 hl3' hr h20 h10 hm3'

private def detL30Inv (cnf_ptr work_ptr : BitVec 64) (cnfBytes : List UInt8)
    (h0 : FullHdr) (cnf : CNF Nat) (Pad R : Mem 64 → Prop)
    (r : BitVec 64) (m : Mem 64) : Prop :=
  let hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes
  ∃ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals),
    M6Geom hp ext' ∧ CompactCfgCompat h0 h' ∧ SearchHdrBounds h' ∧
    ArrLensOk h' ArrayFieldTag.all vs' ∧
    (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
    (r = 20#64 → (shiftDownCnf cnf).Unsat) ∧
    (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) ∧
    (bytes cnf_ptr cnfBytes ⋆ Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
      ArrSet h' ArrayFieldTag.all vs' ⋆ swpSchedRegion h0 ⋆
      (Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R)) m

private theorem solve_bytes_l30_det_wp {Γ : Env} {ρ₁ : Placement}
    (hExtend : Γ.Has "kissat_extend" (detExtendSpec ρ₁))
    (hCheck : Γ.Has "kissat_check_model" (detCheckModelSpec ρ₁))
    {cnf_ptr work_ptr : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {Pad R : Mem 64 → Prop} {h0 h1 : FullHdr} {ext1 : List (BitVec 64)} {vs1 : ArrVals}
    {cnf : CNF Nat} {seed r : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hAll0 : AllDataArrsInRData ρ₁ h0)
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (_hw_fit64 : work_ptr.toNat + wlen < 2 ^ 64)
    (hfit_w : alignPad work_ptr ≤ wlen) (hwlen : wlen ≤ 2 ^ 64)
    (hmd0 : h0.min_depth.toNat ≤ 1000) (hb0 : SearchHdrBounds h0)
    (hparse : Ref.parseDimacs cnfBytes = some cnf)
    (hm61 : M6Geom
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes) ext1)
    (hc1 : CompactCfgCompat h0 h1) (hb1 : SearchHdrBounds h1)
    (hl1 : ArrLensOk h1 ArrayFieldTag.all vs1) (hr : r = 0#64 ∨ r = 10#64 ∨ r = 20#64)
    (h20 : r = 20#64 → (Ref.shiftDownCnf cnf).Unsat)
    (h10 : r = 10#64 → h1.extend_len.toNat ≤ h1.extend_cap.toNat)
    (hreg : ∀ m_body,
      (region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
        1152 ⋆
       region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
         2304#64) 2304 ⋆ ArrRegionSet h0 ArrayFieldTag.all ⋆ Pad) m_body →
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) (wlen - alignPad work_ptr) m_body)
    (hm : (bytes cnf_ptr cnfBytes ⋆
      Eq (h1.At (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)) ⋆
      array64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
        2304#64) ext1 ⋆ ArrSet h1 ArrayFieldTag.all vs1 ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆ R) m)
    (hk : ∀ r' m', (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf', Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Unsat) →
      (seed >>> 63#64 = 0#64 → r' = 10#64 →
        (∃ cnf' α, Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Sat α) ∧
        (∃ vp : BitVec 64,
          loadVal m' i64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr + 2368)) = some vp ∧
          (ρ₁.base 2).toNat ≤ vp.toNat)) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' → Q (r', ()) m') :
    wp Γ Q X (solveBytesL30Expr cnf_ptr (cnf_ptr + BitVec.ofNat 64 cnfBytes.length)
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
      h0.d.mv seed r) m := by
  let hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes
  have hAll1 : AllDataArrsInRData ρ₁ h1 := hAll0.congr_compat hc1
  have hk_done : (∀ r' m', (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf', Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Unsat) →
      (seed >>> 63#64 = 0#64 → r' = 10#64 →
        (∃ cnf' α, Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Sat α) ∧
        (∃ vp : BitVec 64,
          loadVal m' i64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr + 2368)) = some vp ∧
          (ρ₁.base 2).toNat ≤ vp.toNat)) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' → Q (r', ()) m') ∧ True :=
    ⟨hk, trivial⟩
  clear hk
  dsimp only [solveBytesL30Expr]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have heq10 : r = 10#64 := by assumption
        have hmx1 := hb1.dense.max_vars_lt
        have hex1 := hb1.extend_cap_lt
        unfold dimacsBound at hmx1 hex1
        have hok_ext : ExtendStackOk h1 vs1.values vs1.flags vs1.extend_stk :=
          { vals_len := hl1 .values (ArrayFieldTag.mem_all _)
            fl_len := hl1 .flags (ArrayFieldTag.mem_all _)
            ext_len := hl1 .extend_stk (ArrayFieldTag.mem_all _)
            el_le := h10 heq10
            mv_bound := by omega
            ec_bound := by omega }
        rw [ArrSet.carve [.values, .flags, .extend_stk]
          (by decide : [.values, .flags, .extend_stk] ⊆ ArrayFieldTag.all)
          ArrayFieldTag.all_nodup
          (by decide : ([.values, .flags, .extend_stk] : List ArrayFieldTag).Nodup)] at hm
        have hm_ext : (Eq (h1.At hp) ⋆ array (t := i8) h1.values vs1.values ⋆
            array (t := i32) h1.flags vs1.flags ⋆ array (t := i32) h1.extend_stk vs1.extend_stk ⋆
            (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
              ArrSet h1 (ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk])) vs1 ⋆
              Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R)) m := by
          dsimp only [hp]
          rw [ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp] at hm
          simp only [arrAtom] at hm
          framecalc using hm
        c0_hcall hExtend
        refine ⟨h1, vs1.values, vs1.flags, vs1.extend_stk,
          bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
            ArrSet h1 (ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk])) vs1 ⋆
            Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R,
          hAll1, hok_ext, hm_ext, ?_⟩
        intro vals2 m2 hlen2 hm2
        let vs2 := vs1.set .values vals2
        have hl2 : ArrLensOk h1 ArrayFieldTag.all vs2 := by
          intro a ha
          cases a <;> first | exact hl1 _ ha | exact hlen2.trans (hl1 .values ha)
        have hrest_eq :
            ArrSet h1 (ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk])) vs1 =
            ArrSet h1 (ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk])) vs2 :=
          ArrSet.set_of_not_mem
            (as := ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk]))
            (a := .values) (by decide) vals2
        have hm2_all : (bytes cnf_ptr cnfBytes ⋆ Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
            ArrSet h1 ArrayFieldTag.all vs2 ⋆ Pad ⋆
            region work_ptr (alignPad work_ptr) ⋆ R) m2 := by
          rw [ArrSet.carve [.values, .flags, .extend_stk]
            (by decide : [.values, .flags, .extend_stk] ⊆ ArrayFieldTag.all)
            ArrayFieldTag.all_nodup
            (by decide : ([.values, .flags, .extend_stk] : List ArrayFieldTag).Nodup)]
          rw [← hrest_eq, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp]
          simp only [arrAtom]
          have hv : vs2.values = vals2 := rfl
          have hf : vs2.flags = vs1.flags := rfl
          have he : vs2.extend_stk = vs1.extend_stk := rfl
          rw [hv, hf, he]
          dsimp only [hp]
          framecalc using hm2
        clear hm2
        have hvl2 : vs2.values.length = expectedArrLen h1 .values :=
          hl2 .values (ArrayFieldTag.mem_all _)
        let h_mv := (h1.set_d_mv h0.d.mv).set_bva_cap (h1.max_vars - h0.d.mv)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hvals_raw_le : vs2.values.length ≤ 2 ^ 64 := by
                have hmx := hb1.dense.max_vars_lt
                unfold dimacsBound at hmx
                rw [hvl2]
                change 2 * h1.max_vars.toNat ≤ 2 ^ 64
                omega
              have hvals_ge : 2 * h0.d.mv.toNat ≤ (vs2.values.map UInt8.ofBitVec).length := by
                rw [List.length_map, hvl2]
                have hsum0 := hb0.bva_sum
                have hmx_eq : h1.max_vars.toNat = h0.max_vars.toNat :=
                  congrArg BitVec.toNat hc1.max_vars_eq
                change h0.d.mv.toNat + h0.bva_cap.toNat = h0.max_vars.toNat at hsum0
                change 2 * h0.d.mv.toNat ≤ 2 * h1.max_vars.toNat
                omega
              have hvals_le : (vs2.values.map UInt8.ofBitVec).length ≤ 2 ^ 64 := by
                rw [List.length_map]; exact hvals_raw_le
              have hvals_rdata : InRData ρ₁ h1.values (vs2.values.map UInt8.ofBitVec).length := by
                have hin := hAll1 .values
                dsimp only [DataArrInRData, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, Ty.bytes,
                  Ty.size] at hin
                rw [List.length_map, hvl2]
                simp only [show (8 + 7) / 8 = 1 from rfl, Nat.mul_one] at hin
                exact hin
              c0_hcall hCheck
              refine ⟨h_mv.d, cnfBytes, vs2.values.map UInt8.ofBitVec,
                region (hp + 32#64) 32 ⋆ cell64 (hp + 64#64) h1.values ⋆ region (hp + 72#64) 1080 ⋆
                  array64 (hp - 2304#64) ext1 ⋆
                  ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                  Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R,
                hvals_rdata, rfl, hfit_cnf, hvals_ge, hvals_le, ?_, ?_⟩
              · have hval_b : ∀ m_v, arrAtom h1 .values vs2 m_v →
                    bytes h1.values (vs2.values.map UInt8.ofBitVec) m_v :=
                  fun _ hv => array_i8_to_bytes hvals_raw_le hv
                have hhdr_split : ∀ m_h, Eq (h_mv.At hp) m_h →
                    (Eq (h_mv.d.At hp) ⋆ region (hp + 32#64) 32 ⋆ cell64 (hp + 64#64) h1.values ⋆
                      region (hp + 72#64) 1080) m_h :=
                  fun _ hh => fullHdr_At_to_d_values h_mv hp hh
                dsimp only [hp]
                rw [ArrSet.extract_filter (ArrayFieldTag.mem_all .values) ArrayFieldTag.all_nodup]
                  at *
                have hconv : ∀ m_x,
                    (Eq (h_mv.At hp) ⋆ (arrAtom h1 .values vs2 ⋆
                      (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
                        ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                        Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R))) m_x →
                    (bytes cnf_ptr cnfBytes ⋆ Eq (h_mv.d.At hp) ⋆
                      bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆
                      ((region (hp + 32#64) 32 ⋆ cell64 (hp + 64#64) h1.values ⋆
                        region (hp + 72#64) 1080) ⋆ array64 (hp - 2304#64) ext1 ⋆
                        ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                        Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R)) m_x := by
                  intro m_x hm_x
                  have hm' : ((Eq (h_mv.d.At hp) ⋆ region (hp + 32#64) 32 ⋆
                      cell64 (hp + 64#64) h1.values ⋆ region (hp + 72#64) 1080) ⋆
                      (bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆
                      (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
                        ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                        Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R))) m_x :=
                    sep_mono2 hhdr_split (fun _ hv => sep_mono hval_b hv) m_x hm_x
                  framecalc using hm'
                refine hconv _ ?_
                dsimp only [hp, h_mv]
                framecalc
              intro rchk d' m_chk hrchk hm_chk
              dsimp only [hp] at hm_chk
              have hval_load :
                  loadVal m_chk i64
                    (work_ptr + BitVec.ofNat 64 (alignPad work_ptr + 2368)) = some h1.values := by
                have hcell_chk : ∃ F : Mem 64 → Prop,
                    (cell64 (hp + 64#64) h1.values ⋆ F) m_chk := by
                  dsimp only [hp]; framecalc using hm_chk
                obtain ⟨_, hFc⟩ := hcell_chk
                have ha_eq : hp + 64#64 =
                    work_ptr + BitVec.ofNat 64 (alignPad work_ptr + 2368) := by
                  dsimp only [hp, fullM6ExtBytes]; bv_omega
                rw [← ha_eq]; exact loadVal_cell64 hFc
              have hm_chk_reg : (bytes cnf_ptr cnfBytes ⋆ Eq (d'.At hp) ⋆
                  region (hp + 32#64) 1120 ⋆
                  bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆
                  array64 (hp - 2304#64) ext1 ⋆
                  ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                  Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R) m_chk := by
                have hreg1120 : ∀ m_r,
                    (region (hp + 32#64) 32 ⋆ cell64 (hp + 64#64) h1.values ⋆
                      region (hp + 72#64) 1080) m_r →
                    region (hp + 32#64) 1120 m_r := by
                  intro m_r hr_m
                  have hc_reg : ∀ mc, cell64 (hp + 64#64) h1.values mc →
                      region (hp + 64#64) 8 mc := by
                    intro mc hmc
                    unfold cell64 at hmc
                    have hlen8 : (Int.toBytes 8 h1.values.toInt).length = 8 :=
                      Int.toBytes_length _ _
                    exact hlen8 ▸ bytes_to_region hmc
                  have hr12 : ∀ mr',
                      (region (hp + 32#64) 32 ⋆ cell64 (hp + 64#64) h1.values) mr' →
                      (region (hp + 32#64) 32 ⋆ region (hp + 64#64) 8) mr' :=
                    fun m' hm' =>
                      sep_mono2 (P1 := region (hp + 32#64) 32) (fun _ h => h) hc_reg m' hm'
                  have hr2' : ((region (hp + 32#64) 32 ⋆ region (hp + 64#64) 8) ⋆
                      region (hp + 72#64) 1080) m_r :=
                    sep_mono hr12 hr_m
                  have hmrg1 : (region (hp + 32#64) 32 ⋆ region (hp + 64#64) 8) =
                      region (hp + 32#64) 40 := by
                    have hsp := region_split (a := hp + 32#64) (n1 := 32) (n2 := 8) (by decide)
                    rw [show hp + 64#64 = (hp + 32#64) + 32#64 by bv_omega, ← hsp]
                  have hmrg2 : (region (hp + 32#64) 40 ⋆ region (hp + 72#64) 1080) =
                      region (hp + 32#64) 1120 := by
                    have hsp := region_split (a := hp + 32#64) (n1 := 40) (n2 := 1080) (by decide)
                    rw [show hp + 72#64 = (hp + 32#64) + 40#64 by bv_omega, ← hsp]
                  rw [hmrg1, hmrg2] at hr2'
                  exact hr2'
                have hm_chk' : ((region (hp + 32#64) 32 ⋆ cell64 (hp + 64#64) h1.values ⋆
                      region (hp + 72#64) 1080) ⋆
                    (bytes cnf_ptr cnfBytes ⋆ Eq (d'.At hp) ⋆
                      bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆
                      array64 (hp - 2304#64) ext1 ⋆
                      ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                      Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R)) m_chk := by
                  dsimp only [hp] at *; framecalc using hm_chk
                have hm_chk_reg' := sep_mono hreg1120 hm_chk'
                framecalc using hm_chk_reg'
              have hm_reg : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m_chk :=
                restore_work_region_from_vals hwlen hfit_w hmd0 hm61 hc1 hb1 hl2 hreg
                  (by dsimp only [hp] at hm_chk_reg; exact hm_chk_reg)
              refine wp_join_state (fun rv : BitVec 64 => (rv, ()))
                (fun rv m'' => m'' = m_chk ∧ (rv = 0#64 ∨ (rv = 10#64 ∧ rchk = 1#64))) ?_ ?_
              · intro _ rv m'' ⟨hm'', hrv⟩
                rw [hm'']
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rcases hrv with rfl | ⟨rfl, hrchk1⟩
                    · exact hk_done.1 0#64 m_chk (.inl rfl)
                        (fun h => absurd h (by decide))
                        (fun _ h => absurd h (by decide)) hm_reg
                    · refine hk_done.1 10#64 m_chk (.inr (.inl rfl))
                        (fun h => absurd h (by decide))
                        (fun _ _ => ⟨?_, ⟨h1.values, hval_load, hvals_rdata.1⟩⟩) hm_reg
                      have hrun : Spec.Dimacs.runKissatCheckModel cnfBytes
                          (vs2.values.map UInt8.ofBitVec) h_mv.d.mv.toNat = true := by
                        dsimp only [h_mv] at *
                        by_cases ht : Spec.Dimacs.runKissatCheckModel cnfBytes
                            (vs2.values.map UInt8.ofBitVec) h0.d.mv.toNat = true
                        · exact ht
                        · rw [hrchk1, ite_eq_right_of_eq_false _ _ (eq_false ht)] at hrchk
                          exact absurd hrchk (by decide)
                      obtain ⟨cnf', _mv', hpd', _hcm, _hnu, α, hsat'⟩ :=
                        Proofs.Dimacs.runKissatCheckModel_sound hrun
                      exact ⟨cnf', α, hpd', hsat'⟩
              · intro _ _
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨rfl, .inr ⟨rfl, by assumption⟩⟩
                  · ftactic => exact ⟨rfl, .inl rfl⟩
          · ftactic =>
              refine hk_done.1 10#64 _ (.inr (.inl rfl)) (fun h => absurd h (by decide))
                (fun hs0 _ => by
                  exfalso
                  have hs0' : seed >>> (63#64 : BitVec 64).toNat = 0#64 := hs0
                  simp_all) ?_
              refine restore_work_region_from_hdr (hh := h_mv)
                hwlen hfit_w hmd0 hm61 hc1 hb1 hl2 hreg ?_
              dsimp only [h_mv]
              framecalc
    · ftactic =>
        exact hk_done.1 r m hr
          (fun eq20 =>
            ⟨cnf, hparse, Ref.shiftDownCnf_unsat (parseDimacs_cnfVarsPos hparse) (h20 eq20)⟩)
          (fun _ h10 => absurd h10 (by assumption))
          (restore_work_region_from_hdr hwlen hfit_w hmd0 hm61 hc1 hb1 hl1 hreg hm)

private theorem solve_bytes_post_prep_det_wp {Γ : Env}
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop} (hOk : CompactOkFrame Ok)
    (Pad : Mem 64 → Prop)
    (hSearch : Γ.Has "kissat_search" (searchSpecWith (extraArrFrame Ok searchArrs Pad)))
    {cnf_ptr work_ptr : BitVec 64} {cnfBytes : List UInt8}
    {R : Mem 64 → Prop} {h0 h2 : FullHdr} {ext2 : List (BitVec 64)} {vs2 : ArrVals}
    {cnf : CNF Nat} {seed pp : BitVec 64} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    {J : Cont [i64]}
    (hok2 : Ok (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
      BitVec.ofNat 64 fullM6ExtBytes) h2 Pad)
    (hm62 : M6Geom
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes) ext2)
    (hcomp2 : CompactCfgCompat h0 h2) (hb2 : SearchHdrBounds h2)
    (hl2 : ArrLensOk h2 ArrayFieldTag.all vs2)
    (hpp : pp = 0#64 ∨ pp = 1#64 ∨ pp = 10#64 ∨ pp = 20#64)
    (hne20 : pp ≠ 20#64)
    (h1_2 : pp = 1#64 → SearchSparseInv (shiftDownCnf cnf) h2 vs2 ∧ h2.cur_level = 0#64)
    (h10_2 : pp = 10#64 → h2.extend_len.toNat ≤ h2.extend_cap.toNat)
    (hm2 : (bytes cnf_ptr cnfBytes ⋆
      Eq (h2.At (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)) ⋆
      array64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
        BitVec.ofNat 64 fullM6ExtBytes - 2304#64) ext2 ⋆
      ArrSet h2 ArrayFieldTag.all vs2 ⋆ swpSchedRegion h0 ⋆
      (Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R)) m2)
    (hJ : ∀ rv m', detL30Inv cnf_ptr work_ptr cnfBytes h0 cnf Pad R rv m' → J (rv, ()) m') :
    wp Γ Q X (solveBytesPostPrepExpr
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
      seed pp J) m2 := by
  let hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes
  change wp Γ Q X (solveBytesPostPrepExpr hp seed pp J) m2
  sym =>
    fsteps_nogrp
    · ftactic =>
        have heq10 : pp = 10#64 := by assumption
        exact ⟨h2, ext2, vs2, hm62, hcomp2, hb2, hl2, .inr (.inl rfl),
          fun h => absurd h (by decide), fun _ => h10_2 heq10, (by framecalc using hm2)⟩
    · ftactic =>
        refine wp_join_state (fun rv : BitVec 64 => (rv, ()))
          (detL30Inv cnf_ptr work_ptr cnfBytes h0 cnf Pad R) ?_ ?_
        · intro _ rv m_j hm_j
          sym =>
            fsteps_nogrp
            ftactic => exact hm_j
        · intro _ _
          sym =>
            fsteps_nogrp
            · ftactic =>
                have heq1 : pp = 1#64 := by
                  rcases hpp with rfl | rfl | rfl | rfl
                  · exact absurd rfl (by assumption)
                  · rfl
                  · exact absurd rfl (by assumption)
                  · exact absurd rfl (by assumption)
                obtain ⟨hsp2, hlvl2⟩ := h1_2 heq1
                let h2_rng := h2.set_rng_state (seed &&& 4294967295#64)
                have hv_rng : searchView h2_rng = searchView h2 := rfl
                have hb2r := searchHdrBounds_of_view hv_rng hb2
                have hl2r := arrLensOk_of_cfgEq rfl hl2
                have hsp2r := searchSparseInv_of_view hv_rng hsp2
                have hcr : CompactCfgCompat h0 h2_rng := hcomp2.trans (.of_cfgEq rfl)
                dsimp only
                have hok2r : Ok hp h2_rng Pad := hOk hp h2 h2_rng Pad (.of_cfgEq rfl) hok2
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine det_seeded_call_search hOk Pad hSearch (cnf_ptr := cnf_ptr)
                      (cnfBytes := cnfBytes) (R := region work_ptr (alignPad work_ptr) ⋆ R)
                      hok2r hm62 hcr hb2r hl2r hsp2r hlvl2 ?_
                      fun rs h3 ext3 vs3 m3 hm63 hcomp3 hb3 hl3 hrs h20_3 h10_3 hm3 => ?_
                    · dsimp only [h2_rng]
                      rw [← ArrSet.congr_hdr (h := h2) (h' := h2_rng) rfl]
                      framecalc
                    · sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact ⟨h3, ext3, vs3, hm63, hcomp3, hb3, hl3, hrs, h20_3, h10_3,
                            (by framecalc using hm3)⟩
            · ftactic =>
                exact ⟨h2, ext2, vs2, hm62, hcomp2, hb2, hl2, .inl rfl,
                  fun h => absurd h (by decide), fun h => absurd h (by decide),
                  (by framecalc using hm2)⟩

private theorem solve_bytes_post_parse_det_wp {Γ : Env} {ρ₁ : Placement}
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop} (hOk : CompactOkFrame Ok)
    (Pad : Mem 64 → Prop)
    (hPrep : Γ.Has "kissat_preprocess"
      (preprocessSpecWith (extraArrFrame Ok preprocessArrs Pad)))
    (hSearch : Γ.Has "kissat_search" (searchSpecWith (extraArrFrame Ok searchArrs Pad)))
    (hExtend : Γ.Has "kissat_extend" (detExtendSpec ρ₁))
    (hCheck : Γ.Has "kissat_check_model" (detCheckModelSpec ρ₁))
    {cnf_ptr work_ptr : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {R : Mem 64 → Prop} {h0 h1 : FullHdr} {ext1 : List (BitVec 64)} {vs1 : ArrVals}
    {cnf : CNF Nat} {seed : BitVec 64} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hAll0 : AllDataArrsInRData ρ₁ h0)
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hw_fit64 : work_ptr.toNat + wlen < 2 ^ 64)
    (hfit_w : alignPad work_ptr ≤ wlen) (hwlen : wlen ≤ 2 ^ 64)
    (hmd0 : h0.min_depth.toNat ≤ 1000) (hb0 : SearchHdrBounds h0)
    (hparse : parseDimacs cnfBytes = some cnf)
    (hmv_eq : h1.d.mv = h0.d.mv)
    (hok1 : Ok (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
      BitVec.ofNat 64 fullM6ExtBytes) h1 Pad)
    (hm61 : M6Geom
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes) ext1)
    (hcomp1 : CompactCfgCompat h0 h1) (hb1 : SearchHdrBounds h1)
    (hl1 : ArrLensOk h1 ArrayFieldTag.all vs1)
    (hsp1 : SearchSparseInv (shiftDownCnf cnf) h1 vs1) (hlvl1 : h1.cur_level = 0#64)
    (hreg : ∀ m_body,
      (region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
        1152 ⋆
       region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
         2304#64) 2304 ⋆ ArrRegionSet h0 ArrayFieldTag.all ⋆ swpSchedRegion h0 ⋆ Pad) m_body →
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) (wlen - alignPad work_ptr) m_body)
    (hm1 : (bytes cnf_ptr cnfBytes ⋆
      Eq (h1.At (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)) ⋆
      array64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
        BitVec.ofNat 64 fullM6ExtBytes - 2304#64) ext1 ⋆
      ArrSet h1 ArrayFieldTag.all vs1 ⋆ swpSchedRegion h0 ⋆
      (Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R)) m1)
    (hk : ∀ r' m', (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf', parseDimacs cnfBytes = some cnf' ∧ cnf'.Unsat) →
      (seed >>> 63#64 = 0#64 → r' = 10#64 →
        (∃ cnf' α, parseDimacs cnfBytes = some cnf' ∧ cnf'.Sat α) ∧
        (∃ vp : BitVec 64,
          loadVal m' i64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr + 2368)) = some vp ∧
          (ρ₁.base 2).toNat ≤ vp.toNat)) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' → Q (r', ()) m') :
    wp Γ Q X (solveBytesPostParseExpr cnf_ptr (cnf_ptr + BitVec.ofNat 64 cnfBytes.length)
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
      seed) m1 := by
  let hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes
  change wp Γ Q X (solveBytesPostParseExpr cnf_ptr (cnf_ptr + BitVec.ofNat 64 cnfBytes.length)
    hp seed) m1
  have hk_done : (∀ r' m', (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf', parseDimacs cnfBytes = some cnf' ∧ cnf'.Unsat) →
      (seed >>> 63#64 = 0#64 → r' = 10#64 →
        (∃ cnf' α, parseDimacs cnfBytes = some cnf' ∧ cnf'.Sat α) ∧
        (∃ vp : BitVec 64,
          loadVal m' i64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr + 2368)) = some vp ∧
          (ρ₁.base 2).toNat ≤ vp.toNat)) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' → Q (r', ()) m') ∧ True :=
    ⟨hk, trivial⟩
  clear hk
  rw [wp_load]
  dsimp only [Arg.val]
  refine ⟨h1.d.mv, det_fullHdr_load_mv (by framecalc using hm1), ?_⟩
  refine det_seeded_call_preprocess hOk Pad hPrep (R := region work_ptr (alignPad work_ptr) ⋆ R)
    hok1 hm61 hcomp1 hb1 hl1 hsp1 hlvl1 (by framecalc using hm1)
    fun pp h2 ext2 vs2 m2 hok2 hm62 hcomp2 hb2 hl2 hpp h20_2 h1_2 h10_2 hm2 => ?_
  sym =>
    fsteps_nogrp
    · ftactic =>
        have heq20 : pp = 20#64 := by assumption
        refine hk_done.1 20#64 m2 (.inr (.inr rfl))
          (fun _ => ⟨cnf, hparse,
            Ref.shiftDownCnf_unsat (parseDimacs_cnfVarsPos hparse) (h20_2 heq20)⟩)
          (fun _ h10 => absurd h10 (by decide)) ?_
        exact restore_work_region_from_hdr (Pad := swpSchedRegion h0 ⋆ Pad) hwlen hfit_w hmd0 hm62
          hcomp2 hb2 hl2 (fun mb hmb => hreg mb (by framecalc using hmb)) (by framecalc using hm2)
    · ftactic =>
        refine wp_join_state (fun rv : BitVec 64 => (rv, ()))
          (detL30Inv cnf_ptr work_ptr cnfBytes h0 cnf Pad R) ?_ ?_
        · intro _ rv m_j ⟨h3, ext3, vs3, hm63, hcomp3, hb3, hl3, hrv, h20_3, h10_3, hm_j⟩
          rw [hmv_eq]
          exact solve_bytes_l30_det_wp (Pad := swpSchedRegion h0 ⋆ Pad) hExtend hCheck hAll0
            hfit_cnf hw_fit64 hfit_w hwlen hmd0 hb0 hparse hm63 hcomp3 hb3 hl3 hrv h20_3 h10_3
            (fun mb hmb => hreg mb (by framecalc using hmb)) (by framecalc using hm_j) hk_done.1
        · intro J hJ
          exact solve_bytes_post_prep_det_wp hOk Pad hSearch hok2 hm62 hcomp2 hb2 hl2 hpp
            (by assumption) h1_2 h10_2 (by framecalc using hm2) hJ

/-! ## 3. Public Relocation-Aware Post-Init Pipeline -/

@[expose] public def parseDimacsBodySpecIn (InCnf : BitVec 64 → List UInt8 → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, i64] [i64] :=
  fun (hp, cend, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (cnf_ptr : BitVec 64)
      (cnfBytes : List UInt8) (i0 : Nat) (R : Mem 64 → Prop),
      InCnf cnf_ptr cnfBytes ∧
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧ i0 ≤ cnfBytes.length ∧
      parseHeader cnfBytes = some (h.d.mv.toNat, h.d.nc.toNat, cnfBytes.drop i0) ∧
      h.cur_vars = h.d.mv ∧ h.d.cur = cnf_ptr + BitVec.ofNat 64 i0 ∧
      h.cur_level = 0#64 ∧ h.trail_end = 0#64 ∧ h.propagated = 0#64 ∧
      h.arena_len = 0#64 ∧ h.oom = 0#64 ∧ h.probing = 0#64 ∧ h.inconsistent = 0#64 ∧
      vs.values = List.replicate (2 * h.max_vars.toNat) 0#8 ∧
      vs.watch_vec = List.replicate (4 * h.max_vars.toNat) 0#32 ∧
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv (shiftDownCnf CNF.empty) h vs ∧
      (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        h'.fuel = h.fuel → (r ≠ 0#64 → h'.oom = 0#64) → h'.probing = 0#64 →
        (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
        (r = 1#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧
          SearchSparseInv (shiftDownCnf cnf) h' vs' ∧ h'.cur_level = 0#64) →
        (UnitUnsatTrace h.d.mv.toNat (vs.values.take (2 * h.d.mv.toNat))
          (cnfBytes.drop i0) h.d.nc.toNat → r = 20#64) →
        (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

public theorem solve_bytes_after_init_det_wp {Γ : Env} {ρ₁ : Placement}
    {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop} (hOk : CompactOkFrame Ok)
    {InCnf : BitVec 64 → List UInt8 → Prop}
    (Pad : Mem 64 → Prop)
    (hParseBody : Γ.Has "kissat_parse_dimacs_body"
      (parseDimacsBodySpecIn InCnf (extraArrFrame Ok preprocessArrs Pad)))
    (hPrep : Γ.Has "kissat_preprocess"
      (preprocessSpecWith (extraArrFrame Ok preprocessArrs Pad)))
    (hSearch : Γ.Has "kissat_search" (searchSpecWith (extraArrFrame Ok searchArrs Pad)))
    (hExtend : Γ.Has "kissat_extend" (detExtendSpec ρ₁))
    (hCheck : Γ.Has "kissat_check_model" (detCheckModelSpec ρ₁))
    {cnf_ptr work_ptr fuel seed : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {R : Mem 64 → Prop} {h0 : FullHdr} {ext0 : List (BitVec 64)} {vs0 : ArrVals}
    {j : Nat} {rest : List UInt8} {m' : Mem 64} {Q : Post [i64]} {X : XPost}
    (hInCnf : InCnf cnf_ptr cnfBytes)
    (hAll0 : AllDataArrsInRData ρ₁ h0)
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hw_fit64 : work_ptr.toNat + wlen < 2 ^ 64)
    (hfit_w : alignPad work_ptr ≤ wlen) (hwlen : wlen ≤ 2 ^ 64)
    (hne0 : work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes ≠
      0#64)
    (hok0 : Ok (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
      BitVec.ofNat 64 fullM6ExtBytes) h0 Pad)
    (hm60 : M6Geom
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes) ext0)
    (hb0 : SearchHdrBounds h0) (hmd0 : h0.min_depth.toNat ≤ 1000)
    (hl0 : ArrLensOk h0 ArrayFieldTag.all vs0)
    (hsp0 : SearchSparseInv (shiftDownCnf CNF.empty) h0 vs0)
    (hph0 : parseHeader cnfBytes = some (h0.d.mv.toNat, h0.d.nc.toNat, rest))
    (hj : j ≤ cnfBytes.length) (hdrop : cnfBytes.drop j = rest)
    (hcv0 : h0.cur_vars = h0.d.mv) (hdcur0 : h0.d.cur = cnf_ptr + BitVec.ofNat 64 j)
    (halen0 : h0.arena_len = 0#64) (hte0 : h0.trail_end = 0#64)
    (hpr0 : h0.propagated = 0#64) (hlvl0 : h0.cur_level = 0#64)
    (hoom0 : h0.oom = 0#64) (hinc0 : h0.inconsistent = 0#64) (hprob0 : h0.probing = 0#64)
    (hvals0 : vs0.values = List.replicate (2 * h0.max_vars.toNat) 0#8)
    (hwvec0 : vs0.watch_vec = List.replicate (4 * h0.max_vars.toNat) 0#32)
    (hreg : ∀ m_body,
      (region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
        1152 ⋆
       region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
         2304#64) 2304 ⋆ ArrRegionSet h0 ArrayFieldTag.all ⋆ swpSchedRegion h0 ⋆ Pad) m_body →
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) (wlen - alignPad work_ptr) m_body)
    (hm' : (bytes cnf_ptr cnfBytes ⋆
      Eq (h0.At (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)) ⋆
      array64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
        BitVec.ofNat 64 fullM6ExtBytes - 2304#64) ext0 ⋆
      ArrSet h0 ArrayFieldTag.all vs0 ⋆ swpSchedRegion h0 ⋆
      (Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R)) m')
    (hk : ∀ r' m'',
      (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
      (Solver.UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → r' = 20#64) →
      (seed >>> 63#64 = 0#64 → r' = 10#64 →
        (∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        (∃ vp : BitVec 64,
          loadVal m'' i64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr + 2368)) = some vp ∧
          (ρ₁.base 2).toNat ≤ vp.toNat)) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m'' → Q (r', ()) m'') :
    wp Γ Q X (solveBytesAfterInitExpr cnf_ptr (cnf_ptr + BitVec.ofNat 64 cnfBytes.length)
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
      seed) m' := by
  let hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes
  change wp Γ Q X (solveBytesAfterInitExpr cnf_ptr (cnf_ptr + BitVec.ofNat 64 cnfBytes.length)
    hp seed) m'
  have hk_done : (∀ r' m'',
      (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
      (Solver.UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → r' = 20#64) →
      (seed >>> 63#64 = 0#64 → r' = 10#64 →
        (∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        (∃ vp : BitVec 64,
          loadVal m'' i64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr + 2368)) = some vp ∧
          (ρ₁.base 2).toNat ≤ vp.toNat)) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m'' → Q (r', ()) m'') ∧ True :=
    ⟨hk, trivial⟩
  clear hk
  c0_hstraight
  refine wp_jnz_false ?_ ?_
  · simp only [Arg.val, liftCmp, CmpOp.evalBits]
    exact decide_eq_false hne0
  rw [ArrSet.carve preprocessArrs preprocessArrs_subset_all
    ArrayFieldTag.all_nodup preprocessArrs_nodup] at hm'
  have hm_pb : ((bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h0 ext0 vs0) ⋆
      extraArrFrame Ok preprocessArrs Pad hp h0 ⋆
      (region work_ptr (alignPad work_ptr) ⋆ R)) m' := by
    refine sep_cast (sep_mono_r (P := bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h0 ext0 vs0)
      (Q := (ArrSet h0 (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs0 ⋆ Pad) ⋆
        (region work_ptr (alignPad work_ptr) ⋆ R))
      (Q' := extraArrFrame Ok preprocessArrs Pad hp h0 ⋆
        (region work_ptr (alignPad work_ptr) ⋆ R))
      (fun _ hx => sep_mono (fun _ hy => ⟨hok0, vs0,
        fun a ha => hl0 a (List.mem_filter.mp ha).1, hy⟩) hx) ?_) (by ac_rfl)
    unfold SearchPrepMem
    dsimp only [hp]
    framecalc using hm'
  c0_hcall hParseBody
  refine ⟨h0, ext0, vs0, cnf_ptr, cnfBytes, j, region work_ptr (alignPad work_ptr) ⋆ R,
    hInCnf, rfl, hfit_cnf, hj, hdrop ▸ hph0, hcv0, hdcur0, hlvl0, hte0, hpr0, halen0, hoom0,
    hprob0, hinc0, hvals0, hwvec0, hm60, hb0,
    arrLensOk_subset preprocessArrs_subset_all hl0, hsp0,
    sep_cast hm_pb (by ac_rfl), ?_⟩
  intro pb h1 ext1 vs1 m1 hm61 hce1 hb1 hl1 hpb hfl1 hoom1 hprob1 h20_1 h1_1 hunit_1 hm1
  have hcomp1 : CompactCfgCompat h0 h1 := .of_cfgEq hce1
  have hok1 : Ok hp h1 Pad := hOk hp h0 h1 Pad hcomp1 hok0
  have hm1_sep : ((bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h1 ext1 vs1) ⋆
      extraArrFrame Ok preprocessArrs Pad hp h1 ⋆
      (region work_ptr (alignPad work_ptr) ⋆ R)) m1 := sep_cast hm1 (by ac_rfl)
  rw [sep_iff] at hm1_sep
  rcases hm1_sep with ⟨m_ab, m_r, hu_o, hd_o, hm_ab, h_r⟩
  rw [sep_iff] at hm_ab
  rcases hm_ab with ⟨m_p, m_ex, hu_i, hd_i, hm_p, ⟨_, vs_ex, hl_ex, hm_ex⟩⟩
  have hm1_raw : ((bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h1 ext1 vs1) ⋆
      (ArrSet h1 (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ Pad) ⋆
      (region work_ptr (alignPad work_ptr) ⋆ R)) m1 :=
    sep_iff.mpr ⟨m_ab, m_r, hu_o, hd_o, sep_iff.mpr ⟨m_p, m_ex, hu_i, hd_i, hm_p, hm_ex⟩, h_r⟩
  have hm1' : (bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h1 ext1 vs1 ⋆
      (ArrSet h1 (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆
        (Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R))) m1 :=
    sep_cast hm1_raw (by ac_rfl)
  obtain ⟨heq_in1, hl1', hm1_all⟩ :=
    det_seeded_merge_prep (Pre := bytes cnf_ptr cnfBytes) hl_ex hl1 hm1'
  rw [hcomp1.swpSchedRegion_eq] at hm1_all
  have hunit_force : Solver.UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen →
      pb = 20#64 := by
    rintro ⟨mv, nc, i0, _, _, _, _, _, hph_u, hu⟩
    have heq := Option.some.inj ((hdrop ▸ hph0).symm.trans hph_u)
    have hmv_eq : h0.d.mv.toNat = mv := congrArg Prod.fst heq
    have hnc_eq : h0.d.nc.toNat = nc := congrArg (fun x => x.2.1) heq
    have hrest_eq : cnfBytes.drop j = cnfBytes.drop i0 := congrArg (fun x => x.2.2) heq
    have htake : vs0.values.take (2 * h0.d.mv.toNat) =
        List.replicate (2 * h0.d.mv.toNat) 0#8 := by
      rw [hvals0, List.take_replicate]
      congr 1
      have hsum := hb0.bva_sum
      omega
    apply hunit_1
    rw [htake, hmv_eq, hnc_eq, hrest_eq]
    exact hu
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hpb' : pb = 0#64 ∨ pb = 10#64 ∨ pb = 20#64 := by
          rcases hpb with rfl | rfl | rfl
          · exact .inl rfl
          · exact absurd rfl (by assumption)
          · exact .inr (.inr rfl)
        refine hk_done.1 pb m1 hpb' h20_1 hunit_force (fun _ h10 => ?_) ?_
        · exfalso
          rcases hpb with rfl | rfl | rfl
          · cases h10
          · exact absurd rfl (by assumption)
          · cases h10
        · dsimp only [hp] at hm1_all
          exact restore_work_region_from_hdr (Pad := swpSchedRegion h0 ⋆ Pad) hwlen hfit_w hmd0
            hm61 hcomp1 hb1 hl1' (fun mb hmb => hreg mb (by framecalc using hmb))
            (by framecalc using hm1_all)
    · ftactic =>
        have heq1 : pb = 1#64 := by assumption
        have hno_unit : Solver.UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → False :=
          fun huf => by
            have h20 := hunit_force huf
            rw [heq1] at h20
            exact absurd h20 (by decide)
        have hk_nu : (∀ r' m'', (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
            (r' = 20#64 → ∃ cnf', parseDimacs cnfBytes = some cnf' ∧ cnf'.Unsat) →
            (seed >>> 63#64 = 0#64 → r' = 10#64 →
              (∃ cnf' α, parseDimacs cnfBytes = some cnf' ∧ cnf'.Sat α) ∧
              (∃ vp : BitVec 64,
                loadVal m'' i64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr + 2368)) = some vp ∧
                (ρ₁.base 2).toNat ≤ vp.toNat)) →
            (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m'' → Q (r', ()) m'') ∧ True :=
          ⟨fun r' m'' hr' h20' h10' hm'' =>
            hk_done.1 r' m'' hr' h20' (fun huf => False.elim (hno_unit huf)) h10' hm'',
           trivial⟩
        obtain ⟨cnf, hparse, hsp1, hlvl1⟩ := h1_1 heq1
        have hsp1' := det_searchSparseInv_congr_prep heq_in1 hsp1
        dsimp only [hp] at hm61 hm1_all ⊢
        have hmv_eq : h1.d.mv = h0.d.mv := by simpa using congrArg FullHdrCfg.mv hce1
        exact solve_bytes_post_parse_det_wp hOk Pad hPrep hSearch hExtend hCheck hAll0 hfit_cnf
          hw_fit64 hfit_w hwlen hmd0 hb0 hparse hmv_eq hok1 hm61 hcomp1 hb1 hl1' hsp1' hlvl1 hreg
          (by framecalc using hm1_all) hk_nu.1

/-! ## 4. Bridge From `InitStateHdrOk` to `solve_bytes_after_init_det_wp` -/

private def detInitVsOfDynArrs (h : FullHdr)
    (a : Spec.Internal.InitDynArrs h.max_vars.toNat h.arena_cap.toNat h.wcap.toNat
      h.delayed_cap.toNat h.red_cap.toNat h.extend_cap.toNat h.scratch_cap.toNat) : Spec.ArrVals :=
  let mx := h.max_vars.toNat
  let md := Spec.Internal.fullMinDepthOf mx
  { values := List.replicate (2 * mx) 0#8
    lit_mark := List.replicate (2 * mx) 0#8
    mark := List.replicate mx 0#8
    flags := List.replicate mx 0#32
    level := List.replicate mx 0#32
    reason := List.replicate mx 0xFFFFFFFF#32
    trail := a.trl
    trail_pos := a.tpos
    tmp_lits := a.tmp
    min_clr := a.mclr
    frame_trail := List.replicate (mx + 1) 0#32
    frame_dec := List.replicate (mx + 1) 0xFFFFFFFF#32
    watch_vec := List.replicate (4 * mx) 0#32
    repr := (List.range (2 * mx)).map (BitVec.ofNat 32)
    min_stk := List.replicate (2 * md) 0#32
    arena := a.arena
    watch_stk := a.wstk
    walk_vals := List.replicate (2 * mx) 0#8
    phases := List.replicate mx 0#8
    phases_target := List.replicate mx 0#8
    phases_best := List.replicate mx 0#8
    walk_best := List.replicate mx 1#8
    heap := List.replicate mx 0#32
    pos := List.replicate mx 0xFFFFFFFF#32
    shrink_stk := a.shrk
    q_prev := List.replicate mx 0xFFFFFFFF#32
    q_next := List.replicate mx 0xFFFFFFFF#32
    q_stamp := List.replicate mx 0#32
    wsort := a.wsort
    work_stk1 := a.ws1
    work_stk2 := a.ws2
    tarjan_mark := List.replicate (2 * mx) 0#32
    tarjan_reach := List.replicate (2 * mx) 0#32
    score := List.replicate mx 0#64
    sim_sig := List.replicate mx 0#64
    glue_used := List.replicate 64 0#32
    last_learned := List.replicate 16 0xFFFFFFFF#32
    delayed := a.del
    red_refs := a.red
    extend_stk := a.ext
    scratch_buf := a.sbuf }

private theorem det_init_arrs_mem_to_arrSet {hd : FullHdr} {avail : Nat}
    (a : Spec.Internal.InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
      hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
    {m : Mem 64} (hm : Spec.Internal.initStateArrsMem hd avail a m) :
    (ArrSet hd ArrayFieldTag.all (detInitVsOfDynArrs hd a) ⋆ Spec.Internal.initPad hd avail) m := by
  unfold Spec.Internal.initStateArrsMem Spec.Internal.initZeroedPart1Arrs
    Spec.Internal.initZeroedPart2Arrs Spec.Internal.initDynArrsMem Spec.Internal.initPad
    Spec.Internal.initPadBytes Spec.Internal.initPadU32A Spec.Internal.initPadU32B
    Spec.Internal.initPadU32C at hm
  unfold ArrSet ArrayFieldTag.all ArrayFieldTag.coreArrays ArrayFieldTag.scratchArrays
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, ArrSet.sepL,
    sep_emp, arrAtom, detInitVsOfDynArrs, i8, i32, array64_eq_array] at hm ⊢
  dsimp only [Spec.Internal.initPad, Spec.Internal.initPadBytes, Spec.Internal.initPadU32A,
    Spec.Internal.initPadU32B, Spec.Internal.initPadU32C]
  framecalc using hm

private theorem det_init_arr_regions_to_init_regs {hd : FullHdr} {avail : Nat}
    (hmd : hd.min_depth.toNat = Spec.Internal.fullMinDepthOf hd.max_vars.toNat)
    {m : Mem 64}
    (hm : (ArrRegionSet hd ArrayFieldTag.all ⋆ Spec.Internal.initPad hd avail) m) :
    Proofs.Internal.initArrsRegionsMem hd avail m := by
  unfold ArrRegionSet ArrayFieldTag.all ArrayFieldTag.coreArrays
    ArrayFieldTag.scratchArrays expectedArrLen ArrayFieldTag.ptr ArrayFieldTag.elemTy
    Ty.bytes Ty.size i8 i32 i64 at hm
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, ArrSet.sepL,
    sep_emp, hmd] at hm
  have h1 : (8 + 7) / 8 = 1 := rfl
  have h4 : (32 + 7) / 8 = 4 := rfl
  have h8 : (64 + 7) / 8 = 8 := rfl
  simp only [h1, h4, h8, Nat.mul_one, show ∀ n : Nat, 2 * n * 4 = 8 * n from fun _ => by omega,
    show ∀ n : Nat, 4 * n * 4 = 16 * n from fun _ => by omega,
    show ∀ n : Nat, 3 * n * 4 = 12 * n from fun _ => by omega,
    show 64 * 4 = 256 from rfl, show 16 * 4 = 64 from rfl,
    Nat.mul_comm hd.max_vars.toNat 4, Nat.mul_comm hd.max_vars.toNat 8,
    Nat.mul_comm (hd.max_vars.toNat + 1) 4, Nat.mul_comm hd.arena_cap.toNat 4,
    Nat.mul_comm hd.wcap.toNat 4, Nat.mul_comm hd.red_cap.toNat 4,
    Nat.mul_comm hd.extend_cap.toNat 4, Nat.mul_comm hd.scratch_cap.toNat 4] at hm
  dsimp only [Proofs.Internal.initArrsRegionsMem, Spec.Internal.initPad] at hm ⊢
  framecalc using hm

private theorem det_init_sparse_inv_empty {h0 : FullHdr} {hp : BitVec 64} {avail : Nat}
    {cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {j : Nat} {rest : List UInt8}
    {fuel : BitVec 64}
    (hsOk : Spec.Internal.InitStateHdrOk h0 hp avail cnf_ptr cnfBytes j rest fuel)
    (a : Spec.Internal.InitDynArrs h0.max_vars.toNat h0.arena_cap.toNat h0.wcap.toNat
      h0.delayed_cap.toNat h0.red_cap.toNat h0.extend_cap.toNat h0.scratch_cap.toNat) :
    let vs0 := detInitVsOfDynArrs h0 a
    SearchSparseInv (shiftDownCnf CNF.empty) h0 vs0 := by
  intro vs0
  have hh := hsOk.header_eq
  have hcv : h0.cur_vars = h0.d.mv := by rw [← hh]; cases h0; rfl
  have hal : h0.arena_len = 0#64 := by rw [← hh]; rfl
  have hwl : h0.wlen = 1#64 := by rw [← hh]; rfl
  have hte : h0.trail_end = 0#64 := by rw [← hh]; rfl
  have hcl : h0.cur_level = 0#64 := by rw [← hh]; rfl
  have hinc : h0.inconsistent = 0#64 := by rw [← hh]; rfl
  have hdm : h0.dense_mode = 0#64 := by rw [← hh]; rfl
  have hex : h0.extend_len = 0#64 := by rw [← hh]; rfl
  have hal0 : h0.arena_len.toNat = 0 := by rw [hal]; rfl
  have hwl1 : h0.wlen.toNat = 1 := by rw [hwl]; rfl
  have hte0 : h0.trail_end.toNat = 0 := by rw [hte]; rfl
  have hcl0 : h0.cur_level.toNat = 0 := by rw [hcl]; rfl
  have hrefs : arenaClauseRefs vs0.arena h0.arena_len.toNat = [] := by
    rw [hal0]; rfl
  have hw0 : ∀ l, watchOff vs0.watch_vec l = 0 ∧ watchSize vs0.watch_vec l = 0 := fun l => by
    simp only [watchOff, watchSize, vs0, detInitVsOfDynArrs, List.getElem?_replicate]
    constructor <;> split <;> rfl
  have hlay : WatchStackLayout h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk :=
    { bounds := fun l _ => by rw [hwl1, (hw0 l).1, (hw0 l).2]; omega
      pos_off := fun l _ h => by rw [(hw0 l).2] at h; omega
      disjoint := fun l1 _ _ _ _ h => by rw [(hw0 l1).2] at h; omega
      no_sentinel := fun l _ _ h => by rw [(hw0 l).2] at h; omega }
  have hwat : DenseWatchLargeOk h0 vs0 := fun _ l _ =>
    ⟨by rw [(hw0 l).2]; simp [Spec.Arena.arenaWatchLargePairs],
     fun _ hm => by rw [(hw0 l).2] at hm; simp [Spec.Arena.arenaWatchLargePairs] at hm⟩
  have hcw : CoreWitnessInv (shiftDownCnf CNF.empty) [] h0 vs0 :=
    { ext_sound := ⟨fun _ h => by simp at h,
        fun hu =>
          absurd ((Ref.cnf_sat_cnfOfClauses_iff (fun _ => true) []).mpr fun _ hc => nomatch hc)
            ((Std.Sat.CNF.unsat_iff_not_sat.mp hu) (fun _ => true))⟩
      inconsistent_sound := fun h => absurd hinc h
      arena :=
        { len_ok := Or.inl hal0
          refs_wf := fun _ h => by rw [hrefs] at h; cases h
          shrk_term := fun _ h => by rw [hrefs] at h; cases h
          lits_lt := fun _ h => by rw [hrefs] at h; cases h
          entails := fun _ h => by rw [hrefs] at h; cases h }
      watches := by
        unfold ModeWatchesInv
        rw [ite_eq_left hdm]
        exact ⟨hlay, fun l _ => by rw [(hw0 l).2]; exact .empty⟩
      cur_level_le := by rw [hcl0, hte0]; omega
      trail_lits_lt := fun i hi => by omega
      trail_vars_nodup := fun i _ hi => by omega
      vals_domain := fun l _ => by
        left; simp [vs0, detInitVsOfDynArrs, List.getElem?_replicate]; split <;> rfl
      vals_neg_iff := fun l _ =>
        ⟨fun h => by
          simp only [vs0, detInitVsOfDynArrs, List.getElem?_replicate] at h
          split at h <;> exact absurd h (by decide),
         fun h => by
          simp only [vs0, detInitVsOfDynArrs, List.getElem?_replicate] at h
          split at h <;> exact absurd h (by decide)⟩
      trail_vals_true := fun i hi => by omega
      vals_pos_on_trail := fun l _ h1 _ => by
        simp only [vs0, detInitVsOfDynArrs, List.getElem?_replicate] at h1
        split at h1 <;> exact absurd h1 (by decide)
      vals_lvl_le := fun l _ h1 => by
        simp only [vs0, detInitVsOfDynArrs, List.getElem?_replicate] at h1
        split at h1 <;> exact absurd h1 (by decide)
      dec_earliest := fun i _ hi => by omega
      levels_inhabited := fun L h1 hL => by omega
      vals_level0_sound := fun l _ h1 => by
        simp only [vs0, detInitVsOfDynArrs, List.getElem?_replicate] at h1
        split at h1 <;> exact absurd h1 (by decide)
      trail_pos_inv := fun i hi => by omega
      vals_level0_rsn_none := fun l _ h1 => by
        simp only [vs0, detInitVsOfDynArrs, List.getElem?_replicate] at h1
        split at h1 <;> exact absurd h1 (by decide)
      frame_trail_lt := fun L hL => by
        rw [hcl0] at hL; have hLz : L = 0 := Nat.le_zero.mp hL; subst hLz; simp [hte0]
      frame_trail_mono := fun L1 L2 _ hL2 => by
        simp only [vs0, detInitVsOfDynArrs, List.getElem?_replicate]
        split <;> split <;> simp
      frame_trail_before_lt := fun L h1 hL => by omega
      reason_inv := fun idx hi => by omega
      reason_lit_mem := fun idx hi => by omega
      srch_ok := fun _ h => by rw [hrefs] at h; cases h }
  refine ⟨[],
    { witness := hcw
      watch_ok := hwat
      frame_dec_ok := searchFrameDecOk_of_zero hcl _
      marks_clear :=
        ⟨fun v _ => by simp [vs0, detInitVsOfDynArrs, List.getElem?_replicate]; split <;> rfl,
         fun l _ => by simp [vs0, detInitVsOfDynArrs, List.getElem?_replicate]; split <;> rfl⟩
      arena_nodup := fun _ h => by rw [hrefs] at h; cases h
      last_learned := fun i _ => Or.inl (by
        simp only [vs0, detInitVsOfDynArrs, List.getElem?_replicate]
        split <;> rfl)
      extend_len_le := by rw [hex]; simp
      dense_zero := hdm
      swp_sched_len_le := by
        have h23 : (List.replicate 64 (0#32 : BitVec 32))[23]? = some 0#32 := rfl
        change (((List.replicate 64 (0#32 : BitVec 32))[23]?.getD 0#32).toNat ≤ _)
        rw [h23]; simp }⟩

public theorem det_init_workspace_to_after_init_wp {Γ : Env} {ρ₁ : Placement}
    {InCnf : BitVec 64 → List UInt8 → Prop}
    (hParseBody : ∀ Pad, Γ.Has "kissat_parse_dimacs_body"
      (parseDimacsBodySpecIn InCnf
        (extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
          preprocessArrs Pad)))
    (hPrep : ∀ Pad, Γ.Has "kissat_preprocess"
      (preprocessSpecWith
        (extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
          preprocessArrs Pad)))
    (hSearch : ∀ Pad, Γ.Has "kissat_search"
      (searchSpecWith
        (extraArrFrame (fun _ h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h)
          searchArrs Pad)))
    (hExtend : Γ.Has "kissat_extend" (detExtendSpec ρ₁))
    (hCheck : Γ.Has "kissat_check_model" (detCheckModelSpec ρ₁))
    {cnf_ptr work_ptr fuel seed : BitVec 64} {cnfBytes : List UInt8}
    {wlen : Nat} {R : Mem 64 → Prop} {h0 : FullHdr} {ext0 : List (BitVec 64)}
    {a : Spec.Internal.InitDynArrs h0.max_vars.toNat h0.arena_cap.toNat h0.wcap.toNat
      h0.delayed_cap.toNat h0.red_cap.toNat h0.extend_cap.toNat h0.scratch_cap.toNat}
    {j : Nat} {rest : List UInt8} {m' : Mem 64} {Q : Post [i64]} {X : XPost}
    (hInCnf : InCnf cnf_ptr cnfBytes)
    (hAll0 : AllDataArrsInRData ρ₁ h0)
    (hSwp0 : SwpSchedInRData ρ₁ h0)
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hw_fit64 : work_ptr.toNat + wlen < 2 ^ 64)
    (hfit_w : alignPad work_ptr ≤ wlen) (hwlen : wlen ≤ 2 ^ 64)
    (hav3456 : 3456 ≤ wlen - alignPad work_ptr)
    (hext0 : ext0.length = 288)
    (hsOk : Spec.Internal.InitStateHdrOk h0
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + 2304#64)
      ((wlen - alignPad work_ptr) - 2304) cnf_ptr cnfBytes j rest fuel)
    (hm' : (bytes cnf_ptr cnfBytes ⋆
      array64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) ext0 ⋆
      Eq (h0.At (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + 2304#64)) ⋆
      Spec.Internal.initStateArrsMem h0 ((wlen - alignPad work_ptr) - 2304) a ⋆
      (region work_ptr (alignPad work_ptr) ⋆ R)) m')
    (hk : ∀ r' m'',
      (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
      (Solver.UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → r' = 20#64) →
      (seed >>> 63#64 = 0#64 → r' = 10#64 →
        (∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        (∃ vp : BitVec 64,
          loadVal m'' i64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr + 2368)) = some vp ∧
          (ρ₁.base 2).toNat ≤ vp.toNat)) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m'' → Q (r', ()) m'') :
    wp Γ Q X (solveBytesAfterInitExpr cnf_ptr (cnf_ptr + BitVec.ofNat 64 cnfBytes.length)
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
      seed) m' := by
  let work_base := work_ptr + BitVec.ofNat 64 (alignPad work_ptr)
  let hp := work_base + BitVec.ofNat 64 fullM6ExtBytes
  let vs0 := detInitVsOfDynArrs h0 a
  let mx0 := h0.max_vars.toNat
  let used0 := Spec.Internal.fullFixedBytes mx0 + 4 * h0.arena_cap.toNat + 4 * h0.wcap.toNat +
    12 * h0.delayed_cap.toNat + 4 * h0.red_cap.toNat + 4 * h0.extend_cap.toNat +
    4 * h0.scratch_cap.toNat
  let Pad : Mem 64 → Prop :=
    Spec.Internal.initPadBytes h0 ⋆ Spec.Internal.initPadU32A h0 ⋆
      Spec.Internal.initPadU32B h0 ⋆ Spec.Internal.initPadU32C h0 ⋆
      region (h0.scratch_buf + BitVec.ofNat 64 (4 * h0.scratch_cap.toNat))
        (((wlen - alignPad work_ptr) - 2304) - used0)
  have hOk_c : CompactOkFrame
      (fun (_ : BitVec 64) h _ => AllDataArrsInRData ρ₁ h ∧ SwpSchedInRData ρ₁ h) :=
    fun _ h1 h2 _ hc h1ok => ⟨h1ok.1.congr_compat hc, h1ok.2.congr_compat hc⟩
  have hwb_to : work_base.toNat = work_ptr.toNat + alignPad work_ptr := by
    have hpad8 := alignPad_lt8 work_ptr
    dsimp only [work_base]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hhp_ne : hp ≠ 0#64 := by
    have hp_to : hp.toNat = work_base.toNat + 2304 := by
      dsimp only [hp]; change (work_base + 2304#64).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    intro hz; rw [hz] at hp_to; simp at hp_to
  have hm60 : M6Geom hp ext0 :=
    { cfg := by
        dsimp only [hp]; change 2304 ≤ (work_base + 2304#64).toNat
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      len := hext0 }
  have hh := hsOk.header_eq
  have hpt := hsOk.ptrs_eq
  have hcv_eq : h0.cur_vars = h0.d.mv := by rw [← hh]; cases h0; rfl
  have hal_eq : h0.arena_len = 0#64 := by rw [← hh]; rfl
  have hwl_eq : h0.wlen = 1#64 := by rw [← hh]; rfl
  have hte_eq : h0.trail_end = 0#64 := by rw [← hh]; rfl
  have hpr_eq : h0.propagated = 0#64 := by rw [← hh]; rfl
  have hcl : h0.cur_level = 0#64 := by rw [← hh]; rfl
  have hoom : h0.oom = 0#64 := by rw [← hh]; rfl
  have hinc : h0.inconsistent = 0#64 := by rw [← hh]; rfl
  have hprob : h0.probing = 0#64 := by rw [← hh]; rfl
  have htmp_eq : h0.tmp_len = 0#64 := by rw [← hh]; rfl
  have hmclr_eq : h0.min_clr_len = 0#64 := by rw [← hh]; rfl
  have hmd_eq : h0.min_depth.toNat = Spec.Internal.fullMinDepthOf h0.max_vars.toNat := by
    have := Proofs.Internal.fullMinDepthOf_le h0.max_vars.toNat
    have hmx := hsOk.max_vars_lt; unfold Ref.dimacsBound at hmx
    rw [← hpt]; dsimp only [Spec.Internal.initPtrsUpd]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmd_le : h0.min_depth.toNat ≤ 1000 := by
    rw [hmd_eq]; exact Proofs.Internal.fullMinDepthOf_le _
  have hsb0 : SearchHdrBounds h0 :=
    { dense :=
        { max_vars_lt := hsOk.max_vars_lt
          arena_cap_lt := hsOk.arena_cap_lt
          wcap_lt := hsOk.wcap_lt
          cur_vars_le := by rw [hcv_eq, hsOk.max_vars_eq]; omega
          arena_len_le := by rw [hal_eq]; simp
          wlen_le := by rw [hwl_eq]; exact hsOk.wcap_pos
          trail_end_le := by rw [hte_eq]; simp
          propagated_le := by rw [hpr_eq]; simp }
      tmp_len_le := by rw [htmp_eq]; simp
      min_clr_len_le := by rw [hmclr_eq]; simp
      mv_lt := hsOk.mv_lt
      nc_lt := hsOk.nc_lt
      bva_sum := by
        have hbva : h0.bva_cap = h0.max_vars - h0.d.mv := by rw [← hh]; rfl
        have hle : h0.d.mv.toNat ≤ h0.max_vars.toNat := by rw [hsOk.max_vars_eq]; omega
        rw [hbva, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]
        omega
      delayed_cap_lt := hsOk.delayed_cap_lt
      red_cap_lt := hsOk.red_cap_lt
      extend_cap_lt := hsOk.extend_cap_lt
      scratch_cap_lt := hsOk.scratch_cap_lt }
  have hlen0 : ArrLensOk h0 ArrayFieldTag.all vs0 := fun t _ => by
    rcases a.ok with ⟨htrl, htpos, htmp, hmclr, hshrk, hws, hws1, hws2, har, hwc, hdel,
      hred, hext, hsbuf⟩
    change (Spec.ArrVals.get vs0 t).length = Spec.Dense.expectedArrLen h0 t
    cases t <;>
      (dsimp only [Spec.ArrVals.get, ArrayFieldTag.elemTy, Val, Spec.Dense.expectedArrLen,
        vs0, detInitVsOfDynArrs]
       try rw [hmd_eq]
       try rw [List.length_replicate]
       try rw [List.length_map, List.length_range]
       all_goals first
         | rfl | exact htrl | exact htpos | exact htmp | exact hmclr | exact hshrk
         | exact hws | exact hws1 | exact hws2 | exact har | exact hwc | exact hdel
         | exact hred | exact hext | exact hsbuf)
  have hswp_eq : swpSchedRegion h0 =
      region (h0.last_learned + 64#64) (Spec.Internal.u32FullBytes mx0) := by
    unfold swpSchedRegion swpSchedBytes Spec.Internal.u32FullBytes
    have h1 : h0.arena = (Spec.Internal.initPtrsUpd h0 hp mx0).arena :=
      congrArg FullHdr.arena hpt.symm
    have h2 : h0.last_learned = (Spec.Internal.initPtrsUpd h0 hp mx0).last_learned :=
      congrArg FullHdr.last_learned hpt.symm
    have har_eq : h0.arena =
        h0.last_learned + 64#64 +
          BitVec.ofNat 64 (((4 * (h0.max_vars.toNat + 1) + 7) / 8) * 8) := by
      rw [h1, h2]; rfl
    rw [har_eq, BitVec.add_sub_cancel]
  have hreg : ∀ m_body,
      (region hp 1152 ⋆ region (hp - 2304#64) 2304 ⋆
        ArrRegionSet h0 ArrayFieldTag.all ⋆ swpSchedRegion h0 ⋆ Pad) m_body →
      region work_base (wlen - alignPad work_ptr) m_body := by
    intro m_body hbdy
    have hg : Proofs.Internal.InitGeom h0 hp ((wlen - alignPad work_ptr) - 2304) :=
      { mx_lt := hsOk.max_vars_lt, ac_lt := hsOk.arena_cap_lt, wc_lt := hsOk.wcap_lt
        dc_lt := hsOk.delayed_cap_lt, rc_lt := hsOk.red_cap_lt, ec_lt := hsOk.extend_cap_lt
        sc_lt := hsOk.scratch_cap_lt, avail_ge := hsOk.avail_ge, hp_fit := hsOk.hp_fit
        hsize := hsOk.hsize, ptrs_eq := hsOk.ptrs_eq, watch_stk_eq := hsOk.watch_stk_eq
        delayed_eq := hsOk.delayed_eq, red_refs_eq := hsOk.red_refs_eq
        extend_stk_eq := hsOk.extend_stk_eq, scratch_buf_eq := hsOk.scratch_buf_eq }
    have hbdy0 : (region hp 1152 ⋆ region (hp - 2304#64) 2304 ⋆
        ArrRegionSet h0 ArrayFieldTag.all ⋆
          Spec.Internal.initPad h0 ((wlen - alignPad work_ptr) - 2304)) m_body := by
      dsimp only [Spec.Internal.initPad, Pad] at hbdy ⊢
      rw [hswp_eq] at hbdy
      framecalc using hbdy
    have hbdy1 : ((region hp 1152 ⋆ region work_base 2304) ⋆
        (ArrRegionSet h0 ArrayFieldTag.all ⋆
          Spec.Internal.initPad h0 ((wlen - alignPad work_ptr) - 2304))) m_body := by
      have hwb : hp - 2304#64 = work_base := BitVec.add_sub_cancel work_base 2304#64
      rw [← hwb]; framecalc using hbdy0
    have hm1 : ((region hp 1152 ⋆ region work_base 2304) ⋆
        region (hp + 1152#64) (((wlen - alignPad work_ptr) - 2304) - 1152)) m_body :=
      sep_mono_r
        (fun _ hx => Proofs.Internal.initArrsRegionsMem_to_region hg
          (det_init_arr_regions_to_init_regs hmd_eq hx))
        hbdy1
    have hsum1 : (wlen - alignPad work_ptr) - 2304 =
        1152 + (((wlen - alignPad work_ptr) - 2304) - 1152) := by omega
    have hsp_hp : region hp ((wlen - alignPad work_ptr) - 2304) =
        (region hp 1152 ⋆ region (hp + 1152#64)
          (((wlen - alignPad work_ptr) - 2304) - 1152)) := by
      have hsp := region_split (a := hp) (n1 := 1152)
        (n2 := ((wlen - alignPad work_ptr) - 2304) - 1152) (by omega)
      rwa [← hsum1] at hsp
    have hsum2 : (wlen - alignPad work_ptr) =
        2304 + ((wlen - alignPad work_ptr) - 2304) := by omega
    have hsp_wb : region work_base (wlen - alignPad work_ptr) =
        (region work_base 2304 ⋆ region hp ((wlen - alignPad work_ptr) - 2304)) := by
      have hsp := region_split (a := work_base) (n1 := 2304)
        (n2 := (wlen - alignPad work_ptr) - 2304) (by omega)
      rwa [← hsum2] at hsp
    rw [hsp_wb, hsp_hp]
    framecalc using hm1
  have hm_out : (bytes cnf_ptr cnfBytes ⋆ Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
      ArrSet h0 ArrayFieldTag.all vs0 ⋆ swpSchedRegion h0 ⋆
      (Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R)) m' := by
    have hwb_sub : hp - 2304#64 = work_base := BitVec.add_sub_cancel work_base 2304#64
    rw [hwb_sub]
    have hm1' : (Spec.Internal.initStateArrsMem h0 ((wlen - alignPad work_ptr) - 2304) a ⋆
        (bytes cnf_ptr cnfBytes ⋆ array64 work_base ext0 ⋆ Eq (h0.At hp) ⋆
          (region work_ptr (alignPad work_ptr) ⋆ R))) m' := by
      dsimp only [work_base, hp]
      framecalc using hm'
    have hm2' : ((ArrSet h0 ArrayFieldTag.all vs0 ⋆
          Spec.Internal.initPad h0 ((wlen - alignPad work_ptr) - 2304)) ⋆
        (bytes cnf_ptr cnfBytes ⋆ array64 work_base ext0 ⋆ Eq (h0.At hp) ⋆
          (region work_ptr (alignPad work_ptr) ⋆ R))) m' :=
      sep_mono (fun _ hx => det_init_arrs_mem_to_arrSet a hx) hm1'
    dsimp only [Spec.Internal.initPad] at hm2'
    dsimp only [Pad]; rw [hswp_eq]
    framecalc using hm2'
  exact solve_bytes_after_init_det_wp hOk_c Pad (hParseBody Pad) (hPrep Pad) (hSearch Pad)
    hExtend hCheck hInCnf hAll0 hfit_cnf hw_fit64 hfit_w hwlen hhp_ne ⟨hAll0, hSwp0⟩ hm60 hsb0
    hmd_le hlen0 (det_init_sparse_inv_empty hsOk a) hsOk.parse_ok hsOk.j_le hsOk.drop_eq
    hcv_eq hsOk.d_cur_eq hal_eq hte_eq hpr_eq hcl hoom hinc hprob rfl rfl hreg hm_out hk

end LeanQbe.T.Examples.Kissat.DetReloc
