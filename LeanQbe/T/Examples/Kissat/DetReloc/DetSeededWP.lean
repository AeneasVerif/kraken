/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.BoundaryHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Spec.Extend
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Examples.Kissat.Proofs.Search.SeededStages
public import LeanQbe.T.Examples.Kissat.Proofs.Search.SolveBytesHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.RefLemmas
import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.ModelSound
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Det.BoundaryTactics

/-!
# Relocation-Aware Post-Init WP Adapter (`Kissat.DetReloc.DetSeededWP`)

Threads `AllDataArrsInRData ρ₁ h` cleanly through the post-`kissat_init_workspace` pipeline of
`kissat_solve_bytes_seeded` into `detExtendSpec ρ₁` (`AllDataArrsInRData ρ₁ h`) and
`detCheckModelSpec ρ₁` (`InRData ρ₁ vals_ptr valsBytes.length`). Zero `Kissat.Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.DetReloc

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Det.BoundaryKit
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
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vals, fl, ext, R, h'⟩
  exact ⟨h, vals, fl, ext, R, h'.2⟩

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
  rintro ⟨cp, ce, dp, vp, mv, ⟨⟩⟩ m Q X ⟨d, cbs, vbs, R, h'⟩
  exact ⟨d, cbs, vbs, R, h'.2⟩

/-! ## 2. Private Stage Adapters (Mirroring `SeededStages` & `SolveBytesHelpers`) -/

private theorem preprocessArrs_subset_all : preprocessArrs ⊆ ArrayFieldTag.all := by decide
private theorem searchArrs_subset_all : searchArrs ⊆ ArrayFieldTag.all := by decide

private theorem det_fullHdr_load_mv {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (h.At hp) ⋆ R) m) : loadVal m i64 hp = some h.d.mv := by
  have hsp := bytes_prefix_rw hp h.toBytes (Int.toBytes 8 h.d.mv.toInt) 8
    (by rw [FullHdr.toBytes_length]; decide) (by rw [FullHdr.toBytes_length]; decide)
    (FullHdr.slice_d_mv h)
  change (bytes hp h.toBytes ⋆ R) m at hm
  rw [hsp] at hm
  exact FC.C0Stepper.loadVal_toBytes_bv_of_bytes (fperm% hm) FC.C0Stepper.ty_bytes_le_u64_8

private theorem det_fullHdr_load64_off {h : FullHdr} {hp v : BitVec 64} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : off + 8 ≤ 1152)
    (hsl : (h.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) : loadVal m i64 (hp + BitVec.ofNat 64 off) = some v := by
  have hlen := FullHdr.toBytes_length h
  have hsp := bytes_slice_rw hp h.toBytes (Int.toBytes 8 v.toInt) off 8
    (hlen.symm ▸ hfit) (hlen.symm ▸ (by decide : 1152 ≤ 2 ^ 64)) hsl
  change (bytes hp h.toBytes ⋆ R) m at hm
  rw [hsp] at hm
  exact FC.C0Stepper.loadVal_toBytes_bv_of_bytes (fperm% hm) FC.C0Stepper.ty_bytes_le_u64_8

private theorem det_fullHdr_store64_zero {h h' : FullHdr} {hp v : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hrep : Int.toBytes 8 v.toInt ++ h.toBytes.drop 8 = h'.toBytes)
    (hm : (Eq (h.At hp) ⋆ R) m) :
    storeOk m i64 hp ∧ (Eq (h'.At hp) ⋆ R) (Mem.storeInt m hp 8 v.toInt) := by
  have hlen := FullHdr.toBytes_length h
  have hsp := bytes_prefix_rw hp h.toBytes (h.toBytes.take 8) 8
    (hlen.symm ▸ (by decide : 8 ≤ 1152)) (hlen.symm ▸ (by decide : 1152 ≤ 2 ^ 64)) rfl
  have hsp' := bytes_prefix_replace_rw hp h.toBytes (Int.toBytes 8 v.toInt) h'.toBytes 8
    (hlen.symm ▸ (by decide : 8 ≤ 1152)) (Int.toBytes_length 8 v.toInt)
    (hlen.symm ▸ (by decide : 1152 ≤ 2 ^ 64)) hrep
  have htlen : (h.toBytes.take 8).length = 8 := by
    rw [List.length_take, hlen]; rfl
  change (bytes hp h.toBytes ⋆ R) m at hm
  rw [hsp] at hm
  have hm1 : (bytes hp (h.toBytes.take 8) ⋆ (bytes (hp + 8#64) (h.toBytes.drop 8) ⋆ R)) m :=
    fperm% hm
  refine ⟨FC.C0Stepper.storeOk_of_sep hm1 htlen FC.C0Stepper.ty_bytes_le_u64_8, ?_⟩
  have hm2 := storeInt_bytes_sep hp 8 (h.toBytes.take 8)
    (bytes (hp + 8#64) (h.toBytes.drop 8) ⋆ R) m hm1 htlen v.toInt
  change (bytes hp h'.toBytes ⋆ R) _
  rw [hsp']
  exact fperm% hm2

private theorem det_fullHdr_store64_off {h h' : FullHdr} {hp v : BitVec 64} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : off + 8 ≤ 1152)
    (hrep : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : (Eq (h.At hp) ⋆ R) m) :
    storeOk m i64 (hp + BitVec.ofNat 64 off) ∧
      (Eq (h'.At hp) ⋆ R) (Mem.storeInt m (hp + BitVec.ofNat 64 off) 8 v.toInt) := by
  have hlen := FullHdr.toBytes_length h
  have hsp := bytes_slice_rw hp h.toBytes ((h.toBytes.drop off).take 8) off 8
    (hlen.symm ▸ hfit) (hlen.symm ▸ (by decide : 1152 ≤ 2 ^ 64)) rfl
  have hsp' := bytes_slice_replace_rw hp h.toBytes (Int.toBytes 8 v.toInt) h'.toBytes off 8
    (hlen.symm ▸ hfit) (Int.toBytes_length 8 v.toInt)
    (hlen.symm ▸ (by decide : 1152 ≤ 2 ^ 64)) hrep
  have htlen : ((h.toBytes.drop off).take 8).length = 8 := by
    rw [List.length_take, List.length_drop, hlen]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' hfit)
  change (bytes hp h.toBytes ⋆ R) m at hm
  rw [hsp] at hm
  have hm1 : (bytes (hp + BitVec.ofNat 64 off) ((h.toBytes.drop off).take 8) ⋆
      ((bytes hp (h.toBytes.take off) ⋆
        bytes (hp + BitVec.ofNat 64 (off + 8)) (h.toBytes.drop (off + 8))) ⋆ R)) m :=
    fperm% hm
  refine ⟨FC.C0Stepper.storeOk_of_sep hm1 htlen FC.C0Stepper.ty_bytes_le_u64_8, ?_⟩
  have hm2 := storeInt_bytes_sep (hp + BitVec.ofNat 64 off) 8 ((h.toBytes.drop off).take 8)
    ((bytes hp (h.toBytes.take off) ⋆
      bytes (hp + BitVec.ofNat 64 (off + 8)) (h.toBytes.drop (off + 8))) ⋆ R) m hm1 htlen v.toInt
  change (bytes hp h'.toBytes ⋆ R) _
  rw [hsp']
  exact fperm% hm2

private theorem pack_extraArrFrame {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    {as : List ArrayFieldTag} {Pad Core R : Mem 64 → Prop} {hp : BitVec 64} {h : FullHdr}
    {vs : ArrVals} {m : Mem 64}
    (hok : Ok hp h Pad) (hl : ArrLensOk h ArrayFieldTag.all vs)
    (hm : ((Core ⋆ (ArrSet h (ArrayFieldTag.all.filter (· ∉ as)) vs ⋆ Pad)) ⋆ R) m) :
    (Core ⋆ extraArrFrame Ok as Pad hp h ⋆ R) m :=
  sep_mono (fun _ hx => sep_mono_r (fun _ hy =>
    ⟨hok, vs, fun a ha => hl a (List.mem_filter.mp ha).1, hy⟩) hx) hm

private theorem unpack_extraArrFrame {Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop}
    {as : List ArrayFieldTag} {Pad Core R : Mem 64 → Prop} {hp : BitVec 64} {h : FullHdr}
    {m : Mem 64}
    (hm : (Core ⋆ extraArrFrame Ok as Pad hp h ⋆ R) m) :
    ∃ vs_ex, ArrLensOk h (ArrayFieldTag.all.filter (· ∉ as)) vs_ex ∧
      ((Core ⋆ (ArrSet h (ArrayFieldTag.all.filter (· ∉ as)) vs_ex ⋆ Pad)) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m12, m3, hu1, hd1, h12, h3⟩
  rcases sep_iff.mp h12 with ⟨m1, m2, hu2, hd2, h1, ⟨_, vs_ex, hl_ex, h2⟩⟩
  exact ⟨vs_ex, hl_ex, sep_iff.mpr ⟨m12, m3, hu1, hd1,
    sep_iff.mpr ⟨m1, m2, hu2, hd2, h1, h2⟩, h3⟩⟩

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
      first_red_ok := har ▸ hw.first_red_ok
      extend_len_le := hw.extend_len_le
      dense_zero := hw.dense_zero
      swp_sched_len_le := hgu ▸ hw.swp_sched_len_le }⟩

private theorem det_seeded_merge_arrs {as : List ArrayFieldTag}
    (hsub : as ⊆ ArrayFieldTag.all) (hnd : as.Nodup)
    {hp : BitVec 64} {h' : FullHdr} {ext' : List (BitVec 64)}
    {vs_ex vs' : ArrVals} {Pre R : Mem 64 → Prop} {m' : Mem 64}
    (hl_ex : ArrLensOk h' (ArrayFieldTag.all.filter (· ∉ as)) vs_ex)
    (hl' : ArrLensOk h' as vs')
    (hm : (Pre ⋆ (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
      ArrSet h' as vs' ⋆ swpSchedRegion h') ⋆
      (ArrSet h' (ArrayFieldTag.all.filter (· ∉ as)) vs_ex ⋆ R)) m') :
    let vs'' := ArrVals.ofFn fun a => if a ∈ as then vs' a else vs_ex a
    (∀ a ∈ as, vs'' a = vs' a) ∧
    ArrLensOk h' ArrayFieldTag.all vs'' ∧
    (Pre ⋆ Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
      ArrSet h' ArrayFieldTag.all vs'' ⋆ swpSchedRegion h' ⋆ R) m' := by
  intro vs''
  have heq_in : ∀ a ∈ as, vs'' a = vs' a := fun _ ha => arrVals_merge_eq_left ha
  have heq_out : ∀ a ∉ as, vs'' a = vs_ex a := fun _ ha => arrVals_merge_eq_right ha
  have hset_in : ArrSet h' as vs' = ArrSet h' as vs'' :=
    ArrSet.congr_vals fun a ha => (heq_in a ha).symm
  have hset_rest : ArrSet h' (ArrayFieldTag.all.filter (· ∉ as)) vs_ex =
      ArrSet h' (ArrayFieldTag.all.filter (· ∉ as)) vs'' := by
    refine ArrSet.congr_vals fun a ha => ?_
    exact (heq_out a (of_decide_eq_true (List.mem_filter.mp ha).2)).symm
  refine ⟨heq_in, ?_, ?_⟩
  · intro a _
    by_cases ha : a ∈ as
    · rw [heq_in a ha]; exact hl' a ha
    · rw [heq_out a ha]
      exact hl_ex a (List.mem_filter.mpr ⟨ArrayFieldTag.mem_all a, decide_eq_true ha⟩)
  · rw [hset_in, hset_rest] at hm
    rw [ArrSet.carve as hsub ArrayFieldTag.all_nodup hnd]
    fperm hm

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
      extraArrFrame Ok preprocessArrs Pad hp h1 ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m :=
    pack_extraArrFrame hok1 hl1 (by
      dsimp only [SearchPrepMem]; rw [hcomp1.swpSchedRegion_eq]; fperm hm)
  c0_hcall hPrep
  refine ⟨shiftDownCnf cnf, h1, ext1, vs1, bytes cnf_ptr cnfBytes ⋆ R,
    hm61, hb1, arrLensOk_subset preprocessArrs_subset_all hl1, hsp1, hlvl1, hm_prep, ?_⟩
  intro r h2 ext2 vs2 m2 hm62 hcomp2 hb2 hl2 hr _ h20 h1p h10 hm2
  have hok2 : Ok hp h2 Pad := hOk hp h1 h2 Pad hcomp2 hok1
  obtain ⟨vs_ex, hl_ex, hm2_raw⟩ := unpack_extraArrFrame hm2
  have hm2' : (bytes cnf_ptr cnfBytes ⋆ (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) ext2 ⋆
      ArrSet h2 preprocessArrs vs2 ⋆ swpSchedRegion h2) ⋆
      (ArrSet h2 (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆ (Pad ⋆ R))) m2 := by
    dsimp only [SearchPrepMem] at hm2_raw; fperm hm2_raw
  obtain ⟨heq_in, hl2', hm2''⟩ :=
    det_seeded_merge_arrs preprocessArrs_subset_all preprocessArrs_nodup hl_ex hl2 hm2'
  rw [(hcomp1.trans hcomp2).swpSchedRegion_eq] at hm2''
  exact hk r h2 ext2 _ m2 hok2 hm62 (hcomp1.trans hcomp2) hb2 hl2' hr h20
    (fun eq1 => ⟨det_searchSparseInv_congr_prep heq_in (h1p eq1).1, (h1p eq1).2⟩) h10 hm2''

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
      extraArrFrame Ok searchArrs Pad hp h2 ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m :=
    pack_extraArrFrame hok2 hl2 (by
      dsimp only [SearchMem]; rw [hcomp2.swpSchedRegion_eq]; fperm hm)
  c0_hcall hSearch
  refine ⟨shiftDownCnf cnf, h2, ext2, vs2, bytes cnf_ptr cnfBytes ⋆ R,
    hm62, hb2, arrLensOk_subset searchArrs_subset_all hl2, hsp2, hlvl2, hm_s, ?_⟩
  intro r h3 ext3 vs3 m3 hm63 hcomp3 hb3 hl3 hr h20 h10 hm3
  obtain ⟨vs_ex, hl_ex, hm3_raw⟩ := unpack_extraArrFrame hm3
  have hm3' : (bytes cnf_ptr cnfBytes ⋆ (Eq (h3.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆
      ArrSet h3 searchArrs vs3 ⋆ swpSchedRegion h3) ⋆
      (ArrSet h3 (ArrayFieldTag.all.filter (· ∉ searchArrs)) vs_ex ⋆ (Pad ⋆ R))) m3 := by
    dsimp only [SearchMem] at hm3_raw; fperm hm3_raw
  obtain ⟨_, hl3', hm3''⟩ :=
    det_seeded_merge_arrs searchArrs_subset_all searchArrs_nodup hl_ex hl3 hm3'
  rw [(hcomp2.trans hcomp3).swpSchedRegion_eq] at hm3''
  exact hk r h3 ext3 _ m3 hm63 (hcomp2.trans hcomp3) hb3 hl3' hr h20 h10 hm3''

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
  dsimp only [solveBytesL30Expr]
  fguard_split heq10 hne10
  · have hok_ext : ExtendStackOk h1 vs1.values vs1.flags vs1.extend_stk :=
      { vals_len := hl1 .values (ArrayFieldTag.mem_all _)
        fl_len := hl1 .flags (ArrayFieldTag.mem_all _)
        ext_len := hl1 .extend_stk (ArrayFieldTag.mem_all _)
        el_le := h10 heq10
        mv_bound := Nat.lt_trans hb1.dense.max_vars_lt (by decide)
        ec_bound := Nat.lt_trans hb1.extend_cap_lt (by decide) }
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
      dsimp only [arrAtom, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get] at hm
      fperm hm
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
    have hm2_all : (Eq (h1.At hp) ⋆ (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
        ArrSet h1 ArrayFieldTag.all vs2 ⋆ Pad ⋆
        region work_ptr (alignPad work_ptr) ⋆ R)) m2 := by
      rw [ArrSet.carve [.values, .flags, .extend_stk]
        (by decide : [.values, .flags, .extend_stk] ⊆ ArrayFieldTag.all)
        ArrayFieldTag.all_nodup
        (by decide : ([.values, .flags, .extend_stk] : List ArrayFieldTag).Nodup)]
      rw [← hrest_eq, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp]
      dsimp only [arrAtom, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get, vs2,
        ArrVals.set, hp]
      fperm hm2
    clear hm2
    let h_mv0 := h1.set_d_mv h0.d.mv
    let h_mv := h_mv0.set_bva_cap (h1.max_vars - h0.d.mv)
    have hst1 := det_fullHdr_store64_zero (FullHdr.set_d_mv_toBytes h1 h0.d.mv) hm2_all
    refine FC.C0Stepper.wp_store_bits_of _ _ _ 64 8 _ _ _ _ rfl hst1.1 ?_
    dsimp only [Arg.val]
    fsteps_straight
    have hld1 := det_fullHdr_load64_off (off := 768) (by decide) (FullHdr.slice_max_vars h_mv0)
      hst1.2
    refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ hld1 ?_
    fsteps_straight
    have hst2 := det_fullHdr_store64_off (off := 784) (by decide)
      (FullHdr.set_bva_cap_toBytes h_mv0 (h1.max_vars - h0.d.mv)) hst1.2
    refine FC.C0Stepper.wp_store_bits_of _ _ _ 64 8 _ _ _ _ rfl hst2.1 ?_
    change wp _ _ _ _ ((m2.storeInt hp 8 h0.d.mv.toInt).storeInt (hp + 784#64) 8
      (h1.max_vars - h0.d.mv).toInt)
    have hm_mv := hst2.2
    have hvl2 : vs2.values.length = expectedArrLen h1 .values :=
      hl2 .values (ArrayFieldTag.mem_all _)
    fguard_split hsh0 hsh_ne
    · fsteps_straight
      have hld2 := det_fullHdr_load64_off (v := h1.values) (off := 64) (by decide)
        (FullHdr.slice_values h_mv) hm_mv
      refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ hld2 ?_
      have hvals_raw_le : vs2.values.length ≤ 2 ^ 64 := by
        rw [hvl2]; change 2 * h1.max_vars.toNat ≤ 2 ^ 64
        exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt hb1.dense.max_vars_lt)) (by decide)
      have hvals_ge : 2 * h0.d.mv.toNat ≤ (vs2.values.map UInt8.ofBitVec).length := by
        rw [List.length_map, hvl2]
        have hmx_eq : h1.max_vars.toNat = h0.max_vars.toNat :=
          congrArg BitVec.toNat hc1.max_vars_eq
        change 2 * h0.d.mv.toNat ≤ 2 * h1.max_vars.toNat
        rw [hmx_eq, ← hb0.bva_sum]
        exact Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
      have hvals_le : (vs2.values.map UInt8.ofBitVec).length ≤ 2 ^ 64 := by
        rw [List.length_map]; exact hvals_raw_le
      have hvals_rdata : InRData ρ₁ h1.values (vs2.values.map UInt8.ofBitVec).length := by
        have hin := hAll1 .values
        change InRData ρ₁ h1.values (expectedArrLen h1 .values * 1) at hin
        rw [Nat.mul_one] at hin
        rw [List.length_map, hvl2]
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
        rw [ArrSet.extract_filter (ArrayFieldTag.mem_all .values) ArrayFieldTag.all_nodup] at hm_mv
        have hm_pre : (Eq (h_mv.At hp) ⋆ (arrAtom h1 .values vs2 ⋆
            (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
              ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
              Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R))) _ := fperm% hm_mv
        have hm' := sep_mono2 hhdr_split
          (P2' := bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆ _)
          (fun _ hv => sep_mono hval_b hv) _ hm_pre
        exact fperm% hm'
      intro rchk d' m_chk hrchk hm_chk
      have hval_load :
          loadVal m_chk i64
            (work_ptr + BitVec.ofNat 64 (alignPad work_ptr + 2368)) = some h1.values := by
        have hFc : (cell64 (hp + 64#64) h1.values ⋆ (bytes cnf_ptr cnfBytes ⋆ Eq (d'.At hp) ⋆
            bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆ region (hp + 32#64) 32 ⋆
            region (hp + 72#64) 1080 ⋆ array64 (hp - 2304#64) ext1 ⋆
            ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
            Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R)) m_chk := fperm% hm_chk
        have ha_eq : hp + 64#64 = work_ptr + BitVec.ofNat 64 (alignPad work_ptr + 2368) := by
          dsimp only [hp, fullM6ExtBytes]
          rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        rw [← ha_eq]; exact loadVal_cell64 hFc
      have hm_chk_reg : (bytes cnf_ptr cnfBytes ⋆ Eq (d'.At hp) ⋆
          region (hp + 32#64) 1120 ⋆ bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆
          array64 (hp - 2304#64) ext1 ⋆
          ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
          Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R) m_chk := by
        have hc8 : ∀ mc, cell64 (hp + 64#64) h1.values mc → region (hp + 64#64) 8 mc :=
          fun _ h => Int.toBytes_length 8 h1.values.toInt ▸ bytes_to_region h
        have hsp1 := region_split (a := hp + 32#64) (n1 := 40) (n2 := 1080) (by decide)
        have hsp2 := region_split (a := hp + 32#64) (n1 := 32) (n2 := 8) (by decide)
        rw [show (40 + 1080 : Nat) = 1120 from rfl,
          show (hp + 32#64) + BitVec.ofNat 64 40 = hp + 72#64 by rw [BitVec.add_assoc]; rfl] at hsp1
        rw [show (32 + 8 : Nat) = 40 from rfl,
          show (hp + 32#64) + BitVec.ofNat 64 32 = hp + 64#64 by rw [BitVec.add_assoc]; rfl] at hsp2
        rw [hsp1, hsp2]
        have hm1 : (cell64 (hp + 64#64) h1.values ⋆ (bytes cnf_ptr cnfBytes ⋆ Eq (d'.At hp) ⋆
            region (hp + 32#64) 32 ⋆ region (hp + 72#64) 1080 ⋆
            bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆ array64 (hp - 2304#64) ext1 ⋆
            ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
            Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R)) m_chk := fperm% hm_chk
        exact fperm% (sep_mono hc8 hm1)
      have hm_reg : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m_chk :=
        restore_work_region_from_vals hwlen hfit_w hmd0 hm61 hc1 hb1 hl2 hreg hm_chk_reg
      refine wp_join_state (fun rv : BitVec 64 => (rv, ()))
        (fun rv m'' => m'' = m_chk ∧ (rv = 0#64 ∨ (rv = 10#64 ∧ rchk = 1#64))) ?_ ?_
      · intro _ rv m'' ⟨hm'', hrv⟩
        rw [hm'']; fsteps_straight
        rcases hrv with rfl | ⟨rfl, hrchk1⟩
        · exact hk 0#64 m_chk (.inl rfl) (fun h => absurd h (by decide))
            (fun _ h => absurd h (by decide)) hm_reg
        · refine hk 10#64 m_chk (.inr (.inl rfl)) (fun h => absurd h (by decide))
            (fun _ _ => ⟨?_, ⟨h1.values, hval_load, hvals_rdata.1⟩⟩) hm_reg
          have hrun : Spec.Dimacs.runKissatCheckModel cnfBytes
              (vs2.values.map UInt8.ofBitVec) h_mv.d.mv.toNat = true := by
            dsimp only [h_mv, h_mv0] at *
            by_cases ht : Spec.Dimacs.runKissatCheckModel cnfBytes
                (vs2.values.map UInt8.ofBitVec) h0.d.mv.toNat = true
            · exact ht
            · rw [hrchk1, ite_eq_right_of_eq_false _ _ (eq_false ht)] at hrchk
              exact absurd hrchk (by decide)
          obtain ⟨cnf', _mv', hpd', _hcm, _hnu, α, hsat'⟩ :=
            Proofs.Dimacs.runKissatCheckModel_sound hrun
          exact ⟨cnf', α, hpd', hsat'⟩
      · intro _ hJ
        fguard_split hr1 _
        · fsteps_straight; exact hJ 10#64 m_chk ⟨rfl, .inr ⟨rfl, hr1⟩⟩
        · fsteps_straight; exact hJ 0#64 m_chk ⟨rfl, .inl rfl⟩
    · fsteps_straight
      refine hk 10#64 _ (.inr (.inl rfl)) (fun h => absurd h (by decide))
        (fun hs0 _ => False.elim (hsh_ne hs0)) ?_
      exact restore_work_region_from_hdr (hh := h_mv)
        hwlen hfit_w hmd0 hm61 hc1 hb1 hl2 hreg (fperm% hm_mv)
  · fsteps_straight
    exact hk r m hr
      (fun eq20 =>
        ⟨cnf, hparse, Ref.shiftDownCnf_unsat (parseDimacs_cnfVarsPos hparse) (h20 eq20)⟩)
      (fun _ h10 => absurd h10 hne10)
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
  dsimp only [solveBytesPostPrepExpr]
  fguard_split heq10 hne10
  · fsteps_straight
    exact hJ 10#64 m2 ⟨h2, ext2, vs2, hm62, hcomp2, hb2, hl2, .inr (.inl rfl),
      fun h => absurd h (by decide), fun _ => h10_2 heq10, hm2⟩
  · refine wp_join_state (fun rv : BitVec 64 => (rv, ()))
      (detL30Inv cnf_ptr work_ptr cnfBytes h0 cnf Pad R) ?_ ?_
    · intro _ rv m_j hm_j
      fsteps_straight; exact hJ rv m_j hm_j
    · intro _ hJsub
      fguard_split hne0 heq0
      · have heq1 : pp = 1#64 := by
          rcases hpp with rfl | rfl | rfl | rfl
          · exact absurd rfl hne0
          · rfl
          · exact absurd rfl hne10
          · exact absurd rfl hne20
        obtain ⟨hsp2, hlvl2⟩ := h1_2 heq1
        let h2_rng := h2.set_rng_state (seed &&& 4294967295#64)
        have hv_rng : searchView h2_rng = searchView h2 := rfl
        have hb2r := searchHdrBounds_of_view hv_rng hb2
        have hl2r := arrLensOk_of_cfgEq rfl hl2
        have hsp2r := searchSparseInv_of_view hv_rng hsp2
        have hcr : CompactCfgCompat h0 h2_rng := hcomp2.trans (.of_cfgEq rfl)
        have hok2r : Ok hp h2_rng Pad := hOk hp h2 h2_rng Pad (.of_cfgEq rfl) hok2
        fsteps_straight
        have hst := det_fullHdr_store64_off (off := 944) (by decide)
          (FullHdr.set_rng_state_toBytes h2 (seed &&& 4294967295#64)) (fperm% hm2)
        refine FC.C0Stepper.wp_store_bits_of _ _ _ 64 8 _ _ _ _ rfl hst.1 ?_
        dsimp only [Arg.val]
        have hm2r : (bytes cnf_ptr cnfBytes ⋆ Eq (h2_rng.At hp) ⋆ array64 (hp - 2304#64) ext2 ⋆
            ArrSet h2_rng ArrayFieldTag.all vs2 ⋆ swpSchedRegion h0 ⋆
            (Pad ⋆ (region work_ptr (alignPad work_ptr) ⋆ R)))
            (m2.storeInt (hp + 944#64) 8 (seed &&& 4294967295#64).toInt) := by
          rw [← ArrSet.congr_hdr (h := h2) (h' := h2_rng) rfl]; exact fperm% hst.2
        refine det_seeded_call_search hOk Pad hSearch (cnf_ptr := cnf_ptr)
          (cnfBytes := cnfBytes) (R := region work_ptr (alignPad work_ptr) ⋆ R)
          hok2r hm62 hcr hb2r hl2r hsp2r hlvl2 hm2r
          fun rs h3 ext3 vs3 m3 hm63 hcomp3 hb3 hl3 hrs h20_3 h10_3 hm3 => ?_
        fsteps_straight
        exact hJsub rs m3 ⟨h3, ext3, vs3, hm63, hcomp3, hb3, hl3, hrs, h20_3, h10_3, fperm% hm3⟩
      · fsteps_straight
        exact hJsub 0#64 m2 ⟨h2, ext2, vs2, hm62, hcomp2, hb2, hl2, .inl rfl,
          fun h => absurd h (by decide), fun h => absurd h (by decide), hm2⟩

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
  dsimp only [solveBytesPostParseExpr]
  refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ (det_fullHdr_load_mv (hp := hp) (fperm% hm1)) ?_
  refine det_seeded_call_preprocess hOk Pad hPrep (R := region work_ptr (alignPad work_ptr) ⋆ R)
    hok1 hm61 hcomp1 hb1 hl1 hsp1 hlvl1 (fperm% hm1)
    fun pp h2 ext2 vs2 m2 hok2 hm62 hcomp2 hb2 hl2 hpp h20_2 h1_2 h10_2 hm2 => ?_
  fguard_split heq20 hne20
  · fsteps_straight
    refine hk 20#64 m2 (.inr (.inr rfl))
      (fun _ => ⟨cnf, hparse,
        Ref.shiftDownCnf_unsat (parseDimacs_cnfVarsPos hparse) (h20_2 heq20)⟩)
      (fun _ h10 => absurd h10 (by decide)) ?_
    exact restore_work_region_from_hdr (Pad := swpSchedRegion h0 ⋆ Pad) hwlen hfit_w hmd0 hm62
      hcomp2 hb2 hl2 (fun mb hmb => hreg mb (fperm% hmb)) (fperm% hm2)
  · refine wp_join_state (fun rv : BitVec 64 => (rv, ()))
      (detL30Inv cnf_ptr work_ptr cnfBytes h0 cnf Pad R) ?_ ?_
    · intro _ rv m_j h_j
      rcases h_j with ⟨h3, ext3, vs3, ha⟩
      rw [hmv_eq]
      exact solve_bytes_l30_det_wp (Pad := swpSchedRegion h0 ⋆ Pad) hExtend hCheck hAll0
        hfit_cnf hw_fit64 hfit_w hwlen hmd0 hb0 hparse ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1
        ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1
        (fun mb hmb => hreg mb (fperm% hmb)) (fperm% ha.2.2.2.2.2.2.2) hk
    · intro J hJ
      exact solve_bytes_post_prep_det_wp hOk Pad hSearch hok2 hm62 hcomp2 hb2 hl2 hpp
        hne20 h1_2 h10_2 (fperm% hm2) hJ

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
  dsimp only [solveBytesAfterInitExpr]
  fguard
  rw [ArrSet.carve preprocessArrs preprocessArrs_subset_all
    ArrayFieldTag.all_nodup preprocessArrs_nodup] at hm'
  have hm_pb : ((bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h0 ext0 vs0) ⋆
      extraArrFrame Ok preprocessArrs Pad hp h0 ⋆
      (region work_ptr (alignPad work_ptr) ⋆ R)) m' :=
    pack_extraArrFrame hok0 hl0 (by dsimp only [SearchPrepMem, hp]; fperm hm')
  c0_hcall hParseBody
  refine ⟨h0, ext0, vs0, cnf_ptr, cnfBytes, j, region work_ptr (alignPad work_ptr) ⋆ R,
    hInCnf, rfl, hfit_cnf, hj, hdrop ▸ hph0, hcv0, hdcur0, hlvl0, hte0, hpr0, halen0, hoom0,
    hprob0, hinc0, hvals0, hwvec0, hm60, hb0,
    arrLensOk_subset preprocessArrs_subset_all hl0, hsp0,
    fperm% hm_pb, ?_⟩
  intro pb h1 ext1 vs1 m1 hm61 hce1 hb1 hl1 hpb hfl1 hoom1 hprob1 h20_1 h1_1 hunit_1 hm1
  have hcomp1 : CompactCfgCompat h0 h1 := .of_cfgEq hce1
  have hok1 : Ok hp h1 Pad := hOk hp h0 h1 Pad hcomp1 hok0
  obtain ⟨vs_ex, hl_ex, hm1_raw⟩ :=
    unpack_extraArrFrame (Core := bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h1 ext1 vs1) hm1
  have hm1' : (bytes cnf_ptr cnfBytes ⋆ (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
      ArrSet h1 preprocessArrs vs1 ⋆ swpSchedRegion h1) ⋆
      (ArrSet h1 (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs_ex ⋆
        (Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R))) m1 := by
    dsimp only [SearchPrepMem] at hm1_raw; fperm hm1_raw
  obtain ⟨heq_in1, hl1', hm1_all⟩ :=
    det_seeded_merge_arrs preprocessArrs_subset_all preprocessArrs_nodup
      (Pre := bytes cnf_ptr cnfBytes) hl_ex hl1 hm1'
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
      rw [hvals0, List.take_replicate,
        Nat.min_eq_left (Nat.mul_le_mul_left 2 (hb0.bva_sum ▸ Nat.le_add_right _ _))]
    apply hunit_1
    rw [htake, hmv_eq, hnc_eq, hrest_eq]
    exact hu
  fguard_split hne1 heq1
  · fsteps_straight
    have hpb' : pb = 0#64 ∨ pb = 10#64 ∨ pb = 20#64 := by
      rcases hpb with rfl | rfl | rfl
      · exact .inl rfl
      · exact absurd rfl hne1
      · exact .inr (.inr rfl)
    refine hk pb m1 hpb' h20_1 hunit_force (fun _ h10 => ?_) ?_
    · rcases hpb with rfl | rfl | rfl
      · exact absurd h10 (by decide)
      · exact absurd rfl hne1
      · exact absurd h10 (by decide)
    · exact restore_work_region_from_hdr (Pad := swpSchedRegion h0 ⋆ Pad) hwlen hfit_w hmd0
        hm61 hcomp1 hb1 hl1' (fun mb hmb => hreg mb (fperm% hmb)) (fperm% hm1_all)
  · have hno_unit : Solver.UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → False :=
      fun huf => by
        have h20 := hunit_force huf
        rw [heq1] at h20
        exact absurd h20 (by decide)
    obtain ⟨cnf, hparse, hsp1, hlvl1⟩ := h1_1 heq1
    have hsp1' := det_searchSparseInv_congr_prep heq_in1 hsp1
    have hmv_eq : h1.d.mv = h0.d.mv := congrArg FullHdrCfg.mv hce1
    exact solve_bytes_post_parse_det_wp hOk Pad hPrep hSearch hExtend hCheck hAll0 hfit_cnf
      hw_fit64 hfit_w hwlen hmd0 hb0 hparse hmv_eq hok1 hm61 hcomp1 hb1 hl1' hsp1' hlvl1 hreg
      (fperm% hm1_all)
      (fun r' m'' hr' h20' h10' hm'' =>
        hk r' m'' hr' h20' (fun huf => False.elim (hno_unit huf)) h10' hm'')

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

private theorem getElem?_replicate_getD_self {α : Type _} (n : Nat) (v : α) (i : Nat) :
    (List.replicate n v)[i]?.getD v = v := by
  rw [List.getElem?_replicate]
  by_cases h : i < n
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h]; rfl

private theorem nat_mul_right_comm_2_4 (n : Nat) : 2 * n * 4 = 8 * n := by
  rw [Nat.mul_right_comm]

private theorem nat_mul_right_comm_4_4 (n : Nat) : 4 * n * 4 = 16 * n := by
  rw [Nat.mul_right_comm]

private theorem nat_mul_right_comm_3_4 (n : Nat) : 3 * n * 4 = 12 * n := by
  rw [Nat.mul_right_comm]

private theorem det_init_arrs_mem_to_arrSet {hd : FullHdr} {avail : Nat}
    (a : Spec.Internal.InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
      hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
    {m : Mem 64} (hm : Spec.Internal.initStateArrsMem hd avail a m) :
    (ArrSet hd ArrayFieldTag.all (detInitVsOfDynArrs hd a) ⋆ Spec.Internal.initPad hd avail) m := by
  dsimp only [Spec.Internal.initStateArrsMem, Spec.Internal.initZeroedPart1Arrs,
    Spec.Internal.initZeroedPart2Arrs, Spec.Internal.initDynArrsMem] at hm
  dsimp only [ArrSet, ArrayFieldTag.all, ArrayFieldTag.coreArrays, ArrayFieldTag.scratchArrays,
    List.cons_append, List.nil_append]
  dsimp only [List.map, ArrSet.sepL]
  dsimp only [arrAtom, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get, detInitVsOfDynArrs]
  rw [sep_emp]
  rw [array64_eq_array, array64_eq_array] at hm ⊢
  fperm hm

private theorem det_init_arr_regions_to_init_regs {hd : FullHdr} {avail : Nat}
    (hmd : hd.min_depth.toNat = Spec.Internal.fullMinDepthOf hd.max_vars.toNat)
    {m : Mem 64}
    (hm : (ArrRegionSet hd ArrayFieldTag.all ⋆ Spec.Internal.initPad hd avail) m) :
    Proofs.Internal.initArrsRegionsMem hd avail m := by
  dsimp only [ArrRegionSet, ArrayFieldTag.all, ArrayFieldTag.coreArrays,
    ArrayFieldTag.scratchArrays, List.cons_append, List.nil_append] at hm
  dsimp only [List.map, ArrSet.sepL] at hm
  dsimp only [expectedArrLen, ArrayFieldTag.ptr, ArrayFieldTag.elemTy,
    Ty.bytes, Ty.size, i8, i32, i64] at hm
  rw [sep_emp] at hm
  simp only [hmd, show (8 + 7) / 8 = 1 from rfl, show (32 + 7) / 8 = 4 from rfl,
    show (64 + 7) / 8 = 8 from rfl, Nat.mul_one,
    nat_mul_right_comm_2_4, nat_mul_right_comm_4_4, nat_mul_right_comm_3_4,
    show 64 * 4 = 256 from rfl, show 16 * 4 = 64 from rfl,
    Nat.mul_comm hd.max_vars.toNat 4, Nat.mul_comm hd.max_vars.toNat 8,
    Nat.mul_comm (hd.max_vars.toNat + 1) 4, Nat.mul_comm hd.arena_cap.toNat 4,
    Nat.mul_comm hd.wcap.toNat 4, Nat.mul_comm hd.red_cap.toNat 4,
    Nat.mul_comm hd.extend_cap.toNat 4, Nat.mul_comm hd.scratch_cap.toNat 4] at hm
  dsimp only [Proofs.Internal.initArrsRegionsMem, Spec.Internal.initPad] at hm ⊢
  fperm hm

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
  have hal : h0.arena_len = 0#64 := by rw [← hh]; rfl
  have hwl : h0.wlen = 1#64 := by rw [← hh]; rfl
  have hte : h0.trail_end = 0#64 := by rw [← hh]; rfl
  have hcl : h0.cur_level = 0#64 := by rw [← hh]; rfl
  have hinc : h0.inconsistent = 0#64 := by rw [← hh]; rfl
  have hdm : h0.dense_mode = 0#64 := by rw [← hh]; rfl
  have hex : h0.extend_len = 0#64 := by rw [← hh]; rfl
  have hal0 : h0.arena_len.toNat = 0 := congrArg BitVec.toNat hal
  have hwl1 : h0.wlen.toNat = 1 := congrArg BitVec.toNat hwl
  have hte0 : h0.trail_end.toNat = 0 := congrArg BitVec.toNat hte
  have hcl0 : h0.cur_level.toNat = 0 := congrArg BitVec.toNat hcl
  have hrefs : arenaClauseRefs vs0.arena h0.arena_len.toNat = [] := by rw [hal0]; rfl
  have hw0 : ∀ l, watchOff vs0.watch_vec l = 0 ∧ watchSize vs0.watch_vec l = 0 := fun l =>
    ⟨by dsimp only [watchOff, vs0, detInitVsOfDynArrs]; rw [getElem?_replicate_getD_self]; rfl,
     by dsimp only [watchSize, vs0, detInitVsOfDynArrs]; rw [getElem?_replicate_getD_self]; rfl⟩
  have hval0 : ∀ l, vs0.values[l]?.getD 0#8 = 0#8 :=
    fun l => getElem?_replicate_getD_self (2 * h0.max_vars.toNat) 0#8 l
  have hft0 : ∀ L, (if L = 0 then 0 else (vs0.frame_trail[L]?.getD 0#32).toNat) = 0 := fun L => by
    by_cases h : L = 0
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; dsimp only [vs0, detInitVsOfDynArrs]
      rw [getElem?_replicate_getD_self]; rfl
  have hno_te : ∀ {i}, i < h0.trail_end.toNat → False := fun hi =>
    Nat.not_lt_zero _ (hte0 ▸ hi)
  have hno_cl : ∀ {L}, 1 ≤ L → L ≤ h0.cur_level.toNat → False := fun h1 hL =>
    Nat.not_lt_zero _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans h1 (hcl0 ▸ hL)))
  have hlay : WatchStackLayout h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk :=
    { bounds := fun l _ => by rw [hwl1, (hw0 l).1, (hw0 l).2]; exact Nat.zero_le 1
      pos_off := fun l _ h => False.elim (Nat.lt_irrefl 0 ((hw0 l).2 ▸ h))
      disjoint := fun l1 _ _ _ _ h => False.elim (Nat.lt_irrefl 0 ((hw0 l1).2 ▸ h))
      no_sentinel := fun l _ _ h => False.elim (Nat.not_lt_zero _ ((hw0 l).2 ▸ h)) }
  have hwat : DenseWatchLargeOk h0 vs0 := fun _ l _ => by
    dsimp only [Spec.Arena.arenaWatchLargePairsOk]
    rw [(hw0 l).2]
    exact ⟨List.nodup_nil, fun _ hm => nomatch hm⟩
  have hcw : CoreWitnessInv (shiftDownCnf CNF.empty) [] h0 vs0 :=
    { ext_sound := ⟨fun _ h => by simp only [List.not_mem_nil] at h,
        fun hu =>
          absurd ((Ref.cnf_sat_cnfOfClauses_iff (fun _ => true) []).mpr fun _ hc => nomatch hc)
            ((Std.Internal.Sat.CNF.unsat_iff_not_sat.mp hu) (fun _ => true))⟩
      inconsistent_sound := fun h => absurd hinc h
      arena :=
        { len_ok := Or.inl hal0
          refs_wf := fun _ h => nomatch (hrefs ▸ h)
          shrk_term := fun _ h => nomatch (hrefs ▸ h)
          lits_lt := fun _ h => nomatch (hrefs ▸ h)
          entails := fun _ h => nomatch (hrefs ▸ h) }
      watches := by
        dsimp only [ModeWatchesInv]; rw [ite_eq_left hdm]
        exact ⟨hlay, fun l _ => by rw [(hw0 l).2]; exact .empty⟩
      cur_level_le := by rw [hcl0, hte0]; exact Nat.le_refl 0
      trail_lits_lt := fun _ hi => False.elim (hno_te hi)
      trail_vars_nodup := fun _ _ hi => False.elim (hno_te hi)
      vals_domain := fun l _ => Or.inl (hval0 l)
      vals_neg_iff := fun l _ =>
        ⟨fun h => absurd (hval0 l ▸ h) (by decide),
         fun h => absurd (hval0 (l ^^^ 1) ▸ h) (by decide)⟩
      trail_vals_true := fun _ hi => False.elim (hno_te hi)
      vals_pos_on_trail := fun l _ h1 _ => absurd (hval0 l ▸ h1) (by decide)
      vals_lvl_le := fun l _ h1 => absurd (hval0 l ▸ h1) (by decide)
      dec_earliest := fun _ _ hi => False.elim (hno_te hi)
      levels_inhabited := fun _ h1 hL => False.elim (hno_cl h1 hL)
      vals_level0_sound := fun l _ h1 => absurd (hval0 l ▸ h1) (by decide)
      trail_pos_inv := fun _ hi => False.elim (hno_te hi)
      vals_level0_rsn_none := fun l _ h1 => absurd (hval0 l ▸ h1) (by decide)
      frame_trail_lt := fun L hL => by
        have hLz : L = 0 := Nat.le_zero.mp (hcl0 ▸ hL)
        subst hLz; rw [hte0]; exact Nat.le_refl 0
      frame_trail_mono := fun L1 L2 _ _ => by rw [hft0 L1, hft0 L2]; exact Nat.le_refl 0
      frame_trail_before_lt := fun _ h1 hL => False.elim (hno_cl h1 hL)
      reason_inv := fun _ hi => False.elim (hno_te hi)
      reason_lit_mem := fun _ hi => False.elim (hno_te hi)
      srch_ok := fun _ h => nomatch (hrefs ▸ h) }
  refine ⟨[],
    { witness := hcw
      watch_ok := hwat
      frame_dec_ok := searchFrameDecOk_of_zero hcl _
      marks_clear :=
        ⟨fun v _ => getElem?_replicate_getD_self h0.max_vars.toNat 0#8 v,
         fun l _ => getElem?_replicate_getD_self (2 * h0.max_vars.toNat) 0#8 l⟩
      arena_nodup := fun _ h => nomatch (hrefs ▸ h)
      last_learned := fun i _ => Or.inl (getElem?_replicate_getD_self 16 0xFFFFFFFF#32 i)
      first_red_ok := Or.inl (by rw [← hh]; rfl)
      extend_len_le := by rw [hex]; exact Nat.zero_le _
      dense_zero := hdm
      swp_sched_len_le := by
        have h23 : (List.replicate 64 (0#32 : BitVec 32))[23]? = some 0#32 := rfl
        change (((List.replicate 64 (0#32 : BitVec 32))[23]?.getD 0#32).toNat ≤ _)
        rw [h23]; exact Nat.zero_le _ }⟩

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
    have hlt1 : alignPad work_ptr < 2 ^ 64 := Nat.lt_trans (alignPad_lt8 work_ptr) (by decide)
    have hlt2 : work_ptr.toNat + alignPad work_ptr < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hfit_w _) hw_fit64
    dsimp only [work_base]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  have h2304_le : 2304 ≤ wlen - alignPad work_ptr := Nat.le_trans (by decide) hav3456
  have hhp_to : hp.toNat = work_base.toNat + 2304 := by
    have hwb_add : work_base.toNat + (wlen - alignPad work_ptr) = work_ptr.toNat + wlen := by
      rw [hwb_to, Nat.add_assoc, Nat.add_sub_cancel' hfit_w]
    have hlt : work_base.toNat + 2304 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left h2304_le _) (hwb_add ▸ hw_fit64)
    dsimp only [hp]; change (work_base + 2304#64).toNat = _
    rw [BitVec.toNat_add, show (2304#64 : BitVec 64).toNat = 2304 from rfl, Nat.mod_eq_of_lt hlt]
  have hhp_ne : hp ≠ 0#64 := fun hz => by
    have h0' : (0#64 : BitVec 64).toNat = work_base.toNat + 2304 := hz ▸ hhp_to
    exact Nat.succ_ne_zero _ h0'.symm
  have hm60 : M6Geom hp ext0 :=
    { cfg := hhp_to.symm ▸ Nat.le_add_left 2304 _
      len := hext0 }
  have hh := hsOk.header_eq
  have hpt := hsOk.ptrs_eq
  have hcv_eq : h0.cur_vars = h0.d.mv := by rw [← hh]; rfl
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
    have hlt := Nat.lt_of_le_of_lt (Proofs.Internal.fullMinDepthOf_le h0.max_vars.toNat)
      (by decide : 1000 < 2 ^ 64)
    rw [← hpt]; dsimp only [Spec.Internal.initPtrsUpd]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hmd_le : h0.min_depth.toNat ≤ 1000 :=
    hmd_eq.symm ▸ Proofs.Internal.fullMinDepthOf_le _
  have hsb0 : SearchHdrBounds h0 :=
    { dense :=
        { max_vars_lt := hsOk.max_vars_lt
          arena_cap_lt := hsOk.arena_cap_lt
          wcap_lt := hsOk.wcap_lt
          cur_vars_le := hcv_eq.symm ▸ hsOk.max_vars_eq.symm ▸ Nat.le_add_right _ _
          arena_len_le := by rw [hal_eq]; exact Nat.zero_le _
          wlen_le := by rw [hwl_eq]; exact hsOk.wcap_pos
          trail_end_le := by rw [hte_eq]; exact Nat.zero_le _
          propagated_le := by rw [hpr_eq]; exact Nat.zero_le _ }
      tmp_len_le := by rw [htmp_eq]; exact Nat.zero_le _
      min_clr_len_le := by rw [hmclr_eq]; exact Nat.zero_le _
      mv_lt := hsOk.mv_lt
      nc_lt := hsOk.nc_lt
      bva_sum := hsOk.max_vars_eq.symm
      delayed_cap_lt := hsOk.delayed_cap_lt
      red_cap_lt := hsOk.red_cap_lt
      extend_cap_lt := hsOk.extend_cap_lt
      scratch_cap_lt := hsOk.scratch_cap_lt }
  have hlen0 : ArrLensOk h0 ArrayFieldTag.all vs0 := fun t _ => by
    change (Spec.ArrVals.get vs0 t).length = Spec.Dense.expectedArrLen h0 t
    have ha := a.ok
    cases t <;> first
      | exact List.length_replicate
      | exact (List.length_map _).trans List.length_range
      | exact List.length_replicate.trans (congrArg (2 * ·) hmd_eq.symm)
      | exact ha.1 | exact ha.2.1 | exact ha.2.2.1 | exact ha.2.2.2.1 | exact ha.2.2.2.2.1
      | exact ha.2.2.2.2.2.1 | exact ha.2.2.2.2.2.2.1 | exact ha.2.2.2.2.2.2.2.1
      | exact ha.2.2.2.2.2.2.2.2.1 | exact ha.2.2.2.2.2.2.2.2.2.1
      | exact ha.2.2.2.2.2.2.2.2.2.2.1 | exact ha.2.2.2.2.2.2.2.2.2.2.2.1
      | exact ha.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact ha.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hswp_eq : swpSchedRegion h0 =
      region (h0.last_learned + 64#64) (Spec.Internal.u32FullBytes mx0) := by
    dsimp only [swpSchedRegion, swpSchedBytes, Spec.Internal.u32FullBytes]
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
      fperm hbdy
    have hbdy1 : ((region hp 1152 ⋆ region work_base 2304) ⋆
        (ArrRegionSet h0 ArrayFieldTag.all ⋆
          Spec.Internal.initPad h0 ((wlen - alignPad work_ptr) - 2304))) m_body := by
      have hwb : hp - 2304#64 = work_base := BitVec.add_sub_cancel work_base 2304#64
      rw [← hwb]; fperm hbdy0
    have hm1 : ((region hp 1152 ⋆ region work_base 2304) ⋆
        region (hp + 1152#64) (((wlen - alignPad work_ptr) - 2304) - 1152)) m_body :=
      sep_mono_r
        (fun _ hx => Proofs.Internal.initArrsRegionsMem_to_region hg
          (det_init_arr_regions_to_init_regs hmd_eq hx))
        hbdy1
    have h1152 : 1152 ≤ (wlen - alignPad work_ptr) - 2304 := Nat.le_sub_of_add_le hav3456
    have hsum1 : (wlen - alignPad work_ptr) - 2304 =
        1152 + (((wlen - alignPad work_ptr) - 2304) - 1152) := (Nat.add_sub_cancel' h1152).symm
    have hsum2 : (wlen - alignPad work_ptr) =
        2304 + ((wlen - alignPad work_ptr) - 2304) := (Nat.add_sub_cancel' h2304_le).symm
    have hsp_hp : region hp ((wlen - alignPad work_ptr) - 2304) =
        (region hp 1152 ⋆ region (hp + 1152#64)
          (((wlen - alignPad work_ptr) - 2304) - 1152)) := by
      have hsp := region_split (a := hp) (n1 := 1152)
        (n2 := ((wlen - alignPad work_ptr) - 2304) - 1152)
        (hsum1 ▸ Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) hwlen))
      rwa [← hsum1] at hsp
    have hsp_wb : region work_base (wlen - alignPad work_ptr) =
        (region work_base 2304 ⋆ region hp ((wlen - alignPad work_ptr) - 2304)) := by
      have hsp := region_split (a := work_base) (n1 := 2304)
        (n2 := (wlen - alignPad work_ptr) - 2304)
        (hsum2 ▸ Nat.le_trans (Nat.sub_le _ _) hwlen)
      rwa [← hsum2] at hsp
    rw [hsp_wb, hsp_hp]
    fperm hm1
  have hm_out : (bytes cnf_ptr cnfBytes ⋆ Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
      ArrSet h0 ArrayFieldTag.all vs0 ⋆ swpSchedRegion h0 ⋆
      (Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R)) m' := by
    have hwb_sub : hp - 2304#64 = work_base := BitVec.add_sub_cancel work_base 2304#64
    rw [hwb_sub]
    have hm1' : (Spec.Internal.initStateArrsMem h0 ((wlen - alignPad work_ptr) - 2304) a ⋆
        (bytes cnf_ptr cnfBytes ⋆ array64 work_base ext0 ⋆ Eq (h0.At hp) ⋆
          (region work_ptr (alignPad work_ptr) ⋆ R))) m' := by
      dsimp only [work_base, hp]
      fperm hm'
    have hm2' : ((ArrSet h0 ArrayFieldTag.all vs0 ⋆
          Spec.Internal.initPad h0 ((wlen - alignPad work_ptr) - 2304)) ⋆
        (bytes cnf_ptr cnfBytes ⋆ array64 work_base ext0 ⋆ Eq (h0.At hp) ⋆
          (region work_ptr (alignPad work_ptr) ⋆ R))) m' :=
      sep_mono (fun _ hx => det_init_arrs_mem_to_arrSet a hx) hm1'
    dsimp only [Spec.Internal.initPad] at hm2'
    dsimp only [Pad]; rw [hswp_eq]
    fperm hm2'
  exact solve_bytes_after_init_det_wp hOk_c Pad (hParseBody Pad) (hPrep Pad) (hSearch Pad)
    hExtend hCheck hInCnf hAll0 hfit_cnf hw_fit64 hfit_w hwlen hhp_ne ⟨hAll0, hSwp0⟩ hm60 hsb0
    hmd_le hlen0 (det_init_sparse_inv_empty hsOk a) hsOk.parse_ok hsOk.j_le hsOk.drop_eq
    hcv_eq hsOk.d_cur_eq hal_eq hte_eq hpr_eq hcl hoom hinc hprob rfl rfl hreg hm_out hk

end LeanQbe.T.Examples.Kissat.DetReloc
