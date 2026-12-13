/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_preprocess
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_search
public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_extend
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_check_model
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Examples.Kissat.Proofs.Search.SolveBytesHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# Staged FrameCalc WP Helpers for `kissat_solve_bytes_seeded`
(`Proofs.Search.SeededStages`)

Breaks the post-`init_workspace` pipeline of `kissat_solve_bytes_seeded` into three bounded-size
phase theorems (`solve_bytes_post_prep_wp`, `solve_bytes_post_parse_wp`,
`solve_bytes_after_init_wp`) with `set_option framecalc.check true` and zero `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Search

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Spec.Lib

private theorem preprocessArrs_subset_all : preprocessArrs ⊆ ArrayFieldTag.all := by decide
private theorem searchArrs_subset_all : searchArrs ⊆ ArrayFieldTag.all := by decide

public theorem bv64_ugt_sub_allOnes_false (a b : BitVec 64)
    (hfit : a.toNat + b.toNat < 2 ^ 64) : (~~~0#64 - a).ult b = false := by
  have hle : a ≤ ~~~0#64 := by
    rw [BitVec.le_def]; have := a.isLt; have : (~~~0#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega
  have hsub : (~~~0#64 - a).toNat = 2 ^ 64 - 1 - a.toNat := by
    rw [BitVec.toNat_sub_of_le hle]; have : (~~~0#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega
  change decide ((~~~0#64 - a) < b) = false
  rw [decide_eq_false_iff_not, BitVec.lt_def, hsub]
  omega

private theorem fullHdr_load_mv {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ R) m) : loadVal m i64 hp = some h.d.mv := by
  have htake : h.toBytes.take 32 = h.d.toBytes := FullHdr.slice_d h
  have hlen : h.toBytes.length = 1152 := FullHdr.toBytes_length h
  have hsep := Mem.At_append_sep (h.toBytes.take 32) (h.toBytes.drop 32) hp (by simp [hlen])
  rw [List.take_append_drop, htake, KissatDimacs.toBytes_length] at hsep
  have hm_d : (Eq (h.d.At hp) ⋆ (bytes (hp + 32#64) (h.toBytes.drop 32) ⋆ R)) m := by
    fperm (sep_mono (P' := Eq (h.d.At hp) ⋆ bytes (hp + 32#64) (h.toBytes.drop 32))
      (fun _ ht => (congrFun hsep _).mp ht) hm)
  have hcell : ∃ F : Mem 64 → Prop, (cell64 hp h.d.mv ⋆ F) m := by
    framecalc using hm_d
  obtain ⟨_, hF⟩ := hcell
  exact loadVal_cell64 hF

private theorem searchSparseInv_congr_prep {F0 : CNF Nat} {h : FullHdr} {vs vs' : ArrVals}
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

private theorem seeded_merge_prep {hp : BitVec 64} {h' : FullHdr} {ext' : List (BitVec 64)}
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

private theorem seeded_call_preprocess {Γ : Env}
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
      Ok hp h2 Pad →
      M6Geom hp ext2 → CompactCfgCompat h0 h2 → SearchHdrBounds h2 →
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
        fun a ha => hl1 a (List.mem_filter.mp ha).1, hy⟩) hx) ?_) (by fperm)
    unfold SearchPrepMem
    rw [hcomp1.swpSchedRegion_eq]
    fperm hm
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  apply hPrep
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
    sep_cast hm2_raw (by fperm)
  obtain ⟨heq_in, hl2', hm2''⟩ := seeded_merge_prep hl_ex hl2 hm2'
  rw [(hcomp1.trans hcomp2).swpSchedRegion_eq] at hm2''
  refine hk r h2 ext2 _ m2 hok2 hm62 (hcomp1.trans hcomp2) hb2 hl2' hr h20
    (fun eq1 => ⟨searchSparseInv_congr_prep heq_in (h1p eq1).1, (h1p eq1).2⟩)
    h10 hm2''

private theorem seeded_call_search {Γ : Env}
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
        fun a ha => hl2 a (List.mem_filter.mp ha).1, hy⟩) hx) ?_) (by fperm)
    unfold SearchMem
    rw [hcomp2.swpSchedRegion_eq]
    fperm hm
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  apply hSearch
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
    fperm hm3_raw
  exact hk r h3 ext3 vs3' m3 hm63 (hcomp2.trans hcomp3) hb3 hl3' hr h20 h10 hm3'

private def L30Inv (cnf_ptr work_ptr : BitVec 64) (cnfBytes : List UInt8)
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

public abbrev solveBytesPostPrepExpr (hp seed pp : Val i64) (J : Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var pp, Arg.imm 10, ())) fun p24 =>
    .jnz (Arg.var p24.fst) (.jump J (Arg.imm 10, ()))
      (.group (sig := [[i64]])
        (fun _ => .cons (fun p => .jump J (Arg.var p.fst, ())) .nil)
        fun Js1 =>
          .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var pp, Arg.imm 0, ())) fun p25 =>
            .jnz (Arg.var p25.fst)
              (.let_ (op2 (.and i64) (Arg.var seed) (Arg.imm 4294967295)) fun p26 =>
                .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 944)) fun p27 =>
                  .store (t := i64) (Arg.var p26.fst) (Arg.var p27.fst)
                    (.call (as := [i64]) (bs := [i64]) "kissat_search" (Arg.var hp, ()) fun p =>
                      .jump Js1.fst (Arg.var p.fst, ())))
              (.jump Js1.fst (Arg.imm 0, ())))

public abbrev solveBytesPostParseExpr (cnf_ptr cend hp seed : Val i64) :
    Expr Val Cont [i64] :=
  .load i64 (Arg.var hp) fun ld =>
    .call (as := [i64]) (bs := [i64]) "kissat_preprocess" (Arg.var hp, ()) fun p22 =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p22.fst, Arg.imm 20, ())) fun p23 =>
        .jnz (Arg.var p23.fst) (.ret (Arg.imm 20, ()))
          (.group (sig := [[i64]])
            (fun _ => .cons (fun p24 => solveBytesL30Expr cnf_ptr cend hp ld seed p24.fst) .nil)
            fun Js => solveBytesPostPrepExpr hp seed p22.fst Js.fst)

public abbrev solveBytesAfterInitExpr (cnf_ptr cend hp seed : Val i64) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var hp, Arg.imm 0, ())) fun p19 =>
    .jnz (Arg.var p19.fst) (.ret (Arg.imm 0, ()))
      (.call (as := [i64, i64]) (bs := [i64]) "kissat_parse_dimacs_body"
        (Arg.var hp, Arg.var cend, ()) fun p20 =>
          .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var p20.fst, Arg.imm 1, ())) fun p21 =>
            .jnz (Arg.var p21.fst) (.ret (Arg.var p20.fst, ()))
              (solveBytesPostParseExpr cnf_ptr cend hp seed))

private theorem solve_bytes_post_prep_wp {Γ : Env}
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop) (hOk : CompactOkFrame Ok)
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
    (hJ : ∀ rv m', L30Inv cnf_ptr work_ptr cnfBytes h0 cnf Pad R rv m' → J (rv, ()) m') :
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
          (L30Inv cnf_ptr work_ptr cnfBytes h0 cnf Pad R) ?_ ?_
        · intro _ rv m_j hm_j
          sym =>
            fsteps_nogrp
            ftactic => exact hm_j
        · intro _ hJsub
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
                    refine seeded_call_search hOk Pad hSearch (cnf_ptr := cnf_ptr)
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

private theorem solve_bytes_post_parse_wp {Γ : Env}
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop) (hOk : CompactOkFrame Ok)
    (Pad : Mem 64 → Prop)
    (hPrep : Γ.Has "kissat_preprocess"
      (preprocessSpecWith (extraArrFrame Ok preprocessArrs Pad)))
    (hSearch : Γ.Has "kissat_search" (searchSpecWith (extraArrFrame Ok searchArrs Pad)))
    (hExtend : Γ.Has "kissat_extend" extendSpec)
    (hCheck : Γ.Has "kissat_check_model" kissatCheckModelSpec)
    {cnf_ptr work_ptr : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {R : Mem 64 → Prop} {h0 h1 : FullHdr} {ext1 : List (BitVec 64)} {vs1 : ArrVals}
    {cnf : CNF Nat} {seed : BitVec 64} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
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
        ∃ cnf' α, parseDimacs cnfBytes = some cnf' ∧ cnf'.Sat α) →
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
        ∃ cnf' α, parseDimacs cnfBytes = some cnf' ∧ cnf'.Sat α) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' → Q (r', ()) m') ∧ True :=
    ⟨hk, trivial⟩
  clear hk
  rw [wp_load]
  dsimp only [Arg.val]
  refine ⟨h1.d.mv, fullHdr_load_mv (by framecalc using hm1), ?_⟩
  refine seeded_call_preprocess hOk Pad hPrep (R := region work_ptr (alignPad work_ptr) ⋆ R)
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
          (L30Inv cnf_ptr work_ptr cnfBytes h0 cnf Pad R) ?_ ?_
        · intro _ rv m_j ⟨h3, ext3, vs3, hm63, hcomp3, hb3, hl3, hrv, h20_3, h10_3, hm_j⟩
          rw [hmv_eq]
          exact solve_bytes_l30_dual_wp (Pad := swpSchedRegion h0 ⋆ Pad) hExtend hCheck hfit_cnf
            hfit_w hwlen hmd0 hb0 hparse hm63 hcomp3 hb3 hl3 hrv h20_3 h10_3
            (fun mb hmb => hreg mb (by framecalc using hmb)) (by framecalc using hm_j) hk_done.1
        · intro J hJ
          exact solve_bytes_post_prep_wp Ok hOk Pad hSearch hok2 hm62 hcomp2 hb2 hl2 hpp
            (by assumption) h1_2 h10_2 (by framecalc using hm2) hJ

/-- Dual SAT+UNSAT WP proof for the post-`kissat_init_workspace` execution of
`kissat_solve_bytes_seeded`. -/
public theorem solve_bytes_after_init_dual_wp {Γ : Env}
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop) (hOk : CompactOkFrame Ok)
    (Pad : Mem 64 → Prop)
    (hParseBody : Γ.Has "kissat_parse_dimacs_body"
      (parseDimacsBodySpecWith (extraArrFrame Ok preprocessArrs Pad)))
    (hPrep : Γ.Has "kissat_preprocess"
      (preprocessSpecWith (extraArrFrame Ok preprocessArrs Pad)))
    (hSearch : Γ.Has "kissat_search" (searchSpecWith (extraArrFrame Ok searchArrs Pad)))
    (hExtend : Γ.Has "kissat_extend" extendSpec)
    (hCheck : Γ.Has "kissat_check_model" kissatCheckModelSpec)
    {cnf_ptr work_ptr fuel seed : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {R : Mem 64 → Prop} {h0 : FullHdr} {ext0 : List (BitVec 64)} {vs0 : ArrVals}
    {j : Nat} {rest : List UInt8} {m' : Mem 64} {Q : Post [i64]} {X : XPost}
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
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
        ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) →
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
        ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m'' → Q (r', ()) m'') ∧ True :=
    ⟨hk, trivial⟩
  clear hk
  unfold solveBytesAfterInitExpr
  refine wp_let_cmp _ _ _ _ _ _ rfl ?_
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
        fun a ha => hl0 a (List.mem_filter.mp ha).1, hy⟩) hx) ?_) (by fperm)
    unfold SearchPrepMem
    dsimp only [hp]
    framecalc using hm'
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  apply hParseBody
  refine ⟨h0, ext0, vs0, cnf_ptr, cnfBytes, j, region work_ptr (alignPad work_ptr) ⋆ R,
    rfl, hfit_cnf, hj, hdrop ▸ hph0, hcv0, hdcur0, hlvl0, hte0, hpr0, halen0, hoom0,
    hprob0, hinc0, hvals0, hwvec0, hm60, hb0,
    arrLensOk_subset preprocessArrs_subset_all hl0, hsp0,
    sep_cast hm_pb (by fperm), ?_⟩
  intro pb h1 ext1 vs1 m1 hm61 hce1 hb1 hl1 hpb hfl1 hoom1 hprob1 h20_1 h1_1 hunit_1 hm1
  have hcomp1 : CompactCfgCompat h0 h1 := .of_cfgEq hce1
  have hok1 : Ok hp h1 Pad := hOk hp h0 h1 Pad hcomp1 hok0
  have hm1_sep : ((bytes cnf_ptr cnfBytes ⋆ SearchPrepMem hp h1 ext1 vs1) ⋆
      extraArrFrame Ok preprocessArrs Pad hp h1 ⋆
      (region work_ptr (alignPad work_ptr) ⋆ R)) m1 := sep_cast hm1 (by fperm)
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
    sep_cast hm1_raw (by fperm)
  obtain ⟨heq_in1, hl1', hm1_all⟩ :=
    seeded_merge_prep (Pre := bytes cnf_ptr cnfBytes) hl_ex hl1 hm1'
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
              ∃ cnf' α, parseDimacs cnfBytes = some cnf' ∧ cnf'.Sat α) →
            (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m'' → Q (r', ()) m'') ∧ True :=
          ⟨fun r' m'' hr' h20' h10' hm'' =>
            hk_done.1 r' m'' hr' h20' (fun huf => False.elim (hno_unit huf)) h10' hm'',
           trivial⟩
        obtain ⟨cnf, hparse, hsp1, hlvl1⟩ := h1_1 heq1
        have hsp1' := searchSparseInv_congr_prep heq_in1 hsp1
        dsimp only [hp] at hm61 hm1_all ⊢
        have hmv_eq : h1.d.mv = h0.d.mv := by simpa using congrArg FullHdrCfg.mv hce1
        exact solve_bytes_post_parse_wp Ok hOk Pad hPrep hSearch hExtend hCheck hfit_cnf hfit_w
          hwlen hmd0 hb0 hparse hmv_eq hok1 hm61 hcomp1 hb1 hl1' hsp1' hlvl1
          hreg (by framecalc using hm1_all) hk_nu.1

/-- WP proof for the post-`kissat_init_workspace` execution of `kissat_solve_bytes_seeded`. -/
public theorem solve_bytes_after_init_wp {Γ : Env}
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop) (hOk : CompactOkFrame Ok)
    (Pad : Mem 64 → Prop)
    (hParseBody : Γ.Has "kissat_parse_dimacs_body"
      (parseDimacsBodySpecWith (extraArrFrame Ok preprocessArrs Pad)))
    (hPrep : Γ.Has "kissat_preprocess"
      (preprocessSpecWith (extraArrFrame Ok preprocessArrs Pad)))
    (hSearch : Γ.Has "kissat_search" (searchSpecWith (extraArrFrame Ok searchArrs Pad)))
    (hExtend : Γ.Has "kissat_extend" extendSpec)
    (hCheck : Γ.Has "kissat_check_model" kissatCheckModelSpec)
    {cnf_ptr work_ptr fuel seed : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {R : Mem 64 → Prop} {h0 : FullHdr} {ext0 : List (BitVec 64)} {vs0 : ArrVals}
    {j : Nat} {rest : List UInt8} {m' : Mem 64} {Q : Post [i64]} {X : XPost}
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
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
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m'' → Q (r', ()) m'') :
    wp Γ Q X (solveBytesAfterInitExpr cnf_ptr (cnf_ptr + BitVec.ofNat 64 cnfBytes.length)
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
      seed) m' :=
  solve_bytes_after_init_dual_wp Ok hOk Pad hParseBody hPrep hSearch hExtend hCheck
    hfit_cnf hfit_w hwlen hne0 hok0 hm60 hb0 hmd0 hl0 hsp0 hph0 hj hdrop hcv0 hdcur0
    halen0 hte0 hpr0 hlvl0 hoom0 hinc0 hprob0 hvals0 hwvec0 hreg hm'
    fun r' m'' hr h20 hunit _ => hk r' m'' hr h20 hunit

end LeanQbe.T.Examples.Kissat.Proofs.Search
