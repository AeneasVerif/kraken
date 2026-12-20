/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.DetEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
import LeanQbe.T.Examples.Vibesat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.ModelSound
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Vibesat Staged Post-Parse WP & Init Adapters (`Vibesat.DetReloc.DetWasmStages`)

Splits the post-parse (`vibesatWasmPostParse_det_wp`) and init-to-`ArrSet` bridge helpers
(`vibesatInitVsOfDynArrs`, `vibesat_init_arrs_to_arrSet`, `vibesat_init_regs_to_init_regs`,
`vibesat_init_sparse_inv_empty`) out of `Vibesat.DetReloc.DetWasmWP`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.T.FC LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Proofs.Dimacs
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Full
open LeanQbe.T.Examples.Vibesat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Link.Common

/-! ## 1. Init-to-`ArrSet` Bridge Helpers -/

private theorem rep_getD_eq {α : Type} {n i : Nat} (x : α) :
    (List.replicate n x)[i]?.getD x = x := by
  rw [List.getElem?_replicate]
  by_cases h : i < n <;> simp only [h, ↓reduceIte] <;> rfl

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
  have htlen : (h.toBytes.take 8).length = 8 := by rw [List.length_take, hlen]; rfl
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

@[expose] public def vibesatInitVsOfDynArrs (h : FullHdr)
    (a : Spec.Internal.InitDynArrs h.max_vars.toNat h.arena_cap.toNat h.wcap.toNat
      h.delayed_cap.toNat h.red_cap.toNat h.extend_cap.toNat h.scratch_cap.toNat) :
    Spec.ArrVals :=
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

public theorem vibesat_init_arrs_to_arrSet {hd : FullHdr} {avail : Nat}
    (a : Spec.Internal.InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
      hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
    {m : Mem 64} (hm : Spec.Internal.initStateArrsMem hd avail a m) :
    (ArrSet hd ArrayFieldTag.all (vibesatInitVsOfDynArrs hd a) ⋆
      Spec.Internal.initPad hd avail) m := by
  unfold Spec.Internal.initStateArrsMem Spec.Internal.initZeroedPart1Arrs
    Spec.Internal.initZeroedPart2Arrs Spec.Internal.initDynArrsMem Spec.Internal.initPad
    Spec.Internal.initPadBytes Spec.Internal.initPadU32A Spec.Internal.initPadU32B
    Spec.Internal.initPadU32C at hm
  unfold ArrSet ArrayFieldTag.all ArrayFieldTag.coreArrays ArrayFieldTag.scratchArrays
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, ArrSet.sepL,
    sep_emp] at hm ⊢
  dsimp only [arrAtom, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get,
    vibesatInitVsOfDynArrs, i8, i32, Spec.Internal.initPad, Spec.Internal.initPadBytes,
    Spec.Internal.initPadU32A, Spec.Internal.initPadU32B, Spec.Internal.initPadU32C] at hm ⊢
  simp only [array64_eq_array] at hm ⊢
  fperm hm

public theorem vibesat_init_regs_to_init_regs {hd : FullHdr} {avail : Nat}
    (hmd : hd.min_depth.toNat = Spec.Internal.fullMinDepthOf hd.max_vars.toNat)
    {m : Mem 64}
    (hm : (ArrRegionSet hd ArrayFieldTag.all ⋆ Spec.Internal.initPad hd avail) m) :
    Kissat.Proofs.Internal.initArrsRegionsMem hd avail m := by
  unfold ArrRegionSet ArrayFieldTag.all ArrayFieldTag.coreArrays
    ArrayFieldTag.scratchArrays expectedArrLen ArrayFieldTag.ptr ArrayFieldTag.elemTy
    Ty.bytes Ty.size i8 i32 i64 at hm
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, ArrSet.sepL,
    sep_emp, hmd] at hm
  have h1 : (8 + 7) / 8 = 1 := rfl
  have h4 : (32 + 7) / 8 = 4 := rfl
  have h8 : (64 + 7) / 8 = 8 := rfl
  simp only [h1, h4, h8, Nat.mul_one,
    show ∀ n : Nat, 2 * n * 4 = 8 * n from fun n => Nat.mul_right_comm 2 n 4,
    show ∀ n : Nat, 4 * n * 4 = 16 * n from fun n => Nat.mul_right_comm 4 n 4,
    show ∀ n : Nat, 3 * n * 4 = 12 * n from fun n => Nat.mul_right_comm 3 n 4,
    show 64 * 4 = 256 from rfl, show 16 * 4 = 64 from rfl,
    Nat.mul_comm hd.max_vars.toNat 4, Nat.mul_comm hd.max_vars.toNat 8,
    Nat.mul_comm (hd.max_vars.toNat + 1) 4, Nat.mul_comm hd.arena_cap.toNat 4,
    Nat.mul_comm hd.wcap.toNat 4, Nat.mul_comm hd.red_cap.toNat 4,
    Nat.mul_comm hd.extend_cap.toNat 4, Nat.mul_comm hd.scratch_cap.toNat 4] at hm
  dsimp only [Kissat.Proofs.Internal.initArrsRegionsMem, Spec.Internal.initPad] at hm ⊢
  fperm hm

public theorem vibesat_init_sparse_inv_empty {h0 : FullHdr} {hp : BitVec 64} {avail : Nat}
    {cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {j : Nat} {rest : List UInt8}
    {fuel : BitVec 64}
    (hsOk : Spec.Internal.InitStateHdrOk h0 hp avail cnf_ptr cnfBytes j rest fuel)
    (a : Spec.Internal.InitDynArrs h0.max_vars.toNat h0.arena_cap.toNat h0.wcap.toNat
      h0.delayed_cap.toNat h0.red_cap.toNat h0.extend_cap.toNat h0.scratch_cap.toNat) :
    let vs0 := vibesatInitVsOfDynArrs h0 a
    SearchSparseInv (Ref.shiftDownCnf CNF.empty) h0 vs0 := by
  intro vs0
  have hh := hsOk.header_eq
  have hal0 : h0.arena_len.toNat = 0 := by rw [← hh]; rfl
  have hwl1 : h0.wlen.toNat = 1 := by rw [← hh]; rfl
  have hte0 : h0.trail_end.toNat = 0 := by rw [← hh]; rfl
  have hcl : h0.cur_level = 0#64 := by rw [← hh]; rfl
  have hcl0 : h0.cur_level.toNat = 0 := by rw [hcl]; rfl
  have hinc : h0.inconsistent = 0#64 := by rw [← hh]; rfl
  have hdm : h0.dense_mode = 0#64 := by rw [← hh]; rfl
  have hex : h0.extend_len = 0#64 := by rw [← hh]; rfl
  have hrefs : arenaClauseRefs vs0.arena h0.arena_len.toNat = [] := by rw [hal0]; rfl
  have hw0 : ∀ l, watchOff vs0.watch_vec l = 0 ∧ watchSize vs0.watch_vec l = 0 := fun l =>
    ⟨by dsimp only [watchOff, vs0, vibesatInitVsOfDynArrs]; rw [rep_getD_eq]; rfl,
     by dsimp only [watchSize, vs0, vibesatInitVsOfDynArrs]; rw [rep_getD_eq]; rfl⟩
  have hval0 : ∀ l, vs0.values[l]?.getD 0#8 = 0#8 := fun _ => rep_getD_eq 0#8
  have hft0 : ∀ L, (if L = 0 then 0 else (vs0.frame_trail[L]?.getD 0#32).toNat) = 0 := fun L => by
    have h := rep_getD_eq (n := h0.max_vars.toNat + 1) (i := L) 0#32
    change (if L = 0 then 0 else ((List.replicate _ _)[L]?.getD 0#32).toNat) = 0
    rw [h]; exact ite_self 0
  have hlt0 : ∀ {i : Nat}, i < h0.trail_end.toNat → False := fun hi =>
    Nat.not_lt_zero _ (hte0 ▸ hi)
  have hle0 : ∀ {L : Nat}, 1 ≤ L → L ≤ h0.cur_level.toNat → False := fun h1 hL =>
    absurd (Nat.le_trans h1 (hcl0 ▸ hL)) (by decide)
  have hlay : WatchStackLayout h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk :=
    { bounds := fun l _ => by rw [hwl1, (hw0 l).1, (hw0 l).2]; exact Nat.zero_le 1
      pos_off := fun l _ h => absurd ((hw0 l).2 ▸ h) (Nat.not_lt_zero 0)
      disjoint := fun l1 _ _ _ _ h => absurd ((hw0 l1).2 ▸ h) (Nat.not_lt_zero 0)
      no_sentinel := fun l _ _ h => absurd ((hw0 l).2 ▸ h) (Nat.not_lt_zero _) }
  have hwat : DenseWatchLargeOk h0 vs0 := fun _ l _ =>
    ⟨by rw [(hw0 l).2]; simp [Spec.Arena.arenaWatchLargePairs],
     fun _ hm => by rw [(hw0 l).2] at hm; simp [Spec.Arena.arenaWatchLargePairs] at hm⟩
  have hcw : CoreWitnessInv (Ref.shiftDownCnf CNF.empty) [] h0 vs0 :=
    { ext_sound := ⟨fun _ h => by simp at h,
        fun hu =>
          absurd ((Ref.cnf_sat_cnfOfClauses_iff (fun _ => true) []).mpr fun _ hc => nomatch hc)
            ((Std.Internal.Sat.CNF.unsat_iff_not_sat.mp hu) (fun _ => true))⟩
      inconsistent_sound := fun h => absurd hinc h
      arena :=
        { len_ok := Or.inl hal0
          refs_wf := fun _ h => by rw [hrefs] at h; cases h
          shrk_term := fun _ h => by rw [hrefs] at h; cases h
          lits_lt := fun _ h => by rw [hrefs] at h; cases h
          entails := fun _ h => by rw [hrefs] at h; cases h }
      watches := by
        unfold ModeWatchesInv; rw [ite_eq_left hdm]
        exact ⟨hlay, fun l _ => by rw [(hw0 l).2]; exact .empty⟩
      cur_level_le := by rw [hcl0, hte0]; exact Nat.le_refl 0
      trail_lits_lt := fun _ hi => (hlt0 hi).elim
      trail_vars_nodup := fun _ _ hi => (hlt0 hi).elim
      vals_domain := fun l _ => Or.inl (hval0 l)
      vals_neg_iff := fun l _ =>
        ⟨fun h => absurd ((hval0 l).symm.trans h) (by decide),
         fun h => absurd ((hval0 _).symm.trans h) (by decide)⟩
      trail_vals_true := fun _ hi => (hlt0 hi).elim
      vals_pos_on_trail := fun l _ h1 _ => absurd ((hval0 l).symm.trans h1) (by decide)
      vals_lvl_le := fun l _ h1 => absurd ((hval0 l).symm.trans h1) (by decide)
      dec_earliest := fun _ _ hi => (hlt0 hi).elim
      levels_inhabited := fun _ h1 hL => (hle0 h1 hL).elim
      vals_level0_sound := fun l _ h1 => absurd ((hval0 l).symm.trans h1) (by decide)
      trail_pos_inv := fun _ hi => (hlt0 hi).elim
      vals_level0_rsn_none := fun l _ h1 => absurd ((hval0 l).symm.trans h1) (by decide)
      frame_trail_lt := fun L _ => by rw [hft0 L]; exact Nat.zero_le _
      frame_trail_mono := fun L1 L2 _ _ => by rw [hft0 L1, hft0 L2]; exact Nat.le_refl 0
      frame_trail_before_lt := fun _ h1 hL => (hle0 h1 hL).elim
      reason_inv := fun _ hi => (hlt0 hi).elim
      reason_lit_mem := fun _ hi => (hlt0 hi).elim
      srch_ok := fun _ h => by rw [hrefs] at h; cases h }
  refine ⟨[],
    { witness := hcw
      watch_ok := hwat
      frame_dec_ok := searchFrameDecOk_of_zero hcl _
      marks_clear := ⟨fun _ _ => rep_getD_eq 0#8, fun _ _ => rep_getD_eq 0#8⟩
      arena_nodup := fun _ h => by rw [hrefs] at h; cases h
      last_learned := fun _ _ => Or.inl (rep_getD_eq 0xFFFFFFFF#32)
      first_red_ok := Or.inl (by rw [← hh]; rfl)
      extend_len_le := by rw [hex]; exact Nat.zero_le _
      dense_zero := hdm
      swp_sched_len_le := by
        change (((List.replicate 64 (0#32 : BitVec 32))[23]?.getD 0#32).toNat ≤ _)
        rw [show (List.replicate 64 (0#32 : BitVec 32))[23]? = some 0#32 from rfl]
        exact Nat.zero_le _ }⟩

/-! ## 2. Staged Post-Parse WP Proofs (`vibesat_solve_bytes_wasm`) -/

private theorem sep_dimacs_head {d : KissatDimacs} {hp : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (d.At hp) ⋆ R) m) : loadVal m i64 hp = some d.mv := by
  have hsp := bytes_prefix_rw hp d.toBytes (Int.toBytes 8 d.mv.toInt) 8
    (by rw [KissatDimacs.toBytes_length]; decide)
    (by rw [KissatDimacs.toBytes_length]; decide) (KissatDimacs.slice_mv d)
  change (bytes hp d.toBytes ⋆ R) m at hm
  rw [hsp] at hm
  exact FC.C0Stepper.loadVal_toBytes_bv_of_bytes (fperm% hm) FC.C0Stepper.ty_bytes_le_u64_8

private theorem vibesatWasmL30_det_wp {Γ : Env} {ρ₁ : Placement}
    (hExtend : Γ.Has "kissat_extend" (detExtendSpec ρ₁))
    (hCheck : Γ.Has "kissat_check_model" (detVibesatCheckModelSpec ρ₁))
    {cnf_ptr work_ptr vmCtx memBase memLen memCap : BitVec 64}
    {cnfBytes : List UInt8} {wlen : Nat}
    {Pad R : Mem 64 → Prop} {h0 h1 : FullHdr} {ext1 : List (BitVec 64)} {vs1 : ArrVals}
    {cnf : CNF Nat} {memLen1 r : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hAll0 : AllDataArrsInRData ρ₁ h0)
    (hwp_base : work_ptr = ρ₁.base 1) (hwlen_eq : wlen = 3456 + ρ₁.size 2)
    (hcarve : ρ₁.base 2 = ρ₁.base 1 + 3456#64)
    (hpad0 : alignPad work_ptr = 0)
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_w64 : work_ptr.toNat + wlen < 2 ^ 64)
    (hfit_w : alignPad work_ptr ≤ wlen) (hwlen : wlen ≤ 2 ^ 64)
    (hmd0 : h0.min_depth.toNat ≤ 1000) (hb0 : SearchHdrBounds h0)
    (hparse : Ref.parseDimacs cnfBytes = some cnf)
    (hml1 : memLen.toNat ≤ memLen1.toNat)
    (hcap1 : vmCtx ≠ 0#64 → memLen1.toNat ≤ memCap.toNat)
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
         2304#64) 2304 ⋆ ArrRegionSet h0 ArrayFieldTag.all ⋆ swpSchedRegion h0 ⋆ Pad) m_body →
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) (wlen - alignPad work_ptr) m_body)
    (hm : (bytes cnf_ptr cnfBytes ⋆
      Eq (h1.At (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)) ⋆
      array64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
        2304#64) ext1 ⋆ ArrSet h1 ArrayFieldTag.all vs1 ⋆ swpSchedRegion h0 ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆ wasmOptFrame vmCtx memBase memLen1 memCap R) m)
    (hk : ∀ r' memLen' m',
      memLen.toNat ≤ memLen'.toNat →
      (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf', Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Unsat) →
      (r' = 10#64 →
        (∃ cnf' α, Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Sat α) ∧
        ∃ vp mv_w : BitVec 64,
          loadVal m' i64 (work_ptr + 2368#64) = some vp ∧
          loadVal m' i64 (work_ptr + 2304#64) = some mv_w ∧
          3456 ≤ (vp - work_ptr).toNat ∧
          (vp - work_ptr).toNat + 2 * mv_w.toNat ≤ wlen) →
      WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
        (fun hm => (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) hm) m' →
      Q (r', ()) m')
    {eL30 : Expr Val Cont [i64]}
    (he : eL30 = .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var r, Arg.imm 10, ())) fun p25 =>
      .jnz (Arg.var p25.fst)
        (.call (as := [i64]) (bs := []) "kissat_extend"
          (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
            BitVec.ofNat 64 fullM6ExtBytes), ()) fun _ =>
          .store (t := i64) (Arg.var h0.d.mv)
            (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
              BitVec.ofNat 64 fullM6ExtBytes))
            (.let_ (op2 (.add i64)
              (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 768)) fun p27 =>
              .load i64 (Arg.var p27.fst) fun ld1 =>
                .let_ (op2 (.sub i64) (Arg.var ld1) (Arg.var h0.d.mv)) fun p28 =>
                  .let_ (op2 (.add i64)
                    (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                      BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 784)) fun p29 =>
                    .store (t := i64) (Arg.var p28.fst) (Arg.var p29.fst)
                      (.let_ (op2 (.add i64)
                        (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                          BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 64)) fun p33 =>
                        .load i64 (Arg.var p33.fst) fun ld2 =>
                          .call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                            "kissat_check_model"
                            (Arg.var cnf_ptr,
                              Arg.var (cnf_ptr + BitVec.ofNat 64 cnfBytes.length),
                              Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                                BitVec.ofNat 64 fullM6ExtBytes),
                              Arg.var ld2, Arg.var h0.d.mv, ()) fun p =>
                            .group (sig := [[i64]])
                              (fun _ => Blocks.cons (fun p => .ret (Arg.var p.fst, ())) .nil)
                              (fun Js =>
                                .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                  (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                                  .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 10, ()))
                                    (.jump Js.fst (Arg.imm 0, ()))))))
        (.ret (Arg.var r, ()))) :
    wp Γ Q X eL30 m := by
  subst he
  let hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes
  have hAll1 : AllDataArrsInRData ρ₁ h1 := hAll0.congr_compat hc1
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
          swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
          wasmOptFrame vmCtx memBase memLen1 memCap R)) m := by
      dsimp only [hp]
      rw [ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp] at hm
      dsimp only [arrAtom, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get] at hm
      fperm hm
    c0_hcall hExtend
    refine ⟨h1, vs1.values, vs1.flags, vs1.extend_stk,
      bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
        ArrSet h1 (ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk])) vs1 ⋆
        swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
        wasmOptFrame vmCtx memBase memLen1 memCap R,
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
        ArrSet h1 ArrayFieldTag.all vs2 ⋆ swpSchedRegion h0 ⋆ Pad ⋆
        region work_ptr (alignPad work_ptr) ⋆
        wasmOptFrame vmCtx memBase memLen1 memCap R)) m2 := by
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
    dsimp only [Arg.val]; fsteps_straight
    have hld1 := det_fullHdr_load64_off (off := 768) (by decide) (FullHdr.slice_max_vars h_mv0)
      hst1.2
    refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ hld1 ?_
    fsteps_straight
    have hst2 := det_fullHdr_store64_off (off := 784) (by decide)
      (FullHdr.set_bva_cap_toBytes h_mv0 (h1.max_vars - h0.d.mv)) hst1.2
    refine FC.C0Stepper.wp_store_bits_of _ _ _ 64 8 _ _ _ _ rfl hst2.1 ?_
    change wp _ _ _ _ ((m2.storeInt hp 8 h0.d.mv.toInt).storeInt (hp + 784#64) 8
      (h1.max_vars - h0.d.mv).toInt)
    fsteps_straight
    have hm_mv := hst2.2
    have hld2 := det_fullHdr_load64_off (v := h1.values) (off := 64) (by decide)
      (FullHdr.slice_values h_mv) hm_mv
    refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ hld2 ?_
    have hvl2 : vs2.values.length = expectedArrLen h1 .values :=
      hl2 .values (ArrayFieldTag.mem_all _)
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
      rw [List.length_map, hvl2]; exact hin
    c0_hcall hCheck
    refine ⟨h_mv.d, cnfBytes, vs2.values.map UInt8.ofBitVec,
      region (hp + 32#64) 32 ⋆ cell64 (hp + 64#64) h1.values ⋆ region (hp + 72#64) 1080 ⋆
        array64 (hp - 2304#64) ext1 ⋆
        ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
        swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
        wasmOptFrame vmCtx memBase memLen1 memCap R,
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
            swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
            wasmOptFrame vmCtx memBase memLen1 memCap R))) _ := fperm% hm_mv
      have hm' := sep_mono2 hhdr_split
        (P2' := bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆ _)
        (fun _ hv => sep_mono hval_b hv) _ hm_pre
      exact fperm% hm'
    intro rchk d' m_chk hrchk hmv_chk hm_chk
    have hp_eq : hp = work_ptr + 2304#64 := by
      dsimp only [hp, fullM6ExtBytes]; rw [hpad0, BitVec.add_zero]
    have hval_load : loadVal m_chk i64 (work_ptr + 2368#64) = some h1.values := by
      have hFc : (cell64 (hp + 64#64) h1.values ⋆ (bytes cnf_ptr cnfBytes ⋆ Eq (d'.At hp) ⋆
          bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆ region (hp + 32#64) 32 ⋆
          region (hp + 72#64) 1080 ⋆ array64 (hp - 2304#64) ext1 ⋆
          ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
          swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
          wasmOptFrame vmCtx memBase memLen1 memCap R)) m_chk := fperm% hm_chk
      have ha_eq : hp + 64#64 = work_ptr + 2368#64 := by
        rw [hp_eq, BitVec.add_assoc]; rfl
      rw [← ha_eq]; exact loadVal_cell64 hFc
    have hmv_load : loadVal m_chk i64 (work_ptr + 2304#64) = some d'.mv := by
      rw [← hp_eq]; exact sep_dimacs_head (fperm% hm_chk)
    have hm_chk_reg : (bytes cnf_ptr cnfBytes ⋆ Eq (d'.At hp) ⋆
        region (hp + 32#64) 1120 ⋆ bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆
        array64 (hp - 2304#64) ext1 ⋆
        ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
        swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
        wasmOptFrame vmCtx memBase memLen1 memCap R) m_chk := by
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
          swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
          wasmOptFrame vmCtx memBase memLen1 memCap R)) m_chk := fperm% hm_chk
      exact fperm% (sep_mono hc8 hm1)
    have hm_opt : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
        wasmOptFrame vmCtx memBase memLen1 memCap R) m_chk :=
      restore_work_region_from_vals (Pad := swpSchedRegion h0 ⋆ Pad)
        (R := wasmOptFrame vmCtx memBase memLen1 memCap R)
        hwlen hfit_w hmd0 hm61 hc1 hb1 hl2
        (fun mb hmb => hreg mb (fperm% hmb)) (fperm% hm_chk_reg)
    have hm_wasm : WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen1 memCap
        (fun hm => (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) hm) m_chk :=
      wasmMemInv_unpack hcap1 (fperm% hm_opt)
    refine wp_join_state (fun rv : BitVec 64 => (rv, ()))
      (fun rv m'' => m'' = m_chk ∧ (rv = 0#64 ∨ (rv = 10#64 ∧ rchk = 1#64))) ?_ ?_
    · intro _ rv m'' ⟨hm'', hrv⟩
      rw [hm'']; fsteps_straight
      rcases hrv with rfl | ⟨rfl, hrchk1⟩
      · exact hk 0#64 memLen1 m_chk hml1 (.inl rfl)
          (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm_wasm
      · refine hk 10#64 memLen1 m_chk hml1 (.inr (.inl rfl))
          (fun h => absurd h (by decide)) ?_ hm_wasm
        have hlo := hvals_rdata.1
        have hhi := hvals_rdata.2
        have hw3456 : 3456 ≤ wlen := hwlen_eq ▸ Nat.le_add_right 3456 _
        have h12 : ρ₁.base 2 = work_ptr + 3456#64 := by rw [hcarve, hwp_base]
        have hr2_eq : (ρ₁.base 2).toNat = work_ptr.toNat + 3456 := by
          rw [h12, BitVec.toNat_add, show (3456#64 : BitVec 64).toNat = 3456 from rfl,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hw3456 _) hfit_w64)]
        have hlo' : work_ptr.toNat + 3456 ≤ h1.values.toNat := hr2_eq ▸ hlo
        have hle_wp : work_ptr.toNat ≤ h1.values.toNat := Nat.le_trans (Nat.le_add_right _ _) hlo'
        have hsub : (h1.values - work_ptr).toNat = h1.values.toNat - work_ptr.toNat :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle_wp)
        refine fun _ => ⟨?_, h1.values, d'.mv, hval_load, hmv_load,
          hsub.symm ▸ Nat.le_sub_of_add_le' hlo', ?_⟩
        · have hrun : Spec.Dimacs.runKissatCheckModel cnfBytes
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
        · have hmv_le : d'.mv.toNat ≤ h1.max_vars.toNat := by
            have hmx_eq : h1.max_vars.toNat = h0.max_vars.toNat :=
              congrArg BitVec.toNat hc1.max_vars_eq
            rw [hmx_eq, ← hb0.bva_sum]
            exact Nat.le_trans (hmv_chk hrchk1) (Nat.le_add_right _ _)
          rw [List.length_map, hvl2] at hhi
          change h1.values.toNat + 2 * h1.max_vars.toNat ≤ (ρ₁.base 2).toNat + ρ₁.size 2 at hhi
          rw [hr2_eq, Nat.add_assoc, ← hwlen_eq] at hhi
          have hle_tot : h1.values.toNat + 2 * d'.mv.toNat ≤ work_ptr.toNat + wlen :=
            Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hmv_le) _) hhi
          rw [hsub]
          refine Nat.le_of_add_le_add_left (a := work_ptr.toNat) ?_
          rw [← Nat.add_assoc, Nat.add_sub_of_le hle_wp]
          exact hle_tot
    · intro _ hJ
      fguard_split hr1 _
      · fsteps_straight; exact hJ 10#64 m_chk ⟨rfl, .inr ⟨rfl, hr1⟩⟩
      · fsteps_straight; exact hJ 0#64 m_chk ⟨rfl, .inl rfl⟩
  · fsteps_straight
    have hm_opt : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
        wasmOptFrame vmCtx memBase memLen1 memCap R) m :=
      restore_work_region_from_hdr (Pad := swpSchedRegion h0 ⋆ Pad)
        (R := wasmOptFrame vmCtx memBase memLen1 memCap R)
        hwlen hfit_w hmd0 hm61 hc1 hb1 hl1
        (fun mb hmb => hreg mb (fperm% hmb)) (fperm% hm)
    exact hk r memLen1 m hml1 hr
      (fun eq20 =>
        ⟨cnf, hparse, Ref.shiftDownCnf_unsat (parseDimacs_cnfVarsPos hparse) (h20 eq20)⟩)
      (fun eq10 => absurd eq10 hne10)
      (wasmMemInv_unpack hcap1 (fperm% hm_opt))

private def WasmL30DetInv (cnf_ptr work_ptr vmCtx memBase memLen memCap : BitVec 64)
    (cnfBytes : List UInt8) (h0 : FullHdr) (cnf : CNF Nat) (Pad R : Mem 64 → Prop)
    (r : BitVec 64) (m : Mem 64) : Prop :=
  let hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes
  ∃ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (memLen' : BitVec 64),
    M6Geom hp ext' ∧ CompactCfgCompat h0 h' ∧ SearchHdrBounds h' ∧
    ArrLensOk h' ArrayFieldTag.all vs' ∧
    memLen.toNat ≤ memLen'.toNat ∧
    (vmCtx ≠ 0#64 → memLen'.toNat ≤ memCap.toNat) ∧
    (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
    (r = 20#64 → (Ref.shiftDownCnf cnf).Unsat) ∧
    (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) ∧
    (bytes cnf_ptr cnfBytes ⋆ Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
      ArrSet h' ArrayFieldTag.all vs' ⋆ swpSchedRegion h0 ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆
      wasmOptFrame vmCtx memBase memLen' memCap R) m

private theorem vibesatWasmPostPrep_det_wp {Γ : Env} {ρ₁ : Placement}
    (hSearch : Γ.Has "vibesat_search_m6" (detSearchSpec ρ₁))
    {cnf_ptr work_ptr vmCtx memBase memLen memCap : BitVec 64}
    {cnfBytes : List UInt8}
    {Pad R : Mem 64 → Prop} {h0 h2 : FullHdr} {ext2 : List (BitVec 64)} {vs2 : ArrVals}
    {cnf : CNF Nat} {memLen2 pp : BitVec 64} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    {J : Cont [i64]}
    (hAll2 : AllDataArrsInRData ρ₁ h2) (hSwp2 : SwpSchedInRData ρ₁ h2)
    (hm62 : M6Geom
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes) ext2)
    (hcomp2 : CompactCfgCompat h0 h2) (hb2 : SearchHdrBounds h2)
    (hl2 : ArrLensOk h2 ArrayFieldTag.all vs2)
    (hml2 : memLen.toNat ≤ memLen2.toNat)
    (hcap2 : vmCtx ≠ 0#64 → memLen2.toNat ≤ memCap.toNat)
    (hpp : pp = 0#64 ∨ pp = 1#64 ∨ pp = 10#64 ∨ pp = 20#64)
    (hne20 : pp ≠ 20#64)
    (h1_2 : pp = 1#64 → SearchSparseInv (Ref.shiftDownCnf cnf) h2 vs2 ∧ h2.cur_level = 0#64)
    (h10_2 : pp = 10#64 → h2.extend_len.toNat ≤ h2.extend_cap.toNat)
    (hm2 : (bytes cnf_ptr cnfBytes ⋆
      Eq (h2.At (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)) ⋆
      array64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
        BitVec.ofNat 64 fullM6ExtBytes - 2304#64) ext2 ⋆
      ArrSet h2 ArrayFieldTag.all vs2 ⋆ swpSchedRegion h0 ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆
      wasmOptFrame vmCtx memBase memLen2 memCap R) m2)
    (hJ : ∀ rv m',
      WasmL30DetInv cnf_ptr work_ptr vmCtx memBase memLen memCap cnfBytes h0 cnf Pad R rv m' →
      J (rv, ()) m')
    {ePP : Expr Val Cont [i64]}
    (hePP : ePP = .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var pp, Arg.imm 10, ())) fun p24 =>
      .jnz (Arg.var p24.fst) (.jump J (Arg.imm 10, ()))
        (.group (sig := [[i64]])
          (fun _ => .cons (fun p => .jump J (Arg.var p.fst, ())) .nil)
          fun Js1 =>
            .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var pp, Arg.imm 0, ())) fun p25 =>
              .jnz (Arg.var p25.fst)
                (.let_ (op2 (.add i64)
                  (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                    BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 944)) fun p27 =>
                  .store (t := i64) (Arg.imm 0) (Arg.var p27.fst)
                    (.call (as := [i64]) (bs := [i64]) "vibesat_search_m6"
                      (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                        BitVec.ofNat 64 fullM6ExtBytes), ()) fun p =>
                      .jump Js1.fst (Arg.var p.fst, ())))
                (.jump Js1.fst (Arg.imm 0, ())))) :
    wp Γ Q X ePP m2 := by
  subst hePP
  let hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes
  fguard_split heq10 hne10
  · fsteps_straight
    exact hJ 10#64 m2 ⟨h2, ext2, vs2, memLen2, hm62, hcomp2, hb2, hl2, hml2, hcap2,
      .inr (.inl rfl), fun h => absurd h (by decide), fun _ => h10_2 heq10, hm2⟩
  · refine wp_join_state (fun rv : BitVec 64 => (rv, ()))
      (WasmL30DetInv cnf_ptr work_ptr vmCtx memBase memLen memCap cnfBytes h0 cnf Pad R) ?_ ?_
    · intro _ rv m_j hm_j; fsteps_straight; exact hJ rv m_j hm_j
    · intro _ hJsub
      fguard_split hne0 _
      · have heq1 : pp = 1#64 := by
          rcases hpp with rfl | rfl | rfl | rfl
          · exact absurd rfl hne0
          · rfl
          · exact absurd rfl hne10
          · exact absurd rfl hne20
        obtain ⟨hsp2, hlvl2⟩ := h1_2 heq1
        let h2_rng := h2.set_rng_state 0#64
        have hv_rng : searchView h2_rng = searchView h2 := rfl
        have hb2r := searchHdrBounds_of_view hv_rng hb2
        have hl2r := arrLensOk_of_cfgEq rfl hl2
        have hsp2r := searchSparseInv_of_view hv_rng hsp2
        have hcr : CompactCfgCompat h0 h2_rng := hcomp2.trans (.of_cfgEq rfl)
        fsteps_straight
        have hst := det_fullHdr_store64_off (off := 944) (by decide)
          (FullHdr.set_rng_state_toBytes h2 0#64) (fperm% hm2)
        refine FC.C0Stepper.wp_store_bits_of _ _ _ 64 8 _ _ _ _ rfl hst.1 ?_
        dsimp only [Arg.val]
        c0_hcall hSearch
        refine ⟨Ref.shiftDownCnf cnf, h2_rng, ext2, vs2,
          ArrSet h2_rng (ArrayFieldTag.all.filter (· ∉ searchArrs)) vs2 ⋆
            bytes cnf_ptr cnfBytes ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
            wasmOptFrame vmCtx memBase memLen2 memCap R,
          hAll2.congr_cfgEq rfl, hSwp2.congr_cfgEq rfl, hm62, hb2r,
          arrLensOk_subset (by decide) hl2r, hsp2r, hlvl2, ?_,
          fun rs h3 ext3 vs3 m3 hm63 hcomp3 hb3 hl3 hrs h20_3 h10_3 hm3 => ?_⟩
        · have hm2r := hst.2
          rw [ArrSet.carve searchArrs (by decide) ArrayFieldTag.all_nodup searchArrs_nodup] at hm2r
          dsimp only [SearchMem]
          rw [hcr.swpSchedRegion_eq,
            ← ArrSet.congr_hdr (h := h2) (h' := h2_rng) (as := searchArrs) rfl,
            ← ArrSet.congr_hdr (h := h2) (h' := h2_rng)
              (as := ArrayFieldTag.all.filter (· ∉ searchArrs)) rfl]
          exact fperm% hm2r
        · obtain ⟨hl3', hm3'⟩ := searchAll_merge (hp := hp) (ext' := ext3) (m' := m3)
            hcomp3 hl2r hl3 (by dsimp only [SearchMem] at hm3 ⊢; exact fperm% hm3)
          rw [(hcr.trans hcomp3).swpSchedRegion_eq] at hm3'
          fsteps_straight
          exact hJsub rs m3 ⟨h3, ext3, _, memLen2, hm63, hcr.trans hcomp3, hb3, hl3',
            hml2, hcap2, hrs, h20_3, h10_3, fperm% hm3'⟩
      · fsteps_straight
        exact hJsub 0#64 m2 ⟨h2, ext2, vs2, memLen2, hm62, hcomp2, hb2, hl2, hml2, hcap2,
          .inl rfl, fun h => absurd h (by decide), fun h => absurd h (by decide), hm2⟩

public theorem vibesatWasmPostParse_det_wp {Γ : Env} {ρ₁ : Placement}
    (hPrep : Γ.Has "vibesat_preprocess_m6" (detVibesatPreprocessSpec ρ₁))
    (hSearch : Γ.Has "vibesat_search_m6" (detSearchSpec ρ₁))
    (hExtend : Γ.Has "kissat_extend" (detExtendSpec ρ₁))
    (hCheck : Γ.Has "kissat_check_model" (detVibesatCheckModelSpec ρ₁))
    {cnf_ptr work_ptr vmCtx memBase memLen memCap : BitVec 64}
    {cnfBytes : List UInt8} {wlen : Nat}
    {Pad R : Mem 64 → Prop} {h0 h1 : FullHdr} {ext1 : List (BitVec 64)} {vs1 : ArrVals}
    {cnf : CNF Nat} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hAll0 : AllDataArrsInRData ρ₁ h0) (hSwp0 : SwpSchedInRData ρ₁ h0)
    (hwp_base : work_ptr = ρ₁.base 1) (hwlen_eq : wlen = 3456 + ρ₁.size 2)
    (hcarve : ρ₁.base 2 = ρ₁.base 1 + 3456#64)
    (hpad0 : alignPad work_ptr = 0)
    (hvm_ok : vmCtx ≠ 0#64 → memBase = ρ₁.base 3 ∧ memCap.toNat ≤ ρ₁.size 3)
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_w64 : work_ptr.toNat + wlen < 2 ^ 64)
    (hfit_w : alignPad work_ptr ≤ wlen) (hwlen : wlen ≤ 2 ^ 64)
    (hmd0 : h0.min_depth.toNat ≤ 1000) (hb0 : SearchHdrBounds h0)
    (hparse : Ref.parseDimacs cnfBytes = some cnf)
    (hmv_eq : h1.d.mv = h0.d.mv)
    (hcap0 : vmCtx ≠ 0#64 → memLen.toNat ≤ memCap.toNat)
    (hm61 : M6Geom
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes) ext1)
    (hcomp1 : CompactCfgCompat h0 h1) (hb1 : SearchHdrBounds h1)
    (hl1 : ArrLensOk h1 ArrayFieldTag.all vs1)
    (hsp1 : SearchSparseInv (Ref.shiftDownCnf cnf) h1 vs1) (hlvl1 : h1.cur_level = 0#64)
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
      ArrSet h1 ArrayFieldTag.all vs1 ⋆ swpSchedRegion h0 ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆
      wasmOptFrame vmCtx memBase memLen memCap R) m1)
    (hk : ∀ r' memLen' m',
      memLen.toNat ≤ memLen'.toNat →
      (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf', Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Unsat) →
      (r' = 10#64 →
        (∃ cnf' α, Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Sat α) ∧
        ∃ vp mv_w : BitVec 64,
          loadVal m' i64 (work_ptr + 2368#64) = some vp ∧
          loadVal m' i64 (work_ptr + 2304#64) = some mv_w ∧
          3456 ≤ (vp - work_ptr).toNat ∧
          (vp - work_ptr).toNat + 2 * mv_w.toNat ≤ wlen) →
      WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
        (fun hm => (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) hm) m' →
      Q (r', ()) m')
    {ePP0 : Expr Val Cont [i64]}
    (hePP0 : ePP0 = .load i64
      (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
        BitVec.ofNat 64 fullM6ExtBytes)) fun ld =>
      .call (as := [i64, i64]) (bs := [i64]) "vibesat_preprocess_m6"
        (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
          BitVec.ofNat 64 fullM6ExtBytes), Arg.var vmCtx, ()) fun p22 =>
        .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p22.fst, Arg.imm 20, ())) fun p23 =>
          .jnz (Arg.var p23.fst) (.ret (Arg.imm 20, ()))
            (.group (sig := [[i64]])
              (fun _ => .cons (fun p24 =>
                .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p24.fst, Arg.imm 10, ()))
                  fun p25 =>
                  .jnz (Arg.var p25.fst)
                    (.call (as := [i64]) (bs := []) "kissat_extend"
                      (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                        BitVec.ofNat 64 fullM6ExtBytes), ()) fun _ =>
                      .store (t := i64) (Arg.var ld)
                        (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                          BitVec.ofNat 64 fullM6ExtBytes))
                        (.let_ (op2 (.add i64)
                          (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                            BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 768)) fun p27 =>
                          .load i64 (Arg.var p27.fst) fun ld1 =>
                            .let_ (op2 (.sub i64) (Arg.var ld1) (Arg.var ld)) fun p28 =>
                              .let_ (op2 (.add i64)
                                (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                                  BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 784)) fun p29 =>
                                .store (t := i64) (Arg.var p28.fst) (Arg.var p29.fst)
                                  (.let_ (op2 (.add i64)
                                    (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                                      BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 64)) fun p33 =>
                                    .load i64 (Arg.var p33.fst) fun ld2 =>
                                      .call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                                        "kissat_check_model"
                                        (Arg.var cnf_ptr,
                                          Arg.var (cnf_ptr + BitVec.ofNat 64 cnfBytes.length),
                                          Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                                            BitVec.ofNat 64 fullM6ExtBytes),
                                          Arg.var ld2, Arg.var ld, ()) fun p =>
                                        .group (sig := [[i64]])
                                          (fun _ => Blocks.cons (fun p =>
                                            .ret (Arg.var p.fst, ())) .nil)
                                          (fun Js =>
                                            .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                              (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                                              .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 10, ()))
                                                (.jump Js.fst (Arg.imm 0, ()))))))
                    (.ret (Arg.var p24.fst, ()))) .nil)
              fun Js =>
                .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p22.fst, Arg.imm 10, ()))
                  fun p24 =>
                  .jnz (Arg.var p24.fst) (.jump Js.fst (Arg.imm 10, ()))
                    (.group (sig := [[i64]])
                      (fun _ => .cons (fun p => .jump Js.fst (Arg.var p.fst, ())) .nil)
                      fun Js1 =>
                        .let_ (Op.mk (.cmp .ne i64 .bool rfl)
                          (Arg.var p22.fst, Arg.imm 0, ())) fun p25 =>
                          .jnz (Arg.var p25.fst)
                            (.let_ (op2 (.add i64)
                              (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                                BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 944)) fun p27 =>
                              .store (t := i64) (Arg.imm 0) (Arg.var p27.fst)
                                (.call (as := [i64]) (bs := [i64]) "vibesat_search_m6"
                                  (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                                    BitVec.ofNat 64 fullM6ExtBytes), ()) fun p =>
                                  .jump Js1.fst (Arg.var p.fst, ())))
                            (.jump Js1.fst (Arg.imm 0, ()))))) :
    wp Γ Q X ePP0 m1 := by
  subst hePP0
  let hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes
  refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ (det_fullHdr_load_mv (hp := hp) (fperm% hm1)) ?_
  let R_prep := ArrSet h1 (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs1 ⋆
    bytes cnf_ptr cnfBytes ⋆ Pad ⋆ region work_ptr (alignPad work_ptr)
  have hm_carve := prepAll_carve (hp := hp)
    (R := bytes cnf_ptr cnfBytes ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆ wasmOptFrame vmCtx memBase memLen memCap R)
    (h := h1) (vs := vs1) (m := m1)
    (by rw [hcomp1.swpSchedRegion_eq]; exact fperm% hm1)
  have hm_prep_opt : (SearchPrepMem hp h1 ext1 vs1 ⋆
      wasmOptFrame vmCtx memBase memLen memCap (R_prep ⋆ R)) m1 := by
    rw [wasmOptFrame_pull]; dsimp only [R_prep]; fperm hm_carve
  c0_hcall hPrep
  refine ⟨Ref.shiftDownCnf cnf, h1, ext1, vs1, memBase, memLen, memCap, R_prep ⋆ R,
    hAll0.congr_compat hcomp1, hSwp0.congr_compat hcomp1, hvm_ok, hm61, hb1,
    arrLensOk_subset (by decide) hl1, hsp1, hlvl1,
    wasmMemInv_unpack hcap0 hm_prep_opt,
    fun pp h2 ext2 vs2 memLen2 m2 hm62 hcomp2 hb2 hl2 hml2 hpp _ h20_2 h1_2 h10_2 hm2_w => ?_⟩
  obtain ⟨hcap2, hm2_opt⟩ := wasmMemInv_pack hm2_w
  rw [wasmOptFrame_pull] at hm2_opt
  obtain ⟨heq_in2, hl2', hm2'⟩ := prepAll_merge (hp := hp) (ext' := ext2) (m' := m2) hcomp2 hl1 hl2
    (R := bytes cnf_ptr cnfBytes ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
      wasmOptFrame vmCtx memBase memLen2 memCap R)
    (by dsimp only [R_prep, SearchPrepMem] at hm2_opt ⊢; exact fperm% hm2_opt)
  rw [(hcomp1.trans hcomp2).swpSchedRegion_eq] at hm2'
  fguard_split heq20 hne20
  · fsteps_straight
    have hm_opt := restore_work_region_from_hdr (Pad := swpSchedRegion h0 ⋆ Pad)
      (m := m2) (R := wasmOptFrame vmCtx memBase memLen2 memCap R)
      hwlen hfit_w hmd0 hm62 (hcomp1.trans hcomp2) hb2 hl2'
      (fun mb hmb => hreg mb (fperm% hmb)) (fperm% hm2')
    exact hk 20#64 memLen2 m2 hml2 (.inr (.inr rfl))
      (fun _ => ⟨cnf, hparse,
        Ref.shiftDownCnf_unsat (parseDimacs_cnfVarsPos hparse) (h20_2 heq20)⟩)
      (fun h => absurd h (by decide))
      (wasmMemInv_unpack hcap2 (fperm% hm_opt))
  · refine wp_join_state (fun rv : BitVec 64 => (rv, ()))
      (WasmL30DetInv cnf_ptr work_ptr vmCtx memBase memLen memCap cnfBytes h0 cnf Pad R) ?_ ?_
    · intro _ rv m_j ⟨h3, ext3, vs3, memLen3, hm63, hcomp3, hb3, hl3, hml3, hcap3,
          hrv, h20_3, h10_3, hm_j⟩
      rw [hmv_eq]
      exact vibesatWasmL30_det_wp hExtend hCheck hAll0 hwp_base hwlen_eq hcarve hpad0
        hfit_cnf hfit_w64 hfit_w hwlen hmd0 hb0 hparse hml3 hcap3 hm63 hcomp3 hb3 hl3 hrv h20_3
        h10_3 hreg (fperm% hm_j) hk rfl
    · intro J hJ
      exact vibesatWasmPostPrep_det_wp hSearch (hAll0.congr_compat (hcomp1.trans hcomp2))
        (hSwp0.congr_compat (hcomp1.trans hcomp2)) hm62
        (hcomp1.trans hcomp2) hb2 hl2' hml2 hcap2 hpp hne20
        (fun eq1 => ⟨searchSparseInv_congr_prep heq_in2 (h1_2 eq1).1, (h1_2 eq1).2⟩)
        h10_2 (fperm% hm2') hJ rfl

end LeanQbe.T.Examples.Vibesat.DetReloc
