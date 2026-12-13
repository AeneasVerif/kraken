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
import LeanQbe.T.Examples.Kissat.Proofs.Search.SolveBytesHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Vibesat Staged Post-Parse WP & Init Adapters (`Vibesat.DetReloc.DetWasmStages`)

Splits the post-parse (`vibesatWasmPostParse_det_wp`) and init-to-`ArrSet` bridge helpers
(`vibesatInitVsOfDynArrs`, `vibesat_init_arrs_to_arrSet`, `vibesat_init_regs_to_init_regs`,
`vibesat_init_sparse_inv_empty`) out of `Vibesat.DetReloc.DetWasmWP` to keep every file `< 1500`
lines (`P0-5`). Zero `Kissat.Proof.*` imports, zero `Amd64`/`Arm64` imports (`module`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std Std.Internal.Sat Std.ExtHashMap Kraken.Bedrock2.Test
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

private theorem fullHdr_load_mv {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ R) m) : loadVal m i64 hp = some h.d.mv := by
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
  dsimp only [arrAtom, vibesatInitVsOfDynArrs, i8, i32, Spec.Internal.initPad,
    Spec.Internal.initPadBytes, Spec.Internal.initPadU32A, Spec.Internal.initPadU32B,
    Spec.Internal.initPadU32C] at hm ⊢
  simp only [array64_eq_array] at hm ⊢
  framecalc using hm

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
  simp only [h1, h4, h8, Nat.mul_one, show ∀ n : Nat, 2 * n * 4 = 8 * n from fun _ => by omega,
    show ∀ n : Nat, 4 * n * 4 = 16 * n from fun _ => by omega,
    show ∀ n : Nat, 3 * n * 4 = 12 * n from fun _ => by omega,
    show 64 * 4 = 256 from rfl, show 16 * 4 = 64 from rfl,
    Nat.mul_comm hd.max_vars.toNat 4, Nat.mul_comm hd.max_vars.toNat 8,
    Nat.mul_comm (hd.max_vars.toNat + 1) 4, Nat.mul_comm hd.arena_cap.toNat 4,
    Nat.mul_comm hd.wcap.toNat 4, Nat.mul_comm hd.red_cap.toNat 4,
    Nat.mul_comm hd.extend_cap.toNat 4, Nat.mul_comm hd.scratch_cap.toNat 4] at hm
  dsimp only [Kissat.Proofs.Internal.initArrsRegionsMem, Spec.Internal.initPad] at hm ⊢
  framecalc using hm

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
    simp only [watchOff, watchSize, vs0, vibesatInitVsOfDynArrs, List.getElem?_replicate]
    constructor <;> split <;> rfl
  have hlay : WatchStackLayout h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk :=
    { bounds := fun l _ => by rw [hwl1, (hw0 l).1, (hw0 l).2]; omega
      pos_off := fun l _ h => by rw [(hw0 l).2] at h; omega
      disjoint := fun l1 _ _ _ _ h => by rw [(hw0 l1).2] at h; omega
      no_sentinel := fun l _ _ h => by rw [(hw0 l).2] at h; omega }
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
        unfold ModeWatchesInv
        rw [ite_eq_left hdm]
        exact ⟨hlay, fun l _ => by rw [(hw0 l).2]; exact .empty⟩
      cur_level_le := by rw [hcl0, hte0]; omega
      trail_lits_lt := fun i hi => by omega
      trail_vars_nodup := fun i _ hi => by omega
      vals_domain := fun l _ => by
        left; simp [vs0, vibesatInitVsOfDynArrs, List.getElem?_replicate]; split <;> rfl
      vals_neg_iff := fun l _ =>
        ⟨fun h => by
          simp only [vs0, vibesatInitVsOfDynArrs, List.getElem?_replicate] at h
          split at h <;> exact absurd h (by decide),
         fun h => by
          simp only [vs0, vibesatInitVsOfDynArrs, List.getElem?_replicate] at h
          split at h <;> exact absurd h (by decide)⟩
      trail_vals_true := fun i hi => by omega
      vals_pos_on_trail := fun l _ h1 _ => by
        simp only [vs0, vibesatInitVsOfDynArrs, List.getElem?_replicate] at h1
        split at h1 <;> exact absurd h1 (by decide)
      vals_lvl_le := fun l _ h1 => by
        simp only [vs0, vibesatInitVsOfDynArrs, List.getElem?_replicate] at h1
        split at h1 <;> exact absurd h1 (by decide)
      dec_earliest := fun i _ hi => by omega
      levels_inhabited := fun L h1 hL => by omega
      vals_level0_sound := fun l _ h1 => by
        simp only [vs0, vibesatInitVsOfDynArrs, List.getElem?_replicate] at h1
        split at h1 <;> exact absurd h1 (by decide)
      trail_pos_inv := fun i hi => by omega
      vals_level0_rsn_none := fun l _ h1 => by
        simp only [vs0, vibesatInitVsOfDynArrs, List.getElem?_replicate] at h1
        split at h1 <;> exact absurd h1 (by decide)
      frame_trail_lt := fun L hL => by
        rw [hcl0] at hL; have hLz : L = 0 := Nat.le_zero.mp hL; subst hLz; simp [hte0]
      frame_trail_mono := fun L1 L2 _ hL2 => by
        simp only [vs0, vibesatInitVsOfDynArrs, List.getElem?_replicate]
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
        ⟨fun v _ => by simp [vs0, vibesatInitVsOfDynArrs, List.getElem?_replicate]; split <;> rfl,
         fun l _ => by simp [vs0, vibesatInitVsOfDynArrs, List.getElem?_replicate]; split <;> rfl⟩
      arena_nodup := fun _ h => by rw [hrefs] at h; cases h
      last_learned := fun i _ => Or.inl (by
        simp only [vs0, vibesatInitVsOfDynArrs, List.getElem?_replicate]
        split <;> rfl)
      first_red_ok := Or.inl (by rw [← hh]; rfl)
      extend_len_le := by rw [hex]; simp
      dense_zero := hdm
      swp_sched_len_le := by
        have h23 : (List.replicate 64 (0#32 : BitVec 32))[23]? = some 0#32 := rfl
        change (((List.replicate 64 (0#32 : BitVec 32))[23]?.getD 0#32).toNat ≤ _)
        rw [h23]; simp }⟩

/-! ## 2. Staged Post-Parse WP Proofs (`vibesat_solve_bytes_wasm`) -/

private theorem sep_eq_dimacs_move {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (B ⋆ (A ⋆ C ⋆ D)) m := by
  framecalc using h

private theorem sep_dimacs_head {d : KissatDimacs} {hp : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (d.At hp) ⋆ R) m) : loadVal m i64 hp = some d.mv := by
  have hcell : ∃ F : Mem 64 → Prop, (cell64 hp d.mv ⋆ F) m := by
    framecalc using hm
  obtain ⟨_, hF⟩ := hcell
  exact loadVal_cell64 hF

private theorem sep_mid_region_group {A B C D E F G1 G2 G3 G4 G5 G6 : Mem 64 → Prop}
    {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ F ⋆ G1 ⋆ G2 ⋆ G3 ⋆ G4 ⋆ G5 ⋆ G6)) m) :
    ((D ⋆ E ⋆ F) ⋆ (A ⋆ B ⋆ C ⋆ G1 ⋆ G2 ⋆ G3 ⋆ G4 ⋆ G5 ⋆ G6)) m := by
  framecalc using h

private theorem sep_mid_region_ungroup {A B C R1120 G1 G2 G3 G4 G5 G6 : Mem 64 → Prop}
    {m : Mem 64} (h : (R1120 ⋆ (A ⋆ B ⋆ C ⋆ G1 ⋆ G2 ⋆ G3 ⋆ G4 ⋆ G5 ⋆ G6)) m) :
    (A ⋆ B ⋆ R1120 ⋆ C ⋆ G1 ⋆ G2 ⋆ G3 ⋆ G4 ⋆ G5 ⋆ G6) m := by
  framecalc using h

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
  have hk_done : (∀ r' memLen' m',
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
      Q (r', ()) m') ∧ True :=
    ⟨hk, trivial⟩
  clear hk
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
              swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
              wasmOptFrame vmCtx memBase memLen1 memCap R)) m := by
          dsimp only [hp]
          rw [ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp] at hm
          simp only [arrAtom] at hm
          framecalc using hm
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
        have hm2_all : (bytes cnf_ptr cnfBytes ⋆ Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
            ArrSet h1 ArrayFieldTag.all vs2 ⋆ swpSchedRegion h0 ⋆ Pad ⋆
            region work_ptr (alignPad work_ptr) ⋆
            wasmOptFrame vmCtx memBase memLen1 memCap R) m2 := by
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
          ftactic =>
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
              dsimp only [hp]
              rw [ArrSet.extract_filter (ArrayFieldTag.mem_all .values) ArrayFieldTag.all_nodup]
                at *
              have hconv : ∀ m_x,
                  (Eq (h_mv.At hp) ⋆ (arrAtom h1 .values vs2 ⋆
                    (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
                      ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                      swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
                      wasmOptFrame vmCtx memBase memLen1 memCap R))) m_x →
                  (bytes cnf_ptr cnfBytes ⋆ Eq (h_mv.d.At hp) ⋆
                    bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆
                    ((region (hp + 32#64) 32 ⋆ cell64 (hp + 64#64) h1.values ⋆
                      region (hp + 72#64) 1080) ⋆ array64 (hp - 2304#64) ext1 ⋆
                      ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                      swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
                      wasmOptFrame vmCtx memBase memLen1 memCap R)) m_x := by
                intro m_x hm_x
                have hm' : ((Eq (h_mv.d.At hp) ⋆ region (hp + 32#64) 32 ⋆
                    cell64 (hp + 64#64) h1.values ⋆ region (hp + 72#64) 1080) ⋆
                    (bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆
                    (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
                      ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                      swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
                      wasmOptFrame vmCtx memBase memLen1 memCap R))) m_x :=
                  sep_mono2 hhdr_split (fun _ hv => sep_mono hval_b hv) m_x hm_x
                framecalc using hm'
              refine hconv _ ?_
              dsimp only [hp, h_mv]
              framecalc
            intro rchk d' m_chk hrchk hmv_chk hm_chk
            dsimp only [hp] at hm_chk
            have hval_load : loadVal m_chk i64 (work_ptr + 2368#64) = some h1.values := by
              have hcell_chk : ∃ F : Mem 64 → Prop, (cell64 (hp + 64#64) h1.values ⋆ F) m_chk := by
                dsimp only [hp]; framecalc using hm_chk
              obtain ⟨_, hFc⟩ := hcell_chk
              have ha_eq : hp + 64#64 = work_ptr + 2368#64 := by
                dsimp only [hp, fullM6ExtBytes]; rw [hpad0]; bv_omega
              rw [← ha_eq]; exact loadVal_cell64 hFc
            have hmv_load : loadVal m_chk i64 (work_ptr + 2304#64) = some d'.mv := by
              have ha_eq : hp = work_ptr + 2304#64 := by
                dsimp only [hp, fullM6ExtBytes]; rw [hpad0]; bv_omega
              rw [← ha_eq]
              dsimp only [hp]
              exact sep_dimacs_head (sep_eq_dimacs_move hm_chk)
            have hm_chk_reg : (bytes cnf_ptr cnfBytes ⋆ Eq (d'.At hp) ⋆
                region (hp + 32#64) 1120 ⋆
                bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆
                array64 (hp - 2304#64) ext1 ⋆
                ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
                wasmOptFrame vmCtx memBase memLen1 memCap R) m_chk := by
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
                    region (hp + 72#64) 1080) m_r := sep_mono hr12 hr_m
                have hmrg1 : (region (hp + 32#64) 32 ⋆ region (hp + 64#64) 8) =
                    region (hp + 32#64) 40 := by
                  have hsp := region_split (a := hp + 32#64) (n1 := 32) (n2 := 8) (by decide)
                  rw [show hp + 64#64 = (hp + 32#64) + 32#64 by bv_omega, ← hsp]
                have hmrg2 : (region (hp + 32#64) 40 ⋆ region (hp + 72#64) 1080) =
                    region (hp + 32#64) 1120 := by
                  have hsp := region_split (a := hp + 32#64) (n1 := 40) (n2 := 1080) (by decide)
                  rw [show hp + 72#64 = (hp + 32#64) + 40#64 by bv_omega, ← hsp]
                rw [hmrg1, hmrg2] at hr2'; exact hr2'
              dsimp only [hp] at hreg1120 ⊢
              exact sep_mid_region_ungroup (sep_mono hreg1120 (sep_mid_region_group hm_chk))
            have hm_opt : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
                wasmOptFrame vmCtx memBase memLen1 memCap R) m_chk :=
              restore_work_region_from_vals (Pad := swpSchedRegion h0 ⋆ Pad)
                (R := wasmOptFrame vmCtx memBase memLen1 memCap R)
                hwlen hfit_w hmd0 hm61 hc1 hb1 hl2
                (fun mb hmb => hreg mb (by framecalc using hmb)) (by framecalc using hm_chk_reg)
            have hm_wasm : WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen1 memCap
                (fun hm => (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) hm) m_chk :=
              wasmMemInv_unpack hcap1 (by framecalc using hm_opt)
            refine wp_join_state (fun rv : BitVec 64 => (rv, ()))
              (fun rv m'' => m'' = m_chk ∧ (rv = 0#64 ∨ (rv = 10#64 ∧ rchk = 1#64))) ?_ ?_
            · intro _ rv m'' ⟨hm'', hrv⟩
              rw [hm'']
              sym =>
                fsteps_nogrp
                ftactic =>
                  rcases hrv with rfl | ⟨rfl, hrchk1⟩
                  · exact hk_done.1 0#64 memLen1 m_chk hml1 (.inl rfl)
                      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm_wasm
                  · refine hk_done.1 10#64 memLen1 m_chk hml1 (.inr (.inl rfl))
                      (fun h => absurd h (by decide)) ?_ hm_wasm
                    refine fun _ => ⟨?_, h1.values, d'.mv, hval_load, hmv_load, ?_, ?_⟩
                    · have hrun : Spec.Dimacs.runKissatCheckModel cnfBytes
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
                    · have hlo := hvals_rdata.1
                      have hhi := hvals_rdata.2
                      have hr2_eq : (ρ₁.base 2).toNat = work_ptr.toNat + 3456 := by
                        have h12 : ρ₁.base 2 = work_ptr + 3456#64 := by rw [hcarve, hwp_base]
                        rw [h12, BitVec.toNat_add, BitVec.toNat_ofNat]
                        omega
                      have hsub : (h1.values - work_ptr).toNat =
                          h1.values.toNat - work_ptr.toNat := by
                        have hle : work_ptr ≤ h1.values := by rw [BitVec.le_def]; omega
                        rw [BitVec.toNat_sub_of_le hle]
                      omega
                    · have hlo := hvals_rdata.1
                      have hhi := hvals_rdata.2
                      have hmv_le := hmv_chk hrchk1
                      have hsum0 := hb0.bva_sum
                      have hmx_eq : h1.max_vars.toNat = h0.max_vars.toNat :=
                        congrArg BitVec.toNat hc1.max_vars_eq
                      change h0.d.mv.toNat + h0.bva_cap.toNat = h0.max_vars.toNat at hsum0
                      have hr2_eq : (ρ₁.base 2).toNat = work_ptr.toNat + 3456 := by
                        have h12 : ρ₁.base 2 = work_ptr + 3456#64 := by rw [hcarve, hwp_base]
                        rw [h12, BitVec.toNat_add, BitVec.toNat_ofNat]
                        omega
                      have hsub : (h1.values - work_ptr).toNat =
                          h1.values.toNat - work_ptr.toNat := by
                        have hle : work_ptr ≤ h1.values := by rw [BitVec.le_def]; omega
                        rw [BitVec.toNat_sub_of_le hle]
                      rw [List.length_map, hvl2] at hhi
                      change h1.values.toNat + 2 * h1.max_vars.toNat ≤ (ρ₁.base 2).toNat + ρ₁.size 2
                        at hhi
                      omega
            · intro _ _
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨rfl, .inr ⟨rfl, by assumption⟩⟩
                · ftactic => exact ⟨rfl, .inl rfl⟩
    · ftactic =>
        have hm_opt : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
            wasmOptFrame vmCtx memBase memLen1 memCap R) m :=
          restore_work_region_from_hdr (Pad := swpSchedRegion h0 ⋆ Pad)
            (R := wasmOptFrame vmCtx memBase memLen1 memCap R)
            hwlen hfit_w hmd0 hm61 hc1 hb1 hl1
            (fun mb hmb => hreg mb (by framecalc using hmb)) (by framecalc using hm)
        have hm_wasm : WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen1 memCap
            (fun hm => (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) hm) m :=
          wasmMemInv_unpack hcap1 (by framecalc using hm_opt)
        exact hk_done.1 r memLen1 m hml1 hr
          (fun eq20 =>
            ⟨cnf, hparse, Ref.shiftDownCnf_unsat (parseDimacs_cnfVarsPos hparse) (h20 eq20)⟩)
          (fun eq10 => absurd eq10 (by assumption)) hm_wasm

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
  sym =>
    fsteps_nogrp
    · ftactic =>
        have heq10 : pp = 10#64 := by assumption
        exact ⟨h2, ext2, vs2, memLen2, hm62, hcomp2, hb2, hl2, hml2, hcap2,
          .inr (.inl rfl), fun h => absurd h (by decide), fun _ => h10_2 heq10,
          by framecalc using hm2⟩
    · ftactic =>
        refine wp_join_state (fun rv : BitVec 64 => (rv, ()))
          (WasmL30DetInv cnf_ptr work_ptr vmCtx memBase memLen memCap cnfBytes h0 cnf Pad R) ?_ ?_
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
                let h2_rng := h2.set_rng_state 0#64
                have hv_rng : searchView h2_rng = searchView h2 := rfl
                have hb2r := searchHdrBounds_of_view hv_rng hb2
                have hl2r := arrLensOk_of_cfgEq rfl hl2
                have hsp2r := searchSparseInv_of_view hv_rng hsp2
                have hcr : CompactCfgCompat h0 h2_rng := hcomp2.trans (.of_cfgEq rfl)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    c0_hcall hSearch
                    refine ⟨Ref.shiftDownCnf cnf, h2_rng, ext2, vs2,
                      ArrSet h2_rng (ArrayFieldTag.all.filter (· ∉ searchArrs)) vs2 ⋆
                        bytes cnf_ptr cnfBytes ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
                        wasmOptFrame vmCtx memBase memLen2 memCap R,
                      hAll2.congr_cfgEq rfl, hSwp2.congr_cfgEq rfl, hm62, hb2r,
                      arrLensOk_subset (by decide) hl2r, hsp2r,
                      hlvl2, ?_,
                      fun rs h3 ext3 vs3 m3 hm63 hcomp3 hb3 hl3 hrs h20_3 h10_3 hm3 => ?_⟩
                    · unfold SearchMem
                      rw [hcr.swpSchedRegion_eq]
                      dsimp only [h2_rng]
                      rw [← ArrSet.congr_hdr (h := h2) (h' := h2_rng) (as := searchArrs) rfl,
                        ← ArrSet.congr_hdr (h := h2) (h' := h2_rng)
                          (as := ArrayFieldTag.all.filter (· ∉ searchArrs)) rfl]
                      simp only [sep_assoc]
                      rw [← sep_assoc (swpSchedRegion h0),
                        sep_comm (swpSchedRegion h0), sep_assoc,
                        ← sep_assoc (ArrSet h2 searchArrs vs2),
                        ← ArrSet.carve searchArrs (by decide) ArrayFieldTag.all_nodup
                          searchArrs_nodup]
                      framecalc
                    · obtain ⟨hl3', hm3'⟩ := searchAll_merge
                        (hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                          BitVec.ofNat 64 fullM6ExtBytes)
                        (ext' := ext3) (m' := m3) hcomp3 hl2r hl3
                        (by unfold SearchMem at hm3 ⊢; framecalc using hm3)
                      rw [(hcr.trans hcomp3).swpSchedRegion_eq] at hm3'
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact ⟨h3, ext3, _, memLen2, hm63, hcr.trans hcomp3, hb3, hl3',
                            hml2, hcap2, hrs, h20_3, h10_3, by framecalc using hm3'⟩
            · ftactic =>
                exact ⟨h2, ext2, vs2, memLen2, hm62, hcomp2, hb2, hl2, hml2, hcap2,
                  .inl rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
                  by framecalc using hm2⟩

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
  have hk_done : (∀ r' memLen' m',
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
      Q (r', ()) m') ∧ True :=
    ⟨hk, trivial⟩
  clear hk
  rw [wp_load]
  dsimp only [Arg.val]
  refine ⟨h1.d.mv, fullHdr_load_mv (by framecalc using hm1), ?_⟩
  let R_prep := ArrSet h1 (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs1 ⋆
    bytes cnf_ptr cnfBytes ⋆ Pad ⋆ region work_ptr (alignPad work_ptr)
  have hm_carve := prepAll_carve
    (hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
    (R := bytes cnf_ptr cnfBytes ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆ wasmOptFrame vmCtx memBase memLen memCap R)
    (h := h1) (vs := vs1) (m := m1)
    (by rw [hcomp1.swpSchedRegion_eq]; framecalc using hm1)
  have hm_prep_opt : (SearchPrepMem (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
        BitVec.ofNat 64 fullM6ExtBytes) h1 ext1 vs1 ⋆
      wasmOptFrame vmCtx memBase memLen memCap (R_prep ⋆ R)) m1 := by
    rw [wasmOptFrame_pull]
    dsimp only [R_prep]
    exact sep_cast hm_carve (by ac_rfl)
  c0_hcall hPrep
  refine ⟨Ref.shiftDownCnf cnf, h1, ext1, vs1, memBase, memLen, memCap, R_prep ⋆ R,
    hAll0.congr_compat hcomp1, hSwp0.congr_compat hcomp1, hvm_ok, hm61, hb1,
    arrLensOk_subset (by decide) hl1, hsp1, hlvl1,
    wasmMemInv_unpack hcap0 hm_prep_opt,
    fun pp h2 ext2 vs2 memLen2 m2 hm62 hcomp2 hb2 hl2 hml2 hpp _ h20_2 h1_2 h10_2 hm2_w => ?_⟩
  obtain ⟨hcap2, hm2_opt⟩ := wasmMemInv_pack hm2_w
  rw [wasmOptFrame_pull] at hm2_opt
  obtain ⟨heq_in2, hl2', hm2'⟩ := prepAll_merge
    (hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
    (ext' := ext2) (m' := m2) hcomp2 hl1 hl2
    (R := bytes cnf_ptr cnfBytes ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
      wasmOptFrame vmCtx memBase memLen2 memCap R)
    (by
      dsimp only [R_prep] at hm2_opt
      unfold SearchPrepMem at hm2_opt ⊢
      framecalc using hm2_opt)
  rw [(hcomp1.trans hcomp2).swpSchedRegion_eq] at hm2'
  sym =>
    fsteps_nogrp
    · ftactic =>
        have heq20 : pp = 20#64 := by assumption
        have hm_opt := restore_work_region_from_hdr (Pad := swpSchedRegion h0 ⋆ Pad)
          (m := m2) (R := wasmOptFrame vmCtx memBase memLen2 memCap R)
          hwlen hfit_w hmd0 hm62 (hcomp1.trans hcomp2) hb2 hl2'
          (fun mb hmb => hreg mb (by framecalc using hmb))
          (by framecalc using hm2')
        exact hk_done.1 20#64 memLen2 m2 hml2 (.inr (.inr rfl))
          (fun _ => ⟨cnf, hparse,
            Ref.shiftDownCnf_unsat (parseDimacs_cnfVarsPos hparse) (h20_2 heq20)⟩)
          (fun h => absurd h (by decide))
          (wasmMemInv_unpack hcap2 (by framecalc using hm_opt))
    · ftactic =>
        refine wp_join_state (fun rv : BitVec 64 => (rv, ()))
          (WasmL30DetInv cnf_ptr work_ptr vmCtx memBase memLen memCap cnfBytes h0 cnf Pad R) ?_ ?_
        · intro _ rv m_j ⟨h3, ext3, vs3, memLen3, hm63, hcomp3, hb3, hl3, hml3, hcap3,
              hrv, h20_3, h10_3, hm_j⟩
          rw [hmv_eq]
          exact vibesatWasmL30_det_wp hExtend hCheck hAll0 hwp_base hwlen_eq hcarve hpad0
            hfit_cnf hfit_w64 hfit_w hwlen hmd0 hb0 hparse hml3 hcap3 hm63 hcomp3 hb3 hl3 hrv h20_3
            h10_3 hreg (by framecalc using hm_j) hk_done.1 rfl
        · intro J hJ
          exact vibesatWasmPostPrep_det_wp hSearch (hAll0.congr_compat (hcomp1.trans hcomp2))
            (hSwp0.congr_compat (hcomp1.trans hcomp2)) hm62
            (hcomp1.trans hcomp2) hb2 hl2' hml2 hcap2 hpp (by assumption)
            (fun eq1 => ⟨searchSparseInv_congr_prep heq_in2 (h1_2 eq1).1, (h1_2 eq1).2⟩)
            h10_2 (by framecalc using hm2') hJ rfl

end LeanQbe.T.Examples.Vibesat.DetReloc
