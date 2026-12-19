/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck01
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck12
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Parse
public import LeanQbe.T.Examples.Kissat.Spec.Extend
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Search
public import LeanQbe.T.Examples.Kissat.Proofs.Full
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack Kissat `411`-Fn Shard Composition & `FullHdr`/`ArrSet` Relocation
(`SingleFile/UnivNativeBinSlabIndepKissatAll`)

100% arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`):
1. Composes the 12 sharded `t_kernel_rfl` certificates from `KissatCheck01` + `KissatCheck12`
   into `kissat_zsCalleeSpec` & `kissat_zsFnLockstepGood`.
2. Defines `zsRelocFullHdr`, `zsFullHdrWords`, pure invariant preservation (`SearchHdrBounds`,
   `ArrLensOk`, `SearchSparseInv`, `ParseSparseInv`, `ExtendStackOk`), and `ZSMemRel` extraction
   & topological-barrier array transfer (`zs_memRel_fullHdr_extract`, `zs_memRel_bytes_in_top`,
   `zs_memRel_arrSet_transfer`, `zs_memRel_swpSched_transfer`) — ZERO `DetEnv` needed!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepKissatAll leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatAll

open _root_.Std _root_.Std.ExtHashMap
open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Parse
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBoundary
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck01
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck12

public section

/-! ## 1. Composed `411`-Fn Zero-Slack Kissat Lock-Step Certificate -/

@[expose] def kissatZSShardSubsets : List (List Fn) :=
  [ shard01Fns, shard02Fns, shard03Fns, shard04Fns, shard05Fns, shard06Fns,
    shard07Fns, shard08Fns, shard09Fns, shard10Fns, shard11Fns, shard12Fns ]

theorem kissatZSCfg_fieldRangesScalar : kissatZSCfg.fieldRangesScalar = true := rfl

private theorem find_getD_mem_zs {fns : List Fn} {nm : Sym} {d : Fn}
    (h : (fns.find? (·.name == nm)).isSome = true) :
    (fns.find? (·.name == nm)).getD d ∈ fns := by
  cases hf : fns.find? (·.name == nm) with
  | none => simp [hf] at h
  | some fn => exact List.mem_of_find?_eq_some hf

theorem kissatZSShardSubsets_cover :
    ∀ fn ∈ kissatModule.fns, zsSigTableLookup kissatPhaseZSTbl fn.name ≠ [] →
      ∃ s ∈ kissatZSShardSubsets, fn ∈ s := by
  intro fn hmem hne
  change fn ∈ kissatFns at hmem
  unfold kissatFns at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with
    ((((((((((((((((((((((((((((((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) |
      h8) | h9) | h10) | h11) | h12) | h13) | h14) | h15) | h16) | h17) | h18) | h19) | h20) |
      h21) | h22) | h23) | h24) | h25) | h26) | h27) | h28) | h29) | h30) | h31) | h32) |
      h33) | h34) | h35) | h36) | h37) | h38) | h39) | h40)
  · exact ⟨shard01Fns, by simp [kissatZSShardSubsets], by simp [shard01Fns, h0]⟩
  · exact ⟨shard01Fns, by simp [kissatZSShardSubsets], by simp [shard01Fns, h1]⟩
  · exact ⟨shard01Fns, by simp [kissatZSShardSubsets], by simp [shard01Fns, h2]⟩
  · exact ⟨shard01Fns, by simp [kissatZSShardSubsets], by simp [shard01Fns, h3]⟩
  · exact ⟨shard01Fns, by simp [kissatZSShardSubsets], by simp [shard01Fns, h4]⟩
  · exact ⟨shard01Fns, by simp [kissatZSShardSubsets], by simp [shard01Fns, h5]⟩
  · exact ⟨shard02Fns, by simp [kissatZSShardSubsets], by simp [shard02Fns, h6]⟩
  · exact ⟨shard02Fns, by simp [kissatZSShardSubsets], by simp [shard02Fns, h7]⟩
  · exact ⟨shard02Fns, by simp [kissatZSShardSubsets], by simp [shard02Fns, h8]⟩
  · exact ⟨shard02Fns, by simp [kissatZSShardSubsets], by simp [shard02Fns, h9]⟩
  · exact ⟨shard02Fns, by simp [kissatZSShardSubsets],
      by simp [shard02Fns, internalPhaseFns, h10, hne]⟩
  · exact ⟨shard03Fns, by simp [kissatZSShardSubsets], by simp [shard03Fns, h11]⟩
  · exact ⟨shard03Fns, by simp [kissatZSShardSubsets], by simp [shard03Fns, h12]⟩
  · exact ⟨shard03Fns, by simp [kissatZSShardSubsets], by simp [shard03Fns, h13]⟩
  · exact ⟨shard03Fns, by simp [kissatZSShardSubsets], by simp [shard03Fns, h14]⟩
  · exact ⟨shard03Fns, by simp [kissatZSShardSubsets], by simp [shard03Fns, h15]⟩
  · exact ⟨shard04Fns, by simp [kissatZSShardSubsets], by simp [shard04Fns, h16]⟩
  · exact ⟨shard04Fns, by simp [kissatZSShardSubsets], by simp [shard04Fns, h17]⟩
  · exact ⟨shard04Fns, by simp [kissatZSShardSubsets], by simp [shard04Fns, h18]⟩
  · exact ⟨shard04Fns, by simp [kissatZSShardSubsets], by simp [shard04Fns, h19]⟩
  · exact ⟨shard04Fns, by simp [kissatZSShardSubsets], by simp [shard04Fns, h20]⟩
  · exact ⟨shard04Fns, by simp [kissatZSShardSubsets], by simp [shard04Fns, h21]⟩
  · exact ⟨shard05Fns, by simp [kissatZSShardSubsets], by simp [shard05Fns, h22]⟩
  · exact ⟨shard05Fns, by simp [kissatZSShardSubsets], by simp [shard05Fns, h23]⟩
  · exact ⟨shard05Fns, by simp [kissatZSShardSubsets], by simp [shard05Fns, h24]⟩
  · exact ⟨shard05Fns, by simp [kissatZSShardSubsets], by simp [shard05Fns, h25]⟩
  · exact ⟨shard05Fns, by simp [kissatZSShardSubsets], by simp [shard05Fns, h26]⟩
  · exact ⟨shard05Fns, by simp [kissatZSShardSubsets], by simp [shard05Fns, h27]⟩
  · exact ⟨shard06Fns, by simp [kissatZSShardSubsets], by simp [shard06Fns, h28]⟩
  · rw [← List.take_append_drop 16 Congruence.fns] at h29
    rcases List.mem_append.mp h29 with hA | hB
    · exact ⟨shard07Fns, by simp [kissatZSShardSubsets], by simp [shard07Fns, hA]⟩
    · exact ⟨shard08Fns, by simp [kissatZSShardSubsets], by simp [shard08Fns, hB]⟩
  · exact ⟨shard06Fns, by simp [kissatZSShardSubsets], by simp [shard06Fns, h30]⟩
  · exact ⟨shard09Fns, by simp [kissatZSShardSubsets], by simp [shard09Fns, h31]⟩
  · exact ⟨shard10Fns, by simp [kissatZSShardSubsets], by simp [shard10Fns, h32]⟩
  · exact ⟨shard10Fns, by simp [kissatZSShardSubsets], by simp [shard10Fns, h33]⟩
  · exact ⟨shard10Fns, by simp [kissatZSShardSubsets], by simp [shard10Fns, h34]⟩
  · exact ⟨shard11Fns, by simp [kissatZSShardSubsets], by simp [shard11Fns, h35]⟩
  · exact ⟨shard11Fns, by simp [kissatZSShardSubsets], by simp [shard11Fns, h36]⟩
  · exact ⟨shard12Fns, by simp [kissatZSShardSubsets], by simp [shard12Fns, h37]⟩
  · exact ⟨shard12Fns, by simp [kissatZSShardSubsets], by simp [shard12Fns, h38]⟩
  · exact ⟨shard12Fns, by simp [kissatZSShardSubsets], by simp [shard12Fns, h39]⟩
  · exact ⟨shard12Fns, by simp [kissatZSShardSubsets],
      by simp [shard12Fns, searchPhaseFns, h40, hne]⟩

private theorem kissatZSShardSubsets_checked :
    ∀ s ∈ kissatZSShardSubsets,
      ∃ hintsOf, zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl hintsOf s = true := by
  intro s hs
  simp only [kissatZSShardSubsets, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨shard01Hints, shard01_relocChecked⟩
  · exact ⟨shard02Hints, shard02_relocChecked⟩
  · exact ⟨shard03Hints, shard03_relocChecked⟩
  · exact ⟨shard04Hints, shard04_relocChecked⟩
  · exact ⟨shard05Hints, shard05_relocChecked⟩
  · exact ⟨shard06Hints, shard06_relocChecked⟩
  · exact ⟨shard07Hints, shard07_relocChecked⟩
  · exact ⟨shard08Hints, shard08_relocChecked⟩
  · exact ⟨shard09Hints, shard09_relocChecked⟩
  · exact ⟨shard10Hints, shard10_relocChecked⟩
  · exact ⟨shard11Hints, shard11_relocChecked⟩
  · exact ⟨shard12Hints, shard12_relocChecked⟩

theorem kissat_zsCalleeSpec :
    ZSCalleeSpec kissatZSCfg (zsSigTableLookup kissatPhaseZSTbl) kissatModule false :=
  ZSCalleeSpec.of_fnSubsets kissatZSShardSubsets_cover kissatZSShardSubsets_checked

theorem kissat_zsFnLockstepGood {fn : Fn} (hfn : fn ∈ kissatModule.fns) {sig : ZSSig}
    (hsig : sig ∈ zsSigTableLookup kissatPhaseZSTbl fn.name) :
    ZSFnLockstepGood kissatZSCfg kissatModule fn sig := by
  have hne : zsSigTableLookup kissatPhaseZSTbl fn.name ≠ [] := by
    intro h; rw [h] at hsig; cases hsig
  obtain ⟨s, hs_mem, hfn_s⟩ := kissatZSShardSubsets_cover fn hfn hne
  obtain ⟨hintsOf, hshard⟩ := kissatZSShardSubsets_checked s hs_mem
  have hall := List.all_eq_true.mp hshard fn hfn_s
  dsimp only [zsFnRelocCheckTbl] at hall
  exact zsFnRelocCheck_lockstep kissat_zsCalleeSpec (List.all_eq_true.mp hall sig hsig)

theorem zsFnInitArenas_mem : fnInitArenas ∈ kissatModule.fns := by
  have h : fnInitArenas ∈ Internal.fns := find_getD_mem_zs (by decide)
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

theorem zsFnInitStateImpl_mem : fnInitStateImpl ∈ kissatModule.fns := by
  have h : fnInitStateImpl ∈ Internal.fns := find_getD_mem_zs (by decide)
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

theorem zsFnInitState_mem : fnInitState ∈ kissatModule.fns := by
  have h : fnInitState ∈ Internal.fns := find_getD_mem_zs (by decide)
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

theorem zsFnInitWorkspace_mem : fnInitWorkspace ∈ kissatModule.fns := by
  have h : fnInitWorkspace ∈ Internal.fns := find_getD_mem_zs (by decide)
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

theorem zsFnSolveBytesSeeded_mem : fnSolveBytesSeeded ∈ kissatModule.fns := by
  have h : fnSolveBytesSeeded ∈ Search.fns := find_getD_mem_zs (by decide)
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

theorem zsFnSolveBytes_mem : fnSolveBytes ∈ kissatModule.fns := by
  have h : fnSolveBytes ∈ Search.fns := find_getD_mem_zs (by decide)
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

/-! ## 2. `zsRelocFullHdr`, Word Decomposition, & Pure Invariant Preservation -/

@[expose] def zsRelocFullHdr (hd : FullHdr) (δ_in δ_data : BitVec 64) : FullHdr :=
  { hd with
    d := { hd.d with cur := hd.d.cur + δ_in }
    values := hd.values + δ_data
    mark := hd.mark + δ_data
    level := hd.level + δ_data
    reason := hd.reason + δ_data
    trail := hd.trail + δ_data
    watch_vec := hd.watch_vec + δ_data
    arena := hd.arena + δ_data
    watch_stk := hd.watch_stk + δ_data
    delayed := hd.delayed + δ_data
    tmp_lits := hd.tmp_lits + δ_data
    heap := hd.heap + δ_data
    pos := hd.pos + δ_data
    score := hd.score + δ_data
    phases := hd.phases + δ_data
    min_stk := hd.min_stk + δ_data
    min_clr := hd.min_clr + δ_data
    trail_pos := hd.trail_pos + δ_data
    q_prev := hd.q_prev + δ_data
    q_next := hd.q_next + δ_data
    q_stamp := hd.q_stamp + δ_data
    phases_target := hd.phases_target + δ_data
    phases_best := hd.phases_best + δ_data
    wsort := hd.wsort + δ_data
    shrink_stk := hd.shrink_stk + δ_data
    red_refs := hd.red_refs + δ_data
    glue_used := hd.glue_used + δ_data
    flags := hd.flags + δ_data
    lit_mark := hd.lit_mark + δ_data
    repr := hd.repr + δ_data
    sim_sig := hd.sim_sig + δ_data
    frame_trail := hd.frame_trail + δ_data
    frame_dec := hd.frame_dec + δ_data
    work_stk1 := hd.work_stk1 + δ_data
    work_stk2 := hd.work_stk2 + δ_data
    tarjan_mark := hd.tarjan_mark + δ_data
    tarjan_reach := hd.tarjan_reach + δ_data
    walk_vals := hd.walk_vals + δ_data
    walk_best := hd.walk_best + δ_data
    extend_stk := hd.extend_stk + δ_data
    scratch_buf := hd.scratch_buf + δ_data
    last_learned := hd.last_learned + δ_data }

@[expose] def zsFullHdrWords0 (h : FullHdr) : List (BitVec 64) :=
  [h.d.mv, h.d.nc, h.d.cur, h.d.val,
   h.arena_cap, h.wcap, h.arena_len, h.wlen,
   h.values, h.mark, h.level, h.reason, h.trail,
   h.watch_vec, h.arena, h.watch_stk, h.delayed, h.tmp_lits,
   h.trail_end, h.propagated, h.cur_level, h.fuel, h.confl_ref,
   h.tmp_cnt, h.tmp_len, h.heap, h.pos, h.score,
   h.phases, h.min_stk, h.min_clr, h.heap_len, h.scinc,
   h.min_depth, h.min_clr_len, h.min_clr_full]

@[expose] def zsFullHdrWords1 (h : FullHdr) : List (BitVec 64) :=
  [h.rel_period, h.rel_limit, h.rel_wait, h.rel_u, h.rel_v, h.rel_trigger,
   h.conflicts, h.learned_lits, h.min_removed, h.trail_pos, h.q_prev, h.q_next,
   h.q_stamp, h.phases_target, h.phases_best, h.wsort, h.shrink_stk, h.red_refs,
   h.glue_used, h.red_cap, h.delayed_cap, h.delayed_len, h.wusable, h.arena_garbage,
   h.first_reducible, h.num_irred, h.num_redundant, h.num_binary, h.unflushed, h.probing,
   h.confl_type, h.confl_lit0, h.confl_lit1, h.stable, h.switched, h.mode_count]

@[expose] def zsFullHdrWords2 (h : FullHdr) : List (BitVec 64) :=
  [h.mode_confl_lim, h.mode_tick_lim, h.mode_saved_ticks, h.search_ticks, h.q_first, h.q_last,
   h.q_search_idx, h.q_search_stamp, h.q_cur_stamp, h.target_assigned, h.best_assigned,
   h.rephase_limit, h.rephased, h.reduce_limit, h.reductions, h.tier1, h.tier2, h.restarts,
   h.restart_limit, h.ema_fast_biased, h.ema_fast_exp, h.ema_slow_biased, h.ema_slow_exp, h.oom,
   h.max_vars, h.cur_vars, h.bva_cap, h.unassigned, h.flags, h.lit_mark, h.repr, h.sim_sig,
   h.frame_trail, h.frame_dec, h.work_stk1, h.work_stk2]

@[expose] def zsFullHdrWords3 (h : FullHdr) : List (BitVec 64) :=
  [h.tarjan_mark, h.tarjan_reach, h.walk_vals, h.walk_best,
   h.extend_stk, h.extend_cap, h.extend_len,
   h.scratch_buf, h.scratch_cap, h.last_learned,
   h.rng_state, h.chrono_levels, h.otfs_cnt, h.eager_sub_cnt,
   h.probe_limit, h.probings, h.elim_limit, h.eliminations,
   h.elim_bound, h.dense_mode, h.inconsistent, h.iterating,
   h.hbr_cnt, h.trans_cnt, h.viv_cnt, h.subst_cnt,
   h.cong_cnt, h.sweep_cnt, h.bve_cnt, h.bce_cnt,
   h.bva_cnt, h.walk_cnt_stat, h.fwd_sub_cnt, h.fwd_str_cnt,
   h.ant_sz, h.res_sz]

@[expose] def zsFullHdrWords (h : FullHdr) : List (BitVec 64) :=
  zsFullHdrWords0 h ++ zsFullHdrWords1 h ++ zsFullHdrWords2 h ++ zsFullHdrWords3 h

@[expose] def zsWordsToBytes (ws : List (BitVec 64)) : List UInt8 :=
  ws.flatMap fun w => Int.toBytes 8 w.toInt

@[expose] def zsRelocFullHdrWord (j : Nat) (w δ_in δ_data : BitVec 64) : BitVec 64 :=
  match fullM6HdrDesc.slotKind (288 + j) with
  | .ptr 0 true => w + δ_in
  | .ptr 2 true => w + δ_data
  | _ => w

theorem zsFullHdrWords_length (hd : FullHdr) : (zsFullHdrWords hd).length = 144 := by
  simp only [zsFullHdrWords, List.length_append]; rfl

theorem zsFullHdrWords_relocate (hd : FullHdr) (δ_in δ_data : BitVec 64) :
    zsFullHdrWords (zsRelocFullHdr hd δ_in δ_data) =
      (zsFullHdrWords hd).mapIdx (fun j w => zsRelocFullHdrWord j w δ_in δ_data) := by
  t_kernel_rfl

theorem zsFullHdrToBytes_eq_wordsToBytes (hd : FullHdr) :
    hd.toBytes = zsWordsToBytes (zsFullHdrWords hd) := by
  simp only [FullHdr.toBytes, KissatDimacs.toBytes, zsFullHdrWords, zsFullHdrWords0,
    zsFullHdrWords1, zsFullHdrWords2, zsFullHdrWords3, zsWordsToBytes, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem zs_arrayFieldTag_ptr_reloc (h : FullHdr) (δ_in δ_data : BitVec 64) (a : ArrayFieldTag) :
    ArrayFieldTag.ptr (zsRelocFullHdr h δ_in δ_data) a = ArrayFieldTag.ptr h a + δ_data := by
  cases a <;> rfl

theorem zs_expectedArrLen_reloc (h : FullHdr) (δ_in δ_data : BitVec 64) (a : ArrayFieldTag) :
    expectedArrLen (zsRelocFullHdr h δ_in δ_data) a = expectedArrLen h a := by
  cases a <;> rfl

theorem zs_swpSchedBytes_reloc (h : FullHdr) (δ_in δ_data : BitVec 64) :
    swpSchedBytes (zsRelocFullHdr h δ_in δ_data) = swpSchedBytes h := rfl

theorem zs_denseHdrBounds_reloc {h : FullHdr} (δ_in δ_data : BitVec 64)
    (hb : DenseHdrBounds h) : DenseHdrBounds (zsRelocFullHdr h δ_in δ_data) :=
  ⟨hb.max_vars_lt, hb.arena_cap_lt, hb.wcap_lt, hb.cur_vars_le, hb.arena_len_le,
   hb.wlen_le, hb.trail_end_le, hb.propagated_le⟩

theorem zs_searchHdrBounds_reloc {h : FullHdr} (δ_in δ_data : BitVec 64)
    (hb : SearchHdrBounds h) : SearchHdrBounds (zsRelocFullHdr h δ_in δ_data) :=
  ⟨zs_denseHdrBounds_reloc δ_in δ_data hb.dense, hb.tmp_len_le, hb.min_clr_len_le, hb.mv_lt,
   hb.nc_lt, hb.bva_sum, hb.delayed_cap_lt, hb.red_cap_lt, hb.extend_cap_lt, hb.scratch_cap_lt⟩

theorem zs_arrLensOk_reloc {h : FullHdr} (δ_in δ_data : BitVec 64)
    {as : List ArrayFieldTag} {vs : ArrVals} (hl : ArrLensOk h as vs) :
    ArrLensOk (zsRelocFullHdr h δ_in δ_data) as vs := by
  intro a ha; rw [zs_expectedArrLen_reloc]; exact hl a ha

theorem zs_extendStackOk_reloc {h : FullHdr} (δ_in δ_data : BitVec 64)
    {vals : List (BitVec 8)} {fl ext : List (BitVec 32)} (hok : ExtendStackOk h vals fl ext) :
    ExtendStackOk (zsRelocFullHdr h δ_in δ_data) vals fl ext :=
  ⟨hok.vals_len, hok.fl_len, hok.ext_len, hok.el_le, hok.mv_bound, hok.ec_bound⟩

private theorem zs_coreWitnessInv_reloc {F0 : CNF Nat} {F_cur : List (List Nat)}
    (h : FullHdr) (δ_in δ_data : BitVec 64) {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) :
    CoreWitnessInv F0 F_cur (zsRelocFullHdr h δ_in δ_data) vs :=
  ⟨hw.ext_sound, hw.inconsistent_sound, hw.arena, hw.watches, hw.cur_level_le,
   hw.trail_lits_lt, hw.trail_vars_nodup, hw.vals_domain, hw.vals_neg_iff, hw.trail_vals_true,
   hw.vals_pos_on_trail, hw.vals_lvl_le, hw.dec_earliest, hw.levels_inhabited,
   hw.vals_level0_sound, hw.trail_pos_inv, hw.vals_level0_rsn_none, hw.frame_trail_lt,
   hw.frame_trail_mono, hw.frame_trail_before_lt, hw.reason_inv, hw.reason_lit_mem, hw.srch_ok⟩

theorem zs_searchSparseInv_reloc {F0 : CNF Nat} (h : FullHdr) (δ_in δ_data : BitVec 64)
    {vs : ArrVals} (hs : SearchSparseInv F0 h vs) :
    SearchSparseInv F0 (zsRelocFullHdr h δ_in δ_data) vs := by
  obtain ⟨F_cur, hw⟩ := hs
  exact ⟨F_cur, zs_coreWitnessInv_reloc h δ_in δ_data hw.witness, hw.watch_ok, hw.frame_dec_ok,
    hw.marks_clear, hw.arena_nodup, hw.last_learned, hw.first_red_ok, hw.extend_len_le,
    hw.dense_zero, hw.swp_sched_len_le⟩

theorem zs_parseSparseInv_reloc {F0 : CNF Nat} (h : FullHdr) (δ_in δ_data : BitVec 64)
    {vs : ArrVals} (hs : ParseSparseInv F0 h vs) :
    ParseSparseInv F0 (zsRelocFullHdr h δ_in δ_data) vs := by
  obtain ⟨F_cur, hw⟩ := hs
  exact ⟨F_cur, zs_coreWitnessInv_reloc h δ_in δ_data hw.witness, hw.watch_ok, hw.cur_level_zero,
    hw.marks_clear, hw.arena_nodup, hw.last_learned, hw.first_red_ok, hw.extend_len_le,
    hw.dense_zero⟩

theorem zs_initPtrsUpd_reloc (hd : FullHdr) (hdr_addr δ_in δ_data : BitVec 64) (mx : Nat) :
    initPtrsUpd (zsRelocFullHdr hd δ_in δ_data) (hdr_addr + δ_data) mx =
      zsRelocFullHdr (initPtrsUpd hd hdr_addr mx) δ_in δ_data := by
  have hsh : ∀ x y : BitVec 64, x + δ_data + y = x + y + δ_data := fun x y => by ac_rfl
  simp only [initPtrsUpd, zsRelocFullHdr, hsh]

theorem zs_initArenasUpd_reloc (hd : FullHdr) (hdr_addr δ_in δ_data : BitVec 64)
    (mx avail_dyn : Nat) :
    initArenasUpd (zsRelocFullHdr hd δ_in δ_data) (hdr_addr + δ_data) mx avail_dyn =
      zsRelocFullHdr (initArenasUpd hd hdr_addr mx avail_dyn) δ_in δ_data := by
  have hsh : ∀ x y : BitVec 64, x + δ_data + y = x + y + δ_data := fun x y => by ac_rfl
  dsimp only [initArenasUpd]; rw [zs_initPtrsUpd_reloc]; simp only [zsRelocFullHdr, hsh]

/-! ## 3. `ZSMemRel` `FullHdr` Extraction & Bounded-Pointer Topological Transfer -/

private theorem zs_wordsToBytes_length (ws : List (BitVec 64)) :
    (zsWordsToBytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [zsWordsToBytes, List.flatMap_cons, List.length_append, Int.toBytes_length,
      List.length_cons] at ih ⊢; omega

private theorem zs_wordsToBytes_getElem (ws : List (BitVec 64)) (i : Nat) (hi : i < 8 * ws.length) :
    (zsWordsToBytes ws)[i]'(by rw [zs_wordsToBytes_length]; exact hi) =
      (Int.toBytes 8 (ws[i / 8]'(by omega)).toInt)[i % 8]'(by rw [Int.toBytes_length]; omega) := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    simp only [zsWordsToBytes, List.flatMap_cons]
    by_cases hlt : i < 8
    · rw [List.getElem_append_left (by rw [Int.toBytes_length]; exact hlt)]
      have hdiv : i / 8 = 0 := Nat.div_eq_of_lt hlt
      have hmod : i % 8 = i := Nat.mod_eq_of_lt hlt
      simp only [hdiv, hmod, List.getElem_cons_zero]
    · rw [List.getElem_append_right (by rw [Int.toBytes_length]; omega)]
      simp only [Int.toBytes_length]
      have hsub : i - 8 < 8 * ws.length := by simp only [List.length_cons] at hi; omega
      have hrec := ih (i - 8) hsub
      have hdiv : i / 8 = (i - 8) / 8 + 1 := by omega
      have hmod : (i - 8) % 8 = i % 8 := by omega
      simp only [hdiv, hmod, List.getElem_cons_succ] at hrec ⊢; exact hrec

private theorem zs_fullHdr_slotKind_cases (j : Nat) (hj : j < 144) :
    (j = 2 ∧ fullM6HdrDesc.slotKind (288 + j) = .ptr 0 true) ∨
    (j ≠ 2 ∧ fullM6HdrDesc.slotKind (288 + j) = .ptr 2 true) ∨
    (fullM6HdrDesc.slotKind (288 + j) = .scal) := by
  unfold fullM6HdrDesc ZSStructDesc.slotKind
  have hbd : 8 * (288 + j) + 8 ≤ 3456 := by omega
  simp only [hbd, ↓reduceIte]
  cases h : fullM6HdrPtrCells.find? (288 + j) with
  | none => exact Or.inr (Or.inr rfl)
  | some ck =>
    have hmem : ∀ q ∈ zsFullHdrDataPtrQs, q ≠ 2 := by decide
    have hfind : ∀ (qs : List Nat) (t : Trie ZSCellKind) (k : Nat),
        (qs.foldl (fun acc q => acc.insert (288 + q) (.ptr 2 true)) t).find? k =
          if qs.any (fun q => 288 + q == k) then some (.ptr 2 true) else t.find? k := by
      intro qs; induction qs with
      | nil => intro t k; rfl
      | cons q qs ih =>
        intro t k; simp only [List.foldl_cons, List.any_cons]; rw [ih]
        by_cases h1 : qs.any (fun q' => 288 + q' == k) = true
        · simp [h1]
        · simp only [Bool.not_eq_true] at h1
          simp only [h1, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hq : 288 + q = k
          · subst hq; simp [Trie.find?_insert_self]
          · simp only [beq_false_of_ne hq, Bool.false_eq_true, ↓reduceIte]
            exact Trie.find?_insert_ne t (.ptr 2 true) (Ne.symm hq)
    unfold fullM6HdrPtrCells at h; rw [hfind] at h
    split at h
    · next hany =>
      cases h
      obtain ⟨q, hq_mem, hq_eq⟩ := List.any_eq_true.mp hany
      have hjq : j = q := by have := beq_iff_eq.mp hq_eq; omega
      subst hjq; exact Or.inr (Or.inl ⟨hmem j hq_mem, rfl⟩)
    · by_cases hj2 : j = 2
      · subst hj2; rw [Trie.find?_insert_self] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
      · rw [Trie.find?_insert_ne Trie.empty (i := 290) (j := 288 + j)
          (ZSCellKind.ptr 0 true) (by omega), Trie.find?_empty] at h; cases h

/-- Slot index (`0 ≤ j < 144`) of each of the `41` `ArrayFieldTag` pointers inside `FullHdr`. -/
@[expose] def zsArrayFieldSlot : ArrayFieldTag → Nat
  | .values => 8 | .mark => 9 | .level => 10 | .reason => 11 | .trail => 12
  | .watch_vec => 13 | .arena => 14 | .watch_stk => 15 | .delayed => 16 | .tmp_lits => 17
  | .heap => 25 | .pos => 26 | .score => 27 | .phases => 28 | .min_stk => 29 | .min_clr => 30
  | .trail_pos => 45 | .q_prev => 46 | .q_next => 47 | .q_stamp => 48
  | .phases_target => 49 | .phases_best => 50 | .wsort => 51 | .shrink_stk => 52
  | .red_refs => 53 | .glue_used => 54
  | .flags => 100 | .lit_mark => 101 | .repr => 102 | .sim_sig => 103
  | .frame_trail => 104 | .frame_dec => 105 | .work_stk1 => 106 | .work_stk2 => 107
  | .tarjan_mark => 108 | .tarjan_reach => 109 | .walk_vals => 110 | .walk_best => 111
  | .extend_stk => 112 | .scratch_buf => 115 | .last_learned => 117

theorem zs_arrayFieldSlot_lt (a : ArrayFieldTag) : zsArrayFieldSlot a < 144 := by
  cases a <;> decide

theorem zs_arrayFieldSlot_kind (a : ArrayFieldTag) :
    fullM6HdrDesc.slotKind (288 + zsArrayFieldSlot a) = .ptr 2 true := by
  cases a <;> decide

theorem zs_arrayFieldSlot_word (hd : FullHdr) (a : ArrayFieldTag) :
    (zsFullHdrWords hd)[zsArrayFieldSlot a]'(by
      rw [zsFullHdrWords_length]; exact zs_arrayFieldSlot_lt a) =
      ArrayFieldTag.ptr hd a := by
  cases a <;> rfl

private theorem zs_fullHdr_union_get?_in {hd : FullHdr} {hp : BitVec 64} {r : Mem 64}
    (hdj : (hd.At hp).inter r = ∅) {i : Nat} (hi : i < 1152) :
    ((hd.At hp).union r).get? (hp + BitVec.ofNat 64 i) =
      some ((zsWordsToBytes (zsFullHdrWords hd))[i]'(by
        rw [zs_wordsToBytes_length, zsFullHdrWords_length]; omega)) := by
  rw [union_comm_of_disjoint _ _ hdj]
  change (r.union (hd.At hp))[hp + BitVec.ofNat 64 i]? = _
  have hga : (hd.At hp)[hp + BitVec.ofNat 64 i]? =
      some ((zsWordsToBytes (zsFullHdrWords hd))[i]'(by
        rw [zs_wordsToBytes_length, zsFullHdrWords_length]; omega)) := by
    change (hd.toBytes.At hp).get? (hp + BitVec.ofNat 64 i) = _
    rw [get?_At_idx hd.toBytes hp i (by omega)
      (by rw [zsFullHdrToBytes_eq_wordsToBytes, zs_wordsToBytes_length,
        zsFullHdrWords_length]; omega),
      zsFullHdrToBytes_eq_wordsToBytes,
      List.getElem?_eq_getElem (by rw [zs_wordsToBytes_length, zsFullHdrWords_length]; omega)]
  have hnot : hp + BitVec.ofNat 64 i ∉ r := by
    intro hmr
    have hbot := eq_empty_iff_forall_not_mem.mp hdj (hp + BitVec.ofNat 64 i)
    rw [inter_eq, mem_inter_iff] at hbot
    exact hbot ⟨mem_iff_isSome_getElem?.mpr (by rw [hga]; rfl), hmr⟩
  rw [union_eq, getElem?_union, Std.ExtHashMap.getElem?_eq_none hnot, Option.or_none, hga]

private theorem zs_fullHdr_loadVal_slot {hd : FullHdr} {hp : BitVec 64} {r m : Mem 64}
    (hu : (hd.At hp).union r = m) (hdj : (hd.At hp).inter r = ∅) {j : Nat} (hj : j < 144) :
    loadVal m i64 (hp + BitVec.ofNat 64 (8 * j)) =
      some ((zsFullHdrWords hd)[j]'(by rw [zsFullHdrWords_length]; exact hj)) := by
  have hbs : m.loadBytes (hp + BitVec.ofNat 64 (8 * j)) 8 =
      some (Int.toBytes 8
        ((zsFullHdrWords hd)[j]'(by rw [zsFullHdrWords_length]; exact hj)).toInt) := by
    rw [zs_loadBytes_eq_some_iff]
    refine ⟨Int.toBytes_length _ _, fun i hi => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hu, zs_fullHdr_union_get?_in hdj (by omega),
      zs_wordsToBytes_getElem (zsFullHdrWords hd) (8 * j +
        i) (by rw [zsFullHdrWords_length]; omega)]
    have hdiv : (8 * j + i) / 8 = j := by omega
    have hmod : (8 * j + i) % 8 = i := by omega
    simp only [hdiv, hmod]
    rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hi)]
  have hlv : loadVal m i64 (hp + BitVec.ofNat 64 (8 * j)) =
      some (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8
        ((zsFullHdrWords hd)[j]'(by rw [zsFullHdrWords_length]; exact hj)).toInt))) := by
    unfold loadVal; dsimp only [Ty.bytes, Ty.size]
    rw [mem_loadInt_def, hbs]; rfl
  rw [hlv, BitVec.ofInt_ofBytes_toBytes 64 8 rfl _]

private theorem zs_toBytes8_ofBytes_ofInt {bs : List UInt8} (hlen : bs.length = 8) :
    Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes bs)).toInt = bs := by
  have h1 : Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes bs)).toInt =
      Int.toBytes 8 (Int.ofBytes bs) := by
    rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := Int.ofBytes bs)]
    congr 1
    simp only [Int.take, BitVec.toInt_eq_msb_cond]
    have hpos : (0 : Int) < (2 : Int) ^ 64 := by decide
    have hmod : (BitVec.ofInt 64 (Int.ofBytes bs)).toNat =
        ((Int.ofBytes bs) % (2 : Int) ^ 64).toNat := by
      rw [BitVec.toNat_ofInt]; rfl
    have hx : (((BitVec.ofInt 64 (Int.ofBytes bs)).toNat : Int)) =
        (Int.ofBytes bs) % (2 : Int) ^ 64 := by
      rw [hmod]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
    rw [hx]
    cases (BitVec.ofInt 64 (Int.ofBytes bs)).msb <;> omega
  rw [h1, ← hlen, Int.toBytes_ofBytes_all]

/-- Extract BOTH the relocated `FullHdr` in `m₂` AND bounded-pointer witnesses (`off ≤ ρ₁.size 2`
for all `41` `ArrayFieldTag` pointers and `off ≤ ρ₁.size 0` for `hd₁.d.cur`) directly from
`ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂`! -/
theorem zs_memRel_fullHdr_extract {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂)
    {hd₁ : FullHdr} {R₁ : Mem 64 → Prop}
    (h1 : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ R₁) m₁) :
    (∃ off ≤ ρ₁.size 0, hd₁.d.cur = ρ₁.base 0 + BitVec.ofNat 64 off) ∧
    (∀ a : ArrayFieldTag, ∃ off ≤ ρ₁.size 2,
      ArrayFieldTag.ptr hd₁ a = ρ₁.base 2 + BitVec.ofNat 64 off) ∧
    ∃ r₂ : Mem 64,
      (Eq ((zsRelocFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)).At
        (ρ₂.base 1 + 2304#64)) ⋆ Eq r₂) m₂ := by
  rw [sep_iff] at h1
  obtain ⟨_, r₁, hu1, hdj1, rfl, _⟩ := h1
  let hp₁ := ρ₁.base 1 + 2304#64
  let hp₂ := ρ₂.base 1 + 2304#64
  let hd₂ := zsRelocFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
  have hr1 : 1 < kissatZSCfg.numRegions := by decide
  have hsd1 : kissatZSCfg.struct? 1 = some fullM6HdrDesc := rfl
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 hr1 fullM6HdrDesc hsd1
  have h2_slot_some : ∀ j < 144,
      (m₂.loadBytes (ρ₂.base 1 + BitVec.ofNat 64 (8 * (288 + j))) 8).isSome := by
    intro j hj
    rw [zs_loadBytes_isSome_iff]
    intro k hk
    have heq2 : ρ₂.base 1 + BitVec.ofNat 64 (8 * (288 + j)) + BitVec.ofNat 64 k =
        ρ₂.base 1 + BitVec.ofNat 64 (2304 + (8 * j + k)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [heq2]
    refine (hm.mappedEq 1 hr1 (2304 + (8 * j + k)) (by omega)).mp ?_
    have heq1 : ρ₁.base 1 + BitVec.ofNat 64 (2304 + (8 * j + k)) =
        hp₁ + BitVec.ofNat 64 (8 * j + k) := by
      dsimp only [hp₁]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [heq1, ← hu1, zs_fullHdr_union_get?_in hdj1 (by omega)]; rfl
  have hslot_rel : ∀ (j : Nat) (hj : j < 144) (hne : fullM6HdrDesc.slotKind (288 + j) ≠ .scal),
      ∃ v₂, loadVal m₂ i64 (ρ₂.base 1 + BitVec.ofNat 64 (8 * (288 + j))) = some v₂ ∧
        ZSValRel kissatZSCfg ρ₁ ρ₂ (ZSRKind.ofCellKind (fullM6HdrDesc.slotKind (288 + j))) i64
          ((zsFullHdrWords hd₁)[j]'(by rw [zsFullHdrWords_length]; exact hj)) v₂ := by
    intro j hj hne
    have hl1 := zs_fullHdr_loadVal_slot hu1 hdj1 hj
    have ha1 : hp₁ + BitVec.ofNat 64 (8 * j) = ρ₁.base 1 + BitVec.ofNat 64 (8 * (288 + j)) := by
      dsimp only [hp₁]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [ha1] at hl1
    obtain ⟨bs₂, hbs₂⟩ := Option.isSome_iff_exists.mp (h2_slot_some j hj)
    let v₂ := BitVec.ofInt 64 (Int.ofBytes bs₂)
    have hl2 : loadVal m₂ i64 (ρ₂.base 1 + BitVec.ofNat 64 (8 * (288 + j))) = some v₂ := by
      unfold loadVal; dsimp only [Ty.bytes, Ty.size]; rw [mem_loadInt_def, hbs₂]; rfl
    exact ⟨v₂, hl2, hm.ptrSlots 1 hr1 fullM6HdrDesc hsd1 (288 + j) hne _ v₂ hl1 hl2⟩
  have hcur : ∃ off ≤ ρ₁.size 0, hd₁.d.cur = ρ₁.base 0 + BitVec.ofNat 64 off := by
    have hsk : fullM6HdrDesc.slotKind (288 + 2) = .ptr 0 true := rfl
    obtain ⟨_, _, hv⟩ := hslot_rel 2 (by decide) (by rw [hsk]; intro h; cases h)
    rw [hsk] at hv; rcases hv with ⟨_, off, _, hle, h1w, _⟩
    exact ⟨off, hle, h1w⟩
  have harrs : ∀ a : ArrayFieldTag, ∃ off ≤ ρ₁.size 2,
      ArrayFieldTag.ptr hd₁ a = ρ₁.base 2 + BitVec.ofNat 64 off := by
    intro a
    have hsk := zs_arrayFieldSlot_kind a
    obtain ⟨_, _, hv⟩ := hslot_rel (zsArrayFieldSlot a) (zs_arrayFieldSlot_lt a)
      (by rw [hsk]; intro h; cases h)
    rw [hsk, zs_arrayFieldSlot_word] at hv
    rcases hv with ⟨_, off, _, hle, h1w, _⟩
    exact ⟨off, hle, h1w⟩
  have hbyte2 : ∀ (i : Nat) (hi : i < 1152),
      m₂.get? (hp₂ + BitVec.ofNat 64 i) =
        some ((zsWordsToBytes (zsFullHdrWords hd₂))[i]'(by
          rw [zs_wordsToBytes_length, zsFullHdrWords_length]; omega)) := by
    intro i hi
    have hj : i / 8 < 144 := by omega
    have hrem : i % 8 < 8 := Nat.mod_lt i (by decide)
    have haddr1 : hp₁ + BitVec.ofNat 64 i = ρ₁.base 1 + BitVec.ofNat 64 (2304 + i) := by
      dsimp only [hp₁]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have haddr2 : hp₂ + BitVec.ofNat 64 i = ρ₂.base 1 + BitVec.ofNat 64 (2304 + i) := by
      dsimp only [hp₂]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hword_rel :
        (zsFullHdrWords hd₂)[i / 8]'(by rw [zsFullHdrWords_length]; exact hj) =
          zsRelocFullHdrWord (i / 8)
            ((zsFullHdrWords hd₁)[i / 8]'(by rw [zsFullHdrWords_length]; exact hj))
            (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2) := by
      simp only [hd₂, zsFullHdrWords_relocate, List.getElem_mapIdx]
    have hget1_i : m₁.get? (ρ₁.base 1 + BitVec.ofNat 64 (2304 + i)) =
        some ((zsWordsToBytes (zsFullHdrWords hd₁))[i]'(by
          rw [zs_wordsToBytes_length, zsFullHdrWords_length]; omega)) := by
      rw [← haddr1, ← hu1]; exact zs_fullHdr_union_get?_in hdj1 hi
    have hshift_ptr : ∀ (r : RegionId) (off : Nat),
        ρ₂.base r + BitVec.ofNat 64 off =
          (ρ₁.base r + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ r := fun r off => by
      simp only [Placement.delta, BitVec.sub_eq_add_neg]
      have hneg : ρ₁.base r + -(ρ₁.base r) = 0#64 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_neg]; omega
      calc ρ₂.base r + BitVec.ofNat 64 off
          = 0#64 + (ρ₂.base r + BitVec.ofNat 64 off) := (BitVec.zero_add _).symm
        _ = (ρ₁.base r + -(ρ₁.base r)) + (ρ₂.base r + BitVec.ofNat 64 off) := by rw [hneg]
        _ = (ρ₁.base r + BitVec.ofNat 64 off) + (ρ₂.base r + -(ρ₁.base r)) := by ac_rfl
    rcases zs_fullHdr_slotKind_cases (i / 8) hj with ⟨_, hsk⟩ | ⟨_, hsk⟩ | hsk
    · have hq_ne : fullM6HdrDesc.slotKind (288 + i / 8) ≠ .scal := by rw [hsk]; intro h; cases h
      obtain ⟨bs₂, hbs₂⟩ := Option.isSome_iff_exists.mp (h2_slot_some (i / 8) hj)
      let v₂ := BitVec.ofInt 64 (Int.ofBytes bs₂)
      have hl1 := zs_fullHdr_loadVal_slot hu1 hdj1 hj
      have ha1 : hp₁ + BitVec.ofNat 64 (8 * (i / 8)) =
          ρ₁.base 1 + BitVec.ofNat 64 (8 * (288 + i / 8)) := by
        dsimp only [hp₁]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      rw [ha1] at hl1
      have hl2 : loadVal m₂ i64 (ρ₂.base 1 + BitVec.ofNat 64 (8 * (288 + i / 8))) = some v₂ := by
        unfold loadVal; dsimp only [Ty.bytes, Ty.size]; rw [mem_loadInt_def, hbs₂]; rfl
      have hvrel := hm.ptrSlots 1 hr1 fullM6HdrDesc hsd1 (288 + i / 8) hq_ne _ v₂ hl1 hl2
      rw [hsk] at hvrel; rcases hvrel with ⟨_, off, _, _, hv1_eq, hv2_eq⟩
      have hv2_shift : v₂ =
          ((zsFullHdrWords hd₁)[i / 8]'(by rw [zsFullHdrWords_length]; exact hj)) +
          ρ₁.delta ρ₂ 0 := by rw [hv1_eq, hv2_eq]; exact hshift_ptr 0 off
      obtain ⟨hbs2_len, hbs2_get⟩ := zs_loadBytes_eq_some_iff.mp hbs₂
      have hbi := hbs2_get (i % 8) hrem
      have haddr_eq : ρ₂.base 1 + BitVec.ofNat 64 (8 * (288 + i / 8)) + BitVec.ofNat 64 (i % 8) =
          hp₂ + BitVec.ofNat 64 i := by
        rw [haddr2, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      rw [haddr_eq] at hbi
      rw [hbi, ← zs_toBytes8_ofBytes_ofInt hbs2_len,
        zs_wordsToBytes_getElem (zsFullHdrWords hd₂) i (by rw [zsFullHdrWords_length]; omega)]
      simp only [hword_rel, zsRelocFullHdrWord, hsk, ← hv2_shift]
      rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hrem)]
    · have hq_ne : fullM6HdrDesc.slotKind (288 + i / 8) ≠ .scal := by rw [hsk]; intro h; cases h
      obtain ⟨bs₂, hbs₂⟩ := Option.isSome_iff_exists.mp (h2_slot_some (i / 8) hj)
      let v₂ := BitVec.ofInt 64 (Int.ofBytes bs₂)
      have hl1 := zs_fullHdr_loadVal_slot hu1 hdj1 hj
      have ha1 : hp₁ + BitVec.ofNat 64 (8 * (i / 8)) =
          ρ₁.base 1 + BitVec.ofNat 64 (8 * (288 + i / 8)) := by
        dsimp only [hp₁]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      rw [ha1] at hl1
      have hl2 : loadVal m₂ i64 (ρ₂.base 1 + BitVec.ofNat 64 (8 * (288 + i / 8))) = some v₂ := by
        unfold loadVal; dsimp only [Ty.bytes, Ty.size]; rw [mem_loadInt_def, hbs₂]; rfl
      have hvrel := hm.ptrSlots 1 hr1 fullM6HdrDesc hsd1 (288 + i / 8) hq_ne _ v₂ hl1 hl2
      rw [hsk] at hvrel; rcases hvrel with ⟨_, off, _, _, hv1_eq, hv2_eq⟩
      have hv2_shift : v₂ =
          ((zsFullHdrWords hd₁)[i / 8]'(by rw [zsFullHdrWords_length]; exact hj)) +
          ρ₁.delta ρ₂ 2 := by rw [hv1_eq, hv2_eq]; exact hshift_ptr 2 off
      obtain ⟨hbs2_len, hbs2_get⟩ := zs_loadBytes_eq_some_iff.mp hbs₂
      have hbi := hbs2_get (i % 8) hrem
      have haddr_eq : ρ₂.base 1 + BitVec.ofNat 64 (8 * (288 + i / 8)) + BitVec.ofNat 64 (i % 8) =
          hp₂ + BitVec.ofNat 64 i := by
        rw [haddr2, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      rw [haddr_eq] at hbi
      rw [hbi, ← zs_toBytes8_ofBytes_ofInt hbs2_len,
        zs_wordsToBytes_getElem (zsFullHdrWords hd₂) i (by rw [zsFullHdrWords_length]; omega)]
      simp only [hword_rel, zsRelocFullHdrWord, hsk, ← hv2_shift]
      rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hrem)]
    · have hsb : kissatZSCfg.isScalarByte 1 (2304 + i) = true := by
        unfold ZSCfg.isScalarByte ZSStructDesc.isScalarByte ZSStructDesc.isPureScalarSlot
        rw [hsd1]; dsimp only
        have hlt : 2304 + i < fullM6HdrDesc.size := by dsimp [fullM6HdrDesc]; omega
        have hq : (2304 + i) / 8 = 288 + i / 8 := by omega
        simp only [hlt, ↓reduceIte, hq, hsk]
      rw [haddr2, ← hm.scalarBytes 1 hr1 (2304 + i) (by omega) hsb, hget1_i]
      apply congrArg some
      rw [zs_wordsToBytes_getElem (zsFullHdrWords hd₁) i (by rw [zsFullHdrWords_length]; omega),
          zs_wordsToBytes_getElem (zsFullHdrWords hd₂) i (by rw [zsFullHdrWords_length]; omega)]
      simp only [hword_rel, zsRelocFullHdrWord, hsk]
  let r₂ : Mem 64 := m₂.filter fun k _ => decide (k ∉ hd₂.At hp₂)
  refine ⟨hcur, harrs, r₂, sep_iff.mpr ⟨hd₂.At hp₂, r₂, ?_, ?_, rfl, rfl⟩⟩
  · apply Std.ExtHashMap.ext_getElem?; intro p
    rw [union_eq, getElem?_union]
    by_cases hp_in : p ∈ hd₂.At hp₂
    · have hp_iff : p ∈ hd₂.At hp₂ ↔ ∃ i < 1152, p = hp₂ + BitVec.ofNat 64 i := by
        change p ∈ hd₂.toBytes.At hp₂ ↔ _
        rw [mem_At_iff, zsFullHdrToBytes_eq_wordsToBytes, zs_wordsToBytes_length,
          zsFullHdrWords_length]
      obtain ⟨i, hi, rfl⟩ := hp_iff.mp hp_in
      have hga : (hd₂.At hp₂)[hp₂ + BitVec.ofNat 64 i]? =
          some ((zsWordsToBytes (zsFullHdrWords hd₂))[i]'(by
            rw [zs_wordsToBytes_length, zsFullHdrWords_length]; omega)) := by
        change (hd₂.toBytes.At hp₂).get? (hp₂ + BitVec.ofNat 64 i) = _
        rw [get?_At_idx hd₂.toBytes hp₂ i (by omega)
          (by rw [zsFullHdrToBytes_eq_wordsToBytes, zs_wordsToBytes_length,
                zsFullHdrWords_length]; omega),
          zsFullHdrToBytes_eq_wordsToBytes,
          List.getElem?_eq_getElem (by rw [zs_wordsToBytes_length, zsFullHdrWords_length]; omega)]
      have hrf : r₂[hp₂ + BitVec.ofNat 64 i]? = none := by
        apply Std.ExtHashMap.getElem?_eq_none; intro hmr
        simp only [r₂, Std.ExtHashMap.mem_filter, decide_eq_true_eq] at hmr
        rcases hmr with ⟨hm2, hnot⟩
        rw [Std.ExtHashMap.getKey_eq] at hnot
        exact hnot hp_in
      rw [hrf, Option.none_or, hga, ← ExtHashMap.get?_eq_getElem?, hbyte2 i hi]
    · have hga : (hd₂.At hp₂)[p]? = none := Std.ExtHashMap.getElem?_eq_none hp_in
      have hrf : r₂[p]? = m₂[p]? := by
        by_cases hmp : p ∈ m₂
        · have hget : r₂[p]? = (m₂[p]?).pfilter fun _ h =>
              decide (m₂.getKey p (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr
                (Option.isSome_iff_exists.mpr ⟨_, h⟩)) ∉ hd₂.At hp₂) :=
            Std.ExtHashMap.getElem?_filter
          rw [hget]
          obtain ⟨v, hv⟩ :=
              Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmp)
          simp only [hv, Option.pfilter_some, Std.ExtHashMap.getKey_eq, hp_in, not_false_eq_true,
            decide_true, ↓reduceIte]
        · have hnr : p ∉ r₂ := by
            intro hmr; simp only [r₂, Std.ExtHashMap.mem_filter] at hmr; exact hmp hmr.1
          rw [Std.ExtHashMap.getElem?_eq_none hnr, Std.ExtHashMap.getElem?_eq_none hmp]
      rw [hga, hrf, Option.or_none]
  · rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [inter_eq, mem_inter_iff] at hp
    simp only [r₂, Std.ExtHashMap.mem_filter, decide_eq_true_eq] at hp
    rcases hp with ⟨hp1, _, hnot⟩
    rw [Std.ExtHashMap.getKey_eq] at hnot
    exact hnot hp1

/-! ## 4. Generic Scalar-Region Submemory Relocation (`zs_memRel_sub_scalar_transfer`) -/

/-- Any submemory `a₁` inside `m₁` whose entire domain lies in scalar region `r` (`r = 0` or `2`)
transfers verbatim to its `δ_r`-shifted copy in `m₂` under `ZSMemRel`, preserving disjointness! -/
theorem zs_memRel_bytes_transfer {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    {r : RegionId} (hr : r < cfg.numRegions) (hsc : cfg.isScalarRegion r = true)
    {off : Nat} {bs : List UInt8} (hfit : off + bs.length ≤ ρ₁.size r)
    {R₁ : Mem 64 → Prop} (h1 : (Eq (bs.At (ρ₁.base r + BitVec.ofNat 64 off)) ⋆ R₁) m₁) :
    ∀ i (hi : i < bs.length),
      m₂.get? (ρ₂.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i) = some (bs[i]'hi) := by
  intro i hi
  rw [sep_iff] at h1; obtain ⟨_, r₁, hu1, hdj1, rfl, _⟩ := h1
  have hlen64 : bs.length < 2 ^ 64 := by have := hvp.valid₁.fits r hr; omega
  have hg1 : m₁.get? (ρ₁.base r + BitVec.ofNat 64 (off + i)) = some (bs[i]'hi) := by
    rw [← hu1, union_comm_of_disjoint _ _ hdj1]
    have ha : ρ₁.base r + BitVec.ofNat 64 (off + i) =
        ρ₁.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha]
    have hga : (bs.At (ρ₁.base r + BitVec.ofNat 64 off)).get?
        (ρ₁.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i) = some (bs[i]'hi) := by
      rw [get?_At_idx bs _ i (by omega) (by omega), List.getElem?_eq_getElem hi]
    have hnot : ρ₁.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i ∉ r₁ := by
      intro hmr
      have hbot := eq_empty_iff_forall_not_mem.mp hdj1
        (ρ₁.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
      rw [inter_eq, mem_inter_iff] at hbot
      exact hbot ⟨mem_iff_isSome_getElem?.mpr (by rw [← ExtHashMap.get?_eq_getElem?, hga]; rfl),
        hmr⟩
    rw [ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union,
      Std.ExtHashMap.getElem?_eq_none hnot, Option.or_none, ← ExtHashMap.get?_eq_getElem?, hga]
  have hsc_b : cfg.isScalarByte r (off + i) = true := by
    unfold ZSCfg.isScalarByte; unfold ZSCfg.isScalarRegion at hsc
    cases hst : cfg.struct? r with
    | none => rfl
    | some _ => rw [hst] at hsc; cases hsc
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hm.scalarBytes r hr (off + i) (by omega) hsc_b, hg1]

/-! ## 5. Region-Shift Submemory & Topological Barrier Relocation Toolkit -/

/-- Shift a submemory `s` whose domain lies inside region `r` of `ρ₁` to region `r` of `ρ₂`. -/
@[expose] def zsShiftRegMem (ρ₁ ρ₂ : Placement) (r : RegionId) (s : Mem 64) : Mem 64 :=
  Std.ExtHashMap.ofList <|
    (List.range (ρ₁.size r)).filterMap fun off =>
      (s.get? (ρ₁.base r + BitVec.ofNat 64 off)).map fun b =>
        (ρ₂.base r + BitVec.ofNat 64 off, b)

/-- Submemory inclusion `s ⊆ m`: every mapped byte of `s` has the same value in `m`. -/
@[expose] def ZSSubMem (s m : Mem 64) : Prop :=
  ∀ (p : BitVec 64) (b : UInt8), s[p]? = some b → m[p]? = some b

theorem zs_subMem_of_sep {s m : Mem 64} {R : Mem 64 → Prop} (h : (Eq s ⋆ R) m) :
    ZSSubMem s m := by
  rw [sep_iff] at h; obtain ⟨_, r, hu, hdj, rfl, _⟩ := h
  intro p b hpb
  have hps : p ∈ s := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hpb]; rfl)
  have hnr : p ∉ r := by
    intro hpr
    have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj p
    rw [inter_eq, mem_inter_iff] at hbot
    exact hbot ⟨hps, hpr⟩
  rw [← hu, union_comm_of_disjoint _ _ hdj, union_eq, getElem?_union,
    Std.ExtHashMap.getElem?_eq_none hnr, Option.or_none, hpb]

theorem zs_subMem_union {s₁ s₂ m : Mem 64} (h1 : ZSSubMem s₁ m) (h2 : ZSSubMem s₂ m) :
    ZSSubMem (s₁.union s₂) m := by
  intro p b hpb
  rw [union_eq, getElem?_union] at hpb
  cases hs2 : s₂[p]? with
  | some b2 =>
    rw [hs2, Option.some_or] at hpb; cases hpb; exact h2 p b hs2
  | none =>
    rw [hs2, Option.none_or] at hpb; exact h1 p b hpb

theorem zs_subMem_exists_frame {s m : Mem 64} (hsub : ZSSubMem s m) :
    ∃ r : Mem 64, (Eq s ⋆ Eq r) m := by
  let r : Mem 64 := m.filter fun k _ => decide (k ∉ s)
  refine ⟨r, sep_iff.mpr ⟨s, r, ?_, ?_, rfl, rfl⟩⟩
  · apply Std.ExtHashMap.ext_getElem?; intro p
    rw [union_eq, getElem?_union]
    by_cases hps : p ∈ s
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hps)
      have hnr : r[p]? = none := by
        apply Std.ExtHashMap.getElem?_eq_none; intro hmr
        simp only [r, Std.ExtHashMap.mem_filter, decide_eq_true_eq] at hmr
        rcases hmr with ⟨_, hnot⟩; rw [Std.ExtHashMap.getKey_eq] at hnot; exact hnot hps
      rw [hnr, Option.none_or, hb, hsub p b hb]
    · have hgs : s[p]? = none := Std.ExtHashMap.getElem?_eq_none hps
      have hrf : r[p]? = m[p]? := by
        by_cases hmp : p ∈ m
        · have hget : r[p]? = (m[p]?).pfilter fun _ h =>
              decide (m.getKey p (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr
                (Option.isSome_iff_exists.mpr ⟨_, h⟩)) ∉ s) :=
            Std.ExtHashMap.getElem?_filter
          rw [hget]
          obtain ⟨v, hv⟩ :=
              Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmp)
          simp only [hv, Option.pfilter_some, Std.ExtHashMap.getKey_eq, hps, not_false_eq_true,
            decide_true, ↓reduceIte]
        · have hnr : p ∉ r := by
            intro hmr; simp only [r, Std.ExtHashMap.mem_filter] at hmr; exact hmp hmr.1
          rw [Std.ExtHashMap.getElem?_eq_none hnr, Std.ExtHashMap.getElem?_eq_none hmp]
      rw [hgs, hrf, Option.or_none]
  · rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [inter_eq, mem_inter_iff] at hp
    simp only [r, Std.ExtHashMap.mem_filter, decide_eq_true_eq] at hp
    rcases hp with ⟨hp1, _, hnot⟩; rw [Std.ExtHashMap.getKey_eq] at hnot; exact hnot hp1

private theorem zsShiftRegMem_nodup {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions) (s : Mem 64) :
    (((List.range (ρ₁.size r)).filterMap fun off =>
      (s.get? (ρ₁.base r + BitVec.ofNat 64 off)).map fun b =>
        (ρ₂.base r + BitVec.ofNat 64 off, b)).map Prod.fst).Nodup := by
  have hgen : ∀ xs : List Nat, xs.Nodup → (∀ x ∈ xs, x < ρ₁.size r) →
      ((xs.filterMap fun off =>
        (s.get? (ρ₁.base r + BitVec.ofNat 64 off)).map fun b =>
          (ρ₂.base r + BitVec.ofNat 64 off, b)).map Prod.fst).Nodup := by
    intro xs; induction xs with
    | nil => intro _ _; exact List.nodup_nil
    | cons x xs ih =>
      intro hnd hlt; rw [List.nodup_cons] at hnd
      simp only [List.filterMap_cons]
      cases hg : s.get? (ρ₁.base r + BitVec.ofNat 64 x) with
      | none => exact ih hnd.2 (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
      | some b =>
        simp only [Option.map_some, List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih hnd.2 (fun y hy => hlt y (List.mem_cons_of_mem _ hy))⟩
        obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
        obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp hp
        cases hgy : s.get? (ρ₁.base r + BitVec.ofNat 64 y) with
        | none => rw [hgy] at hfy; cases hfy
        | some b' =>
          rw [hgy] at hfy; simp only [Option.map_some, Option.some.injEq] at hfy
          subst hfy; dsimp only at hpeq
          have hxlt := hlt x List.mem_cons_self
          have hylt := hlt y (List.mem_cons_of_mem _ hy)
          have hxy := hvp.valid₂.add_ofNat_inj hr
            (Nat.le_of_lt ((hvp.sameSize r hr) ▸ hylt))
            (Nat.le_of_lt ((hvp.sameSize r hr) ▸ hxlt)) hpeq
          exact hnd.1 (hxy ▸ hy)
  exact hgen (List.range (ρ₁.size r)) List.nodup_range (fun _ hx => List.mem_range.mp hx)

theorem zsShiftRegMem_getElem?_in {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions) (s : Mem 64)
    {off : Nat} (hoff : off < ρ₁.size r) :
    (zsShiftRegMem ρ₁ ρ₂ r s)[ρ₂.base r + BitVec.ofNat 64 off]? =
      s[ρ₁.base r + BitVec.ofNat 64 off]? := by
  let ents := (List.range (ρ₁.size r)).filterMap fun o =>
    (s.get? (ρ₁.base r + BitVec.ofNat 64 o)).map fun b =>
      (ρ₂.base r + BitVec.ofNat 64 o, b)
  have hpw : ents.Pairwise fun a b => (a.1 == b.1) = false := by
    have hnd : (ents.map Prod.fst).Nodup := zsShiftRegMem_nodup hvp hr s
    rw [List.Nodup, List.pairwise_map] at hnd
    exact hnd.imp fun hne => beq_false_of_ne hne
  change (Std.ExtHashMap.ofList ents)[ρ₂.base r + BitVec.ofNat 64 off]? = _
  cases hg : s[ρ₁.base r + BitVec.ofNat 64 off]? with
  | some b =>
    have hmem : (ρ₂.base r + BitVec.ofNat 64 off, b) ∈ ents := by
      refine List.mem_filterMap.mpr ⟨off, List.mem_range.mpr hoff, ?_⟩
      rw [ExtHashMap.get?_eq_getElem?, hg]; rfl
    exact Std.ExtHashMap.getElem?_ofList_of_mem (k_beq := by simp) hpw hmem
  | none =>
    apply Std.ExtHashMap.getElem?_eq_none; intro hmem
    rw [Std.ExtHashMap.mem_ofList] at hmem
    obtain ⟨kv, hkv, hbeq⟩ := List.mem_map.mp (List.elem_iff.mp hmem)
    obtain ⟨o, ho, hfo⟩ := List.mem_filterMap.mp hkv
    cases hgo : s.get? (ρ₁.base r + BitVec.ofNat 64 o) with
    | none => rw [hgo] at hfo; cases hfo
    | some b' =>
      rw [hgo] at hfo; simp only [Option.map_some, Option.some.injEq] at hfo
      subst hfo; dsimp only at hbeq
      have ho_eq : o = off := hvp.valid₂.add_ofNat_inj hr
        (Nat.le_of_lt ((hvp.sameSize r hr) ▸ List.mem_range.mp ho))
        (Nat.le_of_lt ((hvp.sameSize r hr) ▸ hoff)) hbeq
      subst ho_eq; rw [ExtHashMap.get?_eq_getElem?, hg] at hgo; cases hgo

theorem zsShiftRegMem_mem_inRegion {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions) (s : Mem 64)
    {p : BitVec 64} (hp : p ∈ zsShiftRegMem ρ₁ ρ₂ r s) :
    inRegion ρ₂ r p := by
  unfold zsShiftRegMem at hp
  rw [Std.ExtHashMap.mem_ofList] at hp
  obtain ⟨kv, hkv, hbeq⟩ := List.mem_map.mp (List.elem_iff.mp hp)
  obtain ⟨o, ho, hfo⟩ := List.mem_filterMap.mp hkv
  cases hgo : s.get? (ρ₁.base r + BitVec.ofNat 64 o) with
  | none => rw [hgo] at hfo; cases hfo
  | some b =>
    rw [hgo] at hfo; simp only [Option.map_some, Option.some.injEq] at hfo
    subst hfo; dsimp only at hbeq
    exact ⟨o, (hvp.sameSize r hr) ▸ List.mem_range.mp ho, hbeq.symm⟩

theorem zsShiftRegMem_empty (ρ₁ ρ₂ : Placement) (r : RegionId) :
    zsShiftRegMem ρ₁ ρ₂ r (∅ : Mem 64) = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro p
  rw [Std.ExtHashMap.getElem?_empty]
  apply Std.ExtHashMap.getElem?_eq_none; intro hp
  unfold zsShiftRegMem at hp; rw [Std.ExtHashMap.mem_ofList] at hp
  obtain ⟨kv, hkv, _⟩ := List.mem_map.mp (List.elem_iff.mp hp)
  obtain ⟨o, _, hfo⟩ := List.mem_filterMap.mp hkv
  have hem : (∅ : Mem 64).get? (ρ₁.base r + BitVec.ofNat 64 o) = none := by
    rw [ExtHashMap.get?_eq_getElem?]; exact Std.ExtHashMap.getElem?_empty
  rw [hem] at hfo; cases hfo

theorem zsShiftRegMem_disjoint {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions)
    {s₁ s₂ : Mem 64} (hdj : s₁.inter s₂ = ∅) :
    (zsShiftRegMem ρ₁ ρ₂ r s₁).inter (zsShiftRegMem ρ₁ ρ₂ r s₂) = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
  rw [inter_eq, mem_inter_iff] at hp
  obtain ⟨o, ho, rfl⟩ := zsShiftRegMem_mem_inRegion hvp hr s₁ hp.1
  have ho1 : o < ρ₁.size r := (hvp.sameSize r hr).symm ▸ ho
  have h1 : ρ₁.base r + BitVec.ofNat 64 o ∈ s₁ := by
    rw [Std.ExtHashMap.mem_iff_isSome_getElem?, ← zsShiftRegMem_getElem?_in hvp hr s₁ ho1]
    exact Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp.1
  have h2 : ρ₁.base r + BitVec.ofNat 64 o ∈ s₂ := by
    rw [Std.ExtHashMap.mem_iff_isSome_getElem?, ← zsShiftRegMem_getElem?_in hvp hr s₂ ho1]
    exact Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp.2
  have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj (ρ₁.base r + BitVec.ofNat 64 o)
  rw [inter_eq, mem_inter_iff] at hbot; exact hbot ⟨h1, h2⟩

theorem zsShiftRegMem_union {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions)
    (s₁ s₂ : Mem 64) :
    zsShiftRegMem ρ₁ ρ₂ r (s₁.union s₂) =
      (zsShiftRegMem ρ₁ ρ₂ r s₁).union (zsShiftRegMem ρ₁ ρ₂ r s₂) := by
  apply Std.ExtHashMap.ext_getElem?; intro p
  by_cases hin : inRegion ρ₂ r p
  · obtain ⟨o, ho, rfl⟩ := hin
    have ho1 : o < ρ₁.size r := (hvp.sameSize r hr).symm ▸ ho
    simp only [union_eq, getElem?_union, zsShiftRegMem_getElem?_in hvp hr _ ho1]
  · have h0 : ∀ s, (zsShiftRegMem ρ₁ ρ₂ r s)[p]? = none := fun s =>
      Std.ExtHashMap.getElem?_eq_none (fun hp => hin (zsShiftRegMem_mem_inRegion hvp hr s hp))
    simp only [union_eq, getElem?_union, h0]; rfl

theorem zsShiftRegMem_sep {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions)
    {P Q P' Q' : Mem 64 → Prop} {s : Mem 64}
    (hPQ : (P ⋆ Q) s) (hdom : ∀ p ∈ s, inRegion ρ₁ r p)
    (hP : ∀ m, P m → (∀ p ∈ m, inRegion ρ₁ r p) → P' (zsShiftRegMem ρ₁ ρ₂ r m))
    (hQ : ∀ m, Q m → (∀ p ∈ m, inRegion ρ₁ r p) → Q' (zsShiftRegMem ρ₁ ρ₂ r m)) :
    (P' ⋆ Q') (zsShiftRegMem ρ₁ ρ₂ r s) := by
  rw [sep_iff] at hPQ; obtain ⟨s₁, s₂, rfl, hdj, hp1, hq2⟩ := hPQ
  have hd1 : ∀ p ∈ s₁, inRegion ρ₁ r p := fun p hp =>
    hdom p (by rw [union_eq, mem_union_iff]; exact Or.inl hp)
  have hd2 : ∀ p ∈ s₂, inRegion ρ₁ r p := fun p hp =>
    hdom p (by rw [union_eq, mem_union_iff]; exact Or.inr hp)
  rw [zsShiftRegMem_union hvp hr s₁ s₂]
  exact sep_iff.mpr ⟨_, _, rfl, zsShiftRegMem_disjoint hvp hr hdj, hP s₁ hp1 hd1, hQ s₂ hq2 hd2⟩

private theorem zs_At_shift_getElem? {bs : List UInt8} (hlen : bs.length ≤ 2 ^ 64)
    (a δ p : BitVec 64) :
    (bs.At (a + δ))[p + δ]? = (bs.At a)[p]? := by
  by_cases hp : p ∈ bs.At a
  · obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hp
    have h1 : a + BitVec.ofNat 64 i + δ = a + δ + BitVec.ofNat 64 i := by ac_rfl
    rw [h1, ← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?,
      get?_At_idx bs (a + δ) i (Nat.lt_of_lt_of_le hi hlen) hlen,
      get?_At_idx bs a i (Nat.lt_of_lt_of_le hi hlen) hlen]
  · have hnp : p + δ ∉ bs.At (a + δ) := by
      intro hmem; apply hp
      obtain ⟨i, hi, heq⟩ := (mem_At_iff _ _ _).mp hmem
      refine (mem_At_iff _ _ _).mpr ⟨i, hi, ?_⟩
      have hsub := congrArg (· - δ) heq
      have hL : p + δ - δ = p := by rw [BitVec.add_sub_cancel]
      have hR : a + δ + BitVec.ofNat 64 i - δ = a + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc, BitVec.add_comm δ, ← BitVec.add_assoc, BitVec.add_sub_cancel]
      rw [hL, hR] at hsub; exact hsub
    rw [Std.ExtHashMap.getElem?_eq_none hp, Std.ExtHashMap.getElem?_eq_none hnp]

private theorem zs_base_add_delta (ρ₁ ρ₂ : Placement) (r : RegionId) :
    ρ₁.base r + ρ₁.delta ρ₂ r = ρ₂.base r := by
  simp only [Placement.delta, BitVec.sub_eq_add_neg]
  have hz : ρ₁.base r + -(ρ₁.base r) = 0#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_neg]; omega
  calc ρ₁.base r + (ρ₂.base r + -(ρ₁.base r))
      = (ρ₁.base r + -(ρ₁.base r)) + ρ₂.base r := by ac_rfl
    _ = ρ₂.base r := by rw [hz, BitVec.zero_add]

theorem zsShiftRegMem_At {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions)
    {bs : List UInt8} (hlen : bs.length ≤ 2 ^ 64) {a : BitVec 64}
    (hdom : ∀ p ∈ bs.At a, inRegion ρ₁ r p) :
    zsShiftRegMem ρ₁ ρ₂ r (bs.At a) = bs.At (a + ρ₁.delta ρ₂ r) := by
  apply Std.ExtHashMap.ext_getElem?; intro p
  by_cases hin : inRegion ρ₂ r p
  · obtain ⟨o, ho, rfl⟩ := hin
    have ho1 : o < ρ₁.size r := (hvp.sameSize r hr).symm ▸ ho
    rw [zsShiftRegMem_getElem?_in hvp hr _ ho1]
    have hshift : ρ₂.base r + BitVec.ofNat 64 o =
        (ρ₁.base r + BitVec.ofNat 64 o) + ρ₁.delta ρ₂ r := by
      rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc,
        zs_base_add_delta]
    rw [hshift, zs_At_shift_getElem? hlen]
  · have hL : (zsShiftRegMem ρ₁ ρ₂ r (bs.At a))[p]? = none :=
      Std.ExtHashMap.getElem?_eq_none (fun hp => hin (zsShiftRegMem_mem_inRegion hvp hr _ hp))
    have hR : (bs.At (a + ρ₁.delta ρ₂ r))[p]? = none := by
      apply Std.ExtHashMap.getElem?_eq_none; intro hp
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hp
      have hm1 : a + BitVec.ofNat 64 i ∈ bs.At a := (mem_At_iff _ _ _).mpr ⟨i, hi, rfl⟩
      obtain ⟨o, ho, heq⟩ := hdom _ hm1
      apply hin; refine ⟨o, (hvp.sameSize r hr) ▸ ho, ?_⟩
      have h1 : a + ρ₁.delta ρ₂ r + BitVec.ofNat 64 i = (a + BitVec.ofNat 64 i) + ρ₁.delta ρ₂ r :=
          by
        ac_rfl
      rw [h1, heq, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc,
        zs_base_add_delta]
    rw [hL, hR]

theorem zsShiftRegMem_bytes {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions)
    {a : BitVec 64} {bs : List UInt8} (hlen : bs.length ≤ 2 ^ 64) {s : Mem 64}
    (hb : bytes a bs s) (hdom : ∀ p ∈ s, inRegion ρ₁ r p) :
    bytes (a + ρ₁.delta ρ₂ r) bs (zsShiftRegMem ρ₁ ρ₂ r s) := by
  have hEq : s = bs.At a := hb.symm
  subst hEq; exact (zsShiftRegMem_At hvp hr hlen hdom).symm

theorem zsShiftRegMem_region {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions)
    {a : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64) {s : Mem 64}
    (hrg : region a n s) (hdom : ∀ p ∈ s, inRegion ρ₁ r p) :
    region (a + ρ₁.delta ρ₂ r) n (zsShiftRegMem ρ₁ ρ₂ r s) := by
  obtain ⟨bs, hlen, rfl⟩ := hrg
  exact ⟨bs, hlen, zsShiftRegMem_At hvp hr (hlen ▸ hn) hdom⟩

theorem zsShiftRegMem_array {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions)
    {t : Ty} (hbt : t.bytes ≤ 2 ^ 64) {a : BitVec 64} {xs : List (Val t)} {s : Mem 64}
    (ha : array a xs s) (hdom : ∀ p ∈ s, inRegion ρ₁ r p) :
    array (a + ρ₁.delta ρ₂ r) xs (zsShiftRegMem ρ₁ ρ₂ r s) := by
  induction xs generalizing a s with
  | nil =>
    rw [array_nil, emp_iff] at ha ⊢; subst ha; exact zsShiftRegMem_empty ρ₁ ρ₂ r
  | cons x xs ih =>
    rw [array_cons] at ha ⊢
    refine zsShiftRegMem_sep hvp hr ha hdom ?_ ?_
    · intro m hm hd
      have hEq : m = (Int.toBytes t.bytes ((toBits t x).setWidth (8 * t.bytes)).toInt).At a :=
          hm.symm
      subst hEq
      have hbl : (Int.toBytes t.bytes ((toBits t x).setWidth (8 * t.bytes)).toInt).length ≤ 2 ^
          64 := by
        rw [Int.toBytes_length]; exact hbt
      exact (zsShiftRegMem_At hvp hr hbl hd).symm
    · intro m hm hd
      have h1 : a + BitVec.ofNat 64 t.bytes + ρ₁.delta ρ₂ r =
          a + ρ₁.delta ρ₂ r + BitVec.ofNat 64 t.bytes := by ac_rfl
      rw [← h1]; exact ih hm hd

theorem zsShiftRegMem_array64 {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions)
    {a : BitVec 64} {xs : List (BitVec 64)} {s : Mem 64}
    (ha : array64 a xs s) (hdom : ∀ p ∈ s, inRegion ρ₁ r p) :
    array64 (a + ρ₁.delta ρ₂ r) xs (zsShiftRegMem ρ₁ ρ₂ r s) := by
  induction xs generalizing a s with
  | nil =>
    rw [array64_nil, emp_iff] at ha ⊢; subst ha; exact zsShiftRegMem_empty ρ₁ ρ₂ r
  | cons x xs ih =>
    rw [array64_cons] at ha ⊢
    refine zsShiftRegMem_sep hvp hr ha hdom ?_ ?_
    · intro m hm hd
      have hEq : m = (Int.toBytes 8 x.toInt).At a := hm.symm
      subst hEq
      exact (zsShiftRegMem_At hvp hr (by rw [Int.toBytes_length]; decide) hd).symm
    · intro m hm hd
      have h1 : a + 8 + ρ₁.delta ρ₂ r = a + ρ₁.delta ρ₂ r + 8 := by ac_rfl
      rw [← h1]; exact ih hm hd

theorem zsShiftRegMem_subMem {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    {r : RegionId} (hr : r < cfg.numRegions) {s₁ : Mem 64}
    (hsub : ZSSubMem s₁ m₁)
    (hsc : ∀ p ∈ s₁, ∃ off < ρ₁.size r, p = ρ₁.base r + BitVec.ofNat 64 off ∧
      cfg.isScalarByte r off = true) :
    ZSSubMem (zsShiftRegMem ρ₁ ρ₂ r s₁) m₂ := by
  intro p b hpb
  have hpm : p ∈ zsShiftRegMem ρ₁ ρ₂ r s₁ :=
    Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hpb]; rfl)
  obtain ⟨o, ho, rfl⟩ := zsShiftRegMem_mem_inRegion hvp hr s₁ hpm
  have ho1 : o < ρ₁.size r := (hvp.sameSize r hr).symm ▸ ho
  rw [zsShiftRegMem_getElem?_in hvp hr s₁ ho1] at hpb
  have hm1 : ρ₁.base r + BitVec.ofNat 64 o ∈ s₁ :=
    Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hpb]; rfl)
  obtain ⟨o', ho', heq, hsc_o'⟩ := hsc _ hm1
  have hoo : o = o' := hvp.valid₁.add_ofNat_inj hr (Nat.le_of_lt ho1) (Nat.le_of_lt ho') heq
  subst hoo
  have hmb := hm.scalarBytes r hr o ho1 hsc_o'
  rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?] at hmb
  rw [← hmb]; exact hsub _ b hpb

theorem zsShiftRegMem_arrAtom {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) (hr2 : 2 < cfg.numRegions)
    (h : FullHdr) (a : ArrayFieldTag) (vs : ArrVals) {s : Mem 64}
    (ha : arrAtom h a vs s) (hdom : ∀ p ∈ s, inRegion ρ₁ 2 p) :
    arrAtom (zsRelocFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) a vs (zsShiftRegMem ρ₁ ρ₂ 2 s) := by
  cases a with
  | score | sim_sig => exact zsShiftRegMem_array64 hvp hr2 ha hdom
  | _ => exact zsShiftRegMem_array hvp hr2 (by decide) ha hdom

theorem zsShiftRegMem_arrSet {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) (hr2 : 2 < cfg.numRegions)
    (h : FullHdr) (as : List ArrayFieldTag) (vs : ArrVals) {s : Mem 64}
    (ha : ArrSet h as vs s) (hdom : ∀ p ∈ s, inRegion ρ₁ 2 p) :
    ArrSet (zsRelocFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) as vs (zsShiftRegMem ρ₁ ρ₂ 2 s) := by
  induction as generalizing s with
  | nil =>
    unfold ArrSet at ha ⊢; rw [List.map_nil, ArrSet.sepL, emp_iff] at ha ⊢
    subst ha; exact zsShiftRegMem_empty ρ₁ ρ₂ 2
  | cons a as ih =>
    unfold ArrSet at ha ⊢; rw [List.map_cons, ArrSet.sepL] at ha ⊢
    exact zsShiftRegMem_sep hvp hr2 ha hdom
      (fun m hm hd => zsShiftRegMem_arrAtom hvp hr2 h a vs hm hd)
      (fun m hm hd => ih hm hd)

theorem zsShiftRegMem_swpSched {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) (hr2 : 2 < cfg.numRegions)
    (h : FullHdr) (hswp_le : swpSchedBytes h ≤ 2 ^ 64) {s : Mem 64}
    (ha : swpSchedRegion h s) (hdom : ∀ p ∈ s, inRegion ρ₁ 2 p) :
    swpSchedRegion (zsRelocFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) (zsShiftRegMem ρ₁ ρ₂ 2 s) :=
      by
  unfold swpSchedRegion at ha ⊢
  rw [zs_swpSchedBytes_reloc]
  have hsub : (zsRelocFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)).arena -
      BitVec.ofNat 64 (swpSchedBytes h) =
      (h.arena - BitVec.ofNat 64 (swpSchedBytes h)) + ρ₁.delta ρ₂ 2 := by
    dsimp only [zsRelocFullHdr]; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]; ac_rfl
  rw [hsub]; exact zsShiftRegMem_region hvp hr2 hswp_le ha hdom

/-- Domain characterization of `array a xs`: covers `[a, a + xs.length * t.bytes)`. -/
theorem zs_array_mem_iff {t : Ty} {a : BitVec 64} {xs : List (Val t)} {s : Mem 64}
    (ha : array a xs s) :
    (∀ i < xs.length * t.bytes, a + BitVec.ofNat 64 i ∈ s) ∧
    (∀ p ∈ s, ∃ i < xs.length * t.bytes, p = a + BitVec.ofNat 64 i) := by
  induction xs generalizing a s with
  | nil =>
    rw [array_nil, emp_iff] at ha; subst ha
    refine ⟨fun i hi => by simp at hi, fun p hp => absurd hp (Std.ExtHashMap.not_mem_empty)⟩
  | cons x xs ih =>
    rw [array_cons, sep_iff] at ha
    obtain ⟨m1, m2, rfl, _, hm1, hm2⟩ := ha
    obtain ⟨ih1, ih2⟩ := ih hm2
    have h1 : m1 = (Int.toBytes t.bytes ((toBits t x).setWidth (8 * t.bytes)).toInt).At a :=
        hm1.symm
    subst h1
    constructor
    · intro i hi
      rw [union_eq, mem_union_iff]
      by_cases hlt : i < t.bytes
      · left; exact (mem_At_iff _ _ _).mpr ⟨i, by rw [Int.toBytes_length]; exact hlt, rfl⟩
      · right
        have hj : i - t.bytes < xs.length * t.bytes := by
          simp only [List.length_cons, Nat.succ_mul] at hi; omega
        have heq : a + BitVec.ofNat 64 i =
            a + BitVec.ofNat 64 t.bytes + BitVec.ofNat 64 (i - t.bytes) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
        rw [heq]; exact ih1 (i - t.bytes) hj
    · intro p hp
      rw [union_eq, mem_union_iff] at hp
      rcases hp with hp1 | hp2
      · obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hp1
        rw [Int.toBytes_length] at hi
        exact ⟨i, by simp only [List.length_cons, Nat.succ_mul]; omega, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := ih2 p hp2
        refine ⟨t.bytes + j, by simp only [List.length_cons, Nat.succ_mul]; omega, ?_⟩
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Domain characterization of `array64 a xs`: covers `[a, a + 8 * xs.length)`. -/
theorem zs_array64_mem_iff {a : BitVec 64} {xs : List (BitVec 64)} {s : Mem 64}
    (ha : array64 a xs s) :
    (∀ i < 8 * xs.length, a + BitVec.ofNat 64 i ∈ s) ∧
    (∀ p ∈ s, ∃ i < 8 * xs.length, p = a + BitVec.ofNat 64 i) := by
  induction xs generalizing a s with
  | nil =>
    rw [array64_nil, emp_iff] at ha; subst ha
    refine ⟨fun i hi => by simp at hi, fun p hp => absurd hp (Std.ExtHashMap.not_mem_empty)⟩
  | cons x xs ih =>
    rw [array64_cons, sep_iff] at ha
    obtain ⟨m1, m2, rfl, _, hm1, hm2⟩ := ha
    obtain ⟨ih1, ih2⟩ := ih hm2
    have h1 : m1 = (Int.toBytes 8 x.toInt).At a := hm1.symm
    subst h1
    constructor
    · intro i hi
      rw [union_eq, mem_union_iff]
      by_cases hlt : i < 8
      · left; exact (mem_At_iff _ _ _).mpr ⟨i, by rw [Int.toBytes_length]; exact hlt, rfl⟩
      · right
        have hj : i - 8 < 8 * xs.length := by simp only [List.length_cons] at hi; omega
        have heq : a + BitVec.ofNat 64 i = a + 8 + BitVec.ofNat 64 (i - 8) := by
          rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
            ← BitVec.ofNat_add]; congr 2; omega
        rw [heq]; exact ih1 (i - 8) hj
    · intro p hp
      rw [union_eq, mem_union_iff] at hp
      rcases hp with hp1 | hp2
      · obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hp1
        rw [Int.toBytes_length] at hi
        exact ⟨i, by simp only [List.length_cons]; omega, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := ih2 p hp2
        refine ⟨8 + j, by simp only [List.length_cons]; omega, ?_⟩
        rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
          ← BitVec.ofNat_add]

/-- Unconditional modular backward topological barrier: works even if `base rTop < len`! -/
theorem zs_contiguous_in_top_region_bwd_mod {cfg : ZSCfg} {ρ₁ : Placement}
    (hV₁ : ZSValidPlacement cfg ρ₁) {rHdr rTop : RegionId}
    (hrHdr : rHdr < cfg.numRegions)
    (hpos : 0 < ρ₁.size rHdr)
    (hadj : (ρ₁.base rHdr).toNat + ρ₁.size rHdr = (ρ₁.base rTop).toNat)
    {off len : Nat}
    (hdisj_hdr : ∀ i < len,
      ¬ inRegion ρ₁ rHdr ((ρ₁.base rTop + BitVec.ofNat 64 off) -
        BitVec.ofNat 64 len + BitVec.ofNat 64 i)) :
    len ≤ off := by
  by_cases hle : len ≤ off
  · exact hle
  · exfalso
    have hj : len - 1 - off < len := by omega
    apply hdisj_hdr (len - 1 - off) hj
    refine ⟨ρ₁.size rHdr - 1, by omega, ?_⟩
    have hfHdr := hV₁.fits rHdr hrHdr
    have hbase : ρ₁.base rTop = ρ₁.base rHdr + BitVec.ofNat 64 (ρ₁.size rHdr) := by
      apply BitVec.eq_of_toNat_eq
      rw [hV₁.add_ofNat_toNat hrHdr (Nat.le_refl _), hadj]
    have h1 : BitVec.ofNat 64 (ρ₁.size rHdr) =
        BitVec.ofNat 64 (ρ₁.size rHdr - 1) + 1#64 := by
      rw [← BitVec.ofNat_add]; congr 1; omega
    have h2 : BitVec.ofNat 64 off + BitVec.ofNat 64 (len - 1 - off) + 1#64 =
        BitVec.ofNat 64 len := by
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
    rw [hbase, h1, BitVec.sub_eq_add_neg]
    have hsum : (ρ₁.base rHdr + (BitVec.ofNat 64 (ρ₁.size rHdr - 1) + 1#64) +
        BitVec.ofNat 64 off) + -(BitVec.ofNat 64 len) + BitVec.ofNat 64 (len - 1 - off) =
        (ρ₁.base rHdr + BitVec.ofNat 64 (ρ₁.size rHdr - 1)) +
        ((BitVec.ofNat 64 off + BitVec.ofNat 64 (len - 1 - off) + 1#64) +
          -(BitVec.ofNat 64 len)) := by ac_rfl
    rw [hsum, h2]
    have hz : BitVec.ofNat 64 len + -(BitVec.ofNat 64 len) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_neg]; omega
    rw [hz, BitVec.add_zero]

/-- If `ρ₁.base r + ρ₁.size r` is unmapped in `ρ₁`, any contiguous mapped slice starting at
`ρ₁.base r + off` (`off ≤ ρ₁.size r`) lies wholly inside `R_r(ρ₁)` (`off + len ≤ ρ₁.size r`). -/
theorem zs_contiguous_in_gap_fwd {cfg : ZSCfg} {ρ₁ : Placement} {m₁ : Mem 64}
    {r : RegionId} (hgap : ¬ zsInDom cfg ρ₁ (ρ₁.base r + BitVec.ofNat 64 (ρ₁.size r)))
    (hdom : ∀ p, (m₁.get? p).isSome = true → zsInDom cfg ρ₁ p)
    {off len : Nat} (hoff : off ≤ ρ₁.size r)
    (hmapped : ∀ i < len, (m₁.get? (ρ₁.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i)).isSome =
      true) :
    off + len ≤ ρ₁.size r := by
  by_cases hle : off + len ≤ ρ₁.size r
  · exact hle
  · exfalso
    have hmap := hmapped (ρ₁.size r - off) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hoff] at hmap
    exact hgap (hdom _ hmap)

/-- If `ρ₁.base r - 1` is unmapped in `ρ₁`, any contiguous mapped slice ending at
`ρ₁.base r + off` (`off ≤ ρ₁.size r`) satisfies `len ≤ off`. -/
theorem zs_contiguous_in_gap_bwd {cfg : ZSCfg} {ρ₁ : Placement} {m₁ : Mem 64}
    {r : RegionId} (hgap : ¬ zsInDom cfg ρ₁ (ρ₁.base r - 1#64))
    (hdom : ∀ p, (m₁.get? p).isSome = true → zsInDom cfg ρ₁ p)
    {off len : Nat}
    (hmapped : ∀ i < len, (m₁.get? ((ρ₁.base r + BitVec.ofNat 64 off) -
      BitVec.ofNat 64 len + BitVec.ofNat 64 i)).isSome = true) :
    len ≤ off := by
  by_cases hle : len ≤ off
  · exact hle
  · exfalso
    have hmap := hmapped (len - 1 - off) (by omega)
    have haddr : (ρ₁.base r + BitVec.ofNat 64 off) - BitVec.ofNat 64 len +
        BitVec.ofNat 64 (len - 1 - off) = ρ₁.base r - 1#64 := by
      have h2 : BitVec.ofNat 64 off + BitVec.ofNat 64 (len - 1 - off) + 1#64 =
          BitVec.ofNat 64 len := by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
      have hz : BitVec.ofNat 64 len + -(BitVec.ofNat 64 len) = 0#64 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_neg]; omega
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
      have h3 : (ρ₁.base r + BitVec.ofNat 64 off) + -(BitVec.ofNat 64 len) +
          BitVec.ofNat 64 (len - 1 - off) =
          (ρ₁.base r + -(1#64)) +
          ((BitVec.ofNat 64 off + BitVec.ofNat 64 (len - 1 - off) + 1#64) +
            -(BitVec.ofNat 64 len)) := by
        have h1z : (1#64 : BitVec 64) + -(1#64) = 0#64 := by decide
        calc (ρ₁.base r + BitVec.ofNat 64 off) + -(BitVec.ofNat 64 len) +
              BitVec.ofNat 64 (len - 1 - off)
            = (ρ₁.base r + BitVec.ofNat 64 off) + -(BitVec.ofNat 64 len) +
              BitVec.ofNat 64 (len - 1 - off) + 0#64 := (BitVec.add_zero _).symm
          _ = (ρ₁.base r + BitVec.ofNat 64 off) + -(BitVec.ofNat 64 len) +
              BitVec.ofNat 64 (len - 1 - off) + (1#64 + -(1#64)) := by rw [h1z]
          _ = (ρ₁.base r + -(1#64)) +
              ((BitVec.ofNat 64 off + BitVec.ofNat 64 (len - 1 - off) + 1#64) +
                -(BitVec.ofNat 64 len)) := by ac_rfl
      rw [h3, h2, hz, BitVec.add_zero]
    rw [haddr] at hmap
    exact hgap (hdom _ hmap)

/-- Every byte of `ArrSet hd₁ as vs` lies in `R2(ρ₁)` when `R2` has an unmapped top boundary
and every `ArrayFieldTag.ptr hd₁ a` is a bounded `R2` pointer! -/
theorem zs_arrSet_in_R2 {cfg : ZSCfg} {ρ₁ : Placement} {m₁ : Mem 64}
    (hgap2 : ¬ zsInDom cfg ρ₁ (ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2)))
    (hdom : ∀ p, (m₁.get? p).isSome = true → zsInDom cfg ρ₁ p)
    {hd₁ : FullHdr}
    (harrs : ∀ a : ArrayFieldTag, ∃ off ≤ ρ₁.size 2,
      ArrayFieldTag.ptr hd₁ a = ρ₁.base 2 + BitVec.ofNat 64 off)
    {as : List ArrayFieldTag} {vs : ArrVals} {s : Mem 64}
    (hsub : ZSSubMem s m₁) (ha : ArrSet hd₁ as vs s) :
    ∀ p ∈ s, inRegion ρ₁ 2 p := by
  have hatom : ∀ (a : ArrayFieldTag) (sa : Mem 64),
      ZSSubMem sa m₁ → arrAtom hd₁ a vs sa → ∀ p ∈ sa, inRegion ρ₁ 2 p := by
    intro a sa hsuba haa
    obtain ⟨off, hoff, hptr⟩ := harrs a
    have hcont : ∀ (len : Nat),
        (∀ i < len, ArrayFieldTag.ptr hd₁ a + BitVec.ofNat 64 i ∈ sa) →
        (∀ p ∈ sa, ∃ i < len, p = ArrayFieldTag.ptr hd₁ a + BitVec.ofNat 64 i) →
        ∀ p ∈ sa, inRegion ρ₁ 2 p := by
      intro len hin hall p hp
      have hfit : off + len ≤ ρ₁.size 2 :=
        zs_contiguous_in_gap_fwd hgap2 hdom hoff fun i hi => by
          rw [← hptr]
          have hm := hin i hi
          obtain ⟨b, hb⟩ :=
              Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hm)
          rw [ExtHashMap.get?_eq_getElem?, hsuba _ b hb]; rfl
      obtain ⟨i, hi, rfl⟩ := hall p hp
      exact ⟨off + i, by omega, by rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add]⟩
    cases a with
    | score | sim_sig =>
      obtain ⟨hin, hall⟩ := zs_array64_mem_iff haa; exact hcont _ hin hall
    | _ =>
      obtain ⟨hin, hall⟩ := zs_array_mem_iff haa; exact hcont _ hin hall
  induction as generalizing s with
  | nil =>
    unfold ArrSet at ha; rw [List.map_nil, ArrSet.sepL, emp_iff] at ha; subst ha
    intro p hp; exact absurd hp Std.ExtHashMap.not_mem_empty
  | cons a as ih =>
    unfold ArrSet at ha; rw [List.map_cons, ArrSet.sepL, sep_iff] at ha
    obtain ⟨s1, s2, rfl, hdj, h1, h2⟩ := ha
    have hsub1 : ZSSubMem s1 m₁ := fun p b hpb =>
      hsub p b (by
        have hns2 : p ∉ s2 := fun hp2 =>
          (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj p)
            (by rw [inter_eq, mem_inter_iff]
                exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hpb]; rfl), hp2⟩)
        rw [union_eq, getElem?_union, Std.ExtHashMap.getElem?_eq_none hns2, Option.none_or, hpb])
    have hsub2 : ZSSubMem s2 m₁ := fun p b hpb =>
      hsub p b (by rw [union_eq, getElem?_union, hpb, Option.some_or])
    intro p hp; rw [union_eq, mem_union_iff] at hp
    rcases hp with hp1 | hp2
    · exact hatom a s1 hsub1 h1 p hp1
    · exact ih hsub2 h2 p hp2

/-- Every byte of `swpSchedRegion hd₁` lies in `R2(ρ₁)` when `R1` sits immediately below `R2`
and `swpSchedRegion hd₁` is disjoint from `R1(ρ₁)` (`hd₁.At hp₁ ⋆ array64 (ρ₁.base 1) ext`)! -/
theorem zs_swpSched_in_R2 {cfg : ZSCfg} {ρ₁ : Placement}
    (hV₁ : ZSValidPlacement cfg ρ₁) (hr1 : 1 < cfg.numRegions)
    (hsz1 : ρ₁.size 1 = 3456)
    (hadj : (ρ₁.base 1).toNat + ρ₁.size 1 = (ρ₁.base 2).toNat)
    {hd₁ : FullHdr} {ext : List (BitVec 64)} (hext : ext.length = 288)
    {off_ar : Nat} (hoff : off_ar ≤ ρ₁.size 2)
    (har : hd₁.arena = ρ₁.base 2 + BitVec.ofNat 64 off_ar)
    {s_hdr s_ext s_swp : Mem 64}
    (hhdr : s_hdr = hd₁.At (ρ₁.base 1 + 2304#64))
    (hsext : array64 (ρ₁.base 1) ext s_ext)
    (hswp : swpSchedRegion hd₁ s_swp)
    (hdj_hdr : s_hdr.inter s_swp = ∅) (hdj_ext : s_ext.inter s_swp = ∅) :
    ∀ p ∈ s_swp, inRegion ρ₁ 2 p := by
  obtain ⟨bs, hlen, rfl⟩ := hswp
  have hhd_len : hd₁.toBytes.length = 1152 := by
    rw [zsFullHdrToBytes_eq_wordsToBytes, zs_wordsToBytes_length, zsFullHdrWords_length]
  have hmem_R1 : ∀ p, inRegion ρ₁ 1 p → p ∈ s_hdr ∨ p ∈ s_ext := by
    rintro p ⟨o, ho, rfl⟩
    rw [hsz1] at ho
    by_cases h2304 : o < 2304
    · right; exact (zs_array64_mem_iff hsext).1 o (by rw [hext]; omega)
    · left; subst hhdr
      change ρ₁.base 1 + BitVec.ofNat 64 o ∈ hd₁.toBytes.At (ρ₁.base 1 + 2304#64)
      rw [mem_At_iff, hhd_len]
      refine ⟨o - 2304, by omega, ?_⟩
      rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      exact congrArg (ρ₁.base 1 + ·) (congrArg (BitVec.ofNat 64) (by omega))
  have hdisj : ∀ i < swpSchedBytes hd₁,
      ¬ inRegion ρ₁ 1 ((ρ₁.base 2 + BitVec.ofNat 64 off_ar) -
        BitVec.ofNat 64 (swpSchedBytes hd₁) + BitVec.ofNat 64 i) := by
    intro i hi hin1
    have hmswp : (ρ₁.base 2 + BitVec.ofNat 64 off_ar) - BitVec.ofNat 64 (swpSchedBytes hd₁) +
        BitVec.ofNat 64 i ∈ bs.At (hd₁.arena - BitVec.ofNat 64 (swpSchedBytes hd₁)) := by
      rw [har, mem_At_iff]; exact ⟨i, by omega, rfl⟩
    rcases hmem_R1 _ hin1 with h1 | h2
    · exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj_hdr _)
        (by rw [inter_eq, mem_inter_iff]; exact ⟨h1, hmswp⟩)
    · exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj_ext _)
        (by rw [inter_eq, mem_inter_iff]; exact ⟨h2, hmswp⟩)
  have hle : swpSchedBytes hd₁ ≤ off_ar :=
    zs_contiguous_in_top_region_bwd_mod hV₁ hr1 (by omega) hadj hdisj
  intro p hp
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hp
  refine ⟨off_ar - swpSchedBytes hd₁ + i, by omega, ?_⟩
  rw [har, BitVec.sub_eq_add_neg]
  have hsub : BitVec.ofNat 64 off_ar + -(BitVec.ofNat 64 (swpSchedBytes hd₁)) =
      BitVec.ofNat 64 (off_ar - swpSchedBytes hd₁) := by
    have ha : BitVec.ofNat 64 (off_ar - swpSchedBytes hd₁) +
        BitVec.ofNat 64 (swpSchedBytes hd₁) = BitVec.ofNat 64 off_ar := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
    have hz : BitVec.ofNat 64 (swpSchedBytes hd₁) + -(BitVec.ofNat 64 (swpSchedBytes hd₁)) = 0#64 :=
        by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_neg]; omega
    rw [← ha, BitVec.add_assoc, hz, BitVec.add_zero]
  rw [BitVec.add_assoc (ρ₁.base 2), hsub, BitVec.add_assoc, ← BitVec.ofNat_add]

end

#assert_std3 kissatZSShardSubsets
#assert_std3 kissatZSCfg_fieldRangesScalar
#assert_std3 kissatZSShardSubsets_cover
#assert_std3 kissat_zsCalleeSpec
#assert_std3 kissat_zsFnLockstepGood
#assert_std3 zsFnInitArenas_mem
#assert_std3 zsFnInitStateImpl_mem
#assert_std3 zsFnInitState_mem
#assert_std3 zsFnInitWorkspace_mem
#assert_std3 zsFnSolveBytesSeeded_mem
#assert_std3 zsFnSolveBytes_mem
#assert_std3 zsRelocFullHdr
#assert_std3 zsFullHdrWords0
#assert_std3 zsFullHdrWords1
#assert_std3 zsFullHdrWords2
#assert_std3 zsFullHdrWords3
#assert_std3 zsFullHdrWords
#assert_std3 zsWordsToBytes
#assert_std3 zsRelocFullHdrWord
#assert_std3 zsFullHdrWords_length
#assert_std3 zsFullHdrWords_relocate
#assert_std3 zsFullHdrToBytes_eq_wordsToBytes
#assert_std3 zs_arrayFieldTag_ptr_reloc
#assert_std3 zs_expectedArrLen_reloc
#assert_std3 zs_swpSchedBytes_reloc
#assert_std3 zs_denseHdrBounds_reloc
#assert_std3 zs_searchHdrBounds_reloc
#assert_std3 zs_arrLensOk_reloc
#assert_std3 zs_extendStackOk_reloc
#assert_std3 zs_searchSparseInv_reloc
#assert_std3 zs_parseSparseInv_reloc
#assert_std3 zs_initPtrsUpd_reloc
#assert_std3 zs_initArenasUpd_reloc
#assert_std3 zsArrayFieldSlot
#assert_std3 zs_arrayFieldSlot_lt
#assert_std3 zs_arrayFieldSlot_kind
#assert_std3 zs_arrayFieldSlot_word
#assert_std3 zs_memRel_fullHdr_extract
#assert_std3 zs_memRel_bytes_transfer
#assert_std3 zsShiftRegMem
#assert_std3 ZSSubMem
#assert_std3 zs_subMem_of_sep
#assert_std3 zs_subMem_union
#assert_std3 zs_subMem_exists_frame
#assert_std3 zsShiftRegMem_getElem?_in
#assert_std3 zsShiftRegMem_mem_inRegion
#assert_std3 zsShiftRegMem_empty
#assert_std3 zsShiftRegMem_disjoint
#assert_std3 zsShiftRegMem_union
#assert_std3 zsShiftRegMem_sep
#assert_std3 zsShiftRegMem_At
#assert_std3 zsShiftRegMem_bytes
#assert_std3 zsShiftRegMem_region
#assert_std3 zsShiftRegMem_array
#assert_std3 zsShiftRegMem_array64
#assert_std3 zsShiftRegMem_subMem
#assert_std3 zsShiftRegMem_arrAtom
#assert_std3 zsShiftRegMem_arrSet
#assert_std3 zsShiftRegMem_swpSched
#assert_std3 zs_array_mem_iff
#assert_std3 zs_array64_mem_iff
#assert_std3 zs_contiguous_in_top_region_bwd_mod
#assert_std3 zs_contiguous_in_gap_fwd
#assert_std3 zs_contiguous_in_gap_bwd
#assert_std3 zs_arrSet_in_R2
#assert_std3 zs_swpSched_in_R2

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatAll
