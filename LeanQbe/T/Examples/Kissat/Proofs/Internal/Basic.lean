/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Std.Bytes

/-!
# Shared Pure Helper Lemmas for `Proofs.Internal` (`Proofs.Internal.Basic`)

Pure sizing, alignment, `BitVec`, and `List` helper lemmas shared across the per-function
WP proofs under `Proofs/Internal/*.lean` (`0` `Src.*` imports, `0` `Proof.*` imports, no
`public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal

/-! ## 1. Sizing & Alignment Bounds -/

public theorem fullMinDepthOf_le (mx : Nat) : fullMinDepthOf mx ≤ 1000 := by
  unfold fullMinDepthOf; split <;> omega

public theorem fullFixedBytes_lt {mx : Nat} (hmx : mx < 2 * dimacsBound) :
    fullFixedBytes mx < 2 ^ 38 := by
  have hmd := fullMinDepthOf_le mx
  unfold fullFixedBytes valsBytes markBytes u32FullBytes dimacsBound at *
  omega

public theorem fullInitAp_add_rp_le (adyn : Nat) :
    fullInitAp adyn + fullInitRp adyn ≤ adyn / 8 := by
  have h1 : fullInitAp adyn ≤ (adyn / 8 * 3) / 5 := Nat.min_le_left _ _
  have h2 : fullInitAp adyn ≤ 134217727 := Nat.min_le_right _ _
  unfold fullInitRp
  omega

/-! ## 2. BitVec Arithmetic & Alignment -/

public theorem bv64_align8_add7 {x : BitVec 64} (hx : x.toNat + 7 < 2 ^ 64) :
    (x + 7#64) &&& ~~~7#64 = BitVec.ofNat 64 (((x.toNat + 7) / 8) * 8) := by
  exact (fun _ => by grind) hx

public theorem bv64_align8_ofNat {n : Nat} (hn : n + 7 < 2 ^ 64) :
    (BitVec.ofNat 64 n + 7#64) &&& ~~~7#64 = BitVec.ofNat 64 (((n + 7) / 8) * 8) := by
  have htn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simpa only [htn] using bv64_align8_add7 (x := BitVec.ofNat 64 n) (by rw [htn]; exact hn)

public theorem bv64_shl_eq (k : Nat) {x : BitVec 64} (hx : 2 ^ k * x.toNat < 2 ^ 64) :
    x <<< k = BitVec.ofNat 64 (2 ^ k * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm,
    Nat.mod_eq_of_lt hx]

public theorem bv64_ushr_eq (k : Nat) (x : BitVec 64) :
    x >>> k = BitVec.ofNat 64 (x.toNat / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

public theorem bv64_and_not1_le (x : BitVec 64) :
    (x &&& ~~~(1 : BitVec 64)).toNat ≤ x.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_left

/-! ## 3. List Fill & Equality Helpers -/

public theorem list_eq_replicate_of_forall {α : Type} {xs : List α} {n : Nat} {x : α}
    (hlen : xs.length = n) (h : ∀ j < n, xs[j]? = some x) : xs = List.replicate n x := by
  refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 => ?_
  have hg := h j (by simpa using hj2)
  rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hg; simpa using hg

public theorem list_eq_map_range_of_forall {xs : List (BitVec 32)} {n : Nat}
    (hlen : xs.length = n) (h : ∀ j < n, xs[j]? = some (BitVec.ofNat 32 j)) :
    xs = (List.range n).map (BitVec.ofNat 32) := by
  refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 => ?_
  have hj : j < n := by simpa using hj2
  have hg := h j hj
  rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hg; simpa [hj] using hg

public theorem wvec_eq_replicate_of_pairs {xs : List (BitVec 32)} {n : Nat}
    (hlen : xs.length = 2 * n)
    (h : ∀ j < n, xs[2 * j]? = some 0#32 ∧ xs[2 * j + 1]? = some 0#32) :
    xs = List.replicate (2 * n) 0#32 := by
  refine list_eq_replicate_of_forall hlen fun i hi => ?_
  have hp := h (i / 2) (by omega)
  rcases (by omega : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1) with he | he
  · rw [he]; exact hp.1
  · rw [he]; exact hp.2

/-! ## 4. `FullHdr` 140-Word Tail Helpers -/

@[expose] public def hdrChunkA (h : FullHdr) : List (BitVec 64) :=
  [ h.arena_cap, h.wcap, h.arena_len, h.wlen, h.values, h.mark, h.level, h.reason, h.trail,
    h.watch_vec, h.arena, h.watch_stk, h.delayed, h.tmp_lits, h.trail_end, h.propagated,
    h.cur_level, h.fuel, h.confl_ref, h.tmp_cnt, h.tmp_len, h.heap, h.pos, h.score, h.phases,
    h.min_stk, h.min_clr, h.heap_len, h.scinc, h.min_depth, h.min_clr_len, h.min_clr_full,
    h.rel_period, h.rel_limit, h.rel_wait ]

@[expose] public def hdrChunkB (h : FullHdr) : List (BitVec 64) :=
  [ h.rel_u, h.rel_v, h.rel_trigger, h.conflicts, h.learned_lits, h.min_removed, h.trail_pos,
    h.q_prev, h.q_next, h.q_stamp, h.phases_target, h.phases_best, h.wsort, h.shrink_stk,
    h.red_refs, h.glue_used, h.red_cap, h.delayed_cap, h.delayed_len, h.wusable, h.arena_garbage,
    h.first_reducible, h.num_irred, h.num_redundant, h.num_binary, h.unflushed, h.probing,
    h.confl_type, h.confl_lit0, h.confl_lit1, h.stable, h.switched, h.mode_count,
    h.mode_confl_lim, h.mode_tick_lim ]

@[expose] public def hdrChunkC (h : FullHdr) : List (BitVec 64) :=
  [ h.mode_saved_ticks, h.search_ticks, h.q_first, h.q_last, h.q_search_idx, h.q_search_stamp,
    h.q_cur_stamp, h.target_assigned, h.best_assigned, h.rephase_limit, h.rephased,
    h.reduce_limit, h.reductions, h.tier1, h.tier2, h.restarts, h.restart_limit,
    h.ema_fast_biased, h.ema_fast_exp, h.ema_slow_biased, h.ema_slow_exp, h.oom, h.max_vars,
    h.cur_vars, h.bva_cap, h.unassigned, h.flags, h.lit_mark, h.repr, h.sim_sig, h.frame_trail,
    h.frame_dec, h.work_stk1, h.work_stk2, h.tarjan_mark ]

@[expose] public def hdrChunkD (h : FullHdr) : List (BitVec 64) :=
  [ h.tarjan_reach, h.walk_vals, h.walk_best, h.extend_stk, h.extend_cap, h.extend_len,
    h.scratch_buf, h.scratch_cap, h.last_learned, h.rng_state, h.chrono_levels, h.otfs_cnt,
    h.eager_sub_cnt, h.probe_limit, h.probings, h.elim_limit, h.eliminations, h.elim_bound,
    h.dense_mode, h.inconsistent, h.iterating, h.hbr_cnt, h.trans_cnt, h.viv_cnt, h.subst_cnt,
    h.cong_cnt, h.sweep_cnt, h.bve_cnt, h.bce_cnt, h.bva_cnt, h.walk_cnt_stat, h.fwd_sub_cnt,
    h.fwd_str_cnt, h.ant_sz, h.res_sz ]

@[expose] public def hdrWords140 (h : FullHdr) : List (BitVec 64) :=
  hdrChunkA h ++ (hdrChunkB h ++ (hdrChunkC h ++ hdrChunkD h))

public theorem hdrWords140_len (h : FullHdr) : (hdrWords140 h).length = 140 := by
  simp only [hdrWords140, hdrChunkA, hdrChunkB, hdrChunkC, hdrChunkD, List.length_append,
    List.length_cons, List.length_nil]

private theorem fullHdr_toBytes_hdrWords140 (h : FullHdr) :
    FullHdr.toBytes h = h.d.toBytes ++ bytesOf (t := i64) (hdrWords140 h) := by
  unfold FullHdr.toBytes KissatDimacs.toBytes hdrWords140 hdrChunkA hdrChunkB hdrChunkC hdrChunkD
    bytesOf toBits Ty.bytes Ty.size i64
  simp only [List.append_assoc]; rfl

public theorem hdrAt_eq_dimacs_array64 (hp : BitVec 64) (h : FullHdr) :
    Eq (h.At hp) = (Eq (h.d.At hp) ⋆ array64 (hp + 32) (hdrWords140 h)) := by
  have hfit : 8 * (hdrWords140 h).length ≤ 2 ^ 64 := by rw [hdrWords140_len]; decide
  have hlen_d := KissatDimacs.toBytes_length h.d
  have hsplit := FC.bytes_prefix hp (FullHdr.toBytes h) 32
    (by rw [FullHdr.toBytes_length]; decide) (by rw [FullHdr.toBytes_length]; decide)
  rw [fullHdr_toBytes_hdrWords140, List.take_left' hlen_d, List.drop_left' hlen_d,
    show (BitVec.ofNat 64 32 : BitVec 64) = 32 from rfl] at hsplit
  rw [show Eq (h.At hp) = bytes hp (FullHdr.toBytes h) from rfl, fullHdr_toBytes_hdrWords140,
    hsplit, show bytes hp h.d.toBytes = Eq (h.d.At hp) from rfl, array64_eq_array]
  congr 1; funext m; apply propext; constructor
  · intro hm; have hb := array_bytes (t := i64) (hp + 32) (hdrWords140 h) hfit
    change (bytesOf (t := i64) (hdrWords140 h)).At (hp + 32) = m at hm; rwa [hm] at hb
  · intro hm; exact (array_eq_bytesOf (t := i64) (hp + 32) _ hfit hm).symm

end LeanQbe.T.Examples.Kissat.Proofs.Internal

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

public theorem kissatZeroTables1Spec_xfree : Spec.XFree kissatZeroTables1Spec :=
  fun _ _ _ _ _ h => h

public theorem kissatZeroTables2Spec_xfree : Spec.XFree kissatZeroTables2Spec :=
  fun _ _ _ _ _ h => h

public theorem kissatInitHeaderSpec_xfree : Spec.XFree kissatInitHeaderSpec :=
  fun _ _ _ _ _ h => h

public theorem kissatCalcMaxVarsSpec_xfree : Spec.XFree kissatCalcMaxVarsSpec :=
  fun _ _ _ _ _ h => h

public theorem kissatCalcExtendCapSpec_xfree : Spec.XFree kissatCalcExtendCapSpec :=
  fun _ _ _ _ _ h => h

public theorem kissatCalcScratchCapSpec_xfree : Spec.XFree kissatCalcScratchCapSpec :=
  fun _ _ _ _ _ h => h

public theorem kissatInitArenasSpec_xfree : Spec.XFree kissatInitArenasSpec :=
  fun _ _ _ _ _ h => h

end LeanQbe.T.Examples.Kissat.Spec.Internal
