/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Shared Pure Arithmetic, `ArrSet` Carve/Merge & Bounds Helpers (`Proofs.PropSearch.Basic`)

Provides:
1. Pure `BitVec`, `Nat`, and `List` arithmetic/masking helpers.
2. `ArrSet` carving/merging bridges among `WatchPushMem`, `DelayedFlushMem`,
   `PropSearchM6Mem`, `FlushTrailM6Mem`, and `BacktrackMem`.
3. `PropSearchHdrBounds`, `ArrLensOk`, `PropSearchHdrPres`, and `FlushTrailHdrPres`
   maintenance lemmas.

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Pure `BitVec`, `Nat` & `List` Helpers -/

public theorem bv64_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

public theorem bv64_add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := bv64_add_toNat (by simpa using h)

public theorem bv64_add2_toNat {a : BitVec 64} (h : a.toNat + 2 < 2 ^ 64) :
    (a + 2#64).toNat = a.toNat + 2 := bv64_add_toNat (by simpa using h)

public theorem bv64_add3_toNat {a : BitVec 64} (h : a.toNat + 3 < 2 ^ 64) :
    (a + 3#64).toNat = a.toNat + 3 := bv64_add_toNat (by simpa using h)

public theorem bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)]

public theorem bv64_sub1_toNat {f : BitVec 64} (hf : f ≠ 0#64) :
    (f - 1#64).toNat = f.toNat - 1 := by
  have hpos : 0 < f.toNat := Nat.pos_of_ne_zero fun h0 =>
    hf (BitVec.eq_of_toNat_eq (by simpa using h0))
  have h1 : (1#64 : BitVec 64).toNat ≤ f.toNat := hpos
  exact bv64_sub_toNat h1

public theorem bv64_toNat_pos_of_ne_zero {f : BitVec 64} (hf : f ≠ 0#64) : 0 < f.toNat :=
  Nat.pos_of_ne_zero fun h0 => hf (BitVec.eq_of_toNat_eq (by simpa using h0))

public theorem bv64_ofNat_toNat_lt {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv64_shl1_u32 (x : BitVec 32) : (x.setWidth 64 <<< 1#64).toNat = 2 * x.toNat := by
  have hx := x.isLt
  have h1 : (x.setWidth 64 <<< 1#64).toNat = ((x.setWidth 64).toNat * 2) % 2 ^ 64 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [h1, bv32_setWidth64_toNat, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

public theorem bv64_shl1_u32_add1 (x : BitVec 32) :
    (x.setWidth 64 <<< 1#64 + 1#64).toNat = 2 * x.toNat + 1 := by
  have hx := x.isLt
  rw [bv64_add1_toNat (by rw [bv64_shl1_u32]; omega), bv64_shl1_u32]

public theorem bv32_lshr1_toNat (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  have h1 : x >>> 1#32 = x >>> (1 : Nat) := rfl
  rw [h1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem bv32_lshr1_zext64_toNat (x : BitVec 32) :
    ((x >>> 1#32).setWidth 64).toNat = x.toNat / 2 := by
  rw [bv32_setWidth64_toNat, bv32_lshr1_toNat]

public theorem bv32_sle0_eq_not_slt0 (x : BitVec 32) : (0#32).sle x = !(x.slt 0#32) := by
  simp only [BitVec.sle, BitVec.slt]
  change decide (0 ≤ x.toInt) = !decide (x.toInt < 0)
  by_cases h : x.toInt < 0 <;> simp [h, show (0 ≤ x.toInt) ↔ ¬(x.toInt < 0) by omega]

public theorem bv32_mask7f_flag0 (x : BitVec 32) :
    ((x &&& pwLitMask) &&& pwBinFlag) = 0#32 :=
  (bv32_mask_7fffffff_basic x).1

public theorem bv32_mask7f_ne_sentinel (x : BitVec 32) :
    (x &&& pwLitMask) ≠ 0xFFFFFFFF#32 :=
  (bv32_mask_7fffffff_basic x).2

public theorem bv32_mask7f_toNat_lt {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x &&& pwLitMask).toNat = x.toNat := by
  rw [pwLitMask, BitVec.toNat_and, show (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

public theorem bv32_bin_rsn_props {x : BitVec 32} (hx : x.toNat < 2 ^ 31 - 1) :
    let rsn := (x &&& pwLitMask) ||| pwBinFlag
    rsn ≠ 0xFFFFFFFF#32 ∧ (rsn &&& pwBinFlag) ≠ 0#32 ∧
    (rsn &&& pwLitMask).toNat = x.toNat := by
  have hx_lt : x.toNat < 2 ^ 31 := by omega
  have hm : (x &&& pwLitMask).toNat = x.toNat := bv32_mask7f_toNat_lt hx_lt
  have h1 : ((((x &&& pwLitMask) ||| pwBinFlag) &&& pwBinFlag)) = pwBinFlag := by
    rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
      show (pwLitMask &&& pwBinFlag) = 0#32 by decide,
      BitVec.and_zero, BitVec.zero_or,
      show (pwBinFlag &&& pwBinFlag) = pwBinFlag by decide]
  have hfl : ((x &&& pwLitMask) ||| pwBinFlag) &&& pwBinFlag ≠ 0#32 := by
    rw [h1]; exact by decide
  have hval : (((x &&& pwLitMask) ||| pwBinFlag) &&& pwLitMask).toNat = x.toNat := by
    have heq : ((x &&& pwLitMask) ||| pwBinFlag) &&& pwLitMask = x &&& pwLitMask := by
      rw [BitVec.and_or_distrib_right,
        show (pwBinFlag &&& pwLitMask) = 0#32 by decide, BitVec.or_zero,
        BitVec.and_assoc, show (pwLitMask &&& pwLitMask) = pwLitMask by decide]
    rw [heq, hm]
  have hne : ((x &&& pwLitMask) ||| pwBinFlag) ≠ 0xFFFFFFFF#32 := by
    intro h
    have hv := congrArg (fun z => (z &&& pwLitMask).toNat) h
    rw [hval] at hv
    have hs : (0xFFFFFFFF#32 &&& pwLitMask).toNat = 2 ^ 31 - 1 := by decide
    omega
  exact ⟨hne, hfl, hval⟩

public theorem binWatchWord_ne_sentinel {w : BitVec 32}
    (hlt : (w &&& pwLitMask).toNat < 2 ^ 31 - 1) : w ≠ 0xFFFFFFFF#32 := by
  intro heq; subst heq
  have hv : (0xFFFFFFFF#32 &&& pwLitMask).toNat = 2 ^ 31 - 1 := by decide
  omega

public theorem bv32_ne_sentinel_of_flag0 {x : BitVec 32} (hf : (x &&& pwBinFlag) = 0#32) :
    x ≠ 0xFFFFFFFF#32 := by
  intro heq; subst heq; revert hf; decide

public theorem bv32_xor1_props {lit : BitVec 32} {cv : Nat} (hlt : lit.toNat < 2 * cv) :
    (lit ^^^ 1#32).toNat < 2 * cv ∧
    (lit ^^^ 1#32).toNat / 2 = lit.toNat / 2 ∧
    (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := by
  have hx : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := bv32_xor1_toNat lit
  have hd : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := nat_xor1_div2 lit.toNat
  refine ⟨by rw [hx]; omega, by rw [hx, hd], hx⟩

public theorem bv64_mul3_toNat {n : Nat} (hn : 3 * n < 2 ^ 64) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n * 3#64).toNat = 3 * n := by
  rw [BitVec.toNat_mul, bv64_ofNat_toNat_lt hlt,
    show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

public theorem list_set_eq_self {α : Type} {xs : List α} {i : Nat} {v : α}
    (hget : xs[i]? = some v) : xs.set i v = xs := by
  by_cases hi : i < xs.length
  · have hv : xs[i]'hi = v := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hget)
    rw [← hv]; exact List.set_getElem_self hi
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)] at hget
    cases hget

public theorem list_getElem_idx_eq {α : Type} [Inhabited α] {xs : List α} {i j : Nat}
    (hij : i = j) (hi : i < xs.length) (hj : j < xs.length) :
    xs[i]'hi = xs[j]'hj := by
  subst hij; rfl

/-! ## 2. `ArrSet` Carve / Merge & `BacktrackMem` Bridges -/

/-- Exact 13-array tag list matching `Spec.Backtrack.BacktrackMem`. -/
@[expose] public def backtrackArrs : List ArrayFieldTag :=
  [.values, .phases_target, .phases_best, .flags, .level, .reason,
   .trail, .trail_pos, .q_stamp, .frame_trail, .heap, .pos, .score]

public theorem backtrackArrs_nodup : backtrackArrs.Nodup := by decide
public theorem backtrackArrs_subset_flushTrail : backtrackArrs ⊆ flushTrailArrs := by decide

/-- Unfold `ArrSet h watchPushArrs vs` into its `3` contiguous array atoms. -/
public theorem arrSet_watchPush_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h watchPushArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.wsort vs.wsort) := by
  simp only [ArrSet, watchPushArrs, List.map, ArrSet.sepL, arrAtom, sep_emp, sep_assoc]

/-- Unfold `ArrSet h delayedFlushArrs vs` into `WatchPush` + `delayed`. -/
public theorem arrSet_delayedFlush_split_watchPush (h : FullHdr) (vs : ArrVals) :
    ArrSet h delayedFlushArrs vs =
      (ArrSet h watchPushArrs vs ⋆ array (t := i32) h.delayed vs.delayed) := by
  have heq1 : ArrSet h delayedFlushArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.wsort vs.wsort ⋆
        array (t := i32) h.delayed vs.delayed) := by
    simp only [ArrSet, delayedFlushArrs, List.map, ArrSet.sepL, arrAtom, sep_emp, sep_assoc]
  rw [heq1, arrSet_watchPush_eq]

/-- Carve `delayedFlushArrs` (`4` arrays) out of `propSearchArrs` (`12` arrays). -/
public theorem propSearchArrs_carve_delayedFlush (h : FullHdr) (vs : ArrVals) :
    ArrSet h propSearchArrs vs =
      (ArrSet h delayedFlushArrs vs ⋆
        ArrSet h (propSearchArrs.filter (· ∉ delayedFlushArrs)) vs) :=
  ArrSet.carve (h := h) (as := propSearchArrs) (vs := vs) delayedFlushArrs
    delayedFlushArrs_subset_propSearch propSearchArrs_nodup delayedFlushArrs_nodup

/-- Carve `watchPushArrs` (`3` arrays) out of `propSearchArrs` (`12` arrays). -/
public theorem propSearchArrs_carve_watchPush (h : FullHdr) (vs : ArrVals) :
    ArrSet h propSearchArrs vs =
      (ArrSet h watchPushArrs vs ⋆
        ArrSet h (propSearchArrs.filter (· ∉ watchPushArrs)) vs) :=
  ArrSet.carve (h := h) (as := propSearchArrs) (vs := vs) watchPushArrs
    (fun _ h1 => delayedFlushArrs_subset_propSearch (watchPushArrs_subset_delayedFlush h1))
    propSearchArrs_nodup (by decide)

/-- Carve `propSearchArrs` (`12` arrays) out of `flushTrailArrs` (`19` arrays). -/
public theorem flushTrailArrs_carve_propSearch (h : FullHdr) (vs : ArrVals) :
    ArrSet h flushTrailArrs vs =
      (ArrSet h propSearchArrs vs ⋆
        ArrSet h (flushTrailArrs.filter (· ∉ propSearchArrs)) vs) :=
  ArrSet.carve (h := h) (as := flushTrailArrs) (vs := vs) propSearchArrs
    propSearchArrs_subset_flushTrail flushTrailArrs_nodup propSearchArrs_nodup

/-- Equate `BacktrackMem` directly with `Eq (h.At hp) ⋆ ArrSet h backtrackArrs vs`. -/
public theorem backtrackMem_eq_arrSet (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) :
    BacktrackMem hp h vs.values vs.phases_target vs.phases_best vs.flags vs.level vs.reason
      vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos vs.score =
    (Eq (h.At hp) ⋆ ArrSet h backtrackArrs vs) := by
  have heq : ArrSet h backtrackArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i8) h.phases_target vs.phases_target ⋆
       array (t := i8) h.phases_best vs.phases_best ⋆ array (t := i32) h.flags vs.flags ⋆
       array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
       array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.trail_pos vs.trail_pos ⋆
       array (t := i32) h.q_stamp vs.q_stamp ⋆ array (t := i32) h.frame_trail vs.frame_trail ⋆
       array (t := i32) h.heap vs.heap ⋆ array (t := i32) h.pos vs.pos ⋆
       array64 h.score vs.score) := by
    simp only [ArrSet, backtrackArrs, List.map, ArrSet.sepL, arrAtom, sep_emp, sep_assoc]
  unfold BacktrackMem
  rw [heq]
  ac_rfl

/-- Carve `backtrackArrs` (`13` arrays) out of `flushTrailArrs` (`19` arrays). -/
public theorem flushTrailArrs_carve_backtrack (h : FullHdr) (vs : ArrVals) :
    ArrSet h flushTrailArrs vs =
      (ArrSet h backtrackArrs vs ⋆
        ArrSet h (flushTrailArrs.filter (· ∉ backtrackArrs)) vs) :=
  ArrSet.carve (h := h) (as := flushTrailArrs) (vs := vs) backtrackArrs
    backtrackArrs_subset_flushTrail flushTrailArrs_nodup backtrackArrs_nodup

/-- Unfold `ArrSet h propSearchArrs vs` into explicit array atoms for FrameCalc inner loops. -/
public theorem arrSet_propSearch_unfold (h : FullHdr) (vs : ArrVals) :
    ArrSet h propSearchArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
       array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
       array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.trail_pos vs.trail_pos ⋆
       array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.arena vs.arena ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i8) h.phases vs.phases ⋆
       array (t := i32) h.q_prev vs.q_prev ⋆ array (t := i32) h.q_next vs.q_next ⋆
       array (t := i32) h.q_stamp vs.q_stamp ⋆ array (t := i32) h.heap vs.heap ⋆
       array (t := i32) h.pos vs.pos ⋆ array64 h.score vs.score ⋆
       array (t := i32) h.glue_used vs.glue_used ⋆ array (t := i32) h.wsort vs.wsort ⋆
       array (t := i32) h.delayed vs.delayed) := by
  simp only [ArrSet, propSearchArrs, List.map, ArrSet.sepL, arrAtom, sep_emp, sep_assoc]

/-! ## 3. `ArrLensOk`, `PropSearchHdrBounds` & Header Update Maintenance -/

public theorem propArrLensOk_set {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hl : ArrLensOk h as vs) {a : ArrayFieldTag} {xs : List (Val a.elemTy)}
    (hxs : xs.length = expectedArrLen h a) : ArrLensOk h as (vs.set a xs) := by
  intro b hb
  by_cases hba : b = a
  · subst hba; simpa [ArrVals.get_set_self] using hxs
  · rw [ArrVals.get_set_ne vs hba xs]; exact hl b hb

public theorem propSearchHdrBounds_max_vars_lt32 {h : FullHdr} (hb : PropSearchHdrBounds h) :
    2 * h.max_vars.toNat < 2 ^ 32 := by
  have := hb.dense.max_vars_lt; unfold dimacsBound at this; omega

public theorem propSearchHdrBounds_wcap_lt32 {h : FullHdr} (hb : PropSearchHdrBounds h) :
    h.wcap.toNat < 2 ^ 31 := by
  have := hb.dense.wcap_lt; unfold dimacsBound at this; omega

public theorem propSearchHdrBounds_arena_cap_lt32 {h : FullHdr} (hb : PropSearchHdrBounds h) :
    h.arena_cap.toNat < 2 ^ 31 := by
  have := hb.dense.arena_cap_lt; unfold dimacsBound at this; omega

public theorem propSearchHdrBounds_delayed_cap_lt32 {h : FullHdr} (hb : PropSearchHdrBounds h) :
    h.delayed_cap.toNat < 2 ^ 31 := by
  have := hb.delayed_cap_lt; unfold dimacsBound at this; omega

public theorem propSearchHdrBounds_pushWatchHdr {h : FullHdr} (hb : PropSearchHdrBounds h)
    {wlen' wu' : BitVec 64} (hw : WatchHdrBounds (pushWatchHdr h wlen' wu')) :
    PropSearchHdrBounds (pushWatchHdr h wlen' wu') where
  dense :=
    { max_vars_lt := hw.max_vars_lt
      arena_cap_lt := hb.dense.arena_cap_lt
      wcap_lt := hw.wcap_lt
      cur_vars_le := hw.cur_vars_le
      arena_len_le := hb.dense.arena_len_le
      wlen_le := hw.wlen_le
      trail_end_le := hb.dense.trail_end_le
      propagated_le := hb.dense.propagated_le }
  delayed_cap_lt := hb.delayed_cap_lt

public theorem propSearchHdrBounds_propSearchHdr {h : FullHdr}
    (hb : PropSearchHdrBounds h)
    (unass unfl wlen wu fuel ctype cref c0 c1 oom te prop st qsi qss qf ql hl : BitVec 64)
    (hwl : wlen.toNat ≤ h.wcap.toNat) (hte : te.toNat ≤ h.cur_vars.toNat)
    (hpr : prop.toNat ≤ te.toNat) :
    PropSearchHdrBounds
      (propSearchHdr h unass unfl wlen wu fuel ctype cref c0 c1 oom te prop st qsi qss qf ql
        hl) where
  dense :=
    { max_vars_lt := hb.dense.max_vars_lt
      arena_cap_lt := hb.dense.arena_cap_lt
      wcap_lt := hb.dense.wcap_lt
      cur_vars_le := hb.dense.cur_vars_le
      arena_len_le := hb.dense.arena_len_le
      wlen_le := hwl
      trail_end_le := hte
      propagated_le := hpr }
  delayed_cap_lt := hb.delayed_cap_lt

public theorem arrLensOk_of_propSearchHdr {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hl : ArrLensOk h as vs)
    (unass unfl wlen wu fuel ctype cref c0 c1 oom te prop st qsi qss qf ql hl' : BitVec 64) :
    ArrLensOk
      (propSearchHdr h unass unfl wlen wu fuel ctype cref c0 c1 oom te prop st qsi qss qf ql hl')
      as vs :=
  arrLensOk_congr_hdr rfl hl

public theorem arrLensOk_of_flushTrailHdr {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hl : ArrLensOk h as vs)
    (ta ba hl' unass qsi qss qf ql te prop cl unfl wlen wu fuel ctype cref c0 c1 oom st inc :
      BitVec 64) :
    ArrLensOk
      (flushTrailHdr h ta ba hl' unass qsi qss qf ql te prop cl unfl wlen wu fuel ctype cref c0 c1
        oom st inc)
      as vs :=
  arrLensOk_congr_hdr rfl hl

public theorem flushTrailHdrPres_of_bt_prop {h h1 h2 : FullHdr}
    (h1eq : ∃ ta ba hl unass qsi qss te prop cl,
      h1 = Spec.Backtrack.backtrackHdrSet h ta ba hl unass qsi qss te prop cl)
    (h2p : PropSearchHdrPres h1 h2) (inc : BitVec 64) :
    FlushTrailHdrPres h (h2.set_inconsistent inc) := by
  rcases h1eq with ⟨ta, ba, hl, unass, qsi, qss, te, prop, cl, rfl⟩
  have h2eq := h2p.exact_eq
  refine ⟨?_⟩
  rw [h2eq]
  cases h; rfl

public theorem propSearchHdrPres_set_trail_end (h : FullHdr) (te : BitVec 64) :
    PropSearchHdrPres h (h.set_trail_end te) := by
  refine ⟨?_⟩; cases h; rfl

public theorem propSearchHdrPres_set_confl_bin (h : FullHdr) (l0 l1 : BitVec 64) :
    PropSearchHdrPres h (((h.set_confl_type 1#64).set_confl_lit0 l0).set_confl_lit1 l1) := by
  refine ⟨?_⟩; cases h; rfl

public theorem propSearchHdrPres_set_confl_large (h : FullHdr) (r l0 l1 : BitVec 64) :
    PropSearchHdrPres h
      ((((h.set_confl_type 2#64).set_confl_ref r).set_confl_lit0 l0).set_confl_lit1 l1) := by
  refine ⟨?_⟩; cases h; rfl

public theorem propSearchHdrPres_set_confl_large_mem (h : FullHdr) (r : BitVec 64) :
    PropSearchHdrPres h ((h.set_confl_type 2#64).set_confl_ref r) := by
  refine ⟨?_⟩; cases h; rfl

public theorem propSearchHdrPres_set_wlen_wusable (h : FullHdr) (wl wu : BitVec 64) :
    PropSearchHdrPres h ((h.set_wlen wl).set_wusable wu) := by
  refine ⟨?_⟩; cases h; rfl

public theorem propSearchHdrPres_set_unfl_unass (h : FullHdr) (uf ua : BitVec 64) :
    PropSearchHdrPres h ((h.set_unflushed uf).set_unassigned ua) := by
  refine ⟨?_⟩; cases h; rfl

public theorem propSearchHdrPres_to_propSearchHdr {h h' : FullHdr} (hp : PropSearchHdrPres h h')
    (unass unfl wlen wu fuel ctype cref c0 c1 oom te prop st qsi qss qf ql hl : BitVec 64) :
    PropSearchHdrPres h
      (propSearchHdr h' unass unfl wlen wu fuel ctype cref c0 c1 oom te prop st qsi qss qf ql
        hl) :=
  hp.trans ⟨rfl⟩

public theorem propSearchHdrPres_of_common {s a b : FullHdr}
    (ha : PropSearchHdrPres s a) (hb : PropSearchHdrPres s b) : PropSearchHdrPres a b := by
  have hae := ha.exact_eq; have hbe := hb.exact_eq
  refine ⟨?_⟩; rw [hbe, hae]; cases s; rfl

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
