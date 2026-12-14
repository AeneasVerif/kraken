/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base

/-!
# Canonical Upward-Only Specification Module for `Reduce` (`Spec.Reduce`)

Coalesced specification module defining `Reduce` contracts and `specs` matching
`Src.Reduce.fns` 1-to-1 (`0` `Src.*` / `Proof.*` imports, `1` protected-caller `xfree`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Reduce

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open Std.Internal.Sat
open LeanQbe.T.Examples.Kissat.Ref

/-- Small-footprint read-only specification of `kissat_reducible_less(ar, a, b)`. -/
@[expose] def reducibleLessSpec : Spec [i64, i32, i32] [.bool] :=
  fun (arp, a, b, ()) m Q _ =>
    ∃ (ar : List (BitVec 32)) (R : Mem 64 → Prop),
      a.toNat + 2 < ar.length ∧ b.toNat + 2 < ar.length ∧
      (array (t := i32) arp ar ⋆ R) m ∧
      Q (reducibleLess ar a b, ()) m

/-- Small-footprint specification of `kissat_reducible_sift(ar, rr, start, n)`: sifts `rr[0 ..< n)`
in place while keeping `ar` and `rr[n ..)` untouched. -/
@[expose] def reducibleSiftSpec : Spec [i64, i64, i64, i64] [] :=
  fun (arp, rrp, start, n, ()) m Q _ =>
    ∃ (ar rr : List (BitVec 32)) (R : Mem 64 → Prop),
      start.toNat ≤ n.toNat ∧ n.toNat ≤ rr.length ∧ n.toNat < 2 ^ 62 ∧
      RedRefsBounded ar rr n.toNat ∧
      (array (t := i32) arp ar ⋆ array (t := i32) rrp rr ⋆ R) m ∧
      ∀ rr' m',
        rr'.length = rr.length →
        (∀ k, n.toNat ≤ k → rr'[k]? = rr[k]?) →
        RedRefsSubset rr rr' n.toNat →
        (array (t := i32) arp ar ⋆ array (t := i32) rrp rr' ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_sort_reducibles(h, n)`: sorts `red_refs[0 ..< n)`
using `scratch_buf`, leaving `FullHdr` and `arena` unchanged. -/
@[expose] def sortReduciblesSpec : Spec [i64, i64] [] :=
  fun (hp, n, ()) m Q _ =>
    ∃ (h : FullHdr) (ar rr sb : List (BitVec 32)) (R : Mem 64 → Prop),
      SortRedsOk h ar rr sb n ∧
      (SortRedsMem hp h ar rr sb ⋆ R) m ∧
      ∀ rr' sb' m',
        rr'.length = rr.length →
        sb'.length = sb.length →
        RedRefsSubset rr rr' n.toNat →
        (SortRedsMem hp h ar rr' sb' ⋆ R) m' →
        Q () m'

/-- Small-footprint (`ArrSet`-framed) specification of `kissat_reduce(h, force)`: clause-database
reduction over the `29`-array footprint `reduceArrays` with optional root-level compaction when
`force = false` and witnessed `ReduceForcePost` when `force = true`. -/
@[expose] def reduceSpec : Spec [i64, .bool] [i64] :=
  fun (hp, force, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      ReduceInvW F0 F_cur hp h ext vs ∧
      (force = false → h.delayed_cap.toNat < dimacsBound) ∧
      ((if force then Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h reduceArrays vs
        else ReduceMem hp h ext vs) ⋆ R) m ∧
      ∀ r h' ext' vs' m',
        ReduceCfgCompat h h' →
        ReduceInv F0 hp h' ext' vs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        h'.cur_vars.toNat ≤ h.cur_vars.toNat →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.tmp_len = h.tmp_len →
        h'.min_clr_len = h.min_clr_len →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → h'.cur_level.toNat ≤ h.cur_level.toNat) →
        (force = true → ReduceForcePost F0 F_cur hp h h' ext' vs vs' r) →
        ((vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
          (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1) →
        ((if force then Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' reduceArrays vs'
          else ReduceMem hp h' ext' vs') ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint (`ArrSet`-framed) specification of `kissat_reduce_purge(h)`: forced
non-compacting clause purge over the `21`-array footprint `reducePurgeArrays`, preserving
`FullHdr.CfgEq` and `F_cur`. -/
@[expose] def reducePurgeSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      ReducePurgeInvW F0 F_cur hp h ext vs ∧
      (ReducePurgeMem hp h ext vs ⋆ R) m ∧
      ∀ r h' ext' vs' m',
        ReducePurgePost F0 F_cur hp h h' ext' vs vs' r →
        (ReducePurgeMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Canonical `5`-row `SpecEntry` table matching `Src.Reduce.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_reducible_less", [i64, i32, i32], [.bool], reducibleLessSpec, true⟩
  , ⟨"kissat_reducible_sift", [i64, i64, i64, i64], [], reducibleSiftSpec, true⟩
  , ⟨"kissat_sort_reducibles", [i64, i64], [], sortReduciblesSpec, true⟩
  , ⟨"kissat_reduce", [i64, .bool], [i64], reduceSpec, true⟩
  , ⟨"kissat_reduce_purge", [i64], [i64], reducePurgeSpec, true⟩ ]

theorem reduceSpec_xfree : Spec.XFree reduceSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Reduce
