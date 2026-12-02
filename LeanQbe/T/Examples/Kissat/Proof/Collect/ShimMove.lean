/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Proof.Spec.MemBridges
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts1
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_pass2
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_buffered
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_clauses_to_end
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic

/-!
# Legacy Move-Redundant Specs & Refinement Shims (`Proof.Collect.ShimMove`)

Defines the legacy `Proof.Collect.Spec.*` move-redundant predicates/contracts (`MoveRangeChain`,
`RefInChain`, `MoveRedRsnUnique`, `FullMemArenaOut`, `MoveLiveRsn`, `MovePass2Inv`,
`fullMoveRedPass2Spec`, `fullMoveRedEndBufSpec`, `fullMoveRedEndSpec`) so `HelpersMoveEnd`,
`WpSweep`, and `Proof.Collect.Spec` re-exports preserve their exact signatures, and proves the
three `SpecEntryLe` refinement adapters (`movePass2Spec_legacy_le`, `moveBufSpec_legacy_le`,
`moveEndSpec_legacy_le`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Collect.Spec

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open Kraken.Bedrock2.Test

/-- Inductive specification of a contiguous valid non-garb/non-shrk clause range `[lo, hi)`
inside `arena`, together with the total word length `redWords` of redundant clauses. -/
inductive MoveRangeChain (ar : List (BitVec 32)) : Nat → Nat → Nat → Prop where
  | empty {p} : MoveRangeChain ar p p 0
  | step {p hi rw} :
      p + 3 ≤ hi → (ar[p]?.getD 0#32 &&& 0x00880000#32) = 0#32 →
      3 ≤ (ar[p + 2]?.getD 0#32).toNat →
      p + 3 + (ar[p + 2]?.getD 0#32).toNat ≤ hi →
      MoveRangeChain ar (p + 3 + (ar[p + 2]?.getD 0#32).toNat) hi rw →
      MoveRangeChain ar p hi
        ((if (ar[p]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 then
          3 + (ar[p + 2]?.getD 0#32).toNat else 0) + rw)

/-- Clause starts visited along a `MoveRangeChain`. -/
inductive RefInChain (ar : List (BitVec 32)) : Nat → Nat → Nat → Prop where
  | head {p hi} :
      p + 3 ≤ hi → (ar[p]?.getD 0#32 &&& 0x00880000#32) = 0#32 →
      3 ≤ (ar[p + 2]?.getD 0#32).toNat →
      p + 3 + (ar[p + 2]?.getD 0#32).toNat ≤ hi →
      RefInChain ar p hi p
  | tail {p hi r} :
      p + 3 ≤ hi → (ar[p]?.getD 0#32 &&& 0x00880000#32) = 0#32 →
      3 ≤ (ar[p + 2]?.getD 0#32).toNat →
      p + 3 + (ar[p + 2]?.getD 0#32).toNat ≤ hi →
      RefInChain ar (p + 3 + (ar[p + 2]?.getD 0#32).toNat) hi r →
      RefInChain ar p hi r

theorem MoveRangeChain.le {ar : List (BitVec 32)} {lo hi rw : Nat}
    (h : MoveRangeChain ar lo hi rw) : lo ≤ hi ∧ rw ≤ hi - lo := by
  induction h with
  | empty => exact ⟨Nat.le_refl _, Nat.zero_le _⟩
  | @step p hi rw _ _ _ _ _ ih => split <;> omega

theorem MoveRangeChain.congr {ar1 ar2 : List (BitVec 32)} {lo hi rw : Nat}
    (h : MoveRangeChain ar1 lo hi rw) (heq : ∀ i, lo ≤ i → i < hi → ar2[i]? = ar1[i]?) :
    MoveRangeChain ar2 lo hi rw := by
  induction h with
  | empty => exact .empty
  | @step p hi rw h3 hfl hsz hfit _ ih =>
    have h0 : ar2[p]? = ar1[p]? := heq p (Nat.le_refl _) (by omega)
    have h2 : ar2[p + 2]? = ar1[p + 2]? := heq (p + 2) (by omega) (by omega)
    have hstp := MoveRangeChain.step h3 (by rw [h0]; exact hfl) (by rw [h2]; exact hsz)
      (by rw [h2]; exact hfit) (by rw [h2]; exact ih fun i hi1 hi2 => heq i (by omega) hi2)
    simpa [h0, h2] using hstp

theorem RefInChain.bounds {ar : List (BitVec 32)} {lo hi r : Nat}
    (h : RefInChain ar lo hi r) : lo ≤ r ∧ r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ hi := by
  induction h with
  | head _ _ _ hfit => exact ⟨Nat.le_refl _, hfit⟩
  | tail _ _ _ _ _ ih => exact ⟨by omega, ih.2⟩

theorem RefInChain.congr {ar1 ar2 : List (BitVec 32)} {lo hi r : Nat}
    (h : RefInChain ar1 lo hi r) (heq : ∀ i, lo ≤ i → i < hi → ar2[i]? = ar1[i]?) :
    RefInChain ar2 lo hi r := by
  induction h with
  | @head p hi h3 hfl hsz hfit =>
    have h0 : ar2[p]? = ar1[p]? := heq p (Nat.le_refl _) (by omega)
    have h2 : ar2[p + 2]? = ar1[p + 2]? := heq (p + 2) (by omega) (by omega)
    exact .head h3 (by rw [h0]; exact hfl) (by rw [h2]; exact hsz) (by rw [h2]; exact hfit)
  | @tail p hi r h3 hfl hsz hfit _ ih =>
    have h0 : ar2[p]? = ar1[p]? := heq p (Nat.le_refl _) (by omega)
    have h2 : ar2[p + 2]? = ar1[p + 2]? := heq (p + 2) (by omega) (by omega)
    refine .tail h3 (by rw [h0]; exact hfl) (by rw [h2]; exact hsz) (by rw [h2]; exact hfit) ?_
    have ih' := ih fun i hi1 hi2 => heq i (by omega) hi2
    simpa [h2] using ih'

/-- Uniqueness of variables assigned with a reason inside `ar[lo ..< hi)`. -/
@[expose] def MoveRedRsnUnique (_ar : List (BitVec 32)) (vals : List (BitVec 8))
    (rsns : List (BitVec 32)) (cv lo hi : Nat) : Prop :=
  ∀ r, lo ≤ r → r < hi → ∀ v1 v2 : Nat, v1 < cv → v2 < cv →
    (vals[2 * v1]?.getD 0#8 = 1#8 ∨ vals[2 * v1 + 1]?.getD 0#8 = 1#8) →
    (vals[2 * v2]?.getD 0#8 = 1#8 ∨ vals[2 * v2 + 1]?.getD 0#8 = 1#8) →
    (rsns[v1]?.getD 0xFFFFFFFF#32).toNat = r →
    (rsns[v2]?.getD 0xFFFFFFFF#32).toNat = r → v1 = v2

theorem MoveRedRsnUnique.intro {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {rsns : List (BitVec 32)} {cv lo hi : Nat}
    (h : ∀ r, lo ≤ r → r < hi → ∀ v1 v2 : Nat, v1 < cv → v2 < cv →
      (vals[2 * v1]?.getD 0#8 = 1#8 ∨ vals[2 * v1 + 1]?.getD 0#8 = 1#8) →
      (vals[2 * v2]?.getD 0#8 = 1#8 ∨ vals[2 * v2 + 1]?.getD 0#8 = 1#8) →
      (rsns[v1]?.getD 0xFFFFFFFF#32).toNat = r →
      (rsns[v2]?.getD 0xFFFFFFFF#32).toNat = r → v1 = v2) :
    MoveRedRsnUnique ar vals rsns cv lo hi := h

theorem MoveRedRsnUnique.cast_ar {ar1 ar2 : List (BitVec 32)} {vals : List (BitVec 8)}
    {rsns : List (BitVec 32)} {cv lo hi : Nat}
    (h : MoveRedRsnUnique ar1 vals rsns cv lo hi) :
    MoveRedRsnUnique ar2 vals rsns cv lo hi := h

/-- `FullMem` without `c.pArena` and `c.pScratchBuf`, allowing either `scratch_buf` or
`arena.drop` to serve as the temporary buffer `buf` in `kissat_move_redundant_buffered`. -/
@[expose] def FullMemArenaOut (c : FullCfg) (s : FullState) : Mem 64 → Prop :=
  dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.core.d_cur s.core.d_val ⋆
  array64 (c.hdr + 32) (hdrTailWords c s) ⋆ FullCoreByteArrs c s.core ⋆ FullCoreU32A c s.core ⋆
  FullCoreU32B c s.core ⋆ array (t := i32) c.pWstk s.core.wstk ⋆
  FullScrByteArrs c s.scratch ⋆ FullScrU32A c s.scratch ⋆ FullScrWksArrs c s.scratch ⋆
  FullScrMetaArrs c s.scratch ⋆ array (t := i32) c.pDelayed s.scratch.delayed ⋆
  array (t := i32) c.pRedRefs s.scratch.red_refs ⋆
  array (t := i32) c.pExtendStk s.scratch.extend_stk ⋆ c.pad

/-- Predicate characterizing an active arena reason `r0` for `v` inside `ar[fr ..< dst)`. -/
@[expose] def MoveLiveRsn (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (rsns : List (BitVec 32)) (fr dst v : Nat) : Prop :=
  let r0 := rsns[v]?.getD 0xFFFFFFFF#32
  fr ≤ r0.toNat ∧ r0.toNat < dst ∧ RefInChain ar fr dst r0.toNat ∧
  (ar[r0.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
  ∃ j < (ar[r0.toNat + 2]?.getD 0#32).toNat,
    let lit := (ar[r0.toNat + 3 + j]?.getD 0#32).toNat
    lit / 2 = v ∧ vals[lit]?.getD 0#8 = 1#8

open Classical in
/-- Loop invariant for pass 2 of moving redundant clauses (`kissat_move_redundant_pass2`). -/
@[expose] def MovePass2Inv (c : FullCfg) (s : FullState) (arOrig ar1 buf rsns1 : List (BitVec 32))
    (first_red dst bufPtr : BitVec 64) (mid rlen : Nat) (R : Mem 64 → Prop) :
    Tup Val [i64] → Mem 64 → Prop
  | (rpos, ()), m2 =>
    rpos.toNat ≤ rlen ∧ mid + rlen = dst.toNat ∧
    ∃ (ar rsns : List (BitVec 32)),
      ar.length = dst.toNat ∧ rsns.length = c.max_vars ∧
      (∀ i < mid, ar[i]? = ar1[i]?) ∧
      MoveRangeChain ar mid (mid + rpos.toNat) rpos.toNat ∧
      (rpos.toNat < rlen → RefInChain buf 0 rlen rpos.toNat) ∧
      (∀ r, RefInChain ar mid (mid + rpos.toNat) r →
        let sz := (ar[r + 2]?.getD 0#32).toNat
        (ar[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧ ar[r + 1]? = some 2#32 ∧
        ∃ rp, RefInChain buf 0 rlen rp ∧ r = mid + rp ∧
          (buf[rp + 2]?.getD 0#32).toNat = sz ∧
          ∀ j < sz, ar[r + 3 + j]? = buf[rp + 3 + j]?) ∧
      (∀ v < s.core.cur_vars,
        let r0 := s.core.rsns[v]?.getD 0xFFFFFFFF#32
        if MoveLiveRsn arOrig s.core.vals s.core.rsns first_red.toNat dst.toNat v ∧
            (arOrig[r0.toNat]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 then
          ∃ rp, RefInChain buf 0 rlen rp ∧
            (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
            buf[rp + 1]?.getD 0#32 = BitVec.ofNat 32 v ∧
            (∀ rp2, RefInChain buf 0 rlen rp2 →
              (buf[rp2]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
              buf[rp2 + 1]?.getD 0#32 = BitVec.ofNat 32 v → rp2 = rp) ∧
            if rp < rpos.toNat then
              let r' := (rsns[v]?.getD 0xFFFFFFFF#32).toNat
              r' = mid + rp ∧ r' < dst.toNat ∧ r' < 0x80000000 ∧
              RefInChain ar mid (mid + rpos.toNat) r' ∧
              (ar[r' + 2]?.getD 0#32).toNat = (buf[rp + 2]?.getD 0#32).toNat ∧
              ∀ j < (buf[rp + 2]?.getD 0#32).toNat, ar[r' + 3 + j]? = buf[rp + 3 + j]?
            else rsns[v]?.getD 0xFFFFFFFF#32 = r0
        else rsns[v]?.getD 0xFFFFFFFF#32 = rsns1[v]?.getD 0xFFFFFFFF#32) ∧
      (array (t := i32) c.pArena ar ⋆ array (t := i32) bufPtr buf ⋆
        FullMemArenaOut c { s with core := { s.core with rsns := rsns } } ⋆ R) m2

open Classical in
/-- Spec of `kissat_move_redundant_pass2`: copies redundant clauses from `buf[0 ..< rlen)` back into
`ar[mid ..< dst)`, updates `rsns` and `h->first_reducible`. -/
@[expose] def fullMoveRedPass2Spec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (h, mid, rlen, dst, bufPtr, ()) m Q _ =>
    ∃ (c : FullCfg) (s : FullState) (arOrig ar1 buf rsns1 : List (BitVec 32))
      (first_red : BitVec 64) (R : Mem 64 → Prop),
      h = c.hdr ∧ s.LengthsOk c ∧
      first_red.toNat ≤ mid.toNat ∧ dst.toNat ≤ c.arena_cap ∧
      rlen.toNat ≤ buf.length ∧ buf.length < 2 * dimacsBound ∧
      MoveRangeChain buf 0 rlen.toNat rlen.toNat ∧
      (∀ rp, RefInChain buf 0 rlen.toNat rp →
        let sz := (buf[rp + 2]?.getD 0#32).toNat
        (buf[rp]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 ∧
        ∃ src_c, RefInChain arOrig first_red.toNat dst.toNat src_c ∧
          (arOrig[src_c]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 ∧
          (arOrig[src_c + 2]?.getD 0#32).toNat = sz ∧
          (∀ j < sz, buf[rp + 3 + j]? = arOrig[src_c + 3 + j]?) ∧
          ((buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
            (buf[rp + 1]?.getD 0#32).toNat < s.core.cur_vars ∧
            s.core.rsns[(buf[rp + 1]?.getD 0#32).toNat]?.getD 0xFFFFFFFF#32 =
              BitVec.ofNat 32 src_c ∧
            MoveLiveRsn arOrig s.core.vals s.core.rsns first_red.toNat dst.toNat
              (buf[rp + 1]?.getD 0#32).toNat)) ∧
      MovePass2Inv c s arOrig ar1 buf rsns1 first_red dst bufPtr mid.toNat rlen.toNat R
        (0#64, ()) m ∧
      ∀ (arOut rsnsOut : List (BitVec 32)) (fred' : BitVec 64) m',
        arOut.length = dst.toNat → rsnsOut.length = c.max_vars →
        (∀ i < mid.toNat, arOut[i]? = ar1[i]?) →
        MoveRangeChain arOut mid.toNat (mid.toNat + rlen.toNat) rlen.toNat →
        (∀ r, RefInChain arOut mid.toNat (mid.toNat + rlen.toNat) r →
          let sz := (arOut[r + 2]?.getD 0#32).toNat
          (arOut[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧ arOut[r + 1]? = some 2#32 ∧
          ∃ rp, RefInChain buf 0 rlen.toNat rp ∧ r = mid.toNat + rp ∧
            (buf[rp + 2]?.getD 0#32).toNat = sz ∧
            ∀ j < sz, arOut[r + 3 + j]? = buf[rp + 3 + j]?) →
        (∀ v < s.core.cur_vars,
          let r0 := s.core.rsns[v]?.getD 0xFFFFFFFF#32
          if MoveLiveRsn arOrig s.core.vals s.core.rsns first_red.toNat dst.toNat v ∧
              (arOrig[r0.toNat]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 then
            ∃ rp, RefInChain buf 0 rlen.toNat rp ∧
              (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
              buf[rp + 1]?.getD 0#32 = BitVec.ofNat 32 v ∧
              (∀ rp2, RefInChain buf 0 rlen.toNat rp2 →
                (buf[rp2]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
                buf[rp2 + 1]?.getD 0#32 = BitVec.ofNat 32 v → rp2 = rp) ∧
              let r' := (rsnsOut[v]?.getD 0xFFFFFFFF#32).toNat
              r' = mid.toNat + rp ∧ r' < dst.toNat ∧ r' < 0x80000000 ∧
              RefInChain arOut mid.toNat (mid.toNat + rlen.toNat) r' ∧
              (arOut[r' + 2]?.getD 0#32).toNat = (buf[rp + 2]?.getD 0#32).toNat ∧
              ∀ j < (buf[rp + 2]?.getD 0#32).toNat, arOut[r' + 3 + j]? = buf[rp + 3 + j]?
          else rsnsOut[v]?.getD 0xFFFFFFFF#32 = rsns1[v]?.getD 0xFFFFFFFF#32) →
        fred' = (if mid.toNat < dst.toNat then mid else 0xFFFFFFFF#64) →
        (array (t := i32) c.pArena arOut ⋆ array (t := i32) bufPtr buf ⋆
          FullMemArenaOut c { s with core := { s.core with rsns := rsnsOut,
                                                           first_reducible := fred' } } ⋆ R) m' →
        Q () m'

open Classical in
/-- Spec of `kissat_move_redundant_buffered`: partitions `arOrig[first_red ..< dst)` into
irredundant clauses at `[first_red, mid)` and redundant clauses at `[mid, dst)`, clears `PH_RSN`,
remaps `rsns` without collision, and updates `h->first_reducible`. -/
@[expose] def fullMoveRedEndBufSpec : Spec [i64, i64, i64, i64] [] :=
  fun (h, first_red, dst, bufPtr, ()) m Q _ =>
    ∃ (c : FullCfg) (s : FullState) (arPre buf : List (BitVec 32)) (redWords : Nat)
      (R : Mem 64 → Prop),
      h = c.hdr ∧ s.LengthsOk c ∧
      first_red.toNat ≤ dst.toNat ∧ dst.toNat ≤ c.arena_cap ∧
      arPre.length = dst.toNat ∧ redWords ≤ buf.length ∧ buf.length < 2 * dimacsBound ∧
      MoveRangeChain arPre first_red.toNat dst.toNat redWords ∧
      (∀ l < 2 * s.core.cur_vars, s.core.vals[l]?.getD 0#8 = 0#8 ∨
        s.core.vals[l]?.getD 0#8 = 1#8 ∨ s.core.vals[l]?.getD 0#8 = 0xFF#8) ∧
      MoveRedRsnUnique arPre s.core.vals s.core.rsns s.core.cur_vars first_red.toNat dst.toNat ∧
      (array (t := i32) c.pArena arPre ⋆ array (t := i32) bufPtr buf ⋆
        FullMemArenaOut c s ⋆ R) m ∧
      ∀ (arOut bufOut rsns' : List (BitVec 32)) (fred' : BitVec 64) (mid : Nat) (m' : Mem 64),
        let s' : FullState := { s with core := { s.core with rsns := rsns',
                                                             first_reducible := fred' } }
        arOut.length = dst.toNat → bufOut.length = buf.length → rsns'.length = c.max_vars →
        first_red.toNat ≤ mid → mid ≤ dst.toNat →
        (∀ i < first_red.toNat, arOut[i]? = arPre[i]?) →
        MoveRangeChain arOut first_red.toNat mid 0 →
        MoveRangeChain arOut mid dst.toNat (dst.toNat - mid) →
        (∀ r, RefInChain arOut first_red.toNat mid r ∨ RefInChain arOut mid dst.toNat r →
          let sz := (arOut[r + 2]?.getD 0#32).toNat
          (arOut[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧
          (mid ≤ r → arOut[r + 1]? = some 2#32) ∧
          ∃ src, RefInChain arPre first_red.toNat dst.toNat src ∧
            (arPre[src + 2]?.getD 0#32).toNat = sz ∧
            (∀ j < sz, arOut[r + 3 + j]? = arPre[src + 3 + j]?)) →
        (∀ v < s.core.cur_vars,
          let r0 := s.core.rsns[v]?.getD 0xFFFFFFFF#32
          if first_red.toNat ≤ r0.toNat ∧ r0.toNat < dst.toNat ∧
              RefInChain arPre first_red.toNat dst.toNat r0.toNat ∧
              (arPre[r0.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
              ∃ j < (arPre[r0.toNat + 2]?.getD 0#32).toNat,
                let lit := (arPre[r0.toNat + 3 + j]?.getD 0#32).toNat
                lit / 2 = v ∧ s.core.vals[lit]?.getD 0#8 = 1#8
          then
            let r' := (rsns'[v]?.getD 0xFFFFFFFF#32).toNat
            first_red.toNat ≤ r' ∧ r' < dst.toNat ∧ r' < 0x80000000 ∧
            (RefInChain arOut first_red.toNat mid r' ∨ RefInChain arOut mid dst.toNat r') ∧
            (arOut[r' + 2]?.getD 0#32).toNat = (arPre[r0.toNat + 2]?.getD 0#32).toNat ∧
            ∀ j < (arPre[r0.toNat + 2]?.getD 0#32).toNat,
              arOut[r' + 3 + j]? = arPre[r0.toNat + 3 + j]?
          else rsns'[v]?.getD 0xFFFFFFFF#32 = r0) →
        fred' = (if mid < dst.toNat then BitVec.ofNat 64 mid else 0xFFFFFFFF#64) →
        (array (t := i32) c.pArena arOut ⋆ array (t := i32) bufPtr bufOut ⋆
          FullMemArenaOut c s' ⋆ R) m' →
        Q () m'

open Classical in
/-- Spec of `kissat_move_redundant_clauses_to_end`: chooses scratch or in-place buffer (or clears
`PH_RSN` in fallback) and preserves reason soundness across `[first_red, dst)`. -/
@[expose] def fullMoveRedEndSpec : Spec [i64, i64, i64] [] :=
  fun (h, first_red, dst, ()) m Q _ =>
    ∃ (c : FullCfg) (s : FullState) (rw0 : Nat) (R : Mem 64 → Prop),
      h = c.hdr ∧ s.LengthsOk c ∧
      first_red.toNat < dst.toNat ∧ dst.toNat ≤ c.arena_cap ∧
      0 < rw0 ∧ MoveRangeChain s.core.arena first_red.toNat dst.toNat rw0 ∧
      (∀ l < 2 * s.core.cur_vars, s.core.vals[l]?.getD 0#8 = 0#8 ∨
        s.core.vals[l]?.getD 0#8 = 1#8 ∨ s.core.vals[l]?.getD 0#8 = 0xFF#8) ∧
      MoveRedRsnUnique s.core.arena s.core.vals s.core.rsns s.core.cur_vars
        first_red.toNat dst.toNat ∧
      (FullMem c s ⋆ R) m ∧
      ∀ (ar' rsns' : List (BitVec 32)) (fred' : BitVec 64) (sc' : FullScratch)
          (rwOut : Nat) (m' : Mem 64),
        let s' : FullState :=
          { s with
            core := { s.core with arena := ar', rsns := rsns', first_reducible := fred' }
            scratch := sc' }
        ar'.length = c.arena_cap → rsns'.length = c.max_vars → sc'.LengthsOk c →
        sc'.extend_len = s.scratch.extend_len →
        sc'.work_stk1 = s.scratch.work_stk1 → sc'.work_stk2 = s.scratch.work_stk2 →
        (∀ i < first_red.toNat, ar'[i]? = s.core.arena[i]?) →
        MoveRangeChain ar' first_red.toNat dst.toNat rwOut →
        (∀ r, RefInChain ar' first_red.toNat dst.toNat r →
          (ar'[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧
          ∃ src, RefInChain s.core.arena first_red.toNat dst.toNat src ∧
            (ar'[r + 1]? = some 2#32 ∨ ar'[r + 1]? = s.core.arena[src + 1]?) ∧
            (ar'[r + 2]?.getD 0#32).toNat = (s.core.arena[src + 2]?.getD 0#32).toNat ∧
            ∀ j < (s.core.arena[src + 2]?.getD 0#32).toNat,
              ar'[r + 3 + j]? = s.core.arena[src + 3 + j]?) →
        (∀ v < s.core.cur_vars,
          let r0 := s.core.rsns[v]?.getD 0xFFFFFFFF#32
          if first_red.toNat ≤ r0.toNat ∧ r0.toNat < dst.toNat ∧
              RefInChain s.core.arena first_red.toNat dst.toNat r0.toNat ∧
              (s.core.arena[r0.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
              ∃ j < (s.core.arena[r0.toNat + 2]?.getD 0#32).toNat,
                let lit := (s.core.arena[r0.toNat + 3 + j]?.getD 0#32).toNat
                lit / 2 = v ∧ s.core.vals[lit]?.getD 0#8 = 1#8
          then
            let r' := (rsns'[v]?.getD 0xFFFFFFFF#32).toNat
            first_red.toNat ≤ r' ∧ r' < dst.toNat ∧ r' < 0x80000000 ∧
            RefInChain ar' first_red.toNat dst.toNat r' ∧
            (ar'[r' + 2]?.getD 0#32).toNat = (s.core.arena[r0.toNat + 2]?.getD 0#32).toNat ∧
            ∀ j < (s.core.arena[r0.toNat + 2]?.getD 0#32).toNat,
              ar'[r' + 3 + j]? = s.core.arena[r0.toNat + 3 + j]?
          else rsns'[v]?.getD 0xFFFFFFFF#32 = r0) →
        (FullMem c s' ⋆ R) m' → Q () m'

theorem fullMoveRedPass2Spec_xfree : Spec.XFree fullMoveRedPass2Spec := by xfree
theorem fullMoveRedEndBufSpec_xfree : Spec.XFree fullMoveRedEndBufSpec := by xfree
theorem fullMoveRedEndSpec_xfree : Spec.XFree fullMoveRedEndSpec := by xfree

end LeanQbe.T.Examples.Kissat.Proof.Collect.Spec

namespace LeanQbe.T.Examples.Kissat.Proof.Collect

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open Kraken.Bedrock2.Test

private theorem refInChain_to_spec {ar : List (BitVec 32)} {lo hi r : Nat}
    (h : Spec.RefInChain ar lo hi r) : Spec.Collect.RefInChain ar lo hi r := by
  induction h with
  | head h1 h2 h3 h4 => exact .head h1 h2 h3 h4
  | tail h1 h2 h3 h4 _ ih => exact .tail h1 h2 h3 h4 ih

private theorem refInChain_of_spec {ar : List (BitVec 32)} {lo hi r : Nat}
    (h : Spec.Collect.RefInChain ar lo hi r) : Spec.RefInChain ar lo hi r := by
  induction h with
  | head h1 h2 h3 h4 => exact .head h1 h2 h3 h4
  | tail h1 h2 h3 h4 _ ih => exact .tail h1 h2 h3 h4 ih

private theorem moveRangeChain_to_spec {ar : List (BitVec 32)} {lo hi rw : Nat}
    (h : Spec.MoveRangeChain ar lo hi rw) : Spec.Collect.MoveRangeChain ar lo hi rw := by
  induction h with
  | empty => exact .empty
  | step h1 h2 h3 h4 _ ih => exact .step h1 h2 h3 h4 ih

private theorem moveRangeChain_of_spec {ar : List (BitVec 32)} {lo hi rw : Nat}
    (h : Spec.Collect.MoveRangeChain ar lo hi rw) : Spec.MoveRangeChain ar lo hi rw := by
  induction h with
  | empty => exact .empty
  | step h1 h2 h3 h4 _ ih => exact .step h1 h2 h3 h4 ih

private theorem moveRedRsnUnique_to_spec {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {rsns : List (BitVec 32)} {cv lo hi : Nat}
    (h : Spec.MoveRedRsnUnique ar vals rsns cv lo hi) :
    Spec.Collect.MoveRedRsnUnique ar vals rsns cv lo hi :=
  fun r hr1 hr2 v1 v2 hv1 hv2 h1 h2 => h r hr1 hr2 v1 v2 hv1 hv2 h1 h2

private theorem moveLiveRsn_iff {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {rsns : List (BitVec 32)} {fr dst v : Nat} :
    Spec.Collect.MoveLiveRsn ar vals rsns fr dst v ↔
      (fr ≤ (rsns[v]?.getD 0xFFFFFFFF#32).toNat ∧
        (rsns[v]?.getD 0xFFFFFFFF#32).toNat < dst ∧
        Spec.RefInChain ar fr dst (rsns[v]?.getD 0xFFFFFFFF#32).toNat ∧
        (ar[(rsns[v]?.getD 0xFFFFFFFF#32).toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
        ∃ j < (ar[(rsns[v]?.getD 0xFFFFFFFF#32).toNat + 2]?.getD 0#32).toNat,
          let lit := (ar[(rsns[v]?.getD 0xFFFFFFFF#32).toNat + 3 + j]?.getD 0#32).toNat
          lit / 2 = v ∧ vals[lit]?.getD 0#8 = 1#8) :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, refInChain_of_spec h3, h4, h5⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, refInChain_to_spec h3, h4, h5⟩⟩

private noncomputable def fullRestRsns (c : FullCfg) (s : FullCoreState) (sc : FullScratch) :
    Mem 64 → Prop :=
  FullCoreByteArrs c s ⋆ array (t := i32) c.pFlags s.flags ⋆
    array (t := i32) c.pLevel s.lvl ⋆ array (t := i32) c.pTrail s.trl ⋆
    array (t := i32) c.pTrailPos s.trail_pos ⋆ array (t := i32) c.pTmp s.tmp ⋆
    array (t := i32) c.pMinClr s.min_clr ⋆ FullCoreU32B c s ⋆
    array (t := i32) c.pWstk s.wstk ⋆ FullScrByteArrs c sc ⋆
    FullScrU32A c sc ⋆ FullScrWksArrs c sc ⋆ FullScrMetaArrs c sc ⋆
    array (t := i32) c.pDelayed sc.delayed ⋆
    array (t := i32) c.pRedRefs sc.red_refs ⋆
    array (t := i32) c.pExtendStk sc.extend_stk ⋆ c.pad

private noncomputable def fullRestRsnsVals (c : FullCfg) (s : FullCoreState)
    (sc : FullScratch) : Mem 64 → Prop :=
  array (t := i8) c.pLitMark s.lit_mark ⋆ array (t := i8) c.pMark s.mrk ⋆
    array (t := i32) c.pFlags s.flags ⋆ array (t := i32) c.pLevel s.lvl ⋆
    array (t := i32) c.pTrail s.trl ⋆ array (t := i32) c.pTrailPos s.trail_pos ⋆
    array (t := i32) c.pTmp s.tmp ⋆ array (t := i32) c.pMinClr s.min_clr ⋆
    FullCoreU32B c s ⋆ array (t := i32) c.pWstk s.wstk ⋆
    FullScrByteArrs c sc ⋆ FullScrU32A c sc ⋆ FullScrWksArrs c sc ⋆
    FullScrMetaArrs c sc ⋆ array (t := i32) c.pDelayed sc.delayed ⋆
    array (t := i32) c.pRedRefs sc.red_refs ⋆
    array (t := i32) c.pExtendStk sc.extend_stk ⋆ c.pad

private theorem fullMemArenaOut_eq_sep_rsns (c : FullCfg) (s : FullState) :
    Spec.FullMemArenaOut c s =
      (Eq ((toFullHdr c s).At c.hdr) ⋆
        array (t := i32) c.pReason s.core.rsns ⋆
        fullRestRsns c s.core s.scratch) := by
  unfold Spec.FullMemArenaOut FullCoreU32A fullRestRsns
  rw [← fullHdr_bytes_sep c s]
  ac_rfl

private theorem fullMemArenaOut_eq_sep_rsns_vals (c : FullCfg) (s : FullState) :
    Spec.FullMemArenaOut c s =
      (Eq ((toFullHdr c s).At c.hdr) ⋆
        array (t := i32) c.pReason s.core.rsns ⋆
        array (t := i8) c.pVals s.core.vals ⋆
        fullRestRsnsVals c s.core s.scratch) := by
  unfold Spec.FullMemArenaOut FullCoreU32A FullCoreByteArrs fullRestRsnsVals
  rw [← fullHdr_bytes_sep c s]
  ac_rfl

private theorem toFullHdr_set_first_reducible (c : FullCfg) (s : FullState) (fred' : BitVec 64) :
    (toFullHdr c s).set_first_reducible fred' =
      toFullHdr c { s with core := { s.core with first_reducible := fred' } } := by
  rfl

private theorem pass2_refInChain_shift {buf arOut : List (BitVec 32)} {mid lo hi rp rw : Nat}
    (hmv_ar : Spec.Collect.MoveRangeChain arOut (mid + lo) (mid + hi) rw)
    (hblk : ∀ r, Spec.Collect.RefInChain arOut (mid + lo) (mid + hi) r →
      ∃ rp', r = mid + rp' ∧
        (buf[rp' + 2]?.getD 0#32).toNat = (arOut[r + 2]?.getD 0#32).toNat)
    (hrp : Spec.Collect.RefInChain buf lo hi rp) :
    Spec.Collect.RefInChain arOut (mid + lo) (mid + hi) (mid + rp) := by
  induction hrp generalizing rw with
  | @head p hi h3 hfl hsz hfit =>
    exact Proofs.Collect.moveRangeChain_head_of_lt hmv_ar (by omega)
  | @tail p hi q h3 hfl hsz hfit _ ih =>
    have hlt : mid + p < mid + hi := by omega
    obtain ⟨rw_tl, hca, hsza, hfita, _, hmv_tl⟩ :=
      Proofs.Collect.moveRangeChain_uncons hmv_ar hlt
    obtain ⟨rp', hr_eq, hsz_eq⟩ := hblk (mid + p) (.head (by omega) hca hsza hfita)
    have hrp_eq : p = rp' := by omega
    subst rp'
    have hmv_tl' : Spec.Collect.MoveRangeChain arOut
        (mid + (p + 3 + (buf[p + 2]?.getD 0#32).toNat)) (mid + hi) rw_tl := by
      rw [hsz_eq, show mid + (p + 3 + (arOut[mid + p + 2]?.getD 0#32).toNat) =
        (mid + p) + 3 + (arOut[(mid + p) + 2]?.getD 0#32).toNat by omega]
      exact hmv_tl
    have hih := ih hmv_tl' fun r hr => by
      have hr' : Spec.Collect.RefInChain arOut
          ((mid + p) + 3 + (arOut[(mid + p) + 2]?.getD 0#32).toNat) (mid + hi) r := by
        rwa [hsz_eq, show mid + (p + 3 + (arOut[mid + p + 2]?.getD 0#32).toNat) =
          (mid + p) + 3 + (arOut[(mid + p) + 2]?.getD 0#32).toNat by omega] at hr
      exact hblk r (.tail (by omega) hca hsza hfita hr')
    refine .tail (by omega) hca hsza hfita ?_
    rwa [← hsz_eq, ← show mid + (p + 3 + (buf[p + 2]?.getD 0#32).toNat) =
      (mid + p) + 3 + (buf[p + 2]?.getD 0#32).toNat by omega]

/-- Legacy `fullMoveRedPass2Spec` refines the witness-free `Spec.Collect.movePass2Spec`. -/
theorem movePass2Spec_legacy_le :
    Spec.fullMoveRedPass2Spec.Le Spec.Collect.movePass2Spec := by
  rintro ⟨hp, mid, rlen, dst, bufPtr, ⟨⟩⟩ m Q X
    ⟨c, s, arOrig, ar1, buf, rsns1, first_red, R, rfl, hlen, _, hdst_cap, hrlen_buf, hbuf_bd,
      hmv_buf, hbuf_blk, hinv0, hQ⟩
  rcases hinv0 with ⟨_, hmid_rlen, arIn, rsnsIn, harIn_len, hrsnsIn_len, harIn_pre, _, _, _,
    hrsnsIn_map, hm_inv⟩
  let s1 : FullState := { s with core := { s.core with rsns := rsnsIn } }
  let h1 : FullHdr := toFullHdr c s1
  let R1 : Mem 64 → Prop := fullRestRsns c s.core s.scratch ⋆ R
  have hcap_lt : c.arena_cap < 2 * dimacsBound := c.harena
  have hmax_lt : c.max_vars < 2 * dimacsBound := c.hmaxv
  have hcv_lt : s.core.cur_vars < 2 ^ 64 := by
    have := hlen.core_ok.cur_vars_le; unfold dimacsBound at hmax_lt; omega
  have hcv_eq : h1.cur_vars.toNat = s.core.cur_vars := by
    change (BitVec.ofNat 64 s.core.cur_vars).toNat = s.core.cur_vars
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcv_lt]
  have hpre : Spec.Collect.MovePass2Pre h1 arIn buf rsnsIn mid.toNat rlen.toNat dst.toNat :=
    ⟨hmid_rlen, by unfold dimacsBound at hcap_lt ⊢; omega, harIn_len, hrlen_buf, hbuf_bd,
      by rw [hcv_eq, hrsnsIn_len]; exact hlen.core_ok.cur_vars_le,
      by rw [hrsnsIn_len]; exact hmax_lt, moveRangeChain_to_spec hmv_buf⟩
  have hm1 : (Eq (h1.At c.hdr) ⋆ array (t := i32) h1.arena arIn ⋆
      array (t := i32) h1.reason rsnsIn ⋆ array (t := i32) bufPtr buf ⋆ R1) m := by
    have heq := fullMemArenaOut_eq_sep_rsns c s1
    change (array (t := i32) c.pArena arIn ⋆ array (t := i32) bufPtr buf ⋆
      Spec.FullMemArenaOut c s1 ⋆ R) m at hm_inv
    rw [heq] at hm_inv
    have hrest : fullRestRsns c s1.core s1.scratch = fullRestRsns c s.core s.scratch := rfl
    have har : h1.arena = c.pArena := rfl
    have hrs : h1.reason = c.pReason := rfl
    rw [har, hrs]
    change (Eq ((toFullHdr c s1).At c.hdr) ⋆ array (t := i32) c.pArena arIn ⋆
      array (t := i32) c.pReason rsnsIn ⋆ array (t := i32) bufPtr buf ⋆
      (fullRestRsns c s.core s.scratch ⋆ R)) m
    rw [hrest] at hm_inv
    exact sep_eq_mp (by ac_rfl) hm_inv
  refine ⟨h1, arIn, buf, rsnsIn, R1, hpre, hm1, fun arOut rsnsOut m' hp2 hm' => ?_⟩
  obtain ⟨harOut_len, hrsnsOut_len, harOut_pre, hmv_out, hout_blk, hrsn_out⟩ := hp2
  let fred' : BitVec 64 := if mid.toNat < dst.toNat then mid else 0xFFFFFFFF#64
  let sOut : FullState :=
    { s with core := { s.core with rsns := rsnsOut, first_reducible := fred' } }
  have hm_back : (array (t := i32) c.pArena arOut ⋆ array (t := i32) bufPtr buf ⋆
      Spec.FullMemArenaOut c sOut ⋆ R) m' := by
    rw [fullMemArenaOut_eq_sep_rsns c sOut]
    have hfred_hdr : h1.set_first_reducible fred' = toFullHdr c sOut :=
      toFullHdr_set_first_reducible c s1 fred'
    rw [hfred_hdr] at hm'
    have hrest : fullRestRsns c sOut.core sOut.scratch = fullRestRsns c s.core s.scratch := rfl
    have har : h1.arena = c.pArena := rfl
    have hrs : h1.reason = c.pReason := rfl
    rw [har, hrs] at hm'
    rw [hrest]
    change (array (t := i32) c.pArena arOut ⋆ array (t := i32) bufPtr buf ⋆
      (Eq ((toFullHdr c sOut).At c.hdr) ⋆ array (t := i32) c.pReason rsnsOut ⋆
        fullRestRsns c s.core s.scratch) ⋆ R) m'
    change (Eq ((toFullHdr c sOut).At c.hdr) ⋆ array (t := i32) c.pArena arOut ⋆
      array (t := i32) c.pReason rsnsOut ⋆ array (t := i32) bufPtr buf ⋆
      (fullRestRsns c s.core s.scratch ⋆ R)) m' at hm'
    exact sep_eq_mp (by ac_rfl) hm'
  refine hQ arOut rsnsOut fred' m' harOut_len (by rw [hrsnsOut_len, hrsnsIn_len])
    (fun i hi => by rw [harOut_pre i hi, harIn_pre i hi])
    (by rw [← hmid_rlen] at hmv_out; exact moveRangeChain_of_spec hmv_out)
    (fun r hr => ?_) (fun v hv => ?_) rfl hm_back
  · rw [hmid_rlen] at hr
    obtain ⟨h1, h2, rp, hrp, hmr, _, hsz, hcp⟩ := hout_blk r (refInChain_to_spec hr)
    exact ⟨h1, h2, rp, refInChain_of_spec hrp, hmr, hsz, hcp⟩
  · dsimp only
    have hv' : v < h1.cur_vars.toNat := by rw [hcv_eq]; exact hv
    have hm0 := hrsnsIn_map v hv; dsimp only at hm0
    have hp2v := hrsn_out v hv'
    split
    · rename_i hcond
      rw [ite_eq_left hcond] at hm0
      rcases hm0 with ⟨rp, hrp, hrp_fl, hrp_v, hrp_uniq, _⟩
      have huniq : ∀ rp2, Spec.Collect.RefInChain buf 0 rlen.toNat rp2 →
          (buf[rp2]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          buf[rp2 + 1]?.getD 0#32 = BitVec.ofNat 32 v → rp2 = rp :=
        fun rp2 hrp2 => hrp_uniq rp2 (refInChain_of_spec hrp2)
      have hr'_eq := hp2v.2 rp (refInChain_to_spec hrp) hrp_fl hrp_v huniq
      have hbd := (Spec.RefInChain.bounds hrp).2
      have hrc_s' : Spec.Collect.RefInChain arOut (mid.toNat + 0) (mid.toNat + rlen.toNat)
          (mid.toNat + rp) := by
        refine pass2_refInChain_shift (lo := 0) (hi := rlen.toNat)
          (by rw [Nat.add_zero, hmid_rlen]; exact hmv_out)
          (fun r hr => ?_) (refInChain_to_spec hrp)
        obtain ⟨_, _, rp', _, hr_eq, _, hsz_eq, _⟩ :=
          hout_blk r (by rw [Nat.add_zero, hmid_rlen] at hr; exact hr)
        exact ⟨rp', hr_eq, hsz_eq⟩
      rw [Nat.add_zero] at hrc_s'
      have hrc_s : Spec.Collect.RefInChain arOut mid.toNat dst.toNat (mid.toNat + rp) := by
        rwa [← hmid_rlen]
      have hm_rc : Spec.RefInChain arOut mid.toNat (mid.toNat + rlen.toNat) (mid.toNat + rp) :=
        refInChain_of_spec hrc_s'
      have hmid_lt32 : mid.toNat + rp < 2 ^ 32 := by
        unfold dimacsBound at hcap_lt; omega
      have hr'_nat : (rsnsOut[v]?.getD 0xFFFFFFFF#32).toNat = mid.toNat + rp := by
        rw [hr'_eq, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmid_lt32]
      refine ⟨rp, hrp, hrp_fl, hrp_v, hrp_uniq, hr'_nat, by omega,
        by unfold dimacsBound at hcap_lt; omega, ?_, ?_, ?_⟩
      · rw [hr'_nat]; exact hm_rc
      · obtain ⟨_, _, rp', _, hmr', _, hsz', _⟩ := hout_blk (mid.toNat + rp) hrc_s
        have : rp' = rp := by omega
        subst rp'; rw [hr'_nat]; exact hsz'.symm
      · intro j hj
        obtain ⟨_, _, rp', _, hmr', _, hsz', hcp'⟩ := hout_blk (mid.toNat + rp) hrc_s
        have : rp' = rp := by omega
        subst rp'
        rw [hr'_nat]
        exact hcp' j (by rw [← hsz']; exact hj)
    · rename_i hnc
      rw [ite_eq_right hnc] at hm0
      have hno : ∀ rp, Spec.Collect.RefInChain buf 0 rlen.toNat rp →
          (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
          buf[rp + 1]?.getD 0#32 ≠ BitVec.ofNat 32 v := by
        intro rp hrp hfl heqv
        exfalso; apply hnc
        obtain ⟨_, src_c, hsrc_rc, hsrc_red, _, _, hlive⟩ := hbuf_blk rp (refInChain_of_spec hrp)
        obtain ⟨_, hrs_eq, hml⟩ := hlive hfl
        have hv_b : (buf[rp + 1]?.getD 0#32).toNat = v := by
          have := hlen.core_ok.cur_vars_le
          rw [heqv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold dimacsBound at hmax_lt; omega)]
        rw [hv_b] at hrs_eq hml
        have hsc_bd := (Spec.RefInChain.bounds hsrc_rc).2
        have hsc_lt32 : src_c < 2 ^ 32 := by
          unfold dimacsBound at hcap_lt; omega
        refine ⟨hml, ?_⟩
        rw [hrs_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsc_lt32]
        exact hsrc_red
      have hrs := hp2v.1 hno
      rw [hrs, hm0]

/-- Legacy `fullMoveRedEndBufSpec` refines the witness-free `Spec.Collect.moveBufSpec`. -/
theorem moveBufSpec_legacy_le :
    Spec.fullMoveRedEndBufSpec.Le Spec.Collect.moveBufSpec := by
  rintro ⟨hp, first_red, dst, bufPtr, ⟨⟩⟩ m Q X
    ⟨c, s, arPre, buf, redWords, R, rfl, hlen, hfr_dst, hdst_cap, harPre_len, hrw_buf, hbuf_bd,
      hmv_pre, hvals_tri, huniq, hm, hQ⟩
  let h : FullHdr := toFullHdr c s
  let R1 : Mem 64 → Prop := fullRestRsnsVals c s.core s.scratch ⋆ R
  have hmax_lt : c.max_vars < 2 * dimacsBound := c.hmaxv
  have hcap_lt : c.arena_cap < 2 * dimacsBound := c.harena
  have hcv_lt : s.core.cur_vars < 2 ^ 64 := by
    have := hlen.core_ok.cur_vars_le; unfold dimacsBound at hmax_lt; omega
  have hcv_eq : h.cur_vars.toNat = s.core.cur_vars := by
    change (BitVec.ofNat 64 s.core.cur_vars).toNat = s.core.cur_vars
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcv_lt]
  have hpre : Spec.Collect.MoveBufPre h arPre buf s.core.rsns s.core.vals
      first_red.toNat dst.toNat redWords :=
    ⟨hfr_dst, by unfold dimacsBound at hcap_lt ⊢; omega, harPre_len, hrw_buf, hbuf_bd,
      by rw [hcv_eq]; exact Nat.lt_of_le_of_lt hlen.core_ok.cur_vars_le hmax_lt,
      by rw [hcv_eq, hlen.core_ok.vals_len]; have := hlen.core_ok.cur_vars_le; omega,
      by rw [hlen.core_ok.vals_len]; unfold dimacsBound at hmax_lt ⊢; omega,
      by rw [hcv_eq, hlen.core_ok.rsns_len]; exact hlen.core_ok.cur_vars_le,
      by rw [hlen.core_ok.rsns_len]; exact hmax_lt,
      moveRangeChain_to_spec hmv_pre,
      by rw [hcv_eq]; exact hvals_tri,
      by rw [hcv_eq]; exact moveRedRsnUnique_to_spec huniq⟩
  have hm1 : (Eq (h.At c.hdr) ⋆ array (t := i32) h.arena arPre ⋆
      array (t := i8) h.values s.core.vals ⋆
      array (t := i32) h.reason s.core.rsns ⋆ array (t := i32) bufPtr buf ⋆ R1) m := by
    rw [fullMemArenaOut_eq_sep_rsns_vals c s] at hm
    have har : h.arena = c.pArena := rfl
    have hrs : h.reason = c.pReason := rfl
    have hvl : h.values = c.pVals := rfl
    rw [har, hrs, hvl]
    change (Eq ((toFullHdr c s).At c.hdr) ⋆ array (t := i32) c.pArena arPre ⋆
      array (t := i8) c.pVals s.core.vals ⋆ array (t := i32) c.pReason s.core.rsns ⋆
      array (t := i32) bufPtr buf ⋆ (fullRestRsnsVals c s.core s.scratch ⋆ R)) m
    exact sep_eq_mp (by ac_rfl) hm
  refine ⟨h, arPre, buf, s.core.rsns, s.core.vals, redWords, R1, hpre, hm1,
    fun arOut bufOut rsns' mid m' hpost hm' => ?_⟩
  obtain ⟨harOut_len, hbufOut_len, hrsns'_len, hfr_mid, hmid_dst, hpre_out, hmv_irred, hmv_red,
    hblk, hrsn⟩ := hpost
  let fred' : BitVec 64 := if mid < dst.toNat then BitVec.ofNat 64 mid else 0xFFFFFFFF#64
  let s' : FullState := { s with core := { s.core with rsns := rsns', first_reducible := fred' } }
  have hm_back : (array (t := i32) c.pArena arOut ⋆ array (t := i32) bufPtr bufOut ⋆
      Spec.FullMemArenaOut c s' ⋆ R) m' := by
    rw [fullMemArenaOut_eq_sep_rsns_vals c s']
    have hfred_hdr : h.set_first_reducible fred' = toFullHdr c s' :=
      toFullHdr_set_first_reducible c s fred'
    rw [hfred_hdr] at hm'
    have hrest : fullRestRsnsVals c s'.core s'.scratch = fullRestRsnsVals c s.core s.scratch := rfl
    have har : h.arena = c.pArena := rfl
    have hrs : h.reason = c.pReason := rfl
    have hvl : h.values = c.pVals := rfl
    rw [har, hrs, hvl] at hm'
    rw [hrest]
    change (array (t := i32) c.pArena arOut ⋆ array (t := i32) bufPtr bufOut ⋆
      (Eq ((toFullHdr c s').At c.hdr) ⋆ array (t := i32) c.pReason rsns' ⋆
        array (t := i8) c.pVals s.core.vals ⋆ fullRestRsnsVals c s.core s.scratch) ⋆ R) m'
    change (Eq ((toFullHdr c s').At c.hdr) ⋆ array (t := i32) c.pArena arOut ⋆
      array (t := i8) c.pVals s.core.vals ⋆ array (t := i32) c.pReason rsns' ⋆
      array (t := i32) bufPtr bufOut ⋆ (fullRestRsnsVals c s.core s.scratch ⋆ R)) m' at hm'
    exact sep_eq_mp (by ac_rfl) hm'
  refine hQ arOut bufOut rsns' fred' mid m' harOut_len hbufOut_len
    (hrsns'_len.trans hlen.core_ok.rsns_len) hfr_mid hmid_dst hpre_out
    (moveRangeChain_of_spec hmv_irred) (moveRangeChain_of_spec hmv_red)
    (fun r hr => ?_) (fun v hv => ?_) rfl hm_back
  · have hr' : Spec.Collect.RefInChain arOut first_red.toNat mid r ∨
        Spec.Collect.RefInChain arOut mid dst.toNat r :=
      hr.elim (fun h1 => Or.inl (refInChain_to_spec h1)) (fun h2 => Or.inr (refInChain_to_spec h2))
    obtain ⟨h1, src, hsrc, h2, _, hsz, hcp⟩ := hblk r hr'
    exact ⟨h1, h2, src, refInChain_of_spec hsrc, hsz, hcp⟩
  · dsimp only
    have hv' : v < h.cur_vars.toNat := by rw [hcv_eq]; exact hv
    have h1 := hrsn v hv'
    dsimp only at h1
    rw [moveLiveRsn_iff] at h1
    split at h1
    · rename_i hcond
      rw [ite_eq_left hcond]
      obtain ⟨hA, hB, hC, hD, hE, hF⟩ := h1
      exact ⟨hA, hB, hC, hD.elim (fun x => Or.inl (refInChain_of_spec x))
        (fun x => Or.inr (refInChain_of_spec x)), hE, hF⟩
    · rename_i hnc
      rw [ite_eq_right hnc]
      exact h1

/-- Legacy `fullMoveRedEndSpec` refines the witness-free `Spec.Collect.moveEndSpec`. -/
theorem moveEndSpec_legacy_le :
    Spec.fullMoveRedEndSpec.Le Spec.Collect.moveEndSpec := by
  rintro ⟨hp, first_red, dst, ⟨⟩⟩ m Q X
    ⟨c, s, rw0, R, rfl, hlen, hfr_dst, hdst_cap, hrw_pos, hmv, hvals_tri, huniq, hm, hQ⟩
  legacy_open [.arena, .scratch_buf, .vals, .rsns] at hm
  let h : FullHdr := toFullHdr c s
  have hmax_lt : c.max_vars < 2 * dimacsBound := c.hmaxv
  have hcap_lt : c.arena_cap < 2 * dimacsBound := c.harena
  have hscr_lt : c.scratch_cap < dimacsBound := c.hscr
  have hcv_lt : s.core.cur_vars < 2 ^ 64 := by
    have := hlen.core_ok.cur_vars_le; unfold dimacsBound at hmax_lt; omega
  have hcv_eq : h.cur_vars.toNat = s.core.cur_vars := by
    change (BitVec.ofNat 64 s.core.cur_vars).toNat = s.core.cur_vars
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcv_lt]
  have hac_eq : h.arena_cap.toNat = c.arena_cap := by
    change (BitVec.ofNat 64 c.arena_cap).toNat = c.arena_cap
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold dimacsBound at hcap_lt; omega)]
  have hsc_eq : h.scratch_cap.toNat = c.scratch_cap := by
    change (BitVec.ofNat 64 c.scratch_cap).toNat = c.scratch_cap
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold dimacsBound at hscr_lt; omega)]
  have hpre : Spec.Collect.MoveEndPre h s.core.arena s.scratch.scratch_buf s.core.rsns s.core.vals
      first_red.toNat dst.toNat rw0 :=
    ⟨hfr_dst, by rw [hac_eq]; exact hdst_cap, by rw [hac_eq]; exact hcap_lt,
      by rw [hac_eq]; exact hlen.core_ok.arena_len_arr,
      by rw [hsc_eq]; unfold dimacsBound at hscr_lt ⊢; omega,
      by rw [hsc_eq]; exact hlen.scratch_ok.scratch_buf_len,
      by rw [hcv_eq]; exact Nat.lt_of_le_of_lt hlen.core_ok.cur_vars_le hmax_lt,
      by rw [hcv_eq, hlen.core_ok.vals_len]; have := hlen.core_ok.cur_vars_le; omega,
      by rw [hlen.core_ok.vals_len]; unfold dimacsBound at hmax_lt ⊢; omega,
      by rw [hcv_eq, hlen.core_ok.rsns_len]; exact hlen.core_ok.cur_vars_le,
      by rw [hlen.core_ok.rsns_len]; exact hmax_lt,
      hrw_pos, moveRangeChain_to_spec hmv,
      by rw [hcv_eq]; exact hvals_tri,
      by rw [hcv_eq]; exact moveRedRsnUnique_to_spec huniq⟩
  refine ⟨h, s.core.arena, s.scratch.scratch_buf, s.core.rsns, s.core.vals, rw0,
    hole c s [.arena, .scratch_buf, .vals, .rsns] ⋆ R, hpre, sep_eq_mp (by ac_rfl) hm,
    fun ar' scr' rsns' fred' rwOut m' hpost hm' => ?_⟩
  obtain ⟨har'_len, hscr'_len, hrsns'_len, hpre_out, hmv_out, hblk, hrsn⟩ := hpost
  let s' : FullState :=
    { s with
      core := { s.core with arena := ar', rsns := rsns', first_reducible := fred' }
      scratch := { s.scratch with scratch_buf := scr' } }
  have hlen' : s'.LengthsOk c := by
    refine lengthsOk_of_arrays hlen (fun a => ?_) (Nat.le_refl _) hlen.core_ok.cur_vars_le
      hlen.core_ok.arena_len_le hlen.core_ok.wlen_le hlen.core_ok.trail_end_le
      hlen.core_ok.propagated_le hlen.core_ok.tmp_len_le hlen.core_ok.min_clr_len_le
    cases a <;> first
      | exact har'_len.trans (hac_eq.trans hlen.core_ok.arena_len_arr.symm)
      | exact hrsns'_len
      | exact hscr'_len.trans (hsc_eq.trans hlen.scratch_ok.scratch_buf_len.symm)
      | rfl
  have hfred_hdr : h.set_first_reducible fred' = toFullHdr c s' :=
    toFullHdr_set_first_reducible c s fred'
  have hm'_reord : (Eq ((toFullHdr c s').At c.hdr) ⋆ array (t := i32) c.pArena ar' ⋆
      array (t := i32) c.pScratchBuf scr' ⋆ array (t := i8) c.pVals s.core.vals ⋆
      array (t := i32) c.pReason rsns' ⋆
      (hole c s [.arena, .scratch_buf, .vals, .rsns] ⋆ R)) m' := by
    rw [← hfred_hdr]
    exact sep_eq_mp (by ac_rfl) hm'
  have hm_close : (FullMem c s' ⋆ R) m' :=
    legacy_close [.arena, .scratch_buf, .vals, .rsns] (s' := s') at hm'_reord
  refine hQ ar' rsns' fred' s'.scratch rwOut m' (har'_len.trans hac_eq)
    (hrsns'_len.trans hlen.core_ok.rsns_len) hlen'.scratch_ok rfl rfl rfl hpre_out
    (moveRangeChain_of_spec hmv_out) (fun r hr => ?_) (fun v hv => ?_) hm_close
  · obtain ⟨h1, src, hsrc, h1_or_2, hsz, hcp⟩ := hblk r (refInChain_to_spec hr)
    exact ⟨h1, src, refInChain_of_spec hsrc, h1_or_2, hsz, hcp⟩
  · dsimp only
    have hv' : v < h.cur_vars.toNat := by rw [hcv_eq]; exact hv
    have h1 := hrsn v hv'
    dsimp only at h1
    rw [moveLiveRsn_iff] at h1
    split at h1
    · rename_i hcond
      rw [ite_eq_left hcond]
      obtain ⟨hA, hB, hC, hD, hE, hF⟩ := h1
      exact ⟨hA, hB, hC, refInChain_of_spec hD, hE, hF⟩
    · rename_i hnc
      rw [ite_eq_right hnc]
      exact h1

end LeanQbe.T.Examples.Kissat.Proof.Collect