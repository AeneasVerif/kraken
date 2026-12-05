/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_count_watches
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_count_occurrences
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_flush_units
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_forward_mark_removed_clause
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_dec_clause_count
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_remove_duplicated_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_flush_large
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_dense_roundtrip
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_reconnect_irredundant
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_scan_literal
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_check_clause
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_connect_subsumer
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_collect_and_sort
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_subsume_during_elimination
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas

/-!
# Small-Footprint & Framed Callee Contracts for `Proofs.Forward` (`Proofs.Forward.Deps`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
Defines:
1. `FwdExtraFrame`, `fwdEmpFrame`, and `FwdFrameOk`.
2. Small-footprint framed external callee contracts for `Watch` & `Collect`
   (`defragVectorsSpecWith`, `pushWatchSpecWith`, `unwatchLargeSpecWith`,
   `flushBinaryWatchesSpecWith`) and their `fwdEmpFrame` canonical specializations.
3. Framed wrappers (`*SpecWith F`) for `Spec.{Arena,Clause,Dense,Forward}` callees plus
   empty-frame specialization bridges (`*_of_spec`) so every `Proofs.Forward.*` proof
   proves both `*_wp_framed` (reusable by legacy shims) and canonical `*_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Extra-Frame Type & Empty Frame -/

/-- Extra heap frame parameterized by `(hp, h)` (instantiated to `emp` in `Proofs.Forward`
and to the legacy `FullMem` remainder in future shims). -/
public abbrev FwdExtraFrame := BitVec 64 → FullHdr → Mem 64 → Prop

/-- Trivial empty extra frame for canonical `Spec.Forward` proofs. -/
@[expose] public def fwdEmpFrame : FwdExtraFrame := fun _ _ => emp

/-- Extra-frame invariance under `DenseHdrFrame`. -/
@[expose] public def FwdFrameOk (F : FwdExtraFrame) : Prop :=
  ∀ hp h1 h2, DenseHdrFrame h1 h2 → F hp h1 = F hp h2

public theorem fwdEmpFrame_ok : FwdFrameOk fwdEmpFrame := fun _ _ _ _ => rfl

public theorem assignUnitSpec_xfree : Spec.XFree Clause.assignUnitSpec := by xfree
public theorem addBinTopSpec_xfree : Spec.XFree addBinTopSpec := by xfree

public theorem assignUnitArrs_nodup : assignUnitArrs.Nodup := by decide
public theorem addBinArrs_nodup : addBinArrs.Nodup := by decide
public theorem assignUnitArrs_sub_dedupBins : assignUnitArrs ⊆ dedupBinsArrs := by decide
public theorem assignUnitArrs_sub_checkClause : assignUnitArrs ⊆ checkClauseArrs := by decide
public theorem addBinArrs_sub_checkClause : addBinArrs ⊆ checkClauseArrs := by decide

/-! ## 2. Small-Footprint External `Watch` & `Collect` Callee Specs -/

/-- Small-footprint `3`-array framed contract for `kissat_defrag_vectors(h)`. -/
@[expose] public def defragVectorsSpecWith (F : FwdExtraFrame) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop),
      FlushLargeOk h wvec wstk wsort ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ F hp h ⋆ R) m ∧
      ∀ (wlen' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable 0#64
        FlushLargeOk h' wvec' wstk' wsort' →
        WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk' →
        (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
        (∀ l < 2 * h.cur_vars.toNat,
          watchSize wvec' l = watchSize wvec l ∧
          ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?) →
        (Eq (h'.At hp) ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public abbrev defragVectorsSpec : Spec [i64] [] :=
  defragVectorsSpecWith fwdEmpFrame

public theorem defragVectorsSpec_xfree : Spec.XFree defragVectorsSpec := by xfree

/-- Small-footprint `3`-array framed contract for `kissat_push_watch(h, lit, w0, w1, cnt)`. -/
@[expose] public def pushWatchSpecWith (F : FwdExtraFrame) :
    Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (hp, lit, w0, w1, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop),
      FlushLargeOk h wvec wstk wsort ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32) ∧
      (cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (wlen' wusable' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32))
        (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable wusable'
        PushWatchPost h wvec wstk lit w0 w1 cnt ok wlen' wvec' wstk' wsort' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

public abbrev pushWatchSpec : Spec [i64, i32, i32, i32, i32] [.bool] :=
  pushWatchSpecWith fwdEmpFrame

public theorem pushWatchSpec_xfree : Spec.XFree pushWatchSpec := by xfree

/-- Small-footprint `2`-array framed contract for `kissat_unwatch_large(h, lit, cref)`. -/
@[expose] public def unwatchLargeSpecWith (F : FwdExtraFrame) : Spec [i64, i32, i32] [] :=
  fun (hp, _lit, _cref, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.wcap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.wlen.toNat ≤ h.wcap.toNat ∧
      wvec.length = 4 * h.max_vars.toNat ∧ wstk.length = h.wcap.toNat ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ F hp h ⋆ R) m ∧
      ∀ (wusable' : BitVec 64) (wvec' wstk' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_wusable wusable'
        wvec'.length = 4 * h.max_vars.toNat →
        wstk'.length = h.wcap.toNat →
        WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec' wstk' →
        (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk →
          ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec' wstk') →
        (Eq (h'.At hp) ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public abbrev unwatchLargeSpec : Spec [i64, i32, i32] [] :=
  unwatchLargeSpecWith fwdEmpFrame

public theorem unwatchLargeSpec_xfree : Spec.XFree unwatchLargeSpec := by xfree

/-- Small-footprint `5`-array framed contract for `kissat_flush_binary_watches(h)`
(for `kissat_forward_dense_roundtrip` overflow fallback). -/
@[expose] public def flushBinaryWatchesSpecWith (F : FwdExtraFrame) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32))
      (vals : List (BitVec 8)) (lvl wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧ h.wcap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.wlen.toNat ≤ h.wcap.toNat ∧
      vals.length = 2 * h.max_vars.toNat ∧ lvl.length = h.max_vars.toNat ∧
      wvec.length = 4 * h.max_vars.toNat ∧ wstk.length = h.wcap.toNat ∧
      wsort.length = 2 * h.max_vars.toNat ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
        array (t := i32) h.wsort wsort ⋆ F hp h ⋆ R) m ∧
      ∀ (wlen' wusable' nb' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
        let h' := ((h.set_wlen wlen').set_wusable wusable').set_num_binary nb'
        wlen'.toNat ≤ h.wcap.toNat →
        wvec'.length = 4 * h.max_vars.toNat →
        wstk'.length = h.wcap.toNat →
        wsort'.length = 2 * h.max_vars.toNat →
        ModeWatchesInv F_cur h.cur_vars.toNat alen wlen'.toNat h.dense_mode ar wvec' wstk' →
        (∀ l < 2 * h.cur_vars.toNat,
          Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) = []) →
        (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
          array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk' ⋆
          array (t := i32) h.wsort wsort' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public abbrev flushBinaryWatchesSpec : Spec [i64] [] :=
  flushBinaryWatchesSpecWith fwdEmpFrame

public theorem flushBinaryWatchesSpec_xfree : Spec.XFree flushBinaryWatchesSpec := by xfree

/-! ## 3. Framed Wrappers for `Spec.{Arena,Clause,Dense}` Callees -/

/-- `F`-framed wrapper for `Spec.Arena.arenaNextSpec`. -/
@[expose] public def arenaNextSpecWith (F : FwdExtraFrame) : Spec [i64, i32] [i32] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (ar : List (BitVec 32)) (R : Mem 64 → Prop),
      ArenaOk h ar ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ F hp h ⋆ R) m ∧
      Q (BitVec.ofNat 32 (arenaNextOff ar h.arena_len.toNat cref.toNat), ()) m

public theorem arenaNextSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_arena_next" arenaNextSpec) :
    Γ.Has "kissat_arena_next" (arenaNextSpecWith fwdEmpFrame) := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨hdr, ar, R, hok, hm, hQ⟩
  exact h (hp, cref, ()) m Q X ⟨hdr, ar, R, hok, by simpa only [fwdEmpFrame, sep_emp] using hm, hQ⟩

/-- `F`-framed wrapper for `Spec.Dense.countOccurrencesSpec`. -/
@[expose] public def countOccurrencesSpecWith (F : FwdExtraFrame) : Spec [i64, i32, i64] [i64] :=
  fun (hp, lit, _cap, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop),
      OccCountOk wvec wstk lit ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ F hp h ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

public theorem countOccurrencesSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_count_occurrences" countOccurrencesSpec) :
    Γ.Has "kissat_count_occurrences" (countOccurrencesSpecWith fwdEmpFrame) := by
  rintro ⟨hp, lit, cap, ⟨⟩⟩ m Q X ⟨hdr, wvec, wstk, R, hok, hm, hQ⟩
  exact h (hp, lit, cap, ()) m Q X
    ⟨hdr, wvec, wstk, R, hok, by simpa only [fwdEmpFrame, sep_emp] using hm, hQ⟩

/-- `F`-framed wrapper for `Spec.Backbone.countWatchesSpec`. -/
@[expose] public def countWatchesSpecWith (F : FwdExtraFrame) : Spec [i64, i32] [i64] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop),
      OccCountOk wvec wstk lit ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ F hp h ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

public theorem countWatchesSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_count_watches" countWatchesSpec) :
    Γ.Has "kissat_count_watches" (countWatchesSpecWith fwdEmpFrame) := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨hdr, wvec, wstk, R, hok, hm, hQ⟩
  exact h (hp, lit, ()) m Q X
    ⟨hdr, wvec, wstk, R, hok, by simpa only [fwdEmpFrame, sep_emp] using hm, hQ⟩

/-- `F`-framed wrapper for `Spec.Limits.decClauseCountSpec`. -/
@[expose] public def decClauseCountSpecWith (F : FwdExtraFrame) (_hF : FwdFrameOk F) :
    Spec [i64, i32] [] :=
  fun (hp, hdr, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ F hp h ⋆ R) m ∧
      ∀ m', (Eq ((decClauseCountHdr h hdr).At hp) ⋆
        F hp (decClauseCountHdr h hdr) ⋆ R) m' → Q () m'

public theorem decClauseCountSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
    Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith fwdEmpFrame fwdEmpFrame_ok) := by
  rintro ⟨hp, chdr, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩
  exact h (hp, chdr, ()) m Q X
    ⟨hdr, R, by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun m' hm' => hQ m' (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

/-- `F`-framed wrapper for `Spec.Limits.markAddedLiteralSpec`. -/
@[expose] public def markAddedLiteralSpecWith (F : FwdExtraFrame) : Spec [i64, i32] [] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (h : FullHdr) (fl gu : List (BitVec 32)) (R : Mem 64 → Prop),
      h.cur_vars.toNat < 2 ^ 32 ∧
      h.cur_vars.toNat ≤ fl.length ∧
      gu.length = 64 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.glue_used gu ⋆
        F hp h ⋆ R) m ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 then
        Q () m
      else
        ∀ m',
          let v := lit.toNat / 2
          let fv := fl[v]?.getD 0#32
          let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
          let fl' := fl.set v (fv ||| 8#32 ||| fbit)
          let gu' := if (fv &&& fbit) = 0#32 then
            extSet64List gu 24 (extGet64Val gu 24 + 1#64) else gu
          (Eq (h.At hp) ⋆ array (t := i32) h.flags fl' ⋆
            array (t := i32) h.glue_used gu' ⋆ F hp h ⋆ R) m' →
          Q () m'

public theorem markAddedLiteralSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec) :
    Γ.Has "kissat_mark_added_literal" (markAddedLiteralSpecWith fwdEmpFrame) := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨hdr, fl, gu, R, hcv, hfl, hgu, hm, hQ⟩
  refine h (hp, lit, ()) m Q X
    ⟨hdr, fl, gu, R, hcv, hfl, hgu, by simpa only [fwdEmpFrame, sep_emp] using hm, ?_⟩
  by_cases hle : hdr.cur_vars.toNat ≤ lit.toNat / 2
  · simp only [hle, ↓reduceIte] at hQ ⊢; exact hQ
  · simp only [hle, ↓reduceIte] at hQ ⊢
    intro m' hm'; exact hQ m' (by simpa only [fwdEmpFrame, sep_emp] using hm')

/-- `F`-framed wrapper for `Spec.Dense.forwardMarkRemovedClauseSpec`. -/
@[expose] public def forwardMarkRemovedClauseSpecWith (F : FwdExtraFrame) :
    Spec [i64, i32] [] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (ar : List (BitVec 32)) (vals : List (BitVec 8)) (fl : List (BitVec 32))
      (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ar.length = h.arena_cap.toNat ∧
      vals.length = 2 * h.max_vars.toNat ∧
      fl.length = h.max_vars.toNat ∧
      cref.toNat + 2 < ar.length ∧
      ((ar[cref.toNat]?.getD 0#32 &&& 0x00480000#32) = 0#32 →
        cref.toNat + 3 + (ar[cref.toNat + 2]?.getD 0#32).toNat ≤ h.arena_len.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.flags fl ⋆ F hp h ⋆ R) m ∧
      ∀ (fl' : List (BitVec 32)) (m' : Mem 64),
        fl'.length = fl.length →
        (∀ v < h.max_vars.toNat,
          (fl'[v]?.getD 0#32 &&& ~~~0x00000010#32) = (fl[v]?.getD 0#32 &&& ~~~0x00000010#32)) →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.flags fl' ⋆ F hp h ⋆ R) m' →
        Q () m'

public theorem forwardMarkRemovedClauseSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec) :
    Γ.Has "kissat_forward_mark_removed_clause"
      (forwardMarkRemovedClauseSpecWith fwdEmpFrame) := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X
    ⟨hdr, ar, vals, fl, R, hmv, hac, hcv, hal, har, hva, hfl, hcr, hbd, hm, hQ⟩
  exact h (hp, cref, ()) m Q X
    ⟨hdr, ar, vals, fl, R, hmv, hac, hcv, hal, har, hva, hfl, hcr, hbd,
      by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun fl' m' hlen hmsk hm' => hQ fl' m' hlen hmsk
        (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

/-- `F`-framed wrapper for `Spec.Clause.assignUnitSpec`. -/
@[expose] public def assignUnitSpecWith (F : FwdExtraFrame) : Spec [i64, i32] [.bool] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      AssignUnitOk F0 F_cur h vs ∧
      (lit.toNat < 2 * h.cur_vars.toNat →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat])) ∧
      (Eq (h.At hp) ⋆ ArrSet h assignUnitArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' : BitVec 64)
        (vs' : ArrVals) (m' : Mem 64),
        let h' := assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
        AssignUnitPost F0 F_cur h h' vs vs' lit ok →
        (Eq (h'.At hp) ⋆ ArrSet h' assignUnitArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

public theorem assignUnitSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec) :
    Γ.Has "kissat_assign_unit" (assignUnitSpecWith fwdEmpFrame) := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨F0, F_cur, hdr, vs, R, hok, hent, hm, hQ⟩
  exact h (hp, lit, ()) m Q X
    ⟨F0, F_cur, hdr, vs, R, hok, hent, by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs' m' hpost hm' =>
        hQ ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs' m' hpost
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

/-- `F`-framed wrapper for `Spec.Clause.addBinTopSpec`. -/
@[expose] public def addBinTopSpecWith (F : FwdExtraFrame) : Spec [i64, i32, i32] [i64] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      AddBinOk F0 F_cur h vs ∧
      (∃ (F_w : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
        Spec.Dense.ModeWatchesInv F_w h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
          ar vs.watch_vec vs.watch_stk) ∧
      (a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
        (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])) ∧
      (Eq (h.At hp) ⋆ ArrSet h addBinArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' : BitVec 64)
        (vs' : ArrVals) (m' : Mem 64),
        let h' := addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
        AddBinPost F0 F_cur h h' vs vs' r →
        (Eq (h'.At hp) ⋆ ArrSet h' addBinArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

public theorem addBinTopSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_new_binary_clause" addBinTopSpec) :
    Γ.Has "kissat_new_binary_clause" (addBinTopSpecWith fwdEmpFrame) := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨F0, F_cur, hdr, vs, R, hok, hmw, hent, hm, hQ⟩
  exact h (hp, a, b, ()) m Q X
    ⟨F0, F_cur, hdr, vs, R, hok, hmw, hent, by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs' m' hpost hm' =>
        hQ r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs' m' hpost
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

/-- `F`-framed wrapper for `Spec.Dense.denseFlushUnitsSpec`. -/
@[expose] public def denseFlushUnitsSpecWithFwd (F : FwdExtraFrame) : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h denseUnitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h denseUnitArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DenseFlushFrame h h' vs vs' → DenseHdrBounds h' →
        ArrLensOk h' denseUnitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.cur_level = 0#64 →
        (ok = false → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' denseUnitArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

public theorem denseFlushUnitsSpecWithFwd_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_dense_flush_units" denseFlushUnitsSpec) :
    Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd fwdEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨hdr, F0, F_cur, vs, R, hb, hlen, hw, hnd, hl0, hdm, hm, hQ⟩
  exact h (hp, ()) m Q X
    ⟨hdr, F0, F_cur, vs, R, hb, hlen, hw, hnd, hl0, hdm,
      by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun ok h' vs' m' hfr hb' hlen' hw' hnd' hl0' huns hm' =>
        hQ ok h' vs' m' hfr hb' hlen' hw' hnd' hl0' huns
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

/-! ## 4. Framed Wrappers for All `9` `Spec.Forward` Contracts -/

/-- `F`-framed contract for `kissat_remove_duplicated_binaries`. -/
@[expose] public def removeDuplicatedBinariesSpecWith (F : FwdExtraFrame) : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h dedupBinsArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h dedupBinsArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ForwardDenseFrame h h' → h'.wlen = h.wlen → vs'.arena = vs.arena →
        DenseHdrBounds h' → ArrLensOk h' dedupBinsArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        (ok = false → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' dedupBinsArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- `F`-framed contract for `kissat_forward_flush_large`. -/
@[expose] public def forwardFlushLargeSpecWith (F : FwdExtraFrame) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop),
      FlushLargeOk h wvec wstk wsort ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ F hp h ⋆ R) m ∧
      ∀ (wlen' wusable' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable wusable'
        FlushLargeOk h' wvec' wstk' wsort' →
        WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk' →
        (∀ l < 2 * h.cur_vars.toNat,
          Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) = []) →
        (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk →
          ModeWatchesInv F_cur h.cur_vars.toNat alen wlen'.toNat h.dense_mode ar wvec' wstk') →
        (Eq (h'.At hp) ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- `F`-framed contract for `kissat_forward_dense_roundtrip`. -/
@[expose] public def forwardDenseRoundtripSpecWith (F : FwdExtraFrame) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32))
      (vals : List (BitVec 8)) (lvl : List (BitVec 32)) (lm : List (BitVec 8))
      (wvec wstk wsort scr : List (BitVec 32)) (R : Mem 64 → Prop),
      DenseRoundtripOk h vals lvl lm wvec wstk wsort scr ∧
      LitMarksClear h.max_vars.toNat lm ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
        array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆
        array (t := i32) h.scratch_buf scr ⋆ F hp h ⋆ R) m ∧
      ∀ (oom' wlen' wusable' nb' : BitVec 64) (lm' : List (BitVec 8))
        (wvec' wstk' wsort' scr' : List (BitVec 32)) (m' : Mem 64),
        let h' := (((h.set_oom oom').set_wlen wlen').set_wusable wusable').set_num_binary nb'
        DenseRoundtripOk h' vals lvl lm' wvec' wstk' wsort' scr' →
        LitMarksClear h.max_vars.toNat lm' →
        ModeWatchesInv F_cur h.cur_vars.toNat alen wlen'.toNat h.dense_mode ar wvec' wstk' →
        (∀ l < 2 * h.cur_vars.toNat,
          Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) = []) →
        (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
          array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆
          array (t := i32) h.scratch_buf scr' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- `F`-framed contract for `kissat_forward_reconnect_irredundant`. -/
@[expose] public def forwardReconnectIrredundantSpecWith (F : FwdExtraFrame) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vals : List (BitVec 8))
      (ar wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop),
      ReconnectIrredOk h vals ar wvec wstk wsort ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk ∧
      ArenaVarsNodup h.arena_len.toNat ar ∧
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
        array (t := i32) h.wsort wsort ⋆ F hp h ⋆ R) m ∧
      ∀ (oom' wlen' wusable' ag' ni' nr' : BitVec 64)
        (ar' wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
        let h' := (((((h.set_oom oom').set_wlen wlen').set_wusable wusable').set_arena_garbage
          ag').set_num_irred ni').set_num_redundant nr'
        ReconnectIrredOk h' vals ar' wvec' wstk' wsort' →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar' wvec' wstk' →
        ArenaVarsNodup h.arena_len.toNat ar' →
        arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs ar h.arena_len.toNat →
        Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
        (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar' ⋆
          array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk' ⋆
          array (t := i32) h.wsort wsort' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- `F`-framed contract for `kissat_forward_scan_literal`. -/
@[expose] public def forwardScanLiteralSpecWith (F : FwdExtraFrame) :
    Spec [i64, i32, i32, i32, .bool] [i32] :=
  fun (hp, cref, sz, scan_lit, check_bins, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vals lm : List (BitVec 8))
      (fl ar wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop),
      ScanLitOk h vals lm fl ar wvec wstk ∧
      Level0ValsSound F_cur h.cur_vars.toNat vals ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk ∧
      ArenaVarsNodup h.arena_len.toNat ar ∧
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
      cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
      arenaClauseGarb ar cref.toNat = false ∧
      sz.toNat = arenaClauseSize ar cref.toNat ∧
      scan_lit.toNat < 2 * h.cur_vars.toNat ∧
      (check_bins = true → scan_lit.toNat ∈ arenaClauseLits ar cref.toNat) ∧
      (∀ x < 2 * h.cur_vars.toNat,
        lm[x]?.getD 0#8 ≠ 0#8 → x ∈ arenaClauseLits ar cref.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
        array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 32) (ag' wusable' ant_sz' ni' nr' : BitVec 64)
        (fl' ar' wvec' wstk' : List (BitVec 32)) (m' : Mem 64),
        let h' := ((((h.set_arena_garbage ag').set_wusable wusable').set_ant_sz
          ant_sz').set_num_irred ni').set_num_redundant nr'
        ScanLitOk h' vals lm fl' ar' wvec' wstk' →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar' wvec' wstk' →
        ArenaVarsNodup h.arena_len.toNat ar' →
        arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs ar h.arena_len.toNat →
        Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
        arenaHdr ar' cref.toNat = arenaHdr ar cref.toNat →
        arenaClauseGarb ar' cref.toNat = false →
        arenaClauseSize ar' cref.toNat = arenaClauseSize ar cref.toNat →
        arenaClauseLits ar' cref.toNat = arenaClauseLits ar cref.toNat →
        (r = 0xFFFFFFFF#32 ∨ r = 0xFFFFFFFE#32 ∨
          (r.toNat ∈ arenaClauseLits ar cref.toNat ∧
            lm[r.toNat]?.getD 0#8 ≠ 0#8 ∧
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause ((arenaClauseLits ar cref.toNat).filter (· != r.toNat))))) →
        (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
          array (t := i32) h.flags fl' ⋆ array (t := i32) h.arena ar' ⋆
          array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk' ⋆
          F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-- `F`-framed contract for `kissat_forward_connect_subsumer`. -/
@[expose] public def forwardConnectSubsumerSpecWith (F : FwdExtraFrame) : Spec [i64, i32] [] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (fl ar wvec wstk wsort : List (BitVec 32))
      (R : Mem 64 → Prop),
      ConnectSubsumerOk h fl ar wvec wstk wsort ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk ∧
      cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
        array (t := i32) h.wsort wsort ⋆ F hp h ⋆ R) m ∧
      ∀ (oom' wlen' wusable' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
        let h' := ((h.set_oom oom').set_wlen wlen').set_wusable wusable'
        ConnectSubsumerOk h' fl ar wvec' wstk' wsort' →
        DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar wvec' wstk' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
          array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk' ⋆
          array (t := i32) h.wsort wsort' ⋆ F hp h' ⋆ R) m' →
        Q () m'

/-- `F`-framed contract for `kissat_forward_collect_and_sort`. -/
@[expose] public def forwardCollectAndSortSpecWith (F : FwdExtraFrame) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vals : List (BitVec 8))
      (fl ar rr scr : List (BitVec 32)) (R : Mem 64 → Prop),
      CollectSortOk h vals fl ar rr scr ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
      ArenaVarsNodup h.arena_len.toNat ar ∧
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.arena ar ⋆ array (t := i32) h.red_refs rr ⋆
        array (t := i32) h.scratch_buf scr ⋆ F hp h ⋆ R) m ∧
      ∀ (ncand ag' ni' nr' : BitVec 64) (fl' ar' rr' scr' : List (BitVec 32)) (m' : Mem 64),
        let h' := ((h.set_arena_garbage ag').set_num_irred ni').set_num_redundant nr'
        CollectSortOk h' vals fl' ar' rr' scr' →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        ArenaVarsNodup h.arena_len.toNat ar' →
        arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs ar h.arena_len.toNat →
        Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
        ncand.toNat ≤ h.red_cap.toNat / 2 →
        (∀ i < ncand.toNat,
          (rr'[i]?.getD 0#32).toNat ∈ arenaClauseRefs ar' h.arena_len.toNat) →
        (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl' ⋆
          array (t := i32) h.arena ar' ⋆ array (t := i32) h.red_refs rr' ⋆
          array (t := i32) h.scratch_buf scr' ⋆ F hp h' ⋆ R) m' →
        Q (ncand, ()) m'

/-- `F`-framed contract for `kissat_forward_check_clause`. -/
@[expose] public def forwardCheckClauseSpecWith (F : FwdExtraFrame) : Spec [i64, i32] [.bool] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h checkClauseArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h checkClauseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ForwardDenseFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' checkClauseArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (ok = false → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' checkClauseArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

/-- `F`-framed contract for `kissat_forward_subsume_during_elimination`. -/
@[expose] public def forwardSubsumeDuringEliminationSpecWith (F : FwdExtraFrame) :
    Spec [i64, i64] [i64] :=
  fun (hp, _budget, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ForwardCapBounds h ∧ ArrLensOk h forwardSubArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h forwardSubArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ForwardDenseFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' forwardSubArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' forwardSubArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

/-! ## 5. Empty-Frame Specialization Bridges (`Spec.Forward.* → *SpecWith fwdEmpFrame`) -/

public theorem removeDuplicatedBinariesSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_remove_duplicated_binaries" removeDuplicatedBinariesSpec) :
    Γ.Has "kissat_remove_duplicated_binaries" (removeDuplicatedBinariesSpecWith fwdEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨hdr, F0, F_cur, vs, R, hb, hlen, hw, hlm, hl0, hdm, hm, hQ⟩
  exact h (hp, ()) m Q X
    ⟨hdr, F0, F_cur, vs, R, hb, hlen, hw, hlm, hl0, hdm,
      by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun ok h' vs' m' hfr hwl har hb' hlen' hw' hlm' huns hm' =>
        hQ ok h' vs' m' hfr hwl har hb' hlen' hw' hlm' huns
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

public theorem forwardFlushLargeSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_forward_flush_large" forwardFlushLargeSpec) :
    Γ.Has "kissat_forward_flush_large" (forwardFlushLargeSpecWith fwdEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨hdr, wvec, wstk, wsort, R, hok, hlay, hm, hQ⟩
  exact h (hp, ()) m Q X
    ⟨hdr, wvec, wstk, wsort, R, hok, hlay, by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun wlen' wu' wvec' wstk' wsort' m' hok' hlay' hnil' hmode hm' =>
        hQ wlen' wu' wvec' wstk' wsort' m' hok' hlay' hnil' hmode
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

public theorem forwardReconnectIrredundantSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_forward_reconnect_irredundant" forwardReconnectIrredundantSpec) :
    Γ.Has "kissat_forward_reconnect_irredundant"
      (forwardReconnectIrredundantSpecWith fwdEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨hdr, F_cur, vals, ar, wvec, wstk, wsort, R, hok, ha, hw, hnd, hsrch, hm, hQ⟩
  exact h (hp, ()) m Q X
    ⟨hdr, F_cur, vals, ar, wvec, wstk, wsort, R, hok, ha, hw, hnd, hsrch,
      by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun oom' wl' wu' ag' ni' nr' ar' wvec' wstk' wsort' m' hok' ha' hw' hnd' hrefs' hsrch'
          hm' =>
        hQ oom' wl' wu' ag' ni' nr' ar' wvec' wstk' wsort' m' hok' ha' hw' hnd' hrefs' hsrch'
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

public theorem forwardScanLiteralSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_forward_scan_literal" forwardScanLiteralSpec) :
    Γ.Has "kissat_forward_scan_literal" (forwardScanLiteralSpecWith fwdEmpFrame) := by
  rintro ⟨hp, cref, sz, scan_lit, cb, ⟨⟩⟩ m Q X
    ⟨hdr, F_cur, vals, lm, fl, ar, wvec, wstk, R, hok, hvs, ha, hw, hnd, hsrch, href, hng,
      hsz, hsl, hcb, hlm, hm, hQ⟩
  exact h (hp, cref, sz, scan_lit, cb, ()) m Q X
    ⟨hdr, F_cur, vals, lm, fl, ar, wvec, wstk, R, hok, hvs, ha, hw, hnd, hsrch, href, hng,
      hsz, hsl, hcb, hlm, by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun r ag' wu' ant' ni' nr' fl' ar' wvec' wstk' m' hok' ha' hw' hnd' hrefs' hsrch' hhdr'
          hng' hsz' hlits' hr hm' =>
        hQ r ag' wu' ant' ni' nr' fl' ar' wvec' wstk' m' hok' ha' hw' hnd' hrefs' hsrch' hhdr'
          hng' hsz' hlits' hr (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

public theorem forwardConnectSubsumerSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_forward_connect_subsumer" forwardConnectSubsumerSpec) :
    Γ.Has "kissat_forward_connect_subsumer" (forwardConnectSubsumerSpecWith fwdEmpFrame) := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨hdr, F_cur, fl, ar, wvec, wstk, wsort, R, hok, ha, hw, href, hm, hQ⟩
  exact h (hp, cref, ()) m Q X
    ⟨hdr, F_cur, fl, ar, wvec, wstk, wsort, R, hok, ha, hw, href,
      by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun oom' wl' wu' wvec' wstk' wsort' m' hok' hw' hm' =>
        hQ oom' wl' wu' wvec' wstk' wsort' m' hok' hw'
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

public theorem forwardCollectAndSortSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_forward_collect_and_sort" forwardCollectAndSortSpec) :
    Γ.Has "kissat_forward_collect_and_sort" (forwardCollectAndSortSpecWith fwdEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨hdr, F_cur, vals, fl, ar, rr, scr, R, hok, ha, hnd, hsrch, hm, hQ⟩
  exact h (hp, ()) m Q X
    ⟨hdr, F_cur, vals, fl, ar, rr, scr, R, hok, ha, hnd, hsrch,
      by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun ncand ag' ni' nr' fl' ar' rr' scr' m' hok' ha' hnd' hrefs' hsrch' hnc hrr hm' =>
        hQ ncand ag' ni' nr' fl' ar' rr' scr' m' hok' ha' hnd' hrefs' hsrch' hnc hrr
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

public theorem forwardCheckClauseSpecWith_emp_of_spec {Γ : Env}
    (h : Γ.Has "kissat_forward_check_clause" forwardCheckClauseSpec) :
    Γ.Has "kissat_forward_check_clause" (forwardCheckClauseSpecWith fwdEmpFrame) := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X
    ⟨hdr, F0, F_cur, vs, R, hb, hlen, hw, hlm, hnd, hl0, hdm, href, hm, hQ⟩
  exact h (hp, cref, ()) m Q X
    ⟨hdr, F0, F_cur, vs, R, hb, hlen, hw, hlm, hnd, hl0, hdm, href,
      by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun ok h' vs' m' hfr hb' hlen' hw' hlm' hnd' hrefs' huns hgu23' hm' =>
        hQ ok h' vs' m' hfr hb' hlen' hw' hlm' hnd' hrefs' huns hgu23'
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
