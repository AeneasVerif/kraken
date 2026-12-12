/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Unconditional OOM-Safe `lk_dec` Sticky-Freeze Proofs (`Runtime/ProofsLeanObjDecOom.lean`)

Zero-`sorry`, `framecalc.check true`, `<= std3` WP soundness proofs showing that `lk_dec_child`'s
sticky-freeze OOM fallback (`LK_RC_STUCK_ST = 0x80010000u` when `lk_del_push` returns `0ULL`)
makes iterative `lk_dec` unconditionally safe with **ZERO `LkHasDelCap` precondition**:
- `lk_dec_child_uncond_wp`: handles fast-path push, dynamic `c0_mheap_realloc` `del_stack` growth,
  AND `del_stack` OOM sticky-freeze (`rc := LK_RC_STUCK_ST`, `rc ≠ 0`), always returning `1#64`
  and preserving `LkZoneCoreInv`.
- `lk_drop_children_uncond_wp`: covers all 11 upstream `lean.h` payload tags without `minCap`,
  always clearing child slots and returning `1#64`.
- `lk_dec_uncond_wp`: drains `del_stack` completely (`del_len = 0`), preserves `LkTwoZoneInv`,
  and returns `1#32` (never `2#32`) even at `del_cap = 0` under `del_stack` OOM.
- Combined `lk_dec_child_full_wp`, `lk_drop_children_full_wp`, `lk_dec_full_wp`,
  `lk_dec_nonfree_wp`, and `lk_dec_core_wp` shared by `Runtime/Cert.lean` and `Core/Cert.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Relational Helpers for `LkDecChildOomPost` & `LkDecChildrenOomPost` -/

theorem lkDecChildOomPost_mono {H Hq : LkHeapMap} {Hp : LkPersistMap}
    {Q : List (BitVec 64)} {c : BitVec 64}
    {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (h : LkDecChildOomPost H Hq Hp Q c P1)
    (himp : ∀ H' Q' Hq', P1 H' Q' Hq' → P2 H' Q' Hq') :
    LkDecChildOomPost H Hq Hp Q c P2 := by
  unfold LkDecChildOomPost at h ⊢
  by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hskip] at h ⊢; exact himp _ _ _ h
  · rw [ite_eq_right hskip] at h ⊢
    cases hPc : Hp c with
    | some _ => rw [hPc] at h; exact himp _ _ _ h
    | none =>
      rw [hPc] at h; dsimp only at h ⊢
      cases hHc : H c with
      | none => rw [hHc] at h; exact False.elim h
      | some eo =>
        rw [hHc] at h; dsimp only at h ⊢
        by_cases hl : lkRcIsLastRef eo.hdr.rc = true
        · rw [ite_eq_left hl] at h ⊢; exact ⟨himp _ _ _ h.1, himp _ _ _ h.2⟩
        · rw [ite_eq_right hl] at h ⊢; exact himp _ _ _ h

theorem lkDecChildrenOomPost_mono {Hp : LkPersistMap} {cs : List (BitVec 64)}
    {H Hq : LkHeapMap} {Q : List (BitVec 64)}
    {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (h : LkDecChildrenOomPost Hp H Q Hq cs P1)
    (himp : ∀ H' Q' Hq', P1 H' Q' Hq' → P2 H' Q' Hq') :
    LkDecChildrenOomPost Hp H Q Hq cs P2 := by
  induction cs generalizing H Q Hq with
  | nil => exact himp _ _ _ h
  | cons c cs ih =>
      exact lkDecChildOomPost_mono h fun H1 Q1 Hq1 h1 => ih h1

theorem lkDecChildOomPost_disj {H Hq : LkHeapMap} {Hp : LkPersistMap}
    {Q : List (BitVec 64)} {c : BitVec 64}
    {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hdisj : ∀ p, H p = none ∨ Hp p = none)
    (h : LkDecChildOomPost H Hq Hp Q c P) :
    LkDecChildOomPost H Hq Hp Q c
      (fun H' Q' Hq' => (∀ p, H' p = none ∨ Hp p = none) ∧ P H' Q' Hq') := by
  unfold LkDecChildOomPost at h ⊢
  by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hskip] at h ⊢; exact ⟨hdisj, h⟩
  · rw [ite_eq_right hskip] at h ⊢
    cases hPc : Hp c with
    | some _ => rw [hPc] at h; exact ⟨hdisj, h⟩
    | none =>
      rw [hPc] at h; dsimp only at h ⊢
      cases hHc : H c with
      | none => rw [hHc] at h; exact False.elim h
      | some eo =>
        rw [hHc] at h; dsimp only at h ⊢
        by_cases hl : lkRcIsLastRef eo.hdr.rc = true
        · rw [ite_eq_left hl] at h ⊢
          refine ⟨⟨fun p => ?_, h.1⟩, ⟨fun p => ?_, h.2⟩⟩
          · by_cases hpc : p = c
            · subst hpc; exact Or.inl (lkHeapMap_erase_self _ _)
            · rw [lkHeapMap_erase_ne _ hpc]; exact hdisj p
          · by_cases hpc : p = c
            · subst hpc; exact Or.inr hPc
            · rw [lkHeapMap_insert_ne _ hpc]; exact hdisj p
        · rw [ite_eq_right hl] at h ⊢
          refine ⟨fun p => ?_, h⟩
          by_cases hpc : p = c
          · subst hpc; exact Or.inr hPc
          · unfold LkHeapMap.decSharedAt; rw [hHc]; dsimp only
            rw [lkHeapMap_insert_ne _ hpc]; exact hdisj p

theorem lkDecChildrenOomPost_disj {Hp : LkPersistMap} {cs : List (BitVec 64)}
    {H Hq : LkHeapMap} {Q : List (BitVec 64)}
    {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hdisj : ∀ p, H p = none ∨ Hp p = none)
    (h : LkDecChildrenOomPost Hp H Q Hq cs P) :
    LkDecChildrenOomPost Hp H Q Hq cs
      (fun H' Q' Hq' => (∀ p, H' p = none ∨ Hp p = none) ∧ P H' Q' Hq') := by
  induction cs generalizing H Q Hq with
  | nil => exact ⟨hdisj, h⟩
  | cons c cs ih =>
      exact lkDecChildOomPost_mono (lkDecChildOomPost_disj hdisj h)
        fun H1 Q1 Hq1 ⟨hd1, h1⟩ => ih hd1 h1

theorem lkSingleExtra_mem_of_hdr {cur : BitVec 64} {hdr : LeanObjHdr} {cap : Nat}
    {F : Mem 64 → Prop} :
    ∀ q d, lkSingleExtra cur cap q = some d →
      ∀ mR, (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ F) mR → q ∈ mR := by
  intro q d hqd mR hmR
  unfold lkSingleExtra at hqd
  by_cases hqc : q = cur
  · subst hqc; exact sep_mem_of_left hmR (fun _ => cell64_mem_base)
  · rw [AllocMap.insert_ne _ hqc] at hqd; simp [AllocMap.empty] at hqd

theorem lkSingleExtra_mem_of_pred {cur : BitVec 64} {cap : Nat} {P : Mem 64 → Prop}
    (hcur : ∀ mR, P mR → cur ∈ mR) :
    ∀ q d, lkSingleExtra cur cap q = some d → ∀ mR, P mR → q ∈ mR := by
  intro q d hqd mR hmR
  unfold lkSingleExtra at hqd
  by_cases hqc : q = cur
  · subst hqc; exact hcur mR hmR
  · rw [AllocMap.insert_ne _ hqc] at hqd; simp [AllocMap.empty] at hqd

end

/-! ## 2. Private `LkZoneCoreData` Repack Helpers for Push / Growth / Sticky-Freeze -/

private theorem lkZoneCore_push_fast_repack {rt c : BitVec 64} {eo : LkHeapObj}
    {H_heap H_queued : LkHeapMap} {H_persist : LkPersistMap} {Q : List (BitVec 64)}
    {extraObjs : Nat} {extraLive : AllocMap} {R : Mem 64 → Prop} {m1 : Mem 64}
    (w : LkZoneCoreData rt H_heap Q H_queued extraObjs extraLive 0)
    (hHc : H_heap c = some eo) (hq_lt : Q.length < w.rm.delCap)
    (hm1 : (MultiHeapInv rt w.regs w.live ⋆
            lkRtMetaMem rt { w.rm with delLen := Q.length + 1 } ⋆
            lkDelStackMem { w.rm with delLen := Q.length + 1 } (Q ++ [c]) w.dsRest.tail
              w.dsCapBytes ⋆
            (eo.atPtr c ⋆ lkHeapObjsMem H_heap (w.addrs.erase c) ⋆ lkHeapObjsMem H_queued Q ⋆
             LkPersistMem H_persist ⋆ R)) m1) :
    (LkZoneCoreInv rt (H_heap.erase c) (Q ++ [c]) (H_queued.insert c eo) extraObjs extraLive 0 ⋆
     LkPersistMem H_persist ⋆ R) m1 := by
  have hc_mem := (w.domH c).mp ⟨eo, hHc⟩; have hwf_c := w.objWf c eo (Or.inl hHc)
  have hc_notQ : c ∉ Q := fun hmemQ => by
    obtain ⟨_, hq⟩ := (w.domQ c).mpr hmemQ
    rcases w.disjHQ c with h1 | h2
    · rw [hHc] at h1; nomatch h1
    · rw [hq] at h2; nomatch h2
  have hqnd' : (Q ++ [c]).Nodup := by
    rw [List.nodup_append]
    exact ⟨w.qnd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      fun x hx y hy heq => by simp at hy; subst hy; subst heq; exact hc_notQ hx⟩
  have hcongrH := lkHeapObjsMem_congr (w.addrs.erase c) fun q hq =>
    (lkHeapMap_erase_ne H_heap (ne_of_mem_erase_nodup w.nd hq)).symm
  have hcongrQ := lkHeapObjsMem_congr Q fun q hq =>
    (lkHeapMap_insert_ne H_queued (p := c) (q := q) (fun heq => by subst heq; exact hc_notQ hq)
      eo).symm
  have hlen_er : (w.addrs.erase c).length + 1 = w.addrs.length := by
    rw [List.length_erase_of_mem hc_mem]; have := List.length_pos_of_mem hc_mem; omega
  let w' : LkZoneCoreData rt (H_heap.erase c) (Q ++ [c]) (H_queued.insert c eo) extraObjs
      extraLive 0 :=
    { w with
      rm := { w.rm with delLen := Q.length + 1 }, addrs := w.addrs.erase c,
      dsRest := w.dsRest.tail, nd := List.Nodup.erase c w.nd, qnd := hqnd',
      disjHQ := fun q => by
        by_cases hqc : q = c
        · subst hqc; exact Or.inl (lkHeapMap_erase_self _ _)
        · rw [lkHeapMap_erase_ne _ hqc, lkHeapMap_insert_ne _ hqc]; exact w.disjHQ q,
      domH := fun q => by
        by_cases hqc : q = c
        · subst hqc
          exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
            fun h => absurd h (List.Nodup.not_mem_erase w.nd)⟩
        · simp only [lkHeapMap_erase_ne _ hqc, List.mem_erase_of_ne hqc]; exact w.domH q,
      domQ := fun q => by
        by_cases hqc : q = c
        · subst hqc; simp [lkHeapMap_insert_self]
        · simp only [lkHeapMap_insert_ne _ hqc, List.mem_append, List.mem_singleton,
            hqc, or_false]; exact w.domQ q,
      delLen := by simp, delLe := by dsimp only; omega,
      liveObjs := by have := w.liveObjs; simp; omega,
      cap0 := fun h0 => by dsimp only at h0; omega,
      capPos := fun hpos => by
        have ⟨a, b, d, e, hsum⟩ := w.capPos hpos; refine ⟨a, b, d, e, ?_⟩
        cases hds : w.dsRest with
        | nil => rw [hds] at hsum; simp at hsum; omega
        | cons _ _ => rw [hds] at hsum; simp at hsum ⊢; omega,
      objWf := fun q o hqo => by
        by_cases hqc : q = c
        · subst hqc; rcases hqo with h1 | h2; · simp [LkHeapMap.erase] at h1
          · rw [lkHeapMap_insert_self, Option.some.injEq] at h2; subst h2; exact hwf_c
        · rcases hqo with h1 | h2
          · rw [lkHeapMap_erase_ne _ hqc] at h1; exact w.objWf q o (Or.inl h1)
          · rw [lkHeapMap_insert_ne _ hqc] at h2; exact w.objWf q o (Or.inr h2),
      liveDom := fun q => by
        rw [w.liveDom q]
        have hsm : (q ∈ w.addrs ∨ q ∈ Q) ↔ (q ∈ w.addrs.erase c ∨ q ∈ Q ++ [c]) := by
          by_cases hqc : q = c; · subst hqc; simp [hc_mem]
          · simp [List.mem_erase_of_ne hqc, hqc]
        have hsmp : ∀ r o, (H_heap r = some o ∨ H_queued r = some o) ↔
            ((H_heap.erase c) r = some o ∨ (H_queued.insert c eo) r = some o) := fun r o => by
          by_cases hrc : r = c
          · subst hrc; simp [hHc, (w.disjHQ r).resolve_left (by simp [hHc]),
              lkHeapMap_erase_self, lkHeapMap_insert_self]
          · simp [lkHeapMap_erase_ne _ hrc, lkHeapMap_insert_ne _ hrc]
        exact or5_congr_ab hsm
          ⟨fun ⟨r, o, lc, hro, hmb⟩ => ⟨r, o, lc, (hsmp r o).mp hro, hmb⟩,
           fun ⟨r, o, lc, hro, hmb⟩ => ⟨r, o, lc, (hsmp r o).mpr hro, hmb⟩⟩ }
  refine sep_cast (lkZoneCore_pack w' (F := LkPersistMem H_persist ⋆ R) ?_) (by ac_rfl)
  dsimp only [LkZoneCoreData.mem, w']
  rw [lkHeapObjsMem_append_singleton _ Q c (lkHeapMap_insert_self _ c eo), ← hcongrH, ← hcongrQ]
  sep_ac hm1

private theorem lkZoneCore_mem_disj_big {rt c p : BitVec 64} {eo : LkHeapObj}
    {H_heap H_queued : LkHeapMap} {H_persist : LkPersistMap} {Q : List (BitVec 64)}
    {extraObjs : Nat} {extraLive : AllocMap} {R P_p : Mem 64 → Prop} {m0 : Mem 64}
    (w : LkZoneCoreData rt H_heap Q H_queued extraObjs extraLive 0)
    (hHc : H_heap c = some eo)
    (hExMem : ∀ q d, extraLive q = some d → ∀ mR, R mR → q ∈ mR)
    (hP_mem : ∀ m1, P_p m1 → p ∈ m1)
    (hmh : ∃ regs' live', (MultiHeapInv rt regs' live' ⋆ (fun _ => True)) m0 ∧
      ∀ q o lc, (H_heap q = some o ∨ H_queued q = some o) →
        o.pay.mpzBuf? = some (p, lc) → 16 ≤ lc)
    (hm : (P_p ⋆ (eo.atPtr c ⋆ lkHeapObjsMem H_heap (w.addrs.erase c) ⋆
           lkHeapObjsMem H_queued Q ⋆ LkPersistMem H_persist ⋆ R)) m0) :
    p ∉ w.addrs ∧ p ∉ Q ∧ (∀ d, extraLive p = some d → False) ∧
    (∀ q o lc, (H_heap q = some o ∨ H_queued q = some o) →
      o.pay.mpzBuf? = some (p, lc) → False) := by
  have hc_mem := (w.domH c).mp ⟨eo, hHc⟩
  have hBig_H : (P_p ⋆ (lkHeapObjsMem H_heap w.addrs ⋆
      (lkHeapObjsMem H_queued Q ⋆ LkPersistMem H_persist ⋆ R))) m0 := by
    rw [lkHeapObjsMem_split_mem H_heap w.nd hc_mem hHc]; sep_ac hm
  have hBig_Q : (P_p ⋆ (lkHeapObjsMem H_queued Q ⋆
      (eo.atPtr c ⋆ lkHeapObjsMem H_heap (w.addrs.erase c) ⋆ LkPersistMem H_persist ⋆ R))) m0 :=
    sep_cast hm (by ac_rfl)
  have hBig_R : (P_p ⋆ (R ⋆
      (eo.atPtr c ⋆ lkHeapObjsMem H_heap (w.addrs.erase c) ⋆
       lkHeapObjsMem H_queued Q ⋆ LkPersistMem H_persist))) m0 :=
    sep_cast hm (by ac_rfl)
  refine ⟨fun hp => ?_, fun hp => ?_, fun d hd => ?_, fun q o lc hqo hmb => ?_⟩
  · obtain ⟨o, hHo⟩ := (w.domH p).mpr hp
    exact sep_disjoint_mem_ne hBig_H hP_mem
      (fun _ h => sep_mem_of_left h (fun _ => lkHeapObjsMem_mem_of_mem w.nd hp hHo)) rfl
  · obtain ⟨o, hQo⟩ := (w.domQ p).mpr hp
    exact sep_disjoint_mem_ne hBig_Q hP_mem
      (fun _ h => sep_mem_of_left h (fun _ => lkHeapObjsMem_mem_of_mem w.qnd hp hQo)) rfl
  · exact sep_disjoint_mem_ne hBig_R hP_mem
      (fun _ h => sep_mem_of_left h (hExMem p d hd)) rfl
  · have hlc_pos : 0 < lc := by
      rcases hmh with ⟨_, _, _, hge⟩; have := hge q o lc hqo hmb; omega
    rcases hqo with hHq | hQq
    · exact sep_disjoint_mem_ne hBig_H hP_mem (fun _ h => sep_mem_of_left h
        (fun _ => lkHeapObjsMem_mem_mpzBuf_of_mem w.nd
          ((w.domH q).mp ⟨o, hHq⟩) hHq hmb hlc_pos)) rfl
    · exact sep_disjoint_mem_ne hBig_Q hP_mem (fun _ h => sep_mem_of_left h
        (fun _ => lkHeapObjsMem_mem_mpzBuf_of_mem w.qnd
          ((w.domQ q).mp ⟨o, hQq⟩) hQq hmb hlc_pos)) rfl

private theorem lkZoneCore_push_grow_repack {rt c np : BitVec 64} {eo : LkHeapObj}
    {H_heap H_queued : LkHeapMap} {H_persist : LkPersistMap} {Q dsRest' : List (BitVec 64)}
    {extraObjs newCap newCapBytes : Nat} {extraLive : AllocMap} {regs' : List RegionEntry}
    {R : Mem 64 → Prop} {m m1 : Mem 64}
    (w : LkZoneCoreData rt H_heap Q H_queued extraObjs extraLive 0)
    (hHc : H_heap c = some eo)
    (hExMem : ∀ q d, extraLive q = some d → ∀ mR, R mR → q ∈ mR)
    (hm_pre : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
               lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
               (eo.atPtr c ⋆ lkHeapObjsMem H_heap (w.addrs.erase c) ⋆ lkHeapObjsMem H_queued Q ⋆
                LkPersistMem H_persist ⋆ R)) m)
    (hnc : newCap = (if w.rm.delCap = 0 then 16 else w.rm.delCap * 2))
    (hnp_ne : np ≠ 0#64) (hnc_le : newCap * 8 ≤ newCapBytes) (hnc_fit : newCapBytes ≤ 2 ^ 64)
    (hsum' : (Q ++ [c]).length + dsRest'.length = newCap)
    (hm1 :
      let live' :=
        if w.rm.delCap = 0 then AllocMap.insert w.live np newCapBytes
        else AllocMap.insert (AllocMap.erase w.live w.rm.delStack) np newCapBytes
      let rm' := { w.rm with delStack := np, delLen := Q.length + 1, delCap := newCap }
      (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
       lkDelStackMem rm' (Q ++ [c]) dsRest' newCapBytes ⋆
       (eo.atPtr c ⋆ lkHeapObjsMem H_heap (w.addrs.erase c) ⋆ lkHeapObjsMem H_queued Q ⋆
        LkPersistMem H_persist ⋆ R)) m1) :
    (LkZoneCoreInv rt (H_heap.erase c) (Q ++ [c]) (H_queued.insert c eo) extraObjs extraLive 0 ⋆
     LkPersistMem H_persist ⋆ R) m1 := by
  dsimp only at hm1
  let live' : AllocMap :=
    if w.rm.delCap = 0 then AllocMap.insert w.live np newCapBytes
    else AllocMap.insert (AllocMap.erase w.live w.rm.delStack) np newCapBytes
  let rm' : LkRtMeta := { w.rm with delStack := np, delLen := Q.length + 1, delCap := newCap }
  have hnc_pos : 0 < newCap := by subst hnc; split <;> omega
  have hmh_pre_only : (MultiHeapInv rt w.regs w.live ⋆
      (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
       eo.atPtr c ⋆ lkHeapObjsMem H_heap (w.addrs.erase c) ⋆ lkHeapObjsMem H_queued Q ⋆
       LkPersistMem H_persist ⋆ R)) m := sep_cast hm_pre (by ac_rfl)
  have hmh_post_only : (MultiHeapInv rt regs' live' ⋆
      (lkRtMetaMem rt rm' ⋆ lkDelStackMem rm' (Q ++ [c]) dsRest' newCapBytes ⋆
       eo.atPtr c ⋆ lkHeapObjsMem H_heap (w.addrs.erase c) ⋆ lkHeapObjsMem H_queued Q ⋆
       LkPersistMem H_persist ⋆ R)) m1 := sep_cast hm1 (by ac_rfl)
  have hlc_ge16 : ∀ q o lc, (H_heap q = some o ∨ H_queued q = some o) →
      o.pay.mpzBuf? = some (np, lc) → 16 ≤ lc := fun q o lc hqo hmb => by
    obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp hmh_pre_only
    exact multiHeapInv_live_ge16 hmh ((w.objWf q o hqo).2.2.2.2.2.2 np lc hmb).2.2
  have hm_np : (lkDelStackMem rm' (Q ++ [c]) dsRest' newCapBytes ⋆
      (eo.atPtr c ⋆ lkHeapObjsMem H_heap (w.addrs.erase c) ⋆ lkHeapObjsMem H_queued Q ⋆
       LkPersistMem H_persist ⋆ (R ⋆ MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm'))) m1 :=
    sep_cast hm1 (by ac_rfl)
  have hnp_disj := lkZoneCore_mem_disj_big (p := np)
    (R := R ⋆ MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm')
    (P_p := lkDelStackMem rm' (Q ++ [c]) dsRest' newCapBytes) w hHc
    (fun q d hqd _ hR => sep_mem_of_left (sep_cast hR (by ac_rfl) :
      (R ⋆ (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm')) _) (hExMem q d hqd))
    (fun _ => lkDelStackMem_mem_base (rm := rm') hnc_pos hsum')
    ⟨regs', live', sep_mono2 (fun _ h => h) (fun _ _ => trivial) m1 hmh_post_only, hlc_ge16⟩ hm_np
  have hnp_notA := hnp_disj.1
  have hnp_notQ := hnp_disj.2.1
  have hnp_notEx := hnp_disj.2.2.1
  have hnp_notMpz := hnp_disj.2.2.2
  have hds_disj : 0 < w.rm.delCap →
      w.rm.delStack ∉ w.addrs ∧ w.rm.delStack ∉ Q ∧
      (∀ d, extraLive w.rm.delStack = some d → False) ∧
      (∀ q o lc, (H_heap q = some o ∨ H_queued q = some o) →
        o.pay.mpzBuf? = some (w.rm.delStack, lc) → False) := fun hpos => by
    have hlc16 : ∀ q o lc, (H_heap q = some o ∨ H_queued q = some o) →
        o.pay.mpzBuf? = some (w.rm.delStack, lc) → 16 ≤ lc := fun q o lc hqo hmb => by
      obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp hmh_pre_only
      exact multiHeapInv_live_ge16 hmh ((w.objWf q o hqo).2.2.2.2.2.2 w.rm.delStack lc hmb).2.2
    have hm_ds : (lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
        (eo.atPtr c ⋆ lkHeapObjsMem H_heap (w.addrs.erase c) ⋆ lkHeapObjsMem H_queued Q ⋆
         LkPersistMem H_persist ⋆ (R ⋆ MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm))) m :=
      sep_cast hm_pre (by ac_rfl)
    exact lkZoneCore_mem_disj_big (p := w.rm.delStack)
      (R := R ⋆ MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm)
      (P_p := lkDelStackMem w.rm Q w.dsRest w.dsCapBytes) w hHc
      (fun q d hqd _ hR => sep_mem_of_left (sep_cast hR (by ac_rfl) :
        (R ⋆ (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm)) _) (hExMem q d hqd))
      (fun _ => lkDelStackMem_mem_base hpos (w.capPos hpos).2.2.2.2)
      ⟨w.regs, w.live, sep_mono2 (fun _ h => h) (fun _ _ => trivial) m hmh_pre_only, hlc16⟩ hm_ds
  have hlive_eq : ∀ q, q ≠ np → (0 < w.rm.delCap → q ≠ w.rm.delStack) → live' q = w.live q := by
    intro q hqnp hqds; dsimp only [live']
    by_cases h0 : w.rm.delCap = 0
    · rw [ite_eq_left h0, AllocMap.insert_ne _ hqnp]
    · rw [ite_eq_right h0, AllocMap.insert_ne _ hqnp,
        AllocMap.erase_ne _ (hqds (by omega))]
  have hlive_np : live' np = some newCapBytes := by
    dsimp only [live']; split <;> exact AllocMap.insert_self _ _ _
  have hc_mem := (w.domH c).mp ⟨eo, hHc⟩; have hwf_c := w.objWf c eo (Or.inl hHc)
  have hc_notQ : c ∉ Q := fun hmemQ => by
    obtain ⟨_, hq⟩ := (w.domQ c).mpr hmemQ
    rcases w.disjHQ c with h1 | h2
    · rw [hHc] at h1; nomatch h1
    · rw [hq] at h2; nomatch h2
  have hqnd' : (Q ++ [c]).Nodup := by
    rw [List.nodup_append]
    exact ⟨w.qnd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      fun x hx y hy heq => by simp at hy; subst hy; subst heq; exact hc_notQ hx⟩
  have hcongrH := lkHeapObjsMem_congr (w.addrs.erase c) fun q hq =>
    (lkHeapMap_erase_ne H_heap (ne_of_mem_erase_nodup w.nd hq)).symm
  have hcongrQ := lkHeapObjsMem_congr Q fun q hq =>
    (lkHeapMap_insert_ne H_queued (p := c) (q := q) (fun heq => by subst heq; exact hc_notQ hq)
      eo).symm
  have hlen_er : (w.addrs.erase c).length + 1 = w.addrs.length := by
    rw [List.length_erase_of_mem hc_mem]; have := List.length_pos_of_mem hc_mem; omega
  let w' : LkZoneCoreData rt (H_heap.erase c) (Q ++ [c]) (H_queued.insert c eo) extraObjs
      extraLive 0 :=
    { w with
      regs := regs', live := live', rm := rm', addrs := w.addrs.erase c, dsRest := dsRest',
      dsCapBytes := newCapBytes, nd := List.Nodup.erase c w.nd, qnd := hqnd',
      disjHQ := fun q => by
        by_cases hqc : q = c
        · subst hqc; exact Or.inl (lkHeapMap_erase_self _ _)
        · rw [lkHeapMap_erase_ne _ hqc, lkHeapMap_insert_ne _ hqc]; exact w.disjHQ q,
      domH := fun q => by
        by_cases hqc : q = c
        · subst hqc
          exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
            fun h => absurd h (List.Nodup.not_mem_erase w.nd)⟩
        · simp only [lkHeapMap_erase_ne _ hqc, List.mem_erase_of_ne hqc]; exact w.domH q,
      domQ := fun q => by
        by_cases hqc : q = c
        · subst hqc; simp [lkHeapMap_insert_self]
        · simp only [lkHeapMap_insert_ne _ hqc, List.mem_append, List.mem_singleton,
            hqc, or_false]; exact w.domQ q,
      delLen := by simp [rm'], delLe := by dsimp only [rm']; simp at hsum'; omega,
      hMinCap := Nat.zero_le _,
      liveObjs := by have := w.liveObjs; dsimp only [rm']; simp; omega,
      cap0 := fun h0 => by dsimp only [rm'] at h0; omega,
      capPos := fun _ => ⟨hnp_ne, hlive_np, hnc_le, hnc_fit, hsum'⟩,
      extra := fun q d hqd => by
        have hqnp : q ≠ np := fun heq => hnp_notEx d (heq ▸ hqd)
        have hqds : 0 < w.rm.delCap → q ≠ w.rm.delStack := fun hp heq =>
          (hds_disj hp).2.2.1 d (heq ▸ hqd)
        rw [hlive_eq q hqnp hqds]; exact w.extra q d hqd,
      objWf := fun q o hqo => by
        have hqo0 : H_heap q = some o ∨ H_queued q = some o := by
          by_cases hqc : q = c
          · subst hqc; rcases hqo with h1 | h2; · simp [LkHeapMap.erase] at h1
            · rw [lkHeapMap_insert_self, Option.some.injEq] at h2; subst h2; exact Or.inl hHc
          · rcases hqo with h1 | h2
            · rw [lkHeapMap_erase_ne _ hqc] at h1; exact Or.inl h1
            · rw [lkHeapMap_insert_ne _ hqc] at h2; exact Or.inr h2
        have hwf_q := w.objWf q o hqo0
        have hq_mem : q ∈ w.addrs ∨ q ∈ Q := by
          rcases hqo0 with h1 | h2
          · exact Or.inl ((w.domH q).mp ⟨o, h1⟩)
          · exact Or.inr ((w.domQ q).mp ⟨o, h2⟩)
        have hqnp : q ≠ np := fun heq => by
          subst heq; exact hq_mem.elim hnp_notA hnp_notQ
        have hqds : 0 < w.rm.delCap → q ≠ w.rm.delStack := fun hp heq => by
          subst heq; exact hq_mem.elim (hds_disj hp).1 (hds_disj hp).2.1
        refine ⟨hwf_q.1, hwf_q.2.1, hwf_q.2.2.1, hwf_q.2.2.2.1,
          by rw [hlive_eq q hqnp hqds]; exact hwf_q.2.2.2.2.1, hwf_q.2.2.2.2.2.1,
          fun d l hdl => ?_⟩
        have ⟨a, b, hl⟩ := hwf_q.2.2.2.2.2.2 d l hdl
        have hdnp : d ≠ np := fun heq => hnp_notMpz q o l hqo0 (heq ▸ hdl)
        have hdds : 0 < w.rm.delCap → d ≠ w.rm.delStack := fun hp heq =>
          (hds_disj hp).2.2.2 q o l hqo0 (heq ▸ hdl)
        exact ⟨a, b, by rw [hlive_eq d hdnp hdds]; exact hl⟩,
      liveDom := fun q => by
        by_cases hqnp : q = np
        · subst hqnp
          exact ⟨fun _ => Or.inr (Or.inr (Or.inl ⟨hnc_pos, rfl⟩)), fun _ => ⟨newCapBytes, hlive_np⟩⟩
        · by_cases hqds : 0 < w.rm.delCap ∧ q = w.rm.delStack
          · rcases hqds with ⟨hpos, rfl⟩
            have hnone : live' w.rm.delStack = none := by
              dsimp only [live']; rw [ite_eq_right (by omega : w.rm.delCap ≠ 0),
                AllocMap.insert_ne _ hqnp, AllocMap.erase_self]
            refine ⟨fun ⟨_, h⟩ => (by rw [hnone] at h; cases h), fun h => False.elim ?_⟩
            rcases h with h1 | h2 | ⟨_, h3⟩ | ⟨d, h4⟩ | ⟨r, o, lc, hro, hmb⟩
            · exact (hds_disj hpos).1 (List.mem_of_mem_erase h1)
            · rcases List.mem_append.mp h2 with hQ | hC
              · exact (hds_disj hpos).2.1 hQ
              · simp at hC; subst hC; exact (hds_disj hpos).1 hc_mem
            · exact hqnp h3
            · exact (hds_disj hpos).2.2.1 d h4
            · have hro0 : H_heap r = some o ∨ H_queued r = some o := by
                by_cases hrc : r = c
                · subst hrc; rcases hro with h1 | h2; · simp [LkHeapMap.erase] at h1
                  · rw [lkHeapMap_insert_self, Option.some.injEq] at h2; subst h2; exact Or.inl hHc
                · rcases hro with h1 | h2
                  · rw [lkHeapMap_erase_ne _ hrc] at h1; exact Or.inl h1
                  · rw [lkHeapMap_insert_ne _ hrc] at h2; exact Or.inr h2
              exact (hds_disj hpos).2.2.2 r o lc hro0 hmb
          · have hqds' : 0 < w.rm.delCap → q ≠ w.rm.delStack := fun hp heq => hqds ⟨hp, heq⟩
            rw [hlive_eq q hqnp hqds', w.liveDom q]
            have hsm : (q ∈ w.addrs ∨ q ∈ Q) ↔ (q ∈ w.addrs.erase c ∨ q ∈ Q ++ [c]) := by
              by_cases hqc : q = c; · subst hqc; simp [hc_mem]
              · simp [List.mem_erase_of_ne hqc, hqc]
            have hsmp : ∀ r o, (H_heap r = some o ∨ H_queued r = some o) ↔
                ((H_heap.erase c) r = some o ∨ (H_queued.insert c eo) r = some o) := fun r o => by
              by_cases hrc : r = c
              · subst hrc; simp [hHc, (w.disjHQ r).resolve_left (by simp [hHc]),
                  lkHeapMap_erase_self, lkHeapMap_insert_self]
              · simp [lkHeapMap_erase_ne _ hrc, lkHeapMap_insert_ne _ hrc]
            have hds_iff : (0 < w.rm.delCap ∧ q = w.rm.delStack) ↔ (0 < newCap ∧ q = np) :=
              ⟨fun h => absurd h hqds, fun ⟨_, h⟩ => absurd h hqnp⟩
            have hmpz_iff :
                (∃ r o lc, (H_heap r = some o ∨ H_queued r = some o) ∧
                  o.pay.mpzBuf? = some (q, lc)) ↔
                (∃ r o lc, ((H_heap.erase c) r = some o ∨ (H_queued.insert c eo) r = some o) ∧
                  o.pay.mpzBuf? = some (q, lc)) :=
              ⟨fun ⟨r, o, lc, hro, hmb⟩ => ⟨r, o, lc, (hsmp r o).mp hro, hmb⟩,
               fun ⟨r, o, lc, hro, hmb⟩ => ⟨r, o, lc, (hsmp r o).mpr hro, hmb⟩⟩
            have h5 := or_congr hsm (or_congr hds_iff
              (or_congr (Iff.rfl (a := ∃ d, extraLive q = some d)) hmpz_iff))
            simpa only [or_assoc] using h5 }
  refine sep_cast (lkZoneCore_pack w' (F := LkPersistMem H_persist ⋆ R) ?_) (by ac_rfl)
  dsimp only [LkZoneCoreData.mem, w']
  rw [lkHeapObjsMem_append_singleton _ Q c (lkHeapMap_insert_self _ c eo), ← hcongrH, ← hcongrQ]
  sep_ac hm1

private theorem lkZoneCore_oom_freeze_repack {rt c : BitVec 64} {eo : LkHeapObj}
    {H_heap H_queued : LkHeapMap} {H_persist : LkPersistMap} {Q : List (BitVec 64)}
    {extraObjs : Nat} {extraLive : AllocMap} {R : Mem 64 → Prop} {m2 : Mem 64}
    (w : LkZoneCoreData rt H_heap Q H_queued extraObjs extraLive 0)
    (hHc : H_heap c = some eo)
    (hm2 : (cell64 c ({ eo.hdr with rc := lkRcStuckSt } : LeanObjHdr).toWord ⋆
            eo.pay.atPtr c eo.cap ⋆ lkHeapObjsMem H_heap (w.addrs.erase c) ⋆
            MultiHeapInv rt w.regs w.live ⋆
            lkRtMetaMem rt { w.rm with oomDrops := (BitVec.ofNat 64 w.rm.oomDrops + 1#64).toNat } ⋆
            lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_queued Q ⋆
            LkPersistMem H_persist ⋆ R) m2) :
    (LkZoneCoreInv rt (H_heap.insert c { eo with hdr := { eo.hdr with rc := lkRcStuckSt } })
       Q H_queued extraObjs extraLive 0 ⋆ LkPersistMem H_persist ⋆ R) m2 := by
  let rm1 : LkRtMeta := { w.rm with oomDrops := (BitVec.ofNat 64 w.rm.oomDrops + 1#64).toNat }
  have hdel_eq : lkDelStackMem rm1 Q w.dsRest w.dsCapBytes =
      lkDelStackMem w.rm Q w.dsRest w.dsCapBytes := rfl
  let w1 : LkZoneCoreData rt H_heap Q H_queued extraObjs extraLive 0 := { w with rm := rm1 }
  have hc_mem := (w.domH c).mp ⟨eo, hHc⟩; have hwf_c := w.objWf c eo (Or.inl hHc)
  let eo' : LkHeapObj := { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }
  have hpay_wf' : eo'.pay.Wf eo'.hdr eo'.cap := by
    have h0 := hwf_c.2.2.2.2.2.1
    cases hp : eo.pay <;> rw [hp] at h0 <;> simpa [eo', hp, LkObjPayload.Wf] using h0
  have hcongr := lkHeapObjsMem_congr (w.addrs.erase c) fun q hq =>
    (lkHeapMap_insert_ne H_heap (ne_of_mem_erase_nodup w.nd hq) eo').symm
  let w' : LkZoneCoreData rt (H_heap.insert c eo') Q H_queued extraObjs extraLive 0 :=
    { w1 with
      disjHQ := fun q => by
        by_cases hqc : q = c
        · subst hqc; exact Or.inr ((w.disjHQ q).resolve_left (by simp [hHc]))
        · rw [lkHeapMap_insert_ne _ hqc]; exact w.disjHQ q
      domH := fun q => by
        by_cases hqc : q = c
        · subst hqc; exact ⟨fun _ => hc_mem, fun _ => ⟨eo', lkHeapMap_insert_self _ _ _⟩⟩
        · rw [lkHeapMap_insert_ne _ hqc]; exact w.domH q
      objWf := fun q o hqo => by
        rcases hqo with h1 | h2
        · by_cases hqc : q = c
          · subst hqc; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
            exact ⟨hwf_c.1, hwf_c.2.1, hwf_c.2.2.1, (by decide : lkRcStuckSt ≠ 0#32),
              hwf_c.2.2.2.2.1, hpay_wf', hwf_c.2.2.2.2.2.2⟩
          · rw [lkHeapMap_insert_ne _ hqc] at h1; exact w.objWf q o (Or.inl h1)
        · exact w.objWf q o (Or.inr h2)
      liveDom := fun q => by
        rw [w.liveDom q]; refine or5_congr Iff.rfl Iff.rfl Iff.rfl Iff.rfl ⟨?_, ?_⟩
        · rintro ⟨r, o, lc, hro, hmb⟩; rcases hro with h1 | h2
          · by_cases hrc : r = c
            · subst hrc; rw [hHc, Option.some.injEq] at h1; subst h1
              exact ⟨r, eo', lc, Or.inl (lkHeapMap_insert_self _ _ _), hmb⟩
            · exact ⟨r, o, lc, Or.inl (by rw [lkHeapMap_insert_ne _ hrc]; exact h1), hmb⟩
          · exact ⟨r, o, lc, Or.inr h2, hmb⟩
        · rintro ⟨r, o, lc, hro, hmb⟩; rcases hro with h1 | h2
          · by_cases hrc : r = c
            · subst hrc; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
              exact ⟨r, eo, lc, Or.inl hHc, hmb⟩
            · rw [lkHeapMap_insert_ne _ hrc] at h1; exact ⟨r, o, lc, Or.inl h1, hmb⟩
          · exact ⟨r, o, lc, Or.inr h2, hmb⟩ }
  refine sep_cast (lkZoneCore_pack w' (F := LkPersistMem H_persist ⋆ R) ?_) (by ac_rfl)
  dsimp only [LkZoneCoreData.mem, w', w1]
  rw [hdel_eq, lkHeapObjsMem_split_mem (H_heap.insert c eo') w.nd hc_mem
    (lkHeapMap_insert_self _ c eo')]
  unfold LkHeapObj.atPtr; rw [← hcongr]
  change (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt rm1 ⋆
    lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
    ((cell64 c ({ eo.hdr with rc := lkRcStuckSt } : LeanObjHdr).toWord ⋆ eo.pay.atPtr c eo.cap) ⋆
     lkHeapObjsMem H_heap (w.addrs.erase c)) ⋆
    lkHeapObjsMem H_queued Q ⋆ (LkPersistMem H_persist ⋆ R)) m2
  sep_ac hm2

/-! ## 3. Unconditional OOM-Safe WP Proofs (`lk_dec_child`, `lk_drop_children`, `lk_dec`) -/

public section

/-- Unconditional OOM-safe WP proof for `lk_dec_child` against `lkDecChildUncondSpec`
(zero `minCap` requirement; freezes unpushable last-ref children to `LK_RC_STUCK_ST` on OOM). -/
theorem lk_dec_child_uncond_wp (Γ : Env) (hDelPush : Γ.Has "lk_del_push" lkDelPushSpec) :
    ∀ xs m Qpost X, lkDecChildUncondSpec xs m Qpost X →
      Func.wp Γ lk_dec_child.body xs m Qpost X := by
  dsimp [lk_dec_child]; rintro ⟨rt, c, ⟨⟩⟩ m Qpost X
    ⟨H_heap, H_queued, H_persist, Q, extraObjs, extraLive, R, P,
      hdisjHP, hExMem, hP, hm, hPost⟩
  unfold Func.wp lk_dec_child_body
  by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
  · unfold LkDecChildOomPost at hP; rw [ite_eq_left hskip] at hP
    rcases hskip with rfl | hsc; · sym => fsteps; tactic => exact hPost H_heap Q H_queued _ hP hm
    · have hand := (isTaggedScalar_iff_and1_ne c).mp hsc
      by_cases hc0 : c = 0#64; · subst hc0; exact absurd rfl hand
      · sym => fsteps; tactic => exact hPost H_heap Q H_queued _ hP hm
  · unfold LkDecChildOomPost at hP; rw [ite_eq_right hskip] at hP
    have ⟨hc0, hsc_ne⟩ := not_or.mp hskip
    have hand0 := (isTaggedScalar_false_iff_and1_eq c).mp (Bool.eq_false_iff.mpr hsc_ne)
    cases hPc : H_persist c with
    | some po =>
        rw [hPc] at hP
        have ⟨_, _, hrc0, G, hmG, _⟩ := lkPersistMem_open hPc (sep_cast hm (by ac_rfl) :
          (LkPersistMem H_persist ⋆
            (LkZoneCoreInv rt H_heap Q H_queued extraObjs extraLive 0 ⋆ R)) m)
        change (cell64 c po.hdr.toWord ⋆ G) m at hmG
        have hrc64 : po.hdr.toWord &&& 0xFFFFFFFF#64 = 0#64 := by
          rw [leanObjHdr_toWord_low32]; exact (bv32_setWidth64_eq_zero_iff po.hdr.rc).mpr hrc0
        sym => fsteps; tactic => exact hPost H_heap Q H_queued _ hP hm
    | none =>
        rw [hPc] at hP
        cases hHc : H_heap c with
        | none => rw [hHc] at hP; exact False.elim hP
        | some eo =>
            rw [hHc] at hP; dsimp only at hP
            obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm (by ac_rfl) :
              (LkZoneCoreInv rt H_heap Q H_queued extraObjs extraLive 0 ⋆
                (LkPersistMem H_persist ⋆ R)) m)
            have hc_mem := (w.domH c).mp ⟨eo, hHc⟩; have hwf_c := w.objWf c eo (Or.inl hHc)
            have hlow := leanObjHdr_toWord_low32 eo.hdr
            have htn := FC.bv32_setWidth64_toNat eo.hdr.rc
            have hrc_tn : (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat = eo.hdr.rc.toNat := by
              rw [hlow, htn]
            have hrc_ne0 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0#64 := fun hz => by
              rw [hlow] at hz; exact hwf_c.2.2.2.1 ((bv32_setWidth64_eq_zero_iff eo.hdr.rc).mp hz)
            have hm_c : (cell64 c eo.hdr.toWord ⋆ (eo.pay.atPtr c eo.cap ⋆
                lkHeapObjsMem H_heap (w.addrs.erase c) ⋆ MultiHeapInv rt w.regs w.live ⋆
                lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
                lkHeapObjsMem H_queued Q ⋆ LkPersistMem H_persist ⋆ R)) m := by
              dsimp only [LkZoneCoreData.mem] at hmW
              rw [lkHeapObjsMem_split_mem H_heap w.nd hc_mem hHc] at hmW
              unfold LkHeapObj.atPtr at hmW
              change (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
                lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
                ((cell64 c eo.hdr.toWord ⋆ eo.pay.atPtr c eo.cap) ⋆
                  lkHeapObjsMem H_heap (w.addrs.erase c)) ⋆
                lkHeapObjsMem H_queued Q ⋆ (LkPersistMem H_persist ⋆ R)) m at hmW
              sep_ac hmW
            by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
            · rw [ite_eq_left hlast] at hP; rcases hP with ⟨hP_push, hP_oom⟩
              unfold lkRcIsLastRef lkRcLastMt at hlast
              simp only [Bool.or_eq_true, beq_iff_eq] at hlast
              have hm_pre : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
                  lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
                  (eo.atPtr c ⋆ lkHeapObjsMem H_heap (w.addrs.erase c) ⋆ lkHeapObjsMem H_queued Q ⋆
                   LkPersistMem H_persist ⋆ R)) m := by
                unfold LkHeapObj.atPtr
                change (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
                  lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
                  ((cell64 c eo.hdr.toWord ⋆ eo.pay.atPtr c eo.cap) ⋆
                    lkHeapObjsMem H_heap (w.addrs.erase c) ⋆ lkHeapObjsMem H_queued Q ⋆
                    LkPersistMem H_persist ⋆ R)) m
                sep_ac hm_c
              sym => fsteps_nogrp; ftactic =>
                refine wp_join_group (fun _ m' => m' = m) ?_ ?_
                · intro _J _ m' hm_eq; subst hm_eq; dsimp only [Blocks.get]
                  refine wp_join_group (fun _ m2 =>
                    ∃ H' Q' Hq', P H' Q' Hq' ∧
                      (LkZoneCoreInv rt H' Q' Hq' extraObjs extraLive 0 ⋆
                       LkPersistMem H_persist ⋆ R) m2)
                    (fun _ _ m2 ⟨H', Q', Hq', hP', hm2⟩ => hPost H' Q' Hq' m2 hP' hm2)
                    fun J hJ => ?_
                  apply wp_call_of_spec; apply hDelPush; dsimp only [vals, Arg.val, lkDelPushSpec]
                  refine ⟨w.regs, w.live, w.rm, Q, w.dsRest, w.dsCapBytes,
                    eo.atPtr c ⋆ lkHeapObjsMem H_heap (w.addrs.erase c) ⋆ lkHeapObjsMem H_queued Q ⋆
                    LkPersistMem H_persist ⋆ R, w.delLen, w.delLe, w.cap0, w.capPos, hm_pre, ?_⟩
                  by_cases hq_lt : Q.length < w.rm.delCap
                  · rw [ite_eq_left hq_lt]; intro m1 hm1
                    refine FC.Head.head_wp_cmp_eq rfl rfl
                      ⟨fun ht => absurd ht (by decide), fun _ => hJ () m1
                        ⟨_, _, _, hP_push, lkZoneCore_push_fast_repack w hHc hq_lt hm1⟩⟩
                  · rw [ite_eq_right hq_lt]; intro ok m1 hres
                    rcases hres with ⟨rfl, _, hm1⟩ |
                        ⟨rfl, regs', np, newCap, newCapBytes, dsRest', _, hnc, hnp_ne, _,
                         hnc_le, hnc_fit, hsum', hm1⟩
                    · have hfrz : (eo.hdr.toWord &&& 0xFFFFFFFF00000000#64) |||
                          (0x80010000#64 : BitVec 64) =
                          ({ eo.hdr with rc := lkRcStuckSt } : LeanObjHdr).toWord := by
                        simpa [lkRcStuckSt] using leanObjHdr_withRc_toWord eo.hdr lkRcStuckSt
                      have hm1_c : (cell64 c eo.hdr.toWord ⋆ (eo.pay.atPtr c eo.cap ⋆
                          lkHeapObjsMem H_heap (w.addrs.erase c) ⋆ MultiHeapInv rt w.regs w.live ⋆
                          lkRtMetaMem rt
                            { w.rm with oomDrops := (BitVec.ofNat 64 w.rm.oomDrops + 1#64).toNat } ⋆
                          lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_queued Q ⋆
                          LkPersistMem H_persist ⋆ R)) m1 := by
                        unfold LkHeapObj.atPtr at hm1
                        change (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt _ ⋆
                          lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
                          ((cell64 c eo.hdr.toWord ⋆ eo.pay.atPtr c eo.cap) ⋆
                           lkHeapObjsMem H_heap (w.addrs.erase c) ⋆ lkHeapObjsMem H_queued Q ⋆
                           LkPersistMem H_persist ⋆ R)) m1 at hm1
                        sep_ac hm1
                      clear hm_c hm_pre hm1
                      refine FC.Head.head_wp_cmp_eq rfl rfl
                        ⟨fun _ => FC.Head.head_wp_and rfl rfl
                          (FC.Head.head_wp_zext_lit (by decide) rfl
                            (FC.Head.head_wp_or rfl rfl ?_)),
                         fun hf => absurd hf (by decide)⟩
                      have ⟨hok_st, hm2⟩ := store_cell64
                        ((eo.hdr.toWord &&& 0xFFFFFFFF00000000#64) ||| 0x80010000#64) hm1_c
                      refine ⟨hok_st, hJ () _ ⟨_, _, _, hP_oom, ?_⟩⟩
                      have hm2' : (cell64 c
                          ({ eo.hdr with rc := lkRcStuckSt } : LeanObjHdr).toWord ⋆
                          eo.pay.atPtr c eo.cap ⋆ lkHeapObjsMem H_heap (w.addrs.erase c) ⋆
                          MultiHeapInv rt w.regs w.live ⋆
                          lkRtMetaMem rt
                            { w.rm with oomDrops := (BitVec.ofNat 64 w.rm.oomDrops + 1#64).toNat } ⋆
                          lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_queued Q ⋆
                          LkPersistMem H_persist ⋆ R)
                          (storeMem m1 i64 c
                            ((eo.hdr.toWord &&& 0xFFFFFFFF00000000#64) ||| 0x80010000#64)) := by
                        rw [← hfrz]; sep_ac hm2
                      exact lkZoneCore_oom_freeze_repack w hHc hm2'
                    · refine FC.Head.head_wp_cmp_eq rfl rfl
                        ⟨fun ht => absurd ht (by decide), fun _ => hJ () m1
                          ⟨_, _, _, hP_push,
                            lkZoneCore_push_grow_repack w hHc hExMem hm_pre hnc hnp_ne hnc_le
                              hnc_fit hsum' hm1⟩⟩
                · intro J hJ
                  rcases hlast with hrc1 | hrcM1
                  · have hrc_eq1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 == 1#64) = true := by
                      simp [hlow, hrc1]
                    exact FC.Head.head_wp_cmp_eq rfl rfl
                      ⟨fun _ => hJ () m rfl, fun hf => absurd (hrc_eq1.symm.trans hf) (by decide)⟩
                  · have hrc_ne1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 == 1#64) = false := by
                      simp only [beq_eq_false_iff_ne]
                      intro h1; have htn1 := congrArg BitVec.toNat h1
                      rw [hrc_tn, hrcM1] at htn1; exact absurd htn1 (by decide)
                    have hrc_eqM1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 == 0xFFFFFFFF#64) = true := by
                      simp [hlow, hrcM1]
                    exact FC.Head.head_wp_cmp_eq rfl rfl
                      ⟨fun ht => absurd (ht.symm.trans hrc_ne1) (by decide),
                       fun _ => FC.Head.head_wp_cmp_eq rfl rfl
                         ⟨fun _ => hJ () m rfl,
                          fun hf => absurd (hrc_eqM1.symm.trans hf) (by decide)⟩⟩
            · rw [ite_eq_right hlast] at hP
              have hnotlast : eo.hdr.rc ≠ 1#32 ∧ eo.hdr.rc ≠ 0xFFFFFFFF#32 := by
                unfold lkRcIsLastRef lkRcLastMt at hlast
                simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hlast; exact hlast
              have hrc_ne1 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 1#64 := fun h1 =>
                hnotlast.1 (BitVec.eq_of_toNat_eq (by
                  have := congrArg BitVec.toNat h1; rw [hrc_tn] at this; exact this))
              have hrc_neM1 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0xFFFFFFFF#64 := fun h1 =>
                hnotlast.2 (BitVec.eq_of_toNat_eq (by
                  have := congrArg BitVec.toNat h1; rw [hrc_tn] at this; exact this))
              by_cases hst : eo.hdr.rc.toNat ≤ 0x7FFFFFFF
              · have hgt1 : 1 < eo.hdr.rc.toNat := by
                  have : eo.hdr.rc.toNat ≠ 0 := fun hz => hwf_c.2.2.2.1 (BitVec.eq_of_toNat_eq hz)
                  have : eo.hdr.rc.toNat ≠ 1 := fun h1 => hnotlast.1 (BitVec.eq_of_toNat_eq h1)
                  omega
                have hst_le : (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ 0x7FFFFFFF := by
                  rw [hrc_tn]; exact hst
                have ⟨hstep_hdr, hrc'_ne0, hsub⟩ := lkDecRc1_shared_eq eo.hdr hgt1 (by omega)
                obtain ⟨G, hmG, hRe⟩ := lkZoneCore_update_hdr hHc hrc'_ne0
                  (by rw [hstep_hdr]) (by rw [hstep_hdr]) (sep_cast hm (by ac_rfl) :
                    (LkZoneCoreInv rt H_heap Q H_queued extraObjs extraLive 0 ⋆
                     (LkPersistMem H_persist ⋆ R)) m)
                change (cell64 c eo.hdr.toWord ⋆ G) m at hmG; clear hm_c
                sym => fsteps; tactic =>
                  rename_i m1 hm1
                  have hm1' : (LeanObjHdr.bytesRep.atPtr c (lkDecRc1 eo.hdr) ⋆ G) m1 := by
                    change (cell64 c (lkDecRc1 eo.hdr).toWord ⋆ G) m1
                    rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hsub]; framecalc using hm1
                  refine hPost _ _ _ _ hP ?_
                  rw [show LkHeapMap.decSharedAt H_heap c =
                    LkHeapMap.insert H_heap c { eo with hdr := lkDecRc1 eo.hdr } by
                      simp [LkHeapMap.decSharedAt, hHc]]
                  exact sep_cast (hRe m1 hm1') (by ac_rfl)
              · by_cases hsd : eo.hdr.rc.toNat ≤ 0xA0000000
                · have hst_gt : ¬ ((eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ 0x7FFFFFFF) := by
                    rw [hrc_tn]; exact hst
                  have hsd_le : (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ 0xA0000000 := by
                    rw [hrc_tn]; exact hsd
                  have hnoop : LkHeapMap.decSharedAt H_heap c = H_heap := by
                    unfold LkHeapMap.decSharedAt; rw [hHc]; dsimp only
                    rw [lkDecRc1_stickyDrop_frozen eo.hdr (by omega) (by exact hsd)]
                    exact lkHeapMap_insert_self_eq hHc
                  sym => fsteps; tactic =>
                    exact hPost _ _ _ _ hP (by rw [hnoop]; exact hm)
                · have hst_gt : ¬ ((eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ 0x7FFFFFFF) := by
                    rw [hrc_tn]; exact hst
                  have hsd_gt : ¬ ((eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ 0xA0000000) := by
                    rw [hrc_tn]; exact hsd
                  have hltM1 : eo.hdr.rc.toNat < 0xFFFFFFFF := by
                    have := eo.hdr.rc.isLt
                    have hne : eo.hdr.rc.toNat ≠ 0xFFFFFFFF := fun h1 =>
                      hnotlast.2 (BitVec.eq_of_toNat_eq h1)
                    omega
                  have ⟨hstep_hdr, hrc'_ne0, hadd⟩ :=
                    lkDecRc1_activeMt_eq eo.hdr (by change 0xA0000000 < _; omega) hltM1
                  obtain ⟨G, hmG, hRe⟩ := lkZoneCore_update_hdr hHc hrc'_ne0
                    (by rw [hstep_hdr]) (by rw [hstep_hdr]) (sep_cast hm (by ac_rfl) :
                      (LkZoneCoreInv rt H_heap Q H_queued extraObjs extraLive 0 ⋆
                       (LkPersistMem H_persist ⋆ R)) m)
                  change (cell64 c eo.hdr.toWord ⋆ G) m at hmG; clear hm_c
                  sym => fsteps; tactic =>
                    rename_i m1 hm1
                    have hm1' : (LeanObjHdr.bytesRep.atPtr c (lkDecRc1 eo.hdr) ⋆ G) m1 := by
                      change (cell64 c (lkDecRc1 eo.hdr).toWord ⋆ G) m1
                      rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hadd]; framecalc using hm1
                    refine hPost _ _ _ _ hP ?_
                    rw [show LkHeapMap.decSharedAt H_heap c =
                      LkHeapMap.insert H_heap c { eo with hdr := lkDecRc1 eo.hdr } by
                        simp [LkHeapMap.decSharedAt, hHc]]
                    exact sep_cast (hRe m1 hm1') (by ac_rfl)

end

private theorem lk_drop_children_oom_loop_aux {Γ : Env}
    (hDecChild : Γ.Has "lk_dec_child" lkDecChildUncondSpec)
    {rt base : BitVec 64} {objs : List (BitVec 64)} {nBv : BitVec 64}
    {H_heap H_queued : LkHeapMap} {H_persist : LkPersistMap}
    {Q : List (BitVec 64)} {extraLive : AllocMap}
    {F : Mem 64 → Prop} {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    {Qpost : Post [i64]} {X : XPost} {m : Mem 64}
    (hn : nBv.toNat = objs.length) (hfit : objs.length * 8 < 2 ^ 64)
    (hdisjHP : ∀ p, H_heap p = none ∨ H_persist p = none)
    (hExMem : ∀ q d, extraLive q = some d → ∀ mR, F mR → q ∈ mR)
    (hP : LkDecChildrenOomPost H_persist H_heap Q H_queued objs P)
    (hm : (LkZoneCoreInv rt H_heap Q H_queued 1 extraLive 0 ⋆
           LkPersistMem H_persist ⋆ array64 base objs ⋆ F) m)
    (hDone : ∀ H_heap' Q' H_queued' xs' m', P H_heap' Q' H_queued' → xs'.length = objs.length →
      (LkZoneCoreInv rt H_heap' Q' H_queued' 1 extraLive 0 ⋆
       LkPersistMem H_persist ⋆ array64 base xs' ⋆ F) m' → Qpost (1#64, ()) m') :
    wp Γ Qpost X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p =>
          Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p.fst, Arg.var nBv, ())) fun p1 =>
          Expr.jnz (Arg.var p1.fst)
            (Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p2 =>
             Expr.let_ (Op.mk (.add i64) (Arg.var base, Arg.var p2.fst, ())) fun p3 =>
             Expr.load i64 (Arg.var p3.fst) fun ld =>
             Expr.call (as := [i64, i64]) (bs := [i64]) "lk_dec_child"
               (Arg.var rt, Arg.var ld, ()) fun p4 =>
             Expr.let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p4.fst, Arg.imm 0, ())) fun p5 =>
             Expr.jnz (Arg.var p5.fst)
               (Expr.ret (Arg.imm 0, ()))
               (Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p6 =>
                Expr.let_ (Op.mk (.add i64) (Arg.var base, Arg.var p6.fst, ())) fun p7 =>
                Expr.store (t := i64) (Arg.imm 1) (Arg.var p7.fst)
                  (Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p8 =>
                   Expr.jump Js.fst (Arg.var p8.fst, ()))))
            (Expr.ret (Arg.imm 1, ()))) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())) m := by
  refine wp_while_record (ts := [i64])
    (α := BitVec 64 × List (BitVec 64) × LkHeapMap × List (BitVec 64) × LkHeapMap)
    (fun s => (s.1, ())) (fun s => objs.length - s.1.toNat)
    (fun s => s.1.toNat ≤ objs.length ∧ s.2.1.length = objs.length ∧
      s.2.1.drop s.1.toNat = objs.drop s.1.toNat ∧
      (∀ p, s.2.2.1 p = none ∨ H_persist p = none) ∧
      LkDecChildrenOomPost H_persist s.2.2.1 s.2.2.2.1 s.2.2.2.2 (objs.drop s.1.toNat) P)
    (fun s => LkZoneCoreInv rt s.2.2.1 s.2.2.2.1 s.2.2.2.2 1 extraLive 0 ⋆
      array64 base s.2.1)
    (LkPersistMem H_persist ⋆ F)
    (fun _L hL => hL (0#64, objs, H_heap, Q, H_queued) m
      ⟨Nat.zero_le _, rfl, rfl, hdisjHP, by simpa using hP⟩ (sep_cast hm (by ac_rfl)))
    fun _L ⟨i, xs, Hc, Qc, Hqc⟩ m1 ⟨hi_le, hxs_len, hxs_drop, hdisj_c, hP_c⟩ hm1 ih => ?_
  dsimp only [Blocks.get] at hi_le hxs_len hxs_drop hdisj_c hP_c hm1 ⊢
  by_cases hilt : i.toNat < objs.length
  · have hult : i.ult nBv = true := by unfold BitVec.ult; rw [hn]; simp [hilt]
    have hxsi_eq : xs[i.toNat]'(by omega) = objs[i.toNat]'hilt := by
      have h0 := congrArg (fun l => l[0]?) hxs_drop
      rw [List.getElem?_eq_getElem (by simp [hxs_len]; omega), List.getElem_drop,
        List.getElem?_eq_getElem (by simp; omega), List.getElem_drop, Option.some.injEq] at h0
      simpa using h0
    rw [List.drop_eq_getElem_cons hilt, LkDecChildrenOomPost] at hP_c
    have hP_d := lkDecChildOomPost_disj hdisj_c hP_c
    have hi_mul : base + i * 8#64 = base + BitVec.ofNat 64 (8 * i.toNat) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have hld : loadVal m1 i64 (base + i * 8#64) = some objs[i.toNat] := by
      rw [hi_mul, ← hxsi_eq]; exact loadVal_array64 (by omega) (sep_cast hm1 (by ac_rfl) :
        (array64 base xs ⋆ (LkZoneCoreInv rt Hc Qc Hqc 1 extraLive 0 ⋆
          LkPersistMem H_persist ⋆ F)) m1)
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    refine FC.Head.head_wp_cmp_ult rfl rfl
      ⟨fun _ => ?_, fun hf => absurd (hult.symm.trans hf) (by decide)⟩
    refine FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨objs[i.toNat], hld, ?_⟩)
    apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildUncondSpec]
    refine ⟨Hc, Hqc, H_persist, Qc, 1, extraLive, array64 base xs ⋆ F,
      fun H1 Q1 Hq1 => (∀ p, H1 p = none ∨ H_persist p = none) ∧
        LkDecChildrenOomPost H_persist H1 Q1 Hq1 (objs.drop (i.toNat + 1)) P,
      hdisj_c, fun q d hqd mR hmR => sep_mem_of_left (sep_cast hmR (sep_comm _ _)) (hExMem q d hqd),
      hP_d, sep_cast hm1 (by ac_rfl), fun H1 Q1 Hq1 m2 ⟨hdisj1, hP1⟩ hm2 =>
        FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩⟩
    refine FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ?_)
    have hst := store_array64 (a := base) (xs := xs) (i := i.toNat) 1#64 (by omega)
      (sep_cast hm2 (by ac_rfl) : (array64 base xs ⋆
        (LkZoneCoreInv rt H1 Q1 Hq1 1 extraLive 0 ⋆ LkPersistMem H_persist ⋆ F)) m2)
    refine ⟨by change storeOk m2 i64 (base + i * 8#64); rw [hi_mul]; exact hst.1,
      FC.Head.head_wp_add rfl rfl ?_⟩
    have hdrop1 : (xs.set i.toNat 1#64).drop (i.toNat + 1) = objs.drop (i.toNat + 1) := by
      rw [list_drop_set_eq, show i.toNat + 1 = i.toNat + 1 from rfl,
        ← List.drop_drop, hxs_drop, List.drop_drop]
    refine ih (i + 1#64, xs.set i.toNat 1#64, H1, Q1, Hq1) _ (by dsimp only; rw [hi1]; omega)
      ⟨by dsimp only; rw [hi1]; omega, by simp [hxs_len], by dsimp only; rw [hi1]; exact hdrop1,
       hdisj1, by dsimp only; rw [hi1]; exact hP1⟩ ?_
    change (LkZoneCoreInv rt H1 Q1 Hq1 1 extraLive 0 ⋆ array64 base (xs.set i.toNat 1#64) ⋆
      (LkPersistMem H_persist ⋆ F)) (storeMem m2 i64 (base + i * 8#64) 1#64)
    rw [hi_mul]; sep_ac hst.2
  · have hult : i.ult nBv = false := by unfold BitVec.ult; rw [hn]; simp [hilt]
    rw [show i.toNat = objs.length by omega, List.drop_length, LkDecChildrenOomPost] at hP_c
    exact FC.Head.head_wp_cmp_ult rfl rfl ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
      fun _ => hDone Hc Qc Hqc xs m1 hP_c hxs_len (sep_cast hm1 (by ac_rfl))⟩

public section

/-- Unconditional OOM-safe WP proof for `lk_drop_children` across all 11 upstream `lean.h` payload
tags (zero `minCap` requirement; always returns `1#64`). -/
theorem lk_drop_children_uncond_wp (Γ : Env)
    (hDecChild : Γ.Has "lk_dec_child" lkDecChildUncondSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDropChildrenUncondSpec xs m Qpost X →
      Func.wp Γ lk_drop_children.body xs m Qpost X := by
  dsimp [lk_drop_children]; rintro ⟨rt, cur, ⟨⟩⟩ m Qpost X
    ⟨o_cur, H_heap, H_queued, H_persist, Q, R, P, hdisjHP, hwf, hmpzNe, hP, hm, hPost⟩
  unfold Func.wp lk_drop_children_body
  have htag_eq :
      (o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64 = o_cur.hdr.tag.setWidth 64 := by
    change (o_cur.hdr.toWord >>> (56 : Nat)) &&& 255#64 = _; exact leanObjHdr_toWord_tag o_cur.hdr
  have htag_tn :
      ((o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64).toNat = o_cur.hdr.tag.toNat := by
    rw [htag_eq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := o_cur.hdr.tag.isLt; omega)]
  have htag_bv : (o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64 =
      BitVec.ofNat 64 o_cur.hdr.tag.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [htag_tn, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := o_cur.hdr.tag.isLt; omega)]
  have hm_hdr : (cell64 cur o_cur.hdr.toWord ⋆ (o_cur.pay.atPtr cur o_cur.cap ⋆
      LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtraLiveOfObj cur o_cur) 0 ⋆
      LkPersistMem H_persist ⋆ R)) m := by
    change (LkZoneCoreInv rt H_heap Q H_queued 1 _ 0 ⋆
      (cell64 cur o_cur.hdr.toWord ⋆ o_cur.pay.atPtr cur o_cur.cap) ⋆
      LkPersistMem H_persist ⋆ R) m at hm; sep_ac hm
  unfold LkHeapObj.atPtr at hm
  cases hpay : o_cur.pay with
  | ctor objs scalars =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveOfObj cur o_cur = lkSingleExtra cur o_cur.cap by
        simp [lkExtraLiveOfObj, lkSingleExtra, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_le, hoth_eq, hobj_le, hcap_le, hcap_fit⟩
      unfold lkMaxCtorTag at htag_le
      have hoth_tn : ((o_cur.hdr.toWord >>> (48 : BitVec 64)) &&& 255#64).toNat = objs.length := by
        have h1 :
            (o_cur.hdr.toWord >>> (48 : BitVec 64)) &&& 255#64 = o_cur.hdr.other.setWidth 64 := by
          change (o_cur.hdr.toWord >>> (48 : Nat)) &&& 255#64 = _
          exact leanObjHdr_toWord_other o_cur.hdr
        rw [h1, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by have := o_cur.hdr.other.isLt; omega), hoth_eq]
      sym => fsteps_nogrp; ftactic =>
        refine lk_drop_children_oom_loop_aux
          (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
            bytes (cur + BitVec.ofNat 64 (8 + objs.length * 8)) scalars ⋆
            region (cur + BitVec.ofNat 64 (8 + objs.length * 8 + scalars.length))
              (o_cur.cap - (8 + objs.length * 8 + scalars.length)) ⋆ R)
          hDecChild hoth_tn (by omega) hdisjHP
          (lkSingleExtra_mem_of_pred fun _ h =>
            sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
              sep_mem_of_left h (fun _ => cell64_mem_base)))) hP
          (by unfold LkObjPayload.atPtr at hm; dsimp only at hm; sep_ac hm)
          fun H' Q' Hq' xs' m' hP' hxl hm' =>
          hPost H' Q' Hq' m' hP' (lk_drop_finish_pay (pay := .ctor xs' scalars)
            (by simpa [LkObjPayload.Wf, hxl] using hwf0) rfl
            (by unfold LkObjPayload.atPtr; dsimp only; rw [hxl]; sep_ac hm'))
  | array arrCap elems =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveOfObj cur o_cur = lkSingleExtra cur o_cur.cap by
        simp [lkExtraLiveOfObj, lkSingleExtra, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, helems_le, hcap_le, hcap_fit⟩
      unfold lkTagArray at htag_eq2
      have hlen_tn : (BitVec.ofNat 64 elems.length).toNat = elems.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
      sym => fsteps_nogrp; ftactic =>
        refine ⟨BitVec.ofNat 64 elems.length, loadVal_cell64 (sep_cast hm (by ac_rfl) :
          (cell64 (cur + 8#64) (BitVec.ofNat 64 elems.length) ⋆
            (LkZoneCoreInv rt H_heap Q H_queued 1 (lkSingleExtra cur o_cur.cap) 0 ⋆
             LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
             cell64 (cur + 16#64) (BitVec.ofNat 64 arrCap) ⋆
             array64 (cur + 24#64) elems ⋆ region (cur + BitVec.ofNat 64 (24 + elems.length * 8))
               (o_cur.cap - (24 + elems.length * 8)) ⋆ LkPersistMem H_persist ⋆ R)) m),
          FC.Head.head_wp_add rfl rfl ?_⟩
        dsimp only [Arg.val]
        refine lk_drop_children_oom_loop_aux
          (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
            cell64 (cur + 8#64) (BitVec.ofNat 64 elems.length) ⋆
            cell64 (cur + 16#64) (BitVec.ofNat 64 arrCap) ⋆
            region (cur + BitVec.ofNat 64 (24 + elems.length * 8))
              (o_cur.cap - (24 + elems.length * 8)) ⋆ R)
          hDecChild hlen_tn (by omega) hdisjHP
          (lkSingleExtra_mem_of_pred fun _ h =>
            sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
              sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base))))) hP
          (by sep_ac hm)
          fun H' Q' Hq' xs' m' hP' hxl hm' =>
          hPost H' Q' Hq' m' hP' (lk_drop_finish_pay (pay := .array arrCap xs')
            (by simpa [LkObjPayload.Wf, hxl] using hwf0) rfl
            (by unfold LkObjPayload.atPtr; dsimp only; rw [hxl]; sep_ac hm'))
  | closure funPtr arity numFixed pad objs =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveOfObj cur o_cur = lkSingleExtra cur o_cur.cap by
        simp [lkExtraLiveOfObj, lkSingleExtra, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hnf_eq, hnf_lt, hcap_le, hcap_fit⟩
      unfold lkTagClosure at htag_eq2
      have hnf_tn : (numFixed.setWidth 64).toNat = objs.length := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := numFixed.isLt; omega), hnf_eq]
      unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
      sym => fsteps_nogrp; ftactic =>
        refine ⟨numFixed, loadVal_cell (t := i16) (by decide) (sep_cast hm (by ac_rfl) :
          (cell (t := i16) (cur + 18#64) numFixed ⋆
            (LkZoneCoreInv rt H_heap Q H_queued 1 (lkSingleExtra cur o_cur.cap) 0 ⋆
             LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) funPtr ⋆
             cell (t := i16) (cur + 16#64) arity ⋆ cell (t := i32) (cur + 20#64) pad ⋆
             array64 (cur + 24#64) objs ⋆ region (cur + BitVec.ofNat 64 (24 + objs.length * 8))
               (o_cur.cap - (24 + objs.length * 8)) ⋆ LkPersistMem H_persist ⋆ R)) m), ?_⟩
        sym => fsteps_nogrp; ftactic =>
          refine lk_drop_children_oom_loop_aux
            (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) funPtr ⋆
              cell (t := i16) (cur + 16#64) arity ⋆ cell (t := i16) (cur + 18#64) numFixed ⋆
              cell (t := i32) (cur + 20#64) pad ⋆
              region (cur + BitVec.ofNat 64 (24 + objs.length * 8))
                (o_cur.cap - (24 + objs.length * 8)) ⋆ R)
            hDecChild hnf_tn (by have := numFixed.isLt; omega) hdisjHP
            (lkSingleExtra_mem_of_pred fun _ h =>
              sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
                sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
                  sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base)))))))
            hP (by sep_ac hm) fun H' Q' Hq' xs' m' hP' hxl hm' =>
            hPost H' Q' Hq' m' hP'
              (lk_drop_finish_pay (pay := .closure funPtr arity numFixed pad xs')
              (by simpa [LkObjPayload.Wf, hxl] using hwf0) rfl
              (by unfold LkObjPayload.atPtr; dsimp only; rw [hxl]; sep_ac hm'))
  | thunk val cls =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveOfObj cur o_cur = lkSingleExtra cur o_cur.cap by
        simp [lkExtraLiveOfObj, lkSingleExtra, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit⟩; unfold lkTagThunk at htag_eq2
      simp only [LkObjPayload.children, LkDecChildrenOomPost] at hP
      have hP1 := lkDecChildOomPost_disj hdisjHP hP
      unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
      sym => fsteps; ftactic =>
        refine ⟨val, loadVal_cell64 (sep_cast hm_hdr (by ac_rfl) :
          (cell64 (cur + 8#64) val ⋆
          (cell64 cur o_cur.hdr.toWord ⋆ cell64 (cur + 16#64) cls ⋆
           region (cur + 24#64) (o_cur.cap - 24) ⋆ LkZoneCoreInv rt H_heap Q H_queued 1
             (lkSingleExtra cur o_cur.cap) 0 ⋆ LkPersistMem H_persist ⋆ R)) m), ?_⟩
        apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildUncondSpec]
        refine ⟨H_heap, H_queued, H_persist, Q, 1, lkSingleExtra cur o_cur.cap,
          LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) val ⋆
          cell64 (cur + 16#64) cls ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆ R,
          fun H1 Q1 Hq1 => (∀ p, H1 p = none ∨ H_persist p = none) ∧
            LkDecChildOomPost H1 Hq1 H_persist Q1 cls P,
          hdisjHP,
          lkSingleExtra_mem_of_pred (fun _ h =>
            sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
              sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base))))),
          hP1, by sep_ac hm,
          fun H1 Q1 Hq1 m1 ⟨hdisj1, hP2⟩ hm1 => ?_⟩
        sym => fsteps; ftactic =>
          rename_i m1' hm1'
          apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildUncondSpec]
          refine ⟨H1, Hq1, H_persist, Q1, 1, lkSingleExtra cur o_cur.cap,
            LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) 1#64 ⋆
            cell64 (cur + 16#64) cls ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆ R,
            P, hdisj1,
            lkSingleExtra_mem_of_pred (fun _ h =>
              sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
                sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base))))),
            hP2, by sep_ac hm1',
            fun H2 Q2 Hq2 m2 hP3 hm2 => ?_⟩
          sym => fsteps; tactic =>
            rename_i m2' hm2'
            exact hPost H2 Q2 Hq2 m2' hP3 (lk_drop_finish_pay (pay := .thunk 1#64 1#64) hwf0 rfl
              (by unfold LkObjPayload.atPtr; dsimp only; sep_ac hm2'))
  | task val imp =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveOfObj cur o_cur = lkSingleExtra cur o_cur.cap by
        simp [lkExtraLiveOfObj, lkSingleExtra, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit⟩; unfold lkTagTask at htag_eq2
      simp only [LkObjPayload.children, LkDecChildrenOomPost] at hP
      unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
      sym => fsteps; ftactic =>
        refine ⟨val, loadVal_cell64 (sep_cast hm_hdr (by ac_rfl) : (cell64 (cur + 8#64) val ⋆
          (cell64 cur o_cur.hdr.toWord ⋆ cell64 (cur + 16#64) imp ⋆
           region (cur + 24#64) (o_cur.cap - 24) ⋆
           LkZoneCoreInv rt H_heap Q H_queued 1 (lkSingleExtra cur o_cur.cap) 0 ⋆
           LkPersistMem H_persist ⋆ R)) m), ?_⟩
        apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildUncondSpec]
        refine ⟨H_heap, H_queued, H_persist, Q, 1, lkSingleExtra cur o_cur.cap,
          LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) val ⋆
          cell64 (cur + 16#64) imp ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆ R,
          P, hdisjHP,
          lkSingleExtra_mem_of_pred (fun _ h =>
            sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
              sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base))))),
          hP, by sep_ac hm,
          fun H1 Q1 Hq1 m1 hP1 hm1 => ?_⟩
        sym => fsteps; tactic =>
          rename_i m1' hm1'
          exact hPost H1 Q1 Hq1 m1' hP1 (lk_drop_finish_pay (pay := .task 1#64 imp) hwf0 rfl
            (by unfold LkObjPayload.atPtr; dsimp only; sep_ac hm1'))
  | ref val | promise val =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveOfObj cur o_cur = lkSingleExtra cur o_cur.cap by
        simp [lkExtraLiveOfObj, lkSingleExtra, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit⟩
      try unfold lkTagRef at htag_eq2
      try unfold lkTagPromise at htag_eq2
      simp only [LkObjPayload.children, LkDecChildrenOomPost] at hP
      unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
      sym => fsteps; ftactic =>
        refine ⟨val, loadVal_cell64 (sep_cast hm_hdr (by ac_rfl) : (cell64 (cur + 8#64) val ⋆
          (cell64 cur o_cur.hdr.toWord ⋆ region (cur + 16#64) (o_cur.cap - 16) ⋆
           LkZoneCoreInv rt H_heap Q H_queued 1 (lkSingleExtra cur o_cur.cap) 0 ⋆
           LkPersistMem H_persist ⋆ R)) m), ?_⟩
        apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildUncondSpec]
        refine ⟨H_heap, H_queued, H_persist, Q, 1, lkSingleExtra cur o_cur.cap,
          LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) val ⋆
          region (cur + 16#64) (o_cur.cap - 16) ⋆ R,
          P, hdisjHP,
          lkSingleExtra_mem_of_pred (fun _ h =>
            sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
              sep_mem_of_left h (fun _ => cell64_mem_base)))),
          hP, by sep_ac hm,
          fun H1 Q1 Hq1 m1 hP1 hm1 => ?_⟩
        sym => fsteps; tactic =>
          rename_i m1' hm1'
          first
          | exact hPost H1 Q1 Hq1 m1' hP1 (lk_drop_finish_pay (pay := .ref 1#64) hwf0 rfl
              (by unfold LkObjPayload.atPtr; dsimp only; sep_ac hm1'))
          | exact hPost H1 Q1 Hq1 m1' hP1 (lk_drop_finish_pay (pay := .promise 1#64) hwf0 rfl
              (by unfold LkObjPayload.atPtr; dsimp only; sep_ac hm1'))
  | mpz mpAlloc mpSize mpD limbs limbCap =>
      rw [hpay] at hwf hP hm
      rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit, _, hmpNe⟩; unfold lkTagMpz at htag_eq2
      simp only [LkObjPayload.children, LkDecChildrenOomPost] at hP
      exact lk_drop_children_mpz_aux hFree hpay htag_eq2 hcap_le hcap_fit hmpNe hmpzNe htag_tn
        htag_bv hm (fun m' hm' => hPost H_heap Q H_queued m' hP hm')
  | sarray _ _ _ | string _ _ _ _ | external _ _ =>
      have hno : o_cur.pay.mpzBuf? = none := by simp [hpay, LkObjPayload.mpzBuf?]
      rw [show lkExtraLiveOfObj cur o_cur = lkSingleExtra cur o_cur.cap by
        simp [lkExtraLiveOfObj, lkSingleExtra, hno]] at hm
      have htag_leaf : 247 < o_cur.hdr.tag.toNat ∧ o_cur.hdr.tag.toNat ≠ 250 ∧
          o_cur.hdr.tag.toNat ≠ 251 ∧ o_cur.hdr.tag.toNat ≠ 252 ∧ o_cur.hdr.tag.toNat ≠ 253 := by
        have ht := hwf; rw [hpay] at ht; have h1 := ht.1
        first
        | (unfold lkTagSArray at h1; omega)
        | (unfold lkTagString at h1; omega)
        | (unfold lkTagExternal at h1; omega)
      rw [hpay] at hP; simp only [LkObjPayload.children, LkDecChildrenOomPost] at hP
      exact lk_drop_children_leaf_aux hwf hno htag_leaf.1 htag_leaf.2.1 htag_leaf.2.2.1
        htag_leaf.2.2.2.1 htag_leaf.2.2.2.2 htag_tn hm
        (fun m' hm' => hPost H_heap Q H_queued m' hP hm')

/-- Unconditional OOM-safe iterative `del_stack` drop proof for `lk_dec` with ZERO `LkHasDelCap`
precondition: handles dynamic `del_stack` growth and sticky-freeze OOM fallback, drains
`del_stack` completely (`del_len = 0`), preserves `LkTwoZoneInv`, and returns `1#32`. -/
theorem lk_dec_twoZone_uncond_drop_wp (Γ : Env)
    (hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenUncondSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (rt p : BitVec 64) (eo : LkHeapObj) (H_heap : LkHeapMap) (H_persist : LkPersistMap)
    (steps0 : Nat) (PostH : LkHeapMap → Prop) (F : Mem 64 → Prop)
    (m : Mem 64) (Qpost : Post [i32]) (X : XPost)
    (hHp : H_heap p = some eo) (hlast : lkRcIsLastRef eo.hdr.rc = true)
    (hdrop : LkWorklistDropOomSafe H_persist PostH steps0 p eo (H_heap.erase p) [] LkHeapMap.empty)
    (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m)
    (hQ : ∀ H_heap' m', PostH H_heap' → (LkTwoZoneInv rt H_heap' H_persist ⋆ F) m' →
      Qpost (1#32, ()) m') :
    Func.wp Γ lk_dec.body (rt, p, ()) m Qpost X := by
  rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (lkHeapZoneInv_to_core (sep_cast hm1 (by ac_rfl) :
    (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m)
    (LkTwoZoneInv.hasDelCap_zero hm))
  have hp_mem := (w.domH p).mp ⟨eo, hHp⟩; have hwf_p := w.objWf p eo (Or.inl hHp)
  have hand0 := (isTaggedScalar_false_iff_and1_eq p).mp hwf_p.2.1; have hp_ne0 := hwf_p.1
  have hlow := leanObjHdr_toWord_low32 eo.hdr
  have hrc_tn : (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat = eo.hdr.rc.toNat := by
    rw [hlow, FC.bv32_setWidth64_toNat]
  have hrc_ne0 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0#64 := fun hz => by
    rw [hlow] at hz; exact hwf_p.2.2.2.1 ((bv32_setWidth64_eq_zero_iff eo.hdr.rc).mp hz)
  have hlen_er : (w.addrs.erase p).length + 1 = w.addrs.length := by
    rw [List.length_erase_of_mem hp_mem]; have := List.length_pos_of_mem hp_mem; omega
  have hcongr0 := lkHeapObjsMem_congr (w.addrs.erase p) fun q hq =>
    (lkHeapMap_erase_ne H_heap (ne_of_mem_erase_nodup w.nd hq)).symm
  let w0 : LkZoneCoreData rt (H_heap.erase p) [] LkHeapMap.empty 1 (lkExtraLiveOfObj p eo) 0 :=
    { w with
      addrs := w.addrs.erase p, nd := List.Nodup.erase p w.nd, disjHQ := fun _ => Or.inr rfl,
      hMinCap := Nat.zero_le _,
      domH := fun q => by
        by_cases hqp : q = p
        · subst hqp
          exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
            fun h => absurd h (List.Nodup.not_mem_erase w.nd)⟩
        · simp only [lkHeapMap_erase_ne _ hqp, List.mem_erase_of_ne hqp]; exact w.domH q,
      liveObjs := by have := w.liveObjs; simp at this ⊢; omega,
      extra := fun q c hqc => lkExtraLiveOfObj_live hwf_p.2.2.2.2.1
        (fun d l h => (hwf_p.2.2.2.2.2.2 d l h).2.2) hqc,
      objWf := fun q o hqo => by
        rcases hqo with h1 | h2
        · by_cases hqp : q = p; · subst hqp; simp [LkHeapMap.erase] at h1
          · rw [lkHeapMap_erase_ne _ hqp] at h1; exact w.objWf q o (Or.inl h1)
        · exact w.objWf q o (Or.inr h2),
      liveDom := fun q => by
        rw [w.liveDom q]; simp only [AllocMap.empty, reduceCtorEq, exists_false]
        exact lkZone_pop_live_iff (fun r => by
          by_cases hrp : r = p; · subst hrp; simp [hp_mem]
          · simp [List.mem_erase_of_ne hrp, hrp]) hHp }
  have hm_loop0 : ((LkZoneCoreInv rt (H_heap.erase p) [] LkHeapMap.empty 1
      (lkExtraLiveOfObj p eo) 0 ⋆ eo.atPtr p) ⋆ (LkPersistMem H_persist ⋆ F)) m := by
    refine sep_cast
      (lkZoneCore_pack w0 (F := eo.atPtr p ⋆ LkPersistMem H_persist ⋆ F) ?_) (by ac_rfl)
    dsimp only [LkZoneCoreData.mem, w0] at hmW ⊢
    rw [lkHeapObjsMem_split_mem H_heap w.nd hp_mem hHp, hcongr0] at hmW; sep_ac hmW
  have hm_c0 : (cell64 p eo.hdr.toWord ⋆ (eo.pay.atPtr p eo.cap ⋆
      LkZoneCoreInv rt (H_heap.erase p) [] LkHeapMap.empty 1 (lkExtraLiveOfObj p eo) 0 ⋆
      LkPersistMem H_persist ⋆ F)) m := by
    change ((LkZoneCoreInv rt _ [] _ 1 _ 0 ⋆
      (cell64 p eo.hdr.toWord ⋆ eo.pay.atPtr p eo.cap)) ⋆
      (LkPersistMem H_persist ⋆ F)) m at hm_loop0
    sep_ac hm_loop0
  clear hmW w0; dsimp [lk_dec]; unfold Func.wp lk_dec_body
  have hrc_cases : eo.hdr.toWord &&& 0xFFFFFFFF#64 = 1#64 ∨
      (eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 1#64 ∧
       eo.hdr.toWord &&& 0xFFFFFFFF#64 = 0xFFFFFFFF#64) := by
    unfold lkRcIsLastRef lkRcLastMt at hlast
    simp only [Bool.or_eq_true, beq_iff_eq] at hlast
    rcases hlast with h1 | hM1
    · left; rw [hlow, h1]; rfl
    · right; refine ⟨fun h => by
        have htn := congrArg BitVec.toNat h; rw [hrc_tn, hM1] at htn
        exact absurd htn (by decide),
        by rw [hlow, hM1]; rfl⟩
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun _ m' => m' = m) ?_ ?_
    · intro _J _ m' rfl
      refine wp_while_record (ts := [i64])
        (α := Nat × BitVec 64 × LkHeapObj × LkHeapMap × List (BitVec 64) × LkHeapMap)
        (fun s => (s.2.1, ())) (fun s => s.1)
        (fun s => s.2.1 ≠ 0#64 ∧ isTaggedScalar s.2.1 = false ∧
          s.2.2.1.pay.Wf s.2.2.1.hdr s.2.2.1.cap ∧
          (∀ mpD lc, s.2.2.1.pay.mpzBuf? = some (mpD, lc) → mpD ≠ 0#64 ∧ mpD ≠ s.2.1) ∧
          (∀ q, s.2.2.2.1 q = none ∨ H_persist q = none) ∧
          LkWorklistDropOomSafe H_persist PostH s.1 s.2.1 s.2.2.1
            s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2)
        (fun s => LkZoneCoreInv rt s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 1
          (lkExtraLiveOfObj s.2.1 s.2.2.1) 0 ⋆ s.2.2.1.atPtr s.2.1)
        (LkPersistMem H_persist ⋆ F)
        (fun _L hL => hL (steps0, p, eo, LkHeapMap.erase H_heap p, [], LkHeapMap.empty) m'
          ⟨hp_ne0, hwf_p.2.1, hwf_p.2.2.2.2.2.1,
           fun d l hdl => ⟨(hwf_p.2.2.2.2.2.2 d l hdl).1, (hwf_p.2.2.2.2.2.2 d l hdl).2.1⟩,
           fun q => by dsimp only; by_cases hqp : q = p
                       · subst hqp; exact Or.inl (lkHeapMap_erase_self _ _)
                       · rw [lkHeapMap_erase_ne _ hqp]; exact hdisjHP q,
           hdrop⟩ hm_loop0)
        fun _L ⟨steps, cur, o_cur, Hc, Qc, Hqc⟩ m1
          ⟨hcur_ne, hcur_sc, hcur_wf, hcur_mpz, hdisj_c, hdrop_c⟩ hm1 ih => ?_
      dsimp only [Blocks.get] at hcur_ne hcur_sc hcur_wf hcur_mpz hdisj_c hdrop_c hm1 ⊢
      have hcur_cap_ge : 8 ≤ o_cur.cap ∧ o_cur.cap ≤ 2 ^ 64 := by
        cases hp : o_cur.pay <;> rw [hp] at hcur_wf <;> unfold LkObjPayload.Wf at hcur_wf <;> omega
      let Pnext : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop := fun H1 Q1 Hq1 =>
        (∀ q, H1 q = none ∨ H_persist q = none) ∧
        ((Q1 = [] ∧ Hq1 = LkHeapMap.empty ∧ PostH H1) ∨
         (∃ k Q1' nxt o_nxt, steps = k + 1 ∧ Q1 = Q1' ++ [nxt] ∧ Hq1 nxt = some o_nxt ∧
           LkWorklistDropOomSafe H_persist PostH k nxt o_nxt H1 Q1' (Hq1.erase nxt)))
      have hPnext : LkDecChildrenOomPost H_persist Hc Qc Hqc o_cur.pay.children Pnext := by
        cases steps with
        | zero =>
            exact lkDecChildrenOomPost_mono (lkDecChildrenOomPost_disj hdisj_c hdrop_c)
              fun _ _ _ ⟨hd, hdone⟩ => ⟨hd, Or.inl hdone⟩
        | succ k =>
            exact lkDecChildrenOomPost_mono (lkDecChildrenOomPost_disj hdisj_c hdrop_c)
              fun _ _ _ ⟨hd, hbr⟩ => ⟨hd, hbr.elim Or.inl
                (fun ⟨Q1', nxt, o_nxt, hq, hnq, hn⟩ =>
                  Or.inr ⟨k, Q1', nxt, o_nxt, rfl, hq, hnq, hn⟩)⟩
      refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      apply wp_call_of_spec; apply hDropChildren
      dsimp only [vals, Arg.val, lkDropChildrenUncondSpec]
      refine ⟨o_cur, Hc, Hqc, H_persist, Qc, F, Pnext, hdisj_c, hcur_wf, hcur_mpz, hPnext,
        sep_cast hm1 (by ac_rfl), fun H1 Q1 Hq1 m2 ⟨hdisj1, hbranch⟩ hm2 => ?_⟩
      refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
      obtain ⟨w2, hmW2⟩ := lkZoneCore_unpack (sep_cast hm2 (by ac_rfl) :
        (LkZoneCoreInv rt H1 Q1 Hq1 1 (lkSingleExtra cur o_cur.cap) 0 ⋆
         (LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ region (cur + 8#64) (o_cur.cap - 8) ⋆
          LkPersistMem H_persist ⋆ F)) m2)
      have hlive_cur : w2.live cur = some o_cur.cap :=
        w2.extra cur o_cur.cap (AllocMap.insert_self _ _ _)
      have hm2_c : (cell64 cur o_cur.hdr.toWord ⋆ (region (cur + 8#64) (o_cur.cap - 8) ⋆
          w2.mem ⋆ LkPersistMem H_persist ⋆ F)) m2 := by
        change (w2.mem ⋆ (cell64 cur o_cur.hdr.toWord ⋆ region (cur + 8#64) (o_cur.cap - 8) ⋆
          LkPersistMem H_persist ⋆ F)) m2 at hmW2
        sep_ac hmW2
      have ⟨hok_st, hm3⟩ := store_cell64 0#64 hm2_c; refine ⟨hok_st, ?_⟩
      have hm3_reg : (region cur o_cur.cap ⋆ w2.mem ⋆ LkPersistMem H_persist ⋆ F)
          (storeMem m2 i64 cur 0#64) := by
        have h2 : ((region cur 8 ⋆ region (cur + 8#64) (o_cur.cap - 8)) ⋆
            (w2.mem ⋆ LkPersistMem H_persist ⋆ F)) _ :=
          sep_cast (sep_mono (P' := region cur 8) (fun _ => cell64_to_region8) hm3) (by ac_rfl)
        rw [region_merge_off (n := o_cur.cap) rfl
          (by have := hcur_cap_ge.1; omega) hcur_cap_ge.2] at h2
        sep_ac h2
      have hdisj_cur := lkZoneCore_disjoint_of_region (p := cur) (cap := o_cur.cap)
        (F := LkPersistMem H_persist ⋆ F) w2 (by have := hcur_cap_ge.1; omega)
        (sep_cast hm3_reg (by ac_rfl))
      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
      refine ⟨w2.regs, w2.live,
        lkRtMetaMem rt w2.rm ⋆ lkDelStackMem w2.rm Q1 w2.dsRest w2.dsCapBytes ⋆
        lkHeapObjsMem H1 w2.addrs ⋆ lkHeapObjsMem Hq1 Q1 ⋆ LkPersistMem H_persist ⋆ F, ?_⟩
      rw [ite_eq_right hcur_ne]
      refine ⟨o_cur.cap, hlive_cur, by dsimp only [LkZoneCoreData.mem] at hm3_reg; sep_ac hm3_reg,
        fun regs3 m4 _ hm4 => ?_⟩
      rcases hbranch with ⟨rfl, rfl, hPostH1⟩ | ⟨k, Q1', nxt, o_nxt, rfl, rfl, hHq1_nxt, hnext⟩
      · unfold lkRtMetaMem at hm4
        have hdel0 : BitVec.ofNat 64 w2.rm.delLen = 0#64 := by rw [w2.delLen]; rfl
        rw [hdel0] at hm4
        have hlo_sub :
            BitVec.ofNat 64 w2.rm.liveObjs - 1#64 = BitVec.ofNat 64 (w2.addrs.length + 0) := by
          rw [w2.liveObjs, List.length_nil, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ 1#64
        sym => fsteps; tactic =>
          rename_i m5 hm5; let rm3 := { w2.rm with liveObjs := w2.addrs.length + 0 }
          have hcore5 := lkZoneCore_erase_extra (rm' := rm3) w2 w2.delLen w2.delLe w2.hMinCap
            rfl ⟨rfl, rfl⟩ (fun _ _ h => by simp [AllocMap.empty] at h) hdisj_cur (by
              unfold lkRtMetaMem lkDelStackMem; dsimp only [rm3]; rw [← hlo_sub, hdel0]
              sep_ac hm5 :
              ((MultiHeapInv rt regs3 (AllocMap.erase w2.live cur) ⋆ lkRtMetaMem rt rm3 ⋆
                lkDelStackMem rm3 [] w2.dsRest w2.dsCapBytes ⋆ lkHeapObjsMem H1 w2.addrs ⋆
                lkHeapObjsMem LkHeapMap.empty []) ⋆ (LkPersistMem H_persist ⋆ F)) m5)
          exact hQ H1 m5 hPostH1
            (sep_pure_l.mpr ⟨hdisj1, sep_cast (lkCore_to_heapZoneInv hcore5) (by ac_rfl)⟩)
      · have hcap_pos : 0 < w2.rm.delCap := by
          have := w2.delLen; have := w2.delLe; simp at *; omega
        have ⟨hds_ne, hds_live, hds_le, hds_fit, hds_sum⟩ := w2.capPos hcap_pos
        have hrem_ne0 : BitVec.ofNat 64 w2.rm.delLen ≠ 0#64 := fun hz => by
          have h1 := congrArg BitVec.toNat hz
          rw [w2.delLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hds_sum ⊢; omega)] at h1
          simp at h1
        have hrem_sub : BitVec.ofNat 64 w2.rm.delLen - 1#64 = BitVec.ofNat 64 Q1'.length := by
          rw [w2.delLen, List.length_append, List.length_singleton, BitVec.ofNat_add]
          exact BitVec.add_sub_cancel _ 1#64
        have hq1_idx : Q1'.length < ((Q1' ++ [nxt]) ++ w2.dsRest).length := by simp
        have hq1_get : ((Q1' ++ [nxt]) ++ w2.dsRest)[Q1'.length]'hq1_idx = nxt := by
          rw [List.getElem_append_left (by simp : Q1'.length < (Q1' ++ [nxt]).length),
            List.getElem_append_right (Nat.le_refl _)]; simp
        have hmul_q1 : (BitVec.ofNat 64 Q1'.length * 8#64).toNat / 8 = Q1'.length := by
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by simp at hds_sum; omega),
            Nat.mod_eq_of_lt (by simp at hds_sum; omega),
            Nat.mul_div_cancel _ (by decide)]
        have hlo_sub : BitVec.ofNat 64 w2.rm.liveObjs - 1#64 =
            BitVec.ofNat 64 (w2.addrs.length + Q1'.length + 1) := by
          rw [w2.liveObjs, List.length_append, List.length_singleton,
            show w2.addrs.length + (Q1'.length + 1) + 1 =
              (w2.addrs.length + Q1'.length + 1) + 1 by omega,
            BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ 1#64
        unfold lkRtMetaMem lkDelStackMem at hm4
        rw [ite_eq_right (by omega : w2.rm.delCap ≠ 0)] at hm4
        sym => fsteps_nogrp; tactic =>
          rename_i m5 hm5; rcases hdisj_cur with ⟨hcur_notA, hcur_notQ, hcur_neDS, hcur_notMpz⟩
          have hwf_nxt := w2.objWf nxt o_nxt (Or.inr hHq1_nxt)
          have hnxt_ne_cur : nxt ≠ cur :=
            fun heq => hcur_notQ (heq ▸ List.mem_append_right Q1' List.mem_cons_self)
          have hq1_nd : Q1'.Nodup ∧ nxt ∉ Q1' := by
            have hqnd := w2.qnd; rw [List.nodup_append] at hqnd
            exact ⟨hqnd.1, fun hm => hqnd.2.2 nxt hm nxt List.mem_cons_self rfl⟩
          have hcongrQ := lkHeapObjsMem_congr Q1' fun q hq =>
            (lkHeapMap_erase_ne Hq1 (p := nxt) (q := q)
              (fun heq => by subst heq; exact hq1_nd.2 hq)).symm
          let rm3 :=
            { w2.rm with delLen := Q1'.length, liveObjs := w2.addrs.length + Q1'.length + 1 }
          let w3 : LkZoneCoreData rt H1 Q1' (LkHeapMap.erase Hq1 nxt) 1
              (lkExtraLiveOfObj nxt o_nxt) 0 :=
            { w2 with
              regs := regs3, live := AllocMap.erase w2.live cur,
              rm := rm3, dsRest := nxt :: w2.dsRest, qnd := hq1_nd.1,
              disjHQ := fun q => by
                by_cases hqn : q = nxt
                · subst hqn; exact Or.inr (lkHeapMap_erase_self _ _)
                · rw [lkHeapMap_erase_ne _ hqn]; exact w2.disjHQ q,
              domQ := fun q => by
                by_cases hqn : q = nxt
                · subst hqn
                  exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h, fun h => absurd h hq1_nd.2⟩
                · have h0 := w2.domQ q
                  simp only [lkHeapMap_erase_ne _ hqn, List.mem_append,
                    List.mem_singleton, hqn, or_false] at h0 ⊢; exact h0,
              delLen := rfl,
              delLe := by
                have := w2.delLen; have := w2.delLe; dsimp only [rm3]; simp at *; omega,
              liveObjs := rfl, cap0 := fun h0 => by dsimp only [rm3] at h0; omega,
              capPos := fun hpos => ⟨hds_ne,
                (by rw [AllocMap.erase_ne _ (Ne.symm (hcur_neDS hpos))]; exact hds_live),
                hds_le, hds_fit, (by dsimp only [rm3]; simp at hds_sum ⊢; omega)⟩,
              extra := fun q c hqc => lkExtraLiveOfObj_live
                (by rw [AllocMap.erase_ne _ hnxt_ne_cur]; exact hwf_nxt.2.2.2.2.1)
                (fun d l hmb => by
                  have hd_ne : d ≠ cur := fun heq =>
                    hcur_notMpz nxt o_nxt l (Or.inr hHq1_nxt) (heq ▸ hmb)
                  rw [AllocMap.erase_ne _ hd_ne]; exact (hwf_nxt.2.2.2.2.2.2 d l hmb).2.2) hqc,
              objWf := fun q o hqo => by
                have hqo' : H1 q = some o ∨ Hq1 q = some o := by
                  rcases hqo with h1 | h2; exact Or.inl h1
                  by_cases hqn : q = nxt; · subst hqn; simp [LkHeapMap.erase] at h2
                  · rw [lkHeapMap_erase_ne _ hqn] at h2; exact Or.inr h2
                have hwf_q := w2.objWf q o hqo'
                have hq_ne : q ≠ cur := fun heq => by
                  subst heq; rcases hqo' with h1 | h2
                  · exact hcur_notA ((w2.domH q).mp ⟨o, h1⟩)
                  · exact hcur_notQ ((w2.domQ q).mp ⟨o, h2⟩)
                refine ⟨hwf_q.1, hwf_q.2.1, hwf_q.2.2.1, hwf_q.2.2.2.1,
                  by rw [AllocMap.erase_ne _ hq_ne]; exact hwf_q.2.2.2.2.1, hwf_q.2.2.2.2.2.1,
                  fun d l hdl => ?_⟩
                have hd_ne : d ≠ cur := fun heq => hcur_notMpz q o l hqo' (heq ▸ hdl)
                have ⟨a, b, hl⟩ := hwf_q.2.2.2.2.2.2 d l hdl
                exact ⟨a, b, by rw [AllocMap.erase_ne _ hd_ne]; exact hl⟩,
              liveDom := fun q => by
                by_cases hqc : q = cur
                · subst hqc; refine ⟨fun ⟨_, h⟩ => by simp [AllocMap.erase] at h, ?_⟩
                  rintro (h1 | h2 | ⟨hpos, h3⟩ | h4 | ⟨r, o, lc, hro, hmb⟩)
                  · exact absurd h1 hcur_notA
                  · exact absurd (List.mem_append_left [nxt] h2) hcur_notQ
                  · exact absurd h3 (hcur_neDS hpos)
                  · rcases (lkExtraLiveOfObj_iff _ _ _).mp h4 with rfl | ⟨lc, hmb⟩
                    · exact False.elim (hnxt_ne_cur rfl)
                    · exact False.elim (hcur_notMpz nxt o_nxt lc (Or.inr hHq1_nxt) hmb)
                  · rcases hro with h1 | h2
                    · exact False.elim (hcur_notMpz r o lc (Or.inl h1) hmb)
                    · by_cases hrn : r = nxt; · subst hrn; simp [LkHeapMap.erase] at h2
                      · rw [lkHeapMap_erase_ne _ hrn] at h2
                        exact False.elim (hcur_notMpz r o lc (Or.inr h2) hmb)
                · rw [AllocMap.erase_ne _ hqc, w2.liveDom q]
                  simp only [AllocMap.insert_ne _ hqc, AllocMap.empty, reduceCtorEq, exists_false]
                  dsimp only [rm3]
                  have hpop := lkZone_pop_live_iff (A := Q1' ++ [nxt]) (A' := Q1') (B := w2.addrs)
                    (HA := Hq1) (HB := H1) (x := nxt) (q := q) (ox := o_nxt)
                    (P_ds := 0 < w2.rm.delCap ∧ q = w2.rm.delStack)
                    (fun r => by simp [or_comm]) hHq1_nxt
                  simpa only [false_or, or_false, or_left_comm, or_comm] using hpop }
          have hm_next : ((LkZoneCoreInv rt H1 Q1' (LkHeapMap.erase Hq1 nxt) 1
              (lkExtraLiveOfObj nxt o_nxt) 0 ⋆ o_nxt.atPtr nxt) ⋆
              (LkPersistMem H_persist ⋆ F)) m5 := by
            refine sep_cast
              (lkZoneCore_pack w3 (F := o_nxt.atPtr nxt ⋆ LkPersistMem H_persist ⋆ F) ?_)
              (by ac_rfl)
            dsimp only [LkZoneCoreData.mem, w3]; unfold lkRtMetaMem lkDelStackMem; dsimp only [rm3]
            rw [ite_eq_right (by omega : w2.rm.delCap ≠ 0), ← hlo_sub, ← hrem_sub,
              show Q1' ++ nxt :: w2.dsRest = (Q1' ++ [nxt]) ++ w2.dsRest by simp]
            rw [lkHeapObjsMem_append_singleton Hq1 Q1' nxt hHq1_nxt, hcongrQ] at hm5; sep_ac hm5
          have hih := ih (k, nxt, o_nxt, H1, Q1', LkHeapMap.erase Hq1 nxt) m5 (by dsimp only; omega)
            ⟨hwf_nxt.1, hwf_nxt.2.1, hwf_nxt.2.2.2.2.2.1,
             fun d l hdl => ⟨(hwf_nxt.2.2.2.2.2.2 d l hdl).1, (hwf_nxt.2.2.2.2.2.2 d l hdl).2.1⟩,
             hdisj1, hnext⟩ hm_next
          have hidx_eq : ((BitVec.ofNat 64 w2.rm.delLen - 1#64) * 8#64).toNat / 8 = Q1'.length := by
            rw [hrem_sub, hmul_q1]
          have hget' : ((Q1' ++ [nxt]) ++ w2.dsRest)[
              ((BitVec.ofNat 64 w2.rm.delLen - 1#64) * 8#64).toNat / 8]'(by
              rw [hidx_eq]; exact hq1_idx) = nxt := by simp only [hidx_eq]; exact hq1_get
          rw [hget']; exact hih
    · intro J hJ; rcases hrc_cases with hrc1 | ⟨hrc_ne1, hrcM1⟩
      · have hne1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 != 1#64) = false := by simp [hrc1]
        exact FC.Head.head_wp_cmp_ne rfl rfl
          ⟨fun ht => absurd (ht.symm.trans hne1) (by decide), fun _ => hJ () m rfl⟩
      · have hne1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 != 1#64) = true := by simp [hrc_ne1]
        have hneM1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 != 0xFFFFFFFF#64) = false := by simp [hrcM1]
        exact FC.Head.head_wp_cmp_ne rfl rfl
          ⟨fun _ => FC.Head.head_wp_cmp_ne rfl rfl
            ⟨fun ht => absurd (ht.symm.trans hneM1) (by decide), fun _ => hJ () m rfl⟩,
           fun hf => absurd (hne1.symm.trans hf) (by decide)⟩

/-- Unified unconditional OOM-safe WP proof for `lk_dec` against `lkDecUncondSpec`. -/
theorem lk_dec_uncond_wp (Γ : Env)
    (hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenUncondSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDecUncondSpec xs m Qpost X → Func.wp Γ lk_dec.body xs m Qpost X := by
  dsimp [lk_dec]; rintro ⟨rt, p, ⟨⟩⟩ m Qpost X ⟨H_heap, H_persist, F, hm, hcases⟩
  rcases hcases with ⟨po, hPp, hQ⟩ | ⟨hnonfree, hQ⟩ |
    ⟨eo, steps, PostH, hHp, hlast, hdrop, hQ⟩
  · exact lk_dec_twoZone_persist_noop Γ rt p H_heap H_persist po F m Qpost X hPp hm hQ
  · exact lk_dec_twoZone_nonfree Γ rt p H_heap H_persist F m Qpost X hnonfree hm
      (fun m' _ hm' => hQ m' hm')
  · exact lk_dec_twoZone_uncond_drop_wp Γ hDropChildren hFree rt p eo H_heap H_persist steps
      PostH F m Qpost X hHp hlast hdrop hm hQ

/-! ## 4. Combined Full & Core-Unified `lk_dec*` WP Proofs -/

theorem lk_dec_child_full_wp (Γ : Env) (hDelPush : Γ.Has "lk_del_push" lkDelPushSpec) :
    ∀ xs m Qpost X, lkDecChildFullSpec xs m Qpost X →
      Func.wp Γ lk_dec_child.body xs m Qpost X := by
  intro xs m Qpost X h
  rcases h with h1 | h2
  · exact lk_dec_child_wp Γ hDelPush xs m Qpost X h1
  · exact lk_dec_child_uncond_wp Γ hDelPush xs m Qpost X h2

theorem lk_drop_children_full_wp (Γ : Env)
    (hDecChild : Γ.Has "lk_dec_child" lkDecChildFullSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDropChildrenFullSpec xs m Qpost X →
      Func.wp Γ lk_drop_children.body xs m Qpost X := by
  intro xs m Qpost X h
  rcases h with h1 | h2
  · exact lk_drop_children_wp Γ (fun xs m Q X h' => hDecChild xs m Q X (Or.inl h')) hFree
      xs m Qpost X h1
  · exact lk_drop_children_uncond_wp Γ (fun xs m Q X h' => hDecChild xs m Q X (Or.inr h')) hFree
      xs m Qpost X h2

theorem lk_dec_full_wp (Γ : Env)
    (hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenFullSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDecFullSpec xs m Qpost X → Func.wp Γ lk_dec.body xs m Qpost X := by
  intro xs m Qpost X h
  rcases h with h1 | h2
  · exact lk_dec_wp Γ (fun xs m Q X h' => hDropChildren xs m Q X (Or.inl h')) hFree
      xs m Qpost X h1
  · exact lk_dec_uncond_wp Γ (fun xs m Q X h' => hDropChildren xs m Q X (Or.inr h')) hFree
      xs m Qpost X h2

/-- Local header-only non-freeing WP proof for `lk_dec` against `lkDecNonFreeSpec`. -/
theorem lk_dec_nonfree_wp (Γ : Env) :
    ∀ xs m Q X, lkDecNonFreeSpec xs m Q X → Func.wp Γ lk_dec.body xs m Q X := by
  dsimp [lk_dec]; rintro ⟨rt, o, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_dec_body; dsimp only [lkDecNonFreeSpec] at hspec
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip] at hspec; rcases hskip with rfl | hsc; · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne o).mp hsc
      by_cases ho0 : o = 0#64; · subst ho0; exact absurd rfl hand
      · sym => fsteps
  · rw [ite_eq_right hskip] at hspec; have ⟨ho0, hsc_ne⟩ := not_or.mp hskip
    have hand0 := (isTaggedScalar_false_iff_and1_eq o).mp (Bool.eq_false_iff.mpr hsc_ne)
    rcases hspec with ⟨hdr, R, hnotlast, hm, hQ⟩; change (cell64 o hdr.toWord ⋆ R) m at hm
    have ⟨hne1, hneFF⟩ : hdr.rc ≠ 1#32 ∧ hdr.rc ≠ 0xFFFFFFFF#32 := by
      unfold lkRcIsLastRef lkRcLastMt at hnotlast
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotlast; exact hnotlast
    have hlt32 := hdr.rc.isLt
    have hneFF_nat : hdr.rc.toNat ≠ 0xFFFFFFFF := fun h => hneFF (BitVec.eq_of_toNat_eq h)
    have hlow := leanObjHdr_toWord_low32 hdr; have htn := FC.bv32_setWidth64_toNat hdr.rc
    have hrc_tn : (hdr.toWord &&& 0xFFFFFFFF#64).toNat = hdr.rc.toNat := by rw [hlow, htn]
    by_cases hrc0 : hdr.rc = 0#32
    · have hrc64 : hdr.toWord &&& 0xFFFFFFFF#64 = 0#64 := by
        rw [hlow]; exact (bv32_setWidth64_eq_zero_iff hdr.rc).mpr hrc0
      sym =>
        fsteps
        tactic =>
          rw [show lkDecRc1 hdr = hdr by unfold lkDecRc1; simp [hrc0, lkRcStickyDrop]]
          exact hm
    · have hrc64_ne : hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0#64 := fun hz => by
        rw [hlow] at hz; exact hrc0 ((bv32_setWidth64_eq_zero_iff hdr.rc).mp hz)
      have hne1_64 : hdr.toWord &&& 0xFFFFFFFF#64 ≠ 1#64 := fun h1 =>
        hne1 (BitVec.eq_of_toNat_eq (by have := congrArg BitVec.toNat h1; rwa [hrc_tn] at this))
      have hneFF_64 : hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0xFFFFFFFF#64 := fun hF =>
        hneFF_nat (by have := congrArg BitVec.toNat hF; rwa [hrc_tn] at this)
      by_cases hst : hdr.rc.toNat < 2 ^ 31
      · have hst' : (hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ (0x7FFFFFFF#64 : BitVec 64).toNat := by
          rw [hrc_tn]; change _ ≤ 0x7FFFFFFF; omega
        have hgt1 : 1 < hdr.rc.toNat := by
          have h0 : hdr.rc.toNat ≠ 0 := fun hz => hrc0 (BitVec.eq_of_toNat_eq hz)
          have h1 : hdr.rc.toNat ≠ 1 := fun hz => hne1 (BitVec.eq_of_toNat_eq hz)
          omega
        have ⟨hstep, _, hsub⟩ := lkDecRc1_shared_eq hdr hgt1 hst
        sym =>
          fsteps
          tactic =>
            rename_i hm1; change (cell64 o (lkDecRc1 hdr).toWord ⋆ R) _
            rw [hstep, ← leanObjHdr_withRc_toWord, ← hsub]; framecalc using hm1
      · have hnotst' : ¬ ((hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤
            (0x7FFFFFFF#64 : BitVec 64).toNat) := by rw [hrc_tn]; change ¬ (_ ≤ 0x7FFFFFFF); omega
        have hsd : lkRcStickyDrop.toNat = 0xA0000000 := rfl
        by_cases hmt : lkRcStickyDrop.toNat < hdr.rc.toNat
        · have hmt' : (0xA0000000#64 : BitVec 64).toNat <
              (hdr.toWord &&& 0xFFFFFFFF#64).toNat := by rw [hrc_tn]; exact hmt
          have ⟨hstep, _, hadd⟩ := lkDecRc1_activeMt_eq hdr hmt (by omega)
          sym =>
            fsteps
            tactic =>
              rename_i hm1; change (cell64 o (lkDecRc1 hdr).toWord ⋆ R) _
              rw [hstep, ← leanObjHdr_withRc_toWord, ← hadd]; framecalc using hm1
        · have hnmt' : ¬ ((0xA0000000#64 : BitVec 64).toNat <
              (hdr.toWord &&& 0xFFFFFFFF#64).toNat) := by rw [hrc_tn]; exact hmt
          sym =>
            fsteps
            tactic =>
              rw [show lkDecRc1 hdr = hdr by
                unfold lkDecRc1; simp [show ¬ (hdr.rc.toNat < 2 ^ 31) by omega, hmt]]
              exact hm

/-- Unified `Core`/`Env` WP proof for `lk_dec` against `lkDecCoreSpec` (full two-zone recursive
drop + OOM sticky-freeze OR local header-only non-freeing decrement). -/
theorem lk_dec_core_wp (Γ : Env)
    (hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenFullSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDecCoreSpec xs m Qpost X → Func.wp Γ lk_dec.body xs m Qpost X := by
  intro xs m Qpost X h
  rcases h with h1 | h2
  · exact lk_dec_full_wp Γ hDropChildren hFree xs m Qpost X h1
  · exact lk_dec_nonfree_wp Γ xs m Qpost X h2

/-- Spec monotonicity for `lkDecCoreSpec` (used by all `Core` constructors and updaters). -/
theorem lkDecCoreSpec_mono {rt o : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Tup Val [i32] → Mem 64 → Prop} {X1 X2}
    (h : lkDecCoreSpec (rt, o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkDecCoreSpec (rt, o, ()) m Q2 X2 := by
  rcases h with (h1 | h2) | h3
  · left; left
    rcases h1 with ⟨H, P, F, hm, hc⟩
    refine ⟨H, P, F, hm, ?_⟩
    rcases hc with ⟨po, hP, hQ⟩ | ⟨hnf, hQ⟩ | ⟨eo, H', ms, hH, hl, hd, hc, hQ⟩
    · exact Or.inl ⟨po, hP, himp _ _ hQ⟩
    · exact Or.inr (Or.inl ⟨hnf, fun m' h1 h2 => himp _ _ (hQ m' h1 h2)⟩)
    · exact Or.inr (Or.inr ⟨eo, H', ms, hH, hl, hd, hc, fun m' h1 h2 => himp _ _ (hQ m' h1 h2)⟩)
  · left; right
    rcases h2 with ⟨H, P, F, hm, hc⟩
    refine ⟨H, P, F, hm, ?_⟩
    rcases hc with ⟨po, hP, hQ⟩ | ⟨hnf, hQ⟩ | ⟨eo, st, PostH, hH, hl, hd, hQ⟩
    · exact Or.inl ⟨po, hP, himp _ _ hQ⟩
    · exact Or.inr (Or.inl ⟨hnf, fun m' h2 => himp _ _ (hQ m' h2)⟩)
    · exact Or.inr (Or.inr ⟨eo, st, PostH, hH, hl, hd,
        fun H' m' hp hm' => himp _ _ (hQ H' m' hp hm')⟩)
  · right
    dsimp only [lkDecNonFreeSpec] at h3 ⊢
    by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
    · rw [ite_eq_left hskip] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right hskip] at h3 ⊢
      rcases h3 with ⟨hdr, R, hnl, hm, hQ⟩
      exact ⟨hdr, R, hnl, hm, fun m' hm' => himp _ _ (hQ m' hm')⟩

/-- Exact 1-child (`parent → child`, both `m_rc = 1`) unconditional OOM-safe witness:
with ZERO `LkHasDelCap` precondition (`del_cap = 0`), dropping `parent` ALWAYS terminates in `≤ 1`
worklist pop, drains `del_stack` to `[]`, returns `1#32`, and ends in EITHER empty heap (if
`del_stack` grew) OR `{child ↦ sticky}` (`rc = LK_RC_STUCK_ST` if `del_stack` OOM'd). -/
theorem lkWorklistDropOomSafe_parent_child {H_persist : LkPersistMap}
    {par ch : BitVec 64} {oPar oCh : LkHeapObj}
    (hne : ch ≠ par) (hch0 : ch ≠ 0#64) (hchSc : isTaggedScalar ch = false)
    (hchP : H_persist ch = none)
    (hParCh : oPar.pay.children = [ch]) (hChCh : oCh.pay.children = [])
    (hChLast : lkRcIsLastRef oCh.hdr.rc = true) :
    let H0 : LkHeapMap := (LkHeapMap.empty.insert ch oCh).insert par oPar
    let Hfrozen : LkHeapMap :=
      LkHeapMap.empty.insert ch { oCh with hdr := { oCh.hdr with rc := lkRcStuckSt } }
    LkWorklistDropOomSafe H_persist (fun H' => H' = LkHeapMap.empty ∨ H' = Hfrozen)
      1 par oPar (H0.erase par) [] LkHeapMap.empty := by
  intro H0 Hfrozen
  have hH1_ch : (H0.erase par) ch = some oCh := by
    simp [H0, lkHeapMap_erase_ne _ hne, lkHeapMap_insert_ne _ hne, lkHeapMap_insert_self]
  have hEraseBoth : ((H0.erase par).erase ch) = LkHeapMap.empty := by
    funext q
    by_cases hqc : q = ch
    · subst hqc; simp [LkHeapMap.erase, LkHeapMap.empty]
    · by_cases hqp : q = par
      · subst hqp; simp [LkHeapMap.erase, LkHeapMap.empty]
      · simp [H0, LkHeapMap.erase, LkHeapMap.insert, hqc, hqp]
  have hInsFrozen :
      (H0.erase par).insert ch { oCh with hdr := { oCh.hdr with rc := lkRcStuckSt } } =
      Hfrozen := by
    funext q
    by_cases hqc : q = ch
    · subst hqc; simp [Hfrozen, LkHeapMap.insert]
    · dsimp only [H0, Hfrozen]
      by_cases hqp : q = par
      · subst hqp; simp [LkHeapMap.insert, LkHeapMap.erase, LkHeapMap.empty, hqc]
      · simp [LkHeapMap.insert, LkHeapMap.erase, LkHeapMap.empty, hqc, hqp]
  have hnotSkip : ¬ (ch = 0#64 ∨ isTaggedScalar ch = true) := by
    intro h; rcases h with h0 | hs
    · exact hch0 h0
    · rw [hchSc] at hs; exact Bool.noConfusion hs
  unfold LkWorklistDropOomSafe; rw [hParCh]
  simp only [LkDecChildrenOomPost, LkDecChildOomPost, hnotSkip, ↓reduceIte, hchP, hH1_ch, hChLast]
  constructor
  · right
    refine ⟨[], ch, oCh, rfl, lkHeapMap_insert_self _ _ _, ?_⟩
    unfold LkWorklistDropOomSafe; rw [hChCh]
    simp only [LkDecChildrenOomPost, hEraseBoth]
    refine ⟨trivial, ?_, Or.inl trivial⟩
    funext q; by_cases hqc : q = ch
    · subst hqc; simp [LkHeapMap.erase, LkHeapMap.empty]
    · simp [LkHeapMap.erase, LkHeapMap.insert, LkHeapMap.empty, hqc]
  · left
    exact ⟨trivial, trivial, Or.inr hInsFrozen⟩

end

end LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
