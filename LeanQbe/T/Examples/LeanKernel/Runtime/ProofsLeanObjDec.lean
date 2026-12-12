/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-! # Iterative `del_stack` Drop & Two-Zone Preservation Proofs (`Runtime/ProofsLeanObjDec.lean`) -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open scoped LeanQbe.T.FC

public section

/-! ## 6. Iterative `del_stack` Worklist Model & Two-Zone Preservation Proofs -/

/-- Extra `C0MultiHeap` live entries owned by the currently-popped object `(cur, o_cur)` while
`lk_drop_children` runs (`{cur}` for non-mpz or null-limb mpz; `{cur, mpD}` for live mpz). -/
@[expose] def lkExtraLiveOfObj (p : BitVec 64) (o : LkHeapObj) : AllocMap :=
  match o.pay.mpzBuf? with
  | none => AllocMap.insert AllocMap.empty p o.cap
  | some (mpD, lcap) => AllocMap.insert (AllocMap.insert AllocMap.empty p o.cap) mpD lcap

/-- Generalized mutable heap-zone invariant with `extraObjs` currently-popped objects (`0` at rest,
`1` while `lk_dec` drops `cur`), their still-live `C0MultiHeap` map `extraLive`, and a lower bound
`minCap ≤ rm.delCap`. At `(0, AllocMap.empty, 0)` this matches `LkHeapZoneInv` verbatim. -/
@[expose] def LkZoneCoreInv (rt : BitVec 64) (H_heap : LkHeapMap) (Q : List (BitVec 64))
    (H_queued : LkHeapMap) (extraObjs : Nat) (extraLive : AllocMap)
    (minCap : Nat := 0) : Mem 64 → Prop :=
  fun m =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (addrs : List (BitVec 64)) (dsRest : List (BitVec 64)) (dsCapBytes : Nat),
      addrs.Nodup ∧ Q.Nodup ∧
      (∀ p, H_heap p = none ∨ H_queued p = none) ∧
      (∀ p, (∃ o, H_heap p = some o) ↔ p ∈ addrs) ∧
      (∀ p, (∃ o, H_queued p = some o) ↔ p ∈ Q) ∧
      rm.delLen = Q.length ∧ rm.delLen ≤ rm.delCap ∧ minCap ≤ rm.delCap ∧
      rm.liveObjs = addrs.length + Q.length + extraObjs ∧
      (rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0) ∧
      (0 < rm.delCap →
        rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
        rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ Q.length + dsRest.length = rm.delCap) ∧
      (∀ p c, extraLive p = some c → live p = some c) ∧
      (∀ p o, (H_heap p = some o ∨ H_queued p = some o) →
        p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
        o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
        (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
          mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)) ∧
      (∀ p, (∃ c, live p = some c) ↔
        (p ∈ addrs ∨ p ∈ Q ∨ (0 < rm.delCap ∧ p = rm.delStack) ∨
         (∃ c, extraLive p = some c) ∨
         ∃ q o lcap, (H_heap q = some o ∨ H_queued q = some o) ∧
           o.pay.mpzBuf? = some (p, lcap))) ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
       lkDelStackMem rm Q dsRest dsCapBytes ⋆ lkHeapObjsMem H_heap addrs ⋆
       lkHeapObjsMem H_queued Q) m

/-- Exact single-child relational transition for `lk_dec_child` across `(H_heap, H_persist)`
and pending `del_stack` worklist `(Q, H_queued)`. -/
@[expose] def lkDecChildStep (H_heap H_queued : LkHeapMap) (H_persist : LkPersistMap)
    (Q : List (BitVec 64)) (c : BitVec 64) : Option (LkHeapMap × List (BitVec 64) × LkHeapMap) :=
  if c = 0#64 ∨ isTaggedScalar c = true then some (H_heap, Q, H_queued)
  else match H_persist c with
  | some _ => some (H_heap, Q, H_queued)
  | none =>
    match H_heap c with
    | none => none
    | some eo =>
      if lkRcIsLastRef eo.hdr.rc = true then some (H_heap.erase c, Q ++ [c], H_queued.insert c eo)
      else some (H_heap.decSharedAt c, Q, H_queued)

/-- Left-to-right fold of `lkDecChildStep` across a node's child pointer list. -/
@[expose] def lkDecChildrenSteps (H_persist : LkPersistMap) :
    LkHeapMap → List (BitVec 64) → LkHeapMap → List (BitVec 64) →
    Option (LkHeapMap × List (BitVec 64) × LkHeapMap)
  | H_heap, Q, H_queued, [] => some (H_heap, Q, H_queued)
  | H_heap, Q, H_queued, c :: cs =>
      match lkDecChildStep H_heap H_queued H_persist Q c with
      | none => none
      | some (H_heap', Q', H_queued') => lkDecChildrenSteps H_persist H_heap' Q' H_queued' cs

/-- Step-indexed exact relational worklist drop semantics for `lk_dec`'s iterative `del_stack` loop,
recording the peak `del_stack` watermark `maxStack` and exact final mutable heap `H_heap_end`. -/
inductive LkWorklistDropN (H_persist : LkPersistMap) :
    Nat → BitVec 64 → LkHeapObj → LkHeapMap → List (BitVec 64) → LkHeapMap →
    Nat → LkHeapMap → Prop where
  | done {cur : BitVec 64} {o_cur : LkHeapObj} {H_heap H_heap' : LkHeapMap} {maxStack : Nat} :
      lkDecChildrenSteps H_persist H_heap [] LkHeapMap.empty o_cur.pay.children =
        some (H_heap', [], LkHeapMap.empty) →
      LkWorklistDropN H_persist 0 cur o_cur H_heap [] LkHeapMap.empty maxStack H_heap'
  | step {k : Nat} {cur nxt : BitVec 64} {o_cur o_nxt : LkHeapObj}
      {H_heap H_queued H_heap1 H_queued1 H_heap_end : LkHeapMap}
      {Q Q1 : List (BitVec 64)} {maxStack : Nat} :
      lkDecChildrenSteps H_persist H_heap Q H_queued o_cur.pay.children =
        some (H_heap1, Q1 ++ [nxt], H_queued1) →
      (Q1 ++ [nxt]).length ≤ maxStack →
      H_queued1 nxt = some o_nxt →
      LkWorklistDropN H_persist k nxt o_nxt H_heap1 Q1 (H_queued1.erase nxt) maxStack H_heap_end →
      LkWorklistDropN H_persist (k + 1) cur o_cur H_heap Q H_queued maxStack H_heap_end

/-- Existentially packaged relational worklist drop semantics (`LkWorklistDrop`). -/
@[expose] def LkWorklistDrop (H_persist : LkPersistMap) (cur : BitVec 64) (o_cur : LkHeapObj)
    (H_heap : LkHeapMap) (Q : List (BitVec 64)) (H_queued : LkHeapMap)
    (maxStack : Nat) (H_heap_end : LkHeapMap) : Prop :=
  ∃ steps : Nat, LkWorklistDropN H_persist steps cur o_cur H_heap Q H_queued maxStack H_heap_end

/-- Specification of `lk_dec_child(rt, c)` over two-zone `(LkZoneCoreInv, LkPersistMem)`. -/
@[expose] def lkDecChildSpec : Spec [i64, i64] [i64] :=
  fun (rt, c, ()) m Qpost _ =>
    ∃ (H_heap H_queued H_heap' H_queued' : LkHeapMap) (H_persist : LkPersistMap)
      (Q Q' : List (BitVec 64)) (extraObjs minCap : Nat) (extraLive : AllocMap)
      (R : Mem 64 → Prop),
      (∀ p, H_heap p = none ∨ H_persist p = none) ∧
      lkDecChildStep H_heap H_queued H_persist Q c = some (H_heap', Q', H_queued') ∧
      Q'.length ≤ minCap ∧
      (LkZoneCoreInv rt H_heap Q H_queued extraObjs extraLive minCap ⋆
       LkPersistMem H_persist ⋆ R) m ∧
      ∀ m',
        (LkZoneCoreInv rt H_heap' Q' H_queued' extraObjs extraLive minCap ⋆
         LkPersistMem H_persist ⋆ R) m' → Qpost (1#64, ()) m'

/-- Specification of `lk_drop_children(rt, cur)` over all 11 upstream `lean.h` payload tags. -/
@[expose] def lkDropChildrenSpec : Spec [i64, i64] [i64] :=
  fun (rt, cur, ()) m Qpost _ =>
    ∃ (o_cur : LkHeapObj) (H_heap H_queued H_heap' H_queued' : LkHeapMap)
      (H_persist : LkPersistMap) (Q Q' : List (BitVec 64)) (minCap : Nat) (R : Mem 64 → Prop),
      (∀ p, H_heap p = none ∨ H_persist p = none) ∧
      o_cur.pay.Wf o_cur.hdr o_cur.cap ∧
      (∀ mpD lcap, o_cur.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ 0#64 ∧ mpD ≠ cur) ∧
      lkDecChildrenSteps H_persist H_heap Q H_queued o_cur.pay.children =
        some (H_heap', Q', H_queued') ∧
      Q'.length ≤ minCap ∧
      (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtraLiveOfObj cur o_cur) minCap ⋆
       o_cur.atPtr cur ⋆ LkPersistMem H_persist ⋆ R) m ∧
      ∀ m',
        (LkZoneCoreInv rt H_heap' Q' H_queued' 1
           (AllocMap.insert AllocMap.empty cur o_cur.cap) minCap ⋆
         LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
         region (cur + 8#64) (o_cur.cap - 8) ⋆ LkPersistMem H_persist ⋆ R) m' →
        Qpost (1#64, ()) m'

/-- Unified two-zone specification for `lk_dec(rt, p)` covering `H_persist` no-op (`0#32`),
scalar/null/sticky/shared non-freeing (`0#32`, `H_heap.decSharedAt p`), and iterative `del_stack`
recursive drop (`1#32`, `LkWorklistDrop`) for both exclusive ST (`m_rc = 1`) and last-ref MT
(`m_rc = 0xFFFFFFFF`). -/
@[expose] def lkDecSpec : Spec [i64, i64] [i32] :=
  fun (rt, p, ()) m Qpost _ =>
    ∃ (H_heap : LkHeapMap) (H_persist : LkPersistMap) (F : Mem 64 → Prop),
      (LkTwoZoneInv rt H_heap H_persist ⋆ F) m ∧
      ((∃ po, H_persist p = some po ∧ Qpost (0#32, ()) m) ∨
       ((p = 0#64 ∨ isTaggedScalar p = true ∨
         ∃ eo, H_heap p = some eo ∧ lkRcIsLastRef eo.hdr.rc = false) ∧
        ∀ m', (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') →
          (LkTwoZoneInv rt (H_heap.decSharedAt p) H_persist ⋆ F) m' → Qpost (0#32, ()) m') ∨
       (∃ (eo : LkHeapObj) (H_heap' : LkHeapMap) (maxStack : Nat),
          H_heap p = some eo ∧ lkRcIsLastRef eo.hdr.rc = true ∧
          LkWorklistDrop H_persist p eo (H_heap.erase p) [] LkHeapMap.empty maxStack H_heap' ∧
          LkHasDelCap rt maxStack m ∧
          ∀ m', (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') →
            (LkTwoZoneInv rt H_heap' H_persist ⋆ F) m' → Qpost (1#32, ()) m'))

theorem lkDecChildSpec_xfree : lkDecChildSpec.XFree := by xfree
theorem lkDropChildrenSpec_xfree : lkDropChildrenSpec.XFree := by xfree
theorem lkDecSpec_xfree : lkDecSpec.XFree := by xfree

end

/-! ### Section 6 Private Structural Helpers -/

private abbrev lkSingleExtra (cur : BitVec 64) (cap : Nat) : AllocMap :=
  AllocMap.insert AllocMap.empty cur cap

private theorem lkDecChildrenSteps_len_le {H_persist : LkPersistMap}
    {H H' Hq Hq' : LkHeapMap} {Q Q' cs : List (BitVec 64)}
    (h : lkDecChildrenSteps H_persist H Q Hq cs = some (H', Q', Hq')) : Q.length ≤ Q'.length := by
  induction cs generalizing H Q Hq with
  | nil => simp only [lkDecChildrenSteps, Option.some.injEq, Prod.mk.injEq] at h
           rcases h with ⟨_, rfl, _⟩; exact Nat.le_refl _
  | cons c cs ih =>
      simp only [lkDecChildrenSteps] at h
      cases h1 : lkDecChildStep H Hq H_persist Q c with
      | none => rw [h1] at h; nomatch h
      | some s =>
          rw [h1] at h; rcases s with ⟨H1, Q1, Hq1⟩; have hle2 := ih h
          unfold lkDecChildStep at h1; split at h1
          · simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl, _⟩; omega
          · split at h1
            · simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl, _⟩; omega
            · split at h1; · nomatch h1
              · split at h1 <;>
                (simp only [Option.some.injEq, Prod.mk.injEq] at h1
                 rcases h1 with ⟨_, rfl, _⟩; simp at hle2 ⊢; omega)

private theorem lkDecChildStep_disj {H_heap H_queued H_heap' H_queued' : LkHeapMap}
    {H_persist : LkPersistMap} {Q Q' : List (BitVec 64)} {c : BitVec 64}
    (hdisj : ∀ p, H_heap p = none ∨ H_persist p = none)
    (hstep : lkDecChildStep H_heap H_queued H_persist Q c = some (H_heap', Q', H_queued')) :
    ∀ p, H_heap' p = none ∨ H_persist p = none := by
  unfold lkDecChildStep at hstep; split at hstep
  · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, _, _⟩; exact hdisj
  · split at hstep
    · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, _, _⟩; exact hdisj
    · rename_i hP; split at hstep; · nomatch hstep
      · rename_i eo hH; split at hstep
        · simp only [Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, _⟩
          intro p; by_cases hpc : p = c
          · subst hpc; exact Or.inl (lkHeapMap_erase_self _ _)
          · rw [lkHeapMap_erase_ne _ hpc]; exact hdisj p
        · simp only [Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, _, _⟩
          intro p; by_cases hpc : p = c; · subst hpc; exact Or.inr hP
          · unfold LkHeapMap.decSharedAt; rw [hH]; dsimp only
            rw [lkHeapMap_insert_ne _ hpc]; exact hdisj p

private theorem lkDecChildrenSteps_disj {H_heap H_queued H_heap' H_queued' : LkHeapMap}
    {H_persist : LkPersistMap} {Q Q' cs : List (BitVec 64)}
    (hdisj : ∀ p, H_heap p = none ∨ H_persist p = none)
    (hsteps : lkDecChildrenSteps H_persist H_heap Q H_queued cs = some (H_heap', Q', H_queued')) :
    ∀ p, H_heap' p = none ∨ H_persist p = none := by
  induction cs generalizing H_heap Q H_queued with
  | nil => simp only [lkDecChildrenSteps, Option.some.injEq, Prod.mk.injEq] at hsteps
           rcases hsteps with ⟨rfl, _, _⟩; exact hdisj
  | cons c cs ih =>
      simp only [lkDecChildrenSteps] at hsteps
      cases h1 : lkDecChildStep H_heap H_queued H_persist Q c with
      | none => rw [h1] at hsteps; nomatch hsteps
      | some s => rw [h1] at hsteps; rcases s with ⟨H1, Q1, Hq1⟩
                  exact ih (lkDecChildStep_disj hdisj h1) hsteps

private theorem lkExtraLiveOfObj_iff (p : BitVec 64) (o : LkHeapObj) (q : BitVec 64) :
    (∃ c, lkExtraLiveOfObj p o q = some c) ↔ (q = p ∨ ∃ lc, o.pay.mpzBuf? = some (q, lc)) := by
  unfold lkExtraLiveOfObj
  cases hmb : o.pay.mpzBuf? with
  | none => by_cases hqp : q = p <;> simp [AllocMap.empty, hqp]
  | some pr =>
      rcases pr with ⟨mpD, lcap⟩; by_cases hqm : q = mpD
      · subst hqm; simp [AllocMap.insert_self]
      · by_cases hqp : q = p
        · subst hqp; simp [AllocMap.insert_ne _ hqm, AllocMap.insert_self]
        · simp [AllocMap.insert_ne _ hqm, AllocMap.empty, hqp, Ne.symm hqm]

private theorem lkExtraLiveOfObj_live {p : BitVec 64} {o : LkHeapObj} {live : AllocMap}
    (hp : live p = some o.cap)
    (hmpz : ∀ d l, o.pay.mpzBuf? = some (d, l) → live d = some l)
    {q : BitVec 64} {c : Nat} (hq : lkExtraLiveOfObj p o q = some c) : live q = some c := by
  unfold lkExtraLiveOfObj at hq
  cases hmb : o.pay.mpzBuf? with
  | none =>
      rw [hmb] at hq; dsimp only at hq
      by_cases hqp : q = p
      · subst hqp; rw [AllocMap.insert_self, Option.some.injEq] at hq; subst hq; exact hp
      · rw [AllocMap.insert_ne _ hqp] at hq; simp [AllocMap.empty] at hq
  | some pr =>
      rcases pr with ⟨d, l⟩; rw [hmb] at hq; dsimp only at hq
      by_cases hqd : q = d
      · subst hqd; rw [AllocMap.insert_self, Option.some.injEq] at hq; subst hq; exact hmpz q l hmb
      · rw [AllocMap.insert_ne _ hqd] at hq
        by_cases hqp : q = p
        · subst hqp; rw [AllocMap.insert_self, Option.some.injEq] at hq; subst hq; exact hp
        · rw [AllocMap.insert_ne _ hqp] at hq; simp [AllocMap.empty] at hq

private theorem lkZone_pop_live_iff {A A' B : List (BitVec 64)} {HA HB : LkHeapMap}
    {x q : BitVec 64} {ox : LkHeapObj} {P_ds : Prop}
    (hAx : ∀ r, r ∈ A ↔ r = x ∨ r ∈ A') (hHx : HA x = some ox) :
    (q ∈ A ∨ q ∈ B ∨ P_ds ∨ False ∨
      ∃ r o lc, (HA r = some o ∨ HB r = some o) ∧ o.pay.mpzBuf? = some (q, lc)) ↔
    (q ∈ A' ∨ q ∈ B ∨ P_ds ∨ (∃ c, lkExtraLiveOfObj x ox q = some c) ∨
      ∃ r o lc, (LkHeapMap.erase HA x r = some o ∨ HB r = some o) ∧
        o.pay.mpzBuf? = some (q, lc)) := by
  constructor
  · rintro (h1 | h2 | h3 | h4 | ⟨r, o, lc, hro, hmb⟩)
    · rcases (hAx q).mp h1 with rfl | h1'
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((lkExtraLiveOfObj_iff _ _ _).mpr (Or.inl rfl)))))
      · exact Or.inl h1'
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact False.elim h4
    · rcases hro with hA | hB
      · by_cases hrx : r = x
        · subst hrx; rw [hHx, Option.some.injEq] at hA; subst hA
          exact Or.inr (Or.inr (Or.inr (Or.inl ((lkExtraLiveOfObj_iff _ _ _).mpr
            (Or.inr ⟨lc, hmb⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl (by
            rw [lkHeapMap_erase_ne _ hrx]; exact hA), hmb⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inr hB, hmb⟩)))
  · rintro (h1 | h2 | h3 | h4 | ⟨r, o, lc, hro, hmb⟩)
    · exact Or.inl ((hAx q).mpr (Or.inr h1))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · rcases (lkExtraLiveOfObj_iff _ _ _).mp h4 with rfl | ⟨lc, hmb⟩
      · exact Or.inl ((hAx q).mpr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, ox, lc, Or.inl hHx, hmb⟩)))
    · rcases hro with hA | hB
      · by_cases hrx : r = x; · subst hrx; simp [LkHeapMap.erase] at hA
        · rw [lkHeapMap_erase_ne _ hrx] at hA
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl hA, hmb⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inr hB, hmb⟩)))

/-- Packaged pure witnesses & invariants of `LkZoneCoreInv` for concise repacking. -/
private structure LkZoneCoreData (rt : BitVec 64) (H_heap : LkHeapMap) (Q : List (BitVec 64))
    (H_queued : LkHeapMap) (extraObjs : Nat) (extraLive : AllocMap) (minCap : Nat) where
  regs : List RegionEntry
  live : AllocMap
  rm : LkRtMeta
  addrs : List (BitVec 64)
  dsRest : List (BitVec 64)
  dsCapBytes : Nat
  nd : addrs.Nodup
  qnd : Q.Nodup
  disjHQ : ∀ p, H_heap p = none ∨ H_queued p = none
  domH : ∀ p, (∃ o, H_heap p = some o) ↔ p ∈ addrs
  domQ : ∀ p, (∃ o, H_queued p = some o) ↔ p ∈ Q
  delLen : rm.delLen = Q.length
  delLe : rm.delLen ≤ rm.delCap
  hMinCap : minCap ≤ rm.delCap
  liveObjs : rm.liveObjs = addrs.length + Q.length + extraObjs
  cap0 : rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0
  capPos : 0 < rm.delCap → rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
    rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ Q.length + dsRest.length = rm.delCap
  extra : ∀ p c, extraLive p = some c → live p = some c
  objWf : ∀ p o, (H_heap p = some o ∨ H_queued p = some o) →
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
    live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
    (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)
  liveDom : ∀ p, (∃ c, live p = some c) ↔
    (p ∈ addrs ∨ p ∈ Q ∨ (0 < rm.delCap ∧ p = rm.delStack) ∨ (∃ c, extraLive p = some c) ∨
     ∃ q o lcap, (H_heap q = some o ∨ H_queued q = some o) ∧ o.pay.mpzBuf? = some (p, lcap))

private abbrev LkZoneCoreData.mem {rt H_heap Q H_queued extraObjs extraLive minCap}
    (w : LkZoneCoreData rt H_heap Q H_queued extraObjs extraLive minCap) : Mem 64 → Prop :=
  MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
  lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
  lkHeapObjsMem H_queued Q

private theorem lkZoneCore_unpack {rt H_heap Q H_queued extraObjs extraLive minCap F m}
    (hm : (LkZoneCoreInv rt H_heap Q H_queued extraObjs extraLive minCap ⋆ F) m) :
    ∃ w : LkZoneCoreData rt H_heap Q H_queued extraObjs extraLive minCap, (w.mem ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨regs, live, rm, addrs, dsRest, dsCapBytes, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, h11, h12, h13, h14, hm1⟩, hF⟩ := sep_iff.mp hm
  exact ⟨⟨regs, live, rm, addrs, dsRest, dsCapBytes, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14⟩, sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩⟩

private theorem lkZoneCore_pack {rt H_heap Q H_queued extraObjs extraLive minCap F m}
    (w : LkZoneCoreData rt H_heap Q H_queued extraObjs extraLive minCap)
    (hm : (w.mem ⋆ F) m) :
    (LkZoneCoreInv rt H_heap Q H_queued extraObjs extraLive minCap ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, hm1, hF⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w.regs, w.live, w.rm, w.addrs, w.dsRest, w.dsCapBytes, w.nd,
    w.qnd, w.disjHQ, w.domH, w.domQ, w.delLen, w.delLe, w.hMinCap, w.liveObjs, w.cap0, w.capPos,
    w.extra, w.objWf, w.liveDom, hm1⟩, hF⟩

private theorem lkHeapZoneInv_to_core {rt : BitVec 64} {H_heap : LkHeapMap} {m : Mem 64}
    {F : Mem 64 → Prop} {minCap : Nat}
    (hm : (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ F) m) (hcap : LkHasDelCap rt minCap m) :
    (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 AllocMap.empty minCap ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hqnd, hdisj,
    hdomH, hdomQ, hdelLen, hdelLe, hliveObjs, hcap0, hcapPos, hobjWf, hliveDom, hm1⟩, hF⟩ :=
    sep_iff.mp hm
  have hminCap : minCap ≤ rm.delCap := by
    rcases hcap with ⟨capBv, hld, hmin⟩
    have hm1' : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H_heap addrs ⋆
        lkHeapObjsMem LkHeapMap.empty []) m1 := hm1
    have hld' := lkRtMetaMem_load_delCap (sep_cast (sep_iff.mpr ⟨m1, m2, hu, hd, hm1', hF⟩)
      (by ac_rfl) : (lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs live ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H_heap addrs ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m)
    rw [hld] at hld'; simp only [Option.some.injEq] at hld'; subst hld'
    have hlt64 : rm.delCap < 2 ^ 64 := by
      by_cases h0 : rm.delCap = 0; · omega
      · have ⟨_, _, _, _, _⟩ := hcapPos (by omega); omega
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hmin
  exact lkZoneCore_pack ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hqnd, hdisj, hdomH, hdomQ,
    hdelLen, hdelLe, hminCap, by simpa using hliveObjs, hcap0, hcapPos,
    fun _ _ h => by simp [AllocMap.empty] at h, hobjWf,
    fun p => by rw [hliveDom p]; simp [AllocMap.empty]⟩ (sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩)

private theorem lkCore_to_heapZoneInv {rt : BitVec 64} {H_heap : LkHeapMap} {minCap : Nat}
    {m : Mem 64} {F : Mem 64 → Prop}
    (hm : (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 AllocMap.empty minCap ⋆ F) m) :
    (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ F) m := by
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack hm; obtain ⟨m1, m2, hu, hd, hm1, hF⟩ := sep_iff.mp hmW
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w.regs, w.live, w.rm, w.addrs, w.dsRest, w.dsCapBytes, w.nd,
    w.qnd, w.disjHQ, w.domH, w.domQ, w.delLen, w.delLe, by simpa using w.liveObjs, w.cap0,
    w.capPos, w.objWf, fun p => by rw [w.liveDom p]; simp [AllocMap.empty], hm1⟩, hF⟩

private theorem lkZoneCore_disjoint_of_region {rt p : BitVec 64} {cap extraObjs minCap : Nat}
    {H_heap H_queued : LkHeapMap} {Q : List (BitVec 64)} {extraLive : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (w : LkZoneCoreData rt H_heap Q H_queued extraObjs extraLive minCap)
    (hpos : 0 < cap) (hm : (region p cap ⋆ w.mem ⋆ F) m) :
    p ∉ w.addrs ∧ p ∉ Q ∧ (0 < w.rm.delCap → p ≠ w.rm.delStack) ∧
    (∀ q o lc, (H_heap q = some o ∨ H_queued q = some o) →
      o.pay.mpzBuf? = some (p, lc) → False) := by
  dsimp only [LkZoneCoreData.mem] at hm
  obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp (sep_cast hm (by ac_rfl) :
    (MultiHeapInv rt w.regs w.live ⋆ (region p cap ⋆ lkRtMetaMem rt w.rm ⋆
     lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
     lkHeapObjsMem H_queued Q ⋆ F)) m)
  have hH := (sep_cast hm (by ac_rfl) : (region p cap ⋆ (lkHeapObjsMem H_heap w.addrs ⋆
    (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
     lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_queued Q ⋆ F))) m)
  have hQ := (sep_cast hm (by ac_rfl) : (region p cap ⋆ (lkHeapObjsMem H_queued Q ⋆
    (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
     lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆ F))) m)
  refine ⟨fun hp => ?_, fun hp => ?_, fun hcap => ?_, fun q o lc hqo hmb => ?_⟩
  · obtain ⟨o, hHo⟩ := (w.domH p).mpr hp
    exact sep_disjoint_mem_ne hH (fun _ => region_mem_base hpos)
      (fun _ h => sep_mem_of_left h (fun _ => lkHeapObjsMem_mem_of_mem w.nd hp hHo)) rfl
  · obtain ⟨o, hQo⟩ := (w.domQ p).mpr hp
    exact sep_disjoint_mem_ne hQ (fun _ => region_mem_base hpos)
      (fun _ h => sep_mem_of_left h (fun _ => lkHeapObjsMem_mem_of_mem w.qnd hp hQo)) rfl
  · exact sep_disjoint_mem_ne (sep_cast hm (by ac_rfl) : (region p cap ⋆
        (lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ (MultiHeapInv rt w.regs w.live ⋆
         lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem H_queued Q ⋆ F))) m)
      (fun _ => region_mem_base hpos)
      (fun _ h => sep_mem_of_left h (fun _ => lkDelStackMem_mem_base hcap (w.capPos hcap).2.2.2.2))
  · have hlc_pos : 0 < lc := by
      have := multiHeapInv_live_ge16 hmh ((w.objWf q o hqo).2.2.2.2.2.2 p lc hmb).2.2; omega
    rcases hqo with hHq | hQq
    · exact sep_disjoint_mem_ne hH (fun _ => region_mem_base hpos) (fun _ h => sep_mem_of_left h
        (fun _ => lkHeapObjsMem_mem_mpzBuf_of_mem w.nd
          ((w.domH q).mp ⟨o, hHq⟩) hHq hmb hlc_pos)) rfl
    · exact sep_disjoint_mem_ne hQ (fun _ => region_mem_base hpos) (fun _ h => sep_mem_of_left h
        (fun _ => lkHeapObjsMem_mem_mpzBuf_of_mem w.qnd
          ((w.domQ q).mp ⟨o, hQq⟩) hQq hmb hlc_pos)) rfl

/-- Shared helper: update header of `c ∈ dom(H_heap)` inside `LkZoneCoreInv` in place. -/
private theorem lkZoneCore_update_hdr {rt c : BitVec 64} {eo : LkHeapObj} {hdr' : LeanObjHdr}
    {H_heap H_queued : LkHeapMap} {Q : List (BitVec 64)} {extraObjs minCap : Nat}
    {extraLive : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hHc : H_heap c = some eo) (hrc' : hdr'.rc ≠ 0#32)
    (htag : hdr'.tag = eo.hdr.tag) (hoth : hdr'.other = eo.hdr.other)
    (hm : (LkZoneCoreInv rt H_heap Q H_queued extraObjs extraLive minCap ⋆ F) m) :
    ∃ G : Mem 64 → Prop,
      (LeanObjHdr.bytesRep.atPtr c eo.hdr ⋆ G) m ∧
      ∀ m', (LeanObjHdr.bytesRep.atPtr c hdr' ⋆ G) m' →
        (LkZoneCoreInv rt (LkHeapMap.insert H_heap c { eo with hdr := hdr' })
          Q H_queued extraObjs extraLive minCap ⋆ F) m' := by
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack hm
  dsimp only [LkZoneCoreData.mem] at hmW
  have hc_mem := (w.domH c).mp ⟨eo, hHc⟩; have hwf_c := w.objWf c eo (Or.inl hHc)
  rw [lkHeapObjsMem_split_mem H_heap w.nd hc_mem hHc] at hmW; unfold LkHeapObj.atPtr at hmW
  refine ⟨eo.pay.atPtr c eo.cap ⋆ lkHeapObjsMem H_heap (w.addrs.erase c) ⋆
    MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
    lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_queued Q ⋆ F,
    sep_cast hmW (by ac_rfl), fun m' hm' => ?_⟩
  let eo' : LkHeapObj := { eo with hdr := hdr' }
  have hpay_wf' : eo'.pay.Wf eo'.hdr eo'.cap := by
    have h0 := hwf_c.2.2.2.2.2.1
    cases hp : eo.pay <;> rw [hp] at h0 <;> simpa [eo', hp, LkObjPayload.Wf, htag, hoth] using h0
  have hcongr := lkHeapObjsMem_congr (w.addrs.erase c) fun q hq =>
    (lkHeapMap_insert_ne H_heap (ne_of_mem_erase_nodup w.nd hq) eo').symm
  let w' : LkZoneCoreData rt (LkHeapMap.insert H_heap c eo') Q H_queued extraObjs
      extraLive minCap :=
    { w with
      disjHQ := fun q => by
        by_cases hqc : q = c
        · subst hqc; exact Or.inr ((w.disjHQ q).resolve_left (by simp [hHc]))
        · rw [lkHeapMap_insert_ne _ hqc]; exact w.disjHQ q
      domH := fun q => by
        by_cases hqc : q = c
        · subst hqc
          exact ⟨fun _ => hc_mem, fun _ => ⟨eo', lkHeapMap_insert_self _ _ _⟩⟩
        · rw [lkHeapMap_insert_ne _ hqc]; exact w.domH q
      objWf := fun q o hqo => by
        rcases hqo with h1 | h2
        · by_cases hqc : q = c
          · subst hqc; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
            exact ⟨hwf_c.1, hwf_c.2.1, hwf_c.2.2.1, hrc',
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
  refine lkZoneCore_pack w' ?_
  dsimp only [LkZoneCoreData.mem, w']
  rw [lkHeapObjsMem_split_mem (LkHeapMap.insert H_heap c eo') w.nd hc_mem
    (lkHeapMap_insert_self _ c eo')]
  unfold LkHeapObj.atPtr; rw [← hcongr]; sep_ac hm'

/-- After `c0_mheap_free` erases `(p, cap)` from `w.live`, re-pack `LkZoneCoreInv`. -/
private theorem lkZoneCore_erase_extra {rt p : BitVec 64} {cap extraObjs extraObjs' minCap : Nat}
    {regs' : List RegionEntry} {extraLive' : AllocMap} {rm' : LkRtMeta}
    {H_heap H_queued : LkHeapMap} {Q : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (w : LkZoneCoreData rt H_heap Q H_queued extraObjs (AllocMap.insert extraLive' p cap) minCap)
    (hdelLen : rm'.delLen = Q.length) (hdelLe : rm'.delLen ≤ rm'.delCap)
    (hminCap : minCap ≤ rm'.delCap)
    (hliveObjs : rm'.liveObjs = w.addrs.length + Q.length + extraObjs')
    (hrmCap : rm'.delCap = w.rm.delCap ∧ rm'.delStack = w.rm.delStack)
    (hextra_sub : ∀ q c, extraLive' q = some c → q ≠ p ∧ w.live q = some c)
    (hdisj : p ∉ w.addrs ∧ p ∉ Q ∧ (0 < w.rm.delCap → p ≠ w.rm.delStack) ∧
      (∀ q o lc, (H_heap q = some o ∨ H_queued q = some o) → o.pay.mpzBuf? = some (p, lc) → False))
    (hm : ((MultiHeapInv rt regs' (AllocMap.erase w.live p) ⋆ lkRtMetaMem rt rm' ⋆
           lkDelStackMem rm' Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
           lkHeapObjsMem H_queued Q) ⋆ F) m) :
    (LkZoneCoreInv rt H_heap Q H_queued extraObjs' extraLive' minCap ⋆ F) m := by
  rcases hdisj with ⟨hp_notA, hp_notQ, hp_neDS, hp_notMpz⟩
  exact lkZoneCore_pack
    { w with
      regs := regs', live := AllocMap.erase w.live p, rm := rm',
      delLen := hdelLen, delLe := hdelLe, hMinCap := hminCap, liveObjs := hliveObjs,
      cap0 := fun h0 => by rw [hrmCap.1] at h0; rw [hrmCap.2]; exact w.cap0 h0,
      capPos := fun hpos => by
        rw [hrmCap.1] at hpos; rw [hrmCap.1, hrmCap.2]; have ⟨a, b, d, e, f⟩ := w.capPos hpos
        exact ⟨a, by rw [AllocMap.erase_ne _ (Ne.symm (hp_neDS hpos))]; exact b, d, e, f⟩,
      extra := fun q c hqc => by
        have ⟨hne, hl⟩ := hextra_sub q c hqc; rw [AllocMap.erase_ne _ hne]; exact hl,
      objWf := fun q o hqo => by
        have hwf_q := w.objWf q o hqo
        have hq_ne : q ≠ p := fun heq => by
          subst heq; rcases hqo with h1 | h2
          · exact hp_notA ((w.domH q).mp ⟨o, h1⟩)
          · exact hp_notQ ((w.domQ q).mp ⟨o, h2⟩)
        refine ⟨hwf_q.1, hwf_q.2.1, hwf_q.2.2.1, hwf_q.2.2.2.1,
          by rw [AllocMap.erase_ne _ hq_ne]; exact hwf_q.2.2.2.2.1, hwf_q.2.2.2.2.2.1,
          fun d l hdl => ?_⟩
        have hd_ne : d ≠ p := fun heq => hp_notMpz q o l hqo (heq ▸ hdl)
        have ⟨a, b, hl⟩ := hwf_q.2.2.2.2.2.2 d l hdl
        exact ⟨a, b, by rw [AllocMap.erase_ne _ hd_ne]; exact hl⟩,
      liveDom := fun q => by
        rw [hrmCap.1, hrmCap.2]; by_cases hqp : q = p
        · subst hqp; refine ⟨fun ⟨_, h⟩ => by simp [AllocMap.erase] at h, ?_⟩
          rintro (h1 | h2 | ⟨hpos, h3⟩ | ⟨c, h4⟩ | ⟨r, o, lc, hro, hmb⟩)
          · exact absurd h1 hp_notA
          · exact absurd h2 hp_notQ
          · exact absurd h3 (hp_neDS hpos)
          · exact absurd rfl (hextra_sub q c h4).1
          · exact False.elim (hp_notMpz r o lc hro hmb)
        · rw [AllocMap.erase_ne _ hqp, w.liveDom q]; simp only [AllocMap.insert_ne _ hqp] } hm

public section

/-- Any memory satisfying `LkTwoZoneInv rt H_heap H_persist ⋆ F` satisfies `LkHasDelCap rt 0 m`. -/
theorem LkTwoZoneInv.hasDelCap_zero {rt : BitVec 64} {H_heap : LkHeapMap}
    {H_persist : LkPersistMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m) : LkHasDelCap rt 0 m := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨m1, m2, hu, hd, ⟨regs, live, rm, addrs, dsRest, dsCapBytes, _, _, _, _, _, _, _, _,
    _, _, _, _, hm1'⟩, hF⟩ := sep_iff.mp (sep_cast hm1 (by ac_rfl) :
      (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m)
  have hm1'' : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
    lkDelStackMem rm [] dsRest dsCapBytes ⋆
    lkHeapObjsMem H_heap addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) m1 := hm1'
  exact ⟨BitVec.ofNat 64 rm.delCap, lkRtMetaMem_load_delCap (sep_cast (sep_iff.mpr ⟨m1, m2, hu, hd,
    hm1'', hF⟩) (by ac_rfl) : (lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs live ⋆
    lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H_heap addrs ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F)) m), Nat.zero_le _⟩

/-- Two-zone lift of `lk_inc_n_wp`: preserves `LkTwoZoneInv rt H_heap H_persist`, leaves read-only
`H_persist` unchanged, and advances `H_heap ↦ H_heap.incAtN p n`. -/
theorem lk_inc_n_twoZone_wp (Γ : Env) (rt p n : BitVec 64)
    (H_heap : LkHeapMap) (H_persist : LkPersistMap) (F : Mem 64 → Prop)
    (m : Mem 64) (Q : Post []) (X : XPost)
    (hvalid : p = 0#64 ∨ isTaggedScalar p = true ∨ n = 0#64 ∨
      (∃ po, H_persist p = some po) ∨ (∃ eo, H_heap p = some eo))
    (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneInv rt (H_heap.incAtN p n.toNat) H_persist ⋆ F) m' → Q () m') :
    Func.wp Γ lk_inc_n.body (p, n, ()) m Q X := by
  apply lk_inc_n_wp Γ; dsimp only [lkIncNSpec]
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true ∨ n = 0#64
  · rw [ite_eq_left hskip]
    have hnoop : H_heap.incAtN p n.toNat = H_heap := by
      unfold LkHeapMap.incAtN; cases hhp : H_heap p with | none => rfl | some eo =>
        rcases sep_pure_l.mp hm with ⟨_, hm1⟩
        obtain ⟨w, _⟩ := lkZoneCore_unpack (lkHeapZoneInv_to_core (sep_cast hm1 (by ac_rfl) :
          (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m)
          (LkTwoZoneInv.hasDelCap_zero hm))
        have ⟨hp0, hsc, _⟩ := w.objWf p eo (Or.inl hhp)
        rcases hskip with rfl | hsc' | rfl
        · exact absurd rfl hp0
        · rw [hsc] at hsc'; exact Bool.noConfusion hsc'
        · simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, lkIncRcN, true_or, ↓reduceIte]
          exact lkHeapMap_insert_self_eq hhp
    rw [hnoop] at hQ; exact hQ m hm
  · rw [ite_eq_right hskip]; rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
    rcases hvalid with hp0 | hsc | hn0 | ⟨po, hPp⟩ | ⟨eo, hHp⟩
    · exact absurd (Or.inl hp0) hskip
    · exact absurd (Or.inr (Or.inl hsc)) hskip
    · exact absurd (Or.inr (Or.inr hn0)) hskip
    · have hnoop : H_heap.incAtN p n.toNat = H_heap := by
        simp [LkHeapMap.incAtN, (hdisjHP p).resolve_right (by simp [hPp])]
      have ⟨_, _, hrc0, G, hmG, hRe⟩ := lkPersistMem_open hPp (sep_cast hm1 (by ac_rfl) :
        (LkPersistMem H_persist ⋆ (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ F)) m)
      refine ⟨po.hdr, G, hmG, fun m' hm' => ?_⟩
      rw [lkIncRcN_persistent_noop po.hdr n.toNat hrc0] at hm'; rw [hnoop] at hQ
      exact hQ m' (sep_pure_l.mpr ⟨hdisjHP, sep_cast (hRe m' hm') (by ac_rfl)⟩)
    · have hcore := lkHeapZoneInv_to_core (sep_cast hm1 (by ac_rfl) :
        (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m)
        (LkTwoZoneInv.hasDelCap_zero hm)
      have hrc0 : eo.hdr.rc ≠ 0#32 := by
        obtain ⟨w, _⟩ := lkZoneCore_unpack hcore; exact (w.objWf p eo (Or.inl hHp)).2.2.2.1
      have htag_oth : (lkIncRcN eo.hdr n.toNat).tag = eo.hdr.tag ∧
          (lkIncRcN eo.hdr n.toNat).other = eo.hdr.other := by
        unfold lkIncRcN
        by_cases h1 : n.toNat = 0 ∨ eo.hdr.rc = 0#32
        · rw [ite_eq_left h1]; exact ⟨rfl, rfl⟩
        · rw [ite_eq_right h1]
          by_cases h2 : eo.hdr.rc.toNat < 2 ^ 31
          · rw [ite_eq_left h2]
            by_cases h3 : eo.hdr.rc.toNat + n.toNat < 2 ^ 31 <;> simp [h3]
          · rw [ite_eq_right h2]
            by_cases h3 : eo.hdr.rc.toNat ≤ lkRcSticky.toNat
            · rw [ite_eq_left h3]; exact ⟨rfl, rfl⟩
            · rw [ite_eq_right h3]
              by_cases h4 : n.toNat < eo.hdr.rc.toNat - lkRcSticky.toNat <;> simp [h4]
      obtain ⟨G, hmG, hRe⟩ := lkZoneCore_update_hdr hHp (lkIncRcN_never_zero eo.hdr n.toNat hrc0)
        htag_oth.1 htag_oth.2 hcore
      refine ⟨eo.hdr, G, hmG, fun m' hm' => hQ m' ?_⟩
      rw [show H_heap.incAtN p n.toNat =
        LkHeapMap.insert H_heap p { eo with hdr := lkIncRcN eo.hdr n.toNat } by
          simp [LkHeapMap.incAtN, hHp]]
      refine sep_pure_l.mpr ⟨fun q => by
        by_cases hqp : q = p
        · subst hqp; exact Or.inr ((hdisjHP q).resolve_left (by simp [hHp]))
        · rw [lkHeapMap_insert_ne _ hqp]; exact hdisjHP q,
        sep_cast (lkCore_to_heapZoneInv (hRe m' hm')) (by ac_rfl)⟩

private theorem lkHasDelCap_of_meta {rt : BitVec 64} {rm : LkRtMeta} {minCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hmin : minCap ≤ rm.delCap) (hlt : rm.delCap < 2 ^ 64)
    (hm : (lkRtMetaMem rt rm ⋆ F) m) : LkHasDelCap rt minCap m :=
  ⟨BitVec.ofNat 64 rm.delCap, lkRtMetaMem_load_delCap hm,
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hmin⟩

/-- Convert post-`lk_rt_init` empty `LkRuntime` memory directly into `LkTwoZoneInv`
(`H_heap = empty`, `H_persist = empty`). -/
theorem lkRtInit_to_twoZone {rt : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MultiHeapInv rt [] AllocMap.empty ⋆
      lkRtMetaMem rt { delStack := 0#64, delLen := 0, delCap := 0,
                       liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆ R) m) :
    (LkTwoZoneInv rt LkHeapMap.empty LkPersistMap.empty ⋆ R) m := by
  refine sep_pure_l.mpr ⟨fun _ => Or.inl rfl, ?_⟩
  have hP : ∀ m0, emp m0 → LkPersistMem LkPersistMap.empty m0 := fun m0 hm0 =>
    ⟨[], List.nodup_nil, fun _ => by simp [LkPersistMap.empty],
      fun _ _ h => by simp [LkPersistMap.empty] at h, hm0⟩
  have hZ : (LkHeapZoneInv rt LkHeapMap.empty [] LkHeapMap.empty ⋆ R) m := by
    obtain ⟨m1, m2, hu, hd, hm1, hR⟩ := sep_iff.mp (sep_cast hm (by ac_rfl) :
      ((MultiHeapInv rt [] AllocMap.empty ⋆
        lkRtMetaMem rt { delStack := 0#64, delLen := 0, delCap := 0,
                         liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 }) ⋆ R) m)
    refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨[], AllocMap.empty,
      { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0, liveMpzLimbs := 0,
        oomDrops := 0 }, [], [], 0, List.nodup_nil, List.nodup_nil, fun _ => Or.inl rfl,
      fun _ => by simp [LkHeapMap.empty], fun _ => by simp [LkHeapMap.empty], rfl, Nat.zero_le _,
      rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun h => by dsimp only at h; omega,
      fun _ _ h => by rcases h with h | h <;> simp [LkHeapMap.empty] at h,
      fun _ => by simp [AllocMap.empty, LkHeapMap.empty], ?_⟩, hR⟩
    simp only [↓reduceIte, lkHeapObjsMem, sep_emp]; exact hm1
  have hZ' : ((LkHeapZoneInv rt LkHeapMap.empty [] LkHeapMap.empty ⋆ R) ⋆
      LkPersistMem LkPersistMap.empty) m :=
    sep_mono2 (fun _ h => h) hP m (by rwa [sep_emp])
  sep_ac hZ'

/-- Two-zone lift of `lk_rt_add_region`: registers a backing memory region directly under
`LkTwoZoneInv rt H_heap H_persist`, preserving `LkHasDelCap rt minCap`. -/
theorem lk_rt_add_region_twoZone_wp (Γ : Env)
    (hAdd : Γ.Has "c0_mheap_add_region" c0MheapAddRegionSpec)
    (rt base len : BitVec 64) (H_heap : LkHeapMap) (H_persist : LkPersistMap)
    (minCap : Nat) (F : Mem 64 → Prop) (m : Mem 64) (Qpost : Post [i64]) (X : XPost)
    (hcap : LkHasDelCap rt minCap m)
    (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ region base len.toNat ⋆ F) m)
    (hPost : ∀ ok m',
      ((ok = 0#64 ∧ LkHasDelCap rt minCap m' ∧
        (LkTwoZoneInv rt H_heap H_persist ⋆ region base len.toNat ⋆ F) m') ∨
       (ok = 1#64 ∧ LkHasDelCap rt minCap m' ∧
        (LkTwoZoneInv rt H_heap H_persist ⋆ F) m')) → Qpost (ok, ()) m') :
    Func.wp Γ lk_rt_add_region.body (rt, base, len, ()) m Qpost X := by
  have hm0 : (LkTwoZoneInv rt H_heap H_persist ⋆ (region base len.toNat ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  rcases sep_pure_l.mp hm0 with ⟨hdisjHP, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (lkHeapZoneInv_to_core (sep_cast hm1 (by ac_rfl) :
    (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆
     (LkPersistMem H_persist ⋆ region base len.toNat ⋆ F)) m) hcap)
  apply lk_rt_add_region_wp Γ hAdd; dsimp only [lkRtAddRegionSpec, c0MheapAddRegionSpec]
  refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F,
    by dsimp only [LkZoneCoreData.mem] at hmW; sep_ac hmW, fun ok m' hres => hPost ok m' ?_⟩
  have hlt64 : w.rm.delCap < 2 ^ 64 := by
    by_cases h0 : w.rm.delCap = 0; · omega
    · have ⟨_, _, _, _, _⟩ := w.capPos (by omega); omega
  rcases hres with ⟨rfl, _, hm'⟩ | ⟨rfl, _, _, _, _, _, hm'⟩
  · left
    have hcap' : LkHasDelCap rt minCap m' := lkHasDelCap_of_meta w.hMinCap hlt64 (by
      exact (sep_cast hm' (by ac_rfl) : (lkRtMetaMem rt w.rm ⋆ (MultiHeapInv rt w.regs w.live ⋆
        region base len.toNat ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        LkPersistMem H_persist ⋆ F)) m'))
    refine ⟨rfl, hcap', ?_⟩
    have htz : (LkTwoZoneInv rt H_heap H_persist ⋆ (region base len.toNat ⋆ F)) m' :=
      sep_pure_l.mpr ⟨hdisjHP, sep_cast (lkCore_to_heapZoneInv (lkZoneCore_pack w
        (F := LkPersistMem H_persist ⋆ region base len.toNat ⋆ F)
        (by dsimp only [LkZoneCoreData.mem]; sep_ac hm'))) (by ac_rfl)⟩
    exact sep_cast htz (by rw [sep_assoc])
  · right
    let rNew : RegionEntry :=
      { h := base + BitVec.ofNat 64 (initPad base), base := base, cap := len.toNat,
        live := AllocMap.empty }
    have hcap' : LkHasDelCap rt minCap m' := lkHasDelCap_of_meta w.hMinCap hlt64 (by
      exact (sep_cast hm' (by ac_rfl) : (lkRtMetaMem rt w.rm ⋆
        (MultiHeapInv rt (w.regs ++ [rNew]) w.live ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         LkPersistMem H_persist ⋆ F)) m'))
    refine ⟨rfl, hcap', sep_pure_l.mpr ⟨hdisjHP, ?_⟩⟩
    let w' : LkZoneCoreData rt H_heap [] LkHeapMap.empty 0 AllocMap.empty minCap :=
      { w with regs := w.regs ++ [rNew] }
    exact sep_cast (lkCore_to_heapZoneInv (lkZoneCore_pack w' (F := LkPersistMem H_persist ⋆ F)
      (by dsimp only [LkZoneCoreData.mem, w']; sep_ac hm'))) (by ac_rfl)

/-- WP soundness proof for `lk_rt_reserve_del_stack` against `lkRtReserveDelStackSpec`:
pre-reserves `rt->del_stack` capacity `≥ min_cap` directly over `LkTwoZoneInv` (establishing
`LkHasDelCap rt min_cap` on `1#64` and preserving `LkTwoZoneInv` unchanged on `0#64`). -/
theorem lk_rt_reserve_del_stack_wp (Γ : Env)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) :
    ∀ xs m Qpost X, lkRtReserveDelStackSpec xs m Qpost X →
      Func.wp Γ lk_rt_reserve_del_stack.body xs m Qpost X := by
  dsimp [lk_rt_reserve_del_stack]; rintro ⟨rt, minCap, ⟨⟩⟩ m Qpost X
    ⟨H_heap, H_persist, F, hm, hPost⟩
  rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (lkHeapZoneInv_to_core (sep_cast hm1 (by ac_rfl) :
    (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m)
    (LkTwoZoneInv.hasDelCap_zero hm))
  have hcap_lt64 : w.rm.delCap < 2 ^ 64 := by
    by_cases h0 : w.rm.delCap = 0; · omega
    · have ⟨_, _, _, _, _⟩ := w.capPos (by omega); omega
  have hcap_tn : (BitVec.ofNat 64 w.rm.delCap).toNat = w.rm.delCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  have hmW_orig := hmW
  dsimp only [LkZoneCoreData.mem] at hmW; unfold lkRtMetaMem at hmW
  unfold Func.wp lk_rt_reserve_del_stack_body
  by_cases hle : minCap.toNat ≤ w.rm.delCap
  · have hule : minCap.ule (BitVec.ofNat 64 w.rm.delCap) = true := by
      unfold BitVec.ule; rw [hcap_tn]; simp [hle]
    have hcap_m : LkHasDelCap rt minCap.toNat m := lkHasDelCap_of_meta hle hcap_lt64
      (by dsimp only [LkZoneCoreData.mem] at hmW_orig
          exact (sep_cast hmW_orig (by ac_rfl) : (lkRtMetaMem rt w.rm ⋆
            (MultiHeapInv rt w.regs w.live ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
             lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
             LkPersistMem H_persist ⋆ F)) m))
    sym => fsteps; tactic => right; exact ⟨rfl, hcap_m, hm⟩
  · have hule : minCap.ule (BitVec.ofNat 64 w.rm.delCap) = false := by
      unfold BitVec.ule; rw [hcap_tn]; simp [hle]
    by_cases hbig : 0x10000000 < minCap.toNat
    · have hugt : (0x10000000#64 : BitVec 64).ult minCap = true := by
        unfold BitVec.ult; simp [hbig]
      sym => fsteps; tactic => left; exact ⟨rfl, hm⟩
    · have hugt : (0x10000000#64 : BitVec 64).ult minCap = false := by
        unfold BitVec.ult; simp [hbig]
      let newCapNat := if minCap.toNat < 16 then 16 else minCap.toNat
      have hnc_gt : w.rm.delCap < newCapNat := by dsimp only [newCapNat]; split <;> omega
      have hnc_le : newCapNat ≤ 0x10000000 := by dsimp only [newCapNat]; split <;> omega
      have hnc_ge_min : minCap.toNat ≤ newCapNat := by dsimp only [newCapNat]; split <;> omega
      have hds_disj : 0 < w.rm.delCap →
          w.rm.delStack ∉ w.addrs ∧
          ∀ q o lc, H_heap q = some o → o.pay.mpzBuf? = some (w.rm.delStack, lc) → False := by
        intro hpos
        have ⟨_, _, _, _, hsum⟩ := w.capPos hpos
        have hH : (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
            (lkHeapObjsMem H_heap w.addrs ⋆ (MultiHeapInv rt w.regs w.live ⋆
             lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
             LkPersistMem H_persist ⋆ F))) m := by
          dsimp only [LkZoneCoreData.mem] at hmW_orig; sep_ac hmW_orig
        refine ⟨fun hmem => ?_, fun q o lc hHq hmb => ?_⟩
        · obtain ⟨o, hHo⟩ := (w.domH w.rm.delStack).mpr hmem
          exact sep_disjoint_mem_ne hH (fun _ => lkDelStackMem_mem_base hpos hsum)
            (fun _ h => sep_mem_of_left h (fun _ => lkHeapObjsMem_mem_of_mem w.nd hmem hHo)) rfl
        · obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp (by
            dsimp only [LkZoneCoreData.mem] at hmW_orig
            exact (sep_cast hmW_orig (by ac_rfl) : (MultiHeapInv rt w.regs w.live ⋆
              (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
               lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
               LkPersistMem H_persist ⋆ F)) m))
          have hlc_pos : 0 < lc := by
            have := multiHeapInv_live_ge16 hmh
              ((w.objWf q o (Or.inl hHq)).2.2.2.2.2.2 w.rm.delStack lc hmb).2.2; omega
          exact sep_disjoint_mem_ne hH (fun _ => lkDelStackMem_mem_base hpos hsum)
            (fun _ h => sep_mem_of_left h (fun _ => lkHeapObjsMem_mem_mpzBuf_of_mem w.nd
              ((w.domH q).mp ⟨o, hHq⟩) hHq hmb hlc_pos)) rfl
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
          (fun v m1 => v = BitVec.ofNat 64 newCapNat ∧ m1 = m) ?_ ?_
        · intro _J v m1 ⟨hv, rfl⟩; subst hv
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
            exact c0MheapRealloc_delStack (Q := [])
              (F := lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H_heap w.addrs ⋆
                    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F)
              (Nat.zero_le _) hnc_gt hnc_le w.cap0 w.capPos
              (by unfold lkRtMetaMem; sep_ac hmW) fun np m2 hres => by
              dsimp only; rcases hres with ⟨rfl, _, hm2⟩ |
                ⟨hnp_ne, regs', newCapBytes, dsR', hgeom, hnp_al, hsz_le', hnp_fit, hdsR'_len,
                 hlive_none, hm2⟩
              · sym => fsteps; tactic =>
                  left; refine ⟨rfl, sep_pure_l.mpr ⟨hdisjHP, ?_⟩⟩
                  exact sep_cast (lkCore_to_heapZoneInv (lkZoneCore_pack w
                    (F := LkPersistMem H_persist ⋆ F)
                    (by dsimp only [LkZoneCoreData.mem]; sep_ac hm2))) (by ac_rfl)
              · dsimp only at hm2; unfold lkRtMetaMem at hm2
                sym => fsteps; tactic =>
                  rename_i m3 hm3
                  let live1 := if w.rm.delCap = 0 then AllocMap.insert w.live np newCapBytes
                    else AllocMap.insert (AllocMap.erase w.live w.rm.delStack) np newCapBytes
                  let rm1 := { w.rm with delStack := np, delCap := newCapNat }
                  have hlive_pres : ∀ q c, w.live q = some c →
                      (0 < w.rm.delCap → q ≠ w.rm.delStack) → live1 q = some c := by
                    intro q c hq hne_ds; dsimp only [live1]
                    by_cases hcz : w.rm.delCap = 0
                    · rw [ite_eq_left hcz] at hlive_none ⊢
                      have hq_ne : q ≠ np := fun heq => by
                        subst heq; rw [hlive_none] at hq; nomatch hq
                      rw [AllocMap.insert_ne _ hq_ne]; exact hq
                    · rw [ite_eq_right hcz] at hlive_none ⊢
                      have hq_ne_ds : q ≠ w.rm.delStack := hne_ds (by omega)
                      have hq_er : (AllocMap.erase w.live w.rm.delStack) q = some c := by
                        rw [AllocMap.erase_ne _ hq_ne_ds]; exact hq
                      have hq_ne : q ≠ np := fun heq => by
                        subst heq; rw [hlive_none] at hq_er; nomatch hq_er
                      rw [AllocMap.insert_ne _ hq_ne]; exact hq_er
                  let w1 : LkZoneCoreData rt H_heap [] LkHeapMap.empty 0 AllocMap.empty newCapNat :=
                    { w with
                      regs := regs', live := live1, rm := rm1, dsRest := dsR',
                      dsCapBytes := newCapBytes, delLe := by dsimp only [rm1]; rw [w.delLen]; omega,
                      hMinCap := Nat.le_refl _, cap0 := fun h0 => by dsimp only [rm1] at h0; omega,
                      capPos := fun _ => ⟨hnp_ne, by
                        dsimp only [live1, rm1]; split <;> exact AllocMap.insert_self _ _ _,
                        hsz_le', hnp_fit, hdsR'_len⟩,
                      extra := fun _ _ h => by simp [AllocMap.empty] at h,
                      objWf := fun q o hqo => by
                        rcases hqo with hHq | hQq
                        · have hwf_q := w.objWf q o (Or.inl hHq)
                          refine ⟨hwf_q.1, hwf_q.2.1, hwf_q.2.2.1, hwf_q.2.2.2.1,
                            hlive_pres q o.cap hwf_q.2.2.2.2.1 (fun hpos heq =>
                              (hds_disj hpos).1 (heq ▸ (w.domH q).mp ⟨o, hHq⟩)),
                            hwf_q.2.2.2.2.2.1, fun d l hdl => ?_⟩
                          have ⟨a, b, hl⟩ := hwf_q.2.2.2.2.2.2 d l hdl
                          exact ⟨a, b, hlive_pres d l hl (fun hpos heq =>
                            (hds_disj hpos).2 q o l hHq (heq ▸ hdl))⟩
                        · simp [LkHeapMap.empty] at hQq,
                      liveDom := fun q => by
                        dsimp only [live1, rm1]; by_cases hqn : q = np
                        · subst hqn
                          have hsome : ∃ c, (if w.rm.delCap = 0 then
                              AllocMap.insert w.live q newCapBytes else
                              AllocMap.insert (AllocMap.erase w.live w.rm.delStack) q newCapBytes)
                              q = some c := by
                            split <;> exact ⟨newCapBytes, AllocMap.insert_self _ _ _⟩
                          exact ⟨fun _ => Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)), fun _ => hsome⟩
                        · by_cases hcz : w.rm.delCap = 0
                          · rw [ite_eq_left hcz, AllocMap.insert_ne _ hqn, w.liveDom q]
                            simp [hcz, hqn]
                          · rw [ite_eq_right hcz, AllocMap.insert_ne _ hqn]
                            by_cases hqd : q = w.rm.delStack
                            · subst hqd; refine ⟨fun ⟨_, h⟩ => by simp [AllocMap.erase] at h, ?_⟩
                              rintro (h1 | h2 | ⟨_, h3⟩ | ⟨_, h4⟩ | ⟨r, o, lc, hro, hmb⟩)
                              · exact absurd h1 (hds_disj (by omega)).1
                              · nomatch h2
                              · exact absurd h3 hqn
                              · simp [AllocMap.empty] at h4
                              · rcases hro with h1 | h2
                                · exact False.elim ((hds_disj (by omega)).2 r o lc h1 hmb)
                                · simp [LkHeapMap.empty] at h2
                            · rw [AllocMap.erase_ne _ hqd, w.liveDom q]
                              simp [hqn, hqd] }
                  have hhm3 : (w1.mem ⋆ (LkPersistMem H_persist ⋆ F)) m3 := by
                    dsimp only [LkZoneCoreData.mem, w1]; unfold lkRtMetaMem lkDelStackMem
                    dsimp only [rm1]; rw [ite_eq_right (by omega : newCapNat ≠ 0)]
                    sep_ac hm3
                  have hcap3 : LkHasDelCap rt minCap.toNat m3 :=
                    lkHasDelCap_of_meta (rm := rm1) hnc_ge_min (by dsimp only [rm1]; omega) (by
                      dsimp only [LkZoneCoreData.mem, w1] at hhm3
                      exact (sep_cast hhm3 (by ac_rfl) : (lkRtMetaMem rt rm1 ⋆
                        (MultiHeapInv rt regs' live1 ⋆ lkDelStackMem rm1 [] dsR' newCapBytes ⋆
                         lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
                         LkPersistMem H_persist ⋆ F)) m3))
                  right; refine ⟨rfl, hcap3, sep_pure_l.mpr ⟨hdisjHP, ?_⟩⟩
                  exact sep_cast (lkCore_to_heapZoneInv (lkZoneCore_pack w1 hhm3)) (by ac_rfl)
        · intro J hJ; by_cases hlt16 : minCap.toNat < 16
          · have hult16 : minCap.ult 16#64 = true := by unfold BitVec.ult; simp [hlt16]
            have hnc16 : newCapNat = 16 := by simp [newCapNat, hlt16]
            sym => fsteps; tactic => exact ⟨by rw [hnc16]; rfl, rfl⟩
          · have hult16 : minCap.ult 16#64 = false := by unfold BitVec.ult; simp [hlt16]
            have hncM : newCapNat = minCap.toNat := by simp [newCapNat, hlt16]
            sym => fsteps; tactic =>
              have hbv : minCap = BitVec.ofNat 64 newCapNat := by
                rw [hncM]; exact BitVec.eq_of_toNat_eq
                  (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt minCap.isLt])
              exact ⟨hbv, rfl⟩

/-- Two-zone lift of `lkAllocCtorSpec`: allocates a fresh `LkCtor` (`m_rc = 1`, `numObjs` boxed
`1#64` child slots, `scalarSz` scalar bytes) inside `LkTwoZoneInv`, preserving all `LkHasDelCap`. -/
theorem lkAllocCtorSpec_twoZone
    (rt : BitVec 64) (tag numObjs scalarSz : BitVec 32)
    (H_heap : LkHeapMap) (H_persist : LkPersistMap)
    (F : Mem 64 → Prop) (m : Mem 64) (Qpost : Post [i64]) (X : XPost)
    (htag : tag.toNat ≤ lkMaxCtorTag) (hno : numObjs.toNat ≤ lkMaxCtorNumObjs)
    (hsc : scalarSz.toNat ≤ lkMaxCtorScalarsSize)
    (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m)
    (hPost : ∀ p m',
      ((p = 0#64 ∧ (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') ∧
        (LkTwoZoneInv rt H_heap H_persist ⋆ F) m') ∨
       (p ≠ 0#64 ∧ isTaggedScalar p = false ∧ H_heap p = none ∧ H_persist p = none ∧
        (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') ∧
        ∃ (cap : Nat) (scalars : List UInt8),
          scalars.length = scalarSz.toNat ∧
          lkCtorAlignedSize numObjs.toNat scalarSz.toNat ≤ cap ∧
          let eo : LkHeapObj :=
            { hdr := lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat,
              cap := cap,
              pay := .ctor (List.replicate numObjs.toNat 1#64) scalars }
          (LkTwoZoneInv rt (H_heap.insert p eo) H_persist ⋆ F) m')) →
      Qpost (p, ()) m') :
    lkAllocCtorSpec (rt, tag, numObjs, scalarSz, ()) m Qpost X := by
  rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
  have hcap0 : LkHasDelCap rt 0 m := by
    rcases sep_iff.mp (sep_cast hm1 (by ac_rfl) :
      (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m) with
      ⟨mH, mR, hmu, hd, hHZ, hMR⟩
    rcases hHZ with
      ⟨regs, live, rm, addrs, dsRest, dsCapBytes, _, _, _, _, _, _, _, _, _, _, _, _, hmH⟩
    have hmFull : (lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs live ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H_heap addrs ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ (LkPersistMem H_persist ⋆ F))) m :=
      sep_cast (sep_iff.mpr ⟨mH, mR, hmu, hd, hmH, hMR⟩) (by ac_rfl)
    exact ⟨_, lkRtMetaMem_load_delCap hmFull, Nat.zero_le _⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (lkHeapZoneInv_to_core (sep_cast hm1 (by ac_rfl) :
    (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m) hcap0)
  have hld0 := lkRtMetaMem_load_delCap (sep_cast hmW (by dsimp only [LkZoneCoreData.mem]; ac_rfl) :
    (lkRtMetaMem rt w.rm ⋆ (MultiHeapInv rt w.regs w.live ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F)) m)
  dsimp only [lkAllocCtorSpec]
  rw [ite_eq_right (by omega : ¬ (lkMaxCtorTag < tag.toNat ∨
    lkMaxCtorNumObjs < numObjs.toNat ∨ lkMaxCtorScalarsSize < scalarSz.toNat))]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F,
    by dsimp only [LkZoneCoreData.mem] at hmW; sep_ac hmW, fun p m' hres => hPost p m' ?_⟩
  rcases hres with ⟨rfl, _, hm'⟩ |
    ⟨regs', cap, hgeom, hp_ne, hp_al, hp_sc, hal_le, _, hcap16, _, hp_fit, hlive_none, hm'⟩
  · left
    have hld1 := lkRtMetaMem_load_delCap (sep_cast hm' (by ac_rfl) :
      (lkRtMetaMem rt w.rm ⋆ (MultiHeapInv rt w.regs w.live ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F)) m')
    refine ⟨rfl, fun k ⟨c, hl, hle⟩ => by rw [hld0] at hl; cases hl; exact ⟨_, hld1, hle⟩,
      sep_pure_l.mpr ⟨hdisjHP, ?_⟩⟩
    exact sep_cast (lkCore_to_heapZoneInv (lkZoneCore_pack w (F := LkPersistMem H_persist ⋆ F)
      (by dsimp only [LkZoneCoreData.mem]; sep_ac hm'))) (by ac_rfl)
  · have hraw_le : 8 + numObjs.toNat * 8 + scalarSz.toNat ≤ cap := by
      unfold lkCtorAlignedSize lkCtorRawSize lkAlign8 at hal_le; omega
    let rm1 := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
    have htail_reg : (region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8))
        (cap - (8 + numObjs.toNat * 8)) ⋆
        (MultiHeapInv rt regs' (w.live.insert p cap) ⋆ lkRtMetaMem rt rm1 ⋆
         LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
         array64 (p + 8#64) (List.replicate numObjs.toNat 1#64) ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F)) m' :=
      sep_mono (P' := region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8))
          (cap - (8 + numObjs.toNat * 8)))
        (fun _ hx => lkCtorTailMem_to_region hal_le (by omega) hx)
        (sep_cast hm' (by ac_rfl) : (lkCtorTailMem p numObjs.toNat scalarSz.toNat cap ⋆
          (MultiHeapInv rt regs' (w.live.insert p cap) ⋆ lkRtMetaMem rt rm1 ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
           array64 (p + 8#64) (List.replicate numObjs.toNat 1#64) ⋆
           lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
           lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F)) m')
    rw [region_split_at (a := scalarSz.toNat) (by omega) (by omega), addr_off_add] at htail_reg
    have htail_sp : (region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8)) scalarSz.toNat ⋆
        (region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8 + scalarSz.toNat))
          (cap - (8 + numObjs.toNat * 8 + scalarSz.toNat)) ⋆
         MultiHeapInv rt regs' (w.live.insert p cap) ⋆ lkRtMetaMem rt rm1 ⋆
         LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
         array64 (p + 8#64) (List.replicate numObjs.toNat 1#64) ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F)) m' := by
      rw [show cap - (8 + numObjs.toNat * 8) - scalarSz.toNat =
        cap - (8 + numObjs.toNat * 8 + scalarSz.toNat) by omega] at htail_reg
      sep_ac htail_reg
    obtain ⟨scalars, hm_sc1⟩ := sep_ex_l.mp htail_sp
    obtain ⟨hsc_len, hm_sc2'⟩ := sep_pure_l.mp hm_sc1
    have hm_sc2 : (bytes (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8)) scalars ⋆
        (region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8 + scalarSz.toNat))
          (cap - (8 + numObjs.toNat * 8 + scalarSz.toNat)) ⋆
         MultiHeapInv rt regs' (w.live.insert p cap) ⋆ lkRtMetaMem rt rm1 ⋆
         LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
         array64 (p + 8#64) (List.replicate numObjs.toNat 1#64) ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F)) m' :=
      sep_mono (fun _ h => h.symm) hm_sc2'
    have hp_not_addrs : p ∉ w.addrs := fun hmem => by
      have ⟨c, hc⟩ := (w.liveDom p).mpr (Or.inl hmem); rw [hlive_none] at hc; nomatch hc
    have hp_H_none : H_heap p = none := by
      cases hHp : H_heap p with | none => rfl | some o =>
        exact absurd ((w.domH p).mp ⟨o, hHp⟩) hp_not_addrs
    have hp_P_none : H_persist p = none := by
      cases hPp : H_persist p with | none => rfl | some po =>
        have hdisj_m : (LeanObjHdr.bytesRep.atPtr p
              (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
            (LkPersistMem H_persist ⋆
             (lkCtorTailMem p numObjs.toNat scalarSz.toNat cap ⋆
              MultiHeapInv rt regs' (w.live.insert p cap) ⋆ lkRtMetaMem rt rm1 ⋆
              array64 (p + 8#64) (List.replicate numObjs.toNat 1#64) ⋆
              lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
              lkHeapObjsMem LkHeapMap.empty [] ⋆ F))) m' := by sep_ac hm'
        exact False.elim (sep_disjoint_mem_ne hdisj_m
          (fun _ => cell64_mem_base)
          (fun _ h => sep_mem_of_left h (fun m2 hp => by
            have ⟨_, _, _, _, hmP, _⟩ :=
              lkPersistMem_open hPp (m := m2) (F := emp) (by rwa [sep_emp])
            exact sep_mem_of_left hmP (fun _ => cell64_mem_base))) rfl)
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat,
        cap := cap, pay := .ctor (List.replicate numObjs.toNat 1#64) scalars }
    have haddrs_lt : w.addrs.length + 1 < 2 ^ 64 := by
      have hmap_nd : (w.addrs.map BitVec.toNat).Nodup :=
        nodup_map_inj (fun _ _ h => BitVec.eq_of_toNat_eq h) w.nd
      have h0_not : 0 ∉ w.addrs.map BitVec.toNat := fun hmem => by
        obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
        obtain ⟨oq, hHq⟩ := (w.domH q).mpr hq
        exact (w.objWf q oq (Or.inl hHq)).1 (BitVec.eq_of_toNat_eq heq)
      have h1_not : 1 ∉ w.addrs.map BitVec.toNat := fun hmem => by
        obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
        obtain ⟨oq, hHq⟩ := (w.domH q).mpr hq
        have hsc := (w.objWf q oq (Or.inl hHq)).2.1
        rw [BitVec.eq_of_toNat_eq (show q.toNat = (1#64 : BitVec 64).toNat from heq)] at hsc
        exact absurd hsc (by decide)
      have hnd2 : (0 :: 1 :: w.addrs.map BitVec.toNat).Nodup :=
        List.nodup_cons.mpr ⟨by simp [h0_not], List.nodup_cons.mpr ⟨h1_not, hmap_nd⟩⟩
      have hle2 := nodup_lt_len (2 ^ 64) (0 :: 1 :: w.addrs.map BitVec.toNat) hnd2 (fun x hx => by
        simp only [List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | rfl | ⟨q, _, rfl⟩
        · decide
        · decide
        · exact q.isLt)
      simp at hle2; omega
    have hrm_live :
        (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat = (p :: w.addrs).length + 0 + 0 := by
      have hlo := w.liveObjs; simp at hlo
      rw [hlo, BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp
    have heo_wf : eo.pay.Wf eo.hdr eo.cap := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr]
      refine ⟨?_, ?_, by simp; omega, by simp [hsc_len]; exact hraw_le, by omega⟩
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxCtorTag at htag; omega)]
        exact htag
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxCtorNumObjs at hno; omega)]
        simp
    have hcongr := lkHeapObjsMem_congr w.addrs fun q hq =>
      (lkHeapMap_insert_ne H_heap (p := p) (q := q)
        (fun hqp => hp_not_addrs (hqp ▸ hq)) eo).symm
    let w1 : LkZoneCoreData rt (H_heap.insert p eo) [] LkHeapMap.empty 0 AllocMap.empty 0 :=
      { w with
        regs := regs', live := AllocMap.insert w.live p cap, rm := rm1, addrs := p :: w.addrs,
        nd := List.nodup_cons.mpr ⟨hp_not_addrs, w.nd⟩,
        disjHQ := fun _ => Or.inr rfl,
        domH := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp [lkHeapMap_insert_self]
          · simp only [lkHeapMap_insert_ne _ hqp, List.mem_cons, hqp, false_or]; exact w.domH q,
        liveObjs := hrm_live,
        capPos := fun hpos => by
          have ⟨a, b, d, e, f⟩ := w.capPos hpos
          have hne : w.rm.delStack ≠ p := fun heq => by
            subst heq; rw [hlive_none] at b; nomatch b
          exact ⟨a, by rw [AllocMap.insert_ne _ hne]; exact b, d, e, f⟩,
        extra := fun _ _ h => by simp [AllocMap.empty] at h,
        objWf := fun q o hqo => by
          rcases hqo with hHq | hQq
          · by_cases hqp : q = p
            · subst hqp; rw [lkHeapMap_insert_self, Option.some.injEq] at hHq; subst hHq
              refine ⟨hp_ne, hp_sc, hp_al, ?_, AllocMap.insert_self _ _ _, heo_wf,
                fun _ _ h => by simp [eo, LkObjPayload.mpzBuf?] at h⟩
              dsimp only [eo, lkMkCtorHdr]; decide
            · rw [lkHeapMap_insert_ne _ hqp] at hHq
              have hwf_q := w.objWf q o (Or.inl hHq)
              refine ⟨hwf_q.1, hwf_q.2.1, hwf_q.2.2.1, hwf_q.2.2.2.1,
                by rw [AllocMap.insert_ne _ hqp]; exact hwf_q.2.2.2.2.1,
                hwf_q.2.2.2.2.2.1, fun d l hdl => ?_⟩
              have ⟨a, b, hl⟩ := hwf_q.2.2.2.2.2.2 d l hdl
              have hd_ne : d ≠ p := fun heq => by subst heq; rw [hlive_none] at hl; nomatch hl
              exact ⟨a, b, by rw [AllocMap.insert_ne _ hd_ne]; exact hl⟩
          · simp [LkHeapMap.empty] at hQq,
        liveDom := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp [AllocMap.insert_self]
          · rw [AllocMap.insert_ne _ hqp, w.liveDom q]
            refine or5_congr (by simp [hqp]) Iff.rfl Iff.rfl Iff.rfl ⟨?_, ?_⟩
            · rintro ⟨r, o, lc, hro, hmb⟩; rcases hro with h1 | h2
              · have hr_ne : r ≠ p := fun heq => by subst heq; rw [hp_H_none] at h1; nomatch h1
                exact ⟨r, o, lc, Or.inl (by rw [lkHeapMap_insert_ne _ hr_ne]; exact h1), hmb⟩
              · simp [LkHeapMap.empty] at h2
            · rintro ⟨r, o, lc, hro, hmb⟩; rcases hro with h1 | h2
              · by_cases hrp : r = p
                · subst hrp; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
                  simp [eo, LkObjPayload.mpzBuf?] at hmb
                · rw [lkHeapMap_insert_ne _ hrp] at h1; exact ⟨r, o, lc, Or.inl h1, hmb⟩
              · simp [LkHeapMap.empty] at h2 }
    have hhm' : (w1.mem ⋆ (LkPersistMem H_persist ⋆ F)) m' := by
      dsimp only [LkZoneCoreData.mem, w1]
      rw [show lkHeapObjsMem (H_heap.insert p eo) (p :: w.addrs) =
            (eo.atPtr p ⋆ lkHeapObjsMem (H_heap.insert p eo) w.addrs) by
          simp [lkHeapObjsMem, LkHeapMap.insert], ← hcongr]
      unfold LkHeapObj.atPtr LkObjPayload.atPtr eo; dsimp only
      simp only [List.length_replicate, hsc_len]
      change (MultiHeapInv rt regs' (w.live.insert p cap) ⋆ lkRtMetaMem rt rm1 ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        ((LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
          (array64 (p + 8#64) (List.replicate numObjs.toNat 1#64) ⋆
           bytes (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8)) scalars ⋆
           region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8 + scalarSz.toNat))
             (cap - (8 + numObjs.toNat * 8 + scalarSz.toNat)))) ⋆
         lkHeapObjsMem H_heap w.addrs) ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ (LkPersistMem H_persist ⋆ F)) m'
      sep_ac hm_sc2
    have hld2 := lkRtMetaMem_load_delCap (by
      dsimp only [LkZoneCoreData.mem, w1] at hhm'
      exact (sep_cast hhm' (by ac_rfl) : (lkRtMetaMem rt rm1 ⋆
        (MultiHeapInv rt regs' (w.live.insert p cap) ⋆ lkDelStackMem rm1 [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem (H_heap.insert p eo) (p :: w.addrs) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         LkPersistMem H_persist ⋆ F)) m'))
    right
    refine ⟨hp_ne, hp_sc, hp_H_none, hp_P_none,
      fun k ⟨c, hl, hle⟩ => by rw [hld0] at hl; cases hl; exact ⟨_, hld2, hle⟩,
      cap, scalars, hsc_len, hal_le, ?_⟩
    refine sep_pure_l.mpr ⟨fun q => by
      by_cases hqp : q = p; · subst hqp; exact Or.inr hp_P_none
      · rw [lkHeapMap_insert_ne _ hqp]; exact hdisjHP q,
      sep_cast (lkCore_to_heapZoneInv (lkZoneCore_pack w1 hhm')) (by ac_rfl)⟩

/-- WP soundness proof for `lk_dec_child` against `lkDecChildSpec`. -/
theorem lk_dec_child_wp (Γ : Env) (hDelPush : Γ.Has "lk_del_push" lkDelPushSpec) :
    ∀ xs m Qpost X, lkDecChildSpec xs m Qpost X → Func.wp Γ lk_dec_child.body xs m Qpost X := by
  dsimp [lk_dec_child]; rintro ⟨rt, c, ⟨⟩⟩ m Qpost X
    ⟨H_heap, H_queued, H_heap', H_queued', H_persist, Q, Q', extraObjs, minCap, extraLive, R,
      hdisjHP, hstep, hQ'le, hm, hPost⟩
  unfold Func.wp lk_dec_child_body
  by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
  · unfold lkDecChildStep at hstep; rw [ite_eq_left hskip] at hstep
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
    rcases hskip with rfl | hsc; · sym => fsteps; tactic => exact hm
    · have hand := (isTaggedScalar_iff_and1_ne c).mp hsc
      by_cases hc0 : c = 0#64; · subst hc0; exact absurd rfl hand
      · sym => fsteps; tactic => exact hm
  · unfold lkDecChildStep at hstep; rw [ite_eq_right hskip] at hstep
    have ⟨hc0, hsc_ne⟩ := not_or.mp hskip
    have hand0 := (isTaggedScalar_false_iff_and1_eq c).mp (Bool.eq_false_iff.mpr hsc_ne)
    cases hPc : H_persist c with
    | some po =>
        rw [hPc] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        have ⟨_, _, hrc0, G, hmG, _⟩ := lkPersistMem_open hPc (sep_cast hm (by ac_rfl) :
          (LkPersistMem H_persist ⋆
            (LkZoneCoreInv rt H_heap Q H_queued extraObjs extraLive minCap ⋆ R)) m)
        change (cell64 c po.hdr.toWord ⋆ G) m at hmG
        have hrc64 : po.hdr.toWord &&& 0xFFFFFFFF#64 = 0#64 := by
          rw [leanObjHdr_toWord_low32]; exact (bv32_setWidth64_eq_zero_iff po.hdr.rc).mpr hrc0
        sym => fsteps; tactic => exact hm
    | none =>
        rw [hPc] at hstep
        cases hHc : H_heap c with
        | none => rw [hHc] at hstep; nomatch hstep
        | some eo =>
            rw [hHc] at hstep; dsimp only at hstep
            obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm (by ac_rfl) :
              (LkZoneCoreInv rt H_heap Q H_queued extraObjs extraLive minCap ⋆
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
            · rw [ite_eq_left hlast] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, rfl⟩
              have hq_lt_cap : Q.length < w.rm.delCap := by
                have := w.hMinCap; simp at hQ'le; omega
              have hpush : wp Γ Qpost X
                  (Expr.call (as := [i64, i64]) (bs := [i64]) "lk_del_push"
                    (Arg.var rt, Arg.var c, ()) fun r => Expr.ret (Arg.var r.fst, ())) m := by
                apply wp_call_of_spec; apply hDelPush; dsimp only [vals, Arg.val, lkDelPushSpec]
                refine ⟨w.regs, w.live, w.rm, Q, w.dsRest, w.dsCapBytes,
                  eo.atPtr c ⋆ lkHeapObjsMem H_heap (w.addrs.erase c) ⋆ lkHeapObjsMem H_queued Q ⋆
                  LkPersistMem H_persist ⋆ R, w.delLen, w.delLe, w.cap0, w.capPos, ?_, ?_⟩
                · unfold LkHeapObj.atPtr
                  change (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
                    lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
                    ((cell64 c eo.hdr.toWord ⋆ eo.pay.atPtr c eo.cap) ⋆
                      lkHeapObjsMem H_heap (w.addrs.erase c) ⋆ lkHeapObjsMem H_queued Q ⋆
                      LkPersistMem H_persist ⋆ R)) m
                  sep_ac hm_c
                · rw [ite_eq_left hq_lt_cap]; intro m1 hm1
                  sym => fsteps; tactic =>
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
                      (lkHeapMap_insert_ne H_queued (p := c) (q := q)
                        (fun heq => by subst heq; exact hc_notQ hq) eo).symm
                    have hlen_er : (w.addrs.erase c).length + 1 = w.addrs.length := by
                      rw [List.length_erase_of_mem hc_mem]
                      have := List.length_pos_of_mem hc_mem; omega
                    let w' : LkZoneCoreData rt (LkHeapMap.erase H_heap c) (Q ++ [c])
                        (LkHeapMap.insert H_queued c eo) extraObjs extraLive minCap :=
                      { w with
                        rm := { w.rm with delLen := Q.length + 1 }, addrs := w.addrs.erase c,
                        dsRest := w.dsRest.tail, nd := List.Nodup.erase c w.nd, qnd := hqnd',
                        disjHQ := fun q => by
                          by_cases hqc : q = c
                          · subst hqc; exact Or.inl (lkHeapMap_erase_self _ _)
                          · rw [lkHeapMap_erase_ne _ hqc, lkHeapMap_insert_ne _ hqc]
                            exact w.disjHQ q,
                        domH := fun q => by
                          by_cases hqc : q = c
                          · subst hqc
                            exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
                              fun h => absurd h (List.Nodup.not_mem_erase w.nd)⟩
                          · simp only [lkHeapMap_erase_ne _ hqc, List.mem_erase_of_ne hqc]
                            exact w.domH q,
                        domQ := fun q => by
                          by_cases hqc : q = c
                          · subst hqc; simp [lkHeapMap_insert_self]
                          · simp only [lkHeapMap_insert_ne _ hqc, List.mem_append,
                              List.mem_singleton, hqc, or_false]; exact w.domQ q,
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
                            · rw [lkHeapMap_insert_self, Option.some.injEq] at h2
                              subst h2; exact hwf_c
                          · rcases hqo with h1 | h2
                            · rw [lkHeapMap_erase_ne _ hqc] at h1; exact w.objWf q o (Or.inl h1)
                            · rw [lkHeapMap_insert_ne _ hqc] at h2; exact w.objWf q o (Or.inr h2),
                        liveDom := fun q => by
                          rw [w.liveDom q]
                          have hsm :
                              (q ∈ w.addrs ∨ q ∈ Q) ↔ (q ∈ w.addrs.erase c ∨ q ∈ Q ++ [c]) := by
                            by_cases hqc : q = c; · subst hqc; simp [hc_mem]
                            · simp [List.mem_erase_of_ne hqc, hqc]
                          have hsmp : ∀ r o, (H_heap r = some o ∨ H_queued r = some o) ↔
                              ((LkHeapMap.erase H_heap c) r = some o ∨
                               (LkHeapMap.insert H_queued c eo) r = some o) := fun r o => by
                            by_cases hrc : r = c
                            · subst hrc; simp [hHc, (w.disjHQ r).resolve_left (by simp [hHc]),
                                lkHeapMap_erase_self, lkHeapMap_insert_self]
                            · simp [lkHeapMap_erase_ne _ hrc, lkHeapMap_insert_ne _ hrc]
                          exact or5_congr_ab hsm
                            ⟨fun ⟨r, o, lc, hro, hmb⟩ => ⟨r, o, lc, (hsmp r o).mp hro, hmb⟩,
                             fun ⟨r, o, lc, hro, hmb⟩ => ⟨r, o, lc, (hsmp r o).mpr hro, hmb⟩⟩ }
                    refine sep_cast
                      (lkZoneCore_pack w' (F := LkPersistMem H_persist ⋆ R) ?_) (by ac_rfl)
                    dsimp only [LkZoneCoreData.mem, w']
                    rw [lkHeapObjsMem_append_singleton _ Q c (lkHeapMap_insert_self _ c eo),
                      ← hcongrH, ← hcongrQ]; sep_ac hm1
              unfold lkRcIsLastRef lkRcLastMt at hlast
              simp only [Bool.or_eq_true, beq_iff_eq] at hlast
              sym => fsteps_nogrp; ftactic =>
                refine wp_join_group (fun _ m' => m' = m) (fun _ _ _ hm' => hm' ▸ hpush)
                  fun J hJ => ?_
                rcases hlast with hrc1 | hrcM1
                · have hrc_eq1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 == 1#64) = true := by
                    simp [hlow, hrc1]
                  exact FC.Head.head_wp_cmp_eq rfl rfl
                    ⟨fun _ => hJ () m rfl, fun hf => absurd (hrc_eq1.symm.trans hf) (by decide)⟩
                · have hrc_ne1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 == 1#64) = false := by
                    simp only [beq_eq_false_iff_ne]
                    intro h1; have htn1 := congrArg BitVec.toNat h1
                    rw [hrc_tn, hrcM1] at htn1
                    exact absurd htn1 (by decide)
                  have hrc_eqM1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 == 0xFFFFFFFF#64) = true := by
                    simp [hlow, hrcM1]
                  exact FC.Head.head_wp_cmp_eq rfl rfl
                    ⟨fun ht => absurd (ht.symm.trans hrc_ne1) (by decide),
                     fun _ => FC.Head.head_wp_cmp_eq rfl rfl
                       ⟨fun _ => hJ () m rfl,
                        fun hf => absurd (hrc_eqM1.symm.trans hf) (by decide)⟩⟩
            · rw [ite_eq_right hlast] at hstep
              simp only [Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, rfl⟩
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
                    (LkZoneCoreInv rt H_heap Q H_queued extraObjs extraLive minCap ⋆
                     (LkPersistMem H_persist ⋆ R)) m)
                change (cell64 c eo.hdr.toWord ⋆ G) m at hmG; clear hm_c
                sym => fsteps; tactic =>
                  rename_i m1 hm1
                  have hm1' : (LeanObjHdr.bytesRep.atPtr c (lkDecRc1 eo.hdr) ⋆ G) m1 := by
                    change (cell64 c (lkDecRc1 eo.hdr).toWord ⋆ G) m1
                    rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hsub]; framecalc using hm1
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
                  sym => fsteps; tactic => rw [hnoop]; exact hm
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
                      (LkZoneCoreInv rt H_heap Q H_queued extraObjs extraLive minCap ⋆
                       (LkPersistMem H_persist ⋆ R)) m)
                  change (cell64 c eo.hdr.toWord ⋆ G) m at hmG; clear hm_c
                  sym => fsteps; tactic =>
                    rename_i m1 hm1
                    have hm1' : (LeanObjHdr.bytesRep.atPtr c (lkDecRc1 eo.hdr) ⋆ G) m1 := by
                      change (cell64 c (lkDecRc1 eo.hdr).toWord ⋆ G) m1
                      rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hadd]; framecalc using hm1
                    rw [show LkHeapMap.decSharedAt H_heap c =
                      LkHeapMap.insert H_heap c { eo with hdr := lkDecRc1 eo.hdr } by
                        simp [LkHeapMap.decSharedAt, hHc]]
                    exact sep_cast (hRe m1 hm1') (by ac_rfl)

end

private theorem lk_drop_finish_pay {rt cur : BitVec 64} {hdr : LeanObjHdr} {cap : Nat}
    {pay : LkObjPayload} {H_heap' H_queued' : LkHeapMap} {H_persist : LkPersistMap}
    {Q' : List (BitVec 64)} {minCap : Nat} {R : Mem 64 → Prop} {m' : Mem 64}
    (hwf : pay.Wf hdr cap) (hno : pay.mpzBuf? = none)
    (hm' : (LkZoneCoreInv rt H_heap' Q' H_queued' 1 (lkSingleExtra cur cap) minCap ⋆
            LeanObjHdr.bytesRep.atPtr cur hdr ⋆ pay.atPtr cur cap ⋆
            LkPersistMem H_persist ⋆ R) m') :
    (LkZoneCoreInv rt H_heap' Q' H_queued' 1 (lkSingleExtra cur cap) minCap ⋆
     LeanObjHdr.bytesRep.atPtr cur hdr ⋆ region (cur + 8#64) (cap - 8) ⋆
     LkPersistMem H_persist ⋆ R) m' := by
  have hm_reg := sep_mono (P' := region (cur + 8#64) (cap - 8))
    (fun _ hx => lkObjPayload_to_region hwf hno hx) (sep_cast hm' (by ac_rfl) :
      (pay.atPtr cur cap ⋆ (LkZoneCoreInv rt H_heap' Q' H_queued' 1 (lkSingleExtra cur cap) minCap ⋆
        LeanObjHdr.bytesRep.atPtr cur hdr ⋆ LkPersistMem H_persist ⋆ R)) m')
  sep_ac hm_reg

private theorem lk_drop_children_leaf_aux {Γ : Env} {rt cur : BitVec 64} {o_cur : LkHeapObj}
    {H_heap H_queued : LkHeapMap} {H_persist : LkPersistMap} {Q : List (BitVec 64)}
    {minCap : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Qpost : Post [i64]} {X : XPost}
    (hwf : o_cur.pay.Wf o_cur.hdr o_cur.cap) (hno : o_cur.pay.mpzBuf? = none)
    (ht_gt : 247 < o_cur.hdr.tag.toNat) (ht_n250 : o_cur.hdr.tag.toNat ≠ 250)
    (ht_n251 : o_cur.hdr.tag.toNat ≠ 251) (ht_n252 : o_cur.hdr.tag.toNat ≠ 252)
    (ht_n253 : o_cur.hdr.tag.toNat ≠ 253)
    (htag_tn : ((o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64).toNat = o_cur.hdr.tag.toNat)
    (hm : (LkZoneCoreInv rt H_heap Q H_queued 1 (lkSingleExtra cur o_cur.cap) minCap ⋆
           (LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ o_cur.pay.atPtr cur o_cur.cap) ⋆
           LkPersistMem H_persist ⋆ R) m)
    (hPost : ∀ m', (LkZoneCoreInv rt H_heap Q H_queued 1 (lkSingleExtra cur o_cur.cap) minCap ⋆
      LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ region (cur + 8#64) (o_cur.cap - 8) ⋆
      LkPersistMem H_persist ⋆ R) m' → Qpost (1#64, ()) m') :
    wp Γ Qpost X (lk_drop_children_body Val Cont (rt, cur, ())) m := by
  unfold lk_drop_children_body
  have hm_hdr : (cell64 cur o_cur.hdr.toWord ⋆ (o_cur.pay.atPtr cur o_cur.cap ⋆
      LkZoneCoreInv rt H_heap Q H_queued 1 (lkSingleExtra cur o_cur.cap) minCap ⋆
      LkPersistMem H_persist ⋆ R)) m := by
    change (LkZoneCoreInv rt H_heap Q H_queued 1 (lkSingleExtra cur o_cur.cap) minCap ⋆
      (cell64 cur o_cur.hdr.toWord ⋆ o_cur.pay.atPtr cur o_cur.cap) ⋆
      LkPersistMem H_persist ⋆ R) m at hm
    sep_ac hm
  sym => fsteps; tactic => exact lk_drop_finish_pay hwf hno (by sep_ac hm)

private theorem list_drop_set_eq {α : Type} {xs : List α} {i : Nat} {v : α} :
    (xs.set i v).drop (i + 1) = xs.drop (i + 1) := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    rw [List.getElem_drop, List.getElem_drop, List.getElem_set_ne (by omega)]

private theorem lk_drop_children_loop_aux {Γ : Env}
    (hDecChild : Γ.Has "lk_dec_child" lkDecChildSpec)
    {rt base : BitVec 64} {objs : List (BitVec 64)} {nBv : BitVec 64}
    {H_heap H_queued H_heap' H_queued' : LkHeapMap} {H_persist : LkPersistMap}
    {Q Q' : List (BitVec 64)} {minCap : Nat} {extraLive : AllocMap}
    {F : Mem 64 → Prop} {Qpost : Post [i64]} {X : XPost} {m : Mem 64}
    (hn : nBv.toNat = objs.length) (hfit : objs.length * 8 < 2 ^ 64)
    (hdisjHP : ∀ p, H_heap p = none ∨ H_persist p = none)
    (hsteps : lkDecChildrenSteps H_persist H_heap Q H_queued objs = some (H_heap', Q', H_queued'))
    (hQ'le : Q'.length ≤ minCap)
    (hm : (LkZoneCoreInv rt H_heap Q H_queued 1 extraLive minCap ⋆
           LkPersistMem H_persist ⋆ array64 base objs ⋆ F) m)
    (hDone : ∀ xs' m', xs'.length = objs.length →
      (LkZoneCoreInv rt H_heap' Q' H_queued' 1 extraLive minCap ⋆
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
      lkDecChildrenSteps H_persist s.2.2.1 s.2.2.2.1 s.2.2.2.2 (objs.drop s.1.toNat) =
        some (H_heap', Q', H_queued'))
    (fun s => LkZoneCoreInv rt s.2.2.1 s.2.2.2.1 s.2.2.2.2 1 extraLive minCap ⋆
      array64 base s.2.1)
    (LkPersistMem H_persist ⋆ F)
    (fun _L hL => hL (0#64, objs, H_heap, Q, H_queued) m
      ⟨Nat.zero_le _, rfl, rfl, hdisjHP, by simpa using hsteps⟩ (sep_cast hm (by ac_rfl)))
    fun _L ⟨i, xs, Hc, Qc, Hqc⟩ m1 ⟨hi_le, hxs_len, hxs_drop, hdisj_c, hst_c⟩ hm1 ih => ?_
  dsimp only [Blocks.get] at hi_le hxs_len hxs_drop hdisj_c hst_c hm1 ⊢
  by_cases hilt : i.toNat < objs.length
  · have hult : i.ult nBv = true := by unfold BitVec.ult; rw [hn]; simp [hilt]
    have hxsi_eq : xs[i.toNat]'(by omega) = objs[i.toNat]'hilt := by
      have h0 := congrArg (fun l => l[0]?) hxs_drop
      rw [List.getElem?_eq_getElem (by simp [hxs_len]; omega), List.getElem_drop,
        List.getElem?_eq_getElem (by simp; omega), List.getElem_drop, Option.some.injEq] at h0
      simpa using h0
    rw [List.drop_eq_getElem_cons hilt, lkDecChildrenSteps] at hst_c
    cases h1 : lkDecChildStep Hc Hqc H_persist Qc objs[i.toNat] with
    | none => rw [h1] at hst_c; nomatch hst_c
    | some s1 =>
        rw [h1] at hst_c; rcases s1 with ⟨H1, Q1, Hq1⟩
        have hQ1_le := Nat.le_trans (lkDecChildrenSteps_len_le hst_c) hQ'le
        have hi_mul : base + i * 8#64 = base + BitVec.ofNat 64 (8 * i.toNat) := by
          congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
        have hld : loadVal m1 i64 (base + i * 8#64) = some objs[i.toNat] := by
          rw [hi_mul, ← hxsi_eq]; exact loadVal_array64 (by omega) (sep_cast hm1 (by ac_rfl) :
            (array64 base xs ⋆ (LkZoneCoreInv rt Hc Qc Hqc 1 extraLive minCap ⋆
              LkPersistMem H_persist ⋆ F)) m1)
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        refine FC.Head.head_wp_cmp_ult rfl rfl
          ⟨fun _ => ?_, fun hf => absurd (hult.symm.trans hf) (by decide)⟩
        refine FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨objs[i.toNat], hld, ?_⟩)
        apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildSpec]
        refine ⟨Hc, Hqc, H1, Hq1, H_persist, Qc, Q1, 1, minCap, extraLive, array64 base xs ⋆ F,
          hdisj_c, h1, hQ1_le, sep_cast hm1 (by ac_rfl), fun m2 hm2 =>
            FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩⟩
        refine FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ?_)
        have hst := store_array64 (a := base) (xs := xs) (i := i.toNat) 1#64 (by omega)
          (sep_cast hm2 (by ac_rfl) : (array64 base xs ⋆
            (LkZoneCoreInv rt H1 Q1 Hq1 1 extraLive minCap ⋆ LkPersistMem H_persist ⋆ F)) m2)
        refine ⟨by change storeOk m2 i64 (base + i * 8#64); rw [hi_mul]; exact hst.1,
          FC.Head.head_wp_add rfl rfl ?_⟩
        have hdrop1 : (xs.set i.toNat 1#64).drop (i.toNat + 1) = objs.drop (i.toNat + 1) := by
          rw [list_drop_set_eq, show i.toNat + 1 = i.toNat + 1 from rfl,
            ← List.drop_drop, hxs_drop, List.drop_drop]
        refine ih (i + 1#64, xs.set i.toNat 1#64, H1, Q1, Hq1) _ (by dsimp only; rw [hi1]; omega)
          ⟨by dsimp only; rw [hi1]; omega, by simp [hxs_len], by dsimp only; rw [hi1]; exact hdrop1,
           lkDecChildStep_disj hdisj_c h1, by dsimp only; rw [hi1]; exact hst_c⟩ ?_
        change (LkZoneCoreInv rt H1 Q1 Hq1 1 extraLive minCap ⋆ array64 base (xs.set i.toNat 1#64) ⋆
          (LkPersistMem H_persist ⋆ F)) (storeMem m2 i64 (base + i * 8#64) 1#64)
        rw [hi_mul]; sep_ac hst.2
  · have hult : i.ult nBv = false := by unfold BitVec.ult; rw [hn]; simp [hilt]
    rw [show i.toNat = objs.length by omega, List.drop_length, lkDecChildrenSteps] at hst_c
    simp only [Option.some.injEq, Prod.mk.injEq] at hst_c; rcases hst_c with ⟨rfl, rfl, rfl⟩
    exact FC.Head.head_wp_cmp_ult rfl rfl ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
      fun _ => hDone xs m1 hxs_len (sep_cast hm1 (by ac_rfl))⟩

private theorem lk_drop_children_mpz_aux {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    {rt cur : BitVec 64} {o_cur : LkHeapObj} {mpAlloc mpSize : BitVec 32} {mpD : BitVec 64}
    {limbs : List (BitVec 64)} {limbCap : Nat} {H_heap H_queued : LkHeapMap}
    {H_persist : LkPersistMap} {Q : List (BitVec 64)} {minCap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} {Qpost : Post [i64]} {X : XPost}
    (hpay : o_cur.pay = .mpz mpAlloc mpSize mpD limbs limbCap)
    (htag_eq2 : o_cur.hdr.tag.toNat = 250) (hcap_le : 24 ≤ o_cur.cap)
    (hcap_fit : o_cur.cap ≤ 2 ^ 64)
    (hmpNe : mpD ≠ 0#64 → mpSize.toNat = limbs.length ∧ limbs.length ≤ mpAlloc.toNat ∧
      limbs.length * 8 ≤ limbCap ∧ limbCap ≤ 2 ^ 64)
    (hmpzNe : ∀ d l, o_cur.pay.mpzBuf? = some (d, l) → d ≠ 0#64 ∧ d ≠ cur)
    (htag_tn : ((o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64).toNat = o_cur.hdr.tag.toNat)
    (htag_bv : (o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64 =
      BitVec.ofNat 64 o_cur.hdr.tag.toNat)
    (hm : (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtraLiveOfObj cur o_cur) minCap ⋆
      (LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
       (LkObjPayload.mpz mpAlloc mpSize mpD limbs limbCap).atPtr cur o_cur.cap) ⋆
      LkPersistMem H_persist ⋆ R) m)
    (hPost : ∀ m', (LkZoneCoreInv rt H_heap Q H_queued 1 (lkSingleExtra cur o_cur.cap) minCap ⋆
      LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ region (cur + 8#64) (o_cur.cap - 8) ⋆
      LkPersistMem H_persist ⋆ R) m' → Qpost (1#64, ()) m') :
    wp Γ Qpost X (lk_drop_children_body Val Cont (rt, cur, ())) m := by
  unfold lk_drop_children_body
  by_cases hmpD0 : mpD = 0#64
  · rw [show lkExtraLiveOfObj cur o_cur = lkSingleExtra cur o_cur.cap by
      simp [lkExtraLiveOfObj, lkSingleExtra, hpay, LkObjPayload.mpzBuf?, hmpD0]] at hm
    unfold LkObjPayload.atPtr at hm; dsimp only at hm
    rw [ite_eq_left hmpD0, sep_emp] at hm; subst hmpD0
    have hm_mpz0 : (cell64 cur o_cur.hdr.toWord ⋆ cell64 (cur + 16#64) 0#64 ⋆
        cell (t := i32) (cur + 8#64) mpAlloc ⋆ cell (t := i32) (cur + 12#64) mpSize ⋆
        region (cur + 24#64) (o_cur.cap - 24) ⋆ LkZoneCoreInv rt H_heap Q H_queued 1
          (lkSingleExtra cur o_cur.cap) minCap ⋆ LkPersistMem H_persist ⋆ R) m := by
      change (LkZoneCoreInv rt H_heap Q H_queued 1 (lkSingleExtra cur o_cur.cap) minCap ⋆
        (cell64 cur o_cur.hdr.toWord ⋆
          (cell (t := i32) (cur + 8#64) mpAlloc ⋆ cell (t := i32) (cur + 12#64) mpSize ⋆
            cell64 (cur + 16#64) 0#64 ⋆ region (cur + 24#64) (o_cur.cap - 24))) ⋆
        LkPersistMem H_persist ⋆ R) m at hm
      sep_ac hm
    sym => fsteps; ftactic =>
      refine ⟨0#64, loadVal_cell64 (sep_cast hm_mpz0 (by ac_rfl) : (cell64 (cur + 16#64) 0#64 ⋆
        (cell64 cur o_cur.hdr.toWord ⋆ cell (t := i32) (cur + 8#64) mpAlloc ⋆
         cell (t := i32) (cur + 12#64) mpSize ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆
         LkZoneCoreInv rt H_heap Q H_queued 1 (lkSingleExtra cur o_cur.cap) minCap ⋆
         LkPersistMem H_persist ⋆ R)) m), ?_⟩
      sym => fsteps; tactic =>
        have hm_reg := sep_mono (P' := region (cur + 8#64) (o_cur.cap - 8))
          (fun _ hx => mpz_body_to_region hcap_le hcap_fit hx) (sep_cast hm (by ac_rfl) :
            ((cell (t := i32) (cur + 8#64) mpAlloc ⋆ cell (t := i32) (cur + 12#64) mpSize ⋆
              cell64 (cur + 16#64) 0#64 ⋆ region (cur + 24#64) (o_cur.cap - 24)) ⋆
             (LkZoneCoreInv rt H_heap Q H_queued 1 (lkSingleExtra cur o_cur.cap) minCap ⋆
              LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ LkPersistMem H_persist ⋆ R)) m)
        sep_ac hm_reg
  · rw [show lkExtraLiveOfObj cur o_cur =
        AllocMap.insert (lkSingleExtra cur o_cur.cap) mpD limbCap by
      simp [lkExtraLiveOfObj, lkSingleExtra, hpay, LkObjPayload.mpzBuf?, hmpD0]] at hm
    have ⟨_, hmpD_ne_cur⟩ := hmpzNe mpD limbCap (by simp [hpay, LkObjPayload.mpzBuf?, hmpD0])
    have ⟨_, _, hlim_le, hlim_fit⟩ := hmpNe hmpD0
    obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm (by ac_rfl) :
      (LkZoneCoreInv rt H_heap Q H_queued 1
        (AllocMap.insert (lkSingleExtra cur o_cur.cap) mpD limbCap) minCap ⋆
       ((LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
         (LkObjPayload.mpz mpAlloc mpSize mpD limbs limbCap).atPtr cur o_cur.cap) ⋆
        LkPersistMem H_persist ⋆ R)) m)
    have hlive_mpD : w.live mpD = some limbCap := w.extra mpD limbCap (AllocMap.insert_self _ _ _)
    let bodyF := cell64 cur o_cur.hdr.toWord ⋆ cell (t := i32) (cur + 8#64) mpAlloc ⋆
      cell (t := i32) (cur + 12#64) mpSize ⋆ cell64 (cur + 16#64) mpD ⋆
      region (cur + 24#64) (o_cur.cap - 24) ⋆ LkPersistMem H_persist ⋆ R
    have hlim_reg_m : (region mpD limbCap ⋆ w.mem ⋆ bodyF) m := by
      unfold LkObjPayload.atPtr at hmW; dsimp only at hmW
      rw [ite_eq_right hmpD0] at hmW
      have hmW' : ((array64 mpD limbs ⋆
          region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (limbCap - limbs.length * 8)) ⋆
          (w.mem ⋆ bodyF)) m := by
        dsimp only [bodyF]
        change (w.mem ⋆
          ((cell64 cur o_cur.hdr.toWord ⋆
            (cell (t := i32) (cur + 8#64) mpAlloc ⋆ cell (t := i32) (cur + 12#64) mpSize ⋆
              cell64 (cur + 16#64) mpD ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆
              (array64 mpD limbs ⋆
                region (mpD + BitVec.ofNat 64 (limbs.length * 8))
                  (limbCap - limbs.length * 8)))) ⋆
           LkPersistMem H_persist ⋆ R)) m at hmW
        sep_ac hmW
      have h2 := sep_mono (P' := region mpD limbCap) (fun _ hx => by
        have h3 := sep_mono (P' := region mpD (8 * limbs.length))
          (fun _ ha => array64_to_region (by omega) ha) hx
        rw [region_merge_off (n := limbCap) (by congr 2; omega) (by omega) hlim_fit] at h3
        exact h3) hmW'
      sep_ac h2
    have hmpD_ge16 : 16 ≤ limbCap := by
      have hlim_u := hlim_reg_m; dsimp only [LkZoneCoreData.mem] at hlim_u
      obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp (sep_cast hlim_u (by ac_rfl) :
        (MultiHeapInv rt w.regs w.live ⋆ (region mpD limbCap ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
         lkHeapObjsMem H_queued Q ⋆ bodyF)) m)
      exact multiHeapInv_live_ge16 hmh hlive_mpD
    have hdisj_mpD := lkZoneCore_disjoint_of_region w (by omega) hlim_reg_m
    dsimp only [bodyF, LkZoneCoreData.mem] at hlim_reg_m; clear hm hmW
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
      refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem H_queued Q ⋆ bodyF, ?_⟩
      rw [ite_eq_right hmpD0]
      refine ⟨limbCap, hlive_mpD, by dsimp only [bodyF]; sep_ac hlim_reg_m,
        fun regs' m1 _ hm1 => ?_⟩
      dsimp only [bodyF] at hm1; unfold lkRtMetaMem at hm1
      sym => fsteps; tactic =>
        rename_i m2 hm2
        let rm' := { w.rm with liveMpzLimbs := (BitVec.ofNat 64 w.rm.liveMpzLimbs - 1#64).toNat }
        have hm2_pack : ((cell (t := i32) (cur + 8#64) mpAlloc ⋆
            cell (t := i32) (cur + 12#64) mpSize ⋆ cell64 (cur + 16#64) 0#64 ⋆
            region (cur + 24#64) (o_cur.cap - 24)) ⋆
           ((MultiHeapInv rt regs' (AllocMap.erase w.live mpD) ⋆ lkRtMetaMem rt rm' ⋆
             lkDelStackMem rm' Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
             lkHeapObjsMem H_queued Q) ⋆ (LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
             LkPersistMem H_persist ⋆ R))) m2 := by
          have hdel_eq : lkDelStackMem rm' Q w.dsRest w.dsCapBytes =
              lkDelStackMem w.rm Q w.dsRest w.dsCapBytes := rfl
          rw [hdel_eq]
          unfold lkRtMetaMem; dsimp only [rm']; rw [BitVec.ofNat_toNat]
          change ((cell (t := i32) (cur + 8#64) mpAlloc ⋆
            cell (t := i32) (cur + 12#64) mpSize ⋆ cell64 (cur + 16#64) 0#64 ⋆
            region (cur + 24#64) (o_cur.cap - 24)) ⋆
           ((MultiHeapInv rt regs' (AllocMap.erase w.live mpD) ⋆
             (cell64 (rt + 1552#64) w.rm.delStack ⋆
              cell64 (rt + 1560#64) (BitVec.ofNat 64 w.rm.delLen) ⋆
              cell64 (rt + 1568#64) (BitVec.ofNat 64 w.rm.delCap) ⋆
              cell64 (rt + 1576#64) (BitVec.ofNat 64 w.rm.liveObjs) ⋆
              cell64 (rt + 1584#64) (BitVec.ofNat 64 w.rm.liveMpzLimbs - 1#64) ⋆
              cell64 (rt + 1592#64) (BitVec.ofNat 64 w.rm.oomDrops)) ⋆
             lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
             lkHeapObjsMem H_queued Q) ⋆ (cell64 cur o_cur.hdr.toWord ⋆
             LkPersistMem H_persist ⋆ R))) m2
          sep_ac hm2
        have hm2_reg := sep_mono (P' := region (cur + 8#64) (o_cur.cap - 8))
          (fun _ hx => mpz_body_to_region hcap_le hcap_fit hx) hm2_pack
        have hres := lkZoneCore_erase_extra (rm' := rm')
          (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
                region (cur + 8#64) (o_cur.cap - 8) ⋆ LkPersistMem H_persist ⋆ R)
          w w.delLen w.delLe w.hMinCap w.liveObjs
          ⟨rfl, rfl⟩ (fun q c hqc => by
            unfold lkSingleExtra at hqc
            by_cases hqcur : q = cur
            · subst hqcur; rw [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc
              exact ⟨Ne.symm hmpD_ne_cur, w.extra q o_cur.cap
                (by rw [AllocMap.insert_ne _ (Ne.symm hmpD_ne_cur)]; unfold lkSingleExtra
                    rw [AllocMap.insert_self])⟩
            · rw [AllocMap.insert_ne _ hqcur] at hqc; simp [AllocMap.empty] at hqc)
          hdisj_mpD (sep_cast hm2_reg (by ac_rfl))
        sep_ac hres

public section

/-- WP soundness proof for `lk_drop_children` against `lkDropChildrenSpec` covering all 11 upstream
`lean.h` payload tags. -/
theorem lk_drop_children_wp (Γ : Env)
    (hDecChild : Γ.Has "lk_dec_child" lkDecChildSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDropChildrenSpec xs m Qpost X →
      Func.wp Γ lk_drop_children.body xs m Qpost X := by
  dsimp [lk_drop_children]; rintro ⟨rt, cur, ⟨⟩⟩ m Qpost X
    ⟨o_cur, H_heap, H_queued, H_heap', H_queued', H_persist, Q, Q', minCap, R,
      hdisjHP, hwf, hmpzNe, hsteps, hQ'le, hm, hPost⟩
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
      LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtraLiveOfObj cur o_cur) minCap ⋆
      LkPersistMem H_persist ⋆ R)) m := by
    change (LkZoneCoreInv rt H_heap Q H_queued 1 _ minCap ⋆
      (cell64 cur o_cur.hdr.toWord ⋆ o_cur.pay.atPtr cur o_cur.cap) ⋆
      LkPersistMem H_persist ⋆ R) m at hm; sep_ac hm
  unfold LkHeapObj.atPtr at hm
  cases hpay : o_cur.pay with
  | ctor objs scalars =>
      rw [hpay] at hwf hsteps hm hm_hdr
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
        refine lk_drop_children_loop_aux
          (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
            bytes (cur + BitVec.ofNat 64 (8 + objs.length * 8)) scalars ⋆
            region (cur + BitVec.ofNat 64 (8 + objs.length * 8 + scalars.length))
              (o_cur.cap - (8 + objs.length * 8 + scalars.length)) ⋆ R)
          hDecChild hoth_tn (by omega) hdisjHP hsteps hQ'le
          (by unfold LkObjPayload.atPtr at hm; dsimp only at hm; sep_ac hm) fun xs' m' hxl hm' =>
          hPost m' (lk_drop_finish_pay (pay := .ctor xs' scalars)
            (by simpa [LkObjPayload.Wf, hxl] using hwf0) rfl
            (by unfold LkObjPayload.atPtr; dsimp only; rw [hxl]; sep_ac hm'))
  | array arrCap elems =>
      rw [hpay] at hwf hsteps hm hm_hdr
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
            (LkZoneCoreInv rt H_heap Q H_queued 1 (lkSingleExtra cur o_cur.cap) minCap ⋆
             LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
             cell64 (cur + 16#64) (BitVec.ofNat 64 arrCap) ⋆
             array64 (cur + 24#64) elems ⋆ region (cur + BitVec.ofNat 64 (24 + elems.length * 8))
               (o_cur.cap - (24 + elems.length * 8)) ⋆ LkPersistMem H_persist ⋆ R)) m),
          FC.Head.head_wp_add rfl rfl ?_⟩
        dsimp only [Arg.val]
        refine lk_drop_children_loop_aux
          (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
            cell64 (cur + 8#64) (BitVec.ofNat 64 elems.length) ⋆
            cell64 (cur + 16#64) (BitVec.ofNat 64 arrCap) ⋆
            region (cur + BitVec.ofNat 64 (24 + elems.length * 8))
              (o_cur.cap - (24 + elems.length * 8)) ⋆ R)
          hDecChild hlen_tn (by omega) hdisjHP hsteps hQ'le (by sep_ac hm) fun xs' m' hxl hm' =>
          hPost m' (lk_drop_finish_pay (pay := .array arrCap xs')
            (by simpa [LkObjPayload.Wf, hxl] using hwf0) rfl
            (by unfold LkObjPayload.atPtr; dsimp only; rw [hxl]; sep_ac hm'))
  | closure funPtr arity numFixed pad objs =>
      rw [hpay] at hwf hsteps hm hm_hdr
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
            (LkZoneCoreInv rt H_heap Q H_queued 1 (lkSingleExtra cur o_cur.cap) minCap ⋆
             LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) funPtr ⋆
             cell (t := i16) (cur + 16#64) arity ⋆ cell (t := i32) (cur + 20#64) pad ⋆
             array64 (cur + 24#64) objs ⋆ region (cur + BitVec.ofNat 64 (24 + objs.length * 8))
               (o_cur.cap - (24 + objs.length * 8)) ⋆ LkPersistMem H_persist ⋆ R)) m), ?_⟩
        sym => fsteps_nogrp; ftactic =>
          refine lk_drop_children_loop_aux
            (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) funPtr ⋆
              cell (t := i16) (cur + 16#64) arity ⋆ cell (t := i16) (cur + 18#64) numFixed ⋆
              cell (t := i32) (cur + 20#64) pad ⋆
              region (cur + BitVec.ofNat 64 (24 + objs.length * 8))
                (o_cur.cap - (24 + objs.length * 8)) ⋆ R)
            hDecChild hnf_tn (by have := numFixed.isLt; omega) hdisjHP hsteps hQ'le
            (by sep_ac hm) fun xs' m' hxl hm' =>
            hPost m' (lk_drop_finish_pay (pay := .closure funPtr arity numFixed pad xs')
              (by simpa [LkObjPayload.Wf, hxl] using hwf0) rfl
              (by unfold LkObjPayload.atPtr; dsimp only; rw [hxl]; sep_ac hm'))
  | thunk val cls =>
      rw [hpay] at hwf hsteps hm hm_hdr
      rw [show lkExtraLiveOfObj cur o_cur = lkSingleExtra cur o_cur.cap by
        simp [lkExtraLiveOfObj, lkSingleExtra, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit⟩; unfold lkTagThunk at htag_eq2
      simp only [LkObjPayload.children, lkDecChildrenSteps] at hsteps
      cases h1 : lkDecChildStep H_heap H_queued H_persist Q val with
      | none => rw [h1] at hsteps; nomatch hsteps
      | some s1 =>
          rw [h1] at hsteps; dsimp only at hsteps; rcases s1 with ⟨H1, Q1, Hq1⟩
          cases h2 : lkDecChildStep H1 Hq1 H_persist Q1 cls with
          | none => rw [h2] at hsteps; nomatch hsteps
          | some s2 =>
              rw [h2] at hsteps; dsimp only at hsteps
              simp only [Option.some.injEq, Prod.mk.injEq] at hsteps
              rcases s2 with ⟨H2, Q2, Hq2⟩; rcases hsteps with ⟨rfl, rfl, rfl⟩
              have hQ1_le := Nat.le_trans (lkDecChildrenSteps_len_le (cs := [cls])
                (by dsimp only [lkDecChildrenSteps]; rw [h2])) hQ'le
              unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
              sym => fsteps; ftactic =>
                refine ⟨val, loadVal_cell64 (sep_cast hm_hdr (by ac_rfl) :
                  (cell64 (cur + 8#64) val ⋆
                  (cell64 cur o_cur.hdr.toWord ⋆ cell64 (cur + 16#64) cls ⋆
                   region (cur + 24#64) (o_cur.cap - 24) ⋆ LkZoneCoreInv rt H_heap Q H_queued 1
                     (lkSingleExtra cur o_cur.cap) minCap ⋆ LkPersistMem H_persist ⋆ R)) m), ?_⟩
                apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildSpec]
                refine ⟨H_heap, H_queued, H1, Hq1, H_persist, Q, Q1, 1, minCap,
                  lkSingleExtra cur o_cur.cap,
                  LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) val ⋆
                  cell64 (cur + 16#64) cls ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆ R,
                  hdisjHP, h1, hQ1_le, by sep_ac hm, fun m1 hm1 => ?_⟩
                sym => fsteps; ftactic =>
                  rename_i m1' hm1'
                  apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildSpec]
                  refine ⟨H1, Hq1, H2, Hq2, H_persist, Q1, Q2, 1, minCap,
                    lkSingleExtra cur o_cur.cap,
                    LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) 1#64 ⋆
                    cell64 (cur + 16#64) cls ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆ R,
                    lkDecChildStep_disj hdisjHP h1, h2, hQ'le, by sep_ac hm1', fun m2 hm2 => ?_⟩
                  sym => fsteps; tactic =>
                    rename_i m2' hm2'
                    exact lk_drop_finish_pay (pay := .thunk 1#64 1#64) hwf0 rfl
                      (by unfold LkObjPayload.atPtr; dsimp only; sep_ac hm2')
  | task val imp =>
      rw [hpay] at hwf hsteps hm hm_hdr
      rw [show lkExtraLiveOfObj cur o_cur = lkSingleExtra cur o_cur.cap by
        simp [lkExtraLiveOfObj, lkSingleExtra, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit⟩; unfold lkTagTask at htag_eq2
      simp only [LkObjPayload.children, lkDecChildrenSteps] at hsteps
      cases h1 : lkDecChildStep H_heap H_queued H_persist Q val with
      | none => rw [h1] at hsteps; nomatch hsteps
      | some s1 =>
          rw [h1] at hsteps; simp only [Option.some.injEq, Prod.mk.injEq] at hsteps
          rcases s1 with ⟨H1, Q1, Hq1⟩; rcases hsteps with ⟨rfl, rfl, rfl⟩
          unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
          sym => fsteps; ftactic =>
            refine ⟨val, loadVal_cell64 (sep_cast hm_hdr (by ac_rfl) : (cell64 (cur + 8#64) val ⋆
              (cell64 cur o_cur.hdr.toWord ⋆ cell64 (cur + 16#64) imp ⋆
               region (cur + 24#64) (o_cur.cap - 24) ⋆
               LkZoneCoreInv rt H_heap Q H_queued 1 (lkSingleExtra cur o_cur.cap) minCap ⋆
               LkPersistMem H_persist ⋆ R)) m), ?_⟩
            apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildSpec]
            refine ⟨H_heap, H_queued, H1, Hq1, H_persist, Q, Q1, 1, minCap,
              lkSingleExtra cur o_cur.cap,
              LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) val ⋆
              cell64 (cur + 16#64) imp ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆ R,
              hdisjHP, h1, hQ'le, by sep_ac hm, fun m1 hm1 => ?_⟩
            sym => fsteps; tactic =>
              rename_i m1' hm1'
              exact lk_drop_finish_pay (pay := .task 1#64 imp) hwf0 rfl
                (by unfold LkObjPayload.atPtr; dsimp only; sep_ac hm1')
  | ref val | promise val =>
      rw [hpay] at hwf hsteps hm hm_hdr
      rw [show lkExtraLiveOfObj cur o_cur = lkSingleExtra cur o_cur.cap by
        simp [lkExtraLiveOfObj, lkSingleExtra, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit⟩
      try unfold lkTagRef at htag_eq2
      try unfold lkTagPromise at htag_eq2
      simp only [LkObjPayload.children, lkDecChildrenSteps] at hsteps
      cases h1 : lkDecChildStep H_heap H_queued H_persist Q val with
      | none => rw [h1] at hsteps; nomatch hsteps
      | some s1 =>
          rw [h1] at hsteps; simp only [Option.some.injEq, Prod.mk.injEq] at hsteps
          rcases s1 with ⟨H1, Q1, Hq1⟩; rcases hsteps with ⟨rfl, rfl, rfl⟩
          unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
          sym => fsteps; ftactic =>
            refine ⟨val, loadVal_cell64 (sep_cast hm_hdr (by ac_rfl) : (cell64 (cur + 8#64) val ⋆
              (cell64 cur o_cur.hdr.toWord ⋆ region (cur + 16#64) (o_cur.cap - 16) ⋆
               LkZoneCoreInv rt H_heap Q H_queued 1 (lkSingleExtra cur o_cur.cap) minCap ⋆
               LkPersistMem H_persist ⋆ R)) m), ?_⟩
            apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildSpec]
            refine ⟨H_heap, H_queued, H1, Hq1, H_persist, Q, Q1, 1, minCap,
              lkSingleExtra cur o_cur.cap,
              LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) val ⋆
              region (cur + 16#64) (o_cur.cap - 16) ⋆ R, hdisjHP, h1, hQ'le, by sep_ac hm,
              fun m1 hm1 => ?_⟩
            sym => fsteps; tactic =>
              rename_i m1' hm1'
              first
              | exact lk_drop_finish_pay (pay := .ref 1#64) hwf0 rfl
                  (by unfold LkObjPayload.atPtr; dsimp only; sep_ac hm1')
              | exact lk_drop_finish_pay (pay := .promise 1#64) hwf0 rfl
                  (by unfold LkObjPayload.atPtr; dsimp only; sep_ac hm1')
  | mpz mpAlloc mpSize mpD limbs limbCap =>
      rw [hpay] at hwf hsteps hm
      rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit, _, hmpNe⟩; unfold lkTagMpz at htag_eq2
      simp only [LkObjPayload.children, lkDecChildrenSteps,
        Option.some.injEq, Prod.mk.injEq] at hsteps
      rcases hsteps with ⟨rfl, rfl, rfl⟩
      exact lk_drop_children_mpz_aux hFree hpay htag_eq2 hcap_le hcap_fit hmpNe hmpzNe htag_tn
        htag_bv hm hPost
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
      rw [hpay] at hsteps
      simp only [LkObjPayload.children, lkDecChildrenSteps,
        Option.some.injEq, Prod.mk.injEq] at hsteps
      rcases hsteps with ⟨rfl, rfl, rfl⟩
      exact lk_drop_children_leaf_aux hwf hno htag_leaf.1 htag_leaf.2.1 htag_leaf.2.2.1
        htag_leaf.2.2.2.1 htag_leaf.2.2.2.2 htag_tn hm hPost

/-- Two-zone `H_persist` no-op theorem for `lk_dec`. -/
theorem lk_dec_twoZone_persist_noop (Γ : Env) (rt p : BitVec 64)
    (H_heap : LkHeapMap) (H_persist : LkPersistMap) (po : LkPersistObj)
    (F : Mem 64 → Prop) (m : Mem 64) (Qpost : Post [i32]) (X : XPost)
    (hPp : H_persist p = some po) (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m)
    (hQ : Qpost (0#32, ()) m) : Func.wp Γ lk_dec.body (rt, p, ()) m Qpost X := by
  dsimp [lk_dec]; unfold Func.wp lk_dec_body; rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  have ⟨hp0, hsc_f, hrc0, G, hmG, _⟩ := lkPersistMem_open hPp (sep_cast hm1 (by ac_rfl) :
    (LkPersistMem H_persist ⋆ (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ F)) m)
  change (cell64 p po.hdr.toWord ⋆ G) m at hmG
  have hand0 := (isTaggedScalar_false_iff_and1_eq p).mp hsc_f
  have hrc64 : po.hdr.toWord &&& 0xFFFFFFFF#64 = 0#64 := by
    rw [leanObjHdr_toWord_low32]; exact (bv32_setWidth64_eq_zero_iff po.hdr.rc).mpr hrc0
  sym => fsteps

theorem lkHasDelCap_mono {rt : BitVec 64} {k₁ k₂ : Nat} {m : Mem 64}
    (hle : k₁ ≤ k₂) (h : LkHasDelCap rt k₂ m) : LkHasDelCap rt k₁ m :=
  let ⟨cap, hld, hge⟩ := h; ⟨cap, hld, Nat.le_trans hle hge⟩

private theorem lkZoneCore_to_hasDelCap {rt : BitVec 64} {H Hq : LkHeapMap}
    {Q : List (BitVec 64)} {ex minCap : Nat} {el : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hc : (LkZoneCoreInv rt H Q Hq ex el minCap ⋆ F) m) : LkHasDelCap rt minCap m := by
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack hc
  have hlt64 : w.rm.delCap < 2 ^ 64 := by
    by_cases h0 : w.rm.delCap = 0; · omega
    · have ⟨_, _, _, _, _⟩ := w.capPos (by omega); omega
  dsimp only [LkZoneCoreData.mem] at hmW
  exact lkHasDelCap_of_meta w.hMinCap hlt64 (sep_cast hmW (by ac_rfl) :
    (lkRtMetaMem rt w.rm ⋆ (MultiHeapInv rt w.regs w.live ⋆
      lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
      lkHeapObjsMem Hq Q ⋆ F)) m)

private theorem lkZoneCoreData_hasDelCap_le {rt : BitVec 64} {H Hq : LkHeapMap}
    {Q : List (BitVec 64)} {ex minCap : Nat} {el : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (w : LkZoneCoreData rt H Q Hq ex el minCap) (hm : (w.mem ⋆ F) m)
    {k : Nat} (hk : LkHasDelCap rt k m) : k ≤ w.rm.delCap := by
  have hlt64 : w.rm.delCap < 2 ^ 64 := by
    by_cases h0 : w.rm.delCap = 0; · omega
    · have ⟨_, _, _, _, _⟩ := w.capPos (by omega); omega
  obtain ⟨cap, hld, hle⟩ := hk
  dsimp only [LkZoneCoreData.mem] at hm
  have hld' := lkRtMetaMem_load_delCap (sep_cast hm (by ac_rfl) :
    (lkRtMetaMem rt w.rm ⋆ (MultiHeapInv rt w.regs w.live ⋆
      lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
      lkHeapObjsMem Hq Q ⋆ F)) m)
  rw [hld'] at hld; cases hld
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hle

/-- Two-zone non-freeing theorem for `lk_dec` (null, scalar, sticky-drop, shared ST, active MT). -/
theorem lk_dec_twoZone_nonfree (Γ : Env) (rt p : BitVec 64)
    (H_heap : LkHeapMap) (H_persist : LkPersistMap) (F : Mem 64 → Prop)
    (m : Mem 64) (Qpost : Post [i32]) (X : XPost)
    (hnonfree : p = 0#64 ∨ isTaggedScalar p = true ∨
      ∃ eo, H_heap p = some eo ∧ lkRcIsLastRef eo.hdr.rc = false)
    (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m)
    (hQ : ∀ m', (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') →
      (LkTwoZoneInv rt (H_heap.decSharedAt p) H_persist ⋆ F) m' → Qpost (0#32, ()) m') :
    Func.wp Γ lk_dec.body (rt, p, ()) m Qpost X := by
  dsimp [lk_dec]; unfold Func.wp lk_dec_body
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · have hnoop : H_heap.decSharedAt p = H_heap := by
      unfold LkHeapMap.decSharedAt; cases hhp : H_heap p with | none => rfl | some eo =>
        rcases sep_pure_l.mp hm with ⟨_, hm1⟩
        obtain ⟨w, _⟩ := lkZoneCore_unpack (lkHeapZoneInv_to_core (sep_cast hm1 (by ac_rfl) :
          (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m)
          (LkTwoZoneInv.hasDelCap_zero hm))
        have ⟨hp0, hsc, _⟩ := w.objWf p eo (Or.inl hhp)
        rcases hskip with rfl | hsc'
        · exact absurd rfl hp0
        · rw [hsc] at hsc'; exact Bool.noConfusion hsc'
    rw [hnoop] at hQ; rcases hskip with rfl | hsc
    · sym =>
        fsteps
        · tactic => exact fun _ h => h
        · tactic => exact hm
    · have hand := (isTaggedScalar_iff_and1_ne p).mp hsc
      by_cases hp0 : p = 0#64; · subst hp0; exact absurd rfl hand
      · sym =>
          fsteps
          · tactic => exact fun _ h => h
          · tactic => exact hm
  · have ⟨hp0, hsc_ne⟩ := not_or.mp hskip
    have hand0 := (isTaggedScalar_false_iff_and1_eq p).mp (Bool.eq_false_iff.mpr hsc_ne)
    rcases hnonfree with h0 | hsc | ⟨eo, hHp, hnotlast_b⟩
    · exact absurd h0 hp0
    · exact absurd hsc hsc_ne
    · rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
      obtain ⟨w, hmW⟩ := lkZoneCore_unpack (lkHeapZoneInv_to_core (sep_cast hm1 (by ac_rfl) :
        (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m)
        (LkTwoZoneInv.hasDelCap_zero hm))
      let minCap0 := w.rm.delCap
      have hcap_le : ∀ k, LkHasDelCap rt k m → k ≤ minCap0 :=
        fun _ hk => lkZoneCoreData_hasDelCap_le w hmW hk
      have hcore : (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 AllocMap.empty minCap0 ⋆
          (LkPersistMem H_persist ⋆ F)) m :=
        lkZoneCore_pack { w with hMinCap := Nat.le_refl minCap0 } hmW
      have hrc0 : eo.hdr.rc ≠ 0#32 := (w.objWf p eo (Or.inl hHp)).2.2.2.1
      have hlow := leanObjHdr_toWord_low32 eo.hdr
      have htn := FC.bv32_setWidth64_toNat eo.hdr.rc
      have hrc_tn : (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat = eo.hdr.rc.toNat := by rw [hlow, htn]
      have hrc_ne0 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0#64 := fun hz => by
        rw [hlow] at hz; exact hrc0 ((bv32_setWidth64_eq_zero_iff eo.hdr.rc).mp hz)
      have hnotlast : eo.hdr.rc ≠ 1#32 ∧ eo.hdr.rc ≠ 0xFFFFFFFF#32 := by
        unfold lkRcIsLastRef lkRcLastMt at hnotlast_b
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotlast_b; exact hnotlast_b
      have hrc_ne1 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 1#64 := fun h1 =>
        hnotlast.1 (BitVec.eq_of_toNat_eq (by
          have := congrArg BitVec.toNat h1; rw [hrc_tn] at this; exact this))
      have hrc_neM1 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0xFFFFFFFF#64 := fun h1 =>
        hnotlast.2 (BitVec.eq_of_toNat_eq (by
          have := congrArg BitVec.toNat h1; rw [hrc_tn] at this; exact this))
      by_cases hst : eo.hdr.rc.toNat ≤ 0x7FFFFFFF
      · have hgt1 : 1 < eo.hdr.rc.toNat := by
          have : eo.hdr.rc.toNat ≠ 0 := fun hz => hrc0 (BitVec.eq_of_toNat_eq hz)
          have : eo.hdr.rc.toNat ≠ 1 := fun h1 => hnotlast.1 (BitVec.eq_of_toNat_eq h1); omega
        have hst_le : (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ 0x7FFFFFFF := by
          rw [hrc_tn]; exact hst
        have ⟨hstep_hdr, hrc'_ne0, hsub⟩ := lkDecRc1_shared_eq eo.hdr hgt1 (by omega)
        obtain ⟨G, hmG, hRe⟩ := lkZoneCore_update_hdr hHp hrc'_ne0
          (by rw [hstep_hdr]) (by rw [hstep_hdr]) hcore
        change (cell64 p eo.hdr.toWord ⋆ G) m at hmG
        sym =>
          fsteps
          · tactic =>
              rename_i m' hm'
              have hm1' : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 eo.hdr) ⋆ G) m' := by
                change (cell64 p (lkDecRc1 eo.hdr).toWord ⋆ G) m'
                rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hsub]; framecalc using hm'
              exact fun k hk =>
                lkHasDelCap_mono (hcap_le k hk) (lkZoneCore_to_hasDelCap (hRe m' hm1'))
          · tactic =>
              rename_i m' hm'
              have hm1' : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 eo.hdr) ⋆ G) m' := by
                change (cell64 p (lkDecRc1 eo.hdr).toWord ⋆ G) m'
                rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hsub]; framecalc using hm'
              rw [show LkHeapMap.decSharedAt H_heap p =
                LkHeapMap.insert H_heap p { eo with hdr := lkDecRc1 eo.hdr } by
                  simp [LkHeapMap.decSharedAt, hHp]]
              refine sep_pure_l.mpr ⟨fun q => by
                by_cases hqp : q = p
                · subst hqp; exact Or.inr ((hdisjHP q).resolve_left (by simp [hHp]))
                · rw [lkHeapMap_insert_ne _ hqp]; exact hdisjHP q,
                sep_cast (lkCore_to_heapZoneInv (hRe m' hm1')) (by ac_rfl)⟩
      · by_cases hsd : eo.hdr.rc.toNat ≤ 0xA0000000
        · have hst_gt : ¬ ((eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ 0x7FFFFFFF) := by
            rw [hrc_tn]; exact hst
          have hsd_le : ¬ (0xA0000000 < (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat) := by
            rw [hrc_tn]; omega
          have hnoop : LkHeapMap.decSharedAt H_heap p = H_heap := by
            unfold LkHeapMap.decSharedAt; rw [hHp]; dsimp only
            rw [lkDecRc1_stickyDrop_frozen eo.hdr (by omega) (by exact hsd)]
            exact lkHeapMap_insert_self_eq hHp
          obtain ⟨G, hmG, _⟩ := lkZoneCore_update_hdr hHp hrc0 rfl rfl hcore
          change (cell64 p eo.hdr.toWord ⋆ G) m at hmG
          sym =>
            fsteps
            · tactic => exact fun _ h => h
            · tactic => rw [hnoop]; exact hm
        · have hst_gt : ¬ ((eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ 0x7FFFFFFF) := by
            rw [hrc_tn]; exact hst
          have hsd_gt : 0xA0000000 < (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat := by
            rw [hrc_tn]; omega
          have hltM1 : eo.hdr.rc.toNat < 0xFFFFFFFF := by
            have := eo.hdr.rc.isLt
            have hne : eo.hdr.rc.toNat ≠ 0xFFFFFFFF := fun h1 =>
              hnotlast.2 (BitVec.eq_of_toNat_eq h1)
            omega
          have ⟨hstep_hdr, hrc'_ne0, hadd⟩ :=
            lkDecRc1_activeMt_eq eo.hdr (by change 0xA0000000 < _; omega) hltM1
          obtain ⟨G, hmG, hRe⟩ := lkZoneCore_update_hdr hHp hrc'_ne0
            (by rw [hstep_hdr]) (by rw [hstep_hdr]) hcore
          change (cell64 p eo.hdr.toWord ⋆ G) m at hmG
          sym =>
            fsteps
            · tactic =>
                rename_i m' hm'
                have hm1' : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 eo.hdr) ⋆ G) m' := by
                  change (cell64 p (lkDecRc1 eo.hdr).toWord ⋆ G) m'
                  rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hadd]; framecalc using hm'
                exact fun k hk =>
                  lkHasDelCap_mono (hcap_le k hk) (lkZoneCore_to_hasDelCap (hRe m' hm1'))
            · tactic =>
                rename_i m' hm'
                have hm1' : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 eo.hdr) ⋆ G) m' := by
                  change (cell64 p (lkDecRc1 eo.hdr).toWord ⋆ G) m'
                  rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hadd]; framecalc using hm'
                rw [show LkHeapMap.decSharedAt H_heap p =
                  LkHeapMap.insert H_heap p { eo with hdr := lkDecRc1 eo.hdr } by
                    simp [LkHeapMap.decSharedAt, hHp]]
                refine sep_pure_l.mpr ⟨fun q => by
                  by_cases hqp : q = p
                  · subst hqp; exact Or.inr ((hdisjHP q).resolve_left (by simp [hHp]))
                  · rw [lkHeapMap_insert_ne _ hqp]; exact hdisjHP q,
                  sep_cast (lkCore_to_heapZoneInv (hRe m' hm1')) (by ac_rfl)⟩

/-- Two-zone iterative `del_stack` recursive drop theorem for `lk_dec` (handles both exclusive ST
`m_rc = 1` and active MT last-ref `m_rc = 0xFFFFFFFF`). -/
theorem lk_dec_twoZone_drop_wp (Γ : Env)
    (hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (rt p : BitVec 64) (eo : LkHeapObj) (H_heap H_heap' : LkHeapMap)
    (H_persist : LkPersistMap) (maxStack : Nat) (F : Mem 64 → Prop)
    (m : Mem 64) (Qpost : Post [i32]) (X : XPost)
    (hHp : H_heap p = some eo) (hlast : lkRcIsLastRef eo.hdr.rc = true)
    (hdrop : LkWorklistDrop H_persist p eo (H_heap.erase p) [] LkHeapMap.empty maxStack H_heap')
    (hcap : LkHasDelCap rt maxStack m) (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m)
    (hQ : ∀ m', (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') →
      (LkTwoZoneInv rt H_heap' H_persist ⋆ F) m' → Qpost (1#32, ()) m') :
    Func.wp Γ lk_dec.body (rt, p, ()) m Qpost X := by
  rcases hdrop with ⟨steps0, hdrop0⟩; rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (lkHeapZoneInv_to_core (sep_cast hm1 (by ac_rfl) :
    (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m) hcap)
  let minCap0 := w.rm.delCap
  have hmin_le : maxStack ≤ minCap0 := w.hMinCap
  have hcap_le : ∀ k, LkHasDelCap rt k m → k ≤ minCap0 :=
    fun _ hk => lkZoneCoreData_hasDelCap_le w hmW hk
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
  let w0 : LkZoneCoreData rt (H_heap.erase p) [] LkHeapMap.empty 1
      (lkExtraLiveOfObj p eo) minCap0 :=
    { w with
      addrs := w.addrs.erase p, nd := List.Nodup.erase p w.nd, disjHQ := fun _ => Or.inr rfl,
      hMinCap := Nat.le_refl minCap0,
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
      (lkExtraLiveOfObj p eo) minCap0 ⋆ eo.atPtr p) ⋆ (LkPersistMem H_persist ⋆ F)) m := by
    refine sep_cast
      (lkZoneCore_pack w0 (F := eo.atPtr p ⋆ LkPersistMem H_persist ⋆ F) ?_) (by ac_rfl)
    dsimp only [LkZoneCoreData.mem, w0] at hmW ⊢
    rw [lkHeapObjsMem_split_mem H_heap w.nd hp_mem hHp, hcongr0] at hmW; sep_ac hmW
  have hm_c0 : (cell64 p eo.hdr.toWord ⋆ (eo.pay.atPtr p eo.cap ⋆
      LkZoneCoreInv rt (H_heap.erase p) [] LkHeapMap.empty 1 (lkExtraLiveOfObj p eo) minCap0 ⋆
      LkPersistMem H_persist ⋆ F)) m := by
    change ((LkZoneCoreInv rt _ [] _ 1 _ minCap0 ⋆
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
          LkWorklistDropN H_persist s.1 s.2.1 s.2.2.1
            s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 maxStack H_heap')
        (fun s => LkZoneCoreInv rt s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 1
          (lkExtraLiveOfObj s.2.1 s.2.2.1) minCap0 ⋆ s.2.2.1.atPtr s.2.1)
        (LkPersistMem H_persist ⋆ F)
        (fun _L hL => hL (steps0, p, eo, LkHeapMap.erase H_heap p, [], LkHeapMap.empty) m'
          ⟨hp_ne0, hwf_p.2.1, hwf_p.2.2.2.2.2.1,
           fun d l hdl => ⟨(hwf_p.2.2.2.2.2.2 d l hdl).1, (hwf_p.2.2.2.2.2.2 d l hdl).2.1⟩,
           fun q => by dsimp only; by_cases hqp : q = p
                       · subst hqp; exact Or.inl (lkHeapMap_erase_self _ _)
                       · rw [lkHeapMap_erase_ne _ hqp]; exact hdisjHP q,
           hdrop0⟩ hm_loop0)
        fun _L ⟨steps, cur, o_cur, Hc, Qc, Hqc⟩ m1
          ⟨hcur_ne, hcur_sc, hcur_wf, hcur_mpz, hdisj_c, hdrop_c⟩ hm1 ih => ?_
      dsimp only [Blocks.get] at hcur_ne hcur_sc hcur_wf hcur_mpz hdisj_c hdrop_c hm1 ⊢
      have hcur_cap_ge : 8 ≤ o_cur.cap ∧ o_cur.cap ≤ 2 ^ 64 := by
        cases hp : o_cur.pay <;> rw [hp] at hcur_wf <;> unfold LkObjPayload.Wf at hcur_wf <;> omega
      have ⟨H1, Q1, Hq1, hcs, hQ1_le, hbranch⟩ :
          ∃ H1 Q1 Hq1,
            lkDecChildrenSteps H_persist Hc Qc Hqc o_cur.pay.children = some (H1, Q1, Hq1) ∧
            Q1.length ≤ maxStack ∧
            ((H1 = H_heap' ∧ Q1 = [] ∧ Hq1 = LkHeapMap.empty) ∨
             ∃ k nxt o_nxt Q1', steps = k + 1 ∧ Q1 = Q1' ++ [nxt] ∧ Hq1 nxt = some o_nxt ∧
               LkWorklistDropN H_persist k nxt o_nxt H1 Q1'
                 (LkHeapMap.erase Hq1 nxt) maxStack H_heap') := by
        cases hdrop_c with
        | done h => exact ⟨H_heap', [], LkHeapMap.empty, h, Nat.zero_le _, Or.inl ⟨rfl, rfl, rfl⟩⟩
        | @step k _ nxt _ o_nxt _ _ H1 Hq1 _ _ Q1' _ h hle hq hnext =>
            exact ⟨H1, Q1' ++ [nxt], Hq1, h, hle, Or.inr ⟨k, nxt, o_nxt, Q1', rfl, rfl, hq, hnext⟩⟩
      refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      apply wp_call_of_spec; apply hDropChildren; dsimp only [vals, Arg.val, lkDropChildrenSpec]
      refine ⟨o_cur, Hc, Hqc, H1, Hq1, H_persist, Qc, Q1, minCap0, F, hdisj_c, hcur_wf,
        hcur_mpz, hcs, Nat.le_trans hQ1_le hmin_le, sep_cast hm1 (by ac_rfl), fun m2 hm2 => ?_⟩
      refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
      obtain ⟨w2, hmW2⟩ := lkZoneCore_unpack (sep_cast hm2 (by ac_rfl) :
        (LkZoneCoreInv rt H1 Q1 Hq1 1 (lkSingleExtra cur o_cur.cap) minCap0 ⋆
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
      rcases hbranch with ⟨rfl, rfl, rfl⟩ | ⟨k, nxt, o_nxt, Q1', rfl, rfl, hHq1_nxt, hnext⟩
      · unfold lkRtMetaMem at hm4
        have hdel0 : BitVec.ofNat 64 w2.rm.delLen = 0#64 := by rw [w2.delLen]; rfl
        rw [hdel0] at hm4
        have hlo_sub :
            BitVec.ofNat 64 w2.rm.liveObjs - 1#64 = BitVec.ofNat 64 (w2.addrs.length + 0) := by
          rw [w2.liveObjs, List.length_nil, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ 1#64
        sym =>
          fsteps
          · tactic =>
              rename_i m5 hm5; let rm3 := { w2.rm with liveObjs := w2.addrs.length + 0 }
              have hcore5 := lkZoneCore_erase_extra (rm' := rm3) w2 w2.delLen w2.delLe w2.hMinCap
                rfl ⟨rfl, rfl⟩ (fun _ _ h => by simp [AllocMap.empty] at h) hdisj_cur (by
                  unfold lkRtMetaMem lkDelStackMem; dsimp only [rm3]; rw [← hlo_sub, hdel0]
                  sep_ac hm5 :
                  ((MultiHeapInv rt regs3 (AllocMap.erase w2.live cur) ⋆ lkRtMetaMem rt rm3 ⋆
                    lkDelStackMem rm3 [] w2.dsRest w2.dsCapBytes ⋆ lkHeapObjsMem H1 w2.addrs ⋆
                    lkHeapObjsMem LkHeapMap.empty []) ⋆ (LkPersistMem H_persist ⋆ F)) m5)
              exact fun k hk => lkHasDelCap_mono (hcap_le k hk) (lkZoneCore_to_hasDelCap hcore5)
          · tactic =>
              rename_i m5 hm5; let rm3 := { w2.rm with liveObjs := w2.addrs.length + 0 }
              have hcore5 := lkZoneCore_erase_extra (rm' := rm3) w2 w2.delLen w2.delLe w2.hMinCap
                rfl ⟨rfl, rfl⟩ (fun _ _ h => by simp [AllocMap.empty] at h) hdisj_cur (by
                  unfold lkRtMetaMem lkDelStackMem; dsimp only [rm3]; rw [← hlo_sub, hdel0]
                  sep_ac hm5 :
                  ((MultiHeapInv rt regs3 (AllocMap.erase w2.live cur) ⋆ lkRtMetaMem rt rm3 ⋆
                    lkDelStackMem rm3 [] w2.dsRest w2.dsCapBytes ⋆ lkHeapObjsMem H1 w2.addrs ⋆
                    lkHeapObjsMem LkHeapMap.empty []) ⋆ (LkPersistMem H_persist ⋆ F)) m5)
              exact sep_pure_l.mpr ⟨lkDecChildrenSteps_disj hdisj_c hcs,
                sep_cast (lkCore_to_heapZoneInv hcore5) (by ac_rfl)⟩
      · have hcap_pos : 0 < w2.rm.delCap := by have := w2.hMinCap; simp at hQ1_le; omega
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
            have hqnd := w2.qnd
            rw [List.nodup_append] at hqnd
            exact ⟨hqnd.1, fun hm => hqnd.2.2 nxt hm nxt List.mem_cons_self rfl⟩
          have hcongrQ := lkHeapObjsMem_congr Q1' fun q hq =>
            (lkHeapMap_erase_ne Hq1 (p := nxt) (q := q)
              (fun heq => by subst heq; exact hq1_nd.2 hq)).symm
          let rm3 :=
            { w2.rm with delLen := Q1'.length, liveObjs := w2.addrs.length + Q1'.length + 1 }
          let w3 : LkZoneCoreData rt H1 Q1' (LkHeapMap.erase Hq1 nxt) 1
              (lkExtraLiveOfObj nxt o_nxt) minCap0 :=
            { w2 with
              regs := regs3, live := AllocMap.erase w2.live cur,
              rm := rm3, dsRest := nxt :: w2.dsRest,
              qnd := hq1_nd.1,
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
                    List.mem_singleton, hqn, or_false] at h0 ⊢
                  exact h0,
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
              (lkExtraLiveOfObj nxt o_nxt) minCap0 ⋆ o_nxt.atPtr nxt) ⋆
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
             lkDecChildrenSteps_disj hdisj_c hcs, hnext⟩ hm_next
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

/-- Unified WP soundness proof for `lk_dec` against `lkDecSpec`, dispatching cleanly to
`lk_dec_twoZone_persist_noop`, `lk_dec_twoZone_nonfree`, and `lk_dec_twoZone_drop_wp`. -/
theorem lk_dec_wp (Γ : Env)
    (hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ (xs : Tup Val lk_dec.as) (m : Mem 64) (Qpost : Post lk_dec.rs) (X : XPost),
    lkDecSpec xs m Qpost X → Func.wp Γ lk_dec.body xs m Qpost X := by
  dsimp [lk_dec]; rintro ⟨rt, p, ⟨⟩⟩ m Qpost X ⟨H_heap, H_persist, F, hm, hcases⟩
  rcases hcases with ⟨po, hPp, hQ⟩ | ⟨hnonfree, hQ⟩ |
    ⟨eo, H_heap', maxStack, hHp, hrc1, hdrop, hcap, hQ⟩
  · exact lk_dec_twoZone_persist_noop Γ rt p H_heap H_persist po F m Qpost X hPp hm hQ
  · exact lk_dec_twoZone_nonfree Γ rt p H_heap H_persist F m Qpost X hnonfree hm hQ
  · exact lk_dec_twoZone_drop_wp Γ hDropChildren hFree rt p eo H_heap H_heap' H_persist
      maxStack F m Qpost X hHp hrc1 hdrop hcap hm hQ

end

end LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
