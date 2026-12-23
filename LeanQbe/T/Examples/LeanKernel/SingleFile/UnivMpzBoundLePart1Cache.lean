/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Reachable-MPZ Cache Specs & `lkExprSubHeap` (`SingleFile/UnivMpzBoundLePart1Cache`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) exact-RC `ExprMap` and
`ExprPSet` cache specifications over `SfTcMemSafeInvAtMemReach`:

1. **`lkExprSubHeap`:** Exact `TwoZoneEdge`-closed subheap of `H` covering every `LiveExprIn H`
   node, unconditionally satisfying `LkHeapTcWf M (lkExprSubHeap H)` (including `LkHeapNoDanglingH`
   with ZERO non-two-zone closure/thunk contamination!) and exact submap `lkExprSubHeap H ⊆ H_real`.
2. **All `4` Cache Specs over `SfTcMemSafeInvAtMemReach`:**
   - `msReach_mapFind_spec` (`lkExprMapFindRcLeSpec`),
   - `msReach_mapInsert_spec` (`lkExprMapInsertRcLeSpec lkDecExtCoreSpec`),
   - `msReach_psetContains_spec` (`lkExprPsetContainsRcLeSpec`),
   - `msReach_psetInsert_spec` (`lkExprPsetInsertRcLeSpec`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_liveObjAtH
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase (LkAlgHeapInvLe LkHeapMpzBoundLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeMapRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLePart1Cache leaked arch imports: {arch.toList}"

/-! ## 0. Exact `LiveExprIn` Subheap (`lkExprSubHeap`) & Strict-Subheap Transfer -/

private def LkIsTwoZonePay : LkObjPayload → Prop
  | .ctor _ _ | .array _ _ | .sarray _ _ _ | .string _ _ _ _ | .mpz _ _ _ _ _ | .external _ _ =>
    True
  | _ => False

private def TwoZonePayClosed (H : LkHeapMap) (p : BitVec 64) : Prop :=
  ∀ x, HeapReach H (Eq p) x → ∀ o, H x = some o → LkIsTwoZonePay o.pay

private theorem heapReach_eq_cases {H : LkHeapMap} {p x : BitVec 64}
    (hr : HeapReach H (Eq p) x) :
    x = p ∨ ∃ y, TwoZoneEdge H LkPersistMap.empty p y ∧ HeapReach H (Eq y) x := by
  induction hr with
  | root hEq => exact Or.inl hEq.symm
  | @step a b _ hedge ih =>
    rcases ih with rfl | ⟨y, hy, hya⟩
    · exact Or.inr ⟨b, hedge, TwoZoneReach.root rfl⟩
    · exact Or.inr ⟨y, hy, TwoZoneReach.step hya hedge⟩

private theorem twoZonePayClosed_scalar {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64}
    (hp : p = 0#64 ∨ isTaggedScalar p = true) : TwoZonePayClosed H p := by
  intro x hr o hx
  rcases heapReach_eq_cases hr with rfl | ⟨y, hedge, _⟩
  · rcases hp with rfl | hsc
    · exact absurd rfl (hwf _ _ hx).1
    · rw [(hwf _ _ hx).2] at hsc; cases hsc
  · rcases hedge with ⟨_, _, _, ⟨hp0, hns, _⟩, _⟩ | ⟨_, ⟨hp0, hns, _⟩, _⟩
    · rcases hp with rfl | hsc
      · exact absurd rfl hp0
      · rw [hns] at hsc; cases hsc
    · rcases hp with rfl | hsc
      · exact absurd rfl hp0
      · rw [hns] at hsc; cases hsc

private theorem twoZonePayClosed_ctor {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hch : ∀ c ∈ objs, TwoZonePayClosed H c) : TwoZonePayClosed H p := by
  intro x hr o hx
  rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
  · rcases heapReach_eq_cases hr with rfl | ⟨y, hedge, hyx⟩
    · rw [hx] at hop; injection hop with hEq; subst hEq; rw [hpay]; trivial
    · have hymem : y ∈ objs := by
        rcases hedge with ⟨_, objs', _, ⟨_, _, ⟨op', hop', _, _, hpay'⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
            ⟨_, ⟨_, _, ⟨op', _, hop', _, hpay'⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
        · rw [hop] at hop'; injection hop' with hEq; subst hEq
          rw [hpay] at hpay'; injection hpay' with hO _; exact hO ▸ hmem
        · cases hpe
        · rw [hop] at hop'; injection hop' with hEq; subst hEq; rw [hpay] at hpay'; cases hpay'
        · cases hpe
      exact hch y hymem x hyx o hx
  · cases hpe

private theorem twoZonePayClosed_array {H : LkHeapMap} {p : BitVec 64} {elems : List (BitVec 64)}
    (ha : LkArrayPtrs H LkPersistMap.empty elems p)
    (hch : ∀ c ∈ elems, TwoZonePayClosed H c) : TwoZonePayClosed H p := by
  intro x hr o hx
  rcases ha with ⟨_, _, ⟨op, ac, hop, _, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩
  · rcases heapReach_eq_cases hr with rfl | ⟨y, hedge, hyx⟩
    · rw [hx] at hop; injection hop with hEq; subst hEq; rw [hpay]; trivial
    · have hymem : y ∈ elems := by
        rcases hedge with ⟨_, _, _, ⟨_, _, ⟨op', hop', _, _, hpay'⟩ | ⟨_, hpe, _⟩⟩, _⟩ |
            ⟨elems', ⟨_, _, ⟨op', _, hop', _, hpay'⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
        · rw [hop] at hop'; injection hop' with hEq; subst hEq; rw [hpay] at hpay'; cases hpay'
        · cases hpe
        · rw [hop] at hop'; injection hop' with hEq; subst hEq
          rw [hpay] at hpay'; injection hpay' with _ hE; exact hE ▸ hmem
        · cases hpe
      exact hch y hymem x hyx o hx
  · cases hpe

private theorem twoZonePayClosed_string {H : LkHeapMap} {p : BitVec 64} {bs : List UInt8}
    (hs : LkStringRealizes H LkPersistMap.empty p bs) : TwoZonePayClosed H p := by
  intro x hr o hx
  rcases hs with ⟨_, _, _, ⟨op, _, _, _, hop, _, hpay, _⟩ | ⟨_, _, _, _, hpe, _⟩⟩
  · rcases heapReach_eq_cases hr with rfl | ⟨_, hedge, _⟩
    · rw [hx] at hop; injection hop with hEq; subst hEq; rw [hpay]; trivial
    · rcases hedge with ⟨_, _, _, ⟨_, _, ⟨op', hop', _, _, hpay'⟩ | ⟨_, hpe, _⟩⟩, _⟩ |
          ⟨_, ⟨_, _, ⟨op', _, hop', _, hpay'⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
      · rw [hop] at hop'; injection hop' with hEq; subst hEq; rw [hpay] at hpay'; cases hpay'
      · cases hpe
      · rw [hop] at hop'; injection hop' with hEq; subst hEq; rw [hpay] at hpay'; cases hpay'
      · cases hpe
  · cases hpe

private theorem isTaggedScalar_lkBox_c (n : BitVec 64) : isTaggedScalar (lkBox n) = true := by
  unfold isTaggedScalar lkBox; simp only [bne_iff_ne, ne_eq]
  intro h; have h0 := congrArg (fun x => x.getLsbD 0) h; simp at h0

private theorem twoZonePayClosed_nat {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64} {n : Nat}
    (hn : LkNatTwoZone H LkPersistMap.empty p n) : TwoZonePayClosed H p := by
  rcases hn with (⟨_, rfl⟩ | ⟨_, op, _, _, _, _, _, hop, _, hpay, _⟩) | ⟨_, _, _, _, hpe, _⟩
  · exact twoZonePayClosed_scalar hwf (Or.inr (isTaggedScalar_lkBox_c _))
  · intro x hr o hx
    rcases heapReach_eq_cases hr with rfl | ⟨_, hedge, _⟩
    · rw [hx] at hop; injection hop with hEq; subst hEq; rw [hpay]; trivial
    · rcases hedge with ⟨_, _, _, ⟨_, _, ⟨op', hop', _, _, hpay'⟩ | ⟨_, hpe, _⟩⟩, _⟩ |
          ⟨_, ⟨_, _, ⟨op', _, hop', _, hpay'⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
      · rw [hop] at hop'; injection hop' with hEq; subst hEq; rw [hpay] at hpay'; cases hpay'
      · cases hpe
      · rw [hop] at hop'; injection hop' with hEq; subst hEq; rw [hpay] at hpay'; cases hpay'
      · cases hpe
  · cases hpe

private theorem twoZonePayClosed_int {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64} {z : Int}
    (hz : LkIntTwoZone H LkPersistMap.empty p z) : TwoZonePayClosed H p := by
  rcases hz with ⟨_, _, rfl⟩ |
      ⟨_, _, _, ⟨op, _, _, _, _, _, hop, _, hpay, _⟩ | ⟨_, _, _, _, _, _, hpe, _⟩⟩
  · exact twoZonePayClosed_scalar hwf (Or.inr (isTaggedScalar_lkBox_c _))
  · intro x hr o hx
    rcases heapReach_eq_cases hr with rfl | ⟨_, hedge, _⟩
    · rw [hx] at hop; injection hop with hEq; subst hEq; rw [hpay]; trivial
    · rcases hedge with ⟨_, _, _, ⟨_, _, ⟨op', hop', _, _, hpay'⟩ | ⟨_, hpe, _⟩⟩, _⟩ |
          ⟨_, ⟨_, _, ⟨op', _, hop', _, hpay'⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
      · rw [hop] at hop'; injection hop' with hEq; subst hEq; rw [hpay] at hpay'; cases hpay'
      · cases hpe
      · rw [hop] at hop'; injection hop' with hEq; subst hEq; rw [hpay] at hpay'; cases hpay'
      · cases hpe
  · cases hpe

private theorem twoZonePayClosed_list {α : Type} {H : LkHeapMap} (hwf : LkHeapWf H)
    {R : α → BitVec 64 → Prop} (hR : ∀ a q, R a q → TwoZonePayClosed H q)
    {xs : List α} {p : BitVec 64} (hl : LkListRealizes H LkPersistMap.empty R xs p) :
    TwoZonePayClosed H p := by
  induction xs generalizing p with
  | nil => rw [hl]; exact twoZonePayClosed_scalar hwf (Or.inr (by decide))
  | cons a xs ih =>
    rcases hl with ⟨hp, tp, hc, ha, htl⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact hR a c ha
      · exact ih htl

private theorem twoZonePayClosed_name {H : LkHeapMap} (hwf : LkHeapWf H) {nm : LkName}
    {p : BitVec 64} (h : nm.Realizes H LkPersistMap.empty p) : TwoZonePayClosed H p := by
  induction nm generalizing p with
  | anonymous => rw [h]; exact twoZonePayClosed_scalar hwf (Or.inr (by decide))
  | str pre s ih =>
    rcases h with ⟨pp, sp, hc, hpre, hs⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl; exact ih hpre; exact twoZonePayClosed_string hs
  | num pre n ih =>
    rcases h with ⟨pp, np, hc, hpre, hn⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl; exact ih hpre; exact twoZonePayClosed_nat hwf hn

private theorem twoZonePayClosed_level {H : LkHeapMap} (hwf : LkHeapWf H) {u : LkLevel}
    {p : BitVec 64} (h : u.Realizes H LkPersistMap.empty p) : TwoZonePayClosed H p := by
  induction u generalizing p with
  | zero => rw [h]; exact twoZonePayClosed_scalar hwf (Or.inr (by decide))
  | succ u ih =>
    rcases h with ⟨up, hc, hu⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_singleton] at hm; subst hm; exact ih hu
  | max u v ihu ihv =>
    rcases h with ⟨up, vp, hc, hu, hv⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl; exact ihu hu; exact ihv hv
  | imax u v ihu ihv =>
    rcases h with ⟨up, vp, hc, hu, hv⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl; exact ihu hu; exact ihv hv
  | param nm =>
    rcases h with ⟨np, hc, hnm⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_singleton] at hm; subst hm; exact twoZonePayClosed_name hwf hnm
  | mvar nm =>
    rcases h with ⟨np, hc, hnm⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_singleton] at hm; subst hm; exact twoZonePayClosed_name hwf hnm

private theorem twoZonePayClosed_lit {H : LkHeapMap} (hwf : LkHeapWf H) {l : LkLiteral}
    {p : BitVec 64} (h : l.Realizes H LkPersistMap.empty p) : TwoZonePayClosed H p := by
  cases l with
  | natVal n =>
    rcases h with ⟨np, hc, hn⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_singleton] at hm; subst hm; exact twoZonePayClosed_nat hwf hn
  | strVal s =>
    rcases h with ⟨sp, hc, hs⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_singleton] at hm; subst hm; exact twoZonePayClosed_string hs

private theorem twoZonePayClosed_sub {H : LkHeapMap} (hwf : LkHeapWf H) {s : LkSubstringRaw}
    {p : BitVec 64} (h : s.Realizes H LkPersistMap.empty p) : TwoZonePayClosed H p := by
  rcases s with ⟨str, b, e⟩
  rcases h with ⟨sp, bp, ep, hc, hs, hb, he⟩
  exact twoZonePayClosed_ctor hc fun c hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact twoZonePayClosed_string hs
    · exact twoZonePayClosed_nat hwf hb
    · exact twoZonePayClosed_nat hwf he

private theorem twoZonePayClosed_info {H : LkHeapMap} (hwf : LkHeapWf H) {i : LkSourceInfo}
    {p : BitVec 64} (h : i.Realizes H LkPersistMap.empty p) : TwoZonePayClosed H p := by
  cases i with
  | original lead pos trail endPos =>
    rcases h with ⟨lp, pp, tp, ep, hc, hl, hp, ht, he⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact twoZonePayClosed_sub hwf hl
      · exact twoZonePayClosed_nat hwf hp
      · exact twoZonePayClosed_sub hwf ht
      · exact twoZonePayClosed_nat hwf he
  | synthetic pos endPos can =>
    rcases h with ⟨pp, ep, hc, hp, he⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact twoZonePayClosed_nat hwf hp
      · exact twoZonePayClosed_nat hwf he
  | none => rw [h]; exact twoZonePayClosed_scalar hwf (Or.inr (by decide))

private theorem twoZonePayClosed_preres {H : LkHeapMap} (hwf : LkHeapWf H)
    {r : LkSyntaxPreresolved} {p : BitVec 64} (h : r.Realizes H LkPersistMap.empty p) :
    TwoZonePayClosed H p := by
  cases r with
  | «namespace» ns =>
    rcases h with ⟨np, hc, hns⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_singleton] at hm; subst hm; exact twoZonePayClosed_name hwf hns
  | decl nm flds =>
    rcases h with ⟨np, fp, hc, hnm, hflds⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact twoZonePayClosed_name hwf hnm
      · exact twoZonePayClosed_list hwf (fun _ _ hs => twoZonePayClosed_string hs) hflds

mutual
private theorem twoZonePayClosed_syntax {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ (s : LkSyntax) (p : BitVec 64), s.Realizes H LkPersistMap.empty p → TwoZonePayClosed H p
  | .missing, _, h => by rw [h]; exact twoZonePayClosed_scalar hwf (Or.inr (by decide))
  | .node info kind args, p, h => by
    rcases h with ⟨ip, kp, ap, elems, hc, hi, hk, ha, hargs⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact twoZonePayClosed_info hwf hi
      · exact twoZonePayClosed_name hwf hk
      · exact twoZonePayClosed_array ha fun e he =>
          twoZonePayClosed_syntaxList hwf args elems hargs e he
  | .atom info val, p, h => by
    rcases h with ⟨ip, vp, hc, hi, hv⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact twoZonePayClosed_info hwf hi
      · exact twoZonePayClosed_string hv
  | .ident info rawVal val preres, p, h => by
    rcases h with ⟨ip, rp, vp, pp, hc, hi, hr, hv, hp⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact twoZonePayClosed_info hwf hi
      · exact twoZonePayClosed_sub hwf hr
      · exact twoZonePayClosed_name hwf hv
      · exact twoZonePayClosed_list hwf (fun _ _ hpr => twoZonePayClosed_preres hwf hpr) hp

private theorem twoZonePayClosed_syntaxList {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ (ss : List LkSyntax) (ps : List (BitVec 64)),
      LkSyntax.RealizesList H LkPersistMap.empty ss ps →
      ∀ q ∈ ps, TwoZonePayClosed H q
  | [], [], _, _, hq => nomatch hq
  | s :: ss, p :: ps, ⟨hs, hss⟩, q, hq => by
    rcases List.mem_cons.mp hq with rfl | htl
    · exact twoZonePayClosed_syntax hwf s q hs
    · exact twoZonePayClosed_syntaxList hwf ss ps hss q htl
  | [], _ :: _, h, _, _ => nomatch h
  | _ :: _, [], h, _, _ => nomatch h
end

private theorem twoZonePayClosed_dataValue {H : LkHeapMap} (hwf : LkHeapWf H) {v : LkDataValue}
    {p : BitVec 64} (h : v.Realizes H LkPersistMap.empty p) : TwoZonePayClosed H p := by
  cases v with
  | ofString s =>
    rcases h with ⟨sp, hc, hs⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_singleton] at hm; subst hm; exact twoZonePayClosed_string hs
  | ofBool b =>
    exact twoZonePayClosed_ctor h fun _ hm => nomatch hm
  | ofName nm =>
    rcases h with ⟨np, hc, hnm⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_singleton] at hm; subst hm; exact twoZonePayClosed_name hwf hnm
  | ofNat n =>
    rcases h with ⟨np, hc, hn⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_singleton] at hm; subst hm; exact twoZonePayClosed_nat hwf hn
  | ofInt z =>
    rcases h with ⟨ip, hc, hz⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_singleton] at hm; subst hm; exact twoZonePayClosed_int hwf hz
  | ofSyntax s =>
    rcases h with ⟨sp, hc, hs⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_singleton] at hm; subst hm; exact twoZonePayClosed_syntax hwf s c hs

private theorem twoZonePayClosed_expr {H : LkHeapMap} (hwf : LkHeapWf H) {e : LkExpr}
    {p : BitVec 64} (h : LiveExprIn H p e) : TwoZonePayClosed H p := by
  induction e generalizing p with
  | bvar i =>
    rcases h with ⟨ip, hc, hi, _⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_singleton] at hm; subst hm; exact twoZonePayClosed_nat hwf hi
  | fvar nm =>
    rcases h with ⟨np, hc, hnm⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_singleton] at hm; subst hm; exact twoZonePayClosed_name hwf hnm
  | mvar nm =>
    rcases h with ⟨np, hc, hnm⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_singleton] at hm; subst hm; exact twoZonePayClosed_name hwf hnm
  | sort u =>
    rcases h with ⟨up, hc, hu, _⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_singleton] at hm; subst hm; exact twoZonePayClosed_level hwf hu
  | const nm us =>
    rcases h with ⟨np, usp, hc, hnm, hus, _⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact twoZonePayClosed_name hwf hnm
      · exact twoZonePayClosed_list hwf (fun _ _ hl => twoZonePayClosed_level hwf hl) hus
  | app f a ihf iha =>
    rcases h with ⟨fp, ap, hc, hf, ha⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl; exact ihf hf; exact iha ha
  | lam nm ty b _ iht ihb =>
    rcases h with ⟨np, tp, bp, hc, hnm, ht, hb⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact twoZonePayClosed_name hwf hnm
      · exact iht ht
      · exact ihb hb
  | forallE nm ty b _ iht ihb =>
    rcases h with ⟨np, tp, bp, hc, hnm, ht, hb⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact twoZonePayClosed_name hwf hnm
      · exact iht ht
      · exact ihb hb
  | letE nm ty v b _ iht ihv ihb =>
    rcases h with ⟨np, tp, vp, bp, hc, hnm, ht, hv, hb⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact twoZonePayClosed_name hwf hnm
      · exact iht ht
      · exact ihv hv
      · exact ihb hb
  | lit l =>
    rcases h with ⟨lp, hc, hl⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_singleton] at hm; subst hm; exact twoZonePayClosed_lit hwf hl
  | mdata md e ih =>
    rcases h with ⟨mp, ep, hc, hmd, he⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact twoZonePayClosed_list hwf (fun ⟨k, v⟩ _ ⟨kp, vp, hcE, hk, hv⟩ =>
          twoZonePayClosed_ctor hcE fun c' hm' => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
            rcases hm' with rfl | rfl
            · exact twoZonePayClosed_name hwf hk
            · exact twoZonePayClosed_dataValue hwf hv) hmd
      · exact ih he
  | proj nm idx e ih =>
    rcases h with ⟨sp, ip, ep, hc, hnm, hi, he⟩
    exact twoZonePayClosed_ctor hc fun c hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact twoZonePayClosed_name hwf hnm
      · exact twoZonePayClosed_nat hwf hi
      · exact ih he

private theorem heapReach_exists_root {H : LkHeapMap} {R : BitVec 64 → Prop} {p : BitVec 64}
    (hr : HeapReach H R p) : ∃ r, R r ∧ HeapReach H (Eq r) p := by
  induction hr with
  | @root r hr0 => exact ⟨r, hr0, TwoZoneReach.root rfl⟩
  | step _ hedge ih =>
    obtain ⟨r, hr0, hrx⟩ := ih
    exact ⟨r, hr0, TwoZoneReach.step hrx hedge⟩

private theorem sfMapSlotRc_pos_of_mem {es : List LkExprMapEntryVal} {e : LkExprMapEntryVal}
    (hmem : e ∈ es) (hst : e.state ≠ 0#32) :
    (e.key ≠ 0#64 → 0 < sfMapSlotRc es e.key) ∧ (e.val ≠ 0#64 → 0 < sfMapSlotRc es e.val) := by
  induction es with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · unfold sfMapSlotRc; simp only [hst, ne_eq, not_false_eq_true, ↓reduceIte]
      exact ⟨fun _ => by unfold rcUnit; simp; omega,
             fun _ => by unfold rcUnit; simp; omega⟩
    · obtain ⟨hk, hv⟩ := ih htl
      unfold sfMapSlotRc
      exact ⟨fun hk0 => by have := hk hk0; omega, fun hv0 => by have := hv hv0; omega⟩

private theorem sfTcCachesMapRc_ge_slot (cs : SfTcCaches) (slot : SfCacheSlot) (p : BitVec 64) :
    sfMapSlotRc (sfGetMap cs slot).es p ≤ sfTcCachesMapRc cs p := by
  cases slot <;> unfold sfTcCachesMapRc sfGetMap <;> dsimp only <;> omega

private theorem liveExprIn_ne_zero {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : p ≠ 0#64 := by
  cases e with
  | bvar _ => rcases h with ⟨_, hc, _, _⟩; exact hc.1
  | fvar _ | mvar _ | lit _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | sort _ => rcases h with ⟨_, hc, _, _⟩; exact hc.1
  | const _ _ => rcases h with ⟨_, _, hc, _, _, _⟩; exact hc.1
  | app _ _ | mdata _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases h with ⟨_, _, _, hc, _, _, _⟩; exact hc.1
  | letE _ _ _ _ _ => rcases h with ⟨_, _, _, _, hc, _, _, _, _⟩; exact hc.1

public section

/-- Exact `TwoZoneEdge`-closed subheap of `H` keeping every object reachable from any
`LiveExprIn H q e` node (all of which have kernel two-zone payloads, guaranteeing unconditional
`LkHeapNoDanglingH` with exact submap `lkExprSubHeap H ⊆ H`). -/
@[expose] noncomputable def lkExprSubHeap (H : LkHeapMap) : LkHeapMap :=
  open Classical in fun p =>
    if HeapReach H (fun q => ∃ e, LiveExprIn H q e) p then H p else none

/-- Exact submap property `lkExprSubHeap H p = some o → H p = some o`. -/
theorem lkExprSubHeap_sub {H : LkHeapMap} :
    ∀ p o, lkExprSubHeap H p = some o → H p = some o := by
  classical
  intro p o hp; unfold lkExprSubHeap at hp; split at hp
  · exact hp
  · cases hp

/-- Strict `LkHeapMpzBoundWf` transfer into `lkExprSubHeap H`. -/
theorem lkExprSubHeap_mpzBound {H : LkHeapMap} (hB : LkHeapMpzBoundWf H) :
    LkHeapMpzBoundWf (lkExprSubHeap H) :=
  fun p o a s d ls c hp hpay => hB p o a s d ls c (lkExprSubHeap_sub p o hp) hpay

/-- Unconditional `LkHeapNoDanglingH (lkExprSubHeap H)` from `LkHeapStrictSub H H_real roots`. -/
theorem lkExprSubHeap_noDangling {H H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    (hSub : LkHeapStrictSub H H_real roots) (hwf : LkHeapWf H_real) (hnd : LkHeapNoDanglingH H_real)
    (hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap) :
    LkHeapNoDanglingH (lkExprSubHeap H) := by
  classical
  intro p o hp c hc
  unfold lkExprSubHeap at hp
  split at hp
  · rename_i hr
    have hwfH : LkHeapWf H := lkHeapStrictSub_wf hSub hwf
    obtain ⟨r, ⟨e, hre⟩, hrp⟩ := heapReach_exists_root hr
    have htz : LkIsTwoZonePay o.pay := twoZonePayClosed_expr hwfH hre p hrp o hp
    have hpR : H_real p = some o := hSub.1 p o hp
    have hpw : o.pay.Wf o.hdr o.cap := hpayWf p o hpR
    cases hpay : o.pay with
    | ctor objs sc =>
      rw [hpay] at hc hpw
      rcases hnd p o hpR c (by rw [hpay]; exact hc) with rfl | hsc | ⟨oc, hoc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · have hedgeR : TwoZoneEdge H_real LkPersistMap.empty p c :=
          Or.inl ⟨o.hdr.tag.toNat, objs, sc,
            ⟨(hwf p o hpR).1, (hwf p o hpR).2, Or.inl ⟨o, hpR, rfl, hpw.2.1, hpay⟩⟩, hc⟩
        have hcH : H c = some oc := hSub.2.2.1 p o hp c hedgeR oc hoc
        have hedgeH : TwoZoneEdge H LkPersistMap.empty p c :=
          Or.inl ⟨o.hdr.tag.toNat, objs, sc,
            ⟨(hwfH p o hp).1, (hwfH p o hp).2, Or.inl ⟨o, hp, rfl, hpw.2.1, hpay⟩⟩, hc⟩
        exact Or.inr (Or.inr ⟨oc, by
          unfold lkExprSubHeap; rw [ite_eq_left (TwoZoneReach.step hr hedgeH)]; exact hcH⟩)
    | array ac elems =>
      rw [hpay] at hc hpw
      rcases hnd p o hpR c (by rw [hpay]; exact hc) with rfl | hsc | ⟨oc, hoc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · have hedgeR : TwoZoneEdge H_real LkPersistMap.empty p c :=
          Or.inr ⟨elems,
            ⟨(hwf p o hpR).1, (hwf p o hpR).2, Or.inl ⟨o, ac, hpR, hpw.1, hpay⟩⟩, hc⟩
        have hcH : H c = some oc := hSub.2.2.1 p o hp c hedgeR oc hoc
        have hedgeH : TwoZoneEdge H LkPersistMap.empty p c :=
          Or.inr ⟨elems,
            ⟨(hwfH p o hp).1, (hwfH p o hp).2, Or.inl ⟨o, ac, hp, hpw.1, hpay⟩⟩, hc⟩
        exact Or.inr (Or.inr ⟨oc, by
          unfold lkExprSubHeap; rw [ite_eq_left (TwoZoneReach.step hr hedgeH)]; exact hcH⟩)
    | sarray _ _ _ | string _ _ _ _ | mpz _ _ _ _ _ | external _ _ =>
      rw [hpay] at hc; cases hc
    | closure _ _ _ _ _ | thunk _ _ | task _ _ | ref _ | promise _ =>
      rw [hpay] at htz; cases htz
  · cases hp

/-- Exact `LiveExprIn H p e → LiveExprIn (lkExprSubHeap H) p e`. -/
theorem lkExprSubHeap_liveExpr {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : LiveExprIn (lkExprSubHeap H) p e := by
  classical
  have hle : LkHeapLeOn (HeapReach H (Eq p)) H (lkExprSubHeap H) := by
    intro q o hr hq
    have hrAll : HeapReach H (fun r => ∃ e0, LiveExprIn H r e0) q :=
      heapReach_mono_root (fun r hr0 => hr0 ▸ ⟨e, he⟩) q hr
    exact ⟨o, by unfold lkExprSubHeap; rw [ite_eq_left hrAll]; exact hq, rfl, rfl, rfl, rfl⟩
  exact liveExprIn_mono_on hle (heapClosed_reach H (Eq p)) (TwoZoneReach.root rfl) he

/-- Exact reverse transfer `LiveExprIn (lkExprSubHeap H) p e → LiveExprIn H p e`. -/
theorem lkExprSubHeap_liveExpr_rev {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn (lkExprSubHeap H) p e) : LiveExprIn H p e :=
  liveExprIn_mono (fun q o _ hq => ⟨o, lkExprSubHeap_sub q o hq, rfl, rfl, rfl, rfl⟩) he

/-- Full `LkHeapTcWf M (lkExprSubHeap H)` from `LkHeapStrictSub H H_real roots`. -/
theorem lkExprSubHeap_tcWf {M : Nat} {H H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    (hSub : LkHeapStrictSub H H_real roots) (hwf : LkHeapWf H_real) (hnd : LkHeapNoDanglingH H_real)
    (hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap)
    (hmd : ∀ p e, LiveExprIn H_real p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e) :
    LkHeapTcWf M (lkExprSubHeap H) :=
  ⟨lkExprSubHeap_mpzBound hSub.2.1,
   lkExprSubHeap_noDangling hSub hwf hnd hpayWf,
   fun p e he =>
     hmd p e (liveExprIn_mono (lkHeapStrictSub_le hSub) (lkExprSubHeap_liveExpr_rev he))⟩

/-- Transfer `LiveExprIn H_real p e` back into strict subheap `H` whenever `p` is `HeapReach`
from `roots`. -/
theorem liveExprIn_of_strictSub {H H_real : LkHeapMap} {roots : BitVec 64 → Prop} {p : BitVec 64}
    {e : LkExpr} (hSub : LkHeapStrictSub H H_real roots) (hr : HeapReach H_real roots p)
    (he : LiveExprIn H_real p e) : LiveExprIn H p e :=
  liveExprIn_mono_on (fun q o hrq hq => ⟨o, hSub.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
    (heapClosed_reach H_real roots) hr he

end

/-! ## 1. Cache Buffer & `SfMemSafeCachesWf` Private Helpers -/

private def lkZoneCore_cast_ext_ms {rt : BitVec 64} {H : LkHeapMap} {e1 e2 : AllocMap}
    (h : e1 = e2) (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 e1 0) :
    LkZoneCoreData rt H [] LkHeapMap.empty 0 e2 0 := h ▸ w

private theorem lkZoneCore_cast_ext_fields_ms {rt : BitVec 64} {H : LkHeapMap} {e1 e2 : AllocMap}
    (h : e1 = e2) (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 e1 0) :
    (lkZoneCore_cast_ext_ms h w).regs = w.regs ∧ (lkZoneCore_cast_ext_ms h w).live = w.live ∧
    (lkZoneCore_cast_ext_ms h w).rm = w.rm ∧ (lkZoneCore_cast_ext_ms h w).addrs = w.addrs ∧
    (lkZoneCore_cast_ext_ms h w).dsRest = w.dsRest ∧
    (lkZoneCore_cast_ext_ms h w).dsCapBytes = w.dsCapBytes := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ms_getMap_wf {H R_pin cs} (slot : SfCacheSlot)
    (hcs : SfMemSafeCachesWf H R_pin cs) :
    (sfGetMap cs slot).Wf ∧ SfMapState01 (sfGetMap cs slot).es ∧
      SfMapSemOk (SfMemSafePairOk H) (sfGetMap cs slot).es ∧
      SfMapSlabWf (sfGetMap cs slot) := by
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    _, _, _, _, _, _, _, _, sl1, sl2, sl3, sl4, sl5, _⟩
  cases slot <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩

private theorem ms_getPset_wf {H R_pin cs} (slot : SfPsetSlot)
    (hcs : SfMemSafeCachesWf H R_pin cs) :
    (sfGetPset cs slot).Wf ∧ SfPsetState01 (sfGetPset cs slot).es ∧
      SfPsetSemOk (SfMemSafePairOk H) (sfGetPset cs slot).es ∧
      (∀ e ∈ (sfGetPset cs slot).es, e.state ≠ 0#64 →
        HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b) ∧
      SfPsetSlabWf (sfGetPset cs slot) := by
  rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    w6, z6, s6, c6, w7, z7, s7, c7, _, _, _, _, _, sl6, sl7, _⟩
  cases slot <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

private theorem ms_wf_setMap {H R_pin cs} (slot : SfCacheSlot) (ms' : SfMapState)
    (hcs : SfMemSafeCachesWf H R_pin cs) (hw : ms'.Wf) (hz : SfMapState01 ms'.es)
    (hs : SfMapSemOk (SfMemSafePairOk H) ms'.es) (hsl : SfMapSlabWf ms') :
    SfMemSafeCachesWf H R_pin (sfSetMap cs slot ms') := by
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, c6, w7, z7, s7, c7, sl1, sl2, sl3, sl4, sl5, sl6, sl7, hrcP⟩
  cases slot <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
    w6, z6, s6, c6, w7, z7, s7, c7, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, sl6, sl7, hrcP⟩

private theorem ms_wf_setPset {H R_pin cs} (slot : SfPsetSlot) (ps' : SfPsetState)
    (hcs : SfMemSafeCachesWf H R_pin cs) (hw : ps'.Wf) (hz : SfPsetState01 ps'.es)
    (hs : SfPsetSemOk (SfMemSafePairOk H) ps'.es)
    (hc : ∀ e ∈ ps'.es, e.state ≠ 0#64 →
      HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b)
    (hsl : SfPsetSlabWf ps')
    (hrcP' : ∀ p, sfPsetSlotRc (sfSetPset cs slot ps').pDefEq.es p +
      sfPsetSlotRc (sfSetPset cs slot ps').pFail.es p ≤ R_pin p) :
    SfMemSafeCachesWf H R_pin (sfSetPset cs slot ps') := by
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, c6, w7, z7, s7, c7, sl1, sl2, sl3, sl4, sl5, sl6, sl7, _⟩
  cases slot <;> exact ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, sl1, sl2, sl3, sl4, sl5, ‹_›, ‹_›, hrcP'⟩

private theorem ms_caches_pin_mono {H R_pin R_pin' cs} (hle : ∀ q, R_pin q ≤ R_pin' q)
    (hcs : SfMemSafeCachesWf H R_pin cs) : SfMemSafeCachesWf H R_pin' cs := by
  have hr : ∀ {p}, HeapReach H (rcSupp R_pin) p → HeapReach H (rcSupp R_pin') p := fun {p} hp =>
    heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; have := hle q; omega) p hp
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, c6, w7, z7, s7, c7, hSlab⟩
  exact ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, fun e he hs => ⟨hr (c6 e he hs).1, hr (c6 e he hs).2⟩,
    w7, z7, s7, fun e he hs => ⟨hr (c7 e he hs).1, hr (c7 e he hs).2⟩,
    sfCachesSlabRcWf_pin_mono hle hSlab⟩

private theorem ms_buf_disj_ne {p1 p2 : BitVec 64} {c1 c2 : Nat} {P1 P2 R : Mem 64 → Prop}
    {m : Mem 64} (h1 : ∀ m1, P1 m1 → region p1 c1 m1) (h2 : ∀ m2, P2 m2 → region p2 c2 m2)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hm : (P1 ⋆ P2 ⋆ R) m) : p1 ≠ p2 := by
  intro heq; subst heq
  obtain ⟨m1, m23, _, hd12, hm1, hm23⟩ := sep_iff.mp (by fperm hm : (P1 ⋆ (P2 ⋆ R)) m)
  obtain ⟨m2, w, rfl, _, hm2, _⟩ := sep_iff.mp hm23
  have hmem : p1 ∈ m1.inter (m2.union w) :=
    Std.ExtHashMap.mem_inter_iff.mpr ⟨mem_dom_of_region_pos hc1 (h1 m1 hm1),
      Std.ExtHashMap.mem_union_iff.mpr (Or.inl (mem_dom_of_region_pos hc2 (h2 m2 hm2)))⟩
  rw [hd12] at hmem; simp at hmem

private theorem ms_bufs_disj {H R_pin st} {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64}
    (hcs : SfMemSafeCachesWf H R_pin cs) (hm : (cs.mem st ⋆ R) m) :
    let m1 := cs.mInfer; let m2 := cs.mInferOnly; let m3 := cs.mWhnf
    let m4 := cs.mWhnfCore; let m5 := cs.mUnfold; let p6 := cs.pDefEq; let p7 := cs.pFail
    (m1.entries ≠ 0#64 → m1.entries ≠ m2.entries ∧ m1.entries ≠ m3.entries ∧
      m1.entries ≠ m4.entries ∧ m1.entries ≠ m5.entries ∧ m1.entries ≠ p6.entries ∧
      m1.entries ≠ p7.entries) ∧
    (m2.entries ≠ 0#64 → m2.entries ≠ m1.entries ∧ m2.entries ≠ m3.entries ∧
      m2.entries ≠ m4.entries ∧ m2.entries ≠ m5.entries ∧ m2.entries ≠ p6.entries ∧
      m2.entries ≠ p7.entries) ∧
    (m3.entries ≠ 0#64 → m3.entries ≠ m1.entries ∧ m3.entries ≠ m2.entries ∧
      m3.entries ≠ m4.entries ∧ m3.entries ≠ m5.entries ∧ m3.entries ≠ p6.entries ∧
      m3.entries ≠ p7.entries) ∧
    (m4.entries ≠ 0#64 → m4.entries ≠ m1.entries ∧ m4.entries ≠ m2.entries ∧
      m4.entries ≠ m3.entries ∧ m4.entries ≠ m5.entries ∧ m4.entries ≠ p6.entries ∧
      m4.entries ≠ p7.entries) ∧
    (m5.entries ≠ 0#64 → m5.entries ≠ m1.entries ∧ m5.entries ≠ m2.entries ∧
      m5.entries ≠ m3.entries ∧ m5.entries ≠ m4.entries ∧ m5.entries ≠ p6.entries ∧
      m5.entries ≠ p7.entries) ∧
    (p6.entries ≠ 0#64 → p6.entries ≠ m1.entries ∧ p6.entries ≠ m2.entries ∧
      p6.entries ≠ m3.entries ∧ p6.entries ≠ m4.entries ∧ p6.entries ≠ m5.entries ∧
      p6.entries ≠ p7.entries) ∧
    (p7.entries ≠ 0#64 → p7.entries ≠ m1.entries ∧ p7.entries ≠ m2.entries ∧
      p7.entries ≠ m3.entries ∧ p7.entries ≠ m4.entries ∧ p7.entries ≠ m5.entries ∧
      p7.entries ≠ p6.entries) := by
  rcases hcs with ⟨w1, _, _, w2, _, _, w3, _, _, w4, _, _, w5, _, _, w6, _, _, _, w7, _, _, _, _⟩
  let b1 := lkExprMapBufFoot cs.mInfer.entries cs.mInfer.cap cs.mInfer.es cs.mInfer.allocCap
  let b2 := lkExprMapBufFoot cs.mInferOnly.entries cs.mInferOnly.cap cs.mInferOnly.es
    cs.mInferOnly.allocCap
  let b3 := lkExprMapBufFoot cs.mWhnf.entries cs.mWhnf.cap cs.mWhnf.es cs.mWhnf.allocCap
  let b4 := lkExprMapBufFoot cs.mWhnfCore.entries cs.mWhnfCore.cap cs.mWhnfCore.es
    cs.mWhnfCore.allocCap
  let b5 := lkExprMapBufFoot cs.mUnfold.entries cs.mUnfold.cap cs.mUnfold.es cs.mUnfold.allocCap
  let b6 := lkExprPsetBufFoot cs.pDefEq.entries cs.pDefEq.cap cs.pDefEq.es cs.pDefEq.allocCap
  let b7 := lkExprPsetBufFoot cs.pFail.entries cs.pFail.cap cs.pFail.es cs.pFail.allocCap
  have hb' : ∃ Rh, (b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh) m := by
    unfold SfTcCaches.mem SfMapState.mem SfPsetState.mem at hm
    exact ⟨_, by dsimp only [b1, b2, b3, b4, b5, b6, b7]; fperm hm⟩
  obtain ⟨Rh, hb⟩ := hb'
  have mm : ∀ {a b : SfMapState} {Q : Mem 64 → Prop}, a.Wf → b.Wf → a.entries ≠ 0#64 →
      (lkExprMapBufFoot a.entries a.cap a.es a.allocCap ⋆
       lkExprMapBufFoot b.entries b.cap b.es b.allocCap ⋆ Q) m → a.entries ≠ b.entries := by
    intro a b Q ha hb hne hsep
    by_cases h0 : b.entries = 0#64
    · rw [h0]; exact hne
    · exact ms_buf_disj_ne (fun _ => mapBufFoot_to_region ha hne)
        (fun _ => mapBufFoot_to_region hb h0)
        (ha.2.2.2 hne).2.2.2.2.2 (hb.2.2.2 h0).2.2.2.2.2 hsep
  have mp : ∀ {a : SfMapState} {b : SfPsetState} {Q : Mem 64 → Prop}, a.Wf → b.Wf →
      a.entries ≠ 0#64 → (lkExprMapBufFoot a.entries a.cap a.es a.allocCap ⋆
       lkExprPsetBufFoot b.entries b.cap b.es b.allocCap ⋆ Q) m → a.entries ≠ b.entries := by
    intro a b Q ha hb hne hsep
    by_cases h0 : b.entries = 0#64
    · rw [h0]; exact hne
    · exact ms_buf_disj_ne (fun _ => mapBufFoot_to_region ha hne)
        (fun _ => psetBufFoot_to_region hb h0)
        (ha.2.2.2 hne).2.2.2.2.2 (hb.2.2.2 h0).2.2.2.2.2 hsep
  have pp : ∀ {a b : SfPsetState} {Q : Mem 64 → Prop}, a.Wf → b.Wf → a.entries ≠ 0#64 →
      (lkExprPsetBufFoot a.entries a.cap a.es a.allocCap ⋆
       lkExprPsetBufFoot b.entries b.cap b.es b.allocCap ⋆ Q) m → a.entries ≠ b.entries := by
    intro a b Q ha hb hne hsep
    by_cases h0 : b.entries = 0#64
    · rw [h0]; exact hne
    · exact ms_buf_disj_ne (fun _ => psetBufFoot_to_region ha hne)
        (fun _ => psetBufFoot_to_region hb h0)
        (ha.2.2.2 hne).2.2.2.2.2 (hb.2.2.2 h0).2.2.2.2.2 hsep
  have flip : ∀ {x y : BitVec 64}, (x ≠ 0#64 → x ≠ y) → y ≠ 0#64 → y ≠ x :=
    fun h hy heq => h (heq ▸ hy) heq.symm
  have d12 : cs.mInfer.entries ≠ 0#64 → cs.mInfer.entries ≠ cs.mInferOnly.entries := fun h =>
    mm w1 w2 h (by fperm hb : (b1 ⋆ b2 ⋆ (b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d13 : cs.mInfer.entries ≠ 0#64 → cs.mInfer.entries ≠ cs.mWhnf.entries := fun h =>
    mm w1 w3 h (by fperm hb : (b1 ⋆ b3 ⋆ (b2 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d14 : cs.mInfer.entries ≠ 0#64 → cs.mInfer.entries ≠ cs.mWhnfCore.entries := fun h =>
    mm w1 w4 h (by fperm hb : (b1 ⋆ b4 ⋆ (b2 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d15 : cs.mInfer.entries ≠ 0#64 → cs.mInfer.entries ≠ cs.mUnfold.entries := fun h =>
    mm w1 w5 h (by fperm hb : (b1 ⋆ b5 ⋆ (b2 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d16 : cs.mInfer.entries ≠ 0#64 → cs.mInfer.entries ≠ cs.pDefEq.entries := fun h =>
    mp w1 w6 h (by fperm hb : (b1 ⋆ b6 ⋆ (b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh)) m)
  have d17 : cs.mInfer.entries ≠ 0#64 → cs.mInfer.entries ≠ cs.pFail.entries := fun h =>
    mp w1 w7 h (by fperm hb : (b1 ⋆ b7 ⋆ (b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh)) m)
  have d23 : cs.mInferOnly.entries ≠ 0#64 → cs.mInferOnly.entries ≠ cs.mWhnf.entries := fun h =>
    mm w2 w3 h (by fperm hb : (b2 ⋆ b3 ⋆ (b1 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d24 : cs.mInferOnly.entries ≠ 0#64 → cs.mInferOnly.entries ≠ cs.mWhnfCore.entries := fun h =>
    mm w2 w4 h (by fperm hb : (b2 ⋆ b4 ⋆ (b1 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d25 : cs.mInferOnly.entries ≠ 0#64 → cs.mInferOnly.entries ≠ cs.mUnfold.entries := fun h =>
    mm w2 w5 h (by fperm hb : (b2 ⋆ b5 ⋆ (b1 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d26 : cs.mInferOnly.entries ≠ 0#64 → cs.mInferOnly.entries ≠ cs.pDefEq.entries := fun h =>
    mp w2 w6 h (by fperm hb : (b2 ⋆ b6 ⋆ (b1 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh)) m)
  have d27 : cs.mInferOnly.entries ≠ 0#64 → cs.mInferOnly.entries ≠ cs.pFail.entries := fun h =>
    mp w2 w7 h (by fperm hb : (b2 ⋆ b7 ⋆ (b1 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh)) m)
  have d34 : cs.mWhnf.entries ≠ 0#64 → cs.mWhnf.entries ≠ cs.mWhnfCore.entries := fun h =>
    mm w3 w4 h (by fperm hb : (b3 ⋆ b4 ⋆ (b1 ⋆ b2 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d35 : cs.mWhnf.entries ≠ 0#64 → cs.mWhnf.entries ≠ cs.mUnfold.entries := fun h =>
    mm w3 w5 h (by fperm hb : (b3 ⋆ b5 ⋆ (b1 ⋆ b2 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d36 : cs.mWhnf.entries ≠ 0#64 → cs.mWhnf.entries ≠ cs.pDefEq.entries := fun h =>
    mp w3 w6 h (by fperm hb : (b3 ⋆ b6 ⋆ (b1 ⋆ b2 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh)) m)
  have d37 : cs.mWhnf.entries ≠ 0#64 → cs.mWhnf.entries ≠ cs.pFail.entries := fun h =>
    mp w3 w7 h (by fperm hb : (b3 ⋆ b7 ⋆ (b1 ⋆ b2 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh)) m)
  have d45 : cs.mWhnfCore.entries ≠ 0#64 → cs.mWhnfCore.entries ≠ cs.mUnfold.entries := fun h =>
    mm w4 w5 h (by fperm hb : (b4 ⋆ b5 ⋆ (b1 ⋆ b2 ⋆ b3 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d46 : cs.mWhnfCore.entries ≠ 0#64 → cs.mWhnfCore.entries ≠ cs.pDefEq.entries := fun h =>
    mp w4 w6 h (by fperm hb : (b4 ⋆ b6 ⋆ (b1 ⋆ b2 ⋆ b3 ⋆ b5 ⋆ b7 ⋆ Rh)) m)
  have d47 : cs.mWhnfCore.entries ≠ 0#64 → cs.mWhnfCore.entries ≠ cs.pFail.entries := fun h =>
    mp w4 w7 h (by fperm hb : (b4 ⋆ b7 ⋆ (b1 ⋆ b2 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ Rh)) m)
  have d56 : cs.mUnfold.entries ≠ 0#64 → cs.mUnfold.entries ≠ cs.pDefEq.entries := fun h =>
    mp w5 w6 h (by fperm hb : (b5 ⋆ b6 ⋆ (b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b7 ⋆ Rh)) m)
  have d57 : cs.mUnfold.entries ≠ 0#64 → cs.mUnfold.entries ≠ cs.pFail.entries := fun h =>
    mp w5 w7 h (by fperm hb : (b5 ⋆ b7 ⋆ (b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ Rh)) m)
  have d67 : cs.pDefEq.entries ≠ 0#64 → cs.pDefEq.entries ≠ cs.pFail.entries := fun h =>
    pp w6 w7 h (by fperm hb : (b6 ⋆ b7 ⋆ (b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ Rh)) m)
  exact ⟨fun h => ⟨d12 h, d13 h, d14 h, d15 h, d16 h, d17 h⟩,
    fun h => ⟨flip d12 h, d23 h, d24 h, d25 h, d26 h, d27 h⟩,
    fun h => ⟨flip d13 h, flip d23 h, d34 h, d35 h, d36 h, d37 h⟩,
    fun h => ⟨flip d14 h, flip d24 h, flip d34 h, d45 h, d46 h, d47 h⟩,
    fun h => ⟨flip d15 h, flip d25 h, flip d35 h, flip d45 h, d56 h, d57 h⟩,
    fun h => ⟨flip d16 h, flip d26 h, flip d36 h, flip d46 h, flip d56 h, d67 h⟩,
    fun h => ⟨flip d17 h, flip d27 h, flip d37 h, flip d47 h, flip d57 h, flip d67 h⟩⟩

private def msBufList : List (BitVec 64 × Nat) → AllocMap
  | [] => AllocMap.empty
  | (b, c) :: tl => if b = 0#64 then msBufList tl else AllocMap.insert (msBufList tl) b c

private theorem msBufList_get {pre post : List (BitVec 64 × Nat)} {b : BitVec 64} {c : Nat}
    (hb : b ≠ 0#64) (hpre : ∀ x ∈ pre, x.1 ≠ b) :
    msBufList (pre ++ (b, c) :: post) b = some c := by
  induction pre with
  | nil => simp only [List.nil_append, msBufList, ite_eq_right hb, AllocMap.insert, ↓reduceIte]
  | cons hd tl ih =>
    simp only [List.cons_append, msBufList]
    have hne : b ≠ hd.1 := Ne.symm (hpre hd List.mem_cons_self)
    by_cases h0 : hd.1 = 0#64
    · rw [ite_eq_left h0]; exact ih fun x hx => hpre x (List.mem_cons_of_mem hd hx)
    · rw [ite_eq_right h0, AllocMap.insert_ne _ hne]
      exact ih fun x hx => hpre x (List.mem_cons_of_mem hd hx)

private theorem msBufList_none_mem {xs : List (BitVec 64 × Nat)} {b : BitVec 64}
    (h : msBufList xs b = none) : ∀ x ∈ xs, x.1 ≠ b ∨ b = 0#64 := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons hd tl ih =>
    intro x hx; simp only [msBufList] at h
    by_cases h0 : hd.1 = 0#64
    · rw [ite_eq_left h0] at h
      rcases List.mem_cons.mp hx with rfl | htl
      · by_cases hb0 : b = 0#64
        · exact Or.inr hb0
        · exact Or.inl (by rw [h0]; exact Ne.symm hb0)
      · exact ih h x htl
    · rw [ite_eq_right h0] at h
      have hne : b ≠ hd.1 := fun heq => by subst heq; simp [AllocMap.insert] at h
      rw [AllocMap.insert_ne _ hne] at h
      rcases List.mem_cons.mp hx with rfl | htl
      · exact Or.inl hne.symm
      · exact ih h x htl

private theorem msBufList_swap {pre post : List (BitVec 64 × Nat)} {oldB newB : BitVec 64}
    {oldC newC : Nat} (hne : newB ≠ 0#64)
    (hnone : msBufList (pre ++ (oldB, oldC) :: post) newB = none)
    (hold : oldB ≠ 0#64 → (∀ x ∈ pre, x.1 ≠ oldB) ∧ (∀ x ∈ post, x.1 ≠ oldB)) :
    msBufList (pre ++ (newB, newC) :: post) =
      if oldB = 0#64 then AllocMap.insert (msBufList (pre ++ (oldB, oldC) :: post)) newB newC
      else (AllocMap.insert (msBufList (pre ++ (oldB, oldC) :: post)) newB newC).erase oldB := by
  have hall := msBufList_none_mem hnone
  have hnewPre : ∀ x ∈ pre, x.1 ≠ newB := fun x hx =>
    (hall x (List.mem_append_left _ hx)).elim id fun h => absurd h hne
  have hnewOld : oldB ≠ newB :=
    (hall (oldB, oldC) (List.mem_append_right _ List.mem_cons_self)).elim id fun h => absurd h hne
  induction pre with
  | nil =>
    simp only [List.nil_append, msBufList, ite_eq_right hne]
    by_cases ho0 : oldB = 0#64
    · rw [ite_eq_left ho0, ite_eq_left ho0]
    · rw [ite_eq_right ho0, ite_eq_right ho0]
      have hpost := (hold ho0).2
      have hnotPost : msBufList post oldB = none := by
        clear hnone hall hnewPre hold
        induction post with
        | nil => rfl
        | cons hd tl ih =>
          simp only [msBufList]
          by_cases h0 : hd.1 = 0#64
          · rw [ite_eq_left h0]; exact ih fun x hx => hpost x (List.mem_cons_of_mem hd hx)
          · rw [ite_eq_right h0, AllocMap.insert_ne _ (Ne.symm (hpost hd List.mem_cons_self))]
            exact ih fun x hx => hpost x (List.mem_cons_of_mem hd hx)
      funext q
      by_cases hqo : q = oldB
      · subst hqo; simp [AllocMap.erase, AllocMap.insert, hnewOld, hnotPost]
      · by_cases hqn : q = newB
        · subst hqn; simp [AllocMap.erase, AllocMap.insert, hqo]
        · simp [AllocMap.erase, AllocMap.insert, hqo, hqn]
  | cons hd tl ih =>
    have hnoneTl : msBufList (tl ++ (oldB, oldC) :: post) newB = none := by
      simp only [List.cons_append, msBufList] at hnone
      by_cases h0 : hd.1 = 0#64
      · rwa [ite_eq_left h0] at hnone
      · rw [ite_eq_right h0,
          AllocMap.insert_ne _ (Ne.symm (hnewPre hd List.mem_cons_self))] at hnone
        exact hnone
    have hih := ih hnoneTl
      (fun ho => let ⟨h1, h2⟩ := hold ho; ⟨fun x hx => h1 x (List.mem_cons_of_mem hd hx), h2⟩)
      (fun x hx => hall x (List.mem_cons_of_mem hd hx))
      (fun x hx => hnewPre x (List.mem_cons_of_mem hd hx))
    simp only [List.cons_append, msBufList]
    by_cases h0 : hd.1 = 0#64
    · rw [ite_eq_left h0, ite_eq_left h0]; exact hih
    · rw [ite_eq_right h0, ite_eq_right h0, hih]
      have hhdN : hd.1 ≠ newB := hnewPre hd List.mem_cons_self
      by_cases ho0 : oldB = 0#64
      · rw [ite_eq_left ho0, ite_eq_left ho0]
        funext q; by_cases hqn : q = newB <;> by_cases hqd : q = hd.1
        · subst hqn; exact absurd hqd.symm hhdN
        · subst hqn; simp [AllocMap.insert, hqd]
        · subst hqd; simp [AllocMap.insert, hqn]
        · simp [AllocMap.insert, hqn, hqd]
      · rw [ite_eq_right ho0, ite_eq_right ho0]
        have hhdO : hd.1 ≠ oldB := (hold ho0).1 hd List.mem_cons_self
        funext q; by_cases hqo : q = oldB <;> by_cases hqn : q = newB <;> by_cases hqd : q = hd.1
        · subst hqo; exact absurd hqn hnewOld
        · subst hqo; exact absurd hqn hnewOld
        · subst hqo; exact absurd hqd.symm hhdO
        · subst hqo; simp [AllocMap.erase, AllocMap.insert, hqd]
        · subst hqn; exact absurd hqd.symm hhdN
        · subst hqn; simp [AllocMap.erase, AllocMap.insert, hqo, hqd]
        · subst hqd; simp [AllocMap.erase, AllocMap.insert, hqo, hqn]
        · simp [AllocMap.erase, AllocMap.insert, hqo, hqn, hqd]

private theorem ms_bufLive_get_map {H R_pin st cs R m} (slot : SfCacheSlot)
    (hcs : SfMemSafeCachesWf H R_pin cs) (hm : (cs.mem st ⋆ R) m)
    (hne : (sfGetMap cs slot).entries ≠ 0#64) :
    cs.bufLive (sfGetMap cs slot).entries = some (sfGetMap cs slot).allocCap := by
  have hd := ms_bufs_disj hcs hm
  cases slot
  · exact msBufList_get (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap),
      (cs.mInferOnly.entries, cs.mInferOnly.allocCap)]) (post := []) hne
      (by intro x hx; obtain ⟨a, b, c, d, e, f⟩ := hd.1 hne
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›)
  · exact msBufList_get (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap)])
      (post := [(cs.mInfer.entries, cs.mInfer.allocCap)]) hne
      (by intro x hx; obtain ⟨a, b, c, d, e, f⟩ := hd.2.1 hne
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›)
  · exact msBufList_get (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap)])
      (post := [(cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hne
      (by intro x hx; obtain ⟨a, b, c, d, e, f⟩ := hd.2.2.1 hne
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›)
  · exact msBufList_get (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap)])
      (post := [(cs.mWhnf.entries, cs.mWhnf.allocCap),
        (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hne
      (by intro x hx; obtain ⟨a, b, c, d, e, f⟩ := hd.2.2.2.1 hne
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> exact Ne.symm ‹_›)
  · exact msBufList_get (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap)])
      (post := [(cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
        (cs.mWhnf.entries, cs.mWhnf.allocCap), (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hne
      (by intro x hx; obtain ⟨a, b, c, d, e, f⟩ := hd.2.2.2.2.1 hne
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact Ne.symm ‹_›)

private theorem ms_bufLive_get_pset {H R_pin st cs R m} (slot : SfPsetSlot)
    (hcs : SfMemSafeCachesWf H R_pin cs) (hm : (cs.mem st ⋆ R) m)
    (hne : (sfGetPset cs slot).entries ≠ 0#64) :
    cs.bufLive (sfGetPset cs slot).entries = some (sfGetPset cs slot).allocCap := by
  have hd := ms_bufs_disj hcs hm
  cases slot
  · exact msBufList_get (pre := [(cs.pFail.entries, cs.pFail.allocCap)])
      (post := [(cs.mUnfold.entries, cs.mUnfold.allocCap),
        (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap),
        (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hne
      (by intro x hx; have := hd.2.2.2.2.2.1 hne
          simp only [List.mem_singleton] at hx; rw [hx]; exact Ne.symm this.2.2.2.2.2)
  · exact msBufList_get (pre := [])
      (post := [(cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
        (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap),
        (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hne (fun _ h => nomatch h)

private theorem ms_bufLive_swap_map {H R_pin st cs R m} (slot : SfCacheSlot) (ms' : SfMapState)
    (hcs : SfMemSafeCachesWf H R_pin cs) (hm : (cs.mem st ⋆ R) m)
    (hneNew : ms'.entries ≠ 0#64) (hNewNotIn : cs.bufLive ms'.entries = none) :
    (sfSetMap cs slot ms').bufLive =
      if (sfGetMap cs slot).entries = 0#64 then AllocMap.insert cs.bufLive ms'.entries ms'.allocCap
      else (AllocMap.insert cs.bufLive ms'.entries ms'.allocCap).erase
        (sfGetMap cs slot).entries := by
  have hd := ms_bufs_disj hcs hm
  cases slot
  · exact msBufList_swap (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap),
      (cs.mInferOnly.entries, cs.mInferOnly.allocCap)]) (post := []) hneNew hNewNotIn fun ho =>
      let ⟨a, b, c, d, e, f⟩ := hd.1 ho
      ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›,
       fun _ h => nomatch h⟩
  · exact msBufList_swap (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap)])
      (post := [(cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
      let ⟨a, b, c, d, e, f⟩ := hd.2.1 ho
      ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›,
       by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact a.symm⟩
  · exact msBufList_swap (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap)])
      (post := [(cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
      let ⟨a, b, c, d, e, f⟩ := hd.2.2.1 ho
      ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›,
       by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact Ne.symm ‹_›⟩
  · exact msBufList_swap (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap)])
      (post := [(cs.mWhnf.entries, cs.mWhnf.allocCap),
        (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
      let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.1 ho
      ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> exact Ne.symm ‹_›,
       by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩
  · exact msBufList_swap (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap)])
      (post := [(cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
        (cs.mWhnf.entries, cs.mWhnf.allocCap), (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
      let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.2.1 ho
      ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact Ne.symm ‹_›,
       by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩

private theorem ms_bufLive_swap_pset {H R_pin st cs R m} (slot : SfPsetSlot) (ps' : SfPsetState)
    (hcs : SfMemSafeCachesWf H R_pin cs) (hm : (cs.mem st ⋆ R) m)
    (hneNew : ps'.entries ≠ 0#64) (hNewNotIn : cs.bufLive ps'.entries = none) :
    (sfSetPset cs slot ps').bufLive =
      if (sfGetPset cs slot).entries = 0#64 then AllocMap.insert cs.bufLive ps'.entries ps'.allocCap
      else (AllocMap.insert cs.bufLive ps'.entries ps'.allocCap).erase
        (sfGetPset cs slot).entries := by
  have hd := ms_bufs_disj hcs hm
  cases slot
  · exact msBufList_swap (pre := [(cs.pFail.entries, cs.pFail.allocCap)])
      (post := [(cs.mUnfold.entries, cs.mUnfold.allocCap),
        (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap),
        (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
      let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.2.2.1 ho
      ⟨by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact f.symm,
       by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩
  · exact msBufList_swap (pre := [])
      (post := [(cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
        (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap),
        (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
      let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.2.2.2 ho
      ⟨(fun _ h => nomatch h),
       by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩

private theorem ms_allocMapUnion_swap_cs {rawBase A_ext b1 b2 A : AllocMap}
    {oldB newB : BitVec 64} {oldC newC : Nat}
    (hdisjRB : ∀ p, rawBase p = none ∨ b1 p = none)
    (hdisjEB : ∀ p, A_ext p = none ∨ b1 p = none)
    (hdisjBA : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext b1) p = none ∨ A p = none)
    (hNotIn : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b1)) A newB = none)
    (hold : oldB ≠ 0#64 → b1 oldB = some oldC)
    (hswap : b2 = if oldB = 0#64 then AllocMap.insert b1 newB newC
      else (AllocMap.insert b1 newB newC).erase oldB) :
    (∀ p, rawBase p = none ∨ b2 p = none) ∧
    (∀ p, A_ext p = none ∨ b2 p = none) ∧
    (∀ p, allocMapUnion rawBase (allocMapUnion A_ext b2) p = none ∨ A p = none) ∧
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b2)) A =
      if oldB = 0#64 then
        AllocMap.insert (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b1)) A) newB newC
      else (AllocMap.insert (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b1)) A)
        newB newC).erase oldB := by
  have hNewAll : rawBase newB = none ∧ A_ext newB = none ∧ b1 newB = none ∧ A newB = none := by
    rw [allocMapUnion_none_iff, allocMapUnion_none_iff, allocMapUnion_none_iff] at hNotIn
    exact ⟨hNotIn.1.1, hNotIn.1.2.1, hNotIn.1.2.2, hNotIn.2⟩
  have hOldOut : oldB ≠ 0#64 →
      rawBase oldB = none ∧ A_ext oldB = none ∧ A oldB = none := fun h => by
    have hb := hold h
    refine ⟨?_, ?_, ?_⟩
    · rcases hdisjRB oldB with h1 | h1; exact h1; rw [hb] at h1; cases h1
    · rcases hdisjEB oldB with h1 | h1; exact h1; rw [hb] at h1; cases h1
    · rcases hdisjBA oldB with h1 | h1
      · rw [allocMapUnion_none_iff, allocMapUnion_none_iff] at h1; rw [hb] at h1; cases h1.2.2
      · exact h1
  have hDisjKeep : ∀ {X : AllocMap}, (∀ p, X p = none ∨ b1 p = none) → X newB = none →
      ∀ p, X p = none ∨ b2 p = none := fun {X} hX hXnew p => by
    subst hswap
    by_cases hp : p = newB
    · subst hp; exact Or.inl hXnew
    · by_cases hpo : p = oldB
      · subst hpo; by_cases ho0 : p = 0#64
        · rw [ite_eq_left ho0, AllocMap.insert_ne _ hp]; exact hX p
        · rw [ite_eq_right ho0]; right; simp [AllocMap.erase]
      · by_cases ho0 : oldB = 0#64
        · rw [ite_eq_left ho0, AllocMap.insert_ne _ hp]; exact hX p
        · rw [ite_eq_right ho0, AllocMap.erase_ne _ hpo, AllocMap.insert_ne _ hp]; exact hX p
  have hdisjRB2 := hDisjKeep hdisjRB hNewAll.1
  have hdisjEB2 := hDisjKeep hdisjEB hNewAll.2.1
  have hdisjB1A : ∀ p, b1 p = none ∨ A p = none := fun p => by
    rcases hdisjBA p with h1 | h1
    · rw [allocMapUnion_none_iff, allocMapUnion_none_iff] at h1; exact Or.inl h1.2.2
    · exact Or.inr h1
  have hdisjB2A : ∀ p, b2 p = none ∨ A p = none := by
    intro p; exact (hDisjKeep (fun q => (hdisjB1A q).symm) hNewAll.2.2.2 p).symm
  refine ⟨hdisjRB2, hdisjEB2, fun p => ?_, ?_⟩
  · rcases hdisjBA p with h1 | h1
    · rw [allocMapUnion_none_iff, allocMapUnion_none_iff] at h1
      rcases hdisjB2A p with hb2 | ha
      · left; rw [allocMapUnion_none_iff, allocMapUnion_none_iff]; exact ⟨h1.1, h1.2.1, hb2⟩
      · exact Or.inr ha
    · exact Or.inr h1
  · subst hswap; funext p; unfold allocMapUnion
    by_cases ho0 : oldB = 0#64
    · rw [ite_eq_left ho0, ite_eq_left ho0]
      by_cases hp : p = newB
      · subst hp; simp [AllocMap.insert, hNewAll.1, hNewAll.2.1]
      · simp [AllocMap.insert, hp]
    · rw [ite_eq_right ho0, ite_eq_right ho0]
      by_cases hpo : p = oldB
      · subst hpo; obtain ⟨h1, h2, h3⟩ := hOldOut ho0; simp [AllocMap.erase, h1, h2, h3]
      · by_cases hp : p = newB
        · subst hp; simp [AllocMap.erase, AllocMap.insert, hpo, hNewAll.1, hNewAll.2.1]
        · simp [AllocMap.erase, AllocMap.insert, hpo, hp]

private theorem ms_inc_objs_step {addrs : List (BitVec 64)} {H : LkHeapMap} {p : BitVec 64}
    {F' : Mem 64 → Prop} {m' : Mem 64} {Q' : Post []}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwf : ∀ q o, H q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.rc ≠ 0#32)
    (hp : LkLiveObjAtH H p) (hm' : (lkHeapObjsMem H addrs ⋆ F') m')
    (hQ' : ∀ m'', (lkHeapObjsMem (H.incAtN p 1) addrs ⋆ F') m'' → Q' () m'') :
    lkIncSpec (p, ()) m' Q' (fun _ _ _ _ => False) := by
  dsimp only [lkIncSpec]
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · rw [ite_eq_left hskip]
    have hEq : H.incAtN p 1 = H := by
      unfold LkHeapMap.incAtN; cases h : H p with
      | none => rfl
      | some o =>
        rcases hskip with rfl | hsc
        · exact absurd rfl (hwf 0#64 o h).1
        · rw [(hwf p o h).2.1] at hsc; cases hsc
    rw [hEq] at hQ'; exact hQ' m' hm'
  · rw [ite_eq_right hskip]
    rcases hp with h0 | hsc | ⟨op, hop⟩
    · exact absurd (Or.inl h0) hskip
    · exact absurd (Or.inr hsc) hskip
    · have hmemA : p ∈ addrs := (hdom p).mp ⟨op, hop⟩
      have hExt : ∀ (xs : List (BitVec 64)) (F0 : Mem 64 → Prop) (m0 : Mem 64),
          xs.Nodup → p ∈ xs → (lkHeapObjsMem H xs ⋆ F0) m0 →
          ∃ R0, (LeanObjHdr.bytesRep.atPtr p op.hdr ⋆ R0) m0 ∧
            ∀ m1, (LeanObjHdr.bytesRep.atPtr p (lkIncRcN op.hdr 1) ⋆ R0) m1 →
              (lkHeapObjsMem (H.incAtN p 1) xs ⋆ F0) m1 := by
        intro xs; induction xs with
        | nil => intro _ _ _ h; cases h
        | cons x tl ih =>
          intro F0 m0 hnd' hmem hm0; rcases List.nodup_cons.mp hnd' with ⟨hxtl, hndtl⟩
          unfold lkHeapObjsMem at hm0 ⊢
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · rw [hop] at hm0; unfold LkHeapObj.atPtr at hm0
            refine ⟨op.pay.atPtr p op.cap ⋆ lkHeapObjsMem H tl ⋆ F0, by fperm hm0,
              fun m1 hm1 => ?_⟩
            have hcongr := lkHeapObjsMem_congr (H1 := H) (H2 := H.incAtN p 1) tl
              fun q hq => by
                have hqp : q ≠ p := fun h => hxtl (h ▸ hq)
                unfold LkHeapMap.incAtN; rw [hop]; simp [LkHeapMap.insert, hqp]
            have hself : H.incAtN p 1 p = some { op with hdr := lkIncRcN op.hdr 1 } := by
              unfold LkHeapMap.incAtN; rw [hop]; simp [LkHeapMap.insert]
            rw [hself, ← hcongr]; unfold LkHeapObj.atPtr; fperm hm1
          · have hxp : x ≠ p := fun h => hxtl (h ▸ hmem')
            cases hx : H x with
            | none => rw [hx] at hm0; obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hm0
                      obtain ⟨_, _, _, _, hf, _⟩ := sep_iff.mp h1; exact False.elim hf
            | some ox =>
              rw [hx] at hm0
              obtain ⟨R0, hR0, hBack⟩ := ih (ox.atPtr x ⋆ F0) m0 hndtl hmem' (by fperm hm0 :
                (lkHeapObjsMem H tl ⋆ (ox.atPtr x ⋆ F0)) m0)
              refine ⟨R0, hR0, fun m1 hm1 => ?_⟩
              have h1 := hBack m1 hm1
              have hxh : H.incAtN p 1 x = some ox := by
                unfold LkHeapMap.incAtN; rw [hop]; simp [LkHeapMap.insert, hxp, hx]
              rw [hxh]; dsimp only; fperm h1
      obtain ⟨R0, hR0, hBack⟩ := hExt addrs F' m' hnd hmemA hm'
      exact ⟨op.hdr, R0, hR0, fun m'' hm'' => hQ' m'' (hBack m'' hm'')⟩

private theorem ms_same_incAtN {H : LkHeapMap} (p : BitVec 64)
    (hrc : ∀ q o, H q = some o → o.hdr.rc ≠ 0#32) :
    (∀ q, (∃ o, H.incAtN p 1 q = some o) ↔ (∃ o, H q = some o)) ∧
    (∀ q o, H.incAtN p 1 q = some o → ∃ o0, H q = some o0 ∧ o.cap = o0.cap ∧
      o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag ∧ o.hdr.other = o0.hdr.other ∧
      o.hdr.csSz = o0.hdr.csSz ∧ o.hdr.rc ≠ 0#32) := by
  have hInc := heapIncAt_of_incAtN (H := H) (v := p) fun o ho => hrc p o ho
  constructor
  · intro q; by_cases hqp : q = p
    · subst hqp; cases hp : H q with
      | none => have h2 := hInc.2; rw [hp] at h2; simp [h2]
      | some op => have h2 := hInc.2; rw [hp] at h2; obtain ⟨oh, hoh, _⟩ := h2; simp [hoh]
    · rw [hInc.1 q hqp]
  · intro q o hq; by_cases hqp : q = p
    · subst hqp; cases hp : H q with
      | none => have h2 := hInc.2; rw [hp] at h2; rw [h2] at hq; cases hq
      | some op =>
        have h2 := hInc.2; rw [hp] at h2
        obtain ⟨oh, hoh, _, hoh0, hcap, hpay, htag, hoth, hcsz, _⟩ := h2
        rw [hoh] at hq; injection hq with hEq; subst hEq
        exact ⟨op, rfl, hcap, hpay, htag, hoth, hcsz, hoh0⟩
    · rw [hInc.1 q hqp] at hq; exact ⟨o, hq, rfl, rfl, rfl, rfl, rfl, hrc q o hq⟩

private theorem ms_zoneCore_pack_same {rt : BitVec 64} {H H' : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {mB : Mem 64} (w1 : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0)
    (hdomEq : ∀ p, (∃ o, H' p = some o) ↔ (∃ o, H p = some o))
    (hSame : ∀ p o, H' p = some o → ∃ o0, H p = some o0 ∧ o.cap = o0.cap ∧ o.pay = o0.pay ∧
      o.hdr.tag = o0.hdr.tag ∧ o.hdr.other = o0.hdr.other ∧ o.hdr.csSz = o0.hdr.csSz ∧
      o.hdr.rc ≠ 0#32)
    (hmB : (MultiHeapInv rt w1.regs w1.live ⋆ lkRtMetaMem rt w1.rm ⋆
      lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆ lkHeapObjsMem H' w1.addrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) mB) :
    (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) mB := by
  let w' : LkZoneCoreData rt H' [] LkHeapMap.empty 0 ext 0 :=
    { w1 with
      disjHQ := fun _ => Or.inr rfl,
      domH := fun q => (hdomEq q).trans (w1.domH q),
      objWf := fun q o hqo => by
        rcases hqo with h1 | h2
        · obtain ⟨o0, h0, hcap, hpay, htag, hoth, hcsz, hrc0⟩ := hSame q o h1
          have hw := w1.objWf q o0 (Or.inl h0)
          have hwfP' : o.pay.Wf o.hdr o.cap := by
            have hwf0 := hw.2.2.2.2.2.1; rw [hpay, hcap]
            cases hp0 : o0.pay <;>
              (rw [hp0] at hwf0; dsimp only [LkObjPayload.Wf] at hwf0 ⊢
               try rw [htag]
               try rw [hoth]
               exact hwf0)
          exact ⟨hw.1, hw.2.1, hw.2.2.1, hrc0, hcap ▸ hw.2.2.2.2.1, hwfP',
            fun d l hdl => hw.2.2.2.2.2.2 d l (hpay ▸ hdl)⟩
        · unfold LkHeapMap.empty at h2; cases h2
      liveDom := fun q => by
        rw [w1.liveDom q]; constructor
        · rintro (h1 | h2 | h3 | h4 | ⟨r, o0, lc, hr0, hmp⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          · rcases hr0 with h1 | h2
            · obtain ⟨o1, h1'⟩ := (hdomEq r).mpr ⟨o0, h1⟩
              obtain ⟨o0', h0', _, hpay, _, _, _, _⟩ := hSame r o1 h1'
              rw [h1] at h0'; injection h0' with hEq; subst hEq
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o1, lc, Or.inl h1', hpay ▸ hmp⟩)))
            · unfold LkHeapMap.empty at h2; cases h2
        · rintro (h1 | h2 | h3 | h4 | ⟨r, o1, lc, hr1, hmp⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          · rcases hr1 with h1 | h2
            · obtain ⟨o0, h0, _, hpay, _, _, _, _⟩ := hSame r o1 h1
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o0, lc, Or.inl h0, hpay ▸ hmp⟩)))
            · unfold LkHeapMap.empty at h2; cases h2 }
  have hcore := lkZoneCore_pack w' (F := LkPersistMem LkPersistMap.empty ⋆ F)
    (by dsimp only [LkZoneCoreData.mem, w']; fperm hmB)
  exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩


private theorem ms_heap_incAtN_state_le {M : Nat} {H : LkHeapMap} (x : BitVec 64)
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (hmd : ∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e)
    (hmpz : LkHeapMpzWf H) (hmpzLe : LkHeapMpzBoundLe H)
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o) :
    H ⊆_heap H.incAtN x 1 ∧ LkHeapWf (H.incAtN x 1) ∧ LkHeapNoDanglingH (H.incAtN x 1) ∧
    (∀ p e, LiveExprIn (H.incAtN x 1) p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e) ∧
    LkHeapMpzWf (H.incAtN x 1) ∧ LkHeapMpzBoundLe (H.incAtN x 1) ∧
    (∀ p o, H.incAtN x 1 p = some o → LkObjCsSzWf o) := by
  have hsub : ∀ p o', H.incAtN x 1 p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
      o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
      o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap := by
    intro p o' hp'; unfold LkHeapMap.incAtN at hp'
    cases hx : H x with
    | none => rw [hx] at hp'; exact ⟨o', hp', rfl, rfl, rfl, rfl, rfl⟩
    | some ox =>
      rw [hx] at hp'; by_cases hpx : p = x
      · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp'; subst hp'
        exact ⟨ox, hx, rfl, by simp only [lkIncRcN]; (repeat any_goals split) <;> rfl,
          by simp only [lkIncRcN]; (repeat any_goals split) <;> rfl,
          by simp only [lkIncRcN]; (repeat any_goals split) <;> rfl, rfl⟩
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp'
        exact ⟨o', hp', rfl, rfl, rfl, rfl, rfl⟩
  have hleBack : H.incAtN x 1 ⊆_heap H := fun p o' _ hp' =>
    let ⟨o0, h0, h1, h2, h3, h4, _⟩ := hsub p o' hp'
    ⟨o0, h0, h1.symm, h2.symm, h3.symm, h4.symm⟩
  refine ⟨lkHeapLe_of_incAtN H x 1,
    fun p o' hp' => let ⟨o0, h0, _⟩ := hsub p o' hp'; hwf p o0 h0,
    fun p o' hp' c hc => ?_,
    fun p e he => hmd p e (liveExprIn_mono hleBack he),
    fun p o' a s d ls c hp' hpay =>
      let ⟨o0, h0, h1, _⟩ := hsub p o' hp'; hmpz p o0 a s d ls c h0 (h1 ▸ hpay),
    fun p o' a s d ls c hp' hpay =>
      let ⟨o0, h0, h1, _⟩ := hsub p o' hp'; hmpzLe p o0 a s d ls c h0 (h1 ▸ hpay),
    fun p o' hp' objs sc hpay => let ⟨o0, h0, h1, _, _, h4, h5⟩ := hsub p o' hp'
      h4 ▸ h5 ▸ hcs p o0 h0 objs sc (h1 ▸ hpay)⟩
  obtain ⟨o0, h0, h1, _⟩ := hsub p o' hp'
  have hc0 : c ∈ o0.pay.children := h1 ▸ hc
  rcases hnd p o0 h0 c hc0 with h0c | hsc | ⟨oc, hoc⟩
  · exact Or.inl h0c
  · exact Or.inr (Or.inl hsc)
  · obtain ⟨oc', hoc', _⟩ := lkHeapLe_of_incAtN H x 1 c oc trivial hoc
    exact Or.inr (Or.inr ⟨oc', hoc'⟩)

private theorem lkHeapMpzBoundWfOnReach_of_incAtN_pair {H_sub H : LkHeapMap}
    {roots : BitVec 64 → Prop} {x y : BitVec 64}
    (hSub : LkHeapStrictSub H_sub H roots) (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (hpayWf : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap)
    (hLe : LkHeapMpzBoundLe H) (hx : LkLiveObjAtH H_sub x) (hy : LkLiveObjAtH H_sub y) :
    LkHeapMpzBoundWfOnReach ((H.incAtN x 1).incAtN y 1) (fun q => roots q ∨ q = x ∨ q = y) := by
  have hB1 := lkHeapMpzBoundWfOnReach_of_incAtN hSub hwf hpayWf hLe hx
  have hle1 : H ⊆_heap H.incAtN x 1 := lkHeapLe_of_incAtN H x 1
  have hsub1 : ∀ p o', H.incAtN x 1 p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
      o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
      o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap := fun p o' hp' => by
    unfold LkHeapMap.incAtN at hp'
    cases hx0 : H x with
    | none => rw [hx0] at hp'; exact ⟨o', hp', rfl, rfl, rfl, rfl, rfl⟩
    | some ox =>
      rw [hx0] at hp'; by_cases hpx : p = x
      · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp'; subst hp'
        exact ⟨ox, hx0, rfl, by simp only [lkIncRcN]; (repeat any_goals split) <;> rfl,
          by simp only [lkIncRcN]; (repeat any_goals split) <;> rfl,
          by simp only [lkIncRcN]; (repeat any_goals split) <;> rfl, rfl⟩
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp'
        exact ⟨o', hp', rfl, rfl, rfl, rfl, rfl⟩
  have hwf1 : LkHeapWf (H.incAtN x 1) := fun p o' hp' =>
    let ⟨o0, h0, _⟩ := hsub1 p o' hp'; hwf p o0 h0
  have hpayWf1 : ∀ p o', H.incAtN x 1 p = some o' → o'.pay.Wf o'.hdr o'.cap := by
    intro p o' hp'
    obtain ⟨o0, h0, hpay, ht, hot, hcs, hcap⟩ := hsub1 p o' hp'
    have h0w := hpayWf p o0 h0
    rw [hpay, hcap]
    cases hpo : o0.pay <;> simp only [hpo, LkObjPayload.Wf] at h0w ⊢
    · exact ⟨ht.symm ▸ h0w.1, hot.symm ▸ h0w.2.1, h0w.2.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, hot.symm ▸ h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
  let H1_sub := lkHeapUnionReach H_sub (H.incAtN x 1) (fun q => roots q ∨ q = x)
  have hSub1 : LkHeapStrictSub H1_sub (H.incAtN x 1) (fun q => roots q ∨ q = x) :=
    lkHeapUnionReach_strictSub hSub hnd hwf1 hle1 hB1
  have hy1 : LkLiveObjAtH H1_sub y := by
    rcases hy with rfl | hsc | ⟨oy, hoy⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · obtain ⟨oy1, hoy1, _⟩ := hle1 y oy trivial (hSub.1 y oy hoy)
      exact Or.inr (Or.inr ⟨oy1, by
        unfold H1_sub lkHeapUnionReach; rw [ite_eq_left (Or.inl (by simp [hoy]))]; exact hoy1⟩)
  have hB2 := lkHeapMpzBoundWfOnReach_of_incAtN hSub1 hwf1 hpayWf1 hB1.1 hy1
  exact ⟨hB2.1, fun p o a s d ls c hr hp hpay => hB2.2 p o a s d ls c
    (heapReach_mono_root (fun q hq => by
      rcases hq with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h) p hr) hp hpay⟩

private theorem lkHeapMpzBoundWfOnReach_mono_roots {H : LkHeapMap} {r1 r2 : BitVec 64 → Prop}
    (hB : LkHeapMpzBoundWfOnReach H r1) (himp : ∀ q, r2 q → r1 q) :
    LkHeapMpzBoundWfOnReach H r2 :=
  ⟨hB.1, fun p o a s d ls c hr hp hpay =>
    hB.2 p o a s d ls c (heapReach_mono_root himp p hr) hp hpay⟩

/-! ## 2. Exact-RC Cache Externs on `SfTcMemSafeInvAtMemReach` -/

public section

/-- Exact-RC `lk_expr_map_find` on `SfTcMemSafeInvAtMemReach` (`lkExprMapFindRcLeSpec`). -/
theorem msReach_mapFind_spec {cfg : SfTcMemSafeCfg} {rawBase extInv H R A F d k}
    {slot : SfCacheSlot} {e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ hit m', SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m' →
      (hit ≠ 0#64 → hit ≠ 2#64 → ∃ rE, LiveExprIn H hit rE) → Q (hit, ()) m') :
    lkExprMapFindRcLeSpec (cfg.rt, cfg.pool, slot.addr cfg.st, e, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  obtain ⟨hmsW, _, hmsS, _⟩ := ms_getMap_wf slot hcsWf; let ms := sfGetMap cs slot
  let TcTail : Mem 64 → Prop :=
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ sfRestMapMem cs slot cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  have hmFocus : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
      (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_map_focus slot (by fperm hmem : (cs.mem cfg.st ⋆ _) m)
    dsimp only [TcTail, ms]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H_real [] LkHeapMap.empty 0 (allocMapUnion A_base A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfMapState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv cfg.rt w0.regs w0.live ⋆
     (lkRtMetaMem cfg.rt w0.rm ⋆ lkHeapObjsMem H_real w0.addrs ⋆
      lkExprMapHdrMem (slot.addr cfg.st) ms.entries ms.cap ms.len ⋆
      lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ Ftail)) m)
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  have hwf0 : LkMapHeapRcWfLe cfg.M w0.live (lkExprSubHeap H) H_real w0.addrs :=
    ⟨w0.nd, w0.domH, fun p o hp => hSub.1 p o (lkExprSubHeap_sub p o hp),
     lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd, fun p o hp =>
      let hw := w0.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsSz p o hp,
       hw.2.2.2.2.2.2⟩⟩
  have hEntInH : ∀ ent ∈ ms.es, ent.state ≠ 0#32 →
      ∃ kE vE, LiveExprIn H ent.key kE ∧ LiveExprIn H ent.val vE := fun ent hmE hsE => by
    obtain ⟨kE, vE, hk, hv⟩ := hmsS ent hmE hsE
    obtain ⟨hkPos, hvPos⟩ := sfMapSlotRc_pos_of_mem hmE hsE
    have hkR : HeapReach H_real (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)) ent.key :=
      TwoZoneReach.root (by
        have h1 := hkPos (liveExprIn_ne_zero hk)
        have h2 := sfTcCachesMapRc_ge_slot cs slot ent.key
        unfold rcSupp msLocRc; dsimp only [ms] at h1 ⊢; omega)
    have hvR : HeapReach H_real (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)) ent.val :=
      TwoZoneReach.root (by
        have h1 := hvPos (liveExprIn_ne_zero hv)
        have h2 := sfTcCachesMapRc_ge_slot cs slot ent.val
        unfold rcSupp msLocRc; dsimp only [ms] at h1 ⊢; omega)
    exact ⟨kE, vE, liveExprIn_of_strictSub hSub hkR hk, liveExprIn_of_strictSub hSub hvR hv⟩
  let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ ke, LiveExprIn (lkExprSubHeap H) p ke then Classical.choose h else .bvar 0
  refine ⟨cfg.M, lkExprSubHeap H, H_real, keyOf, eE, w0.regs, w0.live, w0.rm, w0.addrs,
    ms.entries, ms.cap, ms.len, ms.es, ms.allocCap, Ftail, mR, hwf0,
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR, lkExprSubHeap_liveExpr he,
    fun _ hne => ⟨(hmsW.2.2.2 hne).1, (hmsW.2.2.2 hne).2.1, fun ent hmE hsE _ => by
      obtain ⟨kE, _, hk, _⟩ := hEntInH ent hmE hsE
      have hex : ∃ ke, LiveExprIn (lkExprSubHeap H) ent.key ke := ⟨kE, lkExprSubHeap_liveExpr hk⟩
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex⟩,
    fun ret regs' m' _ hm' hret => ?_⟩
  have hmInv' : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m' := by
    have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
    let w' : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0 (allocMapUnion A_base A) 0 :=
      { w0 with regs := regs' }
    have hcore' := lkZoneCore_pack w'
      (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfMapState.mem; fperm h1)
    have hmExt' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
        (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m' :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
    have h3 := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hmExt'; fperm hmExt')
    have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
    rw [hsetEq] at h3
    exact ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
      hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
      hlp, hng, hngIdx, by fperm h3⟩
  refine hQ ret m' hmInv' fun h0 h2 => ?_
  rcases hret with rfl | rfl | ⟨ent, hmE, hsE, _, _, rfl⟩
  · exact absurd rfl h0
  · exact absurd rfl h2
  · obtain ⟨_, vE, _, hv⟩ := hEntInH ent hmE hsE; exact ⟨vE, hv⟩

/-- Exact-RC `lk_expr_map_insert` on `SfTcMemSafeInvAtMemReachEx`
(`lkExprMapInsertRcLeSpec lkDecExtCoreSpec`). -/
theorem msReach_mapInsert_spec {cfg : SfTcMemSafeCfg} {rawBase extInv H R A F d k}
    {slot : SfCacheSlot} {kE kEE vVal vEE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hkLive : LiveExprIn H kE kEE) (hvLive : LiveExprIn H vVal vEE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' R A F d k m' → Q (r, ()) m') :
    lkExprMapInsertRcLeSpec lkDecExtCoreSpec
      (cfg.rt, cfg.pool, slot.addr cfg.st, kE, vVal, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let extOf (b : AllocMap) : AllocMap :=
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b)) A
  have hkLiveR : LiveExprIn H_real kE kEE := liveExprIn_mono (lkHeapStrictSub_le hSub) hkLive
  have hvLiveR : LiveExprIn H_real vVal vEE := liveExprIn_mono (lkHeapStrictSub_le hSub) hvLive
  obtain ⟨hmsW, hmsZ, hmsS, _⟩ := ms_getMap_wf slot hcsWf; let ms := sfGetMap cs slot
  let Ftc : Mem 64 → Prop := msTcFixedMem cfg dyn ngPfx ngIdx ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  let TcTail : Mem 64 → Prop := sfRestMapMem cs slot cfg.st ⋆ Ftc
  have hcsMem : (cs.mem cfg.st ⋆
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆ Ftc)) m := by
    dsimp only [Ftc, extOf]; fperm hmem
  have hmFocus : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆
      (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_map_focus slot hcsMem; dsimp only [TcTail, ms]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H_real [] LkHeapMap.empty 0 (extOf cs.bufLive) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)) m)
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  have hAfter : ∀ (msA : SfMapState) (mA : Mem 64)
      (wA : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0
        (extOf (sfSetMap cs slot msA).bufLive) 0),
      (∀ p, rawBase p = none ∨ (sfSetMap cs slot msA).bufLive p = none) →
      (∀ p, A_ext p = none ∨ (sfSetMap cs slot msA).bufLive p = none) →
      (∀ p, allocMapUnion rawBase (allocMapUnion A_ext (sfSetMap cs slot msA).bufLive) p = none ∨
        A p = none) →
      sfTcCachesMapRc (sfSetMap cs slot msA) = sfTcCachesMapRc cs →
      SfMemSafeCachesWf H_real R_pin (sfSetMap cs slot msA) →
      msA.entries ≠ 0#64 → msA.cap ≠ 0#64 → msA.len.toNat < msA.cap.toNat →
      (MultiHeapInv cfg.rt wA.regs wA.live ⋆ lkHeapObjsMem H_real wA.addrs ⋆
       lkRtMetaMem cfg.rt wA.rm ⋆ lkDelStackMem wA.rm [] wA.dsRest wA.dsCapBytes ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
       msA.mem (slot.addr cfg.st) ⋆ TcTail) mA →
      lkExprMapInsertAfterRcLeSpec lkDecExtCoreSpec cfg.rt cfg.pool (slot.addr cfg.st)
        kE vVal mA Q := by
    intro msA mA wA hdisjRCA hdisjECA hdisjBAA hrcEqA hcsA hneA hcapA hlenLt hmA
    let csA := sfSetMap cs slot msA
    obtain ⟨hmsAW, hmsAZ, hmsAS, hmsASl⟩ := ms_getMap_wf slot hcsA
    have hmsEq : sfGetMap csA slot = msA := by cases slot <;> rfl
    rw [hmsEq] at hmsAW hmsAZ hmsAS hmsASl
    have hcsSetId : ∀ msB, sfSetMap csA slot msB = sfSetMap cs slot msB := fun _ => by
      cases slot <;> rfl
    let FtailA : Mem 64 → Prop :=
      lkDelStackMem wA.rm [] wA.dsRest wA.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ TcTail
    obtain ⟨mMH, mR, huA, hdA, hmMH, hmR⟩ := sep_iff.mp (by
      unfold SfMapState.mem at hmA; dsimp only [FtailA]; fperm hmA :
      (MultiHeapInv cfg.rt wA.regs wA.live ⋆
       (lkRtMetaMem cfg.rt wA.rm ⋆ lkHeapObjsMem H_real wA.addrs ⋆
        lkExprMapHdrMem (slot.addr cfg.st) msA.entries msA.cap msA.len ⋆
        lkExprMapBufFoot msA.entries msA.cap msA.es msA.allocCap ⋆ FtailA)) mA)
    have hwfA : LkMapHeapRcWfLe cfg.M wA.live (lkExprSubHeap H) H_real wA.addrs :=
      ⟨wA.nd, wA.domH, fun p o hp => hSub.1 p o (lkExprSubHeap_sub p o hp),
       lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd, fun p o hp =>
        let hw := wA.objWf p o (Or.inl hp)
        ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsSz p o hp,
         hw.2.2.2.2.2.2⟩⟩
    have hLocEq : (fun p => (msLocRc dyn csA R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) =
        fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
      funext p; simp only [msLocRc, csA, hrcEqA]
    have hSubA : LkHeapStrictSub H H_real
        (rcSupp (fun q => (msLocRc dyn csA R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)) := by
      rw [hLocEq]; exact hSub
    let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
      if h : ∃ ke, LiveExprIn (lkExprSubHeap H) p ke then Classical.choose h else .bvar 0
    have hSlotKeys : ∀ e ∈ msA.es, e.state ≠ 0#32 → e.keyHash = lkDataHash kEE.data →
        LiveExprIn (lkExprSubHeap H) e.key (keyOf e.key) := fun e he hs _ => by
      obtain ⟨ke, _, hkeR, _⟩ := hmsAS e he hs
      obtain ⟨hkPos, _⟩ := sfMapSlotRc_pos_of_mem he hs
      have hkR : HeapReach H_real (rcSupp (fun q => (msLocRc dyn csA R_pin ngPfx q + R_ext q) +
          rcFull cfg.R_env R q)) e.key :=
        TwoZoneReach.root (by
          have h1 := hkPos (liveExprIn_ne_zero hkeR)
          have h2 := sfTcCachesMapRc_ge_slot csA slot e.key
          rw [hmsEq] at h2; unfold rcSupp msLocRc; dsimp only; omega)
      have hkeH : LiveExprIn H e.key ke := liveExprIn_of_strictSub hSubA hkR hkeR
      have hex : ∃ ke, LiveExprIn (lkExprSubHeap H) e.key ke := ⟨ke, lkExprSubHeap_liveExpr hkeH⟩
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    have mkExt : ∀ (regs' : List RegionEntry) (m' : Mem 64),
        (MultiHeapInv cfg.rt regs' wA.live ⋆ Eq mR) m' →
        (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf csA.bufLive) ⋆
         (msA.mem (slot.addr cfg.st) ⋆ TcTail)) m' := fun regs' m' hm' => by
      have h2 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
      let wA' : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0 (extOf csA.bufLive) 0 :=
        { wA with regs := regs' }
      have hcore := lkZoneCore_pack wA'
        (F := LkPersistMem LkPersistMap.empty ⋆ msA.mem (slot.addr cfg.st) ⋆ TcTail)
        (by dsimp only [LkZoneCoreData.mem, wA', FtailA] at h2 ⊢; unfold SfMapState.mem; fperm h2)
      exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩
    have hStA : LkAlgHeapInvLe cfg.M H_real
        (fun p => (msLocRc dyn csA R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) := by
      rw [hLocEq]; exact ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
    have hLiveA : ∀ p, rcSupp (fun q => (msLocRc dyn csA R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q) p → LkLiveObjAtH H_real p := hStA.2.2.2.2.2.2.2
    refine ⟨cfg.M, lkExprSubHeap H, H_real, keyOf, kEE, wA.regs, wA.live, wA.rm, wA.addrs,
      msA.entries, msA.cap, msA.len, msA.es, msA.allocCap, FtailA, mR, hwfA, hcapA, hneA,
      (hmsAW.2.2.2 hneA).1, (hmsAW.2.2.2 hneA).2.1, sep_iff.mpr ⟨mMH, mR, huA, hdA, hmMH, rfl⟩,
      hmR, lkExprSubHeap_liveExpr hkLive, hSlotKeys,
      fun regs' m' _ hm' => by
        have hExt' := mkExt regs' m' hm'
        have hmCs := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hExt'; fperm hExt')
        exact hQ 2#32 H m' (msStep_refl _ _ _)
          ⟨mF, mExt, mEnv, H_real, dyn, csA, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
           hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSubA, hdisjRE, hdisjRCA, hdisjECA, hdisjBAA,
           hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, by simpa [msLocRc] using hStA.2.2.2.2.2.2.1,
           by simpa [msLocRc] using hLiveA, hcsA, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
           hngIdx, by dsimp only [Ftc, csA, extOf] at hmCs ⊢; fperm hmCs⟩,
      fun dst hdst regs' m2 hst0 _ hm2 => ?_,
      fun dst hdst regs' m2 hstNe hkh _ _ hm2 => ?_⟩
    · have hm2Ext := mkExt regs' m2 hm2
      refine lkAlgLe_inc hStA (liveExprIn_liveObjAtH hkLiveR) hm2Ext fun m3 hle1 hSt1 hm3 => ?_
      refine ⟨LkTwoZoneExtInv cfg.rt (H_real.incAtN kE 1) LkPersistMap.empty
          (extOf csA.bufLive) ⋆ TcTail,
        by unfold SfMapState.mem at hm3; fperm hm3,
        lkAlgLe_inc hSt1 (liveExprIn_liveObjAtH (liveExprIn_mono hle1 hvLiveR)) hm3
          fun m4 hle12 hSt2 hm4 => ?_⟩
      let H2 := (H_real.incAtN kE 1).incAtN vVal 1; have hle2 := hle1.trans hle12
      refine ⟨LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (extOf csA.bufLive) ⋆ TcTail,
        by unfold SfMapState.mem at hm4; fperm hm4, fun m5 hm5 => ?_⟩
      let msNew : SfMapState :=
        { msA with len := msA.len + 1#64,
                   es := msA.es.set dst ⟨kE, vVal, lkDataHash kEE.data, 1#32⟩ }
      let csNew := sfSetMap cs slot msNew
      have hlen1 : (msA.len + 1#64).toNat = msA.len.toNat + 1 := by
        have hlt := (hmsAW.2.2.2 hneA).2.1
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hWNew : msNew.Wf := by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmsAW.2.2.2 hneA
        refine ⟨by dsimp only [msNew]; omega, hmsAW.2.1, fun h0 => absurd h0 hneA, fun _ =>
          ⟨by simp [msNew, h1], h2, by
            dsimp only [msNew]; rw [hlen1]
            exact Nat.le_trans (mapCountUsed_set_empty msA.es dst hdst _ hst0)
              (Nat.succ_le_succ h3), h4, h5, h6⟩⟩
      have hZNew : SfMapState01 msNew.es := fun e he => by
        rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
        by_cases hjd : j = dst
        · subst hjd; simp [msNew]
        · simp only [msNew, List.getElem_set_ne (Ne.symm hjd)]
          exact hmsAZ (msA.es[j]'(by simp [msNew] at hj; omega)) (List.getElem_mem _)
      have hSNew0 : SfMapSemOk (SfMemSafePairOk H_real) msNew.es := by
        intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
        by_cases hjd : j = dst
        · subst hjd; simp only [msNew, List.getElem_set_self]; exact ⟨kEE, vEE, hkLiveR, hvLiveR⟩
        · simp only [msNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
          exact hmsAS (msA.es[j]'(by simp [msNew] at hj; omega)) (List.getElem_mem _) hst
      have hcsNew0 : SfMemSafeCachesWf H_real R_pin csNew := by
        dsimp only [csNew]; rw [← hcsSetId msNew]
        exact ms_wf_setMap slot msNew hcsA hWNew hZNew hSNew0 hmsASl
      have hblNew : csNew.bufLive = csA.bufLive := by
        dsimp only [csNew]; rw [← hcsSetId msNew]
        exact sfTcCaches_bufLive_same_map (by rw [hmsEq]) (by rw [hmsEq])
      have hrcNewEq : sfTcCachesMapRc csNew = rcAdd1 (rcAdd1 (sfTcCachesMapRc csA) kE) vVal := by
        have hlenIgn : sfTcCachesMapRc csNew = sfTcCachesMapRc (sfSetMap csA slot
            { msA with es := msA.es.set dst ⟨kE, vVal, lkDataHash kEE.data, 1#32⟩ }) := by
          cases slot <;> rfl
        rw [hlenIgn]
        exact sfTcCaches_mapRc_update_empty csA slot hdst hst0 kE vVal _ (fun _ => by rw [hmsEq])
      have hSt2Eq : rcAdd1 (rcAdd1 (fun p => (msLocRc dyn csA R_pin ngPfx p + R_ext p) +
            rcFull cfg.R_env R p) kE) vVal =
          fun p => (msLocRc dyn csNew R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
        funext p; simp only [msLocRc]; rw [hrcNewEq]; simp only [rcAdd1]; omega
      have hB2Raw := lkHeapMpzBoundWfOnReach_of_incAtN_pair hSubA hwf hnd hpayWf hmpzLe
        (liveExprIn_liveObjAtH hkLive) (liveExprIn_liveObjAtH hvLive)
      have hB2 : LkHeapMpzBoundWfOnReach H2
          (rcSupp (fun q => (msLocRc dyn csNew R_pin ngPfx q + R_ext q) +
            rcFull cfg.R_env R q)) :=
        lkHeapMpzBoundWfOnReach_mono_roots hB2Raw fun q hq => by
          rw [← hSt2Eq] at hq
          by_cases hqv : q = vVal
          · exact Or.inr (Or.inr hqv)
          · by_cases hqk : q = kE
            · exact Or.inr (Or.inl hqk)
            · left; unfold rcSupp rcAdd1 at hq; simp only [hqv, hqk, ↓reduceIte] at hq; exact hq
      let H2_sub := lkHeapReachPart H2
        (rcSupp (fun q => (msLocRc dyn csNew R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q))
      have hSub2 := lkHeapReachPart_strictSub hB2
      have hst2 : MsStep cfg.R_env R H H2_sub :=
        lkHeapStrictSub_msStep hSubA hle2.to_on fun q hq => by
          rw [← hSt2Eq]; unfold rcSupp at hq ⊢; unfold rcAdd1; dsimp only; split <;> split <;> omega
      have hm5Cs : (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (extOf csNew.bufLive) ⋆
          (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ csNew.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF))
          m5 := by
        rw [hblNew]
        have h1 := sfTcCaches_map_unfocus slot (by
          unfold SfMapState.mem; dsimp only [msNew]; dsimp only [TcTail] at hm5; fperm hm5 :
          (msNew.mem (slot.addr cfg.st) ⋆ sfRestMapMem cs slot cfg.st ⋆
            (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (extOf csA.bufLive) ⋆ Ftc)) m5)
        dsimp only [csNew, Ftc, extOf] at h1 ⊢; fperm h1
      have hLiveNew0 : ∀ p, rcSupp (fun q => (msLocRc dyn csNew R_pin ngPfx q + R_ext q) +
          rcFull cfg.R_env R q) p → LkLiveObjAtH H_real p := fun p hp => by
        rw [← hSt2Eq] at hp; by_cases hpv : p = vVal
        · subst hpv; exact liveExprIn_liveObjAtH hvLiveR
        · by_cases hpk : p = kE
          · subst hpk; exact liveExprIn_liveObjAtH hkLiveR
          · exact hLiveA p (by simp only [rcSupp, rcAdd1, hpv, hpk, ↓reduceIte] at hp ⊢; omega)
      exact hQ 1#32 H2_sub m5 hst2
        (msReachEx_repack_le extMono (cs := csNew) hmF hAF hFr hmExt hmEnv hRaw hdisjRE
          (hblNew.symm ▸ hdisjRCA) (hblNew.symm ▸ hdisjECA) (hblNew.symm ▸ hdisjBAA)
          hnd hLiveNew0 hcsNew0 hfl herr0 hlen hch hlp hng hngIdx hle2.to_on
          (hSt2Eq ▸ hSt2) hSub2 hm5Cs)
    · have hm2Ext := mkExt regs' m2 hm2
      refine lkAlgLe_inc hStA (liveExprIn_liveObjAtH hvLiveR) hm2Ext fun m3 hle1 hSt1 hm3 => ?_
      let H1 := H_real.incAtN vVal 1
      refine ⟨LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty (extOf csA.bufLive) ⋆ TcTail,
        by unfold SfMapState.mem at hm3; fperm hm3, fun m4 hm4 => ?_⟩
      let ent := msA.es[dst]'hdst
      let msUpd : SfMapState := { msA with es := msA.es.set dst { ent with val := vVal } }
      let csUpd := sfSetMap cs slot msUpd
      have hWUpd : msUpd.Wf := by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmsAW.2.2.2 hneA
        refine ⟨hmsAW.1, hmsAW.2.1, fun h0 => absurd h0 hneA, fun _ =>
          ⟨by simp [msUpd, h1], h2, by
            dsimp only [msUpd, ent]; rw [mapCountUsed_set_used]; exact h3, h4, h5, h6⟩⟩
      have hZUpd : SfMapState01 msUpd.es := fun e he => by
        rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
        by_cases hjd : j = dst
        · subst hjd; simp only [msUpd, List.getElem_set_self]
          exact hmsAZ ent (List.getElem_mem hdst)
        · simp only [msUpd, List.getElem_set_ne (Ne.symm hjd)]
          exact hmsAZ (msA.es[j]'(by simp [msUpd] at hj; omega)) (List.getElem_mem _)
      have hEntKeyLiveR : LiveExprIn H_real ent.key (keyOf ent.key) :=
        liveExprIn_mono (lkHeapStrictSub_le hSub)
          (lkExprSubHeap_liveExpr_rev (hSlotKeys ent (List.getElem_mem hdst) hstNe hkh))
      have hSUpd0 : SfMapSemOk (SfMemSafePairOk H_real) msUpd.es := by
        intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
        by_cases hjd : j = dst
        · subst hjd; simp only [msUpd, List.getElem_set_self]
          exact ⟨keyOf ent.key, vEE, hEntKeyLiveR, hvLiveR⟩
        · simp only [msUpd, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
          exact hmsAS (msA.es[j]'(by simp [msUpd] at hj; omega)) (List.getElem_mem _) hst
      have hcsUpd0 : SfMemSafeCachesWf H_real R_pin csUpd := by
        dsimp only [csUpd]; rw [← hcsSetId msUpd]
        exact ms_wf_setMap slot msUpd hcsA hWUpd hZUpd hSUpd0 hmsASl
      have hblUpd : csUpd.bufLive = csA.bufLive := by
        dsimp only [csUpd]; rw [← hcsSetId msUpd]
        exact sfTcCaches_bufLive_same_map (by rw [hmsEq]) (by rw [hmsEq])
      have hrcUpdEq : rcAdd1 (sfTcCachesMapRc csA) vVal =
          rcAdd1 (sfTcCachesMapRc csUpd) ent.val := by
        have heq1 : sfTcCachesMapRc csUpd = sfTcCachesMapRc (sfSetMap csA slot msUpd) := by
          dsimp only [csUpd]; rw [← hcsSetId msUpd]
        rw [heq1]
        exact (sfTcCaches_mapRc_update_overwrite csA slot hdst hstNe vVal
          (fun _ => by rw [hmsEq])).symm
      have hSt1Eq : rcAdd1 (fun p => (msLocRc dyn csA R_pin ngPfx p + R_ext p) +
            rcFull cfg.R_env R p) vVal =
          fun p => (msLocRc dyn csUpd R_pin ngPfx p + R_ext p) +
            rcFull cfg.R_env (rcAdd1 R ent.val) p := by
        funext p; have h1p := congrFun hrcUpdEq p
        by_cases hpv : p = vVal <;> by_cases hpe : p = ent.val <;>
          simp only [msLocRc, rcFull, rcAdd1, hpv, hpe, ↓reduceIte] at h1p ⊢ <;> omega
      have hB1Raw := lkHeapMpzBoundWfOnReach_of_incAtN hSubA hwf hpayWf hmpzLe
        (liveExprIn_liveObjAtH hvLive)
      have hB1 : LkHeapMpzBoundWfOnReach H1
          (rcSupp (fun q => (msLocRc dyn csUpd R_pin ngPfx q + R_ext q) +
            rcFull cfg.R_env (rcAdd1 R ent.val) q)) :=
        lkHeapMpzBoundWfOnReach_mono_roots hB1Raw fun q hq => by
          rw [← hSt1Eq] at hq
          by_cases hqv : q = vVal
          · exact Or.inr hqv
          · left; unfold rcSupp rcAdd1 at hq; simp only [hqv, ↓reduceIte] at hq; exact hq
      let H1_sub := lkHeapReachPart H1
        (rcSupp (fun q => (msLocRc dyn csUpd R_pin ngPfx q + R_ext q) +
          rcFull cfg.R_env (rcAdd1 R ent.val) q))
      have hSub1 := lkHeapReachPart_strictSub hB1
      have hst1 : MsStep cfg.R_env R H H1_sub :=
        lkHeapStrictSub_msStep hSubA hle1.to_on fun q hq => by
          rw [← hSt1Eq]; unfold rcSupp at hq ⊢; unfold rcAdd1; dsimp only; split <;> omega
      have hm4Cs : (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty (extOf csUpd.bufLive) ⋆
          (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ csUpd.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF))
          m4 := by
        rw [hblUpd]
        have h1 := sfTcCaches_map_unfocus slot (by
          unfold SfMapState.mem; dsimp only [msUpd, ent]; dsimp only [TcTail] at hm4; fperm hm4 :
          (msUpd.mem (slot.addr cfg.st) ⋆ sfRestMapMem cs slot cfg.st ⋆
            (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty (extOf csA.bufLive) ⋆ Ftc)) m4)
        dsimp only [csUpd, Ftc, extOf] at h1 ⊢; fperm h1
      have hLiveUpd0 : ∀ p, rcSupp (fun q => (msLocRc dyn csUpd R_pin ngPfx q + R_ext q) +
          rcFull cfg.R_env (rcAdd1 R ent.val) q) p → LkLiveObjAtH H_real p := fun p hp => by
        rw [← hSt1Eq] at hp; by_cases hpv : p = vVal
        · subst hpv; exact liveExprIn_liveObjAtH hvLiveR
        · exact hLiveA p (by simp only [rcSupp, rcAdd1, hpv, ↓reduceIte] at hp ⊢; omega)
      have hInv4 : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H1_sub (rcAdd1 R ent.val)
          A F d k m4 :=
        msReachEx_repack_le (extInv := extInv) (fun hle h => extMono hle h) (cs := csUpd)
          (R := rcAdd1 R ent.val) (R' := rcAdd1 R ent.val) hmF hAF hFr hmExt hmEnv hRaw hdisjRE
        (hblUpd.symm ▸ hdisjRCA) (hblUpd.symm ▸ hdisjECA) (hblUpd.symm ▸ hdisjBAA)
        hnd hLiveUpd0 hcsUpd0 hfl herr0 hlen hch hlp hng hngIdx
        hle1.to_on (hSt1Eq ▸ hSt1) hSub1 hm4Cs
      refine msReach_lk_dec_spec hInv4 (fun hle h => extMono hle h) (fun h => extFramed h)
        fun _ H2 m5 hst2 hInv5 =>
        hQ 0#32 H2 m5 (fun p o hr hp => by
          obtain ⟨o1, ho1, h1p, h1t, h1o, h1c⟩ := hst1 p o hr hp
          have hr1 := heapReach_mono_leOn_sub (heapClosed_reach H _) hst1
            (fun _ h => TwoZoneReach.root h) p hr
          obtain ⟨o2, ho2, h2p, h2t, h2o, h2c⟩ := hst2 p o1 hr1 ho1
          exact ⟨o2, ho2, h2p.trans h1p, h2t.trans h1t, h2o.trans h1o, h2c.trans h1c⟩) hInv5
  let RReh : Mem 64 → Prop :=
    lkHeapObjsMem H_real w0.addrs ⋆ lkRtMetaMem cfg.rt w0.rm ⋆
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ TcTail
  have hmUnp0 : (MultiHeapInv cfg.rt w0.regs w0.live ⋆ lkHeapObjsMem H_real w0.addrs ⋆
      lkRtMetaMem cfg.rt w0.rm ⋆ lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
      ms.mem (slot.addr cfg.st) ⋆ TcTail) m := by
    dsimp only [LkZoneCoreData.mem] at hmW0; fperm hmW0
  have hOldDisj : ms.entries ≠ 0#64 →
      ms.entries ∉ w0.addrs ∧ (0 < w0.rm.delCap → ms.entries ≠ w0.rm.delStack) ∧
      (∀ q o lc, H_real q = some o → o.pay.mpzBuf? = some (ms.entries, lc) → False) ∧
      extOf cs.bufLive ms.entries = some ms.allocCap := fun hne => by
    have hbl := ms_bufLive_get_map slot hcsWf hcsMem hne
    have hrb0 : rawBase ms.entries = none := by
      rcases hdisjRC ms.entries with h1 | h1; exact h1; rw [hbl] at h1; cases h1
    have hae0 : A_ext ms.entries = none := by
      rcases hdisjEC ms.entries with h1 | h1; exact h1; rw [hbl] at h1; cases h1
    have hblU : extOf cs.bufLive ms.entries = some ms.allocCap := by
      dsimp only [extOf]; unfold allocMapUnion; rw [hrb0, hae0, hbl]
    have hreg : (region ms.entries ms.allocCap ⋆ w0.mem ⋆
        (lkExprMapHdrMem (slot.addr cfg.st) ms.entries ms.cap ms.len ⋆
         LkPersistMem LkPersistMap.empty ⋆ TcTail)) m := by
      have h0 := sep_mono (P' := region ms.entries ms.allocCap)
        (fun _ hx => mapBufFoot_to_region hmsW hne hx)
        (by unfold SfMapState.mem at hmW0; fperm hmW0 :
          (lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆
            (w0.mem ⋆ lkExprMapHdrMem (slot.addr cfg.st) ms.entries ms.cap ms.len ⋆
             LkPersistMem LkPersistMap.empty ⋆ TcTail)) m)
      fperm h0
    obtain ⟨h1, _, h2, h3⟩ := lkZoneCore_disjoint_of_region w0 (hmsW.2.2.2 hne).2.2.2.2.2 hreg
    exact ⟨h1, h2, fun q o lc hq hm => h3 q o lc (Or.inl hq) hm, hblU⟩
  have doRehash : ∀ (newCap : BitVec 64),
      lkCps lkExprMapRehashRcSpec (cfg.rt, slot.addr cfg.st, newCap, ())
        (fun (ok, ()) m1 =>
          if ok = 0#64 then Q (2#32, ()) m1
          else lkExprMapInsertAfterRcLeSpec lkDecExtCoreSpec cfg.rt cfg.pool
            (slot.addr cfg.st) kE vVal m1 Q) m := fun newCap => by
    refine ⟨w0.regs, w0.live, ms.entries, ms.cap, ms.len, ms.es, ms.allocCap, RReh,
      fun hne => let x := hmsW.2.2.2 hne
        ⟨hmsZ, x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w0.extra _ _ (hOldDisj hne).2.2.2⟩,
      by unfold SfMapState.mem at hmUnp0; dsimp only [RReh]; fperm hmUnp0, fun ok m1 hbr => ?_⟩
    rcases hbr with ⟨rfl, _, hm1⟩ |
        ⟨rfl, hnc0, hpow0, hncMax, hlenLt, regs1, ne, newEs, newAllocCap, _, hne0, _, hnone,
         hfit, hle64, hnelen, hcntEq, hstNew, hmemNew, hrcNew, hacNew, hm1⟩
    · simp only [↓reduceIte]
      have hm1Full := lkZoneCore_pack w0
        (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)
        (by dsimp only [LkZoneCoreData.mem, RReh] at hm1 ⊢; unfold SfMapState.mem; fperm hm1)
      have hmExt1 : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆
          (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m1 :=
        sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hm1Full)⟩
      have hmCs1 := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hmExt1; fperm hmExt1)
      have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
      rw [hsetEq] at hmCs1
      exact hQ 2#32 H m1 (msStep_refl _ _ _)
        ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
         hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
         hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
         hch, hlp, hng, hngIdx, by dsimp only [Ftc, extOf] at hmCs1 ⊢; fperm hmCs1⟩
    · simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
      let ms1 : SfMapState := ⟨ne, newCap, ms.len, newEs, newAllocCap⟩
      have hncPos : 0 < newCap.toNat := Nat.pos_of_ne_zero fun h => hnc0 (BitVec.eq_of_toNat_eq h)
      have hW1 : ms1.Wf :=
        ⟨Nat.le_of_lt hlenLt, ⟨fun h => absurd h hne0, fun h => absurd h hnc0⟩,
         fun h => absurd h hne0, fun _ =>
          ⟨hnelen, by dsimp only [ms1]; omega, by
            rw [hcntEq]; by_cases h0 : ms.entries = 0#64
            · rw [ite_eq_left h0]; exact Nat.zero_le _
            · rw [ite_eq_right h0]; exact (hmsW.2.2.2 h0).2.2.1, hfit, hle64,
            by dsimp only [ms1]; omega⟩⟩
      have hS1 : SfMapSemOk (SfMemSafePairOk H_real) newEs := fun e he hs => by
        have hs1 : e.state = 1#32 := (hstNew e he).elim (fun h => absurd h hs) id
        obtain ⟨_, e0, he0, hs0, hk0, hv0, _⟩ := (hmemNew e.key e.val e.keyHash).mp
          ⟨e, he, hs1, rfl, rfl, rfl⟩
        rw [← hk0, ← hv0]; exact hmsS e0 he0 (by rw [hs0]; decide)
      have hNotInU : extOf cs.bufLive ne = none := by
        cases h : extOf cs.bufLive ne with
        | none => rfl | some c => rw [w0.extra ne c h] at hnone; cases hnone
      have hNotInCs : cs.bufLive ne = none := by
        dsimp only [extOf] at hNotInU
        rw [allocMapUnion_none_iff, allocMapUnion_none_iff, allocMapUnion_none_iff] at hNotInU
        exact hNotInU.1.2.2
      have hbl1 := ms_bufLive_swap_map slot ms1 hcsWf hcsMem hne0 hNotInCs
      obtain ⟨hdisjRC1, hdisjEC1, hdisjBA1, hblU1⟩ := ms_allocMapUnion_swap_cs hdisjRC hdisjEC
        hdisjBA hNotInU (fun h => ms_bufLive_get_map slot hcsWf hcsMem h) hbl1
      have hrc1 : sfTcCachesMapRc (sfSetMap cs slot ms1) = sfTcCachesMapRc cs := by
        have hEqEs : ∀ q, sfMapSlotRc newEs q = sfMapSlotRc ms.es q := fun q => by
          rw [hrcNew q]; by_cases h0 : ms.entries = 0#64
          · rw [ite_eq_left h0, hmsW.2.2.1 h0]; rfl
          · rw [ite_eq_right h0]
        funext p; have h1 := sfTcCaches_mapRc_set cs slot ms1 p; have h2 := hEqEs p
        dsimp only [ms1, ms] at h1 h2 ⊢; omega
      let w1Raw := lkZoneCore_swap_ext w0 regs1 ms.entries ne ms.allocCap newAllocCap hnone hOldDisj
        (F' := ms1.mem (slot.addr cfg.st) ⋆ TcTail)
        (by unfold SfMapState.mem; dsimp only [ms1, RReh] at hm1 ⊢; fperm hm1)
      let w1 := lkZoneCore_cast_ext_ms hblU1.symm w1Raw
      obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := lkZoneCore_cast_ext_fields_ms hblU1.symm w1Raw
      refine hAfter ms1 m1 w1 hdisjRC1 hdisjEC1 hdisjBA1 hrc1
        (ms_wf_setMap slot ms1 hcsWf hW1 hstNew hS1 (fun _ => ⟨hpow0, hacNew⟩)) hne0 hnc0 hlenLt ?_
      rw [hR1, hL1, hRm1, hA1, hDs1, hDc1]
      dsimp only [w1Raw, lkZoneCore_swap_ext, RReh] at hm1 ⊢
      unfold SfMapState.mem; dsimp only [ms1]; fperm hm1
  refine ⟨ms.entries, ms.cap, ms.len, _,
    by unfold SfMapState.mem at hmUnp0; fperm hmUnp0, ?_⟩
  by_cases hc0 : ms.cap = 0#64
  · rw [ite_eq_left hc0]; exact doRehash 16#64
  · rw [ite_eq_right hc0]
    by_cases hgr : ms.cap.ult ((ms.len + 1#64) * 2#64) = true
    · rw [ite_eq_left hgr]; exact doRehash (ms.cap <<< (1#64 : BitVec 64))
    · rw [ite_eq_right hgr]
      have hne0 : ms.entries ≠ 0#64 := fun h => hc0 (hmsW.2.1.mp h)
      have hlenLt : ms.len.toNat < ms.cap.toNat := by
        have hle := hmsW.1; have hlt := (hmsW.2.2.2 hne0).2.1
        dsimp only [ms] at hle hlt ⊢
        unfold BitVec.ult at hgr; simp only [decide_eq_true_eq, Nat.not_lt] at hgr
        dsimp only [ms] at hgr
        have ha1 : ((sfGetMap cs slot).len + 1#64).toNat = (sfGetMap cs slot).len.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have h1' : (((sfGetMap cs slot).len + 1#64) * 2#64).toNat =
            ((sfGetMap cs slot).len.toNat + 1) * 2 := by
          rw [BitVec.toNat_mul, ha1, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        omega
      have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
      have hbl0 : extOf cs.bufLive = extOf (sfSetMap cs slot ms).bufLive := by rw [hsetEq]
      let w0' := lkZoneCore_cast_ext_ms hbl0 w0
      obtain ⟨hR0, hL0, hRm0, hA0, hDs0, hDc0⟩ := lkZoneCore_cast_ext_fields_ms hbl0 w0
      refine hAfter ms m w0' (hsetEq.symm ▸ hdisjRC) (hsetEq.symm ▸ hdisjEC)
        (hsetEq.symm ▸ hdisjBA) (by rw [hsetEq]) (hsetEq.symm ▸ hcsWf) hne0 hc0 hlenLt ?_
      rw [hR0, hL0, hRm0, hA0, hDs0, hDc0]; exact hmUnp0

/-- Exact-RC `lk_expr_pset_contains` on `SfTcMemSafeInvAtMemReachEx`
(`lkExprPsetContainsRcLeSpec`). -/
theorem msReach_psetContains_spec {cfg : SfTcMemSafeCfg} {rawBase extInv H R A F d k}
    {slot : SfPsetSlot} {a aE b bE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hQ : ∀ r m', SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m' → Q (r, ()) m') :
    lkExprPsetContainsRcLeSpec (cfg.rt, cfg.pool, slot.addr cfg.st, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  obtain ⟨hpsW, _, hpsS, hpsR, _⟩ := ms_getPset_wf slot hcsWf; let ps := sfGetPset cs slot
  let TcTail : Mem 64 → Prop :=
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ sfRestPsetMem cs slot cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  have hmFocus : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
      (ps.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_pset_focus slot (by fperm hmem : (cs.mem cfg.st ⋆ _) m)
    dsimp only [TcTail, ps]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H_real [] LkHeapMap.empty 0 (allocMapUnion A_base A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ps.mem (slot.addr cfg.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfPsetState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv cfg.rt w0.regs w0.live ⋆
     (lkRtMetaMem cfg.rt w0.rm ⋆ lkHeapObjsMem H_real w0.addrs ⋆
      lkExprPsetHdrMem (slot.addr cfg.st) ps.entries ps.cap ps.len ⋆
      lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ Ftail)) m)
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  have hwf0 : LkMapHeapRcWfLe cfg.M w0.live (lkExprSubHeap H) H_real w0.addrs :=
    ⟨w0.nd, w0.domH, fun p o hp => hSub.1 p o (lkExprSubHeap_sub p o hp),
     lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd, fun p o hp =>
      let hw := w0.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsSz p o hp,
       hw.2.2.2.2.2.2⟩⟩
  let exprOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ e, LiveExprIn (lkExprSubHeap H) p e then Classical.choose h else .bvar 0
  have hPinToTot : ∀ p, HeapReach H_real (rcSupp R_pin) p →
      HeapReach H_real (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)) p := fun p hp =>
    heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; unfold msLocRc; dsimp only; omega)
      p hp
  refine ⟨cfg.M, lkExprSubHeap H, H_real, exprOf, aE, bE, w0.regs, w0.live, w0.rm, w0.addrs,
    ps.entries, ps.cap, ps.len, ps.es, ps.allocCap, Ftail, mR, hwf0,
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR,
    lkExprSubHeap_liveExpr ha, lkExprSubHeap_liveExpr hb,
    fun _ hne => ⟨(hpsW.2.2.2 hne).1, (hpsW.2.2.2 hne).2.1, fun ent hmE hsE _ _ => by
      obtain ⟨ea', eb', ha'R, hb'R⟩ := hpsS ent hmE hsE
      obtain ⟨hra, hrb⟩ := hpsR ent hmE hsE
      have ha' := lkExprSubHeap_liveExpr (liveExprIn_of_strictSub hSub (hPinToTot _ hra) ha'R)
      have hb' := lkExprSubHeap_liveExpr (liveExprIn_of_strictSub hSub (hPinToTot _ hrb) hb'R)
      have h1 : ∃ e, LiveExprIn (lkExprSubHeap H) ent.a e := ⟨ea', ha'⟩
      have h2 : ∃ e, LiveExprIn (lkExprSubHeap H) ent.b e := ⟨eb', hb'⟩
      dsimp only [exprOf]; rw [dite_eq_left h1, dite_eq_left h2]
      exact ⟨Classical.choose_spec h1, Classical.choose_spec h2⟩⟩,
    fun r regs' m' _ hm' _ => ?_⟩
  have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
  let w' : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0 (allocMapUnion A_base A) 0 :=
    { w0 with regs := regs' }
  have hcore' := lkZoneCore_pack w'
    (F := LkPersistMem LkPersistMap.empty ⋆ ps.mem (slot.addr cfg.st) ⋆ TcTail)
    (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfPsetState.mem; fperm h1)
  have hmExt' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
      (ps.mem (slot.addr cfg.st) ⋆ TcTail)) m' :=
    sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
  have h3 := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hmExt'; fperm hmExt')
  have hsetEq : sfSetPset cs slot ps = cs := by cases slot <;> rfl
  rw [hsetEq] at h3
  exact hQ r m' ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, by fperm h3⟩

/-- Exact-RC `lk_expr_pset_insert` on `SfTcMemSafeInvAtMemReachEx`
(`lkExprPsetInsertRcLeSpec`). -/
theorem msReach_psetInsert_spec {cfg : SfTcMemSafeCfg} {rawBase extInv H R A F d k}
    {slot : SfPsetSlot} {a aE b bE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (haLive : LiveExprIn H a aE) (hbLive : LiveExprIn H b bE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' R A F d k m' → Q (r, ()) m') :
    lkExprPsetInsertRcLeSpec (cfg.rt, cfg.pool, slot.addr cfg.st, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let extOf (b : AllocMap) : AllocMap :=
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b)) A
  have haLiveR : LiveExprIn H_real a aE := liveExprIn_mono (lkHeapStrictSub_le hSub) haLive
  have hbLiveR : LiveExprIn H_real b bE := liveExprIn_mono (lkHeapStrictSub_le hSub) hbLive
  obtain ⟨hpsW, hpsZ, hpsS, hpsR, hpsSl⟩ := ms_getPset_wf slot hcsWf; let ps := sfGetPset cs slot
  let Ftc : Mem 64 → Prop := msTcFixedMem cfg dyn ngPfx ngIdx ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  let TcTail : Mem 64 → Prop := sfRestPsetMem cs slot cfg.st ⋆ Ftc
  have hcsMem : (cs.mem cfg.st ⋆
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆ Ftc)) m := by
    dsimp only [Ftc, extOf]; fperm hmem
  have hmFocus : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆
      (ps.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_pset_focus slot hcsMem; dsimp only [TcTail, ps]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H_real [] LkHeapMap.empty 0 (extOf cs.bufLive) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ps.mem (slot.addr cfg.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu0, hd0, hmMH, hmR0⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; dsimp only [Ftail]; fperm hmW0 :
    (MultiHeapInv cfg.rt w0.regs w0.live ⋆
     (ps.mem (slot.addr cfg.st) ⋆
      (lkRtMetaMem cfg.rt w0.rm ⋆ lkHeapObjsMem H_real w0.addrs ⋆ Ftail))) m)
  obtain ⟨mPs, mObj, hu1, hd1', hmPs, hmObj⟩ := sep_iff.mp hmR0
  have hmR : (lkExprPsetHdrMem (slot.addr cfg.st) ps.entries ps.cap ps.len ⋆
      lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ Eq mObj) mR := by
    unfold SfPsetState.mem at hmPs
    have h := sep_iff.mpr ⟨mPs, mObj, hu1, hd1', hmPs, rfl⟩; fperm h
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  have hwf0 : LkMapHeapRcWfLe cfg.M w0.live (lkExprSubHeap H) H_real w0.addrs :=
    ⟨w0.nd, w0.domH, fun p o hp => hSub.1 p o (lkExprSubHeap_sub p o hp),
     lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd, fun p o hp =>
      let hw := w0.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsSz p o hp,
       hw.2.2.2.2.2.2⟩⟩
  have hOldDisj : ps.entries ≠ 0#64 →
      ps.entries ∉ w0.addrs ∧ (0 < w0.rm.delCap → ps.entries ≠ w0.rm.delStack) ∧
      (∀ q o lc, H_real q = some o → o.pay.mpzBuf? = some (ps.entries, lc) → False) ∧
      extOf cs.bufLive ps.entries = some ps.allocCap := fun hne => by
    have hbl := ms_bufLive_get_pset slot hcsWf hcsMem hne
    have hrb0 : rawBase ps.entries = none := by
      rcases hdisjRC ps.entries with h1 | h1; exact h1; rw [hbl] at h1; cases h1
    have hae0 : A_ext ps.entries = none := by
      rcases hdisjEC ps.entries with h1 | h1; exact h1; rw [hbl] at h1; cases h1
    have hblU : extOf cs.bufLive ps.entries = some ps.allocCap := by
      dsimp only [extOf]; unfold allocMapUnion; rw [hrb0, hae0, hbl]
    have hreg : (region ps.entries ps.allocCap ⋆ w0.mem ⋆
        (lkExprPsetHdrMem (slot.addr cfg.st) ps.entries ps.cap ps.len ⋆
         LkPersistMem LkPersistMap.empty ⋆ TcTail)) m := by
      have h0 := sep_mono (P' := region ps.entries ps.allocCap)
        (fun _ hx => psetBufFoot_to_region hpsW hne hx)
        (by unfold SfPsetState.mem at hmW0; fperm hmW0 :
          (lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆
            (w0.mem ⋆ lkExprPsetHdrMem (slot.addr cfg.st) ps.entries ps.cap ps.len ⋆
             LkPersistMem LkPersistMap.empty ⋆ TcTail)) m)
      fperm h0
    obtain ⟨h1, _, h2, h3⟩ := lkZoneCore_disjoint_of_region w0 (hpsW.2.2.2 hne).2.2.2.2.2 hreg
    exact ⟨h1, h2, fun q o lc hq hm => h3 q o lc (Or.inl hq) hm, hblU⟩
  let exprOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ e, LiveExprIn (lkExprSubHeap H) p e then Classical.choose h else .bvar 0
  have hPinToTot : ∀ p, HeapReach H_real (rcSupp R_pin) p →
      HeapReach H_real (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)) p := fun p hp =>
    heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; unfold msLocRc; dsimp only; omega)
      p hp
  have hMapRcSet : ∀ psB, sfTcCachesMapRc (sfSetPset cs slot psB) = sfTcCachesMapRc cs :=
    fun _ => by cases slot <;> rfl
  refine ⟨cfg.M, lkExprSubHeap H, H_real, exprOf, aE, bE, w0.regs, w0.live, w0.rm, w0.addrs,
    ps.entries, ps.cap, ps.len, ps.es, ps.allocCap, Ftail, mObj, mR, hwf0, hpsW.2.1,
    fun h => let x := hpsW.2.2.2 h; let d := hOldDisj h
      ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w0.extra _ _ d.2.2.2,
       fun _ => ⟨by cases hH : H_real ps.entries with
                   | none => rfl | some o => exact absurd ((w0.domH _).mp ⟨o, hH⟩) d.1,
                 fun q o hq lc hmp => d.2.2.1 q o lc hq hmp⟩⟩,
    sep_iff.mpr ⟨mMH, mR, hu0, hd0, hmMH, rfl⟩, hmR, hmObj,
    lkExprSubHeap_liveExpr haLive, lkExprSubHeap_liveExpr hbLive,
    fun _ _ e hmE hsE _ _ => by
      obtain ⟨ea', eb', ha'R, hb'R⟩ := hpsS e hmE hsE
      obtain ⟨hra, hrb⟩ := hpsR e hmE hsE
      have ha' := lkExprSubHeap_liveExpr (liveExprIn_of_strictSub hSub (hPinToTot _ hra) ha'R)
      have hb' := lkExprSubHeap_liveExpr (liveExprIn_of_strictSub hSub (hPinToTot _ hrb) hb'R)
      have h1 : ∃ e0, LiveExprIn (lkExprSubHeap H) e.a e0 := ⟨ea', ha'⟩
      have h2 : ∃ e0, LiveExprIn (lkExprSubHeap H) e.b e0 := ⟨eb', hb'⟩
      dsimp only [exprOf]; rw [dite_eq_left h1, dite_eq_left h2]
      exact ⟨Classical.choose_spec h1, Classical.choose_spec h2⟩,
    fun r regs' m' _ _ hm' => ?_,
    fun regs1 live1 entries1 cap1 es1 allocCap1 m1 hSt => ?_⟩
  · have h1 := sep_mono (fun _ hx => by subst hx; exact hmObj) (by fperm hm' : (Eq mObj ⋆ _) m')
    let w' : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0 (extOf cs.bufLive) 0 :=
      { w0 with regs := regs' }
    have hcore' := lkZoneCore_pack w'
      (F := LkPersistMem LkPersistMap.empty ⋆ ps.mem (slot.addr cfg.st) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfPsetState.mem; fperm h1)
    have hmExt' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆
        (ps.mem (slot.addr cfg.st) ⋆ TcTail)) m' :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
    have hmCs := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hmExt'; fperm hmExt')
    have hsetEq : sfSetPset cs slot ps = cs := by cases slot <;> rfl
    rw [hsetEq] at hmCs
    exact hQ r H m' (msStep_refl _ _ _)
      ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
       hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
       hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
       hlp, hng, hngIdx, by dsimp only [Ftc, extOf] at hmCs ⊢; fperm hmCs⟩
  · rcases hSt with
      ⟨⟨_, he1, hc1, hes1, hcapLt1, hle1, hfit1, hlive1, hcnt1, hmem1, hnoReh, hReh, hm1⟩, hRehRc⟩
    let ps1 : SfPsetState := ⟨entries1, cap1, ps.len, es1, allocCap1⟩
    let cs1 := sfSetPset cs slot ps1
    have hcap1Pos : 0 < cap1.toNat := Nat.pos_of_ne_zero fun h0 => hc1 (BitVec.eq_of_toNat_eq h0)
    have hm1Full := sep_mono (fun _ hx => by subst hx; exact hmObj)
      (by fperm hm1 : (Eq mObj ⋆ _) m1)
    have hsubAndW : ps.len.toNat < cap1.toNat ∧
        (∀ p, rawBase p = none ∨ cs1.bufLive p = none) ∧
        (∀ p, A_ext p = none ∨ cs1.bufLive p = none) ∧
        (∀ p, allocMapUnion rawBase (allocMapUnion A_ext cs1.bufLive) p = none ∨ A p = none) ∧
        SfPsetState01 es1 ∧ SfPsetSlabWf ps1 ∧
        (∀ q, sfPsetSlotRc es1 q = sfPsetSlotRc ps.es q) ∧
        (∀ e ∈ es1, e.state ≠ 0#64 → ∃ e0 ∈ ps.es, e0.state ≠ 0#64 ∧ e0.a = e.a ∧ e0.b = e.b) ∧
        ∃ (w1 : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0 (extOf cs1.bufLive) 0),
          w1.regs = regs1 ∧ w1.live = live1 ∧
          (MultiHeapInv cfg.rt regs1 live1 ⋆ lkRtMetaMem cfg.rt w1.rm ⋆
           lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆ lkHeapObjsMem H_real w1.addrs ⋆
           lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
           ps1.mem (slot.addr cfg.st) ⋆ TcTail) m1 := by
      by_cases hrg : ps.cap = 0#64 ∨ ps.cap.ult ((ps.len + 1#64) * 2#64) = true
      · obtain ⟨hnone1, hlenLt1, hst1, hliveEq⟩ := hReh hrg
        obtain ⟨hpow1, hac1, hrc1⟩ := hRehRc hrg
        have hrcEq1 : ∀ q, sfPsetSlotRc es1 q = sfPsetSlotRc ps.es q := fun q => by
          rw [hrc1 q]; by_cases h0 : ps.entries = 0#64
          · rw [ite_eq_left h0, hpsW.2.2.1 h0]; rfl
          · rw [ite_eq_right h0]
        have hsub1 : ∀ e ∈ es1, e.state ≠ 0#64 →
            ∃ e0 ∈ ps.es, e0.state ≠ 0#64 ∧ e0.a = e.a ∧ e0.b = e.b := fun e he hst => by
          have hs1 : e.state = 1#64 := (hst1 e he).elim (fun h0 => absurd h0 hst) id
          obtain ⟨_, e0, he0, hs0, ha0, hb0, _, _⟩ := (hmem1 e.a e.b e.ha e.hb).mp
            ⟨e, he, hs1, rfl, rfl, rfl, rfl⟩
          exact ⟨e0, he0, by rw [hs0]; decide, ha0, hb0⟩
        have hNotInU : extOf cs.bufLive entries1 = none := by
          cases h : extOf cs.bufLive entries1 with
          | none => rfl | some c => rw [w0.extra entries1 c h] at hnone1; cases hnone1
        have hNotInCs : cs.bufLive entries1 = none := by
          dsimp only [extOf] at hNotInU
          rw [allocMapUnion_none_iff, allocMapUnion_none_iff, allocMapUnion_none_iff] at hNotInU
          exact hNotInU.1.2.2
        have hbl1 := ms_bufLive_swap_pset slot ps1 hcsWf hcsMem he1 hNotInCs
        obtain ⟨hdisjRC1, hdisjEC1, hdisjBA1, hblU1⟩ := ms_allocMapUnion_swap_cs hdisjRC hdisjEC
          hdisjBA hNotInU (fun h => ms_bufLive_get_pset slot hcsWf hcsMem h) hbl1
        have hlive1Eq : live1 =
            (if ps.entries = 0#64 then w0.live.insert entries1 allocCap1
             else (w0.live.insert entries1 allocCap1).erase ps.entries) := by rw [hliveEq]
        let w1Raw := lkZoneCore_swap_ext w0 regs1 ps.entries entries1 ps.allocCap allocCap1 hnone1
          hOldDisj (F' := ps1.mem (slot.addr cfg.st) ⋆ TcTail)
          (by rw [← hlive1Eq]; dsimp only [Ftail] at hm1Full ⊢
              unfold SfPsetState.mem; dsimp only [ps1]; fperm hm1Full)
        let w1 := lkZoneCore_cast_ext_ms hblU1.symm w1Raw
        obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := lkZoneCore_cast_ext_fields_ms hblU1.symm w1Raw
        refine ⟨hlenLt1, hdisjRC1, hdisjEC1, hdisjBA1, hst1, (fun _ => ⟨hpow1, hac1⟩), hrcEq1,
          hsub1, w1, hR1, hL1.trans hlive1Eq.symm, ?_⟩
        rw [hRm1, hA1, hDs1, hDc1]
        dsimp only [w1Raw, lkZoneCore_swap_ext, Ftail] at hm1Full ⊢
        unfold SfPsetState.mem; dsimp only [ps1]; fperm hm1Full
      · have hc0 : ps.cap ≠ 0#64 := fun h => hrg (Or.inl h)
        have hgf : ps.cap.ult ((ps.len + 1#64) * 2#64) = false :=
          Bool.eq_false_iff.mpr fun h => hrg (Or.inr h)
        obtain ⟨hlEq, heEq, hcEq, hesEq⟩ := hnoReh hc0 hgf
        subst hlEq; subst heEq; subst hcEq; subst hesEq
        have hlenLt1 : ps.len.toNat < ps.cap.toNat := by
          have hle := hpsW.1; have hlt := (hpsW.2.2.2 he1).2.1
          dsimp only [ps] at hle hlt ⊢
          unfold BitVec.ult at hgf; simp only [decide_eq_false_iff_not, Nat.not_lt] at hgf
          dsimp only [ps] at hgf
          have ha1 : ((sfGetPset cs slot).len + 1#64).toNat = (sfGetPset cs slot).len.toNat + 1 :=
            by rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have h1' : (((sfGetPset cs slot).len + 1#64) * 2#64).toNat =
              ((sfGetPset cs slot).len.toNat + 1) * 2 := by
            rw [BitVec.toNat_mul, ha1, show (2#64 : BitVec 64).toNat = 2 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          omega
        have hAllocEq : allocCap1 = ps.allocCap :=
          Option.some.inj (hlive1.symm.trans (w0.extra _ _ (hOldDisj he1).2.2.2))
        have hblEq : cs1.bufLive = cs.bufLive := sfTcCaches_bufLive_same_pset rfl hAllocEq
        have hblUEq : extOf cs1.bufLive = extOf cs.bufLive := by rw [hblEq]
        let w1Raw : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0 (extOf cs.bufLive)
            0 := { w0 with regs := regs1 }
        let w1 := lkZoneCore_cast_ext_ms hblUEq.symm w1Raw
        obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := lkZoneCore_cast_ext_fields_ms hblUEq.symm w1Raw
        refine ⟨hlenLt1, hblEq.symm ▸ hdisjRC, hblEq.symm ▸ hdisjEC, hblEq.symm ▸ hdisjBA,
          hpsZ, (fun h => by dsimp only [ps1]; rw [hAllocEq]; exact hpsSl h), (fun _ => rfl),
          (fun e he hs => ⟨e, he, hs, rfl, rfl⟩), w1, hR1, hL1, ?_⟩
        rw [hRm1, hA1, hDs1, hDc1]
        dsimp only [w1Raw, Ftail] at hm1Full ⊢
        unfold SfPsetState.mem; dsimp only [ps1]; fperm hm1Full
    obtain ⟨hlenLt1, hdisjRC1, hdisjEC1, hdisjBA1, hst1, hSl1, hrcEq1, hsub1, w1, hw1R, hw1L,
      hm1W⟩ := hsubAndW
    have hc1Pos : 0 < cap1.toNat := Nat.pos_of_ne_zero fun h => hc1 (BitVec.eq_of_toNat_eq h)
    have hW1 : ps1.Wf :=
      ⟨Nat.le_of_lt hlenLt1, ⟨fun h => absurd h he1, fun h => absurd h hc1⟩,
       fun h => absurd h he1, fun _ =>
        ⟨hes1, hcapLt1, by
          rw [hcnt1]; by_cases h0 : ps.entries = 0#64
          · rw [ite_eq_left h0]; exact Nat.zero_le _
          · rw [ite_eq_right h0]; exact (hpsW.2.2.2 h0).2.2.1, hle1, hfit1,
          by dsimp only [ps1]; omega⟩⟩
    have hS1 : SfPsetSemOk (SfMemSafePairOk H_real) es1 := fun e he hs => by
      obtain ⟨e0, he0, hs0, ha0, hb0⟩ := hsub1 e he hs
      rw [← ha0, ← hb0]; exact hpsS e0 he0 hs0
    have hR1 : ∀ e ∈ es1, e.state ≠ 0#64 →
        HeapReach H_real (rcSupp R_pin) e.a ∧ HeapReach H_real (rcSupp R_pin) e.b := fun e he hs =>
      by obtain ⟨e0, he0, hs0, ha0, hb0⟩ := hsub1 e he hs; rw [← ha0, ← hb0]; exact hpsR e0 he0 hs0
    have hPsetRc1 : ∀ p, sfPsetSlotRc cs1.pDefEq.es p + sfPsetSlotRc cs1.pFail.es p ≤ R_pin p := by
      intro p
      have h0 := hcsWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p
      cases slot <;> dsimp only [cs1, sfSetPset, ps1] <;> (try rw [hrcEq1 p]) <;> exact h0
    have hcs1 : SfMemSafeCachesWf H_real R_pin cs1 :=
      ms_wf_setPset slot ps1 hcsWf hW1 hst1 hS1 hR1 hSl1 hPsetRc1
    have hwfObj0 : ∀ q o, H_real q = some o →
        q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.rc ≠ 0#32 :=
      fun q o ho => let w := w1.objWf q o (Or.inl ho); ⟨w.1, w.2.1, w.2.2.2.1⟩
    have hPack0 := ms_zoneCore_pack_same w1 (fun _ => Iff.rfl)
      (fun q o ho => ⟨o, ho, rfl, rfl, rfl, rfl, rfl, (hwfObj0 q o ho).2.2⟩)
      (F := ps1.mem (slot.addr cfg.st) ⋆ TcTail) (by rw [hw1R, hw1L]; fperm hm1W)
    refine ⟨?_, ?_⟩
    · have hmCs1 := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hPack0 ⊢; fperm hPack0)
      have hSub10 : LkHeapStrictSub H H_real
          (rcSupp (fun q => (msLocRc dyn cs1 R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)) := by
        have hEq : (fun q => (msLocRc dyn cs1 R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q) =
            fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q := by
          funext q; simp only [msLocRc, cs1, hMapRcSet]
        rw [hEq]; exact hSub
      exact hQ 2#32 H m1 (msStep_refl _ _ _)
        ⟨mF, mExt, mEnv, H_real, dyn, cs1, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
         hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub10, hdisjRE, hdisjRC1, hdisjEC1, hdisjBA1,
         hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, by unfold msLocRc; rw [hMapRcSet]; exact hrc,
         by unfold msLocRc; rw [hMapRcSet]; exact hLive, hcs1, hfl, herr0, hd1, hd2, hd3, hlen,
         hch, hlp, hng, hngIdx, by dsimp only [Ftc, extOf] at hmCs1 ⊢; fperm hmCs1⟩
    · let pC := lkExprPsetCanonPair a b (lkDataHash aE.data) (lkDataHash bE.data)
      have hpC : (∃ e1, LiveExprIn H pC.1 e1) ∧ (∃ e2, LiveExprIn H pC.2.1 e2) := by
        dsimp only [pC, lkExprPsetCanonPair]; split
        · exact ⟨⟨aE, haLive⟩, ⟨bE, hbLive⟩⟩
        · exact ⟨⟨bE, hbLive⟩, ⟨aE, haLive⟩⟩
      obtain ⟨⟨e1C, h1Live⟩, ⟨e2C, h2Live⟩⟩ := hpC
      have h1LiveR : LiveExprIn H_real pC.1 e1C := liveExprIn_mono (lkHeapStrictSub_le hSub) h1Live
      have h2LiveR : LiveExprIn H_real pC.2.1 e2C :=
        liveExprIn_mono (lkHeapStrictSub_le hSub) h2Live
      dsimp only [lkExprPsetCanonPair] at h1Live h2Live h1LiveR h2LiveR ⊢
      intro dst hdst hst0
      have hdomW1 : ∀ q, (∃ o, H_real q = some o) ↔ q ∈ w1.addrs := w1.domH
      refine ms_inc_objs_step w1.nd hdomW1 hwfObj0 (liveExprIn_liveObjAtH h1LiveR)
        (by fperm hm1W) fun m2 hm2 => ?_
      let H1 := H_real.incAtN pC.1 1
      obtain ⟨hdom1, hsame1⟩ := ms_same_incAtN pC.1 fun q o ho => (hwfObj0 q o ho).2.2
      obtain ⟨hle1, hwf1, hnd1, hmd1, hmpz1, hmpzLe1, hcsSz1⟩ :=
        ms_heap_incAtN_state_le pC.1 hwf hnd hmd hmpz hmpzLe hcsSz
      have hwfObj1 : ∀ q o, H1 q = some o →
          q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.rc ≠ 0#32 :=
        fun q o ho => let ⟨o0, h0, _, _, _, _, _, hrc1⟩ := hsame1 q o ho
          ⟨(hwfObj0 q o0 h0).1, (hwfObj0 q o0 h0).2.1, hrc1⟩
      refine ⟨lkRtMetaMem cfg.rt w1.rm ⋆ lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
          lkHeapObjsMem H1 w1.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
          LkPersistMem LkPersistMap.empty ⋆ TcTail,
        by unfold SfPsetState.mem at hm2; dsimp only [ps1] at hm2; fperm hm2,
        ms_inc_objs_step w1.nd (fun q => (hdom1 q).trans (hdomW1 q)) hwfObj1
          (liveExprIn_liveObjAtH (liveExprIn_mono hle1 h2LiveR)) (by fperm hm2) fun m3 hm3 => ?_⟩
      let H2 := H1.incAtN pC.2.1 1
      obtain ⟨hdom2, hsame2⟩ := ms_same_incAtN pC.2.1 fun q o ho => (hwfObj1 q o ho).2.2
      obtain ⟨hle12, hwf2, hnd2, hmd2, hmpz2, hmpzLe2, hcsSz2⟩ :=
        ms_heap_incAtN_state_le pC.2.1 hwf1 hnd1 hmd1 hmpz1 hmpzLe1 hcsSz1
      have hle2 := hle1.trans hle12
      have hdom20 : ∀ q, (∃ o, H2 q = some o) ↔ (∃ o, H_real q = some o) :=
        fun q => (hdom2 q).trans (hdom1 q)
      have hsame20 : ∀ q o, H2 q = some o → ∃ o0, H_real q = some o0 ∧ o.cap = o0.cap ∧
          o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag ∧ o.hdr.other = o0.hdr.other ∧
          o.hdr.csSz = o0.hdr.csSz ∧ o.hdr.rc ≠ 0#32 := fun q o ho => by
        obtain ⟨o1, h1, c1, p1, t1, ot1, cs1', r1⟩ := hsame2 q o ho
        obtain ⟨o0, h0, c0, p0, t0, ot0, cs0', _⟩ := hsame1 q o1 h1
        exact ⟨o0, h0, c1.trans c0, p1.trans p0, t1.trans t0, ot1.trans ot0, cs1'.trans cs0', r1⟩
      refine ⟨lkRtMetaMem cfg.rt w1.rm ⋆ lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
          lkHeapObjsMem H2 w1.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
          LkPersistMem LkPersistMap.empty ⋆ TcTail,
        by unfold SfPsetState.mem at hm3; dsimp only [ps1] at hm3; fperm hm3, fun m4 hm4 => ?_⟩
      let psNew : SfPsetState :=
        { ps1 with len := ps.len + 1#64,
                   es := es1.set dst ⟨pC.1, pC.2.1, pC.2.2.1, pC.2.2.2, 1#64⟩ }
      let csNew := sfSetPset cs slot psNew
      let R_pin' : BitVec 64 → Nat := fun q => R_pin q + rcUnit pC.1 q + rcUnit pC.2.1 q
      have hblNew : csNew.bufLive = cs1.bufLive := by
        have hcsEq : csNew = sfSetPset cs1 slot psNew := by cases slot <;> rfl
        rw [hcsEq]
        exact sfTcCaches_bufLive_same_pset (by cases slot <;> rfl) (by cases slot <;> rfl)
      have hlen1 : (ps.len + 1#64).toNat = ps.len.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hWNew : psNew.Wf := by
        obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hW1.2.2.2 he1
        refine ⟨by dsimp only [psNew, ps1]; rw [hlen1]; omega, hW1.2.1, fun h => absurd h he1,
          fun _ => ⟨by simp [psNew, ps1, x1], x2, by
            dsimp only [psNew]; rw [hlen1]
            exact Nat.le_trans (psetCountUsed_set_empty es1 dst hdst _ hst0)
              (Nat.succ_le_succ x3), x4, x5, x6⟩⟩
      have hZNew : SfPsetState01 psNew.es := fun e he => by
        rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
        by_cases hjd : j = dst
        · subst hjd; simp [psNew]
        · simp only [psNew, List.getElem_set_ne (Ne.symm hjd)]
          exact hst1 (es1[j]'(by simp [psNew] at hj; omega)) (List.getElem_mem _)
      have hSNew : SfPsetSemOk (SfMemSafePairOk H2) psNew.es := fun e he hst => by
        rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
        by_cases hjd : j = dst
        · subst hjd; simp only [psNew, List.getElem_set_self]
          exact ⟨e1C, e2C, liveExprIn_mono hle2 h1LiveR, liveExprIn_mono hle2 h2LiveR⟩
        · simp only [psNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
          obtain ⟨ea', eb', ha', hb'⟩ := hS1 (es1[j]'(by simp [psNew] at hj; omega))
            (List.getElem_mem _) hst
          exact ⟨ea', eb', liveExprIn_mono hle2 ha', liveExprIn_mono hle2 hb'⟩
      have hRNew : ∀ e ∈ psNew.es, e.state ≠ 0#64 →
          HeapReach H2 (rcSupp R_pin') e.a ∧ HeapReach H2 (rcSupp R_pin') e.b := fun e he hst => by
        rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
        by_cases hjd : j = dst
        · subst hjd; simp only [psNew, List.getElem_set_self]
          refine ⟨TwoZoneReach.root ?_, TwoZoneReach.root ?_⟩
          · unfold rcSupp R_pin' rcUnit; simp; try omega
          · unfold rcSupp R_pin' rcUnit; simp; try omega
        · simp only [psNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
          obtain ⟨hra, hrb⟩ := hR1 (es1[j]'(by simp [psNew] at hj; omega)) (List.getElem_mem _) hst
          exact ⟨heapReach_mono_root
              (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_pin']; omega)
              _ (heapReach_mono_le_sub hle2 _ hra),
            heapReach_mono_root
              (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_pin']; omega)
              _ (heapReach_mono_le_sub hle2 _ hrb)⟩
      have hcs1_2 : SfMemSafeCachesWf H2 R_pin cs1 :=
        sfMemSafeCachesWf_mono_on hnd (fun q hq => hLive q (by
          simp only [rcSupp, msLocRc, rcFull, cs1, hMapRcSet] at hq ⊢; omega)) hle2.to_on hcs1
      have hcs1_2' : SfMemSafeCachesWf H2 R_pin' cs1 :=
        ms_caches_pin_mono (fun q => by dsimp only [R_pin']; omega) hcs1_2
      have hcsNew : SfMemSafeCachesWf H2 R_pin' csNew := by
        have hcsEq : csNew = sfSetPset cs1 slot psNew := by cases slot <;> rfl
        rw [hcsEq]
        refine ms_wf_setPset slot psNew hcs1_2' hWNew hZNew hSNew hRNew hSl1 fun p => ?_
        have h0 := hPsetRc1 p
        cases slot <;> dsimp only [sfSetPset, cs1, psNew, ps1, R_pin'] at h0 ⊢
        · rw [sfPsetSlotRc_set_empty hdst hst0]; omega
        · rw [sfPsetSlotRc_set_empty hdst hst0]; omega
      have hrcEq2 : (fun q => (msLocRc dyn csNew R_pin' ngPfx q + R_ext q) + rcFull cfg.R_env R q) =
          rcAdd1 (rcAdd1 (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)
            pC.1) pC.2.1 := by
        funext q; simp only [msLocRc, csNew, hMapRcSet, R_pin', rcAdd1, rcUnit]
        by_cases h1 : q = pC.1 <;> by_cases h2 : q = pC.2.1 <;>
          simp only [h1, h2, ↓reduceIte] <;> omega
      have hrc2 : LkRcInv H2 (fun q => (msLocRc dyn csNew R_pin' ngPfx q + R_ext q) +
          rcFull cfg.R_env R q) := by
        rw [hrcEq2]; exact lkRcInv_inc (lkRcInv_inc hrc pC.1) pC.2.1
      have hup2 : ∀ q, LkLiveObjAtH H_real q → LkLiveObjAtH H2 q := fun q hq =>
        lkLiveObjAtH_mono_on (S := fun _ => True) hle2.to_on trivial hq
      have hLive2 : ∀ p,
          rcSupp (fun q => (msLocRc dyn csNew R_pin' ngPfx q + R_ext q) +
            rcFull cfg.R_env R q) p →
          LkLiveObjAtH H2 p := fun p hp => by
        rw [hrcEq2] at hp; by_cases h2 : p = pC.2.1
        · subst h2; exact hup2 _ (liveExprIn_liveObjAtH h2LiveR)
        · by_cases h1 : p = pC.1
          · subst h1; exact hup2 _ (liveExprIn_liveObjAtH h1LiveR)
          · exact hup2 p (hLive p (by
              simp only [rcSupp, msLocRc, rcAdd1, h1, h2, ↓reduceIte] at hp ⊢; omega))
      have hB2Raw := lkHeapMpzBoundWfOnReach_of_incAtN_pair hSub hwf hnd hpayWf hmpzLe
        (liveExprIn_liveObjAtH h1Live) (liveExprIn_liveObjAtH h2Live)
      have hB2 : LkHeapMpzBoundWfOnReach H2
          (rcSupp (fun q => (msLocRc dyn csNew R_pin' ngPfx q + R_ext q) +
            rcFull cfg.R_env R q)) :=
        lkHeapMpzBoundWfOnReach_mono_roots hB2Raw fun q hq => by
          rw [hrcEq2] at hq
          by_cases hq2 : q = pC.2.1
          · exact Or.inr (Or.inr hq2)
          · by_cases hq1 : q = pC.1
            · exact Or.inr (Or.inl hq1)
            · left; unfold rcSupp rcAdd1 at hq; simp only [hq2, hq1, ↓reduceIte] at hq; exact hq
      let H2_sub := lkHeapReachPart H2
        (rcSupp (fun q => (msLocRc dyn csNew R_pin' ngPfx q + R_ext q) + rcFull cfg.R_env R q))
      have hSub2 : LkHeapStrictSub H2_sub H2
          (rcSupp (fun q => (msLocRc dyn csNew R_pin' ngPfx q + R_ext q) +
            rcFull cfg.R_env R q)) :=
        lkHeapReachPart_strictSub hB2
      have hst2 : MsStep cfg.R_env R H H2_sub :=
        lkHeapStrictSub_msStep hSub hle2.to_on fun q hq => by
          rw [hrcEq2]; unfold rcSupp at hq ⊢; unfold rcAdd1; dsimp only; split <;> split <;> omega
      have hPack4 := ms_zoneCore_pack_same w1 hdom20 hsame20
        (F := psNew.mem (slot.addr cfg.st) ⋆ TcTail)
        (by rw [hw1R, hw1L]; unfold SfPsetState.mem
            dsimp only [psNew, ps1, pC, lkExprPsetCanonPair]; fperm hm4)
      rw [← hblNew] at hPack4
      have hmCs4 := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hPack4; fperm hPack4)
      have hLiveEnv0 : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH H_real q := fun q hq =>
        hLive q (by simp only [rcSupp, rcFull] at hq ⊢; omega)
      have hfpEnv : LiveFootprint H_real (HeapReach H_real (rcSupp cfg.R_env)) :=
        liveFootprint_reach hnd hLiveEnv0
      have hlp2 : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H2 dyn.lpP lps ∧
          (dyn.lpP = 1#64 ∨ HeapReach H2 (rcSupp cfg.R_env) dyn.lpP)) := by
        rcases hlp with h0 | ⟨lps, hlps, h1 | hR⟩
        · exact Or.inl h0
        · exact Or.inr ⟨lps, liveLpsIn_mono hle2 hlps, Or.inl h1⟩
        · exact Or.inr ⟨lps, liveLpsIn_mono hle2 hlps, Or.inr (heapReach_of_heapLeOn
            ⟨hfpEnv.2, hfpEnv.1⟩ hle2.to_on (fun _ h => TwoZoneReach.root h) _ hR)⟩
      exact hQ 1#32 H2_sub m4 hst2
        ⟨mF, mExt, mEnv, H2, dyn, csNew, R_pin', R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
         hmF, hAF, hFr, extMono hle2.to_on hmExt,
         sfEnvCovPinned_mono_on hnd hLiveEnv0 hle2.to_on hmEnv, hRaw, hSub2, hdisjRE,
         hblNew.symm ▸ hdisjRC1, hblNew.symm ▸ hdisjEC1, hblNew.symm ▸ hdisjBA1,
         hwf2, hnd2, hmd2, hmpz2, hmpzLe2, hcsSz2,
         by simpa [msLocRc] using hrc2, by simpa [msLocRc] using hLive2, hcsNew, hfl, herr0,
         hup2 _ hd1, hup2 _ hd2, hup2 _ hd3, hlen,
         liveLctxChainMemSafe_mono_on hle2.to_on (fun _ _ _ _ => trivial) trivial hch,
         hlp2, liveNameIn_mono hle2 hng, hngIdx, by dsimp only [Ftc, extOf] at hmCs4 ⊢; fperm hmCs4⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 lkExprSubHeap
#assert_std3 lkExprSubHeap_sub
#assert_std3 lkExprSubHeap_mpzBound
#assert_std3 lkExprSubHeap_noDangling
#assert_std3 lkExprSubHeap_liveExpr
#assert_std3 lkExprSubHeap_liveExpr_rev
#assert_std3 lkExprSubHeap_tcWf
#assert_std3 liveExprIn_of_strictSub
#assert_std3 msReach_mapFind_spec
#assert_std3 msReach_mapInsert_spec
#assert_std3 msReach_psetContains_spec
#assert_std3 msReach_psetInsert_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
