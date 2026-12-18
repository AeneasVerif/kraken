/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `SF-C2`-Aligned RC Algebra & Polymorphic-`Frame` CastB Lower Interface (`UnivTcInferCastBWpDefs`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) Wave-D Worker `SF-D4a` module defining:
1. `SF-C2`-aligned owned-handle RC algebra (`OwnedStateRetC`, `LkHandlesStepC`, `ConsumeToOwnedC`,
   `LctxPushOwnedC`) directly over `UnivTcDefEqDeltaWpBase`.
2. Polymorphic-`Frame` 19-rule callee specs (`TcCallee*19`), `TcLowerDeepInferCastB` (`8/8`), and
   `TcInferCastBLowerExt`.
3. Reusable polymorphic-`Frame` CPS combinators (`castBAdoptTcRes`, `castBObjVecPush`,
   `castBCollectAppArgs`, `castBLctxSave`, `castBLctxRestoreOwned`, `castBEnsureSort/Pi`, etc.).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcInferCastBWpDefs leaked arch imports: {arch.toList}"

local macro "ecallC" hsub:ident h:term : tactic =>
  `(tactic| (refine cCall_extSub $hsub ($h) (by decide)))

public section

/-! ## 4. `SF-C2`-Aligned RC Owned-Handle Algebra (`OwnedStateRetC`, `LkHandlesStepC`) -/

/-- `HeapReach` closure of footprint `S` plus extra root pointers `R`. -/
@[expose] def withRootsC (H : LkHeapMap) (S : BitVec 64 → Prop) (R : List (BitVec 64)) :
    BitVec 64 → Prop :=
  HeapReach H (fun p => S p ∨ p ∈ R)

theorem withRootsC_closed (H : LkHeapMap) (S : BitVec 64 → Prop) (R : List (BitVec 64)) :
    HeapClosed H (withRootsC H S R) := heapClosed_reach H _

theorem withRootsC_left {H S R p} (hp : S p) : withRootsC H S R p :=
  TwoZoneReach.root (Or.inl hp)

theorem withRootsC_mem {H S R p} (hp : p ∈ R) : withRootsC H S R p :=
  TwoZoneReach.root (Or.inr hp)

theorem heapReach_monoC {H : LkHeapMap} {R1 R2 : BitVec 64 → Prop}
    (hsub : ∀ p, R1 p → R2 p) {p : BitVec 64} (hr : HeapReach H R1 p) : HeapReach H R2 p := by
  induction hr with
  | root h => exact .root (hsub _ h)
  | step _ he ih => exact .step ih he

theorem liveFootprint_withRootsC {H0 H : LkHeapMap} {S0 : BitVec 64 → Prop}
    {xs : List (BitVec 64)} (hfp0 : LiveFootprint H0 S0) (hle : LkHeapLeOn S0 H0 H)
    (hnd : LkHeapNoDanglingH H) (hxs : ∀ x ∈ xs, LkLiveObjAtH H x) :
    LiveFootprint H (withRootsC H S0 xs) :=
  liveFootprint_reach hnd fun p hp => hp.elim ((liveFootprint_mono_on hfp0 hle).2 p) (hxs p)

theorem lkDecStepC_anti {S S' : BitVec 64 → Prop} {o : BitVec 64} {H H' : LkHeapMap}
    (hsub : ∀ p, S' p → S p) (h : LkDecStep S o H H') : LkDecStep S' o H H' :=
  ⟨LkHeapLeOn.anti hsub h.1, h.2⟩

theorem lkHandlesSafe_head_dropSafe {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    {rest : List (BitVec 64)} (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (h : LkHandlesSafe H S (o :: rest)) :
    LkDecDropSafe H (withRootsC H S rest) o := by
  have h0 := (h H hwf hnd (LkHeapExt.refl H)).1
  have hEq : (fun p => S p ∨ ∃ x ∈ rest, p = x) = (fun p => S p ∨ p ∈ rest) := by
    funext p; apply propext
    exact ⟨fun h => h.elim Or.inl fun ⟨_, hx, hp⟩ => Or.inr (hp ▸ hx),
           fun h => h.elim Or.inl fun hp => Or.inr ⟨p, hp, rfl⟩⟩
  rwa [hEq] at h0

theorem lkHandlesSafe_step_tail {H H' : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    {rest : List (BitVec 64)} (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (hwf' : LkHeapWf H') (hnd' : LkHeapNoDanglingH H')
    (h : LkHandlesSafe H S (o :: rest)) (hst : LkDecStep (withRootsC H S rest) o H H') :
    LkHandlesSafe H' S rest := by
  have hEq : (fun p => S p ∨ ∃ x ∈ rest, p = x) = (fun p => S p ∨ p ∈ rest) := by
    funext p; apply propext
    exact ⟨fun h => h.elim Or.inl fun ⟨_, hx, hp⟩ => Or.inr (hp ▸ hx),
           fun h => h.elim Or.inl fun hp => Or.inr ⟨p, hp, rfl⟩⟩
  exact (h H hwf hnd (LkHeapExt.refl H)).2 H' hwf' hnd' (by rwa [hEq])

theorem lkHandlesSafe_split_append {H : LkHeapMap} {S : BitVec 64 → Prop} :
    ∀ {xs ys : List (BitVec 64)},
      LkHandlesSafe H S (xs ++ ys) → LkHandlesSafe H (fun p => S p ∨ p ∈ ys) xs
  | [], _, _ => trivial
  | o :: rest, ys, h => by
    intro H0 hwf0 hnd0 hext0
    have hEq : (fun p => S p ∨ ∃ x ∈ rest.append ys, p = x) =
        (fun p => (S p ∨ p ∈ ys) ∨ ∃ x ∈ rest, p = x) := by
      funext p; apply propext
      exact ⟨fun h => by
          rcases h with h | ⟨x, hx, rfl⟩
          · exact Or.inl (Or.inl h)
          · rcases List.mem_append.mp hx with h1 | h2
            · exact Or.inr ⟨p, h1, rfl⟩
            · exact Or.inl (Or.inr h2),
        fun h => by
          rcases h with (h | h) | ⟨x, hx, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨p, List.mem_append_right _ h, rfl⟩
          · exact Or.inr ⟨p, List.mem_append_left _ hx, rfl⟩⟩
    obtain ⟨hd, htl⟩ := h H0 hwf0 hnd0 hext0
    rw [hEq] at hd htl
    exact ⟨hd, fun H' hwf' hnd' hst => lkHandlesSafe_split_append (htl H' hwf' hnd' hst)⟩

/-- Sequential multi-handle drop transition matching `lkTcObjVecFreeSpec` & `lkExprMkProjSpec`
built directly over `SF-C2`'s `LkDecStep`! -/
inductive LkHandlesStepC (S : BitVec 64 → Prop) : List (BitVec 64) → LkHeapMap → LkHeapMap → Prop
  where
  | nil {H : LkHeapMap} : LkHandlesStepC S [] H H
  | cons {o : BitVec 64} {rest : List (BitVec 64)} {H H1 H2 : LkHeapMap} :
      LkHeapWf H → LkHeapNoDanglingH H →
      LkDecStep (withRootsC H S rest) o H H1 →
      LkHeapWf H1 → LkHeapNoDanglingH H1 →
      LkHandlesStepC S rest H1 H2 →
      LkHandlesStepC S (o :: rest) H H2

theorem lkHandlesStepC_leOn {S : BitVec 64 → Prop} {ptrs : List (BitVec 64)} {H H' : LkHeapMap}
    (h : LkHandlesStepC S ptrs H H') : LkHeapLeOn S H H' := by
  induction h with
  | nil => exact LkHeapLeOn.refl S _
  | cons _ _ hst _ _ _ ih =>
    exact (hst.1.anti fun _ hp => TwoZoneReach.root (Or.inl hp)).trans ih

theorem lkHandlesStepC_leOn_reach {S : BitVec 64 → Prop} {ptrs : List (BitVec 64)}
    {H H' : LkHeapMap} (h : LkHandlesStepC S ptrs H H') : LkHeapLeOn (HeapReach H S) H H' := by
  induction h with
  | nil => exact LkHeapLeOn.refl _ _
  | cons _ _ hst _ _ _ ih =>
    have h1 : LkHeapLeOn (HeapReach _ S) _ _ :=
      hst.1.anti fun _ hp => heapReach_monoC (fun _ hr => Or.inl hr) hp
    exact h1.trans (ih.anti fun _ hp => heapReach_fwd_of_leOn h1 (fun _ x => x) hp)

theorem lkHandlesStepC_anti {S S' : BitVec 64 → Prop} {ptrs : List (BitVec 64)}
    {H H' : LkHeapMap} (hsub : ∀ p, S' p → S p) (h : LkHandlesStepC S ptrs H H') :
    LkHandlesStepC S' ptrs H H' := by
  induction h with
  | nil => exact .nil
  | cons hwf hnd hst hwf1 hnd1 _ ih =>
    exact .cons hwf hnd
      (lkDecStepC_anti (fun _ hp => heapReach_monoC (fun _ hr => hr.elim (Or.inl ∘ hsub _) Or.inr)
        hp) hst) hwf1 hnd1 ih

theorem lkHandlesSafe_step_prefix {S : BitVec 64 → Prop} :
    ∀ {xs ys : List (BitVec 64)} {H H' : LkHeapMap},
      LkHandlesSafe H S (xs ++ ys) →
      LkHandlesStepC (fun p => S p ∨ p ∈ ys) xs H H' → LkHandlesSafe H' S ys
  | [], _, _, _, h, hst => by cases hst; exact h
  | o :: rest, ys, H, H', h, hst => by
    cases hst with | @cons _ _ _ H1 _ hwf hnd hstep hwf1 hnd1 hrest =>
    have hEq : (fun p => (S p ∨ p ∈ ys) ∨ p ∈ rest) = (fun p => S p ∨ p ∈ rest ++ ys) := by
      funext p; apply propext; simp only [List.mem_append]
      exact ⟨fun h => by rcases h with (h | h) | h <;> simp [h],
             fun h => by rcases h with h | h | h <;> simp [h]⟩
    have hst' : LkDecStep (withRootsC H S (rest ++ ys)) o H H1 := by
      unfold withRootsC at hstep ⊢; rwa [hEq] at hstep
    exact lkHandlesSafe_step_prefix (lkHandlesSafe_step_tail hwf hnd hwf1 hnd1 h hst') hrest

theorem lkHandlesSafe_cons_scalar {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    {rest : List (BitVec 64)} (hsc : o = 0#64 ∨ isTaggedScalar o = true)
    (h : LkHandlesSafe H S rest) : LkHandlesSafe H S (o :: rest) := by
  intro H0 hwf0 hnd0 hext0
  refine ⟨hsc.elim (fun h0 => h0 ▸ Or.inl rfl) (fun hs => Or.inr (Or.inl hs)),
    fun H' _ _ hst => ?_⟩
  have hReachEq : ∀ q, HeapReach H0 (fun r => r = o) q → q = o := fun q hq => by
    induction hq with
    | root heq => exact heq
    | step _ he ih =>
      subst ih
      rcases he with ⟨_, _, _, ⟨ho0, hns, _⟩, _⟩ | ⟨_, ⟨ho0, hns, _⟩, _⟩
      · rcases hsc with rfl | hs
        · exact (ho0 rfl).elim
        · rw [hns] at hs; cases hs
      · rcases hsc with rfl | hs
        · exact (ho0 rfl).elim
        · rw [hns] at hs; cases hs
  have hExt : LkHeapExt H0 H' := by
    have hall : ∀ p obj, H0 p = some obj → H' p = some obj := fun p obj hp => by
      refine hst.2.2.1 p obj hp fun hr => ?_
      have heq := hReachEq p hr; subst heq
      rcases hsc with rfl | hs
      · exact (hwf0 0#64 obj hp).1 rfl
      · rw [(hwf0 _ obj hp).2] at hs; cases hs
    refine ⟨fun p obj _ hp => ⟨obj, hall p obj hp, rfl, rfl, rfl, rfl⟩,
      fun p obj obj' _ hp hp' hrc => ?_⟩
    rw [hall p obj hp] at hp'; cases hp'; exact hrc
  exact lkHandlesSafe_mono_ext (LkHeapExt.trans hext0 hExt) h

theorem lkHandlesSafe_insert_scalar {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    (hsc : o = 0#64 ∨ isTaggedScalar o = true) :
    ∀ {hs1 hs2 : List (BitVec 64)},
      LkHandlesSafe H S (hs1 ++ hs2) → LkHandlesSafe H S (hs1 ++ o :: hs2)
  | [], _, h => lkHandlesSafe_cons_scalar hsc h
  | x :: rest, hs2, h => by
    intro H0 hwf0 hnd0 hext0
    obtain ⟨hd, htl⟩ := h H0 hwf0 hnd0 hext0
    have hSub : ∀ p, HeapReach H0 (fun q => S q ∨ ∃ y ∈ rest ++ o :: hs2, q = y) p →
        HeapReach H0 (fun q => S q ∨ ∃ y ∈ rest ++ hs2, q = y) p ∨ p = o := by
      intro p hp; induction hp with
      | root hr =>
        rcases hr with hS | ⟨y, hy, rfl⟩
        · exact Or.inl (TwoZoneReach.root (Or.inl hS))
        · simp only [List.mem_append, List.mem_cons] at hy
          rcases hy with h1 | rfl | h2
          · exact Or.inl (TwoZoneReach.root (Or.inr ⟨_, List.mem_append_left _ h1, rfl⟩))
          · exact Or.inr rfl
          · exact Or.inl (TwoZoneReach.root (Or.inr ⟨_, List.mem_append_right _ h2, rfl⟩))
      | step _ he ih =>
        rcases ih with ih1 | rfl
        · exact Or.inl (TwoZoneReach.step ih1 he)
        · rcases he with ⟨_, _, _, ⟨ho0, hns, _⟩, _⟩ | ⟨_, ⟨ho0, hns, _⟩, _⟩ <;>
            rcases hsc with rfl | hs
          · exact (ho0 rfl).elim
          · rw [hns] at hs; cases hs
          · exact (ho0 rfl).elim
          · rw [hns] at hs; cases hs
    have hLeEq : ∀ H',
        LkHeapLeOn (HeapReach H0 (fun q => S q ∨ ∃ y ∈ rest ++ hs2, q = y)) H0 H' →
        LkHeapLeOn (HeapReach H0 (fun q => S q ∨ ∃ y ∈ rest ++ o :: hs2, q = y)) H0 H' := by
      intro H' hle p obj hp ho
      rcases hSub p hp with hp1 | rfl
      · exact hle p obj hp1 ho
      · rcases hsc with rfl | hs
        · exact ((hwf0 0#64 obj ho).1 rfl).elim
        · rw [(hwf0 _ obj ho).2] at hs; cases hs
    have hd' : LkDecDropSafe H0
        (HeapReach H0 (fun q => S q ∨ ∃ y ∈ rest ++ o :: hs2, q = y)) x := by
      rcases hd with rfl | hxs | hsh | ⟨eo, steps, hxo, hlast, hdrop⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hxs)
      · exact Or.inr (Or.inr (Or.inl hsh))
      · exact Or.inr (Or.inr (Or.inr ⟨eo, steps, hxo, hlast,
          UnivTcInferCoreWpRc.lkWorklistDropOomSafe_mono (fun H' hst => ⟨hLeEq H' hst.1, hst.2⟩)
            steps _ _ _ _ _ hdrop⟩))
    refine ⟨hd', fun H' hwf' hnd' hst => ?_⟩
    have hst' : LkDecStep (HeapReach H0 (fun q => S q ∨ ∃ y ∈ rest ++ hs2, q = y)) x H0 H' :=
      lkDecStepC_anti (fun _ hp => heapReach_monoC (fun q hr => by
        rcases hr with h1 | ⟨y, hy, rfl⟩
        · exact Or.inl h1
        · rcases List.mem_append.mp hy with ha | hb
          · exact Or.inr ⟨q, List.mem_append_left _ ha, rfl⟩
          · exact Or.inr ⟨q, List.mem_append_right _ (List.mem_cons_of_mem o hb), rfl⟩) hp) hst
    exact lkHandlesSafe_insert_scalar hsc (htl H' hwf' hnd' hst')

/-- `SF-C2`-aligned owned-handle state tracking local owned list `loc` and optional return `ret`
directly over `UnivTcDefEqDeltaWpBase.LkHandlesSafe`! -/
@[expose] def OwnedStateRetC (S0 : BitVec 64 → Prop) (H0 H : LkHeapMap)
    (loc : List (BitVec 64)) (ret : Option (BitVec 64)) : Prop :=
  LkHeapLeOn S0 H0 H ∧
  (∀ (Sc : BitVec 64 → Prop) (hs : List (BitVec 64)),
    LiveFootprint H0 Sc → (∀ p, Sc p → S0 p) → (∀ x ∈ hs, S0 x) →
    LkHandlesSafe H0 Sc hs → LkHandlesSafe H Sc (loc ++ hs)) ∧
  (∀ r, ret = some r → ∀ (Sc : BitVec 64 → Prop) (hs1 hs2 : List (BitVec 64)),
    LiveFootprint H0 Sc → (∀ p, Sc p → S0 p) → (∀ x ∈ hs1 ++ hs2, S0 x) →
    LkHandlesSafe H0 Sc (hs1 ++ hs2) → LkHandlesSafe H Sc (loc ++ hs1 ++ r :: hs2)) ∧
  (∀ x ∈ loc ++ ret.toList, LkLiveObjAtH H x)

abbrev OwnedStateC (S0 : BitVec 64 → Prop) (H0 H : LkHeapMap) (loc : List (BitVec 64)) : Prop :=
  OwnedStateRetC S0 H0 H loc none

theorem lkDecDropSafe_liveObjAtH {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    (h : LkDecDropSafe H S o) : LkLiveObjAtH H o := by
  rcases h with rfl | hsc | ⟨op, hop, _⟩ | ⟨eo, _, hop, _⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr ⟨op, hop⟩)
  · exact Or.inr (Or.inr ⟨eo, hop⟩)

theorem ownedStateC_refl (S0 : BitVec 64 → Prop) (H0 : LkHeapMap) : OwnedStateC S0 H0 H0 [] :=
  ⟨LkHeapLeOn.refl S0 H0, fun _ _ _ _ _ h => h,
   (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩

theorem ownedStateC_to_borrow {S0 H0 H} (h : OwnedStateC S0 H0 H []) : BorrowStepH S0 H0 H :=
  ⟨h.1, fun Sc hs hfp hSc hhs hSafe => h.2.1 Sc hs hfp hSc hhs hSafe⟩

theorem ownedStateRetC_heapExt {S0 H0 H H' loc ret}
    (h : OwnedStateRetC S0 H0 H loc ret) (hext : LkHeapExt H H') :
    OwnedStateRetC S0 H0 H' loc ret :=
  ⟨h.1.trans hext.1.to_on,
   fun Sc hs hfp hSc hhs hSafe => lkHandlesSafe_mono_ext hext (h.2.1 Sc hs hfp hSc hhs hSafe),
   fun r hr Sc hs1 hs2 hfp hSc hhs hSafe =>
     lkHandlesSafe_mono_ext hext (h.2.2.1 r hr Sc hs1 hs2 hfp hSc hhs hSafe),
   fun x hx => lkLiveObjAtH_mono_on (S := fun _ => True) hext.1.to_on trivial (h.2.2.2 x hx)⟩

theorem ownedStateRetC_borrow {S0 Scur H0 H H' loc ret}
    (h : OwnedStateRetC S0 H0 H loc ret)
    (hS : ∀ p, S0 p → Scur p) (hloc : ∀ x ∈ loc, Scur x) (hret : ∀ r, ret = some r → Scur r)
    (hb : BorrowStepH Scur H H') : OwnedStateRetC S0 H0 H' loc ret := by
  refine ⟨h.1.trans (hb.1.anti hS), fun Sc hs hfp hSc hhs hSafe => ?_,
    fun r hr Sc hs1 hs2 hfp hSc hhs hSafe => ?_, fun x hx => ?_⟩
  · have hfpH := liveFootprint_mono_on hfp (h.1.anti hSc)
    refine hb.2 Sc (loc ++ hs) hfpH (fun _ hp => hS _ (hSc _ hp)) (fun x hx => ?_)
      (h.2.1 Sc hs hfp hSc hhs hSafe)
    exact (List.mem_append.mp hx).elim (hloc x) (fun h2 => hS x (hhs x h2))
  · have hfpH := liveFootprint_mono_on hfp (h.1.anti hSc)
    refine hb.2 Sc _ hfpH (fun _ hp => hS _ (hSc _ hp)) (fun x hx => ?_)
      (h.2.2.1 r hr Sc hs1 hs2 hfp hSc hhs hSafe)
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with (h1 | h2) | rfl | h4
    · exact hloc x h1
    · exact hS x (hhs x (List.mem_append_left _ h2))
    · exact hret _ hr
    · exact hS x (hhs x (List.mem_append_right _ h4))
  · refine lkLiveObjAtH_mono_on hb.1 ?_ (h.2.2.2 x hx)
    rcases List.mem_append.mp hx with h1 | h2
    · exact hloc x h1
    · cases ret with
      | none => cases h2
      | some r => rw [Option.toList_some, List.mem_singleton] at h2; subst h2; exact hret x rfl

theorem ownedStateC_push_fresh {S0 Scur H0 H H' loc1 loc2 r}
    (h : OwnedStateC S0 H0 H (loc1 ++ loc2))
    (hS : ∀ p, S0 p → Scur p) (hloc : ∀ x ∈ loc1 ++ loc2, Scur x)
    (hf : FreshOwnedH H H' Scur r) : OwnedStateC S0 H0 H' (loc1 ++ r :: loc2) := by
  refine ⟨h.1.trans (hf.1.1.anti hS), fun Sc hs hfp hSc hhs hSafe => ?_,
    (fun _ hc => by cases hc), fun x hx => ?_⟩
  · have hfpH := liveFootprint_mono_on hfp (h.1.anti hSc)
    have hPrev : LkHandlesSafe H Sc (loc1 ++ (loc2 ++ hs)) := by
      simpa [List.append_assoc] using h.2.1 Sc hs hfp hSc hhs hSafe
    have hAll : ∀ x ∈ loc1 ++ (loc2 ++ hs), Scur x := fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with h1 | h2 | h3
      · exact hloc x (List.mem_append_left _ h1)
      · exact hloc x (List.mem_append_right _ h2)
      · exact hS x (hhs x h3)
    simpa [List.append_assoc] using hf.2.2 Sc loc1 (loc2 ++ hs) hfpH (fun _ hp => hS _ (hSc _ hp))
      hAll hPrev
  · simp only [Option.toList_none, List.append_nil, List.mem_append, List.mem_cons] at hx
    rcases hx with h1 | rfl | h2
    · exact lkLiveObjAtH_mono_on hf.1.1 (hloc x (List.mem_append_left _ h1))
        (h.2.2.2 x (by simp [h1]))
    · exact lkDecDropSafe_liveObjAtH hf.2.1
    · exact lkLiveObjAtH_mono_on hf.1.1 (hloc x (List.mem_append_right _ h2))
        (h.2.2.2 x (by simp [h2]))

theorem ownedStateC_to_ret {S0 Scur H0 H H' loc r}
    (h : OwnedStateC S0 H0 H loc) (hS : ∀ p, S0 p → Scur p) (hloc : ∀ x ∈ loc, Scur x)
    (hf : FreshOwnedH H H' Scur r) : OwnedStateRetC S0 H0 H' loc (some r) := by
  have hB := ownedStateRetC_borrow h hS hloc (fun _ hc => by cases hc) hf.1
  refine ⟨hB.1, hB.2.1, fun r' hr' Sc hs1 hs2 hfp hSc hhs hSafe => ?_, fun x hx => ?_⟩
  · cases hr'
    have hfpH := liveFootprint_mono_on hfp (h.1.anti hSc)
    have hPrev : LkHandlesSafe H Sc ((loc ++ hs1) ++ hs2) := by
      simpa [List.append_assoc] using h.2.1 Sc (hs1 ++ hs2) hfp hSc hhs hSafe
    have hAll : ∀ x ∈ (loc ++ hs1) ++ hs2, Scur x := fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with (h1 | h2) | h3
      · exact hloc x h1
      · exact hS x (hhs x (List.mem_append_left _ h2))
      · exact hS x (hhs x (List.mem_append_right _ h3))
    simpa [List.append_assoc] using hf.2.2 Sc (loc ++ hs1) hs2 hfpH (fun _ hp => hS _ (hSc _ hp))
      hAll hPrev
  · simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hx
    rcases hx with h1 | rfl
    · exact hB.2.2.2 x (by simp [h1])
    · exact lkDecDropSafe_liveObjAtH hf.2.1

theorem ownedStateRetC_liveFootprint {S0 : BitVec 64 → Prop} {H0 H : LkHeapMap}
    {loc : List (BitVec 64)} {ret : Option (BitVec 64)}
    (hfp0 : LiveFootprint H0 S0) (hnd : LkHeapNoDanglingH H)
    (h : OwnedStateRetC S0 H0 H loc ret) :
    LiveFootprint H (withRootsC H S0 (loc ++ ret.toList)) :=
  liveFootprint_withRootsC hfp0 h.1 hnd h.2.2.2

theorem ownedStateRetC_tail_liveFootprint {S0 : BitVec 64 → Prop} {H0 H : LkHeapMap}
    {o : BitVec 64} {rest : List (BitVec 64)} {ret : Option (BitVec 64)}
    (hfp0 : LiveFootprint H0 S0) (hnd : LkHeapNoDanglingH H)
    (h : OwnedStateRetC S0 H0 H (o :: rest) ret) :
    LiveFootprint H (withRootsC H S0 (rest ++ ret.toList)) :=
  liveFootprint_withRootsC hfp0 h.1 hnd fun x hx =>
    h.2.2.2 x (by simp only [List.cons_append, List.mem_cons]; exact Or.inr hx)

theorem ownedStateRetC_head_dropSafe {S0 H0 H o rest ret}
    (hfp0 : LiveFootprint H0 S0) (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (h : OwnedStateRetC S0 H0 H (o :: rest) ret) :
    LkDecDropSafe H (withRootsC H S0 (rest ++ ret.toList)) o := by
  cases ret with
  | none =>
    have hSafe : LkHandlesSafe H S0 (o :: rest) := by
      simpa using h.2.1 S0 [] hfp0 (fun _ hp => hp) (fun _ hx => by cases hx) trivial
    simpa using lkHandlesSafe_head_dropSafe hwf hnd hSafe
  | some r =>
    have hSafe : LkHandlesSafe H S0 (o :: (rest ++ [r])) := by
      simpa [List.append_assoc] using
        h.2.2.1 r rfl S0 [] [] hfp0 (fun _ hp => hp) (fun _ hx => by cases hx) trivial
    exact lkHandlesSafe_head_dropSafe hwf hnd hSafe

theorem ownedStateRetC_pop_dec {S0 H0 H H' o rest ret}
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (hwf' : LkHeapWf H') (hnd' : LkHeapNoDanglingH H')
    (h : OwnedStateRetC S0 H0 H (o :: rest) ret)
    (hst : LkDecStep (withRootsC H S0 (rest ++ ret.toList)) o H H') :
    OwnedStateRetC S0 H0 H' rest ret := by
  refine ⟨h.1.trans (hst.1.anti fun _ hp => TwoZoneReach.root (Or.inl hp)),
    fun Sc hs hfp hSc hhs hSafe => ?_, fun r hr Sc hs1 hs2 hfp hSc hhs hSafe => ?_,
    fun x hx => lkLiveObjAtH_mono_on hst.1 (withRootsC_mem hx)
      (h.2.2.2 x (by simp only [List.cons_append, List.mem_cons]; exact Or.inr hx))⟩
  · have hPrev : LkHandlesSafe H Sc (o :: (rest ++ hs)) := h.2.1 Sc hs hfp hSc hhs hSafe
    have hst' : LkDecStep (withRootsC H Sc (rest ++ hs)) o H H' :=
      lkDecStepC_anti (fun _ hp => heapReach_monoC (fun p hr => by
        rcases hr with h1 | h2
        · exact Or.inl (hSc p h1)
        · rcases List.mem_append.mp h2 with ha | hb
          · exact Or.inr (List.mem_append_left _ ha)
          · exact Or.inl (hhs p hb)) hp) hst
    exact lkHandlesSafe_step_tail hwf hnd hwf' hnd' hPrev hst'
  · subst hr
    have hPrev : LkHandlesSafe H Sc (o :: (rest ++ hs1 ++ r :: hs2)) := by
      simpa [List.append_assoc] using h.2.2.1 r rfl Sc hs1 hs2 hfp hSc hhs hSafe
    have hst' : LkDecStep (withRootsC H Sc (rest ++ hs1 ++ r :: hs2)) o H H' :=
      lkDecStepC_anti (fun _ hp => heapReach_monoC (fun p hr => by
        rcases hr with h1 | h2
        · exact Or.inl (hSc p h1)
        · simp only [List.mem_append, List.mem_cons, Option.toList] at h2 ⊢
          rcases h2 with (ha | hb) | rfl | hd
          · exact Or.inr (Or.inl ha)
          · exact Or.inl (hhs p (List.mem_append_left _ hb))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl (hhs p (List.mem_append_right _ hd))) hp) hst
    exact lkHandlesSafe_step_tail hwf hnd hwf' hnd' hPrev hst'

theorem ownedStateRetC_prefix_safe {S0 H0 H xs rest ret}
    (hfp0 : LiveFootprint H0 S0) (h : OwnedStateRetC S0 H0 H (xs ++ rest) ret) :
    LkHandlesSafe H (fun p => S0 p ∨ p ∈ rest ++ ret.toList) xs := by
  cases ret with
  | none =>
    have hSafe : LkHandlesSafe H S0 (xs ++ rest) := by
      simpa using h.2.1 S0 [] hfp0 (fun _ hp => hp) (fun _ hx => by cases hx) trivial
    simpa using lkHandlesSafe_split_append hSafe
  | some r =>
    have hSafe : LkHandlesSafe H S0 (xs ++ (rest ++ [r])) := by
      simpa [List.append_assoc] using
        h.2.2.1 r rfl S0 [] [] hfp0 (fun _ hp => hp) (fun _ hx => by cases hx) trivial
    exact lkHandlesSafe_split_append hSafe

theorem ownedStateRetC_pop_prefix {S0 H0 H H' xs rest ret}
    (h : OwnedStateRetC S0 H0 H (xs ++ rest) ret)
    (hst : LkHandlesStepC (fun p => S0 p ∨ p ∈ rest ++ ret.toList) xs H H') :
    OwnedStateRetC S0 H0 H' rest ret := by
  refine ⟨h.1.trans ((lkHandlesStepC_leOn hst).anti fun _ hp => Or.inl hp),
    fun Sc hs hfp hSc hhs hSafe => ?_, fun r hr Sc hs1 hs2 hfp hSc hhs hSafe => ?_,
    fun x hx => lkLiveObjAtH_mono_on (lkHandlesStepC_leOn hst) (Or.inr hx)
      (h.2.2.2 x (by rw [List.append_assoc]; exact List.mem_append_right xs hx))⟩
  · have hPrev : LkHandlesSafe H Sc (xs ++ (rest ++ hs)) := by
      simpa [List.append_assoc] using h.2.1 Sc hs hfp hSc hhs hSafe
    have hst' : LkHandlesStepC (fun p => Sc p ∨ p ∈ rest ++ hs) xs H H' :=
      lkHandlesStepC_anti (fun p hp => by
        rcases hp with h1 | h2
        · exact Or.inl (hSc p h1)
        · rcases List.mem_append.mp h2 with ha | hb
          · exact Or.inr (List.mem_append_left _ ha)
          · exact Or.inl (hhs p hb)) hst
    exact lkHandlesSafe_step_prefix hPrev hst'
  · subst hr
    have hPrev : LkHandlesSafe H Sc (xs ++ (rest ++ hs1 ++ r :: hs2)) := by
      simpa [List.append_assoc] using h.2.2.1 r rfl Sc hs1 hs2 hfp hSc hhs hSafe
    have hst' : LkHandlesStepC (fun p => Sc p ∨ p ∈ rest ++ hs1 ++ r :: hs2) xs H H' :=
      lkHandlesStepC_anti (fun p hp => by
        rcases hp with h1 | h2
        · exact Or.inl (hSc p h1)
        · simp only [List.mem_append, List.mem_cons, Option.toList] at h2 ⊢
          rcases h2 with (ha | hb) | rfl | hd
          · exact Or.inr (Or.inl ha)
          · exact Or.inl (hhs p (List.mem_append_left _ hb))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl (hhs p (List.mem_append_right _ hd))) hst
    exact lkHandlesSafe_step_prefix hPrev hst'

/-- `SF-C2`-aligned consuming-constructor ownership transfer (`lk_expr_mk_{sort,proj}`). -/
@[expose] def ConsumeToOwnedC (H H' : LkHeapMap) (S : BitVec 64 → Prop)
    (consumed : List (BitVec 64)) (r : BitVec 64) : Prop :=
  LkHeapLeOn S H H' ∧
  (∀ (Sc : BitVec 64 → Prop) (hs1 hs2 : List (BitVec 64)),
    LiveFootprint H Sc → (∀ p, Sc p → S p) → (∀ x ∈ hs1 ++ hs2, S x) →
    LkHandlesSafe H Sc (consumed ++ hs1 ++ hs2) →
    LkHandlesSafe H' Sc (hs1 ++ hs2) ∧ LkHandlesSafe H' Sc (hs1 ++ r :: hs2)) ∧
  LkLiveObjAtH H' r

theorem ownedStateC_consume_to_push_at {S0 Scur H0 H H' consumed rest1 rest2 r}
    (h : OwnedStateC S0 H0 H (consumed ++ rest1 ++ rest2))
    (hS : ∀ p, S0 p → Scur p) (hrest : ∀ x ∈ rest1 ++ rest2, Scur x)
    (hc : ConsumeToOwnedC H H' Scur consumed r) : OwnedStateC S0 H0 H' (rest1 ++ r :: rest2) := by
  refine ⟨h.1.trans (hc.1.anti hS), fun Sc hs hfp hSc hhs hSafe => ?_,
    (fun _ heq => by cases heq), fun x hx => ?_⟩
  · have hfpH := liveFootprint_mono_on hfp (h.1.anti hSc)
    have hPrev : LkHandlesSafe H Sc (consumed ++ rest1 ++ (rest2 ++ hs)) := by
      simpa [List.append_assoc] using h.2.1 Sc hs hfp hSc hhs hSafe
    have hAll : ∀ x ∈ rest1 ++ (rest2 ++ hs), Scur x := fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with h1 | h2 | h3
      · exact hrest x (List.mem_append_left _ h1)
      · exact hrest x (List.mem_append_right _ h2)
      · exact hS x (hhs x h3)
    simpa [List.append_assoc] using
      (hc.2.1 Sc rest1 (rest2 ++ hs) hfpH (fun _ hp => hS _ (hSc _ hp)) hAll hPrev).2
  · simp only [Option.toList_none, List.append_nil, List.mem_append, List.mem_cons] at hx
    rcases hx with h1 | rfl | h2
    · exact lkLiveObjAtH_mono_on hc.1 (hrest x (List.mem_append_left _ h1))
        (h.2.2.2 x (by simp [h1]))
    · exact hc.2.2
    · exact lkLiveObjAtH_mono_on hc.1 (hrest x (List.mem_append_right _ h2))
        (h.2.2.2 x (by simp [h2]))

theorem ownedStateC_consume_to_ret {S0 Scur H0 H H' consumed rest r}
    (h : OwnedStateC S0 H0 H (consumed ++ rest))
    (hS : ∀ p, S0 p → Scur p) (hrest : ∀ x ∈ rest, Scur x)
    (hc : ConsumeToOwnedC H H' Scur consumed r) : OwnedStateRetC S0 H0 H' rest (some r) := by
  refine ⟨h.1.trans (hc.1.anti hS), fun Sc hs hfp hSc hhs hSafe => ?_,
    fun r' hr' Sc hs1 hs2 hfp hSc hhs hSafe => ?_, fun x hx => ?_⟩
  · have hfpH := liveFootprint_mono_on hfp (h.1.anti hSc)
    have hPrev : LkHandlesSafe H Sc (consumed ++ [] ++ (rest ++ hs)) := by
      simpa [List.append_assoc] using h.2.1 Sc hs hfp hSc hhs hSafe
    have hAll : ∀ x ∈ ([] : List (BitVec 64)) ++ (rest ++ hs), Scur x := fun x hx => by
      simp only [List.nil_append, List.mem_append] at hx
      exact hx.elim (hrest x) (fun h2 => hS x (hhs x h2))
    simpa using (hc.2.1 Sc [] (rest ++ hs) hfpH (fun _ hp => hS _ (hSc _ hp)) hAll hPrev).1
  · cases hr'
    have hfpH := liveFootprint_mono_on hfp (h.1.anti hSc)
    have hPrev : LkHandlesSafe H Sc (consumed ++ (rest ++ hs1) ++ hs2) := by
      simpa [List.append_assoc] using h.2.1 Sc (hs1 ++ hs2) hfp hSc hhs hSafe
    have hAll : ∀ x ∈ (rest ++ hs1) ++ hs2, Scur x := fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with (h1 | h2) | h3
      · exact hrest x h1
      · exact hS x (hhs x (List.mem_append_left _ h2))
      · exact hS x (hhs x (List.mem_append_right _ h3))
    simpa [List.append_assoc] using
      (hc.2.1 Sc (rest ++ hs1) hs2 hfpH (fun _ hp => hS _ (hSc _ hp)) hAll hPrev).2
  · simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hx
    rcases hx with h1 | rfl
    · exact lkLiveObjAtH_mono_on hc.1 (hrest x h1) (h.2.2.2 x (by simp [h1]))
    · exact hc.2.2

theorem ownedStateRetC_push_scalar {S0 H0 H loc1 loc2 o ret}
    (hsc : o = 0#64 ∨ isTaggedScalar o = true)
    (h : OwnedStateRetC S0 H0 H (loc1 ++ loc2) ret) :
    OwnedStateRetC S0 H0 H (loc1 ++ o :: loc2) ret := by
  refine ⟨h.1, fun Sc hs hfp hSc hhs hSafe => ?_,
    fun r hr Sc hs1 hs2 hfp hSc hhs hSafe => ?_, fun x hx => ?_⟩
  · simpa [List.append_assoc] using lkHandlesSafe_insert_scalar hsc
      (by simpa [List.append_assoc] using h.2.1 Sc hs hfp hSc hhs hSafe)
  · simpa [List.append_assoc] using lkHandlesSafe_insert_scalar hsc
      (by simpa [List.append_assoc] using h.2.2.1 r hr Sc hs1 hs2 hfp hSc hhs hSafe)
  · simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with (h1 | rfl | h2) | h3
    · exact h.2.2.2 x (by simp [h1])
    · exact hsc.elim Or.inl (fun hs => Or.inr (Or.inl hs))
    · exact h.2.2.2 x (by simp [h2])
    · exact h.2.2.2 x (by simp [h3])

theorem ownedStateC_push_scalar {S0 H0 H loc1 loc2 o}
    (hsc : o = 0#64 ∨ isTaggedScalar o = true) (h : OwnedStateC S0 H0 H (loc1 ++ loc2)) :
    OwnedStateC S0 H0 H (loc1 ++ o :: loc2) := ownedStateRetC_push_scalar hsc h

theorem freshOwnedH_to_ownedStateC {S0 H0 H r} (h : FreshOwnedH H0 H S0 r) :
    OwnedStateC S0 H0 H [r] :=
  ⟨h.1.1, fun Sc hs hfp hSc hhs hSafe => h.2.2 Sc [] hs hfp hSc hhs hSafe,
   (fun _ hc => by cases hc),
   fun _ hx => by simp at hx; subst hx; exact lkDecDropSafe_liveObjAtH h.2.1⟩

/-- `SF-C2`-aligned `ScopedLctxCtx` binder-push ownership (`lk_lctx_mk_{c,l}decl_fresh`). -/
@[expose] def LctxPushOwnedC (H H' : LkHeapMap) (S : BitVec 64 → Prop)
    (head fv head' : BitVec 64) : Prop :=
  LkHeapExt H H' ∧
  (∀ (Sc : BitVec 64 → Prop) (hs1 hs2 hs3 : List (BitVec 64)),
    LiveFootprint H Sc → (∀ p, Sc p → S p) → (∀ x ∈ hs1 ++ hs2 ++ hs3, S x) →
    LkHandlesSafe H Sc (hs1 ++ hs2 ++ head :: hs3) →
    LkHandlesSafe H' Sc (hs1 ++ fv :: hs2 ++ head' :: hs3)) ∧
  LkLiveObjAtH H' fv ∧ LkLiveObjAtH H' head'

theorem ownedStateC_lctx_push {S0 Scur H0 H H' loc1 loc2 head fv head'}
    (h : OwnedStateC S0 H0 H (loc1 ++ loc2 ++ [head]))
    (hS : ∀ p, S0 p → Scur p) (hloc : ∀ x ∈ loc1 ++ loc2, Scur x)
    (hp : LctxPushOwnedC H H' Scur head fv head') :
    OwnedStateC S0 H0 H' (loc1 ++ fv :: loc2 ++ [head']) := by
  refine ⟨h.1.trans hp.1.1.to_on, fun Sc hs hfp hSc hhs hSafe => ?_,
    (fun _ hc => by cases hc), fun x hx => ?_⟩
  · have hfpH := liveFootprint_mono_on hfp (h.1.anti hSc)
    have hPrev : LkHandlesSafe H Sc (loc1 ++ loc2 ++ head :: hs) := by
      simpa [List.append_assoc] using h.2.1 Sc hs hfp hSc hhs hSafe
    have hAll : ∀ x ∈ loc1 ++ loc2 ++ hs, Scur x := fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with (h1 | h2) | h3
      · exact hloc x (List.mem_append_left _ h1)
      · exact hloc x (List.mem_append_right _ h2)
      · exact hS x (hhs x h3)
    simpa [List.append_assoc] using hp.2.1 Sc loc1 loc2 hs hfpH (fun _ hx => hS _ (hSc _ hx))
      hAll hPrev
  · simp only [Option.toList_none, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with (h1 | rfl | h2) | rfl
    · exact lkLiveObjAtH_mono_on (S := fun _ => True) hp.1.1.to_on trivial
        (h.2.2.2 x (by simp [h1]))
    · exact hp.2.2.1
    · exact lkLiveObjAtH_mono_on (S := fun _ => True) hp.1.1.to_on trivial
        (h.2.2.2 x (by simp [h2]))
    · exact hp.2.2.2

theorem ownedStateRetC_finish {S0 H0 H r}
    (hfp0 : LiveFootprint H0 S0) (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (h : OwnedStateRetC S0 H0 H [] (some r)) : FreshOwnedH H0 H S0 r := by
  have hSafeR : LkHandlesSafe H S0 [r] := by
    simpa using h.2.2.1 r rfl S0 [] [] hfp0 (fun _ hp => hp) (fun _ hx => by cases hx) trivial
  have hDropR : LkDecDropSafe H S0 r :=
    lkDecDropSafe_anti (fun _ hp => TwoZoneReach.root (Or.inl hp))
      (lkHandlesSafe_head_dropSafe hwf hnd hSafeR)
  exact ⟨⟨h.1, h.2.1⟩, hDropR, fun Sc hs1 hs2 hfp hSc hhs hsSafe => by
    simpa [List.append_assoc] using h.2.2.1 r rfl Sc hs1 hs2 hfp hSc hhs hsSafe⟩

/-! ## 5. Polymorphic-`Frame` 19-Rule `TcLowerDeepInferCastB` & `TcInferCastBLowerExt` -/

/-- Polymorphic-`Frame` 19-rule cyclic callee contract for `lean__tc_infer_type_core`. -/
@[expose] def TcCalleeInferCore19 (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (rt tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (lps : List LkName) (v : Nat → Nat) (ioFix : Option Bool) : Prop :=
  ∀ {H0 S0 Fr0 Δ' e' io' eE' m' Q'}, (∀ b, ioFix = some b → io' = b) →
    invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 e' → LiveExprIn H0 e' eE' →
    (io' = true → lkExprLC eE') → TcInferPreCastB19 InBound bud env oc lkenv lps v Δ' io' eE' →
    (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
      (ok = true → FreshOwnedH H0 H1 S0 r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H1 Δ' eE' r) →
      Q' (ok, r, err, ()) m'') →
    Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q' (fun _ _ _ _ => False)

/-- Polymorphic-`Frame` 19-rule cyclic callee contract for `lk_tc_ensure_sort_core`. -/
@[expose] def TcCalleeEnsureSort19 (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 Δ' e' v' s w m' Q'}, invH H0 Fr0 Δ' lps k m' → LiveFootprint H0 S0 → S0 e' →
    (s = 0#64 ∨ S0 s) →
    denVCastB InBound bud env oc lkenv lps v H0 Δ' e' v' → InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx v' (.sort w) →
    (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
      (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
        ∃ uE u', LiveExprIn H1 r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          InBound (u'.eval v) ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx v' (.sort u') (.sort w)) →
      Q' (r, ()) m'') →
    Γc "lk_tc_ensure_sort_core" t3 t1 (tc, e', s, ()) m' Q' (fun _ _ _ _ => False)

/-- Polymorphic-`Frame` 19-rule cyclic callee contract for `lk_tc_ensure_pi_core`. -/
@[expose] def TcCalleeEnsurePi19 (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 e' v' s w m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 e' →
    (s = 0#64 ∨ S0 s) →
    denVCastB InBound bud env oc lkenv lps v H0 Δ e' v' → InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx v' (.sort w) →
    (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
        ∃ nm domE bodyE bi A B,
          LiveExprIn H1 r (.forallE nm domE bodyE bi) ∧ lkExprLC (.forallE nm domE bodyE bi) ∧
          TrExprCastB InBound bud env oc lkenv lps v Δ (.forallE nm domE bodyE bi) (.forallE A B) ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx v' (.forallE A B) (.sort w)) →
      Q' (r, ()) m'') →
    Γc "lk_tc_ensure_pi_core" t3 t1 (tc, e', s, ()) m' Q' (fun _ _ _ _ => False)

/-- Polymorphic-`Frame` 19-rule cyclic callee contract for `lk_tc_whnf`. -/
@[expose] def TcCalleeLkWhnf19 (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 x x' T m' Q'}, invH H0 Fr0 Δ lps k m' → LiveFootprint H0 S0 → S0 x →
    denVCastB InBound bud env oc lkenv lps v H0 Δ x x' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
    (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
      (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
        ∃ r', denVCastB InBound bud env oc lkenv lps v H1 Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
      Q' (r, ()) m'') →
    Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False)

/-- Polymorphic-`Frame` 19-rule cyclic callee contract for `lk_tc_is_def_eq`. -/
@[expose] def TcCalleeLkIsDefEq19 (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (lps : List LkName) (v : Nat → Nat) : Prop :=
  ∀ {H0 S0 Fr0 Δ' t s tE sE t' s' T m' Q'}, invH H0 Fr0 Δ' lps k m' →
    LiveFootprint H0 S0 → S0 t → S0 s → LiveExprIn H0 t tE → LiveExprIn H0 s sE →
    lkExprLC tE → lkExprLC sE →
    TrExprCastB InBound bud env oc lkenv lps v Δ' tE t' →
    TrExprCastB InBound bud env oc lkenv lps v Δ' sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ' tE sE t' s' T →
    (∀ res H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ' lps k m'' →
      (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx t' s' T) →
      Q' (res, ()) m'') →
    Γc "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m' Q' (fun _ _ _ _ => False)

/-- **Pure 19-Rule `8/8` `Infer` + `instantiate1` Partition of `TcLowerDeepInvH` (`SF-D4a`)**:
polymorphic in `(Frame : Type)`, backed by `SF-C2`'s exact `LiveFootprint`/`BorrowStepH`/
`FreshOwnedH` RC algebra, 19-rule `IsDefEqCastB`, 19-rule `TrExprCastB` (eliminating
`sf_trExprS_letE_proj_13rule_obstruction`), and `LkExprLevelsBound` + `LkExprSortBound` — with
**ZERO** `SfCastB13Bridge` and **ZERO** 13-rule `VEnv.IsDefEq`! -/
structure TcLowerDeepInferCastB (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  infer_const_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e nm ls io m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → LiveExprIn H e (.const nm ls) →
    TcInferPreCastB19 InBound bud env oc lkenv lps v Δ io (.const nm ls) →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ (.const nm ls) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferConstantSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  infer_lambda_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e0 io nm dom body bi m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e0 → LiveExprIn H e0 (.lam nm dom body bi) →
    lkExprLC (.lam nm dom body bi) →
    TcInferPreCastB19 InBound bud env oc lkenv lps v Δ io (.lam nm dom body bi) →
    TcCalleeInferCore19 Frame InBound bud env oc lkenv rt tc invH Γc k lps v none →
    TcCalleeEnsureSort19 Frame InBound bud env oc lkenv tc invH Γc k lps v →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ (.lam nm dom body bi) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferLambdaSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_pi_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e0 io nm dom body bi m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e0 → LiveExprIn H e0 (.forallE nm dom body bi) →
    lkExprLC (.forallE nm dom body bi) →
    TcInferPreCastB19 InBound bud env oc lkenv lps v Δ io (.forallE nm dom body bi) →
    TcCalleeInferCore19 Frame InBound bud env oc lkenv rt tc invH Γc k lps v none →
    TcCalleeEnsureSort19 Frame InBound bud env oc lkenv tc invH Γc k lps v →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ (.forallE nm dom body bi) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferPiSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_app_io_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e fE aE m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → LiveExprIn H e (.app fE aE) → lkExprLC (.app fE aE) →
    TcInferPreCastB19 InBound bud env oc lkenv lps v Δ true (.app fE aE) →
    TcCalleeInferCore19 Frame InBound bud env oc lkenv rt tc invH Γc k lps v (some true) →
    TcCalleeEnsurePi19 Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ (.app fE aE) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferAppSpec Γc (rt, tc, e, true, ()) m Q (fun _ _ _ _ => False)
  infer_let_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e0 io nm ty val body nd m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e0 → LiveExprIn H e0 (.letE nm ty val body nd) →
    lkExprLC (.letE nm ty val body nd) →
    TcInferPreCastB19 InBound bud env oc lkenv lps v Δ io (.letE nm ty val body nd) →
    TcCalleeInferCore19 Frame InBound bud env oc lkenv rt tc invH Γc k lps v none →
    TcCalleeEnsureSort19 Frame InBound bud env oc lkenv tc invH Γc k lps v →
    TcCalleeLkIsDefEq19 Frame InBound bud env oc lkenv tc invH Γc k lps v →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ (.letE nm ty val body nd) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferLetSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_proj_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S Fr k Δ lps e io sn idx pe m Q}, okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → S e → LiveExprIn H e (.proj sn idx pe) → lkExprLC (.proj sn idx pe) →
    TcInferPreCastB19 InBound bud env oc lkenv lps v Δ io (.proj sn idx pe) →
    TcCalleeInferCore19 Frame InBound bud env oc lkenv rt tc invH Γc k lps v none →
    TcCalleeLkWhnf19 Frame InBound bud env oc lkenv tc invH Γc k Δ lps v →
    (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ (.proj sn idx pe) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferProjSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  inst1_app_sound : ∀ H S Fr Δ lps k fb arg nm domE bodyE bi fE aE f' a' A' A2' B' uPi u m
    (Q : Post t1), okV lps → invH H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H fb bodyE → LiveExprIn H arg aE →
    lkExprLC (.forallE nm domE bodyE bi) → lkExprLC aE →
    TrExprCastB InBound bud env oc lkenv lps v Δ (.forallE nm domE bodyE bi) (.forallE A' B') →
    TrExprCastB InBound bud env oc lkenv lps v Δ fE f' →
    TrExprCastB InBound bud env oc lkenv lps v Δ aE a' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx f' (.forallE A' B') →
    InBound (uPi.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.forallE A' B') (.sort uPi) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' A2' → InBound (u.eval v) →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A2' A' (.sort u) →
    (∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (res ≠ 0#64 → FreshOwnedH H H' S res ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ (.app fE aE) res) →
      Q (res, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, fb, arg, ()) m Q (fun _ _ _ _ => False)
  inst1_let_sound : ∀ H S Fr Δ lps k lb lv nm ty val body nd e' A m (Q : Post t1),
    okV lps → invH H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H lb body → LiveExprIn H lv val → lkExprLC (.letE nm ty val body nd) →
    TrExprCastB InBound bud env oc lkenv lps v Δ (.letE nm ty val body nd) e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (res ≠ 0#64 → FreshOwnedH H H' S res ∧
        ∃ r', denVCastB InBound bud env oc lkenv lps v H' Δ res r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (res, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, lb, lv, ()) m Q (fun _ _ _ _ => False)

/-- Polymorphic-`Frame`, `SF-C2`-RC-aligned, literal-`LiveExprIn` lower-layer acyclic extern
contract for all `8/8` 19-rule `Infer` + `instantiate1` WPs. -/
structure TcInferCastBLowerExt (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) where
  envP : BitVec 64
  -- Polymorphic `Frame` operations for scratch-vector `AllocMap`, `lctx.head`, & spatial framing
  extOf  : Frame → AllocMap
  headOf : Frame → BitVec 64
  frUpd  : Frame → AllocMap → BitVec 64 → (Mem 64 → Prop) → Frame
  invH_frUpd_id : ∀ {H Fr Δ lps k m},
    invH H (frUpd Fr (extOf Fr) (headOf Fr) emp) Δ lps k m ↔ invH H Fr Δ lps k m
  invH_frUpd_sep : ∀ {H Fr ext head P Δ lps k m},
    invH H (frUpd Fr ext head P) Δ lps k m ↔ (invH H (frUpd Fr ext head emp) Δ lps k ⋆ P) m
  invH_frUpd_congr : ∀ {H Fr ext head P Q Δ lps k m}, (∀ m', P m' → Q m') →
    invH H (frUpd Fr ext head P) Δ lps k m → invH H (frUpd Fr ext head Q) Δ lps k m
  -- Heap / AST invariants
  invH_wf : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m →
    LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkLiveObjAtH H (headOf Fr)
  invH_frUpd_head_live : ∀ {H Fr ext head P Δ lps k m},
    invH H (frUpd Fr ext head P) Δ lps k m → LkLiveObjAtH H head
  invH_appNumArgs_lt : ∀ {H Fr Δ lps k m p e}, invH H Fr Δ lps k m →
    LiveExprIn H p e → lkExprAppNumArgs e < 2 ^ 61
  invH_cinfo_levels_wf : ∀ {H Fr Δ lps k m ci cinfo}, invH H Fr Δ lps k m →
    LiveCInfoIn H ci cinfo →
    lkExprLevelsReduced cinfo.toConstantVal.type ∧
    lkExprLevelsDepthLt cinfo.toConstantVal.type (2 ^ 63)
  invH_lvls_offset_lt : ∀ {H Fr Δ lps k m lsP lvls}, invH H Fr Δ lps k m →
    LiveLevelsIn H lsP lvls → ∀ u ∈ lvls, u.getOffset < 2 ^ 63
  -- Pinned structural cells & `ScopedLctxCtx` save/restore
  inv_ptrs : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m →
    (∃ R1, (cell64 tc st ⋆ R1) m) ∧
    (∃ R2, (cell64 st rt ⋆ R2) m) ∧
    (∃ R3, (cell64 (st + 8#64) pool ⋆ R3) m) ∧
    (∃ R4, (cell64 (st + 16#64) envP ⋆ R4) m) ∧
    (∃ ds R5, (cell (t := i32) (tc + 32#64) ds ⋆ R5) m) ∧
    (∃ err R6, (cell (t := i32) (tc + 72#64) err ⋆ R6) m)
  inv_lctx_save : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m →
    let sh := headOf Fr
    LkLiveObjAtH H sh ∧
    ∃ sn R, (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R) m ∧
      ∀ H' ext' head' P' Δ' k' m' (S : BitVec 64 → Prop),
        HeapClosed H S → S sh → LkHeapLeOn S H H' →
        invH H' (frUpd Fr ext' head' P') Δ' lps k' m' →
        LkLiveObjAtH H' head' ∧
        ∃ oldN R', (cell64 (tc + 8#64) head' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' (frUpd Fr ext' sh P') Δ lps k' m''
  -- Exact RC & diagnostics externs (`SF-C2`-aligned `BorrowStepH`/`FreshOwnedH`/`LkDecDropSafe`)
  inc_ok : ∀ H S Fr Δ lps k o m (Q : Post []), invH H Fr Δ lps k m →
    LiveFootprint H S → LkLiveObjAtH H o →
    (∀ H' m', BorrowStepH S H H' → FreshOwnedH H H' S o → invH H' Fr Δ lps k m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_ok : ∀ H S Fr Δ lps k o m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LkDecDropSafe H S o →
    (∀ r H' m', LkDecStep S o H H' → invH H' Fr Δ lps k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  setErr_ok : ∀ H Fr Δ lps k c e1 e2 nm m (Q : Post []), invH H Fr Δ lps k m →
    LkLiveObjAtH H e1 → LkLiveObjAtH H e2 → LkLiveObjAtH H nm →
    (∀ H' m', LkHeapExt H H' → invH H' Fr Δ lps k m' → Q () m') →
    Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  -- Read-only AST/List/Env/ConstInfo/InductVal/Nat/Level externs (literal `Live*In`!)
  tag_ok : ∀ H Fr Δ lps k e eE m (Q : Post [i32]), invH H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ t m', invH H Fr Δ lps k m' →
      (t = 6#32 → ∃ nm d b bi, eE = .lam nm d b bi) →
      (t = 7#32 → ∃ nm d b bi, eE = .forallE nm d b bi) →
      (t = 8#32 → ∃ nm ty val b nd, eE = .letE nm ty val b nd) →
      (t = 4#32 → ∃ nm us, eE = .const nm us) →
      (∀ nm d b bi, eE = .lam nm d b bi → t = 6#32) →
      (∀ nm d b bi, eE = .forallE nm d b bi → t = 7#32) →
      (∀ nm ty val b nd, eE = .letE nm ty val b nd → t = 8#32) → Q (t, ()) m') →
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  ctorGet_ok : ∀ H Fr Δ lps k o eE idx m (Q : Post t1), invH H Fr Δ lps k m →
    LiveExprIn H o eE → UnivTcInferCoreWpRc.CtorGetValid eE idx →
    (∀ val m', invH H Fr Δ lps k m' →
      (∀ S, HeapClosed H S → S o → S val) →
      (idx = 0#32 → ∀ uE, eE = .sort uE → LiveLevelIn H val uE) →
      (idx = 0#32 → ∀ nm ls, eE = .const nm ls → LiveNameIn H val nm) →
      (idx = 1#32 → ∀ nm ls, eE = .const nm ls → LiveLevelsIn H val ls) →
      (idx = 0#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveNameIn H val nm) →
      (idx = 1#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveExprIn H val d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveExprIn H val b) →
      (idx = 0#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveNameIn H val nm) →
      (idx = 1#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H val d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H val b) →
      (idx = 0#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveNameIn H val nm) →
      (idx = 1#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveExprIn H val ty) →
      (idx = 2#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveExprIn H val ve) →
      (idx = 3#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveExprIn H val b) →
      (idx = 0#32 → ∀ sn i pe, eE = .proj sn i pe → LiveNameIn H val sn) →
      (idx = 1#32 → ∀ sn i pe, eE = .proj sn i pe → LiveNatIn H val i) →
      (idx = 2#32 → ∀ sn i pe, eE = .proj sn i pe → LiveExprIn H val pe) → Q (val, ()) m') →
    Γext "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q (fun _ _ _ _ => False)
  binderInfo_ok : ∀ H Fr Δ lps k e eE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveExprIn H e eE →
    ((∃ nm d b bi, eE = .lam nm d b bi) ∨ (∃ nm d b bi, eE = .forallE nm d b bi)) →
    (∀ bi m', invH H Fr Δ lps k m' →
      (∀ nm d b b0, eE = .lam nm d b b0 → bi = b0.toU8.setWidth 32) →
      (∀ nm d b b0, eE = .forallE nm d b b0 → bi = b0.toU8.setWidth 32) → Q (bi, ()) m') →
    Γext "lk_expr_binder_info" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  hasLooseBvars_ok : ∀ H Fr Δ lps k e eE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ r m', invH H Fr Δ lps k m' → (r = 0#32 → lkExprLC eE) → Q (r, ()) m') →
    Γext "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  listLen_ok : ∀ H Fr Δ lps k p m (Q : Post t1), invH H Fr Δ lps k m →
    ((∃ xs, LiveLpsIn H p xs) ∨ (∃ us, LiveLevelsIn H p us)) →
    (∀ n m', invH H Fr Δ lps k m' →
      (∀ xs, LiveLpsIn H p xs → n.toNat = xs.length) →
      (∀ us, LiveLevelsIn H p us → n.toNat = us.length) → Q (n, ()) m') →
    Γext "lk_list_length" t1 t1 (p, ()) m Q (fun _ _ _ _ => False)
  listHead_ok : ∀ H Fr Δ lps k p m (Q : Post t1), invH H Fr Δ lps k m →
    ((∃ u us, LiveLevelsIn H p (u :: us)) ∨ (∃ nm nms, LiveLpsIn H p (nm :: nms))) →
    (∀ hd m', invH H Fr Δ lps k m' →
      (∀ u us, LiveLevelsIn H p (u :: us) → LiveLevelIn H hd u) →
      (∀ nm nms, LiveLpsIn H p (nm :: nms) → LiveNameIn H hd nm) → Q (hd, ()) m') →
    Γext "lk_list_head" t1 t1 (p, ()) m Q (fun _ _ _ _ => False)
  listTail_ok : ∀ H Fr Δ lps k p u us m (Q : Post t1), invH H Fr Δ lps k m →
    LiveLevelsIn H p (u :: us) →
    (∀ tl m', invH H Fr Δ lps k m' → LiveLevelsIn H tl us → Q (tl, ()) m') →
    Γext "lk_list_tail" t1 t1 (p, ()) m Q (fun _ _ _ _ => False)
  checkLevel_ok : ∀ H Fr Δ lps k u uE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveLevelIn H u uE →
    (∀ r H' m', LkHeapExt H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') → Q (r, ()) m') →
    Γext "lk_tc_check_level" t2 [i32] (tc, u, ()) m Q (fun _ _ _ _ => False)
  nameEq_ok : ∀ H Fr Δ lps k a b na nb m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveNameIn H a na → LiveNameIn H b nb →
    (∀ r m', invH H Fr Δ lps k m' → (r ≠ 0#32 → na = nb) → Q (r, ()) m') →
    Γext "lk_name_eq" t3 [i32] (pool, a, b, ()) m Q (fun _ _ _ _ => False)
  envFind_ok : ∀ H Fr Δ lps k nmP nm m (Q : Post t1), invH H Fr Δ lps k m →
    envP ≠ 0#64 → LiveNameIn H nmP nm →
    (∀ ci H' m', LkHeapExt H H' → invH H' Fr Δ lps k m' →
      (ci ≠ 0#64 → ∃ cinfo, LiveCInfoIn H' ci cinfo ∧ lkenv.find? nm = some cinfo) →
      Q (ci, ()) m') →
    Γext "lk_env_find_rt" t4 t1 (rt, pool, envP, nmP, ()) m Q (fun _ _ _ _ => False)
  cinfoLparams_ok : ∀ H Fr Δ lps k ci cinfo m (Q : Post t1), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cinfo →
    (∀ ps m', invH H Fr Δ lps k m' → LiveLpsIn H ps cinfo.toConstantVal.levelParams →
      Q (ps, ()) m') →
    Γext "lk_cinfo_lparams" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoType_ok : ∀ H Fr Δ lps k ci cinfo m (Q : Post t1), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cinfo →
    (∀ ty m', invH H Fr Δ lps k m' → LiveExprIn H ty cinfo.toConstantVal.type → Q (ty, ()) m') →
    Γext "lk_cinfo_type" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsUnsafe_ok : ∀ H Fr Δ lps k ci cinfo m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cinfo → (∀ r m', invH H Fr Δ lps k m' → Q (r, ()) m') →
    Γext "lk_cinfo_is_unsafe" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsDefn_ok : ∀ H Fr Δ lps k ci cinfo m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cinfo →
    (∀ r m', invH H Fr Δ lps k m' → (r ≠ 0#32 → ∃ dv, cinfo = .defnInfo dv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_defn" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsInduct_ok : ∀ H Fr Δ lps k ci cinfo m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cinfo →
    (∀ r m', invH H Fr Δ lps k m' → (r ≠ 0#32 → ∃ iv, cinfo = .inductInfo iv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_induct" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoVal_ok : ∀ H Fr Δ lps k ci cinfo m (Q : Post t1), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cinfo →
    (∀ val m', invH H Fr Δ lps k m' →
      (∀ iv, cinfo = .inductInfo iv → iv.Realizes H LkPersistMap.empty val) →
      (∀ dv, cinfo = .defnInfo dv → dv.Realizes H LkPersistMap.empty val) → Q (val, ()) m') →
    Γext "lk_cinfo_val" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  defnValSafety_ok : ∀ H Fr Δ lps k dv (dval : LkDefinitionVal) m (Q : Post [i32]),
    invH H Fr Δ lps k m → dval.Realizes H LkPersistMap.empty dv →
    (∀ r m', invH H Fr Δ lps k m' → Q (r, ()) m') →
    Γext "lk_defn_val_safety" t1 [i32] (dv, ()) m Q (fun _ _ _ _ => False)
  indHasProjs_ok : ∀ H Fr Δ lps k ivP (iv : LkInductiveVal) m (Q : Post [i32]),
    invH H Fr Δ lps k m → iv.Realizes H LkPersistMap.empty ivP →
    (∀ r m', invH H Fr Δ lps k m' → (r ≠ 0#32 → iv.hasProjections = true) → Q (r, ()) m') →
    Γext "lk_induct_val_has_projections" t1 [i32] (ivP, ()) m Q (fun _ _ _ _ => False)
  indNparams_ok : ∀ H Fr Δ lps k ivP (iv : LkInductiveVal) m (Q : Post t1),
    invH H Fr Δ lps k m → iv.Realizes H LkPersistMap.empty ivP →
    (∀ np m', invH H Fr Δ lps k m' →
      ((np &&& 1#64) ≠ 0#64 → (np >>> 1#64).toNat = iv.numParams) → Q (np, ()) m') →
    Γext "lk_induct_val_nparams" t1 t1 (ivP, ()) m Q (fun _ _ _ _ => False)
  indCtors_ok : ∀ H Fr Δ lps k ivP (iv : LkInductiveVal) m (Q : Post t1),
    invH H Fr Δ lps k m → iv.Realizes H LkPersistMap.empty ivP →
    (∀ cs m', invH H Fr Δ lps k m' → LiveLpsIn H cs iv.ctors → Q (cs, ()) m') →
    Γext "lk_induct_val_ctors" t1 t1 (ivP, ()) m Q (fun _ _ _ _ => False)
  toProjIdx_ok : ∀ H Fr Δ lps k idxNat n m (Q : Post t1), invH H Fr Δ lps k m →
    LiveNatIn H idxNat n →
    (∀ idx m', invH H Fr Δ lps k m' →
      (idx ≠ 0xFFFFFFFFFFFFFFFF#64 → idx.toNat = n ∧ idx.toNat < 2 ^ 63) → Q (idx, ()) m') →
    Γext "lk_tc_to_proj_idx" t1 t1 (idxNat, ()) m Q (fun _ _ _ _ => False)
  box_ok : ∀ H Fr Δ lps k i m (Q : Post t1), invH H Fr Δ lps k m → i.toNat < 2 ^ 63 →
    (∀ b m', invH H Fr Δ lps k m' → LiveNatIn H b i.toNat → isTaggedScalar b = true →
      Q (b, ()) m') →
    Γext "lk_box" t1 t1 (i, ()) m Q (fun _ _ _ _ => False)
  -- Consuming & allocating Expr/Level constructors (literal `LiveExprIn` / `LiveLevelIn`!)
  mkProj_ok : ∀ H S Fr Δ lps k snP bi peP sn idx peE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveNameIn H snP sn → LiveNatIn H bi idx → LiveExprIn H peP peE →
    LkHandlesSafe H S [snP, bi, peP] →
    (∀ r H' m', invH H' Fr Δ lps k m' →
      (r = 0#64 → LkHandlesStepC S [snP, bi, peP] H H') →
      (r ≠ 0#64 → ConsumeToOwnedC H H' (HeapReach H S) [snP, bi, peP] r ∧
        LiveExprIn H' r (.proj sn idx peE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_proj" t4 t1 (rt, snP, bi, peP, ()) m Q (fun _ _ _ _ => False)
  mkSort_ok : ∀ H S Fr Δ lps k u uE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveLevelIn H u uE → uE.DepthBounded → LkDecDropSafe H S u →
    (∀ r H' m', invH H' Fr Δ lps k m' →
      (r = 0#64 → LkDecStep S u H H') →
      (r ≠ 0#64 → ConsumeToOwnedC H H' S [u] r ∧ LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_sort" t2 t1 (rt, u, ()) m Q (fun _ _ _ _ => False)
  levelMkIMax_ok : ∀ H S Fr Δ lps k uP vP uE vE u' v' m (Q : Post t1),
    LiveFootprint H S → invH H Fr Δ lps k m →
    LiveLevelIn H uP uE → LiveLevelIn H vP vE →
    uE.DepthBounded → vE.DepthBounded →
    lkLevelToVLevel lps uE = some u' → lkLevelToVLevel lps vE = some v' →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ wE w', LiveLevelIn H' r wE ∧ wE.DepthBounded ∧ lkLevelToVLevel lps wE = some w' ∧
          ∀ ρ, wE.eval ρ = (LkLevel.imax uE vE).eval ρ) → Q (r, ()) m') →
    Γext "lk_level_mk_imax" t4 t1 (rt, pool, uP, vP, ()) m Q (fun _ _ _ _ => False)
  instLParams_ok : ∀ H S Fr Δ lps k cty ps ls eE psN lvls us' m (Q : Post t1),
    LiveFootprint H S → invH H Fr Δ lps k m →
    LiveExprIn H cty eE → LiveLpsIn H ps psN → LiveLevelsIn H ls lvls →
    lkLevelsToVLevels lps lvls = some us' → lkExprLevelsReduced eE →
    lkExprLevelsDepthLt eE (2 ^ 63) → (∀ u ∈ lvls, u.getOffset < 2 ^ 63) →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiateLParamsPure psN lvls)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_lparams" t5 t1 (rt, pool, cty, ps, ls, ()) m Q (fun _ _ _ _ => False)
  inst1_ok : ∀ H S Fr Δ lps k bP aP bE aE m (Q : Post t1),
    LiveFootprint H S → invH H Fr Δ lps k m → LiveExprIn H bP bE → LiveExprIn H aP aE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (bE.instantiatePure 0 [aE] false)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, bP, aP, ()) m Q (fun _ _ _ _ => False)
  instRev_ok : ∀ H S Fr ext head P Δ lps k eP eE data sz cap capB ptrs es (j len : BitVec 64) m
      (Q : Post t1),
    LiveFootprint H S →
    invH H (frUpd Fr ext head (u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m →
    LiveExprIn H eP eE → ListRel (LiveExprIn H) ptrs es → j.toNat + len.toNat ≤ ptrs.length →
    (∀ r H' m', BorrowStepH S H H' →
      invH H' (frUpd Fr ext head (u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiatePure 0 ((es.drop j.toNat).take len.toNat) true)) →
      Q (r, ()) m') →
    Γext "lk_expr_instantiate_rev" t4 t1 (rt, eP, len, data + j * 8#64, ()) m Q
      (fun _ _ _ _ => False)
  cheapBeta_ok : ∀ H S Fr Δ lps k r0 r0E r0' uR m (Q : Post t1),
    LiveFootprint H S → invH H Fr Δ lps k m →
    LiveExprIn H r0 r0E → lkExprLC r0E → lkExprAppNumArgs r0E < 2 ^ 61 →
    TrExprCastB InBound bud env oc lkenv lps v Δ r0E r0' →
    InBound (uR.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx r0' (.sort uR) →
    (∀ r1 H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r1 ≠ 0#64 → FreshOwnedH H H' S r1 ∧
        ∃ r1E r1', LiveExprIn H' r1 r1E ∧ lkExprLC r1E ∧
          TrExprCastB InBound bud env oc lkenv lps v Δ r1E r1' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx r0' r1' (.sort uR)) →
      Q (r1, ()) m') →
    Γext "lk_expr_cheap_beta_reduce" t2 t1 (rt, r0, ()) m Q (fun _ _ _ _ => False)
  -- LocalCtx fresh-decl (`LctxPushOwnedC`) & `lk_lctx_mk_pi`
  mkCdeclFresh_ok : ∀ H S Fr ext head P Δ lps k bnP dP biW nm dE (bi : LkBinderInfo) A' uA
      avoidP avoid m (Q : Post t1),
    LiveFootprint H S → invH H (frUpd Fr ext head P) Δ lps k m →
    LiveNameIn H bnP nm → LiveExprIn H dP dE → biW = bi.toU8.setWidth 32 →
    TrExprCastB InBound bud env oc lkenv lps v Δ dE A' → InBound (uA.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx A' (.sort uA) →
    LiveExprIn H avoidP avoid →
    (∀ fv H' m',
      (fv = 0#64 → BorrowStepH S H H' ∧ invH H' (frUpd Fr ext head P) Δ lps k m') →
      (fv ≠ 0#64 → ∃ fid head' dp idxp fidp unp typ idx,
        LctxPushOwnedC H H' S head fv head' ∧
        invH H' (frUpd Fr ext head' P) (Δ.pushLam (some fid) A') lps k m' ∧
        LkTwoZoneCtor H' LkPersistMap.empty head' 0 [dp, head] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H' LkPersistMap.empty dp 0 [idxp, fidp, unp, typ] [bi.toU8.toNat.toUInt8] ∧
        LiveNatIn H' idxp idx ∧ LiveNameIn H' fidp fid ∧ LiveNameIn H' unp nm ∧
        LiveExprIn H' typ dE ∧ LiveExprIn H' fv (.fvar fid) ∧ lkExprNoFVar fid avoid ∧
        (∀ entry ∈ Δ.entries, entry.1 ≠ some fid)) → Q (fv, ()) m') →
    Γext "lk_lctx_mk_cdecl_fresh" inferT5i t1 (rt, tc + 8#64, st + 24#64, bnP, dP, biW, ()) m Q
      (fun _ _ _ _ => False)
  mkLdeclFresh_ok : ∀ H S Fr ext head P Δ lps k lnP tyP valP nm tyE valE ty' val' uTy
      avoidP avoid m (Q : Post t1),
    LiveFootprint H S → invH H (frUpd Fr ext head P) Δ lps k m →
    LiveNameIn H lnP nm → LiveExprIn H tyP tyE → LiveExprIn H valP valE →
    TrExprCastB InBound bud env oc lkenv lps v Δ tyE ty' →
    TrExprCastB InBound bud env oc lkenv lps v Δ valE val' →
    InBound (uTy.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort uTy) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx val' ty' →
    LiveExprIn H avoidP avoid →
    (∀ fv H' m',
      (fv = 0#64 → BorrowStepH S H H' ∧ invH H' (frUpd Fr ext head P) Δ lps k m') →
      (fv ≠ 0#64 → ∃ fid head' dp idxp fidp unp typ valp idx,
        LctxPushOwnedC H H' S head fv head' ∧
        invH H' (frUpd Fr ext head' P) (Δ.pushLet (some fid) ty' val') lps k m' ∧
        LkTwoZoneCtor H' LkPersistMap.empty head' 0 [dp, head] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H' LkPersistMap.empty dp 1 [idxp, fidp, unp, typ, valp] [] ∧
        LiveNatIn H' idxp idx ∧ LiveNameIn H' fidp fid ∧ LiveNameIn H' unp nm ∧
        LiveExprIn H' typ tyE ∧ LiveExprIn H' valp valE ∧
        LiveExprIn H' fv (.fvar fid) ∧ lkExprNoFVar fid avoid ∧
        (∀ entry ∈ Δ.entries, entry.1 ≠ some fid)) → Q (fv, ()) m') →
    Γext "lk_lctx_mk_ldecl_fresh" inferT6 t1 (rt, tc + 8#64, st + 24#64, lnP, tyP, valP, ()) m Q
      (fun _ _ _ _ => False)
  mkPiLam_ok : ∀ H S Fr ext head sh P (Δ0 : VLCtx) lps k fd fs fc fCapB fvPtrs r1 r1E
      (bs : List (LkName × LkName × LkExpr × LkBinderInfo × VExpr)) m (Q : Post t1),
    let bsV := bs.map fun x => (x.1, VLocalDecl.vlam x.2.2.2.2)
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1)
    let bsRec := bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)
    LiveFootprint H S →
    invH H (frUpd Fr ext head (u64VecMem fd fs fc fCapB fvPtrs ⋆ P))
      ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k m →
    LiveLamBindersIn LiveExprIn H sh bsRec head →
    (bs.map Prod.fst).Nodup → (∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1) →
    LiveExprIn H r1 r1E → ListRel (LiveExprIn H) fvPtrs fvs →
    (∀ res H' m', BorrowStepH S H H' →
      invH H' (frUpd Fr ext head (u64VecMem fd fs fc fCapB fvPtrs ⋆ P))
        ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k m' →
      (res ≠ 0#64 → FreshOwnedH H H' S res ∧
        LiveExprIn H' res (lkMkPiLamPure r1E fvs decls (r1E.abstractPure 0 fvs))) →
      Q (res, ()) m') →
    Γext "lk_lctx_mk_pi" inferT5i t1 (rt, tc + 8#64, fs, fd, r1, 0#32, ()) m Q
      (fun _ _ _ _ => False)
  mkPiLet_ok : ∀ H S Fr ext head sh P (Δ0 : VLCtx) lps k fd fs fc fCapB fvPtrs r1 r1E
      (bs : List (LkName × LkName × LkExpr × LkExpr × VExpr × VExpr)) m (Q : Post t1),
    let bsV := bs.map fun x => (x.1, VLocalDecl.vlet x.2.2.2.2.1 x.2.2.2.2.2)
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1)
    let bsRec := bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)
    LiveFootprint H S →
    invH H (frUpd Fr ext head (u64VecMem fd fs fc fCapB fvPtrs ⋆ P))
      ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k m →
    LiveLetBindersIn LiveExprIn H sh bsRec head →
    (bs.map Prod.fst).Nodup → (∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1) →
    LiveExprIn H r1 r1E → ListRel (LiveExprIn H) fvPtrs fvs →
    (∀ res H' m', BorrowStepH S H H' →
      invH H' (frUpd Fr ext head (u64VecMem fd fs fc fCapB fvPtrs ⋆ P))
        ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k m' →
      (res ≠ 0#64 → FreshOwnedH H H' S res ∧
        LiveExprIn H' res (lkMkPiLetPure r1E fvs decls (r1E.abstractPure 0 fvs))) →
      Q (res, ()) m') →
    Γext "lk_lctx_mk_pi" inferT5i t1 (rt, tc + 8#64, fs, fd, r1, 1#32, ()) m Q
      (fun _ _ _ _ => False)
  validateFvars_ok : ∀ H Fr ext head P Δ lps k fd fs fc fCapB fvPtrs fvs m (Q : Post [i32]),
    invH H (frUpd Fr ext head (u64VecMem fd fs fc fCapB fvPtrs ⋆ P)) Δ lps k m →
    ListRel (LiveExprIn H) fvPtrs fvs →
    (∀ r m', invH H (frUpd Fr ext head (u64VecMem fd fs fc fCapB fvPtrs ⋆ P)) Δ lps k m' →
      Q (r, ()) m') →
    Γext "lk_lctx_validate_fvars" t3 [i32] (tc + 8#64, fs, fd, ()) m Q (fun _ _ _ _ => False)
  -- `MultiHeapInv`-tracked `ScopedObjVec` / `ScopedU64Vec`
  vecNextCap_ok : ∀ H Fr Δ lps k cap want m (Q : Post t1), invH H Fr Δ lps k m →
    (∀ nc m', invH H Fr Δ lps k m' →
      (nc ≠ 0#64 → want.toNat ≤ nc.toNat ∧ nc.toNat * 8 < 2 ^ 64) → Q (nc, ()) m') →
    Γext "lk_tc_vec_next_cap" t2 t1 (cap, want, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_grow_ok : ∀ H Fr extBase head P Δ lps k data sz cap capB ptrs ncap m (Q : Post t1),
    (cap ≠ 0#64 → extBase data = none) →
    invH H (frUpd Fr (allocMapAdd extBase data cap capB) head
      (u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m →
    cap.toNat < ncap.toNat → ncap.toNat * 8 < 2 ^ 64 →
    (∀ raw m',
      (raw = 0#64 → invH H (frUpd Fr (allocMapAdd extBase data cap capB) head
        (u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m') →
      (raw ≠ 0#64 → ∃ newCapB,
        ncap.toNat * 8 ≤ newCapB ∧ newCapB ≤ max capB (allocCap (ncap.toNat * 8)) ∧
        16 ≤ newCapB ∧ newCapB % 16 = 0 ∧ extBase raw = none ∧
        invH H (frUpd Fr (allocMapAdd extBase raw ncap newCapB) head
          (u64VecMem raw sz ncap newCapB ptrs ⋆ P)) Δ lps k m') → Q (raw, ()) m') →
    Γext "lk_tc_u64_vec_alloc" t3 t1 (rt, data, ncap, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_fresh_ok : ∀ H Fr ext head P Δ lps k n m (Q : Post t1),
    invH H (frUpd Fr ext head P) Δ lps k m → n ≠ 0#64 →
    (∀ raw m',
      (raw = 0#64 → invH H (frUpd Fr ext head P) Δ lps k m') →
      (raw ≠ 0#64 → ∃ capB,
        n.toNat ≤ 0x01000000 ∧ raw.toNat % 16 = 0 ∧
        16 ≤ capB ∧ capB % 16 = 0 ∧ n.toNat * 8 ≤ capB ∧ capB ≤ allocCap (n.toNat * 8) ∧
        raw.toNat + capB < 2 ^ 64 ∧ ext raw = none ∧
        invH H (frUpd Fr (allocMapAdd ext raw n capB) head (region raw capB ⋆ P)) Δ lps k m') →
      Q (raw, ()) m') →
    Γext "lk_tc_u64_vec_alloc" t3 t1 (rt, 0#64, n, ()) m Q (fun _ _ _ _ => False)
  u64VecFree_ok : ∀ H Fr extBase head P Δ lps k data sz cap capB ptrs m (Q : Post []),
    (cap ≠ 0#64 → extBase data = none) →
    invH H (frUpd Fr (allocMapAdd extBase data cap capB) head
      (u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m →
    (∀ m', invH H (frUpd Fr extBase head P) Δ lps k m' → Q () m') →
    Γext "lk_tc_u64_vec_free" t2 [] (rt, data, ()) m Q (fun _ _ _ _ => False)
  objVecFree_ok : ∀ H S Fr extBase head P Δ lps k data sz cap capB ptrs m (Q : Post []),
    (cap ≠ 0#64 → extBase data = none) → LkHandlesSafe H S ptrs →
    invH H (frUpd Fr (allocMapAdd extBase data cap capB) head
      (u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m →
    (∀ H' m', LkHandlesStepC S ptrs H H' →
      invH H' (frUpd Fr extBase head P) Δ lps k m' → Q () m') →
    Γext "lk_tc_obj_vec_free" t3 [] (rt, data, sz, ()) m Q (fun _ _ _ _ => False)
  getAppNumArgs_ok : ∀ H Fr Δ lps k e eE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ n m', invH H Fr Δ lps k m' →
      (∃ hdE args, eE = lkApps hdE args ∧ n.toNat = args.length ∧ (∀ f a, hdE ≠ .app f a)) →
      Q (n, ()) m') →
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  fillFwd_ok : ∀ H Fr extBase head P Δ lps k e eE hdE args raw n capB m (Q : Post t1),
    invH H (frUpd Fr (allocMapAdd extBase raw n capB) head (region raw capB ⋆ P)) Δ lps k m →
    LiveExprIn H e eE → eE = lkApps hdE args → n.toNat = args.length → n ≠ 0#64 →
    n.toNat ≤ 0x01000000 → raw ≠ 0#64 → raw.toNat % 16 = 0 →
    16 ≤ capB → capB % 16 = 0 → n.toNat * 8 ≤ capB → raw.toNat + capB < 2 ^ 64 →
    (∀ hd m', (∃ ptrs,
      invH H (frUpd Fr (allocMapAdd extBase raw n capB) head
        (u64VecMem raw n n capB ptrs ⋆ P)) Δ lps k m' ∧
      (∀ S, HeapClosed H S → S e → S hd ∧ ∀ p ∈ ptrs, S p) ∧
      LiveExprIn H hd hdE ∧ ListRel (LiveExprIn H) ptrs args) → Q (hd, ()) m') →
    Γext "lk_tc_u64_vec_fill_fwd" t3 t1 (e, raw, n, ()) m Q (fun _ _ _ _ => False)

/-! ## 6. Reusable Polymorphic-`Frame` CPS Combinators & ListRel Helpers -/

/-- Context-linked heap-reachable `LkExpr` domain induced by `invH`. -/
@[expose] def TcInferCastBLowerExt.domExpr
    {Frame InBound bud env oc lkenv v rt pool st tc invH Γext}
    (_hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (Δ : VLCtx) (eE : LkExpr) : Prop :=
  ∃ H Fr lps k m p, invH H Fr Δ lps k m ∧ LiveExprIn H p eE

theorem liveLevelIn_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelIn H p u) : LkLiveObjAtH H p := by
  cases u with
  | zero => exact Or.inr (Or.inl (by rw [h]; decide))
  | succ _ =>
    rcases h with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | max _ _ | imax _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | param _ | mvar _ =>
    rcases h with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

theorem liveNameIn_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => exact Or.inr (Or.inl (by rw [h]; decide))
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

theorem liveLevelsIn_cons_iff {H : LkHeapMap} {p : BitVec 64} {us : List LkLevel}
    (h : LiveLevelsIn H p us) :
    (p ≠ 0#64 ∧ (p &&& 1#64) = 0#64) ↔ ∃ u rest, us = u :: rest := by
  cases us with
  | nil =>
    have hp : p = 1#64 := h; subst hp
    exact ⟨fun ⟨_, hc⟩ => absurd hc (by decide), fun ⟨_, _, h0⟩ => by cases h0⟩
  | cons u rest =>
    rcases h with ⟨_, _, ⟨hp0, hns, _⟩, _, _⟩
    refine ⟨fun _ => ⟨u, rest, rfl⟩, fun _ => ⟨hp0, ?_⟩⟩
    unfold isTaggedScalar at hns
    simpa [bne_eq_false_iff_eq] using hns

theorem liveLpsIn_cons_iff {H : LkHeapMap} {p : BitVec 64} {xs : List LkName}
    (h : LiveLpsIn H p xs) :
    (¬ (p = 0#64 ∨ (p &&& 1#64) ≠ 0#64)) ↔ ∃ nm rest, xs = nm :: rest := by
  cases xs with
  | nil =>
    have hp : p = 1#64 := h; subst hp
    exact ⟨fun hn => False.elim (hn (Or.inr (by decide))), fun ⟨_, _, h0⟩ => by cases h0⟩
  | cons nm rest =>
    rcases h with ⟨_, _, ⟨hp0, hns, _⟩, _, _⟩
    refine ⟨fun _ => ⟨nm, rest, rfl⟩, fun _ => fun hor => ?_⟩
    rcases hor with rfl | h1
    · exact hp0 rfl
    · unfold isTaggedScalar at hns; exact h1 (by simpa [bne_eq_false_iff_eq] using hns)

theorem listRel_liveExpr_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S) :
    ∀ {ps : List (BitVec 64)} {es : List LkExpr}, (∀ p ∈ ps, S p) →
      ListRel (LiveExprIn H) ps es → ListRel (LiveExprIn H') ps es
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, hS, .cons h1 hr =>
    .cons (liveExprIn_mono_on hle hcl (hS _ List.mem_cons_self) h1)
      (listRel_liveExpr_mono_on hle hcl (fun x hx => hS x (List.mem_cons_of_mem _ hx)) hr)

theorem listRel_liveLevel_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S) :
    ∀ {ps : List (BitVec 64)} {us : List LkLevel}, (∀ p ∈ ps, S p) →
      ListRel (LiveLevelIn H) ps us → ListRel (LiveLevelIn H') ps us
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, hS, .cons h1 hr =>
    .cons (liveLevelIn_mono_on hle hcl (hS _ List.mem_cons_self) h1)
      (listRel_liveLevel_mono_on hle hcl (fun x hx => hS x (List.mem_cons_of_mem _ hx)) hr)

theorem listRel_liveExpr_liveObjAt {H : LkHeapMap} :
    ∀ {ps : List (BitVec 64)} {es : List LkExpr}, ListRel (LiveExprIn H) ps es →
      ∀ p ∈ ps, LkLiveObjAtH H p
  | [], [], .nil, _, hm => by cases hm
  | _ :: _, _ :: _, .cons h1 hr, p, hm =>
    (List.mem_cons.mp hm).elim (fun h => h ▸ liveExprIn_liveObjAtH h1)
      (listRel_liveExpr_liveObjAt hr p)

theorem listRel_liveLevel_liveObjAt {H : LkHeapMap} :
    ∀ {ps : List (BitVec 64)} {us : List LkLevel}, ListRel (LiveLevelIn H) ps us →
      ∀ p ∈ ps, LkLiveObjAtH H p
  | [], [], .nil, _, hm => by cases hm
  | _ :: _, _ :: _, .cons h1 hr, p, hm =>
    (List.mem_cons.mp hm).elim (fun h => h ▸ liveLevelIn_liveObjAtH h1)
      (listRel_liveLevel_liveObjAt hr p)

theorem castB_rd64 {a v m} {cont : BitVec 64 → Mem 64 → Prop}
    (h : ∃ R, (cell64 a v ⋆ R) m) (hk : cont v m) : mRd64 a cont m :=
  let ⟨R, hR⟩ := h; ⟨v, R, hR, hk⟩

theorem castB_ex_rd32 {a m} {cont : BitVec 32 → Mem 64 → Prop}
    (h : ∃ v R, (cell (t := i32) a v ⋆ R) m) (hk : ∀ v, cont v m) : mRd32 a cont m :=
  let ⟨v, R, hR⟩ := h; ⟨v, R, hR, hk v⟩

theorem castB_tcStPool {Frame InBound bud env oc lkenv v rt pool st tc invH Γext}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    {H Fr k Δ lps m} {cont : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hm : invH H Fr Δ lps k m) (hk : cont st pool m) : mTcStPool tc cont m :=
  castB_rd64 (hl.inv_ptrs hm).1 <| castB_rd64 (hl.inv_ptrs hm).2.2.1 hk

theorem castBFail {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H Fr k Δ lps c e1 e2 nm m} {cont : BitVec 32 → Mem 64 → Prop}
    (hm : invH H Fr Δ lps k m)
    (he1 : LkLiveObjAtH H e1) (he2 : LkLiveObjAtH H e2) (hnm : LkLiveObjAtH H nm)
    (hc : ∀ ec H' m', LkHeapExt H H' → invH H' Fr Δ lps k m' → cont ec m') :
    mTcFail Γc tc c e1 e2 nm cont m := by
  dsimp only [mTcFail]
  ecallC hext hl.setErr_ok H Fr Δ lps k c e1 e2 nm m _ hm he1 he2 hnm fun H' m1 hle hm1 =>
    castB_ex_rd32 (hl.inv_ptrs hm1).2.2.2.2.2 fun _ => hc _ H' m1 hle hm1

theorem castBErrCode {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H Fr k Δ lps fb m} {cont : BitVec 32 → Mem 64 → Prop}
    (hm : invH H Fr Δ lps k m)
    (hc : ∀ ec H' m', LkHeapExt H H' → invH H' Fr Δ lps k m' → cont ec m') :
    mTcErrCode Γc tc fb cont m := by
  refine castB_ex_rd32 (hl.inv_ptrs hm).2.2.2.2.2 fun err => ?_
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]; exact hc err H m (LkHeapExt.refl H) hm
  · rw [ite_eq_right he]; exact castBFail hl hext hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hc

theorem castBAdoptExpr {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H Fr k Δ lps raw m}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hm : invH H Fr Δ lps k m)
    (herr : ∀ ec H' m', LkHeapExt H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) : mAdoptExpr Γc tc raw onErr onOk m := by
  dsimp only [mAdoptExpr]
  by_cases hr : raw = 0#64
  · rw [ite_eq_left hr]; exact castBFail hl hext hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) herr
  · rw [ite_eq_right hr]; exact hok hr

theorem castBAdoptTcRes {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H0 H S Fr k Δ lps raw m}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hfp0 : LiveFootprint H0 S) (hb0 : BorrowStepH S H0 H) (hm : invH H Fr Δ lps k m)
    (hFresh : raw ≠ 0#64 → FreshOwnedH H0 H S raw)
    (herr : ∀ ec H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) : mAdoptTcRes Γc rt tc raw onErr onOk m := by
  refine castB_ex_rd32 (hl.inv_ptrs hm).2.2.2.2.2 fun err => ?_
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      have hF := hFresh hr
      have ⟨hwf1, hnd1, _⟩ := hl.invH_wf hm
      ecallC hext hl.dec_ok H S Fr Δ lps k raw m _ hm (liveFootprint_mono_on hfp0 hF.1.1)
        hF.2.1 fun _ H' m2 hst hm2 => ?_
      have ⟨hwf2, hnd2, _⟩ := hl.invH_wf hm2
      exact castB_ex_rd32 (hl.inv_ptrs hm2).2.2.2.2.2 fun e2 =>
        herr e2 H' m2 (freshOwnedH_drop_to_borrow hfp0 hwf1 hnd1 hwf2 hnd2 hF hst) hm2
    · rw [ite_eq_right hr]; exact herr err H m hb0 hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]
      exact castBFail hl hext hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H' m' hext' hm' =>
        herr ec H' m' (borrowStepH_trans hb0 (borrowStepH_of_heapExt hext')) hm'
    · rw [ite_eq_right hr0]; exact hok hr0

theorem castBTcFindCinfo {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H Fr k Δ lps nmP nm m} {cont : BitVec 64 → Mem 64 → Prop}
    (hm : invH H Fr Δ lps k m) (hnm : LiveNameIn H nmP nm)
    (hk : ∀ ci H' m', LkHeapExt H H' → invH H' Fr Δ lps k m' →
      (ci ≠ 0#64 → ∃ cinfo, LiveCInfoIn H' ci cinfo ∧ lkenv.find? nm = some cinfo) → cont ci m') :
    inferTcFindCinfo Γc tc nmP cont m := by
  dsimp only [inferTcFindCinfo]
  refine castB_rd64 (hl.inv_ptrs hm).1 <| castB_rd64 (hl.inv_ptrs hm).2.2.2.1 ?_
  by_cases henv : hl.envP ≠ 0#64
  · rw [ite_eq_left henv]
    refine castB_rd64 (hl.inv_ptrs hm).2.1 <| castB_rd64 (hl.inv_ptrs hm).2.2.1 ?_
    ecallC hext hl.envFind_ok H Fr Δ lps k nmP nm m _ hm henv hnm hk
  · rw [ite_eq_right henv]; exact hk 0#64 H m (LkHeapExt.refl H) hm fun h0 => (h0 rfl).elim

theorem castBNameEq {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H Fr k Δ lps a b na nb m} {cont : Bool → Mem 64 → Prop}
    (hm : invH H Fr Δ lps k m) (ha : LiveNameIn H a na) (hb : LiveNameIn H b nb)
    (hk : ∀ eq m', invH H Fr Δ lps k m' → (eq = true → na = nb) → cont eq m') :
    inferNameEq Γc pool a b cont m := by
  dsimp only [inferNameEq]
  by_cases hab : a = b
  · rw [ite_eq_left hab]; subst hab
    exact hk true m hm fun _ => liveNameIn_func (hl.invH_wf hm).1 ha hb
  · rw [ite_eq_right hab]
    ecallC hext hl.nameEq_ok H Fr Δ lps k a b na nb m _ hm ha hb fun r m1 hm1 hr =>
      hk (decide (r ≠ 0#32)) m1 hm1 fun h => hr (of_decide_eq_true h)

theorem castBLctxSave {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H S Fr k Δ lps m} {cont : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hfp : LiveFootprint H S) (hSh : S (hl.headOf Fr)) (hm : invH H Fr Δ lps k m)
    (hk : ∀ sn H1 m1, BorrowStepH S H H1 → FreshOwnedH H H1 S (hl.headOf Fr) →
      LkLiveObjAtH H1 (hl.headOf Fr) → invH H1 Fr Δ lps k m1 →
      (∀ H' ext' head' P' Δ' k' m' (S' : BitVec 64 → Prop),
        HeapClosed H S' → S' (hl.headOf Fr) → LkHeapLeOn S' H H' →
        invH H' (hl.frUpd Fr ext' head' P') Δ' lps k' m' →
        LkLiveObjAtH H' head' ∧
        ∃ oldN R', (cell64 (tc + 8#64) head' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (tc + 8#64) (hl.headOf Fr) ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' (hl.frUpd Fr ext' (hl.headOf Fr) P') Δ lps k' m'') →
      cont (hl.headOf Fr) sn m1) :
    inferLctxSave Γc tc cont m := by
  obtain ⟨hlive, sn, R, hcells, hrest⟩ := hl.inv_lctx_save hm
  have h1 : (cell64 (tc + 8#64) (hl.headOf Fr) ⋆ (cell64 (tc + 16#64) sn ⋆ R)) m := by
    rw [sep_assoc] at hcells; exact hcells
  have h2 : (cell64 (tc + 16#64) sn ⋆ (cell64 (tc + 8#64) (hl.headOf Fr) ⋆ R)) m := by
    rw [sep_comm (cell64 (tc + 8#64) (hl.headOf Fr)), sep_assoc, sep_comm R] at h1; exact h1
  refine ⟨hl.headOf Fr, _, h1, sn, _, h2, ?_⟩
  ecallC hext hl.inc_ok H S Fr Δ lps k (hl.headOf Fr) m _ hm hfp hlive fun H1 m1 hb1 hfr1 hm1 =>
    hk sn H1 m1 hb1 hfr1 (lkLiveObjAtH_mono_on hb1.1 hSh hlive) hm1 hrest

theorem castBDecOwned {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H0 H S0 Fr k Δ lps o m} {rest : List (BitVec 64)}
    {ret : Option (BitVec 64)} {cont : Mem 64 → Prop}
    (hfp0 : LiveFootprint H0 S0) (hm : invH H Fr Δ lps k m)
    (hOS : OwnedStateRetC S0 H0 H (o :: rest) ret)
    (hc : ∀ H' m', LkHeapLeOn (withRootsC H S0 (rest ++ ret.toList)) H H' →
      OwnedStateRetC S0 H0 H' rest ret → invH H' Fr Δ lps k m' → cont m') :
    cDec Γc rt o cont m := by
  have ⟨hwf, hnd, _⟩ := hl.invH_wf hm
  have hDrop := ownedStateRetC_head_dropSafe hfp0 hwf hnd hOS
  have hfpCur := ownedStateRetC_tail_liveFootprint hfp0 hnd hOS
  ecallC hext hl.dec_ok H (withRootsC H S0 (rest ++ ret.toList)) Fr Δ lps k o m _ hm hfpCur hDrop
    fun _ H' m' hst hm' => ?_
  have ⟨hwf', hnd', _⟩ := hl.invH_wf hm'
  exact hc H' m' hst.1 (ownedStateRetC_pop_dec hwf hnd hwf' hnd' hOS hst) hm'

theorem castBObjVecFreeOwned {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H0 H S0 Fr extBase head P k Δ lps data sz cap m} {capB : Nat}
    {ptrs rest : List (BitVec 64)} {ret : Option (BitVec 64)} {cont : Mem 64 → Prop}
    (hfp0 : LiveFootprint H0 S0) (hnone : cap ≠ 0#64 → extBase data = none)
    (hm : invH H (hl.frUpd Fr (allocMapAdd extBase data cap capB) head
      (u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m)
    (hOS : OwnedStateRetC S0 H0 H (ptrs ++ rest) ret)
    (hc : ∀ H' m', LkHeapLeOn (withRootsC H S0 (rest ++ ret.toList)) H H' →
      OwnedStateRetC S0 H0 H' rest ret → invH H' (hl.frUpd Fr extBase head P) Δ lps k m' →
      cont m') :
    cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, data, sz, ()) cont m := by
  let Svec := fun p => S0 p ∨ p ∈ rest ++ ret.toList
  have hSafe : LkHandlesSafe H Svec ptrs := ownedStateRetC_prefix_safe hfp0 hOS
  ecallC hext hl.objVecFree_ok H Svec Fr extBase head P Δ lps k data sz cap capB ptrs m _
    hnone hSafe hm fun H' m' hst hm' =>
      hc H' m' (lkHandlesStepC_leOn_reach hst) (ownedStateRetC_pop_prefix hOS hst) hm'

theorem castBLctxRestoreOwned {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H0 H' S0 Fr ext' head' P' k Δ Δ' lps sn m}
    {ret : Option (BitVec 64)} {cont : Mem 64 → Prop}
    (hrest : ∀ H'' ext'' head'' P'' Δ'' k'' m'' (S' : BitVec 64 → Prop),
      HeapClosed H0 S' → S' (hl.headOf Fr) → LkHeapLeOn S' H0 H'' →
      invH H'' (hl.frUpd Fr ext'' head'' P'') Δ'' lps k'' m'' →
      LkLiveObjAtH H'' head'' ∧
      ∃ oldN R', (cell64 (tc + 8#64) head'' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m'' ∧
        ∀ m''', (cell64 (tc + 8#64) (hl.headOf Fr) ⋆ cell64 (tc + 16#64) sn ⋆ R') m''' →
          invH H'' (hl.frUpd Fr ext'' (hl.headOf Fr) P'') Δ lps k'' m''')
    (hfp0 : LiveFootprint H0 S0) (hSh : S0 (hl.headOf Fr))
    (hm : invH H' (hl.frUpd Fr ext' head' P') Δ' lps k m)
    (hOS : OwnedStateRetC S0 H0 H' [head'] ret)
    (hc : ∀ H'' m'', LkHeapLeOn (withRootsC H' S0 ret.toList) H' H'' →
      OwnedStateRetC S0 H0 H'' [] ret →
      invH H'' (hl.frUpd Fr ext' (hl.headOf Fr) P') Δ lps k m'' → cont m'') :
    inferLctxRestore Γc rt tc (hl.headOf Fr) sn cont m := by
  have ⟨hwf', hnd', _⟩ := hl.invH_wf hm
  have hDrop : LkDecDropSafe H' (withRootsC H' S0 ([] ++ ret.toList)) head' :=
    ownedStateRetC_head_dropSafe hfp0 hwf' hnd' hOS
  have hfpCur : LiveFootprint H' (withRootsC H' S0 ([] ++ ret.toList)) :=
    ownedStateRetC_tail_liveFootprint hfp0 hnd' hOS
  obtain ⟨_, oldN, R', hmem, hupd⟩ := hrest H' ext' head' P' Δ' k m S0 hfp0.1 hSh hOS.1 hm
  refine ⟨head', oldN, R', hmem, fun m1 hm1 => ?_⟩
  ecallC hext hl.dec_ok H' (withRootsC H' S0 ([] ++ ret.toList))
    (hl.frUpd Fr ext' (hl.headOf Fr) P') Δ lps k head' m1 _ (hupd m1 hm1) hfpCur hDrop
    fun _ H'' m2 hst hm2 => ?_
  have ⟨hwf'', hnd'', _⟩ := hl.invH_wf hm2
  exact hc H'' m2 (by simpa using hst.1) (ownedStateRetC_pop_dec hwf' hnd' hwf'' hnd'' hOS hst) hm2

theorem castBObjVecPush {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H S Fr extBase head P k Δ lps data sz cap o m} {capB : Nat}
    {ptrs : List (BitVec 64)} {onFail onOk : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hnone : cap ≠ 0#64 → extBase data = none)
    (hfp : LiveFootprint H S) (hDropO : LkDecDropSafe H S o)
    (hm : invH H (hl.frUpd Fr (allocMapAdd extBase data cap capB) head
      (u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m)
    (hfail : ∀ H' m', LkDecStep S o H H' →
      invH H' (hl.frUpd Fr (allocMapAdd extBase data cap capB) head
        (u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m' → onFail data sz cap m')
    (hok : ∀ d' c' capB' m', (c' ≠ 0#64 → extBase d' = none) →
      invH H (hl.frUpd Fr (allocMapAdd extBase d' c' capB') head
        (u64VecMem d' (sz + 1#64) c' capB' (ptrs ++ [o]) ⋆ P)) Δ lps k m' →
      onOk d' (sz + 1#64) c' m') :
    inferObjVecPush Γc rt data sz cap o onFail onOk m := by
  have hstore : ∀ d c cb m0, sz ≠ c → (c ≠ 0#64 → extBase d = none) →
      invH H (hl.frUpd Fr (allocMapAdd extBase d c cb) head
        (u64VecMem d sz c cb ptrs ⋆ P)) Δ lps k m0 →
      mWr64 (d + sz * 8#64) o (onOk d (sz + 1#64) c) m0 := fun d c cb m0 hne hdn hm0 => by
    have hmS := hl.invH_frUpd_sep.mp hm0
    have hmP : ((invH H (hl.frUpd Fr (allocMapAdd extBase d c cb) head emp) Δ lps k ⋆ P) ⋆
        u64VecMem d sz c cb ptrs) m0 := by
      rw [sep_comm (u64VecMem d sz c cb ptrs) P, ← sep_assoc] at hmS; exact hmS
    obtain ⟨old, R, hcell, hupd⟩ := u64VecMem_push_write hne hmP
    refine ⟨old, R, hcell, fun m' hm' => hok d c cb m' hdn (hl.invH_frUpd_sep.mpr ?_)⟩
    have t := hupd m' hm'; rw [sep_assoc, sep_comm P] at t; exact t
  dsimp only [inferObjVecPush]
  by_cases hfull : sz = cap
  · rw [ite_eq_left hfull]
    by_cases hle : (sz + 1#64).ule cap = true
    · rw [ite_eq_left hle]; exfalso
      by_cases hc0 : cap = 0#64
      · subst hc0; rw [hfull] at hle; revert hle; decide
      · obtain ⟨_, _, _, _, _, hVP⟩ := sep_iff.mp (hl.invH_frUpd_sep.mp hm)
        obtain ⟨_, _, _, _, hv, _⟩ := sep_iff.mp hVP
        simp only [u64VecMem, hc0, ↓reduceIte] at hv
        have hcapMax := hv.2.2.2.2.1; have hule := BitVec.ule_iff_toNat_le.mp hle
        rw [hfull, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)] at hule; omega
    · rw [ite_eq_right hle]
      have hszlt : sz.toNat + 1 < 2 ^ 64 := by
        by_cases hc0 : cap = 0#64
        · rw [hfull, hc0]; decide
        · obtain ⟨_, _, _, _, _, hVP⟩ := sep_iff.mp (hl.invH_frUpd_sep.mp hm)
          obtain ⟨_, _, _, _, hv, _⟩ := sep_iff.mp hVP
          simp only [u64VecMem, hc0, ↓reduceIte] at hv; rw [hfull]; omega
      have hwant : (sz + 1#64).toNat = sz.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hszlt]
      ecallC hext hl.vecNextCap_ok H _ Δ lps k cap (sz + 1#64) m _ hm fun nc m1 hm1 hnc => ?_
      dsimp only
      by_cases hnc0 : nc = 0#64
      · rw [ite_eq_left hnc0]
        ecallC hext hl.dec_ok H S _ Δ lps k o m1 _ hm1 hfp hDropO fun _ H' m2 hst' hm2 =>
          hfail H' m2 hst' hm2
      · rw [ite_eq_right hnc0]
        obtain ⟨hleNc, hnc8⟩ := hnc hnc0
        have hltNc : cap.toNat < nc.toNat := by rw [← hfull]; omega
        ecallC hext hl.u64VecAlloc_grow_ok H Fr extBase head P Δ lps k data sz cap capB ptrs nc m1 _
          hnone hm1 hltNc hnc8 fun raw m2 hraw0 hrawNe => ?_
        dsimp only
        by_cases hr0 : raw = 0#64
        · rw [ite_eq_left hr0]
          ecallC hext hl.dec_ok H S _ Δ lps k o m2 _ (hraw0 hr0) hfp hDropO fun _ H' m3 hst' hm3 =>
            hfail H' m3 hst' hm3
        · rw [ite_eq_right hr0]
          obtain ⟨newCapB, _, _, _, _, hrawNone, hm2'⟩ := hrawNe hr0
          exact hstore raw nc newCapB m2
            (fun heq => by rw [← hfull, heq] at hltNc; exact Nat.lt_irrefl _ hltNc)
            (fun _ => hrawNone) hm2'
  · rw [ite_eq_right hfull]; exact hstore data cap capB m hfull hnone hm

theorem castBCollectAppArgs {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H Fr ext head P k Δ lps e eE m}
    {cont : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hm : invH H (hl.frUpd Fr ext head P) Δ lps k m) (hde : LiveExprIn H e eE)
    (hoom : ∀ m', invH H (hl.frUpd Fr (allocMapAdd ext 0#64 0#64 0) head
      (u64VecMem 0#64 0#64 0#64 0 [] ⋆ P)) Δ lps k m' → cont 0#64 0#64 0#64 m')
    (hok : ∀ data nargs capB hd ptrs hdE args m', (nargs ≠ 0#64 → ext data = none) →
      invH H (hl.frUpd Fr (allocMapAdd ext data nargs capB) head
        (u64VecMem data nargs nargs capB ptrs ⋆ P)) Δ lps k m' →
      (∀ S, HeapClosed H S → S e → S hd ∧ ∀ p ∈ ptrs, S p) →
      eE = lkApps hdE args → nargs.toNat = args.length → (∀ f a, hdE ≠ .app f a) →
      LiveExprIn H hd hdE → ListRel (LiveExprIn H) ptrs args → cont data nargs hd m') :
    collectAppArgsSpec Γc rt e cont m := by
  have hempty : ∀ m0, invH H (hl.frUpd Fr ext head P) Δ lps k m0 →
      invH H (hl.frUpd Fr (allocMapAdd ext 0#64 0#64 0) head
        (u64VecMem 0#64 0#64 0#64 0 [] ⋆ P)) Δ lps k m0 := fun m0 hm0 => by
    rw [allocMapAdd_zero]; exact hl.invH_frUpd_congr (fun _ hP => by
      have t := u64VecMem_empty_intro hP; rw [sep_comm] at t; exact t) hm0
  dsimp only [collectAppArgsSpec]
  ecallC hext hl.getAppNumArgs_ok H _ Δ lps k e eE m _ hm hde
    fun n m1 hm1 ⟨hdE, args, hsp, hlen, hna⟩ => ?_
  dsimp only
  by_cases hn0 : n = 0#64
  · rw [ite_eq_left hn0]
    have hnil : args = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hn0]; rfl)
    subst hnil; rw [lkApps_nil] at hsp; subst hsp
    exact hok 0#64 0#64 0 e [] eE [] m1 (fun h => (h rfl).elim) (hempty m1 hm1)
      (fun _ _ hSe => ⟨hSe, fun _ hp => by cases hp⟩) rfl rfl hna hde .nil
  · rw [ite_eq_right hn0]
    ecallC hext hl.u64VecAlloc_fresh_ok H Fr ext head P Δ lps k n m1 _ hm1 hn0
      fun raw m2 hr0 hrNe => ?_
    dsimp only
    by_cases hraw0 : raw = 0#64
    · rw [ite_eq_left hraw0]; exact hoom m2 (hempty m2 (hr0 hraw0))
    · rw [ite_eq_right hraw0]
      obtain ⟨capB, hnMax, halign, hge16, hmod16, hnAc, _, hfit, hrawNone, hm2⟩ := hrNe hraw0
      ecallC hext hl.fillFwd_ok H Fr ext head P Δ lps k e eE hdE args raw n capB m2 _ hm2 hde hsp
        hlen hn0 hnMax hraw0 halign hge16 hmod16 hnAc hfit
        fun hd m3 ⟨ptrs, hm3, hclP, hdHd, hrel⟩ =>
          hok raw n capB hd ptrs hdE args m3 (fun _ => hrawNone) hm3 hclP hsp hlen hna hdHd hrel

theorem castBInstRev0 {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H S Fr ext head P Δ lps k eP eE data sz cap ptrs es m} {capB : Nat}
    {cont : BitVec 64 → Mem 64 → Prop} (hfp : LiveFootprint H S)
    (hm : invH H (hl.frUpd Fr ext head (u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m)
    (he : LiveExprIn H eP eE) (hrel : ListRel (LiveExprIn H) ptrs es)
    (hlen : ptrs.length = sz.toNat)
    (hk : ∀ r H' m', BorrowStepH S H H' →
      invH H' (hl.frUpd Fr ext head (u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (eE.instantiatePure 0 es true)) →
      cont r m') :
    cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, eP, sz, data, ()) cont m := by
  have h : Γext "lk_expr_instantiate_rev" t4 t1 (rt, eP, sz, data + 0#64 * 8#64, ()) m
      (fun r => cont r.1) (fun _ _ _ _ => False) :=
    hl.instRev_ok H S Fr ext head P Δ lps k eP eE data sz cap capB ptrs es 0#64 sz m _ hfp hm he
      hrel (by simp [hlen]) fun r H' m' hb hm' hr => hk r H' m' hb hm' fun hr0 => by
        have htake : (es.drop (0#64 : BitVec 64).toNat).take sz.toNat = es := by
          have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
          rw [h0, List.drop_zero, ← hlen, listRel_length hrel]; exact List.take_length
        obtain ⟨hf, h1⟩ := hr hr0; exact ⟨hf, by rwa [htake] at h1⟩
  have h0 : data + 0#64 * 8#64 = data := by simp
  rw [h0] at h; exact cCall_extSub hext h (by decide)

theorem castB_vec_len {Frame InBound bud env oc lkenv v rt pool st tc invH Γext}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    {H Fr ext head P Δ lps k data sz cap capB ptrs m}
    (hm : invH H (hl.frUpd Fr ext head (u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m) :
    ptrs.length = sz.toNat :=
  u64VecMem_len (sep_reassoc_l (hl.invH_frUpd_sep.mp hm))

theorem castB_vec_rd64 {Frame InBound bud env oc lkenv v rt pool st tc invH Γext}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    {H Fr ext head P Δ lps k data sz cap capB ptrs i m} {cont : BitVec 64 → Mem 64 → Prop}
    (hm : invH H (hl.frUpd Fr ext head (u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m)
    (hlt : i.toNat < ptrs.length) (hk : cont ptrs[i.toNat] m) :
    mRd64 (data + i * 8#64) cont m :=
  u64VecMem_rd64 (sep_reassoc_l (hl.invH_frUpd_sep.mp hm)) hlt hk

theorem castBEnsureSort {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H S Fr k Δ lps e val s w m}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hES : TcCalleeEnsureSort19 Frame InBound bud env oc lkenv tc invH Γc k lps v)
    (hfp : LiveFootprint H S) (hSe : S e) (hSs : s = 0#64 ∨ S s) (hm : invH H Fr Δ lps k m)
    (hdv : denVCastB InBound bud env oc lkenv lps v H Δ e val)
    (hBw : InBound (w.eval v))
    (hvT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx val (.sort w))
    (herr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hok : ∀ r uE u' H' m', FreshOwnedH H H' S r → invH H' Fr Δ lps k m' →
      LiveExprIn H' r (.sort uE) → lkLevelToVLevel lps uE = some u' → InBound (u'.eval v) →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx val (.sort u') (.sort w) →
      onOk r m') :
    inferEnsureSortCall Γc rt tc e s onErr onOk m := by
  dsimp only [inferEnsureSortCall, cCall1]
  exact cCall_intro <| hES hm hfp hSe hSs hdv hBw hvT fun raw H1 m1 hb1 hm1 hraw =>
    castBAdoptTcRes hl hext hfp hb1 hm1 (fun hr0 => (hraw hr0).1) herr
      (fun hr0 =>
        let ⟨hF, uE, u', hd, hlu, hBu, hdeq⟩ := hraw hr0
        hok raw uE u' H1 m1 hF hm1 hd hlu hBu hdeq)

theorem castBEnsurePi {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H S Fr k Δ lps e val s w m}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hEP : TcCalleeEnsurePi19 Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hfp : LiveFootprint H S) (hSe : S e) (hSs : s = 0#64 ∨ S s) (hm : invH H Fr Δ lps k m)
    (hdv : denVCastB InBound bud env oc lkenv lps v H Δ e val)
    (hBw : InBound (w.eval v))
    (hvT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx val (.sort w))
    (herr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hok : ∀ r nm domE bodyE bi A B H' m', FreshOwnedH H H' S r → invH H' Fr Δ lps k m' →
      LiveExprIn H' r (.forallE nm domE bodyE bi) → lkExprLC (.forallE nm domE bodyE bi) →
      TrExprCastB InBound bud env oc lkenv lps v Δ (.forallE nm domE bodyE bi) (.forallE A B) →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx val (.forallE A B) (.sort w) →
      onOk r m') :
    inferEnsurePiCall Γc rt tc e s onErr onOk m := by
  dsimp only [inferEnsurePiCall, cCall1]
  exact cCall_intro <| hEP hm hfp hSe hSs hdv hBw hvT fun raw H1 m1 hb1 hm1 hraw =>
    castBAdoptTcRes hl hext hfp hb1 hm1 (fun hr0 => (hraw hr0).1) herr
      (fun hr0 =>
        let ⟨hF, nm, domE, bodyE, bi, A, B, hd, hlc, htr, hdeq⟩ := hraw hr0
        hok raw nm domE bodyE bi A B H1 m1 hF hm1 hd hlc htr hdeq)

theorem castBWhnf {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H S Fr k Δ lps e val A m}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hW : TcCalleeLkWhnf19 Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hfp : LiveFootprint H S) (hSe : S e) (hm : invH H Fr Δ lps k m)
    (hdv : denVCastB InBound bud env oc lkenv lps v H Δ e val)
    (hvT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx val A)
    (herr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hok : ∀ r r' H' m', FreshOwnedH H H' S r → invH H' Fr Δ lps k m' →
      denVCastB InBound bud env oc lkenv lps v H' Δ r r' →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx val r' A → onOk r m') :
    inferWhnfCall Γc rt tc e onErr onOk m := by
  dsimp only [inferWhnfCall, cCall1]
  exact cCall_intro <| hW hm hfp hSe hdv hvT fun raw H1 m1 hb1 hm1 hraw =>
    castBAdoptTcRes hl hext hfp hb1 hm1 (fun hr0 => (hraw hr0).1) herr
      (fun hr0 => let ⟨hF, r', hdr', hdeq⟩ := hraw hr0; hok raw r' H1 m1 hF hm1 hdr' hdeq)

theorem castBIsDefEq {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H S Fr k Δ lps t s tE sE t' s' A m}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    (hD : TcCalleeLkIsDefEq19 Frame InBound bud env oc lkenv tc invH Γc k lps v)
    (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s) (hm : invH H Fr Δ lps k m)
    (hdt : LiveExprIn H t tE) (hds : LiveExprIn H s sE) (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (htrT : TrExprCastB InBound bud env oc lkenv lps v Δ tE t')
    (htrS : TrExprCastB InBound bud env oc lkenv lps v Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (herr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hok : ∀ eq H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) → onOk eq m') :
    inferIsDefEqCall Γc tc t s onErr onOk m := by
  dsimp only [inferIsDefEqCall, cCall1]
  refine cCall_intro <|
    hD hm hfp hSt hSs hdt hds hlcT hlcS htrT htrS hpair fun res H1 m1 hb1 hm1 hres => ?_
  by_cases h2 : res = 2#32
  · rw [ite_eq_left h2]
    exact castBErrCode hl hext hm1 fun ec H2 m2 hext2 hm2 =>
      herr ec H2 m2 (borrowStepH_trans hb1 (borrowStepH_of_heapExt hext2)) hm2
  · rw [ite_eq_right h2]
    exact hok (decide (res = 1#32)) H1 m1 hb1 hm1 fun h => hres (of_decide_eq_true h)

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 withRootsC
#assert_std3 withRootsC_closed
#assert_std3 withRootsC_left
#assert_std3 withRootsC_mem
#assert_std3 heapReach_monoC
#assert_std3 liveFootprint_withRootsC
#assert_std3 lkDecStepC_anti
#assert_std3 lkHandlesSafe_head_dropSafe
#assert_std3 lkHandlesSafe_step_tail
#assert_std3 lkHandlesSafe_split_append
#assert_std3 LkHandlesStepC
#assert_std3 lkHandlesStepC_leOn
#assert_std3 lkHandlesStepC_leOn_reach
#assert_std3 lkHandlesStepC_anti
#assert_std3 lkHandlesSafe_step_prefix
#assert_std3 lkHandlesSafe_cons_scalar
#assert_std3 lkHandlesSafe_insert_scalar
#assert_std3 OwnedStateRetC
#assert_std3 OwnedStateC
#assert_std3 ownedStateC_refl
#assert_std3 ownedStateC_to_borrow
#assert_std3 ownedStateRetC_heapExt
#assert_std3 ownedStateRetC_borrow
#assert_std3 ownedStateC_push_fresh
#assert_std3 ownedStateC_to_ret
#assert_std3 lkDecDropSafe_liveObjAtH
#assert_std3 ownedStateRetC_liveFootprint
#assert_std3 ownedStateRetC_tail_liveFootprint
#assert_std3 ownedStateRetC_head_dropSafe
#assert_std3 ownedStateRetC_pop_dec
#assert_std3 ownedStateRetC_prefix_safe
#assert_std3 ownedStateRetC_pop_prefix
#assert_std3 ConsumeToOwnedC
#assert_std3 ownedStateC_consume_to_push_at
#assert_std3 ownedStateC_consume_to_ret
#assert_std3 ownedStateRetC_push_scalar
#assert_std3 ownedStateC_push_scalar
#assert_std3 freshOwnedH_to_ownedStateC
#assert_std3 LctxPushOwnedC
#assert_std3 ownedStateC_lctx_push
#assert_std3 ownedStateRetC_finish
#assert_std3 TcCalleeInferCore19
#assert_std3 TcCalleeEnsureSort19
#assert_std3 TcCalleeEnsurePi19
#assert_std3 TcCalleeLkWhnf19
#assert_std3 TcCalleeLkIsDefEq19
#assert_std3 TcLowerDeepInferCastB
#assert_std3 TcInferCastBLowerExt
#assert_std3 TcInferCastBLowerExt.domExpr
#assert_std3 liveLevelIn_liveObjAtH
#assert_std3 liveNameIn_liveObjAtH
#assert_std3 liveLevelsIn_cons_iff
#assert_std3 liveLpsIn_cons_iff
#assert_std3 listRel_liveExpr_mono_on
#assert_std3 listRel_liveLevel_mono_on
#assert_std3 listRel_liveExpr_liveObjAt
#assert_std3 listRel_liveLevel_liveObjAt
#assert_std3 castB_rd64
#assert_std3 castB_ex_rd32
#assert_std3 castB_tcStPool
#assert_std3 castBFail
#assert_std3 castBErrCode
#assert_std3 castBAdoptExpr
#assert_std3 castBAdoptTcRes
#assert_std3 castBTcFindCinfo
#assert_std3 castBNameEq
#assert_std3 castBLctxSave
#assert_std3 castBDecOwned
#assert_std3 castBObjVecFreeOwned
#assert_std3 castBLctxRestoreOwned
#assert_std3 castBObjVecPush
#assert_std3 castBCollectAppArgs
#assert_std3 castBInstRev0
#assert_std3 castB_vec_len
#assert_std3 castB_vec_rd64
#assert_std3 castBEnsureSort
#assert_std3 castBEnsurePi
#assert_std3 castBWhnf
#assert_std3 castBIsDefEq

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs
