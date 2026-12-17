/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Exact `LkWorklistDropOomSafe` Drop-Safety & Owned-Handle Library (`UnivTcInferCoreWpRc`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) concrete RC-drop safety and owned-handle algebra closing
`SF-2b1-Aud2` `[R2-P0-1]`, `[R2-P0-3]`, and `[R2-P0-4]`:

- `LiveAnyIn`, `LkHeapNoDanglingH`, `LiveFootprintH`, `withRoots`, `withInvRoots`,
- `lkRcGt` (including `lkRcStuckSt = 0x80010000#32`) and `LkHeapExt`,
- `LkDecStep`, `LkDecDropSafe` (backed by exact `LkWorklistDropOomSafe` from `Runtime/Spec.lean`),
- `LkHandlesStep` and `LkHandlesSafeR` (Kripke-monotone sequential drop-safety protecting both
  caller footprint `S` and `invBase H` internal roots against diamond double-decrements, cycles,
  and `o = head` drops),
- `BorrowStepH`, `FreshOwnedH`, `OwnedStateH`, and `OwnedStateRetH`,
- `CtorGetValid` bounding `lk_ctor_get` field indices for every `LkExpr` constructor.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpRc

open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcInferCoreWpRc leaked arch imports: {arch.toList}"

public section

/-! ## 1. Liveness, No-Dangling, Footprint Closure, & `CtorGetValid` -/

/-- Any valid runtime object pointer in `H`: null (`0`), tagged scalar, or live object in `H`. -/
@[expose] def LiveAnyIn (H : LkHeapMap) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ o, H p = some o

theorem liveAnyIn_zero (H : LkHeapMap) : LiveAnyIn H 0#64 := Or.inl rfl

theorem liveAnyIn_one (H : LkHeapMap) : LiveAnyIn H 1#64 := Or.inr (Or.inl (by decide))

theorem liveAnyIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hle : LkHeapLeOn S H H') {p : BitVec 64} (hS : S p) (h : LiveAnyIn H p) :
    LiveAnyIn H' p := by
  rcases h with rfl | hsc | ⟨o, ho⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · obtain ⟨o', ho', _⟩ := hle p o hS ho; exact Or.inr (Or.inr ⟨o', ho'⟩)

/-- Every child pointer of every live object in `H` is itself valid in `H` (no dangling edges). -/
@[expose] def LkHeapNoDanglingH (H : LkHeapMap) : Prop :=
  ∀ p o, H p = some o → ∀ q ∈ o.pay.children, LiveAnyIn H q

/-- Live, child-closed surviving footprint `S` in `H`. -/
@[expose] def LiveFootprintH (H : LkHeapMap) (S : BitVec 64 → Prop) : Prop :=
  HeapClosed H S ∧ ∀ p, S p → LiveAnyIn H p

theorem liveFootprintH_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hle : LkHeapLeOn S H H') (hlf : LiveFootprintH H S) :
    ∀ p, S p → LiveAnyIn H' p :=
  fun _ hS => liveAnyIn_mono_on hle hS (hlf.2 _ hS)

/-- `HeapReach` monotonicity under root inclusion. -/
theorem heapReach_mono {H : LkHeapMap} {R1 R2 : BitVec 64 → Prop}
    (hsub : ∀ p, R1 p → R2 p) {p : BitVec 64} (hr : HeapReach H R1 p) :
    HeapReach H R2 p := by
  induction hr with
  | root h => exact .root (hsub _ h)
  | step _ he ih => exact .step ih he

/-- `HeapReach` preservation along `LkHeapLeOn`. -/
theorem heapReach_mono_on {H1 H2 : LkHeapMap} {R : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H1 R) H1 H2) {p : BitVec 64} (hr : HeapReach H1 R p) :
    HeapReach H2 R p := by
  induction hr with
  | root h => exact .root h
  | step hr0 he ih =>
    refine .step ih ?_
    rcases he with ⟨tag, objs, sc, hc, hmem⟩ | ⟨elems, ha, hmem⟩
    · exact Or.inl ⟨tag, objs, sc, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hr0 hc, hmem⟩
    · exact Or.inr ⟨elems, lkArrayPtrs_monoOn hle.to_lkHeapMonoOn hr0 ha, hmem⟩

/-- Every node reachable from live roots in a no-dangling heap is live. -/
theorem heapReach_live {H : LkHeapMap} {R : BitVec 64 → Prop}
    (hnd : LkHeapNoDanglingH H) (hR : ∀ p, R p → LiveAnyIn H p) :
    ∀ {p}, HeapReach H R p → LiveAnyIn H p := by
  intro p hp
  induction hp with
  | root h => exact hR _ h
  | step _ he _ =>
    rcases he with ⟨tag, objs, sc, hc, hmem⟩ | ⟨elems, ha, hmem⟩
    · rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
      · exact hnd _ o ho _ (by simp [LkObjPayload.children, hpay, hmem])
      · cases hp
    · rcases ha with ⟨_, _, ⟨o, _, ho, _, hpay⟩ | ⟨_, _, _, hp, _⟩⟩
      · exact hnd _ o ho _ (by simp [LkObjPayload.children, hpay, hmem])
      · cases hp

/-- `HeapReach H R` is a `LiveFootprintH` whenever `H` has no dangling edges and `R` is live. -/
theorem liveFootprintH_reach {H : LkHeapMap} {R : BitVec 64 → Prop}
    (hnd : LkHeapNoDanglingH H) (hR : ∀ p, R p → LiveAnyIn H p) :
    LiveFootprintH H (HeapReach H R) :=
  ⟨heapClosed_reach H R, fun _ hp => heapReach_live hnd hR hp⟩

/-- `HeapReach` closure of footprint `S` plus extra root pointers `R`. -/
@[expose] def withRoots (H : LkHeapMap) (S : BitVec 64 → Prop) (R : List (BitVec 64)) :
    BitVec 64 → Prop :=
  HeapReach H (fun p => S p ∨ p ∈ R)

theorem withRoots_closed (H : LkHeapMap) (S : BitVec 64 → Prop) (R : List (BitVec 64)) :
    HeapClosed H (withRoots H S R) :=
  heapClosed_reach H _

theorem withRoots_left {H : LkHeapMap} {S : BitVec 64 → Prop} {R : List (BitVec 64)} {p : BitVec 64}
    (hp : S p) : withRoots H S R p :=
  TwoZoneReach.root (Or.inl hp)

theorem withRoots_mem {H : LkHeapMap} {S : BitVec 64 → Prop} {R : List (BitVec 64)} {p : BitVec 64}
    (hp : p ∈ R) : withRoots H S R p :=
  TwoZoneReach.root (Or.inr hp)

theorem withRoots_live {H : LkHeapMap} {S : BitVec 64 → Prop} {R : List (BitVec 64)}
    (hnd : LkHeapNoDanglingH H) (hS : ∀ p, S p → LiveAnyIn H p) (hR : ∀ p ∈ R, LiveAnyIn H p) :
    LiveFootprintH H (withRoots H S R) :=
  liveFootprintH_reach hnd fun p hp => hp.elim (hS p) (hR p)

theorem leOn_of_withRoots {H H' : LkHeapMap} {S : BitVec 64 → Prop} {R : List (BitVec 64)}
    (h : LkHeapLeOn (withRoots H S R) H H') : LkHeapLeOn S H H' :=
  h.anti fun _ hp => withRoots_left hp

/-- `HeapReach` closure combining caller footprint `S`, internal `invBase H`, and `lctx.head`. -/
@[expose] def withInvRoots (invBase : LkHeapMap → BitVec 64 → Prop) (H : LkHeapMap)
    (head : BitVec 64) (S : BitVec 64 → Prop) : BitVec 64 → Prop :=
  HeapReach H (fun p => S p ∨ invBase H p ∨ p = head)

theorem withInvRoots_closed (invBase : LkHeapMap → BitVec 64 → Prop) (H : LkHeapMap)
    (head : BitVec 64) (S : BitVec 64 → Prop) :
    HeapClosed H (withInvRoots invBase H head S) :=
  heapClosed_reach H _

theorem withInvRoots_left {invBase : LkHeapMap → BitVec 64 → Prop} {H : LkHeapMap}
    {head : BitVec 64} {S : BitVec 64 → Prop} {p : BitVec 64} (hp : S p) :
    withInvRoots invBase H head S p :=
  TwoZoneReach.root (Or.inl hp)

theorem withInvRoots_base {invBase : LkHeapMap → BitVec 64 → Prop} {H : LkHeapMap}
    {head : BitVec 64} {S : BitVec 64 → Prop} {p : BitVec 64} (hp : invBase H p) :
    withInvRoots invBase H head S p :=
  TwoZoneReach.root (Or.inr (Or.inl hp))

theorem withInvRoots_head (invBase : LkHeapMap → BitVec 64 → Prop) (H : LkHeapMap)
    (head : BitVec 64) (S : BitVec 64 → Prop) :
    withInvRoots invBase H head S head :=
  TwoZoneReach.root (Or.inr (Or.inr rfl))

theorem leOn_of_withInvRoots {invBase : LkHeapMap → BitVec 64 → Prop} {H H' : LkHeapMap}
    {head : BitVec 64} {S : BitVec 64 → Prop}
    (h : LkHeapLeOn (withInvRoots invBase H head S) H H') : LkHeapLeOn S H H' :=
  h.anti fun _ hp => withInvRoots_left hp

theorem withInvRoots_eq_of_mem {invBase : LkHeapMap → BitVec 64 → Prop}
    {H : LkHeapMap} {head : BitVec 64} {S : BitVec 64 → Prop} (hhead : S head) :
    withInvRoots invBase H head S = HeapReach H (fun p => S p ∨ invBase H p) := by
  unfold withInvRoots; congr 1; funext p; apply propext
  exact ⟨fun h => by
    rcases h with hS | hB | rfl
    · exact Or.inl hS
    · exact Or.inr hB
    · exact Or.inl hhead,
    fun h => h.elim Or.inl (Or.inr ∘ Or.inl)⟩

theorem withInvRoots_eq_list_of_mem {invBase : LkHeapMap → BitVec 64 → Prop}
    {H : LkHeapMap} {head : BitVec 64} {S : BitVec 64 → Prop} {xs : List (BitVec 64)}
    (hhead : head ∈ xs) :
    withInvRoots invBase H head (fun p => S p ∨ p ∈ xs) =
      HeapReach H (fun p => S p ∨ invBase H p ∨ p ∈ xs) := by
  unfold withInvRoots; congr 1; funext p; apply propext
  exact ⟨fun h => by
    rcases h with (hS | hx) | hB | rfl
    · exact Or.inl hS
    · exact Or.inr (Or.inr hx)
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inr hhead),
    fun h => by
    rcases h with hS | hB | hx
    · exact Or.inl (Or.inl hS)
    · exact Or.inr (Or.inl hB)
    · exact Or.inl (Or.inr hx)⟩

theorem withInvRoots_eq_list_of_S {invBase : LkHeapMap → BitVec 64 → Prop}
    {H : LkHeapMap} {head : BitVec 64} {S : BitVec 64 → Prop} {xs : List (BitVec 64)}
    (hhead : S head) :
    withInvRoots invBase H head (fun p => S p ∨ p ∈ xs) =
      HeapReach H (fun p => S p ∨ invBase H p ∨ p ∈ xs) := by
  unfold withInvRoots; congr 1; funext p; apply propext
  exact ⟨fun h => by
    rcases h with (hS | hx) | hB | rfl
    · exact Or.inl hS
    · exact Or.inr (Or.inr hx)
    · exact Or.inr (Or.inl hB)
    · exact Or.inl hhead,
    fun h => by
    rcases h with hS | hB | hx
    · exact Or.inl (Or.inl hS)
    · exact Or.inr (Or.inl hB)
    · exact Or.inl (Or.inr hx)⟩

/-- Valid object-field indices for `lk_ctor_get(o, idx)` on every `LkExpr` constructor
(`[R2-P0-3]`). Matches `Core/Spec.lean:1653` object layouts! -/
@[expose] def CtorGetValid : LkExpr → BitVec 32 → Prop
  | .sort _, idx           => idx = 0#32
  | .const _ _, idx        => idx = 0#32 ∨ idx = 1#32
  | .app _ _, idx          => idx = 0#32 ∨ idx = 1#32
  | .lam _ _ _ _, idx      => idx = 0#32 ∨ idx = 1#32 ∨ idx = 2#32
  | .forallE _ _ _ _, idx  => idx = 0#32 ∨ idx = 1#32 ∨ idx = 2#32
  | .letE _ _ _ _ _, idx   => idx = 0#32 ∨ idx = 1#32 ∨ idx = 2#32 ∨ idx = 3#32
  | .proj _ _ _, idx       => idx = 0#32 ∨ idx = 1#32 ∨ idx = 2#32
  | _, _                   => False

/-! ## 2. RC Margin `lkRcGt` (with `lkRcStuckSt`) & `LkHeapExt` (`[R2-P0-1]`) -/

/-- Reference-count margin `rc > n` (for ST live RCs `< 2^31`) OR permanently sticky
`lkRcStuckSt = 0x80010000#32` (matching `SF-2d` `501ca2f3f`). -/
@[expose] def lkRcGt (n : Nat) (rc : BitVec 32) : Prop :=
  (n < rc.toNat ∧ rc.toNat < 2 ^ 31) ∨ rc = lkRcStuckSt

theorem lkRcGt_mono {m n : Nat} {rc : BitVec 32} (hmn : m ≤ n) (h : lkRcGt n rc) :
    lkRcGt m rc := by
  rcases h with ⟨hgt, hlt⟩ | rfl
  · exact Or.inl ⟨by omega, hlt⟩
  · exact Or.inr rfl

theorem lkRcGt_not_lastRef {n : Nat} {rc : BitVec 32} (hn : 1 ≤ n) (h : lkRcGt n rc) :
    lkRcIsLastRef rc = false := by
  unfold lkRcIsLastRef lkRcLastMt
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  rcases h with ⟨hgt, hlt⟩ | rfl
  · refine ⟨fun heq => ?_, fun heq => ?_⟩
    · rw [heq] at hgt; exact absurd hgt (by have : (1#32 : BitVec 32).toNat = 1 := rfl; omega)
    · rw [heq] at hlt; exact absurd hlt (by decide)
  · exact ⟨by decide, by decide⟩

/-- RC-non-decreasing heap extension (`H ⊆_heap H'` and every live object's `lkRcGt` margin is
preserved), satisfied by reflexivity, fresh allocations, `lk_inc`, and `lk_tc_set_err`! -/
@[expose] def LkHeapExt (H H' : LkHeapMap) : Prop :=
  H ⊆_heap H' ∧
  ∀ p o o' n, H p = some o → H' p = some o' → lkRcGt n o.hdr.rc → lkRcGt n o'.hdr.rc

theorem LkHeapExt.refl (H : LkHeapMap) : LkHeapExt H H :=
  ⟨LkHeapLe.refl H, fun _ _ _ _ h1 h2 hrc => by rw [h1] at h2; cases h2; exact hrc⟩

theorem LkHeapExt.trans {H1 H2 H3 : LkHeapMap} (h12 : LkHeapExt H1 H2) (h23 : LkHeapExt H2 H3) :
    LkHeapExt H1 H3 := by
  refine ⟨LkHeapLe.trans h12.1 h23.1, fun p o1 o3 n h1 h3 hrc => ?_⟩
  obtain ⟨o2, h2, _⟩ := h12.1 p o1 trivial h1
  exact h23.2 p o2 o3 n h2 h3 (h12.2 p o1 o2 n h1 h2 hrc)

theorem lkHeapExt_of_alloc {H : LkHeapMap} {q : BitVec 64} {obj : LkHeapObj}
    (hfresh : H q = none) : LkHeapExt H (H.insert q obj) := by
  refine ⟨lkHeapLe_of_alloc hfresh, fun p o o' n hp hp' hrc => ?_⟩
  have hne : p ≠ q := fun heq => by rw [heq, hfresh] at hp; cases hp
  simp only [LkHeapMap.insert, hne, ↓reduceIte, hp] at hp'
  cases hp'; exact hrc

/-! ## 3. Exact `LkWorklistDropOomSafe` Drop-Safety (`LkDecStep`, `LkDecDropSafe`) -/

/-- Concrete post-drop heap transition predicate matching real C0 `lkDecCoreSpec`:
1. Preserves surviving footprint `S` (`LkHeapLeOn S H H'`);
2. Preserves payloads of all surviving objects;
3. Leaves every object unreachable from `o` untouched (`H' p = H p`);
4. On non-last-ref `o` (`lkRcGt 1`), performs an in-place RC decrement on `o` only;
5. Leaves every immortal sticky object (`rc = lkRcStuckSt`) untouched (`H' p = H p`). -/
@[expose] def LkDecStep (S : BitVec 64 → Prop) (o : BitVec 64) (H H' : LkHeapMap) : Prop :=
  LkHeapLeOn S H H' ∧
  (∀ p o0 o', H p = some o0 → H' p = some o' → o'.pay = o0.pay) ∧
  (∀ p obj, H p = some obj → ¬ HeapReach H (fun q => q = o) p → H' p = some obj) ∧
  (∀ objA, H o = some objA → lkRcGt 1 objA.hdr.rc →
    (∀ p obj, p ≠ o → H p = some obj → H' p = some obj) ∧
    ∃ objA', H' o = some objA' ∧ (lkRcGt 2 objA.hdr.rc → lkRcGt 1 objA'.hdr.rc)) ∧
  (∀ p obj, H p = some obj → obj.hdr.rc = lkRcStuckSt → H' p = some obj)

theorem lkDecStep_anti {S S' : BitVec 64 → Prop} {o : BitVec 64} {H H' : LkHeapMap}
    (hsub : ∀ p, S' p → S p) (h : LkDecStep S o H H') : LkDecStep S' o H H' :=
  ⟨LkHeapLeOn.anti hsub h.1, h.2⟩

theorem lkDecStep_of_noop {S : BitVec 64 → Prop} {o : BitVec 64} {H : LkHeapMap}
    (hnone : H o = none) : LkDecStep S o H H :=
  ⟨LkHeapLeOn.refl S H,
   fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2; rfl,
   fun _ _ h _ => h,
   fun _ ho _ => (by rw [hnone] at ho; cases ho),
   fun _ _ h _ => h⟩

theorem lkDecStep_of_free {S : BitVec 64 → Prop} {H : LkHeapMap} {r : BitVec 64} {eo : LkHeapObj}
    (hr : H r = some eo) (hrc1 : eo.hdr.rc = 1#32) (hnot : ¬ S r) :
    LkDecStep S r H (H.erase r) := by
  refine ⟨lkHeapLeOn_of_free hnot, fun p o0 o' hp hp' => ?_,
    fun p obj hp hnr => ?_, fun objA ho hgt => ?_, fun p obj hp hst => ?_⟩
  · by_cases hpr : p = r
    · subst hpr; simp [LkHeapMap.erase] at hp'
    · simp only [LkHeapMap.erase, hpr, ↓reduceIte] at hp'; rw [hp] at hp'; cases hp'; rfl
  · have hne : p ≠ r := fun heq => hnr (heq ▸ TwoZoneReach.root rfl)
    simp [LkHeapMap.erase, hne, hp]
  · rw [hr] at ho; cases ho; rw [hrc1] at hgt
    rcases hgt with ⟨hgt1, _⟩ | hst
    · exact absurd hgt1 (by decide)
    · exact absurd hst (by decide)
  · have hne : p ≠ r := fun heq => by
      subst heq; rw [hr] at hp; cases hp; rw [hrc1] at hst; exact absurd hst (by decide)
    simp [LkHeapMap.erase, hne, hp]

theorem lkDecStep_of_shared {S : BitVec 64 → Prop} {H : LkHeapMap} {o : BitVec 64}
    {obj : LkHeapObj} (ho : H o = some obj) (_hgt : lkRcGt 1 obj.hdr.rc) :
    LkDecStep S o H (H.insert o { obj with hdr := lkDecRc1 obj.hdr }) := by
  have hrcUpd : { obj with hdr := lkDecRc1 obj.hdr } =
      { obj with hdr := { obj.hdr with rc := (lkDecRc1 obj.hdr).rc } } := by
    unfold lkDecRc1; split
    · rfl
    · split <;> rfl
  refine ⟨hrcUpd ▸ (lkHeapLe_of_rcUpdate ho).to_on, fun p o0 o' hp hp' => ?_,
    fun p obj0 hp hnr => ?_, fun objA hA _ => ?_, fun p obj0 hp hst => ?_⟩
  · by_cases hpo : p = o
    · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte] at hp'; cases hp'; rw [ho] at hp
      cases hp; rfl
    · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp'; rw [hp] at hp'; cases hp'; rfl
  · have hne : p ≠ o := fun heq => hnr (heq ▸ TwoZoneReach.root rfl)
    simp [LkHeapMap.insert, hne, hp]
  · rw [ho] at hA; cases hA
    refine ⟨fun p obj0 hne hp => by simp [LkHeapMap.insert, hne, hp],
      { obj with hdr := lkDecRc1 obj.hdr }, by simp [LkHeapMap.insert], fun hgt2 => ?_⟩
    rcases hgt2 with ⟨hlt, hub⟩ | hst
    · left
      have hcond : 1 < obj.hdr.rc.toNat ∧ obj.hdr.rc.toNat < 2 ^ 31 := ⟨by omega, hub⟩
      have hrcEq : (lkDecRc1 obj.hdr).rc = obj.hdr.rc - 1#32 := by
        unfold lkDecRc1; rw [ite_eq_left hcond]
      rw [hrcEq]
      have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
      have hsub : (obj.hdr.rc - 1#32).toNat = obj.hdr.rc.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1]
      omega
    · right
      dsimp only; unfold lkDecRc1
      rw [hst, ite_eq_right (by decide), ite_eq_right (by decide)]; exact hst
  · by_cases hpo : p = o
    · subst hpo; rw [ho] at hp; cases hp
      have hnoop : lkDecRc1 obj.hdr = obj.hdr := by
        unfold lkDecRc1; rw [hst, ite_eq_right (by decide), ite_eq_right (by decide)]
      simp [LkHeapMap.insert, hnoop]
    · simp [LkHeapMap.insert, hpo, hp]

theorem lkDecStep_of_stuck {S : BitVec 64 → Prop} {H : LkHeapMap} {o : BitVec 64}
    {obj : LkHeapObj} (ho : H o = some obj) (hst : obj.hdr.rc = lkRcStuckSt) :
    LkDecStep S o H H := by
  have h1 := lkDecStep_of_shared (S := S) ho (Or.inr hst)
  have hnoop : lkDecRc1 obj.hdr = obj.hdr := by
    unfold lkDecRc1; rw [hst, ite_eq_right (by decide), ite_eq_right (by decide)]
  have hins : H.insert o { obj with hdr := lkDecRc1 obj.hdr } = H := by
    funext q; unfold LkHeapMap.insert
    by_cases hq : q = o
    · subst hq; simp [hnoop, ho]
    · simp [hq]
  rwa [hins] at h1

private theorem lkDecChildrenOomPost_scalars {H_persist : LkPersistMap} :
    ∀ (cs : List (BitVec 64)) {H_heap : LkHeapMap} {Q : List (BitVec 64)} {H_queued : LkHeapMap}
      {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      (∀ c ∈ cs, c = 0#64 ∨ isTaggedScalar c = true) →
      P H_heap Q H_queued →
      LkDecChildrenOomPost H_persist H_heap Q H_queued cs P
  | [], _, _, _, _, _, hP => hP
  | c :: cs, _, _, _, _, hsc, hP => by
      dsimp only [LkDecChildrenOomPost, LkDecChildOomPost]
      rw [ite_eq_left (hsc c List.mem_cons_self)]
      exact lkDecChildrenOomPost_scalars cs (fun x hx => hsc x (List.mem_cons_of_mem c hx)) hP

private theorem lkDecChildOomPost_mono {H_heap Hq : LkHeapMap} {P : LkPersistMap}
    {Q : List (BitVec 64)} {c : BitVec 64}
    {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (himp : ∀ H1 Q1 Hq1, P1 H1 Q1 Hq1 → P2 H1 Q1 Hq1)
    (h : LkDecChildOomPost H_heap Hq P Q c P1) :
    LkDecChildOomPost H_heap Hq P Q c P2 := by
  unfold LkDecChildOomPost at h ⊢
  by_cases hsc : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hsc] at h ⊢; exact himp _ _ _ h
  · rw [ite_eq_right hsc] at h ⊢
    cases hP : P c with
    | some _ => simp only [hP] at h ⊢; exact himp _ _ _ h
    | none =>
      cases hH : H_heap c with
      | none => simp only [hP, hH] at h
      | some eo =>
        simp only [hP, hH] at h ⊢
        by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
        · rw [ite_eq_left hlast] at h ⊢; exact ⟨himp _ _ _ h.1, himp _ _ _ h.2⟩
        · rw [ite_eq_right hlast] at h ⊢; exact himp _ _ _ h

private theorem lkDecChildrenOomPost_mono {P : LkPersistMap} :
    ∀ (cs : List (BitVec 64)) {H_heap Hq : LkHeapMap} {Q : List (BitVec 64)}
      {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      (∀ H1 Q1 Hq1, P1 H1 Q1 Hq1 → P2 H1 Q1 Hq1) →
      LkDecChildrenOomPost P H_heap Q Hq cs P1 →
      LkDecChildrenOomPost P H_heap Q Hq cs P2
  | [], _, _, _, _, _, himp, h => himp _ _ _ h
  | _ :: cs, _, _, _, _, _, himp, h =>
      lkDecChildOomPost_mono (fun _ _ _ h1 => lkDecChildrenOomPost_mono cs himp h1) h

theorem lkWorklistDropOomSafe_mono {P : LkPersistMap} {Post1 Post2 : LkHeapMap → Prop}
    (himp : ∀ H, Post1 H → Post2 H) :
    ∀ (k : Nat) (p : BitVec 64) (eo : LkHeapObj) (H_heap : LkHeapMap) (Q : List (BitVec 64))
      (Hq : LkHeapMap),
      LkWorklistDropOomSafe P Post1 k p eo H_heap Q Hq →
      LkWorklistDropOomSafe P Post2 k p eo H_heap Q Hq
  | 0, _, _, _, _, _, h =>
      lkDecChildrenOomPost_mono _ (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, himp _ h3⟩) h
  | k + 1, _, _, _, _, _, h =>
      lkDecChildrenOomPost_mono _ (fun _ _ _ h1 => by
        rcases h1 with ⟨hq, hhq, hp⟩ | ⟨Q1', nxt, o_nxt, hq, hget, hrec⟩
        · exact Or.inl ⟨hq, hhq, himp _ hp⟩
        · exact Or.inr ⟨Q1', nxt, o_nxt, hq, hget,
            lkWorklistDropOomSafe_mono himp k _ _ _ _ _ hrec⟩) h

/-- Exact OOM-safe single-object RC-drop safety predicate relative to surviving footprint `S`
(immune to `rc = 1` surviving objects, diamond double-decrements, and cycles!). -/
@[expose] def LkDecDropSafe (H : LkHeapMap) (S : BitVec 64 → Prop) (o : BitVec 64) : Prop :=
  o = 0#64 ∨ isTaggedScalar o = true ∨
  (∃ obj, H o = some obj ∧ lkRcGt 1 obj.hdr.rc) ∨
  (∃ eo steps, H o = some eo ∧ lkRcIsLastRef eo.hdr.rc = true ∧
    LkWorklistDropOomSafe LkPersistMap.empty (LkDecStep S o H) steps o eo
      (H.erase o) [] LkHeapMap.empty)

theorem lkDecDropSafe_zero (H : LkHeapMap) (S : BitVec 64 → Prop) : LkDecDropSafe H S 0#64 :=
  Or.inl rfl

theorem lkDecDropSafe_one (H : LkHeapMap) (S : BitVec 64 → Prop) : LkDecDropSafe H S 1#64 :=
  Or.inr (Or.inl (by decide))

theorem lkDecDropSafe_of_shared {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    {obj : LkHeapObj} (ho : H o = some obj) (hgt : lkRcGt 1 obj.hdr.rc) :
    LkDecDropSafe H S o :=
  Or.inr (Or.inr (Or.inl ⟨obj, ho, hgt⟩))

theorem lkDecDropSafe_of_free_leaf {H : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    {eo : LkHeapObj} (hr : H r = some eo) (hrc1 : eo.hdr.rc = 1#32)
    (hsc : ∀ c ∈ eo.pay.children, c = 0#64 ∨ isTaggedScalar c = true) (hnot : ¬ S r) :
    LkDecDropSafe H S r :=
  Or.inr (Or.inr (Or.inr ⟨eo, 0, hr, by simp [lkRcIsLastRef, hrc1],
    lkDecChildrenOomPost_scalars eo.pay.children hsc ⟨rfl, rfl, lkDecStep_of_free hr hrc1 hnot⟩⟩))

theorem lkDecDropSafe_anti {H : LkHeapMap} {S S' : BitVec 64 → Prop} {o : BitVec 64}
    (hsub : ∀ p, S' p → S p) (h : LkDecDropSafe H S o) : LkDecDropSafe H S' o := by
  rcases h with rfl | hsc | hnr | ⟨eo, steps, ho, hlast, hdrop⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr (Or.inl hnr))
  · exact Or.inr (Or.inr (Or.inr ⟨eo, steps, ho, hlast,
      lkWorklistDropOomSafe_mono (fun _ hst => lkDecStep_anti hsub hst) steps _ _ _ _ _ hdrop⟩))

theorem lkDecDropSafe_liveAny {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    (h : LkDecDropSafe H S o) : LiveAnyIn H o := by
  rcases h with rfl | hsc | ⟨obj, ho, _⟩ | ⟨eo, _, ho, _, _⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr ⟨obj, ho⟩)
  · exact Or.inr (Or.inr ⟨eo, ho⟩)

/-! ## 4. Sequential Multi-Handle Drop Safety (`LkHandlesSafeR`, `LkHandlesStep`, `OwnedStateH`) -/

/-- Exact sequential post-drop transition over a list of handles `ptrs` (matching
`lkTcObjVecFreeSpec`'s forward loop and `lkExprMkProjSpec`'s 3-handle OOM drop). -/
inductive LkHandlesStep (invBase : LkHeapMap → BitVec 64 → Prop)
    (S : BitVec 64 → Prop) : List (BitVec 64) → LkHeapMap → LkHeapMap → Prop where
  | nil {H : LkHeapMap} : LkHandlesStep invBase S [] H H
  | cons {o : BitVec 64} {rest : List (BitVec 64)} {H H1 H2 : LkHeapMap} :
      LkHeapWf H → LkHeapNoDanglingH H →
      LkDecStep (HeapReach H (fun p => S p ∨ invBase H p ∨ p ∈ rest)) o H H1 →
      LkHeapWf H1 → LkHeapNoDanglingH H1 →
      LkHandlesStep invBase S rest H1 H2 →
      LkHandlesStep invBase S (o :: rest) H H2

theorem lkHandlesStep_leOn {invBase : LkHeapMap → BitVec 64 → Prop} {S : BitVec 64 → Prop}
    {ptrs : List (BitVec 64)} {H H' : LkHeapMap}
    (h : LkHandlesStep invBase S ptrs H H') : LkHeapLeOn S H H' := by
  induction h with
  | nil => exact LkHeapLeOn.refl S _
  | cons _ _ hst _ _ _ ih =>
    exact (hst.1.anti fun _ hp => TwoZoneReach.root (Or.inl hp)).trans ih

theorem lkHandlesStep_leOn_reach {invBase : LkHeapMap → BitVec 64 → Prop} {S : BitVec 64 → Prop}
    {ptrs : List (BitVec 64)} {H H' : LkHeapMap}
    (h : LkHandlesStep invBase S ptrs H H') : LkHeapLeOn (HeapReach H S) H H' := by
  induction h with
  | nil => exact LkHeapLeOn.refl _ _
  | cons _ _ hst _ _ _ ih =>
    have h1 : LkHeapLeOn (HeapReach _ S) _ _ :=
      hst.1.anti fun _ hp => heapReach_mono (fun _ hr => Or.inl hr) hp
    exact h1.trans (ih.anti fun _ hp => heapReach_mono_on h1 hp)

theorem lkHandlesStep_anti {invBase : LkHeapMap → BitVec 64 → Prop} {S S' : BitVec 64 → Prop}
    {ptrs : List (BitVec 64)} {H H' : LkHeapMap}
    (hsub : ∀ p, S' p → S p) (h : LkHandlesStep invBase S ptrs H H') :
    LkHandlesStep invBase S' ptrs H H' := by
  induction h with
  | nil => exact .nil
  | cons hwf hnd hst hwf1 hnd1 _ ih =>
    exact .cons hwf hnd
      (lkDecStep_anti (fun _ hp => heapReach_mono (fun _ hr => by
        rcases hr with hr | hr | hr
        · exact Or.inl (hsub _ hr)
        · exact Or.inr (Or.inl hr)
        · exact Or.inr (Or.inr hr)) hp) hst)
      hwf1 hnd1 ih

/-- Kripke-monotone sequential RC-drop safety of `hs` relative to caller footprint `S` and
internal invariant roots `invBase H` (matching `SF-2d`'s `LkHandlesSafe` plus `invBase`). -/
@[expose] def LkHandlesSafeR (invBase : LkHeapMap → BitVec 64 → Prop)
    (H : LkHeapMap) (S : BitVec 64 → Prop) : List (BitVec 64) → Prop
  | [] => True
  | o :: rest =>
    ∀ H0, LkHeapWf H0 → LkHeapNoDanglingH H0 → LkHeapExt H H0 →
      let Sfull := HeapReach H0 (fun p => S p ∨ invBase H0 p ∨ p ∈ rest)
      LkDecDropSafe H0 Sfull o ∧
      ∀ H', LkHeapWf H' → LkHeapNoDanglingH H' → LkDecStep Sfull o H0 H' →
        LkHandlesSafeR invBase H' S rest

theorem lkHandlesSafeR_mono_ext {invBase : LkHeapMap → BitVec 64 → Prop}
    {H H1 : LkHeapMap} {S : BitVec 64 → Prop} {hs : List (BitVec 64)}
    (hext : LkHeapExt H H1) (h : LkHandlesSafeR invBase H S hs) :
    LkHandlesSafeR invBase H1 S hs := by
  cases hs with
  | nil => trivial
  | cons o rest => intro H0 hwf0 hnd0 hext0; exact h H0 hwf0 hnd0 (LkHeapExt.trans hext hext0)

theorem lkHandlesSafeR_head_dropSafe {invBase : LkHeapMap → BitVec 64 → Prop}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64} {rest : List (BitVec 64)}
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H) (h : LkHandlesSafeR invBase H S (o :: rest)) :
    LkDecDropSafe H (HeapReach H (fun p => S p ∨ invBase H p ∨ p ∈ rest)) o :=
  (h H hwf hnd (LkHeapExt.refl H)).1

theorem lkHandlesSafeR_step_tail {invBase : LkHeapMap → BitVec 64 → Prop}
    {H H' : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64} {rest : List (BitVec 64)}
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (hwf' : LkHeapWf H') (hnd' : LkHeapNoDanglingH H')
    (h : LkHandlesSafeR invBase H S (o :: rest))
    (hst : LkDecStep (HeapReach H (fun p => S p ∨ invBase H p ∨ p ∈ rest)) o H H') :
    LkHandlesSafeR invBase H' S rest :=
  (h H hwf hnd (LkHeapExt.refl H)).2 H' hwf' hnd' hst

theorem lkHandlesSafeR_split_append {invBase : LkHeapMap → BitVec 64 → Prop}
    {H : LkHeapMap} {S : BitVec 64 → Prop} :
    ∀ {xs ys : List (BitVec 64)},
      LkHandlesSafeR invBase H S (xs ++ ys) →
      LkHandlesSafeR invBase H (fun p => S p ∨ p ∈ ys) xs
  | [], _, _ => trivial
  | o :: rest, ys, h => by
    intro H0 hwf0 hnd0 hext0
    have hEq : (fun p => S p ∨ invBase H0 p ∨ p ∈ rest ++ ys) =
        (fun p => (S p ∨ p ∈ ys) ∨ invBase H0 p ∨ p ∈ rest) := by
      funext p; apply propext; simp only [List.mem_append]
      exact ⟨fun h => by rcases h with h | h | h | h <;> simp [h],
             fun h => by rcases h with (h | h) | h | h <;> simp [h]⟩
    obtain ⟨hd, htl⟩ := h H0 hwf0 hnd0 hext0
    change LkDecDropSafe H0 (HeapReach H0 (fun p => S p ∨ invBase H0 p ∨ p ∈ rest ++ ys)) o at hd
    change ∀ H', LkHeapWf H' → LkHeapNoDanglingH H' →
      LkDecStep (HeapReach H0 (fun p => S p ∨ invBase H0 p ∨ p ∈ rest ++ ys)) o H0 H' →
      LkHandlesSafeR invBase H' S (rest ++ ys) at htl
    rw [hEq] at hd htl
    exact ⟨hd, fun H' hwf' hnd' hst => lkHandlesSafeR_split_append (htl H' hwf' hnd' hst)⟩

theorem lkHandlesSafeR_step_prefix {invBase : LkHeapMap → BitVec 64 → Prop}
    {S : BitVec 64 → Prop} :
    ∀ {xs ys : List (BitVec 64)} {H H' : LkHeapMap},
      LkHandlesSafeR invBase H S (xs ++ ys) →
      LkHandlesStep invBase (fun p => S p ∨ p ∈ ys) xs H H' →
      LkHandlesSafeR invBase H' S ys
  | [], _, _, _, h, hst => by cases hst; exact h
  | o :: rest, ys, H, H', h, hst => by
    cases hst with | @cons _ _ _ H1 _ hwf hnd hstep hwf1 hnd1 hrest =>
    have hEq : (fun p => (S p ∨ p ∈ ys) ∨ invBase H p ∨ p ∈ rest) =
        (fun p => S p ∨ invBase H p ∨ p ∈ rest ++ ys) := by
      funext p; apply propext; simp only [List.mem_append]
      exact ⟨fun h => by rcases h with (h | h) | h | h <;> simp [h],
             fun h => by rcases h with h | h | h | h <;> simp [h]⟩
    rw [hEq] at hstep
    exact lkHandlesSafeR_step_prefix (lkHandlesSafeR_step_tail hwf hnd hwf1 hnd1 h hstep) hrest

theorem liveFootprintH_of_leOn {S0 Sc : BitVec 64 → Prop} {H0 H : LkHeapMap}
    (hle : LkHeapLeOn S0 H0 H) (hsub : ∀ p, Sc p → S0 p) (hlf : LiveFootprintH H0 Sc) :
    LiveFootprintH H Sc := by
  refine ⟨fun p q hSp hedge => ?_, fun p hSp => liveAnyIn_mono_on hle (hsub p hSp) (hlf.2 p hSp)⟩
  rcases hedge with ⟨tag, objs, sc, hc, hmem⟩ | ⟨elems, ha, hmem⟩
  · rcases hc with ⟨hp0, hns, ⟨op, hp, htag, hoth, hpay⟩ | ⟨_, hpers, _⟩⟩
    · rcases hlf.2 p hSp with rfl | hsc | ⟨op0, hp00⟩
      · exact (hp0 rfl).elim
      · rw [hns] at hsc; cases hsc
      · obtain ⟨op', hp', hpayEq, htagEq, hothEq, _⟩ := hle p op0 (hsub p hSp) hp00
        rw [hp'] at hp; cases hp
        exact hlf.1 p q hSp (Or.inl ⟨tag, objs, sc,
          ⟨hp0, hns, Or.inl ⟨op0, hp00, htagEq ▸ htag, hothEq ▸ hoth, hpayEq ▸ hpay⟩⟩, hmem⟩)
    · cases hpers
  · rcases ha with ⟨hp0, hns, ⟨op, arrCap, hp, htag, hpay⟩ | ⟨_, _, _, hpers, _⟩⟩
    · rcases hlf.2 p hSp with rfl | hsc | ⟨op0, hp00⟩
      · exact (hp0 rfl).elim
      · rw [hns] at hsc; cases hsc
      · obtain ⟨op', hp', hpayEq, htagEq, _, _⟩ := hle p op0 (hsub p hSp) hp00
        rw [hp'] at hp; cases hp
        exact hlf.1 p q hSp (Or.inr ⟨elems,
          ⟨hp0, hns, Or.inl ⟨op0, arrCap, hp00, htagEq ▸ htag, hpayEq ▸ hpay⟩⟩, hmem⟩)
    · cases hpers

theorem lkHandlesSafeR_cons_scalar {invBase : LkHeapMap → BitVec 64 → Prop}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64} {rest : List (BitVec 64)}
    (hsc : o = 0#64 ∨ isTaggedScalar o = true) (h : LkHandlesSafeR invBase H S rest) :
    LkHandlesSafeR invBase H S (o :: rest) := by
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
  exact lkHandlesSafeR_mono_ext (LkHeapExt.trans hext0 hExt) h

theorem lkHandlesSafeR_insert_scalar {invBase : LkHeapMap → BitVec 64 → Prop}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    (hsc : o = 0#64 ∨ isTaggedScalar o = true) :
    ∀ {hs1 hs2 : List (BitVec 64)},
      LkHandlesSafeR invBase H S (hs1 ++ hs2) →
      LkHandlesSafeR invBase H S (hs1 ++ o :: hs2)
  | [], _, h => lkHandlesSafeR_cons_scalar hsc h
  | x :: rest, hs2, h => by
    intro H0 hwf0 hnd0 hext0
    obtain ⟨hd, htl⟩ := h H0 hwf0 hnd0 hext0
    have hSub : ∀ p, HeapReach H0 (fun q => S q ∨ invBase H0 q ∨ q ∈ rest ++ o :: hs2) p →
        HeapReach H0 (fun q => S q ∨ invBase H0 q ∨ q ∈ rest ++ hs2) p ∨ p = o := by
      intro p hp
      induction hp with
      | root hr =>
        rcases hr with hS | hB | hmem
        · exact Or.inl (TwoZoneReach.root (Or.inl hS))
        · exact Or.inl (TwoZoneReach.root (Or.inr (Or.inl hB)))
        · simp only [List.mem_append, List.mem_cons] at hmem
          rcases hmem with h1 | rfl | h2
          · exact Or.inl (TwoZoneReach.root (Or.inr (Or.inr (List.mem_append_left _ h1))))
          · exact Or.inr rfl
          · exact Or.inl (TwoZoneReach.root (Or.inr (Or.inr (List.mem_append_right _ h2))))
      | step _ he ih =>
        rcases ih with ih1 | rfl
        · exact Or.inl (TwoZoneReach.step ih1 he)
        · rcases he with ⟨_, _, _, ⟨ho0, hns, _⟩, _⟩ | ⟨_, ⟨ho0, hns, _⟩, _⟩
          · rcases hsc with rfl | hs
            · exact (ho0 rfl).elim
            · rw [hns] at hs; cases hs
          · rcases hsc with rfl | hs
            · exact (ho0 rfl).elim
            · rw [hns] at hs; cases hs
    have hLeEq : ∀ H',
        LkHeapLeOn (HeapReach H0 (fun q => S q ∨ invBase H0 q ∨ q ∈ rest ++ hs2)) H0 H' →
        LkHeapLeOn (HeapReach H0 (fun q => S q ∨ invBase H0 q ∨ q ∈ rest ++ o :: hs2)) H0 H' := by
      intro H' hle p obj hp ho
      rcases hSub p hp with hp1 | rfl
      · exact hle p obj hp1 ho
      · rcases hsc with rfl | hs
        · exact ((hwf0 0#64 obj ho).1 rfl).elim
        · rw [(hwf0 _ obj ho).2] at hs; cases hs
    have hd' : LkDecDropSafe H0
        (HeapReach H0 (fun q => S q ∨ invBase H0 q ∨ q ∈ rest ++ o :: hs2)) x := by
      rcases hd with rfl | hxs | hsh | ⟨eo, steps, hxo, hlast, hdrop⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hxs)
      · exact Or.inr (Or.inr (Or.inl hsh))
      · exact Or.inr (Or.inr (Or.inr ⟨eo, steps, hxo, hlast,
          lkWorklistDropOomSafe_mono (fun H' hst => ⟨hLeEq H' hst.1, hst.2⟩)
            steps _ _ _ _ _ hdrop⟩))
    refine ⟨hd', fun H' hwf' hnd' hst => ?_⟩
    have hst' : LkDecStep (HeapReach H0 (fun q => S q ∨ invBase H0 q ∨ q ∈ rest ++ hs2)) x H0 H' :=
      lkDecStep_anti (fun _ hp => heapReach_mono (fun _ hr => by
        rcases hr with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · rcases List.mem_append.mp h3 with ha | hb
          · exact Or.inr (Or.inr (List.mem_append_left _ ha))
          · exact Or.inr (Or.inr (List.mem_append_right _ (List.mem_cons_of_mem o hb)))) hp) hst
    exact lkHandlesSafeR_insert_scalar hsc (htl H' hwf' hnd' hst')

/-- Borrowing heap step relative to `invBase` and caller footprint `S`:
preserves `LkHeapLeOn S H H'` AND preserves any caller-owned `LkHandlesSafeR` list inside `S`. -/
@[expose] def BorrowStepH (invBase : LkHeapMap → BitVec 64 → Prop)
    (S : BitVec 64 → Prop) (H H' : LkHeapMap) : Prop :=
  LkHeapLeOn S H H' ∧
  ∀ (Sc : BitVec 64 → Prop) (hs : List (BitVec 64)),
    LiveFootprintH H Sc → (∀ p, Sc p → S p) → (∀ x ∈ hs, S x) →
    LkHandlesSafeR invBase H Sc hs → LkHandlesSafeR invBase H' Sc hs

theorem borrowStepH_refl (invBase : LkHeapMap → BitVec 64 → Prop)
    (S : BitVec 64 → Prop) (H : LkHeapMap) : BorrowStepH invBase S H H :=
  ⟨LkHeapLeOn.refl S H, fun _ _ _ _ _ h => h⟩

theorem borrowStepH_of_heapExt {invBase : LkHeapMap → BitVec 64 → Prop}
    {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hext : LkHeapExt H H') :
    BorrowStepH invBase S H H' :=
  ⟨hext.1.to_on, fun _ _ _ _ _ h => lkHandlesSafeR_mono_ext hext h⟩

theorem borrowStepH_anti {invBase : LkHeapMap → BitVec 64 → Prop}
    {S S' : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hsub : ∀ p, S' p → S p) (h : BorrowStepH invBase S H H') :
    BorrowStepH invBase S' H H' :=
  ⟨h.1.anti hsub, fun Sc hs hlf hSc hhs hsSafe =>
    h.2 Sc hs hlf (fun _ hp => hsub _ (hSc _ hp)) (fun _ hx => hsub _ (hhs _ hx)) hsSafe⟩

theorem borrowStepH_trans {invBase : LkHeapMap → BitVec 64 → Prop}
    {S : BitVec 64 → Prop} {H1 H2 H3 : LkHeapMap}
    (h12 : BorrowStepH invBase S H1 H2) (h23 : BorrowStepH invBase S H2 H3) :
    BorrowStepH invBase S H1 H3 :=
  ⟨h12.1.trans h23.1, fun Sc hs hlf hSc hhs hsSafe =>
    h23.2 Sc hs (liveFootprintH_of_leOn h12.1 hSc hlf) hSc hhs (h12.2 Sc hs hlf hSc hhs hsSafe)⟩

/-- Fresh-owned return contract: `BorrowStepH` on `S`, plus `r` is drop-safe relative to
`S ∪ invBase H'` AND inserts cleanly at ANY position `hs1 ++ r :: hs2` of caller handles! -/
@[expose] def FreshOwnedH (invBase : LkHeapMap → BitVec 64 → Prop)
    (H H' : LkHeapMap) (S : BitVec 64 → Prop) (r : BitVec 64) : Prop :=
  BorrowStepH invBase S H H' ∧
  LkDecDropSafe H' (HeapReach H' (fun p => S p ∨ invBase H' p)) r ∧
  (∀ (Sc : BitVec 64 → Prop) (hs1 hs2 : List (BitVec 64)),
    LiveFootprintH H Sc → (∀ p, Sc p → S p) → (∀ x ∈ hs1 ++ hs2, S x) →
    LkHandlesSafeR invBase H Sc (hs1 ++ hs2) →
    LkHandlesSafeR invBase H' Sc (hs1 ++ r :: hs2))

theorem freshOwnedH_anti {invBase : LkHeapMap → BitVec 64 → Prop}
    {H H' : LkHeapMap} {S S' : BitVec 64 → Prop} {r : BitVec 64}
    (hsub : ∀ p, S' p → S p) (h : FreshOwnedH invBase H H' S r) :
    FreshOwnedH invBase H H' S' r :=
  ⟨borrowStepH_anti hsub h.1,
   lkDecDropSafe_anti (fun _ hp => heapReach_mono (fun _ hr => hr.elim (Or.inl ∘ hsub _) Or.inr) hp)
     h.2.1,
   fun Sc hs1 hs2 hlf hSc hhs hsSafe =>
     h.2.2 Sc hs1 hs2 hlf (fun _ hp => hsub _ (hSc _ hp)) (fun _ hx => hsub _ (hhs _ hx)) hsSafe⟩

/-- Subgraph rooted at `o` whose every reachable object is immortal (`rc = lkRcStuckSt`). -/
@[expose] def StuckSubgraphH (H : LkHeapMap) (o : BitVec 64) : Prop :=
  ∀ q, HeapReach H (fun r => r = o) q →
    q = 0#64 ∨ isTaggedScalar q = true ∨ ∃ obj, H q = some obj ∧ obj.hdr.rc = lkRcStuckSt

theorem stuckSubgraphH_mono_ext {H H0 : LkHeapMap} {o : BitVec 64}
    (hext : LkHeapExt H H0) (h : StuckSubgraphH H o) :
    StuckSubgraphH H0 o := by
  have hreach : ∀ q, HeapReach H0 (fun r => r = o) q → HeapReach H (fun r => r = o) q := by
    intro q hq
    induction hq with
    | root hr => exact TwoZoneReach.root hr
    | @step a b _ he ih =>
      rcases h a ih with rfl | hsc | ⟨obj, ha, _⟩
      · rcases he with ⟨_, _, _, ⟨h0, _, _⟩, _⟩ | ⟨_, ⟨h0, _, _⟩, _⟩ <;> exact (h0 rfl).elim
      · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
          (rw [hns] at hsc; cases hsc)
      · obtain ⟨obj0, ha0, hpay, htag, hoth, _⟩ := hext.1 a obj trivial ha
        refine TwoZoneReach.step ih ?_
        rcases he with ⟨tag, objs, sc, ⟨haNe, hans, ⟨op, hop, ht, ho, hp⟩ | ⟨_, hpers, _⟩⟩, hmem⟩ |
            ⟨elems, ⟨haNe, hans, ⟨op, cap, hop, ht, hp⟩ | ⟨_, _, _, hpers, _⟩⟩, hmem⟩
        · rw [ha0] at hop; cases hop
          exact Or.inl ⟨tag, objs, sc,
            ⟨haNe, hans, Or.inl ⟨obj, ha, htag ▸ ht, hoth ▸ ho, hpay ▸ hp⟩⟩, hmem⟩
        · cases hpers
        · rw [ha0] at hop; cases hop
          exact Or.inr ⟨elems,
            ⟨haNe, hans, Or.inl ⟨obj, cap, ha, htag ▸ ht, hpay ▸ hp⟩⟩, hmem⟩
        · cases hpers
  intro q hq
  rcases h q (hreach q hq) with rfl | hsc | ⟨obj, hqH, hst⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · obtain ⟨obj0, hq0, _⟩ := hext.1 q obj trivial hqH
    have hgt := hext.2 q obj obj0 (2 ^ 31) hqH hq0 (Or.inr hst)
    rcases hgt with ⟨hgt1, hlt1⟩ | hst0
    · omega
    · exact Or.inr (Or.inr ⟨obj0, hq0, hst0⟩)

theorem stuckSubgraphH_mono_dec {S : BitVec 64 → Prop} {x o : BitVec 64} {H0 H' : LkHeapMap}
    (hst : LkDecStep S x H0 H') (h : StuckSubgraphH H0 o) : StuckSubgraphH H' o := by
  have hreach : ∀ q, HeapReach H' (fun r => r = o) q → HeapReach H0 (fun r => r = o) q := by
    intro q hq
    induction hq with
    | root hr => exact TwoZoneReach.root hr
    | @step a b _ he ih =>
      rcases h a ih with rfl | hsc | ⟨obj, ha0, hrc⟩
      · rcases he with ⟨_, _, _, ⟨h0, _, _⟩, _⟩ | ⟨_, ⟨h0, _, _⟩, _⟩ <;> exact (h0 rfl).elim
      · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
          (rw [hns] at hsc; cases hsc)
      · have ha' : H' a = some obj := hst.2.2.2.2 a obj ha0 hrc
        refine TwoZoneReach.step ih ?_
        rcases he with ⟨tag, objs, sc, ⟨haNe, hans, ⟨op, hop, ht, ho, hp⟩ | ⟨_, hpers, _⟩⟩, hmem⟩ |
            ⟨elems, ⟨haNe, hans, ⟨op, cap, hop, ht, hp⟩ | ⟨_, _, _, hpers, _⟩⟩, hmem⟩
        · rw [ha'] at hop; cases hop
          exact Or.inl ⟨tag, objs, sc, ⟨haNe, hans, Or.inl ⟨obj, ha0, ht, ho, hp⟩⟩, hmem⟩
        · cases hpers
        · rw [ha'] at hop; cases hop
          exact Or.inr ⟨elems, ⟨haNe, hans, Or.inl ⟨obj, cap, ha0, ht, hp⟩⟩, hmem⟩
        · cases hpers
  intro q hq
  rcases h q (hreach q hq) with rfl | hsc | ⟨obj, hq0, hrc⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr ⟨obj, hst.2.2.2.2 q obj hq0 hrc, hrc⟩)

theorem lkHandlesSafeR_insert_stuck {invBase : LkHeapMap → BitVec 64 → Prop}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    (hstuck : StuckSubgraphH H o) :
    ∀ {hs1 hs2 : List (BitVec 64)},
      LkHandlesSafeR invBase H S (hs1 ++ hs2) →
      LkHandlesSafeR invBase H S (hs1 ++ o :: hs2)
  | [], hs2, h => by
    intro H0 hwf0 hnd0 hext0
    have hst0 := stuckSubgraphH_mono_ext hext0 hstuck
    rcases hst0 o (TwoZoneReach.root rfl) with rfl | hsc | ⟨obj0, ho0, hrc0⟩
    · exact lkHandlesSafeR_cons_scalar (Or.inl rfl) h H0 hwf0 hnd0 hext0
    · exact lkHandlesSafeR_cons_scalar (Or.inr hsc) h H0 hwf0 hnd0 hext0
    · refine ⟨lkDecDropSafe_of_shared ho0 (Or.inr hrc0), fun H' _ _ hst => ?_⟩
      have hall : ∀ p obj, H0 p = some obj → H' p = some obj := fun p obj hp => by
        by_cases hpo : p = o
        · subst hpo; rw [ho0] at hp; injection hp with hEq; subst hEq
          exact hst.2.2.2.2 _ _ ho0 hrc0
        · exact (hst.2.2.2.1 obj0 ho0 (Or.inr hrc0)).1 p obj hpo hp
      have hExt : LkHeapExt H0 H' :=
        ⟨fun p obj _ hp => ⟨obj, hall p obj hp, rfl, rfl, rfl, rfl⟩,
         fun p obj obj' _ hp hp' hrc => by rw [hall p obj hp] at hp'; cases hp'; exact hrc⟩
      exact lkHandlesSafeR_mono_ext (LkHeapExt.trans hext0 hExt) h
  | x :: rest, hs2, h => by
    intro H0 hwf0 hnd0 hext0
    have hst0 := stuckSubgraphH_mono_ext hext0 hstuck
    obtain ⟨hd, htl⟩ := h H0 hwf0 hnd0 hext0
    have hSub : ∀ p, HeapReach H0 (fun q => S q ∨ invBase H0 q ∨ q ∈ rest ++ o :: hs2) p →
        HeapReach H0 (fun q => S q ∨ invBase H0 q ∨ q ∈ rest ++ hs2) p ∨
        HeapReach H0 (fun q => q = o) p := by
      intro p hp
      induction hp with
      | root hr =>
        rcases hr with hS | hB | hmem
        · exact Or.inl (TwoZoneReach.root (Or.inl hS))
        · exact Or.inl (TwoZoneReach.root (Or.inr (Or.inl hB)))
        · simp only [List.mem_append, List.mem_cons] at hmem
          rcases hmem with h1 | rfl | h2
          · exact Or.inl (TwoZoneReach.root (Or.inr (Or.inr (List.mem_append_left _ h1))))
          · exact Or.inr (TwoZoneReach.root rfl)
          · exact Or.inl (TwoZoneReach.root (Or.inr (Or.inr (List.mem_append_right _ h2))))
      | step _ he ih =>
        rcases ih with ih1 | ih2
        · exact Or.inl (TwoZoneReach.step ih1 he)
        · exact Or.inr (TwoZoneReach.step ih2 he)
    have hLeEq : ∀ H',
        LkDecStep (HeapReach H0 (fun q => S q ∨ invBase H0 q ∨ q ∈ rest ++ hs2)) x H0 H' →
        LkHeapLeOn (HeapReach H0 (fun q => S q ∨ invBase H0 q ∨ q ∈ rest ++ o :: hs2)) H0 H' := by
      intro H' hst p obj hp ho
      rcases hSub p hp with hp1 | hp2
      · exact hst.1 p obj hp1 ho
      · rcases hst0 p hp2 with rfl | hsc | ⟨obj0, hp0, hrc0⟩
        · exact ((hwf0 0#64 obj ho).1 rfl).elim
        · rw [(hwf0 _ obj ho).2] at hsc; cases hsc
        · rw [hp0] at ho; injection ho with hEq; subst hEq
          exact ⟨obj0, hst.2.2.2.2 p obj0 hp0 hrc0, rfl, rfl, rfl, rfl⟩
    have hd' : LkDecDropSafe H0
        (HeapReach H0 (fun q => S q ∨ invBase H0 q ∨ q ∈ rest ++ o :: hs2)) x := by
      rcases hd with rfl | hxs | hsh | ⟨eo, steps, hxo, hlast, hdrop⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hxs)
      · exact Or.inr (Or.inr (Or.inl hsh))
      · exact Or.inr (Or.inr (Or.inr ⟨eo, steps, hxo, hlast,
          lkWorklistDropOomSafe_mono (fun H' hst => ⟨hLeEq H' hst, hst.2⟩)
            steps _ _ _ _ _ hdrop⟩))
    refine ⟨hd', fun H' hwf' hnd' hst => ?_⟩
    have hst' : LkDecStep (HeapReach H0 (fun q => S q ∨ invBase H0 q ∨ q ∈ rest ++ hs2)) x H0 H' :=
      lkDecStep_anti (fun _ hp => heapReach_mono (fun _ hr => by
        rcases hr with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · rcases List.mem_append.mp h3 with ha | hb
          · exact Or.inr (Or.inr (List.mem_append_left _ ha))
          · exact Or.inr (Or.inr (List.mem_append_right _ (List.mem_cons_of_mem o hb)))) hp) hst
    exact lkHandlesSafeR_insert_stuck (stuckSubgraphH_mono_dec hst hst0) (htl H' hwf' hnd' hst')

theorem freshOwnedH_of_stuck {invBase : LkHeapMap → BitVec 64 → Prop}
    {H H' : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    (hext : LkHeapExt H H') (hstuck : StuckSubgraphH H' o) :
    FreshOwnedH invBase H H' S o :=
  ⟨borrowStepH_of_heapExt hext,
   (hstuck o (TwoZoneReach.root rfl)).elim (fun h0 => h0 ▸ Or.inl rfl) fun h =>
     h.elim (fun hsc => Or.inr (Or.inl hsc)) fun ⟨_, ho, hrc⟩ =>
       lkDecDropSafe_of_shared ho (Or.inr hrc),
   fun _ _ _ _ _ _ h => lkHandlesSafeR_insert_stuck hstuck (lkHandlesSafeR_mono_ext hext h)⟩

theorem freshOwnedH_of_scalar {invBase : LkHeapMap → BitVec 64 → Prop}
    {H H' : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    (hext : LkHeapExt H H') (hsc : r = 0#64 ∨ isTaggedScalar r = true) :
    FreshOwnedH invBase H H' S r :=
  ⟨borrowStepH_of_heapExt hext,
   hsc.elim (fun h0 => h0 ▸ Or.inl rfl) (fun hs => Or.inr (Or.inl hs)),
   fun _ _ _ _ _ _ h => lkHandlesSafeR_insert_scalar hsc (lkHandlesSafeR_mono_ext hext h)⟩

theorem borrowStepH_of_fresh_dec {invBase : LkHeapMap → BitVec 64 → Prop}
    {S : BitVec 64 → Prop} {H H1 H2 : LkHeapMap} {r : BitVec 64}
    (hwf1 : LkHeapWf H1) (hnd1 : LkHeapNoDanglingH H1)
    (hwf2 : LkHeapWf H2) (hnd2 : LkHeapNoDanglingH H2)
    (hF : FreshOwnedH invBase H H1 S r)
    (hDec : LkDecStep (HeapReach H1 (fun p => S p ∨ invBase H1 p)) r H1 H2) :
    BorrowStepH invBase S H H2 := by
  refine ⟨hF.1.1.trans (hDec.1.anti fun _ hp => TwoZoneReach.root (Or.inl hp)),
    fun Sc hs hlf hSc hhs hSafe => ?_⟩
  have h1 : LkHandlesSafeR invBase H1 Sc (r :: hs) :=
    hF.2.2 Sc [] hs hlf hSc hhs hSafe
  have hst' : LkDecStep (HeapReach H1 (fun p => Sc p ∨ invBase H1 p ∨ p ∈ hs)) r H1 H2 :=
    lkDecStep_anti (fun _ hp => heapReach_mono (fun p hr => by
      rcases hr with h1 | h2 | h3
      · exact Or.inl (hSc p h1)
      · exact Or.inr h2
      · exact Or.inl (hhs p h3)) hp) hDec
  exact lkHandlesSafeR_step_tail hwf1 hnd1 hwf2 hnd2 h1 hst'

/-- Unified local owned-handle state from entry `(H0, S0)` to current heap `H` owning `loc`
(and optional final return handle `ret` placed at any caller slot `hs1 ++ r :: hs2`). -/
@[expose] def OwnedStateRetH (invBase : LkHeapMap → BitVec 64 → Prop)
    (S0 : BitVec 64 → Prop) (H0 H : LkHeapMap)
    (loc : List (BitVec 64)) (ret : Option (BitVec 64)) : Prop :=
  LkHeapLeOn S0 H0 H ∧
  (∀ (Sc : BitVec 64 → Prop) (hs : List (BitVec 64)),
    LiveFootprintH H0 Sc → (∀ p, Sc p → S0 p) → (∀ x ∈ hs, S0 x) →
    LkHandlesSafeR invBase H0 Sc hs → LkHandlesSafeR invBase H Sc (loc ++ hs)) ∧
  (∀ r, ret = some r → ∀ (Sc : BitVec 64 → Prop) (hs1 hs2 : List (BitVec 64)),
    LiveFootprintH H0 Sc → (∀ p, Sc p → S0 p) → (∀ x ∈ hs1 ++ hs2, S0 x) →
    LkHandlesSafeR invBase H0 Sc (hs1 ++ hs2) →
    LkHandlesSafeR invBase H Sc (loc ++ hs1 ++ r :: hs2))

/-- Local owned-handle state with no pending return handle (`ret = none`). -/
abbrev OwnedStateH (invBase : LkHeapMap → BitVec 64 → Prop)
    (S0 : BitVec 64 → Prop) (H0 H : LkHeapMap) (loc : List (BitVec 64)) : Prop :=
  OwnedStateRetH invBase S0 H0 H loc none

theorem ownedStateH_refl (invBase : LkHeapMap → BitVec 64 → Prop)
    (S0 : BitVec 64 → Prop) (H0 : LkHeapMap) : OwnedStateH invBase S0 H0 H0 [] :=
  ⟨LkHeapLeOn.refl S0 H0, fun _ _ _ _ _ h => h, fun _ hc => by cases hc⟩

theorem ownedStateH_to_borrow {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 : BitVec 64 → Prop} {H0 H : LkHeapMap} (h : OwnedStateH invBase S0 H0 H []) :
    BorrowStepH invBase S0 H0 H :=
  ⟨h.1, fun Sc hs hlf hSc hhs hSafe => h.2.1 Sc hs hlf hSc hhs hSafe⟩

theorem ownedStateRetH_heapExt {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 : BitVec 64 → Prop} {H0 H H' : LkHeapMap} {loc : List (BitVec 64)}
    {ret : Option (BitVec 64)}
    (h : OwnedStateRetH invBase S0 H0 H loc ret) (hext : LkHeapExt H H') :
    OwnedStateRetH invBase S0 H0 H' loc ret :=
  ⟨h.1.trans hext.1.to_on,
   fun Sc hs hlf hSc hhs hSafe => lkHandlesSafeR_mono_ext hext (h.2.1 Sc hs hlf hSc hhs hSafe),
   fun r hr Sc hs1 hs2 hlf hSc hhs hSafe =>
     lkHandlesSafeR_mono_ext hext (h.2.2 r hr Sc hs1 hs2 hlf hSc hhs hSafe)⟩

theorem ownedStateRetH_borrow {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 Scur : BitVec 64 → Prop} {H0 H H' : LkHeapMap} {loc : List (BitVec 64)}
    {ret : Option (BitVec 64)}
    (h : OwnedStateRetH invBase S0 H0 H loc ret)
    (hS : ∀ p, S0 p → Scur p) (hloc : ∀ x ∈ loc, Scur x)
    (hret : ∀ r, ret = some r → Scur r)
    (hb : BorrowStepH invBase Scur H H') :
    OwnedStateRetH invBase S0 H0 H' loc ret := by
  refine ⟨h.1.trans (hb.1.anti hS), fun Sc hs hlf hSc hhs hSafe => ?_,
    fun r hr Sc hs1 hs2 hlf hSc hhs hSafe => ?_⟩
  · have hlfH : LiveFootprintH H Sc := liveFootprintH_of_leOn h.1 hSc hlf
    refine hb.2 Sc (loc ++ hs) hlfH (fun _ hp => hS _ (hSc _ hp)) (fun x hx => ?_)
      (h.2.1 Sc hs hlf hSc hhs hSafe)
    rcases List.mem_append.mp hx with h1 | h2
    · exact hloc x h1
    · exact hS x (hhs x h2)
  · have hlfH : LiveFootprintH H Sc := liveFootprintH_of_leOn h.1 hSc hlf
    refine hb.2 Sc _ hlfH (fun _ hp => hS _ (hSc _ hp)) (fun x hx => ?_)
      (h.2.2 r hr Sc hs1 hs2 hlf hSc hhs hSafe)
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with (h1 | h2) | rfl | h4
    · exact hloc x h1
    · exact hS x (hhs x (List.mem_append_left _ h2))
    · exact hret _ hr
    · exact hS x (hhs x (List.mem_append_right _ h4))

theorem ownedStateH_push_fresh {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 Scur : BitVec 64 → Prop} {H0 H H' : LkHeapMap} {loc1 loc2 : List (BitVec 64)}
    {r : BitVec 64}
    (h : OwnedStateH invBase S0 H0 H (loc1 ++ loc2))
    (hS : ∀ p, S0 p → Scur p) (hloc : ∀ x ∈ loc1 ++ loc2, Scur x)
    (hf : FreshOwnedH invBase H H' Scur r) :
    OwnedStateH invBase S0 H0 H' (loc1 ++ r :: loc2) := by
  refine ⟨h.1.trans (hf.1.1.anti hS), fun Sc hs hlf hSc hhs hSafe => ?_, fun _ hc => by cases hc⟩
  have hlfH : LiveFootprintH H Sc := liveFootprintH_of_leOn h.1 hSc hlf
  have hPrev : LkHandlesSafeR invBase H Sc (loc1 ++ (loc2 ++ hs)) := by
    simpa [List.append_assoc] using h.2.1 Sc hs hlf hSc hhs hSafe
  have hAll : ∀ x ∈ loc1 ++ (loc2 ++ hs), Scur x := fun x hx => by
    simp only [List.mem_append] at hx
    rcases hx with h1 | h2 | h3
    · exact hloc x (List.mem_append_left _ h1)
    · exact hloc x (List.mem_append_right _ h2)
    · exact hS x (hhs x h3)
  simpa [List.append_assoc] using hf.2.2 Sc loc1 (loc2 ++ hs) hlfH
    (fun _ hp => hS _ (hSc _ hp)) hAll hPrev

theorem ownedStateH_to_ret {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 Scur : BitVec 64 → Prop} {H0 H H' : LkHeapMap} {loc : List (BitVec 64)} {r : BitVec 64}
    (h : OwnedStateH invBase S0 H0 H loc)
    (hS : ∀ p, S0 p → Scur p) (hloc : ∀ x ∈ loc, Scur x)
    (hf : FreshOwnedH invBase H H' Scur r) :
    OwnedStateRetH invBase S0 H0 H' loc (some r) := by
  have hB := ownedStateRetH_borrow h hS hloc (fun _ hc => by cases hc) hf.1
  refine ⟨hB.1, hB.2.1, fun r' hr' Sc hs1 hs2 hlf hSc hhs hSafe => ?_⟩
  cases hr'
  have hlfH : LiveFootprintH H Sc := liveFootprintH_of_leOn h.1 hSc hlf
  have hPrev : LkHandlesSafeR invBase H Sc ((loc ++ hs1) ++ hs2) := by
    simpa [List.append_assoc] using h.2.1 Sc (hs1 ++ hs2) hlf hSc hhs hSafe
  have hAll : ∀ x ∈ (loc ++ hs1) ++ hs2, Scur x := fun x hx => by
    simp only [List.mem_append] at hx
    rcases hx with (h1 | h2) | h3
    · exact hloc x h1
    · exact hS x (hhs x (List.mem_append_left _ h2))
    · exact hS x (hhs x (List.mem_append_right _ h3))
  simpa [List.append_assoc] using hf.2.2 Sc (loc ++ hs1) hs2 hlfH
    (fun _ hp => hS _ (hSc _ hp)) hAll hPrev

theorem ownedStateRetH_head_dropSafe {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 : BitVec 64 → Prop} {H0 H : LkHeapMap} {o : BitVec 64} {rest : List (BitVec 64)}
    {ret : Option (BitVec 64)}
    (hlf0 : LiveFootprintH H0 S0) (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (h : OwnedStateRetH invBase S0 H0 H (o :: rest) ret) :
    LkDecDropSafe H (HeapReach H (fun p =>
      S0 p ∨ invBase H p ∨ p ∈ rest ++ ret.toList)) o := by
  cases ret with
  | none =>
    have hSafe : LkHandlesSafeR invBase H S0 (o :: rest) := by
      simpa using h.2.1 S0 [] hlf0 (fun _ hp => hp) (fun _ hx => by cases hx) trivial
    simpa using lkHandlesSafeR_head_dropSafe hwf hnd hSafe
  | some r =>
    have hSafe : LkHandlesSafeR invBase H S0 (o :: (rest ++ [r])) := by
      simpa [List.append_assoc] using
        h.2.2 r rfl S0 [] [] hlf0 (fun _ hp => hp) (fun _ hx => by cases hx) trivial
    exact lkHandlesSafeR_head_dropSafe hwf hnd hSafe

theorem ownedStateRetH_pop_dec {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 : BitVec 64 → Prop} {H0 H H' : LkHeapMap} {o : BitVec 64} {rest : List (BitVec 64)}
    {ret : Option (BitVec 64)}
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (hwf' : LkHeapWf H') (hnd' : LkHeapNoDanglingH H')
    (h : OwnedStateRetH invBase S0 H0 H (o :: rest) ret)
    (hst : LkDecStep (HeapReach H (fun p =>
      S0 p ∨ invBase H p ∨ p ∈ rest ++ ret.toList)) o H H') :
    OwnedStateRetH invBase S0 H0 H' rest ret := by
  refine ⟨h.1.trans (hst.1.anti fun _ hp => TwoZoneReach.root (Or.inl hp)),
    fun Sc hs hlf hSc hhs hSafe => ?_,
    fun r hr Sc hs1 hs2 hlf hSc hhs hSafe => ?_⟩
  · have hPrev : LkHandlesSafeR invBase H Sc (o :: (rest ++ hs)) := h.2.1 Sc hs hlf hSc hhs hSafe
    have hst' : LkDecStep (HeapReach H (fun p => Sc p ∨ invBase H p ∨ p ∈ rest ++ hs)) o H H' :=
      lkDecStep_anti (fun _ hp => heapReach_mono (fun p hr => by
        rcases hr with h1 | h2 | h3
        · exact Or.inl (hSc p h1)
        · exact Or.inr (Or.inl h2)
        · rcases List.mem_append.mp h3 with ha | hb
          · exact Or.inr (Or.inr (List.mem_append_left _ ha))
          · exact Or.inl (hhs p hb)) hp) hst
    exact lkHandlesSafeR_step_tail hwf hnd hwf' hnd' hPrev hst'
  · subst hr
    have hPrev : LkHandlesSafeR invBase H Sc (o :: (rest ++ hs1 ++ r :: hs2)) := by
      simpa [List.append_assoc] using h.2.2 r rfl Sc hs1 hs2 hlf hSc hhs hSafe
    have hst' : LkDecStep (HeapReach H (fun p =>
        Sc p ∨ invBase H p ∨ p ∈ rest ++ hs1 ++ r :: hs2)) o H H' :=
      lkDecStep_anti (fun _ hp => heapReach_mono (fun p hr => by
        rcases hr with h1 | h2 | h3
        · exact Or.inl (hSc p h1)
        · exact Or.inr (Or.inl h2)
        · simp only [List.mem_append, List.mem_cons, Option.toList] at h3 ⊢
          rcases h3 with (ha | hb) | rfl | hd
          · exact Or.inr (Or.inr (Or.inl ha))
          · exact Or.inl (hhs p (List.mem_append_left _ hb))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (hhs p (List.mem_append_right _ hd))) hp) hst
    exact lkHandlesSafeR_step_tail hwf hnd hwf' hnd' hPrev hst'

theorem ownedStateRetH_prefix_safe {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 : BitVec 64 → Prop} {H0 H : LkHeapMap} {xs rest : List (BitVec 64)}
    {ret : Option (BitVec 64)}
    (hlf0 : LiveFootprintH H0 S0) (h : OwnedStateRetH invBase S0 H0 H (xs ++ rest) ret) :
    LkHandlesSafeR invBase H (fun p => S0 p ∨ p ∈ rest ++ ret.toList) xs := by
  cases ret with
  | none =>
    have hSafe : LkHandlesSafeR invBase H S0 (xs ++ rest) := by
      simpa using h.2.1 S0 [] hlf0 (fun _ hp => hp) (fun _ hx => by cases hx) trivial
    simpa using lkHandlesSafeR_split_append hSafe
  | some r =>
    have hSafe : LkHandlesSafeR invBase H S0 (xs ++ (rest ++ [r])) := by
      simpa [List.append_assoc] using
        h.2.2 r rfl S0 [] [] hlf0 (fun _ hp => hp) (fun _ hx => by cases hx) trivial
    exact lkHandlesSafeR_split_append hSafe

theorem ownedStateRetH_pop_prefix {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 : BitVec 64 → Prop} {H0 H H' : LkHeapMap} {xs rest : List (BitVec 64)}
    {ret : Option (BitVec 64)}
    (h : OwnedStateRetH invBase S0 H0 H (xs ++ rest) ret)
    (hst : LkHandlesStep invBase (fun p => S0 p ∨ p ∈ rest ++ ret.toList) xs H H') :
    OwnedStateRetH invBase S0 H0 H' rest ret := by
  refine ⟨h.1.trans ((lkHandlesStep_leOn hst).anti fun _ hp => Or.inl hp),
    fun Sc hs hlf hSc hhs hSafe => ?_,
    fun r hr Sc hs1 hs2 hlf hSc hhs hSafe => ?_⟩
  · have hPrev : LkHandlesSafeR invBase H Sc (xs ++ (rest ++ hs)) := by
      simpa [List.append_assoc] using h.2.1 Sc hs hlf hSc hhs hSafe
    have hst' : LkHandlesStep invBase (fun p => Sc p ∨ p ∈ rest ++ hs) xs H H' :=
      lkHandlesStep_anti (fun p hp => by
        rcases hp with h1 | h2
        · exact Or.inl (hSc p h1)
        · rcases List.mem_append.mp h2 with ha | hb
          · exact Or.inr (List.mem_append_left _ ha)
          · exact Or.inl (hhs p hb)) hst
    exact lkHandlesSafeR_step_prefix hPrev hst'
  · subst hr
    have hPrev : LkHandlesSafeR invBase H Sc (xs ++ (rest ++ hs1 ++ r :: hs2)) := by
      simpa [List.append_assoc] using h.2.2 r rfl Sc hs1 hs2 hlf hSc hhs hSafe
    have hst' : LkHandlesStep invBase (fun p => Sc p ∨ p ∈ rest ++ hs1 ++ r :: hs2) xs H H' :=
      lkHandlesStep_anti (fun p hp => by
        rcases hp with h1 | h2
        · exact Or.inl (hSc p h1)
        · simp only [List.mem_append, List.mem_cons, Option.toList] at h2 ⊢
          rcases h2 with (ha | hb) | rfl | hd
          · exact Or.inr (Or.inl ha)
          · exact Or.inl (hhs p (List.mem_append_left _ hb))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl (hhs p (List.mem_append_right _ hd))) hst
    exact lkHandlesSafeR_step_prefix hPrev hst'

/-- Consuming-constructor ownership transfer (matching real C0 `lkExprMkSortSpec` consuming `[u]`
and `lkExprMkProjSpec` consuming `[snP, bi, peP]`): replaces `consumed` handles with freshly owned
handle `r`, preserving `S` and caller handle drop-safety both with and without `r`! -/
@[expose] def ConsumeToOwnedH (invBase : LkHeapMap → BitVec 64 → Prop)
    (H H' : LkHeapMap) (S : BitVec 64 → Prop) (consumed : List (BitVec 64)) (r : BitVec 64) :
    Prop :=
  LkHeapLeOn S H H' ∧
  ∀ (Sc : BitVec 64 → Prop) (hs1 hs2 : List (BitVec 64)),
    LiveFootprintH H Sc → (∀ p, Sc p → S p) → (∀ x ∈ hs1 ++ hs2, S x) →
    LkHandlesSafeR invBase H Sc (consumed ++ hs1 ++ hs2) →
    LkHandlesSafeR invBase H' Sc (hs1 ++ hs2) ∧
    LkHandlesSafeR invBase H' Sc (hs1 ++ r :: hs2)

theorem ownedStateH_consume_to_push_at {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 Scur : BitVec 64 → Prop} {H0 H H' : LkHeapMap}
    {consumed rest1 rest2 : List (BitVec 64)} {r : BitVec 64}
    (h : OwnedStateH invBase S0 H0 H (consumed ++ rest1 ++ rest2))
    (hS : ∀ p, S0 p → Scur p) (hrest : ∀ x ∈ rest1 ++ rest2, Scur x)
    (hc : ConsumeToOwnedH invBase H H' Scur consumed r) :
    OwnedStateH invBase S0 H0 H' (rest1 ++ r :: rest2) := by
  refine ⟨h.1.trans (hc.1.anti hS), fun Sc hs hlf hSc hhs hSafe => ?_, fun _ heq => by cases heq⟩
  have hlfH : LiveFootprintH H Sc := liveFootprintH_of_leOn h.1 hSc hlf
  have hPrev : LkHandlesSafeR invBase H Sc (consumed ++ rest1 ++ (rest2 ++ hs)) := by
    simpa [List.append_assoc] using h.2.1 Sc hs hlf hSc hhs hSafe
  have hAll : ∀ x ∈ rest1 ++ (rest2 ++ hs), Scur x := fun x hx => by
    simp only [List.mem_append] at hx
    rcases hx with h1 | h2 | h3
    · exact hrest x (List.mem_append_left _ h1)
    · exact hrest x (List.mem_append_right _ h2)
    · exact hS x (hhs x h3)
  simpa [List.append_assoc] using
    (hc.2 Sc rest1 (rest2 ++ hs) hlfH (fun _ hp => hS _ (hSc _ hp)) hAll hPrev).2

theorem ownedStateH_consume_to_push {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 Scur : BitVec 64 → Prop} {H0 H H' : LkHeapMap}
    {consumed rest : List (BitVec 64)} {r : BitVec 64}
    (h : OwnedStateH invBase S0 H0 H (consumed ++ rest))
    (hS : ∀ p, S0 p → Scur p) (hrest : ∀ x ∈ rest, Scur x)
    (hc : ConsumeToOwnedH invBase H H' Scur consumed r) :
    OwnedStateH invBase S0 H0 H' (r :: rest) :=
  ownedStateH_consume_to_push_at (rest1 := []) (rest2 := rest)
    (by simpa [List.append_assoc] using h) hS (by simpa using hrest) hc

theorem ownedStateH_consume_to_ret {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 Scur : BitVec 64 → Prop} {H0 H H' : LkHeapMap}
    {consumed rest : List (BitVec 64)} {r : BitVec 64}
    (h : OwnedStateH invBase S0 H0 H (consumed ++ rest))
    (hS : ∀ p, S0 p → Scur p) (hrest : ∀ x ∈ rest, Scur x)
    (hc : ConsumeToOwnedH invBase H H' Scur consumed r) :
    OwnedStateRetH invBase S0 H0 H' rest (some r) := by
  refine ⟨h.1.trans (hc.1.anti hS), fun Sc hs hlf hSc hhs hSafe => ?_,
    fun r' hr' Sc hs1 hs2 hlf hSc hhs hSafe => ?_⟩
  · have hlfH : LiveFootprintH H Sc := liveFootprintH_of_leOn h.1 hSc hlf
    have hPrev : LkHandlesSafeR invBase H Sc (consumed ++ [] ++ (rest ++ hs)) := by
      simpa [List.append_assoc] using h.2.1 Sc hs hlf hSc hhs hSafe
    have hAll : ∀ x ∈ ([] : List (BitVec 64)) ++ (rest ++ hs), Scur x := fun x hx => by
      simp only [List.nil_append, List.mem_append] at hx
      rcases hx with h1 | h2
      · exact hrest x h1
      · exact hS x (hhs x h2)
    simpa using (hc.2 Sc [] (rest ++ hs) hlfH (fun _ hp => hS _ (hSc _ hp)) hAll hPrev).1
  · cases hr'
    have hlfH : LiveFootprintH H Sc := liveFootprintH_of_leOn h.1 hSc hlf
    have hPrev : LkHandlesSafeR invBase H Sc (consumed ++ (rest ++ hs1) ++ hs2) := by
      simpa [List.append_assoc] using h.2.1 Sc (hs1 ++ hs2) hlf hSc hhs hSafe
    have hAll : ∀ x ∈ (rest ++ hs1) ++ hs2, Scur x := fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with (h1 | h2) | h3
      · exact hrest x h1
      · exact hS x (hhs x (List.mem_append_left _ h2))
      · exact hS x (hhs x (List.mem_append_right _ h3))
    simpa [List.append_assoc] using
      (hc.2 Sc (rest ++ hs1) hs2 hlfH (fun _ hp => hS _ (hSc _ hp)) hAll hPrev).2

theorem ownedStateRetH_push_scalar {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 : BitVec 64 → Prop} {H0 H : LkHeapMap} {loc1 loc2 : List (BitVec 64)} {o : BitVec 64}
    {ret : Option (BitVec 64)}
    (hsc : o = 0#64 ∨ isTaggedScalar o = true)
    (h : OwnedStateRetH invBase S0 H0 H (loc1 ++ loc2) ret) :
    OwnedStateRetH invBase S0 H0 H (loc1 ++ o :: loc2) ret := by
  refine ⟨h.1, fun Sc hs hlf hSc hhs hSafe => ?_, fun r hr Sc hs1 hs2 hlf hSc hhs hSafe => ?_⟩
  · simpa [List.append_assoc] using lkHandlesSafeR_insert_scalar hsc
      (by simpa [List.append_assoc] using h.2.1 Sc hs hlf hSc hhs hSafe)
  · simpa [List.append_assoc] using lkHandlesSafeR_insert_scalar hsc
      (by simpa [List.append_assoc] using h.2.2 r hr Sc hs1 hs2 hlf hSc hhs hSafe)

theorem ownedStateH_push_scalar {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 : BitVec 64 → Prop} {H0 H : LkHeapMap} {loc1 loc2 : List (BitVec 64)} {o : BitVec 64}
    (hsc : o = 0#64 ∨ isTaggedScalar o = true)
    (h : OwnedStateH invBase S0 H0 H (loc1 ++ loc2)) :
    OwnedStateH invBase S0 H0 H (loc1 ++ o :: loc2) :=
  ownedStateRetH_push_scalar hsc h

theorem freshOwnedH_to_ownedStateH {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 : BitVec 64 → Prop} {H0 H : LkHeapMap} {r : BitVec 64}
    (h : FreshOwnedH invBase H0 H S0 r) :
    OwnedStateH invBase S0 H0 H [r] :=
  ⟨h.1.1, fun Sc hs hlf hSc hhs hSafe => h.2.2 Sc [] hs hlf hSc hhs hSafe,
   fun _ hc => by cases hc⟩

theorem freshOwnedH_to_ownedStateRetH {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 : BitVec 64 → Prop} {H0 H : LkHeapMap} {r : BitVec 64}
    (h : FreshOwnedH invBase H0 H S0 r) :
    OwnedStateRetH invBase S0 H0 H [] (some r) :=
  ⟨h.1.1, h.1.2, fun _ hr Sc hs1 hs2 hlf hSc hhs hSafe => by
    cases hr; exact h.2.2 Sc hs1 hs2 hlf hSc hhs hSafe⟩

/-- `ScopedLctxCtx` binder-push ownership transfer (matching `lk_lctx_mk_cdecl_fresh` /
`lk_lctx_mk_ldecl_fresh`): consumes the `tc->lctx.head` handle `head` and produces two handles
`(fvRaw, head')`, inserting `fvRaw` at any slot and replacing `head` with `head'`! -/
@[expose] def LctxPushOwnedH (invBase : LkHeapMap → BitVec 64 → Prop)
    (H H' : LkHeapMap) (S : BitVec 64 → Prop) (head fv head' : BitVec 64) : Prop :=
  LkHeapExt H H' ∧
  ∀ (Sc : BitVec 64 → Prop) (hs1 hs2 hs3 : List (BitVec 64)),
    LiveFootprintH H Sc → (∀ p, Sc p → S p) → (∀ x ∈ hs1 ++ hs2 ++ hs3, S x) →
    LkHandlesSafeR invBase H Sc (hs1 ++ hs2 ++ head :: hs3) →
    LkHandlesSafeR invBase H' Sc (hs1 ++ fv :: hs2 ++ head' :: hs3)

theorem ownedStateH_lctx_push {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 Scur : BitVec 64 → Prop} {H0 H H' : LkHeapMap}
    {loc1 loc2 : List (BitVec 64)} {head fv head' : BitVec 64}
    (h : OwnedStateH invBase S0 H0 H (loc1 ++ loc2 ++ [head]))
    (hS : ∀ p, S0 p → Scur p) (hloc : ∀ x ∈ loc1 ++ loc2, Scur x)
    (hp : LctxPushOwnedH invBase H H' Scur head fv head') :
    OwnedStateH invBase S0 H0 H' (loc1 ++ fv :: loc2 ++ [head']) := by
  refine ⟨h.1.trans hp.1.1.to_on, fun Sc hs hlf hSc hhs hSafe => ?_, fun _ hc => by cases hc⟩
  have hlfH : LiveFootprintH H Sc := liveFootprintH_of_leOn h.1 hSc hlf
  have hPrev : LkHandlesSafeR invBase H Sc (loc1 ++ loc2 ++ head :: hs) := by
    simpa [List.append_assoc] using h.2.1 Sc hs hlf hSc hhs hSafe
  have hAll : ∀ x ∈ loc1 ++ loc2 ++ hs, Scur x := fun x hx => by
    simp only [List.mem_append] at hx
    rcases hx with (h1 | h2) | h3
    · exact hloc x (List.mem_append_left _ h1)
    · exact hloc x (List.mem_append_right _ h2)
    · exact hS x (hhs x h3)
  simpa [List.append_assoc] using hp.2 Sc loc1 loc2 hs hlfH
    (fun _ hx => hS _ (hSc _ hx)) hAll hPrev

theorem ownedStateRetH_finish {invBase : LkHeapMap → BitVec 64 → Prop}
    {S0 : BitVec 64 → Prop} {H0 H : LkHeapMap} {r : BitVec 64}
    (hlf0 : LiveFootprintH H0 S0) (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (h : OwnedStateRetH invBase S0 H0 H [] (some r)) :
    FreshOwnedH invBase H0 H S0 r := by
  have hSafeR : LkHandlesSafeR invBase H S0 [r] := by
    simpa using h.2.2 r rfl S0 [] [] hlf0 (fun _ hp => hp) (fun _ hx => by cases hx) trivial
  have hDropR : LkDecDropSafe H (HeapReach H (fun p => S0 p ∨ invBase H p)) r :=
    lkDecDropSafe_anti (fun _ hp => heapReach_mono (fun _ hr => by
      rcases hr with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)) hp)
      (lkHandlesSafeR_head_dropSafe hwf hnd hSafeR)
  exact ⟨⟨h.1, h.2.1⟩, hDropR, fun Sc hs1 hs2 hlf hSc hhs hsSafe => by
    simpa [List.append_assoc] using h.2.2 r rfl Sc hs1 hs2 hlf hSc hhs hsSafe⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 LiveAnyIn
#assert_std3 liveAnyIn_zero
#assert_std3 liveAnyIn_one
#assert_std3 liveAnyIn_mono_on
#assert_std3 LkHeapNoDanglingH
#assert_std3 LiveFootprintH
#assert_std3 liveFootprintH_mono_on
#assert_std3 liveFootprintH_of_leOn
#assert_std3 heapReach_mono
#assert_std3 heapReach_mono_on
#assert_std3 heapReach_live
#assert_std3 liveFootprintH_reach
#assert_std3 withRoots
#assert_std3 withRoots_closed
#assert_std3 withRoots_left
#assert_std3 withRoots_mem
#assert_std3 withRoots_live
#assert_std3 leOn_of_withRoots
#assert_std3 withInvRoots
#assert_std3 withInvRoots_closed
#assert_std3 withInvRoots_left
#assert_std3 withInvRoots_base
#assert_std3 withInvRoots_head
#assert_std3 leOn_of_withInvRoots
#assert_std3 withInvRoots_eq_of_mem
#assert_std3 withInvRoots_eq_list_of_mem
#assert_std3 withInvRoots_eq_list_of_S
#assert_std3 CtorGetValid
#assert_std3 lkRcGt
#assert_std3 lkRcGt_mono
#assert_std3 lkRcGt_not_lastRef
#assert_std3 LkHeapExt
#assert_std3 LkHeapExt.refl
#assert_std3 LkHeapExt.trans
#assert_std3 lkHeapExt_of_alloc
#assert_std3 LkDecStep
#assert_std3 lkDecStep_anti
#assert_std3 lkDecStep_of_noop
#assert_std3 lkDecStep_of_free
#assert_std3 lkDecStep_of_shared
#assert_std3 lkDecStep_of_stuck
#assert_std3 lkWorklistDropOomSafe_mono
#assert_std3 LkDecDropSafe
#assert_std3 lkDecDropSafe_zero
#assert_std3 lkDecDropSafe_one
#assert_std3 lkDecDropSafe_of_shared
#assert_std3 lkDecDropSafe_of_free_leaf
#assert_std3 lkDecDropSafe_anti
#assert_std3 lkDecDropSafe_liveAny
#assert_std3 LkHandlesStep
#assert_std3 lkHandlesStep_leOn
#assert_std3 lkHandlesStep_leOn_reach
#assert_std3 lkHandlesStep_anti
#assert_std3 LkHandlesSafeR
#assert_std3 lkHandlesSafeR_mono_ext
#assert_std3 lkHandlesSafeR_head_dropSafe
#assert_std3 lkHandlesSafeR_step_tail
#assert_std3 lkHandlesSafeR_split_append
#assert_std3 lkHandlesSafeR_step_prefix
#assert_std3 lkHandlesSafeR_cons_scalar
#assert_std3 lkHandlesSafeR_insert_scalar
#assert_std3 BorrowStepH
#assert_std3 borrowStepH_refl
#assert_std3 borrowStepH_of_heapExt
#assert_std3 borrowStepH_anti
#assert_std3 borrowStepH_trans
#assert_std3 FreshOwnedH
#assert_std3 freshOwnedH_anti
#assert_std3 StuckSubgraphH
#assert_std3 stuckSubgraphH_mono_ext
#assert_std3 stuckSubgraphH_mono_dec
#assert_std3 lkHandlesSafeR_insert_stuck
#assert_std3 freshOwnedH_of_stuck
#assert_std3 freshOwnedH_of_scalar
#assert_std3 borrowStepH_of_fresh_dec
#assert_std3 OwnedStateRetH
#assert_std3 OwnedStateH
#assert_std3 ownedStateH_refl
#assert_std3 ownedStateH_to_borrow
#assert_std3 ownedStateRetH_heapExt
#assert_std3 ownedStateRetH_borrow
#assert_std3 ownedStateH_push_fresh
#assert_std3 ownedStateH_to_ret
#assert_std3 ownedStateRetH_head_dropSafe
#assert_std3 ownedStateRetH_pop_dec
#assert_std3 ownedStateRetH_prefix_safe
#assert_std3 ownedStateRetH_pop_prefix
#assert_std3 ConsumeToOwnedH
#assert_std3 ownedStateH_consume_to_push_at
#assert_std3 ownedStateH_consume_to_push
#assert_std3 ownedStateH_consume_to_ret
#assert_std3 ownedStateRetH_push_scalar
#assert_std3 ownedStateH_push_scalar
#assert_std3 freshOwnedH_to_ownedStateH
#assert_std3 freshOwnedH_to_ownedStateRetH
#assert_std3 LctxPushOwnedH
#assert_std3 ownedStateH_lctx_push
#assert_std3 ownedStateRetH_finish

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpRc
