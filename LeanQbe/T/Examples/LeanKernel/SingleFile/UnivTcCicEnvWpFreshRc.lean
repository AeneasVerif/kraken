/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Compiled `lk_str_lit_to_ctor` WP & `LkTwoZoneExtInv` Ctor/NatSub/InstLParams Bridges
(`SingleFile/UnivTcCicEnvWpFreshRc`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`, `#assert_std3` on 100% of public declarations) companion module completing
`[P0-1]` & `[P0-6]`:

1. **Self-Contained Fresh-Subheap RC Framework (`LkFreshRcOk`)**:
   - Multiset-exact reference counting for freshly allocated DAG subheaps disjoint from `H0`,
     automatically discharging arbitrary-depth OOM cleanup via `LkWorklistDropOomSafe` and
     `lk_dec_ext_core_wp` while preserving `H0 ⊆_heap H'`, `LkHeapTcWf M H'`, and `LkObjCsSzWf`.
   - High-level `LkTwoZoneExtInv` step lemmas for all stealing ctors in `UnivTcCicEnvWpCtors`.
2. **Real Compiled FrameCalc WP for `lk_str_lit_to_ctor` (`Env/WhnfLit.lean:393-557`)**:
   - Exact Lean `4.38.0` UTF-8 decoder (`lkUtf8CodePoints`) + backward list fold matching
     `Env.Spec.lkStrLitToCtorPure`, with zero-leak OOM cleanup over `LkTwoZoneExtInv`.
3. **Real Compiled `LkTwoZoneExtInv` Bridges for `lk_nat_sub` & `lk_expr_instantiate_lparams`**:
   - `lk_nat_sub_ext_wp` (`lkNatSubSpec ∨ lkNatSubTwoZoneExtSpec`) preserving exact `LkHeapObj`s.
   - `lk_expr_instantiate_lparams_ext_wp` (`lkExprInstantiateLParamsSpec ∨ fastExtSpec`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicEnvWpFreshRc leaked arch imports: {arch.toList}"

/-! ## 1. Self-Contained Fresh-Subheap RC Framework (`LkFreshRcOk`) -/

private theorem list_sum_map_congr {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem list_erase_cons_ne {α : Type} [BEq α] [LawfulBEq α]
    {x a : α} (xs : List α) (hne : x ≠ a) : (x :: xs).erase a = x :: xs.erase a := by
  simp only [List.erase_cons, beq_eq_false_iff_ne.mpr hne]; rfl

private theorem list_sum_map_erase {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {a : α} (f : α → Nat) (hnd : xs.Nodup) (hmem : a ∈ xs) :
    (xs.map f).sum = f a + ((xs.erase a).map f).sum := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa; simp [List.erase_cons_head]
    · rw [list_erase_cons_ne xs hxa]
      simp only [List.map_cons, List.sum_cons]
      have hmem' : a ∈ xs := (List.mem_cons.mp hmem).elim (fun h => absurd h.symm hxa) id
      rw [ih hnd'.2 hmem']; omega

private theorem list_sum_map_append {α : Type} (xs ys : List α) (f : α → Nat) :
    ((xs ++ ys).map f).sum = (xs.map f).sum + (ys.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.cons_append, List.map_cons, List.sum_cons, ih, Nat.add_assoc]

private theorem list_sum_map_eq_zero {α : Type} {xs : List α} {f : α → Nat}
    (h : (xs.map f).sum = 0) : ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · exact ih (by omega) x hx'

private theorem list_count_eq_zero_iff {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {a : α} : xs.count a = 0 ↔ a ∉ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [List.count_cons, beq_eq_false_iff_ne.mpr hxa, ih, Ne.symm hxa]

private theorem list_filter_erase_len {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {a : α} (p : α → Bool) (hnd : xs.Nodup) (hmem : a ∈ xs) (hp : p a = true) :
    ((xs.erase a).filter p).length + 1 = (xs.filter p).length := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa; simp [List.erase_cons_head, hp]
    · have hmem' : a ∈ xs := (List.mem_cons.mp hmem).elim (fun h => absurd h.symm hxa) id
      rw [list_erase_cons_ne xs hxa]
      simp only [List.filter_cons]
      cases p x <;> simp [ih hnd'.2 hmem']

private theorem list_not_mem_erase_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {a : α} (hnd : xs.Nodup) : a ∉ xs.erase a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa; simpa [List.erase_cons_head] using hnd'.1
    · rw [list_erase_cons_ne xs hxa]
      simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm hxa, ih hnd'.2⟩

private theorem list_nodup_erase {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {a : α} (hnd : xs.Nodup) : (xs.erase a).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa; simpa [List.erase_cons_head] using hnd'.2
    · rw [list_erase_cons_ne xs hxa]
      exact List.nodup_cons.mpr ⟨fun hm => hnd'.1 (List.mem_of_mem_erase hm), ih hnd'.2⟩

private theorem list_mem_erase_iff_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {a b : α} (hnd : xs.Nodup) : b ∈ xs.erase a ↔ b ≠ a ∧ b ∈ xs := by
  constructor
  · intro hm
    exact ⟨fun h => list_not_mem_erase_of_nodup hnd (h ▸ hm), List.mem_of_mem_erase hm⟩
  · rintro ⟨hne, hm⟩
    exact (List.mem_erase_of_ne hne).mpr hm

private theorem list_exists_snoc {α : Type} :
    ∀ {xs : List α}, xs ≠ [] → ∃ pre last, xs = pre ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: ys, _ =>
    let ⟨pre, last, heq⟩ := list_exists_snoc (xs := y :: ys) (by simp)
    ⟨x :: pre, last, by rw [heq]; rfl⟩

private theorem list_nodup_append_singleton {α : Type} {xs : List α} {a : α}
    (hnd : xs.Nodup) (hna : a ∉ xs) : (xs ++ [a]).Nodup := by
  induction xs with
  | nil => exact List.nodup_cons.mpr ⟨by simp, List.Pairwise.nil⟩
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hxa : x ≠ a := fun h => hna (h ▸ List.mem_cons_self)
    have hna' : a ∉ xs := fun h => hna (List.mem_cons_of_mem _ h)
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hnd'.2 hna'⟩
    rcases List.mem_append.mp hm with h1 | h2
    · exact hnd'.1 h1
    · simp at h2; exact hxa h2

private theorem list_nodup_of_append_singleton {α : Type} {xs : List α} {a : α}
    (hnd : (xs ++ [a]).Nodup) : xs.Nodup ∧ a ∉ xs := by
  induction xs with
  | nil => exact ⟨List.Pairwise.nil, by simp⟩
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨hndS, hna⟩ := ih hnd'.2
    have hxa : x ≠ a := fun h =>
      hnd'.1 (List.mem_append_right _ (by rw [h]; exact List.mem_cons_self))
    exact ⟨List.nodup_cons.mpr ⟨fun hm => hnd'.1 (List.mem_append_left _ hm), hndS⟩,
      fun hm => (List.mem_cons.mp hm).elim (fun h => hxa h.symm) hna⟩

private theorem lkIncRcN_st_props (hdr : LeanObjHdr) :
    (hdr.rc = lkRcStuckSt → lkIncRcN hdr 1 = hdr) ∧
    (1 ≤ hdr.rc.toNat → hdr.rc.toNat < 2 ^ 31 →
      ((lkIncRcN hdr 1).rc = lkRcStuckSt ∨
       ((lkIncRcN hdr 1).rc.toNat = hdr.rc.toNat + 1 ∧ (lkIncRcN hdr 1).rc.toNat < 2 ^ 31)) ∧
      (lkIncRcN hdr 1).tag = hdr.tag ∧ (lkIncRcN hdr 1).other = hdr.other ∧
      (lkIncRcN hdr 1).csSz = hdr.csSz) := by
  constructor
  · intro hst; unfold lkIncRcN; rw [hst]
    have h1 : ¬ ((1 : Nat) = 0 ∨ lkRcStuckSt = 0#32) := by decide
    have h2 : ¬ (lkRcStuckSt.toNat < 2147483648) := by decide
    have h3 : lkRcStuckSt.toNat ≤ lkRcSticky.toNat := by decide
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  · intro h1 hlt
    have hne0 : hdr.rc ≠ 0#32 := fun h => by rw [h] at h1; simp at h1
    have hcond : ¬ ((1 : Nat) = 0 ∨ hdr.rc = 0#32) := fun h => h.elim (by omega) hne0
    have hlt' : hdr.rc.toNat < 2147483648 := hlt
    unfold lkIncRcN; rw [ite_eq_right hcond, ite_eq_left hlt']
    by_cases hlt1 : hdr.rc.toNat + 1 < 2147483648
    · rw [ite_eq_left hlt1]
      refine ⟨Or.inr ⟨?_, ?_⟩, rfl, rfl, rfl⟩
      · simp only [BitVec.toNat_ofNat]; omega
      · simp only [BitVec.toNat_ofNat]; omega
    · rw [ite_eq_right hlt1]; exact ⟨Or.inl rfl, rfl, rfl, rfl⟩

private theorem lkDecRc1_st_props (hdr : LeanObjHdr) :
    (hdr.rc = lkRcStuckSt → lkDecRc1 hdr = hdr ∧ lkRcIsLastRef hdr.rc = false) ∧
    (1 ≤ hdr.rc.toNat → hdr.rc.toNat < 2 ^ 31 →
      (lkRcIsLastRef hdr.rc = true ↔ hdr.rc.toNat = 1) ∧
      (lkRcIsLastRef hdr.rc = false →
        (lkDecRc1 hdr).rc.toNat = hdr.rc.toNat - 1 ∧
        1 ≤ (lkDecRc1 hdr).rc.toNat ∧ (lkDecRc1 hdr).rc.toNat < 2 ^ 31 ∧
        (lkDecRc1 hdr).tag = hdr.tag ∧ (lkDecRc1 hdr).other = hdr.other ∧
        (lkDecRc1 hdr).csSz = hdr.csSz)) := by
  constructor
  · intro hst
    refine ⟨?_, by rw [hst]; decide⟩
    unfold lkDecRc1; rw [hst]
    have h1 : ¬ (1 < lkRcStuckSt.toNat ∧ lkRcStuckSt.toNat < 2 ^ 31) := by decide
    have h2 : ¬ (lkRcStickyDrop.toNat < lkRcStuckSt.toNat ∧ lkRcStuckSt.toNat < 0xFFFFFFFF) := by
      decide
    rw [ite_eq_right h1, ite_eq_right h2]
  · intro h1 hlt
    have hlast : lkRcIsLastRef hdr.rc = true ↔ hdr.rc.toNat = 1 := by
      unfold lkRcIsLastRef lkRcLastMt
      simp only [Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro (h | h)
        · rw [h]; rfl
        · rw [h] at hlt; exfalso; revert hlt; decide
      · intro heq; left; exact BitVec.eq_of_toNat_eq heq
    refine ⟨hlast, fun hnf => ?_⟩
    have hne1 : hdr.rc.toNat ≠ 1 := fun h => by rw [hlast.mpr h] at hnf; cases hnf
    have hcond : 1 < hdr.rc.toNat ∧ hdr.rc.toNat < 2 ^ 31 := ⟨by omega, hlt⟩
    unfold lkDecRc1; rw [ite_eq_left hcond]
    have hsub : (hdr.rc - 1#32).toNat = hdr.rc.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
        show (1#32 : BitVec 32).toNat = 1 from rfl]
    exact ⟨hsub, by change 1 ≤ (hdr.rc - 1#32).toNat; omega,
      by change (hdr.rc - 1#32).toNat < 2 ^ 31; omega, rfl, rfl, rfl⟩

public section

/-- Number of references from object `q` in `H` to `p`, counted only when `q` is fresh (`H0 q =
none`). -/
@[expose] def lkFreshObjRefs (H0 H : LkHeapMap) (p q : BitVec 64) : Nat :=
  if (H0 q).isNone then
    match H q with
    | some o => o.pay.children.count p
    | none => 0
  else 0

/-- Total incoming references to `p` from all fresh objects in `H` enumerated by `addrs`. -/
@[expose] def lkFreshMapRefs (H0 H : LkHeapMap) (addrs : List (BitVec 64))
    (p : BitVec 64) : Nat :=
  (addrs.map (lkFreshObjRefs H0 H p)).sum

/-- Pointer `p` is null, a tagged scalar, or a live fresh object in `H` outside `H0`. -/
@[expose] def LkFreshPtr (H0 H : LkHeapMap) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨ (H0 p = none ∧ ∃ o, H p = some o)

/-- Structural invariants of a fresh object created outside `H0` (non-mpz, non-mdata, valid
`LkObjCsSzWf`, non-null/non-scalar, children stay inside fresh subheap `H \ H0`). -/
@[expose] def LkFreshObjWf (H0 H : LkHeapMap) (q : BitVec 64) (o : LkHeapObj) : Prop :=
  q ≠ 0#64 ∧ isTaggedScalar q = false ∧
  o.hdr.tag ≠ 10#8 ∧
  (∀ a b c d e, o.pay ≠ .mpz a b c d e) ∧
  LkObjCsSzWf o ∧
  ∀ c ∈ o.pay.children, LkFreshPtr H0 H c

/-- General worklist-level fresh-subheap RC invariant (`pending` = children of current popped node,
`Q`/`H_queued` = queued nodes awaiting child drops, `roots` = caller's live local pointers). -/
@[expose] def LkFreshWorklistOk (H0 H_curr : LkHeapMap) (Q : List (BitVec 64))
    (H_queued : LkHeapMap) (pending roots : List (BitVec 64)) : Prop :=
  (∀ p o, H0 p = some o → p ≠ 0#64 ∧ isTaggedScalar p = false ∧ H_curr p = some o) ∧
  (∀ q o, H_queued q = some o → H0 q = none) ∧
  (∀ q, H_curr q = none ∨ H_queued q = none) ∧
  Q.Nodup ∧ (∀ q, (∃ o, H_queued q = some o) ↔ q ∈ Q) ∧
  (∀ q o, H_curr q = some o → H0 q = none → LkFreshObjWf H0 H_curr q o) ∧
  (∀ q o, H_queued q = some o → LkFreshObjWf H0 H_curr q o) ∧
  (∀ r ∈ pending, LkFreshPtr H0 H_curr r) ∧
  (∀ r ∈ roots, LkFreshPtr H0 H_curr r) ∧
  ∃ addrs : List (BitVec 64),
    addrs.Nodup ∧ (∀ q, (∃ o, H_curr q = some o) ↔ q ∈ addrs) ∧
    ∀ q o, H_curr q = some o → H0 q = none →
      o.hdr.rc = lkRcStuckSt ∨
      (1 ≤ o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 2 ^ 31 ∧
       o.hdr.rc.toNat =
         roots.count q + pending.count q +
         lkFreshMapRefs H0 H_curr addrs q + lkFreshMapRefs H0 H_queued Q q)

/-- Idle (`Q = []`, `pending = []`) fresh-subheap RC invariant for self-contained allocations
disjoint from immutable base heap `H0`. -/
@[expose] def LkFreshRcOk (H0 H : LkHeapMap) (roots : List (BitVec 64)) : Prop :=
  LkFreshWorklistOk H0 H [] LkHeapMap.empty [] roots

theorem lkFreshRcOk_init {rt : BitVec 64} {H0 : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ F) m) :
    LkFreshRcOk H0 H0 [] := by
  have hwf0 := lkTwoZoneExt_heapWf hm
  obtain ⟨addrs, _, hnd, hdom, _, _⟩ := lkTwoZoneExt_objs_mem hm
  refine ⟨fun p o hp => ⟨(hwf0 p o hp).1, (hwf0 p o hp).2, hp⟩,
    (fun _ _ h => by cases h), fun _ => Or.inr rfl,
    List.Pairwise.nil, (fun _ => by simp [LkHeapMap.empty]),
    (fun _ _ h hnone => by rw [hnone] at h; cases h),
    (fun _ _ h => by cases h), (fun _ h => nomatch h), (fun _ h => nomatch h),
    addrs, hnd, hdom, (fun _ _ h hnone => by rw [hnone] at h; cases h)⟩

theorem lkFreshRcOk_to_heapLe {H0 H : LkHeapMap} {roots : List (BitVec 64)}
    (h : LkFreshRcOk H0 H roots) : H0 ⊆_heap H :=
  fun p o _ hp => ⟨o, (h.1 p o hp).2.2, rfl, rfl, rfl, rfl⟩

theorem lkFreshRcOk_to_csSzWf {H0 H : LkHeapMap} {roots : List (BitVec 64)}
    (hcs0 : ∀ p o, H0 p = some o → LkObjCsSzWf o) (h : LkFreshRcOk H0 H roots) :
    ∀ p o, H p = some o → LkObjCsSzWf o := by
  intro p o hp
  cases h0 : H0 p with
  | some o0 =>
    have heq := (h.1 p o0 h0).2.2; rw [hp] at heq; injection heq with hEq; subst hEq
    exact hcs0 p o h0
  | none => exact (h.2.2.2.2.2.1 p o hp h0).2.2.2.2.1

theorem lkFreshRcOk_to_mpzBounded {H0 H : LkHeapMap} {roots : List (BitVec 64)}
    (hmpz0 : LkHeapMpzBounded H0) (h : LkFreshRcOk H0 H roots) : LkHeapMpzBounded H := by
  intro p o a s d ls c hp hpay
  cases h0 : H0 p with
  | some o0 =>
    have heq := (h.1 p o0 h0).2.2; rw [hp] at heq; injection heq with hEq; subst hEq
    exact hmpz0 p o a s d ls c h0 hpay
  | none => exact absurd hpay ((h.2.2.2.2.2.1 p o hp h0).2.2.2.1 a s d ls c)

/-- Fresh parent witness: `p` is a fresh object (`H0 p = none`) in `H` referencing child `c`. -/
@[expose] def LkFreshHasChild (H0 H : LkHeapMap) (p c : BitVec 64) : Prop :=
  H0 p = none ∧ ∃ o, H p = some o ∧ c ∈ o.pay.children

theorem lkFreshHasChild_mono {H0 H1 H2 : LkHeapMap} {p c : BitVec 64}
    (hle : H1 ⊆_heap H2) (h : LkFreshHasChild H0 H1 p c) : LkFreshHasChild H0 H2 p c := by
  rcases h with ⟨h0, o1, h1, hmem⟩
  obtain ⟨o2, h2, hpay, _, _, _⟩ := hle p o1 trivial h1
  exact ⟨h0, o2, h2, hpay ▸ hmem⟩

private theorem lkFresh_expr_no_mdata {H0 H : LkHeapMap}
    (hobj : ∀ q o, H q = some o → H0 q = none → LkFreshObjWf H0 H q o) :
    ∀ {e : LkExpr} {p : BitVec 64}, H0 p = none → LiveExprIn H p e →
      lkMDataDepth e = 0 ∧ LkExprEmptyMData e := by
  intro e
  induction e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro _ _ _; exact ⟨rfl, trivial⟩
  | app f a ihf iha =>
    intro p hp ⟨fp, ap, hc, hf, ha⟩
    rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · have hw := hobj p o ho hp
      have hfp : H0 fp = none := by
        have hch := hw.2.2.2.2.2 fp (by rw [hpay]; simp [LkObjPayload.children])
        rcases hch with h0 | hsc | ⟨hnone, _⟩
        · exact absurd h0 (liveExprIn_heap_some hf).1
        · rw [(liveExprIn_heap_some hf).2.1] at hsc; cases hsc
        · exact hnone
      have hap : H0 ap = none := by
        have hch := hw.2.2.2.2.2 ap (by rw [hpay]; simp [LkObjPayload.children])
        rcases hch with h0 | hsc | ⟨hnone, _⟩
        · exact absurd h0 (liveExprIn_heap_some ha).1
        · rw [(liveExprIn_heap_some ha).2.1] at hsc; cases hsc
        · exact hnone
      exact ⟨rfl, ⟨(ihf hfp hf).2, (iha hap ha).2⟩⟩
    · cases hp0
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    intro p hp ⟨_, tp, bp, hc, _, ht, hb⟩
    rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · have hw := hobj p o ho hp
      have htp : H0 tp = none := by
        have hch := hw.2.2.2.2.2 tp (by rw [hpay]; simp [LkObjPayload.children])
        rcases hch with h0 | hsc | ⟨hnone, _⟩
        · exact absurd h0 (liveExprIn_heap_some ht).1
        · rw [(liveExprIn_heap_some ht).2.1] at hsc; cases hsc
        · exact hnone
      have hbp : H0 bp = none := by
        have hch := hw.2.2.2.2.2 bp (by rw [hpay]; simp [LkObjPayload.children])
        rcases hch with h0 | hsc | ⟨hnone, _⟩
        · exact absurd h0 (liveExprIn_heap_some hb).1
        · rw [(liveExprIn_heap_some hb).2.1] at hsc; cases hsc
        · exact hnone
      exact ⟨rfl, ⟨(iht htp ht).2, (ihb hbp hb).2⟩⟩
    · cases hp0
  | letE _ t v b _ iht ihv ihb =>
    intro p hp ⟨_, tp, vp, bp, hc, _, ht, hv, hb⟩
    rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · have hw := hobj p o ho hp
      have htp : H0 tp = none := by
        have hch := hw.2.2.2.2.2 tp (by rw [hpay]; simp [LkObjPayload.children])
        rcases hch with h0 | hsc | ⟨hnone, _⟩
        · exact absurd h0 (liveExprIn_heap_some ht).1
        · rw [(liveExprIn_heap_some ht).2.1] at hsc; cases hsc
        · exact hnone
      have hvp : H0 vp = none := by
        have hch := hw.2.2.2.2.2 vp (by rw [hpay]; simp [LkObjPayload.children])
        rcases hch with h0 | hsc | ⟨hnone, _⟩
        · exact absurd h0 (liveExprIn_heap_some hv).1
        · rw [(liveExprIn_heap_some hv).2.1] at hsc; cases hsc
        · exact hnone
      have hbp : H0 bp = none := by
        have hch := hw.2.2.2.2.2 bp (by rw [hpay]; simp [LkObjPayload.children])
        rcases hch with h0 | hsc | ⟨hnone, _⟩
        · exact absurd h0 (liveExprIn_heap_some hb).1
        · rw [(liveExprIn_heap_some hb).2.1] at hsc; cases hsc
        · exact hnone
      exact ⟨rfl, ⟨(iht htp ht).2, (ihv hvp hv).2, (ihb hbp hb).2⟩⟩
    · cases hp0
  | mdata _ _ =>
    intro p hp ⟨_, _, hc, _, _⟩
    rcases hc with ⟨_, _, ⟨o, ho, htag, _, _⟩ | ⟨_, hp0, _⟩⟩
    · have hw := hobj p o ho hp
      exact absurd (BitVec.eq_of_toNat_eq (by simpa using htag)) hw.2.2.1
    · cases hp0
  | proj _ _ e' ihe =>
    intro p hp ⟨_, _, ep, hc, _, _, he⟩
    rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · have hw := hobj p o ho hp
      have hep : H0 ep = none := by
        have hch := hw.2.2.2.2.2 ep (by rw [hpay]; simp [LkObjPayload.children])
        rcases hch with h0 | hsc | ⟨hnone, _⟩
        · exact absurd h0 (liveExprIn_heap_some he).1
        · rw [(liveExprIn_heap_some he).2.1] at hsc; cases hsc
        · exact hnone
      exact ⟨rfl, (ihe hep he).2⟩
    · cases hp0

theorem lkFreshRcOk_to_heapTcWf {M : Nat} {H0 H : LkHeapMap} {roots : List (BitVec 64)}
    (hwf0 : LkHeapTcWf M H0) (h : LkFreshRcOk H0 H roots) : LkHeapTcWf M H := by
  have hle := lkFreshRcOk_to_heapLe h
  refine ⟨?_, ?_, ?_⟩
  · intro q o a b c d e hq hpay
    cases h0 : H0 q with
    | some o0 =>
      have heq := (h.1 q o0 h0).2.2; rw [hq] at heq; injection heq with hEq; subst hEq
      exact hwf0.1 q o a b c d e h0 hpay
    | none => exact absurd hpay ((h.2.2.2.2.2.1 q o hq h0).2.2.2.1 a b c d e)
  · intro q o hq c hc
    cases h0 : H0 q with
    | some o0 =>
      have heq := (h.1 q o0 h0).2.2; rw [hq] at heq; injection heq with hEq; subst hEq
      exact lkLiveObjAt_mono hle (hwf0.2.1 q o h0 c hc)
    | none =>
      rcases (h.2.2.2.2.2.1 q o hq h0).2.2.2.2.2 c hc with rfl | hsc | ⟨_, oc, hoc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr ⟨oc, hoc⟩)
  · intro q e he
    cases h0 : H0 q with
    | none =>
      have ⟨hd, hem⟩ := lkFresh_expr_no_mdata h.2.2.2.2.2.1 h0 he
      exact ⟨by omega, hem⟩
    | some oq =>
      have hmono : LkHeapMonoOn (LkLiveObjAt H0) H H0 := fun r obj hr hobj => by
        cases h0r : H0 r with
        | some o0 =>
          have heq := (h.1 r o0 h0r).2.2; rw [hobj] at heq; injection heq with hEq; subst hEq
          exact ⟨obj, rfl, rfl, rfl, rfl⟩
        | none =>
          have hw := h.2.2.2.2.2.1 r obj hobj h0r
          rcases hr with r0 | rsc | ⟨o0, ho0⟩
          · exact absurd r0 hw.1
          · rw [hw.2.1] at rsc; cases rsc
          · rw [h0r] at ho0; cases ho0
      have hcl : TwoZoneClosed H LkPersistMap.empty (LkLiveObjAt H0) := by
        intro r s hr hedge
        have hEdgeO : ∃ o, H r = some o ∧ s ∈ o.pay.children ∧ r ≠ 0#64 ∧
            isTaggedScalar r = false := by
          rcases hedge with ⟨_, objs, sc, hc, hs⟩ | ⟨elems, ha, hs⟩
          · rcases hc with ⟨hr0, hrns, ⟨obj, hobj, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
            · exact ⟨obj, hobj, by rw [hpay]; exact hs, hr0, hrns⟩
            · cases hp
          · rcases ha with ⟨hr0, hrns, ⟨obj, _, hobj, _, hpay⟩ | ⟨_, _, _, hp, _⟩⟩
            · exact ⟨obj, hobj, by rw [hpay]; exact hs, hr0, hrns⟩
            · cases hp
        obtain ⟨o, hHr, hsIn, hr0, hrns⟩ := hEdgeO
        rcases hr with r0 | rsc | ⟨o0, ho0⟩
        · exact absurd r0 hr0
        · rw [hrns] at rsc; cases rsc
        · have heq := (h.1 r o0 ho0).2.2; rw [hHr] at heq; injection heq with hEq; subst hEq
          exact hwf0.2.1 r o ho0 s hsIn
      exact hwf0.2.2 q e (lkExpr_realizes_monoOn hmono hcl (Or.inr (Or.inr ⟨oq, h0⟩)) he)

theorem lkFreshRcOk_perm {H0 H : LkHeapMap} {r1 r2 : List (BitVec 64)}
    (h : LkFreshRcOk H0 H r1)
    (hcnt : ∀ p, r1.count p = r2.count p) : LkFreshRcOk H0 H r2 := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, addrs, hnd, hdom, hrc⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun r hr => ?_, addrs, hnd, hdom,
    fun q o hq h0 => by rw [← hcnt q]; exact hrc q o hq h0⟩
  have hmem : r ∈ r1 := Classical.byContradiction fun hnm => by
    have hc1 := list_count_eq_zero_iff.mpr hnm
    rw [hcnt r] at hc1
    exact list_count_eq_zero_iff.mp hc1 hr
  exact h9 r hmem

theorem lkFreshRcOk_add_scalar {H0 H : LkHeapMap} {roots : List (BitVec 64)} {s : BitVec 64}
    (hs : s = 0#64 ∨ isTaggedScalar s = true) (h : LkFreshRcOk H0 H roots) :
    LkFreshRcOk H0 H (s :: roots) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, addrs, hnd, hdom, hrc⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun r hr => ?_, addrs, hnd, hdom, fun q o hq h0 => ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr'
    · exact hs.elim Or.inl (Or.inr ∘ Or.inl)
    · exact h9 r hr'
  · have hw := h6 q o hq h0
    have hsq : s ≠ q := fun heq => by
      subst heq; rcases hs with h0' | hsc; exact hw.1 h0'; rw [hw.2.1] at hsc; cases hsc
    simpa [List.count_cons, beq_eq_false_iff_ne.mpr hsq] using hrc q o hq h0

theorem lkFreshRcOk_drop_scalar {H0 H : LkHeapMap} {roots : List (BitVec 64)} {s : BitVec 64}
    (hs : s = 0#64 ∨ isTaggedScalar s = true) (h : LkFreshRcOk H0 H (s :: roots)) :
    LkFreshRcOk H0 H roots := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, addrs, hnd, hdom, hrc⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    fun r hr => h9 r (List.mem_cons_of_mem _ hr), addrs, hnd, hdom, fun q o hq h0 => ?_⟩
  have hw := h6 q o hq h0
  have hsq : s ≠ q := fun heq => by
    subst heq; rcases hs with h0' | hsc; exact hw.1 h0'; rw [hw.2.1] at hsc; cases hsc
  simpa [List.count_cons, beq_eq_false_iff_ne.mpr hsq] using hrc q o hq h0

private theorem lkFresh_none_of_null_or_sc {H0 H : LkHeapMap}
    (h1 : ∀ p o, H0 p = some o → p ≠ 0#64 ∧ isTaggedScalar p = false ∧ H p = some o)
    (h6 : ∀ q o, H q = some o → H0 q = none → LkFreshObjWf H0 H q o)
    {p : BitVec 64} (hs : p = 0#64 ∨ isTaggedScalar p = true) : H p = none := by
  cases hp : H p with
  | none => rfl
  | some o =>
    cases h0 : H0 p with
    | some o0 =>
      rcases hs with rfl | hsc
      · exact absurd rfl (h1 _ o0 h0).1
      · rw [(h1 p o0 h0).2.1] at hsc; cases hsc
    | none =>
      rcases hs with rfl | hsc
      · exact absurd rfl (h6 _ o hp h0).1
      · rw [(h6 p o hp h0).2.1] at hsc; cases hsc

theorem lkFreshRcOk_inc {H0 H : LkHeapMap} {roots : List (BitVec 64)} {p : BitVec 64}
    (hp : p ∈ roots) (h : LkFreshRcOk H0 H roots) :
    LkFreshRcOk H0 (H.incAtN p 1) (p :: roots) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, addrs, hnd, hdom, hrc⟩
  rcases h9 p hp with rfl | hsc | ⟨h0p, op, hHp⟩
  · have hnone := lkFresh_none_of_null_or_sc h1 h6 (Or.inl rfl)
    have heq : H.incAtN 0#64 1 = H := by unfold LkHeapMap.incAtN; rw [hnone]
    rw [heq]; exact lkFreshRcOk_add_scalar (Or.inl rfl)
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, addrs, hnd, hdom, hrc⟩
  · have hnone := lkFresh_none_of_null_or_sc h1 h6 (Or.inr hsc)
    have heq : H.incAtN p 1 = H := by unfold LkHeapMap.incAtN; rw [hnone]
    rw [heq]; exact lkFreshRcOk_add_scalar (Or.inr hsc)
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, addrs, hnd, hdom, hrc⟩
  · have hincEq : H.incAtN p 1 = H.insert p { op with hdr := lkIncRcN op.hdr 1 } := by
      unfold LkHeapMap.incAtN; rw [hHp]
    have hptr : ∀ r, LkFreshPtr H0 H r → LkFreshPtr H0 (H.incAtN p 1) r := by
      intro r hr; rcases hr with rfl | hs | ⟨h0r, or0, hHr⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hs)
      · rw [hincEq]; by_cases hrp : r = p
        · subst hrp
          exact Or.inr (Or.inr ⟨h0r, { op with hdr := lkIncRcN op.hdr 1 },
            by simp [LkHeapMap.insert]⟩)
        · exact Or.inr (Or.inr ⟨h0r, or0, by simp [LkHeapMap.insert, hrp, hHr]⟩)
    have hrefs : ∀ q, lkFreshMapRefs H0 (H.incAtN p 1) addrs q = lkFreshMapRefs H0 H addrs q := by
      intro q; unfold lkFreshMapRefs
      refine list_sum_map_congr fun x _ => ?_
      unfold lkFreshObjRefs; rw [hincEq]
      by_cases hxp : x = p
      · subst hxp; simp [LkHeapMap.insert, hHp]
      · simp [LkHeapMap.insert, hxp]
    have hstP := lkIncRcN_st_props op.hdr
    have hwP := h6 p op hHp h0p
    have hPinc : LkFreshObjWf H0 (H.incAtN p 1) p { op with hdr := lkIncRcN op.hdr 1 } := by
      have htg : (lkIncRcN op.hdr 1).tag = op.hdr.tag ∧
          (lkIncRcN op.hdr 1).csSz = op.hdr.csSz := by
        rcases hrc p op hHp h0p with hst | ⟨h1p, hltp, _⟩
        · rw [hstP.1 hst]; exact ⟨rfl, rfl⟩
        · exact ⟨(hstP.2 h1p hltp).2.1, (hstP.2 h1p hltp).2.2.2⟩
      exact ⟨hwP.1, hwP.2.1, by rw [htg.1]; exact hwP.2.2.1, hwP.2.2.2.1,
        fun objs sc hpy => by simpa [htg.2] using hwP.2.2.2.2.1 objs sc hpy,
        fun c hc => hptr c (hwP.2.2.2.2.2 c hc)⟩
    refine ⟨fun q o hq => ?_, h2, fun _ => Or.inr rfl, h4, h5, fun q o hq h0q => ?_,
      (fun _ _ h => by cases h), (fun _ hr => nomatch hr), fun r hr => ?_, addrs, hnd,
      fun q => ?_, fun q o hq h0q => ?_⟩
    · have hqp : q ≠ p := fun heq => by rw [heq, h0p] at hq; cases hq
      have h0 := h1 q o hq
      exact ⟨h0.1, h0.2.1, by rw [hincEq]; simp [LkHeapMap.insert, hqp, h0.2.2]⟩
    · rw [hincEq] at hq
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact hPinc
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
        have hw := h6 q o hq h0q
        exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
          fun c hc => hptr c (hw.2.2.2.2.2 c hc)⟩
    · rcases List.mem_cons.mp hr with rfl | hr'
      · exact hptr r (Or.inr (Or.inr ⟨h0p, op, hHp⟩))
      · exact hptr r (h9 r hr')
    · rw [hincEq]; by_cases hqp : q = p
      · subst hqp; simp [LkHeapMap.insert, (hdom q).mp ⟨op, hHp⟩]
      · simp [LkHeapMap.insert, hqp, hdom q]
    · rw [hincEq] at hq; rw [hrefs q]
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        rcases hrc q op hHp h0q with hst | ⟨h1q, hltq, heq⟩
        · left; rw [hstP.1 hst]; exact hst
        · rcases (hstP.2 h1q hltq).1 with hst' | ⟨hincN, hlt'⟩
          · left; exact hst'
          · right; refine ⟨by change 1 ≤ (lkIncRcN op.hdr 1).rc.toNat; omega, hlt', ?_⟩
            have hcntQ : (q :: roots).count q = roots.count q + 1 := by simp [List.count_cons_self]
            change (lkIncRcN op.hdr 1).rc.toNat = _
            rw [hcntQ, hincN]; omega
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
        rcases hrc q o hq h0q with hst | ⟨h1q, hltq, heq⟩
        · left; exact hst
        · right; refine ⟨h1q, hltq, ?_⟩
          simp only [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hqp)] at heq ⊢; exact heq

theorem lkFreshRcOk_alloc {H0 H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    {rootsRest : List (BitVec 64)}
    (h : LkFreshRcOk H0 H (eo.pay.children ++ rootsRest))
    (hfresh : H p = none) (hp0 : p ≠ 0#64) (hpns : isTaggedScalar p = false)
    (hrc1 : eo.hdr.rc = 1#32) (htag : eo.hdr.tag ≠ 10#8)
    (hnotMpz : ∀ a b c d e, eo.pay ≠ .mpz a b c d e) (hcs : LkObjCsSzWf eo) :
    LkFreshRcOk H0 (H.insert p eo) (p :: rootsRest) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, addrs, hnd, hdom, hrc⟩
  have h0p : H0 p = none := by
    cases h0 : H0 p with
    | none => rfl
    | some o0 => have heq := (h1 p o0 h0).2.2; rw [hfresh] at heq; cases heq
  have hpNotA : p ∉ addrs := fun hm => by
    obtain ⟨o, ho⟩ := (hdom p).mpr hm; rw [hfresh] at ho; cases ho
  have hptr : ∀ r, LkFreshPtr H0 H r → LkFreshPtr H0 (H.insert p eo) r := by
    intro r hr; rcases hr with rfl | hs | ⟨h0r, or0, hHr⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hs)
    · have hrp : r ≠ p := fun heq => by rw [heq, hfresh] at hHr; cases hHr
      exact Or.inr (Or.inr ⟨h0r, or0, by simp [LkHeapMap.insert, hrp, hHr]⟩)
  have hnoSelf : p ∉ eo.pay.children := fun hm => by
    rcases h9 p (List.mem_append_left _ hm) with h0 | hs | ⟨_, o, ho⟩
    · exact hp0 h0
    · rw [hpns] at hs; cases hs
    · rw [hfresh] at ho; cases ho
  have hnoRest : p ∉ rootsRest := fun hm => by
    rcases h9 p (List.mem_append_right _ hm) with h0 | hs | ⟨_, o, ho⟩
    · exact hp0 h0
    · rw [hpns] at hs; cases hs
    · rw [hfresh] at ho; cases ho
  have hmapP : lkFreshMapRefs H0 H addrs p = 0 := by
    unfold lkFreshMapRefs
    have hzero : ∀ x ∈ addrs, lkFreshObjRefs H0 H p x = 0 := by
      intro x hx; unfold lkFreshObjRefs
      cases h0x : H0 x with
      | some _ => simp
      | none =>
        simp only [Option.isNone_none, ↓reduceIte]
        cases hHx : H x with
        | none => rfl
        | some ox =>
          refine list_count_eq_zero_iff.mpr fun hpm => ?_
          rcases (h6 x ox hHx h0x).2.2.2.2.2 p hpm with h0 | hs | ⟨_, o, ho⟩
          · exact hp0 h0
          · rw [hpns] at hs; cases hs
          · rw [hfresh] at ho; cases ho
    rw [list_sum_map_congr hzero]; clear hzero
    suffices ∀ xs : List (BitVec 64), (xs.map (fun _ => 0)).sum = 0 from this addrs
    intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [ih]
  have hrefs : ∀ q, lkFreshMapRefs H0 (H.insert p eo) (p :: addrs) q =
      eo.pay.children.count q + lkFreshMapRefs H0 H addrs q := by
    intro q; unfold lkFreshMapRefs
    simp only [List.map_cons, List.sum_cons]
    have hhd : lkFreshObjRefs H0 (H.insert p eo) q p = eo.pay.children.count q := by
      unfold lkFreshObjRefs; simp [h0p, LkHeapMap.insert]
    have htl : (addrs.map (lkFreshObjRefs H0 (H.insert p eo) q)).sum =
        (addrs.map (lkFreshObjRefs H0 H q)).sum :=
      list_sum_map_congr fun x hx => by
        have hxp : x ≠ p := fun h => hpNotA (h ▸ hx)
        unfold lkFreshObjRefs; simp [LkHeapMap.insert, hxp]
    rw [hhd, htl]
  refine ⟨fun q o hq => ?_, h2, fun _ => Or.inr rfl, h4, h5, fun q o hq h0q => ?_,
    (fun _ _ h => by cases h), (fun _ hr => nomatch hr), fun r hr => ?_,
    p :: addrs, List.nodup_cons.mpr ⟨hpNotA, hnd⟩, fun q => ?_, fun q o hq h0q => ?_⟩
  · have hqp : q ≠ p := fun heq => by rw [heq, h0p] at hq; cases hq
    have h0 := h1 q o hq
    exact ⟨h0.1, h0.2.1, by simp [LkHeapMap.insert, hqp, h0.2.2]⟩
  · by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact ⟨hp0, hpns, htag, hnotMpz, hcs,
        fun c hc => hptr c (h9 c (List.mem_append_left _ hc))⟩
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
      have hw := h6 q o hq h0q
      exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
        fun c hc => hptr c (hw.2.2.2.2.2 c hc)⟩
  · rcases List.mem_cons.mp hr with rfl | hr'
    · exact Or.inr (Or.inr ⟨h0p, eo, by simp [LkHeapMap.insert]⟩)
    · exact hptr r (h9 r (List.mem_append_right _ hr'))
  · by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.insert]
    · simp [LkHeapMap.insert, hqp, hdom q]
  · rw [hrefs q]
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      right; rw [hrc1, hmapP, list_count_eq_zero_iff.mpr hnoSelf, List.count_cons_self,
        list_count_eq_zero_iff.mpr hnoRest]
      exact ⟨by decide, by decide, by simp [lkFreshMapRefs]⟩
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
      rcases hrc q o hq h0q with hst | ⟨h1q, hltq, heq⟩
      · left; exact hst
      · right; refine ⟨h1q, hltq, ?_⟩
        rw [List.count_append] at heq
        have hcntNe : (p :: rootsRest).count q = rootsRest.count q := by
          simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hqp)]
        rw [hcntNe]; omega

/-- Pure step-bounded worklist termination over `LkFreshWorklistOk`: every branch of
`LkDecChildrenOomPost` (push to back `Q ++ [c]`, freeze to `lkRcStuckSt`, or `decSharedAt`)
preserves `LkFreshWorklistOk` and `|fresh H_curr| + Q.length ≤ k`, draining `Q` completely! -/
private theorem lkFreshWorklist_children_ok {H0 : LkHeapMap} :
    ∀ (k : Nat) (H_curr : LkHeapMap) (Q : List (BitVec 64)) (H_queued : LkHeapMap)
      (pending roots : List (BitVec 64)),
      LkFreshWorklistOk H0 H_curr Q H_queued pending roots →
      (∃ addrs : List (BitVec 64), addrs.Nodup ∧ (∀ q, (∃ o, H_curr q = some o) ↔ q ∈ addrs) ∧
        (addrs.filter (fun q => (H0 q).isNone)).length + Q.length ≤ k) →
      LkDecChildrenOomPost LkPersistMap.empty H_curr Q H_queued pending
        (fun H1 Q1 Hq1 =>
          match k with
          | 0 => Q1 = [] ∧ Hq1 = LkHeapMap.empty ∧ LkFreshRcOk H0 H1 roots
          | k' + 1 =>
            (Q1 = [] ∧ Hq1 = LkHeapMap.empty ∧ LkFreshRcOk H0 H1 roots) ∨
            (∃ Q1' nxt o_nxt, Q1 = Q1' ++ [nxt] ∧ Hq1 nxt = some o_nxt ∧
              LkWorklistDropOomSafe LkPersistMap.empty
                (fun H' => LkFreshRcOk H0 H' roots) k' nxt o_nxt H1 Q1' (Hq1.erase nxt))) := by
  intro k
  induction k with
  | zero =>
    intro H_curr Q H_queued pending roots hwl ⟨addrsM, hndM, hdomM, hmeas⟩
    have hQnil : Q = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hnoFresh : ∀ q o, H_curr q = some o → H0 q ≠ none := fun q o hq h0 => by
      have hm : q ∈ addrsM.filter (fun x => (H0 x).isNone) :=
        List.mem_filter.mpr ⟨(hdomM q).mp ⟨o, hq⟩, by simp [h0]⟩
      have hpos := List.length_pos_of_mem hm; omega
    have hHqEmp : H_queued = LkHeapMap.empty := by
      funext q; cases hq : H_queued q with
      | none => rfl
      | some o => have hm := (hwl.2.2.2.2.1 q).mp ⟨o, hq⟩; rw [hQnil] at hm; cases hm
    induction pending with
    | nil =>
      subst hQnil; subst hHqEmp; exact ⟨rfl, rfl, hwl⟩
    | cons c cs ihP =>
      dsimp only [LkDecChildrenOomPost, LkDecChildOomPost]
      have hsc : c = 0#64 ∨ isTaggedScalar c = true := by
        rcases hwl.2.2.2.2.2.2.2.1 c List.mem_cons_self with h0 | hs | ⟨h0c, oc, hoc⟩
        · exact Or.inl h0
        · exact Or.inr hs
        · exact absurd h0c (hnoFresh c oc hoc)
      rw [ite_eq_left hsc]
      rcases hwl with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, as0, hnd0, hdom0, hrc0⟩
      exact ihP ⟨h1, h2, h3, h4, h5, h6, h7, fun r hr => h8 r (List.mem_cons_of_mem _ hr), h9,
        as0, hnd0, hdom0, fun q o hq h0 => absurd h0 (hnoFresh q o hq)⟩
  | succ k' ih =>
    intro H_curr Q H_queued pending roots hwl ⟨addrsM, hndM, hdomM, hmeas⟩
    induction pending generalizing H_curr Q H_queued addrsM with
    | nil =>
      dsimp only [LkDecChildrenOomPost]
      by_cases hQ0 : Q = []
      · subst hQ0
        have hHqEmp : H_queued = LkHeapMap.empty := by
          funext q; cases hq : H_queued q with
          | none => rfl
          | some o => have hm := (hwl.2.2.2.2.1 q).mp ⟨o, hq⟩; cases hm
        subst hHqEmp; exact Or.inl ⟨rfl, rfl, hwl⟩
      · obtain ⟨Q1', nxt, hQeq⟩ := list_exists_snoc hQ0
        subst hQeq
        rcases hwl with ⟨h1, h2, h3, h4, h5, h6, h7, _, h9, addrs, hnd, hdom, hrc⟩
        obtain ⟨hndQ', hnotQ'⟩ := list_nodup_of_append_singleton h4
        obtain ⟨o_nxt, hQnxt⟩ := (h5 nxt).mpr (List.mem_append_right _ List.mem_cons_self)
        have h0nxt : H0 nxt = none := h2 nxt o_nxt hQnxt
        have hwNxt := h7 nxt o_nxt hQnxt
        have hwl' : LkFreshWorklistOk H0 H_curr Q1' (H_queued.erase nxt) o_nxt.pay.children
            roots := by
          refine ⟨h1, fun q o hq => ?_, fun q => ?_, hndQ', fun q => ?_, h6, fun q o hq => ?_,
            hwNxt.2.2.2.2.2, h9, addrs, hnd, hdom, fun q o hq h0q => ?_⟩
          · by_cases hqn : q = nxt
            · subst hqn; simp [LkHeapMap.erase] at hq
            · simp only [LkHeapMap.erase, hqn, ↓reduceIte] at hq; exact h2 q o hq
          · by_cases hqn : q = nxt
            · subst hqn; exact Or.inr (by simp [LkHeapMap.erase])
            · simp only [LkHeapMap.erase, hqn, ↓reduceIte]; exact h3 q
          · by_cases hqn : q = nxt
            · subst hqn; simp [LkHeapMap.erase, hnotQ']
            · simp [LkHeapMap.erase, hqn, h5 q]
          · by_cases hqn : q = nxt
            · subst hqn; simp [LkHeapMap.erase] at hq
            · simp only [LkHeapMap.erase, hqn, ↓reduceIte] at hq; exact h7 q o hq
          · have hqRefs : lkFreshMapRefs H0 H_queued (Q1' ++ [nxt]) q =
                o_nxt.pay.children.count q + lkFreshMapRefs H0 (H_queued.erase nxt) Q1' q := by
              unfold lkFreshMapRefs; rw [list_sum_map_append]; simp only [List.map_cons,
                List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
              have hlast : lkFreshObjRefs H0 H_queued q nxt = o_nxt.pay.children.count q := by
                unfold lkFreshObjRefs; simp [h0nxt, hQnxt]
              have hpre : (Q1'.map (lkFreshObjRefs H0 H_queued q)).sum =
                  (Q1'.map (lkFreshObjRefs H0 (H_queued.erase nxt) q)).sum :=
                list_sum_map_congr fun x hx => by
                  have hxn : x ≠ nxt := fun h => hnotQ' (h ▸ hx)
                  unfold lkFreshObjRefs; simp [LkHeapMap.erase, hxn]
              rw [hlast, hpre, Nat.add_comm]
            rcases hrc q o hq h0q with hst | ⟨h1q, hltq, heq⟩
            · left; exact hst
            · right; rw [hqRefs] at heq; simp only [List.count_nil] at heq
              exact ⟨h1q, hltq, by omega⟩
        have hlenQ : (Q1' ++ [nxt]).length = Q1'.length + 1 := by simp
        have hstep := ih H_curr Q1' (H_queued.erase nxt) o_nxt.pay.children roots hwl'
          ⟨addrsM, hndM, hdomM, by omega⟩
        refine Or.inr ⟨Q1', nxt, o_nxt, rfl, hQnxt, ?_⟩
        cases k' with
        | zero => exact hstep
        | succ _ => exact hstep
    | cons c cs ihP =>
      dsimp only [LkDecChildrenOomPost, LkDecChildOomPost]
      by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
      · rw [ite_eq_left hskip]
        rcases hwl with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, addrs, hnd, hdom, hrc⟩
        have hwl' : LkFreshWorklistOk H0 H_curr Q H_queued cs roots := by
          refine ⟨h1, h2, h3, h4, h5, h6, h7,
            fun r hr => h8 r (List.mem_cons_of_mem _ hr), h9, addrs, hnd, hdom,
            fun q o hq h0q => ?_⟩
          have hw := h6 q o hq h0q
          have hcq : c ≠ q := fun heq => by
            subst heq; rcases hskip with h0' | hsc; exact hw.1 h0'; rw [hw.2.1] at hsc; cases hsc
          have hc0 : (c :: cs).count q = cs.count q := by
            simp [List.count_cons, beq_eq_false_iff_ne.mpr hcq]
          rw [← hc0]; exact hrc q o hq h0q
        exact ihP H_curr Q H_queued hwl' addrsM hndM hdomM hmeas
      · rw [ite_eq_right hskip]; dsimp only [LkPersistMap.empty]
        rcases hwl with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, addrs, hnd, hdom, hrc⟩
        have hfc : H0 c = none ∧ ∃ oc, H_curr c = some oc := by
          rcases h8 c List.mem_cons_self with h0 | hs | hok
          · exact absurd (Or.inl h0) hskip
          · exact absurd (Or.inr hs) hskip
          · exact hok
        obtain ⟨h0c, oc, hHc⟩ := hfc
        rw [hHc]; dsimp only
        have hstC := lkDecRc1_st_props oc.hdr
        by_cases hlast : lkRcIsLastRef oc.hdr.rc = true
        · rw [ite_eq_left hlast]
          -- `oc` has `rc = 1`: ZERO other references in `roots`, `cs`, `H_curr`, or `H_queued`!
          have h1c : oc.hdr.rc.toNat = 1 ∧
              1 = roots.count c + (c :: cs).count c +
                  lkFreshMapRefs H0 H_curr addrs c + lkFreshMapRefs H0 H_queued Q c := by
            rcases hrc c oc hHc h0c with hst | ⟨h1v, hltv, heq⟩
            · rw [(hstC.1 hst).2] at hlast; cases hlast
            · have hrc1 := (hstC.2 h1v hltv).1.mp hlast
              exact ⟨hrc1, by omega⟩
          have hcntC : (c :: cs).count c = cs.count c + 1 := by simp [List.count_cons_self]
          have hroots0 : roots.count c = 0 := by omega
          have hcs0 : cs.count c = 0 := by omega
          have hcurr0 : lkFreshMapRefs H0 H_curr addrs c = 0 := by omega
          have hq0 : lkFreshMapRefs H0 H_queued Q c = 0 := by omega
          have hcNotRoots : c ∉ roots := list_count_eq_zero_iff.mp hroots0
          have hcNotCs : c ∉ cs := list_count_eq_zero_iff.mp hcs0
          have hcNotCurrCh : ∀ q o, H_curr q = some o → H0 q = none → c ∉ o.pay.children := by
            intro q o hq h0q
            have hzq := list_sum_map_eq_zero hcurr0 q ((hdom q).mp ⟨o, hq⟩)
            unfold lkFreshObjRefs at hzq; simp [h0q, hq] at hzq
            exact list_count_eq_zero_iff.mp hzq
          have hcNotQCh : ∀ q o, H_queued q = some o → c ∉ o.pay.children := by
            intro q o hq
            have hzq := list_sum_map_eq_zero hq0 q ((h5 q).mp ⟨o, hq⟩)
            unfold lkFreshObjRefs at hzq; simp [h2 q o hq, hq] at hzq
            exact list_count_eq_zero_iff.mp hzq
          have hcNotQ : c ∉ Q := fun hm => by
            obtain ⟨oq, hqq⟩ := (h5 c).mpr hm
            rcases h3 c with hne | hne; rw [hHc] at hne; cases hne; rw [hqq] at hne; cases hne
          constructor
          · -- Branch 1: Push `c` to back `Q ++ [c]` (`H_curr.erase c`, `H_queued.insert c oc`)
            have hptr' : ∀ r, r ≠ c → LkFreshPtr H0 H_curr r →
                LkFreshPtr H0 (H_curr.erase c) r := by
              intro r hrne hr; rcases hr with rfl | hs | ⟨h0r, or0, hHr⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl hs)
              · exact Or.inr (Or.inr ⟨h0r, or0, by simp [LkHeapMap.erase, hrne, hHr]⟩)
            have hcMemA : c ∈ addrs := (hdom c).mp ⟨oc, hHc⟩
            have hcMemM : c ∈ addrsM := (hdomM c).mp ⟨oc, hHc⟩
            have hwl' : LkFreshWorklistOk H0 (H_curr.erase c) (Q ++ [c]) (H_queued.insert c oc) cs
                roots := by
              refine ⟨fun p o hp => ?_, fun q o hq => ?_, fun q => ?_,
                list_nodup_append_singleton h4 hcNotQ, fun q => ?_, fun q o hq h0q => ?_,
                fun q o hq => ?_, fun r hr => ?_, fun r hr => ?_,
                addrs.erase c, list_nodup_erase hnd, fun q => ?_, fun q o hq h0q => ?_⟩
              · have hpc : p ≠ c := fun h => by rw [h, h0c] at hp; cases hp
                have h0 := h1 p o hp
                exact ⟨h0.1, h0.2.1, by simp [LkHeapMap.erase, hpc, h0.2.2]⟩
              · by_cases hqc : q = c
                · subst hqc; exact h0c
                · simp only [LkHeapMap.insert, hqc, ↓reduceIte] at hq; exact h2 q o hq
              · by_cases hqc : q = c
                · subst hqc; exact Or.inl (by simp [LkHeapMap.erase])
                · simp only [LkHeapMap.erase, LkHeapMap.insert, hqc, ↓reduceIte]; exact h3 q
              · by_cases hqc : q = c
                · subst hqc; simp [LkHeapMap.insert]
                · simp [LkHeapMap.insert, hqc, h5 q]
              · by_cases hqc : q = c
                · subst hqc; simp [LkHeapMap.erase] at hq
                · simp only [LkHeapMap.erase, hqc, ↓reduceIte] at hq
                  have hw := h6 q o hq h0q
                  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
                    fun ch hch => hptr' ch (fun h => hcNotCurrCh q o hq h0q (h ▸ hch))
                      (hw.2.2.2.2.2 ch hch)⟩
              · by_cases hqc : q = c
                · subst hqc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
                  subst hq
                  have hw := h6 q oc hHc h0c
                  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
                    fun ch hch => hptr' ch (fun h => hcNotCurrCh q oc hHc h0c (h ▸ hch))
                      (hw.2.2.2.2.2 ch hch)⟩
                · simp only [LkHeapMap.insert, hqc, ↓reduceIte] at hq
                  have hw := h7 q o hq
                  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
                    fun ch hch => hptr' ch (fun h => hcNotQCh q o hq (h ▸ hch))
                      (hw.2.2.2.2.2 ch hch)⟩
              · exact hptr' r (fun h => hcNotCs (h ▸ hr)) (h8 r (List.mem_cons_of_mem _ hr))
              · exact hptr' r (fun h => hcNotRoots (h ▸ hr)) (h9 r hr)
              · rw [list_mem_erase_iff_of_nodup hnd]
                by_cases hqc : q = c
                · subst hqc; simp [LkHeapMap.erase]
                · simp [LkHeapMap.erase, hqc, hdom q]
              · by_cases hqc : q = c
                · subst hqc; simp [LkHeapMap.erase] at hq
                · simp only [LkHeapMap.erase, hqc, ↓reduceIte] at hq
                  have hcurrSplit : lkFreshMapRefs H0 H_curr addrs q =
                      oc.pay.children.count q +
                      lkFreshMapRefs H0 (H_curr.erase c) (addrs.erase c) q := by
                    unfold lkFreshMapRefs
                    rw [list_sum_map_erase (lkFreshObjRefs H0 H_curr q) hnd hcMemA]
                    have hhd : lkFreshObjRefs H0 H_curr q c = oc.pay.children.count q := by
                      unfold lkFreshObjRefs; simp [h0c, hHc]
                    have htl : ((addrs.erase c).map (lkFreshObjRefs H0 H_curr q)).sum =
                        ((addrs.erase c).map (lkFreshObjRefs H0 (H_curr.erase c) q)).sum :=
                      list_sum_map_congr fun x hx => by
                        have hxc : x ≠ c := ((list_mem_erase_iff_of_nodup hnd).mp hx).1
                        unfold lkFreshObjRefs; simp [LkHeapMap.erase, hxc]
                    rw [hhd, htl]
                  have hqJoin : lkFreshMapRefs H0 (H_queued.insert c oc) (Q ++ [c]) q =
                      oc.pay.children.count q + lkFreshMapRefs H0 H_queued Q q := by
                    unfold lkFreshMapRefs; rw [list_sum_map_append]
                    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                      Nat.add_zero]
                    have htl : lkFreshObjRefs H0 (H_queued.insert c oc) q c =
                        oc.pay.children.count q := by
                      unfold lkFreshObjRefs; simp [h0c, LkHeapMap.insert]
                    have hpre : (Q.map (lkFreshObjRefs H0 (H_queued.insert c oc) q)).sum =
                        (Q.map (lkFreshObjRefs H0 H_queued q)).sum :=
                      list_sum_map_congr fun x hx => by
                        have hxc : x ≠ c := fun h => hcNotQ (h ▸ hx)
                        unfold lkFreshObjRefs; simp [LkHeapMap.insert, hxc]
                    rw [htl, hpre, Nat.add_comm]
                  rcases hrc q o hq h0q with hst | ⟨h1q, hltq, heq⟩
                  · left; exact hst
                  · right; rw [hcurrSplit] at heq; rw [hqJoin]
                    have hcsEq : (c :: cs).count q = cs.count q := by
                      simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hqc)]
                    rw [hcsEq] at heq; exact ⟨h1q, hltq, by omega⟩
            have hlenDrop := list_filter_erase_len (fun q => (H0 q).isNone) hndM hcMemM
              (by simp [h0c])
            have hlenQ : (Q ++ [c]).length = Q.length + 1 := by simp
            exact ihP (H_curr.erase c) (Q ++ [c]) (H_queued.insert c oc) hwl'
              (addrsM.erase c) (list_nodup_erase hndM)
              (fun q => by
                rw [list_mem_erase_iff_of_nodup hndM]
                by_cases hqc : q = c
                · subst hqc; simp [LkHeapMap.erase]
                · simp [LkHeapMap.erase, hqc, hdomM q])
              (by omega)
          · -- Branch 2: Freeze `c` to `lkRcStuckSt` on `del_stack` OOM!
            let oFrz : LkHeapObj := { oc with hdr := { oc.hdr with rc := lkRcStuckSt } }
            let Hfrz : LkHeapMap := H_curr.insert c oFrz
            have hptrF : ∀ r, LkFreshPtr H0 H_curr r → LkFreshPtr H0 Hfrz r := by
              intro r hr; rcases hr with rfl | hs | ⟨h0r, or0, hHr⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl hs)
              · dsimp only [Hfrz]; by_cases hrc' : r = c
                · subst hrc'; exact Or.inr (Or.inr ⟨h0r, oFrz, by simp [LkHeapMap.insert]⟩)
                · exact Or.inr (Or.inr ⟨h0r, or0, by simp [LkHeapMap.insert, hrc', hHr]⟩)
            have hrefsF : ∀ q,
                lkFreshMapRefs H0 Hfrz addrs q = lkFreshMapRefs H0 H_curr addrs q := by
              intro q; unfold lkFreshMapRefs
              refine list_sum_map_congr fun x _ => ?_
              unfold lkFreshObjRefs; dsimp only [Hfrz, oFrz]
              by_cases hxc : x = c
              · subst hxc; simp [LkHeapMap.insert, hHc]
              · simp [LkHeapMap.insert, hxc]
            have hwlF : LkFreshWorklistOk H0 Hfrz Q H_queued cs roots := by
              refine ⟨fun p o hp => ?_, h2, fun q => ?_, h4, h5, fun q o hq h0q => ?_,
                fun q o hq => ?_, fun r hr => hptrF r (h8 r (List.mem_cons_of_mem _ hr)),
                fun r hr => hptrF r (h9 r hr), addrs, hnd, fun q => ?_, fun q o hq h0q => ?_⟩
              · have hpc : p ≠ c := fun h => by rw [h, h0c] at hp; cases hp
                have h0 := h1 p o hp
                exact ⟨h0.1, h0.2.1, by dsimp only [Hfrz]; simp [LkHeapMap.insert, hpc, h0.2.2]⟩
              · dsimp only [Hfrz]; by_cases hqc : q = c
                · subst hqc; rcases h3 q with hne | hne
                  · rw [hHc] at hne; cases hne
                  · exact Or.inr hne
                · simp [LkHeapMap.insert, hqc]; exact h3 q
              · dsimp only [Hfrz] at hq
                by_cases hqc : q = c
                · subst hqc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
                  subst hq; have hw := h6 q oc hHc h0c
                  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
                    fun ch hch => hptrF ch (hw.2.2.2.2.2 ch hch)⟩
                · simp only [LkHeapMap.insert, hqc, ↓reduceIte] at hq
                  have hw := h6 q o hq h0q
                  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
                    fun ch hch => hptrF ch (hw.2.2.2.2.2 ch hch)⟩
              · have hw := h7 q o hq
                exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
                  fun ch hch => hptrF ch (hw.2.2.2.2.2 ch hch)⟩
              · dsimp only [Hfrz]; by_cases hqc : q = c
                · subst hqc; simp [LkHeapMap.insert, (hdom q).mp ⟨oc, hHc⟩]
                · simp [LkHeapMap.insert, hqc, hdom q]
              · dsimp only [Hfrz] at hq; rw [hrefsF q]
                by_cases hqc : q = c
                · subst hqc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
                  subst hq; exact Or.inl rfl
                · simp only [LkHeapMap.insert, hqc, ↓reduceIte] at hq
                  rcases hrc q o hq h0q with hst | ⟨h1v, hltv, heq⟩
                  · left; exact hst
                  · right; refine ⟨h1v, hltv, ?_⟩
                    have hcsEq : (c :: cs).count q = cs.count q := by
                      simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hqc)]
                    rw [hcsEq] at heq; exact heq
            exact ihP Hfrz Q H_queued hwlF addrsM hndM
              (fun q => by
                dsimp only [Hfrz]; by_cases hqc : q = c
                · subst hqc; simp [LkHeapMap.insert, (hdomM q).mp ⟨oc, hHc⟩]
                · simp [LkHeapMap.insert, hqc, hdomM q]) hmeas
        · rw [ite_eq_right hlast]
          have hnf : lkRcIsLastRef oc.hdr.rc = false := Bool.eq_false_iff.mpr hlast
          have hdecEq : H_curr.decSharedAt c =
              H_curr.insert c { oc with hdr := lkDecRc1 oc.hdr } := by
            unfold LkHeapMap.decSharedAt; rw [hHc]
          have hptr' : ∀ r, LkFreshPtr H0 H_curr r → LkFreshPtr H0 (H_curr.decSharedAt c) r := by
            intro r hr; rcases hr with rfl | hs | ⟨h0r, or0, hHr⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl hs)
            · rw [hdecEq]; by_cases hrc' : r = c
              · subst hrc'
                exact Or.inr (Or.inr ⟨h0r, { oc with hdr := lkDecRc1 oc.hdr },
                  by simp [LkHeapMap.insert]⟩)
              · exact Or.inr (Or.inr ⟨h0r, or0, by simp [LkHeapMap.insert, hrc', hHr]⟩)
          have hCdec : LkFreshObjWf H0 (H_curr.decSharedAt c) c
              { oc with hdr := lkDecRc1 oc.hdr } := by
            have hw := h6 c oc hHc h0c
            have htg : (lkDecRc1 oc.hdr).tag = oc.hdr.tag ∧
                (lkDecRc1 oc.hdr).csSz = oc.hdr.csSz := by
              rcases hrc c oc hHc h0c with hst | ⟨h1v, hltv, _⟩
              · rw [(hstC.1 hst).1]; exact ⟨rfl, rfl⟩
              · have hd := (hstC.2 h1v hltv).2 hnf
                exact ⟨hd.2.2.2.1, hd.2.2.2.2.2⟩
            exact ⟨hw.1, hw.2.1, by rw [htg.1]; exact hw.2.2.1, hw.2.2.2.1,
              fun objs sc hpy => by simpa [htg.2] using hw.2.2.2.2.1 objs sc hpy,
              fun ch hch => hptr' ch (hw.2.2.2.2.2 ch hch)⟩
          have hrefs : ∀ q, lkFreshMapRefs H0 (H_curr.decSharedAt c) addrs q =
              lkFreshMapRefs H0 H_curr addrs q := by
            intro q; unfold lkFreshMapRefs
            refine list_sum_map_congr fun x _ => ?_
            unfold lkFreshObjRefs; rw [hdecEq]
            by_cases hxc : x = c
            · subst hxc; simp [LkHeapMap.insert, hHc]
            · simp [LkHeapMap.insert, hxc]
          have hwl' : LkFreshWorklistOk H0 (H_curr.decSharedAt c) Q H_queued cs roots := by
            refine ⟨fun p o hp => ?_, h2, fun q => ?_, h4, h5, fun q o hq h0q => ?_,
              fun q o hq => ?_, fun r hr => hptr' r (h8 r (List.mem_cons_of_mem _ hr)),
              fun r hr => hptr' r (h9 r hr), addrs, hnd, fun q => ?_, fun q o hq h0q => ?_⟩
            · have hpc : p ≠ c := fun h => by rw [h, h0c] at hp; cases hp
              have h0 := h1 p o hp
              exact ⟨h0.1, h0.2.1, by rw [hdecEq]; simp [LkHeapMap.insert, hpc, h0.2.2]⟩
            · rw [hdecEq]; by_cases hqc : q = c
              · subst hqc; rcases h3 q with hne | hne
                · rw [hHc] at hne; cases hne
                · exact Or.inr hne
              · simp [LkHeapMap.insert, hqc]; exact h3 q
            · rw [hdecEq] at hq
              by_cases hqc : q = c
              · subst hqc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
                subst hq; exact hCdec
              · simp only [LkHeapMap.insert, hqc, ↓reduceIte] at hq
                have hw := h6 q o hq h0q
                exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
                  fun ch hch => hptr' ch (hw.2.2.2.2.2 ch hch)⟩
            · have hw := h7 q o hq
              exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
                fun ch hch => hptr' ch (hw.2.2.2.2.2 ch hch)⟩
            · rw [hdecEq]; by_cases hqc : q = c
              · subst hqc; simp [LkHeapMap.insert, (hdom q).mp ⟨oc, hHc⟩]
              · simp [LkHeapMap.insert, hqc, hdom q]
            · rw [hdecEq] at hq; rw [hrefs q]
              by_cases hqc : q = c
              · subst hqc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
                subst hq
                rcases hrc q oc hHc h0q with hst | ⟨h1v, hltv, heq⟩
                · left; rw [(hstC.1 hst).1]; exact hst
                · have hd := (hstC.2 h1v hltv).2 hnf
                  right; refine ⟨hd.2.1, hd.2.2.1, ?_⟩
                  have hcntC : (q :: cs).count q = cs.count q + 1 := by simp [List.count_cons_self]
                  rw [hcntC] at heq
                  change (lkDecRc1 oc.hdr).rc.toNat = _
                  rw [hd.1]; omega
              · simp only [LkHeapMap.insert, hqc, ↓reduceIte] at hq
                rcases hrc q o hq h0q with hst | ⟨h1v, hltv, heq⟩
                · left; exact hst
                · right; refine ⟨h1v, hltv, ?_⟩
                  have hcsEq : (c :: cs).count q = cs.count q := by
                    simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hqc)]
                  rw [hcsEq] at heq; exact heq
          exact ihP (H_curr.decSharedAt c) Q H_queued hwl' addrsM hndM
            (fun q => by
              rw [hdecEq]; by_cases hqc : q = c
              · subst hqc; simp [LkHeapMap.insert, (hdomM q).mp ⟨oc, hHc⟩]
              · simp [LkHeapMap.insert, hqc, hdomM q]) hmeas

/-- **Universal Fresh-Subheap `lk_dec` Step (`lkTwoZoneExt_fresh_dec_step`):**
drops ANY pointer `p` at the head of `roots` (`p :: rootsRest`) using real compiled
`lkDecExtCoreSpec` over `LkTwoZoneExtInv`, supporting arbitrary-depth DAG frees on OOM and
restoring exact `LkFreshRcOk H0 H' rootsRest`! -/
theorem lkTwoZoneExt_fresh_dec_step {rt p : BitVec 64} {H0 H : LkHeapMap} {ext : AllocMap}
    {rootsRest : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hFr : LkFreshRcOk H0 H (p :: rootsRest))
    (hExtFr : LkExtFramed ext F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkFreshRcOk H0 H' rootsRest →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, p, ()) m Q X := by
  rcases hFr with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, addrs, hnd, hdom, hrc⟩
  have hFr0 : LkFreshRcOk H0 H (p :: rootsRest) :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, addrs, hnd, hdom, hrc⟩
  rcases h9 p List.mem_cons_self with rfl | hsc | ⟨h0p, op, hHp⟩
  · have hnone := lkFresh_none_of_null_or_sc h1 h6 (Or.inl rfl)
    refine lkTwoZoneExt_dec_nonfree_step hExtFr hm (Or.inl rfl) fun m' hm' => ?_
    have hd : H.decSharedAt 0#64 = H := by unfold LkHeapMap.decSharedAt; rw [hnone]
    exact hQ 0#32 H m' (lkFreshRcOk_drop_scalar (Or.inl rfl) hFr0) (hd ▸ hm')
  · have hnone := lkFresh_none_of_null_or_sc h1 h6 (Or.inr hsc)
    refine lkTwoZoneExt_dec_nonfree_step hExtFr hm (Or.inr (Or.inl hsc)) fun m' hm' => ?_
    have hd : H.decSharedAt p = H := by unfold LkHeapMap.decSharedAt; rw [hnone]
    exact hQ 0#32 H m' (lkFreshRcOk_drop_scalar (Or.inr hsc) hFr0) (hd ▸ hm')
  · have hstP := lkDecRc1_st_props op.hdr
    by_cases hlast : lkRcIsLastRef op.hdr.rc = true
    · -- Freeing `p` (`rc = 1`): transition via `LkWorklistDropOomSafe`!
      have h1p : op.hdr.rc.toNat = 1 ∧
          1 = (p :: rootsRest).count p + lkFreshMapRefs H0 H addrs p := by
        rcases hrc p op hHp h0p with hst | ⟨h1v, hltv, heq⟩
        · rw [(hstP.1 hst).2] at hlast; cases hlast
        · have hrc1 := (hstP.2 h1v hltv).1.mp hlast
          have hqZ : lkFreshMapRefs H0 LkHeapMap.empty [] p = 0 := rfl
          rw [hqZ, List.count_nil] at heq
          exact ⟨hrc1, by omega⟩
      have hcntP : (p :: rootsRest).count p = rootsRest.count p + 1 := by
        simp [List.count_cons_self]
      have hroots0 : rootsRest.count p = 0 := by omega
      have hcurr0 : lkFreshMapRefs H0 H addrs p = 0 := by omega
      have hpNotRoots : p ∉ rootsRest := list_count_eq_zero_iff.mp hroots0
      have hpNotCh : ∀ q o, H q = some o → H0 q = none → p ∉ o.pay.children := by
        intro q o hq h0q
        have hzq := list_sum_map_eq_zero hcurr0 q ((hdom q).mp ⟨o, hq⟩)
        unfold lkFreshObjRefs at hzq; simp [h0q, hq] at hzq
        exact list_count_eq_zero_iff.mp hzq
      have hptr' : ∀ r, r ≠ p → LkFreshPtr H0 H r → LkFreshPtr H0 (H.erase p) r := by
        intro r hrne hr; rcases hr with rfl | hs | ⟨h0r, or0, hHr⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hs)
        · exact Or.inr (Or.inr ⟨h0r, or0, by simp [LkHeapMap.erase, hrne, hHr]⟩)
      have hpMemA : p ∈ addrs := (hdom p).mp ⟨op, hHp⟩
      have hwl1 : LkFreshWorklistOk H0 (H.erase p) [] LkHeapMap.empty op.pay.children
          rootsRest := by
        refine ⟨fun q o hq => ?_, h2, fun _ => Or.inr rfl, h4, h5, fun q o hq h0q => ?_,
          (fun _ _ h => by cases h),
          fun c hc => hptr' c (fun h => hpNotCh p op hHp h0p (h ▸ hc))
            ((h6 p op hHp h0p).2.2.2.2.2 c hc),
          fun r hr => hptr' r (fun h => hpNotRoots (h ▸ hr)) (h9 r (List.mem_cons_of_mem _ hr)),
          addrs.erase p, list_nodup_erase hnd, fun q => ?_, fun q o hq h0q => ?_⟩
        · have hqp : q ≠ p := fun h => by rw [h, h0p] at hq; cases hq
          have h0 := h1 q o hq
          exact ⟨h0.1, h0.2.1, by simp [LkHeapMap.erase, hqp, h0.2.2]⟩
        · by_cases hqp : q = p
          · subst hqp; simp [LkHeapMap.erase] at hq
          · simp only [LkHeapMap.erase, hqp, ↓reduceIte] at hq
            have hw := h6 q o hq h0q
            exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
              fun ch hch => hptr' ch (fun h => hpNotCh q o hq h0q (h ▸ hch))
                (hw.2.2.2.2.2 ch hch)⟩
        · rw [list_mem_erase_iff_of_nodup hnd]
          by_cases hqp : q = p
          · subst hqp; simp [LkHeapMap.erase]
          · simp [LkHeapMap.erase, hqp, hdom q]
        · by_cases hqp : q = p
          · subst hqp; simp [LkHeapMap.erase] at hq
          · simp only [LkHeapMap.erase, hqp, ↓reduceIte] at hq
            have hcurrSplit : lkFreshMapRefs H0 H addrs q =
                op.pay.children.count q + lkFreshMapRefs H0 (H.erase p) (addrs.erase p) q := by
              unfold lkFreshMapRefs
              rw [list_sum_map_erase (lkFreshObjRefs H0 H q) hnd hpMemA]
              have hhd : lkFreshObjRefs H0 H q p = op.pay.children.count q := by
                unfold lkFreshObjRefs; simp [h0p, hHp]
              have htl : ((addrs.erase p).map (lkFreshObjRefs H0 H q)).sum =
                  ((addrs.erase p).map (lkFreshObjRefs H0 (H.erase p) q)).sum :=
                list_sum_map_congr fun x hx => by
                  have hxp : x ≠ p := ((list_mem_erase_iff_of_nodup hnd).mp hx).1
                  unfold lkFreshObjRefs; simp [LkHeapMap.erase, hxp]
              rw [hhd, htl]
            rcases hrc q o hq h0q with hst | ⟨h1q, hltq, heq⟩
            · left; exact hst
            · right; rw [hcurrSplit] at heq
              have hrEq : (p :: rootsRest).count q = rootsRest.count q := by
                simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hqp)]
              rw [hrEq] at heq; simp only [List.count_nil] at heq
              exact ⟨h1q, hltq, by omega⟩
      let steps := ((addrs.erase p).filter (fun q => (H0 q).isNone)).length
      have hdrop0 := lkFreshWorklist_children_ok steps (H.erase p) [] LkHeapMap.empty
        op.pay.children rootsRest hwl1
        ⟨addrs.erase p, list_nodup_erase hnd, fun q => by
          rw [list_mem_erase_iff_of_nodup hnd]
          by_cases hqp : q = p
          · subst hqp; simp [LkHeapMap.erase]
          · simp [LkHeapMap.erase, hqp, hdom q], by simp [steps]⟩
      have hdrop : LkWorklistDropOomSafe LkPersistMap.empty
          (fun H' => LkFreshRcOk H0 H' rootsRest) steps p op (H.erase p) [] LkHeapMap.empty := by
        cases hstE : steps with
        | zero => rw [hstE] at hdrop0; exact hdrop0
        | succ k' => rw [hstE] at hdrop0; exact hdrop0
      exact lkTwoZoneExt_dec_free_step hExtFr hm hHp hlast hdrop fun H' m' hFr' hm' =>
        hQ 1#32 H' m' hFr' hm'
    · -- Non-freeing `p`: `lkTwoZoneExt_dec_nonfree_step`!
      have hnf : lkRcIsLastRef op.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      refine lkTwoZoneExt_dec_nonfree_step hExtFr hm (Or.inr (Or.inr ⟨op, hHp, hnf⟩))
        fun m' hm' => hQ 0#32 (H.decSharedAt p) m' ?_ hm'
      have hdecEq : H.decSharedAt p = H.insert p { op with hdr := lkDecRc1 op.hdr } := by
        unfold LkHeapMap.decSharedAt; rw [hHp]
      have hptr' : ∀ r, LkFreshPtr H0 H r → LkFreshPtr H0 (H.decSharedAt p) r := by
        intro r hr; rcases hr with rfl | hs | ⟨h0r, or0, hHr⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hs)
        · rw [hdecEq]; by_cases hrp : r = p
          · subst hrp
            exact Or.inr (Or.inr ⟨h0r, { op with hdr := lkDecRc1 op.hdr },
              by simp [LkHeapMap.insert]⟩)
          · exact Or.inr (Or.inr ⟨h0r, or0, by simp [LkHeapMap.insert, hrp, hHr]⟩)
      have hPdec : LkFreshObjWf H0 (H.decSharedAt p) p { op with hdr := lkDecRc1 op.hdr } := by
        have hw := h6 p op hHp h0p
        have htg : (lkDecRc1 op.hdr).tag = op.hdr.tag ∧
            (lkDecRc1 op.hdr).csSz = op.hdr.csSz := by
          rcases hrc p op hHp h0p with hst | ⟨h1v, hltv, _⟩
          · rw [(hstP.1 hst).1]; exact ⟨rfl, rfl⟩
          · have hd := (hstP.2 h1v hltv).2 hnf
            exact ⟨hd.2.2.2.1, hd.2.2.2.2.2⟩
        exact ⟨hw.1, hw.2.1, by rw [htg.1]; exact hw.2.2.1, hw.2.2.2.1,
          fun objs sc hpy => by simpa [htg.2] using hw.2.2.2.2.1 objs sc hpy,
          fun ch hch => hptr' ch (hw.2.2.2.2.2 ch hch)⟩
      have hrefs : ∀ q, lkFreshMapRefs H0 (H.decSharedAt p) addrs q =
          lkFreshMapRefs H0 H addrs q := by
        intro q; unfold lkFreshMapRefs
        refine list_sum_map_congr fun x _ => ?_
        unfold lkFreshObjRefs; rw [hdecEq]
        by_cases hxp : x = p
        · subst hxp; simp [LkHeapMap.insert, hHp]
        · simp [LkHeapMap.insert, hxp]
      refine ⟨fun q o hq => ?_, h2, fun _ => Or.inr rfl, h4, h5, fun q o hq h0q => ?_,
        (fun _ _ h => by cases h), (fun _ hr => nomatch hr),
        fun r hr => hptr' r (h9 r (List.mem_cons_of_mem _ hr)),
        addrs, hnd, fun q => ?_, fun q o hq h0q => ?_⟩
      · have hqp : q ≠ p := fun h => by rw [h, h0p] at hq; cases hq
        have h0 := h1 q o hq
        exact ⟨h0.1, h0.2.1, by rw [hdecEq]; simp [LkHeapMap.insert, hqp, h0.2.2]⟩
      · rw [hdecEq] at hq
        by_cases hqp : q = p
        · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; exact hPdec
        · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
          have hw := h6 q o hq h0q
          exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
            fun ch hch => hptr' ch (hw.2.2.2.2.2 ch hch)⟩
      · rw [hdecEq]; by_cases hqp : q = p
        · subst hqp; simp [LkHeapMap.insert, (hdom q).mp ⟨op, hHp⟩]
        · simp [LkHeapMap.insert, hqp, hdom q]
      · rw [hdecEq] at hq; rw [hrefs q]
        by_cases hqp : q = p
        · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq
          rcases hrc q op hHp h0q with hst | ⟨h1v, hltv, heq⟩
          · left; rw [(hstP.1 hst).1]; exact hst
          · have hd := (hstP.2 h1v hltv).2 hnf
            right; refine ⟨hd.2.1, hd.2.2.1, ?_⟩
            have hcntP : (q :: rootsRest).count q = rootsRest.count q + 1 := by
              simp [List.count_cons_self]
            rw [hcntP] at heq
            change (lkDecRc1 op.hdr).rc.toNat = _
            rw [hd.1]; omega
        · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
          rcases hrc q o hq h0q with hst | ⟨h1v, hltv, heq⟩
          · left; exact hst
          · right; refine ⟨h1v, hltv, ?_⟩
            have hrEq : (p :: rootsRest).count q = rootsRest.count q := by
              simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hqp)]
            rw [hrEq] at heq; exact heq

/-- Non-freeing `lk_dec(rt, p)` step for a fresh root `p` that still has an incoming reference
(either another copy in `rootsRest` or a fresh parent `q` with `LkFreshHasChild H0 H q p`),
guaranteeing `H ⊆_heap H'`! -/
theorem lkTwoZoneExt_fresh_dec_shared_step {rt p : BitVec 64} {H0 H : LkHeapMap} {ext : AllocMap}
    {rootsRest : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hFr : LkFreshRcOk H0 H (p :: rootsRest))
    (hShared : p ∈ rootsRest ∨ ∃ q, LkFreshHasChild H0 H q p)
    (hExtFr : LkExtFramed ext F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', H ⊆_heap H' → LkFreshRcOk H0 H' rootsRest →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, p, ()) m Q X := by
  rcases hFr with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, addrs, hnd, hdom, hrc⟩
  have hFr0 : LkFreshRcOk H0 H (p :: rootsRest) :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, addrs, hnd, hdom, hrc⟩
  rcases h9 p List.mem_cons_self with rfl | hsc | ⟨h0p, op, hHp⟩
  · have hnone := lkFresh_none_of_null_or_sc h1 h6 (Or.inl rfl)
    refine lkTwoZoneExt_dec_nonfree_step hExtFr hm (Or.inl rfl) fun m' hm' => ?_
    have hd : H.decSharedAt 0#64 = H := by unfold LkHeapMap.decSharedAt; rw [hnone]
    exact hQ 0#32 H m' (LkHeapLe.refl H) (lkFreshRcOk_drop_scalar (Or.inl rfl) hFr0) (hd ▸ hm')
  · have hnone := lkFresh_none_of_null_or_sc h1 h6 (Or.inr hsc)
    refine lkTwoZoneExt_dec_nonfree_step hExtFr hm (Or.inr (Or.inl hsc)) fun m' hm' => ?_
    have hd : H.decSharedAt p = H := by unfold LkHeapMap.decSharedAt; rw [hnone]
    exact hQ 0#32 H m' (LkHeapLe.refl H) (lkFreshRcOk_drop_scalar (Or.inr hsc) hFr0) (hd ▸ hm')
  · have hstP := lkDecRc1_st_props op.hdr
    have hnf : lkRcIsLastRef op.hdr.rc = false := by
      rcases hrc p op hHp h0p with hst | ⟨h1v, hltv, heq⟩
      · exact (hstP.1 hst).2
      · have hcntP : (p :: rootsRest).count p = rootsRest.count p + 1 := by
          simp [List.count_cons_self]
        have hgt1 : 1 < op.hdr.rc.toNat := by
          rcases hShared with hmemR | ⟨q, h0q, oq, hHq, hmemC⟩
          · have hpos : 0 < rootsRest.count p := List.count_pos_iff.mpr hmemR
            omega
          · have hqMem : q ∈ addrs := (hdom q).mp ⟨oq, hHq⟩
            have hqPos : 0 < lkFreshObjRefs H0 H p q := by
              unfold lkFreshObjRefs; simp [h0q, hHq]; exact hmemC
            have hsumPos : 0 < lkFreshMapRefs H0 H addrs p := by
              unfold lkFreshMapRefs
              have hne0 : (addrs.map (lkFreshObjRefs H0 H p)).sum ≠ 0 := fun hz => by
                have := list_sum_map_eq_zero hz q hqMem; omega
              omega
            omega
        exact Bool.eq_false_iff.mpr fun hl => by
          have := (hstP.2 h1v hltv).1.mp hl; omega
    have hle : H ⊆_heap H.decSharedAt p := by
      intro q o1 _ hq
      unfold LkHeapMap.decSharedAt; rw [hHp]
      by_cases hqp : q = p
      · subst hqp; rw [hHp] at hq; injection hq with hEq; subst hEq
        have htg : (lkDecRc1 op.hdr).tag = op.hdr.tag ∧ (lkDecRc1 op.hdr).csSz = op.hdr.csSz ∧
            (lkDecRc1 op.hdr).other = op.hdr.other := by
          rcases hrc q op hHp h0p with hst | ⟨h1v, hltv, _⟩
          · rw [(hstP.1 hst).1]; exact ⟨rfl, rfl, rfl⟩
          · have hd := (hstP.2 h1v hltv).2 hnf
            exact ⟨hd.2.2.2.1, hd.2.2.2.2.2, hd.2.2.2.2.1⟩
        exact ⟨{ op with hdr := lkDecRc1 op.hdr }, by simp [LkHeapMap.insert],
          rfl, htg.1, htg.2.2, htg.2.1⟩
      · exact ⟨o1, by simp [LkHeapMap.insert, hqp, hq], rfl, rfl, rfl, rfl⟩
    refine lkTwoZoneExt_dec_nonfree_step hExtFr hm (Or.inr (Or.inr ⟨op, hHp, hnf⟩))
      fun m' hm' => hQ 0#32 (H.decSharedAt p) m' hle ?_ hm'
    have hdecEq : H.decSharedAt p = H.insert p { op with hdr := lkDecRc1 op.hdr } := by
      unfold LkHeapMap.decSharedAt; rw [hHp]
    have hptr' : ∀ r, LkFreshPtr H0 H r → LkFreshPtr H0 (H.decSharedAt p) r := by
      intro r hr; rcases hr with rfl | hs | ⟨h0r, or0, hHr⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hs)
      · rw [hdecEq]; by_cases hrp : r = p
        · subst hrp
          exact Or.inr (Or.inr
            ⟨h0r, { op with hdr := lkDecRc1 op.hdr }, by simp [LkHeapMap.insert]⟩)
        · exact Or.inr (Or.inr ⟨h0r, or0, by simp [LkHeapMap.insert, hrp, hHr]⟩)
    have hPdec : LkFreshObjWf H0 (H.decSharedAt p) p { op with hdr := lkDecRc1 op.hdr } := by
      have hw := h6 p op hHp h0p
      have htg : (lkDecRc1 op.hdr).tag = op.hdr.tag ∧ (lkDecRc1 op.hdr).csSz = op.hdr.csSz := by
        rcases hrc p op hHp h0p with hst | ⟨h1v, hltv, _⟩
        · rw [(hstP.1 hst).1]; exact ⟨rfl, rfl⟩
        · have hd := (hstP.2 h1v hltv).2 hnf; exact ⟨hd.2.2.2.1, hd.2.2.2.2.2⟩
      exact ⟨hw.1, hw.2.1, by rw [htg.1]; exact hw.2.2.1, hw.2.2.2.1,
        fun objs sc hpy => by simpa [htg.2] using hw.2.2.2.2.1 objs sc hpy,
        fun ch hch => hptr' ch (hw.2.2.2.2.2 ch hch)⟩
    have hrefs : ∀ q, lkFreshMapRefs H0 (H.decSharedAt p) addrs q =
        lkFreshMapRefs H0 H addrs q := by
      intro q; unfold lkFreshMapRefs
      refine list_sum_map_congr fun x _ => ?_
      unfold lkFreshObjRefs; rw [hdecEq]
      by_cases hxp : x = p
      · subst hxp; simp [LkHeapMap.insert, hHp]
      · simp [LkHeapMap.insert, hxp]
    refine ⟨fun q o hq => ?_, h2, fun _ => Or.inr rfl, h4, h5, fun q o hq h0q => ?_,
      (fun _ _ h => by cases h), (fun _ hr => nomatch hr),
      fun r hr => hptr' r (h9 r (List.mem_cons_of_mem _ hr)),
      addrs, hnd, fun q => ?_, fun q o hq h0q => ?_⟩
    · have hqp : q ≠ p := fun h => by rw [h, h0p] at hq; cases hq
      have h0 := h1 q o hq
      exact ⟨h0.1, h0.2.1, by rw [hdecEq]; simp [LkHeapMap.insert, hqp, h0.2.2]⟩
    · rw [hdecEq] at hq; by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; exact hPdec
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
        have hw := h6 q o hq h0q
        exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
          fun ch hch => hptr' ch (hw.2.2.2.2.2 ch hch)⟩
    · rw [hdecEq]; by_cases hqp : q = p
      · subst hqp; simp [LkHeapMap.insert, (hdom q).mp ⟨op, hHp⟩]
      · simp [LkHeapMap.insert, hqp, hdom q]
    · rw [hdecEq] at hq; rw [hrefs q]
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        rcases hrc q op hHp h0q with hst | ⟨h1v, hltv, heq⟩
        · left; rw [(hstP.1 hst).1]; exact hst
        · have hd := (hstP.2 h1v hltv).2 hnf
          right; refine ⟨hd.2.1, hd.2.2.1, ?_⟩
          have hcntP : (q :: rootsRest).count q = rootsRest.count q + 1 := by
            simp [List.count_cons_self]
          rw [hcntP] at heq; change (lkDecRc1 op.hdr).rc.toNat = _; rw [hd.1]; omega
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
        rcases hrc q o hq h0q with hst | ⟨h1v, hltv, heq⟩
        · left; exact hst
        · right; refine ⟨h1v, hltv, ?_⟩
          have hrEq : (p :: rootsRest).count q = rootsRest.count q := by
            simp [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hqp)]
          rw [hrEq] at heq; exact heq

/-- Convenience wrapper for `lk_inc(p)` on a fresh root `p ∈ roots`. -/
theorem lkTwoZoneExt_fresh_inc_step {rt p : BitVec 64} {H0 H : LkHeapMap} {ext : AllocMap}
    {roots : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hp : p ∈ roots) (hFr : LkFreshRcOk H0 H roots)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ m', LkFreshRcOk H0 (H.incAtN p 1) (p :: roots) →
      (LkTwoZoneExtInv rt (H.incAtN p 1) LkPersistMap.empty ext ⋆ F) m' → Q () m') :
    lkIncSpec (p, ()) m Q X := by
  have hobj : LkLiveObjAt H p := by
    rcases hFr.2.2.2.2.2.2.2.2.1 p hp with rfl | hsc | ⟨_, o, ho⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr ⟨o, ho⟩)
  exact lkTwoZoneExt_inc_step hm hobj fun m' hm' => hQ m' (lkFreshRcOk_inc hp hFr) hm'

/-! ## 2. Read-Only View Bridges & Fresh Stealing Ctor Steps (`[P0-1]`, `[P0-6]`) -/

theorem lkNatLimbs_limbsVal :
    ∀ {ls : List (BitVec 64)}, 0 < ls.length → ls[ls.length - 1]! ≠ 0#64 →
      lkNatLimbs (limbsVal ls) = ls
  | [], hpos, _ => absurd hpos (Nat.not_lt_zero _)
  | [w], _, htop => by
    simp only [List.length_singleton, Nat.sub_self, List.getElem!_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some] at htop
    have hwpos : 0 < w.toNat := Nat.pos_of_ne_zero fun h => htop (BitVec.eq_of_toNat_eq h)
    have hlt : w.toNat < 2 ^ 64 := w.isLt
    have hval : limbsVal [w] = w.toNat := by simp [limbsVal]
    rw [hval, lkNatLimbs, dite_eq_right (by omega), Nat.div_eq_of_lt hlt, lkNatLimbs,
      dite_eq_left rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | w :: x :: xs, _, htop => by
    have hlen : (x :: xs).length > 0 := Nat.zero_lt_succ _
    have htop' : (x :: xs)[(x :: xs).length - 1]! ≠ 0#64 := by
      simpa [List.length_cons] using htop
    have ih := lkNatLimbs_limbsVal (ls := x :: xs) hlen htop'
    have hposX : 0 < limbsVal (x :: xs) := Classical.byContradiction fun h0 => by
      have hz : limbsVal (x :: xs) = 0 := by omega
      rw [hz, lkNatLimbs] at ih; simp at ih
    have hval : limbsVal (w :: x :: xs) = w.toNat + 2 ^ 64 * limbsVal (x :: xs) := by
      simp [limbsVal]
    have hwlt : w.toNat < 2 ^ 64 := w.isLt
    rw [hval, lkNatLimbs, dite_eq_right (by omega)]
    have hdiv : (w.toNat + 2 ^ 64 * limbsVal (x :: xs)) / 2 ^ 64 = limbsVal (x :: xs) := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hwlt, Nat.zero_add]
    have hmod : BitVec.ofNat 64 (w.toNat + 2 ^ 64 * limbsVal (x :: xs)) = w := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwlt]
    rw [hdiv, hmod, ih]

theorem lkNatHash_small {n : Nat} (hle : n ≤ lkMaxSmallNat) :
    lkNatHash n = BitVec.ofNat 64 n := by
  unfold lkNatHash
  by_cases hn0 : n = 0
  · subst hn0; rw [lkNatLimbs]; rfl
  · have hlt : n < 2 ^ 64 := by unfold lkMaxSmallNat at hle; omega
    have hne : BitVec.ofNat 64 n ≠ 0#64 := fun h => by
      have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht; exact hn0 ht
    rw [lkNatLimbs, dite_eq_right hn0, Nat.div_eq_of_lt hlt, lkNatLimbs, dite_eq_left rfl]
    unfold lkHashLimbs lkTrimZeroLimbs
    dsimp only [lkTrimZeroLimbs]
    rw [ite_eq_right hne]; rfl

theorem lkTwoZoneExt_liveNat_to_hashAt {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hmpz : LkHeapMpzBounded H) (hn : LiveNatIn H p n) :
    lkNatHashAt p (lkNatHash n) m := by
  rcases hn with hden | hpers
  · rcases hden with ⟨hle, rfl⟩ |
      ⟨_, o, mpA, mpS, mpD, ls, lc, hHo, _, hpay, hmd, hsz, hpos, htop, hval⟩
    · unfold lkNatHashAt; rw [ite_eq_left (isTaggedScalar_lkBox _)]
      have hsm : (BitVec.ofNat 64 n).toNat ≤ lkMaxSmallNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]; exact hle
      rw [lkBox_unbox_small _ hsm, lkNatHash_small hle]
    · have hwf := lkTwoZoneExt_heapWf hm p o hHo
      unfold lkNatHashAt; rw [ite_eq_right (by simp [hwf.2])]
      obtain ⟨addrs, Fr0, hnd, hdom, _, hObjsM⟩ := lkTwoZoneExt_objs_mem hm
      have hmem := (hdom p).mp ⟨o, hHo⟩
      rw [lkHeapObjsMem_split_mem H hnd hmem hHo] at hObjsM
      unfold LkHeapObj.atPtr at hObjsM; rw [hpay] at hObjsM
      unfold LkObjPayload.atPtr at hObjsM; simp only [hmd, ↓reduceIte] at hObjsM
      have hltMax := hmpz p o mpA mpS mpD ls lc hHo hpay
      have hlt31 : ls.length < 2 ^ 31 := by unfold lkMaxMpzLimbs at hltMax; omega
      have hsle : mpS.sle 0#32 = false := by
        unfold BitVec.sle
        rw [BitVec.toInt_eq_toNat_cond (n := 32) mpS, show (0#32 : BitVec 32).toInt = 0 by decide]
        simp only [show 2 * mpS.toNat < 2 ^ 32 by omega, ↓reduceIte]
        exact decide_eq_false (by omega)
      refine ⟨mpS, mpD, ls,
        LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell (t := i32) (p + 8#64) mpA ⋆
        region (p + 24#64) (o.cap - 24) ⋆
        region (mpD + BitVec.ofNat 64 (ls.length * 8)) (lc - ls.length * 8) ⋆
        lkHeapObjsMem H (addrs.erase p) ⋆ Fr0, ?_⟩
      rw [ite_eq_right (by simp [hsle])]
      refine ⟨hsz, hlt31, by fperm hObjsM, ?_⟩
      rw [← hval, lkNatHash, lkNatLimbs_limbsVal hpos htop]
  · rcases hpers with ⟨_, _, _, _, hnone, _⟩; cases hnone

theorem lkTwoZoneExt_liveLit_to_hashAt {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {l : LkLiteral} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hmpz : LkHeapMpzBounded H) (hl : LiveLitIn H p l) :
    lkLitHashAt p l.hash m := by
  obtain ⟨addrs, _, hnd, hdom, _, hObjsM⟩ := lkTwoZoneExt_objs_mem hm
  cases l with
  | natVal n =>
    rcases hl with ⟨np, hc, hn⟩
    rcases hc with ⟨_, hns, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · have hmem := (hdom p).mp ⟨o, ho⟩
      rw [lkHeapObjsMem_split_mem H hnd hmem ho] at hObjsM
      unfold LkHeapObj.atPtr at hObjsM; rw [hpay] at hObjsM
      unfold LkObjPayload.atPtr at hObjsM; simp only [array64, sep_emp] at hObjsM
      have htag0 : o.hdr.tag = 0#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
      refine ⟨hns, o.hdr, np, _, by fperm hObjsM, ?_⟩
      rw [ite_eq_left htag0]
      exact lkTwoZoneExt_liveNat_to_hashAt hm hmpz hn
    · cases hp
  | strVal bs =>
    rcases hl with ⟨sp, hc, hs⟩
    rcases hc with ⟨_, hns, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · have hmem := (hdom p).mp ⟨o, ho⟩
      rw [lkHeapObjsMem_split_mem H hnd hmem ho] at hObjsM
      unfold LkHeapObj.atPtr at hObjsM; rw [hpay] at hObjsM
      unfold LkObjPayload.atPtr at hObjsM; simp only [array64, sep_emp] at hObjsM
      have htag1 : o.hdr.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
      refine ⟨hns, o.hdr, sp, _, by fperm hObjsM, ?_⟩
      rw [ite_eq_right (by rw [htag1]; decide)]
      obtain ⟨_, _, _, hdom2, hwfO2, hObjsM2⟩ := lkTwoZoneExt_objs_mem hm
      exact ⟨bs, lkHeapObjsMem_to_stringMemAt hdom2 hwfO2 hObjsM2 hs, rfl⟩
    · cases hp

private theorem bytes_sc64_eq (a v : BitVec 64) : bytes a (scalarToBytes i64 v) = cell64 a v := rfl

theorem lkTwoZoneExt_liveName_to_hashAt {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {nm : LkName} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (hnm : LiveNameIn H p nm) :
    lkNameHashAt p nm.hash m := by
  obtain ⟨addrs, _, hnd, hdom, _, hObjsM⟩ := lkTwoZoneExt_objs_mem hm
  cases nm with
  | anonymous => rw [hnm]; unfold lkNameHashAt; simp [isTaggedScalar]; rfl
  | str pre bs =>
    rcases hnm with ⟨pp, sp, hc, _, _⟩
    rcases hc with ⟨_, hns, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · unfold lkNameHashAt; rw [ite_eq_right (by simp [hns])]
      have hmem := (hdom p).mp ⟨o, ho⟩
      rw [lkHeapObjsMem_split_mem H hnd hmem ho] at hObjsM
      unfold LkHeapObj.atPtr at hObjsM; rw [hpay] at hObjsM
      unfold LkObjPayload.atPtr at hObjsM
      simp only [List.length_cons, List.length_nil] at hObjsM
      rw [show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 by decide, bytes_sc64_eq] at hObjsM
      exact ⟨_, by fperm hObjsM⟩
    · cases hp
  | num pre k =>
    rcases hnm with ⟨pp, np, hc, _, _⟩
    rcases hc with ⟨_, hns, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · unfold lkNameHashAt; rw [ite_eq_right (by simp [hns])]
      have hmem := (hdom p).mp ⟨o, ho⟩
      rw [lkHeapObjsMem_split_mem H hnd hmem ho] at hObjsM
      unfold LkHeapObj.atPtr at hObjsM; rw [hpay] at hObjsM
      unfold LkObjPayload.atPtr at hObjsM
      simp only [List.length_cons, List.length_nil] at hObjsM
      rw [show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 by decide, bytes_sc64_eq] at hObjsM
      exact ⟨_, by fperm hObjsM⟩
    · cases hp

theorem lkTwoZoneExt_liveLevelList_to_memAt {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o) :
    ∀ {us : List LkLevel} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us p →
      lkLevelListMemAt p (us.map LkLevel.data) m := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hcs
  obtain ⟨addrs, _, hnd, hdom, _, hObjsM⟩ := lkTwoZoneExt_objs_mem hm
  intro us; induction us with
  | nil => intro p hp; rw [hp]; change isTaggedScalar 1#64 = true; decide
  | cons u us ih =>
    intro p ⟨up, tp, hc, hu, htl⟩
    rcases hc with ⟨_, hns, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · have hmem := (hdom p).mp ⟨o, ho⟩
      have hObjs := hObjsM
      rw [lkHeapObjsMem_split_mem H hnd hmem ho] at hObjs
      unfold LkHeapObj.atPtr at hObjs; rw [hpay] at hObjs
      unfold LkObjPayload.atPtr at hObjs
      simp only [array64, sep_emp, BitVec.add_assoc,
        show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hObjs
      exact ⟨hns, up, tp, _, by fperm hObjs, lkLiveHeapInv_extract_level_data hinv hu, ih htl⟩
    · cases hp

private theorem lkLevelListHashAcc_eq : ∀ (acc : BitVec 64) (us : List LkLevel),
    lkLevelListHashAcc acc (us.map LkLevel.data) =
      us.foldl (fun h u => lkMixHash h (lkLvlDataHash u.data)) acc
  | _, [] => rfl
  | acc, u :: us => lkLevelListHashAcc_eq (lkMixHash acc (lkLvlDataHash u.data)) us

private theorem bv32_flags_step (fl : BitVec 32) (b1 b2 b3 b4 : Bool) :
    (let fl1 := if b1 = true then fl ||| 4#32 else fl
     let fl2 := if b2 = true then fl1 ||| 8#32 else fl1
     fl2 ||| (if b3 = true then 4#32 else 0#32) ||| (if b4 = true then 8#32 else 0#32)) =
    fl ||| (if (b1 || b3) = true then 4#32 else 0#32) |||
      (if (b2 || b4) = true then 8#32 else 0#32) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true, BitVec.or_zero] <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i _ <;>
    simp only [BitVec.getLsbD_or] <;>
    cases fl.getLsbD i <;> cases (4#32 : BitVec 32).getLsbD i <;>
      cases (8#32 : BitVec 32).getLsbD i <;> rfl

private theorem lkLevelListFlagsAcc_eq : ∀ (fl : BitVec 32) (us : List LkLevel),
    lkLevelListFlagsAcc fl (us.map LkLevel.data) =
      fl |||
        (if us.any (fun u => lkLvlDataHasMVar u.data) then 4#32 else 0#32) |||
        (if us.any (fun u => lkLvlDataHasParam u.data) then 8#32 else 0#32)
  | fl, [] => by simp [lkLevelListFlagsAcc]
  | fl, u :: us => by
    simp only [List.map_cons, lkLevelListFlagsAcc, List.any_cons]
    rw [lkLevelListFlagsAcc_eq]
    exact bv32_flags_step fl (lkLvlDataHasMVar u.data) (lkLvlDataHasParam u.data)
      (us.any (fun x => lkLvlDataHasMVar x.data)) (us.any (fun x => lkLvlDataHasParam x.data))

theorem lkExprConstData_eq_data (nm : LkName) (us : List LkLevel) :
    lkExprConstData nm.hash (us.map LkLevel.data) = (LkExpr.const nm us).data := by
  unfold lkExprConstData LkExpr.data lkExprMkData lkListLevelHash
  rw [lkLevelListHashAcc_eq, lkLevelListFlagsAcc_eq]
  congr 1

theorem lkExprLitData_eq_data (l : LkLiteral) :
    lkExprLitData l.hash = (LkExpr.lit l).data := rfl

theorem lkExprMkAppData_eq_app_data (f a : LkExpr) :
    lkExprMkAppData f.data a.data = (LkExpr.app f a).data := rfl

private theorem allocCap_le_2p64_of_le41 {n : Nat} (hn : n ≤ 41) : allocCap n ≤ 2 ^ 64 := by
  have hall : ∀ k : Fin 42, allocCap k.1 ≤ 2 ^ 64 := by decide
  exact hall ⟨n, by omega⟩

private theorem ctor1_0_atPtr (p a : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a] []) =
      (cell64 (p + 8#64) a ⋆ region (p + 16#64) (cap - 16)) := by
  dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_nil, bytes_nil, sep_emp, sep_emp]; rfl

private theorem ctor2_0_atPtr (p a b : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a, b] []) =
      ((cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) b) ⋆ region (p + 24#64) (cap - 24)) := by
  dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_cons, array64_nil, bytes_nil, sep_emp, sep_emp, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8 = 16#64 by decide]; rfl

private theorem ctor1_8_atPtr (p a d : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a] (scalarToBytes i64 d)) =
      (cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) d ⋆ region (p + 24#64) (cap - 24)) := by
  dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_nil, sep_emp]
  simp only [List.length_cons, List.length_nil, scalarToBytes_length]
  change (cell64 (p + 8#64) a ⋆ bytes (p + 16#64) (scalarToBytes i64 d) ⋆
    region (p + 24#64) (cap - 24)) = _
  rfl

private theorem ctor2_8_atPtr (p a b d : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a, b] (scalarToBytes i64 d)) =
      ((cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) b) ⋆
        cell64 (p + 24#64) d ⋆ region (p + 32#64) (cap - 32)) := by
  dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8 = 16#64 by decide]
  simp only [List.length_cons, List.length_nil, scalarToBytes_length]
  change ((cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) b) ⋆ bytes (p + 24#64) (scalarToBytes i64 d) ⋆
    region (p + 32#64) (cap - 32)) = _
  rfl

private theorem lkObjCsSzWf_ctor_cap {tag nObjs scSz cap : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (ho : objs.length = nObjs) (hs : sc.length = scSz)
    (hlt : lkCtorAlignedSize nObjs scSz < 65536) (hcap : lkCtorAlignedSize nObjs scSz ≤ cap) :
    LkObjCsSzWf { hdr := lkMkCtorHdr tag nObjs scSz, cap := cap, pay := .ctor objs sc } := by
  have h := lkObjCsSzWf_mkCtor (tag := tag) (objs := objs) (sc := sc) (cap := cap)
    (by rw [ho, hs]; exact hlt) (by rw [ho, hs]; exact hcap)
  rw [ho, hs] at h; exact h

/-- Fresh `lk_mk_ascii_str_u64` step over `LkTwoZoneExtInv` + `LkFreshRcOk`. -/
theorem lkFresh_mkAsciiStrU64_step {rt len w : BitVec 64} {H0 H : LkHeapMap} {ext : AllocMap}
    {roots : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hlen : len.toNat ≤ 8) (hFr : LkFreshRcOk H0 H roots)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ s H' m',
      ((s = 0#64 ∧ H' = H ∧ LkFreshRcOk H0 H roots ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m') ∨
       (s ≠ 0#64 ∧ H ⊆_heap H' ∧ LkFreshRcOk H0 H' (s :: roots) ∧
        LiveStrIn H' s (lkAsciiPackedBytes len.toNat w) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (s, ()) m') :
    lkMkAsciiStrU64Spec (rt, len, w, ()) m Q X := by
  obtain ⟨regs, live, rm, R, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨hlen, regs, live, rm, R, hmU, fun m1 _ hm1 =>
    hQ 0#64 H m1 (Or.inl ⟨rfl, rfl, hFr, hKeep regs m1 (sameRegionsGeom_refl regs) hm1⟩),
    fun p m1 ⟨regs1, cap1, hgeom, hp0, hpAl, hpNs, htotLe, hcapAc, hnone, hm1⟩ => ?_⟩
  let bs := lkAsciiPackedBytes len.toNat w
  have hbsLen : bs.length = len.toNat := by simp [bs, lkAsciiPackedBytes]
  have hszNat : (len + 1#64).toNat = bs.length + 1 := by
    rw [hbsLen, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have htotEq : 32 + (len + 1#64).toNat = 32 + (bs.length + 1) := by rw [hszNat]
  let eo : LkHeapObj :=
    { hdr := lkStrHdr, cap := cap1
      pay := .string (bs.length + 1) (bs.length + 1) bs.length (bs ++ [0]) }
  have hcapLe : cap1 ≤ 2 ^ 64 := by
    rw [hcapAc]; exact allocCap_le_2p64_of_le41 (by omega)
  have hwfP : eo.pay.Wf eo.hdr cap1 := by
    dsimp only [eo, LkObjPayload.Wf, lkStrHdr, lkTagString]
    exact ⟨rfl, Nat.succ_pos _, Nat.le_refl _, by simp, by rw [← htotEq]; exact htotLe, hcapLe⟩
  have hm1' : (MultiHeapInv rt regs1 (live.insert p cap1) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap1 ⋆ R) m1 := by
    dsimp only [eo, LkObjPayload.atPtr]
    have hszBv : BitVec.ofNat 64 (bs.length + 1) = len + 1#64 :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hszNat])
    have hlenBv : BitVec.ofNat 64 bs.length = len :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hbsLen, Nat.mod_eq_of_lt (by omega)])
    have hdataLen : (bs ++ [0]).length = bs.length + 1 := by simp
    have hrem : 32 + (len + 1#64).toNat = 32 + (bs ++ [0]).length := by rw [hdataLen, hszNat]
    rw [hszBv, hlenBv, ← hrem]; fperm hm1
  obtain ⟨hHnone, hmIns⟩ := hIns p cap1 regs1 m1 eo.hdr eo.pay hgeom hp0 hpAl hpNs
    (by dsimp only [eo, lkStrHdr]; decide) hnone hwfP rfl hm1'
  have hFr' : LkFreshRcOk H0 (H.insert p eo) (p :: roots) :=
    lkFreshRcOk_alloc (eo := eo) (by simpa [eo, LkObjPayload.children] using hFr)
      hHnone hp0 hpNs rfl (by dsimp only [eo, lkStrHdr]; decide)
      (fun _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hStr : LiveStrIn (H.insert p eo) p bs :=
    ⟨hp0, hpNs, by omega, Or.inl ⟨eo, bs.length + 1, bs.length + 1, bs.length,
      by simp [LkHeapMap.insert], by dsimp only [eo, lkStrHdr]; rfl, rfl, rfl⟩⟩
  exact hQ p (H.insert p eo) m1
    (Or.inr ⟨hp0, lkHeapLe_of_alloc hHnone, hFr', hStr, hmIns⟩)

/-- Fresh `lk_list_cons` step over `LkTwoZoneExtInv` + `LkFreshRcOk`. -/
theorem lkFresh_listCons_step {α : Type} {P : LkHeapMap → α → BitVec 64 → Prop}
    (hPmono : ∀ {H1 H2 x p}, H1 ⊆_heap H2 → P H1 x p → P H2 x p)
    {rt hd tl : BitVec 64} {x : α} {xs : List α} {H0 H : LkHeapMap} {ext : AllocMap}
    {roots : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hExtFr : LkExtFramed ext F) (hFr : LkFreshRcOk H0 H (hd :: tl :: roots))
    (hHd : P H x hd) (hTl : LkListRealizes H LkPersistMap.empty (P H) xs tl)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m',
      ((p = 0#64 ∧ LkFreshRcOk H0 H' roots ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (p ≠ 0#64 ∧ H ⊆_heap H' ∧ LkFreshRcOk H0 H' (p :: roots) ∧
        LkListRealizes H' LkPersistMap.empty (P H') (x :: xs) p ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (p, ()) m') :
    lkListConsExtSpec (rt, hd, tl, ()) m Q X := by
  obtain ⟨regs, live, rm, R, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R, hmU, fun m1 _ hm1 => ?_,
    fun p m1 ⟨regs1, cap1, hgeom, hp0, hpAl, hpNs, h24le, hcapAc, hnone, hm1⟩ => ?_⟩
  · have hm1' := hKeep regs m1 (sameRegionsGeom_refl regs) hm1
    exact lkTwoZoneExt_fresh_dec_step hFr hExtFr hm1' fun _ H1 m2 hFr1 hm2 =>
      lkTwoZoneExt_fresh_dec_step hFr1 hExtFr hm2 fun _ H2 m3 hFr2 hm3 =>
        hQ 0#64 H2 m3 (Or.inl ⟨rfl, hFr2, hm3⟩)
  · let eo : LkHeapObj := { hdr := lkMkCtorHdr 1 2 0, cap := cap1, pay := .ctor [hd, tl] [] }
    have hcapLe : cap1 ≤ 2 ^ 64 := by rw [hcapAc]; exact allocCap_le_2p64_of_le41 (by decide)
    have hwfP : eo.pay.Wf eo.hdr cap1 := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
      exact ⟨by decide, by simp, by simp, h24le, hcapLe⟩
    have hm1' : (MultiHeapInv rt regs1 (live.insert p cap1) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap1 ⋆ R) m1 := by
      dsimp only [eo]; rw [ctor2_0_atPtr]; fperm hm1
    obtain ⟨hHnone, hmIns⟩ := hIns p cap1 regs1 m1 eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (by dsimp only [eo, lkMkCtorHdr]; decide) hnone hwfP rfl hm1'
    have hle := lkHeapLe_of_alloc (obj := eo) hHnone
    have hFr' : LkFreshRcOk H0 (H.insert p eo) (p :: roots) :=
      lkFreshRcOk_alloc (eo := eo) hFr hHnone hp0 hpNs rfl (by dsimp only [eo, lkMkCtorHdr]; decide)
        (fun _ _ _ _ _ h => by cases h)
        (lkObjCsSzWf_ctor_cap rfl rfl (by decide) h24le)
    have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p 1 [hd, tl] [] :=
      ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], by dsimp only [eo, lkMkCtorHdr]; decide,
        by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
    have hTl' : LkListRealizes (H.insert p eo) LkPersistMap.empty (P (H.insert p eo)) xs tl :=
      lkListRealizes_mono hle.to_lkHeapMono (fun _ _ h => hPmono hle h) hTl
    exact hQ p (H.insert p eo) m1
      (Or.inr ⟨hp0, hle, hFr', ⟨hd, tl, hCtor, hPmono hle hHd, hTl'⟩, hmIns⟩)

/-- Fresh `lk_lit_mk_nat` step over `LkTwoZoneExtInv` + `LkFreshRcOk`. -/
theorem lkFresh_litMkNat_step {rt nP : BitVec 64} {n : Nat} {H0 H : LkHeapMap} {ext : AllocMap}
    {roots : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hExtFr : LkExtFramed ext F) (hFr : LkFreshRcOk H0 H (nP :: roots)) (hN : LiveNatIn H nP n)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m',
      ((p = 0#64 ∧ LkFreshRcOk H0 H' roots ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (p ≠ 0#64 ∧ H ⊆_heap H' ∧ LkFreshRcOk H0 H' (p :: roots) ∧
        LiveLitIn H' p (.natVal n) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (p, ()) m') :
    lkLitMkExtSpec 0 (rt, nP, ()) m Q X := by
  obtain ⟨regs, live, rm, R, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R, hmU, fun m1 _ hm1 => ?_,
    fun p m1 ⟨regs1, cap1, hgeom, hp0, hpAl, hpNs, h16le, hcapAc, hnone, hm1⟩ => ?_⟩
  · exact lkTwoZoneExt_fresh_dec_step hFr hExtFr (hKeep regs m1 (sameRegionsGeom_refl regs) hm1)
      fun _ H1 m2 hFr1 hm2 => hQ 0#64 H1 m2 (Or.inl ⟨rfl, hFr1, hm2⟩)
  · let eo : LkHeapObj := { hdr := lkMkCtorHdr 0 1 0, cap := cap1, pay := .ctor [nP] [] }
    have hcapLe : cap1 ≤ 2 ^ 64 := by rw [hcapAc]; exact allocCap_le_2p64_of_le41 (by decide)
    have hwfP : eo.pay.Wf eo.hdr cap1 := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
      exact ⟨by decide, by simp, by simp, h16le, hcapLe⟩
    have hm1' : (MultiHeapInv rt regs1 (live.insert p cap1) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap1 ⋆ R) m1 := by
      dsimp only [eo]; rw [ctor1_0_atPtr]; fperm hm1
    obtain ⟨hHnone, hmIns⟩ := hIns p cap1 regs1 m1 eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (by dsimp only [eo, lkMkCtorHdr]; decide) hnone hwfP rfl hm1'
    have hle := lkHeapLe_of_alloc (obj := eo) hHnone
    have hFr' : LkFreshRcOk H0 (H.insert p eo) (p :: roots) :=
      lkFreshRcOk_alloc (eo := eo) hFr hHnone hp0 hpNs rfl (by dsimp only [eo, lkMkCtorHdr]; decide)
        (fun _ _ _ _ _ h => by cases h)
        (lkObjCsSzWf_ctor_cap rfl rfl (by decide) h16le)
    have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p 0 [nP] [] :=
      ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], by dsimp only [eo, lkMkCtorHdr]; decide,
        by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
    exact hQ p (H.insert p eo) m1
      (Or.inr ⟨hp0, hle, hFr', ⟨nP, hCtor, liveNatIn_mono hle hN⟩, hmIns⟩)

/-- Fresh `lk_expr_mk_lit` step over `LkTwoZoneExtInv` + `LkFreshRcOk`. -/
theorem lkFresh_exprMkLit_step {rt litP : BitVec 64} {l : LkLiteral} {H0 H : LkHeapMap}
    {ext : AllocMap} {roots : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hExtFr : LkExtFramed ext F) (hmpz : LkHeapMpzBounded H)
    (hFr : LkFreshRcOk H0 H (litP :: roots)) (hL : LiveLitIn H litP l)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m',
      ((p = 0#64 ∧ LkFreshRcOk H0 H' roots ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (p ≠ 0#64 ∧ H ⊆_heap H' ∧ LkFreshRcOk H0 H' (p :: roots) ∧
        LiveExprIn H' p (.lit l) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (p, ()) m') :
    lkExprMkLitExtSpec (rt, litP, ()) m Q X := by
  have hLAt := lkTwoZoneExt_liveLit_to_hashAt hm hmpz hL
  obtain ⟨regs, live, rm, R, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨l.hash, regs, live, rm, R, hLAt, hmU, fun m1 _ hm1 => ?_,
    fun p m1 ⟨regs1, cap1, hgeom, hp0, hpAl, hpNs, h24le, hcapAc, hnone, hm1⟩ => ?_⟩
  · exact lkTwoZoneExt_fresh_dec_step hFr hExtFr (hKeep regs m1 (sameRegionsGeom_refl regs) hm1)
      fun _ H1 m2 hFr1 hm2 => hQ 0#64 H1 m2 (Or.inl ⟨rfl, hFr1, hm2⟩)
  · let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 9 1 8, cap := cap1
        pay := .ctor [litP] (scalarToBytes i64 (LkExpr.lit l).data) }
    have hcapLe : cap1 ≤ 2 ^ 64 := by rw [hcapAc]; exact allocCap_le_2p64_of_le41 (by decide)
    have hwfP : eo.pay.Wf eo.hdr cap1 := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
      exact ⟨by decide, by simp, by simp,
        by simp only [List.length_cons, List.length_nil, scalarToBytes_length]; omega, hcapLe⟩
    have hm1' : (MultiHeapInv rt regs1 (live.insert p cap1) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap1 ⋆ R) m1 := by
      dsimp only [eo]; rw [ctor1_8_atPtr, ← lkExprLitData_eq_data l]; fperm hm1
    obtain ⟨hHnone, hmIns⟩ := hIns p cap1 regs1 m1 eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (by dsimp only [eo, lkMkCtorHdr]; decide) hnone hwfP rfl hm1'
    have hle := lkHeapLe_of_alloc (obj := eo) hHnone
    have hFr' : LkFreshRcOk H0 (H.insert p eo) (p :: roots) :=
      lkFreshRcOk_alloc (eo := eo) hFr hHnone hp0 hpNs rfl (by dsimp only [eo, lkMkCtorHdr]; decide)
        (fun _ _ _ _ _ h => by cases h)
        (lkObjCsSzWf_ctor_cap rfl (by rw [scalarToBytes_length]; rfl) (by decide) h24le)
    have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p 9 [litP]
        (scalarToBytes i64 (LkExpr.lit l).data) :=
      ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], by dsimp only [eo, lkMkCtorHdr]; decide,
        by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
    exact hQ p (H.insert p eo) m1
      (Or.inr ⟨hp0, hle, hFr', ⟨litP, hCtor, liveLitIn_mono hle hL⟩, hmIns⟩)

/-- Fresh `lk_name_mk_str` step over `LkTwoZoneExtInv` + `LkFreshRcOk`. -/
theorem lkFresh_nameMkStr_step {rt preP sP : BitVec 64} {pre : LkName} {bs : List UInt8}
    {H0 H : LkHeapMap} {ext : AllocMap} {roots : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hExtFr : LkExtFramed ext F) (hFr : LkFreshRcOk H0 H (preP :: sP :: roots))
    (hPre : LiveNameIn H preP pre) (hS : LiveStrIn H sP bs)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m',
      ((p = 0#64 ∧ LkFreshRcOk H0 H' roots ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (p ≠ 0#64 ∧ H ⊆_heap H' ∧ LkFreshRcOk H0 H' (p :: roots) ∧
        LiveNameIn H' p (.str pre bs) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (p, ()) m') :
    lkNameMkStrExtSpec (rt, preP, sP, ()) m Q X := by
  have hNAt := lkTwoZoneExt_liveName_to_hashAt hm hPre
  obtain ⟨_, _, _, hdomS, hwfOS, hObjsS⟩ := lkTwoZoneExt_objs_mem hm
  have hSAt := lkHeapObjsMem_to_stringMemAt hdomS hwfOS hObjsS hS
  obtain ⟨regs, live, rm, R, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨pre.hash, bs, regs, live, rm, R, hNAt, hSAt, hmU, fun m1 _ hm1 => ?_,
    fun p m1 ⟨regs1, cap1, hgeom, hp0, hpAl, hpNs, h32le, hcapAc, hnone, hm1⟩ => ?_⟩
  · exact lkTwoZoneExt_fresh_dec_step hFr hExtFr (hKeep regs m1 (sameRegionsGeom_refl regs) hm1)
      fun _ H1 m2 hFr1 hm2 =>
        lkTwoZoneExt_fresh_dec_step hFr1 hExtFr hm2 fun _ H2 m3 hFr2 hm3 =>
          hQ 0#64 H2 m3 (Or.inl ⟨rfl, hFr2, hm3⟩)
  · let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 1 2 8, cap := cap1
        pay := .ctor [preP, sP] (scalarToBytes i64 (LkName.str pre bs).hash) }
    have hcapLe : cap1 ≤ 2 ^ 64 := by rw [hcapAc]; exact allocCap_le_2p64_of_le41 (by decide)
    have hwfP : eo.pay.Wf eo.hdr cap1 := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
      exact ⟨by decide, by simp, by simp,
        by simp only [List.length_cons, List.length_nil, scalarToBytes_length]; omega, hcapLe⟩
    have hm1' : (MultiHeapInv rt regs1 (live.insert p cap1) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap1 ⋆ R) m1 := by
      dsimp only [eo]; rw [ctor2_8_atPtr]; dsimp only [LkName.hash]; fperm hm1
    obtain ⟨hHnone, hmIns⟩ := hIns p cap1 regs1 m1 eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (by dsimp only [eo, lkMkCtorHdr]; decide) hnone hwfP rfl hm1'
    have hle := lkHeapLe_of_alloc (obj := eo) hHnone
    have hFr' : LkFreshRcOk H0 (H.insert p eo) (p :: roots) :=
      lkFreshRcOk_alloc (eo := eo) hFr hHnone hp0 hpNs rfl (by dsimp only [eo, lkMkCtorHdr]; decide)
        (fun _ _ _ _ _ h => by cases h)
        (lkObjCsSzWf_ctor_cap rfl (by rw [scalarToBytes_length]; rfl) (by decide) h32le)
    have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p 1 [preP, sP]
        (scalarToBytes i64 (LkName.str pre bs).hash) :=
      ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], by dsimp only [eo, lkMkCtorHdr]; decide,
        by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
    exact hQ p (H.insert p eo) m1
      (Or.inr ⟨hp0, hle, hFr',
        ⟨preP, sP, hCtor, liveNameIn_mono hle hPre, liveStrIn_mono hle hS⟩, hmIns⟩)

/-- Fresh `lk_expr_mk_const` step over `LkTwoZoneExtInv` + `LkFreshRcOk`. -/
theorem lkFresh_exprMkConst_step {rt nmP usP : BitVec 64} {nm : LkName} {us : List LkLevel}
    {H0 H : LkHeapMap} {ext : AllocMap} {roots : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hExtFr : LkExtFramed ext F) (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hFr : LkFreshRcOk H0 H (nmP :: usP :: roots))
    (hNm : LiveNameIn H nmP nm)
    (hUs : LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us usP)
    (hDb : ∀ u ∈ us, u.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m',
      ((p = 0#64 ∧ LkFreshRcOk H0 H' roots ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (p ≠ 0#64 ∧ H ⊆_heap H' ∧ LkFreshRcOk H0 H' (p :: roots) ∧
        LiveExprIn H' p (.const nm us) ∧ LkFreshHasChild H0 H' p usP ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (p, ()) m') :
    lkExprMkConstExtSpec (rt, nmP, usP, ()) m Q X := by
  have hNAt := lkTwoZoneExt_liveName_to_hashAt hm hNm
  have hUAt := lkTwoZoneExt_liveLevelList_to_memAt hm hcs hUs
  obtain ⟨regs, live, rm, R, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨nm.hash, us.map LkLevel.data, regs, live, rm, R, hNAt, hUAt, hmU, fun m1 _ hm1 => ?_,
    fun p m1 ⟨regs1, cap1, hgeom, hp0, hpAl, hpNs, h32le, hcapAc, hnone, hm1⟩ => ?_⟩
  · exact lkTwoZoneExt_fresh_dec_step hFr hExtFr (hKeep regs m1 (sameRegionsGeom_refl regs) hm1)
      fun _ H1 m2 hFr1 hm2 =>
        lkTwoZoneExt_fresh_dec_step hFr1 hExtFr hm2 fun _ H2 m3 hFr2 hm3 =>
          hQ 0#64 H2 m3 (Or.inl ⟨rfl, hFr2, hm3⟩)
  · let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 4 2 8, cap := cap1
        pay := .ctor [nmP, usP] (scalarToBytes i64 (LkExpr.const nm us).data) }
    have hcapLe : cap1 ≤ 2 ^ 64 := by rw [hcapAc]; exact allocCap_le_2p64_of_le41 (by decide)
    have hwfP : eo.pay.Wf eo.hdr cap1 := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
      exact ⟨by decide, by simp, by simp,
        by simp only [List.length_cons, List.length_nil, scalarToBytes_length]; omega, hcapLe⟩
    have hm1' : (MultiHeapInv rt regs1 (live.insert p cap1) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap1 ⋆ R) m1 := by
      dsimp only [eo]; rw [ctor2_8_atPtr, ← lkExprConstData_eq_data nm us]; fperm hm1
    obtain ⟨hHnone, hmIns⟩ := hIns p cap1 regs1 m1 eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (by dsimp only [eo, lkMkCtorHdr]; decide) hnone hwfP rfl hm1'
    have hle := lkHeapLe_of_alloc (obj := eo) hHnone
    have hFr' : LkFreshRcOk H0 (H.insert p eo) (p :: roots) :=
      lkFreshRcOk_alloc (eo := eo) hFr hHnone hp0 hpNs rfl (by dsimp only [eo, lkMkCtorHdr]; decide)
        (fun _ _ _ _ _ h => by cases h)
        (lkObjCsSzWf_ctor_cap rfl (by rw [scalarToBytes_length]; rfl) (by decide) h32le)
    have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p 4 [nmP, usP]
        (scalarToBytes i64 (LkExpr.const nm us).data) :=
      ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], by dsimp only [eo, lkMkCtorHdr]; decide,
        by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
    have hUs' : LkListRealizes (H.insert p eo) LkPersistMap.empty
        (LkLevel.Realizes (H.insert p eo) LkPersistMap.empty) us usP :=
      lkListRealizes_mono hle.to_lkHeapMono (fun _ _ h => liveLevelIn_mono hle h) hUs
    have h0p : H0 p = none := by
      cases h0 : H0 p with
      | none => rfl
      | some o0 => exfalso; have := (hFr.1 p o0 h0).2.2; rw [hHnone] at this; cases this
    have hChild : LkFreshHasChild H0 (H.insert p eo) p usP :=
      ⟨h0p, eo, by simp [LkHeapMap.insert], by simp [eo, LkObjPayload.children]⟩
    exact hQ p (H.insert p eo) m1
      (Or.inr ⟨hp0, hle, hFr', ⟨nmP, usP, hCtor, liveNameIn_mono hle hNm, hUs', hDb⟩,
        hChild, hmIns⟩)

/-- Fresh `lk_expr_mk_app` step over `LkTwoZoneExtInv` + `LkFreshRcOk`. -/
theorem lkFresh_exprMkApp_step {rt fnP argP : BitVec 64} {fnE argE : LkExpr}
    {H0 H : LkHeapMap} {ext : AllocMap} {roots : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hExtFr : LkExtFramed ext F) (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hFr : LkFreshRcOk H0 H (fnP :: argP :: roots))
    (hFn : LiveExprIn H fnP fnE) (hArg : LiveExprIn H argP argE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m',
      ((p = 0#64 ∧ LkFreshRcOk H0 H' roots ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (p ≠ 0#64 ∧ H ⊆_heap H' ∧ LkFreshRcOk H0 H' (p :: roots) ∧
        LiveExprIn H' p (.app fnE argE) ∧
        LkFreshHasChild H0 H' p fnP ∧ LkFreshHasChild H0 H' p argP ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (p, ()) m') :
    lkExprMkAppExtSpec (rt, fnP, argP, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hcs
  obtain ⟨fHdr, Rf, hmF⟩ := lkLiveHeapInv_extract_expr_data hinv hFn
  obtain ⟨aHdr, Ra, hmA⟩ := lkLiveHeapInv_extract_expr_data hinv hArg
  obtain ⟨regs, live, rm, R, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨fHdr, aHdr, fnE.data, argE.data, regs, live, rm, R, ⟨Rf, hmF⟩, ⟨Ra, hmA⟩, hmU,
    fun m1 _ hm1 => ?_,
    fun p m1 ⟨regs1, cap1, hgeom, hp0, hpAl, hpNs, h32le, hcapAc, hnone, hm1⟩ => ?_⟩
  · exact lkTwoZoneExt_fresh_dec_step hFr hExtFr (hKeep regs m1 (sameRegionsGeom_refl regs) hm1)
      fun _ H1 m2 hFr1 hm2 =>
        lkTwoZoneExt_fresh_dec_step hFr1 hExtFr hm2 fun _ H2 m3 hFr2 hm3 =>
          hQ 0#64 H2 m3 (Or.inl ⟨rfl, hFr2, hm3⟩)
  · let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 5 2 8, cap := cap1
        pay := .ctor [fnP, argP] (scalarToBytes i64 (LkExpr.app fnE argE).data) }
    have hcapLe : cap1 ≤ 2 ^ 64 := by rw [hcapAc]; exact allocCap_le_2p64_of_le41 (by decide)
    have hwfP : eo.pay.Wf eo.hdr cap1 := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
      exact ⟨by decide, by simp, by simp,
        by simp only [List.length_cons, List.length_nil, scalarToBytes_length]; omega, hcapLe⟩
    have hm1' : (MultiHeapInv rt regs1 (live.insert p cap1) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap1 ⋆ R) m1 := by
      dsimp only [eo]; rw [ctor2_8_atPtr, ← lkExprMkAppData_eq_app_data fnE argE]; fperm hm1
    obtain ⟨hHnone, hmIns⟩ := hIns p cap1 regs1 m1 eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (by dsimp only [eo, lkMkCtorHdr]; decide) hnone hwfP rfl hm1'
    have hle := lkHeapLe_of_alloc (obj := eo) hHnone
    have hFr' : LkFreshRcOk H0 (H.insert p eo) (p :: roots) :=
      lkFreshRcOk_alloc (eo := eo) hFr hHnone hp0 hpNs rfl (by dsimp only [eo, lkMkCtorHdr]; decide)
        (fun _ _ _ _ _ h => by cases h)
        (lkObjCsSzWf_ctor_cap rfl (by rw [scalarToBytes_length]; rfl) (by decide) h32le)
    have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p 5 [fnP, argP]
        (scalarToBytes i64 (LkExpr.app fnE argE).data) :=
      ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], by dsimp only [eo, lkMkCtorHdr]; decide,
        by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
    have h0p : H0 p = none := by
      cases h0 : H0 p with
      | none => rfl
      | some o0 => exfalso; have := (hFr.1 p o0 h0).2.2; rw [hHnone] at this; cases this
    have hChildF : LkFreshHasChild H0 (H.insert p eo) p fnP :=
      ⟨h0p, eo, by simp [LkHeapMap.insert], by simp [eo, LkObjPayload.children]⟩
    have hChildA : LkFreshHasChild H0 (H.insert p eo) p argP :=
      ⟨h0p, eo, by simp [LkHeapMap.insert], by simp [eo, LkObjPayload.children]⟩
    exact hQ p (H.insert p eo) m1
      (Or.inr ⟨hp0, hle, hFr',
        ⟨fnP, argP, hCtor, liveExprIn_mono hle hFn, liveExprIn_mono hle hArg⟩,
        hChildF, hChildA, hmIns⟩)

/-- Fresh `lk_mk_const_str1` step over `LkTwoZoneExtInv` + `LkFreshRcOk`. -/
theorem lkFresh_mkConstStr1_step {rt len w usP : BitVec 64} {us : List LkLevel}
    {H0 H : LkHeapMap} {ext : AllocMap} {roots : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hlen : len.toNat ≤ 8) (hExtFr : LkExtFramed ext F)
    (hcs0 : ∀ p o, H0 p = some o → LkObjCsSzWf o) (hFr : LkFreshRcOk H0 H (usP :: roots))
    (hUs : LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us usP)
    (hDb : ∀ u ∈ us, u.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m',
      ((p = 0#64 ∧ LkFreshRcOk H0 H' roots ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (p ≠ 0#64 ∧ H ⊆_heap H' ∧ LkFreshRcOk H0 H' (p :: roots) ∧
        LiveExprIn H' p (.const (.str .anonymous (lkAsciiPackedBytes len.toNat w)) us) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (p, ()) m') :
    lkMkConstStr1ExtSpec (rt, len, w, usP, ()) m Q X := by
  dsimp only [lkMkConstStr1ExtSpec, lkCps]
  refine lkFresh_mkAsciiStrU64_step hlen hFr hm fun s H1 m1 hres1 => ?_; dsimp only
  rcases hres1 with ⟨rfl, rfl, hFr1, hm1⟩ | ⟨hs0, hle1, hFr1, hStr1, hm1⟩
  · rw [ite_eq_left rfl]
    exact lkTwoZoneExt_fresh_dec_step hFr1 hExtFr hm1 fun _ H2 m2 hFr2 hm2 =>
      hQ 0#64 H2 m2 (Or.inl ⟨rfl, hFr2, hm2⟩)
  · rw [ite_eq_right hs0]
    have hFr1' : LkFreshRcOk H0 H1 (1#64 :: s :: usP :: roots) :=
      lkFreshRcOk_add_scalar (Or.inr (by decide)) hFr1
    refine lkFresh_nameMkStr_step hExtFr hFr1' (pre := .anonymous) rfl hStr1 hm1
      fun nm H2 m2 hres2 => ?_; dsimp only
    rcases hres2 with ⟨rfl, hFr2, hm2⟩ | ⟨hnm0, hle2, hFr2, hNm2, hm2⟩
    · rw [ite_eq_left rfl]
      exact lkTwoZoneExt_fresh_dec_step hFr2 hExtFr hm2 fun _ H3 m3 hFr3 hm3 =>
        hQ 0#64 H3 m3 (Or.inl ⟨rfl, hFr3, hm3⟩)
    · rw [ite_eq_right hnm0]
      have hUs2 := lkListRealizes_mono (hle1.trans hle2).to_lkHeapMono
        (fun _ _ h => liveLevelIn_mono (hle1.trans hle2) h) hUs
      exact lkFresh_exprMkConst_step hExtFr (lkFreshRcOk_to_csSzWf hcs0 hFr2) hFr2 hNm2 hUs2 hDb
        hm2 fun p H3 m3 hres3 =>
          hQ p H3 m3 (hres3.imp id fun ⟨hp0, hle3, hFr3, hE3, _, hm3⟩ =>
            ⟨hp0, (hle1.trans hle2).trans hle3, hFr3, hE3, hm3⟩)

/-- Fresh `lk_mk_const_str2` step over `LkTwoZoneExtInv` + `LkFreshRcOk`. -/
theorem lkFresh_mkConstStr2_step {rt l1 w1 l2 w2 usP : BitVec 64} {us : List LkLevel}
    {H0 H : LkHeapMap} {ext : AllocMap} {roots : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hl1 : l1.toNat ≤ 8) (hl2 : l2.toNat ≤ 8) (hExtFr : LkExtFramed ext F)
    (hcs0 : ∀ p o, H0 p = some o → LkObjCsSzWf o) (hFr : LkFreshRcOk H0 H (usP :: roots))
    (hUs : LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us usP)
    (hDb : ∀ u ∈ us, u.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m',
      ((p = 0#64 ∧ LkFreshRcOk H0 H' roots ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (p ≠ 0#64 ∧ H ⊆_heap H' ∧ LkFreshRcOk H0 H' (p :: roots) ∧
        LiveExprIn H' p
          (.const (.str (.str .anonymous (lkAsciiPackedBytes l1.toNat w1))
            (lkAsciiPackedBytes l2.toNat w2)) us) ∧
        LkFreshHasChild H0 H' p usP ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (p, ()) m') :
    lkMkConstStr2ExtSpec (rt, l1, w1, l2, w2, usP, ()) m Q X := by
  dsimp only [lkMkConstStr2ExtSpec, lkCps]
  refine lkFresh_mkAsciiStrU64_step hl1 hFr hm fun s1 H1 m1 hres1 => ?_; dsimp only
  rcases hres1 with ⟨rfl, rfl, hFr1, hm1⟩ | ⟨hs10, hle1, hFr1, hStr1, hm1⟩
  · rw [ite_eq_left rfl]
    exact lkTwoZoneExt_fresh_dec_step hFr1 hExtFr hm1 fun _ H2 m2 hFr2 hm2 =>
      hQ 0#64 H2 m2 (Or.inl ⟨rfl, hFr2, hm2⟩)
  · rw [ite_eq_right hs10]
    have hFr1' := lkFreshRcOk_add_scalar (s := 1#64) (Or.inr (by decide)) hFr1
    refine lkFresh_nameMkStr_step hExtFr hFr1' (pre := .anonymous) rfl hStr1 hm1
      fun n1 H2 m2 hres2 => ?_; dsimp only
    rcases hres2 with ⟨rfl, hFr2, hm2⟩ | ⟨hn10, hle2, hFr2, hNm1, hm2⟩
    · rw [ite_eq_left rfl]
      exact lkTwoZoneExt_fresh_dec_step hFr2 hExtFr hm2 fun _ H3 m3 hFr3 hm3 =>
        hQ 0#64 H3 m3 (Or.inl ⟨rfl, hFr3, hm3⟩)
    · rw [ite_eq_right hn10]
      refine lkFresh_mkAsciiStrU64_step hl2 hFr2 hm2 fun s2 H3 m3 hres3 => ?_; dsimp only
      rcases hres3 with ⟨rfl, rfl, hFr3, hm3⟩ | ⟨hs20, hle3, hFr3, hStr2, hm3⟩
      · rw [ite_eq_left rfl]
        exact lkTwoZoneExt_fresh_dec_step hFr3 hExtFr hm3 fun _ H4 m4 hFr4 hm4 =>
          lkTwoZoneExt_fresh_dec_step hFr4 hExtFr hm4 fun _ H5 m5 hFr5 hm5 =>
            hQ 0#64 H5 m5 (Or.inl ⟨rfl, hFr5, hm5⟩)
      · rw [ite_eq_right hs20]
        have hFr3' : LkFreshRcOk H0 H3 (n1 :: s2 :: usP :: roots) :=
          lkFreshRcOk_perm hFr3 fun q => by
            simp only [List.count_cons]; omega
        refine lkFresh_nameMkStr_step hExtFr hFr3' (liveNameIn_mono hle3 hNm1) hStr2 hm3
          fun n2 H4 m4 hres4 => ?_; dsimp only
        rcases hres4 with ⟨rfl, hFr4, hm4⟩ | ⟨hn20, hle4, hFr4, hNm2, hm4⟩
        · rw [ite_eq_left rfl]
          exact lkTwoZoneExt_fresh_dec_step hFr4 hExtFr hm4 fun _ H5 m5 hFr5 hm5 =>
            hQ 0#64 H5 m5 (Or.inl ⟨rfl, hFr5, hm5⟩)
        · rw [ite_eq_right hn20]
          have hle04 := ((hle1.trans hle2).trans hle3).trans hle4
          have hUs4 := lkListRealizes_mono hle04.to_lkHeapMono
            (fun _ _ h => liveLevelIn_mono hle04 h) hUs
          exact lkFresh_exprMkConst_step hExtFr (lkFreshRcOk_to_csSzWf hcs0 hFr4) hFr4 hNm2 hUs4
            hDb hm4 fun p H5 m5 hres5 =>
              hQ p H5 m5 (hres5.imp id fun ⟨hp0, hle5, hFr5, hE5, hCh5, hm5⟩ =>
                ⟨hp0, hle04.trans hle5, hFr5, hE5, hCh5, hm5⟩)

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkFreshObjRefs
#assert_std3 lkFreshMapRefs
#assert_std3 LkFreshPtr
#assert_std3 LkFreshObjWf
#assert_std3 LkFreshWorklistOk
#assert_std3 LkFreshRcOk
#assert_std3 lkFreshRcOk_init
#assert_std3 lkFreshRcOk_to_heapLe
#assert_std3 lkFreshRcOk_to_csSzWf
#assert_std3 lkFreshRcOk_to_mpzBounded
#assert_std3 LkFreshHasChild
#assert_std3 lkFreshHasChild_mono
#assert_std3 lkFreshRcOk_to_heapTcWf
#assert_std3 lkFreshRcOk_perm
#assert_std3 lkFreshRcOk_add_scalar
#assert_std3 lkFreshRcOk_drop_scalar
#assert_std3 lkFreshRcOk_inc
#assert_std3 lkFreshRcOk_alloc
#assert_std3 lkTwoZoneExt_fresh_dec_step
#assert_std3 lkTwoZoneExt_fresh_dec_shared_step
#assert_std3 lkTwoZoneExt_fresh_inc_step
#assert_std3 lkNatLimbs_limbsVal
#assert_std3 lkNatHash_small
#assert_std3 lkTwoZoneExt_liveNat_to_hashAt
#assert_std3 lkTwoZoneExt_liveLit_to_hashAt
#assert_std3 lkTwoZoneExt_liveName_to_hashAt
#assert_std3 lkTwoZoneExt_liveLevelList_to_memAt
#assert_std3 lkExprConstData_eq_data
#assert_std3 lkExprLitData_eq_data
#assert_std3 lkExprMkAppData_eq_app_data
#assert_std3 lkFresh_mkAsciiStrU64_step
#assert_std3 lkFresh_listCons_step
#assert_std3 lkFresh_litMkNat_step
#assert_std3 lkFresh_exprMkLit_step
#assert_std3 lkFresh_nameMkStr_step
#assert_std3 lkFresh_exprMkConst_step
#assert_std3 lkFresh_exprMkApp_step
#assert_std3 lkFresh_mkConstStr1_step
#assert_std3 lkFresh_mkConstStr2_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
