/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Generalized `LkDecStep` & `lk_inc` → `FreshOwnedH` Proofs (`SingleFile/UnivTcDefEqDeltaWpRc`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) ownership-algebra module proving that
under the strengthened exact single-decrement / sticky-preserving `UnivTcDefEqDeltaWpBase.LkDecStep`
(`objA'.hdr = lkDecRc1 objA.hdr` + stuck-object invariance):
1. `lkRcGt_of_incRcN` / `lkRcGt_succ_of_incRcN` / `lkRcGt_of_decRc1_inv` / `lkHeapExt_of_incAtN`:
   exact single-step RC margin algebra for `lkIncRcN` and `lkDecRc1`.
2. `lkHandlesSafe_cons_of_incAtN` & `lkHandlesSafe_replicate_of_rcGt`:
   for ANY live heap object `o` (leaf or deep DAG!) with `lkRcGt 0 obj.hdr.rc`, `H.incAtN o 1`
   safely prepends `o` to ANY safe handle list, and `lkRcGt k obj.hdr.rc` yields
   `LkHandlesSafe H S (List.replicate k o)` for arbitrary `k : Nat` (refuting `SF-D4b`'s
   `not_lkHandlesSafe_triple_leaf`!).
3. `StuckSubgraphH` & `freshOwnedH_of_incAtN_stuck`:
   ANY live object `o` whose reachable subgraph is sticky-saturated (`lkRcStuckSt`) unconditionally
   satisfies `FreshOwnedH H (H.incAtN o 1) S o` (closing `SF-D4a`'s
   `freshOwnedH_existing_heap_obj_obstruction`!).
4. `freshOwnedH_of_fresh_leaf` & `freshOwnedH_of_incAtN_rc`:
   ANY fresh `rc = 1#32` leaf AND ANY live unreferenced leaf `o` with ANY `lkRcGt 0 obj.hdr.rc`
   (`rc = 1#32`, `2#32`, `3#32`, ..., `lkRcStuckSt`) unconditionally satisfies
   `FreshOwnedH H (H.incAtN o 1) S o` (closing `SF-D4b`'s `obstruct_freshOwnedH_inc_rc3` and
   `obstruct_concreteRcBridge_unsat`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc

open LeanQbe.T LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcDefEqDeltaWpRc leaked arch imports: {arch.toList}"

public section

/-! ## 1. Exact RC Margin Algebra for `lkIncRcN`, `lkDecRc1`, & `LkHeapMap.incAtN` -/

theorem lkRcGt_of_incRcN {n : Nat} {h : LeanObjHdr} (hgt : lkRcGt n h.rc) :
    lkRcGt n (lkIncRcN h 1).rc := by
  unfold lkIncRcN
  rcases hgt with ⟨hlt, hub⟩ | hst
  · have hne0 : h.rc ≠ 0#32 := fun h0 => by rw [h0] at hlt; simp at hlt
    simp only [Nat.one_ne_zero, hne0, or_self, ↓reduceIte, hub]
    by_cases h1 : h.rc.toNat + 1 < 2 ^ 31
    · rw [ite_eq_left h1]; left
      have hmod : (BitVec.ofNat 32 (h.rc.toNat + 1)).toNat = h.rc.toNat + 1 := by
        simp [BitVec.toNat_ofNat]; omega
      rw [hmod]; omega
    · rw [ite_eq_right h1]; exact Or.inr rfl
  · rw [hst]
    have hne0 : lkRcStuckSt ≠ 0#32 := by decide
    have hge : ¬ lkRcStuckSt.toNat < 2 ^ 31 := by decide
    have hle : lkRcStuckSt.toNat ≤ lkRcSticky.toNat := by decide
    simp only [Nat.one_ne_zero, hne0, or_self, ↓reduceIte, hge, hle]
    exact Or.inr hst

theorem lkRcGt_succ_of_incRcN {n : Nat} {h : LeanObjHdr} (hgt : lkRcGt n h.rc) :
    lkRcGt (n + 1) (lkIncRcN h 1).rc := by
  unfold lkIncRcN
  rcases hgt with ⟨hlt, hub⟩ | hst
  · have hne0 : h.rc ≠ 0#32 := fun h0 => by rw [h0] at hlt; simp at hlt
    simp only [Nat.one_ne_zero, hne0, or_self, ↓reduceIte, hub]
    by_cases h1 : h.rc.toNat + 1 < 2 ^ 31
    · rw [ite_eq_left h1]; left
      have hmod : (BitVec.ofNat 32 (h.rc.toNat + 1)).toNat = h.rc.toNat + 1 := by
        simp [BitVec.toNat_ofNat]; omega
      rw [hmod]; omega
    · rw [ite_eq_right h1]; exact Or.inr rfl
  · rw [hst]
    have hne0 : lkRcStuckSt ≠ 0#32 := by decide
    have hge : ¬ lkRcStuckSt.toNat < 2 ^ 31 := by decide
    have hle : lkRcStuckSt.toNat ≤ lkRcSticky.toNat := by decide
    simp only [Nat.one_ne_zero, hne0, or_self, ↓reduceIte, hge, hle]
    exact Or.inr hst

theorem lkRcGt_of_decRc1_inv {n : Nat} {h : LeanObjHdr}
    (h1 : lkRcGt 1 h.rc) (hdec : lkRcGt n (lkDecRc1 h).rc) :
    lkRcGt (n + 1) h.rc := by
  rcases h1 with ⟨hlt1, hub⟩ | hst
  · have hcond : 1 < h.rc.toNat ∧ h.rc.toNat < 2 ^ 31 := ⟨hlt1, hub⟩
    have hrcEq : (lkDecRc1 h).rc = h.rc - 1#32 := by unfold lkDecRc1; rw [ite_eq_left hcond]
    rw [hrcEq] at hdec
    have hsub : (h.rc - 1#32).toNat = h.rc.toNat - 1 := by
      have h1v : (1#32 : BitVec 32).toNat = 1 := rfl
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1v]
    rcases hdec with ⟨hn, _⟩ | hst'
    · rw [hsub] at hn; exact Or.inl ⟨by omega, hub⟩
    · exfalso
      have hstN : lkRcStuckSt.toNat = 0x80010000 := by decide
      have : (h.rc - 1#32).toNat = 0x80010000 := by rw [hst', hstN]
      omega
  · exact Or.inr hst

theorem lkRcGt_zero_cases {rc : BitVec 32} (h : lkRcGt 0 rc) :
    rc = 1#32 ∨ lkRcGt 1 rc := by
  rcases h with ⟨hlt, hub⟩ | hst
  · by_cases h1 : rc.toNat = 1
    · exact Or.inl (BitVec.eq_of_toNat_eq h1)
    · exact Or.inr (Or.inl ⟨by omega, hub⟩)
  · exact Or.inr (Or.inr hst)

theorem lkRcGt_not_lastRef {n : Nat} {rc : BitVec 32} (hn : 1 ≤ n) (h : lkRcGt n rc) :
    lkRcIsLastRef rc = false := by
  unfold lkRcIsLastRef
  rcases h with ⟨hlt, hub⟩ | hst
  · have h1 : rc ≠ 1#32 := fun heq => by rw [heq] at hlt; simp at hlt; omega
    have h2 : rc ≠ lkRcLastMt := fun heq => by rw [heq] at hub; revert hub; decide
    simp [h1, h2]
  · rw [hst]; decide

theorem lkHeapExt_of_incAtN (H : LkHeapMap) (o : BitVec 64) :
    LkHeapExt H (H.incAtN o 1) := by
  refine ⟨lkHeapLe_of_incAtN H o 1, fun p obj obj' n hp hp' hrc => ?_⟩
  unfold LkHeapMap.incAtN at hp'
  cases ho : H o with
  | none => rw [ho] at hp'; dsimp only at hp'; rw [hp] at hp'; cases hp'; exact hrc
  | some oo =>
    rw [ho] at hp'
    by_cases hpo : p = o
    · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte] at hp'; rw [hp] at ho
      cases ho; cases hp'; exact lkRcGt_of_incRcN hrc
    · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp'; rw [hp] at hp'; cases hp'; exact hrc

private theorem lkDecRc1_fields (h : LeanObjHdr) :
    (lkDecRc1 h).tag = h.tag ∧ (lkDecRc1 h).other = h.other ∧ (lkDecRc1 h).csSz = h.csSz := by
  unfold lkDecRc1; split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

private theorem lkIncRcN_fields (h : LeanObjHdr) :
    (lkIncRcN h 1).tag = h.tag ∧ (lkIncRcN h 1).other = h.other ∧ (lkIncRcN h 1).csSz = h.csSz := by
  unfold lkIncRcN; split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩

/-! ## 2. General Front-Insertion & Arbitrary-`k` Replicate Handle Safety -/

/-- For ANY live heap object `o` (leaf OR deep DAG!) with `lkRcGt 0 obj.hdr.rc`, incrementing `o`
by `1` safely prepends `o` to ANY safe handle list `hs`! -/
theorem lkHandlesSafe_cons_of_incAtN {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    {obj : LkHeapObj} {hs : List (BitVec 64)}
    (ho : H o = some obj) (hrc0 : lkRcGt 0 obj.hdr.rc)
    (hhs : LkHandlesSafe H S hs) :
    LkHandlesSafe (H.incAtN o 1) S (o :: hs) := by
  intro H0 _ _ hext0
  have hIncO : (H.incAtN o 1) o = some { obj with hdr := lkIncRcN obj.hdr 1 } := by
    simp [LkHeapMap.incAtN, ho, LkHeapMap.insert]
  obtain ⟨o0, ho0, hpay0, htag0, hoth0, hcs0⟩ := hext0.1 o _ trivial hIncO
  have hgt1 : lkRcGt 1 o0.hdr.rc :=
    hext0.2 o _ o0 1 hIncO ho0 (lkRcGt_succ_of_incRcN hrc0)
  refine ⟨Or.inr (Or.inr (Or.inl ⟨o0, ho0, hgt1⟩)), fun H' _ _ hst => ?_⟩
  obtain ⟨hother, o', ho', hhdr'⟩ := hst.2.2.2.1 o0 ho0 hgt1
  have hextH0 : LkHeapExt H H0 := LkHeapExt.trans (lkHeapExt_of_incAtN H o) hext0
  have hextHH' : LkHeapExt H H' := by
    refine ⟨fun p op _ hp => ?_, fun p op op' n hp hp' hrc => ?_⟩
    · by_cases hpo : p = o
      · subst p; rw [ho] at hp; cases hp
        have hpay' := hst.2.1 o o0 o' ho0 ho'
        obtain ⟨ht1, ho1, hc1⟩ := lkDecRc1_fields o0.hdr
        obtain ⟨hi1, hi2, hi3⟩ := lkIncRcN_fields obj.hdr
        exact ⟨o', ho', hpay'.trans hpay0, by rw [hhdr', ht1, htag0, hi1],
          by rw [hhdr', ho1, hoth0, hi2], by rw [hhdr', hc1, hcs0, hi3]⟩
      · obtain ⟨op0, hop0, rest⟩ := hextH0.1 p op trivial hp
        exact ⟨op0, hother p op0 hpo hop0, rest⟩
    · by_cases hpo : p = o
      · subst p; rw [ho] at hp; cases hp; rw [ho'] at hp'; cases hp'
        rw [hhdr']
        exact lkRcGt_of_decRc1 (hext0.2 o _ o0 (n + 1) hIncO ho0 (lkRcGt_succ_of_incRcN hrc))
      · obtain ⟨op0, hop0, _⟩ := hextH0.1 p op trivial hp
        have heq := hother p op0 hpo hop0
        rw [heq] at hp'; cases hp'
        exact hextH0.2 p op op' n hp hop0 hrc
  exact lkHandlesSafe_mono_ext hextHH' hhs

/-- Under exact `LkDecStep`, ANY live heap object `o` with `lkRcGt k obj.hdr.rc` supports `k`
sequential drops (`LkHandlesSafe H S (List.replicate k o)`), directly refuting
`not_lkHandlesSafe_triple_leaf` at `rc = 4#32` or `lkRcStuckSt`! -/
theorem lkHandlesSafe_replicate_of_rcGt {S : BitVec 64 → Prop} {o : BitVec 64} :
    ∀ (k : Nat) {H : LkHeapMap} {obj : LkHeapObj},
      H o = some obj → lkRcGt k obj.hdr.rc → LkHandlesSafe H S (List.replicate k o)
  | 0, _, _, _, _ => trivial
  | k + 1, H, obj, ho, hgt => by
    intro H0 _ _ hext0
    obtain ⟨o0, ho0, _⟩ := hext0.1 o obj trivial ho
    have hgtK : lkRcGt (k + 1) o0.hdr.rc := hext0.2 o obj o0 (k + 1) ho ho0 hgt
    have hgt1 : lkRcGt 1 o0.hdr.rc :=
      hgtK.elim (fun ⟨hlt, hub⟩ => Or.inl ⟨by omega, hub⟩) Or.inr
    refine ⟨Or.inr (Or.inr (Or.inl ⟨o0, ho0, hgt1⟩)), fun H' _ _ hst => ?_⟩
    obtain ⟨_, o', ho', hhdr'⟩ := hst.2.2.2.1 o0 ho0 hgt1
    exact lkHandlesSafe_replicate_of_rcGt k ho' (hhdr' ▸ lkRcGt_of_decRc1 hgtK)

/-! ## 3. Unconditional `FreshOwnedH` for Any Stuck Subgraph (`freshOwnedH_of_incAtN_stuck`) -/

/-- Every object reachable from `o` in `H` is null, a tagged scalar, or sticky-saturated
(`rc = lkRcStuckSt`). -/
@[expose] def StuckSubgraphH (H : LkHeapMap) (o : BitVec 64) : Prop :=
  ∀ q, HeapReach H (fun p => p = o) q →
    q = 0#64 ∨ isTaggedScalar q = true ∨ ∃ obj, H q = some obj ∧ obj.hdr.rc = lkRcStuckSt

private theorem heapReach_leaf_only {H : LkHeapMap} {o : BitVec 64} {obj : LkHeapObj}
    (ho : H o = some obj)
    (hleaf : ∀ c ∈ obj.pay.children, c = 0#64 ∨ isTaggedScalar c = true) :
    ∀ {z : BitVec 64}, HeapReach H (fun p => p = o) z →
      z = o ∨ z = 0#64 ∨ isTaggedScalar z = true := by
  intro z hz; induction hz with
  | root hr => exact Or.inl hr
  | @step u v _ he ih =>
    rcases ih with rfl | rfl | hsc
    · have hm : v ∈ obj.pay.children := by
        rcases he with ⟨_, _, _, ⟨_, _, ⟨op, hop, _, _, hp⟩ | ⟨_, hp, _⟩⟩, hm⟩ |
            ⟨_, ⟨_, _, ⟨op, _, hop, _, hp⟩ | ⟨_, _, _, hp, _⟩⟩, hm⟩
        · rw [ho] at hop; cases hop; rw [hp]; exact hm
        · cases hp
        · rw [ho] at hop; cases hop; rw [hp]; exact hm
        · cases hp
      exact Or.inr (hleaf v hm)
    · rcases he with ⟨_, _, _, ⟨h0, _, _⟩, _⟩ | ⟨_, ⟨h0, _, _⟩, _⟩ <;> exact (h0 rfl).elim
    · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
        (rw [hns] at hsc; cases hsc)

theorem stuckSubgraphH_of_leaf {H : LkHeapMap} {o : BitVec 64} {obj : LkHeapObj}
    (ho : H o = some obj) (hst : obj.hdr.rc = lkRcStuckSt)
    (hleaf : ∀ c ∈ obj.pay.children, c = 0#64 ∨ isTaggedScalar c = true) :
    StuckSubgraphH H o := fun q hq => by
  rcases heapReach_leaf_only ho hleaf hq with rfl | rfl | hsc
  · exact Or.inr (Or.inr ⟨obj, ho, hst⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)

private theorem stuckSubgraphH_mono_ext {H H' : LkHeapMap} {o : BitVec 64}
    (hext : LkHeapExt H H') (h : StuckSubgraphH H o) : StuckSubgraphH H' o := by
  have hrcSt : ∀ {rc : BitVec 32}, lkRcGt (2 ^ 31) rc → rc = lkRcStuckSt := fun hgt =>
    hgt.elim (fun ⟨h1, h2⟩ => by omega) id
  have hreach : ∀ q, HeapReach H' (fun p => p = o) q → HeapReach H (fun p => p = o) q := by
    intro q hq; induction hq with
    | root hr => exact TwoZoneReach.root hr
    | @step a b _ he ih =>
      rcases h a ih with rfl | hsc | ⟨obj, ha0, hrc⟩
      · rcases he with ⟨_, _, _, ⟨h0, _, _⟩, _⟩ | ⟨_, ⟨h0, _, _⟩, _⟩ <;> exact (h0 rfl).elim
      · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
          (rw [hns] at hsc; cases hsc)
      · obtain ⟨obj', ha', hpay', htag', hoth', _⟩ := hext.1 a obj trivial ha0
        refine TwoZoneReach.step ih ?_
        rcases he with ⟨tag, objs, sc, ⟨haNe, hans, ⟨op, hop, ht, ho, hp⟩ | ⟨_, hp, _⟩⟩, hm⟩ |
            ⟨elems, ⟨haNe, hans, ⟨op, cap, hop, ht, hp⟩ | ⟨_, _, _, hp, _⟩⟩, hm⟩
        · rw [ha'] at hop; cases hop
          exact Or.inl ⟨tag, objs, sc,
            ⟨haNe, hans, Or.inl ⟨obj, ha0, by rw [← htag']; exact ht,
              by rw [← hoth']; exact ho, hpay'.symm.trans hp⟩⟩, hm⟩
        · cases hp
        · rw [ha'] at hop; cases hop
          exact Or.inr ⟨elems,
            ⟨haNe, hans, Or.inl ⟨obj, cap, ha0, by rw [← htag']; exact ht,
              hpay'.symm.trans hp⟩⟩, hm⟩
        · cases hp
  intro q hq
  rcases h q (hreach q hq) with rfl | hsc | ⟨obj, hq0, hrc⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · obtain ⟨obj', hq', _⟩ := hext.1 q obj trivial hq0
    exact Or.inr (Or.inr ⟨obj', hq', hrcSt (hext.2 q obj obj' (2 ^ 31) hq0 hq' (Or.inr hrc))⟩)

private theorem stuckSubgraphH_of_decStep {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {x o : BitVec 64}
    (hst : LkDecStep S x H H') (h : StuckSubgraphH H o) : StuckSubgraphH H' o := by
  have hreach : ∀ q, HeapReach H' (fun p => p = o) q → HeapReach H (fun p => p = o) q := by
    intro q hq; induction hq with
    | root hr => exact TwoZoneReach.root hr
    | @step a b _ he ih =>
      rcases h a ih with rfl | hsc | ⟨obj, ha0, hrc⟩
      · rcases he with ⟨_, _, _, ⟨h0, _, _⟩, _⟩ | ⟨_, ⟨h0, _, _⟩, _⟩ <;> exact (h0 rfl).elim
      · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
          (rw [hns] at hsc; cases hsc)
      · have ha' : H' a = some obj := hst.2.2.2.2 a obj ha0 hrc
        refine TwoZoneReach.step ih ?_
        rcases he with ⟨tag, objs, sc, ⟨haNe, hans, ⟨op, hop, ht, ho, hp⟩ | ⟨_, hp, _⟩⟩, hm⟩ |
            ⟨elems, ⟨haNe, hans, ⟨op, cap, hop, ht, hp⟩ | ⟨_, _, _, hp, _⟩⟩, hm⟩
        · rw [ha'] at hop; cases hop
          exact Or.inl ⟨tag, objs, sc, ⟨haNe, hans, Or.inl ⟨obj, ha0, ht, ho, hp⟩⟩, hm⟩
        · cases hp
        · rw [ha'] at hop; cases hop
          exact Or.inr ⟨elems, ⟨haNe, hans, Or.inl ⟨obj, cap, ha0, ht, hp⟩⟩, hm⟩
        · cases hp
  intro q hq
  rcases h q (hreach q hq) with rfl | hsc | ⟨obj, hq0, hrc⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr ⟨obj, hst.2.2.2.2 q obj hq0 hrc, hrc⟩)

private theorem lkDecChildOomPost_mono {H Hq : LkHeapMap} {Q : List (BitVec 64)} {c : BitVec 64}
    {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hmono : ∀ H' Q' Hq', P1 H' Q' Hq' → P2 H' Q' Hq')
    (h : LkDecChildOomPost H Hq LkPersistMap.empty Q c P1) :
    LkDecChildOomPost H Hq LkPersistMap.empty Q c P2 := by
  unfold LkDecChildOomPost at h ⊢
  by_cases hc : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hc] at h ⊢; exact hmono _ _ _ h
  · rw [ite_eq_right hc] at h ⊢; dsimp only [LkPersistMap.empty] at h ⊢
    cases hm : H c with
    | none => rw [hm] at h; exact h
    | some eo =>
      rw [hm] at h; dsimp only at h ⊢
      by_cases hl : lkRcIsLastRef eo.hdr.rc = true
      · rw [ite_eq_left hl] at h ⊢; exact ⟨hmono _ _ _ h.1, hmono _ _ _ h.2⟩
      · rw [ite_eq_right hl] at h ⊢; exact hmono _ _ _ h

private theorem lkDecChildrenOomPost_mono :
    ∀ (cs : List (BitVec 64)) {H Hq : LkHeapMap} {Q : List (BitVec 64)}
      {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      (∀ H' Q' Hq', P1 H' Q' Hq' → P2 H' Q' Hq') →
      LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs P1 →
      LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs P2
  | [], _, _, _, _, _, hmono, h => hmono _ _ _ h
  | _ :: cs, _, _, _, _, _, hmono, h =>
    lkDecChildOomPost_mono (fun _ _ _ h1 => lkDecChildrenOomPost_mono cs hmono h1) h

private theorem lkWorklistDropOomSafe_mono {Post1 Post2 : LkHeapMap → Prop}
    (hmono : ∀ H', Post1 H' → Post2 H') :
    ∀ (steps : Nat) {cur : BitVec 64} {o_cur : LkHeapObj}
      {H Hq : LkHeapMap} {Q : List (BitVec 64)},
      LkWorklistDropOomSafe LkPersistMap.empty Post1 steps cur o_cur H Q Hq →
      LkWorklistDropOomSafe LkPersistMap.empty Post2 steps cur o_cur H Q Hq
  | 0, _, _, _, _, _, h =>
    lkDecChildrenOomPost_mono _ (fun _ _ _ ⟨hQ, hHq, hp⟩ => ⟨hQ, hHq, hmono _ hp⟩) h
  | k + 1, _, _, _, _, _, h =>
    lkDecChildrenOomPost_mono _ (fun _ _ _ h1 => h1.elim
      (fun ⟨hQ, hHq, hp⟩ => Or.inl ⟨hQ, hHq, hmono _ hp⟩)
      (fun ⟨Q1', nxt, o_nxt, hQ, hHq, hrec⟩ =>
        Or.inr ⟨Q1', nxt, o_nxt, hQ, hHq, lkWorklistDropOomSafe_mono hmono k hrec⟩)) h

private theorem lkHandlesSafe_cons_scalar {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    {hs : List (BitVec 64)} (ho : o = 0#64 ∨ isTaggedScalar o = true)
    (hhs : LkHandlesSafe H S hs) : LkHandlesSafe H S (o :: hs) := by
  intro H0 hwf0 _ hext0
  refine ⟨ho.elim Or.inl (Or.inr ∘ Or.inl), fun H' _ _ hst => ?_⟩
  have hext0' : LkHeapExt H0 H' := by
    have hall : ∀ p obj, H0 p = some obj → H' p = some obj := fun p obj hp => by
      refine hst.2.2.1 p obj hp fun hr => ?_
      have hroot : ∀ {z}, HeapReach H0 (fun q => q = o) z → z = o := by
        intro z hz; induction hz with
        | root hr0 => exact hr0
        | @step a _ _ he ih =>
          subst ih
          rcases ho with rfl | hsc
          · rcases he with ⟨_, _, _, ⟨h0, _, _⟩, _⟩ | ⟨_, ⟨h0, _, _⟩, _⟩ <;> exact (h0 rfl).elim
          · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
              (rw [hns] at hsc; cases hsc)
      have hpo := hroot hr; subst hpo
      rcases ho with rfl | hsc
      · exact (hwf0 0#64 obj hp).1 rfl
      · rw [(hwf0 _ obj hp).2] at hsc; cases hsc
    exact ⟨fun p obj _ hp => ⟨obj, hall p obj hp, rfl, rfl, rfl, rfl⟩,
      fun p obj obj' _ hp hp' hrc => by rw [hall p obj hp] at hp'; cases hp'; exact hrc⟩
  exact lkHandlesSafe_mono_ext (LkHeapExt.trans hext0 hext0') hhs

private theorem lkHandlesSafe_insert_stuck {S0 : BitVec 64 → Prop} {o : BitVec 64} :
    ∀ {hs1 hs2 : List (BitVec 64)} {H : LkHeapMap},
      StuckSubgraphH H o →
      LkHandlesSafe H S0 (hs1 ++ hs2) →
      LkHandlesSafe H S0 (hs1 ++ o :: hs2)
  | [], hs2, H, hstuck, h => by
    intro H0 hwf0 hnd0 hext0
    have hst0 := stuckSubgraphH_mono_ext hext0 hstuck
    rcases hst0 o (TwoZoneReach.root rfl) with rfl | hsc | ⟨obj0, ho0, hrc0⟩
    · exact lkHandlesSafe_cons_scalar (Or.inl rfl) h H0 hwf0 hnd0 hext0
    · exact lkHandlesSafe_cons_scalar (Or.inr hsc) h H0 hwf0 hnd0 hext0
    · refine ⟨Or.inr (Or.inr (Or.inl ⟨obj0, ho0, Or.inr hrc0⟩)), fun H' _ _ hst => ?_⟩
      have hall : ∀ p obj, H0 p = some obj → H' p = some obj := fun p obj hp => by
        by_cases hpo : p = o
        · subst hpo; rw [ho0] at hp; cases hp; exact hst.2.2.2.2 _ _ ho0 hrc0
        · exact (hst.2.2.2.1 obj0 ho0 (Or.inr hrc0)).1 p obj hpo hp
      have hext0' : LkHeapExt H0 H' :=
        ⟨fun p obj _ hp => ⟨obj, hall p obj hp, rfl, rfl, rfl, rfl⟩,
         fun p obj obj' _ hp hp' hrc => by rw [hall p obj hp] at hp'; cases hp'; exact hrc⟩
      exact lkHandlesSafe_mono_ext (LkHeapExt.trans hext0 hext0') h
  | x :: rest, hs2, H, hstuck, h => by
    intro H0 hwf0 hnd0 hext0
    have hst0 := stuckSubgraphH_mono_ext hext0 hstuck
    obtain ⟨hd, htl⟩ := h H0 hwf0 hnd0 hext0
    have hSub : ∀ p, HeapReach H0 (fun q => S0 q ∨ ∃ z ∈ rest ++ o :: hs2, q = z) p →
        HeapReach H0 (fun q => S0 q ∨ ∃ z ∈ rest ++ hs2, q = z) p ∨
        HeapReach H0 (fun q => q = o) p := by
      intro p hp; induction hp with
      | root hr =>
        rcases hr with hS | ⟨z, hz, rfl⟩
        · exact Or.inl (TwoZoneReach.root (Or.inl hS))
        · simp only [List.mem_append, List.mem_cons] at hz
          rcases hz with h1 | rfl | h2
          · exact Or.inl (TwoZoneReach.root (Or.inr ⟨_, List.mem_append_left _ h1, rfl⟩))
          · exact Or.inr (TwoZoneReach.root rfl)
          · exact Or.inl (TwoZoneReach.root (Or.inr ⟨_, List.mem_append_right _ h2, rfl⟩))
      | step _ he ih =>
        rcases ih with h1 | h2
        · exact Or.inl (TwoZoneReach.step h1 he)
        · exact Or.inr (TwoZoneReach.step h2 he)
    have hLeEq : ∀ H',
        LkDecStep (HeapReach H0 (fun q => S0 q ∨ ∃ z ∈ rest ++ hs2, q = z)) x H0 H' →
        LkHeapLeOn (HeapReach H0 (fun q => S0 q ∨ ∃ z ∈ rest ++ o :: hs2, q = z)) H0 H' := by
      intro H' hst p obj hp ho
      rcases hSub p hp with hp1 | hp2
      · exact hst.1 p obj hp1 ho
      · rcases hst0 p hp2 with rfl | hsc | ⟨obj0, hp0, hrc0⟩
        · exact ((hwf0 0#64 obj ho).1 rfl).elim
        · rw [(hwf0 _ obj ho).2] at hsc; cases hsc
        · rw [hp0] at ho; cases ho
          exact ⟨obj, hst.2.2.2.2 p obj hp0 hrc0, rfl, rfl, rfl, rfl⟩
    have hd' : LkDecDropSafe H0
        (HeapReach H0 (fun q => S0 q ∨ ∃ z ∈ rest ++ o :: hs2, q = z)) x := by
      rcases hd with rfl | hxs | hsh | ⟨eo, steps, hxo, hlast, hdrop⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hxs)
      · exact Or.inr (Or.inr (Or.inl hsh))
      · exact Or.inr (Or.inr (Or.inr ⟨eo, steps, hxo, hlast,
          lkWorklistDropOomSafe_mono (fun H' hst => ⟨hLeEq H' hst, hst.2⟩) steps hdrop⟩))
    refine ⟨hd', fun H' hwf' hnd' hst => ?_⟩
    have hstSub : LkDecStep (HeapReach H0 (fun q => S0 q ∨ ∃ z ∈ rest ++ hs2, q = z)) x H0 H' :=
      ⟨LkHeapLeOn.anti (fun p hp => by
        induction hp with
        | root hr =>
          rcases hr with hS | ⟨z, hz, rfl⟩
          · exact TwoZoneReach.root (Or.inl hS)
          · simp only [List.mem_append] at hz
            rcases hz with h1 | h2
            · exact TwoZoneReach.root (Or.inr ⟨_, List.mem_append_left _ h1, rfl⟩)
            · exact TwoZoneReach.root
                (Or.inr ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ h2), rfl⟩)
        | step _ he ih => exact TwoZoneReach.step ih he) hst.1, hst.2⟩
    exact lkHandlesSafe_insert_stuck (stuckSubgraphH_of_decStep hst hst0) (htl H' hwf' hnd' hstSub)

/-- **Unconditional `FreshOwnedH` for ANY Stuck Subgraph (`freshOwnedH_of_incAtN_stuck`)**:
proves that `lk_inc` on ANY live object `o` whose reachable subgraph is sticky-saturated
(`StuckSubgraphH H o` — including ANY stuck leaf, stuck AST, or stuck constant!) satisfies
`FreshOwnedH H (H.incAtN o 1) S o` (closing `SF-D4a`'s `freshOwnedH_existing_heap_obj_obstruction`)!
-/
theorem freshOwnedH_of_incAtN_stuck {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    (hstuck : StuckSubgraphH H o) :
    FreshOwnedH H (H.incAtN o 1) S o := by
  have hext := lkHeapExt_of_incAtN H o
  have hst' := stuckSubgraphH_mono_ext hext hstuck
  have hdrop : LkDecDropSafe (H.incAtN o 1) S o := by
    rcases hst' o (TwoZoneReach.root rfl) with rfl | hsc | ⟨obj, ho, hrc⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr (Or.inl ⟨obj, ho, Or.inr hrc⟩))
  refine ⟨borrowStepH_of_heapExt hext, hdrop, fun S0 hs1 hs2 _ _ _ hhs => ?_⟩
  exact lkHandlesSafe_insert_stuck hst' (lkHandlesSafe_mono_ext hext hhs)

/-! ## 4. Unconditional `FreshOwnedH` for Fresh Leaves & Finite-RC Unreferenced Leaves -/

private def HeapAgreeFrame (D : BitVec 64 → Prop) (H_bg H_c H_all : LkHeapMap) : Prop :=
  (∀ p, D p → H_all p = H_c p) ∧
  (∀ p, ¬ D p → H_all p = H_bg p) ∧
  (∀ p obj, D p → H_c p = some obj →
    ∀ c ∈ obj.pay.children, c = 0#64 ∨ isTaggedScalar c = true ∨ D c)

private theorem heapAgreeFrame_erase {D : BitVec 64 → Prop} {H_bg H_c H_all : LkHeapMap}
    {c : BitVec 64} (hrel : HeapAgreeFrame D H_bg H_c H_all) (hDc : D c) :
    HeapAgreeFrame D H_bg (H_c.erase c) (H_all.erase c) := by
  refine ⟨fun p hDp => ?_, fun p hnotD => ?_, fun p obj hDp hp ch hch => ?_⟩
  · by_cases hpc : p = c
    · subst hpc; simp [LkHeapMap.erase]
    · simp only [LkHeapMap.erase, hpc, ↓reduceIte]; exact hrel.1 p hDp
  · simp only [LkHeapMap.erase, show p ≠ c from fun h => hnotD (h ▸ hDc), ↓reduceIte]
    exact hrel.2.1 p hnotD
  · by_cases hpc : p = c
    · subst hpc; simp [LkHeapMap.erase] at hp
    · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at hp; exact hrel.2.2 p obj hDp hp ch hch

private theorem heapAgreeFrame_insert_hdr {D : BitVec 64 → Prop} {H_bg H_c H_all : LkHeapMap}
    {c : BitVec 64} {eo : LkHeapObj} {hdr' : LeanObjHdr}
    (hrel : HeapAgreeFrame D H_bg H_c H_all) (hDc : D c) (hc : H_c c = some eo) :
    HeapAgreeFrame D H_bg (H_c.insert c { eo with hdr := hdr' })
      (H_all.insert c { eo with hdr := hdr' }) := by
  refine ⟨fun p hDp => ?_, fun p hnotD => ?_, fun p obj hDp hp ch hch => ?_⟩
  · by_cases hpc : p = c
    · subst hpc; simp [LkHeapMap.insert]
    · simp only [LkHeapMap.insert, hpc, ↓reduceIte]; exact hrel.1 p hDp
  · simp only [LkHeapMap.insert, show p ≠ c from fun h => hnotD (h ▸ hDc), ↓reduceIte]
    exact hrel.2.1 p hnotD
  · by_cases hpc : p = c
    · subst p; simp only [LkHeapMap.insert, ↓reduceIte] at hp; cases hp
      exact hrel.2.2 c eo hDc hc ch hch
    · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp; exact hrel.2.2 p obj hDp hp ch hch

private theorem lkDecChildOomPost_agree {D : BitVec 64 → Prop} {H_bg H_c H_all Hq : LkHeapMap}
    {Q : List (BitVec 64)} {c : BitVec 64}
    {Pc Pall : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hrel : HeapAgreeFrame D H_bg H_c H_all)
    (hcD : c = 0#64 ∨ isTaggedScalar c = true ∨ D c)
    (hP : ∀ Hc' Hall' Q' Hq', HeapAgreeFrame D H_bg Hc' Hall' →
      (∀ q ∈ Q', (∀ q0 ∈ Q, D q0) → D q) →
      (∀ q o, Hq' q = some o → (∀ q0 o0, Hq q0 = some o0 → D q0 ∧
        ∀ ch ∈ o0.pay.children, ch = 0#64 ∨ isTaggedScalar ch = true ∨ D ch) →
        D q ∧ ∀ ch ∈ o.pay.children, ch = 0#64 ∨ isTaggedScalar ch = true ∨ D ch) →
      Pc Hc' Q' Hq' → Pall Hall' Q' Hq')
    (h : LkDecChildOomPost H_c Hq LkPersistMap.empty Q c Pc) :
    LkDecChildOomPost H_all Hq LkPersistMap.empty Q c Pall := by
  unfold LkDecChildOomPost at h ⊢
  by_cases hc : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hc] at h ⊢
    exact hP _ _ _ _ hrel (fun q hq hQ => hQ q hq) (fun q o hqo hHq => hHq q o hqo) h
  · rw [ite_eq_right hc] at h ⊢; dsimp only [LkPersistMap.empty] at h ⊢
    have hDc : D c := hcD.elim (fun h0 => (hc (Or.inl h0)).elim)
      (fun h1 => h1.elim (fun hs => (hc (Or.inr hs)).elim) id)
    cases hcMap : H_c c with
    | none => rw [hcMap] at h; exact False.elim h
    | some eo =>
      have hAllC : H_all c = some eo := (hrel.1 c hDc).trans hcMap
      rw [hcMap] at h; rw [hAllC]; dsimp only at h ⊢
      by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
      · rw [ite_eq_left hlast] at h ⊢
        refine ⟨hP _ _ _ _ (heapAgreeFrame_erase hrel hDc)
          (fun q hq hQ => by
            rcases List.mem_append.mp hq with hq' | hq1
            · exact hQ q hq'
            · rw [List.mem_singleton.mp hq1]; exact hDc)
          (fun q o hqo hHq => by
            by_cases hqc : q = c
            · subst q; simp only [LkHeapMap.insert, ↓reduceIte] at hqo; cases hqo
              exact ⟨hDc, hrel.2.2 c eo hDc hcMap⟩
            · simp only [LkHeapMap.insert, hqc, ↓reduceIte] at hqo; exact hHq q o hqo) h.1,
          hP _ _ _ _ (heapAgreeFrame_insert_hdr hrel hDc hcMap)
            (fun q hq hQ => hQ q hq) (fun q o hqo hHq => hHq q o hqo) h.2⟩
      · rw [ite_eq_right hlast] at h ⊢
        have hdecC : H_c.decSharedAt c = H_c.insert c { eo with hdr := lkDecRc1 eo.hdr } := by
          unfold LkHeapMap.decSharedAt; rw [hcMap]
        have hdecA : H_all.decSharedAt c = H_all.insert c { eo with hdr := lkDecRc1 eo.hdr } := by
          unfold LkHeapMap.decSharedAt; rw [hAllC]
        rw [hdecC] at h; rw [hdecA]
        exact hP _ _ _ _ (heapAgreeFrame_insert_hdr hrel hDc hcMap)
          (fun q hq hQ => hQ q hq) (fun q o hqo hHq => hHq q o hqo) h

private theorem lkDecChildrenOomPost_agree {D : BitVec 64 → Prop} {H_bg : LkHeapMap} :
    ∀ (cs : List (BitVec 64)) {H_c H_all Hq : LkHeapMap} {Q : List (BitVec 64)}
      {Pc Pall : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      HeapAgreeFrame D H_bg H_c H_all →
      (∀ c ∈ cs, c = 0#64 ∨ isTaggedScalar c = true ∨ D c) →
      (∀ q ∈ Q, D q) →
      (∀ q o, Hq q = some o → D q ∧
        ∀ ch ∈ o.pay.children, ch = 0#64 ∨ isTaggedScalar ch = true ∨ D ch) →
      (∀ Hc' Hall' Q' Hq', HeapAgreeFrame D H_bg Hc' Hall' →
        (∀ q ∈ Q', D q) →
        (∀ q o, Hq' q = some o → D q ∧
          ∀ ch ∈ o.pay.children, ch = 0#64 ∨ isTaggedScalar ch = true ∨ D ch) →
        Pc Hc' Q' Hq' → Pall Hall' Q' Hq') →
      LkDecChildrenOomPost LkPersistMap.empty H_c Q Hq cs Pc →
      LkDecChildrenOomPost LkPersistMap.empty H_all Q Hq cs Pall
  | [], _, _, _, _, _, _, hrel, _, hQ, hHq, hP, h => hP _ _ _ _ hrel hQ hHq h
  | c :: cs, _, _, _, _, _, _, hrel, hcs, hQ, hHq, hP, h =>
    lkDecChildOomPost_agree hrel (hcs c List.mem_cons_self)
      (fun _ _ _ _ hrel' hQ' hHq' h1 =>
        lkDecChildrenOomPost_agree cs hrel' (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
          (fun q hq => hQ' q hq hQ) (fun q o hqo => hHq' q o hqo hHq) hP h1) h

private theorem lkWorklistDropOomSafe_agree {D : BitVec 64 → Prop} {H_bg : LkHeapMap}
    {PostC PostAll : LkHeapMap → Prop}
    (hPost : ∀ Hc' Hall', HeapAgreeFrame D H_bg Hc' Hall' → PostC Hc' → PostAll Hall') :
    ∀ (steps : Nat) {cur : BitVec 64} {o_cur : LkHeapObj}
      {H_c H_all Hq : LkHeapMap} {Q : List (BitVec 64)},
      HeapAgreeFrame D H_bg H_c H_all →
      (∀ c ∈ o_cur.pay.children, c = 0#64 ∨ isTaggedScalar c = true ∨ D c) →
      (∀ q ∈ Q, D q) →
      (∀ q o, Hq q = some o → D q ∧
        ∀ ch ∈ o.pay.children, ch = 0#64 ∨ isTaggedScalar ch = true ∨ D ch) →
      LkWorklistDropOomSafe LkPersistMap.empty PostC steps cur o_cur H_c Q Hq →
      LkWorklistDropOomSafe LkPersistMap.empty PostAll steps cur o_cur H_all Q Hq
  | 0, _, _, _, _, _, _, hrel, hch, hQ, hHq, h =>
    lkDecChildrenOomPost_agree _ hrel hch hQ hHq
      (fun _ _ _ _ hrel' _ _ ⟨hQ0, hHq0, hp⟩ => ⟨hQ0, hHq0, hPost _ _ hrel' hp⟩) h
  | k + 1, _, _, _, _, _, _, hrel, hch, hQ, hHq, h =>
    lkDecChildrenOomPost_agree _ hrel hch hQ hHq (fun _ _ _ _ hrel' hQ' hHq' h1 => h1.elim
      (fun ⟨hQ0, hHq0, hp⟩ => Or.inl ⟨hQ0, hHq0, hPost _ _ hrel' hp⟩)
      (fun ⟨Q1', nxt, o_nxt, hQeq, hHqNxt, hrec⟩ =>
        Or.inr ⟨Q1', nxt, o_nxt, hQeq, hHqNxt,
          lkWorklistDropOomSafe_agree hPost k hrel'
            (hHq' nxt o_nxt hHqNxt).2
            (fun q hq => hQ' q (by rw [hQeq]; exact List.mem_append_left _ hq))
            (fun q o hqo => by
              by_cases hqn : q = nxt
              · subst hqn; simp [LkHeapMap.erase] at hqo
              · simp only [LkHeapMap.erase, hqn, ↓reduceIte] at hqo; exact hHq' q o hqo)
            hrec⟩)) h

private theorem lkDecChildrenOomPost_scalars_eq :
    ∀ (cs : List (BitVec 64)) {H Q Hq : _} {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      (∀ c ∈ cs, c = 0#64 ∨ isTaggedScalar c = true) →
      LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs P → P H Q Hq
  | [], _, _, _, _, _, h => h
  | c :: cs, H, Q, Hq, P, hsc, h => by
    have hc := hsc c List.mem_cons_self
    have h1 : LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs P := by
      dsimp only [LkDecChildrenOomPost, LkDecChildOomPost] at h
      rcases hc with rfl | hts
      · simpa using h
      · by_cases hc0 : c = 0#64
        · subst hc0; simpa using h
        · simp only [hc0, hts, ↓reduceIte, or_true] at h; exact h
    exact lkDecChildrenOomPost_scalars_eq cs (fun x hx => hsc x (List.mem_cons_of_mem _ hx)) h1

private theorem fresh_leaf_insert_handles {r : BitVec 64} {pay : LkObjPayload}
    (hr0 : r ≠ 0#64) (hrns : isTaggedScalar r = false)
    (hleaf : ∀ c ∈ pay.children, c = 0#64 ∨ isTaggedScalar c = true)
    {S0 : BitVec 64 → Prop} :
    ∀ (hs1 hs2 : List (BitVec 64)) {H0 Hcur : LkHeapMap},
      LkHeapWf H0 → LkHeapNoDanglingH H0 → H0 r = none →
      LkHeapExt H0 Hcur →
      (∃ eo', Hcur r = some eo' ∧ eo'.pay = pay ∧ lkRcGt 0 eo'.hdr.rc) →
      LiveFootprint H0 S0 →
      (∀ x ∈ hs1 ++ hs2, LkLiveObjAtH H0 x) →
      LkHandlesSafe H0 S0 (hs1 ++ hs2) →
      LkHandlesSafe Hcur S0 (hs1 ++ r :: hs2)
  | [], hs2, H0, Hcur, hwf0, hnd0, hfresh, hextCur,
      ⟨eo', hCurR, hpay', hrc0'⟩, hfp0, hhsLive, hhs => by
    intro H' _ _ hext'
    have hext0' : LkHeapExt H0 H' := LkHeapExt.trans hextCur hext'
    obtain ⟨eo'', hR', hpay'', _⟩ := hext'.1 r eo' trivial hCurR
    have hpayR : eo''.pay = pay := hpay''.trans hpay'
    have hR0 : ∀ p, (S0 p ∨ ∃ x ∈ hs2, p = x) → LkLiveObjAtH H0 p := fun p hp =>
      hp.elim (hfp0.2 p) fun ⟨x, hx, hpx⟩ => hpx ▸ hhsLive x hx
    have hNotInR : ¬ HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs2, p = x) r := fun hSr => by
      have hr0' := heapReach_back_of_leOn hnd0 hR0 hext0'.1.to_on hSr
      rcases heapReach_noDangling hnd0 hR0 hr0' with h0 | hsc | ⟨o0, ho0⟩
      · exact hr0 h0
      · rw [hrns] at hsc; cases hsc
      · rw [hfresh] at ho0; cases ho0
    have hDropR : LkDecDropSafe H' (HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs2, p = x)) r := by
      rcases lkRcGt_zero_cases (hext'.2 r eo' eo'' 0 hCurR hR' hrc0') with hrc1'' | hgt1''
      · exact lkDecDropSafe_of_free_leaf hR' hrc1'' (hpayR ▸ hleaf) hNotInR
      · exact Or.inr (Or.inr (Or.inl ⟨eo'', hR', hgt1''⟩))
    refine ⟨hDropR, fun H'' _ _ hst => ?_⟩
    have hext0'' : LkHeapExt H0 H'' := by
      have hnrP : ∀ p o, H0 p = some o → ¬ HeapReach H' (fun q => q = r) p := fun p o ho hrp => by
        rcases heapReach_leaf_only hR' (hpayR ▸ hleaf) hrp with hpr | hp0 | hpsc
        · subst hpr; rw [hfresh] at ho; cases ho
        · exact (hwf0 p o ho).1 hp0
        · rw [(hwf0 p o ho).2] at hpsc; cases hpsc
      refine ⟨fun p o _ ho => ?_, fun p o o'' n ho ho'' hrc => ?_⟩
      · obtain ⟨o', ho', rest⟩ := hext0'.1 p o trivial ho
        exact ⟨o', hst.2.2.1 p o' ho' (hnrP p o ho), rest⟩
      · obtain ⟨o', ho', _⟩ := hext0'.1 p o trivial ho
        have heq := hst.2.2.1 p o' ho' (hnrP p o ho)
        rw [heq] at ho''; cases ho''; exact hext0'.2 p o o'' n ho ho' hrc
    exact lkHandlesSafe_mono_ext hext0'' hhs
  | a :: hs1, hs2, H0, Hcur, hwf0, hnd0, hfresh, hextCur,
      ⟨eo', hCurR, hpay', hrc0'⟩, hfp0, hhsLive, hhs => by
    intro H' hwf' hnd' hext'
    have hext0' : LkHeapExt H0 H' := LkHeapExt.trans hextCur hext'
    obtain ⟨eo'', hR', hpay'', _⟩ := hext'.1 r eo' trivial hCurR
    have hrc0'' : lkRcGt 0 eo''.hdr.rc := hext'.2 r eo' eo'' 0 hCurR hR' hrc0'
    have hpayR : eo''.pay = pay := hpay''.trans hpay'
    let Hclean : LkHeapMap := fun p => match H0 p with | none => none | some _ => H' p
    have hwfC : LkHeapWf Hclean := fun p o hp => by
      dsimp only [Hclean] at hp; cases h0 : H0 p with
      | none => rw [h0] at hp; cases hp
      | some _ => rw [h0] at hp; exact hwf' p o hp
    have hndC : LkHeapNoDanglingH Hclean := fun q o hq c hc => by
      dsimp only [Hclean] at hq; cases h0 : H0 q with
      | none => rw [h0] at hq; cases hq
      | some o0 =>
        rw [h0] at hq; obtain ⟨o', hq', hp', _⟩ := hext0'.1 q o0 trivial h0
        rw [hq'] at hq; cases hq; rw [hp'] at hc
        rcases hnd0 q o0 h0 c hc with rfl | hsc | ⟨oc, hoc⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · obtain ⟨oc', hoc', _⟩ := hext0'.1 c oc trivial hoc
          exact Or.inr (Or.inr ⟨oc', by dsimp only [Hclean]; rw [hoc]; exact hoc'⟩)
    have hext0C : LkHeapExt H0 Hclean :=
      ⟨fun p o _ ho => let ⟨o', hp', rest⟩ := hext0'.1 p o trivial ho
          ⟨o', by dsimp only [Hclean]; rw [ho]; exact hp', rest⟩,
       fun p o o' n ho ho' hrc => by
          dsimp only [Hclean] at ho'; rw [ho] at ho'; exact hext0'.2 p o o' n ho ho' hrc⟩
    have hextC' : LkHeapExt Hclean H' :=
      ⟨fun p o _ ho => by
          dsimp only [Hclean] at ho; cases h0 : H0 p with
          | none => rw [h0] at ho; cases ho
          | some _ => rw [h0] at ho; exact ⟨o, ho, rfl, rfl, rfl, rfl⟩,
       fun p o o' _ ho ho' hrc => by
          dsimp only [Hclean] at ho; cases h0 : H0 p with
          | none => rw [h0] at ho; cases ho
          | some _ => rw [h0] at ho; dsimp only at ho; rw [ho] at ho'; cases ho'; exact hrc⟩
    have h0step := hhs Hclean hwfC hndC hext0C
    have haLive0 : LkLiveObjAtH H0 a := hhsLive a List.mem_cons_self
    have hRestLive0 : ∀ x ∈ hs1 ++ hs2, LkLiveObjAtH H0 x := fun x hx =>
      hhsLive x (List.mem_cons_of_mem a hx)
    have hRRest0 : ∀ p, (S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x) → LkLiveObjAtH H0 p := fun p hp =>
      hp.elim (hfp0.2 p) fun ⟨x, hx, hpx⟩ => hpx ▸ hRestLive0 x hx
    have hRa0 : ∀ p, p = a → LkLiveObjAtH H0 p := fun _ hpa => hpa ▸ haLive0
    have hDropA :
        LkDecDropSafe H' (HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs1 ++ r :: hs2, p = x)) a := by
      rcases h0step.1 with rfl | hsc | ⟨oA, hA, hgtA⟩ | ⟨eoA, steps, hA, hlast, hdrop⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · obtain ⟨oA', hA', _⟩ := hextC'.1 a oA trivial hA
        exact Or.inr (Or.inr (Or.inl ⟨oA', hA', hextC'.2 a oA oA' 1 hA hA' hgtA⟩))
      · have hDa : H0 a ≠ none := fun h0 => by dsimp only [Hclean] at hA; rw [h0] at hA; cases hA
        have hrel0 : HeapAgreeFrame (fun p => H0 p ≠ none) H' Hclean H' := by
          refine ⟨fun p hDp => ?_, fun _ _ => rfl, fun p obj hDp hp c hc => ?_⟩
          · cases h0 : H0 p with
            | none => exact (hDp h0).elim
            | some _ => dsimp only [Hclean]; rw [h0]
          · rcases hndC p obj hp c hc with rfl | hsc | ⟨oc, hoc⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl hsc)
            · refine Or.inr (Or.inr fun h0 => ?_)
              dsimp only [Hclean] at hoc; rw [h0] at hoc; cases hoc
        have hA' : H' a = some eoA := (hrel0.1 a hDa).trans hA
        have haux : ∀ {z}, HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs1 ++ r :: hs2, p = x) z →
            HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x) z ∨
            HeapReach H' (fun p => p = r) z := fun hz => by
          induction hz with
          | root hrt =>
            rcases hrt with h | ⟨x, hx, rfl⟩
            · exact Or.inl (TwoZoneReach.root (Or.inl h))
            · rcases List.mem_append.mp hx with hx1 | hx2
              · exact Or.inl (TwoZoneReach.root (Or.inr ⟨_, List.mem_append_left _ hx1, rfl⟩))
              · rcases List.mem_cons.mp hx2 with rfl | hx2'
                · exact Or.inr (TwoZoneReach.root rfl)
                · exact Or.inl (TwoZoneReach.root (Or.inr ⟨_, List.mem_append_right _ hx2', rfl⟩))
          | step _ hedge ih =>
            rcases ih with h1 | h2
            · exact Or.inl (TwoZoneReach.step h1 hedge)
            · exact Or.inr (TwoZoneReach.step h2 hedge)
        have hPost : ∀ Hc' Hall', HeapAgreeFrame (fun p => H0 p ≠ none) H' Hc' Hall' →
            LkDecStep (HeapReach Hclean (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x)) a Hclean Hc' →
            LkDecStep (HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs1 ++ r :: hs2, p = x)) a H' Hall' :=
          fun Hc' Hall' hrel hstC => by
          refine ⟨fun p o hSp hp => ?_, fun p o0 o' hp0 hp' => ?_,
            fun p obj hp hnr => ?_, fun objA hObjA hgt1 => ?_, fun p obj hp hst => ?_⟩
          · by_cases hDp : H0 p ≠ none
            · have hpC : Hclean p = some o := (hrel0.1 p hDp).symm.trans hp
              have hpNeR : p ≠ r := fun heq => hDp (heq ▸ hfresh)
              have hSpNoR : HeapReach H' (fun q => S0 q ∨ ∃ x ∈ hs1 ++ hs2, q = x) p := by
                rcases haux hSp with h1 | h2
                · exact h1
                · rcases heapReach_leaf_only hR' (hpayR ▸ hleaf) h2 with hpr | hp0 | hpsc
                  · exact (hpNeR hpr).elim
                  · exact ((hwf' p o hp).1 hp0).elim
                  · rw [(hwf' p o hp).2] at hpsc; cases hpsc
              have hSpC := heapReach_fwd_of_leOn hext0C.1.to_on (fun _ h => h)
                (heapReach_back_of_leOn hnd0 hRRest0 hext0'.1.to_on hSpNoR)
              obtain ⟨o', ho', rest⟩ := hstC.1 p o hSpC hpC
              exact ⟨o', (hrel.1 p hDp).trans ho', rest⟩
            · exact ⟨o, (hrel.2.1 p hDp).trans hp, rfl, rfl, rfl, rfl⟩
          · by_cases hDp : H0 p ≠ none
            · exact hstC.2.1 p o0 o' ((hrel0.1 p hDp).symm.trans hp0)
                ((hrel.1 p hDp).symm.trans hp')
            · rw [hrel.2.1 p hDp, hp0] at hp'; cases hp'; rfl
          · by_cases hDp : H0 p ≠ none
            · have hnrC : ¬ HeapReach Hclean (fun q => q = a) p := fun hrC =>
                hnr (heapReach_fwd_of_leOn hextC'.1.to_on (fun _ h => h) hrC)
              exact (hrel.1 p hDp).trans (hstC.2.2.1 p obj ((hrel0.1 p hDp).symm.trans hp) hnrC)
            · exact (hrel.2.1 p hDp).trans hp
          · rw [hA'] at hObjA; cases hObjA
            have hnl := lkRcGt_not_lastRef (Nat.le_refl 1) hgt1; rw [hlast] at hnl; cases hnl
          · by_cases hDp : H0 p ≠ none
            · exact (hrel.1 p hDp).trans (hstC.2.2.2.2 p obj ((hrel0.1 p hDp).symm.trans hp) hst)
            · exact (hrel.2.1 p hDp).trans hp
        exact Or.inr (Or.inr (Or.inr ⟨eoA, steps, hA', hlast,
          lkWorklistDropOomSafe_agree hPost steps (heapAgreeFrame_erase hrel0 hDa)
            (hrel0.2.2 a eoA hDa hA) (fun _ h => nomatch h) (fun _ _ h => by cases h) hdrop⟩))
    refine ⟨hDropA, fun H'' hwf'' hnd'' hst => ?_⟩
    let H''clean : LkHeapMap := fun p => match H0 p with | none => none | some _ => H'' p
    have hwf''C : LkHeapWf H''clean := fun p o hp => by
      dsimp only [H''clean] at hp; cases h0 : H0 p with
      | none => rw [h0] at hp; cases hp
      | some _ => rw [h0] at hp; exact hwf'' p o hp
    have hnd''C : LkHeapNoDanglingH H''clean := fun q o hq c hc => by
      dsimp only [H''clean] at hq; cases h0 : H0 q with
      | none => rw [h0] at hq; cases hq
      | some o0 =>
        rw [h0] at hq
        have hpayEq : o.pay = o0.pay := by
          obtain ⟨o', hq', hp', _⟩ := hext0'.1 q o0 trivial h0
          exact (hst.2.1 q o' o hq' hq).trans hp'
        rw [hpayEq] at hc
        rcases hnd0 q o0 h0 c hc with rfl | hsc | ⟨oc, hoc⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · rcases hnd'' q o hq c (hpayEq.symm ▸ hc) with rfl | hsc | ⟨oc', hoc'⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsc)
          · exact Or.inr (Or.inr ⟨oc', by dsimp only [H''clean]; rw [hoc]; exact hoc'⟩)
    have hstC : LkDecStep (HeapReach Hclean (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x))
        a Hclean H''clean := by
      refine ⟨fun p o hSp hp => ?_, fun p o o' hp hp' => ?_,
        fun p o hp hnr => ?_, fun oA hA hgt1 => ?_, fun p o hp hst0 => ?_⟩
      · dsimp only [Hclean] at hp; cases h0 : H0 p with
        | none => rw [h0] at hp; cases hp
        | some _ =>
          rw [h0] at hp
          have hSp' : HeapReach H' (fun q => S0 q ∨ ∃ x ∈ hs1 ++ r :: hs2, q = x) p :=
            heapReach_fwd_of_leOn hextC'.1.to_on
              (fun q hq => hq.elim Or.inl fun ⟨x, hx, hqx⟩ =>
                Or.inr ⟨x, by
                  rcases List.mem_append.mp hx with hx1 | hx2
                  · exact List.mem_append_left _ hx1
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx2), hqx⟩) hSp
          obtain ⟨o', hp', rest⟩ := hst.1 p o hSp' hp
          exact ⟨o', by dsimp only [H''clean]; rw [h0]; exact hp', rest⟩
      · dsimp only [Hclean] at hp; dsimp only [H''clean] at hp'; cases h0 : H0 p with
        | none => rw [h0] at hp; cases hp
        | some _ => rw [h0] at hp hp'; exact hst.2.1 p o o' hp hp'
      · dsimp only [Hclean] at hp; cases h0 : H0 p with
        | none => rw [h0] at hp; cases hp
        | some _ =>
          rw [h0] at hp
          have hnr' : ¬ HeapReach H' (fun q => q = a) p := fun hr' =>
            hnr (heapReach_fwd_of_leOn hext0C.1.to_on (fun _ h => h)
              (heapReach_back_of_leOn hnd0 hRa0 hext0'.1.to_on hr'))
          dsimp only [H''clean]; rw [h0]; exact hst.2.2.1 p o hp hnr'
      · dsimp only [Hclean] at hA; cases h0 : H0 a with
        | none => rw [h0] at hA; cases hA
        | some _ =>
          rw [h0] at hA
          obtain ⟨hother, oA', hA', hhdr'⟩ := hst.2.2.2.1 oA hA hgt1
          refine ⟨fun p o hne hp => ?_, oA', by dsimp only [H''clean]; rw [h0]; exact hA', hhdr'⟩
          dsimp only [Hclean] at hp; cases h0p : H0 p with
          | none => rw [h0p] at hp; cases hp
          | some _ => rw [h0p] at hp; dsimp only [H''clean]; rw [h0p]; exact hother p o hne hp
      · dsimp only [Hclean] at hp; cases h0 : H0 p with
        | none => rw [h0] at hp; cases hp
        | some _ => rw [h0] at hp; dsimp only [H''clean]; rw [h0]; exact hst.2.2.2.2 p o hp hst0
    have hhs'' := h0step.2 H''clean hwf''C hnd''C hstC
    have hext'' : LkHeapExt H''clean H'' :=
      ⟨fun p o _ ho => by
          dsimp only [H''clean] at ho; cases h0 : H0 p with
          | none => rw [h0] at ho; cases ho
          | some _ => rw [h0] at ho; exact ⟨o, ho, rfl, rfl, rfl, rfl⟩,
       fun p o o' _ ho ho' hrc => by
          dsimp only [H''clean] at ho; cases h0 : H0 p with
          | none => rw [h0] at ho; cases ho
          | some _ => rw [h0] at ho; dsimp only at ho; rw [ho] at ho'; cases ho'; exact hrc⟩
    have hnrR : ¬ HeapReach H' (fun q => q = a) r := fun hr => by
      have hr0' := heapReach_back_of_leOn hnd0 hRa0 hext0'.1.to_on hr
      rcases heapReach_noDangling hnd0 hRa0 hr0' with h0 | hsc | ⟨o0, ho0⟩
      · exact hr0 h0
      · rw [hrns] at hsc; cases hsc
      · rw [hfresh] at ho0; cases ho0
    have hle0''C :
        LkHeapLeOn (HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x)) H0 H''clean :=
      LkHeapLeOn.trans hext0C.1.to_on
        (LkHeapLeOn.anti
          (fun _ hp => heapReach_fwd_of_leOn hext0C.1.to_on (fun _ h => h) hp) hstC.1)
    exact fresh_leaf_insert_handles hr0 hrns hleaf hs1 hs2 hwf''C hnd''C
      (by dsimp only [H''clean]; rw [hfresh]) hext''
      ⟨eo'', hst.2.2.1 r eo'' hR' hnrR, hpayR, hrc0''⟩
      (liveFootprint_mono_on hfp0
        (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hle0''C))
      (fun x hx =>
        lkLiveObjAtH_mono_on hle0''C (TwoZoneReach.root (Or.inr ⟨x, hx, rfl⟩)) (hRestLive0 x hx))
      hhs''

/-- **Fresh Leaf Allocation Realization of `FreshOwnedH`**: ANY fresh `rc = 1#32` leaf object `eo`
inserted at unmapped aligned non-zero non-scalar address `r` satisfies
`FreshOwnedH H0 (H0.insert r eo) S r`. -/
theorem freshOwnedH_of_fresh_leaf {H0 : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    {eo : LkHeapObj}
    (hwf0 : LkHeapWf H0) (hnd0 : LkHeapNoDanglingH H0) (hfpS : LiveFootprint H0 S)
    (hr0 : r ≠ 0#64) (hrns : isTaggedScalar r = false) (hfresh : H0 r = none)
    (hrc1 : eo.hdr.rc = 1#32)
    (hleaf : ∀ c ∈ eo.pay.children, c = 0#64 ∨ isTaggedScalar c = true) :
    FreshOwnedH H0 (H0.insert r eo) S r := by
  have hext : LkHeapExt H0 (H0.insert r eo) := lkHeapExt_of_alloc hfresh
  have hR1 : (H0.insert r eo) r = some eo := by simp [LkHeapMap.insert]
  have hNotS : ¬ S r := fun hSr => by
    rcases hfpS.2 r hSr with h0 | hsc | ⟨o0, ho0⟩
    · exact hr0 h0
    · rw [hrns] at hsc; cases hsc
    · rw [hfresh] at ho0; cases ho0
  have hrc0 : lkRcGt 0 eo.hdr.rc := Or.inl (by rw [hrc1]; exact ⟨by decide, by decide⟩)
  refine ⟨borrowStepH_of_heapExt hext, lkDecDropSafe_of_free_leaf hR1 hrc1 hleaf hNotS,
    fun S0 hs1 hs2 hfp0 _ hhsS hhs => ?_⟩
  exact fresh_leaf_insert_handles hr0 hrns hleaf hs1 hs2 hwf0 hnd0 hfresh hext
    ⟨eo, hR1, rfl, hrc0⟩ hfp0 (fun x hx => hfpS.2 x (hhsS x hx)) hhs

private theorem not_heapReach_unref {H : LkHeapMap} {a o : BitVec 64}
    (hunref : ∀ p op, H p = some op → o ∉ op.pay.children) (hne : a ≠ o) :
    ¬ HeapReach H (fun p => p = a) o := by
  intro hr; generalize hEq : o = z at hr
  induction hr with
  | root hrt => exact hne (hrt.symm.trans hEq.symm)
  | @step u v _ he _ =>
    subst hEq
    rcases he with ⟨_, _, _, ⟨_, _, ⟨op, hop, _, _, hp⟩ | ⟨_, hp, _⟩⟩, hm⟩ |
        ⟨_, ⟨_, _, ⟨op, _, hop, _, hp⟩ | ⟨_, _, _, hp, _⟩⟩, hm⟩
    · exact hunref u op hop (hp ▸ hm)
    · cases hp
    · exact hunref u op hop (hp ▸ hm)
    · cases hp

private def decCleanHeap (H0 H' : LkHeapMap) (o : BitVec 64) (oDec : LkHeapObj) : LkHeapMap :=
  fun p => match H0 p with | none => none | some _ => if p = o then some oDec else H' p

private theorem decCleanHeap_props {H0 H' : LkHeapMap} {o : BitVec 64} {obj0 o' : LkHeapObj}
    (hwf' : LkHeapWf H') (hnd0 : LkHeapNoDanglingH H0)
    (hunref : ∀ p op, H0 p = some op → o ∉ op.pay.children)
    (hext0' : LkHeapExt H0 H') (h0o : H0 o = some obj0) (ho' : H' o = some o')
    (hplus' : ∀ n, lkRcGt n obj0.hdr.rc → lkRcGt (n + 1) o'.hdr.rc) :
    let oDec : LkHeapObj := { o' with hdr := lkDecRc1 o'.hdr }
    let Hclean := decCleanHeap H0 H' o oDec
    LkHeapWf Hclean ∧ LkHeapNoDanglingH Hclean ∧ LkHeapExt H0 Hclean ∧
    (∀ p op, Hclean p = some op → o ∉ op.pay.children) := by
  intro oDec Hclean
  refine ⟨fun p x hx => ?_, fun q x hq c hc => ?_,
    ⟨fun p op _ hp => ?_, fun p op op' n hp hp' hrc => ?_⟩, fun p op hp => ?_⟩
  · dsimp only [Hclean, decCleanHeap] at hx; cases h0 : H0 p with
    | none => rw [h0] at hx; cases hx
    | some _ =>
      rw [h0] at hx; by_cases hpo : p = o
      · subst p; exact hwf' o o' ho'
      · rw [ite_eq_right hpo] at hx; exact hwf' p x hx
  · dsimp only [Hclean, decCleanHeap] at hq; cases h0 : H0 q with
    | none => rw [h0] at hq; cases hq
    | some o0 =>
      rw [h0] at hq
      have hpx : x.pay = o0.pay := by
        obtain ⟨x', hx', hp', _⟩ := hext0'.1 q o0 trivial h0
        by_cases hqo : q = o
        · subst q; rw [ite_eq_left rfl] at hq; cases hq; rw [ho'] at hx'; cases hx'; exact hp'
        · rw [ite_eq_right hqo] at hq; rw [hx'] at hq; cases hq; exact hp'
      rw [hpx] at hc
      rcases hnd0 q o0 h0 c hc with rfl | hsc | ⟨oc, hoc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · by_cases hco : c = o
        · subst c
          exact Or.inr (Or.inr ⟨oDec, by dsimp only [Hclean, decCleanHeap]; rw [h0o]; simp⟩)
        · obtain ⟨oc', hoc', _⟩ := hext0'.1 c oc trivial hoc
          exact Or.inr (Or.inr ⟨oc',
            by dsimp only [Hclean, decCleanHeap]; rw [hoc, ite_eq_right hco]; exact hoc'⟩)
  · by_cases hpo : p = o
    · subst p; rw [h0o] at hp; cases hp
      obtain ⟨_, ho1', hp1, ht1, ho1, hc1⟩ := hext0'.1 o obj0 trivial h0o
      rw [ho'] at ho1'; cases ho1'
      obtain ⟨hd1, hd2, hd3⟩ := lkDecRc1_fields o'.hdr
      exact ⟨oDec, by dsimp only [Hclean, decCleanHeap]; rw [h0o]; simp, hp1,
        by dsimp only [oDec]; rw [hd1, ht1], by dsimp only [oDec]; rw [hd2, ho1],
        by dsimp only [oDec]; rw [hd3, hc1]⟩
    · obtain ⟨op', hop', rest⟩ := hext0'.1 p op trivial hp
      exact ⟨op', by dsimp only [Hclean, decCleanHeap]; rw [hp, ite_eq_right hpo]; exact hop', rest⟩
  · dsimp only [Hclean, decCleanHeap] at hp'; rw [hp] at hp'
    by_cases hpo : p = o
    · subst p; rw [ite_eq_left rfl] at hp'; cases hp'; rw [h0o] at hp; cases hp
      exact lkRcGt_of_decRc1 (hplus' n hrc)
    · rw [ite_eq_right hpo] at hp'; exact hext0'.2 p op op' n hp hp' hrc
  · dsimp only [Hclean, decCleanHeap] at hp; cases h0 : H0 p with
    | none => rw [h0] at hp; cases hp
    | some o0 =>
      rw [h0] at hp; obtain ⟨x', hx', hpx, _⟩ := hext0'.1 p o0 trivial h0
      by_cases hpo : p = o
      · subst p; rw [ite_eq_left rfl] at hp; cases hp; rw [ho'] at hx'; cases hx'
        rw [hpx]; exact hunref o o0 h0
      · rw [ite_eq_right hpo] at hp; rw [hx'] at hp; cases hp; rw [hpx]; exact hunref p o0 h0

private theorem inc_leaf_step_eq {o : BitVec 64} {pay : LkObjPayload}
    (ho0 : o ≠ 0#64) (hons : isTaggedScalar o = false)
    (hleaf : ∀ c ∈ pay.children, c = 0#64 ∨ isTaggedScalar c = true)
    {S0 : BitVec 64 → Prop} {hs1 hs2 : List (BitVec 64)} {H0 H' H'' : LkHeapMap}
    {obj0 o' : LkHeapObj}
    (h0o : H0 o = some obj0) (ho' : H' o = some o') (hpayO' : o'.pay = pay)
    (hgt1' : lkRcGt 1 o'.hdr.rc)
    (hfp0 : LiveFootprint H0 S0) (hRestLive0 : ∀ x ∈ hs1 ++ hs2, LkLiveObjAtH H0 x)
    (hwfC : LkHeapWf (decCleanHeap H0 H' o { o' with hdr := lkDecRc1 o'.hdr }))
    (hndC : LkHeapNoDanglingH (decCleanHeap H0 H' o { o' with hdr := lkDecRc1 o'.hdr }))
    (hext0C : LkHeapExt H0 (decCleanHeap H0 H' o { o' with hdr := lkDecRc1 o'.hdr }))
    (hUnrefC : ∀ p op, decCleanHeap H0 H' o { o' with hdr := lkDecRc1 o'.hdr } p = some op →
      o ∉ op.pay.children)
    (h0step : LkDecDropSafe (decCleanHeap H0 H' o { o' with hdr := lkDecRc1 o'.hdr })
        (HeapReach (decCleanHeap H0 H' o { o' with hdr := lkDecRc1 o'.hdr })
          (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x)) o ∧
      ∀ H2, LkHeapWf H2 → LkHeapNoDanglingH H2 →
        LkDecStep (HeapReach (decCleanHeap H0 H' o { o' with hdr := lkDecRc1 o'.hdr })
          (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x))
          o (decCleanHeap H0 H' o { o' with hdr := lkDecRc1 o'.hdr }) H2 →
        LkHandlesSafe H2 S0 (hs1 ++ hs2))
    (hst : LkDecStep (HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs1 ++ o :: hs2, p = x)) o H' H'')
    (hIH : ∀ {H2 : LkHeapMap}, LkHeapWf H2 → LkHeapNoDanglingH H2 →
      (∀ p op, H2 p = some op → o ∉ op.pay.children) → LkHeapExt H2 H'' →
      (∃ obj2 obj'', H2 o = some obj2 ∧ H'' o = some obj'' ∧
        obj2.pay = pay ∧ obj''.pay = pay ∧ lkRcGt 0 obj2.hdr.rc ∧
        (∀ n, lkRcGt n obj2.hdr.rc → lkRcGt (n + 1) obj''.hdr.rc)) →
      LiveFootprint H2 S0 → (∀ x ∈ hs1 ++ hs2, LkLiveObjAtH H2 x) →
      LkHandlesSafe H2 S0 (hs1 ++ hs2) → LkHandlesSafe H'' S0 (hs1 ++ o :: hs2)) :
    LkHandlesSafe H'' S0 (hs1 ++ o :: hs2) := by
  let oDec : LkHeapObj := { o' with hdr := lkDecRc1 o'.hdr }
  let Hclean := decCleanHeap H0 H' o oDec
  obtain ⟨hother, o'', ho'', hhdr''⟩ := hst.2.2.2.1 o' ho' hgt1'
  have hpay'' : o''.pay = pay := (hst.2.1 o o' o'' ho' ho'').trans hpayO'
  have hCO : Hclean o = some oDec := by dsimp only [Hclean, decCleanHeap]; rw [h0o]; simp
  have hrcDec : lkRcGt 0 oDec.hdr.rc := lkRcGt_of_decRc1 (n := 0) hgt1'
  rcases lkRcGt_zero_cases hrcDec with hrc1 | hgt1Dec
  · have hNotR : ¬ HeapReach Hclean (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x) o := fun hSr => by
      rcases h0step.1 with h0 | hsc | ⟨ox, hox, hgx⟩ | ⟨eo, steps, hox, _, hwl⟩
      · exact ho0 h0
      · rw [hons] at hsc; cases hsc
      · change Hclean o = some ox at hox; rw [hCO] at hox; cases hox
        have hnl := lkRcGt_not_lastRef (Nat.le_refl 1) hgx
        simp [lkRcIsLastRef, hrc1] at hnl
      · change Hclean o = some eo at hox; rw [hCO] at hox; cases hox
        have hstE : LkDecStep (HeapReach Hclean (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x))
            o Hclean (Hclean.erase o) := by
          cases steps with
          | zero => exact (lkDecChildrenOomPost_scalars_eq _ (hpayO' ▸ hleaf) hwl).2.2
          | succ _ =>
            rcases lkDecChildrenOomPost_scalars_eq _ (hpayO' ▸ hleaf) hwl with
              ⟨_, _, hp⟩ | ⟨_, _, _, hq, _⟩
            · exact hp
            · exact False.elim
                (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) hq.symm)
        obtain ⟨_, hoE, _⟩ := hstE.1 o oDec hSr hCO
        simp [LkHeapMap.erase] at hoE
    have hstE := lkDecStep_of_free hCO hrc1 hNotR
    have hwfE : LkHeapWf (Hclean.erase o) := fun p x hx => by
      by_cases hpo : p = o
      · subst hpo; simp [LkHeapMap.erase] at hx
      · simp only [LkHeapMap.erase, hpo, ↓reduceIte] at hx; exact hwfC p x hx
    have hndE : LkHeapNoDanglingH (Hclean.erase o) := fun q x hq c hc => by
      by_cases hqo : q = o
      · subst hqo; simp [LkHeapMap.erase] at hq
      · simp only [LkHeapMap.erase, hqo, ↓reduceIte] at hq
        rcases hndC q x hq c hc with rfl | hsc | ⟨oc, hoc⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · have hco : c ≠ o := fun heq => hUnrefC q x hq (heq ▸ hc)
          exact Or.inr (Or.inr ⟨oc, by simp [LkHeapMap.erase, hco]; exact hoc⟩)
    have hhsE := h0step.2 (Hclean.erase o) hwfE hndE hstE
    have hextE : LkHeapExt (Hclean.erase o) H'' := by
      refine ⟨fun p x _ hp => ?_, fun p x x' _ hp hp' hrc => ?_⟩
      · by_cases hpo : p = o
        · subst hpo; simp [LkHeapMap.erase] at hp
        · simp only [LkHeapMap.erase, hpo, ↓reduceIte] at hp
          dsimp only [Hclean, decCleanHeap] at hp; cases h0 : H0 p with
          | none => rw [h0] at hp; cases hp
          | some _ =>
            rw [h0, ite_eq_right hpo] at hp
            exact ⟨x, hother p x hpo hp, rfl, rfl, rfl, rfl⟩
      · by_cases hpo : p = o
        · subst hpo; simp [LkHeapMap.erase] at hp
        · simp only [LkHeapMap.erase, hpo, ↓reduceIte] at hp
          dsimp only [Hclean, decCleanHeap] at hp; cases h0 : H0 p with
          | none => rw [h0] at hp; cases hp
          | some _ =>
            rw [h0, ite_eq_right hpo] at hp
            have heq := hother p x hpo hp; rw [heq] at hp'; cases hp'; exact hrc
    have hle0E : LkHeapLeOn (HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x))
        H0 (Hclean.erase o) :=
      LkHeapLeOn.trans hext0C.1.to_on
        (LkHeapLeOn.anti (fun _ hp => heapReach_fwd_of_leOn hext0C.1.to_on (fun _ h => h) hp)
          hstE.1)
    exact fresh_leaf_insert_handles ho0 hons hleaf hs1 hs2 hwfE hndE
      (by simp [LkHeapMap.erase]) hextE ⟨o'', ho'', hpay'', hhdr'' ▸ hrcDec⟩
      (liveFootprint_mono_on hfp0
        (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hle0E))
      (fun x hx =>
        lkLiveObjAtH_mono_on hle0E (TwoZoneReach.root (Or.inr ⟨x, hx, rfl⟩)) (hRestLive0 x hx))
      hhsE
  · let oDec2 : LkHeapObj := { oDec with hdr := lkDecRc1 oDec.hdr }
    let Hc2 : LkHeapMap := Hclean.insert o oDec2
    have hstS := lkDecStep_of_shared
      (S := HeapReach Hclean (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x)) hCO hgt1Dec
    have hwf2 : LkHeapWf Hc2 := fun p x hx => by
      by_cases hpo : p = o
      · subst p; exact hwfC o oDec hCO
      · simp only [Hc2, LkHeapMap.insert, hpo, ↓reduceIte] at hx; exact hwfC p x hx
    have hnd2 : LkHeapNoDanglingH Hc2 := fun q x hq c hc => by
      have hqC : ∃ xC, Hclean q = some xC ∧ x.pay = xC.pay := by
        by_cases hqo : q = o
        · subst q; simp only [Hc2, LkHeapMap.insert, ↓reduceIte] at hq; cases hq
          exact ⟨oDec, hCO, rfl⟩
        · simp only [Hc2, LkHeapMap.insert, hqo, ↓reduceIte] at hq; exact ⟨x, hq, rfl⟩
      obtain ⟨xC, hxC, hpx⟩ := hqC; rw [hpx] at hc
      rcases hndC q xC hxC c hc with rfl | hsc | ⟨oc, hoc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · by_cases hco : c = o
        · subst c; exact Or.inr (Or.inr ⟨oDec2, by simp [Hc2, LkHeapMap.insert]⟩)
        · exact Or.inr (Or.inr ⟨oc, by simp [Hc2, LkHeapMap.insert, hco]; exact hoc⟩)
    have hhs2 := h0step.2 Hc2 hwf2 hnd2 hstS
    have hext2 : LkHeapExt Hc2 H'' := by
      refine ⟨fun p x _ hp => ?_, fun p x x' n hp hp' hrc => ?_⟩
      · by_cases hpo : p = o
        · subst p; simp only [Hc2, LkHeapMap.insert, ↓reduceIte] at hp; cases hp
          obtain ⟨hd1, hd2, hd3⟩ := lkDecRc1_fields oDec.hdr
          exact ⟨o'', ho'', hst.2.1 o o' o'' ho' ho'', by rw [hhdr'']; exact hd1.symm,
            by rw [hhdr'']; exact hd2.symm, by rw [hhdr'']; exact hd3.symm⟩
        · simp only [Hc2, LkHeapMap.insert, hpo, ↓reduceIte] at hp
          dsimp only [Hclean, decCleanHeap] at hp; cases h0 : H0 p with
          | none => rw [h0] at hp; cases hp
          | some _ =>
            rw [h0, ite_eq_right hpo] at hp; exact ⟨x, hother p x hpo hp, rfl, rfl, rfl, rfl⟩
      · by_cases hpo : p = o
        · subst p; simp only [Hc2, LkHeapMap.insert, ↓reduceIte] at hp; cases hp
          rw [ho''] at hp'; cases hp'; rw [hhdr'']
          have h1 := lkRcGt_of_decRc1_inv hgt1Dec hrc
          dsimp only [oDec] at h1 ⊢
          exact h1.elim (fun ⟨hlt, hub⟩ => Or.inl ⟨by omega, hub⟩) Or.inr
        · simp only [Hc2, LkHeapMap.insert, hpo, ↓reduceIte] at hp
          dsimp only [Hclean, decCleanHeap] at hp; cases h0 : H0 p with
          | none => rw [h0] at hp; cases hp
          | some _ =>
            rw [h0, ite_eq_right hpo] at hp
            have heq := hother p x hpo hp; rw [heq] at hp'; cases hp'; exact hrc
    have hUnref2 : ∀ p op, Hc2 p = some op → o ∉ op.pay.children := fun p op hp => by
      by_cases hpo : p = o
      · subst p; simp only [Hc2, LkHeapMap.insert, ↓reduceIte] at hp; cases hp
        exact hUnrefC o oDec hCO
      · simp only [Hc2, LkHeapMap.insert, hpo, ↓reduceIte] at hp; exact hUnrefC p op hp
    have hle02 : LkHeapLeOn (HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x)) H0 Hc2 :=
      LkHeapLeOn.trans hext0C.1.to_on
        (LkHeapLeOn.anti (fun _ hp => heapReach_fwd_of_leOn hext0C.1.to_on (fun _ h => h) hp)
          hstS.1)
    exact hIH hwf2 hnd2 hUnref2 hext2
      ⟨oDec2, o'', by simp [Hc2, LkHeapMap.insert], ho'', hpayO', hpay'',
        lkRcGt_of_decRc1 (n := 0) hgt1Dec, fun n hn => hhdr'' ▸ lkRcGt_of_decRc1_inv hgt1Dec hn⟩
      (liveFootprint_mono_on hfp0
        (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hle02))
      (fun x hx =>
        lkLiveObjAtH_mono_on hle02 (TwoZoneReach.root (Or.inr ⟨x, hx, rfl⟩)) (hRestLive0 x hx))
      hhs2

private theorem inc_leaf_insert_handles {o : BitVec 64} {pay : LkObjPayload}
    (ho0 : o ≠ 0#64) (hons : isTaggedScalar o = false)
    (hleaf : ∀ c ∈ pay.children, c = 0#64 ∨ isTaggedScalar c = true)
    {S0 : BitVec 64 → Prop} :
    ∀ (hs1 hs2 : List (BitVec 64)) {H0 Hcur : LkHeapMap},
      LkHeapWf H0 → LkHeapNoDanglingH H0 →
      (∀ p op, H0 p = some op → o ∉ op.pay.children) →
      LkHeapExt H0 Hcur →
      (∃ obj0 obj1, H0 o = some obj0 ∧ Hcur o = some obj1 ∧
        obj0.pay = pay ∧ obj1.pay = pay ∧ lkRcGt 0 obj0.hdr.rc ∧
        (∀ n, lkRcGt n obj0.hdr.rc → lkRcGt (n + 1) obj1.hdr.rc)) →
      LiveFootprint H0 S0 →
      (∀ x ∈ hs1 ++ hs2, LkLiveObjAtH H0 x) →
      LkHandlesSafe H0 S0 (hs1 ++ hs2) →
      LkHandlesSafe Hcur S0 (hs1 ++ o :: hs2)
  | [], hs2, H0, Hcur, _, _, _, hextCur,
      ⟨obj0, obj1, h0o, h1o, _, _, hrc0, hplus⟩, _, _, hhs => by
    intro H' _ _ hext'
    have hext0' : LkHeapExt H0 H' := LkHeapExt.trans hextCur hext'
    obtain ⟨o', ho', hpay', htag', hoth', hcs'⟩ := hext'.1 o obj1 trivial h1o
    have hgt1' : lkRcGt 1 o'.hdr.rc := hext'.2 o obj1 o' 1 h1o ho' (hplus 0 hrc0)
    refine ⟨Or.inr (Or.inr (Or.inl ⟨o', ho', hgt1'⟩)), fun H'' _ _ hst => ?_⟩
    obtain ⟨hother, o'', ho'', hhdr''⟩ := hst.2.2.2.1 o' ho' hgt1'
    have hext0'' : LkHeapExt H0 H'' := by
      refine ⟨fun p op _ hp => ?_, fun p op op'' n hp hp'' hrc => ?_⟩
      · by_cases hpo : p = o
        · subst p; rw [h0o] at hp; cases hp
          obtain ⟨_, ho1', hp1, ht1, ho1, hc1⟩ := hext0'.1 o obj0 trivial h0o
          rw [ho'] at ho1'; cases ho1'
          obtain ⟨hd1, hd2, hd3⟩ := lkDecRc1_fields o'.hdr
          exact ⟨o'', ho'', (hst.2.1 o o' o'' ho' ho'').trans hp1,
            by rw [hhdr'', hd1, ht1], by rw [hhdr'', hd2, ho1], by rw [hhdr'', hd3, hc1]⟩
        · obtain ⟨op', hop', rest⟩ := hext0'.1 p op trivial hp
          exact ⟨op', hother p op' hpo hop', rest⟩
      · by_cases hpo : p = o
        · subst p; rw [h0o] at hp; cases hp; rw [ho''] at hp''; cases hp''
          rw [hhdr'']; exact lkRcGt_of_decRc1 (hext'.2 o obj1 o' (n + 1) h1o ho' (hplus n hrc))
        · obtain ⟨op', hop', _⟩ := hext0'.1 p op trivial hp
          have heq := hother p op' hpo hop'; rw [heq] at hp''; cases hp''
          exact hext0'.2 p op op'' n hp hop' hrc
    exact lkHandlesSafe_mono_ext hext0'' hhs
  | a :: hs1, hs2, H0, Hcur, hwf0, hnd0, hunref, hextCur,
      ⟨obj0, obj1, h0o, h1o, hpay0, hpay1, hrc0, hplus⟩, hfp0, hhsLive, hhs => by
    intro H' hwf' hnd' hext'
    have hext0' : LkHeapExt H0 H' := LkHeapExt.trans hextCur hext'
    obtain ⟨o', ho', hpay', _, _, _⟩ := hext'.1 o obj1 trivial h1o
    have hpayO' : o'.pay = pay := hpay'.trans hpay1
    have hgt1' : lkRcGt 1 o'.hdr.rc := hext'.2 o obj1 o' 1 h1o ho' (hplus 0 hrc0)
    have hplus' : ∀ n, lkRcGt n obj0.hdr.rc → lkRcGt (n + 1) o'.hdr.rc := fun n h =>
      hext'.2 o obj1 o' (n + 1) h1o ho' (hplus n h)
    let oDec : LkHeapObj := { o' with hdr := lkDecRc1 o'.hdr }
    let Hclean := decCleanHeap H0 H' o oDec
    obtain ⟨hwfC, hndC, hext0C, hUnrefC⟩ :=
      decCleanHeap_props hwf' hnd0 hunref hext0' h0o ho' hplus'
    have h0step := hhs Hclean hwfC hndC hext0C
    have hRestLive0 : ∀ x ∈ hs1 ++ hs2, LkLiveObjAtH H0 x := fun x hx =>
      hhsLive x (List.mem_cons_of_mem a hx)
    have hRRest0 : ∀ p, (S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x) → LkLiveObjAtH H0 p := fun p hp =>
      hp.elim (hfp0.2 p) fun ⟨x, hx, hpx⟩ => hpx ▸ hRestLive0 x hx
    by_cases hao : a = o
    · subst hao
      exact ⟨Or.inr (Or.inr (Or.inl ⟨o', ho', hgt1'⟩)), fun H'' _ _ hst =>
        inc_leaf_step_eq ho0 hons hleaf h0o ho' hpayO' hgt1' hfp0 hRestLive0
          hwfC hndC hext0C hUnrefC h0step hst
          (fun hwf2 hnd2 hU2 hext2 hex2 hfp2 hL2 hhs2 =>
            inc_leaf_insert_handles ho0 hons hleaf hs1 hs2 hwf2 hnd2 hU2 hext2 hex2 hfp2 hL2 hhs2)⟩
    · have haLive0 : LkLiveObjAtH H0 a := hhsLive a List.mem_cons_self
      have hRa0 : ∀ p, p = a → LkLiveObjAtH H0 p := fun _ hpa => hpa ▸ haLive0
      have hDropA :
          LkDecDropSafe H' (HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs1 ++ o :: hs2, p = x)) a := by
        rcases h0step.1 with rfl | hsc | ⟨oA, hA, hgtA⟩ | ⟨eoA, steps, hA, hlast, hdrop⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · dsimp only [Hclean, decCleanHeap] at hA; cases h0 : H0 a with
          | none => rw [h0] at hA; cases hA
          | some _ => rw [h0, ite_eq_right hao] at hA; exact Or.inr (Or.inr (Or.inl ⟨oA, hA, hgtA⟩))
        · have hDa : H0 a ≠ none ∧ a ≠ o :=
            ⟨(fun h0 => by dsimp only [Hclean, decCleanHeap] at hA; rw [h0] at hA; cases hA), hao⟩
          have hrel0 : HeapAgreeFrame (fun p => H0 p ≠ none ∧ p ≠ o) H' Hclean H' := by
            refine ⟨fun p ⟨hDp, hne⟩ => ?_, fun _ _ => rfl, fun p obj ⟨_, _⟩ hp c hc => ?_⟩
            · cases h0 : H0 p with
              | none => exact (hDp h0).elim
              | some _ => dsimp only [Hclean, decCleanHeap]; rw [h0, ite_eq_right hne]
            · rcases hndC p obj hp c hc with rfl | hsc | ⟨oc, hoc⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl hsc)
              · refine Or.inr (Or.inr ⟨fun h0 => ?_, fun hco => hUnrefC p obj hp (hco ▸ hc)⟩)
                dsimp only [Hclean, decCleanHeap] at hoc; rw [h0] at hoc; cases hoc
          have hA' : H' a = some eoA := (hrel0.1 a hDa).trans hA
          have haux : ∀ {z}, HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs1 ++ o :: hs2, p = x) z →
              HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x) z ∨
              HeapReach H' (fun p => p = o) z := fun hz => by
            induction hz with
            | root hrt =>
              rcases hrt with h | ⟨x, hx, rfl⟩
              · exact Or.inl (TwoZoneReach.root (Or.inl h))
              · rcases List.mem_append.mp hx with hx1 | hx2
                · exact Or.inl (TwoZoneReach.root (Or.inr ⟨_, List.mem_append_left _ hx1, rfl⟩))
                · rcases List.mem_cons.mp hx2 with rfl | hx2'
                  · exact Or.inr (TwoZoneReach.root rfl)
                  · exact Or.inl (TwoZoneReach.root (Or.inr ⟨_, List.mem_append_right _ hx2', rfl⟩))
            | step _ hedge ih =>
              rcases ih with h1 | h2
              · exact Or.inl (TwoZoneReach.step h1 hedge)
              · exact Or.inr (TwoZoneReach.step h2 hedge)
          have hPost : ∀ Hc' Hall', HeapAgreeFrame (fun p => H0 p ≠ none ∧ p ≠ o) H' Hc' Hall' →
              LkDecStep (HeapReach Hclean (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x)) a Hclean Hc' →
              LkDecStep (HeapReach H' (fun p => S0 p ∨ ∃ x ∈ hs1 ++ o :: hs2, p = x)) a H' Hall' :=
            fun Hc' Hall' hrel hstC => by
            refine ⟨fun p x hSp hp => ?_, fun p o0 ox hp0 hp' => ?_,
              fun p obj hp hnr => ?_, fun objA hObjA hgt1 => ?_, fun p obj hp hst => ?_⟩
            · by_cases hDp : H0 p ≠ none ∧ p ≠ o
              · have hpC : Hclean p = some x := (hrel0.1 p hDp).symm.trans hp
                have hSpNoO : HeapReach H' (fun q => S0 q ∨ ∃ x ∈ hs1 ++ hs2, q = x) p := by
                  rcases haux hSp with h1 | h2
                  · exact h1
                  · rcases heapReach_leaf_only ho' (hpayO' ▸ hleaf) h2 with hpo | hp0 | hpsc
                    · exact (hDp.2 hpo).elim
                    · exact ((hwf' p x hp).1 hp0).elim
                    · rw [(hwf' p x hp).2] at hpsc; cases hpsc
                have hSpC := heapReach_fwd_of_leOn hext0C.1.to_on (fun _ h => h)
                  (heapReach_back_of_leOn hnd0 hRRest0 hext0'.1.to_on hSpNoO)
                obtain ⟨x', hx', rest⟩ := hstC.1 p x hSpC hpC
                exact ⟨x', (hrel.1 p hDp).trans hx', rest⟩
              · exact ⟨x, (hrel.2.1 p hDp).trans hp, rfl, rfl, rfl, rfl⟩
            · by_cases hDp : H0 p ≠ none ∧ p ≠ o
              · exact hstC.2.1 p o0 ox ((hrel0.1 p hDp).symm.trans hp0)
                  ((hrel.1 p hDp).symm.trans hp')
              · rw [hrel.2.1 p hDp, hp0] at hp'; cases hp'; rfl
            · by_cases hDp : H0 p ≠ none ∧ p ≠ o
              · have hnrC : ¬ HeapReach Hclean (fun q => q = a) p := fun hrC =>
                  hnr (heapReach_fwd_of_leOn hext0'.1.to_on (fun _ h => h)
                    (heapReach_back_of_leOn hnd0 hRa0 hext0C.1.to_on hrC))
                exact (hrel.1 p hDp).trans (hstC.2.2.1 p obj ((hrel0.1 p hDp).symm.trans hp) hnrC)
              · exact (hrel.2.1 p hDp).trans hp
            · rw [hA'] at hObjA; cases hObjA
              have hnl := lkRcGt_not_lastRef (Nat.le_refl 1) hgt1; rw [hlast] at hnl; cases hnl
            · by_cases hDp : H0 p ≠ none ∧ p ≠ o
              · exact (hrel.1 p hDp).trans (hstC.2.2.2.2 p obj ((hrel0.1 p hDp).symm.trans hp) hst)
              · exact (hrel.2.1 p hDp).trans hp
          exact Or.inr (Or.inr (Or.inr ⟨eoA, steps, hA', hlast,
            lkWorklistDropOomSafe_agree hPost steps (heapAgreeFrame_erase hrel0 hDa)
              (hrel0.2.2 a eoA hDa hA) (fun _ h => nomatch h) (fun _ _ h => by cases h) hdrop⟩))
      refine ⟨hDropA, fun H'' hwf'' hnd'' hst => ?_⟩
      have hnrO : ¬ HeapReach H' (fun q => q = a) o := fun hr =>
        not_heapReach_unref hunref hao (heapReach_back_of_leOn hnd0 hRa0 hext0'.1.to_on hr)
      have hO'' : H'' o = some o' := hst.2.2.1 o o' ho' hnrO
      let H''clean := decCleanHeap H0 H'' o oDec
      have hwf''C : LkHeapWf H''clean := fun p x hx => by
        dsimp only [H''clean, decCleanHeap] at hx; cases h0 : H0 p with
        | none => rw [h0] at hx; cases hx
        | some _ =>
          rw [h0] at hx; by_cases hpo : p = o
          · subst p; exact hwf'' o o' hO''
          · rw [ite_eq_right hpo] at hx; exact hwf'' p x hx
      have hnd''C : LkHeapNoDanglingH H''clean := fun q x hq c hc => by
        dsimp only [H''clean, decCleanHeap] at hq; cases h0 : H0 q with
        | none => rw [h0] at hq; cases hq
        | some o0 =>
          rw [h0] at hq
          have hpx : x.pay = o0.pay := by
            obtain ⟨x', hx', hp', _⟩ := hext0'.1 q o0 trivial h0
            by_cases hqo : q = o
            · subst hqo; rw [ite_eq_left rfl] at hq; cases hq; rw [ho'] at hx'; cases hx'; exact hp'
            · rw [ite_eq_right hqo] at hq; exact (hst.2.1 q x' x hx' hq).trans hp'
          rw [hpx] at hc
          rcases hnd0 q o0 h0 c hc with rfl | hsc | ⟨oc, hoc⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsc)
          · by_cases hco : c = o
            · subst hco
              exact Or.inr (Or.inr ⟨oDec, by dsimp only [H''clean, decCleanHeap]; rw [h0o]; simp⟩)
            · by_cases hqo : q = o
              · subst hqo; exfalso; rw [h0o] at h0; cases h0
                rcases hleaf c (hpay0 ▸ hc) with rfl | hsc
                · exact (hwf0 0#64 oc hoc).1 rfl
                · rw [(hwf0 _ oc hoc).2] at hsc; cases hsc
              · rw [ite_eq_right hqo] at hq
                rcases hnd'' q x hq c (hpx.symm ▸ hc) with rfl | hsc | ⟨oc', hoc'⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl hsc)
                · exact Or.inr (Or.inr ⟨oc',
                    by dsimp only [H''clean, decCleanHeap]; rw [hoc, ite_eq_right hco]; exact hoc'⟩)
      have hstC : LkDecStep (HeapReach Hclean (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x))
          a Hclean H''clean := by
        refine ⟨fun p x hSp hp => ?_, fun p x x' hp hp' => ?_,
          fun p x hp hnr => ?_, fun oA hA hgt1 => ?_, fun p x hp hst0 => ?_⟩
        · dsimp only [Hclean, decCleanHeap] at hp; cases h0 : H0 p with
          | none => rw [h0] at hp; cases hp
          | some _ =>
            rw [h0] at hp
            by_cases hpo : p = o
            · subst hpo; rw [ite_eq_left rfl] at hp; cases hp
              exact ⟨oDec, by dsimp only [H''clean, decCleanHeap]; rw [h0o]; simp,
                rfl, rfl, rfl, rfl⟩
            · rw [ite_eq_right hpo] at hp
              have hSp' : HeapReach H' (fun q => S0 q ∨ ∃ z ∈ hs1 ++ o :: hs2, q = z) p :=
                heapReach_fwd_of_leOn hext0'.1.to_on
                  (fun q hq => hq.elim Or.inl fun ⟨z, hz, hqz⟩ =>
                    Or.inr ⟨z, by
                      rcases List.mem_append.mp hz with hz1 | hz2
                      · exact List.mem_append_left _ hz1
                      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hz2), hqz⟩)
                  (heapReach_back_of_leOn hnd0 hRRest0 hext0C.1.to_on hSp)
              obtain ⟨x', hx', rest⟩ := hst.1 p x hSp' hp
              exact ⟨x',
                by dsimp only [H''clean, decCleanHeap]; rw [h0, ite_eq_right hpo]; exact hx',
                rest⟩
        · dsimp only [Hclean, H''clean, decCleanHeap] at hp hp'; cases h0 : H0 p with
          | none => rw [h0] at hp; cases hp
          | some _ =>
            rw [h0] at hp hp'
            by_cases hpo : p = o
            · subst hpo; rw [ite_eq_left rfl] at hp hp'; cases hp; cases hp'; rfl
            · rw [ite_eq_right hpo] at hp hp'; exact hst.2.1 p x x' hp hp'
        · dsimp only [Hclean, decCleanHeap] at hp; cases h0 : H0 p with
          | none => rw [h0] at hp; cases hp
          | some _ =>
            rw [h0] at hp
            by_cases hpo : p = o
            · subst hpo; rw [ite_eq_left rfl] at hp; cases hp
              dsimp only [H''clean, decCleanHeap]; rw [h0o]; simp
            · rw [ite_eq_right hpo] at hp
              have hnr' : ¬ HeapReach H' (fun q => q = a) p := fun hr' =>
                hnr (heapReach_fwd_of_leOn hext0C.1.to_on (fun _ h => h)
                  (heapReach_back_of_leOn hnd0 hRa0 hext0'.1.to_on hr'))
              dsimp only [H''clean, decCleanHeap]; rw [h0, ite_eq_right hpo]
              exact hst.2.2.1 p x hp hnr'
        · dsimp only [Hclean, decCleanHeap] at hA; cases h0 : H0 a with
          | none => rw [h0] at hA; cases hA
          | some _ =>
            rw [h0, ite_eq_right hao] at hA
            obtain ⟨hother, oA', hA', hhdr'⟩ := hst.2.2.2.1 oA hA hgt1
            refine ⟨fun p x hne hp => ?_, oA',
              by dsimp only [H''clean, decCleanHeap]; rw [h0, ite_eq_right hao]; exact hA', hhdr'⟩
            dsimp only [Hclean, decCleanHeap] at hp; cases h0p : H0 p with
            | none => rw [h0p] at hp; cases hp
            | some _ =>
              rw [h0p] at hp
              by_cases hpo : p = o
              · subst hpo; rw [ite_eq_left rfl] at hp; cases hp
                dsimp only [H''clean, decCleanHeap]; rw [h0o]; simp
              · rw [ite_eq_right hpo] at hp
                dsimp only [H''clean, decCleanHeap]; rw [h0p, ite_eq_right hpo]
                exact hother p x hne hp
        · dsimp only [Hclean, decCleanHeap] at hp; cases h0 : H0 p with
          | none => rw [h0] at hp; cases hp
          | some _ =>
            rw [h0] at hp
            by_cases hpo : p = o
            · subst hpo; rw [ite_eq_left rfl] at hp; cases hp
              dsimp only [H''clean, decCleanHeap]; rw [h0o]; simp
            · rw [ite_eq_right hpo] at hp
              dsimp only [H''clean, decCleanHeap]; rw [h0, ite_eq_right hpo]
              exact hst.2.2.2.2 p x hp hst0
      have hhs'' := h0step.2 H''clean hwf''C hnd''C hstC
      have hext'' : LkHeapExt H''clean H'' := by
        refine ⟨fun p x _ hp => ?_, fun p x x' n hp hp' hrc => ?_⟩
        · dsimp only [H''clean, decCleanHeap] at hp; cases h0 : H0 p with
          | none => rw [h0] at hp; cases hp
          | some _ =>
            rw [h0] at hp; by_cases hpo : p = o
            · subst hpo; rw [ite_eq_left rfl] at hp; cases hp
              obtain ⟨hd1, hd2, hd3⟩ := lkDecRc1_fields o'.hdr
              exact ⟨o', hO'', rfl, hd1.symm, hd2.symm, hd3.symm⟩
            · rw [ite_eq_right hpo] at hp; exact ⟨x, hp, rfl, rfl, rfl, rfl⟩
        · dsimp only [H''clean, decCleanHeap] at hp; cases h0 : H0 p with
          | none => rw [h0] at hp; cases hp
          | some _ =>
            rw [h0] at hp; by_cases hpo : p = o
            · subst hpo; rw [ite_eq_left rfl] at hp; cases hp; rw [hO''] at hp'; cases hp'
              have h1 := lkRcGt_of_decRc1_inv hgt1' hrc
              exact h1.elim (fun ⟨hlt, hub⟩ => Or.inl ⟨by omega, hub⟩) Or.inr
            · rw [ite_eq_right hpo] at hp; dsimp only at hp; rw [hp] at hp'; cases hp'; exact hrc
      have hUnref'' : ∀ p op, H''clean p = some op → o ∉ op.pay.children := fun p op hp => by
        dsimp only [H''clean, decCleanHeap] at hp; cases h0 : H0 p with
        | none => rw [h0] at hp; cases hp
        | some o0 =>
          rw [h0] at hp; obtain ⟨x', hx', hpx, _⟩ := hext0'.1 p o0 trivial h0
          by_cases hpo : p = o
          · subst p; rw [ite_eq_left rfl] at hp; cases hp; rw [ho'] at hx'; cases hx'
            rw [hpx]; exact hunref o o0 h0
          · rw [ite_eq_right hpo] at hp; rw [(hst.2.1 p x' op hx' hp).trans hpx]
            exact hunref p o0 h0
      have hle0''C : LkHeapLeOn (HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ hs1 ++ hs2, p = x))
          H0 H''clean :=
        LkHeapLeOn.trans hext0C.1.to_on
          (LkHeapLeOn.anti (fun _ hp => heapReach_fwd_of_leOn hext0C.1.to_on (fun _ h => h) hp)
            hstC.1)
      exact inc_leaf_insert_handles ho0 hons hleaf hs1 hs2 hwf''C hnd''C hUnref'' hext''
        ⟨oDec, o', by dsimp only [H''clean, decCleanHeap]; rw [h0o]; simp, hO'', hpayO', hpayO',
          lkRcGt_of_decRc1 (n := 0) hgt1', fun n hn => lkRcGt_of_decRc1_inv hgt1' hn⟩
        (liveFootprint_mono_on hfp0
          (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hle0''C))
        (fun x hx =>
          lkLiveObjAtH_mono_on hle0''C (TwoZoneReach.root (Or.inr ⟨x, hx, rfl⟩)) (hRestLive0 x hx))
        hhs''

/-- **Finite-RC `lk_inc` Realization of `FreshOwnedH` (`freshOwnedH_of_incAtN_rc`)**:
For ANY live unreferenced leaf `o` in a well-formed no-dangling heap `H` with `lkRcGt 0 obj.hdr.rc`
(`rc = 1#32`, `2#32`, `3#32`, ..., or `lkRcStuckSt`), `H.incAtN o 1` satisfies
`FreshOwnedH H (H.incAtN o 1) S o` (closing `SF-D4b`'s `obstruct_freshOwnedH_inc_rc3` and
`obstruct_concreteRcBridge_unsat`!). -/
theorem freshOwnedH_of_incAtN_rc {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    {obj : LkHeapObj}
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H) (hfpS : LiveFootprint H S)
    (ho : H o = some obj) (hrc0 : lkRcGt 0 obj.hdr.rc)
    (hleaf : ∀ c ∈ obj.pay.children, c = 0#64 ∨ isTaggedScalar c = true)
    (hunref : ∀ p op, H p = some op → o ∉ op.pay.children) :
    FreshOwnedH H (H.incAtN o 1) S o := by
  have hext := lkHeapExt_of_incAtN H o
  have hIncO : (H.incAtN o 1) o = some { obj with hdr := lkIncRcN obj.hdr 1 } := by
    simp [LkHeapMap.incAtN, ho, LkHeapMap.insert]
  refine ⟨borrowStepH_of_heapExt hext,
    Or.inr (Or.inr (Or.inl ⟨_, hIncO, lkRcGt_succ_of_incRcN hrc0⟩)),
    fun S0 hs1 hs2 hfp0 _ hhsS hhs => ?_⟩
  exact inc_leaf_insert_handles (hwf o obj ho).1 (hwf o obj ho).2 hleaf hs1 hs2
    hwf hnd hunref hext
    ⟨obj, _, ho, hIncO, rfl, rfl, hrc0, fun _ hn => lkRcGt_succ_of_incRcN hn⟩
    hfp0 (fun x hx => hfpS.2 x (hhsS x hx)) hhs

#assert_std3 lkRcGt_of_incRcN
#assert_std3 lkRcGt_succ_of_incRcN
#assert_std3 lkRcGt_of_decRc1_inv
#assert_std3 lkRcGt_zero_cases
#assert_std3 lkRcGt_not_lastRef
#assert_std3 lkHeapExt_of_incAtN
#assert_std3 lkHandlesSafe_cons_of_incAtN
#assert_std3 lkHandlesSafe_replicate_of_rcGt
#assert_std3 StuckSubgraphH
#assert_std3 stuckSubgraphH_of_leaf
#assert_std3 freshOwnedH_of_incAtN_stuck
#assert_std3 freshOwnedH_of_fresh_leaf
#assert_std3 freshOwnedH_of_incAtN_rc

end

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
