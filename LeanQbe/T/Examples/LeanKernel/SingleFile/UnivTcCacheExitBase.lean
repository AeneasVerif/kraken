/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# TypeChecker Cache-Exit Reverse Bridge & `lk_tc_state_clear_caches` Safety
(`SingleFile/UnivTcCacheExitBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new open hypothesis structures**):

1. **Reverse Cache Bridge (`sfMemSafeCachesWf_to_lkDecodeTc`):**
   Converts any `SfMemSafeCachesWf H R_pin cs` (with `SfCachesSlabRcWf`: power-of-two capacity,
   exact slab `allocCap`, and `sfPsetSlotRc cs.pDefEq.es + sfPsetSlotRc cs.pFail.es ≤ R_pin`) +
   `cs.mem stRaw` + header cells back into `LkDecodeTcStateData` with `sfSafeTcInv`, exact
   `v2TcCacheBufs td = cs.bufLive`, exact bag bound `td.bag p ≤ sfTcCachesMapRc cs p + R_pin p +
   rcUnit ngPfx p`, and spatial `td.mem`.
2. **`lk_tc_state_clear_caches` Total Safety (`v2TcClearCaches_of_ext2` &
   `sfMemSafeCachesWf_clear_caches_safe`):**
   Clears all `7` caches (`5` `LkExprMap`s + `2` `LkExprPairSet`s) directly on `LkTwoZoneExtInv` +
   `v2HeapInv` via `lkDecExtCoreSpec` (`0` leaks, `0` double-free, `XPost := False`), exiting
   cleanly back to `LkDecodeTcStateData` with all slot bags empty. -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCacheExitBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsCoreAlgExprMap Core.ProofsTwoZone
open TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.EngineWpState
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivTcCicEnvWpInv UnivTcCicEnvWpZoneEx UnivTcCicEnvWpCacheBase
open UnivTcCicUnifiedWpBase
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcTotalTermBase
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCacheExitBase leaked arch imports: {arch.toList}"

/-! ## 0. Private Slot, Bag, Region, & Disjoint-Buffer Helpers -/

private theorem mapEntries_eq_slotsMem (base : BitVec 64) (es : List LkExprMapEntryVal) :
    lkExprMapEntriesMem base es =
      lkExprMapSlotsMem base (es.map fun e => ⟨e.key, e.val, e.keyHash, e.state⟩) := by
  induction es generalizing base with
  | nil => rfl
  | cons e tl ih =>
    simp only [List.map_cons, lkExprMapEntriesMem, lkExprMapSlotsMem, ih (base + 24#64)]; rfl

private theorem psetEntries_eq_slotsMem (base : BitVec 64) (es : List LkExprPairEntryVal) :
    lkExprPsetEntriesMem base es =
      lkExprPsetSlotsMem base (es.map fun e => ⟨e.a, e.b, e.ha, e.hb, e.state⟩) := by
  induction es generalizing base with
  | nil => rfl
  | cons e tl ih =>
    simp only [List.map_cons, lkExprPsetEntriesMem, lkExprPsetSlotsMem, ih (base + 32#64)]; rfl

private theorem mapCountUsed_eq_sf (es : List LkExprMapEntryVal) :
    sfExprMapCountUsed (es.map fun e => ⟨e.key, e.val, e.keyHash, e.state⟩) =
      lkExprMapCountUsed es := by
  induction es with
  | nil => rfl
  | cons e tl ih => simp only [List.map_cons, sfExprMapCountUsed, lkExprMapCountUsed, ih]

private theorem psetCountUsed_eq_sf (es : List LkExprPairEntryVal) :
    sfExprPsetCountUsed (es.map fun e => ⟨e.a, e.b, e.ha, e.hb, e.state⟩) =
      lkExprPsetCountUsed es := by
  induction es with
  | nil => rfl
  | cons e tl ih => simp only [List.map_cons, sfExprPsetCountUsed, lkExprPsetCountUsed, ih]

private theorem mapSlotRc_eq_bag (es : List LkExprMapEntryVal) (h01 : SfMapState01 es) :
    bagOfExprMapSlots (es.map fun e => ⟨e.key, e.val, e.keyHash, e.state⟩) = sfMapSlotRc es := by
  funext p
  induction es with
  | nil => rfl
  | cons e tl ih =>
    have he := h01 e List.mem_cons_self
    have htl := ih (fun x hx => h01 x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, bagOfExprMapSlots, sfMapSlotRc]
    rcases he with h0 | h1
    · rw [h0, ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) = 1#32)),
        ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32)), Nat.zero_add, htl]
    · rw [h1, ite_eq_left rfl, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      simp only [bagAdd, bagSingle, rcUnit, htl]
      by_cases hk : p = e.key <;> by_cases hv : p = e.val <;> simp [hk, hv] <;> omega

private theorem psetSlotRc_eq_bag (es : List LkExprPairEntryVal) :
    bagOfExprPsetSlots (es.map fun e => ⟨e.a, e.b, e.ha, e.hb, e.state⟩) = sfPsetSlotRc es := by
  funext p
  induction es with
  | nil => rfl
  | cons e tl ih =>
    simp only [List.map_cons, bagOfExprPsetSlots, sfPsetSlotRc]
    by_cases h1 : e.state = 1#64
    · rw [ite_eq_left h1, ite_eq_left h1]
      simp only [bagAdd, bagSingle, rcUnit, ih]
      by_cases ha : p = e.a <;> by_cases hb : p = e.b <;> simp [ha, hb] <;> omega
    · rw [ite_eq_right h1, ite_eq_right h1, Nat.zero_add, ih]

private theorem ce_buf_disj_ne {p1 p2 : BitVec 64} {c1 c2 : Nat} {P1 P2 R : Mem 64 → Prop}
    {m : Mem 64} (h1 : ∀ m1, P1 m1 → region p1 c1 m1) (h2 : ∀ m2, P2 m2 → region p2 c2 m2)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hm : (P1 ⋆ P2 ⋆ R) m) : p1 ≠ p2 := by
  intro heq; subst heq
  obtain ⟨m1, m23, _, hd12, hm1, hm23⟩ := sep_iff.mp (by fperm hm : (P1 ⋆ (P2 ⋆ R)) m)
  obtain ⟨m2, w, rfl, _, hm2, _⟩ := sep_iff.mp hm23
  have hmem : p1 ∈ m1.inter (m2.union w) :=
    Std.ExtHashMap.mem_inter_iff.mpr ⟨mem_dom_of_region_pos hc1 (h1 m1 hm1),
      Std.ExtHashMap.mem_union_iff.mpr (Or.inl (mem_dom_of_region_pos hc2 (h2 m2 hm2)))⟩
  rw [hd12] at hmem; simp at hmem

private theorem ce_bufLive_all_get {H : LkHeapMap} {R_pin : BitVec 64 → Nat}
    {st : BitVec 64} {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64}
    (hcs : SfMemSafeCachesWf H R_pin cs) (hm : (cs.mem st ⋆ R) m) :
    (cs.mInfer.entries ≠ 0#64 → cs.bufLive cs.mInfer.entries = some cs.mInfer.allocCap) ∧
    (cs.mInferOnly.entries ≠ 0#64 →
      cs.bufLive cs.mInferOnly.entries = some cs.mInferOnly.allocCap) ∧
    (cs.mWhnf.entries ≠ 0#64 → cs.bufLive cs.mWhnf.entries = some cs.mWhnf.allocCap) ∧
    (cs.mWhnfCore.entries ≠ 0#64 → cs.bufLive cs.mWhnfCore.entries = some cs.mWhnfCore.allocCap) ∧
    (cs.mUnfold.entries ≠ 0#64 → cs.bufLive cs.mUnfold.entries = some cs.mUnfold.allocCap) ∧
    (cs.pDefEq.entries ≠ 0#64 → cs.bufLive cs.pDefEq.entries = some cs.pDefEq.allocCap) ∧
    (cs.pFail.entries ≠ 0#64 → cs.bufLive cs.pFail.entries = some cs.pFail.allocCap) := by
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
    · exact ce_buf_disj_ne (fun _ => mapBufFoot_to_region ha hne)
        (fun _ => mapBufFoot_to_region hb h0)
        (ha.2.2.2 hne).2.2.2.2.2 (hb.2.2.2 h0).2.2.2.2.2 hsep
  have mp : ∀ {a : SfMapState} {b : SfPsetState} {Q : Mem 64 → Prop}, a.Wf → b.Wf →
      a.entries ≠ 0#64 → (lkExprMapBufFoot a.entries a.cap a.es a.allocCap ⋆
       lkExprPsetBufFoot b.entries b.cap b.es b.allocCap ⋆ Q) m → a.entries ≠ b.entries := by
    intro a b Q ha hb hne hsep
    by_cases h0 : b.entries = 0#64
    · rw [h0]; exact hne
    · exact ce_buf_disj_ne (fun _ => mapBufFoot_to_region ha hne)
        (fun _ => psetBufFoot_to_region hb h0)
        (ha.2.2.2 hne).2.2.2.2.2 (hb.2.2.2 h0).2.2.2.2.2 hsep
  have pp : ∀ {a b : SfPsetState} {Q : Mem 64 → Prop}, a.Wf → b.Wf → a.entries ≠ 0#64 →
      (lkExprPsetBufFoot a.entries a.cap a.es a.allocCap ⋆
       lkExprPsetBufFoot b.entries b.cap b.es b.allocCap ⋆ Q) m → a.entries ≠ b.entries := by
    intro a b Q ha hb hne hsep
    by_cases h0 : b.entries = 0#64
    · rw [h0]; exact hne
    · exact ce_buf_disj_ne (fun _ => psetBufFoot_to_region ha hne)
        (fun _ => psetBufFoot_to_region hb h0)
        (ha.2.2.2 hne).2.2.2.2.2 (hb.2.2.2 h0).2.2.2.2.2 hsep
  have step : ∀ {A : AllocMap} {p b : BitVec 64} {c : Nat},
      p ≠ b → (if b = 0#64 then A else AllocMap.insert A b c) p = A p := fun {_ _ b _} hne => by
    by_cases h0 : b = 0#64
    · rw [ite_eq_left h0]
    · rw [ite_eq_right h0, AllocMap.insert_ne _ hne]
  have hit : ∀ {A : AllocMap} {b : BitVec 64} {c : Nat},
      b ≠ 0#64 → (if b = 0#64 then A else AllocMap.insert A b c) b = some c := fun hne => by
    rw [ite_eq_right hne, AllocMap.insert_self]
  unfold SfTcCaches.bufLive; dsimp only
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => hit h⟩
  · rw [step (mp w1 w7 h (by fperm hb : (b1 ⋆ b7 ⋆ _) m)),
        step (mp w1 w6 h (by fperm hb : (b1 ⋆ b6 ⋆ _) m)),
        step (mm w1 w5 h (by fperm hb : (b1 ⋆ b5 ⋆ _) m)),
        step (mm w1 w4 h (by fperm hb : (b1 ⋆ b4 ⋆ _) m)),
        step (mm w1 w3 h (by fperm hb : (b1 ⋆ b3 ⋆ _) m)),
        step (mm w1 w2 h (by fperm hb : (b1 ⋆ b2 ⋆ _) m)), hit h]
  · rw [step (mp w2 w7 h (by fperm hb : (b2 ⋆ b7 ⋆ _) m)),
        step (mp w2 w6 h (by fperm hb : (b2 ⋆ b6 ⋆ _) m)),
        step (mm w2 w5 h (by fperm hb : (b2 ⋆ b5 ⋆ _) m)),
        step (mm w2 w4 h (by fperm hb : (b2 ⋆ b4 ⋆ _) m)),
        step (mm w2 w3 h (by fperm hb : (b2 ⋆ b3 ⋆ _) m)), hit h]
  · rw [step (mp w3 w7 h (by fperm hb : (b3 ⋆ b7 ⋆ _) m)),
        step (mp w3 w6 h (by fperm hb : (b3 ⋆ b6 ⋆ _) m)),
        step (mm w3 w5 h (by fperm hb : (b3 ⋆ b5 ⋆ _) m)),
        step (mm w3 w4 h (by fperm hb : (b3 ⋆ b4 ⋆ _) m)), hit h]
  · rw [step (mp w4 w7 h (by fperm hb : (b4 ⋆ b7 ⋆ _) m)),
        step (mp w4 w6 h (by fperm hb : (b4 ⋆ b6 ⋆ _) m)),
        step (mm w4 w5 h (by fperm hb : (b4 ⋆ b5 ⋆ _) m)), hit h]
  · rw [step (mp w5 w7 h (by fperm hb : (b5 ⋆ b7 ⋆ _) m)),
        step (mp w5 w6 h (by fperm hb : (b5 ⋆ b6 ⋆ _) m)), hit h]
  · rw [step (pp w6 w7 h (by fperm hb : (b6 ⋆ b7 ⋆ _) m)), hit h]

private theorem ce_mapSlots_append {es : BitVec 64} {xs ys : List LkExprMapSlot}
    (hfit : xs.length * 24 < 2 ^ 64) :
    lkExprMapSlotsMem es (xs ++ ys) =
      (lkExprMapSlotsMem es xs ⋆
        lkExprMapSlotsMem (es + BitVec.ofNat 64 (xs.length * 24)) ys) := by
  induction xs generalizing es with
  | nil => simp [lkExprMapSlotsMem, emp_sep]
  | cons s tl ih =>
    simp only [List.length_cons] at hfit
    simp only [List.cons_append, List.length_cons, lkExprMapSlotsMem]
    have htl : tl.length * 24 < 2 ^ 64 := by omega
    rw [ih (es := es + 24#64) htl, BitVec.add_assoc]
    have ha : (24#64 : BitVec 64) + BitVec.ofNat 64 (tl.length * 24) =
        BitVec.ofNat 64 ((tl.length + 1) * 24) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (24#64 : BitVec 64).toNat = 24 from rfl]
      rw [Nat.mod_eq_of_lt htl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ha, sep_assoc]

private theorem ce_psetSlots_append {es : BitVec 64} {xs ys : List LkExprPsetSlot}
    (hfit : xs.length * 32 < 2 ^ 64) :
    lkExprPsetSlotsMem es (xs ++ ys) =
      (lkExprPsetSlotsMem es xs ⋆
        lkExprPsetSlotsMem (es + BitVec.ofNat 64 (xs.length * 32)) ys) := by
  induction xs generalizing es with
  | nil => simp [lkExprPsetSlotsMem, emp_sep]
  | cons s tl ih =>
    simp only [List.length_cons] at hfit
    simp only [List.cons_append, List.length_cons, lkExprPsetSlotsMem]
    have htl : tl.length * 32 < 2 ^ 64 := by omega
    rw [ih (es := es + 32#64) htl, BitVec.add_assoc]
    have ha : (32#64 : BitVec 64) + BitVec.ofNat 64 (tl.length * 32) =
        BitVec.ofNat 64 ((tl.length + 1) * 32) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (32#64 : BitVec 64).toNat = 32 from rfl]
      rw [Nat.mod_eq_of_lt htl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ha, sep_assoc]

private theorem ce_bag_cleared_map : ∀ ss : List LkExprMapSlot,
    bagOfExprMapSlots (ss.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s) =
      bagEmpty
  | [] => rfl
  | s :: ss => by
    by_cases h1 : s.st = 1#32
    · simp only [List.map_cons, bagOfExprMapSlots, h1, ↓reduceIte, LkExprMapSlot.empty,
        show (0#32 : BitVec 32) ≠ 1#32 by decide]
      exact ce_bag_cleared_map ss
    · simp only [List.map_cons, bagOfExprMapSlots, h1, ↓reduceIte]; exact ce_bag_cleared_map ss

private theorem ce_bag_cleared_pset : ∀ ss : List LkExprPsetSlot,
    bagOfExprPsetSlots (ss.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s) =
      bagEmpty
  | [] => rfl
  | s :: ss => by
    by_cases h1 : s.st = 1#64
    · simp only [List.map_cons, bagOfExprPsetSlots, h1, ↓reduceIte, LkExprPsetSlot.empty,
        show (0#64 : BitVec 64) ≠ 1#64 by decide]
      exact ce_bag_cleared_pset ss
    · simp only [List.map_cons, bagOfExprPsetSlots, h1, ↓reduceIte]; exact ce_bag_cleared_pset ss

private theorem ce_countUsed_cleared_map : ∀ ss : List LkExprMapSlot,
    sfExprMapCountUsed (ss.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s) = 0
  | [] => rfl
  | s :: ss => by
    by_cases h1 : s.st = 1#32
    · simp only [List.map_cons, sfExprMapCountUsed, h1, ↓reduceIte, LkExprMapSlot.empty,
        show (0#32 : BitVec 32) ≠ 1#32 by decide, Nat.zero_add]
      exact ce_countUsed_cleared_map ss
    · simp only [List.map_cons, sfExprMapCountUsed, h1, ↓reduceIte, Nat.zero_add]
      exact ce_countUsed_cleared_map ss

private theorem ce_countUsed_cleared_pset : ∀ ss : List LkExprPsetSlot,
    sfExprPsetCountUsed (ss.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s) = 0
  | [] => rfl
  | s :: ss => by
    by_cases h1 : s.st = 1#64
    · simp only [List.map_cons, sfExprPsetCountUsed, h1, ↓reduceIte, LkExprPsetSlot.empty,
        show (0#64 : BitVec 64) ≠ 1#64 by decide, Nat.zero_add]
      exact ce_countUsed_cleared_pset ss
    · simp only [List.map_cons, sfExprPsetCountUsed, h1, ↓reduceIte, Nat.zero_add]
      exact ce_countUsed_cleared_pset ss

private theorem ce_inter_empty_of_disj {m1 m2 : Mem 64} (h : ∀ k, k ∈ m1 → k ∉ m2) :
    m1.inter m2 = ∅ := by
  ext k; simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
  by_cases h1 : k ∈ m1
  · have h2 : k ∉ m2 := h k h1
    cases hm1 : m1[k]? with
    | none => simp [h2]
    | some v => simp [h2]
  · simp [ExtHashMap.getElem?_eq_none h1]

private theorem ce_disj_mem {m1 m2 : Mem 64} (hd : m1.inter m2 = ∅) {k : BitVec 64}
    (h1 : k ∈ m1) : k ∉ m2 := fun h2 => by
  have hm : k ∈ m1.inter m2 := ExtHashMap.mem_inter_iff.mpr ⟨h1, h2⟩
  rw [hd] at hm; simp at hm

private theorem ce_extFramed_replace_dom {ext : AllocMap} {P1 P2 F : Mem 64 → Prop}
    (hFr : LkExtFramed ext (P1 ⋆ F))
    (hWit : ∀ m2, P2 m2 → ∃ m1, P1 m1 ∧ ∀ k, k ∈ m1 ↔ k ∈ m2) :
    LkExtFramed ext (P2 ⋆ F) := by
  intro q c hqc m hm
  obtain ⟨m2, mF, hu, hd, hm2, hmF⟩ := sep_iff.mp hm
  obtain ⟨m1, hm1, hdom⟩ := hWit m2 hm2
  have hd1 : m1.inter mF = ∅ := ce_inter_empty_of_disj fun k hk => ce_disj_mem hd ((hdom k).mp hk)
  have hq := hFr q c hqc (m1.union mF) (sep_iff.mpr ⟨m1, mF, rfl, hd1, hm1, hmF⟩)
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq
  exact hq.imp (hdom q).mp id

private theorem ce_region_mem_iff {a : BitVec 64} {n : Nat} {m : Mem 64}
    (hr : region a n m) (k : BitVec 64) :
    k ∈ m ↔ ∃ i < n, k = a + BitVec.ofNat 64 i := by
  obtain ⟨bs, hlen, rfl⟩ := hr
  rw [mem_At_iff, hlen]

private theorem ce_region_disj_step {a : BitVec 64} {n1 n2 : Nat} {m1 m2 : Mem 64}
    (hfit : n1 + n2 < 2 ^ 64) (r1 : region a n1 m1)
    (r2 : region (a + BitVec.ofNat 64 n1) n2 m2) : m1.inter m2 = ∅ :=
  ce_inter_empty_of_disj fun k h1 h2 => by
    obtain ⟨i, hi, rfl⟩ := (ce_region_mem_iff r1 k).mp h1
    obtain ⟨j, hj, heq⟩ := (ce_region_mem_iff r2 _).mp h2
    rw [BitVec.add_assoc] at heq
    have h0 : BitVec.ofNat 64 i = BitVec.ofNat 64 n1 + BitVec.ofNat 64 j := by
      have := congrArg (· - a) heq; bv_omega
    have ht := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n1 + j < 2 ^ 64)] at ht
    omega

private theorem ce_sep_mono_both {P1 P2 Q1 Q2 : Mem 64 → Prop}
    (h1 : ∀ m, P1 m → P2 m) (h2 : ∀ m, Q1 m → Q2 m) {m : Mem 64} (hm : (P1 ⋆ Q1) m) :
    (P2 ⋆ Q2) m :=
  sep_mono h1 (sep_mono_r h2 hm)

private theorem ce_cell64_reg {x v : BitVec 64} {m0 : Mem 64} (hx : cell64 x v m0) :
    region x 8 m0 :=
  ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, hx.symm⟩

private theorem ce_cell32_reg {x : BitVec 64} {v : BitVec 32} {m0 : Mem 64}
    (hx : cell (t := i32) x v m0) : region x 4 m0 :=
  ⟨scalarToBytes i32 v, scalarToBytes_length i32 v, hx.symm⟩

private theorem ce_mapSlot_to_region {a : BitVec 64} {s : LkExprMapSlot} {m : Mem 64}
    (h : s.atPtr a m) : region a 24 m := by
  unfold LkExprMapSlot.atPtr at h
  have h1 := sep_mono (P := cell64 a s.key) (fun _ hx => ce_cell64_reg hx)
    (by fperm h : (cell64 a s.key ⋆ _) m)
  have h2 := sep_mono (P := cell64 (a + 8#64) s.val) (fun _ hx => ce_cell64_reg hx)
    (by fperm h1 : (cell64 (a + 8#64) s.val ⋆ _) m)
  have h3 := sep_mono (P := cell (t := i32) (a + 16#64) s.kh) (fun _ hx => ce_cell32_reg hx)
    (by fperm h2 : (cell (t := i32) (a + 16#64) s.kh ⋆ _) m)
  have h4 := sep_mono (P := cell (t := i32) (a + 20#64) s.st) (fun _ hx => ce_cell32_reg hx)
    (by fperm h3 : (cell (t := i32) (a + 20#64) s.st ⋆ _) m)
  have m1 := sep_mono (P := region (a + 16#64) 4 ⋆ region (a + 20#64) 4)
    (P' := region (a + 16#64) 8)
    (fun _ hx => (region_merge_eq (a := a + 16#64) (n1 := 4) (n2 := 4) (n := 8)
      (by decide) (by decide)) ▸
      (show (region (a + 16#64) 4 ⋆ region (a + 16#64 + 4#64) 4) _ from by
        rw [show a + 16#64 + 4#64 = a + 20#64 by bv_omega]; exact hx))
    (by fperm h4 : ((region (a + 16#64) 4 ⋆ region (a + 20#64) 4) ⋆ _) m)
  have m2 := sep_mono (P := region (a + 8#64) 8 ⋆ region (a + 16#64) 8)
    (P' := region (a + 8#64) 16)
    (fun _ hx => (region_merge_eq (a := a + 8#64) (n1 := 8) (n2 := 8) (n := 16)
      (by decide) (by decide)) ▸
      (show (region (a + 8#64) 8 ⋆ region (a + 8#64 + 8#64) 8) _ from by
        rw [show a + 8#64 + 8#64 = a + 16#64 by bv_omega]; exact hx))
    (by fperm m1 : ((region (a + 8#64) 8 ⋆ region (a + 16#64) 8) ⋆ _) m)
  exact (region_merge_eq (a := a) (n1 := 8) (n2 := 16) (n := 24) (by decide) (by decide)) ▸
    (by fperm m2 : (region a 8 ⋆ region (a + 8#64) 16) m)

private theorem ce_psetSlot_to_region {a : BitVec 64} {s : LkExprPsetSlot} {m : Mem 64}
    (h : s.atPtr a m) : region a 32 m := by
  unfold LkExprPsetSlot.atPtr at h
  have h1 := sep_mono (P := cell64 a s.a) (fun _ hx => ce_cell64_reg hx)
    (by fperm h : (cell64 a s.a ⋆ _) m)
  have h2 := sep_mono (P := cell64 (a + 8#64) s.b) (fun _ hx => ce_cell64_reg hx)
    (by fperm h1 : (cell64 (a + 8#64) s.b ⋆ _) m)
  have h3 := sep_mono (P := cell (t := i32) (a + 16#64) s.ha) (fun _ hx => ce_cell32_reg hx)
    (by fperm h2 : (cell (t := i32) (a + 16#64) s.ha ⋆ _) m)
  have h4 := sep_mono (P := cell (t := i32) (a + 20#64) s.hb) (fun _ hx => ce_cell32_reg hx)
    (by fperm h3 : (cell (t := i32) (a + 20#64) s.hb ⋆ _) m)
  have h5 := sep_mono (P := cell64 (a + 24#64) s.st) (fun _ hx => ce_cell64_reg hx)
    (by fperm h4 : (cell64 (a + 24#64) s.st ⋆ _) m)
  have m0 := sep_mono (P := region (a + 16#64) 4 ⋆ region (a + 20#64) 4)
    (P' := region (a + 16#64) 8)
    (fun _ hx => (region_merge_eq (a := a + 16#64) (n1 := 4) (n2 := 4) (n := 8)
      (by decide) (by decide)) ▸
      (show (region (a + 16#64) 4 ⋆ region (a + 16#64 + 4#64) 4) _ from by
        rw [show a + 16#64 + 4#64 = a + 20#64 by bv_omega]; exact hx))
    (by fperm h5 : ((region (a + 16#64) 4 ⋆ region (a + 20#64) 4) ⋆ _) m)
  have m1 := sep_mono (P := region (a + 16#64) 8 ⋆ region (a + 24#64) 8)
    (P' := region (a + 16#64) 16)
    (fun _ hx => (region_merge_eq (a := a + 16#64) (n1 := 8) (n2 := 8) (n := 16)
      (by decide) (by decide)) ▸
      (show (region (a + 16#64) 8 ⋆ region (a + 16#64 + 8#64) 8) _ from by
        rw [show a + 16#64 + 8#64 = a + 24#64 by bv_omega]; exact hx))
    (by fperm m0 : ((region (a + 16#64) 8 ⋆ region (a + 24#64) 8) ⋆ _) m)
  have m2 := sep_mono (P := region (a + 8#64) 8 ⋆ region (a + 16#64) 16)
    (P' := region (a + 8#64) 24)
    (fun _ hx => (region_merge_eq (a := a + 8#64) (n1 := 8) (n2 := 16) (n := 24)
      (by decide) (by decide)) ▸
      (show (region (a + 8#64) 8 ⋆ region (a + 8#64 + 8#64) 16) _ from by
        rw [show a + 8#64 + 8#64 = a + 16#64 by bv_omega]; exact hx))
    (by fperm m1 : ((region (a + 8#64) 8 ⋆ region (a + 16#64) 16) ⋆ _) m)
  exact (region_merge_eq (a := a) (n1 := 8) (n2 := 24) (n := 32) (by decide) (by decide)) ▸
    (by fperm m2 : (region a 8 ⋆ region (a + 8#64) 24) m)

private theorem ce_at_append_sep {bs1 bs2 : List UInt8} {a : BitVec 64}
    (hfit : bs1.length + bs2.length < 2 ^ 64) :
    (Eq (bs1.At a) ⋆ Eq (bs2.At (a + BitVec.ofNat 64 bs1.length))) ((bs1 ++ bs2).At a) := by
  have hd := ce_region_disj_step (a := a) (n1 := bs1.length) (n2 := bs2.length) hfit
    ⟨bs1, rfl, rfl⟩ ⟨bs2, rfl, rfl⟩
  have hu : (bs1.At a).union (bs2.At (a + BitVec.ofNat 64 bs1.length)) = (bs1 ++ bs2).At a :=
    (List.At_append bs1 bs2 a (by omega)).symm
  exact sep_iff.mpr ⟨_, _, hu, hd, rfl, rfl⟩

private theorem ce_mkMapSlots_bytes : ∀ (a : BitVec 64) (ss : List LkExprMapSlot),
    ss.length * 24 < 2 ^ 64 →
    ∃ mS, lkExprMapSlotsMem a ss mS ∧ region a (ss.length * 24) mS
  | _, [], _ => ⟨∅, emp_iff.mpr rfl, by simp [region_zero, emp_iff]⟩
  | a, s :: tl, hlt => by
    simp only [List.length_cons] at hlt
    obtain ⟨mT, hmT, hrT⟩ := ce_mkMapSlots_bytes (a + 24#64) tl (by omega)
    let b1 := Int.toBytes 8 s.key.toInt; let b2 := Int.toBytes 8 s.val.toInt
    let b3 := scalarToBytes i32 s.kh; let b4 := scalarToBytes i32 s.st
    have h1 : b1.length = 8 := Int.toBytes_length 8 _
    have h2 : b2.length = 8 := Int.toBytes_length 8 _
    have h3 : b3.length = 4 := scalarToBytes_length i32 _
    have h4 : b4.length = 4 := scalarToBytes_length i32 _
    let bs := ((b1 ++ b2) ++ b3) ++ b4
    have hRegS : region a 24 (bs.At a) := ⟨bs, by simp [bs, h1, h2, h3, h4], rfl⟩
    have hAtS : s.atPtr a (bs.At a) := by
      have s1 := ce_at_append_sep (bs1 := b1) (bs2 := b2) (a := a) (by omega)
      have s2 := ce_at_append_sep (bs1 := b1 ++ b2) (bs2 := b3) (a := a) (by simp [h1, h2, h3])
      have s3 := ce_at_append_sep (bs1 := (b1 ++ b2) ++ b3) (bs2 := b4) (a := a)
        (by simp [h1, h2, h3, h4])
      have c2 := sep_mono (fun _ h => h ▸ s1) s2
      have c3 := sep_mono (fun _ h => h ▸ c2) s3
      simp only [List.length_append, h1, h2, h3] at c3
      unfold LkExprMapSlot.atPtr cell64 cell
      change (Eq (b1.At a) ⋆ Eq (b2.At (a + 8#64)) ⋆ Eq (b3.At (a + 16#64)) ⋆
        Eq (b4.At (a + 20#64))) (bs.At a)
      dsimp only [bs]; fperm c3
    have hD : (bs.At a).inter mT = ∅ :=
      ce_region_disj_step (n1 := 24) (n2 := tl.length * 24) (by omega) hRegS hrT
    refine ⟨(bs.At a).union mT, sep_iff.mpr ⟨bs.At a, mT, rfl, hD, hAtS, hmT⟩, ?_⟩
    simp only [List.length_cons]
    exact (region_merge_eq (a := a) (n1 := 24) (n2 := tl.length * 24) (n := (tl.length + 1) * 24)
      (by omega) (by omega)) ▸ sep_iff.mpr ⟨bs.At a, mT, rfl, hD, hRegS, hrT⟩

private theorem ce_mkPsetSlots_bytes : ∀ (a : BitVec 64) (ss : List LkExprPsetSlot),
    ss.length * 32 < 2 ^ 64 →
    ∃ mS, lkExprPsetSlotsMem a ss mS ∧ region a (ss.length * 32) mS
  | _, [], _ => ⟨∅, emp_iff.mpr rfl, by simp [region_zero, emp_iff]⟩
  | a, s :: tl, hlt => by
    simp only [List.length_cons] at hlt
    obtain ⟨mT, hmT, hrT⟩ := ce_mkPsetSlots_bytes (a + 32#64) tl (by omega)
    let b1 := Int.toBytes 8 s.a.toInt; let b2 := Int.toBytes 8 s.b.toInt
    let b3 := scalarToBytes i32 s.ha; let b4 := scalarToBytes i32 s.hb
    let b5 := Int.toBytes 8 s.st.toInt
    have h1 : b1.length = 8 := Int.toBytes_length 8 _
    have h2 : b2.length = 8 := Int.toBytes_length 8 _
    have h3 : b3.length = 4 := scalarToBytes_length i32 _
    have h4 : b4.length = 4 := scalarToBytes_length i32 _
    have h5 : b5.length = 8 := Int.toBytes_length 8 _
    let bs := (((b1 ++ b2) ++ b3) ++ b4) ++ b5
    have hRegS : region a 32 (bs.At a) := ⟨bs, by simp [bs, h1, h2, h3, h4, h5], rfl⟩
    have hAtS : s.atPtr a (bs.At a) := by
      have s1 := ce_at_append_sep (bs1 := b1) (bs2 := b2) (a := a) (by omega)
      have s2 := ce_at_append_sep (bs1 := b1 ++ b2) (bs2 := b3) (a := a) (by simp [h1, h2, h3])
      have s3 := ce_at_append_sep (bs1 := (b1 ++ b2) ++ b3) (bs2 := b4) (a := a)
        (by simp [h1, h2, h3, h4])
      have s4 := ce_at_append_sep (bs1 := ((b1 ++ b2) ++ b3) ++ b4) (bs2 := b5) (a := a)
        (by simp [h1, h2, h3, h4, h5])
      have c2 := sep_mono (fun _ h => h ▸ s1) s2
      have c3 := sep_mono (fun _ h => h ▸ c2) s3
      have c4 := sep_mono (fun _ h => h ▸ c3) s4
      simp only [List.length_append, h1, h2, h3, h4] at c4
      unfold LkExprPsetSlot.atPtr cell64 cell
      change (Eq (b1.At a) ⋆ Eq (b2.At (a + 8#64)) ⋆ Eq (b3.At (a + 16#64)) ⋆
        Eq (b4.At (a + 20#64)) ⋆ Eq (b5.At (a + 24#64))) (bs.At a)
      dsimp only [bs]; fperm c4
    have hD : (bs.At a).inter mT = ∅ :=
      ce_region_disj_step (n1 := 32) (n2 := tl.length * 32) (by omega) hRegS hrT
    refine ⟨(bs.At a).union mT, sep_iff.mpr ⟨bs.At a, mT, rfl, hD, hAtS, hmT⟩, ?_⟩
    simp only [List.length_cons]
    exact (region_merge_eq (a := a) (n1 := 32) (n2 := tl.length * 32) (n := (tl.length + 1) * 32)
      (by omega) (by omega)) ▸ sep_iff.mpr ⟨bs.At a, mT, rfl, hD, hRegS, hrT⟩

private theorem ce_mkHdr24_bytes (p e c l : BitVec 64) :
    ∃ mH, (cell64 p e ⋆ cell64 (p + 8#64) c ⋆ cell64 (p + 16#64) l) mH ∧ region p 24 mH := by
  let b1 := Int.toBytes 8 e.toInt; let b2 := Int.toBytes 8 c.toInt; let b3 := Int.toBytes 8 l.toInt
  have h1 : b1.length = 8 := Int.toBytes_length 8 _
  have h2 : b2.length = 8 := Int.toBytes_length 8 _
  have h3 : b3.length = 8 := Int.toBytes_length 8 _
  let bs := (b1 ++ b2) ++ b3
  refine ⟨bs.At p, ?_, ⟨bs, by simp [bs, h1, h2, h3], rfl⟩⟩
  have s1 := ce_at_append_sep (bs1 := b1) (bs2 := b2) (a := p) (by omega)
  have s2 := ce_at_append_sep (bs1 := b1 ++ b2) (bs2 := b3) (a := p) (by simp [h1, h2, h3])
  have c2 := sep_mono (fun _ h => h ▸ s1) s2
  simp only [List.length_append, h1, h2] at c2
  unfold cell64; dsimp only [bs]; fperm c2

private theorem ce_hdr24_to_region {p e c l : BitVec 64} {m : Mem 64}
    (h : (cell64 p e ⋆ cell64 (p + 8#64) c ⋆ cell64 (p + 16#64) l) m) : region p 24 m := by
  have h1 := sep_mono (P := cell64 p e) (fun _ hx => ce_cell64_reg hx)
    (by fperm h : (cell64 p e ⋆ _) m)
  have h2 := sep_mono (P := cell64 (p + 8#64) c) (fun _ hx => ce_cell64_reg hx)
    (by fperm h1 : (cell64 (p + 8#64) c ⋆ _) m)
  have h3 := sep_mono (P := cell64 (p + 16#64) l) (fun _ hx => ce_cell64_reg hx)
    (by fperm h2 : (cell64 (p + 16#64) l ⋆ _) m)
  have m2 := sep_mono (P := region (p + 8#64) 8 ⋆ region (p + 16#64) 8)
    (P' := region (p + 8#64) 16)
    (fun _ hx => (region_merge_eq (a := p + 8#64) (n1 := 8) (n2 := 8) (n := 16)
      (by decide) (by decide)) ▸
      (show (region (p + 8#64) 8 ⋆ region (p + 8#64 + 8#64) 8) _ from by
        rw [show p + 8#64 + 8#64 = p + 16#64 by bv_omega]; exact hx))
    (by fperm h3 : ((region (p + 8#64) 8 ⋆ region (p + 16#64) 8) ⋆ _) m)
  exact (region_merge_eq (a := p) (n1 := 8) (n2 := 16) (n := 24) (by decide) (by decide)) ▸
    (by fperm m2 : (region p 8 ⋆ region (p + 8#64) 16) m)

private theorem ce_disj_of_sameReg {a b : BitVec 64} {na nb : Nat}
    {m1 m2 m1' m2' : Mem 64} (hd : m1.inter m2 = ∅)
    (r1 : region a na m1) (r2 : region b nb m2)
    (r1' : region a na m1') (r2' : region b nb m2') :
    m1'.inter m2' = ∅ :=
  ce_inter_empty_of_disj fun k hk hk2' =>
    ce_disj_mem hd ((ce_region_mem_iff r1 k).mpr ((ce_region_mem_iff r1' k).mp hk))
      ((ce_region_mem_iff r2 k).mpr ((ce_region_mem_iff r2' k).mp hk2'))

public section

/-- Every external buffer recorded in `LkTwoZoneExtInv` satisfies `16 ≤ c ∧ p.toNat + c < 2^64`. -/
theorem ce_ext_some_bounds {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {mZ : Mem 64} (hmZ : LkTwoZoneExtInv rt H LkPersistMap.empty ext mZ)
    {p : BitVec 64} {c : Nat} (hp : ext p = some c) :
    16 ≤ c ∧ p.toNat + c < 2 ^ 64 := by
  have hRegs : ∀ {rs : List RegionEntry} {mR : Mem 64},
      regionsMem rs mR → multiLive rs p = some c → 16 ≤ c ∧ p.toNat + c < 2 ^ 64 := by
    intro rs; induction rs with
    | nil => intro _ _ h; simp [multiLive, AllocMap.empty] at h
    | cons r tl ih =>
      intro mR hmR hL
      obtain ⟨mr, mtl, _, _, hmr, hmtl⟩ := sep_iff.mp hmR
      unfold multiLive at hL
      cases hrl : r.live p with
      | some c' =>
        rw [hrl] at hL; cases hL
        rcases hmr with ⟨hst, hawf, hliveEq, _⟩
        rw [← hliveEq] at hrl
        have hb := LeanQbe.T.Std.Alloc.Proofs.Lib.liveAt_some_bounds hawf.1 hrl
        exact ⟨hb.2.2.1, hb.2.2.2.2⟩
      | none => rw [hrl] at hL; exact ih hmtl hL
  obtain ⟨_, hmCore⟩ := hmZ
  obtain ⟨mC, _, _, _, hCore, _⟩ := sep_iff.mp hmCore
  rcases hCore with ⟨regs, live, rm, addrs, dsRest, dsCapBytes,
    _, _, _, _, _, _, _, _, _, _, _, hExtLive, _, _, hmC⟩
  have hLiveP : live p = some c := hExtLive p c hp
  obtain ⟨mMH, _, _, _, hmMH, _⟩ := sep_iff.mp (by fperm hmC : (MultiHeapInv rt regs live ⋆ _) mC)
  rcases hmMH with ⟨st, _, rfl, rfl, hmSt⟩
  obtain ⟨mRegs, _, _, _, hmRegs, _⟩ :=
    sep_iff.mp (by unfold mheapMem at hmSt; fperm hmSt : (regionsMem st.regs ⋆ _) mMH)
  exact hRegs hmRegs hLiveP

/-- Convert a contiguous list of `LkExprMapSlot` cells into a raw `region`. -/
theorem ce_mapSlots_to_region {es : BitVec 64} :
    ∀ (ss : List LkExprMapSlot) {m : Mem 64}, ss.length * 24 < 2 ^ 64 →
      lkExprMapSlotsMem es ss m → region es (ss.length * 24) m
  | [], _, _, hm => by simp [lkExprMapSlotsMem, region_zero] at hm ⊢; exact hm
  | _ :: tl, _, hlt, hm => by
    simp only [List.length_cons] at hlt
    simp only [List.length_cons, lkExprMapSlotsMem] at hm ⊢
    have hTail := ce_sep_mono_both (fun _ hx => ce_mapSlot_to_region hx)
      (fun _ hx => ce_mapSlots_to_region tl (by omega) hx) hm
    exact (region_merge_eq (a := es) (n1 := 24) (n2 := tl.length * 24) (n := (tl.length + 1) * 24)
      (by omega) (by omega)) ▸ hTail

/-- Convert a contiguous list of `LkExprPsetSlot` cells into a raw `region`. -/
theorem ce_psetSlots_to_region {es : BitVec 64} :
    ∀ (ss : List LkExprPsetSlot) {m : Mem 64}, ss.length * 32 < 2 ^ 64 →
      lkExprPsetSlotsMem es ss m → region es (ss.length * 32) m
  | [], _, _, hm => by simp [lkExprPsetSlotsMem, region_zero] at hm ⊢; exact hm
  | _ :: tl, _, hlt, hm => by
    simp only [List.length_cons] at hlt
    simp only [List.length_cons, lkExprPsetSlotsMem] at hm ⊢
    have hTail := ce_sep_mono_both (fun _ hx => ce_psetSlot_to_region hx)
      (fun _ hx => ce_psetSlots_to_region tl (by omega) hx) hm
    exact (region_merge_eq (a := es) (n1 := 32) (n2 := tl.length * 32) (n := (tl.length + 1) * 32)
      (by omega) (by omega)) ▸ hTail

/-- Separating union framing for two `AllocMap`s. -/
theorem ce_extFramed_union {A B : AllocMap} {P Q : Mem 64 → Prop}
    (hA : LkExtFramed A P) (hB : LkExtFramed B Q) :
    LkExtFramed (allocMapUnion A B) (P ⋆ Q) := by
  intro q c hqc m hm
  unfold allocMapUnion at hqc
  cases ha : A q with
  | some c1 =>
    rw [ha] at hqc; cases hqc
    obtain ⟨m1, m2, rfl, _, h1, _⟩ := sep_iff.mp hm
    exact ExtHashMap.mem_union_iff.mpr (Or.inl (hA q c ha m1 h1))
  | none =>
    rw [ha] at hqc
    obtain ⟨m1, m2, rfl, _, _, h2⟩ := sep_iff.mp hm
    exact ExtHashMap.mem_union_iff.mpr (Or.inr (hB q c hqc m2 h2))

/-- Singleton buffer `LkExtFramed` for an `LkDecodeExprMapData`. -/
theorem ce_mapData_extFramed {H : LkHeapMap} {ext : AllocMap} {mp : BitVec 64}
    {d : LkDecodeExprMapData} (hInv : sfSafeExprMapInv (H, ext) d) :
    let B : AllocMap := if d.es = 0#64 then AllocMap.empty
      else match d.tokEs with
        | some c => AllocMap.insert AllocMap.empty d.es c
        | none => AllocMap.empty
    LkExtFramed B (d.mem (H, ext) mp) := by
  intro B q c hqc m hm; dsimp only [B] at hqc
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hqc; simp [AllocMap.empty] at hqc
  · rw [ite_eq_right hes] at hqc
    obtain ⟨hcapPos, _, hcapLt, _, _, htok, hslen, _⟩ := hInv.2 hes
    rw [htok] at hqc
    have hq : q = d.es := by
      by_cases hqe : q = d.es
      · exact hqe
      · simp [AllocMap.insert, hqe, AllocMap.empty] at hqc
    subst hq
    unfold LkDecodeExprMapData.mem at hm; rw [ite_eq_right hes, htok] at hm
    have hReg := sep_mono (fun _ hx => ce_mapSlots_to_region d.slots (by omega) hx)
      (by fperm hm.2.2.2 : (lkExprMapSlotsMem d.es d.slots ⋆ _) m)
    rw [hslen] at hReg
    exact sep_mem_of_left hReg (fun _ hr => mem_dom_of_region_pos (by omega) hr)

/-- Singleton buffer `LkExtFramed` for an `LkDecodeExprPsetData`. -/
theorem ce_psetData_extFramed {H : LkHeapMap} {ext : AllocMap} {sp : BitVec 64}
    {d : LkDecodeExprPsetData} (hInv : sfSafeExprPsetInv (H, ext) d) :
    let B : AllocMap := if d.es = 0#64 then AllocMap.empty
      else match d.tokEs with
        | some c => AllocMap.insert AllocMap.empty d.es c
        | none => AllocMap.empty
    LkExtFramed B (d.mem (H, ext) sp) := by
  intro B q c hqc m hm; dsimp only [B] at hqc
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hqc; simp [AllocMap.empty] at hqc
  · rw [ite_eq_right hes] at hqc
    obtain ⟨hcapPos, _, hcapLt, _, _, htok, hslen, _⟩ := hInv.2 hes
    rw [htok] at hqc
    have hq : q = d.es := by
      by_cases hqe : q = d.es
      · exact hqe
      · simp [AllocMap.insert, hqe, AllocMap.empty] at hqc
    subst hq
    unfold LkDecodeExprPsetData.mem at hm; rw [ite_eq_right hes, htok] at hm
    have hReg := sep_mono (fun _ hx => ce_psetSlots_to_region d.slots (by omega) hx)
      (by fperm hm.2.2.2 : (lkExprPsetSlotsMem d.es d.slots ⋆ _) m)
    rw [hslen] at hReg
    exact sep_mem_of_left hReg (fun _ hr => mem_dom_of_region_pos (by omega) hr)

/-! ## 1. Reverse Bridge (`SfMemSafeCachesWf` → `LkDecodeTcStateData`) -/

/-- Convert one `SfMapState` back into `LkDecodeExprMapData`. -/
@[expose] def sfMapToLkDecodeMap (ms : SfMapState) : LkDecodeExprMapData :=
  { es := ms.entries, cap := ms.cap, len := ms.len,
    slots := ms.es.map fun e => ⟨e.key, e.val, e.keyHash, e.state⟩,
    tokEs := if ms.entries = 0#64 then none else some ms.allocCap }

/-- Convert one `SfPsetState` back into `LkDecodeExprPsetData`. -/
@[expose] def sfPsetToLkDecodePset (ps : SfPsetState) : LkDecodeExprPsetData :=
  { es := ps.entries, cap := ps.cap, len := ps.len,
    slots := ps.es.map fun e => ⟨e.a, e.b, e.ha, e.hb, e.state⟩,
    tokEs := if ps.entries = 0#64 then none else some ps.allocCap }

/-- Convert all `7` caches of `SfTcCaches` + `(ngPfx, ngIdx, envVer)` back into
`LkDecodeTcStateData`. -/
@[expose] def sfCachesToLkDecodeTc (cs : SfTcCaches)
    (ngPfx ngIdx envVer : BitVec 64) : LkDecodeTcStateData :=
  { ngPfx := ngPfx, ngIdx := ngIdx, envVer := envVer,
    c0 := sfMapToLkDecodeMap cs.mInfer, c1 := sfMapToLkDecodeMap cs.mInferOnly,
    c2 := sfMapToLkDecodeMap cs.mWhnf, c3 := sfMapToLkDecodeMap cs.mWhnfCore,
    c4 := sfMapToLkDecodeMap cs.mUnfold, s0 := sfPsetToLkDecodePset cs.pDefEq,
    s1 := sfPsetToLkDecodePset cs.pFail }

/-- Exact reverse bridge for one `LkExprMap`: `SfMapState.Wf` + `SfMapState01` + `SfMapSemOk` +
`SfMapSlabWf` → `sfSafeExprMapInv`, `LkDecodeExprMapData.mem`, and exact bag equality! -/
theorem sfMapState_to_sfSafeExprMapInv {H : LkHeapMap} {ext : AllocMap} {mp : BitVec 64}
    {ms : SfMapState} {m : Mem 64}
    (hw : ms.Wf) (h01 : SfMapState01 ms.es) (hsem : SfMapSemOk (SfMemSafePairOk H) ms.es)
    (hslab : SfMapSlabWf ms) (hext : ms.entries ≠ 0#64 → ext ms.entries = some ms.allocCap)
    (hExtBnd : ∀ q c, ext q = some c → 16 ≤ c ∧ q.toNat + c < 2 ^ 64)
    (hm : ms.mem mp m) :
    let d := sfMapToLkDecodeMap ms
    sfSafeExprMapInv (H, ext) d ∧ d.mem (H, ext) mp m ∧ d.bag = sfMapSlotRc ms.es := by
  dsimp only
  by_cases hes : ms.entries = 0#64
  · have hcap : ms.cap = 0#64 := hw.2.1.mp hes
    have hlen : ms.len = 0#64 := BitVec.eq_of_toNat_eq (by
      have := hw.1; rw [hcap] at this; simp at this; exact this)
    have hesNil : ms.es = [] := hw.2.2.1 hes
    refine ⟨⟨fun _ => ⟨hcap, hlen, by simp [sfMapToLkDecodeMap, hesNil],
        by simp [sfMapToLkDecodeMap, hes]⟩,
      fun h => absurd hes h⟩, ?_, ?_⟩
    · unfold LkDecodeExprMapData.mem
      simp only [sfMapToLkDecodeMap, hes, ↓reduceIte]
      unfold SfMapState.mem lkExprMapBufFoot lkExprMapHdrMem at hm
      rw [ite_eq_left hes, sep_emp, hes, hcap, hlen] at hm
      exact ⟨by simp [hesNil], trivial, by unfold lkExprMapMem; rw [hcap, hlen]; exact hm⟩
    · simp [LkDecodeExprMapData.bag, sfMapToLkDecodeMap, hesNil, bagOfExprMapSlots, sfMapSlotRc]
      funext p; rfl
  · obtain ⟨hpow, hac⟩ := hslab hes
    obtain ⟨hlenEs, hcapLt, hcntLe, hleAc, hfitAc, _⟩ := hw.2.2.2 hes
    have hcapNe : ms.cap ≠ 0#64 := fun h => hes (hw.2.1.mpr h)
    have hcapPos : 0 < ms.cap.toNat := Nat.pos_of_ne_zero fun h => hcapNe (BitVec.eq_of_toNat_eq h)
    have ⟨h16, hNoOv⟩ := hExtBnd _ _ (hext hes)
    refine ⟨⟨fun h => absurd h hes, fun _ =>
      ⟨hcapPos, hpow, hcapLt, hac ▸ hleAc, hac ▸ hfitAc,
       by simp [sfMapToLkDecodeMap, hes, hac], by simp [sfMapToLkDecodeMap, hlenEs], hw.1,
       by dsimp only [sfMapToLkDecodeMap]; rw [mapCountUsed_eq_sf]; exact hcntLe,
       fun s hs => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs; exact h01 e he,
       fun s hs hs1 => by
         obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
         obtain ⟨kE, vE, hk, hv⟩ := hsem e he (by dsimp only at hs1; rw [hs1]; decide)
         exact ⟨⟨kE, hk⟩, ⟨vE, hv⟩⟩⟩⟩, ?_, ?_⟩
    · unfold LkDecodeExprMapData.mem
      simp only [sfMapToLkDecodeMap, hes, ↓reduceIte]
      unfold SfMapState.mem lkExprMapBufFoot lkExprMapHdrMem at hm
      rw [ite_eq_right hes] at hm
      refine ⟨by simp [hlenEs], by omega, ⟨hext hes, hes, hleAc, h16, hNoOv⟩, ?_⟩
      rw [mapEntries_eq_slotsMem] at hm
      dsimp only [lkDecodeModel]; unfold lkExprMapMem lkDecodeRawSlack; fperm hm
    · exact mapSlotRc_eq_bag ms.es h01

/-- Exact reverse bridge for one `LkExprPairSet`: `SfPsetState.Wf` + `SfPsetState01` +
`SfPsetSemOk` + `SfPsetSlabWf` → `sfSafeExprPsetInv`, `LkDecodeExprPsetData.mem`, and exact
`sfPsetSlotRc` bag equality! -/
theorem sfPsetState_to_sfSafeExprPsetInv {H : LkHeapMap} {ext : AllocMap} {sp : BitVec 64}
    {ps : SfPsetState} {m : Mem 64}
    (hw : ps.Wf) (h01 : SfPsetState01 ps.es) (hsem : SfPsetSemOk (SfMemSafePairOk H) ps.es)
    (hslab : SfPsetSlabWf ps) (hext : ps.entries ≠ 0#64 → ext ps.entries = some ps.allocCap)
    (hExtBnd : ∀ q c, ext q = some c → 16 ≤ c ∧ q.toNat + c < 2 ^ 64)
    (hm : ps.mem sp m) :
    let d := sfPsetToLkDecodePset ps
    sfSafeExprPsetInv (H, ext) d ∧ d.mem (H, ext) sp m ∧ d.bag = sfPsetSlotRc ps.es := by
  dsimp only
  by_cases hes : ps.entries = 0#64
  · have hcap : ps.cap = 0#64 := hw.2.1.mp hes
    have hlen : ps.len = 0#64 := BitVec.eq_of_toNat_eq (by
      have := hw.1; rw [hcap] at this; simp at this; exact this)
    have hesNil : ps.es = [] := hw.2.2.1 hes
    refine ⟨⟨fun _ => ⟨hcap, hlen, by simp [sfPsetToLkDecodePset, hesNil],
        by simp [sfPsetToLkDecodePset, hes]⟩,
      fun h => absurd hes h⟩, ?_, ?_⟩
    · unfold LkDecodeExprPsetData.mem
      simp only [sfPsetToLkDecodePset, hes, ↓reduceIte]
      unfold SfPsetState.mem lkExprPsetBufFoot lkExprPsetHdrMem at hm
      rw [ite_eq_left hes, sep_emp, hes, hcap, hlen] at hm
      exact ⟨by simp [hesNil], trivial, by unfold lkExprPsetMem; rw [hcap, hlen]; exact hm⟩
    · simp [LkDecodeExprPsetData.bag, sfPsetToLkDecodePset, hesNil, bagOfExprPsetSlots,
        sfPsetSlotRc]
      funext p; rfl
  · obtain ⟨hpow, hac⟩ := hslab hes
    obtain ⟨hlenEs, hcapLt, hcntLe, hleAc, hfitAc, _⟩ := hw.2.2.2 hes
    have hcapNe : ps.cap ≠ 0#64 := fun h => hes (hw.2.1.mpr h)
    have hcapPos : 0 < ps.cap.toNat := Nat.pos_of_ne_zero fun h => hcapNe (BitVec.eq_of_toNat_eq h)
    have ⟨h16, hNoOv⟩ := hExtBnd _ _ (hext hes)
    refine ⟨⟨fun h => absurd h hes, fun _ =>
      ⟨hcapPos, hpow, hcapLt, hac ▸ hleAc, hac ▸ hfitAc,
       by simp [sfPsetToLkDecodePset, hes, hac], by simp [sfPsetToLkDecodePset, hlenEs], hw.1,
       by dsimp only [sfPsetToLkDecodePset]; rw [psetCountUsed_eq_sf]; exact hcntLe,
       fun s hs => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs; exact h01 e he,
       fun s hs hs1 => by
         obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
         obtain ⟨aE, bE, ha, hb⟩ := hsem e he (by dsimp only at hs1; rw [hs1]; decide)
         exact ⟨⟨aE, ha⟩, ⟨bE, hb⟩⟩⟩⟩, ?_, ?_⟩
    · unfold LkDecodeExprPsetData.mem
      simp only [sfPsetToLkDecodePset, hes, ↓reduceIte]
      unfold SfPsetState.mem lkExprPsetBufFoot lkExprPsetHdrMem at hm
      rw [ite_eq_right hes] at hm
      refine ⟨by simp [hlenEs], by omega, ⟨hext hes, hes, hleAc, h16, hNoOv⟩, ?_⟩
      rw [psetEntries_eq_slotsMem] at hm
      dsimp only [lkDecodeModel]; unfold lkExprPsetMem lkDecodeRawSlack; fperm hm
    · exact psetSlotRc_eq_bag ps.es

/-- **Full Reverse Cache Bridge (`sfMemSafeCachesWf_to_lkDecodeTc`):**
Converts ANY `SfMemSafeCachesWf H R_pin cs` + TC-state spatial memory back to
`td := sfCachesToLkDecodeTc cs ngPfx ngIdx envVer` with `sfSafeTcInv`, exact `v2TcCacheBufs`,
exact bag bound `td.bag p ≤ sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p`, and `td.mem`! -/
theorem sfMemSafeCachesWf_to_lkDecodeTc {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw ngPfx ngIdx envVer : BitVec 64} {pfxNm : LkName}
    {R_pin : BitVec 64 → Nat} {cs : SfTcCaches} {m : Mem 64}
    (hstNe : stRaw ≠ 0#64) (hng : LiveNameIn H ngPfx pfxNm)
    (hcs : SfMemSafeCachesWf H R_pin cs)
    (hBufSub : ∀ q c, cs.bufLive q = some c → ext q = some c)
    (hExtBnd : ∀ q c, ext q = some c → 16 ≤ c ∧ q.toNat + c < 2 ^ 64)
    (hm : (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
      lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
      cell64 (stRaw + 208#64) envVer) m) :
    let td := sfCachesToLkDecodeTc cs ngPfx ngIdx envVer
    sfSafeTcInv (H, ext) stRaw envRaw td ∧
    v2TcCacheBufs td = cs.bufLive ∧
    (∀ p, td.bag p ≤ sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) ∧
    td.mem (H, ext) stRaw rt pool envRaw m := by
  have hGet := ce_bufLive_all_get hcs (by fperm hm : (cs.mem stRaw ⋆ _) m)
  rcases hcs with ⟨w0, z0, s0, w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4,
    w5, z5, s5, _, w6, z6, s6, _, sl0, sl1, sl2, sl3, sl4, sl5, sl6, hPsetRc⟩
  unfold SfTcCaches.mem at hm
  obtain ⟨m0, mR0, hu0, hd0, hm0, hmR0⟩ := sep_iff.mp (by fperm hm :
    (cs.mInfer.mem (stRaw + 40#64) ⋆ (cs.mInferOnly.mem (stRaw + 64#64) ⋆
      (cs.mWhnf.mem (stRaw + 88#64) ⋆ (cs.mWhnfCore.mem (stRaw + 112#64) ⋆
      (cs.mUnfold.mem (stRaw + 136#64) ⋆ (cs.pDefEq.mem (stRaw + 160#64) ⋆
      (cs.pFail.mem (stRaw + 184#64) ⋆
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
       lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cell64 (stRaw + 208#64) envVer)))))))) m)
  obtain ⟨m1, mR1, hu1, hd1, hm1, hmR1⟩ := sep_iff.mp hmR0
  obtain ⟨m2, mR2, hu2, hd2, hm2, hmR2⟩ := sep_iff.mp hmR1
  obtain ⟨m3, mR3, hu3, hd3, hm3, hmR3⟩ := sep_iff.mp hmR2
  obtain ⟨m4, mR4, hu4, hd4, hm4, hmR4⟩ := sep_iff.mp hmR3
  obtain ⟨m5, mR5, hu5, hd5, hm5, hmR5⟩ := sep_iff.mp hmR4
  obtain ⟨m6, mHdr, hu6, hd6, hm6, hmHdr⟩ := sep_iff.mp hmR5
  obtain ⟨i0, d0, b0⟩ := sfMapState_to_sfSafeExprMapInv w0 z0 s0 sl0
    (fun h => hBufSub _ _ (hGet.1 h)) hExtBnd hm0
  obtain ⟨i1, d1, b1⟩ := sfMapState_to_sfSafeExprMapInv w1 z1 s1 sl1
    (fun h => hBufSub _ _ (hGet.2.1 h)) hExtBnd hm1
  obtain ⟨i2, d2, b2⟩ := sfMapState_to_sfSafeExprMapInv w2 z2 s2 sl2
    (fun h => hBufSub _ _ (hGet.2.2.1 h)) hExtBnd hm2
  obtain ⟨i3, d3, b3⟩ := sfMapState_to_sfSafeExprMapInv w3 z3 s3 sl3
    (fun h => hBufSub _ _ (hGet.2.2.2.1 h)) hExtBnd hm3
  obtain ⟨i4, d4, b4⟩ := sfMapState_to_sfSafeExprMapInv w4 z4 s4 sl4
    (fun h => hBufSub _ _ (hGet.2.2.2.2.1 h)) hExtBnd hm4
  obtain ⟨i5, d5, b5⟩ := sfPsetState_to_sfSafeExprPsetInv w5 z5 s5 sl5
    (fun h => hBufSub _ _ (hGet.2.2.2.2.2.1 h)) hExtBnd hm5
  obtain ⟨i6, d6, b6⟩ := sfPsetState_to_sfSafeExprPsetInv w6 z6 s6 sl6
    (fun h => hBufSub _ _ (hGet.2.2.2.2.2.2 h)) hExtBnd hm6
  have hngNe : ngPfx ≠ 0#64 := by
    cases pfxNm with
    | anonymous => rw [hng]; decide
    | str _ _ => rcases hng with ⟨_, _, hc, _⟩; exact hc.1
    | num _ _ => rcases hng with ⟨_, _, hc, _⟩; exact hc.1
  have hBufEq : v2TcCacheBufs (sfCachesToLkDecodeTc cs ngPfx ngIdx envVer) = cs.bufLive := by
    have hIns : ∀ (A1 A2 : AllocMap) (es : BitVec 64) (ac : Nat), A1 = A2 →
        (if es = 0#64 then A1 else match (if es = 0#64 then none else some ac) with
          | some c => AllocMap.insert A1 es c | none => A1) =
        (if es = 0#64 then A2 else AllocMap.insert A2 es ac) := by
      rintro _ _ es ac rfl; by_cases h0 : es = 0#64 <;> simp [h0]
    unfold v2TcCacheBufs SfTcCaches.bufLive sfCachesToLkDecodeTc
      sfMapToLkDecodeMap sfPsetToLkDecodePset
    exact hIns _ _ _ _ (hIns _ _ _ _ (hIns _ _ _ _ (hIns _ _ _ _
      (hIns _ _ _ _ (hIns _ _ _ _ (hIns _ _ _ _ rfl))))))
  have hBagLe : ∀ p, (sfCachesToLkDecodeTc cs ngPfx ngIdx envVer).bag p ≤
      sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p := by
    intro p
    unfold LkDecodeTcStateData.bag sfCachesToLkDecodeTc sfTcCachesMapRc
    dsimp only; rw [b0, b1, b2, b3, b4, b5, b6]
    have hp := hPsetRc p
    simp only [bagAdd, bagSingle, rcUnit]
    by_cases hngp : ngPfx = p <;> simp [hngp, eq_comm] <;> omega
  have hMemTd : (sfCachesToLkDecodeTc cs ngPfx ngIdx envVer).mem (H, ext)
      stRaw rt pool envRaw m := by
    have hC6 := sep_iff.mpr ⟨m6, mHdr, hu6, hd6, d6, hmHdr⟩
    have hC5 := sep_iff.mpr ⟨m5, _, hu5, hd5, d5, hC6⟩
    have hC4 := sep_iff.mpr ⟨m4, _, hu4, hd4, d4, hC5⟩
    have hC3 := sep_iff.mpr ⟨m3, _, hu3, hd3, d3, hC4⟩
    have hC2 := sep_iff.mpr ⟨m2, _, hu2, hd2, d2, hC3⟩
    have hC1 := sep_iff.mpr ⟨m1, _, hu1, hd1, d1, hC2⟩
    have hC0 := sep_iff.mpr ⟨m0, _, hu0, hd0, d0, hC1⟩
    unfold LkDecodeTcStateData.mem sfCachesToLkDecodeTc; dsimp only; fperm hC0
  exact ⟨⟨hstNe, hngNe, ⟨pfxNm, hngNe, hng⟩, i0, i1, i2, i3, i4, i5, i6⟩,
    hBufEq, hBagLe, hMemTd⟩

end

/-! ## 2. Clear Loops & `lk_tc_state_clear_caches` Safety -/

private theorem ce_mapClear_loop_v2 {rt es : BitVec 64} {ext : AllocMap} {F : Mem 64 → Prop} :
    ∀ (pre rem : List LkExprMapSlot) (H : LkHeapMap) (R : Bag) (m : Mem 64) (K : Mem 64 → Prop),
      (pre.length + rem.length) * 24 < 2 ^ 64 →
      v2HeapInv H (bagAdd (bagOfExprMapSlots rem) R) →
      LkExtFramed ext (lkExprMapSlotsMem es pre ⋆
        lkExprMapSlotsMem (es + BitVec.ofNat 64 (pre.length * 24)) rem ⋆ F) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ lkExprMapSlotsMem es pre ⋆
        lkExprMapSlotsMem (es + BitVec.ofNat 64 (pre.length * 24)) rem ⋆ F) m →
      (∀ H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
        v2HeapInv H' R →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
          lkExprMapSlotsMem es
            (pre ++ rem.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s) ⋆
          F) m' → K m') →
      lkExprMapClearExtLoop rt es pre.length rem K m
  | pre, [], H, R, m, K, _, hInv, _, hm, hK => by
    simp only [lkExprMapClearExtLoop, bagOfExprMapSlots, lkExprMapSlotsMem] at hm hInv ⊢
    rw [bagAdd_empty_left] at hInv
    refine hK H m (LkHeapLeOn.refl _ H) (fun _ o h => ⟨o, h, rfl⟩) hInv ?_
    rw [List.map_nil, List.append_nil]; fperm hm
  | pre, s :: rem, H, R, m, K, hfit, hInv, hFr, hm, hK => by
    dsimp only [lkExprMapSlotsMem] at hm hFr
    have h24 : (pre.length + 1) * 24 < 2 ^ 64 := by simp at hfit; omega
    have haStep : es + BitVec.ofNat 64 (pre.length * 24) + 24#64 =
        es + BitVec.ofNat 64 ((pre.length + 1) * 24) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (24#64 : BitVec 64).toNat = 24 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : pre.length * 24 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : pre.length * 24 + 24 < 2 ^ 64),
        Nat.mod_eq_of_lt h24]; omega
    rw [haStep] at hm hFr
    have hsnoc : ∀ sX : LkExprMapSlot, lkExprMapSlotsMem es (pre ++ [sX]) =
        (lkExprMapSlotsMem es pre ⋆ sX.atPtr (es + BitVec.ofNat 64 (pre.length * 24))) := fun _ =>
      by rw [ce_mapSlots_append (by simp; omega)]; simp [lkExprMapSlotsMem, sep_emp]
    have hlenS : ∀ sX : LkExprMapSlot, (pre ++ [sX]).length = pre.length + 1 := fun _ => by simp
    have hfit' : ∀ sX : LkExprMapSlot, ((pre ++ [sX]).length + rem.length) * 24 < 2 ^ 64 := by
      intro _; simp at hfit ⊢; omega
    dsimp only [lkExprMapClearExtLoop]
    refine ⟨⟨_, by fperm hm⟩, ?_⟩
    by_cases h1 : s.st = 1#32
    · rw [ite_eq_left h1]
      dsimp only [bagOfExprMapSlots] at hInv; rw [ite_eq_left h1] at hInv
      have hBag1 : bagAdd (bagAdd (bagSingle s.key) (bagAdd (bagSingle s.val)
            (bagOfExprMapSlots rem))) R =
          rcAdd1 (rcAdd1 (bagAdd (bagOfExprMapSlots rem) R) s.val) s.key := by
        funext q; simp only [bagAdd, bagSingle, rcAdd1]
        by_cases hk : q = s.key <;> by_cases hv : q = s.val <;>
          simp [hk, hv, eq_comm] <;> omega
      rw [hBag1] at hInv
      refine Or.inl (v2HeapInv_dec hFr hInv (by fperm hm)
        fun _ H1 m1 hle1 hsub1 hInv1 hm1 => ?_)
      refine ⟨⟨_, by fperm hm1⟩,
        Or.inl (v2HeapInv_dec hFr hInv1 (by fperm hm1)
          fun _ H2 m2 hle2 hsub2 hInv2 hm2 => ?_)⟩
      refine ⟨_, by fperm hm2, fun m3 hm3 => ?_⟩
      have hFr3 : LkExtFramed ext (lkExprMapSlotsMem es (pre ++ [LkExprMapSlot.empty]) ⋆
          lkExprMapSlotsMem (es + BitVec.ofNat 64 ((pre ++ [LkExprMapSlot.empty]).length * 24))
            rem ⋆ F) := by
        rw [hlenS, hsnoc]
        have h0 := ce_extFramed_replace_dom
          (P1 := s.atPtr (es + BitVec.ofNat 64 (pre.length * 24)))
          (P2 := LkExprMapSlot.empty.atPtr (es + BitVec.ofNat 64 (pre.length * 24)))
          (F := lkExprMapSlotsMem es pre ⋆
            lkExprMapSlotsMem (es + BitVec.ofNat 64 ((pre.length + 1) * 24)) rem ⋆ F)
          (fun q c hqc mx hmx => hFr q c hqc mx (by fperm hmx))
          (fun m2 hm2 => by
            obtain ⟨_, _, _, _, hmS0, _⟩ := sep_iff.mp (by fperm hm :
              (s.atPtr (es + BitVec.ofNat 64 (pre.length * 24)) ⋆ _) m)
            exact ⟨_, hmS0, fun k => by
              rw [ce_region_mem_iff (ce_mapSlot_to_region hmS0),
                ce_region_mem_iff (ce_mapSlot_to_region hm2)]⟩)
        intro q c hqc mx hmx; exact h0 q c hqc mx (by fperm hmx)
      have hpre' := ce_mapClear_loop_v2 (pre ++ [LkExprMapSlot.empty]) rem H2 R m3 K (hfit' _)
        hInv2 hFr3 (by rw [hlenS, hsnoc]; fperm hm3) fun H3 m4 hle3 hsub3 hInv3 hm4 => by
          have hle01 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
            hle1.anti (fun _ => heapReach_mono_roots fun q hq => by
              dsimp only [rcSupp, rcAdd1, bagAdd] at hq ⊢; split <;> omega)
          have hle12 : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2 :=
            hle2.anti (fun _ => heapReach_mono_roots fun q hq => by
              dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
          have hle03 := lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans hle01 hle12) hle3
          have hsub03 : ∀ p o', H3 p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay :=
            fun p o' hp' =>
              let ⟨o2, ho2, h2⟩ := hsub3 p o' hp'
              let ⟨o1, ho1, h1⟩ := hsub2 p o2 ho2
              let ⟨o0, ho0, h0⟩ := hsub1 p o1 ho1
              ⟨o0, ho0, h2.trans (h1.trans h0)⟩
          rw [List.append_assoc, List.singleton_append] at hm4
          exact hK H3 m4 hle03 hsub03 hInv3
            (by simpa only [List.map_cons, ite_eq_left h1] using hm4)
      rwa [hlenS] at hpre'
    · rw [ite_eq_right h1]
      dsimp only [bagOfExprMapSlots] at hInv; rw [ite_eq_right h1] at hInv
      have hpre' := ce_mapClear_loop_v2 (pre ++ [s]) rem H R m K (hfit' _) hInv
        (by rw [hlenS, hsnoc]; intro q c hqc mx hmx; exact hFr q c hqc mx (by fperm hmx))
        (by rw [hlenS, hsnoc]; fperm hm) fun H3 m4 hle3 hsub3 hInv3 hm4 => by
          rw [List.append_assoc, List.singleton_append] at hm4
          exact hK H3 m4 hle3 hsub3 hInv3
            (by simpa only [List.map_cons, ite_eq_right h1] using hm4)
      rwa [hlenS] at hpre'

private theorem ce_psetClear_loop_v2 {rt es : BitVec 64} {ext : AllocMap} {F : Mem 64 → Prop} :
    ∀ (pre rem : List LkExprPsetSlot) (H : LkHeapMap) (R : Bag) (m : Mem 64) (K : Mem 64 → Prop),
      (pre.length + rem.length) * 32 < 2 ^ 64 →
      v2HeapInv H (bagAdd (bagOfExprPsetSlots rem) R) →
      LkExtFramed ext (lkExprPsetSlotsMem es pre ⋆
        lkExprPsetSlotsMem (es + BitVec.ofNat 64 (pre.length * 32)) rem ⋆ F) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ lkExprPsetSlotsMem es pre ⋆
        lkExprPsetSlotsMem (es + BitVec.ofNat 64 (pre.length * 32)) rem ⋆ F) m →
      (∀ H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
        v2HeapInv H' R →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
          lkExprPsetSlotsMem es
            (pre ++ rem.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s) ⋆
          F) m' → K m') →
      lkExprPsetClearExtLoop rt es pre.length rem K m
  | pre, [], H, R, m, K, _, hInv, _, hm, hK => by
    simp only [lkExprPsetClearExtLoop, bagOfExprPsetSlots, lkExprPsetSlotsMem] at hm hInv ⊢
    rw [bagAdd_empty_left] at hInv
    refine hK H m (LkHeapLeOn.refl _ H) (fun _ o h => ⟨o, h, rfl⟩) hInv ?_
    rw [List.map_nil, List.append_nil]; fperm hm
  | pre, s :: rem, H, R, m, K, hfit, hInv, hFr, hm, hK => by
    dsimp only [lkExprPsetSlotsMem] at hm hFr
    have h32 : (pre.length + 1) * 32 < 2 ^ 64 := by simp at hfit; omega
    have haStep : es + BitVec.ofNat 64 (pre.length * 32) + 32#64 =
        es + BitVec.ofNat 64 ((pre.length + 1) * 32) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (32#64 : BitVec 64).toNat = 32 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : pre.length * 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : pre.length * 32 + 32 < 2 ^ 64),
        Nat.mod_eq_of_lt h32]; omega
    rw [haStep] at hm hFr
    have hsnoc : ∀ sX : LkExprPsetSlot, lkExprPsetSlotsMem es (pre ++ [sX]) =
        (lkExprPsetSlotsMem es pre ⋆ sX.atPtr (es + BitVec.ofNat 64 (pre.length * 32))) := fun _ =>
      by rw [ce_psetSlots_append (by simp; omega)]; simp [lkExprPsetSlotsMem, sep_emp]
    have hlenS : ∀ sX : LkExprPsetSlot, (pre ++ [sX]).length = pre.length + 1 := fun _ => by simp
    have hfit' : ∀ sX : LkExprPsetSlot, ((pre ++ [sX]).length + rem.length) * 32 < 2 ^ 64 := by
      intro _; simp at hfit ⊢; omega
    dsimp only [lkExprPsetClearExtLoop]
    refine ⟨⟨_, by fperm hm⟩, ?_⟩
    by_cases h1 : s.st = 1#64
    · rw [ite_eq_left h1]
      dsimp only [bagOfExprPsetSlots] at hInv; rw [ite_eq_left h1] at hInv
      have hBag1 : bagAdd (bagAdd (bagSingle s.a) (bagAdd (bagSingle s.b)
            (bagOfExprPsetSlots rem))) R =
          rcAdd1 (rcAdd1 (bagAdd (bagOfExprPsetSlots rem) R) s.b) s.a := by
        funext q; simp only [bagAdd, bagSingle, rcAdd1]
        by_cases ha : q = s.a <;> by_cases hb : q = s.b <;>
          simp [ha, hb, eq_comm] <;> omega
      rw [hBag1] at hInv
      refine Or.inl (v2HeapInv_dec hFr hInv (by fperm hm)
        fun _ H1 m1 hle1 hsub1 hInv1 hm1 => ?_)
      refine ⟨⟨_, by fperm hm1⟩,
        Or.inl (v2HeapInv_dec hFr hInv1 (by fperm hm1)
          fun _ H2 m2 hle2 hsub2 hInv2 hm2 => ?_)⟩
      refine ⟨_, by fperm hm2, fun m3 hm3 => ?_⟩
      have hFr3 : LkExtFramed ext (lkExprPsetSlotsMem es (pre ++ [LkExprPsetSlot.empty]) ⋆
          lkExprPsetSlotsMem (es + BitVec.ofNat 64 ((pre ++ [LkExprPsetSlot.empty]).length * 32))
            rem ⋆ F) := by
        rw [hlenS, hsnoc]
        have h0 := ce_extFramed_replace_dom
          (P1 := s.atPtr (es + BitVec.ofNat 64 (pre.length * 32)))
          (P2 := LkExprPsetSlot.empty.atPtr (es + BitVec.ofNat 64 (pre.length * 32)))
          (F := lkExprPsetSlotsMem es pre ⋆
            lkExprPsetSlotsMem (es + BitVec.ofNat 64 ((pre.length + 1) * 32)) rem ⋆ F)
          (fun q c hqc mx hmx => hFr q c hqc mx (by fperm hmx))
          (fun m2 hm2 => by
            obtain ⟨_, _, _, _, hmS0, _⟩ := sep_iff.mp (by fperm hm :
              (s.atPtr (es + BitVec.ofNat 64 (pre.length * 32)) ⋆ _) m)
            exact ⟨_, hmS0, fun k => by
              rw [ce_region_mem_iff (ce_psetSlot_to_region hmS0),
                ce_region_mem_iff (ce_psetSlot_to_region hm2)]⟩)
        intro q c hqc mx hmx; exact h0 q c hqc mx (by fperm hmx)
      have hpre' := ce_psetClear_loop_v2 (pre ++ [LkExprPsetSlot.empty]) rem H2 R m3 K (hfit' _)
        hInv2 hFr3 (by rw [hlenS, hsnoc]; fperm hm3) fun H3 m4 hle3 hsub3 hInv3 hm4 => by
          have hle01 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
            hle1.anti (fun _ => heapReach_mono_roots fun q hq => by
              dsimp only [rcSupp, rcAdd1, bagAdd] at hq ⊢; split <;> omega)
          have hle12 : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2 :=
            hle2.anti (fun _ => heapReach_mono_roots fun q hq => by
              dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
          have hle03 := lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans hle01 hle12) hle3
          have hsub03 : ∀ p o', H3 p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay :=
            fun p o' hp' =>
              let ⟨o2, ho2, h2⟩ := hsub3 p o' hp'
              let ⟨o1, ho1, h1⟩ := hsub2 p o2 ho2
              let ⟨o0, ho0, h0⟩ := hsub1 p o1 ho1
              ⟨o0, ho0, h2.trans (h1.trans h0)⟩
          rw [List.append_assoc, List.singleton_append] at hm4
          exact hK H3 m4 hle03 hsub03 hInv3
            (by simpa only [List.map_cons, ite_eq_left h1] using hm4)
      rwa [hlenS] at hpre'
    · rw [ite_eq_right h1]
      dsimp only [bagOfExprPsetSlots] at hInv; rw [ite_eq_right h1] at hInv
      have hpre' := ce_psetClear_loop_v2 (pre ++ [s]) rem H R m K (hfit' _) hInv
        (by rw [hlenS, hsnoc]; intro q c hqc mx hmx; exact hFr q c hqc mx (by fperm hmx))
        (by rw [hlenS, hsnoc]; fperm hm) fun H3 m4 hle3 hsub3 hInv3 hm4 => by
          rw [List.append_assoc, List.singleton_append] at hm4
          exact hK H3 m4 hle3 hsub3 hInv3
            (by simpa only [List.map_cons, ite_eq_right h1] using hm4)
      rwa [hlenS] at hpre'

private theorem ce_extFramed_replace_mapClear {ext : AllocMap} {mp : BitVec 64}
    {H H' : LkHeapMap} {d : LkDecodeExprMapData} {F : Mem 64 → Prop}
    (hInv : sfSafeExprMapInv (H, ext) d)
    (hFr : LkExtFramed ext (d.mem (H, ext) mp ⋆ F)) :
    let d' : LkDecodeExprMapData :=
      { d with len := 0#64,
               slots := (d.slots.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s) }
    LkExtFramed ext (d'.mem (H', ext) mp ⋆ F) := by
  intro d'
  refine ce_extFramed_replace_dom hFr fun m2 hm2 => ?_
  by_cases hes : d.es = 0#64
  · obtain ⟨_, hlen, hsl, htok⟩ := hInv.1 hes
    have hd'Eq : d' = d := by cases d; dsimp only [d'] at *; simp_all
    rw [hd'Eq] at hm2
    exact ⟨m2, by unfold LkDecodeExprMapData.mem at hm2 ⊢; rw [ite_eq_left hes] at hm2 ⊢; exact hm2,
      fun _ => Iff.rfl⟩
  · obtain ⟨_, _, hcapLt, hleAc, hfitAc, htok, hslen, _⟩ := hInv.2 hes
    unfold LkDecodeExprMapData.mem at hm2; dsimp only [d'] at hm2
    rw [ite_eq_right hes, htok] at hm2
    obtain ⟨_, hfitM, hraw, hmSp⟩ := hm2
    have hAcLt : allocCap (d.cap.toNat * 24) < 2 ^ 64 := by have := hraw.2.2.2.2; omega
    have hReg2 : (region mp 24 ⋆ region d.es (allocCap (d.cap.toNat * 24))) m2 := by
      have hSl : ∀ m0, (lkExprMapSlotsMem d.es d'.slots ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) (allocCap (d.cap.toNat * 24))) m0 →
          region d.es (allocCap (d.cap.toNat * 24)) m0 := fun _ h0 => by
        have h1 := sep_mono
          (fun _ hx => ce_mapSlots_to_region _ (by simp [d', hslen]; omega) hx) h0
        simp only [d', List.length_map, hslen] at h1
        dsimp only [lkDecodeModel] at h1; unfold lkDecodeRawSlack at h1
        exact (region_merge_eq (a := d.es) (n1 := d.cap.toNat * 24)
          (n2 := allocCap (d.cap.toNat * 24) - d.cap.toNat * 24)
          (n := allocCap (d.cap.toNat * 24)) (by omega) (by omega)) ▸ h1
      exact ce_sep_mono_both
        (P1 := cell64 mp d.es ⋆ cell64 (mp + 8#64) d.cap ⋆ cell64 (mp + 16#64) 0#64)
        (fun _ => ce_hdr24_to_region) hSl (by unfold lkExprMapMem at hmSp; fperm hmSp)
    obtain ⟨mH2, mB2, hu2, hd2, hrH2, hrB2⟩ := sep_iff.mp hReg2
    obtain ⟨mH1, hmH1, hrH1⟩ := ce_mkHdr24_bytes mp d.es d.cap d.len
    obtain ⟨mSl1, hmSl1, hrSl1⟩ := ce_mkMapSlots_bytes d.es d.slots (by rw [hslen]; omega)
    rw [hslen] at hrSl1
    let slkLen := allocCap (d.cap.toNat * 24) - d.cap.toNat * 24
    let mSlk1 := (List.replicate slkLen (0 : UInt8)).At (d.es + BitVec.ofNat 64 (d.cap.toNat * 24))
    have hrSlk1 : region (d.es + BitVec.ofNat 64 (d.cap.toNat * 24)) slkLen mSlk1 :=
      ⟨List.replicate slkLen 0, List.length_replicate, rfl⟩
    have hdSl : mSl1.inter mSlk1 = ∅ :=
      ce_region_disj_step (n1 := d.cap.toNat * 24) (n2 := slkLen) (by omega) hrSl1 hrSlk1
    have hrB1 : region d.es (allocCap (d.cap.toNat * 24)) (mSl1.union mSlk1) :=
      (region_merge_eq (a := d.es) (n1 := d.cap.toNat * 24) (n2 := slkLen)
        (n := allocCap (d.cap.toNat * 24)) (by omega) (by omega)) ▸
        sep_iff.mpr ⟨mSl1, mSlk1, rfl, hdSl, hrSl1, hrSlk1⟩
    have hd1 := ce_disj_of_sameReg hd2 hrH2 hrB2 hrH1 hrB1
    refine ⟨mH1.union (mSl1.union mSlk1), ?_, fun k => by
      rw [← hu2]
      change k ∈ mH1 ∪ (mSl1.union mSlk1) ↔ k ∈ mH2 ∪ mB2
      rw [ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff,
        ce_region_mem_iff hrH1, ce_region_mem_iff hrH2,
        ce_region_mem_iff hrB1, ce_region_mem_iff hrB2]⟩
    unfold LkDecodeExprMapData.mem; rw [ite_eq_right hes, htok]
    refine ⟨hslen, hfitM, hraw, ?_⟩
    have h1 := sep_iff.mpr ⟨mSl1, mSlk1, rfl, hdSl, hmSl1, hrSlk1⟩
    have h2 := sep_iff.mpr ⟨mH1, mSl1.union mSlk1, rfl, hd1, hmH1, h1⟩
    dsimp only [lkDecodeModel]; unfold lkExprMapMem lkDecodeRawSlack; fperm h2

private theorem ce_extFramed_replace_psetClear {ext : AllocMap} {sp : BitVec 64}
    {H H' : LkHeapMap} {d : LkDecodeExprPsetData} {F : Mem 64 → Prop}
    (hInv : sfSafeExprPsetInv (H, ext) d)
    (hFr : LkExtFramed ext (d.mem (H, ext) sp ⋆ F)) :
    let d' : LkDecodeExprPsetData :=
      { d with len := 0#64,
               slots := (d.slots.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s) }
    LkExtFramed ext (d'.mem (H', ext) sp ⋆ F) := by
  intro d'
  refine ce_extFramed_replace_dom hFr fun m2 hm2 => ?_
  by_cases hes : d.es = 0#64
  · obtain ⟨_, hlen, hsl, htok⟩ := hInv.1 hes
    have hd'Eq : d' = d := by cases d; dsimp only [d'] at *; simp_all
    rw [hd'Eq] at hm2
    exact ⟨m2,
      by unfold LkDecodeExprPsetData.mem at hm2 ⊢; rw [ite_eq_left hes] at hm2 ⊢; exact hm2,
      fun _ => Iff.rfl⟩
  · obtain ⟨_, _, hcapLt, hleAc, hfitAc, htok, hslen, _⟩ := hInv.2 hes
    unfold LkDecodeExprPsetData.mem at hm2; dsimp only [d'] at hm2
    rw [ite_eq_right hes, htok] at hm2
    obtain ⟨_, hfitM, hraw, hmSp⟩ := hm2
    have hAcLt : allocCap (d.cap.toNat * 32) < 2 ^ 64 := by have := hraw.2.2.2.2; omega
    have hReg2 : (region sp 24 ⋆ region d.es (allocCap (d.cap.toNat * 32))) m2 := by
      have hSl : ∀ m0, (lkExprPsetSlotsMem d.es d'.slots ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) m0 →
          region d.es (allocCap (d.cap.toNat * 32)) m0 := fun _ h0 => by
        have h1 := sep_mono
          (fun _ hx => ce_psetSlots_to_region _ (by simp [d', hslen]; omega) hx) h0
        simp only [d', List.length_map, hslen] at h1
        dsimp only [lkDecodeModel] at h1; unfold lkDecodeRawSlack at h1
        exact (region_merge_eq (a := d.es) (n1 := d.cap.toNat * 32)
          (n2 := allocCap (d.cap.toNat * 32) - d.cap.toNat * 32)
          (n := allocCap (d.cap.toNat * 32)) (by omega) (by omega)) ▸ h1
      exact ce_sep_mono_both
        (P1 := cell64 sp d.es ⋆ cell64 (sp + 8#64) d.cap ⋆ cell64 (sp + 16#64) 0#64)
        (fun _ => ce_hdr24_to_region) hSl (by unfold lkExprPsetMem at hmSp; fperm hmSp)
    obtain ⟨mH2, mB2, hu2, hd2, hrH2, hrB2⟩ := sep_iff.mp hReg2
    obtain ⟨mH1, hmH1, hrH1⟩ := ce_mkHdr24_bytes sp d.es d.cap d.len
    obtain ⟨mSl1, hmSl1, hrSl1⟩ := ce_mkPsetSlots_bytes d.es d.slots (by rw [hslen]; omega)
    rw [hslen] at hrSl1
    let slkLen := allocCap (d.cap.toNat * 32) - d.cap.toNat * 32
    let mSlk1 := (List.replicate slkLen (0 : UInt8)).At (d.es + BitVec.ofNat 64 (d.cap.toNat * 32))
    have hrSlk1 : region (d.es + BitVec.ofNat 64 (d.cap.toNat * 32)) slkLen mSlk1 :=
      ⟨List.replicate slkLen 0, List.length_replicate, rfl⟩
    have hdSl : mSl1.inter mSlk1 = ∅ :=
      ce_region_disj_step (n1 := d.cap.toNat * 32) (n2 := slkLen) (by omega) hrSl1 hrSlk1
    have hrB1 : region d.es (allocCap (d.cap.toNat * 32)) (mSl1.union mSlk1) :=
      (region_merge_eq (a := d.es) (n1 := d.cap.toNat * 32) (n2 := slkLen)
        (n := allocCap (d.cap.toNat * 32)) (by omega) (by omega)) ▸
        sep_iff.mpr ⟨mSl1, mSlk1, rfl, hdSl, hrSl1, hrSlk1⟩
    have hd1 := ce_disj_of_sameReg hd2 hrH2 hrB2 hrH1 hrB1
    refine ⟨mH1.union (mSl1.union mSlk1), ?_, fun k => by
      rw [← hu2]
      change k ∈ mH1 ∪ (mSl1.union mSlk1) ↔ k ∈ mH2 ∪ mB2
      rw [ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff,
        ce_region_mem_iff hrH1, ce_region_mem_iff hrH2,
        ce_region_mem_iff hrB1, ce_region_mem_iff hrB2]⟩
    unfold LkDecodeExprPsetData.mem; rw [ite_eq_right hes, htok]
    refine ⟨hslen, hfitM, hraw, ?_⟩
    have h1 := sep_iff.mpr ⟨mSl1, mSlk1, rfl, hdSl, hmSl1, hrSlk1⟩
    have h2 := sep_iff.mpr ⟨mH1, mSl1.union mSlk1, rfl, hd1, hmH1, h1⟩
    dsimp only [lkDecodeModel]; unfold lkExprPsetMem lkDecodeRawSlack; fperm h2

private theorem ce_cachesMem_roundtrip (cs : SfTcCaches) (ngPfx ngIdx envVer stRaw : BitVec 64) :
    (UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches
      (sfCachesToLkDecodeTc cs ngPfx ngIdx envVer)).mem stRaw = cs.mem stRaw := by
  have hM : ∀ (ms : SfMapState) (a : BitVec 64),
      (UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap (sfMapToLkDecodeMap ms)).mem a = ms.mem a := by
    intro ⟨entries, cap, len, es, ac⟩ a
    have hmap : List.map (fun x : LkExprMapEntryVal =>
        LkExprMapEntryVal.mk x.key x.val x.keyHash x.state) es = es := by
      induction es with | nil => rfl | cons _ _ ih => simp [ih]
    unfold SfMapState.mem lkExprMapBufFoot UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap
      sfMapToLkDecodeMap
    simp only [List.map_map, Function.comp_def, hmap]
    by_cases h0 : entries = 0#64 <;> simp [h0]
  have hP : ∀ (ps : SfPsetState) (a : BitVec 64),
      (UnivSafeSnapTcTotalBase.lkDecodePsetToSfPset (sfPsetToLkDecodePset ps)).mem a =
        ps.mem a := by
    intro ⟨entries, cap, len, es, ac⟩ a
    have hmap : List.map (fun x : LkExprPairEntryVal =>
        LkExprPairEntryVal.mk x.a x.b x.ha x.hb x.state) es = es := by
      induction es with | nil => rfl | cons _ _ ih => simp [ih]
    unfold SfPsetState.mem lkExprPsetBufFoot UnivSafeSnapTcTotalBase.lkDecodePsetToSfPset
      sfPsetToLkDecodePset
    simp only [List.map_map, Function.comp_def, hmap]
    by_cases h0 : entries = 0#64 <;> simp [h0]
  unfold SfTcCaches.mem UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches sfCachesToLkDecodeTc
  dsimp only; rw [hM, hM, hM, hM, hM, hP, hP]

public section

/-- Full-freeing `lk_tc_state_clear_caches(st)` spec over `lkExprMapClearExtSpec` &
`lkExprPsetClearExtSpec` (`lkDecExtOrDecodeSpec`). -/
@[expose] def lkTcStateClearCachesExt2Spec : Spec [i64] [] :=
  fun (st, ()) m Q _ =>
    ∃ (rt : BitVec 64) (R : Mem 64 → Prop),
      (cell64 st rt ⋆ R) m ∧
      lkCps lkExprMapClearExtSpec (rt, st + 40#64, ()) (fun () =>
      lkCps lkExprMapClearExtSpec (rt, st + 64#64, ()) (fun () =>
      lkCps lkExprMapClearExtSpec (rt, st + 88#64, ()) (fun () =>
      lkCps lkExprMapClearExtSpec (rt, st + 112#64, ()) (fun () =>
      lkCps lkExprMapClearExtSpec (rt, st + 136#64, ()) (fun () =>
      lkCps lkExprPsetClearExtSpec (rt, st + 160#64, ()) (fun () =>
      lkCps lkExprPsetClearExtSpec (rt, st + 184#64, ()) Q)))))) m

theorem lkTcStateClearCachesExt2Spec_mono : SpecMono lkTcStateClearCachesExt2Spec := by
  rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, R, hm, h⟩ hi
  refine ⟨rt, R, hm, ?_⟩
  exact lkCps_mono lkExprMapClearExtSpec_mono h fun () _ h =>
    lkCps_mono lkExprMapClearExtSpec_mono h fun () _ h =>
    lkCps_mono lkExprMapClearExtSpec_mono h fun () _ h =>
    lkCps_mono lkExprMapClearExtSpec_mono h fun () _ h =>
    lkCps_mono lkExprMapClearExtSpec_mono h fun () _ h =>
    lkCps_mono lkExprPsetClearExtSpec_mono h fun () _ h =>
    lkCps_mono lkExprPsetClearExtSpec_mono h hi

/-- Compiled C0 WP for `lk_tc_state_clear_caches.body` under `lkTcStateClearCachesExt2Spec`. -/
theorem lk_tc_state_clear_caches_ext2_wp (Γ : Env)
    (hMapC : Γ.Has "lk_expr_map_clear" lkExprMapClearExtSpec)
    (hPsetC : Γ.Has "lk_expr_pset_clear" lkExprPsetClearExtSpec) :
    ∀ xs m Q X, lkTcStateClearCachesExt2Spec xs m Q X →
      Func.wp Γ lk_tc_state_clear_caches.body xs m Q X := by
  dsimp [lk_tc_state_clear_caches]; rintro ⟨st, ⟨⟩⟩ m Q X ⟨rt, R, hm, h⟩
  unfold Func.wp lk_tc_state_clear_caches_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hMapC lkExprMapClearExtSpec_mono h fun () _ h => ?_
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hMapC lkExprMapClearExtSpec_mono h fun () _ h => ?_
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hMapC lkExprMapClearExtSpec_mono h fun () _ h => ?_
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hMapC lkExprMapClearExtSpec_mono h fun () _ h => ?_
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hMapC lkExprMapClearExtSpec_mono h fun () _ h => ?_
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hPsetC lkExprPsetClearExtSpec_mono h fun () _ h => ?_
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hPsetC; exact h

/-- Single `LkExprMap` clear step over `v2HeapInv` + `LkTwoZoneExtInv`. -/
theorem v2_exprMap_clear_step {rt mp : BitVec 64} {d : LkDecodeExprMapData}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hdInv : sfSafeExprMapInv (H, ext) d)
    (hInv : v2HeapInv H (bagAdd d.bag R))
    (hFr : LkExtFramed ext (d.mem (H, ext) mp ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) mp ⋆ F) m)
    (hQ : ∀ H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
      let d' : LkDecodeExprMapData :=
        { d with len := 0#64,
                 slots := (d.slots.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s) }
      sfSafeExprMapInv (H', ext) d' ∧ d'.bag = bagEmpty ∧
      v2HeapInv H' R ∧ LkExtFramed ext (d'.mem (H', ext) mp ⋆ F) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ d'.mem (H', ext) mp ⋆ F) m' →
      Q () m') :
    lkExprMapClearExtSpec (rt, mp, ()) m Q (fun _ _ _ _ => False) := by
  by_cases hes : d.es = 0#64
  · obtain ⟨hcap, hlen, hsl, htok⟩ := hdInv.1 hes
    have hBag0 : d.bag = bagEmpty := by simp [LkDecodeExprMapData.bag, hsl, bagOfExprMapSlots]
    rw [hBag0, bagAdd_empty_left] at hInv
    have hm1 : (lkExprMapMem mp 0#64 d.cap d.len ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m :=
      sep_mono (P := d.mem (H, ext) mp) (P' := lkExprMapMem mp 0#64 d.cap d.len)
        (fun _ hx => by
          unfold LkDecodeExprMapData.mem at hx; rw [ite_eq_left hes] at hx; exact hx.2.2)
        (by fperm hm : (d.mem (H, ext) mp ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
    refine ⟨0#64, d.cap, d.len, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F, hm1, ?_⟩
    rw [ite_eq_left rfl]; intro m' hm'
    let d0' : LkDecodeExprMapData :=
      { d with len := 0#64,
               slots := (d.slots.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s) }
    have hd'Eq : d0' = d := by cases d; dsimp only [d0'] at *; simp_all
    refine hQ H m' (LkHeapLeOn.refl _ H) (fun _ o h => ⟨o, h, rfl⟩)
      ⟨by change sfSafeExprMapInv (H, ext) d0'; rw [hd'Eq]; exact hdInv,
       by change d0'.bag = _; rw [hd'Eq]; exact hBag0, hInv,
       ce_extFramed_replace_mapClear hdInv hFr, ?_⟩
    change (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d0'.mem (H, ext) mp ⋆ F) m'
    rw [hd'Eq]
    have h0 := sep_mono (P := lkExprMapMem mp 0#64 d.cap 0#64) (P' := d.mem (H, ext) mp)
      (fun _ hx => by
        unfold LkDecodeExprMapData.mem; rw [ite_eq_left hes]; exact ⟨hsl, htok, hlen ▸ hx⟩)
      hm'
    fperm h0
  · obtain ⟨hcapPos, hpow, hcapLt, hleAc, hfitAc, htok, hslen, hlenLe, hcntLe, h01, _⟩ :=
      hdInv.2 hes
    obtain ⟨mZ, mRest, hu, hd, hmZ, hmRest⟩ := sep_iff.mp (by fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) mp ⋆ F)) m)
    obtain ⟨mD, mF, huD, hdD, hmD, hmF⟩ := sep_iff.mp hmRest
    unfold LkDecodeExprMapData.mem at hmD; rw [ite_eq_right hes, htok] at hmD
    obtain ⟨_, hfitM, hraw, hmSp⟩ := hmD
    have hmUnp : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        lkExprMapSlotsMem d.es [] ⋆
        lkExprMapSlotsMem (d.es + BitVec.ofNat 64 (0 * 24)) d.slots ⋆
        (lkExprMapMem mp d.es d.cap d.len ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) (allocCap (d.cap.toNat * 24)) ⋆
          F)) m := by
      have h0 := sep_iff.mpr ⟨mZ, mRest, hu, hd, hmZ, sep_iff.mpr ⟨mD, mF, huD, hdD, hmSp, hmF⟩⟩
      simp only [lkExprMapSlotsMem, Nat.zero_mul, BitVec.add_zero]
      rw [sep_emp]; fperm h0
    have hFrLoop : LkExtFramed ext (lkExprMapSlotsMem d.es [] ⋆
        lkExprMapSlotsMem (d.es + BitVec.ofNat 64 (0 * 24)) d.slots ⋆
        (lkExprMapMem mp d.es d.cap d.len ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) (allocCap (d.cap.toNat * 24)) ⋆
          F)) := by
      intro q c hqc mx hmx
      simp only [lkExprMapSlotsMem, Nat.zero_mul, BitVec.add_zero, emp_sep] at hmx
      obtain ⟨mD', mF', hu', hd', hmD', hmF'⟩ := sep_iff.mp (by fperm hmx :
        ((lkExprMapMem mp d.es d.cap d.len ⋆ lkExprMapSlotsMem d.es d.slots ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) (allocCap (d.cap.toNat * 24))) ⋆ F) mx)
      exact hFr q c hqc mx (sep_iff.mpr ⟨mD', mF', hu', hd', by
        unfold LkDecodeExprMapData.mem; rw [ite_eq_right hes, htok]
        exact ⟨hslen, hfitM, hraw, hmD'⟩, hmF'⟩)
    refine ⟨d.es, d.cap, d.len, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        lkExprMapSlotsMem d.es d.slots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) (allocCap (d.cap.toNat * 24)) ⋆ F,
      by simp only [lkExprMapSlotsMem, Nat.zero_mul, BitVec.add_zero, sep_emp] at hmUnp
         fperm hmUnp, ?_⟩
    rw [ite_eq_right hes]
    refine ⟨d.slots, hslen, by omega, ?_⟩
    refine ce_mapClear_loop_v2 [] d.slots H R m _ (by simp [hslen]; omega) hInv hFrLoop hmUnp
      fun H' m1 hle hsub hInv' hm1 => ?_
    refine ⟨d.len, LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        cell64 mp d.es ⋆ cell64 (mp + 8#64) d.cap ⋆
        lkExprMapSlotsMem d.es
          (d.slots.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s)
        ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) (allocCap (d.cap.toNat * 24)) ⋆ F,
      by unfold lkExprMapMem at hm1; simp only [List.nil_append] at hm1; fperm hm1,
      fun m2 hm2 => ?_⟩
    let d' : LkDecodeExprMapData :=
      { d with len := 0#64,
               slots := (d.slots.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s) }
    have hd'Inv : sfSafeExprMapInv (H', ext) d' :=
      ⟨fun h => absurd h hes, fun _ =>
        ⟨hcapPos, hpow, hcapLt, hleAc, hfitAc, htok, by simp [d', hslen], by simp [d'],
         by dsimp only [d']; rw [ce_countUsed_cleared_map]; exact Nat.zero_le _,
         fun s hs => by
           obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
           by_cases h1 : s0.st = 1#32
           · rw [ite_eq_left h1]; exact Or.inl rfl
           · rw [ite_eq_right h1]; exact h01 s0 hs0,
         fun s hs hs1 => by
           obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
           by_cases h1 : s0.st = 1#32
           · rw [ite_eq_left h1] at hs1; cases hs1
           · rw [ite_eq_right h1] at hs1; exact absurd hs1 h1⟩⟩
    have hm2Full : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ d'.mem (H', ext) mp ⋆ F) m2 := by
      obtain ⟨mZ2, mRest2, hu2, hd2, hmZ2, hmRest2⟩ := sep_iff.mp
        (by unfold lkExprMapMem; fperm hm2 :
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
          ((lkExprMapMem mp d.es d.cap 0#64 ⋆ lkExprMapSlotsMem d.es d'.slots ⋆
            lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) (allocCap (d.cap.toNat * 24))) ⋆ F))
        m2)
      obtain ⟨mD2, mF2, huD2, hdD2, hmD2, hmF2⟩ := sep_iff.mp hmRest2
      have hmD2' : d'.mem (H', ext) mp mD2 := by
        unfold LkDecodeExprMapData.mem; dsimp only [d']; rw [ite_eq_right hes, htok]
        exact ⟨by simp [hslen], hfitM, hraw, hmD2⟩
      have h3 := sep_iff.mpr ⟨mZ2, mRest2, hu2, hd2, hmZ2,
        sep_iff.mpr ⟨mD2, mF2, huD2, hdD2, hmD2', hmF2⟩⟩
      fperm h3
    exact hQ H' m2 hle hsub ⟨hd'Inv, ce_bag_cleared_map d.slots, hInv',
      ce_extFramed_replace_mapClear hdInv hFr, hm2Full⟩

/-- Single `LkExprPairSet` clear step over `v2HeapInv` + `LkTwoZoneExtInv`. -/
theorem v2_exprPset_clear_step {rt sp : BitVec 64} {d : LkDecodeExprPsetData}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hdInv : sfSafeExprPsetInv (H, ext) d)
    (hInv : v2HeapInv H (bagAdd d.bag R))
    (hFr : LkExtFramed ext (d.mem (H, ext) sp ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) sp ⋆ F) m)
    (hQ : ∀ H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
      let d' : LkDecodeExprPsetData :=
        { d with len := 0#64,
                 slots := (d.slots.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s) }
      sfSafeExprPsetInv (H', ext) d' ∧ d'.bag = bagEmpty ∧
      v2HeapInv H' R ∧ LkExtFramed ext (d'.mem (H', ext) sp ⋆ F) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ d'.mem (H', ext) sp ⋆ F) m' →
      Q () m') :
    lkExprPsetClearExtSpec (rt, sp, ()) m Q (fun _ _ _ _ => False) := by
  by_cases hes : d.es = 0#64
  · obtain ⟨hcap, hlen, hsl, htok⟩ := hdInv.1 hes
    have hBag0 : d.bag = bagEmpty := by simp [LkDecodeExprPsetData.bag, hsl, bagOfExprPsetSlots]
    rw [hBag0, bagAdd_empty_left] at hInv
    have hm1 : (lkExprPsetMem sp 0#64 d.cap d.len ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m :=
      sep_mono (P := d.mem (H, ext) sp) (P' := lkExprPsetMem sp 0#64 d.cap d.len)
        (fun _ hx => by
          unfold LkDecodeExprPsetData.mem at hx; rw [ite_eq_left hes] at hx; exact hx.2.2)
        (by fperm hm : (d.mem (H, ext) sp ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
    refine ⟨0#64, d.cap, d.len, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F, hm1, ?_⟩
    rw [ite_eq_left rfl]; intro m' hm'
    let d0' : LkDecodeExprPsetData :=
      { d with len := 0#64,
               slots := (d.slots.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s) }
    have hd'Eq : d0' = d := by cases d; dsimp only [d0'] at *; simp_all
    refine hQ H m' (LkHeapLeOn.refl _ H) (fun _ o h => ⟨o, h, rfl⟩)
      ⟨by change sfSafeExprPsetInv (H, ext) d0'; rw [hd'Eq]; exact hdInv,
       by change d0'.bag = _; rw [hd'Eq]; exact hBag0, hInv,
       ce_extFramed_replace_psetClear hdInv hFr, ?_⟩
    change (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d0'.mem (H, ext) sp ⋆ F) m'
    rw [hd'Eq]
    have h0 := sep_mono (P := lkExprPsetMem sp 0#64 d.cap 0#64) (P' := d.mem (H, ext) sp)
      (fun _ hx => by
        unfold LkDecodeExprPsetData.mem; rw [ite_eq_left hes]; exact ⟨hsl, htok, hlen ▸ hx⟩)
      hm'
    fperm h0
  · obtain ⟨hcapPos, hpow, hcapLt, hleAc, hfitAc, htok, hslen, hlenLe, hcntLe, h01, _⟩ :=
      hdInv.2 hes
    obtain ⟨mZ, mRest, hu, hd, hmZ, hmRest⟩ := sep_iff.mp (by fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) sp ⋆ F)) m)
    obtain ⟨mD, mF, huD, hdD, hmD, hmF⟩ := sep_iff.mp hmRest
    unfold LkDecodeExprPsetData.mem at hmD; rw [ite_eq_right hes, htok] at hmD
    obtain ⟨_, hfitM, hraw, hmSp⟩ := hmD
    have hmUnp : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        lkExprPsetSlotsMem d.es [] ⋆
        lkExprPsetSlotsMem (d.es + BitVec.ofNat 64 (0 * 32)) d.slots ⋆
        (lkExprPsetMem sp d.es d.cap d.len ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆
          F)) m := by
      have h0 := sep_iff.mpr ⟨mZ, mRest, hu, hd, hmZ, sep_iff.mpr ⟨mD, mF, huD, hdD, hmSp, hmF⟩⟩
      simp only [lkExprPsetSlotsMem, Nat.zero_mul, BitVec.add_zero]
      rw [sep_emp]; fperm h0
    have hFrLoop : LkExtFramed ext (lkExprPsetSlotsMem d.es [] ⋆
        lkExprPsetSlotsMem (d.es + BitVec.ofNat 64 (0 * 32)) d.slots ⋆
        (lkExprPsetMem sp d.es d.cap d.len ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆
          F)) := by
      intro q c hqc mx hmx
      simp only [lkExprPsetSlotsMem, Nat.zero_mul, BitVec.add_zero, emp_sep] at hmx
      obtain ⟨mD', mF', hu', hd', hmD', hmF'⟩ := sep_iff.mp (by fperm hmx :
        ((lkExprPsetMem sp d.es d.cap d.len ⋆ lkExprPsetSlotsMem d.es d.slots ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) ⋆ F) mx)
      exact hFr q c hqc mx (sep_iff.mpr ⟨mD', mF', hu', hd', by
        unfold LkDecodeExprPsetData.mem; rw [ite_eq_right hes, htok]
        exact ⟨hslen, hfitM, hraw, hmD'⟩, hmF'⟩)
    refine ⟨d.es, d.cap, d.len, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        lkExprPsetSlotsMem d.es d.slots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆ F,
      by simp only [lkExprPsetSlotsMem, Nat.zero_mul, BitVec.add_zero, sep_emp] at hmUnp
         fperm hmUnp, ?_⟩
    rw [ite_eq_right hes]
    refine ⟨d.slots, hslen, by omega, ?_⟩
    refine ce_psetClear_loop_v2 [] d.slots H R m _ (by simp [hslen]; omega) hInv hFrLoop hmUnp
      fun H' m1 hle hsub hInv' hm1 => ?_
    refine ⟨d.len, LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        cell64 sp d.es ⋆ cell64 (sp + 8#64) d.cap ⋆
        lkExprPsetSlotsMem d.es
          (d.slots.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s)
        ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆ F,
      by unfold lkExprPsetMem at hm1; simp only [List.nil_append] at hm1; fperm hm1,
      fun m2 hm2 => ?_⟩
    let d' : LkDecodeExprPsetData :=
      { d with len := 0#64,
               slots := (d.slots.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s) }
    have hd'Inv : sfSafeExprPsetInv (H', ext) d' :=
      ⟨fun h => absurd h hes, fun _ =>
        ⟨hcapPos, hpow, hcapLt, hleAc, hfitAc, htok, by simp [d', hslen], by simp [d'],
         by dsimp only [d']; rw [ce_countUsed_cleared_pset]; exact Nat.zero_le _,
         fun s hs => by
           obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
           by_cases h1 : s0.st = 1#64
           · rw [ite_eq_left h1]; exact Or.inl rfl
           · rw [ite_eq_right h1]; exact h01 s0 hs0,
         fun s hs hs1 => by
           obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
           by_cases h1 : s0.st = 1#64
           · rw [ite_eq_left h1] at hs1; cases hs1
           · rw [ite_eq_right h1] at hs1; exact absurd hs1 h1⟩⟩
    have hm2Full : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ d'.mem (H', ext) sp ⋆ F) m2 := by
      obtain ⟨mZ2, mRest2, hu2, hd2, hmZ2, hmRest2⟩ := sep_iff.mp
        (by unfold lkExprPsetMem; fperm hm2 :
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
          ((lkExprPsetMem sp d.es d.cap 0#64 ⋆ lkExprPsetSlotsMem d.es d'.slots ⋆
            lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) ⋆ F))
        m2)
      obtain ⟨mD2, mF2, huD2, hdD2, hmD2, hmF2⟩ := sep_iff.mp hmRest2
      have hmD2' : d'.mem (H', ext) sp mD2 := by
        unfold LkDecodeExprPsetData.mem; dsimp only [d']; rw [ite_eq_right hes, htok]
        exact ⟨by simp [hslen], hfitM, hraw, hmD2⟩
      have h3 := sep_iff.mpr ⟨mZ2, mRest2, hu2, hd2, hmZ2,
        sep_iff.mpr ⟨mD2, mF2, huD2, hdD2, hmD2', hmF2⟩⟩
      fperm h3
    exact hQ H' m2 hle hsub ⟨hd'Inv, ce_bag_cleared_pset d.slots, hInv',
      ce_extFramed_replace_psetClear hdInv hFr, hm2Full⟩

end

private theorem ce_mapInv_mono_ext {ext : AllocMap} {H1 H2 : LkHeapMap}
    {d : LkDecodeExprMapData} {Rsub : Bag} (hleB : ∀ q, d.bag q ≤ Rsub q)
    (hle : LkHeapLeOn (HeapReach H1 (rcSupp Rsub)) H1 H2)
    (h : sfSafeExprMapInv (H1, ext) d) : sfSafeExprMapInv (H2, ext) d :=
  ⟨h.1, fun hne => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hlive⟩ := h.2 hne
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun s hs hs1 => ?_⟩
    obtain ⟨⟨ek, hek⟩, ⟨ev, hev⟩⟩ := hlive s hs hs1
    have hpos : 0 < d.bag s.key ∧ 0 < d.bag s.val := by
      unfold LkDecodeExprMapData.bag; generalize d.slots = ss at hs ⊢
      induction ss with
      | nil => cases hs
      | cons x xs ih =>
        dsimp only [bagOfExprMapSlots]
        rcases List.mem_cons.mp hs with rfl | htl
        · rw [ite_eq_left hs1]
          exact ⟨bagAdd_pos_left (bagSingle_pos _),
                 bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))⟩
        · have ⟨h1, h2⟩ := ih htl
          by_cases hx : x.st = 1#32
          · rw [ite_eq_left hx]
            exact ⟨bagAdd_pos_right (bagAdd_pos_right h1), bagAdd_pos_right (bagAdd_pos_right h2)⟩
          · rw [ite_eq_right hx]; exact ⟨h1, h2⟩
    exact ⟨⟨ek, liveExprIn_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (Nat.lt_of_lt_of_le hpos.1 (hleB _))) hek⟩,
      ⟨ev, liveExprIn_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (Nat.lt_of_lt_of_le hpos.2 (hleB _))) hev⟩⟩⟩

private theorem ce_psetInv_mono_ext {ext : AllocMap} {H1 H2 : LkHeapMap}
    {d : LkDecodeExprPsetData} {Rsub : Bag} (hleB : ∀ q, d.bag q ≤ Rsub q)
    (hle : LkHeapLeOn (HeapReach H1 (rcSupp Rsub)) H1 H2)
    (h : sfSafeExprPsetInv (H1, ext) d) : sfSafeExprPsetInv (H2, ext) d :=
  ⟨h.1, fun hne => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hlive⟩ := h.2 hne
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun s hs hs1 => ?_⟩
    obtain ⟨⟨ea, hea⟩, ⟨eb, heb⟩⟩ := hlive s hs hs1
    have hpos : 0 < d.bag s.a ∧ 0 < d.bag s.b := by
      unfold LkDecodeExprPsetData.bag; generalize d.slots = ss at hs ⊢
      induction ss with
      | nil => cases hs
      | cons x xs ih =>
        dsimp only [bagOfExprPsetSlots]
        rcases List.mem_cons.mp hs with rfl | htl
        · rw [ite_eq_left hs1]
          exact ⟨bagAdd_pos_left (bagSingle_pos _),
                 bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))⟩
        · have ⟨h1, h2⟩ := ih htl
          by_cases hx : x.st = 1#64
          · rw [ite_eq_left hx]
            exact ⟨bagAdd_pos_right (bagAdd_pos_right h1), bagAdd_pos_right (bagAdd_pos_right h2)⟩
          · rw [ite_eq_right hx]; exact ⟨h1, h2⟩
    exact ⟨⟨ea, liveExprIn_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (Nat.lt_of_lt_of_le hpos.1 (hleB _))) hea⟩,
      ⟨eb, liveExprIn_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (Nat.lt_of_lt_of_le hpos.2 (hleB _))) heb⟩⟩⟩

private theorem ce_mapMem_heap_eq {ext : AllocMap} {H1 H2 : LkHeapMap}
    {d : LkDecodeExprMapData} {p : BitVec 64} :
    d.mem (H1, ext) p = d.mem (H2, ext) p := by
  funext mx; unfold LkDecodeExprMapData.mem
  by_cases h0 : d.es = 0#64 <;> simp [h0, lkDecodeModel, lkDecodeRawLive]

private theorem ce_psetMem_heap_eq {ext : AllocMap} {H1 H2 : LkHeapMap}
    {d : LkDecodeExprPsetData} {p : BitVec 64} :
    d.mem (H1, ext) p = d.mem (H2, ext) p := by
  funext mx; unfold LkDecodeExprPsetData.mem
  by_cases h0 : d.es = 0#64 <;> simp [h0, lkDecodeModel, lkDecodeRawLive]

private def ceClearMap (d : LkDecodeExprMapData) : LkDecodeExprMapData :=
  { d with len := 0#64,
           slots := (d.slots.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s) }

private def ceClearPset (d : LkDecodeExprPsetData) : LkDecodeExprPsetData :=
  { d with len := 0#64,
           slots := (d.slots.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s) }

private theorem ce_cleared_mapInv_any {ext : AllocMap} {H1 H2 : LkHeapMap}
    {d : LkDecodeExprMapData}
    (h1 : sfSafeExprMapInv (H1, ext) (ceClearMap d)) :
    sfSafeExprMapInv (H2, ext) (ceClearMap d) :=
  ⟨h1.1, fun hne => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩ := h1.2 hne
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun s hs hs1 => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
      by_cases hx1 : x.st = 1#32
      · rw [ite_eq_left hx1] at hs1; cases hs1
      · rw [ite_eq_right hx1] at hs1; exact absurd hs1 hx1⟩⟩

private theorem ce_cleared_psetInv_any {ext : AllocMap} {H1 H2 : LkHeapMap}
    {d : LkDecodeExprPsetData}
    (h1 : sfSafeExprPsetInv (H1, ext) (ceClearPset d)) :
    sfSafeExprPsetInv (H2, ext) (ceClearPset d) :=
  ⟨h1.1, fun hne => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩ := h1.2 hne
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun s hs hs1 => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
      by_cases hx1 : x.st = 1#64
      · rw [ite_eq_left hx1] at hs1; cases hs1
      · rw [ite_eq_right hx1] at hs1; exact absurd hs1 hx1⟩⟩

private theorem ce_clear_tail4 {rt stRaw : BitVec 64} {c3 c4 : LkDecodeExprMapData}
    {s0 s1 : LkDecodeExprPsetData} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hc3 : sfSafeExprMapInv (H, ext) c3) (hc4 : sfSafeExprMapInv (H, ext) c4)
    (hs0 : sfSafeExprPsetInv (H, ext) s0) (hs1 : sfSafeExprPsetInv (H, ext) s1)
    (hInv : v2HeapInv H (bagAdd c3.bag (bagAdd c4.bag (bagAdd s0.bag (bagAdd s1.bag R)))))
    (hFr : LkExtFramed ext (c3.mem (H, ext) (stRaw + 112#64) ⋆ c4.mem (H, ext) (stRaw + 136#64) ⋆
      s0.mem (H, ext) (stRaw + 160#64) ⋆ s1.mem (H, ext) (stRaw + 184#64) ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ c3.mem (H, ext) (stRaw + 112#64) ⋆
      c4.mem (H, ext) (stRaw + 136#64) ⋆ s0.mem (H, ext) (stRaw + 160#64) ⋆
      s1.mem (H, ext) (stRaw + 184#64) ⋆ F) m)
    (hQ : ∀ H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
      sfSafeExprMapInv (H', ext) (ceClearMap c3) ∧ (ceClearMap c3).bag = bagEmpty ∧
      sfSafeExprMapInv (H', ext) (ceClearMap c4) ∧ (ceClearMap c4).bag = bagEmpty ∧
      sfSafeExprPsetInv (H', ext) (ceClearPset s0) ∧ (ceClearPset s0).bag = bagEmpty ∧
      sfSafeExprPsetInv (H', ext) (ceClearPset s1) ∧ (ceClearPset s1).bag = bagEmpty ∧
      v2HeapInv H' R ∧
      LkExtFramed ext ((ceClearMap c3).mem (H', ext) (stRaw + 112#64) ⋆
        (ceClearMap c4).mem (H', ext) (stRaw + 136#64) ⋆
        (ceClearPset s0).mem (H', ext) (stRaw + 160#64) ⋆
        (ceClearPset s1).mem (H', ext) (stRaw + 184#64) ⋆ F) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        (ceClearMap c3).mem (H', ext) (stRaw + 112#64) ⋆
        (ceClearMap c4).mem (H', ext) (stRaw + 136#64) ⋆
        (ceClearPset s0).mem (H', ext) (stRaw + 160#64) ⋆
        (ceClearPset s1).mem (H', ext) (stRaw + 184#64) ⋆ F) m' → Q () m') :
    lkCps lkExprMapClearExtSpec (rt, stRaw + 112#64, ()) (fun () =>
    lkCps lkExprMapClearExtSpec (rt, stRaw + 136#64, ()) (fun () =>
    lkCps lkExprPsetClearExtSpec (rt, stRaw + 160#64, ()) (fun () =>
    lkCps lkExprPsetClearExtSpec (rt, stRaw + 184#64, ()) Q))) m := by
  refine v2_exprMap_clear_step
    (F := c4.mem (H, ext) (stRaw + 136#64) ⋆ s0.mem (H, ext) (stRaw + 160#64) ⋆
      s1.mem (H, ext) (stRaw + 184#64) ⋆ F)
    hc3 hInv (fun q c hqc mx hmx => hFr q c hqc mx (by fperm hmx)) (by fperm hm)
    fun H1 m1 hle1 hsub1 ⟨hc3', hb3', hInv1, hFr1, hm1⟩ => ?_
  have hc4_1 := ce_mapInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle1 hc4
  have hs0_1 := ce_psetInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle1 hs0
  have hs1_1 := ce_psetInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle1 hs1
  simp only [ce_mapMem_heap_eq (H1 := H) (H2 := H1),
    ce_psetMem_heap_eq (H1 := H) (H2 := H1)] at hFr1 hm1
  refine v2_exprMap_clear_step
    (F := (ceClearMap c3).mem (H1, ext) (stRaw + 112#64) ⋆ s0.mem (H1, ext) (stRaw + 160#64) ⋆
      s1.mem (H1, ext) (stRaw + 184#64) ⋆ F)
    hc4_1 hInv1
    (fun q c hqc mx hmx => hFr1 q c hqc mx (by dsimp only [ceClearMap] at hmx; fperm hmx))
    (by dsimp only [ceClearMap]; fperm hm1)
    fun H2 m2 hle2 hsub2 ⟨hc4', hb4', hInv2, hFr2, hm2⟩ => ?_
  have hs0_2 := ce_psetInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle2 hs0_1
  have hs1_2 := ce_psetInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle2 hs1_1
  simp only [ce_mapMem_heap_eq (H1 := H1) (H2 := H2),
    ce_psetMem_heap_eq (H1 := H1) (H2 := H2)] at hFr2 hm2
  refine v2_exprPset_clear_step
    (F := (ceClearMap c3).mem (H2, ext) (stRaw + 112#64) ⋆
      (ceClearMap c4).mem (H2, ext) (stRaw + 136#64) ⋆ s1.mem (H2, ext) (stRaw + 184#64) ⋆ F)
    hs0_2 hInv2
    (fun q c hqc mx hmx => hFr2 q c hqc mx (by dsimp only [ceClearMap] at hmx; fperm hmx))
    (by dsimp only [ceClearMap]; fperm hm2)
    fun H3 m3 hle3 hsub3 ⟨hs0', hsb0', hInv3, hFr3, hm3⟩ => ?_
  have hs1_3 := ce_psetInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle3 hs1_2
  simp only [ce_mapMem_heap_eq (H1 := H2) (H2 := H3),
    ce_psetMem_heap_eq (H1 := H2) (H2 := H3)] at hFr3 hm3
  refine v2_exprPset_clear_step
    (F := (ceClearMap c3).mem (H3, ext) (stRaw + 112#64) ⋆
      (ceClearMap c4).mem (H3, ext) (stRaw + 136#64) ⋆
      (ceClearPset s0).mem (H3, ext) (stRaw + 160#64) ⋆ F)
    hs1_3 hInv3
    (fun q c hqc mx hmx => hFr3 q c hqc mx (by dsimp only [ceClearPset] at hmx; fperm hmx))
    (by dsimp only [ceClearPset]; fperm hm3)
    fun H4 m4 hle4 hsub4 ⟨hs1', hsb1', hInv4, hFr4, hm4⟩ => ?_
  simp only [ce_mapMem_heap_eq (H1 := H3) (H2 := H4),
    ce_psetMem_heap_eq (H1 := H3) (H2 := H4)] at hFr4 hm4
  have w1 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
    hle1.anti (fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have w2 : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2 :=
    hle2.anti (fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have w3 : LkHeapLeOn (HeapReach H2 (rcSupp R)) H2 H3 :=
    hle3.anti (fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hle04 := lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans w1 w2) w3)
    hle4
  have hsub04 : ∀ p o', H4 p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay := fun p o' hp' =>
    let ⟨o3, h3, p3⟩ := hsub4 p o' hp'; let ⟨o2, h2, p2⟩ := hsub3 p o3 h3
    let ⟨o1, h1, p1⟩ := hsub2 p o2 h2; let ⟨o0, h0, p0⟩ := hsub1 p o1 h1
    ⟨o0, h0, p3.trans (p2.trans (p1.trans p0))⟩
  have hFr4' : LkExtFramed ext ((ceClearMap c3).mem (H4, ext) (stRaw + 112#64) ⋆
      (ceClearMap c4).mem (H4, ext) (stRaw + 136#64) ⋆
      (ceClearPset s0).mem (H4, ext) (stRaw + 160#64) ⋆
      (ceClearPset s1).mem (H4, ext) (stRaw + 184#64) ⋆ F) := fun q c hqc mx hmx =>
    hFr4 q c hqc mx (by dsimp only [ceClearPset] at hmx; fperm hmx)
  exact hQ H4 m4 hle04 hsub04
    ⟨ce_cleared_mapInv_any hc3', hb3', ce_cleared_mapInv_any hc4', hb4',
     ce_cleared_psetInv_any hs0', hsb0', hs1', hsb1', hInv4, hFr4',
     by dsimp only [ceClearPset]; fperm hm4⟩

public section

/-- Full `lk_tc_state_clear_caches` discharge of `v2TcClearCachesSpec` directly from
`lkTcStateClearCachesExt2Spec` (`0` leaks, `0` double-free, `XPost := False`)! -/
theorem v2TcClearCaches_of_ext2 {stRaw : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    (hs : v2TcClearCachesSpec (stRaw, ()) m Q X) :
    lkTcStateClearCachesExt2Spec (stRaw, ()) m Q (fun _ _ _ _ => False) := by
  rcases hs with ⟨rt, pool, envRaw, H, ext, R, td, F, hTc, hInv, hFr, hm, hQ⟩
  rcases hTc with ⟨hstNe, hngNe, ⟨pfxNm, _, hng⟩, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩
  have hBagSplit : bagAdd td.bag R =
      bagAdd td.c0.bag (bagAdd td.c1.bag (bagAdd td.c2.bag (bagAdd td.c3.bag
        (bagAdd td.c4.bag (bagAdd td.s0.bag (bagAdd td.s1.bag
          (bagAdd (bagSingle td.ngPfx) R))))))) := by
    funext q; unfold LkDecodeTcStateData.bag bagAdd; omega
  rw [hBagSplit] at hInv
  refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm; fperm hm, ?_⟩
  let Fhdr := cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
    lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cell64 (stRaw + 208#64) td.envVer ⋆ F
  have hFr0 : LkExtFramed ext (td.c0.mem (H, ext) (stRaw + 40#64) ⋆
      (td.c1.mem (H, ext) (stRaw + 64#64) ⋆ td.c2.mem (H, ext) (stRaw + 88#64) ⋆
       td.c3.mem (H, ext) (stRaw + 112#64) ⋆ td.c4.mem (H, ext) (stRaw + 136#64) ⋆
       td.s0.mem (H, ext) (stRaw + 160#64) ⋆ td.s1.mem (H, ext) (stRaw + 184#64) ⋆ Fhdr)) :=
    fun q c hqc mx hmx => hFr q c hqc mx
      (by unfold LkDecodeTcStateData.mem; dsimp only [Fhdr] at hmx; fperm hmx)
  refine v2_exprMap_clear_step hc0 hInv hFr0
    (by unfold LkDecodeTcStateData.mem at hm; dsimp only [Fhdr]; fperm hm)
    fun H1 m1 hle1 hsub1 ⟨hc0', hb0', hInv1, hFr1, hm1⟩ => ?_
  have hc1_1 := ce_mapInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle1 hc1
  have hc2_1 := ce_mapInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle1 hc2
  have hc3_1 := ce_mapInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle1 hc3
  have hc4_1 := ce_mapInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle1 hc4
  have hs0_1 := ce_psetInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle1 hs0
  have hs1_1 := ce_psetInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle1 hs1
  have hng_1 : LiveNameIn H1 td.ngPfx pfxNm := liveNameIn_mono_on hle1 (heapClosed_reach _ _)
    (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd, bagSingle]; simp only [↓reduceIte]; omega))
    hng
  simp only [ce_mapMem_heap_eq (H1 := H) (H2 := H1),
    ce_psetMem_heap_eq (H1 := H) (H2 := H1)] at hFr1 hm1
  refine v2_exprMap_clear_step
    (F := (ceClearMap td.c0).mem (H1, ext) (stRaw + 40#64) ⋆ td.c2.mem (H1, ext) (stRaw + 88#64) ⋆
      td.c3.mem (H1, ext) (stRaw + 112#64) ⋆ td.c4.mem (H1, ext) (stRaw + 136#64) ⋆
      td.s0.mem (H1, ext) (stRaw + 160#64) ⋆ td.s1.mem (H1, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc1_1 hInv1
    (fun q c hqc mx hmx => hFr1 q c hqc mx (by dsimp only [ceClearMap] at hmx; fperm hmx))
    (by dsimp only [ceClearMap]; fperm hm1)
    fun H2 m2 hle2 hsub2 ⟨hc1', hb1', hInv2, hFr2, hm2⟩ => ?_
  have hc2_2 := ce_mapInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle2 hc2_1
  have hc3_2 := ce_mapInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle2 hc3_1
  have hc4_2 := ce_mapInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle2 hc4_1
  have hs0_2 := ce_psetInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle2 hs0_1
  have hs1_2 := ce_psetInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle2 hs1_1
  have hng_2 : LiveNameIn H2 td.ngPfx pfxNm := liveNameIn_mono_on hle2 (heapClosed_reach _ _)
    (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd, bagSingle]; simp only [↓reduceIte]; omega))
    hng_1
  simp only [ce_mapMem_heap_eq (H1 := H1) (H2 := H2),
    ce_psetMem_heap_eq (H1 := H1) (H2 := H2)] at hFr2 hm2
  refine v2_exprMap_clear_step
    (F := (ceClearMap td.c0).mem (H2, ext) (stRaw + 40#64) ⋆
      (ceClearMap td.c1).mem (H2, ext) (stRaw + 64#64) ⋆ td.c3.mem (H2, ext) (stRaw + 112#64) ⋆
      td.c4.mem (H2, ext) (stRaw + 136#64) ⋆ td.s0.mem (H2, ext) (stRaw + 160#64) ⋆
      td.s1.mem (H2, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc2_2 hInv2
    (fun q c hqc mx hmx => hFr2 q c hqc mx (by dsimp only [ceClearMap] at hmx; fperm hmx))
    (by dsimp only [ceClearMap]; fperm hm2)
    fun H3 m3 hle3 hsub3 ⟨hc2', hb2', hInv3, hFr3, hm3⟩ => ?_
  have hc3_3 := ce_mapInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle3 hc3_2
  have hc4_3 := ce_mapInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle3 hc4_2
  have hs0_3 := ce_psetInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle3 hs0_2
  have hs1_3 := ce_psetInv_mono_ext (fun q => by dsimp only [bagAdd]; omega) hle3 hs1_2
  have hng_3 : LiveNameIn H3 td.ngPfx pfxNm := liveNameIn_mono_on hle3 (heapClosed_reach _ _)
    (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd, bagSingle]; simp only [↓reduceIte]; omega))
    hng_2
  simp only [ce_mapMem_heap_eq (H1 := H2) (H2 := H3),
    ce_psetMem_heap_eq (H1 := H2) (H2 := H3)] at hFr3 hm3
  let Fpre := (ceClearMap td.c0).mem (H3, ext) (stRaw + 40#64) ⋆
    (ceClearMap td.c1).mem (H3, ext) (stRaw + 64#64) ⋆
    (ceClearMap td.c2).mem (H3, ext) (stRaw + 88#64) ⋆ Fhdr
  refine ce_clear_tail4 (F := Fpre) hc3_3 hc4_3 hs0_3 hs1_3 hInv3
    (fun q c hqc mx hmx => hFr3 q c hqc mx (by dsimp only [Fpre, ceClearMap] at hmx; fperm hmx))
    (by dsimp only [Fpre, ceClearMap]; fperm hm3)
    fun H7 m7 hle37 hsub37
      ⟨hc3', hb3', hc4', hb4', hs0', hsb0', hs1', hsb1', hInv7, hFr7, hm7⟩ => ?_
  have hng_7 : LiveNameIn H7 td.ngPfx pfxNm := liveNameIn_mono_on hle37 (heapClosed_reach _ _)
    (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd, bagSingle]; simp only [↓reduceIte]; omega))
    hng_3
  let td' : LkDecodeTcStateData :=
    { td with c0 := ceClearMap td.c0, c1 := ceClearMap td.c1, c2 := ceClearMap td.c2,
              c3 := ceClearMap td.c3, c4 := ceClearMap td.c4,
              s0 := ceClearPset td.s0, s1 := ceClearPset td.s1 }
  have hTc' : sfSafeTcInv (H7, ext) stRaw envRaw td' :=
    ⟨hstNe, hngNe, ⟨pfxNm, hngNe, hng_7⟩,
     ce_cleared_mapInv_any hc0', ce_cleared_mapInv_any hc1',
     ce_cleared_mapInv_any hc2', hc3', hc4', hs0', hs1'⟩
  have hTd'Bag : td'.bag = bagSingle td.ngPfx := by
    unfold LkDecodeTcStateData.bag; dsimp only [td']
    change (ceClearMap td.c0).bag = bagEmpty at hb0'
    change (ceClearMap td.c1).bag = bagEmpty at hb1'
    change (ceClearMap td.c2).bag = bagEmpty at hb2'
    rw [hb0', hb1', hb2', hb3', hb4', hsb0', hsb1']
    funext q; simp [bagAdd, bagEmpty]
  have w1 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
    hle1.anti (fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have w2 : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2 :=
    hle2.anti (fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have w3 : LkHeapLeOn (HeapReach H2 (rcSupp R)) H2 H3 :=
    hle3.anti (fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have w37 : LkHeapLeOn (HeapReach H3 (rcSupp R)) H3 H7 :=
    hle37.anti (fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hle07 := lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans w1 w2) w3)
    w37
  have hsub07 : ∀ p o', H7 p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay := fun p o' hp' =>
    let ⟨o3, h3, p3⟩ := hsub37 p o' hp'; let ⟨o2, h2, p2⟩ := hsub3 p o3 h3
    let ⟨o1, h1, p1⟩ := hsub2 p o2 h2; let ⟨o0, h0, p0⟩ := hsub1 p o1 h1
    ⟨o0, h0, p3.trans (p2.trans (p1.trans p0))⟩
  have hFpreEq : Fpre = ((ceClearMap td.c0).mem (H7, ext) (stRaw + 40#64) ⋆
      (ceClearMap td.c1).mem (H7, ext) (stRaw + 64#64) ⋆
      (ceClearMap td.c2).mem (H7, ext) (stRaw + 88#64) ⋆ Fhdr) := by
    dsimp only [Fpre]; simp only [ce_mapMem_heap_eq (H1 := H3) (H2 := H7)]
  rw [hFpreEq] at hFr7 hm7
  have hFr' : LkExtFramed ext (td'.mem (H7, ext) stRaw rt pool envRaw ⋆ F) := fun q c hqc mx hmx =>
    hFr7 q c hqc mx (by
      unfold LkDecodeTcStateData.mem at hmx; dsimp only [td', Fhdr] at hmx ⊢; fperm hmx)
  have hm7' : (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext ⋆
      td'.mem (H7, ext) stRaw rt pool envRaw ⋆ F) m7 := by
    unfold LkDecodeTcStateData.mem; dsimp only [td', Fhdr] at hm7 ⊢; fperm hm7
  exact hQ H7 td' m7 hle07 hsub07 rfl rfl rfl ⟨hTc', hTd'Bag ▸ hInv7, hFr'⟩ hm7'

/-- **Direct `SfMemSafeCachesWf` → `lk_tc_state_clear_caches` Total Safety
(`sfMemSafeCachesWf_clear_caches_safe`):**
Runs `lk_tc_state_clear_caches` directly from any `SfMemSafeCachesWf H R_pin cs` state and exits
cleanly back to `LkDecodeTcStateData` with ZERO leaks, ZERO double-free, and `XPost := False`! -/
theorem sfMemSafeCachesWf_clear_caches_safe {rt pool envRaw stRaw ngPfx ngIdx envVer : BitVec 64}
    {pfxNm : LkName} {H : LkHeapMap} {ext : AllocMap} {R_pin R : Bag} {cs : SfTcCaches}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hstNe : stRaw ≠ 0#64) (hng : LiveNameIn H ngPfx pfxNm)
    (hcs : SfMemSafeCachesWf H R_pin cs)
    (hBufSub : ∀ q c, cs.bufLive q = some c → ext q = some c)
    (hInv : v2HeapInv H (bagAdd (fun p => sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) R))
    (hFr : LkExtFramed ext
      ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
        cell64 (stRaw + 208#64) envVer) ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
       lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
       cell64 (stRaw + 208#64) envVer) ⋆ F) m)
    (hQ : ∀ (H' : LkHeapMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      v2TcCacheBufs td' = cs.bufLive →
      td'.ngIdx = ngIdx → td'.envVer = envVer →
      sfSafeTcInv (H', ext) stRaw envRaw td' →
      v2HeapInv H' (bagAdd td'.bag R) →
      LkExtFramed ext (td'.mem (H', ext) stRaw rt pool envRaw ⋆ F) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        td'.mem (H', ext) stRaw rt pool envRaw ⋆ F) m' →
      Q () m') :
    lkTcStateClearCachesExt2Spec (stRaw, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨mZ, mRest, hu, hd, hmZ, hmRest⟩ := sep_iff.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
        cell64 (stRaw + 208#64) envVer) ⋆ F)) m)
  obtain ⟨mTd, mF, huTd, hdTd, hmTd, hmF⟩ := sep_iff.mp hmRest
  obtain ⟨hTc, hBufEq, hBagLe, hmTdDec⟩ :=
    sfMemSafeCachesWf_to_lkDecodeTc hstNe hng hcs hBufSub
      (fun _ _ h => ce_ext_some_bounds hmZ h) hmTd
  let td := sfCachesToLkDecodeTc cs ngPfx ngIdx envVer
  have hInvTd : v2HeapInv H (bagAdd td.bag R) :=
    v2HeapInv_weaken (fun p => by dsimp only [bagAdd, td]; have := hBagLe p; omega) hInv
  have hFrTd : LkExtFramed ext (td.mem (H, ext) stRaw rt pool envRaw ⋆ F) := by
    intro q c hqc mx hmx
    obtain ⟨mT', mF', hu', hd', hmT', hmF'⟩ := sep_iff.mp hmx
    have ⟨_, _, _, hBack⟩ := UnivSafeSnapTcTotalBase.sfSafeTcInv_to_sfTcCaches hTc hmT'
    rw [ce_cachesMem_roundtrip] at hBack
    exact hFr q c hqc mx (sep_iff.mpr ⟨mT', mF', hu', hd', hBack, hmF'⟩)
  have hmDecAll : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ F) m := by
    have h0 := sep_iff.mpr ⟨mZ, mRest, hu, hd, hmZ, sep_iff.mpr ⟨mTd, mF, huTd, hdTd, hmTdDec, hmF⟩⟩
    fperm h0
  exact v2TcClearCaches_of_ext2 (X := fun _ _ _ _ => False)
    ⟨rt, pool, envRaw, H, ext, R, td, F, hTc, hInvTd, hFrTd, hmDecAll,
     fun H' td' m' hle _ hBuf hNgI hVer ⟨hTc', hInv', hFr'⟩ hm' =>
       hQ H' td' m' hle (hBuf.trans hBufEq) hNgI hVer hTc' hInv' hFr' hm'⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 ce_ext_some_bounds
#assert_std3 ce_mapSlots_to_region
#assert_std3 ce_psetSlots_to_region
#assert_std3 ce_extFramed_union
#assert_std3 ce_mapData_extFramed
#assert_std3 ce_psetData_extFramed
#assert_std3 sfMapToLkDecodeMap
#assert_std3 sfPsetToLkDecodePset
#assert_std3 sfCachesToLkDecodeTc
#assert_std3 sfMapState_to_sfSafeExprMapInv
#assert_std3 sfPsetState_to_sfSafeExprPsetInv
#assert_std3 sfMemSafeCachesWf_to_lkDecodeTc
#assert_std3 lkTcStateClearCachesExt2Spec
#assert_std3 lkTcStateClearCachesExt2Spec_mono
#assert_std3 lk_tc_state_clear_caches_ext2_wp
#assert_std3 v2_exprMap_clear_step
#assert_std3 v2_exprPset_clear_step
#assert_std3 v2TcClearCaches_of_ext2
#assert_std3 sfMemSafeCachesWf_clear_caches_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCacheExitBase
