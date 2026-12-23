/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCacheExitBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# TypeChecker `lk_tc_state_destroy` Total Memory Safety (`SingleFile/UnivTcCacheExitSafe`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new open hypothesis structures**):

1. **Single-Table Destroy Steps (`v2_exprMap_destroy_step`, `v2_exprPset_destroy_step`):**
   Clears all slots via `v2_exprMap_clear_step` / `v2_exprPset_clear_step`, frees the backing
   slab buffer (if non-null) from `ext` via `lkTwoZoneExt_free_buf`, and zeroes the header.
2. **`lk_tc_state_destroy` Total Safety (`sfMemSafeCachesWf_destroy_safe`):**
   Runs `lk_tc_state_destroy` (`lkTcStateDestroyExtSpec`) directly from ANY
   `SfMemSafeCachesWf H R_pin cs` + `v2HeapInv` + `LkTwoZoneExtInv`, releasing `ngPfx` and all
   `7` caches, freeing every cache backing buffer from `ext` down to `extRest`, and exiting
   cleanly to `LkDecodeTcStateData.init 1#64 0#64` with ZERO leaks, ZERO double-free, and
   `XPost := False`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCacheExitSafe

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
open UnivTcCacheExitBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCacheExitSafe leaked arch imports: {arch.toList}"

/-- Singleton `AllocMap` for one cache table's backing buffer (`es`, `tok`). -/
@[expose] public def ceBufOf (es : BitVec 64) (tok : Option Nat) : AllocMap :=
  if es = 0#64 then AllocMap.empty
  else match tok with
    | some c => AllocMap.insert AllocMap.empty es c
    | none => AllocMap.empty

private theorem ce_mapRec_mono {H1 H2 : LkHeapMap} {A1 : AllocMap} (A2 : AllocMap)
    {d : LkDecodeExprMapData} {Rsub : Bag} (hleB : ∀ q, d.bag q ≤ Rsub q)
    (hle : LkHeapLeOn (HeapReach H1 (rcSupp Rsub)) H1 H2)
    (h : sfSafeExprMapInv (H1, A1) d) : sfSafeExprMapInv (H2, A2) d :=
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

private theorem ce_psetRec_mono {H1 H2 : LkHeapMap} {A1 : AllocMap} (A2 : AllocMap)
    {d : LkDecodeExprPsetData} {Rsub : Bag} (hleB : ∀ q, d.bag q ≤ Rsub q)
    (hle : LkHeapLeOn (HeapReach H1 (rcSupp Rsub)) H1 H2)
    (h : sfSafeExprPsetInv (H1, A1) d) : sfSafeExprPsetInv (H2, A2) d :=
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

private theorem ce_mapMem_sub {H1 : LkHeapMap} (H2 : LkHeapMap) {A1 A2 : AllocMap}
    {d : LkDecodeExprMapData} {p : BitVec 64} {mx : Mem 64}
    (hsub : ∀ q c, ceBufOf d.es d.tokEs q = some c → A2 q = some c)
    (h : d.mem (H1, A1) p mx) : d.mem (H2, A2) p mx := by
  unfold LkDecodeExprMapData.mem at h ⊢
  by_cases h0 : d.es = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact h
  · rw [ite_eq_right h0] at h ⊢
    cases ht : d.tokEs with
    | none => rw [ht] at h; exact False.elim h
    | some c =>
      rw [ht] at h
      exact ⟨h.1, h.2.1,
        ⟨hsub d.es c (by
          dsimp only [ceBufOf]; rw [ite_eq_right h0, ht]; exact AllocMap.insert_self _ _ _),
         h.2.2.1.2⟩, h.2.2.2⟩

private theorem ce_psetMem_sub {H1 : LkHeapMap} (H2 : LkHeapMap) {A1 A2 : AllocMap}
    {d : LkDecodeExprPsetData} {p : BitVec 64} {mx : Mem 64}
    (hsub : ∀ q c, ceBufOf d.es d.tokEs q = some c → A2 q = some c)
    (h : d.mem (H1, A1) p mx) : d.mem (H2, A2) p mx := by
  unfold LkDecodeExprPsetData.mem at h ⊢
  by_cases h0 : d.es = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact h
  · rw [ite_eq_right h0] at h ⊢
    cases ht : d.tokEs with
    | none => rw [ht] at h; exact False.elim h
    | some c =>
      rw [ht] at h
      exact ⟨h.1, h.2.1,
        ⟨hsub d.es c (by
          dsimp only [ceBufOf]; rw [ite_eq_right h0, ht]; exact AllocMap.insert_self _ _ _),
         h.2.2.1.2⟩, h.2.2.2⟩

private theorem ce_union_empty_right (A : AllocMap) :
    allocMapUnion A AllocMap.empty = A := by
  funext q; unfold allocMapUnion AllocMap.empty; cases A q <;> rfl

private theorem ce_union_assoc (A B C : AllocMap) :
    allocMapUnion (allocMapUnion A B) C = allocMapUnion A (allocMapUnion B C) := by
  funext q; unfold allocMapUnion; cases A q <;> rfl

private theorem ce_subIn {A B : AllocMap} (hD : ∀ q, A q = none ∨ B q = none)
    {q : BitVec 64} {c : Nat} (hq : B q = some c) : allocMapUnion A B q = some c := by
  have hA : A q = none := (hD q).resolve_right (by rw [hq]; simp)
  unfold allocMapUnion; rw [hA, hq]

private theorem ce_subL {A B : AllocMap} {q : BitVec 64} {c : Nat}
    (h : A q = some c) : allocMapUnion A B q = some c := by
  unfold allocMapUnion; rw [h]

private theorem ce_disjPair {A1 A2 : AllocMap} {P1 P2 R0 : Mem 64 → Prop} {mx : Mem 64}
    (h1 : LkExtFramed A1 P1) (h2 : LkExtFramed A2 P2) (hmx : (P1 ⋆ P2 ⋆ R0) mx) :
    ∀ q, A1 q = none ∨ A2 q = none := fun q => by
  cases ha1 : A1 q with
  | none => exact Or.inl rfl
  | some c1 =>
    cases ha2 : A2 q with
    | none => exact Or.inr rfl
    | some c2 =>
      exfalso
      obtain ⟨m1, m23, _, hd12, hm1, hm23⟩ := sep_iff.mp (by fperm hmx : (P1 ⋆ (P2 ⋆ R0)) mx)
      obtain ⟨m2, w, rfl, _, hm2, _⟩ := sep_iff.mp hm23
      have hmem : q ∈ m1.inter (m2.union w) :=
        ExtHashMap.mem_inter_iff.mpr ⟨h1 q c1 ha1 m1 hm1,
          ExtHashMap.mem_union_iff.mpr (Or.inl (h2 q c2 ha2 m2 hm2))⟩
      rw [hd12] at hmem; simp at hmem

public section

/-- Single `LkExprMap` destroy step (`clear` + optional `c0_mheap_free`) over `v2HeapInv` +
`LkTwoZoneExtInv`. -/
theorem v2_exprMap_destroy_step {rt mp : BitVec 64} {d : LkDecodeExprMapData}
    {H : LkHeapMap} {extRest : AllocMap} {R : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hdInv : sfSafeExprMapInv (H, allocMapUnion extRest (ceBufOf d.es d.tokEs)) d)
    (hDisj : ∀ q, extRest q = none ∨ ceBufOf d.es d.tokEs q = none)
    (hInv : v2HeapInv H (bagAdd d.bag R))
    (hFrRest : LkExtFramed extRest F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion extRest (ceBufOf d.es d.tokEs)) ⋆
      d.mem (H, allocMapUnion extRest (ceBufOf d.es d.tokEs)) mp ⋆ F) m)
    (hQ : ∀ H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
      v2HeapInv H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty extRest ⋆ lkExprMapMem mp 0#64 0#64 0#64 ⋆ F) m' →
      Q () m') :
    lkExprMapDestroyExtSpec (rt, mp, ()) m Q (fun _ _ _ _ => False) := by
  let B := ceBufOf d.es d.tokEs
  let ext := allocMapUnion extRest B
  have hFr : LkExtFramed ext (d.mem (H, ext) mp ⋆ F) :=
    fun q c hqc mx hmx => ce_extFramed_union hFrRest (ce_mapData_extFramed hdInv)
      q c hqc mx (by fperm hmx)
  unfold lkExprMapDestroyExtSpec lkCps
  refine v2_exprMap_clear_step hdInv hInv hFr hm
    fun H1 m1 hle1 hsub1 ⟨_, _, hInv1, _, hm1⟩ => ?_
  by_cases hes : d.es = 0#64
  · have hB0 : B = AllocMap.empty := by dsimp only [B, ceBufOf]; rw [ite_eq_left hes]
    have hExtEq : ext = extRest := by
      dsimp only [ext]; rw [hB0]; funext q
      unfold allocMapUnion AllocMap.empty; cases extRest q <;> rfl
    let d0' : LkDecodeExprMapData :=
      { d with len := 0#64,
               slots := (d.slots.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s) }
    have hm1' : (lkExprMapMem mp 0#64 d.cap 0#64 ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ F)) m1 :=
      sep_mono (P := d0'.mem (H1, ext) mp) (P' := lkExprMapMem mp 0#64 d.cap 0#64)
        (fun _ hx => by
          unfold LkDecodeExprMapData.mem at hx; dsimp only [d0'] at hx
          rw [ite_eq_left hes] at hx; exact hx.2.2)
        (by dsimp only [d0']; fperm hm1)
    refine ⟨0#64, d.cap, 0#64, LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ F, hm1', ?_⟩
    rw [ite_eq_left rfl]; intro m2 hm2
    rw [hExtEq] at hm2; exact hQ H1 m2 hle1 hsub1 hInv1 (by fperm hm2)
  · obtain ⟨hcapPos, _, hcapLt, hleAc, hfitAc, htok, hslen, _⟩ := hdInv.2 hes
    have hB : B = AllocMap.insert AllocMap.empty d.es (allocCap (d.cap.toNat * 24)) := by
      dsimp only [B, ceBufOf]; rw [ite_eq_right hes, htok]
    have hRestNone : extRest d.es = none :=
      (hDisj d.es).resolve_right (by change B d.es ≠ none; rw [hB, AllocMap.insert_self]; simp)
    have hExtEs : ext d.es = some (allocCap (d.cap.toNat * 24)) := by
      dsimp only [ext]; unfold allocMapUnion; rw [hRestNone, hB, AllocMap.insert_self]
    have hEraseEq : ext.erase d.es = extRest := by
      funext q; by_cases hqe : q = d.es
      · subst hqe; simp [AllocMap.erase, hRestNone]
      · simp only [AllocMap.erase, hqe, ↓reduceIte, ext, allocMapUnion, hB,
          AllocMap.insert_ne _ hqe, AllocMap.empty]
        cases extRest q <;> rfl
    let d0' : LkDecodeExprMapData :=
      { d with len := 0#64,
               slots := (d.slots.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s) }
    have hRegBuf : ∀ mD, d0'.mem (H1, ext) mp mD →
        (region d.es (allocCap (d.cap.toNat * 24)) ⋆ lkExprMapMem mp d.es d.cap 0#64) mD := by
      intro mD hmD; unfold LkDecodeExprMapData.mem at hmD; dsimp only [d0'] at hmD
      rw [ite_eq_right hes, htok] at hmD
      have h1 := sep_mono
        (fun _ hx => ce_mapSlots_to_region d0'.slots (by simp [d0', hslen]; omega) hx)
        (by dsimp only [d0']; fperm hmD.2.2.2 : (lkExprMapSlotsMem d.es d0'.slots ⋆ _) mD)
      simp only [d0', List.length_map, hslen] at h1
      exact sep_mono (fun _ hx =>
        (region_merge_eq (a := d.es) (n1 := d.cap.toNat * 24)
          (n2 := allocCap (d.cap.toNat * 24) - d.cap.toNat * 24)
          (n := allocCap (d.cap.toNat * 24)) (by omega) (by omega)) ▸ hx)
        (by dsimp only [lkDecodeModel] at h1; unfold lkDecodeRawSlack at h1; fperm h1 :
          ((region d.es (d.cap.toNat * 24) ⋆
            region (d.es + BitVec.ofNat 64 (d.cap.toNat * 24))
              (allocCap (d.cap.toNat * 24) - d.cap.toNat * 24)) ⋆
           lkExprMapMem mp d.es d.cap 0#64) mD)
    have hm1' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        region d.es (allocCap (d.cap.toNat * 24)) ⋆
        (lkExprMapMem mp d.es d.cap 0#64 ⋆ F)) m1 := by
      have h0 := sep_mono hRegBuf (by dsimp only [d0']; fperm hm1); fperm h0
    refine ⟨d.es, d.cap, 0#64, LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        region d.es (allocCap (d.cap.toNat * 24)) ⋆ F, by fperm hm1', ?_⟩
    rw [ite_eq_right hes]
    have hFrFree : LkExtFramed (ext.erase d.es) (lkExprMapMem mp d.es d.cap 0#64 ⋆ F) := by
      rw [hEraseEq]; exact lkExtFramed_sep_right hFrRest
    refine lkTwoZoneExt_free_buf hes (by omega) hExtEs hFrFree hm1' fun m2 hm2 => ?_
    rw [hEraseEq] at hm2
    exact ⟨d.es, d.cap, 0#64, LkTwoZoneExtInv rt H1 LkPersistMap.empty extRest ⋆ F, by fperm hm2,
      fun m3 hm3 => hQ H1 m3 hle1 hsub1 hInv1 (by fperm hm3)⟩

/-- Single `LkExprPairSet` destroy step (`clear` + optional `c0_mheap_free`) over `v2HeapInv` +
`LkTwoZoneExtInv`. -/
theorem v2_exprPset_destroy_step {rt sp : BitVec 64} {d : LkDecodeExprPsetData}
    {H : LkHeapMap} {extRest : AllocMap} {R : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hdInv : sfSafeExprPsetInv (H, allocMapUnion extRest (ceBufOf d.es d.tokEs)) d)
    (hDisj : ∀ q, extRest q = none ∨ ceBufOf d.es d.tokEs q = none)
    (hInv : v2HeapInv H (bagAdd d.bag R))
    (hFrRest : LkExtFramed extRest F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion extRest (ceBufOf d.es d.tokEs)) ⋆
      d.mem (H, allocMapUnion extRest (ceBufOf d.es d.tokEs)) sp ⋆ F) m)
    (hQ : ∀ H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
      v2HeapInv H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty extRest ⋆
        lkExprPsetMem sp 0#64 0#64 0#64 ⋆ F) m' →
      Q () m') :
    lkExprPsetDestroyExtSpec (rt, sp, ()) m Q (fun _ _ _ _ => False) := by
  let B := ceBufOf d.es d.tokEs
  let ext := allocMapUnion extRest B
  have hFr : LkExtFramed ext (d.mem (H, ext) sp ⋆ F) :=
    fun q c hqc mx hmx => ce_extFramed_union hFrRest (ce_psetData_extFramed hdInv)
      q c hqc mx (by fperm hmx)
  unfold lkExprPsetDestroyExtSpec lkCps
  refine v2_exprPset_clear_step hdInv hInv hFr hm
    fun H1 m1 hle1 hsub1 ⟨_, _, hInv1, _, hm1⟩ => ?_
  by_cases hes : d.es = 0#64
  · have hB0 : B = AllocMap.empty := by dsimp only [B, ceBufOf]; rw [ite_eq_left hes]
    have hExtEq : ext = extRest := by
      dsimp only [ext]; rw [hB0]; funext q
      unfold allocMapUnion AllocMap.empty; cases extRest q <;> rfl
    let d0' : LkDecodeExprPsetData :=
      { d with len := 0#64,
               slots := (d.slots.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s) }
    have hm1' : (lkExprPsetMem sp 0#64 d.cap 0#64 ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ F)) m1 :=
      sep_mono (P := d0'.mem (H1, ext) sp) (P' := lkExprPsetMem sp 0#64 d.cap 0#64)
        (fun _ hx => by
          unfold LkDecodeExprPsetData.mem at hx; dsimp only [d0'] at hx
          rw [ite_eq_left hes] at hx; exact hx.2.2)
        (by dsimp only [d0']; fperm hm1)
    refine ⟨0#64, d.cap, 0#64, LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ F, hm1', ?_⟩
    rw [ite_eq_left rfl]; intro m2 hm2
    rw [hExtEq] at hm2; exact hQ H1 m2 hle1 hsub1 hInv1 (by fperm hm2)
  · obtain ⟨hcapPos, _, hcapLt, hleAc, hfitAc, htok, hslen, _⟩ := hdInv.2 hes
    have hB : B = AllocMap.insert AllocMap.empty d.es (allocCap (d.cap.toNat * 32)) := by
      dsimp only [B, ceBufOf]; rw [ite_eq_right hes, htok]
    have hRestNone : extRest d.es = none :=
      (hDisj d.es).resolve_right (by change B d.es ≠ none; rw [hB, AllocMap.insert_self]; simp)
    have hExtEs : ext d.es = some (allocCap (d.cap.toNat * 32)) := by
      dsimp only [ext]; unfold allocMapUnion; rw [hRestNone, hB, AllocMap.insert_self]
    have hEraseEq : ext.erase d.es = extRest := by
      funext q; by_cases hqe : q = d.es
      · subst hqe; simp [AllocMap.erase, hRestNone]
      · simp only [AllocMap.erase, hqe, ↓reduceIte, ext, allocMapUnion, hB,
          AllocMap.insert_ne _ hqe, AllocMap.empty]
        cases extRest q <;> rfl
    let d0' : LkDecodeExprPsetData :=
      { d with len := 0#64,
               slots := (d.slots.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s) }
    have hRegBuf : ∀ mD, d0'.mem (H1, ext) sp mD →
        (region d.es (allocCap (d.cap.toNat * 32)) ⋆ lkExprPsetMem sp d.es d.cap 0#64) mD := by
      intro mD hmD; unfold LkDecodeExprPsetData.mem at hmD; dsimp only [d0'] at hmD
      rw [ite_eq_right hes, htok] at hmD
      have h1 := sep_mono
        (fun _ hx => ce_psetSlots_to_region d0'.slots (by simp [d0', hslen]; omega) hx)
        (by dsimp only [d0']; fperm hmD.2.2.2 : (lkExprPsetSlotsMem d.es d0'.slots ⋆ _) mD)
      simp only [d0', List.length_map, hslen] at h1
      exact sep_mono (fun _ hx =>
        (region_merge_eq (a := d.es) (n1 := d.cap.toNat * 32)
          (n2 := allocCap (d.cap.toNat * 32) - d.cap.toNat * 32)
          (n := allocCap (d.cap.toNat * 32)) (by omega) (by omega)) ▸ hx)
        (by dsimp only [lkDecodeModel] at h1; unfold lkDecodeRawSlack at h1; fperm h1 :
          ((region d.es (d.cap.toNat * 32) ⋆
            region (d.es + BitVec.ofNat 64 (d.cap.toNat * 32))
              (allocCap (d.cap.toNat * 32) - d.cap.toNat * 32)) ⋆
           lkExprPsetMem sp d.es d.cap 0#64) mD)
    have hm1' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        region d.es (allocCap (d.cap.toNat * 32)) ⋆
        (lkExprPsetMem sp d.es d.cap 0#64 ⋆ F)) m1 := by
      have h0 := sep_mono hRegBuf (by dsimp only [d0']; fperm hm1); fperm h0
    refine ⟨d.es, d.cap, 0#64, LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        region d.es (allocCap (d.cap.toNat * 32)) ⋆ F, by fperm hm1', ?_⟩
    rw [ite_eq_right hes]
    have hFrFree : LkExtFramed (ext.erase d.es) (lkExprPsetMem sp d.es d.cap 0#64 ⋆ F) := by
      rw [hEraseEq]; exact lkExtFramed_sep_right hFrRest
    refine lkTwoZoneExt_free_buf hes (by omega) hExtEs hFrFree hm1' fun m2 hm2 => ?_
    rw [hEraseEq] at hm2
    exact ⟨d.es, d.cap, 0#64, LkTwoZoneExtInv rt H1 LkPersistMap.empty extRest ⋆ F, by fperm hm2,
      fun m3 hm3 => hQ H1 m3 hle1 hsub1 hInv1 (by fperm hm3)⟩

end

private theorem ce_destroy_tail4 {rt stRaw : BitVec 64} {c3 c4 : LkDecodeExprMapData}
    {s0 s1 : LkDecodeExprPsetData} {H : LkHeapMap} {E0 : AllocMap} {R : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hc3 : sfSafeExprMapInv (H, allocMapUnion (allocMapUnion (allocMapUnion (allocMapUnion E0
      (ceBufOf s1.es s1.tokEs)) (ceBufOf s0.es s0.tokEs)) (ceBufOf c4.es c4.tokEs))
      (ceBufOf c3.es c3.tokEs)) c3)
    (hc4 : sfSafeExprMapInv (H, allocMapUnion (allocMapUnion (allocMapUnion E0
      (ceBufOf s1.es s1.tokEs)) (ceBufOf s0.es s0.tokEs)) (ceBufOf c4.es c4.tokEs)) c4)
    (hs0 : sfSafeExprPsetInv (H, allocMapUnion (allocMapUnion E0
      (ceBufOf s1.es s1.tokEs)) (ceBufOf s0.es s0.tokEs)) s0)
    (hs1 : sfSafeExprPsetInv (H, allocMapUnion E0 (ceBufOf s1.es s1.tokEs)) s1)
    (hD6 : ∀ q, E0 q = none ∨ ceBufOf s1.es s1.tokEs q = none)
    (hD5 : ∀ q, allocMapUnion E0 (ceBufOf s1.es s1.tokEs) q = none ∨
      ceBufOf s0.es s0.tokEs q = none)
    (hD4 : ∀ q, allocMapUnion (allocMapUnion E0 (ceBufOf s1.es s1.tokEs))
      (ceBufOf s0.es s0.tokEs) q = none ∨ ceBufOf c4.es c4.tokEs q = none)
    (hD3 : ∀ q, allocMapUnion (allocMapUnion (allocMapUnion E0 (ceBufOf s1.es s1.tokEs))
      (ceBufOf s0.es s0.tokEs)) (ceBufOf c4.es c4.tokEs) q = none ∨
      ceBufOf c3.es c3.tokEs q = none)
    (hFrRest : LkExtFramed E0 F)
    (hInv : v2HeapInv H (bagAdd c3.bag (bagAdd c4.bag (bagAdd s0.bag (bagAdd s1.bag R)))))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion (allocMapUnion (allocMapUnion (allocMapUnion E0 (ceBufOf s1.es s1.tokEs))
          (ceBufOf s0.es s0.tokEs)) (ceBufOf c4.es c4.tokEs)) (ceBufOf c3.es c3.tokEs)) ⋆
      c3.mem (H, allocMapUnion (allocMapUnion (allocMapUnion (allocMapUnion E0
        (ceBufOf s1.es s1.tokEs)) (ceBufOf s0.es s0.tokEs)) (ceBufOf c4.es c4.tokEs))
        (ceBufOf c3.es c3.tokEs)) (stRaw + 112#64) ⋆
      c4.mem (H, allocMapUnion (allocMapUnion (allocMapUnion E0 (ceBufOf s1.es s1.tokEs))
        (ceBufOf s0.es s0.tokEs)) (ceBufOf c4.es c4.tokEs)) (stRaw + 136#64) ⋆
      s0.mem (H, allocMapUnion (allocMapUnion E0 (ceBufOf s1.es s1.tokEs))
        (ceBufOf s0.es s0.tokEs)) (stRaw + 160#64) ⋆
      s1.mem (H, allocMapUnion E0 (ceBufOf s1.es s1.tokEs)) (stRaw + 184#64) ⋆ F) m)
    (hQ : ∀ H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty E0 ⋆
        lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
        lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
        lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
        lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆ F) m' → Q () m') :
    lkCps lkExprMapDestroyExtSpec (rt, stRaw + 112#64, ()) (fun () =>
    lkCps lkExprMapDestroyExtSpec (rt, stRaw + 136#64, ()) (fun () =>
    lkCps lkExprPsetDestroyExtSpec (rt, stRaw + 160#64, ()) (fun () =>
    lkCps lkExprPsetDestroyExtSpec (rt, stRaw + 184#64, ()) Q))) m := by
  let B6 := ceBufOf s1.es s1.tokEs; let B5 := ceBufOf s0.es s0.tokEs
  let B4 := ceBufOf c4.es c4.tokEs
  let E1 := allocMapUnion E0 B6; let E2 := allocMapUnion E1 B5; let E3 := allocMapUnion E2 B4
  have hFr3 : LkExtFramed E3 (c4.mem (H, E3) (stRaw + 136#64) ⋆ s0.mem (H, E2) (stRaw + 160#64) ⋆
      s1.mem (H, E1) (stRaw + 184#64) ⋆ F) := by
    have f6 := ce_extFramed_union hFrRest (ce_psetData_extFramed (sp := stRaw + 184#64) hs1)
    have f5 := ce_extFramed_union f6 (ce_psetData_extFramed (sp := stRaw + 160#64) hs0)
    have f4 := ce_extFramed_union f5 (ce_mapData_extFramed (mp := stRaw + 136#64) hc4)
    intro q c hqc mx hmx
    exact f4 q c hqc mx (by fperm hmx)
  refine v2_exprMap_destroy_step hc3 hD3 hInv hFr3 (by fperm hm)
    fun H1 m1 hle1 _ hInv1 hm1 => ?_
  have hc4_1 := ce_mapRec_mono E3 (fun q => by dsimp only [bagAdd]; omega) hle1 hc4
  have hs0_1 := ce_psetRec_mono E2 (fun q => by dsimp only [bagAdd]; omega) hle1 hs0
  have hs1_1 := ce_psetRec_mono E1 (fun q => by dsimp only [bagAdd]; omega) hle1 hs1
  have hFr2 : LkExtFramed E2 (s0.mem (H1, E2) (stRaw + 160#64) ⋆ s1.mem (H1, E1) (stRaw + 184#64) ⋆
      lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆ F) := by
    have f6 := ce_extFramed_union hFrRest (ce_psetData_extFramed (sp := stRaw + 184#64) hs1_1)
    have f5 := ce_extFramed_union f6 (ce_psetData_extFramed (sp := stRaw + 160#64) hs0_1)
    intro q c hqc mx hmx
    exact sep_mem_of_left (by fperm hmx :
      (((F ⋆ s1.mem (H1, E1) (stRaw + 184#64)) ⋆ s0.mem (H1, E2) (stRaw + 160#64)) ⋆ _) mx)
      (fun _ hx => f5 q c hqc _ hx)
  have hm1' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty (allocMapUnion E2 B4) ⋆
      c4.mem (H1, allocMapUnion E2 B4) (stRaw + 136#64) ⋆
      (s0.mem (H1, E2) (stRaw + 160#64) ⋆ s1.mem (H1, E1) (stRaw + 184#64) ⋆
       lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆ F)) m1 := by
    have h4 := sep_mono (fun _ => ce_mapMem_sub H1 (A2 := E3) (fun _ _ h => ce_subIn hD4 h))
      (by fperm hm1 : (c4.mem (H, E3) (stRaw + 136#64) ⋆ _) m1)
    have h5 := sep_mono (fun _ => ce_psetMem_sub H1 (A2 := E2) (fun _ _ h => ce_subIn hD5 h))
      (by fperm h4 : (s0.mem (H, E2) (stRaw + 160#64) ⋆ _) m1)
    have h6 := sep_mono (fun _ => ce_psetMem_sub H1 (A2 := E1) (fun _ _ h => ce_subIn hD6 h))
      (by fperm h5 : (s1.mem (H, E1) (stRaw + 184#64) ⋆ _) m1)
    dsimp only [E3] at h6; fperm h6
  refine v2_exprMap_destroy_step hc4_1 hD4 hInv1 hFr2 hm1' fun H2 m2 hle2 _ hInv2 hm2 => ?_
  have hs0_2 := ce_psetRec_mono E2 (fun q => by dsimp only [bagAdd]; omega) hle2 hs0_1
  have hs1_2 := ce_psetRec_mono E1 (fun q => by dsimp only [bagAdd]; omega) hle2 hs1_1
  have hFr1 : LkExtFramed E1 (s1.mem (H2, E1) (stRaw + 184#64) ⋆
      lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
      lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆ F) := by
    have f6 := ce_extFramed_union hFrRest (ce_psetData_extFramed (sp := stRaw + 184#64) hs1_2)
    intro q c hqc mx hmx
    exact sep_mem_of_left (by fperm hmx : ((F ⋆ s1.mem (H2, E1) (stRaw + 184#64)) ⋆ _) mx)
      (fun _ hx => f6 q c hqc _ hx)
  have hm2' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty (allocMapUnion E1 B5) ⋆
      s0.mem (H2, allocMapUnion E1 B5) (stRaw + 160#64) ⋆
      (s1.mem (H2, E1) (stRaw + 184#64) ⋆ lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆ F)) m2 := by
    have h5 := sep_mono (fun _ => ce_psetMem_sub H2 (A2 := E2) (fun _ _ h => ce_subIn hD5 h))
      (by fperm hm2 : (s0.mem (H1, E2) (stRaw + 160#64) ⋆ _) m2)
    have h6 := sep_mono (fun _ => ce_psetMem_sub H2 (A2 := E1) (fun _ _ h => ce_subIn hD6 h))
      (by fperm h5 : (s1.mem (H1, E1) (stRaw + 184#64) ⋆ _) m2)
    dsimp only [E2] at h6; fperm h6
  refine v2_exprPset_destroy_step hs0_2 hD5 hInv2 hFr1 hm2' fun H3 m3 hle3 _ hInv3 hm3 => ?_
  have hs1_3 := ce_psetRec_mono E1 (fun q => by dsimp only [bagAdd]; omega) hle3 hs1_2
  have hFr0 : LkExtFramed E0 (lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
      lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
      lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆ F) := fun q c hqc mx hmx =>
    sep_mem_of_left (by fperm hmx : (F ⋆ (lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
      lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
      lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64)) mx) (hFrRest q c hqc)
  have hm3' : (LkTwoZoneExtInv rt H3 LkPersistMap.empty (allocMapUnion E0 B6) ⋆
      s1.mem (H3, allocMapUnion E0 B6) (stRaw + 184#64) ⋆
      (lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆ F)) m3 := by
    have h6 := sep_mono (fun _ => ce_psetMem_sub H3 (A2 := E1) (fun _ _ h => ce_subIn hD6 h))
      (by fperm hm3 : (s1.mem (H2, E1) (stRaw + 184#64) ⋆ _) m3)
    dsimp only [E1] at h6; fperm h6
  refine v2_exprPset_destroy_step hs1_3 hD6 hInv3 hFr0 hm3' fun H4 m4 hle4 _ hInv4 hm4 => ?_
  have w1 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
    hle1.anti (fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have w2 : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2 :=
    hle2.anti (fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have w3 : LkHeapLeOn (HeapReach H2 (rcSupp R)) H2 H3 :=
    hle3.anti (fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  exact hQ H4 m4 (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans w1 w2)
    w3) hle4) hInv4 (by fperm hm4)

public section

/-- **Direct `SfMemSafeCachesWf` → `lk_tc_state_destroy` Total Safety
(`sfMemSafeCachesWf_destroy_safe`):**
Runs `lk_tc_state_destroy` (`lkTcStateDestroyExtSpec`) directly from ANY `SfMemSafeCachesWf H
R_pin cs` + `v2HeapInv` + `LkTwoZoneExtInv` (`ext = allocMapUnion extRest cs.bufLive`), releasing
`ngPfx` and all `7` caches, freeing every cache backing buffer from `ext` down to `extRest`, and
exiting cleanly to `LkDecodeTcStateData.init 1#64 0#64` with ZERO leaks, ZERO double-free, and
`XPost := False`! -/
theorem sfMemSafeCachesWf_destroy_safe {rt pool envRaw stRaw ngPfx ngIdx envVer : BitVec 64}
    {pfxNm : LkName} {H : LkHeapMap} {extRest : AllocMap} {R_pin R : Bag} {cs : SfTcCaches}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hstNe : stRaw ≠ 0#64) (hng : LiveNameIn H ngPfx pfxNm)
    (hcs : SfMemSafeCachesWf H R_pin cs)
    (hDisjRest : ∀ q, extRest q = none ∨ cs.bufLive q = none)
    (hFrRest : LkExtFramed extRest F)
    (hInv : v2HeapInv H (bagAdd (fun p => sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) R))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMapUnion extRest cs.bufLive) ⋆
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
       lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
       cell64 (stRaw + 208#64) envVer) ⋆ F) m)
    (hQ : ∀ (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      v2HeapInv H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty extRest ⋆
        (LkDecodeTcStateData.init 1#64 0#64).mem (H', extRest) stRaw rt pool 0#64 ⋆ F) m' →
      Q () m') :
    lkTcStateDestroyExtSpec (stRaw, ()) m Q (fun _ _ _ _ => False) := by
  let ext := allocMapUnion extRest cs.bufLive
  have hBufSub : ∀ q c, cs.bufLive q = some c → ext q = some c :=
    fun q c hq => ce_subIn hDisjRest hq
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
  have hmTdAll : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ F) m := by
    have h0 := sep_iff.mpr ⟨mZ, mRest, hu, hd, hmZ, sep_iff.mpr ⟨mTd, mF, huTd, hdTd, hmTdDec, hmF⟩⟩
    fperm h0
  let B0 := ceBufOf td.c0.es td.c0.tokEs; let B1 := ceBufOf td.c1.es td.c1.tokEs
  let B2 := ceBufOf td.c2.es td.c2.tokEs; let B3 := ceBufOf td.c3.es td.c3.tokEs
  let B4 := ceBufOf td.c4.es td.c4.tokEs; let B5 := ceBufOf td.s0.es td.s0.tokEs
  let B6 := ceBufOf td.s1.es td.s1.tokEs
  have hUnion7 : cs.bufLive =
      allocMapUnion B6 (allocMapUnion B5 (allocMapUnion B4 (allocMapUnion B3
        (allocMapUnion B2 (allocMapUnion B1 B0))))) := by
    rw [← hBufEq]; unfold v2TcCacheBufs
    have hStep : ∀ (A B : AllocMap) (es : BitVec 64) (tok : Option Nat), A = B →
        (if es = 0#64 then A else match tok with | some c => AllocMap.insert A es c | none => A) =
        allocMapUnion (ceBufOf es tok) B := by
      rintro _ _ es tok rfl; funext q; dsimp only [ceBufOf]
      by_cases h0 : es = 0#64
      · simp [h0, allocMapUnion, AllocMap.empty]
      · rw [ite_eq_right h0, ite_eq_right h0]; cases tok with
        | none => simp [allocMapUnion, AllocMap.empty]
        | some c =>
          by_cases hq : q = es <;> simp [allocMapUnion, AllocMap.insert, AllocMap.empty, hq]
    exact hStep _ _ _ _ (hStep _ _ _ _ (hStep _ _ _ _ (hStep _ _ _ _
      (hStep _ _ _ _ (hStep _ _ _ _ (by
        rw [← ce_union_empty_right B0]; exact hStep _ _ _ _ rfl))))))
  rcases hTc with ⟨_, _, _, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩
  have hF0 := ce_mapData_extFramed (mp := stRaw + 40#64) hc0
  have hF1 := ce_mapData_extFramed (mp := stRaw + 64#64) hc1
  have hF2 := ce_mapData_extFramed (mp := stRaw + 88#64) hc2
  have hF3 := ce_mapData_extFramed (mp := stRaw + 112#64) hc3
  have hF4 := ce_mapData_extFramed (mp := stRaw + 136#64) hc4
  have hF5 := ce_psetData_extFramed (sp := stRaw + 160#64) hs0
  have hF6 := ce_psetData_extFramed (sp := stRaw + 184#64) hs1
  have hmDecSp : (td.c0.mem (H, ext) (stRaw + 40#64) ⋆ td.c1.mem (H, ext) (stRaw + 64#64) ⋆
      td.c2.mem (H, ext) (stRaw + 88#64) ⋆ td.c3.mem (H, ext) (stRaw + 112#64) ⋆
      td.c4.mem (H, ext) (stRaw + 136#64) ⋆ td.s0.mem (H, ext) (stRaw + 160#64) ⋆
      td.s1.mem (H, ext) (stRaw + 184#64) ⋆
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
       lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cell64 (stRaw + 208#64) envVer)) mTd := by
    unfold LkDecodeTcStateData.mem at hmTdDec; fperm hmTdDec
  let E0 := extRest; let E1 := allocMapUnion E0 B6; let E2 := allocMapUnion E1 B5
  let E3 := allocMapUnion E2 B4; let E4 := allocMapUnion E3 B3; let E5 := allocMapUnion E4 B2
  let E6 := allocMapUnion E5 B1; let E7 := allocMapUnion E6 B0
  have hD : (∀ q, E0 q = none ∨ B6 q = none) ∧ (∀ q, E1 q = none ∨ B5 q = none) ∧
      (∀ q, E2 q = none ∨ B4 q = none) ∧ (∀ q, E3 q = none ∨ B3 q = none) ∧
      (∀ q, E4 q = none ∨ B2 q = none) ∧ (∀ q, E5 q = none ∨ B1 q = none) ∧
      (∀ q, E6 q = none ∨ B0 q = none) := by
    have hR : ∀ q, (extRest q = none ∨ B0 q = none) ∧ (extRest q = none ∨ B1 q = none) ∧
        (extRest q = none ∨ B2 q = none) ∧ (extRest q = none ∨ B3 q = none) ∧
        (extRest q = none ∨ B4 q = none) ∧ (extRest q = none ∨ B5 q = none) ∧
        (extRest q = none ∨ B6 q = none) := fun q => by
      rcases hDisjRest q with hr | hb
      · exact ⟨Or.inl hr, Or.inl hr, Or.inl hr, Or.inl hr, Or.inl hr, Or.inl hr, Or.inl hr⟩
      · rw [hUnion7] at hb; simp only [UnivMpzBoundLeBase.allocMapUnion_none_iff] at hb
        exact ⟨Or.inr hb.2.2.2.2.2.2, Or.inr hb.2.2.2.2.2.1, Or.inr hb.2.2.2.2.1,
          Or.inr hb.2.2.2.1, Or.inr hb.2.2.1, Or.inr hb.2.1, Or.inr hb.1⟩
    have mkU : ∀ {A X Y : AllocMap}, (∀ q, A q = none ∨ Y q = none) →
        (∀ q, X q = none ∨ Y q = none) → ∀ q, allocMapUnion A X q = none ∨ Y q = none :=
      fun hA hX q => by
        rcases hA q with ha | hy
        · rcases hX q with hx | hy
          · left; rw [UnivMpzBoundLeBase.allocMapUnion_none_iff]; exact ⟨ha, hx⟩
          · exact Or.inr hy
        · exact Or.inr hy
    refine ⟨fun q => (hR q).2.2.2.2.2.2,
      mkU (fun q => (hR q).2.2.2.2.2.1) (ce_disjPair hF6 hF5 (by fperm hmDecSp)),
      mkU (mkU (fun q => (hR q).2.2.2.2.1) (ce_disjPair hF6 hF4 (by fperm hmDecSp)))
        (ce_disjPair hF5 hF4 (by fperm hmDecSp)),
      mkU (mkU (mkU (fun q => (hR q).2.2.2.1) (ce_disjPair hF6 hF3 (by fperm hmDecSp)))
        (ce_disjPair hF5 hF3 (by fperm hmDecSp))) (ce_disjPair hF4 hF3 (by fperm hmDecSp)),
      mkU (mkU (mkU (mkU (fun q => (hR q).2.2.1) (ce_disjPair hF6 hF2 (by fperm hmDecSp)))
        (ce_disjPair hF5 hF2 (by fperm hmDecSp))) (ce_disjPair hF4 hF2 (by fperm hmDecSp)))
        (ce_disjPair hF3 hF2 (by fperm hmDecSp)),
      mkU (mkU (mkU (mkU (mkU (fun q => (hR q).2.1) (ce_disjPair hF6 hF1 (by fperm hmDecSp)))
        (ce_disjPair hF5 hF1 (by fperm hmDecSp))) (ce_disjPair hF4 hF1 (by fperm hmDecSp)))
        (ce_disjPair hF3 hF1 (by fperm hmDecSp))) (ce_disjPair hF2 hF1 (by fperm hmDecSp)),
      mkU (mkU (mkU (mkU (mkU (mkU (fun q => (hR q).1) (ce_disjPair hF6 hF0 (by fperm hmDecSp)))
        (ce_disjPair hF5 hF0 (by fperm hmDecSp))) (ce_disjPair hF4 hF0 (by fperm hmDecSp)))
        (ce_disjPair hF3 hF0 (by fperm hmDecSp))) (ce_disjPair hF2 hF0 (by fperm hmDecSp)))
        (ce_disjPair hF1 hF0 (by fperm hmDecSp))⟩
  obtain ⟨hD6, hD5, hD4, hD3, hD2, hD1, hD0⟩ := hD
  have hE7Eq : ext = E7 := by
    dsimp only [ext, E7, E6, E5, E4, E3, E2, E1, E0]
    rw [hUnion7]; simp only [ce_union_assoc]
  refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hmTdAll; fperm hmTdAll, ?_⟩
  let Fhdr0 := cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
    cell64 (stRaw + 208#64) envVer ⋆ F
  have hBagNg : bagAdd td.bag R = rcAdd1 (bagAdd td.c0.bag (bagAdd td.c1.bag (bagAdd td.c2.bag
      (bagAdd td.c3.bag (bagAdd td.c4.bag (bagAdd td.s0.bag (bagAdd td.s1.bag R))))))) ngPfx := by
    funext q; unfold LkDecodeTcStateData.bag bagAdd bagSingle rcAdd1
    dsimp only [td, sfCachesToLkDecodeTc]
    by_cases hq : q = ngPfx <;> simp [hq, eq_comm] <;> omega
  rw [hBagNg] at hInvTd; rw [hE7Eq] at hmTdAll
  have hFrE7 : LkExtFramed E7 (lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆
      td.c0.mem (H, E7) (stRaw + 40#64) ⋆ td.c1.mem (H, E7) (stRaw + 64#64) ⋆
      td.c2.mem (H, E7) (stRaw + 88#64) ⋆ td.c3.mem (H, E7) (stRaw + 112#64) ⋆
      td.c4.mem (H, E7) (stRaw + 136#64) ⋆ td.s0.mem (H, E7) (stRaw + 160#64) ⋆
      td.s1.mem (H, E7) (stRaw + 184#64) ⋆ Fhdr0) := by
    have f0 := ce_extFramed_union (ce_extFramed_union (ce_extFramed_union (ce_extFramed_union
      (ce_extFramed_union (ce_extFramed_union (ce_extFramed_union hFrRest
        (ce_psetData_extFramed (sp := stRaw + 184#64)
          (ce_psetRec_mono E7 (fun _ => Nat.le_refl _) (LkHeapLeOn.refl _ H) hs1)))
        (ce_psetData_extFramed (sp := stRaw + 160#64)
          (ce_psetRec_mono E7 (fun _ => Nat.le_refl _) (LkHeapLeOn.refl _ H) hs0)))
        (ce_mapData_extFramed (mp := stRaw + 136#64)
          (ce_mapRec_mono E7 (fun _ => Nat.le_refl _) (LkHeapLeOn.refl _ H) hc4)))
        (ce_mapData_extFramed (mp := stRaw + 112#64)
          (ce_mapRec_mono E7 (fun _ => Nat.le_refl _) (LkHeapLeOn.refl _ H) hc3)))
        (ce_mapData_extFramed (mp := stRaw + 88#64)
          (ce_mapRec_mono E7 (fun _ => Nat.le_refl _) (LkHeapLeOn.refl _ H) hc2)))
        (ce_mapData_extFramed (mp := stRaw + 64#64)
          (ce_mapRec_mono E7 (fun _ => Nat.le_refl _) (LkHeapLeOn.refl _ H) hc1)))
        (ce_mapData_extFramed (mp := stRaw + 40#64)
          (ce_mapRec_mono E7 (fun _ => Nat.le_refl _) (LkHeapLeOn.refl _ H) hc0))
    intro q c hqc mx hmx
    exact sep_mem_of_left (by dsimp only [Fhdr0] at hmx; fperm hmx :
      ((((((((F ⋆ td.s1.mem (H, E7) (stRaw + 184#64)) ⋆ td.s0.mem (H, E7) (stRaw + 160#64)) ⋆
        td.c4.mem (H, E7) (stRaw + 136#64)) ⋆ td.c3.mem (H, E7) (stRaw + 112#64)) ⋆
        td.c2.mem (H, E7) (stRaw + 88#64)) ⋆ td.c1.mem (H, E7) (stRaw + 64#64)) ⋆
        td.c0.mem (H, E7) (stRaw + 40#64)) ⋆ _) mx) (fun _ hx => f0 q c hqc _ hx)
  refine ⟨ngPfx, ngIdx, _, by
    unfold LkDecodeTcStateData.mem at hmTdAll; dsimp only [td, sfCachesToLkDecodeTc] at hmTdAll
    fperm hmTdAll, fun m0 hm0 => ?_⟩
  have hm0' : (LkTwoZoneExtInv rt H LkPersistMap.empty E7 ⋆
      (lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆
       td.c0.mem (H, E7) (stRaw + 40#64) ⋆ td.c1.mem (H, E7) (stRaw + 64#64) ⋆
       td.c2.mem (H, E7) (stRaw + 88#64) ⋆ td.c3.mem (H, E7) (stRaw + 112#64) ⋆
       td.c4.mem (H, E7) (stRaw + 136#64) ⋆ td.s0.mem (H, E7) (stRaw + 160#64) ⋆
       td.s1.mem (H, E7) (stRaw + 184#64) ⋆ Fhdr0)) m0 := by
    dsimp only [Fhdr0, td, sfCachesToLkDecodeTc]; fperm hm0
  refine Or.inl (v2HeapInv_dec hFrE7 hInvTd hm0' fun _ H0 m1 hle0 _ hInv0 hm1 => ?_)
  have hc0_0 := ce_mapRec_mono E7 (fun q => by dsimp only [bagAdd, td]; omega) hle0 hc0
  have hc1_0 := ce_mapRec_mono E6 (fun q => by dsimp only [bagAdd, td]; omega) hle0 hc1
  have hc2_0 := ce_mapRec_mono E5 (fun q => by dsimp only [bagAdd, td]; omega) hle0 hc2
  have hc3_0 := ce_mapRec_mono E4 (fun q => by dsimp only [bagAdd, td]; omega) hle0 hc3
  have hc4_0 := ce_mapRec_mono E3 (fun q => by dsimp only [bagAdd, td]; omega) hle0 hc4
  have hs0_0 := ce_psetRec_mono E2 (fun q => by dsimp only [bagAdd, td]; omega) hle0 hs0
  have hs1_0 := ce_psetRec_mono E1 (fun q => by dsimp only [bagAdd, td]; omega) hle0 hs1
  have hFr6 : LkExtFramed E6 (td.c1.mem (H0, E6) (stRaw + 64#64) ⋆
      td.c2.mem (H0, E5) (stRaw + 88#64) ⋆ td.c3.mem (H0, E4) (stRaw + 112#64) ⋆
      td.c4.mem (H0, E3) (stRaw + 136#64) ⋆ td.s0.mem (H0, E2) (stRaw + 160#64) ⋆
      td.s1.mem (H0, E1) (stRaw + 184#64) ⋆ lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ Fhdr0) := by
    have f1 := ce_extFramed_union (ce_extFramed_union (ce_extFramed_union (ce_extFramed_union
      (ce_extFramed_union (ce_extFramed_union hFrRest
        (ce_psetData_extFramed (sp := stRaw + 184#64) hs1_0))
        (ce_psetData_extFramed (sp := stRaw + 160#64) hs0_0))
        (ce_mapData_extFramed (mp := stRaw + 136#64) hc4_0))
        (ce_mapData_extFramed (mp := stRaw + 112#64) hc3_0))
        (ce_mapData_extFramed (mp := stRaw + 88#64) hc2_0))
        (ce_mapData_extFramed (mp := stRaw + 64#64) hc1_0)
    intro q c hqc mx hmx
    exact sep_mem_of_left (by dsimp only [Fhdr0] at hmx; fperm hmx :
      (((((((F ⋆ td.s1.mem (H0, E1) (stRaw + 184#64)) ⋆ td.s0.mem (H0, E2) (stRaw + 160#64)) ⋆
        td.c4.mem (H0, E3) (stRaw + 136#64)) ⋆ td.c3.mem (H0, E4) (stRaw + 112#64)) ⋆
        td.c2.mem (H0, E5) (stRaw + 88#64)) ⋆ td.c1.mem (H0, E6) (stRaw + 64#64)) ⋆ _) mx)
      (fun _ hx => f1 q c hqc _ hx)
  have hm1_c0 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty (allocMapUnion E6 B0) ⋆
      td.c0.mem (H0, allocMapUnion E6 B0) (stRaw + 40#64) ⋆
      (td.c1.mem (H0, E6) (stRaw + 64#64) ⋆ td.c2.mem (H0, E5) (stRaw + 88#64) ⋆
       td.c3.mem (H0, E4) (stRaw + 112#64) ⋆ td.c4.mem (H0, E3) (stRaw + 136#64) ⋆
       td.s0.mem (H0, E2) (stRaw + 160#64) ⋆ td.s1.mem (H0, E1) (stRaw + 184#64) ⋆
       lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ Fhdr0)) m1 := by
    have s0 := sep_mono (fun _ => ce_mapMem_sub H0 (A2 := E7) (fun _ _ h => ce_subIn hD0 h))
      (by fperm hm1 : (td.c0.mem (H, E7) (stRaw + 40#64) ⋆ _) m1)
    have s1 := sep_mono (fun _ => ce_mapMem_sub H0 (A2 := E6) (fun _ _ h => ce_subIn hD1 h))
      (by fperm s0 : (td.c1.mem (H, E7) (stRaw + 64#64) ⋆ _) m1)
    have s2 := sep_mono (fun _ => ce_mapMem_sub H0 (A2 := E5) (fun _ _ h => ce_subIn hD2 h))
      (by fperm s1 : (td.c2.mem (H, E7) (stRaw + 88#64) ⋆ _) m1)
    have s3 := sep_mono (fun _ => ce_mapMem_sub H0 (A2 := E4) (fun _ _ h => ce_subIn hD3 h))
      (by fperm s2 : (td.c3.mem (H, E7) (stRaw + 112#64) ⋆ _) m1)
    have s4 := sep_mono (fun _ => ce_mapMem_sub H0 (A2 := E3) (fun _ _ h => ce_subIn hD4 h))
      (by fperm s3 : (td.c4.mem (H, E7) (stRaw + 136#64) ⋆ _) m1)
    have s5 := sep_mono (fun _ => ce_psetMem_sub H0 (A2 := E2) (fun _ _ h => ce_subIn hD5 h))
      (by fperm s4 : (td.s0.mem (H, E7) (stRaw + 160#64) ⋆ _) m1)
    have s6 := sep_mono (fun _ => ce_psetMem_sub H0 (A2 := E1) (fun _ _ h => ce_subIn hD6 h))
      (by fperm s5 : (td.s1.mem (H, E7) (stRaw + 184#64) ⋆ _) m1)
    dsimp only [E7] at s6; fperm s6
  refine v2_exprMap_destroy_step hc0_0 hD0 hInv0 hFr6 hm1_c0 fun H1 m2 hle1 _ hInv1 hm2 => ?_
  have hc1_1 := ce_mapRec_mono E6 (fun q => by dsimp only [bagAdd, td]; omega) hle1 hc1_0
  have hc2_1 := ce_mapRec_mono E5 (fun q => by dsimp only [bagAdd, td]; omega) hle1 hc2_0
  have hc3_1 := ce_mapRec_mono E4 (fun q => by dsimp only [bagAdd, td]; omega) hle1 hc3_0
  have hc4_1 := ce_mapRec_mono E3 (fun q => by dsimp only [bagAdd, td]; omega) hle1 hc4_0
  have hs0_1 := ce_psetRec_mono E2 (fun q => by dsimp only [bagAdd, td]; omega) hle1 hs0_0
  have hs1_1 := ce_psetRec_mono E1 (fun q => by dsimp only [bagAdd, td]; omega) hle1 hs1_0
  have hFr5 : LkExtFramed E5 (td.c2.mem (H1, E5) (stRaw + 88#64) ⋆
      td.c3.mem (H1, E4) (stRaw + 112#64) ⋆ td.c4.mem (H1, E3) (stRaw + 136#64) ⋆
      td.s0.mem (H1, E2) (stRaw + 160#64) ⋆ td.s1.mem (H1, E1) (stRaw + 184#64) ⋆
      lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
      lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ Fhdr0) := by
    have f2 := ce_extFramed_union (ce_extFramed_union (ce_extFramed_union (ce_extFramed_union
      (ce_extFramed_union hFrRest (ce_psetData_extFramed (sp := stRaw + 184#64) hs1_1))
        (ce_psetData_extFramed (sp := stRaw + 160#64) hs0_1))
        (ce_mapData_extFramed (mp := stRaw + 136#64) hc4_1))
        (ce_mapData_extFramed (mp := stRaw + 112#64) hc3_1))
        (ce_mapData_extFramed (mp := stRaw + 88#64) hc2_1)
    intro q c hqc mx hmx
    exact sep_mem_of_left (by dsimp only [Fhdr0] at hmx; fperm hmx :
      ((((((F ⋆ td.s1.mem (H1, E1) (stRaw + 184#64)) ⋆ td.s0.mem (H1, E2) (stRaw + 160#64)) ⋆
        td.c4.mem (H1, E3) (stRaw + 136#64)) ⋆ td.c3.mem (H1, E4) (stRaw + 112#64)) ⋆
        td.c2.mem (H1, E5) (stRaw + 88#64)) ⋆ _) mx) (fun _ hx => f2 q c hqc _ hx)
  have hm2_c1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty (allocMapUnion E5 B1) ⋆
      td.c1.mem (H1, allocMapUnion E5 B1) (stRaw + 64#64) ⋆
      (td.c2.mem (H1, E5) (stRaw + 88#64) ⋆ td.c3.mem (H1, E4) (stRaw + 112#64) ⋆
       td.c4.mem (H1, E3) (stRaw + 136#64) ⋆ td.s0.mem (H1, E2) (stRaw + 160#64) ⋆
       td.s1.mem (H1, E1) (stRaw + 184#64) ⋆ lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
       lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ Fhdr0)) m2 := by
    have s1 := sep_mono (fun _ => ce_mapMem_sub H1 (A2 := E6) (fun _ _ h => ce_subIn hD1 h))
      (by fperm hm2 : (td.c1.mem (H0, E6) (stRaw + 64#64) ⋆ _) m2)
    have s2 := sep_mono (fun _ => ce_mapMem_sub H1 (A2 := E5) (fun _ _ h => ce_subIn hD2 h))
      (by fperm s1 : (td.c2.mem (H0, E5) (stRaw + 88#64) ⋆ _) m2)
    have s3 := sep_mono (fun _ => ce_mapMem_sub H1 (A2 := E4) (fun _ _ h => ce_subIn hD3 h))
      (by fperm s2 : (td.c3.mem (H0, E4) (stRaw + 112#64) ⋆ _) m2)
    have s4 := sep_mono (fun _ => ce_mapMem_sub H1 (A2 := E3) (fun _ _ h => ce_subIn hD4 h))
      (by fperm s3 : (td.c4.mem (H0, E3) (stRaw + 136#64) ⋆ _) m2)
    have s5 := sep_mono (fun _ => ce_psetMem_sub H1 (A2 := E2) (fun _ _ h => ce_subIn hD5 h))
      (by fperm s4 : (td.s0.mem (H0, E2) (stRaw + 160#64) ⋆ _) m2)
    have s6 := sep_mono (fun _ => ce_psetMem_sub H1 (A2 := E1) (fun _ _ h => ce_subIn hD6 h))
      (by fperm s5 : (td.s1.mem (H0, E1) (stRaw + 184#64) ⋆ _) m2)
    dsimp only [E6] at s6; fperm s6
  refine v2_exprMap_destroy_step hc1_1 hD1 hInv1 hFr5 hm2_c1 fun H2 m3 hle2 _ hInv2 hm3 => ?_
  have hc2_2 := ce_mapRec_mono E5 (fun q => by dsimp only [bagAdd, td]; omega) hle2 hc2_1
  have hc3_2 := ce_mapRec_mono E4 (fun q => by dsimp only [bagAdd, td]; omega) hle2 hc3_1
  have hc4_2 := ce_mapRec_mono E3 (fun q => by dsimp only [bagAdd, td]; omega) hle2 hc4_1
  have hs0_2 := ce_psetRec_mono E2 (fun q => by dsimp only [bagAdd, td]; omega) hle2 hs0_1
  have hs1_2 := ce_psetRec_mono E1 (fun q => by dsimp only [bagAdd, td]; omega) hle2 hs1_1
  have hFr4 : LkExtFramed E4 (td.c3.mem (H2, E4) (stRaw + 112#64) ⋆
      td.c4.mem (H2, E3) (stRaw + 136#64) ⋆ td.s0.mem (H2, E2) (stRaw + 160#64) ⋆
      td.s1.mem (H2, E1) (stRaw + 184#64) ⋆ lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
      lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
      lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ Fhdr0) := by
    have f3 := ce_extFramed_union (ce_extFramed_union (ce_extFramed_union (ce_extFramed_union
      hFrRest (ce_psetData_extFramed (sp := stRaw + 184#64) hs1_2))
      (ce_psetData_extFramed (sp := stRaw + 160#64) hs0_2))
      (ce_mapData_extFramed (mp := stRaw + 136#64) hc4_2))
      (ce_mapData_extFramed (mp := stRaw + 112#64) hc3_2)
    intro q c hqc mx hmx
    exact sep_mem_of_left (by dsimp only [Fhdr0] at hmx; fperm hmx :
      (((((F ⋆ td.s1.mem (H2, E1) (stRaw + 184#64)) ⋆ td.s0.mem (H2, E2) (stRaw + 160#64)) ⋆
        td.c4.mem (H2, E3) (stRaw + 136#64)) ⋆ td.c3.mem (H2, E4) (stRaw + 112#64)) ⋆ _) mx)
      (fun _ hx => f3 q c hqc _ hx)
  have hm3_c2 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty (allocMapUnion E4 B2) ⋆
      td.c2.mem (H2, allocMapUnion E4 B2) (stRaw + 88#64) ⋆
      (td.c3.mem (H2, E4) (stRaw + 112#64) ⋆ td.c4.mem (H2, E3) (stRaw + 136#64) ⋆
       td.s0.mem (H2, E2) (stRaw + 160#64) ⋆ td.s1.mem (H2, E1) (stRaw + 184#64) ⋆
       lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
       lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ Fhdr0)) m3 := by
    have s2 := sep_mono (fun _ => ce_mapMem_sub H2 (A2 := E5) (fun _ _ h => ce_subIn hD2 h))
      (by fperm hm3 : (td.c2.mem (H1, E5) (stRaw + 88#64) ⋆ _) m3)
    have s3 := sep_mono (fun _ => ce_mapMem_sub H2 (A2 := E4) (fun _ _ h => ce_subIn hD3 h))
      (by fperm s2 : (td.c3.mem (H1, E4) (stRaw + 112#64) ⋆ _) m3)
    have s4 := sep_mono (fun _ => ce_mapMem_sub H2 (A2 := E3) (fun _ _ h => ce_subIn hD4 h))
      (by fperm s3 : (td.c4.mem (H1, E3) (stRaw + 136#64) ⋆ _) m3)
    have s5 := sep_mono (fun _ => ce_psetMem_sub H2 (A2 := E2) (fun _ _ h => ce_subIn hD5 h))
      (by fperm s4 : (td.s0.mem (H1, E2) (stRaw + 160#64) ⋆ _) m3)
    have s6 := sep_mono (fun _ => ce_psetMem_sub H2 (A2 := E1) (fun _ _ h => ce_subIn hD6 h))
      (by fperm s5 : (td.s1.mem (H1, E1) (stRaw + 184#64) ⋆ _) m3)
    dsimp only [E5] at s6; fperm s6
  refine v2_exprMap_destroy_step hc2_2 hD2 hInv2 hFr4 hm3_c2 fun H3 m4 hle3 _ hInv3 hm4 => ?_
  have hc3_3 := ce_mapRec_mono E4 (fun q => by dsimp only [bagAdd, td]; omega) hle3 hc3_2
  have hc4_3 := ce_mapRec_mono E3 (fun q => by dsimp only [bagAdd, td]; omega) hle3 hc4_2
  have hs0_3 := ce_psetRec_mono E2 (fun q => by dsimp only [bagAdd, td]; omega) hle3 hs0_2
  have hs1_3 := ce_psetRec_mono E1 (fun q => by dsimp only [bagAdd, td]; omega) hle3 hs1_2
  let Ftail3 := lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
    lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ Fhdr0
  have hFrT3 : LkExtFramed E0 Ftail3 := fun q c hqc mx hmx =>
    sep_mem_of_left (by
      dsimp only [Ftail3, Fhdr0] at hmx
      fperm hmx : (F ⋆ (lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
        lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
        lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
        lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆
        cell64 (stRaw + 16#64) envRaw ⋆ cell64 (stRaw + 208#64) envVer)) mx)
      (hFrRest q c hqc)
  have hm4' : (LkTwoZoneExtInv rt H3 LkPersistMap.empty E4 ⋆
      td.c3.mem (H3, E4) (stRaw + 112#64) ⋆ td.c4.mem (H3, E3) (stRaw + 136#64) ⋆
      td.s0.mem (H3, E2) (stRaw + 160#64) ⋆ td.s1.mem (H3, E1) (stRaw + 184#64) ⋆ Ftail3) m4 := by
    have s3 := sep_mono (fun _ => ce_mapMem_sub H3 (A2 := E4) (fun _ _ h => ce_subIn hD3 h))
      (by fperm hm4 : (td.c3.mem (H2, E4) (stRaw + 112#64) ⋆ _) m4)
    have s4 := sep_mono (fun _ => ce_mapMem_sub H3 (A2 := E3) (fun _ _ h => ce_subIn hD4 h))
      (by fperm s3 : (td.c4.mem (H2, E3) (stRaw + 136#64) ⋆ _) m4)
    have s5 := sep_mono (fun _ => ce_psetMem_sub H3 (A2 := E2) (fun _ _ h => ce_subIn hD5 h))
      (by fperm s4 : (td.s0.mem (H2, E2) (stRaw + 160#64) ⋆ _) m4)
    have s6 := sep_mono (fun _ => ce_psetMem_sub H3 (A2 := E1) (fun _ _ h => ce_subIn hD6 h))
      (by fperm s5 : (td.s1.mem (H2, E1) (stRaw + 184#64) ⋆ _) m4)
    dsimp only [Ftail3]; fperm s6
  refine ce_destroy_tail4 hc3_3 hc4_3 hs0_3 hs1_3 hD6 hD5 hD4 hD3 hFrT3 hInv3 hm4'
    fun H7 m8 hleT hInv7 hm8 => ?_
  refine ⟨envRaw, envVer, _, by dsimp only [Ftail3, Fhdr0] at hm8; fperm hm8, fun m9 hm9 => ?_⟩
  have w0 : LkHeapLeOn (HeapReach H (rcSupp R)) H H0 :=
    hle0.anti (fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have w1 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H1 :=
    hle1.anti (fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have w2 : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2 :=
    hle2.anti (fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have w3 : LkHeapLeOn (HeapReach H2 (rcSupp R)) H2 H3 :=
    hle3.anti (fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hleAll := lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans
    (lkHeapLeOn_reach_trans w0 w1) w2) w3) hleT
  have hm9Init : (LkTwoZoneExtInv rt H7 LkPersistMap.empty extRest ⋆
      (LkDecodeTcStateData.init 1#64 0#64).mem (H7, extRest) stRaw rt pool 0#64 ⋆ F) m9 := by
    have hEM : ∀ (a : BitVec 64) {mx : Mem 64},
        lkExprMapMem a 0#64 0#64 0#64 mx → LkDecodeExprMapData.empty.mem (H7, extRest) a mx :=
      fun _ _ hx => by unfold LkDecodeExprMapData.mem LkDecodeExprMapData.empty; simp [hx]
    have hEP : ∀ (a : BitVec 64) {mx : Mem 64},
        lkExprPsetMem a 0#64 0#64 0#64 mx → LkDecodeExprPsetData.empty.mem (H7, extRest) a mx :=
      fun _ _ hx => by unfold LkDecodeExprPsetData.mem LkDecodeExprPsetData.empty; simp [hx]
    have s0 := sep_mono (fun _ => hEM (stRaw + 40#64))
      (by dsimp only [E0] at hm9; fperm hm9 : (lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆ _) m9)
    have s1 := sep_mono (fun _ => hEM (stRaw + 64#64))
      (by fperm s0 : (lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆ _) m9)
    have s2 := sep_mono (fun _ => hEM (stRaw + 88#64))
      (by fperm s1 : (lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆ _) m9)
    have s3 := sep_mono (fun _ => hEM (stRaw + 112#64))
      (by fperm s2 : (lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆ _) m9)
    have s4 := sep_mono (fun _ => hEM (stRaw + 136#64))
      (by fperm s3 : (lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆ _) m9)
    have s5 := sep_mono (fun _ => hEP (stRaw + 160#64))
      (by fperm s4 : (lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆ _) m9)
    have s6 := sep_mono (fun _ => hEP (stRaw + 184#64))
      (by fperm s5 : (lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆ _) m9)
    unfold LkDecodeTcStateData.mem LkDecodeTcStateData.init; dsimp only; fperm s6
  exact hQ H7 m9 hleAll hInv7 hm9Init

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 ceBufOf
#assert_std3 v2_exprMap_destroy_step
#assert_std3 v2_exprPset_destroy_step
#assert_std3 sfMemSafeCachesWf_destroy_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCacheExitSafe
