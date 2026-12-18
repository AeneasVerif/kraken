/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Mock `LkTwoZoneExtInv`-Backed HashMap & PSet Externs (`14`–`18`, `UnivTcCicEnvWpCache`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
direct `#assert_std3` on 100% of public declarations) companion module discharging ALL `5`
HashMap and PSet extern fields of `TcLowerCicInv` (`sf_mapInsert_ok`, `sf_mapFind_whnf_sound`,
`sf_mapFind_infer_sound`, `sf_psetInsert_ok`, `sf_psetContains_defEq_sound`) over unified
`LkTwoZoneExtInv` (`[P0-5]`):

- **`[P1-2]` Binder-name obstruction removed**: `SfMapInferBindCompat` is completely eliminated;
  `sf_mapFind_infer_sound` returns alpha-equiv-invariant `SfTcInferPost`.
- **`[P0-3]` Scoped cache entries**: all 5 cache ops respect `(lps, fvSt)`-scoped `SfCtxCompat`.
- **`[P0-4]` Honest eviction & OOM RC safety**: `SfMapEvictSafe` adds `ent.val ≠ vNew` and uses
  real `LkDecOomSafeOnExt` + `lkWorklistDropOomSafe_incAtN` (also reused by `sf_applyRevArgs_spec`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCache

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicEnvWpCache leaked arch imports: {arch.toList}"

public section


/-! ## 1. All `5` HashMap & PSet Extern Discharges (`14`–`18`) -/

private def lkZoneCore_cast_ext {rt : BitVec 64} {H : LkHeapMap} {e1 e2 : AllocMap}
    (h : e1 = e2) (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 e1 0) :
    LkZoneCoreData rt H [] LkHeapMap.empty 0 e2 0 := h ▸ w

private theorem lkZoneCore_cast_ext_fields {rt : BitVec 64} {H : LkHeapMap} {e1 e2 : AllocMap}
    (h : e1 = e2) (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 e1 0) :
    (lkZoneCore_cast_ext h w).regs = w.regs ∧ (lkZoneCore_cast_ext h w).live = w.live ∧
    (lkZoneCore_cast_ext h w).rm = w.rm ∧ (lkZoneCore_cast_ext h w).addrs = w.addrs ∧
    (lkZoneCore_cast_ext h w).dsRest = w.dsRest ∧
    (lkZoneCore_cast_ext h w).dsCapBytes = w.dsCapBytes := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lkDecRc1_incRcN_eq_or_sticky_c (h : LeanObjHdr) (h0 : h.rc ≠ 0#32) :
    lkDecRc1 (lkIncRcN h 1) = h ∨ lkRcIsLastRef (lkDecRc1 (lkIncRcN h 1)).rc = false := by
  have hcond : ¬ ((1 : Nat) = 0 ∨ h.rc = 0#32) := fun hc => hc.elim (by decide) h0
  have hstLo : 2 ^ 31 ≤ lkRcSticky.toNat := by decide
  have hstLe : lkRcSticky.toNat ≤ lkRcStickyDrop.toNat := by decide
  have hskLo : 2 ^ 31 ≤ lkRcStuckSt.toNat := by decide
  have hskLe : lkRcStuckSt.toNat ≤ lkRcStickyDrop.toNat := by decide
  have h1Pos : 1 ≤ h.rc.toNat := Nat.pos_of_ne_zero fun hz => h0 (BitVec.eq_of_toNat_eq hz)
  have hstickyNoop : ∀ x : LeanObjHdr,
      2 ^ 31 ≤ x.rc.toNat → x.rc.toNat ≤ lkRcStickyDrop.toNat → lkDecRc1 x = x := by
    intro x hlo hhi; unfold lkDecRc1
    have c1 : ¬ (1 < x.rc.toNat ∧ x.rc.toNat < 2 ^ 31) := by omega
    have c2 : ¬ (lkRcStickyDrop.toNat < x.rc.toNat ∧ x.rc.toNat < 0xFFFFFFFF) := by omega
    rw [ite_eq_right c1, ite_eq_right c2]
  unfold lkIncRcN; rw [ite_eq_right hcond]
  by_cases hlt : h.rc.toNat < 2 ^ 31
  · rw [ite_eq_left hlt]
    by_cases hlt1 : h.rc.toNat + 1 < 2 ^ 31
    · rw [ite_eq_left hlt1]; left; unfold lkDecRc1
      have htn : (BitVec.ofNat 32 (h.rc.toNat + 1)).toNat = h.rc.toNat + 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_left (by dsimp only; rw [htn]; omega)]
      have hrcEq : BitVec.ofNat 32 (h.rc.toNat + 1) - 1#32 = h.rc := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; rw [htn]; change 1 ≤ _; omega), htn,
          show (1#32 : BitVec 32).toNat = 1 from rfl]; omega
      cases h; simp only [LeanObjHdr.mk.injEq, and_true]; exact hrcEq
    · rw [ite_eq_right hlt1]; right; rw [hstickyNoop _ hskLo hskLe]
      exact rcAtLeast1More_not_lastRef (rc1 := h.rc) (Or.inr (Or.inl ⟨hskLo, hskLe⟩)) h0
  · rw [ite_eq_right hlt]
    by_cases hleS : h.rc.toNat ≤ lkRcSticky.toNat
    · rw [ite_eq_left hleS]; left; exact hstickyNoop h (by omega) (Nat.le_trans hleS hstLe)
    · rw [ite_eq_right hleS]
      by_cases h1 : 1 < h.rc.toNat - lkRcSticky.toNat
      · rw [ite_eq_left h1]
        have hsubN : (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat = h.rc.toNat - 1 := by
          have := h.rc.isLt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        by_cases hsd : h.rc.toNat - 1 ≤ lkRcStickyDrop.toNat
        · right
          rw [hstickyNoop _ (by dsimp only; rw [hsubN]; omega)
            (by dsimp only; rw [hsubN]; exact hsd)]
          exact rcAtLeast1More_not_lastRef (rc1 := h.rc)
            (Or.inr (Or.inl ⟨by dsimp only; rw [hsubN]; omega,
              by dsimp only; rw [hsubN]; exact hsd⟩)) h0
        · left; unfold lkDecRc1
          have c1 : ¬ (1 < (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat ∧
              (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat < 2 ^ 31) := by rw [hsubN]; omega
          have c2 : lkRcStickyDrop.toNat < (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat ∧
              (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat < 0xFFFFFFFF := by
            have := h.rc.isLt; rw [hsubN]; omega
          rw [ite_eq_right c1, ite_eq_left c2]
          have hrcEq : BitVec.ofNat 32 (h.rc.toNat - 1) + 1#32 = h.rc := by
            apply BitVec.eq_of_toNat_eq
            have := h.rc.isLt
            rw [BitVec.toNat_add, hsubN, show (1#32 : BitVec 32).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
          cases h; simp only [LeanObjHdr.mk.injEq, and_true]; exact hrcEq
      · rw [ite_eq_right h1]; right; rw [hstickyNoop _ hstLo hstLe]
        exact rcAtLeast1More_not_lastRef (rc1 := h.rc) (Or.inr (Or.inl ⟨hstLo, hstLe⟩)) h0

private theorem lkTwoZoneExt_dec_oom_keep_v {M : Nat} {rt v o : BitVec 64} {H : LkHeapMap}
    {S0 : BitVec 64 → Prop} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hExtFr : LkExtFramed ext F)
    (htc1 : LkHeapTcWf M (H.incAtN v 1))
    (hcs1 : ∀ p obj, (H.incAtN v 1) p = some obj → LkObjCsSzWf obj)
    (hSv : S0 v) (hvLive : ∃ ov, H v = some ov)
    (hrcV : ∀ ov, H v = some ov → ov.hdr.rc ≠ 0#32)
    (hEv : o ≠ v → LkDecOomSafeOnExt M H S0 o)
    (hm : (LkTwoZoneExtInv rt (H.incAtN v 1) LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H2 m', LkHeapLeOn S0 (H.incAtN v 1) H2 → LkHeapTcWf M H2 →
      (∀ p obj, H2 p = some obj → LkObjCsSzWf obj) →
      (LkDecNonFreeAt H2 v ∨ (H2 = H ∧ o = v)) →
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, o, ()) m Q (fun _ _ _ _ => False) := by
  let H1 := H.incAtN v 1
  have hInc := heapIncAt_of_incAtN (H := H) (v := v) hrcV
  obtain ⟨ov, hov⟩ := hvLive
  by_cases hovEq : o = v
  · subst hovEq
    have hnf := heapIncAt_nonFreeAt hInc ⟨ov, hov⟩
    refine lkTwoZoneExt_dec_nonfree_step hExtFr hm hnf fun m' hm' => ?_
    refine hQ 0#32 (H1.decSharedAt o) m' (lkHeapLe_of_decSharedAt H1 o).to_on
      (lkHeapTcWf_decSharedAt htc1 o) (lkObjCsSzWf_decSharedAt hcs1 o) ?_ hm'
    have hH1o : H1 o = some { ov with hdr := lkIncRcN ov.hdr 1 } := by
      unfold H1 LkHeapMap.incAtN; rw [hov]; simp [LkHeapMap.insert]
    rcases lkDecRc1_incRcN_eq_or_sticky_c ov.hdr (hrcV ov hov) with hEq | hnl
    · have hHeapEq : H1.decSharedAt o = H := by
        funext q; unfold LkHeapMap.decSharedAt; rw [hH1o]; dsimp only
        by_cases hqo : q = o
        · subst hqo; simp [LkHeapMap.insert, hEq, hov]
        · simp only [LkHeapMap.insert, hqo, ↓reduceIte]; exact hInc.1 q hqo
      exact Or.inr ⟨hHeapEq, rfl⟩
    · left; unfold LkHeapMap.decSharedAt; rw [hH1o]; dsimp only
      exact Or.inr (Or.inr ⟨{ ov with hdr := lkDecRc1 (lkIncRcN ov.hdr 1) },
        by simp [LkHeapMap.insert], hnl⟩)
  · rcases hEv hovEq with hnf | ⟨eo, steps, ho, hlast, hdrop⟩
    · have hnf1 : LkDecNonFreeAt H1 o := by
        rcases hnf with rfl | hsc | ⟨eo, heo, hnl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · exact Or.inr (Or.inr ⟨eo, by dsimp only [H1]; rw [hInc.1 o hovEq]; exact heo, hnl⟩)
      refine lkTwoZoneExt_dec_nonfree_step hExtFr hm hnf1 fun m' hm' => ?_
      refine hQ 0#32 (H1.decSharedAt o) m' (lkHeapLe_of_decSharedAt H1 o).to_on
        (lkHeapTcWf_decSharedAt htc1 o) (lkObjCsSzWf_decSharedAt hcs1 o) ?_ hm'
      left
      have hH1v : H1 v = some { ov with hdr := lkIncRcN ov.hdr 1 } := by
        unfold H1 LkHeapMap.incAtN; rw [hov]; simp [LkHeapMap.insert]
      have hDecV : (H1.decSharedAt o) v = some { ov with hdr := lkIncRcN ov.hdr 1 } := by
        unfold LkHeapMap.decSharedAt; cases h1o : H1 o with
        | none => exact hH1v
        | some _ => simp [LkHeapMap.insert, Ne.symm hovEq, hH1v]
      exact Or.inr (Or.inr ⟨_, hDecV,
        rcAtLeast1More_not_lastRef (rcAtLeast1More_inc1 ov.hdr (hrcV ov hov)) (hrcV ov hov)⟩)
    · have hIncEr : HeapIncAt v (H.erase o) (H1.erase o) := by
        refine ⟨fun q hqv => by
          by_cases hqo : q = o
          · subst hqo; simp [LkHeapMap.erase]
          · dsimp only [H1]; simp [LkHeapMap.erase, hqo, hInc.1 q hqv], ?_⟩
        rw [lkHeapMap_erase_ne _ (Ne.symm hovEq), lkHeapMap_erase_ne _ (Ne.symm hovEq)]
        exact hInc.2
      have hdropHi := lkWorklistDropOomSafe_incAtN hSv ⟨ov, hov⟩ steps o eo (H.erase o) []
        LkHeapMap.empty hdrop (H1.erase o) hIncEr
      have hleBack : LkHeapLe H1 H := by
        intro q ob _ hq; by_cases hqv : q = v
        · subst hqv; have h2 := hInc.2; rw [hov] at h2
          obtain ⟨oh, hoh, _, _, _, hpay, htag, hoth, hcs, _⟩ := h2
          dsimp only [H1] at hq; rw [hoh] at hq; injection hq with hEq; subst hEq
          exact ⟨ov, hov, hpay.symm, htag.symm, hoth.symm, hcs.symm⟩
        · dsimp only [H1] at hq; rw [hInc.1 q hqv] at hq; exact ⟨ob, hq, rfl, rfl, rfl, rfl⟩
      refine lkTwoZoneExt_dec_free_step hExtFr hm (by rw [hInc.1 o hovEq]; exact ho)
        hlast hdropHi fun H2 m' ⟨H_base, hInc', hleB, htcB, hcsB⟩ hm' => ?_
      have hvBase : ∃ ob, H_base v = some ob := by
        obtain ⟨ob, hob, _⟩ := hleB v ov hSv hov; exact ⟨ob, hob⟩
      exact hQ 1#32 H2 m' (hleBack.to_on.trans (hleB.trans (heapIncAt_to_heapLe hInc').to_on))
        (heapIncAt_to_heapTcWf hInc' htcB) (heapIncAt_to_csSzWf hInc' hcsB)
        (Or.inl (heapIncAt_nonFreeAt hInc' hvBase)) hm'

private theorem sfSetMap_roots_sub {cs : SfTcCaches} {slot : SfCacheSlot} {msA : SfMapState}
    (hsub : ∀ e ∈ msA.es, e.state ≠ 0#32 →
      ∃ e0 ∈ (sfGetMap cs slot).es, e0.state ≠ 0#32 ∧ e0.key = e.key ∧ e0.val = e.val) :
    ∀ q, (sfSetMap cs slot msA).roots q → cs.roots q := by
  intro q hq; cases slot <;> dsimp only [SfTcCaches.roots, sfSetMap, sfGetMap] at hsub hq ⊢
  · rcases hq with ⟨e, he, hst, hkv⟩ | hrest
    · obtain ⟨e0, he0, hs0, hk0, hv0⟩ := hsub e he hst
      exact Or.inl ⟨e0, he0, hs0, by rw [hk0, hv0]; exact hkv⟩
    · exact Or.inr hrest
  · rcases hq with h0 | ⟨e, he, hst, hkv⟩ | hrest
    · exact Or.inl h0
    · obtain ⟨e0, he0, hs0, hk0, hv0⟩ := hsub e he hst
      exact Or.inr (Or.inl ⟨e0, he0, hs0, by rw [hk0, hv0]; exact hkv⟩)
    · exact Or.inr (Or.inr hrest)
  · rcases hq with h0 | h1 | ⟨e, he, hst, hkv⟩ | hrest
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · obtain ⟨e0, he0, hs0, hk0, hv0⟩ := hsub e he hst
      exact Or.inr (Or.inr (Or.inl ⟨e0, he0, hs0, by rw [hk0, hv0]; exact hkv⟩))
    · exact Or.inr (Or.inr (Or.inr hrest))
  · rcases hq with h0 | h1 | h2 | ⟨e, he, hst, hkv⟩ | hrest
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · obtain ⟨e0, he0, hs0, hk0, hv0⟩ := hsub e he hst
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e0, he0, hs0, by rw [hk0, hv0]; exact hkv⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hrest)))
  · rcases hq with h0 | h1 | h2 | h3 | ⟨e, he, hst, hkv⟩ | hrest
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · obtain ⟨e0, he0, hs0, hk0, hv0⟩ := hsub e he hst
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨e0, he0, hs0, by rw [hk0, hv0]; exact hkv⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hrest))))

/-- Framed core `lk_expr_map_insert` live WP (`[P0-4]`, `[R2-P0-1]`): preserves arbitrary
untouched frame `Frest` (e.g., `lkEnvLiveMemVer H0`) and reports exact `cs'.roots ⊆ cs.roots` on
OOM (`r = 2#32`) and `LkDecNonFreeAt H' v ∨ (H' = H ∧ cs.roots v)` on success (`r ≠ 2#32`). -/
theorem sfMapInsert_core_spec {cfg : SfTcConfig} {env : SpecVEnv} {lkenv : LkEnv}
    {lps : List LkName} {fvSt : SfFVarStore} {H : LkHeapMap} {dyn : SfTcDyn} {cs : SfTcCaches}
    {slot : SfCacheSlot} {kE v : BitVec 64} {m : Mem 64}
    {E : BitVec 64 → Prop} {Frest : Mem 64 → Prop} {Q : Post [i32]}
    (htc : LkHeapTcWf cfg.M H) (hcs0 : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hcs : cs.Wf env lkenv lps fvSt H)
    (hm : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs.bufLive ⋆ cs.mem cfg.st ⋆ Frest) m)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (hent : slot.entryOk env lkenv lps fvSt H kE v)
    (hEv0 : ∀ (msA : SfMapState) (dst : Nat) (hdst : dst < msA.es.length),
      (∀ e ∈ msA.es, e.state ≠ 0#32 →
        ∃ e0 ∈ (sfGetMap cs slot).es, e0.state ≠ 0#32 ∧ e0.val = e.val) →
      (msA.es[dst]'hdst).state ≠ 0#32 → (msA.es[dst]'hdst).val ≠ v →
      LkDecOomSafeOnExt cfg.M H
        (SfTcRootSet lkenv H dyn
          (sfSetMap cs slot { msA with es := msA.es.set dst { msA.es[dst]'hdst with val := v } })
          E)
        (msA.es[dst]'hdst).val)
    (hQ : ∀ r H' cs' m', LkHeapLeOn (SfTcRootSet lkenv H dyn cs' E) H H' →
      LkHeapTcWf cfg.M H' → (∀ p o, H' p = some o → LkObjCsSzWf o) →
      cs'.Wf env lkenv lps fvSt H' →
      (r = 2#32 → H' = H ∧ ∀ q, cs'.roots q → cs.roots q) →
      (r ≠ 2#32 → LkDecNonFreeAt H' v ∨ (H' = H ∧ cs.roots v)) →
      (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty cs'.bufLive ⋆ cs'.mem cfg.st ⋆ Frest) m' →
      Q (r, ()) m') :
    lkExprMapInsertLiveSpec lkDecExtCoreSpec (cfg.rt, cfg.pool, slot.addr cfg.st, kE, v, ()) m Q
      (fun _ _ _ _ => False) := by
  have hwfH0 := lkTwoZoneExt_heapWf (by fperm hm)
  obtain ⟨⟨kExpr, hkLive⟩, ⟨vExpr, hvLive⟩⟩ := sfSlot_entryOk_exprs slot hent
  obtain ⟨hmsW, hmsS⟩ := sfTcCaches_getMap_wf slot hcs
  let ms := sfGetMap cs slot
  let TcTail : Mem 64 → Prop := sfRestMapMem cs slot cfg.st ⋆ Frest
  have hmFocus : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs.bufLive ⋆
      (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_map_focus slot (by fperm hm : (cs.mem cfg.st ⋆ _) m)
    dsimp only [TcTail, ms]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H [] LkHeapMap.empty 0 cs.bufLive 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)) m)
  obtain ⟨mObjs, mNonObjs, huO0, hdO0, hmObjs, hmRest0⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; fperm hmW0 :
      (lkHeapObjsMem H w0.addrs ⋆
       (MultiHeapInv cfg.rt w0.regs w0.live ⋆ lkRtMetaMem cfg.rt w0.rm ⋆
        lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)) m)
  have hNoSynObjs : LkNoNonMissingSyntaxMData (LiveNatIn H) mObjs :=
    fun p md e' k s hExpr hMem =>
      hNoSyn p md e' k s (lkExprMemAt_lift_b (F := Eq mNonObjs)
        (by have h0 : (Eq mObjs ⋆ Eq mNonObjs) m :=
              sep_iff.mpr ⟨mObjs, mNonObjs, huO0, hdO0, rfl, rfl⟩
            fperm h0) hExpr) hMem
  have hAfter : ∀ (msA : SfMapState)
      (wA : LkZoneCoreData cfg.rt H [] LkHeapMap.empty 0 (sfSetMap cs slot msA).bufLive 0)
      (mA : Mem 64),
      wA.addrs = w0.addrs →
      (sfSetMap cs slot msA).Wf env lkenv lps fvSt H →
      msA.entries ≠ 0#64 → msA.cap ≠ 0#64 → msA.len.toNat < msA.cap.toNat →
      (∀ e ∈ msA.es, e.state ≠ 0#32 →
        ∃ e0 ∈ ms.es, e0.state ≠ 0#32 ∧ e0.key = e.key ∧ e0.val = e.val) →
      (MultiHeapInv cfg.rt wA.regs wA.live ⋆ Eq mObjs ⋆ lkRtMetaMem cfg.rt wA.rm ⋆
       lkDelStackMem wA.rm [] wA.dsRest wA.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem LkPersistMap.empty ⋆ msA.mem (slot.addr cfg.st) ⋆ TcTail) mA →
      lkExprMapInsertAfterLiveSpec lkDecExtCoreSpec cfg.rt cfg.pool (slot.addr cfg.st)
        kE v mA Q := by
    intro msA wA mA hAddrsEq hcsA hneA hcapA hlenLt hsubOld hmA
    let csA := sfSetMap cs slot msA
    obtain ⟨hmsAW, hmsAS⟩ := sfTcCaches_getMap_wf slot hcsA
    have hmsEq : sfGetMap csA slot = msA := by cases slot <;> rfl
    rw [hmsEq] at hmsAW hmsAS
    have hcsSetId : ∀ msB, sfSetMap csA slot msB = sfSetMap cs slot msB := fun msB => by
      cases slot <;> rfl
    let FtailA : Mem 64 → Prop :=
      lkDelStackMem wA.rm [] wA.dsRest wA.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ TcTail
    obtain ⟨mMH, mR, huA, hdA, hmMH, hmR⟩ := sep_iff.mp (by
      unfold SfMapState.mem at hmA; dsimp only [FtailA]; fperm hmA :
      (MultiHeapInv cfg.rt wA.regs wA.live ⋆
       (Eq mObjs ⋆ lkRtMetaMem cfg.rt wA.rm ⋆
        lkExprMapHdrMem (slot.addr cfg.st) msA.entries msA.cap msA.len ⋆
        lkExprMapBufFoot msA.entries msA.cap msA.es msA.allocCap ⋆ FtailA)) mA)
    have hwfA : LkMapHeapWf cfg.M wA.live H wA.addrs mObjs :=
      ⟨wA.nd, wA.domH, htc, hNoSynObjs, fun p o hp =>
        let hw := wA.objWf p o (Or.inl hp)
        ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcs0 p o hp,
         hw.2.2.2.2.2.2⟩⟩
    have hkeyOf : ∀ e ∈ msA.es, e.state ≠ 0#32 → ∃ ke, LiveExprIn H e.key ke := fun e he hs =>
      (sfSlot_entryOk_exprs slot (hmsAS e he hs)).1
    let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
      if h : ∃ ke, LiveExprIn H p ke then Classical.choose h else .bvar 0
    have hSlotKeys : ∀ e ∈ msA.es, e.state ≠ 0#32 → e.keyHash = lkDataHash kExpr.data →
        LiveExprIn H e.key (keyOf e.key) := fun e he hs _ => by
      have hex := hkeyOf e he hs; dsimp only [keyOf]; rw [dite_eq_left hex]
      exact Classical.choose_spec hex
    have mkExt : ∀ (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom wA.regs regs' → (MultiHeapInv cfg.rt regs' wA.live ⋆ Eq mR) m' →
        (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty csA.bufLive ⋆
         (msA.mem (slot.addr cfg.st) ⋆ TcTail)) m' := fun regs' m' _ hm' => by
      have h1 : (MultiHeapInv cfg.rt regs' wA.live ⋆ Eq mObjs ⋆ lkRtMetaMem cfg.rt wA.rm ⋆
          lkExprMapHdrMem (slot.addr cfg.st) msA.entries msA.cap msA.len ⋆
          lkExprMapBufFoot msA.entries msA.cap msA.es msA.allocCap ⋆ FtailA) m' := by
        have h := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'; fperm h
      have h2 := sep_mono (P' := lkHeapObjsMem H wA.addrs)
        (fun _ hx => by subst hx; rw [hAddrsEq]; exact hmObjs) (by fperm h1 : (Eq mObjs ⋆ _) m')
      let wA' : LkZoneCoreData cfg.rt H [] LkHeapMap.empty 0 csA.bufLive 0 :=
        { wA with regs := regs' }
      have hcore := lkZoneCore_pack wA'
        (F := LkPersistMem LkPersistMap.empty ⋆ msA.mem (slot.addr cfg.st) ⋆ TcTail)
        (by dsimp only [LkZoneCoreData.mem, wA', FtailA] at h2 ⊢; unfold SfMapState.mem; fperm h2)
      exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩
    have unfocus : ∀ {H' : LkHeapMap} {msB : SfMapState} {mB : Mem 64},
        (sfSetMap cs slot msB).bufLive = csA.bufLive →
        (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty csA.bufLive ⋆
         (msB.mem (slot.addr cfg.st) ⋆ TcTail)) mB →
        (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty (sfSetMap cs slot msB).bufLive ⋆
         (sfSetMap cs slot msB).mem cfg.st ⋆ Frest) mB := by
      intro H' msB mB hblEq hmB; rw [← hblEq] at hmB
      have hmCs := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hmB; fperm hmB)
      fperm hmCs
    refine ⟨cfg.M, H, keyOf, kExpr, wA.regs, wA.live, wA.rm, wA.addrs, msA.entries, msA.cap,
      msA.len, msA.es, msA.allocCap, FtailA, mObjs, mR, hwfA, hcapA, hneA, (hmsAW.2.2.2 hneA).1,
      (hmsAW.2.2.2 hneA).2.1, sep_iff.mpr ⟨mMH, mR, huA, hdA, hmMH, rfl⟩,
      by rw [hAddrsEq]; exact hmObjs, hmR, hkLive, hSlotKeys,
      fun regs' m' hg hm' => hQ 2#32 H csA m' (LkHeapLeOn.refl _ H) htc hcs0 hcsA
        (fun _ => ⟨rfl, sfSetMap_roots_sub hsubOld⟩) (fun h => absurd rfl h)
        (unfocus rfl (mkExt regs' m' hg hm')),
      fun dst hdst regs' m2 hst0 hg hm2 => ?_,
      fun dst hdst regs' m2 hstNe hkh heqv hg hm2 => ?_⟩
    · have hm2Ext := mkExt regs' m2 hg hm2
      have hkPtr : LiveObjPtrOrNull H kE := Or.inr (Or.inr (liveExpr_ptr_props hkLive).2.2)
      refine sfTcInv_inc_step htc hcs0 hkPtr hm2Ext fun m3 htc1 hcs01 hm3 => ?_
      have hle1 := lkHeapLe_of_incAtN H kE 1
      have hvPtr : LiveObjPtrOrNull (H.incAtN kE 1) v :=
        liveObjPtrOrNull_mono hle1 (Or.inr (Or.inr (liveExpr_ptr_props hvLive).2.2))
      refine ⟨LkTwoZoneExtInv cfg.rt (H.incAtN kE 1) LkPersistMap.empty csA.bufLive ⋆ TcTail,
        by unfold SfMapState.mem at hm3; fperm hm3, ?_⟩
      refine sfTcInv_inc_step htc1 hcs01 hvPtr hm3 fun m4 htc2 hcs02 hm4 => ?_
      have hle2 := hle1.trans (lkHeapLe_of_incAtN (H.incAtN kE 1) v 1)
      let H2 := (H.incAtN kE 1).incAtN v 1
      refine ⟨LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty csA.bufLive ⋆ TcTail,
        by unfold SfMapState.mem at hm4; fperm hm4, fun m5 hm5 => ?_⟩
      let msNew : SfMapState :=
        { msA with len := msA.len + 1#64,
                   es := msA.es.set dst ⟨kE, v, lkDataHash kExpr.data, 1#32⟩ }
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
              (Nat.succ_le_succ h3),
           h4, h5, h6⟩⟩
      have hSNew : SfMapSemOk (slot.entryOk env lkenv lps fvSt H2) msNew.es := by
        intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
        by_cases hjd : j = dst
        · subst hjd; simp only [msNew, List.getElem_set_self]
          exact sfSlot_entryOk_mono slot hle2 hent
        · simp only [msNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
          exact sfSlot_entryOk_mono slot hle2
            (hmsAS (msA.es[j]'(by simp [msNew] at hj; omega)) (List.getElem_mem _) hst)
      have hcsNew : (sfSetMap cs slot msNew).Wf env lkenv lps fvSt H2 := by
        rw [← hcsSetId msNew]
        exact sfTcCaches_wf_setMap slot msNew (sfTcCaches_wf_mono hle2 hcsA) hWNew hSNew
      have hblNew : (sfSetMap cs slot msNew).bufLive = csA.bufLive := by
        rw [← hcsSetId msNew]; exact sfTcCaches_bufLive_same_map (by rw [hmsEq]) (by rw [hmsEq])
      have hrcV1 : ∀ o, (H.incAtN kE 1) v = some o → o.hdr.rc ≠ 0#32 :=
        fun o ho => lkTwoZoneExt_rc_ne0 hm3 v o ho
      have hvLive1 : ∃ o, (H.incAtN kE 1) v = some o :=
        let ⟨ov, hov⟩ := (liveExpr_ptr_props hvLive).2.2
        let ⟨ov1, hov1, _⟩ := hle1 v ov trivial hov; ⟨ov1, hov1⟩
      exact hQ 1#32 H2 (sfSetMap cs slot msNew) m5 hle2.to_on htc2 hcs02 hcsNew
        (fun h => absurd h (by decide))
        (fun _ => Or.inl (heapIncAt_nonFreeAt (heapIncAt_of_incAtN hrcV1) hvLive1))
        (unfocus hblNew (by unfold SfMapState.mem; fperm hm5))
    · have hm2Ext := mkExt regs' m2 hg hm2
      have hvPtr : LiveObjPtrOrNull H v := Or.inr (Or.inr (liveExpr_ptr_props hvLive).2.2)
      refine sfTcInv_inc_step htc hcs0 hvPtr hm2Ext fun m3 htc1 hcs01 hm3 => ?_
      have hle1 := lkHeapLe_of_incAtN H v 1; let H1 := H.incAtN v 1
      refine ⟨LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty csA.bufLive ⋆ TcTail,
        by unfold SfMapState.mem at hm3; fperm hm3, fun m4 hm4 => ?_⟩
      let ent := msA.es[dst]'hdst
      let msUpd : SfMapState := { msA with es := msA.es.set dst { ent with val := v } }
      let csUpd := sfSetMap cs slot msUpd
      have hWUpd : msUpd.Wf := by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmsAW.2.2.2 hneA
        refine ⟨hmsAW.1, hmsAW.2.1, fun h0 => absurd h0 hneA, fun _ =>
          ⟨by simp [msUpd, h1], h2,
           by dsimp only [msUpd, ent]; rw [mapCountUsed_set_used]; exact h3,
           h4, h5, h6⟩⟩
      have hEntKeyLive : LiveExprIn H ent.key (keyOf ent.key) :=
        hSlotKeys ent (List.getElem_mem hdst) hstNe hkh
      have hwfH1 : LkHeapWf H1 := lkTwoZoneExt_heapWf (by fperm hm3)
      have hSUpd : SfMapSemOk (slot.entryOk env lkenv lps fvSt H1) msUpd.es := by
        intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
        by_cases hjd : j = dst
        · subst hjd; simp only [msUpd, List.getElem_set_self]
          have hent1 := sfSlot_entryOk_mono slot hle1 hent
          cases slot with
          | whnf | whnfCore | unfold =>
            rcases hent1 with ⟨kE', vE', hk', hv', hpost⟩
            have hkEq1 := liveExprIn_func hwfH1 hk' (liveExprIn_mono hle1 hkLive); subst hkEq1
            refine ⟨keyOf ent.key, vE', liveExprIn_mono hle1 hEntKeyLive, hv',
              fun Δ' e' A' hcompat' htr' heT' => hpost Δ' e' A' hcompat'
                (trExprS_of_eqv heqv htr') heT'⟩
          | infer | inferOnly =>
            rcases hent1 with ⟨kE', vE', hk', hv', hpost⟩
            have hkEq1 := liveExprIn_func hwfH1 hk' (liveExprIn_mono hle1 hkLive); subst hkEq1
            refine ⟨keyOf ent.key, vE', liveExprIn_mono hle1 hEntKeyLive, hv',
              fun Δ' hcompat' hfv' hpre' =>
                sfTcInferPost_of_eqv (lkExpr_eqv_symm _ _ heqv)
                  (hpost Δ' hcompat' (lkExprFVarsIn_of_eqv heqv hfv')
                    (tcInferPre_of_eqv heqv hpre'))⟩
        · simp only [msUpd, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
          exact sfSlot_entryOk_mono slot hle1
            (hmsAS (msA.es[j]'(by simp [msUpd] at hj; omega)) (List.getElem_mem _) hst)
      have hcsUpd : csUpd.Wf env lkenv lps fvSt H1 := by
        dsimp only [csUpd]; rw [← hcsSetId msUpd]
        exact sfTcCaches_wf_setMap slot msUpd (sfTcCaches_wf_mono hle1 hcsA) hWUpd hSUpd
      have hblUpd : csUpd.bufLive = csA.bufLive := by
        dsimp only [csUpd]; rw [← hcsSetId msUpd]
        exact sfTcCaches_bufLive_same_map (by rw [hmsEq]) (by rw [hmsEq])
      have hExtFrUpd : LkExtFramed csA.bufLive (msUpd.mem (slot.addr cfg.st) ⋆ TcTail) := by
        rw [← hblUpd]; intro q c hqc m' hm'
        have h1 := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hm'; fperm hm')
        exact sep_mem_of_left h1 (sfTcCaches_extFramed hcsUpd q c hqc)
      let S0 := SfTcRootSet lkenv H dyn csUpd E
      have hcl0 : HeapClosed H S0 := heapClosed_reach H _
      have hvInS0 : S0 v := by
        apply TwoZoneReach.root; right; right; left
        have hmemDst : { ent with val := v } ∈ msUpd.es := by
          have : dst < msUpd.es.length := by simp [msUpd, hdst]
          have hget : msUpd.es[dst]'this = { ent with val := v } := by
            simp [msUpd, List.getElem_set_self]
          exact hget ▸ List.getElem_mem this
        cases slot <;> dsimp only [SfTcCaches.roots, csUpd, sfSetMap]
        · exact Or.inl ⟨_, hmemDst, hstNe, Or.inr rfl⟩
        · exact Or.inr (Or.inl ⟨_, hmemDst, hstNe, Or.inr rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨_, hmemDst, hstNe, Or.inr rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hmemDst, hstNe, Or.inr rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hmemDst, hstNe, Or.inr rfl⟩))))
      have hrcV : ∀ ov, H v = some ov → ov.hdr.rc ≠ 0#32 :=
        fun ov hov => lkTwoZoneExt_rc_ne0 hmFocus v ov hov
      refine lkTwoZoneExt_dec_oom_keep_v hExtFrUpd htc1 hcs01 hvInS0 (liveExpr_ptr_props hvLive).2.2
        hrcV (fun hev => hEv0 msA dst hdst
          (fun e he hs => let ⟨e0, h1, h2, _, h4⟩ := hsubOld e he hs; ⟨e0, h1, h2, h4⟩) hstNe hev)
        (by unfold SfMapState.mem; fperm hm4) fun _ H2 m5 hle12 htc2 hcs02 hvOom2 hm5 => ?_
      have hle02 : LkHeapLeOn S0 H H2 := hle1.to_on.trans hle12
      have hS10 : ∀ p, SfTcRootSet lkenv H1 dyn csUpd E p → S0 p := by
        have hleB : LkHeapLe H1 H := by
          intro q ob _ hq; unfold H1 LkHeapMap.incAtN at hq
          cases hv0 : H v with
          | none => rw [hv0] at hq; exact ⟨ob, hq, rfl, rfl, rfl, rfl⟩
          | some ov =>
            rw [hv0] at hq; by_cases hqv : q = v
            · subst hqv; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
              subst hq
              obtain ⟨o1, h1, hpay, htag, hoth, hcsz⟩ := hle1 q ov trivial hv0
              unfold LkHeapMap.incAtN at h1; rw [hv0] at h1
              simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1; subst h1
              exact ⟨ov, hv0, hpay.symm, htag.symm, hoth.symm, hcsz.symm⟩
            · simp only [LkHeapMap.insert, hqv, ↓reduceIte] at hq
              exact ⟨ob, hq, rfl, rfl, rfl, rfl⟩
        intro p hp; induction hp with
        | root hr =>
          apply TwoZoneReach.root
          rcases hr with rfl | rfl | hr | hr | ⟨nm, hnm, hf⟩ | ⟨ci, nm, hci, hf⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl hr))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nm, liveNameIn_mono hleB hnm, hf⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ci, nm, liveCInfoIn_mono hleB hci, hf⟩))))
        | step _ hedge ih => exact .step ih (twoZoneEdge_mono hleB hedge)
      have hcs2 : csUpd.Wf env lkenv lps fvSt H2 :=
        sfTcCaches_wf_mono_on (hle12.anti hS10) (heapClosed_reach H1 _)
          (fun p hp => TwoZoneReach.root (Or.inr (Or.inr (Or.inl hp)))) hcsUpd
      have hvOldRoot : ent.val = v → cs.roots v := fun heq => by
        obtain ⟨e0, he0, hs0, _, hv0⟩ := hsubOld ent (List.getElem_mem hdst) hstNe
        have hvv : v = e0.val := heq.symm.trans hv0.symm
        cases slot <;> dsimp only [SfTcCaches.roots, ms, sfGetMap] at he0 ⊢
        · exact Or.inl ⟨e0, he0, hs0, Or.inr hvv⟩
        · exact Or.inr (Or.inl ⟨e0, he0, hs0, Or.inr hvv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨e0, he0, hs0, Or.inr hvv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e0, he0, hs0, Or.inr hvv⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0, he0, hs0, Or.inr hvv⟩))))
      exact hQ 0#32 H2 csUpd m5 hle02 htc2 hcs02 hcs2 (fun h => absurd h (by decide))
        (fun _ => hvOom2.imp id fun ⟨hEq, hov⟩ => ⟨hEq, hvOldRoot hov⟩)
        (unfocus hblUpd hm5)
  have hmUnp0 : (MultiHeapInv cfg.rt w0.regs w0.live ⋆ Eq mObjs ⋆ lkRtMetaMem cfg.rt w0.rm ⋆
      lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail) m := by
    have h0 := sep_iff.mpr ⟨mObjs, mNonObjs, huO0, hdO0, rfl, hmRest0⟩; fperm h0
  let RReh : Mem 64 → Prop :=
    Eq mObjs ⋆ lkRtMetaMem cfg.rt w0.rm ⋆ lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ TcTail
  have hmReh : (MultiHeapInv cfg.rt w0.regs w0.live ⋆
      lkExprMapHdrMem (slot.addr cfg.st) ms.entries ms.cap ms.len ⋆
      lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ RReh) m := by
    unfold SfMapState.mem at hmUnp0; dsimp only [RReh]; fperm hmUnp0
  have hOldDisj : ms.entries ≠ 0#64 →
      ms.entries ∉ w0.addrs ∧ (0 < w0.rm.delCap → ms.entries ≠ w0.rm.delStack) ∧
      (∀ q o lc, H q = some o → o.pay.mpzBuf? = some (ms.entries, lc) → False) ∧
      cs.bufLive ms.entries = some ms.allocCap := fun hne => by
    have hbl := bufLive_get_map slot hcs (by fperm hm) hne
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
    exact ⟨h1, h2, fun q o lc hq hm => h3 q o lc (Or.inl hq) hm, hbl⟩
  have doRehash : ∀ (newCap : BitVec 64),
      lkExprMapRehashSpec (cfg.rt, slot.addr cfg.st, newCap, ()) m
        (fun (ok, ()) m1 =>
          if ok = 0#64 then Q (2#32, ()) m1
          else lkExprMapInsertAfterLiveSpec lkDecExtCoreSpec cfg.rt cfg.pool
            (slot.addr cfg.st) kE v m1 Q)
        (fun _ _ _ _ => False) := by
    intro newCap
    refine ⟨w0.regs, w0.live, ms.entries, ms.cap, ms.len, ms.es, ms.allocCap, RReh,
      fun h => let x := hmsW.2.2.2 h
               ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1,
                w0.extra ms.entries ms.allocCap (hOldDisj h).2.2.2⟩,
      hmReh, fun ok m1 hok => ?_⟩
    rcases hok with ⟨rfl, _, hm1⟩ |
      ⟨rfl, hc1, _, hcapMax, hlenLt, regs1, ne, newEs, newAllocCap,
        _, hne0, _, hnone, hle1, hfit1, hesLen1, hcnt1, hst1, hmem1, hm1⟩
    · dsimp only; rw [ite_eq_left rfl]
      have hm1Objs := sep_mono (P' := lkHeapObjsMem H w0.addrs)
        (fun _ hx => by subst hx; exact hmObjs)
        (by dsimp only [RReh] at hm1; fperm hm1 : (Eq mObjs ⋆ _) m1)
      have hcore1 := lkZoneCore_pack w0
        (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)
        (by dsimp only [LkZoneCoreData.mem]; unfold SfMapState.mem; fperm hm1Objs)
      have hm1Ext : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs.bufLive ⋆
          (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m1 :=
        sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore1)⟩
      have hm1Cs := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hm1Ext; fperm hm1Ext)
      have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
      rw [hsetEq] at hm1Cs
      exact hQ 2#32 H cs m1 (LkHeapLeOn.refl _ H) htc hcs0 hcs (fun _ => ⟨rfl, fun _ h => h⟩)
        (fun h => absurd rfl h) (by fperm hm1Cs)
    · dsimp only; rw [ite_eq_right (by decide)]
      have hsub1 : ∀ e ∈ newEs, e.state ≠ 0#32 →
          ∃ e0 ∈ ms.es, e0.state ≠ 0#32 ∧ e0.key = e.key ∧ e0.val = e.val := by
        intro e he hst
        have hs1 : e.state = 1#32 := (hst1 e he).elim (fun h0 => absurd h0 hst) id
        obtain ⟨_, e0, he0, hs0, hk0, hv0, _⟩ := (hmem1 e.key e.val e.keyHash).mp
          ⟨e, he, hs1, rfl, rfl, rfl⟩
        exact ⟨e0, he0, by rw [hs0]; decide, hk0, hv0⟩
      let ms1 : SfMapState := ⟨ne, newCap, ms.len, newEs, newAllocCap⟩
      have hW1 : ms1.Wf :=
        ⟨Nat.le_of_lt hlenLt, ⟨fun h => absurd h hne0, fun h => absurd h hc1⟩,
         fun h => absurd h hne0, fun _ =>
          ⟨hesLen1, by dsimp only [ms1]; omega, by
            dsimp only [ms1]; rw [hcnt1]; split; · exact Nat.zero_le _
            · exact (hmsW.2.2.2 ‹_›).2.2.1,
           hle1, hfit1, by
            have hcapPos : 0 < newCap.toNat :=
              Nat.pos_of_ne_zero fun h0 => hc1 (BitVec.eq_of_toNat_eq h0)
            have hle1' : newCap.toNat * 24 ≤ newAllocCap := hle1
            dsimp only [ms1]; omega⟩⟩
      have hS1 : SfMapSemOk (slot.entryOk env lkenv lps fvSt H) ms1.es := fun e he hst => by
        obtain ⟨e0, he0, hs0, hk0, hv0⟩ := hsub1 e he hst
        rw [← hk0, ← hv0]; exact hmsS e0 he0 hs0
      have hcs1 := sfTcCaches_wf_setMap slot ms1 hcs hW1 hS1
      have hNeNotInCs : cs.bufLive ne = none := by
        cases h : cs.bufLive ne with
        | none => rfl
        | some c => rw [w0.extra ne c h] at hnone; cases hnone
      have hbl1Eq := bufLive_swap_map slot ms1 hcs (by fperm hm) hne0 hNeNotInCs
      have hm1Objs := sep_mono (P' := lkHeapObjsMem H w0.addrs)
        (fun _ hx => by subst hx; exact hmObjs)
        (by dsimp only [RReh] at hm1; fperm hm1 : (Eq mObjs ⋆ _) m1)
      let w1Raw := lkZoneCore_swap_ext w0 regs1 ms.entries ne ms.allocCap newAllocCap hnone hOldDisj
        (F' := ms1.mem (slot.addr cfg.st) ⋆ TcTail)
        (by unfold SfMapState.mem; dsimp only [ms1]; fperm hm1Objs)
      let w1 := lkZoneCore_cast_ext hbl1Eq.symm w1Raw
      obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := lkZoneCore_cast_ext_fields hbl1Eq.symm w1Raw
      have hm1Ready : (MultiHeapInv cfg.rt w1.regs w1.live ⋆ Eq mObjs ⋆ lkRtMetaMem cfg.rt w1.rm ⋆
          lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
          LkPersistMem LkPersistMap.empty ⋆ ms1.mem (slot.addr cfg.st) ⋆ TcTail) m1 := by
        rw [hR1, hL1, hRm1, hDs1, hDc1]
        dsimp only [w1Raw, lkZoneCore_swap_ext, ms1]
        unfold SfMapState.mem; dsimp only [RReh] at hm1; fperm hm1
      exact hAfter ms1 w1 m1 hA1 hcs1 hne0 hc1 hlenLt hsub1 hm1Ready
  refine ⟨ms.entries, ms.cap, ms.len,
    lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆
    MultiHeapInv cfg.rt w0.regs w0.live ⋆ RReh, by fperm hmReh, ?_⟩
  by_cases hc0 : ms.cap = 0#64
  · rw [ite_eq_left hc0]; exact doRehash 16#64
  · rw [ite_eq_right hc0]
    by_cases hgr : ms.cap.ult ((ms.len + 1#64) * 2#64) = true
    · rw [ite_eq_left hgr]; exact doRehash (ms.cap <<< 1#64)
    · rw [ite_eq_right hgr]
      have he0 : ms.entries ≠ 0#64 := fun h => hc0 (hmsW.2.1.mp h)
      have hcapLt : ms.cap.toNat < 2 ^ 59 := (hmsW.2.2.2 he0).2.1
      have hlenLt : ms.len.toNat < ms.cap.toNat := by
        have hle : ms.len.toNat ≤ ms.cap.toNat := hmsW.1
        have hf : ms.cap.ult ((ms.len + 1#64) * 2#64) = false := Bool.eq_false_iff.mpr hgr
        unfold BitVec.ult at hf; simp only [decide_eq_false_iff_not, Nat.not_lt] at hf
        have ha1 : (ms.len + 1#64).toNat = ms.len.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have h1 : ((ms.len + 1#64) * 2#64).toNat = (ms.len.toNat + 1) * 2 := by
          rw [BitVec.toNat_mul, ha1, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        omega
      have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
      have hbl0Eq : cs.bufLive = (sfSetMap cs slot ms).bufLive := by rw [hsetEq]
      let w0' := lkZoneCore_cast_ext hbl0Eq w0
      obtain ⟨hR0, hL0, hRm0, hA0, hDs0, hDc0⟩ := lkZoneCore_cast_ext_fields hbl0Eq w0
      have hmUnp0' : (MultiHeapInv cfg.rt w0'.regs w0'.live ⋆ Eq mObjs ⋆ lkRtMetaMem cfg.rt w0'.rm ⋆
          lkDelStackMem w0'.rm [] w0'.dsRest w0'.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
          LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail) m := by
        rw [hR0, hL0, hRm0, hDs0, hDc0]; exact hmUnp0
      exact hAfter ms w0' m hA0 (by rw [hsetEq]; exact hcs) he0 hc0 hlenLt
        (fun e he hs => ⟨e, he, hs, rfl, rfl⟩) hmUnp0'

theorem sfMapInsert_spec {cfg env lkenv Ψ fvSt H Δ lps k slot kE v m}
    {E : BitVec 64 → Prop} {P : (BitVec 64 → Prop) → Prop} {Q : Post [i32]}
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (hent : slot.entryOk env lkenv lps fvSt H kE v)
    (hEvict : SfMapEvictSafe cfg env lkenv Ψ fvSt H Δ lps k slot v E m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H E) H H' → (r = 2#32 → H' = H) →
      (r ≠ 2#32 → (∀ S, HeapClosed H S → P S → LkDecOomSafeOnExt cfg.M H S v) →
        ∀ S, HeapClosed H' S → P S → LkDecOomSafeOnExt cfg.M H' S v) →
      SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' → Q (r, ()) m') :
    lkExprMapInsertLiveSpec lkDecExtCoreSpec (cfg.rt, cfg.pool, slot.addr cfg.st, kE, v, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨R, dyn, cs, htc, hcs0, hcs, hfl, hcompat, hwf, hnd, hch, hlp, hmem⟩
  have hEv0 := hEvict R dyn cs htc hcs0 hcs hfl hcompat hwf hnd hch hlp hmem
  let Frest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
      dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    region (cfg.st + 24#64) 16 ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R
  refine sfMapInsert_core_spec (Frest := Frest) htc hcs0 hcs
    (by dsimp only [Frest]; fperm hmem) hNoSyn hent hEv0
    fun r H' cs' m' hle htc' hcs0' hcs' hOom hV hm' => ?_
  have hcl : HeapClosed H (SfTcRootSet lkenv H dyn cs' E) := heapClosed_reach H _
  have hleE : LkHeapLeOn (HeapReach H E) H H' :=
    hle.anti fun p hp => by
      induction hp with
      | root he => exact TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inl he))))
      | step _ hedge ih => exact .step ih hedge
  have h1 : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty cs'.bufLive ⋆
       lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
         dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       region (cfg.st + 24#64) 16 ⋆ cs'.mem cfg.st ⋆
       cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       SfHooksMem cfg env lkenv Ψ ⋆ R)) m' := by dsimp only [Frest] at hm'; fperm hm'
  have h2 := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hle hcl
    (fun p nm hnm hf =>
      TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nm, hnm, hf⟩))))))
    (fun p ci hci ⟨nm, hf⟩ =>
      TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ci, nm, hci, hf⟩)))))) hx) h1
  refine hQ r H' m' hleE (fun hr2 => (hOom hr2).1) (fun hrNe hOomV S hclS hPS => ?_)
    ⟨R, dyn, cs', htc', hcs0', hcs', hfl, hcompat, hwf, hnd,
     liveVLCtxChainWf_mono_on hle hcl (TwoZoneReach.root (Or.inl rfl)) hch,
     liveLpsIn_mono_on hle hcl (TwoZoneReach.root (Or.inr (Or.inl rfl))) hlp, by fperm h2⟩
  rcases hV hrNe with hnf | ⟨rfl, _⟩
  · exact Or.inl hnf
  · exact hOomV S hclS hPS

/-- Extern 14 (`mapInsert_ok`, ZERO MOCKS, `[P0-3]`, `[P0-4]`, `[P1-2]`): compiled live
`lk_expr_map_insert` on all `5` cache slots over `LkTwoZoneExtInv`. -/
theorem sf_mapInsert_ok {Γ cfg env lkenv Ψ fvSt H Δ lps k slot kE v m}
    {E : BitVec 64 → Prop} {Q : Post [i32]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (hent : slot.entryOk env lkenv lps fvSt H kE v)
    (hEvict : SfMapEvictSafe cfg env lkenv Ψ fvSt H Δ lps k slot v E m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H E) H H' →
      SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' → Q (r, ()) m') :
    Γ "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, slot.addr cfg.st, kE, v, ()) m Q (fun _ _ _ _ => False) :=
  hEnv.hMapIns _ _ _ _
    (sfMapInsert_spec (P := fun _ => True) hm hNoSyn hent hEvict
      fun r H' m' hle _ _ hm' => hQ r H' m' hle hm')

theorem sfMapFind_spec {cfg env lkenv Ψ fvSt H Δ lps k} {slot : SfCacheSlot} {e eE m}
    {Q : Post [i64]}
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m) (he : LiveExprIn H e eE)
    (hQ : ∀ hit m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        ∃ kP kE, LiveExprIn H kP kE ∧ kE.eqv eE = true ∧ slot.entryOk env lkenv lps fvSt H kP hit) →
      Q (hit, ()) m') :
    lkExprMapFindLiveSpec (cfg.rt, cfg.pool, slot.addr cfg.st, e, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨R, dyn, cs, htc, hcs0, hcs, hfl, hcompat, hwf, hnd, hch, hlp, hmem⟩
  obtain ⟨hmsW, hmsS⟩ := sfTcCaches_getMap_wf slot hcs; let ms := sfGetMap cs slot
  let TcTail : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
      dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    region (cfg.st + 24#64) 16 ⋆ sfRestMapMem cs slot cfg.st ⋆
    cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R
  have hmFocus : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs.bufLive ⋆
      (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_map_focus slot (by fperm hmem : (cs.mem cfg.st ⋆ _) m)
    dsimp only [TcTail, ms]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H [] LkHeapMap.empty 0 cs.bufLive 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfMapState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv cfg.rt w0.regs w0.live ⋆
     (lkRtMetaMem cfg.rt w0.rm ⋆ lkHeapObjsMem H w0.addrs ⋆
      lkExprMapHdrMem (slot.addr cfg.st) ms.entries ms.cap ms.len ⋆
      lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ Ftail)) m)
  have hLift : (MultiHeapInv cfg.rt w0.regs w0.live ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩
  have hwf0 := lkZoneCore_to_mapHeapWf w0 htc hcs0 hNoSyn hLift
  let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ ke, LiveExprIn H p ke then Classical.choose h else .bvar 0
  refine ⟨cfg.M, H, keyOf, eE, w0.regs, w0.live, w0.rm, w0.addrs, ms.entries, ms.cap, ms.len,
    ms.es, ms.allocCap, Ftail, mR, hwf0, hLift, hmR, he,
    fun _ hne => ⟨(hmsW.2.2.2 hne).1, (hmsW.2.2.2 hne).2.1, fun ent hmE hsE _ => by
      have hex := (sfSlot_entryOk_exprs slot (hmsS ent hmE hsE)).1
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex⟩,
    fun ret regs' m' _ hm' hret => ?_⟩
  have hmInv' : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' := by
    have h1 : (MultiHeapInv cfg.rt regs' w0.live ⋆
        (lkRtMetaMem cfg.rt w0.rm ⋆ lkHeapObjsMem H w0.addrs ⋆
         lkExprMapHdrMem (slot.addr cfg.st) ms.entries ms.cap ms.len ⋆
         lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ Ftail)) m' :=
      sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
    let w' : LkZoneCoreData cfg.rt H [] LkHeapMap.empty 0 cs.bufLive 0 := { w0 with regs := regs' }
    have hcore' := lkZoneCore_pack w'
      (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfMapState.mem; fperm h1)
    have hmExt' : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs.bufLive ⋆
        (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m' :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
    have h3 := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hmExt'; fperm hmExt')
    have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
    rw [hsetEq] at h3
    exact ⟨R, dyn, cs, htc, hcs0, hcs, hfl, hcompat, hwf, hnd, hch, hlp, by fperm h3⟩
  refine hQ ret m' hmInv' fun hne2 hne0 => ?_
  rcases hret with rfl | rfl | ⟨ent, hmE, hsE, _, heqv, rfl⟩
  · exact absurd rfl hne0
  · exact absurd rfl hne2
  · have hex := (sfSlot_entryOk_exprs slot (hmsS ent hmE hsE)).1
    have hliveK : LiveExprIn H ent.key (keyOf ent.key) := by
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    exact ⟨ent.key, keyOf ent.key, hliveK, heqv, hmsS ent hmE hsE⟩

private theorem sfMapFind_whnf_spec {cfg env lkenv Ψ fvSt H Δ lps k} {slot : SfCacheSlot}
    {e eE e' A m} {Q : Post [i64]}
    (hSlot : slot = .whnf ∨ slot = .whnfCore ∨ slot = .unfold)
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (he : LiveExprIn H e eE) (htr : TrExprS env lkenv lps Δ eE e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ hit m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H) Δ hit r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (hit, ()) m') :
    lkExprMapFindLiveSpec (cfg.rt, cfg.pool, slot.addr cfg.st, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hwfH := hm.to_heapWf
  have hcompat : SfCtxCompat env lkenv lps fvSt Δ := by
    rcases hm with ⟨_, _, _, _, _, _, _, hc, _⟩; exact hc
  refine sfMapFind_spec hm hNoSyn he fun hit m' hm' hhit => hQ hit m' hm' fun hne2 hne0 => ?_
  obtain ⟨kP, kE, hkLive, heqv, hok⟩ := hhit hne2 hne0
  have hwhnf : SfWhnfEntryOk env lkenv lps fvSt H kP hit := by
    rcases hSlot with rfl | rfl | rfl <;> exact hok
  rcases hwhnf with ⟨kE', vE, hk', hv', hpost⟩
  have hkEq := liveExprIn_func hwfH hkLive hk'; subst hkEq
  obtain ⟨r', hrTr, hdeq⟩ :=
    hpost Δ e' A hcompat (trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) htr) heT
  exact ⟨r', ⟨vE, hv', hrTr⟩, hdeq⟩

/-- Extern 15 (`mapFind_whnf_sound`, ZERO MOCKS, `[P0-3]`): compiled live `lk_expr_map_find` on
`st+88`/`st+112`. -/
theorem sf_mapFind_whnf_sound {Γ cfg env lkenv Ψ fvSt H Δ lps k st mp e eE e' A m} {Q : Post [i64]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (hst : ∃ R1, (cell64 cfg.tc st ⋆ R1) m) (hmp : mp = st + 88#64 ∨ mp = st + 112#64)
    (he : LiveExprIn H e eE) (htr : TrExprS env lkenv lps Δ eE e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ hit m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H) Δ hit r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (hit, ()) m') :
    Γ "lk_expr_map_find" [i64, i64, i64, i64] [i64] (cfg.rt, cfg.pool, mp, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hstEq : st = cfg.st := by
    obtain ⟨R1, h1⟩ := hst
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold lkTypeCheckerMem at hmem
    exact Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 (by fperm hmem)))
  subst hstEq
  rcases hmp with rfl | rfl
  · exact hEnv.hMapFind _ _ _ _
      (sfMapFind_whnf_spec (slot := .whnf) (Or.inl rfl) hm hNoSyn he htr heT hQ)
  · exact hEnv.hMapFind _ _ _ _
      (sfMapFind_whnf_spec (slot := .whnfCore) (Or.inr (Or.inl rfl)) hm hNoSyn he htr heT hQ)

/-- Extern 16 (`mapFind_infer_sound`, ZERO MOCKS, `[P0-3]`, `[P1-2]`): compiled live
`lk_expr_map_find` on `st+40`/`st+64`, returning alpha-equiv-invariant `SfTcInferPost` with ZERO
binder-name side condition! -/
theorem sf_mapFind_infer_sound {Γ cfg env lkenv Ψ fvSt H Δ lps k st} {io : Bool} {e eE m}
    {Q : Post [i64]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (hst : ∃ R1, (cell64 cfg.tc st ⋆ R1) m)
    (he : LiveExprIn H e eE) (hfv : LkExprFVarsIn Δ eE)
    (hpre : TcInferPre env lkenv lps Δ io eE)
    (hQ : ∀ hit m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 → SfTcInferPost env lkenv lps (LiveExprIn H) Δ eE hit) →
      Q (hit, ()) m') :
    Γ "lk_expr_map_find" [i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, if io = true then st + 64#64 else st + 40#64, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hstEq : st = cfg.st := by
    obtain ⟨R1, h1⟩ := hst
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold lkTypeCheckerMem at hmem
    exact Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 (by fperm hmem)))
  subst hstEq
  have hwfH := hm.to_heapWf
  have hcompat : SfCtxCompat env lkenv lps fvSt Δ := by
    rcases hm with ⟨_, _, _, _, _, _, _, hc, _⟩; exact hc
  let slot : SfCacheSlot := if io then .inferOnly else .infer
  have haddr : (if io = true then cfg.st + 64#64 else cfg.st + 40#64) = slot.addr cfg.st := by
    cases io <;> rfl
  rw [haddr]; apply hEnv.hMapFind
  refine sfMapFind_spec (slot := slot) hm hNoSyn he fun hit m' hm' hhit =>
    hQ hit m' hm' fun hne2 hne0 => ?_
  obtain ⟨kP, kE, hkLive, heqv, hok⟩ := hhit hne2 hne0
  have hinf : SfInferEntryOk env lkenv lps fvSt H io kP hit := by cases io <;> exact hok
  rcases hinf with ⟨kE', _, hk', _, hpost⟩
  have hkEq := liveExprIn_func hwfH hkLive hk'; subst hkEq
  have hsym := lkExpr_eqv_symm _ _ heqv
  exact sfTcInferPost_of_eqv heqv
    (hpost Δ hcompat (lkExprFVarsIn_of_eqv hsym hfv) (tcInferPre_of_eqv hsym hpre))

/-- Extern 17 (`psetInsert_ok`, ZERO MOCKS): compiled live `lk_expr_pset_insert` on
`st+160`/`st+184` over `LkTwoZoneExtInv`. -/
theorem sf_psetInsert_ok {Γ cfg env lkenv Ψ fvSt H Δ lps k} {slot : SfPsetSlot} {a b m}
    {Q : Post [i32]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (hent : slot.entryOk env lkenv lps fvSt H a b)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k m' → Q (r, ()) m') :
    Γ "lk_expr_pset_insert" [i64, i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, slot.addr cfg.st, a, b, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨R, dyn, cs, htc, hcs0, hcs, hfl, hcompat, hwf, hnd, hch, hlp, hmem⟩
  obtain ⟨hpsW, hpsS⟩ := sfTcCaches_getPset_wf slot hcs; let ps := sfGetPset cs slot
  have hab : (∃ ea, LiveExprIn H a ea) ∧ (∃ eb, LiveExprIn H b eb) := by
    cases slot with
    | defEq => rcases hent with ⟨ea, eb, ha, hb, _⟩; exact ⟨⟨ea, ha⟩, ⟨eb, hb⟩⟩
    | fail => exact hent
  obtain ⟨⟨ea, haLive⟩, ⟨eb, hbLive⟩⟩ := hab
  let TcTail : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
      dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    region (cfg.st + 24#64) 16 ⋆ sfRestPsetMem cs slot cfg.st ⋆
    cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R
  have hmFocus : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs.bufLive ⋆
      (ps.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_pset_focus slot (by fperm hmem : (cs.mem cfg.st ⋆ _) m)
    dsimp only [TcTail, ps]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H [] LkHeapMap.empty 0 cs.bufLive 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ps.mem (slot.addr cfg.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu0, hd0, hmMH, hmR0⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; dsimp only [Ftail]; fperm hmW0 :
    (MultiHeapInv cfg.rt w0.regs w0.live ⋆
     (ps.mem (slot.addr cfg.st) ⋆ (lkRtMetaMem cfg.rt w0.rm ⋆ lkHeapObjsMem H w0.addrs ⋆ Ftail))) m)
  obtain ⟨mPs, mObj, hu1, hd1, hmPs, hmObj⟩ := sep_iff.mp hmR0
  have hmR : (lkExprPsetHdrMem (slot.addr cfg.st) ps.entries ps.cap ps.len ⋆
      lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ Eq mObj) mR := by
    unfold SfPsetState.mem at hmPs
    have h := sep_iff.mpr ⟨mPs, mObj, hu1, hd1, hmPs, rfl⟩; fperm h
  have hLift : (MultiHeapInv cfg.rt w0.regs w0.live ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mMH, mR, hu0, hd0, hmMH, rfl⟩
  have hwf0 := lkZoneCore_to_mapHeapWf w0 htc hcs0 hNoSyn hLift
  have hOldDisj : ps.entries ≠ 0#64 →
      ps.entries ∉ w0.addrs ∧ (0 < w0.rm.delCap → ps.entries ≠ w0.rm.delStack) ∧
      (∀ q o lc, H q = some o → o.pay.mpzBuf? = some (ps.entries, lc) → False) ∧
      cs.bufLive ps.entries = some ps.allocCap := fun hne => by
    have hbl := bufLive_get_pset slot hcs (by fperm hmem) hne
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
    exact ⟨h1, h2, fun q o lc hq hm => h3 q o lc (Or.inl hq) hm, hbl⟩
  let exprOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ e, LiveExprIn H p e then Classical.choose h else .bvar 0
  have hExprOf : ∀ p, (∃ e, LiveExprIn H p e) → LiveExprIn H p (exprOf p) := fun p hex => by
    dsimp only [exprOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  have repack : ∀ {H' : LkHeapMap} {psB : SfPsetState} {mB : Mem 64},
      H ⊆_heap H' → LkHeapTcWf cfg.M H' → (∀ p o, H' p = some o → LkObjCsSzWf o) →
      (sfSetPset cs slot psB).Wf env lkenv lps fvSt H' →
      (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty (sfSetPset cs slot psB).bufLive ⋆
       (psB.mem (slot.addr cfg.st) ⋆ TcTail)) mB →
      SfTcCicInvAt cfg env lkenv Ψ fvSt H' Δ lps k mB := by
    intro H' psB mB hle htc' hcs0' hcsB hmB
    have hmCs := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hmB; fperm hmB)
    have h1 : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
        (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty (sfSetPset cs slot psB).bufLive ⋆
         lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
           dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
         cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
         cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
         (sfSetPset cs slot psB).mem cfg.st ⋆
         cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
         SfHooksMem cfg env lkenv Ψ ⋆ R)) mB := by fperm hmCs
    have h2 := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hle (heapClosed_true H)
      (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hx) h1
    exact ⟨R, dyn, sfSetPset cs slot psB, htc', hcs0', hcsB, hfl, hcompat, hwf, hnd,
      liveVLCtxChainWf_mono_on hle (heapClosed_true H) trivial hch,
      liveLpsIn_mono hle hlp, by fperm h2⟩
  apply hEnv.hPsetIns
  refine ⟨cfg.M, H, exprOf, ea, eb, w0.regs, w0.live, w0.rm, w0.addrs, ps.entries, ps.cap, ps.len,
    ps.es, ps.allocCap, Ftail, mObj, mR, hwf0, hpsW.2.1,
    fun h => let x := hpsW.2.2.2 h; let d := hOldDisj h
             ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w0.extra _ _ d.2.2.2,
              fun _ => ⟨by cases hH : H ps.entries with
                          | none => rfl | some o => exact absurd ((w0.domH _).mp ⟨o, hH⟩) d.1,
                        fun q o hq lc hmp => d.2.2.1 q o lc hq hmp⟩⟩,
    hLift, hmR, hmObj, haLive, hbLive,
    fun _ _ e hmE hsE _ _ => by
      have habE : (∃ ea', LiveExprIn H e.a ea') ∧ (∃ eb', LiveExprIn H e.b eb') := by
        cases slot with
        | defEq => rcases hpsS e hmE hsE with ⟨x, y, hx, hy, _⟩; exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        | fail => exact hpsS e hmE hsE
      exact ⟨hExprOf _ habE.1, hExprOf _ habE.2⟩,
    fun r regs' m' _ _ hm' => ?_,
    fun regs1 live1 entries1 cap1 es1 allocCap1 m1 hSt => ?_⟩
  · have h1 := sep_mono (fun _ hx => by subst hx; exact hmObj) (by fperm hm' : (Eq mObj ⋆ _) m')
    let w' : LkZoneCoreData cfg.rt H [] LkHeapMap.empty 0 cs.bufLive 0 := { w0 with regs := regs' }
    have hcore' := lkZoneCore_pack w'
      (F := LkPersistMem LkPersistMap.empty ⋆ ps.mem (slot.addr cfg.st) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfPsetState.mem; fperm h1)
    have hmExt' : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs.bufLive ⋆
        (ps.mem (slot.addr cfg.st) ⋆ TcTail)) m' :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
    have hsetEq : sfSetPset cs slot ps = cs := by cases slot <;> rfl
    exact hQ r H m' (LkHeapLe.refl H)
      (repack (LkHeapLe.refl H) htc hcs0 (by rw [hsetEq]; exact hcs) (by rw [hsetEq]; exact hmExt'))
  · rcases hSt with
      ⟨_, he1, hc1, hes1, hcapLt1, hle1, hfit1, hlive1, hcnt1, hmem1, hnoReh, hReh, hm1⟩
    let ps1 : SfPsetState := ⟨entries1, cap1, ps.len, es1, allocCap1⟩
    have hcap1Pos : 0 < cap1.toNat := Nat.pos_of_ne_zero fun h0 => hc1 (BitVec.eq_of_toNat_eq h0)
    have hsubAndW : ps.len.toNat < cap1.toNat ∧
        (∀ e ∈ es1, e.state ≠ 0#64 → ∃ e0 ∈ ps.es, e0.state ≠ 0#64 ∧ e0.a = e.a ∧ e0.b = e.b) ∧
        ∃ (w1 : LkZoneCoreData cfg.rt H [] LkHeapMap.empty 0 (sfSetPset cs slot ps1).bufLive 0),
          w1.regs = regs1 ∧ w1.live = live1 ∧
          (MultiHeapInv cfg.rt regs1 live1 ⋆ lkRtMetaMem cfg.rt w1.rm ⋆
           lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆ lkHeapObjsMem H w1.addrs ⋆
           lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
           ps1.mem (slot.addr cfg.st) ⋆ TcTail) m1 := by
      have hm1Full := sep_mono (fun _ hx => by subst hx; exact hmObj)
        (by fperm hm1 : (Eq mObj ⋆ _) m1)
      by_cases hrg : ps.cap = 0#64 ∨ ps.cap.ult ((ps.len + 1#64) * 2#64) = true
      · obtain ⟨hnone1, hlenLt1, hst1, hliveEq⟩ := hReh hrg
        have hsub1 : ∀ e ∈ es1, e.state ≠ 0#64 →
            ∃ e0 ∈ ps.es, e0.state ≠ 0#64 ∧ e0.a = e.a ∧ e0.b = e.b := by
          intro e he hst
          have hs1 : e.state = 1#64 := (hst1 e he).elim (fun h0 => absurd h0 hst) id
          obtain ⟨_, e0, he0, hs0, ha0, hb0, _, _⟩ := (hmem1 e.a e.b e.ha e.hb).mp
            ⟨e, he, hs1, rfl, rfl, rfl, rfl⟩
          exact ⟨e0, he0, by rw [hs0]; decide, ha0, hb0⟩
        have hNotInCs : cs.bufLive entries1 = none := by
          cases h : cs.bufLive entries1 with
          | none => rfl | some c => rw [w0.extra entries1 c h] at hnone1; cases hnone1
        have hbl1Eq := bufLive_swap_pset slot ps1 hcs (by fperm hmem) he1 hNotInCs
        subst hliveEq
        let w1Raw := lkZoneCore_swap_ext w0 regs1 ps.entries entries1 ps.allocCap allocCap1 hnone1
          hOldDisj (F' := ps1.mem (slot.addr cfg.st) ⋆ TcTail)
          (by unfold SfPsetState.mem; dsimp only [ps1, Ftail] at hm1Full ⊢; fperm hm1Full)
        let w1 := lkZoneCore_cast_ext hbl1Eq.symm w1Raw
        obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := lkZoneCore_cast_ext_fields hbl1Eq.symm w1Raw
        refine ⟨hlenLt1, hsub1, w1, hR1, hL1, ?_⟩
        rw [hRm1, hA1, hDs1, hDc1]
        dsimp only [w1Raw, lkZoneCore_swap_ext, Ftail] at hm1Full ⊢
        unfold SfPsetState.mem; dsimp only [ps1]; fperm hm1Full
      · have hc0 : ps.cap ≠ 0#64 := fun h => hrg (Or.inl h)
        have hgf : ps.cap.ult ((ps.len + 1#64) * 2#64) = false :=
          Bool.eq_false_iff.mpr fun h => hrg (Or.inr h)
        obtain ⟨hlEq, heEq, hcEq, hesEq⟩ := hnoReh hc0 hgf
        subst hlEq; subst heEq; subst hcEq; subst hesEq
        have hlenLt1 : ps.len.toNat < ps.cap.toNat := by
          have hle : ps.len.toNat ≤ ps.cap.toNat := hpsW.1
          have hlt : ps.cap.toNat < 2 ^ 58 := (hpsW.2.2.2 he1).2.1
          unfold BitVec.ult at hgf; simp only [decide_eq_false_iff_not, Nat.not_lt] at hgf
          have ha1 : (ps.len + 1#64).toNat = ps.len.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have h1' : ((ps.len + 1#64) * 2#64).toNat = (ps.len.toNat + 1) * 2 := by
            rw [BitVec.toNat_mul, ha1, show (2#64 : BitVec 64).toNat = 2 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          omega
        have hAllocEq : allocCap1 = ps.allocCap :=
          Option.some.inj (hlive1.symm.trans (w0.extra _ _ (hOldDisj he1).2.2.2))
        have hblEq : (sfSetPset cs slot ps1).bufLive = cs.bufLive :=
          sfTcCaches_bufLive_same_pset rfl hAllocEq
        let w1Raw : LkZoneCoreData cfg.rt H [] LkHeapMap.empty 0 cs.bufLive 0 :=
          { w0 with regs := regs1 }
        let w1 := lkZoneCore_cast_ext hblEq.symm w1Raw
        obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := lkZoneCore_cast_ext_fields hblEq.symm w1Raw
        refine ⟨hlenLt1, (fun e he hs => ⟨e, he, hs, rfl, rfl⟩), w1, hR1, hL1, ?_⟩
        rw [hRm1, hA1, hDs1, hDc1]
        dsimp only [w1Raw, Ftail] at hm1Full ⊢
        unfold SfPsetState.mem; dsimp only [ps1]; fperm hm1Full
    obtain ⟨hlenLt1, hsub1, w1, hw1Regs, hw1Live, hm1W⟩ := hsubAndW
    have hPackW1 : ∀ {H' : LkHeapMap} {psB : SfPsetState} {mB : Mem 64},
        H ⊆_heap H' → (∀ p, (∃ o, H' p = some o) ↔ (∃ o, H p = some o)) →
        (∀ p o, H' p = some o → ∃ o0, H p = some o0 ∧ o.cap = o0.cap ∧ o.pay = o0.pay ∧
          o.hdr.tag = o0.hdr.tag ∧ o.hdr.other = o0.hdr.other ∧ o.hdr.csSz = o0.hdr.csSz ∧
          o.hdr.rc ≠ 0#32) →
        (sfSetPset cs slot psB).bufLive = (sfSetPset cs slot ps1).bufLive →
        (MultiHeapInv cfg.rt regs1 live1 ⋆ lkRtMetaMem cfg.rt w1.rm ⋆
         lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆ lkHeapObjsMem H' w1.addrs ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
         psB.mem (slot.addr cfg.st) ⋆ TcTail) mB →
        (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty (sfSetPset cs slot psB).bufLive ⋆
         (psB.mem (slot.addr cfg.st) ⋆ TcTail)) mB := by
      intro H' psB mB _ hdomEq hSame hblEq hmB
      let w' : LkZoneCoreData cfg.rt H' [] LkHeapMap.empty 0 (sfSetPset cs slot ps1).bufLive 0 :=
        { w1 with
          disjHQ := fun _ => Or.inr rfl,
          domH := fun q => (hdomEq q).trans (w1.domH q),
          objWf := fun q o hqo => by
            rcases hqo with h1 | h2
            · obtain ⟨o0, h0, hcap, hpay, htag, hoth, hcsz, hrc0⟩ := hSame q o h1
              have hw := w1.objWf q o0 (Or.inl h0)
              have hwfP' : o.pay.Wf o.hdr o.cap := by
                have hwf0 := hw.2.2.2.2.2.1
                rw [hpay, hcap]; cases hp0 : o0.pay <;>
                  (rw [hp0] at hwf0; dsimp only [LkObjPayload.Wf] at hwf0 ⊢
                   try rw [htag]
                   try rw [hoth]
                   exact hwf0)
              exact ⟨hw.1, hw.2.1, hw.2.2.1, hrc0, hcap ▸ hw.2.2.2.2.1, hwfP',
                fun d l hdl => hw.2.2.2.2.2.2 d l (hpay ▸ hdl)⟩
            · unfold LkHeapMap.empty at h2; cases h2
          liveDom := fun q => by
            rw [w1.liveDom q]
            constructor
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
      have hcore := lkZoneCore_pack w'
        (F := LkPersistMem LkPersistMap.empty ⋆ psB.mem (slot.addr cfg.st) ⋆ TcTail)
        (by dsimp only [LkZoneCoreData.mem, w']; rw [hw1Regs, hw1Live]; fperm hmB)
      rw [hblEq]; exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩
    have hm1Ext : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (sfSetPset cs slot ps1).bufLive ⋆
        (ps1.mem (slot.addr cfg.st) ⋆ TcTail)) m1 :=
      hPackW1 (LkHeapLe.refl H) (fun _ => Iff.rfl)
        (fun p o hp => ⟨o, hp, rfl, rfl, rfl, rfl, rfl, (w1.objWf p o (Or.inl hp)).2.2.2.1⟩)
        rfl hm1W
    have hW1 : ps1.Wf :=
      ⟨Nat.le_of_lt hlenLt1, ⟨fun h => absurd h he1, fun h => absurd h hc1⟩,
       fun h => absurd h he1, fun _ =>
        ⟨hes1, hcapLt1, by dsimp only [ps1]; rw [hcnt1]; split; · exact Nat.zero_le _
                           · exact (hpsW.2.2.2 ‹_›).2.2.1,
         hle1, hfit1, by
          have hcapPos : 0 < cap1.toNat :=
            Nat.pos_of_ne_zero fun h0 => hc1 (BitVec.eq_of_toNat_eq h0)
          dsimp only [ps1]; omega⟩⟩
    have hS1 : SfPsetSemOk (slot.entryOk env lkenv lps fvSt H) ps1.es := fun e he hst => by
      obtain ⟨e0, he0, hs0, ha0, hb0⟩ := hsub1 e he hst
      rw [← ha0, ← hb0]; exact hpsS e0 he0 hs0
    have hcs1 := sfTcCaches_wf_setPset slot ps1 hcs hW1 hS1
    refine ⟨hQ 2#32 H m1 (LkHeapLe.refl H) (repack (LkHeapLe.refl H) htc hcs0 hcs1 hm1Ext), ?_⟩
    dsimp only [lkExprPsetCanonPair]
    let pC := if (lkDataHash ea.data).ule (lkDataHash eb.data) = true then
                (a, b, lkDataHash ea.data, lkDataHash eb.data)
              else (b, a, lkDataHash eb.data, lkDataHash ea.data)
    have hCanonOk : slot.entryOk env lkenv lps fvSt H pC.1 pC.2.1 := by
      dsimp only [pC]; split; · exact hent
      · exact sfPsetSlot_entryOk_symm slot hent
    have hCanonPtrs : LiveObjPtrOrNull H pC.1 ∧ LiveObjPtrOrNull H pC.2.1 := by
      dsimp only [pC]; split
      · exact ⟨Or.inr (Or.inr (liveExpr_ptr_props haLive).2.2),
               Or.inr (Or.inr (liveExpr_ptr_props hbLive).2.2)⟩
      · exact ⟨Or.inr (Or.inr (liveExpr_ptr_props hbLive).2.2),
               Or.inr (Or.inr (liveExpr_ptr_props haLive).2.2)⟩
    have hIncObjs : ∀ (H' : LkHeapMap) (p : BitVec 64) (F' : Mem 64 → Prop) (m' : Mem 64)
        (Q' : Post []),
        (∀ q, (∃ o, H' q = some o) ↔ q ∈ w1.addrs) →
        (∀ q o, H' q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.rc ≠ 0#32) →
        LiveObjPtrOrNull H' p → (lkHeapObjsMem H' w1.addrs ⋆ F') m' →
        (∀ m'', (lkHeapObjsMem (H'.incAtN p 1) w1.addrs ⋆ F') m'' → Q' () m'') →
        lkIncSpec (p, ()) m' Q' (fun _ _ _ _ => False) := by
      intro H' p F' m' Q' hdom' hwf' hp hm' hQ'
      dsimp only [lkIncSpec]
      by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
      · rw [ite_eq_left hskip]
        have hEq : H'.incAtN p 1 = H' := by
          unfold LkHeapMap.incAtN; cases h : H' p with
          | none => rfl
          | some o =>
            rcases hskip with rfl | hsc
            · exact absurd rfl (hwf' 0#64 o h).1
            · rw [(hwf' p o h).2.1] at hsc; cases hsc
        rw [hEq] at hQ'; exact hQ' m' hm'
      · rw [ite_eq_right hskip]
        rcases hp with h0 | hsc | ⟨op, hop⟩
        · exact absurd (Or.inl h0) hskip
        · exact absurd (Or.inr hsc) hskip
        · have hmemA : p ∈ w1.addrs := (hdom' p).mp ⟨op, hop⟩
          have hExt : ∀ (xs : List (BitVec 64)) (F0 : Mem 64 → Prop) (m0 : Mem 64),
              xs.Nodup → p ∈ xs → (lkHeapObjsMem H' xs ⋆ F0) m0 →
              ∃ R0, (LeanObjHdr.bytesRep.atPtr p op.hdr ⋆ R0) m0 ∧
                ∀ m1, (LeanObjHdr.bytesRep.atPtr p (lkIncRcN op.hdr 1) ⋆ R0) m1 →
                  (lkHeapObjsMem (H'.incAtN p 1) xs ⋆ F0) m1 := by
            intro xs; induction xs with
            | nil => intro _ _ _ h; cases h
            | cons x tl ih =>
              intro F0 m0 hnd' hmem hm0; rcases List.nodup_cons.mp hnd' with ⟨hxtl, hndtl⟩
              unfold lkHeapObjsMem at hm0 ⊢
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · rw [hop] at hm0; unfold LkHeapObj.atPtr at hm0
                refine ⟨op.pay.atPtr p op.cap ⋆ lkHeapObjsMem H' tl ⋆ F0, by fperm hm0,
                  fun m1 hm1 => ?_⟩
                have hcongr := lkHeapObjsMem_congr (H1 := H') (H2 := H'.incAtN p 1) tl
                  fun q hq => by
                    have hqp : q ≠ p := fun h => hxtl (h ▸ hq)
                    unfold LkHeapMap.incAtN; rw [hop]; simp [LkHeapMap.insert, hqp]
                have hself : H'.incAtN p 1 p = some { op with hdr := lkIncRcN op.hdr 1 } := by
                  unfold LkHeapMap.incAtN; rw [hop]; simp [LkHeapMap.insert]
                rw [hself, ← hcongr]; unfold LkHeapObj.atPtr; fperm hm1
              · have hxp : x ≠ p := fun h => hxtl (h ▸ hmem')
                cases hx : H' x with
                | none => rw [hx] at hm0; obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hm0
                          obtain ⟨_, _, _, _, hf, _⟩ := sep_iff.mp h1; exact False.elim hf
                | some ox =>
                  rw [hx] at hm0
                  obtain ⟨R0, hR0, hBack⟩ := ih (ox.atPtr x ⋆ F0) m0 hndtl hmem' (by fperm hm0 :
                    (lkHeapObjsMem H' tl ⋆ (ox.atPtr x ⋆ F0)) m0)
                  refine ⟨R0, hR0, fun m1 hm1 => ?_⟩
                  have h1 := hBack m1 hm1
                  have hxh : H'.incAtN p 1 x = some ox := by
                    unfold LkHeapMap.incAtN; rw [hop]; simp [LkHeapMap.insert, hxp, hx]
                  rw [hxh]; dsimp only; fperm h1
          obtain ⟨R0, hR0, hBack⟩ := hExt w1.addrs F' m' w1.nd hmemA hm'
          exact ⟨op.hdr, R0, hR0, fun m'' hm'' => hQ' m'' (hBack m'' hm'')⟩
    have hSameInc : ∀ (H' : LkHeapMap) (p : BitVec 64),
        (∀ q o, H' q = some o → o.hdr.rc ≠ 0#32) →
        (∀ q, (∃ o, H'.incAtN p 1 q = some o) ↔ (∃ o, H' q = some o)) ∧
        (∀ q o, H'.incAtN p 1 q = some o → ∃ o0, H' q = some o0 ∧ o.cap = o0.cap ∧
          o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag ∧ o.hdr.other = o0.hdr.other ∧
          o.hdr.csSz = o0.hdr.csSz ∧ o.hdr.rc ≠ 0#32) := by
      intro H' p hrc'
      have hInc := heapIncAt_of_incAtN (H := H') (v := p) fun o ho => hrc' p o ho
      constructor
      · intro q; by_cases hqp : q = p
        · subst hqp; cases hp : H' q with
          | none => have h2 := hInc.2; rw [hp] at h2; simp [h2]
          | some op =>
            have h2 := hInc.2; rw [hp] at h2; obtain ⟨oh, hoh, _⟩ := h2; simp [hoh]
        · rw [hInc.1 q hqp]
      · intro q o hq; by_cases hqp : q = p
        · subst hqp; cases hp : H' q with
          | none => have h2 := hInc.2; rw [hp] at h2; rw [h2] at hq; cases hq
          | some op =>
            have h2 := hInc.2; rw [hp] at h2
            obtain ⟨oh, hoh, _, hoh0, hcap, hpay, htag, hoth, hcsz, _⟩ := h2
            rw [hoh] at hq; injection hq with hEq; subst hEq
            exact ⟨op, rfl, hcap, hpay, htag, hoth, hcsz, hoh0⟩
        · rw [hInc.1 q hqp] at hq; exact ⟨o, hq, rfl, rfl, rfl, rfl, rfl, hrc' q o hq⟩
    have hwfH0' : ∀ q o, H q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.rc ≠ 0#32 :=
      fun q o hq => let hw := w1.objWf q o (Or.inl hq); ⟨hw.1, hw.2.1, hw.2.2.2.1⟩
    intro dst hdst hst0
    refine hIncObjs H pC.1 _ m1 _ w1.domH hwfH0' hCanonPtrs.1 (by fperm hm1W) fun m2 hm2 => ?_
    have hleA := lkHeapLe_of_incAtN H pC.1 1
    let H1 := H.incAtN pC.1 1
    obtain ⟨hdom1Eq, hSame1⟩ := hSameInc H pC.1 (fun q o hq => (hwfH0' q o hq).2.2)
    have hwfH1' : ∀ q o, H1 q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.rc ≠ 0#32 :=
      fun q o hq =>
        let ⟨o0, h0, _, _, _, _, _, hrc0⟩ := hSame1 q o hq
        ⟨(hwfH0' q o0 h0).1, (hwfH0' q o0 h0).2.1, hrc0⟩
    refine ⟨lkRtMetaMem cfg.rt w1.rm ⋆ lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
        lkHeapObjsMem H1 w1.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        LkPersistMem LkPersistMap.empty ⋆ TcTail,
      by unfold SfPsetState.mem at hm2; dsimp only [ps1] at hm2; fperm hm2,
      hIncObjs H1 pC.2.1 _ m2 _ (fun q => (hdom1Eq q).trans (w1.domH q)) hwfH1'
        (liveObjPtrOrNull_mono hleA hCanonPtrs.2) (by fperm hm2) fun m3 hm3 => ?_⟩
    have hleB := hleA.trans (lkHeapLe_of_incAtN H1 pC.2.1 1)
    let H2 := H1.incAtN pC.2.1 1
    obtain ⟨hdom2Eq, hSame2⟩ := hSameInc H1 pC.2.1 (fun q o hq => (hwfH1' q o hq).2.2)
    refine ⟨lkRtMetaMem cfg.rt w1.rm ⋆ lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
        lkHeapObjsMem H2 w1.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        LkPersistMem LkPersistMap.empty ⋆ TcTail,
      by unfold SfPsetState.mem at hm3; dsimp only [ps1] at hm3; fperm hm3, fun m4 hm4 => ?_⟩
    let psNew : SfPsetState :=
      ⟨entries1, cap1, ps.len + 1#64,
        es1.set dst ⟨pC.1, pC.2.1, pC.2.2.1, pC.2.2.2, 1#64⟩, allocCap1⟩
    have hlen1 : (ps.len + 1#64).toNat = ps.len.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hWNew : psNew.Wf := by
      obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hW1.2.2.2 he1
      refine ⟨by dsimp only [psNew]; omega, hW1.2.1, fun h0 => absurd h0 he1, fun _ =>
        ⟨by dsimp only [psNew]; rw [List.length_set, h1'], h2', by
          dsimp only [psNew]; rw [hlen1]
          exact Nat.le_trans (psetCountUsed_set_empty es1 dst hdst _ hst0) (Nat.succ_le_succ h3'),
         h4', h5', h6'⟩⟩
    have hSNew : SfPsetSemOk (slot.entryOk env lkenv lps fvSt H2) psNew.es := by
      intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; dsimp only [psNew] at hst ⊢; rw [List.getElem_set_self]
        exact sfPsetSlot_entryOk_mono slot hleB hCanonOk
      · dsimp only [psNew] at hst ⊢; rw [List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
        exact sfPsetSlot_entryOk_mono slot hleB
          (hS1 (es1[j]'(by simp [psNew] at hj; omega)) (List.getElem_mem _) hst)
    have hcsSetId : sfSetPset (sfSetPset cs slot ps1) slot psNew = sfSetPset cs slot psNew := by
      cases slot <;> rfl
    have hcsNew : (sfSetPset cs slot psNew).Wf env lkenv lps fvSt H2 := by
      rw [← hcsSetId]
      exact sfTcCaches_wf_setPset slot psNew (sfTcCaches_wf_mono hleB hcs1) hWNew hSNew
    have hblNew : (sfSetPset cs slot psNew).bufLive = (sfSetPset cs slot ps1).bufLive := by
      rw [← hcsSetId]
      have hpsEq : sfGetPset (sfSetPset cs slot ps1) slot = ps1 := by cases slot <;> rfl
      exact sfTcCaches_bufLive_same_pset (by rw [hpsEq]) (by rw [hpsEq])
    have hm4Ext := hPackW1 hleB (fun q => (hdom2Eq q).trans (hdom1Eq q))
      (fun q o hq =>
        let ⟨o1, h1, c2, p2, t2, o2, s2, r2⟩ := hSame2 q o hq
        let ⟨o0, h0, c1, p1, t1, o1', s1, _⟩ := hSame1 q o1 h1
        ⟨o0, h0, c2.trans c1, p2.trans p1, t2.trans t1, o2.trans o1', s2.trans s1, r2⟩)
      hblNew (by unfold SfPsetState.mem; dsimp only [psNew, pC]; fperm hm4)
    have htc2 : LkHeapTcWf cfg.M H2 := lkHeapTcWf_incAtN (lkHeapTcWf_incAtN htc pC.1 1) pC.2.1 1
    have hcs02 : ∀ p o, H2 p = some o → LkObjCsSzWf o :=
      lkObjCsSzWf_incAtN (lkObjCsSzWf_incAtN hcs0 pC.1 1) pC.2.1 1
    exact hQ 1#32 H2 m4 hleB (repack hleB htc2 hcs02 hcsNew hm4Ext)

/-- Extern 18 (`psetContains_defEq_sound`, ZERO MOCKS, `[P0-3]`): compiled live
`lk_expr_pset_contains` on `st+160` over `LkTwoZoneExtInv`. -/
theorem sf_psetContains_defEq_sound {Γ cfg env lkenv Ψ fvSt H Δ lps k st a b aE bE a' b' A m}
    {Q : Post [i32]} (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (hst : ∃ R1, (cell64 cfg.tc st ⋆ R1) m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (htra : TrExprS env lkenv lps Δ aE a') (htrb : TrExprS env lkenv lps Δ bE b')
    (haT : env.HasType lps.length Δ.toVCtx a' A)
    (hQ : ∀ r m', SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) → Q (r, ()) m') :
    Γ "lk_expr_pset_contains" [i64, i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, st + 160#64, a, b, ()) m Q (fun _ _ _ _ => False) := by
  have hwfH := hm.to_heapWf
  have hcompat : SfCtxCompat env lkenv lps fvSt Δ := by
    rcases hm with ⟨_, _, _, _, _, _, _, hc, _⟩; exact hc
  have hstEq : st = cfg.st := by
    obtain ⟨R1, h1⟩ := hst
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold lkTypeCheckerMem at hmem
    exact Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 (by fperm hmem)))
  subst hstEq
  rcases hm with ⟨R, dyn, cs, htc, hcs0, hcs, hfl, _, hwf, hnd, hch, hlp, hmem⟩
  obtain ⟨hpsW, hpsS⟩ := sfTcCaches_getPset_wf .defEq hcs; let ps := cs.pDefEq
  let TcTail : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
      dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    region (cfg.st + 24#64) 16 ⋆ sfRestPsetMem cs .defEq cfg.st ⋆
    cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R
  have hmFocus : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs.bufLive ⋆
      (ps.mem (cfg.st + 160#64) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_pset_focus .defEq (by fperm hmem : (cs.mem cfg.st ⋆ _) m)
    dsimp only [TcTail, ps, SfPsetSlot.addr] at h1 ⊢; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H [] LkHeapMap.empty 0 cs.bufLive 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ps.mem (cfg.st + 160#64) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfPsetState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv cfg.rt w0.regs w0.live ⋆
     (lkRtMetaMem cfg.rt w0.rm ⋆ lkHeapObjsMem H w0.addrs ⋆
      lkExprPsetHdrMem (cfg.st + 160#64) ps.entries ps.cap ps.len ⋆
      lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ Ftail)) m)
  have hLift : (MultiHeapInv cfg.rt w0.regs w0.live ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩
  have hwf0 := lkZoneCore_to_mapHeapWf w0 htc hcs0 hNoSyn hLift
  let exprOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ e, LiveExprIn H p e then Classical.choose h else .bvar 0
  have hExprOf : ∀ p, (∃ e, LiveExprIn H p e) → LiveExprIn H p (exprOf p) := fun p hex => by
    dsimp only [exprOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  apply hEnv.hPsetCont
  refine ⟨cfg.M, H, exprOf, aE, bE, w0.regs, w0.live, w0.rm, w0.addrs, ps.entries, ps.cap, ps.len,
    ps.es, ps.allocCap, Ftail, mR, hwf0, hLift, hmR, ha, hb,
    fun _ hne => ⟨(hpsW.2.2.2 hne).1, (hpsW.2.2.2 hne).2.1, fun ent hmE hsE _ _ => by
      rcases hpsS ent hmE hsE with ⟨x, y, hx, hy, _⟩; exact ⟨hExprOf _ ⟨x, hx⟩, hExprOf _ ⟨y, hy⟩⟩⟩,
    fun res regs' m' _ hm' hres => ?_⟩
  have hmInv' : SfTcCicInvAt cfg env lkenv Ψ fvSt H Δ lps k m' := by
    have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
    let w' : LkZoneCoreData cfg.rt H [] LkHeapMap.empty 0 cs.bufLive 0 := { w0 with regs := regs' }
    have hcore' := lkZoneCore_pack w'
      (F := LkPersistMem LkPersistMap.empty ⋆ ps.mem (cfg.st + 160#64) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfPsetState.mem; fperm h1)
    have hmExt' : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs.bufLive ⋆
        (ps.mem (cfg.st + 160#64) ⋆ TcTail)) m' :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
    have h3 := sfTcCaches_pset_unfocus .defEq
      (by dsimp only [SfPsetSlot.addr, TcTail] at hmExt' ⊢; fperm hmExt')
    have hsetEq : sfSetPset cs .defEq ps = cs := rfl
    rw [hsetEq] at h3
    exact ⟨R, dyn, cs, htc, hcs0, hcs, hfl, hcompat, hwf, hnd, hch, hlp, by fperm h3⟩
  refine hQ res m' hmInv' fun hne2 hne0 => ?_
  rcases hres with rfl | rfl | ⟨rfl, ent, hmE, hsE, hpair⟩
  · exact absurd rfl hne0
  · exact absurd rfl hne2
  · rcases hpsS ent hmE hsE with ⟨xE, yE, hx, hy, hpost⟩
    have hxEq := liveExprIn_func hwfH (hExprOf _ ⟨xE, hx⟩) hx
    have hyEq := liveExprIn_func hwfH (hExprOf _ ⟨yE, hy⟩) hy
    dsimp only [exprOf] at hxEq hyEq hpair
    rw [dite_eq_left ⟨xE, hx⟩] at hxEq hpair
    rw [dite_eq_left ⟨yE, hy⟩] at hyEq hpair
    rw [hxEq, hyEq] at hpair
    rcases hpair with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · exact hpost Δ a' b' A hcompat
        (Or.inl ⟨trExprS_of_eqv (lkExpr_eqv_symm _ _ hxa) htra,
                 trExprS_of_eqv (lkExpr_eqv_symm _ _ hyb) htrb⟩) haT
    · exact hpost Δ a' b' A hcompat
        (Or.inr ⟨trExprS_of_eqv (lkExpr_eqv_symm _ _ hxb) htrb,
                 trExprS_of_eqv (lkExpr_eqv_symm _ _ hya) htra⟩) haT

end

/-! ## 2. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfMapInsert_core_spec
#assert_std3 sfMapInsert_spec
#assert_std3 sf_mapInsert_ok
#assert_std3 sfMapFind_spec
#assert_std3 sf_mapFind_whnf_sound
#assert_std3 sf_mapFind_infer_sound
#assert_std3 sf_psetInsert_ok
#assert_std3 sf_psetContains_defEq_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCache
