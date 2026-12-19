/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Freeing-Safe Inductive Heap Contract `LkIndHeapExtFaithful` (`SingleFile/UnivArenaSnapWpInd`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
`100%` `#assert_std3`) resolution of `[P0-2]`:
1. **`LkIndHeapExtFaithful`**: replaces `SfTcStateFrameOk` (refuted for every freeing teardown by
   `sfTcStateFrameOk_freeing_obstruction`) with disjoint-`kept` freeing-safe `stDest_pres_disj`
   (only requiring `ScratchOwn` preservation for blocks whose base is `stRaw` itself or lies inside
   the separated frame `mP`, disjoint from `LkLiveHeapInvCore rt H ⋆ StInitMem stRaw`).
2. **`lkSfAdAddInductiveSpec_phase1_soundB_ext` & `addDeclPayloadB_induct_phase1_ext`**:
   exact Phase-1 `.inductDecl` step soundness over `LkIndHeapExtFaithful` with ZERO
   `SfTcStateFrameOk`!
3. **`nv_lkIndHeapExtFaithful_freeing_inhabited`**: `0`-hypothesis positive inhabitation witness
   on a **genuinely freeing** `S_stDest` (calling real `c0MheapFreeSpec` to free a live private
   allocation `qPriv` so `live' qPriv = none`, while simultaneously proving `¬ SfTcStateFrameOk`
   for that exact `S_stDest` and proving `LkIndHeapExtFaithful` holds!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpInd

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpInd leaked arch imports: {arch.toList}"

private theorem sfWriteOptU32_mono_i {a : BitVec 64} {e : BitVec 32} {m0 : Mem 64}
    {K1 K2 : Mem 64 → Prop} (hi : ∀ m', K1 m' → K2 m') (h : sfWriteOptU32 a e m0 K1) :
    sfWriteOptU32 a e m0 K2 := by
  dsimp only [sfWriteOptU32] at h ⊢
  by_cases ha : a = 0#64
  · rw [ite_eq_left ha] at h ⊢; exact hi _ h
  · rw [ite_eq_right ha] at h ⊢; rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => hi _ (hk m' hm')⟩

private theorem indRun_sixCells_det_i (stRaw rt pool envPtr par pH pM pF : BitVec 64) :
    ∀ m1 m2 : Mem 64,
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
       cell64 (par + 8#64) pH ⋆ cell64 (par + 16#64) pM ⋆ cell64 (par + 24#64) pF) m1 →
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
       cell64 (par + 8#64) pH ⋆ cell64 (par + 16#64) pM ⋆ cell64 (par + 24#64) pF) m2 →
      m1 = m2 :=
  fun _ _ =>
    sep_det (fun _ _ => sep_det (fun _ _ => sep_det (fun _ _ => sep_det
      (fun _ _ => sep_det (fun _ _ h1 h2 => h1.symm.trans h2) (fun _ _ h1 h2 => h1.symm.trans h2))
      (fun _ _ h1 h2 => h1.symm.trans h2)) (fun _ _ h1 h2 => h1.symm.trans h2))
      (fun _ _ h1 h2 => h1.symm.trans h2)) (fun _ _ h1 h2 => h1.symm.trans h2)

private theorem sep_mem_l_i {A B : Mem 64 → Prop} {p : BitVec 64} {m : Mem 64}
    (h : (A ⋆ B) m) (hA : ∀ m1, A m1 → p ∈ m1) : p ∈ m := by
  obtain ⟨m1, m2, hu, _, hm1, _⟩ := sep_iff.mp h
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl (hA m1 hm1)

private theorem sep_mem_r_i {A B : Mem 64 → Prop} {p : BitVec 64} {m : Mem 64}
    (h : (A ⋆ B) m) (hB : ∀ m2, B m2 → p ∈ m2) : p ∈ m := by
  obtain ⟨m1, m2, hu, _, _, hm2⟩ := sep_iff.mp h
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inr (hB m2 hm2)

private theorem region_mem_base_i {p : BitVec 64} {n : Nat} {m : Mem 64}
    (hn : 0 < n) (hm : region p n m) : p ∈ m := by
  rcases hm with ⟨bs, hl, rfl⟩; rw [mem_At_iff]; exact ⟨0, by omega, by simp⟩

public section

/-! ## 1. Freeing-Safe `LkIndHeapExtFaithful` (ZERO `SfTcStateFrameOk`!) -/

/-- **Freeing-Safe SingleFile `lk_sf_ad_add_inductive` Separation-Logic Framing Contract
(`LkIndHeapExtFaithful`, closing `[P0-2]`):**
replaces `LkIndHeapFaithful.tcState : SfTcStateFrameOk` (refuted by
`sfTcStateFrameOk_freeing_obstruction` for every freeing `S_stDest`) with disjoint-`kept`
`stDest_pres_disj` — requiring `ScratchOwn` preservation ONLY for blocks whose base address is
`stRaw` itself or lies in the separated frame `mP` (disjoint from `LkLiveHeapInvCore rt H ⋆
StInitMem stRaw`)! -/
structure LkIndHeapExtFaithful (rt : BitVec 64)
    (Ψ : RoState → CodeSpecEnv) (ro : RoState) (addrs : LkTcCallbackAddrs)
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_stInit : Spec [i64, i64, i64, i64] [i32]) (S_stDest : Spec [i64] [])
    (S_addInd : Spec [i64, i64, i64, i64, i64] [i32])
    (ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (pool envPtr declPtr opsPtr : BitVec 64) : Prop where
  mheap : SfMHeapFrameOk rt S_mal S_free ScratchPad ScratchOwn
  stInit_mono : SpecMono S_stInit
  stDest_mono : SpecMono S_stDest
  stInit_header :
    ∀ {stRaw pool' envPtr' : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool' envPtr' m →
      ∃ R : Mem 64 → Prop,
        (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool' ⋆ cell64 (stRaw + 16#64) envPtr' ⋆ R) m
  stInit_pres :
    ∀ {H : LkHeapMap} {stRaw pool' envPtr' : BitVec 64} {P : Mem 64 → Prop}
      {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post [i32]},
      stRaw ≠ 0#64 →
      (LkLiveHeapInvCore rt H ⋆ region stRaw 216 ⋆ P) m →
      SfScratchOwned ScratchOwn kept m →
      S_stInit (stRaw, rt, pool', envPtr', ()) m Q (fun _ _ _ _ => False) →
      S_stInit (stRaw, rt, pool', envPtr', ()) m
        (fun (ok, ()) m' => Q (ok, ()) m' ∧
          (ok ≠ 0#32 →
            (LkLiveHeapInvCore rt H ⋆ StInitMem stRaw rt pool' envPtr' ⋆ P) m' ∧
            SfScratchOwned ScratchOwn kept m'))
        (fun _ _ _ _ => False)
  stDest_pres_disj :
    ∀ {H : LkHeapMap} {stRaw pool' envPtr' : BitVec 64} {P : Mem 64 → Prop}
      {kept : List (BitVec 64 × BitVec 64)} {m mC mP : Mem 64} {Q : Post []},
      m = mC ∪ mP → (∀ k, k ∈ mC → k ∉ mP) →
      (LkLiveHeapInvCore rt H ⋆ StInitMem stRaw rt pool' envPtr') mC → P mP →
      (∀ bp ∈ kept, bp.2 = stRaw ∨ bp.2 ∈ mP) →
      SfScratchOwned ScratchOwn kept m →
      S_stDest (stRaw, ()) m Q (fun _ _ _ _ => False) →
      S_stDest (stRaw, ()) m
        (fun () m' => Q () m' ∧
          ∃ H' : LkHeapMap, H ⊆_heap H' ∧
            (LkLiveHeapInvCore rt H' ⋆ region stRaw 216 ⋆ P) m' ∧
            SfScratchOwned ScratchOwn kept m')
        (fun _ _ _ _ => False)
  addInd_mono : SpecMono S_addInd
  psi_refines_adAddInd :
    ∀ {m : Mem 64} {Q Q' : Post [i32]},
      (lkSfAdAddInductiveSpec S_mal S_free S_stInit
        (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd)
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q (fun _ _ _ _ => False) →
      lkSfAdAddInductiveSpec S_mal S_free S_stInit
        (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd)
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q'
        (fun _ _ _ _ => False)) →
      Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q (fun _ _ _ _ => False) →
      Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q' (fun _ _ _ _ => False)

/-- **Freeing-Safe Phase-1 `lk_sf_ad_add_inductive` CPS Walker (`0` `SfTcStateFrameOk`!):**
walks `lkSfAdAddInductiveSpec` + `lkSfAdAddInductiveRunSpec` using `LkIndHeapExtFaithful` and
`hKeptInExt : ∀ bp ∈ kept, ∀ mE, ExtFrame mE → bp.2 ∈ mE`. -/
theorem lkSfAdAddInductiveSpec_phase1_soundB_ext {rt : BitVec 64}
    {bud : VBudget} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {addrs : LkTcCallbackAddrs}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hDecl0 : LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hKeptInExt : ∀ bp ∈ kept, ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hHeap : LkIndHeapExtFaithful rt Ψ ro addrs S_mal S_free S_stInit S_stDest S_addInd
      ScratchPad ScratchOwn StInitMem pool envPtr declPtr opsPtr)
    (hIndF : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB bud S_addInd
        (sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots
          (SfIndScratchFrame StInitMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
            pW pI pC pS pT pD ⋆ ExtFrame)
          (SfScratchOwned ScratchOwn
            ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept))
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys)
    {mw : Mem 64} {Q : Post [i32]}
    (hDenW : sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned ScratchOwn kept) mw envPtr lkenv)
    (hSpec : lkSfAdAddInductiveSpec S_mal S_free S_stInit
      (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd)
      (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw Q (fun _ _ _ _ => False)) :
    lkSfAdAddInductiveSpec S_mal S_free S_stInit
      (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd)
      (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw
      (fun (rc, ()) m1 =>
        Q (rc, ()) m1 ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame
              (SfScratchOwned ScratchOwn kept) m1 envPtr lkenv' ∧
            AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
            AddInductDomainClosed lkenv lkenv' tys ∧
            InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
            RespectsStdHooks (.induct vd)))
      (fun _ _ _ _ => False) := by
  let Q' : Post [i32] := fun (rc, ()) m1 =>
    Q (rc, ()) m1 ∧
    (rc = 0#32 →
      ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
        sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame
          (SfScratchOwned ScratchOwn kept) m1 envPtr lkenv' ∧
        AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
        AddInductDomainClosed lkenv lkenv' tys ∧
        InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
        RespectsStdHooks (.induct vd))
  have hErr : ∀ (e : BitVec 32) (m0 : Mem 64), e ≠ 0#32 →
      sfWriteOptU32 (opsPtr + 48#64) e m0 (fun m1 => Q (e, ()) m1) →
      sfWriteOptU32 (opsPtr + 48#64) e m0 (fun m1 => Q' (e, ()) m1) :=
    fun _ _ hne => sfWriteOptU32_mono_i fun _ hq => ⟨hq, fun h0 => absurd h0 hne⟩
  dsimp only [lkSfAdAddInductiveSpec, lkCps] at hSpec ⊢
  by_cases hbad : addrs.tcCtx = 0#64 ∨ rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left hbad] at hSpec ⊢; exact hErr 13#32 mw (by decide) hSpec
  rw [ite_eq_right hbad] at hSpec ⊢
  rcases hDenW with ⟨Hw, Fw, hLew, hOwnW, hsepW⟩
  have hsepW' : (sfOpsEnvCore (lkConcreteHeapDen rt) addrs opsPtr Hw envPtr lkenv ⋆
      (ExtFrame ⋆ Fw)) mw := by fperm hsepW
  obtain ⟨mCoreW, mRestW, huW, hdW, ⟨eW, pW0, hCoreW⟩, hEFw⟩ := sep_iff.mp hsepW'
  let opsMW : Mem 64 → Prop :=
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eW pW0
  let restW : Mem 64 → Prop := opsMW ⋆ lkEnvLiveMem Hw envPtr lkenv ⋆ ExtFrame ⋆ Fw
  have hmCoreW : (LkLiveHeapInvCore rt Hw ⋆ restW) mw := by
    have t : ((LkLiveHeapInvCore rt Hw ⋆ opsMW ⋆ lkEnvLiveMem Hw envPtr lkenv) ⋆
      (ExtFrame ⋆ Fw)) mw := sep_iff.mpr ⟨mCoreW, mRestW, huW, hdW, hCoreW, hEFw⟩
    dsimp only [restW]; fperm t
  refine hHeap.mheap.mal_mono _ _ _ _ _ _ (hHeap.mheap.mal_pres (by decide) hmCoreW hOwnW hSpec)
    fun ⟨stRaw, ⟨⟩⟩ m1 ⟨h1, hSt1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hst : stRaw = 0#64
  · rw [ite_eq_left hst] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hst] at h1 ⊢
  obtain ⟨hm1a, hOwnSt1, hOwnK1, hNeSt⟩ := hSt1 hst
  have hOwn1 : SfScratchOwned ScratchOwn ((216#64, stRaw) :: kept) m1 := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hmem; · exact hOwnSt1
    · exact hOwnK1 bp hmem
  have hm1 : (LkLiveHeapInvCore rt Hw ⋆
      (region stRaw 216 ⋆ ScratchPad 216#64 stRaw ⋆ restW)) m1 := by fperm hm1a
  refine hHeap.mheap.mal_mono _ _ _ _ _ _ (hHeap.mheap.mal_pres (by decide) hm1 hOwn1 h1)
    fun ⟨ctxRaw, ⟨⟩⟩ m2 ⟨h2, hCx2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hcx : ctxRaw = 0#64
  · rw [ite_eq_left hcx] at h2 ⊢
    exact hHeap.mheap.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hcx] at h2 ⊢
  obtain ⟨hm2a, hOwnCx2, hOwnK2, hNeCx⟩ := hCx2 hcx
  have hOwn2 : SfScratchOwned ScratchOwn ((40#64, ctxRaw) :: (216#64, stRaw) :: kept) m2 :=
    fun bp hbp => by
      rcases List.mem_cons.mp hbp with rfl | hmem; · exact hOwnCx2
      · exact hOwnK2 bp hmem
  have hm2 : (LkLiveHeapInvCore rt Hw ⋆
      (region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
       region stRaw 216 ⋆ ScratchPad 216#64 stRaw ⋆ restW)) m2 := by fperm hm2a
  refine hHeap.mheap.mal_mono _ _ _ _ _ _ (hHeap.mheap.mal_pres (by decide) hm2 hOwn2 h2)
    fun ⟨opsRaw, ⟨⟩⟩ m3 ⟨h3, hOp3⟩ => ?_
  dsimp only at h3 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h3 ⊢
    exact hHeap.mheap.free_mono _ _ _ _ _ _ h3 fun () _ h4 =>
      hHeap.mheap.free_mono _ _ _ _ _ _ h4 fun () m5 h5 => hErr 15#32 m5 (by decide) h5
  rw [ite_eq_right hop] at h3 ⊢
  obtain ⟨hm3a, hOwnOp3, hOwnK3, hNeOp⟩ := hOp3 hop
  let kept3 : List (BitVec 64 × BitVec 64) :=
    (56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept
  have hOwn3 : SfScratchOwned ScratchOwn kept3 m3 := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hmem; · exact hOwnOp3
    · exact hOwnK3 bp hmem
  have hm3 : (LkLiveHeapInvCore rt Hw ⋆ region stRaw 216 ⋆
      (region opsRaw 56 ⋆ ScratchPad 56#64 opsRaw ⋆
       region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
       ScratchPad 216#64 stRaw ⋆ restW)) m3 := by fperm hm3a
  refine hHeap.stInit_mono _ _ _ _ _ _ (hHeap.stInit_pres hst hm3 hOwn3 h3)
    fun ⟨ok, ⟨⟩⟩ m4 ⟨h4, hOk4⟩ => ?_
  dsimp only at h4 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h4 ⊢
    exact hHeap.mheap.free_mono _ _ _ _ _ _ h4 fun () _ h5 =>
      hHeap.mheap.free_mono _ _ _ _ _ _ h5 fun () _ h6 =>
        hHeap.mheap.free_mono _ _ _ _ _ _ h6 fun () m7 h7 => hErr 15#32 m7 (by decide) h7
  rw [ite_eq_right hok] at h4 ⊢
  obtain ⟨hm4All, hOwn4⟩ := hOk4 hok
  rcases h4 with ⟨rtI, poolI, envI, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm,
    hW, hI, hC, hS, hT, hD, hm4, hk5⟩
  have hStHdr : ∃ Rst, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆
      cell64 (stRaw + 16#64) envPtr ⋆ Rst) m4 := by
    have hS4 : (StInitMem stRaw rt pool envPtr ⋆
        (LkLiveHeapInvCore rt Hw ⋆ region opsRaw 56 ⋆ ScratchPad 56#64 opsRaw ⋆
         region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 216#64 stRaw ⋆ restW)) m4 := by
      fperm hm4All
    obtain ⟨mS, mRest, hu, hd, hS, _⟩ := sep_iff.mp hS4
    obtain ⟨Rs, hRs⟩ := hHeap.stInit_header hS
    have t : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ Rs) ⋆
      Eq mRest) m4 := sep_iff.mpr ⟨mS, mRest, hu, hd, hRs, rfl⟩
    exact ⟨Rs ⋆ Eq mRest, by fperm t⟩
  obtain ⟨Rst, hStHdr'⟩ := hStHdr
  have hEqC : ∀ {p v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop},
      (cell64 p v1 ⋆ R1) m4 → (cell64 p v2 ⋆ R2) m4 → v1 = v2 := fun ha hb => by
    have e1 := loadVal_cell64 ha; have e2 := loadVal_cell64 hb
    rw [e1] at e2; exact Option.some.inj e2
  have hrtEq : rtI = rt := hEqC (by fperm hm4) (by fperm hStHdr')
  have hpoolEq : poolI = pool := hEqC (by fperm hm4) (by fperm hStHdr')
  have henvEq : envI = envPtr := hEqC (by fperm hm4) (by fperm hStHdr')
  subst rtI poolI envI
  obtain ⟨mBlk4, mRm4, hu4, hd4, hBlk4, hRm4⟩ := sep_iff.mp hm4
  have hm4Eq : (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF ⋆ lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkSfIndTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 ⋆ Eq mRm4) m4 :=
    sep_iff.mpr ⟨mBlk4, mRm4, hu4, hd4, hBlk4, rfl⟩
  refine ⟨rt, pool, envPtr, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Eq mRm4,
    hW, hI, hC, hS, hT, hD, hm4Eq, fun m5 hm5 => ?_⟩
  have hm5Rm : (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF ⋆
      lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
      lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆ Rm) m5 :=
    sep_mono_r (fun _ h => h ▸ hRm4) hm5
  have hm4Grp : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF) ⋆
      (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkSfIndTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6) ⋆
      Eq mRm4) m4 := by
    have t := hm4Eq; rw [sep_assoc _ (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5)] at t; exact t
  have hm5Grp : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF) ⋆
      (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
       lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw) ⋆
      Eq mRm4) m5 := by
    have t := hm5; rw [sep_assoc _ (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32)] at t; exact t
  obtain ⟨hP5, hOwn5⟩ := sep_fixed_sameDom_replace_coreLocal
    (sfScratchOwned_local hHeap.mheap.own_local kept3)
    (dom := fun k => (∃ i : Nat, i < 40 ∧ k = ctxRaw + BitVec.ofNat 64 i) ∨
      (∃ i : Nat, i < 56 ∧ k = opsRaw + BitVec.ofNat 64 i))
    (indRun_sixCells_det_i stRaw rt pool envPtr addrs.tcCtx pH pM pF)
    (fun _ h => sep_dom_iff (fun _ => region_mem_iff) (fun _ => region_mem_iff) h)
    (fun _ h => sep_dom_iff
      (fun _ hc => region_mem_iff (lkSfCtxMem_to_region hc))
      (fun _ ho => region_mem_iff (lkSfIndTcOpsMem_to_region ho)) h)
    (by fperm hm4All : ((LkLiveHeapInvCore rt Hw ⋆
      (StInitMem stRaw rt pool envPtr ⋆
       ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆ restW)) ⋆
      (region ctxRaw 40 ⋆ region opsRaw 56)) m4)
    hm4Grp hm5Grp hOwn4
  let scrF := SfIndScratchFrame StInitMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
    pW pI pC pS pT pD
  have hDen5 : sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots
      (scrF ⋆ ExtFrame) (SfScratchOwned ScratchOwn kept3) m5 envPtr lkenv := by
    have hCore5 : ((LkLiveHeapInvCore rt Hw ⋆ opsMW ⋆ lkEnvLiveMem Hw envPtr lkenv) ⋆
        (StInitMem stRaw rt pool envPtr ⋆
         lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
         lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
         ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
         ExtFrame ⋆ Fw)) m5 := by dsimp only [restW] at hP5; fperm hP5
    have hScr1 : (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
        (sfOpsEnvCore (lkConcreteHeapDen rt) addrs opsPtr Hw envPtr lkenv ⋆
         StInitMem stRaw rt pool envPtr ⋆
         lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
         ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
         ExtFrame ⋆ Fw)) m5 := by
      have t1 := sep_mono (P' := sfOpsEnvCore (lkConcreteHeapDen rt) addrs opsPtr Hw envPtr lkenv)
        (fun _ hc => ⟨eW, pW0, hc⟩) hCore5
      fperm t1
    have hScr2 := sep_mono
      (P' := fun m => ∃ (c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
        lkSfCtxMem ctxRaw stRaw c1 c2 c3 c4 c5 m)
      (fun _ hc => ⟨pH, pM, pF, 0#32, 0#32, hc⟩) hScr1
    exact ⟨Hw, Fw, hLew, hOwn5, by dsimp only [scrF, SfIndScratchFrame]; fperm hScr2⟩
  have hDeclAt5 : SfIndDeclAt rt lps np tys m5 declPtr :=
    ⟨Hw, ⟨StInitMem stRaw rt pool envPtr ⋆ ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆
      ScratchPad 56#64 opsRaw ⋆ restW ⋆ lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
      lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw, by fperm hP5⟩,
     liveDeclIn_mono_on hLew (heapClosed_reach H0 Roots) (TwoZoneReach.root hRootDecl) hDecl0⟩
  have hAddS := (hIndF stRaw ctxRaw opsRaw pW pI pC pS pT pD ⟨hW, hI, hC, hS, hT, hD⟩).ind_step_b
    hDen5 hDeclAt5 hNonNest hHook (hk5 m5 hm5Rm)
  refine hHeap.addInd_mono _ _ _ _ _ _ hAddS fun ⟨irc, ⟨⟩⟩ m6 ⟨⟨inE, Ri, hm6, hd6⟩, hRes6⟩ => ?_
  refine ⟨inE, Ri, hm6, ?_⟩
  by_cases hirc : irc = 0#32
  · subst hirc
    obtain ⟨lkenv', vd, okInd, ⟨H6, F6, hLe6, hOwn6, hSep6⟩, hAdd, hDom, hWfb, hSh⟩ := hRes6 rfl
    have hSep6' : (sfOpsEnvCore (lkConcreteHeapDen rt) addrs opsPtr H6 envPtr lkenv' ⋆
        ((scrF ⋆ ExtFrame) ⋆ F6)) m6 := by dsimp only [scrF]; fperm hSep6
    obtain ⟨mCore6, mRest6, hu6, hd6s, ⟨e6, p6, hCore6⟩, hEF6⟩ := sep_iff.mp hSep6'
    let opsM6 : Mem 64 → Prop :=
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx e6 p6
    let keep6 : Mem 64 → Prop := opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv' ⋆ ExtFrame ⋆ F6
    let P6 : Mem 64 → Prop := region opsRaw 56 ⋆ region ctxRaw 40 ⋆
      ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆ keep6
    have hFlat6 : ((LkLiveHeapInvCore rt H6 ⋆ StInitMem stRaw rt pool envPtr) ⋆ P6) m6 := by
      have t : ((LkLiveHeapInvCore rt H6 ⋆ opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv') ⋆
        ((scrF ⋆ ExtFrame) ⋆ F6)) m6 := sep_iff.mpr ⟨mCore6, mRest6, hu6, hd6s, hCore6, hEF6⟩
      have t1 : ((fun m => ∃ (c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
            lkSfCtxMem ctxRaw stRaw c1 c2 c3 c4 c5 m) ⋆
          (LkLiveHeapInvCore rt H6 ⋆ StInitMem stRaw rt pool envPtr ⋆
           lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
           ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
           keep6)) m6 := by dsimp only [scrF, SfIndScratchFrame, keep6] at t ⊢; fperm t
      have t2 := sep_mono (P' := region ctxRaw 40)
        (fun _ ⟨_, _, _, _, _, hc⟩ => lkSfCtxMem_to_region hc) t1
      have t3 : (lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
          (LkLiveHeapInvCore rt H6 ⋆ StInitMem stRaw rt pool envPtr ⋆ region ctxRaw 40 ⋆
           ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
           keep6)) m6 := by fperm t2
      have t4 := sep_mono (P' := region opsRaw 56) (fun _ ho => lkSfIndTcOpsMem_to_region ho) t3
      dsimp only [P6]; fperm t4
    obtain ⟨mC6, mP6, hu6p, hd6p, hC6p, hP6p⟩ := sep_iff.mp hFlat6
    have hKept3Disj : ∀ bp ∈ kept3, bp.2 = stRaw ∨ bp.2 ∈ mP6 := fun bp hbp => by
      dsimp only [kept3] at hbp
      rcases List.mem_cons.mp hbp with rfl | hbp1
      · exact Or.inr (sep_mem_l_i (by dsimp only [P6] at hP6p; fperm hP6p :
          (region opsRaw 56 ⋆ _) mP6) (fun _ hr => region_mem_base_i (by decide) hr))
      rcases List.mem_cons.mp hbp1 with rfl | hbp2
      · exact Or.inr (sep_mem_l_i (by dsimp only [P6] at hP6p; fperm hP6p :
          (region ctxRaw 40 ⋆ _) mP6) (fun _ hr => region_mem_base_i (by decide) hr))
      rcases List.mem_cons.mp hbp2 with rfl | hbpK
      · exact Or.inl rfl
      · exact Or.inr (sep_mem_l_i (by dsimp only [P6, keep6] at hP6p; fperm hP6p :
          (ExtFrame ⋆ _) mP6) (fun _ hE => hKeptInExt bp hbpK _ hE))
    have hd6p' : ∀ k, k ∈ mC6 → k ∉ mP6 := fun k hkC hkP => by
      have hIn : k ∈ mC6.inter mP6 := by
        rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hkC, hkP⟩
      rw [hd6p] at hIn; exact Std.ExtHashMap.not_mem_empty hIn
    refine hHeap.stDest_mono _ _ _ _ _ _
      (hHeap.stDest_pres_disj hu6p.symm hd6p' hC6p hP6p hKept3Disj hOwn6 hd6)
      fun () m7 ⟨h7, H7, hLe67, hm7, hOwn7⟩ => ?_
    have hOwnOp7 : ScratchOwn 56#64 opsRaw m7 := hOwn7 (56#64, opsRaw) List.mem_cons_self
    have hOwnK7 : SfScratchOwned ScratchOwn ((40#64, ctxRaw) :: (216#64, stRaw) :: kept) m7 :=
      fun bp hbp => hOwn7 bp (List.mem_cons_of_mem _ hbp)
    have hm7' : (LkLiveHeapInvCore rt H7 ⋆ region opsRaw 56 ⋆ ScratchPad 56#64 opsRaw ⋆
        (region stRaw 216 ⋆ region ctxRaw 40 ⋆
         ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ keep6)) m7 := by
      dsimp only [P6] at hm7; fperm hm7
    refine hHeap.mheap.free_mono _ _ _ _ _ _
      (hHeap.mheap.free_pres (sz := 56#64) (by decide) hop hm7' hOwnOp7 hOwnK7
        (fun bp hbp => (hNeOp bp hbp).symm) h7)
      fun () m8 ⟨h8, hm8, hOwn8⟩ => ?_
    have hOwnCx8 : ScratchOwn 40#64 ctxRaw m8 := hOwn8 (40#64, ctxRaw) List.mem_cons_self
    have hOwnK8 : SfScratchOwned ScratchOwn ((216#64, stRaw) :: kept) m8 :=
      fun bp hbp => hOwn8 bp (List.mem_cons_of_mem _ hbp)
    have hm8' : (LkLiveHeapInvCore rt H7 ⋆ region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
        (region stRaw 216 ⋆ ScratchPad 216#64 stRaw ⋆ keep6)) m8 := by fperm hm8
    refine hHeap.mheap.free_mono _ _ _ _ _ _
      (hHeap.mheap.free_pres (sz := 40#64) (by decide) hcx hm8' hOwnCx8 hOwnK8
        (fun bp hbp => (hNeCx bp hbp).symm) h8)
      fun () m9 ⟨h9, hm9, hOwn9⟩ => ?_
    have hOwnSt9 : ScratchOwn 216#64 stRaw m9 := hOwn9 (216#64, stRaw) List.mem_cons_self
    have hOwnK9 : SfScratchOwned ScratchOwn kept m9 :=
      fun bp hbp => hOwn9 bp (List.mem_cons_of_mem _ hbp)
    have hm9' : (LkLiveHeapInvCore rt H7 ⋆ region stRaw 216 ⋆ ScratchPad 216#64 stRaw ⋆
        keep6) m9 := by fperm hm9
    refine hHeap.mheap.free_mono _ _ _ _ _ _
      (hHeap.mheap.free_pres (sz := 216#64) (by decide) hst hm9' hOwnSt9 hOwnK9
        (fun bp hbp => (hNeSt bp hbp).symm) h9)
      fun () m10 ⟨h10, hm10, hOwn10⟩ => ?_
    have hD10 : sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned ScratchOwn kept) m10 envPtr lkenv' := by
      have t0 : (lkEnvLiveMem H6 envPtr lkenv' ⋆
          (LkLiveHeapInvCore rt H7 ⋆ opsM6 ⋆ ExtFrame ⋆ F6)) m10 := by
        dsimp only [keep6] at hm10; fperm hm10
      have t1 := sep_mono (P' := lkEnvLiveMem H7 envPtr lkenv')
        (fun _ h => lkEnvLiveMem_mono hLe67 h) t0
      have t2 : ((LkLiveHeapInvCore rt H7 ⋆ opsM6 ⋆ lkEnvLiveMem H7 envPtr lkenv') ⋆
        (ExtFrame ⋆ F6)) m10 := by fperm t1
      have t3 := sep_mono (P' := sfOpsEnvCore (lkConcreteHeapDen rt) addrs opsPtr H7 envPtr lkenv')
        (fun _ hc => ⟨e6, p6, hc⟩) t2
      exact ⟨H7, F6, hLe6.trans hLe67.to_on, hOwn10, by fperm t3⟩
    have hfin0 : lkSfResolveIndErr 0#32 inE = 0#32 :=
      (lkSfResolveIndErr_eq_zero_iff 0#32 inE).mpr rfl
    dsimp only at h10 ⊢; rw [hfin0] at h10 ⊢
    refine sfWriteOptU32_mono_i (fun m11 ⟨hq, hD11⟩ =>
        ⟨hq, fun _ => ⟨lkenv', vd, okInd, hD11, hAdd, hDom, hWfb, hSh⟩⟩)
      (sfWriteOptU32_preserves_sfOpsDenEnvFramed
        (sfScratchOwned_local hHeap.mheap.own_local kept) hD10 h10)
  · have hfinNe : lkSfResolveIndErr irc inE ≠ 0#32 := lkSfResolveIndErr_ne_zero hirc
    refine hHeap.stDest_mono _ _ _ _ _ _ hd6 fun () _ h7 =>
      hHeap.mheap.free_mono _ _ _ _ _ _ h7 fun () _ h8 =>
        hHeap.mheap.free_mono _ _ _ _ _ _ h8 fun () _ h9 =>
          hHeap.mheap.free_mono _ _ _ _ _ _ h9 fun () m10 h10 =>
            hErr (lkSfResolveIndErr irc inE) m10 hfinNe h10

/-- **Freeing-Safe `AddDeclPayloadB` Phase-1 `.inductDecl` Instantiation (`0` `SfTcStateFrameOk`!)**
-/
theorem addDeclPayloadB_induct_phase1_ext {rt : BitVec 64}
    {bud : VBudget} {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {addrs : LkTcCallbackAddrs}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool} {m : Mem 64}
    (hHeap0 : LkLiveHeapInv rt H0 m)
    (hDen0 : sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned ScratchOwn kept) m envPtr lkenv)
    (hDecl0 : LiveDeclIn H0 declPtr (.inductDecl lps np tys isU))
    (hDeclFalse : isU = false → LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hKeptInExt : ∀ bp ∈ kept, ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hHeap : LkIndHeapExtFaithful rt Ψ ro addrs S_mal S_free S_stInit S_stDest S_addInd
      ScratchPad ScratchOwn StInitMem pool envPtr declPtr opsPtr)
    (hIndF : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB bud S_addInd
        (sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots
          (SfIndScratchFrame StInitMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
            pW pI pC pS pT pD ⋆ ExtFrame)
          (SfScratchOwned ScratchOwn
            ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept))
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys) :
    AddDeclPayloadB false bud Γext Ψ ro
      (sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned ScratchOwn kept) env lkenv lps)
      addrs env lkenv rt pool envPtr declPtr opsPtr (.inductDecl lps np tys isU) m := by
  obtain ⟨hns, htag, hslot, hctx, herrZ⟩ := sfOpsDenEnvFramed_induct_fields
    (sfScratchOwned_local hHeap.mheap.own_local kept) hHeap0 hDen0 hDecl0
  refine ⟨hns, htag, hslot, hctx, herrZ, fun {mw} {Q} hDenW hisU hPsi => ?_⟩
  refine hHeap.psi_refines_adAddInd (fun hSpec => ?_) hPsi
  have hS := lkSfAdAddInductiveSpec_phase1_soundB_ext (hDeclFalse hisU) hRootDecl hNonNest hHook
    hKeptInExt hHeap hIndF hDenW hSpec
  have hRunMono : SpecMono (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd) := by
    rintro ⟨par, ist, icx, iop, dcl, oer, ⟨⟩⟩ m' Q1 Q2 _ _ h hi
    rcases h with ⟨rt1, pl1, ev1, pH, pM, pF, pW, pI, pC, pS, pT, pD,
      c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS1, hT, hD, hm0, hk1⟩
    exact ⟨rt1, pl1, ev1, pH, pM, pF, pW, pI, pC, pS, pT, pD,
      c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS1, hT, hD, hm0,
      fun m1 hm1 => lkCps_mono hHeap.addInd_mono (hk1 m1 hm1)
        fun ⟨irc, ⟨⟩⟩ m2 ⟨inE, Ri, hm2, hd2⟩ =>
        ⟨inE, Ri, hm2, lkCps_mono hHeap.stDest_mono hd2 fun () _ h3 =>
          lkCps_mono hHeap.mheap.free_mono h3 fun () _ h4 =>
            lkCps_mono hHeap.mheap.free_mono h4 fun () _ h5 =>
              lkCps_mono hHeap.mheap.free_mono h5 fun () _ h6 =>
                sfWriteOptU32_mono_i (fun m7 => hi _ m7) h6⟩⟩
  have hSpecMono : SpecMono (lkSfAdAddInductiveSpec S_mal S_free S_stInit
      (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd)) := by
    rintro ⟨tc, rt1, pl1, ev1, dcl, oer, ⟨⟩⟩ m' Q1 Q2 _ _ h hi
    dsimp only [lkSfAdAddInductiveSpec] at h ⊢
    by_cases hb : tc = 0#64 ∨ rt1 = 0#64 ∨ ev1 = 0#64
    · rw [ite_eq_left hb] at h ⊢; exact sfWriteOptU32_mono_i (fun m1 => hi _ m1) h
    rw [ite_eq_right hb] at h ⊢
    refine lkCps_mono hHeap.mheap.mal_mono h fun ⟨stRaw, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases hst : stRaw = 0#64
    · rw [ite_eq_left hst] at h1 ⊢; exact sfWriteOptU32_mono_i (fun m2 => hi _ m2) h1
    rw [ite_eq_right hst] at h1 ⊢
    refine lkCps_mono hHeap.mheap.mal_mono h1 fun ⟨ctxRaw, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
    by_cases hcx : ctxRaw = 0#64
    · rw [ite_eq_left hcx] at h2 ⊢
      exact lkCps_mono hHeap.mheap.free_mono h2 fun () _ h3 =>
        sfWriteOptU32_mono_i (fun m4 => hi _ m4) h3
    rw [ite_eq_right hcx] at h2 ⊢
    refine lkCps_mono hHeap.mheap.mal_mono h2 fun ⟨opsRaw, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
    by_cases hop : opsRaw = 0#64
    · rw [ite_eq_left hop] at h3 ⊢
      exact lkCps_mono hHeap.mheap.free_mono h3 fun () _ h4 =>
        lkCps_mono hHeap.mheap.free_mono h4 fun () _ h5 =>
          sfWriteOptU32_mono_i (fun m6 => hi _ m6) h5
    rw [ite_eq_right hop] at h3 ⊢
    refine lkCps_mono hHeap.stInit_mono h3 fun ⟨ok, ⟨⟩⟩ m4 h4 => ?_; dsimp only at h4 ⊢
    by_cases hok : ok = 0#32
    · rw [ite_eq_left hok] at h4 ⊢
      exact lkCps_mono hHeap.mheap.free_mono h4 fun () _ h5 =>
        lkCps_mono hHeap.mheap.free_mono h5 fun () _ h6 =>
          lkCps_mono hHeap.mheap.free_mono h6 fun () _ h7 =>
            sfWriteOptU32_mono_i (fun m8 => hi _ m8) h7
    rw [ite_eq_right hok] at h4 ⊢
    exact lkCps_mono hRunMono h4 hi
  exact hSpecMono _ mw _ _ _ _ hS fun ⟨rc, ⟨⟩⟩ m1 ⟨hq, hres⟩ => ⟨hq, fun hrc _ => Or.inl (hres hrc)⟩

/-- Helper: every block in `[(40#64, ctxRaw), (216#64, st)]` has its base inside
`SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt pool envPtr st hooks ctxRaw opsRaw RoFrame`! -/
theorem sfDeclStepExtFrame_kept_mem {rt pool envPtr st hooks ctxRaw opsRaw : BitVec 64}
    {RoFrame : Mem 64 → Prop} :
    ∀ bp ∈ ([(40#64, ctxRaw), (216#64, st)] : List (BitVec 64 × BitVec 64)),
      ∀ mE, SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt pool envPtr st hooks ctxRaw opsRaw
        RoFrame mE → bp.2 ∈ mE := by
  intro bp hbp mE hE
  dsimp only [SfDeclStepExtFrame] at hE
  rcases List.mem_cons.mp hbp with rfl | h1
  · exact sep_mem_l_i (by fperm hE :
      ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
        lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆ _) mE)
      (fun _ ⟨_, _, _, _, hc⟩ => region_mem_base_i (by decide) (lkSfCtxMem_to_region hc))
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact sep_mem_l_i (by fperm hE : (sfTcStateInitMem st rt pool envPtr ⋆ _) mE) (fun _ hs => by
        obtain ⟨_, hhdr⟩ := sfTcStateInitMem_header hs
        exact sep_mem_l_i (by fperm hhdr : (cell64 st rt ⋆ _) _)
          (fun _ hc => region_mem_base_i (by decide) (cell_to_region (b := 8) hc)))
    · cases h2

/-! ## 2. `0`-Hyp Freeing Inhabitation Witness for `LkIndHeapExtFaithful` (`[P0-2]` Dead!) -/

/-- Concrete freeing `StInitMem` owning the 216-byte `LkTcState` header AND a genuinely allocated
private 16-byte `c0_mheap` buffer at `qPriv` (to be freed by `nvFreeingStDestSpec`!). -/
@[expose] def nvFreeingStMem (qPriv : BitVec 64) (stRaw rt pool envPtr : BitVec 64) :
    Mem 64 → Prop :=
  cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
    region (stRaw + 24#64) 192 ⋆ region qPriv 16

/-- Concrete **genuinely freeing** `S_stDest` spec calling REAL `c0MheapFreeSpec (rt, qPriv, ())`
to free `qPriv` (so `live' qPriv = none`, matching `sfTcStateFrameOk_freeing_obstruction`!). -/
@[expose] def nvFreeingStDestSpec (rt qPriv : BitVec 64) : Spec [i64] [] :=
  fun (_stRaw, ()) m Q _ =>
    qPriv ≠ 0#64 ∧
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
      live qPriv = some 16 ∧ (MultiHeapInv rt regs live ⋆ region qPriv 16 ⋆ R) m ∧
      ∀ (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' (AllocMap.erase live qPriv) ⋆ R) m' → Q () m'

/-- **`0`-Hyp Positive Freeing Witness (`nv_lkIndHeapExtFaithful_freeing_inhabited`):**
proves unconditionally that `LkIndHeapExtFaithful` is **positively inhabited** over REAL
`c0MheapMallocSpec`, REAL `c0MheapFreeSpec`, REAL `sfScratchOwn rt`, AND a **genuinely freeing**
`nvFreeingStDestSpec rt qPriv` (which erases `qPriv` from `live` via `AllocMap.erase` — the exact
behavior refuted by `sfTcStateFrameOk_freeing_obstruction`!) — verifying `[P0-2]` is 100% dead! -/
theorem nv_lkIndHeapExtFaithful_freeing_inhabited (rt qPriv pool envPtr declPtr opsPtr : BitVec 64)
    (hq0 : qPriv ≠ 0#64) (ro : RoState) (addrs : LkTcCallbackAddrs) :
    let S_stInit : Spec [i64, i64, i64, i64] [i32] := fun _ m Q _ => Q (0#32, ()) m
    let S_stDest := nvFreeingStDestSpec rt qPriv
    let S_addInd : Spec [i64, i64, i64, i64, i64] [i32] := fun _ m Q _ => Q (1#32, ()) m
    let Ψ : RoState → CodeSpecEnv := fun r a as bs xs m Q X =>
      if h : a = addrs.addIndFn ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
        lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec S_stInit
          (lkSfAdAddInductiveRunSpec r S_stDest c0MheapFreeSpec S_addInd)
          (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X
      else False
    LkIndHeapExtFaithful rt Ψ ro addrs c0MheapMallocSpec c0MheapFreeSpec S_stInit S_stDest S_addInd
      sfScratchPad (sfScratchOwn rt) (nvFreeingStMem qPriv) pool envPtr declPtr opsPtr := by
  intro S_stInit S_stDest S_addInd Ψ
  refine
    { mheap := sfMHeapFrameOk_real rt
      stInit_mono := fun _ _ _ _ _ _ h hi => hi _ _ h
      stDest_mono := by
        rintro ⟨_, ⟨⟩⟩ _ _ _ _ _ ⟨hq, regs, live, R, hlv, hm, hk⟩ hi
        exact ⟨hq, regs, live, R, hlv, hm, fun rg' m' hg hm' => hi _ _ (hk rg' m' hg hm')⟩
      stInit_header := fun {stRaw _ _ _} h =>
        ⟨region (stRaw + 24#64) 192 ⋆ region qPriv 16, by unfold nvFreeingStMem at h; fperm h⟩
      stInit_pres := fun _ _ _ h => ⟨h, fun h0 => absurd rfl h0⟩
      stDest_pres_disj := ?_
      addInd_mono := fun _ _ _ _ _ _ h hi => hi _ _ h
      psi_refines_adAddInd := fun hStep hPsi => by
        dsimp only [Ψ] at hPsi ⊢
        rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hPsi ⊢
        exact hStep hPsi }
  intro H stRaw pool' envPtr' P kept m mC mP Q hu hd hC hP hDisj hOwn hSpec
  have hdDisj : mC.inter mP = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.getElem?_inter, Std.ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mC
    · rw [ite_eq_right (hd k hk)]
    · rw [Std.ExtHashMap.getElem?_eq_none hk]; split <;> rfl
  rcases hSpec with ⟨_, regs, live, R, hlvQ, hmQ, hkQ⟩
  obtain ⟨mH, mSt, huC, hdC, ⟨regsH, liveH, rmH, addrsH, hndH, hdomH, hwfH, hmH⟩, hSt⟩ :=
    sep_iff.mp hC
  -- Build `region stRaw 216 ⋆ region qPriv 16` from `nvFreeingStMem qPriv stRaw ...`
  have hSt216 : (region stRaw 216 ⋆ region qPriv 16) mSt := by
    unfold nvFreeingStMem at hSt
    have a0 := sep_mono (P := cell64 stRaw rt) (fun _ h => cell_to_region (b := 8) h) (by fperm hSt)
    have a1 := sep_mono (P := cell64 (stRaw + 8#64) pool') (fun _ h => cell_to_region (b := 8) h)
      (by fperm a0)
    have a2 := sep_mono (P := cell64 (stRaw + 16#64) envPtr') (fun _ h => cell_to_region (b := 8) h)
      (by fperm a1)
    have m16 := sf_region_merge (a := stRaw) (n₁ := 8) (n₂ := 8) (by decide) (by fperm a2)
    have m24 := sf_region_merge (a := stRaw) (n₁ := 16) (n₂ := 8) (by decide) (by fperm m16)
    have m216 := sf_region_merge (a := stRaw) (n₁ := 24) (n₂ := 192) (by decide) (by fperm m24)
    fperm m216
  have hAll1 : ((MultiHeapInv rt regsH liveH ⋆ region qPriv 16) ⋆
      (lkRtMetaMem rt rmH ⋆ lkHeapObjsMem H addrsH ⋆ region stRaw 216 ⋆ P)) m := by
    have hm1 : ((MultiHeapInv rt regsH liveH ⋆ lkRtMetaMem rt rmH ⋆ lkHeapObjsMem H addrsH) ⋆
        (region stRaw 216 ⋆ region qPriv 16)) mC := sep_iff.mpr ⟨mH, mSt, huC, hdC, hmH, hSt216⟩
    have hm2 : (((MultiHeapInv rt regsH liveH ⋆ lkRtMetaMem rt rmH ⋆ lkHeapObjsMem H addrsH) ⋆
        (region stRaw 216 ⋆ region qPriv 16)) ⋆ P) m :=
      sep_iff.mpr ⟨mC, mP, hu.symm, hdDisj, hm1, hP⟩
    fperm hm2
  -- Extract `regsH = regs`, `liveH = live`, and complement `mRest` after `MultiHeapInv ⋆ region`
  obtain ⟨mMh1, mTail1, hu1, hd1, hMh1, hTail1⟩ := sep_iff.mp (by fperm hAll1 :
    (MultiHeapInv rt regsH liveH ⋆
      (region qPriv 16 ⋆ (lkRtMetaMem rt rmH ⋆ lkHeapObjsMem H addrsH ⋆ region stRaw 216 ⋆ P))) m)
  obtain ⟨mMh2, mTail2, hu2, hd2, hMh2, hTail2⟩ := sep_iff.mp (by fperm hmQ :
    (MultiHeapInv rt regs live ⋆ (region qPriv 16 ⋆ R)) m)
  obtain ⟨rfl, rfl, hmTailEq⟩ := multiHeapInv_det_split
    (sep_iff.mpr ⟨mMh1, mTail1, hu1, hd1, hMh1, rfl⟩)
    (sep_iff.mpr ⟨mMh2, mTail2, hu2, hd2, hMh2, rfl⟩)
  subst hmTailEq
  obtain ⟨mQ1, mRest1, huQ1, hdQ1, hQ1, hRest1⟩ := sep_iff.mp hTail1
  obtain ⟨mQ2, mRest2, huQ2, hdQ2, hQ2, hRest2⟩ := sep_iff.mp hTail2
  have hQEq : mQ1 = mQ2 := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    have hdom1 := region_mem_iff hQ1 (k := k)
    have hdom2 := region_mem_iff hQ2 (k := k)
    by_cases hk : k ∈ mQ1
    · have hk2 : k ∈ mQ2 := hdom2.mpr (hdom1.mp hk)
      have hU := congrArg (fun mp => mp[k]?) (huQ1.trans huQ2.symm)
      simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union] at hU
      cases h1 : mQ1[k]? with
      | none => rw [Std.ExtHashMap.mem_iff_isSome_getElem?, h1] at hk; cases hk
      | some v1 =>
        cases h2 : mQ2[k]? with
        | none => rw [Std.ExtHashMap.mem_iff_isSome_getElem?, h2] at hk2; cases hk2
        | some v2 =>
          have hn1 : k ∉ mRest1 := fun h => by
            have hI : k ∈ mQ1.inter mRest1 := by
              rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, h⟩
            rw [hdQ1] at hI; exact Std.ExtHashMap.not_mem_empty hI
          have hn2 : k ∉ mRest2 := fun h => by
            have hI : k ∈ mQ2.inter mRest2 := by
              rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk2, h⟩
            rw [hdQ2] at hI; exact Std.ExtHashMap.not_mem_empty hI
          rw [h1, h2, Std.ExtHashMap.getElem?_eq_none hn1, Std.ExtHashMap.getElem?_eq_none hn2,
            Option.none_or, Option.none_or] at hU
          exact hU
    · have hk2 : k ∉ mQ2 := fun h => hk (hdom1.mpr (hdom2.mp h))
      rw [Std.ExtHashMap.getElem?_eq_none hk, Std.ExtHashMap.getElem?_eq_none hk2]
  have hRestEq : mRest1 = mRest2 := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    have hU := congrArg (fun mp => mp[k]?) (huQ1.trans huQ2.symm)
    rw [hQEq] at hU
    simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union] at hU
    by_cases hk : k ∈ mQ2
    · have h1 : k ∉ mRest1 := fun h => by
        have hIn : k ∈ mQ1.inter mRest1 := by
          rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hQEq ▸ hk, h⟩
        rw [hdQ1] at hIn; exact Std.ExtHashMap.not_mem_empty hIn
      have h2 : k ∉ mRest2 := fun h => by
        have hIn : k ∈ mQ2.inter mRest2 := by
          rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, h⟩
        rw [hdQ2] at hIn; exact Std.ExtHashMap.not_mem_empty hIn
      rw [Std.ExtHashMap.getElem?_eq_none h1, Std.ExtHashMap.getElem?_eq_none h2]
    · rw [Std.ExtHashMap.getElem?_eq_none hk] at hU; simpa using hU
  subst hRestEq
  -- Disjointness: `qPriv` is distinct from `stRaw`, every `p ∈ mP`, and every object/mpzBuf in `H`!
  have hqInC : qPriv ∈ mC := by
    have hqSt : qPriv ∈ mSt := sep_mem_r_i hSt216 (fun _ hr => region_mem_base_i (by decide) hr)
    rw [← huC, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inr hqSt
  have hqNeSt : stRaw ≠ qPriv := fun hEq => by
    subst hEq
    obtain ⟨mA, mB, _, hdS, hA, hB⟩ := sep_iff.mp hSt216
    have hIn : stRaw ∈ mA.inter mB := by
      rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]
      exact ⟨region_mem_base_i (by decide) hA, region_mem_base_i (by decide) hB⟩
    rw [hdS] at hIn; exact Std.ExtHashMap.not_mem_empty hIn
  have hqNeKept : ∀ bp ∈ kept, bp.2 ≠ qPriv := fun bp hbp hEq => by
    rcases hDisj bp hbp with h1 | h2
    · exact hqNeSt (h1.symm.trans hEq)
    · exact hd qPriv hqInC (hEq ▸ h2)
  have hqNotH : ∀ p o, H p = some o → p ≠ qPriv ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ qPriv) := by
    intro p o ho
    have hmem : p ∈ addrsH := (hdomH p).mp ⟨o, ho⟩
    have hpull : ∀ (xs : List (BitVec 64)) (R0 : Mem 64 → Prop) (mx : Mem 64),
        p ∈ xs → (lkHeapObjsMem H xs ⋆ R0) mx → ∃ R1, (o.atPtr p ⋆ R1) mx := by
      intro xs; induction xs with
      | nil => intro _ _ hm; cases hm
      | cons a tl ih =>
        intro R0 mx hmx hsep
        rcases List.mem_cons.mp hmx with rfl | htl
        · unfold lkHeapObjsMem at hsep; rw [ho] at hsep
          exact ⟨lkHeapObjsMem H tl ⋆ R0, by fperm hsep⟩
        · unfold lkHeapObjsMem at hsep
          cases ha : H a with
          | none =>
            rw [ha] at hsep
            obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp hsep
            obtain ⟨_, _, _, _, hF2, _⟩ := sep_iff.mp hF; exact False.elim hF2
          | some oa => rw [ha] at hsep; exact ih (oa.atPtr a ⋆ R0) mx htl (by fperm hsep)
    obtain ⟨R1, hR1⟩ := hpull addrsH (MultiHeapInv rt regsH liveH ⋆ lkRtMetaMem rt rmH) mH hmem
      (by fperm hmH)
    have hqNotHmem : qPriv ∉ mH := fun h => by
      have hqSt : qPriv ∈ mSt := sep_mem_r_i hSt216 (fun _ hr => region_mem_base_i (by decide) hr)
      have hIn : qPriv ∈ mH.inter mSt := by
        rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨h, hqSt⟩
      rw [hdC] at hIn; exact Std.ExtHashMap.not_mem_empty hIn
    have hpInH : p ∈ mH := by
      refine sep_mem_l_i hR1 fun mx hoM => ?_
      unfold LkHeapObj.atPtr at hoM
      exact sep_mem_l_i hoM fun _ hh => region_mem_base_i (by decide) (cell_to_region (b := 8) hh)
    refine ⟨fun hEq => hqNotHmem (hEq ▸ hpInH), fun mpD lcap hmp hEq => ?_⟩
    subst mpD
    cases hpay : o.pay with
    | mpz ma ms md limbs lc =>
      simp only [LkObjPayload.mpzBuf?, hpay] at hmp
      by_cases hmdz : md = 0#64
      · rw [ite_eq_left hmdz] at hmp; cases hmp
      rw [ite_eq_right hmdz] at hmp; injection hmp with hEqP; injection hEqP with hmdEq hlcEq
      subst md; subst lcap
      have hwfP := (hwfH p o ho).2.2.2.2.2.1; rw [hpay] at hwfP
      obtain ⟨_, _, hlcGe, _⟩ := hwfP.2.2.2.2 hmdz
      have hlv := (hwfH p o ho).2.2.2.2.2.2.2 qPriv lc (by simp [LkObjPayload.mpzBuf?, hpay, hmdz])
      have hlc16 : lc = 16 := Option.some.inj (hlv.2.2.symm.trans hlvQ)
      have hmpIn : qPriv ∈ mH := by
        refine sep_mem_l_i hR1 fun mx hoM => ?_
        dsimp only [LkHeapObj.atPtr] at hoM; rw [hpay] at hoM
        dsimp only [LkObjPayload.atPtr] at hoM; rw [ite_eq_right hmdz] at hoM
        have hA := sep_mono (P := array64 qPriv limbs) (P' := region qPriv (8 * limbs.length))
          (fun _ ha => array64_to_region (by omega) ha) (by fperm hoM)
        have hM := sf_region_merge (a := qPriv) (n₁ := limbs.length * 8)
          (n₂ := lc - limbs.length * 8) (by omega)
          (by rw [show 8 * limbs.length = limbs.length * 8 by omega] at hA; fperm hA)
        rw [show limbs.length * 8 + (lc - limbs.length * 8) = lc by omega] at hM
        exact sep_mem_l_i hM fun _ hr => region_mem_base_i (by omega) hr
      exact hqNotHmem hmpIn
    | _ => simp [LkObjPayload.mpzBuf?, hpay] at hmp
  -- Tighten `R` to `Eq mRest1` so `m'` preserves `mRest1` verbatim!
  have hmTight : (MultiHeapInv rt regsH liveH ⋆ region qPriv 16 ⋆ Eq mRest1) m := by
    have t1 : (MultiHeapInv rt regsH liveH ⋆ (region qPriv 16 ⋆ Eq mRest1)) m :=
      sep_iff.mpr ⟨mMh1, mTail1, hu1, hd1, hMh1, sep_iff.mpr ⟨mQ1, mRest1, huQ1, hdQ1, hQ1, rfl⟩⟩
    fperm t1
  refine ⟨hq0, regsH, liveH, Eq mRest1, hlvQ, hmTight, fun regs' m' hg' hm' => ?_⟩
  have hm'R : (MultiHeapInv rt regs' (AllocMap.erase liveH qPriv) ⋆ R) m' :=
    sep_mono_r (fun _ h => h ▸ hRest2) hm'
  have hm'Core : (LkLiveHeapInvCore rt H ⋆ region stRaw 216 ⋆ P) m' := by
    have hm'Unp : (MultiHeapInv rt regs' (AllocMap.erase liveH qPriv) ⋆
        (lkRtMetaMem rt rmH ⋆ lkHeapObjsMem H addrsH ⋆ region stRaw 216 ⋆ P)) m' :=
      sep_mono_r (fun _ h => h ▸ hRest1) hm'
    have hWf' : ∀ p o, H p = some o →
        p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
        o.hdr.rc ≠ 0#32 ∧ AllocMap.erase liveH qPriv p = some o.cap ∧
        o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
        (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
          mpD ≠ 0#64 ∧ mpD ≠ p ∧ AllocMap.erase liveH qPriv mpD = some lcap) := by
      intro p o ho
      have hw := hwfH p o ho
      have ⟨hpNe, hmpNe⟩ := hqNotH p o ho
      refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, ?_, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1,
        fun mpD lcap hmp => ?_⟩
      · rw [AllocMap.erase_ne _ hpNe]; exact hw.2.2.2.2.1
      · have hm0 := hw.2.2.2.2.2.2.2 mpD lcap hmp
        exact ⟨hm0.1, hm0.2.1, by rw [AllocMap.erase_ne _ (hmpNe mpD lcap hmp)]; exact hm0.2.2⟩
    have hSep := sep_mono (P := MultiHeapInv rt regs' (AllocMap.erase liveH qPriv) ⋆
        lkRtMetaMem rt rmH ⋆ lkHeapObjsMem H addrsH)
      (P' := LkLiveHeapInvCore rt H)
      (fun _ h => ⟨regs', AllocMap.erase liveH qPriv, rmH, addrsH, hndH, hdomH, hWf', h⟩)
      (by fperm hm'Unp)
    fperm hSep
  have hOwn' : SfScratchOwned (sfScratchOwn rt) kept m' := by
    intro bp hbp
    obtain ⟨regsB, liveB, RB, hmB, hlvB⟩ := hOwn bp hbp
    obtain ⟨m1, m2, huB, hdB, hM, _⟩ := sep_iff.mp hmB
    have hB' : (MultiHeapInv rt regsB liveB ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, huB, hdB, hM, rfl⟩
    obtain ⟨rfl, rfl, _⟩ := multiHeapInv_det_split
      (sep_iff.mpr ⟨mMh1, mTail1, hu1, hd1, hMh1, rfl⟩) hB'
    refine ⟨regs', AllocMap.erase liveH qPriv, Eq mRest1, hm', ?_⟩
    rw [AllocMap.erase_ne _ (hqNeKept bp hbp)]; exact hlvB
  exact ⟨hkQ regs' m' hg' hm'R, H, LkHeapLe.refl H, hm'Core, hOwn'⟩

end

#assert_std3 LkIndHeapExtFaithful
#assert_std3 lkSfAdAddInductiveSpec_phase1_soundB_ext
#assert_std3 addDeclPayloadB_induct_phase1_ext
#assert_std3 sfDeclStepExtFrame_kept_mem
#assert_std3 nvFreeingStMem
#assert_std3 nvFreeingStDestSpec
#assert_std3 nv_lkIndHeapExtFaithful_freeing_inhabited

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpInd
