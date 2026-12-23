/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` TC Adapters, Local-Decl, Add-Const, & Destroy (`13..20/32`)
(`SingleFile/UnivV2SimpleIndSafeTcAdapters`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) memory-safety verification for:
- All `5` Pass-1 Plain TC adapters (`lk_v2_ind_tc_{whnf,infer,check,ensure_sort,is_def_eq}`);
- `lk_v2_ind_mk_local_for`;
- `lk_v2_ind_add_const`;
- `lk_v2_ind_destroy` (including full rollback `lk_env_erase` loop + `0`-leak `4952` B teardown!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open Kernel SimpleInductV2 Wp FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec
  lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeTcAdapters leaked arch imports: {arch.toList}"

public section

/-! ## 1. Shared TC-Adapter Slice Predicate & Preservation Lemmas -/

/-- Outer caller-owned memory inside `v2IndTcSliceMem` (everything outside `td.mem`/`envData.mem`).
-/
@[expose] def v2IndTcOuterMem (st rt pool envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
    (F : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr ⋆
  sfLocalCtxMem (st + 168#64) lh ln pool ⋆
  sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F

/-- Exact slice of `LkSimpleIndSt` + `(td, envData)` touched by all `5` `lk_v2_ind_tc_*` adapters.
-/
@[expose] def v2IndTcSliceMem (st rt pool envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
    (H : LkHeapMap) (ext : AllocMap) (envData : LkDecodeEnvData) (td : LkDecodeTcStateData)
    (F : Mem 64 → Prop) : Mem 64 → Prop :=
  v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr F ⋆
  td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw

/-- Shared precondition of all `5` `lk_v2_ind_tc_*` adapters (`M = 0`, `fuel = 128`, `0` leaks!). -/
@[expose] def v2IndTcPre (st rt pool envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
    (H : LkHeapMap) (ext : AllocMap) (envData : LkDecodeEnvData) (td : LkDecodeTcStateData)
    (lctxNodes : List (BitVec 64)) (rest : Bag) (F : Mem 64 → Prop) (m : Mem 64) : Prop :=
  rt ≠ 0#64 ∧ st + 4912#64 ≠ 0#64 ∧ st + 168#64 ≠ 0#64 ∧
  sfSafeEnvInv (H, ext) envRaw envData ∧ sfSafeTcInv (H, ext) stRaw envRaw td ∧
  v2EnvRecArityOk (H, ext) envData ∧ td.ngIdx.toNat ≤ 0xFFFFFFFF ∧
  LiveLctxChainMemSafe H lctxNodes lh ∧
  v2HeapInv H (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) ∧
  v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
    (v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr F) ∧
  LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr H ext envData td F) ∧
  (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
   v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr H ext envData td F) m

/-- Shared postcondition of all `5` `lk_v2_ind_tc_*` adapters (`r = 0#64` for error or `is_def_eq`,
or owned `r ≠ 0#64` in `rcAdd1`). -/
@[expose] def v2IndTcPost (st rt pool envRaw stRaw lh ln r : BitVec 64) (tmpErr' : BitVec 32)
    (H H' : LkHeapMap) (ext ext' : AllocMap) (envData : LkDecodeEnvData)
    (td' : LkDecodeTcStateData) (lctxNodes : List (BitVec 64)) (rest : Bag)
    (F : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  LkDecodePreservesReach (H, ext) (H', ext') (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
    (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
      ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr' F mF → q ∈ mF) ∧
  sfSafeEnvInv (H', ext') envRaw envData ∧ sfSafeTcInv (H', ext') stRaw envRaw td' ∧
  v2EnvRecArityOk (H', ext') envData ∧ td'.ngIdx.toNat ≤ 0xFFFFFFFF ∧
  LiveLctxChainMemSafe H' lctxNodes lh ∧
  v2HeapInv H' (bagAdd (v2BagOfOptPtr r)
    (bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)))) ∧
  v2ExtFramedSplit ext' 0#64 stRaw envRaw envData td'
    (v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr' F) ∧
  LkExtFramed ext' (v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr' H' ext' envData td' F) ∧
  (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
   v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr' H' ext' envData td' F) m'

theorem v2_extFramed_cell32_upd {ext : AllocMap} {a : BitVec 64} {v1 v2 : BitVec 32}
    {F : Mem 64 → Prop} (hFr : LkExtFramed ext (cell (t := i32) a v1 ⋆ F)) :
    LkExtFramed ext (cell (t := i32) a v2 ⋆ F) := by
  intro q c hq m hm
  obtain ⟨m1, mF, hu, hd, hm1, hmF⟩ := sep_iff.mp hm
  have hMemU : ∀ (a b : Mem 64) (k : BitVec 64), k ∈ a.union b ↔ k ∈ a ∨ k ∈ b := by
    intro a b k; simp [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  let m1' : Mem 64 := (Int.toBytes 4 v1.toInt).At a
  have hdom : ∀ k, k ∈ m1' ↔ k ∈ m1 := fun k => by
    have h1 : m1 = (Int.toBytes 4 v2.toInt).At a := hm1.symm
    rw [h1, ExtHashMap.mem_iff_isSome_getElem?, ExtHashMap.mem_iff_isSome_getElem?,
      get?_At _ _ _ (by rw [Int.toBytes_length]; decide),
      get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
    simp only [Option.isSome_iff_exists, List.getElem?_eq_some_iff, Int.toBytes_length]
    exact ⟨fun ⟨_, h, _⟩ => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => ⟨_, h, rfl⟩⟩
  have hd' : m1'.inter mF = ∅ := by
    simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
      ExtHashMap.mem_inter_iff] at hd ⊢
    intro k ⟨hk1, hk2⟩; exact hd k ⟨(hdom k).mp hk1, hk2⟩
  have hqX := hFr q c hq (m1'.union mF) (sep_iff.mpr ⟨m1', mF, rfl, hd', rfl, hmF⟩)
  rw [← hu, hMemU, ← hdom]; exact (hMemU m1' mF q).mp hqX

theorem v2_extFramed_cell64_upd {ext : AllocMap} {a v1 v2 : BitVec 64}
    {F : Mem 64 → Prop} (hFr : LkExtFramed ext (cell64 a v1 ⋆ F)) :
    LkExtFramed ext (cell64 a v2 ⋆ F) := by
  intro q c hq m hm
  obtain ⟨m1, mF, hu, hd, hm1, hmF⟩ := sep_iff.mp hm
  have hMemU : ∀ (a b : Mem 64) (k : BitVec 64), k ∈ a.union b ↔ k ∈ a ∨ k ∈ b := by
    intro a b k; simp [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  let m1' : Mem 64 := (Int.toBytes 8 v1.toInt).At a
  have hdom : ∀ k, k ∈ m1' ↔ k ∈ m1 := fun k => by
    have h1 : m1 = (Int.toBytes 8 v2.toInt).At a := hm1.symm
    rw [h1, ExtHashMap.mem_iff_isSome_getElem?, ExtHashMap.mem_iff_isSome_getElem?,
      get?_At _ _ _ (by rw [Int.toBytes_length]; decide),
      get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
    simp only [Option.isSome_iff_exists, List.getElem?_eq_some_iff, Int.toBytes_length]
    exact ⟨fun ⟨_, h, _⟩ => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => ⟨_, h, rfl⟩⟩
  have hd' : m1'.inter mF = ∅ := by
    simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
      ExtHashMap.mem_inter_iff] at hd ⊢
    intro k ⟨hk1, hk2⟩; exact hd k ⟨(hdom k).mp hk1, hk2⟩
  have hqX := hFr q c hq (m1'.union mF) (sep_iff.mpr ⟨m1', mF, rfl, hd', rfl, hmF⟩)
  rw [← hu, hMemU, ← hdom]; exact (hMemU m1' mF q).mp hqX

private theorem v2_outerMem_cell32_mem {st rt pool envRaw stRaw lh ln : BitVec 64}
    {e1 e2 : BitVec 32} {F : Mem 64 → Prop} {q : BitVec 64}
    (hq : ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln e1 F mF → q ∈ mF) :
    ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln e2 F mF → q ∈ mF := by
  intro mF hmF
  have hFr : LkExtFramed (fun p => if p = q then some 1 else none)
      (cell (t := i32) (st + 164#64) e1 ⋆
        (cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)) := by
    intro p _ hp m1 hm1
    have hpq : p = q := Classical.byContradiction fun hne => by simp [hne] at hp
    subst hpq; exact hq m1 (by unfold v2IndTcOuterMem; fperm hm1)
  exact v2_extFramed_cell32_upd (v2 := e2) hFr q 1 (by simp) mF
    (by unfold v2IndTcOuterMem at hmF; fperm hmF)

private theorem v2_extFramedSplit_outer_upd {ext : AllocMap}
    {tcRaw stRaw envRaw st rt pool lh ln : BitVec 64} {e1 e2 : BitVec 32}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {F : Mem 64 → Prop}
    (h : v2ExtFramedSplit ext tcRaw stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln e1 F)) :
    v2ExtFramedSplit ext tcRaw stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln e2 F) := by
  intro q c hq
  rcases h q c hq with h1 | h2 | h3 | h4 | h5 | h6
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (v2_outerMem_cell32_mem h6)))))

private theorem v2_extFramed_slice_upd {ext : AllocMap}
    {st rt pool envRaw stRaw lh ln : BitVec 64} {e1 e2 : BitVec 32}
    {H : LkHeapMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {F : Mem 64 → Prop}
    (hFr : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln e1 H ext envData td F)) :
    LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln e2 H ext envData td F) := by
  intro q c hq m hm
  have h1 : LkExtFramed ext (cell (t := i32) (st + 164#64) e1 ⋆
      (cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆ F)) :=
    fun p cp hp m1 hm1 => hFr p cp hp m1 (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm1)
  exact v2_extFramed_cell32_upd (v2 := e2) h1 q c hq m
    (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm)

private theorem v2_bagOfEnvSlots_pos {ss : List LkEnvSlot} {s : LkEnvSlot}
    (hm : s ∈ ss) (hst : (s.state &&& 3#64) = 1#64) : 0 < bagOfEnvSlots ss s.cinfo := by
  induction ss with
  | nil => cases hm
  | cons hd tl ih =>
    unfold bagOfEnvSlots
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [ite_eq_left hst]; unfold bagAdd bagSingle; simp only [↓reduceIte]; split <;> omega
    · split
      · unfold bagAdd; have := ih htl; omega
      · exact ih htl

private theorem v2_envRecArityOk_mono {H H' : LkHeapMap} {ext ext' : AllocMap}
    {envRaw : BitVec 64} {envData : LkDecodeEnvData} {R : Bag}
    (hEnv : sfSafeEnvInv (H, ext) envRaw envData)
    (hAr : v2EnvRecArityOk (H, ext) envData) (hwf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag R))) H H') :
    v2EnvRecArityOk (H', ext') envData := by
  intro s rv hmem hst hci'
  by_cases hes : envData.es = 0#64
  · have h0 := (hEnv.2.1 hes).2.2.2.1; rw [h0] at hmem; cases hmem
  · obtain ⟨_, ci0, _, _, hci0, _⟩ := (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 s hmem hst
    have hbagPos : 0 < envData.bag s.cinfo := v2_bagOfEnvSlots_pos hmem hst
    have hRci : HeapReach H (rcSupp (bagAdd envData.bag R)) s.cinfo :=
      TwoZoneReach.root (by unfold rcSupp bagAdd; omega)
    have hci0' : LiveCInfoIn H' s.cinfo ci0 :=
      liveCInfoIn_mono_on hle v2Step hRci hci0
    rcases hci' with ⟨vp', hciC', hrv'⟩
    cases ci0 with
    | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ =>
      rcases hci0' with ⟨_, hciC0, _⟩
      rcases hciC' with ⟨_, _, ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hp1, _⟩⟩
      · rcases hciC0 with ⟨_, _, ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp2, _⟩⟩
        · dsimp only at ho1 ho2; rw [ho1] at ho2; injection ho2 with hoEq; subst hoEq; omega
        · cases hp2
      · cases hp1
    | recInfo rv0 =>
      have hAr0 := hAr s rv0 hmem hst hci0
      rcases hci0' with ⟨vp0, hciC0, hrv0⟩
      rcases hciC' with ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩⟩
      · rcases hciC0 with ⟨_, _, ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩⟩
        · dsimp only at ho1 ho2; rw [ho1] at ho2; injection ho2 with hoEq; subst hoEq
          rw [hp1] at hp2; injection hp2 with hobs _; injection hobs with hvp _; subst hvp
          rcases hrv' with ⟨cv1, a1, np1, ni1, nm1, nmin1, r1, hrc1, _, _, hnp1, hni1, hnm1, hnmin1,
            _⟩
          rcases hrv0 with ⟨cv0, a0, np0, ni0, nm0, nmin0, r0, hrc0, _, _, hnp0, hni0, hnm0, hnmin0,
            _⟩
          rcases hrc1 with ⟨_, _, ⟨ov1, hov1, _, _, hpo1⟩ | ⟨_, hpe, _⟩⟩
          · rcases hrc0 with ⟨_, _, ⟨ov0, hov0, _, _, hpo0⟩ | ⟨_, hpe, _⟩⟩
            · dsimp only at hov1 hov0; rw [hov1] at hov0; injection hov0 with hovEq; subst hovEq
              rw [hpo1] at hpo0; injection hpo0 with hobs' _
              injection hobs' with _ h1; injection h1 with _ h2
              injection h2 with hnpEq h3; injection h3 with hniEq h4
              injection h4 with hnmEq h5; injection h5 with hnminEq _
              subst hnpEq; subst hniEq; subst hnmEq; subst hnminEq
              rw [liveNatIn_func hwf' hnp1 hnp0, liveNatIn_func hwf' hni1 hni0,
                liveNatIn_func hwf' hnm1 hnm0, liveNatIn_func hwf' hnmin1 hnmin0]
              exact hAr0
            · cases hpe
          · cases hpe
        · cases hpe
      · cases hpe

private theorem v2_liveLctxChain_mono_on {H H' : LkHeapMap} {P : BitVec 64 → Prop}
    (hle : LkHeapLeOn P H H') (hcl : HeapClosed H P) :
    ∀ {nodes : List (BitVec 64)} {lh : BitVec 64},
      LiveLctxChainMemSafe H nodes lh → (lh = 1#64 ∨ P lh) →
      LiveLctxChainMemSafe H' nodes lh := by
  intro nodes lh hch hP
  induction hch with
  | nil => exact LiveLctxChainMemSafe.nil
  | @cons p dp np rest fid hnot hc hent hrest ih =>
    have hpP : P p := by
      rcases hP with h1 | hp
      · exfalso; subst h1; exact absurd hc.2.1 (by decide)
      · exact hp
    have hdpP : P dp := hcl p dp hpP (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have hnpP : P np := hcl p np hpP (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have hc' := lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hpP hc
    have hent' : LiveLctxEntryMemSafe H' dp fid := by
      rcases hent with ⟨ip, fp, up, tp, idxN, unN, tyE, bi, hcd, hi, hf, hu, ht⟩ |
        ⟨ip, fp, up, tp, vp, idxN, unN, tyE, vE, hcd, hi, hf, hu, ht, hv⟩
      · refine Or.inl ⟨ip, fp, up, tp, idxN, unN, tyE, bi,
          lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hdpP hcd,
          liveNatIn_mono_on hle (hcl dp ip hdpP (Or.inl ⟨0, [ip, fp, up, tp], _, hcd, by simp⟩)) hi,
          liveNameIn_mono_on hle hcl (hcl dp fp hdpP (Or.inl ⟨0, [ip, fp, up, tp], _, hcd, by
            simp⟩)) hf,
          liveNameIn_mono_on hle hcl (hcl dp up hdpP (Or.inl ⟨0, [ip, fp, up, tp], _, hcd, by
            simp⟩)) hu,
          liveExprIn_mono_on hle hcl (hcl dp tp hdpP (Or.inl ⟨0, [ip, fp, up, tp], _, hcd, by
            simp⟩)) ht⟩
      · refine Or.inr ⟨ip, fp, up, tp, vp, idxN, unN, tyE, vE,
          lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hdpP hcd,
          liveNatIn_mono_on hle (hcl dp ip hdpP (Or.inl ⟨1, [ip, fp, up, tp, vp], _, hcd, by
            simp⟩)) hi,
          liveNameIn_mono_on hle hcl (hcl dp fp hdpP (Or.inl ⟨1, [ip, fp, up, tp, vp], _, hcd, by
            simp⟩)) hf,
          liveNameIn_mono_on hle hcl (hcl dp up hdpP (Or.inl ⟨1, [ip, fp, up, tp, vp], _, hcd, by
            simp⟩)) hu,
          liveExprIn_mono_on hle hcl (hcl dp tp hdpP (Or.inl ⟨1, [ip, fp, up, tp, vp], _, hcd, by
            simp⟩)) ht,
          liveExprIn_mono_on hle hcl (hcl dp vp hdpP (Or.inl ⟨1, [ip, fp, up, tp, vp], _, hcd, by
            simp⟩)) hv⟩
    exact LiveLctxChainMemSafe.cons hnot hc' hent' (ih (Or.inr hnpP))

private theorem v2_exprMap_mem_mono {d : LkDecodeExprMapData} {p : BitVec 64}
    {HA HB : LkHeapMap} {extA extB : AllocMap}
    (hRaw : ∀ c, d.es ≠ 0#64 → extA d.es = some c → extB d.es = some c) {m : Mem 64}
    (h : d.mem (HA, extA) p m) : d.mem (HB, extB) p m := by
  unfold LkDecodeExprMapData.mem at h ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at h ⊢; exact h
  · rw [ite_eq_right hes] at h ⊢
    cases htok : d.tokEs with
    | none => simp only [htok] at h ⊢
    | some c => simp only [htok] at h ⊢; exact ⟨h.1, h.2.1, ⟨hRaw c hes h.2.2.1.1, h.2.2.1.2⟩,
        h.2.2.2⟩

private theorem v2_exprPset_mem_mono {d : LkDecodeExprPsetData} {p : BitVec 64}
    {HA HB : LkHeapMap} {extA extB : AllocMap}
    (hRaw : ∀ c, d.es ≠ 0#64 → extA d.es = some c → extB d.es = some c) {m : Mem 64}
    (h : d.mem (HA, extA) p m) : d.mem (HB, extB) p m := by
  unfold LkDecodeExprPsetData.mem at h ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at h ⊢; exact h
  · rw [ite_eq_right hes] at h ⊢
    cases htok : d.tokEs with
    | none => simp only [htok] at h ⊢
    | some c => simp only [htok] at h ⊢; exact ⟨h.1, h.2.1, ⟨hRaw c hes h.2.2.1.1, h.2.2.1.2⟩,
        h.2.2.2⟩

private theorem v2_td_mem_mono {td : LkDecodeTcStateData} {stRaw rt pool envRaw : BitVec 64}
    {HA HB : LkHeapMap} {extA extB : AllocMap}
    (hRaw : ∀ q c, (q = td.c0.es ∨ q = td.c1.es ∨ q = td.c2.es ∨ q = td.c3.es ∨
      q = td.c4.es ∨ q = td.s0.es ∨ q = td.s1.es) → q ≠ 0#64 → extA q = some c → extB q = some c)
    {m : Mem 64} (h : td.mem (HA, extA) stRaw rt pool envRaw m) :
    td.mem (HB, extB) stRaw rt pool envRaw m := by
  unfold LkDecodeTcStateData.mem at h ⊢
  have h0 := sep_mono (fun _ => v2_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inl rfl) hne hp)) (by fperm h)
  have h1 := sep_mono (fun _ => v2_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inl rfl)) hne hp)) (by fperm h0)
  have h2 := sep_mono (fun _ => v2_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inl rfl))) hne hp)) (by fperm h1)
  have h3 := sep_mono (fun _ => v2_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hne hp)) (by fperm h2)
  have h4 := sep_mono (fun _ => v2_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hne hp)) (by
      fperm h3)
  have h5 := sep_mono (fun _ => v2_exprPset_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hne hp)) (by
      fperm h4)
  have h6 := sep_mono (fun _ => v2_exprPset_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) hne hp)) (by
      fperm h5)
  fperm h6

private theorem v2_env_mem_mono {envData : LkDecodeEnvData} {envRaw : BitVec 64}
    {HA HB : LkHeapMap} {extA extB : AllocMap}
    (hRaw : ∀ c, envData.es ≠ 0#64 → extA envData.es = some c → extB envData.es = some c)
    {m : Mem 64} (h : envData.mem (HA, extA) envRaw m) : envData.mem (HB, extB) envRaw m := by
  unfold LkDecodeEnvData.mem at h ⊢
  by_cases hes : envData.es = 0#64
  · rw [ite_eq_left hes] at h ⊢; exact h
  · rw [ite_eq_right hes] at h ⊢
    cases htok : envData.tokEs with
    | none => simp only [htok] at h ⊢
    | some c => simp only [htok] at h ⊢; exact ⟨h.1, ⟨hRaw c hes h.2.1.1, h.2.1.2⟩, h.2.2⟩

private theorem v2_cell64_mem_base {a v : BitVec 64} {m : Mem 64}
    (hm : cell64 a v m) : a ∈ m := by
  have h1 : m = (Int.toBytes 8 v.toInt).At a := hm.symm
  rw [h1, ExtHashMap.mem_iff_isSome_getElem?,
    get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
  simp [BitVec.sub_self, Int.toBytes_length]

private theorem v2_exprMap_es_mem {d : LkDecodeExprMapData} {st : DecodeSt} {mp : BitVec 64}
    {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem st mp m) : d.es ∈ m := by
  unfold LkDecodeExprMapData.mem at hm; rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => simp only [htok] at hm
  | some allocSz =>
    simp only [htok] at hm; rcases hm with ⟨hslen, hfit, hlive, hsep⟩
    have hsep' : ((lkExprMapSlotsMem d.es d.slots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) allocSz) ⋆
        lkExprMapMem mp d.es d.cap d.len) m := by fperm hsep
    exact sep_mem_of_left hsep' fun mS hS => by
      cases hs : d.slots with
      | nil =>
        have hcap0 : d.cap.toNat = 0 := by rw [← hslen, hs]; rfl
        rw [hs, hcap0] at hS; simp only [lkExprMapSlotsMem, Nat.zero_mul] at hS
        have h16 := hlive.2.2.2.1
        dsimp only [lkDecodeModel, lkDecodeRawSlack] at hS
        simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
        exact region_mem_base (by omega) hS
      | cons s tl =>
        rw [hs] at hS
        exact sep_mem_of_left (P := cell64 d.es s.key)
          (by unfold lkExprMapSlotsMem LkExprMapSlot.atPtr at hS; fperm hS)
          fun _ => v2_cell64_mem_base

private theorem v2_exprPset_es_mem {d : LkDecodeExprPsetData} {st : DecodeSt} {sp : BitVec 64}
    {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem st sp m) : d.es ∈ m := by
  unfold LkDecodeExprPsetData.mem at hm; rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => simp only [htok] at hm
  | some allocSz =>
    simp only [htok] at hm; rcases hm with ⟨hslen, hfit, hlive, hsep⟩
    have hsep' : ((lkExprPsetSlotsMem d.es d.slots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆
        lkExprPsetMem sp d.es d.cap d.len) m := by fperm hsep
    exact sep_mem_of_left hsep' fun mS hS => by
      cases hs : d.slots with
      | nil =>
        have hcap0 : d.cap.toNat = 0 := by rw [← hslen, hs]; rfl
        rw [hs, hcap0] at hS; simp only [lkExprPsetSlotsMem, Nat.zero_mul] at hS
        have h16 := hlive.2.2.2.1
        dsimp only [lkDecodeModel, lkDecodeRawSlack] at hS
        simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
        exact region_mem_base (by omega) hS
      | cons s tl =>
        rw [hs] at hS
        exact sep_mem_of_left (P := cell64 d.es s.a)
          (by unfold lkExprPsetSlotsMem LkExprPsetSlot.atPtr at hS; fperm hS)
          fun _ => v2_cell64_mem_base

private theorem v2_env_es_mem {d : LkDecodeEnvData} {st : DecodeSt} {envRaw : BitVec 64}
    {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem st envRaw m) : d.es ∈ m := by
  unfold LkDecodeEnvData.mem at hm; rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => simp only [htok] at hm
  | some allocSz =>
    simp only [htok] at hm; rcases hm with ⟨hslen, hlive, hsep⟩
    have hsep' : ((lkEnvSlots d.es d.slots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆
        lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen) m := by
      fperm hsep
    exact sep_mem_of_left hsep' fun mS hS => by
      cases hs : d.slots with
      | nil =>
        have hcap0 : d.cap.toNat = 0 := by rw [← hslen, hs]; rfl
        rw [hs, hcap0] at hS; simp only [lkEnvSlots, Nat.zero_mul] at hS
        have h16 := hlive.2.2.2.1
        dsimp only [lkDecodeModel, lkDecodeRawSlack] at hS
        simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
        exact region_mem_base (by omega) hS
      | cons s tl =>
        rw [hs] at hS
        exact sep_mem_of_left (P := cell64 d.es s.name)
          (by unfold lkEnvSlots LkEnvSlot.atPtr at hS; fperm hS)
          fun _ => v2_cell64_mem_base

private theorem v2_env_base_mem {d : LkDecodeEnvData} {st : DecodeSt} {envRaw : BitVec 64}
    {m : Mem 64} (hm : d.mem st envRaw m) : envRaw ∈ m := by
  unfold LkDecodeEnvData.mem at hm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm
    have h1 := hm.2.2; unfold lkEnvFullMem lkEnvStructMem at h1
    exact sep_mem_of_left (by fperm h1 : (cell64 envRaw 0#64 ⋆ _) m) fun _ => v2_cell64_mem_base
  · rw [ite_eq_right hes] at hm
    cases htok : d.tokEs with
    | none => simp only [htok] at hm
    | some allocSz =>
      simp only [htok] at hm
      have h1 := hm.2.2; unfold lkEnvFullMem lkEnvStructMem at h1
      exact sep_mem_of_left (by fperm h1 : (cell64 envRaw d.es ⋆ _) m) fun _ => v2_cell64_mem_base

theorem v2_cacheBufs_mem_td {td : LkDecodeTcStateData} {st : DecodeSt}
    {stRaw rt pool envRaw q : BitVec 64} {c : Nat} {m : Mem 64}
    (hq : v2TcCacheBufs td q = some c) (hm : td.mem st stRaw rt pool envRaw m) : q ∈ m := by
  have hIns : ∀ (a : AllocMap) (es : BitVec 64) (tok : Option Nat),
      (if es = 0#64 then a else match tok with | some k => AllocMap.insert a es k | none => a) q =
        some c → (es ≠ 0#64 ∧ q = es) ∨ a q = some c := by
    intro a es tok h
    by_cases h0 : es = 0#64
    · rw [ite_eq_left h0] at h; exact Or.inr h
    · rw [ite_eq_right h0] at h
      cases tok with
      | none => exact Or.inr h
      | some k =>
        by_cases hqe : q = es
        · exact Or.inl ⟨h0, hqe⟩
        · simp only [AllocMap.insert, hqe, ↓reduceIte] at h; exact Or.inr h
  unfold v2TcCacheBufs at hq
  unfold LkDecodeTcStateData.mem at hm
  rcases hIns _ _ _ hq with ⟨h0, rfl⟩ | h1
  · exact sep_mem_of_left (by fperm hm : (td.s1.mem st (stRaw + 184#64) ⋆ _) m)
      (fun _ => v2_exprPset_es_mem h0)
  rcases hIns _ _ _ h1 with ⟨h0, rfl⟩ | h2
  · exact sep_mem_of_left (by fperm hm : (td.s0.mem st (stRaw + 160#64) ⋆ _) m)
      (fun _ => v2_exprPset_es_mem h0)
  rcases hIns _ _ _ h2 with ⟨h0, rfl⟩ | h3
  · exact sep_mem_of_left (by fperm hm : (td.c4.mem st (stRaw + 136#64) ⋆ _) m)
      (fun _ => v2_exprMap_es_mem h0)
  rcases hIns _ _ _ h3 with ⟨h0, rfl⟩ | h4
  · exact sep_mem_of_left (by fperm hm : (td.c3.mem st (stRaw + 112#64) ⋆ _) m)
      (fun _ => v2_exprMap_es_mem h0)
  rcases hIns _ _ _ h4 with ⟨h0, rfl⟩ | h5
  · exact sep_mem_of_left (by fperm hm : (td.c2.mem st (stRaw + 88#64) ⋆ _) m)
      (fun _ => v2_exprMap_es_mem h0)
  rcases hIns _ _ _ h5 with ⟨h0, rfl⟩ | h6
  · exact sep_mem_of_left (by fperm hm : (td.c1.mem st (stRaw + 64#64) ⋆ _) m)
      (fun _ => v2_exprMap_es_mem h0)
  rcases hIns _ _ _ h6 with ⟨h0, rfl⟩ | h7
  · exact sep_mem_of_left (by fperm hm : (td.c0.mem st (stRaw + 40#64) ⋆ _) m)
      (fun _ => v2_exprMap_es_mem h0)
  simp [AllocMap.empty] at h7

/-- Construct `LkExtFramed ext (td.mem ⋆ envData.mem ⋆ F)` directly from `v2ExtFramedSplit`. -/
theorem v2ExtFramed_of_split {ext : AllocMap} {stRaw rt pool envRaw : BitVec 64}
    {H : LkHeapMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {F : Mem 64 → Prop}
    (hSplit : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td F) :
    LkExtFramed ext (td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆ F) := by
  intro q c hq mx hmx
  rcases hSplit q c hq with ⟨h0, _⟩ | hEq | hEq | ⟨hne, hEq⟩ | hbuf | hF
  · exact absurd rfl h0
  · subst hEq
    exact sep_mem_of_left (P := cell64 q rt)
      (by unfold LkDecodeTcStateData.mem at hmx; fperm hmx) (fun _ => v2_cell64_mem_base)
  · subst hEq
    exact sep_mem_of_left (P := envData.mem (H, ext) q)
      (by fperm hmx) (fun _ => v2_env_base_mem)
  · subst hEq
    exact sep_mem_of_left (P := envData.mem (H, ext) envRaw)
      (by fperm hmx) (fun _ => v2_env_es_mem hne)
  · exact sep_mem_of_left (P := td.mem (H, ext) stRaw rt pool envRaw)
      (by fperm hmx) (fun _ => v2_cacheBufs_mem_td hbuf)
  · exact sep_mem_of_left (P := F) (by fperm hmx) hF

/-- Construct `v2EnvExtSplit ext envRaw envData (F ⋆ td.mem)` directly from `v2ExtFramedSplit`. -/
theorem v2EnvExtSplit_of_framedSplit {ext : AllocMap} {stRaw rt pool envRaw : BitVec 64}
    {H : LkHeapMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {F : Mem 64 → Prop}
    (hSplit : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td F) :
    v2EnvExtSplit ext envRaw envData (F ⋆ td.mem (H, ext) stRaw rt pool envRaw) := by
  intro q c hq
  rcases hSplit q c hq with ⟨h0, _⟩ | rfl | rfl | hEs | hbuf | hF
  · exact absurd rfl h0
  · exact Or.inr (Or.inr fun _ hmx =>
      sep_mem_of_left (by fperm hmx : (td.mem (H, ext) q rt pool envRaw ⋆ F) _) fun _ ht => by
        unfold LkDecodeTcStateData.mem at ht
        exact sep_mem_of_left ht fun _ h => sep_mem_of_left h fun _ h =>
          sep_mem_of_left h fun _ h => sep_mem_of_left h fun _ h =>
          sep_mem_of_left h fun _ h => sep_mem_of_left h fun _ h =>
          sep_mem_of_left h fun _ h => sep_mem_of_left h fun _ h =>
          sep_mem_of_left h fun _ h => sep_mem_of_left h fun _ h =>
          sep_mem_of_left h fun _ => v2_cell64_mem_base)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hEs)
  · exact Or.inr (Or.inr fun _ hmx => sep_mem_of_left
      (by fperm hmx : (td.mem (H, ext) stRaw rt pool envRaw ⋆ F) _)
      (fun _ => v2_cacheBufs_mem_td hbuf))
  · exact Or.inr (Or.inr fun _ hmx => sep_mem_of_left hmx hF)

private theorem v2_ind_sync_ctx_env_step {rt pool envRaw stRaw : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {R : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hEnv : sfSafeEnvInv (H, ext) envRaw envData) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hAr : v2EnvRecArityOk (H, ext) envData) (hNg : td.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hInv : v2HeapInv H (bagAdd td.bag (bagAdd envData.bag R)))
    (hFr : LkExtFramed ext (td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
           td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆ F) m)
    (hQ : ∀ (H' : LkHeapMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag R))) H H' →
      v2TcCacheBufs td' = v2TcCacheBufs td → td'.ngIdx.toNat ≤ 0xFFFFFFFF →
      td'.envVer = lkTcEnvVerTag envRaw envData.ver →
      sfSafeEnvInv (H', ext) envRaw envData → sfSafeTcInv (H', ext) stRaw envRaw td' →
      v2EnvRecArityOk (H', ext) envData →
      v2HeapInv H' (bagAdd td'.bag (bagAdd envData.bag R)) →
      LkExtFramed ext (td'.mem (H', ext) stRaw rt pool envRaw ⋆ envData.mem (H', ext) envRaw ⋆ F) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       td'.mem (H', ext) stRaw rt pool envRaw ⋆ envData.mem (H', ext) envRaw ⋆ F) m' →
      Q () m') :
    lkSfSyncCtxEnvSpec v2TcClearCachesSpec (stRaw, envRaw, ()) m Q (fun _ _ _ _ => False) := by
  have hEnvSep : ∃ Re, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (stRaw + 208#64) td.envVer ⋆
      cell64 (envRaw + 40#64) envData.ver ⋆ Re) m := by
    obtain ⟨mT, mER, hu1, hd1, hTm, hER⟩ := sep_iff.mp (by fperm hm :
      (td.mem (H, ext) stRaw rt pool envRaw ⋆ (envData.mem (H, ext) envRaw ⋆ _)) m)
    obtain ⟨mE, mR, hu2, hd2, hEm, _⟩ := sep_iff.mp hER
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : envData.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
        sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
      unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hEm
      have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
        sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
      unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
  obtain ⟨Re, hRe⟩ := hEnvSep
  have hMixEq : lkSfMixEnvVer envRaw envData.ver = lkTcEnvVerTag envRaw envData.ver := rfl
  refine ⟨envRaw, td.envVer, envData.ver, Re, by rw [ite_eq_right hEnv.1]; exact hRe, ?_⟩
  dsimp only; rw [hMixEq, ite_eq_right (fun h : envRaw ≠ envRaw => h rfl)]
  by_cases hv : td.envVer ≠ lkTcEnvVerTag envRaw envData.ver
  · rw [ite_eq_left hv]
    refine ⟨rt, pool, envRaw, H, ext, bagAdd envData.bag R, td, envData.mem (H, ext) envRaw ⋆ F,
      hTc, hInv, by intro q c hq m1 hm1; exact hFr q c hq m1 (by fperm hm1), by fperm hm,
      fun H1 td1 m1 hle1 _ hBuf1 hNg1 hVer1 ⟨hTc1, hInv1, hFr1⟩ hm1 => ?_⟩
    have hEnvM1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        td1.mem (H1, ext) stRaw rt pool envRaw ⋆ envData.mem (H1, ext) envRaw ⋆ F) m1 := by
      have h1 := sep_mono (fun _ => v2_env_mem_mono (HA := H) (HB := H1) (fun _ _ hp => hp)) (by
        fperm hm1)
      fperm h1
    have hEnv1 : sfSafeEnvInv (H1, ext) envRaw envData :=
      sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
        (lkDecodePreservesOn_of_heapLeOn
          (hle1.anti fun p hp => heapReach_mono_roots
            (fun q hq => by unfold rcSupp at hq ⊢; unfold bagAdd; omega) hp)
          (fun _ _ _ h => h)) hInv1.1.1
    have hAr1 : v2EnvRecArityOk (H1, ext) envData := v2_envRecArityOk_mono hEnv hAr hInv1.1.1 hle1
    refine ⟨td1.envVer, _, by unfold LkDecodeTcStateData.mem at hEnvM1; fperm hEnvM1,
      fun m2 hm2 => ?_⟩
    let td2 : LkDecodeTcStateData := { td1 with envVer := lkTcEnvVerTag envRaw envData.ver }
    have hFr2 : LkExtFramed ext (td2.mem (H1, ext) stRaw rt pool envRaw ⋆
        envData.mem (H1, ext) envRaw ⋆ F) := by
      intro q c hq mx hmx
      have h1 : LkExtFramed ext (cell64 (stRaw + 208#64) td1.envVer ⋆
          (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
           TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
           td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
           td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
           td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
           td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆ envData.mem (H1, ext) envRaw ⋆ F)) := by
        intro p cp hp m0 hm0
        have hm0' := sep_mono (fun _ => v2_env_mem_mono (HA := H1) (HB := H) (fun _ _ h => h)) (by
          fperm hm0)
        exact hFr1 p cp hp m0 (by unfold LkDecodeTcStateData.mem; fperm hm0')
      exact v2_extFramed_cell64_upd (v2 := lkTcEnvVerTag envRaw envData.ver) h1 q c hq mx
        (by unfold LkDecodeTcStateData.mem at hmx; dsimp only [td2] at hmx; fperm hmx)
    exact hQ H1 td2 m2 hle1 hBuf1 (by rw [hNg1]; exact hNg) rfl hEnv1 hTc1 hAr1 hInv1 hFr2
      (by unfold LkDecodeTcStateData.mem; dsimp only [td2]; fperm hm2)
  · rw [ite_eq_right hv]
    exact hQ H td m (LkHeapLeOn.refl _ H) rfl hNg (Classical.not_not.mp hv) hEnv hTc hAr hInv hFr hm

private theorem v2_ind_alloc_tc_step {Γ : Env} {st rt pool envRaw stRaw lh ln : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc"
      (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec sfTcInitSpec
        lkIncSpec))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext envData td lctxNodes rest F m)
    (hOom : ∀ (H' : LkHeapMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 0#32 H H' ext ext envData td' lctxNodes
        rest F m' → Q (0#64, ()) m')
    (hOk : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (H' : LkHeapMap) (td' : LkDecodeTcStateData)
        (m' : Mem 64),
      let ext1 := AllocMap.insert ext tcRaw tcCap
      tcRaw ≠ 0#64 → tcRaw + 8#64 ≠ 0#64 → 120 ≤ tcCap → tcRaw.toNat + tcCap < 2 ^ 64 →
      ext tcRaw = none →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)))) H H' →
      sfSafeEnvInv (H', ext1) envRaw envData → sfSafeTcInv (H', ext1) stRaw envRaw td' →
      td'.envVer = lkTcEnvVerTag envRaw envData.ver → v2EnvRecArityOk (H', ext1) envData →
      td'.ngIdx.toNat ≤ 0xFFFFFFFF → LiveLctxChainMemSafe H' lctxNodes lh →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr lh) (bagAdd td'.bag
        (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)))) →
      v2ExtFramedSplit ext1 tcRaw stRaw envRaw envData td'
        (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) →
      LkExtFramed ext1
        (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
           0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
         td'.mem (H', ext1) stRaw rt pool envRaw ⋆ envData.mem (H', ext1) envRaw ⋆
         region (tcRaw + 120#64) (tcCap - 120) ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆
       sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td'.mem (H', ext1) stRaw rt pool envRaw ⋆ envData.mem (H', ext1) envRaw ⋆
       region (tcRaw + 120#64) (tcCap - 120) ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m' →
      Q (tcRaw, ()) m') :
    Γ "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] [i64]
      (st + 4912#64, envRaw, st + 168#64, 1#32, ()) m Q (fun _ _ _ _ => False) := by
  apply hAlloc
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv, hSplit, hFr, hm⟩ := hPre
  dsimp only [lkSfV2AllocTcSpec]; rw [ite_eq_right hCtxNe]
  refine ⟨stRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem sfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right hTc.1]
  refine v2_ind_sync_ctx_env_step hEnv hTc hAr hNg hInv
    (fun q c hq m1 hm1 => hFr q c hq m1 (by unfold v2IndTcSliceMem; fperm hm1))
    (by unfold v2IndTcSliceMem at hm; fperm hm)
    fun H1 td1 m1 hle1 hBuf1 hNg1 hVer1 hEnv1 hTc1 hAr1 hInv1 hFr1 hm1 => ?_
  have hLctx1 : LiveLctxChainMemSafe H1 lctxNodes lh :=
    v2_liveLctxChain_mono_on hle1 v2Step hLctx
      (by by_cases h1 : lh = 1#64
          · exact Or.inl h1
          · right; refine TwoZoneReach.root ?_
            have h0 : lh ≠ 0#64 := by cases hLctx with | nil => decide | cons _ hc _ _ => exact hc.1
            unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right h0];
              simp only [↓reduceIte]; omega)
  have hSplit1 : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td1
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := by
    intro q c hq; rw [hBuf1]; exact hSplit q c hq
  have hFr1S : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln 0#32 H1 ext envData
    td1 F) :=
    fun q c hq m0 hm0 => hFr1 q c hq m0 (by unfold v2IndTcSliceMem at hm0; fperm hm0)
  refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, ?_⟩
  refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun tcRaw m2 hres => ?_
  rcases hres with ⟨rfl, hm2⟩ |
    ⟨tcCap, htcNe, _, hcapGe, _, _, _, htcFit, hextNone, _, hm2⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hOom H1 td1 m2 ⟨⟨lkDecodePreservesOn_of_heapLeOn hle1 (fun _ _ _ h => h), hle1⟩,
      hEnv1, hTc1, hAr1, hNg1, hLctx1, by simpa [v2BagOfOptPtr, bagAdd_empty_left] using hInv1,
      hSplit1, hFr1S, by unfold v2IndTcSliceMem; fperm hm2⟩
  · dsimp only; rw [ite_eq_right htcNe]
    have hcap120 : 120 ≤ tcCap := by simpa using hcapGe
    have htc8Ne : tcRaw + 8#64 ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)] at this
      simp at this
    refine ⟨0#64, 64#64, 128#64, _, by unfold v2IndTcOuterMem sfCtxMem at hm2; fperm hm2, ?_⟩
    have hClampM : v2ClampMaxRd 64#64 = 64#64 := by decide
    have hClampF : v2ClampFuel 128#64 = 128#64 := by decide
    rw [hClampM, hClampF]
    have hsp120 := region_split_at (p := tcRaw) (a := 120) (b := tcCap) hcap120 (by omega)
    rw [hsp120] at hm2
    obtain ⟨st0, lh0, ln0, lp0, ds0, er0, lps0, rd0, mrd0, fuel0, err0, pad0,
      de10, de20, dnm0, hooks0, nms0, hmTc0⟩ :=
      sf_region120_to_tc (by fperm hm2 : (region tcRaw 120 ⋆ _) m2)
    refine ⟨st0, lh0, ln0, lp0, ds0, er0, lps0, rd0, mrd0, fuel0, err0, pad0,
      de10, de20, dnm0, hooks0, nms0, pool, _,
      by unfold LkDecodeTcStateData.mem at hmTc0; fperm hmTc0, fun m3 hm3 => ?_⟩
    dsimp only; rw [ite_eq_right hLctxNe]
    refine ⟨lh, ln, pool, 1#64, 0#64, pool, _,
      by unfold v2IndTcOuterMem sfTcMem at hm3; fperm hm3, ?_⟩
    have hLhLive : LkLiveObjAtH H1 lh := by
      cases hLctx1 with
      | nil => exact Or.inr (Or.inl (by decide))
      | cons _ hc _ _ =>
        rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
        · exact Or.inr (Or.inr ⟨o, ho⟩)
        · cases hp
    have hLhReach : lh = 0#64 ∨ isTaggedScalar lh = true ∨
        HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))))
          lh := by
      cases hLctx1 with
      | nil => exact Or.inr (Or.inl (by decide))
      | cons _ hc _ _ =>
        right; right; refine TwoZoneReach.root ?_
        unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hc.1];
          simp only [↓reduceIte]; omega
    refine v2HeapInv_inc hInv1 hLhLive hLhReach (by fperm hm3) fun m4 hleInc hInv4 hm4 => ?_
    refine ⟨lh, ln, pool, 1#64, 0#64, pool, _,
      by unfold v2IndTcOuterMem sfTcMem at hm4; fperm hm4, fun m5 hm5 => ?_⟩
    let ext1 := AllocMap.insert ext tcRaw tcCap
    let F1 := region (tcRaw + 120#64) (tcCap - 120) ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F
    have hRawMono : ∀ p c, ext p = some c → ext1 p = some c := fun p c hp => by
      have hne : p ≠ tcRaw := fun h => by subst h; rw [hextNone] at hp; cases hp
      simp [ext1, hne, hp]
    have hEnv4 : sfSafeEnvInv (H1.incAtN lh 1, ext1) envRaw envData :=
      sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv1
        (lkDecodePreservesOn_of_heapLeOn (hleInc.anti fun _ _ => trivial) (fun p c _ hp =>
          hRawMono p c hp))
        hInv4.1.1
    have hTc4 : sfSafeTcInv (H1.incAtN lh 1, ext1) stRaw envRaw td1 :=
      sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc1
        (lkDecodePreservesOn_of_heapLeOn (hleInc.anti fun _ _ => trivial) (fun p c _ hp =>
          hRawMono p c hp))
    have hAr4 : v2EnvRecArityOk (H1.incAtN lh 1, ext1) envData :=
      v2_envRecArityOk_mono (R := bagEmpty) hEnv1 hAr1 hInv4.1.1 (hleInc.anti fun _ _ => trivial)
    have hLctx4 : LiveLctxChainMemSafe (H1.incAtN lh 1) lctxNodes lh :=
      v2_liveLctxChain_mono_on (hleInc.anti fun _ _ => trivial) (fun _ _ _ _ =>
        trivial) hLctx1 (Or.inr trivial)
    have hBagEq4 : rcAdd1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) lh
      =
        bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          rest))) := by
      have hne0 : lh ≠ 0#64 := by cases hLctx1 with | nil => decide | cons _ hc _ _ => exact hc.1
      funext q; unfold rcAdd1 bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hne0];
        split <;> omega
    have hSplit4O : v2ExtFramedSplit ext1 tcRaw stRaw envRaw envData td1
        (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) :=
      v2ExtFramedSplit_insert_tc htcNe hSplit1
    have hTdNeTc : ∀ q, (q = td1.c0.es ∨ q = td1.c1.es ∨ q = td1.c2.es ∨ q = td1.c3.es ∨
        q = td1.c4.es ∨ q = td1.s0.es ∨ q = td1.s1.es) → q ≠ 0#64 → q ≠ tcRaw := by
      have hmT : (td1.mem (H1, ext) stRaw rt pool envRaw ⋆
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ envData.mem (H1, ext) envRaw ⋆
           v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m1 := by fperm hm1
      obtain ⟨mT, _, _, _, hTm, _⟩ := sep_iff.mp hmT
      unfold LkDecodeTcStateData.mem at hTm
      have hMapExt : ∀ {d : LkDecodeExprMapData} {p : BitVec 64} {R : Mem 64 → Prop},
          (d.mem (H1, ext) p ⋆ R) mT → d.es ≠ 0#64 → ∃ c, ext d.es = some c := by
        intro d p R hmD hne
        obtain ⟨mD, _, _, _, hDm, _⟩ := sep_iff.mp hmD
        unfold LkDecodeExprMapData.mem at hDm; rw [ite_eq_right hne] at hDm
        cases htok : d.tokEs with
        | none => simp only [htok] at hDm
        | some c => simp only [htok] at hDm; exact ⟨c, hDm.2.2.1.1⟩
      have hPsetExt : ∀ {d : LkDecodeExprPsetData} {p : BitVec 64} {R : Mem 64 → Prop},
          (d.mem (H1, ext) p ⋆ R) mT → d.es ≠ 0#64 → ∃ c, ext d.es = some c := by
        intro d p R hmD hne
        obtain ⟨mD, _, _, _, hDm, _⟩ := sep_iff.mp hmD
        unfold LkDecodeExprPsetData.mem at hDm; rw [ite_eq_right hne] at hDm
        cases htok : d.tokEs with
        | none => simp only [htok] at hDm
        | some c => simp only [htok] at hDm; exact ⟨c, hDm.2.2.1.1⟩
      intro q hq hq0 heq
      have hhas : ∃ c, ext q = some c := by
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hMapExt (by fperm hTm) hq0
        · exact hMapExt (by fperm hTm) hq0
        · exact hMapExt (by fperm hTm) hq0
        · exact hMapExt (by fperm hTm) hq0
        · exact hMapExt (by fperm hTm) hq0
        · exact hPsetExt (by fperm hTm) hq0
        · exact hPsetExt (by fperm hTm) hq0
      rcases hhas with ⟨c, hc⟩; rw [heq, hextNone] at hc; cases hc
    have hEnvNeTc : envData.es ≠ 0#64 → envData.es ≠ tcRaw := fun hne heq => by
      have hmE : (envData.mem (H1, ext) envRaw ⋆
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ td1.mem (H1, ext) stRaw rt pool envRaw ⋆
           v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m1 := by fperm hm1
      obtain ⟨mE, _, _, _, hEm, _⟩ := sep_iff.mp hmE
      unfold LkDecodeEnvData.mem at hEm; rw [ite_eq_right hne] at hEm
      cases htok : envData.tokEs with
      | none => simp only [htok] at hEm
      | some c => simp only [htok] at hEm; have h1 := hEm.2.1.1; dsimp only at h1; rw [heq,
          hextNone] at h1; cases h1
    have hFr4 : LkExtFramed ext1
        (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
           0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
         td1.mem (H1.incAtN lh 1, ext1) stRaw rt pool envRaw ⋆
         envData.mem (H1.incAtN lh 1, ext1) envRaw ⋆ F1) := by
      intro q c hq mx hmx
      by_cases hqt : q = tcRaw
      · subst hqt
        exact sep_mem_of_left (P := cell64 q stRaw)
          (by unfold sfTcMem at hmx; fperm hmx) fun _ => v2_cell64_mem_base
      · simp only [ext1, AllocMap.insert, hqt, ↓reduceIte] at hq
        have hTdBack := sep_mono (fun _ => v2_td_mem_mono (HA := H1.incAtN lh 1) (HB := H1)
          (extA := ext1) (extB := ext) (fun p cp hp hp0 h1 => by
            have hpne := hTdNeTc p hp hp0
            simpa [ext1, AllocMap.insert, hpne] using h1)) (by fperm hmx)
        have hEnvBack := sep_mono (fun _ => v2_env_mem_mono (HA := H1.incAtN lh 1) (HB := H1)
          (extA := ext1) (extB := ext) (fun cp hne h1 => by
            have hpne := hEnvNeTc hne
            simpa [ext1, AllocMap.insert, hpne] using h1)) (by fperm hTdBack)
        have hSl : (v2IndTcSliceMem st rt pool envRaw stRaw lh ln 0#32 H1 ext envData td1 F ⋆
            (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
               0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
             region (tcRaw + 120#64) (tcCap - 120))) mx := by
          unfold v2IndTcSliceMem; dsimp only [F1] at hEnvBack; fperm hEnvBack
        obtain ⟨mS, mO, hu, _, hmS, _⟩ := sep_iff.mp hSl
        rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hFr1S q c hq mS hmS)
    have hMem5 : (LkTwoZoneExtInv rt (H1.incAtN lh 1) LkPersistMap.empty ext1 ⋆
        sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
          0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
        td1.mem (H1.incAtN lh 1, ext1) stRaw rt pool envRaw ⋆
        envData.mem (H1.incAtN lh 1, ext1) envRaw ⋆ F1) m5 := by
      have hm5a : (LkTwoZoneExtInv rt (H1.incAtN lh 1) LkPersistMap.empty ext1 ⋆
          sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
            0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
          td1.mem (H1, ext) stRaw rt pool envRaw ⋆ envData.mem (H1, ext) envRaw ⋆ F1) m5 := by
        dsimp only [F1]
        unfold sfTcMem sfLocalCtxMem at hm5 ⊢
        unfold v2IndTcOuterMem LkDecodeTcStateData.mem sfLocalCtxMem
        fperm hm5
      have h1 := sep_mono
        (fun _ => v2_td_mem_mono (HB := H1.incAtN lh 1) (fun p cp _ _ hp => hRawMono p cp hp))
        (by fperm hm5a)
      have h2 := sep_mono
        (fun _ => v2_env_mem_mono (HB := H1.incAtN lh 1) (fun cp _ hp => hRawMono _ cp hp))
        (by fperm h1)
      fperm h2
    exact hOk tcRaw tcCap (H1.incAtN lh 1) td1 m5 htcNe htc8Ne hcap120 htcFit hextNone
      (lkHeapLeOn_reach_trans hle1 (hleInc.anti fun _ _ => trivial))
      hEnv4 hTc4 hVer1 hAr4 hNg1 hLctx4 (hBagEq4 ▸ hInv4) hSplit4O
      (fun q c hq mx hmx => hFr4 q c hq mx (by dsimp only [F1]; fperm hmx))
      (by dsimp only [F1] at hMem5; fperm hMem5)

private theorem v2_ind_free_tc_step {Γ : Env} {st rt pool envRaw stRaw tcRaw lh ln : BitVec 64}
    {lh' ln' lp' : BitVec 64} {ds' er' : BitVec 32} {lps' rd' mrd' fuel' : BitVec 64}
    {err' pad' : BitVec 32} {de1' de2' dnm' hooks' nms' r : BitVec 64} {tcCap : Nat}
    {H0 H1 H2 : LkHeapMap} {ext0 ext1 ext2 : AllocMap} {envData : LkDecodeEnvData}
    {td2 : LkDecodeTcStateData} {lctxNodes : List (BitVec 64)} {rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hFree : Γ.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec))
    (htcNe : tcRaw ≠ 0#64) (hcap120 : 120 ≤ tcCap) (htcFit : tcRaw.toNat + tcCap < 2 ^ 64)
    (hext0None : ext0 tcRaw = none) (hExt1Eq : ext1 = AllocMap.insert ext0 tcRaw tcCap)
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      rest)))) H0 H1)
    (hPres12 : LkDecodePreservesReach (H1, ext1) (H2, ext2)
      (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
      (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF))
    (hSplit2 : v2ExtFramedSplit ext2 tcRaw stRaw envRaw envData td2
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F))
    (hEnv2 : sfSafeEnvInv (H2, ext2) envRaw envData) (hTc2 : sfSafeTcInv (H2,
      ext2) stRaw envRaw td2)
    (hAr2 : v2EnvRecArityOk (H2, ext2) envData) (hNg2 : td2.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hLctx0 : LiveLctxChainMemSafe H0 lctxNodes lh)
    (hInv2 : v2HeapInv H2 (bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfTcTmp lh' de1' de2' dnm')
      (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))))))
    (hFr2 : LkExtFramed ext2
      (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆
       td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ envData.mem (H2, ext2) envRaw ⋆
       region (tcRaw + 120#64) (tcCap - 120) ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F))
    (hm : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
       sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆
       td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ envData.mem (H2, ext2) envRaw ⋆
       region (tcRaw + 120#64) (tcCap - 120) ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m)
    (hQ : ∀ (H3 : LkHeapMap) (m3 : Mem 64),
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr r)
        (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)))))) H2 H3 →
      v2IndTcPost st rt pool envRaw stRaw lh ln r 0#32 H0 H3 ext0 (AllocMap.erase ext2 tcRaw)
        envData td2 lctxNodes rest F m3 → Q () m3) :
    Γ "lk_sf_v2_free_tc" [i64] [] (tcRaw, ()) m Q (fun _ _ _ _ => False) := by
  apply hFree
  dsimp only [lkSfFreeTcSpec]; rw [ite_eq_right htcNe]
  refine ⟨stRaw, rt, _, by unfold sfTcMem LkDecodeTcStateData.mem at hm; fperm hm, ?_⟩
  let R2 := bagAdd (v2BagOfOptPtr r)
    (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)))
  have hBagSwap : bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfTcTmp lh' de1' de2' dnm')
      (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)))) =
      bagAdd (v2BagOfTcTmp lh' de1' de2' dnm') R2 := by
    funext q; unfold R2 bagAdd; omega
  have hFrD : LkExtFramed ext2
      (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆ cell64 stRaw rt ⋆
       (cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td2.ngPfx td2.ngIdx ⋆
        td2.c0.mem (H2, ext2) (stRaw + 40#64) ⋆ td2.c1.mem (H2, ext2) (stRaw + 64#64) ⋆
        td2.c2.mem (H2, ext2) (stRaw + 88#64) ⋆ td2.c3.mem (H2, ext2) (stRaw + 112#64) ⋆
        td2.c4.mem (H2, ext2) (stRaw + 136#64) ⋆ td2.s0.mem (H2, ext2) (stRaw + 160#64) ⋆
        td2.s1.mem (H2, ext2) (stRaw + 184#64) ⋆ cell64 (stRaw + 208#64) td2.envVer ⋆
        envData.mem (H2, ext2) envRaw ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) :=
    fun q c hq mx hmx => hFr2 q c hq mx (by unfold LkDecodeTcStateData.mem; fperm hmx)
  refine ⟨rt, stRaw, lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
    de1', de2', dnm', hooks', nms', H2, ext2, R2, _,
    hBagSwap ▸ hInv2, hFrD, by unfold LkDecodeTcStateData.mem at hm; fperm hm,
    fun H3 m3 hle23 _ hInv3 hm3 => ?_⟩
  have hExt2Tc : ext2 tcRaw = some tcCap :=
    (hPres12.1.2 tcRaw tcCap tcCap (Or.inl rfl)
      ⟨by rw [hExt1Eq]; exact AllocMap.insert_self ext0 tcRaw tcCap,
        htcNe, Nat.le_refl _, by omega, htcFit⟩).1
  let ext3 := AllocMap.erase ext2 tcRaw
  obtain ⟨mTc, mRest, _, hDisjTc, hmTc, hmRest⟩ := sep_iff.mp (by fperm hm :
    (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
       de1' de2' dnm' hooks' nms' ⋆
     (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆
      (envData.mem (H2, ext2) envRaw ⋆
       (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F ⋆
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ region (tcRaw + 120#64) (tcCap -
          120)))))) m)
  have hTcInTc : tcRaw ∈ mTc :=
    sep_mem_of_left (P := cell64 tcRaw stRaw) (by unfold sfTcMem at hmTc; fperm hmTc)
      fun _ => v2_cell64_mem_base
  have hNeTcOfRest : ∀ {q : BitVec 64}, q ∈ mRest → q ≠ tcRaw := fun {q} hq heq => by
    subst heq
    have h1 := congrArg (fun mp => q ∈ mp) hDisjTc
    simp [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hTcInTc, hq] at h1
  obtain ⟨mTd, mRest1, huR1, _, hmTd, hmRest1⟩ := sep_iff.mp hmRest
  obtain ⟨mEnv, mRest2, huR2, _, hmEnv, hmRest2⟩ := sep_iff.mp hmRest1
  obtain ⟨mOut, mRest3, huR3, _, hmOut, _⟩ := sep_iff.mp hmRest2
  have hTdInR : ∀ {q : BitVec 64}, q ∈ mTd → q ∈ mRest := fun h => by
    rw [← huR1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl h
  have hEnvInR : ∀ {q : BitVec 64}, q ∈ mEnv → q ∈ mRest := fun h => by
    rw [← huR1, ← huR2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
      ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr (Or.inl h)
  have hOutInR : ∀ {q : BitVec 64}, q ∈ mOut → q ∈ mRest := fun h => by
    rw [← huR1, ← huR2, ← huR3, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
      ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
      ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr (Or.inr (Or.inl h))
  have hTdNeTc : ∀ q, (q = td2.c0.es ∨ q = td2.c1.es ∨ q = td2.c2.es ∨ q = td2.c3.es ∨
      q = td2.c4.es ∨ q = td2.s0.es ∨ q = td2.s1.es) → q ≠ 0#64 → q ≠ tcRaw := by
    intro q hq hq0
    apply hNeTcOfRest ∘ hTdInR
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sep_mem_of_left (P := td2.c0.mem (H2, ext2) (stRaw + 40#64))
        (by unfold LkDecodeTcStateData.mem at hmTd; fperm hmTd) (fun _ => v2_exprMap_es_mem hq0)
    · exact sep_mem_of_left (P := td2.c1.mem (H2, ext2) (stRaw + 64#64))
        (by unfold LkDecodeTcStateData.mem at hmTd; fperm hmTd) (fun _ => v2_exprMap_es_mem hq0)
    · exact sep_mem_of_left (P := td2.c2.mem (H2, ext2) (stRaw + 88#64))
        (by unfold LkDecodeTcStateData.mem at hmTd; fperm hmTd) (fun _ => v2_exprMap_es_mem hq0)
    · exact sep_mem_of_left (P := td2.c3.mem (H2, ext2) (stRaw + 112#64))
        (by unfold LkDecodeTcStateData.mem at hmTd; fperm hmTd) (fun _ => v2_exprMap_es_mem hq0)
    · exact sep_mem_of_left (P := td2.c4.mem (H2, ext2) (stRaw + 136#64))
        (by unfold LkDecodeTcStateData.mem at hmTd; fperm hmTd) (fun _ => v2_exprMap_es_mem hq0)
    · exact sep_mem_of_left (P := td2.s0.mem (H2, ext2) (stRaw + 160#64))
        (by unfold LkDecodeTcStateData.mem at hmTd; fperm hmTd) (fun _ => v2_exprPset_es_mem hq0)
    · exact sep_mem_of_left (P := td2.s1.mem (H2, ext2) (stRaw + 184#64))
        (by unfold LkDecodeTcStateData.mem at hmTd; fperm hmTd) (fun _ => v2_exprPset_es_mem hq0)
  have hEnvNeTc : envData.es ≠ 0#64 → envData.es ≠ tcRaw := fun hne =>
    hNeTcOfRest (hEnvInR (v2_env_es_mem hne hmEnv))
  have hStNeTc : stRaw ≠ tcRaw :=
    hNeTcOfRest (hTdInR (sep_mem_of_left (P := cell64 stRaw rt)
      (by unfold LkDecodeTcStateData.mem at hmTd; fperm hmTd) (fun _ => v2_cell64_mem_base)))
  have hEnvRawNeTc : envRaw ≠ tcRaw :=
    hNeTcOfRest (hEnvInR (v2_env_base_mem hmEnv))
  have hSplit3 : v2ExtFramedSplit ext3 0#64 stRaw envRaw envData td2
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) :=
    v2ExtFramedSplit_erase_tc hSplit2
  have hFr3 : LkExtFramed ext3
      (td2.mem (H3, ext3) stRaw rt pool envRaw ⋆ envData.mem (H3, ext3) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) :=
    v2ExtFramed_of_split hSplit3
  have hm3_reg : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext2 ⋆ region tcRaw tcCap ⋆
      (td2.mem (H3, ext3) stRaw rt pool envRaw ⋆ envData.mem (H3, ext3) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m3 := by
    have hm3' : (sfTcMem tcRaw stRaw 1#64 0#64 lp' ds' er' 0#64 rd' mrd' fuel' 0#32 pad'
        0#64 0#64 0#64 0#64 nms' ⋆
        (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext2 ⋆
         td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ envData.mem (H2, ext2) envRaw ⋆
         region (tcRaw + 120#64) (tcCap - 120) ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m3 := by
      unfold LkDecodeTcStateData.mem; fperm hm3
    have h1 := sf_tc_to_region120 hm3'
    have h2 : ((region tcRaw 120 ⋆ region (tcRaw + 120#64) (tcCap - 120)) ⋆
        (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext2 ⋆
         td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ envData.mem (H2, ext2) envRaw ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m3 := by fperm h1
    rw [region_merge_eq (n := tcCap) (by omega) (by omega)] at h2
    have h3 := sep_mono (fun _ => v2_td_mem_mono (HA := H2) (HB := H3) (extA := ext2) (extB := ext3)
      (fun q c hq hq0 hqc => by
        have hne := hTdNeTc q hq hq0; simp only [ext3, AllocMap.erase, hne, ↓reduceIte]; exact hqc))
      (by fperm h2)
    have h4 := sep_mono (fun _ => v2_env_mem_mono (HA := H2) (HB := H3) (extA := ext2) (extB :=
      ext3)
      (fun c hne hqc => by
        have hne' := hEnvNeTc hne; simp only [ext3, AllocMap.erase, hne', ↓reduceIte]; exact hqc))
      (by fperm h3)
    fperm h4
  refine lkTwoZoneExt_free_buf htcNe (by omega) hExt2Tc hFr3 hm3_reg fun m4 hm4 => ?_
  have hle23_env : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) H2 H3 :=
    hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
      unfold rcSupp at hq ⊢; unfold bagAdd at hq; unfold R2 bagAdd; omega) hp
  have hle23_td : LkHeapLeOn (HeapReach H2 (rcSupp td2.bag)) H2 H3 :=
    hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
      unfold rcSupp at hq ⊢; unfold R2 bagAdd; omega) hp
  have hle23_e : LkHeapLeOn (HeapReach H2 (rcSupp envData.bag)) H2 H3 :=
    hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
      unfold rcSupp at hq ⊢; unfold R2 bagAdd; omega) hp
  have hPres03 : LkDecodePreservesReach (H0, ext0) (H3, ext3)
      (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) := by
    have hle03 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) rest)))) H0 H3 :=
      lkHeapLeOn_reach_trans hle01 (lkHeapLeOn_reach_trans hPres12.2 hle23_env)
    refine ⟨⟨(lkDecodePreservesOn_of_heapLeOn (st := (H0, ext0)) (H' := H3) (raw' := ext3)
        (KeepRaw := fun _ => False) hle03 fun _ _ h => h.elim).1,
      fun q sz tk hq hraw0 => ?_⟩, hle03⟩
    have hqNeTc : q ≠ tcRaw := by
      rcases hq with rfl | rfl | ⟨hne, rfl⟩ | hO
      · exact hStNeTc
      · exact hEnvRawNeTc
      · exact hEnvNeTc hne
      · exact hNeTcOfRest (hOutInR (hO mOut hmOut))
    have hraw1 : lkDecodeModel.rawLive (H1, ext1) q sz tk :=
      ⟨by rw [hExt1Eq]; simp only [AllocMap.insert, hqNeTc, ↓reduceIte]; exact hraw0.1, hraw0.2⟩
    have hraw2 : lkDecodeModel.rawLive (H2, ext2) q sz tk :=
      hPres12.1.2 q sz tk (Or.inr hq) hraw1
    exact ⟨by simp only [ext3, AllocMap.erase, hqNeTc, ↓reduceIte]; exact hraw2.1, hraw2.2⟩
  have hEnv3 : sfSafeEnvInv (H3, ext3) envRaw envData :=
    sfSafeEnvInv_preserve (KeepRaw := fun q => envData.es ≠ 0#64 ∧ q = envData.es) hEnv2
      (lkDecodePreservesOn_of_heapLeOn hle23_e fun q c ⟨hne, hqe⟩ hraw => by
        subst hqe; simp only [ext3, AllocMap.erase, hEnvNeTc hne, ↓reduceIte]; exact hraw) hInv3.1.1
  have hTc3 : sfSafeTcInv (H3, ext3) stRaw envRaw td2 :=
    sfSafeTcInv_preserve
      (KeepRaw := fun q => (q = td2.c0.es ∨ q = td2.c1.es ∨ q = td2.c2.es ∨ q = td2.c3.es ∨
        q = td2.c4.es ∨ q = td2.s0.es ∨ q = td2.s1.es) ∧ q ≠ 0#64) hTc2
      (lkDecodePreservesOn_of_heapLeOn hle23_td fun q c ⟨hq, hq0⟩ hraw => by
        simp only [ext3, AllocMap.erase, hTdNeTc q hq hq0, ↓reduceIte]; exact hraw)
  have hAr3 : v2EnvRecArityOk (H3, ext3) envData :=
    v2_envRecArityOk_mono hEnv2 hAr2 hInv3.1.1 (R := bagEmpty) (hle23.anti fun p hp =>
      heapReach_mono_roots (fun q hq => by
        unfold rcSupp at hq ⊢; unfold bagAdd bagEmpty at hq; unfold R2 bagAdd; omega) hp)
  have hLctx3 : LiveLctxChainMemSafe H3 lctxNodes lh :=
    v2_liveLctxChain_mono_on hPres03.2 v2Step hLctx0
      (by by_cases h1 : lh = 1#64
          · exact Or.inl h1
          · right; refine TwoZoneReach.root ?_
            have h0 : lh ≠ 0#64 := by
              cases hLctx0 with | nil => decide | cons _ hc _ _ => exact hc.1
            unfold bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right h0]; simp only [↓reduceIte];
              omega)
  exact hQ H3 m4 hle23 ⟨hPres03, hEnv3, hTc3, hAr3, hNg2, hLctx3, hInv3, hSplit3,
    fun q c hq mx hmx => hFr3 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
    by unfold v2IndTcSliceMem; fperm hm4⟩

/-! ## 2. All `5` Pass-1 Plain TC Adapters (`13..17/32`) -/

private theorem v2_ind_tc_set_err_post {st rt pool envRaw stRaw lh ln r : BitVec 64}
    {e1 e2 : BitVec 32} {H0 H' : LkHeapMap} {ext0 ext' : AllocMap} {envData : LkDecodeEnvData}
    {td' : LkDecodeTcStateData} {lctxNodes : List (BitVec 64)} {rest : Bag}
    {F : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hPost : v2IndTcPost st rt pool envRaw stRaw lh ln r e1 H0 H' ext0 ext' envData td'
      lctxNodes rest F m1)
    (hm2 : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
       v2IndTcSliceMem st rt pool envRaw stRaw lh ln e2 H' ext' envData td' F) m2) :
    v2IndTcPost st rt pool envRaw stRaw lh ln r e2 H0 H' ext0 ext' envData td'
      lctxNodes rest F m2 := by
  have ⟨hPres, hEnv, hTc, hAr, hNg, hLctx, hInv, hSplit, hFr, _⟩ := hPost
  have hPres2 : LkDecodePreservesReach (H0, ext0) (H', ext')
      (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln e2 F mF → q ∈ mF) :=
    ⟨⟨hPres.1.1, fun q sz tk hq hraw =>
      hPres.1.2 q sz tk (by
        rcases hq with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (v2_outerMem_cell32_mem h)))) hraw⟩, hPres.2⟩
  exact ⟨hPres2, hEnv, hTc, hAr, hNg, hLctx, hInv,
    v2_extFramedSplit_outer_upd hSplit, v2_extFramed_slice_upd hFr, hm2⟩

private theorem v2_ind_tc_dec_r_step {Γ : Env} {st rt pool envRaw stRaw lh ln r : BitVec 64}
    {H0 H3 : LkHeapMap} {ext0 ext3 : AllocMap} {envData : LkDecodeEnvData}
    {td2 : LkDecodeTcStateData} {lctxNodes : List (BitVec 64)} {rest : Bag}
    {F : Mem 64 → Prop} {m3 : Mem 64} {Q : Post [i32]}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hrNe : r ≠ 0#64)
    (hPost : v2IndTcPost st rt pool envRaw stRaw lh ln r 0#32 H0 H3 ext0 ext3 envData td2
      lctxNodes rest F m3)
    (hQ : ∀ (rv : BitVec 32) (H4 : LkHeapMap) (m4 : Mem 64),
      v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 0#32 H0 H4 ext0 ext3 envData td2
        lctxNodes rest F m4 → Q (rv, ()) m4) :
    Γ "lk_dec" [i64, i64] [i32] (rt, r, ()) m3 Q (fun _ _ _ _ => False) := by
  apply hDec
  have ⟨hPres, hEnv, hTc, hAr, hNg, hLctx, hInv, hSplit, hFr, hm⟩ := hPost
  let Rbase := bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInvRc : v2HeapInv H3 (rcAdd1 Rbase r) := by
    have hEq : bagAdd (v2BagOfOptPtr r) Rbase = rcAdd1 Rbase r := by
      funext q; unfold bagAdd v2BagOfOptPtr bagSingle rcAdd1; rw [ite_eq_right hrNe];
        split <;> omega
    exact hEq ▸ hInv
  refine v2HeapInv_dec hFr hInvRc hm fun rv H4 m4 hle34 _ hInv4 hm4 => ?_
  have hle34_env : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) H3 H4 :=
    hle34.anti fun p hp => heapReach_mono_roots (fun q hq => by
      unfold rcSupp at hq ⊢; unfold bagAdd at hq; unfold Rbase bagAdd; omega) hp
  have hle34_td : LkHeapLeOn (HeapReach H3 (rcSupp td2.bag)) H3 H4 :=
    hle34.anti fun p hp => heapReach_mono_roots (fun q hq => by
      unfold rcSupp at hq ⊢; unfold Rbase bagAdd; omega) hp
  have hle34_e : LkHeapLeOn (HeapReach H3 (rcSupp envData.bag)) H3 H4 :=
    hle34.anti fun p hp => heapReach_mono_roots (fun q hq => by
      unfold rcSupp at hq ⊢; unfold Rbase bagAdd; omega) hp
  have hle04 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) H0 H4 :=
    lkHeapLeOn_reach_trans hPres.2 hle34_env
  have hPres04 : LkDecodePreservesReach (H0, ext0) (H4, ext3)
      (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) :=
    ⟨⟨(lkDecodePreservesOn_of_heapLeOn (st := (H0, ext0)) (H' := H4) (raw' := ext3)
        (KeepRaw := fun _ => False) hle04 fun _ _ h => h.elim).1,
      fun q sz tk hq hraw0 =>
        have h3 := hPres.1.2 q sz tk hq hraw0; ⟨h3.1, h3.2⟩⟩, hle04⟩
  have hEnv4 : sfSafeEnvInv (H4, ext3) envRaw envData :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
      (lkDecodePreservesOn_of_heapLeOn hle34_e fun _ _ _ h => h) hInv4.1.1
  have hTc4 : sfSafeTcInv (H4, ext3) stRaw envRaw td2 :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
      (lkDecodePreservesOn_of_heapLeOn hle34_td fun _ _ _ h => h)
  have hAr4 : v2EnvRecArityOk (H4, ext3) envData :=
    v2_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInv4.1.1 (hle34.anti fun p hp =>
      heapReach_mono_roots (fun q hq => by
        unfold rcSupp at hq ⊢; unfold bagAdd bagEmpty at hq; unfold Rbase bagAdd; omega) hp)
  have hLctx4 : LiveLctxChainMemSafe H4 lctxNodes lh :=
    v2_liveLctxChain_mono_on hle34_env v2Step hLctx
      (by by_cases h1 : lh = 1#64
          · exact Or.inl h1
          · right; refine TwoZoneReach.root ?_
            have h0 : lh ≠ 0#64 := by
              cases hLctx with | nil => decide | cons _ hc _ _ => exact hc.1
            unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right h0];
              simp only [↓reduceIte]; omega)
  have hFr4 : LkExtFramed ext3
      (v2IndTcSliceMem st rt pool envRaw stRaw lh ln 0#32 H4 ext3 envData td2 F) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H4) (rt := rt) (pool := pool) hSplit q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm4' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext3 ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln 0#32 H4 ext3 envData td2 F) m4 := by
    have h1 := sep_mono (fun _ => v2_td_mem_mono (HA := H3) (HB := H4) (fun _ _ _ _ h => h))
      (by unfold v2IndTcSliceMem at hm4; fperm hm4)
    have h2 := sep_mono (fun _ => v2_env_mem_mono (HA := H3) (HB := H4) (fun _ _ h => h))
      (by fperm h1)
    unfold v2IndTcSliceMem; fperm h2
  exact hQ rv H4 m4 ⟨hPres04, hEnv4, hTc4, hAr4, hNg, hLctx4,
    by dsimp only [Rbase] at hInv4; simpa [v2BagOfOptPtr, bagAdd_empty_left] using hInv4,
    hSplit, hFr4, hm4'⟩

private theorem v2_ind_tc_pre_set0 {st rt pool envRaw stRaw lh ln : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m m' : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes rest F m)
    (hm' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       v2IndTcSliceMem st rt pool envRaw stRaw lh ln 0#32 H ext envData td F) m') :
    v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext envData td lctxNodes rest F m' := by
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv, hSplit, hFr, _⟩ := hPre
  exact ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv,
    v2_extFramedSplit_outer_upd hSplit, v2_extFramed_slice_upd hFr, hm'⟩

/-- Exact WP spec of `lk_v2_ind_tc_whnf(st, e)` (`0` leaks, `M = 0`, `fuel = 128`). -/
@[expose] def lkV2IndTcWhnfSpec (rt pool : BitVec 64) : Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (envData : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxNodes : List (BitVec 64)) (rest : Bag) (eE : LkExpr) (F : Mem 64 → Prop),
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes rest F m ∧
      LiveExprIn H e eE ∧ HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)))
        e ∧
      ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' envData td'
          lctxNodes rest F m' →
        (r = 0#64 → tmpErr' ≠ 0#32) →
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE) →
        Q (r, ()) m'

/-- Exact WP spec of `lk_v2_ind_tc_infer(st, e)` (`0` leaks, `M = 0`, `fuel = 128`). -/
@[expose] def lkV2IndTcInferSpec (rt pool : BitVec 64) : Spec [i64, i64] [i64] :=
  lkV2IndTcWhnfSpec rt pool

/-- Exact WP spec of `lk_v2_ind_tc_check(st, e, lparams)` (`0` leaks, `M = 0`, `fuel = 128`). -/
@[expose] def lkV2IndTcCheckSpec (rt pool : BitVec 64) : Spec [i64, i64, i64] [i64] :=
  fun (st, e, lp, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (envData : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxNodes : List (BitVec 64)) (rest : Bag) (eE : LkExpr) (lps : List LkName)
      (F : Mem 64 → Prop),
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes rest F m ∧
      LiveExprIn H e eE ∧ HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)))
        e ∧
      LiveLpsIn H lp lps ∧ HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        rest))) lp ∧
      ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' envData td'
          lctxNodes rest F m' →
        (r = 0#64 → tmpErr' ≠ 0#32) →
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE) →
        Q (r, ()) m'

/-- Exact WP spec of `lk_v2_ind_tc_ensure_sort(st, e)` (`0` leaks, `M = 0`, `fuel = 128`). -/
@[expose] def lkV2IndTcEnsureSortSpec (rt pool : BitVec 64) : Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (envData : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxNodes : List (BitVec 64)) (rest : Bag) (eE : LkExpr) (F : Mem 64 → Prop),
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes rest F m ∧
      LiveExprIn H e eE ∧ HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)))
        e ∧
      ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' envData td'
          lctxNodes rest F m' →
        (r = 0#64 → tmpErr' ≠ 0#32) →
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ uE, LiveExprIn H' r (.sort uE)) →
        Q (r, ()) m'

/-- Exact WP spec of `lk_v2_ind_tc_is_def_eq(st, t, s)` (`0` leaks, `M = 0`, `fuel = 128`). -/
@[expose] def lkV2IndTcIsDefEqSpec (rt pool : BitVec 64) : Spec [i64, i64, i64] [i32] :=
  fun (st, t, s, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (envData : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxNodes : List (BitVec 64)) (rest : Bag) (tE sE : LkExpr) (F : Mem 64 → Prop),
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes rest F m ∧
      LiveExprIn H t tE ∧ HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)))
        t ∧
      LiveExprIn H s sE ∧ HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)))
        s ∧
      ∀ (res : BitVec 32) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 tmpErr' H H' ext ext' envData td'
          lctxNodes rest F m' →
        (res = 0#32 ∨ res = 1#32) →
        Q (res, ()) m'

private theorem v2_heapReach_mono_leOn {H1 H2 : LkHeapMap} {R : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H1 R) H1 H2) :
    ∀ {p}, HeapReach H1 R p → HeapReach H2 R p := fun hp =>
  v2RMono hle hp

private theorem v2_liveExpr_liveObj {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : LkLiveObjAtH H p := by
  have hCtor : ∀ {t objs sc}, LkTwoZoneCtor H LkPersistMap.empty p t objs sc →
    LkLiveObjAtH H p := by
    intro t objs sc hc
    rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  cases e with
  | bvar _ => rcases h with ⟨_, hc, _⟩; exact hCtor hc
  | fvar _ => rcases h with ⟨_, hc, _⟩; exact hCtor hc
  | mvar _ => rcases h with ⟨_, hc, _⟩; exact hCtor hc
  | sort _ => rcases h with ⟨_, hc, _⟩; exact hCtor hc
  | const _ _ => rcases h with ⟨_, _, hc, _⟩; exact hCtor hc
  | app _ _ => rcases h with ⟨_, _, hc, _⟩; exact hCtor hc
  | lam _ _ _ _ => rcases h with ⟨_, _, _, hc, _⟩; exact hCtor hc
  | forallE _ _ _ _ => rcases h with ⟨_, _, _, hc, _⟩; exact hCtor hc
  | letE _ _ _ _ _ => rcases h with ⟨_, _, _, _, hc, _⟩; exact hCtor hc
  | lit _ => rcases h with ⟨_, hc, _⟩; exact hCtor hc
  | mdata _ _ => rcases h with ⟨_, _, hc, _⟩; exact hCtor hc
  | proj _ _ _ => rcases h with ⟨_, _, _, hc, _⟩; exact hCtor hc

private theorem v2_tcErrToAdErr_ne_zero {te : BitVec 32} (hte : te ≠ 0#32) :
    lkSfTcErrToAdErr te ≠ 0#32 := by
  unfold lkSfTcErrToAdErr
  split
  · exact hte
  · split
    · decide
    · split
      · decide
      · split
        · decide
        · split <;> decide

theorem lk_v2_ind_tc_whnf_wp (Γ : Env) {rt pool : BitVec 64}
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc"
      (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec sfTcInitSpec
        lkIncSpec))
    (hFree : Γ.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec))
    (hErr : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hTc5 : v2PlainTc5SafeEx Γ rt pool) :
    ∀ xs m Q, lkV2IndTcWhnfSpec rt pool xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_tc_whnf.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_v2_ind_tc_whnf]; rintro ⟨st, e, ⟨⟩⟩ m0 Q
    ⟨envRaw, stRaw, lh, ln, tmpErr, H0, ext0, envData, td0, lctxNodes, rest, eE, F,
      hPre0, he0, heR0, hQ⟩
  unfold Func.wp lk_v2_ind_tc_whnf_body
  have ⟨hrtNe, _, _, _, _, _, _, hLctx0, _, _, _, hmPre0⟩ := hPre0
  have hm0 : (cell (t := i32) (st + 164#64) tmpErr ⋆ cell64 (st + 16#64) envRaw ⋆
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆
       sfLocalCtxMem (st + 168#64) lh ln pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ envData.mem (H0, ext0) envRaw)) m0 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem at hmPre0; fperm hmPre0
  sym =>
    fsteps
    ftactic =>
      rename_i mA hmA
      have hPre1 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H0 ext0 envData td0
          lctxNodes rest F mA :=
        v2_ind_tc_pre_set0 hPre0 (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hmA)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_ind_alloc_tc_step hAlloc hPre1
        (fun H1 td1 m1 hPost1 => ?_)
        (fun tcRaw tcCap H1 td1 m1 htcNe htc8Ne hcap120 htcFit hextNone hle01 hEnv1 hTc1
          hVer1 hAr1 hNg1 hLctx1 hInv1 hSplit1 hFr1 hm1 => ?_)
      · have ⟨_, _, _, _, _, _, _, _, _, hmPost1⟩ := hPost1
        have hmOom : (cell (t := i32) (st + 164#64) 0#32 ⋆
            (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆
             cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
             td1.mem (H1, ext0) stRaw rt pool envRaw ⋆ envData.mem (H1, ext0) envRaw)) m1 := by
          unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost1; fperm hmPost1
        sym =>
          fsteps
          ftactic =>
            exact hQ 0#64 15#32 H1 ext0 td1 _
              (v2_ind_tc_set_err_post hPost1 (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
              (fun _ => by decide) (fun h => absurd rfl h)
      · have he1 : LiveExprIn H1 e eE :=
          liveExprIn_mono_on hle01 v2Step heR0 he0
        have heR1 : HeapReach H1 (fun q => 0 < bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)
          q) e :=
          v2_heapReach_mono_leOn hle01 heR0
        sym =>
          fsteps
          ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine hTc5.1
              ⟨hrtNe, htcNe, htc8Ne, by decide, hEnv1, hTc1, hVer1, hAr1, hNg1, hLctx1, hInv1,
                hSplit1, hFr1, hm1⟩ he1 heR1 fun r H2 ext2 m2 hPost2 hrLive => ?_
            rcases hPost2 with ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
              de1', de2', dnm', hooks', nms', td2, hPres12, _, hEnv2, hTc2, hAr2, hNg2, hInv2,
              hSplit2, hFr2, hm2⟩
            have hmErr : (cell (t := i32) (tcRaw + 72#64) err' ⋆
                (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ cell64 tcRaw stRaw ⋆
                 sfLocalCtxMem (tcRaw + 8#64) lh' ln' lp' ⋆
                 cell (t := i32) (tcRaw + 32#64) ds' ⋆ cell (t := i32) (tcRaw + 36#64) er' ⋆
                 cell64 (tcRaw + 40#64) lps' ⋆ cell64 (tcRaw + 48#64) rd' ⋆
                 cell64 (tcRaw + 56#64) mrd' ⋆ cell64 (tcRaw + 64#64) fuel' ⋆
                 cell (t := i32) (tcRaw + 72#64 + 4#64) pad' ⋆
                 cell64 (tcRaw + 72#64 + 8#64) de1' ⋆ cell64 (tcRaw + 72#64 + 16#64) de2' ⋆
                 cell64 (tcRaw + 72#64 + 24#64) dnm' ⋆ cell64 (tcRaw + 104#64) hooks' ⋆
                 cell64 (tcRaw + 112#64) nms' ⋆
                 td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ envData.mem (H2, ext2) envRaw ⋆
                 region (tcRaw + 120#64) (tcCap - 120) ⋆
                 v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m2 := by
              unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_ind_free_tc_step hFree htcNe hcap120 htcFit hextNone rfl hle01
                  hPres12 hSplit2 hEnv2 hTc2 hAr2 hNg2 hLctx0 hInv2 hFr2
                  (by unfold sfTcMem sfKernelDiagMem; fperm ‹_›) fun H3 m3 hle23 hPost3 => ?_
                by_cases hFail : r = 0#64 ∨ err' ≠ 0#32
                · rcases hFail with rfl | hteNe
                  · have ⟨_, _, _, _, _, _, _, _, _, hmPost3⟩ := hPost3
                    have hTmp : (cell (t := i32) (st + 164#64) 0#32 ⋆
                        (LkTwoZoneExtInv rt H3 LkPersistMap.empty (AllocMap.erase ext2 tcRaw) ⋆
                         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                         sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
                         td2.mem (H3, AllocMap.erase ext2 tcRaw) stRaw rt pool envRaw ⋆
                         envData.mem (H3, AllocMap.erase ext2 tcRaw) envRaw)) m3 := by
                      unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost3; fperm hmPost3
                    by_cases hte0 : err' = 0#32
                    · subst hte0
                      sym =>
                        fsteps
                        ftactic =>
                          exact hQ 0#64 13#32 H3 (AllocMap.erase ext2 tcRaw) td2 _
                            (v2_ind_tc_set_err_post hPost3
                              (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
                            (fun _ => by decide) (fun h => absurd rfl h)
                    · sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val,
                            lkSfTcErrToAdErrSpec]
                          sym =>
                            fsteps
                            ftactic =>
                              exact hQ 0#64 (lkSfTcErrToAdErr err') H3 (AllocMap.erase ext2 tcRaw)
                                td2 _
                                (v2_ind_tc_set_err_post hPost3
                                  (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
                                (fun _ => v2_tcErrToAdErr_ne_zero hte0) (fun h => absurd rfl h)
                  · by_cases hr0 : r = 0#64
                    · subst hr0
                      have ⟨_, _, _, _, _, _, _, _, _, hmPost3⟩ := hPost3
                      have hTmp : (cell (t := i32) (st + 164#64) 0#32 ⋆
                          (LkTwoZoneExtInv rt H3 LkPersistMap.empty (AllocMap.erase ext2 tcRaw) ⋆
                           cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                           sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
                           td2.mem (H3, AllocMap.erase ext2 tcRaw) stRaw rt pool envRaw ⋆
                           envData.mem (H3, AllocMap.erase ext2 tcRaw) envRaw)) m3 := by
                        unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost3; fperm hmPost3
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val,
                            lkSfTcErrToAdErrSpec]
                          sym =>
                            fsteps
                            ftactic =>
                              exact hQ 0#64 (lkSfTcErrToAdErr err') H3 (AllocMap.erase ext2 tcRaw)
                                td2 _
                                (v2_ind_tc_set_err_post hPost3
                                  (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
                                (fun _ => v2_tcErrToAdErr_ne_zero hteNe) (fun h => absurd rfl h)
                    · have ⟨_, _, _, _, _, _, _, _, _, hmPost3⟩ := hPost3
                      have hRt : (cell64 st rt ⋆
                          (LkTwoZoneExtInv rt H3 LkPersistMap.empty (AllocMap.erase ext2 tcRaw) ⋆
                           cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) 0#32 ⋆
                           sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
                           td2.mem (H3, AllocMap.erase ext2 tcRaw) stRaw rt pool envRaw ⋆
                           envData.mem (H3, AllocMap.erase ext2 tcRaw) envRaw)) m3 := by
                        unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost3; fperm hmPost3
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine v2_ind_tc_dec_r_step hDec hr0 hPost3 fun _ H4 m4 hPost4 => ?_
                          have ⟨_, _, _, _, _, _, _, _, _, hmPost4⟩ := hPost4
                          have hTmp4 : (cell (t := i32) (st + 164#64) 0#32 ⋆
                              (LkTwoZoneExtInv rt H4 LkPersistMap.empty (AllocMap.erase ext2 tcRaw)
                                ⋆
                               cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                               sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                               sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
                               td2.mem (H4, AllocMap.erase ext2 tcRaw) stRaw rt pool envRaw ⋆
                               envData.mem (H4, AllocMap.erase ext2 tcRaw) envRaw)) m4 := by
                            unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost4; fperm hmPost4
                          sym =>
                            fsteps
                            ftactic =>
                              apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val,
                                lkSfTcErrToAdErrSpec]
                              sym =>
                                fsteps
                                ftactic =>
                                  exact hQ 0#64 (lkSfTcErrToAdErr err') H4 (AllocMap.erase ext2
                                    tcRaw) td2 _
                                    (v2_ind_tc_set_err_post hPost4
                                      (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
                                    (fun _ => v2_tcErrToAdErr_ne_zero hteNe) (fun h => absurd rfl h)
                · have ⟨hrNe, hte0⟩ := not_or.mp hFail
                  have hteEq : err' = 0#32 := Classical.not_not.mp hte0
                  subst hteEq
                  have ⟨rE, hrE2⟩ := hrLive hrNe
                  have hrE3 : LiveExprIn H3 r rE :=
                    liveExprIn_mono_on hle23 v2Step
                      (TwoZoneReach.root (by
                        unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hrNe]
                        simp only [↓reduceIte]; omega)) hrE2
                  sym =>
                    fsteps
                    ftactic =>
                      exact hQ r 0#32 H3 (AllocMap.erase ext2 tcRaw) td2 m3 hPost3
                        (fun h => absurd h hrNe) (fun _ => ⟨rfl, rE, hrE3⟩)

theorem lk_v2_ind_tc_infer_wp (Γ : Env) {rt pool : BitVec 64}
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc"
      (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec sfTcInitSpec
        lkIncSpec))
    (hFree : Γ.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec))
    (hErr : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hTc5 : v2PlainTc5SafeEx Γ rt pool) :
    ∀ xs m Q, lkV2IndTcInferSpec rt pool xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_tc_infer.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_v2_ind_tc_infer]; rintro ⟨st, e, ⟨⟩⟩ m0 Q
    ⟨envRaw, stRaw, lh, ln, tmpErr, H0, ext0, envData, td0, lctxNodes, rest, eE, F,
      hPre0, he0, heR0, hQ⟩
  unfold Func.wp lk_v2_ind_tc_infer_body
  have ⟨hrtNe, _, _, _, _, _, _, hLctx0, _, _, _, hmPre0⟩ := hPre0
  have hm0 : (cell (t := i32) (st + 164#64) tmpErr ⋆ cell64 (st + 16#64) envRaw ⋆
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆
       sfLocalCtxMem (st + 168#64) lh ln pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ envData.mem (H0, ext0) envRaw)) m0 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem at hmPre0; fperm hmPre0
  sym =>
    fsteps
    ftactic =>
      rename_i mA hmA
      have hPre1 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H0 ext0 envData td0
          lctxNodes rest F mA :=
        v2_ind_tc_pre_set0 hPre0 (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hmA)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_ind_alloc_tc_step hAlloc hPre1
        (fun H1 td1 m1 hPost1 => ?_)
        (fun tcRaw tcCap H1 td1 m1 htcNe htc8Ne hcap120 htcFit hextNone hle01 hEnv1 hTc1
          hVer1 hAr1 hNg1 hLctx1 hInv1 hSplit1 hFr1 hm1 => ?_)
      · have ⟨_, _, _, _, _, _, _, _, _, hmPost1⟩ := hPost1
        have hmOom : (cell (t := i32) (st + 164#64) 0#32 ⋆
            (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆
             cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
             td1.mem (H1, ext0) stRaw rt pool envRaw ⋆ envData.mem (H1, ext0) envRaw)) m1 := by
          unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost1; fperm hmPost1
        sym =>
          fsteps
          ftactic =>
            exact hQ 0#64 15#32 H1 ext0 td1 _
              (v2_ind_tc_set_err_post hPost1 (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
              (fun _ => by decide) (fun h => absurd rfl h)
      · have he1 : LiveExprIn H1 e eE :=
          liveExprIn_mono_on hle01 v2Step heR0 he0
        have heR1 : HeapReach H1 (fun q => 0 < bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)
          q) e :=
          v2_heapReach_mono_leOn hle01 heR0
        sym =>
          fsteps
          ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine hTc5.2.1
              ⟨hrtNe, htcNe, htc8Ne, by decide, hEnv1, hTc1, hVer1, hAr1, hNg1, hLctx1, hInv1,
                hSplit1, hFr1, hm1⟩ he1 heR1 fun r H2 ext2 m2 hPost2 hrLive => ?_
            rcases hPost2 with ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
              de1', de2', dnm', hooks', nms', td2, hPres12, _, hEnv2, hTc2, hAr2, hNg2, hInv2,
              hSplit2, hFr2, hm2⟩
            have hmErr : (cell (t := i32) (tcRaw + 72#64) err' ⋆
                (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ cell64 tcRaw stRaw ⋆
                 sfLocalCtxMem (tcRaw + 8#64) lh' ln' lp' ⋆
                 cell (t := i32) (tcRaw + 32#64) ds' ⋆ cell (t := i32) (tcRaw + 36#64) er' ⋆
                 cell64 (tcRaw + 40#64) lps' ⋆ cell64 (tcRaw + 48#64) rd' ⋆
                 cell64 (tcRaw + 56#64) mrd' ⋆ cell64 (tcRaw + 64#64) fuel' ⋆
                 cell (t := i32) (tcRaw + 72#64 + 4#64) pad' ⋆
                 cell64 (tcRaw + 72#64 + 8#64) de1' ⋆ cell64 (tcRaw + 72#64 + 16#64) de2' ⋆
                 cell64 (tcRaw + 72#64 + 24#64) dnm' ⋆ cell64 (tcRaw + 104#64) hooks' ⋆
                 cell64 (tcRaw + 112#64) nms' ⋆
                 td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ envData.mem (H2, ext2) envRaw ⋆
                 region (tcRaw + 120#64) (tcCap - 120) ⋆
                 v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m2 := by
              unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_ind_free_tc_step hFree htcNe hcap120 htcFit hextNone rfl hle01
                  hPres12 hSplit2 hEnv2 hTc2 hAr2 hNg2 hLctx0 hInv2 hFr2
                  (by unfold sfTcMem sfKernelDiagMem; fperm ‹_›) fun H3 m3 hle23 hPost3 => ?_
                by_cases hFail : r = 0#64 ∨ err' ≠ 0#32
                · rcases hFail with rfl | hteNe
                  · have ⟨_, _, _, _, _, _, _, _, _, hmPost3⟩ := hPost3
                    have hTmp : (cell (t := i32) (st + 164#64) 0#32 ⋆
                        (LkTwoZoneExtInv rt H3 LkPersistMap.empty (AllocMap.erase ext2 tcRaw) ⋆
                         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                         sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
                         td2.mem (H3, AllocMap.erase ext2 tcRaw) stRaw rt pool envRaw ⋆
                         envData.mem (H3, AllocMap.erase ext2 tcRaw) envRaw)) m3 := by
                      unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost3; fperm hmPost3
                    by_cases hte0 : err' = 0#32
                    · subst hte0
                      sym =>
                        fsteps
                        ftactic =>
                          exact hQ 0#64 13#32 H3 (AllocMap.erase ext2 tcRaw) td2 _
                            (v2_ind_tc_set_err_post hPost3
                              (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
                            (fun _ => by decide) (fun h => absurd rfl h)
                    · sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val,
                            lkSfTcErrToAdErrSpec]
                          sym =>
                            fsteps
                            ftactic =>
                              exact hQ 0#64 (lkSfTcErrToAdErr err') H3 (AllocMap.erase ext2 tcRaw)
                                td2 _
                                (v2_ind_tc_set_err_post hPost3
                                  (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
                                (fun _ => v2_tcErrToAdErr_ne_zero hte0) (fun h => absurd rfl h)
                  · by_cases hr0 : r = 0#64
                    · subst hr0
                      have ⟨_, _, _, _, _, _, _, _, _, hmPost3⟩ := hPost3
                      have hTmp : (cell (t := i32) (st + 164#64) 0#32 ⋆
                          (LkTwoZoneExtInv rt H3 LkPersistMap.empty (AllocMap.erase ext2 tcRaw) ⋆
                           cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                           sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
                           td2.mem (H3, AllocMap.erase ext2 tcRaw) stRaw rt pool envRaw ⋆
                           envData.mem (H3, AllocMap.erase ext2 tcRaw) envRaw)) m3 := by
                        unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost3; fperm hmPost3
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val,
                            lkSfTcErrToAdErrSpec]
                          sym =>
                            fsteps
                            ftactic =>
                              exact hQ 0#64 (lkSfTcErrToAdErr err') H3 (AllocMap.erase ext2 tcRaw)
                                td2 _
                                (v2_ind_tc_set_err_post hPost3
                                  (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
                                (fun _ => v2_tcErrToAdErr_ne_zero hteNe) (fun h => absurd rfl h)
                    · have ⟨_, _, _, _, _, _, _, _, _, hmPost3⟩ := hPost3
                      have hRt : (cell64 st rt ⋆
                          (LkTwoZoneExtInv rt H3 LkPersistMap.empty (AllocMap.erase ext2 tcRaw) ⋆
                           cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) 0#32 ⋆
                           sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
                           td2.mem (H3, AllocMap.erase ext2 tcRaw) stRaw rt pool envRaw ⋆
                           envData.mem (H3, AllocMap.erase ext2 tcRaw) envRaw)) m3 := by
                        unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost3; fperm hmPost3
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine v2_ind_tc_dec_r_step hDec hr0 hPost3 fun _ H4 m4 hPost4 => ?_
                          have ⟨_, _, _, _, _, _, _, _, _, hmPost4⟩ := hPost4
                          have hTmp4 : (cell (t := i32) (st + 164#64) 0#32 ⋆
                              (LkTwoZoneExtInv rt H4 LkPersistMap.empty (AllocMap.erase ext2 tcRaw)
                                ⋆
                               cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                               sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                               sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
                               td2.mem (H4, AllocMap.erase ext2 tcRaw) stRaw rt pool envRaw ⋆
                               envData.mem (H4, AllocMap.erase ext2 tcRaw) envRaw)) m4 := by
                            unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost4; fperm hmPost4
                          sym =>
                            fsteps
                            ftactic =>
                              apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val,
                                lkSfTcErrToAdErrSpec]
                              sym =>
                                fsteps
                                ftactic =>
                                  exact hQ 0#64 (lkSfTcErrToAdErr err') H4 (AllocMap.erase ext2
                                    tcRaw) td2 _
                                    (v2_ind_tc_set_err_post hPost4
                                      (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
                                    (fun _ => v2_tcErrToAdErr_ne_zero hteNe) (fun h => absurd rfl h)
                · have ⟨hrNe, hte0⟩ := not_or.mp hFail
                  have hteEq : err' = 0#32 := Classical.not_not.mp hte0
                  subst hteEq
                  have ⟨rE, hrE2⟩ := hrLive hrNe
                  have hrE3 : LiveExprIn H3 r rE :=
                    liveExprIn_mono_on hle23 v2Step
                      (TwoZoneReach.root (by
                        unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hrNe]
                        simp only [↓reduceIte]; omega)) hrE2
                  sym =>
                    fsteps
                    ftactic =>
                      exact hQ r 0#32 H3 (AllocMap.erase ext2 tcRaw) td2 m3 hPost3
                        (fun h => absurd h hrNe) (fun _ => ⟨rfl, rE, hrE3⟩)

theorem lk_v2_ind_tc_check_wp (Γ : Env) {rt pool : BitVec 64}
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc"
      (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec sfTcInitSpec
        lkIncSpec))
    (hFree : Γ.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec))
    (hErr : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hTc5 : v2PlainTc5SafeEx Γ rt pool) :
    ∀ xs m Q, lkV2IndTcCheckSpec rt pool xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_tc_check.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_v2_ind_tc_check]; rintro ⟨st, e, lp, ⟨⟩⟩ m0 Q
    ⟨envRaw, stRaw, lh, ln, tmpErr, H0, ext0, envData, td0, lctxNodes, rest, eE, lps, F,
      hPre0, he0, heR0, hlp0, hlpR0, hQ⟩
  unfold Func.wp lk_v2_ind_tc_check_body
  have ⟨hrtNe, _, _, _, _, _, _, hLctx0, _, _, _, hmPre0⟩ := hPre0
  have hm0 : (cell (t := i32) (st + 164#64) tmpErr ⋆ cell64 (st + 16#64) envRaw ⋆
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆
       sfLocalCtxMem (st + 168#64) lh ln pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ envData.mem (H0, ext0) envRaw)) m0 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem at hmPre0; fperm hmPre0
  sym =>
    fsteps
    ftactic =>
      rename_i mA hmA
      have hPre1 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H0 ext0 envData td0
          lctxNodes rest F mA :=
        v2_ind_tc_pre_set0 hPre0 (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hmA)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_ind_alloc_tc_step hAlloc hPre1
        (fun H1 td1 m1 hPost1 => ?_)
        (fun tcRaw tcCap H1 td1 m1 htcNe htc8Ne hcap120 htcFit hextNone hle01 hEnv1 hTc1
          hVer1 hAr1 hNg1 hLctx1 hInv1 hSplit1 hFr1 hm1 => ?_)
      · have ⟨_, _, _, _, _, _, _, _, _, hmPost1⟩ := hPost1
        have hmOom : (cell (t := i32) (st + 164#64) 0#32 ⋆
            (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆
             cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
             td1.mem (H1, ext0) stRaw rt pool envRaw ⋆ envData.mem (H1, ext0) envRaw)) m1 := by
          unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost1; fperm hmPost1
        sym =>
          fsteps
          ftactic =>
            exact hQ 0#64 15#32 H1 ext0 td1 _
              (v2_ind_tc_set_err_post hPost1 (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
              (fun _ => by decide) (fun h => absurd rfl h)
      · have he1 : LiveExprIn H1 e eE :=
          liveExprIn_mono_on hle01 v2Step heR0 he0
        have heR1 : HeapReach H1 (fun q => 0 < bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)
          q) e :=
          v2_heapReach_mono_leOn hle01 heR0
        have hlp1 : LiveLpsIn H1 lp lps :=
          liveLpsIn_mono_on hle01 v2Step hlpR0 hlp0
        have hlpR1 : HeapReach H1 (fun q => 0 < bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)
          q) lp :=
          v2_heapReach_mono_leOn hle01 hlpR0
        sym =>
          fsteps
          ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine hTc5.2.2.1
              ⟨hrtNe, htcNe, htc8Ne, by decide, hEnv1, hTc1, hVer1, hAr1, hNg1, hLctx1, hInv1,
                hSplit1, hFr1, hm1⟩ he1 heR1 hlp1 hlpR1 fun r H2 ext2 m2 hPost2 hrLive => ?_
            rcases hPost2 with ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
              de1', de2', dnm', hooks', nms', td2, hPres12, _, hEnv2, hTc2, hAr2, hNg2, hInv2,
              hSplit2, hFr2, hm2⟩
            have hmErr : (cell (t := i32) (tcRaw + 72#64) err' ⋆
                (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ cell64 tcRaw stRaw ⋆
                 sfLocalCtxMem (tcRaw + 8#64) lh' ln' lp' ⋆
                 cell (t := i32) (tcRaw + 32#64) ds' ⋆ cell (t := i32) (tcRaw + 36#64) er' ⋆
                 cell64 (tcRaw + 40#64) lps' ⋆ cell64 (tcRaw + 48#64) rd' ⋆
                 cell64 (tcRaw + 56#64) mrd' ⋆ cell64 (tcRaw + 64#64) fuel' ⋆
                 cell (t := i32) (tcRaw + 72#64 + 4#64) pad' ⋆
                 cell64 (tcRaw + 72#64 + 8#64) de1' ⋆ cell64 (tcRaw + 72#64 + 16#64) de2' ⋆
                 cell64 (tcRaw + 72#64 + 24#64) dnm' ⋆ cell64 (tcRaw + 104#64) hooks' ⋆
                 cell64 (tcRaw + 112#64) nms' ⋆
                 td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ envData.mem (H2, ext2) envRaw ⋆
                 region (tcRaw + 120#64) (tcCap - 120) ⋆
                 v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m2 := by
              unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_ind_free_tc_step hFree htcNe hcap120 htcFit hextNone rfl hle01
                  hPres12 hSplit2 hEnv2 hTc2 hAr2 hNg2 hLctx0 hInv2 hFr2
                  (by unfold sfTcMem sfKernelDiagMem; fperm ‹_›) fun H3 m3 hle23 hPost3 => ?_
                by_cases hFail : r = 0#64 ∨ err' ≠ 0#32
                · rcases hFail with rfl | hteNe
                  · have ⟨_, _, _, _, _, _, _, _, _, hmPost3⟩ := hPost3
                    have hTmp : (cell (t := i32) (st + 164#64) 0#32 ⋆
                        (LkTwoZoneExtInv rt H3 LkPersistMap.empty (AllocMap.erase ext2 tcRaw) ⋆
                         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                         sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
                         td2.mem (H3, AllocMap.erase ext2 tcRaw) stRaw rt pool envRaw ⋆
                         envData.mem (H3, AllocMap.erase ext2 tcRaw) envRaw)) m3 := by
                      unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost3; fperm hmPost3
                    by_cases hte0 : err' = 0#32
                    · subst hte0
                      sym =>
                        fsteps
                        ftactic =>
                          exact hQ 0#64 13#32 H3 (AllocMap.erase ext2 tcRaw) td2 _
                            (v2_ind_tc_set_err_post hPost3
                              (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
                            (fun _ => by decide) (fun h => absurd rfl h)
                    · sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val,
                            lkSfTcErrToAdErrSpec]
                          sym =>
                            fsteps
                            ftactic =>
                              exact hQ 0#64 (lkSfTcErrToAdErr err') H3 (AllocMap.erase ext2 tcRaw)
                                td2 _
                                (v2_ind_tc_set_err_post hPost3
                                  (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
                                (fun _ => v2_tcErrToAdErr_ne_zero hte0) (fun h => absurd rfl h)
                  · by_cases hr0 : r = 0#64
                    · subst hr0
                      have ⟨_, _, _, _, _, _, _, _, _, hmPost3⟩ := hPost3
                      have hTmp : (cell (t := i32) (st + 164#64) 0#32 ⋆
                          (LkTwoZoneExtInv rt H3 LkPersistMap.empty (AllocMap.erase ext2 tcRaw) ⋆
                           cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                           sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
                           td2.mem (H3, AllocMap.erase ext2 tcRaw) stRaw rt pool envRaw ⋆
                           envData.mem (H3, AllocMap.erase ext2 tcRaw) envRaw)) m3 := by
                        unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost3; fperm hmPost3
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val,
                            lkSfTcErrToAdErrSpec]
                          sym =>
                            fsteps
                            ftactic =>
                              exact hQ 0#64 (lkSfTcErrToAdErr err') H3 (AllocMap.erase ext2 tcRaw)
                                td2 _
                                (v2_ind_tc_set_err_post hPost3
                                  (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
                                (fun _ => v2_tcErrToAdErr_ne_zero hteNe) (fun h => absurd rfl h)
                    · have ⟨_, _, _, _, _, _, _, _, _, hmPost3⟩ := hPost3
                      have hRt : (cell64 st rt ⋆
                          (LkTwoZoneExtInv rt H3 LkPersistMap.empty (AllocMap.erase ext2 tcRaw) ⋆
                           cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) 0#32 ⋆
                           sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
                           td2.mem (H3, AllocMap.erase ext2 tcRaw) stRaw rt pool envRaw ⋆
                           envData.mem (H3, AllocMap.erase ext2 tcRaw) envRaw)) m3 := by
                        unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost3; fperm hmPost3
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine v2_ind_tc_dec_r_step hDec hr0 hPost3 fun _ H4 m4 hPost4 => ?_
                          have ⟨_, _, _, _, _, _, _, _, _, hmPost4⟩ := hPost4
                          have hTmp4 : (cell (t := i32) (st + 164#64) 0#32 ⋆
                              (LkTwoZoneExtInv rt H4 LkPersistMap.empty (AllocMap.erase ext2 tcRaw)
                                ⋆
                               cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                               sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                               sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
                               td2.mem (H4, AllocMap.erase ext2 tcRaw) stRaw rt pool envRaw ⋆
                               envData.mem (H4, AllocMap.erase ext2 tcRaw) envRaw)) m4 := by
                            unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost4; fperm hmPost4
                          sym =>
                            fsteps
                            ftactic =>
                              apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val,
                                lkSfTcErrToAdErrSpec]
                              sym =>
                                fsteps
                                ftactic =>
                                  exact hQ 0#64 (lkSfTcErrToAdErr err') H4 (AllocMap.erase ext2
                                    tcRaw) td2 _
                                    (v2_ind_tc_set_err_post hPost4
                                      (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
                                    (fun _ => v2_tcErrToAdErr_ne_zero hteNe) (fun h => absurd rfl h)
                · have ⟨hrNe, hte0⟩ := not_or.mp hFail
                  have hteEq : err' = 0#32 := Classical.not_not.mp hte0
                  subst hteEq
                  have ⟨rE, hrE2⟩ := hrLive hrNe
                  have hrE3 : LiveExprIn H3 r rE :=
                    liveExprIn_mono_on hle23 v2Step
                      (TwoZoneReach.root (by
                        unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hrNe]
                        simp only [↓reduceIte]; omega)) hrE2
                  sym =>
                    fsteps
                    ftactic =>
                      exact hQ r 0#32 H3 (AllocMap.erase ext2 tcRaw) td2 m3 hPost3
                        (fun h => absurd h hrNe) (fun _ => ⟨rfl, rE, hrE3⟩)

theorem lk_v2_ind_tc_ensure_sort_wp (Γ : Env) {rt pool : BitVec 64}
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc"
      (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec sfTcInitSpec
        lkIncSpec))
    (hFree : Γ.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec))
    (hErr : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hTc5 : v2PlainTc5SafeEx Γ rt pool) :
    ∀ xs m Q, lkV2IndTcEnsureSortSpec rt pool xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_tc_ensure_sort.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_v2_ind_tc_ensure_sort]; rintro ⟨st, e, ⟨⟩⟩ m0 Q
    ⟨envRaw, stRaw, lh, ln, tmpErr, H0, ext0, envData, td0, lctxNodes, rest, eE, F,
      hPre0, he0, heR0, hQ⟩
  unfold Func.wp lk_v2_ind_tc_ensure_sort_body
  have ⟨hrtNe, _, _, _, _, _, _, hLctx0, _, _, _, hmPre0⟩ := hPre0
  have hm0 : (cell (t := i32) (st + 164#64) tmpErr ⋆ cell64 (st + 16#64) envRaw ⋆
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆
       sfLocalCtxMem (st + 168#64) lh ln pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ envData.mem (H0, ext0) envRaw)) m0 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem at hmPre0; fperm hmPre0
  sym =>
    fsteps
    ftactic =>
      rename_i mA hmA
      have hPre1 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H0 ext0 envData td0
          lctxNodes rest F mA :=
        v2_ind_tc_pre_set0 hPre0 (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hmA)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_ind_alloc_tc_step hAlloc hPre1
        (fun H1 td1 m1 hPost1 => ?_)
        (fun tcRaw tcCap H1 td1 m1 htcNe htc8Ne hcap120 htcFit hextNone hle01 hEnv1 hTc1
          hVer1 hAr1 hNg1 hLctx1 hInv1 hSplit1 hFr1 hm1 => ?_)
      · have ⟨_, _, _, _, _, _, _, _, _, hmPost1⟩ := hPost1
        have hmOom : (cell (t := i32) (st + 164#64) 0#32 ⋆
            (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆
             cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
             td1.mem (H1, ext0) stRaw rt pool envRaw ⋆ envData.mem (H1, ext0) envRaw)) m1 := by
          unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost1; fperm hmPost1
        sym =>
          fsteps
          ftactic =>
            exact hQ 0#64 15#32 H1 ext0 td1 _
              (v2_ind_tc_set_err_post hPost1 (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
              (fun _ => by decide) (fun h => absurd rfl h)
      · have he1 : LiveExprIn H1 e eE :=
          liveExprIn_mono_on hle01 v2Step heR0 he0
        have heR1 : HeapReach H1 (fun q => 0 < bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)
          q) e :=
          v2_heapReach_mono_leOn hle01 heR0
        have heLive1 : LkLiveObjAtH H1 e := v2_liveExpr_liveObj he1
        sym =>
          fsteps
          ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine hTc5.2.2.2.1
              ⟨hrtNe, htcNe, htc8Ne, by decide, hEnv1, hTc1, hVer1, hAr1, hNg1, hLctx1, hInv1,
                hSplit1, hFr1, hm1⟩ he1 heR1 heLive1 (Or.inr heR1) fun r H2 ext2 m2 hPost2 hrLive =>
                  ?_
            rcases hPost2 with ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
              de1', de2', dnm', hooks', nms', td2, hPres12, _, hEnv2, hTc2, hAr2, hNg2, hInv2,
              hSplit2, hFr2, hm2⟩
            have hmErr : (cell (t := i32) (tcRaw + 72#64) err' ⋆
                (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ cell64 tcRaw stRaw ⋆
                 sfLocalCtxMem (tcRaw + 8#64) lh' ln' lp' ⋆
                 cell (t := i32) (tcRaw + 32#64) ds' ⋆ cell (t := i32) (tcRaw + 36#64) er' ⋆
                 cell64 (tcRaw + 40#64) lps' ⋆ cell64 (tcRaw + 48#64) rd' ⋆
                 cell64 (tcRaw + 56#64) mrd' ⋆ cell64 (tcRaw + 64#64) fuel' ⋆
                 cell (t := i32) (tcRaw + 72#64 + 4#64) pad' ⋆
                 cell64 (tcRaw + 72#64 + 8#64) de1' ⋆ cell64 (tcRaw + 72#64 + 16#64) de2' ⋆
                 cell64 (tcRaw + 72#64 + 24#64) dnm' ⋆ cell64 (tcRaw + 104#64) hooks' ⋆
                 cell64 (tcRaw + 112#64) nms' ⋆
                 td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ envData.mem (H2, ext2) envRaw ⋆
                 region (tcRaw + 120#64) (tcCap - 120) ⋆
                 v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m2 := by
              unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_ind_free_tc_step hFree htcNe hcap120 htcFit hextNone rfl hle01
                  hPres12 hSplit2 hEnv2 hTc2 hAr2 hNg2 hLctx0 hInv2 hFr2
                  (by unfold sfTcMem sfKernelDiagMem; fperm ‹_›) fun H3 m3 hle23 hPost3 => ?_
                by_cases hFail : r = 0#64 ∨ err' ≠ 0#32
                · rcases hFail with rfl | hteNe
                  · have ⟨_, _, _, _, _, _, _, _, _, hmPost3⟩ := hPost3
                    have hTmp : (cell (t := i32) (st + 164#64) 0#32 ⋆
                        (LkTwoZoneExtInv rt H3 LkPersistMap.empty (AllocMap.erase ext2 tcRaw) ⋆
                         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                         sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
                         td2.mem (H3, AllocMap.erase ext2 tcRaw) stRaw rt pool envRaw ⋆
                         envData.mem (H3, AllocMap.erase ext2 tcRaw) envRaw)) m3 := by
                      unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost3; fperm hmPost3
                    by_cases hte0 : err' = 0#32
                    · subst hte0
                      sym =>
                        fsteps
                        ftactic =>
                          exact hQ 0#64 7#32 H3 (AllocMap.erase ext2 tcRaw) td2 _
                            (v2_ind_tc_set_err_post hPost3
                              (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
                            (fun _ => by decide) (fun h => absurd rfl h)
                    · sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val,
                            lkSfTcErrToAdErrSpec]
                          sym =>
                            fsteps
                            ftactic =>
                              exact hQ 0#64 (lkSfTcErrToAdErr err') H3 (AllocMap.erase ext2 tcRaw)
                                td2 _
                                (v2_ind_tc_set_err_post hPost3
                                  (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
                                (fun _ => v2_tcErrToAdErr_ne_zero hte0) (fun h => absurd rfl h)
                  · by_cases hr0 : r = 0#64
                    · subst hr0
                      have ⟨_, _, _, _, _, _, _, _, _, hmPost3⟩ := hPost3
                      have hTmp : (cell (t := i32) (st + 164#64) 0#32 ⋆
                          (LkTwoZoneExtInv rt H3 LkPersistMap.empty (AllocMap.erase ext2 tcRaw) ⋆
                           cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                           sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
                           td2.mem (H3, AllocMap.erase ext2 tcRaw) stRaw rt pool envRaw ⋆
                           envData.mem (H3, AllocMap.erase ext2 tcRaw) envRaw)) m3 := by
                        unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost3; fperm hmPost3
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val,
                            lkSfTcErrToAdErrSpec]
                          sym =>
                            fsteps
                            ftactic =>
                              exact hQ 0#64 (lkSfTcErrToAdErr err') H3 (AllocMap.erase ext2 tcRaw)
                                td2 _
                                (v2_ind_tc_set_err_post hPost3
                                  (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
                                (fun _ => v2_tcErrToAdErr_ne_zero hteNe) (fun h => absurd rfl h)
                    · have ⟨_, _, _, _, _, _, _, _, _, hmPost3⟩ := hPost3
                      have hRt : (cell64 st rt ⋆
                          (LkTwoZoneExtInv rt H3 LkPersistMap.empty (AllocMap.erase ext2 tcRaw) ⋆
                           cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) 0#32 ⋆
                           sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
                           td2.mem (H3, AllocMap.erase ext2 tcRaw) stRaw rt pool envRaw ⋆
                           envData.mem (H3, AllocMap.erase ext2 tcRaw) envRaw)) m3 := by
                        unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost3; fperm hmPost3
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine v2_ind_tc_dec_r_step hDec hr0 hPost3 fun _ H4 m4 hPost4 => ?_
                          have ⟨_, _, _, _, _, _, _, _, _, hmPost4⟩ := hPost4
                          have hTmp4 : (cell (t := i32) (st + 164#64) 0#32 ⋆
                              (LkTwoZoneExtInv rt H4 LkPersistMap.empty (AllocMap.erase ext2 tcRaw)
                                ⋆
                               cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                               sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                               sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
                               td2.mem (H4, AllocMap.erase ext2 tcRaw) stRaw rt pool envRaw ⋆
                               envData.mem (H4, AllocMap.erase ext2 tcRaw) envRaw)) m4 := by
                            unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost4; fperm hmPost4
                          sym =>
                            fsteps
                            ftactic =>
                              apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val,
                                lkSfTcErrToAdErrSpec]
                              sym =>
                                fsteps
                                ftactic =>
                                  exact hQ 0#64 (lkSfTcErrToAdErr err') H4 (AllocMap.erase ext2
                                    tcRaw) td2 _
                                    (v2_ind_tc_set_err_post hPost4
                                      (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
                                    (fun _ => v2_tcErrToAdErr_ne_zero hteNe) (fun h => absurd rfl h)
                · have ⟨hrNe, hte0⟩ := not_or.mp hFail
                  have hteEq : err' = 0#32 := Classical.not_not.mp hte0
                  subst hteEq
                  have ⟨uE, hrE2⟩ := hrLive hrNe
                  have hrE3 : LiveExprIn H3 r (.sort uE) :=
                    liveExprIn_mono_on hle23 v2Step
                      (TwoZoneReach.root (by
                        unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hrNe]
                        simp only [↓reduceIte]; omega)) hrE2
                  sym =>
                    fsteps
                    ftactic =>
                      exact hQ r 0#32 H3 (AllocMap.erase ext2 tcRaw) td2 m3 hPost3
                        (fun h => absurd h hrNe) (fun _ => ⟨rfl, uE, hrE3⟩)

theorem lk_v2_ind_tc_is_def_eq_wp (Γ : Env) {rt pool : BitVec 64}
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc"
      (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec sfTcInitSpec
        lkIncSpec))
    (hFree : Γ.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec))
    (hErr : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hTc5 : v2PlainTc5SafeEx Γ rt pool) :
    ∀ xs m Q, lkV2IndTcIsDefEqSpec rt pool xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_tc_is_def_eq.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_v2_ind_tc_is_def_eq]; rintro ⟨st, t, s, ⟨⟩⟩ m0 Q
    ⟨envRaw, stRaw, lh, ln, tmpErr, H0, ext0, envData, td0, lctxNodes, rest, tE, sE, F,
      hPre0, ht0, htR0, hs0, hsR0, hQ⟩
  unfold Func.wp lk_v2_ind_tc_is_def_eq_body
  have ⟨hrtNe, _, _, _, _, _, _, hLctx0, _, _, _, hmPre0⟩ := hPre0
  have hm0 : (cell (t := i32) (st + 164#64) tmpErr ⋆ cell64 (st + 16#64) envRaw ⋆
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆
       sfLocalCtxMem (st + 168#64) lh ln pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ envData.mem (H0, ext0) envRaw)) m0 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem at hmPre0; fperm hmPre0
  sym =>
    fsteps
    ftactic =>
      rename_i mA hmA
      have hPre1 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H0 ext0 envData td0
          lctxNodes rest F mA :=
        v2_ind_tc_pre_set0 hPre0 (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hmA)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_ind_alloc_tc_step hAlloc hPre1
        (fun H1 td1 m1 hPost1 => ?_)
        (fun tcRaw tcCap H1 td1 m1 htcNe htc8Ne hcap120 htcFit hextNone hle01 hEnv1 hTc1
          hVer1 hAr1 hNg1 hLctx1 hInv1 hSplit1 hFr1 hm1 => ?_)
      · have ⟨_, _, _, _, _, _, _, _, _, hmPost1⟩ := hPost1
        have hmOom : (cell (t := i32) (st + 164#64) 0#32 ⋆
            (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆
             cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
             td1.mem (H1, ext0) stRaw rt pool envRaw ⋆ envData.mem (H1, ext0) envRaw)) m1 := by
          unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost1; fperm hmPost1
        sym =>
          fsteps
          ftactic =>
            exact hQ 0#32 15#32 H1 ext0 td1 _
              (v2_ind_tc_set_err_post hPost1 (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›))
              (Or.inl rfl)
      · have ht1 : LiveExprIn H1 t tE :=
          liveExprIn_mono_on hle01 v2Step htR0 ht0
        have htR1 : HeapReach H1 (fun q => 0 < bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)
          q) t :=
          v2_heapReach_mono_leOn hle01 htR0
        have hs1 : LiveExprIn H1 s sE :=
          liveExprIn_mono_on hle01 v2Step hsR0 hs0
        have hsR1 : HeapReach H1 (fun q => 0 < bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)
          q) s :=
          v2_heapReach_mono_leOn hle01 hsR0
        sym =>
          fsteps
          ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine hTc5.2.2.2.2
              ⟨hrtNe, htcNe, htc8Ne, by decide, hEnv1, hTc1, hVer1, hAr1, hNg1, hLctx1, hInv1,
                hSplit1, hFr1, hm1⟩ ht1 htR1 hs1 hsR1 fun res H2 ext2 m2 hPost2 => ?_
            rcases hPost2 with ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
              de1', de2', dnm', hooks', nms', td2, hPres12, _, hEnv2, hTc2, hAr2, hNg2, hInv2,
              hSplit2, hFr2, hm2⟩
            have hmErr : (cell (t := i32) (tcRaw + 72#64) err' ⋆
                (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ cell64 tcRaw stRaw ⋆
                 sfLocalCtxMem (tcRaw + 8#64) lh' ln' lp' ⋆
                 cell (t := i32) (tcRaw + 32#64) ds' ⋆ cell (t := i32) (tcRaw + 36#64) er' ⋆
                 cell64 (tcRaw + 40#64) lps' ⋆ cell64 (tcRaw + 48#64) rd' ⋆
                 cell64 (tcRaw + 56#64) mrd' ⋆ cell64 (tcRaw + 64#64) fuel' ⋆
                 cell (t := i32) (tcRaw + 72#64 + 4#64) pad' ⋆
                 cell64 (tcRaw + 72#64 + 8#64) de1' ⋆ cell64 (tcRaw + 72#64 + 16#64) de2' ⋆
                 cell64 (tcRaw + 72#64 + 24#64) dnm' ⋆ cell64 (tcRaw + 104#64) hooks' ⋆
                 cell64 (tcRaw + 112#64) nms' ⋆
                 td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ envData.mem (H2, ext2) envRaw ⋆
                 region (tcRaw + 120#64) (tcCap - 120) ⋆
                 v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m2 := by
              unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_ind_free_tc_step hFree htcNe hcap120 htcFit hextNone rfl hle01
                  hPres12 hSplit2 hEnv2 hTc2 hAr2 hNg2 hLctx0 hInv2 hFr2
                  (by unfold sfTcMem sfKernelDiagMem; fperm ‹_›) fun H3 m3 _ hPost3 => ?_
                by_cases hFail : res = 2#32 ∨ err' ≠ 0#32
                · have ⟨_, _, _, _, _, _, _, _, _, hmPost3⟩ := hPost3
                  have hTmp : (cell (t := i32) (st + 164#64) 0#32 ⋆
                      (LkTwoZoneExtInv rt H3 LkPersistMap.empty (AllocMap.erase ext2 tcRaw) ⋆
                       cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                       sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
                       td2.mem (H3, AllocMap.erase ext2 tcRaw) stRaw rt pool envRaw ⋆
                       envData.mem (H3, AllocMap.erase ext2 tcRaw) envRaw)) m3 := by
                    unfold v2IndTcSliceMem v2IndTcOuterMem at hmPost3; fperm hmPost3
                  rcases hFail with rfl | hteNe
                  · by_cases hte0 : err' = 0#32
                    · subst hte0
                      sym =>
                        fsteps
                        ftactic =>
                          exact hQ 0#32 13#32 H3 (AllocMap.erase ext2 tcRaw) td2 _
                            (v2_ind_tc_set_err_post hPost3
                              (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›)) (Or.inl rfl)
                    · sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val,
                            lkSfTcErrToAdErrSpec]
                          sym =>
                            fsteps
                            ftactic =>
                              exact hQ 0#32 (lkSfTcErrToAdErr err') H3 (AllocMap.erase ext2 tcRaw)
                                td2 _
                                (v2_ind_tc_set_err_post hPost3
                                  (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›)) (Or.inl
                                    rfl)
                  · by_cases hr2 : res = 2#32
                    · subst hr2
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val,
                            lkSfTcErrToAdErrSpec]
                          sym =>
                            fsteps
                            ftactic =>
                              exact hQ 0#32 (lkSfTcErrToAdErr err') H3 (AllocMap.erase ext2 tcRaw)
                                td2 _
                                (v2_ind_tc_set_err_post hPost3
                                  (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›)) (Or.inl
                                    rfl)
                    · sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val,
                            lkSfTcErrToAdErrSpec]
                          sym =>
                            fsteps
                            ftactic =>
                              exact hQ 0#32 (lkSfTcErrToAdErr err') H3 (AllocMap.erase ext2 tcRaw)
                                td2 _
                                (v2_ind_tc_set_err_post hPost3
                                  (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm ‹_›)) (Or.inl
                                    rfl)
                · have ⟨hresNe, hte0⟩ := not_or.mp hFail
                  have hteEq : err' = 0#32 := Classical.not_not.mp hte0
                  subst hteEq
                  by_cases hr1 : res = 1#32
                  · subst hr1
                    sym =>
                      fsteps
                      ftactic =>
                        exact hQ 1#32 0#32 H3 (AllocMap.erase ext2 tcRaw) td2 m3 hPost3 (Or.inr rfl)
                  · sym =>
                      fsteps
                      ftactic =>
                        exact hQ 0#32 0#32 H3 (AllocMap.erase ext2 tcRaw) td2 m3 hPost3 (Or.inl rfl)

end

#assert_std3 v2IndTcOuterMem
#assert_std3 v2IndTcSliceMem
#assert_std3 v2IndTcPre
#assert_std3 v2IndTcPost
#assert_std3 v2_extFramed_cell32_upd
#assert_std3 v2_extFramed_cell64_upd
#assert_std3 v2ExtFramed_of_split
#assert_std3 v2EnvExtSplit_of_framedSplit
#assert_std3 v2_cacheBufs_mem_td
#assert_std3 lkV2IndTcWhnfSpec
#assert_std3 lkV2IndTcInferSpec
#assert_std3 lkV2IndTcCheckSpec
#assert_std3 lkV2IndTcEnsureSortSpec
#assert_std3 lkV2IndTcIsDefEqSpec
#assert_std3 lk_v2_ind_tc_whnf_wp
#assert_std3 lk_v2_ind_tc_infer_wp
#assert_std3 lk_v2_ind_tc_check_wp
#assert_std3 lk_v2_ind_tc_ensure_sort_wp
#assert_std3 lk_v2_ind_tc_is_def_eq_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters
