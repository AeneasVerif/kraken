/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb5
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTopBridge
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Live Accel Plug-In Bridge over MR 128 (`SingleFile/UnivV2AccelTcPlugBridge`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) MR 128 bridge primitives for
plugging live hit/miss `lk_sf_v2_accel_cb` directly into `SfMemSafeAccelReachExtOk`:

1. **`SfV2AccelPlugExtInv` (`extMono`, `extFramed`, `hooks`):**
   - Plain `Prop` external resource owning `lkAccelHooksMem`, synced MR 128 Pass-1 `tcSt`
     (`SfTcCaches` + `SfMemSafeCachesWf` + `lkNameGenMem` + `lkTcEnvVerTag`), V2 accel structs,
     `SfNativeBinTableMem`, `array64 singH`, `univPinArrayMem`, and an existential `exBag : Bag`
     for absorbing any stuck-frozen `ex'` residues from `SfV2JitExecSafe`.
2. **Direct `lkEnvLiveMemVerCov` Env Gates (`plug_verifyEnvPinned_envCov`,
   `plug_constProofFastpath_envCov`):**
   - Discharges `lk_sf_verify_env_pinned` and `lk_env_const_proof_fastpath` directly over
     MR 128's exposed `lkEnvLiveMemVerCov`! (Paired with `UnivV2AccelTcPlugStd3` for
     `lk_sf_check_expr_std3` and `UnivV2AccelTcPlugGate` for Pass-1 proof verification.)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugBridge

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone Core.ProofsCoreAlgName
open Env.Spec Env.ProofsEnv Env.Std3CleanCacheWp Env.ProofsUpstreamBase
open TypeChecker.AccelHook TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpCore (t1 t2 t3)
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open Accel.Hook.Spec Accel.Hook.EnvPinned Accel.Hook.ProofGateSpec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL2Api NativeBinCb NativeBinWpCore
open NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open WpDecode (lkSfPinEntriesAt lkSfVerifyEnvPinnedSpec lkSfVerifyEnvPinnedSlow
  lkSfPinsDigest lkSfWorklistMem lkSfPinLoopSpec)
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivModeVTotalSafeBase (lkConstInfoToRo)
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpBase (liveCtor_sep liveCtor_field_cell64)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches SfMapSemOk SfPsetSemOk sfTcCaches_extFramed)
open UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkDecExtCoreSpec_mono lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf
   lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicUnifiedWpBase
  (rcUnit sfMapSlotRc lkEnvLiveMemVerCov lkEnvLiveMemVerCov_to_ver
   lkEnvLiveMemVerCov_mono_on sfTcCachesMapRc)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rcFull rcSupp_sub_add1 rcAdd1_self_pos LkRcInv LkHeapMpzWf
   heapReach_mono_root heapReach_of_heapLeOn liveFootprint_reach)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion lkEnvLiveMemCov LkHeapMpzBoundWf)
open UnivAlgNatRecWpBase (LkHeapMpzBoundLe LkAlgHeapInvLe)
open UnivTcTotalTermBase UnivTcTotalTermEnv
open UnivMpzBoundLeBase UnivMpzBoundLeCoreOps UnivMpzBoundLePin UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase UnivTcBudgetStepMemSafeTop
open UnivV2AccelTcSafeBase UnivV2AccelTcSafeCbCore UnivV2AccelTcSafeTopBridgeBase
open UnivV2AccelTcSafeTopBridge UnivV2AccelTcPlugNb5Rec UnivV2AccelTcPlugNb5Gates
open UnivV2AccelTcPlugNb5 UnivV2AccelTcPlugRo
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcPlugBridge leaked arch imports: {arch.toList}"


/-! ## 1. Pure Monotonicity & Memory Helpers -/

private theorem pb_mem_union_l {m1 m2 m : Mem 64} {q : BitVec 64}
    (hu : m1.union m2 = m) (h : q ∈ m1) : q ∈ m := by
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl h

private theorem pb_mem_union_r {m1 m2 m : Mem 64} {q : BitVec 64}
    (hu : m1.union m2 = m) (h : q ∈ m2) : q ∈ m := by
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inr h

private theorem pb_heapReach_mono_on {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H0 S) H0 H1) :
    ∀ {p : BitVec 64}, HeapReach H0 S p → HeapReach H1 S p := by
  intro p hp; induction hp with
  | root hr => exact TwoZoneReach.root hr
  | step h1 hedge ih =>
    rcases hedge with ⟨tag, objs, sc, ⟨hp0, hns, ⟨o0, hHo, htg, hoth, hpy⟩ | ⟨_, hP, _⟩⟩, hq⟩ |
      ⟨elems, ⟨hp0, hns, ⟨o0, ac, hHo, htg, hpy⟩ | ⟨_, _, _, hP, _⟩⟩, hq⟩
    · obtain ⟨o1, hH1, hpy1, htg1, hoth1, _⟩ := hle _ o0 h1 hHo
      exact TwoZoneReach.step ih (Or.inl ⟨tag, objs, sc,
        ⟨hp0, hns, Or.inl ⟨o1, hH1, htg1 ▸ htg, hoth1 ▸ hoth, hpy1.trans hpy⟩⟩, hq⟩)
    · cases hP
    · obtain ⟨o1, hH1, hpy1, htg1, _, _⟩ := hle _ o0 h1 hHo
      exact TwoZoneReach.step ih (Or.inr ⟨elems,
        ⟨hp0, hns, Or.inl ⟨o1, ac, hH1, htg1 ▸ htg, hpy1.trans hpy⟩⟩, hq⟩)
    · cases hP

private theorem pb_cachesWf_mono_on {H0 H1 : LkHeapMap} {R_pin R_ext : BitVec 64 → Nat}
    {cs : SfTcCaches}
    (hle : LkHeapLeOn (HeapReach H0 (rcSupp R_ext)) H0 H1)
    (hsubM : ∀ q, 0 < sfTcCachesMapRc cs q → 0 < R_ext q)
    (hsubP : ∀ q, 0 < R_pin q → 0 < R_ext q)
    (hcs : SfMemSafeCachesWf H0 R_pin cs) :
    SfMemSafeCachesWf H1 R_pin cs := by
  have hcl : HeapClosed H0 (HeapReach H0 (rcSupp R_ext)) :=
    fun _ _ hSp hedge => TwoZoneReach.step hSp hedge
  have hMapOk : ∀ {es : List Core.ProofsCoreAlgExprMap.LkExprMapEntryVal},
      (∀ e ∈ es, e.state ≠ 0#32 → 0 < R_ext e.key ∧ 0 < R_ext e.val) →
      SfMapSemOk (SfMemSafePairOk H0) es → SfMapSemOk (SfMemSafePairOk H1) es := by
    intro es hIn hSem e he hst
    obtain ⟨kE, vE, hk, hv⟩ := hSem e he hst
    have ⟨hkR, hvR⟩ := hIn e he hst
    exact ⟨kE, vE,
      liveExprIn_mono_on hle hcl (TwoZoneReach.root hkR) hk,
      liveExprIn_mono_on hle hcl (TwoZoneReach.root hvR) hv⟩
  have hPsetOk : ∀ {es : List Core.ProofsCoreAlgExprMap.LkExprPairEntryVal},
      (∀ e ∈ es, e.state ≠ 0#64 → HeapReach H0 (rcSupp R_pin) e.a ∧
        HeapReach H0 (rcSupp R_pin) e.b) →
      SfPsetSemOk (SfMemSafePairOk H0) es → SfPsetSemOk (SfMemSafePairOk H1) es := by
    intro es hReach hSem e he hst
    obtain ⟨aE, bE, ha, hb⟩ := hSem e he hst
    have ⟨haR, hbR⟩ := hReach e he hst
    exact ⟨aE, bE,
      liveExprIn_mono_on hle hcl (heapReach_mono_root hsubP _ haR) ha,
      liveExprIn_mono_on hle hcl (heapReach_mono_root hsubP _ hbR) hb⟩
  have hReachPin : ∀ {es : List Core.ProofsCoreAlgExprMap.LkExprPairEntryVal},
      (∀ e ∈ es, e.state ≠ 0#64 → HeapReach H0 (rcSupp R_pin) e.a ∧
        HeapReach H0 (rcSupp R_pin) e.b) →
      (∀ e ∈ es, e.state ≠ 0#64 → HeapReach H1 (rcSupp R_pin) e.a ∧
        HeapReach H1 (rcSupp R_pin) e.b) := fun hR e he hst =>
    ⟨pb_heapReach_mono_on (hle.anti (heapReach_mono_root hsubP)) (hR e he hst).1,
     pb_heapReach_mono_on (hle.anti (heapReach_mono_root hsubP)) (hR e he hst).2⟩
  have hSlotPos : ∀ {es : List Core.ProofsCoreAlgExprMap.LkExprMapEntryVal}
      {e : Core.ProofsCoreAlgExprMap.LkExprMapEntryVal},
      e ∈ es → e.state ≠ 0#32 → 0 < sfMapSlotRc es e.key ∧ 0 < sfMapSlotRc es e.val := by
    intro es e he hst; induction es with
    | nil => cases he
    | cons x tl ih =>
      rcases List.mem_cons.mp he with rfl | htl
      · simp only [sfMapSlotRc, rcUnit]; rw [ite_eq_left hst, ite_eq_left hst]
        constructor <;> simp <;> omega
      · obtain ⟨h1, h2⟩ := ih htl
        simp only [sfMapSlotRc]; split <;> omega
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, r6, w7, z7, s7, r7, hSlab⟩
  exact ⟨w1, z1,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s1,
    w2, z2,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s2,
    w3, z3,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s3,
    w4, z4,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s4,
    w5, z5,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s5,
    w6, z6, hPsetOk r6 s6, hReachPin r6, w7, z7, hPsetOk r7 s7, hReachPin r7, hSlab⟩

private theorem pb_cell64_det {p v1 v2 : BitVec 64} {m : Mem 64}
    (h1 : ∃ R1, (cell64 p v1 ⋆ R1) m) (h2 : UpCell64 m p v2) : v1 = v2 := by
  obtain ⟨R1, hm1⟩ := h1; obtain ⟨R2, hm2⟩ := h2
  have e1 := loadVal_cell64 hm1; have e2 := loadVal_cell64 hm2
  rw [e1] at e2; exact Option.some.inj e2

private theorem pb_region_split {p : BitVec 64} {n1 n2 n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : n = n1 + n2) (hfit : p.toNat + n ≤ 2 ^ 64) (hm : (region p n ⋆ R) m) :
    (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2 ⋆ R) m := by
  subst hn
  rw [← region_merge_eq (a := p) (n1 := n1) (n2 := n2) (n := n1 + n2) rfl (by omega)] at hm
  fperm hm

private theorem pb_region_merge {p : BitVec 64} {n1 n2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : p.toNat + (n1 + n2) ≤ 2 ^ 64)
    (hm : (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2 ⋆ R) m) :
    (region p (n1 + n2) ⋆ R) m := by
  rw [← region_merge_eq (a := p) (n1 := n1) (n2 := n2) (n := n1 + n2) rfl (by omega)]
  fperm hm

private theorem pb_array64_to_region {a : BitVec 64} {vs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : a.toNat + vs.length * 8 ≤ 2 ^ 64) (hm : (array64 a vs ⋆ R) m) :
    (region a (vs.length * 8) ⋆ R) m := by
  induction vs generalizing a R with
  | nil =>
    simp only [array64, List.length_nil, Nat.zero_mul, region_zero] at hm ⊢; exact hm
  | cons v tl ih =>
    simp only [array64, List.length_cons] at hm hfit ⊢
    have h1 : (region a 8 ⋆ (array64 (a + 8#64) tl ⋆ R)) m :=
      sep_mono (P := cell64 a v) (fun _ hx => cell_to_region (b := 8) hx) (by fperm hm)
    have hfitTl : (a + 8#64).toNat + tl.length * 8 ≤ 2 ^ 64 := by
      by_cases htl0 : tl.length = 0
      · rw [htl0]; have := (a + 8#64).isLt; omega
      · rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : (region (a + 8#64) (tl.length * 8) ⋆ (region a 8 ⋆ R)) m :=
      ih hfitTl (by fperm h1)
    have hmg := pb_region_merge (p := a) (n1 := 8) (n2 := tl.length * 8) (by omega) (by fperm h2)
    rwa [show 8 + tl.length * 8 = (tl.length + 1) * 8 by omega] at hmg

private theorem pb_region_split_u64s {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : a.toNat + n * 8 ≤ 2 ^ 64) (hm : (region a (n * 8) ⋆ R) m) :
    ∃ vs : List (BitVec 64), vs.length = n ∧ (array64 a vs ⋆ R) m := by
  induction n generalizing a R with
  | zero => exact ⟨[], rfl, by simpa [array64, region_zero] using hm⟩
  | succ k ih =>
    have hsp := pb_region_split (p := a) (n1 := 8) (n2 := k * 8) (n := (k + 1) * 8)
      (by omega) hfit hm
    obtain ⟨m8, mR, hu, hd, h8, hmR⟩ := sep_iff.mp (by fperm hsp : (region a 8 ⋆ _) m)
    obtain ⟨bs, hbl, hbm⟩ := h8
    have hc8 : cell64 a (scalarFromBytes i64 bs) m8 := by
      have hrt : scalarToBytes i64 (scalarFromBytes i64 bs) = bs :=
        scalarToBytes_fromBytes i64 rfl bs hbl
      have hEq : bytes a (scalarToBytes i64 (scalarFromBytes i64 bs)) =
          cell64 a (scalarFromBytes i64 bs) := by
        unfold bytes cell64 scalarToBytes toBits; rfl
      rw [← hEq, hrt]; exact hbm.symm
    have h1 := sep_iff.mpr ⟨m8, mR, hu, hd, hc8, hmR⟩
    have hfitK : (a + 8#64).toNat + k * 8 ≤ 2 ^ 64 := by
      by_cases hk0 : k = 0
      · subst hk0; have := (a + 8#64).isLt; omega
      · rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨vs, hvl, hvs⟩ := ih (a := a + 8#64) (R := cell64 a (scalarFromBytes i64 bs) ⋆ R)
      hfitK (by fperm h1)
    exact ⟨scalarFromBytes i64 bs :: vs, by simp [hvl], by simp only [array64]; fperm hvs⟩

private theorem pb_envEntries_to_slots : ∀ (base : BitVec 64) (es : List LkEnvEntryVal) (m : Mem
    64),
    lkEnvEntriesMem base es m →
    lkEnvSlots base (es.map fun e => ⟨e.name, e.hash, e.cinfo, e.state⟩) m
  | _, [], _, h => h
  | base, e :: tl, m, hm => by
    simp only [lkEnvEntriesMem, List.map_cons, lkEnvSlots, LkEnvEntryVal.atPtr,
      LkEnvSlot.atPtr] at hm ⊢
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, pb_envEntries_to_slots _ tl m2 h2⟩

private theorem pb_slots_to_envEntries : ∀ (base : BitVec 64) (es : List LkEnvEntryVal) (m : Mem
    64),
    lkEnvSlots base (es.map fun e => ⟨e.name, e.hash, e.cinfo, e.state⟩) m →
    lkEnvEntriesMem base es m
  | _, [], _, h => h
  | base, e :: tl, m, hm => by
    simp only [lkEnvEntriesMem, List.map_cons, lkEnvSlots, LkEnvEntryVal.atPtr,
      LkEnvSlot.atPtr] at hm ⊢
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, pb_slots_to_envEntries _ tl m2 h2⟩

private theorem pb_envFindSlot_some_occ :
    ∀ (slots : List LkEnvSlot) (kns : Nat → Option LkName) (h : BitVec 64) (nm : LkName)
      (mask idx : BitVec 64) (fuel j : Nat),
      lkEnvFindSlot slots kns h nm mask idx fuel = some j →
      ∃ (hj : j < slots.length), ((slots[j]'hj).state &&& 3#64) = 1#64
  | _, _, _, _, _, _, 0, _, h => by simp [lkEnvFindSlot] at h
  | slots, kns, h, nm, mask, idx, fuel + 1, j, hf => by
    simp only [lkEnvFindSlot] at hf
    split at hf
    · cases hf
    · rename_i s hget
      split at hf
      · cases hf
      · split at hf
        · cases hf; rename_i hst
          obtain ⟨hlt, hseq⟩ := List.getElem?_eq_some_iff.mp hget
          exact ⟨hlt, hseq ▸ hst.1⟩
        · exact pb_envFindSlot_some_occ slots kns h nm mask ((idx + 1#64) &&& mask) fuel j hf

private theorem pb_pinEntriesAt_of_univPinArray {pins : BitVec 64} {pes : List PinEntryTuple}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (univPinArrayMem pins pes ⋆ R) m) :
    lkSfPinEntriesAt pins 0 (pes.map fun e => (e.1, e.2.1, e.2.2.1)) m := by
  have hAux : ∀ (idx : Nat) (xs : List PinEntryTuple) (Rx : Mem 64 → Prop) (mx : Mem 64),
      (univPinArrayMem (pins + BitVec.ofNat 64 (idx * 32)) xs ⋆ Rx) mx →
      lkSfPinEntriesAt pins idx (xs.map fun e => (e.1, e.2.1, e.2.2.1)) mx := by
    intro idx xs; induction xs generalizing idx with
    | nil => intro _ _ _; trivial
    | cons x tl ih =>
      intro Rx mx hmx
      simp only [univPinArrayMem, univPinEntryMem, List.map_cons, lkSfPinEntriesAt] at hmx ⊢
      have hOff : pins + BitVec.ofNat 64 (idx * 32) + 32#64 =
          pins + BitVec.ofNat 64 ((idx + 1) * 32) := by
        rw [BitVec.add_assoc]; congr 1
        rw [Nat.add_mul, Nat.one_mul, BitVec.ofNat_add, BitVec.add_comm]
      rw [hOff] at hmx
      refine ⟨⟨_, by framecalc using hmx⟩, ih (idx + 1) _ mx (by framecalc using hmx)⟩
  exact hAux 0 pes R m (by simpa using hm)

private theorem pb_pinEntriesAt_get {pins : BitVec 64} :
    ∀ {base i : Nat} {ps : List (BitVec 64 × BitVec 64 × BitVec 32)} {m : Mem 64},
      lkSfPinEntriesAt pins base ps m → (hi : i < ps.length) →
      ∃ Rp, (cell64 (pins + BitVec.ofNat 64 ((base + i) * 32)) (ps[i]'hi).1 ⋆
             cell64 (pins + BitVec.ofNat 64 ((base + i) * 32) + 8#64) (ps[i]'hi).2.1 ⋆
             cell (t := i32) (pins + BitVec.ofNat 64 ((base + i) * 32) + 16#64) (ps[i]'hi).2.2 ⋆
             Rp) m
  | _, _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | base, 0, _ :: _, _, hm, _ => by
    simp only [lkSfPinEntriesAt, Nat.add_zero, List.getElem_cons_zero] at hm ⊢
    exact hm.1
  | base, i + 1, _ :: tl, _, hm, hi => by
    simp only [lkSfPinEntriesAt, List.getElem_cons_succ] at hm ⊢
    have h := pb_pinEntriesAt_get hm.2 (Nat.lt_of_succ_lt_succ hi)
    rwa [show base + 1 + i = base + (i + 1) by omega] at h


/-! ## 2. Public `SfV2AccelPlugExtInv` (`extMono`, `extFramed`, `hooks`) -/

public section

/-- **MR 128 Live-Callback External Resource Invariant (`SfV2AccelPlugExtInv`):**
plain `@[expose] def` (`0` new `structure`s!) owning:
- `lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits misses rej`,
- MR 128-synced Pass-1 `tcSt` (`SfTcCaches` + `SfMemSafeCachesWf` + `lkNameGenMem` +
  `lkTcEnvVerTag envP envVer`),
- all V2 accel context structs (`hkCfg`, `mvTrig`, `mctx`, `nbTrig`, `nbCtx`, `actx`),
  `SfNativeBinTableMem ro bins tbl`, `array64 singH shWords`, `univPinArrayMem pins pes`,
  caller `F_outer` (`rawOuter`), and existential `exBag : Bag` absorbing any stuck-frozen `ex'`
  residues from `SfV2JitExecSafe`. -/
@[expose] def SfV2AccelPlugExtInv (ro : RoState) (bins : List VerifiedNativeBin)
    (rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
     pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec : BitVec 64)
    (R_env : BitVec 64 → Nat)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob) (shWords : List (BitVec 64))
    (rest : Bag) (rawOuter : AllocMap) (F_outer : Mem 64 → Prop) (inHook : BitVec 32)
    (H : LkHeapMap) (R_ext : BitVec 64 → Nat) (A_ext : AllocMap) (m : Mem 64) : Prop :=
  LkExtFramed rawOuter F_outer ∧
  (∀ q, 0 < R_env q → 0 < rest q) ∧
  LkMpzAllocClosedOn H (rcSupp rest) ∧
  ∃ (exBag : Bag) (hits misses rej : BitVec 64)
    (tcCs : SfTcCaches) (R_pin : BitVec 64 → Nat)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
    (t0 t1 : BitVec 32) (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
    (nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64),
    R_ext = bagAdd exBag
      (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p) rest) ∧
    A_ext = allocMapUnion tcCs.bufLive rawOuter ∧
    actx ≠ 0#64 ∧ tcSt ≠ 0#64 ∧ hkCfg ≠ 0#64 ∧ mvTrig ≠ 0#64 ∧
    mctx ≠ 0#64 ∧ nbTrig ≠ 0#64 ∧ nbCtx ≠ 0#64 ∧
    pins ≠ 0#64 ∧ 1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pes.length = np.toNat ∧
    tbl ≠ 0#64 ∧ 1 ≤ bins.length ∧ bins.length ≤ 1024 ∧ singH ≠ 0#64 ∧
    shWords.length = bins.length ∧
    sbaH ≠ 0#64 ∧ zbaH ≠ 0#64 ∧ u64H ≠ 0#64 ∧ pExec ≠ 0#64 ∧
    SfMemSafeCachesWf H R_pin tcCs ∧
    LiveNameIn H ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
    ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev roH pm cw csH pes mvM ∧
    (∃ headE : LkExpr,
      lkDecodeModel.den (H, AllocMap.empty) u64H (.expr headE) ∧
      lkDataIsGround headE.data = true) ∧
    (∃ sbaE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) sbaH (.expr sbaE)) ∧
    (∃ zbaE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) zbaH (.expr zbaE)) ∧
    (∀ sh ∈ shWords, sh ≠ 0#64 →
      ∃ shE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) sh (.expr shE)) ∧
    SfV2RootsIn rsl ev roH pm cw csH sbaH zbaH u64H pes shWords rest ∧
    (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
     cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
     lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
     cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
     lkSfHookCfgMem hkCfg rsl ev pins np ⋆
     lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
     lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
     lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
     lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 bins.length) nbTrig singH
       sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
     lkSfV2AccelCtxMem actx mctx nbCtx ⋆
     SfNativeBinTableMem ro bins tbl ⋆
     array64 singH shWords ⋆
     univPinArrayMem pins pes ⋆
     F_outer) m

/-- Unconditional monotonicity (`extMono`) of `SfV2AccelPlugExtInv` under ANY
`LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1`. -/
theorem sfV2AccelPlugExtInv_mono {ro : RoState} {bins : List VerifiedNativeBin}
    {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
     pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec : BitVec 64}
    {R_env : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop} {inHook : BitVec 32}
    {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat} {A0 : AllocMap} {m0 : Mem 64}
    (hle : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1)
    (hExt : SfV2AccelPlugExtInv ro bins rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig
      mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec R_env pes mvM
      shWords rest rawOuter F_outer inHook H0 R0 A0 m0) :
    SfV2AccelPlugExtInv ro bins rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx
      nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec R_env pes mvM
      shWords rest rawOuter F_outer inHook H1 R0 A0 m0 := by
  rcases hExt with ⟨hFrO, hEnvSub, hAllocCl, exBag, hits, misses, rej, tcCs, R_pin, ngPfx, ngIdx,
    pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hReq, hAeq, hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx,
    hPins, hNp1, hNpLe, hPesL, hTbl, hB1, hBLe, hSingH, hShL, hSba, hZba, hU64, hExec,
    hCsWf, hNg, hNgIdx, hDen, hHead, hSbaD, hZbaD, hShD, hRoots, hm⟩
  have hSubM : ∀ q, 0 < sfTcCachesMapRc tcCs q → 0 < R0 q := fun q hq => by
    rw [hReq]; simp only [bagAdd]; omega
  have hSubP : ∀ q, 0 < R_pin q → 0 < R0 q := fun q hq => by
    rw [hReq]; simp only [bagAdd]; omega
  have hSubRest : ∀ q, 0 < rest q → 0 < R0 q := fun q hq => by
    rw [hReq]; simp only [bagAdd]; omega
  have hNgPos : 0 < R0 ngPfx := by rw [hReq]; simp only [bagAdd, rcUnit]; simp; omega
  have hclR0 : HeapClosed H0 (HeapReach H0 (rcSupp R0)) :=
    fun _ _ hSp hedge => TwoZoneReach.step hSp hedge
  have hDenPres : ∀ q v, 0 < rest q → lkDecodeModel.den (H0, AllocMap.empty) q v →
      lkDecodeModel.den (H1, AllocMap.empty) q v := fun q v hq hd =>
    lkDecodeDenNz_mono_on hle hclR0 (TwoZoneReach.root (hSubRest q hq)) hd
  refine ⟨hFrO, hEnvSub, lkMpzAllocClosedOn_mono (hle.anti (heapReach_mono_root hSubRest)) hAllocCl,
    exBag, hits, misses, rej, tcCs, R_pin, ngPfx, ngIdx, pfxNm,
    t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hReq, hAeq, hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx,
    hPins, hNp1, hNpLe, hPesL, hTbl, hB1, hBLe, hSingH, hShL, hSba, hZba, hU64, hExec,
    pb_cachesWf_mono_on hle hSubM hSubP hCsWf,
    liveNameIn_mono_on hle hclR0 (TwoZoneReach.root hNgPos) hNg, hNgIdx,
    modeVBlobDen_preserve_of_den hDen hDenPres hRoots.1,
    let ⟨hE, hD, hG⟩ := hHead; ⟨hE, hDenPres _ _ hRoots.2.2.2.1 hD, hG⟩,
    let ⟨sE, hD⟩ := hSbaD; ⟨sE, hDenPres _ _ hRoots.2.1 hD⟩,
    let ⟨zE, hD⟩ := hZbaD; ⟨zE, hDenPres _ _ hRoots.2.2.1 hD⟩,
    fun sh hmem hne =>
      let ⟨shE, hD⟩ := hShD sh hmem hne; ⟨shE, hDenPres _ _ (hRoots.2.2.2.2 sh hmem hne) hD⟩,
    hRoots, hm⟩

/-- Exact allocation framing (`extFramed`) of `SfV2AccelPlugExtInv`. -/
theorem sfV2AccelPlugExtInv_framed {ro : RoState} {bins : List VerifiedNativeBin}
    {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
     pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec : BitVec 64}
    {R_env : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop} {inHook : BitVec 32}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {A0 : AllocMap} {m0 : Mem 64}
    (hExt : SfV2AccelPlugExtInv ro bins rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig
      mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec R_env pes mvM
      shWords rest rawOuter F_outer inHook H0 R0 A0 m0) :
    LkExtFramed A0 (Eq m0) := by
  rcases hExt with ⟨hFrO, _, _, _, _, _, _, tcCs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hAeq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hCsWf, _, _, _, _, _, _, _, _, hm⟩
  intro q c hqc mx hmx; subst hmx
  rw [hAeq] at hqc
  unfold allocMapUnion at hqc
  cases hcs : tcCs.bufLive q with
  | some c1 =>
    have hFrCs := sfMemSafeCachesWf_extFramed (st := tcSt) hCsWf
    obtain ⟨mC, _, hu, _, hC, _⟩ := sep_iff.mp (by fperm hm : (tcCs.mem tcSt ⋆ _) m0)
    exact pb_mem_union_l hu (hFrCs q c1 hcs mC hC)
  | none =>
    rw [hcs] at hqc
    obtain ⟨mO, _, hu, _, hO, _⟩ := sep_iff.mp (by fperm hm : (F_outer ⋆ _) m0)
    exact pb_mem_union_l hu (hFrO q c hqc mO hO)

/-- Extracts `lkAccelHooksMem` and re-packs updated `(hits, misses, rej)` inside
`SfV2AccelPlugExtInv`. -/
theorem sfV2AccelPlugExtInv_hooks {ro : RoState} {bins : List VerifiedNativeBin}
    {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
     pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec : BitVec 64}
    {R_env : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop} {inHook : BitVec 32}
    {H : LkHeapMap} {R_ext : BitVec 64 → Nat} {A_ext : AllocMap} {mExt : Mem 64}
    (hExt : SfV2AccelPlugExtInv ro bins rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig
      mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec R_env pes mvM
      shWords rest rawOuter F_outer inHook H R_ext A_ext mExt) :
    ∃ hits misses rej F_ext,
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆ F_ext) mExt ∧
      ∀ inH' hi' mi' rj' mExt',
        (lkAccelHooksMem hooks pAccelCb actx inH' 1#32 hi' mi' rj' ⋆ F_ext) mExt' →
        SfV2AccelPlugExtInv ro bins rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig
          mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec R_env pes
          mvM shWords rest rawOuter F_outer inH' H R_ext A_ext mExt' := by
  rcases hExt with ⟨hFrO, hEnvSub, hAllocCl, exBag, hits, misses, rej, tcCs, R_pin, ngPfx, ngIdx,
    pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hReq, hAeq, hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx,
    hPins, hNp1, hNpLe, hPesL, hTbl, hB1, hBLe, hSingH, hShL, hSba, hZba, hU64, hExec,
    hCsWf, hNg, hNgIdx, hDen, hHead, hSbaD, hZbaD, hShD, hRoots, hm⟩
  exact ⟨hits, misses, rej, _, by fperm hm, fun inH' hi' mi' rj' mExt' hm' =>
    ⟨hFrO, hEnvSub, hAllocCl, exBag, hi', mi', rj', tcCs, R_pin, ngPfx, ngIdx, pfxNm,
      t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
      hReq, hAeq, hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx,
      hPins, hNp1, hNpLe, hPesL, hTbl, hB1, hBLe, hSingH, hShL, hSba, hZba, hU64, hExec,
      hCsWf, hNg, hNgIdx, hDen, hHead, hSbaD, hZbaD, hShD, hRoots, by fperm hm'⟩⟩


/-! ## 3. Direct `lkEnvLiveMemVerCov` Env Gates (`verify_env_pinned`, `const_proof_fastpath`) -/

private theorem pb_bytes_same_dom {a : BitVec 64} {bs1 bs2 : List UInt8} {m1 m2 : Mem 64}
    (hlen : bs1.length = bs2.length) (h1 : bytes a bs1 m1) (h2 : bytes a bs2 m2) :
    ∀ q, q ∈ m1 → q ∈ m2 := by
  intro q hq
  change bs1.At a = m1 at h1; change bs2.At a = m2 at h2; subst h1; subst h2
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs1 a q).mp hq
  exact (mem_At_iff bs2 a _).mpr ⟨i, hlen ▸ hi, rfl⟩

private theorem pb_qi_bit0_eq (qi : BitVec 32) (np : BitVec 64) :
    ((((qi &&& 0xFFFF#32) ||| 0x200#32) ||| (np.setWidth 32 <<< 16#32)) &&& 1#32) =
      (qi &&& 1#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  by_cases hi0 : i = 0
  · subst hi0; simp
  · simp [hi0]

private theorem pb_envCov_split_cells {H : LkHeapMap} {R_env : BitVec 64 → Nat}
    {envP envVer : BitVec 64} {lkenv : LkEnv} {mEnv : Mem 64}
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv) :
    ∃ (es cap upGen : BitVec 64) (qi : BitVec 32) (slots : List LkEnvEntryVal)
      (Rem : Mem 64 → Prop),
      envP ≠ 0#64 ∧
      slots.length = cap.toNat ∧
      (cap ≠ 0#64 → es ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59) ∧
      (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
        HeapReach H (rcSupp R_env) ent.name ∧ HeapReach H (rcSupp R_env) ent.cinfo ∧
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
      (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆ cell (t := i32) (envP + 32#64) qi ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (envP + 48#64) 0#64 ⋆
       cell64 (envP + 56#64) upGen ⋆ Rem) mEnv ∧
      (cap ≠ 0#64 → ∃ Rs, (lkEnvSlots es (slots.map fun e =>
        ⟨e.name, e.hash, e.cinfo, e.state⟩) ⋆ Rs) mEnv) ∧
      (∀ fl' up' mEnv',
        (fl' &&& 1#32) = (qi &&& 1#32) →
        (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆ cell (t := i32) (envP + 32#64) fl' ⋆
         cell64 (envP + 40#64) envVer ⋆ cell64 (envP + 48#64) 0#64 ⋆
         cell64 (envP + 56#64) up' ⋆ Rem) mEnv' →
        lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv' ∧ ∀ q, q ∈ mEnv → q ∈ mEnv') := by
  obtain ⟨⟨henvNe, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hqi, htl, hlen, hcapNe, hOcc, hCompl, hmE⟩, hUpVer, hCapPow⟩ := hmEnv
  have hveq : ver = envVer := pb_cell64_det ⟨_, by fperm hmE⟩ hUpVer; subst ver
  obtain ⟨mFixed, mRem, huR, hdR, hmFix, hmRem⟩ := sep_iff.mp
    (by unfold lkEnvStructMem at hmE; fperm hmE :
      ((cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆ cell (t := i32) (envP + 32#64) qi ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (envP + 48#64) 0#64 ⋆
        cell64 (envP + 56#64) upGen) ⋆
       (cell64 (envP + 16#64) len ⋆ cell64 (envP + 24#64) tomb ⋆
        cell (t := i32) (envP + 36#64) tl ⋆
        (if cap = 0#64 then emp else lkEnvEntriesMem es slots))) mEnv)
  refine ⟨es, cap, upGen, qi, slots, Eq mRem, henvNe, hlen,
    fun hcap0 => by
      have ⟨Rc, hRc⟩ : ∃ Rc, (cell64 (envP + 8#64) cap ⋆ Rc) mEnv :=
        ⟨_, by unfold lkEnvStructMem at hmE; fperm hmE⟩
      exact ⟨hcapNe hcap0, hCapPow cap Rc hRc hcap0⟩,
    hOcc, by have h0 := sep_iff.mpr ⟨mFixed, mRem, huR, hdR, hmFix, rfl⟩; fperm h0,
    fun hcap0 => by
      rw [ite_eq_right hcap0] at hmE
      have h1 := sep_mono (P := lkEnvEntriesMem es slots)
        (fun _ hx => pb_envEntries_to_slots es slots _ hx) (by fperm hmE)
      exact ⟨_, by fperm h1⟩,
    fun fl' up' mEnv' hbit0 hmE' => ?_⟩
  obtain ⟨mFix', mRem', huR', hdR', hmFix', hEqR⟩ := sep_iff.mp
    (by fperm hmE' : ((cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆
      cell (t := i32) (envP + 32#64) fl' ⋆ cell64 (envP + 40#64) envVer ⋆
      cell64 (envP + 48#64) 0#64 ⋆ cell64 (envP + 56#64) up') ⋆ Eq mRem) mEnv')
  subst hEqR
  have hmE'' : (lkEnvStructMem envP es cap len tomb fl' tl ⋆ cell64 (envP + 40#64) envVer ⋆
      cell64 (envP + 48#64) 0#64 ⋆ cell64 (envP + 56#64) up' ⋆
      (if cap = 0#64 then emp else lkEnvEntriesMem es slots)) mEnv' := by
    have h0 := sep_iff.mpr ⟨mFix', mRem, huR', hdR', hmFix', hmRem⟩
    unfold lkEnvStructMem; fperm h0
  have hCov' : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv' := by
    refine ⟨⟨henvNe, es, cap, len, tomb, envVer, up', fl', tl, slots,
      by rw [hbit0]; exact hqi, htl, hlen, hcapNe, hOcc, hCompl, hmE''⟩,
      ⟨_, by fperm hmE''⟩, fun c Rc hRc hc0 => ?_⟩
    have hcEq : c = cap := pb_cell64_det ⟨Rc, hRc⟩
      ⟨_, by unfold lkEnvStructMem at hmE''; fperm hmE''⟩
    subst hcEq
    have ⟨Rc0, hRc0⟩ : ∃ Rc0, (cell64 (envP + 8#64) c ⋆ Rc0) mEnv :=
      ⟨_, by unfold lkEnvStructMem at hmE; fperm hmE⟩
    exact hCapPow c Rc0 hRc0 hc0
  have hDom64 : ∀ {p v1 v2 : BitVec 64} {m1 m2 : Mem 64},
      cell64 p v1 m1 → cell64 p v2 m2 → ∀ q, q ∈ m1 → q ∈ m2 :=
    fun h1 h2 => pb_bytes_same_dom (by simp [Int.toBytes_length]) h1 h2
  have hDom32 : ∀ {p : BitVec 64} {v1 v2 : BitVec 32} {m1 m2 : Mem 64},
      cell (t := i32) p v1 m1 → cell (t := i32) p v2 m2 → ∀ q, q ∈ m1 → q ∈ m2 :=
    fun h1 h2 => pb_bytes_same_dom (by simp [Int.toBytes_length]) h1 h2
  have hDom6 : ∀ {p1 p2 p3 p4 p5 p6 : BitVec 64} {v1 v2 v4 v5 v6 v6' : BitVec 64}
      {v3 v3' : BitVec 32} {mA mB : Mem 64},
      (cell64 p1 v1 ⋆ cell64 p2 v2 ⋆ cell (t := i32) p3 v3 ⋆ cell64 p4 v4 ⋆
        cell64 p5 v5 ⋆ cell64 p6 v6) mA →
      (cell64 p1 v1 ⋆ cell64 p2 v2 ⋆ cell (t := i32) p3 v3' ⋆ cell64 p4 v4 ⋆
        cell64 p5 v5 ⋆ cell64 p6 v6') mB → ∀ q, q ∈ mA → q ∈ mB := by
    intro p1 p2 p3 p4 p5 p6 v1 v2 v4 v5 v6 v6' v3 v3' mA mB hA hB q hq
    obtain ⟨a1, a6, huA6, _, hA5, ha6⟩ := sep_iff.mp hA
    obtain ⟨b1, b6, huB6, _, hB5, hb6⟩ := sep_iff.mp hB
    obtain ⟨a2, a5, huA5, _, hA4, ha5⟩ := sep_iff.mp hA5
    obtain ⟨b2, b5, huB5, _, hB4, hb5⟩ := sep_iff.mp hB5
    obtain ⟨a3, a4, huA4, _, hA3, ha4⟩ := sep_iff.mp hA4
    obtain ⟨b3, b4, huB4, _, hB3, hb4⟩ := sep_iff.mp hB4
    obtain ⟨a4x, a3x, huA3, _, hA2, ha3⟩ := sep_iff.mp hA3
    obtain ⟨b4x, b3x, huB3, _, hB2, hb3⟩ := sep_iff.mp hB3
    obtain ⟨a1x, a2x, huA2, _, ha1, ha2⟩ := sep_iff.mp hA2
    obtain ⟨b1x, b2x, huB2, _, hb1, hb2⟩ := sep_iff.mp hB2
    have hMemOr : ∀ {x y z : Mem 64}, x.union y = z → q ∈ z → q ∈ x ∨ q ∈ y := fun hu hz => by
      rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hz; exact hz
    rcases hMemOr huA6 hq with h5 | h6
    · refine pb_mem_union_l huB6 ?_
      rcases hMemOr huA5 h5 with h4 | h5'
      · refine pb_mem_union_l huB5 ?_
        rcases hMemOr huA4 h4 with h3 | h4'
        · refine pb_mem_union_l huB4 ?_
          rcases hMemOr huA3 h3 with h2 | h3'
          · refine pb_mem_union_l huB3 ?_
            rcases hMemOr huA2 h2 with h1 | h2'
            · exact pb_mem_union_l huB2 (hDom64 ha1 hb1 q h1)
            · exact pb_mem_union_r huB2 (hDom64 ha2 hb2 q h2')
          · exact pb_mem_union_r huB3 (hDom32 ha3 hb3 q h3')
        · exact pb_mem_union_r huB4 (hDom64 ha4 hb4 q h4')
      · exact pb_mem_union_r huB5 (hDom64 ha5 hb5 q h5')
    · exact pb_mem_union_r huB6 (hDom64 ha6 hb6 q h6)
  refine ⟨hCov', fun q hq => ?_⟩
  rw [← huR, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hq
  rcases hq with h1 | h2
  · exact pb_mem_union_l huR' (hDom6 hmFix hmFix' q h1)
  · exact pb_mem_union_r huR' h2

/-- **Direct `lkEnvLiveMemVerCov` Discharge of REAL `lk_sf_verify_env_pinned`
(`plug_verifyEnvPinned_envCov`):**
works for ANY `lkEnvLiveMemVerCov` (empty or populated, NO `depth ≤ 64`, NO `rawLive`),
preserving `LkTwoZoneExtInv`, `lkEnvLiveMemVerCov`, and `∀ q, q ∈ mEnv → q ∈ mEnv'`! -/
theorem plug_verifyEnvPinned_envCov {M : Nat} {rt envP envVer pins np : BitVec 64}
    {lkenv : LkEnv} {R_env R_tot : BitVec 64 → Nat} {A_tot : AllocMap}
    {S_okRoot : BitVec 64 → Prop}
    {pes : List PinEntryTuple} {mvPins : List UnivPinSpec}
    {H : LkHeapMap} {mEnv m : Mem 64} {F : Mem 64 → Prop} {Q : Post [i32]}
    (hrt0 : rt ≠ 0#64) (hnpLe : np.toNat ≤ 256) (hpesLen : pes.length = np.toNat)
    (hPinsDen : PinsDen lkDecodeModel (H, AllocMap.empty) pes mvPins)
    (hAlg : LkAlgHeapInvLe M H R_tot)
    (hAllocCl : LkMpzAllocClosedOn H S_okRoot)
    (hEnvSub : ∀ q, 0 < R_env q → S_okRoot q)
    (hPinsSub : ∀ pe ∈ pes, S_okRoot pe.2.1)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv ⋆
           univPinArrayMem pins pes ⋆ F) m)
    (hOut : ∀ (ok : BitVec 32) (mEnv' m' : Mem 64),
      lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv' →
      (∀ q, q ∈ mEnv → q ∈ mEnv') →
      (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv' ⋆
       univPinArrayMem pins pes ⋆ F) m' →
      Q (ok, ()) m') :
    lkCps lkSfVerifyEnvPinnedRealSpec (rt, envP, pins, np, ()) Q m := by
  obtain ⟨es, cap, upGen, qi, slots, Rem, henv0, hlen, hCapOk, hOcc,
    hmFix, hmSlots, hRepEnv⟩ := pb_envCov_split_cells hmEnv
  have hmLiftEnv : ∀ {P : Mem 64 → Prop} {mX : Mem 64} {RX : Mem 64 → Prop},
      P mEnv → (Eq mEnv ⋆ RX) mX → (P ⋆ RX) mX := fun hP hmX =>
    sep_mono (P := Eq mEnv) (fun _ h => h ▸ hP) hmX
  have hmCells0 := hmLiftEnv hmFix (by fperm hm)
  dsimp only [lkSfVerifyEnvPinnedRealSpec, lkSfVerifyEnvPinnedSpec, lkCps]
  rw [ite_eq_right (fun h => h.elim hrt0 henv0)]
  refine ⟨0#64, _, by framecalc using hmCells0, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  by_cases hpn : pins = 0#64 ∨ np = 0#64
  · rw [ite_eq_left hpn]; exact hOut 0#32 mEnv m hmEnv (fun _ h => h) hm
  rw [ite_eq_right hpn]; have ⟨hpins0, hnp0⟩ := not_or.mp hpn
  have hnpLe65 : (65535#64 : BitVec 64).ult np = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not]
    rw [show (65535#64 : BitVec 64).toNat = 65535 from rfl]; omega
  -- Split `LkTwoZoneExtInv` into `Eq mObjOk ⋆ Eq mObjBad` (`LkDecodeObjsRo (lkHeapGoodMpz H)`!)
  obtain ⟨w, mObjOk, mObjBad, hRoOk, hBad, hmSp, hRepackSp⟩ :=
    plug_twoZoneExt_split_goodMpz hAlg (by fperm hm)
  have hBackTZ : ∀ rgs' (RX : Mem 64 → Prop) m',
      (MultiHeapInv rt rgs' w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       Eq mObjOk ⋆ Eq mObjBad ⋆ RX) m' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ RX) m' := fun rgs' RX m' hm' =>
    hRepackSp rgs' RX m' (by framecalc using hm')
  have hSlow : ∀ (pinKey : BitVec 64),
      lkSfVerifyEnvPinnedSlow lkEnvPinsCacheSetSpec c0MheapMallocSpec c0MheapFreeSpec
        lkSfEnvFindLocalSpec lkRoCheckPinEntrySpec rt envP pins np pinKey m Q := by
    intro pinKey
    let RtKeep : Mem 64 → Prop :=
      lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ Eq mEnv ⋆
      univPinArrayMem pins pes ⋆ F
    refine ⟨w.regs, w.live, RtKeep, by dsimp only [RtKeep]; framecalc using hmSp,
      fun raw m1 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', rawCap, _, hraw0, _, hcapGe, _, _, _, hfitRaw, hrawNone, hm1⟩
    · dsimp only; rw [ite_eq_left rfl]
      exact hOut 0#32 mEnv m1 hmEnv (fun _ h => h)
        (by have h := hBackTZ w.regs (Eq mEnv ⋆ univPinArrayMem pins pes ⋆ F) m1
              (by dsimp only [RtKeep] at hm1; framecalc using hm1); fperm h)
    dsimp only; rw [ite_eq_right hraw0]
    have h2072 : (2072#64 : BitVec 64).toNat = 2072 := rfl; rw [h2072] at hcapGe
    have hspCap := pb_region_split (p := raw) (n1 := 2072) (n2 := rawCap - 2072) (n := rawCap)
      (by omega) (by omega) (by fperm hm1 : (region raw rawCap ⋆ _) m1)
    have hsp24 := pb_region_split (p := raw) (n1 := 24) (n2 := 2048) (n := 2072)
      (by decide) (by omega) (by fperm hspCap : (region raw 2072 ⋆ _) m1)
    obtain ⟨wsHdr, hwsHL, hm1a⟩ := pb_region_split_u64s (a := raw) (n := 3) (by omega)
      (by fperm hsp24)
    rcases wsHdr with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try (simp at hwsHL)
    simp only [array64, sep_emp, BitVec.add_assoc] at hm1a
    refine ⟨w0, w1, w2, _, by unfold lkSfWorklistMem; framecalc using hm1a, fun m2 hm2 => ?_⟩
    obtain ⟨wsP, hwsPL, hm2p⟩ := pb_region_split_u64s (a := raw + 24#64) (n := 256)
      (by rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega)
      (by fperm hm2 : (region (raw + 24#64) (256 * 8) ⋆ _) m2)
    have hm2w : (worklistMem raw (raw + 24#64) 128#64 65536#64 wsP ⋆
        MultiHeapInv rt regs' (w.live.insert raw rawCap) ⋆
        region (raw + 2072#64) (rawCap - 2072) ⋆ RtKeep) m2 := by
      unfold lkSfWorklistMem at hm2p; unfold worklistMem; dsimp only [RtKeep] at hm2p ⊢
      framecalc using hm2p
    let psTriples := pes.map fun e => (e.1, e.2.1, e.2.2.1)
    refine ⟨psTriples, by simp [psTriples, hpesLen], by omega, ?_⟩
    have hAfterLoop : ∀ (ok : BitVec 32) (ws' : List (BitVec 64)) (m3 : Mem 64),
        ws'.length = 256 →
        (worklistMem raw (raw + 24#64) 128#64 65536#64 ws' ⋆
         MultiHeapInv rt regs' (w.live.insert raw rawCap) ⋆
         region (raw + 2072#64) (rawCap - 2072) ⋆ RtKeep) m3 →
        lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m4 =>
          if ok ≠ 0#32 ∧ pinKey ≠ 0#64 then
            lkCps lkEnvPinsCacheSetSpec (envP, pinKey, np, ()) (fun () m5 => Q (ok, ()) m5) m4
          else Q (ok, ()) m4) m3 := by
      intro ok ws' m3 hwsL' hm3
      unfold worklistMem at hm3
      have hreg24 := pb_array64_to_region (a := raw) (vs := [raw + 24#64, 128#64, 65536#64])
        (by simp; omega)
        (show (array64 raw [raw + 24#64, 128#64, 65536#64] ⋆ _) m3 by
          simp only [array64, sep_emp, BitVec.add_assoc]; framecalc using hm3)
      have hreg2048 := pb_array64_to_region (a := raw + 24#64) (vs := ws')
        (by rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
                Nat.mod_eq_of_lt (by omega), hwsL']; omega)
        (show (array64 (raw + 24#64) ws' ⋆ _) m3 by framecalc using hreg24)
      rw [hwsL'] at hreg2048
      have hreg2072 := pb_region_merge (p := raw) (n1 := 24) (n2 := 2048) (by omega)
        (by fperm hreg2048)
      have hregFull := pb_region_merge (p := raw) (n1 := 2072) (n2 := rawCap - 2072)
        (by omega) (by fperm hreg2072)
      rw [Nat.add_sub_of_le hcapGe] at hregFull
      refine ⟨regs', w.live.insert raw rawCap, RtKeep, ?_⟩
      rw [ite_eq_right hraw0]
      refine ⟨rawCap, AllocMap.insert_self _ _ _,
        by dsimp only [RtKeep] at hregFull ⊢; framecalc using hregFull,
        fun regs'' m4 _ hm4 => ?_⟩
      have her : AllocMap.erase (w.live.insert raw rawCap) raw = w.live := by
        funext q; by_cases hq : q = raw
        · subst hq; simp [AllocMap.erase, hrawNone]
        · simp [AllocMap.erase, AllocMap.insert, hq]
      rw [her] at hm4
      have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv ⋆
          univPinArrayMem pins pes ⋆ F) m4 := by
        have h := hBackTZ regs'' (Eq mEnv ⋆ univPinArrayMem pins pes ⋆ F) m4
          (by dsimp only [RtKeep] at hm4; framecalc using hm4)
        fperm h
      dsimp only
      by_cases hset : ok ≠ 0#32 ∧ pinKey ≠ 0#64
      · rw [ite_eq_left hset]; dsimp only [lkEnvPinsCacheSetSpec, lkCps]; rw [ite_eq_right henv0]
        have hmCells4 := hmLiftEnv hmFix (by fperm hm4')
        refine ⟨0#64, _, by framecalc using hmCells4, ?_⟩
        rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
        rw [ite_eq_right (by intro h; rcases h with h | h | h; exact hset.2 h; exact hnp0 h
                             exact absurd h (by rw [hnpLe65]; decide))]
        refine ⟨qi, upGen, _, by framecalc using hmCells4, ?_⟩
        by_cases hcv0 : (qi &&& 0x100#32) = 0#32
        · rw [ite_eq_left hcv0]; exact hOut ok mEnv m4 hmEnv (fun _ h => h) hm4'
        · rw [ite_eq_right hcv0]; intro m5 hm5
          let fl' := ((qi &&& 0xFFFF#32) ||| 0x200#32) ||| (np.setWidth 32 <<< 16#32)
          obtain ⟨mEnv', mR5, hu5, hd5, hmE5, hmR5⟩ := sep_iff.mp
            (by fperm hm5 : ((cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆
              cell (t := i32) (envP + 32#64) fl' ⋆ cell64 (envP + 40#64) envVer ⋆
              cell64 (envP + 48#64) 0#64 ⋆ cell64 (envP + 56#64) pinKey ⋆ Rem) ⋆ _) m5)
          obtain ⟨hCov', hDom'⟩ := hRepEnv fl' pinKey mEnv' (pb_qi_bit0_eq qi np) hmE5
          have hm5' : (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv' ⋆
              univPinArrayMem pins pes ⋆ F) m5 := by
            have h := sep_iff.mpr ⟨mEnv', mR5, hu5, hd5, rfl, hmR5⟩; fperm h
          exact hOut ok mEnv' m5 hCov' hDom' hm5'
      · rw [ite_eq_right hset]; exact hOut ok mEnv m4 hmEnv (fun _ h => h) hm4'
    have hfuel : ∀ (n idx : Nat), pes.length - idx ≤ n →
        ∀ wsCur mCur, idx ≤ pes.length → wsCur.length = 256 →
        (worklistMem raw (raw + 24#64) 128#64 65536#64 wsCur ⋆
         MultiHeapInv rt regs' (w.live.insert raw rawCap) ⋆
         region (raw + 2072#64) (rawCap - 2072) ⋆ RtKeep) mCur →
        lkSfPinLoopSpec lkSfEnvFindLocalSpec lkRoCheckPinEntrySpec envP pins raw idx
          (psTriples.drop idx) mCur (fun (ok, ()) m3 =>
            lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m4 =>
              if ok ≠ 0#32 ∧ pinKey ≠ 0#64 then
                lkCps lkEnvPinsCacheSetSpec (envP, pinKey, np, ()) (fun () m5 => Q (ok, ()) m5) m4
              else Q (ok, ()) m4) m3) := by
      intro n; induction n with
      | zero =>
        intro idx hidx wsCur mCur _ hwsL hmC
        rw [List.drop_eq_nil_of_le (by dsimp only [psTriples]; rw [List.length_map]; omega)]
        exact hAfterLoop 1#32 wsCur mCur hwsL hmC
      | succ k ih =>
        intro idx hidx wsCur mCur hle hwsL hmC
        by_cases hlt : idx < pes.length
        · have hltT : idx < psTriples.length := by simpa [psTriples] using hlt
          rw [List.drop_eq_getElem_cons hltT]
          have hpeAt := pb_pinEntriesAt_of_univPinArray
            (by dsimp only [RtKeep] at hmC; fperm hmC : (univPinArrayMem pins pes ⋆ _) mCur)
          obtain ⟨Rp, hmPin⟩ := pb_pinEntriesAt_get hpeAt hltT
          rw [Nat.zero_add] at hmPin
          have hElemEq : psTriples[idx]'hltT =
              ((pes[idx]'hlt).1, (pes[idx]'hlt).2.1, (pes[idx]'hlt).2.2.1) := by simp [psTriples]
          rw [hElemEq] at hmPin ⊢
          dsimp only [lkSfPinLoopSpec]
          refine ⟨⟨_, by framecalc using hmPin⟩, ?_⟩
          have hpesEq : pes.length = mvPins.length := hPinsDen.1
          obtain ⟨hnmNe, _, _, _, hnmDen, hciExpDen, _⟩ := hPinsDen.2 idx hlt (by omega)
          dsimp only [lkSfEnvFindLocalSpec, lkCps]
          rw [ite_eq_right (fun h => h.elim henv0 hnmNe)]
          have hmCellsC := hmLiftEnv hmFix (by dsimp only [RtKeep] at hmC; fperm hmC)
          refine ⟨es, cap, _, by framecalc using hmCellsC, ?_⟩
          by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
          · rw [ite_eq_left hloc]
            obtain ⟨_, hpow, hcapLt⟩ := hCapOk hloc.1
            obtain ⟨Rs0, hmSl0⟩ := hmSlots hloc.1
            have hmSlM : ∃ Rs, (lkEnvSlots es (slots.map fun e =>
                ⟨e.name, e.hash, e.cinfo, e.state⟩) ⋆ Rs) mCur := by
              have h1 := hmLiftEnv hmSl0 (by dsimp only [RtKeep] at hmC; fperm hmC)
              exact ⟨_, by fperm h1⟩
            obtain ⟨Rs, hmSl⟩ := hmSlM
            have hmObjC : (Eq mObjOk ⋆ Eq mObjBad ⋆
              (worklistMem raw (raw + 24#64) 128#64 65536#64 wsCur ⋆
                MultiHeapInv rt regs' (w.live.insert raw rawCap) ⋆
                region (raw + 2072#64) (rawCap - 2072) ⋆ lkRtMetaMem rt w.rm ⋆
                lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
                Eq mEnv ⋆ univPinArrayMem pins pes ⋆ F)) mCur := by
              dsimp only [RtKeep] at hmC; framecalc using hmC
            let slotsS : List LkEnvSlot := slots.map fun e => ⟨e.name, e.hash, e.cinfo, e.state⟩
            have hSlOcc : ∀ (j : Nat) (hj : j < slotsS.length),
                ((slotsS[j]'hj).state &&& 3#64) = 1#64 →
                HeapReach H (rcSupp R_env) (slotsS[j]'hj).cinfo ∧
                ∃ (nm : LkName) (ci : LkConstInfo),
                  LiveNameIn H (slotsS[j]'hj).name nm ∧ (slotsS[j]'hj).hash = nm.hash ∧
                  LiveCInfoIn H (slotsS[j]'hj).cinfo ci := by
              intro j hj hst
              have hj' : j < slots.length := by simpa [slotsS] using hj
              have hst' : ((slots[j]'hj').state &&& 3#64) = 1#64 := by simpa [slotsS] using hst
              obtain ⟨_, hrcCi, nm, ci, hnm, hh, hci, _, _⟩ :=
                hOcc (slots[j]'hj') (List.getElem_mem hj') hst'
              exact ⟨by simpa [slotsS] using hrcCi, nm, ci, by simpa [slotsS] using hnm,
                by simpa [slotsS] using hh, by simpa [slotsS] using hci⟩
            let kns : Nat → Option LkName := fun j =>
              if hj : j < slotsS.length then
                if hst : ((slotsS[j]'hj).state &&& 3#64) = 1#64 then
                  some (hSlOcc j hj hst).2.choose
                else none
              else none
            have hMeta : LkEnvSlotsMeta mCur slotsS kns := fun j hj hst => by
              have hsp := (hSlOcc j hj hst).2.choose_spec
              obtain ⟨ci, hnm, _, _⟩ := hsp
              have hup := plug_liveName_to_upNameAt hRoOk hBad hAlg.2.2.2.2.1 hmObjC hnm
              exact ⟨_, by simp [kns, hj, hst], UpNameAt.ne_zero hup, hup⟩
            refine ⟨slotsS, kns, (mvPins[idx]'(by omega)).name, Rs, hpow, hcapLt,
              by simpa [slotsS] using hlen, hmSl,
              plug_liveName_to_upNameAt hRoOk hBad hAlg.2.2.2.2.1 hmObjC hnmDen.2, hMeta, ?_⟩
            cases hfs : lkEnvFindSlot slotsS kns (mvPins[idx]'(by omega)).name.hash
                (mvPins[idx]'(by omega)).name (cap - 1#64)
                ((mvPins[idx]'(by omega)).name.hash &&& (cap - 1#64)) cap.toNat with
            | none =>
              dsimp only; rw [ite_eq_left rfl]; exact hAfterLoop 0#32 wsCur mCur hwsL hmC
            | some j =>
              dsimp only
              obtain ⟨hjLt, hjSt⟩ := pb_envFindSlot_some_occ slotsS kns _ _ _ _ _ j hfs
              have hgetEq : slotsS[j]! = slotsS[j]'hjLt := by
                rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]; rfl
              rw [hgetEq]
              obtain ⟨hGotReach, _, gotCiVal, _, _, hGotCi⟩ := hSlOcc j hjLt hjSt
              have hGotNe0 : (slotsS[j]'hjLt).cinfo ≠ 0#64 := by
                cases gotCiVal with
                | axInfo _ => rcases hGotCi with ⟨_, hc, _⟩; exact hc.1
                | defnInfo _ => rcases hGotCi with ⟨_, hc, _⟩; exact hc.1
                | thmInfo _ => rcases hGotCi with ⟨_, hc, _⟩; exact hc.1
                | opaqueInfo _ => rcases hGotCi with ⟨_, hc, _⟩; exact hc.1
                | quotInfo _ => rcases hGotCi with ⟨_, hc, _⟩; exact hc.1
                | inductInfo _ => rcases hGotCi with ⟨_, hc, _⟩; exact hc.1
                | ctorInfo _ => rcases hGotCi with ⟨_, hc, _⟩; exact hc.1
                | recInfo _ => rcases hGotCi with ⟨_, hc, _⟩; exact hc.1
              rw [ite_eq_right hGotNe0]
              refine ⟨⟨_, by framecalc using hmPin⟩, ?_⟩
              have hGotCiOk : LiveCInfoIn (lkHeapGoodMpz H) (slotsS[j]'hjLt).cinfo gotCiVal :=
                plug_liveCInfo_to_goodMpz_reach hAlg.1 hAllocCl
                  (heapReach_mono_root hEnvSub _ hGotReach) hGotCi
              have hExpCiOk : LiveCInfoIn (lkHeapGoodMpz H) (pes[idx]'hlt).2.1
                  (mvPins[idx]'(by omega)).expected :=
                plug_liveCInfo_to_goodMpz hAlg.1 hAllocCl
                  (hPinsSub (pes[idx]'hlt) (List.getElem_mem hlt)) hciExpDen.2
              refine ⟨mObjOk, lkConstInfoToRo gotCiVal,
                lkConstInfoToRo (mvPins[idx]'(by omega)).expected,
                raw + 24#64, 128#64, 65536#64, wsCur, _,
                lkDecodeObjsRo_roConstInfo hRoOk hGotCiOk,
                lkDecodeObjsRo_roConstInfo hRoOk hExpCiOk,
                hraw0, by rw [hwsL]; decide, by decide,
                by dsimp only [RtKeep] at hmC; framecalc using hmC,
                fun pok ws' m2 hwsL' _ _ hm2 => ?_⟩
              dsimp only
              by_cases hpok : pok = 0#32
              · rw [ite_eq_left hpok]
                exact hAfterLoop 0#32 ws' m2 (by omega)
                  (by dsimp only [RtKeep]; framecalc using hm2)
              · rw [ite_eq_right hpok]
                exact ih (idx + 1) (by omega) ws' m2 (by omega) (by omega)
                  (by dsimp only [RtKeep]; framecalc using hm2)
          · rw [ite_eq_right hloc]; rw [ite_eq_left rfl]
            exact hAfterLoop 0#32 wsCur mCur hwsL hmC
        · rw [List.drop_eq_nil_of_le (by dsimp only [psTriples]; rw [List.length_map]; omega)]
          exact hAfterLoop 1#32 wsCur mCur hwsL hmC
    exact hfuel pes.length 0 (by omega) wsP m2 (Nat.zero_le _) hwsPL hm2w
  dsimp only [lkEnvCleanValidSpec]; rw [ite_eq_right henv0]
  refine ⟨0#64, _, by framecalc using hmCells0, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  refine ⟨qi, _, by framecalc using hmCells0, ?_⟩
  by_cases hcv : (if (qi &&& 0x100#32) ≠ 0#32 then 1#32 else 0#32) ≠ 0#32 ∧
      np.ule 65535#64 = true
  · rw [ite_eq_left hcv]
    refine ⟨pes.map fun e => (e.1, e.2.1, e.2.2.1), by simp [hpesLen],
      pb_pinEntriesAt_of_univPinArray (by fperm hm), ?_⟩
    dsimp only [lkEnvPinsCacheHitSpec]; rw [ite_eq_right henv0]
    refine ⟨0#64, _, by framecalc using hmCells0, ?_⟩
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    have hpkNe : lkSfPinsDigest pins (pes.map fun e => (e.1, e.2.1, e.2.2.1)) ≠ 0#64 := by
      intro hz; unfold lkSfPinsDigest at hz
      have hb := congrArg (fun x : BitVec 64 => x.getLsbD 0) hz; simp at hb
    rw [ite_eq_right (by intro h; rcases h with h | h | h; exact hpkNe h; exact hnp0 h
                         exact absurd h (by rw [hnpLe65]; decide))]
    refine ⟨qi, _, by framecalc using hmCells0, ?_⟩
    by_cases hfl : (qi &&& 0x100#32) = 0#32 ∨ (qi &&& 0x200#32) = 0#32
    · rw [ite_eq_left hfl]; rw [ite_eq_right (by decide)]; exact hSlow _
    rw [ite_eq_right hfl]
    by_cases hcnt : (qi >>> 16#32).zeroExtend 64 ≠ np
    · rw [ite_eq_left hcnt]; rw [ite_eq_right (by decide)]; exact hSlow _
    rw [ite_eq_right hcnt]
    refine ⟨upGen, _, by framecalc using hmCells0, ?_⟩
    by_cases hhit : upGen = lkSfPinsDigest pins (pes.map fun e => (e.1, e.2.1, e.2.2.1))
    · rw [ite_eq_left hhit]; rw [ite_eq_left (by decide)]
      exact hOut 1#32 mEnv m hmEnv (fun _ h => h) hm
    · rw [ite_eq_right hhit]; rw [ite_eq_right (by decide)]; exact hSlow _
  · rw [ite_eq_right hcv]; exact hSlow 0#64

/-- **Direct `lkEnvLiveMemVerCov` Discharge of REAL `lk_env_const_proof_fastpath`
(`plug_constProofFastpath_envCov`):**
works for ANY `lkEnvLiveMemVerCov` (empty or populated, NO `depth ≤ 64`, NO `rawLive`),
preserving `H` and `mEnv` completely untouched! -/
theorem plug_constProofFastpath_envCov {M : Nat} {rt envP envVer proofO expTy : BitVec 64}
    {lkenv : LkEnv} {R_env R_tot : BitVec 64 → Nat} {A_tot : AllocMap}
    {H : LkHeapMap} {proofE expE : LkExpr} {mEnv m : Mem 64} {F : Mem 64 → Prop} {Q : Post [i32]}
    (hrt0 : rt ≠ 0#64) (hAlg : LkAlgHeapInvLe M H R_tot)
    (hB : LkHeapMpzBoundWfOnReach H (rcSupp R_tot))
    (hEnvSub : ∀ q, 0 < R_env q → 0 < R_tot q)
    (hExpPos : 0 < R_tot expTy)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hPrf : LiveExprIn H proofO proofE) (hExp : LiveExprIn H expTy expE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv ⋆ F) m)
    (hOut : ∀ (fp : BitVec 32) (m' : Mem 64),
      (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv ⋆ F) m' → Q (fp, ()) m') :
    lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
      (rt, 0#64, envP, proofO, expTy, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨es, cap, _, qi, slots, _, henv0, hlen, hCapOk, hOcc,
    hmFix, hmSlots, _⟩ := pb_envCov_split_cells hmEnv
  have hmLiftEnv : ∀ {P : Mem 64 → Prop} {mX : Mem 64} {RX : Mem 64 → Prop},
      P mEnv → (Eq mEnv ⋆ RX) mX → (P ⋆ RX) mX := fun hP hmX =>
    sep_mono (P := Eq mEnv) (fun _ h => h ▸ hP) hmX
  have hmCells := hmLiftEnv hmFix (by fperm hm)
  dsimp only [lkEnvConstProofFastpathSpec, scCps, lkEnvCleanValidSpec]
  rw [ite_eq_right henv0]
  refine ⟨0#64, _, by framecalc using hmCells, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  refine ⟨qi, _, by framecalc using hmCells, ?_⟩
  let cv : BitVec 32 := if (qi &&& 0x100#32) ≠ 0#32 then 1#32 else 0#32
  by_cases hbad : cv = 0#32 ∨ proofO = 0#64 ∨ (proofO &&& 1#64) ≠ 0#64 ∨
      expTy = 0#64 ∨ (expTy &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hbad]; exact hOut 0#32 m hm
  rw [ite_eq_right hbad]
  have ⟨hcvNe0, hb1⟩ := not_or.mp hbad
  have ⟨hpoNe0, hb2⟩ := not_or.mp hb1
  have ⟨hpoEv, hb3⟩ := not_or.mp hb2
  have ⟨hexpNe0, _⟩ := not_or.mp hb3
  have hpoNs : isTaggedScalar proofO = false := by
    unfold isTaggedScalar; simp [Classical.not_not.mp hpoEv]
  obtain ⟨w, mObjOk, mObjBad, hRoOk, hBad, hmSp, hRepackSp⟩ :=
    plug_twoZoneExt_split_goodMpz hAlg (by fperm hm)
  have hinv : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hAlg.2.2.2.2.2.1
  have hTagCtor : ∀ {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty p tag objs sc →
      ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧ hdr.tag.toNat = tag ∧
        (∀ i (hi : i < objs.length),
          ∃ Ri, (cell64 (p + 8#64 + BitVec.ofNat 64 (i * 8)) (objs[i]'hi) ⋆ Ri) m) := by
    intro p tag objs sc hc
    obtain ⟨hdr, Rh, htg, _, _, hmH⟩ := liveCtor_sep hinv hc
    refine ⟨hdr, _, by fperm hmH, htg, fun i hi => ?_⟩
    rw [show p + 8#64 + BitVec.ofNat 64 (i * 8) = p + BitVec.ofNat 64 (8 + i * 8) by
      rw [BitVec.add_assoc]; congr 1; rw [BitVec.ofNat_add]]
    exact liveCtor_field_cell64 hinv hc hi
  have hPrfTag : ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr proofO hdr ⋆ Rh) m ∧
      (hdr.tag.setWidth 32 = 4#32 →
        ∃ (cNm usP : BitVec 64) (nmVal : LkName),
          (∃ R0, (cell64 (proofO + 8#64) cNm ⋆ R0) m) ∧
          (∃ R1, (cell64 (proofO + 16#64) usP ⋆ R1) m) ∧
          LiveNameIn H cNm nmVal) := by
    have mkNe4 : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
        t ≠ 4 → LkTwoZoneCtor H LkPersistMap.empty proofO t objs sc →
        ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
          (LeanObjHdr.bytesRep.atPtr proofO hdr ⋆ Rh) m ∧
          (hdr.tag.setWidth 32 = 4#32 →
            ∃ (cNm usP : BitVec 64) (nmVal : LkName),
              (∃ R0, (cell64 (proofO + 8#64) cNm ⋆ R0) m) ∧
              (∃ R1, (cell64 (proofO + 16#64) usP ⋆ R1) m) ∧
              LiveNameIn H cNm nmVal) := fun {t objs sc} hne hc => by
      obtain ⟨hdr, Rh, hmH, ht, _⟩ := hTagCtor hc
      refine ⟨hdr, Rh, hmH, fun h4 => False.elim (hne ?_)⟩
      have h4n := congrArg BitVec.toNat h4; simp at h4n; omega
    cases proofE with
    | const nmVal usVal =>
      rcases hPrf with ⟨cNm, usP, hc, hnm, _⟩
      obtain ⟨hdr, Rh, hmH, _, hf⟩ := hTagCtor hc
      refine ⟨hdr, Rh, hmH, fun _ => ⟨cNm, usP, nmVal, ?_, ?_, hnm⟩⟩
      · simpa using hf 0 (by simp)
      · obtain ⟨R1, h1⟩ := hf 1 (by simp)
        rw [show proofO + 8#64 + BitVec.ofNat 64 (1 * 8) = proofO + 16#64 by bv_omega] at h1
        exact ⟨R1, h1⟩
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
      rcases hPrf with ⟨_, hc, _⟩; exact mkNe4 (by decide) hc
    | app _ _ | mdata _ _ =>
      rcases hPrf with ⟨_, _, hc, _⟩; exact mkNe4 (by decide) hc
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases hPrf with ⟨_, _, _, hc, _⟩; exact mkNe4 (by decide) hc
    | letE _ _ _ _ _ =>
      rcases hPrf with ⟨_, _, _, _, hc, _⟩; exact mkNe4 (by decide) hc
  obtain ⟨pHdr, RpH, hmPH, hIsConst⟩ := hPrfTag
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by simp [hpoNs])]
  refine ⟨pHdr, RpH, hmPH, ?_⟩
  by_cases htg4 : pHdr.tag.setWidth 32 ≠ 4#32
  · rw [ite_eq_left htg4]; exact hOut 0#32 m hm
  rw [ite_eq_right htg4]
  obtain ⟨cNm, usP, nmVal, ⟨R0, hm0⟩, ⟨R1, hm1⟩, hNmL⟩ := hIsConst (Classical.not_not.mp htg4)
  dsimp only [lkCtorGetSpec]
  refine ⟨usP, R1, ?_, ?_⟩
  · rw [show proofO + 8#64 + (BitVec.setWidth 64 (1#32 : BitVec 32) <<< (3 : Nat)) =
        proofO + 16#64 by bv_omega]; exact hm1
  by_cases hus : usP ≠ 1#64
  · rw [ite_eq_left hus]; exact hOut 0#32 m hm
  rw [ite_eq_right hus]
  refine ⟨cNm, R0, ?_, ?_⟩
  · rw [show proofO + 8#64 + (BitVec.setWidth 64 (0#32 : BitVec 32) <<< (3 : Nat)) =
        proofO + 8#64 by bv_omega]; exact hm0
  dsimp only [lkEnvFindCleanCinfoSpec, scCps, lkEnvCleanValidSpec]
  rw [ite_eq_right henv0]
  refine ⟨0#64, _, by framecalc using hmCells, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  refine ⟨qi, _, by framecalc using hmCells, ?_⟩
  have hNmNe0 : cNm ≠ 0#64 := by
    cases nmVal with
    | anonymous => cases hNmL; decide
    | str _ _ => rcases hNmL with ⟨_, _, hc, _, _⟩; exact hc.1
    | num _ _ => rcases hNmL with ⟨_, _, hc, _, _⟩; exact hc.1
  rw [ite_eq_right (fun h => h.elim hcvNe0 hNmNe0)]
  refine ⟨es, cap, _, by framecalc using hmCells, ?_⟩
  by_cases hce : cap = 0#64 ∨ es = 0#64
  · rw [ite_eq_left hce]; rw [ite_eq_left rfl]; exact hOut 0#32 m hm
  rw [ite_eq_right hce]; have ⟨hcap0, _⟩ := not_or.mp hce
  obtain ⟨_, hpow, hcapLt⟩ := hCapOk hcap0
  obtain ⟨Rs0, hmSl0⟩ := hmSlots hcap0
  obtain ⟨Rs, hmSl⟩ : ∃ Rs, (lkEnvSlots es (slots.map fun e =>
      ⟨e.name, e.hash, e.cinfo, e.state⟩) ⋆ Rs) m :=
    ⟨_, by have h1 := hmLiftEnv hmSl0 (by fperm hm); fperm h1⟩
  let slotsS : List LkEnvSlot := slots.map fun e => ⟨e.name, e.hash, e.cinfo, e.state⟩
  have hSlOcc : ∀ (j : Nat) (hj : j < slotsS.length),
      ((slotsS[j]'hj).state &&& 3#64) = 1#64 →
      HeapReach H (rcSupp R_env) (slotsS[j]'hj).cinfo ∧
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H (slotsS[j]'hj).name nm ∧ (slotsS[j]'hj).hash = nm.hash ∧
        LiveCInfoIn H (slotsS[j]'hj).cinfo ci := by
    intro j hj hst
    have hj' : j < slots.length := by simpa [slotsS] using hj
    have hst' : ((slots[j]'hj').state &&& 3#64) = 1#64 := by simpa [slotsS] using hst
    obtain ⟨_, hrcCi, nm, ci, hnm, hh, hci, _, _⟩ :=
      hOcc (slots[j]'hj') (List.getElem_mem hj') hst'
    exact ⟨by simpa [slotsS] using hrcCi, nm, ci, by simpa [slotsS] using hnm,
      by simpa [slotsS] using hh, by simpa [slotsS] using hci⟩
  let kns : Nat → Option LkName := fun j =>
    if hj : j < slotsS.length then
      if hst : ((slotsS[j]'hj).state &&& 3#64) = 1#64 then some (hSlOcc j hj hst).2.choose
      else none
    else none
  have hMeta : LkEnvSlotsMeta m slotsS kns := fun j hj hst => by
    obtain ⟨ci, hnm, _, _⟩ := (hSlOcc j hj hst).2.choose_spec
    have hup := plug_liveName_to_upNameAt hRoOk hBad hAlg.2.2.2.2.1 (by fperm hmSp) hnm
    exact ⟨_, by simp [kns, hj, hst], UpNameAt.ne_zero hup, hup⟩
  refine ⟨slotsS, kns, nmVal, Rs, hpow, hcapLt, by simpa [slotsS] using hlen, hmSl,
    plug_liveName_to_upNameAt hRoOk hBad hAlg.2.2.2.2.1 (by fperm hmSp) hNmL, hMeta, ?_⟩
  cases hfs : lkEnvFindSlot slotsS kns nmVal.hash nmVal (cap - 1#64)
      (nmVal.hash &&& (cap - 1#64)) cap.toNat with
  | none => dsimp only; rw [ite_eq_left rfl]; exact hOut 0#32 m hm
  | some j =>
    dsimp only
    obtain ⟨hjLt, hjSt⟩ := pb_envFindSlot_some_occ slotsS kns _ _ _ _ _ j hfs
    have hgetEq : slotsS[j]! = slotsS[j]'hjLt := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]; rfl
    rw [hgetEq]
    by_cases hcln : ((slotsS[j]'hjLt).state &&& 0x0000000100000000#64) = 0#64
    · simp only [hcln, ne_eq, not_true_eq_false, ↓reduceIte]; exact hOut 0#32 m hm
    rw [ite_eq_left hcln]
    obtain ⟨hCiReachEnv, _, ciVal, _, _, hCiL⟩ := hSlOcc j hjLt hjSt
    have hCiReach : HeapReach H (rcSupp R_tot) (slotsS[j]'hjLt).cinfo :=
      heapReach_mono_root hEnvSub _ hCiReachEnv
    have hCiNe0 : (slotsS[j]'hjLt).cinfo ≠ 0#64 := by
      cases ciVal with
      | axInfo _ => rcases hCiL with ⟨_, hc, _⟩; exact hc.1
      | defnInfo _ => rcases hCiL with ⟨_, hc, _⟩; exact hc.1
      | thmInfo _ => rcases hCiL with ⟨_, hc, _⟩; exact hc.1
      | opaqueInfo _ => rcases hCiL with ⟨_, hc, _⟩; exact hc.1
      | quotInfo _ => rcases hCiL with ⟨_, hc, _⟩; exact hc.1
      | inductInfo _ => rcases hCiL with ⟨_, hc, _⟩; exact hc.1
      | ctorInfo _ => rcases hCiL with ⟨_, hc, _⟩; exact hc.1
      | recInfo _ => rcases hCiL with ⟨_, hc, _⟩; exact hc.1
    rw [ite_eq_right hCiNe0]
    have hFromCval : ∀ {vp cvp : BitVec 64} {cval : LkConstantVal}
        {tag0 : Nat} {vpTail : List (BitVec 64)} {vpSc : List UInt8},
        LkTwoZoneCtor H LkPersistMap.empty (slotsS[j]'hjLt).cinfo tag0 [vp] [] →
        LkTwoZoneCtor H LkPersistMap.empty vp 0 (cvp :: vpTail) vpSc →
        LkConstantVal.Realizes H LkPersistMap.empty cval cvp →
        ∃ (lpsP ctyP : BitVec 64) (R1 R2 R3 R4 : Mem 64 → Prop),
          (cell64 ((slotsS[j]'hjLt).cinfo + 8#64) vp ⋆ R1) m ∧ (cell64 (vp + 8#64) cvp ⋆ R2) m ∧
          (cell64 (cvp + 16#64) lpsP ⋆ R3) m ∧ (cell64 (cvp + 24#64) ctyP ⋆ R4) m ∧
          LiveExprIn H ctyP cval.type ∧ HeapReach H (rcSupp R_tot) ctyP := by
      intro vp cvp cval tag0 vpTail vpSc hciC hvpC hcvR
      obtain ⟨_, _, _, _, hciGet⟩ := hTagCtor hciC
      obtain ⟨_, _, _, _, hvpGet⟩ := hTagCtor hvpC
      rcases hcvR with ⟨np, lp, tp, hcvC, _, _, htyLive⟩
      obtain ⟨_, _, _, _, hcvGet⟩ := hTagCtor hcvC
      obtain ⟨R1, hR1⟩ := hciGet 0 (by simp)
      obtain ⟨R2, hR2⟩ := hvpGet 0 (by simp)
      obtain ⟨R3, hR3⟩ := hcvGet 1 (by simp)
      obtain ⟨R4, hR4⟩ := hcvGet 2 (by simp)
      have hRvp : HeapReach H (rcSupp R_tot) vp :=
        TwoZoneReach.step hCiReach (Or.inl ⟨tag0, [vp], [], hciC, by simp⟩)
      have hRcvp : HeapReach H (rcSupp R_tot) cvp :=
        TwoZoneReach.step hRvp (Or.inl ⟨0, cvp :: vpTail, vpSc, hvpC, by simp⟩)
      have hRtp : HeapReach H (rcSupp R_tot) tp :=
        TwoZoneReach.step hRcvp (Or.inl ⟨0, [np, lp, tp], [], hcvC, by simp⟩)
      exact ⟨lp, tp, R1, R2, R3, R4, by simpa using hR1, by simpa using hR2,
        by simpa [BitVec.add_assoc] using hR3, by simpa [BitVec.add_assoc] using hR4, htyLive, hRtp⟩
    have hCiFields : ∃ (vp cvp lpsP ctyP : BitVec 64) (R1 R2 R3 R4 : Mem 64 → Prop)
        (tyE : LkExpr),
        (cell64 ((slotsS[j]'hjLt).cinfo + 8#64) vp ⋆ R1) m ∧ (cell64 (vp + 8#64) cvp ⋆ R2) m ∧
        (cell64 (cvp + 16#64) lpsP ⋆ R3) m ∧ (cell64 (cvp + 24#64) ctyP ⋆ R4) m ∧
        LiveExprIn H ctyP tyE ∧ HeapReach H (rcSupp R_tot) ctyP := by
      cases ciVal with
      | axInfo v =>
        rcases hCiL with ⟨vp, hciC, cvp, hvpC, hcvR⟩
        obtain ⟨lp, tp, R1, R2, R3, R4, h1, h2, h3, h4, ht, hrt⟩ := hFromCval hciC hvpC hcvR
        exact ⟨vp, cvp, lp, tp, R1, R2, R3, R4, _, h1, h2, h3, h4, ht, hrt⟩
      | defnInfo v =>
        rcases hCiL with ⟨vp, hciC, cvp, _, _, _, hvpC, hcvR, _⟩
        obtain ⟨lp, tp, R1, R2, R3, R4, h1, h2, h3, h4, ht, hrt⟩ := hFromCval hciC hvpC hcvR
        exact ⟨vp, cvp, lp, tp, R1, R2, R3, R4, _, h1, h2, h3, h4, ht, hrt⟩
      | thmInfo v =>
        rcases hCiL with ⟨vp, hciC, cvp, _, _, hvpC, hcvR, _⟩
        obtain ⟨lp, tp, R1, R2, R3, R4, h1, h2, h3, h4, ht, hrt⟩ := hFromCval hciC hvpC hcvR
        exact ⟨vp, cvp, lp, tp, R1, R2, R3, R4, _, h1, h2, h3, h4, ht, hrt⟩
      | opaqueInfo v =>
        rcases hCiL with ⟨vp, hciC, cvp, _, _, hvpC, hcvR, _⟩
        obtain ⟨lp, tp, R1, R2, R3, R4, h1, h2, h3, h4, ht, hrt⟩ := hFromCval hciC hvpC hcvR
        exact ⟨vp, cvp, lp, tp, R1, R2, R3, R4, _, h1, h2, h3, h4, ht, hrt⟩
      | quotInfo v =>
        rcases hCiL with ⟨vp, hciC, cvp, hvpC, hcvR⟩
        obtain ⟨lp, tp, R1, R2, R3, R4, h1, h2, h3, h4, ht, hrt⟩ := hFromCval hciC hvpC hcvR
        exact ⟨vp, cvp, lp, tp, R1, R2, R3, R4, _, h1, h2, h3, h4, ht, hrt⟩
      | inductInfo v =>
        rcases hCiL with ⟨vp, hciC, _, cvp, _, _, _, _, _, hvpC, hcvR, _⟩
        obtain ⟨lp, tp, R1, R2, R3, R4, h1, h2, h3, h4, ht, hrt⟩ := hFromCval hciC hvpC hcvR
        exact ⟨vp, cvp, lp, tp, R1, R2, R3, R4, _, h1, h2, h3, h4, ht, hrt⟩
      | ctorInfo v =>
        rcases hCiL with ⟨vp, hciC, cvp, _, _, _, _, hvpC, hcvR, _⟩
        obtain ⟨lp, tp, R1, R2, R3, R4, h1, h2, h3, h4, ht, hrt⟩ := hFromCval hciC hvpC hcvR
        exact ⟨vp, cvp, lp, tp, R1, R2, R3, R4, _, h1, h2, h3, h4, ht, hrt⟩
      | recInfo v =>
        rcases hCiL with ⟨vp, hciC, cvp, _, _, _, _, _, _, hvpC, hcvR, _⟩
        obtain ⟨lp, tp, R1, R2, R3, R4, h1, h2, h3, h4, ht, hrt⟩ := hFromCval hciC hvpC hcvR
        exact ⟨vp, cvp, lp, tp, R1, R2, R3, R4, _, h1, h2, h3, h4, ht, hrt⟩
    obtain ⟨vp, cvp, lpsP, ctyP, R1, R2, R3, R4, tyE, h1, h2, h3, h4, hCtyLive, hCtyReach⟩ :=
      hCiFields
    dsimp only [lkCinfoCValFieldSpec]
    refine ⟨vp, cvp, lpsP, R1, R2, R3, h1, h2, h3, ?_⟩
    by_cases hlps : lpsP ≠ 1#64
    · rw [ite_eq_left hlps]; exact hOut 0#32 m hm
    rw [ite_eq_right hlps]
    refine ⟨vp, cvp, ctyP, R1, R2, R4, h1, h2, h4, ?_⟩
    refine ⟨M, rt, H, R_tot, A_tot, tyE, expE, Eq mEnv ⋆ F, hAlg, hCtyLive, hExp, by fperm hm,
      fun feq _ => ?_⟩
    dsimp only
    by_cases hfe : feq ≠ 0#32
    · rw [ite_eq_left hfe]; exact hOut 1#32 m hm
    rw [ite_eq_right hfe, ite_eq_right hrt0]
    let H_sub := lkHeapReachPart H (rcSupp R_tot)
    have hSub : LkHeapStrictSub H_sub H (rcSupp R_tot) := lkHeapReachPart_strictSub hB
    let H_ab := lkHeapReachPart H_sub (fun q => q = ctyP ∨ q = expTy)
    have hSubAbH : ∀ p o, H_ab p = some o → H_sub p = some o := fun p o hp => by
      classical unfold H_ab lkHeapReachPart at hp; split at hp; exact hp; cases hp
    have hSubAbR : ∀ p o, H_ab p = some o → H p = some o := fun p o hp =>
      hSub.1 p o (hSubAbH p o hp)
    have hmpzAb : LkHeapMpzBoundWf H_ab := fun p o a0 s d ls c hp hpay =>
      hSub.2.1 p o a0 s d ls c (hSubAbH p o hp) hpay
    obtain ⟨regs, live, addrsH, mR, Fsub, hndH, hdomH, hwfH, hwfOH, hmMH, hmSub, _, hRep⟩ :=
      lkAlgLe_split_multiHeap_sub hAlg.1 hSubAbR hmpzAb (by fperm hm :
        (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ (Eq mEnv ⋆ F)) m)
    have hwfSub : LkHeapWf H_sub := fun p o hp => hAlg.1 p o (hSub.1 p o hp)
    have hSubOH : ∀ p o, H_sub p = some o → o.pay.Wf o.hdr o.cap := by
      obtain ⟨_, _, _, _, _, _, _, _, hwfOR, _, _, _, _⟩ :=
        lkAlgLe_split_multiHeap_sub hAlg.1 hSub.1 hSub.2.1 (by fperm hm :
          (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ (Eq mEnv ⋆ F)) m)
      exact hwfOR
    have hLiveSub : ∀ {p0 : BitVec 64} {e0 : LkExpr},
        HeapReach H (rcSupp R_tot) p0 → LiveExprIn H p0 e0 → LiveExprIn H_sub p0 e0 := by
      intro p0 e0 hrc0 he0
      exact liveExprIn_mono_on
        (fun q o hq hHq => ⟨o, hSub.2.2.2 q o hq hHq, rfl, rfl, rfl, rfl⟩)
        (fun _ _ hSp hedge => TwoZoneReach.step hSp hedge) hrc0 he0
    have hCtySub : LiveExprIn H_sub ctyP tyE := hLiveSub hCtyReach hCtyLive
    have hExpSub : LiveExprIn H_sub expTy expE := hLiveSub (TwoZoneReach.root hExpPos) hExp
    have hndH_ab : LkHeapNoDanglingH H_ab := by
      classical
      intro q o hq c hc
      unfold H_ab lkHeapReachPart at hq
      by_cases hrq : HeapReach H_sub (fun p => p = ctyP ∨ p = expTy) q
      · rw [ite_eq_left hrq] at hq
        have hshape : PlugExprTreeObj o := by
          rcases plug_heapReach_or_cases hrq with hra | hrb
          · exact plug_liveExprIn_reach_shape hwfSub hCtySub (hAlg.2.2.1 ctyP tyE hCtyLive).2 q o
              (heapReach_mono_root (fun _ h => h.symm) _ hra) hq
          · exact plug_liveExprIn_reach_shape hwfSub hExpSub (hAlg.2.2.1 expTy expE hExp).2 q o
              (heapReach_mono_root (fun _ h => h.symm) _ hrb) hq
        rcases hshape with ⟨objs, sc, hpay⟩ | ⟨_, _, _, _, hpay⟩ | ⟨_, _, _, _, _, hpay⟩
        · rw [hpay] at hc; dsimp only [LkObjPayload.children] at hc
          rcases hAlg.2.1 q o (hSub.1 q o hq) c (by rw [hpay]; exact hc) with
              rfl | hsc | ⟨oc, hoc⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsc)
          · have hwfq := hSubOH q o hq; rw [hpay] at hwfq
            have hedgeR : TwoZoneEdge H LkPersistMap.empty q c :=
              Or.inl ⟨o.hdr.tag.toNat, objs, sc,
                ⟨(hAlg.1 q o (hSub.1 q o hq)).1, (hAlg.1 q o (hSub.1 q o hq)).2,
                 Or.inl ⟨o, hSub.1 q o hq, rfl, hwfq.2.1, hpay⟩⟩, hc⟩
            have hocH : H_sub c = some oc := hSub.2.2.1 q o hq c hedgeR oc hoc
            have hedgeH : TwoZoneEdge H_sub LkPersistMap.empty q c :=
              Or.inl ⟨o.hdr.tag.toNat, objs, sc,
                ⟨(hwfSub q o hq).1, (hwfSub q o hq).2, Or.inl ⟨o, hq, rfl, hwfq.2.1, hpay⟩⟩, hc⟩
            have hrc : HeapReach H_sub (fun p => p = ctyP ∨ p = expTy) c :=
              TwoZoneReach.step hrq hedgeH
            exact Or.inr (Or.inr
              ⟨oc, by unfold H_ab lkHeapReachPart; rw [ite_eq_left hrc]; exact hocH⟩)
        · rw [hpay] at hc; cases hc
        · rw [hpay] at hc; cases hc
      · rw [ite_eq_right hrq] at hq; cases hq
    have hleAb : LkHeapLeOn (HeapReach H_sub (fun q => q = ctyP ∨ q = expTy)) H_sub H_ab :=
      fun p o hp hHp => by
        classical exact ⟨o,
          by unfold H_ab lkHeapReachPart; rw [ite_eq_left hp]; exact hHp, rfl, rfl, rfl, rfl⟩
    have hCtyAb : LiveExprIn H_ab ctyP tyE :=
      liveExprIn_mono_on hleAb (heapClosed_reach H_sub _) (TwoZoneReach.root (Or.inl rfl)) hCtySub
    have hExpAb : LiveExprIn H_ab expTy expE :=
      liveExprIn_mono_on hleAb (heapClosed_reach H_sub _) (TwoZoneReach.root (Or.inr rfl)) hExpSub
    have htcSub : UnivTcCicRuntimeWpCore.LkHeapTcWf M H_ab :=
      ⟨hmpzAb, hndH_ab, fun p e he => hAlg.2.2.1 p e (liveExprIn_mono
        (fun q o _ hq => ⟨o, hSubAbR q o hq, rfl, rfl, rfl, rfl⟩) he)⟩
    refine ⟨M, H_ab, addrsH, Fsub, tyE, expE, regs, live, mR, hndH, hdomH, hwfH, hwfOH, htcSub,
      hmMH, hmSub, hCtyAb, hExpAb, fun eq regs' m' _ hm' _ => ?_⟩
    exact hOut (if eq = 1#32 then 1#32 else 0#32) m' (by have h := hRep regs' m' hm'; fperm h)


end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 SfV2AccelPlugExtInv
#assert_std3 sfV2AccelPlugExtInv_mono
#assert_std3 sfV2AccelPlugExtInv_framed
#assert_std3 sfV2AccelPlugExtInv_hooks
#assert_std3 plug_verifyEnvPinned_envCov
#assert_std3 plug_constProofFastpath_envCov

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugBridge
