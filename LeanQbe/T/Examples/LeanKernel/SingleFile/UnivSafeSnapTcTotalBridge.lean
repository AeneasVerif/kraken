/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Safe-Snap Callback Bridge: `#80 TcTotalTerm` → `#65 StepSafe` `SfTcCoreTotalSafe`
(`SingleFile/UnivSafeSnapTcTotalBridge`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) unconditional
`DecodeSt`-backed `SfSnapTcInv` and `tc4` callback bridge lifting `#80 TcTotalTerm`'s
`lkTcFullMemSafe_ind` directly onto `#65 StepSafe`'s `SfTcCoreTotalSafe` + the 4 real compiled
`lk_sf_ad_{check,ensure_sort,is_prop,is_def_eq}` wrappers:

1. **Unconditional `#65`-Native `SfSnapTcInv`:**
   - `SfSnapTcCfg`, `SfSnapTcInv`, `sfSnapTcInv_enter`, `sfSnapTcInv_exit_ptr`,
     `sfSnapTcInv_exit_i32` (preserves `sfSafeEnvInv`, `sfSafeTcInv`, `rawBase`, and
     `LkDecodePreservesReach` with ZERO extra preconditions!).
2. **`SfTcCoreTotalSafe` `tc4` + Real Compiled `lk_sf_ad_*` Discharge:**
   - `SfAddIndSafeSlot` (clean `#82 SafeAddIndGlue` slot), `sfSnapTcRecSpec`,
     `sfSnapTcRecSpec_mono`, `SfSnapTc4RecBridge`,
   - `sfTcCoreTotalSafe_of_tcTotalTerm_and_addInd` (discharging ALL 4 TC obligations of `#65`'s
     `SfTcCoreTotalSafe` directly from `#80`'s `lkTcFullRec_*_totalMemSafe`),
   - `sfSafeSnap_adCheck_of_tcTotalTerm`, `sfSafeSnap_adEnsureSort_of_tcTotalTerm`,
     `sfSafeSnap_adIsProp_of_tcTotalTerm`, `sfSafeSnap_adIsDefEq_of_tcTotalTerm`. -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBridge

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone Env.Spec Env.ProofsEnv
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq
open TypeChecker.EngineWpFullRec
open Kernel Wp Wp2 FullWpCanon FullWpBadHdr FullWpL1Check FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeTcBase
open UnivDeclStepTotalSafeTc UnivDeclStepTotalSafeTcAd
open UnivTcCicEnvWpInv UnivTcCicUnifiedWpBase
open UnivTcWhnfDeepWpBase
  hiding LiveFootprint
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcTotalTermBase UnivTcTotalTermEnv UnivTcTotalTermClose
open UnivSafeSnapTcTotalBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSafeSnapTcTotalBridge leaked arch imports: {arch.toList}"

/-! ## 0. Private Raw-Map & Scalar-Root Helpers -/

private theorem rcReachMs_zero_of_bag_br {H : LkHeapMap} {b : Bag} {p : BitVec 64}
    (h : HeapReach H (fun q => 0 < b q) p) : RcReachMs b (fun _ => 0) H p :=
  heapReach_mono_roots (fun q hq => by simp only [rcSupp, rcFull, Nat.add_zero]; exact hq) h

private theorem heapReach_rcSupp_of_bag_br {H : LkHeapMap} {b : Bag} {p : BitVec 64}
    (h : HeapReach H (fun q => 0 < b q) p) : HeapReach H (rcSupp b) p :=
  heapReach_mono_roots (fun _ hq => hq) h

private theorem bagOfOptPtr_eq_ite_rcAdd1_br (r : BitVec 64) :
    bagOfOptPtr r = (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r) := by
  funext q; unfold bagOfOptPtr bagEmpty bagSingle rcAdd1
  by_cases hr : r = 0#64
  · simp [hr]
  · simp [hr, eq_comm]

private theorem allocMapUnion_empty_right_br (a : AllocMap) :
    allocMapUnion a AllocMap.empty = a := by
  funext p; unfold allocMapUnion AllocMap.empty; cases a p <;> rfl

private theorem allocMapUnion_split_br (a b : AllocMap)
    (hsub : ∀ p c, a p = some c → b p = some c) :
    allocMapUnion a (fun p => if a p = none then b p else none) = b := by
  funext p; unfold allocMapUnion
  cases ha : a p with
  | none => simp [ha]
  | some c => exact (hsub p c ha).symm

private theorem heapClosed_reach_br {H : LkHeapMap} {R : BitVec 64 → Prop} :
    HeapClosed H (HeapReach H R) := fun _ _ hq hstep => TwoZoneReach.step hq hstep

private theorem lkDecodeInv_add_scalar_root_br {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {m : Mem 64} (hsc : isTaggedScalar p = true) (hm : lkDecodeModel.inv rt st roots m) :
    lkDecodeModel.inv rt st (bagAdd (bagSingle p) roots) m := by
  rcases hm with ⟨w, hrl, hnd, hrc, hmem⟩
  refine ⟨w, fun q hq => ?_, hnd, fun q o ho => ?_, hmem⟩
  · dsimp only [bagAdd, bagSingle] at hq
    by_cases hqp : q = p
    · subst hqp; exact Or.inr (Or.inl hsc)
    · rw [ite_eq_right hqp, Nat.zero_add] at hq; exact hrl q hq
  · have hns := (w.objWf q o (Or.inl ho)).2.1
    have hne : q ≠ p := fun heq => by rw [heq, hsc] at hns; cases hns
    have hb : bagAdd (bagSingle p) roots q = roots q := by
      simp only [bagAdd, bagSingle, ite_eq_right hne, Nat.zero_add]
    rw [hb]; exact hrc q o ho

private theorem lkDecodeMap_mem_es_br {d : LkDecodeExprMapData} {st : DecodeSt}
    {mp : BitVec 64} {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem st mp m) : d.es ∈ m := by
  unfold LkDecodeExprMapData.mem at hm; rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => rw [htok] at hm; exact False.elim hm
  | some allocSz =>
    rw [htok] at hm; rcases hm with ⟨hslen, hfit24, hlive, hsp⟩
    refine sep_mem_of_left (by fperm hsp :
      ((lkExprMapSlotsMem d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) allocSz) ⋆
       lkExprMapMem mp d.es d.cap d.len) m) fun _ hS => ?_
    have hreg := sep_mono (P := lkExprMapSlotsMem d.es d.slots)
      (fun _ hs => by
        have hr := lkExprMapSlotsMem_to_region_tc d.slots (by omega) hs
        rwa [hslen] at hr) hS
    exact lkDecodeRawLive_region_mem_base hlive hreg

private theorem lkDecodePset_mem_es_br {d : LkDecodeExprPsetData} {st : DecodeSt}
    {sp : BitVec 64} {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem st sp m) : d.es ∈ m := by
  unfold LkDecodeExprPsetData.mem at hm; rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => rw [htok] at hm; exact False.elim hm
  | some allocSz =>
    rw [htok] at hm; rcases hm with ⟨hslen, hfit32, hlive, hsp⟩
    refine sep_mem_of_left (by fperm hsp :
      ((lkExprPsetSlotsMem d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆
       lkExprPsetMem sp d.es d.cap d.len) m) fun _ hS => ?_
    have hreg := sep_mono (P := lkExprPsetSlotsMem d.es d.slots)
      (fun _ hs => by
        have hr := lkExprPsetSlotsMem_to_region_tc d.slots (by omega) hs
        rwa [hslen] at hr) hS
    exact lkDecodeRawLive_region_mem_base hlive hreg

private theorem lkDecodeRawLive_of_map_br {d : LkDecodeExprMapData} {st : DecodeSt}
    {mp : BitVec 64} {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem st mp m) :
    ∃ allocSz, d.tokEs = some allocSz ∧ st.2 d.es = some allocSz := by
  unfold LkDecodeExprMapData.mem at hm; rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => rw [htok] at hm; exact False.elim hm
  | some allocSz => rw [htok] at hm; exact ⟨allocSz, rfl, hm.2.2.1.1⟩

private theorem lkDecodeRawLive_of_pset_br {d : LkDecodeExprPsetData} {st : DecodeSt}
    {sp : BitVec 64} {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem st sp m) :
    ∃ allocSz, d.tokEs = some allocSz ∧ st.2 d.es = some allocSz := by
  unfold LkDecodeExprPsetData.mem at hm; rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => rw [htok] at hm; exact False.elim hm
  | some allocSz => rw [htok] at hm; exact ⟨allocSz, rfl, hm.2.2.1.1⟩

private theorem cacheBufs_sub_raw_br {td : LkDecodeTcStateData} {st : DecodeSt}
    {stRaw rt pool envRaw : BitVec 64} {m : Mem 64}
    (hm : td.mem st stRaw rt pool envRaw m) :
    ∀ p c, lkDecodeTcCacheBufs td p = some c → st.2 p = some c := by
  unfold LkDecodeTcStateData.mem at hm
  obtain ⟨m0, mR0, _, _, hm0, hmR0⟩ := sep_iff.mp (by fperm hm :
    (td.c0.mem st (stRaw + 40#64) ⋆ (td.c1.mem st (stRaw + 64#64) ⋆
      (td.c2.mem st (stRaw + 88#64) ⋆ (td.c3.mem st (stRaw + 112#64) ⋆
      (td.c4.mem st (stRaw + 136#64) ⋆ (td.s0.mem st (stRaw + 160#64) ⋆
      (td.s1.mem st (stRaw + 184#64) ⋆
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
       lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cell64 (stRaw + 208#64) td.envVer)))))))) m)
  obtain ⟨m1, mR1, _, _, hm1, hmR1⟩ := sep_iff.mp hmR0
  obtain ⟨m2, mR2, _, _, hm2, hmR2⟩ := sep_iff.mp hmR1
  obtain ⟨m3, mR3, _, _, hm3, hmR3⟩ := sep_iff.mp hmR2
  obtain ⟨m4, mR4, _, _, hm4, hmR4⟩ := sep_iff.mp hmR3
  obtain ⟨m5, mR5, _, _, hm5, hmR5⟩ := sep_iff.mp hmR4
  obtain ⟨m6, _, _, _, hm6, _⟩ := sep_iff.mp hmR5
  have step : ∀ {A : AllocMap} {es : BitVec 64} {tok : Option Nat},
      (∀ p c, A p = some c → st.2 p = some c) →
      (es ≠ 0#64 → ∃ c, tok = some c ∧ st.2 es = some c) →
      ∀ p c, (if es = 0#64 then A
        else match tok with | some k => AllocMap.insert A es k | none => A)
        p = some c → st.2 p = some c := by
    intro A es tok hA hE p c hp
    by_cases h0 : es = 0#64
    · rw [ite_eq_left h0] at hp; exact hA p c hp
    · rw [ite_eq_right h0] at hp
      obtain ⟨k, htok, hst⟩ := hE h0; rw [htok] at hp
      by_cases hpe : p = es
      · subst hpe; simp [AllocMap.insert] at hp; rw [← hp]; exact hst
      · dsimp only at hp; rw [AllocMap.insert_ne _ hpe] at hp; exact hA p c hp
  unfold lkDecodeTcCacheBufs; dsimp only
  refine step (step (step (step (step (step (step
    (fun _ _ h => by simp [AllocMap.empty] at h)
    (fun h => lkDecodeRawLive_of_map_br h hm0))
    (fun h => lkDecodeRawLive_of_map_br h hm1))
    (fun h => lkDecodeRawLive_of_map_br h hm2))
    (fun h => lkDecodeRawLive_of_map_br h hm3))
    (fun h => lkDecodeRawLive_of_map_br h hm4))
    (fun h => lkDecodeRawLive_of_pset_br h hm5))
    (fun h => lkDecodeRawLive_of_pset_br h hm6)

private theorem cacheBufs_mem_in_td_br {td : LkDecodeTcStateData} {st : DecodeSt}
    {stRaw rt pool envRaw : BitVec 64} {m : Mem 64}
    (hm : td.mem st stRaw rt pool envRaw m) :
    ∀ p c, lkDecodeTcCacheBufs td p = some c → p ∈ m ∧ p ≠ stRaw := by
  unfold LkDecodeTcStateData.mem at hm
  obtain ⟨mHdr, mCaches, huH, hdH, hmHdr, hmCaches⟩ := sep_iff.mp (by fperm hm :
    ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
      lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cell64 (stRaw + 208#64) td.envVer) ⋆
     (td.c0.mem st (stRaw + 40#64) ⋆ (td.c1.mem st (stRaw + 64#64) ⋆
      (td.c2.mem st (stRaw + 88#64) ⋆ (td.c3.mem st (stRaw + 112#64) ⋆
      (td.c4.mem st (stRaw + 136#64) ⋆ (td.s0.mem st (stRaw + 160#64) ⋆
      td.s1.mem st (stRaw + 184#64)))))))) m)
  have hstInHdr : stRaw ∈ mHdr :=
    sep_mem_of_left hmHdr fun _ h1 => sep_mem_of_left h1 fun _ h2 =>
      sep_mem_of_left h2 fun _ h3 => sep_mem_of_left h3 fun _ => cell64_mem_base
  have hInCaches : ∀ p c, lkDecodeTcCacheBufs td p = some c → p ∈ mCaches := by
    obtain ⟨m0, mR0, hu0, _, hm0, hmR0⟩ := sep_iff.mp hmCaches
    obtain ⟨m1, mR1, hu1, _, hm1, hmR1⟩ := sep_iff.mp hmR0
    obtain ⟨m2, mR2, hu2, _, hm2, hmR2⟩ := sep_iff.mp hmR1
    obtain ⟨m3, mR3, hu3, _, hm3, hmR3⟩ := sep_iff.mp hmR2
    obtain ⟨m4, mR4, hu4, _, hm4, hmR4⟩ := sep_iff.mp hmR3
    obtain ⟨m5, m6, hu5, _, hm5, hm6⟩ := sep_iff.mp hmR4
    have step : ∀ {A : AllocMap} {es : BitVec 64} {tok : Option Nat},
        (∀ p c, A p = some c → p ∈ mCaches) →
        (es ≠ 0#64 → es ∈ mCaches) →
        ∀ p c, (if es = 0#64 then A
          else match tok with | some k => AllocMap.insert A es k | none => A)
          p = some c → p ∈ mCaches := by
      intro A es tok hA hE p c hp
      by_cases h0 : es = 0#64
      · rw [ite_eq_left h0] at hp; exact hA p c hp
      · rw [ite_eq_right h0] at hp
        cases htok : tok with
        | none => rw [htok] at hp; exact hA p c hp
        | some k =>
          rw [htok] at hp
          by_cases hpe : p = es
          · subst hpe; exact hE h0
          · dsimp only at hp; rw [AllocMap.insert_ne _ hpe] at hp; exact hA p c hp
    have uL : ∀ {mA mB mC : Mem 64} {p}, mA ∪ mB = mC → p ∈ mA → p ∈ mC :=
      fun hu h => by rw [← hu]; exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl h)
    have uR : ∀ {mA mB mC : Mem 64} {p}, mA ∪ mB = mC → p ∈ mB → p ∈ mC :=
      fun hu h => by rw [← hu]; exact Std.ExtHashMap.mem_union_iff.mpr (Or.inr h)
    unfold lkDecodeTcCacheBufs; dsimp only
    refine step (step (step (step (step (step (step
      (fun _ _ h => by simp [AllocMap.empty] at h)
      (fun h => uL hu0 (lkDecodeMap_mem_es_br h hm0)))
      (fun h => uR hu0 (uL hu1 (lkDecodeMap_mem_es_br h hm1))))
      (fun h => uR hu0 (uR hu1 (uL hu2 (lkDecodeMap_mem_es_br h hm2)))))
      (fun h => uR hu0 (uR hu1 (uR hu2 (uL hu3 (lkDecodeMap_mem_es_br h hm3))))))
      (fun h => uR hu0 (uR hu1 (uR hu2 (uR hu3 (uL hu4 (lkDecodeMap_mem_es_br h hm4)))))))
      (fun h => uR hu0 (uR hu1 (uR hu2 (uR hu3 (uR hu4 (uL hu5 (lkDecodePset_mem_es_br h hm5))))))))
      (fun h => uR hu0 (uR hu1 (uR hu2 (uR hu3 (uR hu4 (uR hu5 (lkDecodePset_mem_es_br h hm6)))))))
  intro p c hp
  have hmc := hInCaches p c hp
  refine ⟨by rw [← huH]; exact Std.ExtHashMap.mem_union_iff.mpr (Or.inr hmc), fun heq => ?_⟩
  subst heq
  have hmi : p ∈ mHdr.inter mCaches := Std.ExtHashMap.mem_inter_iff.mpr ⟨hstInHdr, hmc⟩
  rw [hdH] at hmi; simp at hmi

public section

/-! ## 1. Unconditional Decode-Backed `SfSnapTcInv` (`#65`-Native `invMs`) -/

/-- Fixed configuration for one `#65 StepSafe` TC invocation (`lk_tc_{check,ensure_sort,is_prop,
is_def_eq}`), retaining `rawBase` (`st0.2 \ lkDecodeTcCacheBufs td0`). -/
structure SfSnapTcCfg where
  rt      : BitVec 64
  tcRaw   : BitVec 64
  stRaw   : BitVec 64
  envRaw  : BitVec 64
  safety  : BitVec 32
  envData : LkDecodeEnvData
  rest    : Bag
  F_outer : Mem 64 → Prop
  rawBase : RawMap
  rtNe    : rt ≠ 0#64
  tcNe    : tcRaw ≠ 0#64
  envNe   : envRaw ≠ 0#64

/-- Unconditional `#65`-native `invMs` over `DecodeSt` + `lkDecodeModel.inv` + `sfSafeEnvInv` +
`sfSafeTcInv` + `sfTcMem` (`hooks = 0#64`, `natMax = 128 MB`) + `AllocFramedIn A mF`. -/
@[expose] def SfSnapTcInv (cfg : SfSnapTcCfg) (H : LkHeapMap) (R : BitVec 64 → Nat)
    (A : AllocMap) (F : Mem 64 → Prop) (d k : Nat) (m : Mem 64) : Prop :=
  ∃ (mF : Mem 64) (dyn : SfTcDyn) (td : LkDecodeTcStateData) (ex : Bag)
    (lctxNodes : List (BitVec 64)),
    F mF ∧ AllocFramedIn A mF ∧
    (∀ p, lkDecodeTcCacheBufs td p = none ∨ cfg.rawBase p = none) ∧
    (∀ p, lkDecodeTcCacheBufs td p = none ∨ A p = none) ∧
    (∀ p, cfg.rawBase p = none ∨ A p = none) ∧
    let rawMap : RawMap := allocMapUnion (lkDecodeTcCacheBufs td) (allocMapUnion cfg.rawBase A)
    let st : DecodeSt := (H, rawMap)
    sfSafeEnvInv st cfg.envRaw cfg.envData ∧
    sfSafeTcInv st cfg.stRaw cfg.envRaw td ∧
    td.envVer = lkTcEnvVerTag cfg.envRaw cfg.envData.ver ∧
    dyn.fl.toNat ≤ k ∧
    (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
    lctxNodes.length = d ∧ LiveLctxChainMemSafe H lctxNodes dyn.head ∧
    (lkDecodeModel.inv cfg.rt st
       (bagAdd ex (bagAdd (bagOfTcTmp dyn.head dyn.d1 dyn.d2 dyn.dn)
         (bagAdd td.bag (bagAdd R (bagAdd cfg.envData.bag cfg.rest))))) ⋆
     sfTcMem cfg.tcRaw cfg.stRaw dyn.head dyn.numIdx 0#64 cfg.safety dyn.er dyn.lpP
       dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn 0#64
       (128#64 * 1024#64 * 1024#64) ⋆
     td.mem st cfg.stRaw cfg.rt 0#64 cfg.envRaw ⋆
     cfg.envData.mem st cfg.envRaw ⋆
     cfg.F_outer ⋆ Eq mF) m

/-- **Unconditional Entry (`#65` → `SfSnapTcInv`):** ZERO extra preconditions on `H`, `envData`,
`td`, `tcRaw`, or `rm.delCap`! -/
theorem sfSnapTcInv_enter {rt tcRaw stRaw envRaw mrd fuel : BitVec 64} {safety : BitVec 32}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hrtNe : rt ≠ 0#64) (htcNe : tcRaw ≠ 0#64)
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw td)
    (hVer : td.envVer = lkTcEnvVerTag envRaw envData.ver)
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
           sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel
             0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
           td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ F) m) :
    let cfg : SfSnapTcCfg :=
      { rt := rt, tcRaw := tcRaw, stRaw := stRaw, envRaw := envRaw, safety := safety,
        envData := envData, rest := rest, F_outer := F,
        rawBase := fun p => if lkDecodeTcCacheBufs td p = none then st.2 p else none,
        rtNe := hrtNe, tcNe := htcNe, envNe := hEnv.1 }
    SfSnapTcInv cfg st.1 (fun _ => 0) AllocMap.empty emp 0 fuel.toNat m ∧
    (∀ q, (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      lkDecodeTcCacheBufs td q = none) := by
  dsimp only
  obtain ⟨mTd, mOth, _, hdTd, hmTd, hmOth⟩ := sep_iff.mp (by fperm hm :
    (td.mem st stRaw rt 0#64 envRaw ⋆
      (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
       sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       envData.mem st envRaw ⋆ F)) m)
  have hSub := cacheBufs_sub_raw_br hmTd
  have hRawEq : allocMapUnion (lkDecodeTcCacheBufs td)
      (allocMapUnion (fun p => if lkDecodeTcCacheBufs td p = none then st.2 p else none)
        AllocMap.empty) = st.2 := by
    rw [allocMapUnion_empty_right_br]; exact allocMapUnion_split_br _ _ hSub
  have hStEq : (st.1, allocMapUnion (lkDecodeTcCacheBufs td)
      (allocMapUnion (fun p => if lkDecodeTcCacheBufs td p = none then st.2 p else none)
        AllocMap.empty)) = st := by rw [hRawEq]
  have hBagEq : bagAdd bagEmpty (bagAdd (bagOfTcTmp 1#64 0#64 0#64 0#64)
      (bagAdd td.bag (bagAdd (fun _ => 0) (bagAdd envData.bag rest)))) =
      bagAdd (bagSingle 1#64) (bagAdd td.bag (bagAdd envData.bag rest)) := by
    funext q; unfold bagOfTcTmp bagOfOptPtr bagEmpty bagAdd bagSingle
    simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]; omega
  let dyn : SfTcDyn :=
    { head := 1#64, numIdx := 0#64, er := 0#32, lpP := 0#64, recD := 0#64, maxRecD := mrd,
      fl := fuel, err := 0#32, pad := 0#32, d1 := 0#64, d2 := 0#64, dn := 0#64 }
  have hKeepNone : ∀ q, (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      lkDecodeTcCacheBufs td q = none := by
    intro q hq
    cases hc : lkDecodeTcCacheBufs td q with
    | none => rfl
    | some c =>
      exfalso
      have ⟨hqTd, hqNeSt⟩ := cacheBufs_mem_in_td_br hmTd q c hc
      have hqOth : q ∈ mOth := by
        rcases hq with hq | hq | hq | hqF
        · rw [hq]
          exact sep_mem_of_left (by fperm hmOth :
            (sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel
              0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆ _) mOth)
            fun _ hT => by
              unfold sfTcMem at hT
              exact sep_mem_of_left (by fperm hT : (cell64 tcRaw stRaw ⋆ _) _)
                fun _ => cell64_mem_base
        · exact False.elim (hqNeSt hq)
        · rw [hq]
          exact sep_mem_of_left (by fperm hmOth : (envData.mem st envRaw ⋆ _) mOth)
            fun _ hE => by
              unfold LkDecodeEnvData.mem at hE
              by_cases hes : envData.es = 0#64
              · rw [ite_eq_left hes] at hE; unfold lkEnvFullMem lkEnvStructMem at hE
                exact sep_mem_of_left (by fperm hE.2.2 : (cell64 envRaw 0#64 ⋆ _) _)
                  fun _ => cell64_mem_base
              · rw [ite_eq_right hes] at hE
                cases htok : envData.tokEs with
                | none => rw [htok] at hE; exact False.elim hE
                | some sz =>
                  rw [htok] at hE
                  exact sep_mem_of_left hE.2.2 fun _ h1 => sep_mem_of_left h1 fun _ h2 => by
                    unfold lkEnvFullMem lkEnvStructMem at h2
                    exact sep_mem_of_left (by fperm h2 : (cell64 envRaw envData.es ⋆ _) _)
                      fun _ => cell64_mem_base
        · exact sep_mem_of_left (by fperm hmOth : (F ⋆ _) mOth) hqF
      have hmi : q ∈ mTd.inter mOth := Std.ExtHashMap.mem_inter_iff.mpr ⟨hqTd, hqOth⟩
      rw [hdTd] at hmi; simp at hmi
  have hmS := sep_mono (P := lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)))
    (fun _ h => lkDecodeInv_add_scalar_root_br (p := 1#64) (by decide) h) (by fperm hm)
  obtain ⟨mMain, mE, huE, hdE, hmMain, hmE⟩ := sep_iff.mp (by rw [sep_emp]; fperm hmS :
    ((lkDecodeModel.inv rt st (bagAdd (bagSingle 1#64)
        (bagAdd td.bag (bagAdd envData.bag rest))) ⋆
      sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ F) ⋆ emp) m)
  refine ⟨⟨mE, dyn, td, bagEmpty, [], hmE, allocFramedIn_empty mE,
    fun p => by cases h : lkDecodeTcCacheBufs td p <;> simp [h],
    fun _ => Or.inr rfl, fun _ => Or.inr rfl,
    hStEq.symm ▸ hEnv, hStEq.symm ▸ hTc, hVer, Nat.le_refl _,
    fun _ => ⟨rfl, rfl, rfl⟩, rfl, LiveLctxChainMemSafe.nil, ?_⟩, hKeepNone⟩
  rw [hStEq, hBagEq]
  have hmEq := sep_iff.mpr ⟨mMain, mE, huE, hdE, hmMain, rfl⟩
  dsimp only [dyn]; fperm hmEq

/-- **Unconditional Exit (`SfSnapTcInv` → `#65` Postcondition, `i64` pointer return).** -/
theorem sfSnapTcInv_exit_ptr {rt tcRaw stRaw envRaw : BitVec 64} {safety : BitVec 32}
    {envData : LkDecodeEnvData} {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop}
    {rawBase : RawMap} {r : BitVec 64} {H' : LkHeapMap} {k : Nat} {m' : Mem 64}
    (hrtNe : rt ≠ 0#64) (htcNe : tcRaw ≠ 0#64) (henvNe : envRaw ≠ 0#64)
    (hRawKeep : ∀ q sz cap,
      (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      lkDecodeModel.rawLive st q sz cap → rawBase q = some cap)
    (hStep : MsStep (bagAdd envData.bag rest) (fun _ => 0) st.1 H')
    (hInv' : SfSnapTcInv
      { rt := rt, tcRaw := tcRaw, stRaw := stRaw, envRaw := envRaw, safety := safety,
        envData := envData, rest := rest, F_outer := F, rawBase := rawBase,
        rtNe := hrtNe, tcNe := htcNe, envNe := henvNe }
      H' (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r)
      AllocMap.empty emp 0 k m') :
    ∃ (lh ln lp : BitVec 64) (ds er : BitVec 32) (lps' rd' mrd' fuel' : BitVec 64)
      (err' pad' : BitVec 32) (de1 de2 dnm hooks' nms' : BitVec 64)
      (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData),
      st'.1 = H' ∧
      LkDecodePreservesReach st st' (bagAdd envData.bag rest)
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) ∧
      sfSafeEnvInv st' envRaw envData ∧ sfSafeTcInv st' stRaw envRaw td' ∧
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (bagOfOptPtr r) (bagAdd (bagOfTcTmp lh de1 de2 dnm)
            (bagAdd td'.bag (bagAdd envData.bag rest))))) ⋆
       sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
       td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆ F) m' := by
  rcases hInv' with ⟨mF, dyn, td', ex', _, hmF, _, hDisjTR, _, _, hEnv', hTc', _, _, _, _, _, hm'⟩
  let rawMap' : RawMap :=
    allocMapUnion (lkDecodeTcCacheBufs td') (allocMapUnion rawBase AllocMap.empty)
  let st' : DecodeSt := (H', rawMap')
  have hLeOn : LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 := by
    have hEq : rcSupp (rcFull (bagAdd envData.bag rest) (fun _ => 0)) =
        fun q => 0 < bagAdd envData.bag rest q := by funext q; simp [rcSupp, rcFull]
    simpa [MsStep, hEq] using hStep
  have hPres : LkDecodePreservesReach st st' (bagAdd envData.bag rest)
      (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) := by
    refine ⟨⟨fun q v hq hden =>
        lkDecodeDenNz_mono_on hLeOn heapClosed_reach_br (TwoZoneReach.root hq) hden,
      fun ptr sz cap hKeep hlive => ?_⟩, hLeOn⟩
    have hrb := hRawKeep ptr sz cap hKeep hlive
    have htdNone : lkDecodeTcCacheBufs td' ptr = none :=
      (hDisjTR ptr).resolve_right (by dsimp only; rw [hrb]; simp)
    refine ⟨?_, hlive.2⟩
    change allocMapUnion (lkDecodeTcCacheBufs td') (allocMapUnion rawBase AllocMap.empty) ptr =
      some cap
    rw [allocMapUnion_empty_right_br, allocMapUnion, htdNone, hrb]
  have hBag : bagAdd ex' (bagAdd (bagOfTcTmp dyn.head dyn.d1 dyn.d2 dyn.dn)
      (bagAdd td'.bag (bagAdd (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r)
        (bagAdd envData.bag rest)))) =
      bagAdd ex' (bagAdd (bagOfOptPtr r) (bagAdd (bagOfTcTmp dyn.head dyn.d1 dyn.d2 dyn.dn)
        (bagAdd td'.bag (bagAdd envData.bag rest)))) := by
    rw [← bagOfOptPtr_eq_ite_rcAdd1_br]; funext q; dsimp only [bagAdd]; omega
  rw [hBag] at hm'
  have hmE' := sep_mono (P := Eq mF) (P' := emp) (fun _ h => h ▸ hmF) (by fperm hm')
  rw [emp_sep] at hmE'
  exact ⟨dyn.head, dyn.numIdx, 0#64, safety, dyn.er, dyn.lpP, dyn.recD, dyn.maxRecD, dyn.fl,
    dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, 0#64, (128#64 * 1024#64 * 1024#64),
    st', ex', td', rfl, hPres, hEnv', hTc', by fperm hmE'⟩

/-- **Unconditional Exit (`SfSnapTcInv` → `#65` Postcondition, `i32` status/bool return).** -/
theorem sfSnapTcInv_exit_i32 {rt tcRaw stRaw envRaw : BitVec 64} {safety : BitVec 32}
    {envData : LkDecodeEnvData} {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop}
    {rawBase : RawMap} {H' : LkHeapMap} {k : Nat} {m' : Mem 64}
    (hrtNe : rt ≠ 0#64) (htcNe : tcRaw ≠ 0#64) (henvNe : envRaw ≠ 0#64)
    (hRawKeep : ∀ q sz cap,
      (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      lkDecodeModel.rawLive st q sz cap → rawBase q = some cap)
    (hStep : MsStep (bagAdd envData.bag rest) (fun _ => 0) st.1 H')
    (hInv' : SfSnapTcInv
      { rt := rt, tcRaw := tcRaw, stRaw := stRaw, envRaw := envRaw, safety := safety,
        envData := envData, rest := rest, F_outer := F, rawBase := rawBase,
        rtNe := hrtNe, tcNe := htcNe, envNe := henvNe }
      H' (fun _ => 0) AllocMap.empty emp 0 k m') :
    ∃ (lh ln lp : BitVec 64) (ds er : BitVec 32) (lps' rd' mrd' fuel' : BitVec 64)
      (err' pad' : BitVec 32) (de1 de2 dnm hooks' nms' : BitVec 64)
      (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData),
      st'.1 = H' ∧
      LkDecodePreservesReach st st' (bagAdd envData.bag rest)
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) ∧
      sfSafeEnvInv st' envRaw envData ∧ sfSafeTcInv st' stRaw envRaw td' ∧
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (bagOfTcTmp lh de1 de2 dnm)
            (bagAdd td'.bag (bagAdd envData.bag rest)))) ⋆
       sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
       td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆ F) m' := by
  have h0 : (if (0#64 : BitVec 64) = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) 0#64) =
      (fun _ => 0) := by simp
  obtain ⟨lh, ln, lp, ds, er, lps', rd', mrd', fuel', err', pad', de1, de2, dnm, hooks', nms',
    st', ex', td', hH', hPres, hEnv', hTc', hm'⟩ :=
    sfSnapTcInv_exit_ptr (r := 0#64) hrtNe htcNe henvNe hRawKeep hStep (h0.symm ▸ hInv')
  have hbo : bagOfOptPtr 0#64 = bagEmpty := by unfold bagOfOptPtr; simp
  rw [hbo, bagAdd_empty_left] at hm'
  exact ⟨lh, ln, lp, ds, er, lps', rd', mrd', fuel', err', pad', de1, de2, dnm, hooks', nms',
    st', ex', td', hH', hPres, hEnv', hTc', hm'⟩

/-! ## 2. Direct `SfTcCoreTotalSafe` `tc4` + `lk_sf_ad_*` Discharge (`#80` + `#82` Slot) -/

/-- Exact `#82 SafeAddIndGlue` slot: ONLY `lk_env_add_inductive` total memory safety. -/
structure SfAddIndSafeSlot
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) (rt : BitVec 64) where
  S_envAddInd : Spec [i64, i64, i64, i64, i64] [i32]
  hAddIndM    : SpecMono S_envAddInd
  hAddIndHas  : (sfCanonΓ3aIndPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
    "lk_env_add_inductive" S_envAddInd
  hAddIndSafe : ∀ {envRaw indSt indCtx indOps decl pM pF : BitVec 64}
      {iAddrs : SfIndCbAddrs ro} {lps : List LkName} {nP : Nat} {tys : List LkInductiveType}
      {isU : Bool} {envData : LkDecodeEnvData} {indTd : LkDecodeTcStateData}
      {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]},
      rt ≠ 0#64 → indCtx ≠ 0#64 → indOps ≠ 0#64 →
      sfSafeEnvInv st envRaw envData → sfSafeTcInv st indSt envRaw indTd →
      LiveDeclIn st.1 decl (.inductDecl lps nP tys isU) →
      HeapReach st.1 (fun q => 0 < rest q) decl →
      (lkDecodeModel.inv rt st (bagAdd indTd.bag (bagAdd envData.bag rest)) ⋆
       indTd.mem st indSt rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
       lkSfCtxMem indCtx indSt 0#64 pM pF 0#32 0#32 ⋆
       lkSfIndTcOpsMem indOps iAddrs.pWhnf iAddrs.pInf iAddrs.pChk iAddrs.pEs iAddrs.pEt
         iAddrs.pDeq indCtx ⋆ F) m →
      (∀ (irc innerErr : BitVec 32) (st' : DecodeSt) (ex' : Bag)
          (envData' : LkDecodeEnvData) (indTd' : LkDecodeTcStateData) (m' : Mem 64),
        LkDecodePreservesOn st st' rest
          (fun q => q = indSt ∨ q = indCtx ∨ q = indOps ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        sfSafeEnvInv st' envRaw envData' →
        (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd indTd'.bag (bagAdd envData'.bag rest))) ⋆
         indTd'.mem st' indSt rt 0#64 envRaw ⋆ envData'.mem st' envRaw ⋆
         lkSfCtxMem indCtx indSt 0#64 pM pF innerErr 0#32 ⋆
         lkSfIndTcOpsMem indOps iAddrs.pWhnf iAddrs.pInf iAddrs.pChk iAddrs.pEs iAddrs.pEt
           iAddrs.pDeq indCtx ⋆ F) m' →
        Q (irc, ()) m') →
      S_envAddInd (rt, 0#64, envRaw, decl, indOps, ()) m Q (fun _ _ _ _ => False)

/-- Closed `Func.wp` spec of a compiled `lkTcFullRecMod` function under `#80`'s
`Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext` (`XPost := False`). -/
@[expose] def sfSnapTcRecSpec (Γext : Env) (f : Fn) : Spec f.as f.rs :=
  fun xs m Q _ =>
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) f.body xs m Q
      (fun _ _ _ _ => False)

theorem sfSnapTcRecSpec_mono (Γext : Env) (f : Fn) :
    SpecMono (sfSnapTcRecSpec Γext f) :=
  fun _ m _ _ _ _ h hi => wp_mono hi (fun _ _ _ _ hF => False.elim hF) _ m h

/-- Crisp `#80 TcTotalTerm` → `#65 StepSafe` `tc4` bridge:
pairs a lower-layer `TcMemSafeLower` over `SfSnapTcInv` with the `4` `sfCanonΓ2` embeddings
of `Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext`. -/
structure SfSnapTc4RecBridge
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) (rt : BitVec 64) where
  Γext : Env
  hChkHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
    "lk_tc_check" (sfSnapTcRecSpec Γext lk_tc_check)
  hEsHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
    "lk_tc_ensure_sort" (sfSnapTcRecSpec Γext lk_tc_ensure_sort)
  hIpHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
    "lk_tc_is_prop" (sfSnapTcRecSpec Γext lk_tc_is_prop)
  hDeqHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
    "lk_tc_is_def_eq" (sfSnapTcRecSpec Γext lk_tc_is_def_eq)
  hLower : ∀ cfg : SfSnapTcCfg, cfg.rt = rt →
    TcMemSafeLower (bagAdd cfg.envData.bag cfg.rest) rt 0#64 cfg.stRaw cfg.tcRaw (2 ^ 64)
      (SfSnapTcInv cfg) Γext

/-- **Master `SfTcCoreTotalSafe` `tc4` Discharge from `#80 TcTotalTerm` + `#82 AddInd` Slot!**
Discharges ALL `4` TC callbacks (`hChkSafe`, `hEsSafe`, `hIpSafe`, `hDeqSafe`) + monotonicity +
`sfCanonΓ2` membership via `#80`'s `lkTcFullRec_{check,ensureSort,isProp,isDefEq}_totalMemSafe`
(`lkTcFullMemSafe_ind`), leaving ONLY `addInd : SfAddIndSafeSlot` (`#82`)! -/
def sfTcCoreTotalSafe_of_tcTotalTerm_and_addInd
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addInd : SfAddIndSafeSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt) :
    SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt :=
  { S_tcCheck := sfSnapTcRecSpec tc4.Γext lk_tc_check
    S_tcEnsureSort := sfSnapTcRecSpec tc4.Γext lk_tc_ensure_sort
    S_tcIsProp := sfSnapTcRecSpec tc4.Γext lk_tc_is_prop
    S_tcIsDefEq := sfSnapTcRecSpec tc4.Γext lk_tc_is_def_eq
    S_envAddInd := addInd.S_envAddInd
    hChkM := sfSnapTcRecSpec_mono tc4.Γext lk_tc_check
    hEsM := sfSnapTcRecSpec_mono tc4.Γext lk_tc_ensure_sort
    hIpM := sfSnapTcRecSpec_mono tc4.Γext lk_tc_is_prop
    hDeqM := sfSnapTcRecSpec_mono tc4.Γext lk_tc_is_def_eq
    hAddIndM := addInd.hAddIndM
    hChkHas := tc4.hChkHas
    hEsHas := tc4.hEsHas
    hIpHas := tc4.hIpHas
    hDeqHas := tc4.hDeqHas
    hAddIndHas := addInd.hAddIndHas
    hChkSafe := fun {envRaw stRaw tcRaw mrd fuel e lps safety eV lpsV envData td st rest F m Q}
        hrtNe htcNe hEnv hTc hVer hE hLps hER hLR hm hQ => by
      obtain ⟨hEnter, hKeepNone⟩ := sfSnapTcInv_enter hrtNe htcNe hEnv hTc hVer hm
      have hRawKeep : ∀ q sz cap,
          (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
          lkDecodeModel.rawLive st q sz cap →
          (if lkDecodeTcCacheBufs td q = none then st.2 q else none) = some cap :=
        fun q sz cap hK hL => by rw [hKeepNone q hK]; exact hL.1
      exact lkTcFullRec_check_totalMemSafe (tc4.hLower _ rfl) hEnter hE
        (rcReachMs_zero_of_bag_br hER) hLps (heapReach_rcSupp_of_bag_br hLR)
        fun r H' m' hStep hInv' hRes => by
          obtain ⟨lh, ln, lp, ds, er, lps', rd', mrd', fuel', err', pad', de1, de2, dnm,
            hooks', nms', st', ex', td', hH', hPres, hEnv', hTc', hm'⟩ :=
            sfSnapTcInv_exit_ptr hrtNe htcNe hEnv.1 hRawKeep hStep hInv'
          exact hQ r lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms'
            st' ex' td' m' hPres hEnv' hTc' (fun ⟨_, hrNe⟩ => hH'.symm ▸ hRes hrNe) hm'
    hEsSafe := fun {envRaw stRaw tcRaw mrd fuel se oe safety seV oeV envData td st rest F m Q}
        hrtNe htcNe hEnv hTc hVer hSe hOe hSeR hOeR hm hQ => by
      obtain ⟨hEnter, hKeepNone⟩ := sfSnapTcInv_enter hrtNe htcNe hEnv hTc hVer hm
      have hRawKeep : ∀ q sz cap,
          (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
          lkDecodeModel.rawLive st q sz cap →
          (if lkDecodeTcCacheBufs td q = none then st.2 q else none) = some cap :=
        fun q sz cap hK hL => by rw [hKeepNone q hK]; exact hL.1
      exact lkTcFullRec_ensureSort_totalMemSafe (tc4.hLower _ rfl) hEnter hSe
        (rcReachMs_zero_of_bag_br hSeR) (liveExprIn_liveObjAtH hOe)
        (Or.inr (rcReachMs_zero_of_bag_br hOeR))
        fun r H' m' hStep hInv' hRes => by
          obtain ⟨lh, ln, lp, ds, er, lps', rd', mrd', fuel', err', pad', de1, de2, dnm,
            hooks', nms', st', ex', td', hH', hPres, hEnv', hTc', hm'⟩ :=
            sfSnapTcInv_exit_ptr hrtNe htcNe hEnv.1 hRawKeep hStep hInv'
          exact hQ r lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms'
            st' ex' td' m' hPres hEnv' hTc'
            (fun ⟨_, hrNe⟩ => let ⟨uE, huE⟩ := hRes hrNe; ⟨.sort uE, hH'.symm ▸ huE⟩) hm'
    hIpSafe := fun {envRaw stRaw tcRaw mrd fuel ty safety tyV envData td st rest F m Q}
        hrtNe htcNe hEnv hTc hVer hTy hTyR hm hQ => by
      obtain ⟨hEnter, hKeepNone⟩ := sfSnapTcInv_enter hrtNe htcNe hEnv hTc hVer hm
      have hRawKeep : ∀ q sz cap,
          (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
          lkDecodeModel.rawLive st q sz cap →
          (if lkDecodeTcCacheBufs td q = none then st.2 q else none) = some cap :=
        fun q sz cap hK hL => by rw [hKeepNone q hK]; exact hL.1
      exact lkTcFullRec_isProp_totalMemSafe (tc4.hLower _ rfl) hEnter hTy
        (rcReachMs_zero_of_bag_br hTyR)
        fun r H' m' hStep hInv' => by
          obtain ⟨lh, ln, lp, ds, er, lps', rd', mrd', fuel', err', pad', de1, de2, dnm,
            hooks', nms', st', ex', td', _, hPres, hEnv', hTc', hm'⟩ :=
            sfSnapTcInv_exit_i32 hrtNe htcNe hEnv.1 hRawKeep hStep hInv'
          exact hQ r lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms'
            st' ex' td' m' hPres hEnv' hTc' hm'
    hDeqSafe := fun {envRaw stRaw tcRaw mrd fuel t s safety tV sV envData td st rest F m Q}
        hrtNe htcNe hEnv hTc hVer hT hS hTR hSR hm hQ => by
      obtain ⟨hEnter, hKeepNone⟩ := sfSnapTcInv_enter hrtNe htcNe hEnv hTc hVer hm
      have hRawKeep : ∀ q sz cap,
          (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
          lkDecodeModel.rawLive st q sz cap →
          (if lkDecodeTcCacheBufs td q = none then st.2 q else none) = some cap :=
        fun q sz cap hK hL => by rw [hKeepNone q hK]; exact hL.1
      exact lkTcFullRec_isDefEq_totalMemSafe (tc4.hLower _ rfl) hEnter hT
        (rcReachMs_zero_of_bag_br hTR) hS (rcReachMs_zero_of_bag_br hSR)
        fun r H' m' hStep hInv' => by
          obtain ⟨lh, ln, lp, ds, er, lps', rd', mrd', fuel', err', pad', de1, de2, dnm,
            hooks', nms', st', ex', td', _, hPres, hEnv', hTc', hm'⟩ :=
            sfSnapTcInv_exit_i32 hrtNe htcNe hEnv.1 hRawKeep hStep hInv'
          exact hQ r lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms'
            st' ex' td' m' hPres hEnv' hTc' hm'
    hAddIndSafe := fun hrt hctx hops hEnv hTc hDecl hR hm hQ =>
      addInd.hAddIndSafe hrt hctx hops hEnv hTc hDecl hR hm hQ }

/-- Real compiled `lk_sf_ad_check` callback step discharged directly from `#80 TcTotalTerm` +
`#82` slot. -/
theorem sfSafeSnap_adCheck_of_tcTotalTerm
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt envRaw stRaw ctxRaw mrd fuel e lps outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {eV : LkExpr} {lpsV : List LkName}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addInd : SfAddIndSafeSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOutNe : outErr ≠ 0#64)
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw td)
    (hE : ∀ st' : DecodeSt,
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      LiveExprIn st'.1 e eV)
    (hLps : ∀ st' : DecodeSt,
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      LiveLpsIn st'.1 lps lpsV)
    (hER : HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) e)
    (hLR : HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) lps)
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
           sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
           td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
           cell (t := i32) outErr oldErr ⋆ F) m)
    (hQ : ∀ (r : BitVec 64) (err : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag rest)
        (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (err = 0#32 ∧ r ≠ 0#64 → ∃ eOut, LiveExprIn st'.1 r eOut) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (bagOfOptPtr r) (bagAdd td'.bag (bagAdd envData.bag rest)))) ⋆
       sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
       td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆
       cell (t := i32) outErr err ⋆ F) m' →
      Q (r, ()) m') :
    lkSfAdExprCbSpec lkSfAllocTcExtSpec (sfSnapTcRecSpec tc4.Γext lk_tc_check)
      lkSfFreeTcExtSpec 13#32 (ctxRaw, envRaw, safety, e, lps, outErr, ()) m Q
      (fun _ _ _ _ => False) :=
  sfSafeTc_adCheck_step (sfTcCoreTotalSafe_of_tcTotalTerm_and_addInd tc4 addInd)
    hrtNe hCtxNe hOutNe hEnv hTc hE hLps hER hLR hm hQ

/-- Real compiled `lk_sf_ad_ensure_sort` callback step discharged directly from `#80 TcTotalTerm` +
`#82` slot. -/
theorem sfSafeSnap_adEnsureSort_of_tcTotalTerm
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt envRaw stRaw ctxRaw mrd fuel se oe outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {seV oeV : LkExpr}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addInd : SfAddIndSafeSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOutNe : outErr ≠ 0#64)
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw td)
    (hSe : ∀ st' : DecodeSt,
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      LiveExprIn st'.1 se seV)
    (hOe : ∀ st' : DecodeSt,
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      LiveExprIn st'.1 oe oeV)
    (hSeR : HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) se)
    (hOeR : HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) oe)
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
           sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
           td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
           cell (t := i32) outErr oldErr ⋆ F) m)
    (hQ : ∀ (r : BitVec 64) (err : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag rest)
        (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (err = 0#32 ∧ r ≠ 0#64 → ∃ eOut, LiveExprIn st'.1 r eOut) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (bagOfOptPtr r) (bagAdd td'.bag (bagAdd envData.bag rest)))) ⋆
       sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
       td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆
       cell (t := i32) outErr err ⋆ F) m' →
      Q (r, ()) m') :
    lkSfAdExprCbSpec lkSfAllocTcExtSpec (sfSnapTcRecSpec tc4.Γext lk_tc_ensure_sort)
      lkSfFreeTcExtSpec 7#32 (ctxRaw, envRaw, safety, se, oe, outErr, ()) m Q
      (fun _ _ _ _ => False) :=
  sfSafeTc_adEnsureSort_step (sfTcCoreTotalSafe_of_tcTotalTerm_and_addInd tc4 addInd)
    hrtNe hCtxNe hOutNe hEnv hTc hSe hOe hSeR hOeR hm hQ

/-- Real compiled `lk_sf_ad_is_prop` callback step discharged directly from `#80 TcTotalTerm` +
`#82` slot. -/
theorem sfSafeSnap_adIsProp_of_tcTotalTerm
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt envRaw stRaw ctxRaw mrd fuel ty outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {tyV : LkExpr}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addInd : SfAddIndSafeSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOutNe : outErr ≠ 0#64)
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw td)
    (hTy : ∀ st' : DecodeSt,
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      LiveExprIn st'.1 ty tyV)
    (hTyR : HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) ty)
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
           sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
           td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
           cell (t := i32) outErr oldErr ⋆ F) m)
    (hQ : ∀ (res err : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag rest)
        (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd td'.bag (bagAdd envData.bag rest))) ⋆
       sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
       td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆
       cell (t := i32) outErr err ⋆ F) m' →
      Q (res, ()) m') :
    lkSfAdIsPropSpec lkSfAllocTcExtSpec (sfSnapTcRecSpec tc4.Γext lk_tc_is_prop)
      lkSfFreeTcExtSpec (ctxRaw, envRaw, safety, ty, outErr, ()) m Q (fun _ _ _ _ => False) :=
  sfSafeTc_adIsProp_step (sfTcCoreTotalSafe_of_tcTotalTerm_and_addInd tc4 addInd)
    hrtNe hCtxNe hOutNe hEnv hTc hTy hTyR hm hQ

/-- Real compiled `lk_sf_ad_is_def_eq` callback step discharged directly from `#80 TcTotalTerm` +
`#82` slot. -/
theorem sfSafeSnap_adIsDefEq_of_tcTotalTerm
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt envRaw stRaw ctxRaw mrd fuel t s outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {tV sV : LkExpr}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addInd : SfAddIndSafeSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOutNe : outErr ≠ 0#64)
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw td)
    (hT : ∀ st' : DecodeSt,
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      LiveExprIn st'.1 t tV)
    (hS : ∀ st' : DecodeSt,
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      LiveExprIn st'.1 s sV)
    (hTR : HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) t)
    (hSR : HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) s)
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
           sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
           td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
           cell (t := i32) outErr oldErr ⋆ F) m)
    (hQ : ∀ (res err : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag rest)
        (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd td'.bag (bagAdd envData.bag rest))) ⋆
       sfCtxMem ctxRaw stRaw 0#64 mrd fuel le pad ⋆
       td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆
       cell (t := i32) outErr err ⋆ F) m' →
      Q (res, ()) m') :
    lkSfAdIsDefEqSpec lkSfAllocTcExtSpec (sfSnapTcRecSpec tc4.Γext lk_tc_is_def_eq)
      lkSfFreeTcExtSpec (ctxRaw, envRaw, safety, t, s, outErr, ()) m Q (fun _ _ _ _ => False) :=
  sfSafeTc_adIsDefEq_step (sfTcCoreTotalSafe_of_tcTotalTerm_and_addInd tc4 addInd)
    hrtNe hCtxNe hOutNe hEnv hTc hT hS hTR hSR hm hQ

end

/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 SfSnapTcCfg
#assert_std3 SfSnapTcInv
#assert_std3 sfSnapTcInv_enter
#assert_std3 sfSnapTcInv_exit_ptr
#assert_std3 sfSnapTcInv_exit_i32
#assert_std3 SfAddIndSafeSlot
#assert_std3 sfSnapTcRecSpec
#assert_std3 sfSnapTcRecSpec_mono
#assert_std3 SfSnapTc4RecBridge
#assert_std3 sfTcCoreTotalSafe_of_tcTotalTerm_and_addInd
#assert_std3 sfSafeSnap_adCheck_of_tcTotalTerm
#assert_std3 sfSafeSnap_adEnsureSort_of_tcTotalTerm
#assert_std3 sfSafeSnap_adIsProp_of_tcTotalTerm
#assert_std3 sfSafeSnap_adIsDefEq_of_tcTotalTerm

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBridge
