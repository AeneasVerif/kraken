/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeMapRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Reachable-MPZ Clean Invariant & Core Combinators (`SingleFile/UnivMpzBoundLeReach`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) shared combinator library
bridging `SfTcMemSafeInvAtMemReach` to unconditional `LkHeapNoDanglingH` (via `lkHeapMaskTwoZone`)
for discharging ALL 4/4 parts (`153/153` fields) of `TcMemSafeLower`:

1. **TwoZone Payload Mask (`lkHeapMaskTwoZone`, `SfTcMemSafeInvAtMemReachClean`):**
   Masks non-two-zone payload tags (`.closure`/`.thunk`/`.task`/`.ref`/`.promise`) in the exposed
   strict subheap `H = lkHeapMaskTwoZone H_sub` while keeping `.ctor`, `.array`, `.sarray`,
   `.string`, `.mpz`, `.external` 100% identical:
   - Unconditional `LkHeapNoDanglingH (lkHeapMaskTwoZone H_sub)` for EVERY `H_real`!
   - Exact bidirectional equivalence (`↔`) on ALL `Live*In`, `LkTwoZoneCtor`, `LkArrayPtrs`,
     `TwoZoneEdge`, `HeapReach`, `RcReachMs`, `LkLiveObjAtH`, `MsStep`, and `LkHeapExt`!
   - 0-cost entry from `#80`/`#91` strict `SfTcMemSafeInvAtMem` and direct bridge to
     `SfTcMemSafeInvAtMemReach`!
2. **Inclusive-MPZ Unpack/Repack Combinators (`msReach_algLe_*`):**
   `msReach_algLe_sameR`, `msReach_algLe_sameR_ext`, `msReach_algLe_add1`,
   `msReach_algLe_consume`, `lkHeapMpzBoundWfOnReach_of_subPay`,
   `lkHeapMpzBoundWfOnReach_of_incAtN`, `lkHeapMpzBoundWfOnReach_add_root`.
3. **Core Runtime & Diagnostic Specs on `SfTcMemSafeInvAtMemReach`:**
   `msReach_lk_inc_spec`, `msReach_lk_dec_spec`, `msReach_setErr_spec`, `msReach_setErr0_sameH`,
   `msReach_syncEnv_spec`, `msReach_split_multiHeap_sub`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase (upCell64_det)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf LkHeapExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc (lkHeapExt_of_incAtN)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpRc (LkHeapExt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeMapRc
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeReach leaked arch imports: {arch.toList}"

private theorem lkTwoZoneExt_payWf_r {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap := by
  obtain ⟨mZ, _, _, _, ⟨_, hZP⟩, _⟩ := sep_iff.mp hm
  obtain ⟨mC, _, _, _, hC, _⟩ := sep_iff.mp hZP
  rcases hC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcore, _, _⟩
  exact fun p o hp => (hcore p o (Or.inl hp)).2.2.2.2.2.1

private theorem ms_rcAdd1_eq_r (R_loc R_env R : BitVec 64 → Nat) (x : BitVec 64) :
    (fun q => R_loc q + rcFull R_env (rcAdd1 R x) q) =
      rcAdd1 (fun q => R_loc q + rcFull R_env R q) x := by
  funext q; unfold rcFull rcAdd1; dsimp only; split <;> omega

private theorem ms_rcAdd1_ite_eq_r (R_loc R_env R : BitVec 64 → Nat) (r : BitVec 64) :
    (fun q => R_loc q + rcFull R_env (if r = 0#64 then R else rcAdd1 R r) q) =
      (if r = 0#64 then (fun q => R_loc q + rcFull R_env R q)
       else rcAdd1 (fun q => R_loc q + rcFull R_env R q) r) := by
  by_cases h : r = 0#64
  · simp [h]
  · simp only [h, ↓reduceIte]; exact ms_rcAdd1_eq_r R_loc R_env R r

public section

/-! ## 1. TwoZone Payload Mask (`lkHeapMaskTwoZone`) & `SfTcMemSafeInvAtMemReachClean` -/

/-- Keep every kernel two-zone payload (`.ctor`, `.array`, `.sarray`, `.string`, `.mpz`,
`.external`) verbatim and mask non-two-zone runtime payloads (`.closure`/`.thunk`/`.task`/`.ref`/
`.promise`) to child-free `.sarray 0 0 []`, preserving `hdr` and `cap` identically. -/
@[expose] def lkMaskNonTwoZoneObj (o : LkHeapObj) : LkHeapObj :=
  match o.pay with
  | .ctor _ _ => o
  | .array _ _ => o
  | .sarray _ _ _ => o
  | .string _ _ _ _ => o
  | .mpz _ _ _ _ _ => o
  | .external _ _ => o
  | _ => { o with pay := .sarray 0 0 [] }

/-- Pointwise masked heap exposing identical `.ctor`/`.array`/`.string`/`.mpz` structure with
unconditional `LkHeapNoDanglingH` on any `TwoZoneEdge`-closed subheap! -/
@[expose] def lkHeapMaskTwoZone (H : LkHeapMap) : LkHeapMap :=
  fun p => (H p).map lkMaskNonTwoZoneObj

/-- Parametric clean reachable-MPZ memory-safety invariant exposing `H = lkHeapMaskTwoZone H_sub`
(guaranteed `LkHeapWf H`, `LkHeapNoDanglingH H`, and `LkHeapMpzBoundWf H` with 0 extra hyps!). -/
@[expose] def SfTcMemSafeInvAtMemReachCleanEx (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (d k : Nat) (m : Mem 64) : Prop :=
  ∃ H_sub, SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H_sub R A F d k m ∧
    H = lkHeapMaskTwoZone H_sub

/-- Clean reachable-MPZ memory-safety invariant exposing `H = lkHeapMaskTwoZone H_sub`
(100% backwards-compatible specialization at `rawBase = ∅`, `extInv = sfDefaultHooksExtInv`). -/
@[expose] def SfTcMemSafeInvAtMemReachClean (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (d k : Nat) (m : Mem 64) : Prop :=
  SfTcMemSafeInvAtMemReachCleanEx cfg AllocMap.empty (sfDefaultHooksExtInv cfg Ψ) H R A F d k m

theorem lkMaskNonTwoZoneObj_hdr (o : LkHeapObj) : (lkMaskNonTwoZoneObj o).hdr = o.hdr := by
  cases hp : o.pay <;> simp [lkMaskNonTwoZoneObj, hp]

theorem lkMaskNonTwoZoneObj_cap (o : LkHeapObj) : (lkMaskNonTwoZoneObj o).cap = o.cap := by
  cases hp : o.pay <;> simp [lkMaskNonTwoZoneObj, hp]

theorem lkMaskNonTwoZoneObj_ctor_iff (o : LkHeapObj) (objs : List (BitVec 64)) (sc : List UInt8) :
    (lkMaskNonTwoZoneObj o).pay = .ctor objs sc ↔ o.pay = .ctor objs sc := by
  cases hp : o.pay <;> simp [lkMaskNonTwoZoneObj, hp]

theorem lkMaskNonTwoZoneObj_array_iff (o : LkHeapObj) (ac : Nat) (es : List (BitVec 64)) :
    (lkMaskNonTwoZoneObj o).pay = .array ac es ↔ o.pay = .array ac es := by
  cases hp : o.pay <;> simp [lkMaskNonTwoZoneObj, hp]

theorem lkMaskNonTwoZoneObj_string_iff (o : LkHeapObj) (sz ac u : Nat)
    (bs : List UInt8) :
    (lkMaskNonTwoZoneObj o).pay = .string sz ac u bs ↔ o.pay = .string sz ac u bs := by
  cases hp : o.pay <;> simp [lkMaskNonTwoZoneObj, hp]

theorem lkMaskNonTwoZoneObj_mpz_iff (o : LkHeapObj) (a s : BitVec 32) (d : BitVec 64)
    (ls : List (BitVec 64)) (c : Nat) :
    (lkMaskNonTwoZoneObj o).pay = .mpz a s d ls c ↔ o.pay = .mpz a s d ls c := by
  cases hp : o.pay <;> simp [lkMaskNonTwoZoneObj, hp]

theorem lkHeapMaskTwoZone_wf {H : LkHeapMap} (hwf : LkHeapWf H) :
    LkHeapWf (lkHeapMaskTwoZone H) := by
  intro p o hp
  unfold lkHeapMaskTwoZone at hp
  cases hHp : H p with
  | none => rw [hHp] at hp; cases hp
  | some o0 => exact hwf p o0 hHp

theorem lkHeapMaskTwoZone_mpzBound {H : LkHeapMap} (hB : LkHeapMpzBoundWf H) :
    LkHeapMpzBoundWf (lkHeapMaskTwoZone H) := by
  intro p o a s d ls c hp hpay
  unfold lkHeapMaskTwoZone at hp
  cases hHp : H p with
  | none => rw [hHp] at hp; cases hp
  | some o0 =>
    rw [hHp] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
    exact hB p o0 a s d ls c hHp ((lkMaskNonTwoZoneObj_mpz_iff o0 a s d ls c).mp hpay)

theorem lkHeapMaskTwoZone_noDangling {H H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    (hSub : LkHeapStrictSub H H_real roots) (hwf : LkHeapWf H_real)
    (hnd : LkHeapNoDanglingH H_real) (hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap) :
    LkHeapNoDanglingH (lkHeapMaskTwoZone H) := by
  intro q o hq c hc
  unfold lkHeapMaskTwoZone at hq
  cases hHq : H q with
  | none => rw [hHq] at hq; cases hq
  | some o0 =>
    rw [hHq] at hq; simp only [Option.map_some, Option.some.injEq] at hq; subst hq
    have hqR := hSub.1 q o0 hHq
    have hwfq := hpayWf q o0 hqR
    cases hp : o0.pay with
    | ctor objs sc =>
      simp only [lkMaskNonTwoZoneObj, hp, LkObjPayload.children] at hc
      rcases hnd q o0 hqR c (by rw [hp]; exact hc) with rfl | hsc | ⟨oc, hoc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · rw [hp] at hwfq
        have hedge : TwoZoneEdge H_real LkPersistMap.empty q c :=
          Or.inl ⟨o0.hdr.tag.toNat, objs, sc,
            ⟨(hwf q o0 hqR).1, (hwf q o0 hqR).2, Or.inl ⟨o0, hqR, rfl, hwfq.2.1, hp⟩⟩, hc⟩
        exact Or.inr (Or.inr ⟨lkMaskNonTwoZoneObj oc,
          by unfold lkHeapMaskTwoZone; rw [hSub.2.2.1 q o0 hHq c hedge oc hoc]; rfl⟩)
    | array ac es =>
      simp only [lkMaskNonTwoZoneObj, hp, LkObjPayload.children] at hc
      rcases hnd q o0 hqR c (by rw [hp]; exact hc) with rfl | hsc | ⟨oc, hoc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · rw [hp] at hwfq
        have hedge : TwoZoneEdge H_real LkPersistMap.empty q c :=
          Or.inr ⟨es,
            ⟨(hwf q o0 hqR).1, (hwf q o0 hqR).2, Or.inl ⟨o0, ac, hqR, hwfq.1, hp⟩⟩, hc⟩
        exact Or.inr (Or.inr ⟨lkMaskNonTwoZoneObj oc,
          by unfold lkHeapMaskTwoZone; rw [hSub.2.2.1 q o0 hHq c hedge oc hoc]; rfl⟩)
    | closure _ _ _ _ _ => simp [lkMaskNonTwoZoneObj, hp, LkObjPayload.children] at hc
    | sarray _ _ _ => simp [lkMaskNonTwoZoneObj, hp, LkObjPayload.children] at hc
    | string _ _ _ _ => simp [lkMaskNonTwoZoneObj, hp, LkObjPayload.children] at hc
    | mpz _ _ _ _ _ => simp [lkMaskNonTwoZoneObj, hp, LkObjPayload.children] at hc
    | thunk _ _ => simp [lkMaskNonTwoZoneObj, hp, LkObjPayload.children] at hc
    | task _ _ => simp [lkMaskNonTwoZoneObj, hp, LkObjPayload.children] at hc
    | ref _ => simp [lkMaskNonTwoZoneObj, hp, LkObjPayload.children] at hc
    | external _ _ => simp [lkMaskNonTwoZoneObj, hp, LkObjPayload.children] at hc
    | promise _ => simp [lkMaskNonTwoZoneObj, hp, LkObjPayload.children] at hc

theorem lkLiveObjAtH_mask_iff {H : LkHeapMap} {p : BitVec 64} :
    LkLiveObjAtH (lkHeapMaskTwoZone H) p ↔ LkLiveObjAtH H p := by
  constructor
  · rintro (rfl | hsc | ⟨o, ho⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · unfold lkHeapMaskTwoZone at ho
      cases hHp : H p with
      | none => rw [hHp] at ho; cases ho
      | some o0 => exact Or.inr (Or.inr ⟨o0, hHp⟩)
  · rintro (rfl | hsc | ⟨o0, ho0⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr ⟨lkMaskNonTwoZoneObj o0, by unfold lkHeapMaskTwoZone; rw [ho0]; rfl⟩)

theorem lkTwoZoneCtor_mask_iff {H : LkHeapMap} {P : LkPersistMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8} :
    LkTwoZoneCtor (lkHeapMaskTwoZone H) P p tag objs sc ↔ LkTwoZoneCtor H P p tag objs sc := by
  constructor
  · rintro ⟨hp0, hns, ⟨o, ho, ht, hot, hpay⟩ | hP⟩
    · unfold lkHeapMaskTwoZone at ho
      cases hHp : H p with
      | none => rw [hHp] at ho; cases ho
      | some o0 =>
        rw [hHp] at ho; simp only [Option.map_some, Option.some.injEq] at ho; subst ho
        rw [lkMaskNonTwoZoneObj_hdr] at ht hot
        exact ⟨hp0, hns, Or.inl ⟨o0, hHp, ht, hot,
          (lkMaskNonTwoZoneObj_ctor_iff o0 objs sc).mp hpay⟩⟩
    · exact ⟨hp0, hns, Or.inr hP⟩
  · rintro ⟨hp0, hns, ⟨o0, ho0, ht, hot, hpay⟩ | hP⟩
    · refine ⟨hp0, hns, Or.inl ⟨lkMaskNonTwoZoneObj o0,
        by unfold lkHeapMaskTwoZone; rw [ho0]; rfl, ?_, ?_, ?_⟩⟩
      · rw [lkMaskNonTwoZoneObj_hdr]; exact ht
      · rw [lkMaskNonTwoZoneObj_hdr]; exact hot
      · exact (lkMaskNonTwoZoneObj_ctor_iff o0 objs sc).mpr hpay
    · exact ⟨hp0, hns, Or.inr hP⟩

theorem lkArrayPtrs_mask_iff {H : LkHeapMap} {P : LkPersistMap} {es : List (BitVec 64)}
    {p : BitVec 64} :
    LkArrayPtrs (lkHeapMaskTwoZone H) P es p ↔ LkArrayPtrs H P es p := by
  constructor
  · rintro ⟨hp0, hns, ⟨o, ac, ho, ht, hpay⟩ | hP⟩
    · unfold lkHeapMaskTwoZone at ho
      cases hHp : H p with
      | none => rw [hHp] at ho; cases ho
      | some o0 =>
        rw [hHp] at ho; simp only [Option.map_some, Option.some.injEq] at ho; subst ho
        rw [lkMaskNonTwoZoneObj_hdr] at ht
        exact ⟨hp0, hns, Or.inl ⟨o0, ac, hHp, ht,
          (lkMaskNonTwoZoneObj_array_iff o0 ac es).mp hpay⟩⟩
    · exact ⟨hp0, hns, Or.inr hP⟩
  · rintro ⟨hp0, hns, ⟨o0, ac, ho0, ht, hpay⟩ | hP⟩
    · refine ⟨hp0, hns, Or.inl ⟨lkMaskNonTwoZoneObj o0, ac,
        by unfold lkHeapMaskTwoZone; rw [ho0]; rfl, ?_, ?_⟩⟩
      · rw [lkMaskNonTwoZoneObj_hdr]; exact ht
      · exact (lkMaskNonTwoZoneObj_array_iff o0 ac es).mpr hpay
    · exact ⟨hp0, hns, Or.inr hP⟩

theorem twoZoneEdge_mask_iff {H : LkHeapMap} {P : LkPersistMap} {p q : BitVec 64} :
    TwoZoneEdge (lkHeapMaskTwoZone H) P p q ↔ TwoZoneEdge H P p q := by
  unfold TwoZoneEdge
  simp only [lkTwoZoneCtor_mask_iff, lkArrayPtrs_mask_iff]

theorem heapReach_mask_iff {H : LkHeapMap} {roots : BitVec 64 → Prop} {p : BitVec 64} :
    HeapReach (lkHeapMaskTwoZone H) roots p ↔ HeapReach H roots p := by
  constructor
  · intro h; induction h with
    | root hr => exact TwoZoneReach.root hr
    | step _ he ih => exact TwoZoneReach.step ih (twoZoneEdge_mask_iff.mp he)
  · intro h; induction h with
    | root hr => exact TwoZoneReach.root hr
    | step _ he ih => exact TwoZoneReach.step ih (twoZoneEdge_mask_iff.mpr he)

theorem rcReachMs_mask_iff {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {p : BitVec 64} :
    RcReachMs R_env R (lkHeapMaskTwoZone H) p ↔ RcReachMs R_env R H p :=
  heapReach_mask_iff

theorem liveNatIn_mask_iff {H : LkHeapMap} {p : BitVec 64} {n : Nat} :
    LiveNatIn (lkHeapMaskTwoZone H) p n ↔ LiveNatIn H p n := by
  constructor
  · rintro ((hsm | ⟨hp0, o, a, s, d, ls, c, ho, ht, hpay, h1, h2, h3, h4, h5⟩) | hP)
    · exact Or.inl (Or.inl hsm)
    · unfold lkHeapMaskTwoZone at ho
      cases hHp : H p with
      | none => rw [hHp] at ho; cases ho
      | some o0 =>
        rw [hHp] at ho; simp only [Option.map_some, Option.some.injEq] at ho; subst ho
        rw [lkMaskNonTwoZoneObj_hdr] at ht
        exact Or.inl (Or.inr ⟨hp0, o0, a, s, d, ls, c, hHp, ht,
          (lkMaskNonTwoZoneObj_mpz_iff o0 a s d ls c).mp hpay, h1, h2, h3, h4, h5⟩)
    · exact Or.inr hP
  · rintro ((hsm | ⟨hp0, o0, a, s, d, ls, c, ho0, ht, hpay, h1, h2, h3, h4, h5⟩) | hP)
    · exact Or.inl (Or.inl hsm)
    · refine Or.inl (Or.inr ⟨hp0, lkMaskNonTwoZoneObj o0, a, s, d, ls, c,
        by unfold lkHeapMaskTwoZone; rw [ho0]; rfl, ?_, ?_, h1, h2, h3, h4, h5⟩)
      · rw [lkMaskNonTwoZoneObj_hdr]; exact ht
      · exact (lkMaskNonTwoZoneObj_mpz_iff o0 a s d ls c).mpr hpay
    · exact Or.inr hP

theorem lkStringRealizes_mask_iff {H : LkHeapMap} {p : BitVec 64} {bs : List UInt8} :
    LkStringRealizes (lkHeapMaskTwoZone H) LkPersistMap.empty p bs ↔
      LkStringRealizes H LkPersistMap.empty p bs := by
  constructor
  · rintro ⟨hp0, hns, hlt, ⟨o, sz, ac, u, ho, ht, hpay, hsz⟩ | hP⟩
    · unfold lkHeapMaskTwoZone at ho
      cases hHp : H p with
      | none => rw [hHp] at ho; cases ho
      | some o0 =>
        rw [hHp] at ho; simp only [Option.map_some, Option.some.injEq] at ho; subst ho
        rw [lkMaskNonTwoZoneObj_hdr] at ht
        exact ⟨hp0, hns, hlt, Or.inl ⟨o0, sz, ac, u, hHp, ht,
          (lkMaskNonTwoZoneObj_string_iff o0 sz ac u (bs ++ [0])).mp hpay, hsz⟩⟩
    · exact ⟨hp0, hns, hlt, Or.inr hP⟩
  · rintro ⟨hp0, hns, hlt, ⟨o0, sz, ac, u, ho0, ht, hpay, hsz⟩ | hP⟩
    · refine ⟨hp0, hns, hlt, Or.inl ⟨lkMaskNonTwoZoneObj o0, sz, ac, u,
        by unfold lkHeapMaskTwoZone; rw [ho0]; rfl, ?_, ?_, hsz⟩⟩
      · rw [lkMaskNonTwoZoneObj_hdr]; exact ht
      · exact (lkMaskNonTwoZoneObj_string_iff o0 sz ac u (bs ++ [0])).mpr hpay
    · exact ⟨hp0, hns, hlt, Or.inr hP⟩

theorem liveNameIn_mask_iff {H : LkHeapMap} {p : BitVec 64} {nm : LkName} :
    LiveNameIn (lkHeapMaskTwoZone H) p nm ↔ LiveNameIn H p nm := by
  unfold LiveNameIn
  induction nm generalizing p with
  | anonymous => rfl
  | str pre s ih =>
    simp only [LkName.Realizes, lkTwoZoneCtor_mask_iff, lkStringRealizes_mask_iff, ih]
  | num pre n ih =>
    simp only [LkName.Realizes, lkTwoZoneCtor_mask_iff, ih]
    have hNat : ∀ q, LkNatTwoZone (lkHeapMaskTwoZone H) LkPersistMap.empty q n ↔
        LkNatTwoZone H LkPersistMap.empty q n := fun _ => liveNatIn_mask_iff
    simp only [hNat]

theorem liveLevelIn_mask_iff {H : LkHeapMap} {p : BitVec 64} {u : LkLevel} :
    LiveLevelIn (lkHeapMaskTwoZone H) p u ↔ LiveLevelIn H p u := by
  unfold LiveLevelIn
  induction u generalizing p with
  | zero => rfl
  | succ u ih => simp only [LkLevel.Realizes, lkTwoZoneCtor_mask_iff, ih]
  | max u v ihu ihv => simp only [LkLevel.Realizes, lkTwoZoneCtor_mask_iff, ihu, ihv]
  | imax u v ihu ihv => simp only [LkLevel.Realizes, lkTwoZoneCtor_mask_iff, ihu, ihv]
  | param nm =>
    simp only [LkLevel.Realizes, lkTwoZoneCtor_mask_iff]
    have hNm : ∀ q, nm.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
        nm.Realizes H LkPersistMap.empty q := fun _ => liveNameIn_mask_iff
    simp only [hNm]
  | mvar nm =>
    simp only [LkLevel.Realizes, lkTwoZoneCtor_mask_iff]
    have hNm : ∀ q, nm.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
        nm.Realizes H LkPersistMap.empty q := fun _ => liveNameIn_mask_iff
    simp only [hNm]

theorem liveLitIn_mask_iff {H : LkHeapMap} {p : BitVec 64} {l : LkLiteral} :
    LiveLitIn (lkHeapMaskTwoZone H) p l ↔ LiveLitIn H p l := by
  unfold LiveLitIn
  cases l with
  | natVal n =>
    simp only [LkLiteral.Realizes, lkTwoZoneCtor_mask_iff]
    have hNat : ∀ q, LkNatTwoZone (lkHeapMaskTwoZone H) LkPersistMap.empty q n ↔
        LkNatTwoZone H LkPersistMap.empty q n := fun _ => liveNatIn_mask_iff
    simp only [hNat]
  | strVal bs =>
    simp only [LkLiteral.Realizes, lkTwoZoneCtor_mask_iff, lkStringRealizes_mask_iff]

theorem liveLvlsIn_mask_iff {H : LkHeapMap} {p : BitVec 64} {us : List LkLevel} :
    LiveLvlsIn (lkHeapMaskTwoZone H) p us ↔ LiveLvlsIn H p us := by
  unfold LiveLvlsIn
  induction us generalizing p with
  | nil => rfl
  | cons u us ih =>
    simp only [LkListRealizes, lkTwoZoneCtor_mask_iff, ih]
    have hLv : ∀ q, u.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
        u.Realizes H LkPersistMap.empty q := fun _ => liveLevelIn_mask_iff
    simp only [hLv]

theorem liveLpsIn_mask_iff {H : LkHeapMap} {p : BitVec 64} {lps : List LkName} :
    LiveLpsIn (lkHeapMaskTwoZone H) p lps ↔ LiveLpsIn H p lps := by
  unfold LiveLpsIn
  induction lps generalizing p with
  | nil => rfl
  | cons nm lps ih =>
    simp only [LkListRealizes, lkTwoZoneCtor_mask_iff, ih]
    have hNm : ∀ q, nm.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
        nm.Realizes H LkPersistMap.empty q := fun _ => liveNameIn_mask_iff
    simp only [hNm]

private theorem lkIntTwoZone_mask_iff {H : LkHeapMap} {p : BitVec 64} {z : Int} :
    LkIntTwoZone (lkHeapMaskTwoZone H) LkPersistMap.empty p z ↔
      LkIntTwoZone H LkPersistMap.empty p z := by
  constructor
  · rintro (hsm | ⟨hbig, hp0, hns,
      ⟨o, a, s, d, ls, c, ho, ht, hpay, h1, h2, h3, h4, h5, h6⟩ | hP⟩)
    · exact Or.inl hsm
    · unfold lkHeapMaskTwoZone at ho
      cases hHp : H p with
      | none => rw [hHp] at ho; cases ho
      | some o0 =>
        rw [hHp] at ho; simp only [Option.map_some, Option.some.injEq] at ho; subst ho
        rw [lkMaskNonTwoZoneObj_hdr] at ht
        exact Or.inr ⟨hbig, hp0, hns, Or.inl ⟨o0, a, s, d, ls, c, hHp, ht,
          (lkMaskNonTwoZoneObj_mpz_iff o0 a s d ls c).mp hpay, h1, h2, h3, h4, h5, h6⟩⟩
    · exact Or.inr ⟨hbig, hp0, hns, Or.inr hP⟩
  · rintro (hsm | ⟨hbig, hp0, hns,
      ⟨o0, a, s, d, ls, c, ho0, ht, hpay, h1, h2, h3, h4, h5, h6⟩ | hP⟩)
    · exact Or.inl hsm
    · refine Or.inr ⟨hbig, hp0, hns, Or.inl ⟨lkMaskNonTwoZoneObj o0, a, s, d, ls, c,
        by unfold lkHeapMaskTwoZone; rw [ho0]; rfl, ?_, ?_, h1, h2, h3, h4, h5, h6⟩⟩
      · rw [lkMaskNonTwoZoneObj_hdr]; exact ht
      · exact (lkMaskNonTwoZoneObj_mpz_iff o0 a s d ls c).mpr hpay
    · exact Or.inr ⟨hbig, hp0, hns, Or.inr hP⟩

private theorem lkListRealizes_mask_iff {α : Type} {H : LkHeapMap}
    {R1 R2 : α → BitVec 64 → Prop} (hR : ∀ a q, R1 a q ↔ R2 a q) {xs : List α} {p : BitVec 64} :
    LkListRealizes (lkHeapMaskTwoZone H) LkPersistMap.empty R1 xs p ↔
      LkListRealizes H LkPersistMap.empty R2 xs p := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih => simp only [LkListRealizes, lkTwoZoneCtor_mask_iff, hR, ih]

private theorem lkSubstringRaw_mask_iff {H : LkHeapMap} {s : LkSubstringRaw} {p : BitVec 64} :
    s.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty p ↔ s.Realizes H LkPersistMap.empty p := by
  have hNat : ∀ n q, LkNatTwoZone (lkHeapMaskTwoZone H) LkPersistMap.empty q n ↔
      LkNatTwoZone H LkPersistMap.empty q n := fun _ _ => liveNatIn_mask_iff
  cases s
  simp only [LkSubstringRaw.Realizes, lkTwoZoneCtor_mask_iff, lkStringRealizes_mask_iff, hNat]

private theorem lkSourceInfo_mask_iff {H : LkHeapMap} {i : LkSourceInfo} {p : BitVec 64} :
    i.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty p ↔ i.Realizes H LkPersistMap.empty p := by
  have hNat : ∀ n q, LkNatTwoZone (lkHeapMaskTwoZone H) LkPersistMap.empty q n ↔
      LkNatTwoZone H LkPersistMap.empty q n := fun _ _ => liveNatIn_mask_iff
  cases i <;>
    simp only [LkSourceInfo.Realizes, lkTwoZoneCtor_mask_iff, lkSubstringRaw_mask_iff, hNat]

private theorem lkSyntaxPreresolved_mask_iff {H : LkHeapMap} {r : LkSyntaxPreresolved}
    {p : BitVec 64} :
    r.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty p ↔ r.Realizes H LkPersistMap.empty p := by
  have hNm : ∀ (nm : LkName) q, nm.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      nm.Realizes H LkPersistMap.empty q := fun _ _ => liveNameIn_mask_iff
  have hStr : ∀ (bs : List UInt8) q,
      LkStringRealizes (lkHeapMaskTwoZone H) LkPersistMap.empty q bs ↔
      LkStringRealizes H LkPersistMap.empty q bs := fun _ _ => lkStringRealizes_mask_iff
  cases r with
  | «namespace» ns => simp only [LkSyntaxPreresolved.Realizes, lkTwoZoneCtor_mask_iff, hNm]
  | decl nm flds =>
    simp only [LkSyntaxPreresolved.Realizes, lkTwoZoneCtor_mask_iff, hNm,
      lkListRealizes_mask_iff hStr]

mutual
private theorem lkSyntax_mask_iff (H : LkHeapMap) : ∀ (s : LkSyntax) (p : BitVec 64),
    s.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty p ↔ s.Realizes H LkPersistMap.empty p
  | .missing, _ => Iff.rfl
  | .node info kind args, p => by
    have hNm : ∀ q, kind.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
        kind.Realizes H LkPersistMap.empty q := fun _ => liveNameIn_mask_iff
    simp only [LkSyntax.Realizes, lkTwoZoneCtor_mask_iff, lkSourceInfo_mask_iff, hNm,
      lkArrayPtrs_mask_iff, lkSyntaxList_mask_iff H args]
  | .atom info val, p => by
    simp only [LkSyntax.Realizes, lkTwoZoneCtor_mask_iff, lkSourceInfo_mask_iff,
      lkStringRealizes_mask_iff]
  | .ident info rawVal val preres, p => by
    have hNm : ∀ q, val.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
        val.Realizes H LkPersistMap.empty q := fun _ => liveNameIn_mask_iff
    have hPre : ∀ (r : LkSyntaxPreresolved) q,
        r.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
          r.Realizes H LkPersistMap.empty q := fun _ _ => lkSyntaxPreresolved_mask_iff
    simp only [LkSyntax.Realizes, lkTwoZoneCtor_mask_iff, lkSourceInfo_mask_iff,
      lkSubstringRaw_mask_iff, hNm, lkListRealizes_mask_iff hPre]

private theorem lkSyntaxList_mask_iff (H : LkHeapMap) :
    ∀ (ss : List LkSyntax) (ps : List (BitVec 64)),
      LkSyntax.RealizesList (lkHeapMaskTwoZone H) LkPersistMap.empty ss ps ↔
        LkSyntax.RealizesList H LkPersistMap.empty ss ps
  | [], [] => Iff.rfl
  | s :: ss, p :: ps => by
    simp only [LkSyntax.RealizesList, lkSyntax_mask_iff H s p, lkSyntaxList_mask_iff H ss ps]
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
end

private theorem lkDataValue_mask_iff {H : LkHeapMap} {v : LkDataValue} {p : BitVec 64} :
    v.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty p ↔ v.Realizes H LkPersistMap.empty p := by
  have hNm : ∀ (nm : LkName) q, nm.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      nm.Realizes H LkPersistMap.empty q := fun _ _ => liveNameIn_mask_iff
  have hNat : ∀ (n : Nat) q, LkNatTwoZone (lkHeapMaskTwoZone H) LkPersistMap.empty q n ↔
      LkNatTwoZone H LkPersistMap.empty q n := fun _ _ => liveNatIn_mask_iff
  cases v <;> simp only [LkDataValue.Realizes, lkTwoZoneCtor_mask_iff, lkStringRealizes_mask_iff,
    hNm, hNat, lkIntTwoZone_mask_iff, lkSyntax_mask_iff]

private theorem lkMDataEntry_mask_iff {H : LkHeapMap} {e : LkName × LkDataValue} {p : BitVec 64} :
    LkMDataEntryRealizes (lkHeapMaskTwoZone H) LkPersistMap.empty e p ↔
      LkMDataEntryRealizes H LkPersistMap.empty e p := by
  rcases e with ⟨k, v⟩
  have hNm : ∀ q, k.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      k.Realizes H LkPersistMap.empty q := fun _ => liveNameIn_mask_iff
  simp only [LkMDataEntryRealizes, lkTwoZoneCtor_mask_iff, hNm, lkDataValue_mask_iff]

theorem liveExprIn_mask_iff {H : LkHeapMap} {p : BitVec 64} {e : LkExpr} :
    LiveExprIn (lkHeapMaskTwoZone H) p e ↔ LiveExprIn H p e := by
  unfold LiveExprIn
  have hNm : ∀ (nm : LkName) q, nm.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      nm.Realizes H LkPersistMap.empty q := fun _ _ => liveNameIn_mask_iff
  have hNat : ∀ (n : Nat) q, LkNatTwoZone (lkHeapMaskTwoZone H) LkPersistMap.empty q n ↔
      LkNatTwoZone H LkPersistMap.empty q n := fun _ _ => liveNatIn_mask_iff
  have hLv : ∀ (u : LkLevel) q, u.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      u.Realizes H LkPersistMap.empty q := fun _ _ => liveLevelIn_mask_iff
  have hLvs : ∀ (us : List LkLevel) q,
      LkListRealizes (lkHeapMaskTwoZone H) LkPersistMap.empty
        (LkLevel.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty) us q ↔
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us q :=
    fun _ _ => liveLvlsIn_mask_iff
  have hLit : ∀ (l : LkLiteral) q, l.Realizes (lkHeapMaskTwoZone H) LkPersistMap.empty q ↔
      l.Realizes H LkPersistMap.empty q := fun _ _ => liveLitIn_mask_iff
  induction e generalizing p with
  | bvar idx => simp only [LkExpr.Realizes, lkTwoZoneCtor_mask_iff, hNat]
  | fvar nm => simp only [LkExpr.Realizes, lkTwoZoneCtor_mask_iff, hNm]
  | mvar nm => simp only [LkExpr.Realizes, lkTwoZoneCtor_mask_iff, hNm]
  | sort u => simp only [LkExpr.Realizes, lkTwoZoneCtor_mask_iff, hLv]
  | const nm us => simp only [LkExpr.Realizes, lkTwoZoneCtor_mask_iff, hNm, hLvs]
  | app f a ihf iha => simp only [LkExpr.Realizes, lkTwoZoneCtor_mask_iff, ihf, iha]
  | lam nm ty body bi iht ihb =>
    simp only [LkExpr.Realizes, lkTwoZoneCtor_mask_iff, hNm, iht, ihb]
  | forallE nm ty body bi iht ihb =>
    simp only [LkExpr.Realizes, lkTwoZoneCtor_mask_iff, hNm, iht, ihb]
  | letE nm ty val body nd iht ihv ihb =>
    simp only [LkExpr.Realizes, lkTwoZoneCtor_mask_iff, hNm, iht, ihv, ihb]
  | lit l => simp only [LkExpr.Realizes, lkTwoZoneCtor_mask_iff, hLit]
  | mdata md e ih =>
    have hMd : ∀ (ent : LkName × LkDataValue) q,
        LkMDataEntryRealizes (lkHeapMaskTwoZone H) LkPersistMap.empty ent q ↔
          LkMDataEntryRealizes H LkPersistMap.empty ent q := fun _ _ => lkMDataEntry_mask_iff
    simp only [LkExpr.Realizes, lkTwoZoneCtor_mask_iff, lkListRealizes_mask_iff hMd, ih]
  | proj nm idx s ih => simp only [LkExpr.Realizes, lkTwoZoneCtor_mask_iff, hNm, hNat, ih]

theorem liveLctxEntryMemSafe_mask_iff {H : LkHeapMap} {dp : BitVec 64} {fid : LkName} :
    LiveLctxEntryMemSafe (lkHeapMaskTwoZone H) dp fid ↔ LiveLctxEntryMemSafe H dp fid := by
  unfold LiveLctxEntryMemSafe
  simp only [lkTwoZoneCtor_mask_iff, liveNatIn_mask_iff, liveNameIn_mask_iff, liveExprIn_mask_iff]

theorem liveLctxChainMemSafe_mask_iff {H : LkHeapMap} {nodes : List (BitVec 64)} {p : BitVec 64} :
    LiveLctxChainMemSafe (lkHeapMaskTwoZone H) nodes p ↔ LiveLctxChainMemSafe H nodes p := by
  constructor
  · intro h; induction h with
    | nil => exact .nil
    | cons hnot hc he _ ih =>
      exact .cons hnot (lkTwoZoneCtor_mask_iff.mp hc) (liveLctxEntryMemSafe_mask_iff.mp he) ih
  · intro h; induction h with
    | nil => exact .nil
    | cons hnot hc he _ ih =>
      exact .cons hnot (lkTwoZoneCtor_mask_iff.mpr hc) (liveLctxEntryMemSafe_mask_iff.mpr he) ih

theorem lkHeapLeOn_mask {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hle : LkHeapLeOn S H H') : LkHeapLeOn S (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') := by
  intro p o hS hp
  unfold lkHeapMaskTwoZone at hp
  cases hHp : H p with
  | none => rw [hHp] at hp; cases hp
  | some o0 =>
    rw [hHp] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
    obtain ⟨o1, ho1, hpay, ht, hot, hcs⟩ := hle p o0 hS hHp
    refine ⟨lkMaskNonTwoZoneObj o1, by unfold lkHeapMaskTwoZone; rw [ho1]; rfl, ?_, ?_, ?_, ?_⟩
    · cases hp0 : o0.pay <;> simp [lkMaskNonTwoZoneObj, hpay, hp0]
    · simp only [lkMaskNonTwoZoneObj_hdr, ht]
    · simp only [lkMaskNonTwoZoneObj_hdr, hot]
    · simp only [lkMaskNonTwoZoneObj_hdr, hcs]

theorem msStep_mask {R_env R : BitVec 64 → Nat} {H H' : LkHeapMap}
    (hst : MsStep R_env R H H') :
    MsStep R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') := by
  intro p o hr hp
  exact lkHeapLeOn_mask hst p o (heapReach_mask_iff.mp hr) hp

theorem lkHeapExt_mask {H H' : LkHeapMap} (hext : LkHeapExt H H') :
    LkHeapExt (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') := by
  refine ⟨lkHeapLeOn_mask hext.1, fun p o o' n hp hp' hrc => ?_⟩
  unfold lkHeapMaskTwoZone at hp hp'
  cases hHp : H p with
  | none => rw [hHp] at hp; cases hp
  | some o0 =>
    cases hHp' : H' p with
    | none => rw [hHp'] at hp'; cases hp'
    | some o1 =>
      rw [hHp] at hp; rw [hHp'] at hp'
      simp only [Option.map_some, Option.some.injEq] at hp hp'; subst hp; subst hp'
      rw [lkMaskNonTwoZoneObj_hdr] at hrc ⊢
      exact hext.2 p o0 o1 n hHp hHp' hrc

theorem sfTcMemSafeInvAtMem_to_reachClean {cfg Ψ H R A F d k m}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hEP : ∀ m0, cfg.envMemPin m0 := by intro _; exact trivial)
    (hHP : ∀ H0, cfg.heapEnvPin H0 := by intro _; exact trivial) :
    SfTcMemSafeInvAtMemReachClean cfg Ψ (lkHeapMaskTwoZone H) R A F d k m :=
  ⟨H, sfTcMemSafeInvAtMem_to_reach hm hEP hHP, rfl⟩

/-! ## 2. Strict-Subheap Projections & Basic Combinators -/

/-- Exact `LkLiveHeapInv cfg.rt H m` projection on strict subheap `H`. -/
theorem msReach_to_liveHeapInv {cfg rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) :
    LkLiveHeapInv cfg.rt H m := by
  rcases hm with ⟨_, _, _, H_real, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSub, _, _, _, _,
    _, _, _, _, _, hcsSz, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
  exact lkLiveHeapInv_of_sub (lkTwoZoneExt_to_liveHeapInv hmem hcsSz) hSub.1

/-- Exact `LkHeapWf H` projection on strict subheap `H`. -/
theorem msReach_to_heapWf {cfg rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) : LkHeapWf H := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSub, _, _, _, _,
    hwf, _⟩
  exact lkHeapStrictSub_wf hSub hwf

/-- Exact `LkHeapMpzBoundWf H` projection on strict subheap `H`. -/
theorem msReach_to_mpzBound {cfg rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) : LkHeapMpzBoundWf H := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSub, _⟩
  exact hSub.2.1

/-- Unconditional `LkHeapNoDanglingH` on the masked exposed heap of
`SfTcMemSafeInvAtMemReachCleanEx`. -/
theorem msReachClean_to_noDangling {cfg rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m) :
    LkHeapNoDanglingH H := by
  rcases hm with ⟨H_sub, ⟨_, _, _, H_real, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSub,
    _, _, _, _, hwf, hnd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, rfl⟩
  exact lkHeapMaskTwoZone_noDangling hSub hwf hnd (lkTwoZoneExt_payWf_r hmem)

/-- Frame monotonicity for `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_mono {cfg rawBase extInv H R A F F' d k m}
    (himp : ∀ m0, F m0 → F' m0)
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) :
    SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F' d k m := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  exact ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    himp mF hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩

/-- Extensional root-bag rewrite for `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_R_eq {cfg rawBase extInv H R R' A F d k m} (hEq : ∀ p, R p = R' p)
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) :
    SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R' A F d k m := by
  have hfn : R = R' := funext hEq; subst hfn; exact hm

/-- Adding a null or tagged-scalar root leaves `SfTcMemSafeInvAtMemReachEx` unchanged. -/
theorem msReach_rcAdd1_scalar {cfg rawBase extInv H R A F d k p m}
    (hp : p = 0#64 ∨ isTaggedScalar p = true)
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) :
    SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H (rcAdd1 R p) A F d k m := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  have hrc' : LkRcInv H_real (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R p) q) := by
    have hEq := ms_rcAdd1_eq_r R_loc cfg.R_env R p
    rw [hEq]
    exact (lkAlgLe_add_scalar hp ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩).2.2.2.2.2.2.1
  have hLive' : ∀ q, rcSupp (fun x => R_loc x + rcFull cfg.R_env (rcAdd1 R p) x) q →
      LkLiveObjAtH H_real q := by
    intro q hq
    by_cases hqp : q = p
    · subst hqp; rcases hp with rfl | hs; exact Or.inl rfl; exact Or.inr (Or.inl hs)
    · apply hLive q
      unfold rcSupp rcFull rcAdd1 at hq; simp only [hqp, ↓reduceIte] at hq
      unfold rcSupp rcFull; omega
  have hSub' : LkHeapStrictSub H H_real
      (rcSupp (fun x => R_loc x + rcFull cfg.R_env (rcAdd1 R p) x)) := by
    refine ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun q o hr hqR => ?_⟩
    have hrOld : ∀ x ox, HeapReach H_real
        (rcSupp (fun y => R_loc y + rcFull cfg.R_env (rcAdd1 R p) y)) x →
        H_real x = some ox →
        HeapReach H_real (rcSupp (fun y => R_loc y + rcFull cfg.R_env R y)) x := by
      intro x ox hrx hox
      induction hrx generalizing ox with
      | root hq =>
        rename_i r0
        by_cases hqp : r0 = p
        · subst hqp; exfalso; have ⟨h0, hns⟩ := hwf _ _ hox
          rcases hp with h | h; exact h0 h; rw [hns] at h; cases h
        · apply TwoZoneReach.root
          unfold rcSupp rcFull rcAdd1 at hq; simp only [hqp, ↓reduceIte] at hq
          unfold rcSupp rcFull; omega
      | @step a b _ hedge ih =>
        have haLive : ∃ oa, H_real a = some oa := by
          rcases hedge with ⟨_, _, _, ⟨_, _, ⟨oa, hoa, _⟩ | ⟨_, hpe, _⟩⟩, _⟩ |
            ⟨_, ⟨_, _, ⟨oa, _, hoa, _⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
          · exact ⟨oa, hoa⟩
          · cases hpe
          · exact ⟨oa, hoa⟩
          · cases hpe
        exact TwoZoneReach.step (ih haLive.choose haLive.choose_spec) hedge
    exact hSub.2.2.2 q o (hrOld q o hr hqR) hqR
  exact ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub', hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc', hLive', hcsWf, hfl, herr0, hd1, hd2, hd3,
    hlen, hch, hlp, hng, hngIdx, hmem⟩

/-- Monotone fuel weakening (`k ≤ k'`) for `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_fuel_le {cfg rawBase extInv H R A F d k k' m} (hle : k ≤ k')
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) :
    SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k' m := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  exact ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, Nat.le_trans hfl hle, herr0,
    hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmem⟩

/-! ## 3. Preservation of `LkHeapMpzBoundWfOnReach` -/

/-- Union of reachable MPZ bounds: if `H` satisfies `LkHeapMpzBoundWfOnReach` on `roots` AND on
`Eq r`, then it satisfies `LkHeapMpzBoundWfOnReach` on `rcSupp (rcAdd1 R r)`! -/
theorem lkHeapMpzBoundWfOnReach_add_root {H : LkHeapMap} {R : BitVec 64 → Nat} {r : BitVec 64}
    (hB : LkHeapMpzBoundWfOnReach H (rcSupp R))
    (hBr : LkHeapMpzBoundWfOnReach H (Eq r)) :
    LkHeapMpzBoundWfOnReach H (rcSupp (rcAdd1 R r)) := by
  refine ⟨hB.1, fun p o a s d ls c hr hp hpay => ?_⟩
  have hSplit : ∀ q, HeapReach H (rcSupp (rcAdd1 R r)) q →
      HeapReach H (rcSupp R) q ∨ HeapReach H (Eq r) q := by
    intro q hq
    induction hq with
    | root hr0 =>
      rename_i r0
      by_cases hqr : r0 = r
      · exact Or.inr (TwoZoneReach.root hqr.symm)
      · left; apply TwoZoneReach.root
        unfold rcSupp rcAdd1 at hr0; simp only [hqr, ↓reduceIte] at hr0
        unfold rcSupp; omega
    | step _ hedge ih =>
      exact ih.elim (fun h => Or.inl (TwoZoneReach.step h hedge))
        (fun h => Or.inr (TwoZoneReach.step h hedge))
  exact (hSplit p hr).elim (fun h => hB.2 p o a s d ls c h hp hpay)
    (fun h => hBr.2 p o a s d ls c h hp hpay)

/-- Payload-subheap preservation of `LkHeapMpzBoundWfOnReach` (e.g. `lk_dec` or `lk_inc`). -/
theorem lkHeapMpzBoundWfOnReach_of_subPay {H H' : LkHeapMap} {roots roots' : BitVec 64 → Prop}
    (hwf0 : LkHeapWf H) (hpayWf0 : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap)
    (hB : LkHeapMpzBoundWfOnReach H roots) (hLe' : LkHeapMpzBoundLe H')
    (hsub : ∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay)
    (hroots : ∀ q, roots' q → roots q) :
    LkHeapMpzBoundWfOnReach H' roots' := by
  refine ⟨hLe', fun p o' a s d ls c hr' hp' hpay' => ?_⟩
  have hEdgeBack : ∀ x y, TwoZoneEdge H' LkPersistMap.empty x y →
      TwoZoneEdge H LkPersistMap.empty x y := by
    intro x y hedge
    rcases hedge with ⟨_, objs, sc, ⟨_, _, ⟨ox', hox', _, _, hpx⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
      ⟨elems, ⟨_, _, ⟨ox', _, hox', _, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
    · obtain ⟨ox0, hox0, hpeq⟩ := hsub x ox' hox'
      have hpay0 : ox0.pay = .ctor objs sc := hpeq.symm.trans hpx
      have hwf0x := hpayWf0 x ox0 hox0; rw [hpay0] at hwf0x
      exact Or.inl ⟨ox0.hdr.tag.toNat, objs, sc,
        ⟨(hwf0 x ox0 hox0).1, (hwf0 x ox0 hox0).2, Or.inl ⟨ox0, hox0, rfl, hwf0x.2.1, hpay0⟩⟩,
        hmem⟩
    · cases hpe
    · obtain ⟨ox0, hox0, hpeq⟩ := hsub x ox' hox'
      have hpay0 : ∃ ac, ox0.pay = .array ac elems := ⟨_, hpeq.symm.trans hpx⟩
      rcases hpay0 with ⟨ac, hpay0⟩
      have hwf0x := hpayWf0 x ox0 hox0; rw [hpay0] at hwf0x
      exact Or.inr ⟨elems,
        ⟨(hwf0 x ox0 hox0).1, (hwf0 x ox0 hox0).2, Or.inl ⟨ox0, ac, hox0, hwf0x.1, hpay0⟩⟩, hmem⟩
    · cases hpe
  have hBackReach : ∀ q, HeapReach H' roots' q → HeapReach H roots q := by
    intro q hq
    induction hq with
    | root hr0 => exact TwoZoneReach.root (hroots _ hr0)
    | step _ hedge ih => exact TwoZoneReach.step ih (hEdgeBack _ _ hedge)
  obtain ⟨o0, ho0, hpeq⟩ := hsub p o' hp'
  exact hB.2 p o0 a s d ls c (hBackReach p hr') ho0 (hpeq.symm.trans hpay')

/-- `H.incAtN x 1` preserves `LkHeapMpzBoundWfOnReach` whenever `x` lies in `H_sub`! -/
theorem lkHeapMpzBoundWfOnReach_of_incAtN {H_sub H : LkHeapMap} {roots : BitVec 64 → Prop}
    {x : BitVec 64} (hSub : LkHeapStrictSub H_sub H roots) (hwf : LkHeapWf H)
    (hpayWf : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap)
    (hLe : LkHeapMpzBoundLe H) (hx : LkLiveObjAtH H_sub x) :
    LkHeapMpzBoundWfOnReach (H.incAtN x 1) (fun q => roots q ∨ q = x) := by
  have hBack : ∀ p o', H.incAtN x 1 p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay := by
    intro p o' hp'
    unfold LkHeapMap.incAtN at hp'
    cases hHx : H x with
    | none => rw [hHx] at hp'; exact ⟨o', hp', rfl⟩
    | some ox =>
      rw [hHx] at hp'; by_cases hpx : p = x
      · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte] at hp'
        injection hp' with hEq; subst hEq; exact ⟨ox, hHx, rfl⟩
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp'; exact ⟨o', hp', rfl⟩
  have hLe' : LkHeapMpzBoundLe (H.incAtN x 1) := fun p o' a s d ls c hp' hpay =>
    let ⟨o0, ho0, hpe⟩ := hBack p o' hp'; hLe p o0 a s d ls c ho0 (hpe ▸ hpay)
  have hSubReachX : ∀ p o, HeapReach H (Eq x) p → H p = some o → H_sub p = some o := by
    intro p o hr hp
    induction hr generalizing o with
    | root hEqX =>
      subst hEqX
      rcases hx with rfl | hsc | ⟨ox, hox⟩
      · exact absurd rfl (hwf _ _ hp).1
      · rw [(hwf _ _ hp).2] at hsc; cases hsc
      · have h1 := hSub.1 _ ox hox; rw [hp] at h1; injection h1 with hEq; subst hEq; exact hox
    | @step a b _ hedge ih =>
      have haObj : ∃ oa, H a = some oa := by
        rcases hedge with ⟨_, _, _, ⟨_, _, ⟨oa, hoa, _⟩ | ⟨_, hpe, _⟩⟩, _⟩ |
          ⟨_, ⟨_, _, ⟨oa, _, hoa, _⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
        · exact ⟨oa, hoa⟩
        · cases hpe
        · exact ⟨oa, hoa⟩
        · cases hpe
      exact hSub.2.2.1 a haObj.choose (ih haObj.choose haObj.choose_spec) b hedge o hp
  have hB0 : LkHeapMpzBoundWfOnReach H (fun q => roots q ∨ q = x) := by
    refine ⟨hLe, fun p o a s d ls c hr hp hpay => ?_⟩
    have hSplit : ∀ q, HeapReach H (fun y => roots y ∨ y = x) q →
        HeapReach H roots q ∨ HeapReach H (Eq x) q := by
      intro q hq
      induction hq with
      | root hqr => rcases hqr with hr0 | rfl
                    · exact Or.inl (TwoZoneReach.root hr0)
                    · exact Or.inr (TwoZoneReach.root rfl)
      | step _ hedge ih =>
        exact ih.elim (fun h => Or.inl (TwoZoneReach.step h hedge))
          (fun h => Or.inr (TwoZoneReach.step h hedge))
    have hSp : H_sub p = some o :=
      (hSplit p hr).elim (fun h => hSub.2.2.2 p o h hp) (fun h => hSubReachX p o h hp)
    exact hSub.2.1 p o a s d ls c hSp hpay
  exact lkHeapMpzBoundWfOnReach_of_subPay hwf hpayWf hB0 hLe' hBack (fun _ h => h)

/-! ## 4. Inclusive-MPZ Unpack/Repack Combinators -/

/-- Unpack `SfTcMemSafeInvAtMemReach` into `LkAlgHeapInvLe` on `H_real` with same-`R` repack. -/
theorem msReach_algLe_sameR {cfg rawBase extInv H R A F d k m} {P : Prop}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (kRun : ∀ (H_real : LkHeapMap) (ext : AllocMap) (R_loc : BitVec 64 → Nat)
        (F_rest : Mem 64 → Prop),
      LkHeapStrictSub H H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) →
      LkExtFramed ext F_rest →
      LkAlgHeapInvLe cfg.M H_real (fun q => R_loc q + rcFull cfg.R_env R q) →
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty ext ⋆ F_rest) m →
      (∀ H_real' m',
        LkHeapLeOn (HeapReach H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)))
          H_real H_real' →
        LkAlgHeapInvLe cfg.M H_real' (fun q => R_loc q + rcFull cfg.R_env R q) →
        LkHeapMpzBoundWfOnReach H_real' (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) →
        (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty ext ⋆ F_rest) m' →
        ∃ H', MsStep cfg.R_env R H H' ∧
          LkHeapStrictSub H' H_real' (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) ∧
          SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' R A F d k m') →
      P) : P := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot := fun q => R_loc q + rcFull cfg.R_env R q
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
  have hLe0 : LkAlgHeapInvLe cfg.M H_real R_tot :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  refine kRun H_real (allocMapUnion A_base A) R_loc
    (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)
    hSub hExtFr hLe0 hmem fun H_real' m' hle hLe' hB' hm' => ?_
  let H' := lkHeapReachPart H_real' (rcSupp R_tot)
  have hSub' : LkHeapStrictSub H' H_real' (rcSupp R_tot) := lkHeapReachPart_strictSub hB'
  have hst' : MsStep cfg.R_env R H H' :=
    lkHeapStrictSub_msStep hSub hle fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_tot]; omega
  exact ⟨H', hst', hSub',
    msReachEx_repack_le extMono hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA
      hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hle hLe' hSub' hm'⟩

/-- Same-`R` unpack/repack for `LkHeapExt`-preserving operations (`LkHeapExt H H'`). -/
theorem msReach_algLe_sameR_ext {cfg rawBase extInv H R A F d k m} {P : Prop}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (kRun : ∀ (H_real : LkHeapMap) (ext : AllocMap) (R_loc : BitVec 64 → Nat)
        (F_rest : Mem 64 → Prop),
      LkHeapStrictSub H H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) →
      LkExtFramed ext F_rest →
      LkAlgHeapInvLe cfg.M H_real (fun q => R_loc q + rcFull cfg.R_env R q) →
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty ext ⋆ F_rest) m →
      (∀ H_real' m',
        LkHeapExt H_real H_real' →
        LkAlgHeapInvLe cfg.M H_real' (fun q => R_loc q + rcFull cfg.R_env R q) →
        LkHeapMpzBoundWfOnReach H_real' (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) →
        (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty ext ⋆ F_rest) m' →
        ∃ H', LkHeapExt H H' ∧
          LkHeapStrictSub H' H_real' (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) ∧
          SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' R A F d k m') →
      P) : P := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot := fun q => R_loc q + rcFull cfg.R_env R q
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
  have hLe0 : LkAlgHeapInvLe cfg.M H_real R_tot :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  refine kRun H_real (allocMapUnion A_base A) R_loc
    (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)
    hSub hExtFr hLe0 hmem fun H_real' m' hext hLe' hB' hm' => ?_
  let H' := lkHeapUnionReach H H_real' (rcSupp R_tot)
  have hSub' : LkHeapStrictSub H' H_real' (rcSupp R_tot) :=
    lkHeapUnionReach_strictSub hSub hnd hLe'.1 hext.1 hB'
  have hextH : LkHeapExt H H' := lkHeapUnionReach_ext hSub hext
  exact ⟨H', hextH, hSub',
    msReachEx_repack_le extMono hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA
      hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hext.1.to_on hLe' hSub' hm'⟩

/-- Unpack/repack for allocating/returning a new root `r`
(`R ↦ if r = 0 then R else rcAdd1 R r`). -/
theorem msReach_algLe_add1 {cfg rawBase extInv H R A F d k m} {P : Prop}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (kRun : ∀ (H_real : LkHeapMap) (ext : AllocMap) (R_loc : BitVec 64 → Nat)
        (F_rest : Mem 64 → Prop),
      LkHeapStrictSub H H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) →
      LkExtFramed ext F_rest →
      LkAlgHeapInvLe cfg.M H_real (fun q => R_loc q + rcFull cfg.R_env R q) →
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty ext ⋆ F_rest) m →
      (∀ (r : BitVec 64) H_real' m',
        let R_tot := fun q => R_loc q + rcFull cfg.R_env R q
        let R_tot' := if r = 0#64 then R_tot else rcAdd1 R_tot r
        LkHeapLeOn (HeapReach H_real (rcSupp R_tot)) H_real H_real' →
        LkAlgHeapInvLe cfg.M H_real' R_tot' →
        LkHeapMpzBoundWfOnReach H_real' (rcSupp R_tot') →
        (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty ext ⋆ F_rest) m' →
        ∃ H', MsStep cfg.R_env R H H' ∧
          LkHeapStrictSub H' H_real' (rcSupp R_tot') ∧
          SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H'
            (if r = 0#64 then R else rcAdd1 R r) A F d k m') →
      P) : P := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot := fun q => R_loc q + rcFull cfg.R_env R q
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
  have hLe0 : LkAlgHeapInvLe cfg.M H_real R_tot :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  refine kRun H_real (allocMapUnion A_base A) R_loc
    (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)
    hSub hExtFr hLe0 hmem fun r H_real' m' hle hLe' hB' hm' => ?_
  let R_tot' := if r = 0#64 then R_tot else rcAdd1 R_tot r
  let H' := lkHeapReachPart H_real' (rcSupp R_tot')
  have hSub' : LkHeapStrictSub H' H_real' (rcSupp R_tot') := lkHeapReachPart_strictSub hB'
  have hEq := ms_rcAdd1_ite_eq_r R_loc cfg.R_env R r
  have hst' : MsStep cfg.R_env R H H' :=
    lkHeapStrictSub_msStep hSub hle fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot']
      split
      · dsimp only [R_tot]; omega
      · unfold rcAdd1; dsimp only [R_tot]; split <;> omega
  exact ⟨H', hst', hSub',
    msReachEx_repack_le extMono hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA
      hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx
      hle (hEq.symm ▸ hLe') (hEq.symm ▸ hSub') hm'⟩

/-- Unpack/repack for consuming roots (`R_in ↦ if r = 0 then R_out else rcAdd1 R_out r`). -/
theorem msReach_algLe_consume {cfg rawBase extInv H R_in R_out A F d k m} {P : Prop}
    (hRle : ∀ p, R_out p ≤ R_in p)
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R_in A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (kRun : ∀ (H_real : LkHeapMap) (ext : AllocMap) (R_loc : BitVec 64 → Nat)
        (F_rest : Mem 64 → Prop),
      LkHeapStrictSub H H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R_in q)) →
      LkExtFramed ext F_rest →
      LkAlgHeapInvLe cfg.M H_real (fun q => R_loc q + rcFull cfg.R_env R_in q) →
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty ext ⋆ F_rest) m →
      (∀ (r : BitVec 64) H_real' m',
        let R_tot_out := fun q => R_loc q + rcFull cfg.R_env R_out q
        let R_tot' := if r = 0#64 then R_tot_out else rcAdd1 R_tot_out r
        LkHeapLeOn (HeapReach H_real (rcSupp R_tot_out)) H_real H_real' →
        LkAlgHeapInvLe cfg.M H_real' R_tot' →
        LkHeapMpzBoundWfOnReach H_real' (rcSupp R_tot') →
        (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty ext ⋆ F_rest) m' →
        ∃ H', MsStep cfg.R_env R_out H H' ∧
          LkHeapStrictSub H' H_real' (rcSupp R_tot') ∧
          SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H'
            (if r = 0#64 then R_out else rcAdd1 R_out r) A F d k m') →
      P) : P := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot_in := fun q => R_loc q + rcFull cfg.R_env R_in q
  let R_tot_out := fun q => R_loc q + rcFull cfg.R_env R_out q
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
  have hLe0 : LkAlgHeapInvLe cfg.M H_real R_tot_in :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hSubOut : LkHeapStrictSub H H_real (rcSupp R_tot_out) := by
    refine ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun p o hr hp => hSub.2.2.2 p o ?_ hp⟩
    exact heapReach_mono_root (fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot_out, R_tot_in, R_loc] at hq ⊢
      unfold rcFull at hq ⊢; have := hRle q; omega) p hr
  have hLiveOut : ∀ q, rcSupp R_tot_out q → LkLiveObjAtH H_real q := fun q hq =>
    hLive q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot_out, R_tot_in, R_loc] at hq ⊢
      unfold rcFull at hq ⊢; have := hRle q; omega)
  refine kRun H_real (allocMapUnion A_base A) R_loc
    (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)
    hSub hExtFr hLe0 hmem fun r H_real' m' hle hLe' hB' hm' => ?_
  let R_tot' := if r = 0#64 then R_tot_out else rcAdd1 R_tot_out r
  let H' := lkHeapReachPart H_real' (rcSupp R_tot')
  have hSub' : LkHeapStrictSub H' H_real' (rcSupp R_tot') := lkHeapReachPart_strictSub hB'
  have hEq := ms_rcAdd1_ite_eq_r R_loc cfg.R_env R_out r
  have hst' : MsStep cfg.R_env R_out H H' :=
    lkHeapStrictSub_msStep hSubOut hle fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot']
      split
      · dsimp only [R_tot_out]; omega
      · unfold rcAdd1; dsimp only [R_tot_out]; split <;> omega
  exact ⟨H', hst', hSub',
    msReachEx_repack_le extMono hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA
      hnd hLiveOut hcsWf hfl herr0 hlen hch hlp hng hngIdx
      hle (hEq.symm ▸ hLe') (hEq.symm ▸ hSub') hm'⟩

/-! ## 5. Core Runtime & Diagnostic Specs (`inc`, `dec`, `setErr`, `syncEnv`, `splitMultiHeap`) -/

/-- `lk_inc` discharged on `SfTcMemSafeInvAtMemReachEx` (preserving `LkHeapExt H H'`). -/
theorem msReach_lk_inc_spec {cfg rawBase extInv H R A F d k x m} {Q : Post []} {X : XPost}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hx : LkLiveObjAtH H x)
    (hQ : ∀ H' m', LkHeapExt H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (rcAdd1 R x) A F d k m' → Q () m') :
    lkIncSpec (x, ()) m Q X := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot := fun q => R_loc q + rcFull cfg.R_env R q
  have hLe0 : LkAlgHeapInvLe cfg.M H_real R_tot :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hpayWf0 := lkTwoZoneExt_payWf_r hmem
  have hxR : LkLiveObjAtH H_real x :=
    hx.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
      Or.inr (Or.inr ⟨o, hSub.1 x o ho⟩)
  refine lkAlgLe_inc hLe0 hxR hmem fun m' hle hLe' hm' => ?_
  have hext : LkHeapExt H_real (H_real.incAtN x 1) := lkHeapExt_of_incAtN H_real x
  have hB' : LkHeapMpzBoundWfOnReach (H_real.incAtN x 1) (rcSupp (rcAdd1 R_tot x)) := by
    have hB0 := lkHeapMpzBoundWfOnReach_of_incAtN hSub hwf hpayWf0 hmpzLe hx
    refine ⟨hB0.1, fun p o a s d ls c hr hp hpay => hB0.2 p o a s d ls c ?_ hp hpay⟩
    refine heapReach_mono_root (fun q hq => ?_) p hr
    by_cases hqx : q = x
    · exact Or.inr hqx
    · left; unfold rcSupp rcAdd1 at hq; simp only [hqx, ↓reduceIte] at hq
      unfold rcSupp; omega
  have hEq := ms_rcAdd1_eq_r R_loc cfg.R_env R x
  let H' := lkHeapUnionReach H (H_real.incAtN x 1) (rcSupp (rcAdd1 R_tot x))
  have hSub' := lkHeapUnionReach_strictSub hSub hnd hLe'.1 hext.1 hB'
  have hextH : LkHeapExt H H' := lkHeapUnionReach_ext hSub hext
  exact hQ H' m' hextH
    (msReachEx_repack_le extMono hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA
      hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx
      hle.to_on (hEq.symm ▸ hLe') (hEq.symm ▸ hSub') hm')

/-- `lk_dec` discharged on `SfTcMemSafeInvAtMemReachEx` (unconditional OOM-safe!). -/
theorem msReach_lk_dec_spec {cfg rawBase extInv H R A F d k x m} {Q : Post [i32]} {X : XPost}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H (rcAdd1 R x) A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' R A F d k m' → Q (r, ()) m') :
    lkDecExtCoreSpec (cfg.rt, x, ()) m Q X := by
  refine msReach_algLe_consume (R_out := R) (rc_le_add1 R x) hm
    (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_real ext R_loc F_rest hSub hFr hLe0 hmTZ hRep => ?_
  have hEq := ms_rcAdd1_eq_r R_loc cfg.R_env R x
  have hpayWf0 := lkTwoZoneExt_payWf_r hmTZ
  have hB0 : LkHeapMpzBoundWfOnReach H_real
      (rcSupp (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R x) q)) :=
    lkHeapStrictSub_to_mpzOnReach hSub hLe0.2.2.2.2.1
  refine lkAlgLe_dec hFr (hEq ▸ hLe0) hmTZ fun r H_real' m' hle hsub hLe' hm' => ?_
  have hB' : LkHeapMpzBoundWfOnReach H_real'
      (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) :=
    lkHeapMpzBoundWfOnReach_of_subPay hLe0.1 hpayWf0 hB0 hLe'.2.2.2.2.1 hsub fun q hq => by
      unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; dsimp only at hq ⊢; split <;> omega
  obtain ⟨H', hst', _, hm'Rep⟩ := hRep 0#64 H_real' m' hle (by rw [ite_eq_left rfl]; exact hLe')
    (by rw [ite_eq_left rfl]; exact hB') hm'
  exact hQ r H' m' hst' (by rw [ite_eq_left rfl] at hm'Rep; exact hm'Rep)

/-- `lk_tc_set_err` discharged on `SfTcMemSafeInvAtMemReachEx` (preserving `LkHeapExt H H'`). -/
theorem msReach_setErr_spec {cfg rawBase extInv H R A F d k c e1 e2 nm m} {Q : Post []} {X : XPost}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hc : c ≠ 0#32)
    (he1 : LkLiveObjAtH H e1) (he2 : LkLiveObjAtH H e2) (hnm : LkLiveObjAtH H nm)
    (hQ : ∀ H' m', LkHeapExt H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' R A F d k m' → Q () m') :
    lkTcSetErrSpec (cfg.tc, c, e1, e2, nm, ()) m Q X := by
  have hmF0 := hm
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hTcUnf : (lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
       cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
       cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
       cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
       cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
       cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m := by
    unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _, hTcUnf, ?_⟩
  by_cases herr : dyn.err ≠ 0#32
  · rw [ite_eq_left herr]; exact hQ H m (UnivTcInferCoreWpRc.LkHeapExt.refl H) hmF0
  · rw [ite_eq_right herr]; intro m1 hm1
    have herrEq : dyn.err = 0#32 := Decidable.of_not_not herr
    obtain ⟨hd10, hd20, hd30⟩ := herr0 herrEq
    have h76 : cfg.tc + 72#64 + 4#64 = cfg.tc + 76#64 := by rw [BitVec.add_assoc]; rfl
    have h80 : cfg.tc + 72#64 + 8#64 = cfg.tc + 80#64 := by rw [BitVec.add_assoc]; rfl
    have h88 : cfg.tc + 72#64 + 16#64 = cfg.tc + 88#64 := by rw [BitVec.add_assoc]; rfl
    have h96 : cfg.tc + 72#64 + 24#64 = cfg.tc + 96#64 := by rw [BitVec.add_assoc]; rfl
    have hliveUp : ∀ {Ha Hb : LkHeapMap} {x : BitVec 64},
        LkHeapExt Ha Hb → LkLiveObjAtH Ha x → LkLiveObjAtH Hb x := fun {_ _ x} hle hx =>
      hx.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨ox, hox⟩ =>
        let ⟨ox', hox', _⟩ := hle.1 x ox trivial hox; Or.inr (Or.inr ⟨ox', hox'⟩)
    let mkSt (d1A d2A dnA : BitVec 64) (HsubA Ha : LkHeapMap) (ma : Mem 64) : Prop :=
      let dynA : SfTcDyn := { dyn with err := c, d1 := d1A, d2 := d2A, dn := dnA }
      let RtotA := fun p => (msLocRc dynA cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p
      LkHeapExt H HsubA ∧ LkHeapExt H_real Ha ∧ LkHeapStrictSub HsubA Ha (rcSupp RtotA) ∧
      LkAlgHeapInvLe cfg.M Ha RtotA ∧
      (LkTwoZoneExtInv cfg.rt Ha LkPersistMap.empty (allocMapUnion A_base A) ⋆
       (msTcFixedMem cfg dynA ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) ma
    have hStepInc : ∀ {d1A d2A dnA HsubA Ha ma x} (hx : LkLiveObjAtH H x),
        mkSt d1A d2A dnA HsubA Ha ma →
        ∀ (Q1 : Post []),
          (∀ m' Hsub' Ha',
            LkHeapExt H Hsub' → LkHeapExt H_real Ha' →
            LkHeapExt Ha Ha' →
            LkHeapStrictSub Hsub' Ha'
              (rcSupp (rcAdd1 (fun p =>
                (msLocRc { dyn with err := c, d1 := d1A, d2 := d2A, dn := dnA }
                  cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) x)) →
            LkAlgHeapInvLe cfg.M Ha'
              (rcAdd1 (fun p => (msLocRc { dyn with err := c, d1 := d1A, d2 := d2A, dn := dnA }
                cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) x) →
            (LkTwoZoneExtInv cfg.rt Ha' LkPersistMap.empty (allocMapUnion A_base A) ⋆
             (msTcFixedMem cfg { dyn with err := c, d1 := d1A, d2 := d2A, dn := dnA } ngPfx ngIdx ⋆
              cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m' →
            Q1 () m') →
          lkIncSpec (x, ()) ma Q1 (fun _ _ _ _ => False) := by
      intro d1A d2A dnA HsubA Ha ma x hx ⟨hExtS, hExtR, hSubA, hLeA, hmA⟩ Q1 hK
      have hxSub : LkLiveObjAtH HsubA x := hliveUp hExtS hx
      have hxA : LkLiveObjAtH Ha x :=
        hxSub.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
          Or.inr (Or.inr ⟨o, hSubA.1 x o ho⟩)
      have hpayA := lkTwoZoneExt_payWf_r hmA
      refine lkAlgLe_inc hLeA hxA hmA fun m' _ hLe' hm' => ?_
      have hextInc : LkHeapExt Ha (Ha.incAtN x 1) := lkHeapExt_of_incAtN Ha x
      have hB' : LkHeapMpzBoundWfOnReach (Ha.incAtN x 1)
          (rcSupp (rcAdd1 (fun p =>
            (msLocRc { dyn with err := c, d1 := d1A, d2 := d2A, dn := dnA }
              cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) x)) := by
        have hB0 := lkHeapMpzBoundWfOnReach_of_incAtN hSubA hLeA.1 hpayA hLeA.2.2.2.2.1 hxSub
        refine ⟨hB0.1, fun p o a s d ls cp hr hp hpay => hB0.2 p o a s d ls cp ?_ hp hpay⟩
        refine heapReach_mono_root (fun q hq => ?_) p hr
        by_cases hqx : q = x
        · exact Or.inr hqx
        · left; unfold rcSupp rcAdd1 at hq; simp only [hqx, ↓reduceIte] at hq
          unfold rcSupp; omega
      let Hsub' := lkHeapUnionReach HsubA (Ha.incAtN x 1)
        (rcSupp (rcAdd1 (fun p => (msLocRc { dyn with err := c, d1 := d1A, d2 := d2A, dn := dnA }
          cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) x))
      have hSub' := lkHeapUnionReach_strictSub hSubA hLeA.2.1 hLe'.1 hextInc.1 hB'
      exact hK m' Hsub' (Ha.incAtN x 1) (hExtS.trans (lkHeapUnionReach_ext hSubA hextInc))
        (hExtR.trans hextInc) hextInc hSub' hLe' hm'
    have hFinish : ∀ {d1A d2A dnA HsubA Ha ma}, mkSt d1A d2A dnA HsubA Ha ma → Q () ma := by
      intro d1A d2A dnA HsubA Ha ma ⟨hExtS, hExtR, hSubA, hLeA, hmA⟩
      let dynA : SfTcDyn := { dyn with err := c, d1 := d1A, d2 := d2A, dn := dnA }
      have hEnvLe : LkHeapLeOn (HeapReach H_real (rcSupp cfg.R_env)) H_real Ha := hExtR.1.to_on
      have hleCS : LkHeapLeOn
          (HeapReach H_real (rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p))) H_real Ha :=
        hExtR.1.to_on
      have hLiveCS : ∀ q, rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p) q →
          LkLiveObjAtH H_real q := fun q hq =>
        hLive q (by unfold rcSupp at hq ⊢; unfold rcFull msLocRc; dsimp only at hq ⊢; omega)
      have hLiveEnv : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH H_real q := fun q hq =>
        hLive q (by unfold rcSupp at hq ⊢; unfold rcFull; dsimp only at hq ⊢; omega)
      have hcsA : SfMemSafeCachesWf Ha R_pin cs := sfMemSafeCachesWf_mono_on hnd hLiveCS hleCS hcsWf
      have hchA : LiveLctxChainMemSafe Ha lctxNodes dyn.head :=
        liveLctxChainMemSafe_mono_on hExtR.1.to_on (fun _ _ _ _ => trivial) trivial hch
      have hlpA : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn Ha dyn.lpP lps ∧
          (dyn.lpP = 1#64 ∨ HeapReach Ha (rcSupp cfg.R_env) dyn.lpP)) := by
        have hfpE : LiveFootprint H_real (HeapReach H_real (rcSupp cfg.R_env)) :=
          liveFootprint_reach hnd hLiveEnv
        rcases hlp with h0 | ⟨lps, hlps, h1 | hR⟩
        · exact Or.inl h0
        · exact Or.inr ⟨lps, liveLpsIn_mono hExtR.1 hlps, Or.inl h1⟩
        · exact Or.inr ⟨lps, liveLpsIn_mono hExtR.1 hlps, Or.inr (heapReach_of_heapLeOn
            ⟨hfpE.2, hfpE.1⟩ hEnvLe (fun _ h => TwoZoneReach.root h) _ hR)⟩
      have hdLive : ∀ x, (∀ q, rcUnitOpt x q ≤ diagRc dynA q) → LkLiveObjAtH Ha x :=
        fun x hleX => by
        by_cases hx0 : x = 0#64
        · exact Or.inl hx0
        · exact hLeA.2.2.2.2.2.2.2 x (by
            have hx1 := hleX x
            simp only [dynA, rcSupp, msLocRc, rcUnitOpt, rcUnit, ite_eq_right hx0,
              ↓reduceIte] at hx1 ⊢; omega)
      exact hQ HsubA ma hExtS ⟨mF, mExt, mEnv, Ha, dynA, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx,
        pfxNm, lctxNodes, hmF, hAF, hFr, extMono hExtR.1.to_on hmExt,
        sfEnvCovPinned_mono_on hnd hLiveEnv hEnvLe hmEnv, hRaw,
        hSubA, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
        hLeA.1, hLeA.2.1, hLeA.2.2.1, hLeA.2.2.2.1, hLeA.2.2.2.2.1,
        hLeA.2.2.2.2.2.1, hLeA.2.2.2.2.2.2.1, hLeA.2.2.2.2.2.2.2, hcsA, hfl,
        fun hc0 => absurd hc0 hc,
        hdLive dynA.d1 (fun q => by unfold diagRc; omega),
        hdLive dynA.d2 (fun q => by unfold diagRc; omega),
        hdLive dynA.dn (fun q => by unfold diagRc; omega),
        hlen, hchA, hlpA, liveNameIn_mono hExtR.1 hng, hngIdx, hmA⟩
    have doNm : ∀ {d1A d2A HsubA Ha ma}, mkSt d1A d2A 0#64 HsubA Ha ma →
        (if nm ≠ 0#64 then
          lkIncSpec (nm, ()) ma
            (fun () m6 => ∃ oldN R6, (cell64 (cfg.tc + 96#64) oldN ⋆ R6) m6 ∧
              ∀ m7, (cell64 (cfg.tc + 96#64) nm ⋆ R6) m7 → Q () m7)
            (fun _ _ _ _ => False)
         else Q () ma) := by
      intro d1A d2A HsubA Ha ma hstA
      by_cases hnm0 : nm ≠ 0#64
      · rw [ite_eq_left hnm0]
        refine hStepInc hnm hstA _ fun m6 Hsub6 H6 hExtS6 hExtR6 _ hSub6 hLe6 hm6 => ?_
        have hEq6 : rcAdd1 (fun p =>
              (msLocRc { dyn with err := c, d1 := d1A, d2 := d2A, dn := 0#64 } cs R_pin ngPfx p +
                R_ext p) + rcFull cfg.R_env R p) nm =
            fun p => (msLocRc { dyn with err := c, d1 := d1A, d2 := d2A, dn := nm }
              cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
          funext p; by_cases hp : p = nm <;>
            simp only [msLocRc, diagRc, rcUnitOpt, rcAdd1, rcUnit, ite_eq_right hnm0, hp,
              ↓reduceIte] <;> omega
        have hm6' : (cell64 (cfg.tc + 96#64) 0#64 ⋆
            (LkTwoZoneExtInv cfg.rt H6 LkPersistMap.empty (allocMapUnion A_base A) ⋆
             cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
             cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
             cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
             cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
             cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
             cell (t := i32) (cfg.tc + 72#64) c ⋆ cell (t := i32) (cfg.tc + 76#64) dyn.pad ⋆
             cell64 (cfg.tc + 80#64) d1A ⋆ cell64 (cfg.tc + 88#64) d2A ⋆
             cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
             cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
             cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
             cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
             Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m6 := by
          unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm6
          rw [h76, h80, h88, h96] at hm6; fperm hm6
        refine ⟨0#64, _, hm6', fun m7 hm7 => hFinish (d1A := d1A) (d2A := d2A) (dnA := nm)
          ⟨hExtS6, hExtR6, hEq6 ▸ hSub6, hEq6 ▸ hLe6, ?_⟩⟩
        unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem; rw [h76, h80, h88, h96]; fperm hm7
      · rw [ite_eq_right hnm0]; exact hFinish hstA
    have doE2 : ∀ {d1A HsubA Ha ma}, mkSt d1A 0#64 0#64 HsubA Ha ma →
        (if e2 ≠ 0#64 then
          lkIncSpec (e2, ()) ma
            (fun () m4 => ∃ old2 R4, (cell64 (cfg.tc + 88#64) old2 ⋆ R4) m4 ∧
              ∀ m5, (cell64 (cfg.tc + 88#64) e2 ⋆ R4) m5 →
                if nm ≠ 0#64 then
                  lkIncSpec (nm, ()) m5
                    (fun () m6 => ∃ oldN R6, (cell64 (cfg.tc + 96#64) oldN ⋆ R6) m6 ∧
                      ∀ m7, (cell64 (cfg.tc + 96#64) nm ⋆ R6) m7 → Q () m7)
                    (fun _ _ _ _ => False)
                else Q () m5)
            (fun _ _ _ _ => False)
         else if nm ≠ 0#64 then
          lkIncSpec (nm, ()) ma
            (fun () m4 => ∃ oldN R4, (cell64 (cfg.tc + 96#64) oldN ⋆ R4) m4 ∧
              ∀ m5, (cell64 (cfg.tc + 96#64) nm ⋆ R4) m5 → Q () m5)
            (fun _ _ _ _ => False)
         else Q () ma) := by
      intro d1A HsubA Ha ma hstA
      by_cases he20 : e2 ≠ 0#64
      · rw [ite_eq_left he20]
        refine hStepInc he2 hstA _ fun m4 Hsub4 H4 hExtS4 hExtR4 _ hSub4 hLe4 hm4 => ?_
        have hEq4 : rcAdd1 (fun p =>
              (msLocRc { dyn with err := c, d1 := d1A, d2 := 0#64, dn := 0#64 } cs R_pin ngPfx p +
                R_ext p) + rcFull cfg.R_env R p) e2 =
            fun p => (msLocRc { dyn with err := c, d1 := d1A, d2 := e2, dn := 0#64 }
              cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
          funext p; by_cases hp : p = e2 <;>
            simp only [msLocRc, diagRc, rcUnitOpt, rcAdd1, rcUnit, ite_eq_right he20, hp,
              ↓reduceIte] <;> omega
        have hm4' : (cell64 (cfg.tc + 88#64) 0#64 ⋆
            (LkTwoZoneExtInv cfg.rt H4 LkPersistMap.empty (allocMapUnion A_base A) ⋆
             cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
             cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
             cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
             cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
             cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
             cell (t := i32) (cfg.tc + 72#64) c ⋆ cell (t := i32) (cfg.tc + 76#64) dyn.pad ⋆
             cell64 (cfg.tc + 80#64) d1A ⋆ cell64 (cfg.tc + 96#64) 0#64 ⋆
             cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
             cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
             cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
             cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
             Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m4 := by
          unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm4
          rw [h76, h80, h88, h96] at hm4; fperm hm4
        refine ⟨0#64, _, hm4', fun m5 hm5 => doNm (d1A := d1A) (d2A := e2)
          ⟨hExtS4, hExtR4, hEq4 ▸ hSub4, hEq4 ▸ hLe4, ?_⟩⟩
        unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem; rw [h76, h80, h88, h96]; fperm hm5
      · rw [ite_eq_right he20]; exact doNm hstA
    have hst1 : mkSt 0#64 0#64 0#64 H H_real m1 := by
      have hLe0 : LkAlgHeapInvLe cfg.M H_real
          (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) :=
        ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
      have hEq1 : (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) =
          fun p => (msLocRc { dyn with err := c, d1 := 0#64, d2 := 0#64, dn := 0#64 }
            cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
        funext p; simp only [msLocRc, diagRc, hd10, hd20, hd30]
      refine ⟨UnivTcInferCoreWpRc.LkHeapExt.refl H, UnivTcInferCoreWpRc.LkHeapExt.refl H_real,
        hEq1 ▸ hSub, hEq1 ▸ hLe0, ?_⟩
      unfold msTcFixedMem lkTypeCheckerMem; rw [hd10, hd20, hd30] at hm1; fperm hm1
    by_cases he10 : e1 ≠ 0#64
    · rw [ite_eq_left he10]
      refine hStepInc he1 hst1 _ fun m2 Hsub2 H2 hExtS2 hExtR2 _ hSub2 hLe2 hm2 => ?_
      have hEq2 : rcAdd1 (fun p =>
            (msLocRc { dyn with err := c, d1 := 0#64, d2 := 0#64, dn := 0#64 } cs R_pin ngPfx p +
              R_ext p) + rcFull cfg.R_env R p) e1 =
          fun p => (msLocRc { dyn with err := c, d1 := e1, d2 := 0#64, dn := 0#64 }
            cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
        funext p; by_cases hp : p = e1 <;>
          simp only [msLocRc, diagRc, rcUnitOpt, rcAdd1, rcUnit, ite_eq_right he10, hp,
            ↓reduceIte] <;> omega
      have hm2' : (cell64 (cfg.tc + 80#64) 0#64 ⋆
          (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (allocMapUnion A_base A) ⋆
           cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
           cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
           cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
           cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
           cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
           cell (t := i32) (cfg.tc + 72#64) c ⋆ cell (t := i32) (cfg.tc + 76#64) dyn.pad ⋆
           cell64 (cfg.tc + 88#64) 0#64 ⋆ cell64 (cfg.tc + 96#64) 0#64 ⋆
           cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
           cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
           cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
           cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
           Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m2 := by
        unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm2
        rw [h76, h80, h88, h96] at hm2; fperm hm2
      refine ⟨0#64, _, hm2', fun m3 hm3 => doE2 (d1A := e1)
        ⟨hExtS2, hExtR2, hEq2 ▸ hSub2, hEq2 ▸ hLe2, ?_⟩⟩
      unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem; rw [h76, h80, h88, h96]; fperm hm3
    · rw [ite_eq_right he10]; exact doE2 hst1

/-- Same-heap `lk_tc_set_err(tc, code, 0, 0, 0)` helper for `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_setErr0_sameH {cfg rawBase extInv H R A F d k code m} {Q : Post []} {X : XPost}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (hcode : code ≠ 0#32)
    (hQ : ∀ m', SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m' → Q () m') :
    lkTcSetErrSpec (cfg.tc, code, 0#64, 0#64, 0#64, ()) m Q X := by
  have hmF0 := hm
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hTcUnf : (lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
       cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
       cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
       cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
       cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
       cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m := by
    unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _, hTcUnf, ?_⟩
  by_cases herr : dyn.err ≠ 0#32
  · rw [ite_eq_left herr]; exact hQ m hmF0
  · rw [ite_eq_right herr]; intro m1 hm1
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    obtain ⟨hd10, hd20, hd30⟩ := herr0 (Decidable.of_not_not herr)
    let dyn' : SfTcDyn := { dyn with err := code, d1 := 0#64, d2 := 0#64, dn := 0#64 }
    have hEq1 : (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) =
        fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
      funext p; simp only [dyn', msLocRc, diagRc, hd10, hd20, hd30]
    exact hQ m1 ⟨mF, mExt, mEnv, H_real, dyn', cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      lctxNodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hEq1 ▸ hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hEq1 ▸ hrc, hEq1 ▸ hLive, hcsWf,
      hfl, fun h => absurd h hcode, Or.inl rfl, Or.inl rfl, Or.inl rfl, hlen, hch, hlp, hng,
      hngIdx, by unfold msTcFixedMem lkTypeCheckerMem; rw [hd10, hd20, hd30] at hm1; fperm hm1⟩

/-- `lk_tc_sync_env` discharged on `SfTcMemSafeInvAtMemReachEx` (no-op fast path!). -/
theorem msReach_syncEnv_spec {cfg rawBase extInv H R A F d k m} {Q : Post []} {X : XPost}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (hQ : Q () m) :
    lkTcSyncEnvSpec (cfg.tc, ()) m Q X := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have h1 : (Eq mEnv ⋆
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mExt ⋆ Eq mF)) m := by fperm hmem
  obtain ⟨mE, mR, hu, hd, hEqE, hmR⟩ := sep_iff.mp h1
  subst hEqE
  obtain ⟨⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    _, _, _, _, _, _, hmE⟩, hUpVer, _⟩ := lkEnvLiveMemVerCov_to_ver hmEnv.1
  have hveq : ver = cfg.envVer := upCell64_det ⟨_, by fperm hmE⟩ hUpVer; subst hveq
  have hE' : (cell64 (cfg.envP + 40#64) cfg.envVer ⋆
      (lkEnvStructMem cfg.envP entries cap len tomb qi tl ⋆
       cell64 (cfg.envP + 48#64) 0#64 ⋆ cell64 (cfg.envP + 56#64) upGen ⋆
       (if cap = 0#64 then emp else lkEnvEntriesMem entries slots))) mEnv := by fperm hmE
  have hComb := sep_iff.mpr ⟨mEnv, mR, hu, hd, hE', hmR⟩
  unfold msTcFixedMem lkTypeCheckerMem at hComb
  let Rsync : Mem 64 → Prop :=
    (lkEnvStructMem cfg.envP entries cap len tomb qi tl ⋆
     cell64 (cfg.envP + 48#64) 0#64 ⋆ cell64 (cfg.envP + 56#64) upGen ⋆
     (if cap = 0#64 then emp else lkEnvEntriesMem entries slots)) ⋆
    LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
    lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
    cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
    cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
    cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
    cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
    lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
    cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
    lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mExt ⋆ Eq mF
  refine ⟨cfg.st, cfg.envP, cfg.envVer, lkTcEnvVerTag cfg.envP cfg.envVer, Rsync, ?_, ?_⟩
  · rw [ite_eq_right hne]; dsimp only [Rsync]; fperm hComb
  · dsimp only; rw [ite_eq_left rfl]; exact hQ

/-- Split `MultiHeapInv` and strict-subheap `lkHeapObjsMem H addrsH` from
`SfTcMemSafeInvAtMemReachEx` for read-only heap queries that preserve `SameRegionsGeom`. -/
theorem msReach_split_multiHeap_sub {cfg rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (addrsH : List (BitVec 64))
      (mR : Mem 64) (Fsub : Mem 64 → Prop),
      addrsH.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrsH) ∧
      LkHeapWf H ∧ (∀ p o, H p = some o → o.pay.Wf o.hdr o.cap) ∧
      (MultiHeapInv cfg.rt regs live ⋆ Eq mR) m ∧
      (lkHeapObjsMem H addrsH ⋆ Fsub) mR ∧
      ∀ regs' m', SameRegionsGeom regs regs' → (MultiHeapInv cfg.rt regs' live ⋆ Eq mR) m' →
        SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m' := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  obtain ⟨regs, live, addrsH, mR, Fsub, hndH, hdomH, hwfH, hwfOH, hmMH, hmSub, _, hRep⟩ :=
    lkAlgLe_split_multiHeap_sub hwf hSub.1 hSub.2.1 hmem
  exact ⟨regs, live, addrsH, mR, Fsub, hndH, hdomH, hwfH, hwfOH, hmMH, hmSub,
    fun regs' m' hsg hm' => ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx,
      pfxNm, nodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2,
      hd3, hlen, hch, hlp, hng, hngIdx, hRep regs' m' hm'⟩⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 lkMaskNonTwoZoneObj
#assert_std3 lkHeapMaskTwoZone
#assert_std3 SfTcMemSafeInvAtMemReachCleanEx
#assert_std3 SfTcMemSafeInvAtMemReachClean
#assert_std3 lkMaskNonTwoZoneObj_hdr
#assert_std3 lkMaskNonTwoZoneObj_cap
#assert_std3 lkMaskNonTwoZoneObj_ctor_iff
#assert_std3 lkMaskNonTwoZoneObj_array_iff
#assert_std3 lkMaskNonTwoZoneObj_string_iff
#assert_std3 lkMaskNonTwoZoneObj_mpz_iff
#assert_std3 lkHeapMaskTwoZone_wf
#assert_std3 lkHeapMaskTwoZone_mpzBound
#assert_std3 lkHeapMaskTwoZone_noDangling
#assert_std3 lkLiveObjAtH_mask_iff
#assert_std3 lkTwoZoneCtor_mask_iff
#assert_std3 lkArrayPtrs_mask_iff
#assert_std3 twoZoneEdge_mask_iff
#assert_std3 heapReach_mask_iff
#assert_std3 rcReachMs_mask_iff
#assert_std3 liveNatIn_mask_iff
#assert_std3 lkStringRealizes_mask_iff
#assert_std3 liveNameIn_mask_iff
#assert_std3 liveLevelIn_mask_iff
#assert_std3 liveLitIn_mask_iff
#assert_std3 liveLvlsIn_mask_iff
#assert_std3 liveLpsIn_mask_iff
#assert_std3 liveExprIn_mask_iff
#assert_std3 liveLctxEntryMemSafe_mask_iff
#assert_std3 liveLctxChainMemSafe_mask_iff
#assert_std3 lkHeapLeOn_mask
#assert_std3 msStep_mask
#assert_std3 lkHeapExt_mask
#assert_std3 sfTcMemSafeInvAtMem_to_reachClean
#assert_std3 msReach_to_liveHeapInv
#assert_std3 msReach_to_heapWf
#assert_std3 msReach_to_mpzBound
#assert_std3 msReachClean_to_noDangling
#assert_std3 msReach_mono
#assert_std3 msReach_R_eq
#assert_std3 msReach_rcAdd1_scalar
#assert_std3 msReach_fuel_le
#assert_std3 lkHeapMpzBoundWfOnReach_add_root
#assert_std3 lkHeapMpzBoundWfOnReach_of_subPay
#assert_std3 lkHeapMpzBoundWfOnReach_of_incAtN
#assert_std3 msReach_algLe_sameR
#assert_std3 msReach_algLe_sameR_ext
#assert_std3 msReach_algLe_add1
#assert_std3 msReach_algLe_consume
#assert_std3 msReach_lk_inc_spec
#assert_std3 msReach_lk_dec_spec
#assert_std3 msReach_setErr_spec
#assert_std3 msReach_setErr0_sameH
#assert_std3 msReach_syncEnv_spec
#assert_std3 msReach_split_multiHeap_sub

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
