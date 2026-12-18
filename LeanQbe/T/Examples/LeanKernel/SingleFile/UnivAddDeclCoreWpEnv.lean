/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
public import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridgeCore
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `CValHeapFaithful`, `AddConstFaithful`, & `CleanUpdFaithful` (`UnivAddDeclCoreWpEnv`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) instantiation of the `DeclCicBridge`
heap contracts over `SingleFile/UnivHeapDen` (`LkConcreteHeapDen.toLkHeapDenWith`):

1. **Unified Concrete `LkHeapDen` (`univAddDeclDen`):**
   Built directly via `(lkConcreteHeapDen rt).toLkHeapDenWith (stickyHeapOf rt opsPtr) ...`,
   pairing `LkLiveHeapInvCore rt H ⋆ lkAddDeclTcOpsMem opsPtr ... ⋆ lkEnvLiveMemWf H envPtr lkenv`
   and frame `F` with `NotInLive` separation of `opsPtr`/`envPtr` and a pinned-root predicate.
2. **Core Heap Transition Lemmas:**
   - `lkLiveHeapInvCore_submap`, `lkLiveHeapInvCore_rehash`, `lkIncSpec_core_step`,
   - `lkDecCoreSpec_nonLastRef_step` & `lkDecCoreSpec_sticky_noop` (discharging BOTH
     `lkDecNonFreeSpec` and all 3 branches of `lkDecFullSpec`).
3. **ALL 10 Fields of `CValHeapFaithful` (`univAddDeclDen_cvalHeapFaithful`):**
   `ops_slot`, `err_zero_stable`, `cval_fields`, `cval_lps_ty`, `check_name_faithful`,
   `check_dup_faithful`, `struct_faithful`, `expr_data_faithful`, `dec_preserves_env`, `ty_denV`.
4. **`AddConstFaithful` & `CleanUpdFaithful`:**
   - `univAddDeclDen_addConstFaithful`: full walk of `lkEnvInsertCoreSpec` (including rehash
     `0 → 16` & growth rehash, linear-probe insertion, `lk_inc`, and `lkEnvLiveMemWf` update),
   - `univAddDeclDen_cleanUpdFaithful`: unwraps `lk_env_update_clean_single` via
     `AddDeclCoreExtCompat` + `Std3CleanCacheWp.lkEnvSetEntryCleanSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpEnv leaked arch imports: {arch.toList}"

private theorem sep_here {P : Mem 64 → Prop} {m : Mem 64} (h : P m) : ∃ F, (P ⋆ F) m :=
  ⟨emp, by rwa [sep_emp]⟩

private theorem sep_in_l {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, A m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, hA, _⟩ := sep_iff.mp h
  obtain ⟨F, hF⟩ := k hA
  have t : ((P ⋆ F) ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hd, hF, rfl⟩
  rw [sep_assoc] at t; exact ⟨F ⋆ Eq m2, t⟩

private theorem sep_in_r {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, B m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m :=
  sep_in_l (sep_comm A B ▸ h) k

local syntax "sep_pick " ident : tactic
local macro_rules
  | `(tactic| sep_pick $h) =>
    `(tactic| first
      | exact sep_here $h
      | (refine sep_in_r $h fun $h => ?_; sep_pick $h)
      | (refine sep_in_l $h fun $h => ?_; sep_pick $h))

public section

/-! ## 1. Unified Concrete Heap Denotation (`univAddDeclDen`) via `toLkHeapDenWith` -/

/-- Byte address `k` is disjoint from every live `MultiHeap` allocation `[p, p + c)`. -/
@[expose] def NotInLive (live : AllocMap) (k : BitVec 64) : Prop :=
  ∀ p c, live p = some c → ∀ i < c, k ≠ p + BitVec.ofNat 64 i

/-- Contiguous byte interval `[base, base + len)` lies outside all live `MultiHeap` allocations. -/
@[expose] def IntervalNotInLive (live : AllocMap) (base : BitVec 64) (len : Nat) : Prop :=
  ∀ j < len, NotInLive live (base + BitVec.ofNat 64 j)

/-- All objects tracked in `H` sit in the sticky-drop RC band (`2^31 ≤ rc ≤ 0xA0000000`). -/
@[expose] def StickyHeap (H : LkHeapMap) : Prop :=
  ∀ p o, H p = some o → lkRcIsStickyDrop o.hdr.rc = true

/-- Sub-heap inclusion: every tracked object in `Hsub` appears identically in `H`. -/
@[expose] def LkHeapSub (Hsub H : LkHeapMap) : Prop :=
  ∀ p o, Hsub p = some o → H p = some o

/-- Heap extension preserving both `LkHeapLe` and the sticky-drop band on all sticky objects. -/
@[expose] def LkHeapLeSticky (H H' : LkHeapMap) : Prop :=
  (H ⊆_heap H') ∧
  ∀ p o, H p = some o → lkRcIsStickyDrop o.hdr.rc = true →
    ∃ o', H' p = some o' ∧ lkRcIsStickyDrop o'.hdr.rc = true

theorem LkHeapLeSticky.refl (H : LkHeapMap) : LkHeapLeSticky H H :=
  ⟨LkHeapLe.refl H, fun _ o ho hs => ⟨o, ho, hs⟩⟩

theorem LkHeapLeSticky.trans {H1 H2 H3 : LkHeapMap}
    (h12 : LkHeapLeSticky H1 H2) (h23 : LkHeapLeSticky H2 H3) : LkHeapLeSticky H1 H3 :=
  ⟨h12.1.trans h23.1, fun p o h1 hs =>
    let ⟨o2, h2, hs2⟩ := h12.2 p o h1 hs
    h23.2 p o2 h2 hs2⟩

/-- Sticky-monotone predicate on `LkHeapMap` (preserved across `lk_inc`, non-freeing `lk_dec`, and
fresh allocation). -/
@[expose] def StickyMonoPred (P : LkHeapMap → Prop) : Prop :=
  ∀ H H', LkHeapLeSticky H H' → P H → P H'

/-- Witness that `H` contains a sticky-drop sub-heap realizing `cv` at `cvalPtr`. -/
@[expose] def StickyCValIn (H : LkHeapMap) (cvalPtr : BitVec 64) (cv : LkConstantVal) : Prop :=
  ∃ Hsub : LkHeapMap, LkHeapSub Hsub H ∧ StickyHeap Hsub ∧
    cv.Realizes Hsub LkPersistMap.empty cvalPtr

/-- Restrict `H'` to the domain of `Hsub` under `LkHeapLeSticky H H'` (preserving `StickyHeap`
and `Hsub ⊆_heap Hsub'`). -/
theorem lkHeapSub_push_sticky {Hsub H H' : LkHeapMap}
    (hsub : LkHeapSub Hsub H) (hst : StickyHeap Hsub) (hle : LkHeapLeSticky H H') :
    ∃ Hsub' : LkHeapMap, LkHeapSub Hsub' H' ∧ StickyHeap Hsub' ∧ (Hsub ⊆_heap Hsub') := by
  let Hsub' : LkHeapMap := fun p => match Hsub p with | some _ => H' p | none => none
  refine ⟨Hsub', fun p o hp => ?_, fun p o hp => ?_, fun p o _ hp => ?_⟩
  · dsimp only [Hsub'] at hp
    cases h0 : Hsub p with
    | none => rw [h0] at hp; cases hp
    | some _ => rw [h0] at hp; exact hp
  · dsimp only [Hsub'] at hp
    cases h0 : Hsub p with
    | none => rw [h0] at hp; cases hp
    | some o0 =>
      rw [h0] at hp
      obtain ⟨o', ho', hs'⟩ := hle.2 p o0 (hsub p o0 h0) (hst p o0 h0)
      rw [ho'] at hp; cases hp; exact hs'
  · dsimp only [Hsub']; rw [hp]
    exact hle.1 p o trivial (hsub p o hp)

theorem stickyCValIn_mono {cvalPtr : BitVec 64} {cv : LkConstantVal} :
    StickyMonoPred (fun H => StickyCValIn H cvalPtr cv) := by
  intro H H' hle ⟨Hsub, hsub, hst, hcv⟩
  obtain ⟨Hsub', hsub', hst', hleSub⟩ := lkHeapSub_push_sticky hsub hst hle
  exact ⟨Hsub', hsub', hst', liveCValIn_mono_on hleSub (heapClosed_true Hsub) trivial hcv⟩

/-- Sticky-drop `heapOf` relation separating `LkLiveHeapInvCore rt H` from `opsPtr + 48#64`. -/
@[expose] def stickyHeapOf (rt opsPtr : BitVec 64) (m : Mem 64) (H : LkHeapMap) : Prop :=
  StickyHeap H ∧ (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H

/-- Concrete `denEnv` state invariant parameterized by `quotGuard : Bool`, combining
`LkLiveHeapInvCore rt H`, `lkAddDeclTcOpsMem`, `lkEnvLiveMemWf H envPtr lkenv`, `NotInLive` region
safety for `opsPtr`/`envPtr`/`entries`, unused-slot zero names, and (when `quotGuard = true` and
`lkenv.quotInit = false`) 48-bit canonical heap pointers + exact `live` accounting. -/
@[expose] def univAddDeclDenEnvCore (rt : BitVec 64) (addrs : LkTcCallbackAddrs)
    (opsPtr : BitVec 64) (pinned : LkHeapMap → Prop) (quotGuard : Bool) (m : Mem 64)
    (envPtr : BitVec 64) (lkenv : LkEnv) : Prop :=
  ∃ (H : LkHeapMap) (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (addrsH : List (BitVec 64)) (errBuf pad : BitVec 32)
    (entries cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32)
    (slots : List LkEnvSlot) (entAlloc : Nat) (F : Mem 64 → Prop),
    pinned H ∧
    addrsH.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrsH) ∧
    (∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)) ∧
    envPtr ≠ 0#64 ∧
    ((qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ tl.toNat = lkenv.trustLevel ∧
    slots.length = cap.toNat ∧
    (cap = 0#64 → entries = 0#64 ∧ len = 0#64) ∧
    (cap ≠ 0#64 → entries ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
      cap.toNat * 32 ≤ entAlloc ∧ entAlloc ≤ 2 ^ 64) ∧
    lkEnvCountUsed slots = len.toNat ∧
    LkEnvProbeWf slots ∧
    (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci) ∧
    (∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64) ∧
    IntervalNotInLive live opsPtr 56 ∧
    IntervalNotInLive live envPtr 64 ∧
    (0 < rm.delCap → ∃ dcap, live rm.delStack = some dcap) ∧
    (cap ≠ 0#64 →
      IntervalNotInLive live entries entAlloc ∨
      (live entries = some entAlloc ∧ (0 < rm.delCap → entries ≠ rm.delStack))) ∧
    (quotGuard = true → lkenv.quotInit = false →
      (∀ p o, H p = some o → p.toNat < 2 ^ 48 ∧ o.pay.mpzBuf? = none) ∧
      rm.delCap < 2 ^ 64 ∧ (0 < rm.delCap → rm.delStack ∉ addrsH) ∧
      (∀ p, (∃ c, live p = some c) ↔
        p ∈ addrsH ∨ (0 < rm.delCap ∧ p = rm.delStack) ∨
        (cap ≠ 0#64 ∧ live entries = some entAlloc ∧ p = entries))) ∧
    ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
     lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
       addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
     (lkEnvFullMem envPtr entries cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp
       else lkEnvSlots entries slots ⋆
            region (entries + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
     F) m

/-- Concrete `denEnv` state invariant (`quotGuard = true`). -/
@[expose] def univAddDeclDenEnv (rt : BitVec 64) (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64)
    (pinned : LkHeapMap → Prop) (m : Mem 64) (envPtr : BitVec 64) (lkenv : LkEnv) : Prop :=
  univAddDeclDenEnvCore rt addrs opsPtr pinned true m envPtr lkenv

/-- Concrete `denVExpr` over `stickyHeapOf rt opsPtr`: sticky-drop live expression translating to
`v` via `TrExprS`. -/
@[expose] def univAddDeclDenVExpr (rt opsPtr : BitVec 64) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (m : Mem 64) (p : BitVec 64) (v : VExpr) : Prop :=
  ∃ (H : LkHeapMap) (eE : LkExpr),
    stickyHeapOf rt opsPtr m H ∧ LiveExprIn H p eE ∧ TrExprS env lkenv lps .empty eE v

/-- Unified concrete `LkHeapDen` constructed directly via `UnivHeapDen`'s
`LkConcreteHeapDen.toLkHeapDenWith`. -/
@[expose] def univAddDeclDen (rt : BitVec 64) (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64)
    (env : Spec.VEnv) (lkenv0 : LkEnv) (lps : List LkName)
    (pinned : LkHeapMap → Prop) : Env.InductiveCicBridge.LkHeapDen :=
  (lkConcreteHeapDen rt).toLkHeapDenWith
    (stickyHeapOf rt opsPtr)
    (univAddDeclDenVExpr rt opsPtr env lkenv0 lps)
    (fun m p Δ => ∃ H, stickyHeapOf rt opsPtr m H ∧ LiveVLCtxIn env lkenv0 lps H m p Δ)
    (univAddDeclDenEnv rt addrs opsPtr pinned)

/-! ## 2. Sub-Heap Extraction, `lk_inc`, `lk_dec`, & Rehash Core Transition Lemmas -/

private theorem lkHeapObjsMem_filter_split {Hsub H : LkHeapMap}
    (hsub : LkHeapSub Hsub H) :
    ∀ (addrs : List (BitVec 64)),
      lkHeapObjsMem H addrs =
        (lkHeapObjsMem Hsub (addrs.filter fun p => (Hsub p).isSome) ⋆
         lkHeapObjsMem H (addrs.filter fun p => !(Hsub p).isSome))
  | [] => by simp [lkHeapObjsMem, sep_emp]
  | a :: as => by
    have ih := lkHeapObjsMem_filter_split hsub as
    cases h0 : Hsub a with
    | none =>
      have h1 : (Hsub a).isSome = false := by simp [h0]
      simp only [List.filter_cons, h1, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        lkHeapObjsMem]
      rw [ih]; ac_rfl
    | some o =>
      have h1 : (Hsub a).isSome = true := by simp [h0]
      have hH : H a = some o := hsub a o h0
      simp only [List.filter_cons, h1, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      dsimp only [lkHeapObjsMem]
      rw [h0, hH, ih]; ac_rfl

/-- Any sub-heap `Hsub ⊆_sub H` inherits `LkLiveHeapInvCore rt Hsub` (with the rest of `H` absorbed
into the frame). -/
theorem lkLiveHeapInvCore_submap {rt : BitVec 64} {Hsub H : LkHeapMap} {F : Mem 64 → Prop}
    {m : Mem 64} (hsub : LkHeapSub Hsub H) (hcore : (LkLiveHeapInvCore rt H ⋆ F) m) :
    ∃ F', (LkLiveHeapInvCore rt Hsub ⋆ F') m := by
  obtain ⟨mC, mF, hu, hd, ⟨regs, live, rm, addrs, hnd, hdom, hwf, hmC⟩, hF⟩ := sep_iff.mp hcore
  rw [lkHeapObjsMem_filter_split hsub addrs] at hmC
  let addrsSub := addrs.filter fun p => (Hsub p).isSome
  let addrsRest := addrs.filter fun p => !(Hsub p).isSome
  have h1 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem Hsub addrsSub) ⋆
      (lkHeapObjsMem H addrsRest ⋆ Eq mF)) m := by
    have t : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆
        (lkHeapObjsMem Hsub addrsSub ⋆ lkHeapObjsMem H addrsRest)) ⋆ Eq mF) m :=
      sep_iff.mpr ⟨mC, mF, hu, hd, hmC, rfl⟩
    have e : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆
        (lkHeapObjsMem Hsub addrsSub ⋆ lkHeapObjsMem H addrsRest)) ⋆ Eq mF) =
      ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem Hsub addrsSub) ⋆
        (lkHeapObjsMem H addrsRest ⋆ Eq mF)) := by ac_rfl
    exact e ▸ t
  obtain ⟨mA, mB, hu', hd', hA, hB⟩ := sep_iff.mp h1
  refine ⟨lkHeapObjsMem H addrsRest ⋆ Eq mF, sep_iff.mpr ⟨mA, mB, hu', hd', ?_, hB⟩⟩
  refine ⟨regs, live, rm, addrsSub, hnd.filter _, ?_, fun p o hp => hwf p o (hsub p o hp), hA⟩
  intro p
  simp only [addrsSub, List.mem_filter, Option.isSome_iff_exists]
  exact ⟨fun ⟨o, ho⟩ => ⟨(hdom p).mp ⟨o, hsub p o ho⟩, o, ho⟩, fun h => h.2⟩

private theorem lkAddDeclTcOpsMem_split_err_env (ops : BitVec 64) (addrs : LkTcCallbackAddrs)
    (errBuf pad : BitVec 32) :
    lkAddDeclTcOpsMem ops addrs.checkFn addrs.ensureSortFn addrs.isPropFn addrs.isDefEqFn
      addrs.addIndFn addrs.tcCtx errBuf pad =
    ((cell64 ops addrs.checkFn ⋆ cell64 (ops + 8#64) addrs.ensureSortFn ⋆
      cell64 (ops + 16#64) addrs.isPropFn ⋆ cell64 (ops + 24#64) addrs.isDefEqFn ⋆
      cell64 (ops + 32#64) addrs.addIndFn ⋆ cell64 (ops + 40#64) addrs.tcCtx ⋆
      cell (t := i32) (ops + 52#64) pad) ⋆ cell (t := i32) (ops + 48#64) errBuf) := by
  dsimp only [lkAddDeclTcOpsMem]
  rw [sep_assoc _ (cell (t := i32) (ops + 48#64) errBuf),
    sep_comm (cell (t := i32) (ops + 48#64) errBuf), ← sep_assoc]

/-- Extract `LkLiveHeapInvCore rt H` and `cvalHeapOf opsPtr m H` from `univAddDeclDenEnvCore`. -/
theorem univAddDeclDenEnvCore_to_core {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {pinned : LkHeapMap → Prop} {qg : Bool}
    {lkenv : LkEnv} {m : Mem 64}
    (h : univAddDeclDenEnvCore rt addrs opsPtr pinned qg m envPtr lkenv) :
    ∃ (H : LkHeapMap) (errBuf pad : BitVec 32) (F : Mem 64 → Prop),
      pinned H ∧
      (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧
      LkLiveHeapInv rt H m ∧
      (LkLiveHeapInvCore rt H ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       lkEnvLiveMemWf H envPtr lkenv ⋆ F) m := by
  rcases h with ⟨H, regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
    slots, entAlloc, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd,
    hcmp, _, _, _, _, _, _, hm⟩
  have hcomb : (LkLiveHeapInvCore rt H ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      lkEnvLiveMemWf H envPtr lkenv ⋆ F) m := by
    obtain ⟨m123, mF, hu1, hd1, h123, hF⟩ := sep_iff.mp hm
    obtain ⟨m12, mE, hu2, hd2, h12, hE⟩ := sep_iff.mp h123
    obtain ⟨mC, mO, hu3, hd3, hC, hO⟩ := sep_iff.mp h12
    have hCore : LkLiveHeapInvCore rt H mC := ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hC⟩
    have hEnvW : lkEnvLiveMemWf H envPtr lkenv mE :=
      ⟨hne, es, cap, len, tomb, ver, upGen, qi, tl, slots, entAlloc,
        hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp, hE⟩
    exact sep_iff.mpr ⟨m123, mF, hu1, hd1,
      sep_iff.mpr ⟨m12, mE, hu2, hd2, sep_iff.mpr ⟨mC, mO, hu3, hd3, hCore, hO⟩, hEnvW⟩, hF⟩
  have hHeapOf : (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H := by
    let opsNoErr : Mem 64 → Prop :=
      cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
      cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
      cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
      cell (t := i32) (opsPtr + 52#64) pad
    have h1 := hcomb
    rw [lkAddDeclTcOpsMem_split_err_env] at h1
    have e : (LkLiveHeapInvCore rt H ⋆ (opsNoErr ⋆ cell (t := i32) (opsPtr + 48#64) errBuf) ⋆
        lkEnvLiveMemWf H envPtr lkenv ⋆ F) =
      (LkLiveHeapInvCore rt H ⋆ cell (t := i32) (opsPtr + 48#64) errBuf ⋆
        (opsNoErr ⋆ lkEnvLiveMemWf H envPtr lkenv ⋆ F)) := by ac_rfl
    exact ⟨errBuf, _, e ▸ h1⟩
  have hInv : LkLiveHeapInv rt H m := by
    obtain ⟨_, F', hf'⟩ := hHeapOf
    rw [sep_assoc] at hf'
    exact ⟨_, hf'⟩
  exact ⟨H, errBuf, pad, F, hpin, hHeapOf, hInv, hcomb⟩

theorem univAddDeclDenEnv_to_core {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {pinned : LkHeapMap → Prop} {lkenv : LkEnv} {m : Mem 64}
    (h : univAddDeclDenEnv rt addrs opsPtr pinned m envPtr lkenv) :
    ∃ (H : LkHeapMap) (errBuf pad : BitVec 32) (F : Mem 64 → Prop),
      pinned H ∧
      (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧
      LkLiveHeapInv rt H m ∧
      (LkLiveHeapInvCore rt H ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       lkEnvLiveMemWf H envPtr lkenv ⋆ F) m :=
  univAddDeclDenEnvCore_to_core h

/-- Extract `stickyHeapOf rt opsPtr m Hsub` whenever `Hsub ⊆_sub H` is sticky-drop under
`cvalHeapOf opsPtr m H`. -/
theorem univAddDeclDenEnv_sub_stickyHeapOf {rt opsPtr : BitVec 64} {m : Mem 64}
    {H Hsub : LkHeapMap}
    (hCore : (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H)
    (hsub : LkHeapSub Hsub H) (hst : StickyHeap Hsub) :
    stickyHeapOf rt opsPtr m Hsub := by
  obtain ⟨errBuf, F, hsep⟩ := hCore
  have h1 : (LkLiveHeapInvCore rt H ⋆ (cell (t := i32) (opsPtr + 48#64) errBuf ⋆ F)) m := by
    rwa [sep_assoc] at hsep
  obtain ⟨F', hF'⟩ := lkLiveHeapInvCore_submap hsub h1
  -- Wait: keep `cell (opsPtr + 48) errBuf` outside `LkLiveHeapInvCore rt Hsub`!
  obtain ⟨m12, mF, hu, hd, h12, hF⟩ := sep_iff.mp hsep
  obtain ⟨mC, mE, hu2, hd2, hC, hE⟩ := sep_iff.mp h12
  obtain ⟨mC', hC'⟩ : ∃ F0, (LkLiveHeapInvCore rt Hsub ⋆ F0) mC :=
    lkLiveHeapInvCore_submap hsub (by rwa [sep_emp])
  have h2 : ((LkLiveHeapInvCore rt Hsub ⋆ mC') ⋆ (cell (t := i32) (opsPtr + 48#64) errBuf ⋆ F))
      m := by
    have t : (((LkLiveHeapInvCore rt Hsub ⋆ mC') ⋆ cell (t := i32) (opsPtr + 48#64) errBuf) ⋆ F)
        m := sep_iff.mpr ⟨m12, mF, hu, hd, sep_iff.mpr ⟨mC, mE, hu2, hd2, hC', hE⟩, hF⟩
    rwa [sep_assoc] at t
  have e : ((LkLiveHeapInvCore rt Hsub ⋆ mC') ⋆ (cell (t := i32) (opsPtr + 48#64) errBuf ⋆ F)) =
    (LkLiveHeapInvCore rt Hsub ⋆ cell (t := i32) (opsPtr + 48#64) errBuf ⋆ (mC' ⋆ F)) := by ac_rfl
  exact ⟨hst, errBuf, mC' ⋆ F, e ▸ h2⟩

theorem lkIncRcN_ne_zero {hdr : LeanObjHdr} {n : Nat} (hne : hdr.rc ≠ 0#32) :
    (lkIncRcN hdr n).rc ≠ 0#32 := by
  unfold lkIncRcN
  by_cases h1 : n = 0 ∨ hdr.rc = 0#32
  · rw [ite_eq_left h1]; exact hne
  rw [ite_eq_right h1]
  by_cases h2 : hdr.rc.toNat < 2 ^ 31
  · rw [ite_eq_left h2]
    by_cases h3 : hdr.rc.toNat + n < 2 ^ 31
    · rw [ite_eq_left h3]; dsimp only
      intro hz; have ht := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (0#32 : BitVec 32).toNat = 0 from rfl] at ht
      have hpos : 0 < hdr.rc.toNat := by
        by_cases hz0 : hdr.rc.toNat = 0
        · exact absurd (BitVec.eq_of_toNat_eq hz0) hne
        · omega
      omega
    · rw [ite_eq_right h3]; dsimp only; decide
  rw [ite_eq_right h2]
  by_cases h4 : hdr.rc.toNat ≤ lkRcSticky.toNat
  · rw [ite_eq_left h4]; exact hne
  rw [ite_eq_right h4]
  have hsk : lkRcSticky.toNat = 0x90000000 := rfl
  by_cases h5 : n < hdr.rc.toNat - lkRcSticky.toNat
  · rw [ite_eq_left h5]; dsimp only
    intro hz; have ht := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (0#32 : BitVec 32).toNat = 0 from rfl] at ht
    omega
  · rw [ite_eq_right h5]; dsimp only; decide

private theorem lkIncRcN_fields_env (h : LeanObjHdr) (n : Nat) :
    (lkIncRcN h n).tag = h.tag ∧ (lkIncRcN h n).other = h.other ∧
    (lkIncRcN h n).csSz = h.csSz := by
  unfold lkIncRcN; split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩

/-- `lkHeapLeSticky` for incrementing an object's refcount in place via `lkIncRcN`. -/
theorem lkHeapLeSticky_of_inc {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj} (ho : H p = some o) :
    LkHeapLeSticky H (H.insert p { o with hdr := lkIncRcN o.hdr 1 }) := by
  refine ⟨fun q o0 _ hq => ?_, fun q o0 hq hst => ?_⟩
  · by_cases hqp : q = p
    · subst hqp; rw [ho] at hq; cases hq
      obtain ⟨ht, hoth, hcs⟩ := lkIncRcN_fields_env o.hdr 1
      exact ⟨{ o with hdr := lkIncRcN o.hdr 1 }, by simp [LkHeapMap.insert], rfl, ht, hoth, hcs⟩
    · exact ⟨o0, by simp [LkHeapMap.insert, hqp, hq], rfl, rfl, rfl, rfl⟩
  · by_cases hqp : q = p
    · subst hqp; rw [ho] at hq; cases hq
      exact ⟨{ o with hdr := lkIncRcN o.hdr 1 }, by simp [LkHeapMap.insert],
        lkRcIsStickyDrop_incRcN hst⟩
    · exact ⟨o0, by simp [LkHeapMap.insert, hqp, hq], hst⟩

/-- `lkDecRc1` leaves `tag`, `other`, `csSz` unchanged and preserves `LkHeapLeSticky`. -/
theorem lkHeapLeSticky_of_dec {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj} (ho : H p = some o) :
    LkHeapLeSticky H (H.insert p { o with hdr := lkDecRc1 o.hdr }) := by
  refine ⟨fun q o0 _ hq => ?_, fun q o0 hq hst => ?_⟩
  · by_cases hqp : q = p
    · subst hqp; rw [ho] at hq; cases hq
      have hfl : (lkDecRc1 o.hdr).tag = o.hdr.tag ∧ (lkDecRc1 o.hdr).other = o.hdr.other ∧
          (lkDecRc1 o.hdr).csSz = o.hdr.csSz := by
        unfold lkDecRc1; split
        · exact ⟨rfl, rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl, rfl⟩
      exact ⟨{ o with hdr := lkDecRc1 o.hdr }, by simp [LkHeapMap.insert], rfl, hfl.1, hfl.2.1,
        hfl.2.2⟩
    · exact ⟨o0, by simp [LkHeapMap.insert, hqp, hq], rfl, rfl, rfl, rfl⟩
  · by_cases hqp : q = p
    · subst hqp; rw [ho] at hq; cases hq
      exact ⟨{ o with hdr := lkDecRc1 o.hdr }, by simp [LkHeapMap.insert],
        by rw [lkRcIsStickyDrop_decRc1_eq hst]; exact hst⟩
    · exact ⟨o0, by simp [LkHeapMap.insert, hqp, hq], hst⟩

private theorem lkHeapObjsMem_replace_hdr_env {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    {rc' : BitVec 32} :
    ∀ {addrs : List (BitVec 64)} {F : Mem 64 → Prop} {m mw mR : Mem 64},
      addrs.Nodup → p ∈ addrs → H p = some o →
      (lkHeapObjsMem H addrs ⋆ F) m →
      (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ Eq mR) m →
      (LeanObjHdr.bytesRep.atPtr p { o.hdr with rc := rc' } ⋆ Eq mR) mw →
      (lkHeapObjsMem (H.insert p { o with hdr := { o.hdr with rc := rc' } }) addrs ⋆ F) mw
  | [], _, _, _, _, _, hmem, _, _, _, _ => by cases hmem
  | a :: as, F, m, mw, mR, hnd, hmem, ho, hsep, hm, hmw => by
    have hnd' := List.nodup_cons.mp hnd
    dsimp only [lkHeapObjsMem] at hsep ⊢
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [ho] at hsep
      have hneList : ∀ q ∈ as, q ≠ p := fun q hq heq => hnd'.1 (heq ▸ hq)
      have hRestEq : lkHeapObjsMem (H.insert p { o with hdr := { o.hdr with rc := rc' } }) as =
          lkHeapObjsMem H as := by
        clear hsep hm hmw hnd hmem hnd'
        induction as with
        | nil => rfl
        | cons x xs ih =>
          dsimp only [lkHeapObjsMem]
          rw [LkHeapMap.insert, ite_eq_right (hneList x List.mem_cons_self),
            ih (fun q hq => hneList q (List.mem_cons_of_mem _ hq))]
      rw [LkHeapMap.insert, ite_eq_left rfl, hRestEq]
      dsimp only [LkHeapObj.atPtr] at hsep ⊢
      have h1 : (((o.pay.atPtr p o.cap ⋆ lkHeapObjsMem H as) ⋆ F) ⋆
          LeanObjHdr.bytesRep.atPtr p o.hdr) m := by
        rw [sep_comm _ (LeanObjHdr.bytesRep.atPtr p o.hdr)]
        simpa only [sep_assoc] using hsep
      have h2 := sep_hdr_replace h1 hm hmw
      rw [sep_comm _ (LeanObjHdr.bytesRep.atPtr p { o.hdr with rc := rc' })] at h2
      simpa only [sep_assoc] using h2
    · have hne : a ≠ p := fun heq => hnd'.1 (heq ▸ hmem')
      rw [LkHeapMap.insert, ite_eq_right hne]
      let Pa := match H a with | some o => o.atPtr a | none => fun _ => False
      have hsep' : (lkHeapObjsMem H as ⋆ (Pa ⋆ F)) m := by
        change ((Pa ⋆ lkHeapObjsMem H as) ⋆ F) m at hsep
        rw [sep_comm Pa (lkHeapObjsMem H as), sep_assoc] at hsep
        exact hsep
      have hsub := lkHeapObjsMem_replace_hdr_env hnd'.2 hmem' ho hsep' hm hmw
      rw [← sep_assoc, sep_comm (lkHeapObjsMem _ as) Pa] at hsub
      exact hsub

private theorem lkTwoZoneInv_decSharedAt_hdr {rt p : BitVec 64} {H_heap : LkHeapMap}
    {H_persist : LkPersistMap} {eo : LkHeapObj} {m mw mR mF2 : Mem 64}
    (hp : H_heap p = some eo)
    (htz : (LkTwoZoneInv rt H_heap H_persist ⋆ Eq mF2) m)
    (hm : (LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ Eq mR) m)
    (hmw : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 eo.hdr) ⋆ Eq mR) mw) :
    (LkTwoZoneInv rt (H_heap.decSharedAt p) H_persist ⋆ Eq mF2) mw ∧
    (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k mw) := by
  obtain ⟨mTZ, _, huTZ, hdTZ, ⟨hdisj, hZ⟩, rfl⟩ := sep_iff.mp htz
  obtain ⟨mHz, mP, huZ, hdZ, ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hndQ, hdisjQ,
    hdom, hdomQ, hdl, hdlc, hlo, hdc0, hdcP, hwf, hliveIff, hmHz⟩, hPers⟩ := sep_iff.mp hZ
  have hmem : p ∈ addrs := (hdom p).mp ⟨eo, hp⟩
  have hrc' : (lkDecRc1 eo.hdr).rc ≠ 0#32 :=
    lkDecRc1_never_zero (hwf p eo (Or.inl hp)).2.2.2.1
  have hhdrEq : lkDecRc1 eo.hdr = { eo.hdr with rc := (lkDecRc1 eo.hdr).rc } := by
    unfold lkDecRc1; split
    · rfl
    · split <;> rfl
  have hDecEq : H_heap.decSharedAt p =
      H_heap.insert p { eo with hdr := { eo.hdr with rc := (lkDecRc1 eo.hdr).rc } } := by
    unfold LkHeapMap.decSharedAt; rw [hp, ← hhdrEq]
  let Ppre := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
    (if rm.delCap = 0 then emp
     else array64 rm.delStack ([] ++ dsRest) ⋆
          region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCapBytes - rm.delCap * 8))
  let Ppost := lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ Eq mF2
  have h1 : (lkHeapObjsMem H_heap addrs ⋆ (Ppre ⋆ Ppost)) m := by
    have t : (((Ppre ⋆ lkHeapObjsMem H_heap addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mP) ⋆
        Eq mF2) m :=
      sep_iff.mpr ⟨mTZ, mF2, huTZ, hdTZ, sep_iff.mpr ⟨mHz, mP, huZ, hdZ, hmHz, rfl⟩, rfl⟩
    dsimp only [Ppost]
    have e : (((Ppre ⋆ lkHeapObjsMem H_heap addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mP) ⋆
        Eq mF2) =
      (lkHeapObjsMem H_heap addrs ⋆
        (Ppre ⋆ (lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ Eq mF2))) := by ac_rfl
    exact e ▸ t
  have hmw' : (LeanObjHdr.bytesRep.atPtr p { eo.hdr with rc := (lkDecRc1 eo.hdr).rc } ⋆ Eq mR) mw :=
    hhdrEq ▸ hmw
  have h2 := lkHeapObjsMem_replace_hdr_env (rc' := (lkDecRc1 eo.hdr).rc) hnd hmem hp h1 hm hmw'
  have h2' : (((Ppre ⋆ lkHeapObjsMem (H_heap.decSharedAt p) addrs ⋆
      lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mP) ⋆ Eq mF2) mw := by
    rw [hDecEq]; dsimp only [Ppost] at h2
    have e : (lkHeapObjsMem (H_heap.insert p { eo with
        hdr := { eo.hdr with rc := (lkDecRc1 eo.hdr).rc } }) addrs ⋆
        (Ppre ⋆ (lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ Eq mF2))) =
      (((Ppre ⋆ lkHeapObjsMem (H_heap.insert p { eo with
          hdr := { eo.hdr with rc := (lkDecRc1 eo.hdr).rc } }) addrs ⋆
        lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mP) ⋆ Eq mF2) := by ac_rfl
    exact e ▸ h2
  refine ⟨?_, ?_⟩
  · obtain ⟨mTZ', _, hu1, hd1, hTZ', rfl⟩ := sep_iff.mp h2'
    obtain ⟨mHz', _, hu2, hd2, hmHz', rfl⟩ := sep_iff.mp hTZ'
    refine sep_iff.mpr ⟨mTZ', mF2, hu1, hd1, ⟨?_, sep_iff.mpr ⟨mHz', mP, hu2, hd2, ?_, hPers⟩⟩, rfl⟩
    · intro q; by_cases hqp : q = p
      · subst hqp; right
        rcases hdisj q with hnone | hpn
        · rw [hp] at hnone; cases hnone
        · exact hpn
      · rw [hDecEq, LkHeapMap.insert, ite_eq_right hqp]; exact hdisj q
    · refine ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hndQ, ?_, ?_, hdomQ, hdl, hdlc,
        hlo, hdc0, hdcP, ?_, ?_, hmHz'⟩
      · intro q; exact Or.inr rfl
      · intro q; rw [hDecEq]; by_cases hqp : q = p
        · subst hqp; simp [LkHeapMap.insert, hmem]
        · simp [LkHeapMap.insert, hqp, hdom q]
      · intro q oq hq; rcases hq with hq | hq
        · rw [hDecEq] at hq; by_cases hqp : q = p
          · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
            have w := hwf q eo (Or.inl hp)
            have hpayWf : eo.pay.Wf { eo.hdr with rc := (lkDecRc1 eo.hdr).rc } eo.cap := by
              cases hp' : eo.pay <;> rw [hp'] at w <;> exact w.2.2.2.2.2.1
            exact ⟨w.1, w.2.1, w.2.2.1, hrc', w.2.2.2.2.1, hpayWf, w.2.2.2.2.2.2⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q oq (Or.inl hq)
        · cases hq
      · intro q; rw [hliveIff q]
        constructor <;> rintro (hA | hB | hC | ⟨r, or_, lcap, hr, hmp⟩)
        · exact Or.inl hA
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inl hC))
        · refine Or.inr (Or.inr (Or.inr ?_))
          rcases hr with hr | hr
          · by_cases hrp : r = p
            · subst hrp; rw [hp] at hr; cases hr
              exact ⟨r, { eo with hdr := { eo.hdr with rc := (lkDecRc1 eo.hdr).rc } }, lcap,
                Or.inl (by rw [hDecEq]; simp [LkHeapMap.insert]), hmp⟩
            · exact ⟨r, or_, lcap, Or.inl (by rw [hDecEq]; simp [LkHeapMap.insert, hrp, hr]), hmp⟩
          · cases hr
        · exact Or.inl hA
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inl hC))
        · refine Or.inr (Or.inr (Or.inr ?_))
          rcases hr with hr | hr
          · rw [hDecEq] at hr; by_cases hrp : r = p
            · subst hrp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hr; subst hr
              exact ⟨r, eo, lcap, Or.inl hp, hmp⟩
            · simp only [LkHeapMap.insert, hrp, ↓reduceIte] at hr
              exact ⟨r, or_, lcap, Or.inl hr, hmp⟩
          · cases hr
  · -- `LkHasDelCap rt k m → LkHasDelCap rt k mw`: `lkRtMetaMem rt rm` is unchanged!
    intro k ⟨cap0, hld0, hle0⟩
    have hrmPre : ∃ R, (lkRtMetaMem rt rm ⋆ R) m := by
      have t : (((Ppre ⋆ lkHeapObjsMem H_heap addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mP) ⋆
          Eq mF2) m :=
        sep_iff.mpr ⟨mTZ, mF2, huTZ, hdTZ, sep_iff.mpr ⟨mHz, mP, huZ, hdZ, hmHz, rfl⟩, rfl⟩
      dsimp only [Ppre] at t; sep_pick t
    have hrmPost : ∃ R, (lkRtMetaMem rt rm ⋆ R) mw := by
      dsimp only [Ppre] at h2'; sep_pick h2'
    obtain ⟨Ra, hra⟩ := hrmPre; obtain ⟨Rb, hrb⟩ := hrmPost
    have hCapPre : UpCell64 m (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) := by
      dsimp only [lkRtMetaMem] at hra
      rw [sep_assoc, sep_assoc, sep_assoc,
        sep_comm (cell64 (rt + 1552#64) rm.delStack ⋆
          cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen)), sep_assoc] at hra
      exact ⟨_, hra⟩
    have hCapPost : UpCell64 mw (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) := by
      dsimp only [lkRtMetaMem] at hrb
      rw [sep_assoc, sep_assoc, sep_assoc,
        sep_comm (cell64 (rt + 1552#64) rm.delStack ⋆
          cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen)), sep_assoc] at hrb
      exact ⟨_, hrb⟩
    obtain ⟨R1, h1⟩ := hCapPre; obtain ⟨R2, h2⟩ := hCapPost
    have hEqC : cap0 = BitVec.ofNat 64 rm.delCap :=
      Option.some.inj (hld0.symm.trans (loadVal_cell64 h1))
    exact ⟨BitVec.ofNat 64 rm.delCap, loadVal_cell64 h2, hEqC ▸ hle0⟩

/-- Unified non-last-ref `lk_dec` step: for ANY object `p` in `H` with `lkRcIsLastRef o.hdr.rc =
false` (covering BOTH sticky-drop objects and shared `rc ≥ 2` objects), `lkDecCoreSpec (rt, p, ())`
transitions via `lkDecNonFreeSpec` updating ONLY `p`'s header to `lkDecRc1 o.hdr`! -/
theorem lkDecCoreSpec_nonLastRef_step {rt p : BitVec 64} {H : LkHeapMap} {o : LkHeapObj}
    {P : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (ho : H p = some o) (hnl : lkRcIsLastRef o.hdr.rc = false)
    (hcore : (LkLiveHeapInvCore rt H ⋆ P) m)
    (hDec : lkDecCoreSpec (rt, p, ()) m Q (fun _ _ _ _ => False)) :
    lkDecCoreSpec (rt, p, ()) m
      (fun r m' =>
        Q r m' ∧ r = (0#32, ()) ∧
        (LkLiveHeapInvCore rt (H.insert p { o with hdr := lkDecRc1 o.hdr }) ⋆ P) m' ∧
        (lkRcIsStickyDrop o.hdr.rc = true → m' = m) ∧
        ∃ mR, (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ Eq mR) m ∧
          (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 o.hdr) ⋆ Eq mR) m')
      (fun _ _ _ _ => False) := by
  have hinv : LkLiveHeapInv rt H m := ⟨P, hcore⟩
  have hwfP := lkLiveHeapInv_wf hinv p o ho
  have hbad : ¬ (p = 0#64 ∨ isTaggedScalar p = true) := fun h => by
    rcases h with h0 | hs
    · exact hwfP.1 h0
    · rw [hwfP.2] at hs; cases hs
  obtain ⟨Fobj, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
  have hHdrUp : UpHdrAt m p o.hdr := by
    dsimp only [LkHeapObj.atPtr] at hobj; rw [sep_assoc] at hobj; exact ⟨_, hobj⟩
  obtain ⟨R0, hR0⟩ := hHdrUp
  obtain ⟨mR, hmR, _⟩ := sep_tighten_r hR0
  have hQstep : ∀ m', (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 o.hdr) ⋆ Eq mR) m' →
      Q (0#32, ()) m' := by
    intro m' hm'
    rcases hDec with (hSpec | hUnc) | hNf
    · rcases hSpec with ⟨H_heap, H_persist, F2, htz, hbr⟩
      obtain ⟨mF2, htzT, hF2⟩ := sep_tighten_r htz
      rcases hbr with ⟨po, hpo, hq0⟩ | ⟨hcond, hcont⟩ | ⟨eo2, _, _, hhp, hlr, _⟩
      · -- `H_persist p = some po` has `po.hdr.rc = 0`, contradicting `o.hdr.rc ≠ 0`!
        obtain ⟨_, _, _, _, ⟨_, hZ⟩, _⟩ := sep_iff.mp htz
        obtain ⟨_, _, _, _, _, ⟨pAddrs, _, hdomP, hwfP', hmP⟩⟩ := sep_iff.mp hZ
        have hrc0 : po.hdr.rc = 0#32 := (hwfP' p po hpo).2.2
        have hrcNe : o.hdr.rc ≠ 0#32 := by
          obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwfC, _⟩, _⟩ := sep_iff.mp hcore
          exact (hwfC p o ho).2.2.2.1
        have hpoUp : UpHdrAt m p po.hdr := by
          have aux : ∀ {ps : List (BitVec 64)} {m0 : Mem 64},
              p ∈ ps → lkPersistObjsMem H_persist ps m0 → ∃ R, (po.atPtr p ⋆ R) m0 := by
            intro ps; induction ps with
            | nil => intro _ hm; cases hm
            | cons a as ih =>
              intro m0 hm hpm; dsimp only [lkPersistObjsMem] at hpm
              rcases List.mem_cons.mp hm with rfl | hm'
              · rw [hpo] at hpm; exact ⟨_, hpm⟩
              · obtain ⟨ma, mb, hu, hd, _, hmb⟩ := sep_iff.mp hpm
                obtain ⟨R, hR⟩ := ih hm' hmb
                have t : (Eq ma ⋆ (po.atPtr p ⋆ R)) m0 := sep_iff.mpr ⟨ma, mb, hu, hd, rfl, hR⟩
                rw [← sep_assoc, sep_comm (Eq ma), sep_assoc] at t; exact ⟨_, t⟩
          obtain ⟨mTZ, mF2', hu1, hd1, ⟨_, hZ'⟩, _⟩ := sep_iff.mp htz
          obtain ⟨mHz, mP', hu2, hd2, _, ⟨pA, _, hdp, _, hpm⟩⟩ := sep_iff.mp hZ'
          obtain ⟨Rp, hRp⟩ := aux ((hdp p).mp ⟨po, hpo⟩) hpm
          dsimp only [LkPersistObj.atPtr] at hRp
          rw [sep_assoc, sep_assoc] at hRp
          have t : ((Eq mHz ⋆ (LeanObjHdr.bytesRep.atPtr p po.hdr ⋆ _)) ⋆ Eq mF2') m :=
            sep_iff.mpr ⟨mTZ, mF2', hu1, hd1, sep_iff.mpr ⟨mHz, mP', hu2, hd2, rfl, hRp⟩, rfl⟩
          sep_pick t
        have := upHdrAt_det ⟨R0, hR0⟩ hpoUp; rw [this, hrc0] at hrcNe; exact absurd rfl hrcNe
      · rcases hcond with h0 | hs | ⟨eo2, hhp, _⟩
        · exact absurd (Or.inl h0) hbad
        · exact absurd (Or.inr hs) hbad
        · have heo2 : eo2.hdr = o.hdr := by
            obtain ⟨mTZ, mF2', hu1, hd1, ⟨_, hZ'⟩, _⟩ := sep_iff.mp htz
            obtain ⟨mHz, mP', hu2, hd2, hHz, _⟩ := sep_iff.mp hZ'
            rcases hHz with ⟨regs, live, rm, addrs, dsR, dsC, _, _, _, hdom, _, _, _, _, _, _, _, _,
              hmHz⟩
            have hobj2 : ∃ R, (eo2.atPtr p ⋆ R) m := by
              have aux : ∀ {as : List (BitVec 64)} {m0 : Mem 64},
                  p ∈ as → lkHeapObjsMem H_heap as m0 → ∃ R, (eo2.atPtr p ⋆ R) m0 := by
                intro as; induction as with
                | nil => intro _ hm; cases hm
                | cons a as ih =>
                  intro m0 hm hpm; dsimp only [lkHeapObjsMem] at hpm
                  rcases List.mem_cons.mp hm with rfl | hm'
                  · rw [hhp] at hpm; exact ⟨_, hpm⟩
                  · obtain ⟨ma, mb, hu, hd, _, hmb⟩ := sep_iff.mp hpm
                    obtain ⟨R, hR⟩ := ih hm' hmb
                    have t : (Eq ma ⋆ (eo2.atPtr p ⋆ R)) m0 :=
                      sep_iff.mpr ⟨ma, mb, hu, hd, rfl, hR⟩
                    rw [← sep_assoc, sep_comm (Eq ma), sep_assoc] at t; exact ⟨_, t⟩
              obtain ⟨mL, mQ, huQ, hdQ, hL, _⟩ := sep_iff.mp hmHz
              obtain ⟨mP0, mO0, huO, hdO, _, hO0⟩ := sep_iff.mp hL
              obtain ⟨Ro, hRo⟩ := aux ((hdom p).mp ⟨eo2, hhp⟩) hO0
              have t : (((((Eq mP0 ⋆ (eo2.atPtr p ⋆ Ro)) ⋆ Eq mQ) ⋆ Eq mP') ⋆ Eq mF2')) m :=
                sep_iff.mpr ⟨mTZ, mF2', hu1, hd1,
                  sep_iff.mpr ⟨mHz, mP', hu2, hd2,
                    sep_iff.mpr ⟨mL, mQ, huQ, hdQ,
                      sep_iff.mpr ⟨mP0, mO0, huO, hdO, rfl, hRo⟩, rfl⟩, rfl⟩, rfl⟩
              sep_pick t
            obtain ⟨R2, hR2⟩ := hobj2
            dsimp only [LkHeapObj.atPtr] at hR2
            exact upHdrAt_det (by sep_pick hR2) ⟨R0, hR0⟩
          have hmR' : (LeanObjHdr.bytesRep.atPtr p eo2.hdr ⋆ Eq mR) m := heo2 ▸ hmR
          have hm'' : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 eo2.hdr) ⋆ Eq mR) m' := heo2 ▸ hm'
          obtain ⟨htz', hdel'⟩ := lkTwoZoneInv_decSharedAt_hdr hhp htzT hmR' hm''
          have htzF2 : (LkTwoZoneInv rt (H_heap.decSharedAt p) H_persist ⋆ F2) m' := by
            obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp htz'
            exact sep_iff.mpr ⟨ma, mF2, hu, hd, ha, hF2⟩
          exact hcont m' hdel' htzF2
      · -- Branch 3 impossible because `eo2.hdr = o.hdr` and `lkRcIsLastRef o.hdr.rc = false`!
        have heo2 : eo2.hdr = o.hdr := by
          obtain ⟨mTZ, mF2', hu1, hd1, ⟨_, hZ'⟩, _⟩ := sep_iff.mp htz
          obtain ⟨mHz, mP', hu2, hd2, hHz, _⟩ := sep_iff.mp hZ'
          rcases hHz with ⟨regs, live, rm, addrs, dsR, dsC, _, _, _, hdom, _, _, _, _, _, _, _, _,
            hmHz⟩
          have aux : ∀ {as : List (BitVec 64)} {m0 : Mem 64},
              p ∈ as → lkHeapObjsMem H_heap as m0 → ∃ R, (eo2.atPtr p ⋆ R) m0 := by
            intro as; induction as with
            | nil => intro _ hm; cases hm
            | cons a as ih =>
              intro m0 hm hpm; dsimp only [lkHeapObjsMem] at hpm
              rcases List.mem_cons.mp hm with rfl | hm'
              · rw [hhp] at hpm; exact ⟨_, hpm⟩
              · obtain ⟨ma, mb, hu, hd, _, hmb⟩ := sep_iff.mp hpm
                obtain ⟨R, hR⟩ := ih hm' hmb
                have t : (Eq ma ⋆ (eo2.atPtr p ⋆ R)) m0 := sep_iff.mpr ⟨ma, mb, hu, hd, rfl, hR⟩
                rw [← sep_assoc, sep_comm (Eq ma), sep_assoc] at t; exact ⟨_, t⟩
          obtain ⟨mL, mQ, huQ, hdQ, hL, _⟩ := sep_iff.mp hmHz
          obtain ⟨mP0, mO0, huO, hdO, _, hO0⟩ := sep_iff.mp hL
          obtain ⟨Ro, hRo⟩ := aux ((hdom p).mp ⟨eo2, hhp⟩) hO0
          have t : (((((Eq mP0 ⋆ (eo2.atPtr p ⋆ Ro)) ⋆ Eq mQ) ⋆ Eq mP') ⋆ Eq mF2')) m :=
            sep_iff.mpr ⟨mTZ, mF2', hu1, hd1,
              sep_iff.mpr ⟨mHz, mP', hu2, hd2,
                sep_iff.mpr ⟨mL, mQ, huQ, hdQ,
                  sep_iff.mpr ⟨mP0, mO0, huO, hdO, rfl, hRo⟩, rfl⟩, rfl⟩, rfl⟩
          have h2 : ∃ R, (eo2.atPtr p ⋆ R) m := by sep_pick t
          obtain ⟨R2, hR2⟩ := h2; dsimp only [LkHeapObj.atPtr] at hR2
          exact upHdrAt_det (by sep_pick hR2) ⟨R0, hR0⟩
        rw [heo2, hnl] at hlr; cases hlr
    · rcases hUnc with ⟨H_heap, H_persist, F2, htz, hbr⟩
      obtain ⟨mF2, htzT, hF2⟩ := sep_tighten_r htz
      rcases hbr with ⟨po, hpo, hq0⟩ | ⟨hcond, hcont⟩ | ⟨eo2, _, _, hhp, hlr, _⟩
      · obtain ⟨_, _, _, _, ⟨_, hZ⟩, _⟩ := sep_iff.mp htz
        obtain ⟨_, _, _, _, _, ⟨pAddrs, _, hdomP, hwfP', hmP⟩⟩ := sep_iff.mp hZ
        have hrc0 : po.hdr.rc = 0#32 := (hwfP' p po hpo).2.2
        have hrcNe : o.hdr.rc ≠ 0#32 := by
          obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwfC, _⟩, _⟩ := sep_iff.mp hcore
          exact (hwfC p o ho).2.2.2.1
        have hpoUp : UpHdrAt m p po.hdr := by
          have aux : ∀ {ps : List (BitVec 64)} {m0 : Mem 64},
              p ∈ ps → lkPersistObjsMem H_persist ps m0 → ∃ R, (po.atPtr p ⋆ R) m0 := by
            intro ps; induction ps with
            | nil => intro _ hm; cases hm
            | cons a as ih =>
              intro m0 hm hpm; dsimp only [lkPersistObjsMem] at hpm
              rcases List.mem_cons.mp hm with rfl | hm'
              · rw [hpo] at hpm; exact ⟨_, hpm⟩
              · obtain ⟨ma, mb, hu, hd, _, hmb⟩ := sep_iff.mp hpm
                obtain ⟨R, hR⟩ := ih hm' hmb
                have t : (Eq ma ⋆ (po.atPtr p ⋆ R)) m0 := sep_iff.mpr ⟨ma, mb, hu, hd, rfl, hR⟩
                rw [← sep_assoc, sep_comm (Eq ma), sep_assoc] at t; exact ⟨_, t⟩
          obtain ⟨mTZ, mF2', hu1, hd1, ⟨_, hZ'⟩, _⟩ := sep_iff.mp htz
          obtain ⟨mHz, mP', hu2, hd2, _, ⟨pA, _, hdp, _, hpm⟩⟩ := sep_iff.mp hZ'
          obtain ⟨Rp, hRp⟩ := aux ((hdp p).mp ⟨po, hpo⟩) hpm
          dsimp only [LkPersistObj.atPtr] at hRp
          rw [sep_assoc, sep_assoc] at hRp
          have t : ((Eq mHz ⋆ (LeanObjHdr.bytesRep.atPtr p po.hdr ⋆ _)) ⋆ Eq mF2') m :=
            sep_iff.mpr ⟨mTZ, mF2', hu1, hd1, sep_iff.mpr ⟨mHz, mP', hu2, hd2, rfl, hRp⟩, rfl⟩
          sep_pick t
        have := upHdrAt_det ⟨R0, hR0⟩ hpoUp; rw [this, hrc0] at hrcNe; exact absurd rfl hrcNe
      · rcases hcond with h0 | hs | ⟨eo2, hhp, _⟩
        · exact absurd (Or.inl h0) hbad
        · exact absurd (Or.inr hs) hbad
        · have heo2 : eo2.hdr = o.hdr := by
            obtain ⟨mTZ, mF2', hu1, hd1, ⟨_, hZ'⟩, _⟩ := sep_iff.mp htz
            obtain ⟨mHz, mP', hu2, hd2, hHz, _⟩ := sep_iff.mp hZ'
            rcases hHz with ⟨regs, live, rm, addrs, dsR, dsC, _, _, _, hdom, _, _, _, _, _, _, _, _,
              hmHz⟩
            have aux : ∀ {as : List (BitVec 64)} {m0 : Mem 64},
                p ∈ as → lkHeapObjsMem H_heap as m0 → ∃ R, (eo2.atPtr p ⋆ R) m0 := by
              intro as; induction as with
              | nil => intro _ hm; cases hm
              | cons a as ih =>
                intro m0 hm hpm; dsimp only [lkHeapObjsMem] at hpm
                rcases List.mem_cons.mp hm with rfl | hm'
                · rw [hhp] at hpm; exact ⟨_, hpm⟩
                · obtain ⟨ma, mb, hu, hd, _, hmb⟩ := sep_iff.mp hpm
                  obtain ⟨R, hR⟩ := ih hm' hmb
                  have t : (Eq ma ⋆ (eo2.atPtr p ⋆ R)) m0 := sep_iff.mpr ⟨ma, mb, hu, hd, rfl, hR⟩
                  rw [← sep_assoc, sep_comm (Eq ma), sep_assoc] at t; exact ⟨_, t⟩
            obtain ⟨mL, mQ, huQ, hdQ, hL, _⟩ := sep_iff.mp hmHz
            obtain ⟨mP0, mO0, huO, hdO, _, hO0⟩ := sep_iff.mp hL
            obtain ⟨Ro, hRo⟩ := aux ((hdom p).mp ⟨eo2, hhp⟩) hO0
            have t : (((((Eq mP0 ⋆ (eo2.atPtr p ⋆ Ro)) ⋆ Eq mQ) ⋆ Eq mP') ⋆ Eq mF2')) m :=
              sep_iff.mpr ⟨mTZ, mF2', hu1, hd1,
                sep_iff.mpr ⟨mHz, mP', hu2, hd2,
                  sep_iff.mpr ⟨mL, mQ, huQ, hdQ,
                    sep_iff.mpr ⟨mP0, mO0, huO, hdO, rfl, hRo⟩, rfl⟩, rfl⟩, rfl⟩
            have h2 : ∃ R, (eo2.atPtr p ⋆ R) m := by sep_pick t
            obtain ⟨R2, hR2⟩ := h2; dsimp only [LkHeapObj.atPtr] at hR2
            exact upHdrAt_det (by sep_pick hR2) ⟨R0, hR0⟩
          have hmR' : (LeanObjHdr.bytesRep.atPtr p eo2.hdr ⋆ Eq mR) m := heo2 ▸ hmR
          have hm'' : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 eo2.hdr) ⋆ Eq mR) m' := heo2 ▸ hm'
          obtain ⟨htz', _⟩ := lkTwoZoneInv_decSharedAt_hdr hhp htzT hmR' hm''
          have htzF2 : (LkTwoZoneInv rt (H_heap.decSharedAt p) H_persist ⋆ F2) m' := by
            obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp htz'
            exact sep_iff.mpr ⟨ma, mF2, hu, hd, ha, hF2⟩
          exact hcont m' htzF2
      · have heo2 : eo2.hdr = o.hdr := by
          obtain ⟨mTZ, mF2', hu1, hd1, ⟨_, hZ'⟩, _⟩ := sep_iff.mp htz
          obtain ⟨mHz, mP', hu2, hd2, hHz, _⟩ := sep_iff.mp hZ'
          rcases hHz with ⟨regs, live, rm, addrs, dsR, dsC, _, _, _, hdom, _, _, _, _, _, _, _, _,
            hmHz⟩
          have aux : ∀ {as : List (BitVec 64)} {m0 : Mem 64},
              p ∈ as → lkHeapObjsMem H_heap as m0 → ∃ R, (eo2.atPtr p ⋆ R) m0 := by
            intro as; induction as with
            | nil => intro _ hm; cases hm
            | cons a as ih =>
              intro m0 hm hpm; dsimp only [lkHeapObjsMem] at hpm
              rcases List.mem_cons.mp hm with rfl | hm'
              · rw [hhp] at hpm; exact ⟨_, hpm⟩
              · obtain ⟨ma, mb, hu, hd, _, hmb⟩ := sep_iff.mp hpm
                obtain ⟨R, hR⟩ := ih hm' hmb
                have t : (Eq ma ⋆ (eo2.atPtr p ⋆ R)) m0 := sep_iff.mpr ⟨ma, mb, hu, hd, rfl, hR⟩
                rw [← sep_assoc, sep_comm (Eq ma), sep_assoc] at t; exact ⟨_, t⟩
          obtain ⟨mL, mQ, huQ, hdQ, hL, _⟩ := sep_iff.mp hmHz
          obtain ⟨mP0, mO0, huO, hdO, _, hO0⟩ := sep_iff.mp hL
          obtain ⟨Ro, hRo⟩ := aux ((hdom p).mp ⟨eo2, hhp⟩) hO0
          have t : (((((Eq mP0 ⋆ (eo2.atPtr p ⋆ Ro)) ⋆ Eq mQ) ⋆ Eq mP') ⋆ Eq mF2')) m :=
            sep_iff.mpr ⟨mTZ, mF2', hu1, hd1,
              sep_iff.mpr ⟨mHz, mP', hu2, hd2,
                sep_iff.mpr ⟨mL, mQ, huQ, hdQ,
                  sep_iff.mpr ⟨mP0, mO0, huO, hdO, rfl, hRo⟩, rfl⟩, rfl⟩, rfl⟩
          have h2 : ∃ R, (eo2.atPtr p ⋆ R) m := by sep_pick t
          obtain ⟨R2, hR2⟩ := h2; dsimp only [LkHeapObj.atPtr] at hR2
          exact upHdrAt_det (by sep_pick hR2) ⟨R0, hR0⟩
        rw [heo2, hnl] at hlr; cases hlr
    · dsimp only [lkDecNonFreeSpec] at hNf
      rw [ite_eq_right hbad] at hNf
      rcases hNf with ⟨hdr2, R2, _, hm2, hk2⟩
      have heqH : hdr2 = o.hdr := upHdrAt_det ⟨R2, hm2⟩ ⟨R0, hR0⟩; subst heqH
      have h1 : (R2 ⋆ LeanObjHdr.bytesRep.atPtr p o.hdr) m := by rwa [sep_comm] at hm2
      have h2 := sep_hdr_replace h1 hmR hm'
      exact hk2 m' (by rwa [sep_comm] at h2)
  -- Re-enter `lkDecCoreSpec` via `Or.inr` (`lkDecNonFreeSpec`) with `hdr := o.hdr, R := Eq mR`!
  refine Or.inr ?_
  dsimp only [lkDecNonFreeSpec]
  rw [ite_eq_right hbad]
  refine ⟨o.hdr, Eq mR, hnl, hmR, fun m' hm' => ?_⟩
  have hrcNe : (lkDecRc1 o.hdr).rc ≠ 0#32 := by
    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwfC, _⟩, _⟩ := sep_iff.mp hcore
    exact lkDecRc1_never_zero (hwfC p o ho).2.2.2.1
  have hhdrEq : lkDecRc1 o.hdr = { o.hdr with rc := (lkDecRc1 o.hdr).rc } := by
    unfold lkDecRc1; split
    · rfl
    · split <;> rfl
  have hm'' : (LeanObjHdr.bytesRep.atPtr p { o.hdr with rc := (lkDecRc1 o.hdr).rc } ⋆ Eq mR) m' :=
    hhdrEq ▸ hm'
  have hcore' := lkLiveHeapInvCore_update_rc ho hrcNe hcore hmR hm''
  rw [← hhdrEq] at hcore'
  refine ⟨hQstep m' hm', rfl, hcore', ?_, ⟨mR, hmR, hm'⟩⟩
  intro hst
  rw [lkRcIsStickyDrop_decRc1_eq hst] at hm'
  obtain ⟨mA, _, hu1, _, hA1, rfl⟩ := sep_iff.mp hmR
  obtain ⟨mB, _, hu2, _, hB2, rfl⟩ := sep_iff.mp hm'
  have heqAB : mA = mB := hA1.symm.trans hB2
  rw [← hu1, ← hu2, heqAB]

/-- Sticky-drop specialization of `lkDecCoreSpec_nonLastRef_step`: proves `m' = m` identically! -/
theorem lkDecCoreSpec_sticky_noop {rt p : BitVec 64} {H : LkHeapMap} {o : LkHeapObj}
    {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (ho : H p = some o) (hst : lkRcIsStickyDrop o.hdr.rc = true)
    (hDec : lkDecCoreSpec (rt, p, ()) m Q (fun _ _ _ _ => False)) :
    lkDecCoreSpec (rt, p, ()) m (fun r m' => Q r m' ∧ m' = m) (fun _ _ _ _ => False) := by
  obtain ⟨F, hcore⟩ := hinv
  have h := lkDecCoreSpec_nonLastRef_step ho (lkRcIsStickyDrop_not_lastRef hst) hcore hDec
  exact lkDecCoreSpec_mono _ _ _ _ _ _ h fun r m' ⟨hq, _, _, hmeq, _⟩ => ⟨hq, hmeq hst⟩

/-- Preserving `univAddDeclDenEnvCore` across any `MultiHeapInv` same-`live` transition
(`SameRegionsGeom`, unchanged `live` and unchanged complement `Eq mR`). -/
theorem univAddDeclDenEnvCore_same_live {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {pinned : LkHeapMap → Prop} {qg : Bool} {lkenv : LkEnv}
    {regs regs' : List RegionEntry} {live : AllocMap} {mR m m' : Mem 64}
    (hEnv : univAddDeclDenEnvCore rt addrs opsPtr pinned qg m envPtr lkenv)
    (hm : (MultiHeapInv rt regs live ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' live ⋆ Eq mR) m') :
    univAddDeclDenEnvCore rt addrs opsPtr pinned qg m' envPtr lkenv := by
  rcases hEnv with ⟨H, regs0, live0, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi,
    tl, slots, entAlloc, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd,
    hcmp, hun0, hopsNi, henvNi, hdelL, hentNi, hqg, hmem⟩
  let Ptail := (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
    (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
     (if cap = 0#64 then emp
      else lkEnvSlots es slots ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F
  have h1 : (MultiHeapInv rt regs0 live0 ⋆ Ptail) m := by
    have e : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F) =
      (MultiHeapInv rt regs0 live0 ⋆ Ptail) := by dsimp only [Ptail]; ac_rfl
    exact e ▸ hmem
  obtain ⟨mR0, hmR0, hP0⟩ := sep_tighten_r h1
  obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hmR0 hm
  obtain ⟨mMH', _, hu', hd', hMH', rfl⟩ := sep_iff.mp hm'
  have h2 : (MultiHeapInv rt regs' live0 ⋆ Ptail) m' :=
    sep_iff.mpr ⟨mMH', mR0, hu', hd', hMH', hP0⟩
  have hmem' : ((MultiHeapInv rt regs' live0 ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
      F) m' := by
    have e : (MultiHeapInv rt regs' live0 ⋆ Ptail) =
      ((MultiHeapInv rt regs' live0 ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
       F) := by dsimp only [Ptail]; ac_rfl
    exact e ▸ h2
  exact ⟨H, regs', live0, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
    slots, entAlloc, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd,
    hcmp, hun0, hopsNi, henvNi, hdelL, hentNi, hqg, hmem'⟩

theorem univAddDeclDenEnv_same_live {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {pinned : LkHeapMap → Prop} {lkenv : LkEnv}
    {regs regs' : List RegionEntry} {live : AllocMap} {mR m m' : Mem 64}
    (hEnv : univAddDeclDenEnv rt addrs opsPtr pinned m envPtr lkenv)
    (hm : (MultiHeapInv rt regs live ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' live ⋆ Eq mR) m') :
    univAddDeclDenEnv rt addrs opsPtr pinned m' envPtr lkenv :=
  univAddDeclDenEnvCore_same_live hEnv hm hm'

theorem stickyHeapOf_same_live {rt opsPtr : BitVec 64} {H : LkHeapMap}
    {regs regs' : List RegionEntry} {live : AllocMap} {mR m m' : Mem 64}
    (hH : stickyHeapOf rt opsPtr m H)
    (hm : (MultiHeapInv rt regs live ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' live ⋆ Eq mR) m') :
    stickyHeapOf rt opsPtr m' H := by
  rcases hH with ⟨hst, errBuf, F, hsep⟩
  have h1 : (LkLiveHeapInvCore rt H ⋆ (cell (t := i32) (opsPtr + 48#64) errBuf ⋆ F)) m := by
    rwa [sep_assoc] at hsep
  have h2 := lkLiveHeapInvCore_same_live h1 hm hm'
  rw [← sep_assoc] at h2
  exact ⟨hst, errBuf, F, h2⟩

private theorem lkEnvSlots_getElem_cells :
    ∀ (slots : List LkEnvSlot) (base : BitVec 64) (F : Mem 64 → Prop) (m : Mem 64),
      (lkEnvSlots base slots ⋆ F) m →
      ∀ (i : Nat) (hi : i < slots.length),
        let p := base + BitVec.ofNat 64 (i * 32)
        UpCell64 m p slots[i].name ∧ UpCell64 m (p + 8#64) slots[i].hash ∧
        UpCell64 m (p + 16#64) slots[i].cinfo ∧ UpCell64 m (p + 24#64) slots[i].state
  | [], _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | s :: ss, base, F, m, hm, i, hi => by
    dsimp only [lkEnvSlots] at hm; rw [sep_assoc] at hm
    cases i with
    | zero =>
      dsimp only [LkEnvSlot.atPtr] at hm
      simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero]
      exact ⟨by sep_pick hm, by sep_pick hm, by sep_pick hm, by sep_pick hm⟩
    | succ k =>
      rw [sep_comm (s.atPtr base), sep_assoc] at hm
      have ih := lkEnvSlots_getElem_cells ss (base + 32#64) (F ⋆ s.atPtr base) m hm k
        (Nat.lt_of_succ_lt_succ hi)
      have haddr : base + 32#64 + BitVec.ofNat 64 (k * 32) =
          base + BitVec.ofNat 64 ((k + 1) * 32) := by
        rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
          ← BitVec.ofNat_add]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; omega
      simpa [haddr] using ih

private theorem lkEnvSlots_det {base : BitVec 64} {s1 s2 : List LkEnvSlot}
    {F1 F2 : Mem 64 → Prop} {m : Mem 64} (hlen : s1.length = s2.length)
    (h1 : (lkEnvSlots base s1 ⋆ F1) m) (h2 : (lkEnvSlots base s2 ⋆ F2) m) : s1 = s2 := by
  apply List.ext_getElem hlen; intro i h1i h2i
  have g1 := lkEnvSlots_getElem_cells s1 base F1 m h1 i h1i
  have g2 := lkEnvSlots_getElem_cells s2 base F2 m h2 i h2i
  cases hs1 : s1[i] with | mk n1 h1' c1 st1 =>
  cases hs2 : s2[i] with | mk n2 h2' c2 st2 =>
  rw [hs1] at g1; rw [hs2] at g2; dsimp only at g1 g2
  rw [upCell64_det g1.1 g2.1, upCell64_det g1.2.1 g2.2.1,
    upCell64_det g1.2.2.1 g2.2.2.1, upCell64_det g1.2.2.2 g2.2.2.2]

private theorem lkEnvFullMem_det {p es1 cap1 len1 tombs1 ver1 up1 gen1
    es2 cap2 len2 tombs2 ver2 up2 gen2 : BitVec 64} {qi1 tl1 qi2 tl2 : BitVec 32}
    {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (lkEnvFullMem p es1 cap1 len1 tombs1 qi1 tl1 ver1 up1 gen1 ⋆ F1) m)
    (h2 : (lkEnvFullMem p es2 cap2 len2 tombs2 qi2 tl2 ver2 up2 gen2 ⋆ F2) m) :
    es1 = es2 ∧ cap1 = cap2 ∧ len1 = len2 ∧ tombs1 = tombs2 ∧ qi1 = qi2 ∧ tl1 = tl2 ∧
    ver1 = ver2 ∧ up1 = up2 ∧ gen1 = gen2 := by
  dsimp only [lkEnvFullMem, lkEnvStructMem] at h1 h2
  exact ⟨upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell32_det (by sep_pick h1) (by sep_pick h2),
    upCell32_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2)⟩

private theorem mem_in_lkEnvSlots_reg {base : BitVec 64} {slots : List LkEnvSlot}
    {alloc : Nat} {m : Mem 64}
    (hle : slots.length * 32 ≤ alloc)
    (hm : (lkEnvSlots base slots ⋆
      region (base + BitVec.ofNat 64 (slots.length * 32)) (alloc - slots.length * 32)) m)
    {i : Nat} (hi : i < alloc) : base + BitVec.ofNat 64 i ∈ m := by
  have hD := hasFixedDom_sep (hasFixedDom_lkEnvSlots base slots)
    (hasFixedDom_region (base + BitVec.ofNat 64 (slots.length * 32)) (alloc - slots.length * 32))
    m hm (base + BitVec.ofNat 64 i)
  rw [hD]
  by_cases hlt : i < slots.length * 32
  · left
    refine ⟨i / 32, by omega, ?_⟩
    have hq : i = (i / 32) * 32 + i % 32 := by omega
    have hr : i % 32 < 32 := Nat.mod_lt _ (by decide)
    by_cases r1 : i % 32 < 8
    · left; left; left; refine ⟨i % 32, r1, ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hq]
    · by_cases r2 : i % 32 < 16
      · left; left; right; refine ⟨i % 32 - 8, by omega, ?_⟩
        rw [BitVec.add_assoc, BitVec.add_assoc,
          show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          show (i / 32) * 32 + (8 + (i % 32 - 8)) = i by omega]
      · by_cases r3 : i % 32 < 24
        · left; right; refine ⟨i % 32 - 16, by omega, ?_⟩
          rw [BitVec.add_assoc, BitVec.add_assoc,
            show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
            ← BitVec.ofNat_add, ← BitVec.ofNat_add,
            show (i / 32) * 32 + (16 + (i % 32 - 16)) = i by omega]
        · right; refine ⟨i % 32 - 24, by omega, ?_⟩
          rw [BitVec.add_assoc, BitVec.add_assoc,
            show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
            ← BitVec.ofNat_add, ← BitVec.ofNat_add,
            show (i / 32) * 32 + (24 + (i % 32 - 24)) = i by omega]
  · right; refine ⟨i - slots.length * 32, by omega, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show slots.length * 32 + (i - slots.length * 32) = i by omega]

private theorem mem_in_lkAddDeclTcOpsMem {ops : BitVec 64} {addrs : LkTcCallbackAddrs}
    {errBuf pad : BitVec 32} {m : Mem 64}
    (hm : lkAddDeclTcOpsMem ops addrs.checkFn addrs.ensureSortFn addrs.isPropFn addrs.isDefEqFn
      addrs.addIndFn addrs.tcCtx errBuf pad m)
    {j : Nat} (hj : j < 56) : ops + BitVec.ofNat 64 j ∈ m := by
  dsimp only [lkAddDeclTcOpsMem] at hm
  have hD := hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
    (hasFixedDom_sep (hasFixedDom_sep
      (hasFixedDom_cell64 ops addrs.checkFn) (hasFixedDom_cell64 (ops + 8#64) addrs.ensureSortFn))
      (hasFixedDom_cell64 (ops + 16#64) addrs.isPropFn))
      (hasFixedDom_cell64 (ops + 24#64) addrs.isDefEqFn))
      (hasFixedDom_cell64 (ops + 32#64) addrs.addIndFn))
      (hasFixedDom_cell64 (ops + 40#64) addrs.tcCtx))
      (hasFixedDom_cell (t := i32) (ops + 48#64) errBuf))
      (hasFixedDom_cell (t := i32) (ops + 52#64) pad) m hm (ops + BitVec.ofNat 64 j)
  rw [hD]; dsimp only [Ty.bytes, Ty.size]
  by_cases h0 : j < 8
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, h0, rfl⟩))))))
  by_cases h1 : j < 16
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 8, by omega, by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega]⟩))))))
  by_cases h2 : j < 24
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 16, by omega, by
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add, show 16 + (j - 16) = j by omega]⟩)))))
  by_cases h3 : j < 32
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 24, by omega, by
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add, show 24 + (j - 24) = j by omega]⟩))))
  by_cases h4 : j < 40
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 32, by omega, by
      rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
        ← BitVec.ofNat_add, show 32 + (j - 32) = j by omega]⟩)))
  by_cases h5 : j < 48
  · exact Or.inl (Or.inl (Or.inr ⟨j - 40, by omega, by
      rw [BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
        ← BitVec.ofNat_add, show 40 + (j - 40) = j by omega]⟩))
  by_cases h6 : j < 52
  · exact Or.inl (Or.inr ⟨j - 48, by omega, by
      rw [BitVec.add_assoc, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
        ← BitVec.ofNat_add, show 48 + (j - 48) = j by omega]⟩)
  · exact Or.inr ⟨j - 52, by omega, by
      rw [BitVec.add_assoc, show (52#64 : BitVec 64) = BitVec.ofNat 64 52 from rfl,
        ← BitVec.ofNat_add, show 52 + (j - 52) = j by omega]⟩

private theorem mem_in_lkEnvFullMem {p es cap len tombs ver upEnv upGen : BitVec 64}
    {qi tl : BitVec 32} {m : Mem 64}
    (hm : lkEnvFullMem p es cap len tombs qi tl ver upEnv upGen m)
    {j : Nat} (hj : j < 64) : p + BitVec.ofNat 64 j ∈ m := by
  have hD := hasFixedDom_lkEnvFullMem p es cap len tombs qi tl ver upEnv upGen m hm
    (p + BitVec.ofNat 64 j)
  rw [hD]
  by_cases h0 : j < 8
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, h0, rfl⟩)))))))
  by_cases h1 : j < 16
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 8, by omega, by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega]⟩)))))))
  by_cases h2 : j < 24
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 16, by omega, by
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add, show 16 + (j - 16) = j by omega]⟩))))))
  by_cases h3 : j < 32
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 24, by omega, by
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add, show 24 + (j - 24) = j by omega]⟩)))))
  by_cases h4 : j < 36
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 32, by omega, by
      rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
        ← BitVec.ofNat_add, show 32 + (j - 32) = j by omega]⟩))))
  by_cases h5 : j < 40
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 36, by omega, by
      rw [BitVec.add_assoc, show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl,
        ← BitVec.ofNat_add, show 36 + (j - 36) = j by omega]⟩)))
  by_cases h6 : j < 48
  · exact Or.inl (Or.inl (Or.inr ⟨j - 40, by omega, by
      rw [BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
        ← BitVec.ofNat_add, show 40 + (j - 40) = j by omega]⟩))
  by_cases h7 : j < 56
  · exact Or.inl (Or.inr ⟨j - 48, by omega, by
      rw [BitVec.add_assoc, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
        ← BitVec.ofNat_add, show 48 + (j - 48) = j by omega]⟩)
  · exact Or.inr ⟨j - 56, by omega, by
      rw [BitVec.add_assoc, show (56#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl,
        ← BitVec.ofNat_add, show 56 + (j - 56) = j by omega]⟩

private theorem sep_disjoint_mem {P1 P2 : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64}
    (h : (P1 ⋆ P2) m) (h1 : ∀ m1, P1 m1 → k ∈ m1) (h2 : ∀ m2, P2 m2 → k ∈ m2) : False := by
  obtain ⟨m1, m2, _, hd, hm1, hm2⟩ := sep_iff.mp h
  exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k)
    (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨h1 m1 hm1, h2 m2 hm2⟩)

private theorem lkHeapObjsMem_has_byte {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj} {m : Mem 64},
      p ∈ addrs → H p = some o → lkHeapObjsMem H addrs m → p ∈ m
  | [], _, _, _, hmem, _, _ => by cases hmem
  | a :: as, p, o, m, hmem, ho, hm => by
    dsimp only [lkHeapObjsMem] at hm
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · left; rw [ho] at h1; dsimp only [LkHeapObj.atPtr] at h1
      obtain ⟨ma, mb, hua, _, ha, _⟩ := sep_iff.mp h1
      rw [← hua, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; left
      rw [hasFixedDom_cell64 p _ ma ha p]
      exact ⟨0, by decide, by simp⟩
    · right; exact lkHeapObjsMem_has_byte hmem' ho h2

private theorem lkHeapObjsMem_has_mpz_byte {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p mpD : BitVec 64} {o : LkHeapObj} {lcap : Nat} {m : Mem 64},
      p ∈ addrs → H p = some o → o.pay.mpzBuf? = some (mpD, lcap) → o.pay.Wf o.hdr o.cap →
      0 < lcap → lkHeapObjsMem H addrs m → mpD ∈ m
  | [], _, _, _, _, _, hmem, _, _, _, _, _ => by cases hmem
  | a :: as, p, mpD, o, lcap, m, hmem, ho, hmp, hwf, hlpos, hm => by
    dsimp only [lkHeapObjsMem] at hm
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · left; rw [ho] at h1
      cases hpay : o.pay with
      | mpz mpA mpS mpD0 limbs limbCap =>
        rw [hpay] at hmp hwf
        dsimp only [LkObjPayload.mpzBuf?] at hmp
        by_cases h0 : mpD0 = 0#64
        · rw [ite_eq_left h0] at hmp; cases hmp
        rw [ite_eq_right h0] at hmp; injection hmp with hp; injection hp with heq1 heq2
        subst heq1; subst heq2
        dsimp only [LkHeapObj.atPtr] at h1; rw [hpay] at h1
        dsimp only [LkObjPayload.atPtr] at h1; rw [ite_eq_right h0] at h1
        obtain ⟨_, mPay, hu1, _, _, hPay⟩ := sep_iff.mp h1
        obtain ⟨_, mBuf, hu2, _, _, hBuf⟩ := sep_iff.mp hPay
        rw [← hu1, ← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.union_eq,
          Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.mem_union_iff]
        right; right
        obtain ⟨mArr, mReg, hu3, _, hArr, hReg⟩ := sep_iff.mp hBuf
        rw [← hu3, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
        cases limbs with
        | nil =>
          right; rw [hasFixedDom_region _ _ mReg hReg mpD0]
          exact ⟨0, by simp [hlpos], by simp⟩
        | cons x xs =>
          left; rw [hasFixedDom_array64 _ _ mArr hArr mpD0]
          exact ⟨0, Nat.zero_lt_succ _, 0, by decide, by simp⟩
      | _ => rw [hpay] at hmp; simp [LkObjPayload.mpzBuf?] at hmp
    · right; exact lkHeapObjsMem_has_mpz_byte hmem' ho hmp hwf hlpos h2

/-- Rehash transition lemma: `lkEnvRehashSpec (rt, envPtr, newCap, ())` preserves
`univAddDeclDenEnvCore` (same `H`, same `lkenv`, updated `entries`, `cap`, `slots`, `entAlloc`,
`live`, `regs`). -/
theorem lkEnvRehashSpec_denEnvCore_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr newCap : BitVec 64} {pinned : LkHeapMap → Prop} {qg : Bool} {lkenv : LkEnv}
    {m : Mem 64} {Q : Post [i64]}
    (hEnv : univAddDeclDenEnvCore rt addrs opsPtr pinned qg m envPtr lkenv)
    (hReh : lkEnvRehashSpec (rt, envPtr, newCap, ()) m Q (fun _ _ _ _ => False)) :
    lkEnvRehashSpec (rt, envPtr, newCap, ()) m
      (fun (ok, ()) m1 =>
        Q (ok, ()) m1 ∧
        (ok ≠ 0#64 → univAddDeclDenEnvCore rt addrs opsPtr pinned qg m1 envPtr lkenv))
      (fun _ _ _ _ => False) := by
  rcases hReh with ⟨oe, oldCap, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩
  by_cases hbad : newCap = 0#64 ∨ (newCap &&& (newCap - 1#64)) ≠ 0#64 ∨
      0x04000000 < newCap.toNat ∨ newCap.toNat ≤ len.toNat
  · rw [ite_eq_left hbad] at hbr
    refine ⟨oe, oldCap, len, tombs, qi, tl, ver, upEnv, upGen, R, ?_⟩
    rw [ite_eq_left hbad]
    exact ⟨hbr.1, hbr.2, fun h => absurd rfl h⟩
  rw [ite_eq_right hbad] at hbr
  have ⟨hnc0, hbad1⟩ := not_or.mp hbad
  have ⟨hncPowN, hbad2⟩ := not_or.mp hbad1
  have ⟨hncLeMax, hlenLt⟩ := not_or.mp hbad2
  have hncPow : (newCap &&& (newCap - 1#64)) = 0#64 := Classical.not_not.mp hncPowN
  rcases hbr with ⟨regs, live, oldSlots, oldAlloc, hOk, hm, hOom, hPost⟩
  rcases hEnv with ⟨H, regs0, live0, rm, addrsH, errBuf, pad, es0, cap0, len0, tomb0, ver0,
    upGen0, qi0, tl0, slots0, entAlloc0, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl0, hc0, hcne,
    hcnt0, hpwf0, hsnd0, hcmp0, hun0, hopsNi0, henvNi0, hdelL0, hentNi0, hqg0, hmem0⟩
  have hEnvDet : oe = es0 ∧ oldCap = cap0 ∧ len = len0 ∧ tombs = tomb0 ∧ qi = qi0 ∧ tl = tl0 ∧
      ver = ver0 ∧ upEnv = 0#64 ∧ upGen = upGen0 := by
    have h1 : ∃ F1, (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver upEnv upGen ⋆ F1) m := by
      sep_pick hm
    have h2 : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      sep_pick hmem0
    obtain ⟨F1, hf1⟩ := h1; obtain ⟨F2, hf2⟩ := h2
    exact lkEnvFullMem_det hf1 hf2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hEnvDet
  let Prest0 := lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F
  let oldMem0 := if oldCap = 0#64 then emp
    else lkEnvSlots oe slots0 ⋆
         region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (entAlloc0 - oldCap.toNat * 32)
  have hM0 : (MultiHeapInv rt regs0 live0 ⋆
      (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ oldMem0 ⋆ Prest0)) m := by
    have e : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ oldMem0) ⋆ F) =
      (MultiHeapInv rt regs0 live0 ⋆
        (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ oldMem0 ⋆ Prest0)) := by
      dsimp only [Prest0]; ac_rfl
    exact e ▸ hmem0
  let oldMemR := if oe = 0#64 then emp
    else lkEnvSlots oe oldSlots ⋆
         region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32)
  have hMR : (MultiHeapInv rt regs live ⋆
      (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ oldMemR ⋆ R)) m := by
    have e : (MultiHeapInv rt regs live ⋆
        lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ oldMemR ⋆ R) =
      (MultiHeapInv rt regs live ⋆
        (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ oldMemR ⋆ R)) := by ac_rfl
    exact e ▸ hm
  obtain ⟨mA0, hmA0, hPA0⟩ := sep_tighten_r hM0
  obtain ⟨mAR, hmAR, hPAR⟩ := sep_tighten_r hMR
  obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hmAR hmA0
  obtain ⟨mB0, hmB0, hPB0⟩ := sep_tighten_r (by simpa only [sep_assoc] using hPA0)
  obtain ⟨mBR, hmBR, hPBR⟩ := sep_tighten_r (by simpa only [sep_assoc] using hPAR)
  have rflB : mB0 = mBR := sep_fixedDom_cancel
    (hasFixedDom_lkEnvFullMem _ _ _ _ _ _ _ _ _ _)
    (hasFixedDom_lkEnvFullMem _ _ _ _ _ _ _ _ _ _) hmB0 hmBR
  subst rflB
  have hoeIff : oe = 0#64 ↔ oldCap = 0#64 :=
    ⟨fun h => Classical.byContradiction fun hneC => (hcne hneC).1 h, fun h => (hc0 h).1⟩
  have hSlotsEq : oe ≠ 0#64 → oldAlloc = entAlloc0 ∧ oldSlots = slots0 ∧
      (0 < rm.delCap → oe ≠ rm.delStack) := by
    intro hoeNe
    have hcapNe : oldCap ≠ 0#64 := fun h => hoeNe (hoeIff.mpr h)
    have hok1 := hOk.resolve_left hoeNe
    have hcapPos : 0 < oldCap.toNat := by
      by_cases hz : oldCap.toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq hz) hcapNe
      · omega
    rcases hentNi0 hcapNe with hNi | ⟨hlvE, hneDs⟩
    · exfalso
      have h0lt : 0 < entAlloc0 := by have := (hcne hcapNe).2.2.2.1; omega
      have h0ltO : 0 < oldAlloc := by omega
      exact hNi 0 h0lt oe oldAlloc hok1.2.2.2.2 0 h0ltO rfl
    · have hAllocEq : oldAlloc = entAlloc0 := Option.some.inj (hok1.2.2.2.2.symm.trans hlvE)
      have hS1 : (lkEnvSlots oe slots0 ⋆
          (region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (entAlloc0 - oldCap.toNat * 32) ⋆
            Prest0)) mB0 := by
        dsimp only [oldMem0] at hPB0; rw [ite_eq_right hcapNe] at hPB0
        have e : ((lkEnvSlots oe slots0 ⋆
            region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (entAlloc0 - oldCap.toNat * 32)) ⋆
            Prest0) = (lkEnvSlots oe slots0 ⋆
              (region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (entAlloc0 - oldCap.toNat * 32) ⋆
                Prest0)) := by ac_rfl
        exact e ▸ hPB0
      have hS2 : (lkEnvSlots oe oldSlots ⋆
          (region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32) ⋆
            R)) mB0 := by
        dsimp only [oldMemR] at hPBR; rw [ite_eq_right hoeNe] at hPBR
        have e : ((lkEnvSlots oe oldSlots ⋆
            region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32)) ⋆
            R) = (lkEnvSlots oe oldSlots ⋆
              (region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (oldAlloc - oldCap.toNat * 32) ⋆
                R)) := by ac_rfl
        exact e ▸ hPBR
      exact ⟨hAllocEq, lkEnvSlots_det (hok1.1.trans hsl0.symm) hS2 hS1, hneDs⟩
  obtain ⟨mPrest, hmPrestR, hRP, hPrest0⟩ : ∃ mP, (oldMemR ⋆ Eq mP) mB0 ∧ R mP ∧ Prest0 mP := by
    by_cases hoe0 : oe = 0#64
    · have hcap0 : oldCap = 0#64 := hoeIff.mp hoe0
      dsimp only [oldMem0] at hPB0; dsimp only [oldMemR] at hPBR
      rw [ite_eq_left hcap0, emp_sep] at hPB0
      rw [ite_eq_left hoe0, emp_sep] at hPBR
      exact ⟨mB0, by dsimp only [oldMemR]; rw [ite_eq_left hoe0, emp_sep], hPBR, hPB0⟩
    · obtain ⟨hAllocEq, hSlEq, _⟩ := hSlotsEq hoe0
      have hcapNe : oldCap ≠ 0#64 := fun h => hoe0 (hoeIff.mpr h)
      obtain ⟨mP0, hmP0, hP0⟩ := sep_tighten_r hPB0
      obtain ⟨mPR, hmPR, hPR⟩ := sep_tighten_r hPBR
      have hD0 := hasFixedDom_sep (hasFixedDom_lkEnvSlots oe slots0)
        (hasFixedDom_region (oe + BitVec.ofNat 64 (oldCap.toNat * 32))
          (entAlloc0 - oldCap.toNat * 32))
      have hmP0' : ((lkEnvSlots oe slots0 ⋆
          region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (entAlloc0 - oldCap.toNat * 32)) ⋆
          Eq mP0) mB0 := by
        dsimp only [oldMem0] at hmP0; rwa [ite_eq_right hcapNe] at hmP0
      have hmPR' : ((lkEnvSlots oe slots0 ⋆
          region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (entAlloc0 - oldCap.toNat * 32)) ⋆
          Eq mPR) mB0 := by
        dsimp only [oldMemR] at hmPR; rwa [ite_eq_right hoe0, hSlEq, hAllocEq] at hmPR
      have rflP : mP0 = mPR := sep_fixedDom_cancel hD0 hD0 hmP0' hmPR'
      subst rflP
      exact ⟨mP0, hmPR, hPR, hP0⟩
  -- Rebuild `hm` with tightened frame `Eq mPrest`
  have hmTight : (MultiHeapInv rt regs live ⋆
      lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ oldMemR ⋆ Eq mPrest) m := by
    obtain ⟨mMH, _, hu1, hd1, hMH, rfl⟩ := sep_iff.mp hmAR
    obtain ⟨mEF, _, hu2, hd2, hEF, rfl⟩ := sep_iff.mp hmBR
    have t : (MultiHeapInv rt regs live ⋆
        (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ (oldMemR ⋆ Eq mPrest)))
        m :=
      sep_iff.mpr ⟨mMH, mAR, hu1, hd1, hMH, sep_iff.mpr ⟨mEF, mB0, hu2, hd2, hEF, hmPrestR⟩⟩
    have e : (MultiHeapInv rt regs live ⋆
        (lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ (oldMemR ⋆ Eq mPrest))) =
      (MultiHeapInv rt regs live ⋆
        lkEnvFullMem envPtr oe oldCap len tombs qi tl ver 0#64 upGen ⋆ oldMemR ⋆ Eq mPrest) := by
      ac_rfl
    exact e ▸ t
  have hWeakenR : ∀ {P : Mem 64 → Prop} {m1 : Mem 64}, (P ⋆ Eq mPrest) m1 → (P ⋆ R) m1 := by
    intro P m1 h1; obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp h1
    exact sep_iff.mpr ⟨ma, mPrest, hu, hd, ha, hRP⟩
  refine ⟨oe, oldCap, len, tombs, qi, tl, ver, 0#64, upGen, Eq mPrest, ?_⟩
  rw [ite_eq_right hbad]
  refine ⟨regs, live, oldSlots, oldAlloc, hOk, hmTight,
    fun m1 hoom hm1 => ⟨hOom m1 hoom (hWeakenR hm1), fun h => absurd rfl h⟩,
    fun ne regs' newAlloc m1 hgeom hne0 hneAl hnaLe hnaAc hnaFit hneNone hm1 => ?_⟩
  refine ⟨hPost ne regs' newAlloc m1 hgeom hne0 hneAl hnaLe hnaAc hnaFit hneNone (hWeakenR hm1),
    fun _ => ?_⟩
  let finalSlots := if oe = 0#64 then List.replicate newCap.toNat LkEnvSlot.empty
    else lkEnvRehashFold newCap (List.replicate newCap.toNat LkEnvSlot.empty) oldSlots
  let finalLive := if oe = 0#64 then AllocMap.insert live ne newAlloc
    else (AllocMap.insert live ne newAlloc).erase oe
  have hFinalProps : finalSlots.length = newCap.toNat ∧ lkEnvCountUsed finalSlots = len.toNat ∧
      LkEnvProbeWf finalSlots ∧
      (∀ ent, (ent ∈ finalSlots ∧ (ent.state &&& 3#64) = 1#64) ↔
        (ent ∈ slots0 ∧ (ent.state &&& 3#64) = 1#64)) := by
    by_cases hoe0 : oe = 0#64
    · have hcap0 : oldCap = 0#64 := hoeIff.mp hoe0
      have hlen0 : len = 0#64 := (hc0 hcap0).2
      have hnil : slots0 = [] := List.eq_nil_of_length_eq_zero (by rw [hsl0, hcap0]; rfl)
      dsimp only [finalSlots]; rw [ite_eq_left hoe0]
      have hcntR : lkEnvCountUsed (List.replicate newCap.toNat LkEnvSlot.empty) = 0 := by
        induction newCap.toNat with
        | zero => rfl
        | succ k ih =>
          simp only [lkEnvCountUsed, List.replicate_succ, List.countP_cons, LkEnvSlot.empty] at ih ⊢
          exact ih
      refine ⟨List.length_replicate, by rw [hcntR, hlen0]; rfl,
        lkEnvProbeWf_replicate_empty _, fun ent => ?_⟩
      rw [hnil]; simp only [List.not_mem_nil, false_and, iff_false, not_and]
      intro hmE; rw [List.mem_replicate] at hmE; rw [hmE.2]; decide
    · obtain ⟨_, hSlEq, _⟩ := hSlotsEq hoe0
      dsimp only [finalSlots]; rw [ite_eq_right hoe0, hSlEq]
      have hltC : lkEnvCountUsed slots0 < newCap.toNat := by omega
      obtain ⟨hlF, hcF, hpF, hmF⟩ := lkEnvRehashFold_props hnc0 hncPow hltC
      exact ⟨hlF, hcF.trans hcnt0, hpF, hmF⟩
  have hMem1P : ((MultiHeapInv rt regs' finalLive ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      (lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆
       (if newCap = 0#64 then emp
        else lkEnvSlots ne finalSlots ⋆
             region (ne + BitVec.ofNat 64 (newCap.toNat * 32)) (newAlloc - newCap.toNat * 32))) ⋆
      F) m1 := by
    rw [ite_eq_right hnc0]
    have hP1 : (MultiHeapInv rt regs' finalLive ⋆
        lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆
        lkEnvSlots ne finalSlots ⋆
        region (ne + BitVec.ofNat 64 (newCap.toNat * 32)) (newAlloc - newCap.toNat * 32) ⋆
        Prest0) m1 := by
      obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm1
      exact sep_iff.mpr ⟨ma, mPrest, hu, hd, ha, hPrest0⟩
    have e : (MultiHeapInv rt regs' finalLive ⋆
        lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆
        lkEnvSlots ne finalSlots ⋆
        region (ne + BitVec.ofNat 64 (newCap.toNat * 32)) (newAlloc - newCap.toNat * 32) ⋆
        Prest0) =
      ((MultiHeapInv rt regs' finalLive ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       (lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆
        (lkEnvSlots ne finalSlots ⋆
         region (ne + BitVec.ofNat 64 (newCap.toNat * 32)) (newAlloc - newCap.toNat * 32))) ⋆
       F) := by dsimp only [Prest0]; ac_rfl
    exact e ▸ hP1
  -- Show `oe ≠ p` and `oe ≠ mpD` whenever `oe ≠ 0#64`
  have hoeNeObj : oe ≠ 0#64 → ∀ p o, H p = some o →
      p ≠ oe ∧ ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ oe := by
    intro hoeNe p o hp
    have hcapNe : oldCap ≠ 0#64 := fun h => hoeNe (hoeIff.mpr h)
    have hcapPos : 0 < oldCap.toNat := by
      by_cases hz : oldCap.toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq hz) hcapNe
      · omega
    have hmemP : p ∈ addrsH := (hdom p).mp ⟨o, hp⟩
    have hDisj : ((lkEnvSlots oe slots0 ⋆
        region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (entAlloc0 - oldCap.toNat * 32)) ⋆
        (lkHeapObjsMem H addrsH ⋆
          (lkRtMetaMem rt rm ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F))) mB0 := by
      dsimp only [oldMem0, Prest0] at hPB0; rw [ite_eq_right hcapNe] at hPB0
      have e : ((lkEnvSlots oe slots0 ⋆
          region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (entAlloc0 - oldCap.toNat * 32)) ⋆
          (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F)) =
        ((lkEnvSlots oe slots0 ⋆
          region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (entAlloc0 - oldCap.toNat * 32)) ⋆
          (lkHeapObjsMem H addrsH ⋆
            (lkRtMetaMem rt rm ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F))) := by ac_rfl
      exact e ▸ hPB0
    have hOeIn : ∀ mE, (lkEnvSlots oe slots0 ⋆
        region (oe + BitVec.ofNat 64 (oldCap.toNat * 32)) (entAlloc0 - oldCap.toNat * 32)) mE →
        oe ∈ mE := fun mE hmE => by
      have h0lt : 0 < entAlloc0 := by have := (hcne hcapNe).2.2.2.1; omega
      have h := mem_in_lkEnvSlots_reg (hsl0.symm ▸ (hcne hcapNe).2.2.2.1)
        (hsl0.symm ▸ hmE) h0lt
      simpa using h
    refine ⟨fun hpeq => ?_, fun mpD lcap hmp hmpeq => ?_⟩
    · subst hpeq
      exact sep_disjoint_mem hDisj hOeIn fun m2 hm2 => by
        obtain ⟨ma, mb, hu, _, ha, _⟩ := sep_iff.mp hm2
        rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
        exact Or.inl (lkHeapObjsMem_has_byte hmemP hp ha)
    · subst hmpeq
      have hok1 := hOk.resolve_left hoeNe
      have hlcapEq : lcap = oldAlloc :=
        Option.some.inj (((hwf p o hp).2.2.2.2.2.2.2 mpD lcap hmp).2.2.symm.trans hok1.2.2.2.2)
      have hlpos : 0 < lcap := by omega
      exact sep_disjoint_mem hDisj hOeIn fun m2 hm2 => by
        obtain ⟨ma, mb, hu, _, ha, _⟩ := sep_iff.mp hm2
        rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
        exact Or.inl (lkHeapObjsMem_has_mpz_byte hmemP hp hmp (hwf p o hp).2.2.2.2.2.1 hlpos ha)
  have hFinalLiveKeep : ∀ q c, live q = some c → (oe ≠ 0#64 → q ≠ oe) →
      finalLive q = some c := by
    intro q c hq hneOe
    have hneNe : q ≠ ne := fun h => by rw [h, hneNone] at hq; cases hq
    dsimp only [finalLive]
    by_cases hoe0 : oe = 0#64
    · rw [ite_eq_left hoe0, AllocMap.insert_ne _ hneNe]; exact hq
    · rw [ite_eq_right hoe0, AllocMap.erase_ne _ (hneOe hoe0), AllocMap.insert_ne _ hneNe]; exact hq
  have hOpsNi1 : IntervalNotInLive finalLive opsPtr 56 := by
    intro j hj p c hp i hi heq
    have hcases : (p = ne ∧ c = newAlloc) ∨ live p = some c := by
      dsimp only [finalLive] at hp
      by_cases hoe0 : oe = 0#64
      · rw [ite_eq_left hoe0] at hp
        by_cases hpn : p = ne
        · subst hpn; rw [AllocMap.insert_self] at hp; exact Or.inl ⟨rfl, (Option.some.inj hp).symm⟩
        · rw [AllocMap.insert_ne _ hpn] at hp; exact Or.inr hp
      · rw [ite_eq_right hoe0] at hp
        by_cases hpo : p = oe
        · subst hpo; rw [AllocMap.erase_self] at hp; cases hp
        · rw [AllocMap.erase_ne _ hpo] at hp
          by_cases hpn : p = ne
          · subst hpn; rw [AllocMap.insert_self] at hp
            exact Or.inl ⟨rfl, (Option.some.inj hp).symm⟩
          · rw [AllocMap.insert_ne _ hpn] at hp; exact Or.inr hp
    rcases hcases with ⟨hpEq, hcEq⟩ | hlp
    · rw [hpEq] at heq; rw [hcEq] at hi
      have hSepO : ((lkEnvSlots ne finalSlots ⋆
          region (ne + BitVec.ofNat 64 (newCap.toNat * 32)) (newAlloc - newCap.toNat * 32)) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
            (MultiHeapInv rt regs' finalLive ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
             lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆ F))) m1 := by
        rw [ite_eq_right hnc0] at hMem1P
        have e : ((MultiHeapInv rt regs' finalLive ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
            lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
            (lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆
             (lkEnvSlots ne finalSlots ⋆
              region (ne + BitVec.ofNat 64 (newCap.toNat * 32)) (newAlloc - newCap.toNat * 32))) ⋆
            F) =
          ((lkEnvSlots ne finalSlots ⋆
            region (ne + BitVec.ofNat 64 (newCap.toNat * 32)) (newAlloc - newCap.toNat * 32)) ⋆
           (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
            (MultiHeapInv rt regs' finalLive ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
             lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆ F))) := by
          ac_rfl
        exact e ▸ hMem1P
      exact sep_disjoint_mem hSepO
        (fun mE hmE => heq ▸ mem_in_lkEnvSlots_reg (hFinalProps.1.symm ▸ hnaLe)
          (hFinalProps.1.symm ▸ hmE) hi)
        (fun m2 hm2 => by
          obtain ⟨ma, _, hu, _, ha, _⟩ := sep_iff.mp hm2
          rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
          exact Or.inl (mem_in_lkAddDeclTcOpsMem ha hj))
    · exact hopsNi0 j hj p c hlp i hi heq
  have hEnvNi1 : IntervalNotInLive finalLive envPtr 64 := by
    intro j hj p c hp i hi heq
    have hcases : (p = ne ∧ c = newAlloc) ∨ live p = some c := by
      dsimp only [finalLive] at hp
      by_cases hoe0 : oe = 0#64
      · rw [ite_eq_left hoe0] at hp
        by_cases hpn : p = ne
        · subst hpn; rw [AllocMap.insert_self] at hp; exact Or.inl ⟨rfl, (Option.some.inj hp).symm⟩
        · rw [AllocMap.insert_ne _ hpn] at hp; exact Or.inr hp
      · rw [ite_eq_right hoe0] at hp
        by_cases hpo : p = oe
        · subst hpo; rw [AllocMap.erase_self] at hp; cases hp
        · rw [AllocMap.erase_ne _ hpo] at hp
          by_cases hpn : p = ne
          · subst hpn; rw [AllocMap.insert_self] at hp
            exact Or.inl ⟨rfl, (Option.some.inj hp).symm⟩
          · rw [AllocMap.insert_ne _ hpn] at hp; exact Or.inr hp
    rcases hcases with ⟨hpEq, hcEq⟩ | hlp
    · rw [hpEq] at heq; rw [hcEq] at hi
      have hSepE : ((lkEnvSlots ne finalSlots ⋆
          region (ne + BitVec.ofNat 64 (newCap.toNat * 32)) (newAlloc - newCap.toNat * 32)) ⋆
          (lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆
            (MultiHeapInv rt regs' finalLive ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F))) m1 := by
        rw [ite_eq_right hnc0] at hMem1P
        have e : ((MultiHeapInv rt regs' finalLive ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
            lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
            (lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆
             (lkEnvSlots ne finalSlots ⋆
              region (ne + BitVec.ofNat 64 (newCap.toNat * 32)) (newAlloc - newCap.toNat * 32))) ⋆
            F) =
          ((lkEnvSlots ne finalSlots ⋆
            region (ne + BitVec.ofNat 64 (newCap.toNat * 32)) (newAlloc - newCap.toNat * 32)) ⋆
           (lkEnvFullMem envPtr ne newCap len 0#64 qi tl (ver + 1#64) 0#64 upGen ⋆
            (MultiHeapInv rt regs' finalLive ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F))) := by ac_rfl
        exact e ▸ hMem1P
      exact sep_disjoint_mem hSepE
        (fun mE hmE => heq ▸ mem_in_lkEnvSlots_reg (hFinalProps.1.symm ▸ hnaLe)
          (hFinalProps.1.symm ▸ hmE) hi)
        (fun m2 hm2 => by
          obtain ⟨ma, _, hu, _, ha, _⟩ := sep_iff.mp hm2
          rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
          exact Or.inl (mem_in_lkEnvFullMem ha hj))
    · exact henvNi0 j hj p c hlp i hi heq
  have hNeNeOe : oe ≠ 0#64 → ne ≠ oe := fun hoeNe heq => by
    have hok1 := hOk.resolve_left hoeNe
    rw [heq, hok1.2.2.2.2] at hneNone; cases hneNone
  refine ⟨H, regs', finalLive, rm, addrsH, errBuf, pad, ne, newCap, len, 0#64, ver + 1#64, upGen,
    qi, tl, finalSlots, newAlloc, F, hpin, hnd, hdom, ?_, hne, hqi, htl, hFinalProps.1,
    fun hz => absurd hz hnc0, fun _ => ⟨hne0, hncPow, by omega, hnaLe, hnaFit⟩, hFinalProps.2.1,
    hFinalProps.2.2.1, ?_, ?_, ?_, hOpsNi1, hEnvNi1, ?_, ?_, ?_, hMem1P⟩
  · intro p o hp
    have w := hwf p o hp
    exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
      hFinalLiveKeep p o.cap w.2.2.2.2.1 (fun hoeNe => (hoeNeObj hoeNe p o hp).1),
      w.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
      fun mpD lcap hmp =>
        let hm0 := w.2.2.2.2.2.2.2 mpD lcap hmp
        ⟨hm0.1, hm0.2.1,
          hFinalLiveKeep mpD lcap hm0.2.2 (fun hoeNe => (hoeNeObj hoeNe p o hp).2 mpD lcap hmp)⟩⟩
  · intro ent hent hst
    have h0 := (hFinalProps.2.2.2 ent).mp ⟨hent, hst⟩
    exact hsnd0 ent h0.1 h0.2
  · intro nm ci hf
    obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := hcmp0 nm ci hf
    have h1 := (hFinalProps.2.2.2 ent).mpr ⟨hent, hst⟩
    exact ⟨ent, h1.1, h1.2, hnm, hh, hci⟩
  · intro ent hent hneU; dsimp only [finalSlots] at hent
    by_cases hoe0 : oe = 0#64
    · rw [ite_eq_left hoe0, List.mem_replicate] at hent; rw [hent.2]; rfl
    · rw [ite_eq_right hoe0] at hent
      exact lkEnvRehashFold_unused_name_zero ent hent hneU
  · intro hdc
    obtain ⟨dcap, hdcap⟩ := hdelL0 hdc
    exact ⟨dcap, hFinalLiveKeep rm.delStack dcap hdcap (fun hoeNe =>
      Ne.symm ((hSlotsEq hoeNe).2.2 hdc))⟩
  · intro _; right
    refine ⟨?_, fun hdc heq => ?_⟩
    · dsimp only [finalLive]
      by_cases hoe0 : oe = 0#64
      · rw [ite_eq_left hoe0, AllocMap.insert_self]
      · rw [ite_eq_right hoe0, AllocMap.erase_ne _ (hNeNeOe hoe0), AllocMap.insert_self]
    · obtain ⟨dcap, hdcap⟩ := hdelL0 hdc
      rw [← heq, hneNone] at hdcap; cases hdcap
  · intro hqt hqif
    obtain ⟨h48, hdcLt, hdsNi, hLiveEq⟩ := hqg0 hqt hqif
    have hFinalNe : finalLive ne = some newAlloc := by
      dsimp only [finalLive]
      by_cases hoe0 : oe = 0#64
      · rw [ite_eq_left hoe0, AllocMap.insert_self]
      · rw [ite_eq_right hoe0, AllocMap.erase_ne _ (hNeNeOe hoe0), AllocMap.insert_self]
    refine ⟨h48, hdcLt, hdsNi, fun p => ?_⟩
    constructor
    · rintro ⟨c, hc⟩
      have hcases : p = ne ∨ (∃ c0, live p = some c0) ∧ (oe ≠ 0#64 → p ≠ oe) := by
        dsimp only [finalLive] at hc
        by_cases hoe0 : oe = 0#64
        · rw [ite_eq_left hoe0] at hc
          by_cases hpn : p = ne
          · exact Or.inl hpn
          · rw [AllocMap.insert_ne _ hpn] at hc; exact Or.inr ⟨⟨c, hc⟩, fun h => absurd hoe0 h⟩
        · rw [ite_eq_right hoe0] at hc
          by_cases hpo : p = oe
          · subst hpo; rw [AllocMap.erase_self] at hc; cases hc
          · rw [AllocMap.erase_ne _ hpo] at hc
            by_cases hpn : p = ne
            · exact Or.inl hpn
            · rw [AllocMap.insert_ne _ hpn] at hc; exact Or.inr ⟨⟨c, hc⟩, fun _ => hpo⟩
      rcases hcases with rfl | ⟨hlp, hneO⟩
      · exact Or.inr (Or.inr ⟨hnc0, hFinalNe, rfl⟩)
      · rcases (hLiveEq p).mp hlp with h1 | h2 | ⟨hcne0, _, rfl⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact absurd rfl (hneO fun h => hcne0 (hoeIff.mp h))
    · rintro (h1 | ⟨hdc, rfl⟩ | ⟨_, _, rfl⟩)
      · obtain ⟨o, ho⟩ := (hdom p).mpr h1
        exact ⟨o.cap,
          hFinalLiveKeep p o.cap (hwf p o ho).2.2.2.2.1 (fun h => (hoeNeObj h p o ho).1)⟩
      · obtain ⟨dcap, hdcap⟩ := hdelL0 hdc
        exact ⟨dcap,
          hFinalLiveKeep rm.delStack dcap hdcap (fun h => Ne.symm ((hSlotsEq h).2.2 hdc))⟩
      · exact ⟨newAlloc, hFinalNe⟩

theorem lkEnvRehashSpec_denEnv_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr newCap : BitVec 64} {pinned : LkHeapMap → Prop} {lkenv : LkEnv}
    {m : Mem 64} {Q : Post [i64]}
    (hEnv : univAddDeclDenEnv rt addrs opsPtr pinned m envPtr lkenv)
    (hReh : lkEnvRehashSpec (rt, envPtr, newCap, ()) m Q (fun _ _ _ _ => False)) :
    lkEnvRehashSpec (rt, envPtr, newCap, ()) m
      (fun (ok, ()) m1 =>
        Q (ok, ()) m1 ∧ (ok ≠ 0#64 → univAddDeclDenEnv rt addrs opsPtr pinned m1 envPtr lkenv))
      (fun _ _ _ _ => False) :=
  lkEnvRehashSpec_denEnvCore_step hEnv hReh

/-- `lkIncSpec` transition lemma preserving `univAddDeclDenEnvCore` (for any sticky-monotone
`pinned`) and advancing `H` via `LkHeapLeSticky H H'`. -/
theorem lkIncSpec_denEnvCore_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr o : BitVec 64} {pinned : LkHeapMap → Prop} {qg : Bool} {lkenv : LkEnv}
    {m : Mem 64} {Q : Post []}
    (hMono : StickyMonoPred pinned)
    (hEnv : univAddDeclDenEnvCore rt addrs opsPtr pinned qg m envPtr lkenv)
    (hIn : o = 0#64 ∨ isTaggedScalar o = true ∨
      ∀ H, LkLiveHeapInv rt H m → (∃ eo, H o = some eo) ∨ True)
    (hInH : ∀ H, (∃ F, (LkLiveHeapInvCore rt H ⋆ F) m) →
      pinned H → o = 0#64 ∨ isTaggedScalar o = true ∨ ∃ eo, H o = some eo)
    (hInc : lkIncSpec (o, ()) m Q (fun _ _ _ _ => False)) :
    lkIncSpec (o, ()) m
      (fun () m' => Q () m' ∧ univAddDeclDenEnvCore rt addrs opsPtr pinned qg m' envPtr lkenv)
      (fun _ _ _ _ => False) := by
  dsimp only [lkIncSpec] at hInc ⊢
  by_cases htriv : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left htriv] at hInc ⊢; exact ⟨hInc, hEnv⟩
  rw [ite_eq_right htriv] at hInc ⊢
  rcases hInc with ⟨hdr, R, hm, hk⟩
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  refine ⟨hdr, Eq mR, hmR, fun m' hm' => ?_⟩
  have hQ' : Q () m' := by
    obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm'
    exact hk m' (sep_iff.mpr ⟨ma, mR, hu, hd, ha, hR⟩)
  refine ⟨hQ', ?_⟩
  rcases hEnv with ⟨H, regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi,
    tl, slots, entAlloc, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd,
    hcmp, hun0, hopsNi, henvNi, hdelL, hentNi, hqg, hmem⟩
  have hCoreM : ∃ F0, (LkLiveHeapInvCore rt H ⋆ F0) m := by
    obtain ⟨m123, mF, hu1, hd1, h123, hF⟩ := sep_iff.mp hmem
    obtain ⟨m12, mE, hu2, hd2, h12, hE⟩ := sep_iff.mp h123
    obtain ⟨mC, mO, hu3, hd3, hC, hO⟩ := sep_iff.mp h12
    have hCore : LkLiveHeapInvCore rt H mC := ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hC⟩
    have t : (LkLiveHeapInvCore rt H ⋆ (Eq mO ⋆ (Eq mE ⋆ Eq mF))) m := by
      have s : (((LkLiveHeapInvCore rt H ⋆ Eq mO) ⋆ Eq mE) ⋆ Eq mF) m :=
        sep_iff.mpr ⟨m123, mF, hu1, hd1,
          sep_iff.mpr ⟨m12, mE, hu2, hd2, sep_iff.mpr ⟨mC, mO, hu3, hd3, hCore, rfl⟩, rfl⟩, rfl⟩
      simpa only [sep_assoc] using s
    exact ⟨_, t⟩
  have hEo : ∃ eo, H o = some eo := (hInH H hCoreM hpin).resolve_left (fun h => htriv (Or.inl h))
    |>.resolve_left (fun h => htriv (Or.inr h))
  obtain ⟨eo, heo⟩ := hEo
  have hHdrEq : hdr = eo.hdr := by
    obtain ⟨F0, hF0⟩ := hCoreM
    obtain ⟨Fo, hoSep⟩ := lkLiveHeapInv_obj_sep ⟨F0, hF0⟩ heo
    dsimp only [LkHeapObj.atPtr] at hoSep; rw [sep_assoc] at hoSep
    exact upHdrAt_det ⟨R, hm⟩ ⟨_, hoSep⟩
  subst hHdrEq
  have hrcNe : (lkIncRcN eo.hdr 1).rc ≠ 0#32 := lkIncRcN_ne_zero (hwf o eo heo).2.2.2.1
  have hhdrForm : lkIncRcN eo.hdr 1 = { eo.hdr with rc := (lkIncRcN eo.hdr 1).rc } := by
    obtain ⟨ht, hoth, hcs⟩ := lkIncRcN_fields_env eo.hdr 1
    cases h1 : lkIncRcN eo.hdr 1
    rw [h1] at ht hoth hcs; dsimp only at ht hoth hcs
    subst ht; subst hoth; subst hcs; rfl
  let H' := H.insert o { eo with hdr := { eo.hdr with rc := (lkIncRcN eo.hdr 1).rc } }
  have hLeSt : LkHeapLeSticky H H' := by
    have := lkHeapLeSticky_of_inc heo; rwa [hhdrForm] at this
  have hmemP : o ∈ addrsH := (hdom o).mp ⟨eo, heo⟩
  let Pout := (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
    (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
     (if cap = 0#64 then emp
      else lkEnvSlots es slots ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F
  have h1 : (lkHeapObjsMem H addrsH ⋆ Pout) m := by
    have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F) =
      (lkHeapObjsMem H addrsH ⋆ Pout) := by dsimp only [Pout]; ac_rfl
    exact e ▸ hmem
  have hm'' :
      (LeanObjHdr.bytesRep.atPtr o { eo.hdr with rc := (lkIncRcN eo.hdr 1).rc } ⋆ Eq mR) m' :=
    hhdrForm ▸ hm'
  have h2 := lkHeapObjsMem_replace_hdr_env (rc' := (lkIncRcN eo.hdr 1).rc) hnd hmemP heo h1 hmR hm''
  have hmem' : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H' addrsH) ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
      F) m' := by
    have e : (lkHeapObjsMem H' addrsH ⋆ Pout) =
      ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H' addrsH) ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
       F) := by dsimp only [Pout]; ac_rfl
    exact e ▸ h2
  refine ⟨H', regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
    slots, entAlloc, F, hMono H H' hLeSt hpin, hnd, ?_, ?_, hne, hqi, htl, hsl, hc0, hcne, hcnt,
    hpwf, ?_, ?_, hun0, hopsNi, henvNi, hdelL, hentNi, ?_, hmem'⟩
  · intro q; by_cases hqo : q = o
    · subst hqo; simp [H', LkHeapMap.insert, hmemP]
    · simp [H', LkHeapMap.insert, hqo, hdom q]
  · intro q oq hq; by_cases hqo : q = o
    · subst hqo; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      have w := hwf q eo heo
      have hpayWf : eo.pay.Wf { eo.hdr with rc := (lkIncRcN eo.hdr 1).rc } eo.cap := by
        cases hp : eo.pay <;> rw [hp] at w <;> exact w.2.2.2.2.2.1
      exact ⟨w.1, w.2.1, w.2.2.1, hrcNe, w.2.2.2.2.1, hpayWf,
        fun objs sc hp => w.2.2.2.2.2.2.1 objs sc hp, w.2.2.2.2.2.2.2⟩
    · simp only [H', LkHeapMap.insert, hqo, ↓reduceIte] at hq; exact hwf q oq hq
  · intro ent hent hst
    obtain ⟨nm, ci, hnm, hh, hci, hcnm, hf⟩ := hsnd ent hent hst
    exact ⟨nm, ci, liveNameIn_mono hLeSt.1 hnm, hh, liveCInfoIn_mono hLeSt.1 hci, hcnm, hf⟩
  · intro nm ci hf
    obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := hcmp nm ci hf
    exact ⟨ent, hent, hst, liveNameIn_mono hLeSt.1 hnm, hh, liveCInfoIn_mono hLeSt.1 hci⟩
  · intro hqt hqif
    obtain ⟨h48, hdcLt, hdsNi, hLiveEq⟩ := hqg hqt hqif
    refine ⟨fun q oq hq => ?_, hdcLt, hdsNi, hLiveEq⟩
    by_cases hqo : q = o
    · subst hqo; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
      subst hq; exact h48 q eo heo
    · simp only [H', LkHeapMap.insert, hqo, ↓reduceIte] at hq; exact h48 q oq hq

theorem lkIncSpec_denEnv_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr o : BitVec 64} {pinned : LkHeapMap → Prop} {lkenv : LkEnv}
    {m : Mem 64} {Q : Post []}
    (hMono : StickyMonoPred pinned)
    (hEnv : univAddDeclDenEnv rt addrs opsPtr pinned m envPtr lkenv)
    (hIn : o = 0#64 ∨ isTaggedScalar o = true ∨
      ∀ H, LkLiveHeapInv rt H m → (∃ eo, H o = some eo) ∨ True)
    (hInH : ∀ H, (∃ F, (LkLiveHeapInvCore rt H ⋆ F) m) →
      pinned H → o = 0#64 ∨ isTaggedScalar o = true ∨ ∃ eo, H o = some eo)
    (hInc : lkIncSpec (o, ()) m Q (fun _ _ _ _ => False)) :
    lkIncSpec (o, ()) m
      (fun () m' => Q () m' ∧ univAddDeclDenEnv rt addrs opsPtr pinned m' envPtr lkenv)
      (fun _ _ _ _ => False) :=
  lkIncSpec_denEnvCore_step hMono hEnv hIn hInH hInc

/-! ## 3. Complete 10/10 `CValHeapFaithful` Instantiation (`univAddDeclDen_cvalHeapFaithful`) -/

/-- Fast kernel-verified non-membership helper for `lkAddDeclIndFullFns.map Fn.name`. -/
theorem notin_lkAddDeclIndFullFns_of_any_false (f : Sym)
    (h : lkAddDeclIndFullFns.any (fun fn => fn.name == f) = false) :
    f ∉ lkAddDeclIndFullFns.map Fn.name := by
  intro hm
  obtain ⟨fn, hfn, hnm⟩ := List.mem_map.mp hm
  have ht : lkAddDeclIndFullFns.any (fun fn => fn.name == f) = true :=
    List.any_eq_true.mpr ⟨fn, hfn, beq_iff_eq.mpr hnm⟩
  rw [ht] at h; cases h

/-- Discharges ALL 10 fields of `DeclCicBridgeCore.CValHeapFaithful` (`DeclCicBridgeCore.lean:442`)
directly on `univAddDeclDen` (`UnivHeapDen.LkConcreteHeapDen.toLkHeapDenWith`)! -/
theorem univAddDeclDen_cvalHeapFaithful
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr cvalPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal} {pinned : LkHeapMap → Prop}
    (hExt : AddDeclCoreExtCompat Γext)
    (hCVal : ∀ H, pinned H → StickyCValIn H cvalPtr cv) :
    CValHeapFaithful
      (univAddDeclDen rt addrs opsPtr env lkenv cv.levelParams pinned)
      addrs
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      rt pool envPtr cvalPtr opsPtr env lkenv cv where
  ops_slot := by
    intro m off fnPtr R hEnv hCell
    obtain ⟨_, errBuf, pad, F, _, _, _, hcomb⟩ := univAddDeclDenEnv_to_core hEnv
    dsimp only [lkAddDeclTcOpsMem] at hcomb
    have h1 : UpCell64 m (opsPtr + off) fnPtr := ⟨R, hCell⟩
    have h0 : UpCell64 m opsPtr addrs.checkFn := by sep_pick hcomb
    have h8 : UpCell64 m (opsPtr + 8#64) addrs.ensureSortFn := by sep_pick hcomb
    have h16 : UpCell64 m (opsPtr + 16#64) addrs.isPropFn := by sep_pick hcomb
    have h24 : UpCell64 m (opsPtr + 24#64) addrs.isDefEqFn := by sep_pick hcomb
    have h32 : UpCell64 m (opsPtr + 32#64) addrs.addIndFn := by sep_pick hcomb
    have h40 : UpCell64 m (opsPtr + 40#64) addrs.tcCtx := by sep_pick hcomb
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · subst h; rw [BitVec.add_zero] at h1; exact upCell64_det h1 h0
    · subst h; exact upCell64_det h1 h8
    · subst h; exact upCell64_det h1 h16
    · subst h; exact upCell64_det h1 h24
    · subst h; exact upCell64_det h1 h32
    · subst h; exact upCell64_det h1 h40
  err_zero_stable := by
    intro m mw mR oldE hEnv hm hmw
    have hStRep : ∀ H, stickyHeapOf rt opsPtr m H → stickyHeapOf rt opsPtr mw H := by
      intro H ⟨hst, errB, F0, hsep⟩
      have h1 : ((LkLiveHeapInvCore rt H ⋆ F0) ⋆ cell (t := i32) (opsPtr + 48#64) errB) m := by
        have e : (LkLiveHeapInvCore rt H ⋆ cell (t := i32) (opsPtr + 48#64) errB ⋆ F0) =
          ((LkLiveHeapInvCore rt H ⋆ F0) ⋆ cell (t := i32) (opsPtr + 48#64) errB) := by ac_rfl
        exact e ▸ hsep
      have h2 := sep_cell32_replace h1 hm hmw
      have e2 : ((LkLiveHeapInvCore rt H ⋆ F0) ⋆ cell (t := i32) (opsPtr + 48#64) 0#32) =
        (LkLiveHeapInvCore rt H ⋆ cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ F0) := by ac_rfl
      exact ⟨hst, 0#32, F0, e2 ▸ h2⟩
    refine ⟨?_, fun p e ⟨H, hH, he⟩ => ⟨H, hStRep H hH, he⟩,
      fun p v ⟨H, eE, hH, he, htr⟩ => ⟨H, eE, hStRep H hH, he, htr⟩,
      fun p l ⟨H, hH, hl⟩ => ⟨H, hStRep H hH, hl⟩⟩
    rcases hEnv with ⟨H, regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi,
      tl, slots, entAlloc, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf,
      hsnd, hcmp, hun0, hopsNi, henvNi, hdelL, hentNi, hqg, hmem⟩
    let opsNoErr : Mem 64 → Prop :=
      cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
      cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
      cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
      cell (t := i32) (opsPtr + 52#64) pad
    rw [lkAddDeclTcOpsMem_split_err_env] at hmem
    let Prest := (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
      opsNoErr ⋆
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F
    have h1 : (Prest ⋆ cell (t := i32) (opsPtr + 48#64) errBuf) m := by
      have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
          (opsNoErr ⋆ cell (t := i32) (opsPtr + 48#64) errBuf) ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
          F) = (Prest ⋆ cell (t := i32) (opsPtr + 48#64) errBuf) := by dsimp only [Prest]; ac_rfl
      exact e ▸ hmem
    have h2 := sep_cell32_replace h1 hm hmw
    have hmem' : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 pad ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
        F) mw := by
      rw [lkAddDeclTcOpsMem_split_err_env]
      have e : (Prest ⋆ cell (t := i32) (opsPtr + 48#64) 0#32) =
        ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
         (opsNoErr ⋆ cell (t := i32) (opsPtr + 48#64) 0#32) ⋆
         (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
         F) := by dsimp only [Prest]; ac_rfl
      exact e ▸ h2
    exact ⟨H, regs, live, rm, addrsH, 0#32, pad, es, cap, len, tomb, ver, upGen, qi, tl,
      slots, entAlloc, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf,
      hsnd, hcmp, hun0, hopsNi, henvNi, hdelL, hentNi, hqg, hmem'⟩
  cval_fields := by
    intro m nmP lpsP tyP R0 R1 R2 hEnv h0 h1 h2
    obtain ⟨H, _, _, _, hpin, hHeapOf, hInv, _⟩ := univAddDeclDenEnv_to_core hEnv
    obtain ⟨Hsub, hsub, hst, hcv⟩ := hCVal H hpin
    have hStH := univAddDeclDenEnv_sub_stickyHeapOf hHeapOf hsub hst
    have hInvSub : LkLiveHeapInv rt Hsub m := by
      obtain ⟨_, _, F', hf'⟩ := hStH; rw [sep_assoc] at hf'; exact ⟨_, hf'⟩
    rcases cv with ⟨nm, lps, ty⟩
    rcases hcv with ⟨np, lp, tp, hc, hnm, hlps, hty⟩
    obtain ⟨_, _, _, _, hobjs⟩ := liveCtor_extract_hdr_objs hInvSub hc
    have en : nmP = np := upCell64_det ⟨R0, h0⟩ (by simpa using hobjs 0 (by simp))
    have el : lpsP = lp := upCell64_det ⟨R1, h1⟩
      (by have h := hobjs 1 (by simp); rwa [BitVec.add_assoc] at h)
    have et : tyP = tp := upCell64_det ⟨R2, h2⟩
      (by have h := hobjs 2 (by simp); rwa [BitVec.add_assoc] at h)
    subst en; subst el; subst et
    exact ⟨⟨Hsub, hStH, hnm⟩, ⟨Hsub, hStH, hlps⟩, ⟨Hsub, hStH, hty⟩⟩
  cval_lps_ty := by
    intro m lpsP tyP R1 R2 hEnv h1 h2
    obtain ⟨H, _, _, _, hpin, hHeapOf, _, _⟩ := univAddDeclDenEnv_to_core hEnv
    obtain ⟨Hsub, hsub, hst, hcv⟩ := hCVal H hpin
    have hStH := univAddDeclDenEnv_sub_stickyHeapOf hHeapOf hsub hst
    have hInvSub : LkLiveHeapInv rt Hsub m := by
      obtain ⟨_, _, F', hf'⟩ := hStH; rw [sep_assoc] at hf'; exact ⟨_, hf'⟩
    rcases cv with ⟨nm, lps, ty⟩
    rcases hcv with ⟨np, lp, tp, hc, _, hlps, hty⟩
    obtain ⟨_, _, _, _, hobjs⟩ := liveCtor_extract_hdr_objs hInvSub hc
    have el : lpsP = lp := upCell64_det ⟨R1, h1⟩
      (by have h := hobjs 1 (by simp); rwa [BitVec.add_assoc] at h)
    have et : tyP = tp := upCell64_det ⟨R2, h2⟩
      (by have h := hobjs 2 (by simp); rwa [BitVec.add_assoc] at h)
    subst el; subst et
    exact ⟨⟨Hsub, hStH, hlps⟩, ⟨Hsub, hStH, hty⟩⟩
  check_name_faithful := by
    intro nmP m Q hEnv hNm hSpec
    dsimp only [lkCheckNameSpec] at hSpec ⊢
    by_cases hb : envPtr = 0#64 ∨ nmP = 0#64
    · rw [ite_eq_left hb] at hSpec ⊢
      exact ⟨hSpec, fun h => absurd h (by decide)⟩
    rw [ite_eq_right hb] at hSpec ⊢
    dsimp only [lkCps, lkEnvContainsSpec, lkEnvFindRawSpec] at hSpec ⊢
    rw [ite_eq_right hb] at hSpec ⊢
    rcases hSpec with ⟨es, cap, upEnv, R1, hm1, hbr⟩
    refine ⟨es, cap, upEnv, R1, hm1, ?_⟩
    obtain ⟨H, regs, live, rm, addrsH, errBuf, pad, es0, cap0, len0, tomb0, ver0, upGen0, qi0,
      tl0, slots0, entAlloc0, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl0, hc0, hcne, hcnt0,
      hpwf0, hsnd0, hcmp0, hun0, hopsNi, henvNi, hdelL, hentNi, hqg, hmem0⟩ := hEnv
    have hInvH : LkLiveHeapInv rt H m := by
      obtain ⟨m123, mF, hu1, hd1, h123, hF⟩ := sep_iff.mp hmem0
      obtain ⟨m12, mE, hu2, hd2, h12, hE⟩ := sep_iff.mp h123
      obtain ⟨mC, mO, hu3, hd3, hC, hO⟩ := sep_iff.mp h12
      have hCore : LkLiveHeapInvCore rt H mC := ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hC⟩
      have t : (LkLiveHeapInvCore rt H ⋆ (Eq mO ⋆ (Eq mE ⋆ Eq mF))) m := by
        have s : (((LkLiveHeapInvCore rt H ⋆ Eq mO) ⋆ Eq mE) ⋆ Eq mF) m :=
          sep_iff.mpr ⟨m123, mF, hu1, hd1,
            sep_iff.mpr ⟨m12, mE, hu2, hd2, sep_iff.mpr ⟨mC, mO, hu3, hd3, hCore, rfl⟩, rfl⟩, rfl⟩
        simpa only [sep_assoc] using s
      exact ⟨_, t⟩
    have hEnvBack : univAddDeclDenEnv rt addrs opsPtr pinned m envPtr lkenv :=
      ⟨H, regs, live, rm, addrsH, errBuf, pad, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0,
        slots0, entAlloc0, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl0, hc0, hcne, hcnt0, hpwf0,
        hsnd0, hcmp0, hun0, hopsNi, henvNi, hdelL, hentNi, hqg, hmem0⟩
    have hEC : es = es0 ∧ cap = cap0 ∧ upEnv = 0#64 := by
      have hEF : ∃ F0,
          (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F0) m := by
        sep_pick hmem0
      obtain ⟨F0, hF0⟩ := hEF; dsimp only [lkEnvFullMem, lkEnvStructMem] at hF0
      exact ⟨upCell64_det (by sep_pick hm1) (by sep_pick hF0),
        upCell64_det (by sep_pick hm1) (by sep_pick hF0),
        upCell64_det (by sep_pick hm1) (by sep_pick hF0)⟩
    obtain ⟨rfl, rfl, rfl⟩ := hEC
    by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hloc] at hbr ⊢
      rcases hbr with ⟨slots, kns, qnm, Rs, hpow, hclt, hsl, hms, hqnm, hmeta, hres⟩
      refine ⟨slots, kns, qnm, Rs, hpow, hclt, hsl, hms, hqnm, hmeta, ?_⟩
      cases hfs : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64))
          cap.toNat with
      | some j =>
        rw [hfs] at hres; dsimp only at hres ⊢
        by_cases hcj : (slots[j]!).cinfo ≠ 0#64
        · have h1 : (if (slots[j]!).cinfo ≠ 0#64 then (1#32 : BitVec 32) else 0#32) ≠ 0#32 := by
            rw [ite_eq_left hcj]; decide
          rw [ite_eq_left h1] at hres ⊢
          exact ⟨hres, fun h => absurd h (by decide)⟩
        · have hcj0 : (slots[j]!).cinfo = 0#64 := Classical.not_not.mp hcj
          -- Contradiction: `slots[j]` is USED so its `cinfo` is a live `LkConstInfo` (`≠ 0#64`)!
          exfalso
          obtain ⟨hj, hstj, _, _⟩ := lkEnvFindSlot_some_props hfs
          have hsEq : slots = slots0 := by
            have hS0 : ∃ F0, (lkEnvSlots es slots0 ⋆ F0) m := by
              rw [ite_eq_right hloc.1] at hmem0; sep_pick hmem0
            obtain ⟨F0, hF0⟩ := hS0
            exact lkEnvSlots_det (hsl.trans hsl0.symm) hms hF0
          subst hsEq
          obtain ⟨_, ci, _, _, hci, _, _⟩ := hsnd0 (slots[j]'hj) (List.getElem_mem hj) hstj
          have hciNe0 : (slots[j]'hj).cinfo ≠ 0#64 := by
            cases ci <;> exact hci.choose_spec.1.1
          have hget : slots[j]! = slots[j]'hj := by
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          rw [hget] at hcj0; exact hciNe0 hcj0
      | none =>
        rw [hfs] at hres; dsimp only at hres ⊢
        rw [ite_eq_left rfl] at hres ⊢
        simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hres ⊢
        refine ⟨hres, fun _ => ⟨?_, hEnvBack, fun _ _ h => h, fun _ _ h => h⟩⟩
        -- Prove `lkenv.find? cv.name = none` using `LkEnvProbeWf`!
        obtain ⟨Hn, hHn, hLiveNm⟩ := hNm
        have hInvN : LkLiveHeapInv rt Hn m := by
          obtain ⟨_, _, Fn, hfn⟩ := hHn; rw [sep_assoc] at hfn; exact ⟨_, hfn⟩
        have hqEq : cv.name = qnm := liveNameIn_eq_of_upNameAt hInvN hLiveNm hqnm
        subst hqEq
        have hsEq : slots = slots0 := by
          have hS0 : ∃ F0, (lkEnvSlots es slots0 ⋆ F0) m := by
            rw [ite_eq_right hloc.1] at hmem0; sep_pick hmem0
          obtain ⟨F0, hF0⟩ := hS0
          exact lkEnvSlots_det (hsl.trans hsl0.symm) hms hF0
        subst hsEq
        cases hfd : lkenv.find? cv.name with
        | none => rfl
        | some ci =>
          exfalso
          obtain ⟨ent, hent, hst, hnmE, hhE, _⟩ := hcmp0 cv.name ci hfd
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hent
          have hknsj : kns j = some cv.name := by
            have hmJ := hmeta j hj
            cases hkj : kns j with
            | none =>
              exfalso
              obtain ⟨nm', hkn, _⟩ := hmJ hst
              rw [hkj] at hkn; cases hkn
            | some kn =>
              obtain ⟨nm', hkn, _, hup⟩ := hmJ hst
              rw [hkj] at hkn; injection hkn with heqNm; subst heqNm
              rw [liveNameIn_eq_of_upNameAt hInvH hnmE hup]
          exact lkEnvFindSlot_ne_none_of_probeWf hloc.1 hpow hsl hpwf0 hj hst hhE hknsj hfs
    · rw [ite_eq_right hloc, ite_eq_left rfl] at hbr ⊢
      simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hbr ⊢
      refine ⟨hbr, fun _ => ⟨?_, hEnvBack, fun _ _ h => h, fun _ _ h => h⟩⟩
      have hcap0 : cap = 0#64 :=
        Classical.byContradiction fun hneC => hloc ⟨hneC, (hcne hneC).1⟩
      have hnil : slots0 = [] := List.eq_nil_of_length_eq_zero (by rw [hsl0, hcap0]; rfl)
      cases hfd : lkenv.find? cv.name with
      | none => rfl
      | some ci =>
        obtain ⟨ent, hent, _⟩ := hcmp0 cv.name ci hfd
        rw [hnil] at hent; cases hent
  check_dup_faithful := by
    intro lpsP xs m ⟨H, ⟨_, _, F0, hsep⟩, hlps⟩ hup
    rw [sep_assoc] at hsep
    exact (liveLpsIn_eq_of_lkUpNameListAt ⟨_, hsep⟩ hlps hup).symm
  struct_faithful := by
    intro eP eE m Q hEnv hExpr hCall
    obtain ⟨Q', hExtCall, hQ'⟩ := lkFullLayer3Base_unwrap_extern
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hCall
    obtain ⟨Q'', hSt, hQ''⟩ := hExt.struct_sound hExtCall
    refine lkFullLayer3Base_enter_extern
      (notin_lkAddDeclIndFullFns_of_any_false _ (by t_kernel_rfl)) (hExt.struct_enter ?_)
    rcases hSt with ⟨regs, live, mR, hm, hk⟩
    refine ⟨regs, live, mR, hm, fun rc regs' m1 hgeom hm1 => ?_⟩
    refine ⟨hQ' _ _ (hQ'' _ _ (hk rc regs' m1 hgeom hm1)), fun _ => ?_⟩
    obtain ⟨H0, hH0, hE0⟩ := hExpr
    refine ⟨liveExprIn_bvarBounded hE0, univAddDeclDenEnv_same_live hEnv hm hm1,
      ⟨H0, stickyHeapOf_same_live hH0 hm hm1, hE0⟩, ?_, ?_, ?_⟩
    · intro p l ⟨H1, hH1, hL1⟩; exact ⟨H1, stickyHeapOf_same_live hH1 hm hm1, hL1⟩
    · intro p e ⟨H1, hH1, hE1⟩; exact ⟨H1, stickyHeapOf_same_live hH1 hm hm1, hE1⟩
    · intro p v ⟨H1, e0, hH1, hE1, htr⟩
      exact ⟨H1, e0, stickyHeapOf_same_live hH1 hm hm1, hE1, htr⟩
  expr_data_faithful := by
    intro eP eE hdr d R m ⟨H, ⟨_, _, F0, hsep⟩, hE⟩ hm
    rw [sep_assoc] at hsep
    exact liveExprIn_data_eq ⟨_, hsep⟩ hE hm
  dec_preserves_env := by
    intro o m Q hEnv ⟨v, H, eE, ⟨hst, _, F0, hsep⟩, hE, _⟩ hDec
    rw [sep_assoc] at hsep
    have hInv : LkLiveHeapInv rt H m := ⟨_, hsep⟩
    have hHo : ∃ eo, H o = some eo := by
      cases eE with
      | bvar _ => rcases hE with ⟨_, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
                  · exact ⟨eo, heo⟩
                  · cases hp
      | fvar _ | mvar _ | lit _ =>
        rcases hE with ⟨_, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _⟩
        · exact ⟨eo, heo⟩
        · cases hp
      | sort _ =>
        rcases hE with ⟨_, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
        · exact ⟨eo, heo⟩
        · cases hp
      | const _ _ =>
        rcases hE with ⟨_, _, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _, _, _⟩
        · exact ⟨eo, heo⟩
        · cases hp
      | app _ _ | mdata _ _ =>
        rcases hE with ⟨_, _, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
        · exact ⟨eo, heo⟩
        · cases hp
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases hE with ⟨_, _, _, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _, _, _⟩
        · exact ⟨eo, heo⟩
        · cases hp
      | letE _ _ _ _ _ =>
        rcases hE with ⟨_, _, _, _, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _, _, _, _⟩
        · exact ⟨eo, heo⟩
        · cases hp
    obtain ⟨eo, heo⟩ := hHo
    have hNoop := lkDecCoreSpec_sticky_noop hInv heo (hst o eo heo) hDec
    exact lkDecCoreSpec_mono _ _ _ _ _ _ hNoop fun r m1 ⟨hq, hm1⟩ => by
      subst hm1
      exact ⟨hq, hEnv, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  ty_denV := by
    intro m tyP ty' _ ⟨H, hH, hE⟩ htr
    exact ⟨H, cv.type, hH, hE, htr⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 NotInLive
#assert_std3 IntervalNotInLive
#assert_std3 StickyHeap
#assert_std3 LkHeapSub
#assert_std3 LkHeapLeSticky
#assert_std3 LkHeapLeSticky.refl
#assert_std3 LkHeapLeSticky.trans
#assert_std3 StickyMonoPred
#assert_std3 StickyCValIn
#assert_std3 lkHeapSub_push_sticky
#assert_std3 stickyCValIn_mono
#assert_std3 stickyHeapOf
#assert_std3 univAddDeclDenEnvCore
#assert_std3 univAddDeclDenEnv
#assert_std3 univAddDeclDenVExpr
#assert_std3 univAddDeclDen
#assert_std3 lkLiveHeapInvCore_submap
#assert_std3 univAddDeclDenEnvCore_to_core
#assert_std3 univAddDeclDenEnv_to_core
#assert_std3 univAddDeclDenEnv_sub_stickyHeapOf
#assert_std3 lkIncRcN_ne_zero
#assert_std3 lkHeapLeSticky_of_inc
#assert_std3 lkHeapLeSticky_of_dec
#assert_std3 lkDecCoreSpec_nonLastRef_step
#assert_std3 lkDecCoreSpec_sticky_noop
#assert_std3 univAddDeclDenEnvCore_same_live
#assert_std3 univAddDeclDenEnv_same_live
#assert_std3 stickyHeapOf_same_live
#assert_std3 lkEnvRehashSpec_denEnvCore_step
#assert_std3 lkEnvRehashSpec_denEnv_step
#assert_std3 lkIncSpec_denEnvCore_step
#assert_std3 lkIncSpec_denEnv_step
#assert_std3 notin_lkAddDeclIndFullFns_of_any_false
#assert_std3 univAddDeclDen_cvalHeapFaithful

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv
