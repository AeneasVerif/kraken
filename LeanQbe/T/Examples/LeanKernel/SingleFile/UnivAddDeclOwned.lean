/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
public import LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared ST Ownership, Hash-Table Well-Formedness, & `KeepMeta` Framing (`UnivAddDeclOwned`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) shared leaf imported by both
`SF-3b` (`UnivAddDeclIndWpBase`) and `SF-3a` (`UnivAddDeclCoreWp*`):

1. **Open-Addressing `LkEnv` Table Well-Formedness (`LkEnvProbeWf`, `lkEnvLiveMemWf`,
   `SfEnvLiveCoreAt`, `SfEnvLiveCore`, `sfConcreteHeapDen`):**
   - Strengthens `UnivHeapDen.lkEnvLiveMem` with `LkEnvProbeWf`, `lkEnvCountUsed = len`, power-of-2
     `cap`, unused-slot `ent.name = 0#64`, deterministic `allocCap (cap * 32)` tail padding,
     `LkDelStackIdleMem`, and `live entries = some (allocCap (cap * 32))`.
   - Zero `IntervalNotInLive`, zero `StickyHeap`, zero `p < 2^48`, zero `mpzBuf? = none`, zero
     exact `live` equality — permits arbitrary `extraLive` allocations (`opsPtr`, `envPtr`,
     `ctxRaw`, `stRaw`, `decls`, `LkTcState`) live in `rt->mh`!
2. **ST Refcount Ownership & Freeing DAG Certificate (`TempDagWf`, `TempDagPost`,
   `OwnedDropChain`, `SfProtected`, `sfOpsDenOwnFramed`):**
   - Models normal ST refcounts (`1 ≤ rc < 2^31`) including genuinely freeing `rc = 1` temporaries
     via `TempDagWf` / `LkWorklistDrop` / `LkWorklistDropOomSafe`, shared `rc ≥ 2` in-place
     decrements, and tagged scalars.
3. **`MultiHeap` Frame Preservation (`KeepMetaOnFrame`, `SfHeapLivePres`):**
   - Unifies `KeepMeta` preservation across `rehash`, `alloc`, `inc`, and freeing `lk_dec` for both
     `fun _ => True` and Wave-C's concrete `SfScratchOwned`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclOwned leaked arch imports: {arch.toList}"

public section

/-! ## 1. `LkEnv` Slot Conversion, Linear-Probing Invariant, & `lkEnvLiveMemWf` -/

/-- Conversion between `Env.Spec.LkEnvEntryVal` and `Env.ProofsEnv.LkEnvSlot`. -/
@[expose] def entryToSlot (e : LkEnvEntryVal) : LkEnvSlot :=
  ⟨e.name, e.hash, e.cinfo, e.state⟩

/-- Inverse conversion between `Env.ProofsEnv.LkEnvSlot` and `Env.Spec.LkEnvEntryVal`. -/
@[expose] def slotToEntry (s : LkEnvSlot) : LkEnvEntryVal :=
  ⟨s.name, s.hash, s.cinfo, s.state⟩

theorem slotToEntry_entryToSlot (e : LkEnvEntryVal) : slotToEntry (entryToSlot e) = e := rfl
theorem entryToSlot_slotToEntry (s : LkEnvSlot) : entryToSlot (slotToEntry s) = s := rfl

theorem lkEnvEntriesMem_eq_lkEnvSlots (base : BitVec 64) (slots : List LkEnvEntryVal) :
    lkEnvEntriesMem base slots = lkEnvSlots base (slots.map entryToSlot) := by
  induction slots generalizing base with
  | nil => rfl
  | cons e es ih =>
    simp only [lkEnvEntriesMem, List.map_cons, lkEnvSlots, LkEnvEntryVal.atPtr, LkEnvSlot.atPtr,
      entryToSlot]
    rw [ih]

theorem lkEnvSlots_eq_lkEnvEntriesMem (base : BitVec 64) (slots : List LkEnvSlot) :
    lkEnvSlots base slots = lkEnvEntriesMem base (slots.map slotToEntry) := by
  rw [lkEnvEntriesMem_eq_lkEnvSlots, List.map_map]
  have h : entryToSlot ∘ slotToEntry = id := by funext s; rfl
  rw [h, List.map_id]

/-- Cyclic linear-probe distance from `start % cap` to `target` modulo `cap`. -/
@[expose] def probeDist (cap start target : Nat) : Nat :=
  (target + cap - start % cap) % cap

/-- Open-addressed linear-probing completeness invariant: every `USED` slot `slots[j]` has no
`EMPTY` (`(state &&& 3#64) = 0#64`) slot strictly before `j` on the cyclic probe path from
`slots[j].hash.toNat % slots.length`. -/
@[expose] def LkEnvProbeWf (slots : List LkEnvSlot) : Prop :=
  ∀ (j : Nat) (hj : j < slots.length),
    (slots[j].state &&& 3#64) = 1#64 →
    let cap := slots.length
    let start := slots[j].hash.toNat % cap
    ∀ (d : Nat), d < probeDist cap start j →
      ((slots[(start + d) % cap]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le j) hj))).state &&&
        3#64) ≠ 0#64

theorem lkEnvProbeWf_nil : LkEnvProbeWf [] := fun _ hj => by cases hj

theorem lkEnvProbeWf_replicate_empty (n : Nat) :
    LkEnvProbeWf (List.replicate n LkEnvSlot.empty) := by
  intro j hj hu
  rw [List.getElem_replicate] at hu
  exact absurd hu (by decide)

/-- Idle (`delLen = 0`) spatial footprint of `rt->del_stack`: `emp` when `delCap = 0`, or the
exact allocated buffer `[delStack, delStack + dsCapBytes)` (`live delStack = some dsCapBytes`)
when `0 < delCap`. -/
@[expose] def LkDelStackIdleMem (rm : LkRtMeta) (live : AllocMap) : Mem 64 → Prop :=
  fun m =>
    rm.delLen = 0 ∧
    (rm.delCap = 0 → rm.delStack = 0#64 ∧ emp m) ∧
    (0 < rm.delCap →
      ∃ (dsRest : List (BitVec 64)) (dsCapBytes : Nat),
        rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
        rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧
        dsRest.length = rm.delCap ∧
        (array64 rm.delStack dsRest ⋆
         region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8))
           (dsCapBytes - rm.delCap * 8)) m)

/-- Well-formed open-addressed `LkEnv` spatial footprint (`64` B struct + slot array + allocator
tail padding `allocCap (cap * 32) - cap * 32`), strengthening `UnivHeapDen.lkEnvLiveMem` with
`LkEnvProbeWf`, `lkEnvCountUsed = len`, power-of-2 `cap`, and unused-slot zero names. -/
@[expose] def lkEnvLiveMemWf (H : LkHeapMap) (envPtr : BitVec 64) (lkenv : LkEnv)
    (m : Mem 64) : Prop :=
  envPtr ≠ 0#64 ∧
  ∃ (entries cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32)
    (slots : List LkEnvSlot),
    ((qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ tl.toNat = lkenv.trustLevel ∧
    slots.length = cap.toNat ∧
    (cap = 0#64 → entries = 0#64 ∧ len = 0#64) ∧
    (cap ≠ 0#64 → entries ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
      cap.toNat * 32 ≤ allocCap (cap.toNat * 32) ∧ allocCap (cap.toNat * 32) ≤ 2 ^ 64) ∧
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
    (lkEnvFullMem envPtr entries cap len tomb qi tl ver 0#64 upGen ⋆
     (if cap = 0#64 then emp
      else lkEnvSlots entries slots ⋆
           region (entries + BitVec.ofNat 64 (cap.toNat * 32))
             (allocCap (cap.toNat * 32) - cap.toNat * 32))) m

theorem lkEnvLiveMemWf_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {envPtr : BitVec 64} {lkenv : LkEnv} {m : Mem 64}
    (hLe : LkHeapLeOn S H H') (hCl : HeapClosed H S)
    (hCov : ∀ (entries cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32)
      (slots : List LkEnvSlot),
      (lkEnvFullMem envPtr entries cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots entries slots ⋆
             region (entries + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32))) m →
      ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 → S ent.name ∧ S ent.cinfo)
    (hEnv : lkEnvLiveMemWf H envPtr lkenv m) :
    lkEnvLiveMemWf H' envPtr lkenv m := by
  rcases hEnv with ⟨hne, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp, hunu, hm⟩
  have hS := hCov es cap len tomb ver upGen qi tl slots hm
  refine ⟨hne, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hqi, htl, hsl, hc0, hcne, hcnt, hpwf, ?_, ?_, hunu, hm⟩
  · intro ent hmem hst
    obtain ⟨nm, ci, hnm, hh, hci, hcn, hf⟩ := hsnd ent hmem hst
    have ⟨hSn, hSc⟩ := hS ent hmem hst
    exact ⟨nm, ci, liveNameIn_mono_on hLe hCl hSn hnm, hh,
      liveCInfoIn_mono_on hLe hCl hSc hci, hcn, hf⟩
  · intro nm ci hf
    obtain ⟨ent, hmem, hst, hnm, hh, hci⟩ := hcmp nm ci hf
    have ⟨hSn, hSc⟩ := hS ent hmem hst
    exact ⟨ent, hmem, hst, liveNameIn_mono_on hLe hCl hSn hnm, hh,
      liveCInfoIn_mono_on hLe hCl hSc hci⟩

theorem lkEnvLiveMemWf_mono {H H' : LkHeapMap} {envPtr : BitVec 64} {lkenv : LkEnv} {m : Mem 64}
    (hLe : H ⊆_heap H') (hEnv : lkEnvLiveMemWf H envPtr lkenv m) :
    lkEnvLiveMemWf H' envPtr lkenv m :=
  lkEnvLiveMemWf_mono_on hLe.to_on (heapClosed_true H) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨trivial, trivial⟩) hEnv

theorem lkEnvLiveMemWf_to_lkEnvLiveMem {H : LkHeapMap} {envPtr : BitVec 64} {lkenv : LkEnv}
    {F : Mem 64 → Prop} {m : Mem 64}
    (h : (lkEnvLiveMemWf H envPtr lkenv ⋆ F) m) :
    ∃ F' : Mem 64 → Prop, (lkEnvLiveMem H envPtr lkenv ⋆ F') m := by
  obtain ⟨m1, m2, hu, hd, hWf, hF⟩ := sep_iff.mp h
  rcases hWf with ⟨hne, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hqi, htl, hsl, _, hcne, _, _, hsnd, hcmp, _, hm1⟩
  have hmemAll : ((lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp
       else lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32))
              (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq m2) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, rfl⟩
  have hLiveTail :
      ((lkEnvStructMem envPtr es cap len tomb qi tl ⋆
        cell64 (envPtr + 40#64) ver ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
        cell64 (envPtr + 56#64) upGen ⋆
        (if cap = 0#64 then emp else lkEnvEntriesMem es (slots.map slotToEntry))) ⋆
       ((if cap = 0#64 then emp
         else region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆ Eq m2)) m := by
    by_cases hc : cap = 0#64
    · subst hc
      simp only [↓reduceIte, sep_emp, lkEnvFullMem] at hmemAll ⊢
      rw [sep_comm emp (Eq m2), sep_emp]
      exact hmemAll
    · simp only [hc, ↓reduceIte, lkEnvFullMem, lkEnvSlots_eq_lkEnvEntriesMem] at hmemAll ⊢
      fperm hmemAll
  obtain ⟨mA, mB, huA, hdA, hA, _⟩ := sep_iff.mp hLiveTail
  refine ⟨Eq mB, sep_iff.mpr ⟨mA, mB, huA, hdA, ?_, rfl⟩⟩
  refine ⟨hne, es, cap, len, tomb, ver, upGen, qi, tl, slots.map slotToEntry,
    hqi, htl, by simp [hsl], fun hcn => (hcne hcn).1, ?_, ?_, hA⟩
  · intro ent hmem hst
    obtain ⟨s, hsMem, rfl⟩ := List.mem_map.mp hmem
    exact hsnd s hsMem hst
  · intro nm ci hf
    obtain ⟨s, hsMem, hst, hnm, hh, hci⟩ := hcmp nm ci hf
    exact ⟨slotToEntry s, List.mem_map.mpr ⟨s, hsMem, rfl⟩, hst, hnm, hh, hci⟩

/-- Concrete `LkConcreteHeapDen rt` using well-formed hash-table `lkEnvLiveMemWf`! -/
@[expose] def sfConcreteHeapDen (rt : BitVec 64) : LkConcreteHeapDen rt :=
  { lkConcreteHeapDen rt with denEnvMem := lkEnvLiveMemWf }

/-- Exact unframed `LkLiveHeapInvCore rt H ⋆ LkDelStackIdleMem rm live ⋆ lkEnvLiveMemWf`
parametrized by explicit table parameters `(entries, cap, len, tomb, ver, upGen, qi, tl, slots)`
so `denEnv` and `denOwn` refer to the exact same `(H, slots)`.
NO `IntervalNotInLive`, NO `StickyHeap`, NO `p < 2^48`, NO `mpzBuf? = none`, NO exact `live`
equality! -/
@[expose] def SfEnvLiveCoreAt (rt : BitVec 64) (H : LkHeapMap) (envPtr : BitVec 64)
    (lkenv : LkEnv) (entries cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32)
    (slots : List LkEnvSlot) (m : Mem 64) : Prop :=
  ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrsH : List (BitVec 64)),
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
      cap.toNat * 32 ≤ allocCap (cap.toNat * 32) ∧ allocCap (cap.toNat * 32) ≤ 2 ^ 64 ∧
      live entries = some (allocCap (cap.toNat * 32))) ∧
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
    ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
     LkDelStackIdleMem rm live ⋆
     (lkEnvFullMem envPtr entries cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp
       else lkEnvSlots entries slots ⋆
            region (entries + BitVec.ofNat 64 (cap.toNat * 32))
              (allocCap (cap.toNat * 32) - cap.toNat * 32)))) m

/-- Existentially-packaged `SfEnvLiveCoreAt` (hiding internal hash-table representation). -/
@[expose] def SfEnvLiveCore (rt : BitVec 64) (H : LkHeapMap) (envPtr : BitVec 64)
    (lkenv : LkEnv) (m : Mem 64) : Prop :=
  ∃ (entries cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot),
    SfEnvLiveCoreAt rt H envPtr lkenv entries cap len tomb ver upGen qi tl slots m

theorem sfEnvLiveCore_to_liveHeap_envWf {rt : BitVec 64} {H : LkHeapMap}
    {envPtr : BitVec 64} {lkenv : LkEnv} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (SfEnvLiveCore rt H envPtr lkenv ⋆ F) m) :
    ∃ F' : Mem 64 → Prop, (LkLiveHeapInvCore rt H ⋆ lkEnvLiveMemWf H envPtr lkenv ⋆ F') m := by
  obtain ⟨m1, m2, hu, hd, ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots,
    regs, live, rm, addrsH, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne,
    hcnt, hpwf, hsnd, hcmp, hunu, hm1⟩, _⟩ := sep_iff.mp h
  have h1 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
      ((lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
      (LkDelStackIdleMem rm live ⋆ Eq m2))) m := by
    have t : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
        LkDelStackIdleMem rm live ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆ Eq m2) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hm1, rfl⟩
    fperm t
  refine ⟨LkDelStackIdleMem rm live ⋆ Eq m2, ?_⟩
  have h2 := sep_mono (P' := LkLiveHeapInvCore rt H)
    (fun _ hc => ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hc⟩) h1
  have h3 := sep_mono_r
    (Q' := lkEnvLiveMemWf H envPtr lkenv ⋆ (LkDelStackIdleMem rm live ⋆ Eq m2))
    (fun _ he => sep_mono (P' := lkEnvLiveMemWf H envPtr lkenv)
      (fun _ hmE => ⟨hne, es, cap, len, tomb, ver, upGen, qi, tl, slots, hqi, htl, hsl, hc0,
        fun hcn => ⟨(hcne hcn).1, (hcne hcn).2.1, (hcne hcn).2.2.1, (hcne hcn).2.2.2.1,
          (hcne hcn).2.2.2.2.1⟩, hcnt, hpwf, hsnd, hcmp, hunu, hmE⟩) he) h2
  fperm h3

theorem sfEnvLiveCore_to_liveHeap_env {rt : BitVec 64} {H : LkHeapMap}
    {envPtr : BitVec 64} {lkenv : LkEnv} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (SfEnvLiveCore rt H envPtr lkenv ⋆ F) m) :
    ∃ F' : Mem 64 → Prop, (LkLiveHeapInvCore rt H ⋆ lkEnvLiveMem H envPtr lkenv ⋆ F') m := by
  obtain ⟨F1, h1⟩ := sfEnvLiveCore_to_liveHeap_envWf h
  have hswap : (LkLiveHeapInvCore rt H ⋆ (lkEnvLiveMemWf H envPtr lkenv ⋆ F1)) m := by fperm h1
  obtain ⟨mC, mEF, huC, hdC, hC, hEF⟩ := sep_iff.mp hswap
  obtain ⟨F3, hEF'⟩ := lkEnvLiveMemWf_to_lkEnvLiveMem hEF
  have hres : (LkLiveHeapInvCore rt H ⋆ (lkEnvLiveMem H envPtr lkenv ⋆ F3)) m :=
    sep_iff.mpr ⟨mC, mEF, huC, hdC, hC, hEF'⟩
  exact ⟨F3, by fperm hres⟩

/-! ## 2. `MultiHeap` Frame Preservation (`KeepMetaOnFrame`, `SfHeapLivePres`) -/

/-- `KeepMeta` only depends on `MultiHeapInv rt`'s live entries for pointers whose base byte lies
inside `Frame` (e.g. `region opsPtr 56 ⋆ ExtFrame` containing `opsRaw`, `ctxRaw`, `stRaw`).
Automatically preserved by `lk_env_rehash`, fresh `alloc`, `lk_inc`, and freeing `lk_dec` of
disjoint temporaries, and inhabited by BOTH `fun _ => True` and Wave-C's `SfScratchOwned`! -/
@[expose] def KeepMetaOnFrame (rt : BitVec 64) (Frame KeepMeta : Mem 64 → Prop) : Prop :=
  ∀ {regs1 regs2 : List RegionEntry} {live1 live2 : AllocMap}
    {mF m1 m2 : Mem 64} {R1 R2 : Mem 64 → Prop},
    Frame mF →
    (MultiHeapInv rt regs1 live1 ⋆ Eq mF ⋆ R1) m1 →
    (MultiHeapInv rt regs2 live2 ⋆ Eq mF ⋆ R2) m2 →
    (∀ p c, live1 p = some c → p ∈ mF → live2 p = some c) →
    KeepMeta m1 → KeepMeta m2

theorem keepMetaOnFrame_true (rt : BitVec 64) (Frame : Mem 64 → Prop) :
    KeepMetaOnFrame rt Frame (fun _ => True) :=
  fun _ _ _ _ _ => trivial

theorem keepMetaOnFrame_and {rt : BitVec 64} {Frame K1 K2 : Mem 64 → Prop}
    (h1 : KeepMetaOnFrame rt Frame K1) (h2 : KeepMetaOnFrame rt Frame K2) :
    KeepMetaOnFrame rt Frame (fun m => K1 m ∧ K2 m) :=
  fun hmF hm1 hm2 hpres ⟨hk1, hk2⟩ => ⟨h1 hmF hm1 hm2 hpres hk1, h2 hmF hm1 hm2 hpres hk2⟩

theorem keepMetaOnFrame_mono_frame {rt : BitVec 64} {Frame1 Frame2 K : Mem 64 → Prop}
    (hSub : ∀ m, Frame1 m → Frame2 m) (hK : KeepMetaOnFrame rt Frame2 K) :
    KeepMetaOnFrame rt Frame1 K :=
  fun hmF => hK (hSub _ hmF)

/-- `KeepMetaOnFrame` when `live` is unchanged (e.g. `err_zero_stable`, `lk_inc`, non-freeing
`lk_dec`, `lk_expr_check_structural`, `lk_env_update_clean_single`). -/
theorem KeepMetaOnFrame.same_live {rt : BitVec 64} {Frame K : Mem 64 → Prop}
    (hK : KeepMetaOnFrame rt Frame K) {regs1 regs2 : List RegionEntry} {live : AllocMap}
    {mF m1 m2 : Mem 64} {R1 R2 : Mem 64 → Prop}
    (hmF : Frame mF)
    (hm1 : (MultiHeapInv rt regs1 live ⋆ Eq mF ⋆ R1) m1)
    (hm2 : (MultiHeapInv rt regs2 live ⋆ Eq mF ⋆ R2) m2) :
    K m1 → K m2 :=
  hK hmF hm1 hm2 (fun _ _ h _ => h)

/-- Any `ScratchOwn` predicate depending only on `(MultiHeapInv rt, live p)` whose tracked blocks
lie in `Frame` satisfies `KeepMetaOnFrame rt Frame`! -/
theorem keepMetaOnFrame_of_scratch_mem {rt : BitVec 64} {Frame : Mem 64 → Prop}
    {ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    (hLive : ∀ sz p, ∀ {regs1 regs2 : List RegionEntry} {live1 live2 : AllocMap}
      {R1 R2 : Mem 64 → Prop} {m1 m2 : Mem 64},
      (MultiHeapInv rt regs1 live1 ⋆ R1) m1 →
      (MultiHeapInv rt regs2 live2 ⋆ R2) m2 →
      (∀ c, live1 p = some c → live2 p = some c) →
      ScratchOwn sz p m1 → ScratchOwn sz p m2)
    (hIn : ∀ bp ∈ kept, ∀ mF, Frame mF → bp.2 ∈ mF) :
    KeepMetaOnFrame rt Frame (fun m => ∀ bp ∈ kept, ScratchOwn bp.1 bp.2 m) := by
  intro regs1 regs2 live1 live2 mF m1 m2 R1 R2 hmF hm1 hm2 hpres hOwn bp hbp
  have hm1' : (MultiHeapInv rt regs1 live1 ⋆ (Eq mF ⋆ R1)) m1 := by fperm hm1
  have hm2' : (MultiHeapInv rt regs2 live2 ⋆ (Eq mF ⋆ R2)) m2 := by fperm hm2
  exact hLive bp.1 bp.2 hm1' hm2' (fun c hc => hpres bp.2 c hc (hIn bp hbp mF hmF)) (hOwn bp hbp)

/-! ## 3. ST Refcount Ownership & Freeing Temporary DAG (`TempDagWf`, `OwnedDropChain`) -/

/-- Closed temporary DAG `D` with boundary `B` (disjoint from `D`), where each boundary node `b`
has `lkRcIsLastRef = false` and at most one incoming edge from `D` (at unique `parent b`). -/
structure TempDagWf (H0 : LkHeapMap) (D B : BitVec 64 → Prop)
    (parent : BitVec 64 → BitVec 64) : Prop where
  disj : ∀ x, D x → ¬ B x
  closed : ∀ x o, D x → H0 x = some o → ∀ c ∈ o.pay.children,
    c ≠ 0#64 → isTaggedScalar c = false → D c ∨ B c
  b_not_last : ∀ b, B b → ∃ o, H0 b = some o ∧ lkRcIsLastRef o.hdr.rc = false
  b_unique_parent : ∀ b x o, B b → D x → H0 x = some o → b ∈ o.pay.children → x = parent b
  b_count_le_one : ∀ b o, B b → H0 (parent b) = some o → o.pay.children.count b ≤ 1

/-- Post-drop heap relation for freeing a temporary DAG `(D, B)` in `H`:
- every `x ∉ D ∪ B` is UNCHANGED (`H' x = H x`),
- every `b ∈ B` is either unchanged or shared-decremented once
  (`H' b = H b ∨ H' b = (H.decSharedAt b) b`),
- every surviving `x ∈ D` keeps its `(pay, tag, other, csSz)` (from OOM-safe partial drop)
  or is erased (`H' x = none`). -/
@[expose] def TempDagPost (H H' : LkHeapMap) (D B : BitVec 64 → Prop) : Prop :=
  (∀ x, ¬ D x → ¬ B x → H' x = H x) ∧
  (∀ b, B b → H' b = H b ∨ H' b = (H.decSharedAt b) b) ∧
  (∀ x o', D x → H' x = some o' →
    ∃ o, H x = some o ∧ o'.cap = o.cap ∧ o'.pay = o.pay ∧ o'.hdr.tag = o.hdr.tag ∧
      o'.hdr.other = o.hdr.other ∧ o'.hdr.csSz = o.hdr.csSz)

theorem tempDagPost_lkHeapLeOn {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {D B : BitVec 64 → Prop} (hDisj : ∀ x, D x → ¬ S x)
    (hPost : TempDagPost H H' D B) : LkHeapLeOn S H H' := by
  intro p o hS ho
  have hnd : ¬ D p := fun hd => hDisj p hd hS
  by_cases hB : B p
  · rcases hPost.2.1 p hB with heq | hdec
    · exact ⟨o, heq.trans ho, rfl, rfl, rfl, rfl⟩
    · dsimp only [LkHeapMap.decSharedAt] at hdec; rw [ho] at hdec
      dsimp only [LkHeapMap.insert] at hdec; rw [ite_eq_left rfl] at hdec
      have hfl : (lkDecRc1 o.hdr).tag = o.hdr.tag ∧ (lkDecRc1 o.hdr).other = o.hdr.other ∧
          (lkDecRc1 o.hdr).csSz = o.hdr.csSz := by
        unfold lkDecRc1; split
        · exact ⟨rfl, rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl, rfl⟩
      exact ⟨{ o with hdr := lkDecRc1 o.hdr }, hdec, rfl, hfl.1, hfl.2.1, hfl.2.2⟩
  · exact ⟨o, (hPost.1 p hnd hB).trans ho, rfl, rfl, rfl, rfl⟩

/-- Extra live `MultiHeap` allocations outside `H`, `mpzBuf(H)`, and `rm.delStack`
(such as `opsPtr`, `envPtr`, `entries`, `ctxRaw`, `stRaw`, `decls`, `LkTcState` tables). -/
@[expose] def ExtraLive (H : LkHeapMap) (rm : LkRtMeta) (live : AllocMap)
    (q : BitVec 64) (c : Nat) : Prop :=
  live q = some c ∧ H q = none ∧
  (0 < rm.delCap → q ≠ rm.delStack) ∧
  ∀ p o, H p = some o → o.pay.mpzBuf? ≠ some (q, c)

/-- Exact `Runtime/Spec.LkTwoZoneInv` pinning safety on `ExtraLive H rm live`:
no extra live allocation outside `H` has a non-pinnable `LkObjPayload` tag (`244..248, 250..253`)
with non-zero `rc` at its base word.
- ZERO `IntervalNotInLive` (`opsPtr`/`envPtr`/`entries`/`ctxRaw`/`stRaw`/`decls` may all be live!),
- ZERO `p < 2^48` cap on `H`, ZERO `mpzBuf? = none` on `H`, ZERO exact `live` equality!
- Holds automatically for all canonical code/heap/null base words AND vacuously when `ExtraLive =
  ∅`.
-/
@[expose] def ExtraLivePinSafe (rt : BitVec 64) (H : LkHeapMap) (rm : LkRtMeta)
    (live : AllocMap) (m : Mem 64) : Prop :=
  (∀ q c, ExtraLive H rm live q c →
    ∀ (hdr : LeanObjHdr) (regs : List RegionEntry) (rm0 : LkRtMeta) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm0 ⋆
        LeanObjHdr.bytesRep.atPtr q hdr ⋆ R) m →
      hdr.rc ≠ 0#32 →
      hdr.tag.toNat ≤ lkMaxCtorTag ∨ hdr.tag.toNat = lkTagSArray) ∧
  (∀ p o mpD lcap, H p = some o → o.pay.mpzBuf? = some (mpD, lcap) →
    ∃ mpA mpS limbs, o.pay = .mpz mpA mpS mpD limbs lcap ∧ 0 < limbs.length ∧
      ∀ (hdr : LeanObjHdr), hdr.toWord = limbs[0]! →
        hdr.rc ≠ 0#32 → hdr.tag.toNat ≠ lkTagMpz)

/-- Inductive ST refcount ownership certificate for a list `os` of caller-owned pointers in `H`
relative to a protected pointer set `S_prot` (covering `HeapReach H0 Roots` and all `LkEnv`
slots):
- `nil`: empty owned list;
- `scalar`: `0` or tagged scalar (no-op on `lk_dec`);
- `nonLast`: live object with `lkRcIsLastRef rc = false` (ST `rc ≥ 2` or immortal/sticky),
  in-place `lkDecRc1` decrement;
- `freeTemp`: live object with `lkRcIsLastRef rc = true` (ST `rc = 1`!), closed temporary DAG
  `TempDagWf H D B parent` with `o ∈ D` and `D` completely disjoint from `S_prot`, surviving
  EVERY valid `TempDagPost H H' D B` (both exact `LkWorklistDrop` AND OOM-safe
  `LkWorklistDropOomSafe`)! -/
inductive OwnedDropChain (S_prot : BitVec 64 → Prop) :
    LkHeapMap → List (BitVec 64) → Prop
  | nil {H : LkHeapMap} : OwnedDropChain S_prot H []
  | scalar {H : LkHeapMap} {o : BitVec 64} {rest : List (BitVec 64)} :
      (o = 0#64 ∨ isTaggedScalar o = true) →
      OwnedDropChain S_prot H rest →
      OwnedDropChain S_prot H (o :: rest)
  | nonLast {H : LkHeapMap} {o : BitVec 64} {obj : LkHeapObj} {rest : List (BitVec 64)} :
      H o = some obj →
      lkRcIsLastRef obj.hdr.rc = false →
      OwnedDropChain S_prot (H.insert o { obj with hdr := lkDecRc1 obj.hdr }) rest →
      OwnedDropChain S_prot H (o :: rest)
  | freeTemp {H : LkHeapMap} {o : BitVec 64} {obj : LkHeapObj}
      {D B : BitVec 64 → Prop} {parent : BitVec 64 → BitVec 64} {rest : List (BitVec 64)} :
      H o = some obj →
      lkRcIsLastRef obj.hdr.rc = true →
      D o →
      (∀ x, D x → ∃ ox, H x = some ox) →
      (∀ x, D x → ¬ S_prot x) →
      TempDagWf H D B parent →
      (∀ H', TempDagPost H H' D B → OwnedDropChain S_prot H' rest) →
      OwnedDropChain S_prot H (o :: rest)

theorem OwnedDropChain.mono_prot {S1 S2 : BitVec 64 → Prop} {H : LkHeapMap}
    {os : List (BitVec 64)} (hSub : ∀ p, S2 p → S1 p)
    (h : OwnedDropChain S1 H os) : OwnedDropChain S2 H os := by
  induction h with
  | nil => exact .nil
  | scalar hsc _ ih => exact .scalar hsc ih
  | nonLast ho hnl _ ih => exact .nonLast ho hnl ih
  | freeTemp ho hlast hDo hIn hDisj hDag _ ih =>
    exact .freeTemp ho hlast hDo hIn (fun x hx hS2 => hDisj x hx (hSub x hS2)) hDag
      (fun H' hp => ih H' hp)

/-- All heap pointers reachable in `H` from live `USED` entries `(ent.name, ent.cinfo)` of the
`LkEnv` hash table `slots`. -/
@[expose] def EnvSlotsReach (H : LkHeapMap) (slots : List LkEnvSlot) : BitVec 64 → Prop :=
  HeapReach H (fun q => ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
    (q = ent.name ∨ q = ent.cinfo))

theorem heapReach_mono_same_edges {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {R : BitVec 64 → Prop} (hLe : LkHeapLeOn S H H')
    (hSub : ∀ p, HeapReach H R p → S p) {p : BitVec 64}
    (hp : HeapReach H R p) : HeapReach H' R p := by
  induction hp with
  | root hR => exact .root hR
  | @step x y hreach hstep ih =>
    rcases hstep with ⟨tag, objs, sc, ⟨hne, hns, hctor⟩, hmem⟩ | ⟨elems, ⟨hne, hns, harr⟩, hmem⟩
    · rcases hctor with ⟨ox, ho, ht, hoth, hpay⟩ | ⟨_, hpers, _⟩
      · obtain ⟨ox', hox', hpay', ht', hoth', _⟩ := hLe x ox (hSub x hreach) ho
        exact .step ih (Or.inl ⟨tag, objs, sc,
          ⟨hne, hns, Or.inl ⟨ox', hox', by rw [ht']; exact ht, by rw [hoth']; exact hoth,
            hpay'.trans hpay⟩⟩, hmem⟩)
      · cases hpers
    · rcases harr with ⟨ox, arrCap, ho, ht, hpay⟩ | ⟨_, _, _, hpers, _⟩
      · obtain ⟨ox', hox', hpay', ht', _, _⟩ := hLe x ox (hSub x hreach) ho
        exact .step ih (Or.inr ⟨elems,
          ⟨hne, hns, Or.inl ⟨ox', arrCap, hox', by rw [ht']; exact ht, hpay'.trans hpay⟩⟩, hmem⟩)
      · cases hpers

theorem heapReach_sub_of_pay_sub {H H' : LkHeapMap} {R : BitVec 64 → Prop}
    (hSub : ∀ x ox', H' x = some ox' →
      ∃ ox, H x = some ox ∧ ox'.pay = ox.pay ∧ ox'.hdr.tag = ox.hdr.tag ∧
        ox'.hdr.other = ox.hdr.other)
    {p : BitVec 64} (hp : HeapReach H' R p) : HeapReach H R p := by
  induction hp with
  | root hR => exact .root hR
  | @step x y _ hstep ih =>
    rcases hstep with ⟨tag, objs, sc, ⟨hne, hns, hctor⟩, hmem⟩ | ⟨elems, ⟨hne, hns, harr⟩, hmem⟩
    · rcases hctor with ⟨ox', ho', ht, hoth, hpay⟩ | ⟨_, hpers, _⟩
      · obtain ⟨ox, hox, hpay', ht', hoth'⟩ := hSub x ox' ho'
        exact .step ih (Or.inl ⟨tag, objs, sc,
          ⟨hne, hns, Or.inl ⟨ox, hox, by rw [← ht']; exact ht, by rw [← hoth']; exact hoth,
            by rw [← hpay']; exact hpay⟩⟩, hmem⟩)
      · cases hpers
    · rcases harr with ⟨ox', arrCap, ho', ht, hpay⟩ | ⟨_, _, _, hpers, _⟩
      · obtain ⟨ox, hox, hpay', ht', _⟩ := hSub x ox' ho'
        exact .step ih (Or.inr ⟨elems,
          ⟨hne, hns, Or.inl ⟨ox, arrCap, hox, by rw [← ht']; exact ht,
            by rw [← hpay']; exact hpay⟩⟩, hmem⟩)
      · cases hpers

theorem heapReach_eq_of_decAt {H : LkHeapMap} {o : BitVec 64} {obj : LkHeapObj}
    (ho : H o = some obj) (R : BitVec 64 → Prop) (p : BitVec 64) :
    HeapReach (H.insert o { obj with hdr := lkDecRc1 obj.hdr }) R p ↔ HeapReach H R p := by
  let H' := H.insert o { obj with hdr := lkDecRc1 obj.hdr }
  have hfl : (lkDecRc1 obj.hdr).tag = obj.hdr.tag ∧ (lkDecRc1 obj.hdr).other = obj.hdr.other ∧
      (lkDecRc1 obj.hdr).csSz = obj.hdr.csSz := by
    unfold lkDecRc1; split
    · exact ⟨rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl⟩
  have hLe : H ⊆_heap H' := by
    intro q oq _ hq
    by_cases hqo : q = o
    · subst hqo; rw [ho] at hq; cases hq
      exact ⟨{ obj with hdr := lkDecRc1 obj.hdr }, by simp [H', LkHeapMap.insert],
        rfl, hfl.1, hfl.2.1, hfl.2.2⟩
    · exact ⟨oq, by simp [H', LkHeapMap.insert, hqo, hq], rfl, rfl, rfl, rfl⟩
  have hBack : ∀ x ox', H' x = some ox' →
      ∃ ox, H x = some ox ∧ ox'.pay = ox.pay ∧ ox'.hdr.tag = ox.hdr.tag ∧
        ox'.hdr.other = ox.hdr.other := by
    intro x ox' hx
    by_cases hxo : x = o
    · subst hxo; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hx
      subst hx; exact ⟨obj, ho, rfl, hfl.1, hfl.2.1⟩
    · simp only [H', LkHeapMap.insert, hxo, ↓reduceIte] at hx; exact ⟨ox', hx, rfl, rfl, rfl⟩
  exact ⟨heapReach_sub_of_pay_sub hBack,
    heapReach_mono_same_edges hLe.to_on (fun _ _ => trivial)⟩

theorem heapReach_sub_of_tempDagPost {H H' : LkHeapMap} {D B : BitVec 64 → Prop}
    (hPost : TempDagPost H H' D B) (R : BitVec 64 → Prop) {p : BitVec 64}
    (hp : HeapReach H' R p) : HeapReach H R p := by
  refine heapReach_sub_of_pay_sub (fun x ox' hx' => ?_) hp
  by_cases hD : D x
  · obtain ⟨ox, hox, _, hpay, ht, hoth, _⟩ := hPost.2.2 x ox' hD hx'
    exact ⟨ox, hox, hpay, ht, hoth⟩
  · by_cases hB : B x
    · rcases hPost.2.1 x hB with heq | hdec
      · exact ⟨ox', (heq.symm.trans hx'), rfl, rfl, rfl⟩
      · rw [hdec] at hx'; dsimp only [LkHeapMap.decSharedAt] at hx'
        rcases hH : H x with _ | ox
        · simp [hH] at hx'
        · simp only [hH, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hx'
          subst hx'
          have hfl : (lkDecRc1 ox.hdr).tag = ox.hdr.tag ∧ (lkDecRc1 ox.hdr).other = ox.hdr.other :=
            by
            unfold lkDecRc1; split
            · exact ⟨rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl⟩
          exact ⟨ox, rfl, rfl, hfl.1, hfl.2⟩
    · exact ⟨ox', ((hPost.1 x hD hB).symm.trans hx'), rfl, rfl, rfl⟩

/-- Protected root set for freeing `lk_dec`: every node reachable from `Roots` in `H0` OR
reachable from any live `USED` entry in `lkenv`'s hash table `slots` in `H`. -/
@[expose] def SfProtected (H0 : LkHeapMap) (Roots : BitVec 64 → Prop)
    (H : LkHeapMap) (slots : List LkEnvSlot) : BitVec 64 → Prop :=
  fun p => HeapReach H0 Roots p ∨ EnvSlotsReach H slots p

theorem sfProtected_sub_of_tempDagPost {H0 H H' : LkHeapMap} {Roots : BitVec 64 → Prop}
    {slots : List LkEnvSlot} {D B : BitVec 64 → Prop} (hPost : TempDagPost H H' D B) :
    ∀ p, SfProtected H0 Roots H' slots p → SfProtected H0 Roots H slots p := by
  intro p hp
  rcases hp with hR | hE
  · exact Or.inl hR
  · exact Or.inr (heapReach_sub_of_tempDagPost hPost _ hE)

theorem sfProtected_eq_of_decAt {H0 H : LkHeapMap} {Roots : BitVec 64 → Prop}
    {slots : List LkEnvSlot} {o : BitVec 64} {obj : LkHeapObj} (ho : H o = some obj)
      (p : BitVec 64) :
    SfProtected H0 Roots (H.insert o { obj with hdr := lkDecRc1 obj.hdr }) slots p ↔
    SfProtected H0 Roots H slots p := by
  dsimp only [SfProtected, EnvSlotsReach]
  rw [heapReach_eq_of_decAt ho]

/-- Framed, root-preserving concrete `denEnv` over `SfEnvLiveCore`:
bundles `SfEnvLiveCoreAt rt H envPtr lkenv ... ⋆ lkAddDeclTcOpsMem opsPtr ... ⋆ ExtFrame ⋆ F`
with `LkHeapLeOn (HeapReach H0 Roots) H0 H`, `KeepMeta m`, and (optionally when `pinOn = true`
and `lkenv.quotInit = false`, for pre-`Quot` temporary-DAG drops in `lk_quot_check_eq_type`)
`ExtraLivePinSafe` on the full memory `m`! -/
@[expose] def sfOpsDenEnvFramedWf (rt : BitVec 64)
    (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop) (ExtFrame KeepMeta : Mem 64 → Prop)
    (pinOn : Bool := false)
    (m : Mem 64) (envPtr : BitVec 64) (lkenv : LkEnv) : Prop :=
  ∃ (H : LkHeapMap) (errBuf pad : BitVec 32) (F : Mem 64 → Prop)
    (entries cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot),
    LkHeapLeOn (HeapReach H0 Roots) H0 H ∧
    KeepMeta m ∧
    (SfEnvLiveCoreAt rt H envPtr lkenv entries cap len tomb ver upGen qi tl slots ⋆
     lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
       addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
     ExtFrame ⋆ F) m ∧
    (pinOn = true → lkenv.quotInit = false →
      ∀ regs live rm R, rm.delCap < 2 ^ 64 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m →
        ExtraLivePinSafe rt H rm live m)

/-- Concrete ST ownership predicate (`denOwn`) for `sfOpsLkHeapDenFramedWf`:
packages the SAME `(H, slots, errBuf, pad, F)` witnessing `sfOpsDenEnvFramedWf` together with
`OwnedDropChain (SfProtected H0 Roots H slots) H os` (plus `ExtraLivePinSafe` whenever `os` is
non-empty so `freeTemp` can genuinely free `rc = 1` temporaries via `lkDecFullSpec`)! -/
@[expose] def sfOpsDenOwnFramedWf (rt : BitVec 64)
    (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop) (ExtFrame KeepMeta : Mem 64 → Prop)
    (pinOn : Bool := false)
    (m : Mem 64) (envPtr : BitVec 64) (lkenv : LkEnv) (os : List (BitVec 64)) : Prop :=
  ∃ (H : LkHeapMap) (errBuf pad : BitVec 32) (F : Mem 64 → Prop)
    (entries cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot),
    LkHeapLeOn (HeapReach H0 Roots) H0 H ∧
    KeepMeta m ∧
    (SfEnvLiveCoreAt rt H envPtr lkenv entries cap len tomb ver upGen qi tl slots ⋆
     lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
       addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
     ExtFrame ⋆ F) m ∧
    (pinOn = true → lkenv.quotInit = false →
      ∀ regs live rm R, rm.delCap < 2 ^ 64 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m →
        ExtraLivePinSafe rt H rm live m) ∧
    (os ≠ [] →
      ∀ regs live rm R, rm.delCap < 2 ^ 64 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m →
        ExtraLivePinSafe rt H rm live m) ∧
    OwnedDropChain (SfProtected H0 Roots H slots) H os

theorem sfOpsDenEnvFramedWf_own_nil {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame KeepMeta : Mem 64 → Prop} {pinOn : Bool} {lkenv : LkEnv} {m : Mem 64}
    (h : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta pinOn m envPtr lkenv) :
    sfOpsDenOwnFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta pinOn m envPtr lkenv [] := by
  rcases h with ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hLe, hKm, hsep, hPinQ⟩
  exact ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hLe, hKm, hsep, hPinQ, fun hne => absurd rfl hne, .nil⟩

theorem sfOpsDenOwnFramedWf_to_denEnv {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame KeepMeta : Mem 64 → Prop} {pinOn : Bool} {lkenv : LkEnv} {m : Mem 64}
    {os : List (BitVec 64)}
    (h : sfOpsDenOwnFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta pinOn m envPtr lkenv os) :
    sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta pinOn m envPtr lkenv := by
  rcases h with ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hLe, hKm, hsep, hPinQ, _, _⟩
  exact ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hLe, hKm, hsep, hPinQ⟩

/-- Concrete `LkHeapDen` built directly via `(lkConcreteHeapDen rt).toLkHeapDenWith` with
well-formed hash-table `SfEnvLiveCore` AND real ST `OwnedDropChain` `denOwn`! -/
@[expose] def sfOpsLkHeapDenFramedWf (rt : BitVec 64)
    (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop) (ExtFrame KeepMeta : Mem 64 → Prop)
    (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName)
    (pinOn : Bool := false) : LkHeapDen :=
  { (lkConcreteHeapDen rt).toLkHeapDenWith ((lkConcreteHeapDen rt).cvalHeapOf opsPtr)
      (fun m p v => ∃ H eE, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveExprIn H p eE ∧
        TrExprS env lkenv lps .empty eE v)
      (fun m p Δ => ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧
        LiveVLCtxIn env lkenv lps H m p Δ)
      (sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta pinOn) with
    denOwn := sfOpsDenOwnFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta pinOn }

/-- General ST ownership predicate (`denOwn`) for `UnivAddDeclIndWpBase.sfOpsLkHeapDenFramed`:
packages `(H, F, errBuf, pad, slots)` witnessing `SfEnvLiveCoreAt` + `OwnedDropChain`! -/
@[expose] def sfOpsDenOwnFor (rt : BitVec 64)
    (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop) (ExtFrame KeepMeta : Mem 64 → Prop)
    (m : Mem 64) (envPtr : BitVec 64) (lkenv : LkEnv) (os : List (BitVec 64)) : Prop :=
  sfOpsDenOwnFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m envPtr lkenv os

/-- Runtime `MultiHeap` live-map + `delStack` preservation predicate for `SfMHeapFrameOk` /
`SfTcStateFrameOk`: any live allocation `q` not equal to an excluded freed block `excl?` stays live
with identical capacity, and `rm.delCap`/`rm.delStack`/`rm.delLen` remain unchanged. -/
@[expose] def SfHeapLivePres (rt : BitVec 64) (m1 m2 : Mem 64) (excl? : Option (BitVec 64)) :
    Prop :=
  ∀ (regs1 regs2 : List RegionEntry) (live1 live2 : AllocMap) (rm1 rm2 : LkRtMeta)
    (R1 R2 : Mem 64 → Prop),
    (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆ R1) m1 →
    (MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2 ⋆ R2) m2 →
    (∀ q c, live1 q = some c → excl? ≠ some q → live2 q = some c) ∧
    rm2.delCap = rm1.delCap ∧ rm2.delStack = rm1.delStack ∧ rm2.delLen = rm1.delLen

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 entryToSlot
#assert_std3 slotToEntry
#assert_std3 slotToEntry_entryToSlot
#assert_std3 entryToSlot_slotToEntry
#assert_std3 lkEnvEntriesMem_eq_lkEnvSlots
#assert_std3 lkEnvSlots_eq_lkEnvEntriesMem
#assert_std3 probeDist
#assert_std3 LkEnvProbeWf
#assert_std3 lkEnvProbeWf_nil
#assert_std3 lkEnvProbeWf_replicate_empty
#assert_std3 LkDelStackIdleMem
#assert_std3 lkEnvLiveMemWf
#assert_std3 lkEnvLiveMemWf_mono_on
#assert_std3 lkEnvLiveMemWf_mono
#assert_std3 lkEnvLiveMemWf_to_lkEnvLiveMem
#assert_std3 sfConcreteHeapDen
#assert_std3 SfEnvLiveCoreAt
#assert_std3 SfEnvLiveCore
#assert_std3 sfEnvLiveCore_to_liveHeap_envWf
#assert_std3 sfEnvLiveCore_to_liveHeap_env
#assert_std3 KeepMetaOnFrame
#assert_std3 keepMetaOnFrame_true
#assert_std3 keepMetaOnFrame_and
#assert_std3 keepMetaOnFrame_mono_frame
#assert_std3 KeepMetaOnFrame.same_live
#assert_std3 keepMetaOnFrame_of_scratch_mem
#assert_std3 TempDagWf
#assert_std3 TempDagPost
#assert_std3 tempDagPost_lkHeapLeOn
#assert_std3 ExtraLive
#assert_std3 ExtraLivePinSafe
#assert_std3 OwnedDropChain
#assert_std3 OwnedDropChain.mono_prot
#assert_std3 EnvSlotsReach
#assert_std3 heapReach_mono_same_edges
#assert_std3 heapReach_sub_of_pay_sub
#assert_std3 heapReach_eq_of_decAt
#assert_std3 heapReach_sub_of_tempDagPost
#assert_std3 SfProtected
#assert_std3 sfProtected_sub_of_tempDagPost
#assert_std3 sfProtected_eq_of_decAt
#assert_std3 sfOpsDenEnvFramedWf
#assert_std3 sfOpsDenOwnFramedWf
#assert_std3 sfOpsDenEnvFramedWf_own_nil
#assert_std3 sfOpsDenOwnFramedWf_to_denEnv
#assert_std3 sfOpsLkHeapDenFramedWf
#assert_std3 sfOpsDenOwnFor
#assert_std3 SfHeapLivePres

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
