/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Freeing-Safe `LkTcState` Clean Layout, Ownership, & `lk_tc_state_init` Framing
(`SingleFile/UnivAddIndSnapWpInit`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-E5 Track `hTc-C` Part-1b shard:

1. **Freeing-Safe `sfTcStateCleanMem` & `sfTcStatePrivOwn`:**
   - Spatial footprint of clean-cache `LkTcState` (including optional private `rc = 1`
     `"_kernel_fresh"` `(nm, s)` pair and full `allocCap`-tailed empty-slot cache arrays) plus
     full-memory `MultiHeapInv` ownership `sfTcStatePrivOwn rt stRaw`.
2. **Real Compiled `lkTcStateInitExtSpec_pres_extCore`:**
   - Transforms `region stRaw 216` into `sfTcStateCleanMem stRaw rt pool envPtr` AND
     `sfTcStatePrivOwn rt stRaw` over `LkLiveHeapExtCore rt H` while preserving `P` and `kept`.
3. **Disjoint Ownership Stability & Region/Determinism Helpers:**
   - Proves `sfTcStatePrivOwn_disj_replace`, `lkHeapObj_atPtr_to_region`, `lkRtMetaMem_same_fields`,
     `lkRtMetaMem_region48`, `lkTcStateClean_region216`, and `lkExpr{Map,Pset}EntriesMem_*`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
  (lkExprMapHdrMem lkExprMapEntriesMem LkExprMapEntryVal
   lkExprPsetHdrMem lkExprPsetEntriesMem LkExprPairEntryVal)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors (lkStrHdr)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndSnapWpInit leaked arch imports: {arch.toList}"

/-! ## 1. Freeing-Safe `sfTcStateCleanMem` & `sfTcStatePrivOwn` -/

public section

/-- `LkHeapObj` layout for `"_kernel_fresh"` string object (`cap1 ≥ 46`). -/
theorem sfKernelFresh_strObj_atPtr {s : BitVec 64} {cap1 : Nat} (h46 : 46 ≤ cap1)
    (hfit : cap1 ≤ 2 ^ 64) :
    let sObj : LkHeapObj :=
      { hdr := lkStrHdr, cap := cap1, pay := .string 14 14 13 lkKernelFreshBytes }
    sObj.pay.Wf sObj.hdr sObj.cap ∧ LkObjCsSzWf sObj ∧
    sObj.atPtr s =
      (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
       cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
       bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (cap1 - 46)) := by
  intro sObj
  have hlen : lkKernelFreshBytes.length = 14 := rfl
  refine ⟨⟨by simp [sObj, lkStrHdr, lkTagString], by decide, by decide, hlen, by omega, hfit⟩,
    (fun _ _ hc => by cases hc), ?_⟩
  dsimp only [sObj, LkHeapObj.atPtr, LkObjPayload.atPtr]
  simp only [hlen]
  change (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
      (cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
       bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (cap1 - 46))) = _
  ac_rfl

/-- `LkHeapObj` layout for `Name.str` constructor (`tag = 1`, `numObjs = 2`, `scalarSz = 8`). -/
theorem sfNameMkStr_ctorObj_atPtr {p pre s hash : BitVec 64} {cap2 : Nat}
    (h32 : 32 ≤ cap2) (hfit : cap2 ≤ 2 ^ 64) :
    let nmObj : LkHeapObj :=
      { hdr := lkMkCtorHdr 1 2 8, cap := cap2, pay := .ctor [pre, s] (scalarToBytes i64 hash) }
    nmObj.pay.Wf nmObj.hdr nmObj.cap ∧ LkObjCsSzWf nmObj ∧
    nmObj.atPtr p =
      (LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
       cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s ⋆ cell64 (p + 24#64) hash ⋆
       region (p + 32#64) (cap2 - 32)) := by
  intro nmObj
  have hscLen : (scalarToBytes i64 hash).length = 8 := scalarToBytes_length i64 hash
  have hwf : nmObj.pay.Wf nmObj.hdr nmObj.cap :=
    ⟨by simp [nmObj, lkMkCtorHdr, lkMaxCtorTag], by simp [nmObj, lkMkCtorHdr],
     by simp [lkMaxCtorNumObjs], by simp [hscLen]; omega, hfit⟩
  have hcs : LkObjCsSzWf nmObj :=
    lkObjCsSzWf_mkCtor (tag := 1) (objs := [pre, s]) (sc := scalarToBytes i64 hash) (cap := cap2)
      (by unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; simp [hscLen])
      (by unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; simp [hscLen]; omega)
  refine ⟨hwf, hcs, ?_⟩
  dsimp only [nmObj, LkHeapObj.atPtr, LkObjPayload.atPtr]
  rw [array64_cons, array64_cons, array64_nil, sep_emp, hscLen]
  simp only [List.length_cons, List.length_nil]
  have ha16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hcell24 : bytes (p + BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8)) (scalarToBytes i64 hash) =
      cell64 (p + 24#64) hash := rfl
  rw [ha16, hcell24]
  change (LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
      ((cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s) ⋆
       cell64 (p + 24#64) hash ⋆ region (p + 32#64) (cap2 - 32))) = _
  ac_rfl


/-- Freeing-safe clean-cache `LkExprMap` footprint at `mp`: either empty (`es = 0#64`), OR an
allocated slot array `es ≠ 0#64` with every slot empty (`e.state ≠ 1#32`) and full
`allocCap (cap.toNat * 24)` tail owned inside the predicate! -/
@[expose] def sfCleanExprMapMem (mp : BitVec 64) : Mem 64 → Prop :=
  fun m =>
    ∃ (es cap len : BitVec 64),
      if es = 0#64 then lkExprMapHdrMem mp 0#64 cap len m
      else
        ∃ (slots : List LkExprMapEntryVal),
          let cCap := allocCap (slots.length * 24)
          cap.toNat = slots.length ∧ slots.length * 24 ≤ cCap ∧ cCap ≤ 2 ^ 64 ∧ 0 < cCap ∧
          (∀ e ∈ slots, e.state ≠ 1#32) ∧
          (lkExprMapHdrMem mp es cap len ⋆ lkExprMapEntriesMem es slots ⋆
           region (es + BitVec.ofNat 64 (slots.length * 24)) (cCap - slots.length * 24)) m

/-- Freeing-safe clean-cache `LkExprPset` footprint at `sp`: either empty (`es = 0#64`), OR an
allocated slot array `es ≠ 0#64` with every slot empty (`e.state ≠ 1#64`) and full
`allocCap (cap.toNat * 32)` tail. -/
@[expose] def sfCleanExprPsetMem (sp : BitVec 64) : Mem 64 → Prop :=
  fun m =>
    ∃ (es cap len : BitVec 64),
      if es = 0#64 then lkExprPsetHdrMem sp 0#64 cap len m
      else
        ∃ (slots : List LkExprPairEntryVal),
          let cCap := allocCap (slots.length * 32)
          cap.toNat = slots.length ∧ slots.length * 32 ≤ cCap ∧ cCap ≤ 2 ^ 64 ∧ 0 < cCap ∧
          (∀ e ∈ slots, e.state ≠ 1#64) ∧
          (lkExprPsetHdrMem sp es cap len ⋆ lkExprPsetEntriesMem es slots ⋆
           region (es + BitVec.ofNat 64 (slots.length * 32)) (cCap - slots.length * 32)) m

/-- Freeing-safe private `"_kernel_fresh"` `LkNameGen` payload owned by `LkTcState`: either scalar
`ngPfx = 1#64` (`emp`), OR a freshly allocated `rc = 1` `(nm, s)` pair (`nm = ctor 1 [1#64, s]` of
capacity `allocCap 32`, `s = string 14 14 13 lkKernelFreshBytes` of capacity `allocCap 46`)! -/
@[expose] def sfCleanNgenPrivMem (ngPfx : BitVec 64) : Mem 64 → Prop :=
  fun m =>
    (ngPfx = 1#64 ∧ emp m) ∨
    (∃ (s hashV : BitVec 64),
      ngPfx ≠ 0#64 ∧ isTaggedScalar ngPfx = false ∧ ngPfx.toNat % 16 = 0 ∧
      s ≠ 0#64 ∧ isTaggedScalar s = false ∧ s.toNat % 16 = 0 ∧ ngPfx ≠ s ∧
      let sObj : LkHeapObj :=
        { hdr := lkStrHdr, cap := allocCap 46, pay := .string 14 14 13 lkKernelFreshBytes }
      let nmObj : LkHeapObj :=
        { hdr := lkMkCtorHdr 1 2 8, cap := allocCap 32
        , pay := .ctor [1#64, s] (scalarToBytes i64 hashV) }
      (nmObj.atPtr ngPfx ⋆ sObj.atPtr s) m)

/-- Freeing-safe spatial footprint of an initialized/clean-cache `LkTcState` at `stRaw` with header
`(rt, pool, envPtr)`: produced directly by `lkTcStateInitExtSpec_pres_extCore` and destroyed
cleanly by real freeing `FullWpL1Dec.sfTcStateDestroyGenSpec`! -/
@[expose] def sfTcStateCleanMem (stRaw rt pool envPtr : BitVec 64) : Mem 64 → Prop :=
  fun m =>
    ∃ (ngPfx ngIdx envVer : BitVec 64),
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
       sfNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆
       sfCleanExprMapMem (stRaw + 40#64) ⋆ sfCleanExprMapMem (stRaw + 64#64) ⋆
       sfCleanExprMapMem (stRaw + 88#64) ⋆ sfCleanExprMapMem (stRaw + 112#64) ⋆
       sfCleanExprMapMem (stRaw + 136#64) ⋆
       sfCleanExprPsetMem (stRaw + 160#64) ⋆ sfCleanExprPsetMem (stRaw + 184#64) ⋆
       cell64 (stRaw + 208#64) envVer ⋆
       sfCleanNgenPrivMem ngPfx) m

theorem sfTcStateCleanMem_header {stRaw rt pool envPtr : BitVec 64} {m : Mem 64}
    (h : sfTcStateCleanMem stRaw rt pool envPtr m) :
    ∃ R : Mem 64 → Prop,
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m := by
  rcases h with ⟨_, _, _, hm⟩; exact ⟨_, by fperm hm⟩

/-- Full-memory `MultiHeapInv` ownership of `stRaw`'s private `ngen` (`nm, s`) and non-null cache
array allocations: read directly from `m`, preserved across disjoint writes, and consumed by
`sfTcStateDestroyGenSpec_pres_clean`! -/
@[expose] def sfTcStatePrivOwn (rt stRaw : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
    (MultiHeapInv rt regs live ⋆ R) m ∧
    (∀ ngP Rng, (cell64 (stRaw + 24#64) ngP ⋆ Rng) m → ngP ≠ 1#64 →
      live ngP = some (allocCap 32) ∧
      ∀ s Rs, (cell64 (ngP + 16#64) s ⋆ Rs) m → live s = some (allocCap 46)) ∧
    (∀ off ∈ ([40#64, 64#64, 88#64, 112#64, 136#64] : List (BitVec 64)),
      ∀ es cap Rm, (cell64 (stRaw + off) es ⋆ cell64 (stRaw + off + 8#64) cap ⋆ Rm) m →
        es ≠ 0#64 → live es = some (allocCap (cap.toNat * 24))) ∧
    (∀ off ∈ ([160#64, 184#64] : List (BitVec 64)),
      ∀ es cap Rs, (cell64 (stRaw + off) es ⋆ cell64 (stRaw + off + 8#64) cap ⋆ Rs) m →
        es ≠ 0#64 → live es = some (allocCap (cap.toNat * 32)))


end


/-! ## 2. Region, Determinism, & Disjoint-Replacement Helpers -/

private theorem cell64_det_i {a v : BitVec 64} :
    ∀ m1 m2 : Mem 64, cell64 a v m1 → cell64 a v m2 → m1 = m2 :=
  fun _ _ h1 h2 => h1.symm.trans h2

private theorem reg_merge_i {a : BitVec 64} {n1 n2 n : Nat} {m : Mem 64}
    (hsum : n1 + n2 = n) (hfit : n ≤ 2 ^ 64)
    (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) m) : region a n m := by
  rwa [region_merge_eq hsum hfit] at hm

private theorem reg_step64_i {a v : BitVec 64} {n : Nat} {m : Mem 64}
    (hfit : n + 8 ≤ 2 ^ 64)
    (hm : (region a n ⋆ cell64 (a + BitVec.ofNat 64 n) v) m) : region a (n + 8) m :=
  reg_merge_i rfl hfit (sep_mono_r (Q' := region (a + BitVec.ofNat 64 n) 8)
    (fun _ => cell64_to_region8) hm)

private theorem reg_step_i {a : BitVec 64} {n n2 : Nat} (P : Mem 64 → Prop) {Q : Mem 64 → Prop}
    {m : Mem 64} (hfit : n + n2 ≤ 2 ^ 64)
    (hP : ∀ m', P m' → region (a + BitVec.ofNat 64 n) n2 m')
    (hm : (region a n ⋆ (P ⋆ Q)) m) : (region a (n + n2) ⋆ Q) m := by
  have h1 : (P ⋆ (region a n ⋆ Q)) m := by fperm hm
  have h2 := sep_mono hP h1
  have h3 : ((region a n ⋆ region (a + BitVec.ofNat 64 n) n2) ⋆ Q) m := by fperm h2
  exact sep_mono (fun _ hr => reg_merge_i rfl hfit hr) h3

private theorem sfNameGenMem_to_region16 {p a b : BitVec 64} {m : Mem 64}
    (h : sfNameGenMem p a b m) : region p 16 m := by
  unfold sfNameGenMem at h
  exact reg_step64_i (n := 8) (by decide)
    (sep_mono (P' := region p 8) (fun _ => cell64_to_region8) h)

private theorem lkExprMapHdrMem_to_region24 {p a b c : BitVec 64} {m : Mem 64}
    (h : lkExprMapHdrMem p a b c m) : region p 24 m := by
  unfold lkExprMapHdrMem at h
  exact reg_step64_i (n := 16) (by decide) (sep_mono (P' := region p 16) (fun _ =>
    reg_step64_i (n := 8) (by decide) ∘ sep_mono (P' := region p 8)
      (fun _ => cell64_to_region8)) h)

private theorem lkExprPsetHdrMem_to_region24 {p a b c : BitVec 64} {m : Mem 64}
    (h : lkExprPsetHdrMem p a b c m) : region p 24 m :=
  lkExprMapHdrMem_to_region24 h

private theorem lkTcStateClean_to_region216 {st rt pool env ngP ngI ev : BitVec 64}
    {c0e c0c c0l c1e c1c c1l c2e c2c c2l c3e c3c c3l c4e c4c c4l
     s0e s0c s0l s1e s1c s1l : BitVec 64} {m : Mem 64}
    (h : (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
      sfNameGenMem (st + 24#64) ngP ngI ⋆
      lkExprMapHdrMem (st + 40#64) c0e c0c c0l ⋆ lkExprMapHdrMem (st + 64#64) c1e c1c c1l ⋆
      lkExprMapHdrMem (st + 88#64) c2e c2c c2l ⋆ lkExprMapHdrMem (st + 112#64) c3e c3c c3l ⋆
      lkExprMapHdrMem (st + 136#64) c4e c4c c4l ⋆
      lkExprPsetHdrMem (st + 160#64) s0e s0c s0l ⋆ lkExprPsetHdrMem (st + 184#64) s1e s1c s1l ⋆
      cell64 (st + 208#64) ev) m) : region st 216 m := by
  have r8 : (region st 8 ⋆ (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
      sfNameGenMem (st + 24#64) ngP ngI ⋆ lkExprMapHdrMem (st + 40#64) c0e c0c c0l ⋆
      lkExprMapHdrMem (st + 64#64) c1e c1c c1l ⋆ lkExprMapHdrMem (st + 88#64) c2e c2c c2l ⋆
      lkExprMapHdrMem (st + 112#64) c3e c3c c3l ⋆ lkExprMapHdrMem (st + 136#64) c4e c4c c4l ⋆
      lkExprPsetHdrMem (st + 160#64) s0e s0c s0l ⋆ lkExprPsetHdrMem (st + 184#64) s1e s1c s1l ⋆
      cell64 (st + 208#64) ev)) m :=
    sep_mono (P := cell64 st rt) (fun _ => cell64_to_region8) (by fperm h)
  have r16 := reg_step_i (n := 8) (n2 := 8) (cell64 (st + 8#64) pool) (by decide)
    (fun _ => cell64_to_region8) (by fperm r8)
  have r24 := reg_step_i (n := 16) (n2 := 8) (cell64 (st + 16#64) env) (by decide)
    (fun _ => cell64_to_region8) (by fperm r16)
  have r40 := reg_step_i (n := 24) (n2 := 16) (sfNameGenMem (st + 24#64) ngP ngI) (by decide)
    (fun _ => sfNameGenMem_to_region16) (by fperm r24)
  have r64 := reg_step_i (n := 40) (n2 := 24) (lkExprMapHdrMem (st + 40#64) c0e c0c c0l)
    (by decide) (fun _ => lkExprMapHdrMem_to_region24) (by fperm r40)
  have r88 := reg_step_i (n := 64) (n2 := 24) (lkExprMapHdrMem (st + 64#64) c1e c1c c1l)
    (by decide) (fun _ => lkExprMapHdrMem_to_region24) (by fperm r64)
  have r112 := reg_step_i (n := 88) (n2 := 24) (lkExprMapHdrMem (st + 88#64) c2e c2c c2l)
    (by decide) (fun _ => lkExprMapHdrMem_to_region24) (by fperm r88)
  have r136 := reg_step_i (n := 112) (n2 := 24) (lkExprMapHdrMem (st + 112#64) c3e c3c c3l)
    (by decide) (fun _ => lkExprMapHdrMem_to_region24) (by fperm r112)
  have r160 := reg_step_i (n := 136) (n2 := 24) (lkExprMapHdrMem (st + 136#64) c4e c4c c4l)
    (by decide) (fun _ => lkExprMapHdrMem_to_region24) (by fperm r136)
  have r184 := reg_step_i (n := 160) (n2 := 24) (lkExprPsetHdrMem (st + 160#64) s0e s0c s0l)
    (by decide) (fun _ => lkExprPsetHdrMem_to_region24) (by fperm r160)
  have r208 : (region st 208 ⋆ cell64 (st + 208#64) ev) m :=
    reg_step_i (n := 184) (n2 := 24) (lkExprPsetHdrMem (st + 184#64) s1e s1c s1l) (by decide)
      (fun _ => lkExprPsetHdrMem_to_region24) (by fperm r184)
  exact reg_step64_i (n := 208) (by decide) r208

private theorem lkExprMapEntriesMem_to_region_s :
    ∀ {es : BitVec 64} {xs : List LkExprMapEntryVal} {m : Mem 64},
      xs.length * 24 ≤ 2 ^ 64 → lkExprMapEntriesMem es xs m → region es (xs.length * 24) m
  | _, [], _, _, h => by simpa [lkExprMapEntriesMem, region_zero] using h
  | es, x :: xs, m, hfit, h => by
    simp only [lkExprMapEntriesMem, List.length_cons] at h hfit ⊢
    have h1 : (region es 24 ⋆ lkExprMapEntriesMem (es + 24#64) xs) m :=
      sep_mono (fun _ hx => by
        unfold LkExprMapEntryVal.atPtr at hx
        have r8 : (region es 8 ⋆ (cell64 (es + 8#64) x.val ⋆
            cell (t := i32) (es + 16#64) x.keyHash ⋆ cell (t := i32) (es + 20#64) x.state)) _ :=
          sep_mono (P := cell64 es x.key) (fun _ => cell64_to_region8) (by fperm hx)
        have r16 := reg_step_i (n := 8) (n2 := 8) (cell64 (es + 8#64) x.val) (by decide)
          (fun _ => cell64_to_region8) (by fperm r8)
        have r20 : (region es 20 ⋆ cell (t := i32) (es + 20#64) x.state) _ :=
          reg_step_i (n := 16) (n2 := 4) (cell (t := i32) (es + 16#64) x.keyHash) (by decide)
            (fun _ => cell_to_region_bits (t := i32)) (by fperm r16)
        exact reg_merge_i (n := 24) rfl (by decide)
          (sep_mono_r (fun _ => cell_to_region_bits (t := i32)) r20)) h
    have h2 := sep_mono_r (fun _ hxs => lkExprMapEntriesMem_to_region_s (by omega) hxs) h1
    exact reg_merge_i (by omega) hfit h2

private theorem lkExprPsetEntriesMem_to_region_s :
    ∀ {es : BitVec 64} {xs : List LkExprPairEntryVal} {m : Mem 64},
      xs.length * 32 ≤ 2 ^ 64 → lkExprPsetEntriesMem es xs m → region es (xs.length * 32) m
  | _, [], _, _, h => by simpa [lkExprPsetEntriesMem, region_zero] using h
  | es, x :: xs, m, hfit, h => by
    simp only [lkExprPsetEntriesMem, List.length_cons] at h hfit ⊢
    have h1 : (region es 32 ⋆ lkExprPsetEntriesMem (es + 32#64) xs) m :=
      sep_mono (fun _ hx => by
        unfold LkExprPairEntryVal.atPtr at hx
        have r8 : (region es 8 ⋆ (cell64 (es + 8#64) x.b ⋆ cell (t := i32) (es + 16#64) x.ha ⋆
            cell (t := i32) (es + 20#64) x.hb ⋆ cell64 (es + 24#64) x.state)) _ :=
          sep_mono (P := cell64 es x.a) (fun _ => cell64_to_region8) (by fperm hx)
        have r16 := reg_step_i (n := 8) (n2 := 8) (cell64 (es + 8#64) x.b) (by decide)
          (fun _ => cell64_to_region8) (by fperm r8)
        have r20 := reg_step_i (n := 16) (n2 := 4) (cell (t := i32) (es + 16#64) x.ha)
          (by decide) (fun _ => cell_to_region_bits (t := i32)) (by fperm r16)
        have r24 : (region es 24 ⋆ cell64 (es + 24#64) x.state) _ :=
          reg_step_i (n := 20) (n2 := 4) (cell (t := i32) (es + 20#64) x.hb) (by decide)
            (fun _ => cell_to_region_bits (t := i32)) (by fperm r20)
        exact reg_step64_i (n := 24) (by decide) r24) h
    have h2 := sep_mono_r (fun _ hxs => lkExprPsetEntriesMem_to_region_s (by omega) hxs) h1
    exact reg_merge_i (by omega) hfit h2

private theorem c64_eq {a v1 v2 : BitVec 64} {m : Mem 64}
    (h1 : m =*> cell64 a v1) (h2 : m =*> cell64 a v2) : v1 = v2 :=
  let ⟨_, hm1⟩ := h1; let ⟨_, hm2⟩ := h2; sfCell64_agree hm1 hm2

private theorem c32_eq {a : BitVec 64} {v1 v2 : BitVec 32} {m : Mem 64}
    (h1 : m =*> cell (t := i32) a v1) (h2 : m =*> cell (t := i32) a v2) : v1 = v2 :=
  let ⟨_, hm1⟩ := h1; let ⟨_, hm2⟩ := h2; sfCell32_agree hm1 hm2

private theorem lkExprMapEntriesMem_det_s :
    ∀ {es : BitVec 64} {xs ys : List LkExprMapEntryVal} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      xs.length = ys.length →
      (lkExprMapEntriesMem es xs ⋆ R1) m → (lkExprMapEntriesMem es ys ⋆ R2) m → xs = ys
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, _ :: _, [], _, _, _, hl, _, _ => by simp at hl
  | _, [], _ :: _, _, _, _, hl, _, _ => by simp at hl
  | es, x :: xs, y :: ys, R1, R2, m, hl, h1, h2 => by
    simp only [lkExprMapEntriesMem] at h1 h2
    have hxy : x = y := by
      cases x with | mk k1 v1 h1v s1 =>
      cases y with | mk k2 v2 h2v s2 =>
      unfold LkExprMapEntryVal.atPtr at h1 h2
      have hk : k1 = k2 := c64_eq (a := es) (m := m) (by framecalc using h1) (by framecalc using h2)
      have hv : v1 = v2 :=
        c64_eq (a := es + 8#64) (m := m) (by framecalc using h1) (by framecalc using h2)
      have hh : h1v = h2v :=
        c32_eq (a := es + 16#64) (m := m) (by framecalc using h1) (by framecalc using h2)
      have hs : s1 = s2 :=
        c32_eq (a := es + 20#64) (m := m) (by framecalc using h1) (by framecalc using h2)
      subst hk; subst hv; subst hh; subst hs; rfl
    subst hxy
    congr 1
    exact lkExprMapEntriesMem_det_s (by simpa using hl) (by fperm h1) (by fperm h2)

private theorem lkExprPsetEntriesMem_det_s :
    ∀ {es : BitVec 64} {xs ys : List LkExprPairEntryVal} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      xs.length = ys.length →
      (lkExprPsetEntriesMem es xs ⋆ R1) m → (lkExprPsetEntriesMem es ys ⋆ R2) m → xs = ys
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, _ :: _, [], _, _, _, hl, _, _ => by simp at hl
  | _, [], _ :: _, _, _, _, hl, _, _ => by simp at hl
  | es, x :: xs, y :: ys, R1, R2, m, hl, h1, h2 => by
    simp only [lkExprPsetEntriesMem] at h1 h2
    have hxy : x = y := by
      cases x with | mk a1 b1 h1v p1 s1 =>
      cases y with | mk a2 b2 h2v p2 s2 =>
      unfold LkExprPairEntryVal.atPtr at h1 h2
      have ha : a1 = a2 := c64_eq (a := es) (m := m) (by framecalc using h1) (by framecalc using h2)
      have hb : b1 = b2 :=
        c64_eq (a := es + 8#64) (m := m) (by framecalc using h1) (by framecalc using h2)
      have hh : h1v = h2v :=
        c32_eq (a := es + 16#64) (m := m) (by framecalc using h1) (by framecalc using h2)
      have hp : p1 = p2 :=
        c32_eq (a := es + 20#64) (m := m) (by framecalc using h1) (by framecalc using h2)
      have hs : s1 = s2 :=
        c64_eq (a := es + 24#64) (m := m) (by framecalc using h1) (by framecalc using h2)
      subst ha; subst hb; subst hh; subst hp; subst hs; rfl
    subst hxy
    congr 1
    exact lkExprPsetEntriesMem_det_s (by simpa using hl) (by fperm h1) (by fperm h2)

private theorem lkRtMetaMem_eq_of_same_mem {rt : BitVec 64} {rm0 rm1 : LkRtMeta}
    {R0 R1 : Mem 64 → Prop} {m : Mem 64}
    (h0 : (lkRtMetaMem rt rm0 ⋆ R0) m) (h1 : (lkRtMetaMem rt rm1 ⋆ R1) m) :
    lkRtMetaMem rt rm0 = lkRtMetaMem rt rm1 ∧
    rm0.delStack = rm1.delStack ∧
    BitVec.ofNat 64 rm0.delLen = BitVec.ofNat 64 rm1.delLen ∧
    BitVec.ofNat 64 rm0.delCap = BitVec.ofNat 64 rm1.delCap ∧
    BitVec.ofNat 64 rm0.liveObjs = BitVec.ofNat 64 rm1.liveObjs ∧
    BitVec.ofNat 64 rm0.liveMpzLimbs = BitVec.ofNat 64 rm1.liveMpzLimbs ∧
    BitVec.ofNat 64 rm0.oomDrops = BitVec.ofNat 64 rm1.oomDrops := by
  unfold lkRtMetaMem at h0 h1 ⊢
  have c0 : rm0.delStack = rm1.delStack :=
    c64_eq (a := rt + 1552#64) (m := m) (by framecalc using h0) (by framecalc using h1)
  have c1 : BitVec.ofNat 64 rm0.delLen = BitVec.ofNat 64 rm1.delLen :=
    c64_eq (a := rt + 1560#64) (m := m) (by framecalc using h0) (by framecalc using h1)
  have c2 : BitVec.ofNat 64 rm0.delCap = BitVec.ofNat 64 rm1.delCap :=
    c64_eq (a := rt + 1568#64) (m := m) (by framecalc using h0) (by framecalc using h1)
  have c3 : BitVec.ofNat 64 rm0.liveObjs = BitVec.ofNat 64 rm1.liveObjs :=
    c64_eq (a := rt + 1576#64) (m := m) (by framecalc using h0) (by framecalc using h1)
  have c4 : BitVec.ofNat 64 rm0.liveMpzLimbs = BitVec.ofNat 64 rm1.liveMpzLimbs :=
    c64_eq (a := rt + 1584#64) (m := m) (by framecalc using h0) (by framecalc using h1)
  have c5 : BitVec.ofNat 64 rm0.oomDrops = BitVec.ofNat 64 rm1.oomDrops :=
    c64_eq (a := rt + 1592#64) (m := m) (by framecalc using h0) (by framecalc using h1)
  exact ⟨by rw [c0, c1, c2, c3, c4, c5], c0, c1, c2, c3, c4, c5⟩

private theorem sfTcStatePrivOwn_replace_disj {rt : BitVec 64} {H : LkHeapMap}
    {stRaw pool envPtr : BitVec 64} {P A1 B1 A2 : Mem 64 → Prop}
    {dom : BitVec 64 → Prop} {m mw mR : Mem 64}
    (hA1 : ∀ ma, A1 ma → ∀ k, k ∈ ma ↔ dom k)
    (hB1 : ∀ mb, B1 mb → ∀ k, k ∈ mb ↔ dom k)
    (hP : ((LkLiveHeapExtCore rt H ⋆ sfTcStateCleanMem stRaw rt pool envPtr ⋆ P) ⋆ A1) m)
    (hm : (B1 ⋆ Eq mR) m) (hmw : (A2 ⋆ Eq mR) mw)
    (hOwn : sfTcStatePrivOwn rt stRaw m) : sfTcStatePrivOwn rt stRaw mw := by
  obtain ⟨mP, mA1, hu1, hd1, hPmP, hAm1⟩ := sep_iff.mp hP
  obtain ⟨mB1, mR0, hu0, hd0, hBm1, hR0⟩ := sep_iff.mp hm
  obtain ⟨mA2, mR2, hu2, hd2, hAm2, hR2⟩ := sep_iff.mp hmw
  subst hR0; subst hR2
  have hmPR : mP = mR := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    by_cases hk : dom k
    · have hkA : k ∈ mA1 := (hA1 mA1 hAm1 k).mpr hk
      have hkB : k ∈ mB1 := (hB1 mB1 hBm1 k).mpr hk
      have hnp : k ∉ mP := fun hp =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hp, hkA⟩)
      have hnr : k ∉ mR := fun hr =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd0 k)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hkB, hr⟩)
      rw [Std.ExtHashMap.getElem?_eq_none hnp, Std.ExtHashMap.getElem?_eq_none hnr]
    · have hkA : k ∉ mA1 := fun h => hk ((hA1 mA1 hAm1 k).mp h)
      have hkB : k ∉ mB1 := fun h => hk ((hB1 mB1 hBm1 k).mp h)
      have hm1 : m[k]? = mP[k]? := by
        rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hkA, Option.none_or]
      have hm0 : m[k]? = mR[k]? := by
        rw [← hu0, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hkB, Option.or_none]
      exact hm1.symm.trans hm0
  subst hmPR
  have hCellKeep : ∀ (a v : BitVec 64) {Ra : Mem 64 → Prop},
      (cell64 a v ⋆ Ra) mP →
      ∀ v' Rw, (cell64 a v' ⋆ Rw) mw → (cell64 a v' ⋆ (Ra ⋆ Eq mA1)) m := by
    intro a v Ra hRa v' Rw hRw
    have hPmW : (cell64 a v ⋆ (Ra ⋆ Eq mA2)) mw := by
      have t : ((cell64 a v ⋆ Ra) ⋆ Eq mA2) mw := by
        rw [sep_comm]; exact sep_iff.mpr ⟨mA2, mP, hu2, hd2, rfl, hRa⟩
      fperm t
    have hvEq : v' = v := sfCell64_agree hRw hPmW
    subst hvEq
    have t : ((cell64 a v' ⋆ Ra) ⋆ Eq mA1) m := sep_iff.mpr ⟨mP, mA1, hu1, hd1, hRa, rfl⟩
    fperm t
  obtain ⟨mCore, mStP, huC, hdC,
    ⟨regs0, live0, rm0, addrs0, dsR0, dsC0, _, _, _, _, _, _, hCoreM⟩, hStP⟩ :=
    sep_iff.mp (by fperm hPmP :
      (LkLiveHeapExtCore rt H ⋆ (sfTcStateCleanMem stRaw rt pool envPtr ⋆ P)) mP)
  obtain ⟨regsO, liveO, RO, hmO, hNgO, hMpO, hPsO⟩ := hOwn
  have hmMh0 : (MultiHeapInv rt regs0 live0 ⋆
      (lkRtMetaMem rt rm0 ⋆ lkDelStackMem rm0 [] dsR0 dsC0 ⋆ lkHeapObjsMem H addrs0 ⋆
       Eq mStP ⋆ Eq mA1)) m := by
    have t : (((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
        lkDelStackMem rm0 [] dsR0 dsC0 ⋆ lkHeapObjsMem H addrs0) ⋆ Eq mStP) ⋆ Eq mA1) m :=
      sep_iff.mpr ⟨mP, mA1, hu1, hd1, sep_iff.mpr ⟨mCore, mStP, huC, hdC, hCoreM, rfl⟩, rfl⟩
    fperm t
  obtain ⟨_, hm0Eq, _⟩ := sep_tighten_r hmMh0
  obtain ⟨_, hmOEq, _⟩ := sep_tighten_r hmO
  obtain ⟨rfl, rfl, _⟩ := multiHeapInv_det_split hm0Eq hmOEq
  have hmMhw : (MultiHeapInv rt regs0 live0 ⋆
      (lkRtMetaMem rt rm0 ⋆ lkDelStackMem rm0 [] dsR0 dsC0 ⋆ lkHeapObjsMem H addrs0 ⋆
       Eq mStP ⋆ Eq mA2)) mw := by
    have t : (Eq mA2 ⋆ ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
        lkDelStackMem rm0 [] dsR0 dsC0 ⋆ lkHeapObjsMem H addrs0) ⋆ Eq mStP)) mw :=
      sep_iff.mpr ⟨mA2, mP, hu2, hd2, rfl, sep_iff.mpr ⟨mCore, mStP, huC, hdC, hCoreM, rfl⟩⟩
    fperm t
  obtain ⟨mSt, mPo, huS, hdS, ⟨ngP0, ngI0, ev0, hSt⟩, _⟩ := sep_iff.mp hStP
  have hStInP : ∀ {Qst : Mem 64 → Prop}, Qst mSt → (Qst ⋆ (Eq mCore ⋆ Eq mPo)) mP := by
    intro Qst hQ
    have t : (Eq mCore ⋆ (Qst ⋆ Eq mPo)) mP :=
      sep_iff.mpr ⟨mCore, mStP, huC, hdC, rfl, sep_iff.mpr ⟨mSt, mPo, huS, hdS, hQ, rfl⟩⟩
    fperm t
  refine ⟨regs0, live0, _, hmMhw, ?_, ?_, ?_⟩
  · intro ngP Rng hNgw hne1
    obtain ⟨RngP, hNgIn⟩ : mP =*> cell64 (stRaw + 24#64) ngP0 := by
      have h1 := hStInP hSt; unfold sfNameGenMem at h1; framecalc using h1
    have hNgm := hCellKeep (stRaw + 24#64) ngP0 hNgIn ngP Rng hNgw
    have ⟨hlvNg, hsFn⟩ := hNgO ngP _ hNgm hne1
    refine ⟨hlvNg, fun s Rs hSw => ?_⟩
    have hNgEq : ngP = ngP0 := by
      have hPmW : (cell64 (stRaw + 24#64) ngP0 ⋆ (RngP ⋆ Eq mA2)) mw := by
        have t : ((cell64 (stRaw + 24#64) ngP0 ⋆ RngP) ⋆ Eq mA2) mw := by
          rw [sep_comm]; exact sep_iff.mpr ⟨mA2, mP, hu2, hd2, rfl, hNgIn⟩
        fperm t
      exact sfCell64_agree hNgw hPmW
    subst hNgEq
    obtain ⟨RprP, hPrivP⟩ : mP =*> sfCleanNgenPrivMem ngP := by
      have h1 := hStInP hSt; framecalc using h1
    obtain ⟨mPr, mPrR, huPr, hdPr, hPr, _⟩ := sep_iff.mp hPrivP
    rcases hPr with ⟨rfl, _⟩ | ⟨s0, hV0, _, _, _, _, _, _, _, hPrM⟩
    · exact absurd rfl hne1
    · obtain ⟨RsP, hSInP⟩ : mP =*> cell64 (ngP + 16#64) s0 := by
        obtain ⟨_, _, hAt⟩ := sfNameMkStr_ctorObj_atPtr (p := ngP) (pre := 1#64) (s := s0)
          (hash := hV0) (cap2 := allocCap 32) (by decide) (by decide)
        obtain ⟨R1, h1⟩ : mPr =*> cell64 (ngP + 16#64) s0 := by
          dsimp only at hPrM; rw [hAt] at hPrM; framecalc using hPrM
        have t := sep_iff.mpr ⟨mPr, mPrR, huPr, hdPr, h1, rfl⟩
        exact ⟨R1 ⋆ Eq mPrR, by fperm t⟩
      exact hsFn s _ (hCellKeep (ngP + 16#64) s0 hSInP s Rs hSw)
  · intro off hoff es cap Rm hMw hes
    obtain ⟨RmpP, hMpInP⟩ : mP =*> sfCleanExprMapMem (stRaw + off) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      have h1 := hStInP hSt
      rcases hoff with rfl | rfl | rfl | rfl | rfl <;> framecalc using h1
    obtain ⟨mM, mMR, huM, hdM, ⟨es0, cap0, len0, hMbr⟩, _⟩ := sep_iff.mp hMpInP
    obtain ⟨RhP, hHdrIn⟩ : mP =*> lkExprMapHdrMem (stRaw + off) es0 cap0 len0 := by
      by_cases hz : es0 = 0#64
      · rw [ite_eq_left hz] at hMbr; subst hz
        exact ⟨Eq mMR, sep_iff.mpr ⟨mM, mMR, huM, hdM, hMbr, rfl⟩⟩
      · rw [ite_eq_right hz] at hMbr; rcases hMbr with ⟨_, _, _, _, _, _, hM1⟩
        have t := sep_iff.mpr ⟨mM, mMR, huM, hdM, hM1, rfl⟩; framecalc using t
    have hEsIn : (cell64 (stRaw + off) es0 ⋆ (cell64 (stRaw + off + 8#64) cap0 ⋆
        cell64 (stRaw + off + 16#64) len0 ⋆ RhP)) mP := by
      unfold lkExprMapHdrMem at hHdrIn; fperm hHdrIn
    have hCapIn : (cell64 (stRaw + off + 8#64) cap0 ⋆ (cell64 (stRaw + off) es0 ⋆
        cell64 (stRaw + off + 16#64) len0 ⋆ RhP)) mP := by
      unfold lkExprMapHdrMem at hHdrIn; fperm hHdrIn
    have hEsW := hCellKeep (stRaw + off) es0 hEsIn es _ (by fperm hMw)
    have hCapW := hCellKeep (stRaw + off + 8#64) cap0 hCapIn cap _ (by fperm hMw)
    have hEsEq : es = es0 := by
      have h0 : ((cell64 (stRaw + off) es0 ⋆ (cell64 (stRaw + off + 8#64) cap0 ⋆
          cell64 (stRaw + off + 16#64) len0 ⋆ RhP)) ⋆ Eq mA1) m :=
        sep_iff.mpr ⟨mP, mA1, hu1, hd1, hEsIn, rfl⟩
      exact sfCell64_agree hEsW (by fperm h0)
    have hCapEq : cap = cap0 := by
      have h0 : ((cell64 (stRaw + off + 8#64) cap0 ⋆ (cell64 (stRaw + off) es0 ⋆
          cell64 (stRaw + off + 16#64) len0 ⋆ RhP)) ⋆ Eq mA1) m :=
        sep_iff.mpr ⟨mP, mA1, hu1, hd1, hCapIn, rfl⟩
      exact sfCell64_agree hCapW (by fperm h0)
    subst hEsEq; subst hCapEq
    have hBothM : (cell64 (stRaw + off) es ⋆ cell64 (stRaw + off + 8#64) cap ⋆
        (cell64 (stRaw + off + 16#64) len0 ⋆ RhP ⋆ Eq mA1)) m := by
      have t := sep_iff.mpr ⟨mP, mA1, hu1, hd1, hHdrIn, rfl⟩
      unfold lkExprMapHdrMem at t; fperm t
    exact hMpO off hoff es cap _ hBothM hes
  · intro off hoff es cap Rs hSw hes
    obtain ⟨RpsP, hPsInP⟩ : mP =*> sfCleanExprPsetMem (stRaw + off) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      have h1 := hStInP hSt
      rcases hoff with rfl | rfl <;> framecalc using h1
    obtain ⟨mM, mMR, huM, hdM, ⟨es0, cap0, len0, hMbr⟩, _⟩ := sep_iff.mp hPsInP
    obtain ⟨RhP, hHdrIn⟩ : mP =*> lkExprPsetHdrMem (stRaw + off) es0 cap0 len0 := by
      by_cases hz : es0 = 0#64
      · rw [ite_eq_left hz] at hMbr; subst hz
        exact ⟨Eq mMR, sep_iff.mpr ⟨mM, mMR, huM, hdM, hMbr, rfl⟩⟩
      · rw [ite_eq_right hz] at hMbr; rcases hMbr with ⟨_, _, _, _, _, _, hM1⟩
        have t := sep_iff.mpr ⟨mM, mMR, huM, hdM, hM1, rfl⟩; framecalc using t
    have hEsIn : (cell64 (stRaw + off) es0 ⋆ (cell64 (stRaw + off + 8#64) cap0 ⋆
        cell64 (stRaw + off + 16#64) len0 ⋆ RhP)) mP := by
      unfold lkExprPsetHdrMem at hHdrIn; fperm hHdrIn
    have hCapIn : (cell64 (stRaw + off + 8#64) cap0 ⋆ (cell64 (stRaw + off) es0 ⋆
        cell64 (stRaw + off + 16#64) len0 ⋆ RhP)) mP := by
      unfold lkExprPsetHdrMem at hHdrIn; fperm hHdrIn
    have hEsW := hCellKeep (stRaw + off) es0 hEsIn es _ (by fperm hSw)
    have hCapW := hCellKeep (stRaw + off + 8#64) cap0 hCapIn cap _ (by fperm hSw)
    have hEsEq : es = es0 := by
      have h0 : ((cell64 (stRaw + off) es0 ⋆ (cell64 (stRaw + off + 8#64) cap0 ⋆
          cell64 (stRaw + off + 16#64) len0 ⋆ RhP)) ⋆ Eq mA1) m :=
        sep_iff.mpr ⟨mP, mA1, hu1, hd1, hEsIn, rfl⟩
      exact sfCell64_agree hEsW (by fperm h0)
    have hCapEq : cap = cap0 := by
      have h0 : ((cell64 (stRaw + off + 8#64) cap0 ⋆ (cell64 (stRaw + off) es0 ⋆
          cell64 (stRaw + off + 16#64) len0 ⋆ RhP)) ⋆ Eq mA1) m :=
        sep_iff.mpr ⟨mP, mA1, hu1, hd1, hCapIn, rfl⟩
      exact sfCell64_agree hCapW (by fperm h0)
    subst hEsEq; subst hCapEq
    have hBothM : (cell64 (stRaw + off) es ⋆ cell64 (stRaw + off + 8#64) cap ⋆
        (cell64 (stRaw + off + 16#64) len0 ⋆ RhP ⋆ Eq mA1)) m := by
      have t := sep_iff.mpr ⟨mP, mA1, hu1, hd1, hHdrIn, rfl⟩
      unfold lkExprPsetHdrMem at t; fperm t
    exact hPsO off hoff es cap _ hBothM hes


public section

/-- **Real Unconditional `lkTcStateInitExtSpec` Preservation over `LkLiveHeapExtCore rt H`**:
transforms `region stRaw 216` into freeing-safe `sfTcStateCleanMem stRaw rt pool envPtr` PLUS
`sfTcStatePrivOwn rt stRaw` while preserving `LkLiveHeapExtCore rt H`, `P`, and `kept`! -/
theorem lkTcStateInitExtSpec_pres_extCore {rt : BitVec 64} {H : LkHeapMap}
    {stRaw pool envPtr : BitVec 64} {P : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post [i32]}
    (hCore : (LkLiveHeapExtCore rt H ⋆ region stRaw 216 ⋆ P) m)
    (hOwned : SfScratchOwned (sfScratchOwn rt) kept m)
    (hInit : lkTcStateInitExtSpec (stRaw, rt, pool, envPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkTcStateInitExtSpec (stRaw, rt, pool, envPtr, ()) m
      (fun (ok, ()) m' => Q (ok, ()) m' ∧
        (ok ≠ 0#32 →
          (LkLiveHeapExtCore rt H ⋆ sfTcStateCleanMem stRaw rt pool envPtr ⋆ P) m' ∧
          sfTcStatePrivOwn rt stRaw m' ∧
          SfScratchOwned (sfScratchOwn rt) kept m'))
      (fun _ _ _ _ => False) := by
  rcases hInit with ⟨ver, R, hmR, hk1⟩
  have hLocK : SfHeapExtCoreLocal rt (SfScratchOwned (sfScratchOwn rt) kept) :=
    sfScratchOwned_extLocal
      (fun sz p => sfHeapExtCoreLocal_of_coreLocal (sfScratchOwn_local rt sz p)) kept
  have hstep1 : ∃ (R0 : Mem 64 → Prop),
      (if envPtr = 0#64 then ver = 0#64 ∧ (region stRaw 216 ⋆ R0) m
       else (cell64 (envPtr + 40#64) ver ⋆ region stRaw 216 ⋆ R0) m) ∧
      (∀ m1,
        (if envPtr = 0#64 then (lkTcStateInitPreNgen stRaw rt pool envPtr 0#64 ⋆ R0) m1
         else (cell64 (envPtr + 40#64) ver ⋆
               lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver) ⋆ R0) m1) →
        ((if envPtr = 0#64 then (lkTcStateInitPreNgen stRaw rt pool envPtr 0#64 ⋆ R) m1
          else (cell64 (envPtr + 40#64) ver ⋆
                lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver) ⋆ R) m1) ∧
         (LkLiveHeapExtCore rt H ⋆
          lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver) ⋆ P) m1 ∧
         SfScratchOwned (sfScratchOwn rt) kept m1)) := by
    by_cases henv : envPtr = 0#64
    · rw [ite_eq_left henv] at hmR
      rcases hmR with ⟨rfl, hmR0⟩
      obtain ⟨mR0, hmR0Eq, hR0⟩ := sep_tighten_r hmR0
      refine ⟨Eq mR0, by rw [ite_eq_left henv]; exact ⟨rfl, hmR0Eq⟩, fun m1 hm1 => ?_⟩
      rw [ite_eq_left henv] at hm1 ⊢
      obtain ⟨hRep, hOwn1⟩ := sep_sameDom_replace_extCoreLocal hLocK
        (dom := fun k => ∃ i < 216, k = stRaw + BitVec.ofNat 64 i)
        (fun _ => region_mem_iff) (fun _ => region_mem_iff)
        (by fperm hCore : ((LkLiveHeapExtCore rt H ⋆ P) ⋆ region stRaw 216) m)
        hmR0Eq hm1 hOwned
      refine ⟨sep_mono_r (fun _ h => h ▸ hR0) hm1, ?_, hOwn1⟩
      rw [lkTcEnvVerTag, ite_eq_left henv]; fperm hRep
    · rw [ite_eq_right henv] at hmR
      obtain ⟨mR0, hmR0Eq, hR0⟩ := sep_tighten_r
        (by fperm hmR : ((cell64 (envPtr + 40#64) ver ⋆ region stRaw 216) ⋆ R) m)
      have hmR0Eq' : (cell64 (envPtr + 40#64) ver ⋆ region stRaw 216 ⋆ Eq mR0) m := by fperm hmR0Eq
      refine ⟨Eq mR0, by rw [ite_eq_right henv]; exact hmR0Eq', fun m1 hm1 => ?_⟩
      rw [ite_eq_right henv] at hm1 ⊢
      obtain ⟨hRep, hOwn1⟩ := sep_fixed_sameDom_replace_extCoreLocal hLocK cell64_det_i
        (dom := fun k => ∃ i < 216, k = stRaw + BitVec.ofNat 64 i)
        (fun _ => region_mem_iff) (fun _ => region_mem_iff)
        (by fperm hCore : ((LkLiveHeapExtCore rt H ⋆ P) ⋆ region stRaw 216) m)
        hmR0Eq' hm1 hOwned
      refine ⟨sep_mono_r (fun _ hr => hr ▸ hR0) hm1, by fperm hRep, hOwn1⟩
  obtain ⟨R0, hmR0, hStep1⟩ := hstep1
  refine ⟨ver, R0, hmR0, fun m1 hm1 => ?_⟩
  obtain ⟨hm1R, hCore1, hOwn1⟩ := hStep1 m1 hm1
  obtain ⟨regs1, live1, rm1, Rng, hmNg1, hOomNg, hOkNg⟩ := hk1 m1 hm1R
  let stNoNg : Mem 64 → Prop :=
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
    lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆ lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
    lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver)
  obtain ⟨mCore1, mRest1, hu1, hd1,
    ⟨regs0, live0, rm0, addrs0, dsR0, dsC0, hnd, hdom, hwf, hd0, hc0, hcp, hCoreM1⟩, hRest1⟩ :=
    sep_iff.mp (by fperm hCore1 :
      (LkLiveHeapExtCore rt H ⋆
        (lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver) ⋆ P)) m1)
  have hCoreFlat1 : (MultiHeapInv rt regs0 live0 ⋆
      (lkRtMetaMem rt rm0 ⋆ region (stRaw + 24#64) 16 ⋆
       lkDelStackMem rm0 [] dsR0 dsC0 ⋆ lkHeapObjsMem H addrs0 ⋆ stNoNg ⋆ P)) m1 := by
    have t := sep_iff.mpr ⟨mCore1, mRest1, hu1, hd1, hCoreM1, hRest1⟩
    unfold lkTcStateInitPreNgen at t; dsimp only [stNoNg]; fperm t
  obtain ⟨mA0, hMh0Eq, hA0⟩ := sep_tighten_r hCoreFlat1
  obtain ⟨mA1, hMh1Eq, hA1⟩ := sep_tighten_r
    (by fperm hmNg1 : (MultiHeapInv rt regs1 live1 ⋆
      (lkRtMetaMem rt rm1 ⋆ region (stRaw + 24#64) 16 ⋆ Rng)) m1)
  obtain ⟨rfl, rfl, hAEq⟩ := multiHeapInv_det_split hMh0Eq hMh1Eq
  subst hAEq
  obtain ⟨mB0, hRm0Eq, hB0⟩ := sep_tighten_r (by fperm hA0 :
    (lkRtMetaMem rt rm0 ⋆ (region (stRaw + 24#64) 16 ⋆ lkDelStackMem rm0 [] dsR0 dsC0 ⋆
      lkHeapObjsMem H addrs0 ⋆ stNoNg ⋆ P)) mA0)
  obtain ⟨mB1, hRm1Eq, hB1⟩ := sep_tighten_r (by fperm hA1 :
    (lkRtMetaMem rt rm1 ⋆ (region (stRaw + 24#64) 16 ⋆ Rng)) mA0)
  have hBEq : mB0 = mB1 := lkRtMetaMem_det_split hRm0Eq hRm1Eq
  subst hBEq
  have hRmEq1 := lkRtMetaMem_eq_of_same_mem hRm0Eq hRm1Eq
  obtain ⟨mC0, hNg0Eq, hC0⟩ := sep_tighten_r (by fperm hB0 :
    (region (stRaw + 24#64) 16 ⋆ (lkDelStackMem rm0 [] dsR0 dsC0 ⋆
      lkHeapObjsMem H addrs0 ⋆ stNoNg ⋆ P)) mB0)
  obtain ⟨mC1, hNg1Eq, hC1⟩ := sep_tighten_r hB1
  have hCEq : mC0 = mC1 :=
    sep_fixedDom_cancel (hasFixedDom_region _ 16) (hasFixedDom_region _ 16) hNg0Eq hNg1Eq
  subst hCEq
  have hKept1 : ∀ bp ∈ kept, live0 bp.2 = some (allocCap bp.1.toNat) := by
    intro bp hbp
    obtain ⟨regsB, liveB, RB, hmB, hlvB⟩ := hOwn1 bp hbp
    obtain ⟨_, hmBEq, _⟩ := sep_tighten_r hmB
    obtain ⟨_, hlvEqB, _⟩ := multiHeapInv_det_split hMh0Eq hmBEq
    rwa [hlvEqB]
  have hmNg1Eq : (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm1 ⋆ region (stRaw + 24#64) 16 ⋆
      Eq mC0) m1 := by
    obtain ⟨m1a, _, hu1a, hd1a, h1a, rfl⟩ := sep_iff.mp hMh0Eq
    obtain ⟨m2a, _, hu2a, hd2a, h2a, rfl⟩ := sep_iff.mp hRm1Eq
    have t : (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm1 ⋆
        (region (stRaw + 24#64) 16 ⋆ Eq mC0))) m1 :=
      sep_iff.mpr ⟨m1a, mA0, hu1a, hd1a, h1a, sep_iff.mpr ⟨m2a, mB0, hu2a, hd2a, h2a, hNg0Eq⟩⟩
    fperm t
  refine ⟨regs0, live0, rm1, Eq mC0, hmNg1Eq, fun mOom hoom hmOom => ?_, fun s m2 hs => ?_⟩
  · exact ⟨hOomNg mOom hoom (sep_mono_r (fun _ h => h ▸ hC1) hmOom), fun hne => absurd rfl hne⟩
  · rcases hs with ⟨regs2, cap1, hgeom1, hsNe, hsAl, hsNs, h46, hcap1, hlvNoneS, hm2⟩
    have hm2Rng := sep_mono_r (fun _ h => h ▸ hC1) hm2
    have hMkPre := hOkNg s m2 ⟨regs2, cap1, hgeom1, hsNe, hsAl, hsNs, h46, hcap1, hlvNoneS, hm2Rng⟩
    rcases hMkPre with ⟨preH, bs, regs2b, live2b, rm2b, Rmk, hNAt, hSAt, hm2Mk, hOomMk, hOkMk⟩
    have hm2C0 : (MultiHeapInv rt regs2 (live0.insert s cap1) ⋆
        (lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
         (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆ cell64 (s + 8#64) 14#64 ⋆
          cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
          bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (cap1 - 46) ⋆
          region (stRaw + 24#64) 16 ⋆ lkDelStackMem rm0 [] dsR0 dsC0 ⋆
          lkHeapObjsMem H addrs0 ⋆ stNoNg ⋆ P))) m2 := by
      have t := sep_mono_r (fun _ h => h ▸ hC0) hm2; fperm t
    obtain ⟨mD0, hMh2Eq, hD0⟩ := sep_tighten_r hm2C0
    obtain ⟨mD1, hMh2bEq, hD1⟩ := sep_tighten_r
      (by fperm hm2Mk : (MultiHeapInv rt regs2b live2b ⋆ (lkRtMetaMem rt rm2b ⋆ Rmk)) m2)
    obtain ⟨rfl, rfl, hDEq⟩ := multiHeapInv_det_split hMh2Eq hMh2bEq
    subst hDEq
    obtain ⟨mE0, hRm2Eq, hE0⟩ := sep_tighten_r hD0
    obtain ⟨mE1, hRm2bEq, hE1⟩ := sep_tighten_r hD1
    have hEEq : mE0 = mE1 := lkRtMetaMem_det_split hRm2Eq hRm2bEq
    subst hEEq
    have hRmEq2 := lkRtMetaMem_eq_of_same_mem hRm2Eq hRm2bEq
    have hm2MkEq : (MultiHeapInv rt regs2 (live0.insert s cap1) ⋆
        lkRtMetaMem rt rm2b ⋆ Eq mE0) m2 := by
      obtain ⟨m1a, _, hu1a, hd1a, h1a, rfl⟩ := sep_iff.mp hMh2Eq
      have t : (MultiHeapInv rt regs2 (live0.insert s cap1) ⋆
          (lkRtMetaMem rt rm2b ⋆ Eq mE0)) m2 := sep_iff.mpr ⟨m1a, mD0, hu1a, hd1a, h1a, hRm2bEq⟩
      fperm t
    refine ⟨preH, bs, regs2, live0.insert s cap1, rm2b, Eq mE0,
      hNAt, hSAt, hm2MkEq, fun mOom hoom hmOom => ?_, fun nm m3 hnm => ?_⟩
    · refine lkDecExtOrDecodeSpec_mono _ _ _ _ _ _
        (hOomMk mOom hoom (sep_mono_r (fun _ h => h ▸ hE1) hmOom)) fun _ m2a h2a =>
        lkDecExtOrDecodeSpec_mono _ _ _ _ _ _ h2a fun _ m3a ⟨R2, hmR2, hbr⟩ => ⟨R2, hmR2, ?_⟩
      simp only [↓reduceIte] at hbr ⊢
      exact fun m4 hm4 => ⟨hbr m4 hm4, fun hne => absurd rfl hne⟩
    · rcases hnm with ⟨regs3, cap2, hgeom2, hnmNe, hnmAl, hnmNs, h32, hcap2, hlvNoneNm, hm3⟩
      have hm3Rmk := sep_mono_r (fun _ h => h ▸ hE1) hm3
      obtain ⟨R3, hm3Ng, hbr3⟩ := hOkMk nm m3 ⟨regs3, cap2, hgeom2, hnmNe, hnmAl, hnmNs, h32,
        hcap2, hlvNoneNm, hm3Rmk⟩
      rw [ite_eq_right hnmNe] at hbr3
      obtain ⟨mNg3, hm3NgEq, hR3⟩ := sep_tighten_r hm3Ng
      refine ⟨Eq mNg3, hm3NgEq, ?_⟩; rw [ite_eq_right hnmNe]; intro m4 hm4
      refine ⟨hbr3 m4 (sep_mono_r (fun _ h => h ▸ hR3) hm4), fun _ => ?_⟩
      have hm3E0 := sep_mono_r (fun _ h => h ▸ hE0) hm3
      have hcap1Fit : cap1 ≤ 2 ^ 64 := by rw [hcap1]; decide
      have hcap2Fit : cap2 ≤ 2 ^ 64 := by rw [hcap2]; decide
      let hashV := lkMixHash preH (lkHashStrBytes bs 11#64)
      obtain ⟨_, _, hSAtPtr⟩ := sfKernelFresh_strObj_atPtr (s := s) h46 hcap1Fit
      obtain ⟨_, _, hNAtPtr⟩ := sfNameMkStr_ctorObj_atPtr (p := nm) (pre := 1#64) (s := s)
        (hash := hashV) h32 hcap2Fit
      have hsNeNm : s ≠ nm := fun heq => by
        rw [heq, AllocMap.insert_self] at hlvNoneNm; cases hlvNoneNm
      have hlvNoneNm0 : live0 nm = none := by
        rwa [AllocMap.insert_ne _ hsNeNm.symm] at hlvNoneNm
      let rm3 : LkRtMeta := { rm0 with liveObjs := (BitVec.ofNat 64 rm2b.liveObjs + 1#64).toNat }
      have hRm3Eq : lkRtMetaMem rt { rm2b with
          liveObjs := (BitVec.ofNat 64 rm2b.liveObjs + 1#64).toNat } = lkRtMetaMem rt rm3 := by
        unfold lkRtMetaMem; dsimp only [rm3]
        rw [hRmEq2.2.1.symm, hRmEq1.2.1.symm,
          hRmEq2.2.2.1.symm, hRmEq1.2.2.1.symm,
          hRmEq2.2.2.2.1.symm, hRmEq1.2.2.2.1.symm,
          hRmEq2.2.2.2.2.2.1.symm, hRmEq1.2.2.2.2.2.1.symm,
          hRmEq2.2.2.2.2.2.2.symm, hRmEq1.2.2.2.2.2.2.symm]
      let sObj : LkHeapObj :=
        { hdr := lkStrHdr, cap := allocCap 46, pay := .string 14 14 13 lkKernelFreshBytes }
      let nmObj : LkHeapObj :=
        { hdr := lkMkCtorHdr 1 2 8, cap := allocCap 32
        , pay := .ctor [1#64, s] (scalarToBytes i64 hashV) }
      have hCore3 : ((LkLiveHeapExtCore rt H ⋆
          ((nmObj.atPtr nm ⋆ sObj.atPtr s) ⋆ stNoNg ⋆ P)) ⋆ region (stRaw + 24#64) 16) m3 := by
        have t0 : ((MultiHeapInv rt regs3 ((live0.insert s cap1).insert nm cap2) ⋆
            lkRtMetaMem rt rm3 ⋆ lkDelStackMem rm3 [] dsR0 dsC0 ⋆ lkHeapObjsMem H addrs0) ⋆
            (((nmObj.atPtr nm ⋆ sObj.atPtr s) ⋆ stNoNg ⋆ P) ⋆ region (stRaw + 24#64) 16)) m3 := by
          rw [← hRm3Eq]
          change ((MultiHeapInv rt regs3 ((live0.insert s cap1).insert nm cap2) ⋆
              lkRtMetaMem rt
                { rm2b with liveObjs := (BitVec.ofNat 64 rm2b.liveObjs + 1#64).toNat } ⋆
              lkDelStackMem rm0 [] dsR0 dsC0 ⋆ lkHeapObjsMem H addrs0) ⋆ _) m3
          dsimp only [sObj, nmObj]; rw [← hcap1, ← hcap2, hSAtPtr, hNAtPtr]; fperm hm3E0
        have t1 := sep_mono (P' := LkLiveHeapExtCore rt H) (fun _ hc =>
          ⟨regs3, (live0.insert s cap1).insert nm cap2, rm3, addrs0, dsR0, dsC0, hnd, hdom,
           fun q o hqo => by
            have w := hwf q o hqo
            have hqs : q ≠ s := fun heq => by rw [heq, hlvNoneS] at w; cases w.2.2.2.2.1
            have hqn : q ≠ nm := fun heq => by rw [heq, hlvNoneNm0] at w; cases w.2.2.2.2.1
            refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by
              rw [AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqs]; exact w.2.2.2.2.1,
              w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun mpD lcap hmb => ?_⟩
            have wm := w.2.2.2.2.2.2.2 mpD lcap hmb
            have hms : mpD ≠ s := fun heq => by rw [heq, hlvNoneS] at wm; cases wm.2.2
            have hmn : mpD ≠ nm := fun heq => by rw [heq, hlvNoneNm0] at wm; cases wm.2.2
            exact ⟨wm.1, wm.2.1, by
              rw [AllocMap.insert_ne _ hmn, AllocMap.insert_ne _ hms]; exact wm.2.2⟩,
           hd0, hc0, fun hpos => by
            obtain ⟨h1, h2, h3, h4, h5⟩ := hcp hpos
            have hds : rm0.delStack ≠ s := fun heq => by rw [heq, hlvNoneS] at h5; cases h5
            have hdn : rm0.delStack ≠ nm := fun heq => by rw [heq, hlvNoneNm0] at h5; cases h5
            exact ⟨h1, h2, h3, h4,
              by rw [AllocMap.insert_ne _ hdn, AllocMap.insert_ne _ hds]; exact h5⟩,
           hc⟩) t0
        fperm t1
      have hOwn3 : SfScratchOwned (sfScratchOwn rt) kept m3 := fun bp hbp => by
        have hlvB := hKept1 bp hbp
        have hbs : bp.2 ≠ s := fun heq => by rw [heq, hlvNoneS] at hlvB; cases hlvB
        have hbn : bp.2 ≠ nm := fun heq => by rw [heq, hlvNoneNm0] at hlvB; cases hlvB
        exact ⟨regs3, (live0.insert s cap1).insert nm cap2, _, by fperm hm3E0, by
          rw [AllocMap.insert_ne _ hbn, AllocMap.insert_ne _ hbs]; exact hlvB⟩
      let K3 : Mem 64 → Prop := fun mx =>
        sfScratchOwn rt 32#64 nm mx ∧ sfScratchOwn rt 46#64 s mx ∧
        SfScratchOwned (sfScratchOwn rt) kept mx
      have hLoc3 : SfHeapExtCoreLocal rt K3 := fun hmc hm1 hm2 ⟨h1, h2, h3⟩ =>
        ⟨sfHeapExtCoreLocal_of_coreLocal (sfScratchOwn_local rt 32#64 nm) hmc hm1 hm2 h1,
         sfHeapExtCoreLocal_of_coreLocal (sfScratchOwn_local rt 46#64 s) hmc hm1 hm2 h2,
         hLocK hmc hm1 hm2 h3⟩
      obtain ⟨Rm3, hMh3⟩ : m3 =*> MultiHeapInv rt regs3 ((live0.insert s cap1).insert nm cap2) := by
        framecalc using hm3E0
      have hK3_3 : K3 m3 :=
        ⟨⟨regs3, (live0.insert s cap1).insert nm cap2, Rm3, hMh3, by
            rw [AllocMap.insert_self, hcap2]; rfl⟩,
         ⟨regs3, (live0.insert s cap1).insert nm cap2, Rm3, hMh3, by
            rw [AllocMap.insert_ne _ hsNeNm, AllocMap.insert_self, hcap1]; rfl⟩,
         hOwn3⟩
      obtain ⟨hRep4, ⟨hOwnNm4, hOwnS4, hOwn4⟩⟩ := sep_sameDom_replace_extCoreLocal hLoc3
        (dom := fun k => ∃ i < 16, k = (stRaw + 24#64) + BitVec.ofNat 64 i)
        (fun _ => region_mem_iff) (fun _ => region_mem_iff)
        hCore3 hm3NgEq hm4 hK3_3
      have hMapEmpty : ∀ (mp : BitVec 64) {mx}, lkExprMapMem mp 0#64 0#64 0#64 mx →
          sfCleanExprMapMem mp mx := fun mp _ hx => ⟨0#64, 0#64, 0#64, by simp; exact hx⟩
      have hPsetEmpty : ∀ (sp : BitVec 64) {mx}, lkExprPsetMem sp 0#64 0#64 0#64 mx →
          sfCleanExprPsetMem sp mx := fun sp _ hx => ⟨0#64, 0#64, 0#64, by simp; exact hx⟩
      have hClean4 : (LkLiveHeapExtCore rt H ⋆ sfTcStateCleanMem stRaw rt pool envPtr ⋆ P) m4 := by
        have h1 : (lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
            (lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
             lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
             lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
             lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
             lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
             lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
             (nmObj.atPtr nm ⋆ sObj.atPtr s) ⋆
             cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
             sfNameGenMem (stRaw + 24#64) nm 0#64 ⋆
             cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver) ⋆
             LkLiveHeapExtCore rt H ⋆ P)) m4 := by
          have hng : lkNameGenMem (stRaw + 24#64) nm 0#64 = sfNameGenMem (stRaw + 24#64) nm 0#64 :=
            rfl
          rw [hng] at hRep4; dsimp only [stNoNg] at hRep4; fperm hRep4
        have c0 := sep_mono (fun _ => hMapEmpty _) h1
        have c1 := sep_mono (fun _ => hMapEmpty _) (by fperm c0 :
          (lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
            (sfCleanExprMapMem (stRaw + 40#64) ⋆ lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
             lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
             lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
             lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
             lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
             (nmObj.atPtr nm ⋆ sObj.atPtr s) ⋆
             cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
             sfNameGenMem (stRaw + 24#64) nm 0#64 ⋆
             cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver) ⋆
             LkLiveHeapExtCore rt H ⋆ P)) m4)
        have c2 := sep_mono (fun _ => hMapEmpty _) (by fperm c1 :
          (lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
            (sfCleanExprMapMem (stRaw + 40#64) ⋆ sfCleanExprMapMem (stRaw + 64#64) ⋆
             lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
             lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
             lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
             lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
             (nmObj.atPtr nm ⋆ sObj.atPtr s) ⋆
             cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
             sfNameGenMem (stRaw + 24#64) nm 0#64 ⋆
             cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver) ⋆
             LkLiveHeapExtCore rt H ⋆ P)) m4)
        have c3 := sep_mono (fun _ => hMapEmpty _) (by fperm c2 :
          (lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
            (sfCleanExprMapMem (stRaw + 40#64) ⋆ sfCleanExprMapMem (stRaw + 64#64) ⋆
             sfCleanExprMapMem (stRaw + 88#64) ⋆ lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
             lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
             lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
             (nmObj.atPtr nm ⋆ sObj.atPtr s) ⋆
             cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
             sfNameGenMem (stRaw + 24#64) nm 0#64 ⋆
             cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver) ⋆
             LkLiveHeapExtCore rt H ⋆ P)) m4)
        have c4 := sep_mono (fun _ => hMapEmpty _) (by fperm c3 :
          (lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
            (sfCleanExprMapMem (stRaw + 40#64) ⋆ sfCleanExprMapMem (stRaw + 64#64) ⋆
             sfCleanExprMapMem (stRaw + 88#64) ⋆ sfCleanExprMapMem (stRaw + 112#64) ⋆
             lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
             lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
             (nmObj.atPtr nm ⋆ sObj.atPtr s) ⋆
             cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
             sfNameGenMem (stRaw + 24#64) nm 0#64 ⋆
             cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver) ⋆
             LkLiveHeapExtCore rt H ⋆ P)) m4)
        have s0 := sep_mono (fun _ => hPsetEmpty _) (by fperm c4 :
          (lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
            (sfCleanExprMapMem (stRaw + 40#64) ⋆ sfCleanExprMapMem (stRaw + 64#64) ⋆
             sfCleanExprMapMem (stRaw + 88#64) ⋆ sfCleanExprMapMem (stRaw + 112#64) ⋆
             sfCleanExprMapMem (stRaw + 136#64) ⋆ lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
             (nmObj.atPtr nm ⋆ sObj.atPtr s) ⋆
             cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
             sfNameGenMem (stRaw + 24#64) nm 0#64 ⋆
             cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver) ⋆
             LkLiveHeapExtCore rt H ⋆ P)) m4)
        have s1 := sep_mono (fun _ => hPsetEmpty _) (by fperm s0 :
          (lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
            (sfCleanExprMapMem (stRaw + 40#64) ⋆ sfCleanExprMapMem (stRaw + 64#64) ⋆
             sfCleanExprMapMem (stRaw + 88#64) ⋆ sfCleanExprMapMem (stRaw + 112#64) ⋆
             sfCleanExprMapMem (stRaw + 136#64) ⋆ sfCleanExprPsetMem (stRaw + 160#64) ⋆
             (nmObj.atPtr nm ⋆ sObj.atPtr s) ⋆
             cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
             sfNameGenMem (stRaw + 24#64) nm 0#64 ⋆
             cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver) ⋆
             LkLiveHeapExtCore rt H ⋆ P)) m4)
        have np := sep_mono (P' := sfCleanNgenPrivMem nm)
          (fun _ hp => Or.inr ⟨s, hashV, hnmNe, hnmNs, hnmAl, hsNe, hsNs, hsAl, hsNeNm.symm, hp⟩)
          (by fperm s1 : ((nmObj.atPtr nm ⋆ sObj.atPtr s) ⋆
            (sfCleanExprMapMem (stRaw + 40#64) ⋆ sfCleanExprMapMem (stRaw + 64#64) ⋆
             sfCleanExprMapMem (stRaw + 88#64) ⋆ sfCleanExprMapMem (stRaw + 112#64) ⋆
             sfCleanExprMapMem (stRaw + 136#64) ⋆ sfCleanExprPsetMem (stRaw + 160#64) ⋆
             sfCleanExprPsetMem (stRaw + 184#64) ⋆
             cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
             sfNameGenMem (stRaw + 24#64) nm 0#64 ⋆
             cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver) ⋆
             LkLiveHeapExtCore rt H ⋆ P)) m4)
        have hPack := sep_mono (P' := sfTcStateCleanMem stRaw rt pool envPtr)
          (fun _ hx => ⟨nm, 0#64, lkTcEnvVerTag envPtr ver, hx⟩)
          (by fperm np : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆
            cell64 (stRaw + 16#64) envPtr ⋆ sfNameGenMem (stRaw + 24#64) nm 0#64 ⋆
            sfCleanExprMapMem (stRaw + 40#64) ⋆ sfCleanExprMapMem (stRaw + 64#64) ⋆
            sfCleanExprMapMem (stRaw + 88#64) ⋆ sfCleanExprMapMem (stRaw + 112#64) ⋆
            sfCleanExprMapMem (stRaw + 136#64) ⋆
            sfCleanExprPsetMem (stRaw + 160#64) ⋆ sfCleanExprPsetMem (stRaw + 184#64) ⋆
            cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver) ⋆ sfCleanNgenPrivMem nm) ⋆
            (LkLiveHeapExtCore rt H ⋆ P)) m4)
        fperm hPack
      have hPriv4 : sfTcStatePrivOwn rt stRaw m4 := by
        obtain ⟨regs4, live4, R4, hmMh4, hlvNm4⟩ := hOwnNm4
        obtain ⟨regsS4, liveS4, RS4, hmS4, hlvS4⟩ := hOwnS4
        obtain ⟨_, hm4Eq, _⟩ := sep_tighten_r hmMh4
        obtain ⟨_, hmS4Eq, _⟩ := sep_tighten_r hmS4
        obtain ⟨_, hlvEqS, _⟩ := multiHeapInv_det_split hm4Eq hmS4Eq
        rw [← hlvEqS] at hlvS4
        refine ⟨regs4, live4, R4, hmMh4, ?_, ?_, ?_⟩
        · intro ngP Rng hNg _
          have hNgEq : ngP = nm :=
            c64_eq ⟨Rng, hNg⟩ (by unfold lkNameGenMem at hRep4; framecalc using hRep4)
          subst hNgEq
          refine ⟨hlvNm4, fun s' Rs' hS' => ?_⟩
          have hSEq : s' = s := c64_eq ⟨Rs', hS'⟩ (by
            dsimp only [nmObj] at hRep4; rw [← hcap2, hNAtPtr] at hRep4; framecalc using hRep4)
          subst hSEq; exact hlvS4
        · intro off hoff es cap Rm hMw hes
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
          have hes0 : es = 0#64 := by
            dsimp only [stNoNg] at hRep4; unfold lkExprMapMem at hRep4
            rcases hoff with rfl | rfl | rfl | rfl | rfl <;>
              exact c64_eq (a := stRaw + _) (m := m4)
                (by framecalc using hMw) (by framecalc using hRep4)
          exact absurd hes0 hes
        · intro off hoff es cap Rs hSw hes
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
          have hes0 : es = 0#64 := by
            dsimp only [stNoNg] at hRep4; unfold lkExprPsetMem at hRep4
            rcases hoff with rfl | rfl <;>
              exact c64_eq (a := stRaw + _) (m := m4)
                (by framecalc using hSw) (by framecalc using hRep4)
          exact absurd hes0 hes
      exact ⟨hClean4, hPriv4, hOwn4⟩

end

public section

/-- Public export of `LkHeapObj.atPtr` (non-mpz) to contiguous `region p o.cap`. -/
theorem lkHeapObj_atPtr_to_region {p : BitVec 64} {o : LkHeapObj} {m : Mem 64}
    (hwf : o.pay.Wf o.hdr o.cap) (hnoMpz : o.pay.mpzBuf? = none)
    (hcap8 : 8 ≤ o.cap) (hfit : o.cap ≤ 2 ^ 64)
    (h : o.atPtr p m) : region p o.cap m := by
  have h1 : (cell64 p o.hdr.toWord ⋆ region (p + 8#64) (o.cap - 8)) m := by
    unfold LkHeapObj.atPtr at h
    exact sep_mono_r (fun _ hp => lkObjPayload_to_region hwf hnoMpz hp) h
  exact reg_merge_i (by omega) hfit (sep_mono (fun _ hc => cell64_to_region8 hc) h1)

/-- Public export of `lkRtMetaMem rt rm` equality on overlapping memory. -/
theorem lkRtMetaMem_same_fields {rt : BitVec 64} {rm0 rm1 : LkRtMeta}
    {R0 R1 : Mem 64 → Prop} {m : Mem 64}
    (h0 : (lkRtMetaMem rt rm0 ⋆ R0) m) (h1 : (lkRtMetaMem rt rm1 ⋆ R1) m) :
    lkRtMetaMem rt rm0 = lkRtMetaMem rt rm1 ∧
    rm0.delStack = rm1.delStack ∧
    BitVec.ofNat 64 rm0.delLen = BitVec.ofNat 64 rm1.delLen ∧
    BitVec.ofNat 64 rm0.delCap = BitVec.ofNat 64 rm1.delCap ∧
    BitVec.ofNat 64 rm0.liveObjs = BitVec.ofNat 64 rm1.liveObjs ∧
    BitVec.ofNat 64 rm0.liveMpzLimbs = BitVec.ofNat 64 rm1.liveMpzLimbs ∧
    BitVec.ofNat 64 rm0.oomDrops = BitVec.ofNat 64 rm1.oomDrops :=
  lkRtMetaMem_eq_of_same_mem h0 h1

/-- Public export of `lkRtMetaMem` -> 48-byte `region`. -/
theorem lkRtMetaMem_region48 {rt : BitVec 64} {rm : LkRtMeta} {m : Mem 64}
    (hRm : lkRtMetaMem rt rm m) : region (rt + 1552#64) 48 m := by
  unfold lkRtMetaMem at hRm
  have r8 : (region (rt + 1552#64) 8 ⋆
      (cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
       cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
       cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
       cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
       cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops))) m :=
    sep_mono (P := cell64 (rt + 1552#64) rm.delStack)
      (fun _ => cell64_to_region8) (by fperm hRm)
  have e16 : (rt + 1552#64) + 8#64 = rt + 1560#64 := by rw [BitVec.add_assoc]; rfl
  have e24 : (rt + 1552#64) + 16#64 = rt + 1568#64 := by rw [BitVec.add_assoc]; rfl
  have e32 : (rt + 1552#64) + 24#64 = rt + 1576#64 := by rw [BitVec.add_assoc]; rfl
  have e40 : (rt + 1552#64) + 32#64 = rt + 1584#64 := by rw [BitVec.add_assoc]; rfl
  have e48 : (rt + 1552#64) + 40#64 = rt + 1592#64 := by rw [BitVec.add_assoc]; rfl
  have r16 := reg_step_i (n := 8) (n2 := 8)
    (cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen)) (by decide)
    (fun _ h => by change region ((rt + 1552#64) + 8#64) 8 _; rw [e16]; exact cell64_to_region8 h)
    (by fperm r8)
  have r24 := reg_step_i (n := 16) (n2 := 8)
    (cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap)) (by decide)
    (fun _ h => by change region ((rt + 1552#64) + 16#64) 8 _; rw [e24]; exact cell64_to_region8 h)
    (by fperm r16)
  have r32 := reg_step_i (n := 24) (n2 := 8)
    (cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs)) (by decide)
    (fun _ h => by change region ((rt + 1552#64) + 24#64) 8 _; rw [e32]; exact cell64_to_region8 h)
    (by fperm r24)
  have r40 := reg_step_i (n := 32) (n2 := 8)
    (cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs)) (by decide)
    (fun _ h => by change region ((rt + 1552#64) + 32#64) 8 _; rw [e40]; exact cell64_to_region8 h)
    (by fperm r32)
  exact reg_merge_i (n := 48) rfl (by decide)
    (sep_mono_r (fun _ h => by
      change region ((rt + 1552#64) + 40#64) 8 _; rw [e48]; exact cell64_to_region8 h) r40)

/-- Public export of clean `LkTcState` 216-byte struct -> `region st 216`. -/
theorem lkTcStateClean_region216 {st rt pool env ngP ngI ev : BitVec 64}
    {c0e c0c c0l c1e c1c c1l c2e c2c c2l c3e c3c c3l c4e c4c c4l
     s0e s0c s0l s1e s1c s1l : BitVec 64} {m : Mem 64}
    (h : (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
      sfNameGenMem (st + 24#64) ngP ngI ⋆
      lkExprMapHdrMem (st + 40#64) c0e c0c c0l ⋆ lkExprMapHdrMem (st + 64#64) c1e c1c c1l ⋆
      lkExprMapHdrMem (st + 88#64) c2e c2c c2l ⋆ lkExprMapHdrMem (st + 112#64) c3e c3c c3l ⋆
      lkExprMapHdrMem (st + 136#64) c4e c4c c4l ⋆
      lkExprPsetHdrMem (st + 160#64) s0e s0c s0l ⋆ lkExprPsetHdrMem (st + 184#64) s1e s1c s1l ⋆
      cell64 (st + 208#64) ev) m) : region st 216 m :=
  lkTcStateClean_to_region216 h

/-- Public export of `sfTcStatePrivOwn` stability under disjoint same-domain replacement. -/
theorem sfTcStatePrivOwn_disj_replace {rt : BitVec 64} {H : LkHeapMap}
    {stRaw pool envPtr : BitVec 64} {P A1 B1 A2 : Mem 64 → Prop}
    {dom : BitVec 64 → Prop} {m mw mR : Mem 64}
    (hA1 : ∀ ma, A1 ma → ∀ k, k ∈ ma ↔ dom k)
    (hB1 : ∀ mb, B1 mb → ∀ k, k ∈ mb ↔ dom k)
    (hP : ((LkLiveHeapExtCore rt H ⋆ sfTcStateCleanMem stRaw rt pool envPtr ⋆ P) ⋆ A1) m)
    (hm : (B1 ⋆ Eq mR) m) (hmw : (A2 ⋆ Eq mR) mw)
    (hOwn : sfTcStatePrivOwn rt stRaw m) : sfTcStatePrivOwn rt stRaw mw :=
  sfTcStatePrivOwn_replace_disj hA1 hB1 hP hm hmw hOwn

/-- Public export of `lkExprMapEntriesMem` -> contiguous `region`. -/
theorem lkExprMapEntriesMem_region {es : BitVec 64} {xs : List LkExprMapEntryVal} {m : Mem 64}
    (hfit : xs.length * 24 ≤ 2 ^ 64) (h : lkExprMapEntriesMem es xs m) :
    region es (xs.length * 24) m :=
  lkExprMapEntriesMem_to_region_s hfit h

/-- Public export of `lkExprPsetEntriesMem` -> contiguous `region`. -/
theorem lkExprPsetEntriesMem_region {es : BitVec 64} {xs : List LkExprPairEntryVal} {m : Mem 64}
    (hfit : xs.length * 32 ≤ 2 ^ 64) (h : lkExprPsetEntriesMem es xs m) :
    region es (xs.length * 32) m :=
  lkExprPsetEntriesMem_to_region_s hfit h

/-- Public export of `lkExprMapEntriesMem` determinism. -/
theorem lkExprMapEntriesMem_det {es : BitVec 64} {xs ys : List LkExprMapEntryVal}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64} (hl : xs.length = ys.length)
    (h1 : (lkExprMapEntriesMem es xs ⋆ R1) m) (h2 : (lkExprMapEntriesMem es ys ⋆ R2) m) :
    xs = ys :=
  lkExprMapEntriesMem_det_s hl h1 h2

/-- Public export of `lkExprPsetEntriesMem` determinism. -/
theorem lkExprPsetEntriesMem_det {es : BitVec 64} {xs ys : List LkExprPairEntryVal}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64} (hl : xs.length = ys.length)
    (h1 : (lkExprPsetEntriesMem es xs ⋆ R1) m) (h2 : (lkExprPsetEntriesMem es ys ⋆ R2) m) :
    xs = ys :=
  lkExprPsetEntriesMem_det_s hl h1 h2

/-! ## 3. Live Populated-Cache & Shared-`ngPfx` Footprint (`sfTcStateLiveMemH`) -/

/-- All `(e.key, e.val)` handles that `lk_expr_map_destroy` will `lk_dec` for occupied slots
(`e.state = 1#32`). -/
@[expose] def sfMapSlotHandles : List LkExprMapEntryVal → List (BitVec 64)
  | [] => []
  | e :: rest =>
    if e.state = 1#32 then e.key :: e.val :: sfMapSlotHandles rest
    else sfMapSlotHandles rest

/-- All `(e.a, e.b)` handles that `lk_expr_pset_destroy` will `lk_dec` for occupied slots
(`e.state = 1#64`). -/
@[expose] def sfPsetSlotHandles : List LkExprPairEntryVal → List (BitVec 64)
  | [] => []
  | e :: rest =>
    if e.state = 1#64 then e.a :: e.b :: sfPsetSlotHandles rest
    else sfPsetSlotHandles rest

/-- Populated-or-empty `LkExprMap` footprint at `mp` with handle list `hs` (`hs = []` when
`es = 0#64`, `hs = sfMapSlotHandles slots` when `es ≠ 0#64`), owning the full `allocCap` tail! -/
@[expose] def sfLiveExprMapAt (mp : BitVec 64) (es cap len : BitVec 64)
    (hs : List (BitVec 64)) : Mem 64 → Prop :=
  fun m =>
    if es = 0#64 then hs = [] ∧ lkExprMapHdrMem mp 0#64 cap len m
    else
      ∃ (slots : List LkExprMapEntryVal),
        let cCap := allocCap (slots.length * 24)
        cap.toNat = slots.length ∧ slots.length * 24 ≤ cCap ∧ cCap ≤ 2 ^ 64 ∧ 0 < cCap ∧
        hs = sfMapSlotHandles slots ∧
        (lkExprMapHdrMem mp es cap len ⋆ lkExprMapEntriesMem es slots ⋆
         region (es + BitVec.ofNat 64 (slots.length * 24)) (cCap - slots.length * 24)) m

/-- Populated-or-empty `LkExprPset` footprint at `sp` with handle list `hs` (`hs = []` when
`es = 0#64`, `hs = sfPsetSlotHandles slots` when `es ≠ 0#64`), owning the full `allocCap` tail! -/
@[expose] def sfLiveExprPsetAt (sp : BitVec 64) (es cap len : BitVec 64)
    (hs : List (BitVec 64)) : Mem 64 → Prop :=
  fun m =>
    if es = 0#64 then hs = [] ∧ lkExprPsetHdrMem sp 0#64 cap len m
    else
      ∃ (slots : List LkExprPairEntryVal),
        let cCap := allocCap (slots.length * 32)
        cap.toNat = slots.length ∧ slots.length * 32 ≤ cCap ∧ cCap ≤ 2 ^ 64 ∧ 0 < cCap ∧
        hs = sfPsetSlotHandles slots ∧
        (lkExprPsetHdrMem sp es cap len ⋆ lkExprPsetEntriesMem es slots ⋆
         region (es + BitVec.ofNat 64 (slots.length * 32)) (cCap - slots.length * 32)) m

/-- Total occurrences of `q` as a child of objects in `Hpriv` along `addrs`. -/
@[expose] def sfPrivChildRefs (Hpriv : LkHeapMap) : List (BitVec 64) → BitVec 64 → Nat
  | [], _ => 0
  | a :: as, q =>
    (match Hpriv a with | some o => o.pay.children.count q | none => 0) +
    sfPrivChildRefs Hpriv as q

/-- Total references to `q` across root list `refs` plus all children of `(Hpriv, privAddrs)`. -/
@[expose] def sfLiveTotalRefs (refs : List (BitVec 64)) (Hpriv : LkHeapMap)
    (privAddrs : List (BitVec 64)) (q : BitVec 64) : Nat :=
  refs.count q + sfPrivChildRefs Hpriv privAddrs q

/-- Exact `MultiHeap` capacity matching `o`'s header/string capacity (`lk_alloc_ctor` /
`lk_alloc_string` invariant). -/
@[expose] def LkObjCapExact (o : LkHeapObj) : Prop :=
  match o.pay with
  | .string _ capB _ _ => o.hdr.tag = 249#8 ∧ capB < 2 ^ 64 ∧ o.cap = allocCap (32 + capB)
  | .ctor _ _ => o.hdr.tag.toNat ≤ lkMaxCtorTag ∧ o.cap = allocCap o.hdr.csSz.toNat
  | _ => False

/-- Well-formedness and RC-soundness of `(Hpriv, privAddrs)` + root handle list `refs` against
the surviving caller heap `H`:
- Every `p ∈ Hpriv` is a valid exact-cap non-mpz heap object with `1 ≤ rc < 2^31` and
  `sfLiveTotalRefs refs Hpriv privAddrs p ≤ o.hdr.rc.toNat` (may hit `rc = 0` and be freed!).
- Every non-null, non-scalar external handle `q ∉ Hpriv` with `0 < sfLiveTotalRefs ... q`
  belongs to `H` with `sfLiveTotalRefs ... q < o.hdr.rc.toNat < 2^31` (strictly survives every
  `lk_dec` during `lk_tc_state_destroy`, preserving `H ⊆_heap H'`!). -/
@[expose] def SfLivePrivHeapWf (H Hpriv : LkHeapMap) (privAddrs refs : List (BitVec 64)) : Prop :=
  privAddrs.Nodup ∧
  (∀ p, (∃ o, Hpriv p = some o) ↔ p ∈ privAddrs) ∧
  (∀ p o, Hpriv p = some o →
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
    8 ≤ o.cap ∧ o.cap ≤ 2 ^ 64 ∧
    o.hdr.rc ≠ 0#32 ∧ o.hdr.rc.toNat < 2 ^ 31 ∧
    o.pay.Wf o.hdr o.cap ∧ o.pay.mpzBuf? = none ∧ LkObjCapExact o ∧
    sfLiveTotalRefs refs Hpriv privAddrs p ≤ o.hdr.rc.toNat) ∧
  (∀ q, q ≠ 0#64 → isTaggedScalar q = false → Hpriv q = none →
    0 < sfLiveTotalRefs refs Hpriv privAddrs q →
    ∃ o, H q = some o ∧ sfLiveTotalRefs refs Hpriv privAddrs q < o.hdr.rc.toNat ∧
      o.hdr.rc.toNat < 2 ^ 31)

/-- **Populated-Cache + Shared-`ngPfx` Live `LkTcState` Footprint (`sfTcStateLiveMemH`)**:
supports arbitrary populated `LkExprMap`/`LkExprPset` caches (`e.state = 1#32`/`1#64`), shared
`ngPfx ∈ H` (`rc ≥ 2`), scalar `ngPfx = 1#64`, AND cache-private `rc ≥ 1` objects `Hpriv`
(genuinely freed by `lk_tc_state_destroy`) while keeping cache arrays & `Hpriv` spatially
disjoint from `LkLiveHeapExtCore rt H` and `P`! -/
@[expose] def sfTcStateLiveMemH (H : LkHeapMap) (stRaw rt pool envPtr : BitVec 64) :
    Mem 64 → Prop :=
  fun m =>
    ∃ (ngPfx ngIdx envVer : BitVec 64)
      (e0 c0 l0 e1 c1 l1 e2 c2 l2 e3 c3 l3 e4 c4 l4 p0 pc0 pl0 p1 pc1 pl1 : BitVec 64)
      (hs0 hs1 hs2 hs3 hs4 hp0 hp1 : List (BitVec 64))
      (Hpriv : LkHeapMap) (privAddrs : List (BitVec 64)),
      let refs := ngPfx :: hs0 ++ hs1 ++ hs2 ++ hs3 ++ hs4 ++ hp0 ++ hp1
      SfLivePrivHeapWf H Hpriv privAddrs refs ∧
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
       sfNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆
       sfLiveExprMapAt (stRaw + 40#64) e0 c0 l0 hs0 ⋆
       sfLiveExprMapAt (stRaw + 64#64) e1 c1 l1 hs1 ⋆
       sfLiveExprMapAt (stRaw + 88#64) e2 c2 l2 hs2 ⋆
       sfLiveExprMapAt (stRaw + 112#64) e3 c3 l3 hs3 ⋆
       sfLiveExprMapAt (stRaw + 136#64) e4 c4 l4 hs4 ⋆
       sfLiveExprPsetAt (stRaw + 160#64) p0 pc0 pl0 hp0 ⋆
       sfLiveExprPsetAt (stRaw + 184#64) p1 pc1 pl1 hp1 ⋆
       cell64 (stRaw + 208#64) envVer ⋆
       lkHeapObjsMem Hpriv privAddrs) m

/-- `H`-existential wrapper of `sfTcStateLiveMemH` (for `H`-independent outer frames). -/
@[expose] def sfTcStateLiveMem (stRaw rt pool envPtr : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ H, sfTcStateLiveMemH H stRaw rt pool envPtr m

theorem sfTcStateLiveMemH_header {H : LkHeapMap} {stRaw rt pool envPtr : BitVec 64} {m : Mem 64}
    (h : sfTcStateLiveMemH H stRaw rt pool envPtr m) :
    ∃ R : Mem 64 → Prop,
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hm⟩
  exact ⟨_, by fperm hm⟩

/-- Deterministic readout of a map's occupied slot handles `(e.key, e.val)` from `m`. -/
@[expose] def SfMapHandlesAt (m : Mem 64) (mp : BitVec 64) (hs : List (BitVec 64)) : Prop :=
  ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
    (lkExprMapHdrMem mp es cap len ⋆ R) m ∧
    if es = 0#64 then hs = []
    else ∃ (slots : List LkExprMapEntryVal) (R2 : Mem 64 → Prop),
      cap.toNat = slots.length ∧ (lkExprMapEntriesMem es slots ⋆ R2) m ∧
      hs = sfMapSlotHandles slots

/-- Deterministic readout of a pset's occupied slot handles `(e.a, e.b)` from `m`. -/
@[expose] def SfPsetHandlesAt (m : Mem 64) (sp : BitVec 64) (hs : List (BitVec 64)) : Prop :=
  ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
    (lkExprPsetHdrMem sp es cap len ⋆ R) m ∧
    if es = 0#64 then hs = []
    else ∃ (slots : List LkExprPairEntryVal) (R2 : Mem 64 → Prop),
      cap.toNat = slots.length ∧ (lkExprPsetEntriesMem es slots ⋆ R2) m ∧
      hs = sfPsetSlotHandles slots

/-- Non-null, non-scalar pointers reachable in `m` from `roots` without stepping through `H`:
every private object in `Hpriv` visited by `lk_tc_state_destroy` satisfies this! -/
inductive SfNonHReach (H : LkHeapMap) (m : Mem 64) (roots : List (BitVec 64)) :
    BitVec 64 → Prop
  | root {q} : q ∈ roots → q ≠ 0#64 → isTaggedScalar q = false → SfNonHReach H m roots q
  | child {p c : BitVec 64} {hdr : LeanObjHdr} {i : Nat} {R1 R2 : Mem 64 → Prop} :
      SfNonHReach H m roots p → H p = none →
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R1) m →
      hdr.tag.toNat ≤ lkMaxCtorTag → i < hdr.other.toNat →
      (cell64 (p + 8#64 + BitVec.ofNat 64 (i * 8)) c ⋆ R2) m →
      c ≠ 0#64 → isTaggedScalar c = false →
      SfNonHReach H m roots c

/-- Deterministic expected `MultiHeap` capacity readout at object `p` in `m`. -/
@[expose] def lkObjExpectedCapAt (m : Mem 64) (p : BitVec 64) (cap : Nat) : Prop :=
  ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
    (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m ∧
    if hdr.tag = 249#8 then
      ∃ (capB : BitVec 64) (Rc : Mem 64 → Prop),
        (cell64 (p + 16#64) capB ⋆ Rc) m ∧ cap = allocCap (32 + capB.toNat)
    else
      hdr.tag.toNat ≤ lkMaxCtorTag ∧ cap = allocCap hdr.csSz.toNat

/-- Full-memory `MultiHeapInv` ownership for populated-cache + shared-`ngPfx` `LkTcState` at
`stRaw`: every non-null cache array `es` has `live es = some (allocCap ...)`, AND every non-`H`
private object reachable from `stRaw`'s `ngPfx` + occupied cache slots has `live p = some cap`
matching `lkObjExpectedCapAt m p cap`! -/
@[expose] def sfTcStateLivePrivOwn (rt : BitVec 64) (H : LkHeapMap) (stRaw : BitVec 64)
    (m : Mem 64) : Prop :=
  ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
    (MultiHeapInv rt regs live ⋆ R) m ∧
    (∀ off ∈ ([40#64, 64#64, 88#64, 112#64, 136#64] : List (BitVec 64)),
      ∀ es cap Rm, (cell64 (stRaw + off) es ⋆ cell64 (stRaw + off + 8#64) cap ⋆ Rm) m →
        es ≠ 0#64 → live es = some (allocCap (cap.toNat * 24))) ∧
    (∀ off ∈ ([160#64, 184#64] : List (BitVec 64)),
      ∀ es cap Rs, (cell64 (stRaw + off) es ⋆ cell64 (stRaw + off + 8#64) cap ⋆ Rs) m →
        es ≠ 0#64 → live es = some (allocCap (cap.toNat * 32))) ∧
    (∀ (ngP : BitVec 64) (Rng : Mem 64 → Prop)
       (hs0 hs1 hs2 hs3 hs4 hp0 hp1 : List (BitVec 64)),
      (cell64 (stRaw + 24#64) ngP ⋆ Rng) m →
      SfMapHandlesAt m (stRaw + 40#64) hs0 → SfMapHandlesAt m (stRaw + 64#64) hs1 →
      SfMapHandlesAt m (stRaw + 88#64) hs2 → SfMapHandlesAt m (stRaw + 112#64) hs3 →
      SfMapHandlesAt m (stRaw + 136#64) hs4 →
      SfPsetHandlesAt m (stRaw + 160#64) hp0 → SfPsetHandlesAt m (stRaw + 184#64) hp1 →
      let roots := ngP :: hs0 ++ hs1 ++ hs2 ++ hs3 ++ hs4 ++ hp0 ++ hp1
      ∀ p cap, SfNonHReach H m roots p → H p = none →
        lkObjExpectedCapAt m p cap → live p = some cap)

theorem lkObjCapExact_expected {p : BitVec 64} {o : LkHeapObj} {R : Mem 64 → Prop} {m : Mem 64}
    (hex : LkObjCapExact o) (hm : (o.atPtr p ⋆ R) m) : lkObjExpectedCapAt m p o.cap := by
  unfold LkHeapObj.atPtr at hm
  refine ⟨o.hdr, o.pay.atPtr p o.cap ⋆ R, by fperm hm, ?_⟩
  cases hpay : o.pay with
  | string len capB slen bs =>
    simp only [LkObjCapExact, hpay] at hex
    rw [ite_eq_left hex.1]
    unfold LkObjPayload.atPtr at hm
    simp only [hpay] at hm
    refine ⟨BitVec.ofNat 64 capB, _, by fperm hm, ?_⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hex.2.1]; exact hex.2.2
  | ctor objs sc =>
    simp only [LkObjCapExact, hpay] at hex
    have hne : o.hdr.tag ≠ 249#8 := fun h => by
      have h1 := hex.1; rw [h] at h1; exact absurd h1 (by decide)
    rw [ite_eq_right hne]; exact hex
  | _ => simp [LkObjCapExact, hpay] at hex

theorem sfMapSlotHandles_empty :
    ∀ {slots : List LkExprMapEntryVal}, (∀ e ∈ slots, e.state ≠ 1#32) →
      sfMapSlotHandles slots = []
  | [], _ => rfl
  | e :: rest, h => by
    unfold sfMapSlotHandles
    rw [ite_eq_right (h e List.mem_cons_self)]
    exact sfMapSlotHandles_empty fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem sfPsetSlotHandles_empty :
    ∀ {slots : List LkExprPairEntryVal}, (∀ e ∈ slots, e.state ≠ 1#64) →
      sfPsetSlotHandles slots = []
  | [], _ => rfl
  | e :: rest, h => by
    unfold sfPsetSlotHandles
    rw [ite_eq_right (h e List.mem_cons_self)]
    exact sfPsetSlotHandles_empty fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem sfCleanExprMapMem_to_live {mp : BitVec 64} {m : Mem 64} (h : sfCleanExprMapMem mp m) :
    ∃ es cap len, sfLiveExprMapAt mp es cap len [] m := by
  rcases h with ⟨es, cap, len, hbr⟩
  refine ⟨es, cap, len, ?_⟩; unfold sfLiveExprMapAt
  by_cases hz : es = 0#64
  · rw [ite_eq_left hz] at hbr ⊢; exact ⟨rfl, hbr⟩
  · rw [ite_eq_right hz] at hbr ⊢
    rcases hbr with ⟨slots, hcap, hle, hfit, hpos, hem, hm⟩
    exact ⟨slots, hcap, hle, hfit, hpos, (sfMapSlotHandles_empty hem).symm, hm⟩

theorem sfCleanExprPsetMem_to_live {sp : BitVec 64} {m : Mem 64} (h : sfCleanExprPsetMem sp m) :
    ∃ es cap len, sfLiveExprPsetAt sp es cap len [] m := by
  rcases h with ⟨es, cap, len, hbr⟩
  refine ⟨es, cap, len, ?_⟩; unfold sfLiveExprPsetAt
  by_cases hz : es = 0#64
  · rw [ite_eq_left hz] at hbr ⊢; exact ⟨rfl, hbr⟩
  · rw [ite_eq_right hz] at hbr ⊢
    rcases hbr with ⟨slots, hcap, hle, hfit, hpos, hem, hm⟩
    exact ⟨slots, hcap, hle, hfit, hpos, (sfPsetSlotHandles_empty hem).symm, hm⟩

/-- Clean initialized `sfTcStateCleanMem` embeds directly into populated-cache-capable
`sfTcStateLiveMemH H` (for any surviving heap `H`)! -/
theorem sfTcStateCleanMem_to_liveMemH {H : LkHeapMap} {stRaw rt pool envPtr : BitVec 64}
    {m : Mem 64} (h : sfTcStateCleanMem stRaw rt pool envPtr m) :
    sfTcStateLiveMemH H stRaw rt pool envPtr m := by
  rcases h with ⟨ngPfx, ngIdx, envVer, hm⟩
  have unpackM : ∀ {mp : BitVec 64} {R : Mem 64 → Prop} {mx : Mem 64},
      (sfCleanExprMapMem mp ⋆ R) mx → ∃ es cap len, (sfLiveExprMapAt mp es cap len [] ⋆ R) mx := by
    intro mp R mx hmx
    rcases sep_iff.mp hmx with ⟨m1, m2, hu, hd, h1, h2⟩
    obtain ⟨es, cap, len, hl⟩ := sfCleanExprMapMem_to_live h1
    exact ⟨es, cap, len, sep_iff.mpr ⟨m1, m2, hu, hd, hl, h2⟩⟩
  have unpackS : ∀ {sp : BitVec 64} {R : Mem 64 → Prop} {mx : Mem 64},
      (sfCleanExprPsetMem sp ⋆ R) mx →
      ∃ es cap len, (sfLiveExprPsetAt sp es cap len [] ⋆ R) mx := by
    intro sp R mx hmx
    rcases sep_iff.mp hmx with ⟨m1, m2, hu, hd, h1, h2⟩
    obtain ⟨es, cap, len, hl⟩ := sfCleanExprPsetMem_to_live h1
    exact ⟨es, cap, len, sep_iff.mpr ⟨m1, m2, hu, hd, hl, h2⟩⟩
  obtain ⟨e0, c0, l0, hm⟩ := unpackM (by fperm hm : (sfCleanExprMapMem (stRaw + 40#64) ⋆ _) m)
  obtain ⟨e1, c1, l1, hm⟩ := unpackM (by fperm hm : (sfCleanExprMapMem (stRaw + 64#64) ⋆ _) m)
  obtain ⟨e2, c2, l2, hm⟩ := unpackM (by fperm hm : (sfCleanExprMapMem (stRaw + 88#64) ⋆ _) m)
  obtain ⟨e3, c3, l3, hm⟩ := unpackM (by fperm hm : (sfCleanExprMapMem (stRaw + 112#64) ⋆ _) m)
  obtain ⟨e4, c4, l4, hm⟩ := unpackM (by fperm hm : (sfCleanExprMapMem (stRaw + 136#64) ⋆ _) m)
  obtain ⟨p0, pc0, pl0, hm⟩ := unpackS (by fperm hm : (sfCleanExprPsetMem (stRaw + 160#64) ⋆ _) m)
  obtain ⟨p1, pc1, pl1, hm⟩ := unpackS (by fperm hm : (sfCleanExprPsetMem (stRaw + 184#64) ⋆ _) m)
  rcases sep_iff.mp (by fperm hm : (sfCleanNgenPrivMem ngPfx ⋆ _) m) with
    ⟨mNg, mRest, huN, hdN, hNg, hRest⟩
  rcases hNg with ⟨rfl, hemp⟩ | ⟨s, hashV, hng0, hngNs, hngAl, hs0, hsNs, hsAl, hne, hNmS⟩
  · refine ⟨1#64, ngIdx, envVer, e0, c0, l0, e1, c1, l1, e2, c2, l2, e3, c3, l3, e4, c4, l4,
      p0, pc0, pl0, p1, pc1, pl1, [], [], [], [], [], [], [], LkHeapMap.empty, [], ?_, ?_⟩
    · refine ⟨List.nodup_nil,
        fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩,
        (fun _ _ h => by cases h), fun q _ hns _ hpos => ?_⟩
      simp only [sfLiveTotalRefs, sfPrivChildRefs, List.append_nil, Nat.add_zero] at hpos
      by_cases hq1 : q = 1#64
      · subst hq1; exact absurd hns (by decide)
      · exfalso; simp [Ne.symm hq1] at hpos
    · have t : (lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mRest) m :=
        sep_iff.mpr ⟨mNg, mRest, huN, hdN, hemp, rfl⟩
      have t2 := sep_mono_r (fun _ hx => hx ▸ hRest) t
      fperm t2
  · let sObj : LkHeapObj :=
      { hdr := lkStrHdr, cap := allocCap 46, pay := .string 14 14 13 lkKernelFreshBytes }
    let nmObj : LkHeapObj :=
      { hdr := lkMkCtorHdr 1 2 8, cap := allocCap 32
      , pay := .ctor [1#64, s] (scalarToBytes i64 hashV) }
    let Hpriv : LkHeapMap := (LkHeapMap.empty.insert s sObj).insert ngPfx nmObj
    obtain ⟨hSWf, _, _⟩ := sfKernelFresh_strObj_atPtr (s := s) (cap1 := allocCap 46)
      (by decide) (by decide)
    obtain ⟨hNWf, _, _⟩ := sfNameMkStr_ctorObj_atPtr (p := ngPfx) (pre := 1#64) (s := s)
      (hash := hashV) (cap2 := allocCap 32) (by decide) (by decide)
    have hObjs : lkHeapObjsMem Hpriv [ngPfx, s] = (nmObj.atPtr ngPfx ⋆ sObj.atPtr s) := by
      change (match Hpriv ngPfx with | some o => o.atPtr ngPfx | none => fun _ => False) ⋆
        ((match Hpriv s with | some o => o.atPtr s | none => fun _ => False) ⋆ emp) = _
      rw [show Hpriv ngPfx = some nmObj by simp [Hpriv, LkHeapMap.insert],
        show Hpriv s = some sObj by simp [Hpriv, LkHeapMap.insert, Ne.symm hne], sep_emp]
    have hTot : ∀ q, sfLiveTotalRefs [ngPfx] Hpriv [ngPfx, s] q =
        (if ngPfx = q then 1 else 0) + (if 1#64 = q then 1 else 0) + (if s = q then 1 else 0) := by
      intro q
      simp only [sfLiveTotalRefs, sfPrivChildRefs,
        show Hpriv ngPfx = some nmObj by simp [Hpriv, LkHeapMap.insert],
        show Hpriv s = some sObj by simp [Hpriv, LkHeapMap.insert, Ne.symm hne],
        nmObj, sObj, LkObjPayload.children, List.count_cons, List.count_nil, beq_iff_eq]
      by_cases h1 : ngPfx = q <;> by_cases h2 : 1#64 = q <;> by_cases h3 : s = q <;>
        simp [h1, h2, h3]
    refine ⟨ngPfx, ngIdx, envVer, e0, c0, l0, e1, c1, l1, e2, c2, l2, e3, c3, l3, e4, c4, l4,
      p0, pc0, pl0, p1, pc1, pl1, [], [], [], [], [], [], [], Hpriv, [ngPfx, s], ?_, ?_⟩
    · refine ⟨List.nodup_cons.mpr ⟨by simp [hne], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩,
        fun q => by
          by_cases h1 : q = ngPfx
          · subst q; simp [Hpriv, LkHeapMap.insert]
          · by_cases h2 : q = s
            · subst q; simp [Hpriv, LkHeapMap.insert, h1]
            · simp [Hpriv, LkHeapMap.insert, LkHeapMap.empty, h1, h2],
        fun p o hp => ?_, fun q _ hns hNone hpos => ?_⟩
      · by_cases h1 : p = ngPfx
        · subst p; simp only [Hpriv, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
          subst hp
          have hne1 : (1#64 : BitVec 64) ≠ ngPfx := fun h => by rw [← h] at hngNs; cases hngNs
          refine ⟨hng0, hngNs, hngAl, by change 8 ≤ allocCap 32; decide,
            by change allocCap 32 ≤ 2 ^ 64; decide,
            show (lkMkCtorHdr 1 2 8).rc ≠ 0#32 by decide,
            show (lkMkCtorHdr 1 2 8).rc.toNat < 2 ^ 31 by decide, hNWf, rfl,
            ⟨show (lkMkCtorHdr 1 2 8).tag.toNat ≤ lkMaxCtorTag by decide,
             by change allocCap 32 = allocCap (lkMkCtorHdr 1 2 8).csSz.toNat; decide⟩,
            ?_⟩
          simp only [List.append_nil]; rw [hTot ngPfx]
          simp only [hne1, Ne.symm hne, ↓reduceIte, Nat.add_zero]
          exact show 1 ≤ (lkMkCtorHdr 1 2 8).rc.toNat by decide
        · by_cases h2 : p = s
          · subst p; simp only [Hpriv, LkHeapMap.insert, h1, ↓reduceIte, Option.some.injEq] at hp
            subst hp
            have hne1 : (1#64 : BitVec 64) ≠ s := fun h => by rw [← h] at hsNs; cases hsNs
            refine ⟨hs0, hsNs, hsAl, by change 8 ≤ allocCap 46; decide,
              by change allocCap 46 ≤ 2 ^ 64; decide,
              show lkStrHdr.rc ≠ 0#32 by decide, show lkStrHdr.rc.toNat < 2 ^ 31 by decide,
              hSWf, rfl, ⟨rfl, by decide, rfl⟩, ?_⟩
            simp only [List.append_nil]; rw [hTot s]
            simp only [hne, hne1, ↓reduceIte, Nat.zero_add]; decide
          · simp [Hpriv, LkHeapMap.insert, LkHeapMap.empty, h1, h2] at hp
      · exfalso
        have hqNg : ngPfx ≠ q := fun h => by subst h; simp [Hpriv, LkHeapMap.insert] at hNone
        have hqS : s ≠ q := fun h => by
          subst h; simp [Hpriv, LkHeapMap.insert, Ne.symm hne] at hNone
        have hq1 : (1#64 : BitVec 64) ≠ q := fun h => by rw [← h] at hns; cases hns
        simp only [List.append_nil] at hpos; rw [hTot q] at hpos
        simp [hqNg, hqS, hq1] at hpos
    · have t : (lkHeapObjsMem Hpriv [ngPfx, s] ⋆ Eq mRest) m :=
        sep_iff.mpr ⟨mNg, mRest, huN, hdN, hObjs.symm ▸ hNmS, rfl⟩
      have t2 := sep_mono_r (fun _ hx => hx ▸ hRest) t
      fperm t2

end

private theorem sfMapHandlesAt_det_i {m : Mem 64} {mp : BitVec 64} {hs1 hs2 : List (BitVec 64)}
    (h1 : SfMapHandlesAt m mp hs1) (h2 : SfMapHandlesAt m mp hs2) : hs1 = hs2 := by
  rcases h1 with ⟨es1, cap1, len1, R1, hm1, hb1⟩
  rcases h2 with ⟨es2, cap2, len2, R2, hm2, hb2⟩
  have hes : es1 = es2 := sfCell64_agree (by unfold lkExprMapHdrMem at hm1; fperm hm1)
    (by unfold lkExprMapHdrMem at hm2; fperm hm2)
  have hcap : cap1 = cap2 := sfCell64_agree (by unfold lkExprMapHdrMem at hm1; fperm hm1)
    (by unfold lkExprMapHdrMem at hm2; fperm hm2)
  subst hes; subst hcap
  by_cases hz : es1 = 0#64
  · rw [ite_eq_left hz] at hb1 hb2; exact hb1.trans hb2.symm
  · rw [ite_eq_right hz] at hb1 hb2
    rcases hb1 with ⟨sl1, R1a, hc1, hm1a, hhs1⟩
    rcases hb2 with ⟨sl2, R2a, hc2, hm2a, hhs2⟩
    have hsl := lkExprMapEntriesMem_det (hc1.symm.trans hc2) hm1a hm2a
    rw [hhs1, hhs2, hsl]

private theorem sfPsetHandlesAt_det_i {m : Mem 64} {sp : BitVec 64} {hs1 hs2 : List (BitVec 64)}
    (h1 : SfPsetHandlesAt m sp hs1) (h2 : SfPsetHandlesAt m sp hs2) : hs1 = hs2 := by
  rcases h1 with ⟨es1, cap1, len1, R1, hm1, hb1⟩
  rcases h2 with ⟨es2, cap2, len2, R2, hm2, hb2⟩
  have hes : es1 = es2 := sfCell64_agree (by unfold lkExprPsetHdrMem at hm1; fperm hm1)
    (by unfold lkExprPsetHdrMem at hm2; fperm hm2)
  have hcap : cap1 = cap2 := sfCell64_agree (by unfold lkExprPsetHdrMem at hm1; fperm hm1)
    (by unfold lkExprPsetHdrMem at hm2; fperm hm2)
  subst hes; subst hcap
  by_cases hz : es1 = 0#64
  · rw [ite_eq_left hz] at hb1 hb2; exact hb1.trans hb2.symm
  · rw [ite_eq_right hz] at hb1 hb2
    rcases hb1 with ⟨sl1, R1a, hc1, hm1a, hhs1⟩
    rcases hb2 with ⟨sl2, R2a, hc2, hm2a, hhs2⟩
    have hsl := lkExprPsetEntriesMem_det (hc1.symm.trans hc2) hm1a hm2a
    rw [hhs1, hhs2, hsl]

private theorem sfLiveExprMapAt_handles {mp es cap len : BitVec 64} {hs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (sfLiveExprMapAt mp es cap len hs ⋆ R) m) :
    SfMapHandlesAt m mp hs := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  unfold sfLiveExprMapAt at h1
  by_cases hz : es = 0#64
  · rw [ite_eq_left hz] at h1; subst hz
    refine ⟨0#64, cap, len, R, sep_iff.mpr ⟨m1, m2, hu, hd, h1.2, h2⟩, by simp [h1.1]⟩
  · rw [ite_eq_right hz] at h1
    rcases h1 with ⟨slots, hcap, _, _, _, hhs, hm1⟩
    have t := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, h2⟩
    refine ⟨es, cap, len, _, by fperm t, ?_⟩
    rw [ite_eq_right hz]; exact ⟨slots, _, hcap, by fperm t, hhs⟩

private theorem sfLiveExprPsetAt_handles {sp es cap len : BitVec 64} {hs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (sfLiveExprPsetAt sp es cap len hs ⋆ R) m) :
    SfPsetHandlesAt m sp hs := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  unfold sfLiveExprPsetAt at h1
  by_cases hz : es = 0#64
  · rw [ite_eq_left hz] at h1; subst hz
    refine ⟨0#64, cap, len, R, sep_iff.mpr ⟨m1, m2, hu, hd, h1.2, h2⟩, by simp [h1.1]⟩
  · rw [ite_eq_right hz] at h1
    rcases h1 with ⟨slots, hcap, _, _, _, hhs, hm1⟩
    have t := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, h2⟩
    refine ⟨es, cap, len, _, by fperm t, ?_⟩
    rw [ite_eq_right hz]; exact ⟨slots, _, hcap, by fperm t, hhs⟩

private theorem sfHdr_agree_i {p : BitVec 64} {h1 h2 : LeanObjHdr} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ R2) m) : h1 = h2 := by
  change (cell64 p h1.toWord ⋆ R1) m at hm1
  change (cell64 p h2.toWord ⋆ R2) m at hm2
  have hw := sfCell64_agree hm1 hm2
  rw [← LeanObjHdr.fromWord_toWord h1, ← LeanObjHdr.fromWord_toWord h2, hw]

private theorem lkObjExpectedCapAt_det_i {m : Mem 64} {p : BitVec 64} {c1 c2 : Nat}
    (h1 : lkObjExpectedCapAt m p c1) (h2 : lkObjExpectedCapAt m p c2) : c1 = c2 := by
  rcases h1 with ⟨hd1, R1, hm1, hb1⟩
  rcases h2 with ⟨hd2, R2, hm2, hb2⟩
  have hhd := sfHdr_agree_i hm1 hm2; subst hhd
  by_cases hstr : hd1.tag = 249#8
  · rw [ite_eq_left hstr] at hb1 hb2
    rcases hb1 with ⟨cb1, Rc1, hmc1, rfl⟩
    rcases hb2 with ⟨cb2, Rc2, hmc2, rfl⟩
    rw [sfCell64_agree hmc1 hmc2]
  · rw [ite_eq_right hstr] at hb1 hb2; exact hb1.2.trans hb2.2.symm

private theorem lkHeapObjsMem_extract_i {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj} {m : Mem 64},
      p ∈ addrs → H p = some o → lkHeapObjsMem H addrs m → ∃ R, (o.atPtr p ⋆ R) m
  | [], _, _, _, hm, _, _ => by cases hm
  | a :: tl, p, o, m, hm, hp, hobj => by
    unfold lkHeapObjsMem at hobj
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [hp] at hobj; exact ⟨lkHeapObjsMem H tl, hobj⟩
    · rcases sep_iff.mp hobj with ⟨m1, m2, hu, hd, h1, h2⟩
      obtain ⟨R, hR⟩ := lkHeapObjsMem_extract_i htl hp h2
      have t : (Eq m1 ⋆ (o.atPtr p ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩
      exact ⟨R ⋆ Eq m1, by fperm t⟩

private theorem sfPrivChildRefs_mem_pos {Hpriv : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p c : BitVec 64} {o : LkHeapObj},
      p ∈ addrs → Hpriv p = some o → c ∈ o.pay.children → 0 < sfPrivChildRefs Hpriv addrs c
  | [], _, _, _, hm, _, _ => by cases hm
  | a :: tl, p, c, o, hm, hp, hc => by
    unfold sfPrivChildRefs
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [hp]; dsimp only; have : 0 < o.pay.children.count c := List.count_pos_iff.mpr hc; omega
    · have ih := sfPrivChildRefs_mem_pos htl hp hc; omega

private theorem sfArray64_extract_idx_i :
    ∀ {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat} {R : Mem 64 → Prop} {m : Mem 64},
      (hi : i < xs.length) → (array64 a xs ⋆ R) m →
      ∃ R', (cell64 (a + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆ R') m
  | _, [], _, _, _, hi, _ => by cases hi
  | a, x :: tl, 0, R, m, _, hm => by
    rw [array64_cons] at hm
    rw [show a + BitVec.ofNat 64 (0 * 8) = a by simp]
    exact ⟨_, by fperm hm⟩
  | a, x :: tl, k + 1, R, m, hi, hm => by
    rw [array64_cons] at hm
    obtain ⟨R', hR'⟩ := sfArray64_extract_idx_i (a := a + 8#64) (xs := tl) (i := k)
      (Nat.lt_of_succ_lt_succ hi)
      (by fperm hm : (array64 (a + 8#64) tl ⋆ (cell64 a x ⋆ R)) m)
    have hadd : a + 8#64 + BitVec.ofNat 64 (k * 8) = a + BitVec.ofNat 64 ((k + 1) * 8) := by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add]; congr 1; congr 1; omega
    rw [hadd] at hR'; exact ⟨R', hR'⟩

private theorem sfNonHReach_in_Hpriv {H Hpriv : LkHeapMap} {privAddrs roots : List (BitVec 64)}
    {m mP : Mem 64} {Rst : Mem 64 → Prop}
    (hwf : SfLivePrivHeapWf H Hpriv privAddrs roots)
    (hmp : (lkHeapObjsMem Hpriv privAddrs ⋆ Rst) mP)
    (hSub : ∃ mX, (Eq mP ⋆ Eq mX) m) :
    ∀ {q}, SfNonHReach H m roots q → H q = none →
      (∃ o, Hpriv q = some o) ∧ SfNonHReach H mP roots q := by
  intro q hr
  induction hr with
  | @root q hmem hq0 hqNs =>
    intro hHqN
    have hpos : 0 < sfLiveTotalRefs roots Hpriv privAddrs q := by
      have : 0 < roots.count q := List.count_pos_iff.mpr hmem
      dsimp only [sfLiveTotalRefs]; omega
    cases hp : Hpriv q with
    | some o => exact ⟨⟨o, rfl⟩, .root hmem hq0 hqNs⟩
    | none =>
      obtain ⟨o, hHo, _⟩ := hwf.2.2.2 q hq0 hqNs hp hpos
      rw [hHqN] at hHo; cases hHo
  | @child p c hdr i R1 R2 hrP hHpN hmHdr htag hi hmC hc0 hcNs ih =>
    intro hHcN
    obtain ⟨⟨oP, hPo⟩, hrPmP⟩ := ih hHpN
    obtain ⟨m1, m2, hu1, hd1, hObj1, hRst1⟩ := sep_iff.mp hmp
    obtain ⟨Robj, hObjP⟩ := lkHeapObjsMem_extract_i ((hwf.2.1 p).mp ⟨oP, hPo⟩) hPo hObj1
    obtain ⟨mX, hmx⟩ := hSub
    have hObjInM : (oP.atPtr p ⋆ (Robj ⋆ Eq m2 ⋆ Eq mX)) m := by
      obtain ⟨_, _, hu, hd, rfl, rfl⟩ := sep_iff.mp hmx
      have t1 : (oP.atPtr p ⋆ (Robj ⋆ Eq m2)) mP := by
        have t0 := sep_iff.mpr ⟨m1, m2, hu1, hd1, hObjP, rfl⟩; fperm t0
      have t2 := sep_iff.mpr ⟨mP, mX, hu, hd, t1, rfl⟩; fperm t2
    have hHdrEq : hdr = oP.hdr :=
      sfHdr_agree_i hmHdr (by unfold LkHeapObj.atPtr at hObjInM; fperm hObjInM)
    subst hHdrEq
    have hoWf := (hwf.2.2.1 p oP hPo).2.2.2.2.2.2.2.1
    cases hpay : oP.pay with
    | ctor objs sc =>
      simp only [LkObjPayload.Wf, hpay] at hoWf
      have hiLen : i < objs.length := by omega
      obtain ⟨Rarr, hArrP⟩ : ∃ R, (array64 (p + 8#64) objs ⋆ R) mP := by
        have t0 := sep_iff.mpr ⟨m1, m2, hu1, hd1, hObjP, rfl⟩
        unfold LkHeapObj.atPtr LkObjPayload.atPtr at t0; rw [hpay] at t0; exact ⟨_, by fperm t0⟩
      obtain ⟨RcP, hCellP⟩ := sfArray64_extract_idx_i hiLen hArrP
      obtain ⟨RcM, hCellM⟩ :
          ∃ R, (cell64 (p + 8#64 + BitVec.ofNat 64 (i * 8)) (objs[i]'hiLen) ⋆ R) m := by
        obtain ⟨_, _, hu, hd, rfl, rfl⟩ := sep_iff.mp hmx
        have t := sep_iff.mpr ⟨mP, mX, hu, hd, hCellP, rfl⟩; exact ⟨_, by fperm t⟩
      have hcEq : c = objs[i]'hiLen := sfCell64_agree hmC hCellM
      subst hcEq
      have hcMem : objs[i]'hiLen ∈ oP.pay.children := by
        rw [hpay]; exact List.getElem_mem hiLen
      have hpos : 0 < sfLiveTotalRefs roots Hpriv privAddrs (objs[i]'hiLen) := by
        have hch := sfPrivChildRefs_mem_pos ((hwf.2.1 p).mp ⟨oP, hPo⟩) hPo hcMem
        dsimp only [sfLiveTotalRefs]; omega
      obtain ⟨RhP, hHdrP⟩ : ∃ R, (LeanObjHdr.bytesRep.atPtr p oP.hdr ⋆ R) mP := by
        have t0 := sep_iff.mpr ⟨m1, m2, hu1, hd1, hObjP, rfl⟩
        unfold LkHeapObj.atPtr at t0; exact ⟨_, by fperm t0⟩
      have hrCmP : SfNonHReach H mP roots (objs[i]'hiLen) :=
        .child hrPmP hHpN hHdrP htag hi hCellP hc0 hcNs
      cases hcPriv : Hpriv (objs[i]'hiLen) with
      | some oC => exact ⟨⟨oC, rfl⟩, hrCmP⟩
      | none =>
        obtain ⟨oH, hHo, _⟩ := hwf.2.2.2 (objs[i]'hiLen) hc0 hcNs hcPriv hpos
        rw [hHcN] at hHo; cases hHo
    | string _ _ _ _ =>
      simp only [LkObjPayload.Wf, hpay] at hoWf
      rw [hoWf.1] at htag; exact absurd htag (by decide)
    | _ =>
      have hex := (hwf.2.2.1 p oP hPo).2.2.2.2.2.2.2.2.2.1
      simp [LkObjCapExact, hpay] at hex

private theorem sfNonHReach_mono_mem {H : LkHeapMap} {mP m : Mem 64} {roots : List (BitVec 64)}
    (hSub : ∃ mX, (Eq mP ⋆ Eq mX) m) :
    ∀ {q}, SfNonHReach H mP roots q → SfNonHReach H m roots q := by
  obtain ⟨mX, hmx⟩ := hSub
  obtain ⟨_, _, hu, hd, rfl, rfl⟩ := sep_iff.mp hmx
  intro q hr
  induction hr with
  | root hm h0 hns => exact .root hm h0 hns
  | child _ hHpN hmHdr htag hi hmC hc0 hcNs ih =>
    exact .child ih hHpN
      (by have t := sep_iff.mpr ⟨mP, mX, hu, hd, hmHdr, rfl⟩; fperm t)
      htag hi
      (by have t := sep_iff.mpr ⟨mP, mX, hu, hd, hmC, rfl⟩; fperm t)
      hc0 hcNs

public section

/-- Clean `sfTcStatePrivOwn` upgrades directly to populated-cache-capable `sfTcStateLivePrivOwn`
when `sfTcStateCleanMem` holds! -/
theorem sfTcStatePrivOwn_to_livePrivOwn {rt : BitVec 64} {H : LkHeapMap}
    {stRaw pool envPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hClean : (sfTcStateCleanMem stRaw rt pool envPtr ⋆ F) m)
    (hOwn : sfTcStatePrivOwn rt stRaw m) :
    sfTcStateLivePrivOwn rt H stRaw m := by
  rcases hOwn with ⟨regs, live, Rmh, hmMh, hNgO, hMpO, hPsO⟩
  refine ⟨regs, live, Rmh, hmMh, hMpO, hPsO, ?_⟩
  intro ngP Rng hs0 hs1 hs2 hs3 hs4 hp0 hp1 hNgC h0 h1 h2 h3 h4 h5 h6
  dsimp only; intro p cap hr hHpN hCap
  have hLiveM : (sfTcStateLiveMemH H stRaw rt pool envPtr ⋆ F) m :=
    sep_mono (fun _ hx => sfTcStateCleanMem_to_liveMemH hx) hClean
  obtain ⟨mSt, mF, huF, hdF, ⟨ngP0, ngI0, ev0, e0, c0, l0, e1, c1, l1, e2, c2, l2, e3, c3, l3,
    e4, c4, l4, p0, pc0, pl0, p1, pc1, pl1, hs0', hs1', hs2', hs3', hs4', hp0', hp1',
    Hpriv, privAddrs, hwf, hSt⟩, _⟩ := sep_iff.mp hLiveM
  have hmAll := sep_iff.mpr ⟨mSt, mF, huF, hdF, hSt, rfl⟩
  have hNgEq : ngP = ngP0 := sfCell64_agree hNgC (by unfold sfNameGenMem at hmAll; fperm hmAll)
  have h0Eq : hs0 = hs0' := sfMapHandlesAt_det_i h0 (sfLiveExprMapAt_handles (by fperm hmAll))
  have h1Eq : hs1 = hs1' := sfMapHandlesAt_det_i h1 (sfLiveExprMapAt_handles (by fperm hmAll))
  have h2Eq : hs2 = hs2' := sfMapHandlesAt_det_i h2 (sfLiveExprMapAt_handles (by fperm hmAll))
  have h3Eq : hs3 = hs3' := sfMapHandlesAt_det_i h3 (sfLiveExprMapAt_handles (by fperm hmAll))
  have h4Eq : hs4 = hs4' := sfMapHandlesAt_det_i h4 (sfLiveExprMapAt_handles (by fperm hmAll))
  have h5Eq : hp0 = hp0' := sfPsetHandlesAt_det_i h5 (sfLiveExprPsetAt_handles (by fperm hmAll))
  have h6Eq : hp1 = hp1' := sfPsetHandlesAt_det_i h6 (sfLiveExprPsetAt_handles (by fperm hmAll))
  subst hNgEq; subst h0Eq; subst h1Eq; subst h2Eq; subst h3Eq; subst h4Eq; subst h5Eq; subst h6Eq
  -- From `hClean`: all `hs0..hp1` are empty, so `roots = [ngP]` and `p` is either `ngP` or `s`!
  obtain ⟨mStC, mFC, huFC, hdFC, ⟨ngPC, _, _, hStC⟩, _⟩ := sep_iff.mp hClean
  have hmAllC := sep_iff.mpr ⟨mStC, mFC, huFC, hdFC, hStC, rfl⟩
  have hNgCEq : ngP = ngPC := sfCell64_agree hNgC (by unfold sfNameGenMem at hmAllC; fperm hmAllC)
  subst hNgCEq
  have hCleanEmptyM : ∀ {mp hs} {Rc : Mem 64 → Prop},
      (sfCleanExprMapMem mp ⋆ Rc) m → SfMapHandlesAt m mp hs → hs = [] := by
    intro mp hs Rc hcm hhs
    rcases sep_iff.mp hcm with ⟨ma, mb, hua, hda, hc1, hmb⟩
    obtain ⟨es, cap, len, hl⟩ := sfCleanExprMapMem_to_live hc1
    exact sfMapHandlesAt_det_i hhs
      (sfLiveExprMapAt_handles (sep_iff.mpr ⟨ma, mb, hua, hda, hl, hmb⟩))
  have hCleanEmptyS : ∀ {sp hs} {Rc : Mem 64 → Prop},
      (sfCleanExprPsetMem sp ⋆ Rc) m → SfPsetHandlesAt m sp hs → hs = [] := by
    intro sp hs Rc hcs hhs
    rcases sep_iff.mp hcs with ⟨ma, mb, hua, hda, hc1, hmb⟩
    obtain ⟨es, cap, len, hl⟩ := sfCleanExprPsetMem_to_live hc1
    exact sfPsetHandlesAt_det_i hhs
      (sfLiveExprPsetAt_handles (sep_iff.mpr ⟨ma, mb, hua, hda, hl, hmb⟩))
  have h0e := hCleanEmptyM (by fperm hmAllC) h0
  have h1e := hCleanEmptyM (by fperm hmAllC) h1
  have h2e := hCleanEmptyM (by fperm hmAllC) h2
  have h3e := hCleanEmptyM (by fperm hmAllC) h3
  have h4e := hCleanEmptyM (by fperm hmAllC) h4
  have h5e := hCleanEmptyS (by fperm hmAllC) h5
  have h6e := hCleanEmptyS (by fperm hmAllC) h6
  subst h0e; subst h1e; subst h2e; subst h3e; subst h4e; subst h5e; subst h6e
  change SfNonHReach H m [ngP] p at hr
  rcases sep_iff.mp (by fperm hmAllC : (sfCleanNgenPrivMem ngP ⋆ _) m) with
    ⟨mPr, mPrR, huPr, hdPr, hPr, _⟩
  rcases hPr with ⟨rfl, _⟩ | ⟨s, hashV, hng0, hngNs, _, hs0, hsNs, _, _, hNmS⟩
  · -- `ngP = 1#64`: `SfNonHReach H m [1#64] p` is impossible!
    exfalso
    have hImp : ∀ {q}, SfNonHReach H m [1#64] q → False := by
      intro q hr0; induction hr0 with
      | root hmem _ hns =>
        simp only [List.mem_singleton] at hmem; subst hmem; exact absurd hns (by decide)
      | child _ _ _ _ _ _ _ _ ih => exact ih
    exact hImp hr
  · obtain ⟨_, _, hNAt⟩ := sfNameMkStr_ctorObj_atPtr (p := ngP) (pre := 1#64) (s := s)
      (hash := hashV) (cap2 := allocCap 32) (by decide) (by decide)
    obtain ⟨_, _, hSAt⟩ := sfKernelFresh_strObj_atPtr (s := s) (cap1 := allocCap 46)
      (by decide) (by decide)
    let nmObj : LkHeapObj :=
      { hdr := lkMkCtorHdr 1 2 8, cap := allocCap 32
      , pay := .ctor [1#64, s] (scalarToBytes i64 hashV) }
    let sObj : LkHeapObj :=
      { hdr := lkStrHdr, cap := allocCap 46, pay := .string 14 14 13 lkKernelFreshBytes }
    have hNmSM : (nmObj.atPtr ngP ⋆ sObj.atPtr s ⋆ Eq mPrR) m := by
      have t := sep_iff.mpr ⟨mPr, mPrR, huPr, hdPr, hNmS, rfl⟩; fperm t
    have hCases : ∀ {q}, SfNonHReach H m [ngP] q → q = ngP ∨ q = s := by
      intro q hr0; induction hr0 with
      | root hmem _ _ => simp only [List.mem_singleton] at hmem; exact Or.inl hmem
      | @child p0 c0 hdr i R1 R2 _ _ hmHdr htag hi hmC hc0 hcNs ih =>
        rcases ih with rfl | rfl
        · obtain ⟨_, hHdN⟩ : ∃ R, (LeanObjHdr.bytesRep.atPtr p0 (lkMkCtorHdr 1 2 8) ⋆ R) m := by
            dsimp only [nmObj] at hNmSM; rw [hNAt] at hNmSM; framecalc using hNmSM
          have hhd := sfHdr_agree_i hmHdr hHdN
          subst hhd
          have hi2 : i < 2 := by simpa [lkMkCtorHdr] using hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · exfalso
            obtain ⟨_, hC0⟩ : ∃ R, (cell64 (p0 + 8#64) 1#64 ⋆ R) m := by
              dsimp only [nmObj] at hNmSM; rw [hNAt] at hNmSM; framecalc using hNmSM
            rw [show p0 + 8#64 + BitVec.ofNat 64 (0 * 8) = p0 + 8#64 by simp] at hmC
            have hc1 : c0 = 1#64 := sfCell64_agree hmC hC0
            subst hc1; exact absurd hcNs (by decide)
          · right
            have ha16 : p0 + 8#64 + BitVec.ofNat 64 (1 * 8) = p0 + 16#64 := by
              rw [BitVec.add_assoc]; rfl
            rw [ha16] at hmC
            obtain ⟨_, hC1⟩ : ∃ R, (cell64 (p0 + 16#64) s ⋆ R) m := by
              dsimp only [nmObj] at hNmSM; rw [hNAt] at hNmSM; framecalc using hNmSM
            exact sfCell64_agree hmC hC1
        · exfalso
          obtain ⟨_, hHdS⟩ : ∃ R, (LeanObjHdr.bytesRep.atPtr p0 lkStrHdr ⋆ R) m := by
            dsimp only [sObj] at hNmSM; rw [hSAt] at hNmSM; framecalc using hNmSM
          have hhd := sfHdr_agree_i hmHdr hHdS
          subst hhd; exact absurd htag (by decide)
    have hngNe1 : ngP ≠ 1#64 := fun h => by rw [h] at hngNs; exact absurd hngNs (by decide)
    obtain ⟨hlvNg, hlvSFn⟩ := hNgO ngP Rng hNgC hngNe1
    rcases hCases hr with rfl | rfl
    · have hCap32 : lkObjExpectedCapAt m p (allocCap 32) :=
        lkObjCapExact_expected (o := nmObj)
          ⟨show (lkMkCtorHdr 1 2 8).tag.toNat ≤ lkMaxCtorTag by decide,
           by change allocCap 32 = allocCap (lkMkCtorHdr 1 2 8).csSz.toNat; decide⟩
          (by fperm hNmSM)
      rw [lkObjExpectedCapAt_det_i hCap hCap32]; exact hlvNg
    · have hCap46 : lkObjExpectedCapAt m p (allocCap 46) :=
        lkObjCapExact_expected (o := sObj) ⟨rfl, by decide, rfl⟩ (by fperm hNmSM)
      rw [lkObjExpectedCapAt_det_i hCap hCap46]
      obtain ⟨RsCell, hSCell⟩ : ∃ R, (cell64 (ngP + 16#64) p ⋆ R) m := by
        dsimp only [nmObj] at hNmSM; rw [hNAt] at hNmSM; framecalc using hNmSM
      exact hlvSFn p RsCell hSCell

/-- **Populated-Cache-Ready `lkTcStateInitExtSpec` Preservation**:
produces `sfTcStateLiveMemH H` + `sfTcStateLivePrivOwn rt H stRaw` directly from
`lkTcStateInitExtSpec_pres_extCore`! -/
theorem lkTcStateInitExtSpec_pres_extCore_live {rt : BitVec 64} {H : LkHeapMap}
    {stRaw pool envPtr : BitVec 64} {P : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post [i32]}
    (hCore : (LkLiveHeapExtCore rt H ⋆ region stRaw 216 ⋆ P) m)
    (hOwned : SfScratchOwned (sfScratchOwn rt) kept m)
    (hInit : lkTcStateInitExtSpec (stRaw, rt, pool, envPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkTcStateInitExtSpec (stRaw, rt, pool, envPtr, ()) m
      (fun (ok, ()) m' => Q (ok, ()) m' ∧
        (ok ≠ 0#32 →
          (LkLiveHeapExtCore rt H ⋆ sfTcStateLiveMemH H stRaw rt pool envPtr ⋆ P) m' ∧
          sfTcStateLivePrivOwn rt H stRaw m' ∧
          SfScratchOwned (sfScratchOwn rt) kept m'))
      (fun _ _ _ _ => False) :=
  lkTcStateInitExtSpec_mono _ _ _ _ _ _ (lkTcStateInitExtSpec_pres_extCore hCore hOwned hInit)
    fun ⟨ok, ⟨⟩⟩ m' ⟨hq, hok⟩ =>
      ⟨hq, fun hne =>
        let ⟨hm', hPriv', hOwn'⟩ := hok hne
        ⟨by
          have t := sep_mono (P' := sfTcStateLiveMemH H stRaw rt pool envPtr)
            (fun _ hx => sfTcStateCleanMem_to_liveMemH hx)
            (by fperm hm' : (sfTcStateCleanMem stRaw rt pool envPtr ⋆
              (LkLiveHeapExtCore rt H ⋆ P)) m')
          fperm t,
         sfTcStatePrivOwn_to_livePrivOwn (pool := pool) (envPtr := envPtr)
           (by fperm hm' : (sfTcStateCleanMem stRaw rt pool envPtr ⋆
             (LkLiveHeapExtCore rt H ⋆ P)) m') hPriv', hOwn'⟩⟩

/-- Stability of `sfTcStateLivePrivOwn rt H stRaw` under disjoint same-domain replacement
(discharging `SfTcStateExtFrameOk.stPrivOwn_local` for populated caches + shared `ngPfx`!). -/
theorem sfTcStateLivePrivOwn_disj_replace {rt : BitVec 64} {H : LkHeapMap}
    {stRaw pool envPtr : BitVec 64} {P A1 B1 A2 : Mem 64 → Prop}
    {dom : BitVec 64 → Prop} {m mw mR : Mem 64}
    (hA1 : ∀ ma, A1 ma → ∀ k, k ∈ ma ↔ dom k)
    (hB1 : ∀ mb, B1 mb → ∀ k, k ∈ mb ↔ dom k)
    (hP : ((LkLiveHeapExtCore rt H ⋆ sfTcStateLiveMemH H stRaw rt pool envPtr ⋆ P) ⋆ A1) m)
    (hm : (B1 ⋆ Eq mR) m) (hmw : (A2 ⋆ Eq mR) mw)
    (hOwn : sfTcStateLivePrivOwn rt H stRaw m) : sfTcStateLivePrivOwn rt H stRaw mw := by
  obtain ⟨mP, mA1, hu1, hd1, hCoreP, hA1m⟩ := sep_iff.mp hP
  obtain ⟨mB1, mR0, hu0, hd0, hB1m, hR0⟩ := sep_iff.mp hm
  obtain ⟨mA2, mR2, hu2, hd2, _, hR2⟩ := sep_iff.mp hmw
  subst hR0; subst hR2
  have hmPR : mP = mR := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    by_cases hk : dom k
    · have hkA : k ∈ mA1 := (hA1 mA1 hA1m k).mpr hk
      have hkB : k ∈ mB1 := (hB1 mB1 hB1m k).mpr hk
      have hnp : k ∉ mP := fun hp =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hp, hkA⟩)
      have hnr : k ∉ mR := fun hr =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd0 k)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hkB, hr⟩)
      rw [Std.ExtHashMap.getElem?_eq_none hnp, Std.ExtHashMap.getElem?_eq_none hnr]
    · have hkA : k ∉ mA1 := fun h => hk ((hA1 mA1 hA1m k).mp h)
      have hkB : k ∉ mB1 := fun h => hk ((hB1 mB1 hB1m k).mp h)
      have hm1 : m[k]? = mP[k]? := by
        rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hkA, Option.none_or]
      have hm0 : m[k]? = mR[k]? := by
        rw [← hu0, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hkB, Option.or_none]
      exact hm1.symm.trans hm0
  subst hmPR
  have hSubM : ∃ mX, (Eq mP ⋆ Eq mX) m := ⟨mA1, sep_iff.mpr ⟨mP, mA1, hu1, hd1, rfl, rfl⟩⟩
  have hSubW : ∃ mX, (Eq mP ⋆ Eq mX) mw :=
    ⟨mA2, by rw [sep_comm]; exact sep_iff.mpr ⟨mA2, mP, hu2, hd2, rfl, rfl⟩⟩
  obtain ⟨mCore, mStP, huC, hdC,
    ⟨regs0, live0, rm0, addrs0, dsR0, dsC0, _, _, _, _, _, _, hCoreM⟩, hStP⟩ :=
    sep_iff.mp (by fperm hCoreP :
      (LkLiveHeapExtCore rt H ⋆ (sfTcStateLiveMemH H stRaw rt pool envPtr ⋆ P)) mP)
  rcases hOwn with ⟨regsO, liveO, RO, hmO, hMpO, hPsO, hReachO⟩
  have hmMh0 : (MultiHeapInv rt regs0 live0 ⋆
      (lkRtMetaMem rt rm0 ⋆ lkDelStackMem rm0 [] dsR0 dsC0 ⋆
       lkHeapObjsMem H addrs0 ⋆ Eq mStP ⋆ Eq mA1)) m := by
    have t : (((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
        lkDelStackMem rm0 [] dsR0 dsC0 ⋆ lkHeapObjsMem H addrs0) ⋆ Eq mStP) ⋆ Eq mA1) m :=
      sep_iff.mpr ⟨mP, mA1, hu1, hd1, sep_iff.mpr ⟨mCore, mStP, huC, hdC, hCoreM, rfl⟩, rfl⟩
    fperm t
  obtain ⟨_, hm0Eq, _⟩ := sep_tighten_r hmMh0
  obtain ⟨_, hmOEq, _⟩ := sep_tighten_r hmO
  obtain ⟨rfl, rfl, _⟩ := multiHeapInv_det_split hm0Eq hmOEq
  have hmMhw : (MultiHeapInv rt regs0 live0 ⋆
      (lkRtMetaMem rt rm0 ⋆ lkDelStackMem rm0 [] dsR0 dsC0 ⋆
       lkHeapObjsMem H addrs0 ⋆ Eq mStP ⋆ Eq mA2)) mw := by
    have t : (Eq mA2 ⋆ ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
        lkDelStackMem rm0 [] dsR0 dsC0 ⋆ lkHeapObjsMem H addrs0) ⋆ Eq mStP)) mw :=
      sep_iff.mpr ⟨mA2, mP, hu2, hd2, rfl, sep_iff.mpr ⟨mCore, mStP, huC, hdC, hCoreM, rfl⟩⟩
    fperm t
  obtain ⟨mSt, mPo, huS, hdS,
    ⟨ngP0, ngI0, ev0, e0, c0, l0, e1, c1, l1, e2, c2, l2, e3, c3, l3, e4, c4, l4,
     p0, pc0, pl0, p1, pc1, pl1, hs0', hs1', hs2', hs3', hs4', hp0', hp1',
     Hpriv, privAddrs, hwf, hSt⟩, _⟩ := sep_iff.mp hStP
  have hStInP : ∀ {Qst : Mem 64 → Prop}, Qst mSt → (Qst ⋆ (Eq mCore ⋆ Eq mPo)) mP := by
    intro Qst hQ
    have t : (Eq mCore ⋆ (Qst ⋆ Eq mPo)) mP :=
      sep_iff.mpr ⟨mCore, mStP, huC, hdC, rfl, sep_iff.mpr ⟨mSt, mPo, huS, hdS, hQ, rfl⟩⟩
    fperm t
  have hInM : ∀ {Qst : Mem 64 → Prop}, Qst mP → (Qst ⋆ Eq mA1) m := fun hQ =>
    sep_iff.mpr ⟨mP, mA1, hu1, hd1, hQ, rfl⟩
  have hInW : ∀ {Qst : Mem 64 → Prop}, Qst mP → (Qst ⋆ Eq mA2) mw := fun hQ => by
    have t := sep_iff.mpr ⟨mA2, mP, hu2, hd2, rfl, hQ⟩; fperm t
  have hStM := hInM (hStInP hSt)
  have hStW := hInW (hStInP hSt)
  refine ⟨regs0, live0, _, hmMhw, ?_, ?_, ?_⟩
  · intro off hoff es cap Rm hMw hes
    have hMapP : ∃ es0 cap0 len0 hs0 Rmp,
        (sfLiveExprMapAt (stRaw + off) es0 cap0 len0 hs0 ⋆ Rmp) mP := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      have h1 := hStInP hSt
      rcases hoff with rfl | rfl | rfl | rfl | rfl
      · exact ⟨e0, c0, l0, hs0', _, by fperm h1⟩
      · exact ⟨e1, c1, l1, hs1', _, by fperm h1⟩
      · exact ⟨e2, c2, l2, hs2', _, by fperm h1⟩
      · exact ⟨e3, c3, l3, hs3', _, by fperm h1⟩
      · exact ⟨e4, c4, l4, hs4', _, by fperm h1⟩
    obtain ⟨es0, cap0, len0, hs0, Rmp, hMp⟩ := hMapP
    have hHdrP : ∃ Rh, (lkExprMapHdrMem (stRaw + off) es0 cap0 len0 ⋆ Rh) mP := by
      rcases sep_iff.mp hMp with ⟨m1, m2, hu, hd, h1, h2⟩
      unfold sfLiveExprMapAt at h1
      by_cases hz : es0 = 0#64
      · rw [ite_eq_left hz] at h1; subst hz
        exact ⟨Rmp, sep_iff.mpr ⟨m1, m2, hu, hd, h1.2, h2⟩⟩
      · rw [ite_eq_right hz] at h1; rcases h1 with ⟨_, _, _, _, _, _, hm1⟩
        have t := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, h2⟩; exact ⟨_, by fperm t⟩
    obtain ⟨Rh, hHdr⟩ := hHdrP
    have hHdrW := hInW hHdr
    have hHdrM := hInM hHdr
    have hEsEq : es = es0 := sfCell64_agree (by fperm hMw)
      (by unfold lkExprMapHdrMem at hHdrW; fperm hHdrW)
    have hCapEq : cap = cap0 := sfCell64_agree (by fperm hMw)
      (by unfold lkExprMapHdrMem at hHdrW; fperm hHdrW)
    subst hEsEq; subst hCapEq
    exact hMpO off hoff es cap _ (by unfold lkExprMapHdrMem at hHdrM; fperm hHdrM) hes
  · intro off hoff es cap Rs hSw hes
    have hPsetP : ∃ es0 cap0 len0 hp0 Rps,
        (sfLiveExprPsetAt (stRaw + off) es0 cap0 len0 hp0 ⋆ Rps) mP := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      have h1 := hStInP hSt
      rcases hoff with rfl | rfl
      · exact ⟨p0, pc0, pl0, hp0', _, by fperm h1⟩
      · exact ⟨p1, pc1, pl1, hp1', _, by fperm h1⟩
    obtain ⟨es0, cap0, len0, hp0, Rps, hPs⟩ := hPsetP
    have hHdrP : ∃ Rh, (lkExprPsetHdrMem (stRaw + off) es0 cap0 len0 ⋆ Rh) mP := by
      rcases sep_iff.mp hPs with ⟨m1, m2, hu, hd, h1, h2⟩
      unfold sfLiveExprPsetAt at h1
      by_cases hz : es0 = 0#64
      · rw [ite_eq_left hz] at h1; subst hz
        exact ⟨Rps, sep_iff.mpr ⟨m1, m2, hu, hd, h1.2, h2⟩⟩
      · rw [ite_eq_right hz] at h1; rcases h1 with ⟨_, _, _, _, _, _, hm1⟩
        have t := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, h2⟩; exact ⟨_, by fperm t⟩
    obtain ⟨Rh, hHdr⟩ := hHdrP
    have hHdrW := hInW hHdr
    have hHdrM := hInM hHdr
    have hEsEq : es = es0 := sfCell64_agree (by fperm hSw)
      (by unfold lkExprPsetHdrMem at hHdrW; fperm hHdrW)
    have hCapEq : cap = cap0 := sfCell64_agree (by fperm hSw)
      (by unfold lkExprPsetHdrMem at hHdrW; fperm hHdrW)
    subst hEsEq; subst hCapEq
    exact hPsO off hoff es cap _ (by unfold lkExprPsetHdrMem at hHdrM; fperm hHdrM) hes
  · intro ngP Rng hs0 hs1 hs2 hs3 hs4 hp0 hp1 hNgW h0W h1W h2W h3W h4W h5W h6W
    dsimp only; intro p cap hrW hHpN hCapW
    have hNgEq : ngP = ngP0 := sfCell64_agree hNgW (by unfold sfNameGenMem at hStW; fperm hStW)
    have h0Eq : hs0 = hs0' := sfMapHandlesAt_det_i h0W (sfLiveExprMapAt_handles (by fperm hStW))
    have h1Eq : hs1 = hs1' := sfMapHandlesAt_det_i h1W (sfLiveExprMapAt_handles (by fperm hStW))
    have h2Eq : hs2 = hs2' := sfMapHandlesAt_det_i h2W (sfLiveExprMapAt_handles (by fperm hStW))
    have h3Eq : hs3 = hs3' := sfMapHandlesAt_det_i h3W (sfLiveExprMapAt_handles (by fperm hStW))
    have h4Eq : hs4 = hs4' := sfMapHandlesAt_det_i h4W (sfLiveExprMapAt_handles (by fperm hStW))
    have h5Eq : hp0 = hp0' := sfPsetHandlesAt_det_i h5W (sfLiveExprPsetAt_handles (by fperm hStW))
    have h6Eq : hp1 = hp1' := sfPsetHandlesAt_det_i h6W (sfLiveExprPsetAt_handles (by fperm hStW))
    subst hNgEq; subst h0Eq; subst h1Eq; subst h2Eq; subst h3Eq; subst h4Eq; subst h5Eq; subst h6Eq
    obtain ⟨⟨oP, hPo⟩, hrP⟩ := sfNonHReach_in_Hpriv hwf
      (by have h1 := hStInP hSt; fperm h1 : (lkHeapObjsMem Hpriv privAddrs ⋆ _) mP) hSubW hrW hHpN
    have hrM := sfNonHReach_mono_mem hSubM hrP
    obtain ⟨m1, m2, hu1', hd1', hObj1', h2'⟩ := sep_iff.mp
      (by have h1 := hStInP hSt; fperm h1 : (lkHeapObjsMem Hpriv privAddrs ⋆ _) mP)
    obtain ⟨Robj, hObjP⟩ := lkHeapObjsMem_extract_i ((hwf.2.1 p).mp ⟨oP, hPo⟩) hPo hObj1'
    have hObjInP : (oP.atPtr p ⋆ (Robj ⋆ Eq m2)) mP := by
      have t := sep_iff.mpr ⟨m1, m2, hu1', hd1', hObjP, rfl⟩; fperm t
    have hEx := (hwf.2.2.1 p oP hPo).2.2.2.2.2.2.2.2.2.1
    have hCapEq : cap = oP.cap :=
      lkObjExpectedCapAt_det_i hCapW
        (lkObjCapExact_expected hEx (by have t := hInW hObjInP; fperm t))
    subst hCapEq
    exact hReachO ngP _ hs0 hs1 hs2 hs3 hs4 hp0 hp1
      (by unfold sfNameGenMem at hStM; fperm hStM)
      (sfLiveExprMapAt_handles (by fperm hStM)) (sfLiveExprMapAt_handles (by fperm hStM))
      (sfLiveExprMapAt_handles (by fperm hStM)) (sfLiveExprMapAt_handles (by fperm hStM))
      (sfLiveExprMapAt_handles (by fperm hStM)) (sfLiveExprPsetAt_handles (by fperm hStM))
      (sfLiveExprPsetAt_handles (by fperm hStM)) p oP.cap hrM hHpN
      (lkObjCapExact_expected hEx (by have t := hInM hObjInP; fperm t))

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfKernelFresh_strObj_atPtr
#assert_std3 sfNameMkStr_ctorObj_atPtr
#assert_std3 sfCleanExprMapMem
#assert_std3 sfCleanExprPsetMem
#assert_std3 sfCleanNgenPrivMem
#assert_std3 sfTcStateCleanMem
#assert_std3 sfTcStateCleanMem_header
#assert_std3 sfTcStatePrivOwn
#assert_std3 lkTcStateInitExtSpec_pres_extCore
#assert_std3 lkHeapObj_atPtr_to_region
#assert_std3 lkRtMetaMem_same_fields
#assert_std3 lkRtMetaMem_region48
#assert_std3 lkTcStateClean_region216
#assert_std3 sfTcStatePrivOwn_disj_replace
#assert_std3 lkExprMapEntriesMem_region
#assert_std3 lkExprPsetEntriesMem_region
#assert_std3 lkExprMapEntriesMem_det
#assert_std3 lkExprPsetEntriesMem_det
#assert_std3 sfMapSlotHandles
#assert_std3 sfPsetSlotHandles
#assert_std3 sfLiveExprMapAt
#assert_std3 sfLiveExprPsetAt
#assert_std3 sfPrivChildRefs
#assert_std3 sfLiveTotalRefs
#assert_std3 LkObjCapExact
#assert_std3 SfLivePrivHeapWf
#assert_std3 sfTcStateLiveMemH
#assert_std3 sfTcStateLiveMem
#assert_std3 sfTcStateLiveMemH_header
#assert_std3 SfMapHandlesAt
#assert_std3 SfPsetHandlesAt
#assert_std3 SfNonHReach
#assert_std3 lkObjExpectedCapAt
#assert_std3 sfTcStateLivePrivOwn
#assert_std3 lkObjCapExact_expected
#assert_std3 sfMapSlotHandles_empty
#assert_std3 sfPsetSlotHandles_empty
#assert_std3 sfCleanExprMapMem_to_live
#assert_std3 sfCleanExprPsetMem_to_live
#assert_std3 sfTcStateCleanMem_to_liveMemH
#assert_std3 sfTcStatePrivOwn_to_livePrivOwn
#assert_std3 lkTcStateInitExtSpec_pres_extCore_live
#assert_std3 sfTcStateLivePrivOwn_disj_replace

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
