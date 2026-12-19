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

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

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

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
