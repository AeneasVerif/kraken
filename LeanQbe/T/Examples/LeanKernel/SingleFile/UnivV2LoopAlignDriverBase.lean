/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesNonInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTopBase
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp6
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Driver Lifecycle Primitives on `LkTwoZoneExtInv + v2HeapInv`
(`SingleFile/UnivV2LoopAlignDriverBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Provides all post-decode runtime lifecycle primitives directly on
`LkTwoZoneExtInv + v2HeapInv + LkMpzAllocClosedOn + v2AlignEnvInv + v2AlignTcInv`:
1. **`lkTwoZoneExt_rt_destroy_frame` & `lkTwoZoneExt_freeAb_rtDestroy`**:
   extracts `cell64 (rt + 1576#64) leaked` + `lkRtDestroySpec (rt, ())` directly from
   `LkTwoZoneExtInv` (with `ab` buffer free).
2. **`lkTwoZoneExt_tcStateInit`**:
   discharges `lkTcStateInitExtSpec` (handling both OOM and success!) directly over
   `LkTwoZoneExtInv + v2HeapInv + LkMpzAllocClosedOn`, allocating `_kernel_fresh` without `.mdata`
   or `.mpz` and returning `v2AlignTcInv`!
3. **`lkTwoZoneExt_tcStateDestroy`**:
   discharges `lkTcStateDestroyExtSpec` for ANY populated `v2AlignTcInv` directly over
   `LkTwoZoneExtInv + v2HeapInv` (`v2HeapInv_dec` + `lkTwoZoneExt_free_buf` across all 7 caches
   and `ngPfx`).
4. **`lkTwoZoneExt_envDestroy`**:
   discharges `lkEnvDestroyExtSpec` for ANY `v2AlignEnvInv` directly over
   `LkTwoZoneExtInv + v2HeapInv` (`v2HeapInv_dec` across all occupied slots +
   `lkTwoZoneExt_free_buf`
   on `ed.es`).
5. **`lkTwoZoneExt_to_liveHeapInvCore` & `v2OptRawArray64_to_declsArr`**:
   zero-cost bridge into `LkLiveHeapInvCore` + `SfDeclsArrayMem` for soundness coupling!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Name Core.Spec Core.Expr Core.ExprMap Core.ProofsTwoZone Core.ProofsNameLevelCtors
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsDeclCtors Env.QuotProofs
open TypeChecker.State TypeChecker.Spec TypeChecker.LocalCtxProofs TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState hiding SpecMono lkCps lkCps_mono
open Kernel KernelV2 Wp Wp2 FullWpBadHdr FullWpDecode FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp6
open UnivDecodeHelpersWp7
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase
open UnivAddDeclIndWpBase (region_mem_iff)
open UnivAddDeclIndWp (SfDeclsLiveIn SfDeclsArrayMem)
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf lkTwoZoneExt_unpack_mh)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn lkMpzAllocClosedOn_mono)
open UnivV2SimpleIndSafeState
  (v2HeapInv v2HeapInv_weaken v2HeapInv_dec v2HeapInv_insert_fresh_steal v2HeapInv_add_scalar)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs)
open UnivV2LoopInvAlignState
open UnivV2LoopAlignPostLeavesBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDriverBase leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem db_arenaBuf_to_region88 {ab d0 d1 m0 m1 m2 m3 m4 m5 m6 m7 : BitVec 64}
    {m8 m9 : BitVec 32} {m : Mem 64}
    (h : (cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) m0 m1 m2 m3 m4 m5 m6 m7 m8 m9) m) : region ab 88 m := by
  unfold lkSfModeVSpecMem at h
  have h10 : (array64 ab [d0, d1, m0, m1, m2, m3, m4, m5, m6, m7] ⋆
      (cell (t := i32) (ab + 80#64) m8 ⋆ cell (t := i32) (ab + 84#64) m9)) m := by
    simp only [array64, BitVec.add_assoc, BitVec.reduceAdd, sep_emp] at h ⊢; fperm h
  have h80 := sf_array64_to_region (by simp) h10
  have ha := sep_mono (P := cell (t := i32) (ab + 80#64) m8)
    (fun _ hc => cell_to_region (b := 4) hc) (by fperm h80)
  have hb := sep_mono (P := cell (t := i32) (ab + 84#64) m9)
    (fun _ hc => cell_to_region (b := 4) hc) (by fperm ha)
  have h8 := sf_region_merge (a := ab + 80#64) (n₁ := 4) (n₂ := 4) (by decide)
    (by rw [show ab + 80#64 + 4#64 = ab + 84#64 by bv_omega]; fperm hb)
  have h88 := sf_region_merge (a := ab) (n₁ := 80) (n₂ := 8) (by decide)
    (by rw [← sep_emp (p := region (ab + 80#64) 8)]; fperm h8)
  rwa [sep_emp] at h88

private theorem db_strObj_atPtr {s : BitVec 64} {cap1 : Nat} (h46 : 46 ≤ cap1)
    (hfit : cap1 ≤ 2 ^ 64) :
    let sObj : LkHeapObj :=
      { hdr := lkStrHdr, cap := cap1, pay := .string 14 14 13 lkKernelFreshBytes }
    sObj.pay.Wf sObj.hdr sObj.cap ∧ LkObjCsSzWf sObj ∧
    sObj.atPtr s =
      (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆ cell64 (s + 8#64) 14#64 ⋆
       cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
       bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (cap1 - 46)) := by
  intro sObj
  have hlen : lkKernelFreshBytes.length = 14 := rfl
  refine ⟨⟨by simp [sObj, lkStrHdr, lkTagString], by decide, by decide, hlen, by omega, hfit⟩,
    (fun _ _ hc => by cases hc), ?_⟩
  dsimp only [sObj, LkHeapObj.atPtr, LkObjPayload.atPtr]; simp only [hlen]
  change (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
      (cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
       bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (cap1 - 46))) = _
  ac_rfl

private theorem db_nmObj_atPtr {p pre s hash : BitVec 64} {cap2 : Nat}
    (h32 : 32 ≤ cap2) (hfit : cap2 ≤ 2 ^ 64) :
    let nmObj : LkHeapObj :=
      { hdr := lkMkCtorHdr 1 2 8, cap := cap2,
        pay := .ctor [pre, s] (scalarToBytes i64 hash) }
    nmObj.pay.Wf nmObj.hdr nmObj.cap ∧ LkObjCsSzWf nmObj ∧
    nmObj.atPtr p =
      (LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
       cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s ⋆
       cell64 (p + 24#64) hash ⋆ region (p + 32#64) (cap2 - 32)) := by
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

private theorem db_strMemAt {s : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (s + 8#64) 14#64 ⋆ bytes (s + 32#64) lkKernelFreshBytes ⋆ R) m) :
    lkStringMemAt s (lkKernelFreshBytes.take 13) m := by
  have hsp : bytes (s + 32#64) lkKernelFreshBytes =
      (bytes (s + 32#64) (lkKernelFreshBytes.take 13) ⋆
       bytes (s + 32#64 + BitVec.ofNat 64 (lkKernelFreshBytes.take 13).length) [0]) := by
    have hlen : lkKernelFreshBytes = lkKernelFreshBytes.take 13 ++ [0] := by decide
    rw [hlen]; unfold bytes; exact Mem.At_append_sep _ _ _ (by decide)
  rw [hsp] at hm
  refine ⟨by decide,
    bytes (s + 32#64 + BitVec.ofNat 64 (lkKernelFreshBytes.take 13).length) [0] ⋆ R, ?_⟩
  rw [show BitVec.ofNat 64 ((lkKernelFreshBytes.take 13).length + 1) = 14#64 by decide]; fperm hm

private theorem db_tcStateMem_to_region216 {st rt pool env ngP ngI ev : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkTcStateMem st rt pool env ngP ngI 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ev ⋆ R) m) :
    (region st 216 ⋆ R) m := by
  have h27 : (array64 st [rt, pool, env, ngP, ngI, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
      0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
      0#64, ev] ⋆ R) m := by
    unfold lkTcStateMem lkNameGenMem lkExprMapMem lkExprPsetMem at hm
    simp only [array64, BitVec.add_assoc] at hm ⊢; framecalc using hm
  exact sf_array64_to_region (by simp) h27

private theorem db_envFullMem_to_region64 {env es cap len tombs : BitVec 64}
    {qi tl : BitVec 32} {ver upEnv upGen : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R) m) :
    (region env 64 ⋆ R) m := by
  unfold lkEnvFullMem lkEnvStructMem at hm
  have h1 : (array64 env [es, cap, len, tombs] ⋆ (cell (t := i32) (env + 32#64) qi ⋆
      cell (t := i32) (env + 36#64) tl ⋆ array64 (env + 40#64) [ver, upEnv, upGen] ⋆ R)) m := by
    simp only [array64, BitVec.add_assoc, BitVec.reduceAdd, sep_emp]; fperm hm
  have h2 := sf_array64_to_region (by simp) h1
  have h3 := sf_array64_to_region (by simp) (by fperm h2 : (array64 (env + 40#64) [ver, upEnv,
    upGen] ⋆ _) m)
  have h4 := sep_mono (P := cell (t := i32) (env + 32#64) qi)
    (fun _ hc => cell_to_region (b := 4) hc) (by fperm h3)
  have h5 := sep_mono (P := cell (t := i32) (env + 36#64) tl)
    (fun _ hc => cell_to_region (b := 4) hc) (by fperm h4)
  have h6 := sf_region_merge (a := env + 32#64) (n₁ := 4) (n₂ := 4) (by decide) (by
    rw [show env + 32#64 + 4#64 = env + 36#64 by bv_omega]; fperm h5)
  have h7 := sf_region_merge (a := env) (n₁ := 32) (n₂ := 8) (by decide) (by fperm h6)
  have h8 := sf_region_merge (a := env) (n₁ := 40) (n₂ := 24) (by decide) (by fperm h7)
  fperm h8

private theorem db_liveExpr_not_at_nonExpr {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hAt : H p = some eo)
    (hNonCtor : (∀ os sc, eo.pay ≠ .ctor os sc) ∨
      (eo.hdr.tag = 1#8 ∧ ∀ os sc, eo.pay = .ctor os sc → os.length = 2))
    {e : LkExpr} (he : LiveExprIn H p e) :
    lkMDataDepth e ≤ 0 ∧ UnivTcCicRuntimeWpBase.LkExprEmptyMData e := by
  have hCtor : ∀ {t : Nat} {os : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty p t os sc → eo.pay = .ctor os sc ∧ eo.hdr.tag.toNat = t :=
    fun hc => by
      rcases hc.2.2 with ⟨o, ho, ht, _, hp⟩ | ⟨_, hpe, _⟩
      · rw [hAt, Option.some.injEq] at ho; subst ho; exact ⟨hp, ht⟩
      · cases hpe
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    exact ⟨Nat.le_refl 0, trivial⟩
  | app _ _ =>
    rcases he with ⟨_, _, hc, _, _⟩; obtain ⟨hp, ht⟩ := hCtor hc
    rcases hNonCtor with hnc | ⟨ht1, _⟩
    · exact False.elim (hnc _ _ hp)
    · rw [ht1] at ht; simp at ht
  | lam _ _ _ _ | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _, _, _⟩; obtain ⟨hp, ht⟩ := hCtor hc
    rcases hNonCtor with hnc | ⟨ht1, _⟩
    · exact False.elim (hnc _ _ hp)
    · rw [ht1] at ht; simp at ht
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _, _, _, _⟩; obtain ⟨hp, ht⟩ := hCtor hc
    rcases hNonCtor with hnc | ⟨ht1, _⟩
    · exact False.elim (hnc _ _ hp)
    · rw [ht1] at ht; simp at ht
  | mdata _ _ =>
    rcases he with ⟨_, _, hc, _, _⟩; obtain ⟨hp, ht⟩ := hCtor hc
    rcases hNonCtor with hnc | ⟨ht1, _⟩
    · exact False.elim (hnc _ _ hp)
    · rw [ht1] at ht; simp at ht
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; obtain ⟨hp, ht⟩ := hCtor hc
    rcases hNonCtor with hnc | ⟨ht1, _⟩
    · exact False.elim (hnc _ _ hp)
    · rw [ht1] at ht; simp at ht

private theorem db_mpzClosed_insert_fresh2 {H : LkHeapMap} {s nm : BitVec 64}
    {sObj nmObj : LkHeapObj} {roots : Bag}
    (hsFresh : H s = none) (hnmFresh : (H.insert s sObj) nm = none)
    (hsCh : sObj.pay.children = []) (hnmCh : nmObj.pay.children = [1#64, s])
    (hsNotMpz : ∀ a s0 d ls lc, sObj.pay ≠ .mpz a s0 d ls lc)
    (hnmNotMpz : ∀ a s0 d ls lc, nmObj.pay ≠ .mpz a s0 d ls lc)
    (hCl : LkMpzAllocClosedOn H (rcSupp roots))
    (hsReach2 : HeapReach ((H.insert s sObj).insert nm nmObj)
      (rcSupp (bagAdd (bagSingle nm) roots)) s) :
    LkMpzAllocClosedOn ((H.insert s sObj).insert nm nmObj)
      (rcSupp (bagAdd (bagSingle nm) roots)) := by
  obtain ⟨S, hSub, hClS, hRts⟩ := hCl
  have hsnm : s ≠ nm := fun h => by
    subst h; rw [lkHeapMap_insert_self] at hnmFresh; cases hnmFresh
  let S2 : BitVec 64 → Prop := fun q => q = nm ∨ q = s ∨ S q
  have hQne : ∀ q, S q → q ≠ s ∧ q ≠ nm := fun q hSq => by
    obtain ⟨oq, hoq, _, _⟩ := hClS q hSq
    refine ⟨(fun h => by subst h; rw [hsFresh] at hoq; cases hoq), fun h => ?_⟩
    subst h
    by_cases h1 : q = s
    · subst h1; rw [hsFresh] at hoq; cases hoq
    · rw [lkHeapMap_insert_ne _ h1, hoq] at hnmFresh; cases hnmFresh
  refine ⟨S2, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rcases hq with rfl | rfl | hSq
    · exact TwoZoneReach.root (by simp [rcSupp, bagAdd, bagSingle]; omega)
    · exact hsReach2
    · exact heapReach_mono_root (fun x hx => by dsimp only [rcSupp, bagAdd] at hx ⊢; omega) q
        (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H (rcSupp roots))
          (fun x ox _ hxo => by
            have hxs : x ≠ s := fun h => by rw [h] at hxo; rw [hsFresh] at hxo; cases hxo
            have hxnm : x ≠ nm := fun h => by
              rw [← h] at hnmFresh; rw [lkHeapMap_insert_ne _ hxs, hxo] at hnmFresh; cases hnmFresh
            exact ⟨ox, by
              rw [lkHeapMap_insert_ne _ hxnm, lkHeapMap_insert_ne _ hxs]; exact hxo,
              rfl, rfl, rfl, rfl⟩)
          (fun x hx => TwoZoneReach.root hx) q (hSub q hSq))
  · rcases hq with rfl | rfl | hSq
    · refine ⟨nmObj, lkHeapMap_insert_self _ _ _,
        fun a s0 d ls lc hp => False.elim (hnmNotMpz _ _ _ _ _ hp), fun c hedge => ?_⟩
      rcases hedge with ⟨_, os, _, ⟨_, _, ⟨ox, hox, _, _, hpx⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
        ⟨es, ⟨_, _, ⟨ox, _, hox, _, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
      · rw [lkHeapMap_insert_self, Option.some.injEq] at hox; subst hox
        have hm : c ∈ [1#64, s] := by rw [← hnmCh, hpx]; exact hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact Or.inr (Or.inl (by decide))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · cases hpe
      · rw [lkHeapMap_insert_self, Option.some.injEq] at hox; subst hox
        have hm : c ∈ [1#64, s] := by rw [← hnmCh, hpx]; exact hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact Or.inr (Or.inl (by decide))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · cases hpe
    · refine ⟨sObj, by rw [lkHeapMap_insert_ne _ hsnm, lkHeapMap_insert_self],
        fun a s0 d ls lc hp => False.elim (hsNotMpz _ _ _ _ _ hp), fun c hedge => ?_⟩
      rcases hedge with ⟨_, os, _, ⟨_, _, ⟨ox, hox, _, _, hpx⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
        ⟨es, ⟨_, _, ⟨ox, _, hox, _, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
      · rw [lkHeapMap_insert_ne _ hsnm, lkHeapMap_insert_self, Option.some.injEq] at hox
        subst hox; have hm : c ∈ ([] : List (BitVec 64)) := by rw [← hsCh, hpx]; exact hmem
        cases hm
      · cases hpe
      · rw [lkHeapMap_insert_ne _ hsnm, lkHeapMap_insert_self, Option.some.injEq] at hox
        subst hox; have hm : c ∈ ([] : List (BitVec 64)) := by rw [← hsCh, hpx]; exact hmem
        cases hm
      · cases hpe
    · obtain ⟨oq, hoq, hmpz, hEdge⟩ := hClS q hSq
      obtain ⟨hqs, hqnm⟩ := hQne q hSq
      refine ⟨oq, by rw [lkHeapMap_insert_ne _ hqnm, lkHeapMap_insert_ne _ hqs]; exact hoq,
        hmpz, fun c hedge => ?_⟩
      have hedge0 : TwoZoneEdge H LkPersistMap.empty q c := by
        rcases hedge with ⟨t, os, sc, ⟨h1, h2, ⟨ox, hox, ht, hot, hpx⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
          ⟨es, ⟨h1, h2, ⟨ox, ac, hox, hac, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
        · rw [lkHeapMap_insert_ne _ hqnm, lkHeapMap_insert_ne _ hqs] at hox
          exact Or.inl ⟨t, os, sc, ⟨h1, h2, Or.inl ⟨ox, hox, ht, hot, hpx⟩⟩, hmem⟩
        · cases hpe
        · rw [lkHeapMap_insert_ne _ hqnm, lkHeapMap_insert_ne _ hqs] at hox
          exact Or.inr ⟨es, ⟨h1, h2, Or.inl ⟨ox, ac, hox, hac, hpx⟩⟩, hmem⟩
        · cases hpe
      rcases hEdge c hedge0 with rfl | hsc | hSc
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr (Or.inr (Or.inr hSc)))
  · dsimp only [rcSupp, bagAdd, bagSingle] at hq
    by_cases hqnm : q = nm
    · subst hqnm; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [ite_eq_right hqnm, Nat.zero_add] at hq
      rcases hRts q hq with rfl | hsc | hSq
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr (Or.inr (Or.inr hSq)))

private theorem db_exprMapSlot_to_region24 {q : BitVec 64} {s : LkExprMapSlot} {m : Mem 64}
    (hm : s.atPtr q m) : region q 24 m := by
  unfold LkExprMapSlot.atPtr at hm
  have a0 := sep_mono (P := cell64 q s.key) (fun _ hx => cell_to_region (b := 8) hx)
    (by fperm hm)
  have a1 := sep_mono (P := cell64 (q + 8#64) s.val) (fun _ hx => cell_to_region (b := 8) hx)
    (by fperm a0)
  have a2 := sep_mono (P := cell (t := i32) (q + 16#64) s.kh)
    (fun _ hx => cell_to_region (b := 4) hx) (by fperm a1)
  have a3 := sep_mono (P := cell (t := i32) (q + 20#64) s.st)
    (fun _ hx => cell_to_region (b := 4) hx) (by fperm a2)
  have m16 := sf_region_merge (a := q) (n₁ := 8) (n₂ := 8) (by decide) (by fperm a3)
  have m20 := sf_region_merge (a := q) (n₁ := 16) (n₂ := 4) (by decide) (by fperm m16)
  have m24 := sf_region_merge (a := q) (n₁ := 20) (n₂ := 4) (by decide)
    (by rw [← sep_emp (p := region (q + 20#64) 4)]; fperm m20)
  rwa [sep_emp] at m24

private theorem db_exprPsetSlot_to_region32 {q : BitVec 64} {s : LkExprPsetSlot} {m : Mem 64}
    (hm : s.atPtr q m) : region q 32 m := by
  unfold LkExprPsetSlot.atPtr at hm
  have a0 := sep_mono (P := cell64 q s.a) (fun _ hx => cell_to_region (b := 8) hx) (by fperm hm)
  have a1 := sep_mono (P := cell64 (q + 8#64) s.b) (fun _ hx => cell_to_region (b := 8) hx)
    (by fperm a0)
  have a2 := sep_mono (P := cell (t := i32) (q + 16#64) s.ha)
    (fun _ hx => cell_to_region (b := 4) hx) (by fperm a1)
  have a3 := sep_mono (P := cell (t := i32) (q + 20#64) s.hb)
    (fun _ hx => cell_to_region (b := 4) hx) (by fperm a2)
  have a4 := sep_mono (P := cell64 (q + 24#64) s.st) (fun _ hx => cell_to_region (b := 8) hx)
    (by fperm a3)
  have m16 := sf_region_merge (a := q) (n₁ := 8) (n₂ := 8) (by decide) (by fperm a4)
  have m20 := sf_region_merge (a := q) (n₁ := 16) (n₂ := 4) (by decide) (by fperm m16)
  have m24 := sf_region_merge (a := q) (n₁ := 20) (n₂ := 4) (by decide) (by fperm m20)
  have m32 := sf_region_merge (a := q) (n₁ := 24) (n₂ := 8) (by decide)
    (by rw [← sep_emp (p := region (q + 24#64) 8)]; fperm m24)
  rwa [sep_emp] at m32

private theorem db_envSlot_to_region32 {q : BitVec 64} {s : LkEnvSlot} {m : Mem 64}
    (hm : s.atPtr q m) : region q 32 m := by
  unfold LkEnvSlot.atPtr at hm
  have h4 : array64 q [s.name, s.hash, s.cinfo, s.state] m := by
    simp only [array64, BitVec.add_assoc, BitVec.reduceAdd, sep_emp]; fperm hm
  have h := sf_array64_to_region (vs := [s.name, s.hash, s.cinfo, s.state]) (by simp) (R := emp)
    (by rw [sep_emp]; exact h4)
  simpa [sep_emp] using h

private theorem db_envSlots_to_region {base : BitVec 64} :
    ∀ (xs : List LkEnvSlot) {m : Mem 64},
      xs.length * 32 ≤ 2 ^ 64 → lkEnvSlots base xs m → region base (xs.length * 32) m
  | [], _, _, h => by simpa [lkEnvSlots, region_zero] using h
  | x :: xs, m, hfit, h => by
    simp only [lkEnvSlots, List.length_cons] at h hfit ⊢
    have h1 := sep_mono (fun _ hx => db_envSlot_to_region32 hx) h
    have h2 := sep_mono_r (fun _ hxs => db_envSlots_to_region xs (by omega) hxs) h1
    have hmg := region_merge_eq (a := base) (n1 := 32) (n2 := xs.length * 32)
      (n := (xs.length + 1) * 32) (by omega) hfit
    rwa [← hmg]

private theorem db_exprMapClear_v2 {rt es : BitVec 64} {ext : AllocMap} {F : Mem 64 → Prop} :
    ∀ (i : Nat) (rem : List LkExprMapSlot) (H : LkHeapMap) (rest : Bag) (m : Mem 64)
      (K : Mem 64 → Prop),
      (i + rem.length) * 24 < 2 ^ 64 →
      LkExtFramed ext (region es (i * 24) ⋆
        lkExprMapSlotsMem (es + BitVec.ofNat 64 (i * 24)) rem ⋆ F) →
      v2HeapInv H (bagAdd (bagOfExprMapSlots rem) rest) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       region es (i * 24) ⋆ lkExprMapSlotsMem (es + BitVec.ofNat 64 (i * 24)) rem ⋆ F) m →
      (∀ (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
        v2HeapInv H' rest →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
         region es ((i + rem.length) * 24) ⋆ F) m' → K m') →
      lkExprMapClearExtLoop rt es i rem K m
  | i, [], H, rest, m, K, _, _, hInv, hm, hK => by
    dsimp only [lkExprMapClearExtLoop, bagOfExprMapSlots, lkExprMapSlotsMem] at hInv hm ⊢
    rw [bagAdd_empty_left] at hInv
    simp only [List.length_nil, Nat.add_zero] at hK
    exact hK H m (LkHeapLeOn.refl _ H) hInv (by fperm hm)
  | i, s :: rem, H, rest, m, K, hfit, hFr, hInv, hm, hK => by
    dsimp only [lkExprMapSlotsMem] at hFr hm
    have h24 : (i + 1) * 24 < 2 ^ 64 := by simp at hfit; omega
    have haStep : es + BitVec.ofNat 64 (i * 24) + 24#64 = es + BitVec.ofNat 64 ((i + 1) * 24) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
    rw [haStep] at hFr hm
    have hmergeStep : ∀ {mX : Mem 64} {sX : LkExprMapSlot} {FX : Mem 64 → Prop},
        (sX.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ region es (i * 24) ⋆ FX) mX →
        (region es ((i + 1) * 24) ⋆ FX) mX := fun {mX sX FX} hX => by
      have h1 := sep_mono (P := sX.atPtr (es + BitVec.ofNat 64 (i * 24)))
        (fun _ hs => db_exprMapSlot_to_region24 hs) (by fperm hX)
      have hmg := sf_region_merge (a := es) (n₁ := i * 24) (n₂ := 24) (by omega) (by fperm h1)
      rwa [show i * 24 + 24 = (i + 1) * 24 by omega] at hmg
    have hFr' : LkExtFramed ext (region es ((i + 1) * 24) ⋆
        lkExprMapSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 24)) rem ⋆ F) := by
      intro q c hqc mx hmx
      have hsp := sf_region_split (a := es) (n₁ := i * 24) (n₂ := 24) (by omega) (m := mx)
        (by rw [show i * 24 + 24 = (i + 1) * 24 by omega]; fperm hmx)
      obtain ⟨mR, mRest, huR, hdR, hmR, hmRest⟩ := sep_iff.mp (by fperm hsp :
        (region (es + BitVec.ofNat 64 (i * 24)) 24 ⋆ _) mx)
      obtain ⟨mS, _, _, _, hmS, _⟩ := sep_iff.mp (by fperm hm :
        (s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ _) m)
      have hDomEq : ∀ k, k ∈ mR ↔ k ∈ mS := fun k =>
        (region_mem_iff hmR k).trans (region_mem_iff (db_exprMapSlot_to_region24 hmS) k).symm
      have hDisjS : mS.inter mRest = ∅ := by
        apply ExtHashMap.ext_getElem?; intro k
        rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_empty]
        refine ExtHashMap.getElem?_eq_none fun hk => ?_
        rw [ExtHashMap.mem_inter_iff] at hk
        have hkR : k ∈ mR.inter mRest := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨(hDomEq k).mpr hk.1, hk.2⟩
        rw [hdR] at hkR; exact ExtHashMap.not_mem_empty hkR
      have hIn := hFr q c hqc (mS.union mRest) (by
        have h0 := sep_iff.mpr ⟨mS, mRest, rfl, hDisjS, hmS, hmRest⟩; fperm h0)
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hIn
      rw [← huR, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      exact hIn.imp (hDomEq q).mpr id
    have hfit' : (i + 1 + rem.length) * 24 < 2 ^ 64 := by simp at hfit; omega
    have hlenEq : i + 1 + rem.length = i + (s :: rem).length := by simp; omega
    dsimp only [lkExprMapClearExtLoop]
    refine ⟨⟨_, by fperm hm⟩, ?_⟩
    by_cases h1 : s.st = 1#32
    · rw [ite_eq_left h1]
      dsimp only [bagOfExprMapSlots] at hInv; rw [ite_eq_left h1] at hInv
      have hInvA : v2HeapInv H (rcAdd1 (bagAdd (bagSingle s.val)
          (bagAdd (bagOfExprMapSlots rem) rest)) s.key) :=
        v2HeapInv_weaken (fun q => by
          dsimp only [rcAdd1, bagAdd, bagSingle]; by_cases hq : q = s.key <;> simp [hq] <;> omega)
          hInv
      refine Or.inl (v2HeapInv_dec hFr hInvA (by fperm hm) fun _ H1 m1 hle1 _ hInv1 hm1 => ?_)
      have hInv1A : v2HeapInv H1 (rcAdd1 (bagAdd (bagOfExprMapSlots rem) rest) s.val) :=
        v2HeapInv_weaken (fun q => by
          dsimp only [rcAdd1, bagAdd, bagSingle]; by_cases hq : q = s.val <;> simp [hq] <;> omega)
          hInv1
      refine ⟨⟨_, by fperm hm1⟩,
        Or.inl (v2HeapInv_dec hFr hInv1A hm1 fun _ H2 m2 hle2 _ hInv2 hm2 => ?_)⟩
      refine ⟨_, by fperm hm2, fun m3 hm3 => ?_⟩
      have hm3' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ region es ((i + 1) * 24) ⋆
          lkExprMapSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 24)) rem ⋆ F) m3 := by
        have hm3m := hmergeStep (by fperm hm3 :
          (LkExprMapSlot.empty.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ region es (i * 24) ⋆
           (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
            lkExprMapSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 24)) rem ⋆ F)) m3)
        fperm hm3m
      have hle02 : LkHeapLeOn (HeapReach H (rcSupp rest)) H H2 :=
        lkHeapLeOn_reach_trans
          (hle1.anti (heapReach_mono_root fun q hq => by
            dsimp only [rcSupp, bagAdd] at hq ⊢; omega))
          (hle2.anti (heapReach_mono_root fun q hq => by
            dsimp only [rcSupp, bagAdd] at hq ⊢; omega))
      exact db_exprMapClear_v2 (i + 1) rem H2 rest m3 K hfit' hFr' hInv2 hm3'
        fun H3 m4 hle23 hInv3 hm4 =>
          hK H3 m4 (lkHeapLeOn_reach_trans hle02 hle23) hInv3 (by rw [← hlenEq]; exact hm4)
    · rw [ite_eq_right h1]
      dsimp only [bagOfExprMapSlots] at hInv; rw [ite_eq_right h1] at hInv
      have hm' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ region es ((i + 1) * 24) ⋆
          lkExprMapSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 24)) rem ⋆ F) m := by
        have hm0 := hmergeStep (by fperm hm :
          (s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ region es (i * 24) ⋆
           (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
            lkExprMapSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 24)) rem ⋆ F)) m)
        fperm hm0
      exact db_exprMapClear_v2 (i + 1) rem H rest m K hfit' hFr' hInv hm'
        fun H3 m4 hle hInv3 hm4 => hK H3 m4 hle hInv3 (by rw [← hlenEq]; exact hm4)

private theorem db_exprPsetClear_v2 {rt es : BitVec 64} {ext : AllocMap} {F : Mem 64 → Prop} :
    ∀ (i : Nat) (rem : List LkExprPsetSlot) (H : LkHeapMap) (rest : Bag) (m : Mem 64)
      (K : Mem 64 → Prop),
      (i + rem.length) * 32 < 2 ^ 64 →
      LkExtFramed ext (region es (i * 32) ⋆
        lkExprPsetSlotsMem (es + BitVec.ofNat 64 (i * 32)) rem ⋆ F) →
      v2HeapInv H (bagAdd (bagOfExprPsetSlots rem) rest) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       region es (i * 32) ⋆ lkExprPsetSlotsMem (es + BitVec.ofNat 64 (i * 32)) rem ⋆ F) m →
      (∀ (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
        v2HeapInv H' rest →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
         region es ((i + rem.length) * 32) ⋆ F) m' → K m') →
      lkExprPsetClearExtLoop rt es i rem K m
  | i, [], H, rest, m, K, _, _, hInv, hm, hK => by
    dsimp only [lkExprPsetClearExtLoop, bagOfExprPsetSlots, lkExprPsetSlotsMem] at hInv hm ⊢
    rw [bagAdd_empty_left] at hInv
    simp only [List.length_nil, Nat.add_zero] at hK
    exact hK H m (LkHeapLeOn.refl _ H) hInv (by fperm hm)
  | i, s :: rem, H, rest, m, K, hfit, hFr, hInv, hm, hK => by
    dsimp only [lkExprPsetSlotsMem] at hFr hm
    have h32 : (i + 1) * 32 < 2 ^ 64 := by simp at hfit; omega
    have haStep : es + BitVec.ofNat 64 (i * 32) + 32#64 = es + BitVec.ofNat 64 ((i + 1) * 32) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
    rw [haStep] at hFr hm
    have hmergeStep : ∀ {mX : Mem 64} {sX : LkExprPsetSlot} {FX : Mem 64 → Prop},
        (sX.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ region es (i * 32) ⋆ FX) mX →
        (region es ((i + 1) * 32) ⋆ FX) mX := fun {mX sX FX} hX => by
      have h1 := sep_mono (P := sX.atPtr (es + BitVec.ofNat 64 (i * 32)))
        (fun _ hs => db_exprPsetSlot_to_region32 hs) (by fperm hX)
      have hmg := sf_region_merge (a := es) (n₁ := i * 32) (n₂ := 32) (by omega) (by fperm h1)
      rwa [show i * 32 + 32 = (i + 1) * 32 by omega] at hmg
    have hFr' : LkExtFramed ext (region es ((i + 1) * 32) ⋆
        lkExprPsetSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 32)) rem ⋆ F) := by
      intro q c hqc mx hmx
      have hsp := sf_region_split (a := es) (n₁ := i * 32) (n₂ := 32) (by omega) (m := mx)
        (by rw [show i * 32 + 32 = (i + 1) * 32 by omega]; fperm hmx)
      obtain ⟨mR, mRest, huR, hdR, hmR, hmRest⟩ := sep_iff.mp (by fperm hsp :
        (region (es + BitVec.ofNat 64 (i * 32)) 32 ⋆ _) mx)
      obtain ⟨mS, _, _, _, hmS, _⟩ := sep_iff.mp (by fperm hm :
        (s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ _) m)
      have hDomEq : ∀ k, k ∈ mR ↔ k ∈ mS := fun k =>
        (region_mem_iff hmR k).trans (region_mem_iff (db_exprPsetSlot_to_region32 hmS) k).symm
      have hDisjS : mS.inter mRest = ∅ := by
        apply ExtHashMap.ext_getElem?; intro k
        rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_empty]
        refine ExtHashMap.getElem?_eq_none fun hk => ?_
        rw [ExtHashMap.mem_inter_iff] at hk
        have hkR : k ∈ mR.inter mRest := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨(hDomEq k).mpr hk.1, hk.2⟩
        rw [hdR] at hkR; exact ExtHashMap.not_mem_empty hkR
      have hIn := hFr q c hqc (mS.union mRest) (by
        have h0 := sep_iff.mpr ⟨mS, mRest, rfl, hDisjS, hmS, hmRest⟩; fperm h0)
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hIn
      rw [← huR, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      exact hIn.imp (hDomEq q).mpr id
    have hfit' : (i + 1 + rem.length) * 32 < 2 ^ 64 := by simp at hfit; omega
    have hlenEq : i + 1 + rem.length = i + (s :: rem).length := by simp; omega
    dsimp only [lkExprPsetClearExtLoop]
    refine ⟨⟨_, by fperm hm⟩, ?_⟩
    by_cases h1 : s.st = 1#64
    · rw [ite_eq_left h1]
      dsimp only [bagOfExprPsetSlots] at hInv; rw [ite_eq_left h1] at hInv
      have hInvA : v2HeapInv H (rcAdd1 (bagAdd (bagSingle s.b)
          (bagAdd (bagOfExprPsetSlots rem) rest)) s.a) :=
        v2HeapInv_weaken (fun q => by
          dsimp only [rcAdd1, bagAdd, bagSingle]; by_cases hq : q = s.a <;> simp [hq] <;> omega)
          hInv
      refine Or.inl (v2HeapInv_dec hFr hInvA (by fperm hm) fun _ H1 m1 hle1 _ hInv1 hm1 => ?_)
      have hInv1A : v2HeapInv H1 (rcAdd1 (bagAdd (bagOfExprPsetSlots rem) rest) s.b) :=
        v2HeapInv_weaken (fun q => by
          dsimp only [rcAdd1, bagAdd, bagSingle]; by_cases hq : q = s.b <;> simp [hq] <;> omega)
          hInv1
      refine ⟨⟨_, by fperm hm1⟩,
        Or.inl (v2HeapInv_dec hFr hInv1A hm1 fun _ H2 m2 hle2 _ hInv2 hm2 => ?_)⟩
      refine ⟨_, by fperm hm2, fun m3 hm3 => ?_⟩
      have hm3' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ region es ((i + 1) * 32) ⋆
          lkExprPsetSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 32)) rem ⋆ F) m3 := by
        have hm3m := hmergeStep (by fperm hm3 :
          (LkExprPsetSlot.empty.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ region es (i * 32) ⋆
           (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
            lkExprPsetSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 32)) rem ⋆ F)) m3)
        fperm hm3m
      have hle02 : LkHeapLeOn (HeapReach H (rcSupp rest)) H H2 :=
        lkHeapLeOn_reach_trans
          (hle1.anti (heapReach_mono_root fun q hq => by
            dsimp only [rcSupp, bagAdd] at hq ⊢; omega))
          (hle2.anti (heapReach_mono_root fun q hq => by
            dsimp only [rcSupp, bagAdd] at hq ⊢; omega))
      exact db_exprPsetClear_v2 (i + 1) rem H2 rest m3 K hfit' hFr' hInv2 hm3'
        fun H3 m4 hle23 hInv3 hm4 =>
          hK H3 m4 (lkHeapLeOn_reach_trans hle02 hle23) hInv3 (by rw [← hlenEq]; exact hm4)
    · rw [ite_eq_right h1]
      dsimp only [bagOfExprPsetSlots] at hInv; rw [ite_eq_right h1] at hInv
      have hm' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ region es ((i + 1) * 32) ⋆
          lkExprPsetSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 32)) rem ⋆ F) m := by
        have hm0 := hmergeStep (by fperm hm :
          (s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ region es (i * 32) ⋆
           (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
            lkExprPsetSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 32)) rem ⋆ F)) m)
        fperm hm0
      exact db_exprPsetClear_v2 (i + 1) rem H rest m K hfit' hFr' hInv hm'
        fun H3 m4 hle hInv3 hm4 => hK H3 m4 hle hInv3 (by rw [← hlenEq]; exact hm4)

private theorem db_exprMapMem_to_region24 {mp a b c : BitVec 64} {m : Mem 64}
    (h : lkExprMapMem mp a b c m) : region mp 24 m := by
  unfold lkExprMapMem at h
  have ha : array64 mp [a, b, c] m := by
    simp only [array64, BitVec.add_assoc, BitVec.reduceAdd, sep_emp]; fperm h
  simpa [sep_emp] using sf_array64_to_region (vs := [a, b, c]) (by simp) (R := emp)
    (by rw [sep_emp]; exact ha)

private theorem db_exprMapDestroy_v2 {rt mp : BitVec 64} {dM : LkDecodeExprMapData}
    {H : LkHeapMap} {ext : AllocMap} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hFr : LkExtFramed (if dM.es = 0#64 then ext else ext.erase dM.es)
      (region mp 24 ⋆ F))
    (hInv : v2HeapInv H (bagAdd dM.bag rest))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ dM.mem (H, ext) mp ⋆ F) m)
    (hQ : ∀ (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2HeapInv H' rest →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (if dM.es = 0#64 then ext else ext.erase dM.es) ⋆
       lkExprMapMem mp 0#64 0#64 0#64 ⋆ F) m' → Q () m') :
    lkCps lkExprMapDestroyExtSpec (rt, mp, ()) Q m := by
  have hFrMap : ∀ {es1 cap1 len1 : BitVec 64} {A : AllocMap},
      LkExtFramed A (region mp 24 ⋆ F) →
      LkExtFramed A (lkExprMapMem mp es1 cap1 len1 ⋆ F) := fun hF q c hqc mx hmx =>
    hF q c hqc mx (sep_mono (fun _ hx => db_exprMapMem_to_region24 hx) hmx)
  dsimp only [lkCps, lkExprMapDestroyExtSpec, lkExprMapClearExtSpec]
  by_cases hes : dM.es = 0#64
  · rw [ite_eq_left hes] at hFr hQ
    obtain ⟨mM, mR, hu, hd, hmM, hmR⟩ := sep_iff.mp (by fperm hm : (dM.mem (H, ext) mp ⋆ _) m)
    unfold LkDecodeExprMapData.mem at hmM; rw [ite_eq_left hes] at hmM
    rcases hmM with ⟨hnil, htok0, hmpMem⟩
    have hm' : (lkExprMapMem mp 0#64 dM.cap dM.len ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m := by
      have h0 := sep_iff.mpr ⟨mM, mR, hu, hd, hmpMem, hmR⟩; fperm h0
    have hbag0 : dM.bag = bagEmpty := by unfold LkDecodeExprMapData.bag; rw [hnil]; rfl
    rw [hbag0, bagAdd_empty_left] at hInv
    refine ⟨0#64, dM.cap, dM.len, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F, hm', ?_⟩
    rw [ite_eq_left rfl]; intro m1 hm1
    refine ⟨0#64, dM.cap, 0#64, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F, hm1, ?_⟩
    rw [ite_eq_left rfl]; intro m2 hm2
    exact hQ H m2 (LkHeapLeOn.refl _ H) hInv (by fperm hm2)
  · rw [ite_eq_right hes] at hFr hQ
    obtain ⟨mM, mR, hu, hd, hmM, hmR⟩ := sep_iff.mp (by fperm hm : (dM.mem (H, ext) mp ⋆ _) m)
    unfold LkDecodeExprMapData.mem at hmM; rw [ite_eq_right hes] at hmM
    cases htok : dM.tokEs with
    | none => rw [htok] at hmM; exact False.elim hmM
    | some cap =>
      rw [htok] at hmM
      rcases hmM with ⟨hslen, hfit24, ⟨hextEs, _, hszLe, hcap16, hfitCap⟩, hmpMem⟩
      have hm' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          region dM.es (0 * 24) ⋆ lkExprMapSlotsMem (dM.es + BitVec.ofNat 64 (0 * 24)) dM.slots ⋆
          (lkDecodeRawSlack dM.es (dM.cap.toNat * 24) cap ⋆
           lkExprMapMem mp dM.es dM.cap dM.len ⋆ F)) m := by
        have h0 := sep_iff.mpr ⟨mM, mR, hu, hd, hmpMem, hmR⟩
        simp only [Nat.zero_mul, region_zero, BitVec.add_zero]
        dsimp only [lkDecodeModel] at h0; fperm h0
      have hFrLoop : LkExtFramed ext (region dM.es (0 * 24) ⋆
          lkExprMapSlotsMem (dM.es + BitVec.ofNat 64 (0 * 24)) dM.slots ⋆
          (lkDecodeRawSlack dM.es (dM.cap.toNat * 24) cap ⋆
           lkExprMapMem mp dM.es dM.cap dM.len ⋆ F)) := by
        intro q c hqc mx hmx
        by_cases hqes : q = dM.es
        · subst hqes
          have hreg : (region dM.es cap ⋆ (lkExprMapMem mp dM.es dM.cap dM.len ⋆ F)) mx := by
            have h1 := sep_mono (P := lkExprMapSlotsMem dM.es dM.slots) (fun _ hs => by
              have go : ∀ (b : BitVec 64) (xs : List LkExprMapSlot) {m0 : Mem 64},
                  xs.length * 24 ≤ 2 ^ 64 → lkExprMapSlotsMem b xs m0 →
                  region b (xs.length * 24) m0 := by
                intro b xs; induction xs generalizing b with
                | nil => intro _ _ h; simpa [lkExprMapSlotsMem, region_zero] using h
                | cons x xs' ih =>
                  intro m0 hf h0; simp only [lkExprMapSlotsMem, List.length_cons] at h0 hf ⊢
                  have h1 := sep_mono (fun _ hx => db_exprMapSlot_to_region24 hx) h0
                  have h2 := sep_mono_r (fun _ hxs => ih (b + 24#64) (by omega) hxs) h1
                  have hmg := region_merge_eq (a := b) (n1 := 24) (n2 := xs'.length * 24)
                    (n := (xs'.length + 1) * 24) (by omega) hf
                  rwa [← hmg]
              have hr := go dM.es dM.slots (by omega) hs; rwa [hslen] at hr)
              (by simp only [Nat.zero_mul, region_zero, BitVec.add_zero] at hmx
                  fperm hmx)
            dsimp only [lkDecodeRawSlack] at h1
            have hmg := sf_region_merge (a := dM.es) (n₁ := dM.cap.toNat * 24)
              (n₂ := cap - dM.cap.toNat * 24) (by omega) (by fperm h1)
            rwa [show dM.cap.toNat * 24 + (cap - dM.cap.toNat * 24) = cap by omega] at hmg
          exact sep_mem_of_left hreg fun _ hr => region_mem_base (by omega) hr
        · exact sep_mem_of_left (by fperm hmx :
            ((lkExprMapMem mp dM.es dM.cap dM.len ⋆ F) ⋆ _) mx)
            fun _ hf => hFrMap hFr q c (by rw [AllocMap.erase_ne _ hqes]; exact hqc) _ hf
      refine ⟨dM.es, dM.cap, dM.len, _, by fperm hm', ?_⟩
      rw [ite_eq_right hes]
      refine ⟨dM.slots, hslen, hfit24,
        db_exprMapClear_v2 0 dM.slots H rest m _ (by omega) hFrLoop hInv hm'
          fun H1 m1 hle1 hInv1 hm1 => ?_⟩
      simp only [Nat.zero_add, hslen] at hm1
      refine ⟨dM.len, _, by unfold lkExprMapMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
      refine ⟨dM.es, dM.cap, 0#64, _, by unfold lkExprMapMem; fperm hm2, ?_⟩
      rw [ite_eq_right hes]
      have hregFull : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ region dM.es cap ⋆
          (lkExprMapMem mp dM.es dM.cap 0#64 ⋆ F)) m2 := by
        dsimp only [lkDecodeRawSlack] at hm2
        have hmg := sf_region_merge (a := dM.es) (n₁ := dM.cap.toNat * 24)
          (n₂ := cap - dM.cap.toNat * 24) (by omega)
          (by have hm2' : (region dM.es (dM.cap.toNat * 24) ⋆
                region (dM.es + BitVec.ofNat 64 (dM.cap.toNat * 24)) (cap - dM.cap.toNat * 24) ⋆
                (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
                 lkExprMapMem mp dM.es dM.cap 0#64 ⋆ F)) m2 := by
                unfold lkExprMapMem; fperm hm2
              exact hm2')
        rw [show dM.cap.toNat * 24 + (cap - dM.cap.toNat * 24) = cap by omega] at hmg
        fperm hmg
      exact lkTwoZoneExt_free_buf hes (by omega) hextEs (hFrMap hFr) hregFull fun m3 hm3 =>
        ⟨dM.es, dM.cap, 0#64, LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext.erase dM.es) ⋆ F,
          by fperm hm3, fun m4 hm4 => hQ H1 m4 hle1 hInv1 (by fperm hm4)⟩

private theorem db_exprPsetDestroy_v2 {rt sp : BitVec 64} {dS : LkDecodeExprPsetData}
    {H : LkHeapMap} {ext : AllocMap} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hFr : LkExtFramed (if dS.es = 0#64 then ext else ext.erase dS.es)
      (region sp 24 ⋆ F))
    (hInv : v2HeapInv H (bagAdd dS.bag rest))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ dS.mem (H, ext) sp ⋆ F) m)
    (hQ : ∀ (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2HeapInv H' rest →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (if dS.es = 0#64 then ext else ext.erase dS.es) ⋆
       lkExprPsetMem sp 0#64 0#64 0#64 ⋆ F) m' → Q () m') :
    lkCps lkExprPsetDestroyExtSpec (rt, sp, ()) Q m := by
  have hFrPset : ∀ {es1 cap1 len1 : BitVec 64} {A : AllocMap},
      LkExtFramed A (region sp 24 ⋆ F) →
      LkExtFramed A (lkExprPsetMem sp es1 cap1 len1 ⋆ F) := fun hF q c hqc mx hmx =>
    hF q c hqc mx (sep_mono (fun _ hx => db_exprMapMem_to_region24 hx) hmx)
  dsimp only [lkCps, lkExprPsetDestroyExtSpec, lkExprPsetClearExtSpec]
  by_cases hes : dS.es = 0#64
  · rw [ite_eq_left hes] at hFr hQ
    obtain ⟨mM, mR, hu, hd, hmM, hmR⟩ := sep_iff.mp (by fperm hm : (dS.mem (H, ext) sp ⋆ _) m)
    unfold LkDecodeExprPsetData.mem at hmM; rw [ite_eq_left hes] at hmM
    rcases hmM with ⟨hnil, htok0, hmpMem⟩
    have hm' : (lkExprPsetMem sp 0#64 dS.cap dS.len ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m := by
      have h0 := sep_iff.mpr ⟨mM, mR, hu, hd, hmpMem, hmR⟩; fperm h0
    have hbag0 : dS.bag = bagEmpty := by unfold LkDecodeExprPsetData.bag; rw [hnil]; rfl
    rw [hbag0, bagAdd_empty_left] at hInv
    refine ⟨0#64, dS.cap, dS.len, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F, hm', ?_⟩
    rw [ite_eq_left rfl]; intro m1 hm1
    refine ⟨0#64, dS.cap, 0#64, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F, hm1, ?_⟩
    rw [ite_eq_left rfl]; intro m2 hm2
    exact hQ H m2 (LkHeapLeOn.refl _ H) hInv (by fperm hm2)
  · rw [ite_eq_right hes] at hFr hQ
    obtain ⟨mM, mR, hu, hd, hmM, hmR⟩ := sep_iff.mp (by fperm hm : (dS.mem (H, ext) sp ⋆ _) m)
    unfold LkDecodeExprPsetData.mem at hmM; rw [ite_eq_right hes] at hmM
    cases htok : dS.tokEs with
    | none => rw [htok] at hmM; exact False.elim hmM
    | some cap =>
      rw [htok] at hmM
      rcases hmM with ⟨hslen, hfit32, ⟨hextEs, _, hszLe, hcap16, hfitCap⟩, hmpMem⟩
      have hm' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          region dS.es (0 * 32) ⋆ lkExprPsetSlotsMem (dS.es + BitVec.ofNat 64 (0 * 32)) dS.slots ⋆
          (lkDecodeRawSlack dS.es (dS.cap.toNat * 32) cap ⋆
           lkExprPsetMem sp dS.es dS.cap dS.len ⋆ F)) m := by
        have h0 := sep_iff.mpr ⟨mM, mR, hu, hd, hmpMem, hmR⟩
        simp only [Nat.zero_mul, region_zero, BitVec.add_zero]
        dsimp only [lkDecodeModel] at h0; fperm h0
      have hFrLoop : LkExtFramed ext (region dS.es (0 * 32) ⋆
          lkExprPsetSlotsMem (dS.es + BitVec.ofNat 64 (0 * 32)) dS.slots ⋆
          (lkDecodeRawSlack dS.es (dS.cap.toNat * 32) cap ⋆
           lkExprPsetMem sp dS.es dS.cap dS.len ⋆ F)) := by
        intro q c hqc mx hmx
        by_cases hqes : q = dS.es
        · subst hqes
          have hreg : (region dS.es cap ⋆ (lkExprPsetMem sp dS.es dS.cap dS.len ⋆ F)) mx := by
            have h1 := sep_mono (P := lkExprPsetSlotsMem dS.es dS.slots) (fun _ hs => by
              have go : ∀ (b : BitVec 64) (xs : List LkExprPsetSlot) {m0 : Mem 64},
                  xs.length * 32 ≤ 2 ^ 64 → lkExprPsetSlotsMem b xs m0 →
                  region b (xs.length * 32) m0 := by
                intro b xs; induction xs generalizing b with
                | nil => intro _ _ h; simpa [lkExprPsetSlotsMem, region_zero] using h
                | cons x xs' ih =>
                  intro m0 hf h0; simp only [lkExprPsetSlotsMem, List.length_cons] at h0 hf ⊢
                  have h1 := sep_mono (fun _ hx => db_exprPsetSlot_to_region32 hx) h0
                  have h2 := sep_mono_r (fun _ hxs => ih (b + 32#64) (by omega) hxs) h1
                  have hmg := region_merge_eq (a := b) (n1 := 32) (n2 := xs'.length * 32)
                    (n := (xs'.length + 1) * 32) (by omega) hf
                  rwa [← hmg]
              have hr := go dS.es dS.slots (by omega) hs; rwa [hslen] at hr)
              (by simp only [Nat.zero_mul, region_zero, BitVec.add_zero] at hmx
                  fperm hmx)
            dsimp only [lkDecodeRawSlack] at h1
            have hmg := sf_region_merge (a := dS.es) (n₁ := dS.cap.toNat * 32)
              (n₂ := cap - dS.cap.toNat * 32) (by omega) (by fperm h1)
            rwa [show dS.cap.toNat * 32 + (cap - dS.cap.toNat * 32) = cap by omega] at hmg
          exact sep_mem_of_left hreg fun _ hr => region_mem_base (by omega) hr
        · exact sep_mem_of_left (by fperm hmx :
            ((lkExprPsetMem sp dS.es dS.cap dS.len ⋆ F) ⋆ _) mx)
            fun _ hf => hFrPset hFr q c (by rw [AllocMap.erase_ne _ hqes]; exact hqc) _ hf
      refine ⟨dS.es, dS.cap, dS.len, _, by fperm hm', ?_⟩
      rw [ite_eq_right hes]
      refine ⟨dS.slots, hslen, hfit32,
        db_exprPsetClear_v2 0 dS.slots H rest m _ (by omega) hFrLoop hInv hm'
          fun H1 m1 hle1 hInv1 hm1 => ?_⟩
      simp only [Nat.zero_add, hslen] at hm1
      refine ⟨dS.len, _, by unfold lkExprPsetMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
      refine ⟨dS.es, dS.cap, 0#64, _, by unfold lkExprPsetMem; fperm hm2, ?_⟩
      rw [ite_eq_right hes]
      have hregFull : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ region dS.es cap ⋆
          (lkExprPsetMem sp dS.es dS.cap 0#64 ⋆ F)) m2 := by
        dsimp only [lkDecodeRawSlack] at hm2
        have hmg := sf_region_merge (a := dS.es) (n₁ := dS.cap.toNat * 32)
          (n₂ := cap - dS.cap.toNat * 32) (by omega)
          (by have hm2' : (region dS.es (dS.cap.toNat * 32) ⋆
                region (dS.es + BitVec.ofNat 64 (dS.cap.toNat * 32)) (cap - dS.cap.toNat * 32) ⋆
                (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
                 lkExprPsetMem sp dS.es dS.cap 0#64 ⋆ F)) m2 := by
                unfold lkExprPsetMem; fperm hm2
              exact hm2')
        rw [show dS.cap.toNat * 32 + (cap - dS.cap.toNat * 32) = cap by omega] at hmg
        fperm hmg
      exact lkTwoZoneExt_free_buf hes (by omega) hextEs (hFrPset hFr) hregFull fun m3 hm3 =>
        ⟨dS.es, dS.cap, 0#64, LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext.erase dS.es) ⋆ F,
          by fperm hm3, fun m4 hm4 => hQ H1 m4 hle1 hInv1 (by fperm hm4)⟩

private theorem db_envDestroySlots_v2 {rt : BitVec 64} {ext : AllocMap}
    {Keep F : Mem 64 → Prop}
    (hKeepOf : ∀ H' m', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Keep m')
    (hFr : LkExtFramed ext F) :
    ∀ (ss : List LkEnvSlot) (H : LkHeapMap) (rest : Bag) (m : Mem 64) (K : Mem 64 → Prop),
      v2HeapInv H (bagAdd (bagOfEnvSlots ss) rest) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m →
      (∀ (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
        v2HeapInv H' rest →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → K m') →
      lkEnvDestroySlotsExtSpec rt Keep ss m K
  | [], H, rest, m, K, hInv, hm, hK => by
    dsimp only [lkEnvDestroySlotsExtSpec, bagOfEnvSlots] at hInv ⊢
    rw [bagAdd_empty_left] at hInv
    exact ⟨hKeepOf H m hm, hK H m (LkHeapLeOn.refl _ H) hInv hm⟩
  | s :: ss, H, rest, m, K, hInv, hm, hK => by
    dsimp only [lkEnvDestroySlotsExtSpec]
    refine ⟨hKeepOf H m hm, ?_⟩
    by_cases h1 : (s.state &&& 3#64) = 1#64
    · rw [ite_eq_left h1]
      dsimp only [bagOfEnvSlots] at hInv; rw [ite_eq_left h1] at hInv
      have hInvA : v2HeapInv H (rcAdd1 (bagAdd (bagSingle s.cinfo)
          (bagAdd (bagOfEnvSlots ss) rest)) s.name) :=
        v2HeapInv_weaken (fun q => by
          dsimp only [rcAdd1, bagAdd, bagSingle]; by_cases hq : q = s.name <;> simp [hq] <;> omega)
          hInv
      refine Or.inl (v2HeapInv_dec hFr hInvA (by fperm hm) fun _ H1 m1 hle1 _ hInv1 hm1 => ?_)
      have hInv1A : v2HeapInv H1 (rcAdd1 (bagAdd (bagOfEnvSlots ss) rest) s.cinfo) :=
        v2HeapInv_weaken (fun q => by
          dsimp only [rcAdd1, bagAdd, bagSingle]; by_cases hq : q = s.cinfo <;> simp [hq] <;> omega)
          hInv1
      refine ⟨hKeepOf H1 m1 hm1,
        Or.inl (v2HeapInv_dec hFr hInv1A hm1 fun _ H2 m2 hle2 _ hInv2 hm2 => ?_)⟩
      have hle02 : LkHeapLeOn (HeapReach H (rcSupp rest)) H H2 :=
        lkHeapLeOn_reach_trans
          (hle1.anti (heapReach_mono_root fun q hq => by
            dsimp only [rcSupp, bagAdd] at hq ⊢; omega))
          (hle2.anti (heapReach_mono_root fun q hq => by
            dsimp only [rcSupp, bagAdd] at hq ⊢; omega))
      exact db_envDestroySlots_v2 hKeepOf hFr ss H2 rest m2 K hInv2 hm2
        fun H3 m3 hle23 hInv3 hm3 => hK H3 m3 (lkHeapLeOn_reach_trans hle02 hle23) hInv3 hm3
    · rw [ite_eq_right h1]
      dsimp only [bagOfEnvSlots] at hInv; rw [ite_eq_right h1] at hInv
      exact db_envDestroySlots_v2 hKeepOf hFr ss H rest m K hInv hm hK

private theorem db_mapMem_ext_preserve {HA HB : LkHeapMap} {ext1 ext2 : AllocMap}
    {mp : BitVec 64} {dM : LkDecodeExprMapData} {m : Mem 64}
    (hKeep : dM.es ≠ 0#64 → ∀ c, ext1 dM.es = some c → ext2 dM.es = some c)
    (hm : dM.mem (HA, ext1) mp m) : dM.mem (HB, ext2) mp m := by
  unfold LkDecodeExprMapData.mem at hm ⊢
  by_cases hes : dM.es = 0#64
  · rw [ite_eq_left hes] at hm ⊢; exact hm
  · rw [ite_eq_right hes] at hm ⊢
    cases htok : dM.tokEs with
    | none => rw [htok] at hm; exact False.elim hm
    | some cap =>
      rw [htok] at hm; rcases hm with ⟨h1, h2, ⟨h3, h4, h5, h6, h7⟩, h8⟩
      exact ⟨h1, h2, ⟨hKeep hes cap h3, h4, h5, h6, h7⟩, h8⟩

private theorem db_psetMem_ext_preserve {HA HB : LkHeapMap} {ext1 ext2 : AllocMap}
    {sp : BitVec 64} {dS : LkDecodeExprPsetData} {m : Mem 64}
    (hKeep : dS.es ≠ 0#64 → ∀ c, ext1 dS.es = some c → ext2 dS.es = some c)
    (hm : dS.mem (HA, ext1) sp m) : dS.mem (HB, ext2) sp m := by
  unfold LkDecodeExprPsetData.mem at hm ⊢
  by_cases hes : dS.es = 0#64
  · rw [ite_eq_left hes] at hm ⊢; exact hm
  · rw [ite_eq_right hes] at hm ⊢
    cases htok : dS.tokEs with
    | none => rw [htok] at hm; exact False.elim hm
    | some cap =>
      rw [htok] at hm; rcases hm with ⟨h1, h2, ⟨h3, h4, h5, h6, h7⟩, h8⟩
      exact ⟨h1, h2, ⟨hKeep hes cap h3, h4, h5, h6, h7⟩, h8⟩

private theorem db_mapMem_base_mem {H : LkHeapMap} {ext : AllocMap} {mp : BitVec 64}
    {dM : LkDecodeExprMapData} {m : Mem 64} (h : dM.mem (H, ext) mp m) (hne : dM.es ≠ 0#64) :
    dM.es ∈ m := by
  unfold LkDecodeExprMapData.mem at h; rw [ite_eq_right hne] at h
  cases htok : dM.tokEs with
  | none => rw [htok] at h; exact False.elim h
  | some cap =>
    rw [htok] at h; rcases h with ⟨hslen, hfit24, ⟨_, _, hszLe, hcap16, hfitCap⟩, hm⟩
    have hreg : (region dM.es cap ⋆ lkExprMapMem mp dM.es dM.cap dM.len) m := by
      have h1 := sep_mono (P := lkExprMapSlotsMem dM.es dM.slots) (fun _ hs => by
        have go : ∀ (b : BitVec 64) (xs : List LkExprMapSlot) {m0 : Mem 64},
            xs.length * 24 ≤ 2 ^ 64 → lkExprMapSlotsMem b xs m0 →
            region b (xs.length * 24) m0 := by
          intro b xs; induction xs generalizing b with
          | nil => intro _ _ h0; simpa [lkExprMapSlotsMem, region_zero] using h0
          | cons x xs' ih =>
            intro m0 hf h0; simp only [lkExprMapSlotsMem, List.length_cons] at h0 hf ⊢
            have h1 := sep_mono (fun _ hx => db_exprMapSlot_to_region24 hx) h0
            have h2 := sep_mono_r (fun _ hxs => ih (b + 24#64) (by omega) hxs) h1
            have hmg := region_merge_eq (a := b) (n1 := 24) (n2 := xs'.length * 24)
              (n := (xs'.length + 1) * 24) (by omega) hf
            rwa [← hmg]
        have hr := go dM.es dM.slots (by omega) hs; rwa [hslen] at hr) (by fperm hm)
      dsimp only [lkDecodeModel, lkDecodeRawSlack] at h1
      have hmg := sf_region_merge (a := dM.es) (n₁ := dM.cap.toNat * 24)
        (n₂ := cap - dM.cap.toNat * 24) (by omega) (by fperm h1)
      rwa [show dM.cap.toNat * 24 + (cap - dM.cap.toNat * 24) = cap by omega] at hmg
    exact sep_mem_of_left hreg fun _ hr => region_mem_base (by omega) hr

private theorem db_psetMem_base_mem {H : LkHeapMap} {ext : AllocMap} {sp : BitVec 64}
    {dS : LkDecodeExprPsetData} {m : Mem 64} (h : dS.mem (H, ext) sp m) (hne : dS.es ≠ 0#64) :
    dS.es ∈ m := by
  unfold LkDecodeExprPsetData.mem at h; rw [ite_eq_right hne] at h
  cases htok : dS.tokEs with
  | none => rw [htok] at h; exact False.elim h
  | some cap =>
    rw [htok] at h; rcases h with ⟨hslen, hfit32, ⟨_, _, hszLe, hcap16, hfitCap⟩, hm⟩
    have hreg : (region dS.es cap ⋆ lkExprPsetMem sp dS.es dS.cap dS.len) m := by
      have h1 := sep_mono (P := lkExprPsetSlotsMem dS.es dS.slots) (fun _ hs => by
        have go : ∀ (b : BitVec 64) (xs : List LkExprPsetSlot) {m0 : Mem 64},
            xs.length * 32 ≤ 2 ^ 64 → lkExprPsetSlotsMem b xs m0 →
            region b (xs.length * 32) m0 := by
          intro b xs; induction xs generalizing b with
          | nil => intro _ _ h0; simpa [lkExprPsetSlotsMem, region_zero] using h0
          | cons x xs' ih =>
            intro m0 hf h0; simp only [lkExprPsetSlotsMem, List.length_cons] at h0 hf ⊢
            have h1 := sep_mono (fun _ hx => db_exprPsetSlot_to_region32 hx) h0
            have h2 := sep_mono_r (fun _ hxs => ih (b + 32#64) (by omega) hxs) h1
            have hmg := region_merge_eq (a := b) (n1 := 32) (n2 := xs'.length * 32)
              (n := (xs'.length + 1) * 32) (by omega) hf
            rwa [← hmg]
        have hr := go dS.es dS.slots (by omega) hs; rwa [hslen] at hr) (by fperm hm)
      dsimp only [lkDecodeModel, lkDecodeRawSlack] at h1
      have hmg := sf_region_merge (a := dS.es) (n₁ := dS.cap.toNat * 32)
        (n₂ := cap - dS.cap.toNat * 32) (by omega) (by fperm h1)
      rwa [show dS.cap.toNat * 32 + (cap - dS.cap.toNat * 32) = cap by omega] at hmg
    exact sep_mem_of_left hreg fun _ hr => region_mem_base (by omega) hr

private theorem db_mapMem_to_hdrReg {H : LkHeapMap} {ext : AllocMap} {mp : BitVec 64}
    {dM : LkDecodeExprMapData} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (dM.mem (H, ext) mp ⋆ R) m) : ∃ R1, (region mp 24 ⋆ R1) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  unfold LkDecodeExprMapData.mem at h1
  by_cases hes : dM.es = 0#64
  · rw [ite_eq_left hes] at h1
    exact ⟨R, sep_iff.mpr ⟨m1, m2, hu, hd, db_exprMapMem_to_region24 h1.2.2, h2⟩⟩
  · rw [ite_eq_right hes] at h1
    cases htok : dM.tokEs with
    | none => rw [htok] at h1; exact False.elim h1
    | some cap =>
      rw [htok] at h1
      have hreg := sep_mono (fun _ hx => db_exprMapMem_to_region24 hx)
        (by fperm h1.2.2.2 : (lkExprMapMem mp dM.es dM.cap dM.len ⋆ _) m1)
      have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hreg, h2⟩; exact ⟨_, by fperm h0⟩

private theorem db_psetMem_to_hdrReg {H : LkHeapMap} {ext : AllocMap} {sp : BitVec 64}
    {dS : LkDecodeExprPsetData} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (dS.mem (H, ext) sp ⋆ R) m) : ∃ R1, (region sp 24 ⋆ R1) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  unfold LkDecodeExprPsetData.mem at h1
  by_cases hes : dS.es = 0#64
  · rw [ite_eq_left hes] at h1
    exact ⟨R, sep_iff.mpr ⟨m1, m2, hu, hd, db_exprMapMem_to_region24 h1.2.2, h2⟩⟩
  · rw [ite_eq_right hes] at h1
    cases htok : dS.tokEs with
    | none => rw [htok] at h1; exact False.elim h1
    | some cap =>
      rw [htok] at h1
      have hreg := sep_mono (fun _ hx => db_exprMapMem_to_region24 hx)
        (by fperm h1.2.2.2 : (lkExprPsetMem sp dS.es dS.cap dS.len ⋆ _) m1)
      have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hreg, h2⟩; exact ⟨_, by fperm h0⟩

private theorem db_tcHdr_merge_region216 {st rt pool env ngP ngI ev : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
      lkNameGenMem (st + 24#64) ngP ngI ⋆
      region (st + 40#64) 24 ⋆ region (st + 64#64) 24 ⋆ region (st + 88#64) 24 ⋆
      region (st + 112#64) 24 ⋆ region (st + 136#64) 24 ⋆ region (st + 160#64) 24 ⋆
      region (st + 184#64) 24 ⋆ cell64 (st + 208#64) ev ⋆ F) m) :
    (region st 216 ⋆ F) m := by
  unfold lkNameGenMem at h
  have h5 : (array64 st [rt, pool, env, ngP, ngI] ⋆
      (region (st + 40#64) 24 ⋆ region (st + 64#64) 24 ⋆ region (st + 88#64) 24 ⋆
       region (st + 112#64) 24 ⋆ region (st + 136#64) 24 ⋆ region (st + 160#64) 24 ⋆
       region (st + 184#64) 24 ⋆ cell64 (st + 208#64) ev ⋆ F)) m := by
    simp only [array64, BitVec.add_assoc, BitVec.reduceAdd, sep_emp] at h ⊢; fperm h
  have h40 := sf_array64_to_region (by simp) h5
  have h64 := sf_region_merge (a := st) (n₁ := 40) (n₂ := 24) (by decide) (by fperm h40)
  have h88 := sf_region_merge (a := st) (n₁ := 64) (n₂ := 24) (by decide) (by fperm h64)
  have h112 := sf_region_merge (a := st) (n₁ := 88) (n₂ := 24) (by decide) (by fperm h88)
  have h136 := sf_region_merge (a := st) (n₁ := 112) (n₂ := 24) (by decide) (by fperm h112)
  have h160 := sf_region_merge (a := st) (n₁ := 136) (n₂ := 24) (by decide) (by fperm h136)
  have h184 := sf_region_merge (a := st) (n₁ := 160) (n₂ := 24) (by decide) (by fperm h160)
  have h208 := sf_region_merge (a := st) (n₁ := 184) (n₂ := 24) (by decide) (by fperm h184)
  have hEv := sep_mono (P := cell64 (st + 208#64) ev) (fun _ hc => cell_to_region (b := 8) hc)
    (by fperm h208)
  have h216 := sf_region_merge (a := st) (n₁ := 208) (n₂ := 8) (by decide) (by fperm hEv)
  fperm h216

private theorem db_ext_erase_if_eq {ext : AllocMap} {p : BitVec 64}
    (h : p ≠ 0#64 → ext p = none) : (if p = 0#64 then ext else ext.erase p) = ext := by
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp]
  · rw [ite_eq_right hp]; funext q; by_cases hqp : q = p
    · subst hqp; rw [AllocMap.erase_self, h hp]
    · rw [AllocMap.erase_ne _ hqp]

/-! ## 1. Runtime Teardown (`lkTwoZoneExt_rt_destroy_frame` & `lkTwoZoneExt_freeAb_rtDestroy`) -/

public section

/-- Extracts `cell64 (rt + 1576#64) leaked` + `lkRtDestroySpec (rt, ())` directly from
`LkTwoZoneExtInv rt H LkPersistMap.empty ext`! -/
theorem lkTwoZoneExt_rt_destroy_frame {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ (leaked : BitVec 64) (Rl : Mem 64 → Prop),
      (cell64 (rt + 1576#64) leaked ⋆ Rl) m ∧
      lkRtDestroySpec (rt, ()) m (fun () m' => ∃ R5 : Mem 64 → Prop, (F ⋆ R5) m')
        (fun _ _ _ _ => False) := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  let Rtail := lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ F
  have hmAll : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ Rtail) m := by
    dsimp only [LkZoneCoreData.mem] at hmW; dsimp only [Rtail]; fperm hmW
  refine ⟨BitVec.ofNat 64 w.rm.liveObjs, _, by unfold lkRtMetaMem at hmAll; fperm hmAll, ?_⟩
  dsimp only [lkRtDestroySpec]
  by_cases hds0 : w.rm.delStack = 0#64
  · refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ Rtail, ?_⟩
    rw [ite_eq_left hds0]
    exact ⟨by fperm hmAll, fun m5 hm5 =>
      ⟨MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty,
       by dsimp only [Rtail] at hm5; fperm hm5⟩⟩
  · have hcapPos : 0 < w.rm.delCap := by
      cases hc : w.rm.delCap with
      | zero => exact absurd (w.cap0 hc).1 hds0
      | succ _ => omega
    obtain ⟨_, hlvDs, hleDs, hfitDs, hlenDs⟩ := w.capPos hcapPos
    unfold lkDelStackMem at hmAll; rw [ite_eq_right (by omega : w.rm.delCap ≠ 0)] at hmAll
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at hmAll hlenDs
    have ha := sep_mono (P := array64 w.rm.delStack w.dsRest) (fun _ ha => by
        have h := sf_array64_to_region (vs := w.dsRest) (m := _) (R := emp)
          (by rw [hlenDs]; omega) (by rw [sep_emp]; exact ha)
        rw [hlenDs, sep_emp] at h; exact h) (by fperm hmAll)
    have hmg := sf_region_merge (a := w.rm.delStack) (n₁ := w.rm.delCap * 8)
      (n₂ := w.dsCapBytes - w.rm.delCap * 8) (by omega) (m := m) (by framecalc using ha)
    rw [show w.rm.delCap * 8 + (w.dsCapBytes - w.rm.delCap * 8) = w.dsCapBytes by omega] at hmg
    refine ⟨w.regs, w.live, w.rm, Rtail, ?_⟩
    rw [ite_eq_right hds0]
    exact ⟨w.dsCapBytes, hlvDs, by fperm hmg, fun regs' m5 _ hm5 =>
      ⟨MultiHeapInv rt regs' (w.live.erase w.rm.delStack) ⋆
        lkRtMetaMem rt { w.rm with delStack := 0#64, delLen := 0, delCap := 0 } ⋆
        lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        LkPersistMem LkPersistMap.empty,
       by dsimp only [Rtail] at hm5; fperm hm5⟩⟩

/-- Frees the 88-byte arena buffer `ab` via `lkTwoZoneExt_free_buf` and tears down `slabPtr`
via `lkTwoZoneExt_rt_destroy_frame`! -/
theorem lkTwoZoneExt_freeAb_rtDestroy {slabPtr ab d0 d1 : BitVec 64} {abCap : Nat}
    {rc : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {F_keep R_drop : Mem 64 → Prop}
    {mX : Mem 64} {Q : Post [i64]}
    (habNe : ab ≠ 0#64) (h88 : 88 ≤ abCap) (hfit : ab.toNat + abCap < 2 ^ 64)
    (hextAb : ext ab = some abCap)
    (hFrAb : LkExtFramed (ext.erase ab) (F_keep ⋆ R_drop))
    (hmX : (LkTwoZoneExtInv slabPtr H LkPersistMap.empty ext ⋆ cell64 ab d0 ⋆
      cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
      lkDecodeRawSlack ab 88 abCap ⋆ R_drop ⋆ F_keep) mX)
    (hQ : ∀ (leaked : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop), (F_keep ⋆ Rh) m' →
      Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc.setWidth 64, ()) m') :
    lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mD =>
      ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mD ∧
        lkCps lkRtDestroySpec (slabPtr, ()) (fun () mE =>
          Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64
             then 13#64 else rc.setWidth 64, ()) mE) mD) mX := by
  have hreg88 := sep_mono (P' := region ab 88) (fun _ h => db_arenaBuf_to_region88 h)
    (by fperm hmX : ((cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32) ⋆
      (LkTwoZoneExtInv slabPtr H LkPersistMap.empty ext ⋆ lkDecodeRawSlack ab 88 abCap ⋆
       F_keep ⋆ R_drop)) mX)
  dsimp only [lkDecodeRawSlack] at hreg88
  have hregFull := sf_region_merge (a := ab) (n₁ := 88) (n₂ := abCap - 88) (by omega)
    (by fperm hreg88)
  rw [show 88 + (abCap - 88) = abCap by omega] at hregFull
  refine lkTwoZoneExt_free_buf habNe (by omega) hextAb hFrAb (by fperm hregFull) fun mD hmD => ?_
  obtain ⟨leaked, Rl, hmL, hDest⟩ := lkTwoZoneExt_rt_destroy_frame hmD
  exact ⟨leaked, Rl, hmL, lkRtDestroySpec_mono_d2 _ _ _ _ _ _ hDest fun () mE ⟨R5, hmE⟩ =>
    hQ leaked mE (R_drop ⋆ R5) (by fperm hmE)⟩

/-! ## 2. `lkTcStateInitExtSpec` Directly on `LkTwoZoneExtInv + v2HeapInv + LkMpzAllocClosedOn` -/

/-- Discharges `lkTcStateInitExtSpec (stRaw, rt, pool, envPtr, ())` directly over
`LkTwoZoneExtInv + v2HeapInv + LkMpzAllocClosedOn` (OOM-safe, returns `v2AlignTcInv`, preserves
`ext` unchanged, `v2HeapInv`, `LkMpzAllocClosedOn`, and `LkHeapLeOn`!). -/
theorem lkTwoZoneExt_tcStateInit {rt stRaw pool envPtr ver0 : BitVec 64}
    {H0 : LkHeapMap} {ext : AllocMap} {roots : Bag} {F : Mem 64 → Prop}
    {m0 : Mem 64} {Q : Post [i32]}
    (hstNe : stRaw ≠ 0#64)
    (hEnv : (envPtr = 0#64 ∧ ver0 = 0#64) ∨ ∃ F', F = (cell64 (envPtr + 40#64) ver0 ⋆ F'))
    (hFr0 : LkExtFramed ext (region stRaw 216 ⋆ F))
    (hInv0 : v2HeapInv H0 roots)
    (hCl0 : LkMpzAllocClosedOn H0 (rcSupp roots))
    (hm0 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ region stRaw 216 ⋆ F) m0)
    (hOom : ∀ (H' : LkHeapMap) (m1 : Mem 64),
      LkHeapLeOn (HeapReach H0 (rcSupp roots)) H0 H' →
      v2HeapInv H' roots →
      LkMpzAllocClosedOn H' (rcSupp roots) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ region stRaw 216 ⋆ F) m1 → Q (0#32, ()) m1)
    (hOk : ∀ (nm : BitVec 64) (H2 : LkHeapMap) (m1 : Mem 64),
      let td0 := LkDecodeTcStateData.init nm (lkTcEnvVerTag envPtr ver0)
      H0 ⊆_heap H2 →
      LkHeapLeOn (HeapReach H0 (rcSupp roots)) H0 H2 →
      LiveNameIn H2 nm lkKernelFreshName →
      v2AlignTcInv (H2, ext) stRaw envPtr td0 →
      v2HeapInv H2 (bagAdd td0.bag roots) →
      LkMpzAllocClosedOn H2 (rcSupp (bagAdd td0.bag roots)) →
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
       td0.mem (H2, ext) stRaw rt pool envPtr ⋆ F) m1 →
      Q (1#32, ()) m1) :
    lkTcStateInitExtSpec (stRaw, rt, pool, envPtr, ()) m0 Q (fun _ _ _ _ => False) := by
  have hAfterPre : ∀ m1 : Mem 64,
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
       lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver0) ⋆ F) m1 →
      lkCps lkNgenInitKernelFreshExtSpec (rt, stRaw + 24#64, ()) (fun (ok, ()) m2 =>
        Q (if ok = 0#32 then 0#32 else 1#32, ()) m2) m1 := by
    intro m1 hm1
    let stNoNg : Mem 64 → Prop :=
      cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
      lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
      lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆ lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
      lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver0)
    have hPreEq : lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver0) =
        (region (stRaw + 24#64) 16 ⋆ stNoNg) := by
      funext x; apply propext; unfold lkTcStateInitPreNgen; dsimp only [stNoNg]
      constructor <;> intro hx <;> fperm hx
    rw [hPreEq] at hm1
    have hFrPre : LkExtFramed ext (region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F) := by
      intro q c hqc mx hmx
      have hReg : (region stRaw 216 ⋆ F) mx := by
        obtain ⟨mNg, mRest, hu, hd, hNg, hRest⟩ := sep_iff.mp (by fperm hmx :
          (region (stRaw + 24#64) 16 ⋆ (stNoNg ⋆ F)) mx)
        have h16 := sf_region_split (a := stRaw + 24#64) (n₁ := 8) (n₂ := 8) (by decide)
          (R := emp) (by rw [sep_emp]; exact hNg)
        obtain ⟨a, ha⟩ := sep_ex_l.mp (sep_mono (P := region (stRaw + 24#64) 8)
          (fun _ hr => region_to_cell_bits (b := 8) hr) (by fperm h16))
        obtain ⟨b, hb⟩ := sep_ex_l.mp (sep_mono (P := region (stRaw + 24#64 + 8#64) 8)
          (fun _ hr => region_to_cell_bits (b := 8) hr) (by fperm ha))
        have hngM : lkNameGenMem (stRaw + 24#64) a b mNg := by
          change (cell64 (stRaw + 24#64 + 8#64) b ⋆ cell64 (stRaw + 24#64) a) mNg at hb
          unfold lkNameGenMem; fperm hb
        have h0 := sep_iff.mpr ⟨mNg, mRest, hu, hd, hngM, hRest⟩
        exact db_tcStateMem_to_region216 (st := stRaw) (m := mx) (R := F)
          (by unfold lkTcStateMem; dsimp only [stNoNg] at h0; fperm h0)
      exact hFr0 q c hqc mx hReg
    obtain ⟨mNg0, mRest0, hu0, hd0, hNg0, hRest0⟩ := sep_iff.mp (by fperm hm1 :
      (region (stRaw + 24#64) 16 ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ stNoNg ⋆ F)) m1)
    obtain ⟨regs0, live0, rm0, R0, hm0Flat, _, hRep0, hIns0⟩ :=
      lkTwoZoneExt_unpack_mh (F := stNoNg ⋆ F) (by fperm hRest0)
    have hm0Comb : (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
        region (stRaw + 24#64) 16 ⋆ R0) m1 := by
      have h0 := sep_iff.mpr ⟨mNg0, mRest0, hu0, hd0, hNg0, hm0Flat⟩; fperm h0
    refine ⟨regs0, live0, rm0, R0, hm0Comb,
      fun mOom _ hmOom => ?_, fun s m2 hs => ?_⟩
    · simp only [↓reduceIte]
      obtain ⟨mNgO, mRestO, huO, hdO, hNgO, hRestO⟩ := sep_iff.mp (by fperm hmOom :
        (lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆
          (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ R0)) mOom)
      have hTzOom := hRep0 regs0 mRestO ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hRestO
      have hCombO := sep_iff.mpr ⟨mNgO, mRestO, huO, hdO, hNgO, hTzOom⟩
      have hRegOom := db_tcStateMem_to_region216 (st := stRaw) (m := mOom)
        (R := LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ F)
        (by unfold lkTcStateMem; dsimp only [stNoNg] at hCombO; fperm hCombO)
      exact hOom H0 mOom (LkHeapLeOn.refl _ H0) hInv0 hCl0 (by fperm hRegOom)
    · rcases hs with ⟨regs1, cap1, hgeom1, hsNe, hsAl, hsNs, h46, hcap1, hlvNoneS, hm2⟩
      have hcap1Fit : cap1 ≤ 2 ^ 64 := by rw [hcap1]; decide
      obtain ⟨hSWf, hSCs, hSAtEq⟩ := db_strObj_atPtr (s := s) h46 hcap1Fit
      let sObj : LkHeapObj :=
        { hdr := lkStrHdr, cap := cap1, pay := .string 14 14 13 lkKernelFreshBytes }
      have hSMem : lkStringMemAt s (lkKernelFreshBytes.take 13) m2 := db_strMemAt (by fperm hm2)
      obtain ⟨mNg2, mRest2, hu2, hd2, hNg2, hRest2⟩ := sep_iff.mp (by fperm hm2 :
        (region (stRaw + 24#64) 16 ⋆
          (MultiHeapInv rt regs1 (live0.insert s cap1) ⋆
           lkRtMetaMem rt { rm0 with liveObjs := (BitVec.ofNat 64 rm0.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
           cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
           bytes (s + 32#64) lkKernelFreshBytes ⋆
           region (s + 46#64) (cap1 - 46) ⋆ R0)) m2)
      obtain ⟨hsFreshH, hTz1Rest⟩ := hIns0 s cap1 regs1 mRest2 lkStrHdr
        (.string 14 14 13 lkKernelFreshBytes) hgeom1 hsNe hsAl hsNs (by decide) hlvNoneS hSWf rfl
        (by
          have h1 : (MultiHeapInv rt regs1 (live0.insert s cap1) ⋆
              lkRtMetaMem rt { rm0 with liveObjs := (BitVec.ofNat 64 rm0.liveObjs + 1#64).toNat } ⋆
              sObj.atPtr s ⋆ R0) mRest2 := by
            rw [hSAtEq]; fperm hRest2
          dsimp only [sObj, LkHeapObj.atPtr] at h1; fperm h1)
      have hTz1 : (LkTwoZoneExtInv rt (H0.insert s sObj) LkPersistMap.empty ext ⋆
          region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F) m2 := by
        have h0 := sep_iff.mpr ⟨mNg2, mRest2, hu2, hd2, hNg2, hTz1Rest⟩; fperm h0
      have hInv1' := v2HeapInv_insert_fresh_steal (cs := []) (p := s) (eo := sObj)
        (by simpa [UnivAlgExprWpBase.rcAddList] using hInv0)
        hsNe hsNs hsFreshH rfl rfl (fun _ _ _ _ _ h => by cases h) hSCs
        (fun _ h => nomatch h)
        (fun e he => db_liveExpr_not_at_nonExpr (lkHeapMap_insert_self _ _ _)
          (Or.inl fun _ _ h => by cases h) he)
      obtain ⟨hLe01, hInv1⟩ := hInv1'
      let H1 := H0.insert s sObj
      obtain ⟨regs1b, live1b, rm1b, R1b, hm1bFlat, _, hRep1b, hIns1b⟩ :=
        lkTwoZoneExt_unpack_mh (F := region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ F) (by fperm hTz1)
      refine ⟨1723#64, lkKernelFreshBytes.take 13, regs1b, live1b, rm1b, R1b,
        by simp [lkNameHashAt, isTaggedScalar], hSMem, hm1bFlat,
        fun mOom _ hmOom => ?_, fun nm m3 hnm => ?_⟩
      · have hTzOom := hRep1b regs1b mOom ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hmOom
        have hInv1Sc : v2HeapInv H1 (rcAdd1 (rcAdd1 roots s) 1#64) :=
          v2HeapInv_add_scalar (s := 1#64) hInv1 (Or.inr (by decide))
        refine Or.inl (v2HeapInv_dec hFrPre hInv1Sc hTzOom fun _ H1a m2a hle1a _ hInv1a hm2a => ?_)
        refine Or.inl (v2HeapInv_dec hFrPre hInv1a hm2a fun _ H_oom m3a hle1b _ hInvOom hm3a => ?_)
        refine ⟨LkTwoZoneExtInv rt H_oom LkPersistMap.empty ext ⋆ stNoNg ⋆ F, by fperm hm3a, ?_⟩
        rw [ite_eq_left rfl]; intro m4 hm4; simp only [↓reduceIte]
        have hRegOom := db_tcStateMem_to_region216 (st := stRaw) (m := m4)
          (R := LkTwoZoneExtInv rt H_oom LkPersistMap.empty ext ⋆ F)
          (by unfold lkTcStateMem; dsimp only [stNoNg] at hm4; fperm hm4)
        have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp roots)) H0 H_oom :=
          lkHeapLeOn_reach_trans hLe01.to_on
            (lkHeapLeOn_reach_trans
              (hle1a.anti (heapReach_mono_root fun q hq => by
                dsimp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega))
              hle1b)
        exact hOom H_oom m4 hle02 hInvOom (lkMpzAllocClosedOn_mono hle02 hCl0) (by fperm hRegOom)
      · rcases hnm with ⟨regs2, cap2, hgeom2, hnmNe, hnmAl, hnmNs, h32, hcap2, hlvNoneNm, hm3⟩
        have hcap2Fit : cap2 ≤ 2 ^ 64 := by rw [hcap2]; decide
        let hashV := lkMixHash 1723#64 (lkHashStrBytes (lkKernelFreshBytes.take 13) 11#64)
        obtain ⟨hNWf, hNCs, hNAtEq⟩ := db_nmObj_atPtr (p := nm) (pre := 1#64) (s := s)
          (hash := hashV) h32 hcap2Fit
        let nmObj : LkHeapObj :=
          { hdr := lkMkCtorHdr 1 2 8, cap := cap2,
            pay := .ctor [1#64, s] (scalarToBytes i64 hashV) }
        obtain ⟨hnmFreshH1, hTz2⟩ := hIns1b nm cap2 regs2 m3 (lkMkCtorHdr 1 2 8)
          (.ctor [1#64, s] (scalarToBytes i64 hashV)) hgeom2 hnmNe hnmAl hnmNs (by decide)
          hlvNoneNm hNWf rfl (by
            have h1 : (MultiHeapInv rt regs2 (live1b.insert nm cap2) ⋆
                lkRtMetaMem rt { rm1b with
                  liveObjs := (BitVec.ofNat 64 rm1b.liveObjs + 1#64).toNat } ⋆
                nmObj.atPtr nm ⋆ R1b) m3 := by
              rw [hNAtEq]; fperm hm3
            dsimp only [nmObj, LkHeapObj.atPtr] at h1; fperm h1)
        have hInv1Sc : v2HeapInv H1 (UnivAlgExprWpBase.rcAddList roots [1#64, s]) := by
          have hSc := v2HeapInv_add_scalar (s := 1#64) hInv1 (Or.inr (by decide))
          refine v2HeapInv_weaken (fun q => ?_) hSc
          dsimp only [UnivAlgExprWpBase.rcAddList, rcAdd1]
          by_cases h1q : q = 1#64 <;> by_cases hsq : q = s <;> simp [h1q, hsq] <;> omega
        have hInv2' := v2HeapInv_insert_fresh_steal (cs := [1#64, s]) (p := nm) (eo := nmObj)
          hInv1Sc hnmNe hnmNs hnmFreshH1 rfl rfl (fun _ _ _ _ _ h => by cases h) hNCs
          (fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact Or.inr (Or.inl (by decide))
            · exact Or.inr (Or.inr ⟨sObj, lkHeapMap_insert_self _ _ _⟩))
          (fun e he => db_liveExpr_not_at_nonExpr (lkHeapMap_insert_self _ _ _)
            (Or.inr ⟨rfl, fun _ _ hp => by cases hp; rfl⟩) he)
        obtain ⟨hLe12, hInv2⟩ := hInv2'
        let H2 := H1.insert nm nmObj
        have hLe02 : H0 ⊆_heap H2 := hLe01.trans hLe12
        have hsnm : s ≠ nm := fun h => by
          subst h; change (H0.insert s sObj) s = none at hnmFreshH1
          rw [lkHeapMap_insert_self] at hnmFreshH1; cases hnmFreshH1
        have hHashEq : lkKernelFreshName.hash = hashV := rfl
        have hNmCtor : LkTwoZoneCtor H2 LkPersistMap.empty nm 1 [1#64, s]
            (scalarToBytes i64 lkKernelFreshName.hash) :=
          ⟨hnmNe, hnmNs, Or.inl ⟨nmObj, lkHeapMap_insert_self _ _ _, rfl, rfl, by rw [hHashEq]⟩⟩
        have hStrLive : LkStringRealizes H2 LkPersistMap.empty s
            (lkKernelFreshBytes.take 13) :=
          ⟨hsNe, hsNs, by decide, Or.inl ⟨sObj, 14, 14, 13, by
              dsimp only [H2, H1]
              rw [lkHeapMap_insert_ne _ hsnm, lkHeapMap_insert_self],
            rfl, rfl, rfl⟩⟩
        have hNmLive : LiveNameIn H2 nm lkKernelFreshName :=
          ⟨1#64, s, hNmCtor, rfl, hStrLive⟩
        have hAlign2 : v2AlignTcInv (H2, ext) stRaw envPtr
            (LkDecodeTcStateData.init nm (lkTcEnvVerTag envPtr ver0)) :=
          ⟨⟨hstNe, hnmNe, ⟨lkKernelFreshName, ⟨hnmNe, hNmLive⟩⟩,
            sfSafeExprMapInv_empty _, sfSafeExprMapInv_empty _, sfSafeExprMapInv_empty _,
            sfSafeExprMapInv_empty _, sfSafeExprMapInv_empty _,
            sfSafeExprPsetInv_empty _, sfSafeExprPsetInv_empty _⟩,
           show (0#64 : BitVec 64).toNat ≤ 0xFFFFFFFF by decide⟩
        have hsReach2 : HeapReach H2 (rcSupp (bagAdd (bagSingle nm) roots)) s :=
          TwoZoneReach.step (TwoZoneReach.root (by simp [rcSupp, bagAdd, bagSingle]; omega))
            (Or.inl ⟨1, [1#64, s], scalarToBytes i64 lkKernelFreshName.hash, hNmCtor,
              by simp⟩)
        have hCl2 := db_mpzClosed_insert_fresh2 hsFreshH hnmFreshH1 rfl rfl
          (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) hCl0 hsReach2
        have hBagEq :
          (LkDecodeTcStateData.init nm (lkTcEnvVerTag envPtr ver0)).bag = bagSingle nm :=
          LkDecodeTcStateData.init_bag nm (lkTcEnvVerTag envPtr ver0)
        have hInv2b : v2HeapInv H2
            (bagAdd (LkDecodeTcStateData.init nm (lkTcEnvVerTag envPtr ver0)).bag roots) := by
          rw [hBagEq]; refine v2HeapInv_weaken (fun q => ?_) hInv2
          dsimp only [bagAdd, bagSingle, rcAdd1]; by_cases hq : q = nm <;> simp [hq] <;> omega
        refine ⟨LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ stNoNg ⋆ F, by fperm hTz2, ?_⟩
        rw [ite_eq_right hnmNe]
        intro m4 hm4
        have hm4Pack : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
            (LkDecodeTcStateData.init nm (lkTcEnvVerTag envPtr ver0)).mem (H2, ext) stRaw rt pool
              envPtr ⋆ F) m4 := by
          have hTcM : (lkTcStateMem stRaw rt pool envPtr nm 0#64
              0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
              0#64 0#64 0#64 0#64 0#64 0#64 (lkTcEnvVerTag envPtr ver0) ⋆
              (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ F)) m4 := by
            unfold lkTcStateMem; dsimp only [stNoNg] at hm4; fperm hm4
          have h1 := sep_mono (fun _ h => LkDecodeTcStateData.init_mem (H2, ext) h) hTcM
          fperm h1
        simp only [show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
        exact hOk nm H2 m4 hLe02 hLe02.to_on hNmLive hAlign2 hInv2b (by rw [hBagEq]; exact hCl2)
          hm4Pack
  dsimp only [lkTcStateInitExtSpec]
  rcases hEnv with ⟨rfl, rfl⟩ | ⟨F', rfl⟩
  · refine ⟨0#64, LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ F,
      by simp only [↓reduceIte]; exact ⟨trivial, by fperm hm0⟩, fun m1 hm1 => ?_⟩
    simp only [↓reduceIte] at hm1
    exact hAfterPre m1 (by rw [lkTcEnvVerTag, ite_eq_left rfl]; fperm hm1)
  · by_cases he0 : envPtr = 0#64
    · subst he0
      refine ⟨0#64, LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
        cell64 (0#64 + 40#64) ver0 ⋆ F',
        by simp only [↓reduceIte]; exact ⟨trivial, by fperm hm0⟩, fun m1 hm1 => ?_⟩
      simp only [↓reduceIte] at hm1
      exact hAfterPre m1 (by rw [lkTcEnvVerTag, ite_eq_left rfl]; fperm hm1)
    · refine ⟨ver0, LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ F',
        by rw [ite_eq_right he0]; fperm hm0, fun m1 hm1 => ?_⟩
      rw [ite_eq_right he0] at hm1
      exact hAfterPre m1 (by fperm hm1)

/-! ## 3. `lkTcStateDestroyExtSpec` & `lkEnvDestroyExtSpec` on `LkTwoZoneExtInv + v2HeapInv` -/
end

private def db_tcHdr (stRaw rt pool envRaw ngP ngI envVer : BitVec 64) : Mem 64 → Prop :=
  cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
  lkNameGenMem (stRaw + 24#64) ngP ngI ⋆ cell64 (stRaw + 208#64) envVer

private theorem db_tc_stage_fr {stRaw rt pool envRaw ngP ngI envVer : BitVec 64}
    {extRest A : AllocMap} {P0 P1 P2 P3 P4 P5 P6 F : Mem 64 → Prop}
    (hFrRest : LkExtFramed extRest (region stRaw 216 ⋆ F))
    (hSplit : ∀ q c, A q = some c → extRest q = some c ∨
      (∀ mX, P0 mX → q ∈ mX) ∨ (∀ mX, P1 mX → q ∈ mX) ∨ (∀ mX, P2 mX → q ∈ mX) ∨
      (∀ mX, P3 mX → q ∈ mX) ∨ (∀ mX, P4 mX → q ∈ mX) ∨ (∀ mX, P5 mX → q ∈ mX) ∨
      (∀ mX, P6 mX → q ∈ mX))
    (hR0 : ∀ mX, P0 mX → ∃ R', (region (stRaw + 40#64) 24 ⋆ R') mX)
    (hR1 : ∀ mX, P1 mX → ∃ R', (region (stRaw + 64#64) 24 ⋆ R') mX)
    (hR2 : ∀ mX, P2 mX → ∃ R', (region (stRaw + 88#64) 24 ⋆ R') mX)
    (hR3 : ∀ mX, P3 mX → ∃ R', (region (stRaw + 112#64) 24 ⋆ R') mX)
    (hR4 : ∀ mX, P4 mX → ∃ R', (region (stRaw + 136#64) 24 ⋆ R') mX)
    (hR5 : ∀ mX, P5 mX → ∃ R', (region (stRaw + 160#64) 24 ⋆ R') mX)
    (hR6 : ∀ mX, P6 mX → ∃ R', (region (stRaw + 184#64) 24 ⋆ R') mX) :
    LkExtFramed A (db_tcHdr stRaw rt pool envRaw ngP ngI envVer ⋆
      P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ F) := by
  intro q c hqc mx hmx
  rcases hSplit q c hqc with hRest | h0 | h1 | h2 | h3 | h4 | h5 | h6
  · have hSub : ∀ {a b c : Mem 64}, a.union b = c → ∀ x, x ∈ a → x ∈ c := fun hu _ hx => by
      rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hx
    have hSep : ∀ {m1 m2 m' m1' m2' : Mem 64} {P' Q' : Mem 64 → Prop},
        m1.union m2 = m' → m1.inter m2 = ∅ →
        (∀ k, k ∈ m1' → k ∈ m1) → (∀ k, k ∈ m2' → k ∈ m2) → P' m1' → Q' m2' →
        (P' ⋆ Q') (m1'.union m2') ∧ ∀ k, k ∈ m1'.union m2' → k ∈ m' := by
      intro m1 m2 m' m1' m2' P' Q' hu hd h1' h2' hp hq
      have hd' : m1'.inter m2' = ∅ := by
        apply ExtHashMap.ext_getElem?; intro k
        rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_empty]
        refine ExtHashMap.getElem?_eq_none fun hk => ?_
        rw [ExtHashMap.mem_inter_iff] at hk
        have : k ∈ m1.inter m2 := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1' k hk.1, h2' k hk.2⟩
        rw [hd] at this; exact ExtHashMap.not_mem_empty this
      refine ⟨sep_iff.mpr ⟨_, _, rfl, hd', hp, hq⟩, fun k hk => ?_⟩
      rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
      exact hk.imp (h1' k) (h2' k)
    obtain ⟨mT6, mF', hu7, hd7, hT6, hF'⟩ := sep_iff.mp hmx
    obtain ⟨mT5, hm6', hu6, hd6, hT5, h6'⟩ := sep_iff.mp hT6
    obtain ⟨mT4, hm5', hu5, hd5, hT4, h5'⟩ := sep_iff.mp hT5
    obtain ⟨mT3, hm4', hu4, hd4, hT3, h4'⟩ := sep_iff.mp hT4
    obtain ⟨mT2, hm3', hu3, hd3, hT2, h3'⟩ := sep_iff.mp hT3
    obtain ⟨mT1, hm2', hu2, hd2, hT1, h2'⟩ := sep_iff.mp hT2
    obtain ⟨mT0, hm1', hu1, hd1, hT0, h1'⟩ := sep_iff.mp hT1
    obtain ⟨mH, hm0', hu0, hd0, hH, h0'⟩ := sep_iff.mp hT0
    obtain ⟨_, hr0⟩ := hR0 _ h0'; obtain ⟨a0, _, hua0, _, ha0, _⟩ := sep_iff.mp hr0
    obtain ⟨_, hr1⟩ := hR1 _ h1'; obtain ⟨a1, _, hua1, _, ha1, _⟩ := sep_iff.mp hr1
    obtain ⟨_, hr2⟩ := hR2 _ h2'; obtain ⟨a2, _, hua2, _, ha2, _⟩ := sep_iff.mp hr2
    obtain ⟨_, hr3⟩ := hR3 _ h3'; obtain ⟨a3, _, hua3, _, ha3, _⟩ := sep_iff.mp hr3
    obtain ⟨_, hr4⟩ := hR4 _ h4'; obtain ⟨a4, _, hua4, _, ha4, _⟩ := sep_iff.mp hr4
    obtain ⟨_, hr5⟩ := hR5 _ h5'; obtain ⟨a5, _, hua5, _, ha5, _⟩ := sep_iff.mp hr5
    obtain ⟨_, hr6⟩ := hR6 _ h6'; obtain ⟨a6, _, hua6, _, ha6, _⟩ := sep_iff.mp hr6
    obtain ⟨s0, hs0⟩ := hSep hu0 hd0 (fun _ h => h) (hSub hua0) hH ha0
    obtain ⟨s1, hs1⟩ := hSep hu1 hd1 hs0 (hSub hua1) s0 ha1
    obtain ⟨s2, hs2⟩ := hSep hu2 hd2 hs1 (hSub hua2) s1 ha2
    obtain ⟨s3, hs3⟩ := hSep hu3 hd3 hs2 (hSub hua3) s2 ha3
    obtain ⟨s4, hs4⟩ := hSep hu4 hd4 hs3 (hSub hua4) s3 ha4
    obtain ⟨s5, hs5⟩ := hSep hu5 hd5 hs4 (hSub hua5) s4 ha5
    obtain ⟨s6, hs6⟩ := hSep hu6 hd6 hs5 (hSub hua6) s5 ha6
    obtain ⟨sAll, hsAll⟩ := hSep hu7 hd7 hs6 (fun _ h => h) s6 hF'
    exact hsAll q (hFrRest q c hRest _
      (db_tcHdr_merge_region216 (by unfold db_tcHdr at sAll; fperm sAll)))
  · exact sep_mem_of_left (by fperm hmx : (P0 ⋆ _) mx) h0
  · exact sep_mem_of_left (by fperm hmx : (P1 ⋆ _) mx) h1
  · exact sep_mem_of_left (by fperm hmx : (P2 ⋆ _) mx) h2
  · exact sep_mem_of_left (by fperm hmx : (P3 ⋆ _) mx) h3
  · exact sep_mem_of_left (by fperm hmx : (P4 ⋆ _) mx) h4
  · exact sep_mem_of_left (by fperm hmx : (P5 ⋆ _) mx) h5
  · exact sep_mem_of_left (by fperm hmx : (P6 ⋆ _) mx) h6

private theorem db_tc_cacheBufs_in {td : LkDecodeTcStateData} {q : BitVec 64} {c : Nat}
    (hq : v2TcCacheBufs td q = some c) :
    (td.c0.es ≠ 0#64 ∧ q = td.c0.es) ∨ (td.c1.es ≠ 0#64 ∧ q = td.c1.es) ∨
    (td.c2.es ≠ 0#64 ∧ q = td.c2.es) ∨ (td.c3.es ≠ 0#64 ∧ q = td.c3.es) ∨
    (td.c4.es ≠ 0#64 ∧ q = td.c4.es) ∨ (td.s0.es ≠ 0#64 ∧ q = td.s0.es) ∨
    (td.s1.es ≠ 0#64 ∧ q = td.s1.es) := by
  unfold v2TcCacheBufs at hq
  have hstep : ∀ (p : BitVec 64) (tok : Option Nat) (am : AllocMap),
      (if p = 0#64 then am else match tok with | some v => AllocMap.insert am p v | none => am)
        q = some c →
      (p ≠ 0#64 ∧ q = p) ∨ am q = some c := fun p tok am h => by
    by_cases hp : p = 0#64
    · rw [ite_eq_left hp] at h; exact Or.inr h
    · rw [ite_eq_right hp] at h; cases tok with
      | none => dsimp only at h; exact Or.inr h
      | some v =>
        dsimp only at h
        by_cases hqp : q = p
        · exact Or.inl ⟨hp, hqp⟩
        · rw [AllocMap.insert_ne _ hqp] at h; exact Or.inr h
  rcases hstep _ _ _ hq with h | h; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  rcases hstep _ _ _ h with h | h; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  rcases hstep _ _ _ h with h | h; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  rcases hstep _ _ _ h with h | h; · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  rcases hstep _ _ _ h with h | h; · exact Or.inr (Or.inr (Or.inl h))
  rcases hstep _ _ _ h with h | h; · exact Or.inr (Or.inl h)
  rcases hstep _ _ _ h with h | h; · exact Or.inl h
  simp [AllocMap.empty] at h

private theorem db_tc_cacheBufs_er7 {td : LkDecodeTcStateData} {ext extRest : AllocMap}
    (hExtEq : ext = allocMapUnion (v2TcCacheBufs td) extRest)
    (hDisj : ∀ p, v2TcCacheBufs td p = none ∨ extRest p = none)
    (hTokSome : (td.c0.es ≠ 0#64 → td.c0.tokEs.isSome = true) ∧
      (td.c1.es ≠ 0#64 → td.c1.tokEs.isSome = true) ∧
      (td.c2.es ≠ 0#64 → td.c2.tokEs.isSome = true) ∧
      (td.c3.es ≠ 0#64 → td.c3.tokEs.isSome = true) ∧
      (td.c4.es ≠ 0#64 → td.c4.tokEs.isSome = true) ∧
      (td.s0.es ≠ 0#64 → td.s0.tokEs.isSome = true) ∧
      (td.s1.es ≠ 0#64 → td.s1.tokEs.isSome = true)) :
    let e1 := if td.c0.es = 0#64 then ext else ext.erase td.c0.es
    let e2 := if td.c1.es = 0#64 then e1 else e1.erase td.c1.es
    let e3 := if td.c2.es = 0#64 then e2 else e2.erase td.c2.es
    let e4 := if td.c3.es = 0#64 then e3 else e3.erase td.c3.es
    let e5 := if td.c4.es = 0#64 then e4 else e4.erase td.c4.es
    let e6 := if td.s0.es = 0#64 then e5 else e5.erase td.s0.es
    (if td.s1.es = 0#64 then e6 else e6.erase td.s1.es) = extRest := by
  have hBufsNe : ∀ p,
      ((td.c0.es ≠ 0#64 ∧ p = td.c0.es) ∨ (td.c1.es ≠ 0#64 ∧ p = td.c1.es) ∨
       (td.c2.es ≠ 0#64 ∧ p = td.c2.es) ∨ (td.c3.es ≠ 0#64 ∧ p = td.c3.es) ∨
       (td.c4.es ≠ 0#64 ∧ p = td.c4.es) ∨ (td.s0.es ≠ 0#64 ∧ p = td.s0.es) ∨
       (td.s1.es ≠ 0#64 ∧ p = td.s1.es)) → extRest p = none := fun p hp => by
    have hsome : v2TcCacheBufs td p ≠ none := by
      unfold v2TcCacheBufs
      have hins : ∀ (x : BitVec 64) (tok : Option Nat) (am : AllocMap),
          ((x ≠ 0#64 ∧ p = x ∧ tok.isSome = true) ∨ am p ≠ none) →
          (if x = 0#64 then am else match tok with | some v => AllocMap.insert am x v | none => am)
            p ≠ none := fun x tok am h => by
        by_cases hx : x = 0#64
        · rw [ite_eq_left hx]
          rcases h with ⟨hn, _, _⟩ | h
          · exact absurd hx hn
          · exact h
        · rw [ite_eq_right hx]; cases tok with
          | none =>
            dsimp only
            rcases h with ⟨_, _, ht⟩ | h
            · simp at ht
            · exact h
          | some v =>
            dsimp only
            by_cases hpx : p = x
            · subst hpx; simp [AllocMap.insert_self]
            · rw [AllocMap.insert_ne _ hpx]; rcases h with ⟨_, heq, _⟩ | h
              · exact absurd heq hpx
              · exact h
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hins _ _ _ (Or.inr (hins _ _ _ (Or.inr (hins _ _ _ (Or.inr (hins _ _ _ (Or.inr
          (hins _ _ _ (Or.inr (hins _ _ _ (Or.inr (hins _ _ _ (Or.inl ⟨h1, h2,
            hTokSome.1 h1⟩)))))))))))))
      · exact hins _ _ _ (Or.inr (hins _ _ _ (Or.inr (hins _ _ _ (Or.inr (hins _ _ _ (Or.inr
          (hins _ _ _ (Or.inr (hins _ _ _ (Or.inl ⟨h1, h2, hTokSome.2.1 h1⟩)))))))))))
      · exact hins _ _ _ (Or.inr (hins _ _ _ (Or.inr (hins _ _ _ (Or.inr (hins _ _ _ (Or.inr
          (hins _ _ _ (Or.inl ⟨h1, h2, hTokSome.2.2.1 h1⟩)))))))))
      · exact hins _ _ _ (Or.inr (hins _ _ _ (Or.inr (hins _ _ _ (Or.inr
          (hins _ _ _ (Or.inl ⟨h1, h2, hTokSome.2.2.2.1 h1⟩)))))))
      · exact hins _ _ _ (Or.inr (hins _ _ _ (Or.inr (hins _ _ _ (Or.inl ⟨h1, h2,
          hTokSome.2.2.2.2.1 h1⟩)))))
      · exact hins _ _ _ (Or.inr (hins _ _ _ (Or.inl ⟨h1, h2, hTokSome.2.2.2.2.2.1 h1⟩)))
      · exact hins _ _ _ (Or.inl ⟨h1, h2, hTokSome.2.2.2.2.2.2 h1⟩)
    exact (hDisj p).resolve_left hsome
  funext q
  have hEr : ∀ (p : BitVec 64) (am : AllocMap),
      (if p = 0#64 then am else am.erase p) q = if p ≠ 0#64 ∧ q = p then none else am q := by
    intro p am; by_cases hp : p = 0#64
    · simp [hp]
    · rw [ite_eq_right hp]; by_cases hqp : q = p <;> simp [hp, hqp, AllocMap.erase]
  simp only [hEr]
  by_cases h1 : td.s1.es ≠ 0#64 ∧ q = td.s1.es
  · rw [ite_eq_left h1]
    exact (hBufsNe q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))))).symm
  rw [ite_eq_right h1]
  by_cases h2 : td.s0.es ≠ 0#64 ∧ q = td.s0.es
  · rw [ite_eq_left h2]
    exact (hBufsNe q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))))).symm
  rw [ite_eq_right h2]
  by_cases h3 : td.c4.es ≠ 0#64 ∧ q = td.c4.es
  · rw [ite_eq_left h3]
    exact (hBufsNe q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))).symm
  rw [ite_eq_right h3]
  by_cases h4 : td.c3.es ≠ 0#64 ∧ q = td.c3.es
  · rw [ite_eq_left h4]
    exact (hBufsNe q (Or.inr (Or.inr (Or.inr (Or.inl h4))))).symm
  rw [ite_eq_right h4]
  by_cases h5 : td.c2.es ≠ 0#64 ∧ q = td.c2.es
  · rw [ite_eq_left h5]
    exact (hBufsNe q (Or.inr (Or.inr (Or.inl h5)))).symm
  rw [ite_eq_right h5]
  by_cases h6 : td.c1.es ≠ 0#64 ∧ q = td.c1.es
  · rw [ite_eq_left h6]
    exact (hBufsNe q (Or.inr (Or.inl h6))).symm
  rw [ite_eq_right h6]
  by_cases h7 : td.c0.es ≠ 0#64 ∧ q = td.c0.es
  · rw [ite_eq_left h7]
    exact (hBufsNe q (Or.inl h7)).symm
  rw [ite_eq_right h7]
  rw [hExtEq]; unfold allocMapUnion
  cases hv : v2TcCacheBufs td q with
  | none => rfl
  | some c =>
    rcases db_tc_cacheBufs_in hv with hc | hc | hc | hc | hc | hc | hc
    · exact absurd hc h7
    · exact absurd hc h6
    · exact absurd hc h5
    · exact absurd hc h4
    · exact absurd hc h3
    · exact absurd hc h2
    · exact absurd hc h1

private theorem db_er_check {p : BitVec 64} {am : AllocMap} {q : BitVec 64} {c : Nat}
    (h : (if p = 0#64 then am else am.erase p) q = some c) :
    ¬ (p ≠ 0#64 ∧ q = p) ∧ am q = some c := by
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h; exact ⟨fun hx => hx.1 hp, h⟩
  · rw [ite_eq_right hp] at h; by_cases hqp : q = p
    · subst hqp; rw [AllocMap.erase_self] at h; cases h
    · rw [AllocMap.erase_ne _ hqp] at h; exact ⟨fun hx => hqp hx.2, h⟩

private theorem db_kStep {es p : BitVec 64} {am : AllocMap}
    (hne : es ≠ 0#64 → p ≠ 0#64 → es ≠ p) (hp : p ≠ 0#64) {c : Nat}
    (h : am p = some c) : (if es = 0#64 then am else am.erase es) p = some c := by
  by_cases h0 : es = 0#64
  · rw [ite_eq_left h0]; exact h
  · rw [ite_eq_right h0, AllocMap.erase_ne _ (Ne.symm (hne h0 hp))]; exact h

private theorem db_tc_mapReg {H' : LkHeapMap} {ext' : AllocMap} {dM : LkDecodeExprMapData}
    {p : BitVec 64} (mx : Mem 64) (h : dM.mem (H', ext') p mx) :
    ∃ R', (region p 24 ⋆ R') mx := db_mapMem_to_hdrReg (R := emp) (by rw [sep_emp]; exact h)

private theorem db_tc_psetReg {H' : LkHeapMap} {ext' : AllocMap} {dS : LkDecodeExprPsetData}
    {p : BitVec 64} (mx : Mem 64) (h : dS.mem (H', ext') p mx) :
    ∃ R', (region p 24 ⋆ R') mx := db_psetMem_to_hdrReg (R := emp) (by rw [sep_emp]; exact h)

private theorem db_tc_zeroReg {p : BitVec 64} (mx : Mem 64) (h : lkExprMapMem p 0#64 0#64 0#64 mx) :
    ∃ R', (region p 24 ⋆ R') mx := ⟨emp, by rw [sep_emp]; exact db_exprMapMem_to_region24 h⟩

private theorem db_tc_zeroPReg {p : BitVec 64} (mx : Mem 64)
    (h : lkExprPsetMem p 0#64 0#64 0#64 mx) :
    ∃ R', (region p 24 ⋆ R') mx := ⟨emp, by rw [sep_emp]; exact db_exprMapMem_to_region24 h⟩

private theorem db_tc_regSelf {p : BitVec 64} (mx : Mem 64) (h : region p 24 mx) :
    ∃ R', (region p 24 ⋆ R') mx := ⟨emp, by rw [sep_emp]; exact h⟩

public section

/-- Discharges `lkTcStateDestroyExtSpec (stRaw, ())` for ANY populated `v2AlignTcInv` directly
over `LkTwoZoneExtInv + v2HeapInv`! -/
theorem lkTwoZoneExt_tcStateDestroy {rt stRaw pool envRaw : BitVec 64}
    {H0 : LkHeapMap} {ext extRest : AllocMap} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {m0 : Mem 64} {Q : Post []}
    (hExtEq : ext = allocMapUnion (v2TcCacheBufs td) extRest)
    (hDisj : ∀ p, v2TcCacheBufs td p = none ∨ extRest p = none)
    (hFrRest : LkExtFramed extRest (region stRaw 216 ⋆ F))
    (hInv0 : v2HeapInv H0 (bagAdd td.bag rest))
    (hm0 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      td.mem (H0, ext) stRaw rt pool envRaw ⋆ F) m0)
    (hQ : ∀ (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H' →
      v2HeapInv H' rest →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty extRest ⋆ region stRaw 216 ⋆ F) m' →
      Q () m') :
    lkTcStateDestroyExtSpec (stRaw, ()) m0 Q (fun _ _ _ _ => False) := by
  let Hdr (ngP ngI : BitVec 64) := db_tcHdr stRaw rt pool envRaw ngP ngI td.envVer
  let e1 := if td.c0.es = 0#64 then ext else ext.erase td.c0.es
  let e2 := if td.c1.es = 0#64 then e1 else e1.erase td.c1.es
  let e3 := if td.c2.es = 0#64 then e2 else e2.erase td.c2.es
  let e4 := if td.c3.es = 0#64 then e3 else e3.erase td.c3.es
  let e5 := if td.c4.es = 0#64 then e4 else e4.erase td.c4.es
  let e6 := if td.s0.es = 0#64 then e5 else e5.erase td.s0.es
  let e7 := if td.s1.es = 0#64 then e6 else e6.erase td.s1.es
  have hUnf0 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ Hdr td.ngPfx td.ngIdx ⋆
      td.c0.mem (H0, ext) (stRaw + 40#64) ⋆ td.c1.mem (H0, ext) (stRaw + 64#64) ⋆
      td.c2.mem (H0, ext) (stRaw + 88#64) ⋆ td.c3.mem (H0, ext) (stRaw + 112#64) ⋆
      td.c4.mem (H0, ext) (stRaw + 136#64) ⋆ td.s0.mem (H0, ext) (stRaw + 160#64) ⋆
      td.s1.mem (H0, ext) (stRaw + 184#64) ⋆ F) m0 := by
    unfold LkDecodeTcStateData.mem at hm0; dsimp only [Hdr, db_tcHdr]; fperm hm0
  have hTokSome : (td.c0.es ≠ 0#64 → td.c0.tokEs.isSome = true) ∧
      (td.c1.es ≠ 0#64 → td.c1.tokEs.isSome = true) ∧
      (td.c2.es ≠ 0#64 → td.c2.tokEs.isSome = true) ∧
      (td.c3.es ≠ 0#64 → td.c3.tokEs.isSome = true) ∧
      (td.c4.es ≠ 0#64 → td.c4.tokEs.isSome = true) ∧
      (td.s0.es ≠ 0#64 → td.s0.tokEs.isSome = true) ∧
      (td.s1.es ≠ 0#64 → td.s1.tokEs.isSome = true) := by
    have hM : ∀ {dM : LkDecodeExprMapData} {p : BitVec 64} {R : Mem 64 → Prop},
        (dM.mem (H0, ext) p ⋆ R) m0 → dM.es ≠ 0#64 → dM.tokEs.isSome = true :=
          fun {dM _ _} hm hne => by
      obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hm
      unfold LkDecodeExprMapData.mem at h1; rw [ite_eq_right hne] at h1
      cases ht : dM.tokEs with | none => rw [ht] at h1; exact False.elim h1 | some _ => rfl
    have hS : ∀ {dS : LkDecodeExprPsetData} {p : BitVec 64} {R : Mem 64 → Prop},
        (dS.mem (H0, ext) p ⋆ R) m0 → dS.es ≠ 0#64 → dS.tokEs.isSome = true :=
          fun {dS _ _} hm hne => by
      obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hm
      unfold LkDecodeExprPsetData.mem at h1; rw [ite_eq_right hne] at h1
      cases ht : dS.tokEs with | none => rw [ht] at h1; exact False.elim h1 | some _ => rfl
    exact ⟨hM (by fperm hUnf0), hM (by fperm hUnf0), hM (by fperm hUnf0), hM (by fperm hUnf0),
      hM (by fperm hUnf0), hS (by fperm hUnf0), hS (by fperm hUnf0)⟩
  have hE7Eq : e7 = extRest := db_tc_cacheBufs_er7 hExtEq hDisj hTokSome
  have hNeMM : ∀ {a b : LkDecodeExprMapData} {pa pb : BitVec 64} {R : Mem 64 → Prop},
      (a.mem (H0, ext) pa ⋆ b.mem (H0, ext) pb ⋆ R) m0 →
      a.es ≠ 0#64 → b.es ≠ 0#64 → a.es ≠ b.es := fun {a b pa pb R} hm ha hb =>
    sep_disjoint_mem_ne (by fperm hm : (a.mem (H0, ext) pa ⋆ (b.mem (H0, ext) pb ⋆ R)) m0)
      (fun _ h => db_mapMem_base_mem h ha)
      (fun _ h => sep_mem_of_left h fun _ h' => db_mapMem_base_mem h' hb)
  have hNeMS : ∀ {a : LkDecodeExprMapData} {b : LkDecodeExprPsetData} {pa pb : BitVec 64}
      {R : Mem 64 → Prop},
      (a.mem (H0, ext) pa ⋆ b.mem (H0, ext) pb ⋆ R) m0 →
      a.es ≠ 0#64 → b.es ≠ 0#64 → a.es ≠ b.es := fun {a b pa pb R} hm ha hb =>
    sep_disjoint_mem_ne (by fperm hm : (a.mem (H0, ext) pa ⋆ (b.mem (H0, ext) pb ⋆ R)) m0)
      (fun _ h => db_mapMem_base_mem h ha)
      (fun _ h => sep_mem_of_left h fun _ h' => db_psetMem_base_mem h' hb)
  have hNeSS : ∀ {a b : LkDecodeExprPsetData} {pa pb : BitVec 64} {R : Mem 64 → Prop},
      (a.mem (H0, ext) pa ⋆ b.mem (H0, ext) pb ⋆ R) m0 →
      a.es ≠ 0#64 → b.es ≠ 0#64 → a.es ≠ b.es := fun {a b pa pb R} hm ha hb =>
    sep_disjoint_mem_ne (by fperm hm : (a.mem (H0, ext) pa ⋆ (b.mem (H0, ext) pb ⋆ R)) m0)
      (fun _ h => db_psetMem_base_mem h ha)
      (fun _ h => sep_mem_of_left h fun _ h' => db_psetMem_base_mem h' hb)
  have h01 := hNeMM (a := td.c0) (b := td.c1) (pa := stRaw + 40#64) (pb :=
    stRaw + 64#64) (by fperm hUnf0)
  have h02 := hNeMM (a := td.c0) (b := td.c2) (pa := stRaw + 40#64) (pb :=
    stRaw + 88#64) (by fperm hUnf0)
  have h12 := hNeMM (a := td.c1) (b := td.c2) (pa := stRaw + 64#64) (pb :=
    stRaw + 88#64) (by fperm hUnf0)
  have h03 := hNeMM (a := td.c0) (b := td.c3) (pa := stRaw + 40#64) (pb :=
    stRaw + 112#64) (by fperm hUnf0)
  have h13 := hNeMM (a := td.c1) (b := td.c3) (pa := stRaw + 64#64) (pb :=
    stRaw + 112#64) (by fperm hUnf0)
  have h23 := hNeMM (a := td.c2) (b := td.c3) (pa := stRaw + 88#64) (pb :=
    stRaw + 112#64) (by fperm hUnf0)
  have h04 := hNeMM (a := td.c0) (b := td.c4) (pa := stRaw + 40#64) (pb :=
    stRaw + 136#64) (by fperm hUnf0)
  have h14 := hNeMM (a := td.c1) (b := td.c4) (pa := stRaw + 64#64) (pb :=
    stRaw + 136#64) (by fperm hUnf0)
  have h24 := hNeMM (a := td.c2) (b := td.c4) (pa := stRaw + 88#64) (pb :=
    stRaw + 136#64) (by fperm hUnf0)
  have h34 := hNeMM (a := td.c3) (b := td.c4) (pa := stRaw + 112#64) (pb :=
    stRaw + 136#64) (by fperm hUnf0)
  have h05 := hNeMS (a := td.c0) (b := td.s0) (pa := stRaw + 40#64) (pb :=
    stRaw + 160#64) (by fperm hUnf0)
  have h15 := hNeMS (a := td.c1) (b := td.s0) (pa := stRaw + 64#64) (pb :=
    stRaw + 160#64) (by fperm hUnf0)
  have h25 := hNeMS (a := td.c2) (b := td.s0) (pa := stRaw + 88#64) (pb :=
    stRaw + 160#64) (by fperm hUnf0)
  have h35 := hNeMS (a := td.c3) (b := td.s0) (pa := stRaw + 112#64) (pb :=
    stRaw + 160#64) (by fperm hUnf0)
  have h45 := hNeMS (a := td.c4) (b := td.s0) (pa := stRaw + 136#64) (pb :=
    stRaw + 160#64) (by fperm hUnf0)
  have h06 := hNeMS (a := td.c0) (b := td.s1) (pa := stRaw + 40#64) (pb :=
    stRaw + 184#64) (by fperm hUnf0)
  have h16 := hNeMS (a := td.c1) (b := td.s1) (pa := stRaw + 64#64) (pb :=
    stRaw + 184#64) (by fperm hUnf0)
  have h26 := hNeMS (a := td.c2) (b := td.s1) (pa := stRaw + 88#64) (pb :=
    stRaw + 184#64) (by fperm hUnf0)
  have h36 := hNeMS (a := td.c3) (b := td.s1) (pa := stRaw + 112#64) (pb :=
    stRaw + 184#64) (by fperm hUnf0)
  have h46 := hNeMS (a := td.c4) (b := td.s1) (pa := stRaw + 136#64) (pb :=
    stRaw + 184#64) (by fperm hUnf0)
  have h56 := hNeSS (a := td.s0) (b := td.s1) (pa := stRaw + 160#64) (pb :=
    stRaw + 184#64) (by fperm hUnf0)
  let b6 := bagAdd td.s1.bag rest; let b5 := bagAdd td.s0.bag b6
  let b4 := bagAdd td.c4.bag b5; let b3 := bagAdd td.c3.bag b4
  let b2 := bagAdd td.c2.bag b3; let b1 := bagAdd td.c1.bag b2
  let b0 := bagAdd td.c0.bag b1
  have hInvNg : v2HeapInv H0 (rcAdd1 b0 td.ngPfx) :=
    v2HeapInv_weaken (fun q => by
      dsimp only [b0, b1, b2, b3, b4, b5, b6, LkDecodeTcStateData.bag, rcAdd1, bagAdd, bagSingle]
      by_cases hq : q = td.ngPfx <;> simp [hq] <;> omega) hInv0
  dsimp only [lkTcStateDestroyExtSpec, lkTcStateDestroyGenSpec, lkNgenDestroyExtSpec, lkCps]
  refine ⟨rt, _, by dsimp only [Hdr, db_tcHdr] at hUnf0; fperm hUnf0,
    td.ngPfx, td.ngIdx, _, by dsimp only [Hdr, db_tcHdr] at hUnf0; fperm hUnf0, fun m1 hm1 => ?_⟩
  have hFr0 : LkExtFramed ext (Hdr 1#64 0#64 ⋆ td.c0.mem (H0, ext) (stRaw + 40#64) ⋆
      td.c1.mem (H0, ext) (stRaw + 64#64) ⋆ td.c2.mem (H0, ext) (stRaw + 88#64) ⋆
      td.c3.mem (H0, ext) (stRaw + 112#64) ⋆ td.c4.mem (H0, ext) (stRaw + 136#64) ⋆
      td.s0.mem (H0, ext) (stRaw + 160#64) ⋆ td.s1.mem (H0, ext) (stRaw + 184#64) ⋆ F) := by
    refine db_tc_stage_fr hFrRest (fun q c hqc => ?_) db_tc_mapReg db_tc_mapReg db_tc_mapReg
      db_tc_mapReg db_tc_mapReg db_tc_psetReg db_tc_psetReg
    rw [hExtEq] at hqc; unfold allocMapUnion at hqc
    cases hv : v2TcCacheBufs td q with
    | none => rw [hv] at hqc; exact Or.inl hqc
    | some cv =>
      rcases db_tc_cacheBufs_in hv with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
        ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact Or.inr (Or.inl fun _ hm => db_mapMem_base_mem hm h)
      · exact Or.inr (Or.inr (Or.inl fun _ hm => db_mapMem_base_mem hm h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl fun _ hm => db_mapMem_base_mem hm h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun _ hm => db_mapMem_base_mem hm h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun _ hm =>
          db_mapMem_base_mem hm h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun _ hm =>
          db_psetMem_base_mem hm h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun _ hm =>
          db_psetMem_base_mem hm h))))))
  refine Or.inl (v2HeapInv_dec hFr0 hInvNg
    (by dsimp only [Hdr, db_tcHdr]; fperm hm1) fun _ H1 m2 hle01 _ hInv1 hm2 => ?_)
  -- Stage 0 (`c0`)
  have hm2a : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ td.c0.mem (H1, ext) (stRaw + 40#64) ⋆
      (Hdr 1#64 0#64 ⋆ td.c1.mem (H0, ext) (stRaw + 64#64) ⋆ td.c2.mem (H0, ext) (stRaw + 88#64) ⋆
       td.c3.mem (H0, ext) (stRaw + 112#64) ⋆ td.c4.mem (H0, ext) (stRaw + 136#64) ⋆
       td.s0.mem (H0, ext) (stRaw + 160#64) ⋆ td.s1.mem (H0, ext) (stRaw + 184#64) ⋆ F)) m2 := by
    have t0 := sep_mono (P := td.c0.mem (H0, ext) (stRaw + 40#64))
      (fun _ h => db_mapMem_ext_preserve (HB := H1) (fun _ _ h' => h') h) (by fperm hm2)
    fperm t0
  have hFr1 : LkExtFramed e1 (region (stRaw + 40#64) 24 ⋆
      (Hdr 1#64 0#64 ⋆ td.c1.mem (H0, ext) (stRaw + 64#64) ⋆ td.c2.mem (H0, ext) (stRaw + 88#64) ⋆
       td.c3.mem (H0, ext) (stRaw + 112#64) ⋆ td.c4.mem (H0, ext) (stRaw + 136#64) ⋆
       td.s0.mem (H0, ext) (stRaw + 160#64) ⋆ td.s1.mem (H0, ext) (stRaw + 184#64) ⋆ F)) :=
    fun q c hqc mx hmx => db_tc_stage_fr hFrRest (fun q' c' hq' => by
      obtain ⟨hN0, hq0⟩ := db_er_check hq'; rw [hExtEq] at hq0; unfold allocMapUnion at hq0
      cases hv : v2TcCacheBufs td q' with
      | none => rw [hv] at hq0; exact Or.inl hq0
      | some cv =>
        rcases db_tc_cacheBufs_in hv with hc | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
          ⟨h, rfl⟩ | ⟨h, rfl⟩
        · exact absurd hc hN0
        · exact Or.inr (Or.inr (Or.inl fun _ hm => db_mapMem_base_mem hm h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl fun _ hm => db_mapMem_base_mem hm h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun _ hm => db_mapMem_base_mem hm h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun _ hm =>
            db_mapMem_base_mem hm h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun _ hm =>
            db_psetMem_base_mem hm h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun _ hm =>
            db_psetMem_base_mem hm h)))))))
      db_tc_regSelf db_tc_mapReg db_tc_mapReg db_tc_mapReg db_tc_mapReg db_tc_psetReg db_tc_psetReg
      q c hqc mx (by fperm hmx)
  refine db_exprMapDestroy_v2 hFr1 hInv1 hm2a fun H2 m3 hle12 hInv2 hm3 => ?_
  -- Stage 1 (`c1`)
  have hm3a : (LkTwoZoneExtInv rt H2 LkPersistMap.empty e1 ⋆ td.c1.mem (H2, e1) (stRaw + 64#64) ⋆
      (Hdr 1#64 0#64 ⋆ lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
       td.c2.mem (H0, ext) (stRaw + 88#64) ⋆ td.c3.mem (H0, ext) (stRaw + 112#64) ⋆
       td.c4.mem (H0, ext) (stRaw + 136#64) ⋆ td.s0.mem (H0, ext) (stRaw + 160#64) ⋆
       td.s1.mem (H0, ext) (stRaw + 184#64) ⋆ F)) m3 := by
    have t1 := sep_mono (P := td.c1.mem (H0, ext) (stRaw + 64#64))
      (fun _ h => db_mapMem_ext_preserve (HB := H2) (fun hp c hc => db_kStep h01 hp hc) h)
      (by fperm hm3)
    fperm t1
  have hFr2 : LkExtFramed e2 (region (stRaw + 64#64) 24 ⋆
      (Hdr 1#64 0#64 ⋆ lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
       td.c2.mem (H0, ext) (stRaw + 88#64) ⋆ td.c3.mem (H0, ext) (stRaw + 112#64) ⋆
       td.c4.mem (H0, ext) (stRaw + 136#64) ⋆ td.s0.mem (H0, ext) (stRaw + 160#64) ⋆
       td.s1.mem (H0, ext) (stRaw + 184#64) ⋆ F)) :=
    fun q c hqc mx hmx => db_tc_stage_fr hFrRest (fun q' c' hq' => by
      obtain ⟨hN1, hq1⟩ := db_er_check hq'; obtain ⟨hN0, hq0⟩ := db_er_check hq1
      rw [hExtEq] at hq0; unfold allocMapUnion at hq0
      cases hv : v2TcCacheBufs td q' with
      | none => rw [hv] at hq0; exact Or.inl hq0
      | some cv =>
        rcases db_tc_cacheBufs_in hv with hc | hc | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
          ⟨h, rfl⟩ | ⟨h, rfl⟩
        · exact absurd hc hN0
        · exact absurd hc hN1
        · exact Or.inr (Or.inr (Or.inr (Or.inl fun _ hm => db_mapMem_base_mem hm h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun _ hm => db_mapMem_base_mem hm h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun _ hm =>
            db_mapMem_base_mem hm h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun _ hm =>
            db_psetMem_base_mem hm h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun _ hm =>
            db_psetMem_base_mem hm h)))))))
      db_tc_zeroReg db_tc_regSelf db_tc_mapReg db_tc_mapReg db_tc_mapReg db_tc_psetReg db_tc_psetReg
      q c hqc mx (by fperm hmx)
  refine db_exprMapDestroy_v2 hFr2 hInv2 hm3a fun H3 m4 hle23 hInv3 hm4 => ?_
  -- Stage 2 (`c2`)
  have hm4a : (LkTwoZoneExtInv rt H3 LkPersistMap.empty e2 ⋆ td.c2.mem (H3, e2) (stRaw + 88#64) ⋆
      (Hdr 1#64 0#64 ⋆ lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆ td.c3.mem (H0, ext) (stRaw + 112#64) ⋆
       td.c4.mem (H0, ext) (stRaw + 136#64) ⋆ td.s0.mem (H0, ext) (stRaw + 160#64) ⋆
       td.s1.mem (H0, ext) (stRaw + 184#64) ⋆ F)) m4 := by
    have t2 := sep_mono (P := td.c2.mem (H0, ext) (stRaw + 88#64))
      (fun _ h => db_mapMem_ext_preserve (HB := H3) (fun hp c hc =>
        db_kStep h12 hp (db_kStep h02 hp hc)) h)
      (by fperm hm4)
    fperm t2
  have hFr3 : LkExtFramed e3 (region (stRaw + 88#64) 24 ⋆
      (Hdr 1#64 0#64 ⋆ lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆ td.c3.mem (H0, ext) (stRaw + 112#64) ⋆
       td.c4.mem (H0, ext) (stRaw + 136#64) ⋆ td.s0.mem (H0, ext) (stRaw + 160#64) ⋆
       td.s1.mem (H0, ext) (stRaw + 184#64) ⋆ F)) :=
    fun q c hqc mx hmx => db_tc_stage_fr hFrRest (fun q' c' hq' => by
      obtain ⟨hN2, hq2⟩ := db_er_check hq'; obtain ⟨hN1, hq1⟩ := db_er_check hq2
      obtain ⟨hN0, hq0⟩ := db_er_check hq1; rw [hExtEq] at hq0; unfold allocMapUnion at hq0
      cases hv : v2TcCacheBufs td q' with
      | none => rw [hv] at hq0; exact Or.inl hq0
      | some cv =>
        rcases db_tc_cacheBufs_in hv with hc | hc | hc | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
        · exact absurd hc hN0
        · exact absurd hc hN1
        · exact absurd hc hN2
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun _ hm => db_mapMem_base_mem hm h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun _ hm =>
            db_mapMem_base_mem hm h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun _ hm =>
            db_psetMem_base_mem hm h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun _ hm =>
            db_psetMem_base_mem hm h)))))))
      db_tc_zeroReg db_tc_zeroReg db_tc_regSelf db_tc_mapReg db_tc_mapReg db_tc_psetReg
        db_tc_psetReg
      q c hqc mx (by fperm hmx)
  refine db_exprMapDestroy_v2 hFr3 hInv3 hm4a fun H4 m5 hle34 hInv4 hm5 => ?_
  -- Stage 3 (`c3`)
  have hm5a : (LkTwoZoneExtInv rt H4 LkPersistMap.empty e3 ⋆ td.c3.mem (H4, e3) (stRaw + 112#64) ⋆
      (Hdr 1#64 0#64 ⋆ lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
       td.c4.mem (H0, ext) (stRaw + 136#64) ⋆ td.s0.mem (H0, ext) (stRaw + 160#64) ⋆
       td.s1.mem (H0, ext) (stRaw + 184#64) ⋆ F)) m5 := by
    have t3 := sep_mono (P := td.c3.mem (H0, ext) (stRaw + 112#64))
      (fun _ h => db_mapMem_ext_preserve (HB := H4) (fun hp c hc =>
        db_kStep h23 hp (db_kStep h13 hp (db_kStep h03 hp hc))) h)
      (by fperm hm5)
    fperm t3
  have hFr4 : LkExtFramed e4 (region (stRaw + 112#64) 24 ⋆
      (Hdr 1#64 0#64 ⋆ lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
       td.c4.mem (H0, ext) (stRaw + 136#64) ⋆ td.s0.mem (H0, ext) (stRaw + 160#64) ⋆
       td.s1.mem (H0, ext) (stRaw + 184#64) ⋆ F)) :=
    fun q c hqc mx hmx => db_tc_stage_fr hFrRest (fun q' c' hq' => by
      obtain ⟨hN3, hq3⟩ := db_er_check hq'; obtain ⟨hN2, hq2⟩ := db_er_check hq3
      obtain ⟨hN1, hq1⟩ := db_er_check hq2; obtain ⟨hN0, hq0⟩ := db_er_check hq1
      rw [hExtEq] at hq0; unfold allocMapUnion at hq0
      cases hv : v2TcCacheBufs td q' with
      | none => rw [hv] at hq0; exact Or.inl hq0
      | some cv =>
        rcases db_tc_cacheBufs_in hv with hc | hc | hc | hc | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
        · exact absurd hc hN0
        · exact absurd hc hN1
        · exact absurd hc hN2
        · exact absurd hc hN3
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun _ hm =>
            db_mapMem_base_mem hm h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun _ hm =>
            db_psetMem_base_mem hm h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun _ hm =>
            db_psetMem_base_mem hm h)))))))
      db_tc_zeroReg db_tc_zeroReg db_tc_zeroReg db_tc_regSelf db_tc_mapReg db_tc_psetReg
        db_tc_psetReg
      q c hqc mx (by fperm hmx)
  refine db_exprMapDestroy_v2 hFr4 hInv4 hm5a fun H5 m6 hle45 hInv5 hm6 => ?_
  -- Stage 4 (`c4`)
  have hm6a : (LkTwoZoneExtInv rt H5 LkPersistMap.empty e4 ⋆ td.c4.mem (H5, e4) (stRaw + 136#64) ⋆
      (Hdr 1#64 0#64 ⋆ lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆ td.s0.mem (H0, ext) (stRaw + 160#64) ⋆
       td.s1.mem (H0, ext) (stRaw + 184#64) ⋆ F)) m6 := by
    have t4 := sep_mono (P := td.c4.mem (H0, ext) (stRaw + 136#64))
      (fun _ h => db_mapMem_ext_preserve (HB := H5) (fun hp c hc =>
        db_kStep h34 hp (db_kStep h24 hp (db_kStep h14 hp (db_kStep h04 hp hc)))) h)
      (by fperm hm6)
    fperm t4
  have hFr5 : LkExtFramed e5 (region (stRaw + 136#64) 24 ⋆
      (Hdr 1#64 0#64 ⋆ lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆ td.s0.mem (H0, ext) (stRaw + 160#64) ⋆
       td.s1.mem (H0, ext) (stRaw + 184#64) ⋆ F)) :=
    fun q c hqc mx hmx => db_tc_stage_fr hFrRest (fun q' c' hq' => by
      obtain ⟨hN4, hq4⟩ := db_er_check hq'; obtain ⟨hN3, hq3⟩ := db_er_check hq4
      obtain ⟨hN2, hq2⟩ := db_er_check hq3; obtain ⟨hN1, hq1⟩ := db_er_check hq2
      obtain ⟨hN0, hq0⟩ := db_er_check hq1; rw [hExtEq] at hq0; unfold allocMapUnion at hq0
      cases hv : v2TcCacheBufs td q' with
      | none => rw [hv] at hq0; exact Or.inl hq0
      | some cv =>
        rcases db_tc_cacheBufs_in hv with hc | hc | hc | hc | hc | ⟨h, rfl⟩ | ⟨h, rfl⟩
        · exact absurd hc hN0
        · exact absurd hc hN1
        · exact absurd hc hN2
        · exact absurd hc hN3
        · exact absurd hc hN4
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun _ hm =>
            db_psetMem_base_mem hm h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun _ hm =>
            db_psetMem_base_mem hm h)))))))
      db_tc_zeroReg db_tc_zeroReg db_tc_zeroReg db_tc_zeroReg db_tc_regSelf db_tc_psetReg
        db_tc_psetReg
      q c hqc mx (by fperm hmx)
  refine db_exprMapDestroy_v2 hFr5 hInv5 hm6a fun H6 m7 hle56 hInv6 hm7 => ?_
  -- Stage 5 (`s0`)
  have hm7a : (LkTwoZoneExtInv rt H6 LkPersistMap.empty e5 ⋆ td.s0.mem (H6, e5) (stRaw + 160#64) ⋆
      (Hdr 1#64 0#64 ⋆ lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
       td.s1.mem (H0, ext) (stRaw + 184#64) ⋆ F)) m7 := by
    have t5 := sep_mono (P := td.s0.mem (H0, ext) (stRaw + 160#64))
      (fun _ h => db_psetMem_ext_preserve (HB := H6) (fun hp c hc =>
        db_kStep h45 hp (db_kStep h35 hp (db_kStep h25 hp (db_kStep h15 hp
          (db_kStep h05 hp hc))))) h)
      (by fperm hm7)
    fperm t5
  have hFr6 : LkExtFramed e6 (region (stRaw + 160#64) 24 ⋆
      (Hdr 1#64 0#64 ⋆ lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
       td.s1.mem (H0, ext) (stRaw + 184#64) ⋆ F)) :=
    fun q c hqc mx hmx => db_tc_stage_fr hFrRest (fun q' c' hq' => by
      obtain ⟨hN5, hq5⟩ := db_er_check hq'; obtain ⟨hN4, hq4⟩ := db_er_check hq5
      obtain ⟨hN3, hq3⟩ := db_er_check hq4; obtain ⟨hN2, hq2⟩ := db_er_check hq3
      obtain ⟨hN1, hq1⟩ := db_er_check hq2; obtain ⟨hN0, hq0⟩ := db_er_check hq1
      rw [hExtEq] at hq0; unfold allocMapUnion at hq0
      cases hv : v2TcCacheBufs td q' with
      | none => rw [hv] at hq0; exact Or.inl hq0
      | some cv =>
        rcases db_tc_cacheBufs_in hv with hc | hc | hc | hc | hc | hc | ⟨h, rfl⟩
        · exact absurd hc hN0
        · exact absurd hc hN1
        · exact absurd hc hN2
        · exact absurd hc hN3
        · exact absurd hc hN4
        · exact absurd hc hN5
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun _ hm =>
            db_psetMem_base_mem hm h)))))))
      db_tc_zeroReg db_tc_zeroReg db_tc_zeroReg db_tc_zeroReg db_tc_zeroReg db_tc_regSelf
        db_tc_psetReg
      q c hqc mx (by fperm hmx)
  refine db_exprPsetDestroy_v2 hFr6 hInv6 hm7a fun H7 m8 hle67 hInv7 hm8 => ?_
  -- Stage 6 (`s1`)
  have hm8a : (LkTwoZoneExtInv rt H7 LkPersistMap.empty e6 ⋆ td.s1.mem (H7, e6) (stRaw + 184#64) ⋆
      (Hdr 1#64 0#64 ⋆ lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
       lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆ F)) m8 := by
    have t6 := sep_mono (P := td.s1.mem (H0, ext) (stRaw + 184#64))
      (fun _ h => db_psetMem_ext_preserve (HB := H7) (fun hp c hc =>
        db_kStep h56 hp (db_kStep h46 hp (db_kStep h36 hp (db_kStep h26 hp
          (db_kStep h16 hp (db_kStep h06 hp hc)))))) h)
      (by fperm hm8)
    fperm t6
  have hFr7 : LkExtFramed e7 (region (stRaw + 184#64) 24 ⋆
      (Hdr 1#64 0#64 ⋆ lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
       lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆ F)) :=
    fun q c hqc mx hmx => db_tc_stage_fr hFrRest (fun q' c' hq' =>
      by rw [hE7Eq] at hq'; exact Or.inl hq')
      db_tc_zeroReg db_tc_zeroReg db_tc_zeroReg db_tc_zeroReg db_tc_zeroReg db_tc_zeroPReg
        db_tc_regSelf
      q c hqc mx (by fperm hmx)
  refine db_exprPsetDestroy_v2 hFr7 hInv7 hm8a fun H8 m9 hle78 hInv8 hm9 => ?_
  refine ⟨envRaw, td.envVer, _, by dsimp only [Hdr, db_tcHdr] at hm9; fperm hm9, fun m10 hm10 => ?_⟩
  have hle08 : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H8 := by
    have h0 : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H1 :=
      hle01.anti (heapReach_mono_root fun q hq => by
        dsimp only [b0, b1, b2, b3, b4, b5, b6, rcSupp, bagAdd] at hq ⊢; omega)
    have h1 : LkHeapLeOn (HeapReach H1 (rcSupp rest)) H1 H2 :=
      hle12.anti (heapReach_mono_root fun q hq => by
        dsimp only [b1, b2, b3, b4, b5, b6, rcSupp, bagAdd] at hq ⊢; omega)
    have h2 : LkHeapLeOn (HeapReach H2 (rcSupp rest)) H2 H3 :=
      hle23.anti (heapReach_mono_root fun q hq => by
        dsimp only [b2, b3, b4, b5, b6, rcSupp, bagAdd] at hq ⊢; omega)
    have h3 : LkHeapLeOn (HeapReach H3 (rcSupp rest)) H3 H4 :=
      hle34.anti (heapReach_mono_root fun q hq => by
        dsimp only [b3, b4, b5, b6, rcSupp, bagAdd] at hq ⊢; omega)
    have h4 : LkHeapLeOn (HeapReach H4 (rcSupp rest)) H4 H5 :=
      hle45.anti (heapReach_mono_root fun q hq => by
        dsimp only [b4, b5, b6, rcSupp, bagAdd] at hq ⊢; omega)
    have h5 : LkHeapLeOn (HeapReach H5 (rcSupp rest)) H5 H6 :=
      hle56.anti (heapReach_mono_root fun q hq => by
        dsimp only [b5, b6, rcSupp, bagAdd] at hq ⊢; omega)
    have h6 : LkHeapLeOn (HeapReach H6 (rcSupp rest)) H6 H7 :=
      hle67.anti (heapReach_mono_root fun q hq => by
        dsimp only [b6, rcSupp, bagAdd] at hq ⊢; omega)
    exact lkHeapLeOn_reach_trans h0 (lkHeapLeOn_reach_trans h1 (lkHeapLeOn_reach_trans h2
      (lkHeapLeOn_reach_trans h3 (lkHeapLeOn_reach_trans h4 (lkHeapLeOn_reach_trans h5
        (lkHeapLeOn_reach_trans h6 hle78))))))
  have hm10e : (LkTwoZoneExtInv rt H8 LkPersistMap.empty extRest ⋆
      lkTcStateMem stRaw rt pool 0#64 1#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆ F) m10 := by
    change (cell64 (stRaw + 16#64) 0#64 ⋆ cell64 (stRaw + 208#64) 0#64 ⋆
      (LkTwoZoneExtInv rt H8 LkPersistMap.empty e7 ⋆ _)) m10 at hm10
    rw [hE7Eq] at hm10; unfold lkTcStateMem; fperm hm10
  have hReg10 := db_tcStateMem_to_region216 (st := stRaw) (m := m10)
    (R := LkTwoZoneExtInv rt H8 LkPersistMap.empty extRest ⋆ F) (by fperm hm10e)
  exact hQ H8 m10 hle08 hInv8 (by fperm hReg10)

/-- Discharges `lkEnvDestroyExtSpec (rt, envRaw, ())` for ANY `v2AlignEnvInv` directly over
`LkTwoZoneExtInv + v2HeapInv`! -/
theorem lkTwoZoneExt_envDestroy {rt envRaw : BitVec 64}
    {H0 : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {rest : Bag} {F : Mem 64 → Prop} {m0 : Mem 64} {Q : Post []}
    (hFrRest : LkExtFramed (if ed.es = 0#64 then ext else ext.erase ed.es)
      (region envRaw 64 ⋆ F))
    (hInv0 : v2HeapInv H0 (bagAdd ed.bag rest))
    (hm0 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ ed.mem (H0, ext) envRaw ⋆ F) m0)
    (hQ : ∀ (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H' →
      v2HeapInv H' rest →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (if ed.es = 0#64 then ext else ext.erase ed.es) ⋆
       region envRaw 64 ⋆ F) m' → Q () m') :
    lkEnvDestroyExtSpec (rt, envRaw, ()) m0 Q (fun _ _ _ _ => False) := by
  dsimp only [lkEnvDestroyExtSpec]
  refine ⟨ed.es, ed.cap, ed.len, ed.tombs, ed.qi, ed.tl, ed.ver, 0#64, ed.upGen,
    LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ F, ?_⟩
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hFrRest hQ ⊢
    obtain ⟨mE, mR, hu, hd, hmE, hmR⟩ := sep_iff.mp (by fperm hm0 : (ed.mem (H0, ext) envRaw ⋆
      _) m0)
    unfold LkDecodeEnvData.mem at hmE; rw [ite_eq_left hes] at hmE
    rcases hmE with ⟨hnil, _, hfull⟩
    have hbag0 : ed.bag = bagEmpty := by unfold LkDecodeEnvData.bag; rw [hnil]; rfl
    rw [hbag0, bagAdd_empty_left] at hInv0
    refine ⟨by have h0 := sep_iff.mpr ⟨mE, mR, hu, hd, hfull, hmR⟩; rw [hes]; fperm h0,
      fun m' hm' => ?_⟩
    exact hQ H0 m' (LkHeapLeOn.refl _ H0) hInv0 (by
      have hreg := db_envFullMem_to_region64 (R := LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ F)
        (by fperm hm')
      fperm hreg)
  · rw [ite_eq_right hes] at hFrRest hQ ⊢
    obtain ⟨mE, mR, hu, hd, hmE, hmR⟩ := sep_iff.mp (by fperm hm0 : (ed.mem (H0, ext) envRaw ⋆
      _) m0)
    unfold LkDecodeEnvData.mem at hmE; rw [ite_eq_right hes] at hmE
    cases htok : ed.tokEs with
    | none => rw [htok] at hmE; exact False.elim hmE
    | some allocSz =>
      rw [htok] at hmE
      rcases hmE with ⟨hslen, ⟨hextEs, _, hszLe, hcap16, hfitCap⟩, hfull⟩
      have hm1 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
          (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
           lkEnvSlots ed.es ed.slots ⋆
           region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32)) (allocSz - ed.cap.toNat * 32) ⋆
           F)) m0 := by
        have h0 := sep_iff.mpr ⟨mE, mR, hu, hd, hfull, hmR⟩
        dsimp only [lkDecodeModel, lkDecodeRawSlack] at h0; fperm h0
      have hFrEnv : LkExtFramed ext
          (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
           lkEnvSlots ed.es ed.slots ⋆
           region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32)) (allocSz - ed.cap.toNat * 32) ⋆
           F) := by
        intro q c hqc mx hmx
        by_cases hqes : q = ed.es
        · subst hqes
          have hreg : (region ed.es allocSz ⋆
              (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
               F)) mx := by
            have h1 := sep_mono (P := lkEnvSlots ed.es ed.slots)
              (fun _ hs => by
                have hr := db_envSlots_to_region ed.slots (by omega) hs; rwa [hslen] at hr)
              (by fperm hmx)
            have hmg := sf_region_merge (a := ed.es) (n₁ := ed.cap.toNat * 32)
              (n₂ := allocSz - ed.cap.toNat * 32) (by omega) (by fperm h1)
            rwa [show ed.cap.toNat * 32 + (allocSz - ed.cap.toNat * 32) = allocSz by omega] at hmg
          exact sep_mem_of_left hreg fun _ hr => region_mem_base (by omega) hr
        · exact sep_mem_of_left (by fperm hmx :
            ((lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
              F) ⋆ _) mx)
            fun _ hf => hFrRest q c (by rw [AllocMap.erase_ne _ hqes]; exact hqc) _
              (sep_mono (fun _ hx => db_envFullMem_to_region64 (R :=
                emp) (by rw [sep_emp]; exact hx)
                |> fun h => by rwa [sep_emp] at h) hf)
      refine ⟨ed.slots, allocSz, hslen, hszLe, by omega,
        db_envDestroySlots_v2 (fun H' m' hm' => ⟨LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F,
            by fperm hm'⟩) hFrEnv ed.slots H0 rest m0 _ hInv0 hm1 fun H1 m1 hle1 hInv1 hm1' => ?_⟩
      -- Unpack `LkTwoZoneExtInv` to free `ed.es` directly inside `lkEnvDestroyExtSpec`!
      rcases sep_pure_l.mp hm1' with ⟨_, hm1a⟩
      have hextEq : ext = (ext.erase ed.es).insert ed.es allocSz := by
        funext q; by_cases hqp : q = ed.es
        · subst hqp; simp [AllocMap.insert]; exact hextEs
        · simp [AllocMap.insert, AllocMap.erase, hqp]
      rw [hextEq] at hm1a
      obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1a :
        (LkZoneCoreInv rt H1 [] LkHeapMap.empty 0 ((ext.erase ed.es).insert ed.es allocSz) 0 ⋆
          (LkPersistMem LkPersistMap.empty ⋆
           lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
           lkEnvSlots ed.es ed.slots ⋆
           region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32)) (allocSz - ed.cap.toNat * 32) ⋆
           F)) m1)
      have hlive_es : w.live ed.es = some allocSz :=
        w.extra ed.es allocSz (AllocMap.insert_self _ _ _)
      have hRegFull : (w.mem ⋆ region ed.es allocSz ⋆
          (LkPersistMem LkPersistMap.empty ⋆
           lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
           F)) m1 := by
        have h1 := sep_mono (P := lkEnvSlots ed.es ed.slots)
          (fun _ hs => by
            have hr := db_envSlots_to_region ed.slots (by omega) hs; rwa [hslen] at hr)
          (by fperm hmW)
        have hmg := sf_region_merge (a := ed.es) (n₁ := ed.cap.toNat * 32)
          (n₂ := allocSz - ed.cap.toNat * 32) (by omega) (by fperm h1)
        rw [show ed.cap.toNat * 32 + (allocSz - ed.cap.toNat * 32) = allocSz by omega] at hmg
        fperm hmg
      have hdisj := lkZoneCore_disjoint_of_region (p := ed.es) (cap := allocSz)
        (F := LkPersistMem LkPersistMap.empty ⋆
          lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆ F)
        w (by omega) (by fperm hRegFull)
      refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        LkPersistMem LkPersistMap.empty ⋆ F, hlive_es,
        by dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW, fun regs' m2 _ hm2 => ?_⟩
      have hcore := lkZoneCore_erase_extra (rm' := w.rm) (extraLive' := ext.erase ed.es)
        w w.delLen w.delLe w.hMinCap w.liveObjs ⟨rfl, rfl⟩
        (fun q c hqc => by
          by_cases hqp : q = ed.es
          · subst hqp; simp [AllocMap.erase] at hqc
          · exact ⟨hqp, w.extra q c (by rw [AllocMap.insert_ne _ hqp]; exact hqc)⟩)
        hdisj
        (by
          have h0 : (MultiHeapInv rt regs' (w.live.erase ed.es) ⋆ lkRtMetaMem rt w.rm ⋆
              lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H1 w.addrs ⋆
              lkHeapObjsMem LkHeapMap.empty [] ⋆
              (LkPersistMem LkPersistMap.empty ⋆
               lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 0#32 ed.tl (ed.ver + 1#64) 0#64 0#64 ⋆
               F)) m2 := by fperm hm2
          exact h0)
      have hTz2 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext.erase ed.es) ⋆
          lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 0#32 ed.tl (ed.ver + 1#64) 0#64 0#64 ⋆ F) m2 := by
        have h0 : ((LkZoneCoreInv rt H1 [] LkHeapMap.empty 0 (ext.erase ed.es) 0 ⋆
            LkPersistMem LkPersistMap.empty) ⋆
            (lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 0#32 ed.tl (ed.ver + 1#64) 0#64 0#64 ⋆ F))
            m2 := by fperm hcore
        have h1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext.erase ed.es) ⋆
            (lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 0#32 ed.tl (ed.ver + 1#64) 0#64 0#64 ⋆ F))
            m2 := sep_pure_l.mpr ⟨fun _ => Or.inr rfl, h0⟩
        fperm h1
      have hReg2 := db_envFullMem_to_region64
        (R := LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext.erase ed.es) ⋆ F) (by fperm hTz2)
      exact hQ H1 m2 hle1 hInv1 (by fperm hReg2)

/-! ## 4. `LkTwoZoneExtInv → LkLiveHeapInvCore` & `optRawArray64` Bridges -/

/-- Direct spatial projection from `LkTwoZoneExtInv rt H LkPersistMap.empty ext` +
`LkObjCsSzWf` into `LkLiveHeapInvCore rt H`! -/
theorem lkTwoZoneExt_to_liveHeapInvCore {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {m : Mem 64} (hCs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (h : LkTwoZoneExtInv rt H LkPersistMap.empty ext m) :
    ∃ Fds : Mem 64 → Prop, (LkLiveHeapInvCore rt H ⋆ Fds) m := by
  rcases h with ⟨_, h1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack h1
  dsimp only [LkZoneCoreData.mem] at hmW
  have hm1 : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H w.addrs) ⋆
      (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem LkPersistMap.empty)) m := by fperm hmW
  exact ⟨_, sep_mono (fun _ hc => ⟨w.regs, w.live, w.rm, w.addrs, w.nd, w.domH,
    fun p o ho =>
      let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := w.objWf p o (Or.inl ho)
      ⟨h1, h2, by omega, h4, h5, h6, hCs p o ho, h7⟩, hc⟩) hm1⟩

/-- Zero-cost bridge from `LkTwoZoneExtInv + v2HeapInv + optRawArray64 lkDecodeModelV2NoMd` to
`SfDeclsLiveIn` + `LkLiveHeapInvCore ⋆ SfDeclsArrayMem`! -/
theorem v2OptRawArray64_to_declsArr {rt declsPtr : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {roots : Bag} {dPtrs : List (BitVec 64)} {ds : List LkDecl} {tokD : Option Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hInv : v2HeapInv H roots)
    (hdLen : dPtrs.length = ds.length) (hmax : ds.length ≤ 65536)
    (hDen : ∀ (i : Nat) (hi : i < ds.length),
      LiveDeclIn H (dPtrs[i]'(hdLen ▸ hi)) (ds[i]'hi))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      optRawArray64 lkDecodeModelV2NoMd (H, ext) declsPtr dPtrs tokD ⋆ R) m) :
    SfDeclsLiveIn dPtrs ds H ∧
    ∃ F : Mem 64 → Prop, (LkLiveHeapInvCore rt H ⋆ SfDeclsArrayMem declsPtr 0 dPtrs ⋆ F) m := by
  refine ⟨⟨hdLen, fun j p d hpj hdj => by
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hdj
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hpj; exact hDen j hj⟩, ?_⟩
  obtain ⟨mA, mB, hu, hd, htz, hmB⟩ := sep_iff.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      (optRawArray64 lkDecodeModelV2NoMd (H, ext) declsPtr dPtrs tokD ⋆ R)) m)
  obtain ⟨Fds, hcore⟩ := lkTwoZoneExt_to_liveHeapInvCore hInv.1.2.2.2.2.2.1 htz
  have h1 : (optRawArray64 lkDecodeModelV2NoMd (H, ext) declsPtr dPtrs tokD ⋆
      (LkLiveHeapInvCore rt H ⋆ Fds ⋆ R)) m := by
    have t := sep_iff.mpr ⟨mA, mB, hu, hd, hcore, hmB⟩; fperm t
  obtain ⟨Popt, hmArr, _⟩ := optRawArray64_to_array64 (M := lkDecodeModelV2NoMd) h1
  have t := sep_mono (P := array64 declsPtr dPtrs) (P' := SfDeclsArrayMem declsPtr 0 dPtrs)
    (fun _ ha => ⟨by omega, by simpa using ha⟩) (by fperm hmArr)
  exact ⟨Popt ⋆ Fds ⋆ R, by fperm t⟩

end

#assert_std3 lkTwoZoneExt_rt_destroy_frame
#assert_std3 lkTwoZoneExt_freeAb_rtDestroy
#assert_std3 lkTwoZoneExt_tcStateInit
#assert_std3 lkTwoZoneExt_tcStateDestroy
#assert_std3 lkTwoZoneExt_envDestroy
#assert_std3 lkTwoZoneExt_to_liveHeapInvCore
#assert_std3 v2OptRawArray64_to_declsArr

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverBase
