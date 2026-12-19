/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDestBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Populated-Cache & Shared-`ngPfx` `lk_tc_state_destroy` Framing (`SingleFile/UnivAddIndSnapWpDest`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-E5 `hTc-C` Part-1c module
proving freeing-safe `SfTcStateExtFrameOk` over the **REAL** compiled `sfTcStateDestroyGenSpec`
(`FullWpL1Dec`, `lk_tc_state_destroy` -> `lk_ngen_destroy` + 5× `lk_expr_map_destroy` + 2×
`lk_expr_pset_destroy` + zero `env`/`env_ver`), supporting **populated caches** (`e.state = 1#32`
in `LkExprMap`, `e.state = 1#64` in `LkExprPset`, genuinely `lk_dec`'d and freed) and **shared
`ngPfx ∈ H`** (`rc ≥ 2`) as well as private `rc ≥ 1` objects `Hpriv`!

## Main Contents
1. **`sfLiveDecState_replace_frame` & `sfLiveDecState_free_raw`:** frame-replacement and raw
   cache-buffer `c0_mheap_free` preservation over `SfLiveDecState`.
2. **`sfNgenDestroyGenSpec_pres_live`, `sfExprMapDestroyGenSpec_pres_live`,
   `sfExprPsetDestroyGenSpec_pres_live`:** full populated-slot & shared-handle preservation for
   `lk_ngen_destroy`, `lk_expr_map_destroy`, and `lk_expr_pset_destroy`.
3. **`sfTcStateDestroyGenSpec_mono`, `sfTcStateDestroyGenSpec_pres_live`,
   `sfTcStateDestroyGenSpec_pres_clean`, `sfTcStateExtFrameOk_real`:** discharges the real
   populated-cache `SfTcStateExtFrameOk rt lkTcStateInitExtSpec sfTcStateDestroyGenSpec
   sfTcStateLiveMemH (sfTcStateLivePrivOwn rt) (sfScratchOwn rt)`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDest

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
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDestBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndSnapWpDest leaked arch imports: {arch.toList}"

/-! ## 1. Fixed-Domain Cancellation, Entry Region & Agreement Helpers -/

private theorem sep_mem_of_right {P Q : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64}
    (hm : (P ⋆ Q) m) (hq : ∀ mQ, Q mQ → k ∈ mQ) : k ∈ m :=
  sep_mem_of_left (sep_cast hm (sep_comm _ _)) hq

private theorem sep_same_dom_compl_eq {A : Mem 64 → Prop} {m mA1 mA2 mB1 mB2 : Mem 64}
    (hdom : ∀ m1 m2, A m1 → A m2 → ∀ k, k ∈ m1 ↔ k ∈ m2)
    (h1 : mA1 ∪ mB1 = m) (hd1 : mA1 ∩ mB1 = ∅) (hA1 : A mA1)
    (h2 : mA2 ∪ mB2 = m) (hd2 : mA2 ∩ mB2 = ∅) (hA2 : A mA2) :
    mB1 = mB2 := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  by_cases hk : k ∈ mA1
  · have hk2 : k ∈ mA2 := (hdom mA1 mA2 hA1 hA2 k).mp hk
    have hn1 : k ∉ mB1 := fun hb => (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
      (Std.ExtHashMap.mem_inter_iff.mpr ⟨hk, hb⟩)
    have hn2 : k ∉ mB2 := fun hb => (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd2 k)
      (Std.ExtHashMap.mem_inter_iff.mpr ⟨hk2, hb⟩)
    rw [Std.ExtHashMap.getElem?_eq_none hn1, Std.ExtHashMap.getElem?_eq_none hn2]
  · have hk2 : k ∉ mA2 := fun h => hk ((hdom mA1 mA2 hA1 hA2 k).mpr h)
    have ha : m[k]? = mB1[k]? := by
      rw [← h1, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_eq_none hk, Option.or_none]
    have hb : m[k]? = mB2[k]? := by
      rw [← h2, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_eq_none hk2, Option.or_none]
    exact ha.symm.trans hb

private theorem sep_dom_eq_of_parts {A B : Mem 64 → Prop}
    (hA : ∀ m1 m2, A m1 → A m2 → ∀ k, k ∈ m1 ↔ k ∈ m2)
    (hB : ∀ m1 m2, B m1 → B m2 → ∀ k, k ∈ m1 ↔ k ∈ m2) :
    ∀ m1 m2, (A ⋆ B) m1 → (A ⋆ B) m2 → ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  intro m1 m2 hm1 hm2 k
  obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp hm1
  obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp hm2
  rw [← hu1, ← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.mem_union_iff,
    hA a1 a2 ha1 ha2 k, hB b1 b2 hb1 hb2 k]

private theorem region_dom_eq {a : BitVec 64} {n : Nat} :
    ∀ m1 m2, region a n m1 → region a n m2 → ∀ k, k ∈ m1 ↔ k ∈ m2 :=
  fun _m1 _m2 h1 h2 k => (region_mem_iff h1 k).trans (region_mem_iff h2 k).symm

private theorem lkExprMapEntryVal_region24 {p : BitVec 64} {e : LkExprMapEntryVal} {m : Mem 64}
    (h : e.atPtr p m) : region p 24 m := by
  unfold LkExprMapEntryVal.atPtr at h
  have h1 : (region p 16 ⋆ (region (p + 16#64) 4 ⋆ region (p + 20#64) 4)) m := by
    have t : ((cell64 p e.key ⋆ cell64 (p + 8#64) e.val) ⋆
        (cell (t := i32) (p + 16#64) e.keyHash ⋆ cell (t := i32) (p + 20#64) e.state)) m := by
      fperm h
    exact sep_mono (fun _ hx => reg_merge_d (n := 16) rfl (by decide)
      (sep_mono (fun _ => cell64_to_region8) (sep_mono_r (fun _ => cell64_to_region8) hx)))
      (sep_mono_r (fun _ hx => sep_mono (fun _ => cell_to_region (b := 4))
        (sep_mono_r (fun _ => cell_to_region (b := 4)) hx)) t)
  have h2 : (region p 16 ⋆ region (p + 16#64) 8) m :=
    sep_mono_r (fun _ hx => reg_merge_d (n := 8) rfl (by decide)
      (by rw [BitVec.add_assoc]; exact hx)) h1
  exact reg_merge_d (n := 24) rfl (by decide) h2

private theorem lkExprMapEntriesMem_region :
    ∀ {base : BitVec 64} {slots : List LkExprMapEntryVal} {m : Mem 64},
      slots.length * 24 ≤ 2 ^ 64 →
      lkExprMapEntriesMem base slots m → region base (slots.length * 24) m
  | base, [], m, _, h => by
    simp only [lkExprMapEntriesMem, List.length_nil, Nat.zero_mul] at h ⊢
    exact (congrFun region_zero m).mpr h
  | base, e :: rest, m, hfit, h => by
    simp only [lkExprMapEntriesMem, List.length_cons] at hfit h ⊢
    have hfitR : rest.length * 24 ≤ 2 ^ 64 := by omega
    have h1 : (region base 24 ⋆ region (base + 24#64) (rest.length * 24)) m :=
      sep_mono (fun _ => lkExprMapEntryVal_region24)
        (sep_mono_r (fun _ => lkExprMapEntriesMem_region hfitR) h)
    exact reg_merge_d (n1 := 24) (n2 := rest.length * 24) (by omega) (by omega) h1

private theorem lkExprPsetEntryVal_region32 {p : BitVec 64} {e : LkExprPairEntryVal} {m : Mem 64}
    (h : e.atPtr p m) : region p 32 m := by
  unfold LkExprPairEntryVal.atPtr at h
  have h1 : (region p 8 ⋆ cell64 (p + 8#64) e.b ⋆ cell (t := i32) (p + 16#64) e.ha ⋆
      cell (t := i32) (p + 20#64) e.hb ⋆ cell64 (p + 24#64) e.state) m := by
    have t := sep_mono (fun _ => cell64_to_region8) (by fperm h : (cell64 p e.a ⋆ _) m)
    fperm t
  have h2 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ cell (t := i32) (p + 16#64) e.ha ⋆
      cell (t := i32) (p + 20#64) e.hb ⋆ cell64 (p + 24#64) e.state) m := by
    have t := sep_mono (fun _ => cell64_to_region8) (by fperm h1 : (cell64 (p + 8#64) e.b ⋆ _) m)
    fperm t
  have h3 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 4 ⋆
      cell (t := i32) (p + 20#64) e.hb ⋆ cell64 (p + 24#64) e.state) m := by
    have t := sep_mono (fun _ => cell_to_region (b := 4))
      (by fperm h2 : (cell (t := i32) (p + 16#64) e.ha ⋆ _) m)
    fperm t
  have h4 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 4 ⋆
      region (p + 20#64) 4 ⋆ cell64 (p + 24#64) e.state) m := by
    have t := sep_mono (fun _ => cell_to_region (b := 4))
      (by fperm h3 : (cell (t := i32) (p + 20#64) e.hb ⋆ _) m)
    fperm t
  have h5 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 4 ⋆
      region (p + 20#64) 4 ⋆ region (p + 24#64) 8) m := by
    have t := sep_mono (fun _ => cell64_to_region8)
      (by fperm h4 : (cell64 (p + 24#64) e.state ⋆ _) m)
    fperm t
  have m1 := sep_mono (fun _ hx => reg_merge_d (n := 16) rfl (by decide) hx)
    (by fperm h5 : ((region p 8 ⋆ region (p + 8#64) 8) ⋆ _) m)
  have m2 := sep_mono (fun _ hx => reg_merge_d (n := 20) rfl (by decide) hx)
    (by fperm m1 : ((region p 16 ⋆ region (p + 16#64) 4) ⋆ _) m)
  have m3 := sep_mono (fun _ hx => reg_merge_d (n := 24) rfl (by decide) hx)
    (by fperm m2 : ((region p 20 ⋆ region (p + 20#64) 4) ⋆ _) m)
  exact reg_merge_d (n := 32) rfl (by decide) (by fperm m3)

private theorem lkExprPsetEntriesMem_region :
    ∀ {base : BitVec 64} {slots : List LkExprPairEntryVal} {m : Mem 64},
      slots.length * 32 ≤ 2 ^ 64 →
      lkExprPsetEntriesMem base slots m → region base (slots.length * 32) m
  | base, [], m, _, h => by
    simp only [lkExprPsetEntriesMem, List.length_nil, Nat.zero_mul] at h ⊢
    exact (congrFun region_zero m).mpr h
  | base, e :: rest, m, hfit, h => by
    simp only [lkExprPsetEntriesMem, List.length_cons] at hfit h ⊢
    have hfitR : rest.length * 32 ≤ 2 ^ 64 := by omega
    have h1 : (region base 32 ⋆ region (base + 32#64) (rest.length * 32)) m :=
      sep_mono (fun _ => lkExprPsetEntryVal_region32)
        (sep_mono_r (fun _ => lkExprPsetEntriesMem_region hfitR) h)
    exact reg_merge_d (n1 := 32) (n2 := rest.length * 32) (by omega) (by omega) h1

private theorem lkExprMapEntriesMem_mem_base {base : BitVec 64} {e : LkExprMapEntryVal}
    {rest : List LkExprMapEntryVal} {m : Mem 64}
    (h : lkExprMapEntriesMem base (e :: rest) m) : base ∈ m :=
  sep_mem_of_left h fun m1 he => by
    have h1 : (cell64 base e.key ⋆ (cell64 (base + 8#64) e.val ⋆
        cell (t := i32) (base + 16#64) e.keyHash ⋆ cell (t := i32) (base + 20#64) e.state)) m1 := by
      unfold LkExprMapEntryVal.atPtr at he; fperm he
    exact sep_mem_of_left h1 fun _ => cell64_mem_base

private theorem lkExprPsetEntriesMem_mem_base {base : BitVec 64} {e : LkExprPairEntryVal}
    {rest : List LkExprPairEntryVal} {m : Mem 64}
    (h : lkExprPsetEntriesMem base (e :: rest) m) : base ∈ m :=
  sep_mem_of_left h fun m1 he => by
    have h1 : (cell64 base e.a ⋆ (cell64 (base + 8#64) e.b ⋆
        cell (t := i32) (base + 16#64) e.ha ⋆ cell (t := i32) (base + 20#64) e.hb ⋆
        cell64 (base + 24#64) e.state)) m1 := by
      unfold LkExprPairEntryVal.atPtr at he; fperm he
    exact sep_mem_of_left h1 fun _ => cell64_mem_base

private theorem lkExprMapEntriesMem_agree :
    ∀ {base : BitVec 64} {xs ys : List LkExprMapEntryVal} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      xs.length = ys.length →
      (lkExprMapEntriesMem base xs ⋆ R1) m → (lkExprMapEntriesMem base ys ⋆ R2) m → xs = ys
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, [], _ :: _, _, _, _, hlen, _, _ => by cases hlen
  | _, _ :: _, [], _, _, _, hlen, _, _ => by cases hlen
  | base, x :: xs, y :: ys, R1, R2, m, hlen, hx, hy => by
    simp only [lkExprMapEntriesMem] at hx hy
    have h1 : x.key = y.key := sfCell64_agree
      (by unfold LkExprMapEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprMapEntryVal.atPtr at hy; fperm hy)
    have h2 : x.val = y.val := sfCell64_agree
      (by unfold LkExprMapEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprMapEntryVal.atPtr at hy; fperm hy)
    have h3 : x.keyHash = y.keyHash := sfCell32_agree
      (by unfold LkExprMapEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprMapEntryVal.atPtr at hy; fperm hy)
    have h4 : x.state = y.state := sfCell32_agree
      (by unfold LkExprMapEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprMapEntryVal.atPtr at hy; fperm hy)
    have hxy : x = y := by cases x; cases y; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
    have htl := lkExprMapEntriesMem_agree (Nat.succ.inj hlen)
      (by fperm hx : (lkExprMapEntriesMem (base + 24#64) xs ⋆ _) m)
      (by fperm hy : (lkExprMapEntriesMem (base + 24#64) ys ⋆ _) m)
    rw [hxy, htl]

private theorem lkExprPsetEntriesMem_agree :
    ∀ {base : BitVec 64} {xs ys : List LkExprPairEntryVal} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      xs.length = ys.length →
      (lkExprPsetEntriesMem base xs ⋆ R1) m → (lkExprPsetEntriesMem base ys ⋆ R2) m → xs = ys
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, [], _ :: _, _, _, _, hlen, _, _ => by cases hlen
  | _, _ :: _, [], _, _, _, hlen, _, _ => by cases hlen
  | base, x :: xs, y :: ys, R1, R2, m, hlen, hx, hy => by
    simp only [lkExprPsetEntriesMem] at hx hy
    have h1 : x.a = y.a := sfCell64_agree
      (by unfold LkExprPairEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprPairEntryVal.atPtr at hy; fperm hy)
    have h2 : x.b = y.b := sfCell64_agree
      (by unfold LkExprPairEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprPairEntryVal.atPtr at hy; fperm hy)
    have h3 : x.ha = y.ha := sfCell32_agree
      (by unfold LkExprPairEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprPairEntryVal.atPtr at hy; fperm hy)
    have h4 : x.hb = y.hb := sfCell32_agree
      (by unfold LkExprPairEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprPairEntryVal.atPtr at hy; fperm hy)
    have h5 : x.state = y.state := sfCell64_agree
      (by unfold LkExprPairEntryVal.atPtr at hx; fperm hx)
      (by unfold LkExprPairEntryVal.atPtr at hy; fperm hy)
    have hxy : x = y := by
      cases x; cases y; simp only at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5; rfl
    have htl := lkExprPsetEntriesMem_agree (Nat.succ.inj hlen)
      (by fperm hx : (lkExprPsetEntriesMem (base + 32#64) xs ⋆ _) m)
      (by fperm hy : (lkExprPsetEntriesMem (base + 32#64) ys ⋆ _) m)
    rw [hxy, htl]

private theorem sfMapSlotHandles_cons_used {e : LkExprMapEntryVal} {rest : List LkExprMapEntryVal}
    (hu : e.state = 1#32) :
    sfMapSlotHandles (e :: rest) = e.key :: e.val :: sfMapSlotHandles rest := by
  simp [sfMapSlotHandles, hu]

private theorem sfMapSlotHandles_cons_unused {e : LkExprMapEntryVal}
    {rest : List LkExprMapEntryVal} (hu : e.state ≠ 1#32) :
    sfMapSlotHandles (e :: rest) = sfMapSlotHandles rest := by
  simp [sfMapSlotHandles, hu]

private theorem sfPsetSlotHandles_cons_used {e : LkExprPairEntryVal}
    {rest : List LkExprPairEntryVal} (hu : e.state = 1#64) :
    sfPsetSlotHandles (e :: rest) = e.a :: e.b :: sfPsetSlotHandles rest := by
  simp [sfPsetSlotHandles, hu]

private theorem sfPsetSlotHandles_cons_unused {e : LkExprPairEntryVal}
    {rest : List LkExprPairEntryVal} (hu : e.state ≠ 1#64) :
    sfPsetSlotHandles (e :: rest) = sfPsetSlotHandles rest := by
  simp [sfPsetSlotHandles, hu]

private theorem sfLiveExprMapAt_mem_es {mp es cap len : BitVec 64} {hs : List (BitVec 64)}
    {m : Mem 64} (hes : es ≠ 0#64) (hm : sfLiveExprMapAt mp es cap len hs m) : es ∈ m := by
  unfold sfLiveExprMapAt at hm; rw [ite_eq_right hes] at hm
  rcases hm with ⟨slots, hcap, hle, hfit, hpos, _, hm⟩
  have hm' : (lkExprMapHdrMem mp es cap len ⋆ (lkExprMapEntriesMem es slots ⋆
      region (es + BitVec.ofNat 64 (slots.length * 24))
        (allocCap (slots.length * 24) - slots.length * 24))) m := by fperm hm
  have hreg : (lkExprMapHdrMem mp es cap len ⋆ region es (allocCap (slots.length * 24))) m :=
    sep_mono_r (fun _ hx => reg_merge_d (n1 := slots.length * 24)
      (n2 := allocCap (slots.length * 24) - slots.length * 24) (by omega) hfit
      (sep_mono (fun _ => lkExprMapEntriesMem_region (by omega)) hx)) hm'
  exact sep_mem_of_right hreg fun _ => region_mem_base hpos

private theorem sfLiveExprPsetAt_mem_es {sp es cap len : BitVec 64} {hs : List (BitVec 64)}
    {m : Mem 64} (hes : es ≠ 0#64) (hm : sfLiveExprPsetAt sp es cap len hs m) : es ∈ m := by
  unfold sfLiveExprPsetAt at hm; rw [ite_eq_right hes] at hm
  rcases hm with ⟨slots, hcap, hle, hfit, hpos, _, hm⟩
  have hm' : (lkExprPsetHdrMem sp es cap len ⋆ (lkExprPsetEntriesMem es slots ⋆
      region (es + BitVec.ofNat 64 (slots.length * 32))
        (allocCap (slots.length * 32) - slots.length * 32))) m := by fperm hm
  have hreg : (lkExprPsetHdrMem sp es cap len ⋆ region es (allocCap (slots.length * 32))) m :=
    sep_mono_r (fun _ hx => reg_merge_d (n1 := slots.length * 32)
      (n2 := allocCap (slots.length * 32) - slots.length * 32) (by omega) hfit
      (sep_mono (fun _ => lkExprPsetEntriesMem_region (by omega)) hx)) hm'
  exact sep_mem_of_right hreg fun _ => region_mem_base hpos

private theorem sfLiveExprMapAt_handles {mp es cap len : BitVec 64} {hs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (sfLiveExprMapAt mp es cap len hs ⋆ R) m) :
    SfMapHandlesAt m mp hs := by
  obtain ⟨mM, mR, hu, hd, hM, hR⟩ := sep_iff.mp hm
  dsimp only [sfLiveExprMapAt] at hM
  by_cases hes : es = 0#64
  · subst hes; simp only [↓reduceIte] at hM
    rcases hM with ⟨hhs, hHdr⟩
    refine ⟨0#64, cap, len, R, sep_iff.mpr ⟨mM, mR, hu, hd, hHdr, hR⟩, ?_⟩
    simp [hhs]
  · rw [ite_eq_right hes] at hM
    rcases hM with ⟨slots, hcap, _, _, _, hhs, hmM⟩
    have hmAll := sep_iff.mpr ⟨mM, mR, hu, hd, hmM, hR⟩
    refine ⟨es, cap, len, _, by fperm hmAll, ?_⟩
    rw [ite_eq_right hes]; exact ⟨slots, _, hcap, by fperm hmAll, hhs⟩

private theorem sfLiveExprPsetAt_handles {sp es cap len : BitVec 64} {hs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (sfLiveExprPsetAt sp es cap len hs ⋆ R) m) :
    SfPsetHandlesAt m sp hs := by
  obtain ⟨mM, mR, hu, hd, hM, hR⟩ := sep_iff.mp hm
  dsimp only [sfLiveExprPsetAt] at hM
  by_cases hes : es = 0#64
  · subst hes; simp only [↓reduceIte] at hM
    rcases hM with ⟨hhs, hHdr⟩
    refine ⟨0#64, cap, len, R, sep_iff.mpr ⟨mM, mR, hu, hd, hHdr, hR⟩, ?_⟩
    simp [hhs]
  · rw [ite_eq_right hes] at hM
    rcases hM with ⟨slots, hcap, _, _, _, hhs, hmM⟩
    have hmAll := sep_iff.mpr ⟨mM, mR, hu, hd, hmM, hR⟩
    refine ⟨es, cap, len, _, by fperm hmAll, ?_⟩
    rw [ite_eq_right hes]; exact ⟨slots, _, hcap, by fperm hmAll, hhs⟩

private theorem sfLiveDecState_cast_P {rt : BitVec 64} {H Hpriv : LkHeapMap}
    {privAddrs refs : List (BitVec 64)} {P1 P2 : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64}
    (hEq : P1 = P2)
    (st : SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty [] refs P1 kept m) :
    SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty [] refs P2 kept m :=
  hEq ▸ st

private theorem sfLiveDecState_cast_refs {rt : BitVec 64} {H Hpriv : LkHeapMap}
    {privAddrs refs1 refs2 : List (BitVec 64)} {P : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64}
    (hEq : refs1 = refs2)
    (st : SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty [] refs1 P kept m) :
    SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty [] refs2 P kept m :=
  hEq ▸ st

public section

/-! ## 2. `SfLiveDecState` Frame Replacement & Raw Buffer Free Preservation -/

/-- Pure in-place frame replacement (`A → B` disjoint from `LkLiveHeapExtCoreDel ⋆ Hpriv ⋆ P`)
preserves `SfLiveDecState` and every `MultiHeapInv` `live` binding! -/
theorem sfLiveDecState_replace_frame {rt : BitVec 64} {H Hpriv : LkHeapMap}
    {privAddrs refs : List (BitVec 64)} {A B P : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {m m' mR : Mem 64}
    (st : SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty [] refs (A ⋆ P) kept m)
    (hDisjP : ∀ bp ∈ kept, ∀ mP, P mP → bp.2 ∈ mP)
    (hmA : (A ⋆ Eq mR) m)
    (hRest : (LkLiveHeapExtCoreDel rt H [] ⋆ lkHeapObjsMem Hpriv privAddrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ P) mR)
    (hmB : (B ⋆ Eq mR) m') :
    SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty [] refs (B ⋆ P) kept m' ∧
    ∀ q cq,
      (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
      ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m' → live1 q = some cq := by
  obtain ⟨mC, mR0, huR, hdR, hCdel, hR0⟩ := sep_iff.mp (by fperm hRest :
    (LkLiveHeapExtCoreDel rt H [] ⋆ (lkHeapObjsMem Hpriv privAddrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ P)) mR)
  have hC : LkLiveHeapExtCore rt H mC := extCore_iff_delNil.mpr hCdel
  have hm1 : (Eq mC ⋆ (A ⋆ Eq mR0)) m := by
    have t : (A ⋆ (Eq mC ⋆ Eq mR0)) m :=
      sep_mono_r (fun _ h => h ▸ sep_iff.mpr ⟨mC, mR0, huR, hdR, rfl, rfl⟩) hmA
    fperm t
  have hm2 : (Eq mC ⋆ (B ⋆ Eq mR0)) m' := by
    have t : (B ⋆ (Eq mC ⋆ Eq mR0)) m' :=
      sep_mono_r (fun _ h => h ▸ sep_iff.mpr ⟨mC, mR0, huR, hdR, rfl, rfl⟩) hmB
    fperm t
  have hLive : ∀ q cq,
      (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
      ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m' → live1 q = some cq :=
    fun q cq hq0 => live_q_elim (live_eq_of_extCoreLocal_q hC hm1 hm2
      (live_q_of_extCore (sep_mono (fun _ h => h ▸ hC) hm1) hq0))
  have hOwn' : SfScratchOwned (sfScratchOwn rt) kept m' :=
    sfScratchOwned_extLocal
      (fun sz p => sfHeapExtCoreLocal_of_coreLocal (sfScratchOwn_local rt sz p))
      kept hC hm1 hm2 st.own
  have hMem' : (LkLiveHeapExtCoreDel rt H [] ⋆ lkHeapObjsMem Hpriv privAddrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ (B ⋆ P)) m' := by
    have t := sep_mono_r (fun _ h => h ▸ hRest) hmB; fperm t
  refine ⟨{
    mem := hMem'
    own := hOwn'
    disjP := fun bp hbp _ hmBP => sep_mem_of_right hmBP (hDisjP bp hbp)
    ndP := st.ndP
    ndQ := st.ndQ
    disjPQ := st.disjPQ
    domP := st.domP
    domQ := st.domQ
    objWf := fun p o hpo => by
      have w := st.objWf p o hpo
      exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
        w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
        hLive p o.cap w.2.2.2.2.2.2.2.2.2⟩
    rcPriv := st.rcPriv
    rcQueued := st.rcQueued
    rcExt := st.rcExt
  }, hLive⟩

/-- Freeing a raw cache buffer `region es n` (`0 < n`) via `c0MheapFreeSpec` preserves
`SfLiveDecState` and every `live q = some cq` for `q ∈ P`! -/
theorem sfLiveDecState_free_raw {rt es : BitVec 64} {n : Nat} {H Hpriv : LkHeapMap}
    {privAddrs refs : List (BitVec 64)} {P : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post []}
    (hes : es ≠ 0#64) (hn : 0 < n)
    (hDisjP : ∀ bp ∈ kept, ∀ mP, P mP → bp.2 ∈ mP)
    (hlvEs : ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m → live es = some n)
    (st : SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty [] refs (region es n ⋆ P) kept m)
    (hFree : c0MheapFreeSpec (rt, es, ()) m Q (fun _ _ _ _ => False)) :
    c0MheapFreeSpec (rt, es, ()) m
      (fun () m' => Q () m' ∧
        SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty [] refs P kept m' ∧
        ∀ q cq, (∀ mP, P mP → q ∈ mP) →
          (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
          ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m' → live1 q = some cq)
      (fun _ _ _ _ => False) := by
  have hmCore : (LkLiveHeapExtCore rt H ⋆ region es n ⋆
      (lkHeapObjsMem Hpriv privAddrs ⋆ P)) m := by
    have h1 := st.mem
    simp only [lkHeapObjsMem] at h1
    have h2 : (LkLiveHeapExtCoreDel rt H [] ⋆ (region es n ⋆
        (lkHeapObjsMem Hpriv privAddrs ⋆ P))) m := by fperm h1
    have h3 := sep_mono (fun _ => extCore_iff_delNil.mpr) h2
    fperm h3
  have hNeP : ∀ q, (∀ mP, P mP → q ∈ mP) → q ≠ es := fun q hq heq => by
    subst heq
    exact sep_disjoint_mem_ne (by fperm hmCore : (region q n ⋆ (P ⋆ _)) m)
      (fun _ hr => region_mem_base hn hr) (fun _ hp => sep_mem_of_left hp hq) rfl
  have hNeKept : ∀ bp ∈ kept, bp.2 ≠ es := fun bp hbp => hNeP bp.2 (hDisjP bp hbp)
  have hNePriv : ∀ p o, Hpriv p = some o → p ≠ es := fun p o hp heq => by
    subst heq
    exact sep_disjoint_mem_ne
      (by fperm hmCore : (region p n ⋆ (lkHeapObjsMem Hpriv privAddrs ⋆ _)) m)
      (fun _ hr => region_mem_base hn hr)
      (fun _ ho => sep_mem_of_left ho fun _ =>
        lkHeapObjsMem_obj_mem ((st.domP p).mp ⟨o, hp⟩) hp) rfl
  refine c0MheapFreeSpec_mono _ _ _ _ _ _
    (sfLiveExtCore_free_raw hes hn hmCore hlvEs st.own hNeKept hFree) ?_
  rintro ⟨⟩ m' ⟨hQ, hmCore', hOwn', hLive'⟩
  have hmDel' : (LkLiveHeapExtCoreDel rt H [] ⋆ lkHeapObjsMem Hpriv privAddrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ P) m' := by
    have h1 := sep_mono (fun _ => extCore_iff_delNil.mp)
      (by fperm hmCore' : (LkLiveHeapExtCore rt H ⋆ (lkHeapObjsMem Hpriv privAddrs ⋆ P)) m')
    simp only [lkHeapObjsMem]; fperm h1
  refine ⟨hQ, {
    mem := hmDel'
    own := hOwn'
    disjP := hDisjP
    ndP := st.ndP
    ndQ := st.ndQ
    disjPQ := st.disjPQ
    domP := st.domP
    domQ := st.domQ
    objWf := fun p o hpo => by
      have w := st.objWf p o hpo
      rcases hpo with hpP | hpQ
      · exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
          w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
          hLive' p o.cap (hNePriv p o hpP) w.2.2.2.2.2.2.2.2.2⟩
      · cases hpQ
    rcPriv := st.rcPriv
    rcQueued := st.rcQueued
    rcExt := st.rcExt
  }, fun q cq hq => hLive' q cq (hNeP q hq)⟩

/-! ## 3. `sfNgenDestroyGenSpec`, `sfExprMapDestroyGenSpec`, & `sfExprPsetDestroyGenSpec` -/

/-- `lk_ngen_destroy(rt, ng)` preserves `SfLiveDecState`, consuming `ngPfx` from `refs` (whether
scalar, shared in `H` with `rc ≥ 2`, or private in `Hpriv` with `rc ≥ 1`!), zeroing `ng` to
`(1#64, 0#64)` (16B region), and preserving `live` on every `q ∈ P`! -/
theorem sfNgenDestroyGenSpec_pres_live {rt ng ngPfx ngIdx : BitVec 64} {H Hpriv : LkHeapMap}
    {privAddrs refsRest : List (BitVec 64)} {P : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post []}
    (hDisjP : ∀ bp ∈ kept, ∀ mP, P mP → bp.2 ∈ mP)
    (st : SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty [] (ngPfx :: refsRest)
      (sfNameGenMem ng ngPfx ngIdx ⋆ P) kept m)
    (hNg : sfNgenDestroyGenSpec (rt, ng, ()) m Q (fun _ _ _ _ => False)) :
    sfNgenDestroyGenSpec (rt, ng, ()) m
      (fun () m' => Q () m' ∧
        ∃ H' Hpriv' privAddrs',
          H ⊆_heap H' ∧
          SfLiveDecState rt H' Hpriv' privAddrs' LkHeapMap.empty [] refsRest
            (sfNameGenMem ng 1#64 0#64 ⋆ P) kept m' ∧
          ∀ q cq, (∀ mP, P mP → q ∈ mP) →
            (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
            ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m' → live1 q = some cq)
      (fun _ _ _ _ => False) := by
  rcases hNg with ⟨pfxD, nextD, RD, hmD, hkD⟩
  have hPfxEq : pfxD = ngPfx := sfCell64_agree
    (by unfold sfNameGenMem at hmD; fperm hmD)
    (by have t := st.mem; unfold sfNameGenMem at t; fperm t)
  have hIdxEq : nextD = ngIdx := sfCell64_agree
    (by unfold sfNameGenMem at hmD; fperm hmD)
    (by have t := st.mem; unfold sfNameGenMem at t; fperm t)
  subst hPfxEq hIdxEq
  obtain ⟨mA1, mR1, hu1, hd1, hA1, hR1⟩ := sep_iff.mp hmD
  obtain ⟨mA2, mR2, hu2, hd2, hA2, hR2⟩ := sep_iff.mp (by fperm st.mem :
    (sfNameGenMem ng pfxD nextD ⋆ (LkLiveHeapExtCoreDel rt H [] ⋆
      lkHeapObjsMem Hpriv privAddrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ P)) m)
  have hREq : mR1 = mR2 := sep_same_dom_compl_eq
    (fun m1 m2 h1 h2 => region_dom_eq m1 m2
      (sfNameGenMem_region16_d h1) (sfNameGenMem_region16_d h2))
    hu1 hd1 hA1 hu2 hd2 hA2
  subst hREq
  refine ⟨pfxD, nextD, Eq mR1, sep_iff.mpr ⟨mA2, mR1, hu2, hd2, hA2, rfl⟩, fun m1 hm1 => ?_⟩
  have hDec1 := hkD m1 (sep_mono_r (fun _ h => h ▸ hR1) hm1)
  obtain ⟨st1, hLive1⟩ := sfLiveDecState_replace_frame st hDisjP
    (sep_iff.mpr ⟨mA2, mR1, hu2, hd2, hA2, rfl⟩) hR2 hm1
  refine sfDecGenSpec_mono _ _ _ _ _ _ (sfDecGenSpec_pres_live st1 hDec1) ?_
  rintro ⟨_, ⟨⟩⟩ m2 ⟨hQ, H2, Hpriv2, privAddrs2, hLe2, st2, hLive2⟩
  exact ⟨hQ, H2, Hpriv2, privAddrs2, hLe2, st2, fun q cq hq hq0 =>
    hLive2 q cq (fun _ hmP => sep_mem_of_right hmP hq) (hLive1 q cq hq0)⟩

/-- `sfExprMapClearSlotsGenSpec` preserves `SfLiveDecState` across all occupied (`e.state = 1#32`)
and empty/tombstone slots, genuinely `lk_dec`'ing `(e.key, e.val)` and preserving `live` on both
`es` and every `q ∈ P`! -/
theorem sfExprMapClearSlotsGenSpec_pres_live {rt es mp cap len : BitVec 64} {P : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    (hDisjP : ∀ bp ∈ kept, ∀ mP, P mP → bp.2 ∈ mP) :
    ∀ (done rest : List LkExprMapEntryVal) (H Hpriv : LkHeapMap)
      (privAddrs refsRest : List (BitVec 64)) (m : Mem 64) (K : Mem 64 → Prop),
      (done.length + rest.length) * 24 ≤ 2 ^ 64 →
      SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty []
        (sfMapSlotHandles rest ++ refsRest)
        ((lkExprMapHdrMem mp es cap len ⋆ lkExprMapEntriesMem es (done ++ rest)) ⋆ P) kept m →
      sfExprMapClearSlotsGenSpec rt es (lkExprMapHdrMem mp es cap len) done rest m K →
      sfExprMapClearSlotsGenSpec rt es (lkExprMapHdrMem mp es cap len) done rest m (fun m' =>
        K m' ∧
        ∃ H' Hpriv' privAddrs' done',
          done'.length = done.length + rest.length ∧
          H ⊆_heap H' ∧
          SfLiveDecState rt H' Hpriv' privAddrs' LkHeapMap.empty [] refsRest
            ((lkExprMapHdrMem mp es cap len ⋆ lkExprMapEntriesMem es done') ⋆ P) kept m' ∧
          ∀ q cq, (q = es ∨ ∀ mP, P mP → q ∈ mP) →
            (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
            ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m' → live1 q = some cq)
  | done, [], H, Hpriv, privAddrs, refsRest, m, K, _, st, hK => by
    dsimp only [sfExprMapClearSlotsGenSpec] at hK ⊢
    refine ⟨hK, H, Hpriv, privAddrs, done, by simp, lkHeapLe_refl_d H,
      by simpa [sfMapSlotHandles, List.append_nil] using st,
      fun _ _ _ hq0 _ _ _ h1 => hq0 _ _ _ h1⟩
  | done, e :: rest, H, Hpriv, privAddrs, refsRest, m, K, hfit, st, hCl => by
    dsimp only [sfExprMapClearSlotsGenSpec] at hCl ⊢
    by_cases hu : e.state = 1#32
    · rw [ite_eq_left hu] at hCl ⊢
      have hne : done ++ e :: rest ≠ [] := by intro h; cases done <;> cases h
      have hesMem : ∀ mE, lkExprMapEntriesMem es (done ++ e :: rest) mE → es ∈ mE := by
        cases hlst : done ++ e :: rest with
        | nil => exact absurd hlst hne
        | cons x xs => exact fun _ => lkExprMapEntriesMem_mem_base
      have hQmem : ∀ q, (q = es ∨ ∀ mP, P mP → q ∈ mP) →
          ∀ mF, ((lkExprMapHdrMem mp es cap len ⋆ lkExprMapEntriesMem es (done ++ e :: rest)) ⋆ P)
            mF → q ∈ mF := by
        rintro q (rfl | hq) mF hmF
        · exact sep_mem_of_left hmF fun _ hL => sep_mem_of_right hL hesMem
        · exact sep_mem_of_right hmF hq
      have st0 : SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty []
          (e.key :: e.val :: (sfMapSlotHandles rest ++ refsRest))
          ((lkExprMapHdrMem mp es cap len ⋆ lkExprMapEntriesMem es (done ++ e :: rest)) ⋆ P)
          kept m :=
        sfLiveDecState_cast_refs (by rw [sfMapSlotHandles_cons_used hu]; rfl) st
      refine sfDecGenSpec_mono _ _ _ _ _ _ (sfDecGenSpec_pres_live st0 hCl) ?_
      rintro ⟨_, ⟨⟩⟩ m1 ⟨⟨F1, hm1F, hDec2⟩, H1, Hpriv1, privAddrs1, hLe1, st1, hLive1⟩
      refine ⟨F1, hm1F, sfDecGenSpec_mono _ _ _ _ _ _ (sfDecGenSpec_pres_live st1 hDec2) ?_⟩
      rintro ⟨_, ⟨⟩⟩ m2 ⟨⟨F2, hm2F, hk3⟩, H2, Hpriv2, privAddrs2, hLe2, st2, hLive2⟩
      obtain ⟨mA1, mR1, hu1, hd1, hA1, hR1⟩ := sep_iff.mp (by fperm hm2F :
        ((lkExprMapHdrMem mp es cap len ⋆ lkExprMapEntriesMem es (done ++ e :: rest)) ⋆ F2) m2)
      obtain ⟨mA2, mR2, hu2, hd2, hA2, hR2⟩ := sep_iff.mp (by fperm st2.mem :
        ((lkExprMapHdrMem mp es cap len ⋆ lkExprMapEntriesMem es (done ++ e :: rest)) ⋆
         (LkLiveHeapExtCoreDel rt H2 [] ⋆ lkHeapObjsMem Hpriv2 privAddrs2 ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ P)) m2)
      have hfitL : (done ++ e :: rest).length * 24 ≤ 2 ^ 64 := by
        simp only [List.length_append, List.length_cons] at hfit ⊢; omega
      have hDomA := sep_dom_eq_of_parts
        (A := lkExprMapHdrMem mp es cap len) (B := lkExprMapEntriesMem es (done ++ e :: rest))
        (fun m1 m2 h1 h2 => region_dom_eq m1 m2
          (lkExprMapHdrMem_region24_d h1) (lkExprMapHdrMem_region24_d h2))
        (fun m1 m2 h1 h2 => region_dom_eq m1 m2
          (lkExprMapEntriesMem_region hfitL h1) (lkExprMapEntriesMem_region hfitL h2))
      have hREq : mR1 = mR2 := sep_same_dom_compl_eq hDomA hu1 hd1 hA1 hu2 hd2 hA2
      subst hREq
      refine ⟨Eq mR1, by
        have t := sep_iff.mpr ⟨mA2, mR1, hu2, hd2, hA2, rfl⟩; fperm t, fun m3 hm3 => ?_⟩
      have hCl3 := hk3 m3 (by
        have t := sep_mono_r (fun _ h => h ▸ hR1) (by fperm hm3 :
          ((lkExprMapHdrMem mp es cap len ⋆
            lkExprMapEntriesMem es (done ++ LkExprMapEntryVal.empty :: rest)) ⋆ Eq mR1) m3)
        fperm t)
      obtain ⟨st3, hLive3⟩ := sfLiveDecState_replace_frame st2 hDisjP
        (sep_iff.mpr ⟨mA2, mR1, hu2, hd2, hA2, rfl⟩) hR2 (by fperm hm3)
      have st3' : SfLiveDecState rt H2 Hpriv2 privAddrs2 LkHeapMap.empty []
          (sfMapSlotHandles rest ++ refsRest)
          ((lkExprMapHdrMem mp es cap len ⋆
            lkExprMapEntriesMem es ((done ++ [LkExprMapEntryVal.empty]) ++ rest)) ⋆ P)
          kept m3 :=
        sfLiveDecState_cast_P (by simp [List.append_assoc]) st3
      have hfitN : ((done ++ [LkExprMapEntryVal.empty]).length + rest.length) * 24 ≤ 2 ^ 64 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hfit ⊢; omega
      refine sfExprMapClearSlotsGenSpec_mono rt es _ _ _ _ _ _ ?_
        (sfExprMapClearSlotsGenSpec_pres_live hDisjP (done ++ [LkExprMapEntryVal.empty]) rest
          H2 Hpriv2 privAddrs2 refsRest m3 K hfitN st3' hCl3)
      rintro m4 ⟨hK4, H4, Hpriv4, privAddrs4, done', hlen4, hLe4, st4, hLive4⟩
      refine ⟨hK4, H4, Hpriv4, privAddrs4, done', ?_,
        lkHeapLe_trans_d (lkHeapLe_trans_d hLe1 hLe2) hLe4, st4, fun q cq hq hq0 => ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil] at hlen4 ⊢; omega
      · exact hLive4 q cq hq
          (hLive3 q cq (hLive2 q cq (hQmem q hq) (hLive1 q cq (hQmem q hq) hq0)))
    · rw [ite_eq_right hu] at hCl ⊢
      have st' : SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty []
          (sfMapSlotHandles rest ++ refsRest)
          ((lkExprMapHdrMem mp es cap len ⋆ lkExprMapEntriesMem es ((done ++ [e]) ++ rest)) ⋆ P)
          kept m :=
        sfLiveDecState_cast_P (by simp [List.append_assoc])
          (sfLiveDecState_cast_refs (by rw [sfMapSlotHandles_cons_unused hu]) st)
      have hfitN : ((done ++ [e]).length + rest.length) * 24 ≤ 2 ^ 64 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hfit ⊢; omega
      refine sfExprMapClearSlotsGenSpec_mono rt es _ _ _ _ _ _ ?_
        (sfExprMapClearSlotsGenSpec_pres_live hDisjP (done ++ [e]) rest
          H Hpriv privAddrs refsRest m K hfitN st' hCl)
      rintro m4 ⟨hK4, H4, Hpriv4, privAddrs4, done', hlen4, hLe4, st4, hLive4⟩
      exact ⟨hK4, H4, Hpriv4, privAddrs4, done', by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen4 ⊢; omega,
        hLe4, st4, hLive4⟩

/-- `lk_expr_map_destroy(rt, mp)` preserves `SfLiveDecState` across BOTH empty (`es = 0#64`) and
**populated** (`es ≠ 0#64`, `e.state = 1#32`) maps: genuinely `lk_dec`'s every occupied
`(key, val)`, frees the backing array `es`, zeroes the 24B header, and preserves `H ⊆_heap H'`,
`P`, `kept`, and `live` on every `q ∈ P`! -/
theorem sfExprMapDestroyGenSpec_pres_live {rt mp es cap len : BitVec 64} {hs : List (BitVec 64)}
    {H Hpriv : LkHeapMap} {privAddrs refsRest : List (BitVec 64)} {P : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post []}
    (hDisjP : ∀ bp ∈ kept, ∀ mP, P mP → bp.2 ∈ mP)
    (hlvEs : es ≠ 0#64 → ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m →
      live es = some (allocCap (cap.toNat * 24)))
    (st : SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty [] (hs ++ refsRest)
      (sfLiveExprMapAt mp es cap len hs ⋆ P) kept m)
    (hDest : sfExprMapDestroyGenSpec (rt, mp, ()) m Q (fun _ _ _ _ => False)) :
    sfExprMapDestroyGenSpec (rt, mp, ()) m
      (fun () m' => Q () m' ∧
        ∃ H' Hpriv' privAddrs',
          H ⊆_heap H' ∧
          SfLiveDecState rt H' Hpriv' privAddrs' LkHeapMap.empty [] refsRest
            (lkExprMapHdrMem mp 0#64 0#64 0#64 ⋆ P) kept m' ∧
          ∀ q cq, (∀ mP, P mP → q ∈ mP) →
            (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
            ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m' → live1 q = some cq)
      (fun _ _ _ _ => False) := by
  rcases hDest with ⟨esD, capD, lenD, RD, hbr⟩
  obtain ⟨mL0, mR0, huL0, hdL0, hL0, hR0⟩ := sep_iff.mp (by fperm st.mem :
    (sfLiveExprMapAt mp es cap len hs ⋆ (LkLiveHeapExtCoreDel rt H [] ⋆
      lkHeapObjsMem Hpriv privAddrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ P)) m)
  dsimp only [sfLiveExprMapAt] at hL0
  by_cases hes : es = 0#64
  · subst hes; simp only [↓reduceIte] at hL0
    rcases hL0 with ⟨rfl, hHdrM⟩
    have hmHdr : (lkExprMapHdrMem mp 0#64 cap len ⋆ (LkLiveHeapExtCoreDel rt H [] ⋆
        lkHeapObjsMem Hpriv privAddrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ P)) m :=
      sep_iff.mpr ⟨mL0, mR0, huL0, hdL0, hHdrM, hR0⟩
    have hesEq : esD = 0#64 := by
      by_cases hd0 : esD = 0#64
      · exact hd0
      · rw [ite_eq_right hd0] at hbr
        rcases hbr with ⟨_, _, _, hmD0, _⟩
        exact sfCell64_agree
          (by unfold lkExprMapHdrMem at hmD0; fperm hmD0)
          (by unfold lkExprMapHdrMem at hmHdr; fperm hmHdr)
    subst hesEq; simp only [↓reduceIte] at hbr
    have hcapEq : capD = cap := sfCell64_agree
      (by unfold lkExprMapHdrMem at hbr; fperm hbr.1)
      (by unfold lkExprMapHdrMem at hmHdr; fperm hmHdr)
    have hlenEq : lenD = len := sfCell64_agree
      (by unfold lkExprMapHdrMem at hbr; fperm hbr.1)
      (by unfold lkExprMapHdrMem at hmHdr; fperm hmHdr)
    subst hcapEq hlenEq
    obtain ⟨mA1, mR1, hu1, hd1, hA1, hR1⟩ := sep_iff.mp hbr.1
    obtain ⟨mA2, mR2, hu2, hd2, hA2, hR2⟩ := sep_iff.mp hmHdr
    have hREq : mR1 = mR2 := sep_same_dom_compl_eq
      (fun m1 m2 h1 h2 => region_dom_eq m1 m2
        (lkExprMapHdrMem_region24_d h1) (lkExprMapHdrMem_region24_d h2))
      hu1 hd1 hA1 hu2 hd2 hA2
    subst hREq
    refine ⟨0#64, capD, lenD, Eq mR1, ?_⟩
    simp only [↓reduceIte]
    refine ⟨sep_iff.mpr ⟨mA2, mR1, hu2, hd2, hA2, rfl⟩, fun m' hm' => ?_⟩
    have st0 : SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty [] refsRest
        (lkExprMapHdrMem mp 0#64 capD lenD ⋆ P) kept m :=
      { st with mem := by fperm hmHdr, disjP := fun bp hbp _ hmX =>
          sep_mem_of_right hmX (hDisjP bp hbp) }
    obtain ⟨st', hLive'⟩ := sfLiveDecState_replace_frame st0 hDisjP
      (sep_iff.mpr ⟨mA2, mR1, hu2, hd2, hA2, rfl⟩) hR2 hm'
    exact ⟨hbr.2 m' (sep_mono_r (fun _ h => h ▸ hR1) hm'), H, Hpriv, privAddrs,
      lkHeapLe_refl_d H, st', fun q cq _ => hLive' q cq⟩
  · rw [ite_eq_right hes] at hL0
    rcases hL0 with ⟨slots, hcap, hle, hfit, hpos, rfl, hmM⟩
    let tail := region (es + BitVec.ofNat 64 (slots.length * 24))
      (allocCap (slots.length * 24) - slots.length * 24)
    have hmAll : (LkLiveHeapExtCoreDel rt H [] ⋆ lkHeapObjsMem Hpriv privAddrs ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆
        ((lkExprMapHdrMem mp es cap len ⋆ lkExprMapEntriesMem es slots) ⋆ (tail ⋆ P))) m := by
      have t := sep_iff.mpr ⟨mL0, mR0, huL0, hdL0, hmM, hR0⟩; fperm t
    have hesEq : esD = es := by
      by_cases hd0 : esD = 0#64
      · rw [ite_eq_left hd0] at hbr
        exact sfCell64_agree
          (by unfold lkExprMapHdrMem at hbr; fperm hbr.1)
          (by unfold lkExprMapHdrMem at hmAll; fperm hmAll)
      · rw [ite_eq_right hd0] at hbr
        rcases hbr with ⟨_, _, _, hmD0, _⟩
        exact sfCell64_agree
          (by unfold lkExprMapHdrMem at hmD0; fperm hmD0)
          (by unfold lkExprMapHdrMem at hmAll; fperm hmAll)
    subst esD; rw [ite_eq_right hes] at hbr
    rcases hbr with ⟨slotsD, hcapD, hltD, hmD, hClD⟩
    have hcapEq : capD = cap := sfCell64_agree
      (by unfold lkExprMapHdrMem at hmD; fperm hmD)
      (by unfold lkExprMapHdrMem at hmAll; fperm hmAll)
    have hlenEq : lenD = len := sfCell64_agree
      (by unfold lkExprMapHdrMem at hmD; fperm hmD)
      (by unfold lkExprMapHdrMem at hmAll; fperm hmAll)
    subst hcapEq hlenEq
    have hSlotsEq : slotsD = slots := lkExprMapEntriesMem_agree (hcapD.symm.trans hcap)
      (by fperm hmD) (by fperm hmAll)
    subst slotsD
    have hDisjTP : ∀ bp ∈ kept, ∀ mTP, (tail ⋆ P) mTP → bp.2 ∈ mTP :=
      fun bp hbp _ hmTP => sep_mem_of_right hmTP (hDisjP bp hbp)
    have st0 : SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty []
        (sfMapSlotHandles slots ++ refsRest)
        ((lkExprMapHdrMem mp es capD lenD ⋆ lkExprMapEntriesMem es ([] ++ slots)) ⋆ (tail ⋆ P))
        kept m :=
      { st with mem := hmAll, disjP := fun bp hbp _ hmX => sep_mem_of_right hmX (hDisjTP bp hbp) }
    refine ⟨es, capD, lenD, RD, ?_⟩
    rw [ite_eq_right hes]
    refine ⟨slots, hcapD, hltD, hmD, sfExprMapClearSlotsGenSpec_mono rt es _ [] slots m _ _ ?_
      (sfExprMapClearSlotsGenSpec_pres_live hDisjTP [] slots H Hpriv privAddrs refsRest m _
        (by simp; omega) st0 hClD)⟩
    rintro m1 ⟨⟨R1, hm1D, hk2⟩, H1, Hpriv1, privAddrs1, done', hlenD', hLe1, st1, hLive1⟩
    simp only [List.length_nil, Nat.zero_add] at hlenD'
    obtain ⟨mA1, mR1, hu1, hd1, hA1, hR1⟩ := sep_iff.mp hm1D
    obtain ⟨mA2, mR2, hu2, hd2, hA2, hR2⟩ := sep_iff.mp (by fperm st1.mem :
      (lkExprMapHdrMem mp es capD lenD ⋆ (LkLiveHeapExtCoreDel rt H1 [] ⋆
        lkHeapObjsMem Hpriv1 privAddrs1 ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        (lkExprMapEntriesMem es done' ⋆ tail ⋆ P))) m1)
    have hREq1 : mR1 = mR2 := sep_same_dom_compl_eq
      (fun m1 m2 h1 h2 => region_dom_eq m1 m2
        (lkExprMapHdrMem_region24_d h1) (lkExprMapHdrMem_region24_d h2))
      hu1 hd1 hA1 hu2 hd2 hA2
    subst hREq1
    refine ⟨Eq mR1, sep_iff.mpr ⟨mA2, mR1, hu2, hd2, hA2, rfl⟩, fun m2 hm2 => ?_⟩
    have hFree2 := hk2 m2 (sep_mono_r (fun _ h => h ▸ hR1) hm2)
    have hDisjETP : ∀ bp ∈ kept, ∀ mX, (lkExprMapEntriesMem es done' ⋆ tail ⋆ P) mX → bp.2 ∈ mX :=
      fun bp hbp _ hmX => sep_mem_of_right hmX (hDisjP bp hbp)
    have st1' : SfLiveDecState rt H1 Hpriv1 privAddrs1 LkHeapMap.empty [] refsRest
        (lkExprMapHdrMem mp es capD lenD ⋆ (lkExprMapEntriesMem es done' ⋆ tail ⋆ P)) kept m1 :=
      { st1 with mem := by fperm st1.mem, disjP := fun bp hbp _ hmX =>
          sep_mem_of_right hmX (hDisjETP bp hbp) }
    obtain ⟨st2, hLive2⟩ := sfLiveDecState_replace_frame st1' hDisjETP
      (sep_iff.mpr ⟨mA2, mR1, hu2, hd2, hA2, rfl⟩) hR2 hm2
    have hReg2 : (LkLiveHeapExtCoreDel rt H1 [] ⋆ lkHeapObjsMem Hpriv1 privAddrs1 ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆
        (region es (allocCap (slots.length * 24)) ⋆
          (lkExprMapHdrMem mp es capD 0#64 ⋆ P))) m2 := by
      have t : ((lkExprMapEntriesMem es done' ⋆ tail) ⋆
          (LkLiveHeapExtCoreDel rt H1 [] ⋆ lkHeapObjsMem Hpriv1 privAddrs1 ⋆
           lkHeapObjsMem LkHeapMap.empty [] ⋆ (lkExprMapHdrMem mp es capD 0#64 ⋆ P))) m2 := by
        fperm st2.mem
      have t2 := sep_mono (P' := region es (allocCap (slots.length * 24))) (fun _ hx => by
        dsimp only [tail] at hx
        rw [← hlenD'] at hx ⊢
        exact reg_merge_d (n1 := done'.length * 24)
          (n2 := allocCap (done'.length * 24) - done'.length * 24)
          (by rw [hlenD']; omega) (by rw [hlenD']; exact hfit)
          (sep_mono (fun _ => lkExprMapEntriesMem_region (by rw [hlenD']; omega)) hx)) t
      fperm t2
    have hDisjHP : ∀ bp ∈ kept, ∀ mX, (lkExprMapHdrMem mp es capD 0#64 ⋆ P) mX → bp.2 ∈ mX :=
      fun bp hbp _ hmX => sep_mem_of_right hmX (hDisjP bp hbp)
    have st2Reg : SfLiveDecState rt H1 Hpriv1 privAddrs1 LkHeapMap.empty [] refsRest
        (region es (allocCap (slots.length * 24)) ⋆ (lkExprMapHdrMem mp es capD 0#64 ⋆ P))
        kept m2 :=
      { st2 with mem := hReg2, disjP := fun bp hbp _ hmX => sep_mem_of_right hmX (hDisjHP bp hbp) }
    have hlvEs2 : ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m2 →
        live es = some (allocCap (slots.length * 24)) :=
      hLive2 es (allocCap (slots.length * 24))
        (hLive1 es (allocCap (slots.length * 24)) (Or.inl rfl) (by rw [← hcap]; exact hlvEs hes))
    refine c0MheapFreeSpec_mono _ _ _ _ _ _
      (sfLiveDecState_free_raw hes hpos hDisjHP hlvEs2 st2Reg hFree2) ?_
    rintro ⟨⟩ m3 ⟨⟨R2, hm3D, hk4⟩, st3, hLive3⟩
    obtain ⟨mB1, mS1, huB1, hdB1, hB1, hS1⟩ := sep_iff.mp hm3D
    obtain ⟨mB2, mS2, huB2, hdB2, hB2, hS2⟩ := sep_iff.mp (by fperm st3.mem :
      (lkExprMapHdrMem mp es capD 0#64 ⋆ (LkLiveHeapExtCoreDel rt H1 [] ⋆
        lkHeapObjsMem Hpriv1 privAddrs1 ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ P)) m3)
    have hSEq : mS1 = mS2 := sep_same_dom_compl_eq
      (fun m1 m2 h1 h2 => region_dom_eq m1 m2
        (lkExprMapHdrMem_region24_d h1) (lkExprMapHdrMem_region24_d h2))
      huB1 hdB1 hB1 huB2 hdB2 hB2
    subst hSEq
    refine ⟨Eq mS1, sep_iff.mpr ⟨mB2, mS1, huB2, hdB2, hB2, rfl⟩, fun m4 hm4 => ?_⟩
    obtain ⟨st4, hLive4⟩ := sfLiveDecState_replace_frame st3 hDisjP
      (sep_iff.mpr ⟨mB2, mS1, huB2, hdB2, hB2, rfl⟩) hS2 hm4
    exact ⟨hk4 m4 (sep_mono_r (fun _ h => h ▸ hS1) hm4), H1, Hpriv1, privAddrs1, hLe1, st4,
      fun q cq hq hq0 => hLive4 q cq (hLive3 q cq (fun _ hmX => sep_mem_of_right hmX hq)
        (hLive2 q cq (hLive1 q cq (Or.inr fun _ hmTP => sep_mem_of_right hmTP hq) hq0)))⟩

/-- `sfExprPsetClearSlotsGenSpec` preserves `SfLiveDecState` across all occupied (`e.state = 1#64`)
and empty/tombstone slots, genuinely `lk_dec`'ing `(e.a, e.b)` and preserving `live` on both `es`
and every `q ∈ P`! -/
theorem sfExprPsetClearSlotsGenSpec_pres_live {rt es sp cap len : BitVec 64} {P : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    (hDisjP : ∀ bp ∈ kept, ∀ mP, P mP → bp.2 ∈ mP) :
    ∀ (done rest : List LkExprPairEntryVal) (H Hpriv : LkHeapMap)
      (privAddrs refsRest : List (BitVec 64)) (m : Mem 64) (K : Mem 64 → Prop),
      (done.length + rest.length) * 32 ≤ 2 ^ 64 →
      SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty []
        (sfPsetSlotHandles rest ++ refsRest)
        ((lkExprPsetHdrMem sp es cap len ⋆ lkExprPsetEntriesMem es (done ++ rest)) ⋆ P) kept m →
      sfExprPsetClearSlotsGenSpec rt es (lkExprPsetHdrMem sp es cap len) done rest m K →
      sfExprPsetClearSlotsGenSpec rt es (lkExprPsetHdrMem sp es cap len) done rest m (fun m' =>
        K m' ∧
        ∃ H' Hpriv' privAddrs' done',
          done'.length = done.length + rest.length ∧
          H ⊆_heap H' ∧
          SfLiveDecState rt H' Hpriv' privAddrs' LkHeapMap.empty [] refsRest
            ((lkExprPsetHdrMem sp es cap len ⋆ lkExprPsetEntriesMem es done') ⋆ P) kept m' ∧
          ∀ q cq, (q = es ∨ ∀ mP, P mP → q ∈ mP) →
            (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
            ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m' → live1 q = some cq)
  | done, [], H, Hpriv, privAddrs, refsRest, m, K, _, st, hK => by
    dsimp only [sfExprPsetClearSlotsGenSpec] at hK ⊢
    refine ⟨hK, H, Hpriv, privAddrs, done, by simp, lkHeapLe_refl_d H,
      by simpa [sfPsetSlotHandles, List.append_nil] using st,
      fun _ _ _ hq0 _ _ _ h1 => hq0 _ _ _ h1⟩
  | done, e :: rest, H, Hpriv, privAddrs, refsRest, m, K, hfit, st, hCl => by
    dsimp only [sfExprPsetClearSlotsGenSpec] at hCl ⊢
    by_cases hu : e.state = 1#64
    · rw [ite_eq_left hu] at hCl ⊢
      have hne : done ++ e :: rest ≠ [] := by intro h; cases done <;> cases h
      have hesMem : ∀ mE, lkExprPsetEntriesMem es (done ++ e :: rest) mE → es ∈ mE := by
        cases hlst : done ++ e :: rest with
        | nil => exact absurd hlst hne
        | cons x xs => exact fun _ => lkExprPsetEntriesMem_mem_base
      have hQmem : ∀ q, (q = es ∨ ∀ mP, P mP → q ∈ mP) →
          ∀ mF, ((lkExprPsetHdrMem sp es cap len ⋆
            lkExprPsetEntriesMem es (done ++ e :: rest)) ⋆ P) mF → q ∈ mF := by
        rintro q (rfl | hq) mF hmF
        · exact sep_mem_of_left hmF fun _ hL => sep_mem_of_right hL hesMem
        · exact sep_mem_of_right hmF hq
      have st0 : SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty []
          (e.a :: e.b :: (sfPsetSlotHandles rest ++ refsRest))
          ((lkExprPsetHdrMem sp es cap len ⋆ lkExprPsetEntriesMem es (done ++ e :: rest)) ⋆ P)
          kept m :=
        sfLiveDecState_cast_refs (by rw [sfPsetSlotHandles_cons_used hu]; rfl) st
      refine sfDecGenSpec_mono _ _ _ _ _ _ (sfDecGenSpec_pres_live st0 hCl) ?_
      rintro ⟨_, ⟨⟩⟩ m1 ⟨⟨F1, hm1F, hDec2⟩, H1, Hpriv1, privAddrs1, hLe1, st1, hLive1⟩
      refine ⟨F1, hm1F, sfDecGenSpec_mono _ _ _ _ _ _ (sfDecGenSpec_pres_live st1 hDec2) ?_⟩
      rintro ⟨_, ⟨⟩⟩ m2 ⟨⟨F2, hm2F, hk3⟩, H2, Hpriv2, privAddrs2, hLe2, st2, hLive2⟩
      obtain ⟨mA1, mR1, hu1, hd1, hA1, hR1⟩ := sep_iff.mp (by fperm hm2F :
        ((lkExprPsetHdrMem sp es cap len ⋆ lkExprPsetEntriesMem es (done ++ e :: rest)) ⋆ F2) m2)
      obtain ⟨mA2, mR2, hu2, hd2, hA2, hR2⟩ := sep_iff.mp (by fperm st2.mem :
        ((lkExprPsetHdrMem sp es cap len ⋆ lkExprPsetEntriesMem es (done ++ e :: rest)) ⋆
         (LkLiveHeapExtCoreDel rt H2 [] ⋆ lkHeapObjsMem Hpriv2 privAddrs2 ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ P)) m2)
      have hfitL : (done ++ e :: rest).length * 32 ≤ 2 ^ 64 := by
        simp only [List.length_append, List.length_cons] at hfit ⊢; omega
      have hDomA := sep_dom_eq_of_parts
        (A := lkExprPsetHdrMem sp es cap len) (B := lkExprPsetEntriesMem es (done ++ e :: rest))
        (fun m1 m2 h1 h2 => region_dom_eq m1 m2
          (lkExprPsetHdrMem_region24_d h1) (lkExprPsetHdrMem_region24_d h2))
        (fun m1 m2 h1 h2 => region_dom_eq m1 m2
          (lkExprPsetEntriesMem_region hfitL h1) (lkExprPsetEntriesMem_region hfitL h2))
      have hREq : mR1 = mR2 := sep_same_dom_compl_eq hDomA hu1 hd1 hA1 hu2 hd2 hA2
      subst hREq
      refine ⟨Eq mR1, by
        have t := sep_iff.mpr ⟨mA2, mR1, hu2, hd2, hA2, rfl⟩; fperm t, fun m3 hm3 => ?_⟩
      have hCl3 := hk3 m3 (by
        have t := sep_mono_r (fun _ h => h ▸ hR1) (by fperm hm3 :
          ((lkExprPsetHdrMem sp es cap len ⋆
            lkExprPsetEntriesMem es (done ++ LkExprPairEntryVal.empty :: rest)) ⋆ Eq mR1) m3)
        fperm t)
      obtain ⟨st3, hLive3⟩ := sfLiveDecState_replace_frame st2 hDisjP
        (sep_iff.mpr ⟨mA2, mR1, hu2, hd2, hA2, rfl⟩) hR2 (by fperm hm3)
      have st3' : SfLiveDecState rt H2 Hpriv2 privAddrs2 LkHeapMap.empty []
          (sfPsetSlotHandles rest ++ refsRest)
          ((lkExprPsetHdrMem sp es cap len ⋆
            lkExprPsetEntriesMem es ((done ++ [LkExprPairEntryVal.empty]) ++ rest)) ⋆ P)
          kept m3 :=
        sfLiveDecState_cast_P (by simp [List.append_assoc]) st3
      have hfitN : ((done ++ [LkExprPairEntryVal.empty]).length + rest.length) * 32 ≤ 2 ^ 64 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hfit ⊢; omega
      refine sfExprPsetClearSlotsGenSpec_mono rt es _ _ _ _ _ _ ?_
        (sfExprPsetClearSlotsGenSpec_pres_live hDisjP (done ++ [LkExprPairEntryVal.empty]) rest
          H2 Hpriv2 privAddrs2 refsRest m3 K hfitN st3' hCl3)
      rintro m4 ⟨hK4, H4, Hpriv4, privAddrs4, done', hlen4, hLe4, st4, hLive4⟩
      refine ⟨hK4, H4, Hpriv4, privAddrs4, done', ?_,
        lkHeapLe_trans_d (lkHeapLe_trans_d hLe1 hLe2) hLe4, st4, fun q cq hq hq0 => ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil] at hlen4 ⊢; omega
      · exact hLive4 q cq hq
          (hLive3 q cq (hLive2 q cq (hQmem q hq) (hLive1 q cq (hQmem q hq) hq0)))
    · rw [ite_eq_right hu] at hCl ⊢
      have st' : SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty []
          (sfPsetSlotHandles rest ++ refsRest)
          ((lkExprPsetHdrMem sp es cap len ⋆ lkExprPsetEntriesMem es ((done ++ [e]) ++ rest)) ⋆ P)
          kept m :=
        sfLiveDecState_cast_P (by simp [List.append_assoc])
          (sfLiveDecState_cast_refs (by rw [sfPsetSlotHandles_cons_unused hu]) st)
      have hfitN : ((done ++ [e]).length + rest.length) * 32 ≤ 2 ^ 64 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hfit ⊢; omega
      refine sfExprPsetClearSlotsGenSpec_mono rt es _ _ _ _ _ _ ?_
        (sfExprPsetClearSlotsGenSpec_pres_live hDisjP (done ++ [e]) rest
          H Hpriv privAddrs refsRest m K hfitN st' hCl)
      rintro m4 ⟨hK4, H4, Hpriv4, privAddrs4, done', hlen4, hLe4, st4, hLive4⟩
      exact ⟨hK4, H4, Hpriv4, privAddrs4, done', by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen4 ⊢; omega,
        hLe4, st4, hLive4⟩

/-- `lk_expr_pset_destroy(rt, sp)` preserves `SfLiveDecState` across BOTH empty (`es = 0#64`) and
**populated** (`es ≠ 0#64`, `e.state = 1#64`) pair sets! -/
theorem sfExprPsetDestroyGenSpec_pres_live {rt sp es cap len : BitVec 64} {hs : List (BitVec 64)}
    {H Hpriv : LkHeapMap} {privAddrs refsRest : List (BitVec 64)} {P : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post []}
    (hDisjP : ∀ bp ∈ kept, ∀ mP, P mP → bp.2 ∈ mP)
    (hlvEs : es ≠ 0#64 → ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m →
      live es = some (allocCap (cap.toNat * 32)))
    (st : SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty [] (hs ++ refsRest)
      (sfLiveExprPsetAt sp es cap len hs ⋆ P) kept m)
    (hDest : sfExprPsetDestroyGenSpec (rt, sp, ()) m Q (fun _ _ _ _ => False)) :
    sfExprPsetDestroyGenSpec (rt, sp, ()) m
      (fun () m' => Q () m' ∧
        ∃ H' Hpriv' privAddrs',
          H ⊆_heap H' ∧
          SfLiveDecState rt H' Hpriv' privAddrs' LkHeapMap.empty [] refsRest
            (lkExprPsetHdrMem sp 0#64 0#64 0#64 ⋆ P) kept m' ∧
          ∀ q cq, (∀ mP, P mP → q ∈ mP) →
            (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
            ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m' → live1 q = some cq)
      (fun _ _ _ _ => False) := by
  rcases hDest with ⟨esD, capD, lenD, RD, hbr⟩
  obtain ⟨mL0, mR0, huL0, hdL0, hL0, hR0⟩ := sep_iff.mp (by fperm st.mem :
    (sfLiveExprPsetAt sp es cap len hs ⋆ (LkLiveHeapExtCoreDel rt H [] ⋆
      lkHeapObjsMem Hpriv privAddrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ P)) m)
  dsimp only [sfLiveExprPsetAt] at hL0
  by_cases hes : es = 0#64
  · subst hes; simp only [↓reduceIte] at hL0
    rcases hL0 with ⟨rfl, hHdrM⟩
    have hmHdr : (lkExprPsetHdrMem sp 0#64 cap len ⋆ (LkLiveHeapExtCoreDel rt H [] ⋆
        lkHeapObjsMem Hpriv privAddrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ P)) m :=
      sep_iff.mpr ⟨mL0, mR0, huL0, hdL0, hHdrM, hR0⟩
    have hesEq : esD = 0#64 := by
      by_cases hd0 : esD = 0#64
      · exact hd0
      · rw [ite_eq_right hd0] at hbr
        rcases hbr with ⟨_, _, _, hmD0, _⟩
        exact sfCell64_agree
          (by unfold lkExprPsetHdrMem at hmD0; fperm hmD0)
          (by unfold lkExprPsetHdrMem at hmHdr; fperm hmHdr)
    subst hesEq; simp only [↓reduceIte] at hbr
    have hcapEq : capD = cap := sfCell64_agree
      (by unfold lkExprPsetHdrMem at hbr; fperm hbr.1)
      (by unfold lkExprPsetHdrMem at hmHdr; fperm hmHdr)
    have hlenEq : lenD = len := sfCell64_agree
      (by unfold lkExprPsetHdrMem at hbr; fperm hbr.1)
      (by unfold lkExprPsetHdrMem at hmHdr; fperm hmHdr)
    subst hcapEq hlenEq
    obtain ⟨mA1, mR1, hu1, hd1, hA1, hR1⟩ := sep_iff.mp hbr.1
    obtain ⟨mA2, mR2, hu2, hd2, hA2, hR2⟩ := sep_iff.mp hmHdr
    have hREq : mR1 = mR2 := sep_same_dom_compl_eq
      (fun m1 m2 h1 h2 => region_dom_eq m1 m2
        (lkExprPsetHdrMem_region24_d h1) (lkExprPsetHdrMem_region24_d h2))
      hu1 hd1 hA1 hu2 hd2 hA2
    subst hREq
    refine ⟨0#64, capD, lenD, Eq mR1, ?_⟩
    simp only [↓reduceIte]
    refine ⟨sep_iff.mpr ⟨mA2, mR1, hu2, hd2, hA2, rfl⟩, fun m' hm' => ?_⟩
    have st0 : SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty [] refsRest
        (lkExprPsetHdrMem sp 0#64 capD lenD ⋆ P) kept m :=
      { st with mem := by fperm hmHdr, disjP := fun bp hbp _ hmX =>
          sep_mem_of_right hmX (hDisjP bp hbp) }
    obtain ⟨st', hLive'⟩ := sfLiveDecState_replace_frame st0 hDisjP
      (sep_iff.mpr ⟨mA2, mR1, hu2, hd2, hA2, rfl⟩) hR2 hm'
    exact ⟨hbr.2 m' (sep_mono_r (fun _ h => h ▸ hR1) hm'), H, Hpriv, privAddrs,
      lkHeapLe_refl_d H, st', fun q cq _ => hLive' q cq⟩
  · rw [ite_eq_right hes] at hL0
    rcases hL0 with ⟨slots, hcap, hle, hfit, hpos, rfl, hmM⟩
    let tail := region (es + BitVec.ofNat 64 (slots.length * 32))
      (allocCap (slots.length * 32) - slots.length * 32)
    have hmAll : (LkLiveHeapExtCoreDel rt H [] ⋆ lkHeapObjsMem Hpriv privAddrs ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆
        ((lkExprPsetHdrMem sp es cap len ⋆ lkExprPsetEntriesMem es slots) ⋆ (tail ⋆ P))) m := by
      have t := sep_iff.mpr ⟨mL0, mR0, huL0, hdL0, hmM, hR0⟩; fperm t
    have hesEq : esD = es := by
      by_cases hd0 : esD = 0#64
      · rw [ite_eq_left hd0] at hbr
        exact sfCell64_agree
          (by unfold lkExprPsetHdrMem at hbr; fperm hbr.1)
          (by unfold lkExprPsetHdrMem at hmAll; fperm hmAll)
      · rw [ite_eq_right hd0] at hbr
        rcases hbr with ⟨_, _, _, hmD0, _⟩
        exact sfCell64_agree
          (by unfold lkExprPsetHdrMem at hmD0; fperm hmD0)
          (by unfold lkExprPsetHdrMem at hmAll; fperm hmAll)
    subst esD; rw [ite_eq_right hes] at hbr
    rcases hbr with ⟨slotsD, hcapD, hltD, hmD, hClD⟩
    have hcapEq : capD = cap := sfCell64_agree
      (by unfold lkExprPsetHdrMem at hmD; fperm hmD)
      (by unfold lkExprPsetHdrMem at hmAll; fperm hmAll)
    have hlenEq : lenD = len := sfCell64_agree
      (by unfold lkExprPsetHdrMem at hmD; fperm hmD)
      (by unfold lkExprPsetHdrMem at hmAll; fperm hmAll)
    subst hcapEq hlenEq
    have hSlotsEq : slotsD = slots := lkExprPsetEntriesMem_agree (hcapD.symm.trans hcap)
      (by fperm hmD) (by fperm hmAll)
    subst slotsD
    have hDisjTP : ∀ bp ∈ kept, ∀ mTP, (tail ⋆ P) mTP → bp.2 ∈ mTP :=
      fun bp hbp _ hmTP => sep_mem_of_right hmTP (hDisjP bp hbp)
    have st0 : SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty []
        (sfPsetSlotHandles slots ++ refsRest)
        ((lkExprPsetHdrMem sp es capD lenD ⋆ lkExprPsetEntriesMem es ([] ++ slots)) ⋆ (tail ⋆ P))
        kept m :=
      { st with mem := hmAll, disjP := fun bp hbp _ hmX => sep_mem_of_right hmX (hDisjTP bp hbp) }
    refine ⟨es, capD, lenD, RD, ?_⟩
    rw [ite_eq_right hes]
    refine ⟨slots, hcapD, hltD, hmD, sfExprPsetClearSlotsGenSpec_mono rt es _ [] slots m _ _ ?_
      (sfExprPsetClearSlotsGenSpec_pres_live hDisjTP [] slots H Hpriv privAddrs refsRest m _
        (by simp; omega) st0 hClD)⟩
    rintro m1 ⟨⟨R1, hm1D, hk2⟩, H1, Hpriv1, privAddrs1, done', hlenD', hLe1, st1, hLive1⟩
    simp only [List.length_nil, Nat.zero_add] at hlenD'
    obtain ⟨mA1, mR1, hu1, hd1, hA1, hR1⟩ := sep_iff.mp hm1D
    obtain ⟨mA2, mR2, hu2, hd2, hA2, hR2⟩ := sep_iff.mp (by fperm st1.mem :
      (lkExprPsetHdrMem sp es capD lenD ⋆ (LkLiveHeapExtCoreDel rt H1 [] ⋆
        lkHeapObjsMem Hpriv1 privAddrs1 ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        (lkExprPsetEntriesMem es done' ⋆ tail ⋆ P))) m1)
    have hREq1 : mR1 = mR2 := sep_same_dom_compl_eq
      (fun m1 m2 h1 h2 => region_dom_eq m1 m2
        (lkExprPsetHdrMem_region24_d h1) (lkExprPsetHdrMem_region24_d h2))
      hu1 hd1 hA1 hu2 hd2 hA2
    subst hREq1
    refine ⟨Eq mR1, sep_iff.mpr ⟨mA2, mR1, hu2, hd2, hA2, rfl⟩, fun m2 hm2 => ?_⟩
    have hFree2 := hk2 m2 (sep_mono_r (fun _ h => h ▸ hR1) hm2)
    have hDisjETP : ∀ bp ∈ kept, ∀ mX,
        (lkExprPsetEntriesMem es done' ⋆ tail ⋆ P) mX → bp.2 ∈ mX :=
      fun bp hbp _ hmX => sep_mem_of_right hmX (hDisjP bp hbp)
    have st1' : SfLiveDecState rt H1 Hpriv1 privAddrs1 LkHeapMap.empty [] refsRest
        (lkExprPsetHdrMem sp es capD lenD ⋆ (lkExprPsetEntriesMem es done' ⋆ tail ⋆ P)) kept m1 :=
      { st1 with mem := by fperm st1.mem, disjP := fun bp hbp _ hmX =>
          sep_mem_of_right hmX (hDisjETP bp hbp) }
    obtain ⟨st2, hLive2⟩ := sfLiveDecState_replace_frame st1' hDisjETP
      (sep_iff.mpr ⟨mA2, mR1, hu2, hd2, hA2, rfl⟩) hR2 hm2
    have hReg2 : (LkLiveHeapExtCoreDel rt H1 [] ⋆ lkHeapObjsMem Hpriv1 privAddrs1 ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆
        (region es (allocCap (slots.length * 32)) ⋆
          (lkExprPsetHdrMem sp es capD 0#64 ⋆ P))) m2 := by
      have t : ((lkExprPsetEntriesMem es done' ⋆ tail) ⋆
          (LkLiveHeapExtCoreDel rt H1 [] ⋆ lkHeapObjsMem Hpriv1 privAddrs1 ⋆
           lkHeapObjsMem LkHeapMap.empty [] ⋆ (lkExprPsetHdrMem sp es capD 0#64 ⋆ P))) m2 := by
        fperm st2.mem
      have t2 := sep_mono (P' := region es (allocCap (slots.length * 32))) (fun _ hx => by
        dsimp only [tail] at hx
        rw [← hlenD'] at hx ⊢
        exact reg_merge_d (n1 := done'.length * 32)
          (n2 := allocCap (done'.length * 32) - done'.length * 32)
          (by rw [hlenD']; omega) (by rw [hlenD']; exact hfit)
          (sep_mono (fun _ => lkExprPsetEntriesMem_region (by rw [hlenD']; omega)) hx)) t
      fperm t2
    have hDisjHP : ∀ bp ∈ kept, ∀ mX, (lkExprPsetHdrMem sp es capD 0#64 ⋆ P) mX → bp.2 ∈ mX :=
      fun bp hbp _ hmX => sep_mem_of_right hmX (hDisjP bp hbp)
    have st2Reg : SfLiveDecState rt H1 Hpriv1 privAddrs1 LkHeapMap.empty [] refsRest
        (region es (allocCap (slots.length * 32)) ⋆ (lkExprPsetHdrMem sp es capD 0#64 ⋆ P))
        kept m2 :=
      { st2 with mem := hReg2, disjP := fun bp hbp _ hmX => sep_mem_of_right hmX (hDisjHP bp hbp) }
    have hlvEs2 : ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m2 →
        live es = some (allocCap (slots.length * 32)) :=
      hLive2 es (allocCap (slots.length * 32))
        (hLive1 es (allocCap (slots.length * 32)) (Or.inl rfl) (by rw [← hcap]; exact hlvEs hes))
    refine c0MheapFreeSpec_mono _ _ _ _ _ _
      (sfLiveDecState_free_raw hes hpos hDisjHP hlvEs2 st2Reg hFree2) ?_
    rintro ⟨⟩ m3 ⟨⟨R2, hm3D, hk4⟩, st3, hLive3⟩
    obtain ⟨mB1, mS1, huB1, hdB1, hB1, hS1⟩ := sep_iff.mp hm3D
    obtain ⟨mB2, mS2, huB2, hdB2, hB2, hS2⟩ := sep_iff.mp (by fperm st3.mem :
      (lkExprPsetHdrMem sp es capD 0#64 ⋆ (LkLiveHeapExtCoreDel rt H1 [] ⋆
        lkHeapObjsMem Hpriv1 privAddrs1 ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ P)) m3)
    have hSEq : mS1 = mS2 := sep_same_dom_compl_eq
      (fun m1 m2 h1 h2 => region_dom_eq m1 m2
        (lkExprPsetHdrMem_region24_d h1) (lkExprPsetHdrMem_region24_d h2))
      huB1 hdB1 hB1 huB2 hdB2 hB2
    subst hSEq
    refine ⟨Eq mS1, sep_iff.mpr ⟨mB2, mS1, huB2, hdB2, hB2, rfl⟩, fun m4 hm4 => ?_⟩
    obtain ⟨st4, hLive4⟩ := sfLiveDecState_replace_frame st3 hDisjP
      (sep_iff.mpr ⟨mB2, mS1, huB2, hdB2, hB2, rfl⟩) hS2 hm4
    exact ⟨hk4 m4 (sep_mono_r (fun _ h => h ▸ hS1) hm4), H1, Hpriv1, privAddrs1, hLe1, st4,
      fun q cq hq hq0 => hLive4 q cq (hLive3 q cq (fun _ hmX => sep_mem_of_right hmX hq)
        (hLive2 q cq (hLive1 q cq (Or.inr fun _ hmTP => sep_mem_of_right hmTP hq) hq0)))⟩

end

/-! ## 4. Full Populated-Cache `sfTcStateDestroyGenSpec_pres_live` & `sfTcStateExtFrameOk_real` -/

private theorem array64_elem_cell {base : BitVec 64} :
    ∀ {xs : List (BitVec 64)} {q : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64},
      q ∈ xs → (array64 base xs ⋆ R) m →
      ∃ i < xs.length, (cell64 (base + BitVec.ofNat 64 (i * 8)) q ⋆ fun _ => True) m
  | [], _, _, _, hmem, _ => by cases hmem
  | x :: tl, q, R, m, hmem, hm => by
    rw [array64_cons] at hm
    rcases List.mem_cons.mp hmem with rfl | htl
    · refine ⟨0, Nat.zero_lt_succ _, ?_⟩
      simp only [Nat.zero_mul, BitVec.add_zero]
      exact sep_mono_r (fun _ _ => trivial) (by fperm hm : (cell64 base q ⋆ _) m)
    · obtain ⟨i, hi, hc⟩ := array64_elem_cell htl
        (by fperm hm : (array64 (base + 8#64) tl ⋆ (cell64 base x ⋆ R)) m)
      refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
      have haddr : base + 8#64 + BitVec.ofNat 64 (i * 8) =
          base + BitVec.ofNat 64 ((i + 1) * 8) := by
        rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 (i * 8) =
          BitVec.ofNat 64 ((i + 1) * 8) by
            apply BitVec.eq_of_toNat_eq; simp [Nat.add_mul, Nat.add_comm]]
      rwa [haddr] at hc

private theorem sfPrivChildRefs_pos_witness {Hpriv : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {q : BitVec 64},
      0 < sfPrivChildRefs Hpriv addrs q →
      ∃ p ∈ addrs, ∃ o, Hpriv p = some o ∧ q ∈ o.pay.children
  | [], _, h => by simp [sfPrivChildRefs] at h
  | a :: tl, q, h => by
    unfold sfPrivChildRefs at h
    cases ha : Hpriv a with
    | none =>
      rw [ha, Nat.zero_add] at h
      obtain ⟨p, hp, o, ho, hq⟩ := sfPrivChildRefs_pos_witness h
      exact ⟨p, List.mem_cons_of_mem _ hp, o, ho, hq⟩
    | some o =>
      simp only [ha] at h
      by_cases hc : 0 < o.pay.children.count q
      · exact ⟨a, List.mem_cons_self, o, ha, List.count_pos_iff.mp hc⟩
      · have htl : 0 < sfPrivChildRefs Hpriv tl q := by omega
        obtain ⟨p, hp, o', ho', hq⟩ := sfPrivChildRefs_pos_witness htl
        exact ⟨p, List.mem_cons_of_mem _ hp, o', ho', hq⟩

private theorem lkTcStateClean_region216 {stRaw rt pool ngPfx ngIdx envVer : BitVec 64}
    {m : Mem 64}
    (hm : (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) 0#64 ⋆
      sfNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆
      lkExprMapHdrMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
      lkExprMapHdrMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
      lkExprMapHdrMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
      lkExprMapHdrMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
      lkExprMapHdrMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
      lkExprPsetHdrMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
      lkExprPsetHdrMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
      cell64 (stRaw + 208#64) envVer) m) :
    region stRaw 216 m := by
  have toR : ∀ {A B Q : Mem 64 → Prop}, (∀ mx, A mx → B mx) → (A ⋆ Q) m → (B ⋆ Q) m :=
    fun f h => sep_mono f h
  have r0 := toR (fun _ => cell64_to_region8) (by fperm hm : (cell64 stRaw rt ⋆ _) m)
  have r1 := toR (fun _ => cell64_to_region8) (by fperm r0 : (cell64 (stRaw + 8#64) pool ⋆ _) m)
  have r2 := toR (fun _ => cell64_to_region8) (by fperm r1 : (cell64 (stRaw + 16#64) 0#64 ⋆ _) m)
  have r3 := toR (fun _ => sfNameGenMem_region16_d)
    (by fperm r2 : (sfNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ _) m)
  have r4 := toR (fun _ => lkExprMapHdrMem_region24_d)
    (by fperm r3 : (lkExprMapHdrMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆ _) m)
  have r5 := toR (fun _ => lkExprMapHdrMem_region24_d)
    (by fperm r4 : (lkExprMapHdrMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆ _) m)
  have r6 := toR (fun _ => lkExprMapHdrMem_region24_d)
    (by fperm r5 : (lkExprMapHdrMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆ _) m)
  have r7 := toR (fun _ => lkExprMapHdrMem_region24_d)
    (by fperm r6 : (lkExprMapHdrMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆ _) m)
  have r8 := toR (fun _ => lkExprMapHdrMem_region24_d)
    (by fperm r7 : (lkExprMapHdrMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆ _) m)
  have r9 := toR (fun _ => lkExprPsetHdrMem_region24_d)
    (by fperm r8 : (lkExprPsetHdrMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆ _) m)
  have r10 := toR (fun _ => lkExprPsetHdrMem_region24_d)
    (by fperm r9 : (lkExprPsetHdrMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆ _) m)
  have hr := toR (fun _ => cell64_to_region8)
    (by fperm r10 : (cell64 (stRaw + 208#64) envVer ⋆ _) m)
  have mrg : ∀ {n1 n2 n : Nat} {Q : Mem 64 → Prop},
      n1 + n2 = n → n ≤ 2 ^ 64 →
      ((region stRaw n1 ⋆ region (stRaw + BitVec.ofNat 64 n1) n2) ⋆ Q) m →
      (region stRaw n ⋆ Q) m := fun hs hf h => sep_mono (fun _ hx => reg_merge_d hs hf hx) h
  have h1 := mrg (n1 := 8) (n2 := 8) (n := 16) rfl (by decide) (by fperm hr)
  have h2 := mrg (n1 := 16) (n2 := 8) (n := 24) rfl (by decide) (by fperm h1)
  have h3 := mrg (n1 := 24) (n2 := 16) (n := 40) rfl (by decide) (by fperm h2)
  have h4 := mrg (n1 := 40) (n2 := 24) (n := 64) rfl (by decide) (by fperm h3)
  have h5 := mrg (n1 := 64) (n2 := 24) (n := 88) rfl (by decide) (by fperm h4)
  have h6 := mrg (n1 := 88) (n2 := 24) (n := 112) rfl (by decide) (by fperm h5)
  have h7 := mrg (n1 := 112) (n2 := 24) (n := 136) rfl (by decide) (by fperm h6)
  have h8 := mrg (n1 := 136) (n2 := 24) (n := 160) rfl (by decide) (by fperm h7)
  have h9 := mrg (n1 := 160) (n2 := 24) (n := 184) rfl (by decide) (by fperm h8)
  have h10 := mrg (n1 := 184) (n2 := 24) (n := 208) rfl (by decide) (by fperm h9)
  have h11 : (region stRaw 208 ⋆ region (stRaw + 208#64) 8) m := by fperm h10
  exact reg_merge_d (n1 := 208) (n2 := 8) (n := 216) rfl (by decide) h11

private theorem lkHeapObjsMem_obj_atPtr_true {H0 : LkHeapMap} :
    ∀ {xs : List (BitVec 64)} {a : BitVec 64} {oa : LkHeapObj}
      {R : Mem 64 → Prop} {mx : Mem 64},
      a ∈ xs → H0 a = some oa → (lkHeapObjsMem H0 xs ⋆ R) mx →
      (oa.atPtr a ⋆ fun _ => True) mx
  | [], _, _, _, _, hm, _, _ => by cases hm
  | x :: tl, a, oa, R, mx, ha, hoa, hmx => by
    simp only [lkHeapObjsMem] at hmx
    rcases List.mem_cons.mp ha with rfl | htl
    · rw [hoa] at hmx; dsimp only at hmx
      exact sep_mono_r (fun _ _ => trivial) (by fperm hmx : (oa.atPtr a ⋆ _) mx)
    · exact lkHeapObjsMem_obj_atPtr_true htl hoa
        (by fperm hmx : (lkHeapObjsMem H0 tl ⋆ _) mx)

private theorem sfTcStateLive_partition_Hpriv {rt : BitVec 64}
    {H Hpriv : LkHeapMap} {privAddrs refs : List (BitVec 64)}
    {StFields P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64}
    (hWf : SfLivePrivHeapWf H Hpriv privAddrs refs)
    (hm : (LkLiveHeapExtCore rt H ⋆ StFields ⋆ lkHeapObjsMem Hpriv privAddrs ⋆ P) m)
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hDisj : ∀ bp ∈ kept, ∀ mSF, (StFields ⋆ P) mSF → bp.2 ∈ mSF)
    (hReachLive : ∀ p cap, SfNonHReach H m refs p → H p = none →
      lkObjExpectedCapAt m p cap →
      ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m → live p = some cap) :
    ∃ (HprivR HprivU : LkHeapMap) (reachAddrs unreachAddrs : List (BitVec 64)),
      SfLiveDecState rt H HprivR reachAddrs LkHeapMap.empty [] refs
        (StFields ⋆ lkHeapObjsMem HprivU unreachAddrs ⋆ P) kept m := by
  let isR : BitVec 64 → Bool := fun p =>
    @decide (SfNonHReach H m refs p) (Classical.propDecidable _)
  let reachAddrs := privAddrs.filter isR
  let unreachAddrs := privAddrs.filter (fun p => !isR p)
  let HprivR : LkHeapMap := fun p => if isR p then Hpriv p else none
  let HprivU : LkHeapMap := fun p => if isR p then none else Hpriv p
  have hDisjH : ∀ p o, Hpriv p = some o → H p = none := by
    intro p o hp
    cases hHp : H p with
    | none => rfl
    | some oH =>
      exfalso
      obtain ⟨mC, mRest, huC, hdC, ⟨regs, live, rm, addrs, dsR, dsC, _, hdom, _, _, _, _, hC⟩,
        hRest⟩ := sep_iff.mp (by fperm hm :
          (LkLiveHeapExtCore rt H ⋆ (lkHeapObjsMem Hpriv privAddrs ⋆ StFields ⋆ P)) m)
      have hmSplit : (lkHeapObjsMem H addrs ⋆ lkHeapObjsMem Hpriv privAddrs ⋆
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
           lkDelStackMem rm [] dsR dsC ⋆ StFields ⋆ P)) m := by
        have t := sep_iff.mpr ⟨mC, mRest, huC, hdC, hC, hRest⟩; fperm t
      exact sep_disjoint_mem_ne (by fperm hmSplit :
          (lkHeapObjsMem H addrs ⋆ (lkHeapObjsMem Hpriv privAddrs ⋆ _)) m)
        (fun _ => lkHeapObjsMem_obj_mem ((hdom p).mp ⟨oH, hHp⟩) hHp)
        (fun _ hx => sep_mem_of_left hx fun _ =>
          lkHeapObjsMem_obj_mem ((hWf.2.1 p).mp ⟨o, hp⟩) hp) rfl
  have hPrivSplit : lkHeapObjsMem Hpriv privAddrs =
      (lkHeapObjsMem HprivR reachAddrs ⋆ lkHeapObjsMem HprivU unreachAddrs) := by
    rw [lkHeapObjsMem_filter_split_d isR privAddrs]
    congr 1
    · exact lkHeapObjsMem_eq_on_d fun x hx => by
        have hfx := (List.mem_filter.mp hx).2; simp [HprivR, hfx]
    · exact lkHeapObjsMem_eq_on_d fun x hx => by
        have hfx := (List.mem_filter.mp hx).2
        have hf : isR x = false := by revert hfx; cases isR x <;> simp
        simp [HprivU, hf]
  have hMemR : (LkLiveHeapExtCoreDel rt H [] ⋆ lkHeapObjsMem HprivR reachAddrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆
      (StFields ⋆ lkHeapObjsMem HprivU unreachAddrs ⋆ P)) m := by
    rw [hPrivSplit] at hm
    have h1 : (LkLiveHeapExtCore rt H ⋆ (lkHeapObjsMem HprivR reachAddrs ⋆
        (StFields ⋆ lkHeapObjsMem HprivU unreachAddrs ⋆ P))) m := by fperm hm
    have h2 := sep_mono (fun _ => extCore_iff_delNil.mp) h1
    simp only [lkHeapObjsMem]; fperm h2
  have hChEq : ∀ q, sfPrivChildRefs HprivR reachAddrs q = sfPrivChildRefs Hpriv reachAddrs q :=
    fun q => sfPrivChildRefs_eq_on_d fun x hx => by
      have hfx := (List.mem_filter.mp hx).2; simp [HprivR, hfx]
  have hDomR : ∀ p, (∃ o, HprivR p = some o) ↔ p ∈ reachAddrs := by
    intro p; rw [List.mem_filter, ← hWf.2.1 p]
    cases hfx : isR p <;> simp [HprivR, hfx]
  have hReachClosed : ∀ q, q ≠ 0#64 → isTaggedScalar q = false → HprivR q = none →
      0 < refs.count q + sfPrivChildRefs HprivR reachAddrs q → Hpriv q = none := by
    intro q hq0 hqNs hqR hpos
    cases hqP : Hpriv q with
    | none => rfl
    | some oq =>
      exfalso
      have hNotR : ¬ SfNonHReach H m refs q := by
        intro hR
        have his : isR q = true := @decide_eq_true _ (Classical.propDecidable _) hR
        simp [HprivR, his, hqP] at hqR
      by_cases hrc : 0 < refs.count q
      · exact hNotR (SfNonHReach.root (List.count_pos_iff.mp hrc) hq0 hqNs)
      · have hChPos : 0 < sfPrivChildRefs HprivR reachAddrs q := by omega
        obtain ⟨p, hpMem, op, hopR, hqCh⟩ := sfPrivChildRefs_pos_witness hChPos
        have hisP : isR p = true := (List.mem_filter.mp hpMem).2
        have hReachP : SfNonHReach H m refs p :=
          @of_decide_eq_true _ (Classical.propDecidable _) hisP
        have hopP : Hpriv p = some op := by simpa [HprivR, hisP] using hopR
        have hHpNone : H p = none := hDisjH p op hopP
        have wP := hWf.2.2.1 p op hopP
        have hexP := wP.2.2.2.2.2.2.2.2.2.1
        have hopAt : (op.atPtr p ⋆ fun _ => True) m :=
          lkHeapObjsMem_obj_atPtr_true hpMem hopR
            (by fperm hMemR : (lkHeapObjsMem HprivR reachAddrs ⋆ _) m)
        cases hpay : op.pay with
        | string _ _ _ _ => rw [hpay] at hqCh; cases hqCh
        | ctor objs sc =>
          unfold LkObjCapExact at hexP; rw [hpay] at hqCh hexP
          have hwfP := wP.2.2.2.2.2.2.2.1; rw [hpay] at hwfP
          dsimp only [LkObjPayload.Wf] at hwfP
          dsimp only [LkObjPayload.children] at hqCh
          unfold LkHeapObj.atPtr LkObjPayload.atPtr at hopAt
          rw [hpay] at hopAt
          obtain ⟨i, hi, hCell⟩ := array64_elem_cell hqCh (by fperm hopAt)
          rw [← hwfP.2.1] at hi
          exact hNotR (SfNonHReach.child hReachP hHpNone (by fperm hopAt) hexP.1 hi hCell hq0 hqNs)
        | array _ _ | sarray _ _ _ | closure _ _ _ _ _ | thunk _ _ | task _ _
        | ref _ | external _ _ | mpz _ _ _ _ _ | promise _ =>
          unfold LkObjCapExact at hexP; rw [hpay] at hexP; exact hexP.elim
  refine ⟨HprivR, HprivU, reachAddrs, unreachAddrs, {
    mem := hMemR
    own := hOwn
    disjP := fun bp hbp _ hmX =>
      sep_mem_of_left (by fperm hmX : ((StFields ⋆ P) ⋆ _) _) (hDisj bp hbp)
    ndP := hWf.1.filter isR
    ndQ := List.nodup_nil
    disjPQ := fun _ => Or.inr rfl
    domP := hDomR
    domQ := fun _ => by simp [LkHeapMap.empty]
    objWf := fun p o hpo => by
      rcases hpo with hpR | hpQ
      · have hisP : isR p = true := by
          cases h : isR p
          · simp [HprivR, h] at hpR
          · rfl
        have hpP : Hpriv p = some o := by simpa [HprivR, hisP] using hpR
        have w := hWf.2.2.1 p o hpP
        have hopAt : (o.atPtr p ⋆ fun _ => True) m :=
          lkHeapObjsMem_obj_atPtr_true ((hDomR p).mp ⟨o, hpR⟩) hpR
            (by fperm hMemR : (lkHeapObjsMem HprivR reachAddrs ⋆ _) m)
        exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
          w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
          hReachLive p o.cap (@of_decide_eq_true _ (Classical.propDecidable _) hisP)
            (hDisjH p o hpP) (lkObjCapExact_expected w.2.2.2.2.2.2.2.2.2.1 hopAt)⟩
      · cases hpQ
    rcPriv := fun p o hpR => by
      have hisP : isR p = true := by
        cases h : isR p
        · simp [HprivR, h] at hpR
        · rfl
      have hpP : Hpriv p = some o := by simpa [HprivR, hisP] using hpR
      have hrc := (hWf.2.2.1 p o hpP).2.2.2.2.2.2.2.2.2.2
      unfold sfLiveTotalRefs at hrc
      rw [hChEq p]; simp only [sfPrivChildRefs, Nat.add_zero]
      have hle : sfPrivChildRefs Hpriv reachAddrs p ≤ sfPrivChildRefs Hpriv privAddrs p :=
        sfPrivChildRefs_filter_le_d (H := Hpriv) isR privAddrs p
      omega
    rcQueued := fun _ _ h => by cases h
    rcExt := fun q hq0 hqNs hqR _ hpos => by
      simp only [sfPrivChildRefs, Nat.add_zero] at hpos ⊢
      have hqP : Hpriv q = none := hReachClosed q hq0 hqNs hqR hpos
      have hle : sfPrivChildRefs Hpriv reachAddrs q ≤ sfPrivChildRefs Hpriv privAddrs q :=
        sfPrivChildRefs_filter_le_d (H := Hpriv) isR privAddrs q
      rw [hChEq q] at hpos ⊢
      obtain ⟨o, hHq, hlt, hlt31⟩ := hWf.2.2.2 q hq0 hqNs hqP (by unfold sfLiveTotalRefs; omega)
      unfold sfLiveTotalRefs at hlt
      exact ⟨o, hHq, by omega, hlt31⟩
  }⟩

private theorem sfNgenDestroyGenSpec_mono : SpecMono sfNgenDestroyGenSpec := by
  rintro ⟨rt, ng, ⟨⟩⟩ m Q1 Q2 _ _ ⟨pfx, next, R, hm, hk⟩ imp
  exact ⟨pfx, next, R, hm, fun m1 hm1 =>
    sfDecGenSpec_mono _ _ _ _ _ _ (hk m1 hm1) fun _ m2 h2 => imp () m2 h2⟩

public section

/-- Monotonicity of `sfTcStateDestroyGenSpec` (`SpecMono`). -/
theorem sfTcStateDestroyGenSpec_mono : SpecMono sfTcStateDestroyGenSpec := by
  rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, R, hm, hNg⟩ imp
  refine ⟨rt, R, hm, lkCps_mono sfNgenDestroyGenSpec_mono hNg fun ⟨⟩ _ h1 =>
    lkCps_mono sfExprMapDestroyGenSpec_mono h1 fun ⟨⟩ _ h2 =>
    lkCps_mono sfExprMapDestroyGenSpec_mono h2 fun ⟨⟩ _ h3 =>
    lkCps_mono sfExprMapDestroyGenSpec_mono h3 fun ⟨⟩ _ h4 =>
    lkCps_mono sfExprMapDestroyGenSpec_mono h4 fun ⟨⟩ _ h5 =>
    lkCps_mono sfExprMapDestroyGenSpec_mono h5 fun ⟨⟩ _ h6 =>
    lkCps_mono sfExprPsetDestroyGenSpec_mono h6 fun ⟨⟩ _ h7 =>
    lkCps_mono sfExprPsetDestroyGenSpec_mono h7 fun ⟨⟩ _ ⟨e0, v0, R8, hm8, hk9⟩ =>
    ⟨e0, v0, R8, hm8, fun m9 hm9 => imp () m9 (hk9 m9 hm9)⟩⟩

/-- **Main Populated-Cache & Shared-`ngPfx` Teardown Theorem
(`sfTcStateDestroyGenSpec_pres_live`)**: destroys ANY `sfTcStateLiveMemH H stRaw rt pool envPtr`
(populated maps/psets, shared `ngPfx ∈ H` with `rc ≥ 2`, scalar `ngPfx`, and arbitrary-depth
private `Hpriv` with `rc ≥ 1`) via real compiled `sfTcStateDestroyGenSpec`, returning clean
`region stRaw 216`, `H ⊆_heap H'`, preserved `P ⋆ F'`, and preserved
`SfScratchOwned (sfScratchOwn rt) kept`! -/
theorem sfTcStateDestroyGenSpec_pres_live {rt stRaw pool envPtr : BitVec 64}
    {H : LkHeapMap} {P F : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {m : Mem 64} {Q : Post []}
    (hMem : (LkLiveHeapExtCore rt H ⋆ sfTcStateLiveMemH H stRaw rt pool envPtr ⋆ P ⋆ F) m)
    (hPriv : sfTcStateLivePrivOwn rt H stRaw m)
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hDisj : SfScratchDisjFromTcState stRaw P kept)
    (hDest : sfTcStateDestroyGenSpec (stRaw, ()) m Q (fun _ _ _ _ => False)) :
    sfTcStateDestroyGenSpec (stRaw, ()) m
      (fun () m' => Q () m' ∧
        ∃ (H' : LkHeapMap) (F' : Mem 64 → Prop),
          H ⊆_heap H' ∧
          (LkLiveHeapExtCore rt H' ⋆ region stRaw 216 ⋆ P ⋆ F') m' ∧
          SfScratchOwned (sfScratchOwn rt) kept m')
      (fun _ _ _ _ => False) := by
  rcases hDest with ⟨rtD, RD, hmD, hNg⟩
  obtain ⟨mSt, mOther, huSt, hdSt,
    ⟨ngPfx, ngIdx, envVer, e0, c0, l0, e1, c1, l1, e2, c2, l2, e3, c3, l3, e4, c4, l4,
     p0, pc0, pl0, p1, pc1, pl1, hs0, hs1, hs2, hs3, hs4, hp0, hp1, Hpriv, privAddrs,
     hWf, hmSt⟩, hOther⟩ := sep_iff.mp (by fperm hMem :
      (sfTcStateLiveMemH H stRaw rt pool envPtr ⋆ (LkLiveHeapExtCore rt H ⋆ P ⋆ F)) m)
  have hmAll : (LkLiveHeapExtCore rt H ⋆
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
       sfNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆
       sfLiveExprMapAt (stRaw + 40#64) e0 c0 l0 hs0 ⋆
       sfLiveExprMapAt (stRaw + 64#64) e1 c1 l1 hs1 ⋆
       sfLiveExprMapAt (stRaw + 88#64) e2 c2 l2 hs2 ⋆
       sfLiveExprMapAt (stRaw + 112#64) e3 c3 l3 hs3 ⋆
       sfLiveExprMapAt (stRaw + 136#64) e4 c4 l4 hs4 ⋆
       sfLiveExprPsetAt (stRaw + 160#64) p0 pc0 pl0 hp0 ⋆
       sfLiveExprPsetAt (stRaw + 184#64) p1 pc1 pl1 hp1 ⋆
       cell64 (stRaw + 208#64) envVer) ⋆
      lkHeapObjsMem Hpriv privAddrs ⋆ (P ⋆ F)) m := by
    have t := sep_iff.mpr ⟨mSt, mOther, huSt, hdSt, hmSt, hOther⟩; fperm t
  have hrtEq : rtD = rt := sfCell64_agree hmD (by fperm hmAll)
  subst rtD
  rcases hPriv with ⟨regsP, liveP, RP, hMhP, hMapOwn, hPsetOwn, hObjOwn⟩
  have hLiveAgree : ∀ {regs0 live0 R0}, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 = liveP := by
    intro regs0 live0 R0 h0
    obtain ⟨_, hE1, _⟩ := sep_tighten_r h0
    obtain ⟨_, hE2, _⟩ := sep_tighten_r hMhP
    exact (multiHeapInv_det_split hE1 hE2).2.1
  have hMapLive : ∀ (off es cap len : BitVec 64) (hs : List (BitVec 64)) (R : Mem 64 → Prop),
      off ∈ ([40#64, 64#64, 88#64, 112#64, 136#64] : List (BitVec 64)) →
      (sfLiveExprMapAt (stRaw + off) es cap len hs ⋆ R) m →
      es ≠ 0#64 → ∀ regs live Rm, (MultiHeapInv rt regs live ⋆ Rm) m →
        live es = some (allocCap (cap.toNat * 24)) := by
    intro off es cap len hs R hoff hmM hes regs live Rm hMh
    rw [hLiveAgree hMh]
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hmM
    dsimp only [sfLiveExprMapAt] at h1; rw [ite_eq_right hes] at h1
    rcases h1 with ⟨_, _, _, _, _, _, hm1⟩
    have t := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, h2⟩
    unfold lkExprMapHdrMem at t
    exact hMapOwn off hoff es cap _ (by fperm t) hes
  have hPsetLive : ∀ (off es cap len : BitVec 64) (hs : List (BitVec 64)) (R : Mem 64 → Prop),
      off ∈ ([160#64, 184#64] : List (BitVec 64)) →
      (sfLiveExprPsetAt (stRaw + off) es cap len hs ⋆ R) m →
      es ≠ 0#64 → ∀ regs live Rm, (MultiHeapInv rt regs live ⋆ Rm) m →
        live es = some (allocCap (cap.toNat * 32)) := by
    intro off es cap len hs R hoff hmM hes regs live Rm hMh
    rw [hLiveAgree hMh]
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hmM
    dsimp only [sfLiveExprPsetAt] at h1; rw [ite_eq_right hes] at h1
    rcases h1 with ⟨_, _, _, _, _, _, hm1⟩
    have t := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, h2⟩
    unfold lkExprPsetHdrMem at t
    exact hPsetOwn off hoff es cap _ (by fperm t) hes
  have hLve0 := hMapLive 40#64 e0 c0 l0 hs0 _ (by decide) (by fperm hmAll)
  have hLve1 := hMapLive 64#64 e1 c1 l1 hs1 _ (by decide) (by fperm hmAll)
  have hLve2 := hMapLive 88#64 e2 c2 l2 hs2 _ (by decide) (by fperm hmAll)
  have hLve3 := hMapLive 112#64 e3 c3 l3 hs3 _ (by decide) (by fperm hmAll)
  have hLve4 := hMapLive 136#64 e4 c4 l4 hs4 _ (by decide) (by fperm hmAll)
  have hLvp0 := hPsetLive 160#64 p0 pc0 pl0 hp0 _ (by decide) (by fperm hmAll)
  have hLvp1 := hPsetLive 184#64 p1 pc1 pl1 hp1 _ (by decide) (by fperm hmAll)
  have hReachLive : ∀ p cap,
      SfNonHReach H m (ngPfx :: hs0 ++ hs1 ++ hs2 ++ hs3 ++ hs4 ++ hp0 ++ hp1) p → H p = none →
      lkObjExpectedCapAt m p cap →
      ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m → live p = some cap := by
    intro p cap hr hHp hCap regs live R hMh
    rw [hLiveAgree hMh]
    exact hObjOwn ngPfx _ hs0 hs1 hs2 hs3 hs4 hp0 hp1
      (by unfold sfNameGenMem at hmAll; fperm hmAll)
      (sfLiveExprMapAt_handles (by fperm hmAll))
      (sfLiveExprMapAt_handles (by fperm hmAll))
      (sfLiveExprMapAt_handles (by fperm hmAll))
      (sfLiveExprMapAt_handles (by fperm hmAll))
      (sfLiveExprMapAt_handles (by fperm hmAll))
      (sfLiveExprPsetAt_handles (by fperm hmAll))
      (sfLiveExprPsetAt_handles (by fperm hmAll))
      p cap hr hHp hCap
  have hDisjTop : ∀ bp ∈ kept, ∀ mX,
      ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
        sfNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆
        sfLiveExprMapAt (stRaw + 40#64) e0 c0 l0 hs0 ⋆
        sfLiveExprMapAt (stRaw + 64#64) e1 c1 l1 hs1 ⋆
        sfLiveExprMapAt (stRaw + 88#64) e2 c2 l2 hs2 ⋆
        sfLiveExprMapAt (stRaw + 112#64) e3 c3 l3 hs3 ⋆
        sfLiveExprMapAt (stRaw + 136#64) e4 c4 l4 hs4 ⋆
        sfLiveExprPsetAt (stRaw + 160#64) p0 pc0 pl0 hp0 ⋆
        sfLiveExprPsetAt (stRaw + 184#64) p1 pc1 pl1 hp1 ⋆
        cell64 (stRaw + 208#64) envVer) ⋆ (P ⋆ F)) mX → bp.2 ∈ mX := by
    intro bp hbp mX hmX
    rcases hDisj bp hbp with hEq | hInP
    · rw [hEq]
      exact sep_mem_of_left (by fperm hmX : (cell64 stRaw rt ⋆ _) mX) fun _ => cell64_mem_base
    · exact sep_mem_of_left (by fperm hmX : (P ⋆ _) mX) hInP
  obtain ⟨HprivR, HprivU, reachAddrs, unreachAddrs, st0⟩ :=
    sfTcStateLive_partition_Hpriv hWf hmAll hOwn hDisjTop hReachLive
  let PFU := lkHeapObjsMem HprivU unreachAddrs ⋆ P ⋆ F
  let BaseHdr := cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
    cell64 (stRaw + 208#64) envVer ⋆ PFU
  have hDisjBase : ∀ {A : Mem 64 → Prop}, ∀ bp ∈ kept, ∀ mX, (A ⋆ BaseHdr) mX → bp.2 ∈ mX := by
    intro A bp hbp mX hmX
    rcases hDisj bp hbp with hEq | hInP
    · rw [hEq]
      exact sep_mem_of_left (by fperm hmX : (cell64 stRaw rt ⋆ _) mX) fun _ => cell64_mem_base
    · exact sep_mem_of_left (by fperm hmX : (P ⋆ _) mX) hInP
  let M0 := sfLiveExprMapAt (stRaw + 40#64) e0 c0 l0 hs0
  let M1 := sfLiveExprMapAt (stRaw + 64#64) e1 c1 l1 hs1
  let M2 := sfLiveExprMapAt (stRaw + 88#64) e2 c2 l2 hs2
  let M3 := sfLiveExprMapAt (stRaw + 112#64) e3 c3 l3 hs3
  let M4 := sfLiveExprMapAt (stRaw + 136#64) e4 c4 l4 hs4
  let S0 := sfLiveExprPsetAt (stRaw + 160#64) p0 pc0 pl0 hp0
  let S1 := sfLiveExprPsetAt (stRaw + 184#64) p1 pc1 pl1 hp1
  let Z0 := lkExprMapHdrMem (stRaw + 40#64) 0#64 0#64 0#64
  let Z1 := lkExprMapHdrMem (stRaw + 64#64) 0#64 0#64 0#64
  let Z2 := lkExprMapHdrMem (stRaw + 88#64) 0#64 0#64 0#64
  let Z3 := lkExprMapHdrMem (stRaw + 112#64) 0#64 0#64 0#64
  let Z4 := lkExprMapHdrMem (stRaw + 136#64) 0#64 0#64 0#64
  let W0 := lkExprPsetHdrMem (stRaw + 160#64) 0#64 0#64 0#64
  let W1 := lkExprPsetHdrMem (stRaw + 184#64) 0#64 0#64 0#64
  let NgZ := sfNameGenMem (stRaw + 24#64) 1#64 0#64
  have stNg0 : SfLiveDecState rt H HprivR reachAddrs LkHeapMap.empty []
      (ngPfx :: (hs0 ++ (hs1 ++ (hs2 ++ (hs3 ++ (hs4 ++ (hp0 ++ (hp1 ++ []))))))))
      (sfNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆
        ((M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1) ⋆ BaseHdr)) kept m :=
    { st0 with
      mem := by fperm st0.mem
      disjP := fun bp hbp _ hmX => sep_mem_of_right hmX (hDisjBase bp hbp)
      rcPriv := fun p o hp => by
        have h := st0.rcPriv p o hp; simpa [List.append_assoc] using h
      rcQueued := fun p o hp => by
        have h := st0.rcQueued p o hp; simpa [List.append_assoc] using h
      rcExt := fun q hq0 hqNs hqP hqQ hpos => by
        have h := st0.rcExt q hq0 hqNs hqP hqQ (by simpa [List.append_assoc] using hpos)
        simpa [List.append_assoc] using h }
  refine ⟨rt, RD, hmD, lkCps_mono sfNgenDestroyGenSpec_mono
    (sfNgenDestroyGenSpec_pres_live hDisjBase stNg0 hNg) ?_⟩
  rintro ⟨⟩ m1 ⟨hM0, H1, Hp1, pa1, hLe1, st1, hLv1⟩
  have hLve0_1 := fun h => hLv1 e0 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (M0 ⋆ (M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1)) _)
      (fun _ => sfLiveExprMapAt_mem_es h)) (hLve0 h)
  have hLve1_1 := fun h => hLv1 e1 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (M1 ⋆ (M0 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1)) _)
      (fun _ => sfLiveExprMapAt_mem_es h)) (hLve1 h)
  have hLve2_1 := fun h => hLv1 e2 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (M2 ⋆ (M0 ⋆ M1 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1)) _)
      (fun _ => sfLiveExprMapAt_mem_es h)) (hLve2 h)
  have hLve3_1 := fun h => hLv1 e3 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (M3 ⋆ (M0 ⋆ M1 ⋆ M2 ⋆ M4 ⋆ S0 ⋆ S1)) _)
      (fun _ => sfLiveExprMapAt_mem_es h)) (hLve3 h)
  have hLve4_1 := fun h => hLv1 e4 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (M4 ⋆ (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ S0 ⋆ S1)) _)
      (fun _ => sfLiveExprMapAt_mem_es h)) (hLve4 h)
  have hLvp0_1 := fun h => hLv1 p0 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (S0 ⋆ (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S1)) _)
      (fun _ => sfLiveExprPsetAt_mem_es h)) (hLvp0 h)
  have hLvp1_1 := fun h => hLv1 p1 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (S1 ⋆ (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0)) _)
      (fun _ => sfLiveExprPsetAt_mem_es h)) (hLvp1 h)
  have st1' : SfLiveDecState rt H1 Hp1 pa1 LkHeapMap.empty [] _
      (M0 ⋆ ((NgZ ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1) ⋆ BaseHdr)) kept m1 :=
    { st1 with mem := by fperm st1.mem, disjP := fun bp hbp _ hmX =>
        sep_mem_of_right hmX (hDisjBase bp hbp) }
  refine lkCps_mono sfExprMapDestroyGenSpec_mono
    (sfExprMapDestroyGenSpec_pres_live hDisjBase hLve0_1 st1' hM0) ?_
  rintro ⟨⟩ m2 ⟨hM1, H2, Hp2, pa2, hLe2, st2, hLv2⟩
  have hLve1_2 := fun h => hLv2 e1 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (M1 ⋆ (NgZ ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1)) _)
      (fun _ => sfLiveExprMapAt_mem_es h)) (hLve1_1 h)
  have hLve2_2 := fun h => hLv2 e2 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (M2 ⋆ (NgZ ⋆ M1 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1)) _)
      (fun _ => sfLiveExprMapAt_mem_es h)) (hLve2_1 h)
  have hLve3_2 := fun h => hLv2 e3 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (M3 ⋆ (NgZ ⋆ M1 ⋆ M2 ⋆ M4 ⋆ S0 ⋆ S1)) _)
      (fun _ => sfLiveExprMapAt_mem_es h)) (hLve3_1 h)
  have hLve4_2 := fun h => hLv2 e4 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (M4 ⋆ (NgZ ⋆ M1 ⋆ M2 ⋆ M3 ⋆ S0 ⋆ S1)) _)
      (fun _ => sfLiveExprMapAt_mem_es h)) (hLve4_1 h)
  have hLvp0_2 := fun h => hLv2 p0 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (S0 ⋆ (NgZ ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S1)) _)
      (fun _ => sfLiveExprPsetAt_mem_es h)) (hLvp0_1 h)
  have hLvp1_2 := fun h => hLv2 p1 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (S1 ⋆ (NgZ ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0)) _)
      (fun _ => sfLiveExprPsetAt_mem_es h)) (hLvp1_1 h)
  have st2' : SfLiveDecState rt H2 Hp2 pa2 LkHeapMap.empty [] _
      (M1 ⋆ ((NgZ ⋆ Z0 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1) ⋆ BaseHdr)) kept m2 :=
    { st2 with mem := by fperm st2.mem, disjP := fun bp hbp _ hmX =>
        sep_mem_of_right hmX (hDisjBase bp hbp) }
  refine lkCps_mono sfExprMapDestroyGenSpec_mono
    (sfExprMapDestroyGenSpec_pres_live hDisjBase hLve1_2 st2' hM1) ?_
  rintro ⟨⟩ m3 ⟨hM2, H3, Hp3, pa3, hLe3, st3, hLv3⟩
  have hLve2_3 := fun h => hLv3 e2 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (M2 ⋆ (NgZ ⋆ Z0 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1)) _)
      (fun _ => sfLiveExprMapAt_mem_es h)) (hLve2_2 h)
  have hLve3_3 := fun h => hLv3 e3 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (M3 ⋆ (NgZ ⋆ Z0 ⋆ M2 ⋆ M4 ⋆ S0 ⋆ S1)) _)
      (fun _ => sfLiveExprMapAt_mem_es h)) (hLve3_2 h)
  have hLve4_3 := fun h => hLv3 e4 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (M4 ⋆ (NgZ ⋆ Z0 ⋆ M2 ⋆ M3 ⋆ S0 ⋆ S1)) _)
      (fun _ => sfLiveExprMapAt_mem_es h)) (hLve4_2 h)
  have hLvp0_3 := fun h => hLv3 p0 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (S0 ⋆ (NgZ ⋆ Z0 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S1)) _)
      (fun _ => sfLiveExprPsetAt_mem_es h)) (hLvp0_2 h)
  have hLvp1_3 := fun h => hLv3 p1 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (S1 ⋆ (NgZ ⋆ Z0 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0)) _)
      (fun _ => sfLiveExprPsetAt_mem_es h)) (hLvp1_2 h)
  have st3' : SfLiveDecState rt H3 Hp3 pa3 LkHeapMap.empty [] _
      (M2 ⋆ ((NgZ ⋆ Z0 ⋆ Z1 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1) ⋆ BaseHdr)) kept m3 :=
    { st3 with mem := by fperm st3.mem, disjP := fun bp hbp _ hmX =>
        sep_mem_of_right hmX (hDisjBase bp hbp) }
  refine lkCps_mono sfExprMapDestroyGenSpec_mono
    (sfExprMapDestroyGenSpec_pres_live hDisjBase hLve2_3 st3' hM2) ?_
  rintro ⟨⟩ m4 ⟨hM3, H4, Hp4, pa4, hLe4, st4, hLv4⟩
  have hLve3_4 := fun h => hLv4 e3 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (M3 ⋆ (NgZ ⋆ Z0 ⋆ Z1 ⋆ M4 ⋆ S0 ⋆ S1)) _)
      (fun _ => sfLiveExprMapAt_mem_es h)) (hLve3_3 h)
  have hLve4_4 := fun h => hLv4 e4 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (M4 ⋆ (NgZ ⋆ Z0 ⋆ Z1 ⋆ M3 ⋆ S0 ⋆ S1)) _)
      (fun _ => sfLiveExprMapAt_mem_es h)) (hLve4_3 h)
  have hLvp0_4 := fun h => hLv4 p0 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (S0 ⋆ (NgZ ⋆ Z0 ⋆ Z1 ⋆ M3 ⋆ M4 ⋆ S1)) _)
      (fun _ => sfLiveExprPsetAt_mem_es h)) (hLvp0_3 h)
  have hLvp1_4 := fun h => hLv4 p1 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (S1 ⋆ (NgZ ⋆ Z0 ⋆ Z1 ⋆ M3 ⋆ M4 ⋆ S0)) _)
      (fun _ => sfLiveExprPsetAt_mem_es h)) (hLvp1_3 h)
  have st4' : SfLiveDecState rt H4 Hp4 pa4 LkHeapMap.empty [] _
      (M3 ⋆ ((NgZ ⋆ Z0 ⋆ Z1 ⋆ Z2 ⋆ M4 ⋆ S0 ⋆ S1) ⋆ BaseHdr)) kept m4 :=
    { st4 with mem := by fperm st4.mem, disjP := fun bp hbp _ hmX =>
        sep_mem_of_right hmX (hDisjBase bp hbp) }
  refine lkCps_mono sfExprMapDestroyGenSpec_mono
    (sfExprMapDestroyGenSpec_pres_live hDisjBase hLve3_4 st4' hM3) ?_
  rintro ⟨⟩ m5 ⟨hM4, H5, Hp5, pa5, hLe5, st5, hLv5⟩
  have hLve4_5 := fun h => hLv5 e4 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (M4 ⋆ (NgZ ⋆ Z0 ⋆ Z1 ⋆ Z2 ⋆ S0 ⋆ S1)) _)
      (fun _ => sfLiveExprMapAt_mem_es h)) (hLve4_4 h)
  have hLvp0_5 := fun h => hLv5 p0 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (S0 ⋆ (NgZ ⋆ Z0 ⋆ Z1 ⋆ Z2 ⋆ M4 ⋆ S1)) _)
      (fun _ => sfLiveExprPsetAt_mem_es h)) (hLvp0_4 h)
  have hLvp1_5 := fun h => hLv5 p1 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (S1 ⋆ (NgZ ⋆ Z0 ⋆ Z1 ⋆ Z2 ⋆ M4 ⋆ S0)) _)
      (fun _ => sfLiveExprPsetAt_mem_es h)) (hLvp1_4 h)
  have st5' : SfLiveDecState rt H5 Hp5 pa5 LkHeapMap.empty [] _
      (M4 ⋆ ((NgZ ⋆ Z0 ⋆ Z1 ⋆ Z2 ⋆ Z3 ⋆ S0 ⋆ S1) ⋆ BaseHdr)) kept m5 :=
    { st5 with mem := by fperm st5.mem, disjP := fun bp hbp _ hmX =>
        sep_mem_of_right hmX (hDisjBase bp hbp) }
  refine lkCps_mono sfExprMapDestroyGenSpec_mono
    (sfExprMapDestroyGenSpec_pres_live hDisjBase hLve4_5 st5' hM4) ?_
  rintro ⟨⟩ m6 ⟨hS0, H6, Hp6, pa6, hLe6, st6, hLv6⟩
  have hLvp0_6 := fun h => hLv6 p0 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (S0 ⋆ (NgZ ⋆ Z0 ⋆ Z1 ⋆ Z2 ⋆ Z3 ⋆ S1)) _)
      (fun _ => sfLiveExprPsetAt_mem_es h)) (hLvp0_5 h)
  have hLvp1_6 := fun h => hLv6 p1 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (S1 ⋆ (NgZ ⋆ Z0 ⋆ Z1 ⋆ Z2 ⋆ Z3 ⋆ S0)) _)
      (fun _ => sfLiveExprPsetAt_mem_es h)) (hLvp1_5 h)
  have st6' : SfLiveDecState rt H6 Hp6 pa6 LkHeapMap.empty [] _
      (S0 ⋆ ((NgZ ⋆ Z0 ⋆ Z1 ⋆ Z2 ⋆ Z3 ⋆ Z4 ⋆ S1) ⋆ BaseHdr)) kept m6 :=
    { st6 with mem := by fperm st6.mem, disjP := fun bp hbp _ hmX =>
        sep_mem_of_right hmX (hDisjBase bp hbp) }
  refine lkCps_mono sfExprPsetDestroyGenSpec_mono
    (sfExprPsetDestroyGenSpec_pres_live hDisjBase hLvp0_6 st6' hS0) ?_
  rintro ⟨⟩ m7 ⟨hS1, H7, Hp7, pa7, hLe7, st7, hLv7⟩
  have hLvp1_7 := fun h => hLv7 p1 _ (fun _ hmX => sep_mem_of_left hmX fun _ hL =>
    sep_mem_of_left (by fperm hL : (S1 ⋆ (NgZ ⋆ Z0 ⋆ Z1 ⋆ Z2 ⋆ Z3 ⋆ Z4)) _)
      (fun _ => sfLiveExprPsetAt_mem_es h)) (hLvp1_6 h)
  have st7' : SfLiveDecState rt H7 Hp7 pa7 LkHeapMap.empty [] _
      (S1 ⋆ ((NgZ ⋆ Z0 ⋆ Z1 ⋆ Z2 ⋆ Z3 ⋆ Z4 ⋆ W0) ⋆ BaseHdr)) kept m7 :=
    { st7 with mem := by fperm st7.mem, disjP := fun bp hbp _ hmX =>
        sep_mem_of_right hmX (hDisjBase bp hbp) }
  refine lkCps_mono sfExprPsetDestroyGenSpec_mono
    (sfExprPsetDestroyGenSpec_pres_live hDisjBase hLvp1_7 st7' hS1) ?_
  rintro ⟨⟩ m8 ⟨⟨e0_8, v0_8, R8, hm8D, hk9⟩, H8, Hp8, pa8, hLe8, st8, _⟩
  have hE8 : e0_8 = envPtr := sfCell64_agree (by fperm hm8D) (by fperm st8.mem)
  have hV8 : v0_8 = envVer := sfCell64_agree (by fperm hm8D) (by fperm st8.mem)
  subst e0_8 v0_8
  let Keep8 := cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ NgZ ⋆ Z0 ⋆ Z1 ⋆ Z2 ⋆ Z3 ⋆ Z4 ⋆
    W0 ⋆ W1 ⋆ PFU
  obtain ⟨mA1, mR1, hu1, hd1, hA1, hR1⟩ := sep_iff.mp (by fperm hm8D :
    ((cell64 (stRaw + 16#64) envPtr ⋆ cell64 (stRaw + 208#64) envVer) ⋆ R8) m8)
  obtain ⟨mA2, mR2, hu2, hd2, hA2, hR2⟩ := sep_iff.mp (by fperm st8.mem :
    ((cell64 (stRaw + 16#64) envPtr ⋆ cell64 (stRaw + 208#64) envVer) ⋆
     (LkLiveHeapExtCoreDel rt H8 [] ⋆ lkHeapObjsMem Hp8 pa8 ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ Keep8)) m8)
  have hDom2 := sep_dom_eq_of_parts
    (A := cell64 (stRaw + 16#64) envPtr) (B := cell64 (stRaw + 208#64) envVer)
    (fun m1 m2 h1 h2 => region_dom_eq m1 m2 (cell64_to_region8 h1) (cell64_to_region8 h2))
    (fun m1 m2 h1 h2 => region_dom_eq m1 m2 (cell64_to_region8 h1) (cell64_to_region8 h2))
  have hREq8 : mR1 = mR2 := sep_same_dom_compl_eq hDom2 hu1 hd1 hA1 hu2 hd2 hA2
  subst hREq8
  have hDisj8 : ∀ bp ∈ kept, ∀ mX, Keep8 mX → bp.2 ∈ mX := by
    intro bp hbp mX hmX
    rcases hDisj bp hbp with hEq | hInP
    · rw [hEq]
      exact sep_mem_of_left (by fperm hmX : (cell64 stRaw rt ⋆ _) mX) fun _ => cell64_mem_base
    · exact sep_mem_of_left (by fperm hmX : (P ⋆ _) mX) hInP
  have st8' : SfLiveDecState rt H8 Hp8 pa8 LkHeapMap.empty [] []
      ((cell64 (stRaw + 16#64) envPtr ⋆ cell64 (stRaw + 208#64) envVer) ⋆ Keep8) kept m8 :=
    { st8 with mem := by fperm st8.mem, disjP := fun bp hbp _ hmX =>
        sep_mem_of_right hmX (hDisj8 bp hbp) }
  refine ⟨envPtr, envVer, Eq mR1, by
    have t := sep_iff.mpr ⟨mA2, mR1, hu2, hd2, hA2, rfl⟩; fperm t, fun m9 hm9 => ?_⟩
  have hQ9 := hk9 m9 (by
    have t := sep_mono_r (fun _ h => h ▸ hR1) (by fperm hm9 :
      ((cell64 (stRaw + 16#64) 0#64 ⋆ cell64 (stRaw + 208#64) 0#64) ⋆ Eq mR1) m9)
    fperm t)
  obtain ⟨st9, _⟩ := sfLiveDecState_replace_frame st8' hDisj8
    (sep_iff.mpr ⟨mA2, mR1, hu2, hd2, hA2, rfl⟩) hR2 (by fperm hm9)
  have hLeAll : H ⊆_heap H8 :=
    lkHeapLe_trans_d (lkHeapLe_trans_d (lkHeapLe_trans_d (lkHeapLe_trans_d
      (lkHeapLe_trans_d (lkHeapLe_trans_d (lkHeapLe_trans_d hLe1 hLe2) hLe3) hLe4)
      hLe5) hLe6) hLe7) hLe8
  have hFinalMem : (LkLiveHeapExtCore rt H8 ⋆ region stRaw 216 ⋆ P ⋆
      (lkHeapObjsMem Hp8 pa8 ⋆ lkHeapObjsMem HprivU unreachAddrs ⋆ F)) m9 := by
    have h1 := st9.mem
    simp only [lkHeapObjsMem] at h1
    have h2 : (LkLiveHeapExtCoreDel rt H8 [] ⋆
        ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) 0#64 ⋆
          NgZ ⋆ Z0 ⋆ Z1 ⋆ Z2 ⋆ Z3 ⋆ Z4 ⋆ W0 ⋆ W1 ⋆ cell64 (stRaw + 208#64) 0#64) ⋆
         (P ⋆ (lkHeapObjsMem Hp8 pa8 ⋆ lkHeapObjsMem HprivU unreachAddrs ⋆ F)))) m9 := by
      dsimp only [Keep8, PFU] at h1; fperm h1
    have h3 : (LkLiveHeapExtCore rt H8 ⋆
        (region stRaw 216 ⋆
         (P ⋆ (lkHeapObjsMem Hp8 pa8 ⋆ lkHeapObjsMem HprivU unreachAddrs ⋆ F)))) m9 :=
      sep_mono (fun _ => extCore_iff_delNil.mpr)
        (sep_mono_r (fun _ hm => sep_mono (fun _ => lkTcStateClean_region216) hm) h2)
    fperm h3
  exact ⟨hQ9, H8, lkHeapObjsMem Hp8 pa8 ⋆ lkHeapObjsMem HprivU unreachAddrs ⋆ F,
    hLeAll, hFinalMem, st9.own⟩

/-- Empty-cache `sfTcStateCleanMem` teardown corollary of `sfTcStateDestroyGenSpec_pres_live`! -/
theorem sfTcStateDestroyGenSpec_pres_clean {rt stRaw pool envPtr : BitVec 64}
    {H : LkHeapMap} {P F : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {m : Mem 64} {Q : Post []}
    (hMem : (LkLiveHeapExtCore rt H ⋆ sfTcStateCleanMem stRaw rt pool envPtr ⋆ P ⋆ F) m)
    (hPriv : sfTcStatePrivOwn rt stRaw m)
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hDisj : SfScratchDisjFromTcState stRaw P kept)
    (hDest : sfTcStateDestroyGenSpec (stRaw, ()) m Q (fun _ _ _ _ => False)) :
    sfTcStateDestroyGenSpec (stRaw, ()) m
      (fun () m' => Q () m' ∧
        ∃ (H' : LkHeapMap) (F' : Mem 64 → Prop),
          H ⊆_heap H' ∧
          (LkLiveHeapExtCore rt H' ⋆ region stRaw 216 ⋆ P ⋆ F') m' ∧
          SfScratchOwned (sfScratchOwn rt) kept m')
      (fun _ _ _ _ => False) :=
  sfTcStateDestroyGenSpec_pres_live
    (by
      have h1 : (sfTcStateCleanMem stRaw rt pool envPtr ⋆ (LkLiveHeapExtCore rt H ⋆ P ⋆ F)) m := by
        fperm hMem
      have h2 := sep_mono (fun _ => sfTcStateCleanMem_to_liveMemH (H := H)) h1
      fperm h2)
    (sfTcStatePrivOwn_to_livePrivOwn (by fperm hMem) hPriv) hOwn hDisj hDest

/-- **Real Freeing-Safe & Populated-Cache `SfTcStateExtFrameOk` Witness
(`sfTcStateExtFrameOk_real`)**: bundles `lkTcStateInitExtSpec` (produces `sfTcStateLiveMemH` via
`sfTcStateCleanMem_to_liveMemH`), real freeing `sfTcStateDestroyGenSpec` (genuinely `lk_dec`'ing
populated cache entries & shared `ngPfx` and freeing cache buffers & private objects!), and
`sfTcStateLivePrivOwn rt`! -/
theorem sfTcStateExtFrameOk_real (rt : BitVec 64) :
    SfTcStateExtFrameOk rt lkTcStateInitExtSpec sfTcStateDestroyGenSpec
      sfTcStateLiveMemH (sfTcStateLivePrivOwn rt) (sfScratchOwn rt) where
  stInit_mono := lkTcStateInitExtSpec_mono
  stDest_mono := sfTcStateDestroyGenSpec_mono
  stInit_header := sfTcStateLiveMemH_header
  stPrivOwn_local := fun hA1 hB1 hm h1 h2 hP =>
    sfTcStateLivePrivOwn_disj_replace hA1 hB1 (by fperm hm) h1 h2 hP
  stInit_pres := fun _ hCore hOwn hInit =>
    lkTcStateInitExtSpec_pres_extCore_live hCore hOwn hInit
  stDest_pres_ext := fun hMem hPriv hOwn hDisj hDest =>
    sfTcStateDestroyGenSpec_pres_live hMem hPriv hOwn hDisj hDest

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfLiveDecState_replace_frame
#assert_std3 sfLiveDecState_free_raw
#assert_std3 sfNgenDestroyGenSpec_pres_live
#assert_std3 sfExprMapClearSlotsGenSpec_pres_live
#assert_std3 sfExprMapDestroyGenSpec_pres_live
#assert_std3 sfExprPsetClearSlotsGenSpec_pres_live
#assert_std3 sfExprPsetDestroyGenSpec_pres_live
#assert_std3 sfTcStateDestroyGenSpec_mono
#assert_std3 sfTcStateDestroyGenSpec_pres_live
#assert_std3 sfTcStateDestroyGenSpec_pres_clean
#assert_std3 sfTcStateExtFrameOk_real

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDest
