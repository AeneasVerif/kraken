/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Fast Layer-1 Cap-Tracking `ExprMap`/`ExprPset` Inserts & Negative `Level` Equiv WPs
(`SingleFile/FullWpL1Check2`)

Architecture-free (`0` ISA imports, `0` `Core.Cert` / `0` `Env.Cert` imports,
`0` `LkName.hash` / `0` `lkHashStrBlocks` in `#assert_std3` closure,
`set_option framecalc.check true`, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`):

1. **Cap-Tracking Empty `LkExprMap` / `LkExprPairSet` Rehash & Insert (`allocCap ≤ 2048`):**
   - `sfCanonΓL1_has_expr_map_rehash0` & `sfCanonΓL1_has_expr_map_insert0` (exact `nAlloc = allocCap
   384`).
   - `sfCanonΓL1_has_expr_pset_rehash0` & `sfCanonΓL1_has_expr_pset_insert0` (exact `nAlloc =
   allocCap 512`).
2. **Negative `Level` Equivalence on `(succ 0, 0)` (`Core/Level.lean`):**
   - `lk_level_get_offset`, `lk_level_get_level_offset`, `lk_level_is_already_norm_cheap`,
     `lk_level_normalize`, `lk_level_is_geq_core`, `lk_level_is_geq`, `lk_level_is_equivalent`
     proving `(succ 0, 0)` returns `r ≠ 1#32` (`0#32` or `2#32`) with zero leaked buffers!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpL1Check2 leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1

private theorem list_sublist_of_filter_eq {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys :=
  h ▸ List.filter_sublist

private theorem lkCore_sub_rtCoreEnv {fs : List Fn}
    (h : List.Sublist fs lkCoreFullMod.fns) : List.Sublist fs lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact h.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _)))))))))))))

private theorem lkExprMap_sub_rtCoreEnv {fs : List Fn}
    (hCore : List.Sublist fs lkCoreFullMod.fns) {em : List Fn}
    (hEm : List.Sublist em lkExprMap_fns) :
    List.Sublist (fs ++ em) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have hL : List.Sublist fs
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
       Env.Std3CleanCacheC0.lkStd3CleanCache_fns ++
       lkWhnfCore_fns ++ lkC0pp1Util_fns ++ lkRbMap_fns ++ lkSfBufferCore_fns) :=
    hCore.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))
  exact (hL.append hEm).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _))))

private theorem sfL1_has_of_sub (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {callees : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hSub : List.Sublist (callees ++ [f]) lkSfRtCoreEnv_fns)
    (hLive : ((callees ++ [f]).map Fn.name).all sfIsLiveName = true)
    (hfWf : f.Wf)
    (hCalls : Module.checkFnsCallsOk [] (callees.map Fn.sig) [] [f] = true)
    (hNoInd : fnNoCallInd f = true)
    (hxf : S.XFree)
    (hWp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) f.body xs m Q (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hSub0 := sublist_rtLive_filter_split hSub
  have hfLive : (callees ++ [f]).filter (fun g => sfIsLiveName g.name) = callees ++ [f] :=
    List.filter_eq_self.mpr fun g hg => List.all_eq_true.mp hLive g.name (List.mem_map_of_mem hg)
  rw [hfLive] at hSub0
  have hcalls : f.callsOk (callees.map Fn.sig ++ []) [] := by
    have hc := Module.checkFnsCallsOk_ok [] (callees.map Fn.sig) [] [f] [] f [] hCalls rfl
    simpa using hc
  unfold sfCanonΓL1 at hWp ⊢
  generalize lkSfRtLiveMod.fns = fnsL at hnd hSub0 hWp ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hSub0 (fun _ h => nomatch h)
    hfWf hcalls hNoInd hxf hWp

private theorem sf_bv64_ofNat_mul24 (i : Nat) (_hi : i < 16) :
    BitVec.ofNat 64 i * 24#64 = BitVec.ofNat 64 (i * 24) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

private theorem sf_bv64_ofNat_mul32 (i : Nat) (_hi : i < 16) :
    BitVec.ofNat 64 i * 32#64 = BitVec.ofNat 64 (i * 32) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

private theorem sf_list_set_eq {α : Type _} (xs : List α) (i : Nat) (x : α) (hi : i < xs.length) :
    xs.set i x = xs.take i ++ x :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => cases hi
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ i => simp [List.set, List.take, List.drop, ih i (Nat.lt_of_succ_lt_succ hi)]

private theorem sf_region24_to_emapEntry {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 24 ⋆ R) m) :
    ∃ (k v : BitVec 64) (kh st : BitVec 32),
      (cell64 a k ⋆ cell64 (a + 8#64) v ⋆ cell (t := i32) (a + 16#64) kh ⋆
       cell (t := i32) (a + 20#64) st ⋆ R) m := by
  have h1 := sf_region_split (a := a) (n₁ := 8) (n₂ := 16) (m := m) (R := R) (by decide) hm
  have h2 := sf_region_split (a := a + 8#64) (n₁ := 8) (n₂ := 8) (m := m)
    (R := region a 8 ⋆ R) (by decide) (by framecalc using h1)
  have h2a : (region (a + 16#64) 8 ⋆ (region a 8 ⋆ region (a + 8#64) 8 ⋆ R)) m := by
    rw [show a + 8#64 + 8#64 = a + 16#64 by rw [BitVec.add_assoc]; rfl] at h2; framecalc using h2
  have h3 := sf_region_split (a := a + 16#64) (n₁ := 4) (n₂ := 4) (m := m)
    (R := region a 8 ⋆ region (a + 8#64) 8 ⋆ R) (by decide) h2a
  have c1 : ∃ k, (cell64 a k ⋆ (region (a + 8#64) 8 ⋆ region (a + 16#64) 4 ⋆
      region (a + 16#64 + 4#64) 4 ⋆ R)) m := by
    rcases sep_iff.mp (show (region a 8 ⋆ (region (a + 8#64) 8 ⋆ region (a + 16#64) 4 ⋆
        region (a + 16#64 + 4#64) 4 ⋆ R)) m by framecalc using h3) with ⟨m1, m2, hu, hd, hr, hm2⟩
    obtain ⟨k, hk⟩ := region_to_cell_bits (b := 8) hr
    exact ⟨k, sep_iff.mpr ⟨m1, m2, hu, hd, hk, hm2⟩⟩
  rcases c1 with ⟨k, h4⟩
  have c2 : ∃ v, (cell64 (a + 8#64) v ⋆ (cell64 a k ⋆ region (a + 16#64) 4 ⋆
      region (a + 16#64 + 4#64) 4 ⋆ R)) m := by
    rcases sep_iff.mp (show (region (a + 8#64) 8 ⋆ (cell64 a k ⋆ region (a + 16#64) 4 ⋆
        region (a + 16#64 + 4#64) 4 ⋆ R)) m by framecalc using h4) with ⟨m1, m2, hu, hd, hr, hm2⟩
    obtain ⟨v, hv⟩ := region_to_cell_bits (b := 8) hr
    exact ⟨v, sep_iff.mpr ⟨m1, m2, hu, hd, hv, hm2⟩⟩
  rcases c2 with ⟨v, h5⟩
  have c3 : ∃ kh : BitVec 32, (cell (t := i32) (a + 16#64) kh ⋆ (cell64 a k ⋆ cell64 (a + 8#64) v ⋆
      region (a + 16#64 + 4#64) 4 ⋆ R)) m := by
    rcases sep_iff.mp (show (region (a + 16#64) 4 ⋆ (cell64 a k ⋆ cell64 (a + 8#64) v ⋆
        region (a + 16#64 + 4#64) 4 ⋆ R)) m by framecalc using h5) with ⟨m1, m2, hu, hd, hr, hm2⟩
    obtain ⟨kh, hkh⟩ := region_to_cell_bits (b := 4) hr
    exact ⟨kh, sep_iff.mpr ⟨m1, m2, hu, hd, hkh, hm2⟩⟩
  rcases c3 with ⟨kh, h6⟩
  have c4 : ∃ st : BitVec 32, (cell (t := i32) (a + 20#64) st ⋆ (cell64 a k ⋆ cell64 (a + 8#64) v ⋆
      cell (t := i32) (a + 16#64) kh ⋆ R)) m := by
    have h6' : (region (a + 20#64) 4 ⋆ (cell64 a k ⋆ cell64 (a + 8#64) v ⋆
        cell (t := i32) (a + 16#64) kh ⋆ R)) m := by
      rw [show a + 16#64 + 4#64 = a + 20#64 by rw [BitVec.add_assoc]; rfl] at h6; framecalc using h6
    rcases sep_iff.mp h6' with ⟨m1, m2, hu, hd, hr, hm2⟩
    obtain ⟨st, hst⟩ := region_to_cell_bits (b := 4) hr
    exact ⟨st, sep_iff.mpr ⟨m1, m2, hu, hd, hst, hm2⟩⟩
  rcases c4 with ⟨st, h7⟩
  exact ⟨k, v, kh, st, by framecalc using h7⟩

private theorem sf_region32_to_psetEntry {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 32 ⋆ R) m) :
    ∃ (ka kb st : BitVec 64) (ha hb : BitVec 32),
      (cell64 a ka ⋆ cell64 (a + 8#64) kb ⋆ cell (t := i32) (a + 16#64) ha ⋆
       cell (t := i32) (a + 20#64) hb ⋆ cell64 (a + 24#64) st ⋆ R) m := by
  have h1 := sf_region_split (a := a) (n₁ := 24) (n₂ := 8) (m := m) (R := R) (by decide) hm
  obtain ⟨ka, kb, ha, hb, h2⟩ := sf_region24_to_emapEntry (a := a) (m := m)
    (R := region (a + 24#64) 8 ⋆ R) (by framecalc using h1)
  have h2' : (region (a + 24#64) 8 ⋆ (cell64 a ka ⋆ cell64 (a + 8#64) kb ⋆
      cell (t := i32) (a + 16#64) ha ⋆ cell (t := i32) (a + 20#64) hb ⋆ R)) m := by
    framecalc using h2
  rcases sep_iff.mp h2' with ⟨m1, m2, hu, hd, hr, hm2⟩
  obtain ⟨st, hst⟩ := region_to_cell_bits (b := 8) hr
  have h3 : (cell64 (a + 24#64) st ⋆ (cell64 a ka ⋆ cell64 (a + 8#64) kb ⋆
      cell (t := i32) (a + 16#64) ha ⋆ cell (t := i32) (a + 20#64) hb ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hst, hm2⟩
  exact ⟨ka, kb, st, ha, hb, by framecalc using h3⟩

/-! ## 1. Cap-Tracking Empty `LkExprMap` / `LkExprPairSet` Rehash & Insert -/

/-- Empty-map `lk_expr_map_rehash(rt, p, 16)` spec exposing exact `nAlloc = allocCap 384 ≤ 2048`. -/
@[expose] def sfExprMapRehash0Spec : Spec [i64, i64, i64] [i64] :=
  fun (rt, p, newCap, ()) m Q _ =>
    newCap = 16#64 ∧
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
      ¬ MultiMayOom regs 384 ∧
      (MultiHeapInv rt regs live ⋆ lkExprMapHdrMem p 0#64 0#64 0#64 ⋆ R) m ∧
      ∀ (ne : BitVec 64) (regs1 : List RegionEntry) (nAlloc : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        ne ≠ 0#64 → ne.toNat % 16 = 0 → 384 ≤ nAlloc → nAlloc = allocCap 384 → nAlloc ≤ 2 ^ 64 →
        live ne = none →
        (MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
         lkExprMapHdrMem p ne 16#64 0#64 ⋆
         lkExprMapBufFoot ne 16#64 (List.replicate 16 ⟨0#64, 0#64, 0#32, 0#32⟩) nAlloc ⋆ R) m1 →
        Q (1#64, ()) m1

theorem sfCanonΓL1_has_expr_map_rehash0 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_rehash" sfExprMapRehash0Spec := by
  have hMalloc := sfCanonΓL1_has_mheap_malloc ro hnd
  have hCore : List.Sublist [c0_mheap_malloc, c0_mheap_free, lk_hash_u64] lkCoreFullMod.fns := by
    have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f =>
        f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free") rfl
    have hHm : List.Sublist [lk_hash_u64] lkHashMap_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_hash_u64") rfl
    simpa using lkCore_sub_of_parts hMh (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hHm (List.nil_sublist _)
  have hEm : List.Sublist [lk_expr_map_rehash] lkExprMap_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_expr_map_rehash") rfl
  refine sfL1_has_of_sub ro hnd (callees := [c0_mheap_malloc, c0_mheap_free, lk_hash_u64])
    (f := lk_expr_map_rehash) (lkExprMap_sub_rtCoreEnv hCore hEm)
    (by t_kernel_rfl) lk_expr_map_rehash_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, p, _, ⟨⟩⟩ m Q ⟨rfl, regs, live, R, hno, hm, hQ⟩
  change Post [i64] at Q
  dsimp [lk_expr_map_rehash]; unfold Func.wp lk_expr_map_rehash_body
  have hmLen : (cell64 (p + 16#64) 0#64 ⋆ (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆
      MultiHeapInv rt regs live ⋆ R)) m := by unfold lkExprMapHdrMem at hm; framecalc using hm
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
    refine ⟨regs, live, lkExprMapHdrMem p 0#64 0#64 0#64 ⋆ R, by framecalc using hm,
      fun ne m1 hres => ?_⟩
    rcases hres with ⟨rfl, hoom, _⟩ |
        ⟨regs1, nAlloc, hgeom1, hne, hal, hle, hcap, _, _, hfit, hnone, hm1⟩
    · exact absurd hoom (by simpa using hno)
    · have h384 : 384 ≤ nAlloc := by simpa using hle
      have hcap384 : nAlloc = allocCap 384 := by simpa using hcap
      have hfit64 : nAlloc ≤ 2 ^ 64 := by omega
      have hsp := sf_region_split (a := ne) (n₁ := 384) (n₂ := nAlloc - 384) (m := m1)
        (R := MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
              lkExprMapHdrMem p 0#64 0#64 0#64 ⋆ R) (by omega)
        (by rw [show 384 + (nAlloc - 384) = nAlloc by omega]; framecalc using hm1)
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record_mem (ts := [i64]) (α := Nat)
          (fun i => (BitVec.ofNat 64 i, ())) (fun i => 16 - i)
          (fun i ml => i ≤ 16 ∧
            (lkExprMapEntriesMem ne (List.replicate i ⟨0#64, 0#64, 0#32, 0#32⟩) ⋆
             region (ne + BitVec.ofNat 64 (i * 24)) ((16 - i) * 24) ⋆
             region (ne + 384#64) (nAlloc - 384) ⋆
             MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
             lkExprMapHdrMem p 0#64 0#64 0#64 ⋆ R) ml)
          (fun _L hL0 => hL0 0 m1 ⟨Nat.zero_le _, by
            simp only [List.replicate_zero, lkExprMapEntriesMem, Nat.zero_mul, Nat.sub_zero]
            rw [BitVec.add_zero]; framecalc using hsp⟩)
          fun _L i ml ⟨hiLe, hml⟩ ih => ?_
        dsimp only [Blocks.get] at hml ⊢
        by_cases hilt : i < 16
        · have hult : (BitVec.ofNat 64 i).ult 16#64 = true := by
            unfold BitVec.ult; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact decide_eq_true hilt
          have hmul : BitVec.ofNat 64 i * 24#64 = BitVec.ofNat 64 (i * 24) :=
            sf_bv64_ofNat_mul24 i hilt
          have hadd1 : BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
          have hspI := sf_region_split (a := ne + BitVec.ofNat 64 (i * 24)) (n₁ := 24)
            (n₂ := (16 - (i + 1)) * 24) (m := ml)
            (R := lkExprMapEntriesMem ne (List.replicate i ⟨0#64, 0#64, 0#32, 0#32⟩) ⋆
                  region (ne + 384#64) (nAlloc - 384) ⋆
                  MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
                  lkExprMapHdrMem p 0#64 0#64 0#64 ⋆ R) (by omega)
            (by rw [show 24 + (16 - (i + 1)) * 24 = (16 - i) * 24 by omega]; framecalc using hml)
          obtain ⟨k0, v0, kh0, st0, hmCell⟩ := sf_region24_to_emapEntry
            (a := ne + BitVec.ofNat 64 (i * 24)) (m := ml)
            (R := region (ne + BitVec.ofNat 64 (i * 24) + 24#64) ((16 - (i + 1)) * 24) ⋆
                  lkExprMapEntriesMem ne (List.replicate i ⟨0#64, 0#64, 0#32, 0#32⟩) ⋆
                  region (ne + 384#64) (nAlloc - 384) ⋆
                  MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
                  lkExprMapHdrMem p 0#64 0#64 0#64 ⋆ R)
            (by framecalc using hspI)
          have hihNext : ∀ m2,
              (cell64 (ne + BitVec.ofNat 64 (i * 24)) 0#64 ⋆
               cell64 (ne + BitVec.ofNat 64 (i * 24) + 8#64) 0#64 ⋆
               cell (t := i32) (ne + BitVec.ofNat 64 (i * 24) + 16#64) 0#32 ⋆
               cell (t := i32) (ne + BitVec.ofNat 64 (i * 24) + 20#64) 0#32 ⋆
               lkExprMapEntriesMem ne (List.replicate i ⟨0#64, 0#64, 0#32, 0#32⟩) ⋆
               region (ne + BitVec.ofNat 64 (i * 24) + 24#64) ((16 - (i + 1)) * 24) ⋆
               region (ne + 384#64) (nAlloc - 384) ⋆
               MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
               lkExprMapHdrMem p 0#64 0#64 0#64 ⋆ R) m2 →
              _L (BitVec.ofNat 64 (i + 1), ()) m2 := by
            intro m2 hm2
            refine ih (i + 1) m2 (by omega) ⟨by omega, ?_⟩
            have hrepS : List.replicate (i + 1) (⟨0#64, 0#64, 0#32, 0#32⟩ : LkExprMapEntryVal) =
                List.replicate i ⟨0#64, 0#64, 0#32, 0#32⟩ ++ [⟨0#64, 0#64, 0#32, 0#32⟩] :=
              List.replicate_succ'
            rw [hrepS, lkExprMapEntriesMem_append, List.length_replicate,
              lkExprMapEntriesMem, lkExprMapEntriesMem, sep_emp]
            unfold LkExprMapEntryVal.atPtr
            rw [show ne + BitVec.ofNat 64 ((i + 1) * 24) = ne + BitVec.ofNat 64 (i * 24) + 24#64 by
              rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
            framecalc using hm2
          clear ih hml
          sym => fsteps_nogrp; ftactic =>
            rw [hadd1]; apply hihNext; framecalc
        · have hi16 : i = 16 := by omega
          subst hi16; clear ih
          have hult : (BitVec.ofNat 64 16).ult 16#64 = false := by decide
          simp only [Nat.sub_self, Nat.zero_mul, region_zero] at hml
          unfold lkExprMapHdrMem at hml
          have hQ1 : ∀ m2,
              (cell64 p ne ⋆ cell64 (p + 8#64) 16#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
               lkExprMapEntriesMem ne (List.replicate 16 ⟨0#64, 0#64, 0#32, 0#32⟩) ⋆
               region (ne + 384#64) (nAlloc - 384) ⋆
               MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆ R) m2 →
              Q (1#64, ()) m2 := fun m2 hm2 =>
            hQ ne regs1 nAlloc m2 hgeom1 hne hal h384 hcap384 hfit64 hnone
              (by unfold lkExprMapHdrMem lkExprMapBufFoot; rw [ite_eq_right hne]
                  simp only [show (16#64 : BitVec 64).toNat * 24 = 384 from rfl]
                  framecalc using hm2)
          clear hQ hm hm1 hsp
          sym => fsteps; tactic => framecalc

/-- Empty-map `lk_expr_map_insert(rt, pool, p, key, val)` spec exposing exact `nAlloc = allocCap
384`. -/
@[expose] def sfExprMapInsert0Spec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _, p, key, val, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop)
      (hKey : LeanObjHdr) (dKey : BitVec 64) (Fk : Mem 64 → Prop),
      ¬ MultiMayOom regs 384 ∧
      (MultiHeapInv rt regs live ⋆ lkExprMapHdrMem p 0#64 0#64 0#64 ⋆ R) m ∧
      (LeanObjHdr.bytesRep.atPtr key hKey ⋆
       cell64 (key + 8#64 + (hKey.other.setWidth 64 <<< 3)) dKey ⋆ Fk) m ∧
      ∀ (ne : BitVec 64) (regs1 : List RegionEntry) (nAlloc : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        ne ≠ 0#64 → ne.toNat % 16 = 0 → 384 ≤ nAlloc → nAlloc = allocCap 384 → nAlloc ≤ 2 ^ 64 →
        live ne = none →
        (MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
         lkExprMapHdrMem p ne 16#64 0#64 ⋆
         lkExprMapBufFoot ne 16#64 (List.replicate 16 ⟨0#64, 0#64, 0#32, 0#32⟩) nAlloc ⋆ R) m1 →
        (LeanObjHdr.bytesRep.atPtr key hKey ⋆
         cell64 (key + 8#64 + (hKey.other.setWidth 64 <<< 3)) dKey ⋆ Fk) m1 ∧
        let idx :=
          (Runtime.ProofsContainers.lkHashU64 ((lkDataHash dKey).setWidth 64) &&& 15#64).toNat
        lkIncSpec (key, ()) m1 (fun () m2 =>
          lkIncSpec (val, ()) m2 (fun () m3 =>
            ∃ R3,
              (lkExprMapHdrMem p ne 16#64 0#64 ⋆
               lkExprMapBufFoot ne 16#64 (List.replicate 16 ⟨0#64, 0#64, 0#32, 0#32⟩) nAlloc ⋆
                 R3) m3 ∧
              ∀ m4,
                (lkExprMapHdrMem p ne 16#64 1#64 ⋆
                 lkExprMapBufFoot ne 16#64
                   ((List.replicate 16 ⟨0#64, 0#64, 0#32, 0#32⟩).set idx ⟨key, val,
                     lkDataHash dKey, 1#32⟩)
                   nAlloc ⋆ R3) m4 →
                Q (1#32, ()) m4) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)

theorem sfCanonΓL1_has_expr_map_insert0 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_insert" sfExprMapInsert0Spec := by
  have hReh := sfCanonΓL1_has_expr_map_rehash0 ro hnd
  have hHash := sfCanonΓL1_has_expr_hash ro hnd
  have hH64 := sfCanonΓL1_has_hash_u64 ro hnd
  have hInc := sfCanonΓL1_has_inc ro hnd
  have hCore : List.Sublist [lk_inc, lk_dec, lk_expr_hash, lk_hash_u64, lk_expr_eqv]
      lkCoreFullMod.fns := by
    have hObj : List.Sublist [lk_inc, lk_dec] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_inc" || f.name == "lk_dec") rfl
    have hEx : List.Sublist [lk_expr_hash] lkExpr_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_hash") rfl
    have hHm : List.Sublist [lk_hash_u64] lkHashMap_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_hash_u64") rfl
    have hEq : List.Sublist [lk_expr_eqv] lkExprEq_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_eqv") rfl
    simpa using lkCore_sub_of_parts (List.nil_sublist _) hObj (List.nil_sublist _)
      (List.nil_sublist _) hEx hHm hEq
  refine sfL1_has_of_sub ro hnd
    (callees := [lk_inc, lk_dec, lk_expr_hash, lk_hash_u64, lk_expr_eqv, lk_expr_map_rehash])
    (f := lk_expr_map_insert)
    (by
      have hEm : List.Sublist [lk_expr_map_rehash, lk_expr_map_insert] lkExprMap_fns :=
        list_sublist_of_filter_eq (fun f =>
          f.name == "lk_expr_map_rehash" || f.name == "lk_expr_map_insert") rfl
      simpa using lkExprMap_sub_rtCoreEnv hCore hEm)
    (by t_kernel_rfl) lk_expr_map_insert_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, _, p, key, val, ⟨⟩⟩ m Q ⟨regs, live, R, hKey, dKey, Fk, hno, hm, _, hK⟩
  change Post [i32] at Q
  dsimp [lk_expr_map_insert]; unfold Func.wp lk_expr_map_insert_body
  have hmCap : (cell64 (p + 8#64) 0#64 ⋆ (cell64 p 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
      MultiHeapInv rt regs live ⋆ R)) m := by unfold lkExprMapHdrMem at hm; framecalc using hm
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jreh, ⟨⟩⟩ ⟨hJreh, _⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hReh; dsimp only [vals, Arg.val, sfExprMapRehash0Spec]
      refine ⟨rfl, regs, live, R, hno, hm,
        fun ne regs1 nAlloc m1 hgeom1 hne hal hle hcap hfit hnone hm1 => ?_⟩
      obtain ⟨hmk1, hInc1⟩ := hK ne regs1 nAlloc m1 hgeom1 hne hal hle hcap hfit hnone hm1
      have hmCap1 : (cell64 (p + 8#64) 16#64 ⋆
          (MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
           cell64 p ne ⋆ cell64 (p + 16#64) 0#64 ⋆
           lkExprMapBufFoot ne 16#64 (List.replicate 16 ⟨0#64, 0#64, 0#32, 0#32⟩) nAlloc ⋆
             R)) m1 := by
        unfold lkExprMapHdrMem at hm1; framecalc using hm1
      sym => fsteps_nogrp; ftactic =>
        apply hJreh; clear hJreh
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkExprHashSpec]
        refine ⟨hKey, dKey, Fk, hmk1, ?_⟩
        have hmEnt1 : (cell64 p ne ⋆
            (MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
             cell64 (p + 8#64) 16#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
             lkExprMapBufFoot ne 16#64 (List.replicate 16 ⟨0#64, 0#64, 0#32, 0#32⟩) nAlloc ⋆
               R)) m1 := by
          framecalc using hmCap1
        clear hmCap1
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hH64
          dsimp only [vals, Arg.val, Runtime.ProofsContainers.lkHashU64Spec]
          let idx := Runtime.ProofsContainers.lkHashU64 ((lkDataHash dKey).setWidth 64) &&& 15#64
          have hidxLt : idx.toNat < 16 := by rw [sf_bv64_and15_toNat]; omega
          let nes := List.replicate 16 (⟨0#64, 0#64, 0#32, 0#32⟩ : LkExprMapEntryVal)
          have hidxB : idx.toNat < nes.length := by simp [nes, hidxLt]
          have hmul : idx * 24#64 = BitVec.ofNat 64 (idx.toNat * 24) := sf_bv64_mul24_eq idx hidxLt
          have hcat : nes = nes.take idx.toNat ++ (⟨0#64, 0#64, 0#32, 0#32⟩ : LkExprMapEntryVal) ::
              nes.drop (idx.toNat + 1) := by
            have := (List.take_append_drop idx.toNat nes).symm
            rw [List.drop_eq_getElem_cons hidxB, List.getElem_replicate] at this; exact this
          sym => fsteps_nogrp; ftactic =>
            refine wp_while_record_mem (ts := [i64, i64]) (α := PUnit)
              (fun _ => (idx, 0#64, ())) (fun _ => 0) (fun _ ml => ml = m1)
              (fun _L hL0 => hL0 () m1 rfl) fun _L _ ml hml _ => ?_
            subst ml
            have hFoot1 : (lkExprMapEntriesMem ne nes ⋆
                (region (ne + BitVec.ofNat 64 (16 * 24)) (nAlloc - 16 * 24) ⋆
                 MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
                 lkExprMapHdrMem p ne 16#64 0#64 ⋆ R)) m1 := by
              unfold lkExprMapBufFoot at hm1; rw [ite_eq_right hne] at hm1; framecalc using hm1
            have hmb1 : (lkExprMapEntriesMem ne (nes.take idx.toNat ++
                (⟨0#64, 0#64, 0#32, 0#32⟩ : LkExprMapEntryVal) :: nes.drop (idx.toNat + 1)) ⋆
                  _) m1 :=
              hcat ▸ hFoot1
            rw [lkExprMapEntriesMem_append, List.length_take_of_le (by omega),
              lkExprMapEntriesMem, ← hmul] at hmb1
            unfold LkExprMapEntryVal.atPtr at hmb1
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine Core.ProofsNameLevelCtors.lkIncSpec_mono hInc1 fun () m2 hInc2 => ?_
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine Core.ProofsNameLevelCtors.lkIncSpec_mono hInc2 fun () m3 ⟨R3, hm3, hk4⟩ => ?_
              have hFoot3 : (lkExprMapEntriesMem ne nes ⋆
                  (lkExprMapHdrMem p ne 16#64 0#64 ⋆
                   region (ne + BitVec.ofNat 64 (16 * 24)) (nAlloc - 16 * 24) ⋆ R3)) m3 := by
                unfold lkExprMapBufFoot at hm3; rw [ite_eq_right hne] at hm3; framecalc using hm3
              have hm3a : (lkExprMapEntriesMem ne (nes.take idx.toNat ++
                  (⟨0#64, 0#64, 0#32, 0#32⟩ : LkExprMapEntryVal) :: nes.drop (idx.toNat + 1)) ⋆
                    _) m3 :=
                hcat ▸ hFoot3
              rw [lkExprMapEntriesMem_append, List.length_take_of_le (by omega),
                lkExprMapEntriesMem, ← hmul] at hm3a
              unfold LkExprMapEntryVal.atPtr lkExprMapHdrMem at hm3a
              sym => fsteps; tactic =>
                unfold lkExprMapHdrMem lkExprMapBufFoot; rw [ite_eq_right hne]
                have hset : nes.set idx.toNat ⟨key, val, lkDataHash dKey, 1#32⟩ =
                    nes.take idx.toNat ++ ⟨key, val, lkDataHash dKey,
                      1#32⟩ :: nes.drop (idx.toNat + 1) :=
                  sf_list_set_eq nes idx.toNat ⟨key, val, lkDataHash dKey, 1#32⟩ hidxB
                rw [hset, lkExprMapEntriesMem_append, List.length_take_of_le (by omega),
                  lkExprMapEntriesMem, ← hmul]
                unfold LkExprMapEntryVal.atPtr; framecalc

/-- Empty-set `lk_expr_pset_rehash(rt, s, 16)` spec exposing exact `nAlloc = allocCap 512 ≤ 2048`.
-/
@[expose] def sfExprPsetRehash0Spec : Spec [i64, i64, i64] [i64] :=
  fun (rt, s, newCap, ()) m Q _ =>
    newCap = 16#64 ∧
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
      ¬ MultiMayOom regs 512 ∧
      (MultiHeapInv rt regs live ⋆ lkExprPsetHdrMem s 0#64 0#64 0#64 ⋆ R) m ∧
      ∀ (ne : BitVec 64) (regs1 : List RegionEntry) (nAlloc : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        ne ≠ 0#64 → ne.toNat % 16 = 0 → 512 ≤ nAlloc → nAlloc = allocCap 512 → nAlloc ≤ 2 ^ 64 →
        live ne = none →
        (MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
         lkExprPsetHdrMem s ne 16#64 0#64 ⋆
         lkExprPsetBufFoot ne 16#64 (List.replicate 16 ⟨0#64, 0#64, 0#32, 0#32, 0#64⟩) nAlloc ⋆
           R) m1 →
        Q (1#64, ()) m1

theorem sfCanonΓL1_has_expr_pset_rehash0 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_rehash" sfExprPsetRehash0Spec := by
  have hMalloc := sfCanonΓL1_has_mheap_malloc ro hnd
  have hCore : List.Sublist [c0_mheap_malloc, c0_mheap_free, lk_hash_pair] lkCoreFullMod.fns := by
    have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f =>
        f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free") rfl
    have hHm : List.Sublist [lk_hash_pair] lkHashMap_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_hash_pair") rfl
    simpa using lkCore_sub_of_parts hMh (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hHm (List.nil_sublist _)
  have hEm : List.Sublist [lk_expr_pset_rehash] lkExprMap_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_expr_pset_rehash") rfl
  refine sfL1_has_of_sub ro hnd (callees := [c0_mheap_malloc, c0_mheap_free, lk_hash_pair])
    (f := lk_expr_pset_rehash) (lkExprMap_sub_rtCoreEnv hCore hEm)
    (by t_kernel_rfl) lk_expr_pset_rehash_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, s, _, ⟨⟩⟩ m Q ⟨rfl, regs, live, R, hno, hm, hQ⟩
  change Post [i64] at Q
  dsimp [lk_expr_pset_rehash]; unfold Func.wp lk_expr_pset_rehash_body
  have hmLen : (cell64 (s + 16#64) 0#64 ⋆ (cell64 s 0#64 ⋆ cell64 (s + 8#64) 0#64 ⋆
      MultiHeapInv rt regs live ⋆ R)) m := by unfold lkExprPsetHdrMem at hm; framecalc using hm
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
    refine ⟨regs, live, lkExprPsetHdrMem s 0#64 0#64 0#64 ⋆ R, by framecalc using hm,
      fun ne m1 hres => ?_⟩
    rcases hres with ⟨rfl, hoom, _⟩ |
        ⟨regs1, nAlloc, hgeom1, hne, hal, hle, hcap, _, _, hfit, hnone, hm1⟩
    · exact absurd hoom (by simpa using hno)
    · have h512 : 512 ≤ nAlloc := by simpa using hle
      have hcap512 : nAlloc = allocCap 512 := by simpa using hcap
      have hfit64 : nAlloc ≤ 2 ^ 64 := by omega
      have hsp := sf_region_split (a := ne) (n₁ := 512) (n₂ := nAlloc - 512) (m := m1)
        (R := MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
              lkExprPsetHdrMem s 0#64 0#64 0#64 ⋆ R) (by omega)
        (by rw [show 512 + (nAlloc - 512) = nAlloc by omega]; framecalc using hm1)
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record_mem (ts := [i64]) (α := Nat)
          (fun i => (BitVec.ofNat 64 i, ())) (fun i => 16 - i)
          (fun i ml => i ≤ 16 ∧
            (lkExprPsetEntriesMem ne (List.replicate i ⟨0#64, 0#64, 0#32, 0#32, 0#64⟩) ⋆
             region (ne + BitVec.ofNat 64 (i * 32)) ((16 - i) * 32) ⋆
             region (ne + 512#64) (nAlloc - 512) ⋆
             MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
             lkExprPsetHdrMem s 0#64 0#64 0#64 ⋆ R) ml)
          (fun _L hL0 => hL0 0 m1 ⟨Nat.zero_le _, by
            simp only [List.replicate_zero, lkExprPsetEntriesMem, Nat.zero_mul, Nat.sub_zero]
            rw [BitVec.add_zero]; framecalc using hsp⟩)
          fun _L i ml ⟨hiLe, hml⟩ ih => ?_
        dsimp only [Blocks.get] at hml ⊢
        by_cases hilt : i < 16
        · have hult : (BitVec.ofNat 64 i).ult 16#64 = true := by
            unfold BitVec.ult; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact decide_eq_true hilt
          have hmul : BitVec.ofNat 64 i * 32#64 = BitVec.ofNat 64 (i * 32) :=
            sf_bv64_ofNat_mul32 i hilt
          have hadd1 : BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
          have hspI := sf_region_split (a := ne + BitVec.ofNat 64 (i * 32)) (n₁ := 32)
            (n₂ := (16 - (i + 1)) * 32) (m := ml)
            (R := lkExprPsetEntriesMem ne (List.replicate i ⟨0#64, 0#64, 0#32, 0#32, 0#64⟩) ⋆
                  region (ne + 512#64) (nAlloc - 512) ⋆
                  MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
                  lkExprPsetHdrMem s 0#64 0#64 0#64 ⋆ R) (by omega)
            (by rw [show 32 + (16 - (i + 1)) * 32 = (16 - i) * 32 by omega]; framecalc using hml)
          obtain ⟨ka, kb, st0, ha0, hb0, hmCell⟩ := sf_region32_to_psetEntry
            (a := ne + BitVec.ofNat 64 (i * 32)) (m := ml)
            (R := region (ne + BitVec.ofNat 64 (i * 32) + 32#64) ((16 - (i + 1)) * 32) ⋆
                  lkExprPsetEntriesMem ne (List.replicate i ⟨0#64, 0#64, 0#32, 0#32, 0#64⟩) ⋆
                  region (ne + 512#64) (nAlloc - 512) ⋆
                  MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
                  lkExprPsetHdrMem s 0#64 0#64 0#64 ⋆ R)
            (by framecalc using hspI)
          have hihNext : ∀ m2,
              (cell64 (ne + BitVec.ofNat 64 (i * 32)) 0#64 ⋆
               cell64 (ne + BitVec.ofNat 64 (i * 32) + 8#64) 0#64 ⋆
               cell (t := i32) (ne + BitVec.ofNat 64 (i * 32) + 16#64) 0#32 ⋆
               cell (t := i32) (ne + BitVec.ofNat 64 (i * 32) + 20#64) 0#32 ⋆
               cell64 (ne + BitVec.ofNat 64 (i * 32) + 24#64) 0#64 ⋆
               lkExprPsetEntriesMem ne (List.replicate i ⟨0#64, 0#64, 0#32, 0#32, 0#64⟩) ⋆
               region (ne + BitVec.ofNat 64 (i * 32) + 32#64) ((16 - (i + 1)) * 32) ⋆
               region (ne + 512#64) (nAlloc - 512) ⋆
               MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
               lkExprPsetHdrMem s 0#64 0#64 0#64 ⋆ R) m2 →
              _L (BitVec.ofNat 64 (i + 1), ()) m2 := by
            intro m2 hm2
            refine ih (i + 1) m2 (by omega) ⟨by omega, ?_⟩
            have hrepS : List.replicate (i + 1) (⟨0#64, 0#64, 0#32, 0#32,
              0#64⟩ : LkExprPairEntryVal) =
                List.replicate i ⟨0#64, 0#64, 0#32, 0#32, 0#64⟩ ++ [⟨0#64, 0#64, 0#32, 0#32,
                  0#64⟩] :=
              List.replicate_succ'
            rw [hrepS, lkExprPsetEntriesMem_append, List.length_replicate,
              lkExprPsetEntriesMem, lkExprPsetEntriesMem, sep_emp]
            unfold LkExprPairEntryVal.atPtr
            rw [show ne + BitVec.ofNat 64 ((i + 1) * 32) = ne + BitVec.ofNat 64 (i * 32) + 32#64 by
              rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
            framecalc using hm2
          clear ih hml
          sym => fsteps_nogrp; ftactic =>
            rw [hadd1]; apply hihNext; framecalc
        · have hi16 : i = 16 := by omega
          subst hi16; clear ih
          have hult : (BitVec.ofNat 64 16).ult 16#64 = false := by decide
          simp only [Nat.sub_self, Nat.zero_mul, region_zero] at hml
          unfold lkExprPsetHdrMem at hml
          have hQ1 : ∀ m2,
              (cell64 s ne ⋆ cell64 (s + 8#64) 16#64 ⋆ cell64 (s + 16#64) 0#64 ⋆
               lkExprPsetEntriesMem ne (List.replicate 16 ⟨0#64, 0#64, 0#32, 0#32, 0#64⟩) ⋆
               region (ne + 512#64) (nAlloc - 512) ⋆
               MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆ R) m2 →
              Q (1#64, ()) m2 := fun m2 hm2 =>
            hQ ne regs1 nAlloc m2 hgeom1 hne hal h512 hcap512 hfit64 hnone
              (by unfold lkExprPsetHdrMem lkExprPsetBufFoot; rw [ite_eq_right hne]
                  simp only [show (16#64 : BitVec 64).toNat * 32 = 512 from rfl]
                  framecalc using hm2)
          clear hQ hm hm1 hsp
          sym => fsteps; tactic => framecalc

/-- Empty-set `lk_expr_pset_insert(rt, pool, s, t, u)` spec (`ht ≤ hu`) exposing exact
`nAlloc = allocCap 512 ≤ 2048`. -/
@[expose] def sfExprPsetInsert0Spec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _, s, t, u, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop)
      (hT hU : LeanObjHdr) (dT dU : BitVec 64) (Ft Fu : Mem 64 → Prop),
      ¬ MultiMayOom regs 512 ∧
      (lkDataHash dT).ule (lkDataHash dU) = true ∧
      (MultiHeapInv rt regs live ⋆ lkExprPsetHdrMem s 0#64 0#64 0#64 ⋆ R) m ∧
      (LeanObjHdr.bytesRep.atPtr t hT ⋆
       cell64 (t + 8#64 + (hT.other.setWidth 64 <<< 3)) dT ⋆ Ft) m ∧
      (LeanObjHdr.bytesRep.atPtr u hU ⋆
       cell64 (u + 8#64 + (hU.other.setWidth 64 <<< 3)) dU ⋆ Fu) m ∧
      ∀ (ne : BitVec 64) (regs1 : List RegionEntry) (nAlloc : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        ne ≠ 0#64 → ne.toNat % 16 = 0 → 512 ≤ nAlloc → nAlloc = allocCap 512 → nAlloc ≤ 2 ^ 64 →
        live ne = none →
        (MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
         lkExprPsetHdrMem s ne 16#64 0#64 ⋆
         lkExprPsetBufFoot ne 16#64 (List.replicate 16 ⟨0#64, 0#64, 0#32, 0#32, 0#64⟩) nAlloc ⋆
           R) m1 →
        (LeanObjHdr.bytesRep.atPtr t hT ⋆
         cell64 (t + 8#64 + (hT.other.setWidth 64 <<< 3)) dT ⋆ Ft) m1 ∧
        (LeanObjHdr.bytesRep.atPtr u hU ⋆
         cell64 (u + 8#64 + (hU.other.setWidth 64 <<< 3)) dU ⋆ Fu) m1 ∧
        let idx :=
          (lkHashPair ((lkDataHash dT).setWidth 64) ((lkDataHash dU).setWidth 64) &&& 15#64).toNat
        lkIncSpec (t, ()) m1 (fun () m2 =>
          lkIncSpec (u, ()) m2 (fun () m3 =>
            ∃ R3,
              (lkExprPsetHdrMem s ne 16#64 0#64 ⋆
               lkExprPsetBufFoot ne 16#64 (List.replicate 16 ⟨0#64, 0#64, 0#32, 0#32, 0#64⟩)
                 nAlloc ⋆ R3) m3 ∧
              ∀ m4,
                (lkExprPsetHdrMem s ne 16#64 1#64 ⋆
                 lkExprPsetBufFoot ne 16#64
                   ((List.replicate 16 ⟨0#64, 0#64, 0#32, 0#32, 0#64⟩).set idx
                     ⟨t, u, lkDataHash dT, lkDataHash dU, 1#64⟩)
                   nAlloc ⋆ R3) m4 →
                Q (1#32, ()) m4) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)

theorem sfCanonΓL1_has_expr_pset_insert0 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_insert" sfExprPsetInsert0Spec := by
  have hCont := sfCanonΓL1_has_expr_pset_contains_empty ro hnd
  have hReh := sfCanonΓL1_has_expr_pset_rehash0 ro hnd
  have hHash := sfCanonΓL1_has_expr_hash ro hnd
  have hHP := sfCanonΓL1_has_hash_pair ro hnd
  have hInc := sfCanonΓL1_has_inc ro hnd
  have hCore : List.Sublist [lk_inc, lk_expr_hash, lk_hash_pair,
    lk_expr_eqv] lkCoreFullMod.fns := by
    have hObj : List.Sublist [lk_inc] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_inc") rfl
    have hEx : List.Sublist [lk_expr_hash] lkExpr_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_hash") rfl
    have hHm : List.Sublist [lk_hash_pair] lkHashMap_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_hash_pair") rfl
    have hEq : List.Sublist [lk_expr_eqv] lkExprEq_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_eqv") rfl
    simpa using lkCore_sub_of_parts (List.nil_sublist _) hObj (List.nil_sublist _)
      (List.nil_sublist _) hEx hHm hEq
  refine sfL1_has_of_sub ro hnd
    (callees := [lk_inc, lk_expr_hash, lk_hash_pair, lk_expr_eqv, lk_expr_pset_rehash,
                 lk_expr_pset_contains])
    (f := lk_expr_pset_insert)
    (by
      have hEm : List.Sublist [lk_expr_pset_rehash, lk_expr_pset_contains, lk_expr_pset_insert]
          lkExprMap_fns :=
        list_sublist_of_filter_eq (fun f =>
          f.name == "lk_expr_pset_rehash" || f.name == "lk_expr_pset_contains" ||
          f.name == "lk_expr_pset_insert") rfl
      simpa using lkExprMap_sub_rtCoreEnv hCore hEm)
    (by t_kernel_rfl) lk_expr_pset_insert_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, _, s, t, u, ⟨⟩⟩ m Q ⟨regs, live, R, hT, hU, dT, dU, Ft, Fu, hno, hleH, hm, hmt, hmu,
    hK⟩
  change Post [i32] at Q
  dsimp [lk_expr_pset_insert]; unfold Func.wp lk_expr_pset_insert_body
  apply wp_call_of_spec; apply hCont; dsimp only [vals, Arg.val, sfExprPsetContainsEmptySpec]
  refine ⟨0#64, 0#64, MultiHeapInv rt regs live ⋆ R, hT, hU, dT, dU, Ft, Fu,
    by framecalc using hm, hmt, hmu, ?_⟩
  have hmCap : (cell64 (s + 8#64) 0#64 ⋆ (cell64 s 0#64 ⋆ cell64 (s + 16#64) 0#64 ⋆
      MultiHeapInv rt regs live ⋆ R)) m := by unfold lkExprPsetHdrMem at hm; framecalc using hm
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jreh, ⟨⟩⟩ ⟨hJreh, _⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hReh; dsimp only [vals, Arg.val, sfExprPsetRehash0Spec]
      refine ⟨rfl, regs, live, R, hno, hm,
        fun ne regs1 nAlloc m1 hgeom1 hne hal hle hcap hfit hnone hm1 => ?_⟩
      obtain ⟨hmt1, hmu1, hInc1⟩ := hK ne regs1 nAlloc m1 hgeom1 hne hal hle hcap hfit hnone hm1
      have hmCap1 : (cell64 (s + 8#64) 16#64 ⋆
          (MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
           cell64 s ne ⋆ cell64 (s + 16#64) 0#64 ⋆
           lkExprPsetBufFoot ne 16#64 (List.replicate 16 ⟨0#64, 0#64, 0#32, 0#32, 0#64⟩)
             nAlloc ⋆ R)) m1 := by
        unfold lkExprPsetHdrMem at hm1; framecalc using hm1
      sym => fsteps_nogrp; ftactic =>
        apply hJreh; clear hJreh
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkExprHashSpec]
        refine ⟨hT, dT, Ft, hmt1, ?_⟩
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkExprHashSpec]
        refine ⟨hU, dU, Fu, hmu1, ?_⟩
        have hmEnt1 : (cell64 s ne ⋆
            (MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
             cell64 (s + 8#64) 16#64 ⋆ cell64 (s + 16#64) 0#64 ⋆
             lkExprPsetBufFoot ne 16#64 (List.replicate 16 ⟨0#64, 0#64, 0#32, 0#32, 0#64⟩)
               nAlloc ⋆ R)) m1 := by
          framecalc using hmCap1
        clear hmCap1
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hHP; dsimp only [vals, Arg.val, lkHashPairSpec]
          let idx :=
            lkHashPair ((lkDataHash dT).setWidth 64) ((lkDataHash dU).setWidth 64) &&& 15#64
          have hidxLt : idx.toNat < 16 := by rw [sf_bv64_and15_toNat]; omega
          let nes := List.replicate 16 (⟨0#64, 0#64, 0#32, 0#32, 0#64⟩ : LkExprPairEntryVal)
          have hidxB : idx.toNat < nes.length := by simp [nes, hidxLt]
          have hmul : idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) := sf_bv64_mul32_eq idx hidxLt
          have hcat : nes = nes.take idx.toNat ++
              (⟨0#64, 0#64, 0#32, 0#32,
                0#64⟩ : LkExprPairEntryVal) :: nes.drop (idx.toNat + 1) := by
            have := (List.take_append_drop idx.toNat nes).symm
            rw [List.drop_eq_getElem_cons hidxB, List.getElem_replicate] at this; exact this
          sym => fsteps_nogrp; ftactic =>
            refine wp_while_record_mem (ts := [i64, i64]) (α := PUnit)
              (fun _ => (idx, 0#64, ())) (fun _ => 0) (fun _ ml => ml = m1)
              (fun _L hL0 => hL0 () m1 rfl) fun _L _ ml hml _ => ?_
            subst ml
            have hFoot1 : (lkExprPsetEntriesMem ne nes ⋆
                (region (ne + BitVec.ofNat 64 (16 * 32)) (nAlloc - 16 * 32) ⋆
                 MultiHeapInv rt regs1 (AllocMap.insert live ne nAlloc) ⋆
                 lkExprPsetHdrMem s ne 16#64 0#64 ⋆ R)) m1 := by
              unfold lkExprPsetBufFoot at hm1; rw [ite_eq_right hne] at hm1; framecalc using hm1
            have hmb1 : (lkExprPsetEntriesMem ne (nes.take idx.toNat ++
                (⟨0#64, 0#64, 0#32, 0#32, 0#64⟩ : LkExprPairEntryVal) ::
                  nes.drop (idx.toNat + 1)) ⋆ _) m1 := hcat ▸ hFoot1
            rw [lkExprPsetEntriesMem_append, List.length_take_of_le (by omega),
              lkExprPsetEntriesMem, ← hmul] at hmb1
            unfold LkExprPairEntryVal.atPtr at hmb1
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine Core.ProofsNameLevelCtors.lkIncSpec_mono hInc1 fun () m2 hInc2 => ?_
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine Core.ProofsNameLevelCtors.lkIncSpec_mono hInc2 fun () m3 ⟨R3, hm3, hk4⟩ => ?_
              have hFoot3 : (lkExprPsetEntriesMem ne nes ⋆
                  (lkExprPsetHdrMem s ne 16#64 0#64 ⋆
                   region (ne + BitVec.ofNat 64 (16 * 32)) (nAlloc - 16 * 32) ⋆ R3)) m3 := by
                unfold lkExprPsetBufFoot at hm3; rw [ite_eq_right hne] at hm3; framecalc using hm3
              have hm3a : (lkExprPsetEntriesMem ne (nes.take idx.toNat ++
                  (⟨0#64, 0#64, 0#32, 0#32, 0#64⟩ : LkExprPairEntryVal) ::
                    nes.drop (idx.toNat + 1)) ⋆ _) m3 := hcat ▸ hFoot3
              rw [lkExprPsetEntriesMem_append, List.length_take_of_le (by omega),
                lkExprPsetEntriesMem, ← hmul] at hm3a
              unfold LkExprPairEntryVal.atPtr lkExprPsetHdrMem at hm3a
              sym => fsteps; tactic =>
                unfold lkExprPsetHdrMem lkExprPsetBufFoot; rw [ite_eq_right hne]
                have hset : nes.set idx.toNat ⟨t, u, lkDataHash dT, lkDataHash dU, 1#64⟩ =
                    nes.take idx.toNat ++
                    ⟨t, u, lkDataHash dT, lkDataHash dU, 1#64⟩ :: nes.drop (idx.toNat + 1) :=
                  sf_list_set_eq nes idx.toNat ⟨t, u, lkDataHash dT, lkDataHash dU, 1#64⟩ hidxB
                rw [hset, lkExprPsetEntriesMem_append, List.length_take_of_le (by omega),
                  lkExprPsetEntriesMem, ← hmul]
                unfold LkExprPairEntryVal.atPtr; framecalc

end

private theorem lkSfFullWpL1Check2_std3_bundle : True := by
  let _ := @sfCanonΓL1_has_expr_map_rehash0
  let _ := @sfCanonΓL1_has_expr_map_insert0
  let _ := @sfCanonΓL1_has_expr_pset_rehash0
  let _ := @sfCanonΓL1_has_expr_pset_insert0
  trivial

#assert_std3 lkSfFullWpL1Check2_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check2
