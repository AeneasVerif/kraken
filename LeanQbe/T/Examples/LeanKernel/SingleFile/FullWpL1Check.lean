/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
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
# Fast Layer-1 `SfHeapBudget1`, `LkEnv`, & Structural Validator WPs (`SingleFile/FullWpL1Check`)

Architecture-free (`0` ISA imports, `0` `Core.Cert` / `0` `Env.Cert` imports,
`0` `LkName.hash` / `0` `lkHashStrBlocks` in `#assert_std3` closure,
`set_option framecalc.check true`, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`):

1. **`SfHeapBudget1`:** reusable single-region buddy-page budget invariant (`k` guaranteed non-OOM
   small `≤ 2048 B` allocations surviving `c0_mheap_malloc` / `c0_mheap_free`).
2. **Direct Runtime & Local-Only `LkEnv` Capabilities in `sfCanonΓL1 lkSfRtLiveMod ro`:**
   - `lk_obj_tag`, `lk_ctor_get`, `lk_hmap_rehash`, non-OOM `lk_hmap_insert` on empty `cap = 0`.
   - `lk_env_init`, `lk_env_destroy`, `lk_env_rehash`, `lk_env_insert_slot`,
     `lk_env_find_raw` (`lk_sf_env_find_local` on `cap = 0`), `lk_env_contains` (`cap = 0`),
     `lk_env_insert_core` (`lk_sf_env_insert_core_local` into empty `cap = 0`),
     `lk_env_add_const` (into empty `cap = 0`).
3. **Structural DAG Validators on `Level.zero` / `Level.succ 0` & `Expr.sort`
(`Env/Environment.lean`):**
   - `lk_level_check_with_vis`, `lk_level_check_structural`, `lk_expr_check_structural`
     (exact `0` return with zero leaked heap allocations, preserving `SfHeapBudget1`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpL1Check leaked arch imports: {arch.toList}"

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

theorem lkCore_sub_of_parts {m o nm lv ex hm eq : List Fn}
    (hM : List.Sublist m c0MultiHeapMod.fns)
    (hO : List.Sublist o lkObj_fns)
    (hN : List.Sublist nm lkName_fns)
    (hL : List.Sublist lv lkLevel_fns)
    (hE : List.Sublist ex lkExpr_fns)
    (hH : List.Sublist hm lkHashMap_fns)
    (hQ : List.Sublist eq lkExprEq_fns) :
    List.Sublist (m ++ o ++ nm ++ lv ++ ex ++ hm ++ eq) lkCoreFullMod.fns := by
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
  have h1 := ((hM.trans (List.sublist_append_left _ lkMpzLimbPrims)).append hO).trans
    (List.sublist_append_left _ lkMpz_fns)
  exact ((((((h1.append hN).append hL).append hE).append hH).append hQ).trans
    (List.sublist_append_left _ _)).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))

private theorem lkEnvLocalCore_sub_rtCoreEnv {fs : List Fn}
    (hCD : List.Sublist fs (lkCoreFullMod.fns ++ lkDecl_fns)) {es : List Fn}
    (hE : List.Sublist es lkSfEnvLocalCore_fns) :
    List.Sublist (fs ++ es) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact (hCD.append hE).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))))))

private theorem lkEnvLocalRt_sub_rtCoreEnv {fs : List Fn}
    (hPre : List.Sublist fs (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns))
    {rs : List Fn} (hR : List.Sublist rs lkSfEnvLocalRt_fns) :
    List.Sublist (fs ++ rs) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact (hPre.append hR).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _))))))))))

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

theorem sf_geom_refl (regs : List RegionEntry) : SameRegionsGeom regs regs :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem sf_geom_trans {r1 r2 r3 : List RegionEntry}
    (h12 : SameRegionsGeom r1 r2) (h23 : SameRegionsGeom r2 r3) : SameRegionsGeom r1 r3 :=
  ⟨h23.1.trans h12.1, fun i hi1 hi3 =>
    let hi2 : i < r2.length := h12.1.symm ▸ hi1
    ⟨(h23.2 i hi2 hi3).1.trans (h12.2 i hi1 hi2).1,
     (h23.2 i hi2 hi3).2.1.trans (h12.2 i hi1 hi2).2.1,
     (h23.2 i hi2 hi3).2.2.trans (h12.2 i hi1 hi2).2.2⟩⟩

/-! ## 1. Reusable Single-Region Buddy-Page Budget (`SfHeapBudget1`) -/

/-- Single-region `C0MultiHeap` budget: `regs = [r0]` with live allocations supported on finite
`xs` and at least `k` free buddy pages remaining (`k` guaranteed non-OOM small `≤ 2048 B` allocs).
-/
@[expose] def SfHeapBudget1 (regs : List RegionEntry) (live : AllocMap) (k : Nat) : Prop :=
  ∃ (r0 : RegionEntry) (xs : List (BitVec 64 × Nat)),
    regs = [r0] ∧
    (∀ q c, live q = some c → (q, c) ∈ xs) ∧
    (xs.map (fun e => sfAllocPageSpan e.2)).sum + k ≤ calcNumPages r0.base r0.cap

theorem sfSlabStride_le_2048 (sc : Nat) : slabStride sc ≤ 2048 := by
  match sc with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 => decide
  | _ + 23 => simp [slabStride]

theorem sfAllocCap_le_2048 {sz : Nat} (hsz : sz ≤ 2048) : allocCap sz ≤ 2048 := by
  unfold allocCap; rw [ite_eq_left hsz]; exact sfSlabStride_le_2048 _

theorem sfHeapBudget1_mono {regs : List RegionEntry} {live : AllocMap} {k1 k2 : Nat}
    (hle : k1 ≤ k2) (h : SfHeapBudget1 regs live k2) : SfHeapBudget1 regs live k1 :=
  let ⟨r0, xs, hreg, hsup, hsum⟩ := h
  ⟨r0, xs, hreg, hsup, by omega⟩

theorem sfHeapBudget1_same {regs regs' : List RegionEntry} {live : AllocMap} {k : Nat}
    (h : SfHeapBudget1 regs live k) (hgeom : SameRegionsGeom regs regs') :
    SfHeapBudget1 regs' live k := by
  rcases h with ⟨r0, xs, rfl, hsup, hsum⟩
  rcases regs' with _ | ⟨r0', _ | _⟩
  · cases hgeom.1
  · have hg := hgeom.2 0 (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0)
    simp only [List.getElem_cons_zero] at hg
    exact ⟨r0', xs, rfl, hsup, by rw [hg.2.1, hg.2.2]; exact hsum⟩
  · cases hgeom.1

theorem sfHeapBudget1_erase {regs regs' : List RegionEntry} {live : AllocMap} {p : BitVec 64}
    {k : Nat} (h : SfHeapBudget1 regs live k) (hgeom : SameRegionsGeom regs regs') :
    SfHeapBudget1 regs' (AllocMap.erase live p) k := by
  obtain ⟨r0', xs, rfl, hsup, hsum⟩ := sfHeapBudget1_same h hgeom
  refine ⟨r0', xs, rfl, fun q c hq => hsup q c ?_, hsum⟩
  unfold AllocMap.erase at hq; split at hq
  · cases hq
  · exact hq

theorem sfHeapBudget1_alloc_small {regs regs' : List RegionEntry} {live : AllocMap}
    {p : BitVec 64} {cap k : Nat}
    (h : SfHeapBudget1 regs live (k + 1)) (hgeom : SameRegionsGeom regs regs')
    (hcap : cap ≤ 2048) :
    SfHeapBudget1 regs' (AllocMap.insert live p cap) k := by
  obtain ⟨r0', xs, rfl, hsup, hsum⟩ := sfHeapBudget1_same h hgeom
  refine ⟨r0', (p, cap) :: xs, rfl, fun q c hq => ?_, ?_⟩
  · unfold AllocMap.insert at hq
    by_cases hqp : q = p
    · subst hqp; simp at hq; subst hq; exact List.mem_cons_self
    · simp [hqp] at hq; exact List.mem_cons_of_mem _ (hsup q c hq)
  · simp only [List.map_cons, List.sum_cons]
    rw [show sfAllocPageSpan cap = 1 by unfold sfAllocPageSpan; rw [ite_eq_left hcap]]; omega

theorem sfHeapBudget1_not_multiMayOom {mh : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {R : Mem 64 → Prop} {m : Mem 64} {k sz : Nat}
    (hm : (MultiHeapInv mh regs live ⋆ R) m)
    (hb : SfHeapBudget1 regs live (k + 1)) (hsz : sz ≤ 2048) :
    ¬ MultiMayOom regs sz := by
  rcases hb with ⟨r0, xs, rfl, hsup, hsum⟩
  rcases sep_iff.mp hm with ⟨m1, _, _, _, ⟨st, _, hregs, hml, _⟩, _⟩
  have hr0Live : ∀ q c, r0.live q = some c → (q, c) ∈ xs := by
    intro q c hq
    have : multiLive [r0] q = some c := by simp [multiLive, hq]
    rw [hml] at this; exact hsup q c this
  exact not_multiMayOom_small_of_fin_live_sf List.mem_cons_self xs hsz hr0Live (by omega)

theorem sf_bv64_and15_toNat (x : BitVec 64) : (x &&& 15#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem sf_bv64_mul24_eq (idx : BitVec 64) (hlt : idx.toNat < 16) :
    idx * 24#64 = BitVec.ofNat 64 (idx.toNat * 24) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (24#64 : BitVec 64).toNat = 24 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

theorem sf_bv64_mul32_eq (idx : BitVec 64) (hlt : idx.toNat < 16) :
    idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

theorem sf_region_split_u64s {base : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : n * 8 ≤ 2 ^ 64) (hm : (region base (n * 8) ⋆ R) m) :
    ∃ vs : List (BitVec 64), vs.length = n ∧ (array64 base vs ⋆ R) m := by
  induction n generalizing base R with
  | zero => exact ⟨[], rfl, by simpa [region_zero, array64] using hm⟩
  | succ k ih =>
    have hsp := sf_region_split (a := base) (n₁ := 8) (n₂ := k * 8) (by omega)
      (by rwa [show 8 + k * 8 = (k + 1) * 8 by omega])
    have hsep : (region base 8 ⋆ (region (base + 8#64) (k * 8) ⋆ R)) m := by framecalc using hsp
    rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, hr8, hm2⟩
    obtain ⟨v0, hv0⟩ := region_to_cell_bits (b := 8) hr8
    have h1 : (region (base + 8#64) (k * 8) ⋆ (cell64 base v0 ⋆ R)) m := by
      have : (cell64 base v0 ⋆ (region (base + 8#64) (k * 8) ⋆ R)) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hv0, hm2⟩
      framecalc using this
    obtain ⟨vs, hvlen, hvs⟩ := ih (base := base + 8#64) (R := cell64 base v0 ⋆ R) (by omega) h1
    exact ⟨v0 :: vs, by simp [hvlen], by dsimp only [array64]; framecalc using hvs⟩

theorem sf_array64_to_region {base : BitVec 64} {vs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hn : vs.length * 8 ≤ 2 ^ 64) (hm : (array64 base vs ⋆ R) m) :
    (region base (vs.length * 8) ⋆ R) m := by
  induction vs generalizing base R with
  | nil => simpa [region_zero, array64] using hm
  | cons v rest ih =>
    dsimp only [array64] at hm
    have h1 : (region base 8 ⋆ (array64 (base + 8#64) rest ⋆ R)) m :=
      sep_mono (P := cell64 base v) (P' := region base 8) (fun _ => cell64_to_region8)
        (by framecalc using hm)
    have h2 := ih (base := base + 8#64) (R := region base 8 ⋆ R)
      (by simp at hn; omega) (by framecalc using h1)
    have h3 := sf_region_merge (a := base) (n₁ := 8) (n₂ := rest.length * 8)
      (by simp at hn; omega) (m := m) (by framecalc using h2)
    simpa [List.length_cons, Nat.add_mul, Nat.add_comm] using h3

private theorem sf_cell64_to_region8 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v ⋆ R) m) : (region a 8 ⋆ R) m :=
  sep_mono (fun _ => cell64_to_region8) hm

private theorem sf_slot24_to_region {p : BitVec 64} {e : BitVec 64 × BitVec 64 × BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (lkSlot24Cell p e ⋆ R) m) :
    (region p 24 ⋆ R) m := by
  unfold lkSlot24Cell at hm
  have h1 := sf_cell64_to_region8 (a := p) (v := e.1) (m := m) (by framecalc using hm)
  have h2 := sf_cell64_to_region8 (a := p + 8#64) (v := e.2.1) (m := m) (by framecalc using h1)
  have h3 := sf_cell64_to_region8 (a := p + 16#64) (v := e.2.2) (m := m) (by framecalc using h2)
  have m1 := sf_region_merge (a := p) (n₁ := 8) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using h3)
  have m2 := sf_region_merge (a := p) (n₁ := 16) (n₂ := 8) (by decide) (m :=
    m) (by framecalc using m1)
  exact m2

private theorem sf_slot24Array_to_region {base : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : es.length * 24 ≤ 2 ^ 64) (hm : (lkSlot24Array base es ⋆ R) m) :
    (region base (es.length * 24) ⋆ R) m := by
  induction es generalizing base R with
  | nil => simpa [region_zero, lkSlot24Array] using hm
  | cons e rest ih =>
    dsimp only [lkSlot24Array] at hm
    have h1 := sf_slot24_to_region (p := base) (e := e) (m := m) (by framecalc using hm)
    have h2 := ih (base := base + 24#64) (R := region base 24 ⋆ R)
      (by simp at hn; omega) (by framecalc using h1)
    have h3 := sf_region_merge (a := base) (n₁ := 24) (n₂ := rest.length * 24)
      (by simp at hn; omega) (m := m) (by framecalc using h2)
    simpa [List.length_cons, Nat.add_mul, Nat.add_comm] using h3

private theorem sf_slot24BufFoot_to_region {ne : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {aCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : ne ≠ 0#64) (hlen : es.length = 16) (hle : 384 ≤ aCap) (hfit : aCap ≤ 2 ^ 64)
    (hm : (lkSlot24BufFoot ne 16#64 es aCap ⋆ R) m) :
    (region ne aCap ⋆ R) m := by
  unfold lkSlot24BufFoot at hm; rw [ite_eq_right hne] at hm
  have h1 : (lkSlot24Array ne es ⋆ (region (ne + 384#64) (aCap - 384) ⋆ R)) m := by
    simp only [show (16#64 : BitVec 64).toNat * 24 = 384 from rfl] at hm
    framecalc using hm
  have hr := sf_slot24Array_to_region (by omega) h1
  rw [hlen] at hr
  have hmrg := sf_region_merge (a := ne) (n₁ := 384) (n₂ := aCap - 384) (by omega)
    (m := m) (by framecalc using hr)
  rwa [show 384 + (aCap - 384) = aCap by omega] at hmrg

/-! ## 2. Direct Runtime & Local-Only `LkEnv` Capabilities in `sfCanonΓL1` -/

theorem sfCanonΓL1_has_obj_tag (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_obj_tag" lkObjTagSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_obj_tag) (by simp [sfRtObjLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])

theorem sfCanonΓL1_has_ctor_get (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_get" lkCtorGetSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_ctor_get) (by simp [sfRtObjLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])

theorem sfCanonΓL1_has_hmap_rehash (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_hmap_rehash" lkHmapRehashSpec :=
  sfCanonΓL1_has_rtCore ro hnd (f := lk_hmap_rehash) (by simp [sfHmapPsetLive_fns]) rfl rfl rfl
    (by simp [lkRuntimeCertSpecs, lkContainersCertSpecs])

private theorem lkHmapCountUsed_zero_all_empty :
    ∀ (es : List (BitVec 64 × BitVec 64 × BitVec 64)),
      lkHmapCountUsed es = 0 →
      (∀ e ∈ es, e.2.2 = 0#64 ∨ e.2.2 = 1#64) →
      ∀ i (hi : i < es.length), (es[i]'hi).2.2 = 0#64
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | e :: rest, hc, hall, i, hi => by
    simp only [lkHmapCountUsed] at hc
    have he0 : e.2.2 = 0#64 := by
      rcases hall e List.mem_cons_self with h0 | h1
      · exact h0
      · simp [h1] at hc
    cases i with
    | zero => exact he0
    | succ j =>
      have hrc : lkHmapCountUsed rest = 0 := by simp [he0] at hc; exact hc
      exact lkHmapCountUsed_zero_all_empty rest hrc
        (fun x hx => hall x (List.mem_cons_of_mem _ hx)) j (Nat.lt_of_succ_lt_succ hi)

private theorem sf_leanObjHdr_toWord_csSz (h : LeanObjHdr) :
    (h.toWord >>> (32 : Nat)) &&& 65535#64 = h.csSz.setWidth 64 := by
  have h1 : (h.toWord >>> (32 : Nat)).setWidth 16 = h.csSz :=
    congrArg LeanObjHdr.csSz (LeanObjHdr.fromWord_toWord h)
  rw [← h1]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    show (65535#64 : BitVec 64).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem sf_leanObjHdr_toWord_tag32 (h : LeanObjHdr) :
    (h.toWord >>> (56 : Nat)).setWidth 32 = h.tag.setWidth 32 := by
  have h1 := congrArg BitVec.toNat (leanObjHdr_toWord_tag h)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow] at h1
  have hlt8 : h.toWord.toNat / 2 ^ 56 < 2 ^ 8 := by have := h.toWord.isLt; omega
  rw [Nat.mod_eq_of_lt hlt8] at h1
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h1,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := h.tag.isLt; omega),
    Nat.mod_eq_of_lt (by have := h.tag.isLt; omega)]
  exact (Nat.mod_eq_of_lt (by have := h.tag.isLt; omega)).symm

private theorem lkHmapLookup_single_self (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (key val : BitVec 64) (hlen : es.length = 16)
    (_hempty : ∀ j (hj : j < es.length), (es[j]'hj).2.2 = 0#64) :
    let idx := Runtime.ProofsContainers.lkHashU64 key &&& 15#64
    lkHmapLookup (es.set idx.toNat (key, val, 1#64)) 16#64 key = some (idx, val) := by
  intro idx
  have hlt : idx.toNat < 16 := by rw [sf_bv64_and15_toNat]; omega
  unfold lkHmapLookup
  rw [ite_eq_right (by decide), show (16#64 : BitVec 64).toNat = 16 from rfl,
    show (16#64 - 1#64 : BitVec 64) = 15#64 from rfl]
  unfold lkHmapProbeAux
  change (let e := (es.set idx.toNat (key, val, 1#64)).getD idx.toNat (0#64, 0#64, 0#64)
    if e.2.2 = 0#64 then none
    else if e.2.2 = 1#64 ∧ e.1 = key then some (idx, e.2.1)
    else lkHmapProbeAux (es.set idx.toNat (key, val, 1#64)) 15#64 key ((idx + 1#64) &&& 15#64) 15) =
    some (idx, val)
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_set, hlen]; exact hlt),
    Option.getD_some, List.getElem_set_self (by rw [List.length_set, hlen]; exact hlt)]
  simp

private theorem lkHmapProbeAux_succ (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (mask key idx : BitVec 64) (rem : Nat) :
    lkHmapProbeAux es mask key idx (rem + 1) =
      let e := es.getD idx.toNat (0#64, 0#64, 0#64)
      if e.2.2 = 0#64 then none
      else if e.2.2 = 1#64 ∧ e.1 = key then some (idx, e.2.1)
      else lkHmapProbeAux es mask key ((idx + 1#64) &&& mask) rem := rfl

private theorem lkHmapInsProbeAux_succ (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (cap mask key idx ft : BitVec 64) (rem : Nat) :
    lkHmapInsProbeAux es cap mask key idx ft (rem + 1) =
      let e := es.getD idx.toNat (0#64, 0#64, 0#64)
      if e.2.2 = 0#64 then
        if ft.toNat < cap.toNat then .insertTomb ft else .insertEmpty idx
      else if e.2.2 = 1#64 ∧ e.1 = key then .update idx e.2.1
      else
        let ft' := if e.2.2 = 2#64 ∧ ft = cap then idx else ft
        lkHmapInsProbeAux es cap mask key ((idx + 1#64) &&& mask) ft' rem := rfl

private theorem lkHmapLookup_single_other (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (key val k : BitVec 64) (hlen : es.length = 16) (hne : k ≠ key)
    (hempty : ∀ j (hj : j < es.length), (es[j]'hj).2.2 = 0#64) :
    let idx := Runtime.ProofsContainers.lkHashU64 key &&& 15#64
    lkHmapLookup (es.set idx.toNat (key, val, 1#64)) 16#64 k = none := by
  intro idx
  have hlt : idx.toNat < 16 := by rw [sf_bv64_and15_toNat]; omega
  let idxK := Runtime.ProofsContainers.lkHashU64 k &&& 15#64
  have hltK : idxK.toNat < 16 := by rw [sf_bv64_and15_toNat]; omega
  unfold lkHmapLookup
  rw [ite_eq_right (by decide), show (16#64 : BitVec 64).toNat = 16 from rfl,
    show (16#64 - 1#64 : BitVec 64) = 15#64 from rfl, lkHmapProbeAux_succ]
  change (let e := (es.set idx.toNat (key, val, 1#64)).getD idxK.toNat (0#64, 0#64, 0#64)
    if e.2.2 = 0#64 then none
    else if e.2.2 = 1#64 ∧ e.1 = k then some (idxK, e.2.1)
    else lkHmapProbeAux (es.set idx.toNat (key, val, 1#64)) 15#64 k ((idxK + 1#64) &&& 15#64) 15) =
    none
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_set, hlen]; exact hltK), Option.getD_some]
  by_cases heq : idx.toNat = idxK.toNat
  · rw [heq, List.getElem_set_self (by rw [List.length_set, hlen]; exact hltK)]
    simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte, true_and, hne.symm]
    let idx2 := (idxK + 1#64) &&& 15#64
    have hlt2 : idx2.toNat < 16 := by rw [sf_bv64_and15_toNat]; omega
    have h2 : idx2.toNat = (idxK.toNat + 1) % 16 := by
      dsimp only [idx2]; rw [sf_bv64_and15_toNat, BitVec.toNat_add,
        show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega : idxK.toNat + 1 < 2 ^ 64)]
    have hne2 : idxK.toNat ≠ idx2.toNat := by rw [h2]; omega
    rw [lkHmapProbeAux_succ]
    change (let e := (es.set idxK.toNat (key, val, 1#64)).getD idx2.toNat (0#64, 0#64, 0#64)
      if e.2.2 = 0#64 then none
      else if e.2.2 = 1#64 ∧ e.1 = k then some (idx2, e.2.1)
      else lkHmapProbeAux (es.set idxK.toNat (key, val,
        1#64)) 15#64 k ((idx2 + 1#64) &&& 15#64) 14) =
      none
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_set, hlen]; exact hlt2),
      Option.getD_some, List.getElem_set_ne hne2]
    dsimp only; rw [hempty idx2.toNat (by omega)]; simp
  · rw [List.getElem_set_ne heq]; dsimp only; rw [hempty idxK.toNat (by omega)]; simp

private theorem lkHmapCountUsed_set_used :
    ∀ (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (i : Nat) (hi : i < es.length)
      (k v : BitVec 64), (es[i]'hi).2.2 = 0#64 →
      lkHmapCountUsed (es.set i (k, v, 1#64)) = lkHmapCountUsed es + 1
  | [], _, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | e :: rest, 0, _, k, v, he0 => by
    change e.2.2 = 0#64 at he0
    simp only [List.set, lkHmapCountUsed, he0, show (0#64 : BitVec 64) ≠ 1#64 by decide,
      ↓reduceIte]; omega
  | e :: rest, i + 1, hi, k, v, he0 => by
    simp only [List.set, lkHmapCountUsed]
    rw [lkHmapCountUsed_set_used rest i (Nat.lt_of_succ_lt_succ hi) k v he0]; omega

/-- Exact non-OOM `lk_hmap_insert` spec on an empty (`entries = 0, cap = 0, len = 0, tombs = 0`,
`¬ MultiMayOom regs 384`) hash map: allocates `16`-slot buffer `es0` (all empty), sets slot
`lkHashU64 key &&& 15` to `(key, val, 1)`, returns `1`. -/
@[expose] def sfHmapInsertEmptySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (mh, p, key, val, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
      ¬ MultiMayOom regs 384 ∧
      (MultiHeapInv mh regs live ⋆ lkHmapHdrMem p 0#64 0#64 0#64 0#64 ⋆ R) m ∧
      ∀ (regs1 : List RegionEntry) (ne : BitVec 64)
        (es0 : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap1 : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        ne ≠ 0#64 → ne.toNat % 16 = 0 → live ne = none →
        384 ≤ allocCap1 → allocCap1 ≤ 2 ^ 64 →
        es0.length = 16 → (∀ j (hj : j < es0.length), (es0[j]'hj).2.2 = 0#64) →
        lkHmapCountUsed es0 = 0 →
        (MultiHeapInv mh regs1 (AllocMap.insert live ne allocCap1) ⋆
         lkHmapHdrMem p ne 16#64 1#64 0#64 ⋆
         lkSlot24BufFoot ne 16#64
           (es0.set (Runtime.ProofsContainers.lkHashU64 key &&& 15#64).toNat (key, val, 1#64))
           allocCap1 ⋆ R) m1 →
        Q (1#64, ()) m1

theorem sfCanonΓL1_has_hmap_insert_empty (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_hmap_insert" sfHmapInsertEmptySpec := by
  have hH64 := sfCanonΓL1_has_hash_u64 ro hnd
  have hReh := sfCanonΓL1_has_hmap_rehash ro hnd
  have hSub : List.Sublist [lk_hash_u64, lk_hmap_rehash, lk_hmap_insert] lkSfRtCoreEnv_fns := by
    have hHm : List.Sublist [lk_hash_u64, lk_hmap_rehash, lk_hmap_insert] lkHashMap_fns :=
      list_sublist_of_filter_eq (fun f =>
        f.name == "lk_hash_u64" || f.name == "lk_hmap_rehash" || f.name == "lk_hmap_insert") rfl
    have hCore : List.Sublist [lk_hash_u64, lk_hmap_rehash, lk_hmap_insert] lkCoreFullMod.fns := by
      simpa using lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _)
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hHm (List.nil_sublist _)
    exact lkCore_sub_rtCoreEnv hCore
  refine sfL1_has_of_sub ro hnd (callees := [lk_hash_u64, lk_hmap_rehash]) (f := lk_hmap_insert)
    hSub (by t_kernel_rfl) lk_hmap_insert_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨mh, p, key, val, ⟨⟩⟩ m Q ⟨regs, live, R, hno, hm, hQ⟩
  change Post [i64] at Q
  dsimp [lk_hmap_insert]; unfold Func.wp lk_hmap_insert_body
  have hmHdr : (cell64 (p + 8#64) 0#64 ⋆ (cell64 p 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ MultiHeapInv mh regs live ⋆ R)) m := by
    unfold lkHmapHdrMem at hm; framecalc using hm
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩
    sym => fsteps_nogrp; ftactic =>
      apply hJ1; clear hJ1
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hReh; dsimp only [vals, Arg.val, lkHmapRehashSpec]
          refine ⟨regs, live, 0#64, 0#64, 0#64, 0#64, [], 0, R,
            fun h => absurd rfl h,
              by unfold lkSlot24BufFoot; simp only [↓reduceIte]; framecalc using hm,
            fun ok m1 hres => ?_⟩
          rcases hres with ⟨rfl, hbad, _⟩ |
              ⟨rfl, _, _, _, _, regs1, ne, newEs, newAlloc, hgeom1, hne, hal, hnone,
               hle, hfit, hlen, hcnt, hall01, _, hm1⟩
          · rcases hbad with h | h | h | h | h
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · exact absurd h hno
          · simp only [↓reduceIte] at hcnt hm1
            have hmCap1 : (cell64 (p + 8#64) 16#64 ⋆
                (MultiHeapInv mh regs1 (AllocMap.insert live ne newAlloc) ⋆
                 cell64 p ne ⋆ cell64 (p + 16#64) 0#64 ⋆ cell64 (p + 24#64) 0#64 ⋆
                 lkSlot24BufFoot ne 16#64 newEs newAlloc ⋆ R)) m1 := by
              unfold lkHmapHdrMem at hm1; framecalc using hm1
            sym => fsteps_nogrp; ftactic =>
              apply hJ2; clear hJ2
              have hmEnt1 : (cell64 p ne ⋆
                  (MultiHeapInv mh regs1 (AllocMap.insert live ne newAlloc) ⋆
                   cell64 (p + 8#64) 16#64 ⋆ cell64 (p + 16#64) 0#64 ⋆ cell64 (p + 24#64) 0#64 ⋆
                   lkSlot24BufFoot ne 16#64 newEs newAlloc ⋆ R)) m1 := by
                framecalc using hmCap1
              clear hmCap1
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hH64
                dsimp only [vals, Arg.val, Runtime.ProofsContainers.lkHashU64Spec]
                let idx := Runtime.ProofsContainers.lkHashU64 key &&& 15#64
                have hidxLt : idx.toNat < 16 := by rw [sf_bv64_and15_toNat]; omega
                have hlen16 : newEs.length = 16 := by simpa using hlen
                have hidxB : idx.toNat < newEs.length := by omega
                have hempty : ∀ j (hj : j < newEs.length), (newEs[j]'hj).2.2 = 0#64 :=
                  lkHmapCountUsed_zero_all_empty newEs hcnt hall01
                have hst0 : (newEs[idx.toNat]'hidxB).2.2 = 0#64 := hempty idx.toNat hidxB
                have hbuf1 : (lkSlot24Array ne newEs ⋆
                    (region (ne + BitVec.ofNat 64 (16 * 24)) (newAlloc - 16 * 24) ⋆
                     MultiHeapInv mh regs1 (AllocMap.insert live ne newAlloc) ⋆
                     lkHmapHdrMem p ne 16#64 0#64 0#64 ⋆ R)) m1 := by
                  unfold lkSlot24BufFoot at hm1; rw [ite_eq_right hne] at hm1; framecalc using hm1
                rcases sep_iff.mp hbuf1 with ⟨ma, mb, hu, hd, hma, hmb⟩
                obtain ⟨Ra, hslot, hrepack⟩ := lkSlot24Array_focus ne newEs idx.toNat hidxB ma hma
                have hmSlot : (lkSlot24Cell (ne + idx * 24#64) (newEs[idx.toNat]'hidxB) ⋆
                    (Ra ⋆ region (ne + BitVec.ofNat 64 (16 * 24)) (newAlloc - 16 * 24) ⋆
                     MultiHeapInv mh regs1 (AllocMap.insert live ne newAlloc) ⋆
                     lkHmapHdrMem p ne 16#64 0#64 0#64 ⋆ R)) m1 := by
                  rw [sf_bv64_mul24_eq idx hidxLt]
                  have : ((lkSlot24Cell (ne + BitVec.ofNat 64 (idx.toNat * 24))
                      (newEs[idx.toNat]'hidxB) ⋆ Ra) ⋆
                      (region (ne + BitVec.ofNat 64 (16 * 24)) (newAlloc - 16 * 24) ⋆
                       MultiHeapInv mh regs1 (AllocMap.insert live ne newAlloc) ⋆
                       lkHmapHdrMem p ne 16#64 0#64 0#64 ⋆ R)) m1 :=
                    sep_iff.mpr ⟨ma, mb, hu, hd, hslot, hmb⟩
                  framecalc using this
                unfold lkSlot24Cell lkHmapHdrMem at hmSlot
                rw [hst0] at hmSlot
                sym => fsteps_nogrp; ftactic =>
                  refine wp_while_record_mem (ts := [i64, i64, i64]) (α := PUnit)
                    (fun _ => (idx, 16#64, 0#64, ())) (fun _ => 0)
                    (fun _ ml => ml = m1)
                    (fun _L hL => hL () m1 rfl)
                    fun _L _ ml hml _ => ?_
                  subst hml
                  have hQ1 : ∀ m2, (cell64 (ne + idx * 24#64) key ⋆
                      cell64 (ne + idx * 24#64 + 8#64) val ⋆
                      cell64 (ne + idx * 24#64 + 16#64) 1#64 ⋆
                      cell64 (p + 16#64) 1#64 ⋆ cell64 p ne ⋆ cell64 (p + 8#64) 16#64 ⋆
                      cell64 (p + 24#64) 0#64 ⋆
                      Ra ⋆ region (ne + BitVec.ofNat 64 (16 * 24)) (newAlloc - 16 * 24) ⋆
                      MultiHeapInv mh regs1 (AllocMap.insert live ne newAlloc) ⋆ R) m2 →
                      Q (1#64, ()) m2 := by
                    intro m2 hm2
                    refine hQ regs1 ne newEs newAlloc m2 hgeom1 hne hal hnone hle hfit hlen
                      hempty hcnt ?_
                    have hsep2 : ((lkSlot24Cell (ne + BitVec.ofNat 64 (idx.toNat * 24))
                        (key, val, 1#64) ⋆ Ra) ⋆
                        (region (ne + BitVec.ofNat 64 (16 * 24)) (newAlloc - 16 * 24) ⋆
                         MultiHeapInv mh regs1 (AllocMap.insert live ne newAlloc) ⋆
                         lkHmapHdrMem p ne 16#64 1#64 0#64 ⋆ R)) m2 := by
                      rw [← sf_bv64_mul24_eq idx hidxLt]
                      unfold lkSlot24Cell lkHmapHdrMem; framecalc using hm2
                    have hrep : (lkSlot24Array ne (newEs.set idx.toNat (key, val, 1#64)) ⋆
                        (region (ne + BitVec.ofNat 64 (16 * 24)) (newAlloc - 16 * 24) ⋆
                         MultiHeapInv mh regs1 (AllocMap.insert live ne newAlloc) ⋆
                         lkHmapHdrMem p ne 16#64 1#64 0#64 ⋆ R)) m2 :=
                      sep_mono (fun _ hx => hrepack (key, val, 1#64) _ hx) hsep2
                    unfold lkSlot24BufFoot; rw [ite_eq_right hne]; framecalc using hrep
                  clear hQ hm hm1 hmHdr hmEnt1 hbuf1 hma hmb hslot hrepack
                  sym => fsteps; tactic => framecalc

/-- `lk_env_init(env, tl)` spec writing all `9` fields of `LkEnv` (`64` B). -/
@[expose] def sfEnvInitSpec : Spec [i64, i32] [] :=
  fun (env, tl, ()) m Q _ =>
    ∃ (es0 c0 l0 t0 : BitVec 64) (q0 tl0 : BitVec 32) (v0 u0 g0 : BitVec 64)
      (R : Mem 64 → Prop),
      (lkEnvFullMem env es0 c0 l0 t0 q0 tl0 v0 u0 g0 ⋆ R) m ∧
      ∀ m', (lkEnvFullMem env 0#64 0#64 0#64 0#64 256#32 tl 0#64 0#64 0#64 ⋆ R) m' → Q () m'

theorem sfCanonΓL1_has_env_init (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_init" sfEnvInitSpec := by
  have hE : List.Sublist [lk_env_init] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_env_init") rfl
  refine sfL1_has_of_sub ro hnd (callees := []) (f := lk_env_init)
    (lkEnvLocalCore_sub_rtCoreEnv (List.nil_sublist _) hE)
    (by t_kernel_rfl) lk_env_init_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨env, tl, ⟨⟩⟩ m Q ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, R, hm, hQ⟩
  dsimp [lk_env_init]; unfold Func.wp lk_env_init_body
  unfold lkEnvFullMem lkEnvStructMem at hm
  sym => fsteps; tactic => unfold lkEnvFullMem lkEnvStructMem; framecalc

theorem sfCanonΓL1_has_env_destroy (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_destroy" lkEnvDestroySpec := by
  have hDec := sfCanonΓL1_has_dec_core ro hnd
  have hFree := sfCanonΓL1_has_mheap_free ro hnd
  have hCore : List.Sublist [c0_mheap_free, lk_dec] lkCoreFullMod.fns := by
    have hMh : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_free") rfl
    have hObj : List.Sublist [lk_dec] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_dec") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    exact (((hMh.trans (List.sublist_append_left _ _)).append hObj).trans
      (List.sublist_append_left _ _)).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _))))))))
  have hE : List.Sublist [lk_env_destroy] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_env_destroy") rfl
  exact sfL1_has_of_sub ro hnd (callees := [c0_mheap_free, lk_dec]) (f := lk_env_destroy)
    (lkEnvLocalCore_sub_rtCoreEnv (hCore.trans (List.sublist_append_left _ _)) hE)
    (by t_kernel_rfl) lk_env_destroy_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_destroy_wp _ hDec hFree xs m Q _ hs)

theorem sfCanonΓL1_has_env_rehash (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_rehash" lkEnvRehashSpec := by
  have hMalloc := sfCanonΓL1_has_mheap_malloc ro hnd
  have hFree := sfCanonΓL1_has_mheap_free ro hnd
  have hCore : List.Sublist [c0_mheap_malloc, c0_mheap_free] lkCoreFullMod.fns := by
    have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f =>
        f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    exact hMh.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))))))))))
  have hE : List.Sublist [lk_env_rehash] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_env_rehash") rfl
  exact sfL1_has_of_sub ro hnd (callees := [c0_mheap_malloc, c0_mheap_free]) (f := lk_env_rehash)
    (lkEnvLocalCore_sub_rtCoreEnv (hCore.trans (List.sublist_append_left _ _)) hE)
    (by t_kernel_rfl) lk_env_rehash_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_rehash_wp _ hMalloc hFree xs m Q _ hs)

/-- Frame-friendly `lk_env_insert_slot` spec on an empty 16-slot table allowing `lk_inc` to
update refcounts inside the frame (`∃ R3` after the two `lkIncSpec` calls). -/
@[expose] def sfEnvInsertSlotEmpty16Spec : Spec [i64, i64, i64, i64] [i32] :=
  fun (env, name, h, cinfo, ()) m Q _ =>
    ∃ (es : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64) (R : Mem 64 → Prop),
      (lkEnvFullMem env es 16#64 0#64 0#64 qi tl ver upEnv upGen ⋆
       lkEnvSlots es (List.replicate 16 LkEnvSlot.empty) ⋆ R) m ∧
      lkIncSpec (name, ()) m
        (fun () m1 =>
          lkIncSpec (cinfo, ()) m1
            (fun () m2 =>
              ∃ R2 : Mem 64 → Prop,
                (lkEnvFullMem env es 16#64 0#64 0#64 qi tl ver upEnv upGen ⋆
                 lkEnvSlots es (List.replicate 16 LkEnvSlot.empty) ⋆ R2) m2 ∧
                ∀ m3,
                  (lkEnvFullMem env es 16#64 1#64 0#64 qi tl (ver + 1#64) upEnv upGen ⋆
                   lkEnvSlots es ((List.replicate 16 LkEnvSlot.empty).set
                     (h &&& 15#64).toNat ⟨name, h, cinfo, 1#64⟩) ⋆ R2) m3 →
                  Q (0#32, ()) m3)
            (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)

theorem sfCanonΓL1_has_env_insert_slot_empty16 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_insert_slot" sfEnvInsertSlotEmpty16Spec := by
  have hInc := sfCanonΓL1_has_inc ro hnd
  have hCore : List.Sublist [lk_inc] lkCoreFullMod.fns := by
    have hObj : List.Sublist [lk_inc] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_inc") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    exact hObj.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))))
  have hE : List.Sublist [lk_env_insert_slot] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_env_insert_slot") rfl
  refine sfL1_has_of_sub ro hnd (callees := [lk_inc]) (f := lk_env_insert_slot)
    (lkEnvLocalCore_sub_rtCoreEnv (hCore.trans (List.sublist_append_left _ _)) hE)
    (by t_kernel_rfl) lk_env_insert_slot_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨env, name, h, cinfo, ⟨⟩⟩ m Q ⟨es, qi, tl, ver, upEnv, upGen, R, hm, hInc1⟩
  dsimp [lk_env_insert_slot]; unfold Func.wp lk_env_insert_slot_body
  let idx := h &&& 15#64
  have hidxLt : idx.toNat < 16 := by dsimp only [idx]; rw [sf_bv64_and15_toNat]; omega
  have hidxNe16 : idx ≠ 16#64 := fun he => by
    have := congrArg BitVec.toNat he; simp at this; omega
  have hm32 : idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmUnf := hm; unfold lkEnvFullMem lkEnvStructMem at hmUnf
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_mem (ts := [i64, i64, i64, i64]) (α := Bool)
      (fun b => (idx, 16#64, 0#64, if b then idx else 16#64, ()))
      (fun b => if b then 0 else 1) (fun _ ml => ml = m)
      (fun _L hL0 => hL0 false m rfl) fun _L b ml hml ih => ?_
    subst ml; dsimp only [Blocks.get] at ih ⊢
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsp :=
        lkEnvSlots_split es (List.replicate 16 LkEnvSlot.empty) idx.toNat (by simp [hidxLt])
      have hmSlot : (LkEnvSlot.empty.atPtr (es + idx * 32#64) ⋆
          (lkEnvSlots es ((List.replicate 16 LkEnvSlot.empty).take idx.toNat) ⋆
           lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
             ((List.replicate 16 LkEnvSlot.empty).drop (idx.toNat + 1)) ⋆
           lkEnvFullMem env es 16#64 0#64 0#64 qi tl ver upEnv upGen ⋆ R)) m := by
        rw [hm32]; rw [hsp, List.getElem_replicate] at hm; framecalc using hm
      unfold LkEnvSlot.atPtr LkEnvSlot.empty at hmSlot
      have hnext := ih true m (by decide) rfl
      clear ih hm hmUnf
      sym => fsteps
    · simp only [↓reduceIte]
      clear ih hm hmUnf
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine Core.ProofsNameLevelCtors.lkIncSpec_mono hInc1 fun () m2 hInc2 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
          refine Core.ProofsNameLevelCtors.lkIncSpec_mono hInc2 fun () m3 ⟨R2, hm3, hPost⟩ => ?_
          have hsp :=
            lkEnvSlots_split es (List.replicate 16 LkEnvSlot.empty) idx.toNat (by simp [hidxLt])
          have hm3D : (LkEnvSlot.empty.atPtr (es + idx * 32#64) ⋆
              lkEnvFullMem env es 16#64 0#64 0#64 qi tl ver upEnv upGen ⋆
              (lkEnvSlots es ((List.replicate 16 LkEnvSlot.empty).take idx.toNat) ⋆
               lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
                 ((List.replicate 16 LkEnvSlot.empty).drop (idx.toNat + 1)) ⋆ R2)) m3 := by
            rw [hm32]; rw [hsp, List.getElem_replicate] at hm3; framecalc using hm3
          unfold LkEnvSlot.atPtr LkEnvSlot.empty lkEnvFullMem lkEnvStructMem at hm3D
          clear hm3
          sym => fsteps; tactic =>
            rename_i m4 hm4
            rw [lkEnvSlots_set es (List.replicate 16 LkEnvSlot.empty) idx.toNat (by simp [hidxLt])]
            unfold lkEnvFullMem lkEnvStructMem LkEnvSlot.atPtr
            rw [← hm32]; framecalc using hm4

theorem sfCanonΓL1_has_env_insert_slot (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_insert_slot" lkEnvInsertSlotSpec := by
  have hInc := sfCanonΓL1_has_inc ro hnd
  have hCore : List.Sublist [lk_inc] lkCoreFullMod.fns := by
    have hObj : List.Sublist [lk_inc] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_inc") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    exact hObj.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))))
  have hE : List.Sublist [lk_env_insert_slot] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_env_insert_slot") rfl
  exact sfL1_has_of_sub ro hnd (callees := [lk_inc]) (f := lk_env_insert_slot)
    (lkEnvLocalCore_sub_rtCoreEnv (hCore.trans (List.sublist_append_left _ _)) hE)
    (by t_kernel_rfl) lk_env_insert_slot_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_insert_slot_wp _ hInc xs m Q _ hs)

/-- Zero-alloc `lk_env_find_raw` (`lk_sf_env_find_local`) spec on an empty (`cap = 0`) env. -/
@[expose] def sfEnvFindEmptySpec : Spec [i64, i64, i64] [i64] :=
  fun (_, env, name, ()) m Q _ =>
    env ≠ 0#64 ∧ name ≠ 0#64 ∧
    ∃ (es len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64)
      (R : Mem 64 → Prop),
      (lkEnvFullMem env es 0#64 len tombs qi tl ver upEnv upGen ⋆ R) m ∧
      Q (0#64, ()) m

theorem sfCanonΓL1_has_env_find_raw_empty (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_find_raw" sfEnvFindEmptySpec := by
  have hCore : List.Sublist [lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
    have hNm : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
    exact (hNm.trans (List.sublist_append_right _ _)).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))
  have hE : List.Sublist [{ lk_sf_env_find_local with name := "lk_env_find_raw" }]
      lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_env_find_raw") rfl
  refine sfL1_has_of_sub ro hnd (callees := [lk_name_hash, lk_name_eq])
    (f := { lk_sf_env_find_local with name := "lk_env_find_raw" })
    (lkEnvLocalCore_sub_rtCoreEnv (hCore.trans (List.sublist_append_left _ _)) hE)
    (by t_kernel_rfl) lk_sf_env_find_local_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨_, env, name, ⟨⟩⟩ m Q ⟨henv, hnm, es, len, tombs, qi, tl, ver, upEnv, upGen, R, hm, hQ⟩
  dsimp [lk_sf_env_find_local]; unfold Func.wp lk_sf_env_find_local_body
  unfold lkEnvFullMem lkEnvStructMem at hm
  sym => fsteps

/-- Zero-alloc `lk_env_contains` spec on an empty (`cap = 0`) env. -/
@[expose] def sfEnvContainsEmptySpec : Spec [i64, i64, i64] [i32] :=
  fun (_, env, name, ()) m Q _ =>
    env ≠ 0#64 ∧ name ≠ 0#64 ∧
    ∃ (es len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64)
      (R : Mem 64 → Prop),
      (lkEnvFullMem env es 0#64 len tombs qi tl ver upEnv upGen ⋆ R) m ∧
      Q (0#32, ()) m

theorem sfCanonΓL1_has_env_contains_empty (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_contains" sfEnvContainsEmptySpec := by
  have hRaw := sfCanonΓL1_has_env_find_raw_empty ro hnd
  have hE : List.Sublist [{ lk_sf_env_find_local with name := "lk_env_find_raw" }, lk_env_contains]
      lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq (fun f =>
      f.name == "lk_env_find_raw" || f.name == "lk_env_contains") rfl
  refine sfL1_has_of_sub ro hnd
    (callees := [{ lk_sf_env_find_local with name := "lk_env_find_raw" }])
    (f := lk_env_contains)
    (lkEnvLocalCore_sub_rtCoreEnv (List.nil_sublist _) hE)
    (by t_kernel_rfl) lk_env_contains_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨_, env, name, ⟨⟩⟩ m Q ⟨henv, hnm, es, len, tombs, qi, tl, ver, upEnv, upGen, R, hm, hQ⟩
  dsimp [lk_env_contains]; unfold Func.wp lk_env_contains_body
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hRaw; dsimp only [vals, Arg.val, sfEnvFindEmptySpec]
    refine ⟨henv, hnm, es, len, tombs, qi, tl, ver, upEnv, upGen, R, hm, ?_⟩
    sym => fsteps

private theorem lkEnvFindInsertSlot_replicate16 (h : BitVec 64) :
    lkEnvFindInsertSlot (List.replicate 16 LkEnvSlot.empty) 15#64 (h &&& 15#64) 16#64 16#64 16 =
      some (h &&& 15#64, false) := by
  have hlt : (h &&& 15#64).toNat < 16 := by rw [sf_bv64_and15_toNat]; omega
  unfold lkEnvFindInsertSlot
  rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hlt), List.getElem_replicate]
  simp [LkEnvSlot.empty]

/-- Exact non-OOM `lk_env_insert_core` (`lk_sf_env_insert_core_local`) spec inserting a `Defn`
`ConstantInfo` (`tag = 1`) into an empty (`entries = 0, cap = 0, len = 0, tombs = 0`,
`¬ MultiMayOom regs 512`) environment with `allow_overwrite = 0`. -/
@[expose] def sfEnvInsertCoreEmptyDefnSpec : Spec [i64, i64, i64, i64, i32] [i32] :=
  fun (rt, _, env, cinfo, allowOw, ()) m Q _ =>
    rt ≠ 0#64 ∧ env ≠ 0#64 ∧ cinfo ≠ 0#64 ∧ isTaggedScalar cinfo = false ∧ allowOw = 0#32 ∧
    ∃ (regs : List RegionEntry) (live : AllocMap) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64)
      (R : Mem 64 → Prop)
      (hCi : LeanObjHdr) (valPtr : BitVec 64) (hVal : LeanObjHdr) (cvalPtr : BitVec 64)
      (namePtr : BitVec 64) (hNm : LeanObjHdr) (nmHash : BitVec 64)
      (F1 F2 F3 F4 : Mem 64 → Prop),
      ¬ MultiMayOom regs 512 ∧
      hCi.tag = 1#8 ∧ namePtr ≠ 0#64 ∧ isTaggedScalar namePtr = false ∧
      (MultiHeapInv rt regs live ⋆
       lkEnvFullMem env 0#64 0#64 0#64 0#64 qi tl ver upEnv upGen ⋆ R) m ∧
      (LeanObjHdr.bytesRep.atPtr cinfo hCi ⋆ cell64 (cinfo + 8#64) valPtr ⋆ F1) m ∧
      (LeanObjHdr.bytesRep.atPtr valPtr hVal ⋆ cell64 (valPtr + 8#64) cvalPtr ⋆ F2) m ∧
      (cell64 (cvalPtr + 8#64) namePtr ⋆ F3) m ∧
      (LeanObjHdr.bytesRep.atPtr namePtr hNm ⋆ cell64 (namePtr + 24#64) nmHash ⋆ F4) m ∧
      ∀ (ne : BitVec 64) (regs1 : List RegionEntry) (newAlloc : Nat) (m1 : Mem 64),
        SameRegionsGeom regs regs1 →
        ne ≠ 0#64 → ne.toNat % 16 = 0 → 512 ≤ newAlloc →
        newAlloc = allocCap 512 → newAlloc ≤ 2 ^ 64 → live ne = none →
        (MultiHeapInv rt regs1 (AllocMap.insert live ne newAlloc) ⋆
         lkEnvFullMem env ne 16#64 0#64 0#64 qi tl (ver + 1#64) upEnv upGen ⋆
         lkEnvSlots ne (List.replicate 16 LkEnvSlot.empty) ⋆
         region (ne + 512#64) (newAlloc - 512) ⋆ R) m1 →
        lkIncSpec (namePtr, ()) m1
          (fun () m2 =>
            lkIncSpec (cinfo, ()) m2
              (fun () m3 =>
                ∃ R3 : Mem 64 → Prop,
                  (MultiHeapInv rt regs1 (AllocMap.insert live ne newAlloc) ⋆
                   lkEnvFullMem env ne 16#64 0#64 0#64 qi tl (ver + 1#64) upEnv upGen ⋆
                   lkEnvSlots ne (List.replicate 16 LkEnvSlot.empty) ⋆
                   region (ne + 512#64) (newAlloc - 512) ⋆ R3) m3 ∧
                  ∀ m4,
                    (MultiHeapInv rt regs1 (AllocMap.insert live ne newAlloc) ⋆
                     lkEnvFullMem env ne 16#64 1#64 0#64 qi tl (ver + 2#64) upEnv upGen ⋆
                     lkEnvSlots ne ((List.replicate 16 LkEnvSlot.empty).set
                       (nmHash &&& 15#64).toNat ⟨namePtr, nmHash, cinfo, 1#64⟩) ⋆
                     region (ne + 512#64) (newAlloc - 512) ⋆ R3) m4 →
                    Q (0#32, ()) m4)
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)

theorem sfCanonΓL1_has_env_insert_core_empty_defn (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_insert_core" sfEnvInsertCoreEmptyDefnSpec := by
  have hKind := sfCanonΓL1_has_cinfo_kind ro hnd
  have hName := sfCanonΓL1_has_cinfo_name ro hnd
  have hHash := sfCanonΓL1_has_name_hash ro hnd
  have hReh := sfCanonΓL1_has_env_rehash ro hnd
  have hSlot := sfCanonΓL1_has_env_insert_slot_empty16 ro hnd
  have hCore : List.Sublist [lk_inc, lk_dec, lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
    have hObj : List.Sublist [lk_inc, lk_dec] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_inc" || f.name == "lk_dec") rfl
    have hNm : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    have hL : List.Sublist [lk_inc, lk_dec]
        (((c0MultiHeapMod.fns ++ lkMpzLimbPrims ++ lkObj_fns) ++ lkMpz_fns)) :=
      hObj.trans ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
    exact (hL.append hNm).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))
  have hDecl : List.Sublist [lk_cinfo_kind, lk_cinfo_name] lkDecl_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_cinfo_kind" || f.name == "lk_cinfo_name") rfl
  have hE : List.Sublist [lk_env_rehash, lk_env_insert_slot,
      { lk_sf_env_insert_core_local with name := "lk_env_insert_core" }] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq (fun f =>
      f.name == "lk_env_rehash" || f.name == "lk_env_insert_slot" ||
      f.name == "lk_env_insert_core") rfl
  refine sfL1_has_of_sub ro hnd
    (callees := [lk_inc, lk_dec, lk_name_hash, lk_name_eq, lk_cinfo_kind, lk_cinfo_name,
                 lk_env_rehash, lk_env_insert_slot])
    (f := { lk_sf_env_insert_core_local with name := "lk_env_insert_core" })
    (by simpa [List.append_assoc] using lkEnvLocalCore_sub_rtCoreEnv (hCore.append hDecl) hE)
    (by t_kernel_rfl) lk_sf_env_insert_core_local_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, _, env, cinfo, allowOw, ⟨⟩⟩ m Q
    ⟨hrt, henv, hci, hnsci, rfl, regs, live, qi, tl, ver, upEnv, upGen, R,
     hCi, valPtr, hVal, cvalPtr, namePtr, hNm, nmHash, F1, F2, F3, F4,
     hno, htag1, hnm0, hnsNm, hm, hmCi, hmVal, hmCv, hmNm, hK⟩
  change Post [i32] at Q
  dsimp [lk_sf_env_insert_core_local]; unfold Func.wp lk_sf_env_insert_core_local_body
  have hand0 := (isTaggedScalar_false_iff_and1_eq cinfo).mp hnsci
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hKind; dsimp only [vals, Arg.val, lkCinfoKindSpec, lkObjTagSpec]
    rw [ite_eq_right (by rw [hnsci]; decide)]
    refine ⟨hCi, cell64 (cinfo + 8#64) valPtr ⋆ F1, by framecalc using hmCi, ?_⟩
    rw [htag1]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hName; dsimp only [vals, Arg.val, lkCinfoCValFieldSpec]
      refine ⟨valPtr, cvalPtr, namePtr,
        (LeanObjHdr.bytesRep.atPtr cinfo hCi ⋆ F1),
        (LeanObjHdr.bytesRep.atPtr valPtr hVal ⋆ F2), F3,
        by framecalc using hmCi, by framecalc using hmVal, by framecalc using hmCv, ?_⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkNameHashSpec]
        rw [ite_eq_right (by rw [hnsNm]; decide)]
        refine ⟨nmHash, LeanObjHdr.bytesRep.atPtr namePtr hNm ⋆ F4, by framecalc using hmNm, ?_⟩
        have hmCap : (cell64 (env + 8#64) 0#64 ⋆
            (MultiHeapInv rt regs live ⋆ cell64 env 0#64 ⋆ cell64 (env + 16#64) 0#64 ⋆
             cell64 (env + 24#64) 0#64 ⋆ cell (t := i32) (env + 32#64) qi ⋆
             cell (t := i32) (env + 36#64) tl ⋆ cell64 (env + 40#64) ver ⋆
             cell64 (env + 48#64) upEnv ⋆ cell64 (env + 56#64) upGen ⋆ R)) m := by
          unfold lkEnvFullMem lkEnvStructMem at hm; framecalc using hm
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩
          sym => fsteps_nogrp; ftactic =>
            apply hJ1; clear hJ1
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hReh; dsimp only [vals, Arg.val, lkEnvRehashSpec]
                refine ⟨0#64, 0#64, 0#64, 0#64, qi, tl, ver, upEnv, upGen, R, ?_⟩
                rw [ite_eq_right (by decide)]
                refine ⟨regs, live, [], 0, Or.inl rfl,
                  by simp only [↓reduceIte]; framecalc using hm,
                  fun _ hoom _ => absurd hoom hno,
                  fun ne regs1 newAlloc m1 hgeom1 hne hal hle hcap hfit hnone hm1 => ?_⟩
                simp only [↓reduceIte] at hm1
                sym => fsteps_nogrp; ftactic =>
                  apply hJ2; clear hJ2
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hSlot; dsimp only [vals, Arg.val,
                      sfEnvInsertSlotEmpty16Spec]
                    refine ⟨ne, qi, tl, ver + 1#64, upEnv, upGen,
                      (MultiHeapInv rt regs1 (AllocMap.insert live ne newAlloc) ⋆
                       region (ne + 512#64) (newAlloc - 512) ⋆ R),
                      by framecalc using hm1, ?_⟩
                    have hInc1 := hK ne regs1 newAlloc m1 hgeom1 hne hal hle hcap hfit hnone
                      (by framecalc using hm1)
                    exact Core.ProofsNameLevelCtors.lkIncSpec_mono hInc1 fun () m2 hInc2 =>
                      Core.ProofsNameLevelCtors.lkIncSpec_mono hInc2 fun () m3 ⟨R3, hm3, hk4⟩ =>
                        ⟨MultiHeapInv rt regs1 (AllocMap.insert live ne newAlloc) ⋆
                         region (ne + 512#64) (newAlloc - 512) ⋆ R3,
                         by framecalc using hm3, fun m4 hm4 => by
                          apply hk4; rw [show ver + 1#64 + 1#64 = ver + 2#64 by
                            rw [BitVec.add_assoc]; rfl] at hm4
                          framecalc using hm4⟩

/-- Exact non-OOM `lk_env_add_const` spec for a `Defn` into an empty (`cap = 0`) env. -/
@[expose] def sfEnvAddConstEmptyDefnSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, env, cinfo, ()) m Q X =>
    sfEnvInsertCoreEmptyDefnSpec (rt, pool, env, cinfo, 0#32, ()) m Q X

theorem sfCanonΓL1_has_env_add_const_empty_defn (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_add_const" sfEnvAddConstEmptyDefnSpec := by
  have hIns := sfCanonΓL1_has_env_insert_core_empty_defn ro hnd
  have hE : List.Sublist
      [{ lk_sf_env_insert_core_local with name := "lk_env_insert_core" }, lk_env_add_const]
      lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq (fun f =>
      f.name == "lk_env_insert_core" || f.name == "lk_env_add_const") rfl
  refine sfL1_has_of_sub ro hnd
    (callees := [{ lk_sf_env_insert_core_local with name := "lk_env_insert_core" }])
    (f := lk_env_add_const)
    (lkEnvLocalCore_sub_rtCoreEnv (List.nil_sublist _) hE)
    (by t_kernel_rfl) lk_env_add_const_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, pool, env, cinfo, ⟨⟩⟩ m Q hs
  dsimp [lk_env_add_const]; unfold Func.wp lk_env_add_const_body
  apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
  exact hs

/-! ## 3. Structural Validators on `Level.zero` / `Level.succ 0` & `Expr.sort` -/

/-- Exact non-OOM `lk_level_check_with_vis` spec on `l = 1#64` (`Level.zero`) or `l = succ(0)`
with an initially empty `vis` (`entries = 0, cap = 0, len = 0, tombs = 0`) and `SfHeapBudget1 regs
live 2`. -/
@[expose] def sfLevelCheckWithVisSimpleSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _, vis, l, _, ()) m Q _ =>
    rt ≠ 0#64 ∧ vis ≠ 0#64 ∧
    if l = 1#64 then
      Q (0#64, ()) m
    else
      l ≠ 0#64 ∧ isTaggedScalar l = false ∧
      ∃ (regs : List RegionEntry) (live : AllocMap) (hL : LeanObjHdr) (ld : BitVec 64)
        (R : Mem 64 → Prop),
        SfHeapBudget1 regs live 2 ∧
        hL.tag = 1#8 ∧ hL.other = 1#8 ∧ 24 ≤ hL.csSz.toNat ∧
        ((ld >>> (32 : Nat)) &&& 1#64) = 0#64 ∧ ((ld >>> (33 : Nat)) &&& 1#64) = 0#64 ∧
        (MultiHeapInv rt regs live ⋆ lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆
         LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆ cell64 (l + 16#64) ld ⋆ R) m ∧
        ∀ (regs1 : List RegionEntry) (ne : BitVec 64)
          (es0 : List (BitVec 64 × BitVec 64 × BitVec 64)) (allocCap1 : Nat) (m1 : Mem 64),
          SameRegionsGeom regs regs1 →
          ne ≠ 0#64 → ne.toNat % 16 = 0 → live ne = none →
          384 ≤ allocCap1 → allocCap1 ≤ 2 ^ 64 →
          es0.length = 16 → (∀ j (hj : j < es0.length), (es0[j]'hj).2.2 = 0#64) →
          lkHmapCountUsed es0 = 0 →
          (MultiHeapInv rt regs1 (AllocMap.insert live ne allocCap1) ⋆
           lkHmapHdrMem vis ne 16#64 1#64 0#64 ⋆
           lkSlot24BufFoot ne 16#64
             (es0.set (Runtime.ProofsContainers.lkHashU64 l &&& 15#64).toNat
               (l, 0x8000000000000001#64, 1#64)) allocCap1 ⋆
           LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆ cell64 (l + 16#64) ld ⋆ R) m1 →
          Q (0#64, ()) m1

theorem sfCanonΓL1_has_level_check_with_vis_simple (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_check_with_vis" sfLevelCheckWithVisSimpleSpec := by
  have hMalloc := sfCanonΓL1_has_mheap_malloc ro hnd
  have hFree := sfCanonΓL1_has_mheap_free ro hnd
  have hGetOr := sfCanonΓL1_has_hmap_get_or ro hnd
  have hIns0 := sfCanonΓL1_has_hmap_insert_empty ro hnd
  have hIns := sfCanonΓL1_has_hmap_insert ro hnd
  have hTag := sfCanonΓL1_has_obj_tag ro hnd
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  have hData := sfCanonΓL1_has_expr_data ro hnd
  have hCore : List.Sublist
      [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get, lk_expr_data,
       lk_name_eq, lk_list_head, lk_list_tail, lk_hmap_get_or, lk_hmap_insert]
      lkCoreFullMod.fns := by
    have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f =>
        f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" || f.name == "c0_mheap_realloc")
          rfl
    have hObj : List.Sublist [lk_obj_tag, lk_ctor_get, lk_expr_data] lkObj_fns :=
      list_sublist_of_filter_eq (fun f =>
        f.name == "lk_obj_tag" || f.name == "lk_ctor_get" || f.name == "lk_expr_data") rfl
    have hNm : List.Sublist [lk_name_eq] lkName_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_name_eq") rfl
    have hLv : List.Sublist [lk_list_head, lk_list_tail] lkLevel_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_list_head" || f.name == "lk_list_tail") rfl
    have hHm : List.Sublist [lk_hmap_get_or, lk_hmap_insert] lkHashMap_fns :=
      list_sublist_of_filter_eq (fun f =>
        f.name == "lk_hmap_get_or" || f.name == "lk_hmap_insert") rfl
    simpa using lkCore_sub_of_parts hMh hObj hNm hLv (List.nil_sublist _) hHm (List.nil_sublist _)
  have hR : List.Sublist [lk_level_check_with_vis] lkSfEnvLocalRt_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_level_check_with_vis") rfl
  refine sfL1_has_of_sub ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
                 lk_expr_data, lk_name_eq, lk_list_head, lk_list_tail, lk_hmap_get_or,
                 lk_hmap_insert])
    (f := lk_level_check_with_vis)
    (lkEnvLocalRt_sub_rtCoreEnv
      ((hCore.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)) hR)
    (by t_kernel_rfl) lk_level_check_with_vis_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, _, vis, l, _, ⟨⟩⟩ m Q ⟨hrt, hvis, hbr⟩
  change Post [i64] at Q
  dsimp [lk_level_check_with_vis]; unfold Func.wp lk_level_check_with_vis_body
  by_cases hl1 : l = 1#64
  · rw [ite_eq_left hl1] at hbr; subst hl1; sym => fsteps
  · rw [ite_eq_right hl1] at hbr
    rcases hbr with ⟨hl0, hns, regs, live, hL, ld, R, hbud, htag, hoth, hcs, hmv, hhp, hm, hQ⟩
    have hand0 := (isTaggedScalar_false_iff_and1_eq l).mp hns
    have hno256 : ¬ MultiMayOom regs 256 :=
      sfHeapBudget1_not_multiMayOom (m := m)
        (R := lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆ LeanObjHdr.bytesRep.atPtr l hL ⋆
              cell64 (l + 8#64) 1#64 ⋆ cell64 (l + 16#64) ld ⋆ R)
        (by framecalc using hm) hbud (by decide)
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val, lkHmapGetOrSpec]
      refine ⟨0#64, 0#64, 0#64, 0#64, [],
        (MultiHeapInv rt regs live ⋆ LeanObjHdr.bytesRep.atPtr l hL ⋆
         cell64 (l + 8#64) 1#64 ⋆ cell64 (l + 16#64) ld ⋆ R),
        fun h => absurd rfl h, by simp only [true_or, ↓reduceIte]; framecalc using hm, ?_⟩
      simp only [true_or, ↓reduceIte, Option.map_none, Option.getD_none]
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
        refine ⟨regs, live,
          (lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆ LeanObjHdr.bytesRep.atPtr l hL ⋆
           cell64 (l + 8#64) 1#64 ⋆ cell64 (l + 16#64) ld ⋆ R),
          by framecalc using hm, fun stk m1 hres => ?_⟩
        rcases hres with ⟨rfl, hoom, _⟩ |
            ⟨regs1, sCap, hgeom1, hstk, _, hleS, hcapS, _, _, hfitS, hnoneS, hm1⟩
        · exact absurd hoom hno256
        · have hs256 : 256 ≤ sCap := by simpa using hleS
          have hsLe2048 : sCap ≤ 2048 := by
            rw [hcapS]; exact sfAllocCap_le_2048 (by decide)
          have hbud1 : SfHeapBudget1 regs1 (AllocMap.insert live stk sCap) 1 :=
            sfHeapBudget1_alloc_small hbud hgeom1 hsLe2048
          have hno384_1 : ¬ MultiMayOom regs1 384 :=
            sfHeapBudget1_not_multiMayOom (m := m1)
              (R := region stk sCap ⋆ (lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆
                    LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
                    cell64 (l + 16#64) ld ⋆ R))
              (by framecalc using hm1) hbud1 (by decide)
          have hsp := sf_region_split (a := stk) (n₁ := 48) (n₂ := sCap - 48) (m := m1)
            (R := MultiHeapInv rt regs1 (AllocMap.insert live stk sCap) ⋆
                  lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆ LeanObjHdr.bytesRep.atPtr l hL ⋆
                  cell64 (l + 8#64) 1#64 ⋆ cell64 (l + 16#64) ld ⋆ R) (by omega)
            (by rw [show 48 + (sCap - 48) = sCap by omega]; framecalc using hm1)
          obtain ⟨svs, hsvLen, hm1a⟩ := sf_region_split_u64s (n := 6) (base := stk) (m := m1)
            (R := region (stk + 48#64) (sCap - 48) ⋆
                  MultiHeapInv rt regs1 (AllocMap.insert live stk sCap) ⋆
                  lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆ LeanObjHdr.bytesRep.atPtr l hL ⋆
                  cell64 (l + 8#64) 1#64 ⋆ cell64 (l + 16#64) ld ⋆ R)
            (by decide) (by framecalc using hsp)
          rcases svs with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | _⟩⟩⟩⟩⟩⟩ <;>
            try (simp at hsvLen)
          have hothW := leanObjHdr_toWord_other hL
          have hcsW := sf_leanObjHdr_toWord_csSz hL
          have hm1Cell : (cell64 stk s0 ⋆ cell64 (stk + 8#64) s1 ⋆
              cell64 (stk + 16#64) s2 ⋆ cell64 (stk + 24#64) s3 ⋆
              cell64 (stk + 32#64) s4 ⋆ cell64 (stk + 40#64) s5 ⋆
              region (stk + 48#64) (sCap - 48) ⋆
              MultiHeapInv rt regs1 (AllocMap.insert live stk sCap) ⋆
              lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆
              LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
              cell64 (l + 16#64) ld ⋆ R) m1 := by
            simp only [array64, BitVec.add_assoc] at hm1a
            framecalc using hm1a
          clear hm1 hsp hm1a
          sym => fsteps_nogrp; ftactic =>
            rename_i m2 hm2
            let idxL := Runtime.ProofsContainers.lkHashU64 l &&& 15#64
            rintro ⟨_Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩
            refine wp_while_record_mem (ts := [i64, i64, i64, i64]) (α := Nat)
              (fun k => match k with
                | 3 => (16#64, stk, 1#64, 0#64, ())
                | 2 => (16#64, stk, 2#64, 0#64, ())
                | 1 => (16#64, stk, 1#64, 0#64, ())
                | _ => (16#64, stk, 0#64, 0#64, ()))
              (fun k => k)
              (fun k ml =>
                (k = 3 ∧
                  (cell64 stk l ⋆ cell64 (stk + 8#64) 0#64 ⋆
                   cell64 (stk + 16#64) s2 ⋆ cell64 (stk + 24#64) s3 ⋆
                   cell64 (stk + 32#64) s4 ⋆ cell64 (stk + 40#64) s5 ⋆
                   region (stk + 48#64) (sCap - 48) ⋆
                   MultiHeapInv rt regs1 (AllocMap.insert live stk sCap) ⋆
                   lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆
                   LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
                   cell64 (l + 16#64) ld ⋆ R) ml) ∨
                ((k = 2 ∨ k = 1) ∧ ∃ regs2 ne es0 aCap2,
                  SameRegionsGeom regs1 regs2 ∧ ne ≠ 0#64 ∧ ne.toNat % 16 = 0 ∧
                  live ne = none ∧ ne ≠ stk ∧ 384 ≤ aCap2 ∧ aCap2 ≤ 2 ^ 64 ∧
                  es0.length = 16 ∧ (∀ j (hj : j < es0.length), (es0[j]'hj).2.2 = 0#64) ∧
                  lkHmapCountUsed es0 = 0 ∧
                  (cell64 stk l ⋆ cell64 (stk + 8#64) 1#64 ⋆
                   cell64 (stk + 16#64) 1#64 ⋆ cell64 (stk + 24#64) 0#64 ⋆
                   cell64 (stk + 32#64) s4 ⋆ cell64 (stk + 40#64) s5 ⋆
                   region (stk + 48#64) (sCap - 48) ⋆
                   MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live stk sCap) ne aCap2)
                     ⋆
                   lkHmapHdrMem vis ne 16#64 1#64 0#64 ⋆
                   lkSlot24BufFoot ne 16#64
                     (es0.set idxL.toNat (l, 0xC000000000000000#64, 1#64)) aCap2 ⋆
                   LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
                   cell64 (l + 16#64) ld ⋆ R) ml) ∨
                (k = 0 ∧ ∃ regs2 ne es0 aCap2,
                  SameRegionsGeom regs1 regs2 ∧ ne ≠ 0#64 ∧ ne.toNat % 16 = 0 ∧
                  live ne = none ∧ ne ≠ stk ∧ 384 ≤ aCap2 ∧ aCap2 ≤ 2 ^ 64 ∧
                  es0.length = 16 ∧ (∀ j (hj : j < es0.length), (es0[j]'hj).2.2 = 0#64) ∧
                  lkHmapCountUsed es0 = 0 ∧
                  (cell64 stk l ⋆ cell64 (stk + 8#64) 1#64 ⋆
                   cell64 (stk + 16#64) 1#64 ⋆ cell64 (stk + 24#64) 0#64 ⋆
                   cell64 (stk + 32#64) s4 ⋆ cell64 (stk + 40#64) s5 ⋆
                   region (stk + 48#64) (sCap - 48) ⋆
                   MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live stk sCap) ne aCap2)
                     ⋆
                   lkHmapHdrMem vis ne 16#64 1#64 0#64 ⋆
                   lkSlot24BufFoot ne 16#64
                     (es0.set idxL.toNat (l, 0x8000000000000001#64, 1#64)) aCap2 ⋆
                   LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
                   cell64 (l + 16#64) ld ⋆ R) ml))
              (fun _L hL0 => hL0 3 m2 (Or.inl ⟨rfl, by framecalc using hm2⟩))
              fun _L k ml hinv ih => ?_
            dsimp only [Blocks.get] at hinv ⊢
            rcases hinv with ⟨rfl, hml⟩ | ⟨rfl | rfl, regs2, ne, es0, aCap2, hgeom2, hne, halN,
                hnoneN, hneStk, hleN, hfitN, hlen0, hemp0, hcnt0, hml⟩ |
              ⟨rfl, regs2, ne, es0, aCap2, hgeom2, hne, halN, hnoneN, hneStk, hleN, hfitN,
                hlen0, hemp0, hcnt0, hml⟩
            · simp only []
              sym => fsteps_nogrp; ftactic =>
                rintro ⟨_Jcont, ⟨⟩⟩ ⟨hJcont, _⟩
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val, lkHmapGetOrSpec]
                  refine ⟨0#64, 0#64, 0#64, 0#64, [], _, fun h => absurd rfl h,
                    by simp only [true_or, ↓reduceIte]; framecalc using hml, ?_⟩
                  simp only [true_or, ↓reduceIte, Option.map_none, Option.getD_none]
                  have hmlHdr : (cell64 l hL.toWord ⋆
                      (cell64 stk l ⋆ cell64 (stk + 8#64) 0#64 ⋆
                       cell64 (stk + 16#64) s2 ⋆ cell64 (stk + 24#64) s3 ⋆
                       cell64 (stk + 32#64) s4 ⋆ cell64 (stk + 40#64) s5 ⋆
                       region (stk + 48#64) (sCap - 48) ⋆
                       MultiHeapInv rt regs1 (AllocMap.insert live stk sCap) ⋆
                       lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆
                       cell64 (l + 8#64) 1#64 ⋆ cell64 (l + 16#64) ld ⋆ R)) ml := by
                    have htmp : (LeanObjHdr.bytesRep.atPtr l hL ⋆
                        (cell64 stk l ⋆ cell64 (stk + 8#64) 0#64 ⋆
                         cell64 (stk + 16#64) s2 ⋆ cell64 (stk + 24#64) s3 ⋆
                         cell64 (stk + 32#64) s4 ⋆ cell64 (stk + 40#64) s5 ⋆
                         region (stk + 48#64) (sCap - 48) ⋆
                         MultiHeapInv rt regs1 (AllocMap.insert live stk sCap) ⋆
                         lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆
                         cell64 (l + 8#64) 1#64 ⋆ cell64 (l + 16#64) ld ⋆ R)) ml := by
                      framecalc using hml
                    exact htmp
                  have htag1 : (hL.toWord >>> (56 : Nat)).setWidth 32 = 1#32 := by
                    rw [sf_leanObjHdr_toWord_tag32, htag]; rfl
                  have hoth1 : ((hL.toWord >>> (48 : Nat)) &&& 255#64).setWidth 32 = 1#32 := by
                    rw [hothW, hoth]; rfl
                  have hcsGe : (((hL.toWord >>> (32 : Nat)) &&& 65535#64)).ult 24#64 = false := by
                    rw [hcsW]; unfold BitVec.ult; rw [BitVec.toNat_setWidth,
                      Nat.mod_eq_of_lt (by omega)]
                    change decide (hL.csSz.toNat < 24) = false; exact decide_eq_false (by omega)
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hIns0; dsimp only [vals, Arg.val,
                      sfHmapInsertEmptySpec]
                    refine ⟨regs1, AllocMap.insert live stk sCap,
                      (cell64 stk l ⋆ cell64 (stk + 8#64) 0#64 ⋆
                       cell64 (stk + 16#64) s2 ⋆ cell64 (stk + 24#64) s3 ⋆
                       cell64 (stk + 32#64) s4 ⋆ cell64 (stk + 40#64) s5 ⋆
                       region (stk + 48#64) (sCap - 48) ⋆
                       LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
                       cell64 (l + 16#64) ld ⋆ R),
                      hno384_1, by framecalc using hml,
                      fun regs2 ne es0 aCap2 m3 hgeom2 hne halN hnoneN2 hleN hfitN hlen0 hemp0
                          hcnt0 hm3 => ?_⟩
                    have hneStk : ne ≠ stk := fun heq => by
                      rw [heq] at hnoneN2; simp [AllocMap.insert] at hnoneN2
                    have hnoneN : live ne = none := by
                      simpa [AllocMap.insert, hneStk] using hnoneN2
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                      refine ⟨1#64, _, by framecalc, ?_⟩
                      have hih2 : ∀ m4,
                          (cell64 stk l ⋆ cell64 (stk + 8#64) 1#64 ⋆
                           cell64 (stk + 16#64) 1#64 ⋆ cell64 (stk + 24#64) 0#64 ⋆
                           cell64 (stk + 32#64) s4 ⋆ cell64 (stk + 40#64) s5 ⋆
                           region (stk + 48#64) (sCap - 48) ⋆
                           MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live stk sCap)
                             ne aCap2) ⋆
                           lkHmapHdrMem vis ne 16#64 1#64 0#64 ⋆
                           lkSlot24BufFoot ne 16#64
                             (es0.set idxL.toNat (l, 0xC000000000000000#64, 1#64)) aCap2 ⋆
                           LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
                           cell64 (l + 16#64) ld ⋆ R) m4 →
                          _Jcont (16#64, stk, 2#64, 0#64, ()) m4 := fun m4 hm4 =>
                        hJcont (16#64, stk, 2#64, 0#64, ()) m4 (by
                          rw [wp_jump]; exact ih 2 m4 (by decide) (Or.inr (Or.inl ⟨Or.inl rfl,
                            regs2, ne, es0, aCap2, hgeom2, hne, halN, hnoneN, hneStk, hleN, hfitN,
                            hlen0, hemp0, hcnt0, hm4⟩)))
                      clear ih hJcont
                      sym => fsteps; tactic => framecalc
            · simp only []
              have hih1 : _L (16#64, stk, 1#64, 0#64, ()) ml :=
                ih 1 ml (by decide) (Or.inr (Or.inl ⟨Or.inr rfl, regs2, ne, es0, aCap2, hgeom2,
                  hne, halN, hnoneN, hneStk, hleN, hfitN, hlen0, hemp0, hcnt0, hml⟩))
              clear ih; sym => fsteps
            · simp only []
              sym => fsteps_nogrp; ftactic =>
                rintro ⟨_Jcont, ⟨⟩⟩ ⟨hJcont, _⟩
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                  rw [ite_eq_right (by rw [hns]; decide)]
                  refine ⟨hL, _, by framecalc using hml, ?_⟩
                  apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val, lkExprDataSpec]
                  refine ⟨hL, ld, _, by rw [hoth]; framecalc using hml, ?_⟩
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                    refine ⟨1#64, _, by framecalc using hml, ?_⟩
                    have hhp32 : ((ld >>> (33 : Nat)) &&& 1#64).setWidth 32 = 0#32 := by
                      rw [hhp]; rfl
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val,
                        lkHmapInsertSpec]
                      have hidxLt : idxL.toNat < es0.length := by
                        dsimp only [idxL]; rw [sf_bv64_and15_toNat]; omega
                      refine ⟨regs2, AllocMap.insert (AllocMap.insert live stk sCap) ne aCap2,
                        ne, 16#64, 1#64, 0#64,
                        es0.set idxL.toNat (l, 0xC000000000000000#64, 1#64), aCap2,
                        (cell64 stk l ⋆ cell64 (stk + 8#64) 1#64 ⋆
                         cell64 (stk + 16#64) 1#64 ⋆ cell64 (stk + 24#64) 0#64 ⋆
                         cell64 (stk + 32#64) s4 ⋆ cell64 (stk + 40#64) s5 ⋆
                         region (stk + 48#64) (sCap - 48) ⋆
                         LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
                         cell64 (l + 16#64) ld ⋆ R),
                        ⟨fun h => absurd h hne, fun h => absurd h (by decide)⟩,
                        fun _ => ⟨by simp [hlen0], by decide,
                          by
                            rw [lkHmapCountUsed_set_used es0 idxL.toNat hidxLt _ _ (hemp0 _ hidxLt),
                              hcnt0]; decide,
                          hleN, hfitN, by simp [AllocMap.insert]⟩,
                        by framecalc using hml, ?_⟩
                      rw [ite_eq_right hne,
                        lkHmapLookup_single_self es0 l 0xC000000000000000#64 hlen0 hemp0]
                      dsimp only; intro m4 hm4
                      rw [List.set_set] at hm4
                      have hih0 : _Jcont (16#64, stk, 0#64, 0#64, ()) m4 :=
                        hJcont (16#64, stk, 0#64, 0#64, ()) m4 (by
                          rw [wp_jump]; exact ih 0 m4 (by decide) (Or.inr (Or.inr ⟨rfl, regs2, ne,
                            es0, aCap2, hgeom2, hne, halN, hnoneN, hneStk, hleN, hfitN, hlen0,
                            hemp0, hcnt0, by framecalc using hm4⟩)))
                      clear ih hJcont; sym => fsteps
            · simp only []; clear ih
              have hstkReg : (region stk sCap ⋆
                  (MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live stk sCap) ne aCap2)
                    ⋆
                   lkHmapHdrMem vis ne 16#64 1#64 0#64 ⋆
                   lkSlot24BufFoot ne 16#64
                     (es0.set idxL.toNat (l, 0x8000000000000001#64, 1#64)) aCap2 ⋆
                   LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
                   cell64 (l + 16#64) ld ⋆ R)) ml := by
                have h6 : (array64 stk [l, 1#64, 1#64, 0#64, s4, s5] ⋆
                    (region (stk + 48#64) (sCap - 48) ⋆
                     MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live stk sCap) ne
                       aCap2) ⋆
                     lkHmapHdrMem vis ne 16#64 1#64 0#64 ⋆
                     lkSlot24BufFoot ne 16#64
                       (es0.set idxL.toNat (l, 0x8000000000000001#64, 1#64)) aCap2 ⋆
                     LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
                     cell64 (l + 16#64) ld ⋆ R)) ml := by
                  simp only [array64, BitVec.add_assoc]
                  framecalc using hml
                have hr48 := sf_array64_to_region (by simp) h6
                have hmrg := sf_region_merge (a := stk) (n₁ := 48) (n₂ := sCap - 48) (by omega)
                  (m := ml) (by framecalc using hr48)
                rw [show 48 + (sCap - 48) = sCap by omega] at hmrg; framecalc using hmrg
              sym => fsteps_nogrp; ftactic =>
                apply hJbrk; clear hJbrk
                apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
                refine ⟨regs2, AllocMap.insert (AllocMap.insert live stk sCap) ne aCap2,
                  (lkHmapHdrMem vis ne 16#64 1#64 0#64 ⋆
                   lkSlot24BufFoot ne 16#64
                     (es0.set idxL.toNat (l, 0x8000000000000001#64, 1#64)) aCap2 ⋆
                   LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
                   cell64 (l + 16#64) ld ⋆ R), ?_⟩
                rw [ite_eq_right hstk]
                refine ⟨sCap, by simp [AllocMap.insert, Ne.symm hneStk],
                  by framecalc using hstkReg, fun regs3 m5 hgeom3 hm5 => ?_⟩
                have hliveEq : AllocMap.erase
                    (AllocMap.insert (AllocMap.insert live stk sCap) ne aCap2) stk =
                    AllocMap.insert live ne aCap2 := by
                  funext x; simp only [AllocMap.erase, AllocMap.insert]
                  by_cases hxs : x = stk
                  · subst hxs; simp [Ne.symm hneStk, hnoneS]
                  · simp [hxs]
                rw [hliveEq] at hm5
                have hQ0 := hQ regs3 ne es0 aCap2 m5
                  (sf_geom_trans (sf_geom_trans hgeom1 hgeom2) hgeom3)
                  hne halN hnoneN hleN hfitN hlen0 hemp0 hcnt0 (by framecalc using hm5)
                rw [wp_ret]; exact hQ0

/-- Exact non-OOM `lk_level_check_structural` spec on `l = 1#64` (`Level.zero`) or `l = succ(0)`,
returning `0#64` with ZERO net allocations (`live` unchanged, `SameRegionsGeom regs regs'`). -/
@[expose] def sfLevelCheckStructuralSimpleSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _, l, _, ()) m Q _ =>
    if l = 1#64 then
      Q (0#64, ()) m
    else
      rt ≠ 0#64 ∧ l ≠ 0#64 ∧ isTaggedScalar l = false ∧
      ∃ (regs : List RegionEntry) (live : AllocMap) (hL : LeanObjHdr) (ld : BitVec 64)
        (R : Mem 64 → Prop),
        SfHeapBudget1 regs live 3 ∧
        hL.tag = 1#8 ∧ hL.other = 1#8 ∧ 24 ≤ hL.csSz.toNat ∧
        ((ld >>> (32 : Nat)) &&& 1#64) = 0#64 ∧ ((ld >>> (33 : Nat)) &&& 1#64) = 0#64 ∧
        (MultiHeapInv rt regs live ⋆ LeanObjHdr.bytesRep.atPtr l hL ⋆
         cell64 (l + 8#64) 1#64 ⋆ cell64 (l + 16#64) ld ⋆ R) m ∧
        ∀ regs' m', SameRegionsGeom regs regs' →
          (MultiHeapInv rt regs' live ⋆ LeanObjHdr.bytesRep.atPtr l hL ⋆
           cell64 (l + 8#64) 1#64 ⋆ cell64 (l + 16#64) ld ⋆ R) m' →
          Q (0#64, ()) m'

theorem sfCanonΓL1_has_level_check_structural_simple (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_check_structural" sfLevelCheckStructuralSimpleSpec
      := by
  have hMalloc := sfCanonΓL1_has_mheap_malloc ro hnd
  have hFree := sfCanonΓL1_has_mheap_free ro hnd
  have hInit := sfCanonΓL1_has_hmap_init ro hnd
  have hDest := sfCanonΓL1_has_hmap_destroy ro hnd
  have hVis := sfCanonΓL1_has_level_check_with_vis_simple ro hnd
  have hCore : List.Sublist
      [c0_mheap_malloc, c0_mheap_free, lk_hmap_init, lk_hmap_destroy] lkCoreFullMod.fns := by
    have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f =>
        f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free") rfl
    have hHm : List.Sublist [lk_hmap_init, lk_hmap_destroy] lkHashMap_fns :=
      list_sublist_of_filter_eq (fun f =>
        f.name == "lk_hmap_init" || f.name == "lk_hmap_destroy") rfl
    simpa using lkCore_sub_of_parts hMh (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hHm (List.nil_sublist _)
  have hR : List.Sublist [lk_level_check_with_vis, lk_level_check_structural] lkSfEnvLocalRt_fns :=
    list_sublist_of_filter_eq (fun f =>
      f.name == "lk_level_check_with_vis" || f.name == "lk_level_check_structural") rfl
  have hSub : List.Sublist
      ([c0_mheap_malloc, c0_mheap_free, lk_hmap_init, lk_hmap_destroy,
        lk_level_check_with_vis] ++ [lk_level_check_structural]) lkSfRtCoreEnv_fns := by
    have hPre : List.Sublist [c0_mheap_malloc, c0_mheap_free, lk_hmap_init, lk_hmap_destroy]
        (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns) :=
      (hCore.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
    simpa [List.append_assoc] using lkEnvLocalRt_sub_rtCoreEnv hPre hR
  refine sfL1_has_of_sub ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, lk_hmap_init, lk_hmap_destroy,
                 lk_level_check_with_vis])
    (f := lk_level_check_structural) hSub
    (by t_kernel_rfl) lk_level_check_structural_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, _, l, _, ⟨⟩⟩ m Q hbr
  change Post [i64] at Q
  dsimp only [sfLevelCheckStructuralSimpleSpec] at hbr
  dsimp [lk_level_check_structural]; unfold Func.wp lk_level_check_structural_body
  by_cases hl1 : l = 1#64
  · rw [ite_eq_left hl1] at hbr; subst hl1; sym => fsteps
  · rw [ite_eq_right hl1] at hbr
    rcases hbr with ⟨hrt, hl0, hns, regs, live, hL, ld, R, hbud, htag, hoth, hcs, hmv, hhp, hm, hQ⟩
    have hand0 := (isTaggedScalar_false_iff_and1_eq l).mp hns
    have hno32 : ¬ MultiMayOom regs 32 :=
      sfHeapBudget1_not_multiMayOom (m := m)
        (R := LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
              cell64 (l + 16#64) ld ⋆ R)
        (by framecalc using hm) hbud (by decide)
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
      refine ⟨regs, live,
        (LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆ cell64 (l + 16#64) ld ⋆ R),
        by framecalc using hm, fun vis m1 hres => ?_⟩
      rcases hres with ⟨rfl, hoom, _⟩ |
          ⟨regs1, vCap, hgeom1, hvis, _, hleV, hcapV, _, _, hfitV, hnoneV, hm1⟩
      · exact absurd hoom hno32
      · have hv32 : 32 ≤ vCap := by simpa using hleV
        have hvLe2048 : vCap ≤ 2048 := by rw [hcapV]; exact sfAllocCap_le_2048 (by decide)
        have hbud1 : SfHeapBudget1 regs1 (AllocMap.insert live vis vCap) 2 :=
          sfHeapBudget1_alloc_small hbud hgeom1 hvLe2048
        have hsp := sf_region_split (a := vis) (n₁ := 32) (n₂ := vCap - 32) (m := m1)
          (R := MultiHeapInv rt regs1 (AllocMap.insert live vis vCap) ⋆
                LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
                cell64 (l + 16#64) ld ⋆ R) (by omega)
          (by rw [show 32 + (vCap - 32) = vCap by omega]; framecalc using hm1)
        obtain ⟨vs, hvLen, hm1a⟩ := sf_region_split_u64s (n := 4) (base := vis) (m := m1)
          (R := region (vis + 32#64) (vCap - 32) ⋆
                MultiHeapInv rt regs1 (AllocMap.insert live vis vCap) ⋆
                LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
                cell64 (l + 16#64) ld ⋆ R)
          (by decide) (by framecalc using hsp)
        rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> try (simp at hvLen)
        have hmVis : (lkHmapHdrMem vis v0 v1 v2 v3 ⋆
            (region (vis + 32#64) (vCap - 32) ⋆
              MultiHeapInv rt regs1 (AllocMap.insert live vis vCap) ⋆
             LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
             cell64 (l + 16#64) ld ⋆ R)) m1 := by
          unfold lkHmapHdrMem
          simp only [array64, BitVec.add_assoc] at hm1a
          framecalc using hm1a
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val, lkHmapInitSpec]
          refine ⟨v0, v1, v2, v3, _, hmVis, fun m2 hm2 => ?_⟩
          apply wp_call_of_spec; apply hVis; dsimp only [vals, Arg.val,
            sfLevelCheckWithVisSimpleSpec]
          refine ⟨hrt, hvis, ?_⟩
          rw [ite_eq_right hl1]
          refine ⟨hl0, hns, regs1, AllocMap.insert live vis vCap, hL, ld,
            region (vis + 32#64) (vCap - 32) ⋆ R, hbud1, htag, hoth, hcs, hmv, hhp,
            by framecalc using hm2,
            fun regs2 ne es0 aCap2 m3 hgeom2 hne halN hnoneN2 hleN hfitN hlen0 hemp0 hcnt0 hm3 =>
              ?_⟩
          have hneVis : ne ≠ vis := fun heq => by
            rw [heq] at hnoneN2; simp [AllocMap.insert] at hnoneN2
          have hln : live ne = none := by simpa [AllocMap.insert, hneVis] using hnoneN2
          have hregNe := sf_slot24BufFoot_to_region (m := m3)
            (es := es0.set (Runtime.ProofsContainers.lkHashU64 l &&& 15#64).toNat
              (l, 0x8000000000000001#64, 1#64))
            (R := MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live vis vCap) ne aCap2) ⋆
                  lkHmapHdrMem vis ne 16#64 1#64 0#64 ⋆ region (vis + 32#64) (vCap - 32) ⋆
                  LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
                  cell64 (l + 16#64) ld ⋆ R)
            hne (by rw [List.length_set, hlen0]) hleN hfitN (by framecalc using hm3)
          apply wp_call_of_spec; apply hDest; dsimp only [vals, Arg.val, lkHmapDestroySpec]
          refine ⟨regs2, AllocMap.insert (AllocMap.insert live vis vCap) ne aCap2,
            ne, 16#64, 1#64, 0#64,
            (region (vis + 32#64) (vCap - 32) ⋆ LeanObjHdr.bytesRep.atPtr l hL ⋆
             cell64 (l + 8#64) 1#64 ⋆ cell64 (l + 16#64) ld ⋆ R), ?_⟩
          rw [ite_eq_right hne]
          refine ⟨aCap2, by simp [AllocMap.insert], by framecalc using hregNe,
            fun regs3 m4 hgeom3 hm4 => ?_⟩
          have hliveEq1 : AllocMap.erase
              (AllocMap.insert (AllocMap.insert live vis vCap) ne aCap2) ne =
              AllocMap.insert live vis vCap := by
            funext x; simp only [AllocMap.erase, AllocMap.insert]
            by_cases hxn : x = ne
            · subst hxn; simp [hneVis, hln]
            · simp [hxn]
          rw [hliveEq1] at hm4
          have hvisReg : (region vis vCap ⋆
              (MultiHeapInv rt regs3 (AllocMap.insert live vis vCap) ⋆
               LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
               cell64 (l + 16#64) ld ⋆ R)) m4 := by
            have h4 : (array64 vis [0#64, 0#64, 0#64, 0#64] ⋆
                (region (vis + 32#64) (vCap - 32) ⋆
                 MultiHeapInv rt regs3 (AllocMap.insert live vis vCap) ⋆
                 LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
                 cell64 (l + 16#64) ld ⋆ R)) m4 := by
              unfold lkHmapHdrMem at hm4
              simp only [array64, BitVec.add_assoc]
              framecalc using hm4
            have hr32 := sf_array64_to_region (by decide) h4
            have hmrg := sf_region_merge (a := vis) (n₁ := 32) (n₂ := vCap - 32) (by omega)
              (m := m4) (by framecalc using hr32)
            rw [show 32 + (vCap - 32) = vCap by omega] at hmrg; framecalc using hmrg
          apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
          refine ⟨regs3, AllocMap.insert live vis vCap,
            (LeanObjHdr.bytesRep.atPtr l hL ⋆ cell64 (l + 8#64) 1#64 ⋆
             cell64 (l + 16#64) ld ⋆ R), ?_⟩
          rw [ite_eq_right hvis]
          refine ⟨vCap, by simp [AllocMap.insert], by framecalc using hvisReg,
            fun regs4 m5 hgeom4 hm5 => ?_⟩
          have hliveEq2 : AllocMap.erase (AllocMap.insert live vis vCap) vis = live := by
            funext x; simp only [AllocMap.erase, AllocMap.insert]
            by_cases hxv : x = vis
            · subst hxv; simp [hnoneV]
            · simp [hxv]
          rw [hliveEq2] at hm5
          have hQ0 := hQ regs4 m5
            (sf_geom_trans (sf_geom_trans (sf_geom_trans hgeom1 hgeom2) hgeom3) hgeom4)
            (by framecalc using hm5)
          rw [wp_ret]; exact hQ0

/-- Specialized `lk_expr_check_structural` spec on `Sort 0` (`u = 1#64`) OR
`Sort 1` (`u = succ(0)`, separate cell bundle in `R`) with zero net heap allocations. -/
@[expose] def sfExprCheckStructuralSortCleanSpec : Spec [i64, i64] [i32] :=
  fun (rt, e, ()) m Q _ =>
    rt ≠ 0#64 ∧ e ≠ 0#64 ∧ isTaggedScalar e = false ∧
    ∃ (regs : List RegionEntry) (live : AllocMap) (hE : LeanObjHdr) (u ed : BitVec 64)
      (R : Mem 64 → Prop),
      SfHeapBudget1 regs live 4 ∧
      hE.tag = 3#8 ∧ hE.other = 1#8 ∧ 24 ≤ hE.csSz.toNat ∧
      ((ed >>> (40 : Nat)) &&& 15#64) = 0#64 ∧ (ed >>> (44 : Nat)) = 0#64 ∧
      if u = 1#64 then
        (MultiHeapInv rt regs live ⋆ LeanObjHdr.bytesRep.atPtr e hE ⋆
         cell64 (e + 8#64) 1#64 ⋆ cell64 (e + 16#64) ed ⋆ R) m ∧
        ∀ regs' m', SameRegionsGeom regs regs' →
          (MultiHeapInv rt regs' live ⋆ LeanObjHdr.bytesRep.atPtr e hE ⋆
           cell64 (e + 8#64) 1#64 ⋆ cell64 (e + 16#64) ed ⋆ R) m' →
          Q (0#32, ()) m'
      else
        u ≠ 0#64 ∧ u ≠ e ∧ isTaggedScalar u = false ∧
        ∃ (hU : LeanObjHdr) (ud : BitVec 64),
          hU.tag = 1#8 ∧ hU.other = 1#8 ∧ 24 ≤ hU.csSz.toNat ∧
          ((ud >>> (32 : Nat)) &&& 1#64) = 0#64 ∧ ((ud >>> (33 : Nat)) &&& 1#64) = 0#64 ∧
          (MultiHeapInv rt regs live ⋆ LeanObjHdr.bytesRep.atPtr e hE ⋆
           cell64 (e + 8#64) u ⋆ cell64 (e + 16#64) ed ⋆
           LeanObjHdr.bytesRep.atPtr u hU ⋆ cell64 (u + 8#64) 1#64 ⋆
           cell64 (u + 16#64) ud ⋆ R) m ∧
          ∀ regs' m', SameRegionsGeom regs regs' →
            (MultiHeapInv rt regs' live ⋆ LeanObjHdr.bytesRep.atPtr e hE ⋆
             cell64 (e + 8#64) u ⋆ cell64 (e + 16#64) ed ⋆
             LeanObjHdr.bytesRep.atPtr u hU ⋆ cell64 (u + 8#64) 1#64 ⋆
             cell64 (u + 16#64) ud ⋆ R) m' →
            Q (0#32, ()) m'

private theorem sf_ed_flags_zero {ed : BitVec 64} (hf : ((ed >>> (40 : Nat)) &&& 15#64) = 0#64) :
    ((ed >>> (40 : Nat)) &&& 1#64) = 0#64 ∧
    ((ed >>> (41 : Nat)) &&& 1#64) = 0#64 ∧
    ((ed >>> (42 : Nat)) &&& 1#64) = 0#64 ∧
    ((ed >>> (43 : Nat)) &&& 1#64) = 0#64 := by
  have htn := congrArg BitVec.toNat hf
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (0#64 : BitVec 64).toNat = 0 from rfl,
    Nat.shiftRight_eq_div_pow] at htn
  have hbit : ∀ k, k < 4 → ((ed >>> (40 + k)) &&& 1#64) = 0#64 := by
    intro k hk; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
      show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0#64 : BitVec 64).toNat = 0 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    have hdiv : (ed.toNat / 2 ^ 40) % 16 = 0 := htn
    have h16 : ed.toNat / 2 ^ 40 = 16 * (ed.toNat / 2 ^ 40 / 16) := by omega
    rw [h16]
    match k with
    | 0 => omega | 1 => omega | 2 => omega | 3 => omega | k + 4 => omega
  exact ⟨hbit 0 (by decide), hbit 1 (by decide), hbit 2 (by decide), hbit 3 (by decide)⟩

private theorem sf_hmapInsProbe_single_ne {es0 : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {u e : BitVec 64} (hlen0 : es0.length = 16) (hue : u ≠ e)
    (hemp0 : ∀ (j : Nat) (hj : j < es0.length), es0[j].2.2 = 0#64) :
    let idxU := Runtime.ProofsContainers.lkHashU64 u &&& 15#64
    let esU := es0.set idxU.toNat (u, 0x8000000000000001#64, 1#64)
    ∃ idxE : BitVec 64, lkHmapInsProbe esU 16#64 e = LkHmapInsRes.insertEmpty idxE := by
  intro idxU esU
  let i0 := Runtime.ProofsContainers.lkHashU64 e &&& 15#64
  have hi0Lt : i0.toNat < 16 := by rw [sf_bv64_and15_toNat]; omega
  by_cases hcoll : idxU.toNat = i0.toNat
  · let i1 := (i0 + 1#64) &&& 15#64
    have hi1Lt : i1.toNat < 16 := by rw [sf_bv64_and15_toNat]; omega
    have hi1Eq : i1.toNat = (i0.toNat + 1) % 16 := by
      dsimp only [i1]
      rw [sf_bv64_and15_toNat, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega : i0.toNat + 1 < 2 ^ 64)]
    have hne1 : i0.toNat ≠ i1.toNat := by rw [hi1Eq]; omega
    refine ⟨i1, ?_⟩
    unfold lkHmapInsProbe
    rw [show (16#64 : BitVec 64).toNat = 16 from rfl,
      show (16#64 - 1#64 : BitVec 64) = 15#64 from rfl, lkHmapInsProbeAux_succ]
    change (let ent := esU.getD i0.toNat (0#64, 0#64, 0#64)
      if ent.2.2 = 0#64 then
        if (16#64 : BitVec 64).toNat < (16#64 : BitVec 64).toNat then .insertTomb 16#64
        else .insertEmpty i0
      else if ent.2.2 = 1#64 ∧ ent.1 = e then .update i0 ent.2.1
      else
        let ft' := if ent.2.2 = 2#64 ∧ 16#64 = 16#64 then i0 else 16#64
        lkHmapInsProbeAux esU 16#64 15#64 e ((i0 + 1#64) &&& 15#64) ft' 15) = .insertEmpty i1
    dsimp only [esU]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_set, hlen0]; exact hi0Lt),
      Option.getD_some, hcoll,
      List.getElem_set_self (by rw [List.length_set, hlen0]; exact hi0Lt)]
    simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide,
      show (1#64 : BitVec 64) ≠ 2#64 by decide, ↓reduceIte, true_and, hue]
    rw [lkHmapInsProbeAux_succ]
    change (let ent :=
        (es0.set i0.toNat (u, 0x8000000000000001#64, 1#64)).getD i1.toNat (0#64, 0#64, 0#64)
      if ent.2.2 = 0#64 then
        if (16#64 : BitVec 64).toNat < (16#64 : BitVec 64).toNat then .insertTomb 16#64
        else .insertEmpty i1
      else if ent.2.2 = 1#64 ∧ ent.1 = e then .update i1 ent.2.1
      else
        let ft' := if ent.2.2 = 2#64 ∧ 16#64 = 16#64 then i1 else 16#64
        lkHmapInsProbeAux (es0.set i0.toNat (u, 0x8000000000000001#64, 1#64)) 16#64 15#64 e
          ((i1 + 1#64) &&& 15#64) ft' 14) = .insertEmpty i1
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_set, hlen0]; exact hi1Lt),
      Option.getD_some, List.getElem_set_ne hne1]
    dsimp only; rw [hemp0 i1.toNat (by omega)]; simp
  · refine ⟨i0, ?_⟩
    unfold lkHmapInsProbe
    rw [show (16#64 : BitVec 64).toNat = 16 from rfl,
      show (16#64 - 1#64 : BitVec 64) = 15#64 from rfl, lkHmapInsProbeAux_succ]
    change (let ent := esU.getD i0.toNat (0#64, 0#64, 0#64)
      if ent.2.2 = 0#64 then
        if (16#64 : BitVec 64).toNat < (16#64 : BitVec 64).toNat then .insertTomb 16#64
        else .insertEmpty i0
      else if ent.2.2 = 1#64 ∧ ent.1 = e then .update i0 ent.2.1
      else
        let ft' := if ent.2.2 = 2#64 ∧ 16#64 = 16#64 then i0 else 16#64
        lkHmapInsProbeAux esU 16#64 15#64 e ((i0 + 1#64) &&& 15#64) ft' 15) = .insertEmpty i0
    dsimp only [esU]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_set, hlen0]; exact hi0Lt),
      Option.getD_some, List.getElem_set_ne hcoll]
    rw [hemp0 i0.toNat (by omega)]; simp

private theorem sf_hmapHdr_to_region {vis : BitVec 64} {vCap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hv : 32 ≤ vCap) (hfit : vCap ≤ 2 ^ 64)
    (hm : (lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆ region (vis + 32#64) (vCap - 32) ⋆ R) m) :
    (region vis vCap ⋆ R) m := by
  have h4 : (array64 vis [0#64, 0#64, 0#64, 0#64] ⋆
      (region (vis + 32#64) (vCap - 32) ⋆ R)) m := by
    unfold lkHmapHdrMem at hm; simp only [array64, BitVec.add_assoc]; framecalc using hm
  have hr32 := sf_array64_to_region (by simp) h4
  have hmrg := sf_region_merge (a := vis) (n₁ := 32) (n₂ := vCap - 32)
    (by omega) (m := m) (by framecalc using hr32)
  rw [show 32 + (vCap - 32) = vCap by omega] at hmrg; framecalc using hmrg

private theorem sf_stkPair_to_region {stk e : BitVec 64} {sCap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hs : 16 ≤ sCap) (hfit : sCap ≤ 2 ^ 64)
    (hm : (cell64 stk e ⋆ cell64 (stk + 8#64) 0#64 ⋆ region (stk + 16#64) (sCap - 16) ⋆ R) m) :
    (region stk sCap ⋆ R) m := by
  have h2 : (array64 stk [e, 0#64] ⋆ (region (stk + 16#64) (sCap - 16) ⋆ R)) m := by
    simp only [array64]; framecalc using hm
  have hr16 := sf_array64_to_region (by simp) h2
  have hmrg := sf_region_merge (a := stk) (n₁ := 16) (n₂ := sCap - 16)
    (by omega) (m := m) (by framecalc using hr16)
  rw [show 16 + (sCap - 16) = sCap by omega] at hmrg; framecalc using hmrg

private theorem sf_allocMap_erase_insert_eq' {live : AllocMap} {p : BitVec 64} {c : Nat}
    (h : live p = none) : AllocMap.erase (AllocMap.insert live p c) p = live := by
  funext x; simp only [AllocMap.erase, AllocMap.insert]
  by_cases hx : x = p
  · subst hx; simp [h]
  · simp [hx]

private theorem sf_allocMap_erase_insert_swap {live : AllocMap} {p q : BitVec 64} {cp cq : Nat}
    (hne : q ≠ p) (hp : live p = none) :
    AllocMap.erase (AllocMap.insert (AllocMap.insert live p cp) q cq) p =
      AllocMap.insert live q cq := by
  funext x; simp only [AllocMap.erase, AllocMap.insert]
  by_cases hxp : x = p
  · subst hxp; simp [hne.symm, hp]
  · simp [hxp]

private theorem sf_geom6 {r0 r1 r2 r3 r4 r5 r6 : List RegionEntry}
    (h1 : SameRegionsGeom r0 r1) (h2 : SameRegionsGeom r1 r2) (h3 : SameRegionsGeom r2 r3)
    (h4 : SameRegionsGeom r3 r4) (h5 : SameRegionsGeom r4 r5) (h6 : SameRegionsGeom r5 r6) :
    SameRegionsGeom r0 r6 :=
  sf_geom_trans (sf_geom_trans (sf_geom_trans (sf_geom_trans (sf_geom_trans h1 h2) h3) h4) h5) h6

private theorem sf_expr_check_struct_sub : List.Sublist
    ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get, lk_expr_data,
      lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
      lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert,
      lk_level_check_with_vis] ++ [lk_expr_check_structural]) lkSfRtCoreEnv_fns := by
  have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq (fun f =>
      f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" || f.name == "c0_mheap_realloc") rfl
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get, lk_expr_data] lkObj_fns :=
    list_sublist_of_filter_eq (fun f =>
      f.name == "lk_obj_tag" || f.name == "lk_ctor_get" || f.name == "lk_expr_data") rfl
  have hLv : List.Sublist [lk_list_head, lk_list_tail] lkLevel_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_list_head" || f.name == "lk_list_tail") rfl
  have hEx : List.Sublist [lk_expr_has_fvar, lk_expr_has_mvar] lkExpr_fns :=
    list_sublist_of_filter_eq (fun f =>
      f.name == "lk_expr_has_fvar" || f.name == "lk_expr_has_mvar") rfl
  have hHm : List.Sublist [lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert]
      lkHashMap_fns :=
    list_sublist_of_filter_eq (fun f =>
      f.name == "lk_hmap_init" || f.name == "lk_hmap_destroy" ||
      f.name == "lk_hmap_get_or" || f.name == "lk_hmap_insert") rfl
  have hCore : List.Sublist
      [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get, lk_expr_data,
       lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
       lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert] lkCoreFullMod.fns := by
    simpa using lkCore_sub_of_parts hMh hObj (List.nil_sublist _) hLv hEx hHm (List.nil_sublist _)
  have hR : List.Sublist [lk_level_check_with_vis, lk_expr_check_structural] lkSfEnvLocalRt_fns :=
    list_sublist_of_filter_eq (fun f =>
      f.name == "lk_level_check_with_vis" || f.name == "lk_expr_check_structural") rfl
  have hPre : List.Sublist
      [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get, lk_expr_data,
       lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
       lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert]
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns) :=
    (hCore.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
  simpa [List.append_assoc] using lkEnvLocalRt_sub_rtCoreEnv hPre hR

theorem sfCanonΓL1_has_expr_check_structural_sort (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_check_structural"
      sfExprCheckStructuralSortCleanSpec := by
  have hMalloc := sfCanonΓL1_has_mheap_malloc ro hnd
  have hFree := sfCanonΓL1_has_mheap_free ro hnd
  have hInit := sfCanonΓL1_has_hmap_init ro hnd
  have hDest := sfCanonΓL1_has_hmap_destroy ro hnd
  have hGetOr := sfCanonΓL1_has_hmap_get_or ro hnd
  have hIns0 := sfCanonΓL1_has_hmap_insert_empty ro hnd
  have hIns := sfCanonΓL1_has_hmap_insert ro hnd
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  have hData := sfCanonΓL1_has_expr_data ro hnd
  have hHasM := sfCanonΓL1_has_expr_has_mvar ro hnd
  have hHasF := sfCanonΓL1_has_expr_has_fvar ro hnd
  have hLvVis := sfCanonΓL1_has_level_check_with_vis_simple ro hnd
  refine sfL1_has_of_sub ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
                 lk_expr_data, lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
                 lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert,
                 lk_level_check_with_vis])
    (f := lk_expr_check_structural) sf_expr_check_struct_sub
    (by t_kernel_rfl) lk_expr_check_structural_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, e, ⟨⟩⟩ m Q ⟨hrt, he0, hnsE, regs, live, hE, u, ed, R, hbud, htagE, hothE, hcsE,
    hedFl, hedBvr, hbr⟩
  change Post [i32] at Q
  dsimp [lk_expr_check_structural]
  have handE := (isTaggedScalar_false_iff_and1_eq e).mp hnsE
  have ⟨hfl0, hfl1, hfl2, hfl3⟩ := sf_ed_flags_zero hedFl
  have htagEW : (hE.toWord >>> (56 : Nat)).setWidth 32 = 3#32 := by
    rw [sf_leanObjHdr_toWord_tag32, htagE]; rfl
  have hothEW : ((hE.toWord >>> (48 : Nat)) &&& 255#64).setWidth 32 = 1#32 := by
    rw [leanObjHdr_toWord_other hE, hothE]; rfl
  have hcsEW : ((hE.toWord >>> (32 : Nat)) &&& 65535#64).ult 24#64 = false := by
    rw [sf_leanObjHdr_toWord_csSz hE]; unfold BitVec.ult
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    change decide (hE.csSz.toNat < 24) = false; exact decide_eq_false (by omega)
  have hcsNat : 24 ≤ ((hE.toWord >>> (32 : Nat)) &&& 65535#64).toNat := by
    rw [sf_leanObjHdr_toWord_csSz hE, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega)]; exact hcsE
  have hcsUle : (24#64 : BitVec 64).ule ((hE.toWord >>> (32 : Nat)) &&& 65535#64) = true := by
    rw [sf_leanObjHdr_toWord_csSz hE]; unfold BitVec.ule
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    change decide (24 ≤ hE.csSz.toNat) = true; exact decide_eq_true (by omega)
  have hRun : ∀ (Ru : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ LeanObjHdr.bytesRep.atPtr e hE ⋆
       cell64 (e + 8#64) u ⋆ cell64 (e + 16#64) ed ⋆ Ru) m →
      (u = 1#64 ∨ ∃ (hU : LeanObjHdr) (ud : BitVec 64) (Ru' : Mem 64 → Prop),
        u ≠ 0#64 ∧ u ≠ 1#64 ∧ u ≠ e ∧ isTaggedScalar u = false ∧
        hU.tag = 1#8 ∧ hU.other = 1#8 ∧ 24 ≤ hU.csSz.toNat ∧
        ((ud >>> (32 : Nat)) &&& 1#64) = 0#64 ∧ ((ud >>> (33 : Nat)) &&& 1#64) = 0#64 ∧
        Ru = (LeanObjHdr.bytesRep.atPtr u hU ⋆ cell64 (u + 8#64) 1#64 ⋆
              cell64 (u + 16#64) ud ⋆ Ru')) →
      (∀ regs' m', SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ LeanObjHdr.bytesRep.atPtr e hE ⋆
         cell64 (e + 8#64) u ⋆ cell64 (e + 16#64) ed ⋆ Ru) m' → Q (0#32, ()) m') →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) lk_expr_check_structural_body (rt, e, ()) m Q
        (fun _ _ _ _ => False) := by
    intro Ru hmU hUcase hQU
    unfold Func.wp lk_expr_check_structural_body
    have hmEHdr : (cell64 e hE.toWord ⋆
        (MultiHeapInv rt regs live ⋆ cell64 (e + 8#64) u ⋆ cell64 (e + 16#64) ed ⋆ Ru)) m := by
      have htmp : (LeanObjHdr.bytesRep.atPtr e hE ⋆
          (MultiHeapInv rt regs live ⋆ cell64 (e + 8#64) u ⋆ cell64 (e + 16#64) ed ⋆ Ru)) m := by
        framecalc using hmU
      exact htmp
    have hno32 : ¬ MultiMayOom regs 32 :=
      sfHeapBudget1_not_multiMayOom (m := m)
        (R := LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
              cell64 (e + 16#64) ed ⋆ Ru)
        (by framecalc using hmU) hbud (by decide)
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hHasM; dsimp only [vals, Arg.val, lkExprHasMVarSpec,
        lkExprDataSpec]
      refine ⟨hE, ed, _, by rw [hothE]; framecalc using hmU, ?_⟩
      have hmvar0 : (if lkDataHasExprMVar ed || lkDataHasLevelMVar ed then (1#32 : BitVec 32) else
        0#32) = 0#32 := by
        unfold lkDataHasExprMVar lkDataHasLevelMVar; simp [hfl1, hfl2]
      rw [hmvar0]
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hHasF; dsimp only [vals, Arg.val, lkExprHasFVarSpec,
          lkExprDataSpec]
        refine ⟨hE, ed, _, by rw [hothE]; framecalc using hmU, ?_⟩
        have hfvar0 : (if lkDataHasFVar ed then (1#32 : BitVec 32) else 0#32) = 0#32 := by
          unfold lkDataHasFVar; simp [hfl0]
        rw [hfvar0]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
          refine ⟨regs, live,
            (LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆ cell64 (e + 16#64) ed ⋆ Ru),
            by framecalc using hmU, fun vis m1 hresV => ?_⟩
          rcases hresV with ⟨rfl, hoom, _⟩ |
              ⟨regs1, vCap, hgeom1, hvis, _, hleV, hcapV, _, _, hfitV, hnoneV, hm1⟩
          · exact absurd hoom hno32
          · have hv32 : 32 ≤ vCap := by simpa using hleV
            have hbud1 : SfHeapBudget1 regs1 (AllocMap.insert live vis vCap) 3 :=
              sfHeapBudget1_alloc_small hbud hgeom1 (by
                rw [hcapV]; exact sfAllocCap_le_2048 (by
                  decide))
            have hno512 : ¬ MultiMayOom regs1 512 :=
              sfHeapBudget1_not_multiMayOom (m := m1)
                (R := region vis vCap ⋆ (LeanObjHdr.bytesRep.atPtr e hE ⋆
                      cell64 (e + 8#64) u ⋆ cell64 (e + 16#64) ed ⋆ Ru))
                (by framecalc using hm1) hbud1 (by decide)
            have hspV := sf_region_split (a := vis) (n₁ := 32) (n₂ := vCap - 32) (m := m1)
              (R := MultiHeapInv rt regs1 (AllocMap.insert live vis vCap) ⋆
                    LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
                    cell64 (e + 16#64) ed ⋆ Ru) (by omega)
              (by rw [show 32 + (vCap - 32) = vCap by omega]; framecalc using hm1)
            obtain ⟨vs, hvLen, hm1a⟩ := sf_region_split_u64s (n := 4) (base := vis) (m := m1)
              (R := region (vis + 32#64) (vCap - 32) ⋆
                    MultiHeapInv rt regs1 (AllocMap.insert live vis vCap) ⋆
                    LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
                    cell64 (e + 16#64) ed ⋆ Ru)
              (by decide) (by framecalc using hspV)
            rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> try (simp at hvLen)
            have hmVis : (lkHmapHdrMem vis v0 v1 v2 v3 ⋆
                (region (vis + 32#64) (vCap - 32) ⋆
                 MultiHeapInv rt regs1 (AllocMap.insert live vis vCap) ⋆
                 LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
                 cell64 (e + 16#64) ed ⋆ Ru)) m1 := by
              unfold lkHmapHdrMem
              simp only [array64, BitVec.add_assoc] at hm1a
              framecalc using hm1a
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val, lkHmapInitSpec]
              refine ⟨v0, v1, v2, v3, _, hmVis, fun m2 hm2 => ?_⟩
              apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
              refine ⟨regs1, AllocMap.insert live vis vCap,
                (lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆ region (vis + 32#64) (vCap - 32) ⋆
                 LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
                 cell64 (e + 16#64) ed ⋆ Ru),
                by framecalc using hm2, fun stk m3 hresS => ?_⟩
              rcases hresS with ⟨rfl, hoom, _⟩ |
                  ⟨regs2, sCap, hgeom2, hstk, _, hleS, hcapS, _, _, hfitS, hnoneS2, hm3⟩
              · exact absurd hoom hno512
              · have hs512 : 512 ≤ sCap := by change 512 ≤ sCap at hleS; exact hleS
                have hneSV : stk ≠ vis := fun heq => by
                  rw [heq] at hnoneS2; simp [AllocMap.insert] at hnoneS2
                have hbud2 : SfHeapBudget1 regs2
                    (AllocMap.insert (AllocMap.insert live vis vCap) stk sCap) 2 :=
                  sfHeapBudget1_alloc_small hbud1 hgeom2
                    (by rw [hcapS]; exact sfAllocCap_le_2048 (by decide))
                have hspS := sf_region_split (a := stk) (n₁ := 16) (n₂ := sCap - 16) (m := m3)
                  (R := MultiHeapInv rt regs2
                          (AllocMap.insert (AllocMap.insert live vis vCap) stk sCap) ⋆
                        lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆
                        region (vis + 32#64) (vCap - 32) ⋆
                        LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
                        cell64 (e + 16#64) ed ⋆ Ru) (by omega)
                  (by rw [show 16 + (sCap - 16) = sCap by omega]; framecalc using hm3)
                obtain ⟨svs, hsvLen, hm3a⟩ := sf_region_split_u64s (n := 2) (base := stk) (m := m3)
                  (R := region (stk + 16#64) (sCap - 16) ⋆
                        MultiHeapInv rt regs2
                          (AllocMap.insert (AllocMap.insert live vis vCap) stk sCap) ⋆
                        lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆
                        region (vis + 32#64) (vCap - 32) ⋆
                        LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
                        cell64 (e + 16#64) ed ⋆ Ru)
                  (by decide) (by framecalc using hspS)
                rcases svs with _ | ⟨s0, _ | ⟨s1, _ | _⟩⟩ <;> try (simp at hsvLen)
                simp only [array64] at hm3a
                clear hm1 hspV hm1a hmVis hm2 hm3 hspS
                sym => fsteps_nogrp; ftactic =>
                  rename_i m4 hm4
                  let live2 := AllocMap.insert (AllocMap.insert live vis vCap) stk sCap
                  rintro ⟨_Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩
                  refine wp_while_record_mem (ts := [i64, i64, i64, i32])
                    (α := Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32)
                    (fun s => (s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2, ())) (fun s => s.1)
                    (fun s ml =>
                      (s = (1, 32#64, stk, 1#64, 0#32) ∧
                        (cell64 stk e ⋆ cell64 (stk + 8#64) 0#64 ⋆
                         region (stk + 16#64) (sCap - 16) ⋆
                         MultiHeapInv rt regs2 live2 ⋆
                         lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆
                         region (vis + 32#64) (vCap - 32) ⋆
                         LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
                         cell64 (e + 16#64) ed ⋆ Ru) ml) ∨
                      (s = (0, 32#64, stk, 0#64, 0#32) ∧ ∃ regs3 ne esF aCap3 lenF,
                        SameRegionsGeom regs2 regs3 ∧ ne ≠ 0#64 ∧ live2 ne = none ∧
                        384 ≤ aCap3 ∧ aCap3 ≤ 2 ^ 64 ∧ esF.length = 16 ∧
                        (cell64 stk e ⋆ cell64 (stk + 8#64) 0#64 ⋆
                         region (stk + 16#64) (sCap - 16) ⋆
                         MultiHeapInv rt regs3 (AllocMap.insert live2 ne aCap3) ⋆
                         lkHmapHdrMem vis ne 16#64 lenF 0#64 ⋆
                         lkSlot24BufFoot ne 16#64 esF aCap3 ⋆
                         region (vis + 32#64) (vCap - 32) ⋆
                         LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
                         cell64 (e + 16#64) ed ⋆ Ru) ml))
                    (fun _L hL0 => hL0 (1, 32#64, stk, 1#64, 0#32) m4 (Or.inl ⟨rfl,
                      by framecalc using hm4⟩))
                    fun _L st ml hinv ih => ?_
                  dsimp only [Blocks.get] at hinv ⊢
                  rcases hinv with ⟨rfl, hml⟩ | ⟨rfl, regs3, ne, esF, aCap3, lenF, hgeom3, hne,
                      hnoneN, hleN, hfitN, hlenF, hml⟩
                  · sym => fsteps_nogrp; ftactic =>
                      rintro ⟨_Jcont, ⟨⟩⟩ ⟨hJcont, _⟩
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val,
                          lkHmapGetOrSpec]
                        refine ⟨0#64, 0#64, 0#64, 0#64, [], _, fun h => absurd rfl h,
                          by simp only [true_or, ↓reduceIte]; framecalc using hml, ?_⟩
                        simp only [true_or, ↓reduceIte, Option.map_none, Option.getD_none]
                        have hmlEHdr : (cell64 e hE.toWord ⋆
                            (cell64 stk e ⋆ cell64 (stk + 8#64) 0#64 ⋆
                             region (stk + 16#64) (sCap - 16) ⋆ MultiHeapInv rt regs2 live2 ⋆
                             lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆
                             region (vis + 32#64) (vCap - 32) ⋆
                             cell64 (e + 8#64) u ⋆ cell64 (e + 16#64) ed ⋆ Ru)) ml := by
                          have htmp : (LeanObjHdr.bytesRep.atPtr e hE ⋆
                              (cell64 stk e ⋆ cell64 (stk + 8#64) 0#64 ⋆
                               region (stk + 16#64) (sCap - 16) ⋆ MultiHeapInv rt regs2 live2 ⋆
                               lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆
                               region (vis + 32#64) (vCap - 32) ⋆
                               cell64 (e + 8#64) u ⋆ cell64 (e + 16#64) ed ⋆ Ru)) ml := by
                            framecalc using hml
                          exact htmp
                        sym => fsteps; ftactic =>
                          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val,
                            lkCtorGetSpec]
                          refine ⟨u, _, by framecalc using hml, ?_⟩
                          apply wp_call_of_spec; apply hLvVis
                          dsimp only [vals, Arg.val, sfLevelCheckWithVisSimpleSpec]
                          refine ⟨hrt, hvis, ?_⟩
                          rcases hUcase with rfl |
                              ⟨hU, ud, Ru', hu0, hu1, hue, hnsU, htagU, hothU, hcsU, hmvU, hhpU,
                                rfl⟩
                          · rw [ite_eq_left rfl]
                            sym => fsteps; ftactic =>
                              apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val,
                                lkExprDataSpec]
                              refine ⟨hE, ed, _, by rw [hothE]; framecalc using hml, ?_⟩
                              have hno384 : ¬ MultiMayOom regs2 384 :=
                                sfHeapBudget1_not_multiMayOom (m := ml)
                                  (R := cell64 stk e ⋆ cell64 (stk + 8#64) 0#64 ⋆
                                        region (stk + 16#64) (sCap - 16) ⋆
                                        lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆
                                        region (vis + 32#64) (vCap - 32) ⋆
                                        LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) 1#64 ⋆
                                        cell64 (e + 16#64) ed ⋆ Ru)
                                  (by framecalc using hml) hbud2 (by decide)
                              sym => fsteps; ftactic =>
                                apply wp_call_of_spec; apply hIns0
                                dsimp only [vals, Arg.val, sfHmapInsertEmptySpec]
                                refine ⟨regs2, live2,
                                  (cell64 stk e ⋆ cell64 (stk + 8#64) 0#64 ⋆
                                   region (stk + 16#64) (sCap - 16) ⋆
                                   region (vis + 32#64) (vCap - 32) ⋆
                                   LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) 1#64 ⋆
                                   cell64 (e + 16#64) ed ⋆ Ru),
                                  hno384, by framecalc using hml,
                                  fun regs3 ne es0 aCap3 m5 hgeom3 hne _ hnoneN hleN hfitN hlen0
                                      _ _ hm5 => ?_⟩
                                have hih0 : _Jcont (32#64, stk, 0#64, 0#32, ()) m5 :=
                                  hJcont (32#64, stk, 0#64, 0#32, ()) m5
                                    (by
                                      rw [wp_jump]
                                      exact ih (0, 32#64, stk, 0#64, 0#32) m5
                                        (by dsimp only; omega) (Or.inr ⟨rfl, regs3, ne,
                                          es0.set (Runtime.ProofsContainers.lkHashU64 e &&&
                                            15#64).toNat (e, 1#64, 1#64),
                                          aCap3, 1#64, hgeom3, hne, hnoneN, hleN, hfitN,
                                          by rw [List.length_set, hlen0], by framecalc using hm5⟩))
                                clear ih hJcont; sym => fsteps
                          · rw [ite_eq_right hu1]
                            refine ⟨hu0, hnsU, regs2, live2, hU, ud,
                              (cell64 stk e ⋆ cell64 (stk + 8#64) 0#64 ⋆
                               region (stk + 16#64) (sCap - 16) ⋆
                               region (vis + 32#64) (vCap - 32) ⋆
                               LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
                               cell64 (e + 16#64) ed ⋆ Ru'),
                              hbud2, htagU, hothU, hcsU, hmvU, hhpU, by framecalc using hml,
                              fun regs3 ne es0 aCap3 m5 hgeom3 hne _ hnoneN hleN hfitN hlen0
                                  hemp0 hcnt0 hm5 => ?_⟩
                            sym => fsteps; ftactic =>
                              let idxU := Runtime.ProofsContainers.lkHashU64 u &&& 15#64
                              have hidxULt : idxU.toNat < es0.length := by
                                dsimp only [idxU]; rw [sf_bv64_and15_toNat]; omega
                              let esU := es0.set idxU.toNat (u, 0x8000000000000001#64, 1#64)
                              have hneOr : ¬ (16#64 = 0#64 ∨ ne = 0#64) := fun h => by
                                rcases h with h | h
                                · exact absurd h (by decide)
                                · exact hne h
                              apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val,
                                lkHmapGetOrSpec]
                              refine ⟨ne, 16#64, 1#64, 0#64, esU,
                                (MultiHeapInv rt regs3 (AllocMap.insert live2 ne aCap3) ⋆
                                 region (ne + BitVec.ofNat 64 ((16#64 : BitVec 64).toNat * 24))
                                   (aCap3 - (16#64 : BitVec 64).toNat * 24) ⋆
                                 LeanObjHdr.bytesRep.atPtr u hU ⋆ cell64 (u + 8#64) 1#64 ⋆
                                 cell64 (u + 16#64) ud ⋆ cell64 stk e ⋆ cell64 (stk + 8#64) 0#64 ⋆
                                 region (stk + 16#64) (sCap - 16) ⋆
                                   region (vis + 32#64) (vCap - 32) ⋆
                                 LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
                                 cell64 (e + 16#64) ed ⋆ Ru'),
                                fun _ _ => ⟨by simp [esU, hlen0], by decide⟩,
                                by rw [ite_eq_right hneOr]
                                   unfold lkSlot24BufFoot at hm5; rw [ite_eq_right hne] at hm5
                                   dsimp only [esU, idxU]; framecalc using hm5, ?_⟩
                              rw [ite_eq_right hneOr,
                                lkHmapLookup_single_self es0 u 0x8000000000000001#64 hlen0 hemp0]
                              dsimp only [Option.map_some, Option.getD_some]
                              sym => fsteps; ftactic =>
                                apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val,
                                  lkExprDataSpec]
                                refine ⟨hE, ed, _, by rw [hothE]; framecalc using hm5, ?_⟩
                                sym => fsteps; ftactic =>
                                  apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val,
                                    lkHmapInsertSpec]
                                  refine ⟨regs3, AllocMap.insert live2 ne aCap3,
                                    ne, 16#64, 1#64, 0#64, esU, aCap3,
                                    (cell64 stk e ⋆ cell64 (stk + 8#64) 0#64 ⋆
                                     region (stk + 16#64) (sCap - 16) ⋆
                                     region (vis + 32#64) (vCap - 32) ⋆
                                     LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
                                     cell64 (e + 16#64) ed ⋆
                                     LeanObjHdr.bytesRep.atPtr u hU ⋆ cell64 (u + 8#64) 1#64 ⋆
                                     cell64 (u + 16#64) ud ⋆ Ru'),
                                    ⟨fun h => absurd h hne, fun h => absurd h (by decide)⟩,
                                    fun _ => ⟨by simp [esU, hlen0], by decide,
                                      by rw [lkHmapCountUsed_set_used es0 idxU.toNat hidxULt _ _
                                           (hemp0 _ hidxULt), hcnt0]; decide,
                                      hleN, hfitN, by simp [AllocMap.insert]⟩,
                                    by framecalc using hm5, ?_⟩
                                  rw [ite_eq_right hne,
                                    lkHmapLookup_single_other es0 u 0x8000000000000001#64 e hlen0
                                      (Ne.symm hue) hemp0]
                                  dsimp only; intro ok m6 hpost
                                  rcases hpost with ⟨rfl, hbad, _⟩ |
                                      ⟨regs4, live4, ne4, cap4, tombs4, es4, aCap4,
                                       hgeom4, hne4, hcap4, hlen4, _, hle4, hfit4, hlive4,
                                       hnoReh, hres4⟩
                                  · rcases hbad with h | h
                                    · exact absurd h (by decide)
                                    · exact absurd h (by decide)
                                  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
                                      hnoReh (by decide) (by decide)
                                    subst regs4 live4 ne4 cap4 tombs4 es4 aCap4
                                    have hprobe := sf_hmapInsProbe_single_ne hlen0 hue hemp0
                                    rcases hprobe with ⟨idxE, hpr⟩
                                    rw [hpr] at hres4
                                    rcases hres4 with ⟨rfl, _, hm6⟩
                                    have hih0 : _Jcont (32#64, stk, 0#64, 0#32, ()) m6 :=
                                      hJcont (32#64, stk, 0#64, 0#32, ()) m6
                                        (by
                                          rw [wp_jump]
                                          exact ih (0, 32#64, stk, 0#64, 0#32) m6
                                            (by dsimp only; omega) (Or.inr ⟨rfl, regs3, ne,
                                              esU.set idxE.toNat (e, 1#64, 1#64),
                                              aCap3, 1#64 + 1#64, hgeom3, hne, hnoneN, hleN, hfitN,
                                              by
                                                rw [List.length_set]; dsimp only [esU]
                                                rw [List.length_set, hlen0],
                                              by framecalc using hm6⟩))
                                    clear ih hJcont; sym => fsteps
                  · clear ih
                    have hneNStk : ne ≠ stk := fun heq => by
                      rw [heq] at hnoneN; simp [live2] at hnoneN
                    have hneNVis : ne ≠ vis := fun heq => by
                      rw [heq] at hnoneN; simp [live2, AllocMap.insert, Ne.symm hneSV] at hnoneN
                    have hregNe := sf_slot24BufFoot_to_region (m := ml) (es := esF)
                      (R := cell64 stk e ⋆ cell64 (stk + 8#64) 0#64 ⋆
                            region (stk + 16#64) (sCap - 16) ⋆
                            MultiHeapInv rt regs3 (AllocMap.insert live2 ne aCap3) ⋆
                            lkHmapHdrMem vis ne 16#64 lenF 0#64 ⋆
                            region (vis + 32#64) (vCap - 32) ⋆
                            LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
                            cell64 (e + 16#64) ed ⋆ Ru)
                      hne hlenF hleN hfitN (by framecalc using hml)
                    sym => fsteps_nogrp; ftactic =>
                      apply hJbrk; clear hJbrk
                      apply wp_call_of_spec; apply hDest; dsimp only [vals, Arg.val,
                        lkHmapDestroySpec]
                      refine ⟨regs3, AllocMap.insert live2 ne aCap3, ne, 16#64, lenF, 0#64,
                        (cell64 stk e ⋆ cell64 (stk + 8#64) 0#64 ⋆
                         region (stk + 16#64) (sCap - 16) ⋆ region (vis + 32#64) (vCap - 32) ⋆
                         LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
                         cell64 (e + 16#64) ed ⋆ Ru), ?_⟩
                      rw [ite_eq_right hne]
                      refine ⟨aCap3, by simp [AllocMap.insert], by framecalc using hregNe,
                        fun regs4 m6 hgeom4 hm6 => ?_⟩
                      rw [sf_allocMap_erase_insert_eq' hnoneN] at hm6
                      have hvisReg := sf_hmapHdr_to_region (vis := vis) (vCap := vCap)
                        (by omega) (by omega) (m := m6)
                        (R := MultiHeapInv rt regs4 live2 ⋆ cell64 stk e ⋆
                          cell64 (stk + 8#64) 0#64 ⋆
                          region (stk + 16#64) (sCap - 16) ⋆
                          LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
                          cell64 (e + 16#64) ed ⋆ Ru) (by framecalc using hm6)
                      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val,
                        c0MheapFreeSpec]
                      refine ⟨regs4, live2,
                        (cell64 stk e ⋆ cell64 (stk + 8#64) 0#64 ⋆
                         region (stk + 16#64) (sCap - 16) ⋆
                         LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
                         cell64 (e + 16#64) ed ⋆ Ru), ?_⟩
                      rw [ite_eq_right hvis]
                      refine ⟨vCap, by simp [live2, AllocMap.insert, Ne.symm hneSV],
                        by framecalc using hvisReg, fun regs5 m7 hgeom5 hm7 => ?_⟩
                      rw [sf_allocMap_erase_insert_swap hneSV hnoneV] at hm7
                      have hstkReg := sf_stkPair_to_region (stk := stk) (e := e) (sCap := sCap)
                        (by omega) (by omega) (m := m7)
                        (R := MultiHeapInv rt regs5 (AllocMap.insert live stk sCap) ⋆
                          LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
                          cell64 (e + 16#64) ed ⋆ Ru) (by framecalc using hm7)
                      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val,
                        c0MheapFreeSpec]
                      refine ⟨regs5, AllocMap.insert live stk sCap,
                        (LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
                         cell64 (e + 16#64) ed ⋆ Ru), ?_⟩
                      rw [ite_eq_right hstk]
                      refine ⟨sCap, by simp [AllocMap.insert], by framecalc using hstkReg,
                        fun regs6 m8 hgeom6 hm8 => ?_⟩
                      have hls : live stk = none := by simpa [AllocMap.insert, hneSV] using hnoneS2
                      rw [sf_allocMap_erase_insert_eq' hls] at hm8
                      rw [wp_ret]
                      exact hQU regs6 m8 (sf_geom6 hgeom1 hgeom2 hgeom3 hgeom4 hgeom5 hgeom6)
                        (by framecalc using hm8)
  by_cases hu1 : u = 1#64
  · rw [ite_eq_left hu1] at hbr; subst hu1
    exact hRun R hbr.1 (Or.inl rfl) hbr.2
  · rw [ite_eq_right hu1] at hbr
    rcases hbr with ⟨hu0, hue, hnsU, hU, ud, htagU, hothU, hcsU, hmvU, hhpU, hmU, hQU⟩
    exact hRun (LeanObjHdr.bytesRep.atPtr u hU ⋆ cell64 (u + 8#64) 1#64 ⋆
        cell64 (u + 16#64) ud ⋆ R)
      (by framecalc using hmU)
      (Or.inr ⟨hU, ud, R, hu0, hu1, hue, hnsU, htagU, hothU, hcsU, hmvU, hhpU, rfl⟩)
      fun regs' m' hg hm' => hQU regs' m' hg (by framecalc using hm')

end

private theorem lkSfFullWpL1Check_std3_bundle : True := by
  let _ := @sfHeapBudget1_not_multiMayOom
  let _ := @sfHeapBudget1_alloc_small
  let _ := @sfCanonΓL1_has_obj_tag
  let _ := @sfCanonΓL1_has_ctor_get
  let _ := @sfCanonΓL1_has_hmap_rehash
  let _ := @sfCanonΓL1_has_hmap_insert_empty
  let _ := @sfCanonΓL1_has_env_init
  let _ := @sfCanonΓL1_has_env_destroy
  let _ := @sfCanonΓL1_has_env_rehash
  let _ := @sfCanonΓL1_has_env_insert_slot
  let _ := @sfCanonΓL1_has_env_find_raw_empty
  let _ := @sfCanonΓL1_has_env_contains_empty
  let _ := @sfCanonΓL1_has_env_insert_core_empty_defn
  let _ := @sfCanonΓL1_has_env_add_const_empty_defn
  let _ := @sfCanonΓL1_has_level_check_with_vis_simple
  let _ := @sfCanonΓL1_has_level_check_structural_simple
  let _ := @sfCanonΓL1_has_expr_check_structural_sort
  trivial

#assert_std3 lkSfFullWpL1Check_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
