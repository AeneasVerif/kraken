/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Populated-Cache Owned `LkTcState` Invariant & Real-C0 Teardown (`UnivArenaSnapWpTcOwned`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`, `100%`
`#assert_std3`) complete closure of Round-2 **`[P0-R2-1]`** WITH POPULATED CACHES:

1. **Owned-Cache + Owned/Shared-`ngPfx` `SfTcStateDesc` & `SfTcStateOwnedZoneMem`:**
   - Owns the 216-byte `LkTcState` struct AND ALL allocated `c0..c4` (`LkExprMap`) and `s0..s1`
     (`LkExprPairSet`) slot buffers + allocator slack INSIDE `mSt` (strictly disjoint from any
     separated frame `P`, killing `p0_r2_1`!),
   - Allows **ARBITRARILY POPULATED** cache entries (`s.st = 1`, key/val RC-tracked in `H` via
     `OwnedDropChainZone S_prot H d.ptrs`), arbitrary `ngIdx`, AND **shared `ngPfx ∈ H` (`rc ≥ 1`,
     either `.nonLast` or privately owned `.freeTemp`)**!
2. **Real Compiled-C0 Populated-Cache `lk_tc_state_destroy`
   (`sfZoneCore_tcStateDestroy_pres_pop`):**
   - Lifts `lkExprMapDestroyDisjSpec` & `lkExprPsetDestroyDisjSpec` directly into `sfL1WpEnv` via
     `sfL1WpEnv_has_dec_disj` + `sfL1WpEnv_has_c0_mheap_free`,
   - Proves unconditionally (`0` hyps!) that real compiled `sfTcStateDestroyRealSpec` tears down ANY
     populated `d : SfTcStateDesc`, decrementing/freeing `ngPfx` and every occupied cache entry via
     `lkDecDisjSpec` (`0` `ExtraLivePinSafe`!) and freeing every non-null cache buffer from `raw`
     while preserving `SfZoneCore rt H' raw'`, `LkHeapLeOn S_prot H H'`, `region stRaw 216`, `P`,
     and `raw' q = raw q` for `stRaw` and every block in `P`!
3. **Populated-Cache Phase-1 `.inductDecl` Soundness (`addDeclPayloadB_induct_phase1_zonePop`):**
   - Existentially quantifies `d : SfTcStateDesc` inside `sfOpsDenEnvFramedZoneIndPop`, so inner
     `S_addInd` may freely allocate/populate `c0..c4`/`s0..s1`, advance `ngIdx`, and share `ngPfx`,
     and real `sfTcStateDestroyRealSpec` cleans it up unconditionally!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpTcOwned

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.ProofsTwoZone Core.ExprMap Core.ExprEq Core.Abstract
open Env.Spec Env.ProofsDeclCtors Env.ProofsEnv Env.ProofsUpstreamBase Env.AddDeclProofs
open Env.InductiveWp5 Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.Spec
open TypeChecker.EngineWpState
open Kernel Wp Wp2
open FullWpCanon hiding sfCanonΓ_of_L1
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp UnivAddDeclCoreWpBase
open UnivAddDeclCoreWpQuotWl
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpDec
open UnivArenaTotalSafetyWpBase
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaSnapWpBase UnivArenaSnapWpZone UnivArenaSnapWpZoneOps UnivArenaSnapWpInd
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpTcOwned leaked arch imports: {arch.toList}"

attribute [local irreducible] sfL1WpEnv sfQuotWpEnv sfCanonΓL1
  sfDecRealSpec sfTcStateDestroyRealSpec

private theorem list_sub_filt_t {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : xs.filter p = ys) : List.Sublist ys xs :=
  h ▸ List.filter_sublist

private theorem lk_dec_sub_core_t : List.Sublist [lk_dec] lkCoreFullMod.fns := by
  have h1 : List.Sublist [lk_dec] lkObj_fns :=
    list_sub_filt_t (·.name == "lk_dec") rfl
  exact FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) h1 (List.nil_sublist _)
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)

private theorem c0_mheap_free_sub_core_t : List.Sublist [c0_mheap_free] lkCoreFullMod.fns := by
  have h1 : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
    list_sub_filt_t (·.name == "c0_mheap_free") rfl
  exact FullWpL1Check.lkCore_sub_of_parts h1 (List.nil_sublist _) (List.nil_sublist _)
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)

private theorem lkDecodeZone_unpack_t {rt : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {F : Mem 64 → Prop} {m : Mem 64} (h : (SfZoneCore rt H raw ⋆ F) m) :
    ∃ w : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty, (w.mem ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, hw⟩, hF⟩ := sep_iff.mp h
  exact ⟨w, sep_iff.mpr ⟨m1, m2, hu, hd, hw, hF⟩⟩

private theorem sep_disj_base_t {A B C : Mem 64 → Prop} {p : BitVec 64} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) (hA : ∀ m1, A m1 → p ∈ m1) (hB : ∀ m2, B m2 → p ∈ m2) : False := by
  obtain ⟨m1, m23, _, hd1, hm1, hm23⟩ := sep_iff.mp h
  obtain ⟨m2, _, hu2, _, hm2, _⟩ := sep_iff.mp hm23
  have hpB : p ∈ m23 := by
    rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl (hB m2 hm2)
  have hmem : p ∈ m1.inter m23 := by
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hA m1 hm1, hpB⟩
  rw [hd1] at hmem; exact Std.ExtHashMap.not_mem_empty hmem

private theorem lkEnvSlots_base_mem_t {es : BitVec 64} {slots : List LkEnvSlot}
    (hne : slots ≠ []) {m : Mem 64} (hm : lkEnvSlots es slots m) : es ∈ m := by
  obtain ⟨hd, tl, rfl⟩ := List.exists_cons_of_ne_nil hne
  unfold lkEnvSlots LkEnvSlot.atPtr at hm
  exact sep_mem_of_left (by fperm hm : (cell64 es hd.name ⋆ _) m) fun _ => cell64_mem_base

private theorem reg_step_t {a : BitVec 64} {n n2 : Nat} (P : Mem 64 → Prop) {Q : Mem 64 → Prop}
    {m : Mem 64} (h : (region a n ⋆ (P ⋆ Q)) m)
    (hP : ∀ m1, P m1 → region (a + BitVec.ofNat 64 n) n2 m1)
    (hfit : n + n2 ≤ 2 ^ 64) : (region a (n + n2) ⋆ Q) m := by
  have h1 : (P ⋆ (region a n ⋆ Q)) m := by fperm h
  have h2 := sep_mono hP h1
  have h3 : ((region a n ⋆ region (a + BitVec.ofNat 64 n) n2) ⋆ Q) m := by fperm h2
  rwa [region_merge_eq rfl hfit] at h3

private theorem lkExprMapSlot_to_region24_t {q : BitVec 64} {s : LkExprMapSlot} {m : Mem 64}
    (h : s.atPtr q m) : region q 24 m := by
  unfold LkExprMapSlot.atPtr at h
  have h0 : (region q 8 ⋆ (cell64 (q + 8#64) s.val ⋆
      (cell (t := i32) (q + 16#64) s.kh ⋆ cell (t := i32) (q + 20#64) s.st))) m :=
    by fperm (sep_mono (P := cell64 q s.key) (fun _ hx => cell_to_region (b := 8) hx) (by fperm h))
  have h1 := reg_step_t (cell64 (q + 8#64) s.val) (n := 8) (n2 := 8) h0
    (fun _ hx => cell_to_region (b := 8) hx) (by decide)
  have h2 := reg_step_t (cell (t := i32) (q + 16#64) s.kh) (n := 16) (n2 := 4) (by fperm h1)
    (fun _ hx => cell_to_region (b := 4) hx) (by decide)
  have h3 := reg_step_t (cell (t := i32) (q + 20#64) s.st) (n := 20) (n2 := 4)
    (by rw [← sep_emp (p := cell (t := i32) (q + 20#64) s.st)]; fperm h2)
    (fun _ hx => cell_to_region (b := 4) hx) (by decide)
  rwa [sep_emp] at h3

private theorem lkExprPsetSlot_to_region32_t {q : BitVec 64} {s : LkExprPsetSlot} {m : Mem 64}
    (h : s.atPtr q m) : region q 32 m := by
  unfold LkExprPsetSlot.atPtr at h
  have h0 : (region q 8 ⋆ (cell64 (q + 8#64) s.b ⋆
      (cell (t := i32) (q + 16#64) s.ha ⋆ cell (t := i32) (q + 20#64) s.hb ⋆
        cell64 (q + 24#64) s.st))) m :=
    by fperm (sep_mono (P := cell64 q s.a) (fun _ hx => cell_to_region (b := 8) hx) (by fperm h))
  have h1 := reg_step_t (cell64 (q + 8#64) s.b) (n := 8) (n2 := 8) h0
    (fun _ hx => cell_to_region (b := 8) hx) (by decide)
  have h2 := reg_step_t (cell (t := i32) (q + 16#64) s.ha) (n := 16) (n2 := 4) (by fperm h1)
    (fun _ hx => cell_to_region (b := 4) hx) (by decide)
  have h3 := reg_step_t (cell (t := i32) (q + 20#64) s.hb) (n := 20) (n2 := 4) (by fperm h2)
    (fun _ hx => cell_to_region (b := 4) hx) (by decide)
  have h4 := reg_step_t (cell64 (q + 24#64) s.st) (n := 24) (n2 := 8)
    (by rw [← sep_emp (p := cell64 (q + 24#64) s.st)]; fperm h3)
    (fun _ hx => cell_to_region (b := 8) hx) (by decide)
  rwa [sep_emp] at h4

private theorem lkExprMapSlotsMem_to_region_t {base : BitVec 64} :
    ∀ (xs : List LkExprMapSlot) {m : Mem 64},
      xs.length * 24 ≤ 2 ^ 64 → lkExprMapSlotsMem base xs m → region base (xs.length * 24) m
  | [], _, _, h => by simpa [lkExprMapSlotsMem, region_zero] using h
  | x :: xs, m, hfit, h => by
    simp only [lkExprMapSlotsMem, List.length_cons] at h hfit ⊢
    have h1 := sep_mono (fun _ hx => lkExprMapSlot_to_region24_t hx) h
    have h2 := sep_mono_r (fun _ hxs => lkExprMapSlotsMem_to_region_t xs (by omega) hxs) h1
    have hmg := region_merge_eq (a := base) (n1 := 24) (n2 := xs.length * 24)
      (n := (xs.length + 1) * 24) (by omega) hfit
    rwa [← hmg]

private theorem lkExprPsetSlotsMem_to_region_t {base : BitVec 64} :
    ∀ (xs : List LkExprPsetSlot) {m : Mem 64},
      xs.length * 32 ≤ 2 ^ 64 → lkExprPsetSlotsMem base xs m → region base (xs.length * 32) m
  | [], _, _, h => by simpa [lkExprPsetSlotsMem, region_zero] using h
  | x :: xs, m, hfit, h => by
    simp only [lkExprPsetSlotsMem, List.length_cons] at h hfit ⊢
    have h1 := sep_mono (fun _ hx => lkExprPsetSlot_to_region32_t hx) h
    have h2 := sep_mono_r (fun _ hxs => lkExprPsetSlotsMem_to_region_t xs (by omega) hxs) h1
    have hmg := region_merge_eq (a := base) (n1 := 32) (n2 := xs.length * 32)
      (n := (xs.length + 1) * 32) (by omega) hfit
    rwa [← hmg]

private theorem allocCap_pos_t (n : Nat) : 0 < allocCap n := by
  unfold allocCap
  by_cases h : n ≤ 2048
  · rw [ite_eq_left h]
    generalize slabSizeToClass n = c
    unfold slabStride; split <;> decide
  · rw [ite_eq_right h, Nat.shiftLeft_eq]
    have hp : 0 < 2 ^ natPagesToOrder ((n + 4095) / 4096) := Nat.pow_pos (by decide)
    have hpg : 0 < LeanQbe.T.Std.Alloc.Spec.pageSize := by decide
    exact Nat.mul_pos (by omega) hpg

private theorem bv64_mul_eq_t (i : BitVec 64) (c : Nat) (hc : c < 2 ^ 64)
    (hfit : i.toNat * c < 2 ^ 64) : i * BitVec.ofNat 64 c = BitVec.ofNat 64 (i.toNat * c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt hfit]

private theorem lkDecDisjSpec_mono_t : SpecMono lkDecDisjSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨H, raw, F, hm, hbr⟩ hi
  refine ⟨H, raw, F, hm, ?_⟩
  rcases hbr with ⟨hc, hk⟩ | ⟨eo, st, postH, hH, hlr, hwd, hk⟩
  · exact Or.inl ⟨hc, fun m' hm' => hi _ _ (hk m' hm')⟩
  · exact Or.inr ⟨eo, st, postH, hH, hlr, hwd, fun H' m' hp hm' => hi _ _ (hk H' m' hp hm')⟩

/-! ## 1. Owned-Cache + Owned/Shared-`ngPfx` `SfTcStateDesc` (`[P0-R2-1]`) -/

public section

/-- Occupied `(key, val)` pointers in an `LkExprMap` slot array in `lk_expr_map_clear` order. -/
@[expose] def sfExprMapSlotsPtrs : List LkExprMapSlot → List (BitVec 64)
  | [] => []
  | s :: rest => if s.st = 1#32 then s.key :: s.val :: sfExprMapSlotsPtrs rest
                 else sfExprMapSlotsPtrs rest

/-- Occupied `(a, b)` pointers in an `LkExprPairSet` slot array in exact `lk_expr_pset_clear` order.
-/
@[expose] def sfExprPsetSlotsPtrs : List LkExprPsetSlot → List (BitVec 64)
  | [] => []
  | s :: rest => if s.st = 1#64 then s.a :: s.b :: sfExprPsetSlotsPtrs rest
                 else sfExprPsetSlotsPtrs rest

/-- Arbitrary (empty OR populated!) state descriptor for one owned `LkExprMap` cache in
`SfZoneCore`. -/
structure SfExprMapDesc where
  es      : BitVec 64
  cap     : BitVec 64
  len     : BitVec 64
  slots   : List LkExprMapSlot
  allocSz : Nat := 0

@[expose] def SfExprMapDesc.empty : SfExprMapDesc :=
  { es := 0#64, cap := 0#64, len := 0#64, slots := [], allocSz := 0 }

@[expose] def SfExprMapDesc.ptrs (d : SfExprMapDesc) : List (BitVec 64) :=
  sfExprMapSlotsPtrs d.slots

/-- Spatial footprint of one owned `LkExprMap` cache at `mp`: owns `lkExprMapMem` AND (whenever
`d.es ≠ 0#64`) owns its full `d.allocSz` slot+slack buffer INSIDE `mSt` (`raw`-tracked),
guaranteeing `d.es` can NEVER alias any separated frame `P`! -/
@[expose] def SfExprMapDesc.mem (d : SfExprMapDesc) (mp : BitVec 64) (raw : RawMap) :
    Mem 64 → Prop :=
  if d.es = 0#64 then
    fun m => d.slots = [] ∧ lkExprMapMem mp 0#64 d.cap d.len m
  else
    fun m =>
      d.slots.length = d.cap.toNat ∧ d.cap.toNat * 24 < 2 ^ 64 ∧
      d.cap.toNat * 24 ≤ d.allocSz ∧ 16 ≤ d.allocSz ∧ d.allocSz ≤ 2 ^ 64 ∧
      raw d.es = some d.allocSz ∧
      (lkExprMapMem mp d.es d.cap d.len ⋆ lkExprMapSlotsMem d.es d.slots ⋆
       region (d.es + BitVec.ofNat 64 (d.cap.toNat * 24)) (d.allocSz - d.cap.toNat * 24)) m

theorem SfExprMapDesc.empty_mem (raw : RawMap) {mp : BitVec 64} {m : Mem 64}
    (hm : lkExprMapMem mp 0#64 0#64 0#64 m) : SfExprMapDesc.empty.mem mp raw m := by
  unfold SfExprMapDesc.mem SfExprMapDesc.empty; simp only [↓reduceIte]; exact ⟨trivial, hm⟩

theorem SfExprMapDesc.preserve_raw {d : SfExprMapDesc} {mp : BitVec 64} {raw raw' : RawMap}
    {m : Mem 64} (hraw : d.es ≠ 0#64 → raw' d.es = raw d.es) (hm : d.mem mp raw m) :
    d.mem mp raw' m := by
  unfold SfExprMapDesc.mem at hm ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm ⊢; exact hm
  · rw [ite_eq_right hes] at hm ⊢
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1,
      (hraw hes).trans hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩

theorem SfExprMapDesc.es_mem_of_ne {d : SfExprMapDesc} {mp : BitVec 64} {raw : RawMap}
    {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem mp raw m) : d.es ∈ m := by
  unfold SfExprMapDesc.mem at hm; rw [ite_eq_right hne] at hm
  rcases hm with ⟨hsl, hfit, hle, h16, hcap, _, hsp⟩
  have hreg : (region d.es d.allocSz ⋆ lkExprMapMem mp d.es d.cap d.len) m := by
    have t1 : (lkExprMapSlotsMem d.es d.slots ⋆
        (region (d.es + BitVec.ofNat 64 (d.cap.toNat * 24)) (d.allocSz - d.cap.toNat * 24) ⋆
         lkExprMapMem mp d.es d.cap d.len)) m := by fperm hsp
    have t2 := sep_mono (P' := region d.es (d.cap.toNat * 24))
      (fun _ hs => hsl ▸ lkExprMapSlotsMem_to_region_t d.slots (by omega) hs) t1
    have t3 : ((region d.es (d.cap.toNat * 24) ⋆
        region (d.es + BitVec.ofNat 64 (d.cap.toNat * 24)) (d.allocSz - d.cap.toNat * 24)) ⋆
        lkExprMapMem mp d.es d.cap d.len) m := by fperm t2
    rwa [region_merge_eq (by omega) hcap] at t3
  exact sep_mem_of_left hreg fun _ => region_mem_base (by omega)

/-- Arbitrary (empty OR populated!) state descriptor for one owned `LkExprPairSet` cache in
`SfZoneCore`. -/
structure SfExprPsetDesc where
  es      : BitVec 64
  cap     : BitVec 64
  len     : BitVec 64
  slots   : List LkExprPsetSlot
  allocSz : Nat := 0

@[expose] def SfExprPsetDesc.empty : SfExprPsetDesc :=
  { es := 0#64, cap := 0#64, len := 0#64, slots := [], allocSz := 0 }

@[expose] def SfExprPsetDesc.ptrs (d : SfExprPsetDesc) : List (BitVec 64) :=
  sfExprPsetSlotsPtrs d.slots

@[expose] def SfExprPsetDesc.mem (d : SfExprPsetDesc) (sp : BitVec 64) (raw : RawMap) :
    Mem 64 → Prop :=
  if d.es = 0#64 then
    fun m => d.slots = [] ∧ lkExprPsetMem sp 0#64 d.cap d.len m
  else
    fun m =>
      d.slots.length = d.cap.toNat ∧ d.cap.toNat * 32 < 2 ^ 64 ∧
      d.cap.toNat * 32 ≤ d.allocSz ∧ 16 ≤ d.allocSz ∧ d.allocSz ≤ 2 ^ 64 ∧
      raw d.es = some d.allocSz ∧
      (lkExprPsetMem sp d.es d.cap d.len ⋆ lkExprPsetSlotsMem d.es d.slots ⋆
       region (d.es + BitVec.ofNat 64 (d.cap.toNat * 32)) (d.allocSz - d.cap.toNat * 32)) m

theorem SfExprPsetDesc.empty_mem (raw : RawMap) {sp : BitVec 64} {m : Mem 64}
    (hm : lkExprPsetMem sp 0#64 0#64 0#64 m) : SfExprPsetDesc.empty.mem sp raw m := by
  unfold SfExprPsetDesc.mem SfExprPsetDesc.empty; simp only [↓reduceIte]; exact ⟨trivial, hm⟩

theorem SfExprPsetDesc.preserve_raw {d : SfExprPsetDesc} {sp : BitVec 64} {raw raw' : RawMap}
    {m : Mem 64} (hraw : d.es ≠ 0#64 → raw' d.es = raw d.es) (hm : d.mem sp raw m) :
    d.mem sp raw' m := by
  unfold SfExprPsetDesc.mem at hm ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm ⊢; exact hm
  · rw [ite_eq_right hes] at hm ⊢
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1,
      (hraw hes).trans hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩

theorem SfExprPsetDesc.es_mem_of_ne {d : SfExprPsetDesc} {sp : BitVec 64} {raw : RawMap}
    {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem sp raw m) : d.es ∈ m := by
  unfold SfExprPsetDesc.mem at hm; rw [ite_eq_right hne] at hm
  rcases hm with ⟨hsl, hfit, hle, h16, hcap, _, hsp⟩
  have hreg : (region d.es d.allocSz ⋆ lkExprPsetMem sp d.es d.cap d.len) m := by
    have t1 : (lkExprPsetSlotsMem d.es d.slots ⋆
        (region (d.es + BitVec.ofNat 64 (d.cap.toNat * 32)) (d.allocSz - d.cap.toNat * 32) ⋆
         lkExprPsetMem sp d.es d.cap d.len)) m := by fperm hsp
    have t2 := sep_mono (P' := region d.es (d.cap.toNat * 32))
      (fun _ hs => hsl ▸ lkExprPsetSlotsMem_to_region_t d.slots (by omega) hs) t1
    have t3 : ((region d.es (d.cap.toNat * 32) ⋆
        region (d.es + BitVec.ofNat 64 (d.cap.toNat * 32)) (d.allocSz - d.cap.toNat * 32)) ⋆
        lkExprPsetMem sp d.es d.cap d.len) m := by fperm t2
    rwa [region_merge_eq (by omega) hcap] at t3
  exact sep_mem_of_left hreg fun _ => region_mem_base (by omega)

/-- Full mutable state descriptor of an owned `LkTcState` (`ngen` + 5 `LkExprMap`s + 2
`LkExprPairSet`s + `envVer`): allows arbitrarily populated caches AND shared or privately owned
`ngPfx`! -/
structure SfTcStateDesc where
  ngPfx  : BitVec 64
  ngIdx  : BitVec 64
  c0     : SfExprMapDesc
  c1     : SfExprMapDesc
  c2     : SfExprMapDesc
  c3     : SfExprMapDesc
  c4     : SfExprMapDesc
  s0     : SfExprPsetDesc
  s1     : SfExprPsetDesc
  envVer : BitVec 64

@[expose] def SfTcStateDesc.empty (ngPfx envVer : BitVec 64) : SfTcStateDesc :=
  { ngPfx := ngPfx, ngIdx := 0#64
  , c0 := .empty, c1 := .empty, c2 := .empty, c3 := .empty, c4 := .empty
  , s0 := .empty, s1 := .empty, envVer := envVer }

@[expose] def SfTcStateDesc.ptrs (d : SfTcStateDesc) : List (BitVec 64) :=
  d.ngPfx ::
    (d.c0.ptrs ++ d.c1.ptrs ++ d.c2.ptrs ++ d.c3.ptrs ++ d.c4.ptrs ++ d.s0.ptrs ++ d.s1.ptrs)

@[expose] def SfTcStateDesc.mem (d : SfTcStateDesc) (stRaw rt pool envPtr : BitVec 64)
    (raw : RawMap) : Mem 64 → Prop :=
  cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
  lkNameGenMem (stRaw + 24#64) d.ngPfx d.ngIdx ⋆
  d.c0.mem (stRaw + 40#64) raw ⋆ d.c1.mem (stRaw + 64#64) raw ⋆
  d.c2.mem (stRaw + 88#64) raw ⋆ d.c3.mem (stRaw + 112#64) raw ⋆
  d.c4.mem (stRaw + 136#64) raw ⋆ d.s0.mem (stRaw + 160#64) raw ⋆
  d.s1.mem (stRaw + 184#64) raw ⋆ cell64 (stRaw + 208#64) d.envVer

theorem SfTcStateDesc.header {d : SfTcStateDesc} {stRaw rt pool envPtr : BitVec 64}
    {raw : RawMap} {m : Mem 64} (hm : d.mem stRaw rt pool envPtr raw m) :
    ∃ R : Mem 64 → Prop,
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m := by
  unfold SfTcStateDesc.mem at hm; exact ⟨_, by fperm hm⟩

theorem SfTcStateDesc.base_mem {d : SfTcStateDesc} {stRaw rt pool envPtr : BitVec 64}
    {raw : RawMap} {m : Mem 64} (hm : d.mem stRaw rt pool envPtr raw m) : stRaw ∈ m := by
  obtain ⟨R, hR⟩ := d.header hm
  exact sep_mem_of_left (by fperm hR : (cell64 stRaw rt ⋆ _) m) fun _ => cell64_mem_base

theorem SfTcStateDesc.empty_of_emptyHdr (raw : RawMap) {stRaw rt pool envPtr ngPfx : BitVec 64}
    {m : Mem 64} (h : sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx m) :
    ∃ ev : BitVec 64, (SfTcStateDesc.empty ngPfx ev).mem stRaw rt pool envPtr raw m := by
  rcases h with ⟨ev, hm⟩; refine ⟨ev, ?_⟩
  unfold lkTcStateMem at hm; unfold SfTcStateDesc.mem SfTcStateDesc.empty
  have h0 := sep_mono (P := lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64)
    (fun _ hx => SfExprMapDesc.empty_mem raw hx) (by fperm hm)
  have h1 := sep_mono (P := lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64)
    (fun _ hx => SfExprMapDesc.empty_mem raw hx) (by fperm h0)
  have h2 := sep_mono (P := lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64)
    (fun _ hx => SfExprMapDesc.empty_mem raw hx) (by fperm h1)
  have h3 := sep_mono (P := lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64)
    (fun _ hx => SfExprMapDesc.empty_mem raw hx) (by fperm h2)
  have h4 := sep_mono (P := lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64)
    (fun _ hx => SfExprMapDesc.empty_mem raw hx) (by fperm h3)
  have h5 := sep_mono (P := lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64)
    (fun _ hx => SfExprPsetDesc.empty_mem raw hx) (by fperm h4)
  have h6 := sep_mono (P := lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64)
    (fun _ hx => SfExprPsetDesc.empty_mem raw hx) (by fperm h5)
  fperm h6

/-- Owned-cache existential `LkTcState` spatial footprint at `stRaw` (`[P0-R2-1]`): owns the
216-byte struct AND all 7 allocated cache buffers inside `mSt` (strictly disjoint from any separated
frame!), allowing arbitrarily populated caches AND shared or owned `ngPfx`! -/
@[expose] def SfTcStateOwnedZoneMem (stRaw rt pool envPtr : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ (d : SfTcStateDesc) (raw : RawMap), d.mem stRaw rt pool envPtr raw m

theorem sfTcStateOwnedZoneMem_header {stRaw rt pool envPtr : BitVec 64} {m : Mem 64}
    (h : SfTcStateOwnedZoneMem stRaw rt pool envPtr m) :
    ∃ R : Mem 64 → Prop,
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m :=
  let ⟨d, _, hm⟩ := h; d.header hm

theorem sfTcStateOwnedZoneMem_base {stRaw rt pool envPtr : BitVec 64} {m : Mem 64}
    (h : SfTcStateOwnedZoneMem stRaw rt pool envPtr m) : stRaw ∈ m :=
  let ⟨d, _, hm⟩ := h; d.base_mem hm

/-- Bridge from `SF-E2b`'s `LkDecodeTcStateData.mem` (populated caches allowed!) directly to
`SfTcStateOwnedZoneMem` (`0` hyps!). -/
theorem lkDecodeTcStateData_to_ownedZoneMem {d : LkDecodeTcStateData} {st : DecodeSt}
    {stRaw rt pool envPtr : BitVec 64} {m : Mem 64}
    (hm : d.mem st stRaw rt pool envPtr m) :
    SfTcStateOwnedZoneMem stRaw rt pool envPtr m := by
  have hMap : ∀ (dm : LkDecodeExprMapData) (mp : BitVec 64) {mx : Mem 64},
      dm.mem st mp mx →
      ({ es := dm.es, cap := dm.cap, len := dm.len, slots := dm.slots
       , allocSz := dm.tokEs.getD 0 } : SfExprMapDesc).mem mp st.2 mx := by
    intro dm mp mx hmx
    unfold LkDecodeExprMapData.mem at hmx; unfold SfExprMapDesc.mem
    by_cases hes : dm.es = 0#64
    · rw [ite_eq_left hes] at hmx ⊢; exact ⟨hmx.1, hmx.2.2⟩
    · rw [ite_eq_right hes] at hmx ⊢
      cases htok : dm.tokEs with
      | none => rw [htok] at hmx; exact False.elim hmx
      | some allocSz =>
        rw [htok] at hmx
        rcases hmx with ⟨hsl, hfit, ⟨hraw, _, hle, h16, hlt⟩, hsp⟩
        exact ⟨hsl, hfit, hle, h16, by dsimp only [Option.getD]; omega, hraw, hsp⟩
  have hSet : ∀ (ds : LkDecodeExprPsetData) (sp : BitVec 64) {mx : Mem 64},
      ds.mem st sp mx →
      ({ es := ds.es, cap := ds.cap, len := ds.len, slots := ds.slots
       , allocSz := ds.tokEs.getD 0 } : SfExprPsetDesc).mem sp st.2 mx := by
    intro ds sp mx hmx
    unfold LkDecodeExprPsetData.mem at hmx; unfold SfExprPsetDesc.mem
    by_cases hes : ds.es = 0#64
    · rw [ite_eq_left hes] at hmx ⊢; exact ⟨hmx.1, hmx.2.2⟩
    · rw [ite_eq_right hes] at hmx ⊢
      cases htok : ds.tokEs with
      | none => rw [htok] at hmx; exact False.elim hmx
      | some allocSz =>
        rw [htok] at hmx
        rcases hmx with ⟨hsl, hfit, ⟨hraw, _, hle, h16, hlt⟩, hsp⟩
        exact ⟨hsl, hfit, hle, h16, by dsimp only [Option.getD]; omega, hraw, hsp⟩
  let d' : SfTcStateDesc :=
    { ngPfx := d.ngPfx, ngIdx := d.ngIdx
    , c0 := ⟨d.c0.es, d.c0.cap, d.c0.len, d.c0.slots, d.c0.tokEs.getD 0⟩
    , c1 := ⟨d.c1.es, d.c1.cap, d.c1.len, d.c1.slots, d.c1.tokEs.getD 0⟩
    , c2 := ⟨d.c2.es, d.c2.cap, d.c2.len, d.c2.slots, d.c2.tokEs.getD 0⟩
    , c3 := ⟨d.c3.es, d.c3.cap, d.c3.len, d.c3.slots, d.c3.tokEs.getD 0⟩
    , c4 := ⟨d.c4.es, d.c4.cap, d.c4.len, d.c4.slots, d.c4.tokEs.getD 0⟩
    , s0 := ⟨d.s0.es, d.s0.cap, d.s0.len, d.s0.slots, d.s0.tokEs.getD 0⟩
    , s1 := ⟨d.s1.es, d.s1.cap, d.s1.len, d.s1.slots, d.s1.tokEs.getD 0⟩
    , envVer := d.envVer }
  refine ⟨d', st.2, ?_⟩
  unfold LkDecodeTcStateData.mem at hm; unfold SfTcStateDesc.mem
  have h0 := sep_mono (fun _ => hMap d.c0 (stRaw + 40#64)) (by fperm hm)
  have h1 := sep_mono (fun _ => hMap d.c1 (stRaw + 64#64)) (by fperm h0)
  have h2 := sep_mono (fun _ => hMap d.c2 (stRaw + 88#64)) (by fperm h1)
  have h3 := sep_mono (fun _ => hMap d.c3 (stRaw + 112#64)) (by fperm h2)
  have h4 := sep_mono (fun _ => hMap d.c4 (stRaw + 136#64)) (by fperm h3)
  have h5 := sep_mono (fun _ => hSet d.s0 (stRaw + 160#64)) (by fperm h4)
  have h6 := sep_mono (fun _ => hSet d.s1 (stRaw + 184#64)) (by fperm h5)
  dsimp only [d']; fperm h6

/-- Convert `SfTcPrivOwnedIn` (null/scalar, shared `rc ≥ 2`, or fresh `rc = 1` `"_kernel_fresh"`)
into `OwnedDropChainZone S_prot H [ngPfx]` (the empty-cache base case of `SfTcStateDesc.ptrs`). -/
theorem sfTcPrivOwnedIn_to_dropChain {H : LkHeapMap} {S_prot : BitVec 64 → Prop} {ngPfx : BitVec 64}
    {rt : BitVec 64} {raw : RawMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hCore : (SfZoneCore rt H raw ⋆ F) m) (hPriv : SfTcPrivOwnedIn H S_prot ngPfx) :
    OwnedDropChainZone S_prot H [ngPfx] := by
  rcases hPriv with hSc | ⟨nmObj, hNm, hNl⟩ |
    ⟨s, nmObj, sObj, sc, sz, cap, ulen, bs,
      hNe, hNotNm, hNotS, hNm, hS, hRcNm, hPayNm, hRcS, hPayS⟩
  · exact .scalar hSc .nil
  · exact .nonLast hNm hNl .nil
  · have hLastNm : lkRcIsLastRef nmObj.hdr.rc = true := by rw [hRcNm]; decide
    have hLastS : lkRcIsLastRef sObj.hdr.rc = true := by rw [hRcS]; decide
    obtain ⟨w, _⟩ := lkDecodeZone_unpack_t hCore
    have hwfS := w.objWf s sObj (Or.inl hS)
    let D : BitVec 64 → Prop := fun q => q = ngPfx ∨ q = s
    let B : BitVec 64 → Prop := fun _ => False
    have hDag : TempDagWf H D B (fun _ => ngPfx) :=
      { disj := fun _ _ h => h
        closed := fun x o hx ho c hc hc0 hns => by
          rcases hx with rfl | rfl
          · rw [hNm] at ho; injection ho with he; subst he
            rw [hPayNm] at hc; dsimp only [LkObjPayload.children] at hc
            rcases List.mem_cons.mp hc with rfl | hc1
            · exact absurd (by decide : isTaggedScalar 1#64 = true) (by simp [hns])
            · rcases List.mem_singleton.mp hc1 with rfl; exact Or.inl (Or.inr rfl)
          · rw [hS] at ho; injection ho with he; subst he
            rw [hPayS] at hc; cases hc
        b_not_last := fun _ h => False.elim h
        b_unique_parent := fun _ _ _ h => False.elim h
        b_count_le_one := fun _ _ h => False.elim h }
    let PostH : LkHeapMap → Prop := fun H' =>
      H' = (H.erase ngPfx).erase s ∨
      H' = (H.erase ngPfx).insert s { sObj with hdr := { sObj.hdr with rc := lkRcStuckSt } }
    have hWd : LkWorklistDropOomSafe LkPersistMap.empty PostH 1 ngPfx nmObj (H.erase ngPfx)
        [] LkHeapMap.empty := by
      unfold LkWorklistDropOomSafe
      rw [hPayNm]; dsimp only [LkObjPayload.children, LkDecChildrenOomPost, LkDecChildOomPost]
      rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]
      rw [ite_eq_right (by rintro (rfl | hs); exact hwfS.1 rfl; rw [hs] at hwfS; cases hwfS.2.1)]
      simp only [LkPersistMap.empty, show (H.erase ngPfx) s = some sObj by
        simp [LkHeapMap.erase, Ne.symm hNe, hS], hLastS, ↓reduceIte]
      refine ⟨Or.inr ⟨[], s, sObj, rfl, by simp [LkHeapMap.insert], ?_⟩,
        Or.inl ⟨trivial, trivial, Or.inr rfl⟩⟩
      unfold LkWorklistDropOomSafe
      rw [hPayS]; dsimp only [LkObjPayload.children, LkDecChildrenOomPost]
      refine ⟨rfl, ?_, Or.inl rfl⟩
      funext q; simp [LkHeapMap.erase, LkHeapMap.insert, LkHeapMap.empty]
    exact .freeTemp hNm hLastNm (Or.inl rfl)
      (fun x hx => hx.elim (fun h => h ▸ hNotNm) (fun h => h ▸ hNotS))
      hDag hWd (fun _ _ => .nil)

/-! ## 2. `OwnedDropChainZone` Steppers (`lkDecDisjSpec` & `sfDecRealSpec`) -/

theorem lkDecDisj_dropOne {rt p : BitVec 64} {rest : List (BitVec 64)}
    {H : LkHeapMap} {raw : RawMap} {S_prot : BitVec 64 → Prop} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]}
    (hCore : (SfZoneCore rt H raw ⋆ F) m)
    (hOwn : OwnedDropChainZone S_prot H (p :: rest))
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn S_prot H H' → OwnedDropChainZone S_prot H' rest →
      (SfZoneCore rt H' raw ⋆ F) m' → Q (rc, ()) m') :
    lkDecDisjSpec (rt, p, ()) m Q (fun _ _ _ _ => False) := by
  cases hOwn with
  | scalar hSc hRest =>
    refine ⟨H, raw, F, hCore, Or.inl ⟨hSc.elim Or.inl (Or.inr ∘ Or.inl), fun m' hm' => ?_⟩⟩
    have hEq : H.decSharedAt p = H := by
      obtain ⟨w, _⟩ := lkDecodeZone_unpack_t hCore
      unfold LkHeapMap.decSharedAt
      cases hp : H p with
      | none => rfl
      | some o =>
        have hw := w.objWf p o (Or.inl hp)
        rcases hSc with rfl | hs
        · exact absurd rfl hw.1
        · rw [hs] at hw; cases hw.2.1
    rw [hEq] at hm'
    exact hQ 0#32 H m' (LkHeapLeOn.refl S_prot H) hRest hm'
  | @nonLast _ _ obj _ hP hNl hRest =>
    refine ⟨H, raw, F, hCore, Or.inl ⟨Or.inr (Or.inr ⟨obj, hP, hNl⟩), fun m' hm' => ?_⟩⟩
    have hEqD : H.decSharedAt p = H.insert p { obj with hdr := lkDecRc1 obj.hdr } := by
      unfold LkHeapMap.decSharedAt; rw [hP]
    have hLe : LkHeapLeOn S_prot H (H.decSharedAt p) := fun q o _ hq => by
      unfold LkHeapMap.decSharedAt; rw [hP]
      by_cases hqp : q = p
      · subst hqp; rw [hP] at hq; injection hq with he; subst he
        refine ⟨{ obj with hdr := lkDecRc1 obj.hdr }, by simp [LkHeapMap.insert], rfl, ?_⟩
        unfold lkDecRc1; split
        · exact ⟨rfl, rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl, rfl⟩
      · exact ⟨o, by simp [LkHeapMap.insert, hqp, hq], rfl, rfl, rfl, rfl⟩
    exact hQ 0#32 _ m' hLe (hEqD.symm ▸ hRest) hm'
  | @freeTemp _ _ obj steps PostH D B parent _ hP hLast hD hDisj hDag hWd hRest =>
    refine ⟨H, raw, F, hCore, Or.inr ⟨obj, steps, _, hP, hLast,
      lkWorklistDropOomSafe_tempDagPost hP hD hDag hWd, fun H' m' hp hm' => ?_⟩⟩
    exact hQ 1#32 H' m' (tempDagPost_lkHeapLeOn hDisj hp.2) (hRest H' hp.2) hm'

private theorem qCps_to_spec_t {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {K : Post b} (h : Env.QuotProofs.lkCps S xs K m) : S xs m K (fun _ _ _ _ => False) := h

private theorem spec_to_qCps_t {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {K : Post b} (h : S xs m K (fun _ _ _ _ => False)) : Env.QuotProofs.lkCps S xs K m := h

private theorem tCps_to_spec_t {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {K : Post b} (h : TypeChecker.EngineWpState.lkCps S xs K m) :
    S xs m K (fun _ _ _ _ => False) := h

private theorem spec_to_tCps_t {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {K : Post b} (h : S xs m K (fun _ _ _ _ => False)) :
    TypeChecker.EngineWpState.lkCps S xs K m := h

public theorem sfZoneCore_dec_dropChain (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt : BitVec 64} {S_prot : BitVec 64 → Prop} {raw : RawMap} {F : Mem 64 → Prop}
    (os : List (BitVec 64)) :
    ∀ {H : LkHeapMap} {m : Mem 64} {Q : Post []},
      (SfZoneCore rt H raw ⋆ F) m → OwnedDropChainZone S_prot H os →
      sfDecListReal rt os Q m →
      sfDecListReal rt os (fun () m' => Q () m' ∧
        ∃ H' : LkHeapMap, LkHeapLeOn S_prot H H' ∧ (SfZoneCore rt H' raw ⋆ F) m') m := by
  induction os with
  | nil =>
    intro H m Q hCore _ hSpec; exact ⟨hSpec, H, LkHeapLeOn.refl S_prot H, hCore⟩
  | cons p rest ih =>
    intro H m Q hCore hOwn hSpec
    dsimp only [sfDecListReal] at hSpec ⊢
    have hSpec' := qCps_to_spec_t (S := sfDecRealSpec) hSpec
    have hStep := sfDecRealSpec_conj
      (Q₁ := fun _ m1 => sfDecListReal rt rest Q m1)
      (Q₂ := fun _ m1 => ∃ H1 : LkHeapMap, LkHeapLeOn S_prot H H1 ∧
        OwnedDropChainZone S_prot H1 rest ∧ (SfZoneCore rt H1 raw ⋆ F) m1)
      hSpec'
      (lkDecDisjSpec_le_sfDecReal hnd (rt, p, ()) m _ (fun _ _ _ _ => False)
        (lkDecDisj_dropOne hCore hOwn fun _ H1 _ hLe hR hm1 => ⟨H1, hLe, hR, hm1⟩))
    exact spec_to_qCps_t (S := sfDecRealSpec)
      (sfDecRealSpec_mono (rt, p, ()) m _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hStep
        fun _ m1 ⟨h1, H1, hLe1, hRest1, hCore1⟩ =>
          sfDecListReal_mono rt rest (ih hCore1 hRest1 h1)
            fun m2 ⟨hq2, H2, hLe2, hCore2⟩ => ⟨hq2, H2, hLe1.trans hLe2, hCore2⟩)

/-! ## 3. Real Compiled-C0 `lkDecDisjSpec` Cache Destroy in `sfL1WpEnv` -/

end

private def lkExprMapClearDisjLoop (rt es : BitVec 64) :
    Nat → List LkExprMapSlot → (Mem 64 → Prop) → Mem 64 → Prop
  | _, [], K, m => K m
  | i, s :: rest, K, m =>
    (∃ R, (s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ R) m) ∧
    if s.st = 1#32 then
      lkCps lkDecDisjSpec (rt, s.key, ()) (fun _ m1 =>
        (∃ R1, (s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ R1) m1) ∧
        lkCps lkDecDisjSpec (rt, s.val, ()) (fun _ m2 =>
          ∃ R2, (s.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ R2) m2 ∧
            ∀ m3, (LkExprMapSlot.empty.atPtr (es + BitVec.ofNat 64 (i * 24)) ⋆ R2) m3 →
              lkExprMapClearDisjLoop rt es (i + 1) rest K m3) m1) m
    else lkExprMapClearDisjLoop rt es (i + 1) rest K m

private def lkExprMapClearDisjSpec : Spec [i64, i64] [] :=
  fun (rt, mp, ()) m Q _ =>
    ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
      (lkExprMapMem mp es cap len ⋆ R) m ∧
      if es = 0#64 then ∀ m', (lkExprMapMem mp 0#64 cap 0#64 ⋆ R) m' → Q () m'
      else ∃ slots : List LkExprMapSlot,
        slots.length = cap.toNat ∧ cap.toNat * 24 < 2 ^ 64 ∧
        lkExprMapClearDisjLoop rt es 0 slots (fun m1 =>
          ∃ (oldLen : BitVec 64) (R1 : Mem 64 → Prop),
            (cell64 (mp + 16#64) oldLen ⋆ R1) m1 ∧
            ∀ m2, (cell64 (mp + 16#64) 0#64 ⋆ R1) m2 → Q () m2) m

private def lkExprMapDestroyDisjSpec : Spec [i64, i64] [] :=
  fun (rt, mp, ()) m Q _ =>
    lkCps lkExprMapClearDisjSpec (rt, mp, ()) (fun () m1 =>
      ∃ (es cap len : BitVec 64) (R1 : Mem 64 → Prop),
        (lkExprMapMem mp es cap len ⋆ R1) m1 ∧
        if es = 0#64 then ∀ m2, (lkExprMapMem mp 0#64 0#64 0#64 ⋆ R1) m2 → Q () m2
        else lkCps c0MheapFreeSpec (rt, es, ()) (fun () m2 =>
          ∃ (e2 c2 l2 : BitVec 64) (R2 : Mem 64 → Prop),
            (lkExprMapMem mp e2 c2 l2 ⋆ R2) m2 ∧
            ∀ m3, (lkExprMapMem mp 0#64 0#64 0#64 ⋆ R2) m3 → Q () m3) m1) m

private def lkExprPsetClearDisjLoop (rt es : BitVec 64) :
    Nat → List LkExprPsetSlot → (Mem 64 → Prop) → Mem 64 → Prop
  | _, [], K, m => K m
  | i, s :: rest, K, m =>
    (∃ R, (s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ R) m) ∧
    if s.st = 1#64 then
      lkCps lkDecDisjSpec (rt, s.a, ()) (fun _ m1 =>
        (∃ R1, (s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ R1) m1) ∧
        lkCps lkDecDisjSpec (rt, s.b, ()) (fun _ m2 =>
          ∃ R2, (s.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ R2) m2 ∧
            ∀ m3, (LkExprPsetSlot.empty.atPtr (es + BitVec.ofNat 64 (i * 32)) ⋆ R2) m3 →
              lkExprPsetClearDisjLoop rt es (i + 1) rest K m3) m1) m
    else lkExprPsetClearDisjLoop rt es (i + 1) rest K m

private def lkExprPsetClearDisjSpec : Spec [i64, i64] [] :=
  fun (rt, sp, ()) m Q _ =>
    ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
      (lkExprPsetMem sp es cap len ⋆ R) m ∧
      if es = 0#64 then ∀ m', (lkExprPsetMem sp 0#64 cap 0#64 ⋆ R) m' → Q () m'
      else ∃ slots : List LkExprPsetSlot,
        slots.length = cap.toNat ∧ cap.toNat * 32 < 2 ^ 64 ∧
        lkExprPsetClearDisjLoop rt es 0 slots (fun m1 =>
          ∃ (oldLen : BitVec 64) (R1 : Mem 64 → Prop),
            (cell64 (sp + 16#64) oldLen ⋆ R1) m1 ∧
            ∀ m2, (cell64 (sp + 16#64) 0#64 ⋆ R1) m2 → Q () m2) m

private def lkExprPsetDestroyDisjSpec : Spec [i64, i64] [] :=
  fun (rt, sp, ()) m Q _ =>
    lkCps lkExprPsetClearDisjSpec (rt, sp, ()) (fun () m1 =>
      ∃ (es cap len : BitVec 64) (R1 : Mem 64 → Prop),
        (lkExprPsetMem sp es cap len ⋆ R1) m1 ∧
        if es = 0#64 then ∀ m2, (lkExprPsetMem sp 0#64 0#64 0#64 ⋆ R1) m2 → Q () m2
        else lkCps c0MheapFreeSpec (rt, es, ()) (fun () m2 =>
          ∃ (e2 c2 l2 : BitVec 64) (R2 : Mem 64 → Prop),
            (lkExprPsetMem sp e2 c2 l2 ⋆ R2) m2 ∧
            ∀ m3, (lkExprPsetMem sp 0#64 0#64 0#64 ⋆ R2) m3 → Q () m3) m1) m

private def lkNgenDestroyDisjSpec_t : Spec [i64, i64] [] :=
  fun (rt, ng, ()) m Q _ =>
    ∃ (pfx idx : BitVec 64) (R : Mem 64 → Prop),
      (lkNameGenMem ng pfx idx ⋆ R) m ∧
      ∀ m1, (lkNameGenMem ng 1#64 0#64 ⋆ R) m1 →
        lkDecDisjSpec (rt, pfx, ()) m1 (fun _ m2 => Q () m2) (fun _ _ _ _ => False)

private theorem lkExprMapClearDisjLoop_mono {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
    (hi : ∀ m, k1 m → k2 m) :
    ∀ {i : Nat} {ss : List LkExprMapSlot} {m : Mem 64},
      lkExprMapClearDisjLoop rt es i ss k1 m → lkExprMapClearDisjLoop rt es i ss k2 m
  | _, [], _, h => hi _ h
  | _, s :: _, _, ⟨hR, hbr⟩ => by
    refine ⟨hR, ?_⟩
    by_cases h1 : s.st = 1#32
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkCps_mono lkDecDisjSpec_mono_t hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecDisjSpec_mono_t hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => lkExprMapClearDisjLoop_mono hi (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact lkExprMapClearDisjLoop_mono hi hbr

private theorem lkExprMapClearDisjSpec_mono : SpecMono lkExprMapClearDisjSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨es, cap, len, R, hm, hbr⟩ hi; refine ⟨es, cap, len, R, hm, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m' hm' => hi _ _ (hbr m' hm')
  · rw [ite_eq_right he] at hbr ⊢; rcases hbr with ⟨sl, hsl, hfit, hlp⟩
    exact ⟨sl, hsl, hfit, lkExprMapClearDisjLoop_mono
      (fun _ ⟨ol, R1, hm1, hk1⟩ => ⟨ol, R1, hm1, fun m2 hm2 => hi _ _ (hk1 m2 hm2)⟩) hlp⟩

private theorem lkExprMapDestroyDisjSpec_mono : SpecMono lkExprMapDestroyDisjSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ h hi
  refine lkCps_mono lkExprMapClearDisjSpec_mono h fun () _ ⟨es, cap, len, R1, hm1, hbr⟩ =>
    ⟨es, cap, len, R1, hm1, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m2 hm2 => hi _ _ (hbr m2 hm2)
  · rw [ite_eq_right he] at hbr ⊢
    exact lkCps_mono c0MheapFreeSpec_mono_d2 hbr fun () _ ⟨e2, c2, l2, R2, hm2, hk2⟩ =>
      ⟨e2, c2, l2, R2, hm2, fun m3 hm3 => hi _ _ (hk2 m3 hm3)⟩

private theorem lkExprPsetClearDisjLoop_mono {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
    (hi : ∀ m, k1 m → k2 m) :
    ∀ {i : Nat} {ss : List LkExprPsetSlot} {m : Mem 64},
      lkExprPsetClearDisjLoop rt es i ss k1 m → lkExprPsetClearDisjLoop rt es i ss k2 m
  | _, [], _, h => hi _ h
  | _, s :: _, _, ⟨hR, hbr⟩ => by
    refine ⟨hR, ?_⟩
    by_cases h1 : s.st = 1#64
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkCps_mono lkDecDisjSpec_mono_t hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecDisjSpec_mono_t hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => lkExprPsetClearDisjLoop_mono hi (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact lkExprPsetClearDisjLoop_mono hi hbr

private theorem lkExprPsetClearDisjSpec_mono : SpecMono lkExprPsetClearDisjSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨es, cap, len, R, hm, hbr⟩ hi; refine ⟨es, cap, len, R, hm, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m' hm' => hi _ _ (hbr m' hm')
  · rw [ite_eq_right he] at hbr ⊢; rcases hbr with ⟨sl, hsl, hfit, hlp⟩
    exact ⟨sl, hsl, hfit, lkExprPsetClearDisjLoop_mono
      (fun _ ⟨ol, R1, hm1, hk1⟩ => ⟨ol, R1, hm1, fun m2 hm2 => hi _ _ (hk1 m2 hm2)⟩) hlp⟩

private theorem lkExprPsetDestroyDisjSpec_mono : SpecMono lkExprPsetDestroyDisjSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ h hi
  refine lkCps_mono lkExprPsetClearDisjSpec_mono h fun () _ ⟨es, cap, len, R1, hm1, hbr⟩ =>
    ⟨es, cap, len, R1, hm1, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m2 hm2 => hi _ _ (hbr m2 hm2)
  · rw [ite_eq_right he] at hbr ⊢
    exact lkCps_mono c0MheapFreeSpec_mono_d2 hbr fun () _ ⟨e2, c2, l2, R2, hm2, hk2⟩ =>
      ⟨e2, c2, l2, R2, hm2, fun m3 hm3 => hi _ _ (hk2 m3 hm3)⟩

private theorem lkNgenDestroyDisjSpec_mono_t : SpecMono lkNgenDestroyDisjSpec_t := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨p, i, R, hm, hk⟩ hi
  exact ⟨p, i, R, hm, fun m1 hm1 =>
    lkDecDisjSpec_mono_t _ _ _ _ _ _ (hk m1 hm1) fun _ _ hq => hi _ _ hq⟩

private theorem lk_expr_map_clear_disj_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecDisjSpec) :
    ∀ xs m Q X, lkExprMapClearDisjSpec xs m Q X → Func.wp Γ lk_expr_map_clear.body xs m Q X := by
  dsimp [lk_expr_map_clear]; rintro ⟨rt, mp, ⟨⟩⟩ m Q X ⟨es, cap, len, R, hm, hbr⟩
  unfold lkExprMapMem at hm; unfold Func.wp lk_expr_map_clear_body
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; subst hes; sym => fsteps; ftactic => unfold lkExprMapMem; framecalc
  · rw [ite_eq_right hes] at hbr; rcases hbr with ⟨slots, hslen, hfit, hLoop⟩
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun i => (i, ())) (fun i => cap.toNat - i.toNat) (fun i => i.toNat ≤ cap.toNat)
          (fun i m1 => lkExprMapClearDisjLoop rt es i.toNat (slots.drop i.toNat) (fun m2 =>
            ∃ (ol : BitVec 64) (R1 : Mem 64 → Prop), (cell64 (mp + 16#64) ol ⋆ R1) m2 ∧
              ∀ m3, (cell64 (mp + 16#64) 0#64 ⋆ R1) m3 → Q () m3) m1)
          emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp] using hLoop))
          fun _L i m1 hile hInv ih => ?_
        rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
        by_cases hilt : i.toNat < cap.toNat
        · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          rw [List.drop_eq_getElem_cons (by omega)] at hInv; unfold lkExprMapClearDisjLoop at hInv
          rcases hInv with ⟨⟨Rk, hmK⟩, hStep⟩
          have hm24 := bv64_mul_eq_t i 24 (by decide) (by omega)
          rw [← hm24] at hmK; unfold LkExprMapSlot.atPtr at hmK
          by_cases h1 : (slots[i.toNat]'(by omega)).st = 1#32
          · rw [ite_eq_left h1] at hStep; sym => fsteps; ftactic =>
              refine wp_call_m hDec lkDecDisjSpec_mono_t hStep fun _ _ => ?_
              rintro ⟨⟨R1, hm1⟩, hStep2⟩
              rw [← hm24] at hm1; unfold LkExprMapSlot.atPtr at hm1; sym => fsteps; ftactic =>
                refine wp_call_m hDec lkDecDisjSpec_mono_t hStep2 fun _ _ ⟨R2, hm2, hk2⟩ => ?_
                rw [← hm24] at hm2; unfold LkExprMapSlot.atPtr at hm2
                sym =>
                  fsteps
                  · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
                  · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
                  · ftactic =>
                      rename_i hm4
                      rw [sep_emp, show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]
                      apply hk2; unfold LkExprMapSlot.empty LkExprMapSlot.atPtr
                      rw [← hm24]; framecalc using hm4
          · rw [ite_eq_right h1] at hStep
            have hgo := ih (i + 1#64) m1 (by rw [hi1]; omega) (by rw [hi1]; omega)
              (by rw [sep_emp, hi1]; exact hStep)
            clear ih; sym => fsteps
        · have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
          rw [List.drop_eq_nil_of_le (by omega)] at hInv; rcases hInv with ⟨ol, R1, hm1, hk1⟩
          have hgo : _J () m1 := by apply hJ; sym => fsteps; ftactic => framecalc
          clear ih hJ; sym => fsteps

private theorem lk_expr_pset_clear_disj_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecDisjSpec) :
    ∀ xs m Q X, lkExprPsetClearDisjSpec xs m Q X → Func.wp Γ lk_expr_pset_clear.body xs m Q X := by
  dsimp [lk_expr_pset_clear]; rintro ⟨rt, sp, ⟨⟩⟩ m Q X ⟨es, cap, len, R, hm, hbr⟩
  unfold lkExprPsetMem at hm; unfold Func.wp lk_expr_pset_clear_body
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; subst hes
    sym => fsteps; ftactic => unfold lkExprPsetMem; framecalc
  · rw [ite_eq_right hes] at hbr; rcases hbr with ⟨slots, hslen, hfit, hLoop⟩
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun i => (i, ())) (fun i => cap.toNat - i.toNat) (fun i => i.toNat ≤ cap.toNat)
          (fun i m1 => lkExprPsetClearDisjLoop rt es i.toNat (slots.drop i.toNat) (fun m2 =>
            ∃ (ol : BitVec 64) (R1 : Mem 64 → Prop), (cell64 (sp + 16#64) ol ⋆ R1) m2 ∧
              ∀ m3, (cell64 (sp + 16#64) 0#64 ⋆ R1) m3 → Q () m3) m1)
          emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp] using hLoop))
          fun _L i m1 hile hInv ih => ?_
        rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
        by_cases hilt : i.toNat < cap.toNat
        · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          rw [List.drop_eq_getElem_cons (by omega)] at hInv; unfold lkExprPsetClearDisjLoop at hInv
          rcases hInv with ⟨⟨Rk, hmK⟩, hStep⟩
          have hm32 := bv64_mul_eq_t i 32 (by decide) (by omega)
          rw [← hm32] at hmK; unfold LkExprPsetSlot.atPtr at hmK
          by_cases h1 : (slots[i.toNat]'(by omega)).st = 1#64
          · rw [ite_eq_left h1] at hStep; sym => fsteps; ftactic =>
              refine wp_call_m hDec lkDecDisjSpec_mono_t hStep fun _ _ => ?_
              rintro ⟨⟨R1, hm1⟩, hStep2⟩
              rw [← hm32] at hm1; unfold LkExprPsetSlot.atPtr at hm1; sym => fsteps; ftactic =>
                refine wp_call_m hDec lkDecDisjSpec_mono_t hStep2 fun _ _ ⟨R2, hm2, hk2⟩ => ?_
                rw [← hm32] at hm2; unfold LkExprPsetSlot.atPtr at hm2
                sym =>
                  fsteps
                  · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
                  · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
                  · ftactic =>
                      rename_i hm4
                      rw [sep_emp, show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]
                      apply hk2; unfold LkExprPsetSlot.empty LkExprPsetSlot.atPtr
                      rw [← hm32]; framecalc using hm4
          · rw [ite_eq_right h1] at hStep
            have hgo := ih (i + 1#64) m1 (by rw [hi1]; omega) (by rw [hi1]; omega)
              (by rw [sep_emp, hi1]; exact hStep)
            clear ih; sym => fsteps
        · have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
          rw [List.drop_eq_nil_of_le (by omega)] at hInv; rcases hInv with ⟨ol, R1, hm1, hk1⟩
          have hgo : _J () m1 := by apply hJ; sym => fsteps; ftactic => framecalc
          clear ih hJ; sym => fsteps

private theorem sfL1WpEnv_has_ngen_destroy_disj_t (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "lk_ngen_destroy" lkNgenDestroyDisjSpec_t :=
  sfL1Wp_has_of_sub hnd (callees := [lk_dec]) (f := lk_ngen_destroy)
    (lkLocalCtx_sub_rtCoreEnv_d2 lk_dec_sub_core_t
      (list_sub_filt_t (·.name == "lk_ngen_destroy") rfl))
    (by t_kernel_rfl) lk_ngen_destroy_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun ⟨_, _, ⟨⟩⟩ _ _ ⟨_, _, _, hm, hk⟩ => by
      dsimp [lk_ngen_destroy]; unfold lkNameGenMem at hm; unfold Func.wp lk_ngen_destroy_body
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply sfL1WpEnv_has_dec_disj hnd; dsimp only [vals, Arg.val]
        exact lkDecDisjSpec_mono_t _ _ _ _ _ _ (hk _ (by unfold lkNameGenMem; framecalc))
          fun _ _ hq => by sym => fsteps)

private theorem sfL1WpEnv_has_expr_map_destroy_disj (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "lk_expr_map_destroy" lkExprMapDestroyDisjSpec := by
  have hClr : sfL1WpEnv.Has "lk_expr_map_clear" lkExprMapClearDisjSpec :=
    sfL1Wp_has_of_sub hnd (callees := [lk_dec]) (f := lk_expr_map_clear)
      (lkExprMap_sub_rtCoreEnv_d2 lk_dec_sub_core_t
        (list_sub_filt_t (·.name == "lk_expr_map_clear") rfl))
      (by t_kernel_rfl) lk_expr_map_clear_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_expr_map_clear_disj_wp _ (sfL1WpEnv_has_dec_disj hnd) xs m Q _ hs)
  exact sfL1Wp_has_of_sub hnd (callees := [c0_mheap_free, lk_expr_map_clear])
    (f := lk_expr_map_destroy)
    (lkExprMap_sub_rtCoreEnv_d2 (fs := [c0_mheap_free])
      (em := [lk_expr_map_clear, lk_expr_map_destroy]) c0_mheap_free_sub_core_t
      (list_sub_filt_t (fun f =>
        f.name == "lk_expr_map_clear" || f.name == "lk_expr_map_destroy") rfl))
    (by t_kernel_rfl) lk_expr_map_destroy_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun ⟨rt, mp, ⟨⟩⟩ m Q hs => by
      dsimp [lk_expr_map_destroy]; unfold Func.wp lk_expr_map_destroy_body
      dsimp only [lkExprMapDestroyDisjSpec] at hs
      refine wp_call_m hClr lkExprMapClearDisjSpec_mono hs fun () m1 => ?_
      rintro ⟨es, cap, len, R1, hm1, hbr⟩
      unfold lkExprMapMem at hm1; by_cases hes : es = 0#64
      · rw [ite_eq_left hes] at hbr; subst hes
        sym => fsteps; ftactic => unfold lkExprMapMem; framecalc
      · rw [ite_eq_right hes] at hbr; sym => fsteps; ftactic =>
          refine wp_call_m (sfL1WpEnv_has_c0_mheap_free hnd) c0MheapFreeSpec_mono_d2 hbr
            fun () m2 ⟨e2, c2, l2, R2, hm2, hk2⟩ => ?_
          unfold lkExprMapMem at hm2; clear hm1 R1
          sym => fsteps; ftactic => unfold lkExprMapMem; framecalc)

private theorem sfL1WpEnv_has_expr_pset_destroy_disj (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "lk_expr_pset_destroy" lkExprPsetDestroyDisjSpec := by
  have hClr : sfL1WpEnv.Has "lk_expr_pset_clear" lkExprPsetClearDisjSpec :=
    sfL1Wp_has_of_sub hnd (callees := [lk_dec]) (f := lk_expr_pset_clear)
      (lkExprMap_sub_rtCoreEnv_d2 lk_dec_sub_core_t
        (list_sub_filt_t (·.name == "lk_expr_pset_clear") rfl))
      (by t_kernel_rfl) lk_expr_pset_clear_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_expr_pset_clear_disj_wp _ (sfL1WpEnv_has_dec_disj hnd) xs m Q _ hs)
  exact sfL1Wp_has_of_sub hnd (callees := [c0_mheap_free, lk_expr_pset_clear])
    (f := lk_expr_pset_destroy)
    (lkExprMap_sub_rtCoreEnv_d2 (fs := [c0_mheap_free])
      (em := [lk_expr_pset_clear, lk_expr_pset_destroy]) c0_mheap_free_sub_core_t
      (list_sub_filt_t (fun f =>
        f.name == "lk_expr_pset_clear" || f.name == "lk_expr_pset_destroy") rfl))
    (by t_kernel_rfl) lk_expr_pset_destroy_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun ⟨rt, sp, ⟨⟩⟩ m Q hs => by
      dsimp [lk_expr_pset_destroy]; unfold Func.wp lk_expr_pset_destroy_body
      dsimp only [lkExprPsetDestroyDisjSpec] at hs
      refine wp_call_m hClr lkExprPsetClearDisjSpec_mono hs fun () m1 => ?_
      rintro ⟨es, cap, len, R1, hm1, hbr⟩
      unfold lkExprPsetMem at hm1; by_cases hes : es = 0#64
      · rw [ite_eq_left hes] at hbr; subst hes
        sym => fsteps; ftactic => unfold lkExprPsetMem; framecalc
      · rw [ite_eq_right hes] at hbr; sym => fsteps; ftactic =>
          refine wp_call_m (sfL1WpEnv_has_c0_mheap_free hnd) c0MheapFreeSpec_mono_d2 hbr
            fun () m2 ⟨e2, c2, l2, R2, hm2, hk2⟩ => ?_
          unfold lkExprPsetMem at hm2; clear hm1 R1
          sym => fsteps; ftactic => unfold lkExprPsetMem; framecalc)

/-! ## 4. Populated-Cache `lk_expr_map_destroy` / `lk_expr_pset_destroy` / `lk_tc_state_destroy` -/

private theorem lkExprMapClearDisjLoop_zone {rt es : BitVec 64} {S_prot : BitVec 64 → Prop}
    {raw : RawMap} {F : Mem 64 → Prop} {tail : List (BitVec 64)} :
    ∀ (i : Nat) (rem : List LkExprMapSlot) (H : LkHeapMap) (m : Mem 64) (K : Mem 64 → Prop),
      (i + rem.length) * 24 < 2 ^ 64 →
      OwnedDropChainZone S_prot H (sfExprMapSlotsPtrs rem ++ tail) →
      (SfZoneCore rt H raw ⋆ region es (i * 24) ⋆
        lkExprMapSlotsMem (es + BitVec.ofNat 64 (i * 24)) rem ⋆ F) m →
      (∀ (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn S_prot H H' → OwnedDropChainZone S_prot H' tail →
        (SfZoneCore rt H' raw ⋆ region es ((i + rem.length) * 24) ⋆ F) m' → K m') →
      lkExprMapClearDisjLoop rt es i rem K m
  | i, [], H, m, K, _, hOwn, hm, hK => by
    dsimp only [lkExprMapClearDisjLoop, lkExprMapSlotsMem, sfExprMapSlotsPtrs,
      List.nil_append] at hm hOwn ⊢
    simp only [List.length_nil, Nat.add_zero] at hK
    exact hK H m (LkHeapLeOn.refl S_prot H) hOwn (by fperm hm)
  | i, s :: rem, H, m, K, hfit, hOwn, hm, hK => by
    dsimp only [lkExprMapSlotsMem, sfExprMapSlotsPtrs] at hm hOwn
    have h24 : (i + 1) * 24 < 2 ^ 64 := by simp at hfit; omega
    have haStep : es + BitVec.ofNat 64 (i * 24) + 24#64 = es + BitVec.ofNat 64 ((i + 1) * 24) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (24#64 : BitVec 64).toNat = 24 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : i * 24 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i * 24 + 24 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (i + 1) * 24 < 2 ^ 64)]; omega
    have hlenEq : (i + 1 + rem.length) * 24 = (i + (s :: rem).length) * 24 := by simp; omega
    let q := es + BitVec.ofNat 64 (i * 24)
    let remM := lkExprMapSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 24)) rem
    have hmA : (SfZoneCore rt H raw ⋆ (s.atPtr q ⋆ region es (i * 24) ⋆ remM ⋆ F)) m := by
      dsimp only [q, remM]; rw [← haStep]; fperm hm
    refine ⟨⟨_, by fperm hmA⟩, ?_⟩
    by_cases h1 : s.st = 1#32
    · rw [ite_eq_left h1] at hOwn ⊢
      refine lkDecDisj_dropOne hmA hOwn fun _ H1 m1 hLe1 hOwn1 hm1 => ?_
      refine ⟨⟨_, by fperm hm1⟩, lkDecDisj_dropOne hm1 hOwn1 fun _ H2 m2 hLe2 hOwn2 hm2 => ?_⟩
      refine ⟨SfZoneCore rt H2 raw ⋆ region es (i * 24) ⋆ remM ⋆ F, by fperm hm2, fun m3 hm3 => ?_⟩
      have hm3' : (SfZoneCore rt H2 raw ⋆ region es ((i + 1) * 24) ⋆ remM ⋆ F) m3 := by
        have hReg := reg_step_t (LkExprMapSlot.empty.atPtr q) (n := i * 24) (n2 := 24)
          (by fperm hm3 : (region es (i * 24) ⋆ (LkExprMapSlot.empty.atPtr q ⋆
            (SfZoneCore rt H2 raw ⋆ remM ⋆ F))) m3)
          (fun _ hx => lkExprMapSlot_to_region24_t hx) (by omega)
        rw [show i * 24 + 24 = (i + 1) * 24 by omega] at hReg; fperm hReg
      refine lkExprMapClearDisjLoop_zone (i + 1) rem H2 m3 K (by simp at hfit ⊢; omega) hOwn2 hm3'
        fun H3 m4 hLe3 hOwn3 hm4 => hK H3 m4 ((hLe1.trans hLe2).trans hLe3) hOwn3 (hlenEq ▸ hm4)
    · rw [ite_eq_right h1] at hOwn ⊢
      have hm' : (SfZoneCore rt H raw ⋆ region es ((i + 1) * 24) ⋆ remM ⋆ F) m := by
        have hReg := reg_step_t (s.atPtr q) (n := i * 24) (n2 := 24)
          (by fperm hmA : (region es (i * 24) ⋆ (s.atPtr q ⋆
            (SfZoneCore rt H raw ⋆ remM ⋆ F))) m)
          (fun _ hx => lkExprMapSlot_to_region24_t hx) (by omega)
        rw [show i * 24 + 24 = (i + 1) * 24 by omega] at hReg; fperm hReg
      refine lkExprMapClearDisjLoop_zone (i + 1) rem H m K (by simp at hfit ⊢; omega) hOwn hm'
        fun H3 m4 hLe3 hOwn3 hm4 => hK H3 m4 hLe3 hOwn3 (hlenEq ▸ hm4)

private theorem lkExprPsetClearDisjLoop_zone {rt es : BitVec 64} {S_prot : BitVec 64 → Prop}
    {raw : RawMap} {F : Mem 64 → Prop} {tail : List (BitVec 64)} :
    ∀ (i : Nat) (rem : List LkExprPsetSlot) (H : LkHeapMap) (m : Mem 64) (K : Mem 64 → Prop),
      (i + rem.length) * 32 < 2 ^ 64 →
      OwnedDropChainZone S_prot H (sfExprPsetSlotsPtrs rem ++ tail) →
      (SfZoneCore rt H raw ⋆ region es (i * 32) ⋆
        lkExprPsetSlotsMem (es + BitVec.ofNat 64 (i * 32)) rem ⋆ F) m →
      (∀ (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn S_prot H H' → OwnedDropChainZone S_prot H' tail →
        (SfZoneCore rt H' raw ⋆ region es ((i + rem.length) * 32) ⋆ F) m' → K m') →
      lkExprPsetClearDisjLoop rt es i rem K m
  | i, [], H, m, K, _, hOwn, hm, hK => by
    dsimp only [lkExprPsetClearDisjLoop, lkExprPsetSlotsMem, sfExprPsetSlotsPtrs,
      List.nil_append] at hm hOwn ⊢
    simp only [List.length_nil, Nat.add_zero] at hK
    exact hK H m (LkHeapLeOn.refl S_prot H) hOwn (by fperm hm)
  | i, s :: rem, H, m, K, hfit, hOwn, hm, hK => by
    dsimp only [lkExprPsetSlotsMem, sfExprPsetSlotsPtrs] at hm hOwn
    have h32 : (i + 1) * 32 < 2 ^ 64 := by simp at hfit; omega
    have haStep : es + BitVec.ofNat 64 (i * 32) + 32#64 = es + BitVec.ofNat 64 ((i + 1) * 32) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (32#64 : BitVec 64).toNat = 32 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : i * 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i * 32 + 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (i + 1) * 32 < 2 ^ 64)]; omega
    have hlenEq : (i + 1 + rem.length) * 32 = (i + (s :: rem).length) * 32 := by simp; omega
    let q := es + BitVec.ofNat 64 (i * 32)
    let remM := lkExprPsetSlotsMem (es + BitVec.ofNat 64 ((i + 1) * 32)) rem
    have hmA : (SfZoneCore rt H raw ⋆ (s.atPtr q ⋆ region es (i * 32) ⋆ remM ⋆ F)) m := by
      dsimp only [q, remM]; rw [← haStep]; fperm hm
    refine ⟨⟨_, by fperm hmA⟩, ?_⟩
    by_cases h1 : s.st = 1#64
    · rw [ite_eq_left h1] at hOwn ⊢
      refine lkDecDisj_dropOne hmA hOwn fun _ H1 m1 hLe1 hOwn1 hm1 => ?_
      refine ⟨⟨_, by fperm hm1⟩, lkDecDisj_dropOne hm1 hOwn1 fun _ H2 m2 hLe2 hOwn2 hm2 => ?_⟩
      refine ⟨SfZoneCore rt H2 raw ⋆ region es (i * 32) ⋆ remM ⋆ F, by fperm hm2, fun m3 hm3 => ?_⟩
      have hm3' : (SfZoneCore rt H2 raw ⋆ region es ((i + 1) * 32) ⋆ remM ⋆ F) m3 := by
        have hReg := reg_step_t (LkExprPsetSlot.empty.atPtr q) (n := i * 32) (n2 := 32)
          (by fperm hm3 : (region es (i * 32) ⋆ (LkExprPsetSlot.empty.atPtr q ⋆
            (SfZoneCore rt H2 raw ⋆ remM ⋆ F))) m3)
          (fun _ hx => lkExprPsetSlot_to_region32_t hx) (by omega)
        rw [show i * 32 + 32 = (i + 1) * 32 by omega] at hReg; fperm hReg
      refine lkExprPsetClearDisjLoop_zone (i + 1) rem H2 m3 K (by simp at hfit ⊢; omega) hOwn2 hm3'
        fun H3 m4 hLe3 hOwn3 hm4 => hK H3 m4 ((hLe1.trans hLe2).trans hLe3) hOwn3 (hlenEq ▸ hm4)
    · rw [ite_eq_right h1] at hOwn ⊢
      have hm' : (SfZoneCore rt H raw ⋆ region es ((i + 1) * 32) ⋆ remM ⋆ F) m := by
        have hReg := reg_step_t (s.atPtr q) (n := i * 32) (n2 := 32)
          (by fperm hmA : (region es (i * 32) ⋆ (s.atPtr q ⋆
            (SfZoneCore rt H raw ⋆ remM ⋆ F))) m)
          (fun _ hx => lkExprPsetSlot_to_region32_t hx) (by omega)
        rw [show i * 32 + 32 = (i + 1) * 32 by omega] at hReg; fperm hReg
      refine lkExprPsetClearDisjLoop_zone (i + 1) rem H m K (by simp at hfit ⊢; omega) hOwn hm'
        fun H3 m4 hLe3 hOwn3 hm4 => hK H3 m4 hLe3 hOwn3 (hlenEq ▸ hm4)

private theorem sfZoneCore_mheap_free_cap {rt p : BitVec 64} {cap : Nat} {H : LkHeapMap}
    {raw : RawMap} {P : Mem 64 → Prop} {m : Mem 64}
    (hp0 : p ≠ 0#64) (hraw : raw p = some cap)
    (hCore : (SfZoneCore rt H raw ⋆ region p cap ⋆ P) m) :
    c0MheapFreeSpec (rt, p, ()) m
      (fun () m' => (SfZoneCore rt H (AllocMap.erase raw p) ⋆ P) m')
      (fun _ _ _ _ => False) := by
  obtain ⟨w, hw⟩ := lkDecodeZone_unpack_t (by fperm hCore : (SfZoneCore rt H raw ⋆ _) m)
  dsimp only [LkDecodeZoneData.mem] at hw
  refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ P, ?_⟩
  rw [ite_eq_right hp0]
  refine ⟨cap, w.rawInLive p cap hraw, by fperm hw, fun rg' m' _ hm' => ?_⟩
  have ⟨hpH, _, hpDS, hpMpz⟩ := w.rawDisj p cap hraw
  let raw' : RawMap := AllocMap.erase raw p
  let w' : LkDecodeZoneData rt H LkHeapMap.empty [] raw' 0 AllocMap.empty :=
    { w with
      regs := rg', live := AllocMap.erase w.live p,
      capPos := fun hp =>
        have ⟨a, b, c, d, e⟩ := w.capPos hp
        ⟨a, by rw [AllocMap.erase_ne _ (Ne.symm (hpDS hp))]; exact b, c, d, e⟩,
      rawInLive := fun q c hqc => by
        dsimp only [raw'] at hqc
        by_cases hqp : q = p
        · subst hqp; simp [AllocMap.erase] at hqc
        · rw [AllocMap.erase_ne _ hqp] at hqc ⊢; exact w.rawInLive q c hqc,
      popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
      rawDisj := fun q c hqc => by
        dsimp only [raw'] at hqc
        by_cases hqp : q = p
        · subst hqp; simp [AllocMap.erase] at hqc
        · rw [AllocMap.erase_ne _ hqp] at hqc; exact w.rawDisj q c hqc,
      rawDisjPop := fun _ _ _ => rfl,
      objWf := fun q o hqo => by
        have hwf := w.objWf q o hqo
        have hqp : q ≠ p := fun heq => by
          subst heq; rcases hqo with h1 | h2
          · rw [hpH] at h1; cases h1
          · simp [LkHeapMap.empty] at h2
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
          by rw [AllocMap.erase_ne _ hqp]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, fun d l hdl => ?_⟩
        have hd_ne : d ≠ p := fun heq => hpMpz q o l hqo (heq ▸ hdl)
        have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2.2 d l hdl
        exact ⟨a, b, by rw [AllocMap.erase_ne _ hd_ne]; exact hl⟩,
      liveDom := fun q => by
        by_cases hqp : q = p
        · subst hqp
          simp only [raw', AllocMap.erase_self, reduceCtorEq, exists_false, false_iff, not_or]
          refine ⟨(fun hA => by obtain ⟨_, ho⟩ := (w.domH q).mpr hA; rw [hpH] at ho; cases ho),
            (fun h => by cases h),
            (fun ⟨hpos, heq⟩ => hpDS hpos heq),
            (fun h => False.elim h),
            (fun ⟨_, h⟩ => by simp [AllocMap.empty] at h),
            fun ⟨r, obj, lc, hro, hmb⟩ => hpMpz r obj lc hro hmb⟩
        · simp only [raw', AllocMap.erase_ne _ hqp, w.liveDom q] }
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp (by
    dsimp only [LkDecodeZoneData.mem, w']; fperm hm' : (w'.mem ⋆ P) m')
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w', h1⟩, h2⟩

private theorem sfZoneCore_exprMapDestroy_step {rt mp : BitVec 64} {S_prot : BitVec 64 → Prop}
    {d : SfExprMapDesc} {tail : List (BitVec 64)} {H : LkHeapMap} {raw : RawMap}
    {F : Mem 64 → Prop} {m : Mem 64} {K : Post []}
    (hOwn : OwnedDropChainZone S_prot H (d.ptrs ++ tail))
    (hm : (SfZoneCore rt H raw ⋆ d.mem mp raw ⋆ F) m)
    (hK : ∀ (H' : LkHeapMap) (raw' : RawMap) (m' : Mem 64),
      LkHeapLeOn S_prot H H' → OwnedDropChainZone S_prot H' tail →
      (∀ q, (∀ mF, F mF → q ∈ mF) → raw' q = raw q) →
      (SfZoneCore rt H' raw' ⋆ lkExprMapMem mp 0#64 0#64 0#64 ⋆ F) m' → K () m') :
    lkCps lkExprMapDestroyDisjSpec (rt, mp, ()) K m := by
  dsimp only [lkExprMapDestroyDisjSpec, lkExprMapClearDisjSpec, lkCps]
  obtain ⟨mZH, mF, hu, hd, hZH, hFm⟩ := sep_iff.mp (by fperm hm :
    ((SfZoneCore rt H raw ⋆ d.mem mp raw) ⋆ F) m)
  obtain ⟨mZ, mD, hu2, hd2, hZ, hDm⟩ := sep_iff.mp hZH
  unfold SfExprMapDesc.mem at hDm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hDm; rcases hDm with ⟨hsl, hmMp⟩
    have hptrs : d.ptrs = [] := by simp [SfExprMapDesc.ptrs, hsl, sfExprMapSlotsPtrs]
    rw [hptrs, List.nil_append] at hOwn
    have hm1 : (lkExprMapMem mp 0#64 d.cap d.len ⋆ (SfZoneCore rt H raw ⋆ F)) m :=
      by fperm (sep_iff.mpr ⟨mZH, mF, hu, hd, sep_iff.mpr ⟨mZ, mD, hu2, hd2, hZ, hmMp⟩, hFm⟩)
    refine ⟨0#64, d.cap, d.len, SfZoneCore rt H raw ⋆ F, hm1, ?_⟩
    simp only [↓reduceIte]
    refine fun m1 hm1' => ⟨0#64, d.cap, 0#64, SfZoneCore rt H raw ⋆ F, hm1', ?_⟩
    simp only [↓reduceIte]
    exact fun m2 hm2 => hK H raw m2 (LkHeapLeOn.refl S_prot H) hOwn (fun _ _ => rfl) (by fperm hm2)
  · rw [ite_eq_right hes] at hDm
    rcases hDm with ⟨hsl, hfit, hle, _, hcap, hraw, hsp⟩
    have hmFull : (SfZoneCore rt H raw ⋆
        (lkExprMapMem mp d.es d.cap d.len ⋆ lkExprMapSlotsMem d.es d.slots ⋆
         region (d.es + BitVec.ofNat 64 (d.cap.toNat * 24)) (d.allocSz - d.cap.toNat * 24)) ⋆
        F) m :=
      sep_iff.mpr ⟨mZH, mF, hu, hd, sep_iff.mpr ⟨mZ, mD, hu2, hd2, hZ, hsp⟩, hFm⟩
    refine ⟨d.es, d.cap, d.len, _, by fperm hmFull, ?_⟩
    rw [ite_eq_right hes]; refine ⟨d.slots, hsl, hfit, ?_⟩
    have hmLoop : (SfZoneCore rt H raw ⋆ region d.es (0 * 24) ⋆
        lkExprMapSlotsMem (d.es + BitVec.ofNat 64 (0 * 24)) d.slots ⋆
        (lkExprMapMem mp d.es d.cap d.len ⋆
         region (d.es + BitVec.ofNat 64 (d.cap.toNat * 24)) (d.allocSz - d.cap.toNat * 24) ⋆
         F)) m := by
      simp only [Nat.zero_mul, region_zero, BitVec.add_zero]
      fperm hmFull
    refine lkExprMapClearDisjLoop_zone 0 d.slots H m _ (by omega) hOwn hmLoop
      fun H1 m1 hLe1 hOwn1 hm1 => ?_
    have hm1u : (cell64 (mp + 16#64) d.len ⋆
        (cell64 mp d.es ⋆ cell64 (mp + 8#64) d.cap ⋆
         SfZoneCore rt H1 raw ⋆ region d.es (d.cap.toNat * 24) ⋆
         region (d.es + BitVec.ofNat 64 (d.cap.toNat * 24)) (d.allocSz - d.cap.toNat * 24) ⋆
         F)) m1 := by
      rw [Nat.zero_add, hsl] at hm1; unfold lkExprMapMem at hm1; fperm hm1
    refine ⟨d.len, _, hm1u, fun m2 hm2 => ?_⟩
    have hm2' : (lkExprMapMem mp d.es d.cap 0#64 ⋆
        (SfZoneCore rt H1 raw ⋆ region d.es (d.cap.toNat * 24) ⋆
         region (d.es + BitVec.ofNat 64 (d.cap.toNat * 24)) (d.allocSz - d.cap.toNat * 24) ⋆
         F)) m2 := by
      unfold lkExprMapMem; fperm hm2
    refine ⟨d.es, d.cap, 0#64, _, hm2', ?_⟩
    rw [ite_eq_right hes]
    have hMg : (region d.es (d.cap.toNat * 24) ⋆
        region (d.es + BitVec.ofNat 64 (d.cap.toNat * 24)) (d.allocSz - d.cap.toNat * 24)) =
        region d.es d.allocSz :=
      region_merge_eq (by omega) hcap
    have hFreeCore : (SfZoneCore rt H1 raw ⋆ region d.es d.allocSz ⋆
        (lkExprMapMem mp d.es d.cap 0#64 ⋆ F)) m2 := by
      have t : ((region d.es (d.cap.toNat * 24) ⋆
          region (d.es + BitVec.ofNat 64 (d.cap.toNat * 24)) (d.allocSz - d.cap.toNat * 24)) ⋆
          (SfZoneCore rt H1 raw ⋆ lkExprMapMem mp d.es d.cap 0#64 ⋆ F)) m2 := by fperm hm2'
      rw [hMg] at t; fperm t
    refine c0MheapFreeSpec_mono_d2 _ _ _ _ _ _
      (sfZoneCore_mheap_free_cap hes hraw hFreeCore) fun () m3 hm3 => ?_
    refine ⟨d.es, d.cap, 0#64, SfZoneCore rt H1 (AllocMap.erase raw d.es) ⋆ F,
      by fperm hm3, fun m4 hm4 => ?_⟩
    have hRawPres : ∀ q, (∀ mF0, F mF0 → q ∈ mF0) → (AllocMap.erase raw d.es) q = raw q := by
      intro q hq
      have hne : q ≠ d.es := fun heq => by
        subst heq
        exact sep_disj_base_t (by fperm hm : (d.mem mp raw ⋆ (F ⋆ SfZoneCore rt H raw)) m)
          (fun _ hx => d.es_mem_of_ne hes hx) hq
      exact AllocMap.erase_ne raw hne
    exact hK H1 (AllocMap.erase raw d.es) m4 hLe1 hOwn1 hRawPres (by fperm hm4)

private theorem sfZoneCore_exprPsetDestroy_step {rt sp : BitVec 64} {S_prot : BitVec 64 → Prop}
    {d : SfExprPsetDesc} {tail : List (BitVec 64)} {H : LkHeapMap} {raw : RawMap}
    {F : Mem 64 → Prop} {m : Mem 64} {K : Post []}
    (hOwn : OwnedDropChainZone S_prot H (d.ptrs ++ tail))
    (hm : (SfZoneCore rt H raw ⋆ d.mem sp raw ⋆ F) m)
    (hK : ∀ (H' : LkHeapMap) (raw' : RawMap) (m' : Mem 64),
      LkHeapLeOn S_prot H H' → OwnedDropChainZone S_prot H' tail →
      (∀ q, (∀ mF, F mF → q ∈ mF) → raw' q = raw q) →
      (SfZoneCore rt H' raw' ⋆ lkExprPsetMem sp 0#64 0#64 0#64 ⋆ F) m' → K () m') :
    lkCps lkExprPsetDestroyDisjSpec (rt, sp, ()) K m := by
  dsimp only [lkExprPsetDestroyDisjSpec, lkExprPsetClearDisjSpec, lkCps]
  obtain ⟨mZH, mF, hu, hd, hZH, hFm⟩ := sep_iff.mp (by fperm hm :
    ((SfZoneCore rt H raw ⋆ d.mem sp raw) ⋆ F) m)
  obtain ⟨mZ, mD, hu2, hd2, hZ, hDm⟩ := sep_iff.mp hZH
  unfold SfExprPsetDesc.mem at hDm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hDm; rcases hDm with ⟨hsl, hmSp⟩
    have hptrs : d.ptrs = [] := by simp [SfExprPsetDesc.ptrs, hsl, sfExprPsetSlotsPtrs]
    rw [hptrs, List.nil_append] at hOwn
    have hm1 : (lkExprPsetMem sp 0#64 d.cap d.len ⋆ (SfZoneCore rt H raw ⋆ F)) m :=
      by fperm (sep_iff.mpr ⟨mZH, mF, hu, hd, sep_iff.mpr ⟨mZ, mD, hu2, hd2, hZ, hmSp⟩, hFm⟩)
    refine ⟨0#64, d.cap, d.len, SfZoneCore rt H raw ⋆ F, hm1, ?_⟩
    simp only [↓reduceIte]
    refine fun m1 hm1' => ⟨0#64, d.cap, 0#64, SfZoneCore rt H raw ⋆ F, hm1', ?_⟩
    simp only [↓reduceIte]
    exact fun m2 hm2 => hK H raw m2 (LkHeapLeOn.refl S_prot H) hOwn (fun _ _ => rfl) (by fperm hm2)
  · rw [ite_eq_right hes] at hDm
    rcases hDm with ⟨hsl, hfit, hle, _, hcap, hraw, hsp⟩
    have hmFull : (SfZoneCore rt H raw ⋆
        (lkExprPsetMem sp d.es d.cap d.len ⋆ lkExprPsetSlotsMem d.es d.slots ⋆
         region (d.es + BitVec.ofNat 64 (d.cap.toNat * 32)) (d.allocSz - d.cap.toNat * 32)) ⋆
        F) m :=
      sep_iff.mpr ⟨mZH, mF, hu, hd, sep_iff.mpr ⟨mZ, mD, hu2, hd2, hZ, hsp⟩, hFm⟩
    refine ⟨d.es, d.cap, d.len, _, by fperm hmFull, ?_⟩
    rw [ite_eq_right hes]; refine ⟨d.slots, hsl, hfit, ?_⟩
    have hmLoop : (SfZoneCore rt H raw ⋆ region d.es (0 * 32) ⋆
        lkExprPsetSlotsMem (d.es + BitVec.ofNat 64 (0 * 32)) d.slots ⋆
        (lkExprPsetMem sp d.es d.cap d.len ⋆
         region (d.es + BitVec.ofNat 64 (d.cap.toNat * 32)) (d.allocSz - d.cap.toNat * 32) ⋆
         F)) m := by
      simp only [Nat.zero_mul, region_zero, BitVec.add_zero]
      fperm hmFull
    refine lkExprPsetClearDisjLoop_zone 0 d.slots H m _ (by omega) hOwn hmLoop
      fun H1 m1 hLe1 hOwn1 hm1 => ?_
    have hm1u : (cell64 (sp + 16#64) d.len ⋆
        (cell64 sp d.es ⋆ cell64 (sp + 8#64) d.cap ⋆
         SfZoneCore rt H1 raw ⋆ region d.es (d.cap.toNat * 32) ⋆
         region (d.es + BitVec.ofNat 64 (d.cap.toNat * 32)) (d.allocSz - d.cap.toNat * 32) ⋆
         F)) m1 := by
      rw [Nat.zero_add, hsl] at hm1; unfold lkExprPsetMem at hm1; fperm hm1
    refine ⟨d.len, _, hm1u, fun m2 hm2 => ?_⟩
    have hm2' : (lkExprPsetMem sp d.es d.cap 0#64 ⋆
        (SfZoneCore rt H1 raw ⋆ region d.es (d.cap.toNat * 32) ⋆
         region (d.es + BitVec.ofNat 64 (d.cap.toNat * 32)) (d.allocSz - d.cap.toNat * 32) ⋆
         F)) m2 := by
      unfold lkExprPsetMem; fperm hm2
    refine ⟨d.es, d.cap, 0#64, _, hm2', ?_⟩
    rw [ite_eq_right hes]
    have hMg : (region d.es (d.cap.toNat * 32) ⋆
        region (d.es + BitVec.ofNat 64 (d.cap.toNat * 32)) (d.allocSz - d.cap.toNat * 32)) =
        region d.es d.allocSz :=
      region_merge_eq (by omega) hcap
    have hFreeCore : (SfZoneCore rt H1 raw ⋆ region d.es d.allocSz ⋆
        (lkExprPsetMem sp d.es d.cap 0#64 ⋆ F)) m2 := by
      have t : ((region d.es (d.cap.toNat * 32) ⋆
          region (d.es + BitVec.ofNat 64 (d.cap.toNat * 32)) (d.allocSz - d.cap.toNat * 32)) ⋆
          (SfZoneCore rt H1 raw ⋆ lkExprPsetMem sp d.es d.cap 0#64 ⋆ F)) m2 := by fperm hm2'
      rw [hMg] at t; fperm t
    refine c0MheapFreeSpec_mono_d2 _ _ _ _ _ _
      (sfZoneCore_mheap_free_cap hes hraw hFreeCore) fun () m3 hm3 => ?_
    refine ⟨d.es, d.cap, 0#64, SfZoneCore rt H1 (AllocMap.erase raw d.es) ⋆ F,
      by fperm hm3, fun m4 hm4 => ?_⟩
    have hRawPres : ∀ q, (∀ mF0, F mF0 → q ∈ mF0) → (AllocMap.erase raw d.es) q = raw q := by
      intro q hq
      have hne : q ≠ d.es := fun heq => by
        subst heq
        exact sep_disj_base_t (by fperm hm : (d.mem sp raw ⋆ (F ⋆ SfZoneCore rt H raw)) m)
          (fun _ hx => d.es_mem_of_ne hes hx) hq
      exact AllocMap.erase_ne raw hne
    exact hK H1 (AllocMap.erase raw d.es) m4 hLe1 hOwn1 hRawPres (by fperm hm4)

private theorem sfZoneCore_tcStateDestroy_pop_sem (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt stRaw pool envPtr : BitVec 64} {d : SfTcStateDesc} {H : LkHeapMap} {raw : RawMap}
    {S_prot : BitVec 64 → Prop} {P : Mem 64 → Prop} {m : Mem 64}
    (hCore : (SfZoneCore rt H raw ⋆ d.mem stRaw rt pool envPtr raw ⋆ P) m)
    (hOwn : OwnedDropChainZone S_prot H d.ptrs) :
    sfTcStateDestroyRealSpec (stRaw, ()) m
      (fun () m' => ∃ (H' : LkHeapMap) (raw' : RawMap),
        LkHeapLeOn S_prot H H' ∧
        (∀ q, (q = stRaw ∨ ∀ mP, P mP → q ∈ mP) → raw' q = raw q) ∧
        (SfZoneCore rt H' raw' ⋆ region stRaw 216 ⋆ P) m')
      (fun _ _ _ _ => False) := by
  unfold sfTcStateDestroyRealSpec
  refine lk_tc_state_destroy_gen_wp sfTcDestRealEnv lkNgenDestroyDisjSpec_mono_t
    lkExprMapDestroyDisjSpec_mono lkExprPsetDestroyDisjSpec_mono
    (fun xs m Q X h => ⟨Or.inl rfl, rfl, rfl, sfL1WpEnv_has_ngen_destroy_disj_t hnd xs m Q X h⟩)
    (fun xs m Q X h =>
      ⟨Or.inr (Or.inl rfl), rfl, rfl, sfL1WpEnv_has_expr_map_destroy_disj hnd xs m Q X h⟩)
    (fun xs m Q X h =>
      ⟨Or.inr (Or.inr rfl), rfl, rfl, sfL1WpEnv_has_expr_pset_destroy_disj hnd xs m Q X h⟩)
    (stRaw, ()) m _ _ ?_
  let Hdr := cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
    lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ cell64 (stRaw + 208#64) d.envVer
  have hHdrBase : ∀ mH, Hdr mH → stRaw ∈ mH := fun _ hh =>
    sep_mem_of_left (by
      dsimp only [Hdr] at hh
      fperm hh : (cell64 stRaw rt ⋆ (cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
        lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ cell64 (stRaw + 208#64) d.envVer)) _)
      fun _ => cell64_mem_base
  have hKeepIn : ∀ {FA : Mem 64 → Prop} (Q0 : Mem 64 → Prop),
      (∀ mX, FA mX → (Hdr ⋆ P ⋆ Q0) mX) →
      ∀ q, (q = stRaw ∨ ∀ mP, P mP → q ∈ mP) → ∀ mX, FA mX → q ∈ mX := fun Q0 hQ0 q hq mX hmX => by
    have hm' := hQ0 mX hmX
    rcases hq with rfl | hqP
    · exact sep_mem_of_left (by fperm hm' : (Hdr ⋆ (P ⋆ Q0)) mX) hHdrBase
    · exact sep_mem_of_left (by fperm hm' : (P ⋆ (Hdr ⋆ Q0)) mX) hqP
  have hPresMap : ∀ (dM : SfExprMapDesc) (mp : BitVec 64) {rA rB : RawMap}
      {FA Rrest Rcur : Mem 64 → Prop} {mX : Mem 64},
      (∀ q, (∀ mF, FA mF → q ∈ mF) → rB q = rA q) →
      (∀ mF, FA mF → (dM.mem mp rA ⋆ Rrest) mF) →
      (dM.mem mp rA ⋆ Rcur) mX → (dM.mem mp rB ⋆ Rcur) mX := fun dM mp {_ _ _ _ _ _} hr hIn hX =>
    sep_mono (fun _ h => dM.preserve_raw (fun hne => hr dM.es fun mF hmF =>
      sep_mem_of_left (hIn mF hmF) fun _ hdM => dM.es_mem_of_ne hne hdM) h) hX
  have hPresSet : ∀ (dS : SfExprPsetDesc) (sp : BitVec 64) {rA rB : RawMap}
      {FA Rrest Rcur : Mem 64 → Prop} {mX : Mem 64},
      (∀ q, (∀ mF, FA mF → q ∈ mF) → rB q = rA q) →
      (∀ mF, FA mF → (dS.mem sp rA ⋆ Rrest) mF) →
      (dS.mem sp rA ⋆ Rcur) mX → (dS.mem sp rB ⋆ Rcur) mX := fun dS sp {_ _ _ _ _ _} hr hIn hX =>
    sep_mono (fun _ h => dS.preserve_raw (fun hne => hr dS.es fun mF hmF =>
      sep_mem_of_left (hIn mF hmF) fun _ hdS => dS.es_mem_of_ne hne hdS) h) hX
  unfold SfTcStateDesc.mem at hCore
  refine ⟨rt, _, by fperm hCore, d.ngPfx, d.ngIdx, _, by fperm hCore, fun m1 hm1 => ?_⟩
  have hOwn0 : OwnedDropChainZone S_prot H
      (d.ngPfx :: (d.c0.ptrs ++ (d.c1.ptrs ++ (d.c2.ptrs ++ (d.c3.ptrs ++
        (d.c4.ptrs ++ (d.s0.ptrs ++ (d.s1.ptrs ++ [])))))))) := by
    simpa [SfTcStateDesc.ptrs, List.append_assoc] using hOwn
  refine lkDecDisj_dropOne (by fperm hm1 : (SfZoneCore rt H raw ⋆ _) m1) hOwn0
    fun _ H1 m2 hLe1 hOwn1 hm2 => ?_
  -- Step c0
  refine sfZoneCore_exprMapDestroy_step hOwn1
    (by dsimp only [Hdr]; fperm hm2 :
      (SfZoneCore rt H1 raw ⋆ d.c0.mem (stRaw + 40#64) raw ⋆
       (Hdr ⋆ P ⋆ d.c1.mem (stRaw + 64#64) raw ⋆ d.c2.mem (stRaw + 88#64) raw ⋆
        d.c3.mem (stRaw + 112#64) raw ⋆ d.c4.mem (stRaw + 136#64) raw ⋆
        d.s0.mem (stRaw + 160#64) raw ⋆ d.s1.mem (stRaw + 184#64) raw)) m2)
    fun H2 r2 m3 hLe2 hOwn2 hr2 hm3 => ?_
  have hrK2 : ∀ q, (q = stRaw ∨ ∀ mP, P mP → q ∈ mP) → r2 q = raw q := fun q hq =>
    hr2 q (hKeepIn (d.c1.mem (stRaw + 64#64) raw ⋆ d.c2.mem (stRaw + 88#64) raw ⋆
      d.c3.mem (stRaw + 112#64) raw ⋆ d.c4.mem (stRaw + 136#64) raw ⋆
      d.s0.mem (stRaw + 160#64) raw ⋆ d.s1.mem (stRaw + 184#64) raw) (fun _ h => by fperm h) q hq)
  let M0 := lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64
  have hm3' : (SfZoneCore rt H2 r2 ⋆ d.c1.mem (stRaw + 64#64) r2 ⋆
      (Hdr ⋆ P ⋆ M0 ⋆ d.c2.mem (stRaw + 88#64) r2 ⋆ d.c3.mem (stRaw + 112#64) r2 ⋆
       d.c4.mem (stRaw + 136#64) r2 ⋆ d.s0.mem (stRaw + 160#64) r2 ⋆
       d.s1.mem (stRaw + 184#64) r2)) m3 := by
    have p1 := hPresMap d.c1 (stRaw + 64#64) hr2
      (Rrest := Hdr ⋆ P ⋆ d.c2.mem (stRaw + 88#64) raw ⋆ d.c3.mem (stRaw + 112#64) raw ⋆
        d.c4.mem (stRaw + 136#64) raw ⋆ d.s0.mem (stRaw + 160#64) raw ⋆
        d.s1.mem (stRaw + 184#64) raw)
      (Rcur := SfZoneCore rt H2 r2 ⋆ M0 ⋆ Hdr ⋆ P ⋆ d.c2.mem (stRaw + 88#64) raw ⋆
        d.c3.mem (stRaw + 112#64) raw ⋆ d.c4.mem (stRaw + 136#64) raw ⋆
        d.s0.mem (stRaw + 160#64) raw ⋆ d.s1.mem (stRaw + 184#64) raw)
      (fun _ h => by fperm h) (by dsimp only [M0]; fperm hm3)
    have p2 := hPresMap d.c2 (stRaw + 88#64) hr2
      (Rrest := Hdr ⋆ P ⋆ d.c1.mem (stRaw + 64#64) raw ⋆ d.c3.mem (stRaw + 112#64) raw ⋆
        d.c4.mem (stRaw + 136#64) raw ⋆ d.s0.mem (stRaw + 160#64) raw ⋆
        d.s1.mem (stRaw + 184#64) raw)
      (Rcur := SfZoneCore rt H2 r2 ⋆ M0 ⋆ Hdr ⋆ P ⋆ d.c1.mem (stRaw + 64#64) r2 ⋆
        d.c3.mem (stRaw + 112#64) raw ⋆ d.c4.mem (stRaw + 136#64) raw ⋆
        d.s0.mem (stRaw + 160#64) raw ⋆ d.s1.mem (stRaw + 184#64) raw)
      (fun _ h => by fperm h) (by fperm p1)
    have p3 := hPresMap d.c3 (stRaw + 112#64) hr2
      (Rrest := Hdr ⋆ P ⋆ d.c1.mem (stRaw + 64#64) raw ⋆ d.c2.mem (stRaw + 88#64) raw ⋆
        d.c4.mem (stRaw + 136#64) raw ⋆ d.s0.mem (stRaw + 160#64) raw ⋆
        d.s1.mem (stRaw + 184#64) raw)
      (Rcur := SfZoneCore rt H2 r2 ⋆ M0 ⋆ Hdr ⋆ P ⋆ d.c1.mem (stRaw + 64#64) r2 ⋆
        d.c2.mem (stRaw + 88#64) r2 ⋆ d.c4.mem (stRaw + 136#64) raw ⋆
        d.s0.mem (stRaw + 160#64) raw ⋆ d.s1.mem (stRaw + 184#64) raw)
      (fun _ h => by fperm h) (by fperm p2)
    have p4 := hPresMap d.c4 (stRaw + 136#64) hr2
      (Rrest := Hdr ⋆ P ⋆ d.c1.mem (stRaw + 64#64) raw ⋆ d.c2.mem (stRaw + 88#64) raw ⋆
        d.c3.mem (stRaw + 112#64) raw ⋆ d.s0.mem (stRaw + 160#64) raw ⋆
        d.s1.mem (stRaw + 184#64) raw)
      (Rcur := SfZoneCore rt H2 r2 ⋆ M0 ⋆ Hdr ⋆ P ⋆ d.c1.mem (stRaw + 64#64) r2 ⋆
        d.c2.mem (stRaw + 88#64) r2 ⋆ d.c3.mem (stRaw + 112#64) r2 ⋆
        d.s0.mem (stRaw + 160#64) raw ⋆ d.s1.mem (stRaw + 184#64) raw)
      (fun _ h => by fperm h) (by fperm p3)
    have p5 := hPresSet d.s0 (stRaw + 160#64) hr2
      (Rrest := Hdr ⋆ P ⋆ d.c1.mem (stRaw + 64#64) raw ⋆ d.c2.mem (stRaw + 88#64) raw ⋆
        d.c3.mem (stRaw + 112#64) raw ⋆ d.c4.mem (stRaw + 136#64) raw ⋆
        d.s1.mem (stRaw + 184#64) raw)
      (Rcur := SfZoneCore rt H2 r2 ⋆ M0 ⋆ Hdr ⋆ P ⋆ d.c1.mem (stRaw + 64#64) r2 ⋆
        d.c2.mem (stRaw + 88#64) r2 ⋆ d.c3.mem (stRaw + 112#64) r2 ⋆
        d.c4.mem (stRaw + 136#64) r2 ⋆ d.s1.mem (stRaw + 184#64) raw)
      (fun _ h => by fperm h) (by fperm p4)
    have p6 := hPresSet d.s1 (stRaw + 184#64) hr2
      (Rrest := Hdr ⋆ P ⋆ d.c1.mem (stRaw + 64#64) raw ⋆ d.c2.mem (stRaw + 88#64) raw ⋆
        d.c3.mem (stRaw + 112#64) raw ⋆ d.c4.mem (stRaw + 136#64) raw ⋆
        d.s0.mem (stRaw + 160#64) raw)
      (Rcur := SfZoneCore rt H2 r2 ⋆ M0 ⋆ Hdr ⋆ P ⋆ d.c1.mem (stRaw + 64#64) r2 ⋆
        d.c2.mem (stRaw + 88#64) r2 ⋆ d.c3.mem (stRaw + 112#64) r2 ⋆
        d.c4.mem (stRaw + 136#64) r2 ⋆ d.s0.mem (stRaw + 160#64) r2)
      (fun _ h => by fperm h) (by fperm p5)
    fperm p6
  -- Step c1
  refine sfZoneCore_exprMapDestroy_step hOwn2 hm3' fun H3 r3 m4 hLe3 hOwn3 hr3 hm4 => ?_
  have hrK3 : ∀ q, (q = stRaw ∨ ∀ mP, P mP → q ∈ mP) → r3 q = raw q := fun q hq =>
    (hr3 q (hKeepIn (M0 ⋆ d.c2.mem (stRaw + 88#64) r2 ⋆ d.c3.mem (stRaw + 112#64) r2 ⋆
      d.c4.mem (stRaw + 136#64) r2 ⋆ d.s0.mem (stRaw + 160#64) r2 ⋆
      d.s1.mem (stRaw + 184#64) r2) (fun _ h => by fperm h) q hq)).trans (hrK2 q hq)
  let M1 := lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64
  have hm4' : (SfZoneCore rt H3 r3 ⋆ d.c2.mem (stRaw + 88#64) r3 ⋆
      (Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ d.c3.mem (stRaw + 112#64) r3 ⋆ d.c4.mem (stRaw + 136#64) r3 ⋆
       d.s0.mem (stRaw + 160#64) r3 ⋆ d.s1.mem (stRaw + 184#64) r3)) m4 := by
    have p2 := hPresMap d.c2 (stRaw + 88#64) hr3
      (Rrest := Hdr ⋆ P ⋆ M0 ⋆ d.c3.mem (stRaw + 112#64) r2 ⋆ d.c4.mem (stRaw + 136#64) r2 ⋆
        d.s0.mem (stRaw + 160#64) r2 ⋆ d.s1.mem (stRaw + 184#64) r2)
      (Rcur := SfZoneCore rt H3 r3 ⋆ M1 ⋆ Hdr ⋆ P ⋆ M0 ⋆ d.c3.mem (stRaw + 112#64) r2 ⋆
        d.c4.mem (stRaw + 136#64) r2 ⋆ d.s0.mem (stRaw + 160#64) r2 ⋆
        d.s1.mem (stRaw + 184#64) r2)
      (fun _ h => by fperm h) (by dsimp only [M1]; fperm hm4)
    have p3 := hPresMap d.c3 (stRaw + 112#64) hr3
      (Rrest := Hdr ⋆ P ⋆ M0 ⋆ d.c2.mem (stRaw + 88#64) r2 ⋆ d.c4.mem (stRaw + 136#64) r2 ⋆
        d.s0.mem (stRaw + 160#64) r2 ⋆ d.s1.mem (stRaw + 184#64) r2)
      (Rcur := SfZoneCore rt H3 r3 ⋆ M1 ⋆ Hdr ⋆ P ⋆ M0 ⋆ d.c2.mem (stRaw + 88#64) r3 ⋆
        d.c4.mem (stRaw + 136#64) r2 ⋆ d.s0.mem (stRaw + 160#64) r2 ⋆
        d.s1.mem (stRaw + 184#64) r2)
      (fun _ h => by fperm h) (by fperm p2)
    have p4 := hPresMap d.c4 (stRaw + 136#64) hr3
      (Rrest := Hdr ⋆ P ⋆ M0 ⋆ d.c2.mem (stRaw + 88#64) r2 ⋆ d.c3.mem (stRaw + 112#64) r2 ⋆
        d.s0.mem (stRaw + 160#64) r2 ⋆ d.s1.mem (stRaw + 184#64) r2)
      (Rcur := SfZoneCore rt H3 r3 ⋆ M1 ⋆ Hdr ⋆ P ⋆ M0 ⋆ d.c2.mem (stRaw + 88#64) r3 ⋆
        d.c3.mem (stRaw + 112#64) r3 ⋆ d.s0.mem (stRaw + 160#64) r2 ⋆
        d.s1.mem (stRaw + 184#64) r2)
      (fun _ h => by fperm h) (by fperm p3)
    have p5 := hPresSet d.s0 (stRaw + 160#64) hr3
      (Rrest := Hdr ⋆ P ⋆ M0 ⋆ d.c2.mem (stRaw + 88#64) r2 ⋆ d.c3.mem (stRaw + 112#64) r2 ⋆
        d.c4.mem (stRaw + 136#64) r2 ⋆ d.s1.mem (stRaw + 184#64) r2)
      (Rcur := SfZoneCore rt H3 r3 ⋆ M1 ⋆ Hdr ⋆ P ⋆ M0 ⋆ d.c2.mem (stRaw + 88#64) r3 ⋆
        d.c3.mem (stRaw + 112#64) r3 ⋆ d.c4.mem (stRaw + 136#64) r3 ⋆
        d.s1.mem (stRaw + 184#64) r2)
      (fun _ h => by fperm h) (by fperm p4)
    have p6 := hPresSet d.s1 (stRaw + 184#64) hr3
      (Rrest := Hdr ⋆ P ⋆ M0 ⋆ d.c2.mem (stRaw + 88#64) r2 ⋆ d.c3.mem (stRaw + 112#64) r2 ⋆
        d.c4.mem (stRaw + 136#64) r2 ⋆ d.s0.mem (stRaw + 160#64) r2)
      (Rcur := SfZoneCore rt H3 r3 ⋆ M1 ⋆ Hdr ⋆ P ⋆ M0 ⋆ d.c2.mem (stRaw + 88#64) r3 ⋆
        d.c3.mem (stRaw + 112#64) r3 ⋆ d.c4.mem (stRaw + 136#64) r3 ⋆
        d.s0.mem (stRaw + 160#64) r3)
      (fun _ h => by fperm h) (by fperm p5)
    fperm p6
  -- Step c2
  refine sfZoneCore_exprMapDestroy_step hOwn3 hm4' fun H4 r4 m5 hLe4 hOwn4 hr4 hm5 => ?_
  have hrK4 : ∀ q, (q = stRaw ∨ ∀ mP, P mP → q ∈ mP) → r4 q = raw q := fun q hq =>
    (hr4 q (hKeepIn (M0 ⋆ M1 ⋆ d.c3.mem (stRaw + 112#64) r3 ⋆ d.c4.mem (stRaw + 136#64) r3 ⋆
      d.s0.mem (stRaw + 160#64) r3 ⋆ d.s1.mem (stRaw + 184#64) r3)
      (fun _ h => by fperm h) q hq)).trans (hrK3 q hq)
  let M2 := lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64
  have hm5' : (SfZoneCore rt H4 r4 ⋆ d.c3.mem (stRaw + 112#64) r4 ⋆
      (Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ M2 ⋆ d.c4.mem (stRaw + 136#64) r4 ⋆
       d.s0.mem (stRaw + 160#64) r4 ⋆ d.s1.mem (stRaw + 184#64) r4)) m5 := by
    have p3 := hPresMap d.c3 (stRaw + 112#64) hr4
      (Rrest := Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ d.c4.mem (stRaw + 136#64) r3 ⋆
        d.s0.mem (stRaw + 160#64) r3 ⋆ d.s1.mem (stRaw + 184#64) r3)
      (Rcur := SfZoneCore rt H4 r4 ⋆ M2 ⋆ Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ d.c4.mem (stRaw + 136#64) r3 ⋆
        d.s0.mem (stRaw + 160#64) r3 ⋆ d.s1.mem (stRaw + 184#64) r3)
      (fun _ h => by fperm h) (by dsimp only [M2]; fperm hm5)
    have p4 := hPresMap d.c4 (stRaw + 136#64) hr4
      (Rrest := Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ d.c3.mem (stRaw + 112#64) r3 ⋆
        d.s0.mem (stRaw + 160#64) r3 ⋆ d.s1.mem (stRaw + 184#64) r3)
      (Rcur := SfZoneCore rt H4 r4 ⋆ M2 ⋆ Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ d.c3.mem (stRaw + 112#64) r4 ⋆
        d.s0.mem (stRaw + 160#64) r3 ⋆ d.s1.mem (stRaw + 184#64) r3)
      (fun _ h => by fperm h) (by fperm p3)
    have p5 := hPresSet d.s0 (stRaw + 160#64) hr4
      (Rrest := Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ d.c3.mem (stRaw + 112#64) r3 ⋆
        d.c4.mem (stRaw + 136#64) r3 ⋆ d.s1.mem (stRaw + 184#64) r3)
      (Rcur := SfZoneCore rt H4 r4 ⋆ M2 ⋆ Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ d.c3.mem (stRaw + 112#64) r4 ⋆
        d.c4.mem (stRaw + 136#64) r4 ⋆ d.s1.mem (stRaw + 184#64) r3)
      (fun _ h => by fperm h) (by fperm p4)
    have p6 := hPresSet d.s1 (stRaw + 184#64) hr4
      (Rrest := Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ d.c3.mem (stRaw + 112#64) r3 ⋆
        d.c4.mem (stRaw + 136#64) r3 ⋆ d.s0.mem (stRaw + 160#64) r3)
      (Rcur := SfZoneCore rt H4 r4 ⋆ M2 ⋆ Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ d.c3.mem (stRaw + 112#64) r4 ⋆
        d.c4.mem (stRaw + 136#64) r4 ⋆ d.s0.mem (stRaw + 160#64) r4)
      (fun _ h => by fperm h) (by fperm p5)
    fperm p6
  -- Step c3
  refine sfZoneCore_exprMapDestroy_step hOwn4 hm5' fun H5 r5 m6 hLe5 hOwn5 hr5 hm6 => ?_
  have hrK5 : ∀ q, (q = stRaw ∨ ∀ mP, P mP → q ∈ mP) → r5 q = raw q := fun q hq =>
    (hr5 q (hKeepIn (M0 ⋆ M1 ⋆ M2 ⋆ d.c4.mem (stRaw + 136#64) r4 ⋆
      d.s0.mem (stRaw + 160#64) r4 ⋆ d.s1.mem (stRaw + 184#64) r4)
      (fun _ h => by fperm h) q hq)).trans (hrK4 q hq)
  let M3 := lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64
  have hm6' : (SfZoneCore rt H5 r5 ⋆ d.c4.mem (stRaw + 136#64) r5 ⋆
      (Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ d.s0.mem (stRaw + 160#64) r5 ⋆
       d.s1.mem (stRaw + 184#64) r5)) m6 := by
    have p4 := hPresMap d.c4 (stRaw + 136#64) hr5
      (Rrest := Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ M2 ⋆ d.s0.mem (stRaw + 160#64) r4 ⋆
        d.s1.mem (stRaw + 184#64) r4)
      (Rcur := SfZoneCore rt H5 r5 ⋆ M3 ⋆ Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ M2 ⋆
        d.s0.mem (stRaw + 160#64) r4 ⋆ d.s1.mem (stRaw + 184#64) r4)
      (fun _ h => by fperm h) (by dsimp only [M3]; fperm hm6)
    have p5 := hPresSet d.s0 (stRaw + 160#64) hr5
      (Rrest := Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ M2 ⋆ d.c4.mem (stRaw + 136#64) r4 ⋆
        d.s1.mem (stRaw + 184#64) r4)
      (Rcur := SfZoneCore rt H5 r5 ⋆ M3 ⋆ Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ M2 ⋆
        d.c4.mem (stRaw + 136#64) r5 ⋆ d.s1.mem (stRaw + 184#64) r4)
      (fun _ h => by fperm h) (by fperm p4)
    have p6 := hPresSet d.s1 (stRaw + 184#64) hr5
      (Rrest := Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ M2 ⋆ d.c4.mem (stRaw + 136#64) r4 ⋆
        d.s0.mem (stRaw + 160#64) r4)
      (Rcur := SfZoneCore rt H5 r5 ⋆ M3 ⋆ Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ M2 ⋆
        d.c4.mem (stRaw + 136#64) r5 ⋆ d.s0.mem (stRaw + 160#64) r5)
      (fun _ h => by fperm h) (by fperm p5)
    fperm p6
  -- Step c4
  refine sfZoneCore_exprMapDestroy_step hOwn5 hm6' fun H6 r6 m7 hLe6 hOwn6 hr6 hm7 => ?_
  have hrK6 : ∀ q, (q = stRaw ∨ ∀ mP, P mP → q ∈ mP) → r6 q = raw q := fun q hq =>
    (hr6 q (hKeepIn (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ d.s0.mem (stRaw + 160#64) r5 ⋆
      d.s1.mem (stRaw + 184#64) r5) (fun _ h => by fperm h) q hq)).trans (hrK5 q hq)
  let M4 := lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64
  have hm7' : (SfZoneCore rt H6 r6 ⋆ d.s0.mem (stRaw + 160#64) r6 ⋆
      (Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ d.s1.mem (stRaw + 184#64) r6)) m7 := by
    have p5 := hPresSet d.s0 (stRaw + 160#64) hr6
      (Rrest := Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ d.s1.mem (stRaw + 184#64) r5)
      (Rcur := SfZoneCore rt H6 r6 ⋆ M4 ⋆ Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆
        d.s1.mem (stRaw + 184#64) r5)
      (fun _ h => by fperm h) (by dsimp only [M4]; fperm hm7)
    have p6 := hPresSet d.s1 (stRaw + 184#64) hr6
      (Rrest := Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ d.s0.mem (stRaw + 160#64) r5)
      (Rcur := SfZoneCore rt H6 r6 ⋆ M4 ⋆ Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆
        d.s0.mem (stRaw + 160#64) r6)
      (fun _ h => by fperm h) (by fperm p5)
    fperm p6
  -- Step s0
  refine sfZoneCore_exprPsetDestroy_step hOwn6 hm7' fun H7 r7 m8 hLe7 hOwn7 hr7 hm8 => ?_
  have hrK7 : ∀ q, (q = stRaw ∨ ∀ mP, P mP → q ∈ mP) → r7 q = raw q := fun q hq =>
    (hr7 q (hKeepIn (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ d.s1.mem (stRaw + 184#64) r6)
      (fun _ h => by fperm h) q hq)).trans (hrK6 q hq)
  let S0 := lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64
  have hm8' : (SfZoneCore rt H7 r7 ⋆ d.s1.mem (stRaw + 184#64) r7 ⋆
      (Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0)) m8 := by
    have p6 := hPresSet d.s1 (stRaw + 184#64) hr7
      (Rrest := Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4)
      (Rcur := SfZoneCore rt H7 r7 ⋆ S0 ⋆ Hdr ⋆ P ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4)
      (fun _ h => by fperm h) (by dsimp only [S0]; fperm hm8)
    fperm p6
  -- Step s1
  refine sfZoneCore_exprPsetDestroy_step hOwn7 hm8' fun H8 r8 m9 hLe8 _ hr8 hm9 => ?_
  have hrK8 : ∀ q, (q = stRaw ∨ ∀ mP, P mP → q ∈ mP) → r8 q = raw q := fun q hq =>
    (hr8 q (hKeepIn (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0)
      (fun _ h => by fperm h) q hq)).trans (hrK7 q hq)
  have hLeAll : LkHeapLeOn S_prot H H8 :=
    ((((((hLe1.trans hLe2).trans hLe3).trans hLe4).trans hLe5).trans hLe6).trans hLe7).trans hLe8
  refine ⟨envPtr, d.envVer, _, by dsimp only [Hdr] at hm9; fperm hm9, fun m10 hm10 => ?_⟩
  have hSt10 : (sfTcStateEmptyHdrMem stRaw rt pool 0#64 1#64 ⋆ (SfZoneCore rt H8 r8 ⋆ P)) m10 :=
    sep_mono (P := lkTcStateMem stRaw rt pool 0#64 1#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64)
      (fun _ hx => ⟨0#64, hx⟩)
      (by unfold lkTcStateMem; dsimp only [M0, M1, M2, M3, M4, S0] at hm10; fperm hm10)
  have hReg10 := sep_mono (fun _ hx => sfTcStateEmptyHdrMem_to_region hx) hSt10
  exact ⟨H8, r8, hLeAll, hrK8, by fperm hReg10⟩

public section

/-- **`0`-Hypothesis Populated-Cache `sfTcStateDestroyRealSpec` Preservation (`[P0-R2-1]`):**
proves unconditionally that real compiled `lk_tc_state_destroy.body` (`sfTcStateDestroyRealSpec`)
cleanly tears down ANY populated `d : SfTcStateDesc` (`c0..c4`/`s0..s1` populated + shared or owned
`ngPfx` tracked via `OwnedDropChainZone S_prot H d.ptrs`), preserving `SfZoneCore rt H' raw'`,
`LkHeapLeOn S_prot H H'`, `region stRaw 216`, `P`, and `raw' q = raw q` for `stRaw` and every
block in `P`! -/
theorem sfZoneCore_tcStateDestroy_pres_pop (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt stRaw pool envPtr : BitVec 64} {d : SfTcStateDesc} {H : LkHeapMap} {raw : RawMap}
    {S_prot : BitVec 64 → Prop} {P : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hCore : (SfZoneCore rt H raw ⋆ d.mem stRaw rt pool envPtr raw ⋆ P) m)
    (hOwn : OwnedDropChainZone S_prot H d.ptrs)
    (hDest : sfTcStateDestroyRealSpec (stRaw, ()) m Q (fun _ _ _ _ => False)) :
    sfTcStateDestroyRealSpec (stRaw, ()) m
      (fun () m' => Q () m' ∧ ∃ (H' : LkHeapMap) (raw' : RawMap),
        LkHeapLeOn S_prot H H' ∧
        (∀ q, (q = stRaw ∨ ∀ mP, P mP → q ∈ mP) → raw' q = raw q) ∧
        (SfZoneCore rt H' raw' ⋆ region stRaw 216 ⋆ P) m')
      (fun _ _ _ _ => False) :=
  sfTcStateDestroyRealSpec_conj (Q₁ := Q)
    (Q₂ := fun () m' => ∃ (H' : LkHeapMap) (raw' : RawMap),
      LkHeapLeOn S_prot H H' ∧
      (∀ q, (q = stRaw ∨ ∀ mP, P mP → q ∈ mP) → raw' q = raw q) ∧
      (SfZoneCore rt H' raw' ⋆ region stRaw 216 ⋆ P) m')
    hDest (sfZoneCore_tcStateDestroy_pop_sem hnd hCore hOwn)

/-! ## 5. Populated-Cache Inner `.inductDecl` Framing & Phase-1 Soundness (`[P0-R2-1]`) -/

/-- Separated non-`LkTcState` scratch frame for `lk_sf_ad_add_inductive_run` (`LkSfCtx`,
`LkSfIndTcOps`, and the 3 allocator padding tails), leaving the inner `LkTcState`'s `SfTcStateDesc`
existentially mutable (populated caches + shared `ngPfx` allowed!) in `sfOpsDenEnvFramedZoneIndPop`!
-/
@[expose] def SfIndCtxOpsFrameZone (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64) :
    Mem 64 → Prop :=
  (fun m => ∃ (c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
    lkSfCtxMem ctxRaw stRaw c1 c2 c3 c4 c5 m) ⋆
  lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
  sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw

/-- Populated-cache ownership witness for `d : SfTcStateDesc` relative to `H0`/`Roots`/`lkenv`:
`d.ptrs` (both `ngPfx` AND all occupied `c0..c4`/`s0..s1` cache key/val entries!) satisfies
`OwnedDropChainZone S_keep H d.ptrs` for a protected set `S_keep` preserving `HeapReach H0 Roots`
and every live `LkEnv` slot entry! -/
@[expose] def SfTcPopOwnedIn (d : SfTcStateDesc) (H H0 : LkHeapMap) (Roots : BitVec 64 → Prop)
    (lkenv : LkEnv) (slots : List LkEnvSlot) : Prop :=
  ∃ S_keep : BitVec 64 → Prop,
    OwnedDropChainZone S_keep H d.ptrs ∧
    (∀ q, HeapReach H0 Roots q → (∃ o, H0 q = some o) → S_keep q) ∧
    (∀ H' : LkHeapMap, LkHeapLeOn S_keep H H' →
      (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H' ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H' ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
      (∀ nm ci, lkenv.find? nm = some ci →
        ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
          LiveNameIn H' ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H' ent.cinfo ci))

/-- Populated-cache inner `.inductDecl` `denEnv` (`[P0-R2-1]`): existentially quantifies
`d : SfTcStateDesc` owning all 7 cache buffers (`c0..c4`/`s0..s1`) inside `mSt` disjoint from
`ExtFrame`/env/ctx/ops AND allowing populated cache entries + shared `ngPfx ∈ H` (`rc ≥ 1`)! -/
@[expose] def sfOpsDenEnvFramedZoneIndPop (rt pool : BitVec 64)
    (addrs : LkTcCallbackAddrs) (opsPtr stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop) (ExtFrame : Mem 64 → Prop)
    (kept : List (BitVec 64 × BitVec 64))
    (m : Mem 64) (envPtr : BitVec 64) (lkenv : LkEnv) : Prop :=
  ∃ (H : LkHeapMap) (raw : RawMap) (d : SfTcStateDesc) (errBuf pad : BitVec 32)
    (F : Mem 64 → Prop) (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32)
    (slots : List LkEnvSlot),
    LkHeapLeOn (HeapReach H0 Roots) H0 H ∧
    (∀ bp ∈ kept, raw bp.2 = some (allocCap bp.1.toNat)) ∧
    SfTcPopOwnedIn d H H0 Roots lkenv slots ∧
    (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
     d.mem stRaw rt pool envPtr raw ⋆
     SfIndCtxOpsFrameZone stRaw ctxRaw opsRaw pW pI pC pS pT pD ⋆
     lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
       addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
     ExtFrame ⋆ F) m

/-- Concrete `LkHeapDen` for inner `S_addInd` carrying populated-cache
`sfOpsDenEnvFramedZoneIndPop`! -/
@[expose] def sfOpsLkHeapDenFramedZoneIndPop (rt pool : BitVec 64)
    (addrs : LkTcCallbackAddrs) (opsPtr stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop) (ExtFrame : Mem 64 → Prop)
    (kept : List (BitVec 64 × BitVec 64))
    (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName) : LkHeapDen :=
  { (lkConcreteHeapDen rt).toLkHeapDenWith ((lkConcreteHeapDen rt).cvalHeapOf opsPtr)
      (fun m p v => ∃ H eE, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveExprIn H p eE ∧
        TrExprS env lkenv lps .empty eE v)
      (fun m p Δ => ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧
        LiveVLCtxIn env lkenv lps H m p Δ)
      (sfOpsDenEnvFramedZoneIndPop rt pool addrs opsPtr stRaw ctxRaw opsRaw pW pI pC pS pT pD
        H0 Roots ExtFrame kept) with
    denOwn := sfOpsDenOwnFramedZone rt addrs opsPtr H0 Roots
      (SfIndCtxOpsFrameZone stRaw ctxRaw opsRaw pW pI pC pS pT pD ⋆ ExtFrame) kept }

end

private theorem sfWriteOptU32_mono_t {a : BitVec 64} {e : BitVec 32} {m0 : Mem 64}
    {K1 K2 : Mem 64 → Prop} (hi : ∀ m', K1 m' → K2 m') (h : sfWriteOptU32 a e m0 K1) :
    sfWriteOptU32 a e m0 K2 := by
  dsimp only [sfWriteOptU32] at h ⊢
  by_cases ha : a = 0#64
  · rw [ite_eq_left ha] at h ⊢; exact hi _ h
  · rw [ite_eq_right ha] at h ⊢; rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => hi _ (hk m' hm')⟩

private theorem indRun_sixCells_det_t (stRaw rt pool envPtr par pH pM pF : BitVec 64) :
    ∀ m1 m2 : Mem 64,
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
       cell64 (par + 8#64) pH ⋆ cell64 (par + 16#64) pM ⋆ cell64 (par + 24#64) pF) m1 →
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
       cell64 (par + 8#64) pH ⋆ cell64 (par + 16#64) pM ⋆ cell64 (par + 24#64) pF) m2 →
      m1 = m2 :=
  fun _ _ =>
    sep_det (fun _ _ => sep_det (fun _ _ => sep_det (fun _ _ => sep_det
      (fun _ _ => sep_det (fun _ _ h1 h2 => h1.symm.trans h2) (fun _ _ h1 h2 => h1.symm.trans h2))
      (fun _ _ h1 h2 => h1.symm.trans h2)) (fun _ _ h1 h2 => h1.symm.trans h2))
      (fun _ _ h1 h2 => h1.symm.trans h2)) (fun _ _ h1 h2 => h1.symm.trans h2)

private theorem liveCtor_hdr_tag_det_t {rt p : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    {hdr : LeanObjHdr} {Rh : Mem 64 → Prop}
    (htagLt : tag < 256) (hInv : LkLiveHeapInv rt H m)
    (hCtor : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hH : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m) : hdr.tag = BitVec.ofNat 8 tag := by
  rcases hCtor with ⟨_, _, ⟨o, ho, htag, _, _⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F, hF⟩ := lkLiveHeapInv_obj_sep hInv ho
    dsimp only [LkHeapObj.atPtr] at hF; rw [sep_assoc] at hF
    have hEq := upHdrAt_det ⟨Rh, hH⟩ ⟨_, hF⟩
    rw [hEq]; apply BitVec.eq_of_toNat_eq
    rw [htag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htagLt]
  · cases hp

private theorem lkSfAdAddInductiveSpec_mono_t {S_mal : Spec [i64, i64] [i64]}
    {S_free : Spec [i64, i64] []} {S_stInit : Spec [i64, i64, i64, i64] [i32]}
    {S_run : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (hMal : SpecMono S_mal) (hFr : SpecMono S_free) (hInit : SpecMono S_stInit)
    (hRun : SpecMono S_run) :
    SpecMono (lkSfAdAddInductiveSpec S_mal S_free S_stInit S_run) := by
  rintro ⟨par, rt, pool, env, decl, outE, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfAdAddInductiveSpec, lkCps] at h ⊢
  by_cases h0 : par = 0#64 ∨ rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact sfWriteOptU32_mono_t (fun _ => hi _ _) h
  rw [ite_eq_right h0] at h ⊢
  refine hMal _ _ _ _ _ _ h fun ⟨st, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hst : st = 0#64
  · rw [ite_eq_left hst] at h1 ⊢; exact sfWriteOptU32_mono_t (fun _ => hi _ _) h1
  rw [ite_eq_right hst] at h1 ⊢
  refine hMal _ _ _ _ _ _ h1 fun ⟨cx, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases hcx : cx = 0#64
  · rw [ite_eq_left hcx] at h2 ⊢
    exact hFr _ _ _ _ _ _ h2 fun () _ h3 => sfWriteOptU32_mono_t (fun _ => hi _ _) h3
  rw [ite_eq_right hcx] at h2 ⊢
  refine hMal _ _ _ _ _ _ h2 fun ⟨op, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases hop : op = 0#64
  · rw [ite_eq_left hop] at h3 ⊢
    exact hFr _ _ _ _ _ _ h3 fun () _ h4 =>
      hFr _ _ _ _ _ _ h4 fun () _ h5 => sfWriteOptU32_mono_t (fun _ => hi _ _) h5
  rw [ite_eq_right hop] at h3 ⊢
  refine hInit _ _ _ _ _ _ h3 fun ⟨ok, ⟨⟩⟩ m4 h4 => ?_; dsimp only at h4 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h4 ⊢
    exact hFr _ _ _ _ _ _ h4 fun () _ h5 => hFr _ _ _ _ _ _ h5 fun () _ h6 =>
      hFr _ _ _ _ _ _ h6 fun () _ h7 => sfWriteOptU32_mono_t (fun _ => hi _ _) h7
  rw [ite_eq_right hok] at h4 ⊢
  exact hRun _ _ _ _ _ _ h4 fun ⟨rc, ⟨⟩⟩ m5 h5 => hi _ _ h5

private theorem lkSfAdAddInductiveRunSpec_mono_t {ro : RoState} {S_stDest : Spec [i64] []}
    {S_free : Spec [i64, i64] []} {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    (hStDM : SpecMono S_stDest) (hFrM : SpecMono S_free) (hAddM : SpecMono S_addInd) :
    SpecMono (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd) := by
  rintro ⟨par, st, cx, op, d, oe, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD, c0, c1, c2, c3, c4, c5,
     o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS, hT, hD, hm, hk⟩ hi
  refine ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS, hT, hD, hm, fun m1 hm1 => ?_⟩
  exact hAddM _ _ _ _ _ _ (hk m1 hm1) fun ⟨irc, ⟨⟩⟩ m2 ⟨inE, Ri, hm2, hd2⟩ =>
    ⟨inE, Ri, hm2, hStDM _ _ _ _ _ _ hd2 fun () _ h3 =>
      hFrM _ _ _ _ _ _ h3 fun () _ h4 => hFrM _ _ _ _ _ _ h4 fun () _ h5 =>
        hFrM _ _ _ _ _ _ h5 fun () _ h6 => sfWriteOptU32_mono_t (fun _ => hi _ _) h6⟩

private theorem indZonePop_teardown_step (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool envPtr opsPtr stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64}
    {addrs : LkTcCallbackAddrs} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {lkenv' : LkEnv} {inE : BitVec 32} {m6 : Mem 64} {Q : Post [i32]}
    (hst : stRaw ≠ 0#64) (hcx : ctxRaw ≠ 0#64) (hop : opsRaw ≠ 0#64)
    (hneCxOp : ctxRaw ≠ opsRaw) (hneStCx : stRaw ≠ ctxRaw) (hneStOp : stRaw ≠ opsRaw)
    (hKeptNe : ∀ bp ∈ kept, bp.2 ≠ stRaw ∧ bp.2 ≠ ctxRaw ∧ bp.2 ≠ opsRaw)
    (hKeptIn : ∀ bp ∈ kept, ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hDen6 : sfOpsDenEnvFramedZoneIndPop rt pool addrs opsPtr stRaw ctxRaw opsRaw
      pW pI pC pS pT pD H0 Roots ExtFrame
      ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) m6 envPtr lkenv')
    (hd6 : lkCps sfTcStateDestroyRealSpec (stRaw, ()) (fun () =>
      lkCps c0MheapFreeSpec (rt, opsRaw, ()) (fun () =>
      lkCps c0MheapFreeSpec (rt, ctxRaw, ()) (fun () =>
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m10 =>
        sfWriteOptU32 (opsPtr + 48#64) (lkSfResolveIndErr 0#32 inE) m10
          (fun m11 => Q (lkSfResolveIndErr 0#32 inE, ()) m11))))) m6) :
    lkCps sfTcStateDestroyRealSpec (stRaw, ()) (fun () =>
      lkCps c0MheapFreeSpec (rt, opsRaw, ()) (fun () =>
      lkCps c0MheapFreeSpec (rt, ctxRaw, ()) (fun () =>
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () m10 =>
        sfWriteOptU32 (opsPtr + 48#64) (lkSfResolveIndErr 0#32 inE) m10
          (fun m11 => Q (lkSfResolveIndErr 0#32 inE, ()) m11 ∧
            (lkSfResolveIndErr 0#32 inE = 0#32 →
              sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m11 envPtr lkenv'))))))
      m6 := by
  rcases hDen6 with ⟨H6, raw6, d6, e6, p6, F6, es6, cap6, len6, tomb6, ver6, up6, qi6, tl6,
    slots6, hLe6, hKept6, ⟨S_keep6, hOwn6, hKeepR6, hKeepS6⟩, hSep6⟩
  obtain ⟨mZ6, mR6, huZ6, hdZ6, hEnvZ6, hRestZ6⟩ := sep_iff.mp (by fperm hSep6 :
    (SfZoneEnvCoreAt rt H6 raw6 envPtr lkenv' es6 cap6 len6 tomb6 ver6 up6 qi6 tl6 slots6 ⋆ _) m6)
  rcases hEnvZ6 with ⟨henvNe6, hqi6, htl6, hsl6, hc06, hcne6, hcnt6, hpwf6, _, _, hunu6, hmZ6⟩
  let envFoot6 := lkEnvFullMem envPtr es6 cap6 len6 tomb6 qi6 tl6 ver6 0#64 up6 ⋆
    (if cap6 = 0#64 then emp
     else lkEnvSlots es6 slots6 ⋆
          region (es6 + BitVec.ofNat 64 (cap6.toNat * 32))
            (allocCap (cap6.toNat * 32) - cap6.toNat * 32))
  let opsM6 := lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
    addrs.isDefEqFn addrs.addIndFn addrs.tcCtx e6 p6
  let keep6 := envFoot6 ⋆ opsM6 ⋆ ExtFrame ⋆ F6
  let P6 := region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
    region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 216#64 stRaw ⋆ keep6
  have hFlat6 : (SfZoneCore rt H6 raw6 ⋆ d6.mem stRaw rt pool envPtr raw6 ⋆ P6) m6 := by
    have t0 : ((SfZoneCore rt H6 raw6 ⋆ envFoot6) ⋆
        (d6.mem stRaw rt pool envPtr raw6 ⋆
         SfIndCtxOpsFrameZone stRaw ctxRaw opsRaw pW pI pC pS pT pD ⋆
         opsM6 ⋆ ExtFrame ⋆ F6)) m6 :=
      sep_iff.mpr ⟨mZ6, mR6, huZ6, hdZ6, by dsimp only [envFoot6]; fperm hmZ6,
        by dsimp only [opsM6]; fperm hRestZ6⟩
    have t1 : ((fun m => ∃ (c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
          lkSfCtxMem ctxRaw stRaw c1 c2 c3 c4 c5 m) ⋆
        (SfZoneCore rt H6 raw6 ⋆ d6.mem stRaw rt pool envPtr raw6 ⋆
         lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
         sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆
         keep6)) m6 := by dsimp only [SfIndCtxOpsFrameZone, keep6] at t0 ⊢; fperm t0
    have t2 := sep_mono (P' := region ctxRaw 40)
      (fun _ ⟨_, _, _, _, _, hc⟩ => lkSfCtxMem_to_region hc) t1
    have t3 := sep_mono (P' := region opsRaw 56) (fun _ ho => lkSfIndTcOpsMem_to_region ho)
      (by fperm t2 : (lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆ _) m6)
    dsimp only [P6]; fperm t3
  refine spec_to_tCps_t (S := sfTcStateDestroyRealSpec)
    (sfTcStateDestroyRealSpec_mono _ _ _ _ _ _
      (sfZoneCore_tcStateDestroy_pres_pop hnd hFlat6 hOwn6
        (tCps_to_spec_t (S := sfTcStateDestroyRealSpec) hd6))
      fun () m7 ⟨h7, H7, raw7, hLe67, hRaw67, hm7⟩ => ?_)
  have hP6MemOp : ∀ mP, P6 mP → opsRaw ∈ mP := fun _ hP =>
    sep_mem_of_left (by
      dsimp only [P6] at hP
      fperm hP : (region opsRaw 56 ⋆ (sfScratchPad 56#64 opsRaw ⋆ region ctxRaw 40 ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 216#64 stRaw ⋆ keep6)) _)
      fun _ => region_mem_base (by decide)
  have hP6MemCx : ∀ mP, P6 mP → ctxRaw ∈ mP := fun _ hP =>
    sep_mem_of_left (by
      dsimp only [P6] at hP
      fperm hP : (region ctxRaw 40 ⋆ (region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 216#64 stRaw ⋆ keep6)) _)
      fun _ => region_mem_base (by decide)
  have hRawOp7 : raw7 opsRaw = some (allocCap (56#64 : BitVec 64).toNat) :=
    (hRaw67 opsRaw (Or.inr hP6MemOp)).trans (hKept6 (56#64, opsRaw) List.mem_cons_self)
  have hm7' : (SfZoneCore rt H7 raw7 ⋆ region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
      (region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
       region stRaw 216 ⋆ sfScratchPad 216#64 stRaw ⋆ keep6)) m7 := by
    dsimp only [P6] at hm7; fperm hm7
  refine c0MheapFreeSpec_mono_d2 _ _ _ _ _ _
    (sfZoneCore_mheap_free_pres (sz := 56#64) hop hRawOp7 (by decide) hm7' h7)
    fun () m8 ⟨h8, hm8⟩ => ?_
  have hRawCx8 : (AllocMap.erase raw7 opsRaw) ctxRaw =
      some (allocCap (40#64 : BitVec 64).toNat) := by
    rw [AllocMap.erase_ne _ hneCxOp, hRaw67 ctxRaw (Or.inr hP6MemCx)]
    exact hKept6 (40#64, ctxRaw) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hm8' : (SfZoneCore rt H7 (AllocMap.erase raw7 opsRaw) ⋆ region ctxRaw 40 ⋆
      sfScratchPad 40#64 ctxRaw ⋆ (region stRaw 216 ⋆ sfScratchPad 216#64 stRaw ⋆ keep6)) m8 := by
    fperm hm8
  refine c0MheapFreeSpec_mono_d2 _ _ _ _ _ _
    (sfZoneCore_mheap_free_pres (sz := 40#64) hcx hRawCx8 (by decide) hm8' h8)
    fun () m9 ⟨h9, hm9⟩ => ?_
  have hRawSt9 : ((AllocMap.erase raw7 opsRaw).erase ctxRaw) stRaw =
      some (allocCap (216#64 : BitVec 64).toNat) := by
    rw [AllocMap.erase_ne _ hneStCx, AllocMap.erase_ne _ hneStOp, hRaw67 stRaw (Or.inl rfl)]
    exact hKept6 (216#64, stRaw)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hm9' : (SfZoneCore rt H7 ((AllocMap.erase raw7 opsRaw).erase ctxRaw) ⋆ region stRaw 216 ⋆
      sfScratchPad 216#64 stRaw ⋆ keep6) m9 := by fperm hm9
  refine c0MheapFreeSpec_mono_d2 _ _ _ _ _ _
    (sfZoneCore_mheap_free_pres (sz := 216#64) hst hRawSt9 (by decide) hm9' h9)
    fun () m10 ⟨h10, hm10⟩ => ?_
  let raw10 := ((AllocMap.erase raw7 opsRaw).erase ctxRaw).erase stRaw
  have hKept10 : ∀ bp ∈ kept, raw10 bp.2 = some (allocCap bp.1.toNat) := fun bp hbp => by
    obtain ⟨h1, h2, h3⟩ := hKeptNe bp hbp
    have hbp6 := hKept6 bp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hbp)))
    have hP6MemBp : ∀ mP, P6 mP → bp.2 ∈ mP := fun _ hP =>
      sep_mem_of_left (by
        dsimp only [P6, keep6] at hP
        fperm hP : (ExtFrame ⋆ (region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
          region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 216#64 stRaw ⋆
          envFoot6 ⋆ opsM6 ⋆ F6)) _)
        (hKeptIn bp hbp)
    dsimp only [raw10]
    rw [AllocMap.erase_ne _ h1, AllocMap.erase_ne _ h2, AllocMap.erase_ne _ h3,
      hRaw67 bp.2 (Or.inr hP6MemBp)]
    exact hbp6
  have hEs10 : cap6 ≠ 0#64 → raw10 es6 = some (allocCap (cap6.toNat * 32)) := fun hcn => by
    have ⟨_, _, _, _, _, hre6⟩ := hcne6 hcn
    have hslNe : slots6 ≠ [] := fun he => by
      rw [he] at hsl6; simp at hsl6; exact hcn (BitVec.eq_of_toNat_eq hsl6.symm)
    have hP6MemEs : ∀ mP, P6 mP → es6 ∈ mP := fun _ hP => by
      dsimp only [P6, keep6, envFoot6] at hP; rw [ite_eq_right hcn] at hP
      exact sep_mem_of_left (by
        fperm hP : (lkEnvSlots es6 slots6 ⋆ (region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
          region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 216#64 stRaw ⋆
          lkEnvFullMem envPtr es6 cap6 len6 tomb6 qi6 tl6 ver6 0#64 up6 ⋆
          region (es6 + BitVec.ofNat 64 (cap6.toNat * 32))
            (allocCap (cap6.toNat * 32) - cap6.toNat * 32) ⋆ opsM6 ⋆ ExtFrame ⋆ F6)) _)
        (fun _ => lkEnvSlots_base_mem_t hslNe)
    have hFlat6' : (lkEnvSlots es6 slots6 ⋆
        (region opsRaw 56 ⋆ region ctxRaw 40 ⋆ d6.mem stRaw rt pool envPtr raw6 ⋆
         (SfZoneCore rt H6 raw6 ⋆ sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆
          sfScratchPad 56#64 opsRaw ⋆
          lkEnvFullMem envPtr es6 cap6 len6 tomb6 qi6 tl6 ver6 0#64 up6 ⋆
          region (es6 + BitVec.ofNat 64 (cap6.toNat * 32))
            (allocCap (cap6.toNat * 32) - cap6.toNat * 32) ⋆ opsM6 ⋆ ExtFrame ⋆ F6))) m6 := by
      dsimp only [P6, keep6, envFoot6] at hFlat6; rw [ite_eq_right hcn] at hFlat6; fperm hFlat6
    have hneO : es6 ≠ opsRaw := fun heq => by
      subst heq; exact sep_disj_base_t (by fperm hFlat6' : (lkEnvSlots es6 slots6 ⋆
        (region es6 56 ⋆ _)) m6) (fun _ => lkEnvSlots_base_mem_t hslNe)
        (fun _ => region_mem_base (by decide))
    have hneC : es6 ≠ ctxRaw := fun heq => by
      subst heq; exact sep_disj_base_t (by fperm hFlat6' : (lkEnvSlots es6 slots6 ⋆
        (region es6 40 ⋆ _)) m6) (fun _ => lkEnvSlots_base_mem_t hslNe)
        (fun _ => region_mem_base (by decide))
    have hneS : es6 ≠ stRaw := fun heq => by
      subst heq; exact sep_disj_base_t (by fperm hFlat6' : (lkEnvSlots es6 slots6 ⋆
        (d6.mem es6 rt pool envPtr raw6 ⋆ _)) m6)
        (fun _ => lkEnvSlots_base_mem_t hslNe) (fun _ hb => d6.base_mem hb)
    dsimp only [raw10]
    rw [AllocMap.erase_ne _ hneS, AllocMap.erase_ne _ hneC, AllocMap.erase_ne _ hneO,
      hRaw67 es6 (Or.inr hP6MemEs)]
    exact hre6
  have hLe07 : LkHeapLeOn (HeapReach H0 Roots) H0 H7 := fun q o0 hRq ho0 => by
    obtain ⟨o6, ho6, a, b, c, d⟩ := hLe6 q o0 hRq ho0
    obtain ⟨o7, ho7, a', b', c', d'⟩ := hLe67 q o6 (hKeepR6 q hRq ⟨o0, ho0⟩) ho6
    exact ⟨o7, ho7, a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩
  obtain ⟨hsnd7, hcmp7⟩ := hKeepS6 H7 hLe67
  have hD10 : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m10 envPtr lkenv' := by
    have hZ10 : (SfZoneEnvCoreAt rt H7 raw10 envPtr lkenv' es6 cap6 len6 tomb6 ver6 up6 qi6 tl6
        slots6 ⋆ (opsM6 ⋆ ExtFrame ⋆ F6)) m10 :=
      sep_mono (P := SfZoneCore rt H7 raw10 ⋆ envFoot6)
        (fun _ hx => ⟨henvNe6, hqi6, htl6, hsl6, hc06, fun hcn =>
          let ⟨a, b, c, d, e, _⟩ := hcne6 hcn; ⟨a, b, c, d, e, hEs10 hcn⟩,
          hcnt6, hpwf6, hsnd7, hcmp7, hunu6, by dsimp only [envFoot6] at hx; fperm hx⟩)
        (by dsimp only [keep6] at hm10; fperm hm10)
    exact ⟨H7, raw10, e6, p6, F6, es6, cap6, len6, tomb6, ver6, up6, qi6, tl6, slots6,
      hLe07, hKept10, by dsimp only [opsM6] at hZ10; fperm hZ10⟩
  have hfin0 : lkSfResolveIndErr 0#32 inE = 0#32 := (lkSfResolveIndErr_eq_zero_iff 0#32 inE).mpr rfl
  rw [hfin0] at h10 ⊢
  dsimp only [sfWriteOptU32] at h10 ⊢
  by_cases ho0 : opsPtr + 48#64 = 0#64
  · rw [ite_eq_left ho0] at h10 ⊢; exact ⟨h10, fun _ => hD10⟩
  · rw [ite_eq_right ho0] at h10 ⊢
    rcases h10 with ⟨old, Rw, hmw, hkw⟩
    rcases hD10 with ⟨H10, raw10, eb10, pd10, F10, es10, cap10, len10, tomb10, ver10, up10,
      qi10, tl10, slots10, hLe10, hK10, hSep10⟩
    have hm10c : (cell (t := i32) (opsPtr + 48#64) eb10 ⋆
        (SfZoneEnvCoreAt rt H10 raw10 envPtr lkenv' es10 cap10 len10 tomb10 ver10 up10 qi10 tl10
           slots10 ⋆
         cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
         cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
         cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
         cell (t := i32) (opsPtr + 52#64) pd10 ⋆ ExtFrame ⋆ F10)) m10 := by
      unfold lkAddDeclTcOpsMem at hSep10; fperm hSep10
    obtain ⟨mR0, hC0, hRest0⟩ := sep_tighten_r hm10c
    obtain ⟨mR1, hC1, hRest1⟩ := sep_tighten_r hmw
    have hREq : mR0 = mR1 :=
      sep_fixedDom_cancel (hasFixedDom_cell (t := i32) (opsPtr + 48#64) _)
        (hasFixedDom_cell (t := i32) (opsPtr + 48#64) _) hC0 hC1
    subst hREq
    refine ⟨old, Eq mR0, hC1, fun m11 hm11 => ?_⟩
    have hQ11 := hkw m11 (sep_mono_r (fun _ h => h ▸ hRest1) hm11)
    have hm11' := sep_mono_r (fun _ h => h ▸ hRest0) hm11
    exact ⟨hQ11, fun _ =>
      ⟨H10, raw10, 0#32, pd10, F10, es10, cap10, len10, tomb10, ver10, up10, qi10, tl10,
       slots10, hLe10, hK10, by unfold lkAddDeclTcOpsMem; fperm hm11'⟩⟩

public section

/-- **Populated-Cache Phase-1 `lk_sf_ad_add_inductive` CPS Walker (`[P0-R2-1]`):**
discharges `lkSfAdAddInductiveSpec` end-to-end with REAL `lkTcStateInitExtSpec`, REAL compiled
`sfTcStateDestroyRealSpec`, ZERO `SfTcStateFrameOk`, ZERO `ExtraLivePinSafe`, AND allows `S_addInd`
to arbitrarily populate `c0..c4`/`s0..s1` caches and share `ngPfx ∈ H` (`rc ≥ 1`)! -/
theorem lkSfAdAddInductiveSpec_phase1_soundB_zonePop (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt : BitVec 64} {bud : VBudget} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {addrs : LkTcCallbackAddrs} {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {env : Spec.VEnv} {lkenv : LkEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hDecl0 : LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hHeap : LkIndHeapZoneFaithful rt Ψ ro addrs S_addInd pool envPtr declPtr opsPtr)
    (hKeptIn : ∀ bp ∈ kept, ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hIndF : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB bud S_addInd
        (sfOpsLkHeapDenFramedZoneIndPop rt pool addrs opsPtr stRaw ctxRaw opsRaw pW pI pC pS pT pD
          H0 Roots ExtFrame ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys)
    {mw : Mem 64} {Q : Post [i32]}
    (hDenW : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept mw envPtr lkenv)
    (hSpec : lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyRealSpec c0MheapFreeSpec S_addInd)
      (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw Q (fun _ _ _ _ => False)) :
    lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyRealSpec c0MheapFreeSpec S_addInd)
      (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw
      (fun (rc, ()) m1 =>
        Q (rc, ()) m1 ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m1 envPtr lkenv' ∧
            AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
            AddInductDomainClosed lkenv lkenv' tys ∧
            InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
            RespectsStdHooks (.induct vd)))
      (fun _ _ _ _ => False) := by
  let Q' : Post [i32] := fun (rc, ()) m1 =>
    Q (rc, ()) m1 ∧
    (rc = 0#32 →
      ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
        sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m1 envPtr lkenv' ∧
        AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
        AddInductDomainClosed lkenv lkenv' tys ∧
        InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
        RespectsStdHooks (.induct vd))
  have hErr : ∀ (e : BitVec 32) (m0 : Mem 64), e ≠ 0#32 →
      sfWriteOptU32 (opsPtr + 48#64) e m0 (fun m1 => Q (e, ()) m1) →
      sfWriteOptU32 (opsPtr + 48#64) e m0 (fun m1 => Q' (e, ()) m1) :=
    fun _ _ hne => sfWriteOptU32_mono_t fun _ hq => ⟨hq, fun h0 => absurd h0 hne⟩
  dsimp only [lkSfAdAddInductiveSpec, lkCps] at hSpec ⊢
  by_cases hbad : addrs.tcCtx = 0#64 ∨ rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left hbad] at hSpec ⊢; exact hErr 13#32 mw (by decide) hSpec
  rw [ite_eq_right hbad] at hSpec ⊢
  rcases hDenW with ⟨Hw, rawW, eW, pW0, Fw, esW, capW, lenW, tombW, verW, upW, qiW, tlW, slotsW,
    hLew, hKeptW, hSepW⟩
  obtain ⟨mZ, mR, huZ, hdZ, hEnvZ, hRestZ⟩ := sep_iff.mp (by fperm hSepW :
    (SfZoneEnvCoreAt rt Hw rawW envPtr lkenv esW capW lenW tombW verW upW qiW tlW slotsW ⋆ _) mw)
  rcases hEnvZ with ⟨henvNe, hqiW, htlW, hslW, hc0W, hcneW, hcntW, hpwfW, hsndW, hcmpW, hunuW,
    hmZ⟩
  let envFoot := lkEnvFullMem envPtr esW capW lenW tombW qiW tlW verW 0#64 upW ⋆
    (if capW = 0#64 then emp
     else lkEnvSlots esW slotsW ⋆
          region (esW + BitVec.ofNat 64 (capW.toNat * 32))
            (allocCap (capW.toNat * 32) - capW.toNat * 32))
  let opsM := lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
    addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eW pW0
  let restW := envFoot ⋆ opsM ⋆ ExtFrame ⋆ Fw
  have hmWCore : (SfZoneCore rt Hw rawW ⋆ restW) mw := by
    have t : ((SfZoneCore rt Hw rawW ⋆ envFoot) ⋆ (opsM ⋆ ExtFrame ⋆ Fw)) mw :=
      sep_iff.mpr ⟨mZ, mR, huZ, hdZ, by dsimp only [envFoot]; fperm hmZ,
        by dsimp only [opsM]; fperm hRestZ⟩
    dsimp only [restW]; fperm t
  -- 1. Allocate `stRaw` (216), `ctxRaw` (40), `opsRaw` (56)
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _
    (sfZoneCore_mheap_malloc_pres (sz := 216#64) (by decide) hmWCore hSpec)
    fun ⟨stRaw, ⟨⟩⟩ m1 ⟨h1, hSt1⟩ => ?_; dsimp only at h1 ⊢
  by_cases hst : stRaw = 0#64
  · rw [ite_eq_left hst] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hst] at h1 ⊢
  obtain ⟨_, hStNone, hm1a⟩ := hSt1 hst
  let raw1 := AllocMap.insert rawW stRaw (allocCap (216#64 : BitVec 64).toNat)
  have hm1 : (SfZoneCore rt Hw raw1 ⋆ (region stRaw 216 ⋆ sfScratchPad 216#64 stRaw ⋆ restW)) m1 :=
    by dsimp only [raw1]; fperm hm1a
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _
    (sfZoneCore_mheap_malloc_pres (sz := 40#64) (by decide) hm1 h1)
    fun ⟨ctxRaw, ⟨⟩⟩ m2 ⟨h2, hCx2⟩ => ?_; dsimp only at h2 ⊢
  by_cases hcx : ctxRaw = 0#64
  · rw [ite_eq_left hcx] at h2 ⊢
    exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hcx] at h2 ⊢
  obtain ⟨_, hCxNone, hm2a⟩ := hCx2 hcx
  let raw2 := AllocMap.insert raw1 ctxRaw (allocCap (40#64 : BitVec 64).toNat)
  have hm2 : (SfZoneCore rt Hw raw2 ⋆ (region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
      region stRaw 216 ⋆ sfScratchPad 216#64 stRaw ⋆ restW)) m2 := by dsimp only [raw2]; fperm hm2a
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _
    (sfZoneCore_mheap_malloc_pres (sz := 56#64) (by decide) hm2 h2)
    fun ⟨opsRaw, ⟨⟩⟩ m3 ⟨h3, hOp3⟩ => ?_; dsimp only at h3 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h3 ⊢
    exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h3 fun () _ h4 =>
      c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h4 fun () m5 h5 => hErr 15#32 m5 (by decide) h5
  rw [ite_eq_right hop] at h3 ⊢
  obtain ⟨_, hOpNone, hm3a⟩ := hOp3 hop
  let raw3 := AllocMap.insert raw2 opsRaw (allocCap (56#64 : BitVec 64).toNat)
  -- 2. Initialize `stRaw` via REAL `lkTcStateInitExtSpec`
  have hm3 : (SfZoneCore rt Hw raw3 ⋆ region stRaw 216 ⋆
      (region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
       region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
       sfScratchPad 216#64 stRaw ⋆ restW)) m3 := by dsimp only [raw3]; fperm hm3a
  refine lkTcStateInitExtSpec_mono _ _ _ _ _ _ (sfZoneCore_tcStateInit_pres_owned hm3 h3)
    fun ⟨ok, ⟨⟩⟩ m4 ⟨h4, hOk4⟩ => ?_; dsimp only at h4 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h4 ⊢
    exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h4 fun () _ h5 =>
      c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h5 fun () _ h6 =>
        c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h6 fun () m7 h7 => hErr 15#32 m7 (by decide) h7
  rw [ite_eq_right hok] at h4 ⊢
  obtain ⟨ngPfx, _, _, _, H2, _, _, _, _, hLeW2, hPriv4, hm4All, _⟩ := hOk4 hok
  rcases h4 with ⟨rtI, poolI, envI, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm,
    ha, hb, hc, hd, he, hf, hm4Spec, hk5⟩
  have hStHdr : ∃ Rst, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆
      cell64 (stRaw + 16#64) envPtr ⋆ Rst) m4 := by
    obtain ⟨mS, mRest, hu, hd0, hS0, _⟩ := sep_iff.mp (by fperm hm4All :
      (sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx ⋆ _) m4)
    obtain ⟨Rs, hRs⟩ := sfTcStateEmptyHdrMem_header hS0
    have t : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ Rs) ⋆
      Eq mRest) m4 := sep_iff.mpr ⟨mS, mRest, hu, hd0, hRs, rfl⟩
    exact ⟨Rs ⋆ Eq mRest, by fperm t⟩
  obtain ⟨Rst, hStHdr'⟩ := hStHdr
  have hEqC : ∀ {p v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop},
      (cell64 p v1 ⋆ R1) m4 → (cell64 p v2 ⋆ R2) m4 → v1 = v2 := fun hx hy => by
    have e1 := loadVal_cell64 hx; have e2 := loadVal_cell64 hy
    rw [e1] at e2; exact Option.some.inj e2
  have hrtEq : rtI = rt := hEqC (by fperm hm4Spec) (by fperm hStHdr')
  have hpoolEq : poolI = pool := hEqC (by fperm hm4Spec) (by fperm hStHdr')
  have henvEq : envI = envPtr := hEqC (by fperm hm4Spec) (by fperm hStHdr')
  subst rtI poolI envI
  obtain ⟨mBlk4, mRm4, hu4, hd4, hBlk4, hRm4⟩ := sep_iff.mp hm4Spec
  have hm4Eq : (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF ⋆ lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkSfIndTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 ⋆ Eq mRm4) m4 :=
    sep_iff.mpr ⟨mBlk4, mRm4, hu4, hd4, hBlk4, rfl⟩
  refine ⟨rt, pool, envPtr, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Eq mRm4,
    ha, hb, hc, hd, he, hf, hm4Eq, fun m5 hm5 => ?_⟩
  have hm5Rm : (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF ⋆
      lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
      lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆ Rm) m5 :=
    sep_mono_r (fun _ h => h ▸ hRm4) hm5
  have hm4Grp : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF) ⋆
      (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkSfIndTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6) ⋆
      Eq mRm4) m4 := by
    have t := hm4Eq; rw [sep_assoc _ (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5)] at t; exact t
  have hm5Grp : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF) ⋆
      (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
       lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw) ⋆
      Eq mRm4) m5 := by
    have t := hm5; rw [sep_assoc _ (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32)] at t; exact t
  have hP5Raw := sep_fixed_sameDom_replace
    (dom := fun k => (∃ i : Nat, i < 40 ∧ k = ctxRaw + BitVec.ofNat 64 i) ∨
      (∃ i : Nat, i < 56 ∧ k = opsRaw + BitVec.ofNat 64 i))
    (indRun_sixCells_det_t stRaw rt pool envPtr addrs.tcCtx pH pM pF)
    (fun _ h => sep_dom_iff (fun _ => region_mem_iff) (fun _ => region_mem_iff) h)
    (fun _ h => sep_dom_iff
      (fun _ hc0 => region_mem_iff (lkSfCtxMem_to_region hc0))
      (fun _ ho0 => region_mem_iff (lkSfIndTcOpsMem_to_region ho0)) h)
    (by fperm hm4All : ((SfZoneCore rt H2 raw3 ⋆
      (sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx ⋆
       sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ restW)) ⋆
      (region ctxRaw 40 ⋆ region opsRaw 56)) m4)
    hm4Grp hm5Grp
  have hP5 : (SfZoneCore rt H2 raw3 ⋆
      sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx ⋆
      lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
      lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
      sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆
      restW) m5 := by fperm hP5Raw
  -- 5. Construct `sfOpsDenEnvFramedZoneIndPop` at `m5` with `d0 = SfTcStateDesc.empty ngPfx ev`!
  have hKept5 : ∀ bp ∈ ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept),
      raw3 bp.2 = some (allocCap bp.1.toNat) := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hbp1
    · dsimp only [raw3]; exact AllocMap.insert_self raw2 opsRaw _
    · rcases List.mem_cons.mp hbp1 with rfl | hbp2
      · have hne : ctxRaw ≠ opsRaw := fun h => by
          subst h; dsimp only [raw2] at hOpNone; rw [AllocMap.insert_self] at hOpNone; cases hOpNone
        dsimp only [raw3, raw2]; rw [AllocMap.insert_ne _ hne, AllocMap.insert_self]
      · rcases List.mem_cons.mp hbp2 with rfl | hbp3
        · have hne1 : stRaw ≠ ctxRaw := fun h => by
            subst h; dsimp only [raw1] at hCxNone
            rw [AllocMap.insert_self] at hCxNone; cases hCxNone
          have hne2 : stRaw ≠ opsRaw := fun h => by
            subst h; dsimp only [raw2, raw1] at hOpNone
            rw [AllocMap.insert_ne _ hne1, AllocMap.insert_self] at hOpNone; cases hOpNone
          dsimp only [raw3, raw2, raw1]
          rw [AllocMap.insert_ne _ hne2, AllocMap.insert_ne _ hne1, AllocMap.insert_self]
        · have hbpR := hKeptW bp hbp3
          have hne1 : bp.2 ≠ stRaw := fun h => by rw [h, hStNone] at hbpR; cases hbpR
          have hbp1 : raw1 bp.2 = some (allocCap bp.1.toNat) := by
            dsimp only [raw1]; rw [AllocMap.insert_ne _ hne1]; exact hbpR
          have hne2 : bp.2 ≠ ctxRaw := fun h => by rw [h, hCxNone] at hbp1; cases hbp1
          have hbp2 : raw2 bp.2 = some (allocCap bp.1.toNat) := by
            dsimp only [raw2]; rw [AllocMap.insert_ne _ hne2]; exact hbp1
          have hne3 : bp.2 ≠ opsRaw := fun h => by rw [h, hOpNone] at hbp2; cases hbp2
          dsimp only [raw3]; rw [AllocMap.insert_ne _ hne3]; exact hbp2
  have hEsRaw3 : capW ≠ 0#64 → raw3 esW = some (allocCap (capW.toNat * 32)) := fun hcn => by
    have ⟨_, _, _, _, _, hre⟩ := hcneW hcn
    have h1 : esW ≠ stRaw := fun h => by rw [h, hStNone] at hre; cases hre
    have hre1 : raw1 esW = some (allocCap (capW.toNat * 32)) := by
      dsimp only [raw1]; rw [AllocMap.insert_ne _ h1]; exact hre
    have h2 : esW ≠ ctxRaw := fun h => by rw [h, hCxNone] at hre1; cases hre1
    have hre2 : raw2 esW = some (allocCap (capW.toNat * 32)) := by
      dsimp only [raw2]; rw [AllocMap.insert_ne _ h2]; exact hre1
    have h3 : esW ≠ opsRaw := fun h => by rw [h, hOpNone] at hre2; cases hre2
    dsimp only [raw3]; rw [AllocMap.insert_ne _ h3]; exact hre2
  have hLe02 : LkHeapLeOn (HeapReach H0 Roots) H0 H2 := fun q o0 hRq ho0 => by
    obtain ⟨ow, how, a, b, c, d⟩ := hLew q o0 hRq ho0
    obtain ⟨o2, ho2, a', b', c', d'⟩ := hLeW2 q ow trivial how
    exact ⟨o2, ho2, a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩
  have hOwn5 : OwnedDropChainZone (fun q => ∃ o, Hw q = some o) H2 [ngPfx] :=
    sfTcPrivOwnedIn_to_dropChain (by fperm hP5 : (SfZoneCore rt H2 raw3 ⋆ _) m5)
      (hPriv4 _ fun _ h => h)
  obtain ⟨mEm5, mRest5, huE5, hdE5, hEm5, hRest5⟩ := sep_iff.mp (by fperm hP5 :
    (sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx ⋆ _) m5)
  obtain ⟨ev0, hD0Mem⟩ := SfTcStateDesc.empty_of_emptyHdr raw3 hEm5
  have hP5Pop : (SfZoneCore rt H2 raw3 ⋆
      (SfTcStateDesc.empty ngPfx ev0).mem stRaw rt pool envPtr raw3 ⋆
      lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
      lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
      sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆
      restW) m5 := by
    have t : ((SfTcStateDesc.empty ngPfx ev0).mem stRaw rt pool envPtr raw3 ⋆ Eq mRest5) m5 :=
      sep_iff.mpr ⟨mEm5, mRest5, huE5, hdE5, hD0Mem, rfl⟩
    have t2 := sep_mono_r (fun _ h => h ▸ hRest5) t
    fperm t2
  have hPopOwned5 : SfTcPopOwnedIn (SfTcStateDesc.empty ngPfx ev0) H2 H0 Roots lkenv slotsW := by
    refine ⟨fun q => ∃ o, Hw q = some o, ?_, ?_, ?_⟩
    · simpa [SfTcStateDesc.ptrs, SfTcStateDesc.empty, SfExprMapDesc.ptrs, SfExprPsetDesc.ptrs,
        SfExprMapDesc.empty, SfExprPsetDesc.empty, sfExprMapSlotsPtrs, sfExprPsetSlotsPtrs]
        using hOwn5
    · intro q hRq ⟨o0, ho0⟩
      obtain ⟨ow, how, _⟩ := hLew q o0 hRq ho0; exact ⟨ow, how⟩
    · intro H' hLe2'
      have hLeW' : LkHeapLe Hw H' := fun q ow _ how => by
        obtain ⟨o2, ho2, a, b, c, d⟩ := hLeW2 q ow trivial how
        obtain ⟨o', ho', a', b', c', d'⟩ := hLe2' q o2 ⟨ow, how⟩ ho2
        exact ⟨o', ho', a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩
      exact ⟨fun ent hmem hst =>
          let ⟨nm, ci, hnm, hh, hci, hcn, hf⟩ := hsndW ent hmem hst
          ⟨nm, ci, liveNameIn_mono hLeW' hnm, hh, liveCInfoIn_mono hLeW' hci, hcn, hf⟩,
        fun nm ci hf =>
          let ⟨ent, hmem, hst, hnm, hh, hci⟩ := hcmpW nm ci hf
          ⟨ent, hmem, hst, liveNameIn_mono hLeW' hnm, hh, liveCInfoIn_mono hLeW' hci⟩⟩
  have hDen5 : sfOpsDenEnvFramedZoneIndPop rt pool addrs opsPtr stRaw ctxRaw opsRaw
      pW pI pC pS pT pD H0 Roots ExtFrame
      ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) m5 envPtr lkenv := by
    have hZ5 : (SfZoneEnvCoreAt rt H2 raw3 envPtr lkenv esW capW lenW tombW verW upW qiW tlW
        slotsW ⋆
        (SfTcStateDesc.empty ngPfx ev0).mem stRaw rt pool envPtr raw3 ⋆
        SfIndCtxOpsFrameZone stRaw ctxRaw opsRaw pW pI pC pS pT pD ⋆
        opsM ⋆ ExtFrame ⋆ Fw) m5 := by
      have t1 : ((SfZoneCore rt H2 raw3 ⋆ envFoot) ⋆
          ((SfTcStateDesc.empty ngPfx ev0).mem stRaw rt pool envPtr raw3 ⋆
           lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
           lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
           sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆
           opsM ⋆ ExtFrame ⋆ Fw)) m5 := by dsimp only [restW] at hP5Pop; fperm hP5Pop
      have t2 := sep_mono
        (P' := SfZoneEnvCoreAt rt H2 raw3 envPtr lkenv esW capW lenW tombW verW upW qiW tlW slotsW)
        (fun _ hx => ⟨henvNe, hqiW, htlW, hslW, hc0W, fun hcn =>
            let ⟨a, b, c, d, e, _⟩ := hcneW hcn; ⟨a, b, c, d, e, hEsRaw3 hcn⟩,
          hcntW, hpwfW,
          fun ent hmem hst =>
            let ⟨nm, ci, hnm, hh, hci, hcn, hf⟩ := hsndW ent hmem hst
            ⟨nm, ci, liveNameIn_mono hLeW2 hnm, hh, liveCInfoIn_mono hLeW2 hci, hcn, hf⟩,
          fun nm ci hf =>
            let ⟨ent, hmem, hst, hnm, hh, hci⟩ := hcmpW nm ci hf
            ⟨ent, hmem, hst, liveNameIn_mono hLeW2 hnm, hh, liveCInfoIn_mono hLeW2 hci⟩,
          hunuW, by dsimp only [envFoot] at hx; fperm hx⟩) t1
      have t3 : (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
          (SfZoneEnvCoreAt rt H2 raw3 envPtr lkenv esW capW lenW tombW verW upW qiW tlW slotsW ⋆
           (SfTcStateDesc.empty ngPfx ev0).mem stRaw rt pool envPtr raw3 ⋆
           lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
           sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆
           opsM ⋆ ExtFrame ⋆ Fw)) m5 := by fperm t2
      have t4 := sep_mono (P' := fun m => ∃ (c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
          lkSfCtxMem ctxRaw stRaw c1 c2 c3 c4 c5 m)
        (fun _ hc => ⟨pH, pM, pF, 0#32, 0#32, hc⟩) t3
      dsimp only [SfIndCtxOpsFrameZone]; fperm t4
    exact ⟨H2, raw3, SfTcStateDesc.empty ngPfx ev0, eW, pW0, Fw, esW, capW, lenW, tombW, verW, upW,
      qiW, tlW, slotsW, hLe02, hKept5, hPopOwned5, by dsimp only [opsM] at hZ5; fperm hZ5⟩
  -- 6. Step `S_addInd` via `AddIndFaithfulB` (inner `S_addInd` may populate `c0..c4`/`s0..s1`!)
  have hDecl5 : SfIndDeclAt rt lps np tys m5 declPtr :=
    ⟨H2, sfZoneCore_to_liveHeapInv (by fperm hP5Pop),
      liveDeclIn_mono_on hLe02 (heapClosed_reach H0 Roots) (TwoZoneReach.root hRootDecl) hDecl0⟩
  have hAdd := (hIndF stRaw ctxRaw opsRaw pW pI pC pS pT pD ⟨ha, hb, hc, hd, he, hf⟩).ind_step_b
    hDen5 hDecl5 hNonNest hHook (hk5 m5 hm5Rm)
  refine hHeap.addInd_mono _ _ _ _ _ _ hAdd fun ⟨irc, ⟨⟩⟩ m6 ⟨⟨inE, Re, hme, hd6⟩, hRes6⟩ => ?_
  refine ⟨inE, Re, hme, ?_⟩
  by_cases hirc : irc = 0#32
  · subst hirc
    obtain ⟨lkenv', vd, okInd, hDen6, hAdd, hDom, hWfb, hSh⟩ := hRes6 rfl
    have hneCxOp : ctxRaw ≠ opsRaw := fun h => by
      subst h; dsimp only [raw2] at hOpNone; rw [AllocMap.insert_self] at hOpNone; cases hOpNone
    have hneStCx : stRaw ≠ ctxRaw := fun h => by
      subst h; dsimp only [raw1] at hCxNone; rw [AllocMap.insert_self] at hCxNone; cases hCxNone
    have hneStOp : stRaw ≠ opsRaw := fun h => by
      subst h; dsimp only [raw2, raw1] at hOpNone
      rw [AllocMap.insert_ne _ hneStCx, AllocMap.insert_self] at hOpNone; cases hOpNone
    have hKeptNe : ∀ bp ∈ kept, bp.2 ≠ stRaw ∧ bp.2 ≠ ctxRaw ∧ bp.2 ≠ opsRaw := fun bp hbp => by
      have hbpR := hKeptW bp hbp
      have h1 : bp.2 ≠ stRaw := fun h => by rw [h, hStNone] at hbpR; cases hbpR
      have hbp1 : raw1 bp.2 = some (allocCap bp.1.toNat) := by
        dsimp only [raw1]; rw [AllocMap.insert_ne _ h1]; exact hbpR
      have h2 : bp.2 ≠ ctxRaw := fun h => by rw [h, hCxNone] at hbp1; cases hbp1
      have hbp2 : raw2 bp.2 = some (allocCap bp.1.toNat) := by
        dsimp only [raw2]; rw [AllocMap.insert_ne _ h2]; exact hbp1
      exact ⟨h1, h2, fun h => by rw [h, hOpNone] at hbp2; cases hbp2⟩
    have hTd := indZonePop_teardown_step hnd hst hcx hop hneCxOp hneStCx hneStOp hKeptNe hKeptIn
      hDen6 hd6
    refine spec_to_tCps_t (S := sfTcStateDestroyRealSpec)
      (sfTcStateDestroyRealSpec_mono _ _ _ _ _ _
        (tCps_to_spec_t (S := sfTcStateDestroyRealSpec) hTd)
        fun () _ h7 => c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h7 fun () _ h8 =>
          c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h8 fun () _ h9 =>
            c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h9 fun () _ h10 =>
              sfWriteOptU32_mono_t (fun _ ⟨hq, hd10⟩ =>
                ⟨hq, fun h0 => ⟨lkenv', vd, okInd, hd10 h0, hAdd, hDom, hWfb, hSh⟩⟩) h10)
  · have hfinNe : lkSfResolveIndErr irc inE ≠ 0#32 := lkSfResolveIndErr_ne_zero hirc
    refine spec_to_tCps_t (S := sfTcStateDestroyRealSpec)
      (sfTcStateDestroyRealSpec_mono _ _ _ _ _ _
        (tCps_to_spec_t (S := sfTcStateDestroyRealSpec) hd6)
        fun () _ h7 =>
          c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h7 fun () _ h8 =>
            c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h8 fun () _ h9 =>
              c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h9 fun () m10 h10 =>
                hErr (lkSfResolveIndErr irc inE) m10 hfinNe h10)

/-- **Populated-Cache `AddDeclPayloadB` Phase-1 `.inductDecl` Instantiation (`[P0-R2-1]`):**
connects `lkSfAdAddInductiveSpec_phase1_soundB_zonePop` directly to `AddDeclPayloadB` on
`sfOpsLkHeapDenFramedZone`! -/
theorem addDeclPayloadB_induct_phase1_zonePop (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt : BitVec 64} {bud : VBudget} {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {addrs : LkTcCallbackAddrs} {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {env : Spec.VEnv} {lkenv : LkEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isUnsafe : Bool}
    {m : Mem 64}
    (hInv0 : LkLiveHeapInv rt H0 m)
    (hDen0 : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv)
    (hDecl0 : LiveDeclIn H0 declPtr (.inductDecl lps np tys isUnsafe))
    (hDeclFalse : isUnsafe = false → LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hKeptIn : ∀ bp ∈ kept, ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hHeap : LkIndHeapZoneFaithful rt Ψ ro addrs S_addInd pool envPtr declPtr opsPtr)
    (hIndF : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB bud S_addInd
        (sfOpsLkHeapDenFramedZoneIndPop rt pool addrs opsPtr stRaw ctxRaw opsRaw pW pI pC pS pT pD
          H0 Roots ExtFrame ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys) :
    AddDeclPayloadB false bud Γext Ψ ro
      (sfOpsLkHeapDenFramedZone rt addrs opsPtr H0 Roots ExtFrame kept env lkenv lps)
      addrs env lkenv rt pool envPtr declPtr opsPtr (.inductDecl lps np tys isUnsafe) m := by
  obtain ⟨_, _, _, hCtor0, _⟩ := hDecl0
  rcases hDen0 with ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, up, qi, tl, slots, hLe, hK, hSep⟩
  refine ⟨hCtor0.2.1, fun hdr Rh hmH => liveCtor_hdr_tag_det_t (by decide) hInv0 hCtor0 hmH,
    ?_, ?_, ?_, ?_⟩
  · intro f Rf hmf
    obtain ⟨_, hOps⟩ : ∃ R : Mem 64 → Prop, (cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ R) m :=
      ⟨_, by unfold lkAddDeclTcOpsMem at hSep; fperm hSep⟩
    have e1 := loadVal_cell64 hmf; have e2 := loadVal_cell64 hOps
    rw [e1] at e2; exact Option.some.inj e2
  · intro tc oldE R1 hm1
    obtain ⟨_, hOps⟩ : ∃ R : Mem 64 → Prop, (cell64 (opsPtr + 40#64) addrs.tcCtx ⋆ R) m :=
      ⟨_, by unfold lkAddDeclTcOpsMem at hSep; fperm hSep⟩
    have e1 := loadVal_cell64 (by fperm hm1 : (cell64 (opsPtr + 40#64) tc ⋆ _) m)
    have e2 := loadVal_cell64 hOps
    rw [e1] at e2; exact Option.some.inj e2
  · intro mR mw oldE hmR hmw
    have hm1c : (cell (t := i32) (opsPtr + 48#64) eb ⋆
        (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver up qi tl slots ⋆
         cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
         cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
         cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
         cell (t := i32) (opsPtr + 52#64) pd ⋆ ExtFrame ⋆ F)) m := by
      unfold lkAddDeclTcOpsMem at hSep; fperm hSep
    obtain ⟨mR0, hC0, hRest0⟩ := sep_tighten_r hm1c
    have hEq := sep_fixedDom_cancel (hasFixedDom_cell (t := i32) (opsPtr + 48#64) _)
      (hasFixedDom_cell (t := i32) (opsPtr + 48#64) _) hC0 hmR
    subst hEq
    have hm2' := sep_mono_r (fun _ h => h ▸ hRest0) hmw
    exact ⟨H, raw, 0#32, pd, F, es, cap, len, tomb, ver, up, qi, tl, slots, hLe, hK,
      by unfold lkAddDeclTcOpsMem; fperm hm2'⟩
  · intro m' Q hDen' hpol hPsi
    rcases hpol with ⟨rfl, _, _⟩
    have hD0 := hDeclFalse rfl
    refine hHeap.psi_refines_adAddInd (fun hSpec => ?_) hPsi
    have hRun := lkSfAdAddInductiveSpec_phase1_soundB_zonePop hnd hD0 hRootDecl hNonNest hHook
      hHeap hKeptIn hIndF hDen' hSpec
    refine lkSfAdAddInductiveSpec_mono_t c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      lkTcStateInitExtSpec_mono (lkSfAdAddInductiveRunSpec_mono_t sfTcStateDestroyRealSpec_mono
        c0MheapFreeSpec_mono_d2 hHeap.addInd_mono) _ _ _ _ _ _ hRun
      fun ⟨rc, ⟨⟩⟩ m1 ⟨hq, hres⟩ => ⟨hq, fun hrc0 _ => Or.inl (hres hrc0)⟩

end

#assert_std3 sfExprMapSlotsPtrs
#assert_std3 sfExprPsetSlotsPtrs
#assert_std3 SfExprMapDesc
#assert_std3 SfExprMapDesc.empty
#assert_std3 SfExprMapDesc.ptrs
#assert_std3 SfExprMapDesc.mem
#assert_std3 SfExprMapDesc.empty_mem
#assert_std3 SfExprMapDesc.preserve_raw
#assert_std3 SfExprMapDesc.es_mem_of_ne
#assert_std3 SfExprPsetDesc
#assert_std3 SfExprPsetDesc.empty
#assert_std3 SfExprPsetDesc.ptrs
#assert_std3 SfExprPsetDesc.mem
#assert_std3 SfExprPsetDesc.empty_mem
#assert_std3 SfExprPsetDesc.preserve_raw
#assert_std3 SfExprPsetDesc.es_mem_of_ne
#assert_std3 SfTcStateDesc
#assert_std3 SfTcStateDesc.empty
#assert_std3 SfTcStateDesc.ptrs
#assert_std3 SfTcStateDesc.mem
#assert_std3 SfTcStateDesc.header
#assert_std3 SfTcStateDesc.base_mem
#assert_std3 SfTcStateDesc.empty_of_emptyHdr
#assert_std3 SfTcStateOwnedZoneMem
#assert_std3 sfTcStateOwnedZoneMem_header
#assert_std3 sfTcStateOwnedZoneMem_base
#assert_std3 lkDecodeTcStateData_to_ownedZoneMem
#assert_std3 sfTcPrivOwnedIn_to_dropChain
#assert_std3 lkDecDisj_dropOne
#assert_std3 sfZoneCore_dec_dropChain
#assert_std3 sfZoneCore_tcStateDestroy_pres_pop
#assert_std3 SfIndCtxOpsFrameZone
#assert_std3 SfTcPopOwnedIn
#assert_std3 sfOpsDenEnvFramedZoneIndPop
#assert_std3 sfOpsLkHeapDenFramedZoneIndPop
#assert_std3 lkSfAdAddInductiveSpec_phase1_soundB_zonePop
#assert_std3 addDeclPayloadB_induct_phase1_zonePop

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpTcOwned
