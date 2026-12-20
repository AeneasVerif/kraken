/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpArena
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Mode-V Total Safety Base: `sfSafeMvTcInv`, `lkDecodeModeVBlkBodyInv`, & `lk_sf_corevm_exec_cb`
(`SingleFile/UnivModeVTotalSafeBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`)
Wave-E5 (`hSafe-B`) foundation:

1. **Concrete Non-Vacuous `sfSafeEnvInv`, `sfSafeMvTcInv`, & Split `lkDecodeModeVBlkBodyInv`:**
   - `sfSafeExprMapInv`, `sfSafeExprPsetInv`, `sfSafeEnvInv` (with power-of-2 capacity,
     `cap < 2 ^ 59`, live backing array, occupied-slot `(name, cinfo)` denotations, and
     `lkConstInfoNamesDepthOk` name-depth hygiene), and `sfSafeMvTcInv` enforcing non-null
     `ngPfx` with live `LkName` denotation, empty/live cache backing-array liveness, and
     occupied-slot root denotations across all `5` `LkExprMap`s and `2` `LkExprPairSet`s.
   - Splits `lkDecodeModeVBlkInv` cleanly into `lkDecodeModeVBlkBodyInv` (bytes `blk + 0..400` +
     `univPinArrayMem pins pes`, excluding the 48-byte `lkAccelHooksMem` tail at `blk + 400#64`)
     `⋆ lkAccelHooksMem (blk + 400#64) ...` via `lkDecodeModeVBlkInv_iff_body_sep_hooks`,
     matching `SfNativeBinCtxInv` so callbacks frame `lkAccelHooksMem` with `inHook = 1#32`!
   - Proves `sfSafeEnvInv_empty`, `sfSafeEnvInv_preserve_roots`, `sfSafeMvTcInv_init`,
     `sfSafeTcInv_init`, `sfSafeMvTcInv_mvLocal`, `sfSafeMvTcInv_sync_env`, non-triviality/
     anti-vacuity rejections, and locality + `mvEnv`-sync preservation for both
     `lkDecodeModeVBlkInv` and `lkDecodeModeVBlkBodyInv`.
2. **Real Compiled `lk_sf_nat_from_sized_bytes` & `lk_sf_corevm_exec_cb` WPs & `sfCanonΓL1`
   Lifters (`0` mocks):**
   - FrameCalc V2.10 WPs (`lk_sf_nat_from_sized_bytes_wp`, `lk_sf_corevm_exec_cb_wp`) covering
     every branch (null guards, `scr_len > 16384`, all 4 OOM malloc/free rollbacks,
     `lk_ro_sized_bytes_{len,copy}`, `lqb0_validate_mod`, `lqb0_load_le`, `lqb0_exec`,
     `lk_nat_from_u64`, `lk_sf_nat_from_sized_bytes`, `lk_dec` OOM cleanup, and LIFO 4-block
     `c0_mheap_free` teardown).
   - Zero-mock lifters (`sfCanonΓL1_has_finish_mpz_limbs`, `sfCanonΓL1_has_nat_from_sized_bytes`,
     `sfCanonΓL1_has_corevm_exec_cb`) directly into `sfCanonΓL1 lkSfRtLiveMod ro`, plus
     `lkDecodeInv_as_roNat` and `lkDecodeInv_nat_from_sized_bytes` over `lkDecodeModel.inv`
     (consumed by `lkSfCoreVmExecCb_total_safe` in `UnivModeVTotalSafeCoreVm`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsMpzBridge
open Core.Spec Core.ExprMap Core.Abstract
open Env.Spec Env.ProofsEnv
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.Spec
open TypeChecker.EngineWpState
open Accel.CoreVM Accel.Hook.Codec Accel.Hook.EnvPinned Accel.Hook.Spec Accel.Hook.Cert
open Accel.Hook.ProofGateSpec Accel.Hook.DispatchWp Accel.Hook.DispatchWpCert
open Decode Kernel Wp Wp2 FullWpEmbed FullWpCanon FullWpBadHdr FullWpL1Check FullWpPlain
open UnivCanonAxiomsWpBase
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp6 UnivDecodeHelpersWp7
open UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpSpecs UnivDecodeBridgeWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVTotalSafeBase leaked arch imports: {arch.toList}"

private theorem mvBase_bagOfExprMapSlots_pos_key {s : LkExprMapSlot} {ss : List LkExprMapSlot}
    (hm : s ∈ ss) (hst : s.st = 1#32) : 0 < bagOfExprMapSlots ss s.key := by
  induction ss with
  | nil => cases hm
  | cons x xs ih =>
    dsimp only [bagOfExprMapSlots]
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [ite_eq_left hst]; exact bagAdd_pos_left (bagSingle_pos _)
    · by_cases hx : x.st = 1#32
      · rw [ite_eq_left hx]; exact bagAdd_pos_right (bagAdd_pos_right (ih htl))
      · rw [ite_eq_right hx]; exact ih htl

private theorem mvBase_bagOfExprMapSlots_pos_val {s : LkExprMapSlot} {ss : List LkExprMapSlot}
    (hm : s ∈ ss) (hst : s.st = 1#32) : 0 < bagOfExprMapSlots ss s.val := by
  induction ss with
  | nil => cases hm
  | cons x xs ih =>
    dsimp only [bagOfExprMapSlots]
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [ite_eq_left hst]; exact bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))
    · by_cases hx : x.st = 1#32
      · rw [ite_eq_left hx]; exact bagAdd_pos_right (bagAdd_pos_right (ih htl))
      · rw [ite_eq_right hx]; exact ih htl

private theorem mvBase_bagOfExprPsetSlots_pos_a {s : LkExprPsetSlot} {ss : List LkExprPsetSlot}
    (hm : s ∈ ss) (hst : s.st = 1#64) : 0 < bagOfExprPsetSlots ss s.a := by
  induction ss with
  | nil => cases hm
  | cons x xs ih =>
    dsimp only [bagOfExprPsetSlots]
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [ite_eq_left hst]; exact bagAdd_pos_left (bagSingle_pos _)
    · by_cases hx : x.st = 1#64
      · rw [ite_eq_left hx]; exact bagAdd_pos_right (bagAdd_pos_right (ih htl))
      · rw [ite_eq_right hx]; exact ih htl

private theorem mvBase_bagOfExprPsetSlots_pos_b {s : LkExprPsetSlot} {ss : List LkExprPsetSlot}
    (hm : s ∈ ss) (hst : s.st = 1#64) : 0 < bagOfExprPsetSlots ss s.b := by
  induction ss with
  | nil => cases hm
  | cons x xs ih =>
    dsimp only [bagOfExprPsetSlots]
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [ite_eq_left hst]; exact bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))
    · by_cases hx : x.st = 1#64
      · rw [ite_eq_left hx]; exact bagAdd_pos_right (bagAdd_pos_right (ih htl))
      · rw [ite_eq_right hx]; exact ih htl

private theorem mvBase_exprMapSlots_to_region {base : BitVec 64} :
    ∀ (xs : List LkExprMapSlot) {m : Mem 64},
      xs.length * 24 ≤ 2 ^ 64 → lkExprMapSlotsMem base xs m → region base (xs.length * 24) m
  | [], _, _, h => by simpa [lkExprMapSlotsMem, region_zero] using h
  | x :: xs, m, hfit, h => by
    simp only [lkExprMapSlotsMem, List.length_cons] at h hfit ⊢
    have hx : ∀ m1, x.atPtr base m1 → region base 24 m1 := fun m1 hx0 => by
      unfold LkExprMapSlot.atPtr at hx0
      have a0 := sep_mono (P := cell64 base x.key)
        (fun _ h0 => cell_to_region (b := 8) h0) (by fperm hx0)
      have a1 := sep_mono (P := cell64 (base + 8#64) x.val)
        (fun _ h0 => cell_to_region (b := 8) h0) (by fperm a0)
      have a2 := sep_mono (P := cell (t := i32) (base + 16#64) x.kh)
        (fun _ h0 => cell_to_region (b := 4) h0) (by fperm a1)
      have a3 := sep_mono (P := cell (t := i32) (base + 20#64) x.st)
        (fun _ h0 => cell_to_region (b := 4) h0) (by fperm a2)
      have m16 := sf_region_merge (a := base) (n₁ := 8) (n₂ := 8) (by decide) (by fperm a3)
      have m20 := sf_region_merge (a := base) (n₁ := 16) (n₂ := 4) (by decide) (by fperm m16)
      have m24 := sf_region_merge (a := base) (n₁ := 20) (n₂ := 4) (by decide)
        (by rw [← sep_emp (p := region (base + 20#64) 4)]; fperm m20)
      rwa [sep_emp] at m24
    have h1 := sep_mono hx h
    have h2 := sep_mono_r (fun _ hxs => mvBase_exprMapSlots_to_region xs (by omega) hxs) h1
    have hmg := region_merge_eq (a := base) (n1 := 24) (n2 := xs.length * 24)
      (n := (xs.length + 1) * 24) (by omega) hfit
    rwa [← hmg]

private theorem mvBase_exprPsetSlots_to_region {base : BitVec 64} :
    ∀ (xs : List LkExprPsetSlot) {m : Mem 64},
      xs.length * 32 ≤ 2 ^ 64 → lkExprPsetSlotsMem base xs m → region base (xs.length * 32) m
  | [], _, _, h => by simpa [lkExprPsetSlotsMem, region_zero] using h
  | x :: xs, m, hfit, h => by
    simp only [lkExprPsetSlotsMem, List.length_cons] at h hfit ⊢
    have hx : ∀ m1, x.atPtr base m1 → region base 32 m1 := fun m1 hx0 => by
      unfold LkExprPsetSlot.atPtr at hx0
      have a0 := sep_mono (P := cell64 base x.a)
        (fun _ h0 => cell_to_region (b := 8) h0) (by fperm hx0)
      have a1 := sep_mono (P := cell64 (base + 8#64) x.b)
        (fun _ h0 => cell_to_region (b := 8) h0) (by fperm a0)
      have a2 := sep_mono (P := cell (t := i32) (base + 16#64) x.ha)
        (fun _ h0 => cell_to_region (b := 4) h0) (by fperm a1)
      have a3 := sep_mono (P := cell (t := i32) (base + 20#64) x.hb)
        (fun _ h0 => cell_to_region (b := 4) h0) (by fperm a2)
      have a4 := sep_mono (P := cell64 (base + 24#64) x.st)
        (fun _ h0 => cell_to_region (b := 8) h0) (by fperm a3)
      have m16 := sf_region_merge (a := base) (n₁ := 8) (n₂ := 8) (by decide) (by fperm a4)
      have m20 := sf_region_merge (a := base) (n₁ := 16) (n₂ := 4) (by decide) (by fperm m16)
      have m24 := sf_region_merge (a := base) (n₁ := 20) (n₂ := 4) (by decide) (by fperm m20)
      have m32 := sf_region_merge (a := base) (n₁ := 24) (n₂ := 8) (by decide)
        (by rw [← sep_emp (p := region (base + 24#64) 8)]; fperm m24)
      rwa [sep_emp] at m32
    have h1 := sep_mono hx h
    have h2 := sep_mono_r (fun _ hxs => mvBase_exprPsetSlots_to_region xs (by omega) hxs) h1
    have hmg := region_merge_eq (a := base) (n1 := 32) (n2 := xs.length * 32)
      (n := (xs.length + 1) * 32) (by omega) hfit
    rwa [← hmg]

private theorem mvBase_exprMap_mem_es {d : LkDecodeExprMapData} {st : DecodeSt} {mp : BitVec 64}
    {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem st mp m) : d.es ∈ m := by
  unfold LkDecodeExprMapData.mem at hm; rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => rw [htok] at hm; exact False.elim hm
  | some allocSz =>
    rw [htok] at hm; rcases hm with ⟨hslen, hfit24, hlive, hsp⟩
    refine sep_mem_of_left (by fperm hsp :
      ((lkExprMapSlotsMem d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) allocSz) ⋆
       lkExprMapMem mp d.es d.cap d.len) m) fun _ hS => ?_
    have hreg := sep_mono (P := lkExprMapSlotsMem d.es d.slots)
      (fun _ hs => by
        have hr := mvBase_exprMapSlots_to_region d.slots (by omega) hs
        rwa [hslen] at hr) hS
    exact lkDecodeRawLive_region_mem_base hlive hreg

private theorem mvBase_exprPset_mem_es {d : LkDecodeExprPsetData} {st : DecodeSt} {sp : BitVec 64}
    {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem st sp m) : d.es ∈ m := by
  unfold LkDecodeExprPsetData.mem at hm; rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => rw [htok] at hm; exact False.elim hm
  | some allocSz =>
    rw [htok] at hm; rcases hm with ⟨hslen, hfit32, hlive, hsp⟩
    refine sep_mem_of_left (by fperm hsp :
      ((lkExprPsetSlotsMem d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆
       lkExprPsetMem sp d.es d.cap d.len) m) fun _ hS => ?_
    have hreg := sep_mono (P := lkExprPsetSlotsMem d.es d.slots)
      (fun _ hs => by
        have hr := mvBase_exprPsetSlots_to_region d.slots (by omega) hs
        rwa [hslen] at hr) hS
    exact lkDecodeRawLive_region_mem_base hlive hreg

public section

/-! ## 1. Concrete Non-Vacuous `sfSafeEnvInv` & `sfSafeMvTcInv` (`SfMvTcInvLocal`) -/

/-- Well-formedness invariant for one mutable `LkExprMap` over `lkDecodeModel`:
forbids malformed null-table/non-zero-cap descriptors and ensures live backing array + live
`LkExpr` denotations for every occupied `(key, val)` slot. -/
@[expose] def sfSafeExprMapInv (st : DecodeSt) (d : LkDecodeExprMapData) : Prop :=
  (d.es = 0#64 → d.cap = 0#64 ∧ d.len = 0#64 ∧ d.slots = [] ∧ d.tokEs = none) ∧
  (d.es ≠ 0#64 →
    0 < d.cap.toNat ∧ d.slots.length = d.cap.toNat ∧ d.cap.toNat * 24 < 2 ^ 64 ∧
    (∃ allocSz, d.tokEs = some allocSz ∧
      lkDecodeModel.rawLive st d.es (d.cap.toNat * 24) allocSz) ∧
    ∀ s ∈ d.slots, s.st = 1#32 →
      (∃ e1 : LkExpr, lkDecodeModel.denExpr st s.key e1) ∧
      (∃ e2 : LkExpr, lkDecodeModel.denExpr st s.val e2))

theorem sfSafeExprMapInv_empty (st : DecodeSt) :
    sfSafeExprMapInv st LkDecodeExprMapData.empty :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩

theorem sfSafeExprMapInv_preserve {d : LkDecodeExprMapData} {stA stB : DecodeSt} {mp : BitVec 64}
    {mM : Mem 64} (hmem : d.mem stA mp mM) (hinv : sfSafeExprMapInv stA d)
    (hp : LkDecodePreservesOn stA stB d.bag (fun q => q ∈ mM)) :
    sfSafeExprMapInv stB d := by
  refine ⟨hinv.1, fun hne => ?_⟩
  obtain ⟨hcPos, hlen, hfit, ⟨allocSz, htok, hlive⟩, hslots⟩ := hinv.2 hne
  refine ⟨hcPos, hlen, hfit,
    ⟨allocSz, htok, hp.2 d.es (d.cap.toNat * 24) allocSz (mvBase_exprMap_mem_es hne hmem) hlive⟩,
    fun s hs hst => ?_⟩
  obtain ⟨⟨e1, h1⟩, ⟨e2, h2⟩⟩ := hslots s hs hst
  exact ⟨⟨e1, hp.1 s.key (.expr e1) (mvBase_bagOfExprMapSlots_pos_key hs hst) h1⟩,
         ⟨e2, hp.1 s.val (.expr e2) (mvBase_bagOfExprMapSlots_pos_val hs hst) h2⟩⟩

/-- Well-formedness invariant for one mutable `LkExprPairSet` over `lkDecodeModel`. -/
@[expose] def sfSafeExprPsetInv (st : DecodeSt) (d : LkDecodeExprPsetData) : Prop :=
  (d.es = 0#64 → d.cap = 0#64 ∧ d.len = 0#64 ∧ d.slots = [] ∧ d.tokEs = none) ∧
  (d.es ≠ 0#64 →
    0 < d.cap.toNat ∧ d.slots.length = d.cap.toNat ∧ d.cap.toNat * 32 < 2 ^ 64 ∧
    (∃ allocSz, d.tokEs = some allocSz ∧
      lkDecodeModel.rawLive st d.es (d.cap.toNat * 32) allocSz) ∧
    ∀ s ∈ d.slots, s.st = 1#64 →
      (∃ e1 : LkExpr, lkDecodeModel.denExpr st s.a e1) ∧
      (∃ e2 : LkExpr, lkDecodeModel.denExpr st s.b e2))

theorem sfSafeExprPsetInv_empty (st : DecodeSt) :
    sfSafeExprPsetInv st LkDecodeExprPsetData.empty :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩

theorem sfSafeExprPsetInv_preserve {d : LkDecodeExprPsetData} {stA stB : DecodeSt} {sp : BitVec 64}
    {mS : Mem 64} (hmem : d.mem stA sp mS) (hinv : sfSafeExprPsetInv stA d)
    (hp : LkDecodePreservesOn stA stB d.bag (fun q => q ∈ mS)) :
    sfSafeExprPsetInv stB d := by
  refine ⟨hinv.1, fun hne => ?_⟩
  obtain ⟨hcPos, hlen, hfit, ⟨allocSz, htok, hlive⟩, hslots⟩ := hinv.2 hne
  refine ⟨hcPos, hlen, hfit,
    ⟨allocSz, htok, hp.2 d.es (d.cap.toNat * 32) allocSz (mvBase_exprPset_mem_es hne hmem) hlive⟩,
    fun s hs hst => ?_⟩
  obtain ⟨⟨e1, h1⟩, ⟨e2, h2⟩⟩ := hslots s hs hst
  exact ⟨⟨e1, hp.1 s.a (.expr e1) (mvBase_bagOfExprPsetSlots_pos_a hs hst) h1⟩,
         ⟨e2, hp.1 s.b (.expr e2) (mvBase_bagOfExprPsetSlots_pos_b hs hst) h2⟩⟩

/-- Translate `LkReducibilityHints` into `RoHintsVal`. -/
@[expose] def lkHintsToRo : LkReducibilityHints → RoHintsVal
  | .opaqueHint => .opaque_
  | .abbrevHint => .abbrev_
  | .regularHint h =>
    .regular h.toNat.toUInt8.toBitVec (h.toNat / 256).toUInt8.toBitVec
      (h.toNat / 65536).toUInt8.toBitVec (h.toNat / 16777216).toUInt8.toBitVec

/-- Translate `LkRecursorRule` into `RoRecRuleVal`. -/
@[expose] def lkRecRuleToRo (rr : LkRecursorRule) : RoRecRuleVal :=
  ⟨lkNameToRo rr.ctor, rr.nfields, lkExprToRo rr.rhs⟩

/-- Pack the 5 Lean `4.38.0` extra `InductiveVal` scalar booleans into `BitVec 8`. -/
@[expose] def lkInductFlags5 (imp ik hp he hle : Bool) : BitVec 8 :=
  (if imp then 1#8 else 0#8) ||| (if ik then 2#8 else 0#8) ||| (if hp then 4#8 else 0#8) |||
  (if he then 8#8 else 0#8) ||| (if hle then 16#8 else 0#8)

/-- Translate all `8` constructors of `LkConstInfo` into `RoConstInfoVal`. -/
@[expose] def lkConstInfoToRo : LkConstInfo → RoConstInfoVal
  | .axInfo v => .axInfo (lkConstValToRo v.toConstantVal) (if v.isUnsafe then 1#8 else 0#8)
  | .defnInfo v =>
    .defnInfo (lkConstValToRo v.toConstantVal) (lkExprToRo v.value) (lkHintsToRo v.hints)
      v.safety.toU8 (v.all.map lkNameToRo)
  | .thmInfo v => .thmInfo (lkConstValToRo v.toConstantVal)
  | .opaqueInfo v => .opaqueInfo (lkConstValToRo v.toConstantVal)
  | .quotInfo v => .quotInfo (lkConstValToRo v.toConstantVal) v.kind.toU8
  | .inductInfo v =>
    .inductInfo (lkConstValToRo v.toConstantVal) v.numParams v.numIndices v.numNested
      (v.all.map lkNameToRo) (v.ctors.map lkNameToRo)
      (if v.isRec then 1#8 else 0#8) (if v.isUnsafe then 1#8 else 0#8)
      (lkInductFlags5 v.isImpredicative v.isK v.hasProjections v.hasEta v.hasLargeElim)
  | .ctorInfo v =>
    .ctorInfo (lkConstValToRo v.toConstantVal) (lkNameToRo v.induct) v.cidx v.numParams
      v.numFields (if v.isUnsafe then 1#8 else 0#8)
  | .recInfo v =>
    .recInfo (lkConstValToRo v.toConstantVal) (v.all.map lkNameToRo) v.numParams v.numIndices
      v.numMotives v.numMinors (v.rules.map lkRecRuleToRo)
      (if v.k then 1#8 else 0#8) (if v.isUnsafe then 1#8 else 0#8)

/-- Optional `TheoremVal.value` projection matching `lkRoPushCinfoExprsSpec`. -/
@[expose] def lkConstInfoThmValToRo : LkConstInfo → Option RoExprVal
  | .thmInfo v => some (lkExprToRo v.value)
  | _ => none

/-- Name-depth hygiene (`depth ≤ 64`) for all metadata names and child expressions of `ci`. -/
@[expose] def lkConstInfoNamesDepthOk (ci : LkConstInfo) : Prop :=
  (∀ nm ∈ roConstInfoDeclNames (lkConstInfoToRo ci), nm.depth ≤ 64) ∧
  (∀ e ∈ roConstInfoDeclExprs (lkConstInfoToRo ci) (lkConstInfoThmValToRo ci),
    roExprNamesDepthOk e)

/-- Concrete non-vacuous loop-carried `LkEnv` invariant over `lkDecodeModel`:
requires `envRaw ≠ 0#64`, empty-table zeroing, and for populated tables power-of-2 capacity
`< 2 ^ 59`, live backing array `es`, and live `(name, cinfo)` denotations (with `depth ≤ 64` name
hygiene) in `st` for every occupied slot. -/
@[expose] def sfSafeEnvInv (st : DecodeSt) (envRaw : BitVec 64) (d : LkDecodeEnvData) : Prop :=
  envRaw ≠ 0#64 ∧
  (d.es = 0#64 → d.cap = 0#64 ∧ d.len = 0#64 ∧ d.tombs = 0#64 ∧ d.slots = [] ∧ d.tokEs = none) ∧
  (d.es ≠ 0#64 →
    0 < d.cap.toNat ∧ (d.cap &&& (d.cap - 1#64)) = 0#64 ∧ d.cap.toNat < 2 ^ 59 ∧
    d.slots.length = d.cap.toNat ∧
    (∃ allocSz, d.tokEs = some allocSz ∧
      lkDecodeModel.rawLive st d.es (d.cap.toNat * 32) allocSz) ∧
    ∀ s ∈ d.slots, (s.state &&& 3#64) = 1#64 →
      (∃ nm : LkName, lkDecodeModel.denName st s.name nm) ∧
      (∃ ci : LkConstInfo, lkDecodeModel.den st s.cinfo (.cinfo ci) ∧
        lkConstInfoNamesDepthOk ci))

theorem sfSafeEnvInv_empty (st : DecodeSt) (envRaw : BitVec 64) (hNe : envRaw ≠ 0#64) :
    sfSafeEnvInv st envRaw LkDecodeEnvData.empty :=
  ⟨hNe, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩

theorem sfSafeEnvInv_preserve_roots {stA stB : DecodeSt} {envRaw : BitVec 64}
    {d : LkDecodeEnvData} (hinv : sfSafeEnvInv stA envRaw d)
    (hp : lkDecodeModel.PreservesRoots stA stB d.bag) :
    sfSafeEnvInv stB envRaw d := by
  have hPosN : ∀ {s : LkEnvSlot} {ss : List LkEnvSlot},
      s ∈ ss → (s.state &&& 3#64) = 1#64 → 0 < bagOfEnvSlots ss s.name := by
    intro s ss hm hst
    induction ss with
    | nil => cases hm
    | cons x xs ih =>
      dsimp only [bagOfEnvSlots]
      rcases List.mem_cons.mp hm with rfl | htl
      · rw [ite_eq_left hst]; exact bagAdd_pos_left (bagSingle_pos _)
      · by_cases hx : (x.state &&& 3#64) = 1#64
        · rw [ite_eq_left hx]; exact bagAdd_pos_right (bagAdd_pos_right (ih htl))
        · rw [ite_eq_right hx]; exact ih htl
  have hPosC : ∀ {s : LkEnvSlot} {ss : List LkEnvSlot},
      s ∈ ss → (s.state &&& 3#64) = 1#64 → 0 < bagOfEnvSlots ss s.cinfo := by
    intro s ss hm hst
    induction ss with
    | nil => cases hm
    | cons x xs ih =>
      dsimp only [bagOfEnvSlots]
      rcases List.mem_cons.mp hm with rfl | htl
      · rw [ite_eq_left hst]; exact bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))
      · by_cases hx : (x.state &&& 3#64) = 1#64
        · rw [ite_eq_left hx]; exact bagAdd_pos_right (bagAdd_pos_right (ih htl))
        · rw [ite_eq_right hx]; exact ih htl
  refine ⟨hinv.1, hinv.2.1, fun hne => ?_⟩
  obtain ⟨hcPos, hpow, hcapLt, hlen, ⟨allocSz, htok, hlive⟩, hslots⟩ := hinv.2.2 hne
  refine ⟨hcPos, hpow, hcapLt, hlen, ⟨allocSz, htok, hp.2 d.es (d.cap.toNat * 32) allocSz hlive⟩,
    fun s hs hst => ?_⟩
  obtain ⟨⟨nm, hn⟩, ⟨ci, hc, hdep⟩⟩ := hslots s hs hst
  exact ⟨⟨nm, hp.1 s.name (.name nm) (hPosN hs hst) hn⟩,
         ⟨ci, hp.1 s.cinfo (.cinfo ci) (hPosC hs hst) hc, hdep⟩⟩

/-- **Concrete Non-Vacuous Mode-V & Loop `LkTcState` Invariant (`sfSafeMvTcInv`):**
enforces `blk ≠ 0#64`, non-null `ngPfx` denoting a live `LkName` in `st`, `mvEnv = 0#64 →
d.envVer = 0#64`, and full backing-array + occupied-slot denotation invariants across ALL `5`
`LkExprMap`s (`c0..c4`) and BOTH `LkExprPairSet`s (`s0..s1`). Works uniformly for BOTH Mode-V
`MvTcInv` (`mvEnv = 0#64` initially, then synced to `envRaw ≠ 0#64`) AND loop `TcInv`! -/
@[expose] def sfSafeMvTcInv (st : DecodeSt) (blk mvEnv : BitVec 64)
    (d : LkDecodeTcStateData) : Prop :=
  blk ≠ 0#64 ∧ d.ngPfx ≠ 0#64 ∧
  (∃ nmVal : LkName, lkDecodeModel.denName st d.ngPfx nmVal) ∧
  (mvEnv = 0#64 → d.envVer = 0#64) ∧
  sfSafeExprMapInv st d.c0 ∧ sfSafeExprMapInv st d.c1 ∧ sfSafeExprMapInv st d.c2 ∧
  sfSafeExprMapInv st d.c3 ∧ sfSafeExprMapInv st d.c4 ∧
  sfSafeExprPsetInv st d.s0 ∧ sfSafeExprPsetInv st d.s1

/-- Mode-V initialization theorem for `sfSafeMvTcInv` (`mvEnv = 0#64`, `envVer = 0#64`). -/
theorem sfSafeMvTcInv_init (st : DecodeSt) (blk nm : BitVec 64) (hblk : blk ≠ 0#64)
    (hNm : lkDecodeModel.denName st nm lkKernelFreshName) :
    sfSafeMvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64) :=
  ⟨hblk, lkDecodeModel.den_ne_zero st _ _ hNm, ⟨lkKernelFreshName, hNm⟩, fun _ => rfl,
   sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st,
   sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st,
   sfSafeExprPsetInv_empty st, sfSafeExprPsetInv_empty st⟩

/-- Outer loop `LkTcState` initialization theorem for `sfSafeMvTcInv` (`envRaw ≠ 0#64`). -/
theorem sfSafeTcInv_init (st : DecodeSt) (stRaw envRaw nm : BitVec 64)
    (hst : stRaw ≠ 0#64) (henv : envRaw ≠ 0#64)
    (hNm : lkDecodeModel.denName st nm lkKernelFreshName) :
    sfSafeMvTcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)) :=
  ⟨hst, lkDecodeModel.den_ne_zero st _ _ hNm, ⟨lkKernelFreshName, hNm⟩,
   fun h0 => absurd h0 henv,
   sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st,
   sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st,
   sfSafeExprPsetInv_empty st, sfSafeExprPsetInv_empty st⟩

/-- **Unconditional `SfMvTcInvLocal` Locality Theorem (`sfSafeMvTcInv_mvLocal`):**
proves `sfSafeMvTcInv` is strictly frame-local across ANY outer root-preserving allocation or
outer raw free disjoint from `mTc`! -/
theorem sfSafeMvTcInv_mvLocal (slabPtr blk : BitVec 64) (_hblk : blk ≠ 0#64) :
    SfMvTcInvLocal slabPtr blk sfSafeMvTcInv := by
  intro stA stB mvEnv d mTc hTc ⟨hblkNe, hngNe, ⟨nmVal, hnmDen⟩, hmv0,
    hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩ hp
  have hSubM : ∀ {P Q : Mem 64 → Prop}, (P ⋆ Q) mTc →
      ∃ mP, P mP ∧ ∀ q, q ∈ mP → q ∈ mTc := fun h => by
    obtain ⟨m1, m2, hu, _, h1, _⟩ := sep_iff.mp h
    exact ⟨m1, h1, fun q hq => by rw [← hu, union_eq, mem_union_iff]; exact Or.inl hq⟩
  unfold LkDecodeTcStateData.mem at hTc
  obtain ⟨mc0, hmc0, hsubC0⟩ := hSubM (by fperm hTc : (d.c0.mem stA (blk + 40#64) ⋆ _) mTc)
  obtain ⟨mc1, hmc1, hsubC1⟩ := hSubM (by fperm hTc : (d.c1.mem stA (blk + 64#64) ⋆ _) mTc)
  obtain ⟨mc2, hmc2, hsubC2⟩ := hSubM (by fperm hTc : (d.c2.mem stA (blk + 88#64) ⋆ _) mTc)
  obtain ⟨mc3, hmc3, hsubC3⟩ := hSubM (by fperm hTc : (d.c3.mem stA (blk + 112#64) ⋆ _) mTc)
  obtain ⟨mc4, hmc4, hsubC4⟩ := hSubM (by fperm hTc : (d.c4.mem stA (blk + 136#64) ⋆ _) mTc)
  obtain ⟨ms0, hms0, hsubS0⟩ := hSubM (by fperm hTc : (d.s0.mem stA (blk + 160#64) ⋆ _) mTc)
  obtain ⟨ms1, hms1, hsubS1⟩ := hSubM (by fperm hTc : (d.s1.mem stA (blk + 184#64) ⋆ _) mTc)
  have hngPos : 0 < d.bag d.ngPfx := by
    unfold LkDecodeTcStateData.bag; exact bagAdd_pos_left (bagSingle_pos _)
  refine ⟨hblkNe, hngNe, ⟨nmVal, hp.1 d.ngPfx (.name nmVal) hngPos hnmDen⟩, hmv0,
    sfSafeExprMapInv_preserve hmc0 hc0
      (hp.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) hsubC0),
    sfSafeExprMapInv_preserve hmc1 hc1
      (hp.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))) hsubC1),
    sfSafeExprMapInv_preserve hmc2 hc2
      (hp.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_left hq)))) hsubC2),
    sfSafeExprMapInv_preserve hmc3 hc3
      (hp.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_left hq))))) hsubC3),
    sfSafeExprMapInv_preserve hmc4 hc4
      (hp.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))))) hsubC4),
    sfSafeExprPsetInv_preserve hms0 hs0
      (hp.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))))))) hsubS0),
    sfSafeExprPsetInv_preserve hms1 hs1
      (hp.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))))))
        hsubS1)⟩

/-- Syncing `mvEnv := envRaw ≠ 0#64` with updated `envVer'` preserves `sfSafeMvTcInv`. -/
theorem sfSafeMvTcInv_sync_env {st : DecodeSt} {blk mvEnv envRaw envVer' : BitVec 64}
    {d : LkDecodeTcStateData} (henv : envRaw ≠ 0#64) (hinv : sfSafeMvTcInv st blk mvEnv d) :
    sfSafeMvTcInv st blk envRaw { d with envVer := envVer' } :=
  ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun h0 => absurd h0 henv,
   hinv.2.2.2.2.1, hinv.2.2.2.2.2.1, hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1,
   hinv.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2⟩

/-- Anti-vacuity: `sfSafeMvTcInv` strictly rejects null `ngPfx = 0#64`. -/
theorem sfSafeMvTcInv_rejects_null_ngPfx (st : DecodeSt) (blk mvEnv : BitVec 64)
    (d : LkDecodeTcStateData) (h0 : d.ngPfx = 0#64) : ¬ sfSafeMvTcInv st blk mvEnv d :=
  fun h => h.2.1 h0

/-- Anti-vacuity: `sfSafeMvTcInv` strictly rejects malformed null-table/non-zero-cap cache `c0`. -/
theorem sfSafeMvTcInv_rejects_bad_c0 (st : DecodeSt) (blk mvEnv : BitVec 64)
    (d : LkDecodeTcStateData) (he : d.c0.es = 0#64) (hc : d.c0.cap ≠ 0#64) :
    ¬ sfSafeMvTcInv st blk mvEnv d :=
  fun h => hc (h.2.2.2.2.1.1 he).1

/-- Specialized Mode-V block locality theorem for `sfSafeMvTcInv`. -/
theorem lkDecodeModeVBlkInv_safe_local {rt blk rsl ev roH pm cw cs pins np pCb pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {restRoots : Bag} (hblk : blk ≠ 0#64)
    (hMvRoots : SfModeVRootsIn rsl ev roH pm cw cs pes restRoots) :
    SfHookInvLocal restRoots
      (lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM) :=
  lkDecodeModeVBlkInv_local (sfSafeMvTcInv_mvLocal rt blk hblk) hMvRoots

/-- Updating `mvEnv := envRaw ≠ 0#64` (at `blk + 16#64`) and `envVer := envVer'` (at `blk + 208#64`)
preserves `lkDecodeModeVBlkInv sfSafeMvTcInv` cleanly! -/
theorem lkDecodeModeVBlkInv_sync_mvEnv
    {rt blk rsl ev roH pm cw cs pins np pCb pExec envRaw envVer' : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {st : DecodeSt} {mvTc : LkDecodeTcStateData}
    {mvEnvOld hits : BitVec 64} {m : Mem 64}
    (henv : envRaw ≠ 0#64)
    (hnp1 : 1 ≤ np.toNat) (hnpLe : np.toNat ≤ 256) (hpinsNe : pins ≠ 0#64)
    (hpesLen : pes.length = np.toNat)
    (hDen : ModeVBlobDen lkDecodeModel st rsl ev roH pm cw cs pes mvM)
    (hInv : sfSafeMvTcInv st blk mvEnvOld mvTc)
    (hm : ({ mvTc with envVer := envVer' }.mem st blk rt 0#64 envRaw ⋆
      lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits ⋆
      univPinArrayMem pins pes) m) :
    lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM
      st mvTc.bag m :=
  ⟨hnp1, hnpLe, hpinsNe, hpesLen, hDen, { mvTc with envVer := envVer' }, envRaw, hits, rfl,
   sfSafeMvTcInv_sync_env henv hInv, hm⟩

/-- **Split Mode-V Block Body Mid-Section (`blk + 216..400`, `184` B):**
holds `LkSfHookCfg`, `LkSfWpTrigger`, and `LkSfModeVCtx`, strictly EXCLUDING the 48-byte
`lkAccelHooksMem (blk + 400#64)` tail so `lk_cpp0_try_reduce_accel_gated` can hold `inHook = 1#32`
in its own frame without overlap or contradiction! -/
@[expose] def lkDecodeModeVBlkBodyMidMem (blk rsl ev roH pm cw cs pins np pExec : BitVec 64) :
    Mem 64 → Prop :=
  fun m =>
    ∃ (t0 t1 : BitVec 32) (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64),
      (lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         roH pm cw cs pExec u8 u9 u10 u11 u12) m

/-- **Split Mode-V Block Body Invariant (`blk + 0..400` + `univPinArrayMem pins pes`):**
owns embedded `mvTc` (`blk + 0..216`), `lkDecodeModeVBlkBodyMidMem` (`blk + 216..400`), and
`univPinArrayMem pins pes`, strictly excluding `lkAccelHooksMem (blk + 400#64)` — matching
`SfNativeBinCtxInv` so BOTH callbacks share a single disjoint `HookBodyInv` contract! -/
@[expose] def lkDecodeModeVBlkBodyInv
    (MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop)
    (rt blk rsl ev roH pm cw cs pins np pExec : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (st : DecodeSt) (hBag : Bag) (m : Mem 64) : Prop :=
  1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pins ≠ 0#64 ∧ pes.length = np.toNat ∧
  ModeVBlobDen lkDecodeModel st rsl ev roH pm cw cs pes mvM ∧
  ∃ (mvTc : LkDecodeTcStateData) (mvEnv : BitVec 64),
    hBag = mvTc.bag ∧
    MvTcInv st blk mvEnv mvTc ∧
    (mvTc.mem st blk rt 0#64 mvEnv ⋆
     lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec ⋆
     univPinArrayMem pins pes) m

/-- Exact spatial splitting/repacking equivalence: `lkDecodeModeVBlkInv` is identically
`lkDecodeModeVBlkBodyInv ⋆ lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 ...`! -/
theorem lkDecodeModeVBlkInv_iff_body_sep_hooks
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {rt blk rsl ev roH pm cw cs pins np pCb pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {st : DecodeSt} {hBag : Bag} {m : Mem 64} :
    lkDecodeModeVBlkInv MvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM st hBag m ↔
      ∃ (hits misses rej : BitVec 64),
        (lkDecodeModeVBlkBodyInv MvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM st hBag ⋆
         lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits misses rej) m := by
  constructor
  · rintro ⟨hnp1, hnpLe, hpins, hpesL, hDen, mvTc, mvEnv, hits, hEq, hMv, hm⟩
    obtain ⟨mTc, mRest, hu1, hd1, hTc, hRest⟩ := sep_iff.mp (by fperm hm :
      (mvTc.mem st blk rt 0#64 mvEnv ⋆
        (lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits ⋆
         univPinArrayMem pins pes)) m)
    obtain ⟨mMid, mPins, hu2, hd2,
      ⟨t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12, ms, rj, hMid⟩, hPins⟩ := sep_iff.mp hRest
    have hm1 : ((mvTc.mem st blk rt 0#64 mvEnv ⋆
        ((lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
          lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
          lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
            roH pm cw cs pExec u8 u9 u10 u11 u12) ⋆ univPinArrayMem pins pes)) ⋆
        lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits ms rj) m := by
      have h0 := sep_iff.mpr
        ⟨mTc, mRest, hu1, hd1, hTc, sep_iff.mpr ⟨mMid, mPins, hu2, hd2, hMid, hPins⟩⟩
      framecalc using h0
    refine ⟨hits, ms, rj, sep_mono (fun mB hmB => ⟨hnp1, hnpLe, hpins, hpesL, hDen, mvTc, mvEnv,
      hEq, hMv, ?_⟩) hm1⟩
    have hmB' : (lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec ⋆
        (mvTc.mem st blk rt 0#64 mvEnv ⋆ univPinArrayMem pins pes)) mB :=
      sep_mono (P := lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
        lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
          roH pm cw cs pExec u8 u9 u10 u11 u12)
        (fun _ h => ⟨t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12, h⟩) (by fperm hmB)
    fperm hmB'
  · rintro ⟨hits, ms, rj, hm⟩
    obtain ⟨mB, mHk, hu0, hd0,
      ⟨hnp1, hnpLe, hpins, hpesL, hDen, mvTc, mvEnv, hEq, hMv, hmB⟩, hHk⟩ := sep_iff.mp hm
    obtain ⟨mTc, mRest, hu1, hd1, hTc, hRest⟩ := sep_iff.mp (by fperm hmB :
      (mvTc.mem st blk rt 0#64 mvEnv ⋆
        (lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec ⋆
         univPinArrayMem pins pes)) mB)
    obtain ⟨mMid, mPins, hu2, hd2,
      ⟨t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12, hMid⟩, hPins⟩ := sep_iff.mp hRest
    have hm1 : ((lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
         lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
         lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
           roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
         lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits ms rj) ⋆
        (mvTc.mem st blk rt 0#64 mvEnv ⋆ univPinArrayMem pins pes)) m := by
      have h0 := sep_iff.mpr ⟨mB, mHk, hu0, hd0,
        sep_iff.mpr ⟨mTc, mRest, hu1, hd1, hTc, sep_iff.mpr ⟨mMid, mPins, hu2, hd2, hMid, hPins⟩⟩,
        hHk⟩
      framecalc using h0
    refine ⟨hnp1, hnpLe, hpins, hpesL, hDen, mvTc, mvEnv, hits, hEq, hMv, ?_⟩
    have hm2 : (lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits ⋆
        (mvTc.mem st blk rt 0#64 mvEnv ⋆ univPinArrayMem pins pes)) m :=
      sep_mono (P := lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
        lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
          roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
        lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits ms rj)
        (fun _ h => ⟨t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12, ms, rj, h⟩) hm1
    fperm hm2

/-- Frame-locality preservation for split `lkDecodeModeVBlkBodyInv sfSafeMvTcInv`. -/
theorem lkDecodeModeVBlkBodyInv_safe_local
    {rt blk rsl ev roH pm cw cs pins np pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {restRoots : Bag} (hblk : blk ≠ 0#64)
    (hMvRoots : SfModeVRootsIn rsl ev roH pm cw cs pes restRoots) :
    SfHookInvLocal restRoots
      (lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM) := by
  intro stA stB hb mH ⟨h1, h2, h3, h4, hDen, mvTc, mvEnv, hEq, hMvInv, hmH⟩ hp
  subst hEq
  obtain ⟨m1, m2, hu, hd, hTc, hRest⟩ := sep_iff.mp (by fperm hmH :
    (mvTc.mem stA blk rt 0#64 mvEnv ⋆
      (lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec ⋆
       univPinArrayMem pins pes)) mH)
  have hSubM : ∀ q, q ∈ m1 → q ∈ mH := fun q hq => by
    rw [← hu, union_eq, mem_union_iff]; exact Or.inl hq
  have hTcSub : ∀ {P Q : Mem 64 → Prop}, (P ⋆ Q) m1 →
      ∃ mP, P mP ∧ ∀ q, q ∈ mP → q ∈ mH := fun h => by
    obtain ⟨mA, _, huA, _, hA, _⟩ := sep_iff.mp h
    exact ⟨mA, hA, fun q hq => hSubM q (by rw [← huA, union_eq, mem_union_iff]; exact Or.inl hq)⟩
  have hTc' : mvTc.mem stB blk rt 0#64 mvEnv m1 := by
    have hTc0 : (mvTc.mem stA blk rt 0#64 mvEnv ⋆ emp) m1 := by rwa [sep_emp]
    unfold LkDecodeTcStateData.mem at hTc0 ⊢
    obtain ⟨mc0, hmc0, hsub0⟩ := hTcSub (by fperm hTc0 : (mvTc.c0.mem stA (blk + 40#64) ⋆ _) m1)
    obtain ⟨mc1, hmc1, hsub1⟩ := hTcSub (by fperm hTc0 : (mvTc.c1.mem stA (blk + 64#64) ⋆ _) m1)
    obtain ⟨mc2, hmc2, hsub2⟩ := hTcSub (by fperm hTc0 : (mvTc.c2.mem stA (blk + 88#64) ⋆ _) m1)
    obtain ⟨mc3, hmc3, hsub3⟩ := hTcSub (by fperm hTc0 : (mvTc.c3.mem stA (blk + 112#64) ⋆ _) m1)
    obtain ⟨mc4, hmc4, hsub4⟩ := hTcSub (by fperm hTc0 : (mvTc.c4.mem stA (blk + 136#64) ⋆ _) m1)
    obtain ⟨ms0, hms0, hsub5⟩ := hTcSub (by fperm hTc0 : (mvTc.s0.mem stA (blk + 160#64) ⋆ _) m1)
    obtain ⟨ms1, hms1, hsub6⟩ := hTcSub (by fperm hTc0 : (mvTc.s1.mem stA (blk + 184#64) ⋆ _) m1)
    have t0 := mvTc.c0.preserve (fun sz tk hne hl =>
      hp.2 _ sz tk (hsub0 _ (mvBase_exprMap_mem_es hne hmc0)) hl)
      (by fperm hTc0 : (mvTc.c0.mem stA (blk + 40#64) ⋆ _) m1)
    have t1 := mvTc.c1.preserve (fun sz tk hne hl =>
      hp.2 _ sz tk (hsub1 _ (mvBase_exprMap_mem_es hne hmc1)) hl)
      (by fperm t0 : (mvTc.c1.mem stA (blk + 64#64) ⋆ _) m1)
    have t2 := mvTc.c2.preserve (fun sz tk hne hl =>
      hp.2 _ sz tk (hsub2 _ (mvBase_exprMap_mem_es hne hmc2)) hl)
      (by fperm t1 : (mvTc.c2.mem stA (blk + 88#64) ⋆ _) m1)
    have t3 := mvTc.c3.preserve (fun sz tk hne hl =>
      hp.2 _ sz tk (hsub3 _ (mvBase_exprMap_mem_es hne hmc3)) hl)
      (by fperm t2 : (mvTc.c3.mem stA (blk + 112#64) ⋆ _) m1)
    have t4 := mvTc.c4.preserve (fun sz tk hne hl =>
      hp.2 _ sz tk (hsub4 _ (mvBase_exprMap_mem_es hne hmc4)) hl)
      (by fperm t3 : (mvTc.c4.mem stA (blk + 136#64) ⋆ _) m1)
    have t5 := mvTc.s0.preserve (fun sz tk hne hl =>
      hp.2 _ sz tk (hsub5 _ (mvBase_exprPset_mem_es hne hms0)) hl)
      (by fperm t4 : (mvTc.s0.mem stA (blk + 160#64) ⋆ _) m1)
    have t6 := mvTc.s1.preserve (fun sz tk hne hl =>
      hp.2 _ sz tk (hsub6 _ (mvBase_exprPset_mem_es hne hms1)) hl)
      (by fperm t5 : (mvTc.s1.mem stA (blk + 184#64) ⋆ _) m1)
    have t7 : (cell64 blk rt ⋆ cell64 (blk + 8#64) 0#64 ⋆ cell64 (blk + 16#64) mvEnv ⋆
      lkNameGenMem (blk + 24#64) mvTc.ngPfx mvTc.ngIdx ⋆
      mvTc.c0.mem stB (blk + 40#64) ⋆ mvTc.c1.mem stB (blk + 64#64) ⋆
      mvTc.c2.mem stB (blk + 88#64) ⋆ mvTc.c3.mem stB (blk + 112#64) ⋆
      mvTc.c4.mem stB (blk + 136#64) ⋆ mvTc.s0.mem stB (blk + 160#64) ⋆
      mvTc.s1.mem stB (blk + 184#64) ⋆ cell64 (blk + 208#64) mvTc.envVer) m1 := by
      have t6' : ((cell64 blk rt ⋆ cell64 (blk + 8#64) 0#64 ⋆ cell64 (blk + 16#64) mvEnv ⋆
        lkNameGenMem (blk + 24#64) mvTc.ngPfx mvTc.ngIdx ⋆
        mvTc.c0.mem stB (blk + 40#64) ⋆ mvTc.c1.mem stB (blk + 64#64) ⋆
        mvTc.c2.mem stB (blk + 88#64) ⋆ mvTc.c3.mem stB (blk + 112#64) ⋆
        mvTc.c4.mem stB (blk + 136#64) ⋆ mvTc.s0.mem stB (blk + 160#64) ⋆
        mvTc.s1.mem stB (blk + 184#64) ⋆ cell64 (blk + 208#64) mvTc.envVer) ⋆ emp) m1 := by
        framecalc using t6
      rwa [sep_emp] at t6'
    exact t7
  have hMvInv' := sfSafeMvTcInv_mvLocal rt blk hblk hTc hMvInv
    (hp.mono (fun _ hq => bagAdd_pos_left hq) hSubM)
  have hDen' := modeVBlobDen_preserve_of_den hDen
    (fun q v hq hd' => hp.1 q v (bagAdd_pos_right hq) hd') hMvRoots
  refine ⟨h1, h2, h3, h4, hDen', mvTc, mvEnv, rfl, hMvInv', ?_⟩
  have t := sep_iff.mpr ⟨m1, m2, hu, hd, hTc', hRest⟩; fperm t

/-- Syncing `mvEnv := envRaw ≠ 0#64` preserves split `lkDecodeModeVBlkBodyInv sfSafeMvTcInv`. -/
theorem lkDecodeModeVBlkBodyInv_sync_mvEnv
    {rt blk rsl ev roH pm cw cs pins np pExec envRaw envVer' : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {st : DecodeSt} {mvTc : LkDecodeTcStateData}
    {mvEnvOld : BitVec 64} {m : Mem 64}
    (henv : envRaw ≠ 0#64)
    (hnp1 : 1 ≤ np.toNat) (hnpLe : np.toNat ≤ 256) (hpinsNe : pins ≠ 0#64)
    (hpesLen : pes.length = np.toNat)
    (hDen : ModeVBlobDen lkDecodeModel st rsl ev roH pm cw cs pes mvM)
    (hInv : sfSafeMvTcInv st blk mvEnvOld mvTc)
    (hm : ({ mvTc with envVer := envVer' }.mem st blk rt 0#64 envRaw ⋆
      lkDecodeModeVBlkBodyMidMem blk rsl ev roH pm cw cs pins np pExec ⋆
      univPinArrayMem pins pes) m) :
    lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM
      st mvTc.bag m :=
  ⟨hnp1, hnpLe, hpinsNe, hpesLen, hDen, { mvTc with envVer := envVer' }, envRaw, rfl,
   sfSafeMvTcInv_sync_env henv hInv, hm⟩

/-- Base address membership (`blk` and `pins`) inside split `lkDecodeModeVBlkBodyInv`. -/
theorem lkDecodeModeVBlkBodyInv_mem_base
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {rt blk rsl ev roH pm cw cs pins np pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {st : DecodeSt} {hb : Bag} {mH : Mem 64} {q : BitVec 64}
    (h : lkDecodeModeVBlkBodyInv MvTcInv rt blk rsl ev roH pm cw cs pins np pExec pes mvM st hb mH)
    (hq : q = blk ∨ q = pins) :
    q ∈ mH := by
  rcases h with ⟨hnp1, _, _, hpesLen, _, mvTc, _, _, _, hm⟩
  rcases hq with rfl | rfl
  · exact sep_mem_of_left (by fperm hm : (mvTc.mem st q rt 0#64 _ ⋆ _) mH)
      fun _ htc => mvTc.mem_base htc
  · rcases pes with _ | ⟨e0, rest⟩
    · simp at hpesLen; omega
    · unfold univPinArrayMem univPinEntryMem at hm
      exact sep_mem_of_left (by fperm hm : (cell64 q e0.1 ⋆ _) mH) fun _ hc =>
        region_mem_base (n := 8) (by decide)
          ⟨Int.toBytes 8 e0.1.toInt, by rw [Int.toBytes_length], hc.symm⟩

/-! ## 2. Real Compiled `lk_sf_nat_from_sized_bytes` & `lk_sf_corevm_exec_cb` WPs (`0` Mocks) -/

/-- Exact 48-byte spatial layout of `LkSfCoreVmHdr` (`Decode.lean:170-177`). -/
@[expose] def lkSfCoreVmHdrMem (p progLen inLen cfgScr cfgFuel cfgWork pad : BitVec 64) :
    Mem 64 → Prop :=
  cell64 p progLen ⋆ cell64 (p + 8#64) inLen ⋆ cell64 (p + 16#64) cfgScr ⋆
  cell64 (p + 24#64) cfgFuel ⋆ cell64 (p + 32#64) cfgWork ⋆ cell64 (p + 40#64) pad

theorem lkSfCoreVmHdrMem_to_region48 {p a0 a1 a2 a3 a4 a5 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkSfCoreVmHdrMem p a0 a1 a2 a3 a4 a5 ⋆ R) m) : (region p 48 ⋆ R) m := by
  have ha : (array64 p [a0, a1, a2, a3, a4, a5] ⋆ R) m := by
    unfold lkSfCoreVmHdrMem at hm; simp only [array64, BitVec.add_assoc] at hm ⊢
    framecalc using hm
  exact sf_array64_to_region (by simp) ha

theorem region48_to_lkSfCoreVmHdrMem {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 48 ⋆ R) m) :
    ∃ a0 a1 a2 a3 a4 a5 : BitVec 64, (lkSfCoreVmHdrMem p a0 a1 a2 a3 a4 a5 ⋆ R) m := by
  obtain ⟨xs, hxlen, hxa⟩ := sf_region_split_u64s (base := p) (n := 6) (by decide) hm
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hxlen)
  refine ⟨a0, a1, a2, a3, a4, a5, ?_⟩
  unfold lkSfCoreVmHdrMem; simp only [array64, sep_emp, BitVec.add_assoc] at hxa ⊢
  framecalc using hxa

/-- Pure 64-bit little-endian word pack of `bs[base..base+7]`
(matching `lk_sf_nat_from_sized_bytes`). -/
@[expose] def sfPackWord64At (bs : List UInt8) (base : Nat) : BitVec 64 :=
  (bs.getD base 0).toBitVec.setWidth 64 |||
  ((bs.getD (base + 1) 0).toBitVec.setWidth 64 <<< 8#64) |||
  ((bs.getD (base + 2) 0).toBitVec.setWidth 64 <<< 16#64) |||
  ((bs.getD (base + 3) 0).toBitVec.setWidth 64 <<< 24#64) |||
  ((bs.getD (base + 4) 0).toBitVec.setWidth 64 <<< 32#64) |||
  ((bs.getD (base + 5) 0).toBitVec.setWidth 64 <<< 40#64) |||
  ((bs.getD (base + 6) 0).toBitVec.setWidth 64 <<< 48#64) |||
  ((bs.getD (base + 7) 0).toBitVec.setWidth 64 <<< 56#64)

/-- Pure tail-limb accumulator for `rem = len % 8` bytes with sentinel bit `1 << (rem * 8)`. -/
@[expose] def sfPackTailBytesAux (bs : List UInt8) (base : Nat) : Nat → BitVec 64 → BitVec 64
  | 0, acc => acc
  | k + 1, acc =>
    let b := (bs.getD (base + k) 0).toBitVec.setWidth 64
    sfPackTailBytesAux bs base k (acc ||| (b <<< BitVec.ofNat 64 (k * 8)))

/-- Pure scalar packed-`Nat` value for `len ≤ 7` (`((1 << (len*8) | bytes) << 1) | 1`). -/
@[expose] def sfPackSmallSizedBytes (bs : List UInt8) (len : Nat) : BitVec 64 :=
  let v0 : BitVec 64 := 1#64 <<< BitVec.ofNat 64 (len * 8)
  let go : Nat → BitVec 64 → BitVec 64 := fun k acc =>
    (List.range k).foldl (fun a i =>
      a ||| ((bs.getD i 0).toBitVec.setWidth 64 <<< BitVec.ofNat 64 (i * 8))) acc
  ((go len v0) <<< 1#64) ||| 1#64

/-- Pure limb-list packed for `len > 7` (`nlimbs = len / 8 + 1` words). -/
@[expose] def sfPackLargeLimbs (bs : List UInt8) (len : Nat) : List (BitVec 64) :=
  let fw := len / 8
  let rem := len % 8
  let tail0 : BitVec 64 := 1#64 <<< BitVec.ofNat 64 (rem * 8)
  let tail : BitVec 64 := (List.range rem).foldl (fun a b =>
    a ||| ((bs.getD (fw * 8 + b) 0).toBitVec.setWidth 64 <<< BitVec.ofNat 64 (b * 8))) tail0
  (List.range fw).map (fun w => sfPackWord64At bs (w * 8)) ++ [tail]

/-- Complete CPS contract for `lk_sf_nat_from_sized_bytes(rt, buf, len)`:
handles null/oversize rejection (`rt = 0 ∨ 268435456 ≤ len`), scalar path (`len ≤ 7`, zero
allocations), AND heap-limb path (`len > 7`: allocates `((len >> 3) + 1) * 8` B, fills limbs,
calls `lk_finish_mpz_limbs`)! -/
@[expose] def lkSfNatFromSizedBytesSpec
    (S_mal : Spec [i64, i64] [i64]) (S_fin : Spec [i64, i64, i64] [i64]) :
    Spec [i64, i64, i64] [i64] :=
  fun (rt, buf, len, ()) m Q _ =>
    if rt = 0#64 ∨ (268435456#64 : BitVec 64).ule len = true then Q (0#64, ()) m
    else ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = len.toNat ∧ (bytes buf bs ⋆ R) m ∧
      if len.ule 7#64 = true then
        Q (sfPackSmallSizedBytes bs len.toNat, ()) m
      else
        let nlimbs : BitVec 64 := (len >>> 3#64) + 1#64
        lkCps S_mal (rt, nlimbs <<< 3#64, ()) (fun (lp, ()) m1 =>
          if lp = 0#64 then Q (0#64, ()) m1
          else ∃ (oldLimbs : List (BitVec 64)) (Rl : Mem 64 → Prop),
            oldLimbs.length = nlimbs.toNat ∧
            (bytes buf bs ⋆ array64 lp oldLimbs ⋆ Rl) m1 ∧
            ∀ m2, (bytes buf bs ⋆ array64 lp (sfPackLargeLimbs bs len.toNat) ⋆ Rl) m2 →
              lkCps S_fin (rt, lp, nlimbs, ()) Q m2) m

theorem lkSfNatFromSizedBytesSpec_mono {S_mal : Spec [i64, i64] [i64]}
    {S_fin : Spec [i64, i64, i64] [i64]} (hMa : SpecMono S_mal) (hFi : SpecMono S_fin) :
    SpecMono (lkSfNatFromSizedBytesSpec S_mal S_fin) := by
  rintro ⟨rt, buf, len, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfNatFromSizedBytesSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ (268435456#64 : BitVec 64).ule len = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨bs, R, hlen, hm, hbr⟩
  refine ⟨bs, R, hlen, hm, ?_⟩
  by_cases h7 : len.ule 7#64 = true
  · rw [ite_eq_left h7] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right h7] at hbr ⊢
  refine hMa _ _ _ _ _ _ hbr fun ⟨lp, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hlp : lp = 0#64
  · rw [ite_eq_left hlp] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hlp] at h1 ⊢; rcases h1 with ⟨ols, Rl, holl, hm1, hk2⟩
  exact ⟨ols, Rl, holl, hm1, fun m2 hm2 => hFi _ _ _ _ _ _ (hk2 m2 hm2) hi⟩

end

private theorem mvBase_load_u8_bytes {m : Mem 64} {p : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {i : Nat} (hi : i < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes p bs ⋆ R) m) :
    loadVal m i8 (p + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec := by
  have hAt : (Eq (bs.At p) ⋆ R) m := hm
  have hsp : Eq (bs.At p) =
      (Eq ((bs.take i).At p) ⋆ Eq ((bs.drop i).At (p + BitVec.ofNat 64 i))) := by
    have h := eq_append_At p (bs.take i) (bs.drop i) (by simp; omega)
    rw [List.take_append_drop, List.length_take_of_le (by omega)] at h; exact h
  have hdrop : bs.drop i = (bs[i]'hi) :: bs.drop (i + 1) := List.drop_eq_getElem_cons hi
  have h1b : ∀ b : UInt8, ∀ q : BitVec 64, Eq ([b].At q) = cell (t := i8) q b.toBitVec := by
    intro b q
    have hb : Int.toBytes 1 b.toBitVec.toInt = [b] := by
      have htk : b.toBitVec.toInt.take 8 = (b.toBitVec.toNat : Int) := by
        dsimp only [Int.take]
        have hlt : (b.toBitVec.toNat : Int) < (2 : Int) ^ 8 := by exact_mod_cast b.toBitVec.isLt
        rw [BitVec.toInt]; split
        · exact Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt
        · rw [show ((2 ^ 8 : Nat) : Int) = (2 : Int) ^ 8 by decide, Int.sub_emod, Int.emod_self,
            Int.sub_zero, Int.emod_emod]
          exact Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt
      rw [← Int.toBytes_emod 1 b.toBitVec.toInt, show 8 * 1 = 8 from rfl, htk]
      simp only [Int.toBytes, Int.take]
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast b.toBitVec.isLt)]
      change [UInt8.ofNat b.toNat] = [b]; rw [UInt8.ofNat_toNat]
    funext mx; apply propext
    change (([b].At q) = mx) ↔
      (((Int.toBytes (i8.bytes) ((toBits i8 b.toBitVec).setWidth (8 * i8.bytes)).toInt).At q) = mx)
    have hb' :
        Int.toBytes (i8.bytes) ((toBits i8 b.toBitVec).setWidth (8 * i8.bytes)).toInt = [b] := hb
    rw [hb']
  have hsp2 : Eq ((bs.drop i).At (p + BitVec.ofNat 64 i)) =
      (cell (t := i8) (p + BitVec.ofNat 64 i) (bs[i]'hi).toBitVec ⋆
       Eq ((bs.drop (i + 1)).At (p + BitVec.ofNat 64 i + 1#64))) := by
    rw [hdrop]
    have h := eq_append_At (p + BitVec.ofNat 64 i) [bs[i]'hi] (bs.drop (i + 1)) (by simp; omega)
    simp only [List.singleton_append, List.length_singleton] at h; rw [h, h1b]
  rw [hsp, hsp2] at hAt
  exact loadVal_cell (by decide) (by framecalc using hAt)

private theorem mvBase_range_foldl_succ {α : Type _} (f : α → Nat → α) (a : α) (n : Nat) :
    (List.range (n + 1)).foldl f a = f ((List.range n).foldl f a) n := by
  rw [List.range_succ, List.foldl_append]; rfl

private theorem mvBase_getD_eq_getElem {bs : List UInt8} {i : Nat} (hi : i < bs.length) :
    bs.getD i 0 = bs[i]'hi := by
  simp [List.getD, List.getElem?_eq_getElem hi]

private theorem mvBase_array64_split {base : BitVec 64} :
    ∀ (xs : List (BitVec 64)) (i : Nat) (hi : i < xs.length),
      array64 base xs =
        (array64 base (xs.take i) ⋆
         cell64 (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆
         array64 (base + BitVec.ofNat 64 ((i + 1) * 8)) (xs.drop (i + 1)))
  | [], _, hi => nomatch hi
  | x :: xs, 0, _ => by
    simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, array64,
      Nat.zero_mul, Nat.zero_add, Nat.one_mul, List.getElem_cons_zero, BitVec.add_zero, emp_sep]
    rfl
  | x :: xs, i + 1, hi => by
    have ih := mvBase_array64_split (base := base + 8#64) xs i (Nat.lt_of_succ_lt_succ hi)
    have h1 : (base + 8#64) + BitVec.ofNat 64 (i * 8) = base + BitVec.ofNat 64 ((i + 1) * 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have h2 : (base + 8#64) + BitVec.ofNat 64 ((i + 1) * 8) =
        base + BitVec.ofNat 64 ((i + 1 + 1) * 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    simp only [List.take_succ_cons, List.drop_succ_cons, array64, List.getElem_cons_succ]
    change cell64 base x ⋆ array64 (base + 8#64) xs =
      cell64 base x ⋆ array64 (base + 8#64) (xs.take i) ⋆
        cell64 (base + BitVec.ofNat 64 ((i + 1) * 8)) (xs[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
        array64 (base + BitVec.ofNat 64 ((i + 1 + 1) * 8)) (xs.drop (i + 1))
    rw [ih, h1, h2]; ac_rfl

private theorem mvBase_array64_set_split {base : BitVec 64} {xs : List (BitVec 64)}
    {i : Nat} (hi : i < xs.length) (v : BitVec 64) :
    array64 base (xs.set i v) =
      (array64 base (xs.take i) ⋆
       cell64 (base + BitVec.ofNat 64 (i * 8)) v ⋆
       array64 (base + BitVec.ofNat 64 ((i + 1) * 8)) (xs.drop (i + 1))) := by
  have hi' : i < (xs.set i v).length := by simpa using hi
  rw [mvBase_array64_split (xs.set i v) i hi', List.getElem_set_self hi']
  have ht : (xs.set i v).take i = xs.take i := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    have hji : j < i := by simp only [List.length_take] at hj2; omega
    simp only [List.getElem_take]
    exact List.getElem_set_ne (by omega : i ≠ j) _
  have hd : (xs.set i v).drop (i + 1) = xs.drop (i + 1) := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_drop]
    exact List.getElem_set_ne (by omega : i ≠ i + 1 + j) _
  rw [ht, hd]

private theorem mvBase_shl3_eq {x : BitVec 64} (_hlt : x.toNat * 8 < 2 ^ 64) :
    x <<< (3#64 : BitVec 64) = BitVec.ofNat 64 (x.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  change (x <<< 3).toNat = _
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]

private theorem mvBase_ushr3_toNat (x : BitVec 64) :
    (x >>> (3#64 : BitVec 64)).toNat = x.toNat / 8 := by
  change (x >>> 3).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem mvBase_shl_mod64 (a k : BitVec 64) (hlt : k.toNat < 64) :
    a <<< (k.toNat % 64) = a <<< k := by
  rw [Nat.mod_eq_of_lt hlt]; rfl

public section

/-- **Real Compiled FrameCalc V2.10 WP for `lk_sf_nat_from_sized_bytes`** (`Decode.lean:784-827`,
`0` mocks, covers null/oversize reject, scalar `len ≤ 7` loop, AND `len > 7` heap-limb loop +
`lk_finish_mpz_limbs`). -/
theorem lk_sf_nat_from_sized_bytes_wp (Γ : Env)
    {S_mal : Spec [i64, i64] [i64]} {S_fin : Spec [i64, i64, i64] [i64]}
    (hMa : SpecMono S_mal) (hFi : SpecMono S_fin)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFin : Γ.Has "lk_finish_mpz_limbs" S_fin) :
    ∀ xs m Q X, lkSfNatFromSizedBytesSpec S_mal S_fin xs m Q X →
      Func.wp Γ lk_sf_nat_from_sized_bytes.body xs m Q X := by
  dsimp [lk_sf_nat_from_sized_bytes]; rintro ⟨rt, buf, len, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_nat_from_sized_bytes_body
  dsimp only [lkSfNatFromSizedBytesSpec] at h
  by_cases h0 : rt = 0#64 ∨ (268435456#64 : BitVec 64).ule len = true
  · rw [ite_eq_left h0] at h
    rcases h0 with rfl | hge
    · sym => fsteps
    · by_cases hrt : rt = 0#64
      · subst hrt; sym => fsteps
      · have hultF : len.ult 268435456#64 = false := by
          simp only [BitVec.ule, decide_eq_true_eq] at hge
          simp only [BitVec.ult, decide_eq_false_iff_not]; omega
        sym => fsteps
  rw [ite_eq_right h0] at h
  have ⟨hrt0, hgeF⟩ := not_or.mp h0
  have hlt256 : len.toNat < 268435456 := by
    have hf : (268435456#64 : BitVec 64).ule len = false := Bool.eq_false_iff.mpr hgeF
    simp only [BitVec.ule, decide_eq_false_iff_not,
      show (268435456#64 : BitVec 64).toNat = 268435456 from rfl] at hf
    omega
  have hult256 : len.ult 268435456#64 = true := by
    simp only [BitVec.ult, decide_eq_true_eq,
      show (268435456#64 : BitVec 64).toNat = 268435456 from rfl]; omega
  rcases h with ⟨bs, R, hbsLen, hm0, hbr⟩
  by_cases h7 : len.ule 7#64 = true
  · rw [ite_eq_left h7] at hbr
    have hle7 : len.toNat ≤ 7 := by
      simp only [BitVec.ule, decide_eq_true_eq, show (7#64 : BitVec 64).toNat = 7 from rfl] at h7
      exact h7
    have hgt7F : (7#64 : BitVec 64).ult len = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not,
        show (7#64 : BitVec 64).toNat = 7 from rfl]; omega
    have hsh0 : (len <<< 3#64) = BitVec.ofNat 64 (len.toNat * 8) := mvBase_shl3_eq (by omega)
    have hsh0Lt : (len <<< 3#64).toNat < 64 := by
      rw [hsh0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record_mem (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
        (fun s => (s.1, s.2, ())) (fun s => len.toNat - s.2.toNat)
        (fun s ml => ml = m ∧ s.2.toNat ≤ len.toNat ∧
          s.1 = (List.range s.2.toNat).foldl (fun a i =>
            a ||| ((bs.getD i 0).toBitVec.setWidth 64 <<< BitVec.ofNat 64 (i * 8)))
            (1#64 <<< BitVec.ofNat 64 (len.toNat * 8)))
        (fun _L hL => by
          dsimp only [wp, vals, Arg.val]
          have h1 : (1#64 : BitVec 64) <<< ((len <<< 3#64).toNat % 64) =
              1#64 <<< BitVec.ofNat 64 (len.toNat * 8) := by
            rw [mvBase_shl_mod64 _ _ hsh0Lt, hsh0]
          exact hL (1#64 <<< ((len <<< 3#64).toNat % 64), 0#64) m
            ⟨rfl, Nat.zero_le _, by simpa using h1⟩)
        fun _L ⟨v, i⟩ ml ⟨hmEq, hile, hvEq⟩ ih => ?_
      subst hmEq; dsimp only [Blocks.get] at hile hvEq ⊢
      by_cases hilt : i.toNat < len.toNat
      · have hult : i.ult len = true := by simp [BitVec.ult, hilt]
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hld : loadVal ml i8 (buf + i) = some (bs[i.toNat]'(by omega)).toBitVec := by
          have h := mvBase_load_u8_bytes (i := i.toNat) (by omega) (by omega) hm0
          rwa [BitVec.ofNat_toNat] at h
        have hshI : (i <<< 3#64) = BitVec.ofNat 64 (i.toNat * 8) := mvBase_shl3_eq (by omega)
        have hshILt : (i <<< 3#64).toNat < 64 := by
          rw [hshI, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        clear hm0
        sym => fsteps; ftactic =>
          have hv' : (v ||| ((bs[i.toNat]'(by omega)).toBitVec.setWidth 64 <<<
              ((i <<< 3#64).toNat % 64))) =
              (List.range (i + 1#64).toNat).foldl (fun a j =>
                a ||| ((bs.getD j 0).toBitVec.setWidth 64 <<< BitVec.ofNat 64 (j * 8)))
                (1#64 <<< BitVec.ofNat 64 (len.toNat * 8)) := by
            rw [mvBase_shl_mod64 _ _ hshILt, hi1, mvBase_range_foldl_succ, ← hvEq, hshI,
              mvBase_getD_eq_getElem (by omega)]
          refine ⟨(bs[i.toNat]'(by omega)).toBitVec, hld, ?_⟩
          have hnext := ih (v ||| ((bs[i.toNat]'(by omega)).toBitVec.setWidth 64 <<<
              ((i <<< 3#64).toNat % 64)), i + 1#64) ml (by dsimp only; rw [hi1]; omega)
            ⟨rfl, by dsimp only; rw [hi1]; omega, hv'⟩
          clear ih; sym => fsteps
      · have hult : i.ult len = false := by simp [BitVec.ult, hilt]
        have hiEq : i.toNat = len.toNat := by omega
        rw [hiEq] at hvEq; clear ih
        unfold sfPackSmallSizedBytes at hbr
        have hret : ((v <<< 1#64) ||| 1#64) =
            (((List.range len.toNat).foldl (fun a j =>
              a ||| ((bs.getD j 0).toBitVec.setWidth 64 <<< BitVec.ofNat 64 (j * 8)))
              (1#64 <<< BitVec.ofNat 64 (len.toNat * 8))) <<< 1#64) ||| 1#64 := by
          rw [hvEq]
        rw [← hret] at hbr; sym => fsteps
  -- Large path (`len > 7`)
  rw [ite_eq_right h7] at hbr
  have hgt7 : 7 < len.toNat := by
    have hf : len.ule 7#64 = false := Bool.eq_false_iff.mpr h7
    simp only [BitVec.ule, decide_eq_false_iff_not,
      show (7#64 : BitVec 64).toNat = 7 from rfl] at hf
    omega
  have hult7 : (7#64 : BitVec 64).ult len = true := by
    simp only [BitVec.ult, decide_eq_true_eq, show (7#64 : BitVec 64).toNat = 7 from rfl]; omega
  sym => fsteps; ftactic =>
    refine wp_call_m hMal hMa hbr fun ⟨lp, ⟨⟩⟩ m1 h1 => ?_
    clear hm0; dsimp only at h1 ⊢
    by_cases hlp : lp = 0#64
    · rw [ite_eq_left hlp] at h1; subst hlp; sym => fsteps
    rw [ite_eq_right hlp] at h1
    rcases h1 with ⟨oldLimbs, Rl, holl, hm1, hkFin⟩
    have hfwTn : (len >>> 3#64).toNat = len.toNat / 8 := mvBase_ushr3_toNat len
    have hnlTn : ((len >>> 3#64) + 1#64).toNat = len.toNat / 8 + 1 := by
      rw [BitVec.toNat_add, hfwTn, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hremTn : (len &&& 7#64).toNat = len.toNat % 8 := by
      rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    sym => fsteps_nogrp; ftactic =>
      -- Word-packing loop `w = 0 .. full_words - 1`
      refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
        (fun w => (w, ())) (fun w => len.toNat / 8 - w.toNat)
        (fun w ml => w.toNat ≤ len.toNat / 8 ∧
          ∃ xs : List (BitVec 64), xs.length = len.toNat / 8 + 1 ∧
            xs.take w.toNat = (List.range w.toNat).map (fun j => sfPackWord64At bs (j * 8)) ∧
            (bytes buf bs ⋆ array64 lp xs ⋆ Rl) ml)
        (fun _L hL => by
          dsimp only [wp, vals, Arg.val]
          exact hL 0#64 m1 ⟨Nat.zero_le _, oldLimbs, by omega, by simp, hm1⟩)
        fun _L w ml ⟨hwle, xs, hxsLen, hxsPref, hml⟩ ih => ?_
      dsimp only [Blocks.get] at hwle hxsLen hxsPref ⊢
      by_cases hwlt : w.toNat < len.toNat / 8
      · have hultW : w.ult (len >>> 3#64) = true := by
          simp only [BitVec.ult, decide_eq_true_eq, hfwTn]; exact hwlt
        have hw1 : (w + 1#64).toNat = w.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hbaseEq : (w <<< 3#64) = BitVec.ofNat 64 (w.toNat * 8) := mvBase_shl3_eq (by omega)
        have hw8lt : ∀ k : Nat, k < 8 → w.toNat * 8 + k < bs.length := fun k hk => by
          have := Nat.div_add_mod len.toNat 8; omega
        have hldB : ∀ k : Nat, (hk : k < 8) →
            loadVal ml i8 (buf + ((w <<< 3#64) + BitVec.ofNat 64 k)) =
              some (bs[w.toNat * 8 + k]'(hw8lt k hk)).toBitVec := fun k hk => by
          have h := mvBase_load_u8_bytes (i := w.toNat * 8 + k) (hw8lt k hk) (by omega)
            (by fperm hml : (bytes buf bs ⋆ _) ml)
          rw [BitVec.ofNat_add, ← hbaseEq] at h
          exact h
        have hld0 : loadVal ml i8 (buf + (w <<< 3#64)) =
            some (bs[w.toNat * 8]'(hw8lt 0 (by decide))).toBitVec := by
          have h := hldB 0 (by decide); simpa using h
        have hspA : (cell64 (lp + BitVec.ofNat 64 (w.toNat * 8)) (xs[w.toNat]'(by omega)) ⋆
            (array64 lp (xs.take w.toNat) ⋆
             array64 (lp + BitVec.ofNat 64 ((w.toNat + 1) * 8)) (xs.drop (w.toNat + 1)) ⋆
             bytes buf bs ⋆ Rl)) ml := by
          have h := hml
          rw [mvBase_array64_split xs w.toNat (by omega)] at h; fperm h
        have hmul8 : w * 8#64 = BitVec.ofNat 64 (w.toNat * 8) :=
          bv64_mul_eq w 8 (by decide) (by omega)
        have hld1 := hldB 1 (by decide); have hld2 := hldB 2 (by decide)
        have hld3 := hldB 3 (by decide); have hld4 := hldB 4 (by decide)
        have hld5 := hldB 5 (by decide); have hld6 := hldB 6 (by decide)
        have hld7 := hldB 7 (by decide)
        have hst := store_cell64 (sfPackWord64At bs (w.toNat * 8)) hspA
        rw [← hmul8] at hst
        have hwd : ((((((((bs[w.toNat * 8]'(hw8lt 0 (by decide))).toBitVec.setWidth 64 |||
            ((bs[w.toNat * 8 + 1]'(hw8lt 1 (by decide))).toBitVec.setWidth 64 <<< 8#64)) |||
            ((bs[w.toNat * 8 + 2]'(hw8lt 2 (by decide))).toBitVec.setWidth 64 <<< 16#64)) |||
            ((bs[w.toNat * 8 + 3]'(hw8lt 3 (by decide))).toBitVec.setWidth 64 <<< 24#64)) |||
            ((bs[w.toNat * 8 + 4]'(hw8lt 4 (by decide))).toBitVec.setWidth 64 <<< 32#64)) |||
            ((bs[w.toNat * 8 + 5]'(hw8lt 5 (by decide))).toBitVec.setWidth 64 <<< 40#64)) |||
            ((bs[w.toNat * 8 + 6]'(hw8lt 6 (by decide))).toBitVec.setWidth 64 <<< 48#64)) |||
            ((bs[w.toNat * 8 + 7]'(hw8lt 7 (by decide))).toBitVec.setWidth 64 <<< 56#64)) =
            sfPackWord64At bs (w.toNat * 8) := by
          have h0 : w.toNat * 8 < bs.length := by simpa using hw8lt 0 (by decide)
          unfold sfPackWord64At
          rw [mvBase_getD_eq_getElem h0,
            mvBase_getD_eq_getElem (hw8lt 1 (by decide)),
            mvBase_getD_eq_getElem (hw8lt 2 (by decide)),
            mvBase_getD_eq_getElem (hw8lt 3 (by decide)),
            mvBase_getD_eq_getElem (hw8lt 4 (by decide)),
            mvBase_getD_eq_getElem (hw8lt 5 (by decide)),
            mvBase_getD_eq_getElem (hw8lt 6 (by decide)),
            mvBase_getD_eq_getElem (hw8lt 7 (by decide))]
        have hm' : (bytes buf bs ⋆ array64 lp (xs.set w.toNat (sfPackWord64At bs (w.toNat * 8)))
            ⋆ Rl) (storeMem ml i64 (lp + w * 8#64) (sfPackWord64At bs (w.toNat * 8))) := by
          rw [mvBase_array64_set_split (by omega), ← hmul8]
          have hst2 := hst.2; fperm hst2
        clear hml hspA hldB
        sym => fsteps; ftactic =>
          refine ⟨(bs[w.toNat * 8]'(hw8lt 0 (by decide))).toBitVec, hld0, ?_⟩
          sym => fsteps; ftactic =>
          refine ⟨(bs[w.toNat * 8 + 1]'(hw8lt 1 (by decide))).toBitVec, hld1, ?_⟩
          sym => fsteps; ftactic =>
          refine ⟨(bs[w.toNat * 8 + 2]'(hw8lt 2 (by decide))).toBitVec, hld2, ?_⟩
          sym => fsteps; ftactic =>
          refine ⟨(bs[w.toNat * 8 + 3]'(hw8lt 3 (by decide))).toBitVec, hld3, ?_⟩
          sym => fsteps; ftactic =>
          refine ⟨(bs[w.toNat * 8 + 4]'(hw8lt 4 (by decide))).toBitVec, hld4, ?_⟩
          sym => fsteps; ftactic =>
          refine ⟨(bs[w.toNat * 8 + 5]'(hw8lt 5 (by decide))).toBitVec, hld5, ?_⟩
          sym => fsteps; ftactic =>
          refine ⟨(bs[w.toNat * 8 + 6]'(hw8lt 6 (by decide))).toBitVec, hld6, ?_⟩
          sym => fsteps; ftactic =>
          refine ⟨(bs[w.toNat * 8 + 7]'(hw8lt 7 (by decide))).toBitVec, hld7, ?_⟩
          sym => fsteps; ftactic =>
            refine ⟨hst.1, ?_⟩
            have hpref' : (xs.set w.toNat (sfPackWord64At bs (w.toNat * 8))).take (w + 1#64).toNat =
                (List.range (w + 1#64).toNat).map (fun j => sfPackWord64At bs (j * 8)) := by
              rw [hw1]
              apply List.ext_getElem (by simp; omega)
              intro j hj1 hj2
              simp only [List.getElem_take, List.getElem_map, List.getElem_range]
              by_cases hjw : j = w.toNat
              · subst hjw; rw [List.getElem_set_self (by simp [hxsLen]; omega)]
              · have hjlt : j < w.toNat := by simp at hj2; omega
                rw [List.getElem_set_ne (Ne.symm hjw)]
                have hg := congrArg (fun l => l[j]?) hxsPref
                simp only [List.getElem?_take_of_lt hjlt, List.getElem?_map,
                  List.getElem?_range hjlt, Option.map_some] at hg
                rw [List.getElem?_eq_getElem (by omega)] at hg
                exact Option.some.inj hg
            have hnext := ih (w + 1#64) _ (by rw [hw1]; omega)
              ⟨by rw [hw1]; omega, xs.set w.toNat (sfPackWord64At bs (w.toNat * 8)),
               by simp [hxsLen], hpref', hm'⟩
            have hwd' : ((((((((bs[w.toNat * 8]'(hw8lt 0 (by decide))).toBitVec.setWidth 64 |||
                ((bs[w.toNat * 8 + 1]'(hw8lt 1 (by decide))).toBitVec.setWidth 64 <<< 8)) |||
                ((bs[w.toNat * 8 + 2]'(hw8lt 2 (by decide))).toBitVec.setWidth 64 <<< 16)) |||
                ((bs[w.toNat * 8 + 3]'(hw8lt 3 (by decide))).toBitVec.setWidth 64 <<< 24)) |||
                ((bs[w.toNat * 8 + 4]'(hw8lt 4 (by decide))).toBitVec.setWidth 64 <<< 32)) |||
                ((bs[w.toNat * 8 + 5]'(hw8lt 5 (by decide))).toBitVec.setWidth 64 <<< 40)) |||
                ((bs[w.toNat * 8 + 6]'(hw8lt 6 (by decide))).toBitVec.setWidth 64 <<< 48)) |||
                ((bs[w.toNat * 8 + 7]'(hw8lt 7 (by decide))).toBitVec.setWidth 64 <<< 56)) =
                sfPackWord64At bs (w.toNat * 8) := hwd
            rw [hwd']; clear ih; sym => fsteps
      · have hultW : w.ult (len >>> 3#64) = false := by
          simp only [BitVec.ult, decide_eq_false_iff_not, hfwTn]; omega
        have hwEq : w.toNat = len.toNat / 8 := by omega
        rw [hwEq] at hxsPref; clear ih
        -- Tail-byte packing loop `b = 0 .. rem - 1`
        have hshRem : ((len &&& 7#64) <<< 3#64) = BitVec.ofNat 64 (len.toNat % 8 * 8) := by
          have h := mvBase_shl3_eq (x := len &&& 7#64) (by rw [hremTn]; omega)
          rwa [hremTn] at h
        have hshRemLt : ((len &&& 7#64) <<< 3#64).toNat < 64 := by
          rw [hshRem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hbaseT : ((len >>> 3#64) <<< 3#64) = BitVec.ofNat 64 (len.toNat / 8 * 8) := by
          have h := mvBase_shl3_eq (x := len >>> 3#64) (by rw [hfwTn]; omega)
          rwa [hfwTn] at h
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record_mem (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
            (fun s => (s.1, s.2, ())) (fun s => len.toNat % 8 - s.2.toNat)
            (fun s mt => mt = ml ∧ s.2.toNat ≤ len.toNat % 8 ∧
              s.1 = (List.range s.2.toNat).foldl (fun a k =>
                a ||| ((bs.getD (len.toNat / 8 * 8 + k) 0).toBitVec.setWidth 64 <<<
                  BitVec.ofNat 64 (k * 8)))
                (1#64 <<< BitVec.ofNat 64 (len.toNat % 8 * 8)))
            (fun _L hL => by
              dsimp only [wp, vals, Arg.val]
              have h1 : (1#64 : BitVec 64) <<< (((len &&& 7#64) <<< 3#64).toNat % 64) =
                  1#64 <<< BitVec.ofNat 64 (len.toNat % 8 * 8) := by
                rw [mvBase_shl_mod64 _ _ hshRemLt, hshRem]
              exact hL (1#64 <<< (((len &&& 7#64) <<< 3#64).toNat % 64), 0#64) ml
                ⟨rfl, Nat.zero_le _, by simpa using h1⟩)
            fun _L ⟨tail, b⟩ mt ⟨hmtEq, hble, htEq⟩ ihT => ?_
          subst hmtEq; dsimp only [Blocks.get] at hble htEq ⊢
          by_cases hblt : b.toNat < len.toNat % 8
          · have hultB : b.ult (len &&& 7#64) = true := by
              simp only [BitVec.ult, decide_eq_true_eq, hremTn]; exact hblt
            have hb1 : (b + 1#64).toNat = b.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hshB : (b <<< 3#64) = BitVec.ofNat 64 (b.toNat * 8) := mvBase_shl3_eq (by omega)
            have hshBLt : (b <<< 3#64).toNat < 64 := by
              rw [hshB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            have hldT : loadVal mt i8 (buf + (((len >>> 3#64) <<< 3#64) + b)) =
                some (bs[len.toNat / 8 * 8 + b.toNat]'(by omega)).toBitVec := by
              have h := mvBase_load_u8_bytes (i := len.toNat / 8 * 8 + b.toNat)
                (by omega) (by omega) (by fperm hml : (bytes buf bs ⋆ _) mt)
              rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hbaseT] at h
              exact h
            clear hml
            sym => fsteps; ftactic =>
              refine ⟨(bs[len.toNat / 8 * 8 + b.toNat]'(by omega)).toBitVec, hldT, ?_⟩
              have ht' : (tail ||| ((bs[len.toNat / 8 * 8 + b.toNat]'(by omega)).toBitVec.setWidth
                  64 <<< ((b <<< 3#64).toNat % 64))) =
                  (List.range (b + 1#64).toNat).foldl (fun a k =>
                    a ||| ((bs.getD (len.toNat / 8 * 8 + k) 0).toBitVec.setWidth 64 <<<
                      BitVec.ofNat 64 (k * 8)))
                    (1#64 <<< BitVec.ofNat 64 (len.toNat % 8 * 8)) := by
                rw [mvBase_shl_mod64 _ _ hshBLt, hb1, mvBase_range_foldl_succ, ← htEq, hshB,
                  mvBase_getD_eq_getElem (by omega)]
              have hnext := ihT
                (tail ||| ((bs[len.toNat / 8 * 8 + b.toNat]'(by omega)).toBitVec.setWidth 64 <<<
                  ((b <<< 3#64).toNat % 64)), b + 1#64) mt (by dsimp only; rw [hb1]; omega)
                ⟨rfl, by dsimp only; rw [hb1]; omega, ht'⟩
              clear ihT; sym => fsteps
          · have hultB : b.ult (len &&& 7#64) = false := by
              simp only [BitVec.ult, decide_eq_false_iff_not, hremTn]; omega
            have hbEq : b.toNat = len.toNat % 8 := by omega
            rw [hbEq] at htEq; clear ihT
            have hspT : (cell64 (lp + BitVec.ofNat 64 (len.toNat / 8 * 8))
                (xs[len.toNat / 8]'(by omega)) ⋆
                (array64 lp (xs.take (len.toNat / 8)) ⋆
                 array64 (lp + BitVec.ofNat 64 ((len.toNat / 8 + 1) * 8))
                   (xs.drop (len.toNat / 8 + 1)) ⋆
                 bytes buf bs ⋆ Rl)) mt := by
              have h := hml
              rw [mvBase_array64_split xs (len.toNat / 8) (by omega)] at h; fperm h
            have hmulF : (len >>> 3#64) * 8#64 = BitVec.ofNat 64 (len.toNat / 8 * 8) := by
              have h := bv64_mul_eq (len >>> 3#64) 8 (by decide) (by rw [hfwTn]; omega)
              rwa [hfwTn] at h
            have hst := store_cell64 tail hspT
            rw [← hmulF] at hst
            have hmFin : (bytes buf bs ⋆ array64 lp (sfPackLargeLimbs bs len.toNat) ⋆ Rl)
                (storeMem mt i64 (lp + (len >>> 3#64) * 8#64) tail) := by
              have hEqL : xs.set (len.toNat / 8) tail = sfPackLargeLimbs bs len.toNat := by
                dsimp only [sfPackLargeLimbs]
                rw [← htEq]
                apply List.ext_getElem (by simp [hxsLen])
                intro j hj1 hj2
                simp only [List.length_set, hxsLen] at hj1
                by_cases hjl : j < len.toNat / 8
                · rw [List.getElem_set_ne (by omega : len.toNat / 8 ≠ j),
                    List.getElem_append_left (by simp; omega)]
                  simp only [List.getElem_map, List.getElem_range]
                  have hg := congrArg (fun l => l[j]?) hxsPref
                  simp only [List.getElem?_take_of_lt hjl, List.getElem?_map,
                    List.getElem?_range hjl, Option.map_some] at hg
                  rw [List.getElem?_eq_getElem (by omega)] at hg
                  exact Option.some.inj hg
                · have hjeq : j = len.toNat / 8 := by omega
                  subst hjeq
                  rw [List.getElem_set_self (by omega), List.getElem_append_right (by simp)]
                  simp
              rw [← hEqL, mvBase_array64_set_split (by omega), ← hmulF]
              have hst2 := hst.2; fperm hst2
            clear hspT hml
            sym => fsteps; ftactic =>
              refine ⟨hst.1, ?_⟩
              exact wp_call_m hFin hFi (hkFin _ hmFin) fun _ _ hq => hq

/-- Complete all-branch CPS contract for `lk_sf_corevm_exec_cb(rt, prog_nat, inbuf_nat, scr_len,
out_rc_nat, out_buf_nat)` (`Decode.lean:830-930`, `0` mocks, exact LIFO 4-block cleanup on every
path!). -/
@[expose] def lkSfCoreVmExecCbSpec
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_sbLen : Spec [i64, i64] [i32]) (S_sbCopy : Spec [i64, i64, i64, i64] [i32])
    (S_valMod : Spec [i64, i64] [i64]) (S_loadLe : Spec [i64, i64, i64] [i64])
    (S_exec : Spec [i64, i64, i64, i64, i64, i64] [i64])
    (S_natU64 : Spec [i64, i64] [i64]) (S_natSb : Spec [i64, i64, i64] [i64])
    (S_dec : Spec [i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (rt, progNat, inbufNat, scrLen, outRc, outBuf, ()) m Q _ =>
    if rt = 0#64 ∨ outRc = 0#64 ∨ outBuf = 0#64 then Q (0#32, ()) m
    else if (16384#64 : BitVec 64).ult scrLen = true then Q (0#32, ()) m
    else lkCps S_mal (rt, 48#64, ()) (fun (hdrRaw, ()) m1 =>
      if hdrRaw = 0#64 then Q (0#32, ()) m1
      else ∃ (h0 h1 : BitVec 64) (Rh : Mem 64 → Prop),
        (cell64 hdrRaw h0 ⋆ cell64 (hdrRaw + 8#64) h1 ⋆ Rh) m1 ∧
        ∀ m2, (cell64 hdrRaw 0#64 ⋆ cell64 (hdrRaw + 8#64) 0#64 ⋆ Rh) m2 →
          lkCps S_sbLen (progNat, hdrRaw, ()) (fun (okP, ()) m3 =>
            if okP = 0#32 then
              lkCps S_free (rt, hdrRaw, ()) (fun () m4 => Q (0#32, ()) m4) m3
            else lkCps S_sbLen (inbufNat, hdrRaw + 8#64, ()) (fun (okI, ()) m4 =>
              if okI = 0#32 then
                lkCps S_free (rt, hdrRaw, ()) (fun () m5 => Q (0#32, ()) m5) m4
              else ∃ (plen ilen : BitVec 64) (Rp : Mem 64 → Prop),
                (cell64 hdrRaw plen ⋆ cell64 (hdrRaw + 8#64) ilen ⋆ Rp) m4 ∧
                if plen.ult 16#64 = true ∨ (16384#64 : BitVec 64).ult plen = true ∨
                    (4096#64 : BitVec 64).ult ilen = true then
                  lkCps S_free (rt, hdrRaw, ()) (fun () m5 => Q (0#32, ()) m5) m4
                else lkCps S_mal (rt, plen, ()) (fun (pbufRaw, ()) m5 =>
                  if pbufRaw = 0#64 then
                    lkCps S_free (rt, hdrRaw, ()) (fun () m6 => Q (0#32, ()) m6) m5
                  else
                    let iCap := if (0#64 : BitVec 64).ult ilen then ilen else 1#64
                    lkCps S_mal (rt, iCap, ()) (fun (ibufRaw, ()) m6 =>
                      if ibufRaw = 0#64 then
                        lkCps S_free (rt, pbufRaw, ()) (fun () m7 =>
                        lkCps S_free (rt, hdrRaw, ()) (fun () m8 => Q (0#32, ()) m8) m7) m6
                      else
                        let kFree3 (mF : Mem 64) : Prop :=
                          lkCps S_free (rt, ibufRaw, ()) (fun () mA =>
                          lkCps S_free (rt, pbufRaw, ()) (fun () mB =>
                          lkCps S_free (rt, hdrRaw, ()) (fun () mC => Q (0#32, ()) mC) mB) mA) mF
                        lkCps S_sbCopy (progNat, pbufRaw, plen, hdrRaw, ()) (fun (cpP, ()) m7 =>
                          if cpP = 0#32 then kFree3 m7
                          else lkCps S_sbCopy (inbufNat, ibufRaw, iCap, hdrRaw + 8#64, ())
                            (fun (cpI, ()) m8 =>
                            if cpI = 0#32 then kFree3 m8
                            else lkCps S_valMod (pbufRaw, plen, ()) (fun (vok, ()) m9 =>
                              if vok = 0#64 then kFree3 m9
                              else lkCps S_loadLe (pbufRaw, 8#64, 8#64, ()) (fun (w1, ()) m10 =>
                                let outLen := w1 &&& 0xFFFFFFFF#64
                                let maxD := w1 >>> 32#64
                                if (4096#64 : BitVec 64).ult outLen = true ∨
                                    (64#64 : BitVec 64).ult maxD = true then kFree3 m10
                                else
                                  let aLen := ilen + outLen + scrLen
                                  let aAl := ((aLen + 7#64) >>> 3#64) <<< 3#64
                                  let needW := 16#64 + aAl + 64#64 + (maxD + 1#64) * 2080#64
                                  lkCps S_mal (rt, needW, ()) (fun (wbufRaw, ()) m11 =>
                                    if wbufRaw = 0#64 then kFree3 m11
                                    else ∃ (c0 c1 c2 : BitVec 64) (Rc : Mem 64 → Prop),
                                      (cell64 (hdrRaw + 16#64) c0 ⋆
                                       cell64 (hdrRaw + 24#64) c1 ⋆
                                       cell64 (hdrRaw + 32#64) c2 ⋆ Rc) m11 ∧
                                      ∀ m12,
                                        (cell64 (hdrRaw + 16#64) scrLen ⋆
                                         cell64 (hdrRaw + 24#64) 1048576#64 ⋆
                                         cell64 (hdrRaw + 32#64) needW ⋆ Rc) m12 →
                                        lkCps S_exec
                                          (pbufRaw, plen, ibufRaw, ilen, wbufRaw,
                                            hdrRaw + 16#64, ())
                                          (fun (st, ()) m13 =>
                                            let kFree4 (ret : BitVec 32) (mF : Mem 64) : Prop :=
                                              lkCps S_free (rt, wbufRaw, ()) (fun () mA =>
                                              lkCps S_free (rt, ibufRaw, ()) (fun () mB =>
                                              lkCps S_free (rt, pbufRaw, ()) (fun () mC =>
                                              lkCps S_free (rt, hdrRaw, ())
                                                (fun () mD => Q (ret, ()) mD) mC) mB) mA) mF
                                            if st ≠ 0#64 then kFree4 0#32 m13
                                            else lkCps S_loadLe (wbufRaw, 0#64, 8#64, ())
                                              (fun (rcVal, ()) m14 =>
                                              lkCps S_loadLe (wbufRaw, 8#64, 8#64, ())
                                                (fun (resLen, ()) m15 =>
                                                if outLen.ult resLen = true then kFree4 0#32 m15
                                                else lkCps S_natU64 (rt, rcVal, ())
                                                  (fun (rcNat, ()) m16 =>
                                                  if rcNat = 0#64 then kFree4 0#32 m16
                                                  else lkCps S_natSb
                                                    (rt, wbufRaw + 16#64 + ilen, resLen, ())
                                                    (fun (bufNat, ()) m17 =>
                                                    if bufNat = 0#64 then
                                                      lkCps S_dec (rt, rcNat, ())
                                                        (fun _ m18 => kFree4 0#32 m18) m17
                                                    else ∃ (oR oB : BitVec 64) (Ro : Mem 64 → Prop),
                                                      (cell64 outRc oR ⋆ cell64 outBuf oB ⋆ Ro) m17
                                                      ∧ ∀ m18, (cell64 outRc rcNat ⋆
                                                          cell64 outBuf bufNat ⋆ Ro) m18 →
                                                          kFree4 1#32 m18) m16) m15) m14) m13)
                                          m12) m10) m9) m8) m7) m6) m5) m4) m3) m2) m

theorem lkSfCoreVmExecCbSpec_mono
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_sbLen : Spec [i64, i64] [i32]} {S_sbCopy : Spec [i64, i64, i64, i64] [i32]}
    {S_valMod : Spec [i64, i64] [i64]} {S_loadLe : Spec [i64, i64, i64] [i64]}
    {S_exec : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    {S_natU64 : Spec [i64, i64] [i64]} {S_natSb : Spec [i64, i64, i64] [i64]}
    {S_dec : Spec [i64, i64] [i32]}
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free) (hSl : SpecMono S_sbLen)
    (hSc : SpecMono S_sbCopy) (hVm : SpecMono S_valMod) (hLl : SpecMono S_loadLe)
    (hEx : SpecMono S_exec) (hNu : SpecMono S_natU64) (hNs : SpecMono S_natSb)
    (hDe : SpecMono S_dec) :
    SpecMono (lkSfCoreVmExecCbSpec S_mal S_free S_sbLen S_sbCopy S_valMod S_loadLe
      S_exec S_natU64 S_natSb S_dec) := by
  rintro ⟨rt, pn, inN, sL, oR, oB, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfCoreVmExecCbSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ oR = 0#64 ∨ oB = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢
  by_cases hs : (16384#64 : BitVec 64).ult sL = true
  · rw [ite_eq_left hs] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hs] at h ⊢
  refine hMa _ _ _ _ _ _ h fun ⟨hdr, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hh : hdr = 0#64; · rw [ite_eq_left hh] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hh] at h1 ⊢; rcases h1 with ⟨v0, v1, Rh, hmh, hk2⟩
  refine ⟨v0, v1, Rh, hmh, fun m2 hm2 => hSl _ _ _ _ _ _ (hk2 m2 hm2) fun ⟨okP, ⟨⟩⟩ m3 h3 => ?_⟩
  dsimp only at h3 ⊢
  by_cases hp : okP = 0#32
  · rw [ite_eq_left hp] at h3 ⊢; exact hFr _ _ _ _ _ _ h3 fun () m4 => hi _ m4
  rw [ite_eq_right hp] at h3 ⊢
  refine hSl _ _ _ _ _ _ h3 fun ⟨okI, ⟨⟩⟩ m4 h4 => ?_; dsimp only at h4 ⊢
  by_cases hI : okI = 0#32
  · rw [ite_eq_left hI] at h4 ⊢; exact hFr _ _ _ _ _ _ h4 fun () m5 => hi _ m5
  rw [ite_eq_right hI] at h4 ⊢; rcases h4 with ⟨plen, ilen, Rp, hmp, hbr⟩
  refine ⟨plen, ilen, Rp, hmp, ?_⟩
  by_cases hbd : plen.ult 16#64 = true ∨ (16384#64 : BitVec 64).ult plen = true ∨
      (4096#64 : BitVec 64).ult ilen = true
  · rw [ite_eq_left hbd] at hbr ⊢; exact hFr _ _ _ _ _ _ hbr fun () m5 => hi _ m5
  rw [ite_eq_right hbd] at hbr ⊢
  refine hMa _ _ _ _ _ _ hbr fun ⟨pb, ⟨⟩⟩ m5 h5 => ?_; dsimp only at h5 ⊢
  by_cases hpb : pb = 0#64
  · rw [ite_eq_left hpb] at h5 ⊢; exact hFr _ _ _ _ _ _ h5 fun () m6 => hi _ m6
  rw [ite_eq_right hpb] at h5 ⊢
  refine hMa _ _ _ _ _ _ h5 fun ⟨ib, ⟨⟩⟩ m6 h6 => ?_; dsimp only at h6 ⊢
  by_cases hib : ib = 0#64
  · rw [ite_eq_left hib] at h6 ⊢
    exact hFr _ _ _ _ _ _ h6 fun () _ h7 => hFr _ _ _ _ _ _ h7 fun () m8 => hi _ m8
  rw [ite_eq_right hib] at h6 ⊢
  have hF3 : ∀ mF, lkCps S_free (rt, ib, ()) (fun () mA => lkCps S_free (rt, pb, ()) (fun () mB =>
      lkCps S_free (rt, hdr, ()) (fun () mC => Q1 (0#32, ()) mC) mB) mA) mF →
      lkCps S_free (rt, ib, ()) (fun () mA => lkCps S_free (rt, pb, ()) (fun () mB =>
      lkCps S_free (rt, hdr, ()) (fun () mC => Q2 (0#32, ()) mC) mB) mA) mF := fun _ hf =>
    hFr _ _ _ _ _ _ hf fun () _ hA => hFr _ _ _ _ _ _ hA fun () _ hB =>
      hFr _ _ _ _ _ _ hB fun () mC => hi _ mC
  refine hSc _ _ _ _ _ _ h6 fun ⟨cpP, ⟨⟩⟩ m7 h7 => ?_; dsimp only at h7 ⊢
  by_cases hcP : cpP = 0#32; · rw [ite_eq_left hcP] at h7 ⊢; exact hF3 m7 h7
  rw [ite_eq_right hcP] at h7 ⊢
  refine hSc _ _ _ _ _ _ h7 fun ⟨cpI, ⟨⟩⟩ m8 h8 => ?_; dsimp only at h8 ⊢
  by_cases hcI : cpI = 0#32; · rw [ite_eq_left hcI] at h8 ⊢; exact hF3 m8 h8
  rw [ite_eq_right hcI] at h8 ⊢
  refine hVm _ _ _ _ _ _ h8 fun ⟨vok, ⟨⟩⟩ m9 h9 => ?_; dsimp only at h9 ⊢
  by_cases hv : vok = 0#64; · rw [ite_eq_left hv] at h9 ⊢; exact hF3 m9 h9
  rw [ite_eq_right hv] at h9 ⊢
  refine hLl _ _ _ _ _ _ h9 fun ⟨w1, ⟨⟩⟩ m10 h10 => ?_; dsimp only at h10 ⊢
  by_cases hod : (4096#64 : BitVec 64).ult (w1 &&& 0xFFFFFFFF#64) = true ∨
      (64#64 : BitVec 64).ult (w1 >>> 32#64) = true
  · rw [ite_eq_left hod] at h10 ⊢; exact hF3 m10 h10
  rw [ite_eq_right hod] at h10 ⊢
  refine hMa _ _ _ _ _ _ h10 fun ⟨wb, ⟨⟩⟩ m11 h11 => ?_; dsimp only at h11 ⊢
  by_cases hwb : wb = 0#64; · rw [ite_eq_left hwb] at h11 ⊢; exact hF3 m11 h11
  rw [ite_eq_right hwb] at h11 ⊢; rcases h11 with ⟨c0, c1, c2, Rc, hmc, hk12⟩
  refine ⟨c0, c1, c2, Rc, hmc, fun m12 hm12 =>
    hEx _ _ _ _ _ _ (hk12 m12 hm12) fun ⟨st, ⟨⟩⟩ m13 h13 => ?_⟩
  have hF4 : ∀ ret mF, lkCps S_free (rt, wb, ()) (fun () mA => lkCps S_free (rt, ib, ())
      (fun () mB => lkCps S_free (rt, pb, ()) (fun () mC =>
      lkCps S_free (rt, hdr, ()) (fun () mD => Q1 (ret, ()) mD) mC) mB) mA) mF →
      lkCps S_free (rt, wb, ()) (fun () mA => lkCps S_free (rt, ib, ())
      (fun () mB => lkCps S_free (rt, pb, ()) (fun () mC =>
      lkCps S_free (rt, hdr, ()) (fun () mD => Q2 (ret, ()) mD) mC) mB) mA) mF := fun _ _ hf =>
    hFr _ _ _ _ _ _ hf fun () _ hA => hFr _ _ _ _ _ _ hA fun () _ hB =>
      hFr _ _ _ _ _ _ hB fun () _ hC => hFr _ _ _ _ _ _ hC fun () mD => hi _ mD
  dsimp only at h13 ⊢
  by_cases hst : st ≠ 0#64; · rw [ite_eq_left hst] at h13 ⊢; exact hF4 0#32 m13 h13
  rw [ite_eq_right hst] at h13 ⊢
  refine hLl _ _ _ _ _ _ h13 fun ⟨rcV, ⟨⟩⟩ _ h14 =>
    hLl _ _ _ _ _ _ h14 fun ⟨rL, ⟨⟩⟩ m15 h15 => ?_; dsimp only at h15 ⊢
  by_cases hrl : (w1 &&& 0xFFFFFFFF#64).ult rL = true
  · rw [ite_eq_left hrl] at h15 ⊢; exact hF4 0#32 m15 h15
  rw [ite_eq_right hrl] at h15 ⊢
  refine hNu _ _ _ _ _ _ h15 fun ⟨rcN, ⟨⟩⟩ m16 h16 => ?_; dsimp only at h16 ⊢
  by_cases hrcN : rcN = 0#64; · rw [ite_eq_left hrcN] at h16 ⊢; exact hF4 0#32 m16 h16
  rw [ite_eq_right hrcN] at h16 ⊢
  refine hNs _ _ _ _ _ _ h16 fun ⟨bN, ⟨⟩⟩ m17 h17 => ?_; dsimp only at h17 ⊢
  by_cases hbN : bN = 0#64
  · rw [ite_eq_left hbN] at h17 ⊢; exact hDe _ _ _ _ _ _ h17 fun _ m18 => hF4 0#32 m18
  rw [ite_eq_right hbN] at h17 ⊢; rcases h17 with ⟨o0, o1, Ro, hmo, hk18⟩
  exact ⟨o0, o1, Ro, hmo, fun m18 hm18 => hF4 1#32 m18 (hk18 m18 hm18)⟩

private theorem mvBase_cmp_eq_t {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (heq : a.val = b.val) (h : wp Γ Q X e₁ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.fst) e₁ e₂) m :=
  FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ => h,
    fun hf => absurd heq (beq_eq_false_iff_ne.mp (by simpa [Arg.val] using hf))⟩

private theorem mvBase_cmp_eq_f {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hne : a.val ≠ b.val) (h : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.fst) e₁ e₂) m :=
  FC.Head.head_wp_cmp_eq rfl rfl
    ⟨fun ht => absurd (beq_iff_eq.mp (by simpa [Arg.val] using ht)) hne, fun _ => h⟩

private theorem mvBase_cmp_ne_t {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hne : a.val ≠ b.val) (h : wp Γ Q X e₁ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.fst) e₁ e₂) m :=
  FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => h,
    fun hf => absurd (by simpa [Arg.val] using hf) hne⟩

private theorem mvBase_cmp_ne_f {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (heq : a.val = b.val) (h : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.fst) e₁ e₂) m :=
  FC.Head.head_wp_cmp_ne rfl rfl
    ⟨fun ht => absurd heq (bne_iff_ne.mp (by simpa [Arg.val] using ht)), fun _ => h⟩

private theorem mvBase_cmp_ult_t {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (ht : a.val.ult b.val = true) (h : wp Γ Q X e₁ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.fst) e₁ e₂) m :=
  FC.Head.head_wp_cmp_ult rfl rfl ⟨fun _ => h,
    fun hf => by change a.val.ult b.val = false at hf; rw [ht] at hf; cases hf⟩

private theorem mvBase_cmp_ult_f {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hf : ¬ a.val.ult b.val = true) (h : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.fst) e₁ e₂) m :=
  FC.Head.head_wp_cmp_ult rfl rfl ⟨fun ht => absurd (by exact ht) hf, fun _ => h⟩

private theorem mvBase_cmp_ugt_t {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (ht : b.val.ult a.val = true) (h : wp Γ Q X e₁ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.fst) e₁ e₂) m :=
  FC.Head.head_wp_cmp_ugt rfl rfl ⟨fun _ => h,
    fun hf => by change b.val.ult a.val = false at hf; rw [ht] at hf; cases hf⟩

private theorem mvBase_cmp_ugt_f {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hf : ¬ b.val.ult a.val = true) (h : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.fst) e₁ e₂) m :=
  FC.Head.head_wp_cmp_ugt rfl rfl ⟨fun ht => absurd (by exact ht) hf, fun _ => h⟩

private theorem mvBase_cmp_ule_t {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (ht : a.val.ule b.val = true) (h : wp Γ Q X e₁ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.fst) e₁ e₂) m :=
  FC.Head.head_wp_cmp_ule rfl rfl ⟨fun _ => h,
    fun hf => by change a.val.ule b.val = false at hf; rw [ht] at hf; cases hf⟩

private theorem mvBase_cmp_ule_f {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hf : ¬ a.val.ule b.val = true) (h : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.fst) e₁ e₂) m :=
  FC.Head.head_wp_cmp_ule rfl rfl ⟨fun ht => absurd (by exact ht) hf, fun _ => h⟩

/-- **Real Compiled FrameCalc V2.10 WP for `lk_sf_corevm_exec_cb`** (`Decode.lean:830-930`,
`0` mocks, ALL paths incl. 4 OOM rollbacks and LIFO 4-block `c0_mheap_free` teardown). -/
theorem lk_sf_corevm_exec_cb_wp (Γ : Env)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_sbLen : Spec [i64, i64] [i32]} {S_sbCopy : Spec [i64, i64, i64, i64] [i32]}
    {S_valMod : Spec [i64, i64] [i64]} {S_loadLe : Spec [i64, i64, i64] [i64]}
    {S_exec : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    {S_natU64 : Spec [i64, i64] [i64]} {S_natSb : Spec [i64, i64, i64] [i64]}
    {S_dec : Spec [i64, i64] [i32]}
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free) (hSl : SpecMono S_sbLen)
    (hSc : SpecMono S_sbCopy) (hVm : SpecMono S_valMod) (hLl : SpecMono S_loadLe)
    (hEx : SpecMono S_exec) (hNu : SpecMono S_natU64) (hNs : SpecMono S_natSb)
    (hDe : SpecMono S_dec)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hSbLen : Γ.Has "lk_ro_sized_bytes_len" S_sbLen)
    (hSbCopy : Γ.Has "lk_ro_sized_bytes_copy" S_sbCopy)
    (hValMod : Γ.Has "lqb0_validate_mod" S_valMod) (hLoadLe : Γ.Has "lqb0_load_le" S_loadLe)
    (hExec : Γ.Has "lqb0_exec" S_exec) (hNatU64 : Γ.Has "lk_nat_from_u64" S_natU64)
    (hNatSb : Γ.Has "lk_sf_nat_from_sized_bytes" S_natSb) (hDec : Γ.Has "lk_dec" S_dec) :
    ∀ xs m Q X,
      lkSfCoreVmExecCbSpec S_mal S_free S_sbLen S_sbCopy S_valMod S_loadLe S_exec S_natU64 S_natSb
        S_dec xs m Q X →
      Func.wp Γ lk_sf_corevm_exec_cb.body xs m Q X := by
  dsimp [lk_sf_corevm_exec_cb]; rintro ⟨rt, pN, iN, sL, oR, oB, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_corevm_exec_cb_body; dsimp only [lkSfCoreVmExecCbSpec] at h
  by_cases h0 : rt = 0#64 ∨ oR = 0#64 ∨ oB = 0#64
  · rw [ite_eq_left h0] at h
    by_cases h1 : rt = 0#64; · exact mvBase_cmp_eq_t h1 h
    refine mvBase_cmp_eq_f h1 ?_
    by_cases h2 : oR = 0#64; · exact mvBase_cmp_eq_t h2 h
    refine mvBase_cmp_eq_f h2 ?_
    exact mvBase_cmp_eq_t ((h0.resolve_left h1).resolve_left h2) h
  rw [ite_eq_right h0] at h
  have ⟨hrt0, h0b⟩ := not_or.mp h0; have ⟨hoR0, hoB0⟩ := not_or.mp h0b; clear h0 h0b
  refine mvBase_cmp_eq_f hrt0 (mvBase_cmp_eq_f hoR0 (mvBase_cmp_eq_f hoB0 ?_))
  by_cases hs : (16384#64 : BitVec 64).ult sL = true
  · rw [ite_eq_left hs] at h; exact mvBase_cmp_ugt_t hs h
  rw [ite_eq_right hs] at h; refine mvBase_cmp_ugt_f hs ?_; clear hs
  refine wp_call_m hMal hMa h fun ⟨hdr, ⟨⟩⟩ m1 h1 => ?_; clear h; dsimp only at h1 ⊢
  by_cases hhd : hdr = 0#64; · rw [ite_eq_left hhd] at h1; exact mvBase_cmp_eq_t hhd h1
  rw [ite_eq_right hhd] at h1; refine mvBase_cmp_eq_f hhd ?_; rcases h1 with ⟨v0, v1, Rh, hmh, hk2⟩
  have hs0 := store_cell64 0#64 (by fperm hmh : (cell64 hdr v0 ⋆ (cell64 (hdr + 8#64) v1 ⋆ Rh)) m1)
  have hs1 := store_cell64 0#64
    (by fperm hs0.2 : (cell64 (hdr + 8#64) v1 ⋆ (cell64 hdr 0#64 ⋆ Rh)) _)
  refine ⟨hs0.1, FC.Head.head_wp_add rfl rfl ⟨hs1.1, ?_⟩⟩
  have h2 := hk2 (storeMem (storeMem m1 i64 hdr 0#64) i64 (hdr + 8#64) 0#64) (by fperm hs1.2)
  clear hmh hs0 hs1 hk2
  rintro ⟨J1, ⟨⟩⟩ ⟨hJ1, _⟩; dsimp only [Blocks.get] at hJ1
  have hFree1 : ∀ mF, @lkCps [i64, i64] [] S_free (rt, hdr, PUnit.unit)
      (fun _ mA => Q (0#32, PUnit.unit) mA) mF → J1 PUnit.unit mF :=
    fun mF hf => hJ1 PUnit.unit mF (wp_call_m hFree hFr hf fun _ _ hq => hq)
  clear hJ1
  refine wp_call_m hSbLen hSl h2 fun ⟨okP, ⟨⟩⟩ m3 h3 => ?_; clear h2; dsimp only at h3 ⊢
  by_cases hp : okP = 0#32; · rw [ite_eq_left hp] at h3; exact mvBase_cmp_eq_t hp (hFree1 m3 h3)
  rw [ite_eq_right hp] at h3; refine mvBase_cmp_eq_f hp ?_
  refine FC.Head.head_wp_add rfl rfl (wp_call_m hSbLen hSl h3 fun ⟨okI, ⟨⟩⟩ m4 h4 => ?_)
  clear h3 hSbLen hSl; dsimp only at h4 ⊢
  by_cases hI : okI = 0#32; · rw [ite_eq_left hI] at h4; exact mvBase_cmp_eq_t hI (hFree1 m4 h4)
  rw [ite_eq_right hI] at h4; refine mvBase_cmp_eq_f hI ?_; clear hFree1
  rcases h4 with ⟨plen, ilen, Rp, hmp, hbr⟩
  have hldP : loadVal m4 i64 hdr = some plen :=
    loadVal_cell64 (by fperm hmp : (cell64 hdr plen ⋆ (cell64 (hdr + 8#64) ilen ⋆ Rp)) m4)
  have hldI : loadVal m4 i64 (hdr + 8#64) = some ilen :=
    loadVal_cell64 (by fperm hmp : (cell64 (hdr + 8#64) ilen ⋆ (cell64 hdr plen ⋆ Rp)) m4)
  clear hmp
  refine FC.Head.head_wp_load rfl hldP (FC.Head.head_wp_add rfl rfl
    (FC.Head.head_wp_load rfl hldI ?_))
  rintro ⟨J2, ⟨⟩⟩ ⟨hJ2, _⟩; dsimp only [Blocks.get] at hJ2
  by_cases hbd : plen.ult 16#64 = true ∨ (16384#64 : BitVec 64).ult plen = true ∨
      (4096#64 : BitVec 64).ult ilen = true
  · rw [ite_eq_left hbd] at hbr
    have hgo2 : J2 PUnit.unit m4 :=
      hJ2 PUnit.unit m4 (wp_call_m hFree hFr hbr fun _ _ hq => hq)
    clear hJ2 hbr
    by_cases hb1 : plen.ult 16#64 = true; · exact mvBase_cmp_ult_t hb1 hgo2
    refine mvBase_cmp_ult_f hb1 ?_
    by_cases hb2 : (16384#64 : BitVec 64).ult plen = true; · exact mvBase_cmp_ugt_t hb2 hgo2
    refine mvBase_cmp_ugt_f hb2 ?_
    exact mvBase_cmp_ugt_t ((hbd.resolve_left hb1).resolve_left hb2) hgo2
  rw [ite_eq_right hbd] at hbr
  have ⟨hb1, hbd2⟩ := not_or.mp hbd; have ⟨hb2, hb3⟩ := not_or.mp hbd2; clear hbd hbd2 hJ2
  refine mvBase_cmp_ult_f hb1 (mvBase_cmp_ugt_f hb2 (mvBase_cmp_ugt_f hb3 ?_))
  refine wp_call_m hMal hMa hbr fun ⟨pb, ⟨⟩⟩ m5 h5 => ?_; clear hbr; dsimp only at h5 ⊢
  by_cases hpb : pb = 0#64
  · rw [ite_eq_left hpb] at h5; exact mvBase_cmp_eq_t hpb (wp_call_m hFree hFr h5 fun _ _ hq => hq)
  rw [ite_eq_right hpb] at h5; refine mvBase_cmp_eq_f hpb ?_
  let iCap : BitVec 64 := if (0#64 : BitVec 64).ult ilen then ilen else 1#64
  rintro ⟨Jcap, ⟨⟩⟩ ⟨hJcap, _⟩; dsimp only [Blocks.get] at hJcap
  have hDoCap : Jcap (iCap, PUnit.unit) m5 := by
    apply hJcap
    refine wp_call_m hMal hMa h5 fun ⟨ib, ⟨⟩⟩ m6 h6 => ?_; clear h5; dsimp only at h6 ⊢
    by_cases hib : ib = 0#64
    · rw [ite_eq_left hib] at h6
      exact mvBase_cmp_eq_t hib
        (wp_call_m hFree hFr h6 fun _ _ h7 => wp_call_m hFree hFr h7 fun _ _ hq => hq)
    rw [ite_eq_right hib] at h6; refine mvBase_cmp_eq_f hib ?_
    rintro ⟨J3, ⟨⟩⟩ ⟨hJ3, _⟩; dsimp only [Blocks.get] at hJ3
    have hFree3 : ∀ mF, @lkCps [i64, i64] [] S_free (rt, ib, PUnit.unit) (fun _ mA =>
        @lkCps [i64, i64] [] S_free (rt, pb, PUnit.unit) (fun _ mB =>
          @lkCps [i64, i64] [] S_free (rt, hdr, PUnit.unit)
            (fun _ mC => Q (0#32, PUnit.unit) mC) mB) mA) mF →
        J3 PUnit.unit mF := fun mF hf =>
      hJ3 PUnit.unit mF (wp_call_m hFree hFr hf fun _ _ hA => wp_call_m hFree hFr hA fun _ _ hB =>
        wp_call_m hFree hFr hB fun _ _ hq => hq)
    clear hJ3
    refine wp_call_m hSbCopy hSc h6 fun ⟨cpP, ⟨⟩⟩ m7 h7 => ?_; clear h6; dsimp only at h7 ⊢
    by_cases hcP : cpP = 0#32
    · rw [ite_eq_left hcP] at h7; exact mvBase_cmp_eq_t hcP (hFree3 m7 h7)
    rw [ite_eq_right hcP] at h7; refine mvBase_cmp_eq_f hcP ?_
    rintro ⟨Jcap2, ⟨⟩⟩ ⟨hJcap2, _⟩; dsimp only [Blocks.get] at hJcap2
    have hDoCap2 : Jcap2 (iCap, PUnit.unit) m7 := by
      apply hJcap2
      refine FC.Head.head_wp_add rfl rfl (wp_call_m hSbCopy hSc h7 fun ⟨cpI, ⟨⟩⟩ m8 h8 => ?_)
      clear h7 hSbCopy hSc; dsimp only at h8 ⊢
      by_cases hcI : cpI = 0#32
      · rw [ite_eq_left hcI] at h8; exact mvBase_cmp_eq_t hcI (hFree3 m8 h8)
      rw [ite_eq_right hcI] at h8; refine mvBase_cmp_eq_f hcI ?_; clear hFree3
      refine wp_call_m hValMod hVm h8 fun ⟨vok, ⟨⟩⟩ m9 h9 => ?_
      clear h8 hValMod hVm; dsimp only at h9 ⊢
      by_cases hv : vok = 0#64
      · rw [ite_eq_left hv] at h9
        exact mvBase_cmp_eq_t hv (wp_call_m hFree hFr h9 fun _ _ hA =>
          wp_call_m hFree hFr hA fun _ _ hB => wp_call_m hFree hFr hB fun _ _ hq => hq)
      rw [ite_eq_right hv] at h9; refine mvBase_cmp_eq_f hv ?_
      refine wp_call_m hLoadLe hLl h9 fun ⟨w1, ⟨⟩⟩ m10 h10 => ?_; clear h9; dsimp only at h10 ⊢
      refine FC.Head.head_wp_and rfl rfl (FC.Head.head_wp_lshr rfl rfl ?_)
      dsimp only [Arg.val]; rw [show BitVec.toNat (32 : BitVec 64) % 64 = 32 from rfl]
      rintro ⟨J4, ⟨⟩⟩ ⟨hJ4, _⟩; dsimp only [Blocks.get] at hJ4
      by_cases hod : (4096#64 : BitVec 64).ult (w1 &&& 0xFFFFFFFF#64) = true ∨
          (64#64 : BitVec 64).ult (w1 >>> 32#64) = true
      · rw [ite_eq_left hod] at h10
        have hgo4 : J4 PUnit.unit m10 :=
          hJ4 PUnit.unit m10 (wp_call_m hFree hFr h10 fun _ _ hA =>
            wp_call_m hFree hFr hA fun _ _ hB => wp_call_m hFree hFr hB fun _ _ hq => hq)
        clear hJ4 h10
        by_cases ho1 : (4096#64 : BitVec 64).ult (w1 &&& 0xFFFFFFFF#64) = true
        · exact mvBase_cmp_ugt_t ho1 hgo4
        exact mvBase_cmp_ugt_f ho1 (mvBase_cmp_ugt_t (hod.resolve_left ho1) hgo4)
      rw [ite_eq_right hod] at h10
      have ⟨ho1, ho2⟩ := not_or.mp hod; clear hod hJ4
      refine mvBase_cmp_ugt_f ho1 (mvBase_cmp_ugt_f ho2 ?_)
      refine FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_add rfl rfl
        (FC.Head.head_wp_lshr rfl rfl (FC.Head.head_wp_shl rfl rfl
        (FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_add rfl rfl
        (FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl
        (FC.Head.head_wp_add rfl rfl ?_)))))))))
      dsimp only [Arg.val]; rw [show BitVec.toNat (3 : BitVec 64) % 64 = 3 from rfl]
      refine wp_call_m hMal hMa h10 fun ⟨wb, ⟨⟩⟩ m11 h11 => ?_
      clear h10 hMal hMa; dsimp only at h11 ⊢
      by_cases hwb : wb = 0#64
      · rw [ite_eq_left hwb] at h11
        exact mvBase_cmp_eq_t hwb (wp_call_m hFree hFr h11 fun _ _ hA =>
          wp_call_m hFree hFr hA fun _ _ hB => wp_call_m hFree hFr hB fun _ _ hq => hq)
      rw [ite_eq_right hwb] at h11; refine mvBase_cmp_eq_f hwb ?_
      rcases h11 with ⟨c0, c1, c2, Rc, hmc, hk12⟩
      have hsc0 := store_cell64 sL (by fperm hmc :
        (cell64 (hdr + 16#64) c0 ⋆ (cell64 (hdr + 24#64) c1 ⋆ cell64 (hdr + 32#64) c2 ⋆ Rc)) m11)
      have hsc1 := store_cell64 1048576#64 (by fperm hsc0.2 :
        (cell64 (hdr + 24#64) c1 ⋆ (cell64 (hdr + 16#64) sL ⋆ cell64 (hdr + 32#64) c2 ⋆ Rc)) _)
      have hsc2 := store_cell64 (16#64 + ((ilen + (w1 &&& 0xFFFFFFFF#64) + sL + 7#64) >>> 3#64 <<<
        3#64) + 64#64 + (w1 >>> 32#64 + 1#64) * 2080#64) (by fperm hsc1.2 :
        (cell64 (hdr + 32#64) c2 ⋆ (cell64 (hdr + 16#64) sL ⋆
          cell64 (hdr + 24#64) 1048576#64 ⋆ Rc)) _)
      refine FC.Head.head_wp_add rfl rfl ⟨hsc0.1,
        FC.Head.head_wp_add rfl rfl ⟨hsc1.1,
        FC.Head.head_wp_add rfl rfl ⟨hsc2.1,
        FC.Head.head_wp_add rfl rfl ?_⟩⟩⟩
      have h12 := hk12 _ (by fperm hsc2.2 :
        (cell64 (hdr + 16#64) sL ⋆ cell64 (hdr + 24#64) 1048576#64 ⋆
         cell64 (hdr + 32#64) (16#64 + ((ilen + (w1 &&& 0xFFFFFFFF#64) + sL + 7#64) >>> 3#64 <<<
           3#64) + 64#64 + (w1 >>> 32#64 + 1#64) * 2080#64) ⋆ Rc) _)
      clear hmc hsc0 hsc1 hsc2 hk12
      refine wp_call_m hExec hEx h12 fun ⟨st, ⟨⟩⟩ m13 h13 => ?_
      clear h12 hExec hEx; dsimp only at h13 ⊢
      rintro ⟨Jfin, ⟨⟩⟩ ⟨hJfin, _⟩; dsimp only [Blocks.get] at hJfin
      have hDoFin : ∀ (ret : BitVec 32) (mF : Mem 64),
          @lkCps [i64, i64] [] S_free (rt, wb, PUnit.unit) (fun _ mA =>
            @lkCps [i64, i64] [] S_free (rt, ib, PUnit.unit) (fun _ mB =>
              @lkCps [i64, i64] [] S_free (rt, pb, PUnit.unit) (fun _ mC =>
                @lkCps [i64, i64] [] S_free (rt, hdr, PUnit.unit)
                  (fun _ mD => Q (ret, PUnit.unit) mD) mC) mB) mA) mF →
          Jfin (ret, PUnit.unit) mF := fun ret mF hf =>
        hJfin (ret, PUnit.unit) mF (wp_call_m hFree hFr hf fun _ _ hA =>
          wp_call_m hFree hFr hA fun _ _ hB => wp_call_m hFree hFr hB fun _ _ hC =>
          wp_call_m hFree hFr hC fun _ _ hq => hq)
      clear hJfin
      by_cases hst : st ≠ 0#64
      · rw [ite_eq_left hst] at h13; exact mvBase_cmp_eq_f hst (hDoFin 0#32 m13 h13)
      rw [ite_eq_right hst] at h13
      have hst0 : st = 0#64 := Classical.not_not.mp hst
      refine mvBase_cmp_eq_t hst0 ?_; clear hst hst0
      refine wp_call_m hLoadLe hLl h13 fun ⟨rcV, ⟨⟩⟩ m14 h14 => ?_; clear h13
      refine wp_call_m hLoadLe hLl h14 fun ⟨rL, ⟨⟩⟩ m15 h15 => ?_
      clear h14 hLoadLe hLl; dsimp only at h15 ⊢
      rintro ⟨Jfin1, ⟨⟩⟩ ⟨hJfin1, _⟩; dsimp only [Blocks.get] at hJfin1
      have hDoFin1 : ∀ ret mF, Jfin (ret, PUnit.unit) mF → Jfin1 (ret, PUnit.unit) mF :=
        fun ret mF h => hJfin1 (ret, PUnit.unit) mF h
      clear hJfin1
      by_cases hrl : (w1 &&& 0xFFFFFFFF#64).ult rL = true
      · rw [ite_eq_left hrl] at h15
        have huleF : ¬ rL.ule (w1 &&& 0xFFFFFFFF#64) = true := by
          simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at hrl ⊢; omega
        exact mvBase_cmp_ule_f (by simpa [Arg.val] using huleF)
          (hDoFin1 0#32 m15 (hDoFin 0#32 m15 h15))
      rw [ite_eq_right hrl] at h15
      have huleT : rL.ule (w1 &&& 0xFFFFFFFF#64) = true := by
        simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at hrl ⊢; omega
      refine mvBase_cmp_ule_t (by simpa [Arg.val] using huleT) ?_; clear hrl huleT
      refine wp_call_m hNatU64 hNu h15 fun ⟨rcN, ⟨⟩⟩ m16 h16 => ?_
      clear h15 hNatU64 hNu; dsimp only at h16 ⊢
      rintro ⟨Jfin2, ⟨⟩⟩ ⟨hJfin2, _⟩; dsimp only [Blocks.get] at hJfin2
      have hDoFin2 : ∀ ret mF, Jfin (ret, PUnit.unit) mF → Jfin2 (ret, PUnit.unit) mF :=
        fun ret mF h => hJfin2 (ret, PUnit.unit) mF (hDoFin1 ret mF h)
      clear hJfin2
      by_cases hrcN : rcN = 0#64
      · rw [ite_eq_left hrcN] at h16
        exact mvBase_cmp_ne_f hrcN (hDoFin2 0#32 m16 (hDoFin 0#32 m16 h16))
      rw [ite_eq_right hrcN] at h16; refine mvBase_cmp_ne_t hrcN ?_
      refine FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_add rfl rfl
        (wp_call_m hNatSb hNs h16 fun ⟨bN, ⟨⟩⟩ m17 h17 => ?_))
      clear h16 hNatSb hNs; dsimp only at h17 ⊢
      rintro ⟨Jfin3, ⟨⟩⟩ ⟨hJfin3, _⟩; dsimp only [Blocks.get] at hJfin3
      have hDoFin3 : ∀ ret mF, Jfin (ret, PUnit.unit) mF → Jfin3 (ret, PUnit.unit) mF :=
        fun ret mF h => hJfin3 (ret, PUnit.unit) mF (hDoFin2 ret mF h)
      clear hJfin3
      by_cases hbN : bN = 0#64
      · rw [ite_eq_left hbN] at h17
        exact mvBase_cmp_ne_f hbN
          (wp_call_m hDec hDe h17 fun _ m18 h18 => hDoFin3 0#32 m18 (hDoFin 0#32 m18 h18))
      rw [ite_eq_right hbN] at h17; refine mvBase_cmp_ne_t hbN ?_
      rcases h17 with ⟨o0, o1, Ro, hmo, hk18⟩
      have hso0 := store_cell64 rcN (by fperm hmo : (cell64 oR o0 ⋆ (cell64 oB o1 ⋆ Ro)) m17)
      have hso1 := store_cell64 bN (by fperm hso0.2 : (cell64 oB o1 ⋆ (cell64 oR rcN ⋆ Ro)) _)
      refine ⟨hso0.1, ⟨hso1.1, ?_⟩⟩
      dsimp only [Arg.val]
      exact hDoFin3 1#32 _ (hDoFin 1#32 _
        (hk18 _ (by fperm hso1.2 : (cell64 oR rcN ⋆ cell64 oB bN ⋆ Ro) _)))
    clear hJcap2 h7
    by_cases hil2 : (0#64 : BitVec 64).ult ilen = true
    · exact mvBase_cmp_ugt_t hil2
        (by have hiE : iCap = ilen := ite_eq_left hil2; rwa [hiE] at hDoCap2)
    · exact mvBase_cmp_ugt_f hil2
        (by have hiE : iCap = 1#64 := ite_eq_right hil2; rwa [hiE] at hDoCap2)
  clear hJcap h5
  by_cases hil : (0#64 : BitVec 64).ult ilen = true
  · exact mvBase_cmp_ugt_t hil (by have hiE : iCap = ilen := ite_eq_left hil; rwa [hiE] at hDoCap)
  · exact mvBase_cmp_ugt_f hil (by have hiE : iCap = 1#64 := ite_eq_right hil; rwa [hiE] at hDoCap)

/-! ## 3. Zero-Mock `sfCanonΓL1` Lifters & Total Safety of `lk_sf_corevm_exec_cb` -/

attribute [local irreducible] sfCanonΓL1 sfCanonΓplain sfNativeBinPlainΓ

private theorem mvBase_sublist_filter (p : Fn → Bool) {l₁ l₂ : List Fn}
    (h : l₂.filter p = l₁) : List.Sublist l₁ l₂ := h ▸ List.filter_sublist

private theorem mvBase_rtCoreEnv_sub {c wp dec : List Fn}
    (hC : List.Sublist c lkCoreFullMod.fns) (hW : List.Sublist wp lkWpHookMod.fns)
    (hD : List.Sublist dec lkSfDecodeLayer1_fns) :
    List.Sublist (c ++ wp ++ dec) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have h1 := ((hC.append (List.nil_sublist Env.Decl.lkDecl_fns)).append
    (List.nil_sublist lkSfEnvLocalCore_fns)).append (List.nil_sublist lkSfEnvLocalRt_fns)
  have h2 := ((((h1.append (List.nil_sublist Env.Std3CleanCacheC0.lkStd3CleanCache_fns)).append
    (List.nil_sublist Env.WhnfCore.lkWhnfCore_fns)).append
    (List.nil_sublist Env.C0pp1Prelude.lkC0pp1Util_fns)).append
    (List.nil_sublist Runtime.RbMap.lkRbMap_fns)).append (List.nil_sublist lkSfBufferCore_fns)
  have h3 := ((((h2.append (List.nil_sublist Core.ExprMap.lkExprMap_fns)).append
    (List.nil_sublist TypeChecker.LocalCtx.lkLocalCtx_fns)).append
    (List.nil_sublist Env.Quot.lkQuot_fns)).append hW).append hD
  simpa only [List.append_nil, List.nil_append, List.append_assoc] using h3

private theorem mvBase_mpzBridge_sub_core : List.Sublist lkMpzBridgeMod.fns lkCoreFullMod.fns := by
  dsimp only [lkCoreFullMod, Core.ExprEq.lkExprEqMod, Core.Expr.lkExprMod,
    Core.Level.lkLevelMod, Core.Name.lkNameMod]
  exact List.sublist_append_left _ _ |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)

private theorem mvBase_dbFns_len : lkDecodeBridgeExtraFns.length = 141 := by t_kernel_rfl
private theorem mvBase_dbSpecs_len : lkDecodeBridgeExtraSpecs.length = 141 := by t_kernel_rfl

private theorem mvBase_has_db_extra (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (k : Nat) (hk0 : k < 141) (f : Fn)
    (hf : lkDecodeBridgeExtraFns[k]'(mvBase_dbFns_len.symm ▸ hk0) = f)
    (hlive : sfIsLiveName f.name = true) {S : Spec f.as f.rs}
    (hspec : lkDecodeBridgeExtraSpecs[k]'(mvBase_dbSpecs_len.symm ▸ hk0) =
      ⟨f.name, f.as, f.rs, S, false⟩) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := fun xs m Q X hs =>
  sfCanonΓL1_embeds_decodeBridge ro hnd f
    (List.mem_append_right _ (hf ▸ List.getElem_mem (mvBase_dbFns_len.symm ▸ hk0))) hlive xs m Q X X
    (Env.Sat.has_of_noExit_false lkDecodeBridgeEnv_sat
      (List.mem_append_right _ (hspec ▸ List.getElem_mem (mvBase_dbSpecs_len.symm ▸ hk0)))
      rfl xs m Q X hs)

private theorem mvBase_has_wpHook_core (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (f : Fn) (S : Spec f.as f.rs)
    (hf : f ∈ lkWpHookMod.fns) (hl : sfIsLiveName f.name = true) (hX : S.XFree)
    (hs : (⟨f.name, f.as, f.rs, S, true⟩ : SpecEntry) ∈ coreVmSpecs) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := fun xs m Q X h =>
  sfCanonΓL1_embeds_wpHook ro hnd f hf hl xs m Q X X
    (Env.Sat.has lkWpHookFullEnv_sat
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hs)))) hX xs m Q X h)

private theorem mvBase_has_wpHook_codec (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (f : Fn) (S : Spec f.as f.rs)
    (hf : f ∈ lkWpHookMod.fns) (hl : sfIsLiveName f.name = true)
    (hs : (⟨f.name, f.as, f.rs, S, false⟩ : SpecEntry) ∈ lkHookCodecSpecs) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := fun xs m Q X h =>
  sfCanonΓL1_embeds_wpHook ro hnd f hf hl xs m Q X X
    (Env.Sat.has_of_noExit_false lkWpHookFullEnv_sat
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_left _ hs))))) rfl xs m Q X h)

private theorem mvBase_finishMpzLimbsSpec_mono : SpecMono lkFinishMpzLimbsSpec :=
  fun _ _ _ _ _ _ ⟨r, r1, l, rm, xs, lc, rv, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, hm, hq⟩ hi =>
    ⟨r, r1, l, rm, xs, lc, rv, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, hm,
      fun p m' ho => hi _ _ (hq p m' ho)⟩

private theorem mvBase_natFromU64Spec_mono : SpecMono lkNatFromU64Spec := by
  rintro ⟨rt, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkNatFromU64Spec] at h ⊢
  by_cases hsm : n.toNat ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hsm] at h ⊢; rcases h with ⟨regs, live, rm, R, hm, hk⟩
    exact ⟨regs, live, rm, R, hm, fun p m' ho => hi _ _ (hk p m' ho)⟩

private theorem mvBase_decObjSpec_mono : SpecMono (lkDecObjSpec lkDecodeModel) :=
  fun _ _ _ _ _ _ ⟨st, rest, R, hm, hk⟩ hi =>
    ⟨st, rest, R, hm, fun r st' ex m' hp hm' => hi _ _ (hk r st' ex m' hp hm')⟩

private theorem mvBase_roSbLenSpec_mono : SpecMono lkRoSizedBytesLenSpec :=
  fun _ _ _ _ _ _ ⟨mr, n, old, R, h1, hm, hok, hfail⟩ hi =>
    ⟨mr, n, old, R, h1, hm, fun bl m' a b c => hi _ _ (hok bl m' a b c),
      fun v m' a => hi _ _ (hfail v m' a)⟩

private theorem mvBase_roSbCopySpec_mono : SpecMono lkRoSizedBytesCopySpec :=
  fun _ _ _ _ _ _ ⟨mr, n, dst, old, R, h1, h2, hm, hok, hfail⟩ hi =>
    ⟨mr, n, dst, old, R, h1, h2, hm, fun c t m' a b d e => hi _ _ (hok c t m' a b d e),
      fun v m' a => hi _ _ (hfail v m' a)⟩

private theorem mvBase_lqb0ValModSpec_mono : SpecMono lqb0ValidateModSpec :=
  fun _ _ _ _ _ _ ⟨pb, R, h1, hm, hok, hfail⟩ hi =>
    ⟨pb, R, h1, hm, fun m0 hv => hi _ _ (hok m0 hv), fun hno => hi _ _ (hfail hno)⟩

private theorem mvBase_lqb0LoadLeSpec_mono : SpecMono lqb0LoadLeSpec :=
  fun _ _ _ _ _ _ ⟨bs, R, h1, h2, h3, hm, hq⟩ hi => ⟨bs, R, h1, h2, h3, hm, hi _ _ hq⟩

private theorem mvBase_lqb0ExecSpec_mono : SpecMono lqb0ExecSpec :=
  fun _ _ _ _ _ _ ⟨p, i, w, c, R, h1, h2, h3, h4, h5, hm, hk⟩ hi =>
    ⟨p, i, w, c, R, h1, h2, h3, h4, h5, hm, fun st wb' m' hr hm' => hi _ _ (hk st wb' m' hr hm')⟩

/-- Real compiled contract for `lk_sf_nat_from_sized_bytes` wired to real `c0_mheap_malloc` and
`lk_finish_mpz_limbs` (`0` mocks). -/
@[expose] def lkSfNatFromSizedBytesRealSpec : Spec [i64, i64, i64] [i64] :=
  lkSfNatFromSizedBytesSpec c0MheapMallocSpec lkFinishMpzLimbsSpec

theorem lkSfNatFromSizedBytesRealSpec_mono : SpecMono lkSfNatFromSizedBytesRealSpec :=
  lkSfNatFromSizedBytesSpec_mono c0MheapMallocSpec_mono_d2 mvBase_finishMpzLimbsSpec_mono

/-- Real compiled contract for `lk_sf_corevm_exec_cb` wired to real `c0_mheap_{malloc,free}`,
real `lkWpHookMod` (`lk_ro_sized_bytes_{len,copy}`, `lqb0_{validate_mod,load_le,exec}`),
real `lk_nat_from_u64`, real `lk_sf_nat_from_sized_bytes`, and real `lk_dec` (`0` mocks!). -/
@[expose] def lkSfCoreVmExecCbRealSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  lkSfCoreVmExecCbSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesLenSpec
    lkRoSizedBytesCopySpec lqb0ValidateModSpec lqb0LoadLeSpec lqb0ExecSpec
    lkNatFromU64Spec lkSfNatFromSizedBytesRealSpec (lkDecObjSpec lkDecodeModel)

theorem lkSfCoreVmExecCbRealSpec_mono : SpecMono lkSfCoreVmExecCbRealSpec :=
  lkSfCoreVmExecCbSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    mvBase_roSbLenSpec_mono mvBase_roSbCopySpec_mono mvBase_lqb0ValModSpec_mono
    mvBase_lqb0LoadLeSpec_mono mvBase_lqb0ExecSpec_mono mvBase_natFromU64Spec_mono
    lkSfNatFromSizedBytesRealSpec_mono mvBase_decObjSpec_mono

/-- Lift `lk_finish_mpz_limbs` into `sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks!). -/
theorem sfCanonΓL1_has_finish_mpz_limbs (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns :=
    mvBase_sublist_filter (fun f => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free") rfl
  have hMpz : List.Sublist [lk_finish_mpz_limbs] lkMpz_fns :=
    mvBase_sublist_filter (·.name == "lk_finish_mpz_limbs") rfl
  have hBr : List.Sublist [c0_mheap_malloc, c0_mheap_free, lk_finish_mpz_limbs]
      lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    have h1 := ((hM.append (List.nil_sublist lkMpzLimbPrims)).append
      (List.nil_sublist lkObj_fns)).append hMpz
    simpa only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using h1
  exact sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_malloc, c0_mheap_free])
    (f := lk_finish_mpz_limbs)
    (by have h := mvBase_rtCoreEnv_sub (hBr.trans mvBase_mpzBridge_sub_core)
          (List.nil_sublist _) (List.nil_sublist _)
        simpa only [List.append_nil, List.nil_append, List.cons_append] using h)
    (by t_kernel_rfl) lk_finish_mpz_limbs_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_finish_mpz_limbs_wp _ (sfCanonΓL1_has_mheap_malloc ro hnd)
      (sfCanonΓL1_has_mheap_free ro hnd) xs m Q _ hs)

/-- Lift `lk_sf_nat_from_sized_bytes` into `sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks!). -/
theorem sfCanonΓL1_has_nat_from_sized_bytes (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_nat_from_sized_bytes"
      lkSfNatFromSizedBytesRealSpec := by
  have hM : List.Sublist [c0_mheap_malloc] c0MultiHeapMod.fns :=
    mvBase_sublist_filter (·.name == "c0_mheap_malloc") rfl
  have hMpz : List.Sublist [lk_finish_mpz_limbs] lkMpz_fns :=
    mvBase_sublist_filter (·.name == "lk_finish_mpz_limbs") rfl
  have hBr : List.Sublist [c0_mheap_malloc, lk_finish_mpz_limbs] lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    have h1 := ((hM.append (List.nil_sublist lkMpzLimbPrims)).append
      (List.nil_sublist lkObj_fns)).append hMpz
    simpa only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using h1
  have hGt : List.Sublist [lk_sf_nat_from_sized_bytes] lkSfGateSrc_fns :=
    mvBase_sublist_filter (·.name == "lk_sf_nat_from_sized_bytes") rfl
  have hDec : List.Sublist [lk_sf_nat_from_sized_bytes] lkSfDecodeLayer1_fns :=
    ((List.nil_sublist _).append hGt).trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_malloc, lk_finish_mpz_limbs])
    (f := lk_sf_nat_from_sized_bytes)
    (by have h := mvBase_rtCoreEnv_sub (hBr.trans mvBase_mpzBridge_sub_core)
          (List.nil_sublist _) hDec
        simpa only [List.append_nil, List.nil_append, List.cons_append] using h)
    (by t_kernel_rfl) lk_sf_nat_from_sized_bytes_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_nat_from_sized_bytes_wp _ c0MheapMallocSpec_mono_d2
      mvBase_finishMpzLimbsSpec_mono (sfCanonΓL1_has_mheap_malloc ro hnd)
      (sfCanonΓL1_has_finish_mpz_limbs ro hnd) xs m Q _ hs)

/-- **Master Zero-Mock `sfCanonΓL1` Lifter for `lk_sf_corevm_exec_cb`**:
wires REAL `c0_mheap_{malloc,free}`, REAL `lk_dec`, REAL `lk_nat_from_u64`, REAL
`lqb0_{load_le,validate_mod,exec}`, REAL `lk_ro_sized_bytes_{len,copy}`, and REAL
`lk_sf_nat_from_sized_bytes` directly into `sfCanonΓL1 lkSfRtLiveMod ro`! -/
theorem sfCanonΓL1_has_corevm_exec_cb (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_corevm_exec_cb" lkSfCoreVmExecCbRealSpec := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns :=
    mvBase_sublist_filter (fun f => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free") rfl
  have hObj : List.Sublist [lk_dec] lkObj_fns :=
    mvBase_sublist_filter (·.name == "lk_dec") rfl
  have hMpz : List.Sublist [lk_nat_from_u64] lkMpz_fns :=
    mvBase_sublist_filter (·.name == "lk_nat_from_u64") rfl
  have hBr : List.Sublist [c0_mheap_malloc, c0_mheap_free, lk_dec, lk_nat_from_u64]
      lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    have h1 := ((hM.append (List.nil_sublist lkMpzLimbPrims)).append hObj).append hMpz
    simpa only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append] using h1
  have hWp : List.Sublist [lqb0_load_le, lqb0_validate_mod, lqb0_exec,
      lk_ro_sized_bytes_len, lk_ro_sized_bytes_copy] lkWpHookMod.fns :=
    mvBase_sublist_filter (fun f => f.name == "lqb0_load_le" || f.name == "lqb0_validate_mod" ||
      f.name == "lqb0_exec" || f.name == "lk_ro_sized_bytes_len" ||
      f.name == "lk_ro_sized_bytes_copy") rfl
  have hGt : List.Sublist [lk_sf_nat_from_sized_bytes, lk_sf_corevm_exec_cb] lkSfGateSrc_fns :=
    mvBase_sublist_filter (fun f =>
      f.name == "lk_sf_nat_from_sized_bytes" || f.name == "lk_sf_corevm_exec_cb") rfl
  have hDec : List.Sublist [lk_sf_nat_from_sized_bytes, lk_sf_corevm_exec_cb]
      lkSfDecodeLayer1_fns :=
    ((List.nil_sublist _).append hGt).trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  have hNatU64 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_nat_from_u64" lkNatFromU64Spec :=
    mvBase_has_db_extra ro hnd 22 (by decide) lk_nat_from_u64 rfl (by t_kernel_rfl) rfl
  have hLl := mvBase_has_wpHook_core ro hnd lqb0_load_le lqb0LoadLeSpec (hWp.subset (by simp))
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (by dsimp only [lqb0_load_le]; simp [coreVmSpecs])
  have hVm := mvBase_has_wpHook_core ro hnd lqb0_validate_mod lqb0ValidateModSpec
    (hWp.subset (by simp)) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (by dsimp only [lqb0_validate_mod]; simp [coreVmSpecs])
  have hEx := mvBase_has_wpHook_core ro hnd lqb0_exec lqb0ExecSpec (hWp.subset (by simp))
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (by dsimp only [lqb0_exec]; simp [coreVmSpecs])
  have hSl := mvBase_has_wpHook_codec ro hnd lk_ro_sized_bytes_len lkRoSizedBytesLenSpec
    (hWp.subset (by simp)) (by t_kernel_rfl)
    (by dsimp only [lk_ro_sized_bytes_len]; simp [lkHookCodecSpecs])
  have hSc := mvBase_has_wpHook_codec ro hnd lk_ro_sized_bytes_copy lkRoSizedBytesCopySpec
    (hWp.subset (by simp)) (by t_kernel_rfl)
    (by dsimp only [lk_ro_sized_bytes_copy]; simp [lkHookCodecSpecs])
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, lk_dec, lk_nat_from_u64, lqb0_load_le,
      lqb0_validate_mod, lqb0_exec, lk_ro_sized_bytes_len, lk_ro_sized_bytes_copy,
      lk_sf_nat_from_sized_bytes])
    (f := lk_sf_corevm_exec_cb)
    (by have h := mvBase_rtCoreEnv_sub (hBr.trans mvBase_mpzBridge_sub_core) hWp hDec
        simpa only [List.append_nil, List.nil_append, List.cons_append] using h)
    (by t_kernel_rfl) lk_sf_corevm_exec_cb_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_corevm_exec_cb_wp _ c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      mvBase_roSbLenSpec_mono mvBase_roSbCopySpec_mono mvBase_lqb0ValModSpec_mono
      mvBase_lqb0LoadLeSpec_mono mvBase_lqb0ExecSpec_mono mvBase_natFromU64Spec_mono
      lkSfNatFromSizedBytesRealSpec_mono mvBase_decObjSpec_mono
      (sfCanonΓL1_has_mheap_malloc ro hnd) (sfCanonΓL1_has_mheap_free ro hnd) hSl hSc hVm hLl hEx
      hNatU64 (sfCanonΓL1_has_nat_from_sized_bytes ro hnd) (sfCanonΓL1_has_dec_obj ro hnd)
      xs m Q _ hs)

/-- **Read-Only `RoNat` Projection from `lkDecodeInv`:** any `lkDecodeModel.den st p (.nat n)`
directly yields `RoNat m_inv p n` on the `lkDecodeInv rt st roots` subheap `m_inv` (zero
unpacking of outer frames!). -/
theorem lkDecodeInv_as_roNat {rt p : BitVec 64} {st : DecodeSt} {roots : Bag} {n : Nat}
    {m : Mem 64} (hm : lkDecodeInv rt st roots m) (hnat : lkDecodeModel.den st p (.nat n)) :
    RoNat m p n := by
  have hmEmp : (lkDecodeInv rt st roots ⋆ emp) m := by rwa [sep_emp]
  rcases hm with ⟨w, _, _, _, _⟩
  rcases hnat.2 with (⟨hle, rfl⟩ | ⟨hgt, eo, mpA, mpS, mpD, limbs, lcap, hHe, htag, hpay,
      hdne, hsz, hpos, hlast, hval⟩) | ⟨_, _, _, _, hPp, _⟩
  · refine Or.inl ⟨by unfold lkBox; apply BitVec.eq_of_getLsbD_eq; intro i _; cases i <;> simp, ?_⟩
    unfold lkBox; unfold lkMaxSmallNat at hle
    have hbv : (((BitVec.ofNat 64 n <<< 1) ||| 1#64) >>> (1 : BitVec 64)) = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
        show (1 : BitVec 64).toNat = 1 from rfl]
      by_cases h63 : i < 63
      · have h1i : (1#64 : BitVec 64).getLsbD (1 + i) = false := by
          rw [BitVec.getLsbD_ofNat]
          simp only [show 1 + i < 64 by omega, decide_true, Bool.true_and]
          exact Nat.testBit_lt_two_pow (by have := Nat.le_self_pow (by omega : 1 + i ≠ 0) 2; omega)
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show 1 + i < 64 by omega,
          decide_true, Bool.true_and, show ¬ (1 + i < 1) by omega, decide_false, Bool.not_false,
          h1i, Bool.or_false, show 1 + i - 1 = i by omega]
      · have hi63 : i = 63 := by omega
        have hmsb : (BitVec.ofNat 64 n).getLsbD 63 = false := by
          rw [BitVec.getLsbD_ofNat]; simp only [show (63 : Nat) < 64 by decide, decide_true,
            Bool.true_and]; exact Nat.testBit_lt_two_pow (by omega)
        rw [hi63, show 1 + 63 = 64 from rfl, BitVec.getLsbD_of_ge _ 64 (by decide), hmsb]
    rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨Fobj, hmObj⟩ := lkDecodeInv_obj_sep hmEmp hHe
    have hwf := w.objWf p eo (Or.inl hHe)
    have hmpz := w.mpzWf p eo mpA mpS mpD limbs lcap (Or.inl hHe) hpay
    have hne : p ≠ 0#64 := hwf.1
    have hns : isTaggedScalar p = false := hwf.2.1
    have hpwf := hwf.2.2.2.2.2.1
    dsimp only [LkHeapObj.atPtr] at hmObj
    rw [LeanObjHdr.bytesRep_atPtr_eq_cell64, hpay] at hmObj
    rw [hpay] at hpwf; dsimp only [LkObjPayload.atPtr, LkObjPayload.Wf] at hpwf hmObj
    rw [ite_eq_right hdne] at hmObj
    have hszLt : mpS.toNat < 2 ^ 31 := by have := hmpz.2.2 hdne; omega
    have hallLt : mpA.toNat < 2 ^ 31 := hmpz.2.1
    have hleA : mpS.toNat ≤ mpA.toNat := by have := (hpwf.2.2.2.2 hdne).2.1; omega
    have hszPos : 0 < mpS.toNat := by omega
    have hSle0 : mpS.sle 0#32 = false := by
      unfold BitVec.sle; simp only [decide_eq_false_iff_not, Int.not_le]
      have hti := mpS.toInt_eq_toNat_cond
      rw [ite_eq_left (by omega : 2 * mpS.toNat < 2 ^ 32)] at hti
      have : (0#32 : BitVec 32).toInt = 0 := rfl; omega
    have hSltA : mpA.slt mpS = false := by
      unfold BitVec.slt; simp only [decide_eq_false_iff_not, Int.not_lt]
      have hta := mpA.toInt_eq_toNat_cond; have htb := mpS.toInt_eq_toNat_cond
      rw [ite_eq_left (by omega : 2 * mpA.toNat < 2 ^ 32)] at hta
      rw [ite_eq_left (by omega : 2 * mpS.toNat < 2 ^ 32)] at htb; omega
    have hLastNz : limbs.getLast? ≠ some 0#64 := by
      rw [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : limbs.length - 1 < limbs.length)]
      intro heq; apply hlast
      rw [List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : limbs.length - 1 < limbs.length)]
      simpa using Option.some.inj heq
    have hLen1 : limbs.length = 1 →
        (limbs[0]?.getD 0#64).ule 9223372036854775807#64 = false := by
      intro hl1; rcases limbs with _ | ⟨x, _ | _⟩ <;> simp at hl1
      simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero] at hval
      unfold lkMaxSmallNat at hgt
      simp only [List.getElem?_cons_zero, Option.getD_some, BitVec.ule, decide_eq_false_iff_not]
      rw [show (9223372036854775807#64 : BitVec 64).toNat = 9223372036854775807 from rfl]; omega
    have hAnd0 : (p &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    have hTagEq : hdrTag eo.hdr.toWord = BitVec.ofNat 32 250 := by
      have h255 : ∀ i (hi : i < 32), (255#64 : BitVec 64).getLsbD i = decide (i < 8) := fun i hi =>
        (by decide : ∀ k : Fin 32, (255#64 : BitVec 64).getLsbD k.val = decide (k.val < 8)) ⟨i, hi⟩
      have hT : hdrTag eo.hdr.toWord = eo.hdr.tag.setWidth 32 := by
        unfold hdrTag LeanObjHdr.toWord; apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.ushiftRight_eq']
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
          BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
          h255 i hi, show (56 : BitVec 64).toNat = 56 from rfl]
        by_cases h8 : i < 8
        · simp [h8, show i < 64 by omega, show 56 + i < 64 by omega, show ¬ (56 + i < 32) by omega,
            show ¬ (56 + i < 48) by omega, show ¬ (56 + i < 56) by omega,
            BitVec.getLsbD_of_ge eo.hdr.rc (56 + i) (by omega),
            BitVec.getLsbD_of_ge eo.hdr.csSz (56 + i - 32) (by omega),
            BitVec.getLsbD_of_ge eo.hdr.other (56 + i - 48) (by omega),
            show 56 + i - 56 = i by omega]
        · simp [h8, BitVec.getLsbD_of_ge eo.hdr.tag i (by omega)]
      rw [hT]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, htag]; rfl
    exact Or.inr ⟨eo.hdr.toWord, mpA, mpS, mpD, limbs, hne, hAnd0, hTagEq,
      hSle0, hSltA, hdne, hsz.symm, by omega, hLastNz, hLen1,
      ⟨_, by unfold lkMpzCell; framecalc using hmObj⟩, ⟨_, by framecalc using hmObj⟩, hval.symm⟩
  · cases hPp

/-- **Object-Level `lk_sf_nat_from_sized_bytes` Bridge over `lkDecodeInv`:**
for any byte slice `bytes buf bs` (`bs.length = len.toNat`, `len < 268435456`), real compiled
`lk_sf_nat_from_sized_bytes` allocates a well-formed `LkNat` in `lkDecodeModel.inv` (preserving
all outer roots `roots`, ALL live raw blocks, `bytes buf bs`, and frame `F`), or returns `0#64`
cleanly on OOM with zero leaks! -/
theorem lkDecodeInv_nat_from_sized_bytes {rt buf len : BitVec 64} {bs : List UInt8}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrt0 : rt ≠ 0#64) (hlt : len.toNat < 268435456) (hbsLen : bs.length = len.toNat)
    (hm : (lkDecodeInv rt st roots ⋆ bytes buf bs ⋆ F) m)
    (hOom : ∀ st' m', LkDecodePreservesOn st st' roots (fun _ => True) →
      (lkDecodeInv rt st' roots ⋆ bytes buf bs ⋆ F) m' → Q (0#64, ()) m')
    (hOk : ∀ p st' n m', p ≠ 0#64 →
      LkDecodePreservesOn st st' roots (fun _ => True) →
      lkDecodeModel.den st' p (.nat n) →
      (lkDecodeInv rt st' (bagAdd (bagSingle p) roots) ⋆ bytes buf bs ⋆ F) m' → Q (p, ()) m') :
    lkSfNatFromSizedBytesRealSpec (rt, buf, len, ()) m Q X := by
  dsimp only [lkSfNatFromSizedBytesRealSpec, lkSfNatFromSizedBytesSpec]
  have hgeF : ¬ (268435456#64 : BitVec 64).ule len = true := by
    simp only [BitVec.ule, decide_eq_true_eq]
    rw [show (268435456#64 : BitVec 64).toNat = 268435456 from rfl]; omega
  rw [ite_eq_right (not_or.mpr ⟨hrt0, hgeF⟩)]
  refine ⟨bs, lkDecodeInv rt st roots ⋆ F, hbsLen, by fperm hm, ?_⟩
  by_cases h7 : len.ule 7#64 = true
  · rw [ite_eq_left h7]
    have hle7 : len.toNat ≤ 7 := by simp only [BitVec.ule, decide_eq_true_eq] at h7; exact h7
    let v : BitVec 64 := (List.range len.toNat).foldl (fun a i =>
      a ||| ((bs.getD i 0).toBitVec.setWidth 64 <<< BitVec.ofNat 64 (i * 8)))
      (1#64 <<< BitVec.ofNat 64 (len.toNat * 8))
    have hvLt : v.toNat < 2 ^ 63 := by
      have hsub : v.toNat < 2 ^ (len.toNat * 8 + 1) := by
        dsimp only [v]
        have hgo : ∀ k, k ≤ 7 →
            ((List.range k).foldl (fun a i =>
              a ||| ((bs.getD i 0).toBitVec.setWidth 64 <<< BitVec.ofNat 64 (i * 8)))
              (1#64 <<< BitVec.ofNat 64 (k * 8))).toNat < 2 ^ (k * 8 + 1) := by
          intro k hk
          have hbit : ∀ j, k * 8 + 1 ≤ j → j < 64 →
              (((List.range k).foldl (fun a i =>
                a ||| ((bs.getD i 0).toBitVec.setWidth 64 <<< BitVec.ofNat 64 (i * 8)))
                (1#64 <<< BitVec.ofNat 64 (k * 8))).getLsbD j = false) := by
            have aux : ∀ r, r ≤ k → ∀ j, k * 8 + 1 ≤ j → j < 64 →
                (((List.range r).foldl (fun a i =>
                  a ||| ((bs.getD i 0).toBitVec.setWidth 64 <<< BitVec.ofNat 64 (i * 8)))
                  (1#64 <<< BitVec.ofNat 64 (k * 8))).getLsbD j = false) := by
              intro r; induction r with
              | zero =>
                intro _ j hj1 hj64
                simp only [List.range_zero, List.foldl_nil]
                rw [BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : k * 8 < 2 ^ 64)]
                simp only [hj64, decide_true, Bool.true_and, show ¬ (j < k * 8) by omega,
                  decide_false, Bool.not_false, BitVec.getLsbD_one, Bool.and_eq_false_iff,
                  decide_eq_false_iff_not]
                exact Or.inr (by omega)
              | succ r ih =>
                intro hr j hj1 hj64
                rw [mvBase_range_foldl_succ, BitVec.getLsbD_or, ih (by omega) j hj1 hj64,
                  Bool.false_or, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft,
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r * 8 < 2 ^ 64)]
                simp only [hj64, decide_true, Bool.true_and, show ¬ (j < r * 8) by omega,
                  decide_false, Bool.not_false, BitVec.getLsbD_setWidth,
                  show j - r * 8 < 64 by omega]
                exact BitVec.getLsbD_of_ge _ _ (by omega)
            exact aux k (Nat.le_refl _)
          have h1 : ∀ x : BitVec 64, (∀ j, k * 8 + 1 ≤ j → j < 64 → x.getLsbD j = false) →
              x.toNat < 2 ^ (k * 8 + 1) := by
            intro x hx
            have hmod : x.toNat % 2 ^ (k * 8 + 1) = x.toNat := by
              apply Nat.eq_of_testBit_eq; intro j
              rw [Nat.testBit_mod_two_pow]
              by_cases hltj : j < k * 8 + 1
              · simp [hltj]
              · simp only [hltj, decide_false, Bool.false_and]
                by_cases hj64 : j < 64
                · exact (hx j (by omega) hj64).symm
                · exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
                    (Nat.pow_le_pow_right (by decide) (by omega)))).symm
            rw [← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
          exact h1 _ hbit
        exact hgo len.toNat hle7
      have hpow : 2 ^ (len.toNat * 8 + 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hsm : v.toNat ≤ lkMaxSmallNat := by unfold lkMaxSmallNat; omega
    have hboxEq : sfPackSmallSizedBytes bs len.toNat = lkBox (BitVec.ofNat 64 v.toNat) := by
      unfold sfPackSmallSizedBytes lkBox; congr 1
      apply BitVec.eq_of_toNat_eq; simp [v]
    rw [hboxEq]
    refine hOk (lkBox (BitVec.ofNat 64 v.toNat)) st v.toNat m (lkBox_ne_zero _)
      (LkDecodePreservesOn.refl _ _ _) ⟨lkBox_ne_zero _, Or.inl (Or.inl ⟨hsm, rfl⟩)⟩ ?_
    obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp (by fperm hm :
      (lkDecodeInv rt st roots ⋆ (bytes buf bs ⋆ F)) m)
    have hmOut : (lkDecodeInv rt st (bagAdd (bagSingle (lkBox (BitVec.ofNat 64 v.toNat))) roots) ⋆
        (bytes buf bs ⋆ F)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w, fun q hq => by
        dsimp only [bagAdd, bagSingle] at hq
        by_cases hqb : q = lkBox (BitVec.ofNat 64 v.toNat)
        · subst hqb; exact Or.inr (Or.inl (lkBox_isTaggedScalar _))
        · rw [ite_eq_right hqb, Nat.zero_add] at hq; exact hrl q hq,
        hnd, fun q eo heo => by
        have hns := (w.objWf q eo (Or.inl heo)).2.1
        have hqb : q ≠ lkBox (BitVec.ofNat 64 v.toNat) := fun heq => by
          rw [heq, lkBox_isTaggedScalar] at hns; cases hns
        have hb : bagAdd (bagSingle (lkBox (BitVec.ofNat 64 v.toNat))) roots q = roots q := by
          simp only [bagAdd, bagSingle, ite_eq_right hqb, Nat.zero_add]
        rw [hb]; exact hrc q eo heo, hwmem⟩, hR⟩
    fperm hmOut
  · rw [ite_eq_right h7]
    rcases st with ⟨H, raw⟩
    obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp (by fperm hm :
      (lkDecodeInv rt (H, raw) roots ⋆ (bytes buf bs ⋆ F)) m)
    have hmComb : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ (bytes buf bs ⋆ F)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
    have hnlTn : ((len >>> 3#64) + 1#64).toNat = len.toNat / 8 + 1 := by
      have hfw : (len >>> 3#64).toNat = len.toNat / 8 := mvBase_ushr3_toNat len
      rw [BitVec.toNat_add, hfw, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hreqTn : (((len >>> 3#64) + 1#64) <<< 3#64).toNat = (len.toNat / 8 + 1) * 8 := by
      rw [mvBase_shl3_eq (by rw [hnlTn]; omega), BitVec.toNat_ofNat, hnlTn,
        Nat.mod_eq_of_lt (by omega)]
    dsimp only [lkCps, c0MheapMallocSpec]
    refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ bytes buf bs ⋆ F,
      by framecalc using hmComb, fun lp m1 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs1, lcap, hgeom1, hlp_ne, hlp_al, hreq_le, _, hlcap16, _, hlp_fit, hlp_none, hm1⟩
    · rw [ite_eq_left rfl]
      have hm1' : (lkDecodeInv rt (H, raw) roots ⋆ bytes buf bs ⋆ F) m1 := by
        have h0 : (w.mem ⋆ (bytes buf bs ⋆ F)) m1 := by
          dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
        have h1 : (lkDecodeInv rt (H, raw) roots ⋆ (bytes buf bs ⋆ F)) m1 :=
          sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) h0
        fperm h1
      exact hOom (H, raw) m1 (LkDecodePreservesOn.refl _ _ _) hm1'
    · rw [ite_eq_right hlp_ne]
      have hsp : region lp lcap =
          (region lp ((len.toNat / 8 + 1) * 8) ⋆
           region (lp + BitVec.ofNat 64 ((len.toNat / 8 + 1) * 8))
             (lcap - (len.toNat / 8 + 1) * 8)) :=
        (region_merge_eq (by omega) (by omega)).symm
      rw [hsp] at hm1
      obtain ⟨oldLimbs, holl, hmArr⟩ := sf_region_split_u64s (base := lp) (n := len.toNat / 8 + 1)
        (m := m1) (by omega) (by fperm hm1)
      refine ⟨oldLimbs, MultiHeapInv rt regs1 (AllocMap.insert w.live lp lcap) ⋆
        lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        region (lp + BitVec.ofNat 64 ((len.toNat / 8 + 1) * 8))
          (lcap - (len.toNat / 8 + 1) * 8) ⋆ F,
        by omega, by framecalc using hmArr, fun m2 hm2 => ?_⟩
      let dstXs := sfPackLargeLimbs bs len.toNat
      have hdstLen : dstXs.length = len.toNat / 8 + 1 := by
        dsimp only [dstXs, sfPackLargeLimbs]; simp
      have hdstMax : dstXs.length ≤ lkMaxMpzLimbs := by unfold lkMaxMpzLimbs; omega
      dsimp only [lkCps, lkFinishMpzLimbsSpec]
      refine ⟨w.regs, regs1, w.live, w.rm, dstXs, lcap, limbsVal dstXs,
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ bytes buf bs ⋆ F,
        hgeom1, hlp_ne, hlp_al, hlp_none, by omega, hdstMax, by omega, by omega, rfl,
        by rw [hdstLen]; framecalc using hm2, fun p m3 hnatOut => ?_⟩
      dsimp only [LkNatOut] at hnatOut
      by_cases hsm : limbsVal dstXs ≤ lkMaxSmallNat
      · rw [ite_eq_left hsm] at hnatOut
        rcases hnatOut with ⟨rfl, regs2, _, hm3⟩
        let w2 : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty :=
          { w with regs := regs2 }
        refine hOk (lkBox (BitVec.ofNat 64 (limbsVal dstXs))) (H, raw) (limbsVal dstXs) m3
          (lkBox_ne_zero _) (LkDecodePreservesOn.refl _ _ _)
          ⟨lkBox_ne_zero _, Or.inl (Or.inl ⟨hsm, rfl⟩)⟩ ?_
        have hm3w : (w2.mem ⋆ (bytes buf bs ⋆ F)) m3 := by
          dsimp only [LkDecodeZoneData.mem, w2]; framecalc using hm3
        have hm3p : (lkDecodeInv rt (H, raw)
            (bagAdd (bagSingle (lkBox (BitVec.ofNat 64 (limbsVal dstXs)))) roots) ⋆
            (bytes buf bs ⋆ F)) m3 :=
          sep_mono (fun _ hx => ⟨w2, fun q hq => by
            dsimp only [bagAdd, bagSingle] at hq
            by_cases hqb : q = lkBox (BitVec.ofNat 64 (limbsVal dstXs))
            · subst hqb; exact Or.inr (Or.inl (lkBox_isTaggedScalar _))
            · rw [ite_eq_right hqb, Nat.zero_add] at hq; exact hrl q hq,
            hnd, fun q eo heo => by
            have hns := (w.objWf q eo (Or.inl heo)).2.1
            have hqb : q ≠ lkBox (BitVec.ofNat 64 (limbsVal dstXs)) := fun heq => by
              rw [heq, lkBox_isTaggedScalar] at hns; cases hns
            have hb : bagAdd (bagSingle (lkBox (BitVec.ofNat 64 (limbsVal dstXs)))) roots q =
                roots q := by simp only [bagAdd, bagSingle, ite_eq_right hqb, Nat.zero_add]
            rw [hb]; exact hrc q eo heo, hx⟩) hm3w
        fperm hm3p
      · rw [ite_eq_right hsm] at hnatOut
        rcases hnatOut with ⟨rfl, regs2, _, hm3⟩ |
          ⟨regs2, lp2, limbs2, lcap2, zcap2, _, hp_ne, hp_sc, hp_al, hlp2_ne, hlp2_p, hlp2_al,
           hlimLen, hlimPos, hlimTop, hlimVal, hlcapLe, hzcap24, hlp2_none, hp_none, hm3⟩
        · let w2 : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty :=
            { w with regs := regs2 }
          have hm3w : (w2.mem ⋆ (bytes buf bs ⋆ F)) m3 := by
            dsimp only [LkDecodeZoneData.mem, w2]; framecalc using hm3
          have hm3p : (lkDecodeInv rt (H, raw) roots ⋆ (bytes buf bs ⋆ F)) m3 :=
            sep_mono (fun _ hx => ⟨w2, hrl, hnd, hrc, hx⟩) hm3w
          exact hOom (H, raw) m3 (LkDecodePreservesOn.refl _ _ _) (by fperm hm3p)
        · have hlimBound : limbs2.length ≤ dstXs.length := by
            have hltPow : limbsVal dstXs < 2 ^ (64 * dstXs.length) := by
              have auxLt : ∀ ls : List (BitVec 64), limbsVal ls < 2 ^ (64 * ls.length) := by
                intro ls; induction ls with
                | nil => simp [limbsVal]
                | cons x xs ih =>
                  simp only [limbsVal_cons, List.length_cons]
                  rw [show 64 * (xs.length + 1) = 64 + 64 * xs.length by omega, Nat.pow_add]
                  have hx := x.isLt
                  have := Nat.mul_le_mul_left (2 ^ 64) ih; omega
              exact auxLt dstXs
            have hgePow : 2 ^ (64 * (limbs2.length - 1)) ≤ limbsVal limbs2 := by
              have aux : ∀ (ls : List (BitVec 64)), 0 < ls.length → ls[ls.length - 1]! ≠ 0#64 →
                  2 ^ (64 * (ls.length - 1)) ≤ limbsVal ls := by
                intro ls; induction ls with
                | nil => intro h; cases h
                | cons x xs ih =>
                  cases xs with
                  | nil =>
                    intro _ htop
                    simp only [List.length_singleton, Nat.sub_self, Nat.mul_zero, Nat.pow_zero,
                      limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
                    have hx : x.toNat ≠ 0 :=
                      fun h0 => htop (by simpa using BitVec.eq_of_toNat_eq h0)
                    omega
                  | cons y ys =>
                    intro _ htop
                    have h2 := ih (by simp) (by simpa using htop)
                    simp only [List.length_cons, Nat.add_sub_cancel, limbsVal_cons] at h2 ⊢
                    rw [show 64 * (ys.length + 1) = 64 + 64 * ys.length by omega, Nat.pow_add]
                    have := Nat.mul_le_mul_left (2 ^ 64) h2; omega
              exact aux limbs2 hlimPos hlimTop
            rw [hlimVal] at hgePow
            by_cases hle' : limbs2.length ≤ dstXs.length; · exact hle'
            · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
                (by omega : 64 * dstXs.length ≤ 64 * (limbs2.length - 1))
              omega
          have hlimLt31 : limbs2.length < 2 ^ 31 := by unfold lkMaxMpzLimbs at hdstMax; omega
          have hmh_live : ∃ F', (MultiHeapInv rt regs2
              (AllocMap.insert (AllocMap.insert w.live lp2 lcap2) p zcap2) ⋆ F') m3 :=
            ⟨_, by framecalc using hm3⟩
          have hlcap_lt : lcap2 < 2 ^ 64 := by
            obtain ⟨_, h⟩ := hmh_live; obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp h
            exact multiHeapInv_live_lt_pow64 hmh
              (by rw [AllocMap.insert_ne _ hlp2_p]; exact AllocMap.insert_self _ _ _)
          have hzcap_lt : zcap2 < 2 ^ 64 := by
            obtain ⟨_, h⟩ := hmh_live; obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp h
            exact multiHeapInv_live_lt_pow64 hmh (AllocMap.insert_self _ _ _)
          let eo : LkHeapObj :=
            { hdr := lkMkMpzHdr, cap := zcap2,
              pay := .mpz (BitVec.ofNat 32 limbs2.length) (BitVec.ofNat 32 limbs2.length)
                lp2 limbs2 lcap2 }
          have hszToInt : (BitVec.ofNat 32 limbs2.length).toInt.natAbs = limbs2.length := by
            rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              ite_eq_left (by omega)]; exact Int.natAbs_natCast _
          have heo_wf : eo.pay.Wf eo.hdr eo.cap := by
            dsimp only [eo, LkObjPayload.Wf, lkMkMpzHdr, lkTagMpz]
            refine ⟨by decide, hzcap24, by omega, fun h => absurd h hlp2_ne, fun _ => ?_⟩
            refine ⟨hszToInt, ?_, hlcapLe, by omega⟩
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.le_refl _
          have hrl0 : ∀ q, 0 < bagAdd (bagOfPtrList []) roots q → LkDecodeLiveAt H q :=
            fun q hq => by
            rw [bagOfPtrList, bagAdd_empty_left] at hq; exact hrl q hq
          have hrc0 : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList []) roots) := by
            rw [bagOfPtrList, bagAdd_empty_left]; exact hrc
          have hres := lkDecodeInv_insert_fresh (consumed := []) (eo := eo)
            (liveMpz' := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat)
            w hrl0 hnd hrc0 hp_ne hp_sc hp_al rfl heo_wf (fun _ _ h => by cases h)
            (fun ma ms md ls lc h => by
              dsimp only [eo] at h; injection h with h1 h2 h3 h4 h5; subst h1; subst h2; subst h4
              refine ⟨hlimLt31, ?_, fun _ => ⟨?_, hlimPos⟩⟩
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlimLt31
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
            hp_none (fun _ _ _ => rfl) (fun _ hc => by simp [eo, LkObjPayload.children] at hc)
            (Or.inr ⟨lp2, lcap2, by simp [eo, LkObjPayload.mpzBuf?, hlp2_ne], hlp2_ne, hlp2_p,
              hlp2_none, rfl⟩)
            (by
              have hm3' : (MultiHeapInv rt regs2 ((w.live.insert lp2 lcap2).insert p zcap2) ⋆
                lkRtMetaMem rt { w.rm with
                  liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat
                  liveMpzLimbs := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat } ⋆
                lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ eo.atPtr p ⋆
                lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
                (bytes buf bs ⋆ F)) m3 := by dsimp only [eo]; framecalc using hm3
              exact hm3')
          exact hOk p (H.insert p eo, raw) (limbsVal dstXs) m3 hp_ne
            ⟨fun q v _ hd => lkDecodeDenNz_mono hres.2.1 hd, fun _ _ _ _ hl => hl⟩
            ⟨hp_ne, Or.inl (Or.inr ⟨by omega, eo, BitVec.ofNat 32 limbs2.length,
              BitVec.ofNat 32 limbs2.length, lp2, limbs2, lcap2,
              lkHeapMap_insert_self _ _ _, by dsimp only [eo, lkMkMpzHdr, lkTagMpz]; decide, rfl,
              hlp2_ne, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
              hlimPos, hlimTop, hlimVal⟩)⟩
            (by have h22 := hres.2.2; framecalc using h22)

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfSafeExprMapInv
#assert_std3 sfSafeExprMapInv_empty
#assert_std3 sfSafeExprMapInv_preserve
#assert_std3 sfSafeExprPsetInv
#assert_std3 sfSafeExprPsetInv_empty
#assert_std3 sfSafeExprPsetInv_preserve
#assert_std3 lkHintsToRo
#assert_std3 lkRecRuleToRo
#assert_std3 lkInductFlags5
#assert_std3 lkConstInfoToRo
#assert_std3 lkConstInfoThmValToRo
#assert_std3 lkConstInfoNamesDepthOk
#assert_std3 sfSafeEnvInv
#assert_std3 sfSafeMvTcInv
#assert_std3 sfSafeEnvInv_empty
#assert_std3 sfSafeEnvInv_preserve_roots
#assert_std3 sfSafeMvTcInv_init
#assert_std3 sfSafeTcInv_init
#assert_std3 sfSafeMvTcInv_mvLocal
#assert_std3 sfSafeMvTcInv_sync_env
#assert_std3 sfSafeMvTcInv_rejects_null_ngPfx
#assert_std3 sfSafeMvTcInv_rejects_bad_c0
#assert_std3 lkDecodeModeVBlkInv_safe_local
#assert_std3 lkDecodeModeVBlkInv_sync_mvEnv
#assert_std3 lkDecodeModeVBlkBodyMidMem
#assert_std3 lkDecodeModeVBlkBodyInv
#assert_std3 lkDecodeModeVBlkInv_iff_body_sep_hooks
#assert_std3 lkDecodeModeVBlkBodyInv_safe_local
#assert_std3 lkDecodeModeVBlkBodyInv_sync_mvEnv
#assert_std3 lkDecodeModeVBlkBodyInv_mem_base
#assert_std3 lkSfCoreVmHdrMem
#assert_std3 lkSfCoreVmHdrMem_to_region48
#assert_std3 region48_to_lkSfCoreVmHdrMem
#assert_std3 sfPackWord64At
#assert_std3 sfPackTailBytesAux
#assert_std3 sfPackSmallSizedBytes
#assert_std3 sfPackLargeLimbs
#assert_std3 lkSfNatFromSizedBytesSpec
#assert_std3 lkSfNatFromSizedBytesSpec_mono
#assert_std3 lk_sf_nat_from_sized_bytes_wp
#assert_std3 lkSfCoreVmExecCbSpec
#assert_std3 lkSfCoreVmExecCbSpec_mono
#assert_std3 lk_sf_corevm_exec_cb_wp
#assert_std3 lkSfNatFromSizedBytesRealSpec
#assert_std3 lkSfNatFromSizedBytesRealSpec_mono
#assert_std3 lkSfCoreVmExecCbRealSpec
#assert_std3 lkSfCoreVmExecCbRealSpec_mono
#assert_std3 sfCanonΓL1_has_finish_mpz_limbs
#assert_std3 sfCanonΓL1_has_nat_from_sized_bytes
#assert_std3 sfCanonΓL1_has_corevm_exec_cb
#assert_std3 lkDecodeInv_as_roNat
#assert_std3 lkDecodeInv_nat_from_sized_bytes

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeBase
