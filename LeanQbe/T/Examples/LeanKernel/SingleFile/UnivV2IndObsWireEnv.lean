/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvMut
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs End-to-End Wire — Slot-Matching & Version-Incrementing Env Mutators
  (`SingleFile/UnivV2IndObsWireEnv`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2ObsWire_envAddConst_of_canon` (`0` Extern Hyps!):**
   conjoins `sfCanonΓL1_has_v2Obs_envAddConst_aligned` with `sfCanonΓL1_has_env_add_const_local`
   via `sfCanonΓL1_rtLive_all`, proving on real compiled `sfV2IndCanonPreEnv`:
   - `V2IndObsEnvTableAligned m' envData' (lkenvC.setConst ci)`,
   - `v2ObsEnvSlotsMatch H' envData' (lkenvC.setConst ci)`, AND
   - `envData'.ver = envData.ver + 1#64 ∨ envData'.ver = envData.ver + 2#64` on `arc = 0#32`!
2. **`v2ObsWire_envErase_of_canon` (`0` Extern Hyps!):**
   conjoins `sfCanonΓL1_has_v2Obs_envErase_aligned` with compiled `lk_env_erase_extCore_wp` via
   `sfCanonΓL1_rtLive_all`, proving on real compiled `sfV2IndCanonPreEnv`:
   - `V2IndObsEnvTableAligned m' envData' lkenv`,
   - `v2ObsEnvSlotsMatch H' envData' lkenv`, AND
   - `envData'.ver = envData.ver + 1#64`!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsWireEnv leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireEnv

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Abstract Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Environment Env.Spec Env.Decl Env.ProofsEnv Env.ProofsEnvMut
open Env.QuotProofs (lkCps)
open Kernel SimpleInductV2 Wp FullWpCanon FullWpEmbed FullWpL1Env FullWpL1Env2 FullWpL2Api
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivArenaTotalSafetyWpBase
open UnivArenaDriverWpBase (sfL1_has_of_sub_d2)
open UnivArenaDriverWpModeV (sfCanonΓL1_has_name_eq_ro)
open UnivAddDeclCoreWpTable (lkEnvFindSlot_some_props)
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2IndObsBase UnivV2IndObsHeader
open UnivV2IndObsStage1 (v2Obs_cell64_dom_eq)
open UnivV2IndObsStage4
open UnivV2IndObsCalleesCloseEnv
open UnivV2IndObsFieldBridgeBase UnivV2IndObsWireBase
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

private theorem we_cell64_eq {a v1 v2 : BitVec 64} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 a v1 ⋆ F1) m) (h2 : (cell64 a v2 ⋆ F2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem we_envFullMem_fields_eq {envRaw es1 cap1 len1 tombs1 ver1 up1 gen1
    es2 cap2 len2 tombs2 ver2 up2 gen2 : BitVec 64} {qi1 tl1 qi2 tl2 : BitVec 32}
    {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (lkEnvFullMem envRaw es1 cap1 len1 tombs1 qi1 tl1 ver1 up1 gen1 ⋆ F1) m)
    (h2 : (lkEnvFullMem envRaw es2 cap2 len2 tombs2 qi2 tl2 ver2 up2 gen2 ⋆ F2) m) :
    es1 = es2 ∧ cap1 = cap2 ∧ ver1 = ver2 := by
  unfold lkEnvFullMem lkEnvStructMem at h1 h2
  refine ⟨we_cell64_eq (F1 := cell64 (envRaw + 8#64) cap1 ⋆ cell64 (envRaw + 16#64) len1 ⋆
      cell64 (envRaw + 24#64) tombs1 ⋆ cell (t := i32) (envRaw + 32#64) qi1 ⋆
      cell (t := i32) (envRaw + 36#64) tl1 ⋆ cell64 (envRaw + 40#64) ver1 ⋆
      cell64 (envRaw + 48#64) up1 ⋆ cell64 (envRaw + 56#64) gen1 ⋆ F1)
      (F2 := cell64 (envRaw + 8#64) cap2 ⋆ cell64 (envRaw + 16#64) len2 ⋆
      cell64 (envRaw + 24#64) tombs2 ⋆ cell (t := i32) (envRaw + 32#64) qi2 ⋆
      cell (t := i32) (envRaw + 36#64) tl2 ⋆ cell64 (envRaw + 40#64) ver2 ⋆
      cell64 (envRaw + 48#64) up2 ⋆ cell64 (envRaw + 56#64) gen2 ⋆ F2)
      (by fperm h1) (by fperm h2),
    we_cell64_eq (F1 := cell64 envRaw es1 ⋆ cell64 (envRaw + 16#64) len1 ⋆
      cell64 (envRaw + 24#64) tombs1 ⋆ cell (t := i32) (envRaw + 32#64) qi1 ⋆
      cell (t := i32) (envRaw + 36#64) tl1 ⋆ cell64 (envRaw + 40#64) ver1 ⋆
      cell64 (envRaw + 48#64) up1 ⋆ cell64 (envRaw + 56#64) gen1 ⋆ F1)
      (F2 := cell64 envRaw es2 ⋆ cell64 (envRaw + 16#64) len2 ⋆
      cell64 (envRaw + 24#64) tombs2 ⋆ cell (t := i32) (envRaw + 32#64) qi2 ⋆
      cell (t := i32) (envRaw + 36#64) tl2 ⋆ cell64 (envRaw + 40#64) ver2 ⋆
      cell64 (envRaw + 48#64) up2 ⋆ cell64 (envRaw + 56#64) gen2 ⋆ F2)
      (by fperm h1) (by fperm h2),
    we_cell64_eq (F1 := cell64 envRaw es1 ⋆ cell64 (envRaw + 8#64) cap1 ⋆
      cell64 (envRaw + 16#64) len1 ⋆ cell64 (envRaw + 24#64) tombs1 ⋆
      cell (t := i32) (envRaw + 32#64) qi1 ⋆ cell (t := i32) (envRaw + 36#64) tl1 ⋆
      cell64 (envRaw + 48#64) up1 ⋆ cell64 (envRaw + 56#64) gen1 ⋆ F1)
      (F2 := cell64 envRaw es2 ⋆ cell64 (envRaw + 8#64) cap2 ⋆
      cell64 (envRaw + 16#64) len2 ⋆ cell64 (envRaw + 24#64) tombs2 ⋆
      cell (t := i32) (envRaw + 32#64) qi2 ⋆ cell (t := i32) (envRaw + 36#64) tl2 ⋆
      cell64 (envRaw + 48#64) up2 ⋆ cell64 (envRaw + 56#64) gen2 ⋆ F2)
      (by fperm h1) (by fperm h2)⟩

private theorem we_envSlots_eq {base : BitVec 64} {s1 s2 : List LkEnvSlot}
    {Q1 Q2 : Mem 64 → Prop} {m : Mem 64} (hl : s1.length = s2.length)
    (ha : (lkEnvSlots base s1 ⋆ Q1) m) (hb : (lkEnvSlots base s2 ⋆ Q2) m) : s1 = s2 := by
  induction s1 generalizing base s2 Q1 Q2 with
  | nil => cases s2 <;> simp at hl ⊢
  | cons a as ih =>
    cases s2 with
    | nil => simp at hl
    | cons b bs =>
      simp only [lkEnvSlots] at ha hb
      rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
      dsimp only [LkEnvSlot.atPtr] at ha hb
      have e0 : a0 = b0 := we_cell64_eq
        (F1 := cell64 (base + 8#64) a1 ⋆ cell64 (base + 16#64) a2 ⋆ cell64 (base + 24#64) a3 ⋆
          lkEnvSlots (base + 32#64) as ⋆ Q1)
        (F2 := cell64 (base + 8#64) b1 ⋆ cell64 (base + 16#64) b2 ⋆ cell64 (base + 24#64) b3 ⋆
          lkEnvSlots (base + 32#64) bs ⋆ Q2) (by fperm ha) (by fperm hb)
      have e1 : a1 = b1 := we_cell64_eq
        (F1 := cell64 base a0 ⋆ cell64 (base + 16#64) a2 ⋆ cell64 (base + 24#64) a3 ⋆
          lkEnvSlots (base + 32#64) as ⋆ Q1)
        (F2 := cell64 base b0 ⋆ cell64 (base + 16#64) b2 ⋆ cell64 (base + 24#64) b3 ⋆
          lkEnvSlots (base + 32#64) bs ⋆ Q2) (by fperm ha) (by fperm hb)
      have e2 : a2 = b2 := we_cell64_eq
        (F1 := cell64 base a0 ⋆ cell64 (base + 8#64) a1 ⋆ cell64 (base + 24#64) a3 ⋆
          lkEnvSlots (base + 32#64) as ⋆ Q1)
        (F2 := cell64 base b0 ⋆ cell64 (base + 8#64) b1 ⋆ cell64 (base + 24#64) b3 ⋆
          lkEnvSlots (base + 32#64) bs ⋆ Q2) (by fperm ha) (by fperm hb)
      have e3 : a3 = b3 := we_cell64_eq
        (F1 := cell64 base a0 ⋆ cell64 (base + 8#64) a1 ⋆ cell64 (base + 16#64) a2 ⋆
          lkEnvSlots (base + 32#64) as ⋆ Q1)
        (F2 := cell64 base b0 ⋆ cell64 (base + 8#64) b1 ⋆ cell64 (base + 16#64) b2 ⋆
          lkEnvSlots (base + 32#64) bs ⋆ Q2) (by fperm ha) (by fperm hb)
      subst e0 e1 e2 e3
      exact congrArg _ (ih (base := base + 32#64)
        (Q1 := cell64 base a0 ⋆ cell64 (base + 8#64) a1 ⋆ cell64 (base + 16#64) a2 ⋆
          cell64 (base + 24#64) a3 ⋆ Q1)
        (Q2 := cell64 base a0 ⋆ cell64 (base + 8#64) a1 ⋆ cell64 (base + 16#64) a2 ⋆
          cell64 (base + 24#64) a3 ⋆ Q2)
        (Nat.succ.inj hl) (by fperm ha) (by fperm hb))

private theorem we_l1_to_canon {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs}
    (hNotPre : nm ∉ sfV2IndPreFns.map Fn.name)
    (hL1 : sfCanonΓL1 lkSfRtLiveMod ro nm as bs xs m Q (fun _ _ _ _ => False)) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro nm as bs xs m Q
      (fun _ _ _ _ => False) := by
  have hDom : nm ∈ lkSfRtLiveMod.fns.map Fn.name := by
    unfold sfCanonΓL1 at hL1; generalize lkSfRtLiveMod.fns = fns at hL1 ⊢
    have hD : EnvDomSub (foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns)
        (fns.map Fn.name) := by
      simpa only [List.append_nil] using
        envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := fns) envDomSub_bot
    exact hD nm as bs xs m Q (fun _ _ _ _ => False) hL1
  have hBase : sfV2IndL1L2Base ro nm as bs xs m Q (fun _ _ _ _ => False) := Or.inl ⟨hDom, hL1⟩
  refine sfV2IndPreEnv_l1l2_le_canon deps api hL2Sub ro hL1Le hB128 nm as bs xs m Q _ ?_
  unfold sfV2IndPreEnv
  rw [foldFnEnv_eq_of_not_mem hNotPre]
  exact hBase

private theorem we_lkIncSpec_mono {xs : Tup Val [i64]} {m : Mem 64} {Q1 Q2 : Post []}
    (h : lkIncSpec xs m Q1 (fun _ _ _ _ => False)) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkIncSpec xs m Q2 (fun _ _ _ _ => False) := by
  rcases xs with ⟨o, ⟨⟩⟩; dsimp only [lkIncSpec] at h ⊢
  by_cases h0 : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨hdr, F, hm, hk⟩
    exact ⟨hdr, F, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

private theorem we_addConst_insertSlot {envRaw ciPtr nmPtr : BitVec 64} {H : LkHeapMap}
    {ci : LkConstInfo} {envData : LkDecodeEnvData} {addrs : List (BitVec 64)}
    {es1 cap1 len1 tombs1 ver1 : BitVec 64} {qi1 tl1 : BitVec 32} {up1 gen1 : BitVec 64}
    {slots1 : List LkEnvSlot} {R1 : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i32]}
    (hIncPair : ∀ {A : Mem 64 → Prop} {m0 : Mem 64},
      (A ⋆ lkHeapObjsMem H addrs ⋆ (fun _ => True)) m0 →
      lkIncSpec (nmPtr, ()) m0
        (fun () m1 => lkIncSpec (ciPtr, ()) m1
          (fun () m2 => ∃ R2, (A ⋆ R2) m2) (fun _ _ _ _ => False))
        (fun _ _ _ _ => False))
    (hcap1 : cap1 ≠ 0#64) (hpow1 : (cap1 &&& (cap1 - 1#64)) = 0#64)
    (hclt1 : cap1.toNat < 2 ^ 59) (hsl1 : slots1.length = cap1.toNat)
    (hRehIff : ∀ s, (s ∈ slots1 ∧ (s.state &&& 3#64) = 1#64) ↔
      (s ∈ envData.slots ∧ (s.state &&& 3#64) = 1#64))
    (hm1 : (lkEnvFullMem envRaw es1 cap1 len1 tombs1 qi1 tl1 ver1 up1 gen1 ⋆
      lkEnvSlots es1 slots1 ⋆ (lkHeapObjsMem H addrs ⋆ R1)) m1)
    (hFail : Q (1#32, ()) m1)
    (hQ : ∀ (es' cap' len' tombs' upEnv' upGen' : BitVec 64)
      (slots' : List LkEnvSlot) (R' : Mem 64 → Prop) (m' : Mem 64),
      slots'.length = cap'.toNat →
      (lkEnvFullMem envRaw es' cap' len' tombs' qi1 tl1 (ver1 + 1#64) upEnv' upGen' ⋆
        lkEnvSlots es' slots' ⋆ R') m' →
      (∀ s, (s ∈ slots' ∧ (s.state &&& 3#64) = 1#64) ↔
        s = ⟨nmPtr, ci.name.hash, ciPtr, 1#64⟩ ∨
        (s ∈ envData.slots ∧ (s.state &&& 3#64) = 1#64)) →
      Q (0#32, ()) m') :
    lkSfEnvInsertSlotWrap envRaw ciPtr nmPtr ci.name.hash 0#32 m1 Q := by
  dsimp only [lkSfEnvInsertSlotWrap, lkCps, lkEnvInsertSlotSpec, lkEnvInsertPhase2Spec]
  rw [ite_eq_left rfl]
  refine ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, up1, gen1, slots1,
    lkHeapObjsMem H addrs ⋆ R1, hcap1, hpow1, hclt1, hsl1, hm1, ?_⟩
  cases hfi : lkEnvFindInsertSlot slots1 (cap1 - 1#64) (ci.name.hash &&& (cap1 - 1#64))
      cap1 cap1 cap1.toNat with
  | none => exact hFail
  | some p =>
    rcases p with ⟨dst, reusedTomb⟩; dsimp only
    obtain ⟨hdstLt, hRtT, hRtF, _⟩ :=
      lkEnvFindInsertSlot_tombs_and_bag (name := nmPtr) (cinfo := ciPtr) hcap1 hpow1 hsl1 hfi
    have hOldNotUsed : ((slots1[dst.toNat]'hdstLt).state &&& 3#64) ≠ 1#64 := by
      cases reusedTomb
      · rw [(hRtF rfl).1]; decide
      · rw [(hRtT rfl).1]; decide
    intro m0 hm0
    have hT : ((lkEnvFullMem envRaw es1 cap1 len1 (if reusedTomb then tombs1 - 1#64 else tombs1)
        qi1 tl1 ver1 up1 gen1 ⋆ lkEnvSlots es1 slots1) ⋆
        (lkHeapObjsMem H addrs ⋆ (fun _ => True))) m0 := by
      have h1 : ((lkEnvFullMem envRaw es1 cap1 len1
          (if reusedTomb then tombs1 - 1#64 else tombs1) qi1 tl1 ver1 up1 gen1 ⋆
          lkEnvSlots es1 slots1) ⋆ (lkHeapObjsMem H addrs ⋆ R1)) m0 := by fperm hm0
      exact sep_mono_r (fun _ h => sep_mono_r (fun _ _ => trivial) h) h1
    refine we_lkIncSpec_mono
      (hIncPair (A := lkEnvFullMem envRaw es1 cap1 len1
        (if reusedTomb then tombs1 - 1#64 else tombs1) qi1 tl1 ver1 up1 gen1 ⋆
        lkEnvSlots es1 slots1) (by fperm hT))
      fun () my h2 =>
      we_lkIncSpec_mono h2 fun () mz ⟨R2, hm2⟩ => ⟨R2, by fperm hm2, fun m3 hm3 => ?_⟩
    refine hQ es1 cap1 (len1 + 1#64) _ up1 gen1
      (slots1.set dst.toNat ⟨nmPtr, ci.name.hash, ciPtr, 1#64⟩) R2 m3
      (by rw [List.length_set, hsl1]) hm3 fun s => ?_
    constructor
    · rintro ⟨hs, hu⟩
      obtain ⟨k0, hk0, rfl⟩ := List.mem_iff_getElem.mp hs
      rw [List.length_set] at hk0
      by_cases hkd : k0 = dst.toNat
      · subst hkd; rw [List.getElem_set_self]; exact Or.inl rfl
      · rw [List.getElem_set_ne (Ne.symm hkd)] at hu ⊢
        exact Or.inr ((hRehIff _).mp ⟨List.getElem_mem hk0, hu⟩)
    · intro h
      rcases h with rfl | hOld
      · exact ⟨by
          rw [List.mem_iff_getElem]
          exact ⟨dst.toNat, by simp [hdstLt], List.getElem_set_self (by simp [hdstLt])⟩,
          show (1#64 &&& 3#64) = 1#64 by decide⟩
      · obtain ⟨hs1, hu1⟩ := (hRehIff s).mpr hOld
        obtain ⟨k0, hk0, rfl⟩ := List.mem_iff_getElem.mp hs1
        have hne : k0 ≠ dst.toNat := fun heq => by subst heq; exact hOldNotUsed hu1
        exact ⟨by
          rw [List.mem_iff_getElem]
          exact ⟨k0, by simp [hk0], List.getElem_set_ne (Ne.symm hne) (by simp [hk0])⟩, hu1⟩

private theorem we_rehashInsertOne_len (mask : BitVec 64) (s : LkEnvSlot) :
    ∀ (fuel : Nat) (slots : List LkEnvSlot) (idx : BitVec 64),
      (lkEnvRehashInsertOne slots mask s idx fuel).length = slots.length
  | 0, _, _ => rfl
  | fuel + 1, slots, idx => by
    dsimp only [lkEnvRehashInsertOne]
    cases slots[idx.toNat]? with
    | none => rfl
    | some cur =>
      dsimp only
      by_cases hu : (cur.state &&& 3#64) = 1#64
      · rw [ite_eq_left hu]; exact we_rehashInsertOne_len mask s fuel slots _
      · rw [ite_eq_right hu, List.length_set]

private theorem we_rehashFold_len (newCap : BitVec 64) :
    ∀ (acc old : List LkEnvSlot), (lkEnvRehashFold newCap acc old).length = acc.length := by
  intro acc old; induction old generalizing acc with
  | nil => rfl
  | cons s tl ih =>
    dsimp only [lkEnvRehashFold]
    by_cases hu : (s.state &&& 3#64) = 1#64
    · rw [ite_eq_left hu, ih, we_rehashInsertOne_len]
    · rw [ite_eq_right hu]; exact ih _

private theorem we_addConst_rehash {rt envRaw ciPtr nmPtr newCap : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {ci : LkConstInfo} {envData : LkDecodeEnvData}
    {w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0} {Rw : Mem 64 → Prop} {oldAlloc : Nat}
    {m : Mem 64} {Q : Post [i32]}
    (hEnv : sfSafeEnvInv (H, ext) envRaw envData)
    (hQ1 : Q (1#32, ()) m)
    (hPreR : (envData.es = 0#64 ∨ (envData.slots.length = envData.cap.toNat ∧
        envData.cap.toNat * 32 ≤ oldAlloc ∧ oldAlloc ≤ 2 ^ 64 ∧
        lkEnvCountUsed envData.slots ≤ envData.len.toNat ∧ w.live envData.es = some oldAlloc)) ∧
      (MultiHeapInv rt w.regs w.live ⋆
        lkEnvFullMem envRaw envData.es envData.cap envData.len envData.tombs envData.qi envData.tl
          envData.ver 0#64 envData.upGen ⋆
        (if envData.es = 0#64 then emp
         else lkEnvSlots envData.es envData.slots ⋆
           region (envData.es + BitVec.ofNat 64 (envData.cap.toNat * 32))
             (oldAlloc - envData.cap.toNat * 32)) ⋆ Rw) m)
    (hFail : ∀ m2, Q (1#32, ()) m2)
    (hIns : ∀ {es1 cap1 len1 tombs1 up1 gen1 : BitVec 64}
      {slots1 : List LkEnvSlot} {R1 : Mem 64 → Prop} {m1 : Mem 64},
      cap1 ≠ 0#64 → (cap1 &&& (cap1 - 1#64)) = 0#64 → cap1.toNat < 2 ^ 59 →
      slots1.length = cap1.toNat →
      (∀ s, (s ∈ slots1 ∧ (s.state &&& 3#64) = 1#64) ↔
        (s ∈ envData.slots ∧ (s.state &&& 3#64) = 1#64)) →
      (lkEnvFullMem envRaw es1 cap1 len1 tombs1 envData.qi envData.tl
        (envData.ver + 1#64) up1 gen1 ⋆
        lkEnvSlots es1 slots1 ⋆ (Rw ⋆ R1)) m1 →
      lkSfEnvInsertSlotWrap envRaw ciPtr nmPtr ci.name.hash 0#32 m1 Q) :
    lkCps lkEnvRehashSpec (rt, envRaw, newCap, ()) (fun (ok, ()) m2 =>
      if ok = 0#64 then Q (1#32, ()) m2
      else lkSfEnvInsertSlotWrap envRaw ciPtr nmPtr ci.name.hash 0#32 m2 Q) m := by
  dsimp only [lkCps, lkEnvRehashSpec]
  by_cases hbad : newCap = 0#64 ∨ (newCap &&& (newCap - 1#64)) ≠ 0#64 ∨
      0x04000000 < newCap.toNat ∨ newCap.toNat ≤ envData.len.toNat
  · have hcell : ∃ R0, (cell64 (envRaw + 16#64) envData.len ⋆ R0) m := by
      have hm0 := hPreR.2; unfold lkEnvFullMem lkEnvStructMem at hm0
      exact ⟨MultiHeapInv rt w.regs w.live ⋆ cell64 envRaw envData.es ⋆
        cell64 (envRaw + 8#64) envData.cap ⋆ cell64 (envRaw + 24#64) envData.tombs ⋆
        cell (t := i32) (envRaw + 32#64) envData.qi ⋆ cell (t := i32) (envRaw + 36#64) envData.tl ⋆
        cell64 (envRaw + 40#64) envData.ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
        cell64 (envRaw + 56#64) envData.upGen ⋆
        (if envData.es = 0#64 then emp
         else lkEnvSlots envData.es envData.slots ⋆
           region (envData.es + BitVec.ofNat 64 (envData.cap.toNat * 32))
             (oldAlloc - envData.cap.toNat * 32)) ⋆ Rw, by fperm hm0⟩
    obtain ⟨R0, hR0⟩ := hcell
    refine ⟨envData.es, envData.cap, envData.len, envData.tombs, envData.qi, envData.tl,
      envData.ver, 0#64, envData.upGen, R0, ?_⟩
    rw [ite_eq_left hbad]; exact ⟨hR0, hQ1⟩
  · refine ⟨envData.es, envData.cap, envData.len, envData.tombs, envData.qi, envData.tl,
      envData.ver, 0#64, envData.upGen, Rw, ?_⟩
    rw [ite_eq_right hbad]
    have hnc0 : newCap ≠ 0#64 := fun h => hbad (Or.inl h)
    have hpow : (newCap &&& (newCap - 1#64)) = 0#64 :=
      Classical.not_not.mp fun h => hbad (Or.inr (Or.inl h))
    have hleMax : newCap.toNat ≤ 0x04000000 :=
      Nat.le_of_not_lt fun h => hbad (Or.inr (Or.inr (Or.inl h)))
    have hlenLt : envData.len.toNat < newCap.toNat :=
      Nat.lt_of_not_ge fun h => hbad (Or.inr (Or.inr (Or.inr h)))
    refine ⟨w.regs, w.live, envData.slots, oldAlloc, hPreR.1, hPreR.2,
      fun _ _ _ => hFail _,
      fun ne regs' newAlloc m1 _ _ _ _ _ _ _ hm1 => ?_⟩
    rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
    let finalSlots :=
      if envData.es = 0#64 then List.replicate newCap.toNat LkEnvSlot.empty
      else lkEnvRehashFold newCap (List.replicate newCap.toNat LkEnvSlot.empty) envData.slots
    have hRehProps : finalSlots.length = newCap.toNat ∧
        ∀ s, (s ∈ finalSlots ∧ (s.state &&& 3#64) = 1#64) ↔
          (s ∈ envData.slots ∧ (s.state &&& 3#64) = 1#64) := by
      by_cases hes : envData.es = 0#64
      · dsimp only [finalSlots]; rw [ite_eq_left hes]
        refine ⟨List.length_replicate, fun s => ?_⟩
        rw [(hEnv.2.1 hes).2.2.2.1]; constructor
        · rintro ⟨hs, hu⟩
          rw [(List.mem_replicate.mp hs).2] at hu; exact absurd hu (by decide)
        · rintro ⟨hs, _⟩; cases hs
      · dsimp only [finalSlots]; rw [ite_eq_right hes]
        have hcnt := (hEnv.2.2 hes).2.2.2.2.2.2.2.1
        have hPerm := lkEnvRehashFold_usedPerm hnc0 hpow (by omega : lkEnvCountUsed envData.slots <
          newCap.toNat)
        refine ⟨by rw [we_rehashFold_len, List.length_replicate], fun s => ?_⟩
        have hIff := hPerm.mem_iff (a := s)
        simpa only [sfEnvUsedSlots, List.mem_filter, beq_iff_eq] using hIff
    by_cases hes : envData.es = 0#64
    · simp only [hes, ↓reduceIte] at hm1
      have hProps0 := hRehProps; dsimp only [finalSlots] at hProps0; rw [ite_eq_left hes] at hProps0
      exact hIns (R1 := MultiHeapInv rt regs' (w.live.insert ne newAlloc) ⋆
        region (ne + BitVec.ofNat 64 (newCap.toNat * 32)) (newAlloc - newCap.toNat * 32))
        hnc0 hpow (by omega) hProps0.1 hProps0.2 (by fperm hm1)
    · simp only [hes, ↓reduceIte] at hm1
      have hProps0 := hRehProps; dsimp only [finalSlots] at hProps0
      rw [ite_eq_right hes] at hProps0
      exact hIns (R1 := MultiHeapInv rt regs' ((w.live.insert ne newAlloc).erase envData.es) ⋆
        region (ne + BitVec.ofNat 64 (newCap.toNat * 32)) (newAlloc - newCap.toNat * 32))
        hnc0 hpow (by omega) hProps0.1 hProps0.2 (by fperm hm1)

private theorem we_sfCanonΓL1_has_env_erase_extCore (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_erase"
      UnivV2CapstoneWireInd2EnvMut.lkEnvEraseExtCoreSpec := by
  have hO : List.Sublist [lk_dec] lkObj_fns := by
    have hf := List.filter_sublist (l := lkObj_fns) (p := fun f : Fn => f.name == "lk_dec")
    have heq : lkObj_fns.filter (fun f => f.name == "lk_dec") = [lk_dec] := by t_kernel_rfl
    rwa [heq] at hf
  have hN : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns := by
    have hf := List.filter_sublist (l := lkName_fns)
      (p := fun f : Fn => f.name == "lk_name_hash" || f.name == "lk_name_eq")
    have heq : lkName_fns.filter (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") =
        [lk_name_hash, lk_name_eq] := by t_kernel_rfl
    rwa [heq] at hf
  have hCore : List.Sublist [lk_dec, lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
    have h := FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) hO hN (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hEnvSub : List.Sublist [lk_env_erase] lkSfEnvLocalCore_fns := by
    have hf := List.filter_sublist (l := lkSfEnvLocalCore_fns)
      (p := fun f : Fn => f.name == "lk_env_erase")
    have heq : lkSfEnvLocalCore_fns.filter (fun f => f.name == "lk_env_erase") =
        [lk_env_erase] := by t_kernel_rfl
    rwa [heq] at hf
  have hSub : List.Sublist ([lk_dec, lk_name_hash, lk_name_eq] ++ [lk_env_erase])
      lkSfRtCoreEnv_fns := by
    have h1 := (hCore.trans (List.sublist_append_left _ Env.Decl.lkDecl_fns)).append hEnvSub
    dsimp only [lkSfRtCoreEnv_fns]
    exact h1.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))))))))))
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_name_hash, lk_name_eq])
    (f := lk_env_erase) hSub (by t_kernel_rfl) lk_env_erase_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      UnivV2CapstoneWireInd2EnvMut.lk_env_erase_extCore_wp _
        (sfCanonΓL1_has_name_hash ro hnd) (sfCanonΓL1_has_name_eq_ro ro hnd)
        (UnivArenaDriverWpBase.sfCanonΓL1_has_dec_ext_core ro hnd) xs m Q _ hs

private theorem we_envAddConst_ver_slots (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool envRaw ciPtr : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {ci : LkConstInfo} {envData : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64}
    (hrtNe : rt ≠ 0#64) (hEnv : sfSafeEnvInv (H, ext) envRaw envData)
    (hCi : LiveCInfoIn H ciPtr ci) (hCiR : HeapReach H (rcSupp R) ciPtr)
    (hInv : v2HeapInv H (bagAdd envData.bag R))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ F) m) :
    v2Call1 (sfCanonΓL1 lkSfRtLiveMod ro) "lk_env_add_const" [i64, i64, i64, i64] i32
      (rt, pool, envRaw, ciPtr, ())
      (fun arc m' => arc = 0#32 →
        ∃ (es' cap' len' tombs' ver' upEnv' upGen' nmPtr : BitVec 64)
          (slots' : List LkEnvSlot) (R' : Mem 64 → Prop),
          slots'.length = cap'.toNat ∧
          (ver' = envData.ver + 1#64 ∨ ver' = envData.ver + 2#64) ∧
          LiveNameIn H nmPtr ci.name ∧
          (lkEnvFullMem envRaw es' cap' len' tombs' envData.qi envData.tl ver' upEnv' upGen' ⋆
            lkEnvSlots es' slots' ⋆ R') m' ∧
          (∀ s, (s ∈ slots' ∧ (s.state &&& 3#64) = 1#64) ↔
            (s = ⟨nmPtr, ci.name.hash, ciPtr, 1#64⟩ ∨
              (s ∈ envData.slots ∧ (s.state &&& 3#64) = 1#64)))) m := by
  let Q : Post [i32] := fun (arc, ()) m' => arc = 0#32 →
    ∃ (es' cap' len' tombs' ver' upEnv' upGen' nmPtr : BitVec 64)
      (slots' : List LkEnvSlot) (R' : Mem 64 → Prop),
      slots'.length = cap'.toNat ∧
      (ver' = envData.ver + 1#64 ∨ ver' = envData.ver + 2#64) ∧
      LiveNameIn H nmPtr ci.name ∧
      (lkEnvFullMem envRaw es' cap' len' tombs' envData.qi envData.tl ver' upEnv' upGen' ⋆
        lkEnvSlots es' slots' ⋆ R') m' ∧
      (∀ s, (s ∈ slots' ∧ (s.state &&& 3#64) = 1#64) ↔
        (s = ⟨nmPtr, ci.name.hash, ciPtr, 1#64⟩ ∨
          (s ∈ envData.slots ∧ (s.state &&& 3#64) = 1#64)))
  refine ⟨Q, sfCanonΓL1_has_env_add_const_local ro hnd _ m Q _ ?_, fun _ _ h => h⟩
  dsimp only [lkSfEnvAddConstLocalSpec, lkSfEnvInsertCoreLocalSpec]
  have hmTZ : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      (envData.mem (H, ext) envRaw ⋆ F)) m := by fperm hm
  have hLh : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv hmTZ hInv.1.2.2.2.2.2.1
  have hCiRFull : HeapReach H (rcSupp (bagAdd envData.bag R)) ciPtr :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hCiR
  have hCiParts : ciPtr ≠ 0#64 ∧ isTaggedScalar ciPtr = false ∧
      ∃ (kind : BitVec 32) (nmPtr : BitVec 64),
        kind.toNat ≤ 7 ∧ LiveNameIn H nmPtr ci.name ∧
        HeapReach H (rcSupp (bagAdd envData.bag R)) nmPtr ∧
        (∀ (Q1 : Post [i32]), Q1 (kind, ()) m → lkCinfoKindSpec (ciPtr, ()) m Q1
          (fun _ _ _ _ => False)) ∧
        (∀ (Q2 : Post [i64]), Q2 (nmPtr, ()) m → lkCinfoCValFieldSpec 0 (ciPtr, ()) m Q2
          (fun _ _ _ _ => False)) := by
    have hCiSep : ∀ {tag : Nat} {valP : BitVec 64} {cv : LkConstantVal},
        LkTwoZoneCtor H LkPersistMap.empty ciPtr tag [valP] [] → tag ≤ 7 →
        (∃ (cvP : BitVec 64) (vs : List (BitVec 64)) (sc : List UInt8),
          LkTwoZoneCtor H LkPersistMap.empty valP 0 (cvP :: vs) sc ∧
          cv.Realizes H LkPersistMap.empty cvP) →
        ciPtr ≠ 0#64 ∧ isTaggedScalar ciPtr = false ∧
        ∃ (kind : BitVec 32) (nmPtr : BitVec 64),
          kind.toNat ≤ 7 ∧ LiveNameIn H nmPtr cv.name ∧
          HeapReach H (rcSupp (bagAdd envData.bag R)) nmPtr ∧
          (∀ Q1, Q1 (kind, ()) m → lkCinfoKindSpec (ciPtr, ()) m Q1 (fun _ _ _ _ => False)) ∧
          (∀ Q2, Q2 (nmPtr, ()) m → lkCinfoCValFieldSpec 0 (ciPtr, ()) m Q2
            (fun _ _ _ _ => False)) := by
      intro tag valP cv hciC htagLe ⟨cvP, vs, sc, hvalC, hcvR⟩
      rcases cv with ⟨nm, lps, ty⟩; rcases hcvR with ⟨nmP, lpP, tyP, hcvC, hnmL, _, _⟩
      have hvalR : HeapReach H (rcSupp (bagAdd envData.bag R)) valP :=
        TwoZoneReach.step hCiRFull (Or.inl ⟨tag, [valP], [], hciC, List.mem_cons_self⟩)
      have hcvR' : HeapReach H (rcSupp (bagAdd envData.bag R)) cvP :=
        TwoZoneReach.step hvalR (Or.inl ⟨0, cvP :: vs, sc, hvalC, List.mem_cons_self⟩)
      have hnmR : HeapReach H (rcSupp (bagAdd envData.bag R)) nmP :=
        TwoZoneReach.step hcvR' (Or.inl ⟨0, [nmP, lpP, tyP], [], hcvC, List.mem_cons_self⟩)
      rcases hciC with ⟨hciNe, hciNs, ⟨oCi, hoCi, htagCi, _, hpayCi⟩ | ⟨_, hp, _⟩⟩
      · rcases hvalC with ⟨_, _, ⟨oV, hoV, _, _, hpayV⟩ | ⟨_, hp, _⟩⟩
        · rcases hcvC with ⟨_, _, ⟨oCv, hoCv, _, _, hpayCv⟩ | ⟨_, hp, _⟩⟩
          · obtain ⟨F1, hF1⟩ := lkLiveHeapInv_obj_sep hLh hoCi
            obtain ⟨F2, hF2⟩ := lkLiveHeapInv_obj_sep hLh hoV
            obtain ⟨F3, hF3⟩ := lkLiveHeapInv_obj_sep hLh hoCv
            dsimp only [LkHeapObj.atPtr] at hF1 hF2 hF3
            rw [hpayCi] at hF1; rw [hpayV] at hF2; rw [hpayCv] at hF3
            dsimp only [LkObjPayload.atPtr] at hF1 hF2 hF3
            rw [array64_cons] at hF1 hF2 hF3
            rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hF1 hF2 hF3
            have htk : oCi.hdr.tag.setWidth 32 = BitVec.ofNat 32 tag := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_setWidth, htagCi, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]
            refine ⟨hciNe, hciNs, oCi.hdr.tag.setWidth 32, nmP,
              by rw [htk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact htagLe,
              hnmL, hnmR, fun Q1 hQ1 => ?_, fun Q2 hQ2 => ?_⟩
            · dsimp only [lkCinfoKindSpec, lkObjTagSpec]; rw [ite_eq_right (by rw [hciNs]; decide)]
              exact ⟨oCi.hdr, cell64 (ciPtr + 8#64) valP ⋆ array64 (ciPtr + 16#64) [] ⋆
                bytes (ciPtr + 16#64) [] ⋆
                region (ciPtr + BitVec.ofNat 64 (8 + 8)) (oCi.cap - (8 + 8)) ⋆ F1,
                by fperm hF1, hQ1⟩
            · refine ⟨valP, cvP, nmP,
                LeanObjHdr.bytesRep.atPtr ciPtr oCi.hdr ⋆ array64 (ciPtr + 16#64) [] ⋆
                  bytes (ciPtr + 16#64) [] ⋆
                  region (ciPtr + BitVec.ofNat 64 (8 + 8)) (oCi.cap - (8 + 8)) ⋆ F1,
                LeanObjHdr.bytesRep.atPtr valP oV.hdr ⋆ array64 (valP + 16#64) vs ⋆
                  bytes (valP + BitVec.ofNat 64 (8 + (vs.length + 1) * 8)) sc ⋆
                  region (valP + BitVec.ofNat 64 (8 + (vs.length + 1) * 8 + sc.length))
                    (oV.cap - (8 + (vs.length + 1) * 8 + sc.length)) ⋆ F2,
                LeanObjHdr.bytesRep.atPtr cvP oCv.hdr ⋆ array64 (cvP + 16#64) [lpP, tyP] ⋆
                  bytes (cvP + 32#64) [] ⋆
                  region (cvP + BitVec.ofNat 64 (8 + 24)) (oCv.cap - (8 + 24)) ⋆ F3,
                by fperm hF1, by fperm hF2, by fperm hF3, hQ2⟩
          · cases hp
        · cases hp
      · cases hp
    cases ci with
    | axInfo av =>
      rcases av with ⟨cv, _⟩; rcases hCi with ⟨vp, hc, cp, hvc, hcv⟩
      exact hCiSep hc (by decide) ⟨cp, [], _, hvc, hcv⟩
    | defnInfo dv =>
      rcases dv with ⟨cv, _, _, _, _⟩; rcases hCi with ⟨vp, hc, cp, _, _, _, hvc, hcv, _, _, _⟩
      exact hCiSep hc (by decide) ⟨cp, [_, _, _], _, hvc, hcv⟩
    | thmInfo tv =>
      rcases tv with ⟨cv, _, _⟩; rcases hCi with ⟨vp, hc, cp, _, _, hvc, hcv, _, _⟩
      exact hCiSep hc (by decide) ⟨cp, [_, _], _, hvc, hcv⟩
    | opaqueInfo ov =>
      rcases ov with ⟨cv, _, _, _⟩; rcases hCi with ⟨vp, hc, cp, _, _, hvc, hcv, _, _⟩
      exact hCiSep hc (by decide) ⟨cp, [_, _], _, hvc, hcv⟩
    | quotInfo qv =>
      rcases qv with ⟨cv, _⟩; rcases hCi with ⟨vp, hc, cp, hvc, hcv⟩
      exact hCiSep hc (by decide) ⟨cp, [], _, hvc, hcv⟩
    | inductInfo iv =>
      rcases iv with ⟨cv, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      rcases hCi with ⟨vp, hc, _, cp, _, _, _, _, _, hvc, hcv, _, _, _, _, _⟩
      exact hCiSep hc (by decide) ⟨cp, [_, _, _, _, _], _, hvc, hcv⟩
    | ctorInfo kv =>
      rcases kv with ⟨cv, _, _, _, _, _⟩
      rcases hCi with ⟨vp, hc, cp, _, _, _, _, hvc, hcv, _, _, _, _⟩
      exact hCiSep hc (by decide) ⟨cp, [_, _, _, _], _, hvc, hcv⟩
    | recInfo rv =>
      rcases rv with ⟨cv, _, _, _, _, _, _, _, _⟩
      rcases hCi with ⟨vp, hc, cp, _, _, _, _, _, _, hvc, hcv, _, _, _, _, _, _⟩
      exact hCiSep hc (by decide) ⟨cp, [_, _, _, _, _, _], _, hvc, hcv⟩
  obtain ⟨hCiNe, hCiNs, kind, nmPtr, hKindLe, hNmL, hNmR, hKindSp, hNmSp⟩ := hCiParts
  have hCond0 : ¬ (rt = 0#64 ∨ envRaw = 0#64 ∨ ciPtr = 0#64 ∨ isTaggedScalar ciPtr = true) := by
    rintro (rfl | h | h | h)
    · exact hrtNe rfl
    · exact hEnv.1 h
    · exact hCiNe h
    · rw [hCiNs] at h; cases h
  rw [ite_eq_right hCond0]
  refine hKindSp _ ?_; dsimp only
  rw [ite_eq_right (by omega : ¬ kind.toNat > 7)]
  refine hNmSp _ ?_; dsimp only
  have hNmNe : nmPtr ≠ 0#64 := v2_pos_liveName_ne_zero hNmL
  rw [ite_eq_right hNmNe]
  have hNmUp := v2Obs_upNameAt_of_twoZone hInv hmTZ hNmL hNmR
  have hNmObj : nmPtr = 0#64 ∨ isTaggedScalar nmPtr = true ∨ ∃ o, H nmPtr = some o := by
    cases hN : ci.name with
    | anonymous => rw [hN] at hNmL; exact Or.inr (Or.inl (by rw [hNmL]; decide))
    | str _ _ =>
      rw [hN] at hNmL; rcases hNmL with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
    | num _ _ =>
      rw [hN] at hNmL; rcases hNmL with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
  have hCiObj : ∃ o, H ciPtr = some o := by
    have extract : ∀ {t os sc}, LkTwoZoneCtor H LkPersistMap.empty ciPtr t os sc →
        ∃ o, H ciPtr = some o := fun hc => by
      rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
      · exact ⟨o, ho⟩
      · cases hp
    cases ci with
    | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _
      | ctorInfo _ | recInfo _ =>
      rcases hCi with ⟨_, hc, _⟩; exact extract hc
  obtain ⟨oCi, hoCi⟩ := hCiObj
  rcases sep_pure_l.mp hmTZ with ⟨_, hmTZ1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hmTZ1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ (envData.mem (H, ext) envRaw ⋆ F))) m)
  have hIncPair : ∀ {A : Mem 64 → Prop} {m0 : Mem 64},
      (A ⋆ lkHeapObjsMem H w.addrs ⋆ (fun _ => True)) m0 →
      lkIncSpec (nmPtr, ()) m0
        (fun () m1 => lkIncSpec (ciPtr, ()) m1
          (fun () m2 => ∃ R2, (A ⋆ R2) m2) (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) := by
    intro A m0 hm0
    have hCiMem : ciPtr ∈ w.addrs := (w.domH ciPtr).mp ⟨oCi, hoCi⟩
    have hIncCi : ∀ {P : Mem 64 → Prop} {mx : Mem 64},
        (P ⋆ LkHeapObj.atPtr ciPtr oCi ⋆ (fun _ => True)) mx →
        lkIncSpec (ciPtr, ()) mx (fun () my => ∃ R', (P ⋆ R') my) (fun _ _ _ _ => False) := by
      intro P mx hmx
      dsimp only [lkIncSpec]; rw [ite_eq_right (not_or.mpr ⟨hCiNe, by rw [hCiNs]; decide⟩)]
      dsimp only [LkHeapObj.atPtr] at hmx
      exact ⟨oCi.hdr, P ⋆ LkObjPayload.atPtr ciPtr oCi.cap oCi.pay ⋆ (fun _ => True),
        by fperm hmx, fun my hmy =>
        ⟨LeanObjHdr.bytesRep.atPtr ciPtr (lkIncRcN oCi.hdr 1) ⋆
          LkObjPayload.atPtr ciPtr oCi.cap oCi.pay ⋆ (fun _ => True), by fperm hmy⟩⟩
    dsimp only [lkIncSpec]
    by_cases hsc1 : nmPtr = 0#64 ∨ isTaggedScalar nmPtr = true
    · rw [ite_eq_left hsc1]
      rw [lkHeapObjsMem_split_mem H w.nd hCiMem hoCi] at hm0
      have h1 : (A ⋆ (LkHeapObj.atPtr ciPtr oCi ⋆
          (lkHeapObjsMem H (w.addrs.erase ciPtr) ⋆ (fun _ => True)))) m0 := by fperm hm0
      have h2 := sep_mono_r (Q' := LkHeapObj.atPtr ciPtr oCi ⋆ (fun _ => True))
        (fun _ h => sep_mono_r (Q' := fun _ => True) (fun _ _ => trivial) h) h1
      exact hIncCi (by fperm h2)
    · rw [ite_eq_right hsc1]
      rcases hNmObj with h0 | h1 | ⟨oNm, hoNm⟩
      · exact absurd (Or.inl h0) hsc1
      · exact absurd (Or.inr h1) hsc1
      · by_cases hEqP : nmPtr = ciPtr
        · rw [hEqP] at hoNm ⊢; rw [hoCi] at hoNm; cases hoNm
          rw [lkHeapObjsMem_split_mem H w.nd hCiMem hoCi] at hm0
          dsimp only [LkHeapObj.atPtr] at hm0
          refine ⟨oCi.hdr, A ⋆ LkObjPayload.atPtr ciPtr oCi.cap oCi.pay ⋆
            lkHeapObjsMem H (w.addrs.erase ciPtr) ⋆ (fun _ => True), by fperm hm0, fun my hmy => ?_⟩
          rw [ite_eq_right (not_or.mpr ⟨hCiNe, by rw [hCiNs]; decide⟩)]
          exact ⟨lkIncRcN oCi.hdr 1, A ⋆ LkObjPayload.atPtr ciPtr oCi.cap oCi.pay ⋆
            lkHeapObjsMem H (w.addrs.erase ciPtr) ⋆ (fun _ => True), by fperm hmy, fun mz hmz =>
            ⟨LeanObjHdr.bytesRep.atPtr ciPtr (lkIncRcN (lkIncRcN oCi.hdr 1) 1) ⋆
              LkObjPayload.atPtr ciPtr oCi.cap oCi.pay ⋆ lkHeapObjsMem H (w.addrs.erase ciPtr) ⋆
              (fun _ => True), by fperm hmz⟩⟩
        · have hNmMem : nmPtr ∈ w.addrs := (w.domH nmPtr).mp ⟨oNm, hoNm⟩
          have hCiIn1 : ciPtr ∈ w.addrs.erase nmPtr :=
            (List.mem_erase_of_ne (Ne.symm hEqP)).mpr hCiMem
          rw [lkHeapObjsMem_split_mem H w.nd hNmMem hoNm,
            lkHeapObjsMem_split_mem H (w.nd.erase _) hCiIn1 hoCi] at hm0
          dsimp only [LkHeapObj.atPtr] at hm0
          refine ⟨oNm.hdr, A ⋆ LkObjPayload.atPtr nmPtr oNm.cap oNm.pay ⋆
            LeanObjHdr.bytesRep.atPtr ciPtr oCi.hdr ⋆ LkObjPayload.atPtr ciPtr oCi.cap oCi.pay ⋆
            lkHeapObjsMem H ((w.addrs.erase nmPtr).erase ciPtr) ⋆ (fun _ => True),
            by fperm hm0, fun my hmy => ?_⟩
          rw [ite_eq_right (not_or.mpr ⟨hCiNe, by rw [hCiNs]; decide⟩)]
          exact ⟨oCi.hdr, A ⋆ LeanObjHdr.bytesRep.atPtr nmPtr (lkIncRcN oNm.hdr 1) ⋆
            LkObjPayload.atPtr nmPtr oNm.cap oNm.pay ⋆ LkObjPayload.atPtr ciPtr oCi.cap oCi.pay ⋆
            lkHeapObjsMem H ((w.addrs.erase nmPtr).erase ciPtr) ⋆ (fun _ => True),
            by fperm hmy, fun mz hmz =>
            ⟨LeanObjHdr.bytesRep.atPtr ciPtr (lkIncRcN oCi.hdr 1) ⋆
              LkObjPayload.atPtr ciPtr oCi.cap oCi.pay ⋆
              LeanObjHdr.bytesRep.atPtr nmPtr (lkIncRcN oNm.hdr 1) ⋆
              LkObjPayload.atPtr nmPtr oNm.cap oNm.pay ⋆
              lkHeapObjsMem H ((w.addrs.erase nmPtr).erase ciPtr) ⋆
              (fun _ => True), by fperm hmz⟩⟩
  have hAfter : lkSfEnvInsertAfterLocalSpec rt envRaw ciPtr nmPtr ci.name.hash 0#32 envData.cap
      envData.len envData.tombs m Q := by
    obtain ⟨mW, mRestW, huW, hdW, hwM, hRestW⟩ := sep_iff.mp hmW
    obtain ⟨mP, mEFW, huP, hdP, hPm, hEFW⟩ := sep_iff.mp hRestW
    obtain ⟨mEW, mFW, huEW, hdEW, hEmW, hFmW⟩ := sep_iff.mp hEFW
    let Rw : Mem 64 → Prop := lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ F
    let oldAlloc : Nat := if envData.es = 0#64 then 0 else allocCap (envData.cap.toNat * 32)
    have hPreR : (envData.es = 0#64 ∨ (envData.slots.length = envData.cap.toNat ∧
        envData.cap.toNat * 32 ≤ oldAlloc ∧ oldAlloc ≤ 2 ^ 64 ∧
        lkEnvCountUsed envData.slots ≤ envData.len.toNat ∧ w.live envData.es = some oldAlloc)) ∧
        (MultiHeapInv rt w.regs w.live ⋆
          lkEnvFullMem envRaw envData.es envData.cap envData.len envData.tombs envData.qi envData.tl
            envData.ver 0#64 envData.upGen ⋆
          (if envData.es = 0#64 then emp
           else lkEnvSlots envData.es envData.slots ⋆
             region (envData.es + BitVec.ofNat 64 (envData.cap.toNat * 32))
               (oldAlloc - envData.cap.toNat * 32)) ⋆ Rw) m := by
      unfold LkDecodeEnvData.mem at hEmW
      by_cases hes : envData.es = 0#64
      · rw [ite_eq_left hes] at hEmW
        refine ⟨Or.inl hes, ?_⟩
        rw [ite_eq_left hes]
        have t : (w.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆
            (lkEnvFullMem envRaw 0#64 envData.cap envData.len envData.tombs envData.qi envData.tl
              envData.ver 0#64 envData.upGen ⋆ F))) m :=
          sep_iff.mpr ⟨mW, mRestW, huW, hdW, hwM,
            sep_iff.mpr ⟨mP, mEFW, huP, hdP, hPm,
              sep_iff.mpr ⟨mEW, mFW, huEW, hdEW, hEmW.2.2, hFmW⟩⟩⟩
        unfold LkZoneCoreData.mem at t; rw [hes]; dsimp only [Rw]; fperm t
      · rw [ite_eq_right hes] at hEmW
        obtain ⟨_, _, _, hleAc, hfitAc, htok, hsl, hcnt, _, _, _, _, _⟩ := hEnv.2.2 hes
        rw [htok] at hEmW; rcases hEmW with ⟨_, hliveEs, hMemE⟩
        have hoa : oldAlloc = allocCap (envData.cap.toNat * 32) := by
          dsimp only [oldAlloc]; rw [ite_eq_right hes]
        refine ⟨Or.inr ⟨hsl, hoa ▸ hleAc, hoa ▸ hfitAc, by omega,
          hoa ▸ w.extra envData.es _ hliveEs.1⟩, ?_⟩
        rw [ite_eq_right hes, hoa]
        have t : (w.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆
            ((lkEnvFullMem envRaw envData.es envData.cap envData.len envData.tombs envData.qi
                envData.tl envData.ver 0#64 envData.upGen ⋆
              lkEnvSlots envData.es envData.slots ⋆
              lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
                (allocCap (envData.cap.toNat * 32))) ⋆ F))) m :=
          sep_iff.mpr ⟨mW, mRestW, huW, hdW, hwM,
            sep_iff.mpr ⟨mP, mEFW, huP, hdP, hPm,
              sep_iff.mpr ⟨mEW, mFW, huEW, hdEW, hMemE, hFmW⟩⟩⟩
        unfold LkZoneCoreData.mem at t; dsimp only [Rw, lkDecodeModel, lkDecodeRawSlack] at t ⊢
        fperm t
    have hDoRehash : ∀ (newCap : BitVec 64),
        lkCps lkEnvRehashSpec (rt, envRaw, newCap, ()) (fun (ok, ()) m2 =>
          if ok = 0#64 then Q (1#32, ()) m2
          else lkSfEnvInsertSlotWrap envRaw ciPtr nmPtr ci.name.hash 0#32 m2 Q) m :=
      fun newCap => we_addConst_rehash hEnv (fun h0 => absurd h0 (by decide)) hPreR
        (fun _ h0 => absurd h0 (by decide))
        fun {es1 cap1 len1 tombs1 up1 gen1 slots1 R1 m1}
          hcap1 hpow1 hclt1 hsl1 hRehIff hm1 =>
          we_addConst_insertSlot (ver1 := envData.ver + 1#64) (R1 := lkRtMetaMem rt w.rm ⋆
            lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
            LkPersistMem LkPersistMap.empty ⋆ F ⋆ R1) hIncPair hcap1 hpow1 hclt1 hsl1 hRehIff
            (by dsimp only [Rw] at hm1; fperm hm1)
            (fun h0 => absurd h0 (by decide))
            fun es' cap' len' tombs' upEnv' upGen' slots' R' m' hsl' hm' hIff _ =>
              ⟨es', cap', len', tombs', (envData.ver + 1#64) + 1#64, upEnv', upGen', nmPtr,
                slots', R', hsl', Or.inr (by rw [BitVec.add_assoc]; rfl), hNmL, hm', hIff⟩
    dsimp only [lkSfEnvInsertAfterLocalSpec]
    by_cases hc0 : envData.cap = 0#64
    · rw [ite_eq_left hc0]; exact hDoRehash 16#64
    · rw [ite_eq_right hc0]
      by_cases hre : (envData.cap * 3#64).ult ((envData.len + envData.tombs + 1#64) * 4#64) = true
      · rw [ite_eq_left hre]; exact hDoRehash _
      · rw [ite_eq_right hre]
        have hesNe : envData.es ≠ 0#64 := fun h => hc0 (hEnv.2.1 h).1
        obtain ⟨_, hpow, hclt, _, _, _, hsl, _, _, _, _, _, _⟩ := hEnv.2.2 hesNe
        have hm1 := hPreR.2; rw [ite_eq_right hesNe] at hm1
        exact we_addConst_insertSlot (ver1 := envData.ver) (R1 := MultiHeapInv rt w.regs w.live ⋆
          region (envData.es + BitVec.ofNat 64 (envData.cap.toNat * 32))
            (oldAlloc - envData.cap.toNat * 32) ⋆ lkRtMetaMem rt w.rm ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
          LkPersistMem LkPersistMap.empty ⋆ F) hIncPair hc0 hpow hclt hsl (fun _ => Iff.rfl)
          (by dsimp only [Rw] at hm1; fperm hm1)
          (fun h0 => absurd h0 (by decide))
          fun es' cap' len' tombs' upEnv' upGen' slots' R' m' hsl' hm' hIff _ =>
            ⟨es', cap', len', tombs', envData.ver + 1#64, upEnv', upGen', nmPtr, slots',
              R', hsl', Or.inl rfl, hNmL, hm', hIff⟩
  obtain ⟨mE, mRest, hu, hd, hEm, _⟩ := sep_iff.mp (by fperm hm :
    (envData.mem (H, ext) envRaw ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : envData.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hM0 : (lkEnvFullMem envRaw 0#64 envData.cap envData.len envData.tombs envData.qi
        envData.tl envData.ver 0#64 envData.upGen ⋆ Eq mRest) m :=
      sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩
    refine ⟨ci.name, hNmUp, envData.es, envData.cap, envData.len, envData.tombs, envData.qi,
      envData.tl, envData.ver, 0#64, envData.upGen, envData.slots, Eq mRest, ?_, ?_⟩
    · rw [ite_eq_right (fun h => h.2 hes), hes]; exact hM0
    · rw [ite_eq_right (fun h => h.2 hes)]; exact hAfter
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, _, hsnd, _, _⟩ := hEnv.2.2 hes
    rw [htok] at hEm; rcases hEm with ⟨_, _, hMemE⟩
    have hcapNe : envData.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    have hAll : (lkEnvFullMem envRaw envData.es envData.cap envData.len envData.tombs envData.qi
        envData.tl envData.ver 0#64 envData.upGen ⋆ lkEnvSlots envData.es envData.slots ⋆
        (lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
          (allocCap (envData.cap.toNat * 32)) ⋆ Eq mRest)) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, rfl⟩; fperm t
    have hMetaEx : ∃ kns, LkEnvSlotsMeta m envData.slots kns := by
      refine ⟨fun i => if hi : i < envData.slots.length then
        if hu : ((envData.slots[i]'hi).state &&& 3#64) = 1#64 then
          some (Classical.choose (hsnd _ (List.getElem_mem hi) hu))
        else none else none, fun i hi hu => ?_⟩
      simp only [dite_eq_left hi, dite_eq_left hu]
      let nm0 := Classical.choose (hsnd (envData.slots[i]'hi) (List.getElem_mem hi) hu)
      have hnm0 : LiveNameIn H (envData.slots[i]'hi).name nm0 :=
        (Classical.choose_spec (hsnd (envData.slots[i]'hi) (List.getElem_mem hi) hu)).choose_spec.1
      have hpos : 0 < bagAdd envData.bag R (envData.slots[i]'hi).name := by
        have hgo : ∀ (ss : List LkEnvSlot) (s : LkEnvSlot), s ∈ ss → (s.state &&& 3#64) = 1#64 →
            0 < bagOfEnvSlots ss s.name := by
          intro ss; induction ss with
          | nil => intro _ h; cases h
          | cons a tl ih =>
            intro s hs hst; dsimp only [bagOfEnvSlots]
            rcases List.mem_cons.mp hs with rfl | htl
            · rw [ite_eq_left hst]; unfold bagAdd bagSingle; simp only [↓reduceIte]; omega
            · split
              · have := ih s htl hst; unfold bagAdd; omega
              · exact ih s htl hst
        have hp := hgo envData.slots _ (List.getElem_mem hi) hu
        unfold bagAdd LkDecodeEnvData.bag; omega
      exact ⟨nm0, rfl, v2_pos_liveName_ne_zero hnm0,
        v2Obs_upNameAt_of_twoZone hInv hmTZ hnm0 (TwoZoneReach.root hpos)⟩
    obtain ⟨kns, hMeta⟩ := hMetaEx
    refine ⟨ci.name, hNmUp, envData.es, envData.cap, envData.len, envData.tombs, envData.qi,
      envData.tl, envData.ver, 0#64, envData.upGen, envData.slots,
      lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
        (allocCap (envData.cap.toNat * 32)) ⋆ Eq mRest, ?_, ?_⟩
    · rw [ite_eq_left ⟨hcapNe, hes⟩]; exact hAll
    · rw [ite_eq_left ⟨hcapNe, hes⟩]
      refine ⟨kns, hpow, hclt, hsl, hMeta, ?_⟩
      cases hfs : lkEnvFindSlot envData.slots kns ci.name.hash ci.name (envData.cap - 1#64)
          (ci.name.hash &&& (envData.cap - 1#64)) envData.cap.toNat with
      | some j => dsimp only; rw [ite_eq_left rfl]; intro h0; exact absurd h0 (by decide)
      | none => dsimp only; exact hAfter

private theorem we_envErase_ver_slots (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool envRaw nmPtr : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {nm : LkName} {ci : LkConstInfo} {envData : LkDecodeEnvData} {lkenv : LkEnv}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hCiNm : ci.name = nm) (hEnv : sfSafeEnvInv (H, ext) envRaw envData)
    (hNm : LiveNameIn H nmPtr nm) (hNmR : HeapReach H (rcSupp R) nmPtr)
    (hInv : v2HeapInv H (bagAdd envData.bag R))
    (hFr : LkExtFramed ext (envData.mem (H, ext) envRaw ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ F) m)
    (hAl : V2IndObsEnvTableAligned m envData (lkenv.setConst ci)) :
    v2Call1 (sfCanonΓL1 lkSfRtLiveMod ro) "lk_env_erase" [i64, i64, i64, i64] i32
      (rt, pool, envRaw, nmPtr, ())
      (fun _ m' =>
        ∃ (es' cap' len' tombs' upEnv' upGen' : BitVec 64) (qi' tl' : BitVec 32)
          (slots' : List LkEnvSlot) (H2 : LkHeapMap) (R' : Mem 64 → Prop),
          slots'.length = cap'.toNat ∧
          LkLiveHeapInv rt H2 m' ∧
          LkHeapLeOn (HeapReach H (rcSupp (bagAdd (bagOfEnvSlots slots') R))) H H2 ∧
          (lkEnvFullMem envRaw es' cap' len' tombs' qi' tl' (envData.ver + 1#64) upEnv' upGen' ⋆
            lkEnvSlots es' slots' ⋆ R') m' ∧
          ∀ s ∈ slots', (s.state &&& 3#64) = 1#64 → s ∈ envData.slots) m := by
  let Q : Post [i32] := fun _ m' =>
    ∃ (es' cap' len' tombs' upEnv' upGen' : BitVec 64) (qi' tl' : BitVec 32)
      (slots' : List LkEnvSlot) (H2 : LkHeapMap) (R' : Mem 64 → Prop),
      slots'.length = cap'.toNat ∧
      LkLiveHeapInv rt H2 m' ∧
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (bagOfEnvSlots slots') R))) H H2 ∧
      (lkEnvFullMem envRaw es' cap' len' tombs' qi' tl' (envData.ver + 1#64) upEnv' upGen' ⋆
        lkEnvSlots es' slots' ⋆ R') m' ∧
      ∀ s ∈ slots', (s.state &&& 3#64) = 1#64 → s ∈ envData.slots
  refine ⟨Q, we_sfCanonΓL1_has_env_erase_extCore ro hnd _ m Q _ ?_, fun _ _ h => h⟩
  have hMemTmp := (v2Obs_envTableAligned_iff_mem hEnv hInv hm).mp hAl
  have hInTmp : ∃ s ∈ envData.slots, (s.state &&& 3#64) = 1#64 ∧ LiveNameIn H s.name nm :=
    (hMemTmp nm).mpr (by rw [← hCiNm, v2Obs_lkenv_setConst_self_s4]; rfl)
  have hes : envData.es ≠ 0#64 := fun h0 => by
    rcases hInTmp with ⟨s, hs, _, _⟩; rw [(hEnv.2.1 h0).2.2.2.1] at hs; cases hs
  dsimp only [UnivV2CapstoneWireInd2EnvMut.lkEnvEraseExtCoreSpec]
  have hmTZ : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      (envData.mem (H, ext) envRaw ⋆ F)) m := by fperm hm
  have hNmRFull : HeapReach H (rcSupp (bagAdd envData.bag R)) nmPtr :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hNmR
  have hNmUp := v2Obs_upNameAt_of_twoZone hInv hmTZ hNm hNmRFull
  rw [ite_eq_right (not_or.mpr ⟨hEnv.1, hNmUp.ne_zero⟩)]
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by fperm hm :
    (envData.mem (H, ext) envRaw ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
  unfold LkDecodeEnvData.mem at hEm; rw [ite_eq_right hes] at hEm
  obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, hpwf, hsnd, _, _⟩ := hEnv.2.2 hes
  rw [htok] at hEm; rcases hEm with ⟨_, hliveEs, hMemE⟩
  have hcapNe : envData.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
  have hMetaEx : ∃ kns, LkEnvSlotsMeta m envData.slots kns ∧
      ∀ i (hi : i < envData.slots.length), ((envData.slots[i]'hi).state &&& 3#64) = 1#64 →
        ∀ nm0, kns i = some nm0 → LiveNameIn H (envData.slots[i]'hi).name nm0 := by
    refine ⟨fun i => if hi : i < envData.slots.length then
      if hu : ((envData.slots[i]'hi).state &&& 3#64) = 1#64 then
        some (Classical.choose (hsnd _ (List.getElem_mem hi) hu))
      else none else none, fun i hi hu => ?_, fun i hi hu nm0 hk => ?_⟩
    · simp only [dite_eq_left hi, dite_eq_left hu]
      let nm0 := Classical.choose (hsnd (envData.slots[i]'hi) (List.getElem_mem hi) hu)
      have hnm0 : LiveNameIn H (envData.slots[i]'hi).name nm0 :=
        (Classical.choose_spec (hsnd (envData.slots[i]'hi) (List.getElem_mem hi) hu)).choose_spec.1
      have hpos : 0 < bagAdd envData.bag R (envData.slots[i]'hi).name := by
        have hgo : ∀ (ss : List LkEnvSlot) (s : LkEnvSlot), s ∈ ss → (s.state &&& 3#64) = 1#64 →
            0 < bagOfEnvSlots ss s.name := by
          intro ss; induction ss with
          | nil => intro _ h; cases h
          | cons a tl ih =>
            intro s hs hst; dsimp only [bagOfEnvSlots]
            rcases List.mem_cons.mp hs with rfl | htl
            · rw [ite_eq_left hst]; unfold bagAdd bagSingle; simp only [↓reduceIte]; omega
            · split
              · have := ih s htl hst; unfold bagAdd; omega
              · exact ih s htl hst
        have hp := hgo envData.slots _ (List.getElem_mem hi) hu
        unfold bagAdd LkDecodeEnvData.bag; omega
      exact ⟨nm0, rfl, v2_pos_liveName_ne_zero hnm0,
        v2Obs_upNameAt_of_twoZone hInv hmTZ hnm0 (TwoZoneReach.root hpos)⟩
    · simp only [dite_eq_left hi, dite_eq_left hu, Option.some.injEq] at hk; subst hk
      exact (Classical.choose_spec (hsnd (envData.slots[i]'hi) (List.getElem_mem hi)
        hu)).choose_spec.1
  obtain ⟨kns, hMeta, hknsLive⟩ := hMetaEx
  let Rsl := lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
      (allocCap (envData.cap.toNat * 32)) ⋆ LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F
  have hAll : (lkEnvFullMem envRaw envData.es envData.cap envData.len envData.tombs envData.qi
      envData.tl envData.ver 0#64 envData.upGen ⋆ lkEnvSlots envData.es envData.slots ⋆ Rsl) m := by
    have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, hRest⟩; dsimp only [Rsl]; fperm t
  refine ⟨envData.es, envData.cap, envData.len, envData.tombs, envData.qi, envData.tl,
    envData.ver, 0#64, envData.upGen, Rsl, ?_⟩
  rw [ite_eq_right (not_or.mpr ⟨hcapNe, hes⟩)]
  refine ⟨envData.slots, kns, nm, hpow, hclt, hsl, hAll, hNmUp, hMeta, ?_⟩
  cases hfs : lkEnvFindSlot envData.slots kns nm.hash nm (envData.cap - 1#64)
      (nm.hash &&& (envData.cap - 1#64)) envData.cap.toNat with
  | none =>
    exfalso
    rcases hInTmp with ⟨s, hs, hu0, hLive0⟩
    exact lkEnvFindSlot_none_not_in hcapNe hpow hsl hpwf
      (fun s0 hs0 hu1 => let ⟨nm0, _, hn0, hh0, _, _⟩ := hsnd s0 hs0 hu1; ⟨nm0, hn0, hh0⟩)
      (fun i hi hu1 =>
        let ⟨nm0, hk0, _, _⟩ := hMeta i hi hu1; ⟨nm0, hk0, hknsLive i hi hu1 nm0 hk0⟩)
      hInv.1.1 hfs s hs hu0 hLive0
  | some j =>
    dsimp only
    obtain ⟨hj, hju, _, _⟩ := lkEnvFindSlot_some_props hfs
    have hgetBang : envData.slots[j]! = envData.slots[j]'hj := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    rw [hgetBang]
    obtain ⟨hsl', _, _, _, _, hbagEq⟩ := lkEnvEraseSlot_props hj hju hpwf
    let qi' :=
      if ((envData.slots[j]'hj).state &&& 0x0000000100000000#64) ≠ 0#64 then envData.qi &&& 1#32
      else envData.qi &&& 0x101#32
    let slots' := envData.slots.set j LkEnvSlot.tomb
    let Fenv1 := lkEnvFullMem envRaw envData.es envData.cap (envData.len - 1#64)
        (envData.tombs + 1#64) qi' envData.tl (envData.ver + 1#64) 0#64 envData.upGen ⋆
      lkEnvSlots envData.es slots' ⋆
      lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
        (allocCap (envData.cap.toNat * 32)) ⋆ F
    have hFr1 : LkExtFramed ext Fenv1 := by
      have h32 : ∀ (a : BitVec 64) (x1 x2 : BitVec 32) (P : Mem 64 → Prop) (q : BitVec 64)
          (ma : Mem 64), (cell (t := i32) a x2 ⋆ P) ma →
          (∀ mb, (cell (t := i32) a x1 ⋆ P) mb → q ∈ mb) → q ∈ ma :=
            fun a x1 x2 P q ma hma hmb => by
        obtain ⟨m1, mP, hu1, hd1, rfl, hP⟩ := sep_iff.mp hma
        have hmemIff : ∀ k, k ∈ (scalarToBytes i32 x1).At a ↔ k ∈ (scalarToBytes i32 x2).At a :=
          fun k => by simp [mem_At_iff, scalarToBytes, Ty.bytes, Int.toBytes_length]
        have hd' : ((scalarToBytes i32 x1).At a).inter mP = ∅ := by
          apply Std.ExtHashMap.ext_getElem?; intro k
          simp only [ExtHashMap.inter_eq, Std.ExtHashMap.getElem?_eq_none (by
            simp : k ∉ (∅ : Mem 64))]
          by_cases hk : k ∈ (scalarToBytes i32 x1).At a
          · have hk2 : k ∈ (scalarToBytes i32 x2).At a := (hmemIff k).mp hk
            have hn : k ∉ mP := fun h => by
              have hb : k ∈ ((scalarToBytes i32 x2).At a).inter mP := by
                rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk2, h⟩
              change ((scalarToBytes i32 x2).At a).inter mP = ∅ at hd1
              rw [hd1] at hb; exact absurd hb (by simp)
            exact Std.ExtHashMap.getElem?_eq_none (fun h => hn (ExtHashMap.mem_inter_iff.mp h).2)
          · exact Std.ExtHashMap.getElem?_eq_none (fun h => hk (ExtHashMap.mem_inter_iff.mp h).1)
        have hmem := hmb _ (sep_iff.mpr ⟨_, mP, rfl, hd', rfl, hP⟩)
        rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hmem
        exact hmem.imp (hmemIff q).mp id
      have hSlotsDom : ∀ {base : BitVec 64} {s1 s2 : List LkEnvSlot} {Rx : Mem 64 → Prop}
          {q : BitVec 64} {mx : Mem 64}, s1.length = s2.length → (lkEnvSlots base s2 ⋆ Rx) mx →
          (∀ my, (lkEnvSlots base s1 ⋆ Rx) my → q ∈ my) → q ∈ mx := by
        intro base s1; induction s1 generalizing base with
        | nil =>
          intro s2 _ _ _ hl hmx h0
          cases s2 with
          | nil => exact h0 _ hmx
          | cons _ _ => simp at hl
        | cons a as ih =>
          intro s2 Rx q mx hl hmx h0; cases s2 with
          | nil => simp at hl
          | cons b bs =>
            simp only [lkEnvSlots] at hmx
            rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
            dsimp only [LkEnvSlot.atPtr] at hmx
            exact v2Obs_cell64_dom_eq base a0 b0
              (F := cell64 (base + 8#64) b1 ⋆ cell64 (base + 16#64) b2 ⋆
                cell64 (base + 24#64) b3 ⋆ lkEnvSlots (base + 32#64) bs ⋆ Rx)
              mx (by fperm hmx) fun m1 hm1 =>
              v2Obs_cell64_dom_eq (base + 8#64) a1 b1
                (F := cell64 base a0 ⋆ cell64 (base + 16#64) b2 ⋆
                  cell64 (base + 24#64) b3 ⋆ lkEnvSlots (base + 32#64) bs ⋆ Rx)
                m1 (by fperm hm1) fun m2 hm2 =>
                v2Obs_cell64_dom_eq (base + 16#64) a2 b2
                  (F := cell64 base a0 ⋆ cell64 (base + 8#64) a1 ⋆
                    cell64 (base + 24#64) b3 ⋆ lkEnvSlots (base + 32#64) bs ⋆ Rx)
                  m2 (by fperm hm2) fun m3 hm3 =>
                  v2Obs_cell64_dom_eq (base + 24#64) a3 b3
                    (F := cell64 base a0 ⋆ cell64 (base + 8#64) a1 ⋆
                      cell64 (base + 16#64) a2 ⋆ lkEnvSlots (base + 32#64) bs ⋆ Rx)
                    m3 (by fperm hm3) fun m4 hm4 =>
                    ih (base := base + 32#64)
                      (Rx := cell64 base a0 ⋆ cell64 (base + 8#64) a1 ⋆
                        cell64 (base + 16#64) a2 ⋆ cell64 (base + 24#64) a3 ⋆ Rx)
                      (Nat.succ.inj hl) (by fperm hm4) fun m5 hm5 =>
                      h0 m5 (by simp only [lkEnvSlots, LkEnvSlot.atPtr]; fperm hm5)
      intro q c hqc mx hmx
      have hmx' : (lkEnvFullMem envRaw envData.es envData.cap (envData.len - 1#64)
          (envData.tombs + 1#64) qi' envData.tl (envData.ver + 1#64) 0#64 envData.upGen ⋆
          (lkEnvSlots envData.es slots' ⋆
           lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
             (allocCap (envData.cap.toNat * 32)) ⋆ F)) mx := by
        dsimp only [Fenv1] at hmx; fperm hmx
      unfold lkEnvFullMem lkEnvStructMem at hmx'
      exact v2Obs_cell64_dom_eq (envRaw + 16#64) envData.len (envData.len - 1#64)
        (F := cell64 envRaw envData.es ⋆ cell64 (envRaw + 8#64) envData.cap ⋆
          cell64 (envRaw + 24#64) (envData.tombs + 1#64) ⋆ cell (t := i32) (envRaw + 32#64) qi' ⋆
          cell (t := i32) (envRaw + 36#64) envData.tl ⋆
          cell64 (envRaw + 40#64) (envData.ver + 1#64) ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
          cell64 (envRaw + 56#64) envData.upGen ⋆ lkEnvSlots envData.es slots' ⋆
          lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
            (allocCap (envData.cap.toNat * 32)) ⋆ F) mx (by fperm hmx')
        fun m1 hm1 =>
        v2Obs_cell64_dom_eq (envRaw + 24#64) envData.tombs (envData.tombs + 1#64)
          (F := cell64 envRaw envData.es ⋆ cell64 (envRaw + 8#64) envData.cap ⋆
            cell64 (envRaw + 16#64) envData.len ⋆ cell (t := i32) (envRaw + 32#64) qi' ⋆
            cell (t := i32) (envRaw + 36#64) envData.tl ⋆
            cell64 (envRaw + 40#64) (envData.ver + 1#64) ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
            cell64 (envRaw + 56#64) envData.upGen ⋆ lkEnvSlots envData.es slots' ⋆
            lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
              (allocCap (envData.cap.toNat * 32)) ⋆ F) m1 (by fperm hm1)
          fun m2 hm2 =>
          h32 (envRaw + 32#64) envData.qi qi'
            (cell64 envRaw envData.es ⋆ cell64 (envRaw + 8#64) envData.cap ⋆
              cell64 (envRaw + 16#64) envData.len ⋆ cell64 (envRaw + 24#64) envData.tombs ⋆
              cell (t := i32) (envRaw + 36#64) envData.tl ⋆
              cell64 (envRaw + 40#64) (envData.ver + 1#64) ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
              cell64 (envRaw + 56#64) envData.upGen ⋆ lkEnvSlots envData.es slots' ⋆
              lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
                (allocCap (envData.cap.toNat * 32)) ⋆ F) q m2 (by fperm hm2) fun m3 hm3 =>
            v2Obs_cell64_dom_eq (envRaw + 40#64) envData.ver (envData.ver + 1#64)
              (F := cell64 envRaw envData.es ⋆ cell64 (envRaw + 8#64) envData.cap ⋆
                cell64 (envRaw + 16#64) envData.len ⋆ cell64 (envRaw + 24#64) envData.tombs ⋆
                cell (t := i32) (envRaw + 32#64) envData.qi ⋆
                cell (t := i32) (envRaw + 36#64) envData.tl ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
                cell64 (envRaw + 56#64) envData.upGen ⋆ lkEnvSlots envData.es slots' ⋆
                lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
                  (allocCap (envData.cap.toNat * 32)) ⋆ F) m3 (by fperm hm3)
              fun m4 hm4 =>
              hSlotsDom (Rx := cell64 envRaw envData.es ⋆ cell64 (envRaw + 8#64) envData.cap ⋆
                cell64 (envRaw + 16#64) envData.len ⋆ cell64 (envRaw + 24#64) envData.tombs ⋆
                cell (t := i32) (envRaw + 32#64) envData.qi ⋆
                cell (t := i32) (envRaw + 36#64) envData.tl ⋆ cell64 (envRaw + 40#64) envData.ver ⋆
                cell64 (envRaw + 48#64) 0#64 ⋆ cell64 (envRaw + 56#64) envData.upGen ⋆
                lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
                  (allocCap (envData.cap.toNat * 32)) ⋆ F) hsl'.symm (by fperm hm4) fun m5 hm5 =>
                hFr q c hqc m5 (sep_mono (P := lkEnvFullMem envRaw envData.es envData.cap
                  envData.len envData.tombs envData.qi envData.tl envData.ver 0#64 envData.upGen ⋆
                  lkEnvSlots envData.es envData.slots ⋆
                  lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
                    (allocCap (envData.cap.toNat * 32))) (fun _ hE0 => by
                  unfold LkDecodeEnvData.mem; rw [ite_eq_right hes, htok]
                  exact ⟨hsl, hliveEs, hE0⟩) (by unfold lkEnvFullMem lkEnvStructMem; fperm hm5))
    have hBagSplit : bagAdd envData.bag R =
        rcAdd1 (rcAdd1 (bagAdd (bagOfEnvSlots slots') R) (envData.slots[j]'hj).cinfo)
          (envData.slots[j]'hj).name := by
      dsimp only [LkDecodeEnvData.bag, slots']; rw [hbagEq]
      funext q; unfold bagAdd bagSingle rcAdd1
      by_cases h1 : q = (envData.slots[j]'hj).name <;>
        by_cases h2 : q = (envData.slots[j]'hj).cinfo <;> simp [h1, h2] <;> omega
    intro m1 hm1
    refine v2HeapInv_dec hFr1 (hBagSplit ▸ hInv)
      (by dsimp only [Rsl, Fenv1, slots'] at hm1 ⊢; fperm hm1)
      fun _ H1 m2 hle1 _ hInv1 hm2 => ?_
    refine v2HeapInv_dec hFr1 hInv1 hm2 fun _ H2 m3 hle2 _ hInv2 hm3 => ?_
    have hle02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (bagOfEnvSlots slots') R))) H H2 :=
      lkHeapLeOn_reach_trans
        (hle1.anti fun _ hr => heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, rcAdd1] at hq ⊢; omega) hr) hle2
    refine ⟨envData.es, envData.cap, envData.len - 1#64, envData.tombs + 1#64, 0#64,
      envData.upGen, qi', envData.tl, slots', H2,
      LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
        lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
          (allocCap (envData.cap.toNat * 32)) ⋆ F,
      by rw [hsl', hsl],
      lkTwoZoneExt_to_liveHeapInv (F := Fenv1) (by fperm hm3) hInv2.1.2.2.2.2.2.1, hle02,
      by dsimp only [Fenv1] at hm3; fperm hm3, fun s hs hu => ?_⟩
    obtain ⟨k0, hk0, rfl⟩ := List.mem_iff_getElem.mp hs
    rw [List.length_set] at hk0
    by_cases hkj : k0 = j
    · subst hkj; rw [List.getElem_set_self] at hu; exact absurd hu (by decide)
    · rw [List.getElem_set_ne (Ne.symm hkj)]; exact List.getElem_mem hk0

public section

/-- **Compiled Slot-Matching & Version-Incrementing `lk_env_add_const`
(`v2ObsWire_envAddConst_of_canon`, `0` Extern Hyps!):**
conjoins `sfCanonΓL1_has_v2Obs_envAddConst_aligned` with `we_envAddConst_ver_slots` via
`sfCanonΓL1_rtLive_all`, proving on real `sfV2IndCanonPreEnv`:
1. `V2IndObsEnvTableAligned m' envData' (lkenvC.setConst ci)`,
2. `v2ObsEnvSlotsMatch H' envData' (lkenvC.setConst ci)`, AND
3. `envData'.ver = envData.ver + 1#64 ∨ envData'.ver = envData.ver + 2#64` on `arc = 0#32`! -/
theorem v2ObsWire_envAddConst_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {rt pool envRaw ciPtr : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {ci : LkConstInfo} {envData : LkDecodeEnvData} {lkenvC : LkEnv}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hrtNe : rt ≠ 0#64) (hEnv : sfSafeEnvInv (H, ext) envRaw envData)
    (hAr : v2EnvRecArityOk (H, ext) envData)
    (hRecAr : ∀ rv, ci = .recInfo rv →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hCi : LiveCInfoIn H ciPtr ci) (hCiR : HeapReach H (rcSupp R) ciPtr)
    (hInv : v2HeapInv H (bagAdd envData.bag R))
    (hSp : v2EnvExtSplit ext envRaw envData F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ F) m)
    (hAl : V2IndObsEnvTableAligned m envData lkenvC)
    (hMatch : v2ObsEnvSlotsMatch H envData lkenvC) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_env_add_const" [i64, i64, i64, i64] i32 (rt, pool, envRaw, ciPtr, ())
      (fun arc m' => ∃ H' ext' envData',
        H ⊆_heap H' ∧
        (∀ q c, (∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) ∧
        (∀ q c, ext' q = some c →
          (envData'.es ≠ 0#64 ∧ q = envData'.es) ∨
          ((envData.es ≠ 0#64 → q ≠ envData.es) ∧ ext q = some c)) ∧
        sfSafeEnvInv (H', ext') envRaw envData' ∧ v2EnvRecArityOk (H', ext') envData' ∧
        v2HeapInv H' (bagAdd envData'.bag R) ∧
        LkExtFramed ext' (envData'.mem (H', ext') envRaw ⋆ F) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ envData'.mem (H', ext') envRaw ⋆ F) m' ∧
        (arc = 0#32 →
          (envData'.ver = envData.ver + 1#64 ∨ envData'.ver = envData.ver + 2#64) ∧
          V2IndObsEnvTableAligned m' envData' (lkenvC.setConst ci) ∧
          v2ObsEnvSlotsMatch H' envData' (lkenvC.setConst ci) ∧
          envData'.qi = envData.qi ∧ envData'.tl = envData.tl)) m := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hConjL1 : v2ObsEnvConj (sfCanonΓL1 lkSfRtLiveMod ro) :=
    v2ObsEnvAll_to_conj (sfCanonΓL1_postMono lkSfRtLiveMod ro) (sfCanonΓL1_rtLive_all ro)
  have h1 := sfCanonΓL1_has_v2Obs_envAddConst_aligned (pool := pool) ro hnd hrtNe hEnv hAr hRecAr
    hCi hCiR hInv hSp hm hAl
  have h2 := we_envAddConst_ver_slots (pool := pool) ro hnd hrtNe hEnv hCi hCiR hInv hm
  obtain ⟨Q, hQ, hk⟩ := v2Obs_call1_conj hConjL1 h1 h2
  refine ⟨Q, we_l1_to_canon deps api hL2Sub ro hL1Le hB128 (by decide) hQ, fun r m' hq => ?_⟩
  obtain ⟨⟨H', ext', d', hSub, hKeep, hExtNew, hEnv', hAr', hInv', hFr', hm', hAl'⟩, hVerSl⟩ :=
    hk r m' hq
  refine ⟨H', ext', d', hSub, hKeep, hExtNew, hEnv', hAr', hInv', hFr', hm', fun h0 => ?_⟩
  obtain ⟨es', cap', len', tombs', ver', upEnv', upGen', nmPtr, slots', R', hSlLen',
    hVerOk, hNmL, hmVer, hSlotsIff⟩ := hVerSl h0
  have hes'Ne : d'.es ≠ 0#64 := by
    intro hes0
    have hAl0 := hAl' h0; unfold V2IndObsEnvTableAligned at hAl0
    rw [ite_eq_right (fun h => h.2 hes0)] at hAl0
    have hNone := hAl0 ci.name; rw [v2Obs_lkenv_setConst_self_s4] at hNone; cases hNone
  obtain ⟨mE, mR, hu, hd, hEm, hRm⟩ := sep_iff.mp (by fperm hm' :
    (d'.mem (H', ext') envRaw ⋆ (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ F)) m')
  unfold LkDecodeEnvData.mem at hEm
  rw [ite_eq_right hes'Ne, (hEnv'.2.2 hes'Ne).2.2.2.2.2.1] at hEm
  have hM := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
  obtain ⟨hEsEq, hCapEq, hVerEq⟩ := we_envFullMem_fields_eq
    (F1 := lkEnvSlots d'.es d'.slots ⋆ lkDecodeModel.rawSlack d'.es (d'.cap.toNat * 32)
      (allocCap (d'.cap.toNat * 32)) ⋆ (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ F))
    (F2 := lkEnvSlots es' slots' ⋆ R') (by fperm hM) (by fperm hmVer)
  have hEq32 : ∀ {a : BitVec 64} {v1 v2 : BitVec 32} {G1 G2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ G1) m' → (cell (t := i32) a v2 ⋆ G2) m' → v1 = v2 :=
    fun h1 h2 => v2Obs_cell_eq_of_sep (t := i32) h1 h2 (by decide) fun x y hxy => by
      have h := congrArg (scalarFromBytes i32) hxy
      rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h
  have hQiEq : d'.qi = envData.qi :=
    hEq32 (by unfold lkEnvFullMem lkEnvStructMem at hM; fperm hM)
      (by unfold lkEnvFullMem lkEnvStructMem at hmVer; fperm hmVer)
  have hTlEq : d'.tl = envData.tl :=
    hEq32 (by unfold lkEnvFullMem lkEnvStructMem at hM; fperm hM)
      (by unfold lkEnvFullMem lkEnvStructMem at hmVer; fperm hmVer)
  have hSlotsEq : d'.slots = slots' :=
    we_envSlots_eq (by rw [(hEnv'.2.2 hes'Ne).2.2.2.2.2.2.1, hCapEq, hSlLen'])
      (Q1 := lkEnvFullMem envRaw d'.es d'.cap d'.len d'.tombs d'.qi d'.tl d'.ver 0#64 d'.upGen ⋆
        lkDecodeModel.rawSlack d'.es (d'.cap.toNat * 32) (allocCap (d'.cap.toNat * 32)) ⋆
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ F))
      (Q2 := lkEnvFullMem envRaw es' cap' len' tombs' envData.qi envData.tl ver' upEnv' upGen' ⋆
        R') (by fperm hM) (by rw [hEsEq]; fperm hmVer)
  refine ⟨hVerEq ▸ hVerOk, hAl' h0, fun s hs hu nm' ci' hnm' hci' => ?_, hQiEq, hTlEq⟩
  have hs' : s ∈ slots' := hSlotsEq ▸ hs
  rcases (hSlotsIff s).mp ⟨hs', hu⟩ with rfl | ⟨hs0, hu0⟩
  · have hEqN := liveNameIn_func hInv'.1.1 (liveNameIn_mono hSub hNmL) hnm'
    have hEqC := liveCInfoIn_func hInv'.1.1 (liveCInfoIn_mono hSub hCi) hci'
    subst hEqN; subst hEqC; exact v2Obs_lkenv_setConst_self_s4
  · by_cases hes0 : envData.es = 0#64
    · rw [(hEnv.2.1 hes0).2.2.2.1] at hs0; cases hs0
    · obtain ⟨nm0, ci0, hnm0, _, hci0, _⟩ :=
        (hEnv.2.2 hes0).2.2.2.2.2.2.2.2.2.2.1 s hs0 hu0
      have hEqN := liveNameIn_func hInv'.1.1 (liveNameIn_mono hSub hnm0) hnm'
      have hEqC := liveCInfoIn_func hInv'.1.1 (liveCInfoIn_mono hSub hci0) hci'
      subst hEqN; subst hEqC
      by_cases hEqNm : nm0 = ci.name
      · subst hEqNm
        have hUniq := (hEnv'.2.2 hes'Ne).2.2.2.2.2.2.2.2.2.2.2.2
        have hNewIn : ⟨nmPtr, ci.name.hash, ciPtr, 1#64⟩ ∈ d'.slots := by
          rw [hSlotsEq]; exact ((hSlotsIff _).mpr (Or.inl rfl)).1
        obtain ⟨i1, hi1, hs1Eq⟩ := List.mem_iff_getElem.mp hs
        obtain ⟨i2, hi2, hs2Eq⟩ := List.mem_iff_getElem.mp hNewIn
        have hiEq : i1 = i2 := hUniq i1 i2 hi1 hi2 (by rw [hs1Eq]; exact hu0)
          (by rw [hs2Eq]; show (1#64 &&& 3#64) = 1#64; decide) ci.name (by rw [hs1Eq]; exact hnm')
          (by rw [hs2Eq]; exact liveNameIn_mono hSub hNmL)
        subst hiEq
        have hcEq : s.cinfo = ciPtr := congrArg LkEnvSlot.cinfo (hs1Eq.symm.trans hs2Eq)
        have hEqC' := liveCInfoIn_func hInv'.1.1 (liveCInfoIn_mono hSub hCi)
          (by rw [← hcEq]; exact hci')
        subst hEqC'; exact v2Obs_lkenv_setConst_self_s4
      · rw [v2Obs_lkenv_setConst_ne_s4 hEqNm]
        exact hMatch s hs0 hu0 nm0 ci0 hnm0 hci0

/-- **Compiled Slot-Matching & Version-Incrementing `lk_env_erase`
(`v2ObsWire_envErase_of_canon`, `0` Extern Hyps!):**
conjoins `sfCanonΓL1_has_v2Obs_envErase_aligned` with `we_envErase_ver_slots` via
`sfCanonΓL1_rtLive_all`, proving on real `sfV2IndCanonPreEnv`:
1. `V2IndObsEnvTableAligned m' envData' lkenv`,
2. `v2ObsEnvSlotsMatch H' envData' lkenv`, AND
3. `envData'.ver = envData.ver + 1#64`! -/
theorem v2ObsWire_envErase_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {rt pool envRaw nmPtr : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {nm : LkName} {ci : LkConstInfo} {envData : LkDecodeEnvData} {lkenv : LkEnv}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hCiNm : ci.name = nm) (hAbs : lkenv.find? nm = none)
    (hEnv : sfSafeEnvInv (H, ext) envRaw envData)
    (hAr : v2EnvRecArityOk (H, ext) envData)
    (hNm : LiveNameIn H nmPtr nm) (hNmR : HeapReach H (rcSupp R) nmPtr)
    (hInv : v2HeapInv H (bagAdd envData.bag R))
    (hFr : LkExtFramed ext (envData.mem (H, ext) envRaw ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ F) m)
    (hAl : V2IndObsEnvTableAligned m envData (lkenv.setConst ci))
    (hMatch : v2ObsEnvSlotsMatch H envData (lkenv.setConst ci)) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_env_erase" [i64, i64, i64, i64] i32 (rt, pool, envRaw, nmPtr, ())
      (fun _ m' => ∃ H' envData',
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧
        envData'.es = envData.es ∧ envData'.ver = envData.ver + 1#64 ∧
        sfSafeEnvInv (H', ext) envRaw envData' ∧ v2EnvRecArityOk (H', ext) envData' ∧
        v2HeapInv H' (bagAdd envData'.bag R) ∧
        LkExtFramed ext (envData'.mem (H', ext) envRaw ⋆ F) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ envData'.mem (H', ext) envRaw ⋆ F) m' ∧
        V2IndObsEnvTableAligned m' envData' lkenv ∧
        v2ObsEnvSlotsMatch H' envData' lkenv) m := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hConjL1 : v2ObsEnvConj (sfCanonΓL1 lkSfRtLiveMod ro) :=
    v2ObsEnvAll_to_conj (sfCanonΓL1_postMono lkSfRtLiveMod ro) (sfCanonΓL1_rtLive_all ro)
  have h1 := sfCanonΓL1_has_v2Obs_envErase_aligned (pool := pool) ro hnd hCiNm hAbs hEnv hAr hNm
    hNmR hInv hFr hm hAl
  have h2 := we_envErase_ver_slots (pool := pool) ro hnd hCiNm hEnv hNm hNmR hInv hFr hm hAl
  obtain ⟨Q, hQ, hk⟩ := v2Obs_call1_conj hConjL1 h1 h2
  refine ⟨Q, we_l1_to_canon deps api hL2Sub ro hL1Le hB128 (by decide) hQ, fun r m' hq => ?_⟩
  obtain ⟨⟨H', d', hLe, hesEq, hEnv', hAr', hInv', hFr', hm', hAl'⟩,
    ⟨es', cap', len', tombs', upEnv', upGen', qi', tl', slots', H2, R', hSlLen', hLh2, hle02,
      hmVer, hSubSl⟩⟩ := hk r m' hq
  have hMemTmp := (v2Obs_envTableAligned_iff_mem hEnv hInv hm).mp hAl
  have hInTmp : ∃ s ∈ envData.slots, (s.state &&& 3#64) = 1#64 ∧ LiveNameIn H s.name nm :=
    (hMemTmp nm).mpr (by rw [← hCiNm, v2Obs_lkenv_setConst_self_s4]; rfl)
  have hesNe : envData.es ≠ 0#64 := fun h0 => by
    rcases hInTmp with ⟨s, hs, _, _⟩; rw [(hEnv.2.1 h0).2.2.2.1] at hs; cases hs
  have hes'Ne : d'.es ≠ 0#64 := hesEq ▸ hesNe
  obtain ⟨mE, mR, hu, hd, hEm, hRm⟩ := sep_iff.mp (by fperm hm' :
    (d'.mem (H', ext) envRaw ⋆ (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F)) m')
  unfold LkDecodeEnvData.mem at hEm
  rw [ite_eq_right hes'Ne, (hEnv'.2.2 hes'Ne).2.2.2.2.2.1] at hEm
  have hM := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
  obtain ⟨hEsEq', hCapEq', hVerEq⟩ := we_envFullMem_fields_eq
    (F1 := lkEnvSlots d'.es d'.slots ⋆ lkDecodeModel.rawSlack d'.es (d'.cap.toNat * 32)
      (allocCap (d'.cap.toNat * 32)) ⋆ (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F))
    (F2 := lkEnvSlots es' slots' ⋆ R') (by fperm hM) (by fperm hmVer)
  have hSlotsEq : d'.slots = slots' :=
    we_envSlots_eq (by rw [(hEnv'.2.2 hes'Ne).2.2.2.2.2.2.1, hCapEq', hSlLen'])
      (Q1 := lkEnvFullMem envRaw d'.es d'.cap d'.len d'.tombs d'.qi d'.tl d'.ver 0#64 d'.upGen ⋆
        lkDecodeModel.rawSlack d'.es (d'.cap.toNat * 32) (allocCap (d'.cap.toNat * 32)) ⋆
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F))
      (Q2 := lkEnvFullMem envRaw es' cap' len' tombs' qi' tl' (envData.ver + 1#64) upEnv' upGen' ⋆
        R') (by fperm hM) (by rw [hEsEq']; fperm hmVer)
  have hMem' := (v2Obs_envTableAligned_iff_mem hEnv' hInv' hm').mp hAl'
  refine ⟨H', d', hLe, hesEq, hVerEq, hEnv', hAr', hInv', hFr', hm', hAl',
    fun s hs hu nm' ci' hnm' hci' => ?_⟩
  have hNeNm : nm' ≠ nm := fun heq => by
    rw [heq] at hnm'
    have hSome := (hMem' nm).mp ⟨s, hs, hu, hnm'⟩
    rw [hAbs] at hSome; cases hSome
  have hs' : s ∈ slots' := hSlotsEq ▸ hs
  have hs0 : s ∈ envData.slots := hSubSl s hs' hu
  obtain ⟨nm0, ci0, hnm0, _, hci0, _⟩ := (hEnv.2.2 hesNe).2.2.2.2.2.2.2.2.2.2.1 s hs0 hu
  have hBagPos : 0 < bagOfEnvSlots slots' s.name ∧ 0 < bagOfEnvSlots slots' s.cinfo := by
    generalize slots' = ss at hs'
    induction ss with
    | nil => cases hs'
    | cons a tl ih =>
      dsimp only [bagOfEnvSlots]
      rcases List.mem_cons.mp hs' with rfl | htl
      · rw [ite_eq_left hu]; unfold bagAdd bagSingle; simp only [↓reduceIte]; omega
      · split
        · obtain ⟨p1, p2⟩ := ih htl; unfold bagAdd; omega
        · exact ih htl
  have hRn : HeapReach H (rcSupp (bagAdd (bagOfEnvSlots slots') R)) s.name :=
    TwoZoneReach.root (by unfold rcSupp bagAdd; omega)
  have hRc : HeapReach H (rcSupp (bagAdd (bagOfEnvSlots slots') R)) s.cinfo :=
    TwoZoneReach.root (by unfold rcSupp bagAdd; omega)
  have hLh' : LkLiveHeapInv rt H' m' :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm') hInv'.1.2.2.2.2.2.1
  have hEqN : nm0 = nm' := v2ObsWire_liveHeapInv_name_det hLh2 hLh'
    (liveNameIn_mono_on hle02 (heapClosed_reach H _) hRn hnm0) hnm'
  have hEqC : ci0 = ci' := v2ObsWire_liveHeapInv_cinfo_det hLh2 hLh'
    (liveCInfoIn_mono_on hle02 (heapClosed_reach H _) hRc hci0) hci'
  subst hEqN; subst hEqC
  have hFindTmp := hMatch s hs0 hu nm0 ci0 hnm0 hci0
  rwa [v2Obs_lkenv_setConst_ne_s4 (hCiNm.symm ▸ hNeNm)] at hFindTmp

end

#assert_std3 v2ObsWire_envAddConst_of_canon
#assert_std3 v2ObsWire_envErase_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireEnv
