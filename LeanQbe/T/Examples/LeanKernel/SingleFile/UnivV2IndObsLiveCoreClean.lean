/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvCleanBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvCleanExpr
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvMut
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs `SfEnvLiveCore` Closure — Clean-Bit & `quot_init`/`trust_level` Preservation
  (`SingleFile/UnivV2IndObsLiveCoreClean`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2LiveCore_cleanInductBlock_of_canon`**:
   directly discharges compiled `lk_env_update_clean_induct_block` on
   `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` while preserving:
   - `envData' = { envData with slots := slotsF }` (`LkEnvCleanBitDelta envData.slots slotsF`,
     so `envData'.qi = envData.qi` and `envData'.tl = envData.tl` by `rfl`!),
   - `sfSafeEnvInv (H, ext) envRaw envData'`, `v2EnvRecArityOk (H, ext) envData'`,
   - `V2IndObsEnvTableAligned m' envData' lkenv5` and `v2ObsEnvSlotsMatch H envData' lkenv5`.
2. **`v2LiveCore_envErase_qiBit_canon`**:
   directly discharges compiled `lk_env_erase` on
   `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` (memory-only `(envData'.qi &&& 1#32) =
   (envData.qi &&& 1#32)` and `envData'.tl = envData.tl`; the table-aligned conjunction
   `v2LiveCore_envErase_qiBit_of_canon` lives in `UnivV2IndObsLiveCoreStage3Qi.lean`)!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsLiveCoreClean leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreClean

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Abstract Core.ProofsTwoZone
open Env.Environment Env.Spec Env.Decl Env.ProofsEnv Env.ProofsEnvMut Env.Std3CleanCacheC0
open Kernel SimpleInductV2 Wp FullWpBadHdr FullWpCanon FullWpL1Env FullWpL1Clean FullWpL2Api
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDecodeBridgeWpBase (DecodeSt lkDecodeModel)
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivAddDeclCoreWpBase
open UnivAddDeclCoreWpTable (lkEnvFindSlot_some_props)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivArenaDriverWpBase
open UnivArenaDriverWpModeV (sfCanonΓL1_has_name_eq_ro)
open UnivArenaSnapWpStruct UnivArenaSnapWpCleanAx UnivArenaSnapWpClean
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos
open UnivV2IndObsBase UnivV2IndObsHeader
open UnivV2IndObsStage1 (v2Obs_cell64_dom_eq)
open UnivV2IndObsStage4 (v2Obs_lkenv_setConst_self_s4)
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsFieldBridgeBase
open UnivV2CapstoneWireInd2EnvCleanBase UnivV2CapstoneWireInd2EnvCleanExpr
open UnivV2IndObsLiveCoreSafe
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Private Helpers for `lk_env_update_clean_induct_block` -/

private theorem lcc_l1_to_canon {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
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
  unfold sfV2IndPreEnv; rw [foldFnEnv_eq_of_not_mem hNotPre]; exact hBase

private theorem lcc_geom_trans {a b c : List RegionEntry}
    (h1 : SameRegionsGeom a b) (h2 : SameRegionsGeom b c) : SameRegionsGeom a c :=
  ⟨h2.1.trans h1.1, fun i hi hi' =>
    let hiB : i < b.length := h1.1.symm ▸ hi
    let ⟨a1, a2, a3⟩ := h1.2 i hi hiB
    let ⟨b1, b2, b3⟩ := h2.2 i hiB hi'
    ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩⟩

private theorem lcc_sub_filt {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : xs = ys.filter p) : List.Sublist xs ys := by
  rw [h]; exact List.filter_sublist

private theorem lcc_scCore_sub_rtCoreEnv {core decl fl ax ck : List Fn}
    (hCore : List.Sublist core lkCoreFullMod.fns)
    (hDecl : List.Sublist decl lkDecl_fns)
    (hFl : List.Sublist fl lkStd3CleanFlags_fns)
    (hAx : List.Sublist ax lkStd3CleanAxiom_fns)
    (hCk : List.Sublist ck lkStd3CleanCheck_fns) :
    List.Sublist ((core ++ decl) ++ ((fl ++ ax) ++ ck)) lkSfRtCoreEnv_fns := by
  have hSc : List.Sublist ((fl ++ ax) ++ ck) lkStd3CleanCache_fns := by
    dsimp only [lkStd3CleanCache_fns]; exact (hFl.append hAx).append hCk
  have hPre : List.Sublist (core ++ decl)
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns) :=
    ((hCore.append hDecl).trans (List.sublist_append_left _ _)).trans
      (List.sublist_append_left _ _)
  dsimp only [lkSfRtCoreEnv_fns]
  exact (hPre.append hSc).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))))

private theorem lcc_cleanBitDelta_trans {s1 s2 s3 : List LkEnvSlot}
    (h12 : LkEnvCleanBitDelta s1 s2) (h23 : LkEnvCleanBitDelta s2 s3) :
    LkEnvCleanBitDelta s1 s3 := by
  refine ⟨h23.1.trans h12.1, fun i hi1 hi3 => ?_⟩
  have hi2 : i < s2.length := by rw [h12.1]; exact hi1
  rcases h12.2 i hi1 hi2 with h1 | ⟨hs1, h1⟩
  · rcases h23.2 i hi2 hi3 with h2 | ⟨hs2, h2⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inr ⟨h1 ▸ hs2, h2.trans (by rw [h1])⟩
  · rcases h23.2 i hi2 hi3 with h2 | ⟨_, h2⟩
    · exact Or.inr ⟨hs1, h2.trans h1⟩
    · refine Or.inr ⟨hs1, h2.trans ?_⟩; rw [h1]; congr 1
      apply BitVec.eq_of_getLsbD_eq; intro k; simp

private theorem lcc_or_cleanBit_and3 (st : BitVec 64) :
    ((st ||| 0x100000000#64) &&& 3#64) = (st &&& 3#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro k
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_and]
  rcases k with _ | _ | k
  · simp
  · simp
  · have h3 : (3#64 : BitVec 64).getLsbD (k + 2) = false := by
      rw [BitVec.getLsbD_ofNat]
      have hpow : 4 ≤ 2 ^ (k + 2) := Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (show 3 < 2 ^ (k + 2) by omega)]
    simp [h3]

private theorem lcc_cleanBitDelta_preserves_env {st : DecodeSt} {envRaw : BitVec 64}
    {d : LkDecodeEnvData} {slots' : List LkEnvSlot}
    (hDelta : LkEnvCleanBitDelta d.slots slots')
    (hEnv : sfSafeEnvInv st envRaw d) (hAr : v2EnvRecArityOk st d) :
    let d' : LkDecodeEnvData := { d with slots := slots' }
    d'.bag = d.bag ∧ d'.es = d.es ∧ sfSafeEnvInv st envRaw d' ∧ v2EnvRecArityOk st d' := by
  dsimp only
  have hElem : ∀ (i : Nat) (hi : i < d.slots.length) (hi' : i < slots'.length),
      (slots'[i]'hi').name = (d.slots[i]'hi).name ∧
      (slots'[i]'hi').hash = (d.slots[i]'hi).hash ∧
      (slots'[i]'hi').cinfo = (d.slots[i]'hi).cinfo ∧
      ((slots'[i]'hi').state &&& 3#64) = ((d.slots[i]'hi).state &&& 3#64) := by
    intro i hi hi'
    rcases hDelta.2 i hi hi' with h | ⟨_, h⟩
    · rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [h]; exact ⟨rfl, rfl, rfl, lcc_or_cleanBit_and3 _⟩
  have hMem : ∀ s' ∈ slots', ∃ s ∈ d.slots,
      s'.name = s.name ∧ s'.hash = s.hash ∧ s'.cinfo = s.cinfo ∧
      (s'.state &&& 3#64) = (s.state &&& 3#64) := by
    intro s' hs'
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hs'
    have hi : i < d.slots.length := by rw [← hDelta.1]; exact hi'
    exact ⟨d.slots[i]'hi, List.getElem_mem hi, hElem i hi hi'⟩
  have hBag : bagOfEnvSlots slots' = bagOfEnvSlots d.slots := by
    have go : ∀ (a b : List LkEnvSlot), LkEnvCleanBitDelta a b →
        bagOfEnvSlots b = bagOfEnvSlots a := by
      intro a; induction a with
      | nil =>
        intro b hb; cases b with
        | nil => rfl
        | cons _ _ => simp [LkEnvCleanBitDelta] at hb
      | cons x xs ih =>
        intro b hb; cases b with
        | nil => simp [LkEnvCleanBitDelta] at hb
        | cons y ys =>
          have hxy := hb.2 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at hxy
          have htl : LkEnvCleanBitDelta xs ys :=
            ⟨by simpa using hb.1, fun i hi hi' => hb.2 (i + 1) (by simp; omega) (by simp; omega)⟩
          have hih := ih ys htl
          dsimp only [bagOfEnvSlots]
          rcases hxy with h | ⟨_, h⟩
          · rw [h, hih]
          · rw [h, lcc_or_cleanBit_and3, hih]
    exact go d.slots slots' hDelta
  have hUsed : lkEnvCountUsed slots' = lkEnvCountUsed d.slots := by
    have go : ∀ (a b : List LkEnvSlot), LkEnvCleanBitDelta a b →
        lkEnvCountUsed b = lkEnvCountUsed a := by
      intro a; induction a with
      | nil => intro b hb; cases b <;> simp_all [LkEnvCleanBitDelta, lkEnvCountUsed]
      | cons x xs ih =>
        intro b hb; cases b with
        | nil => simp [LkEnvCleanBitDelta] at hb
        | cons y ys =>
          have hxy := hb.2 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at hxy
          have htl : LkEnvCleanBitDelta xs ys :=
            ⟨by simpa using hb.1, fun i hi hi' => hb.2 (i + 1) (by simp; omega) (by simp; omega)⟩
          have hih := ih ys htl
          unfold lkEnvCountUsed at hih ⊢; simp only [List.countP_cons, hih]
          rcases hxy with h | ⟨_, h⟩
          · rw [h]
          · rw [h, lcc_or_cleanBit_and3]
    exact go d.slots slots' hDelta
  have hTombs : lkEnvCountTombs slots' = lkEnvCountTombs d.slots := by
    have go : ∀ (a b : List LkEnvSlot), LkEnvCleanBitDelta a b →
        lkEnvCountTombs b = lkEnvCountTombs a := by
      intro a; induction a with
      | nil => intro b hb; cases b <;> simp_all [LkEnvCleanBitDelta, lkEnvCountTombs]
      | cons x xs ih =>
        intro b hb; cases b with
        | nil => simp [LkEnvCleanBitDelta] at hb
        | cons y ys =>
          have hxy := hb.2 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at hxy
          have htl : LkEnvCleanBitDelta xs ys :=
            ⟨by simpa using hb.1, fun i hi hi' => hb.2 (i + 1) (by simp; omega) (by simp; omega)⟩
          have hih := ih ys htl
          unfold lkEnvCountTombs at hih ⊢; simp only [List.countP_cons, hih]
          rcases hxy with h | ⟨_, h⟩
          · rw [h]
          · rw [h, lcc_or_cleanBit_and3]
    exact go d.slots slots' hDelta
  refine ⟨hBag, rfl, ?_, ?_⟩
  · refine ⟨hEnv.1, fun hes0 => ?_, fun hesNe => ?_⟩
    · have h0 := hEnv.2.1 hes0
      have hnil : slots' = [] := List.eq_nil_of_length_eq_zero (by rw [hDelta.1, h0.2.2.2.1]; rfl)
      exact ⟨h0.1, h0.2.1, h0.2.2.1, hnil, h0.2.2.2.2⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hEnv.2.2 hesNe
      refine ⟨h1, h2, h3, h4, h5, h6, by rw [hDelta.1, h7], by rw [hUsed, h8], by rw [hTombs, h9],
        ?_, ?_, ?_, ?_⟩
      · intro i hi hst1
        have hi0 : i < d.slots.length := by rw [← hDelta.1]; exact hi
        obtain ⟨hn, hh, _, hst⟩ := hElem i hi0 hi
        rw [hst] at hst1
        have hp := h10 i hi0 hst1
        dsimp only at hp ⊢
        intro dist hdist
        have hlenEq : slots'.length = d.slots.length := hDelta.1
        have hdist0 : dist < UnivAddDeclOwned.probeDist d.slots.length
            ((d.slots[i]'hi0).hash.toNat % d.slots.length) i := by
          simpa only [hlenEq, hh] using hdist
        have hlt := hp dist hdist0
        have hidxEq : ((slots'[i]'hi).hash.toNat % slots'.length + dist) % slots'.length =
            ((d.slots[i]'hi0).hash.toNat % d.slots.length + dist) % d.slots.length := by
          rw [hlenEq, hh]
        have hpos0 : 0 < d.slots.length := Nat.lt_of_le_of_lt (Nat.zero_le i) hi0
        have hlt0 : ((d.slots[i]'hi0).hash.toNat % d.slots.length + dist) % d.slots.length <
            d.slots.length := Nat.mod_lt _ hpos0
        have hlt' : ((d.slots[i]'hi0).hash.toNat % d.slots.length + dist) % d.slots.length <
            slots'.length := hlenEq ▸ hlt0
        have ⟨_, _, _, hstk⟩ := hElem _ hlt0 hlt'
        simpa only [hidxEq, hstk] using hlt
      · intro s' hs' hst1
        obtain ⟨s, hs, hn, hh, hc, hst⟩ := hMem s' hs'
        rw [hn, hh, hc]; exact h11 s hs (hst ▸ hst1)
      · intro s' hs' hne1
        obtain ⟨s, hs, hn, _, _, hst⟩ := hMem s' hs'
        rw [hn]; exact h12 s hs (hst ▸ hne1)
      · intro i j hi hj hsi hsj hne
        have hi0 : i < d.slots.length := by rw [← hDelta.1]; exact hi
        have hj0 : j < d.slots.length := by rw [← hDelta.1]; exact hj
        obtain ⟨hni, _, _, hsti⟩ := hElem i hi0 hi
        obtain ⟨hnj, _, _, hstj⟩ := hElem j hj0 hj
        rw [hni, hnj]; exact h13 i j hi0 hj0 (hsti ▸ hsi) (hstj ▸ hsj) hne
  · intro s' rv hs' hst1 hci
    obtain ⟨s, hs, _, _, hc, hst⟩ := hMem s' hs'
    exact hAr s rv hs (hst ▸ hst1) (hc ▸ hci)

private def lccFindLocalSlotRoSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, env, nm, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (qnm : LkName)
      (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot),
      LkLiveHeapInv rt H m ∧ LiveNameIn H nm qnm ∧
      SfLocalEnvLiveTable H env es cap len tomb ver upGen qi tl slots m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧ ent.cinfo = rc) →
        Q (rc, ()) m

private theorem lcc_bytes_scalarToBytes64_eq_cell64 (a v : BitVec 64) :
    bytes a (scalarToBytes i64 v) = cell64 a v := rfl

private theorem lcc_nameHash_live {rt nm : BitVec 64} {H : LkHeapMap} {qnm : LkName}
    {m : Mem 64} {Q' : Post [i64]} (hinv : LkLiveHeapInv rt H m) (hqnm : LiveNameIn H nm qnm)
    (hQ' : Q' (qnm.hash, ()) m) :
    lkNameHashSpec (nm, ()) m Q' (fun _ _ _ _ => False) := by
  dsimp only [lkNameHashSpec]
  cases qnm with
  | anonymous =>
    rw [LiveNameIn, LkName.Realizes] at hqnm; subst hqnm
    rw [ite_eq_left (by decide)]; exact hQ'
  | str pre bs =>
    rcases hqnm with ⟨pp, sp, hc, _, _⟩
    obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [show 8 + [pp, sp].length * 8 = 24 from rfl, lcc_bytes_scalarToBytes64_eq_cell64] at hmC
    rw [ite_eq_right (by simp [hc.2.1])]
    exact ⟨(LkName.str pre bs).hash, _, by fperm hmC, hQ'⟩
  | num pre k =>
    rcases hqnm with ⟨pp, np, hc, _, _⟩
    obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [show 8 + [pp, np].length * 8 = 24 from rfl, lcc_bytes_scalarToBytes64_eq_cell64] at hmC
    rw [ite_eq_right (by simp [hc.2.1])]
    exact ⟨(LkName.num pre k).hash, _, by fperm hmC, hQ'⟩

private theorem lcc_bv64_and_mask_lt {cap : BitVec 64} (hcap0 : cap ≠ 0#64) (x : BitVec 64) :
    (x &&& (cap - 1#64)).toNat < cap.toNat := by
  have hpos : 0 < cap.toNat := Nat.pos_of_ne_zero fun hz => hcap0 (BitVec.eq_of_toNat_eq hz)
  have hle : (x &&& (cap - 1#64)).toNat ≤ (cap - 1#64).toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have hsub : (cap - 1#64).toNat = cap.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ _; omega)),
      show (1#64 : BitVec 64).toNat = 1 from rfl]
  omega

private theorem lcc_bv64_mul32_eq (idx : BitVec 64) :
    idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat]

private theorem lcc_has_sc_env_find_local_slot_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_env_find_local" lccFindLocalSlotRoSpec := by
  have hNm : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    lcc_sub_filt (fun (f : Fn) => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil] using
      FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) hNm
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hCk : List.Sublist [lk_sc_env_find_local] lkStd3CleanCheck_fns :=
    lcc_sub_filt (fun (f : Fn) => f.name == "lk_sc_env_find_local") rfl
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_name_hash, lk_name_eq])
    (f := lk_sc_env_find_local)
    (by
      simpa only [List.append_nil, List.nil_append, List.cons_append] using
        lcc_scCore_sub_rtCoreEnv hCore (List.nil_sublist _) (List.nil_sublist _)
          (List.nil_sublist _) hCk)
    (by t_kernel_rfl) lk_sc_env_find_local_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, env, nm, ⟨⟩⟩ m Q ⟨rt, H, qnm, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hinv, hqnm, ⟨henv, hslen, hcapP, hKeys, Re, hmE⟩, hQ⟩
  dsimp [lk_sc_env_find_local]; unfold Func.wp lk_sc_env_find_local_body
  have hnm0 : nm ≠ 0#64 := by
    cases qnm with
    | anonymous => rw [hqnm]; decide
    | str _ _ | num _ _ => rcases hqnm with ⟨_, _, hc, _⟩; exact hc.1
  unfold lkEnvFullMem lkEnvStructMem at hmE
  by_cases hcap0 : cap = 0#64
  · subst hcap0; sym => fsteps_nogrp <;> ftactic => exact Or.inl rfl
  obtain ⟨hes0, hpow, hcapLt⟩ := hcapP hcap0
  rw [ite_eq_right hcap0] at hmE
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_name_hash ro hnd
    dsimp only [vals, Arg.val]; refine lcc_nameHash_live hinv hqnm ?_
    let mask := cap - 1#64
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
        (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
        (fun s => s.1.toNat < cap.toNat ∧ s.2.toNat ≤ cap.toNat) (fun _ => Eq m) emp
        (fun _ hL => hL (qnm.hash &&& mask, 0#64) m ⟨lcc_bv64_and_mask_lt hcap0 _, Nat.zero_le _⟩
          (by rw [sep_emp]))
        fun _ ⟨idx, step⟩ m1 ⟨hidxLt, hstepLe⟩ hm1 ih => ?_
      rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hidxLt hstepLe ⊢
      by_cases hslt : step.toNat < cap.toNat
      · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
        have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hidxSl : idx.toNat < slots.length := by omega
        have hsp := lkEnvSlots_split es slots idx.toNat hidxSl
        have hmSlot : ((slots[idx.toNat]'hidxSl).atPtr (es + idx * 32#64) ⋆
            (lkEnvSlots es (slots.take idx.toNat) ⋆
             lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
               (slots.drop (idx.toNat + 1)) ⋆
             cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ cell64 (env + 16#64) len ⋆
             cell64 (env + 24#64) tomb ⋆ cell (t := i32) (env + 32#64) qi ⋆
             cell (t := i32) (env + 36#64) tl ⋆ cell64 (env + 40#64) ver ⋆
             cell64 (env + 48#64) 0#64 ⋆ cell64 (env + 56#64) upGen ⋆ Re)) m := by
          rw [lcc_bv64_mul32_eq idx]; rw [hsp] at hmE; fperm hmE
        unfold LkEnvSlot.atPtr at hmSlot
        generalize hcurEq : (slots[idx.toNat]'hidxSl) = curS at hmSlot
        have hcurMem : curS ∈ slots := hcurEq ▸ List.getElem_mem hidxSl
        have hnext := ih ((idx + 1#64) &&& mask, step + 1#64) m
          (by dsimp only; rw [hs1]; omega)
          ⟨lcc_bv64_and_mask_lt hcap0 _, by dsimp only; rw [hs1]; omega⟩
          (by rw [sep_emp])
        by_cases hst0 : (curS.state &&& 3#64) = 0#64
        · clear ih; sym => fsteps_nogrp <;> ftactic => exact Or.inl rfl
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jstep, ⟨⟩⟩ ⟨hJstep, _⟩; dsimp only [Blocks.get] at hJstep
          have hStep : _Jstep () m := hJstep () m (by
            clear ih hJstep; sym => fsteps_nogrp <;> ftactic => exact hnext)
          clear ih hJstep
          by_cases hst1 : (curS.state &&& 3#64) = 1#64 ∧ curS.hash = qnm.hash
          · rcases hst1 with ⟨hs1eq, hheq⟩
            obtain ⟨knm, hkn⟩ := hKeys curS hcurMem hs1eq
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_Jmatch, ⟨⟩⟩ ⟨hJmatch, _⟩; dsimp only [Blocks.get] at hJmatch
              have hMatch : _Jmatch () m := hJmatch () m (by
                clear hJmatch; sym => fsteps_nogrp <;> ftactic =>
                  exact Or.inr ⟨curS, hcurMem, hs1eq, rfl⟩)
              clear hJmatch
              by_cases hptr : curS.name = nm
              · sym => fsteps_nogrp <;> ftactic => exact hMatch
              · sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply sfCanonΓL1_has_name_eq_liveRo ro hnd
                  dsimp only [vals, Arg.val, sfNameEqLiveRoSpec]
                  refine ⟨rt, H, knm, qnm, hinv, hkn, hqnm, fun rc => ?_⟩
                  sym => fsteps_nogrp <;> ftactic => first | exact hMatch | exact hStep
          · sym => fsteps_nogrp <;> ftactic => first | exact Or.inl rfl | exact hStep
      · have hult : step.ult cap = false := by unfold BitVec.ult; exact decide_eq_false hslt
        clear ih; sym => fsteps_nogrp <;> ftactic => exact Or.inl rfl

private theorem lcc_array64_cell_at {base : BitVec 64} :
    ∀ {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) {F : Mem 64 → Prop} {m : Mem 64},
      (array64 base xs ⋆ F) m →
      ∃ Rf : Mem 64 → Prop, (cell64 (base + BitVec.ofNat 64 i * 8#64) (xs[i]'hi) ⋆ Rf) m
  | [], _, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, _, F, m, hm => by
    rw [array64_cons] at hm
    exact ⟨array64 (base + 8#64) xs ⋆ F, by
      simp only [show (BitVec.ofNat 64 0) * 8#64 = 0#64 by decide, BitVec.add_zero]; fperm hm⟩
  | x :: xs, k + 1, hi, F, m, hm => by
    rw [array64_cons] at hm
    obtain ⟨Rf, hRf⟩ := lcc_array64_cell_at (Nat.lt_of_succ_lt_succ hi)
      (by fperm hm : (array64 (base + 8#64) xs ⋆ (cell64 base x ⋆ F)) m)
    have hadd : base + 8#64 + BitVec.ofNat 64 k * 8#64 = base + BitVec.ofNat 64 (k + 1) * 8#64 := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod, show (8 % 2 ^ 64) = 8 from rfl, Nat.add_mod_mod,
        show 8 + k * 8 = (k + 1) * 8 by omega, Nat.mod_mul_mod]
    rw [hadd] at hRf; exact ⟨Rf, hRf⟩

private theorem lcc_liveCtor_field64 {rt p : BitVec 64} {H : LkHeapMap} {t : Nat}
    {os : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p t os sc)
    (i : Nat) (hi : i < os.length) :
    ∃ R : Mem 64 → Prop,
      (cell64 (p + 8#64 + BitVec.ofNat 64 i * 8#64) (os[i]'hi) ⋆ R) m := by
  obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hinv hc
  exact lcc_array64_cell_at hi (by fperm hmC)

private theorem lcc_region_to_2cells64 {p : BitVec 64} {cap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h16 : 16 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ F) m) :
    ∃ a b : BitVec 64,
      (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ region (p + 16#64) (cap - 16) ⋆ F) m := by
  have hsp := FullWpBadHdr.sf_region_split (a := p) (n₁ := 16) (n₂ := cap - 16) (m := m) (R := F)
    (by omega) (by rw [show 16 + (cap - 16) = cap by omega]; exact hm)
  obtain ⟨ws, hwsLen, hm1⟩ := FullWpL1Check.sf_region_split_u64s (n := 2) (base := p) (m := m)
    (R := region (p + 16#64) (cap - 16) ⋆ F) (by decide) (by fperm hsp)
  rcases ws with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hwsLen
  rw [array64_cons, array64_cons, array64_nil] at hm1
  exact ⟨a, b, by fperm hm1⟩

private theorem lcc_2cells64_to_region {p a b : BitVec 64} {cap : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (h16 : 16 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ region (p + 16#64) (cap - 16) ⋆ F) m) :
    (region p cap ⋆ F) m := by
  have h2 : (array64 p [a, b] ⋆ (region (p + 16#64) (cap - 16) ⋆ F)) m := by
    simp only [array64_cons, array64_nil]; fperm hm
  have hR16 := sep_mono (P' := region p 16) (fun _ ha => array64_to_region (by simp) ha) h2
  have hR16' : ((region p 16 ⋆ region (p + 16#64) (cap - 16)) ⋆ F) m := by fperm hR16
  rw [region_merge_eq (a := p) (n1 := 16) (n2 := cap - 16) (n := cap) (by omega) hfit] at hR16'
  exact hR16'

private theorem lcc_env_split_for_clean {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {d : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64}
    (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hm : (d.mem (H, ext) envRaw ⋆ R) m) :
    ∃ (Slack : Mem 64 → Prop),
      (∀ (slots' : List LkEnvSlot) (m' : Mem 64),
        LkEnvCleanBitDelta d.slots slots' →
        (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
          (if d.cap = 0#64 then emp else lkEnvSlots d.es slots') ⋆ Slack) m' →
        ({ d with slots := slots' } : LkDecodeEnvData).mem (H, ext) envRaw m') ∧
      (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        (if d.cap = 0#64 then emp else lkEnvSlots d.es d.slots) ⋆ Slack ⋆ R) m := by
  have hcapZeroIff : d.cap = 0#64 ↔ d.es = 0#64 := by
    constructor
    · intro hc0; exact Classical.byContradiction fun hesNe => by
        have hpos := (hEnv.2.2 hesNe).1; rw [hc0] at hpos; simp at hpos
    · intro hes0; exact (hEnv.2.1 hes0).1
  by_cases hes0 : d.es = 0#64
  · have hc0 : d.cap = 0#64 := hcapZeroIff.mpr hes0
    have h0 := hEnv.2.1 hes0
    refine ⟨emp, fun slots' m' hD hm' => ?_, ?_⟩
    · unfold LkDecodeEnvData.mem; dsimp only; rw [ite_eq_left hes0]
      rw [ite_eq_left hc0, sep_emp, sep_emp] at hm'
      have hnil : slots' = [] := List.eq_nil_of_length_eq_zero (by rw [hD.1, h0.2.2.2.1]; rfl)
      exact ⟨hnil, h0.2.2.2.2, hes0 ▸ hm'⟩
    · have h1 := sep_mono (P := d.mem (H, ext) envRaw)
        (P' := lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen)
        (fun _ hx => by
          unfold LkDecodeEnvData.mem at hx; rw [ite_eq_left hes0] at hx; rw [hes0]; exact hx.2.2)
        hm
      rw [ite_eq_left hc0]; fperm h1
  · have hcNe : d.cap ≠ 0#64 := fun h => hes0 (hcapZeroIff.mp h)
    have hne := hEnv.2.2 hes0
    have htok := hne.2.2.2.2.2.1
    obtain ⟨mE, mRest0, hu0, hd0, hEm0, hRest0⟩ := sep_iff.mp hm
    unfold LkDecodeEnvData.mem at hEm0; rw [ite_eq_right hes0, htok] at hEm0
    have hliveEs := hEm0.2.1
    refine ⟨lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)),
      fun slots' m' hD hm' => by
        unfold LkDecodeEnvData.mem; dsimp only; rw [ite_eq_right hes0, htok]
        rw [ite_eq_right hcNe] at hm'
        exact ⟨by rw [hD.1]; exact hne.2.2.2.2.2.2.1, hliveEs, by fperm hm'⟩,
      by
        rw [ite_eq_right hcNe]
        have h1 := sep_iff.mpr ⟨mE, mRest0, hu0, hd0, hEm0.2.2, hRest0⟩; fperm h1⟩

private theorem lcc_cinfo_ind_fields {rt ci : BitVec 64} {H : LkHeapMap} {ciVal : LkConstInfo}
    {mI : Mem 64} (hinvI : LkLiveHeapInv rt H mI) (hciL : LiveCInfoIn H ci ciVal)
    (hKind567 : (∃ iv, ciVal = .inductInfo iv) ∨ (∃ cv, ciVal = .ctorInfo cv) ∨
      (∃ rv, ciVal = .recInfo rv)) :
    ∃ (vp cvp lp tp : BitVec 64) (lpsE : List LkName) (tyE : LkExpr)
      (Rci Rv R1 R2 : Mem 64 → Prop),
      (cell64 (ci + 8#64) vp ⋆ Rci) mI ∧ (cell64 (vp + 8#64) cvp ⋆ Rv) mI ∧
      (cell64 (cvp + 16#64) lp ⋆ R1) mI ∧ (cell64 (cvp + 24#64) tp ⋆ R2) mI ∧
      LiveLpsIn H lp lpsE ∧ LiveExprIn H tp tyE ∧
      (ciVal.kind = 7 →
        ∃ (rp : BitVec 64) (rulesE : List LkRecursorRule),
          LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty)
            rulesE rp ∧
          ∀ m', LkLiveHeapInv rt H m' →
            ∃ Rci' Rv6', (cell64 (ci + 8#64) vp ⋆ Rci') m' ∧
              (cell64 (vp + 56#64) rp ⋆ Rv6') m') := by
  rcases hKind567 with ⟨iv, rfl⟩ | ⟨cv, rfl⟩ | ⟨rv, rfl⟩
  · rcases hciL with ⟨vp, hcCi, _, cvp, _, _, _, _, _, hcV,
      ⟨_, lp, tp, hcCv, _, hlps, hty⟩, _, _, _, _, _⟩
    obtain ⟨Rci, hRci⟩ := lcc_liveCtor_field64 hinvI hcCi 0 (by simp)
    obtain ⟨Rv, hRv⟩ := lcc_liveCtor_field64 hinvI hcV 0 (by simp)
    obtain ⟨R1, hR1⟩ := lcc_liveCtor_field64 hinvI hcCv 1 (by simp)
    obtain ⟨R2, hR2⟩ := lcc_liveCtor_field64 hinvI hcCv 2 (by simp)
    rw [show cvp + 8#64 + BitVec.ofNat 64 1 * 8#64 = cvp + 16#64 by bv_omega] at hR1
    rw [show cvp + 8#64 + BitVec.ofNat 64 2 * 8#64 = cvp + 24#64 by bv_omega] at hR2
    exact ⟨vp, cvp, lp, tp, _, _, Rci, Rv, R1, R2, by simpa using hRci, by simpa using hRv,
      hR1, hR2, hlps, hty, fun h => by simp [LkConstInfo.kind] at h⟩
  · rcases hciL with ⟨vp, hcCi, cvp, _, _, _, _, hcV,
      ⟨_, lp, tp, hcCv, _, hlps, hty⟩, _, _, _, _⟩
    obtain ⟨Rci, hRci⟩ := lcc_liveCtor_field64 hinvI hcCi 0 (by simp)
    obtain ⟨Rv, hRv⟩ := lcc_liveCtor_field64 hinvI hcV 0 (by simp)
    obtain ⟨R1, hR1⟩ := lcc_liveCtor_field64 hinvI hcCv 1 (by simp)
    obtain ⟨R2, hR2⟩ := lcc_liveCtor_field64 hinvI hcCv 2 (by simp)
    rw [show cvp + 8#64 + BitVec.ofNat 64 1 * 8#64 = cvp + 16#64 by bv_omega] at hR1
    rw [show cvp + 8#64 + BitVec.ofNat 64 2 * 8#64 = cvp + 24#64 by bv_omega] at hR2
    exact ⟨vp, cvp, lp, tp, _, _, Rci, Rv, R1, R2, by simpa using hRci, by simpa using hRv,
      hR1, hR2, hlps, hty, fun h => by simp [LkConstInfo.kind] at h⟩
  · rcases hciL with ⟨vp, hcCi, cvp, _, _, _, _, _, rp, hcV,
      ⟨_, lp, tp, hcCv, _, hlps, hty⟩, _, _, _, _, _, hrp⟩
    obtain ⟨Rci, hRci⟩ := lcc_liveCtor_field64 hinvI hcCi 0 (by simp)
    obtain ⟨Rv, hRv⟩ := lcc_liveCtor_field64 hinvI hcV 0 (by simp)
    obtain ⟨R1, hR1⟩ := lcc_liveCtor_field64 hinvI hcCv 1 (by simp)
    obtain ⟨R2, hR2⟩ := lcc_liveCtor_field64 hinvI hcCv 2 (by simp)
    rw [show cvp + 8#64 + BitVec.ofNat 64 1 * 8#64 = cvp + 16#64 by bv_omega] at hR1
    rw [show cvp + 8#64 + BitVec.ofNat 64 2 * 8#64 = cvp + 24#64 by bv_omega] at hR2
    exact ⟨vp, cvp, lp, tp, _, _, Rci, Rv, R1, R2, by simpa using hRci, by simpa using hRv,
      hR1, hR2, hlps, hty, fun _ => ⟨rp, _, hrp, fun m' hinv' => by
        obtain ⟨Ra, hRa⟩ := lcc_liveCtor_field64 hinv' hcCi 0 (by simp)
        obtain ⟨Rb, hRb⟩ := lcc_liveCtor_field64 hinv' hcV 6 (by simp)
        rw [show vp + 8#64 + BitVec.ofNat 64 6 * 8#64 = vp + 56#64 by bv_omega] at hRb
        exact ⟨Ra, Rb, by simpa using hRa, hRb⟩⟩⟩

private theorem lcc_cinfo_tag_base {rt ci : BitVec 64} {H : LkHeapMap} {ciVal : LkConstInfo}
    {mI : Mem 64} (hinvI : LkLiveHeapInv rt H mI) (hciL : LiveCInfoIn H ci ciVal) :
    ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
      ci ≠ 0#64 ∧ isTaggedScalar ci = false ∧ (ci &&& 1#64) = 0#64 ∧
      hdr.tag = BitVec.ofNat 8 ciVal.kind ∧ (LeanObjHdr.bytesRep.atPtr ci hdr ⋆ Rh) mI := by
  cases ciVal with
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _
  | recInfo _ =>
    rcases hciL with ⟨vp, hc, _⟩
    obtain ⟨hdr, _, ht, _, _, hmC⟩ := liveCtor_sep hinvI hc
    exact ⟨hdr, _, hc.1, hc.2.1, (isTaggedScalar_false_iff_and1_eq _).mp hc.2.1,
      BitVec.eq_of_toNat_eq (by rw [ht, BitVec.toNat_ofNat]; rfl), by fperm hmC⟩

private theorem lcc_env_table_props {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {d : LkDecodeEnvData} (hEnv : sfSafeEnvInv (H, ext) envRaw d) :
    d.slots.length = d.cap.toNat ∧
    (d.cap ≠ 0#64 → d.es ≠ 0#64 ∧ (d.cap &&& (d.cap - 1#64)) = 0#64 ∧ d.cap.toNat < 2 ^ 59) ∧
    (∀ ent ∈ d.slots, (ent.state &&& 3#64) = 1#64 → ∃ nm, LiveNameIn H ent.name nm) ∧
    (∀ ent ∈ d.slots, (ent.state &&& 3#64) = 1#64 → ∃ ciVal, LiveCInfoIn H ent.cinfo ciVal) := by
  have hcapZeroIff : d.cap = 0#64 ↔ d.es = 0#64 := by
    constructor
    · intro hc0; exact Classical.byContradiction fun hesNe => by
        have hpos := (hEnv.2.2 hesNe).1; rw [hc0] at hpos; simp at hpos
    · intro hes0; exact (hEnv.2.1 hes0).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hes0 : d.es = 0#64
    · rw [(hEnv.2.1 hes0).1, (hEnv.2.1 hes0).2.2.2.1]; rfl
    · exact (hEnv.2.2 hes0).2.2.2.2.2.2.1
  · intro hc; have hesNe : d.es ≠ 0#64 := fun h => hc (hcapZeroIff.mpr h)
    exact ⟨hesNe, (hEnv.2.2 hesNe).2.1, (hEnv.2.2 hesNe).2.2.1⟩
  · intro ent hent hst1
    by_cases hes0 : d.es = 0#64
    · rw [(hEnv.2.1 hes0).2.2.2.1] at hent; cases hent
    · obtain ⟨nm, _, hnm, _⟩ := (hEnv.2.2 hes0).2.2.2.2.2.2.2.2.2.2.1 ent hent hst1; exact ⟨nm, hnm⟩
  · intro ent hent hst1
    by_cases hes0 : d.es = 0#64
    · rw [(hEnv.2.1 hes0).2.2.2.1] at hent; cases hent
    · obtain ⟨_, ciVal, _, _, hci, _⟩ := (hEnv.2.2 hes0).2.2.2.2.2.2.2.2.2.2.1 ent hent hst1
      exact ⟨ciVal, hci⟩

private theorem lcc_induct_blk_rec_rules_wp (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool envRaw namesPtr numNames braw lp rp : BitVec 64} {ok : BitVec 32}
    {H : LkHeapMap} {d : LkDecodeEnvData} {lpsE : List LkName}
    {rulesE : List LkRecursorRule} {nms : List (BitVec 64)}
    {regsW rg1 : List RegionEntry} {liveB : AllocMap} {mEnvBlk m1 : Mem 64}
    {Q : Post [i32]} {Jrec : Cont [i32, i64, i32]}
    (hrt0 : rt ≠ 0#64) (hg01 : SameRegionsGeom regsW rg1)
    (hlps : LiveLpsIn H lp lpsE)
    (hrp : LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty)
      rulesE rp)
    (hFrEnv : SfLiveHeapInFrame rt H liveB mEnvBlk)
    (hTabFr : SfEnvTableInFrame H envRaw d.es d.cap d.len d.tombs d.ver d.upGen d.qi d.tl
      d.slots mEnvBlk)
    (hBlkFr : SfCleanBlkAt H braw namesPtr numNames nms mEnvBlk)
    (hm1 : (MultiHeapInv rt rg1 liveB ⋆ Eq mEnvBlk) m1)
    (hAfterRec : ∀ (okR : BitVec 32) (rsR : BitVec 64) (stR : BitVec 32)
      (rgR : List RegionEntry) (mR' : Mem 64),
      SameRegionsGeom regsW rgR → (MultiHeapInv rt rgR liveB ⋆ Eq mEnvBlk) mR' →
      Jrec (okR, rsR, stR, ()) mR') :
    wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
      (.group (sig := [[i64, i32]])
        (fun Js => .cons (fun p =>
          .let_ (Op.mk (.cmp .ult i32 .bool (by decide)) (.var p.2.1, .imm 256, ())) fun p1 =>
          .jnz (.var p1.1)
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (.var p.1, .imm 1, ())) fun p2 =>
             .jnz (.var p2.1) (.jump Jrec (.var ok, .var p.1, .var p.2.1, ()))
               (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (.var p.1, .imm 0, ())) fun p3 =>
                .jnz (.var p3.1) (.jump Jrec (.imm 0, .var p.1, .var p.2.1, ()))
                  (.let_ (Op.mk (.and i64) (.var p.1, .imm 1, ())) fun p4 =>
                   .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (.var p4.1, .imm 0, ())) fun p5 =>
                   .jnz (.var p5.1) (.jump Jrec (.imm 0, .var p.1, .var p.2.1, ()))
                     (.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (.var p.1, ()) fun p6 =>
                      .let_ (Op.mk (.cmp .ne i32 .bool (by decide))
                        (.var p6.1, .imm 1, ())) fun p7 =>
                      .jnz (.var p7.1) (.jump Jrec (.imm 0, .var p.1, .var p.2.1, ()))
                        (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                          (.var p.1, .imm 0, ()) fun p8 =>
                         .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                           (.var p8.1, .imm 0, ())) fun p9 =>
                         .jnz (.var p9.1) (.jump Jrec (.imm 0, .var p.1, .var p.2.1, ()))
                           (.let_ (Op.mk (.and i64) (.var p8.1, .imm 1, ())) fun p10 =>
                            .let_ (Op.mk (.cmp .ne i64 .bool (by decide))
                              (.var p10.1, .imm 0, ())) fun p11 =>
                            .jnz (.var p11.1) (.jump Jrec (.imm 0, .var p.1, .var p.2.1, ()))
                              (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                                (.var p8.1, .imm 2, ()) fun p12 =>
                               .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i32])
                                 "lk_sc_expr_deps_clean"
                                 (.var rt, .var pool, .var envRaw, .var p12.1,
                                   .var lp, .var braw, ()) fun p13 =>
                               .let_ (Op.mk (.cmp .eq i32 .bool (by decide))
                                 (.var p13.1, .imm 0, ())) fun p14 =>
                               .jnz (.var p14.1) (.jump Jrec (.imm 0, .var p.1, .var p.2.1, ()))
                                 (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                                   (.var p.1, .imm 1, ()) fun p15 =>
                                  .let_ (Op.mk (.add i32) (.var p.2.1, .imm 1, ())) fun p16 =>
                                  .jump Js.1 (.var p15.1, .var p16.1, ())))))))))
            (.jump Jrec (.var ok, .var p.1, .var p.2.1, ()))) .nil)
        fun Js => .jump Js.1 (.var rp, .imm 0, ())) m1 := by
  refine wp_while_record (ts := [i64, i32])
    (α := BitVec 64 × BitVec 32 × List LkRecursorRule × List RegionEntry)
    (fun s => (s.1, s.2.1, ())) (fun s => 256 - s.2.1.toNat)
    (fun s => s.2.1.toNat ≤ 256 ∧ SameRegionsGeom regsW s.2.2.2 ∧
      LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty)
        s.2.2.1 s.1)
    (fun s => MultiHeapInv rt s.2.2.2 liveB ⋆ Eq mEnvBlk) emp
    (fun _ hLr => hLr (rp, 0#32, rulesE, rg1) m1 ⟨Nat.zero_le _, hg01, hrp⟩
      (by rw [sep_emp]; exact hm1))
    fun _ ⟨rs, steps, rls, rgR⟩ mR' ⟨hsLe, hgR, hrls⟩ hmR' ihR => ?_
  rw [sep_emp] at hmR'; dsimp only [Blocks.get] at hsLe hgR hrls ⊢
  by_cases hsLt : steps.toNat < 256
  · have hultS : steps.ult 256#32 = true := by simp [BitVec.ult, hsLt]
    have hinvR : LkLiveHeapInv rt H mR' :=
      sfLiveHeapInFrame_to_inv hFrEnv (fun _ _ h => h) (Extra := emp)
        (by simpa [sep_emp] using hmR')
    cases rls with
    | nil =>
      rw [LkListRealizes] at hrls; subst hrls
      have hBr := hAfterRec ok 1#64 steps rgR mR' hgR hmR'
      clear ihR hAfterRec; c0_hsteps; exact hBr
    | cons rr tlR =>
      rcases hrls with ⟨rrp, tp, hcRs, ⟨_, _, rhsp, hcRr, _, _, hrhs⟩, htlR⟩
      obtain ⟨hdrRs, _, htRs, _, _, hmRs⟩ := liveCtor_sep hinvR hcRs
      obtain ⟨R0Rs, hR0Rs⟩ := lcc_liveCtor_field64 hinvR hcRs 0 (by simp)
      obtain ⟨R2Rr, hR2Rr⟩ := lcc_liveCtor_field64 hinvR hcRr 2 (by simp)
      have hrs0 := hcRs.1
      have hrsNs := hcRs.2.1
      have hrsAnd := (isTaggedScalar_false_iff_and1_eq rs).mp hrsNs
      have hrsNe1 : rs ≠ 1#64 := fun h => by subst h; cases hrsAnd
      have ht1 : hdrRs.tag = 1#8 := BitVec.eq_of_toNat_eq (by rw [htRs]; rfl)
      have hrr0 := hcRr.1
      have hrrAnd := (isTaggedScalar_false_iff_and1_eq rrp).mp hcRr.2.1
      have hs1 : (steps + 1#32).toNat = steps.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      c0_hsteps_nogrp; apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
      dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hrsNs])]
      refine ⟨hdrRs, _, by fperm hmRs, ?_⟩; rw [ht1]; c0_hsteps_nogrp
      apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
      dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨rrp, R0Rs, by simpa using hR0Rs, ?_⟩; c0_hsteps_nogrp
      apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
      dsimp only [vals, Arg.val, lkCtorGetSpec]; refine ⟨rhsp, R2Rr, by
        rw [show rrp + 8#64 + ((2 : BitVec 32).setWidth 64 <<< 3) =
          rrp + 8#64 + BitVec.ofNat 64 2 * 8#64 by bv_omega]; exact hR2Rr, ?_⟩
      apply wp_call_of_spec; apply sfCanonΓL1_has_sc_expr_deps_clean_blk_gen ro hnd
      dsimp only [vals, Arg.val, sfScExprDepsCleanBlkGenSpec]
      refine ⟨hrt0, H, rr.rhs, lpsE, d.es, d.cap, d.len, d.tombs, d.ver, d.upGen, d.qi,
        d.tl, d.slots, namesPtr, numNames, nms, rgR, liveB, mEnvBlk, hinvR, hrhs, hlps,
        hTabFr, hBlkFr, hmR', fun rcR rg2 m2 hg2 hm2 => ?_⟩
      have hg02 := lcc_geom_trans hgR hg2
      by_cases hrcR : rcR = 0#32
      · subst hrcR; have hBr := hAfterRec 0#32 rs steps rg2 m2 hg02 hm2
        clear ihR hAfterRec; c0_hsteps; exact hBr
      · have hinv2' : LkLiveHeapInv rt H m2 :=
          sfLiveHeapInFrame_to_inv hFrEnv (fun _ _ h => h) (Extra := emp)
            (by simpa [sep_emp] using hm2)
        obtain ⟨R1Rs2, hR1Rs2⟩ := lcc_liveCtor_field64 hinv2' hcRs 1 (by simp)
        c0_hsteps_nogrp; apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
        dsimp only [vals, Arg.val, lkCtorGetSpec]; refine ⟨tp, R1Rs2, by
          rw [show rs + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) =
            rs + 8#64 + BitVec.ofNat 64 1 * 8#64 by bv_omega]; exact hR1Rs2, ?_⟩
        have hgo := ihR (tp, steps + 1#32, tlR, rg2) m2 (by dsimp only; rw [hs1]; omega)
          ⟨by dsimp only; rw [hs1]; omega, hg02, htlR⟩ (by rw [sep_emp]; exact hm2)
        clear ihR hAfterRec; c0_hsteps; exact hgo
  · have hultS : steps.ult 256#32 = false := by unfold BitVec.ult; exact decide_eq_false hsLt
    have hBr := hAfterRec ok rs steps rgR mR' hgR hmR'; clear ihR hAfterRec; c0_hsteps; exact hBr

private theorem lcc_induct_blk_loop2_wp (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool envRaw namesPtr numNames braw : BitVec 64} {okF : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {R : BitVec 64 → Nat}
    {d : LkDecodeEnvData} {nms : List (BitVec 64)}
    {w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0}
    {regsF : List RegionEntry} {bCap : Nat}
    {Fbase : Mem 64 → Prop} {mF : Mem 64} {Q : Post [i32]}
    (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hInv : v2HeapInv H R)
    (hnumLe : numNames.toNat ≤ nms.length) (hbNone : w.live braw = none)
    (hNmsOk : ∀ i, i < numNames.toNat → (hi : i < nms.length) → ∃ nm, LiveNameIn H (nms[i]'hi) nm)
    (hslen : d.slots.length = d.cap.toNat)
    (hcapP : d.cap ≠ 0#64 → d.es ≠ 0#64 ∧ (d.cap &&& (d.cap - 1#64)) = 0#64 ∧ d.cap.toNat < 2 ^ 59)
    (hKeys : ∀ ent ∈ d.slots, (ent.state &&& 3#64) = 1#64 → ∃ nm, LiveNameIn H ent.name nm)
    (hFbaseArr : ∀ mX, Fbase mX → ∃ R1, (array64 namesPtr nms ⋆ R1) mX)
    (hFbaseHeap : ∀ mX, Fbase mX → ∃ R2, (lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H w.addrs ⋆ R2) mX)
    (hmFullF : (MultiHeapInv rt regsF (AllocMap.insert w.live braw bCap) ⋆
      cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆ region (braw + 16#64) (bCap - 16) ⋆
      lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
      (if d.cap = 0#64 then emp else lkEnvSlots d.es d.slots) ⋆ Fbase) mF)
    (hFreeFinal : ∀ (slotsF : List LkEnvSlot) (mEnd : Mem 64),
      LkEnvCleanBitDelta d.slots slotsF →
      (MultiHeapInv rt regsF (AllocMap.insert w.live braw bCap) ⋆
        cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆ region (braw + 16#64) (bCap - 16) ⋆
        lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        (if d.cap = 0#64 then emp else lkEnvSlots d.es slotsF) ⋆ Fbase) mEnd →
      wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
        (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (.var rt, .var braw, ()) fun _ =>
         .ret (.var okF, ())) mEnd) :
    wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
      (.group (sig := [[]])
        (fun _ => .cons (fun _ =>
          .call (as := [i64, i64]) (bs := []) "c0_mheap_free" (.var rt, .var braw, ()) fun _ =>
          .ret (.var okF, ())) .nil)
        fun Js =>
        .let_ (Op.mk (.cmp .ne i32 .bool (by decide)) (.var okF, .imm 0, ())) fun p =>
        .jnz (.var p.1)
          (.group (sig := [[i64]])
            (fun Js1 => .cons (fun p1 =>
              .let_ (Op.mk (.cmp .ult i64 .bool (by decide))
                (.var p1.1, .var numNames, ())) fun p2 =>
              .jnz (.var p2.1)
                (.let_ (Op.mk (.mul i64) (.var p1.1, .imm 8, ())) fun p3 =>
                 .let_ (Op.mk (.add i64) (.var namesPtr, .var p3.1, ())) fun p4 =>
                 .load i64 (.var p4.1) fun ld =>
                 .call (as := [i64, i64, i64]) (bs := [i32]) "lk_env_set_entry_clean"
                   (.var pool, .var envRaw, .var ld, ()) fun _ =>
                 .let_ (Op.mk (.add i64) (.var p1.1, .imm 1, ())) fun p5 =>
                 .jump Js1.1 (.var p5.1, ()))
                (.jump Js.1 ())) .nil)
            fun Js1 => .jump Js1.1 (.imm 0, ()))
          (.jump Js.1 ())) mF := by
  rintro ⟨_Jfree, ⟨⟩⟩ ⟨hJfree, _⟩; dsimp only [Blocks.get] at hJfree
  by_cases hok0 : okF = 0#32
  · subst hok0; c0_hsteps; exact hFreeFinal d.slots mF (lkEnvCleanBitDelta_refl _) hmFullF
  · c0_hsteps_nogrp
    refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkEnvSlot)
      (fun s => (s.1, ())) (fun s => numNames.toNat - s.1.toNat)
      (fun s => s.1.toNat ≤ numNames.toNat ∧ LkEnvCleanBitDelta d.slots s.2)
      (fun s => MultiHeapInv rt regsF (AllocMap.insert w.live braw bCap) ⋆
        cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
        region (braw + 16#64) (bCap - 16) ⋆
        lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        (if d.cap = 0#64 then emp else lkEnvSlots d.es s.2) ⋆ Fbase) emp
      (fun _ hL2 => hL2 (0#64, d.slots) mF ⟨Nat.zero_le _, lkEnvCleanBitDelta_refl _⟩
        (by rw [sep_emp]; exact hmFullF))
      fun _ ⟨j, slotsJ⟩ mJ ⟨hjLe, hDeltaJ⟩ hmJ ih2 => ?_
    rw [sep_emp] at hmJ; dsimp only [Blocks.get] at hjLe hDeltaJ ⊢
    by_cases hjLt : j.toNat < numNames.toNat
    · have hultJ : j.ult numNames = true := by simp [BitVec.ult, hjLt]
      have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hjl : j.toNat < nms.length := by omega
      obtain ⟨nmJ, hnmJ⟩ := hNmsOk j.toNat hjLt hjl
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hmJ
      obtain ⟨R1, hArr1⟩ := hFbaseArr m2 h2
      have hArrJ : (array64 namesPtr nms ⋆ (R1 ⋆
          (MultiHeapInv rt regsF (AllocMap.insert w.live braw bCap) ⋆
           cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
           region (braw + 16#64) (bCap - 16) ⋆
           lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
           (if d.cap = 0#64 then emp else lkEnvSlots d.es slotsJ)))) mJ := by
        have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, h1, hArr1⟩; fperm h0
      obtain ⟨Rarr, hmArr⟩ := lcc_array64_cell_at hjl hArrJ
      have hsh : namesPtr + j * 8#64 = namesPtr + BitVec.ofNat 64 j.toNat * 8#64 := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [← hsh] at hmArr
      obtain ⟨R2, hHp2⟩ := hFbaseHeap m2 h2
      have hinvJ : LkLiveHeapInv rt H mJ := by
        have hcomb : ((MultiHeapInv rt regsF (AllocMap.insert w.live braw bCap) ⋆
            lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H w.addrs) ⋆
            (cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
             region (braw + 16#64) (bCap - 16) ⋆
             lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
             (if d.cap = 0#64 then emp else lkEnvSlots d.es slotsJ) ⋆ R2)) mJ := by
          have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, h1, hHp2⟩; fperm h0
        refine ⟨_, sep_mono (P' := LkLiveHeapInvCore rt H)
          (fun _ hc => ⟨regsF, AllocMap.insert w.live braw bCap, w.rm, w.addrs, w.nd, w.domH,
            fun p o ho =>
              let hw := w.objWf p o (Or.inl ho)
              ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
                by
                  have hne : p ≠ braw := fun h => by
                    have hq := hw.2.2.2.2.1; rw [h, hbNone] at hq; cases hq
                  rw [AllocMap.insert_ne _ hne]; exact hw.2.2.2.2.1,
                hw.2.2.2.2.2.1, hInv.1.2.2.2.2.2.1 p o ho, fun d0 l hdl =>
                  let ⟨a, b, hl⟩ := hw.2.2.2.2.2.2 d0 l hdl
                  have hneM : d0 ≠ braw := fun h => by rw [h, hbNone] at hl; cases hl
                  ⟨a, b, by rw [AllocMap.insert_ne _ hneM]; exact hl⟩⟩,
            by fperm hc⟩) hcomb⟩
      have hKeysJ : ∀ ent ∈ slotsJ, (ent.state &&& 3#64) = 1#64 →
          ∃ nm, LiveNameIn H ent.name nm := by
        intro ent hent hst1
        obtain ⟨idx, hi', rfl⟩ := List.getElem_of_mem hent
        have hi : idx < d.slots.length := by rw [← hDeltaJ.1]; exact hi'
        rcases hDeltaJ.2 idx hi hi' with heq | ⟨hs1, heq⟩
        · rw [heq] at hst1 ⊢; exact hKeys _ (List.getElem_mem hi) hst1
        · rw [heq]; dsimp only; exact hKeys (d.slots[idx]'hi) (List.getElem_mem hi) hs1
      c0_hsteps_nogrp; refine wp_load_cell64 hmArr ?_
      apply wp_call_of_spec; apply sfCanonΓL1_has_env_set_entry_clean_live ro hnd
      dsimp only [vals, Arg.val, sfEnvSetEntryCleanLiveSpec]
      refine ⟨rt, H, nmJ, d.es, d.cap, d.len, d.tombs, d.ver, d.upGen, d.qi, d.tl, slotsJ,
        MultiHeapInv rt regsF (AllocMap.insert w.live braw bCap) ⋆
          cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
          region (braw + 16#64) (bCap - 16) ⋆ Fbase,
        hinvJ, hnmJ, hEnv.1, hDeltaJ.1.trans hslen, hcapP, hKeysJ, by fperm hmJ,
        fun _ slotsJ' mJ' hDeltaStep hmJ' => ?_⟩
      have hgo := ih2 (j + 1#64, slotsJ') mJ' (by dsimp only; rw [hj1]; omega)
        ⟨by dsimp only; rw [hj1]; omega, lcc_cleanBitDelta_trans hDeltaJ hDeltaStep⟩
        (by rw [sep_emp]; fperm hmJ')
      clear ih2; c0_hsteps; exact hgo
    · have hultJ : j.ult numNames = false := by unfold BitVec.ult; exact decide_eq_false hjLt
      clear ih2; c0_hsteps; exact hFreeFinal slotsJ mJ hDeltaJ hmJ

private theorem lcc_cleanInduct_sublists :
    List.Sublist [c0_mheap_malloc, c0_mheap_free, lk_obj_tag, lk_ctor_get] lkCoreFullMod.fns ∧
    List.Sublist [lk_cinfo_lparams, lk_cinfo_type] lkDecl_fns ∧
    List.Sublist [lk_env_clean_valid, lk_env_set_entry_clean] lkStd3CleanFlags_fns ∧
    List.Sublist [lk_sc_cinfo_is_safe_decl] lkStd3CleanAxiom_fns ∧
    List.Sublist [lk_sc_env_find_local, lk_sc_cinfo_names_ok, lk_sc_expr_deps_clean,
      lk_env_update_clean_induct_block] lkStd3CleanCheck_fns := by
  have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns :=
    lcc_sub_filt (fun f => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free")
      (by t_kernel_rfl)
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    lcc_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") (by t_kernel_rfl)
  exact ⟨by
      simpa only [List.nil_append, List.append_nil, List.cons_append] using
        FullWpL1Check.lkCore_sub_of_parts hMh hObj (List.nil_sublist _) (List.nil_sublist _)
          (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _),
    lcc_sub_filt (fun f => f.name == "lk_cinfo_lparams" || f.name == "lk_cinfo_type")
      (by t_kernel_rfl),
    lcc_sub_filt (fun f =>
      f.name == "lk_env_clean_valid" || f.name == "lk_env_set_entry_clean") (by t_kernel_rfl),
    lcc_sub_filt (fun f => f.name == "lk_sc_cinfo_is_safe_decl") (by t_kernel_rfl),
    lcc_sub_filt (fun f => f.name == "lk_sc_env_find_local" ||
      f.name == "lk_sc_cinfo_names_ok" || f.name == "lk_sc_expr_deps_clean" ||
      f.name == "lk_env_update_clean_induct_block") (by t_kernel_rfl)⟩

private theorem lcc_sfCanonΓL1_cleanInductBlock_delta (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool envRaw namesPtr numNames : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {d : LkDecodeEnvData} {nms : List (BitVec 64)} {F : Mem 64 → Prop} {m0 : Mem 64}
    (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hAr : v2EnvRecArityOk (H, ext) d)
    (hInv : v2HeapInv H (bagAdd d.bag R))
    (hnumLe : numNames.toNat ≤ nms.length) (hfit : nms.length * 8 < 2 ^ 64)
    (hNmsOk : ∀ k (_hk : k < numNames.toNat) (hkl : k < nms.length),
      ∃ nmV, LiveNameIn H (nms[k]'hkl) nmV ∧ HeapReach H (rcSupp R) (nms[k]'hkl))
    (hm0 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      d.mem (H, ext) envRaw ⋆ array64 namesPtr nms ⋆ F) m0) :
    sfCanonΓL1 lkSfRtLiveMod ro "lk_env_update_clean_induct_block"
      [i64, i64, i64, i64, i64] [i32] (rt, pool, envRaw, namesPtr, numNames, ()) m0
      (fun _ m' => ∃ slotsF : List LkEnvSlot,
        let d' : LkDecodeEnvData := { d with slots := slotsF }
        LkEnvCleanBitDelta d.slots slotsF ∧
        d'.bag = d.bag ∧ d'.es = d.es ∧
        sfSafeEnvInv (H, ext) envRaw d' ∧ v2EnvRecArityOk (H, ext) d' ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          d'.mem (H, ext) envRaw ⋆ array64 namesPtr nms ⋆ F) m' ∧
        (∃ (regs0 regs1 : List RegionEntry) (live0 : AllocMap) (mRest0 : Mem 64),
          (MultiHeapInv rt regs0 live0 ⋆ d.mem (H, ext) envRaw ⋆ Eq mRest0) m0 ∧
          (MultiHeapInv rt regs1 live0 ⋆ d'.mem (H, ext) envRaw ⋆ Eq mRest0) m'))
      (fun _ _ _ _ => False) := by
  have ⟨hCore, hDecl, hFl, hAx, hCk⟩ := lcc_cleanInduct_sublists
  let Q : Post [i32] := fun _ m' => ∃ slotsF : List LkEnvSlot,
    let d' : LkDecodeEnvData := { d with slots := slotsF }
    LkEnvCleanBitDelta d.slots slotsF ∧ d'.bag = d.bag ∧ d'.es = d.es ∧
    sfSafeEnvInv (H, ext) envRaw d' ∧ v2EnvRecArityOk (H, ext) d' ∧
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      d'.mem (H, ext) envRaw ⋆ array64 namesPtr nms ⋆ F) m' ∧
    (∃ (regs0 regs1 : List RegionEntry) (live0 : AllocMap) (mRest0 : Mem 64),
      (MultiHeapInv rt regs0 live0 ⋆ d.mem (H, ext) envRaw ⋆ Eq mRest0) m0 ∧
      (MultiHeapInv rt regs1 live0 ⋆ d'.mem (H, ext) envRaw ⋆ Eq mRest0) m')
  let S : Spec [i64, i64, i64, i64, i64] [i32] := fun xs m Q' _ =>
    (rt, pool, envRaw, namesPtr, numNames, ()) = xs ∧ m0 = m ∧ Q = Q'
  suffices hHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_update_clean_induct_block" S from
    hHas (rt, pool, envRaw, namesPtr, numNames, ()) m0 Q _ ⟨rfl, rfl, rfl⟩
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, lk_obj_tag, lk_ctor_get, lk_cinfo_lparams,
      lk_cinfo_type, lk_env_clean_valid, lk_env_set_entry_clean, lk_sc_cinfo_is_safe_decl,
      lk_sc_env_find_local, lk_sc_cinfo_names_ok, lk_sc_expr_deps_clean])
    (f := lk_env_update_clean_induct_block)
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      lcc_scCore_sub_rtCoreEnv hCore hDecl hFl hAx hCk)
    (by t_kernel_rfl) lk_env_update_clean_induct_block_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  dsimp [lk_env_update_clean_induct_block]; unfold Func.wp lk_env_update_clean_induct_block_body
  obtain ⟨mZ0, mR0, hu0, hd0, ⟨_, hZ0⟩, hR0⟩ := sep_iff.mp (by fperm hm0 :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      (d.mem (H, ext) envRaw ⋆ array64 namesPtr nms ⋆ F)) m0)
  have hm0a : (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ LkPersistMem LkPersistMap.empty ⋆
      d.mem (H, ext) envRaw ⋆ array64 namesPtr nms ⋆ F) m0 := by
    have h0 := sep_iff.mpr ⟨mZ0, mR0, hu0, hd0, hZ0, hR0⟩; fperm h0
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm0a :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ d.mem (H, ext) envRaw ⋆ array64 namesPtr nms ⋆ F)) m0)
  have hPackTZ : ∀ (regs' : List RegionEntry) (slots' : List LkEnvSlot) (m' : Mem 64),
      SameRegionsGeom w.regs regs' → LkEnvCleanBitDelta d.slots slots' →
      (MultiHeapInv rt regs' w.live ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
        ({ d with slots := slots' } : LkDecodeEnvData).mem (H, ext) envRaw ⋆
        array64 namesPtr nms ⋆ F) m' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        ({ d with slots := slots' } : LkDecodeEnvData).mem (H, ext) envRaw ⋆
        array64 namesPtr nms ⋆ F) m' := by
    intro regs' slots' m' _ _ hm'
    let w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0 := { w with regs := regs' }
    have hcore := lkZoneCore_pack w'
      (F := LkPersistMem LkPersistMap.empty ⋆
        ({ d with slots := slots' } : LkDecodeEnvData).mem (H, ext) envRaw ⋆
        array64 namesPtr nms ⋆ F)
      (by dsimp only [LkZoneCoreData.mem, w'] at hm' ⊢; fperm hm')
    obtain ⟨mZ, mRest, hu, hd, hZ, hRest⟩ := sep_iff.mp (by fperm hcore :
      ((LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ LkPersistMem LkPersistMap.empty) ⋆
       (({ d with slots := slots' } : LkDecodeEnvData).mem (H, ext) envRaw ⋆
        array64 namesPtr nms ⋆ F)) m')
    have htz : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        (({ d with slots := slots' } : LkDecodeEnvData).mem (H, ext) envRaw ⋆
         array64 namesPtr nms ⋆ F)) m' :=
      sep_iff.mpr ⟨mZ, mRest, hu, hd, ⟨fun _ => Or.inr rfl, hZ⟩, hRest⟩
    fperm htz
  obtain ⟨mMhE0, mRest0, huR0, hdR0, hmMhE0, hmRest0⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW :
    ((MultiHeapInv rt w.regs w.live ⋆ d.mem (H, ext) envRaw) ⋆
      (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem LkPersistMap.empty ⋆ array64 namesPtr nms ⋆ F)) m0)
  have hm0Pin : (MultiHeapInv rt w.regs w.live ⋆ d.mem (H, ext) envRaw ⋆ Eq mRest0) m0 := by
    have h := sep_iff.mpr ⟨mMhE0, mRest0, huR0, hdR0, hmMhE0, rfl⟩; fperm h
  obtain ⟨Slack, hRepEnv, hm0Env⟩ := lcc_env_split_for_clean hEnv (by
    fperm hm0Pin : (d.mem (H, ext) envRaw ⋆ (MultiHeapInv rt w.regs w.live ⋆ Eq mRest0)) m0)
  have hm0Full : (MultiHeapInv rt w.regs w.live ⋆
      lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
      (if d.cap = 0#64 then emp else lkEnvSlots d.es d.slots) ⋆ Slack ⋆ Eq mRest0) m0 := by
    fperm hm0Env
  have hRet0 : Q (0#32, ()) m0 :=
    ⟨d.slots, lkEnvCleanBitDelta_refl _, rfl, rfl, hEnv, hAr, hm0,
      w.regs, w.regs, w.live, mRest0, hm0Pin, hm0Pin⟩
  apply wp_call_of_spec; apply FullWpL1Clean.sfCanonΓL1_has_env_clean_valid ro hnd
  dsimp only [vals, Arg.val, sfEnvCleanValidSpec]
  refine ⟨hEnv.1, d.qi, _, by unfold lkEnvFullMem lkEnvStructMem at hm0Full; fperm hm0Full, ?_⟩
  by_cases hcv : (d.qi &&& 256#32) = 0#32
  · rw [ite_eq_right (fun h => h hcv)]; c0_hsteps; exact hRet0
  rw [ite_eq_left hcv]
  by_cases hrt0 : rt = 0#64
  · subst hrt0; c0_hsteps; exact hRet0
  by_cases hnames0 : namesPtr = 0#64
  · subst hnames0; c0_hsteps; exact hRet0
  by_cases hnum0 : numNames = 0#64
  · subst hnum0; c0_hsteps; exact hRet0
  obtain ⟨hslen, hcapP, hKeys, hSlotCinfo⟩ := lcc_env_table_props hEnv
  let Fbase : Mem 64 → Prop := Slack ⋆ Eq mRest0
  c0_hsteps_nogrp; apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hnd
  dsimp only [vals, Arg.val, c0MheapMallocSpec]; refine ⟨w.regs, w.live,
    lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
      (if d.cap = 0#64 then emp else lkEnvSlots d.es d.slots) ⋆ Fbase,
    by dsimp only [Fbase]; fperm hm0Full, fun braw m1 hres1 => ?_⟩
  rcases hres1 with ⟨rfl, _, hm1⟩ |
      ⟨regs1, bCap, hgeom1, hbraw0, _, hb16, hbFit, _, _, _, hbNone, hm1⟩
  · c0_hsteps
    have hm1Pin : (MultiHeapInv rt w.regs w.live ⋆
        ({ d with slots := d.slots } : LkDecodeEnvData).mem (H, ext) envRaw ⋆ Eq mRest0) m1 := by
      have h0 := sep_mono (P := lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64
          d.upGen ⋆ (if d.cap = 0#64 then emp else lkEnvSlots d.es d.slots) ⋆ Slack)
        (P' := ({ d with slots := d.slots } : LkDecodeEnvData).mem (H, ext) envRaw)
        (fun _ hx => hRepEnv d.slots _ (lkEnvCleanBitDelta_refl _) hx)
        (by dsimp only [Fbase] at hm1; fperm hm1)
      fperm h0
    have hm1' := hPackTZ w.regs d.slots m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
      (lkEnvCleanBitDelta_refl _)
      (by have h := sep_mono (fun mx hmx => hmx ▸ hmRest0)
            (by fperm hm1Pin : (Eq mRest0 ⋆ _) m1); fperm h)
    exact ⟨d.slots, lkEnvCleanBitDelta_refl _, rfl, rfl, hEnv, hAr, hm1',
      w.regs, w.regs, w.live, mRest0, hm0Pin, hm1Pin⟩
  have hb16' : 16 ≤ bCap := by simpa using hb16
  obtain ⟨a0, b0, hm1c⟩ := lcc_region_to_2cells64 hb16' (by omega) (by fperm hm1 :
    (region braw bCap ⋆ (MultiHeapInv rt regs1 (AllocMap.insert w.live braw bCap) ⋆
      lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
      (if d.cap = 0#64 then emp else lkEnvSlots d.es d.slots) ⋆ Fbase)) m1)
  clear hm1; sym => fsteps_nogrp; ftactic =>
    rename_i m2 hm2
    have hBlkRest : (MultiHeapInv rt regs1 (AllocMap.insert w.live braw bCap) ⋆
        (cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
         region (braw + 16#64) (bCap - 16) ⋆
         lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
         (if d.cap = 0#64 then emp else lkEnvSlots d.es d.slots) ⋆ Fbase)) m2 := by fperm hm2
    obtain ⟨mMh2, mEnvBlk, hu2, hd2, hMh2, hEnvBlk2⟩ := sep_iff.mp hBlkRest
    have hinv2 : LkLiveHeapInv rt H m2 := by
      let wB : LkZoneCoreData rt H [] LkHeapMap.empty 0 (AllocMap.insert ext braw bCap) 0 :=
        { regs := regs1, live := AllocMap.insert w.live braw bCap,
          rm := w.rm, addrs := w.addrs, dsRest := w.dsRest, dsCapBytes := w.dsCapBytes,
          nd := w.nd, qnd := w.qnd, disjHQ := w.disjHQ, domH := w.domH, domQ := w.domQ,
          delLen := w.delLen, delLe := w.delLe, hMinCap := w.hMinCap, liveObjs := w.liveObjs,
          cap0 := w.cap0,
          capPos := fun hpos =>
            let ⟨h1, h2, h3, h4, h5⟩ := w.capPos hpos
            ⟨h1, by
              have hne : w.rm.delStack ≠ braw := fun h => by rw [h, hbNone] at h2; cases h2
              rw [AllocMap.insert_ne _ hne]; exact h2, h3, h4, h5⟩,
          extra := fun q c hqc => (by
            by_cases hqb : q = braw
            · subst hqb; rw [AllocMap.insert_self] at hqc ⊢; exact hqc
            · rw [AllocMap.insert_ne _ hqb] at hqc ⊢; exact w.extra q c hqc),
          objWf := fun q o hqo => (by
            rcases hqo with h1 | h2
            · have hw := w.objWf q o (Or.inl h1)
              have hne : q ≠ braw := fun h => by
                have hliveQ := hw.2.2.2.2.1; rw [h, hbNone] at hliveQ; cases hliveQ
              refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
                by rw [AllocMap.insert_ne _ hne]; exact hw.2.2.2.2.1, hw.2.2.2.2.2.1,
                fun d0 l hdl => ?_⟩
              have ⟨a, b, hl⟩ := hw.2.2.2.2.2.2 d0 l hdl
              have hneM : d0 ≠ braw := fun h => by rw [h, hbNone] at hl; cases hl
              exact ⟨a, b, by rw [AllocMap.insert_ne _ hneM]; exact hl⟩
            · cases h2),
          liveDom := fun q => (by
            by_cases hqb : q = braw
            · subst hqb; simp [AllocMap.insert_self]
            · rw [AllocMap.insert_ne _ hqb, w.liveDom q, AllocMap.insert_ne _ hqb]) }
      have hcore := lkZoneCore_pack wB
        (F := LkPersistMem LkPersistMap.empty ⋆
          cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
          region (braw + 16#64) (bCap - 16) ⋆
          lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
          (if d.cap = 0#64 then emp else lkEnvSlots d.es d.slots) ⋆ Slack ⋆
          array64 namesPtr nms ⋆ F)
        (by dsimp only [LkZoneCoreData.mem, wB]
            have h0 := sep_mono (fun mx hmx => hmx ▸ hmRest0)
              (by dsimp only [Fbase] at hm2; fperm hm2 : (Eq mRest0 ⋆ _) m2)
            fperm h0)
      exact lkTwoZoneExt_to_liveHeapInv (by
        obtain ⟨mZ, mRest, hu, hd, hZ, hRest⟩ := sep_iff.mp (by fperm hcore :
          ((LkZoneCoreInv rt H [] LkHeapMap.empty 0 (AllocMap.insert ext braw bCap) 0 ⋆
            LkPersistMem LkPersistMap.empty) ⋆
           (cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
            region (braw + 16#64) (bCap - 16) ⋆
            lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
            (if d.cap = 0#64 then emp else lkEnvSlots d.es d.slots) ⋆ Slack ⋆
            array64 namesPtr nms ⋆ F)) m2)
        exact sep_iff.mpr ⟨mZ, mRest, hu, hd, ⟨fun _ => Or.inr rfl, hZ⟩, hRest⟩)
        hInv.1.2.2.2.2.2.1
    have hFrEnv : SfLiveHeapInFrame rt H (AllocMap.insert w.live braw bCap) mEnvBlk :=
      sfLiveHeapInFrame_of_inv hinv2 (sep_iff.mpr ⟨mMh2, mEnvBlk, hu2, hd2, hMh2, rfl⟩)
    have hTabFr : SfEnvTableInFrame H envRaw d.es d.cap d.len d.tombs d.ver d.upGen d.qi d.tl
        d.slots mEnvBlk :=
      ⟨hEnv.1, hslen, hcapP, hKeys, cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
        region (braw + 16#64) (bCap - 16) ⋆ Fbase, by fperm hEnvBlk2⟩
    have hBlkFr : SfCleanBlkAt H braw namesPtr numNames nms mEnvBlk :=
      ⟨hbraw0, hnumLe, hfit, fun k hk hkl => let ⟨nmV, hnm, _⟩ := hNmsOk k hk hkl; ⟨nmV, hnm⟩,
        _, by
          have h0 := sep_mono (fun mx hmx => hmx ▸ hmRest0)
            (by dsimp only [Fbase] at hEnvBlk2; fperm hEnvBlk2 : (Eq mRest0 ⋆ _) mEnvBlk)
          fperm h0⟩
    have hErBraw : AllocMap.erase (AllocMap.insert w.live braw bCap) braw = w.live := by
      funext q; by_cases hq : q = braw
      · subst hq; rw [AllocMap.erase_self, hbNone]
      · rw [AllocMap.erase_ne _ hq, AllocMap.insert_ne _ hq]
    rintro ⟨_Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩; dsimp only [Blocks.get] at hJbrk
    have hAfter1 : ∀ (okF : BitVec 32) (iF : BitVec 64) (regsF : List RegionEntry) (mF : Mem 64),
        SameRegionsGeom w.regs regsF →
        (MultiHeapInv rt regsF (AllocMap.insert w.live braw bCap) ⋆ Eq mEnvBlk) mF →
        _Jbrk (okF, iF, ()) mF := by
      intro okF iF regsF mF hgF hmF
      refine hJbrk _ _ ?_
      have hFreeFinal : ∀ (slotsF : List LkEnvSlot) (mEnd : Mem 64),
          LkEnvCleanBitDelta d.slots slotsF →
          (MultiHeapInv rt regsF (AllocMap.insert w.live braw bCap) ⋆
            cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
            region (braw + 16#64) (bCap - 16) ⋆
            lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
            (if d.cap = 0#64 then emp else lkEnvSlots d.es slotsF) ⋆ Fbase) mEnd →
          wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
            (.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
              (.var rt, .var braw, ()) fun _ =>
              .ret (rs := [i32]) ((Arg.var okF : Arg Val i32), ())) mEnd := by
        intro slotsF mEnd hDelta hmEnd
        have hmReg := lcc_2cells64_to_region hb16' (by omega) (by fperm hmEnd :
          (cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
            region (braw + 16#64) (bCap - 16) ⋆
            (MultiHeapInv rt regsF (AllocMap.insert w.live braw bCap) ⋆
             lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
             (if d.cap = 0#64 then emp else lkEnvSlots d.es slotsF) ⋆ Fbase)) mEnd)
        apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
        dsimp only [vals, Arg.val, c0MheapFreeSpec]
        refine ⟨regsF, AllocMap.insert w.live braw bCap,
          lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
            (if d.cap = 0#64 then emp else lkEnvSlots d.es slotsF) ⋆ Fbase, ?_⟩
        rw [ite_eq_right hbraw0]
        refine ⟨bCap, AllocMap.insert_self _ _ _, by fperm hmReg,
          fun regsEnd mOut hgEnd hmOut => ?_⟩
        rw [hErBraw] at hmOut
        obtain ⟨hbagEq, hesEq, hEnv', hAr'⟩ := lcc_cleanBitDelta_preserves_env hDelta hEnv hAr
        have hmOutPin : (MultiHeapInv rt regsEnd w.live ⋆
            ({ d with slots := slotsF } : LkDecodeEnvData).mem (H, ext) envRaw ⋆ Eq mRest0) mOut :=
          by
            have h0 := sep_mono (P := lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver
                0#64 d.upGen ⋆ (if d.cap = 0#64 then emp else lkEnvSlots d.es slotsF) ⋆ Slack)
              (P' := ({ d with slots := slotsF } : LkDecodeEnvData).mem (H, ext) envRaw)
              (fun _ hx => hRepEnv slotsF _ hDelta hx)
              (by dsimp only [Fbase] at hmOut; fperm hmOut)
            fperm h0
        have hmOutTZ := hPackTZ regsEnd slotsF mOut (lcc_geom_trans hgF hgEnd) hDelta
          (by have h := sep_mono (fun mx hmx => hmx ▸ hmRest0)
                (by fperm hmOutPin : (Eq mRest0 ⋆ _) mOut); fperm h)
        c0_hsteps
        exact ⟨slotsF, hDelta, hbagEq, hesEq, hEnv', hAr', hmOutTZ,
          w.regs, regsEnd, w.live, mRest0, hm0Pin, hmOutPin⟩
      have hmFullF : (MultiHeapInv rt regsF (AllocMap.insert w.live braw bCap) ⋆
          cell64 braw namesPtr ⋆ cell64 (braw + 8#64) numNames ⋆
          region (braw + 16#64) (bCap - 16) ⋆
          lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
          (if d.cap = 0#64 then emp else lkEnvSlots d.es d.slots) ⋆ Fbase) mF := by
        have h0 := sep_mono_r (fun _ h => h ▸ hEnvBlk2) hmF; fperm h0
      exact lcc_induct_blk_loop2_wp ro hnd (pool := pool) hEnv hInv hnumLe hbNone
        (fun i hi hil => let ⟨nm, hnm, _⟩ := hNmsOk i hi hil; ⟨nm, hnm⟩) hslen hcapP hKeys
        (fun _ hx => ⟨lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
          LkPersistMem LkPersistMap.empty ⋆ Slack ⋆ F,
          by have h0 := sep_mono (fun mx hmx => hmx ▸ hmRest0)
               (by dsimp only [Fbase] at hx; fperm hx : (Eq mRest0 ⋆ _) _); fperm h0⟩)
        (fun _ hx => ⟨lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
          Slack ⋆ array64 namesPtr nms ⋆ F,
          by have h0 := sep_mono (fun mx hmx => hmx ▸ hmRest0)
               (by dsimp only [Fbase] at hx; fperm hx : (Eq mRest0 ⋆ _) _); fperm h0⟩)
        hmFullF hFreeFinal
    refine wp_while_record (ts := [i32, i64])
      (α := BitVec 32 × BitVec 64 × List RegionEntry)
      (fun s => (s.1, s.2.1, ())) (fun s => numNames.toNat - s.2.1.toNat)
      (fun s => s.2.1.toNat ≤ numNames.toNat ∧ SameRegionsGeom w.regs s.2.2)
      (fun s => MultiHeapInv rt s.2.2 (AllocMap.insert w.live braw bCap) ⋆ Eq mEnvBlk) emp
      (fun _ hL1 => hL1 (1#32, 0#64, regs1) m2 ⟨Nat.zero_le _, hgeom1⟩
        (by rw [sep_emp]; exact sep_iff.mpr ⟨mMh2, mEnvBlk, hu2, hd2, hMh2, rfl⟩))
      fun _ ⟨ok, i, regsI⟩ mI ⟨hiLe, hgI⟩ hmI ih1 => ?_
    rw [sep_emp] at hmI; dsimp only [Blocks.get] at hiLe hgI ⊢
    by_cases hcont : i.toNat < numNames.toNat ∧ ok ≠ 0#32
    · rcases hcont with ⟨hiLt, hokNe⟩
      have hultI : i.ult numNames = true := by simp [BitVec.ult, hiLt]
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hil : i.toNat < nms.length := by omega
      obtain ⟨nmV, hnmV, _⟩ := hNmsOk i.toNat hiLt hil
      have hinvI : LkLiveHeapInv rt H mI :=
        sfLiveHeapInFrame_to_inv hFrEnv (fun _ _ h => h) (Extra := emp)
          (by simpa [sep_emp] using hmI)
      have hTabI : SfLocalEnvLiveTable H envRaw d.es d.cap d.len d.tombs d.ver d.upGen d.qi d.tl
          d.slots mI := sfEnvTableInFrame_to_mem hTabFr (by fperm hmI)
      have hBlkI : SfCleanBlkAt H braw namesPtr numNames nms mI :=
        sfCleanBlkAt_of_frame hBlkFr (by fperm hmI)
      obtain ⟨Rarr, hmArr⟩ := lcc_array64_cell_at hil
        (by
          have h0 := sep_mono_r (fun _ h => h ▸ hEnvBlk2) hmI
          have h1 := sep_mono (fun mx hmx => hmx ▸ hmRest0)
            (by dsimp only [Fbase] at h0; fperm h0 : (Eq mRest0 ⋆ _) mI)
          fperm h1 : (array64 namesPtr nms ⋆ _) mI)
      have hsh : namesPtr + i * 8#64 = namesPtr + BitVec.ofNat 64 i.toNat * 8#64 := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [← hsh] at hmArr
      c0_hsteps_nogrp; refine wp_load_cell64 hmArr ?_
      apply wp_call_of_spec; apply lcc_has_sc_env_find_local_slot_ro ro hnd
      dsimp only [vals, Arg.val, lccFindLocalSlotRoSpec]
      refine ⟨rt, H, nmV, d.es, d.cap, d.len, d.tombs, d.ver, d.upGen, d.qi, d.tl, d.slots,
        hinvI, hnmV, hTabI, fun ci hciSlot => ?_⟩
      rcases hciSlot with rfl | ⟨ent, hent, hst1, rfl⟩
      · have hBr := hAfter1 0#32 i regsI mI hgI hmI; clear ih1 hAfter1 hJbrk; c0_hsteps; exact hBr
      obtain ⟨ciVal, hciL⟩ := hSlotCinfo ent hent hst1
      obtain ⟨hdrCi, RhCi, hci0, hcins, hciand, htagCi, hmHCi⟩ := lcc_cinfo_tag_base hinvI hciL
      c0_hsteps_nogrp; apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
      dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hcins])]
      refine ⟨hdrCi, RhCi, hmHCi, ?_⟩; rw [htagCi]
      by_cases hKind567 : (∃ iv, ciVal = .inductInfo iv) ∨ (∃ cv, ciVal = .ctorInfo cv) ∨
          (∃ rv, ciVal = .recInfo rv)
      · obtain ⟨vp, cvp, lp, tp, lpsE, tyE, Rci, Rv, R1, R2, hRci, hRv, hR1, hR2, hlps, hty,
          hRecOpt⟩ := lcc_cinfo_ind_fields hinvI hciL hKind567
        have hci0L : LiveCInfoIn H ent.cinfo ciVal := hciL
        rintro ⟨_Jsafe, ⟨⟩⟩ ⟨hJsafe, _⟩; dsimp only [Blocks.get] at hJsafe
        suffices hSafe : _Jsafe () mI by
          clear ih1 hAfter1 hJbrk hJsafe
          rcases hKind567 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            (dsimp only [LkConstInfo.kind]; c0_hsteps; exact hSafe)
        refine hJsafe () mI ?_
        apply wp_call_of_spec; apply sfCanonΓL1_has_sc_cinfo_is_safe_decl_ind ro hnd
        dsimp only [vals, Arg.val, sfScCinfoIsSafeDeclIndRoSpec]
        refine ⟨rt, H, nmV, ciVal, hinvI, hnmV, hci0L, hKind567, fun rcS => ?_⟩
        by_cases hrcS : rcS = 0#32
        · subst hrcS; have hBr := hAfter1 0#32 i regsI mI hgI hmI
          clear ih1 hAfter1 hJbrk hJsafe; c0_hsteps; exact hBr
        c0_hsteps_nogrp; apply wp_call_of_spec; apply sfCanonΓL1_has_sc_cinfo_names_ok_blk ro hnd
        dsimp only [vals, Arg.val, sfScCinfoNamesOkBlkRoSpec]
        refine ⟨rt, H, nmV, ciVal, d.es, d.cap, d.len, d.tombs, d.ver, d.upGen, d.qi, d.tl,
          d.slots, namesPtr, numNames, nms, hinvI, hnmV, hci0L, hKind567, hTabI, hBlkI,
          fun rcN => ?_⟩
        by_cases hrcN : rcN = 0#32
        · subst hrcN; have hBr := hAfter1 0#32 i regsI mI hgI hmI
          clear ih1 hAfter1 hJbrk hJsafe; c0_hsteps; exact hBr
        c0_hsteps_nogrp
        apply wp_call_of_spec; apply FullWpL1Clean.sfCanonΓL1_has_cinfo_lparams ro hnd
        dsimp only [vals, Arg.val, lkCinfoCValFieldSpec]
        refine ⟨vp, cvp, lp, Rci, Rv, R1, hRci, hRv,
          by simpa [(show 8 + 1 * 8 = 16 by decide)] using hR1, ?_⟩
        apply wp_call_of_spec; apply FullWpL1Clean.sfCanonΓL1_has_cinfo_type ro hnd
        dsimp only [vals, Arg.val, lkCinfoCValFieldSpec]
        refine ⟨vp, cvp, tp, Rci, Rv, R2, hRci, hRv,
          by simpa [(show 8 + 2 * 8 = 24 by decide)] using hR2, ?_⟩
        apply wp_call_of_spec; apply sfCanonΓL1_has_sc_expr_deps_clean_blk_gen ro hnd
        dsimp only [vals, Arg.val, sfScExprDepsCleanBlkGenSpec]
        refine ⟨hrt0, H, tyE, lpsE, d.es, d.cap, d.len, d.tombs, d.ver, d.upGen, d.qi, d.tl,
          d.slots, namesPtr, numNames, nms, regsI, AllocMap.insert w.live braw bCap, mEnvBlk,
          hinvI, hty, hlps, hTabFr, hBlkFr, hmI, fun rcTy rg1 m1 hg1 hm1 => ?_⟩
        have hg01 := lcc_geom_trans hgI hg1
        by_cases hrcTy : rcTy = 0#32
        · subst hrcTy; have hBr := hAfter1 0#32 i rg1 m1 hg01 hm1
          clear ih1 hAfter1 hJbrk hJsafe; c0_hsteps; exact hBr
        c0_hsteps_nogrp; rintro ⟨_Jnext1, ⟨⟩⟩ ⟨hJnext1, _⟩; dsimp only [Blocks.get] at hJnext1
        have hNext1 : ∀ (okN : BitVec 32) (rgN : List RegionEntry) (mN : Mem 64),
            SameRegionsGeom w.regs rgN →
            (MultiHeapInv rt rgN (AllocMap.insert w.live braw bCap) ⋆ Eq mEnvBlk) mN →
            _Jnext1 (okN, ()) mN := fun okN rgN mN hgN hmN => hJnext1 _ _ (by
          have hgo := ih1 (okN, i + 1#64, rgN) mN (by dsimp only; rw [hi1]; omega)
            ⟨by dsimp only; rw [hi1]; omega, hgN⟩ (by rw [sep_emp]; exact hmN)
          clear ih1 hAfter1 hJbrk hJsafe hJnext1; c0_hsteps; exact hgo)
        clear ih1 hAfter1 hJbrk hJsafe hJnext1
        by_cases hIsRec : ciVal.kind = 7
        · obtain ⟨rp, rulesE, hrp, hGetRec⟩ := hRecOpt hIsRec
          have hinv1 : LkLiveHeapInv rt H m1 :=
            sfLiveHeapInFrame_to_inv hFrEnv (fun _ _ h => h) (Extra := emp)
              (by simpa [sep_emp] using hm1)
          obtain ⟨Rci1, Rv61, hRci1, hRv61⟩ := hGetRec m1 hinv1
          rw [hIsRec]; c0_hsteps_nogrp
          apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
          dsimp only [vals, Arg.val, lkCtorGetSpec]; refine ⟨vp, Rci1, by simpa using hRci1, ?_⟩
          apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
          dsimp only [vals, Arg.val, lkCtorGetSpec]; refine ⟨rp, Rv61, by
            rw [show vp + 8#64 + ((6 : BitVec 32).setWidth 64 <<< 3) = vp + 56#64 by bv_omega]
            exact hRv61, ?_⟩
          c0_hsteps_nogrp; rintro ⟨_Jrec, ⟨⟩⟩ ⟨hJrec, _⟩; dsimp only [Blocks.get] at hJrec
          exact lcc_induct_blk_rec_rules_wp ro hnd hrt0 hg01 hlps hrp hFrEnv hTabFr hBlkFr hm1
            fun okR rsR stR rgR mR' hgR hmR' => hJrec _ _ (by
              by_cases hrs1 : rsR = 1#64
              · subst hrs1; have hn := hNext1 okR rgR mR' hgR hmR'
                clear hNext1 hJrec; c0_hsteps; exact hn
              · have hn := hNext1 0#32 rgR mR' hgR hmR'; clear hNext1 hJrec; c0_hsteps; exact hn)
        · have hn := hNext1 ok rg1 m1 hg01 hm1; clear hNext1
          rcases hKind567 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · dsimp only [LkConstInfo.kind]; c0_hsteps; exact hn
          · dsimp only [LkConstInfo.kind]; c0_hsteps; exact hn
          · exact absurd rfl hIsRec
      · have hBr := hAfter1 0#32 i regsI mI hgI hmI
        clear ih1 hAfter1 hJbrk hPackTZ hRepEnv hm0Env hm0Full hFrEnv hTabFr hBlkFr hm0 hEnv hAr
          hInv hNmsOk hKeys hSlotCinfo hmW hEnvBlk2 hm2
        have hNot567 : ciVal.kind ≠ 5 ∧ ciVal.kind ≠ 6 ∧ ciVal.kind ≠ 7 := by
          cases ciVal with
          | inductInfo _ => exact absurd (Or.inl ⟨_, rfl⟩) hKind567
          | ctorInfo _ => exact absurd (Or.inr (Or.inl ⟨_, rfl⟩)) hKind567
          | recInfo _ => exact absurd (Or.inr (Or.inr ⟨_, rfl⟩)) hKind567
          | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ =>
            dsimp only [LkConstInfo.kind]; exact ⟨by decide, by decide, by decide⟩
        have hk5 : BitVec.setWidth 32 (BitVec.ofNat 8 ciVal.kind) ≠ 5#32 := fun h =>
          hNot567.1 (by
            have h0 := congrArg BitVec.toNat h
            cases ciVal <;> simp only [LkConstInfo.kind] at h0 ⊢ <;>
              first | rfl | exact absurd h0 (by decide))
        have hk6 : BitVec.setWidth 32 (BitVec.ofNat 8 ciVal.kind) ≠ 6#32 := fun h =>
          hNot567.2.1 (by
            have h0 := congrArg BitVec.toNat h
            cases ciVal <;> simp only [LkConstInfo.kind] at h0 ⊢ <;>
              first | rfl | exact absurd h0 (by decide))
        have hk7 : BitVec.setWidth 32 (BitVec.ofNat 8 ciVal.kind) ≠ 7#32 := fun h =>
          hNot567.2.2 (by
            have h0 := congrArg BitVec.toNat h
            cases ciVal <;> simp only [LkConstInfo.kind] at h0 ⊢ <;>
              first | rfl | exact absurd h0 (by decide))
        generalize htagV : BitVec.setWidth 32 (BitVec.ofNat 8 ciVal.kind) = tagV at hk5 hk6 hk7 ⊢
        clear hKind567 hNot567 htagV
        rintro ⟨_Jdead, ⟨⟩⟩ _
        dsimp only; c0_hsteps; exact hBr
    · have hBr := hAfter1 ok i regsI mI hgI hmI; clear ih1 hAfter1 hJbrk
      by_cases hiLt : i.toNat < numNames.toNat
      · have hok0 : ok = 0#32 := Classical.byContradiction fun hne => hcont ⟨hiLt, hne⟩
        subst hok0; have hultI : i.ult numNames = true := by simp [BitVec.ult, hiLt]
        c0_hsteps; exact hBr
      · have hultI : i.ult numNames = false := by unfold BitVec.ult; exact decide_eq_false hiLt
        c0_hsteps; exact hBr

/-! ## 2. Private Helpers for `lk_env_erase` `qiBit` + `tl` Preservation -/

private theorem lcc_sfCanonΓL1_has_env_erase_extCore (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_erase"
      UnivV2CapstoneWireInd2EnvMut.lkEnvEraseExtCoreSpec := by
  have hO : List.Sublist [lk_dec] lkObj_fns :=
    lcc_sub_filt (fun f : Fn => f.name == "lk_dec") (by t_kernel_rfl)
  have hN : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    lcc_sub_filt (fun f : Fn => f.name == "lk_name_hash" || f.name == "lk_name_eq")
      (by t_kernel_rfl)
  have hCore : List.Sublist [lk_dec, lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
    simpa only [List.nil_append, List.append_nil, List.cons_append] using
      FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) hO hN (List.nil_sublist _)
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hEnvSub : List.Sublist [lk_env_erase] lkSfEnvLocalCore_fns :=
    lcc_sub_filt (fun f : Fn => f.name == "lk_env_erase") (by t_kernel_rfl)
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

private theorem lcc_envErase_qiBit_l1 (ro : RoState)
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
      (fun _ m' => ∃ (qi' : BitVec 32) (R' : Mem 64 → Prop),
        (qi' &&& 1#32) = (envData.qi &&& 1#32) ∧
        (cell (t := i32) (envRaw + 32#64) qi' ⋆ cell (t := i32) (envRaw + 36#64) envData.tl ⋆
          R') m') m := by
  let Q : Post [i32] := fun _ m' => ∃ (qi' : BitVec 32) (R' : Mem 64 → Prop),
    (qi' &&& 1#32) = (envData.qi &&& 1#32) ∧
    (cell (t := i32) (envRaw + 32#64) qi' ⋆ cell (t := i32) (envRaw + 36#64) envData.tl ⋆ R') m'
  refine ⟨Q, lcc_sfCanonΓL1_has_env_erase_extCore ro hnd _ m Q _ ?_, fun _ _ h => h⟩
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
            · by_cases ha : (a.state &&& 3#64) = 1#64
              · rw [ite_eq_left ha]; have := ih s htl hst; unfold bagAdd; omega
              · rw [ite_eq_right ha]; exact ih s htl hst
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
    have hQiBit : (qi' &&& 1#32) = (envData.qi &&& 1#32) := by
      dsimp only [qi']; split <;> (rw [BitVec.and_assoc]; rfl)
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
          intro s2 _ _ _ hl hmx h0; cases s2 with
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
      fun _ H1 m2 _ _ hInv1 hm2 => ?_
    refine v2HeapInv_dec hFr1 hInv1 hm2 fun _ H2 m3 _ _ _ hm3 => ?_
    dsimp only [Fenv1] at hm3; unfold lkEnvFullMem lkEnvStructMem at hm3
    exact ⟨qi', _, hQiBit, by fperm hm3⟩

/-! ## 3. Public `sfV2IndCanonPreEnv` Discharges -/

public section

/-- **Compiled Clean-Bit-Preserving `lk_env_update_clean_induct_block`
(`v2LiveCore_cleanInductBlock_of_canon`):**
discharges `lk_env_update_clean_induct_block` on real `sfV2IndCanonPreEnv`, returning
`envData' = { envData with slots := slotsF }` (`LkEnvCleanBitDelta envData.slots slotsF`,
preserving `envData'.qi = envData.qi`, `envData'.tl = envData.tl`,
`V2IndObsEnvTableAligned m' envData' lkenv5`, and `v2ObsEnvSlotsMatch H envData' lkenv5`)! -/
theorem v2LiveCore_cleanInductBlock_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {rt pool envRaw namesPtr numNames : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {d : LkDecodeEnvData} {nms : List (BitVec 64)} {lkenv5 : LkEnv}
    {F : Mem 64 → Prop} {m0 : Mem 64}
    (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hAr : v2EnvRecArityOk (H, ext) d)
    (hInv : v2HeapInv H (bagAdd d.bag R))
    (hnumLe : numNames.toNat ≤ nms.length) (hfit : nms.length * 8 < 2 ^ 64)
    (hNmsOk : ∀ k (_hk : k < numNames.toNat) (hkl : k < nms.length),
      ∃ nmV, LiveNameIn H (nms[k]'hkl) nmV ∧ HeapReach H (rcSupp R) (nms[k]'hkl))
    (hm0 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      d.mem (H, ext) envRaw ⋆ array64 namesPtr nms ⋆ F) m0)
    (hAl : V2IndObsEnvTableAligned m0 d lkenv5)
    (hSlot : v2ObsEnvSlotsMatch H d lkenv5) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_env_update_clean_induct_block"
      [i64, i64, i64, i64, i64] [i32] (rt, pool, envRaw, namesPtr, numNames, ()) m0
      (fun _ m' => ∃ slotsF : List LkEnvSlot,
        let d' : LkDecodeEnvData := { d with slots := slotsF }
        LkEnvCleanBitDelta d.slots slotsF ∧
        d'.bag = d.bag ∧ d'.es = d.es ∧
        sfSafeEnvInv (H, ext) envRaw d' ∧ v2EnvRecArityOk (H, ext) d' ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          d'.mem (H, ext) envRaw ⋆ array64 namesPtr nms ⋆ F) m' ∧
        V2IndObsEnvTableAligned m' d' lkenv5 ∧
        v2ObsEnvSlotsMatch H d' lkenv5 ∧
        (∃ (regs0 regs1 : List RegionEntry) (live0 : AllocMap) (mRest0 : Mem 64),
          (MultiHeapInv rt regs0 live0 ⋆ d.mem (H, ext) envRaw ⋆ Eq mRest0) m0 ∧
          (MultiHeapInv rt regs1 live0 ⋆ d'.mem (H, ext) envRaw ⋆ Eq mRest0) m'))
      (fun _ _ _ _ => False) := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1 := lcc_sfCanonΓL1_cleanInductBlock_delta (pool := pool) ro hnd hEnv hAr hInv hnumLe
    hfit hNmsOk hm0
  have hMono := sfCanonΓL1_postMono lkSfRtLiveMod ro
  refine lcc_l1_to_canon deps api hL2Sub ro hL1Le hB128 (by decide) ?_
  refine hMono _ _ _ _ _ _ _ _ (fun _ m' h => ?_) hL1
  rcases h with ⟨slotsF, hDelta, hBag, hEs, hEnv', hAr', hm', hPin⟩
  obtain ⟨hAl', hSlot'⟩ := v2LiveCore_cleanBitDelta_preserves hDelta hEnv hEnv' hInv
    (by rw [hBag]; exact hInv) (by fperm hm0) (by fperm hm') hAl hSlot
  exact ⟨slotsF, hDelta, hBag, hEs, hEnv', hAr', hm', hAl', hSlot', hPin⟩

/-- **Compiled `quot_init`-Bit & `trust_level`-Preserving `lk_env_erase` on `sfV2IndCanonPreEnv`
(`v2LiveCore_envErase_qiBit_canon`):**
proves that `lk_env_erase` preserves `(qi' &&& 1#32) = (envData.qi &&& 1#32)` and
`tl' = envData.tl` directly in memory on `sfV2IndCanonPreEnv` (ready to conjoin with
`v2ObsWire_envErase_of_canon`)! -/
theorem v2LiveCore_envErase_qiBit_canon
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
    (hCiNm : ci.name = nm) (hEnv : sfSafeEnvInv (H, ext) envRaw envData)
    (hNm : LiveNameIn H nmPtr nm) (hNmR : HeapReach H (rcSupp R) nmPtr)
    (hInv : v2HeapInv H (bagAdd envData.bag R))
    (hFr : LkExtFramed ext (envData.mem (H, ext) envRaw ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ F) m)
    (hAl : V2IndObsEnvTableAligned m envData (lkenv.setConst ci)) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_env_erase" [i64, i64, i64, i64] i32 (rt, pool, envRaw, nmPtr, ())
      (fun _ m' => ∃ (qi' : BitVec 32) (R' : Mem 64 → Prop),
        (qi' &&& 1#32) = (envData.qi &&& 1#32) ∧
        (cell (t := i32) (envRaw + 32#64) qi' ⋆ cell (t := i32) (envRaw + 36#64) envData.tl ⋆
          R') m') m := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  obtain ⟨Q2, hQ2, hk2⟩ := lcc_envErase_qiBit_l1 (pool := pool) ro hnd hCiNm hEnv hNm hNmR hInv
    hFr hm hAl
  exact ⟨Q2, lcc_l1_to_canon deps api hL2Sub ro hL1Le hB128 (by decide) hQ2, hk2⟩

end

#assert_std3 v2LiveCore_cleanInductBlock_of_canon
#assert_std3 v2LiveCore_envErase_qiBit_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreClean
