/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvMut
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Builders
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Callees Close — Compiled Env-Table Alignment, `22/22` Stage-4, `lk_mk_rec_name`, &
`lk_v2_ind_mk_app_n` (`SingleFile/UnivV2IndObsCalleesCloseEnv`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/
`abbrev .*Hyp`**):

1. **Universal Hash-Table Alignment Equivalence (`v2Obs_envTableAligned_iff_mem`):**
   characterizes `V2IndObsEnvTableAligned m d lkenv` on any `sfSafeEnvInv` + `v2HeapInv` heap
   by exact live-slot membership `(∃ s ∈ d.slots, (s.state &&& 3#64) = 1#64 ∧
   LiveNameIn H s.name nm) ↔ (lkenv.find? nm).isSome = true`.
2. **Compiled Table-Aligned `lk_env_add_const` (`sfCanonΓL1_has_v2Obs_envAddConst_aligned`):**
   discharges the 22nd/22 Stage-4 obligation (`hAddAl`) and Stage-3 `hAddAl` directly from
   `sfCanonΓL1_has_env_add_const_local` (`0` extern hyps!).
3. **Compiled Table-Aligned `lk_env_erase` (`sfCanonΓL1_has_v2Obs_envErase_aligned`):**
   discharges Stage-3 `hErAl` directly from compiled `lk_env_erase_extCore_wp` (`0` extern hyps!)
   whenever `lkenv.find? nm = none`.
4. **Complete `22/22` (`100.0%`!) Compiled `V2IndObsStage4Callees`
   (`v2Obs_stage4Callees_of_canon`):**
   plugs `sfCanonΓL1_has_v2Obs_envAddConst_aligned` directly into MR 189's
   `v2Obs_stage4Callees_of_addAl` (**0 extern hyps!**).
5. **Compiled Value-Preserving `lk_mk_rec_name` (`sfCanonΓL1_has_v2Obs_mkRecName`):**
   discharges Stage-1's exact `.str indNm "rec"` + `H ⊆_heap H'` contract directly from compiled
   `lk_mk_rec_name.body` (`0` extern hyps!).
6. **Compiled Value-Tracking `lk_v2_ind_mk_app_n` (`v2Obs_mkAppNVal_of_canon`):**
   discharges Pass-5's `v2ObsMkAppNValSpec` (`LiveExprIn H' r (v2Obs_lkMkAppN fnE argEs)`)
   directly from compiled `lk_v2_ind_mk_app_n.body` inside `sfV2IndCanonPreEnv` (`0` extern hyps!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseEnv

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.MpzBridge Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Level Core.Expr Core.ExprEq Core.Abstract
open Core.ProofsData Core.ProofsTwoZone Core.ProofsNameLevelCtors Core.ProofsCoreAlgName
open Env.Environment Env.Spec Env.Decl Env.ProofsEnv Env.ProofsDeclCtors Env.ProofsEnvMut
open Env.ProofsUpstreamBase
open TypeChecker.EngineWpState
open Kernel SimpleInductV2 Wp FullWpCanon FullWpBadHdr FullWpL1Env FullWpL1Env2
open FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivArenaTotalSafetyWpBase
open UnivArenaDriverWpBase UnivArenaDriverWpModeV
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivAddDeclCoreWpTable UnivAddDeclOwned
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_unpack_mh)
open UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open UnivTcCicEnvWpCompiled (sfLowerExtraSpecs)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivAlgExprWpBase (rcAddList)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivMpzBoundLeBase (heapReach_mono_le_sub heapReach_mono_leOn_sub)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivV2Layer1bGlue (sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1)
open UnivTcBudgetStepSoundL1 (sfTcReachL1Fns)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2CapstoneWireIndLast2 UnivV2CapstoneWireInd2EnvMut
open UnivV2IndObsBase UnivV2IndObsStage1 UnivV2IndObsStage3Base UnivV2IndObsStage4
open UnivV2IndObsDischargePass5Base UnivV2SoundStepLeafCloseInd
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsCalleesCloseEnv leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 0. Private Memory, Live-Object, & Table-Alignment Helpers -/

private theorem cc_twoZoneExt_obj_sep {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Mem 64 → Prop} {m : Mem 64} {o : LkHeapObj}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R) m) (ho : H p = some o) :
    ∃ F : Mem 64 → Prop, (o.atPtr p ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, htz, hR⟩ := sep_iff.mp hm
  unfold LkTwoZoneExtInv at htz
  obtain ⟨m1a, m1b, hu1, hd1, hcore, hpers⟩ := sep_iff.mp htz.2
  rcases hcore with ⟨regs, live, rm, addrs, dsRest, dsCap, _, _, _, hdom, _, _, _, _, _, _, _, _,
    _, _, hmem⟩
  have hcomb : (lkHeapObjsMem H addrs ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
       lkDelStackMem rm [] dsRest dsCap ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem LkPersistMap.empty ⋆ R)) m := by
    have h1 := sep_iff.mpr ⟨m1a, m1b, hu1, hd1, hmem, hpers⟩
    have h2 := sep_iff.mpr ⟨m1, m2, hu, hd, h1, hR⟩
    fperm h2
  have go : ∀ {as : List (BitVec 64)} {F0 : Mem 64 → Prop},
      p ∈ as → (lkHeapObjsMem H as ⋆ F0) m → ∃ F, (o.atPtr p ⋆ F) m := by
    intro as; induction as with
    | nil => intro _ hp _; cases hp
    | cons a as ih =>
      intro F0 hp h0; dsimp only [lkHeapObjsMem] at h0
      rcases List.mem_cons.mp hp with rfl | htl
      · rw [ho] at h0; exact ⟨lkHeapObjsMem H as ⋆ F0, by fperm h0⟩
      · cases hma : H a with
        | none =>
          rw [hma] at h0
          obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp h0
          obtain ⟨_, _, _, _, hFalse, _⟩ := sep_iff.mp hF
          exact False.elim hFalse
        | some oa =>
          rw [hma] at h0
          exact ih htl (by fperm h0 : (lkHeapObjsMem H as ⋆ (oa.atPtr a ⋆ F0)) m)
  exact go ((hdom p).mp ⟨o, ho⟩) hcomb

private theorem cc_array64_upCell64_at :
    ∀ (base : BitVec 64) (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64),
      (array64 base xs ⋆ R) m →
      ∀ (i : Nat) (hi : i < xs.length),
        UpCell64 m (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi)
  | _, [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | base, x :: xs, R, m, hm, 0, _ => by
    rw [array64_cons] at hm
    refine ⟨array64 (base + 8#64) xs ⋆ R, ?_⟩
    simp only [Nat.zero_mul, BitVec.add_zero]; fperm hm
  | base, x :: xs, R, m, hm, i + 1, hi => by
    rw [array64_cons] at hm
    have h1 := cc_array64_upCell64_at (base + 8#64) xs (cell64 base x ⋆ R) m
      (by fperm hm) i (Nat.lt_of_succ_lt_succ hi)
    have hadd : base + 8#64 + BitVec.ofNat 64 (i * 8) =
        base + BitVec.ofNat 64 ((i + 1) * 8) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [show (i + 1) * 8 = 8 + i * 8 by omega, Nat.add_mod_mod]
    rw [hadd] at h1; exact h1

private theorem cc_liveStr_to_strMemAt {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Mem 64 → Prop} {m : Mem 64} {bs : List UInt8}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R) m) (hs : LiveStrIn H p bs) :
    lkStringMemAt p bs m := by
  rcases hs with ⟨_, _, hfit, ⟨o, sz, arrCap, ulen, ho, _, hpay, hsz⟩ | ⟨_, _, _, _, hp, _⟩⟩
  · obtain ⟨F, hF⟩ := cc_twoZoneExt_obj_sep hm ho
    dsimp only [LkHeapObj.atPtr] at hF; rw [hpay, hsz] at hF
    dsimp only [LkObjPayload.atPtr] at hF
    have hsp : bytes (p + 32#64) (bs ++ [0]) =
        (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0]) := by
      unfold bytes; exact Mem.At_append_sep bs [0] (p + 32#64) (by simp; omega)
    rw [hsp] at hF
    exact ⟨hfit, _, by fperm hF⟩
  · cases hp

private theorem cc_liveNat_to_upNatAt {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R_bag : Bag} {R : Mem 64 → Prop} {m : Mem 64} {n : Nat}
    (hInv : v2HeapInv H R_bag) (hpR : HeapReach H (rcSupp R_bag) p)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R) m) (hn : LiveNatIn H p n) :
    UpNatAt m p n := by
  unfold UpNatAt
  rcases hn with (⟨hle, rfl⟩ | ⟨hgt, eo, mpA, mpS, mpD, limbs, lcap, ho, _, hpay, hdNe,
      hszEq, hpos, htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
  · rw [ite_eq_left hle]
  · rw [ite_eq_right (by omega)]
    have hwf := hInv.1.1 p eo ho
    have hlt := hInv.2.2 p eo mpA mpS mpD limbs lcap hpR ho hpay
    obtain ⟨F, hF⟩ := cc_twoZoneExt_obj_sep hm ho
    dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF
    dsimp only [LkObjPayload.atPtr] at hF; rw [ite_eq_right hdNe] at hF
    have hmpSEq : mpS = BitVec.ofNat 32 limbs.length := by
      apply BitVec.eq_of_toNat_eq
      rw [hszEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hmpSEq] at hF
    refine ⟨hwf.1, hwf.2, limbs, mpD, hpos, Nat.lt_trans hlt (by decide), htop, hval,
      ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
      cc_array64_upCell64_at mpD limbs _ m (by fperm hF)⟩
  · cases hp

private theorem cc_bytes_u64_at24 (p h : BitVec 64) :
    bytes (p + BitVec.ofNat 64 (8 + 2 * 8)) (scalarToBytes i64 h) = cell64 (p + 24#64) h := rfl

private theorem cc_liveName_to_upNameAt {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R_bag : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    (hInv : v2HeapInv H R_bag) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R) m) :
    ∀ {p : BitVec 64} {nm : LkName},
      HeapReach H (rcSupp R_bag) p → LiveNameIn H p nm → UpNameAt m p nm
  | p, .anonymous, _, h => h
  | p, .str pre bs, hpR, ⟨pp, sp, hc, hpre, hs⟩ => by
    have hppR : HeapReach H (rcSupp R_bag) pp :=
      TwoZoneReach.step hpR (Or.inl ⟨1, [pp, sp], scalarToBytes i64 (LkName.str pre bs).hash,
        hc, List.mem_cons_self⟩)
    rcases hc with ⟨hpNe, hpNs, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := cc_twoZoneExt_obj_sep hm ho
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [pp, sp].length = 2 from rfl, cc_bytes_u64_at24] at hF
      have htag8 : o.hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
      exact ⟨hpNe, hpNs, ⟨o.hdr, htag8, _, by fperm hF⟩, pp, sp,
        ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
        cc_liveName_to_upNameAt hInv hm hppR hpre, cc_liveStr_to_strMemAt hm hs⟩
    · cases hp0
  | p, .num pre n, hpR, ⟨pp, np, hc, hpre, hn⟩ => by
    have hppR : HeapReach H (rcSupp R_bag) pp :=
      TwoZoneReach.step hpR (Or.inl ⟨2, [pp, np], scalarToBytes i64 (LkName.num pre n).hash,
        hc, List.mem_cons_self⟩)
    have hnpR : HeapReach H (rcSupp R_bag) np :=
      TwoZoneReach.step hpR (Or.inl ⟨2, [pp, np], scalarToBytes i64 (LkName.num pre n).hash,
        hc, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    rcases hc with ⟨hpNe, hpNs, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := cc_twoZoneExt_obj_sep hm ho
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [pp, np].length = 2 from rfl, cc_bytes_u64_at24] at hF
      have htag8 : o.hdr.tag = 2#8 := BitVec.eq_of_toNat_eq htag
      exact ⟨hpNe, hpNs, ⟨o.hdr, htag8, _, by fperm hF⟩, pp, np,
        ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
        cc_liveName_to_upNameAt hInv hm hppR hpre, cc_liveNat_to_upNatAt hInv hnpR hm hn⟩
    · cases hp0

private theorem cc_liveName_liveObj {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem cc_liveCInfo_liveObj {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) : LkLiveObjAtH H p := by
  cases ci with
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _
  | ctorInfo _ | recInfo _ =>
    rcases h with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem cc_liveCInfo_ne_zero {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) : p ≠ 0#64 := by
  cases ci with
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _
  | ctorInfo _ | recInfo _ =>
    rcases h with ⟨_, hc, _⟩; exact hc.1

private theorem cc_bagOfEnvSlots_pos {ss : List LkEnvSlot} {s : LkEnvSlot}
    (hm : s ∈ ss) (hu : (s.state &&& 3#64) = 1#64) :
    0 < bagOfEnvSlots ss s.name ∧ 0 < bagOfEnvSlots ss s.cinfo := by
  induction ss with
  | nil => cases hm
  | cons x xs ih =>
    dsimp only [bagOfEnvSlots]
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [ite_eq_left hu]
      exact ⟨bagAdd_pos_left (bagSingle_pos s.name),
             bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos s.cinfo))⟩
    · have ⟨h1, h2⟩ := ih htl
      by_cases hx : (x.state &&& 3#64) = 1#64
      · rw [ite_eq_left hx]
        exact ⟨bagAdd_pos_right (bagAdd_pos_right h1), bagAdd_pos_right (bagAdd_pos_right h2)⟩
      · rw [ite_eq_right hx]; exact ⟨h1, h2⟩

private theorem cc_slotsMeta_of_envInv {rt envRaw : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {d : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64}
    (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hes : d.es ≠ 0#64)
    (hInv : v2HeapInv H (bagAdd d.bag R))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m) :
    ∃ kns : Nat → Option LkName,
      LkEnvSlotsMeta m d.slots kns ∧
      ∀ (i : Nat) (hi : i < d.slots.length), ((d.slots[i]'hi).state &&& 3#64) = 1#64 →
        ∀ nm0, kns i = some nm0 → LiveNameIn H (d.slots[i]'hi).name nm0 := by
  have hsnd := (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.1
  let kns : Nat → Option LkName := fun i =>
    if hi : i < d.slots.length then
      if hu : ((d.slots[i]'hi).state &&& 3#64) = 1#64 then
        some (Classical.choose (hsnd (d.slots[i]'hi) (List.getElem_mem hi) hu))
      else none
    else none
  refine ⟨kns, fun i hi hu => ?_, fun i hi hu nm0 hkn => ?_⟩
  · have hspec := Classical.choose_spec (hsnd (d.slots[i]'hi) (List.getElem_mem hi) hu)
    let nm0 := Classical.choose (hsnd (d.slots[i]'hi) (List.getElem_mem hi) hu)
    obtain ⟨_, hnm0, _, _, _⟩ := hspec
    have hpos : 0 < bagAdd d.bag R (d.slots[i]'hi).name := by
      have hp := (cc_bagOfEnvSlots_pos (List.getElem_mem hi) hu).1
      unfold bagAdd LkDecodeEnvData.bag; omega
    have hUp0 := cc_liveName_to_upNameAt hInv (by fperm hm) (TwoZoneReach.root hpos) hnm0
    exact ⟨nm0, by simp [kns, hi, hu, nm0], hUp0.ne_zero, hUp0⟩
  · simp only [kns, hi, ↓reduceDIte, hu, Option.some.injEq] at hkn; subst hkn
    exact (Classical.choose_spec (hsnd (d.slots[i]'hi) (List.getElem_mem hi) hu)).choose_spec.1

/-! ## 1. Universal Hash-Table Alignment Equivalence (`v2Obs_envTableAligned_iff_mem`) -/

public section

/-- **Universal Hash-Table Alignment Equivalence (`v2Obs_envTableAligned_iff_mem`):**
on ANY `sfSafeEnvInv` + `v2HeapInv` state, `V2IndObsEnvTableAligned m d lkenv` holds iff the set
of live names in occupied slots of `d.slots` equals the domain of `lkenv.find?`! -/
theorem v2Obs_envTableAligned_iff_mem {rt envRaw : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {d : LkDecodeEnvData} {lkenv : LkEnv} {F : Mem 64 → Prop} {m : Mem 64}
    (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hInv : v2HeapInv H (bagAdd d.bag R))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m) :
    V2IndObsEnvTableAligned m d lkenv ↔
      ∀ nm : LkName,
        (∃ s ∈ d.slots, (s.state &&& 3#64) = 1#64 ∧ LiveNameIn H s.name nm) ↔
        (lkenv.find? nm).isSome = true := by
  unfold V2IndObsEnvTableAligned
  by_cases hes : d.es = 0#64
  · have h0 := hEnv.2.1 hes
    rw [ite_eq_right (fun h => h.2 hes)]
    constructor
    · intro hAll nm
      simp only [h0.2.2.2.1, List.not_mem_nil, false_and, exists_false, hAll nm,
        Option.isSome_none, Bool.false_eq_true]
    · intro hIff nm
      have h := hIff nm
      simp only [h0.2.2.2.1, List.not_mem_nil, false_and, exists_false] at h
      cases hf : lkenv.find? nm with
      | none => rfl
      | some _ => rw [hf] at h; exact False.elim (h.mpr rfl)
  · obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, hpwf, hsnd, _, _⟩ := hEnv.2.2 hes
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    rw [ite_eq_left ⟨hcapNe, hes⟩]
    have hSlotIff : ∀ (kns : Nat → Option LkName), LkEnvSlotsMeta m d.slots kns →
        ∀ nm : LkName,
          (match lkEnvFindSlot d.slots kns nm.hash nm (d.cap - 1#64)
              (nm.hash &&& (d.cap - 1#64)) d.cap.toNat with
            | some j => (d.slots[j]!).cinfo ≠ 0#64
            | none => False) ↔
          (∃ s ∈ d.slots, (s.state &&& 3#64) = 1#64 ∧ LiveNameIn H s.name nm) := by
      intro kns hMeta nm
      have hknsLive : ∀ (i : Nat) (hi : i < d.slots.length),
          ((d.slots[i]'hi).state &&& 3#64) = 1#64 →
          ∃ nm0, kns i = some nm0 ∧ LiveNameIn H (d.slots[i]'hi).name nm0 := by
        intro i hi hu
        obtain ⟨knm, hki, _, hUpK⟩ := hMeta i hi hu
        obtain ⟨nm1, _, hnm1, _, _, _⟩ := hsnd (d.slots[i]'hi) (List.getElem_mem hi) hu
        have hpos : 0 < bagAdd d.bag R (d.slots[i]'hi).name := by
          have hp := (cc_bagOfEnvSlots_pos (List.getElem_mem hi) hu).1
          unfold bagAdd LkDecodeEnvData.bag; omega
        have hUp1 := cc_liveName_to_upNameAt hInv (by fperm hm) (TwoZoneReach.root hpos) hnm1
        have hEq := upNameAt_det hUpK hUp1
        exact ⟨knm, hki, hEq ▸ hnm1⟩
      cases hfs : lkEnvFindSlot d.slots kns nm.hash nm (d.cap - 1#64)
          (nm.hash &&& (d.cap - 1#64)) d.cap.toNat with
      | none =>
        constructor
        · intro hF; exact False.elim hF
        · rintro ⟨s, hs, hu, hLive⟩
          exact lkEnvFindSlot_none_not_in hcapNe hpow hsl hpwf
            (fun s0 hs0 hu0 => let ⟨nm0, _, hn0, hh0, _, _⟩ := hsnd s0 hs0 hu0; ⟨nm0, hn0, hh0⟩)
            hknsLive hInv.1.1 hfs s hs hu hLive
      | some j =>
        obtain ⟨hj, hju, _, hkj⟩ := lkEnvFindSlot_some_props hfs
        obtain ⟨nm0, hkj0, hnm0⟩ := hknsLive j hj hju
        have hnmEq : nm0 = nm := Option.some.inj (hkj0.symm.trans hkj)
        subst hnmEq
        obtain ⟨_, ci0, _, _, hci0, _⟩ := hsnd (d.slots[j]'hj) (List.getElem_mem hj) hju
        have hgetB : d.slots[j]! = d.slots[j]'hj := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
        have hciNe : (d.slots[j]!).cinfo ≠ 0#64 := hgetB ▸ cc_liveCInfo_ne_zero hci0
        exact ⟨fun _ => ⟨d.slots[j]'hj, List.getElem_mem hj, hju, hnm0⟩, fun _ => hciNe⟩
    constructor
    · rintro ⟨kns, _, _, _, _, _, hMeta, hIff⟩ nm
      exact (hSlotIff kns hMeta nm).symm.trans (hIff nm)
    · intro hMem
      obtain ⟨kns, hMeta, _⟩ := cc_slotsMeta_of_envInv hEnv hes hInv hm
      obtain ⟨mE, mRest, hu, hd, hEm, _⟩ := sep_iff.mp (by fperm hm :
        (d.mem (H, ext) envRaw ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
      unfold LkDecodeEnvData.mem at hEm; rw [ite_eq_right hes, htok] at hEm
      have hSlots : ∃ Rs, (lkEnvSlots d.es d.slots ⋆ Rs) m :=
        ⟨_, by have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩; fperm t⟩
      obtain ⟨Rs, hSlots⟩ := hSlots
      exact ⟨kns, Rs, hpow, hclt, hsl, hSlots, hMeta,
        fun nm => (hSlotIff kns hMeta nm).trans (hMem nm)⟩

end

/-! ## 2. Compiled Table-Aligned `lk_env_add_const` (`hAddAl`, `0` Extern Hyps!) -/

private theorem cc_env_rehash_esDisj {rt envRaw : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {d : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64}
    (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0)
    (hEnv : sfSafeEnvInv (H, ext) envRaw d)
    (hwmem : (w.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆ (d.mem (H, ext) envRaw ⋆ F))) m)
    (hes : d.es ≠ 0#64) :
    H d.es = none ∧ (0 < w.rm.delCap → d.es ≠ w.rm.delStack) ∧
      (∀ q o lc, (H q = some o ∨ LkHeapMap.empty q = some o) →
        o.pay.mpzBuf? = some (d.es, lc) → False) ∧ d.es ∉ w.addrs := by
  obtain ⟨mW, mRestW, huW, hdW, hwM, hRestW⟩ := sep_iff.mp hwmem
  obtain ⟨mP, mEFW, huP, hdP, hPm, hEFW⟩ := sep_iff.mp hRestW
  obtain ⟨mEW, mFW, huEW, hdEW, hEmW, hFmW⟩ := sep_iff.mp hEFW
  unfold LkDecodeEnvData.mem at hEmW; rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hEmW
  have hEsM : ∀ mS, (lkEnvSlots d.es d.slots ⋆
      lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) mS →
      d.es ∈ mS := fun _ hS => by
    have hclt := (hEnv.2.2 hes).2.2.1
    have hsl := (hEnv.2.2 hes).2.2.2.2.2.2.1
    have hreg := sep_mono (P := lkEnvSlots d.es d.slots) (fun _ hs => by
      have hr := lkEnvSlots_to_region d.es d.slots (by omega) hs; rwa [hsl] at hr) hS
    exact lkDecodeRawLive_region_mem_base hEmW.2.1 hreg
  have hFlat : (w.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆
      ((lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) ⋆ F))) m :=
    sep_iff.mpr ⟨mW, mRestW, huW, hdW, hwM,
      sep_iff.mpr ⟨mP, mEFW, huP, hdP, hPm,
        sep_iff.mpr ⟨mEW, mFW, huEW, hdEW, hEmW.2.2, hFmW⟩⟩⟩
  have hEsNotAddr : d.es ∉ w.addrs := fun hmem => by
    obtain ⟨o, ho⟩ := (w.domH d.es).mpr hmem
    have hsp := lkHeapObjsMem_split_mem H w.nd hmem ho
    have hsep : (o.atPtr d.es ⋆ ((lkEnvSlots d.es d.slots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) ⋆
        (lkHeapObjsMem H (w.addrs.erase d.es) ⋆ MultiHeapInv rt w.regs w.live ⋆
         lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
         lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆ F))) m := by
      have t := hFlat; unfold LkZoneCoreData.mem at t; rw [hsp] at t; fperm t
    exact sep_disjoint_mem_ne hsep
      (fun _ hx => by
        unfold LkHeapObj.atPtr at hx
        exact sep_mem_of_left hx fun _ hh => by
          rw [LeanObjHdr.bytesRep.atPtr_eq_bytes] at hh; unfold bytes at hh
          exact region_mem_base (by decide : 0 < 8)
            ⟨_, LeanObjHdr.bytesRep.toBytes_length _, hh.symm⟩)
      (fun _ h1 => sep_mem_of_left h1 hEsM) rfl
  have hHnone : H d.es = none := by
    cases h : H d.es with
    | none => rfl
    | some o => exact False.elim (hEsNotAddr ((w.domH d.es).mp ⟨o, h⟩))
  have hDsNe : 0 < w.rm.delCap → d.es ≠ w.rm.delStack := fun hp heq => by
    have hsep : (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ ((lkEnvSlots d.es d.slots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) ⋆
        (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H w.addrs ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
         lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆ F))) m := by
      have t := hFlat; unfold LkZoneCoreData.mem at t; fperm t
    have hDsM : ∀ mx, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes mx →
        w.rm.delStack ∈ mx := fun _ hx => by
      unfold lkDelStackMem at hx
      rw [ite_eq_right (by omega : w.rm.delCap ≠ 0), List.nil_append] at hx
      exact sep_mem_of_left hx fun _ ha =>
        mem_dom_of_array64_pos (by have hdl := (w.capPos hp).2.2.2.2; simp at hdl; omega) ha
    exact sep_disjoint_mem_ne hsep hDsM (fun _ h1 => sep_mem_of_left h1 hEsM) heq.symm
  have hMpzNe : ∀ q o lc, (H q = some o ∨ LkHeapMap.empty q = some o) →
      o.pay.mpzBuf? = some (d.es, lc) → False := fun q o lc hqo hmb => by
    rcases hqo with hq | hq
    · have hqMem : q ∈ w.addrs := (w.domH q).mp ⟨o, hq⟩
      have hsp := lkHeapObjsMem_split_mem H w.nd hqMem hq
      have hsep : (o.atPtr q ⋆ ((lkEnvSlots d.es d.slots ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) ⋆
          (lkHeapObjsMem H (w.addrs.erase q) ⋆ MultiHeapInv rt w.regs w.live ⋆
           lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
           lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
           lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆ F))) m := by
        have t := hFlat; unfold LkZoneCoreData.mem at t; rw [hsp] at t; fperm t
      have hMpM : ∀ mx, o.atPtr q mx → d.es ∈ mx := fun _ hx => by
        cases hpay : o.pay with
        | mpz a s mpD limbs lcap =>
          rw [hpay] at hmb; dsimp only [LkObjPayload.mpzBuf?] at hmb
          by_cases hd0 : mpD = 0#64
          · rw [ite_eq_left hd0] at hmb; cases hmb
          · rw [ite_eq_right hd0] at hmb; injection hmb with h1
            injection h1 with h2 h3; subst h2; subst h3
            have hmbL := ((w.objWf q o (Or.inl hq)).2.2.2.2.2.2 d.es lcap
              (by rw [hpay]; dsimp only [LkObjPayload.mpzBuf?]; rw [ite_eq_right hd0])).2.2
            have hmh : ∃ mMh, MultiHeapInv rt w.regs w.live mMh := by
              obtain ⟨mMh, _, _, _, h1, _⟩ := sep_iff.mp (by
                have t := hFlat; unfold LkZoneCoreData.mem at t
                fperm t : (MultiHeapInv rt w.regs w.live ⋆ _) m)
              exact ⟨mMh, h1⟩
            have hcapP : 0 < lcap := by
              obtain ⟨mMh, h1⟩ := hmh
              have hb := multiHeapInv_live_bounds h1 hmbL; omega
            unfold LkHeapObj.atPtr at hx; rw [hpay] at hx
            dsimp only [LkObjPayload.atPtr] at hx; rw [ite_eq_right hd0] at hx
            cases limbs with
            | nil =>
              exact sep_mem_of_left (by
                simp only [List.length_nil, Nat.zero_mul, BitVec.add_zero, Nat.sub_zero] at hx
                fperm hx : (region d.es lcap ⋆ _) _) (fun _ hr => region_mem_base hcapP hr)
            | cons l ls =>
              exact sep_mem_of_left (by fperm hx : (array64 d.es (l :: ls) ⋆ _) _)
                fun _ ha => mem_dom_of_array64_pos (by simp) ha
        | _ => rw [hpay] at hmb; cases hmb
      exact sep_disjoint_mem_ne hsep hMpM (fun _ h1 => sep_mem_of_left h1 hEsM) rfl
    · cases hq
  exact ⟨hHnone, hDsNe, hMpzNe, hEsNotAddr⟩

private theorem cc_env_rehash_step {rt envRaw newCap : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {d : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hAr : v2EnvRecArityOk (H, ext) d)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m)
    (hOom : ∀ m1, (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m1 →
      Q (0#64, ()) m1)
    (hOk : ∀ (ext' : AllocMap) (d' : LkDecodeEnvData) (m' : Mem 64),
      d'.es ≠ 0#64 → d'.bag = d.bag →
      (∀ s, (s ∈ d'.slots ∧ (s.state &&& 3#64) = 1#64) ↔
        (s ∈ d.slots ∧ (s.state &&& 3#64) = 1#64)) →
      (∀ q c, (∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) →
      (∀ q c, ext' q = some c → (d'.es ≠ 0#64 ∧ q = d'.es) ∨
        ((d.es ≠ 0#64 → q ≠ d.es) ∧ ext q = some c)) →
      sfSafeEnvInv (H, ext') envRaw d' → v2EnvRecArityOk (H, ext') d' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext' ⋆ d'.mem (H, ext') envRaw ⋆ F) m' →
      Q (1#64, ()) m') :
    lkEnvRehashSpec (rt, envRaw, newCap, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨mI, mRest, hu0, hd0, _, hEF⟩ := sep_iff.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) envRaw ⋆ F)) m)
  obtain ⟨mE, mF, hu1, hd1, hEm, _⟩ := sep_iff.mp hEF
  by_cases hbad : newCap = 0#64 ∨ (newCap &&& (newCap - 1#64)) ≠ 0#64 ∨
      0x04000000 < newCap.toNat ∨ newCap.toNat ≤ d.len.toNat
  · have hcell : ∃ R0, (cell64 (envRaw + 16#64) d.len ⋆ R0) m := by
      unfold LkDecodeEnvData.mem at hEm
      by_cases hes : d.es = 0#64
      · rw [ite_eq_left hes] at hEm
        have hM : (lkEnvFullMem envRaw 0#64 d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
            (Eq mI ⋆ Eq mF)) m := by
          have t := sep_iff.mpr ⟨mI, mRest, hu0, hd0, rfl,
            sep_iff.mpr ⟨mE, mF, hu1, hd1, hEm.2.2, rfl⟩⟩
          fperm t
        unfold lkEnvFullMem lkEnvStructMem at hM; exact ⟨_, by fperm hM⟩
      · rw [ite_eq_right hes] at hEm; rw [(hEnv.2.2 hes).2.2.2.2.2.1] at hEm
        have hM : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
            (lkEnvSlots d.es d.slots ⋆
             lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆
             Eq mI ⋆ Eq mF)) m := by
          have t := sep_iff.mpr ⟨mI, mRest, hu0, hd0, rfl,
            sep_iff.mpr ⟨mE, mF, hu1, hd1, hEm.2.2, rfl⟩⟩
          fperm t
        unfold lkEnvFullMem lkEnvStructMem at hM; exact ⟨_, by fperm hM⟩
    obtain ⟨R0, hR0⟩ := hcell
    refine ⟨d.es, d.cap, d.len, d.tombs, d.qi, d.tl, d.ver, 0#64, d.upGen, R0, ?_⟩
    rw [ite_eq_left hbad]; exact ⟨hR0, hOom m hm⟩
  · have ⟨hnc0, hbr1⟩ := not_or.mp hbad
    have ⟨hncPowN, hbr2⟩ := not_or.mp hbr1
    have ⟨hncMaxN, hncGtLenN⟩ := not_or.mp hbr2
    have hncPow : (newCap &&& (newCap - 1#64)) = 0#64 := Classical.not_not.mp hncPowN
    have hncMax : newCap.toNat ≤ 0x04000000 := Nat.le_of_not_lt hncMaxN
    have hncGtLen : d.len.toNat < newCap.toNat := Nat.lt_of_not_ge hncGtLenN
    have hncPos : 0 < newCap.toNat := by omega
    have hncLt59 : newCap.toNat < 2 ^ 59 := by omega
    rcases sep_pure_l.mp (by fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) envRaw ⋆ F)) m) with
      ⟨_, hmTZ1⟩
    obtain ⟨w, hwmem⟩ := lkZoneCore_unpack (by fperm hmTZ1 :
      (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆ (d.mem (H, ext) envRaw ⋆ F))) m)
    obtain ⟨mW, mRestW, huW, hdW, hwM, hRestW⟩ := sep_iff.mp hwmem
    obtain ⟨mP, mEFW, huP, hdP, hPm, hEFW⟩ := sep_iff.mp hRestW
    obtain ⟨mEW, mFW, huEW, hdEW, hEmW, hFmW⟩ := sep_iff.mp hEFW
    let Rw := lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ F
    let oldAlloc : Nat := if d.es = 0#64 then 0 else allocCap (d.cap.toNat * 32)
    have hPre : (d.es = 0#64 ∨ (d.slots.length = d.cap.toNat ∧ d.cap.toNat * 32 ≤ oldAlloc ∧
        oldAlloc ≤ 2 ^ 64 ∧ lkEnvCountUsed d.slots ≤ d.len.toNat ∧
        w.live d.es = some oldAlloc)) ∧
        (MultiHeapInv rt w.regs w.live ⋆
         lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
         (if d.es = 0#64 then emp
          else lkEnvSlots d.es d.slots ⋆
            region (d.es + BitVec.ofNat 64 (d.cap.toNat * 32)) (oldAlloc - d.cap.toNat * 32)) ⋆
         Rw) m ∧
        (∀ q, (∀ mF0, F mF0 → q ∈ mF0) → d.es ≠ 0#64 → q ≠ d.es) := by
      unfold LkDecodeEnvData.mem at hEmW
      by_cases hes : d.es = 0#64
      · rw [ite_eq_left hes] at hEmW
        refine ⟨Or.inl hes, ?_, fun _ _ h => absurd hes h⟩
        rw [ite_eq_left hes]
        have t : (w.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆
            (lkEnvFullMem envRaw 0#64 d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆ F))) m :=
          sep_iff.mpr ⟨mW, mRestW, huW, hdW, hwM,
            sep_iff.mpr ⟨mP, mEFW, huP, hdP, hPm,
              sep_iff.mpr ⟨mEW, mFW, huEW, hdEW, hEmW.2.2, hFmW⟩⟩⟩
        unfold LkZoneCoreData.mem at t; rw [hes]; dsimp only [Rw]; fperm t
      · rw [ite_eq_right hes] at hEmW
        obtain ⟨_, _, _, hleAc, hfitAc, htok, hsl, hcnt, _, _, _, _, _⟩ := hEnv.2.2 hes
        rw [htok] at hEmW; rcases hEmW with ⟨_, hliveEs, hMemE⟩
        have hoa : oldAlloc = allocCap (d.cap.toNat * 32) := by
          dsimp only [oldAlloc]; rw [ite_eq_right hes]
        have hEsMem : ∀ mS, (lkEnvSlots d.es d.slots ⋆
            lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) mS →
            d.es ∈ mS := fun _ hS => by
          have hreg := sep_mono (P := lkEnvSlots d.es d.slots) (fun _ hs => by
            have hr := lkEnvSlots_to_region d.es d.slots (by omega) hs; rwa [hsl] at hr) hS
          exact lkDecodeRawLive_region_mem_base hliveEs hreg
        refine ⟨Or.inr ⟨hsl, hoa ▸ hleAc, hoa ▸ hfitAc, by omega,
            hoa ▸ w.extra d.es _ hliveEs.1⟩, ?_, fun q hq _ => ?_⟩
        · rw [ite_eq_right hes, hoa]
          have t : (w.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆
              ((lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
                lkEnvSlots d.es d.slots ⋆
                lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) ⋆
               F))) m := sep_iff.mpr ⟨mW, mRestW, huW, hdW, hwM,
                sep_iff.mpr ⟨mP, mEFW, huP, hdP, hPm,
                  sep_iff.mpr ⟨mEW, mFW, huEW, hdEW, hMemE, hFmW⟩⟩⟩
          unfold LkZoneCoreData.mem at t; dsimp only [Rw, lkDecodeModel, lkDecodeRawSlack] at t ⊢
          fperm t
        · symm
          have hsep : ((lkEnvSlots d.es d.slots ⋆
              lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) ⋆
              (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆ F))
              mEFW := by
            have t := sep_iff.mpr ⟨mEW, mFW, huEW, hdEW, hMemE, hFmW⟩; fperm t
          refine sep_disjoint_mem_ne hsep hEsMem fun _ hQ0 =>
            sep_mem_of_left (sep_cast hQ0 (sep_comm _ _)) hq
    refine ⟨d.es, d.cap, d.len, d.tombs, d.qi, d.tl, d.ver, 0#64, d.upGen, Rw, ?_⟩
    rw [ite_eq_right hbad]
    refine ⟨w.regs, w.live, d.slots, oldAlloc, hPre.1, hPre.2.1, fun m1 _ hm1 => ?_,
      fun ne regs' newAlloc m1 _ hne0 _ hnaLe hnaAc hnaFit hneLiveNone hm1 => ?_⟩
    · refine hOom m1 ?_
      have hPack : (w.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆
          (d.mem (H, ext) envRaw ⋆ F))) m1 := by
        unfold LkDecodeEnvData.mem
        by_cases hes : d.es = 0#64
        · rw [ite_eq_left hes] at hm1 ⊢
          have hEm1 : (w.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆
              (lkEnvFullMem envRaw 0#64 d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆ F)))
              m1 := by
            unfold LkZoneCoreData.mem; rw [hes] at hm1; dsimp only [Rw] at hm1; fperm hm1
          have h0 := hEnv.2.1 hes
          exact sep_mono_r (fun _ h => sep_mono_r (fun _ h1 =>
            sep_mono (fun _ h2 => ⟨h0.2.2.2.1, h0.2.2.2.2, h2⟩) h1) h) hEm1
        · rw [ite_eq_right hes] at hm1 ⊢
          obtain ⟨_, _, _, _, _, htok, hsl, _, _, _, _, _, _⟩ := hEnv.2.2 hes
          have hoa : oldAlloc = allocCap (d.cap.toNat * 32) := by
            dsimp only [oldAlloc]; rw [ite_eq_right hes]
          rw [hoa] at hm1; rw [htok]
          unfold LkDecodeEnvData.mem at hEmW; rw [ite_eq_right hes, htok] at hEmW
          have hEm1 : (w.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆
              ((lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
                lkEnvSlots d.es d.slots ⋆
                lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) ⋆
               F))) m1 := by
            unfold LkZoneCoreData.mem; dsimp only [Rw, lkDecodeModel, lkDecodeRawSlack] at hm1 ⊢
            fperm hm1
          exact sep_mono_r (fun _ h => sep_mono_r (fun _ h1 =>
            sep_mono (fun _ h2 => ⟨hsl, hEmW.2.1, h2⟩) h1) h) hEm1
      have hCore1 := lkZoneCore_pack w hPack
      have htz1 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) envRaw ⋆ F)) m1 :=
        sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hCore1⟩
      fperm htz1
    · let finalSlots :=
        if d.es = 0#64 then List.replicate newCap.toNat LkEnvSlot.empty
        else lkEnvRehashFold newCap (List.replicate newCap.toNat LkEnvSlot.empty) d.slots
      let finalLive :=
        if d.es = 0#64 then AllocMap.insert w.live ne newAlloc
        else (AllocMap.insert w.live ne newAlloc).erase d.es
      let ext' : AllocMap :=
        if d.es = 0#64 then AllocMap.insert ext ne newAlloc
        else (AllocMap.insert ext ne newAlloc).erase d.es
      have hneNeEs : ne ≠ d.es := fun heq => by
        by_cases hes : d.es = 0#64
        · exact hne0 (heq.trans hes)
        · rcases hPre.1 with h0 | ⟨_, _, _, _, hlv⟩
          · exact hes h0
          · rw [← heq, hneLiveNone] at hlv; cases hlv
      have hneFinalLive : finalLive ne = some newAlloc := by
        dsimp only [finalLive]; by_cases hes : d.es = 0#64
        · rw [ite_eq_left hes, AllocMap.insert_self]
        · rw [ite_eq_right hes, AllocMap.erase_ne _ hneNeEs, AllocMap.insert_self]
      have hneExt' : ext' ne = some newAlloc := by
        dsimp only [ext']; by_cases hes : d.es = 0#64
        · rw [ite_eq_left hes, AllocMap.insert_self]
        · rw [ite_eq_right hes, AllocMap.erase_ne _ hneNeEs, AllocMap.insert_self]
      have hneBounds : ne ≠ 0#64 ∧ ne.toNat % 16 = 0 ∧ 16 ≤ newAlloc ∧ newAlloc % 16 = 0 ∧
          ne.toNat + newAlloc < 2 ^ 64 := by
        obtain ⟨mMh, _, _, _, hMh, _⟩ := sep_iff.mp (by fperm hm1 :
          (MultiHeapInv rt regs' finalLive ⋆ _) m1)
        exact multiHeapInv_live_bounds hMh hneFinalLive
      have hneNotDom : ne ∉ w.addrs ∧ H ne = none ∧ (0 < w.rm.delCap → ne ≠ w.rm.delStack) ∧
          (∀ q o lc, (H q = some o ∨ LkHeapMap.empty q = some o) →
            o.pay.mpzBuf? = some (ne, lc) → False) := by
        have hnotIn : ¬ ∃ c, w.live ne = some c := by rw [hneLiveNone]; rintro ⟨_, h⟩; cases h
        have hnotRhs : ¬ (ne ∈ w.addrs ∨ ne ∈ ([] : List (BitVec 64)) ∨
            (0 < w.rm.delCap ∧ ne = w.rm.delStack) ∨ (∃ c, ext ne = some c) ∨
            ∃ q o lc, (H q = some o ∨ LkHeapMap.empty q = some o) ∧
              o.pay.mpzBuf? = some (ne, lc)) := fun h => hnotIn ((w.liveDom ne).mpr h)
        refine ⟨fun h => hnotRhs (Or.inl h), ?_,
          fun h1 h2 => hnotRhs (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))),
          fun q o lc hqo hmb => hnotRhs (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, o, lc, hqo, hmb⟩))))⟩
        cases hH : H ne with
        | none => rfl
        | some o => exact False.elim (hnotRhs (Or.inl ((w.domH ne).mp ⟨o, hH⟩)))
      have hesDisj := cc_env_rehash_esDisj w hEnv hwmem
      have hneExtNone : ext ne = none := by
        cases h : ext ne with
        | none => rfl
        | some c => have hlv := w.extra ne c h; rw [hneLiveNone] at hlv; cases hlv
      let w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext' 0 :=
        { regs := regs', live := finalLive, rm := w.rm, addrs := w.addrs,
          dsRest := w.dsRest, dsCapBytes := w.dsCapBytes, nd := w.nd, qnd := w.qnd,
          disjHQ := w.disjHQ, domH := w.domH, domQ := w.domQ,
          delLen := w.delLen, delLe := w.delLe, hMinCap := w.hMinCap,
          liveObjs := w.liveObjs, cap0 := w.cap0,
          capPos := (fun hp => by
            obtain ⟨a, b, c, e, f⟩ := w.capPos hp
            refine ⟨a, ?_, c, e, f⟩
            dsimp only [finalLive]
            have hdsNeNe : w.rm.delStack ≠ ne := Ne.symm (hneNotDom.2.2.1 hp)
            by_cases hes : d.es = 0#64
            · rw [ite_eq_left hes, AllocMap.insert_ne _ hdsNeNe]; exact b
            · rw [ite_eq_right hes, AllocMap.erase_ne _ (Ne.symm ((hesDisj hes).2.1 hp)),
                AllocMap.insert_ne _ hdsNeNe]; exact b),
          extra := (fun q c hqc => by
            dsimp only [ext', finalLive] at hqc ⊢
            by_cases hes : d.es = 0#64
            · rw [ite_eq_left hes] at hqc ⊢
              by_cases hqn : q = ne
              · subst hqn; simp [AllocMap.insert] at hqc ⊢; exact hqc
              · rw [AllocMap.insert_ne _ hqn] at hqc ⊢; exact w.extra q c hqc
            · rw [ite_eq_right hes] at hqc ⊢
              by_cases hqe : q = d.es
              · subst hqe; simp [AllocMap.erase] at hqc
              · rw [AllocMap.erase_ne _ hqe] at hqc ⊢
                by_cases hqn : q = ne
                · subst hqn; simp [AllocMap.insert] at hqc ⊢; exact hqc
                · rw [AllocMap.insert_ne _ hqn] at hqc ⊢; exact w.extra q c hqc),
          objWf := (fun q o hqo => by
            have hwf := w.objWf q o hqo
            have hqn : q ≠ ne := fun h => by
              subst h; rcases hqo with h1 | h2
              · rw [hneNotDom.2.1] at h1; cases h1
              · simp [LkHeapMap.empty] at h2
            have hLivePres : ∀ x c, x ≠ ne → (d.es ≠ 0#64 → x ≠ d.es) →
                w.live x = some c → finalLive x = some c := fun x c hxn hxe hlx => by
              dsimp only [finalLive]; by_cases hes : d.es = 0#64
              · rw [ite_eq_left hes, AllocMap.insert_ne _ hxn]; exact hlx
              · rw [ite_eq_right hes, AllocMap.erase_ne _ (hxe hes), AllocMap.insert_ne _ hxn]
                exact hlx
            have hqe : d.es ≠ 0#64 → q ≠ d.es := fun hes h => by
              subst h; rcases hqo with h1 | h2
              · rw [(hesDisj hes).1] at h1; cases h1
              · simp [LkHeapMap.empty] at h2
            refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
              hLivePres q o.cap hqn hqe hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
              fun mpD lc hmb => ?_⟩
            obtain ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2 mpD lc hmb
            exact ⟨a, b, hLivePres mpD lc (fun h => hneNotDom.2.2.2 q o lc hqo (h ▸ hmb))
              (fun hes h => (hesDisj hes).2.2.1 q o lc hqo (h ▸ hmb)) hl⟩),
          liveDom := (fun q => by
            dsimp only [finalLive, ext']
            by_cases hqn : q = ne
            · rw [hqn]
              have h1 : ∃ c, (if d.es = 0#64 then AllocMap.insert w.live ne newAlloc
                  else (AllocMap.insert w.live ne newAlloc).erase d.es) ne = some c :=
                ⟨newAlloc, hneFinalLive⟩
              have h2 : ∃ c, (if d.es = 0#64 then AllocMap.insert ext ne newAlloc
                  else (AllocMap.insert ext ne newAlloc).erase d.es) ne = some c :=
                ⟨newAlloc, hneExt'⟩
              simp [h1, h2]
            · by_cases hes : d.es = 0#64
              · simp only [ite_eq_left hes, AllocMap.insert_ne _ hqn, w.liveDom q]
              · rw [ite_eq_right hes, ite_eq_right hes]
                by_cases hqe : q = d.es
                · subst hqe
                  have hD := hesDisj hes
                  refine ⟨fun ⟨_, h⟩ => by simp [AllocMap.erase] at h, fun h => False.elim ?_⟩
                  rcases h with h1 | h2 | ⟨hp, h3⟩ | ⟨_, h4⟩ | ⟨r, o, lc, hro, hmb⟩
                  · exact hD.2.2.2 h1
                  · cases h2
                  · exact hD.2.1 hp h3
                  · simp [AllocMap.erase] at h4
                  · exact hD.2.2.1 r o lc hro hmb
                · simp only [AllocMap.erase_ne _ hqe, AllocMap.insert_ne _ hqn, w.liveDom q]) }
      let d' : LkDecodeEnvData :=
        { es := ne, cap := newCap, len := d.len, tombs := 0#64, qi := d.qi, tl := d.tl
        , ver := d.ver + 1#64, upGen := d.upGen, slots := finalSlots, tokEs := some newAlloc }
      have hBagEq : d'.bag = d.bag := by
        dsimp only [LkDecodeEnvData.bag, d', finalSlots]
        by_cases hes : d.es = 0#64
        · rw [ite_eq_left hes, (hEnv.2.1 hes).2.2.2.1]
          have go : ∀ n, bagOfEnvSlots (List.replicate n LkEnvSlot.empty) = bagEmpty := fun n => by
            induction n with
            | zero => rfl
            | succ k ih =>
              rw [List.replicate_succ]; dsimp only [bagOfEnvSlots, LkEnvSlot.empty]
              rw [ite_eq_right (by decide)]; exact ih
          exact go newCap.toNat
        · rw [ite_eq_right hes]
          have hcnt := (hEnv.2.2 hes).2.2.2.2.2.2.2.1
          exact lkEnvRehashFold_bag_eq hnc0 hncPow (by omega)
      have hSlotsIff : ∀ s, (s ∈ d'.slots ∧ (s.state &&& 3#64) = 1#64) ↔
          (s ∈ d.slots ∧ (s.state &&& 3#64) = 1#64) := by
        intro s; dsimp only [d', finalSlots]
        by_cases hes : d.es = 0#64
        · rw [ite_eq_left hes, (hEnv.2.1 hes).2.2.2.1]
          constructor
          · rintro ⟨hs, hu⟩; rw [List.mem_replicate] at hs; rw [hs.2] at hu
            exact absurd hu (by decide)
          · rintro ⟨hs, _⟩; cases hs
        · rw [ite_eq_right hes]
          have hcnt := (hEnv.2.2 hes).2.2.2.2.2.2.2.1
          exact (lkEnvRehashFold_props hnc0 hncPow (by omega)).2.2.2 s
      have hEnv' : sfSafeEnvInv (H, ext') envRaw d' := by
        refine ⟨hEnv.1, fun h => absurd h hne0, fun _ => ?_⟩
        refine ⟨hncPos, hncPow, hncLt59, hnaAc ▸ hnaLe, hnaAc ▸ hnaFit,
          by dsimp only [d']; rw [hnaAc], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [d', finalSlots]; by_cases hes : d.es = 0#64
          · rw [ite_eq_left hes]; exact List.length_replicate
          · rw [ite_eq_right hes]
            exact (lkEnvRehashFold_props hnc0 hncPow (by
              have := (hEnv.2.2 hes).2.2.2.2.2.2.2.1; omega)).1
        · dsimp only [d', finalSlots]; by_cases hes : d.es = 0#64
          · rw [ite_eq_left hes, (hEnv.2.1 hes).2.1]
            have go : ∀ n, lkEnvCountUsed (List.replicate n LkEnvSlot.empty) = 0 := fun n => by
              induction n with
              | zero => rfl
              | succ k ih =>
                simp only [lkEnvCountUsed, List.replicate_succ, List.countP_cons, LkEnvSlot.empty]
                  at ih ⊢
                exact ih
            exact go newCap.toNat
          · rw [ite_eq_right hes]
            have hcnt := (hEnv.2.2 hes).2.2.2.2.2.2.2.1
            exact ((lkEnvRehashFold_props hnc0 hncPow (by omega)).2.1).trans hcnt
        · dsimp only [d', finalSlots]; by_cases hes : d.es = 0#64
          · rw [ite_eq_left hes]
            have go : ∀ n, lkEnvCountTombs (List.replicate n LkEnvSlot.empty) = 0 := fun n => by
              induction n with
              | zero => rfl
              | succ k ih =>
                simp only [lkEnvCountTombs, List.replicate_succ, List.countP_cons, LkEnvSlot.empty]
                  at ih ⊢
                exact ih
            exact go newCap.toNat
          · rw [ite_eq_right hes]; exact lkEnvRehashFold_tombs_zero
        · dsimp only [d', finalSlots]; by_cases hes : d.es = 0#64
          · rw [ite_eq_left hes]; exact lkEnvProbeWf_replicate_empty _
          · rw [ite_eq_right hes]
            exact (lkEnvRehashFold_props hnc0 hncPow (by
              have := (hEnv.2.2 hes).2.2.2.2.2.2.2.1; omega)).2.2.1
        · intro s hs hu
          have hmem := ((hSlotsIff s).mp ⟨hs, hu⟩).1
          by_cases hes : d.es = 0#64
          · rw [(hEnv.2.1 hes).2.2.2.1] at hmem; cases hmem
          · exact (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 s hmem hu
        · intro s hs hnu; dsimp only [d', finalSlots] at hs
          by_cases hes : d.es = 0#64
          · rw [ite_eq_left hes, List.mem_replicate] at hs; rw [hs.2]; rfl
          · rw [ite_eq_right hes] at hs; exact lkEnvRehashFold_unused_name_zero s hs hnu
        · dsimp only [d', finalSlots]; by_cases hes : d.es = 0#64
          · rw [ite_eq_left hes]; intro i _ hi _ hui
            rw [List.getElem_replicate] at hui; exact absurd hui (by decide)
          · rw [ite_eq_right hes]
            have h1 := hEnv.2.2 hes
            exact lkEnvRehashFold_keyUniq hnc0 hncPow (by have := h1.2.2.2.2.2.2.2.1; omega)
              h1.2.2.2.2.2.2.2.2.2.2.2.2
      have hAr' : v2EnvRecArityOk (H, ext') d' := fun s rv hs hu hci =>
        hAr s rv ((hSlotsIff s).mp ⟨hs, hu⟩).1 hu hci
      have hKeepF : ∀ q c, (∀ mF0, F mF0 → q ∈ mF0) → ext q = some c → ext' q = some c := by
        intro q c hq hqc
        have hqn : q ≠ ne := fun h => by rw [h, hneExtNone] at hqc; cases hqc
        dsimp only [ext']; by_cases hes : d.es = 0#64
        · rw [ite_eq_left hes, AllocMap.insert_ne _ hqn]; exact hqc
        · rw [ite_eq_right hes, AllocMap.erase_ne _ (hPre.2.2 q hq hes),
            AllocMap.insert_ne _ hqn]; exact hqc
      have hExtNew : ∀ q c, ext' q = some c → (d'.es ≠ 0#64 ∧ q = d'.es) ∨
          ((d.es ≠ 0#64 → q ≠ d.es) ∧ ext q = some c) := by
        intro q c hqc; dsimp only [ext'] at hqc; dsimp only [d']
        by_cases hqn : q = ne
        · exact Or.inl ⟨hne0, hqn⟩
        · by_cases hes : d.es = 0#64
          · rw [ite_eq_left hes, AllocMap.insert_ne _ hqn] at hqc
            exact Or.inr ⟨fun h => absurd hes h, hqc⟩
          · rw [ite_eq_right hes] at hqc
            have hqe : q ≠ d.es := fun h => by subst h; simp [AllocMap.erase] at hqc
            rw [AllocMap.erase_ne _ hqe, AllocMap.insert_ne _ hqn] at hqc
            exact Or.inr ⟨fun _ => hqe, hqc⟩
      have hWmem1 : (w'.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆
          ((lkEnvFullMem envRaw ne newCap d.len 0#64 d.qi d.tl (d.ver + 1#64) 0#64 d.upGen ⋆
            lkEnvSlots ne finalSlots ⋆
            lkDecodeModel.rawSlack ne (newCap.toNat * 32) newAlloc) ⋆ F))) m1 := by
        unfold LkZoneCoreData.mem; dsimp only [w', Rw, lkDecodeModel, lkDecodeRawSlack] at hm1 ⊢
        fperm hm1
      have hLenF : finalSlots.length = newCap.toNat := (hEnv'.2.2 hne0).2.2.2.2.2.2.1
      have hLiveNe : lkDecodeModel.rawLive (H, ext') ne (newCap.toNat * 32) newAlloc :=
        ⟨hneExt', hne0, hnaLe, hneBounds.2.2.1, hneBounds.2.2.2.2⟩
      have hDmem : ∀ m0,
          (lkEnvFullMem envRaw ne newCap d.len 0#64 d.qi d.tl (d.ver + 1#64) 0#64 d.upGen ⋆
           lkEnvSlots ne finalSlots ⋆
           lkDecodeModel.rawSlack ne (newCap.toNat * 32) newAlloc) m0 →
          d'.mem (H, ext') envRaw m0 := fun _ hx => by
        unfold LkDecodeEnvData.mem; dsimp only [d']; rw [ite_eq_right hne0]
        exact ⟨hLenF, hLiveNe, hx⟩
      have hPack' : (w'.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆
          (d'.mem (H, ext') envRaw ⋆ F))) m1 :=
        sep_mono_r (fun _ h => sep_mono_r (fun _ h1 => sep_mono hDmem h1) h) hWmem1
      have hCore' := lkZoneCore_pack w' hPack'
      have hmTZ' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext' ⋆
          d'.mem (H, ext') envRaw ⋆ F) m1 := by
        have htz' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext' ⋆
            (d'.mem (H, ext') envRaw ⋆ F)) m1 :=
          sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hCore'⟩
        fperm htz'
      exact hOk ext' d' m1 hne0 hBagEq hSlotsIff hKeepF hExtNew hEnv' hAr' hmTZ'

private theorem cc_env_insertSlot_step {rt envRaw nmPtr ciPtr : BitVec 64} {nm : LkName}
    {ci : LkConstInfo} {H : LkHeapMap} {ext : AllocMap} {R : Bag} {d : LkDecodeEnvData}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hAr : v2EnvRecArityOk (H, ext) d)
    (hRecAr : ∀ rv, ci = .recInfo rv →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hes : d.es ≠ 0#64)
    (hNm : LiveNameIn H nmPtr nm) (hNmR : HeapReach H (rcSupp (bagAdd d.bag R)) nmPtr)
    (hCi : LiveCInfoIn H ciPtr ci) (hCiR : HeapReach H (rcSupp (bagAdd d.bag R)) ciPtr)
    (hCiNm : ci.name = nm)
    (hNotIn : ∀ s ∈ d.slots, (s.state &&& 3#64) = 1#64 → ¬ LiveNameIn H s.name nm)
    (hInv : v2HeapInv H (bagAdd d.bag R))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m)
    (hFail : Q (1#32, ()) m)
    (hOk : ∀ (H' : LkHeapMap) (d' : LkDecodeEnvData) (m' : Mem 64),
      H ⊆_heap H' → d'.es = d.es →
      (∀ s, (s ∈ d'.slots ∧ (s.state &&& 3#64) = 1#64) ↔
        (s = ⟨nmPtr, nm.hash, ciPtr, 1#64⟩ ∨ (s ∈ d.slots ∧ (s.state &&& 3#64) = 1#64))) →
      sfSafeEnvInv (H', ext) envRaw d' → v2EnvRecArityOk (H', ext) d' →
      v2HeapInv H' (bagAdd d'.bag R) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ d'.mem (H', ext) envRaw ⋆ F) m' →
      Q (0#32, ()) m') :
    lkEnvInsertSlotSpec (envRaw, nmPtr, nm.hash, ciPtr, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hcapPos, hpow, hclt, hleAc, hfitAc, htok, hsl, hcnt, htombs, hpwf, hsnd, hunu, huniq⟩ :=
    hEnv.2.2 hes
  have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by fperm hm :
    (d.mem (H, ext) envRaw ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
  unfold LkDecodeEnvData.mem at hEm; rw [ite_eq_right hes, htok] at hEm
  rcases hEm with ⟨_, hliveEs, hMemE⟩
  let Rslot := lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆
    LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F
  have hmSlot : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
      lkEnvSlots d.es d.slots ⋆ Rslot) m := by
    have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, hRest⟩
    dsimp only [Rslot]; fperm t
  refine ⟨d.es, d.cap, d.len, d.tombs, d.qi, d.tl, d.ver, 0#64, d.upGen, d.slots, Rslot,
    hcapNe, hpow, hclt, hsl, hmSlot, ?_⟩
  cases hfi : lkEnvFindInsertSlot d.slots (d.cap - 1#64) (nm.hash &&& (d.cap - 1#64))
      d.cap d.cap d.cap.toNat with
  | none => exact hFail
  | some p =>
    rcases p with ⟨dst, reusedTomb⟩; dsimp only
    obtain ⟨hdst, hnu, hsl', hcnt', hpwf', hmem'⟩ :=
      lkEnvFindInsertSlot_set_props hcapNe hpow hsl hpwf hfi (name := nmPtr) (cinfo := ciPtr)
    obtain ⟨_, hTtrue, hTfalse, hBag'⟩ :=
      lkEnvFindInsertSlot_tombs_and_bag (name := nmPtr) (cinfo := ciPtr) hcapNe hpow hsl hfi
    have husedLt : d.len.toNat < d.cap.toNat := by
      have go : ∀ (xs : List LkEnvSlot) (i : Nat) (hi : i < xs.length),
          ((xs[i]'hi).state &&& 3#64) ≠ 1#64 → lkEnvCountUsed xs < xs.length := by
        intro xs; induction xs with
        | nil => intro _ hi; cases hi
        | cons x tl ih =>
          intro i hi hne; cases i with
          | zero =>
            simp only [List.getElem_cons_zero] at hne
            simp only [lkEnvCountUsed, List.countP_cons, beq_iff_eq, hne, ↓reduceIte,
              List.length_cons]
            have := List.countP_le_length
              (p := fun s : LkEnvSlot => (s.state &&& 3#64) == 1#64) (l := tl)
            omega
          | succ k =>
            have ih' := ih k (Nat.lt_of_succ_lt_succ hi) hne
            simp only [lkEnvCountUsed, List.countP_cons, List.length_cons] at ih' ⊢
            split <;> omega
      have h1 := go d.slots dst.toNat hdst hnu; omega
    let tombs' := if reusedTomb then d.tombs - 1#64 else d.tombs
    intro m0 hm0
    refine v2HeapInv_inc hInv (cc_liveName_liveObj hNm) (Or.inr (Or.inr hNmR))
      (by dsimp only [Rslot] at hm0; fperm hm0) fun m1 hle01 hInv1 hm1 => ?_
    let H1 := H.incAtN nmPtr 1
    have hCi1 : LiveCInfoIn H1 ciPtr ci := liveCInfoIn_mono hle01 hCi
    have hCiR1 : HeapReach H1 (rcSupp (rcAdd1 (bagAdd d.bag R) nmPtr)) ciPtr :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, rcAdd1] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _)
          (hle01.to_on.anti fun _ _ => trivial) (fun _ h => TwoZoneReach.root h) _ hCiR)
    refine v2HeapInv_inc hInv1 (cc_liveCInfo_liveObj hCi1) (Or.inr (Or.inr hCiR1)) hm1
      fun m2 hle12 hInv2 hm2 => ?_
    let H2 := H1.incAtN ciPtr 1
    have hle02 : H ⊆_heap H2 := hle01.trans hle12
    refine ⟨LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆ F,
      by fperm hm2, fun m3 hm3 => ?_⟩
    let sNew : LkEnvSlot := ⟨nmPtr, nm.hash, ciPtr, 1#64⟩
    let slots' := d.slots.set dst.toNat sNew
    let d' : LkDecodeEnvData :=
      { es := d.es, cap := d.cap, len := d.len + 1#64, tombs := tombs'
      , qi := d.qi, tl := d.tl, ver := d.ver + 1#64, upGen := d.upGen
      , slots := slots', tokEs := some (allocCap (d.cap.toNat * 32)) }
    have hwf2 : LkHeapWf H2 := hInv2.1.1
    have hBagEq : rcAdd1 (rcAdd1 (bagAdd d.bag R) nmPtr) ciPtr = bagAdd d'.bag R := by
      dsimp only [LkDecodeEnvData.bag, d', slots', sNew]; rw [hBag']
      funext q; simp only [rcAdd1, bagAdd, bagSingle]
      by_cases h1 : q = ciPtr <;> by_cases h2 : q = nmPtr <;> simp [h1, h2] <;> omega
    have hNm2 : LiveNameIn H2 nmPtr nm :=
      liveNameIn_mono_on hle02.to_on (fun _ _ _ _ => trivial) trivial hNm
    have hCi2 : LiveCInfoIn H2 ciPtr ci := liveCInfoIn_mono hle02 hCi
    have hlen1 : (d.len + 1#64).toNat = d.len.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have htombs' : lkEnvCountTombs slots' = tombs'.toNat := by
      dsimp only [tombs', slots', sNew]; cases hr : reusedTomb
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hTfalse hr).2.trans htombs
      · simp only [↓reduceIte]; have ⟨_, hposT, hct'⟩ := hTtrue hr
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ d.tombs.toNat; omega)),
          show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
    have hsnd' : ∀ s ∈ slots', (s.state &&& 3#64) = 1#64 →
        ∃ (nm0 : LkName) (ci0 : LkConstInfo),
          LiveNameIn H2 s.name nm0 ∧ s.hash = nm0.hash ∧
          LiveCInfoIn H2 s.cinfo ci0 ∧ ci0.name = nm0 := by
      intro s hs hu
      rcases (hmem' s).mp ⟨hs, hu⟩ with rfl | ⟨hs0, hu0⟩
      · exact ⟨nm, ci, hNm2, rfl, hCi2, hCiNm⟩
      · obtain ⟨nm0, ci0, hn0, hh0, hc0, hcn0⟩ := hsnd s hs0 hu0
        exact ⟨nm0, ci0, liveNameIn_mono_on hle02.to_on (fun _ _ _ _ => trivial) trivial hn0, hh0,
          liveCInfoIn_mono hle02 hc0, hcn0⟩
    have hunu' : ∀ s ∈ slots', (s.state &&& 3#64) ≠ 1#64 → s.name = 0#64 := by
      intro s hs hnu'
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs; rw [List.length_set] at hj
      by_cases hjd : j = dst.toNat
      · subst hjd; rw [List.getElem_set_self] at hnu'
        exact absurd (show (1#64 &&& 3#64 : BitVec 64) = 1#64 by decide) hnu'
      · rw [List.getElem_set_ne (Ne.symm hjd)] at hnu' ⊢
        exact hunu (d.slots[j]'hj) (List.getElem_mem hj) hnu'
    have huniq' : ∀ (i j : Nat) (hi : i < slots'.length) (hj : j < slots'.length),
        ((slots'[i]'hi).state &&& 3#64) = 1#64 → ((slots'[j]'hj).state &&& 3#64) = 1#64 →
        ∀ nm0, LiveNameIn H2 (slots'[i]'hi).name nm0 →
          LiveNameIn H2 (slots'[j]'hj).name nm0 → i = j := by
      have hEnv2 : sfSafeEnvInv (H2, ext) envRaw d :=
        sfSafeEnvInv_preserve (KeepRaw := fun _ => False) hEnv
          (lkDecodePreservesOn_of_heapLeOn (st := (H, ext)) (raw' := ext)
            (hle02.anti fun _ _ => trivial) fun _ _ h => False.elim h) hwf2
      have hNotIn2 : ∀ s ∈ d.slots, (s.state &&& 3#64) = 1#64 → ¬ LiveNameIn H2 s.name nm := by
        intro s hs hu hns2
        obtain ⟨nm0, _, hn0, _, _, _⟩ := hsnd s hs hu
        have hn2 := liveNameIn_mono_on hle02.to_on (fun _ _ _ _ => trivial) trivial hn0
        have heq := liveNameIn_func hwf2 hn2 hns2
        subst heq; exact hNotIn s hs hu hn0
      intro i j hi hj hui huj nm0 hni hnj
      have hi0 : i < d.slots.length := by simpa [slots'] using hi
      have hj0 : j < d.slots.length := by simpa [slots'] using hj
      by_cases hid : i = dst.toNat <;> by_cases hjd : j = dst.toNat
      · omega
      · subst hid; simp only [slots', List.getElem_set_self, sNew] at hni
        simp only [slots', List.getElem_set_ne (Ne.symm hjd)] at huj hnj
        have heq := liveNameIn_func hwf2 hNm2 hni; subst heq
        exact False.elim (hNotIn2 (d.slots[j]'hj0) (List.getElem_mem hj0) huj hnj)
      · subst hjd; simp only [slots', List.getElem_set_self, sNew] at hnj
        simp only [slots', List.getElem_set_ne (Ne.symm hid)] at hui hni
        have heq := liveNameIn_func hwf2 hNm2 hnj; subst heq
        exact False.elim (hNotIn2 (d.slots[i]'hi0) (List.getElem_mem hi0) hui hni)
      · simp only [slots', List.getElem_set_ne (Ne.symm hid)] at hui hni
        simp only [slots', List.getElem_set_ne (Ne.symm hjd)] at huj hnj
        exact (hEnv2.2.2 hes).2.2.2.2.2.2.2.2.2.2.2.2 i j hi0 hj0 hui huj nm0 hni hnj
    have hEnv' : sfSafeEnvInv (H2, ext) envRaw d' :=
      ⟨hEnv.1, fun h => absurd h hes, fun _ =>
        ⟨hcapPos, hpow, hclt, hleAc, hfitAc, rfl, hsl'.trans hsl,
         by rw [hcnt', hcnt, hlen1], htombs', hpwf', hsnd', hunu', huniq'⟩⟩
    have hAr' : v2EnvRecArityOk (H2, ext) d' := by
      intro s rv hs hu hci2
      rcases (hmem' s).mp ⟨hs, hu⟩ with rfl | ⟨hs0, hu0⟩
      · exact hRecAr rv (liveCInfoIn_func hwf2 hCi2 hci2)
      · obtain ⟨_, ci0, _, _, hci0, _⟩ := hsnd s hs0 hu0
        have hci02 := liveCInfoIn_mono hle02 hci0
        have heq := liveCInfoIn_func hwf2 hci02 hci2
        subst heq; exact hAr s rv hs0 hu0 hci0
    have hDmem : ∀ mX,
        (lkEnvFullMem envRaw d.es d.cap (d.len + 1#64) tombs' d.qi d.tl (d.ver + 1#64)
          0#64 d.upGen ⋆ lkEnvSlots d.es slots' ⋆
         lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) mX →
        d'.mem (H2, ext) envRaw mX := fun _ hx => by
      unfold LkDecodeEnvData.mem; dsimp only [d']; rw [ite_eq_right hes]
      exact ⟨hsl'.trans hsl, hliveEs, hx⟩
    have hm3' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
        d'.mem (H2, ext) envRaw ⋆ F) m3 := by
      have h1 := sep_mono (P := lkEnvFullMem envRaw d.es d.cap (d.len + 1#64) tombs' d.qi d.tl
          (d.ver + 1#64) 0#64 d.upGen ⋆ lkEnvSlots d.es slots' ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)))
        hDmem (by fperm hm3)
      fperm h1
    exact hOk H2 d' m3 hle02 rfl hmem' hEnv' hAr' (hBagEq ▸ hInv2) hm3'

private theorem cc_addConst_aligned_post {rt envRaw nmPtr ciPtr : BitVec 64} {ci : LkConstInfo}
    {H H2 : LkHeapMap} {ext2 : AllocMap} {R : Bag} {d d1 d2 : LkDecodeEnvData}
    {lkenvC : LkEnv} {F : Mem 64 → Prop} {m2 : Mem 64}
    (hSub : H ⊆_heap H2) (hNm : LiveNameIn H nmPtr ci.name)
    (hMem0 : ∀ nm0, (∃ s ∈ d.slots, (s.state &&& 3#64) = 1#64 ∧ LiveNameIn H s.name nm0) ↔
      (lkenvC.find? nm0).isSome = true)
    (hReh : ∀ s, (s ∈ d1.slots ∧ (s.state &&& 3#64) = 1#64) ↔
      (s ∈ d.slots ∧ (s.state &&& 3#64) = 1#64))
    (hIns : ∀ s, (s ∈ d2.slots ∧ (s.state &&& 3#64) = 1#64) ↔
      (s = ⟨nmPtr, ci.name.hash, ciPtr, 1#64⟩ ∨ (s ∈ d1.slots ∧ (s.state &&& 3#64) = 1#64)))
    (hEnv0 : sfSafeEnvInv (H, ext2) envRaw d1)
    (hEnv2 : sfSafeEnvInv (H2, ext2) envRaw d2)
    (hInv2 : v2HeapInv H2 (bagAdd d2.bag R))
    (hm2 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ d2.mem (H2, ext2) envRaw ⋆ F) m2) :
    V2IndObsEnvTableAligned m2 d2 (lkenvC.setConst ci) := by
  refine (v2Obs_envTableAligned_iff_mem hEnv2 hInv2 hm2).mpr fun nm0 => ?_
  have hNm2 : LiveNameIn H2 nmPtr ci.name :=
    liveNameIn_mono_on hSub.to_on (fun _ _ _ _ => trivial) trivial hNm
  constructor
  · rintro ⟨s, hs, hu, hLive2⟩
    rcases (hIns s).mp ⟨hs, hu⟩ with rfl | ⟨hs1, hu1⟩
    · have hEq : ci.name = nm0 := liveNameIn_func hInv2.1.1 hNm2 hLive2
      subst hEq; rw [v2Obs_lkenv_setConst_self_s4]; rfl
    · have ⟨hs0, hu0⟩ := (hReh s).mp ⟨hs1, hu1⟩
      have hOld : LiveNameIn H s.name nm0 := by
        by_cases hes1 : d1.es = 0#64
        · rw [(hEnv0.2.1 hes1).2.2.2.1] at hs1; cases hs1
        · obtain ⟨nm1, _, hnm1, _, _, _⟩ :=
            (hEnv0.2.2 hes1).2.2.2.2.2.2.2.2.2.2.1 s hs1 hu1
          have hnm1' := liveNameIn_mono_on hSub.to_on (fun _ _ _ _ => trivial) trivial hnm1
          exact liveNameIn_func hInv2.1.1 hnm1' hLive2 ▸ hnm1
      have hInC := (hMem0 nm0).mp ⟨s, hs0, hu0, hOld⟩
      by_cases hEq : nm0 = ci.name
      · subst hEq; rw [v2Obs_lkenv_setConst_self_s4]; rfl
      · rw [v2Obs_lkenv_setConst_ne_s4 hEq]; exact hInC
  · intro hSome
    by_cases hEq : nm0 = ci.name
    · subst hEq
      have ⟨hs, hu⟩ := (hIns ⟨nmPtr, ci.name.hash, ciPtr, 1#64⟩).mpr (Or.inl rfl)
      exact ⟨_, hs, hu, hNm2⟩
    · rw [v2Obs_lkenv_setConst_ne_s4 hEq] at hSome
      obtain ⟨s, hs0, hu0, hLive0⟩ := (hMem0 nm0).mpr hSome
      have ⟨hs1, hu1⟩ := (hReh s).mpr ⟨hs0, hu0⟩
      have ⟨hs2, hu2⟩ := (hIns s).mpr (Or.inr ⟨hs1, hu1⟩)
      exact ⟨s, hs2, hu2, liveNameIn_mono_on hSub.to_on (fun _ _ _ _ => trivial) trivial hLive0⟩

public section

/-- **Compiled Table-Aligned `lk_env_add_const` (`sfCanonΓL1_has_v2Obs_envAddConst_aligned`,
`0` Extern Hyps!):**
discharges the EXACT table-aligned `lk_env_add_const` obligation of BOTH `V2IndObsStage4Callees`
(22nd/22!) AND `V2IndObsStage3ClosedCallees` directly from `sfCanonΓL1_has_env_add_const_local`!
-/
theorem sfCanonΓL1_has_v2Obs_envAddConst_aligned (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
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
    (hAl : V2IndObsEnvTableAligned m envData lkenvC) :
    v2Call1 (sfCanonΓL1 lkSfRtLiveMod ro) "lk_env_add_const" [i64, i64, i64, i64] i32
      (rt, pool, envRaw, ciPtr, ())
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
        (arc = 0#32 → V2IndObsEnvTableAligned m' envData' (lkenvC.setConst ci))) m := by
  let k : BitVec 32 → Mem 64 → Prop := fun arc m' => ∃ H' ext' envData',
    H ⊆_heap H' ∧
    (∀ q c, (∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) ∧
    (∀ q c, ext' q = some c →
      (envData'.es ≠ 0#64 ∧ q = envData'.es) ∨
      ((envData.es ≠ 0#64 → q ≠ envData.es) ∧ ext q = some c)) ∧
    sfSafeEnvInv (H', ext') envRaw envData' ∧ v2EnvRecArityOk (H', ext') envData' ∧
    v2HeapInv H' (bagAdd envData'.bag R) ∧
    LkExtFramed ext' (envData'.mem (H', ext') envRaw ⋆ F) ∧
    (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ envData'.mem (H', ext') envRaw ⋆ F) m' ∧
    (arc = 0#32 → V2IndObsEnvTableAligned m' envData' (lkenvC.setConst ci))
  refine ⟨fun r => k r.1, sfCanonΓL1_has_env_add_const_local ro hnd _ m _ _ ?_, fun _ _ h => h⟩
  have hMem0 := (v2Obs_envTableAligned_iff_mem hEnv hInv hm).mp hAl
  dsimp only [lkSfEnvAddConstLocalSpec, lkSfEnvInsertCoreLocalSpec]
  have hmTZ : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      (envData.mem (H, ext) envRaw ⋆ F)) m := by fperm hm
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
          · obtain ⟨F1, hF1⟩ := cc_twoZoneExt_obj_sep hmTZ hoCi
            obtain ⟨F2, hF2⟩ := cc_twoZoneExt_obj_sep hmTZ hoV
            obtain ⟨F3, hF3⟩ := cc_twoZoneExt_obj_sep hmTZ hoCv
            dsimp only [LkHeapObj.atPtr] at hF1 hF2 hF3
            rw [hpayCi] at hF1; rw [hpayV] at hF2; rw [hpayCv] at hF3
            dsimp only [LkObjPayload.atPtr] at hF1 hF2 hF3
            rw [array64_cons] at hF1 hF2 hF3
            have htk : oCi.hdr.tag.setWidth 32 = BitVec.ofNat 32 tag := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_setWidth, htagCi, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]
            refine ⟨hciNe, hciNs, oCi.hdr.tag.setWidth 32, nmP,
              by rw [htk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact htagLe,
              hnmL, hnmR, fun Q1 hQ1 => ?_, fun Q2 hQ2 => ?_⟩
            · dsimp only [lkCinfoKindSpec, lkObjTagSpec]; rw [ite_eq_right (by rw [hciNs]; decide)]
              exact ⟨oCi.hdr, _, by fperm hF1, hQ1⟩
            · refine ⟨valP, cvP, nmP, _, _, _, by fperm hF1, by fperm hF2, by fperm hF3, hQ2⟩
          · cases hp
        · cases hp
      · cases hp
    cases ci with
    | axInfo av =>
      rcases av with ⟨cv, iu⟩; rcases hCi with ⟨vp, hc, cp, hvc, hcv⟩
      exact hCiSep hc (by decide) ⟨cp, [], _, hvc, hcv⟩
    | defnInfo dv =>
      rcases dv with ⟨cv, v, h, s, a⟩; rcases hCi with ⟨vp, hc, cp, vp1, hp1, ap1, hvc, hcv, _⟩
      exact hCiSep hc (by decide) ⟨cp, [vp1, hp1, ap1], _, hvc, hcv⟩
    | thmInfo tv =>
      rcases tv with ⟨cv, v, a⟩; rcases hCi with ⟨vp, hc, cp, vp1, ap1, hvc, hcv, _⟩
      exact hCiSep hc (by decide) ⟨cp, [vp1, ap1], _, hvc, hcv⟩
    | opaqueInfo ov =>
      rcases ov with ⟨cv, v, iu, a⟩; rcases hCi with ⟨vp, hc, cp, vp1, ap1, hvc, hcv, _⟩
      exact hCiSep hc (by decide) ⟨cp, [vp1, ap1], _, hvc, hcv⟩
    | quotInfo qv =>
      rcases qv with ⟨cv, k0⟩; rcases hCi with ⟨vp, hc, cp, hvc, hcv⟩
      exact hCiSep hc (by decide) ⟨cp, [], _, hvc, hcv⟩
    | inductInfo iv =>
      rcases iv with ⟨cv, np, ni, a, ct, nrec, nu, nr, nn, nni, nref, npr, nhp, nhe⟩
      rcases hCi with ⟨vp, hc, _, cp, npp, nip, ap, ctp, nnp, hvc, hcv, _⟩
      exact hCiSep hc (by decide) ⟨cp, [npp, nip, ap, ctp, nnp], _, hvc, hcv⟩
    | ctorInfo cv0 =>
      rcases cv0 with ⟨cv, ind, cidx, np, nf, iu⟩
      rcases hCi with ⟨vp, hc, cp, ip, cip, npp, nfp, hvc, hcv, _⟩
      exact hCiSep hc (by decide) ⟨cp, [ip, cip, npp, nfp], _, hvc, hcv⟩
    | recInfo rv =>
      rcases rv with ⟨cv, a, np, ni, nmot, nmin, rs, k0, iu⟩
      rcases hCi with ⟨vp, hc, cp, ap, npp, nip, nmp, nmip, rsp, hvc, hcv, _⟩
      exact hCiSep hc (by decide) ⟨cp, [ap, npp, nip, nmp, nmip, rsp], _, hvc, hcv⟩
  obtain ⟨hciNe, hciNs, kind, nmPtr, hkindLe, hNmL, hNmR, hKindSpec, hNmSpec⟩ := hCiParts
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨hEnv.1,
    not_or.mpr ⟨hciNe, by rw [hciNs]; decide⟩⟩⟩)]
  refine hKindSpec _ ?_
  rw [ite_eq_right (by omega : ¬ kind.toNat > 7)]
  refine hNmSpec _ ?_
  have hNmUp := cc_liveName_to_upNameAt hInv hmTZ hNmR hNmL
  rw [ite_eq_right hNmUp.ne_zero]
  have hReflNew : ∀ q c, ext q = some c → (envData.es ≠ 0#64 ∧ q = envData.es) ∨
      ((envData.es ≠ 0#64 → q ≠ envData.es) ∧ ext q = some c) := fun q c hq => by
    by_cases h1 : envData.es ≠ 0#64 ∧ q = envData.es
    · exact Or.inl h1
    · exact Or.inr ⟨fun hne hqe => h1 ⟨hne, hqe⟩, hq⟩
  have hAfter : (∀ s ∈ envData.slots, (s.state &&& 3#64) = 1#64 → ¬ LiveNameIn H s.name ci.name) →
      lkSfEnvInsertAfterLocalSpec rt envRaw ciPtr nmPtr ci.name.hash 0#32 envData.cap envData.len
        envData.tombs m (fun r => k r.1) := fun hNotIn => by
    have hDoRehash : ∀ (newCap : BitVec 64),
        lkCps lkEnvRehashSpec (rt, envRaw, newCap, ()) (fun (ok, ()) m2 =>
          if ok = 0#64 then k 1#32 m2
          else lkSfEnvInsertSlotWrap envRaw ciPtr nmPtr ci.name.hash 0#32 m2 (fun r => k r.1)) m :=
      fun newCap =>
        cc_env_rehash_step hEnv hAr hm
          (fun m1 hm1 => by
            dsimp only; rw [ite_eq_left rfl]
            exact ⟨H, ext, envData, LkHeapLe.refl H, fun _ _ _ h => h, hReflNew,
              hEnv, hAr, hInv, v2EnvExtSplit_to_extFramed hSp, hm1,
              fun h => absurd h (by decide)⟩)
          (fun ext1 d1 m1 hes1 hbag1 hRehIff hKeep1 hExtNew1 hEnv1 hAr1 hm1 => by
            dsimp only; rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
            dsimp only [lkSfEnvInsertSlotWrap]; rw [ite_eq_left rfl]
            have hSp1 : v2EnvExtSplit ext1 envRaw d1 F := v2EnvExtSplit_of_add hSp hExtNew1
            have hNotIn1 : ∀ s ∈ d1.slots, (s.state &&& 3#64) = 1#64 →
                ¬ LiveNameIn H s.name ci.name := fun s hs hu =>
              hNotIn s ((hRehIff s).mp ⟨hs, hu⟩).1 hu
            refine cc_env_insertSlot_step hEnv1 hAr1 hRecAr hes1 hNmL (hbag1 ▸ hNmR) hCi
              (hbag1 ▸ hCiRFull) rfl hNotIn1 (hbag1 ▸ hInv) hm1
              ⟨H, ext1, d1, LkHeapLe.refl H, hKeep1, hExtNew1, hEnv1, hAr1, hbag1 ▸ hInv,
                v2EnvExtSplit_to_extFramed hSp1, hm1, fun h => absurd h (by decide)⟩
              fun H2 d2 m2 hsub02 hes2 hInsIff hEnv2 hAr2 hInv2 hm2 => by
                have hExtNew2 : ∀ q c, ext1 q = some c → (d2.es ≠ 0#64 ∧ q = d2.es) ∨
                    ((envData.es ≠ 0#64 → q ≠ envData.es) ∧ ext q = some c) := by
                  rw [hes2]; exact hExtNew1
                have hSp2 : v2EnvExtSplit ext1 envRaw d2 F := v2EnvExtSplit_of_add hSp hExtNew2
                exact ⟨H2, ext1, d2, hsub02, hKeep1, hExtNew2, hEnv2, hAr2, hInv2,
                  v2EnvExtSplit_to_extFramed hSp2, hm2, fun _ =>
                    cc_addConst_aligned_post hsub02 hNmL hMem0 hRehIff hInsIff hEnv1 hEnv2 hInv2
                      hm2⟩)
    dsimp only [lkSfEnvInsertAfterLocalSpec]
    by_cases hc0 : envData.cap = 0#64
    · rw [ite_eq_left hc0]; exact hDoRehash 16#64
    · rw [ite_eq_right hc0]
      by_cases hre : (envData.cap * 3#64).ult ((envData.len + envData.tombs + 1#64) * 4#64) = true
      · rw [ite_eq_left hre]; exact hDoRehash _
      · rw [ite_eq_right hre]
        dsimp only [lkSfEnvInsertSlotWrap]; rw [ite_eq_left rfl]
        have hesNe : envData.es ≠ 0#64 := fun h => hc0 (hEnv.2.1 h).1
        exact cc_env_insertSlot_step hEnv hAr hRecAr hesNe hNmL hNmR hCi hCiRFull rfl hNotIn
          hInv hm
          ⟨H, ext, envData, LkHeapLe.refl H, fun _ _ _ h => h, hReflNew,
            hEnv, hAr, hInv, v2EnvExtSplit_to_extFramed hSp, hm, fun h => absurd h (by decide)⟩
          fun H2 d2 m2 hsub02 hes2 hInsIff hEnv2 hAr2 hInv2 hm2 => by
            have hRefl2 : ∀ q c, ext q = some c → (d2.es ≠ 0#64 ∧ q = d2.es) ∨
                ((envData.es ≠ 0#64 → q ≠ envData.es) ∧ ext q = some c) := by
              rw [hes2]; exact hReflNew
            have hSp2 : v2EnvExtSplit ext envRaw d2 F := v2EnvExtSplit_of_add hSp hRefl2
            exact ⟨H2, ext, d2, hsub02, fun _ _ _ h => h, hRefl2, hEnv2, hAr2, hInv2,
              v2EnvExtSplit_to_extFramed hSp2, hm2, fun _ =>
                cc_addConst_aligned_post hsub02 hNmL hMem0 (fun _ => Iff.rfl) hInsIff hEnv hEnv2
                  hInv2 hm2⟩
  obtain ⟨mE, mRest, hu, hd, hEm, _⟩ := sep_iff.mp (by fperm hm :
    (envData.mem (H, ext) envRaw ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : envData.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have h0 := hEnv.2.1 hes
    have hM0 : (lkEnvFullMem envRaw 0#64 envData.cap envData.len envData.tombs envData.qi
        envData.tl envData.ver 0#64 envData.upGen ⋆ Eq mRest) m :=
      sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩
    refine ⟨ci.name, hNmUp, envData.es, envData.cap, envData.len, envData.tombs, envData.qi,
      envData.tl, envData.ver, 0#64, envData.upGen, envData.slots, Eq mRest, ?_, ?_⟩
    · rw [ite_eq_right (fun h => h.2 hes), hes]; exact hM0
    · rw [ite_eq_right (fun h => h.2 hes)]
      exact hAfter fun s hs => by rw [h0.2.2.2.1] at hs; cases hs
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, hpwf, hsnd, _, _⟩ := hEnv.2.2 hes
    rw [htok] at hEm; rcases hEm with ⟨_, _, hMemE⟩
    have hcapNe : envData.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    have hAll : (lkEnvFullMem envRaw envData.es envData.cap envData.len envData.tombs envData.qi
        envData.tl envData.ver 0#64 envData.upGen ⋆ lkEnvSlots envData.es envData.slots ⋆
        (lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
          (allocCap (envData.cap.toNat * 32)) ⋆ Eq mRest)) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, rfl⟩; fperm t
    obtain ⟨kns, hMeta, hknsLive⟩ := cc_slotsMeta_of_envInv hEnv hes hInv hm
    refine ⟨ci.name, hNmUp, envData.es, envData.cap, envData.len, envData.tombs, envData.qi,
      envData.tl, envData.ver, 0#64, envData.upGen, envData.slots,
      lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
        (allocCap (envData.cap.toNat * 32)) ⋆ Eq mRest, ?_, ?_⟩
    · rw [ite_eq_left ⟨hcapNe, hes⟩]; exact hAll
    · rw [ite_eq_left ⟨hcapNe, hes⟩]
      refine ⟨kns, hpow, hclt, hsl, hMeta, ?_⟩
      cases hfs : lkEnvFindSlot envData.slots kns ci.name.hash ci.name (envData.cap - 1#64)
          (ci.name.hash &&& (envData.cap - 1#64)) envData.cap.toNat with
      | some j =>
        dsimp only; rw [ite_eq_left rfl]
        exact ⟨H, ext, envData, LkHeapLe.refl H, fun _ _ _ h => h, hReflNew,
          hEnv, hAr, hInv, v2EnvExtSplit_to_extFramed hSp, hm, fun h => absurd h (by decide)⟩
      | none =>
        dsimp only
        refine hAfter (lkEnvFindSlot_none_not_in hcapNe hpow hsl hpwf
          (fun s hs hu => let ⟨nm0, _, hn0, hh0, _, _⟩ := hsnd s hs hu; ⟨nm0, hn0, hh0⟩)
          (fun i hi hu =>
            let ⟨nm0, hk0, _, _⟩ := hMeta i hi hu
            ⟨nm0, hk0, hknsLive i hi hu nm0 hk0⟩) hInv.1.1 hfs)

end

/-! ## 3. Compiled Table-Aligned `lk_env_erase` (`hErAl`, `0` Extern Hyps!) -/

private theorem cc_sfCanonΓL1_has_env_erase_extCore (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_erase" lkEnvEraseExtCoreSpec := by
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
  have hEnv : List.Sublist [lk_env_erase] lkSfEnvLocalCore_fns := by
    have hf := List.filter_sublist (l := lkSfEnvLocalCore_fns)
      (p := fun f : Fn => f.name == "lk_env_erase")
    have heq : lkSfEnvLocalCore_fns.filter (fun f => f.name == "lk_env_erase") =
        [lk_env_erase] := by t_kernel_rfl
    rwa [heq] at hf
  have hSub : List.Sublist ([lk_dec, lk_name_hash, lk_name_eq] ++ [lk_env_erase])
      lkSfRtCoreEnv_fns := by
    have h1 := (hCore.trans (List.sublist_append_left _ Env.Decl.lkDecl_fns)).append hEnv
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
      lk_env_erase_extCore_wp _ (sfCanonΓL1_has_name_hash ro hnd)
        (sfCanonΓL1_has_name_eq_ro ro hnd)
        (sfCanonΓL1_has_dec_ext_core ro hnd) xs m Q _ hs

private theorem cc_liveCInfo_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) {p : BitVec 64} {ci : LkConstInfo}
    (hp : S p) (h : LiveCInfoIn H p ci) : LiveCInfoIn H' p ci := by
  have hm0 := hm.to_lkHeapMonoOn
  have hStep : ∀ {tg : Nat} {os : List (BitVec 64)} {sc : List UInt8} {q x : BitVec 64},
      S q → LkTwoZoneCtor H LkPersistMap.empty q tg os sc → x ∈ os → S x :=
    fun hq hc hx => hcl _ _ hq (Or.inl ⟨_, _, _, hc, hx⟩)
  have hCval : ∀ {cv : LkConstantVal} {q : BitVec 64}, S q →
      cv.Realizes H LkPersistMap.empty q → cv.Realizes H' LkPersistMap.empty q := by
    intro ⟨nm, lps, ty⟩ q hq ⟨np, lp, tp, hc, h1, h2, h3⟩
    exact ⟨np, lp, tp, lkTwoZoneCtor_monoOn hm0 hq hc,
      lkName_realizes_monoOn hm0 hcl (hStep hq hc (by simp)) h1,
      lkListRealizes_monoOn hm0 hcl (fun _ _ hS hn => lkName_realizes_monoOn hm0 hcl hS hn)
        (hStep hq hc (by simp)) h2,
      lkExpr_realizes_monoOn hm0 hcl (hStep hq hc (by simp)) h3⟩
  have hRul : ∀ {rr : LkRecursorRule} {q : BitVec 64}, S q →
      rr.Realizes H LkPersistMap.empty q → rr.Realizes H' LkPersistMap.empty q := by
    intro ⟨cn, nf, rhs⟩ q hq ⟨p1, p2, p3, hc, h1, h2, h3⟩
    exact ⟨p1, p2, p3, lkTwoZoneCtor_monoOn hm0 hq hc,
      lkName_realizes_monoOn hm0 hcl (hStep hq hc (by simp)) h1,
      lkNatTwoZone_monoOn hm0 (hStep hq hc (by simp)) h2,
      lkExpr_realizes_monoOn hm0 hcl (hStep hq hc (by simp)) h3⟩
  cases ci with
  | axInfo av =>
    rcases h with ⟨vp, hc, cp, hvc, hcv⟩
    have hv := hStep hp hc List.mem_cons_self
    exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hp hc, cp, lkTwoZoneCtor_monoOn hm0 hv hvc,
      hCval (hStep hv hvc List.mem_cons_self) hcv⟩
  | defnInfo dv =>
    rcases dv with ⟨_, _, h0, _, _⟩
    rcases h with ⟨vp, hc, cp, valp, hp', ap, hvc, hcv, hval, hhp, hap⟩
    have hv := hStep hp hc List.mem_cons_self
    exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hp hc, cp, valp, hp', ap, lkTwoZoneCtor_monoOn hm0 hv hvc,
      hCval (hStep hv hvc List.mem_cons_self) hcv,
      lkExpr_realizes_monoOn hm0 hcl (hStep hv hvc (by simp)) hval,
      (by cases h0 with
          | opaqueHint | abbrevHint => exact hhp
          | regularHint _ => exact lkTwoZoneCtor_monoOn hm0 (hStep hv hvc (by simp)) hhp),
      lkListRealizes_monoOn hm0 hcl (fun _ _ hS hn => lkName_realizes_monoOn hm0 hcl hS hn)
        (hStep hv hvc (by simp)) hap⟩
  | thmInfo tv =>
    rcases h with ⟨vp, hc, cp, valp, ap, hvc, hcv, hval, hap⟩
    have hv := hStep hp hc List.mem_cons_self
    exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hp hc, cp, valp, ap, lkTwoZoneCtor_monoOn hm0 hv hvc,
      hCval (hStep hv hvc List.mem_cons_self) hcv,
      lkExpr_realizes_monoOn hm0 hcl (hStep hv hvc (by simp)) hval,
      lkListRealizes_monoOn hm0 hcl (fun _ _ hS hn => lkName_realizes_monoOn hm0 hcl hS hn)
        (hStep hv hvc (by simp)) hap⟩
  | opaqueInfo ov =>
    rcases h with ⟨vp, hc, cp, valp, ap, hvc, hcv, hval, hap⟩
    have hv := hStep hp hc List.mem_cons_self
    exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hp hc, cp, valp, ap, lkTwoZoneCtor_monoOn hm0 hv hvc,
      hCval (hStep hv hvc List.mem_cons_self) hcv,
      lkExpr_realizes_monoOn hm0 hcl (hStep hv hvc (by simp)) hval,
      lkListRealizes_monoOn hm0 hcl (fun _ _ hS hn => lkName_realizes_monoOn hm0 hcl hS hn)
        (hStep hv hvc (by simp)) hap⟩
  | quotInfo qv =>
    rcases h with ⟨vp, hc, cp, hvc, hcv⟩
    have hv := hStep hp hc List.mem_cons_self
    exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hp hc, cp, lkTwoZoneCtor_monoOn hm0 hv hvc,
      hCval (hStep hv hvc List.mem_cons_self) hcv⟩
  | inductInfo iv =>
    rcases h with ⟨vp, hc, hrfl, cp, npp, nip, ap, ctp, nnp, hvc, hcv, h1, h2, h3, h4, h5⟩
    have hv := hStep hp hc List.mem_cons_self
    exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hp hc, hrfl, cp, npp, nip, ap, ctp, nnp,
      lkTwoZoneCtor_monoOn hm0 hv hvc, hCval (hStep hv hvc List.mem_cons_self) hcv,
      lkNatTwoZone_monoOn hm0 (hStep hv hvc (by simp)) h1,
      lkNatTwoZone_monoOn hm0 (hStep hv hvc (by simp)) h2,
      lkListRealizes_monoOn hm0 hcl (fun _ _ hS hn => lkName_realizes_monoOn hm0 hcl hS hn)
        (hStep hv hvc (by simp)) h3,
      lkListRealizes_monoOn hm0 hcl (fun _ _ hS hn => lkName_realizes_monoOn hm0 hcl hS hn)
        (hStep hv hvc (by simp)) h4,
      lkNatTwoZone_monoOn hm0 (hStep hv hvc (by simp)) h5⟩
  | ctorInfo cv =>
    rcases h with ⟨vp, hc, cp, ip, cip, npp, nfp, hvc, hcv, h1, h2, h3, h4⟩
    have hv := hStep hp hc List.mem_cons_self
    exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hp hc, cp, ip, cip, npp, nfp,
      lkTwoZoneCtor_monoOn hm0 hv hvc, hCval (hStep hv hvc List.mem_cons_self) hcv,
      lkName_realizes_monoOn hm0 hcl (hStep hv hvc (by simp)) h1,
      lkNatTwoZone_monoOn hm0 (hStep hv hvc (by simp)) h2,
      lkNatTwoZone_monoOn hm0 (hStep hv hvc (by simp)) h3,
      lkNatTwoZone_monoOn hm0 (hStep hv hvc (by simp)) h4⟩
  | recInfo rv =>
    rcases h with ⟨vp, hc, cp, ap, npp, nip, nmp, nmip, rsp, hvc, hcv, h1, h2, h3, h4, h5, h6⟩
    have hv := hStep hp hc List.mem_cons_self
    exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hp hc, cp, ap, npp, nip, nmp, nmip, rsp,
      lkTwoZoneCtor_monoOn hm0 hv hvc, hCval (hStep hv hvc List.mem_cons_self) hcv,
      lkListRealizes_monoOn hm0 hcl (fun _ _ hS hn => lkName_realizes_monoOn hm0 hcl hS hn)
        (hStep hv hvc (by simp)) h1,
      lkNatTwoZone_monoOn hm0 (hStep hv hvc (by simp)) h2,
      lkNatTwoZone_monoOn hm0 (hStep hv hvc (by simp)) h3,
      lkNatTwoZone_monoOn hm0 (hStep hv hvc (by simp)) h4,
      lkNatTwoZone_monoOn hm0 (hStep hv hvc (by simp)) h5,
      lkListRealizes_monoOn hm0 hcl (fun _ _ hS hr => hRul hS hr)
        (hStep hv hvc (by simp)) h6⟩

private theorem cc_envSlots_dom_eq {es : BitVec 64} :
    ∀ {s1 s2 : List LkEnvSlot} {F : Mem 64 → Prop} {q : BitVec 64} {m : Mem 64},
      s1.length = s2.length → (lkEnvSlots es s2 ⋆ F) m →
      (∀ m0, (lkEnvSlots es s1 ⋆ F) m0 → q ∈ m0) → q ∈ m
  | [], [], _, _, _, _, hm, h0 => h0 _ hm
  | a :: as, b :: bs, F, q, m, hlen, hm, h0 => by
    unfold lkEnvSlots LkEnvSlot.atPtr at hm
    have h1 := v2Obs_cell64_dom_eq es a.name b.name (F := cell64 (es + 8#64) b.hash ⋆
      cell64 (es + 16#64) b.cinfo ⋆ cell64 (es + 24#64) b.state ⋆
      lkEnvSlots (es + 32#64) bs ⋆ F) m (by fperm hm) fun mA hmA =>
      v2Obs_cell64_dom_eq (es + 8#64) a.hash b.hash (F := cell64 es a.name ⋆
        cell64 (es + 16#64) b.cinfo ⋆ cell64 (es + 24#64) b.state ⋆
        lkEnvSlots (es + 32#64) bs ⋆ F) mA (by fperm hmA) fun mB hmB =>
        v2Obs_cell64_dom_eq (es + 16#64) a.cinfo b.cinfo (F := cell64 es a.name ⋆
          cell64 (es + 8#64) a.hash ⋆ cell64 (es + 24#64) b.state ⋆
          lkEnvSlots (es + 32#64) bs ⋆ F) mB (by fperm hmB) fun mC hmC =>
          v2Obs_cell64_dom_eq (es + 24#64) a.state b.state (F := cell64 es a.name ⋆
            cell64 (es + 8#64) a.hash ⋆ cell64 (es + 16#64) a.cinfo ⋆
            lkEnvSlots (es + 32#64) bs ⋆ F) mC (by fperm hmC) fun mD hmD =>
            cc_envSlots_dom_eq (Nat.succ.inj hlen)
              (F := cell64 es a.name ⋆ cell64 (es + 8#64) a.hash ⋆
                cell64 (es + 16#64) a.cinfo ⋆ cell64 (es + 24#64) a.state ⋆ F)
              (by fperm hmD) fun mE hmE =>
              h0 mE (by unfold lkEnvSlots LkEnvSlot.atPtr; fperm hmE)
    exact h1

private theorem cc_envFullMem_dom_eq {envRaw es cap l1 l2 t1 t2 v1 v2 upEnv upGen : BitVec 64}
    {qi1 qi2 tl : BitVec 32} {F : Mem 64 → Prop} {q : BitVec 64} {m : Mem 64}
    (hm : (lkEnvFullMem envRaw es cap l2 t2 qi2 tl v2 upEnv upGen ⋆ F) m)
    (h0 : ∀ m0, (lkEnvFullMem envRaw es cap l1 t1 qi1 tl v1 upEnv upGen ⋆ F) m0 → q ∈ m0) :
    q ∈ m := by
  unfold lkEnvFullMem lkEnvStructMem at hm
  exact v2Obs_cell64_dom_eq (envRaw + 16#64) l1 l2
    (F := cell64 envRaw es ⋆ cell64 (envRaw + 8#64) cap ⋆ cell64 (envRaw + 24#64) t2 ⋆
      cell (t := i32) (envRaw + 32#64) qi2 ⋆ cell (t := i32) (envRaw + 36#64) tl ⋆
      cell64 (envRaw + 40#64) v2 ⋆ cell64 (envRaw + 48#64) upEnv ⋆
      cell64 (envRaw + 56#64) upGen ⋆ F) m (by fperm hm) fun m1 hm1 =>
    v2Obs_cell64_dom_eq (envRaw + 24#64) t1 t2
      (F := cell64 envRaw es ⋆ cell64 (envRaw + 8#64) cap ⋆ cell64 (envRaw + 16#64) l1 ⋆
        cell (t := i32) (envRaw + 32#64) qi2 ⋆ cell (t := i32) (envRaw + 36#64) tl ⋆
        cell64 (envRaw + 40#64) v2 ⋆ cell64 (envRaw + 48#64) upEnv ⋆
        cell64 (envRaw + 56#64) upGen ⋆ F) m1 (by fperm hm1) fun m2 hm2 =>
      v2Obs_cell_dom_eq (t := i32) (envRaw + 32#64) qi1 qi2
        (F := cell64 envRaw es ⋆ cell64 (envRaw + 8#64) cap ⋆ cell64 (envRaw + 16#64) l1 ⋆
          cell64 (envRaw + 24#64) t1 ⋆ cell (t := i32) (envRaw + 36#64) tl ⋆
          cell64 (envRaw + 40#64) v2 ⋆ cell64 (envRaw + 48#64) upEnv ⋆
          cell64 (envRaw + 56#64) upGen ⋆ F) m2 (by fperm hm2) fun m3 hm3 =>
        v2Obs_cell64_dom_eq (envRaw + 40#64) v1 v2
          (F := cell64 envRaw es ⋆ cell64 (envRaw + 8#64) cap ⋆ cell64 (envRaw + 16#64) l1 ⋆
            cell64 (envRaw + 24#64) t1 ⋆ cell (t := i32) (envRaw + 32#64) qi1 ⋆
            cell (t := i32) (envRaw + 36#64) tl ⋆ cell64 (envRaw + 48#64) upEnv ⋆
            cell64 (envRaw + 56#64) upGen ⋆ F) m3 (by fperm hm3) fun m4 hm4 =>
          h0 m4 (by unfold lkEnvFullMem lkEnvStructMem; fperm hm4)

public section

/-- **Compiled Table-Aligned `lk_env_erase` (`sfCanonΓL1_has_v2Obs_envErase_aligned`,
`0` Extern Hyps!):**
discharges the EXACT Stage-3 `hErAl` obligation directly from compiled `lk_env_erase_extCore_wp`
whenever `lkenv.find? nm = none` and `lkenvTmp = lkenv.setConst ci` with `ci.name = nm`! -/
theorem sfCanonΓL1_has_v2Obs_envErase_aligned (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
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
    (hAl : V2IndObsEnvTableAligned m envData (lkenv.setConst ci)) :
    v2Call1 (sfCanonΓL1 lkSfRtLiveMod ro) "lk_env_erase" [i64, i64, i64, i64] i32
      (rt, pool, envRaw, nmPtr, ())
      (fun _ m' => ∃ H' envData',
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧
        envData'.es = envData.es ∧
        sfSafeEnvInv (H', ext) envRaw envData' ∧ v2EnvRecArityOk (H', ext) envData' ∧
        v2HeapInv H' (bagAdd envData'.bag R) ∧
        LkExtFramed ext (envData'.mem (H', ext) envRaw ⋆ F) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ envData'.mem (H', ext) envRaw ⋆ F) m' ∧
        V2IndObsEnvTableAligned m' envData' lkenv) m := by
  let k : BitVec 32 → Mem 64 → Prop := fun _ m' => ∃ H' envData',
    LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧
    envData'.es = envData.es ∧
    sfSafeEnvInv (H', ext) envRaw envData' ∧ v2EnvRecArityOk (H', ext) envData' ∧
    v2HeapInv H' (bagAdd envData'.bag R) ∧
    LkExtFramed ext (envData'.mem (H', ext) envRaw ⋆ F) ∧
    (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ envData'.mem (H', ext) envRaw ⋆ F) m' ∧
    V2IndObsEnvTableAligned m' envData' lkenv
  refine ⟨fun r => k r.1, cc_sfCanonΓL1_has_env_erase_extCore ro hnd _ m _ _ ?_, fun _ _ h => h⟩
  have hMemTmp := (v2Obs_envTableAligned_iff_mem hEnv hInv hm).mp hAl
  have hInTmp : ∃ s ∈ envData.slots, (s.state &&& 3#64) = 1#64 ∧ LiveNameIn H s.name nm :=
    (hMemTmp nm).mpr (by rw [← hCiNm, v2Obs_lkenv_setConst_self_s4]; rfl)
  have hes : envData.es ≠ 0#64 := fun h0 => by
    rcases hInTmp with ⟨s, hs, _, _⟩; rw [(hEnv.2.1 h0).2.2.2.1] at hs; cases hs
  dsimp only [lkEnvEraseExtCoreSpec]
  have hNmRFull : HeapReach H (rcSupp (bagAdd envData.bag R)) nmPtr :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hNmR
  have hNmUp := cc_liveName_to_upNameAt hInv (by fperm hm) hNmRFull hNm
  rw [ite_eq_right (not_or.mpr ⟨hEnv.1, hNmUp.ne_zero⟩)]
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by fperm hm :
    (envData.mem (H, ext) envRaw ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
  unfold LkDecodeEnvData.mem at hEm; rw [ite_eq_right hes] at hEm
  obtain ⟨hcapPos, hpow, hclt, hleAc, hfitAc, htok, hsl, hcnt, htombs, hpwf, hsnd, hunu, huniq⟩ :=
    hEnv.2.2 hes
  rw [htok] at hEm; rcases hEm with ⟨_, hliveEs, hMemE⟩
  have hcapNe : envData.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
  obtain ⟨kns, hMeta, hknsLive⟩ := cc_slotsMeta_of_envInv hEnv hes hInv hm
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
    obtain ⟨hj, hju, _, hkj⟩ := lkEnvFindSlot_some_props hfs
    have hNmJ : LiveNameIn H (envData.slots[j]'hj).name nm := hknsLive j hj hju nm hkj
    have hgetBang : envData.slots[j]! = envData.slots[j]'hj := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    rw [hgetBang]
    obtain ⟨hsl', hposU, hcu', hct', hpwf', hbagEq⟩ := lkEnvEraseSlot_props hj hju hpwf
    let qi' :=
      if ((envData.slots[j]'hj).state &&& 0x0000000100000000#64) ≠ 0#64 then envData.qi &&& 1#32
      else envData.qi &&& 0x101#32
    let slots' := envData.slots.set j LkEnvSlot.tomb
    let d' : LkDecodeEnvData :=
      { es := envData.es, cap := envData.cap, len := envData.len - 1#64
      , tombs := envData.tombs + 1#64, qi := qi', tl := envData.tl
      , ver := envData.ver + 1#64, upGen := envData.upGen
      , slots := slots', tokEs := some (allocCap (envData.cap.toNat * 32)) }
    have hSumLe : envData.len.toNat + envData.tombs.toNat ≤ envData.cap.toNat := by
      have := lkEnvCountUsed_add_tombs_le envData.slots; omega
    have hLenSub : (envData.len - 1#64).toNat = envData.len.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ envData.len.toNat; omega)),
        show (1#64 : BitVec 64).toNat = 1 from rfl]
    have hTombsAdd : (envData.tombs + 1#64).toNat = envData.tombs.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    intro m1 hm1
    have hBagSplit : bagAdd envData.bag R =
        rcAdd1 (rcAdd1 (bagAdd d'.bag R) (envData.slots[j]'hj).cinfo)
          (envData.slots[j]'hj).name := by
      dsimp only [LkDecodeEnvData.bag, d', slots']; rw [hbagEq]
      funext q; unfold bagAdd bagSingle rcAdd1
      by_cases h1 : q = (envData.slots[j]'hj).name <;>
        by_cases h2 : q = (envData.slots[j]'hj).cinfo <;> simp [h1, h2] <;> omega
    let Fenv1 := lkEnvFullMem envRaw envData.es envData.cap (envData.len - 1#64)
        (envData.tombs + 1#64) qi' envData.tl (envData.ver + 1#64) 0#64 envData.upGen ⋆
      lkEnvSlots envData.es slots' ⋆
      lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
        (allocCap (envData.cap.toNat * 32)) ⋆ F
    have hFr1 : LkExtFramed ext Fenv1 := fun q c hqc mx hmx =>
      cc_envFullMem_dom_eq
        (l1 := envData.len) (t1 := envData.tombs) (qi1 := envData.qi) (v1 := envData.ver)
        (F := lkEnvSlots envData.es slots' ⋆
          lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
            (allocCap (envData.cap.toNat * 32)) ⋆ F)
        (by dsimp only [Fenv1] at hmx; fperm hmx) fun mA hmA =>
        cc_envSlots_dom_eq (s1 := envData.slots) hsl'.symm
          (F := lkEnvFullMem envRaw envData.es envData.cap envData.len envData.tombs envData.qi
            envData.tl envData.ver 0#64 envData.upGen ⋆
            lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
              (allocCap (envData.cap.toNat * 32)) ⋆ F)
          (by fperm hmA) fun mB hmB =>
          hFr q c hqc mB (sep_mono (P := lkEnvFullMem envRaw envData.es envData.cap envData.len
            envData.tombs envData.qi envData.tl envData.ver 0#64 envData.upGen ⋆
            lkEnvSlots envData.es envData.slots ⋆
            lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
              (allocCap (envData.cap.toNat * 32))) (fun _ hE0 => by
            unfold LkDecodeEnvData.mem; rw [ite_eq_right hes, htok]
            exact ⟨hsl, hliveEs, hE0⟩) (by fperm hmB))
    refine v2HeapInv_dec hFr1 (hBagSplit ▸ hInv)
      (by dsimp only [Rsl, Fenv1, slots'] at hm1 ⊢; fperm hm1)
      fun _ H1 m2 hle1 _ hInv1 hm2 => ?_
    refine v2HeapInv_dec hFr1 hInv1 hm2 fun _ H2 m3 hle2 _ hInv2 hm3 => ?_
    have hle02All : LkHeapLeOn (HeapReach H (rcSupp (bagAdd d'.bag R))) H H2 :=
      lkHeapLeOn_reach_trans
        (hle1.anti fun _ hr => heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, rcAdd1] at hq ⊢; omega) hr) hle2
    have hle02R : LkHeapLeOn (HeapReach H (rcSupp R)) H H2 :=
      hle02All.anti fun _ hr => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hr
    have hclD' : HeapClosed H (HeapReach H (rcSupp (bagAdd d'.bag R))) := heapClosed_reach H _
    have hEnv2 : sfSafeEnvInv (H2, ext) envRaw d' := by
      refine ⟨hEnv.1, fun h => absurd h hes, fun _ =>
        ⟨hcapPos, hpow, hclt, hleAc, hfitAc, rfl, hsl'.trans hsl,
         by rw [hcu', hcnt, hLenSub], by rw [hct', htombs, hTombsAdd], hpwf', ?_, ?_, ?_⟩⟩
      · intro s hs hu
        obtain ⟨k0, hk0, rfl⟩ := List.mem_iff_getElem.mp hs
        rw [List.length_set] at hk0
        by_cases hkj0 : k0 = j
        · subst hkj0; rw [List.getElem_set_self] at hu
          simp only [LkEnvSlot.tomb] at hu; exact absurd hu (by decide)
        · rw [List.getElem_set_ne (Ne.symm hkj0)] at hu ⊢
          obtain ⟨nm0, ci0, hn0, hh0, hc0, hcn0⟩ :=
            hsnd (envData.slots[k0]'hk0) (List.getElem_mem hk0) hu
          have hmem' : envData.slots[k0]'hk0 ∈ slots' := by
            rw [List.mem_iff_getElem]
            exact ⟨k0, by simp [slots', hk0], by simp [slots', List.getElem_set_ne (Ne.symm hkj0)]⟩
          have hpos' := cc_bagOfEnvSlots_pos hmem' hu
          have hnmR' : HeapReach H (rcSupp (bagAdd d'.bag R)) (envData.slots[k0]'hk0).name :=
            TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, LkDecodeEnvData.bag, d']; have := hpos'.1; omega)
          have hciR' : HeapReach H (rcSupp (bagAdd d'.bag R)) (envData.slots[k0]'hk0).cinfo :=
            TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, LkDecodeEnvData.bag, d']; have := hpos'.2; omega)
          exact ⟨nm0, ci0, liveNameIn_mono_on hle02All hclD' hnmR' hn0, hh0,
            cc_liveCInfo_monoOn hle02All hclD' hciR' hc0, hcn0⟩
      · intro s hs hnu
        obtain ⟨k0, hk0, rfl⟩ := List.mem_iff_getElem.mp hs; rw [List.length_set] at hk0
        by_cases hkj0 : k0 = j
        · subst hkj0; rw [List.getElem_set_self]; rfl
        · rw [List.getElem_set_ne (Ne.symm hkj0)] at hnu ⊢
          exact hunu (envData.slots[k0]'hk0) (List.getElem_mem hk0) hnu
      · intro i k0 hi hk0 hui huk nm0 hni hnk
        have hi0 : i < envData.slots.length := by simpa [d', slots'] using hi
        have hk0' : k0 < envData.slots.length := by simpa [d', slots'] using hk0
        have hij : i ≠ j := fun h => by
          subst h; simp only [d', slots', List.getElem_set_self, LkEnvSlot.tomb] at hui
          exact absurd hui (by decide)
        have hkj0 : k0 ≠ j := fun h => by
          subst h; simp only [d', slots', List.getElem_set_self, LkEnvSlot.tomb] at huk
          exact absurd huk (by decide)
        simp only [d', slots', List.getElem_set_ne (Ne.symm hij)] at hui hni
        simp only [d', slots', List.getElem_set_ne (Ne.symm hkj0)] at huk hnk
        obtain ⟨nmI, _, hnI, _, _, _⟩ := hsnd (envData.slots[i]'hi0) (List.getElem_mem hi0) hui
        obtain ⟨nmK, _, hnK, _, _, _⟩ := hsnd (envData.slots[k0]'hk0') (List.getElem_mem hk0') huk
        have hmemI' : envData.slots[i]'hi0 ∈ slots' := by
          rw [List.mem_iff_getElem]
          exact ⟨i, by simp [slots', hi0], by simp [slots', List.getElem_set_ne (Ne.symm hij)]⟩
        have hmemK' : envData.slots[k0]'hk0' ∈ slots' := by
          rw [List.mem_iff_getElem]
          exact ⟨k0, by simp [slots', hk0'], by simp [slots', List.getElem_set_ne (Ne.symm hkj0)]⟩
        have hnI2 : LiveNameIn H2 (envData.slots[i]'hi0).name nmI :=
          liveNameIn_mono_on hle02All hclD' (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, LkDecodeEnvData.bag, d']
            have := (cc_bagOfEnvSlots_pos hmemI' hui).1; omega)) hnI
        have hnK2 : LiveNameIn H2 (envData.slots[k0]'hk0').name nmK :=
          liveNameIn_mono_on hle02All hclD' (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, LkDecodeEnvData.bag, d']
            have := (cc_bagOfEnvSlots_pos hmemK' huk).1; omega)) hnK
        exact huniq i k0 hi0 hk0' hui huk nm0
          (liveNameIn_func hInv2.1.1 hnI2 hni ▸ hnI)
          (liveNameIn_func hInv2.1.1 hnK2 hnk ▸ hnK)
    have hAr2 : v2EnvRecArityOk (H2, ext) d' := by
      intro s rv hs hu hci2
      obtain ⟨k0, hk0, rfl⟩ := List.mem_iff_getElem.mp hs
      rw [show d'.slots.length = envData.slots.length by simp [d', slots']] at hk0
      by_cases hkj0 : k0 = j
      · subst hkj0; simp only [d', slots', List.getElem_set_self, LkEnvSlot.tomb] at hu
        exact absurd hu (by decide)
      · simp only [d', slots', List.getElem_set_ne (Ne.symm hkj0)] at hu hci2
        obtain ⟨_, ci0, _, _, hci0, _⟩ := hsnd (envData.slots[k0]'hk0) (List.getElem_mem hk0) hu
        have hmem' : envData.slots[k0]'hk0 ∈ slots' := by
          rw [List.mem_iff_getElem]
          exact ⟨k0, by simp [slots', hk0], by simp [slots', List.getElem_set_ne (Ne.symm hkj0)]⟩
        have hci02 : LiveCInfoIn H2 (envData.slots[k0]'hk0).cinfo ci0 :=
          cc_liveCInfo_monoOn hle02All hclD' (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, LkDecodeEnvData.bag, d']
            have := (cc_bagOfEnvSlots_pos hmem' hu).2; omega)) hci0
        have hEq := liveCInfoIn_func hInv2.1.1 hci02 hci2
        subst hEq; exact hAr _ rv (List.getElem_mem hk0) hu hci0
    have hFr2 : LkExtFramed ext (d'.mem (H2, ext) envRaw ⋆ F) := fun q c hqc mx hmx =>
      hFr1 q c hqc mx (by
        obtain ⟨mE', mF', hu', hd', hEm', hFm'⟩ := sep_iff.mp hmx
        unfold LkDecodeEnvData.mem at hEm'; dsimp only [d'] at hEm'; rw [ite_eq_right hes] at hEm'
        have t := sep_iff.mpr ⟨mE', mF', hu', hd', hEm'.2.2, hFm'⟩; dsimp only [Fenv1]; fperm t)
    have hm3' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
        d'.mem (H2, ext) envRaw ⋆ F) m3 := by
      have h1 : ((lkEnvFullMem envRaw envData.es envData.cap (envData.len - 1#64)
          (envData.tombs + 1#64) qi' envData.tl (envData.ver + 1#64) 0#64 envData.upGen ⋆
          lkEnvSlots envData.es slots' ⋆
          lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
            (allocCap (envData.cap.toNat * 32))) ⋆
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ F)) m3 := by
        dsimp only [Fenv1] at hm3; fperm hm3
      have h2 := sep_mono (P' := d'.mem (H2, ext) envRaw) (fun _ hx => by
        unfold LkDecodeEnvData.mem; dsimp only [d']; rw [ite_eq_right hes]
        exact ⟨hsl'.trans hsl, hliveEs, hx⟩) h1
      fperm h2
    have hAl2 : V2IndObsEnvTableAligned m3 d' lkenv := by
      refine (v2Obs_envTableAligned_iff_mem hEnv2 hInv2 hm3').mpr fun nm0 => ?_
      constructor
      · rintro ⟨s, hs, hu, hLive2⟩
        obtain ⟨k0, hk0, rfl⟩ := List.mem_iff_getElem.mp hs
        rw [show d'.slots.length = envData.slots.length by simp [d', slots']] at hk0
        have hkj0 : k0 ≠ j := fun h => by
          subst h; simp only [d', slots', List.getElem_set_self, LkEnvSlot.tomb] at hu
          exact absurd hu (by decide)
        simp only [d', slots', List.getElem_set_ne (Ne.symm hkj0)] at hu hLive2
        obtain ⟨nmK, _, hnK, _, _, _⟩ := hsnd (envData.slots[k0]'hk0) (List.getElem_mem hk0) hu
        have hmem' : envData.slots[k0]'hk0 ∈ slots' := by
          rw [List.mem_iff_getElem]
          exact ⟨k0, by simp [slots', hk0], by simp [slots', List.getElem_set_ne (Ne.symm hkj0)]⟩
        have hnK2 : LiveNameIn H2 (envData.slots[k0]'hk0).name nmK :=
          liveNameIn_mono_on hle02All hclD' (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, LkDecodeEnvData.bag, d']
            have := (cc_bagOfEnvSlots_pos hmem' hu).1; omega)) hnK
        have hEq := liveNameIn_func hInv2.1.1 hnK2 hLive2
        subst hEq
        have hneNm : nmK ≠ nm := fun he => hkj0 (huniq k0 j hk0 hj hu hju nm (he ▸ hnK) hNmJ)
        have hInTmp0 := (hMemTmp nmK).mp ⟨envData.slots[k0]'hk0, List.getElem_mem hk0, hu, hnK⟩
        rwa [v2Obs_lkenv_setConst_ne_s4 (hCiNm.symm ▸ hneNm)] at hInTmp0
      · intro hSome
        have hneNm : nm0 ≠ nm := fun he => by subst he; simp [hAbs] at hSome
        have hInTmp0 : ((lkenv.setConst ci).find? nm0).isSome = true := by
          rwa [v2Obs_lkenv_setConst_ne_s4 (hCiNm.symm ▸ hneNm)]
        obtain ⟨s, hs, hu, hLive0⟩ := (hMemTmp nm0).mpr hInTmp0
        obtain ⟨k0, hk0, rfl⟩ := List.mem_iff_getElem.mp hs
        have hkj0 : k0 ≠ j := fun he => by
          subst he; exact hneNm (liveNameIn_func hInv.1.1 hLive0 hNmJ)
        have hmem' : envData.slots[k0]'hk0 ∈ d'.slots := by
          rw [List.mem_iff_getElem]
          exact ⟨k0, by simp [d', slots', hk0],
            by simp [d', slots', List.getElem_set_ne (Ne.symm hkj0)]⟩
        have hLive2 : LiveNameIn H2 (envData.slots[k0]'hk0).name nm0 :=
          liveNameIn_mono_on hle02All hclD' (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, LkDecodeEnvData.bag, d']
            have hpos1 := (cc_bagOfEnvSlots_pos hmem' hu).1
            dsimp only [d'] at hpos1; omega)) hLive0
        exact ⟨envData.slots[k0]'hk0, hmem', hu, hLive2⟩
    exact ⟨H2, d', hle02R, rfl, hEnv2, hAr2, hInv2, hFr2, hm3', hAl2⟩

end

/-! ## 4. Complete `22/22` (`100.0%`!) Compiled `V2IndObsStage4Callees` Discharge (`0` Hyps!) -/

private theorem cc_l1_to_base {ro : RoState} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) : (sfV2IndL1L2Base ro).Has nm S := by
  intro xs m Q X hs
  have h0 := hHas xs m Q X hs
  have hBoth : nm ∈ lkSfRtLiveMod.fns.map Fn.name ∧
      sfCanonΓL1 lkSfRtLiveMod ro nm as bs xs m Q (fun _ _ _ _ => False) := by
    unfold sfCanonΓL1 at h0 ⊢; generalize lkSfRtLiveMod.fns = fns at h0 ⊢
    have h1 := foldFnEnv_xFree ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns
      nm as bs xs m Q X (fun _ _ _ _ => False) h0
    have hDom : EnvDomSub (foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns)
        (fns.map Fn.name) := by
      simpa only [List.append_nil] using
        envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := fns) envDomSub_bot
    exact ⟨hDom nm as bs xs m Q _ h1, h1⟩
  exact Or.inl hBoth

private theorem cc_sfCanonΓL1_xFree (ro : RoState) : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
  unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _

private theorem cc_lift_l1_to_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : sfCanonΓL1 lkSfRtLiveMod ro nm as bs xs m Q X) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro nm as bs xs m Q X :=
  sfV2IndPreEnv_l1l2_le_canon deps api hL2Sub ro hL1Le hB128 _ _ _ xs m Q X
    (sfV2IndL1L2Base_le_preEnv ro sfBotCodeSpec _ _ _ xs m Q X
      (cc_l1_to_base (S := fun xs' m' Q' _ =>
        sfCanonΓL1 lkSfRtLiveMod ro nm as bs xs' m' Q' X)
        (fun _ _ _ _ h0 => cc_sfCanonΓL1_xFree ro _ _ _ _ _ _ _ _ h0)
        xs m Q X h))

public section

/-- **Complete `22/22` (`100.0%`!) Compiled `V2IndObsStage4Callees` Discharge
(`v2Obs_stage4Callees_of_canon`, `0` Extern Hyps!):**
plugs `sfCanonΓL1_has_v2Obs_envAddConst_aligned` directly into MR 189's
`v2Obs_stage4Callees_of_addAl` — ALL `22/22` Stage-4 callees discharged from real compiled C0! -/
theorem v2Obs_stage4Callees_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro))) :
    V2IndObsStage4Callees rt pool (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  refine v2Obs_stage4Callees_of_addAl deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA ?_
  intro envRaw ciPtr H ext R ci envData lkenvC F m hrtNe hEnv hAr hRecAr hCi hCiR hInv hSp hm hAl
  obtain ⟨P, hP, hK⟩ := sfCanonΓL1_has_v2Obs_envAddConst_aligned ro hnd hrtNe hEnv hAr hRecAr hCi
    hCiR hInv hSp hm hAl
  exact ⟨P, cc_lift_l1_to_canon deps api hL2Sub ro hL1Le hB128 hP, hK⟩

end

/-! ## 5. Compiled Value-Preserving `lk_mk_rec_name` & `lk_v2_ind_mk_app_n` (`0` Extern Hyps!) -/

private theorem cc_region_split_byte {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hn : 0 < n) (hfit : n < 2 ^ 64) (hm : (region p n ⋆ F) m) :
    ∃ b : BitVec 8, (cell (t := i8) p b ⋆ region (p + 1#64) (n - 1) ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨bs, hlen, hbs⟩, hF⟩ := sep_iff.mp hm
  cases bs with
  | nil => simp at hlen; omega
  | cons u tl =>
    have htl : tl.length + 1 < 2 ^ 64 := by simp only [List.length_cons] at hlen; omega
    have hsp : bytes p (u :: tl) = (bytes p [u] ⋆ bytes (p + 1#64) tl) :=
      Mem.At_append_sep [u] tl p (by simp; omega)
    have h1 : (bytes p [u] ⋆ bytes (p + 1#64) tl) m1 := by rw [← hsp]; exact hbs.symm
    obtain ⟨mA, mB, hu1, hd1, hA, hB⟩ := sep_iff.mp h1
    have hCell : cell (t := i8) p u.toBitVec mA := by
      rw [LeanQbe.T.FC.cell_i8_eq_bytes]
      have h : ∀ x : BitVec 8, Int.toBytes 1 x.toInt = [x.toNat.toUInt8] := by decide
      rw [h]; cases u with | ofBitVec bv => simpa using hA
    have hReg : region (p + 1#64) (n - 1) mB := ⟨tl, by simp at hlen; omega, hB.symm⟩
    have hm' : ((cell (t := i8) p u.toBitVec ⋆ region (p + 1#64) (n - 1)) ⋆ F) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨mA, mB, hu1, hd1, hCell, hReg⟩, hF⟩
    exact ⟨u.toBitVec, by fperm hm'⟩

private theorem cc_bytes4_rec (p : BitVec 64) :
    bytes (p + 32#64) [114, 101, 99, 0] =
    (cell (t := i8) (p + 32#64) 114#8 ⋆ cell (t := i8) (p + 33#64) 101#8 ⋆
     cell (t := i8) (p + 34#64) 99#8 ⋆ cell (t := i8) (p + 35#64) 0#8) := by
  have hc : ∀ (q : BitVec 64) (u : UInt8), bytes q [u] = cell (t := i8) q u.toBitVec :=
    fun q u => by
      rw [LeanQbe.T.FC.cell_i8_eq_bytes]
      have h : ∀ x : BitVec 8, Int.toBytes 1 x.toInt = [x.toNat.toUInt8] := by decide
      rw [h]; cases u with | ofBitVec bv => simp
  have s1 : bytes (p + 32#64) [114, 101, 99, 0] =
      (bytes (p + 32#64) [114] ⋆ bytes (p + 33#64) [101, 99, 0]) := by
    have h : bytes (p + 32#64) ([114] ++ [101, 99, 0]) =
        (bytes (p + 32#64) [114] ⋆ bytes (p + 32#64 + 1#64) [101, 99, 0]) :=
      Mem.At_append_sep [114] [101, 99, 0] (p + 32#64) (by simp)
    rwa [show p + 32#64 + 1#64 = p + 33#64 by rw [BitVec.add_assoc]; rfl] at h
  have s2 : bytes (p + 33#64) [101, 99, 0] =
      (bytes (p + 33#64) [101] ⋆ bytes (p + 34#64) [99, 0]) := by
    have h : bytes (p + 33#64) ([101] ++ [99, 0]) =
        (bytes (p + 33#64) [101] ⋆ bytes (p + 33#64 + 1#64) [99, 0]) :=
      Mem.At_append_sep [101] [99, 0] (p + 33#64) (by simp)
    rwa [show p + 33#64 + 1#64 = p + 34#64 by rw [BitVec.add_assoc]; rfl] at h
  have s3 : bytes (p + 34#64) [99, 0] =
      (bytes (p + 34#64) [99] ⋆ bytes (p + 35#64) [0]) := by
    have h : bytes (p + 34#64) ([99] ++ [0]) =
        (bytes (p + 34#64) [99] ⋆ bytes (p + 34#64 + 1#64) [0]) :=
      Mem.At_append_sep [99] [0] (p + 34#64) (by simp)
    rwa [show p + 34#64 + 1#64 = p + 35#64 by rw [BitVec.add_assoc]; rfl] at h
  rw [s1, s2, s3, hc, hc, hc, hc]; ac_rfl

public section

/-- **Compiled Value-Preserving `lk_mk_rec_name` (`sfCanonΓL1_has_v2Obs_mkRecName`,
`0` Extern Hyps!):**
discharges the EXACT Stage-1 `lk_mk_rec_name` contract (`H ⊆_heap H'` + `LiveNameIn H' rnm
(LkName.str indNm "rec".toUTF8.toList)`) directly from compiled `lk_mk_rec_name.body`! -/
theorem sfCanonΓL1_has_v2Obs_mkRecName (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) {rt : BitVec 64}
    {m : Mem 64} {H : LkHeapMap} {ext : AllocMap} {R : Bag} {indName : BitVec 64}
    {indNm : LkName} {F : Mem 64 → Prop}
    (hInv : v2HeapInv H R) (hFr : LkExtFramed ext F)
    (hNm : LiveNameIn H indName indNm) (hNmR : HeapReach H (rcSupp R) indName)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    v2Call1 (sfCanonΓL1 lkSfRtLiveMod ro) "lk_mk_rec_name" [i64, i64] i64 (rt, indName, ())
      (fun rnm m' => rnm ≠ 0#64 → ∃ H', H ⊆_heap H' ∧ v2HeapInv H' (rcAdd1 R rnm) ∧
        LiveNameIn H' rnm (LkName.str indNm "rec".toUTF8.toList) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') m := by
  let S : Spec [i64, i64] [i64] := fun (rt0, nmP0, ()) m0 Q0 _ =>
    ∃ (H0 : LkHeapMap) (ext0 : AllocMap) (R0 : Bag) (nm0 : LkName) (F0 : Mem 64 → Prop),
      v2HeapInv H0 R0 ∧ LkExtFramed ext0 F0 ∧ LiveNameIn H0 nmP0 nm0 ∧
      HeapReach H0 (rcSupp R0) nmP0 ∧ (LkTwoZoneExtInv rt0 H0 LkPersistMap.empty ext0 ⋆ F0) m0 ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        (r ≠ 0#64 → H0 ⊆_heap H' ∧ v2HeapInv H' (rcAdd1 R0 r) ∧
          LiveNameIn H' r (LkName.str nm0 "rec".toUTF8.toList) ∧
          (LkTwoZoneExtInv rt0 H' LkPersistMap.empty ext0 ⋆ F0) m') → Q0 (r, ()) m'
  have hHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_mk_rec_name" S := by
    have h1 : List.Sublist [lk_inc, lk_alloc_string] lkObj_fns :=
      (by t_kernel_rfl : lkObj_fns.filter (fun f => f.name == "lk_inc" ||
        f.name == "lk_alloc_string") = [lk_inc, lk_alloc_string]) ▸ List.filter_sublist
    have h2 : List.Sublist [lk_name_mk_str] lkNameCore_fns :=
      (by t_kernel_rfl : lkNameCore_fns.filter (·.name == "lk_name_mk_str") =
        [lk_name_mk_str]) ▸ List.filter_sublist
    have h3 : List.Sublist [lk_mk_rec_name] Env.Decl.lkDecl_fns :=
      (by t_kernel_rfl : Env.Decl.lkDecl_fns.filter (·.name == "lk_mk_rec_name") =
        [lk_mk_rec_name]) ▸ List.filter_sublist
    have hCore : List.Sublist ([lk_inc, lk_alloc_string] ++ [lk_name_mk_str])
        lkCoreFullMod.fns := by
      have ha : List.Sublist [lk_inc, lk_alloc_string] lkMpzBridgeMod.fns := by
        dsimp only [lkMpzBridgeMod]
        exact (h1.trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)
      have hb : List.Sublist ([lk_inc, lk_alloc_string] ++ [lk_name_mk_str]) lkNameMod.fns :=
        ha.append h2
      dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
      exact hb.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        (List.sublist_append_left _ _)))))))
    have hRt : List.Sublist (([lk_inc, lk_alloc_string] ++ [lk_name_mk_str]) ++ [lk_mk_rec_name])
        lkSfRtCoreEnv_fns := by
      dsimp only [lkSfRtCoreEnv_fns]
      exact (hCore.append h3).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        (List.sublist_append_left _ _))))))))))))
    refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_inc, lk_alloc_string, lk_name_mk_str])
      (f := lk_mk_rec_name) hRt (by t_kernel_rfl) lk_mk_rec_name_wf (by t_kernel_rfl)
      (by t_kernel_rfl) (fun _ _ _ _ _ h => h) fun ⟨rt0, nmP0, ⟨⟩⟩ m0 Q0 hs => ?_
    rcases hs with ⟨H0, ext0, R0, nm0, F0, hInv0, hFr0, hnm0, hnmR0, hm0, hQ0⟩
    obtain ⟨regs, live, rm, Rm, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm0
    dsimp [lk_mk_rec_name]; unfold Func.wp lk_mk_rec_name_body
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_alloc_string_region ro hnd
    dsimp only [vals, Arg.val, lkAllocStringRegionSpec]; rw [ite_eq_right (by decide)]
    refine ⟨regs, live, rm, Rm, hmU, fun s m1 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
        ⟨regs1, cap1, hgeom, hs0, hsAl, hsNs, h36, hcapEq, _, hsNone, hm1⟩
    · have hq := hQ0 0#64 H0 m1 (fun h => absurd rfl h)
      clear hIns hKeep hQ0; sym => fsteps
    · change 36 ≤ cap1 at h36; change cap1 = allocCap 36 at hcapEq
      have hcapLt : cap1 ≤ 2 ^ 64 := by rw [hcapEq]; decide
      change (MultiHeapInv rt0 regs1 (AllocMap.insert live s cap1) ⋆
        lkRtMetaMem rt0 { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
        cell64 (s + 8#64) 4#64 ⋆ cell64 (s + 16#64) 4#64 ⋆ cell64 (s + 24#64) 3#64 ⋆
        region (s + 32#64) 3 ⋆ cell (t := i8) (s + 32#64 + 4#64 - 1#64) 0#8 ⋆
        region (s + 32#64 + 4#64) (cap1 - 36) ⋆ Rm) m1 at hm1
      rw [show s + 32#64 + 4#64 - 1#64 = s + 35#64 by bv_omega,
        show s + 32#64 + 4#64 = s + 36#64 by bv_omega] at hm1
      let FK := MultiHeapInv rt0 regs1 (AllocMap.insert live s cap1) ⋆
        lkRtMetaMem rt0 { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
        cell64 (s + 8#64) 4#64 ⋆ cell64 (s + 16#64) 4#64 ⋆ cell64 (s + 24#64) 3#64 ⋆
        region (s + 36#64) (cap1 - 36) ⋆ Rm
      obtain ⟨b0, hm1b⟩ := cc_region_split_byte (by decide) (by decide)
        (by dsimp only [FK]; framecalc using hm1 :
          (region (s + 32#64) 3 ⋆ (cell (t := i8) (s + 35#64) 0#8 ⋆ FK)) m1)
      rw [show s + 32#64 + 1#64 = s + 33#64 by bv_omega] at hm1b
      obtain ⟨b1, hm1b⟩ := cc_region_split_byte (by decide) (by decide)
        (by framecalc using hm1b :
          (region (s + 33#64) 2 ⋆ (cell (t := i8) (s + 32#64) b0 ⋆
            cell (t := i8) (s + 35#64) 0#8 ⋆ FK)) m1)
      rw [show s + 33#64 + 1#64 = s + 34#64 by bv_omega] at hm1b
      obtain ⟨b2, hm1b⟩ := cc_region_split_byte (by decide) (by decide)
        (by framecalc using hm1b :
          (region (s + 34#64) 1 ⋆ (cell (t := i8) (s + 33#64) b1 ⋆
            cell (t := i8) (s + 32#64) b0 ⋆ cell (t := i8) (s + 35#64) 0#8 ⋆ FK)) m1)
      rw [show (1 : Nat) - 1 = 0 from rfl, region_zero] at hm1b
      have hm1c : (cell (t := i8) (s + 32#64) b0 ⋆ cell (t := i8) (s + 33#64) b1 ⋆
          cell (t := i8) (s + 34#64) b2 ⋆ cell (t := i8) (s + 35#64) 0#8 ⋆ FK) m1 := by
        framecalc using hm1b
      clear hm1 hm1b
      sym => fsteps_nogrp; ftactic =>
        rename_i m2 _ _ hm2
        let eoS : LkHeapObj :=
          { hdr := lkStrHdr, cap := cap1, pay := .string 4 4 3 [114, 101, 99, 0] }
        have hwfS : eoS.pay.Wf eoS.hdr eoS.cap := by
          dsimp only [eoS, LkObjPayload.Wf, lkStrHdr, lkTagString]
          exact ⟨rfl, by decide, by decide, rfl, by omega, hcapLt⟩
        have hm2Pay : (MultiHeapInv rt0 regs1 (AllocMap.insert live s cap1) ⋆
            lkRtMetaMem rt0 { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
            LeanObjHdr.bytesRep.atPtr s eoS.hdr ⋆ eoS.pay.atPtr s cap1 ⋆ Rm) m2 := by
          dsimp only [eoS, LkObjPayload.atPtr, FK] at hm2 ⊢; rw [cc_bytes4_rec]; framecalc using hm2
        obtain ⟨hsHnone, hm2TZ⟩ := hIns s cap1 regs1 m2 eoS.hdr eoS.pay hgeom hs0 hsAl hsNs
          (by dsimp only [eoS, lkStrHdr]; decide) hsNone hwfS rfl hm2Pay
        have ⟨hle1, hInv1⟩ := v2HeapInv_insert_fresh_steal (eo := eoS) (R := R0) (cs := [])
          (by simpa [rcAddList] using hInv0) hs0 hsNs hsHnone rfl rfl
          (fun _ _ _ _ _ h => by cases h) (fun _ _ hp => by cases hp) (fun _ h => by cases h)
          (fun e he => by
            cases e with
            | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
              rcases he with ⟨_, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
              · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
              · cases hpe
            | const _ _ | app _ _ | mdata _ _ =>
              rcases he with ⟨_, _, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
              · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
              · cases hpe
            | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
              rcases he with ⟨_, _, _, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
              · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
              · cases hpe
            | letE _ _ _ _ _ =>
              rcases he with ⟨_, _, _, _, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
              · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
              · cases hpe)
        have hRecBytes : "rec".toUTF8.toList = [114, 101, 99] := by
          rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
        have hsStr : LiveStrIn (LkHeapMap.insert H0 s eoS) s "rec".toUTF8.toList := by
          rw [hRecBytes]
          exact ⟨hs0, hsNs, by decide, Or.inl ⟨eoS, 4, 4, 3, lkHeapMap_insert_self H0 s eoS,
            by dsimp only [eoS, lkStrHdr]; decide, rfl, rfl⟩⟩
        have hnm1 : LiveNameIn (LkHeapMap.insert H0 s eoS) nmP0 nm0 := liveNameIn_mono hle1 hnm0
        have hnmR1 : HeapReach (LkHeapMap.insert H0 s eoS) (rcSupp (rcAdd1 R0 s)) nmP0 :=
          heapReach_mono_le_sub hle1 nmP0
            (heapReach_mono_roots (fun q hq => by simp only [rcSupp, rcAdd1] at hq ⊢; omega) hnmR0)
        apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd
        dsimp only [vals, Arg.val]
        refine v2HeapInv_inc hInv1 (cc_liveName_liveObj hnm1) (Or.inr (Or.inr hnmR1)) hm2TZ
          fun m3 hle2 hInv2 hm3 => ?_
        have hSwap : rcAdd1 (rcAdd1 R0 s) nmP0 = rcAdd1 (rcAdd1 R0 nmP0) s := by
          funext q; unfold rcAdd1; split <;> split <;> omega
        apply wp_call_of_spec; apply UnivArenaDriverWpBase.sfCanonΓL1_has_name_mk_str_ext ro hnd
        dsimp only [vals, Arg.val]
        refine v2HeapInv_name_mk_str_step hFr0 (hSwap ▸ hInv2) (liveNameIn_mono hle2 hnm1)
          (liveStrIn_mono hle2 hsStr) hm3 fun r H3 m4 hres3 => ?_
        rcases hres3 with ⟨rfl, _, _, _⟩ | ⟨hr0, hle3, _, hInv3, hrNm, hm4⟩
        · exact hQ0 0#64 H3 m4 (fun h => absurd rfl h)
        · exact hQ0 r H3 m4 (fun _ => ⟨(hle1.trans hle2).trans hle3, hInv3, hrNm, hm4⟩)
  exact ⟨fun r m' => r.1 ≠ 0#64 → ∃ H', H ⊆_heap H' ∧ v2HeapInv H' (rcAdd1 R r.1) ∧
    LiveNameIn H' r.1 (LkName.str indNm "rec".toUTF8.toList) ∧
    (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m',
    hHas (rt, indName, ()) m _ _ ⟨H, ext, R, indNm, F, hInv, hFr, hNm, hNmR, hm,
      fun r H' m' hr hne => ⟨H', hr hne⟩⟩,
    fun _ _ h => h⟩

/-- **Compiled Value-Tracking `lk_v2_ind_mk_app_n` (`v2Obs_mkAppNVal_of_canon`,
`0` Extern Hyps!):**
discharges Pass-5's `v2ObsMkAppNValSpec` (`LiveExprIn H' r (v2Obs_lkMkAppN fnE argEs)`)
directly from compiled `lk_v2_ind_mk_app_n.body` inside `sfV2IndCanonPreEnv`! -/
theorem v2Obs_mkAppNVal_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hx0 : EnvXFree (sfV2IndL1L2Base ro) := sfV2IndL1L2Base_xFree ro
  let pAppN := lkSfV2SyncSrc_fns ++ [lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
    lk_v2_ind_check_no_mvar_fvar]
  let sufAppN := [lk_v2_ind_has_occ, lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check,
    lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for,
    lk_v2_ind_is_valid_app, lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg] ++
    lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSp : sfV2IndPreFns = pAppN ++ lk_v2_ind_mk_app_n :: sufAppN := rfl
  have hnd31 : (sfV2IndPreFns.map Fn.name).Nodup := by
    have hndAll := lkSfV2SimpleInd_names_nodup
    rw [sfV2Ind_split32_eq, List.map_append, List.nodup_append] at hndAll; exact hndAll.1
  have hnp : lk_v2_ind_mk_app_n.name ∉ sufAppN.map Fn.name := by
    rw [hSp, List.map_append, List.map_cons, List.nodup_append] at hnd31
    exact (List.nodup_cons.mp hnd31.2.1).1
  have hMkAppL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_mk_app" lkExprMkAppExtSpec := by
    intro xs m Q X hs
    have hSig : (sfTcReachL1Fns.map Fn.sig).contains
        ("lk_expr_mk_app", [i64, i64, i64], [i64]) = true := by t_kernel_rfl
    obtain ⟨f, hf, hEq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hSig)
    cases f with
    | mk fn fa fr fb =>
      dsimp only [Fn.sig] at hEq
      rcases Prod.mk.inj hEq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      have hndEx : ((sfLowerExtraSpecs sfBotCodeSpec).map SpecEntry.name).Nodup := by
        have h : (sfLowerExtraSpecs sfBotCodeSpec).map SpecEntry.name =
            [ "lk_drop_children", "lk_dec", "lk_lit_mk_nat", "lk_expr_mk_lit", "lk_name_mk_str"
            , "lk_expr_mk_const", "lk_expr_mk_app", "lk_list_cons", "lk_mk_const_str1"
            , "lk_mk_const_str2", "lk_level_mk_succ", "lk_expr_mk_sort", "lk_nat_sub"
            , "lk_expr_instantiate_lparams", "lk_expr_eq_core", "lk_expr_eqv", "lk_hmap_insert"
            , "lk_level_check_with_vis", "lk_level_check_structural", "lk_str_lit_to_ctor"
            , "lk_expr_map_find", "lk_expr_map_insert", "lk_expr_pset_contains_ordered"
            , "lk_expr_pset_contains", "lk_expr_pset_insert", "lk_lit_type", "lk_is_str_oflist_app"
            , "lk_lctx_find_decl", "lk_lctx_find_decl_fvar", "lk_lctx_is_let_fvar"
            , "lk_lctx_get_let_value", "lk_lctx_whnf_fvar", "lk_sf_env_is_quot_init"
            , "lk_sf_env_find_local", "lk_env_find_rt", "lk_tc_check_level", "lk_tc_is_nat_succ"
            , "lk_tc_is_delta", "lk_apply_rev_args", "lk_tc_unfold_definition_core"
            , "lk_tc_unfold_definition", "lk_sf_tc_unfold_app_spine", "lk_cpp0_try_reduce_accel"
            , "lk_cpp0_try_reduce_accel_gated", "lk_tc_accel_dispatch"
            , "lk_sf_tc_unfold_definition" ] := rfl
        rw [h]; decide
      exact sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro
        (fun _ _ _ _ _ _ _ _ _ h => False.elim h) hf
        (sfMpzBoundLe_lift_asm (fun xs' m' Q' X' hs' =>
          Or.inl (Or.inl (Or.inr (Env.Sat.has_of_noExit_false
            (e := { name := "lk_expr_mk_app", as := [i64, i64, i64], rs := [i64],
                    spec := lkExprMkAppExtSpec })
            (Env.Sat.ofTable_self hndEx)
            (by
              dsimp only [sfLowerExtraSpecs]
              repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
            rfl xs' m' Q' X' hs')))) xs m Q X hs)
  have hBase : (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)).Has
      "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec := by
    unfold sfV2IndPreEnv; rw [hSp]
    refine foldFnEnv_has_of_funcWp_split (f := lk_v2_ind_mk_app_n) hx0 hnp
      (fun xs m Q hs => ?_) (fun _ _ _ _ _ h => h)
    have hInc : (foldFnEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro) pAppN).Has "lk_inc" lkIncSpec := by
      intro a b c d e; rw [foldFnEnv_eq_of_not_mem (by decide)]
      exact hx0 _ _ _ _ _ _ _ _ (cc_l1_to_base (sfCanonΓL1_has_inc ro hnd) a b c d e)
    have hMkApp : (foldFnEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro) pAppN).Has
        "lk_expr_mk_app" lkExprMkAppExtSpec := by
      intro a b c d e; rw [foldFnEnv_eq_of_not_mem (by decide)]
      exact hx0 _ _ _ _ _ _ _ _ (cc_l1_to_base hMkAppL1 a b c d e)
    dsimp [lk_v2_ind_mk_app_n]; unfold Func.wp lk_v2_ind_mk_app_n_body
    rcases xs with ⟨rt, fn0, n, args, ⟨⟩⟩
    rcases hs with ⟨H0, ext, R, argPtrs, fnE0, argEs, F, hfn0Ne, hle, hArgELen, hfit, hfn0, hargs0,
      hinv0, hFr, hm0, hQ⟩
    have hinv0' : v2HeapInv H0 (rcAdd1 R fn0) := by
      have hEq : rcAdd1 R fn0 = bagAdd (v2BagOfOptPtr fn0) R := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hfn0Ne, bagSingle]
        split <;> omega
      exact hEq ▸ hinv0
    let inv : (BitVec 64 × BitVec 64 × LkHeapMap) → Mem 64 → Prop :=
      fun ⟨acc, i, HI⟩ mI =>
        i.toNat ≤ n.toNat ∧ acc ≠ 0#64 ∧ H0 ⊆_heap HI ∧
        v2HeapInv HI (rcAdd1 R acc) ∧ LiveExprIn HI acc (v2Obs_lkMkAppN fnE0 (argEs.take i.toNat)) ∧
        (LkTwoZoneExtInv rt HI LkPersistMap.empty ext ⋆ array64 args argPtrs ⋆ F) mI
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkHeapMap)
      (fun s => (s.1, s.2.1, ())) (fun s => n.toNat - s.2.1.toNat) (fun _ => True) inv emp
      (fun _L hL => hL (fn0, 0#64, H0) m trivial (by
        rw [sep_emp]; exact ⟨Nat.zero_le _, hfn0Ne, LkHeapLe.refl H0, hinv0',
          by simpa [v2Obs_lkMkAppN] using hfn0, hm0⟩))
      fun _L ⟨acc, i, HI⟩ mI _ hmI ih => ?_
    rw [sep_emp] at hmI; rcases hmI with ⟨hiLe, haccNe, hsubI, hinvI, haccLive, hmI⟩
    dsimp only [Blocks.get]
    by_cases hilt : i.toNat < n.toNat
    · have hult : i.ult n = true := by simpa [BitVec.ult] using hilt
      have hiLen : i.toNat < argPtrs.length := by omega
      have hiA : i.toNat < argEs.length := by omega
      have hsp := array64_split_idx (a := args) (xs := argPtrs) (i := i.toNat) hiLen hfit
        (R := LkTwoZoneExtInv rt HI LkPersistMap.empty ext ⋆ F) (by fperm hmI)
      rw [show BitVec.ofNat 64 i.toNat = i from by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hsp
      let a := argPtrs[i.toNat]'hiLen
      obtain ⟨mCell, mRest, huC, hdC, hmCell, _⟩ := sep_iff.mp hsp
      have hmLoad : (cell64 (args + i * 8#64) a ⋆ Eq mRest) mI :=
        sep_iff.mpr ⟨mCell, mRest, huC, hdC, hmCell, rfl⟩
      obtain ⟨haE0, haR0⟩ := hargs0 i.toNat hilt hiLen hiA
      have haEI : LiveExprIn HI a (argEs[i.toNat]'hiA) := liveExprIn_mono hsubI haE0
      have haRI : HeapReach HI (rcSupp R) a := heapReach_mono_le_sub hsubI a haR0
      have haRI1 : HeapReach HI (rcSupp (rcAdd1 R acc)) a :=
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, rcAdd1] at hq ⊢; omega) haRI
      have haLive : LkLiveObjAtH HI a := by
        cases hAE : argEs[i.toNat]'hiA with
        | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
          rw [hAE] at haEI; rcases haEI with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
          · exact Or.inr (Or.inr ⟨o, ho⟩)
          · cases hp
        | const _ _ | app _ _ | mdata _ _ =>
          rw [hAE] at haEI; rcases haEI with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
          · exact Or.inr (Or.inr ⟨o, ho⟩)
          · cases hp
        | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
          rw [hAE] at haEI; rcases haEI with ⟨_, _, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
          · exact Or.inr (Or.inr ⟨o, ho⟩)
          · cases hp
        | letE _ _ _ _ _ =>
          rw [hAE] at haEI; rcases haEI with ⟨_, _, _, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
          · exact Or.inr (Or.inr ⟨o, ho⟩)
          · cases hp
      have hmI_box : Unit →
          (LkTwoZoneExtInv rt HI LkPersistMap.empty ext ⋆ array64 args argPtrs ⋆ F) mI :=
        fun () => hmI
      clear hmI hsp hmCell huC hdC
      sym => fsteps_nogrp; ftactic =>
        have hmI := hmI_box ()
        apply wp_call_of_spec; apply hInc
        refine v2HeapInv_inc hinvI haLive (Or.inr (Or.inr haRI1)) (by fperm hmI)
          fun m1 hle1 hinv1 hm1 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMkApp
          refine v2HeapInv_expr_mk_app_step hFr hinv1 (liveExprIn_mono hle1 haccLive)
            (liveExprIn_mono hle1 haEI) hm1 fun next H2 m2 hres => ?_
          rcases hres with ⟨rfl, hle2, hinv2, hm2⟩ | ⟨hnext0, hle2, _, hinv2, hnextE, hm2⟩
          · clear ih
            have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H2 :=
              lkHeapLeOn_reach_trans ((hsubI.trans hle1).anti fun _ _ => trivial) hle2
            have hBag0 : bagAdd (v2BagOfOptPtr 0#64) R = R := by
              funext q; simp [bagAdd, v2BagOfOptPtr, bagEmpty]
            have hq := hQ 0#64 H2 m2 hle02 (hBag0.symm ▸ hinv2) (fun h => absurd rfl h)
              (by fperm hm2)
            clear hQ; sym => fsteps
          · have hi1Nat : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hTakeS : v2Obs_lkMkAppN fnE0 (argEs.take (i + 1#64).toNat) =
                .app (v2Obs_lkMkAppN fnE0 (argEs.take i.toNat)) (argEs[i.toNat]'hiA) := by
              rw [hi1Nat, List.take_succ_eq_append_getElem hiA, v2Obs_lkMkAppN_append]
              rfl
            have hgo := ih (next, i + 1#64, H2) m2 (by dsimp only; rw [hi1Nat]; omega) trivial
              (by rw [sep_emp]; exact ⟨by omega, hnext0, (hsubI.trans hle1).trans hle2,
                hinv2, hTakeS.symm ▸ hnextE, by fperm hm2⟩)
            clear ih; sym => fsteps
    · have hult : i.ult n = false := by unfold BitVec.ult; exact decide_eq_false hilt
      have hiEq : i.toNat = n.toNat := by omega
      have hTakeAll : argEs.take i.toNat = argEs := by
        rw [hiEq, ← hArgELen]; exact List.take_length
      have hBagAcc : bagAdd (v2BagOfOptPtr acc) R = rcAdd1 R acc := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right haccNe, bagSingle]
        split <;> omega
      have hq := hQ acc HI mI (hsubI.to_on.anti fun _ _ => trivial) (hBagAcc ▸ hinvI)
        (fun _ => hTakeAll ▸ haccLive) hmI
      clear ih hQ; sym => fsteps
  exact fun xs m Q X hs =>
    sfV2IndPreEnv_l1l2_le_canon deps api hL2Sub ro hL1Le hB128 _ _ _ xs m Q X (hBase xs m Q X hs)

end

#assert_std3 v2Obs_envTableAligned_iff_mem
#assert_std3 sfCanonΓL1_has_v2Obs_envAddConst_aligned
#assert_std3 sfCanonΓL1_has_v2Obs_envErase_aligned
#assert_std3 v2Obs_stage4Callees_of_canon
#assert_std3 sfCanonΓL1_has_v2Obs_mkRecName
#assert_std3 v2Obs_mkAppNVal_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseEnv
