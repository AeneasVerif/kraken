/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndLast2Lctx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Fresh
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Fresh
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Wiring — Compiled C0 Discharges for the Final 2 Fixed Inductive Specs
(`SingleFile/UnivV2CapstoneWireIndLast2`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Compiled `sfCanonΓL1` Lift of `lk_lctx_mk_cdecl_fresh` (`lkLctxMkCdeclFreshExtSpec`):**
   lifts real compiled `lk_name_num_hash_part`, `lk_name_mk_num`, `lk_expr_mk_fvar`,
   `lk_ngen_next`, `lk_ldecl_mk_cdecl`, `lk_lctx_mk_cdecl`, and `lk_lctx_mk_cdecl_fresh`
   directly into `sfCanonΓL1 lkSfRtLiveMod ro` (`XPost := False`, `0` leaks!).
2. **Compiled `sfCanonΓL1` Discharge for Fixed `v2LctxMkCdeclFreshSpec`
   (`v2_lctxMkCdeclFresh_of_ext` & `v2_lctxMkCdeclFresh_of_compiled`):**
   with the strict precondition `ngIdx.toNat < 0xFFFFFFFF` (ruling out `UINT_MAX` wrap),
   discharges `v2LctxMkCdeclFreshSpec` directly from `sfCanonΓL1 lkSfRtLiveMod ro` over
   `v2HeapInv` + `LkTwoZoneExtInv`.
3. **Compiled `sfCanonΓL1` Discharge for Fixed `v2EnvAddConstSpec`
   (`v2_envAddConst_of_local` & `v2_envAddConst_of_compiled`):**
   with the exact `v2EnvExtSplit ext envRaw envData F` precondition (ruling out exotic frames
   referencing a freed pre-rehash backing buffer), discharges `v2EnvAddConstSpec` directly from
   `sfCanonΓL1_has_env_add_const_local` in `sfCanonΓL1 lkSfRtLiveMod ro` over `v2HeapInv` +
   `LkTwoZoneExtInv` (avoiding `lkDecodeModel.inv`'s `mpAlloc < 2^31` mismatch!).
4. **`62 / 86` `v2SimpleIndL12ExternsOk` Composition (`v2SimpleIndL12ExternsOk_wired_last2` &
   `lk_sf_v2_ad_add_inductive_wired_last2_total_safe`):**
   composes BOTH compiled discharges on top of `v2SimpleIndL12ExternsOk_wired_fin3` so all
   `86 / 86` obligations have ZERO remaining refutable specs!
5. **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` raw & `Meta.whnf`) Witness
   (`v2_ind_last2_compiled_zero_hyp`):**
   constructs concrete finite `Mem 64` heaps inhabiting BOTH fixed specs and executes BOTH real
   compiled C0 bodies inside `sfCanonΓL1 lkSfRtLiveMod witQuotRo`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndLast2

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsData Core.ProofsTwoZone
open Core.ProofsNameLevel Core.ProofsNameLevelCtors Core.ProofsExprCtors Core.ExprEq
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.ProofsUpstreamBase
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineWpState
open TypeChecker.EngineWpFullCic
open Kernel Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivAddDeclCoreWpTable UnivAddDeclOwned
open UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeWitnessBase
open UnivLeafQuotSafeWitness (witQuotRo lkSfRtLiveMod_fns_nodup)
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkDecExtCoreSpec_mono lkTwoZoneExt_to_liveHeapInv
  lkTwoZoneExt_unpack_mh)
open UnivTcWhnfDeepWpBase (LkHeapNoDanglingH LkLiveObjAtH lkInDeg rcAdd1 rcSupp
  heapReach_mono_root)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe liveLctxChainMemSafe_mono_on
  liveLctxEntryMemSafe_mono_on)
open UnivAlgExprWpBase (rcAddList)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeL1
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeAddIndBase UnivV2SimpleIndSafeTop
open UnivV2CapstoneWireInd UnivV2CapstoneWireIndFin3 UnivV2CapstoneWireIndLast2Lctx
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneWireIndLast2 leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1

/-! ## 0. Private Spine & Heap Helpers -/

private theorem l2_twoZoneExt_obj_sep {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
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

private theorem l2_array64_upCell64_at :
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
    have h1 := l2_array64_upCell64_at (base + 8#64) xs (cell64 base x ⋆ R) m
      (by fperm hm) i (Nat.lt_of_succ_lt_succ hi)
    have hadd : base + 8#64 + BitVec.ofNat 64 (i * 8) =
        base + BitVec.ofNat 64 ((i + 1) * 8) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [show (i + 1) * 8 = 8 + i * 8 by omega, Nat.add_mod_mod]
    rw [hadd] at h1; exact h1

private theorem l2_bytes_u64_at24 (p h : BitVec 64) :
    bytes (p + BitVec.ofNat 64 (8 + 2 * 8)) (scalarToBytes i64 h) = cell64 (p + 24#64) h := rfl

private theorem l2_liveStr_to_strMemAt {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Mem 64 → Prop} {m : Mem 64} {bs : List UInt8}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R) m) (hs : LiveStrIn H p bs) :
    lkStringMemAt p bs m := by
  rcases hs with ⟨_, _, hfit, ⟨o, sz, arrCap, ulen, ho, _, hpay, hsz⟩ | ⟨_, _, _, _, hp, _⟩⟩
  · obtain ⟨F, hF⟩ := l2_twoZoneExt_obj_sep hm ho
    dsimp only [LkHeapObj.atPtr] at hF; rw [hpay, hsz] at hF
    dsimp only [LkObjPayload.atPtr] at hF
    have hsp : bytes (p + 32#64) (bs ++ [0]) =
        (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0]) := by
      unfold bytes; exact Mem.At_append_sep bs [0] (p + 32#64) (by simp; omega)
    rw [hsp] at hF
    exact ⟨hfit, _, by fperm hF⟩
  · cases hp

private theorem l2_liveNat_to_upNatAt {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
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
    obtain ⟨F, hF⟩ := l2_twoZoneExt_obj_sep hm ho
    dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF
    dsimp only [LkObjPayload.atPtr] at hF; rw [ite_eq_right hdNe] at hF
    have hmpSEq : mpS = BitVec.ofNat 32 limbs.length := by
      apply BitVec.eq_of_toNat_eq
      rw [hszEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hmpSEq] at hF
    refine ⟨hwf.1, hwf.2, limbs, mpD, hpos, Nat.lt_trans hlt (by decide), htop, hval,
      ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
      l2_array64_upCell64_at mpD limbs _ m (by fperm hF)⟩
  · cases hp

private theorem l2_liveName_to_upNameAt {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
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
    · obtain ⟨F, hF⟩ := l2_twoZoneExt_obj_sep hm ho
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [pp, sp].length = 2 from rfl, l2_bytes_u64_at24] at hF
      have htag8 : o.hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
      exact ⟨hpNe, hpNs, ⟨o.hdr, htag8, _, by fperm hF⟩, pp, sp,
        ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
        l2_liveName_to_upNameAt hInv hm hppR hpre, l2_liveStr_to_strMemAt hm hs⟩
    · cases hp0
  | p, .num pre n, hpR, ⟨pp, np, hc, hpre, hn⟩ => by
    have hppR : HeapReach H (rcSupp R_bag) pp :=
      TwoZoneReach.step hpR (Or.inl ⟨2, [pp, np], scalarToBytes i64 (LkName.num pre n).hash,
        hc, List.mem_cons_self⟩)
    have hnpR : HeapReach H (rcSupp R_bag) np :=
      TwoZoneReach.step hpR (Or.inl ⟨2, [pp, np], scalarToBytes i64 (LkName.num pre n).hash,
        hc, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    rcases hc with ⟨hpNe, hpNs, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := l2_twoZoneExt_obj_sep hm ho
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [pp, np].length = 2 from rfl, l2_bytes_u64_at24] at hF
      have htag8 : o.hdr.tag = 2#8 := BitVec.eq_of_toNat_eq htag
      exact ⟨hpNe, hpNs, ⟨o.hdr, htag8, _, by fperm hF⟩, pp, np,
        ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
        l2_liveName_to_upNameAt hInv hm hppR hpre, l2_liveNat_to_upNatAt hInv hnpR hm hn⟩
    · cases hp0

private theorem l2_liveName_liveObj {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp


private theorem l2_liveCInfo_liveObj {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) : LkLiveObjAtH H p := by
  cases ci with
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _
  | ctorInfo _ | recInfo _ =>
    rcases h with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp


private theorem l2_bagOfEnvSlots_pos {ss : List LkEnvSlot} {s : LkEnvSlot}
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


/-! ## 3. Compiled Discharge for Fixed `v2EnvAddConstSpec` (`v2EnvExtSplit`) -/

private theorem l2_env_rehash_esDisj {rt envRaw : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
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

private theorem l2_env_rehash_step {rt envRaw newCap : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {d : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]}
    (hEnv : sfSafeEnvInv (H, ext) envRaw d)
    (hAr : v2EnvRecArityOk (H, ext) d)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m)
    (hOom : ∀ m1, (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m1 →
      Q (0#64, ()) m1)
    (hOk : ∀ (ext' : AllocMap) (d' : LkDecodeEnvData) (m' : Mem 64),
      d'.es ≠ 0#64 → d'.bag = d.bag →
      (∀ s ∈ d'.slots, (s.state &&& 3#64) = 1#64 → s ∈ d.slots) →
      (∀ q c, (q = envRaw ∨ ∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) →
      (∀ q c, ext' q = some c → (d'.es ≠ 0#64 ∧ q = d'.es) ∨
        ((d.es ≠ 0#64 → q ≠ d.es) ∧ ext q = some c)) →
      sfSafeEnvInv (H, ext') envRaw d' → v2EnvRecArityOk (H, ext') d' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext' ⋆ d'.mem (H, ext') envRaw ⋆ F) m' →
      Q (1#64, ()) m') :
    lkEnvRehashSpec (rt, envRaw, newCap, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨mI, mRest, hu0, hd0, hTZ0, hEF⟩ := sep_iff.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) envRaw ⋆ F)) m)
  obtain ⟨mE, mF, hu1, hd1, hEm, hFm⟩ := sep_iff.mp hEF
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
      · rw [ite_eq_right hes] at hEm
        rw [(hEnv.2.2 hes).2.2.2.2.2.1] at hEm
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
        (∀ q, (q = envRaw ∨ ∀ mF0, F mF0 → q ∈ mF0) → d.es ≠ 0#64 → q ≠ d.es) := by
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
          refine sep_disjoint_mem_ne hsep hEsMem fun _ hQ0 => by
            rcases hq with rfl | hq
            · unfold lkEnvFullMem lkEnvStructMem at hQ0
              exact sep_mem_of_left (by fperm hQ0 : (cell64 q d.es ⋆ _) _) fun _ hc =>
                region_mem_base (by decide) (cell_to_region (b := 8) hc)
            · exact sep_mem_of_left (sep_cast hQ0 (sep_comm _ _)) hq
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
      have hesDisj : d.es ≠ 0#64 → H d.es = none ∧ (0 < w.rm.delCap → d.es ≠ w.rm.delStack) ∧
          (∀ q o lc, (H q = some o ∨ LkHeapMap.empty q = some o) →
            o.pay.mpzBuf? = some (d.es, lc) → False) ∧ d.es ∉ w.addrs :=
        l2_env_rehash_esDisj w hEnv hwmem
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
      have hSubSlots : ∀ s ∈ d'.slots, (s.state &&& 3#64) = 1#64 → s ∈ d.slots := by
        intro s hs hu; dsimp only [d', finalSlots] at hs
        by_cases hes : d.es = 0#64
        · rw [ite_eq_left hes, List.mem_replicate] at hs
          rw [hs.2] at hu; exact absurd hu (by decide)
        · rw [ite_eq_right hes] at hs
          have hcnt := (hEnv.2.2 hes).2.2.2.2.2.2.2.1
          exact ((lkEnvRehashFold_props hnc0 hncPow (by omega)).2.2.2 s).mp ⟨hs, hu⟩ |>.1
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
          have hmem := hSubSlots s hs hu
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
        hAr s rv (hSubSlots s hs hu) hu hci
      have hKeepF : ∀ q c, (q = envRaw ∨ ∀ mF0, F mF0 → q ∈ mF0) → ext q = some c →
          ext' q = some c := by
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
      exact hOk ext' d' m1 hne0 hBagEq hSubSlots hKeepF hExtNew hEnv' hAr' hmTZ'

private theorem l2_env_insertSlot_step {rt envRaw nmPtr ciPtr : BitVec 64} {nm : LkName}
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
    rcases p with ⟨dst, reusedTomb⟩
    dsimp only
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
    -- 2x `lk_inc`: `nmPtr`, then `ciPtr`!
    refine v2HeapInv_inc hInv (l2_liveName_liveObj hNm) (Or.inr (Or.inr hNmR))
      (by dsimp only [Rslot] at hm0; fperm hm0) fun m1 hle01 hInv1 hm1 => ?_
    let H1 := H.incAtN nmPtr 1
    have hCi1 : LiveCInfoIn H1 ciPtr ci := liveCInfoIn_mono hle01 hCi
    have hCiR1 : HeapReach H1 (rcSupp (rcAdd1 (bagAdd d.bag R) nmPtr)) ciPtr :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, rcAdd1] at hq ⊢; omega)
        (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _)
          (hle01.to_on.anti fun _ _ => trivial) (fun _ h => TwoZoneReach.root h) _ hCiR)
    refine v2HeapInv_inc hInv1 (l2_liveCInfo_liveObj hCi1) (Or.inr (Or.inr hCiR1)) hm1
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
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
      rw [List.length_set] at hj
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
    exact hOk H2 d' m3 hle02 rfl hEnv' hAr' (hBagEq ▸ hInv2) hm3'

public section

/-- Spec reduction discharging fixed `v2EnvAddConstSpec` (`v2EnvExtSplit`) directly from
`lkSfEnvAddConstLocalSpec` (`XPost := False`, `0` leaks!). -/
theorem v2_envAddConst_of_local {xs m Q X}
    (h : v2EnvAddConstSpec xs m Q X) :
    lkSfEnvAddConstLocalSpec xs m Q X := by
  rcases xs with ⟨rt, pool, envRaw, ciPtr, ⟨⟩⟩
  rcases h with ⟨H, ext, R, ci, d, F, hrtNe, hEnv, hAr, hRecAr, hCi, hCiR, hInv, hSp, hm, hQ⟩
  dsimp only [lkSfEnvAddConstLocalSpec, lkSfEnvInsertCoreLocalSpec]
  have hmTZ : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) envRaw ⋆ F)) m := by
    fperm hm
  have hCiRFull : HeapReach H (rcSupp (bagAdd d.bag R)) ciPtr :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hCiR
  have hCiParts : ciPtr ≠ 0#64 ∧ isTaggedScalar ciPtr = false ∧
      ∃ (kind : BitVec 32) (nmPtr : BitVec 64),
        kind.toNat ≤ 7 ∧ LiveNameIn H nmPtr ci.name ∧
        HeapReach H (rcSupp (bagAdd d.bag R)) nmPtr ∧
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
          HeapReach H (rcSupp (bagAdd d.bag R)) nmPtr ∧
          (∀ Q1, Q1 (kind, ()) m → lkCinfoKindSpec (ciPtr, ()) m Q1 (fun _ _ _ _ => False)) ∧
          (∀ Q2, Q2 (nmPtr, ()) m → lkCinfoCValFieldSpec 0 (ciPtr, ()) m Q2
            (fun _ _ _ _ => False)) := by
      intro tag valP cv hciC htagLe ⟨cvP, vs, sc, hvalC, hcvR⟩
      rcases cv with ⟨nm, lps, ty⟩
      rcases hcvR with ⟨nmP, lpP, tyP, hcvC, hnmL, _, _⟩
      have hvalR : HeapReach H (rcSupp (bagAdd d.bag R)) valP :=
        TwoZoneReach.step hCiRFull (Or.inl ⟨tag, [valP], [], hciC, List.mem_cons_self⟩)
      have hcvR' : HeapReach H (rcSupp (bagAdd d.bag R)) cvP :=
        TwoZoneReach.step hvalR (Or.inl ⟨0, cvP :: vs, sc, hvalC, List.mem_cons_self⟩)
      have hnmR : HeapReach H (rcSupp (bagAdd d.bag R)) nmP :=
        TwoZoneReach.step hcvR' (Or.inl ⟨0, [nmP, lpP, tyP], [], hcvC, List.mem_cons_self⟩)
      rcases hciC with ⟨hciNe, hciNs, ⟨oCi, hoCi, htagCi, _, hpayCi⟩ | ⟨_, hp, _⟩⟩
      · rcases hvalC with ⟨_, _, ⟨oV, hoV, _, _, hpayV⟩ | ⟨_, hp, _⟩⟩
        · rcases hcvC with ⟨_, _, ⟨oCv, hoCv, _, _, hpayCv⟩ | ⟨_, hp, _⟩⟩
          · obtain ⟨F1, hF1⟩ := l2_twoZoneExt_obj_sep hmTZ hoCi
            obtain ⟨F2, hF2⟩ := l2_twoZoneExt_obj_sep hmTZ hoV
            obtain ⟨F3, hF3⟩ := l2_twoZoneExt_obj_sep hmTZ hoCv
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
      rcases qv with ⟨cv, k⟩; rcases hCi with ⟨vp, hc, cp, hvc, hcv⟩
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
      rcases rv with ⟨cv, a, np, ni, nmot, nmin, rs, k, iu⟩
      rcases hCi with ⟨vp, hc, cp, ap, npp, nip, nmp, nmip, rsp, hvc, hcv, _⟩
      exact hCiSep hc (by decide) ⟨cp, [ap, npp, nip, nmp, nmip, rsp], _, hvc, hcv⟩
  obtain ⟨hciNe, hciNs, kind, nmPtr, hkindLe, hNmL, hNmR, hKindSpec, hNmSpec⟩ := hCiParts
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨hEnv.1,
    not_or.mpr ⟨hciNe, by rw [hciNs]; decide⟩⟩⟩)]
  refine hKindSpec _ ?_
  rw [ite_eq_right (by omega : ¬ kind.toNat > 7)]
  refine hNmSpec _ ?_
  have hNmUp := l2_liveName_to_upNameAt hInv hmTZ hNmR hNmL
  rw [ite_eq_right hNmUp.ne_zero]
  have hReflNew : ∀ q c, ext q = some c → (d.es ≠ 0#64 ∧ q = d.es) ∨
      ((d.es ≠ 0#64 → q ≠ d.es) ∧ ext q = some c) := fun q c hq => by
    by_cases h1 : d.es ≠ 0#64 ∧ q = d.es
    · exact Or.inl h1
    · exact Or.inr ⟨fun hne hqe => h1 ⟨hne, hqe⟩, hq⟩
  have hAfter : (∀ s ∈ d.slots, (s.state &&& 3#64) = 1#64 → ¬ LiveNameIn H s.name ci.name) →
      lkSfEnvInsertAfterLocalSpec rt envRaw ciPtr nmPtr ci.name.hash 0#32 d.cap d.len d.tombs m Q :=
    fun hNotIn => by
      have hDoRehash : ∀ (newCap : BitVec 64),
          lkCps lkEnvRehashSpec (rt, envRaw, newCap, ()) (fun (ok, ()) m2 =>
            if ok = 0#64 then Q (1#32, ()) m2
            else lkSfEnvInsertSlotWrap envRaw ciPtr nmPtr ci.name.hash 0#32 m2 Q) m := fun newCap =>
        l2_env_rehash_step hEnv hAr hm
          (fun m1 hm1 => by
            dsimp only; rw [ite_eq_left rfl]
            exact hQ 1#32 H ext d m1 (fun _ _ _ h => ⟨_, h, rfl, rfl, rfl, rfl⟩)
              (fun _ _ _ h => h) hReflNew hEnv hAr hInv
              (v2EnvExtSplit_to_extFramed hSp) hm1)
          (fun ext1 d1 m1 hes1 hbag1 hsub1 hKeep1 hExtNew1 hEnv1 hAr1 hm1 => by
            dsimp only; rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
            dsimp only [lkSfEnvInsertSlotWrap]; rw [ite_eq_left rfl]
            have hSp1 : v2EnvExtSplit ext1 envRaw d1 F := v2EnvExtSplit_of_add hSp hExtNew1
            have hNotIn1 : ∀ s ∈ d1.slots, (s.state &&& 3#64) = 1#64 →
                ¬ LiveNameIn H s.name ci.name := fun s hs hu => hNotIn s (hsub1 s hs hu) hu
            refine l2_env_insertSlot_step hEnv1 hAr1 hRecAr hes1 hNmL (hbag1 ▸ hNmR) hCi
              (hbag1 ▸ hCiRFull) rfl hNotIn1 (hbag1 ▸ hInv) hm1
              (hQ 1#32 H ext1 d1 m1 (fun _ _ _ h => ⟨_, h, rfl, rfl, rfl, rfl⟩)
                hKeep1 hExtNew1 hEnv1 hAr1 (hbag1 ▸ hInv)
                (v2EnvExtSplit_to_extFramed hSp1) hm1)
              fun H2 d2 m2 hsub02 hes2 hEnv2 hAr2 hInv2 hm2 =>
                have hExtNew2 : ∀ q c, ext1 q = some c → (d2.es ≠ 0#64 ∧ q = d2.es) ∨
                    ((d.es ≠ 0#64 → q ≠ d.es) ∧ ext q = some c) := by
                  rw [hes2]; exact hExtNew1
                have hSp2 : v2EnvExtSplit ext1 envRaw d2 F := v2EnvExtSplit_of_add hSp hExtNew2
                hQ 0#32 H2 ext1 d2 m2 hsub02 hKeep1 hExtNew2 hEnv2 hAr2 hInv2
                  (v2EnvExtSplit_to_extFramed hSp2) hm2)
      dsimp only [lkSfEnvInsertAfterLocalSpec]
      by_cases hc0 : d.cap = 0#64
      · rw [ite_eq_left hc0]; exact hDoRehash 16#64
      · rw [ite_eq_right hc0]
        by_cases hre : (d.cap * 3#64).ult ((d.len + d.tombs + 1#64) * 4#64) = true
        · rw [ite_eq_left hre]; exact hDoRehash _
        · rw [ite_eq_right hre]
          dsimp only [lkSfEnvInsertSlotWrap]; rw [ite_eq_left rfl]
          have hesNe : d.es ≠ 0#64 := fun h => hc0 (hEnv.2.1 h).1
          exact l2_env_insertSlot_step hEnv hAr hRecAr hesNe hNmL hNmR hCi hCiRFull rfl hNotIn
            hInv hm
            (hQ 1#32 H ext d m (fun _ _ _ h => ⟨_, h, rfl, rfl, rfl, rfl⟩)
              (fun _ _ _ h => h) hReflNew hEnv hAr hInv
              (v2EnvExtSplit_to_extFramed hSp) hm)
            fun H2 d2 m2 hsub02 hes2 hEnv2 hAr2 hInv2 hm2 =>
              have hRefl2 : ∀ q c, ext q = some c → (d2.es ≠ 0#64 ∧ q = d2.es) ∨
                  ((d.es ≠ 0#64 → q ≠ d.es) ∧ ext q = some c) := by
                rw [hes2]; exact hReflNew
              have hSp2 : v2EnvExtSplit ext envRaw d2 F := v2EnvExtSplit_of_add hSp hRefl2
              hQ 0#32 H2 ext d2 m2 hsub02 (fun _ _ _ h => h) hRefl2 hEnv2 hAr2 hInv2
                (v2EnvExtSplit_to_extFramed hSp2) hm2
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by fperm hm :
    (d.mem (H, ext) envRaw ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have h0 := hEnv.2.1 hes
    have hM0 : (lkEnvFullMem envRaw 0#64 d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mRest) m := sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩
    refine ⟨ci.name, hNmUp, d.es, d.cap, d.len, d.tombs, d.qi, d.tl, d.ver, 0#64, d.upGen,
      d.slots, Eq mRest, ?_, ?_⟩
    · rw [ite_eq_right (fun h => h.2 hes), hes]; exact hM0
    · rw [ite_eq_right (fun h => h.2 hes)]
      exact hAfter fun s hs => by rw [h0.2.2.2.1] at hs; cases hs
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, hpwf, hsnd, _, _⟩ := hEnv.2.2 hes
    rw [htok] at hEm; rcases hEm with ⟨_, _, hMemE⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    have hAll : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆ Eq mRest))
        m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, rfl⟩; fperm t
    -- Build `LkEnvSlotsMeta` directly from `v2HeapInv` + `l2_liveName_to_upNameAt`!
    let kns : Nat → Option LkName := fun i =>
      if hi : i < d.slots.length then
        if hu : ((d.slots[i]'hi).state &&& 3#64) = 1#64 then
          some (Classical.choose (hsnd (d.slots[i]'hi) (List.getElem_mem hi) hu))
        else none
      else none
    have hMeta : LkEnvSlotsMeta m d.slots kns := by
      intro i hi hu
      have hspec := Classical.choose_spec (hsnd (d.slots[i]'hi) (List.getElem_mem hi) hu)
      let nm0 := Classical.choose (hsnd (d.slots[i]'hi) (List.getElem_mem hi) hu)
      obtain ⟨_, hnm0, hhash0, _, _⟩ := hspec
      have hpos : 0 < bagAdd d.bag R (d.slots[i]'hi).name := by
        have hp := (l2_bagOfEnvSlots_pos (List.getElem_mem hi) hu).1
        unfold bagAdd LkDecodeEnvData.bag; omega
      have hUp0 := l2_liveName_to_upNameAt hInv hmTZ (TwoZoneReach.root hpos) hnm0
      refine ⟨nm0, by simp [kns, hi, hu, nm0], hUp0.ne_zero, hUp0⟩
    have hknsLive : ∀ i (hi : i < d.slots.length), ((d.slots[i]'hi).state &&& 3#64) = 1#64 →
        ∀ nm0, kns i = some nm0 → LiveNameIn H (d.slots[i]'hi).name nm0 := by
      intro i hi hu nm0 hkn
      simp only [kns, hi, ↓reduceDIte, hu, Option.some.injEq] at hkn; subst hkn
      exact (Classical.choose_spec (hsnd (d.slots[i]'hi) (List.getElem_mem hi) hu)).choose_spec.1
    refine ⟨ci.name, hNmUp, d.es, d.cap, d.len, d.tombs, d.qi, d.tl, d.ver, 0#64, d.upGen,
      d.slots, lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆
        Eq mRest, ?_, ?_⟩
    · rw [ite_eq_left ⟨hcapNe, hes⟩]; exact hAll
    · rw [ite_eq_left ⟨hcapNe, hes⟩]
      refine ⟨kns, hpow, hclt, hsl, hMeta, ?_⟩
      cases hfs : lkEnvFindSlot d.slots kns ci.name.hash ci.name (d.cap - 1#64)
          (ci.name.hash &&& (d.cap - 1#64)) d.cap.toNat with
      | some j =>
        dsimp only; rw [ite_eq_left rfl]
        exact hQ 2#32 H ext d m (fun _ _ _ h => ⟨_, h, rfl, rfl, rfl, rfl⟩)
          (fun _ _ _ h => h) hReflNew hEnv hAr hInv
          (v2EnvExtSplit_to_extFramed hSp) hm
      | none =>
        dsimp only
        refine hAfter (lkEnvFindSlot_none_not_in hcapNe hpow hsl hpwf
          (fun s hs hu => let ⟨nm0, _, hn0, hh0, _, _⟩ := hsnd s hs hu; ⟨nm0, hn0, hh0⟩)
          (fun i hi hu =>
            let ⟨nm0, hk0, _, _⟩ := hMeta i hi hu
            ⟨nm0, hk0, hknsLive i hi hu nm0 hk0⟩) hInv.1.1 hfs)

/-- Discharges fixed `v2EnvAddConstSpec` (`v2EnvExtSplit`) directly on compiled
`lk_env_add_const.body` inside `sfCanonΓL1 lkSfRtLiveMod ro` (`XPost := False`, `0` leaks!). -/
theorem v2_envAddConst_of_compiled (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_add_const" v2EnvAddConstSpec :=
  fun _ _ _ _ hs => sfCanonΓL1_has_env_add_const_local ro hnd _ _ _ _ (v2_envAddConst_of_local hs)

/-! ## 4. `62 / 86` `v2SimpleIndL12ExternsOk` Composition (`0` Refutable Specs!) -/

/-- **Wired `62 / 86` `v2SimpleIndL12ExternsOk` Discharge (`v2SimpleIndL12ExternsOk_wired_last2`):**
discharges BOTH final fixed specs (`lk_lctx_mk_cdecl_fresh` & `lk_env_add_const`) directly from
`sfCanonΓL1 lkSfRtLiveMod ro` on top of `v2SimpleIndL12ExternsOk_wired_fin3`, leaving ZERO
refutable specs across all `86 / 86` obligations! -/
theorem v2SimpleIndL12ExternsOk_wired_last2
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    (hAppAft : Γ₀.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hAppIdx : Γ₀.Has "lk_name_append_index_after" v2NameAppendIdxAfterSpec)
    (hRepPfx : Γ₀.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkRecNm : Γ₀.Has "lk_mk_rec_name" v2MkRecNameSpec)
    (hLvlMkP : Γ₀.Has "lk_level_mk_param" v2LevelMkParamSpec)
    (hLp2Lvl : Γ₀.Has "lk_level_lparams_to_levels" v2LparamsToLevelsSpec)
    (hChkStr : Γ₀.Has "lk_expr_check_structural" v2ExprCheckStructSpec)
    (hInfImp : Γ₀.Has "lk_expr_infer_implicit" v2ExprInferImplicitSpec)
    (hMkPi : Γ₀.Has "lk_lctx_mk_pi" v2LctxMkBindSpec)
    (hMkLam : Γ₀.Has "lk_lctx_mk_lambda" v2LctxMkBindSpec)
    (hNgInit : Γ₀.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec)
    (hCvalMk : Γ₀.Has "lk_cval_mk" v2CvalMkSpec)
    (hAxMk : Γ₀.Has "lk_ax_val_mk" v2AxValMkSpec)
    (hIndMk : Γ₀.Has "lk_induct_val_mk" v2InductValMkSpec)
    (hCtorMk : Γ₀.Has "lk_ctor_val_mk" v2CtorValMkSpec)
    (hRuleMk : Γ₀.Has "lk_rec_rule_mk" v2RecRuleMkSpec)
    (hRecMk : Γ₀.Has "lk_rec_val_mk" v2RecValMkSpec)
    (hCiAx : Γ₀.Has "lk_cinfo_mk_ax"
      (v2CinfoMkSpec (fun H v p => LkAxiomVal.Realizes H LkPersistMap.empty v p)
        LkConstInfo.axInfo))
    (hCiInd : Γ₀.Has "lk_cinfo_mk_induct"
      (v2CinfoMkSpec (fun H iv p => LkInductiveVal.Realizes H LkPersistMap.empty iv p)
        LkConstInfo.inductInfo))
    (hCiCtor : Γ₀.Has "lk_cinfo_mk_ctor"
      (v2CinfoMkSpec (fun H cv p => LkConstructorVal.Realizes H LkPersistMap.empty cv p)
        LkConstInfo.ctorInfo))
    (hCiRec : Γ₀.Has "lk_cinfo_mk_rec"
      (v2CinfoMkSpec (fun H rv p => LkRecursorVal.Realizes H LkPersistMap.empty rv p)
        LkConstInfo.recInfo))
    (hEnvEr : Γ₀.Has "lk_env_erase" v2EnvEraseSpec)
    (hEnvCln : Γ₀.Has "lk_env_update_clean_induct_block" v2EnvCleanInductBlkSpec)
    (hTcClrC : (semL2 Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec) :
    v2SimpleIndL12ExternsOk (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀) :=
  v2SimpleIndL12ExternsOk_wired_fin3 api ro Ψ hΓ₀ hL1 hnd hB hAppAft hAppIdx hRepPfx hMkRecNm
    hLvlMkP hLp2Lvl hChkStr hInfImp
    (fun xs m Q X hs => hL1 _ _ _ xs m Q X (v2_lctxMkCdeclFresh_of_compiled ro hnd xs m Q X hs))
    hMkPi hMkLam hNgInit hCvalMk hAxMk hIndMk hCtorMk hRuleMk hRecMk
    hCiAx hCiInd hCiCtor hCiRec
    (fun xs m Q X hs => hL1 _ _ _ xs m Q X (v2_envAddConst_of_compiled ro hnd xs m Q X hs))
    hEnvEr hEnvCln hTcClrC

/-- Composes `v2SimpleIndL12ExternsOk_wired_last2` (`62 / 86` discharged, `0` refutable specs!)
into `lk_sf_v2_ad_add_inductive_total_safe`. -/
theorem lk_sf_v2_ad_add_inductive_wired_last2_total_safe
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env} (rt pool : BitVec 64)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    (hAppAft : Γ₀.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hAppIdx : Γ₀.Has "lk_name_append_index_after" v2NameAppendIdxAfterSpec)
    (hRepPfx : Γ₀.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkRecNm : Γ₀.Has "lk_mk_rec_name" v2MkRecNameSpec)
    (hLvlMkP : Γ₀.Has "lk_level_mk_param" v2LevelMkParamSpec)
    (hLp2Lvl : Γ₀.Has "lk_level_lparams_to_levels" v2LparamsToLevelsSpec)
    (hChkStr : Γ₀.Has "lk_expr_check_structural" v2ExprCheckStructSpec)
    (hInfImp : Γ₀.Has "lk_expr_infer_implicit" v2ExprInferImplicitSpec)
    (hMkPi : Γ₀.Has "lk_lctx_mk_pi" v2LctxMkBindSpec)
    (hMkLam : Γ₀.Has "lk_lctx_mk_lambda" v2LctxMkBindSpec)
    (hNgInit : Γ₀.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec)
    (hCvalMk : Γ₀.Has "lk_cval_mk" v2CvalMkSpec)
    (hAxMk : Γ₀.Has "lk_ax_val_mk" v2AxValMkSpec)
    (hIndMk : Γ₀.Has "lk_induct_val_mk" v2InductValMkSpec)
    (hCtorMk : Γ₀.Has "lk_ctor_val_mk" v2CtorValMkSpec)
    (hRuleMk : Γ₀.Has "lk_rec_rule_mk" v2RecRuleMkSpec)
    (hRecMk : Γ₀.Has "lk_rec_val_mk" v2RecValMkSpec)
    (hCiAx : Γ₀.Has "lk_cinfo_mk_ax"
      (v2CinfoMkSpec (fun H v p => LkAxiomVal.Realizes H LkPersistMap.empty v p)
        LkConstInfo.axInfo))
    (hCiInd : Γ₀.Has "lk_cinfo_mk_induct"
      (v2CinfoMkSpec (fun H iv p => LkInductiveVal.Realizes H LkPersistMap.empty iv p)
        LkConstInfo.inductInfo))
    (hCiCtor : Γ₀.Has "lk_cinfo_mk_ctor"
      (v2CinfoMkSpec (fun H cv p => LkConstructorVal.Realizes H LkPersistMap.empty cv p)
        LkConstInfo.ctorInfo))
    (hCiRec : Γ₀.Has "lk_cinfo_mk_rec"
      (v2CinfoMkSpec (fun H rv p => LkRecursorVal.Realizes H LkPersistMap.empty rv p)
        LkConstInfo.recInfo))
    (hEnvEr : Γ₀.Has "lk_env_erase" v2EnvEraseSpec)
    (hEnvCln : Γ₀.Has "lk_env_update_clean_induct_block" v2EnvCleanInductBlkSpec)
    (hTcClrC : (semL2 Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec) :
    (sfV2SimpleIndEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀)).Has
      "lk_sf_v2_ad_add_inductive" (lkSfV2AdAddInductiveSpec rt pool) :=
  lk_sf_v2_ad_add_inductive_total_safe api ro Ψ rt pool hΓ₀ hB
    (v2SimpleIndL12ExternsOk_wired_last2 api ro Ψ hΓ₀ hL1 hnd hB hAppAft hAppIdx hRepPfx hMkRecNm
      hLvlMkP hLp2Lvl hChkStr hInfImp hMkPi hMkLam hNgInit hCvalMk hAxMk hIndMk hCtorMk hRuleMk
      hRecMk hCiAx hCiInd hCiCtor hCiRec hEnvEr hEnvCln hTcClrC)

end

/-! ## 5. Concrete Finite-`Mem 64` Non-Vacuity Witness Builder & `0`-Hyp Theorem -/

private theorem l2_wit_heap_inv {pSort pCval pAxVal pAxDecl : BitVec 64}
    (hSort0 : pSort ≠ 0#64) (hSortNs : isTaggedScalar pSort = false)
    (hCv0 : pCval ≠ 0#64) (hCvNs : isTaggedScalar pCval = false)
    (hAv0 : pAxVal ≠ 0#64) (hAvNs : isTaggedScalar pAxVal = false)
    (hAd0 : pAxDecl ≠ 0#64) (hAdNs : isTaggedScalar pAxDecl = false)
    (hSoNeCv : pSort ≠ pCval) (hSoNeAv : pSort ≠ pAxVal) (hSoNeAd : pSort ≠ pAxDecl)
    (hCvNeAv : pCval ≠ pAxVal) (hCvNeAd : pCval ≠ pAxDecl) (hAvNeAd : pAxVal ≠ pAxDecl) :
    let sortObj : LkHeapObj :=
      ⟨⟨1#32, 24#16, 1#8, 3#8⟩, 32, .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data)⟩
    let cvalObj : LkHeapObj := ⟨⟨1#32, 32#16, 3#8, 0#8⟩, 32, .ctor [1#64, 1#64, pSort] []⟩
    let axValObj : LkHeapObj := ⟨⟨1#32, 24#16, 1#8, 0#8⟩, 32, .ctor [pCval] [0]⟩
    let axDeclObj : LkHeapObj := ⟨⟨1#32, 16#16, 1#8, 0#8⟩, 16, .ctor [pAxVal] []⟩
    let H : LkHeapMap :=
      (((LkHeapMap.empty.insert pSort sortObj).insert pCval cvalObj).insert pAxVal axValObj).insert
        pAxDecl axDeclObj
    v2HeapInv H (bagSingle pAxDecl) := by
  intro sortObj cvalObj axValObj axDeclObj H
  have hH_ad : H pAxDecl = some axDeclObj := by simp [H, LkHeapMap.insert]
  have hH_av : H pAxVal = some axValObj := by simp [H, LkHeapMap.insert, hAvNeAd]
  have hH_cv : H pCval = some cvalObj := by simp [H, LkHeapMap.insert, hCvNeAd, hCvNeAv]
  have hH_so : H pSort = some sortObj := by simp [H, LkHeapMap.insert, hSoNeAd, hSoNeAv, hSoNeCv]
  have hH_other : ∀ p, p ≠ pAxDecl → p ≠ pAxVal → p ≠ pCval → p ≠ pSort → H p = none :=
    fun p h1' h2' h3' h4' => by simp [H, LkHeapMap.insert, LkHeapMap.empty, h1', h2', h3', h4']
  have hnd4 : [pAxDecl, pAxVal, pCval, pSort].Nodup := by
    simp [hAvNeAd.symm, hCvNeAd.symm, hSoNeAd.symm, hCvNeAv.symm, hSoNeAv.symm, hSoNeCv.symm]
  have h1NeAd : (1#64 : BitVec 64) ≠ pAxDecl := fun h => by rw [← h] at hAdNs; cases hAdNs
  have h1NeAv : (1#64 : BitVec 64) ≠ pAxVal := fun h => by rw [← h] at hAvNs; cases hAvNs
  have h1NeCv : (1#64 : BitVec 64) ≠ pCval := fun h => by rw [← h] at hCvNs; cases hCvNs
  have h1NeSo : (1#64 : BitVec 64) ≠ pSort := fun h => by rw [← h] at hSortNs; cases hSortNs
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p o hp
    by_cases h1' : p = pAxDecl; · subst h1'; exact ⟨hAd0, hAdNs⟩
    by_cases h2' : p = pAxVal; · subst h2'; exact ⟨hAv0, hAvNs⟩
    by_cases h3' : p = pCval; · subst h3'; exact ⟨hCv0, hCvNs⟩
    by_cases h4' : p = pSort; · subst h4'; exact ⟨hSort0, hSortNs⟩
    rw [hH_other p h1' h2' h3' h4'] at hp; cases hp
  · intro p o hp c hc
    by_cases h1' : p = pAxDecl
    · subst h1'; rw [hH_ad, Option.some.injEq] at hp; subst hp
      simp only [axDeclObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; exact Or.inr (Or.inr ⟨axValObj, hH_av⟩)
    by_cases h2' : p = pAxVal
    · subst h2'; rw [hH_av, Option.some.injEq] at hp; subst hp
      simp only [axValObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; exact Or.inr (Or.inr ⟨cvalObj, hH_cv⟩)
    by_cases h3' : p = pCval
    · subst h3'; rw [hH_cv, Option.some.injEq] at hp; subst hp
      simp only [cvalObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨sortObj, hH_so⟩)
    by_cases h4' : p = pSort
    · subst h4'; rw [hH_so, Option.some.injEq] at hp; subst hp
      simp only [sortObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; exact Or.inr (Or.inl (by decide))
    rw [hH_other p h1' h2' h3' h4'] at hp; cases hp
  · intro p e he
    have hbadSc : ∀ {o0 : LkHeapObj} {tg : Nat} {os : List (BitVec 64)} {sb : List UInt8},
        H p = some o0 → (∀ os' sc', o0.pay = .ctor os' sc' → sc'.length < 8) →
        LkTwoZoneCtor H LkPersistMap.empty p tg os sb → sb.length ≥ 8 → False := by
      intro o0 tg os sb hp0 hlt hc h8
      rcases hc.2.2 with ⟨o1, ho1, _, _, hpay1⟩ | ⟨_, hpe, _⟩
      · rw [hp0, Option.some.injEq] at ho1; subst ho1; have := hlt os sb hpay1; omega
      · cases hpe
    by_cases h1' : p = pAxDecl
    · subst h1'
      have hlt : ∀ os' sc', axDeclObj.pay = .ctor os' sc' → sc'.length < 8 := by
        intro _ _ h; injection h with _ h2; subst h2; decide
      cases e with
      | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
        rcases he with ⟨_, hc, _⟩
        exact False.elim (hbadSc hH_ad hlt hc (by simp [scalarToBytes_length, Ty.bytes]; decide))
      | const _ _ | app _ _ | mdata _ _ =>
        rcases he with ⟨_, _, hc, _⟩
        exact False.elim (hbadSc hH_ad hlt hc (by simp [scalarToBytes_length, Ty.bytes]; decide))
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases he with ⟨_, _, _, hc, _⟩
        exact False.elim (hbadSc hH_ad hlt hc (by simp [scalarToBytes_length, Ty.bytes]; decide))
      | letE _ _ _ _ _ =>
        rcases he with ⟨_, _, _, _, hc, _⟩
        exact False.elim (hbadSc hH_ad hlt hc (by simp [scalarToBytes_length, Ty.bytes]; decide))
    by_cases h2' : p = pAxVal
    · subst h2'
      have hlt : ∀ os' sc', axValObj.pay = .ctor os' sc' → sc'.length < 8 := by
        intro _ _ h; injection h with _ h2; subst h2; decide
      cases e with
      | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
        rcases he with ⟨_, hc, _⟩
        exact False.elim (hbadSc hH_av hlt hc (by simp [scalarToBytes_length, Ty.bytes]; decide))
      | const _ _ | app _ _ | mdata _ _ =>
        rcases he with ⟨_, _, hc, _⟩
        exact False.elim (hbadSc hH_av hlt hc (by simp [scalarToBytes_length, Ty.bytes]; decide))
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases he with ⟨_, _, _, hc, _⟩
        exact False.elim (hbadSc hH_av hlt hc (by simp [scalarToBytes_length, Ty.bytes]; decide))
      | letE _ _ _ _ _ =>
        rcases he with ⟨_, _, _, _, hc, _⟩
        exact False.elim (hbadSc hH_av hlt hc (by simp [scalarToBytes_length, Ty.bytes]; decide))
    by_cases h3' : p = pCval
    · subst h3'
      have hlt : ∀ os' sc', cvalObj.pay = .ctor os' sc' → sc'.length < 8 := by
        intro _ _ h; injection h with _ h2; subst h2; decide
      cases e with
      | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
        rcases he with ⟨_, hc, _⟩
        exact False.elim (hbadSc hH_cv hlt hc (by simp [scalarToBytes_length, Ty.bytes]; decide))
      | const _ _ | app _ _ | mdata _ _ =>
        rcases he with ⟨_, _, hc, _⟩
        exact False.elim (hbadSc hH_cv hlt hc (by simp [scalarToBytes_length, Ty.bytes]; decide))
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases he with ⟨_, _, _, hc, _⟩
        exact False.elim (hbadSc hH_cv hlt hc (by simp [scalarToBytes_length, Ty.bytes]; decide))
      | letE _ _ _ _ _ =>
        rcases he with ⟨_, _, _, _, hc, _⟩
        exact False.elim (hbadSc hH_cv hlt hc (by simp [scalarToBytes_length, Ty.bytes]; decide))
    by_cases h4' : p = pSort
    · subst h4'
      have htg3 : ∀ {tg : Nat} {os : List (BitVec 64)} {sb : List UInt8},
          LkTwoZoneCtor H LkPersistMap.empty p tg os sb → tg = 3 := by
        intro tg os sb hc
        rcases hc.2.2 with ⟨o0, ho0, htg, _, _⟩ | ⟨_, hpe, _⟩
        · rw [hH_so, Option.some.injEq] at ho0; subst ho0; simpa [sortObj] using htg.symm
        · cases hpe
      cases e with
      | sort _ => exact ⟨by simp [lkMDataDepth], trivial⟩
      | bvar _ | fvar _ | mvar _ | lit _ => rcases he with ⟨_, hc, _⟩; have := htg3 hc; omega
      | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; have := htg3 hc; omega
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases he with ⟨_, _, _, hc, _⟩; have := htg3 hc; omega
      | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; have := htg3 hc; omega
    · exfalso
      have hneH : ∀ {tg : Nat} {os : List (BitVec 64)} {sb : List UInt8},
          LkTwoZoneCtor H LkPersistMap.empty p tg os sb → False := by
        intro tg os sb hc
        rcases hc.2.2 with ⟨o0, ho0, _⟩ | ⟨_, hpe, _⟩
        · rw [hH_other p h1' h2' h3' h4'] at ho0; cases ho0
        · cases hpe
      cases e with
      | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact hneH hc
      | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hneH hc
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases he with ⟨_, _, _, hc, _⟩; exact hneH hc
      | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact hneH hc
  · intro p o _ _ _ _ _ hp hpay
    by_cases h1' : p = pAxDecl
    · subst h1'; rw [hH_ad, Option.some.injEq] at hp; subst hp; cases hpay
    by_cases h2' : p = pAxVal
    · subst h2'; rw [hH_av, Option.some.injEq] at hp; subst hp; cases hpay
    by_cases h3' : p = pCval
    · subst h3'; rw [hH_cv, Option.some.injEq] at hp; subst hp; cases hpay
    by_cases h4' : p = pSort
    · subst h4'; rw [hH_so, Option.some.injEq] at hp; subst hp; cases hpay
    rw [hH_other p h1' h2' h3' h4'] at hp; cases hp
  · intro p o _ _ _ _ _ hp hpay
    by_cases h1' : p = pAxDecl
    · subst h1'; rw [hH_ad, Option.some.injEq] at hp; subst hp; cases hpay
    by_cases h2' : p = pAxVal
    · subst h2'; rw [hH_av, Option.some.injEq] at hp; subst hp; cases hpay
    by_cases h3' : p = pCval
    · subst h3'; rw [hH_cv, Option.some.injEq] at hp; subst hp; cases hpay
    by_cases h4' : p = pSort
    · subst h4'; rw [hH_so, Option.some.injEq] at hp; subst hp; cases hpay
    rw [hH_other p h1' h2' h3' h4'] at hp; cases hp
  · intro p o hp objs0 sc0 hpay
    by_cases h1' : p = pAxDecl
    · subst h1'; rw [hH_ad, Option.some.injEq] at hp; subst hp
      injection hpay with h1'' h2''; subst h1''; subst h2''; simp [axDeclObj]
    by_cases h2' : p = pAxVal
    · subst h2'; rw [hH_av, Option.some.injEq] at hp; subst hp
      injection hpay with h1'' h2''; subst h1''; subst h2''; simp [axValObj]
    by_cases h3' : p = pCval
    · subst h3'; rw [hH_cv, Option.some.injEq] at hp; subst hp
      injection hpay with h1'' h2''; subst h1''; subst h2''; simp [cvalObj]
    by_cases h4' : p = pSort
    · subst h4'; rw [hH_so, Option.some.injEq] at hp; subst hp
      injection hpay with h1'' h2''; subst h1''; subst h2''
      simp [sortObj, scalarToBytes_length, Ty.bytes]; decide
    rw [hH_other p h1' h2' h3' h4'] at hp; cases hp
  · refine ⟨[pAxDecl, pAxVal, pCval, pSort], hnd4, fun p => ?_, fun p o hp => ?_⟩
    · constructor
      · rintro ⟨o, ho⟩
        by_cases h1' : p = pAxDecl; · subst h1'; simp
        by_cases h2' : p = pAxVal; · subst h2'; simp
        by_cases h3' : p = pCval; · subst h3'; simp
        by_cases h4' : p = pSort; · subst h4'; simp
        rw [hH_other p h1' h2' h3' h4'] at ho; cases ho
      · intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact ⟨axDeclObj, hH_ad⟩
        · exact ⟨axValObj, hH_av⟩
        · exact ⟨cvalObj, hH_cv⟩
        · exact ⟨sortObj, hH_so⟩
    · by_cases h1' : p = pAxDecl
      · subst h1'; rw [hH_ad, Option.some.injEq] at hp; subst hp; right
        simp [lkInDeg, hH_ad, hH_av, hH_cv, hH_so, axDeclObj, axValObj, cvalObj, sortObj,
          LkObjPayload.children, bagSingle, hAvNeAd, hCvNeAd, hSoNeAd, h1NeAd]
      by_cases h2' : p = pAxVal
      · subst h2'; rw [hH_av, Option.some.injEq] at hp; subst hp; right
        simp [lkInDeg, hH_ad, hH_av, hH_cv, hH_so, axDeclObj, axValObj, cvalObj, sortObj,
          LkObjPayload.children, bagSingle, hAvNeAd, hCvNeAv, hSoNeAv, h1NeAv]
      by_cases h3' : p = pCval
      · subst h3'; rw [hH_cv, Option.some.injEq] at hp; subst hp; right
        simp [lkInDeg, hH_ad, hH_av, hH_cv, hH_so, axDeclObj, axValObj, cvalObj, sortObj,
          LkObjPayload.children, bagSingle, hCvNeAd, hCvNeAv.symm, hSoNeCv, h1NeCv]
      by_cases h4' : p = pSort
      · subst h4'; rw [hH_so, Option.some.injEq] at hp; subst hp; right
        simp [lkInDeg, hH_ad, hH_av, hH_cv, hH_so, axDeclObj, axValObj, cvalObj, sortObj,
          LkObjPayload.children, bagSingle, hSoNeAd, hSoNeAv.symm, hSoNeCv.symm, h1NeSo]
      rw [hH_other p h1' h2' h3' h4'] at hp; cases hp
  · intro p hp; unfold rcSupp bagSingle at hp
    split at hp
    · subst_vars; exact Or.inr (Or.inr ⟨axDeclObj, hH_ad⟩)
    · omega
  · intro p o _ _ _ _ _ hp hpay
    by_cases h1' : p = pAxDecl
    · subst h1'; rw [hH_ad, Option.some.injEq] at hp; subst hp; cases hpay
    by_cases h2' : p = pAxVal
    · subst h2'; rw [hH_av, Option.some.injEq] at hp; subst hp; cases hpay
    by_cases h3' : p = pCval
    · subst h3'; rw [hH_cv, Option.some.injEq] at hp; subst hp; cases hpay
    by_cases h4' : p = pSort
    · subst h4'; rw [hH_so, Option.some.injEq] at hp; subst hp; cases hpay
    rw [hH_other p h1' h2' h3' h4'] at hp; cases hp
  · intro p o _ _ _ _ _ _ hp hpay
    by_cases h1' : p = pAxDecl
    · subst h1'; rw [hH_ad, Option.some.injEq] at hp; subst hp; cases hpay
    by_cases h2' : p = pAxVal
    · subst h2'; rw [hH_av, Option.some.injEq] at hp; subst hp; cases hpay
    by_cases h3' : p = pCval
    · subst h3'; rw [hH_cv, Option.some.injEq] at hp; subst hp; cases hpay
    by_cases h4' : p = pSort
    · subst h4'; rw [hH_so, Option.some.injEq] at hp; subst hp; cases hpay
    rw [hH_other p h1' h2' h3' h4'] at hp; cases hp

private theorem l2_wit_heap :
    ∃ (pSort pAxDecl : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (F : Mem 64 → Prop)
      (m : Mem 64),
      pSort ≠ 0#64 ∧ pAxDecl ≠ 0#64 ∧
      LiveExprIn H pSort (.sort .zero) ∧
      LiveCInfoIn H pAxDecl (.axInfo ⟨⟨.anonymous, [], .sort .zero⟩, false⟩) ∧
      v2HeapInv H (bagSingle pAxDecl) ∧
      HeapReach H (rcSupp (bagSingle pAxDecl)) pSort ∧
      LkExtFramed ext (sfLocalCtxMem witStRaw 1#64 0#64 0#64 ⋆
        sfNameGenMem (witStRaw + 24#64) 1#64 0#64 ⋆ F) ∧
      v2EnvExtSplit ext witEnvRaw LkDecodeEnvData.empty
        (sfLocalCtxMem witStRaw 1#64 0#64 0#64 ⋆ sfNameGenMem (witStRaw + 24#64) 1#64 0#64 ⋆ F) ∧
      (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
       LkDecodeEnvData.empty.mem (H, ext) witEnvRaw ⋆
       sfLocalCtxMem witStRaw 1#64 0#64 0#64 ⋆
       sfNameGenMem (witStRaw + 24#64) 1#64 0#64 ⋆ F) m := by
  obtain ⟨pDs, pMut, pSort, pCval, pAxVal, pAxDecl, pSlots, regs, m0,
    hDs0, hDsAl, hDsNw, _, hMut0, _, _, _, hSort0, hSortAl, hSortNs, _,
    hCv0, hCvAl, hCvNs, _, hAv0, hAvAl, hAvNs, _, hAd0, hAdAl, hAdNs, _,
    hSl0, _, _, _, hnd7, _, _, hm0⟩ := wit_base_9reg_heap
  let sortObj : LkHeapObj :=
    ⟨⟨1#32, 24#16, 1#8, 3#8⟩, 32, .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data)⟩
  let cvalObj : LkHeapObj :=
    ⟨⟨1#32, 32#16, 3#8, 0#8⟩, 32, .ctor [1#64, 1#64, pSort] []⟩
  let axValObj : LkHeapObj :=
    ⟨⟨1#32, 24#16, 1#8, 0#8⟩, 32, .ctor [pCval] [0]⟩
  let axDeclObj : LkHeapObj :=
    ⟨⟨1#32, 16#16, 1#8, 0#8⟩, 16, .ctor [pAxVal] []⟩
  let rm : LkRtMeta := ⟨pDs, 0, 16, 4, 0, 0⟩
  let dsRest : List (BitVec 64) := List.replicate 16 0#64
  obtain ⟨mS, hmS, hregS⟩ := ctorObj_mem_bytes_w (p := pSort) (hdr := sortObj.hdr) (cap := 32)
    (objs := [1#64]) (sc := scalarToBytes i64 (LkExpr.sort .zero).data)
    (by simp [scalarToBytes_length]; decide) (by decide)
  obtain ⟨mC, hmC, hregC⟩ := ctorObj_mem_bytes_w (p := pCval) (hdr := cvalObj.hdr) (cap := 32)
    (objs := [1#64, 1#64, pSort]) (sc := []) (by simp) (by decide)
  obtain ⟨mAV, hmAV, hregAV⟩ := ctorObj_mem_bytes_w (p := pAxVal) (hdr := axValObj.hdr) (cap := 32)
    (objs := [pCval]) (sc := [0]) (by simp) (by decide)
  obtain ⟨mAD, hmAD, hregAD⟩ := ctorObj_mem_bytes_w (p := pAxDecl) (hdr := axDeclObj.hdr)
    (cap := 16) (objs := [pAxVal]) (sc := []) (by simp) (by decide)
  obtain ⟨mR, hmR, hregR⟩ := rtMeta_mem_bytes_w witRt rm
  have hDsB : ∃ mD, lkDelStackMem rm [] dsRest 128 mD ∧ region pDs 128 mD := by
    refine ⟨(bytes64 dsRest).At pDs, ?_, ⟨bytes64 dsRest, by simp [bytes64_length, dsRest], rfl⟩⟩
    unfold lkDelStackMem
    simp only [rm, dsRest, sep_emp, Nat.sub_self, region_zero, List.nil_append]
    exact array64_bytes pDs dsRest (by simp [dsRest])
  obtain ⟨mD, hmD, hregD⟩ := hDsB
  -- Build empty `lkEnvFullMem` inside `region witEnvRaw 64` (8x8 = 64 bytes):
  have hEnvB : ∃ mE, lkEnvFullMem witEnvRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 mE ∧
      region witEnvRaw 64 mE := by
    let envWords : List (BitVec 64) := [0#64, 0#64, 0#64, 0#64, 256#64, 0#64, 0#64, 0#64]
    have h64 : array64 witEnvRaw envWords ((bytes64 envWords).At witEnvRaw) :=
      array64_bytes witEnvRaw envWords (by simp [envWords])
    have hreg : region witEnvRaw 64 ((bytes64 envWords).At witEnvRaw) :=
      ⟨bytes64 envWords, by simp [bytes64_length, envWords], rfl⟩
    refine ⟨(bytes64 envWords).At witEnvRaw, ?_, hreg⟩
    unfold lkEnvFullMem lkEnvStructMem
    simp only [envWords, array64_cons, array64_nil, sep_emp] at h64
    have h32 : cell64 (witEnvRaw + 32#64) 256#64 =
        (cell (t := i32) (witEnvRaw + 32#64) 256#32 ⋆ cell (t := i32) (witEnvRaw + 36#64) 0#32) :=
      by
        have hsp := Mem.At_append_sep (scalarToBytes i32 256#32) (scalarToBytes i32 0#32)
          (witEnvRaw + 32#64) (by decide)
        have heq : scalarToBytes i64 256#64 = scalarToBytes i32 256#32 ++ scalarToBytes i32 0#32 :=
          by decide
        change bytes (witEnvRaw + 32#64) (scalarToBytes i64 256#64) =
          (bytes (witEnvRaw + 32#64) (scalarToBytes i32 256#32) ⋆
           bytes (witEnvRaw + 36#64) (scalarToBytes i32 0#32))
        unfold bytes; rw [heq, hsp]
        rw [show (scalarToBytes i32 256#32).length = 4 by decide,
          show witEnvRaw + 32#64 + BitVec.ofNat 64 4 = witEnvRaw + 36#64 by
            rw [BitVec.add_assoc]; rfl]
    have ha1 : witEnvRaw + 8#64 + 8#64 = witEnvRaw + 16#64 := by rw [BitVec.add_assoc]; rfl
    have ha2 : witEnvRaw + 16#64 + 8#64 = witEnvRaw + 24#64 := by rw [BitVec.add_assoc]; rfl
    have ha3 : witEnvRaw + 24#64 + 8#64 = witEnvRaw + 32#64 := by rw [BitVec.add_assoc]; rfl
    have ha4 : witEnvRaw + 32#64 + 8#64 = witEnvRaw + 40#64 := by rw [BitVec.add_assoc]; rfl
    have ha5 : witEnvRaw + 40#64 + 8#64 = witEnvRaw + 48#64 := by rw [BitVec.add_assoc]; rfl
    have ha6 : witEnvRaw + 48#64 + 8#64 = witEnvRaw + 56#64 := by rw [BitVec.add_assoc]; rfl
    change (cell64 witEnvRaw 0#64 ⋆ (cell64 (witEnvRaw + 8#64) 0#64 ⋆
      (cell64 (witEnvRaw + 8#64 + 8#64) 0#64 ⋆ (cell64 (witEnvRaw + 8#64 + 8#64 + 8#64) 0#64 ⋆
      (cell64 (witEnvRaw + 8#64 + 8#64 + 8#64 + 8#64) 256#64 ⋆
      (cell64 (witEnvRaw + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 0#64 ⋆
      (cell64 (witEnvRaw + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 0#64 ⋆
      cell64 (witEnvRaw + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 0#64))))))) _ at h64
    rw [ha1, ha2, ha3, ha4, ha5, ha6, h32] at h64; fperm h64
  obtain ⟨mE, hmE, hregE⟩ := hEnvB
  -- Build `sfLocalCtxMem witStRaw 1#64 0#64 0#64 ⋆ sfNameGenMem (witStRaw + 24#64) 1#64 0#64`
  -- inside `region witStRaw 40` (split from `region witStRaw 216`):
  have hStSplit : region witStRaw 216 = (region witStRaw 40 ⋆ region (witStRaw + 40#64) 176) := by
    have hsp := region_split_at (p := witStRaw) (a := 40) (b := 216) (by decide) (by decide)
    simpa [show (BitVec.ofNat 64 40 : BitVec 64) = 40#64 by decide] using hsp
  have hLcNgB : ∃ mLN, (sfLocalCtxMem witStRaw 1#64 0#64 0#64 ⋆
      sfNameGenMem (witStRaw + 24#64) 1#64 0#64) mLN ∧ region witStRaw 40 mLN := by
    let ws : List (BitVec 64) := [1#64, 0#64, 0#64, 1#64, 0#64]
    have h40 : array64 witStRaw ws ((bytes64 ws).At witStRaw) :=
      array64_bytes witStRaw ws (by simp [ws])
    refine ⟨(bytes64 ws).At witStRaw, ?_, ⟨bytes64 ws, by simp [bytes64_length, ws], rfl⟩⟩
    unfold sfLocalCtxMem sfNameGenMem
    simp only [ws, array64_cons, array64_nil, sep_emp] at h40
    have hb1 : witStRaw + 8#64 + 8#64 = witStRaw + 16#64 := by rw [BitVec.add_assoc]; rfl
    have hb2 : witStRaw + 16#64 + 8#64 = witStRaw + 24#64 := by rw [BitVec.add_assoc]; rfl
    have hb3 : witStRaw + 24#64 + 8#64 = witStRaw + 32#64 := by rw [BitVec.add_assoc]; rfl
    change (cell64 witStRaw 1#64 ⋆ (cell64 (witStRaw + 8#64) 0#64 ⋆
      (cell64 (witStRaw + 8#64 + 8#64) 0#64 ⋆ (cell64 (witStRaw + 8#64 + 8#64 + 8#64) 1#64 ⋆
      cell64 (witStRaw + 8#64 + 8#64 + 8#64 + 8#64) 0#64)))) _ at h40
    rw [hb1, hb2, hb3] at h40; rw [hb3]; fperm h40
  obtain ⟨mLN, hmLN, hregLN⟩ := hLcNgB
  -- Replace all 8 regions inside `hm0`:
  have hm0' : (region witStRaw 40 ⋆ region (witStRaw + 40#64) 176 ⋆
      MultiHeapInv witRt regs ((((((AllocMap.empty.insert pDs 128).insert pMut 16).insert
        pSort 32).insert pCval 32).insert pAxVal 32).insert pAxDecl 16 |>.insert pSlots 512) ⋆
      region (witRt + 1552#64) 48 ⋆ region witEnvRaw 64 ⋆ region pDs 128 ⋆ region pMut 16 ⋆
      region pSort 32 ⋆ region pCval 32 ⋆ region pAxVal 32 ⋆ region pAxDecl 16 ⋆
      region pSlots 512) m0 := by
    rw [hStSplit] at hm0; fperm hm0
  obtain ⟨m1, hm1⟩ := region_replace_w (by fperm hm0' : (region pSort 32 ⋆ _) m0) mS hmS hregS
  obtain ⟨m2, hm2⟩ := region_replace_w (by fperm hm1 : (region pCval 32 ⋆ _) m1) mC hmC hregC
  obtain ⟨m3, hm3⟩ := region_replace_w (by fperm hm2 : (region pAxVal 32 ⋆ _) m2) mAV hmAV hregAV
  obtain ⟨m4, hm4⟩ := region_replace_w (by fperm hm3 : (region pAxDecl 16 ⋆ _) m3) mAD hmAD hregAD
  obtain ⟨m5, hm5⟩ := region_replace_w (by fperm hm4 : (region (witRt + 1552#64) 48 ⋆ _) m4)
    mR hmR hregR
  obtain ⟨m6, hm6⟩ := region_replace_w (by fperm hm5 : (region pDs 128 ⋆ _) m5) mD hmD hregD
  obtain ⟨m7, hm7⟩ := region_replace_w (by fperm hm6 : (region witEnvRaw 64 ⋆ _) m6) mE hmE hregE
  obtain ⟨m8, hm8⟩ := region_replace_w (by fperm hm7 : (region witStRaw 40 ⋆ _) m7) mLN hmLN hregLN
  -- Nodup pairwise disequalities from `hnd7`:
  have h1 := List.nodup_cons.mp hnd7
  have h2 := List.nodup_cons.mp h1.2
  have h3 := List.nodup_cons.mp h2.2
  have h4 := List.nodup_cons.mp h3.2
  have h5 := List.nodup_cons.mp h4.2
  have h6 := List.nodup_cons.mp h5.2
  have hDsNeMut : pDs ≠ pMut := fun h => h1.1 (by simp [h])
  have hDsNeSo : pDs ≠ pSort := fun h => h1.1 (by simp [h])
  have hDsNeCv : pDs ≠ pCval := fun h => h1.1 (by simp [h])
  have hDsNeAv : pDs ≠ pAxVal := fun h => h1.1 (by simp [h])
  have hDsNeAd : pDs ≠ pAxDecl := fun h => h1.1 (by simp [h])
  have hDsNeSl : pDs ≠ pSlots := fun h => h1.1 (by simp [h])
  have hMutNeSo : pMut ≠ pSort := fun h => h2.1 (by simp [h])
  have hMutNeCv : pMut ≠ pCval := fun h => h2.1 (by simp [h])
  have hMutNeAv : pMut ≠ pAxVal := fun h => h2.1 (by simp [h])
  have hMutNeAd : pMut ≠ pAxDecl := fun h => h2.1 (by simp [h])
  have hMutNeSl : pMut ≠ pSlots := fun h => h2.1 (by simp [h])
  have hSoNeCv : pSort ≠ pCval := fun h => h3.1 (by simp [h])
  have hSoNeAv : pSort ≠ pAxVal := fun h => h3.1 (by simp [h])
  have hSoNeAd : pSort ≠ pAxDecl := fun h => h3.1 (by simp [h])
  have hSoNeSl : pSort ≠ pSlots := fun h => h3.1 (by simp [h])
  have hCvNeAv : pCval ≠ pAxVal := fun h => h4.1 (by simp [h])
  have hCvNeAd : pCval ≠ pAxDecl := fun h => h4.1 (by simp [h])
  have hCvNeSl : pCval ≠ pSlots := fun h => h4.1 (by simp [h])
  have hAvNeAd : pAxVal ≠ pAxDecl := fun h => h5.1 (by simp [h])
  have hAvNeSl : pAxVal ≠ pSlots := fun h => h5.1 (by simp [h])
  have hAdNeSl : pAxDecl ≠ pSlots := fun h => h6.1 (by simp [h])
  let H : LkHeapMap :=
    (((LkHeapMap.empty.insert pSort sortObj).insert pCval cvalObj).insert pAxVal axValObj).insert
      pAxDecl axDeclObj
  let ext : AllocMap := (AllocMap.empty.insert pMut 16).insert pSlots 512
  let F : Mem 64 → Prop := region (witStRaw + 40#64) 176 ⋆ region pMut 16 ⋆ region pSlots 512
  let live := ((((((AllocMap.empty.insert pDs 128).insert pMut 16).insert pSort 32).insert
    pCval 32).insert pAxVal 32).insert pAxDecl 16 |>.insert pSlots 512)
  have hH_ad : H pAxDecl = some axDeclObj := by simp [H, LkHeapMap.insert]
  have hH_av : H pAxVal = some axValObj := by simp [H, LkHeapMap.insert, hAvNeAd]
  have hH_cv : H pCval = some cvalObj := by simp [H, LkHeapMap.insert, hCvNeAd, hCvNeAv]
  have hH_so : H pSort = some sortObj := by simp [H, LkHeapMap.insert, hSoNeAd, hSoNeAv, hSoNeCv]
  have hH_other : ∀ p, p ≠ pAxDecl → p ≠ pAxVal → p ≠ pCval → p ≠ pSort → H p = none :=
    fun p h1' h2' h3' h4' => by simp [H, LkHeapMap.insert, LkHeapMap.empty, h1', h2', h3', h4']
  have hnd4 : [pAxDecl, pAxVal, pCval, pSort].Nodup := by
    simp [hAvNeAd.symm, hCvNeAd.symm, hSoNeAd.symm, hCvNeAv.symm, hSoNeAv.symm, hSoNeCv.symm]
  have hTZ : (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
      LkDecodeEnvData.empty.mem (H, ext) witEnvRaw ⋆
      sfLocalCtxMem witStRaw 1#64 0#64 0#64 ⋆
      sfNameGenMem (witStRaw + 24#64) 1#64 0#64 ⋆ F) m8 := by
    have hCore : (LkZoneCoreInv witRt H [] LkHeapMap.empty 0 ext 0 ⋆
        (LkDecodeEnvData.empty.mem (H, ext) witEnvRaw ⋆
         sfLocalCtxMem witStRaw 1#64 0#64 0#64 ⋆
         sfNameGenMem (witStRaw + 24#64) 1#64 0#64 ⋆ F)) m8 := by
      let wWit : LkZoneCoreData witRt H [] LkHeapMap.empty 0 ext 0 :=
        ⟨regs, live, rm, [pAxDecl, pAxVal, pCval, pSort], dsRest, 128, hnd4, List.nodup_nil,
         (fun _ => Or.inr rfl), (by
           intro p; constructor
           · rintro ⟨o, ho⟩
             by_cases h1' : p = pAxDecl; · subst h1'; simp
             by_cases h2' : p = pAxVal; · subst h2'; simp
             by_cases h3' : p = pCval; · subst h3'; simp
             by_cases h4' : p = pSort; · subst h4'; simp
             rw [hH_other p h1' h2' h3' h4'] at ho; cases ho
           · intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
             rcases hm with rfl | rfl | rfl | rfl
             · exact ⟨axDeclObj, hH_ad⟩
             · exact ⟨axValObj, hH_av⟩
             · exact ⟨cvalObj, hH_cv⟩
             · exact ⟨sortObj, hH_so⟩),
         (fun _ => by simp [LkHeapMap.empty]), (by simp [rm]),
         (by simp [rm]), (by simp [rm]), (by simp [rm]), (fun h => by simp [rm] at h),
         (by
           intro _; refine ⟨hDs0, ?_, by simp [rm], by decide, by simp [dsRest, rm]⟩
           simp only [rm, live, AllocMap.insert, hDsNeSl, hDsNeAd, hDsNeAv, hDsNeCv, hDsNeSo,
             hDsNeMut, ↓reduceIte]),
         (by
           intro q c hqc
           simp only [ext, AllocMap.insert, AllocMap.empty] at hqc
           split at hqc
           · subst_vars; simp only [live, AllocMap.insert, ↓reduceIte]; exact hqc
           · split at hqc
             · subst_vars
               simp only [live, AllocMap.insert, hMutNeSl, hMutNeAd, hMutNeAv, hMutNeCv, hMutNeSo,
                 ↓reduceIte]; exact hqc
             · cases hqc),
         (by
           intro p o hp; rcases hp with hp | hp
           · by_cases h1' : p = pAxDecl
             · subst h1'; rw [hH_ad, Option.some.injEq] at hp; subst hp
               refine ⟨hAd0, hAdNs, hAdAl, by simp [axDeclObj],
                 by simp only [live, AllocMap.insert, hAdNeSl, ↓reduceIte]; rfl,
                 ⟨by simp [axDeclObj, lkMaxCtorTag], by simp [axDeclObj],
                  by simp [lkMaxCtorNumObjs], ⟨by simp [axDeclObj], by simp [axDeclObj]⟩⟩,
                 fun _ _ hm => by simp [axDeclObj, LkObjPayload.mpzBuf?] at hm⟩
             by_cases h2' : p = pAxVal
             · subst h2'; rw [hH_av, Option.some.injEq] at hp; subst hp
               refine ⟨hAv0, hAvNs, hAvAl, by simp [axValObj],
                 by simp only [live, AllocMap.insert, hAvNeSl, hAvNeAd, ↓reduceIte]; rfl,
                 ⟨by simp [axValObj, lkMaxCtorTag], by simp [axValObj],
                  by simp [lkMaxCtorNumObjs], ⟨by simp [axValObj], by simp [axValObj]⟩⟩,
                 fun _ _ hm => by simp [axValObj, LkObjPayload.mpzBuf?] at hm⟩
             by_cases h3' : p = pCval
             · subst h3'; rw [hH_cv, Option.some.injEq] at hp; subst hp
               refine ⟨hCv0, hCvNs, hCvAl, by simp [cvalObj],
                 by simp only [live, AllocMap.insert, hCvNeSl, hCvNeAd, hCvNeAv, ↓reduceIte]; rfl,
                 ⟨by simp [cvalObj, lkMaxCtorTag], by simp [cvalObj],
                  by simp [lkMaxCtorNumObjs], ⟨by simp [cvalObj], by simp [cvalObj]⟩⟩,
                 fun _ _ hm => by simp [cvalObj, LkObjPayload.mpzBuf?] at hm⟩
             by_cases h4' : p = pSort
             · subst h4'; rw [hH_so, Option.some.injEq] at hp; subst hp
               refine ⟨hSort0, hSortNs, hSortAl, by simp [sortObj],
                 by simp only [live, AllocMap.insert, hSoNeSl, hSoNeAd, hSoNeAv, hSoNeCv,
                   ↓reduceIte]; rfl,
                 ⟨by simp [sortObj, lkMaxCtorTag], by simp [sortObj],
                  by simp [lkMaxCtorNumObjs],
                  ⟨by simp [sortObj, scalarToBytes_length, Ty.bytes]; decide,
                   by simp [sortObj]⟩⟩,
                 fun _ _ hm => by simp [sortObj, LkObjPayload.mpzBuf?] at hm⟩
             rw [hH_other p h1' h2' h3' h4'] at hp; cases hp
           · cases hp),
         (by
           intro p; constructor
           · rintro ⟨c, hc⟩
             simp only [live, AllocMap.insert, AllocMap.empty] at hc
             by_cases h1' : p = pSlots
             · subst h1'
               exact Or.inr (Or.inr (Or.inr (Or.inl ⟨512, by simp [ext]⟩)))
             by_cases h2' : p = pAxDecl; · subst h2'; exact Or.inl (by simp)
             by_cases h3' : p = pAxVal; · subst h3'; exact Or.inl (by simp)
             by_cases h4' : p = pCval; · subst h4'; exact Or.inl (by simp)
             by_cases h5' : p = pSort; · subst h5'; exact Or.inl (by simp)
             by_cases h6' : p = pMut
             · subst h6'
               exact Or.inr (Or.inr (Or.inr
                 (Or.inl ⟨16, by simp [ext, AllocMap.insert, hMutNeSl]⟩)))
             by_cases h7' : p = pDs
             · subst h7'; exact Or.inr (Or.inr (Or.inl ⟨by simp [rm], rfl⟩))
             simp [h1', h2', h3', h4', h5', h6', h7'] at hc
           · rintro (hmem | hnil | ⟨_, hds⟩ | ⟨c, hext⟩ | ⟨q, o, lc, hqo, hmb⟩)
             · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
               rcases hmem with rfl | rfl | rfl | rfl
               · exact ⟨16, by simp [live, AllocMap.insert, hAdNeSl]⟩
               · exact ⟨32, by simp [live, AllocMap.insert, hAvNeSl, hAvNeAd]⟩
               · exact ⟨32, by simp [live, AllocMap.insert, hCvNeSl, hCvNeAd, hCvNeAv]⟩
               · exact ⟨32, by simp [live, AllocMap.insert, hSoNeSl, hSoNeAd, hSoNeAv, hSoNeCv]⟩
             · cases hnil
             · subst hds
               exact ⟨128, by simp [live, AllocMap.insert, hDsNeSl, hDsNeAd, hDsNeAv, hDsNeCv,
                 hDsNeSo, hDsNeMut]⟩
             · simp only [ext, AllocMap.insert, AllocMap.empty] at hext
               split at hext
               · subst_vars; exact ⟨512, by simp [live]⟩
               · split at hext
                 · subst_vars
                   exact ⟨16, by simp [live, AllocMap.insert, hMutNeSl, hMutNeAd, hMutNeAv,
                     hMutNeCv, hMutNeSo]⟩
                 · cases hext
             · rcases hqo with hq | hq
               · by_cases h1' : q = pAxDecl
                 · subst h1'; rw [hH_ad, Option.some.injEq] at hq; subst hq; cases hmb
                 by_cases h2' : q = pAxVal
                 · subst h2'; rw [hH_av, Option.some.injEq] at hq; subst hq; cases hmb
                 by_cases h3' : q = pCval
                 · subst h3'; rw [hH_cv, Option.some.injEq] at hq; subst hq; cases hmb
                 by_cases h4' : q = pSort
                 · subst h4'; rw [hH_so, Option.some.injEq] at hq; subst hq; cases hmb
                 rw [hH_other q h1' h2' h3' h4'] at hq; cases hq
               · cases hq)⟩
      refine lkZoneCore_pack wWit ?_
      change (MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt rm ⋆
        lkDelStackMem rm [] dsRest 128 ⋆
        lkHeapObjsMem H [pAxDecl, pAxVal, pCval, pSort] ⋆ emp ⋆
        (LkDecodeEnvData.empty.mem (H, ext) witEnvRaw ⋆ sfLocalCtxMem witStRaw 1#64 0#64 0#64 ⋆
         sfNameGenMem (witStRaw + 24#64) 1#64 0#64 ⋆ F)) m8
      dsimp only [lkHeapObjsMem]; rw [hH_ad, hH_av, hH_cv, hH_so]
      have h1 := sep_mono (P := lkEnvFullMem witEnvRaw 0#64 0#64 0#64 0#64 256#32 0#32
          0#64 0#64 0#64) (fun _ hx => LkDecodeEnvData.empty_mem (H, ext) hx)
        (by fperm hm8)
      dsimp only [F]; fperm h1
    have hPers : LkTwoZoneExtInv witRt H LkPersistMap.empty ext =
        LkZoneCoreInv witRt H [] LkHeapMap.empty 0 ext 0 := by
      funext mx; apply propext; unfold LkTwoZoneExtInv
      have hP0 : LkPersistMem LkPersistMap.empty = emp := by
        funext my; apply propext; constructor
        · rintro ⟨pA, _, hd, _, hmem⟩
          cases pA with
          | nil => exact hmem
          | cons x _ => obtain ⟨_, ho⟩ := (hd x).mpr List.mem_cons_self; cases ho
        · intro hmy
          exact ⟨[], List.nodup_nil, (fun _ => by simp [LkPersistMap.empty]),
            (fun _ _ h => by cases h), hmy⟩
      rw [hP0, sep_emp]; exact ⟨fun h => h.2, fun h => ⟨fun _ => Or.inr rfl, h⟩⟩
    rw [hPers]; fperm hCore
  have hFr : LkExtFramed ext (sfLocalCtxMem witStRaw 1#64 0#64 0#64 ⋆
      sfNameGenMem (witStRaw + 24#64) 1#64 0#64 ⋆ F) := by
    intro q c hq mF hmF
    simp only [ext, AllocMap.insert, AllocMap.empty] at hq
    split at hq
    · subst_vars
      exact sep_mem_of_left (by dsimp only [F] at hmF; fperm hmF : (region q 512 ⋆ _) mF)
        (fun _ => mem_dom_of_region_pos (by decide))
    · split at hq
      · subst_vars
        exact sep_mem_of_left (by dsimp only [F] at hmF; fperm hmF : (region q 16 ⋆ _) mF)
          (fun _ => mem_dom_of_region_pos (by decide))
      · cases hq
  have hSp : v2EnvExtSplit ext witEnvRaw LkDecodeEnvData.empty
      (sfLocalCtxMem witStRaw 1#64 0#64 0#64 ⋆ sfNameGenMem (witStRaw + 24#64) 1#64 0#64 ⋆ F) :=
    fun q c hq => Or.inr (Or.inr (hFr q c hq))
  have hInv : v2HeapInv H (bagSingle pAxDecl) :=
    l2_wit_heap_inv hSort0 hSortNs hCv0 hCvNs hAv0 hAvNs hAd0 hAdNs
      hSoNeCv hSoNeAv hSoNeAd hCvNeAv hCvNeAd hAvNeAd
  have hSortLive : LiveExprIn H pSort (.sort .zero) :=
    ⟨1#64, ⟨hSort0, hSortNs, Or.inl ⟨sortObj, hH_so, rfl, rfl, rfl⟩⟩, rfl,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hCvReal : LkConstantVal.Realizes H LkPersistMap.empty ⟨.anonymous, [], .sort .zero⟩ pCval :=
    ⟨1#64, 1#64, pSort, ⟨hCv0, hCvNs, Or.inl ⟨cvalObj, hH_cv, rfl, rfl, rfl⟩⟩, rfl, rfl, hSortLive⟩
  have hAvReal : LkAxiomVal.Realizes H LkPersistMap.empty
      ⟨⟨.anonymous, [], .sort .zero⟩, false⟩ pAxVal :=
    ⟨pCval, ⟨hAv0, hAvNs, Or.inl ⟨axValObj, hH_av, rfl, rfl, rfl⟩⟩, hCvReal⟩
  have hAdReal : LiveCInfoIn H pAxDecl (.axInfo ⟨⟨.anonymous, [], .sort .zero⟩, false⟩) :=
    ⟨pAxVal, ⟨hAd0, hAdNs, Or.inl ⟨axDeclObj, hH_ad, rfl, rfl, rfl⟩⟩, hAvReal⟩
  have hSortR : HeapReach H (rcSupp (bagSingle pAxDecl)) pSort := by
    have h1 : HeapReach H (rcSupp (bagSingle pAxDecl)) pAxDecl :=
      TwoZoneReach.root (by simp [rcSupp, bagSingle])
    have h2 : HeapReach H (rcSupp (bagSingle pAxDecl)) pAxVal :=
      TwoZoneReach.step h1 (Or.inl ⟨0, [pAxVal], [],
        ⟨hAd0, hAdNs, Or.inl ⟨axDeclObj, hH_ad, rfl, rfl, rfl⟩⟩, List.mem_cons_self⟩)
    have h3 : HeapReach H (rcSupp (bagSingle pAxDecl)) pCval :=
      TwoZoneReach.step h2 (Or.inl ⟨0, [pCval], [0],
        ⟨hAv0, hAvNs, Or.inl ⟨axValObj, hH_av, rfl, rfl, rfl⟩⟩, List.mem_cons_self⟩)
    exact TwoZoneReach.step h3 (Or.inl ⟨0, [1#64, 1#64, pSort], [],
      ⟨hCv0, hCvNs, Or.inl ⟨cvalObj, hH_cv, rfl, rfl, rfl⟩⟩, by simp⟩)
  exact ⟨pSort, pAxDecl, H, ext, F, m8, hSort0, hAd0, hSortLive, hAdReal, hInv, hSortR, hFr, hSp,
    hTZ⟩

public section

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` raw & `Meta.whnf`)
Non-Vacuity Witness for the Final 2 Fixed Specs (`v2_ind_last2_compiled_zero_hyp`):**
proves with `0` hypotheses (`<= std3`, `0` ISA imports, `XPost := False`, `0` leaks):
1. Both fixed specs (`v2LctxMkCdeclFreshSpec` with `ngIdx < 0xFFFFFFFF`, and `v2EnvAddConstSpec`
   with `v2EnvExtSplit`) hold directly in real compiled `sfCanonΓL1 lkSfRtLiveMod witQuotRo`;
2. Concrete finite `Mem 64` heaps inhabit BOTH fixed specs and execute BOTH real compiled C0
   bodies (`lk_lctx_mk_cdecl_fresh` & `lk_env_add_const`) in `sfCanonΓL1 lkSfRtLiveMod witQuotRo`!
-/
theorem v2_ind_last2_compiled_zero_hyp :
    ((sfCanonΓL1 lkSfRtLiveMod witQuotRo).Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod witQuotRo).Has "lk_env_add_const" v2EnvAddConstSpec) ∧
    (∃ (tyP : BitVec 64) (m : Mem 64),
      tyP ≠ 0#64 ∧
      (sfCanonΓL1 lkSfRtLiveMod witQuotRo) "lk_lctx_mk_cdecl_fresh"
        [i64, i64, i64, i64, i64, i32] [i64]
        (witRt, witStRaw, witStRaw + 24#64, 1#64, tyP, 0#32, ()) m
        (fun (fv, ()) m' =>
          ∃ (H' : LkHeapMap) (ext : AllocMap) (lh' ln' ngIdx' : BitVec 64)
            (lctxN' : List (BitVec 64)) (F : Mem 64 → Prop),
            (ngIdx' = 0#64 ∨ ngIdx' = 1#64) ∧
            LiveLctxChainMemSafe H' lctxN' lh' ∧
            (fv ≠ 0#64 → ∃ fid, LiveExprIn H' fv (.fvar fid)) ∧
            (LkTwoZoneExtInv witRt H' LkPersistMap.empty ext ⋆
             sfLocalCtxMem witStRaw lh' ln' 0#64 ⋆
             sfNameGenMem (witStRaw + 24#64) 1#64 ngIdx' ⋆ F) m')
        (fun _ _ _ _ => False)) ∧
    (∃ (ciP : BitVec 64) (m : Mem 64),
      ciP ≠ 0#64 ∧
      (sfCanonΓL1 lkSfRtLiveMod witQuotRo) "lk_env_add_const" [i64, i64, i64, i64] [i32]
        (witRt, 0#64, witEnvRaw, ciP, ()) m
        (fun (_rc, ()) m' =>
          ∃ (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData) (F : Mem 64 → Prop),
            sfSafeEnvInv (H', ext') witEnvRaw ed' ∧
            v2EnvRecArityOk (H', ext') ed' ∧
            v2HeapInv H' (bagAdd ed'.bag (bagSingle ciP)) ∧
            (LkTwoZoneExtInv witRt H' LkPersistMap.empty ext' ⋆
             ed'.mem (H', ext') witEnvRaw ⋆ F) m')
        (fun _ _ _ _ => False)) := by
  have hnd := lkSfRtLiveMod_fns_nodup
  have hMkCd := v2_lctxMkCdeclFresh_of_compiled witQuotRo hnd
  have hEnvAdd := v2_envAddConst_of_compiled witQuotRo hnd
  obtain ⟨pSort, pAxDecl, H, ext, F, m, hSort0, hAd0, hSortLive, hAdReal, hInv, hSortR, hFr, hSp,
    hTZ⟩ := l2_wit_heap
  refine ⟨⟨hMkCd, hEnvAdd⟩, ?_, ?_⟩
  · -- Fire `lk_lctx_mk_cdecl_fresh` on `(witRt, witStRaw, witStRaw + 24#64, 1#64, pSort, 0#32)`!
    let Rw := rcAdd1 (bagSingle pAxDecl) 1#64
    have hInvL : v2HeapInv H (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr 1#64) Rw)) := by
      have h1 := v2HeapInv_add_scalar
        (v2HeapInv_add_scalar
          (v2HeapInv_add_scalar hInv (Or.inr (by decide : isTaggedScalar 1#64 = true)))
          (Or.inr (by decide : isTaggedScalar 1#64 = true)))
        (Or.inr (by decide : isTaggedScalar 1#64 = true))
      have hEq : rcAdd1 (rcAdd1 (rcAdd1 (bagSingle pAxDecl) 1#64) 1#64) 1#64 =
          bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr 1#64) Rw) := by
        funext q; simp only [Rw, rcAdd1, bagAdd, v2BagOfOptPtr, bagSingle,
          show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
        by_cases hq : q = 1#64 <;> simp [hq] <;> omega
      exact hEq ▸ h1
    have hFrL : LkExtFramed ext (sfLocalCtxMem witStRaw 1#64 0#64 0#64 ⋆
        sfNameGenMem (witStRaw + 24#64) 1#64 0#64 ⋆
        (LkDecodeEnvData.empty.mem (H, ext) witEnvRaw ⋆ F)) := fun q c hq mx hmx =>
      sep_mem_of_left (by fperm hmx : ((sfLocalCtxMem witStRaw 1#64 0#64 0#64 ⋆
        sfNameGenMem (witStRaw + 24#64) 1#64 0#64 ⋆ F) ⋆ _) mx) (hFr q c hq)
    refine ⟨pSort, m, hSort0, hMkCd (witRt, witStRaw, witStRaw + 24#64, 1#64, pSort, 0#32, ()) m _ _
      ⟨1#64, 0#64, 0#64, 1#64, 0#64, H, ext, Rw, [], .anonymous, .anonymous,
        .sort .zero, LkDecodeEnvData.empty.mem (H, ext) witEnvRaw ⋆ F,
        by decide, by decide, by decide, LiveLctxChainMemSafe.nil, rfl, rfl,
        TwoZoneReach.root (by simp [Rw, rcSupp, rcAdd1]),
        hSortLive, heapReach_mono_roots (fun q hq => by
          simp only [Rw, rcSupp, rcAdd1] at hq ⊢; omega) hSortR,
        hInvL, hFrL, by fperm hTZ,
        fun fv H' lh' ln' ngIdx' lctxN' m' _ hng hLc' _ hfv hm' =>
          ⟨H', ext, lh', ln', ngIdx', lctxN', LkDecodeEnvData.empty.mem (H, ext) witEnvRaw ⋆ F,
            by simpa using hng, hLc', fun hne => let ⟨fid, _, hf, _⟩ := hfv.2 hne; ⟨fid, hf⟩,
            hm'⟩⟩⟩
  · -- Fire `lk_env_add_const` on `(witRt, 0#64, witEnvRaw, pAxDecl)`!
    have hInvE : v2HeapInv H (bagAdd LkDecodeEnvData.empty.bag (bagSingle pAxDecl)) := by
      have hEq : bagSingle pAxDecl = bagAdd LkDecodeEnvData.empty.bag (bagSingle pAxDecl) := by
        funext q; simp [LkDecodeEnvData.bag, LkDecodeEnvData.empty, bagOfEnvSlots, bagAdd, bagEmpty]
      exact hEq ▸ hInv
    have hEnv0 : sfSafeEnvInv (H, ext) witEnvRaw LkDecodeEnvData.empty :=
      ⟨by decide, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
    have hAr0 : v2EnvRecArityOk (H, ext) LkDecodeEnvData.empty := by
      intro _ _ hs; simp [LkDecodeEnvData.empty] at hs
    refine ⟨pAxDecl, m, hAd0, hEnvAdd (witRt, 0#64, witEnvRaw, pAxDecl, ()) m _ _
      ⟨H, ext, bagSingle pAxDecl, .axInfo ⟨⟨.anonymous, [], .sort .zero⟩, false⟩,
        LkDecodeEnvData.empty,
        sfLocalCtxMem witStRaw 1#64 0#64 0#64 ⋆ sfNameGenMem (witStRaw + 24#64) 1#64 0#64 ⋆ F,
        by decide, hEnv0, hAr0, (fun _ h => by cases h), hAdReal,
        TwoZoneReach.root (by simp [rcSupp, bagSingle]), hInvE, hSp, by fperm hTZ,
        fun _ H' ext' ed' m' _ _ _ hEnv' hAr' hInv' _ hm' =>
          ⟨H', ext', ed', sfLocalCtxMem witStRaw 1#64 0#64 0#64 ⋆
            sfNameGenMem (witStRaw + 24#64) 1#64 0#64 ⋆ F, hEnv', hAr', hInv', hm'⟩⟩⟩

end

-- Compile-time zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``v2_ind_last2_compiled_zero_hyp
  let some info := env.find? nm | throwError "missing headline theorem {nm}"
  if info.type.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (raw isForall = false)"
  let wh ← Lean.Meta.whnf info.type
  if wh.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (whnf isForall = false)"
  Lean.logInfo "UnivV2CapstoneWireIndLast2 OK: 0-hyp (raw & whnf isForall = false) verified!"

#assert_std3 v2_envAddConst_of_local
#assert_std3 v2_envAddConst_of_compiled
#assert_std3 v2SimpleIndL12ExternsOk_wired_last2
#assert_std3 lk_sf_v2_ad_add_inductive_wired_last2_total_safe
#assert_std3 v2_ind_last2_compiled_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndLast2
