/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Wiring — `SimpleInductV2` L1/L2 Extern Discharges & Total-Safety Composition
(`SingleFile/UnivV2CapstoneWireInd`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Read-Only `v2HeapInv` Env Lookup Adapters (`v2_envContains_of_local`,
   `v2_envFindRt_of_local`):**
   discharges `v2EnvContainsSpec` and `v2EnvFindRtSpec` directly from `lkSfEnvContainsLocalSpec`
   and `lkSfEnvFindRtLocalSpec` without routing through `lkDecodeModel.inv` (avoiding the
   `mpAlloc < 2^31` mismatch!).
2. **Layer-2 `SfL2BudgetApi` `lk_tc_destroy` Discharge (`sfL2_has_tc_destroy_fullExt`):**
   lifts real compiled `lk_tc_clear_err.body` (`lkTcClearErrExtCoreSpec`) and
   `lk_tc_destroy.body` (`lkTcDestroyFullExtSpec → v2TcDestroySpec`) through `api.hstep` and
   `api.hsem` into `semL2 Γ₀` (at `minFloor + 2 * stepCost ≤ maxB`, implied by `hB`!).
3. **`57 / 86` `v2SimpleIndL12ExternsOk` Discharge (`v2SimpleIndL12ExternsOk_wired`) &
   `lk_sf_v2_ad_add_inductive_wired_total_safe`:**
   discharges `57` of the `86` extern `.Has` obligations of MR 159's `v2SimpleIndL12ExternsOk`
   (`17/21` `v2L12RtOk`, `19/27` `v2L12ExprLvlOk`, `17/30` `v2L12DeclCinfoOk`, `4/8`
   `v2L12EnvTcOk`) directly from `sfMpzBoundLeCompiledEnv Ψ` + `sfCanonΓL1 lkSfRtLiveMod ro` +
   `SfL2BudgetApi`, and composes directly into `lk_sf_v2_ad_add_inductive_total_safe` (`MR 159`).
   The exact remaining `29` externs + `hExit : v2Mr128CacheExitBridge rt pool` are exposed
   honestly as plain theorem parameters:
   - `3` provably refutable (`→ False` on shared `o`; `v2CtorValSetUnsafeSpec_shared_store_false`)
     in-place finishers (`lk_ctor_val_set_unsafe`, `lk_induct_val_finish`, `lk_rec_val_finish`);
   - `4` legacy `LkBaseWorld` (immortal-RC) helpers (`lk_name_append_after`,
     `lk_name_append_index_after`, `lk_name_replace_prefix`, `lk_expr_infer_implicit`);
   - `13` `v2HeapInv` builder/ctor adapters (`lk_mk_rec_name`, `lk_level_mk_param`,
     `lk_level_lparams_to_levels`, `lk_cval_mk`, `lk_ax_val_mk`, `lk_induct_val_mk`,
     `lk_ctor_val_mk`, `lk_rec_rule_mk`, `lk_rec_val_mk`, `lk_cinfo_mk_{ax,induct,ctor,rec}`);
   - `5` `v2HeapInv` expr/lctx/ngen adapters (`lk_expr_check_structural`, `lk_lctx_mk_cdecl_fresh`,
     `lk_lctx_mk_pi`, `lk_lctx_mk_lambda`, `lk_ngen_init_kernel_fresh`);
   - `4` `v2HeapInv` env/tc mutators (`lk_env_add_const`, `lk_env_erase`,
     `lk_env_update_clean_induct_block`, `lk_tc_state_clear_caches`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone Core.ProofsNameLevelCtors
open Core.Cert Core.FullCert
open Core.ProofsCoreAlgLevel Core.ProofsCoreAlgLevel2
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsUpstreamBase Env.CertSegs
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.Engine
open TypeChecker.EngineProofs
open TypeChecker.EngineWpState TypeChecker.EngineWpState2 TypeChecker.EngineWpFullCic
open Kernel Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicRuntimeWp (lkUnivRtCoreSpecsTable lkUnivRtCoreExtraSpecs lkUnivRtCoreEnv)
open UnivTcCicEnvWpBase (lkSfEnvFindRtLocalSpec)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpCtors (lkNameMkStrExtSpec lkListConsExtSpec lkExprMkSortExtSpec
  lkExprMkConstExtSpec lkExprMkAppExtSpec)
open UnivTcCicEnvWpCompiled (sfLowerExtraSpecs sfLowerCompiledEnv sfLowerBaseEnv)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv sfAssemblyCore_extraCompiledSpecs)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivMpzBoundLeLvlGeq (lkLevelIsGeqLeSpec)
open UnivMpzBoundLeInstCore (lkExprInstantiate1LeSpec)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLeExtraSpecs
  sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_extra)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivV2AccelTcSafeTopBridgeBase (lkTcClearErrExtCoreSpec lk_tc_clear_err_extCore_wp)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeL1
open UnivV2SimpleIndSafeAddIndBase UnivV2SimpleIndSafeTop
open UnivV2CapstoneWireIndBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneWireInd leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem wi_array64_upCell64_at :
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
    have h1 := wi_array64_upCell64_at (base + 8#64) xs (cell64 base x ⋆ R) m
      (by fperm hm) i (Nat.lt_of_succ_lt_succ hi)
    have hadd : base + 8#64 + BitVec.ofNat 64 (i * 8) =
        base + BitVec.ofNat 64 ((i + 1) * 8) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [show (i + 1) * 8 = 8 + i * 8 by omega, Nat.add_mod_mod]
    rw [hadd] at h1; exact h1

private theorem wi_twoZoneExt_obj_sep {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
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

private theorem wi_bytes_u64_at24 (p h : BitVec 64) :
    bytes (p + BitVec.ofNat 64 (8 + 2 * 8)) (scalarToBytes i64 h) = cell64 (p + 24#64) h := rfl

private theorem wi_liveStr_to_strMemAt {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Mem 64 → Prop} {m : Mem 64} {bs : List UInt8}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R) m) (hs : LiveStrIn H p bs) :
    lkStringMemAt p bs m := by
  rcases hs with ⟨_, _, hfit, ⟨o, sz, arrCap, ulen, ho, _, hpay, hsz⟩ | ⟨_, _, _, _, hp, _⟩⟩
  · obtain ⟨F, hF⟩ := wi_twoZoneExt_obj_sep hm ho
    dsimp only [LkHeapObj.atPtr] at hF; rw [hpay, hsz] at hF
    dsimp only [LkObjPayload.atPtr] at hF
    have hsp : bytes (p + 32#64) (bs ++ [0]) =
        (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0]) := by
      unfold bytes; exact Mem.At_append_sep bs [0] (p + 32#64) (by simp; omega)
    rw [hsp] at hF
    exact ⟨hfit, _, by fperm hF⟩
  · cases hp

private theorem wi_liveNat_to_upNatAt {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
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
    obtain ⟨F, hF⟩ := wi_twoZoneExt_obj_sep hm ho
    dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF
    dsimp only [LkObjPayload.atPtr] at hF; rw [ite_eq_right hdNe] at hF
    have hmpSEq : mpS = BitVec.ofNat 32 limbs.length := by
      apply BitVec.eq_of_toNat_eq
      rw [hszEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hmpSEq] at hF
    refine ⟨hwf.1, hwf.2, limbs, mpD, hpos, Nat.lt_trans hlt (by decide), htop, hval,
      ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
      wi_array64_upCell64_at mpD limbs _ m (by fperm hF)⟩
  · cases hp

private theorem wi_liveName_to_upNameAt {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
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
    · obtain ⟨F, hF⟩ := wi_twoZoneExt_obj_sep hm ho
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [pp, sp].length = 2 from rfl, wi_bytes_u64_at24] at hF
      have htag8 : o.hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
      exact ⟨hpNe, hpNs, ⟨o.hdr, htag8, _, by fperm hF⟩, pp, sp,
        ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
        wi_liveName_to_upNameAt hInv hm hppR hpre, wi_liveStr_to_strMemAt hm hs⟩
    · cases hp0
  | p, .num pre n, hpR, ⟨pp, np, hc, hpre, hn⟩ => by
    have hppR : HeapReach H (rcSupp R_bag) pp :=
      TwoZoneReach.step hpR (Or.inl ⟨2, [pp, np], scalarToBytes i64 (LkName.num pre n).hash,
        hc, List.mem_cons_self⟩)
    have hnpR : HeapReach H (rcSupp R_bag) np :=
      TwoZoneReach.step hpR (Or.inl ⟨2, [pp, np], scalarToBytes i64 (LkName.num pre n).hash,
        hc, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    rcases hc with ⟨hpNe, hpNs, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · obtain ⟨F, hF⟩ := wi_twoZoneExt_obj_sep hm ho
      dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF; dsimp only [LkObjPayload.atPtr] at hF
      rw [array64_cons, array64_cons, array64_nil,
        show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [pp, np].length = 2 from rfl, wi_bytes_u64_at24] at hF
      have htag8 : o.hdr.tag = 2#8 := BitVec.eq_of_toNat_eq htag
      exact ⟨hpNe, hpNs, ⟨o.hdr, htag8, _, by fperm hF⟩, pp, np,
        ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩,
        wi_liveName_to_upNameAt hInv hm hppR hpre, wi_liveNat_to_upNatAt hInv hnpR hm hn⟩
    · cases hp0

private theorem wi_bagOfEnvSlots_pos {ss : List LkEnvSlot} {s : LkEnvSlot}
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

private theorem wi_envFindSlot_some_used {slots : List LkEnvSlot} {kns : Nat → Option LkName}
    {h0 : BitVec 64} {qnm : LkName} {mask : BitVec 64} :
    ∀ (rem : Nat) (idx : BitVec 64) (j : Nat),
      (∀ x : BitVec 64, (x &&& mask).toNat < slots.length) →
      idx.toNat < slots.length →
      lkEnvFindSlot slots kns h0 qnm mask idx rem = some j →
      ∃ hj : j < slots.length, ((slots[j]'hj).state &&& 3#64) = 1#64
  | 0, _, _, _, _, h => by simp [lkEnvFindSlot] at h
  | rem + 1, idx, j, hbd, hlt, h => by
    unfold lkEnvFindSlot at h
    rw [List.getElem?_eq_getElem hlt] at h
    dsimp only at h
    by_cases he : ((slots[idx.toNat]'hlt).state &&& 3#64) = 0#64
    · rw [ite_eq_left he] at h; cases h
    · rw [ite_eq_right he] at h
      by_cases hm : ((slots[idx.toNat]'hlt).state &&& 3#64) = 1#64 ∧
          (slots[idx.toNat]'hlt).hash = h0 ∧ kns idx.toNat = some qnm
      · rw [ite_eq_left hm] at h; cases Option.some.inj h; exact ⟨hlt, hm.1⟩
      · rw [ite_eq_right hm] at h
        exact wi_envFindSlot_some_used rem ((idx + 1#64) &&& mask) j hbd (hbd (idx + 1#64)) h

private theorem wi_bv64_and_mask_lt {cap : BitVec 64} (hc : 0 < cap.toNat)
    (hpow : (cap &&& (cap - 1#64)) = 0#64) (x : BitVec 64) :
    (x &&& (cap - 1#64)).toNat < cap.toNat := by
  have hle : (x &&& (cap - 1#64)).toNat ≤ (cap - 1#64).toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have hsub : (cap - 1#64).toNat = cap.toNat - 1 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have _ := hpow; omega

private theorem wi_reach_bagAdd_l {H : LkHeapMap} {A B : Bag} {q : BitVec 64}
    (h : HeapReach H (rcSupp A) q) : HeapReach H (rcSupp (bagAdd A B)) q :=
  heapReach_mono_roots (fun p hp => by simp only [rcSupp, bagAdd] at hp ⊢; omega) h

private theorem wi_reach_bagAdd_r {H : LkHeapMap} {A B : Bag} {q : BitVec 64}
    (h : HeapReach H (rcSupp B) q) : HeapReach H (rcSupp (bagAdd A B)) q :=
  heapReach_mono_roots (fun p hp => by simp only [rcSupp, bagAdd] at hp ⊢; omega) h

private theorem wi_v2_envFindLocal_aux {rt pool envRaw nmPtr : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {nm : LkName} {envData : LkDecodeEnvData}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hEnv : sfSafeEnvInv (H, ext) envRaw envData)
    (hnm : LiveNameIn H nmPtr nm) (hnmR : HeapReach H (rcSupp R) nmPtr)
    (hInv : v2HeapInv H (bagAdd envData.bag R))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ F) m)
    (hQ : ∀ ci : BitVec 64,
      (ci = 0#64 ∨ ∃ ciV, LiveCInfoIn H ci ciV ∧ HeapReach H (rcSupp envData.bag) ci) →
      Q (ci, ()) m) :
    lkSfEnvFindLocalSpec (pool, envRaw, nmPtr, ()) m Q X := by
  dsimp only [lkSfEnvFindLocalSpec]
  have hnmNe : nmPtr ≠ 0#64 := by
    cases nm with
    | anonymous => rw [hnm]; decide
    | str _ _ | num _ _ => rcases hnm with ⟨_, _, hc, _⟩; exact hc.1
  rw [ite_eq_right (not_or.mpr ⟨hEnv.1, hnmNe⟩)]
  by_cases hes : envData.es = 0#64
  · have hmFull : (lkEnvFullMem envRaw envData.es envData.cap envData.len envData.tombs
        envData.qi envData.tl envData.ver 0#64 envData.upGen ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m := by
      have hm1 : (envData.mem (H, ext) envRaw ⋆
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m := by fperm hm
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm1
      unfold LkDecodeEnvData.mem at h1; rw [ite_eq_left hes] at h1
      rw [hes]; exact sep_iff.mpr ⟨m1, m2, hu, hd, h1.2.2, h2⟩
    have hmHdr : (cell64 envRaw envData.es ⋆ cell64 (envRaw + 8#64) envData.cap ⋆
        (cell64 (envRaw + 16#64) envData.len ⋆ cell64 (envRaw + 24#64) envData.tombs ⋆
         cell (t := i32) (envRaw + 32#64) envData.qi ⋆
         cell (t := i32) (envRaw + 36#64) envData.tl ⋆
         cell64 (envRaw + 40#64) envData.ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
         cell64 (envRaw + 56#64) envData.upGen ⋆
         LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m := by
      unfold lkEnvFullMem lkEnvStructMem at hmFull; fperm hmFull
    refine ⟨envData.es, envData.cap, _, hmHdr, ?_⟩
    rw [ite_eq_right (fun h => h.2 hes)]; exact hQ 0#64 (Or.inl rfl)
  · obtain ⟨hcapPos, hpow, hcapLt, _, _, htok, hslLen, _, _, _, hsnd, _, _⟩ := hEnv.2.2 hes
    have hcapNe : envData.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    have hmEnv : (lkEnvFullMem envRaw envData.es envData.cap envData.len envData.tombs
        envData.qi envData.tl envData.ver 0#64 envData.upGen ⋆
        lkEnvSlots envData.es envData.slots ⋆
        lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
          (allocCap (envData.cap.toNat * 32)) ⋆
        LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m := by
      have hm1 : (envData.mem (H, ext) envRaw ⋆
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m := by fperm hm
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm1
      unfold LkDecodeEnvData.mem at h1; rw [ite_eq_right hes, htok] at h1
      have h3 := sep_iff.mpr ⟨m1, m2, hu, hd, h1.2.2, h2⟩
      fperm h3
    have hmHdr : (cell64 envRaw envData.es ⋆ cell64 (envRaw + 8#64) envData.cap ⋆
        (cell64 (envRaw + 16#64) envData.len ⋆ cell64 (envRaw + 24#64) envData.tombs ⋆
         cell (t := i32) (envRaw + 32#64) envData.qi ⋆
         cell (t := i32) (envRaw + 36#64) envData.tl ⋆
         cell64 (envRaw + 40#64) envData.ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
         cell64 (envRaw + 56#64) envData.upGen ⋆
         lkEnvSlots envData.es envData.slots ⋆
         lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
           (allocCap (envData.cap.toNat * 32)) ⋆
         LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m := by
      unfold lkEnvFullMem lkEnvStructMem at hmEnv; fperm hmEnv
    refine ⟨envData.es, envData.cap, _, hmHdr, ?_⟩
    rw [ite_eq_left ⟨hcapNe, hes⟩]
    have hEx : ∀ i : Nat, ∃ o : Option LkName,
        ∀ (hi : i < envData.slots.length), ((envData.slots[i]'hi).state &&& 3#64) = 1#64 →
          ∃ nm', o = some nm' ∧ LiveNameIn H (envData.slots[i]'hi).name nm' := by
      intro i
      by_cases hi : i < envData.slots.length
      · by_cases hu : ((envData.slots[i]'hi).state &&& 3#64) = 1#64
        · obtain ⟨nm', _, hnm', _, _, _⟩ := hsnd (envData.slots[i]'hi) (List.getElem_mem hi) hu
          exact ⟨some nm', fun _ _ => ⟨nm', rfl, hnm'⟩⟩
        · exact ⟨none, fun _ h => absurd h hu⟩
      · exact ⟨none, fun h _ => absurd h hi⟩
    let kns : Nat → Option LkName := fun i => Classical.choose (hEx i)
    have hkns : ∀ (i : Nat) (hi : i < envData.slots.length),
        ((envData.slots[i]'hi).state &&& 3#64) = 1#64 →
        ∃ nm', kns i = some nm' ∧ LiveNameIn H (envData.slots[i]'hi).name nm' :=
      fun i => Classical.choose_spec (hEx i)
    have hMeta : LkEnvSlotsMeta m envData.slots kns := by
      intro i hi hu
      obtain ⟨nm', hkeq, hnm'⟩ := hkns i hi hu
      have hpos := (wi_bagOfEnvSlots_pos (List.getElem_mem hi) hu).1
      have hR' : HeapReach H (rcSupp (bagAdd envData.bag R)) (envData.slots[i]'hi).name :=
        wi_reach_bagAdd_l (TwoZoneReach.root (by
          dsimp only [rcSupp, LkDecodeEnvData.bag]; exact hpos))
      have hup := wi_liveName_to_upNameAt hInv (by fperm hm) hR' hnm'
      exact ⟨nm', hkeq, hup.ne_zero, hup⟩
    have hUpQ : UpNameAt m nmPtr nm :=
      wi_liveName_to_upNameAt hInv (by fperm hm) (wi_reach_bagAdd_r hnmR) hnm
    refine ⟨envData.slots, kns, nm, _, hpow, hcapLt, hslLen, by fperm hmEnv, hUpQ, hMeta, ?_⟩
    cases hfs : lkEnvFindSlot envData.slots kns nm.hash nm (envData.cap - 1#64)
        (nm.hash &&& (envData.cap - 1#64)) envData.cap.toNat with
    | none => exact hQ 0#64 (Or.inl rfl)
    | some j =>
      have hbd : ∀ x : BitVec 64, (x &&& (envData.cap - 1#64)).toNat < envData.slots.length :=
        fun x => hslLen ▸ wi_bv64_and_mask_lt hcapPos hpow x
      have hlt0 : (nm.hash &&& (envData.cap - 1#64)).toNat < envData.slots.length :=
        hbd nm.hash
      obtain ⟨hj, hju⟩ := wi_envFindSlot_some_used envData.cap.toNat _ j hbd hlt0 hfs
      obtain ⟨_, ciV, _, _, hciV, _⟩ := hsnd (envData.slots[j]'hj) (List.getElem_mem hj) hju
      have hciPos := (wi_bagOfEnvSlots_pos (List.getElem_mem hj) hju).2
      have hciR : HeapReach H (rcSupp envData.bag) (envData.slots[j]'hj).cinfo :=
        TwoZoneReach.root (by dsimp only [rcSupp, LkDecodeEnvData.bag]; exact hciPos)
      dsimp only
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact hQ _ (Or.inr ⟨ciV, hciV, hciR⟩)

private theorem wi_sat_append_split {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e hm => h e (List.mem_append_left s2 hm), fun e hm => h e (List.mem_append_right s1 hm)⟩

private theorem wi_has_of_sat {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs} (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) :
    Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

private theorem wi_lkUnivRtCoreSpecs_nodup :
    (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
  have h1 : (lkCoreFullCertSpecs.map SpecEntry.name).Nodup := lkCoreFullCertSpecs_nodup
  have h2 : (lkUnivRtCoreExtraSpecs.map SpecEntry.name).Nodup := by
    change (["lk_nat_size_in_bytes", "lk_nat_to_u64_sat"] : List Sym).Nodup; decide
  have hdisj : ∀ nm ∈ lkCoreFullCertSpecs.map SpecEntry.name,
      nm ∉ lkUnivRtCoreExtraSpecs.map SpecEntry.name := by
    intro nm hmem hin
    have hin' : nm = "lk_nat_size_in_bytes" ∨ nm = "lk_nat_to_u64_sat" := by
      simpa [lkUnivRtCoreExtraSpecs] using hin
    rcases hin' with rfl | rfl
    · exact absurd hmem (by decide)
    · exact absurd hmem (by decide)
  rw [lkUnivRtCoreSpecsTable, List.map_append]
  exact List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩

private theorem wi_lkTcStateFullCertSpecs_nodup :
    (lkTcStateFullCertSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie lkTcStateFullCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkTcStateFullCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem wi_sfLowerExtraSpecs_nodup (Ψ : CodeSpecEnv) :
    ((sfLowerExtraSpecs Ψ).map SpecEntry.name).Nodup := by
  have h : (sfLowerExtraSpecs Ψ).map SpecEntry.name =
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

local macro "wi_mem_list" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem wi_extSem_l1 {semL2 : Env → Env} {Γ₀ : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (hxf : S.XFree) (hnot : nm ∉ lkSfTcEngineSccMod.fns.map Fn.name)
    (h : Γ₀.Has nm S) :
    (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has nm S := fun xs m Q X hs => by
  unfold extendSemEnv; rw [ite_eq_right hnot]
  exact h xs m Q (fun _ _ _ _ => False) (hxf xs m Q X (fun _ _ _ _ => False) hs)

private theorem wi_extSem_l2 {semL2 : Env → Env} {Γ₀ : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (hxf : S.XFree) (hmem : nm ∈ lkSfTcEngineSccMod.fns.map Fn.name)
    (h : (semL2 Γ₀).Has nm S) :
    (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has nm S := fun xs m Q X hs => by
  unfold extendSemEnv; rw [ite_eq_left hmem]
  exact h xs m Q (fun _ _ _ _ => False) (hxf xs m Q X (fun _ _ _ _ => False) hs)

private theorem wi_xfree_triv {as bs : List Ty} {P : Tup Val as → Mem 64 → Post bs → Prop} :
    Spec.XFree (fun xs m Q _ => P xs m Q) := fun _ _ _ _ _ h => h

private def wiL1NotInTcScc : List Sym :=
  [ "c0_mheap_malloc", "c0_mheap_free", "lk_is_scalar", "lk_obj_tag", "lk_ctor_get", "lk_inc"
  , "lk_dec", "lk_box", "lk_alloc_string", "lk_name_anon", "lk_name_eq", "lk_name_mk_str"
  , "lk_name_append_after", "lk_name_append_index_after", "lk_name_replace_prefix"
  , "lk_mk_rec_name", "lk_list_nil", "lk_list_len", "lk_list_cons"
  , "lk_level_zero", "lk_level_mk_param", "lk_level_lparams_to_levels", "lk_level_is_geq"
  , "lk_level_is_never_zero", "lk_level_normalizes_to_zero"
  , "lk_expr_has_mvar", "lk_expr_has_fvar", "lk_expr_has_loose_bvars", "lk_expr_binder_info"
  , "lk_expr_check_structural", "lk_expr_instantiate1", "lk_expr_eqv", "lk_expr_infer_implicit"
  , "lk_expr_mk_sort", "lk_expr_mk_const", "lk_expr_mk_app"
  , "lk_lctx_init", "lk_lctx_destroy", "lk_lctx_find_decl", "lk_lctx_get_type"
  , "lk_lctx_mk_cdecl_fresh", "lk_lctx_mk_pi", "lk_lctx_mk_lambda", "lk_ldecl_user_name"
  , "lk_ngen_init_kernel_fresh", "lk_ngen_destroy"
  , "lk_decl_kind", "lk_decl_is_unsafe_induct"
  , "lk_decl_induct_lparams", "lk_decl_induct_nparams", "lk_decl_induct_types"
  , "lk_indtype_name", "lk_indtype_type", "lk_indtype_ctors"
  , "lk_indtype_is_impredicative", "lk_indtype_is_k", "lk_indtype_has_projections"
  , "lk_indtype_has_eta", "lk_indtype_has_large_elim"
  , "lk_ctor_decl_name", "lk_ctor_decl_type", "lk_cinfo_lparams", "lk_cinfo_type"
  , "lk_cval_mk", "lk_ax_val_mk", "lk_induct_val_mk", "lk_induct_val_finish"
  , "lk_ctor_val_mk", "lk_ctor_val_set_unsafe", "lk_rec_rule_mk", "lk_rec_val_mk"
  , "lk_rec_val_finish", "lk_cinfo_mk_ax", "lk_cinfo_mk_induct", "lk_cinfo_mk_ctor"
  , "lk_cinfo_mk_rec", "lk_env_contains", "lk_env_find_rt", "lk_env_add_const"
  , "lk_env_erase", "lk_env_update_clean_induct_block" ]

private theorem wi_l1_disj_tcScc :
    (let l2 := lkSfTcEngineSccMod.fns.map Fn.name
     wiL1NotInTcScc.all (fun s => !l2.contains s)) = true := by rfl

private theorem wi_not_in_tcScc_of_mem {nm : Sym}
    (h : wiL1NotInTcScc.contains nm = true) :
    nm ∉ lkSfTcEngineSccMod.fns.map Fn.name := fun hm => by
  have h1 := List.all_eq_true.mp wi_l1_disj_tcScc nm (List.contains_iff_mem.mp h)
  have hc := List.contains_iff_mem.mpr hm
  simp only [hc, Bool.not_true] at h1; cases h1

private theorem wi_mem_tcScc {f : Fn} (hmem : f ∈ lkTcEngineOwn_fns)
    (h1 : (f.name != "lk_tc_set_err") = true) (h2 : (f.name == "lk_tc_unfold_definition") = false) :
    f ∈ lkSfTcEngineSccMod.fns := by
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hmem, h1⟩, ?_⟩)
  simp [h2]

private theorem wi_tcScc_has_clear_caches :
    "lk_tc_state_clear_caches" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
  List.mem_map.mpr ⟨lk_tc_state_clear_caches,
    wi_mem_tcScc (by simp [lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns]) rfl rfl, rfl⟩

private theorem wi_tcScc_has_tc_init :
    "lk_tc_init" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
  List.mem_map.mpr ⟨lk_tc_init,
    wi_mem_tcScc (by simp [lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns]) rfl rfl, rfl⟩

private theorem wi_tcScc_has_tc_destroy :
    "lk_tc_destroy" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
  List.mem_map.mpr ⟨lk_tc_destroy,
    wi_mem_tcScc (by simp [lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns]) rfl rfl, rfl⟩

private theorem wi_l2_ext_l1 {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hExt : (nm, as, bs) ∈ lkSfTcEngineSccMod.externs.map Extern.sig)
    (hNot : nm ∉ lkSfTcEngineSccMod.fns.map Fn.name)
    (h : Γ₀.Has nm S) (k : Nat) : (semAt Γ₀ k).Has nm S :=
  api.has_ext hExt hNot h

private theorem wi_dag_ge_two : 2 ≤ tcMemSafeDagConst 0 * (128 + 1) := by decide

public section

/-! ## 1. Read-Only `v2HeapInv` Env Lookup Adapters (`lk_env_contains`, `lk_env_find_rt`) -/

/-- Direct `lkSfEnvContainsLocalSpec → v2EnvContainsSpec` adapter (`0` extra hypotheses!). -/
theorem v2_envContains_of_local {xs m Q X} (h : v2EnvContainsSpec xs m Q X) :
    lkSfEnvContainsLocalSpec xs m Q X := by
  rcases xs with ⟨pool, envRaw, nmPtr, ⟨⟩⟩
  rcases h with ⟨rt, H, ext, R, nm, envData, F, hEnv, hnm, hnmR, hInv, hm, hQ⟩
  dsimp only [lkSfEnvContainsLocalSpec, lkCps]
  exact wi_v2_envFindLocal_aux hEnv hnm hnmR hInv hm fun ci _ => hQ _

/-- Direct `lkSfEnvFindRtLocalSpec → v2EnvFindRtSpec` adapter (`0` extra hypotheses!). -/
theorem v2_envFindRt_of_local {xs m Q X} (h : v2EnvFindRtSpec xs m Q X) :
    lkSfEnvFindRtLocalSpec xs m Q X := by
  rcases xs with ⟨rt, pool, envRaw, nmPtr, ⟨⟩⟩
  rcases h with ⟨H, ext, R, nm, envData, F, hEnv, hnm, hnmR, hInv, hm, hQ⟩
  dsimp only [lkSfEnvFindRtLocalSpec]
  exact wi_v2_envFindLocal_aux (pool := pool) (X := X) hEnv hnm hnmR hInv hm hQ

/-! ## 2. Layer-2 `SfL2BudgetApi` Discharge of `lk_tc_destroy` (`v2TcDestroySpec`) -/

/-- Lift real compiled `lk_tc_clear_err.body` (`lkTcClearErrExtCoreSpec`) into `semAt Γ₀ k`
(`1` step via `api.hstep`) from `Γ₀.Has "lk_dec" lkDecExtCoreSpec`. -/
theorem sfL2_has_tc_clear_err_extCore {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hDec : Γ₀.Has "lk_dec" lkDecExtCoreSpec)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_clear_err" lkTcClearErrExtCoreSpec := by
  have hmem : lk_tc_clear_err ∈ lkSfTcEngineSccMod.fns :=
    wi_mem_tcScc (by simp [lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns]) rfl rfl
  have hDecSig : ("lk_dec", [i64, i64], [i32]) ∈ lkSfTcEngineSccMod.externs.map Extern.sig :=
    List.contains_iff_mem.mp (by rfl)
  have hDecAt := wi_l2_ext_l1 api hDecSig (wi_not_in_tcScc_of_mem (by decide)) hDec
    (k - stepCost)
  intro xs m Q X hs
  exact api.hstep Γ₀ k lk_tc_clear_err hmem hfl hsc hmb xs m Q X
    (lk_tc_clear_err_extCore_wp _ hDecAt xs m Q X hs)

/-- Lift real compiled `lk_tc_destroy.body` (`lkTcDestroyFullExtSpec`) into `semAt Γ₀ k`
(`2` steps via `api.hstep`) from `Γ₀.Has "lk_dec" lkDecExtCoreSpec` and
`Γ₀.Has "lk_lctx_destroy" UnivV2SimpleIndSafeL1.lkLctxDestroyExtSpec`. -/
theorem sfL2_has_tc_destroy_fullExt {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hDec : Γ₀.Has "lk_dec" lkDecExtCoreSpec)
    (hLctxD : Γ₀.Has "lk_lctx_destroy" UnivV2SimpleIndSafeL1.lkLctxDestroyExtSpec)
    {k : Nat} (hfl : minFloor + stepCost ≤ k) (hsc : 2 * stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_destroy" lkTcDestroyFullExtSpec := by
  have hmem : lk_tc_destroy ∈ lkSfTcEngineSccMod.fns :=
    wi_mem_tcScc (by simp [lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns]) rfl rfl
  have hClr := sfL2_has_tc_clear_err_extCore api hDec (k := k - stepCost)
    (by omega) (by omega) (by omega)
  have hLcSig : ("lk_lctx_destroy", [i64, i64], []) ∈ lkSfTcEngineSccMod.externs.map Extern.sig :=
    List.contains_iff_mem.mp (by rfl)
  have hLcD := wi_l2_ext_l1 api hLcSig (wi_not_in_tcScc_of_mem (by decide)) hLctxD
    (k - stepCost)
  intro xs m Q X hs
  exact api.hstep Γ₀ k lk_tc_destroy hmem (by omega) (by omega) hmb xs m Q X
    (lk_tc_destroy_fullExt_wp _ hClr hLcD xs m Q X hs)

/-- Direct `semL2 Γ₀` discharge of `v2TcDestroySpec` via `sfL2_has_tc_destroy_fullExt` +
`v2_tcDestroy_of_fullExt` + `api.hsem` (`0` extra hypotheses beyond `hB`!). -/
theorem sfL2_has_v2_tc_destroy {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hDec : Γ₀.Has "lk_dec" lkDecExtCoreSpec)
    (hLctxD : Γ₀.Has "lk_lctx_destroy" UnivV2SimpleIndSafeL1.lkLctxDestroyExtSpec)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB) :
    (semL2 Γ₀).Has "lk_tc_destroy" v2TcDestroySpec := by
  have hkLe : minFloor + 2 * stepCost ≤ maxB := by
    have hmul : 2 * stepCost ≤ tcMemSafeDagConst 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost wi_dag_ge_two
    omega
  have hAt := sfL2_has_tc_destroy_fullExt api hDec hLctxD (k := minFloor + 2 * stepCost)
    (by omega) (by omega) hkLe
  intro xs m Q X hs
  exact api.hsem Γ₀ _ _ _ xs m Q X
    (api.hbmono Γ₀ (minFloor + 2 * stepCost) maxB hkLe _ _ _ xs m Q X
      (hAt xs m Q X (v2_tcDestroy_of_fullExt hs)))

/-! ## 3. `57 / 86` `v2SimpleIndL12ExternsOk` Discharge & Wired `MR 159` Total Safety -/

/-- **Unified `57 / 86` Discharge of `v2SimpleIndL12ExternsOk`:**
discharges `57` of the `86` extern `.Has` obligations directly from `sfMpzBoundLeCompiledEnv Ψ`,
`sfCanonΓL1 lkSfRtLiveMod ro`, and `SfL2BudgetApi` (`0` mocks, `0` new open structures!),
leaving ONLY the exact remaining `29` externs (`3` provably refutable in-place finishers + `4`
legacy `LkBaseWorld` alg specs + `13` `v2HeapInv` builders + `5` expr/lctx/ngen adapters + `4`
env/tc mutators) as plain theorem parameters! -/
theorem v2SimpleIndL12ExternsOk_wired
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
    (hMkCd : Γ₀.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hMkPi : Γ₀.Has "lk_lctx_mk_pi" v2LctxMkBindSpec)
    (hMkLam : Γ₀.Has "lk_lctx_mk_lambda" v2LctxMkBindSpec)
    (hNgInit : Γ₀.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec)
    (hCvalMk : Γ₀.Has "lk_cval_mk" v2CvalMkSpec)
    (hAxMk : Γ₀.Has "lk_ax_val_mk" v2AxValMkSpec)
    (hIndMk : Γ₀.Has "lk_induct_val_mk" v2InductValMkSpec)
    (hIndFin : Γ₀.Has "lk_induct_val_finish" v2InductValFinishSpec)
    (hCtorMk : Γ₀.Has "lk_ctor_val_mk" v2CtorValMkSpec)
    (hCtorUns : Γ₀.Has "lk_ctor_val_set_unsafe" v2CtorValSetUnsafeSpec)
    (hRuleMk : Γ₀.Has "lk_rec_rule_mk" v2RecRuleMkSpec)
    (hRecMk : Γ₀.Has "lk_rec_val_mk" v2RecValMkSpec)
    (hRecFin : Γ₀.Has "lk_rec_val_finish" v2RecValFinishSpec)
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
    (hEnvAdd : Γ₀.Has "lk_env_add_const" v2EnvAddConstSpec)
    (hEnvEr : Γ₀.Has "lk_env_erase" v2EnvEraseSpec)
    (hEnvCln : Γ₀.Has "lk_env_update_clean_induct_block" v2EnvCleanInductBlkSpec)
    (hTcClrC : (semL2 Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec) :
    v2SimpleIndL12ExternsOk (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀) := by
  have lift0 : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfMpzBoundLeCompiledEnv Ψ).Has nm S → Γ₀.Has nm S :=
    fun h xs m Q X hs => hΓ₀ _ _ _ xs m Q X (h xs m Q X hs)
  have liftL1 : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S → Γ₀.Has nm S :=
    fun h xs m Q X hs => hL1 _ _ _ xs m Q X (h xs m Q X hs)
  have hLLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfLowerCompiledEnv Ψ).Has nm S → Γ₀.Has nm S :=
    fun h => lift0 (sfMpzBoundLe_lift_asm (fun xs m Q X hs => Or.inl (Or.inl (h xs m Q X hs))))
  have hLCore : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkUnivRtCoreEnv.Has nm S → Γ₀.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inl (Or.inl (h xs m Q X hs))))
  have hLTc : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkTcStateFullCertEnv.Has nm S → Γ₀.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inr (h xs m Q X hs)))
  have hLEx : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfLowerExtraSpecs Ψ)).Has nm S → Γ₀.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hsatUniv : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self wi_lkUnivRtCoreSpecs_nodup
  obtain ⟨hsatFull, _⟩ := wi_sat_append_split hsatUniv
  obtain ⟨hF0, _⟩ := wi_sat_append_split hsatFull
  obtain ⟨hF1, _⟩ := wi_sat_append_split hF0
  obtain ⟨hF2, _⟩ := wi_sat_append_split hF1
  obtain ⟨hsatCore, _⟩ := wi_sat_append_split hF2
  obtain ⟨hC0, hsatStr⟩ := wi_sat_append_split hsatCore
  obtain ⟨hC1, hsatExpr⟩ := wi_sat_append_split hC0
  obtain ⟨hC2, hsatNmLv⟩ := wi_sat_append_split hC1
  obtain ⟨hsatMh, hsatLo⟩ := wi_sat_append_split hC2
  have hsatTc : lkTcStateFullCertEnv.Sat lkTcStateFullCertSpecs :=
    Env.Sat.ofTable_self wi_lkTcStateFullCertSpecs_nodup
  obtain ⟨ht0, _⟩ := wi_sat_append_split hsatTc
  obtain ⟨ht1, _⟩ := wi_sat_append_split ht0
  obtain ⟨ht2, _⟩ := wi_sat_append_split ht1
  obtain ⟨hsatEnv, _⟩ := wi_sat_append_split ht2
  obtain ⟨he0, _⟩ := wi_sat_append_split hsatEnv
  obtain ⟨he1, _⟩ := wi_sat_append_split he0
  obtain ⟨he2, _⟩ := wi_sat_append_split he1
  obtain ⟨_, hsatDecl⟩ := wi_sat_append_split he2
  have hsatEx : (Env.ofTable (sfLowerExtraSpecs Ψ)).Sat (sfLowerExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (wi_sfLowerExtraSpecs_nodup Ψ)
  have hGet := sfCanonΓL1_has_v2_getters ro hnd
  have hRec := sfCanonΓL1_has_v2_rec_lctx_lvl ro hnd
  have hDec0 : Γ₀.Has "lk_dec" lkDecExtCoreSpec :=
    hLEx (wi_has_of_sat hsatEx (by wi_mem_list sfLowerExtraSpecs))
  have hCons0 : Γ₀.Has "lk_list_cons" lkListConsExtSpec :=
    hLEx (wi_has_of_sat hsatEx (by wi_mem_list sfLowerExtraSpecs))
  have hMkSort0 : Γ₀.Has "lk_expr_mk_sort" lkExprMkSortExtSpec :=
    hLEx (wi_has_of_sat hsatEx (by wi_mem_list sfLowerExtraSpecs))
  have hMkConst0 : Γ₀.Has "lk_expr_mk_const" lkExprMkConstExtSpec :=
    hLEx (wi_has_of_sat hsatEx (by wi_mem_list sfLowerExtraSpecs))
  have hLvlNZ0 : Γ₀.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec :=
    hLCore (wi_has_of_sat hsatStr (by wi_mem_list lkCoreStrUpdatersSpecs))
  have hLvlAZ0 : Γ₀.Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec :=
    hLCore (wi_has_of_sat hsatStr (by wi_mem_list lkCoreStrUpdatersSpecs))
  have hLvlGeq0 : Γ₀.Has "lk_level_is_geq" lkLevelIsGeqLeSpec :=
    lift0 (sfMpzBoundLe_lift_extra (by wi_mem_list sfMpzBoundLeExtraSpecs))
  have hInst10 : Γ₀.Has "lk_expr_instantiate1" lkExprInstantiate1LeSpec :=
    lift0 (sfMpzBoundLe_lift_extra (by wi_mem_list sfMpzBoundLeExtraSpecs))
  have hEqv0 : Γ₀.Has "lk_expr_eqv" UnivTcCicUnifiedWpExprEq.lkExprEqvHeapSpec :=
    lift0 (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hExprEqvHeap)
  have hLctxD0 : Γ₀.Has "lk_lctx_destroy" UnivV2SimpleIndSafeL1.lkLctxDestroyExtSpec :=
    liftL1 hRec.2.2.2.2.2.2.2.2.2.1
  have hNgD0 : Γ₀.Has "lk_ngen_destroy" lkNgenDestroyExtSpec :=
    liftL1 (sfCanonΓL1_has_ngen_destroy_ext ro hnd)
  have hCont0 : Γ₀.Has "lk_env_contains" lkSfEnvContainsLocalSpec :=
    liftL1 (sfCanonΓL1_has_env_contains_local ro hnd)
  have hFindRt0 : Γ₀.Has "lk_env_find_rt" lkSfEnvFindRtLocalSpec :=
    hLEx (wi_has_of_sat hsatEx (by wi_mem_list sfLowerExtraSpecs))
  have hTcInitL2 : (semL2 Γ₀).Has "lk_tc_init" sfTcInitSpec := by
    have hkLe : minFloor + stepCost ≤ maxB := by
      have hmul : 2 * stepCost ≤ tcMemSafeDagConst 0 * (128 + 1) * stepCost :=
        Nat.mul_le_mul_right stepCost wi_dag_ge_two
      omega
    have hAt := sfL2_has_tc_init api hL1 hnd (k := minFloor + stepCost)
      (by omega) (by omega) hkLe
    exact fun xs m Q X hs => api.hsem Γ₀ _ _ _ xs m Q X
      (api.hbmono Γ₀ (minFloor + stepCost) maxB hkLe _ _ _ xs m Q X (hAt xs m Q X hs))
  have hTcDestL2 : (semL2 Γ₀).Has "lk_tc_destroy" v2TcDestroySpec :=
    sfL2_has_v2_tc_destroy api hDec0 hLctxD0 hB
  have L1 : ∀ {nm : Sym} {as bs : List Ty} {P : Tup Val as → Mem 64 → Post bs → Prop},
      wiL1NotInTcScc.contains nm = true →
      Γ₀.Has nm (fun xs m Q _ => P xs m Q) →
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has nm
        (fun xs m Q _ => P xs m Q) :=
    fun hnot h => wi_extSem_l1 wi_xfree_triv (wi_not_in_tcScc_of_mem hnot) h
  have L2 : ∀ {nm : Sym} {as bs : List Ty} {P : Tup Val as → Mem 64 → Post bs → Prop},
      nm ∈ lkSfTcEngineSccMod.fns.map Fn.name →
      (semL2 Γ₀).Has nm (fun xs m Q _ => P xs m Q) →
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀).Has nm
        (fun xs m Q _ => P xs m Q) :=
    fun hmem h => wi_extSem_l2 wi_xfree_triv hmem h
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨
      L1 (by decide) (hLCore (wi_has_of_sat hsatMh (by
        dsimp only [multiHeapSpecs]; apply List.mem_append_right; wi_mem_list mheapSpecs))),
      L1 (by decide) (hLCore (wi_has_of_sat hsatMh (by
        dsimp only [multiHeapSpecs]; apply List.mem_append_right; wi_mem_list mheapSpecs))),
      L1 (by decide) (hLCore (wi_has_of_sat hsatLo (by wi_mem_list lkCoreLeanObjSpecs))),
      L1 (by decide) (hLCore (wi_has_of_sat hsatLo (by wi_mem_list lkCoreLeanObjSpecs))),
      L1 (by decide) (hLCore (wi_has_of_sat hsatLo (by wi_mem_list lkCoreLeanObjSpecs))),
      L1 (by decide) (hLCore (wi_has_of_sat hsatLo (by wi_mem_list lkCoreLeanObjSpecs))),
      wi_extSem_l1 (fun _ _ _ _ _ h => h) (wi_not_in_tcScc_of_mem (by decide)) hDec0,
      L1 (by decide) (hLCore (wi_has_of_sat hsatLo (by wi_mem_list lkCoreLeanObjSpecs))),
      L1 (by decide) (hLCore (wi_has_of_sat hsatLo (by wi_mem_list lkCoreLeanObjSpecs))),
      L1 (by decide) (hLCore (wi_has_of_sat hsatNmLv (by wi_mem_list lkCoreNameLevelSpecs))),
      L1 (by decide) (hLCore (wi_has_of_sat hsatStr (by wi_mem_list lkCoreStrUpdatersSpecs))),
      L1 (by decide) (hLEx (wi_has_of_sat hsatEx (by wi_mem_list sfLowerExtraSpecs))),
      L1 (by decide) hAppAft,
      L1 (by decide) hAppIdx,
      L1 (by decide) hRepPfx,
      L1 (by decide) hMkRecNm,
      L1 (by decide) (hLCore (wi_has_of_sat hsatNmLv (by wi_mem_list lkCoreNameLevelSpecs))),
      L1 (by decide) (hLCore (wi_has_of_sat hsatStr (by wi_mem_list lkCoreStrUpdatersSpecs))),
      L1 (by decide)
        (fun xs m Q X hs => hCons0 xs m Q X
          (v2_listCons_of_ext (ElemReal := LiveNameIn) (fun hle h => liveNameIn_mono hle h) hs)),
      L1 (by decide)
        (fun xs m Q X hs => hCons0 xs m Q X
          (v2_listCons_of_ext (ElemReal := LiveLevelIn) (fun hle h => liveLevelIn_mono hle h) hs)),
      L1 (by decide)
        (fun xs m Q X hs => hCons0 xs m Q X
          (v2_listCons_of_ext
            (ElemReal := fun H p r => LkRecursorRule.Realizes H LkPersistMap.empty r p)
            (fun hle hr => by
              rcases hr with ⟨np, nfp, rp, hc, hnm, hnf, he⟩
              exact ⟨np, nfp, rp, lkTwoZoneCtor_mono hle.to_lkHeapMono hc,
                liveNameIn_mono hle hnm, lkNatTwoZone_mono hle.to_lkHeapMono hnf,
                liveExprIn_mono hle he⟩) hs))⟩
  · refine ⟨
      L1 (by decide) (hLCore (wi_has_of_sat hsatNmLv (by wi_mem_list lkCoreNameLevelSpecs))),
      L1 (by decide) hLvlMkP,
      L1 (by decide) hLp2Lvl,
      L1 (by decide) (fun xs m Q X hs => hLvlGeq0 xs m Q X (v2_levelIsGeq_of_le hs)),
      L1 (by decide) (fun xs m Q X hs => hLvlNZ0 xs m Q X (v2_levelIsNeverZero_of_core hs)),
      L1 (by decide) (fun xs m Q X hs => hLvlAZ0 xs m Q X (v2_levelNormToZero_of_core hs)),
      L1 (by decide) (hLCore (wi_has_of_sat hsatExpr (by wi_mem_list lkCoreExprReplaceSpecs))),
      L1 (by decide) (hLCore (wi_has_of_sat hsatExpr (by wi_mem_list lkCoreExprReplaceSpecs))),
      L1 (by decide) (hLCore (wi_has_of_sat hsatExpr (by wi_mem_list lkCoreExprReplaceSpecs))),
      L1 (by decide) (hLCore (wi_has_of_sat hsatExpr (by wi_mem_list lkCoreExprReplaceSpecs))),
      L1 (by decide) hChkStr,
      L1 (by decide) (fun xs m Q X hs => hInst10 xs m Q X (v2_exprInst1_of_le hs)),
      L1 (by decide) (fun xs m Q X hs => hEqv0 xs m Q X (v2_exprEqv_of_heap hs)),
      L1 (by decide) hInfImp,
      L1 (by decide) (fun xs m Q X hs => hMkSort0 xs m Q X (v2_exprMkSort_of_ext hs)),
      L1 (by decide) (fun xs m Q X hs => hMkConst0 xs m Q X (v2_exprMkConst_of_ext hs)),
      L1 (by decide) (hLEx (wi_has_of_sat hsatEx (by wi_mem_list sfLowerExtraSpecs))),
      L1 (by decide) (liftL1 (sfCanonΓL1_has_lctx_init ro hnd)),
      L1 (by decide) (fun xs m Q X hs => hLctxD0 xs m Q X (v2_lctxDestroy_of_ext hs)),
      L1 (by decide) (hLEx (wi_has_of_sat hsatEx (by wi_mem_list sfLowerExtraSpecs))),
      L1 (by decide) (liftL1 hRec.2.2.2.2.2.2.2.2.2.2.2.1),
      L1 (by decide) hMkCd,
      L1 (by decide) hMkPi,
      L1 (by decide) hMkLam,
      L1 (by decide) (liftL1 hGet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2),
      L1 (by decide) hNgInit,
      L1 (by decide) (fun xs m Q X hs => hNgD0 xs m Q X (v2_ngenDestroy_of_ext hs))⟩
  · refine ⟨
      L1 (by decide) (liftL1 (sfCanonΓL1_has_decl_kind ro hnd)),
      L1 (by decide) (liftL1 hGet.2.2.2.2.2.1),
      L1 (by decide) (liftL1 hGet.2.2.1),
      L1 (by decide) (liftL1 hGet.2.2.2.1),
      L1 (by decide) (liftL1 hGet.2.2.2.2.1),
      L1 (by decide) (liftL1 hGet.2.2.2.2.2.2.1),
      L1 (by decide) (liftL1 hGet.2.2.2.2.2.2.2.1),
      L1 (by decide) (liftL1 hGet.2.2.2.2.2.2.2.2.1),
      L1 (by decide) (liftL1 hGet.2.2.2.2.2.2.2.2.2.1),
      L1 (by decide) (liftL1 hGet.2.2.2.2.2.2.2.2.2.2.1),
      L1 (by decide) (liftL1 hGet.2.2.2.2.2.2.2.2.2.2.2.1),
      L1 (by decide) (liftL1 hGet.2.2.2.2.2.2.2.2.2.2.2.2.1),
      L1 (by decide) (liftL1 hGet.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      L1 (by decide) (liftL1 hGet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      L1 (by decide) (liftL1 hGet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      L1 (by decide) (hLTc (wi_has_of_sat hsatDecl (by wi_mem_list lkEnvDeclFullSpecs))),
      L1 (by decide)
        (lift0 (sfMpzBoundLe_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_cinfoType)),
      L1 (by decide) hCvalMk,
      L1 (by decide) hAxMk,
      L1 (by decide) hIndMk,
      L1 (by decide) hIndFin,
      L1 (by decide) hCtorMk,
      L1 (by decide) hCtorUns,
      L1 (by decide) hRuleMk,
      L1 (by decide) hRecMk,
      L1 (by decide) hRecFin,
      L1 (by decide) hCiAx,
      L1 (by decide) hCiInd,
      L1 (by decide) hCiCtor,
      L1 (by decide) hCiRec⟩
  · refine ⟨
      L1 (by decide) (fun xs m Q X hs => hCont0 xs m Q X (v2_envContains_of_local hs)),
      L1 (by decide) (fun xs m Q X hs => hFindRt0 xs m Q X (v2_envFindRt_of_local hs)),
      L1 (by decide) hEnvAdd,
      L1 (by decide) hEnvEr,
      L1 (by decide) hEnvCln,
      L2 wi_tcScc_has_clear_caches hTcClrC,
      L2 wi_tcScc_has_tc_init hTcInitL2,
      L2 wi_tcScc_has_tc_destroy hTcDestL2⟩

/-- **Wired `SimpleInductV2` Total Memory Safety (`lk_sf_v2_ad_add_inductive_wired_total_safe`):**
composes `v2SimpleIndL12ExternsOk_wired` (`57/86` discharged from compiled L1/L2 WPs!) straight
into MR 159's `lk_sf_v2_ad_add_inductive_total_safe` over `sfV2SimpleIndEnv` (`M = 0`, `fuel = 128`,
`XPost := False`, `0` leaks, `0` new open structures!). -/
theorem lk_sf_v2_ad_add_inductive_wired_total_safe
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env} (rt pool : BitVec 64)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    (hExit : v2Mr128CacheExitBridge rt pool)
    (hAppAft : Γ₀.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hAppIdx : Γ₀.Has "lk_name_append_index_after" v2NameAppendIdxAfterSpec)
    (hRepPfx : Γ₀.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkRecNm : Γ₀.Has "lk_mk_rec_name" v2MkRecNameSpec)
    (hLvlMkP : Γ₀.Has "lk_level_mk_param" v2LevelMkParamSpec)
    (hLp2Lvl : Γ₀.Has "lk_level_lparams_to_levels" v2LparamsToLevelsSpec)
    (hChkStr : Γ₀.Has "lk_expr_check_structural" v2ExprCheckStructSpec)
    (hInfImp : Γ₀.Has "lk_expr_infer_implicit" v2ExprInferImplicitSpec)
    (hMkCd : Γ₀.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hMkPi : Γ₀.Has "lk_lctx_mk_pi" v2LctxMkBindSpec)
    (hMkLam : Γ₀.Has "lk_lctx_mk_lambda" v2LctxMkBindSpec)
    (hNgInit : Γ₀.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec)
    (hCvalMk : Γ₀.Has "lk_cval_mk" v2CvalMkSpec)
    (hAxMk : Γ₀.Has "lk_ax_val_mk" v2AxValMkSpec)
    (hIndMk : Γ₀.Has "lk_induct_val_mk" v2InductValMkSpec)
    (hIndFin : Γ₀.Has "lk_induct_val_finish" v2InductValFinishSpec)
    (hCtorMk : Γ₀.Has "lk_ctor_val_mk" v2CtorValMkSpec)
    (hCtorUns : Γ₀.Has "lk_ctor_val_set_unsafe" v2CtorValSetUnsafeSpec)
    (hRuleMk : Γ₀.Has "lk_rec_rule_mk" v2RecRuleMkSpec)
    (hRecMk : Γ₀.Has "lk_rec_val_mk" v2RecValMkSpec)
    (hRecFin : Γ₀.Has "lk_rec_val_finish" v2RecValFinishSpec)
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
    (hEnvAdd : Γ₀.Has "lk_env_add_const" v2EnvAddConstSpec)
    (hEnvEr : Γ₀.Has "lk_env_erase" v2EnvEraseSpec)
    (hEnvCln : Γ₀.Has "lk_env_update_clean_induct_block" v2EnvCleanInductBlkSpec)
    (hTcClrC : (semL2 Γ₀).Has "lk_tc_state_clear_caches" v2TcClearCachesSpec) :
    (sfV2SimpleIndEnv ro Ψ (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ₀)).Has
      "lk_sf_v2_ad_add_inductive" (lkSfV2AdAddInductiveSpec rt pool) :=
  lk_sf_v2_ad_add_inductive_total_safe api ro Ψ rt pool hΓ₀ hB hExit
    (v2SimpleIndL12ExternsOk_wired api ro Ψ hΓ₀ hL1 hnd hB hAppAft hAppIdx hRepPfx hMkRecNm
      hLvlMkP hLp2Lvl hChkStr hInfImp hMkCd hMkPi hMkLam hNgInit hCvalMk hAxMk hIndMk hIndFin
      hCtorMk hCtorUns hRuleMk hRecMk hRecFin hCiAx hCiInd hCiCtor hCiRec hEnvAdd hEnvEr hEnvCln
      hTcClrC)

end

#assert_std3 v2_envContains_of_local
#assert_std3 v2_envFindRt_of_local
#assert_std3 sfL2_has_tc_clear_err_extCore
#assert_std3 sfL2_has_tc_destroy_fullExt
#assert_std3 sfL2_has_v2_tc_destroy
#assert_std3 v2SimpleIndL12ExternsOk_wired
#assert_std3 lk_sf_v2_ad_add_inductive_wired_total_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd
