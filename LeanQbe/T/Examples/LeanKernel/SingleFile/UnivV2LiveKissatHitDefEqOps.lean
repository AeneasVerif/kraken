/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyInst
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeStrLit2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundScc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Live Kissat HIT DefEq Vector, Instantiation, & Env Ops
(`SingleFile/UnivV2LiveKissatHitDefEqOps`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Cache-preserving exact-RC primitives over `khdInvInf` for `lk_expr_instantiate_lparams`,
`lk_expr_instantiate_rev`, `lk_tc_u64_vec_{alloc,fill_fwd,fill_rev,free}`, `lk_env_is_quot_init`,
`lk_tc_is_quot_name`, `lk_env_find_rt`, `lk_tc_is_nat_succ`, and `lk_apply_rev_args`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqOps

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap (MultiHeapInv)
open LeanQbe.T.LeanLCNF.Runtime.Ref (limbLenNat)
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open Env.Spec
open TypeChecker.Spec
open TypeChecker.EngineProofs (lkTypeCheckerMem)
open TypeChecker.EngineWpState (lkTcU64VecFillFwdSpec lkTcU64VecFillRevSpec)
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open Kernel Wp FullWpCanon FullWpL2Api
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivTcCicEnvWpBase (lkEnvLiveMem_to_sfIsQuotInit liveCtor_sep)
open UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf
   lkTwoZoneExt_unpack_mh)
open UnivTcCicEnvWpCtors (lkExprMkAppExtSpec lkExprMkLitExtSpec lkLitMkExtSpec)
open UnivTcCicEnvWpFreshRc (lkExprLitData_eq_data)
open UnivTcCicEnvWpMaps (lkApplyRevArgsLiveLoop)
open UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rcFull heapReach_mono_root heapReach_of_heapLeOn bufA bufF BufTok u64VecMem
   array64_frame_rd64)
open UnivAlgExprWpBase (rcAddList)
open UnivAlgExprWpInstCore (lkExprMaxSubMDataDepth lkListMaxMDataDepth LkExprListLiveBvr)
open UnivTcWhnfDeepWpInstBase (allocMapUnion lkEnvLiveMemCov_to_liveMem)
open UnivTcDefEqDeltaWpBase
  (LkLiveObjAtH LiveLevelsIn liveLevelsIn_mono liveExprIn_liveObjAtH liveExprIn_lkObjTagSpec
   liveCtor_ctorGetSpec lkExprTag)
open UnivTcMemSafeLowerBase (sfMs_has_applyRevArgs)
open UnivTcTotalTermBase
  (SfTcMemSafeCfg MsStep msStep_refl RcReachMs lkExprGetAppFn liveExprIn_msStep
   liveExprIn_ne_zero)
open UnivTcTotalTermEnv (msLocRc AllocFramedIn)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe lkAlgHeapInvLe_of_freshMpzStep)
open UnivAlgNatRecWpRec (lkAlg_isQuotName_live)
open UnivAlgNatRecWpMpzAdd (lkAlg_natSub_twoZoneExt)
open UnivTcFullAssemblyWpBase
  (sfAssemblyCore_whnfRecCompiledSpecs sfAssemblyCore_extraCompiledSpecs)
open UnivMpzBoundLeBase
open UnivMpzBoundLeCache (lkLiveHeapInv_of_sub)
open UnivMpzBoundLeStrLit2 (lkTwoZoneExt_liveLit_to_hashAt_le)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckDisj5)
open UnivMpzBoundLeNats
  (liveNatIn_to_natsBound liveExprIn_to_natsBound liveExprIn_natsBound_mpzOnReach
   lkHeapMpzBoundWfOnReach_rcAdd1)
open UnivMpzBoundLeCoreOps
  (lkAlgLe_inc lkAlgLe_insert_fresh_steal lkAlgLe_exprMkApp_step)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeInstCore (lkExprInstantiateRevLeSpec)
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_extra
  sfMpzBoundLe_lift_full sfMpzBoundLe_lift_totalTerm sfMpzBoundLeExtraSpecs)
open UnivMpzBoundLePart1Cache (liveExprIn_of_strictSub)
open UnivMpzBoundLePart4 (msReach_envFindLocal_spec)
open UnivLeafQuotSafeBase (sfCanonΓL1_has_env_is_quot_init)
open UnivLeafQuotSafeWitness (lkSfRtLiveMod_fns_nodup)
open UnivV2Tc4Part2PolyRel (v2ExprInstRel v2ExprInstRel_natsBound)
open UnivV2Tc4Part2PolyExprBase (lkExprInstantiateLParamsPinLeSpec)
open UnivV2Tc4Part2PolyInst (v2Tc4_sfCanonΓL1_has_expr_inst_lparams_pin)
open UnivV2LiveKissatHitDefEqBase
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LiveKissatHitDefEqOps leaked arch imports: {arch.toList}"

local macro "mem_extra_idx_do" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

/-! ## 0. Private Helpers (MData Depth, Vec Memory, Literal Ctors, & App Spine) -/

private theorem khdo_sfCanonΓL1_le_Γ1b (ro : RoState) (Ψ1b : CodeSpecEnv) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro)
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) := by
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have hdom1 : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa only [List.append_nil] using
      envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
  have hx1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have hNotLive : ∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name := by
    intro nm hnm hlive
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlive
    have h1 := List.all_eq_true.mp hD.1.1.1.2 f.name hnm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    have h2 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
      (List.contains_iff_mem.mp (List.mem_filter.mp hf).2)
    rw [h1.1] at h2; cases h2
  exact foldFnEnv_le hx1 hdom1 (listNodup_nodup hD.1.1.1.1.1.2) hNotLive

private theorem khdo_maxSubMData_le_M {M : Nat} {H : LkHeapMap}
    (hmd : ∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ M) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e → lkExprMaxSubMDataDepth e ≤ M
  | _, .app _ _, ⟨_, _, _, hf, ha⟩ =>
    Nat.max_le.mpr ⟨khdo_maxSubMData_le_M hmd hf, khdo_maxSubMData_le_M hmd ha⟩
  | _, .lam _ _ _ _, ⟨_, _, _, _, _, ht, hb⟩
  | _, .forallE _ _ _ _, ⟨_, _, _, _, _, ht, hb⟩ =>
    Nat.max_le.mpr ⟨khdo_maxSubMData_le_M hmd ht, khdo_maxSubMData_le_M hmd hb⟩
  | _, .letE _ _ _ _ _, ⟨_, _, _, _, _, _, ht, hv, hb⟩ =>
    Nat.max_le.mpr ⟨khdo_maxSubMData_le_M hmd ht,
      Nat.max_le.mpr ⟨khdo_maxSubMData_le_M hmd hv, khdo_maxSubMData_le_M hmd hb⟩⟩
  | _, .mdata _ _, he => by
    have h1 := hmd _ _ he
    rcases he with ⟨_, _, _, _, he'⟩
    exact Nat.max_le.mpr ⟨h1, khdo_maxSubMData_le_M hmd he'⟩
  | _, .proj _ _ e', ⟨_, _, _, _, _, _, he'⟩ =>
    khdo_maxSubMData_le_M (e := e') hmd he'
  | _, .bvar _, _ | _, .fvar _, _ | _, .mvar _, _
  | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => Nat.zero_le _

private theorem khdo_bv64_shl3_toNat {n : BitVec 64} (hle : n.toNat ≤ 0x01000000) :
    (n <<< (3 : Nat)).toNat = 8 * n.toNat := by
  rw [BitVec.toNat_shiftLeft]; have h8 : 2 ^ 3 = 8 := rfl
  rw [Nat.shiftLeft_eq, h8, Nat.mod_eq_of_lt (by omega)]; omega

private theorem khdo_region_to_u64Vec {p : BitVec 64} {n capB : Nat} {m : Mem 64}
    (hle : 8 * n ≤ capB) (hlt : capB < 2 ^ 64) (hr : region p capB m) :
    ∃ ptrs : List (BitVec 64), ptrs.length = n ∧ u64VecMem p capB ptrs m := by
  have hsp := region_split_at (p := p) (a := 8 * n) (b := capB) hle (by omega)
  rw [hsp] at hr
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hr
  obtain ⟨ptrs, hlen, harr⟩ := region_to_array64 n (by omega) hm1
  refine ⟨ptrs, hlen, ?_⟩
  unfold u64VecMem; rw [hlen]; exact sep_iff.mpr ⟨m1, m2, hu, hd, harr, hm2⟩

private theorem khdo_u64Vec_to_region {p : BitVec 64} {capB : Nat} {ptrs : List (BitVec 64)}
    {m : Mem 64} (h8 : 8 * ptrs.length ≤ capB) (hlt : capB < 2 ^ 64)
    (hv : u64VecMem p capB ptrs m) :
    region p capB m := by
  unfold u64VecMem at hv
  rw [RegionBytes.array64_eq_bytes p ptrs (by omega)] at hv
  obtain ⟨m1, m2, hu, hd, hm1, tail, htl, hm2Eq⟩ := sep_iff.mp hv
  have hlenB : (bytesOf (t := i64) ptrs).length = 8 * ptrs.length := by rw [bytesOf_length]; rfl
  have hbs : bytes p (bytesOf (t := i64) ptrs ++ tail) m :=
    bytes_append_imp_len p _ tail (8 * ptrs.length) hlenB (by omega) m
      (sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2Eq.symm⟩)
  exact ⟨bytesOf (t := i64) ptrs ++ tail, by rw [List.length_append, hlenB, htl]; omega, hbs.symm⟩

private theorem khdo_liveExpr_appSpine_exact {rt : BitVec 64} {R_env R : BitVec 64 → Nat}
    {H : LkHeapMap} {mSp : Mem 64} (hinv : LkLiveHeapInv rt H mSp) :
    ∀ {e : BitVec 64} {eE : LkExpr},
      LiveExprIn H e eE → RcReachMs R_env R H e →
      ∃ (hd : BitVec 64) (revArgs : List (BitVec 64)),
        revArgs.length = lkExprAppNumArgs eE ∧
        TypeChecker.EngineWpState.lkAppRevArgsMem mSp e hd revArgs ∧
        LiveExprIn H hd (lkExprGetAppFn eE) ∧ RcReachMs R_env R H hd ∧
        ∀ p ∈ revArgs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p
  | e, .app fE aE, he, hRe => by
    obtain ⟨fp, ap, hc, hf, ha⟩ := he
    have hRf : RcReachMs R_env R H fp := UnivTcTotalTermBase.rcReachMs_child_ctor hRe hc (by simp)
    have hRa : RcReachMs R_env R H ap := UnivTcTotalTermBase.rcReachMs_child_ctor hRe hc (by simp)
    obtain ⟨hd, rest, hlen, hsp, hhd, hRhd, hall⟩ := khdo_liveExpr_appSpine_exact hinv hf hRf
    obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil,
      show e + 8#64 + 8 = e + 16#64 by rw [BitVec.add_assoc]; rfl] at hmC
    refine ⟨hd, ap :: rest, by simp [lkExprAppNumArgs, hlen],
      ⟨fp, _, _, by fperm hmC, by fperm hmC, hsp⟩, hhd, hRhd, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · exact ⟨aE, ha, hRa⟩
    · exact hall p htl
  | e, .bvar i, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .fvar id, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .mvar id, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .sort u, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .const nm us, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .lam nm d b bi, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .forallE nm d b bi, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .letE nm t v b nd, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .lit l, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .mdata md c, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .proj sn idx c, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩

private theorem khdo_array64_dom_eq :
    ∀ {p : BitVec 64} {xs ys : List (BitVec 64)} {m1 m2 : Mem 64},
      xs.length = ys.length → array64 p xs m1 → array64 p ys m2 → ∀ q, q ∈ m1 ↔ q ∈ m2
  | _, [], [], m1, m2, _, h1, h2 => by
    simp only [array64_nil] at h1 h2; rw [emp_iff.mp h1, emp_iff.mp h2]; exact fun _ => Iff.rfl
  | _, _ :: _, [], _, _, hl, _, _ => by simp at hl
  | _, [], _ :: _, _, _, hl, _, _ => by simp at hl
  | p, _ :: xs, _ :: ys, _, _, hl, h1, h2 => by
    simp only [array64_cons] at h1 h2
    obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp h1
    obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp h2
    have hdomA : ∀ z, z ∈ a1 ↔ z ∈ a2 := fun z => by
      have e1 : a1 = (scalarToBytes i64 _).At p := ha1.symm
      have e2 : a2 = (scalarToBytes i64 _).At p := ha2.symm
      rw [e1, e2, mem_At_iff, mem_At_iff, scalarToBytes_length, scalarToBytes_length]
    have hdomB := khdo_array64_dom_eq (by simpa using hl) hb1 hb2
    intro q
    exact Std.ExtHashMap.mem_union_iff.trans ((or_congr (hdomA q) (hdomB q)).trans
      Std.ExtHashMap.mem_union_iff.symm)

private theorem khdo_ctor_obj_wf_cs {tag nObj nSc cap : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} (ht : tag ≤ lkMaxCtorTag) (ho : objs.length = nObj)
    (hon : nObj ≤ lkMaxCtorNumObjs) (hs : sc.length = nSc) (hSc8 : nSc % 8 = 0)
    (hcsLt : 8 + nObj * 8 + nSc < 65536) (hge : 8 + nObj * 8 + nSc ≤ cap) (hle : cap ≤ 2 ^ 64) :
    (LkObjPayload.ctor objs sc).Wf (lkMkCtorHdr tag nObj nSc) cap ∧
    LkObjCsSzWf ⟨lkMkCtorHdr tag nObj nSc, cap, .ctor objs sc⟩ ∧
    (lkMkCtorHdr tag nObj nSc).rc = 1#32 ∧ (lkMkCtorHdr tag nObj nSc).rc ≠ 0#32 ∧
    (lkMkCtorHdr tag nObj nSc).tag.toNat = tag ∧ (lkMkCtorHdr tag nObj nSc).other.toNat = nObj := by
  have ht256 : tag < 256 := Nat.lt_of_le_of_lt ht (by decide)
  have ho256 : nObj < 256 := Nat.lt_of_le_of_lt hon (by decide)
  have hal : lkCtorAlignedSize nObj nSc = 8 + nObj * 8 + nSc := by
    unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; omega
  have h1 : (lkMkCtorHdr tag nObj nSc).tag.toNat = tag := by
    simp [lkMkCtorHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht256]
  have h2 : (lkMkCtorHdr tag nObj nSc).other.toNat = nObj := by
    simp [lkMkCtorHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho256]
  have h3 : (lkMkCtorHdr tag nObj nSc).csSz.toNat = 8 + nObj * 8 + nSc := by
    simp only [lkMkCtorHdr, hal, ite_eq_left hcsLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcsLt]
  refine ⟨⟨h1.symm ▸ ht, h2.trans ho.symm, ho.symm ▸ hon, by rw [ho, hs]; exact hge, hle⟩,
    fun _ _ hp => by
      cases hp; exact ⟨by rw [ho, hs, h3]; exact Nat.le_refl _, by rw [h3]; exact hge⟩,
    rfl, by simp [lkMkCtorHdr], h1, h2⟩

private theorem khdo_pay_ctor1 (p a : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [a] []).atPtr p cap =
      (cell64 (p + 8#64) a ⋆ region (p + 16#64) (cap - 16)) := by
  simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, array64_cons, array64_nil,
    bytes_nil, sep_emp, show 8 + 1 * 8 + 0 = 16 from rfl]

private theorem khdo_pay_ctor1_u64 (p a v : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [a] (scalarToBytes i64 v)).atPtr p cap =
      (cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) v ⋆ region (p + 24#64) (cap - 24)) := by
  have hlen : (scalarToBytes i64 v).length = 8 := by rw [scalarToBytes_length]; rfl
  simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, hlen, array64_cons, array64_nil,
    sep_emp, show p + BitVec.ofNat 64 (8 + 1 * 8) = p + 16#64 from rfl,
    show 8 + 1 * 8 + 8 = 24 from rfl]
  rfl

private theorem khdo_liveExprIn_no_emptySc {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    {objs : List (BitVec 64)} (hpay : eo.pay = .ctor objs []) (e : LkExpr)
    (he : LiveExprIn (H.insert p eo) p e) : False := by
  have hne : ∀ tag os sc, LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p tag os sc →
      sc ≠ [] → False := fun tag os sc hc hsc => by
    rcases hc with ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hpe, _⟩⟩
    · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho
      subst ho; rw [hpay] at hp; cases hp; exact hsc rfl
    · cases hpe
  have hlen8 : ∀ v : BitVec 64, scalarToBytes i64 v ≠ [] := fun v h => by
    have := congrArg List.length h; rw [scalarToBytes_length] at this; cases this
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact hne _ _ _ hc (hlen8 _)
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact hne _ _ _ hc (hlen8 _)
  | lam _ _ _ _ | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact hne _ _ _ hc (by intro h; simp at h)
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact hne _ _ _ hc (hlen8 _)
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact hne _ _ _ hc (by intro h; simp at h)

private theorem khdo_nat_lt_pow64_limbLenNat (n : Nat) : n < 2 ^ (64 * limbLenNat n) := by
  unfold limbLenNat
  by_cases hn0 : n = 0
  · simp [hn0]
  · rw [ite_eq_right hn0]
    have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have h2 : n.log2 + 1 ≤ 64 * (n.log2 / 64 + 1) := by omega
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)

private theorem khdo_limbLenNat_le_of_lt {n k : Nat} (hlt : n < 2 ^ (64 * k)) :
    limbLenNat n ≤ k := by
  unfold limbLenNat
  by_cases hn0 : n = 0
  · simp [hn0]
  · rw [ite_eq_right hn0]
    have hlog : n.log2 < 64 * k := (Nat.log2_lt hn0).mpr hlt
    omega

private theorem khdo_limbLenNat_mono {a b : Nat} (hle : a ≤ b) : limbLenNat a ≤ limbLenNat b :=
  khdo_limbLenNat_le_of_lt (Nat.lt_of_le_of_lt hle (khdo_nat_lt_pow64_limbLenNat b))

private theorem khdo_litMk_nat {M : Nat} {rt val : BitVec 64} {n : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgHeapInvLe M H (rcAdd1 R val)) (hn : LiveNatIn H val n)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLitIn H' r (.natVal n)) → Q (r, ()) m') :
    lkLitMkExtSpec 0 (rt, val, ()) m Q X := by
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact lkAlgLe_dec hFr hSt hm1Ext fun _ H' m' hle' _ hSt' hm' =>
      hQ 0#64 H' m' hle' (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h16, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj := { hdr := lkMkCtorHdr 0 1 0, cap := cap, pay := .ctor [val] [] }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      khdo_ctor_obj_wf_cs (tag := 0) (nObj := 1) (nSc := 0) (cap := cap) (objs := [val]) (sc := [])
        (by decide) rfl (by decide) rfl (by decide) (by decide) h16 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [khdo_pay_ctor1]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hlit : LiveLitIn (H.insert p eo) p (.natVal n) :=
      ⟨val, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveNatIn_mono hle0 hn⟩
    have hStL : LkAlgHeapInvLe M H (rcAddList R [val]) := by simpa [rcAddList] using hSt
    have hnLive : LkLiveObjAtH H val := by
      rcases hn with (⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp', _⟩
      · exact Or.inr (Or.inl (by
          unfold isTaggedScalar lkBox; simp only [bne_iff_ne]
          intro h; have h0 := congrArg (fun x : BitVec 64 => x.getLsbD 0) h; simp at h0))
      · exact Or.inr (Or.inr ⟨_, ho⟩)
      · cases hp'
    obtain ⟨_, hSt'⟩ := lkAlgLe_insert_fresh_steal hStL hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ h => by cases h) heoCs
      (fun c hc => by simp at hc; subst hc; exact hnLive)
      fun e he => False.elim (khdo_liveExprIn_no_emptySc (eo := eo) rfl e he)
    exact hQ p (H.insert p eo) m' hle0.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle0, hlit⟩

private theorem khdo_exprMkLit {M : Nat} {rt lit : BitVec 64} {l : LkLiteral}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgHeapInvLe M H (rcAdd1 R lit)) (hl : LiveLitIn H lit l)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.lit l)) → Q (r, ()) m') :
    lkExprMkLitExtSpec (rt, lit, ()) m Q X := by
  have hAt : Core.ProofsReplaceUpdaters.lkLitHashAt lit l.hash m :=
    lkTwoZoneExt_liveLit_to_hashAt_le hm hSt.2.2.2.2.1 hl
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨l.hash, regs, live, rm, R0, hAt, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact lkAlgLe_dec hFr hSt hm1Ext fun _ H' m' hle' _ hSt' hm' =>
      hQ 0#64 H' m' hle' (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h24, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 9 1 8, cap := cap,
        pay := .ctor [lit] (scalarToBytes i64 (LkExpr.lit l).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      khdo_ctor_obj_wf_cs (tag := 9) (nObj := 1) (nSc := 8) (cap := cap) (objs := [lit])
        (sc := scalarToBytes i64 (LkExpr.lit l).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) (by decide) h24 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [khdo_pay_ctor1_u64, ← lkExprLitData_eq_data l]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hexpr : LiveExprIn (H.insert p eo) p (.lit l) :=
      ⟨lit, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveLitIn_mono hle0 hl⟩
    have hStL : LkAlgHeapInvLe M H (rcAddList R [lit]) := by simpa [rcAddList] using hSt
    have hlLive : LkLiveObjAtH H lit := by
      cases l with
      | natVal _ | strVal _ =>
        rcases hl with ⟨_, hc, _⟩
        exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩)) (fun ⟨_, hp, _⟩ => nomatch hp)
    obtain ⟨_, hSt'⟩ := lkAlgLe_insert_fresh_steal hStL hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ h => by cases h) heoCs
      (fun c hc => by simp at hc; subst hc; exact hlLive)
      fun e he => by
        have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
          by_cases hqp : q = p
          · subst hqp; exact ⟨hp0, hpNs⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
        have heq := lkExpr_realizes_det (lkHeapWf_twoZoneWf hwf') he hexpr
        subst heq; exact ⟨Nat.zero_le _, trivial⟩
    exact hQ p (H.insert p eo) m' hle0.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle0, hexpr⟩

/-! ## 1. Cache-Preserving Instantiation, Vector, Env, & App-Spine Primitives -/

public section

theorem khd_instLParams_empty_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ1b : CodeSpecEnv} {kB : Nat}
    {cfg rawBase extInv P_inf H R A F d kf e eE ps vs m} {Q : Post [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPm : khdPinfMono P_inf)
    (hm : khdInvInf cfg rawBase extInv P_inf H R A F d kf m)
    (he : LiveExprIn H e eE) (hps : LiveLpsIn H ps []) (hvs : LiveLevelsIn H vs [])
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      khdInvInf cfg rawBase extInv P_inf H' (if r = 0#64 then R else rcAdd1 R r) A F d kf m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ v2ExprInstRel [] [] eE rE) → Q (r, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) kB
      "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, e, ps, vs, ()) m Q (fun _ _ _ _ => False) := by
  have hExtMem : ("lk_expr_instantiate_lparams", [i64, i64, i64, i64, i64], [i64]) ∈
      lkSfTcEngineSccMod.externs.map Extern.sig := List.mem_of_elem_eq_true (by t_kernel_rfl)
  have hNotScc : "lk_expr_instantiate_lparams" ∉ lkSfTcEngineSccMod.fns.map Fn.name := by
    have hchk : (lkSfTcEngineSccMod.fns.map Fn.name).elem "lk_expr_instantiate_lparams" = false :=
      by t_kernel_rfl
    intro hm0; rw [List.elem_eq_true_of_mem hm0] at hchk; cases hchk
  have hHas : (semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) kB).Has
      "lk_expr_instantiate_lparams" lkExprInstantiateLParamsPinLeSpec :=
    api.has_ext hExtMem hNotScc fun xs m0 Q0 X0 hs =>
      khdo_sfCanonΓL1_le_Γ1b ro Ψ1b _ _ _ xs m0 Q0 X0
        (v2Tc4_sfCanonΓL1_has_expr_inst_lparams_pin ro xs m0 Q0 X0 hs)
  refine hHas _ _ _ _ ?_
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hRc0 : LkAlgHeapInvLe cfg.M H_real R_tot0 :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hFrRest : LkExtFramed (allocMapUnion A_base A)
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF) :=
    msReachEx_extFramed hRaw (extFramed hmExt) hcsWf hFr
  have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) he
  have hpsR := liveLpsIn_mono (lkHeapStrictSub_le hSub) hps
  have hvsR := liveLevelsIn_mono (lkHeapStrictSub_le hSub) hvs
  have heNb := liveExprIn_to_natsBound hSub.2.1 he
  refine ⟨cfg.M, H_real, R_tot0, allocMapUnion A_base A, _, eE, [], [],
    hFrRest, hRc0, heR, hpsR, hvsR, (fun _ h => nomatch h), heNb,
    (fun _ h => nomatch h), (fun _ h => nomatch h), hmem, fun r H_real' m' hpin hRc' hm' hr => ?_⟩
  have hle : LkHeapLeOn (HeapReach H_real (rcSupp R_tot0)) H_real H_real' := hpin.1.to_on
  have hEq : (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r) =
      fun q => R_loc q + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) q := by
    by_cases hr0 : r = 0#64
    · simp [hr0, R_tot0]
    · simp only [hr0, ↓reduceIte]; exact khd_rcAdd1_eq R_loc cfg.R_env R r
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) :=
    lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
  have hB' : LkHeapMpzBoundWfOnReach H_real'
      (rcSupp (fun q => R_loc q + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) q)) := by
    have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hRc'.1 hnd hLive hB0 (fun _ h => h) hle
      hRc'.2.2.2.2.1
    by_cases hr0 : r = 0#64
    · simp only [hr0, ↓reduceIte]; exact hBbase
    · simp only [hr0, ↓reduceIte]
      obtain ⟨rE, hrE, hrel⟩ := hr hr0
      have hrNb := v2ExprInstRel_natsBound (fun _ h => False.elim (List.not_mem_nil h)) heNb hrel
      have hBr := liveExprIn_natsBound_mpzOnReach hRc'.1 hRc'.2.2.2.2.1 hrE
        (hRc'.2.2.1 r _ hrE).2 hrNb
      rw [← khd_rcAdd1_eq R_loc cfg.R_env R r]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase hBr
  let H_sub' := lkHeapReachPart H_real'
    (rcSupp (fun q => R_loc q + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) q))
  have hSub' := lkHeapReachPart_strictSub hB'
  have hst' : MsStep cfg.R_env R H H_sub' :=
    lkHeapStrictSub_msStep hSub hle fun q hq => by
      by_cases hr0 : r = 0#64
      · simp only [hr0, ↓reduceIte]; dsimp only [rcSupp] at hq ⊢; omega
      · simp only [hr0, ↓reduceIte]; dsimp only [rcSupp, rcFull, rcAdd1] at hq ⊢; split <;> omega
  refine hQ r H_sub' m' (msStep_mask hst')
    (khd_repack_sameCs extMono hPm hC hP hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC
      hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hle
      (by rw [← hEq]; exact hRc') hSub' hm') fun hr0 => ?_
  obtain ⟨rE, hrE, hrel⟩ := hr hr0
  have hrReach : HeapReach H_real'
      (rcSupp (fun q => R_loc q + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) q)) r :=
    TwoZoneReach.root (by rw [ite_eq_right hr0]; unfold rcSupp rcFull rcAdd1; simp; omega)
  exact ⟨rE, liveExprIn_of_strictSub hSub' hrReach hrE, hrel⟩

theorem khd_instRev_const_ok {cfg rawBase extInv P_inf Ψ H R A F d k e tyNm data capB ptrs cnt m}
    {Q : Post [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPm : khdPinfMono P_inf)
    (hm : khdInvInf cfg rawBase extInv P_inf H R (bufA A data capB) (bufF data capB ptrs F) d k m)
    (hd0 : data ≠ 0#64) (hplen : ptrs.length ≤ 0x01000000)
    (he : LiveExprIn H e (.const tyNm []))
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE)
    (hcnt : cnt.toNat = ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      khdInvInf cfg rawBase extInv P_inf H' (if r = 0#64 then R else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.const tyNm [])) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_instantiate_rev" [i64, i64, i64, i64] [i64]
      (cfg.rt, e, cnt, data + 0#64 * 8#64, ()) m Q (fun _ _ _ _ => False) := by
  have hZ : data + 0#64 * 8#64 = data := by simp
  rw [hZ]
  apply sfMpzBoundLe_lift_extra (S := lkExprInstantiateRevLeSpec) (by mem_extra_idx_do 22)
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hRc0 : LkAlgHeapInvLe cfg.M H_real R_tot0 :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hFrRest : LkExtFramed (allocMapUnion A_base (bufA A data capB))
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF) :=
    msReachEx_extFramed hRaw (extFramed hmExt) hcsWf hFr
  have hmF_save := hmF
  rw [bufF, ite_eq_right hd0] at hmF
  obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
  unfold u64VecMem at hmV
  obtain ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩ := sep_iff.mp hmV
  have hmF_decomp : (array64 data ptrs ⋆ Eq (mTail.union mB0)) mF := by
    have h1 : ((array64 data ptrs ⋆ Eq mTail) ⋆ Eq mB0) mF :=
      sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, hmArr, rfl⟩, rfl⟩
    have h2 : (array64 data ptrs ⋆ (Eq mTail ⋆ Eq mB0)) mF := by fperm h1
    obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp h2
    obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp hmb
    subst hu1
    exact sep_iff.mpr ⟨ma, mTail.union mB0, hu, hd, hma, rfl⟩
  let Rest0 : Mem 64 → Prop :=
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt
  let Core : Mem 64 → Prop := Eq (mTail.union mB0) ⋆ Rest0
  have hArrDet : ∀ {xs : List (BitVec 64)} {p0 : BitVec 64} {m1 m2 : Mem 64},
      array64 p0 xs m1 → array64 p0 xs m2 → m1 = m2 := by
    intro xs; induction xs with
    | nil =>
      intro p0 m1 m2 h1 h2; unfold array64 at h1 h2; rw [emp_iff] at h1 h2; rw [h1, h2]
    | cons v vs ih =>
      intro p0 m1 m2 h1 h2; unfold array64 at h1 h2
      obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp h1
      obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp h2
      have hA : a1 = a2 := by
        have e1 : a1 = (scalarToBytes i64 v).At p0 := ha1.symm
        have e2 : a2 = (scalarToBytes i64 v).At p0 := ha2.symm
        rw [e1, e2]
      rw [← hu1, ← hu2, hA, ih hb1 hb2]
  have hmU : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
      (allocMapUnion A_base (bufA A data capB)) ⋆ array64 data ptrs ⋆ Core) m := by
    have h1 : (Eq mF ⋆ (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
        (allocMapUnion A_base (bufA A data capB)) ⋆ Rest0)) m := by
      dsimp only [Rest0]; fperm hmem
    have h2 := sep_mono (fun _ hx => hx ▸ hmF_decomp) h1
    dsimp only [Core, Rest0] at h2 ⊢; fperm h2
  have hBackRest : ∀ m0, (array64 data ptrs ⋆ Core) m0 → (Rest0 ⋆ Eq mF) m0 := by
    intro m0 hm0
    have h1 : ((array64 data ptrs ⋆ Eq (mTail.union mB0)) ⋆ Rest0) m0 := by
      dsimp only [Core, Rest0] at hm0 ⊢; fperm hm0
    have h2 := sep_mono (P' := Eq mF) (fun m' hm' => by
      obtain ⟨ma, mb, hu, _, hma, hmb⟩ := sep_iff.mp hm'
      have hmaEq : ma = mArr := hArrDet hma hmArr
      subst hmb; rw [hmaEq] at hu
      obtain ⟨ma0, mb0, hu0, _, hma0, hmb0⟩ := sep_iff.mp hmF_decomp
      have hma0Eq : ma0 = mArr := hArrDet hma0 hmArr
      subst hmb0; rw [hma0Eq] at hu0
      exact hu0.symm.trans hu) h1
    dsimp only [Rest0] at h2 ⊢; fperm h2
  have hFr' : LkExtFramed (allocMapUnion A_base (bufA A data capB)) (array64 data ptrs ⋆ Core) :=
    fun q c hqc m0 hm0 => hFrRest q c hqc m0 (by
      have h0 := hBackRest m0 hm0; dsimp only [Rest0] at h0; fperm h0)
  have hSubList : ∃ substExprs : List LkExpr,
      LkExprListLiveBvr H_real substExprs ptrs ∧
      substExprs.length = ptrs.length ∧ lkListMaxMDataDepth substExprs ≤ cfg.M := by
    clear hFr' hBackRest hmU hmF_decomp hcnt hplen hmArr hmV hmF_save hmF hd0 hArrDet hmTail hmem hQ
    induction ptrs with
    | nil => exact ⟨[], trivial, rfl, Nat.zero_le _⟩
    | cons p ps ih =>
      obtain ⟨aE, haE⟩ := hptrs p List.mem_cons_self
      obtain ⟨es, hL, hlenE, hmdE⟩ := ih (fun q hq => hptrs q (List.mem_cons_of_mem _ hq))
      have haR := liveExprIn_mono (lkHeapStrictSub_le hSub) haE
      exact ⟨aE :: es, ⟨haR, hL⟩, by simp [hlenE],
        Nat.max_le.mpr ⟨(hmd _ _ haR).1, hmdE⟩⟩
  obtain ⟨es, hesLive, hesLen, hesMd⟩ := hSubList
  have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) he
  have hMle : lkExprMaxSubMDataDepth (.const tyNm []) + lkListMaxMDataDepth es ≤ cfg.M := by
    simp [lkExprMaxSubMDataDepth]; exact hesMd
  refine ⟨cfg.M, cfg.M, H_real, R_tot0, allocMapUnion A_base (bufA A data capB), .const tyNm [],
    es, ptrs, Core, Nat.le_refl _, hMle, hFr', hRc0, heR, hesLive, hesLen.trans hcnt.symm,
    by omega, hmU, fun r H_real' m' hle hRc' hm' hres => ?_⟩
  have hm'Back : (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty
      (allocMapUnion A_base (bufA A data capB)) ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m' := by
    have h0 := sep_mono_r hBackRest (by fperm hm')
    dsimp only [Rest0] at h0; fperm h0
  have hEq : (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r) =
      fun q => R_loc q + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) q := by
    by_cases hr0 : r = 0#64
    · simp [hr0, R_tot0]
    · simp only [hr0, ↓reduceIte]; exact khd_rcAdd1_eq R_loc cfg.R_env R r
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) :=
    lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hRc'.1 hnd hLive hB0 (fun _ h => h) hle.to_on
    hRc'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H_real'
      (rcSupp (fun q => R_loc q + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) q)) := by
    by_cases hr0 : r = 0#64
    · simp only [hr0, ↓reduceIte]; exact hBbase
    · simp only [hr0, ↓reduceIte]
      have hResC : LiveExprIn H_real' r (.const tyNm []) := by
        simpa [LkExpr.instantiatePure] using hres hr0
      have hNbC := liveExprIn_to_natsBound hSub.2.1 he
      have hBr := liveExprIn_natsBound_mpzOnReach hRc'.1 hRc'.2.2.2.2.1 hResC
        (hRc'.2.2.1 r _ hResC).2 hNbC
      rw [← khd_rcAdd1_eq R_loc cfg.R_env R r]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase hBr
  let H_sub' := lkHeapReachPart H_real'
    (rcSupp (fun q => R_loc q + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) q))
  have hSub' := lkHeapReachPart_strictSub hB'
  have hst' : MsStep cfg.R_env R H H_sub' :=
    lkHeapStrictSub_msStep hSub hle.to_on fun q hq => by
      by_cases hr0 : r = 0#64
      · simp only [hr0, ↓reduceIte]; dsimp only [rcSupp] at hq ⊢; omega
      · simp only [hr0, ↓reduceIte]; dsimp only [rcSupp, rcFull, rcAdd1] at hq ⊢; split <;> omega
  refine hQ r H_sub' m' (msStep_mask hst')
    (khd_repack_sameCs extMono hPm hC hP hmF_save hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC
      hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hle.to_on
      (by rw [← hEq]; exact hRc') hSub' hm'Back) fun hr0 => ?_
  have hrReach : HeapReach H_real'
      (rcSupp (fun q => R_loc q + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) q)) r :=
    TwoZoneReach.root (by rw [ite_eq_right hr0]; dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega)
  exact liveExprIn_of_strictSub hSub' hrReach (by simpa [LkExpr.instantiatePure] using hres hr0)

theorem khd_u64VecAlloc_ok {cfg rawBase extInv P_inf Ψ H R A F d k n m} {Q : Post [i64]}
    (hm : khdInvInf cfg rawBase extInv P_inf H R A F d k m) (_hn0 : n ≠ 0#64)
    (hQ : ∀ raw m',
      ((raw = 0#64 ∧ khdInvInf cfg rawBase extInv P_inf H R A F d k m') ∨
       (∃ capB ptrs, raw ≠ 0#64 ∧ ptrs.length = n.toNat ∧ n.toNat ≤ 0x01000000 ∧
         BufTok A raw capB ptrs ∧
         khdInvInf cfg rawBase extInv P_inf H R
           (bufA A raw capB) (bufF raw capB ptrs F) d k m')) → Q (raw, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]
      (cfg.rt, 0#64, n, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecAlloc
  dsimp only [TypeChecker.EngineWpState.lkTcU64VecAllocSpec, TypeChecker.EngineWpState.lkCps]
  by_cases hovf : (0x01000000#64 : BitVec 64).ult n = true
  · rw [ite_eq_left hovf]; exact hQ 0#64 m (Or.inl ⟨rfl, hm⟩)
  · rw [ite_eq_right hovf, ite_eq_left rfl]
    have hnLe : n.toNat ≤ 0x01000000 := by
      have h := mt BitVec.ult_iff_toNat_lt.mpr hovf
      change ¬ ((0x01000000#64 : BitVec 64).toNat < n.toNat) at h
      have hM : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
      omega
    have hshl := khdo_bv64_shl3_toNat hnLe
    rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
      hch, hlp, hng, hngIdx, hmem⟩
    let A_b := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    refine lkTwoZoneExt_malloc_buf hmem fun p m' hres => ?_
    rcases hres with ⟨rfl, hm'⟩ | ⟨capB, hp0, _, hszLe, _, h16, _, hfitC, hExtNone, _, hm'⟩
    · exact hQ 0#64 m' (Or.inl ⟨rfl, ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx,
        ngIdx, pfxNm, nodes, hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC,
        hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1,
        hd2, hd3, hlen, hch, hlp, hng, hngIdx, hm'⟩⟩)
    · have hBNone : A_b p = none := (allocMapUnion_none_iff.mp hExtNone).1
      have hANone : A p = none := (allocMapUnion_none_iff.mp hExtNone).2
      have hDisj' : ∀ q, A_b q = none ∨ (A.insert p capB) q = none := fun q => by
        by_cases hqp : q = p
        · subst hqp; exact Or.inl hBNone
        · rw [AllocMap.insert_ne _ hqp]; exact hdisjBA q
      have hUnionEq : allocMapUnion A_b (A.insert p capB) =
          (allocMapUnion A_b A).insert p capB := by
        funext q; unfold allocMapUnion; by_cases hqp : q = p
        · subst hqp; rw [hBNone, AllocMap.insert_self, AllocMap.insert_self]
        · rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hqp]
      have h8nLe : 8 * n.toNat ≤ capB := by rw [← hshl]; exact hszLe
      obtain ⟨m1, m2, hu1, hd1', hmReg, hm2⟩ := sep_iff.mp (by fperm hm' :
        ((region p capB ⋆ Eq mF) ⋆ _) m')
      obtain ⟨mB, mF0, hu2, hd2', hregB, hmF0⟩ := sep_iff.mp hmReg
      have hmF0Eq : mF0 = mF := hmF0.symm; subst hmF0Eq
      obtain ⟨ptrs, hptrsLen, hvecB⟩ := khdo_region_to_u64Vec h8nLe (by omega) hregB
      have hAF' : AllocFramedIn (bufA A p capB) (mB.union mF0) := by
        rw [bufA, ite_eq_right hp0]
        exact UnivTcTotalTermEnv.allocFramedIn_insert (by omega) (by omega) hregB
          (by simpa only [Std.ExtHashMap.eq_empty_iff_forall_not_mem, Std.ExtHashMap.inter_eq,
                Std.ExtHashMap.mem_inter_iff] using hd2') hAF
      have hTok : BufTok A p capB ptrs := fun _ => ⟨hANone, by omega, by omega, by omega⟩
      have hbufF : bufF p capB ptrs F (mB.union mF0) := by
        rw [bufF, ite_eq_right hp0]; exact sep_iff.mpr ⟨mB, mF0, rfl, hd2', hvecB, hmF⟩
      have hDisjBuf : ∀ q, A_b q = none ∨ (bufA A p capB) q = none := by
        rw [bufA, ite_eq_right hp0]; exact hDisj'
      have hmFin : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
          (allocMapUnion A_b (bufA A p capB)) ⋆
          (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆
           Eq (mB.union mF0))) m' := by
        rw [bufA, ite_eq_right hp0, hUnionEq]
        have h0 : (Eq (mB.union mF0) ⋆ _) m' :=
          sep_iff.mpr ⟨mB.union mF0, m2, by rw [hu2]; exact hu1, by rw [hu2]; exact hd1', rfl, hm2⟩
        fperm h0
      exact hQ p m' (Or.inr ⟨capB, ptrs, hp0, hptrsLen, hnLe, hTok,
        ⟨mB.union mF0, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
         hC, hP, hbufF, hAF', UnivTcTotalTermEnv.allocFramedIn_to_extFramed hAF', hmExt, hmEnv,
         hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hDisjBuf, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz,
         hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmFin⟩⟩)

theorem khd_u64VecFill_exact_ok (isRev : Bool) {cfg rawBase extInv P_inf Ψ H R R_src A F d k e eE
    data capB old n m} {Q : Post [i64]}
    (hm : khdInvInf cfg rawBase extInv P_inf H R
      (bufA A data capB) (bufF data capB old F) d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R_src H e)
    (hd0 : data ≠ 0#64) (hold : old.length = n.toNat)
    (hnApp : n.toNat = lkExprAppNumArgs eE) (hnLe : n.toNat ≤ 0x01000000)
    (hQ : ∀ hd ptrs m', ptrs.length = n.toNat →
      LiveExprIn H hd (lkExprGetAppFn eE) → RcReachMs cfg.R_env R_src H hd →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R_src H p) →
      khdInvInf cfg rawBase extInv P_inf H R
        (bufA A data capB) (bufF data capB ptrs F) d k m' → Q (hd, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ
      (if isRev then "lk_tc_u64_vec_fill_rev" else "lk_tc_u64_vec_fill_fwd")
      [i64, i64, i64] [i64] (e, data, n, ()) m Q (fun _ _ _ _ => False) := by
  have hLift : (if isRev then lkTcU64VecFillRevSpec else lkTcU64VecFillFwdSpec) (e, data, n, ()) m
      Q (fun _ _ _ _ => False) →
      sfMpzBoundLeCompiledEnv Ψ
        (if isRev then "lk_tc_u64_vec_fill_rev" else "lk_tc_u64_vec_fill_fwd")
        [i64, i64, i64] [i64] (e, data, n, ()) m Q (fun _ _ _ _ => False) := by
    cases isRev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFillFwd _ _ _ _
    · simp only [↓reduceIte]
      exact sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFillRev _ _ _ _
  apply hLift
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_b := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  rw [bufF, ite_eq_right hd0] at hmF
  obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
  unfold u64VecMem at hmV
  obtain ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩ := sep_iff.mp hmV
  let Core : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_b (bufA A data capB)) ⋆
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt
  have hmCoreF : (Eq mF ⋆ Core) m := by dsimp only [Core, A_b]; fperm hmem
  have hmF3 : ((Eq mArr ⋆ Eq mTail) ⋆ Eq mB0) mF :=
    sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, rfl, rfl⟩, rfl⟩
  have hmAll3 : (Eq mArr ⋆ (Eq mTail ⋆ Eq mB0 ⋆ Core)) m := by
    have h0 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF3) hmCoreF; fperm h0
  obtain ⟨mArr0, mSp, huSp, hdSp, hmArr0, hmSp⟩ := sep_iff.mp hmAll3
  have hmArr0Eq : mArr0 = mArr := hmArr0.symm; subst hmArr0Eq
  have hinvSp : LkLiveHeapInv cfg.rt H mSp :=
    lkLiveHeapInv_of_sub (lkTwoZoneExt_to_liveHeapInv (by dsimp only [Core] at hmSp; fperm hmSp)
      hcsSz) hSub.1
  obtain ⟨hd, revArgs, hrevLen, hsp, hhd, hRhd, hall⟩ := khdo_liveExpr_appSpine_exact hinvSp he hRe
  have hmSplit : (array64 data old ⋆ Eq mSp) m := sep_iff.mpr ⟨mArr0, mSp, huSp, hdSp, hmArr, rfl⟩
  have hFinish : ∀ (ptrs : List (BitVec 64)) (m' : Mem 64), ptrs.length = n.toNat →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R_src H p) →
      (array64 data ptrs ⋆ Eq mSp) m' → Q (hd, ()) m' := by
    intro ptrs m' hptrsLen hallP hm'
    obtain ⟨mArr', mSp', hu', hd', hmArr', hmSp'⟩ := sep_iff.mp hm'
    have hmSpEq : mSp' = mSp := hmSp'.symm; subst hmSpEq
    have hdomArr := khdo_array64_dom_eq (hold.trans hptrsLen.symm) hmArr hmArr'
    have hm'3 : (((Eq mArr' ⋆ Eq mTail) ⋆ Eq mB0) ⋆ Core) m' := by
      have h0 : (Eq mArr' ⋆ (Eq mTail ⋆ Eq mB0 ⋆ Core)) m' :=
        sep_iff.mpr ⟨mArr', mSp', hu', hd', rfl, hmSp⟩
      fperm h0
    obtain ⟨mFNew, mCore', huNew, hdNew, hmFNew, hmCore'⟩ := sep_iff.mp hm'3
    obtain ⟨mVNew, mB0', huF', hdF', hmVNew, hmB0'⟩ := sep_iff.mp hmFNew
    have hmB0Eq : mB0' = mB0 := hmB0'.symm; subst hmB0Eq
    obtain ⟨mArr'', mTail', huV', hdV', hmArr'', hmTail'⟩ := sep_iff.mp hmVNew
    have hmArr''Eq : mArr'' = mArr' := hmArr''.symm; subst hmArr''Eq
    have hmTail'Eq : mTail' = mTail := hmTail'.symm; subst hmTail'Eq
    have hdomF : ∀ q, q ∈ mF ↔ q ∈ mFNew := fun q => by
      have h1 : mV ∪ mB0' = mF := huF; have h2 : mArr0 ∪ mTail' = mV := huV
      have h3 : mVNew ∪ mB0' = mFNew := huF'; have h4 : mArr'' ∪ mTail' = mVNew := huV'
      rw [← h1, ← h2, ← h3, ← h4]
      simp only [Std.ExtHashMap.mem_union_iff, hdomArr q]
    have hAF' : AllocFramedIn (bufA A data capB) mFNew :=
      UnivTcTotalTermEnv.allocFramedIn_dom_eq hdomF hAF
    have hmVNew' : u64VecMem data capB ptrs mVNew := by
      unfold u64VecMem; rw [hptrsLen, ← hold]
      exact sep_iff.mpr ⟨mArr'', mTail', huV', hdV', hmArr', hmTail⟩
    have hmFNew' : bufF data capB ptrs F mFNew := by
      rw [bufF, ite_eq_right hd0]; exact sep_iff.mpr ⟨mVNew, mB0', huF', hdF', hmVNew', hmB0⟩
    have hmFin : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
        (allocMapUnion A_b (bufA A data capB)) ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mFNew)) m' := by
      have h0 : (Eq mFNew ⋆ Core) m' := sep_iff.mpr ⟨mFNew, mCore', huNew, hdNew, rfl, hmCore'⟩
      dsimp only [Core] at h0; fperm h0
    exact hQ hd ptrs m' hptrsLen hhd hRhd hallP
      ⟨mFNew, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
       hC, hP, hmFNew', hAF', UnivTcTotalTermEnv.allocFramedIn_to_extFramed hAF', hmExt, hmEnv,
       hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc,
       hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmFin⟩
  cases isRev
  · simp only [Bool.false_eq_true, ↓reduceIte]; unfold lkTcU64VecFillFwdSpec
    exact ⟨hd, revArgs, old, mSp, Eq mSp, hrevLen.trans hnApp.symm, hold, by omega, hsp,
      rfl, hmSplit, fun m' hm' => hFinish revArgs.reverse m'
        (by rw [List.length_reverse, hrevLen, hnApp])
        (fun p hp => hall p (List.mem_reverse.mp hp)) hm'⟩
  · simp only [↓reduceIte]; unfold lkTcU64VecFillRevSpec
    exact ⟨hd, revArgs, old, mSp, Eq mSp, hrevLen.trans hnApp.symm, hold, by omega, hsp,
      rfl, hmSplit, fun m' hm' => hFinish revArgs m' (hrevLen.trans hnApp.symm) hall hm'⟩

theorem khd_u64VecFree_ok {cfg rawBase extInv P_inf Ψ H R A F d k data capB ptrs m} {Q : Post []}
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (htok : BufTok A data capB ptrs)
    (hm : khdInvInf cfg rawBase extInv P_inf H R
      (bufA A data capB) (bufF data capB ptrs F) d k m)
    (hQ : ∀ m', khdInvInf cfg rawBase extInv P_inf H R A F d k m' → Q () m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_u64_vec_free" [i64, i64] [] (cfg.rt, data, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree
  dsimp only [TypeChecker.EngineWpState.lkTcU64VecFreeSpec]
  by_cases hd0 : data = 0#64
  · rw [ite_eq_left hd0]; subst hd0
    rw [bufA, ite_eq_left rfl, bufF, ite_eq_left rfl] at hm; exact hQ m hm
  · rw [ite_eq_right hd0]
    obtain ⟨hANone, hcap16, h8len, hcapLt⟩ := htok hd0
    rw [bufA, ite_eq_right hd0, bufF, ite_eq_right hd0] at hm
    rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
      hch, hlp, hng, hngIdx, hmem⟩
    let A_b := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    have hBNone : A_b data = none := by
      rcases hdisjBA data with h1 | h2
      · exact h1
      · rw [AllocMap.insert_self] at h2; cases h2
    have hDisjBase : ∀ q, A_b q = none ∨ A q = none := fun q => by
      by_cases hqd : q = data
      · subst hqd; exact Or.inl hBNone
      · rcases hdisjBA q with h1 | h2
        · exact Or.inl h1
        · rw [AllocMap.insert_ne _ hqd] at h2; exact Or.inr h2
    have hUnionEq : allocMapUnion A_b (A.insert data capB) =
        (allocMapUnion A_b A).insert data capB := by
      funext q; unfold allocMapUnion; by_cases hqd : q = data
      · subst hqd; rw [hBNone, AllocMap.insert_self, AllocMap.insert_self]
      · rw [AllocMap.insert_ne _ hqd, AllocMap.insert_ne _ hqd]
    have hExtNone : allocMapUnion A_b A data = none := by unfold allocMapUnion; rw [hBNone, hANone]
    have hEraseEq : ((allocMapUnion A_b A).insert data capB).erase data = allocMapUnion A_b A := by
      funext q; by_cases hqd : q = data
      · subst hqd; simp [AllocMap.erase, hExtNone]
      · simp [AllocMap.erase, AllocMap.insert, hqd]
    obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
    have hregV : region data capB mV := khdo_u64Vec_to_region h8len hcapLt hmV
    have hAFbase : AllocFramedIn A mB0 :=
      UnivTcTotalTermEnv.allocFramedIn_erase hANone hregV (by
        have heq : mV ∪ mB0 = mF := huF; rw [heq]; exact hAF)
    have hFrBase : LkExtFramed A (Eq mB0) := UnivTcTotalTermEnv.allocFramedIn_to_extFramed hAFbase
    have hExtFrBase := msReachEx_extFramed (dyn := dyn) (ngPfx := ngPfx) (ngIdx := ngIdx)
      hRaw (extFramed hmExt) hcsWf hFrBase
    have hmFree : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
        ((allocMapUnion A_b A).insert data capB) ⋆ region data capB ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mB0)) m := by
      rw [← hUnionEq]
      obtain ⟨m1, m2, hu1, hd1', hm1, hm2⟩ := sep_iff.mp (by fperm hmem : (Eq mF ⋆ _) m)
      have hm1Eq : m1 = mF := hm1.symm; subst hm1Eq
      have h0 : ((region data capB ⋆ Eq mB0) ⋆ _) m :=
        sep_iff.mpr ⟨m1, m2, hu1, hd1', sep_iff.mpr ⟨mV, mB0, huF, hdF, hregV, rfl⟩, hm2⟩
      fperm h0
    refine lkTwoZoneExt_free_buf hd0 (by omega) (AllocMap.insert_self _ data capB)
      (hEraseEq.symm ▸ hExtFrBase) hmFree fun m' hm' => ?_
    rw [hEraseEq] at hm'
    exact hQ m' ⟨mB0, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
      hC, hP, hmB0, hAFbase, hFrBase, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
      hDisjBase, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2,
      hd3, hlen, hch, hlp, hng, hngIdx, hm'⟩

theorem khd_isQuotInit_cs_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ1b : CodeSpecEnv} {kB : Nat}
    {cfg rawBase extInv P_inf H R A F d kf envP m} {Q : Post [i32]}
    (hm : khdInvInf cfg rawBase extInv P_inf H R A F d kf m)
    (henvP : ∃ R4, (cell64 (cfg.st + 16#64) envP ⋆ R4) m)
    (hQ : ∀ qi, Q (qi, ()) m) :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) kB
      "lk_env_is_quot_init" [i64] [i32] (envP, ()) m Q (fun _ _ _ _ => False) := by
  have hExtMem : ("lk_env_is_quot_init", [i64], [i32]) ∈
      lkSfTcEngineSccMod.externs.map Extern.sig := List.mem_of_elem_eq_true (by t_kernel_rfl)
  have hNotScc : "lk_env_is_quot_init" ∉ lkSfTcEngineSccMod.fns.map Fn.name := by
    have hchk : (lkSfTcEngineSccMod.fns.map Fn.name).elem "lk_env_is_quot_init" = false :=
      by t_kernel_rfl
    intro hm0; rw [List.elem_eq_true_of_mem hm0] at hchk; cases hchk
  have hQI : (semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) kB).Has
      "lk_env_is_quot_init" Wp.lkSfEnvIsQuotInitSpec :=
    api.has_ext hExtMem hNotScc fun xs m0 Q0 X0 hs =>
      khdo_sfCanonΓL1_le_Γ1b ro Ψ1b _ _ _ xs m0 Q0 X0
        (sfCanonΓL1_has_env_is_quot_init ro lkSfRtLiveMod_fns_nodup xs m0 Q0 X0 hs)
  rcases hm with ⟨_, _, mEnv, H_real, dyn, cs, _, _, _, ngPfx, ngIdx, _, _, _, _, _, _, _, _,
    hmEnv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
  obtain ⟨R4, hR4⟩ := henvP
  have henvEq : envP = cfg.envP := by
    unfold msTcFixedMem at hmem
    exact Option.some.inj ((loadVal_cell64 hR4).symm.trans (loadVal_cell64 (by fperm hmem)))
  subst henvEq
  obtain ⟨Fe, hEqM⟩ : ∃ Fe, (Eq mEnv ⋆ Fe) m := ⟨_, by fperm hmem⟩
  have hCovM : (UnivTcCicUnifiedWpBase.lkEnvLiveMemVerCov H_real cfg.R_env cfg.envP cfg.envVer
      cfg.lkenv ⋆ Fe) m := sep_mono (fun _ h => h ▸ hmEnv.1) hEqM
  have hEnvM : (lkEnvLiveMem H_real cfg.envP cfg.lkenv ⋆ Fe) m :=
    sep_mono (fun _ h => lkEnvLiveMemCov_to_liveMem h.1) hCovM
  exact hQI (cfg.envP, ()) m Q _
    (lkEnvLiveMem_to_sfIsQuotInit (X := fun _ _ _ _ => False) hEnvM fun qi _ => hQ qi)

theorem khd_isQuotName_sem_ok {cfg rawBase extInv Ψ H R A F d k nm nmN m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (hnm : LiveNameIn H nm nmN)
    (hQ : ∀ r : BitVec 32,
      (r = 2#32 ↔ nmN = lkStrName2 "Quot" "lift") →
      (r = 3#32 ↔ nmN = lkStrName2 "Quot" "ind") → Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_quot_name" [i64] [i32] (nm, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (UnivTcZeroAlgBase.sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.2.2.2
  exact lkAlg_isQuotName_live (msReach_to_liveHeapInv hm) hnm fun r _ h2 h3 => hQ r h2 h3

theorem khd_envFind_ok {cfg rawBase extInv Ψ H R A F d k envP nm nmN m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (henvP : ∃ R4, (cell64 (cfg.st + 16#64) envP ⋆ R4) m)
    (hnm : LiveNameIn H nm nmN)
    (hQ : ∀ ci, (ci ≠ 0#64 → ∃ cinfo, LiveCInfoIn H ci cinfo ∧ RcReachMs cfg.R_env R H ci ∧
      cinfo.name = nmN ∧ cfg.lkenv.find? nmN = some cinfo) → Q (ci, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_env_find_rt" [i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, envP, nm, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_envFindRt
  dsimp only [UnivTcCicEnvWpBase.lkSfEnvFindRtLocalSpec]
  exact msReach_envFindLocal_spec hm henvP hnm hQ

theorem khd_isNatSucc_app3_ok {cfg rawBase extInv Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (he : LiveExprIn H e eE) (hn3 : 3 ≤ lkExprAppNumArgs eE)
    (hQ : Q (0#64, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_nat_succ" [i64, i64] [i64] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := UnivMpzBoundLeEnv.sfMsIsNatSuccLeSpec)
    (by mem_extra_idx_do 39)
  have hinv := msReach_to_liveHeapInv hm
  have hptrs : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.st + 8#64) cfg.pool ⋆ R0) m := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hR0⟩ := hptrs
  refine ⟨cfg.st, cfg.rt, cfg.pool, R0, hR0, ?_⟩
  dsimp only [TypeChecker.EngineWpState.lkCps]
  cases eE with
  | app f1 a1 =>
    cases f1 with
    | app f2 a2 =>
      refine liveExprIn_lkObjTagSpec hinv he ?_; dsimp only
      have h5 : BitVec.ofNat 32 (lkExprTag (LkExpr.app (.app f2 a2) a1)) = 5#32 := rfl
      rw [h5, ite_eq_right (by decide), ite_eq_left rfl]
      rcases he with ⟨fp1, _, hc1, hf1, _⟩
      refine liveCtor_ctorGetSpec hinv hc1 (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      refine liveExprIn_lkObjTagSpec hinv hf1 ?_; dsimp only
      have h5' : BitVec.ofNat 32 (lkExprTag (LkExpr.app f2 a2)) = 5#32 := rfl
      rw [h5', ite_eq_right (by decide : (5#32 : BitVec 32) ≠ 4#32)]; exact hQ
    | _ => simp [lkExprAppNumArgs] at hn3
  | _ => simp [lkExprAppNumArgs] at hn3

theorem khd_isNatSucc_lit_ok {cfg rawBase extInv P_inf Ψ H R A F d k e lS m} {Q : Post [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPm : khdPinfMono P_inf)
    (hm : khdInvInf cfg rawBase extInv P_inf H R A F d k m)
    (he : LiveExprIn H e (.lit lS))
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      khdInvInf cfg rawBase extInv P_inf H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_nat_succ" [i64, i64] [i64] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := UnivMpzBoundLeEnv.sfMsIsNatSuccLeSpec)
    (by mem_extra_idx_do 39)
  have hinv := msReach_to_liveHeapInv (khdInvInf_to_inv hm)
  have hptrs : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.st + 8#64) cfg.pool ⋆ R0) m := by
    rcases khdInvInf_to_inv hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hR0⟩ := hptrs
  refine ⟨cfg.st, cfg.rt, cfg.pool, R0, hR0, ?_⟩
  dsimp only [TypeChecker.EngineWpState.lkCps]
  refine liveExprIn_lkObjTagSpec hinv he ?_; dsimp only
  have h9 : BitVec.ofNat 32 (lkExprTag (LkExpr.lit lS)) = 9#32 := rfl
  rw [h9, ite_eq_left rfl]
  rcases he with ⟨lp, hc, hl⟩
  refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
  simp only [List.getElem_cons_zero]
  cases lS with
  | strVal _ =>
    rcases hl with ⟨_, hlc, _⟩
    refine UnivTcCicEnvWpState.liveCtor_objTag hinv hlc (by decide) ?_; dsimp only
    rw [ite_eq_right (by decide)]
    exact hQ 0#64 H m (msStep_refl _ _ _) (by rw [ite_eq_left rfl]; exact hm)
  | natVal n =>
    rcases hl with ⟨np, hlc, hn⟩
    refine UnivTcCicEnvWpState.liveCtor_objTag hinv hlc (by decide) ?_; dsimp only
    rw [ite_eq_left rfl]
    refine liveCtor_ctorGetSpec hinv hlc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    by_cases hv1 : np = 1#64
    · rw [ite_eq_left hv1]
      exact hQ 0#64 H m (msStep_refl _ _ _) (by rw [ite_eq_left rfl]; exact hm)
    · rw [ite_eq_right hv1]
      rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
        nodes, hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
        hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2,
        hd3, hlen, hch, hlp, hng, hngIdx, hmem⟩
      let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
      let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
      let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
      have hSt : LkAlgHeapInvLe cfg.M H_real R_tot0 :=
        ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
      have hFrRest : LkExtFramed (allocMapUnion A_base A)
          (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF) :=
        msReachEx_extFramed hRaw (extFramed hmExt) hcsWf hFr
      have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) :=
        lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
      have hnNb := liveNatIn_to_natsBound hSub.2.1 hn
      have hnSubNb : limbLenNat (n - 1) < lkMaxMpzLimbs :=
        Nat.lt_of_le_of_lt (khdo_limbLenNat_mono (Nat.sub_le n 1)) hnNb
      have hnR := liveNatIn_mono (lkHeapStrictSub_le hSub) hn
      have h1Live : LiveNatIn H_real 3#64 1 := Or.inl (Or.inl ⟨by decide, rfl⟩)
      refine lkAlg_natSub_twoZoneExt hmpzLe hnR h1Live hmem
        fun pred H1 m1 hStep _ hm1 => ?_
      obtain ⟨hle1, hSt1, _⟩ := lkAlgHeapInvLe_of_freshMpzStep hSt hStep
      have hBbase1 := lkHeapMpzBoundWfOnReach_of_leOn hSt1.1 hnd hLive hB0 (fun _ h => h)
        hle1.to_on hSt1.2.2.2.2.1
      dsimp only
      by_cases hp0 : pred = 0#64
      · rw [ite_eq_left hp0]; rw [ite_eq_left hp0] at hSt1
        let H1_sub := lkHeapReachPart H1 (rcSupp R_tot0)
        have hSub1 := lkHeapReachPart_strictSub hBbase1
        have hst1 : MsStep cfg.R_env R H H1_sub :=
          lkHeapStrictSub_msStep hSub hle1.to_on fun _ h => by
            dsimp only [rcSupp, R_tot0] at h ⊢; omega
        have hm1Inv := khd_repack_sameCs (extInv := extInv) extMono hPm hC hP hmF hAF hFr hmExt
          hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng
          hngIdx hle1.to_on hSt1 hSub1 hm1
        exact khd_setErr0_sameH hm1Inv (by decide) fun m2 hm2 =>
          hQ 0#64 H1_sub m2 (msStep_mask hst1) (by rw [ite_eq_left rfl]; exact hm2)
      · rw [ite_eq_right hp0]; rw [ite_eq_right hp0] at hSt1
        have hpredL := (hStep.2 hp0).1
        refine khdo_litMk_nat hFrRest hSt1 hpredL hm1 fun plit H2 m2 hle2 hSt2 hm2 hplit => ?_
        have hle12 : LkHeapLeOn (HeapReach H_real (rcSupp R_tot0)) H_real H2 := by
          have hfp := UnivTcDefEqDeltaWpBase.liveFootprint_reach hnd hLive
          have hsub := heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hle1.to_on
            (fun _ hq => TwoZoneReach.root hq)
          exact hle1.to_on.trans (hle2.anti hsub)
        have hBbase2 := lkHeapMpzBoundWfOnReach_of_leOn hSt2.1 hnd hLive hB0 (fun _ h => h) hle12
          hSt2.2.2.2.2.1
        dsimp only
        by_cases hpl0 : plit = 0#64
        · rw [ite_eq_left hpl0]; rw [ite_eq_left hpl0] at hSt2
          let H2_sub := lkHeapReachPart H2 (rcSupp R_tot0)
          have hSub2 := lkHeapReachPart_strictSub hBbase2
          have hst2 : MsStep cfg.R_env R H H2_sub :=
            lkHeapStrictSub_msStep hSub hle12 fun _ h => by
              dsimp only [rcSupp, R_tot0] at h ⊢; omega
          have hm2Inv := khd_repack_sameCs (extInv := extInv) extMono hPm hC hP hmF hAF hFr hmExt
            hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng
            hngIdx hle12 hSt2 hSub2 hm2
          exact khd_setErr0_sameH hm2Inv (by decide) fun m3 hm3 =>
            hQ 0#64 H2_sub m3 (msStep_mask hst2) (by rw [ite_eq_left rfl]; exact hm3)
        · rw [ite_eq_right hpl0]; rw [ite_eq_right hpl0] at hSt2
          refine khdo_exprMkLit hFrRest hSt2 (hplit hpl0).2 hm2
            fun out H3 m3 hle3 hSt3 hm3 hout => ?_
          have hle13 : LkHeapLeOn (HeapReach H_real (rcSupp R_tot0)) H_real H3 := by
            have hfp := UnivTcDefEqDeltaWpBase.liveFootprint_reach hnd hLive
            have hsub := heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hle12
              (fun _ hq => TwoZoneReach.root hq)
            exact hle12.trans (hle3.anti hsub)
          have hBbase3 := lkHeapMpzBoundWfOnReach_of_leOn hSt3.1 hnd hLive hB0 (fun _ h => h) hle13
            hSt3.2.2.2.2.1
          dsimp only
          by_cases ho0 : out = 0#64
          · rw [ite_eq_left ho0]; rw [ite_eq_left ho0] at hSt3
            let H3_sub := lkHeapReachPart H3 (rcSupp R_tot0)
            have hSub3 := lkHeapReachPart_strictSub hBbase3
            have hst3 : MsStep cfg.R_env R H H3_sub :=
              lkHeapStrictSub_msStep hSub hle13 fun _ h => by
                dsimp only [rcSupp, R_tot0] at h ⊢; omega
            have hm3Inv := khd_repack_sameCs (extInv := extInv) extMono hPm hC hP hmF hAF hFr hmExt
              hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng
              hngIdx hle13 hSt3 hSub3 hm3
            exact khd_setErr0_sameH hm3Inv (by decide) fun m4 hm4 =>
              hQ 0#64 H3_sub m4 (msStep_mask hst3) (by rw [ite_eq_left rfl]; exact hm4)
          · rw [ite_eq_right ho0]; rw [ite_eq_right ho0] at hSt3
            have hEq := khd_rcAdd1_eq R_loc cfg.R_env R out
            have hBr := liveExprIn_natsBound_mpzOnReach hSt3.1 hSt3.2.2.2.2.1 (hout ho0).2
              (hSt3.2.2.1 out _ (hout ho0).2).2 hnSubNb
            have hB3 : LkHeapMpzBoundWfOnReach H3
                (rcSupp (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R out) q)) := by
              rw [← hEq]; exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase3 hBr
            let H3_sub := lkHeapReachPart H3
              (rcSupp (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R out) q))
            have hSub3 := lkHeapReachPart_strictSub hB3
            have hst3 : MsStep cfg.R_env R H H3_sub :=
              lkHeapStrictSub_msStep hSub hle13 fun q hq => by
                dsimp only [rcSupp, rcFull, rcAdd1] at hq ⊢; split <;> omega
            exact hQ out H3_sub m3 (msStep_mask hst3)
              (by rw [ite_eq_right ho0]
                  exact khd_repack_sameCs (extInv := extInv) extMono hPm hC hP hmF hAF hFr hmExt
                    hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch
                    hlp hng hngIdx hle13 (hEq ▸ hSt3) hSub3 hm3)

theorem khd_applyRevArgs_pos_isApp_ok {cfg rawBase extInv P_inf Ψ H R A F d k fn fnE
    data capB ptrs cnt m} {Q : Post [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPm : khdPinfMono P_inf)
    (hm : khdInvInf cfg rawBase extInv P_inf H (rcAdd1 R fn)
      (bufA A data capB) (bufF data capB ptrs F) d k m)
    (hd0 : data ≠ 0#64) (hplen : ptrs.length ≤ 0x01000000)
    (hfn : LiveExprIn H fn fnE)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p)
    (hpos : 1 ≤ cnt.toNat) (hcnt : cnt.toNat ≤ ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      khdInvInf cfg rawBase extInv P_inf H' (if r = 0#64 then R else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → ∃ fE aE, LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_apply_rev_args" [i64, i64, i64, i64] [i64]
      (cfg.rt, fn, data, cnt, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_totalTerm (sfMs_has_applyRevArgs Ψ)
  refine ⟨by omega, ?_⟩
  suffices hLoop : ∀ (rem : Nat) (isApp : Bool) (H0 : LkHeapMap) (cur : BitVec 64)
      (curE : LkExpr) (m0 : Mem 64),
      rem ≤ ptrs.length → (isApp = true ∨ 1 ≤ rem) →
      (isApp = true → ∃ fE aE, curE = .app fE aE) →
      khdInvInf cfg rawBase extInv P_inf H0 (rcAdd1 R cur)
        (bufA A data capB) (bufF data capB ptrs F) d k m0 →
      LiveExprIn H0 cur curE →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H0 p aE ∧ RcReachMs cfg.R_env R H0 p) →
      (∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H') →
        khdInvInf cfg rawBase extInv P_inf H' (if r = 0#64 then R else rcAdd1 R r)
          (bufA A data capB) (bufF data capB ptrs F) d k m' →
        (r ≠ 0#64 → ∃ fE aE, LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') →
      lkApplyRevArgsLiveLoop lkExprMkAppExtSpec cfg.rt data rem cur Q m0 from
    hLoop cnt.toNat false H fn fnE m hcnt (Or.inr hpos) (fun h => by cases h) hm hfn hptrs hQ
  intro rem; induction rem with
  | zero =>
    intro isApp H0 cur curE m0 _ hOr hApp hm0 hcur _ hQ0
    have hisT : isApp = true := hOr.resolve_right (by omega)
    obtain ⟨fE, aE, rfl⟩ := hApp hisT
    have hne0 : cur ≠ 0#64 := liveExprIn_ne_zero hcur
    unfold lkApplyRevArgsLiveLoop
    exact hQ0 cur H0 m0 (msStep_refl _ _ _) (by rw [ite_eq_right hne0]; exact hm0)
      fun _ => ⟨fE, aE, hcur⟩
  | succ rem ih =>
    intro _ H0 cur curE m0 hle _ _ hm0 hcur hptrs0 hQ0
    unfold lkApplyRevArgsLiveLoop
    have hidxLt : rem < ptrs.length := by omega
    let arg := ptrs[rem]'hidxLt
    obtain ⟨aE, haE, _⟩ := hptrs0 arg (List.getElem_mem hidxLt)
    have hInv0 := khdInvInf_to_inv hm0
    have hCell : ∃ R0, (cell64 (data + BitVec.ofNat 64 (rem * 8)) arg ⋆ R0) m0 := by
      rcases hInv0 with ⟨mF, _, _, _, _, _, _, _, _, _, _, _, _, hmF, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
      rw [bufF, ite_eq_right hd0] at hmF; unfold u64VecMem at hmF
      obtain ⟨R1, h1⟩ : ∃ R1, (Eq mF ⋆ R1) m0 := ⟨_, by fperm hmem⟩
      have h2 := sep_mono (fun _ hx => hx ▸ hmF) h1
      simpa [arg] using array64_frame_rd64 (by fperm h2 : (array64 data ptrs ⋆ _) m0) rem hidxLt
    obtain ⟨R0, hCell⟩ := hCell
    refine ⟨arg, R0, hCell, ?_⟩
    rcases hm0 with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
      hch, hlp, hng, hngIdx, hmem⟩
    let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
    let R_tot0 := fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R cur) q
    let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    have hSt0 : LkAlgHeapInvLe cfg.M H_real R_tot0 :=
      ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
    have hFrRest : LkExtFramed (allocMapUnion A_base (bufA A data capB))
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF) :=
      msReachEx_extFramed hRaw (extFramed hmExt) hcsWf hFr
    have haR : LiveExprIn H_real arg aE := liveExprIn_mono (lkHeapStrictSub_le hSub) haE
    have hcurR : LiveExprIn H_real cur curE := liveExprIn_mono (lkHeapStrictSub_le hSub) hcur
    refine lkAlgLe_inc hSt0 (liveExprIn_liveObjAtH haR) hmem fun m1 hle1 hSt1 hm1 => ?_
    have hle1On : LkHeapLeOn (HeapReach H_real (rcSupp R_tot0)) H_real (H_real.incAtN arg 1) :=
      hle1.to_on
    have hcur1 : LiveExprIn (H_real.incAtN arg 1) cur curE := liveExprIn_mono hle1 hcurR
    have ha1 : LiveExprIn (H_real.incAtN arg 1) arg aE := liveExprIn_mono hle1 haR
    have hEq2 : rcAdd1 R_tot0 arg =
        rcAdd1 (rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) cur) arg := by
      rw [show R_tot0 = rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) cur from
        (khd_rcAdd1_eq R_loc cfg.R_env R cur).symm]
    refine lkAlgLe_exprMkApp_step hFrRest (hEq2 ▸ hSt1) hcur1 ha1 hm1 fun nxt H2 m2 hres => ?_
    have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
    let R_base : BitVec 64 → Nat := fun q => R_loc q + rcFull cfg.R_env R q
    have hSubBase : ∀ q, rcSupp R_base q → rcSupp R_tot0 q := fun q hq => by
      dsimp only [rcSupp, R_base, R_tot0, rcFull, rcAdd1] at hq ⊢; split <;> omega
    have hLiveR : ∀ q, rcSupp R_base q → LkLiveObjAtH H_real q :=
      fun q hq => hLive q (hSubBase q hq)
    have hB0_R : LkHeapMpzBoundWfOnReach H_real (rcSupp R_base) :=
      ⟨hB0.1, fun p o a s d ls c hr hp hpay =>
        hB0.2 p o a s d ls c (heapReach_mono_root hSubBase p hr) hp hpay⟩
    have hSubBase_strict : LkHeapStrictSub H0 H_real (rcSupp R_base) :=
      ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun p o hr ho =>
        hSub.2.2.2 p o (heapReach_mono_root hSubBase p hr) ho⟩
    have hfp := UnivTcDefEqDeltaWpBase.liveFootprint_reach hnd hLive
    have hsub1 := heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hle1On (fun _ hq => TwoZoneReach.root hq)
    dsimp only
    rcases hres with ⟨rfl, hle2, hSt2, hm2⟩ | ⟨hn0, hle2, _, hSt2, hnxt, hm2⟩
    · rw [ite_eq_left rfl]
      have hle12 : LkHeapLeOn (HeapReach H_real (rcSupp R_base)) H_real H2 := by
        have hsubR : ∀ q, HeapReach H_real (rcSupp R_base) q →
            HeapReach (H_real.incAtN arg 1) (rcSupp R_base) q :=
          fun q hq => heapReach_mono_leOn_sub (heapClosed_reach H_real _)
            (hle1On.anti (heapReach_mono_root hSubBase)) (fun _ h => TwoZoneReach.root h) q hq
        exact (hle1On.anti (heapReach_mono_root hSubBase)).trans (hle2.anti hsubR)
      have hBbase2 := lkHeapMpzBoundWfOnReach_of_leOn hSt2.1 hnd hLiveR hB0_R (fun _ h => h)
        hle12 hSt2.2.2.2.2.1
      let H2_sub := lkHeapReachPart H2 (rcSupp R_base)
      have hSub2 := lkHeapReachPart_strictSub hBbase2
      have hst2 : MsStep cfg.R_env R H0 H2_sub :=
        lkHeapStrictSub_msStep hSubBase_strict hle12
          fun q hq => by dsimp only [rcSupp, R_base] at hq ⊢; omega
      have hP2 : P_inf H2 (UnivTcCicEnvWpCacheBase.sfGetMap cs .inferOnly) :=
        hPm H_real H2 _ (UnivTcCicEnvWpCacheBase.sfGetMap cs .inferOnly) (by
          intro e he hs
          obtain ⟨kE, _, hk, _⟩ := hcsWf.2.2.2.2.2.1 e he hs
          have h1 := (UnivTcCicUnifiedWpBase.sfMapSlotRc_pos_of_mem he hs).1
          have h2 : UnivTcCicUnifiedWpBase.sfMapSlotRc
              (UnivTcCicEnvWpCacheBase.sfGetMap cs .inferOnly).es e.key ≤
              UnivTcCicUnifiedWpBase.sfTcCachesMapRc cs e.key := by
            dsimp only [UnivTcCicEnvWpCacheBase.sfGetMap]
            unfold UnivTcCicUnifiedWpBase.sfTcCachesMapRc; omega
          dsimp only [rcSupp, R_base, R_loc, msLocRc]; omega) hle12 hP
      exact hQ0 0#64 H2_sub m2 (msStep_mask hst2) (by
        rw [ite_eq_left rfl]
        exact khd_repack_sameCs_direct (extInv := extInv) (R := R) extMono hC hP2 hmF hAF hFr hmExt
          hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLiveR
          hcsWf hfl herr0 hlen hch hlp hng hngIdx hle12 hSt2 hSub2 hm2)
        fun h => absurd rfl h
    · rw [ite_eq_right hn0]
      have hle12 : LkHeapLeOn (HeapReach H_real (rcSupp R_tot0)) H_real H2 :=
        hle1On.trans (hle2.to_on.anti hsub1)
      have hle12_R : LkHeapLeOn (HeapReach H_real (rcSupp R_base)) H_real H2 :=
        hle12.anti (heapReach_mono_root hSubBase)
      have hBbase2 := lkHeapMpzBoundWfOnReach_of_leOn hSt2.1 hnd hLiveR hB0_R (fun _ h => h)
        hle12_R hSt2.2.2.2.2.1
      have hEqN := khd_rcAdd1_eq R_loc cfg.R_env R nxt
      have hCurNb := liveExprIn_to_natsBound hSub.2.1 hcur
      have hANb := liveExprIn_to_natsBound hSub.2.1 haE
      have hBr := liveExprIn_natsBound_mpzOnReach hSt2.1 hSt2.2.2.2.2.1 hnxt
        (hSt2.2.2.1 nxt _ hnxt).2 ⟨hCurNb, hANb⟩
      have hB2 : LkHeapMpzBoundWfOnReach H2
          (rcSupp (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R nxt) q)) := by
        rw [← hEqN]; exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase2 hBr
      let H2_sub := lkHeapReachPart H2
        (rcSupp (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R nxt) q))
      have hSub2 := lkHeapReachPart_strictSub hB2
      have hst2 : MsStep cfg.R_env R H0 H2_sub :=
        lkHeapStrictSub_msStep hSubBase_strict hle12_R
          fun q hq => by dsimp only [rcSupp, rcFull, rcAdd1] at hq ⊢; split <;> omega
      have hMs2Mask := msStep_mask hst2
      have hP2 : P_inf H2 (UnivTcCicEnvWpCacheBase.sfGetMap cs .inferOnly) :=
        hPm H_real H2 _ (UnivTcCicEnvWpCacheBase.sfGetMap cs .inferOnly) (by
          intro e he hs
          obtain ⟨kE, _, hk, _⟩ := hcsWf.2.2.2.2.2.1 e he hs
          have h1 := (UnivTcCicUnifiedWpBase.sfMapSlotRc_pos_of_mem he hs).1
          have h2 : UnivTcCicUnifiedWpBase.sfMapSlotRc
              (UnivTcCicEnvWpCacheBase.sfGetMap cs .inferOnly).es e.key ≤
              UnivTcCicUnifiedWpBase.sfTcCachesMapRc cs e.key := by
            dsimp only [UnivTcCicEnvWpCacheBase.sfGetMap]
            unfold UnivTcCicUnifiedWpBase.sfTcCachesMapRc; omega
          dsimp only [rcSupp, R_base, R_loc, msLocRc]; omega) hle12_R hP
      have hm2Inv : khdInvInf cfg rawBase extInv P_inf H2_sub (rcAdd1 R nxt)
          (bufA A data capB) (bufF data capB ptrs F) d k m2 :=
        khd_repack_sameCs_direct (extInv := extInv) (R := R) (R' := rcAdd1 R nxt) extMono hC hP2
          hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLiveR hcsWf hfl herr0
          hlen hch hlp hng hngIdx hle12_R (hEqN ▸ hSt2) hSub2 hm2
      have hnxtSub : LiveExprIn H2_sub nxt (.app curE aE) :=
        liveExprIn_of_strictSub hSub2 (TwoZoneReach.root (by
          unfold rcSupp rcFull rcAdd1; simp; omega)) hnxt
      have hptrs2 : ∀ p ∈ ptrs, ∃ eP, LiveExprIn H2_sub p eP ∧ RcReachMs cfg.R_env R H2_sub p := by
        intro p hp; obtain ⟨eP, heP, hRp⟩ := hptrs0 p hp
        have ⟨hnd0, hL0⟩ := khd_msReach_live_mask hInv0
        exact ⟨eP, liveExprIn_mask_iff.mp (liveExprIn_msStep hMs2Mask
          (rcReachMs_mask_iff.mpr hRp) (liveExprIn_mask_iff.mpr heP)),
          rcReachMs_mask_iff.mp (UnivTcTotalTermBase.rcReachMs_step hnd0
            (fun q hq => hL0 q (by dsimp only [rcSupp, rcFull, rcAdd1] at hq ⊢; split <;> omega))
            hMs2Mask (rcReachMs_mask_iff.mpr hRp))⟩
      exact ih true H2_sub nxt (.app curE aE) m2 (by omega) (Or.inl rfl)
        (fun _ => ⟨curE, aE, rfl⟩) hm2Inv hnxtSub hptrs2
        fun r H3 m3 hMs3 hm3 hr3 =>
          hQ0 r H3 m3 (khd_msStep_mask_trans_add1 hInv0 hMs2Mask hMs3) hm3 hr3

end

#assert_std3 khd_instLParams_empty_ok
#assert_std3 khd_instRev_const_ok
#assert_std3 khd_u64VecAlloc_ok
#assert_std3 khd_u64VecFill_exact_ok
#assert_std3 khd_u64VecFree_ok
#assert_std3 khd_isQuotInit_cs_ok
#assert_std3 khd_isQuotName_sem_ok
#assert_std3 khd_envFind_ok
#assert_std3 khd_isNatSucc_app3_ok
#assert_std3 khd_isNatSucc_lit_ok
#assert_std3 khd_applyRevArgs_pos_isApp_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqOps
