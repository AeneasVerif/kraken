/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireGates
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Driver Body Close — Non-Inductive (`AX`, `DEFN`, `THM`, `QUOT`) Mode-V Total Safety
(`SingleFile/UnivV2DriverBodyCloseSafe`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, ZERO new open hypothesis structures):

1. **`v2AdMvRunMem` & `v2AdTc4Safe`** (plain `@[expose] def`s, ZERO new `structure`s):
   parametric Mode-V/Plain `lk_env_add_decl` execution invariant carrying `lkSfCtxMem` with
   V2's `(hooks, 64#64, 128#64)` and arbitrary `HookInv` (`sfPlainHookInv` OR
   `lkSfV2ModeVBlkInv sfSafeTcInv`), plus the `4`-callback (`check`, `ensure_sort`, `is_prop`,
   `is_def_eq`) indirect-call total-safety predicate.
2. **`v2AddDeclNonIndSafe_of_tc4_and_ind`**:
   discharges `lkEnvAddDeclExtSpec` total memory safety for ALL `4` non-inductive supported
   declaration kinds (`axDecl`, `defnDecl` [safe + unsafe rollback], `thmDecl`, `quotDecl`)
   directly from MR 106's `lkExprCheckStructuralSafeSpec`, `lkEnvUpdateCleanSingleSafeSpec`, and
   `lkEnvAddQuotSafeSpec`, leaving ONLY `v2AdTc4Safe` and the `inductDecl` dispatch hook!
3. **`v2AdTc4Safe_of_v2Plug_live` & `v2AddDeclMvSafe_of_v2Plug_and_ind`**:
   discharges `v2AdTc4Safe` directly from MR 172's live hit/miss
   `UnivV2AccelTcPlugTop.lkSfV2Ad4_budgetApi_v2Plug_live` (real compiled `sfV2AdTcEnv`),
   leaving ONLY the exact `P4-CacheWf` state bridge and the `inductDecl` hook!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverBodyCloseSafe

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.Quot Env.ProofsEnv Env.ProofsUpstreamBase Env.Std3CleanCacheWp
open Env.ProofsDecl Env.AddDecl Env.AddDeclProofs Env.QuotProofs
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpState hiding SpecMono lkCps lkCps_mono wp_call_m
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness NativeBinCb NativeBinWpCore NativeBinWp
open NativeBinMulti
open FullWpCanon FullWpDecode FullWpBadHdr FullWpL1Env FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivAddIndTotalSafeBase (lkDecodeEnvData_preserve_on lkDecodeTcStateData_preserve_on)
open UnivAddDeclIndWp (SfSupportedDecl)
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv UnivDeclStepTotalSafeTcBase
open UnivDeclStepTotalSafeAddDeclBase UnivDeclStepTotalSafeAddDeclHelpers
open UnivAddDeclLeafTotalSafeStructBase UnivAddDeclLeafTotalSafeStruct
open UnivLeafUpdQuotSafeUpd UnivLeafQuotSafeCore
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicEnvWpCtors (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (rcUnit lkEnvLiveMemVerCov)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH liveExprIn_liveObjAtH)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcTotalTermBase (MsStep RcReachMs)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec SfV2AdPreInv)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcPlugBridge UnivV2AccelTcPlugTop
open UnivModeVTotalSafeCb (lkCpp0MkProdNatNatGenSpec lkCpp0MkResOkPairGenSpec)
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop UnivV2DriverWpModeV
open UnivV2CapstoneWireGates
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2DriverBodyCloseSafe leaked arch imports: {arch.toList}"

/-! ## 0. Parametric Mode-V/Plain `v2AdMvRunMem` & `v2AdTc4Safe` Predicates -/

public section

/-- Parametric preserved-raw-pointer predicate for V2 `lk_env_add_decl` steps (preserving
`envRaw`, `stRaw`, `ctxRaw`, `opsRaw`, `KeepRawHook`, and caller `F_out`). -/
@[expose] def v2AdMvKeep (envRaw stRaw ctxRaw opsRaw : BitVec 64)
    (KeepRawHook : BitVec 64 → Prop) (F_out : Mem 64 → Prop) (q : BitVec 64) : Prop :=
  q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨ KeepRawHook q ∨ ∀ mF, F_out mF → q ∈ mF

/-- Parametric Mode-V/Plain execution invariant across `lk_env_add_decl` steps: carries
`lkSfCtxMem` with V2's `(hooks, 64#64, 128#64)` alongside `HookInv st hBag`, `envData.mem`,
`tcData.mem`, and `lkAddDeclTcOpsMem`. -/
@[expose] def v2AdMvRunMem (rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
    (HookInv : DecodeSt → Bag → Mem 64 → Prop) (rest : Bag) (F_out : Mem 64 → Prop)
    (st : DecodeSt) (ex hBag : Bag) (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
    (le errSlot : BitVec 32) (m : Mem 64) : Prop :=
  sfSafeEnvInv st envRaw envData ∧ sfSafeTcInv st stRaw envRaw tcData ∧
  (lkDecodeModel.inv rt st (bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag rest)))) ⋆
   envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆ HookInv st hBag ⋆
   lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
   lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) m

/-- Plain `Prop` `4`-callback indirect-call total-safety contract for V2's `4` TC adapters
(`pChk`, `pES`, `pIP`, `pDE`) over `v2AdMvRunMem` (universal over any `rest` containing
`needRoots`, ZERO new `structure`s!). -/
@[expose] def v2AdTc4Safe (Ψ_ad : CodeSpecEnv)
    (rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
    (HookInv : DecodeSt → Bag → Mem 64 → Prop) (KeepRawHook : BitVec 64 → Prop)
    (needRoots : Bag) (F_out : Mem 64 → Prop) : Prop :=
  (∀ (rest : Bag) (e lp : BitVec 64) (eV : LkExpr) (lpsV : List LkName)
      (safety le errSlot : BitVec 32) (st : DecodeSt) (ex hBag : Bag)
      (ed : LkDecodeEnvData) (td : LkDecodeTcStateData) (m : Mem 64) (Q : Post [i64]),
    (∀ q, 0 < needRoots q → 0 < rest q) →
    LiveExprIn st.1 e eV → HeapReach st.1 (fun q => 0 < rest q) e →
    LiveLpsIn st.1 lp lpsV → HeapReach st.1 (fun q => 0 < rest q) lp →
    v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
      st ex hBag ed td le errSlot m →
    (∀ (r : BitVec 64) (st' : DecodeSt) (ex' hBag' : Bag) (td' : LkDecodeTcStateData)
        (le' errOut : BitVec 32) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out) →
      (r ≠ 0#64 → ∃ rV : LkExpr, LiveExprIn st'.1 r rV) →
      v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out
        st' ex' hBag' ed td' le' errOut m' → Q (r, ()) m') →
    Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
  (∀ (rest : Bag) (se oe : BitVec 64) (seV : LkExpr) (safety le errSlot : BitVec 32)
      (st : DecodeSt) (ex hBag : Bag) (ed : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (m : Mem 64) (Q : Post [i64]),
    (∀ q, 0 < needRoots q → 0 < rest q) →
    LiveExprIn st.1 se seV → HeapReach st.1 (fun q => 0 < rest q) se →
    (oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn st.1 oe oeV) ∧
      HeapReach st.1 (fun q => 0 < rest q) oe) →
    v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
      st ex hBag ed td le errSlot m →
    (∀ (r : BitVec 64) (st' : DecodeSt) (ex' hBag' : Bag) (td' : LkDecodeTcStateData)
        (le' errOut : BitVec 32) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out) →
      (r ≠ 0#64 → ∃ uV : LkLevel, LiveExprIn st'.1 r (.sort uV)) →
      v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out
        st' ex' hBag' ed td' le' errOut m' → Q (r, ()) m') →
    Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
  (∀ (rest : Bag) (ty : BitVec 64) (tyV : LkExpr) (safety le errSlot : BitVec 32)
      (st : DecodeSt) (ex hBag : Bag) (ed : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (m : Mem 64) (Q : Post [i32]),
    (∀ q, 0 < needRoots q → 0 < rest q) →
    LiveExprIn st.1 ty tyV → HeapReach st.1 (fun q => 0 < rest q) ty →
    v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
      st ex hBag ed td le errSlot m →
    (∀ (res : BitVec 32) (st' : DecodeSt) (ex' hBag' : Bag) (td' : LkDecodeTcStateData)
        (le' errOut : BitVec 32) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out) →
      v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
        st' ex' hBag' ed td' le' errOut m' → Q (res, ()) m') →
    Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
      (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
  (∀ (rest : Bag) (t s : BitVec 64) (tV sV : LkExpr) (safety le errSlot : BitVec 32)
      (st : DecodeSt) (ex hBag : Bag) (ed : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (m : Mem 64) (Q : Post [i32]),
    (∀ q, 0 < needRoots q → 0 < rest q) →
    LiveExprIn st.1 t tV → HeapReach st.1 (fun q => 0 < rest q) t →
    LiveExprIn st.1 s sV → HeapReach st.1 (fun q => 0 < rest q) s →
    v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
      st ex hBag ed td le errSlot m →
    (∀ (res : BitVec 32) (st' : DecodeSt) (ex' hBag' : Bag) (td' : LkDecodeTcStateData)
        (le' errOut : BitVec 32) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out) →
      v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
        st' ex' hBag' ed td' le' errOut m' → Q (res, ()) m') →
    Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False))

end

/-! ## 1. Private Step Helpers for `v2AdMvRunMem` (Non-Inductive `AX`, `DEFN`, `THM`, `QUOT`) -/

private theorem mv_cell64_mem_base {a v : BitVec 64} {m : Mem 64} (hc : cell64 a v m) : a ∈ m :=
  region_mem_base (by decide) (cell_to_region (b := 8) hc)

private theorem mv_liveName_ne_zero {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

private theorem mv_liveCInfo_ne_zero {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) : p ≠ 0#64 := by
  cases ci <;> (rcases h with ⟨_, hc, _⟩; exact hc.1)

private theorem mv_liveExpr_ne_zero {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : p ≠ 0#64 := by
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | const _ _ | app _ _ | mdata _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases h with ⟨_, _, _, hc, _⟩; exact hc.1
  | letE _ _ _ _ _ => rcases h with ⟨_, _, _, _, hc, _⟩; exact hc.1

private theorem mv_liveExpr_ctor_data {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) :
    ∃ (tag : Nat) (objs : List (BitVec 64)) (tail : List UInt8),
      tag ≤ 11 ∧ objs.length ≤ 4 ∧ tail.length ≤ 1 ∧
      LkTwoZoneCtor H LkPersistMap.empty p tag objs (scalarToBytes i64 e.data ++ tail) := by
  cases e with
  | bvar _ =>
    rcases h with ⟨a, hc, _⟩; exact ⟨0, [a], [], by decide, by simp, by decide, by simpa using hc⟩
  | fvar _ =>
    rcases h with ⟨a, hc, _⟩; exact ⟨1, [a], [], by decide, by simp, by decide, by simpa using hc⟩
  | mvar _ =>
    rcases h with ⟨a, hc, _⟩; exact ⟨2, [a], [], by decide, by simp, by decide, by simpa using hc⟩
  | sort _ =>
    rcases h with ⟨a, hc, _⟩; exact ⟨3, [a], [], by decide, by simp, by decide, by simpa using hc⟩
  | const _ _ =>
    rcases h with ⟨a, b, hc, _⟩
    exact ⟨4, [a, b], [], by decide, by simp, by decide, by simpa using hc⟩
  | app _ _ =>
    rcases h with ⟨a, b, hc, _⟩
    exact ⟨5, [a, b], [], by decide, by simp, by decide, by simpa using hc⟩
  | lam _ _ _ bi =>
    rcases h with ⟨a, b, c, hc, _⟩
    exact ⟨6, [a, b, c], [bi.toU8.toNat.toUInt8], by decide, by simp, by simp, hc⟩
  | forallE _ _ _ bi =>
    rcases h with ⟨a, b, c, hc, _⟩
    exact ⟨7, [a, b, c], [bi.toU8.toNat.toUInt8], by decide, by simp, by simp, hc⟩
  | letE _ _ _ _ nd =>
    rcases h with ⟨a, b, c, d, hc, _⟩
    exact ⟨8, [a, b, c, d], [if nd then 1 else 0], by decide, by simp, by simp, hc⟩
  | lit _ =>
    rcases h with ⟨a, hc, _⟩; exact ⟨9, [a], [], by decide, by simp, by decide, by simpa using hc⟩
  | mdata _ _ =>
    rcases h with ⟨a, b, hc, _⟩
    exact ⟨10, [a, b], [], by decide, by simp, by decide, by simpa using hc⟩
  | proj _ _ _ =>
    rcases h with ⟨a, b, c, hc, _⟩
    exact ⟨11, [a, b, c], [], by decide, by simp, by decide, by simpa using hc⟩

private theorem mv_decodeInv_expr_hdr_data {rt e : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {eV : LkExpr}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (he : LiveExprIn st.1 e eV) :
    e ≠ 0#64 ∧ isTaggedScalar e = false ∧
    ∃ (o : LkHeapObj) (F : Mem 64 → Prop),
      o.hdr.tag.toNat ≤ 11 ∧ 16 + o.hdr.other.toNat * 8 ≤ o.hdr.csSz.toNat ∧
      (LeanObjHdr.bytesRep.atPtr e o.hdr ⋆
       cell64 (e + 8#64 + (o.hdr.other.setWidth 64 <<< 3)) eV.data ⋆ F) m := by
  obtain ⟨tag, objs, tail, htagLe, hlenLe, htailLe, hc⟩ := mv_liveExpr_ctor_data he
  rcases hc with ⟨heNe, heNs, ⟨o, ho, htag, hoth, hpay⟩ | ⟨_, hp0, _⟩⟩
  · obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hR⟩ := sep_iff.mp hm
    have hmem : e ∈ w.addrs := (w.domH e).mp ⟨o, ho⟩
    have hcomb : (lkHeapObjsMem st.1 w.addrs ⋆
        (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ R)) m := by
      have t : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
      unfold LkDecodeZoneData.mem at t; fperm t
    have hObjSep : ∀ {addrs : List (BitVec 64)} {F0 : Mem 64 → Prop},
        e ∈ addrs → (lkHeapObjsMem st.1 addrs ⋆ F0) m → ∃ F, (o.atPtr e ⋆ F) m := by
      intro addrs; induction addrs with
      | nil => intro _ hp; cases hp
      | cons a as ih =>
        intro F0 hp h0; dsimp only [lkHeapObjsMem] at h0
        rcases List.mem_cons.mp hp with rfl | htl
        · rw [ho] at h0; exact ⟨lkHeapObjsMem st.1 as ⋆ F0, by fperm h0⟩
        · cases hma : st.1 a with
          | none =>
            rw [hma] at h0
            obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp h0
            obtain ⟨_, _, _, _, hFalse, _⟩ := sep_iff.mp hF
            exact False.elim hFalse
          | some oa =>
            rw [hma] at h0
            exact ih htl (by fperm h0 : (lkHeapObjsMem st.1 as ⋆ (oa.atPtr a ⋆ F0)) m)
    obtain ⟨F0, hF0⟩ := hObjSep hmem hcomb
    have hcs := (w.objWf e o (Or.inl ho)).2.2.2.2.2.2.1 objs
      (scalarToBytes i64 eV.data ++ tail) hpay
    have hlenS : (scalarToBytes i64 eV.data).length = 8 := scalarToBytes_length i64 eV.data
    simp only [List.length_append, hlenS] at hcs
    have hsp := Mem.At_append_sep (scalarToBytes i64 eV.data) tail
      (e + BitVec.ofNat 64 (8 + objs.length * 8)) (by omega)
    rw [hlenS] at hsp
    have hCellEq : bytes (e + BitVec.ofNat 64 (8 + objs.length * 8))
        (scalarToBytes i64 eV.data ++ tail) =
        (cell64 (e + BitVec.ofNat 64 (8 + objs.length * 8)) eV.data ⋆
         bytes (e + BitVec.ofNat 64 (8 + objs.length * 8) + 8#64) tail) := hsp
    have haddr : e + BitVec.ofNat 64 (8 + objs.length * 8) =
        e + 8#64 + (o.hdr.other.setWidth 64 <<< 3) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
        BitVec.toNat_setWidth, show (8#64 : BitVec 64).toNat = 8 from rfl]
      have hlt8 : o.hdr.other.toNat < 256 := o.hdr.other.isLt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hoth]
      simp only [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : objs.length < 2 ^ 64)]
      rw [Nat.mod_eq_of_lt (by omega : objs.length * 2 ^ 3 < 2 ^ 64)]
    dsimp only [LkHeapObj.atPtr] at hF0; rw [hpay] at hF0; dsimp only [LkObjPayload.atPtr] at hF0
    rw [hCellEq, haddr] at hF0
    exact ⟨heNe, heNs, o, _, by omega, by omega, by fperm hF0⟩
  · cases hp0

private theorem mv_checkNoMVarNoFVar {rt e : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {eV : LkExpr} {Q : Post [i32]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (he : LiveExprIn st.1 e eV)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    lkCheckNoMVarNoFVarSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨heNe, heNs, o, F, htagLe, hcs, hF⟩ := mv_decodeInv_expr_hdr_data hm he
  dsimp only [lkCheckNoMVarNoFVarSpec]
  rw [ite_eq_right (not_or.mpr ⟨heNe, by rw [heNs]; decide⟩)]
  refine ⟨o.hdr, _, by fperm hF, ?_⟩
  by_cases ht2 : o.hdr.tag.setWidth 32 = 2#32
  · rw [ite_eq_left ht2]; exact hQ _
  rw [ite_eq_right ht2]
  have hng : (11#32 : BitVec 32).ult (o.hdr.tag.setWidth 32) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_setWidth,
      show (11#32 : BitVec 32).toNat = 11 from rfl]
    have hlt8 : o.hdr.tag.toNat < 256 := o.hdr.tag.isLt
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [hng]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right (by omega : ¬ (o.hdr.csSz.toNat < 16 + o.hdr.other.toNat * 8))]
  exact ⟨eV.data, _, by fperm hF, hQ _⟩

private theorem mv_checkNoLooseBVars {rt e : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {eV : LkExpr} {Q : Post [i32]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (he : LiveExprIn st.1 e eV)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    lkCheckNoLooseBVarsSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨heNe, heNs, o, F, htagLe, hcs, hF⟩ := mv_decodeInv_expr_hdr_data hm he
  dsimp only [lkCheckNoLooseBVarsSpec]
  rw [ite_eq_right (not_or.mpr ⟨heNe, by rw [heNs]; decide⟩)]
  refine ⟨o.hdr, _, by fperm hF, ?_⟩
  by_cases ht0 :
      o.hdr.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (o.hdr.tag.setWidth 32) = true
  · rw [ite_eq_left ht0]; exact hQ _
  rw [ite_eq_right ht0]
  rw [ite_eq_right (by omega : ¬ (o.hdr.csSz.toNat < 16 + o.hdr.other.toNat * 8))]
  exact ⟨eV.data, _, by fperm hF, hQ _⟩

private theorem mv_sep_tighten {P Q : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q) m) :
    ∃ mP, (Eq mP ⋆ Q) m ∧ P mP := by
  obtain ⟨mP, mQ, hu, hd, hP, hQ⟩ := sep_iff.mp h
  exact ⟨mP, sep_iff.mpr ⟨mP, mQ, hu, hd, rfl, hQ⟩, hP⟩

private theorem mv_tcMem_mem_base {td : LkDecodeTcStateData} {st : DecodeSt}
    {stRaw rt pool envRaw : BitVec 64} {m : Mem 64}
    (hT : td.mem st stRaw rt pool envRaw m) : stRaw ∈ m := by
  unfold LkDecodeTcStateData.mem at hT
  exact sep_mem_of_left hT fun _ hT => sep_mem_of_left hT fun _ hT =>
    sep_mem_of_left hT fun _ hT => sep_mem_of_left hT fun _ hT =>
    sep_mem_of_left hT fun _ hT => sep_mem_of_left hT fun _ hT =>
    sep_mem_of_left hT fun _ hT => sep_mem_of_left hT fun _ hT =>
    sep_mem_of_left hT fun _ hT => sep_mem_of_left hT fun _ hT =>
    sep_mem_of_left hT fun _ hc => mv_cell64_mem_base hc

private theorem mv_ctxMem_mem_base {ctx st hooks mrd fuel : BitVec 64} {le pad : BitVec 32}
    {m : Mem 64} (hC : lkSfCtxMem ctx st hooks mrd fuel le pad m) : ctx ∈ m := by
  unfold lkSfCtxMem at hC
  exact sep_mem_of_left hC fun _ hC => sep_mem_of_left hC fun _ hC =>
    sep_mem_of_left hC fun _ hC => sep_mem_of_left hC fun _ hC =>
    sep_mem_of_left hC fun _ hc => mv_cell64_mem_base hc

private theorem mv_opsMem_mem_base {ops f0 f1 f2 f3 f4 f5 : BitVec 64} {e0 e1 : BitVec 32}
    {m : Mem 64} (hO : lkAddDeclTcOpsMem ops f0 f1 f2 f3 f4 f5 e0 e1 m) : ops ∈ m := by
  unfold lkAddDeclTcOpsMem at hO
  exact sep_mem_of_left hO fun _ hO => sep_mem_of_left hO fun _ hO =>
    sep_mem_of_left hO fun _ hO => sep_mem_of_left hO fun _ hO =>
    sep_mem_of_left hO fun _ hO => sep_mem_of_left hO fun _ hO =>
    sep_mem_of_left hO fun _ hc => mv_cell64_mem_base hc

private theorem mv_env_keep_to_mvKeep {envRaw stRaw ctxRaw opsRaw rt hooks pChk pES pIP pDE pAI :
    BitVec 64} {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {F_out : Mem 64 → Prop} {st : DecodeSt} {hBag : Bag} {td : LkDecodeTcStateData}
    {le errSlot : BitVec 32}
    (hHookBase : ∀ mH, HookInv st hBag mH → ∀ q, KeepRawHook q → q ∈ mH)
    (q : BitVec 64)
    (hq : v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out q) :
    q = envRaw ∨ ∀ mF,
      (td.mem st stRaw rt 0#64 envRaw ⋆ HookInv st hBag ⋆
       lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) mF → q ∈ mF := by
  rcases hq with rfl | rfl | rfl | rfl | hk | hF
  · exact Or.inl rfl
  · right; intro _ hm
    exact sep_mem_of_left hm fun _ hm => sep_mem_of_left hm fun _ hm =>
      sep_mem_of_left hm fun _ hm => sep_mem_of_left hm fun _ hT => mv_tcMem_mem_base hT
  · right; intro _ hm
    exact sep_mem_of_left hm fun _ hm => sep_mem_of_left hm fun _ hm =>
      mem_of_sep_r_ad hm fun _ hC => mv_ctxMem_mem_base hC
  · right; intro _ hm
    exact sep_mem_of_left hm fun _ hm => mem_of_sep_r_ad hm fun _ hO => mv_opsMem_mem_base hO
  · right; intro _ hm
    exact sep_mem_of_left hm fun _ hm => sep_mem_of_left hm fun _ hm =>
      sep_mem_of_left hm fun _ hm => mem_of_sep_r_ad hm fun _ hH => hHookBase _ hH q hk
  · right; intro _ hm
    exact mem_of_sep_r_ad hm hF

private theorem mv_lift_td_hook_eq {st st' : DecodeSt} {ex hBag rest needRoots : Bag}
    {rt envRaw stRaw : BitVec 64} {td : LkDecodeTcStateData}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {mT mH : Mem 64} {R : Mem 64 → Prop}
    (hHookLoc : SfHookInvLocal needRoots HookInv)
    (hNeed : ∀ q, 0 < needRoots q → 0 < rest q)
    (hT : td.mem st stRaw rt 0#64 envRaw mT) (hH : HookInv st hBag mH)
    (hp : LkDecodePreservesOn st st' (bagAdd ex (bagAdd td.bag (bagAdd hBag rest)))
      (fun q => q = envRaw ∨ ∀ mF, (Eq mT ⋆ Eq mH ⋆ R) mF → q ∈ mF)) :
    td.mem st' stRaw rt 0#64 envRaw mT ∧ HookInv st' hBag mH := by
  have hInT : ∀ q, q ∈ mT → ∀ mF, (Eq mT ⋆ Eq mH ⋆ R) mF → q ∈ mF := fun q hq _ hmF =>
    sep_mem_of_left (by fperm hmF : (Eq mT ⋆ (Eq mH ⋆ R)) _) fun _ he => he ▸ hq
  have hInH : ∀ q, q ∈ mH → ∀ mF, (Eq mT ⋆ Eq mH ⋆ R) mF → q ∈ mF := fun q hq _ hmF =>
    sep_mem_of_left (by fperm hmF : (Eq mH ⋆ (Eq mT ⋆ R)) _) fun _ he => he ▸ hq
  refine ⟨lkDecodeTcStateData_preserve_on hT fun q sz tk hq hl =>
      hp.2 q sz tk (Or.inr (hInT q hq)) hl,
    hHookLoc hH (hp.mono (fun q hq => by
      dsimp only [bagAdd] at hq ⊢
      by_cases h1 : 0 < hBag q
      · omega
      · have h2 := hNeed q (by omega); omega) (fun q hq => Or.inr (hInH q hq)))⟩

private theorem mv_decPtr_step {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI ptr :
    BitVec 64} {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {needRoots rest ex hBag : Bag} {F_out : Mem 64 → Prop}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32}
    {st : DecodeSt} {m : Mem 64} {Q : Post [i32]}
    (hHookLoc : SfHookInvLocal needRoots HookInv)
    (hNeed : ∀ q, 0 < needRoots q → 0 < rest q)
    (hRun : v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      (bagAdd (bagSingle ptr) rest) F_out st ex hBag ed td le errSlot m)
    (hCont : ∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out) →
      v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
        st' ex' hBag ed td le errSlot m' → Q (rc, ()) m') :
    lkDecReachSpec (rt, ptr, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨hEnv, hTc, hm⟩
  have hb0 : bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag (bagAdd (bagSingle ptr) rest)))) =
      bagAdd (bagSingle ptr) (bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest)))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb0] at hm
  obtain ⟨mT, hm1, hT⟩ := mv_sep_tighten (by fperm hm :
    (td.mem st stRaw rt 0#64 envRaw ⋆ _) m)
  obtain ⟨mH, hm2, hH⟩ := mv_sep_tighten (by fperm hm1 : (HookInv st hBag ⋆ _) m)
  obtain ⟨mE, hm3, hE⟩ := mv_sep_tighten (by fperm hm2 : (ed.mem st envRaw ⋆ _) m)
  refine ⟨st, bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest))), _, by fperm hm3,
    fun rc st1 ex1 m1 hp1 hle1 hm4 => ?_⟩
  have hwf1 : LkHeapWf st1.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm4)).2.2.1
  have hEnv1 : sfSafeEnvInv st1 envRaw ed :=
    sfSafeEnvInv_preserve hEnv (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
      (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))) hwf1
  have hTc1 : sfSafeTcInv st1 stRaw envRaw td :=
    sfSafeTcInv_preserve hTc (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
      (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))))
  have hE1 : ed.mem st1 envRaw mE :=
    lkDecodeEnvData_preserve_on hE fun q sz tk _ hl => hp1.2 q sz tk hl
  have hT1 : td.mem st1 stRaw rt 0#64 envRaw mT :=
    lkDecodeTcStateData_preserve_on hT fun q sz tk _ hl => hp1.2 q sz tk hl
  have hH1 : HookInv st1 hBag mH :=
    hHookLoc hH (LkDecodePreservesOn.of_preservesRoots
      (hp1.mono fun q hq => by
        dsimp only [bagAdd] at hq ⊢
        by_cases h1 : 0 < hBag q
        · omega
        · have h2 := hNeed q (by omega); omega))
  have hb2 : bagAdd ex1 (bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest)))) =
      bagAdd (bagAdd ex1 ex) (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb2] at hm4
  have hm5 := sep_mono (P := Eq mE) (fun _ h => h ▸ hE1) (by fperm hm4)
  have hm6 := sep_mono (P := Eq mT) (fun _ h => h ▸ hT1) (by fperm hm5)
  have hm7 := sep_mono (P := Eq mH) (fun _ h => h ▸ hH1) (by fperm hm6)
  exact hCont rc st1 (bagAdd ex1 ex) m1
    ⟨LkDecodePreservesOn.of_preservesRoots
      (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right hq)))),
     fun p o hp ho => hle1 p o (heapReach_mono_roots
      (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right hq)))) hp) ho⟩
    ⟨hEnv1, hTc1, by fperm hm7⟩

private theorem mv_envStoreConst_step {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI ci :
    BitVec 64} {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {needRoots rest ex hBag : Bag} {F_out : Mem 64 → Prop}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32}
    {ciV : LkConstInfo} {st : DecodeSt} {m : Mem 64} {Q : Post [.bool, i32]}
    (hHookLoc : SfHookInvLocal needRoots HookInv)
    (hHookBase : ∀ stX hBX mH, HookInv stX hBX mH → ∀ q, KeepRawHook q → q ∈ mH)
    (hNeed : ∀ q, 0 < needRoots q → 0 < rest q)
    (hrtNe : rt ≠ 0#64)
    (hCi : LiveCInfoIn st.1 ci ciV) (hCiR : HeapReach st.1 (fun q => 0 < rest q) ci)
    (hRun : v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
      st ex hBag ed td le errSlot m)
    (hCont : ∀ (ok : Bool) (err : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (ed' : LkDecodeEnvData) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out) →
      v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
        st' ex' hBag ed' td le errSlot m' → Q (ok, err, ()) m') :
    lkEnvStoreConstSpec lkSfEnvAddConstLocalSpec (fun _ _ _ _ => False)
      lkEnvUpdateCleanSingleSafeSpec (rt, 0#64, envRaw, ci, 1#32, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hRun with ⟨hEnv, hTc, hm⟩
  dsimp only [lkEnvStoreConstSpec]
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  have hb0 : bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest))) =
      bagAdd ed.bag (bagAdd ex (bagAdd td.bag (bagAdd hBag rest))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb0] at hm
  obtain ⟨mT, hm1, hT⟩ := mv_sep_tighten (by fperm hm :
    (td.mem st stRaw rt 0#64 envRaw ⋆ _) m)
  obtain ⟨mH, hm2, hH⟩ := mv_sep_tighten (by fperm hm1 : (HookInv st hBag ⋆ _) m)
  let RestF := lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
  refine sfSafeEnv_addConst_step hrtNe hEnv hCi (by dsimp only [RestF]; fperm hm2 :
      (lkDecodeModel.inv rt st (bagAdd ed.bag (bagAdd ex (bagAdd td.bag (bagAdd hBag rest)))) ⋆
       ed.mem st envRaw ⋆ (Eq mT ⋆ Eq mH ⋆ RestF)) m)
    fun rc st1 ed1 m1 hp1 hEnv1 hm1' => ?_
  have hTc1 : sfSafeTcInv st1 stRaw envRaw td :=
    sfSafeTcInv_preserve hTc (hp1.1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))
      (fun _ h => False.elim h))
  obtain ⟨hT1, hH1⟩ := mv_lift_td_hook_eq hHookLoc hNeed hT hH hp1.1
  have hKeepToF : ∀ q, v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out q →
      q = envRaw ∨ ∀ mF, (Eq mT ⋆ Eq mH ⋆ RestF) mF → q ∈ mF := fun q hq => by
    have h0 := mv_env_keep_to_mvKeep (rt := rt) (hooks := hooks) (pChk := pChk) (pES := pES)
      (pIP := pIP) (pDE := pDE) (pAI := pAI) (td := td) (le := le) (errSlot := errSlot)
      (hHookBase st hBag) q hq
    rcases h0 with rfl | h1
    · exact Or.inl rfl
    · right; intro mF hmF
      have hmF1 := sep_mono (P := Eq mT) (fun _ h => h ▸ hT)
        (by fperm hmF : (Eq mT ⋆ (Eq mH ⋆ RestF)) mF)
      have hmF2 := sep_mono (P := Eq mH) (fun _ h => h ▸ hH) (by fperm hmF1)
      exact h1 mF (by dsimp only [RestF] at hmF2; fperm hmF2)
  have hp1R : LkDecodePreservesReach st st1 rest
      (v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out) :=
    hp1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hKeepToF
  have hm1a : (lkDecodeModel.inv rt st1
        (bagAdd ed1.bag (bagAdd ex (bagAdd td.bag (bagAdd hBag rest)))) ⋆
      ed1.mem st1 envRaw ⋆
      (td.mem st1 stRaw rt 0#64 envRaw ⋆ HookInv st1 hBag ⋆ RestF)) m1 := by
    have h1 := sep_mono (P := Eq mT) (fun _ h => h ▸ hT1) (by fperm hm1')
    have h2 := sep_mono (P := Eq mH) (fun _ h => h ▸ hH1) (by fperm h1)
    fperm h2
  dsimp only; by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]
    have hb1 : bagAdd ed1.bag (bagAdd ex (bagAdd td.bag (bagAdd hBag rest))) =
        bagAdd ex (bagAdd ed1.bag (bagAdd td.bag (bagAdd hBag rest))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb1] at hm1a
    exact hCont false (lkQuotErrOfEnvRc rc) st1 ex ed1 m1 hp1R
      ⟨hEnv1, hTc1, by dsimp only [RestF] at hm1a; fperm hm1a⟩
  · rw [ite_eq_right hrc, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    have hCi1 : LiveCInfoIn st1.1 ci ciV :=
      (lkDecodeDenNz_mono_on (st := st) (st' := st1) hp1R.2 (heapClosed_reach st.1 _) hCiR
        (v := .cinfo ciV) ⟨mv_liveCInfo_ne_zero hCi, hCi⟩).2
    refine ⟨st1, bagAdd ex (bagAdd td.bag (bagAdd hBag rest)), ed1, ciV,
      td.mem st1 stRaw rt 0#64 envRaw ⋆ HookInv st1 hBag ⋆ RestF, hEnv1, hCi1, hm1a,
      fun _ ed2 m2 _ hEnv2 hm2 => ?_⟩
    have hb2 : bagAdd ed2.bag (bagAdd ex (bagAdd td.bag (bagAdd hBag rest))) =
        bagAdd ex (bagAdd ed2.bag (bagAdd td.bag (bagAdd hBag rest))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb2] at hm2
    exact hCont true 0#32 st1 ex ed2 m2 hp1R
      ⟨hEnv2, hTc1, by dsimp only [RestF] at hm2; fperm hm2⟩

private theorem mv_envErase_step {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI nmPtr :
    BitVec 64} {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {needRoots rest ex hBag : Bag} {F_out : Mem 64 → Prop}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32}
    {nm : LkName} {st : DecodeSt} {m : Mem 64} {Q : Post [i32]}
    (hHookLoc : SfHookInvLocal needRoots HookInv)
    (hHookBase : ∀ stX hBX mH, HookInv stX hBX mH → ∀ q, KeepRawHook q → q ∈ mH)
    (hNeed : ∀ q, 0 < needRoots q → 0 < rest q)
    (hNm : LiveNameIn st.1 nmPtr nm)
    (hRun : v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
      st ex hBag ed td le errSlot m)
    (hCont : ∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (ed' : LkDecodeEnvData) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out) →
      v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
        st' ex' hBag ed' td le errSlot m' → Q (rc, ()) m') :
    lkEnvEraseExtSpec (rt, 0#64, envRaw, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨hEnv, hTc, hm⟩
  have hb0 : bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest))) =
      bagAdd ed.bag (bagAdd ex (bagAdd td.bag (bagAdd hBag rest))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb0] at hm
  obtain ⟨mT, hm1, hT⟩ := mv_sep_tighten (by fperm hm :
    (td.mem st stRaw rt 0#64 envRaw ⋆ _) m)
  obtain ⟨mH, hm2, hH⟩ := mv_sep_tighten (by fperm hm1 : (HookInv st hBag ⋆ _) m)
  let RestF := lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
  refine sfSafeEnv_erase_step hEnv hNm (by dsimp only [RestF]; fperm hm2 :
      (lkDecodeModel.inv rt st (bagAdd ed.bag (bagAdd ex (bagAdd td.bag (bagAdd hBag rest)))) ⋆
       ed.mem st envRaw ⋆ (Eq mT ⋆ Eq mH ⋆ RestF)) m)
    fun rc st1 ex1 ed1 m1 hp1 hEnv1 hm1' => ?_
  have hTc1 : sfSafeTcInv st1 stRaw envRaw td :=
    sfSafeTcInv_preserve hTc (hp1.1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))
      (fun _ h => False.elim h))
  obtain ⟨hT1, hH1⟩ := mv_lift_td_hook_eq hHookLoc hNeed hT hH hp1.1
  have hKeepToF : ∀ q, v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out q →
      q = envRaw ∨ ∀ mF, (Eq mT ⋆ Eq mH ⋆ RestF) mF → q ∈ mF := fun q hq => by
    have h0 := mv_env_keep_to_mvKeep (rt := rt) (hooks := hooks) (pChk := pChk) (pES := pES)
      (pIP := pIP) (pDE := pDE) (pAI := pAI) (td := td) (le := le) (errSlot := errSlot)
      (hHookBase st hBag) q hq
    rcases h0 with rfl | h1
    · exact Or.inl rfl
    · right; intro mF hmF
      have hmF1 := sep_mono (P := Eq mT) (fun _ h => h ▸ hT)
        (by fperm hmF : (Eq mT ⋆ (Eq mH ⋆ RestF)) mF)
      have hmF2 := sep_mono (P := Eq mH) (fun _ h => h ▸ hH) (by fperm hmF1)
      exact h1 mF (by dsimp only [RestF] at hmF2; fperm hmF2)
  have hm1a := sep_mono (P := Eq mH) (fun _ h => h ▸ hH1)
    (by have h1 := sep_mono (P := Eq mT) (fun _ h => h ▸ hT1) (by fperm hm1'); fperm h1)
  have hb1 : bagAdd ex1 (bagAdd ed1.bag (bagAdd ex (bagAdd td.bag (bagAdd hBag rest)))) =
      bagAdd (bagAdd ex1 ex) (bagAdd ed1.bag (bagAdd td.bag (bagAdd hBag rest))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb1] at hm1a
  exact hCont rc st1 (bagAdd ex1 ex) ed1 m1
    (hp1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hKeepToF)
    ⟨hEnv1, hTc1, by dsimp only [RestF] at hm1a; fperm hm1a⟩

private theorem mv_tcExprCall_step {Ψ_ad : CodeSpecEnv}
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI off fnPtr e a5 : BitVec 64}
    {fb safety le errSlot : BitVec 32}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {needRoots rest ex hBag : Bag} {F_out : Mem 64 → Prop}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {st : DecodeSt} {m : Mem 64}
    {Q : Post [.bool, i64, i32]}
    (hHookLoc : SfHookInvLocal needRoots HookInv)
    (hNeed : ∀ q, 0 < needRoots q → 0 < rest q)
    (hOff : (off = 0#64 ∧ fnPtr = pChk) ∨ (off = 8#64 ∧ fnPtr = pES))
    (hRun : v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
      st ex hBag ed td le errSlot m)
    (hCall : ∀ (mw : Mem 64),
      v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
        st ex hBag ed td le 0#32 mw →
      Ψ_ad fnPtr [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, a5, opsRaw + 48#64, ()) mw
        (fun (r, ()) m1 =>
          ∃ (st1 : DecodeSt) (ex1 hBag1 : Bag) (td1 : LkDecodeTcStateData) (le1 err1 : BitVec 32),
            LkDecodePreservesReach st st1 rest
              (v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out) ∧
            (r ≠ 0#64 → ∃ rV : LkExpr, LiveExprIn st1.1 r rV) ∧
            v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
              (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out
              st1 ex1 hBag1 ed td1 le1 err1 m1)
        (fun _ _ _ _ => False))
    (hCont : ∀ (ok : Bool) (r : BitVec 64) (err : BitVec 32) (st' : DecodeSt) (ex' hBag' : Bag)
        (td' : LkDecodeTcStateData) (le' errSlot' : BitVec 32) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out) →
      (ok = true → r ≠ 0#64 ∧ ∃ rV : LkExpr, LiveExprIn st'.1 r rV) →
      v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if ok then bagAdd (bagSingle r) rest else rest) F_out
        st' ex' hBag' ed td' le' errSlot' m' → Q (ok, r, err, ()) m') :
    lkTcExprCallExtSpec Ψ_ad off fb (rt, opsRaw, envRaw, safety, e, a5, ()) m Q
      (fun _ _ _ _ => False) := by
  have hm := hRun.2.2
  have hSplit : ∃ Rest, (cell64 (opsRaw + off) fnPtr ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
      cell (t := i32) (opsRaw + 48#64) errSlot ⋆ Rest) m ∧
      ∀ mw, (cell64 (opsRaw + off) fnPtr ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
        cell (t := i32) (opsRaw + 48#64) 0#32 ⋆ Rest) mw →
        v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
          st ex hBag ed td le 0#32 mw := by
    rcases hOff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨lkDecodeModel.inv rt st
          (bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest)))) ⋆
          ed.mem st envRaw ⋆ td.mem st stRaw rt 0#64 envRaw ⋆ HookInv st hBag ⋆
          lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
          cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 24#64) pDE ⋆
          cell64 (opsRaw + 32#64) pAI ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out,
        ?_, fun mw hmw => ⟨hRun.1, hRun.2.1, ?_⟩⟩
      · unfold lkAddDeclTcOpsMem at hm; rw [BitVec.add_zero]; fperm hm
      · unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw; fperm hmw
    · refine ⟨lkDecodeModel.inv rt st
          (bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest)))) ⋆
          ed.mem st envRaw ⋆ td.mem st stRaw rt 0#64 envRaw ⋆ HookInv st hBag ⋆
          lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
          cell64 opsRaw pChk ⋆ cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 24#64) pDE ⋆
          cell64 (opsRaw + 32#64) pAI ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out,
        ?_, fun mw hmw => ⟨hRun.1, hRun.2.1, ?_⟩⟩
      · unfold lkAddDeclTcOpsMem at hm; fperm hm
      · unfold lkAddDeclTcOpsMem; fperm hmw
  obtain ⟨Rest, hm1, hUpd⟩ := hSplit
  refine ⟨fnPtr, ctxRaw, errSlot, Rest, hm1, fun mw hmw => ⟨_, hCall mw (hUpd mw hmw), ?_⟩⟩
  rintro raw m1 ⟨st1, ex1, hBag1, td1, le1, err1, hp1, hLiveR, hRun1⟩
  refine ⟨err1, _, by have hm1' := hRun1.2.2; unfold lkAddDeclTcOpsMem at hm1'; fperm hm1', ?_⟩
  by_cases hbad : err1 ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hbad]
    by_cases hrne : raw ≠ 0#64
    · rw [ite_eq_left hrne]
      rw [ite_eq_right hrne] at hRun1
      exact mv_decPtr_step hHookLoc hNeed hRun1 fun _ st2 ex2 m2 hp2 hRun2 =>
        hCont false 0#64 (if err1 ≠ 0#32 then err1 else fb) st2 ex2 hBag1 td1 le1 err1 m2
          (hp1.trans hp2) (fun h => by cases h) hRun2
    · rw [ite_eq_right hrne]
      have hr0 : raw = 0#64 := Classical.not_not.mp hrne
      rw [ite_eq_left hr0] at hRun1
      exact hCont false 0#64 (if err1 ≠ 0#32 then err1 else fb) st1 ex1 hBag1 td1 le1 err1 m1
        hp1 (fun h => by cases h) hRun1
  · rw [ite_eq_right hbad]
    have hrne : raw ≠ 0#64 := fun h => hbad (Or.inr h)
    rw [ite_eq_right hrne] at hRun1
    exact hCont true raw 0#32 st1 ex1 hBag1 td1 le1 err1 m1 hp1 (fun _ => ⟨hrne, hLiveR hrne⟩) hRun1

private theorem mv_checkConstantVal_step {Ψ_ad : CodeSpecEnv}
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cval : BitVec 64}
    {safety le errSlot : BitVec 32} {cv : LkConstantVal}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {needRoots rest ex hBag : Bag} {F_out : Mem 64 → Prop}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {st : DecodeSt} {m : Mem 64}
    {Q : Post [.bool, i32]}
    (hHookLoc : SfHookInvLocal needRoots HookInv)
    (hNeed : ∀ q, 0 < needRoots q → 0 < rest q)
    (hTc4 : v2AdTc4Safe Ψ_ad rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv KeepRawHook needRoots F_out)
    (hrtNe : rt ≠ 0#64) (hOpsNe : opsRaw ≠ 0#64)
    (hCv : cv.Realizes st.1 LkPersistMap.empty cval)
    (hCvR : HeapReach st.1 (fun q => 0 < rest q) cval)
    (hRun : v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
      st ex hBag ed td le errSlot m)
    (hCont : ∀ (ok : Bool) (err : BitVec 32) (st' : DecodeSt) (ex' hBag' : Bag)
        (td' : LkDecodeTcStateData) (le' errSlot' : BitVec 32) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out) →
      v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
        st' ex' hBag' ed td' le' errSlot' m' → Q (ok, err, ()) m') :
    lkLeanCheckConstantValExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
      (rt, 0#64, envRaw, cval, safety, opsRaw, ()) m Q (fun _ _ _ _ => False) := by
  rcases cv with ⟨nm, lps, ty⟩
  rcases hCv with ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩
  have hlpR : HeapReach st.1 (fun q => 0 < rest q) lp :=
    reach_ctor_child_ad hCvR hcvC (List.mem_cons_of_mem _ List.mem_cons_self)
  have htpR : HeapReach st.1 (fun q => 0 < rest q) tp :=
    reach_ctor_child_ad hCvR hcvC
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  dsimp only [lkLeanCheckConstantValExtSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨hRun.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩)]
  rw [ite_eq_right hOpsNe]
  refine ⟨pChk, pES, _, by have hm := hRun.2.2; unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
  by_cases hcb : pChk = 0#64 ∨ pES = 0#64
  · rw [ite_eq_left hcb]
    exact hCont false 13#32 st ex hBag td le errSlot m (LkDecodePreservesReach.refl _ _ _) hRun
  rw [ite_eq_right hcb]
  refine lkDecode_fieldGet0_ctor_ad (by fperm hRun.2.2) hcvC ?_
  refine lkDecode_fieldGet1_ctor_ad (by fperm hRun.2.2) hcvC ?_
  refine lkDecode_fieldGet2_ctor_ad (by fperm hRun.2.2) hcvC ?_
  dsimp only [lkCps, lkCheckNameLocalSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1.1, mv_liveName_ne_zero hnm⟩)]
  have hb0 : bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest))) =
      bagAdd ed.bag (bagAdd ex (bagAdd td.bag (bagAdd hBag rest))) := by
    funext q; dsimp only [bagAdd]; omega
  refine sfSafeEnv_contains_step hRun.1 hnm (by have hm := hRun.2.2; rw [hb0] at hm; fperm hm)
    fun rc _ => ?_
  dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
  by_cases hrc : (if rc ≠ 0#32 then 2#32 else 0#32) ≠ 0#32
  · rw [ite_eq_left hrc]; simp only [↓reduceIte]
    exact hCont false _ st ex hBag td le errSlot m (LkDecodePreservesReach.refl _ _ _) hRun
  rw [ite_eq_right hrc]; simp only [Bool.true_eq_false, ↓reduceIte]
  dsimp only [lkCps, lkCheckDupUnivParamsSpec]
  rw [ite_eq_right (liveLpsIn_ne_zero_ad hlps)]
  refine ⟨lps, lkDecodeInv_liveLps_to_upNameListAt_ad (by fperm hRun.2.2) hlps, ?_⟩
  dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
  by_cases hndL : (if lps.Nodup then (0#32 : BitVec 32) else 13#32) ≠ 0#32
  · rw [ite_eq_left hndL]; simp only [↓reduceIte]
    exact hCont false _ st ex hBag td le errSlot m (LkDecodePreservesReach.refl _ _ _) hRun
  rw [ite_eq_right hndL]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine ⟨st, bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest))), ty, _,
    hty, by fperm hRun.2.2, fun rcS m1 hm1 => ?_⟩
  have hRun1 : v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out st ex hBag ed td le errSlot m1 := ⟨hRun.1, hRun.2.1, by fperm hm1⟩
  dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
  by_cases hrcS : rcS ≠ 0#32
  · rw [ite_eq_left hrcS]; simp only [↓reduceIte]
    exact hCont false _ st ex hBag td le errSlot m1 (LkDecodePreservesReach.refl _ _ _) hRun1
  rw [ite_eq_right hrcS]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine mv_checkNoMVarNoFVar (by fperm hRun1.2.2) hty fun rcMF => ?_
  dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
  by_cases hmf : rcMF ≠ 0#32
  · rw [ite_eq_left hmf]; simp only [↓reduceIte]
    exact hCont false _ st ex hBag td le errSlot m1 (LkDecodePreservesReach.refl _ _ _) hRun1
  rw [ite_eq_right hmf]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine mv_checkNoLooseBVars (by fperm hRun1.2.2) hty fun rcLB => ?_
  dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
  by_cases hlb : rcLB ≠ 0#32
  · rw [ite_eq_left hlb]; simp only [↓reduceIte]
    exact hCont false _ st ex hBag td le errSlot m1 (LkDecodePreservesReach.refl _ _ _) hRun1
  rw [ite_eq_right hlb]; simp only [Bool.true_eq_false, ↓reduceIte]
  -- TC `check(ty, lp)`
  dsimp only [lkCps, lkExpValCps]
  refine mv_tcExprCall_step hHookLoc hNeed (Or.inl ⟨rfl, rfl⟩) hRun1
    (fun mw hmw => hTc4.1 rest tp lp ty lps safety le 0#32 st ex hBag ed td mw _
      hNeed hty htpR hlps hlpR hmw
      fun r st2 ex2 hBag2 td2 le2 err2 m2 hp2 hLive2 hRun2 =>
        ⟨st2, ex2, hBag2, td2, le2, err2, hp2, hLive2, hRun2⟩)
    fun ok1 tySort err1 st2 ex2 hBag2 td2 le2 es2 m2 hp2 hLive2 hRun2 => ?_
  dsimp only; cases ok1
  · simp only [↓reduceIte]
    exact hCont false err1 st2 ex2 hBag2 td2 le2 es2 m2 hp2 hRun2
  simp only [Bool.true_eq_false, ↓reduceIte]
  obtain ⟨_, tySortV, hTySort2⟩ := hLive2 rfl
  have hTy2 : LiveExprIn st2.1 tp ty := liveExprIn_mono_on hp2.2 (heapClosed_reach st.1 _) htpR hty
  have hNeed2 : ∀ q, 0 < needRoots q → 0 < bagAdd (bagSingle tySort) rest q :=
    fun q hq => bagAdd_pos_right (hNeed q hq)
  have hTpR2 : HeapReach st2.1 (fun q => 0 < bagAdd (bagSingle tySort) rest q) tp :=
    heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) (lkHeapLeOn_reach_mono hp2.2 htpR)
  have hSortR2 : HeapReach st2.1 (fun q => 0 < bagAdd (bagSingle tySort) rest q) tySort :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp; omega)
  refine mv_tcExprCall_step hHookLoc hNeed2 (Or.inr ⟨rfl, rfl⟩) hRun2
    (fun mw hmw => hTc4.2.1 (bagAdd (bagSingle tySort) rest) tySort tp tySortV safety le2 0#32
      st2 ex2 hBag2 ed td2 mw _ hNeed2 hTySort2 hSortR2 (Or.inr ⟨⟨ty, hTy2⟩, hTpR2⟩) hmw
      fun r st3 ex3 hBag3 td3 le3 err3 m3 hp3 hLive3 hRun3 =>
        ⟨st3, ex3, hBag3, td3, le3, err3, hp3,
          fun hr => let ⟨uV, hu⟩ := hLive3 hr; ⟨.sort uV, hu⟩, hRun3⟩)
    fun ok2 sortRes err2 st3 ex3 hBag3 td3 le3 es3 m3 hp3 _ hRun3 => ?_
  have hp03 : LkDecodePreservesReach st st3 rest
      (v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out) :=
    hp2.trans (hp3.mono (fun _ hq => bagAdd_pos_right hq) (fun _ h => h))
  dsimp only; cases ok2
  · simp only [↓reduceIte]
    exact mv_decPtr_step hHookLoc hNeed hRun3 fun _ st4 ex4 m4 hp4 hRun4 =>
      hCont false err2 st4 ex4 hBag3 td3 le3 es3 m4 (hp03.trans hp4) hRun4
  · simp only [Bool.true_eq_false, ↓reduceIte]
    refine mv_decPtr_step (KeepRawHook := KeepRawHook) hHookLoc hNeed2 hRun3
      fun _ st4 ex4 m4 hp4 hRun4 => ?_
    have hp04 := hp03.trans (hp4.mono (fun _ hq => bagAdd_pos_right hq) (fun _ h => h))
    exact mv_decPtr_step (KeepRawHook := KeepRawHook) hHookLoc hNeed hRun4
      fun _ st5 ex5 m5 hp5 hRun5 =>
        hCont true 0#32 st5 ex5 hBag3 td3 le3 es3 m5 (hp04.trans hp5) hRun5

private theorem mv_checkValHasType_step {Ψ_ad : CodeSpecEnv}
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cval val : BitVec 64}
    {safety le errSlot : BitVec 32} {cv : LkConstantVal} {valV : LkExpr}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {needRoots rest ex hBag : Bag} {F_out : Mem 64 → Prop}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {st : DecodeSt} {m : Mem 64}
    {Q : Post [.bool, i32]}
    (hHookLoc : SfHookInvLocal needRoots HookInv)
    (hNeed : ∀ q, 0 < needRoots q → 0 < rest q)
    (hTc4 : v2AdTc4Safe Ψ_ad rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv KeepRawHook needRoots F_out)
    (hrtNe : rt ≠ 0#64) (hOpsNe : opsRaw ≠ 0#64)
    (hCv : cv.Realizes st.1 LkPersistMap.empty cval)
    (hCvR : HeapReach st.1 (fun q => 0 < rest q) cval)
    (hVal : LiveExprIn st.1 val valV)
    (hValR : HeapReach st.1 (fun q => 0 < rest q) val)
    (hRun : v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
      st ex hBag ed td le errSlot m)
    (hCont : ∀ (ok : Bool) (err : BitVec 32) (st' : DecodeSt) (ex' hBag' : Bag)
        (td' : LkDecodeTcStateData) (le' errSlot' : BitVec 32) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out) →
      v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest F_out
        st' ex' hBag' ed td' le' errSlot' m' → Q (ok, err, ()) m') :
    lkLeanCheckValHasTypeExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
      (rt, envRaw, cval, val, safety, opsRaw, ()) m Q (fun _ _ _ _ => False) := by
  rcases cv with ⟨nm, lps, ty⟩
  rcases hCv with ⟨np, lp, tp, hcvC, _, hlps, hty⟩
  have hlpR : HeapReach st.1 (fun q => 0 < rest q) lp :=
    reach_ctor_child_ad hCvR hcvC (List.mem_cons_of_mem _ List.mem_cons_self)
  have htpR : HeapReach st.1 (fun q => 0 < rest q) tp :=
    reach_ctor_child_ad hCvR hcvC
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  dsimp only [lkLeanCheckValHasTypeExtSpec]
  have hvalNe : val ≠ 0#64 := mv_liveExpr_ne_zero hVal
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨hRun.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩)]
  rw [ite_eq_right hOpsNe]
  refine ⟨pChk, pDE, _, by have hm := hRun.2.2; unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
  by_cases hcb : pChk = 0#64 ∨ pDE = 0#64
  · rw [ite_eq_left hcb]
    exact hCont false 13#32 st ex hBag td le errSlot m (LkDecodePreservesReach.refl _ _ _) hRun
  rw [ite_eq_right hcb]
  refine ⟨st, bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest))), valV, _,
    hVal, by fperm hRun.2.2, fun rcS m1 hm1 => ?_⟩
  have hRun1 : v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out st ex hBag ed td le errSlot m1 := ⟨hRun.1, hRun.2.1, by fperm hm1⟩
  dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
  by_cases hrcS : rcS ≠ 0#32
  · rw [ite_eq_left hrcS]; simp only [↓reduceIte]
    exact hCont false _ st ex hBag td le errSlot m1 (LkDecodePreservesReach.refl _ _ _) hRun1
  rw [ite_eq_right hrcS]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine mv_checkNoMVarNoFVar (by fperm hRun1.2.2) hVal fun rcMF => ?_
  dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
  by_cases hmf : rcMF ≠ 0#32
  · rw [ite_eq_left hmf]; simp only [↓reduceIte]
    exact hCont false _ st ex hBag td le errSlot m1 (LkDecodePreservesReach.refl _ _ _) hRun1
  rw [ite_eq_right hmf]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine mv_checkNoLooseBVars (by fperm hRun1.2.2) hVal fun rcLB => ?_
  dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
  by_cases hlb : rcLB ≠ 0#32
  · rw [ite_eq_left hlb]; simp only [↓reduceIte]
    exact hCont false _ st ex hBag td le errSlot m1 (LkDecodePreservesReach.refl _ _ _) hRun1
  rw [ite_eq_right hlb]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine lkDecode_fieldGet1_ctor_ad (by fperm hRun1.2.2) hcvC ?_
  refine lkDecode_fieldGet2_ctor_ad (by fperm hRun1.2.2) hcvC ?_
  dsimp only [lkCps, lkExpValCps]
  refine mv_tcExprCall_step hHookLoc hNeed (Or.inl ⟨rfl, rfl⟩) hRun1
    (fun mw hmw => hTc4.1 rest val lp valV lps safety le 0#32 st ex hBag ed td mw _
      hNeed hVal hValR hlps hlpR hmw
      fun r st2 ex2 hBag2 td2 le2 err2 m2 hp2 hLive2 hRun2 =>
        ⟨st2, ex2, hBag2, td2, le2, err2, hp2, hLive2, hRun2⟩)
    fun ok1 valTy err1 st2 ex2 hBag2 td2 le2 es2 m2 hp2 hLive2 hRun2 => ?_
  dsimp only; cases ok1
  · simp only [↓reduceIte]
    exact hCont false err1 st2 ex2 hBag2 td2 le2 es2 m2 hp2 hRun2
  simp only [Bool.true_eq_false, ↓reduceIte]
  obtain ⟨_, valTyV, hValTy2⟩ := hLive2 rfl
  have hTy2 : LiveExprIn st2.1 tp ty := liveExprIn_mono_on hp2.2 (heapClosed_reach st.1 _) htpR hty
  have hNeed2 : ∀ q, 0 < needRoots q → 0 < bagAdd (bagSingle valTy) rest q :=
    fun q hq => bagAdd_pos_right (hNeed q hq)
  have hTpR2 : HeapReach st2.1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) tp :=
    heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) (lkHeapLeOn_reach_mono hp2.2 htpR)
  have hVtR2 : HeapReach st2.1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) valTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp; omega)
  dsimp only [lkCps, lkExpBoolCps, lkTcIsDefEqExtSpec]
  have hm2 := hRun2.2.2
  simp only [↓reduceIte] at hm2
  refine ⟨pDE, ctxRaw, es2,
    lkDecodeModel.inv rt st2 (bagAdd ex2 (bagAdd ed.bag (bagAdd td2.bag (bagAdd hBag2
      (bagAdd (bagSingle valTy) rest))))) ⋆
    ed.mem st2 envRaw ⋆ td2.mem st2 stRaw rt 0#64 envRaw ⋆ HookInv st2 hBag2 ⋆
    lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le2 0#32 ⋆
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 32#64) pAI ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out,
    by unfold lkAddDeclTcOpsMem at hm2; fperm hm2, fun mw hmw => ?_⟩
  have hRun2w : v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      (bagAdd (bagSingle valTy) rest) F_out st2 ex2 hBag2 ed td2 le2 0#32 mw :=
    ⟨hRun2.1, hRun2.2.1, by unfold lkAddDeclTcOpsMem; fperm hmw⟩
  let Q0 : Post [i32] := fun r m3 =>
    ∃ (st3 : DecodeSt) (ex3 hBag3 : Bag) (td3 : LkDecodeTcStateData) (le3 err3 : BitVec 32),
      LkDecodePreservesReach st2 st3 (bagAdd (bagSingle valTy) rest)
        (v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out) ∧
      v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (bagAdd (bagSingle valTy) rest) F_out st3 ex3 hBag3 ed td3 le3 err3 m3
  refine ⟨Q0, hTc4.2.2.2 (bagAdd (bagSingle valTy) rest) valTy tp valTyV ty safety le2 0#32
    st2 ex2 hBag2 ed td2 mw Q0 hNeed2 hValTy2 hVtR2 hTy2 hTpR2 hRun2w
    (fun res st3 ex3 hBag3 td3 le3 err3 m3 hp3 hRun3 =>
      ⟨st3, ex3, hBag3, td3, le3, err3, hp3, hRun3⟩), ?_⟩
  rintro res m3 ⟨st3, ex3, hBag3, td3, le3, err3, hp3, hRun3⟩
  have hp03 := hp2.trans (hp3.mono (fun _ hq => bagAdd_pos_right hq) (fun _ h => h))
  refine ⟨err3, _, by have hm3 := hRun3.2.2; unfold lkAddDeclTcOpsMem at hm3; fperm hm3, ?_⟩
  by_cases he3 : err3 ≠ 0#32
  · rw [ite_eq_left he3]; simp only [↓reduceIte]
    exact mv_decPtr_step (KeepRawHook := KeepRawHook) hHookLoc hNeed hRun3
      fun _ st4 ex4 m4 hp4 hRun4 =>
        hCont false err3 st4 ex4 hBag3 td3 le3 err3 m4 (hp03.trans hp4) hRun4
  · rw [ite_eq_right he3]; simp only [Bool.true_eq_false, ↓reduceIte]
    cases decide (res ≠ 0#32)
    · simp only [↓reduceIte]
      exact mv_decPtr_step (KeepRawHook := KeepRawHook) hHookLoc hNeed hRun3
        fun _ st4 ex4 m4 hp4 hRun4 =>
          hCont false 3#32 st4 ex4 hBag3 td3 le3 err3 m4 (hp03.trans hp4) hRun4
    · simp only [Bool.true_eq_false, ↓reduceIte]
      exact mv_decPtr_step (KeepRawHook := KeepRawHook) hHookLoc hNeed hRun3
        fun _ st4 ex4 m4 hp4 hRun4 =>
          hCont true 0#32 st4 ex4 hBag3 td3 le3 err3 m4 (hp03.trans hp4) hRun4

/-! ## 2. Master Non-Inductive (`AX`, `DEFN`, `THM`, `QUOT`) Total-Safety Theorem -/

public section

/-- **Master Non-Inductive (`AX`, `DEFN`, `THM`, `QUOT`) Mode-V/Plain `lk_env_add_decl`
Total-Safety Discharge (`v2AddDeclNonIndSafe_of_tc4_and_ind`):**
discharges `lkEnvAddDeclExtSpec` total memory safety for ALL `4` non-inductive supported
declaration kinds (`axDecl`, `defnDecl` [safe + unsafe rollback], `thmDecl`, `quotDecl`) directly
from MR 106 leaf safety (`lkExprCheckStructuralSafeSpec`, `lkEnvUpdateCleanSingleSafeSpec`,
`lkEnvAddQuotSafeSpec`) + `v2AdTc4Safe`, leaving ONLY the `inductDecl` dispatch hook! -/
theorem v2AddDeclNonIndSafe_of_tc4_and_ind {Ψ_ad : CodeSpecEnv}
    {rt hooks envRaw stRaw declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {cCap oCap : Nat} {d : LkDecl} {st : DecodeSt} {needRoots restRoots hBag : Bag}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData}
    {F_frame : Mem 64 → Prop} {m : Mem 64}
    (hHookLoc : SfHookInvLocal needRoots HookInv)
    (hHookBase : ∀ stX hBX mH, HookInv stX hBX mH → ∀ q, KeepRawHook q → q ∈ mH)
    (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64) (hSup : SfSupportedDecl d)
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw tcData)
    (hNeed : ∀ q, 0 < needRoots q → 0 < restRoots q)
    (hden : lkDecodeModel.denDecl st declPtr d) (hrootD : 0 < restRoots declPtr)
    (hOpsLive : lkDecodeModel.rawLive st opsRaw 56 oCap)
    (hTc4 : v2AdTc4Safe Ψ_ad rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv KeepRawHook needRoots
      (lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame))
    (hIndSafe : ∀ lps nP tys isU, d = .inductDecl lps nP tys isU →
      lkTcAddInductiveExtSpec Ψ_ad (rt, opsRaw, 0#64, envRaw, declPtr, ()) m
        (fun (_ok, _err, ()) m' =>
          ∃ (st' : DecodeSt) (ex' hBag' : Bag)
            (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData)
            (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
            (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32),
            LkDecodePreservesOn st st' restRoots
              (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨
                KeepRawHook q ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
            sfSafeEnvInv st' envRaw envData' ∧ sfSafeTcInv st' stRaw envRaw tcData' ∧
            (lkDecodeModel.inv rt st'
                (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
              envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆
              HookInv st' hBag' ⋆
              lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
              lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆
              lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m')
        (fun _ _ _ _ => False))
    (hm : (lkDecodeModel.inv rt st
        (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
      envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆ HookInv st hBag ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
      lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m) :
    lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) (fun (_rc, ()) m' =>
        ∃ (st' : DecodeSt) (ex' hBag' : Bag)
          (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData)
          (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
          (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32),
          LkDecodePreservesOn st st' restRoots
            (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨
              KeepRawHook q ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
          sfSafeEnvInv st' envRaw envData' ∧ sfSafeTcInv st' stRaw envRaw tcData' ∧
          (lkDecodeModel.inv rt st'
              (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
            envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆ HookInv st' hBag' ⋆
            lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
            lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆
            lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m') m := by
  let F_out := lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
    lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame
  have hOpsNe : opsRaw ≠ 0#64 := hOpsLive.2.1
  have hDeclR : HeapReach st.1 (fun q => 0 < restRoots q) declPtr := TwoZoneReach.root hrootD
  have hRun0 : v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
      restRoots F_out st bagEmpty hBag envData tcData 0#32 0#32 m :=
    ⟨hEnv, hTc, by rw [bagAdd_empty_left]; dsimp only [F_out]; fperm hm⟩
  have hFinish : ∀ {st' : DecodeSt} {ex' hBag' : Bag}
      {ed' : LkDecodeEnvData} {td' : LkDecodeTcStateData} {le' es' : BitVec 32} {m' : Mem 64},
      LkDecodePreservesReach st st' restRoots
        (v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out) →
      v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv restRoots F_out
        st' ex' hBag' ed' td' le' es' m' →
      ∃ (st1 : DecodeSt) (ex1 hBag1 : Bag)
        (ed1 : LkDecodeEnvData) (td1 : LkDecodeTcStateData)
        (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
        (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32),
        LkDecodePreservesOn st st1 restRoots
          (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨
            KeepRawHook q ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
        sfSafeEnvInv st1 envRaw ed1 ∧ sfSafeTcInv st1 stRaw envRaw td1 ∧
        (lkDecodeModel.inv rt st1
            (bagAdd ex1 (bagAdd ed1.bag (bagAdd td1.bag (bagAdd hBag1 restRoots)))) ⋆
          ed1.mem st1 envRaw ⋆ td1.mem st1 stRaw rt 0#64 envRaw ⋆ HookInv st1 hBag1 ⋆
          lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
          lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆
          lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m' := by
    intro st' ex' hBag' ed' td' le' es' m' hp' ⟨hE', hT', hm'⟩
    refine ⟨st', ex', hBag', ed', td', stRaw, hooks, 64#64, 128#64, le', 0#32,
      pChk, pES, pIP, pDE, pAI, ctxRaw, es', 0#32,
      hp'.1.mono (fun _ hq => hq) fun q hq => ?_, hE', hT', by dsimp only [F_out] at hm'; fperm hm'⟩
    rcases hq with rfl | rfl | rfl | rfl | hk | hF
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun _ hM =>
        sep_mem_of_left (by dsimp only [F_out] at hM; fperm hM :
          (F_frame ⋆ (lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
            lkDecodeModel.rawSlack opsRaw 56 oCap)) _) hF))))
  dsimp only [TypeChecker.EngineWpState.lkCps, lkCps, lkEnvAddDeclExtSpec, lkCWrapVoidSpec,
    lkLeanAddDeclExtSpec]
  have hdeclNe : declPtr ≠ 0#64 := hden.1
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe, hdeclNe⟩⟩)]
  cases d with
  | opaqueDecl _ | mutualDefnDecl _ => exact False.elim hSup
  | axDecl av =>
    rcases av with ⟨cv, isU⟩
    rcases hden.2 with ⟨vp, hdeclC, cvp, hvC, hcv⟩
    have hvpR := reach_ctor_child_ad hDeclR hdeclC List.mem_cons_self
    have hcvR := reach_ctor_child_ad hvpR hvC List.mem_cons_self
    refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_right (by decide : (0#32 : BitVec 32) ≠ 4#32),
      ite_eq_right (by rw [hdeclC.2.1]; decide), ite_eq_left rfl]
    dsimp only [lkLeanAddAxiomGenSpec]
    rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
      not_or.mpr ⟨hdeclNe, by rw [hdeclC.2.1]; decide⟩⟩⟩)]
    refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    refine lkDecode_fieldGet0_ctor_ad (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    refine lkDecode_ctorGet0_ctor_ad (by fperm hRun0.2.2) hvC ?_
    refine lkDecode_scalarU8_ctor_ad (by fperm hRun0.2.2) hvC ?_
    dsimp only [lkCps, lkExpVoidCps]
    refine mv_checkConstantVal_step hHookLoc hNeed hTc4 hrtNe hOpsNe hcv hcvR hRun0
      fun ok _ st1 ex1 hBag1 td1 le1 es1 m1 hp1 hRun1 => ?_
    dsimp only; cases ok
    · simp only [↓reduceIte]; exact hFinish hp1 hRun1
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hCi1 : LiveCInfoIn st1.1 declPtr (.axInfo ⟨cv, isU⟩) :=
        ⟨vp, lkTwoZoneCtor_monoOn hp1.2.to_lkHeapMonoOn hDeclR hdeclC,
         cvp, lkTwoZoneCtor_monoOn hp1.2.to_lkHeapMonoOn hvpR hvC,
         liveCValIn_mono_on hp1.2 (heapClosed_reach st.1 _) hcvR hcv⟩
      refine mv_envStoreConst_step hHookLoc hHookBase hNeed hrtNe hCi1
        (lkHeapLeOn_reach_mono hp1.2 hDeclR) hRun1
        fun _ _ st2 ex2 ed2 m2 hp2 hRun2 => hFinish (hp1.trans hp2) hRun2
  | defnDecl dv =>
    rcases dv with ⟨cv, val, hints, safety, all⟩
    rcases hden.2 with ⟨vp, hdeclC, cvp, valp, hp, ap, hvC, hcv, hval, hhi, hall⟩
    have hvpR := reach_ctor_child_ad hDeclR hdeclC List.mem_cons_self
    have hcvR := reach_ctor_child_ad hvpR hvC List.mem_cons_self
    have hvalR := reach_ctor_child_ad hvpR hvC (List.mem_cons_of_mem _ List.mem_cons_self)
    refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 4#32),
      ite_eq_right (by rw [hdeclC.2.1]; decide),
      ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_left rfl]
    dsimp only [lkLeanAddDefnGenSpec]
    rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
      not_or.mpr ⟨hdeclNe, by rw [hdeclC.2.1]; decide⟩⟩⟩)]
    refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
    refine lkDecode_fieldGet0_ctor_ad (by fperm hRun0.2.2) hdeclC ?_
    refine lkDecode_ctorGet0_ctor_ad (by fperm hRun0.2.2) hvC ?_
    refine lkDecode_fieldGet1_ctor_ad (by fperm hRun0.2.2) hvC ?_
    refine lkDecode_scalarU8_ctor_ad (by fperm hRun0.2.2) hvC ?_
    dsimp only; by_cases hsaf0 : (safety.toU8.toNat.toUInt8.toBitVec.setWidth 32) = 0#32
    · rw [ite_eq_left hsaf0, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      dsimp only [lkCps, lkExpVoidCps]
      refine mv_checkConstantVal_step hHookLoc hNeed hTc4 hrtNe hOpsNe hcv hcvR hRun0
        fun ok1 _ st1 ex1 hBag1 td1 le1 es1 m1 hp1 hRun1 => ?_
      dsimp only; cases ok1
      · simp only [↓reduceIte]; exact hFinish hp1 hRun1
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have hCi1 : LiveCInfoIn st1.1 declPtr (.defnInfo ⟨cv, val, hints, safety, all⟩) :=
          ⟨vp, lkTwoZoneCtor_monoOn hp1.2.to_lkHeapMonoOn hDeclR hdeclC,
           liveDefnVal_mono_on_ad hp1.2 (heapClosed_reach st.1 _) hvpR
             ⟨cvp, valp, hp, ap, hvC, hcv, hval, hhi, hall⟩⟩
        refine mv_envStoreConst_step hHookLoc hHookBase hNeed hrtNe hCi1
          (lkHeapLeOn_reach_mono hp1.2 hDeclR) hRun1
          fun ok2 _ st2 ex2 ed2 m2 hp2 hRun2 => ?_
        have hp02 := hp1.trans hp2
        dsimp only; cases ok2
        · simp only [↓reduceIte]; exact hFinish hp02 hRun2
        · simp only [Bool.true_eq_false, ↓reduceIte,
            ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
          have hcv2 := liveCValIn_mono_on hp02.2 (heapClosed_reach st.1 _) hcvR hcv
          have hval2 := liveExprIn_mono_on hp02.2 (heapClosed_reach st.1 _) hvalR hval
          refine mv_checkValHasType_step hHookLoc hNeed hTc4 hrtNe hOpsNe hcv2
            (lkHeapLeOn_reach_mono hp02.2 hcvR) hval2 (lkHeapLeOn_reach_mono hp02.2 hvalR) hRun2
            fun ok3 _ st3 ex3 hBag3 td3 le3 es3 m3 hp3 hRun3 => ?_
          have hp03 := hp02.trans hp3
          dsimp only; cases ok3
          · simp only [↓reduceIte]
            rcases cv with ⟨nm, lps, ty⟩
            rcases hcv with ⟨np, lp, tp, hcvC, hnm, _, _⟩
            have hnpR := reach_ctor_child_ad hcvR hcvC List.mem_cons_self
            have hcvC3 := lkTwoZoneCtor_monoOn hp03.2.to_lkHeapMonoOn hcvR hcvC
            have hnm3 := liveNameIn_mono_on hp03.2 (heapClosed_reach st.1 _) hnpR hnm
            refine lkDecode_fieldGet0_ctor_ad (by fperm hRun3.2.2) hcvC3 ?_
            refine mv_envErase_step hHookLoc hHookBase hNeed hnm3 hRun3
              fun _ st4 ex4 ed4 m4 hp4 hRun4 => hFinish (hp03.trans hp4) hRun4
          · simp only [Bool.true_eq_false, ↓reduceIte]; exact hFinish hp03 hRun3
    · rw [ite_eq_right hsaf0, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      dsimp only [lkCps, lkExpVoidCps]
      refine mv_checkConstantVal_step hHookLoc hNeed hTc4 hrtNe hOpsNe hcv hcvR hRun0
        fun ok1 _ st1 ex1 hBag1 td1 le1 es1 m1 hp1 hRun1 => ?_
      dsimp only; cases ok1
      · simp only [↓reduceIte]; exact hFinish hp1 hRun1
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have hcv1 := liveCValIn_mono_on hp1.2 (heapClosed_reach st.1 _) hcvR hcv
        have hval1 := liveExprIn_mono_on hp1.2 (heapClosed_reach st.1 _) hvalR hval
        refine mv_checkValHasType_step hHookLoc hNeed hTc4 hrtNe hOpsNe hcv1
          (lkHeapLeOn_reach_mono hp1.2 hcvR) hval1 (lkHeapLeOn_reach_mono hp1.2 hvalR) hRun1
          fun ok2 _ st2 ex2 hBag2 td2 le2 es2 m2 hp2 hRun2 => ?_
        have hp02 := hp1.trans hp2
        dsimp only; cases ok2
        · simp only [↓reduceIte]; exact hFinish hp02 hRun2
        · simp only [Bool.true_eq_false, ↓reduceIte]
          have hCi2 : LiveCInfoIn st2.1 declPtr (.defnInfo ⟨cv, val, hints, safety, all⟩) :=
            ⟨vp, lkTwoZoneCtor_monoOn hp02.2.to_lkHeapMonoOn hDeclR hdeclC,
             liveDefnVal_mono_on_ad hp02.2 (heapClosed_reach st.1 _) hvpR
               ⟨cvp, valp, hp, ap, hvC, hcv, hval, hhi, hall⟩⟩
          refine mv_envStoreConst_step hHookLoc hHookBase hNeed hrtNe hCi2
            (lkHeapLeOn_reach_mono hp02.2 hDeclR) hRun2
            fun _ _ st3 ex3 ed3 m3 hp3 hRun3 => hFinish (hp02.trans hp3) hRun3
  | thmDecl tv =>
    rcases tv with ⟨cv, val, all⟩
    rcases hden.2 with ⟨vp, hdeclC, cvp, valp, ap, hvC, hcv, hval, hall⟩
    have hvpR := reach_ctor_child_ad hDeclR hdeclC List.mem_cons_self
    have hcvR := reach_ctor_child_ad hvpR hvC List.mem_cons_self
    have hvalR := reach_ctor_child_ad hvpR hvC (List.mem_cons_of_mem _ List.mem_cons_self)
    refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 4#32),
      ite_eq_right (by rw [hdeclC.2.1]; decide),
      ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 0#32),
      ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 1#32), ite_eq_left rfl]
    dsimp only [lkLeanAddThmGenSpec]
    rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
      not_or.mpr ⟨hdeclNe, by rw [hdeclC.2.1]; decide⟩⟩⟩)]
    refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_right (by decide : ¬ (2#32 : BitVec 32) ≠ 2#32)]
    refine lkDecode_fieldGet0_ctor_ad (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_right hOpsNe]
    refine ⟨pIP, _, by have hm0 := hRun0.2.2; unfold lkAddDeclTcOpsMem at hm0; fperm hm0, ?_⟩
    by_cases hip : pIP = 0#64
    · rw [ite_eq_left hip]; exact hFinish (LkDecodePreservesReach.refl _ _ _) hRun0
    rw [ite_eq_right hip]
    refine lkDecode_ctorGet0_ctor_ad (by fperm hRun0.2.2) hvC ?_
    rcases cv with ⟨nm, lps, ty⟩
    rcases hcv with ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩
    have htpR := reach_ctor_child_ad hcvR hcvC
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine lkDecode_fieldGet2_ctor_ad (by fperm hRun0.2.2) hcvC ?_
    refine lkDecode_fieldGet1_ctor_ad (by fperm hRun0.2.2) hvC ?_
    dsimp only [lkCps, lkExpVoidCps]
    refine mv_checkConstantVal_step (cv := ⟨nm, lps, ty⟩) hHookLoc hNeed hTc4 hrtNe hOpsNe
      ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩ hcvR hRun0
      fun ok1 _ st1 ex1 hBag1 td1 le1 es1 m1 hp1 hRun1 => ?_
    dsimp only; cases ok1
    · simp only [↓reduceIte]; exact hFinish hp1 hRun1
    · simp only [Bool.true_eq_false, ↓reduceIte]
      dsimp only [lkCps, lkExpBoolCps, lkTcIsPropExtSpec]
      have hty1 := liveExprIn_mono_on hp1.2 (heapClosed_reach st.1 _) htpR hty
      have hm1 := hRun1.2.2
      refine ⟨pIP, ctxRaw, es1,
        lkDecodeModel.inv rt st1 (bagAdd ex1 (bagAdd envData.bag (bagAdd td1.bag
          (bagAdd hBag1 restRoots)))) ⋆
        envData.mem st1 envRaw ⋆ td1.mem st1 stRaw rt 0#64 envRaw ⋆ HookInv st1 hBag1 ⋆
        lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le1 0#32 ⋆
        cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 24#64) pDE ⋆
        cell64 (opsRaw + 32#64) pAI ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out,
        by unfold lkAddDeclTcOpsMem at hm1; fperm hm1, fun mw hmw => ?_⟩
      have hRun1w : v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          restRoots F_out st1 ex1 hBag1 envData td1 le1 0#32 mw :=
        ⟨hRun1.1, hRun1.2.1, by unfold lkAddDeclTcOpsMem; fperm hmw⟩
      let Q0 : Post [i32] := fun r m2 =>
        ∃ (st2 : DecodeSt) (ex2 hBag2 : Bag) (td2 : LkDecodeTcStateData) (le2 err2 : BitVec 32),
          LkDecodePreservesReach st1 st2 restRoots
            (v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook
              (lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆
                F_frame)) ∧
          v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
            restRoots
            (lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆
              F_frame)
            st2 ex2 hBag2 envData td2 le2 err2 m2
      refine ⟨Q0, hTc4.2.2.1 restRoots tp ty 1#32 le1 0#32 st1 ex1 hBag1 envData td1 mw Q0
        hNeed hty1 (lkHeapLeOn_reach_mono hp1.2 htpR) hRun1w
        (fun res st2 ex2 hBag2 td2 le2 err2 m2 hp2 hRun2 =>
          ⟨st2, ex2, hBag2, td2, le2, err2, hp2, hRun2⟩), ?_⟩
      rintro res m2 ⟨st2, ex2, hBag2, td2, le2, err2, hp2, hRun2⟩
      have hp02 := hp1.trans hp2
      refine ⟨err2, _, by have hm2 := hRun2.2.2; unfold lkAddDeclTcOpsMem at hm2; fperm hm2, ?_⟩
      by_cases he2 : err2 ≠ 0#32
      · rw [ite_eq_left he2]; simp only [↓reduceIte]; exact hFinish hp02 hRun2
      · rw [ite_eq_right he2]; simp only [Bool.true_eq_false, ↓reduceIte]
        cases decide (res ≠ 0#32)
        · simp only [↓reduceIte]; exact hFinish hp02 hRun2
        · simp only [Bool.true_eq_false, ↓reduceIte]
          have hcv2 := liveCValIn_mono_on (cv := ⟨nm, lps, ty⟩) hp02.2 (heapClosed_reach st.1 _)
            hcvR ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩
          have hval2 := liveExprIn_mono_on hp02.2 (heapClosed_reach st.1 _) hvalR hval
          refine mv_checkValHasType_step hHookLoc hNeed hTc4 hrtNe hOpsNe hcv2
            (lkHeapLeOn_reach_mono hp02.2 hcvR) hval2 (lkHeapLeOn_reach_mono hp02.2 hvalR) hRun2
            fun ok3 _ st3 ex3 hBag3 td3 le3 es3 m3 hp3 hRun3 => ?_
          have hp03 := hp02.trans hp3
          dsimp only; cases ok3
          · simp only [↓reduceIte]; exact hFinish hp03 hRun3
          · simp only [Bool.true_eq_false, ↓reduceIte]
            have hCi3 : LiveCInfoIn st3.1 declPtr (.thmInfo ⟨⟨nm, lps, ty⟩, val, all⟩) :=
              (lkDecodeDenNz_mono_on (st := st) (st' := st3) hp03.2 (heapClosed_reach st.1 _)
                hDeclR (v := .cinfo (.thmInfo ⟨⟨nm, lps, ty⟩, val, all⟩))
                ⟨hdeclNe, vp, hdeclC, cvp, valp, ap, hvC,
                 ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩, hval, hall⟩).2
            refine mv_envStoreConst_step hHookLoc hHookBase hNeed hrtNe hCi3
              (lkHeapLeOn_reach_mono hp03.2 hDeclR) hRun3
              fun _ _ st4 ex4 ed4 m4 hp4 hRun4 => hFinish (hp03.trans hp4) hRun4
  | quotDecl =>
    have hq9 : declPtr = 9#64 := hden.2
    subst hq9
    dsimp only [lkObjTagSpec]; rw [ite_eq_left (by decide : isTaggedScalar 9#64 = true)]
    rw [ite_eq_left (by decide : BitVec.setWidth 32 (lkUnbox 9#64) = 4#32),
      ite_eq_right (by decide : ¬ (9#64 : BitVec 64) ≠ 9#64)]
    have hb0 : bagAdd bagEmpty (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) =
        bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots)) := by rw [bagAdd_empty_left]
    obtain ⟨mT, hm1, hT⟩ := mv_sep_tighten (by
      have hm0 := hRun0.2.2; rw [hb0] at hm0
      fperm hm0 : (tcData.mem st stRaw rt 0#64 envRaw ⋆ _) m)
    obtain ⟨mH, hm2, hH⟩ := mv_sep_tighten (by fperm hm1 : (HookInv st hBag ⋆ _) m)
    let RestF := lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out
    refine lkEnvAddQuotSafeSpec_hQuotSafe hRun0.1 (by dsimp only [RestF]; fperm hm2 :
        (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
         envData.mem st envRaw ⋆ (Eq mT ⋆ Eq mH ⋆ RestF)) m)
      fun rc st1 ex1 ed1 m1 hp1 hEnv1 hm1' => ?_
    have hTc1 : sfSafeTcInv st1 stRaw envRaw tcData :=
      sfSafeTcInv_preserve hRun0.2.1
        (hp1.1.mono (fun _ hq => bagAdd_pos_left hq) (fun _ h => False.elim h))
    have hp1' : LkDecodePreservesOn st st1
        (bagAdd bagEmpty (bagAdd tcData.bag (bagAdd hBag restRoots)))
        (fun q => q = envRaw ∨ ∀ mF, (Eq mT ⋆ Eq mH ⋆ RestF) mF → q ∈ mF) := by
      rw [bagAdd_empty_left]; exact hp1.1
    obtain ⟨hT1, hH1⟩ := mv_lift_td_hook_eq hHookLoc hNeed hT hH hp1'
    have hKeepToF : ∀ q, v2AdMvKeep envRaw stRaw ctxRaw opsRaw KeepRawHook F_out q →
        q = envRaw ∨ ∀ mF, (Eq mT ⋆ Eq mH ⋆ RestF) mF → q ∈ mF := fun q hq => by
      have h0 := mv_env_keep_to_mvKeep (rt := rt) (hooks := hooks) (pChk := pChk) (pES := pES)
        (pIP := pIP) (pDE := pDE) (pAI := pAI) (td := tcData) (le := 0#32) (errSlot := 0#32)
        (hHookBase st hBag) q hq
      rcases h0 with rfl | h1
      · exact Or.inl rfl
      · right; intro mF hmF
        have hmF1 := sep_mono (P := Eq mT) (fun _ h => h ▸ hT)
          (by fperm hmF : (Eq mT ⋆ (Eq mH ⋆ RestF)) mF)
        have hmF2 := sep_mono (P := Eq mH) (fun _ h => h ▸ hH) (by fperm hmF1)
        exact h1 mF (by dsimp only [RestF] at hmF2; fperm hmF2)
    have hm1a := sep_mono (P := Eq mH) (fun _ h => h ▸ hH1)
      (by have h1 := sep_mono (P := Eq mT) (fun _ h => h ▸ hT1) (by fperm hm1'); fperm h1)
    have hRun1 : v2AdMvRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        restRoots F_out st1 ex1 hBag ed1 tcData 0#32 0#32 m1 :=
      ⟨hEnv1, hTc1, by dsimp only [RestF] at hm1a; fperm hm1a⟩
    have hp1R := hp1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hKeepToF
    dsimp only [lkCps, lkExpectOkRcSpec]; by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc]; exact hFinish hp1R hRun1
    · rw [ite_eq_right hrc]; exact hFinish hp1R hRun1
  | inductDecl lps nP tys isU =>
    obtain ⟨lp, npp, tp, hdeclC, _⟩ := hden.2
    refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 4#32),
      ite_eq_right (by rw [hdeclC.2.1]; decide),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 0#32),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 1#32),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 2#32),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 3#32),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 5#32), ite_eq_left rfl]
    exact hIndSafe lps nP tys isU rfl

/-! ## 3. MR 172 Live Hit/Miss `lkSfV2Ad4_budgetApi_v2Plug_live` → `v2AdTc4Safe` Bridge -/

/-- **MR 172 Live Hit/Miss TC Adapter Plug-In (`v2AdTc4Safe_of_v2Plug_live`):**
directly connects MR 172's `UnivV2AccelTcPlugTop.lkSfV2Ad4_budgetApi_v2Plug_live` (real compiled
live hit/miss `lk_sf_v2_accel_cb` across ALL `4` V2 TC adapters in `sfV2AdTcEnv`) to `v2AdTc4Safe`,
parameterized ONLY by the exact `P4-CacheWf` state enter/exit bridge between `v2AdMvRunMem` and
`SfV2AdPreInv` (`M = 0`, `fl = 128`)! -/
theorem v2AdTc4Safe_of_v2Plug_live
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ad : CodeSpecEnv) (Γbase : Env) {Γ₀_in Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_tc) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hRec : Γbase.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ =>
        False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ =>
        False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    (hMkRes : Γbase.Has "lk_cpp0_mk_res_ok_pair_expr"
      (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec))
    (hMkProd : Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr"
      (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec))
    {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      blk rsl ev roH pm cw csH pins np nbTbl pCb pExec sbaH zbaH u64H : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {F_out : Mem 64 → Prop}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe 0 H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (blk + 296#64 + 64#64) 0#64 ⋆
        cell64 (blk + 296#64 + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (blk + 296#64 + 64#64) 0#64 ⋆ cell64 (blk + 296#64 + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe 0 H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (blk + 296#64 + 64#64) rcN ⋆ cell64 (blk + 296#64 + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN0, iN0, sL0, blk + 296#64 + 64#64, blk + 296#64 + 72#64, ()) m1 Qj
        (fun _ _ _ _ => False))
    (hΨAd : ∀ {g as bs p xs m Q X},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2 Γ₀ g as bs xs m Q (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m Q X)
    (hOps48Ne : opsRaw + 48#64 ≠ 0#64)
    (hCacheWfBridge : ∀ (rest : Bag) (le errSlot : BitVec 32) (st : DecodeSt) (ex hBag : Bag)
        (ed : LkDecodeEnvData) (td : LkDecodeTcStateData) (m : Mem 64),
      (∀ q, 0 < sfModeVRootsBag rsl ev roH pm cw csH pes q → 0 < rest q) →
      v2AdMvRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        (lkSfV2ModeVBlkInv sfSafeTcInv rt blk rsl ev roH pm cw csH pins np nbTbl 1#64 pCb pExec
          pes mvM) rest F_out st ex hBag ed td le errSlot m →
      ∃ (envVer : BitVec 64) (lkenv : LkEnv) (R_env R_ad : BitVec 64 → Nat)
        (rawBase rawOuter A_ad : AllocMap) (F_ad F_outer : Mem 64 → Prop) (H_ad : LkHeapMap),
        let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt 0#64 envRaw envVer
          (blk + 400#64) pCb (blk + 608#64) blk (blk + 216#64) (blk + 248#64) (blk + 296#64)
          (blk + 448#64) (blk + 504#64) pins np nbTbl (blk + 624#64) rsl ev roH pm cw csH sbaH
          zbaH u64H pExec R_env pes mvM shWords rest rawOuter F_outer 0#32
        (∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
          lkEnvLiveMemVerCov Hx R_env envRaw envVer lkenv mE → q ∈ mE) ∧
        (SfV2AdPreInv 0 rt 0#64 envRaw envVer stRaw ctxRaw (blk + 400#64) 64#64 128#64 le 0#32
          lkenv R_env rawBase extInv H_ad R_ad A_ad F_ad ⋆
          cell (t := i32) (opsRaw + 48#64) errSlot) m ∧
        (∀ p e, LiveExprIn st.1 p e → HeapReach st.1 (fun q => 0 < rest q) p →
          LiveExprIn H_ad p e ∧ RcReachMs R_env R_ad H_ad p) ∧
        (∀ p lps, LiveLpsIn st.1 p lps → HeapReach st.1 (fun q => 0 < rest q) p →
          LiveLpsIn H_ad p lps ∧ HeapReach H_ad (rcSupp R_env) p) ∧
        (∀ (rOpt : Option (BitVec 64)) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
          MsStep R_env R_ad H_ad H' →
          (SfV2AdPreInv 0 rt 0#64 envRaw envVer stRaw ctxRaw (blk + 400#64) 64#64 128#64 le 0#32
            lkenv R_env rawBase extInv H'
            (match rOpt with | none => R_ad | some r => if r = 0#64 then R_ad else rcAdd1 R_ad r)
            A_ad F_ad ⋆ cell (t := i32) (opsRaw + 48#64) errOut) m' →
          ∃ (st' : DecodeSt) (ex' hBag' : Bag) (td' : LkDecodeTcStateData) (le' : BitVec 32),
            LkDecodePreservesReach st st' rest
              (v2AdMvKeep envRaw stRaw ctxRaw opsRaw (fun q => q = blk) F_out) ∧
            (∀ p e, LiveExprIn H' p e → LiveExprIn st'.1 p e) ∧
            v2AdMvRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
              (lkSfV2ModeVBlkInv sfSafeTcInv rt blk rsl ev roH pm cw csH pins np nbTbl 1#64 pCb
                pExec pes mvM)
              (match rOpt with
               | none => rest
               | some r => if r = 0#64 then rest else bagAdd (bagSingle r) rest)
              F_out st' ex' hBag' ed td' le' errOut m')) :
    v2AdTc4Safe Ψ_ad rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      (lkSfV2ModeVBlkInv sfSafeTcInv rt blk rsl ev roH pm cw csH pins np nbTbl 1#64 pCb pExec
        pes mvM) (fun q => q = blk) (sfModeVRootsBag rsl ev roH pm cw csH pes) F_out := by
  let hPlugOf := fun (envVer : BitVec 64) (le : BitVec 32) (lkenv : LkEnv)
      (R_env : BitVec 64 → Nat) (rest : Bag) (rawBase rawOuter : AllocMap)
      (F_outer : Mem 64 → Prop)
      (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
        lkEnvLiveMemVerCov Hx R_env envRaw envVer lkenv mE → q ∈ mE) =>
    lkSfV2Ad4_budgetApi_v2Plug_live (M := 0) (rt := rt) (pool := 0#64) (envP := envRaw)
      (envVer := envVer) (stRaw := stRaw) (ctxRaw := ctxRaw) (hooks := blk + 400#64) (mrd := 64#64)
      (fuel := 128#64) (pAccelCb := pCb) (actx := blk + 608#64) (tcSt := blk)
      (hkCfg := blk + 216#64) (mvTrig := blk + 248#64) (mctx := blk + 296#64)
      (nbTrig := blk + 448#64) (nbCtx := blk + 504#64) (pins := pins) (np := np) (tbl := nbTbl)
      (singH := blk + 624#64) (rsl := rsl) (ev := ev) (roH := roH) (pm := pm) (cw := cw)
      (csH := csH) (sbaH := sbaH) (zbaH := zbaH) (u64H := u64H) (pExec := pExec) (le := le)
      (pad := 0#32) (lkenv := lkenv) (R_env := R_env) (pes := pes) (mvM := mvM) (shWords := shWords)
      (rest := rest) (rawBase := rawBase) (rawOuter := rawOuter) (F_outer := F_outer)
      api ro Ψ_inner Ψ_tc Γbase hxb hΨM hΓ₀_in hΓ₀ hΨNb hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe
      hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM hIsSc hInc hDec hNat hNil hApp hMc
      hMkLit hMkRes hMkProd hB hCb0 hCb hRoGnd hPmGnd hJitExec hRawOrig
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro rest e lp eV lpsV safety le errSlot st ex hBag ed td m Q hNeed he hRe hlp hRlp hRun hCont
    obtain ⟨envVer, lkenv, R_env, R_ad, rawBase, rawOuter, A_ad, F_ad, F_outer, H_ad,
      hRawOrig, hPre, hExL, hLpL, hExit⟩ :=
      hCacheWfBridge rest le errSlot st ex hBag ed td m hNeed hRun
    obtain ⟨he', hRe'⟩ := hExL e eV he hRe
    obtain ⟨hlp', hRlp'⟩ := hLpL lp lpsV hlp hRlp
    refine hΨAd (Or.inl ⟨rfl, rfl⟩) ?_
    let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt 0#64 envRaw envVer
      (blk + 400#64) pCb (blk + 608#64) blk (blk + 216#64) (blk + 248#64) (blk + 296#64)
      (blk + 448#64) (blk + 504#64) pins np nbTbl (blk + 624#64) rsl ev roH pm cw csH
      sbaH zbaH u64H pExec R_env pes mvM shWords rest rawOuter F_outer 0#32
    have hPreI : (SfV2AdPreInv 0 rt 0#64 envRaw envVer stRaw ctxRaw (blk + 400#64) 64#64 128#64 le
        0#32 lkenv R_env rawBase extInv H_ad R_ad A_ad F_ad ⋆
        (if opsRaw + 48#64 = 0#64 then emp else cell (t := i32) (opsRaw + 48#64) errSlot)) m := by
      rwa [ite_eq_right hOps48Ne]
    exact (hPlugOf envVer le lkenv R_env rest rawBase rawOuter F_outer hRawOrig).1 hPreI he' hRe'
      hlp' hRlp' fun r errOut H' m' hStep hRes hm' => by
        rw [ite_eq_right hOps48Ne] at hm'
        obtain ⟨st', ex', hBag', td', le', hp', hExOut, hRun'⟩ :=
          hExit (some r) errOut H' m' hStep hm'
        exact hCont r st' ex' hBag' td' le' errOut m' hp'
          (fun hr => let ⟨rE, hrE⟩ := hRes hr; ⟨rE, hExOut r rE hrE⟩) hRun'
  · intro rest se oe seV safety le errSlot st ex hBag ed td m Q hNeed hse hRse hoe hRun hCont
    obtain ⟨envVer, lkenv, R_env, R_ad, rawBase, rawOuter, A_ad, F_ad, F_outer, H_ad,
      hRawOrig, hPre, hExL, _, hExit⟩ :=
      hCacheWfBridge rest le errSlot st ex hBag ed td m hNeed hRun
    obtain ⟨hse', hRse'⟩ := hExL se seV hse hRse
    have ⟨hoeObj, hoeReach⟩ :
        LkLiveObjAtH H_ad oe ∧ (oe = 0#64 ∨ RcReachMs R_env R_ad H_ad oe) := by
      rcases hoe with rfl | ⟨⟨oeV, hoeL⟩, hoeR⟩
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · obtain ⟨hoeL', hoeR'⟩ := hExL oe oeV hoeL hoeR
        exact ⟨liveExprIn_liveObjAtH hoeL', Or.inr hoeR'⟩
    refine hΨAd (Or.inr (Or.inl ⟨rfl, rfl⟩)) ?_
    let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt 0#64 envRaw envVer
      (blk + 400#64) pCb (blk + 608#64) blk (blk + 216#64) (blk + 248#64) (blk + 296#64)
      (blk + 448#64) (blk + 504#64) pins np nbTbl (blk + 624#64) rsl ev roH pm cw csH
      sbaH zbaH u64H pExec R_env pes mvM shWords rest rawOuter F_outer 0#32
    have hPreI : (SfV2AdPreInv 0 rt 0#64 envRaw envVer stRaw ctxRaw (blk + 400#64) 64#64 128#64 le
        0#32 lkenv R_env rawBase extInv H_ad R_ad A_ad F_ad ⋆
        (if opsRaw + 48#64 = 0#64 then emp else cell (t := i32) (opsRaw + 48#64) errSlot)) m := by
      rwa [ite_eq_right hOps48Ne]
    exact (hPlugOf envVer le lkenv R_env rest rawBase rawOuter F_outer hRawOrig).2.1
      hPreI hse' hRse'
      hoeObj hoeReach fun r errOut H' m' hStep hRes hm' => by
        rw [ite_eq_right hOps48Ne] at hm'
        obtain ⟨st', ex', hBag', td', le', hp', hExOut, hRun'⟩ :=
          hExit (some r) errOut H' m' hStep hm'
        exact hCont r st' ex' hBag' td' le' errOut m' hp'
          (fun hr => let ⟨uE, huE⟩ := hRes hr; ⟨uE, hExOut r (.sort uE) huE⟩) hRun'
  · intro rest ty tyV safety le errSlot st ex hBag ed td m Q hNeed hty hRty hRun hCont
    obtain ⟨envVer, lkenv, R_env, R_ad, rawBase, rawOuter, A_ad, F_ad, F_outer, H_ad,
      hRawOrig, hPre, hExL, _, hExit⟩ :=
      hCacheWfBridge rest le errSlot st ex hBag ed td m hNeed hRun
    obtain ⟨hty', hRty'⟩ := hExL ty tyV hty hRty
    refine hΨAd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) ?_
    let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt 0#64 envRaw envVer
      (blk + 400#64) pCb (blk + 608#64) blk (blk + 216#64) (blk + 248#64) (blk + 296#64)
      (blk + 448#64) (blk + 504#64) pins np nbTbl (blk + 624#64) rsl ev roH pm cw csH
      sbaH zbaH u64H pExec R_env pes mvM shWords rest rawOuter F_outer 0#32
    have hPreI : (SfV2AdPreInv 0 rt 0#64 envRaw envVer stRaw ctxRaw (blk + 400#64) 64#64 128#64 le
        0#32 lkenv R_env rawBase extInv H_ad R_ad A_ad F_ad ⋆
        (if opsRaw + 48#64 = 0#64 then emp else cell (t := i32) (opsRaw + 48#64) errSlot)) m := by
      rwa [ite_eq_right hOps48Ne]
    exact (hPlugOf envVer le lkenv R_env rest rawBase rawOuter F_outer hRawOrig).2.2.1 hPreI hty'
      hRty' fun res errOut H' m' _ hStep hm' => by
        rw [ite_eq_right hOps48Ne] at hm'
        obtain ⟨st', ex', hBag', td', le', hp', _, hRun'⟩ := hExit none errOut H' m' hStep hm'
        exact hCont res st' ex' hBag' td' le' errOut m' hp' hRun'
  · intro rest t s tV sV safety le errSlot st ex hBag ed td m Q hNeed ht hRt hs hRs hRun hCont
    obtain ⟨envVer, lkenv, R_env, R_ad, rawBase, rawOuter, A_ad, F_ad, F_outer, H_ad,
      hRawOrig, hPre, hExL, _, hExit⟩ :=
      hCacheWfBridge rest le errSlot st ex hBag ed td m hNeed hRun
    obtain ⟨ht', hRt'⟩ := hExL t tV ht hRt
    obtain ⟨hs', hRs'⟩ := hExL s sV hs hRs
    refine hΨAd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) ?_
    let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt 0#64 envRaw envVer
      (blk + 400#64) pCb (blk + 608#64) blk (blk + 216#64) (blk + 248#64) (blk + 296#64)
      (blk + 448#64) (blk + 504#64) pins np nbTbl (blk + 624#64) rsl ev roH pm cw csH
      sbaH zbaH u64H pExec R_env pes mvM shWords rest rawOuter F_outer 0#32
    have hPreI : (SfV2AdPreInv 0 rt 0#64 envRaw envVer stRaw ctxRaw (blk + 400#64) 64#64 128#64 le
        0#32 lkenv R_env rawBase extInv H_ad R_ad A_ad F_ad ⋆
        (if opsRaw + 48#64 = 0#64 then emp else cell (t := i32) (opsRaw + 48#64) errSlot)) m := by
      rwa [ite_eq_right hOps48Ne]
    exact (hPlugOf envVer le lkenv R_env rest rawBase rawOuter F_outer hRawOrig).2.2.2
      hPreI ht' hRt'
      hs' hRs' fun res errOut H' m' _ hStep hm' => by
        rw [ite_eq_right hOps48Ne] at hm'
        obtain ⟨st', ex', hBag', td', le', hp', _, hRun'⟩ := hExit none errOut H' m' hStep hm'
        exact hCont res st' ex' hBag' td' le' errOut m' hp' hRun'

/-- Helper proving `blk ∈ mH` for any `lkSfV2ModeVBlkInv` heap `mH`. -/
theorem lkSfV2ModeVBlkInv_blk_mem
    {rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt pCb pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {st : DecodeSt} {hBag : Bag} {mH : Mem 64}
    (hInv : lkSfV2ModeVBlkInv sfSafeTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt pCb
      pExec pes mvM st hBag mH) : blk ∈ mH := by
  obtain ⟨_, _, hu, _, hBody, _⟩ := sep_iff.mp hInv
  rcases hBody with ⟨mvEnv, mvTc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hmB⟩
  rw [← hu, union_eq, mem_union_iff]; left
  exact sep_mem_of_left hmB fun _ hmB => sep_mem_of_left hmB fun _ hmB =>
    sep_mem_of_left hmB fun _ hmB => sep_mem_of_left hmB fun _ hmB =>
    sep_mem_of_left hmB fun _ hmB => sep_mem_of_left hmB fun _ hmB =>
    sep_mem_of_left hmB fun _ hT => mv_tcMem_mem_base hT

/-- Helper proving `opsRaw + 48#64 ≠ 0#64` directly from
`lkDecodeModel.rawLive st opsRaw 56 oCap`. -/
theorem rawLive56_add48_ne_zero {st : DecodeSt} {opsRaw : BitVec 64} {oCap : Nat}
    (h : lkDecodeModel.rawLive st opsRaw 56 oCap) : opsRaw + 48#64 ≠ 0#64 := fun h0 => by
  have hge : 56 ≤ oCap := h.2.2.1
  have hnw : opsRaw.toNat + oCap < 2 ^ 64 := h.2.2.2.2
  have h1 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : opsRaw.toNat + 48 < 2 ^ 64)] at h1
  change opsRaw.toNat + 48 = 0 at h1; omega

/-- **Unified Mode-V `hAddDeclMvSafe` Discharge (`AX`, `DEFN`, `THM`, `QUOT` Closed via MR 106 +
MR 172 `lkSfV2Ad4_budgetApi_v2Plug_live`):**
closes `hAddDeclMvSafe` for ALL `4` non-inductive declaration kinds in Mode-V, parameterized ONLY
by the `P4-CacheWf` state bridge and the `inductDecl` dispatch hook! -/
theorem v2AddDeclMvSafe_of_v2Plug_and_ind
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ad : CodeSpecEnv) (Γbase : Env) {Γ₀_in Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_tc) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hRec : Γbase.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ =>
        False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ =>
        False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    (hMkRes : Γbase.Has "lk_cpp0_mk_res_ok_pair_expr"
      (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec))
    (hMkProd : Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr"
      (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec))
    {rt envRaw stRaw declPtr ctxRaw opsRaw pChk pES pIP pDE pAI
      blk rsl ev roH pm cw csH pins np nbTbl pCb pExec sbaH zbaH u64H : BitVec 64}
    {cCap oCap : Nat} {d : LkDecl} {st : DecodeSt} {restRoots hBag : Bag}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData}
    {F_frame : Mem 64 → Prop} {m : Mem 64}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe 0 H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (blk + 296#64 + 64#64) 0#64 ⋆
        cell64 (blk + 296#64 + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (blk + 296#64 + 64#64) 0#64 ⋆ cell64 (blk + 296#64 + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe 0 H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (blk + 296#64 + 64#64) rcN ⋆ cell64 (blk + 296#64 + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN0, iN0, sL0, blk + 296#64 + 64#64, blk + 296#64 + 72#64, ()) m1 Qj
        (fun _ _ _ _ => False))
    (hΨAd : ∀ {g as bs p xs m Q X},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2 Γ₀ g as bs xs m Q (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m Q X)
    (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64) (hSup : SfSupportedDecl d)
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw tcData)
    (hNeed : ∀ q, 0 < sfModeVRootsBag rsl ev roH pm cw csH pes q → 0 < restRoots q)
    (hden : lkDecodeModel.denDecl st declPtr d) (hrootD : 0 < restRoots declPtr)
    (hOpsLive : lkDecodeModel.rawLive st opsRaw 56 oCap)
    (hCacheWfBridge : ∀ (rest : Bag) (le errSlot : BitVec 32) (stX : DecodeSt) (ex hBagX : Bag)
        (ed : LkDecodeEnvData) (td : LkDecodeTcStateData) (mX : Mem 64),
      (∀ q, 0 < sfModeVRootsBag rsl ev roH pm cw csH pes q → 0 < rest q) →
      v2AdMvRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        (lkSfV2ModeVBlkInv sfSafeTcInv rt blk rsl ev roH pm cw csH pins np nbTbl 1#64 pCb pExec
          pes mvM) rest
        (lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame)
        stX ex hBagX ed td le errSlot mX →
      ∃ (envVer : BitVec 64) (lkenv : LkEnv) (R_env R_ad : BitVec 64 → Nat)
        (rawBase rawOuter A_ad : AllocMap) (F_ad F_outer : Mem 64 → Prop) (H_ad : LkHeapMap),
        let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt 0#64 envRaw envVer
          (blk + 400#64) pCb (blk + 608#64) blk (blk + 216#64) (blk + 248#64) (blk + 296#64)
          (blk + 448#64) (blk + 504#64) pins np nbTbl (blk + 624#64) rsl ev roH pm cw csH sbaH
          zbaH u64H pExec R_env pes mvM shWords rest rawOuter F_outer 0#32
        (∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
          lkEnvLiveMemVerCov Hx R_env envRaw envVer lkenv mE → q ∈ mE) ∧
        (SfV2AdPreInv 0 rt 0#64 envRaw envVer stRaw ctxRaw (blk + 400#64) 64#64 128#64 le 0#32
          lkenv R_env rawBase extInv H_ad R_ad A_ad F_ad ⋆
          cell (t := i32) (opsRaw + 48#64) errSlot) mX ∧
        (∀ p e, LiveExprIn stX.1 p e → HeapReach stX.1 (fun q => 0 < rest q) p →
          LiveExprIn H_ad p e ∧ RcReachMs R_env R_ad H_ad p) ∧
        (∀ p lps, LiveLpsIn stX.1 p lps → HeapReach stX.1 (fun q => 0 < rest q) p →
          LiveLpsIn H_ad p lps ∧ HeapReach H_ad (rcSupp R_env) p) ∧
        (∀ (rOpt : Option (BitVec 64)) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
          MsStep R_env R_ad H_ad H' →
          (SfV2AdPreInv 0 rt 0#64 envRaw envVer stRaw ctxRaw (blk + 400#64) 64#64 128#64 le 0#32
            lkenv R_env rawBase extInv H'
            (match rOpt with | none => R_ad | some r => if r = 0#64 then R_ad else rcAdd1 R_ad r)
            A_ad F_ad ⋆ cell (t := i32) (opsRaw + 48#64) errOut) m' →
          ∃ (st' : DecodeSt) (ex' hBag' : Bag) (td' : LkDecodeTcStateData) (le' : BitVec 32),
            LkDecodePreservesReach stX st' rest
              (v2AdMvKeep envRaw stRaw ctxRaw opsRaw (fun q => q = blk)
                (lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
                 lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame)) ∧
            (∀ p e, LiveExprIn H' p e → LiveExprIn st'.1 p e) ∧
            v2AdMvRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
              (lkSfV2ModeVBlkInv sfSafeTcInv rt blk rsl ev roH pm cw csH pins np nbTbl 1#64 pCb
                pExec pes mvM)
              (match rOpt with
               | none => rest
               | some r => if r = 0#64 then rest else bagAdd (bagSingle r) rest)
              (lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
               lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame)
              st' ex' hBag' ed td' le' errOut m'))
    (hIndSafe : ∀ lps nP tys isU, d = .inductDecl lps nP tys isU →
      lkTcAddInductiveExtSpec Ψ_ad (rt, opsRaw, 0#64, envRaw, declPtr, ()) m
        (fun (_ok, _err, ()) m' =>
          ∃ (st' : DecodeSt) (ex' hBag' : Bag)
            (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData)
            (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
            (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32),
            LkDecodePreservesOn st st' restRoots
              (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨
                q = blk ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
            sfSafeEnvInv st' envRaw envData' ∧ sfSafeTcInv st' stRaw envRaw tcData' ∧
            (lkDecodeModel.inv rt st'
                (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
              envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆
              lkSfV2ModeVBlkInv sfSafeTcInv rt blk rsl ev roH pm cw csH pins np nbTbl 1#64 pCb
                pExec pes mvM st' hBag' ⋆
              lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
              lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆
              lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m')
        (fun _ _ _ _ => False))
    (hm : (lkDecodeModel.inv rt st
        (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
      envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
      lkSfV2ModeVBlkInv sfSafeTcInv rt blk rsl ev roH pm cw csH pins np nbTbl 1#64 pCb pExec
        pes mvM st hBag ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m) :
    lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) (fun (_rc, ()) m' =>
        ∃ (st' : DecodeSt) (ex' hBag' : Bag)
          (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData)
          (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
          (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32),
          LkDecodePreservesOn st st' restRoots
            (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨
              q = blk ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
          sfSafeEnvInv st' envRaw envData' ∧ sfSafeTcInv st' stRaw envRaw tcData' ∧
          (lkDecodeModel.inv rt st'
              (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
            envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆
            lkSfV2ModeVBlkInv sfSafeTcInv rt blk rsl ev roH pm cw csH pins np nbTbl 1#64 pCb pExec
              pes mvM st' hBag' ⋆
            lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
            lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆
            lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m') m :=
  v2AddDeclNonIndSafe_of_tc4_and_ind
    (lkSfV2ModeVBlkInv_local (sfSafeTcInv_mvLocal rt blk) fun _ h => h)
    (fun _ _ _ hH _ hq => hq ▸ lkSfV2ModeVBlkInv_blk_mem hH)
    hrtNe henvNe hSup hEnv hTc hNeed hden hrootD hOpsLive
    (v2AdTc4Safe_of_v2Plug_live api ro Ψ_inner Ψ_tc Ψ_ad Γbase hxb hΨM hΓ₀_in hΓ₀ hΨNb hIp hTg hGt
      hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM hIsSc hInc
      hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd hB hCb0 hCb hRoGnd hPmGnd hJitExec hΨAd
      (rawLive56_add48_ne_zero hOpsLive) hCacheWfBridge)
    hIndSafe hm

end

#assert_std3 v2AdMvKeep
#assert_std3 v2AdMvRunMem
#assert_std3 v2AdTc4Safe
#assert_std3 v2AddDeclNonIndSafe_of_tc4_and_ind
#assert_std3 v2AdTc4Safe_of_v2Plug_live
#assert_std3 lkSfV2ModeVBlkInv_blk_mem
#assert_std3 rawLive56_add48_ne_zero
#assert_std3 v2AddDeclMvSafe_of_v2Plug_and_ind

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverBodyCloseSafe
