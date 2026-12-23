/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeWitnessBase
import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Milestone-2B `0`-Hypothesis Live Hit/Miss Witness (`SingleFile/UnivV2AccelTcPlugWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) concrete finite-`Mem 64`
non-vacuity witness for **LIVE hit/miss `lk_sf_v2_accel_cb`** (**ZERO `hCbMiss`**,
**ZERO `sfMissCodeSpecEnv`**!):

1. **`witPlugExecSpec`, `witPlugPsiBase`, `witPlugCbBaseΓ`, `witPlugPsi`:**
   - Stratified, non-circular live `CodeSpecEnv`: `witPlugPsiBase` binds REAL
     `lkSfNativeBinsCodeSpec witPlugRo [bvSolveVerifiedBin]` and a live-returning JIT executor
     (`ok = 1#32, rcN = 1#64, bufN = 1#64`) at `0x800001B0#64`; `witPlugPsi` extends
     `witPlugPsiBase` with REAL compiled 32-function `sfV2AccelCbEnv witPlugRo witPlugPsiBase
     witPlugCbBaseΓ "lk_sf_v2_accel_cb"` at `0x80000100#64`!
2. **`sfV2AccelTcPlug_zero_hyp_witness` (`isForall = false` MetaM-verified!):**
   - Inhabits `SfV2AccelPlugExtInv`, `SfTcMemSafeInvAtMemReachCleanEx`, and `SfV2AdPreInv` on
     concrete finite `Mem 64` (`hooks = 0x60000#64 ≠ 0#64`, `pAccelCb = 0x80000100#64 ≠ 0#64`).
   - Certifies **ALL `7` MR 128 TC entries** (`sfMpzBoundLe_budgetApi_7entries_v2Plug_live`)
     with live hit/miss `witPlugPsi` (`hooks ≠ 0#64`, NO `hCbMiss`).
   - Certifies **ALL `4` V2 TC adapters** (`lkSfV2Ad4_budgetApi_v2Plug_live`) with live hit/miss
     `witPlugPsi` (`hooks ≠ 0#64`, NO `hCbMiss`).
   - Certifies direct live hit/miss execution of REAL compiled 32-fn `sfV2AccelCbEnv witPlugRo
     witPlugPsiBase witPlugCbBaseΓ "lk_sf_v2_accel_cb"` via `lkSfV2AccelCb_mr128_live_safe`.
   - Confirms `lkSfV2AccelCb_total_safe_full` (re-exported via `UnivV2AccelTcPlugTop`, ZERO
     external `hNb5Safe`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugWitness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap (not_mayOom_small_empty)
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec (LkEnv LkConstInfo lkDataIsGround lkCinfoCValFieldSpec)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.Spec TypeChecker.Proofs TypeChecker.EngineWpState
open TypeChecker.LocalCtxProofs (lkNameGenMem lkLocalCtxMem)
open TypeChecker.EngineProofs (lkTcInitSpec lkTypeCheckerMem lkKernelDiagMem)
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open Accel.Hook.Spec Accel.Hook.DispatchWp
open Kernel KernelV2 Wp Wp2 FullWpCanon FullWpL3Plain NativeBinCb NativeBinWpCore NativeBinWp
open NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (lkDecodeModel)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivModeVTotalSafeCb (lkCpp0MkProdNatNatGenSpec lkCpp0MkResOkPairGenSpec)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem SfNativeBinTrigsMem)
open UnivArenaTotalSafetyWpLoop (sfModeVRootsBag)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicEnvWpCtors (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (rcUnit lkEnvLiveMemVerCov lkEnvLiveMemVerCov_mono_on sfTcCachesMapRc)
open UnivTcCicUnifiedWp (lkEnvEmpty)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcCicUnifiedWpWitness
  (sfuWitRt sfuWitSt sfuWitTc sfuWitEnvP sfuWitHooks sfuWitRtBytes sfuWitStBytes sfuWitTcBytes
   sfuWitEnvBytes sfuWitHooksBytes sfuWitMemModeV sfuWitCfgModeV sfuWit_modeV_inv
   sfuWitEmptyCaches)
open UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rcFull LkLiveObjAtH lkInDeg LkRcInv LkHeapNoDanglingH LkHeapMpzWf
   heapReach_mono_root)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcTotalTermBase
  (SfTcMemSafeCfg SfMemSafeCachesWf MsStep RcReachMs LiveLctxChainMemSafe diagRc diagRc_zero)
open UnivTcTotalTermEnv (msLocRc)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe LkHeapMpzBoundLe)
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivDeclStepTotalSafeWitnessBase
open UnivMpzBoundLeBase UnivMpzBoundLeReach UnivMpzBoundLeEnv
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcBudgetStepMemSafeTop UnivTcBudgetStepMemSafeWitness
open UnivV2AccelTcSafeBase (SfV2RootsIn lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec SfV2AdPreInv sfV2AdMkCfg)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelTcSafeWitness (witV2MvBlob)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcPlugBridge UnivV2AccelTcPlugTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "architecture-independence violation: imported {arch}"

/-! ## 1. Concrete Address Layout & Stratified Non-Circular Live `Ψplug` -/

private def pwHooks   : BitVec 64 := 0x60000#64
private def pwTcSt    : BitVec 64 := 0x60030#64
private def pwHkCfg   : BitVec 64 := 0x60108#64
private def pwMvTrig  : BitVec 64 := 0x60128#64
private def pwMctx    : BitVec 64 := 0x60158#64
private def pwNbTrig  : BitVec 64 := 0x601C0#64
private def pwNbCtx   : BitVec 64 := 0x601F8#64
private def pwActx    : BitVec 64 := 0x60260#64
private def pwTbl     : BitVec 64 := 0x60270#64
private def pwSingH   : BitVec 64 := 0x60298#64
private def pwPins    : BitVec 64 := 0x602A0#64
private def pwCtxRaw  : BitVec 64 := 0x602C0#64
private def pwOutErr  : BitVec 64 := 0x602E8#64
private def pwWctx    : BitVec 64 := 0x602F0#64
private def pwTc      : BitVec 64 := 0x60350#64
private def pwAccelCb : BitVec 64 := 0x80000100#64
private def pwExecPtr : BitVec 64 := 0x800001B0#64
private def pwBvFnPtr : BitVec 64 := 0x80000200#64

public section

/-- Concrete `Env` extension helper adding one typed `Spec` binding to an existing `Env`. -/
@[expose] def witPlugAddSpec (nm : Sym) {as bs : List Ty} (S : Spec as bs) (Γ : Env) : Env :=
  fun f a b xs m Q X =>
    (∃ (_ : f = nm) (h2 : a = as) (h3 : b = bs), S (h2 ▸ xs) m (fun r => Q (h3 ▸ r)) X) ∨
    Γ f a b xs m Q X

/-- Concrete architecture-free `RoState` pinning `lk_sf_corevm_exec_cb` (`0x800001B0#64`) and
`bv_solve_bytes_buf` (`0x80000200#64`). -/
@[expose] def witPlugRo : RoState :=
  { addr := fun _ => none
    mem := ∅
    codeAddr := fun
      | "lk_sf_corevm_exec_cb" => some 0x800001B0#64
      | "bv_solve_bytes_buf" => some 0x80000200#64
      | _ => none }

/-- Live-returning concrete Mode-V JIT executor spec at `0x800001B0#64` returning `ok = 1#32` and
tagged-scalar `Nat.zero` (`1#64`) for both `(rcN, bufN)` with ZERO leaks! -/
@[expose] def witPlugExecSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (_, _, _, _, outRcPtr, outBufPtr, ()) m Q _ =>
    ∃ (o1 o2 : BitVec 64) (R : Mem 64 → Prop),
      (cell64 outRcPtr o1 ⋆ cell64 outBufPtr o2 ⋆ R) m ∧
      ∀ m', (cell64 outRcPtr 1#64 ⋆ cell64 outBufPtr 1#64 ⋆ R) m' → Q (1#32, ()) m'

/-- Layer-0 non-recursive `CodeSpecEnv` binding REAL `lkSfNativeBinsCodeSpec witPlugRo
[bvSolveVerifiedBin]` and live-returning `witPlugExecSpec` at `0x800001B0#64`. -/
@[expose] def witPlugPsiBase : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    lkSfNativeBinsCodeSpec witPlugRo [bvSolveVerifiedBin] p as bs xs m Q X ∨
    (p = 0x800001B0#64 ∧ ∃ (h1 : as = [i64, i64, i64, i64, i64, i64]) (h2 : bs = [i32]),
      witPlugExecSpec (h1 ▸ xs) m (fun r => Q (h2 ▸ r)) X)

/-- Concrete MR 128 base callback `Env` binding all `29` real compiled C0 specs required by
`sfV2AccelCbEnv_has_accel_cb_mr128`, including Pass-1 `sfBudgetWitSemL2` over `witPlugPsiBase`. -/
@[expose] def witPlugCbBaseΓ : Env :=
  let Γ₀ := sfMpzBoundLeCompiledEnv witPlugPsiBase
  let sem := sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB Γ₀
  let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
  let S_pr := lkCpp0MkProdNatNatGenSpec S_ml lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec
  let S_ro := lkCpp0MkResOkPairGenSpec S_pr lkIncSpec lkExprMkAppExtSpec
  let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
    (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
  witPlugAddSpec "lk_ro_is_ptr" lkRoIsPtrSpec <|
  witPlugAddSpec "lk_ro_obj_tag" lkRoObjTagSpec <|
  witPlugAddSpec "lk_ro_ctor_get" lkRoCtorGetSpec <|
  witPlugAddSpec "lk_ro_expr_is_ground" lkRoExprIsGroundSpec <|
  witPlugAddSpec "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec <|
  witPlugAddSpec "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec <|
  witPlugAddSpec "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec <|
  witPlugAddSpec "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec <|
  witPlugAddSpec "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec <|
  witPlugAddSpec "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec <|
  witPlugAddSpec "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec <|
  witPlugAddSpec "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec <|
  witPlugAddSpec "lk_env_const_proof_fastpath" S_fp <|
  witPlugAddSpec "c0_mheap_malloc" c0MheapMallocSpec <|
  witPlugAddSpec "c0_mheap_free" c0MheapFreeSpec <|
  witPlugAddSpec "lk_tc_init" lkTcInitSpec <|
  witPlugAddSpec "lk_tc_destroy" lkTcDestroyExtCoreSpec <|
  witPlugAddSpec "lk_tc_check" (fun xs m Q _ =>
    sem "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)) <|
  witPlugAddSpec "lk_tc_is_def_eq" (fun xs m Q _ =>
    sem "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)) <|
  witPlugAddSpec "lk_is_scalar" lkIsScalarSpec <|
  witPlugAddSpec "lk_inc" lkIncSpec <|
  witPlugAddSpec "lk_dec" lkDecExtCoreSpec <|
  witPlugAddSpec "lk_nat_from_u64" lkNatFromU64Spec <|
  witPlugAddSpec "lk_list_nil" lkSfListNilSpec <|
  witPlugAddSpec "lk_expr_mk_app" lkExprMkAppExtSpec <|
  witPlugAddSpec "lk_expr_mk_const" lkExprMkConstExtSpec <|
  witPlugAddSpec "lk_cpp0_mk_nat_lit_expr" S_ml <|
  witPlugAddSpec "lk_cpp0_mk_res_ok_pair_expr" S_ro <|
  witPlugAddSpec "lk_cpp0_mk_prod_nat_nat_expr" S_pr <|
  fun _ _ _ _ _ _ _ => False

/-- Stratified Layer-1 live `CodeSpecEnv` binding REAL compiled 32-function
`sfV2AccelCbEnv witPlugRo witPlugPsiBase witPlugCbBaseΓ "lk_sf_v2_accel_cb"` at `0x80000100#64`
(ZERO `sfMissCodeSpecEnv`, ZERO `hCbMiss`!). -/
@[expose] def witPlugPsi : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    witPlugPsiBase p as bs xs m Q X ∨
    (p = 0x80000100#64 ∧ ∃ (h1 : as = [i64, i64, i64, i64]) (h2 : bs = [i64]),
      sfV2AccelCbEnv witPlugRo witPlugPsiBase witPlugCbBaseΓ
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
        (h1 ▸ xs) m (fun r => Q (h2 ▸ r)) X)

end -- public section

private theorem pw_addSpec_xfree {as bs : List Ty} {nm : Sym} {S : Spec as bs} {Γ : Env}
    (hS : S.XFree) (hΓ : EnvXFree Γ) : EnvXFree (witPlugAddSpec nm S Γ) := by
  intro f a b xs m Q X₁ X₂ h
  rcases h with ⟨rfl, rfl, rfl, h1⟩ | h2
  · exact Or.inl ⟨rfl, rfl, rfl, hS xs m Q X₁ X₂ h1⟩
  · exact Or.inr (hΓ f a b xs m Q X₁ X₂ h2)

private theorem pw_cbBaseΓ_xfree : EnvXFree witPlugCbBaseΓ := by
  have hFalse : EnvXFree (fun _ _ _ _ _ _ _ => False) := fun _ _ _ _ _ _ _ _ h => False.elim h
  unfold witPlugCbBaseΓ
  refine pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree lkRoNatToU64SafeSpec_xfree <|
    pw_addSpec_xfree lkRoSizedBytesLenSafeSpec_xfree <|
    pw_addSpec_xfree lkRoSizedBytesCopySafeSpec_xfree <|
    pw_addSpec_xfree lkRoRecognizeWpTriggerSafeSpec_xfree <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) <|
    pw_addSpec_xfree (fun _ _ _ _ _ h => h) hFalse

private theorem pw_psiBase_mono : ∀ p a b, SpecMono (witPlugPsiBase p a b) := by
  intro p a b xs m Q1 Q2 X _ h hi
  rcases h with ⟨bin, hmem, ha, hb, haddr, hnb⟩ | ⟨hp, ha, hb, o1, o2, R, hm, hk⟩
  · subst ha; subst hb
    rcases hnb with ⟨b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm, hk⟩
    exact Or.inl ⟨bin, hmem, rfl, rfl, haddr, b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8,
      h9, h10, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
  · subst ha; subst hb
    exact Or.inr ⟨hp, rfl, rfl, o1, o2, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩

private theorem pw_semStep_mono (Γ₀ : Env) (g : Sym)
    (hg : g ∈ lkSfTcEngineSccMod.fns.map Fn.name) (a b : List Ty) :
    ∀ n, SpecMono (fun xs m Q _ => sfBudgetWitSemStep Γ₀ n g a b xs m Q (fun _ _ _ _ => False))
  | 0 => fun _ _ _ _ _ _ ⟨_, hnin, _⟩ _ => False.elim (hnin hg)
  | n + 1 => fun xs m Q1 Q2 _ _ h hi => by
      rcases h with hprev | ⟨f, hf, hnm, rfl, rfl, hwp⟩
      · exact Or.inl (pw_semStep_mono Γ₀ g hg a b n xs m Q1 Q2
          (fun _ _ _ _ => False) (fun _ _ _ _ => False) hprev hi)
      · exact Or.inr ⟨f, hf, hnm, rfl, rfl,
          wp_mono (fun r m' hq => hi r m' hq) (fun _ _ _ _ hf => hf) _ m hwp⟩

private theorem pw_jitExec_ok {M : Nat} :
    ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
      (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
    LkAlgHeapInvLe M H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
    LkExtFramed ext0 (cell64 (pwMctx + 64#64) 0#64 ⋆ cell64 (pwMctx + 72#64) 0#64 ⋆ F0) →
    LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
    HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
    (LkTwoZoneExtInv sfuWitRt H0 LkPersistMap.empty ext0 ⋆
      cell64 (pwMctx + 64#64) 0#64 ⋆ cell64 (pwMctx + 72#64) 0#64 ⋆ F0) m1 →
    (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                  (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
      LkAlgHeapInvLe M H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
      (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
        (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
      (LkTwoZoneExtInv sfuWitRt H1 LkPersistMap.empty ext0 ⋆
        cell64 (pwMctx + 64#64) rcN ⋆ cell64 (pwMctx + 72#64) bufN ⋆ F0) m2 →
      Qj (ok, ()) m2) →
    witPlugPsiBase pwExecPtr [i64, i64, i64, i64, i64, i64] [i32]
      (sfuWitRt, pN0, iN0, sL0, pwMctx + 64#64, pwMctx + 72#64, ()) m1 Qj (fun _ _ _ _ =>
        False) := by
  intro H0 R0 ext0 F0 pN0 iN0 sL0 nP0 nI0 m1 Qj hAlg hB _ _ _ _ _ hm1 hK
  refine Or.inr ⟨rfl, rfl, rfl, 0#64, 0#64, LkTwoZoneExtInv sfuWitRt H0 LkPersistMap.empty ext0 ⋆
    F0,
    by fperm hm1, fun m2 hm2 => ?_⟩
  let R1 : BitVec 64 → Nat :=
    bagAdd bagEmpty (bagAdd (if (1#64 : BitVec 64) = 0#64 then bagEmpty else rcUnit 1#64)
    (bagAdd (if (1#64 : BitVec 64) = 0#64 then bagEmpty else rcUnit 1#64) R0))
  have h1NeH : ∀ p o, H0 p = some o → p ≠ 1#64 := fun p o ho h1 => by
    subst h1; exact absurd (hAlg.1 _ o ho).2 (by decide)
  have hAlg1 : LkAlgHeapInvLe M H0 R1 := by
    rcases hAlg with ⟨a1, a2, a3, a4, a5, a6, ⟨addrs, hndA, hdomA, hrcA⟩, a8⟩
    refine ⟨a1, a2, a3, a4, a5, a6, ⟨addrs, hndA, hdomA, fun p o ho => ?_⟩, fun p hp => ?_⟩
    · have hp1 := h1NeH p o ho
      have hReq : R1 p = R0 p := by
        dsimp only [R1]; simp [bagAdd, bagEmpty, rcUnit, hp1]
      rw [hReq]; exact hrcA p o ho
    · by_cases hp1 : p = 1#64
      · subst hp1; exact Or.inr (Or.inl (by decide))
      · exact a8 p
          (by dsimp only [rcSupp, R1] at hp ⊢; simp [bagAdd, bagEmpty, rcUnit, hp1] at hp; exact hp)
  have hB1 : LkHeapMpzBoundWfOnReach H0 (rcSupp R1) := by
    refine ⟨hB.1, fun p o a s d ls lc hp hHp => hB.2 p o a s d ls lc ?_ hHp⟩
    have hRev : ∀ q, HeapReach H0 (rcSupp R1) q → q = 1#64 ∨ HeapReach H0 (rcSupp R0) q := by
      intro q hq; induction hq with
      | root hr =>
        rename_i r
        by_cases hr1 : r = 1#64; · exact Or.inl hr1
        · exact Or.inr (TwoZoneReach.root (by
            dsimp only [rcSupp, R1] at hr ⊢; simp [bagAdd, bagEmpty, rcUnit, hr1] at hr; exact hr))
      | step _ hedge ih =>
        rcases ih with rfl | ihR
        · exfalso; rcases hedge with ⟨_, _, _, hc, _⟩ | ⟨_, ha, _⟩
          · exact absurd (by decide : isTaggedScalar 1#64 = true) (by rw [hc.2.1]; decide)
          · exact absurd (by decide : isTaggedScalar 1#64 = true) (by rw [ha.2.1]; decide)
        · exact Or.inr (TwoZoneReach.step ihR hedge)
    rcases hRev p hp with rfl | hR0
    · exact absurd rfl (h1NeH 1#64 o hHp)
    · exact hR0
  have hNat0 : LiveNatIn H0 1#64 0 := Or.inl (Or.inl ⟨by decide, by decide⟩)
  exact hK 1#32 1#64 1#64 H0 bagEmpty m2 (LkHeapLeOn.refl _ _) hAlg1 hB1
    (fun _ _ _ => ⟨⟨0, hNat0⟩, ⟨0, hNat0⟩⟩) (by fperm hm2)

/-! ## 2. Concrete 4-Object Finite Heap & `SfV2AccelPlugExtInv` Inhabitation -/

private def pwQuotCi : LkConstInfo :=
  .quotInfo { toConstantVal := { name := .anonymous, levelParams := [], type := .sort .zero }
              kind := .type }

private def pwSortObj : LkHeapObj :=
  { hdr := { rc := 3#32, csSz := 24#16, other := 1#8, tag := 3#8 }
    pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data)
    cap := 32 }

private def pwCvObj (pSort : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 32#16, other := 3#8, tag := 0#8 }
    pay := .ctor [1#64, 1#64, pSort] []
    cap := 32 }

private def pwQvObj (pCv : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 17#16, other := 1#8, tag := 0#8 }
    pay := .ctor [pCv] [0]
    cap := 32 }

private def pwCiObj (pQv : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 16#16, other := 1#8, tag := 4#8 }
    pay := .ctor [pQv] []
    cap := 32 }

private theorem pw_at_append_sep {bs1 bs2 : List UInt8} {a1 a2 : BitVec 64} {n1 n2 : Nat}
    {P1 P2 : Mem 64 → Prop} (hl1 : bs1.length = n1) (hl2 : bs2.length = n2)
    (hfit : n1 + n2 ≤ 2 ^ 64) (ha2 : a1 + BitVec.ofNat 64 n1 = a2)
    (h1 : P1 (bs1.At a1)) (h2 : P2 (bs2.At a2)) :
    (P1 ⋆ P2) ((bs1 ++ bs2).At a1) := by
  have hsp := Mem.At_append_sep bs1 bs2 a1 (by rw [hl1, hl2]; exact hfit)
  rw [hl1, ha2] at hsp
  have h0 : (Eq (bs1.At a1) ⋆ Eq (bs2.At a2)) ((bs1 ++ bs2).At a1) := by rw [← hsp]
  exact sep_mono (fun _ hx => hx ▸ h1) (sep_mono_r (fun _ hx => hx ▸ h2) h0)

private theorem pw_i32_pair (p : BitVec 64) (a b : BitVec 32) :
    (cell (t := i32) p a ⋆ cell (t := i32) (p + 4#64) b) ((bytesOf (t := i32) [a, b]).At p) := by
  have h := array_bytes (t := i32) p [a, b] (by simp [Ty.bytes, Ty.size])
  rw [array_cons, array_cons, array_nil, sep_emp] at h; exact h

private theorem pw_tcSt_bytes (p rt envP : BitVec 64) :
    ∃ mS : Mem 64,
      (cell64 p rt ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) envP ⋆
       lkNameGenMem (p + 24#64) 1#64 0#64 ⋆ sfuWitEmptyCaches.mem p ⋆
       cell64 (p + 208#64) (lkTcEnvVerTag envP 0#64)) mS ∧ region p 216 mS := by
  let ws : List (BitVec 64) :=
    [rt, 0#64, envP, 1#64, 0#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, lkTcEnvVerTag envP 0#64]
  have h := array64_bytes p ws (by simp [ws])
  simp only [ws, array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
  refine ⟨(bytes64 ws).At p, ?_, ⟨bytes64 ws, by simp [ws, bytes64_length], rfl⟩⟩
  unfold lkNameGenMem SfTcCaches.mem sfuWitEmptyCaches
  unfold UnivTcCicUnifiedWpWitness.sfuWitEmptyMap UnivTcCicUnifiedWpWitness.sfuWitEmptyPset
  unfold UnivTcCicEnvWpInv.SfMapState.mem UnivTcCicEnvWpInv.SfPsetState.mem
  unfold Core.ProofsCoreAlgExprMap.lkExprMapHdrMem Core.ProofsCoreAlgExprMap.lkExprMapBufFoot
    Core.ProofsCoreAlgExprMap.lkExprPsetHdrMem Core.ProofsCoreAlgExprMap.lkExprPsetBufFoot
  simp only [↓reduceIte, sep_emp, BitVec.add_assoc]
  fperm h

private theorem pw_tc120_bytes (tc stPtr fuel0 hooks : BitVec 64) :
    ∃ mT : Mem 64,
      lkTypeCheckerMem tc stPtr 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 fuel0 0#32 0#32
        0#64 0#64 0#64 hooks 134217728#64 mT ∧ region tc 120 mT := by
  let b1 := bytes64 [stPtr, 1#64, 0#64, 0#64]
  let b2 := bytesOf (t := i32) [0#32, 0#32]
  let b3 := bytes64 [1#64, 0#64, 100#64, fuel0]
  let b4 := bytesOf (t := i32) [0#32, 0#32]
  let b5 := bytes64 [0#64, 0#64, 0#64, hooks, 134217728#64]
  have h1 : (cell64 tc stPtr ⋆ cell64 (tc + 8#64) 1#64 ⋆ cell64 (tc + 16#64) 0#64 ⋆
      cell64 (tc + 24#64) 0#64) (b1.At tc) := by
    have h := array64_bytes tc [stPtr, 1#64, 0#64, 0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
  have h2 := pw_i32_pair (tc + 32#64) 0#32 0#32
  have h3 : (cell64 (tc + 40#64) 1#64 ⋆ cell64 (tc + 48#64) 0#64 ⋆ cell64 (tc + 56#64) 100#64 ⋆
      cell64 (tc + 64#64) fuel0) (b3.At (tc + 40#64)) := by
    have h := array64_bytes (tc + 40#64) [1#64, 0#64, 100#64, fuel0] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
  have h4 := pw_i32_pair (tc + 72#64) 0#32 0#32
  have h5 : (cell64 (tc + 80#64) 0#64 ⋆ cell64 (tc + 88#64) 0#64 ⋆ cell64 (tc + 96#64) 0#64 ⋆
      cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) 134217728#64) (b5.At (tc + 80#64)) := by
    have h := array64_bytes (tc + 80#64) [0#64, 0#64, 0#64, hooks, 134217728#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
  have s4 := pw_at_append_sep (n1 := 8) (n2 := 40)
    (by decide) (by simp [b5, bytes64_length])
    (by decide) (by rw [BitVec.add_assoc]; rfl) h4 h5
  have s3 := pw_at_append_sep (n1 := 32) (n2 := 48) (by simp [b3, bytes64_length])
    (by rw [List.length_append, show b4.length = 8 by decide,
          show b5.length = 40 by simp [b5, bytes64_length]])
    (by decide) (by rw [BitVec.add_assoc]; rfl) h3 s4
  have s2 := pw_at_append_sep (n1 := 8) (n2 := 80)
    (by decide)
    (by
      rw [List.length_append, List.length_append,
        show b3.length = 32 by simp [b3, bytes64_length],
        show b4.length = 8 by decide, show b5.length = 40 by simp [b5, bytes64_length]])
    (by decide) (by rw [BitVec.add_assoc]; rfl) h2 s3
  have s1 := pw_at_append_sep (n1 := 32) (n2 := 88) (by simp [b1, bytes64_length])
    (by rw [List.length_append, List.length_append, List.length_append,
          show b2.length = 8 by decide, show b3.length = 32 by simp [b3, bytes64_length],
          show b5.length = 40 by simp [b5, bytes64_length]])
    (by decide) rfl h1 s2
  refine ⟨(b1 ++ (b2 ++ (b3 ++ (b4 ++ b5)))).At tc, ?_,
    ⟨_, by rw [List.length_append, List.length_append, List.length_append, List.length_append,
          show b1.length = 32 by simp [b1, bytes64_length],
          show b2.length = 8 by decide, show b3.length = 32 by simp [b3, bytes64_length],
          show b5.length = 40 by simp [b5, bytes64_length]], rfl⟩⟩
  unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem
  simp only [BitVec.add_assoc] at s1 ⊢; fperm s1

private theorem pw_ext_block (H : LkHeapMap) (pSort pCi : BitVec 64)
    (hSort0 : pSort ≠ 0#64) (hCi0 : pCi ≠ 0#64)
    (hSortD : lkDecodeModel.den (H, AllocMap.empty) pSort (.expr (.sort .zero)))
    (hCiD : lkDecodeModel.denCinfo (H, AllocMap.empty) pCi pwQuotCi)
    (hMpzCl : LkMpzAllocClosedOn H (rcSupp (bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi)
      (bagSingle 1#64))))) :
    let rest := bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64))
    let R_ext := bagAdd bagEmpty (bagAdd (fun p =>
      rcUnit 1#64 p + sfTcCachesMapRc sfuWitEmptyCaches p +
      (fun _ => 0) p + rcUnit 1#64 p) rest)
    let plugExt := SfV2AccelPlugExtInv witPlugRo [bvSolveVerifiedBin] sfuWitRt 0#64 sfuWitEnvP 0#64
      pwHooks pwAccelCb pwActx pwTcSt pwHkCfg pwMvTrig pwMctx pwNbTrig pwNbCtx pwPins 1#64 pwTbl
      pwSingH 1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort pwExecPtr (rcUnit 1#64)
      [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] rest AllocMap.empty emp 0#32
    ∃ mExt mCtxLive mOutErr mWctx mTc7 : Mem 64,
      region pwHooks 704 mExt ∧ plugExt H R_ext AllocMap.empty mExt ∧
      region pwCtxRaw 40 mCtxLive ∧
        sfCtxMem pwCtxRaw sfuWitSt pwHooks 16#64 128#64 0#32 0#32 mCtxLive ∧
      region pwOutErr 4 mOutErr ∧ cell (t := i32) pwOutErr 0#32 mOutErr ∧
      region pwWctx 96 mWctx ∧
      TypeChecker.LiveAccelWp.lkWhnfCtxMem pwWctx sfuWitEnvP 0#64 0#64 0#64 0#64 0#64 0#64 128#64
        0#32 0#32 1#32 1#32 sfuWitEnvP 0#64 mWctx ∧
      region pwTc 120 mTc7 ∧
      lkTypeCheckerMem pwTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 128#64 0#32 0#32
        0#64 0#64 0#64 pwHooks 134217728#64 mTc7 := by
  let rest := bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64))
  have hBlob : ModeVBlobDen lkDecodeModel (H, AllocMap.empty) 1#64 1#64 0#64 0#64 0#64 0#64
      [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob := by
    refine ⟨⟨by decide, by decide, rfl⟩, ⟨by decide, by decide, rfl⟩,
      rfl, rfl, rfl, rfl, rfl, fun i hi _ => ?_⟩
    cases i with
    | zero => exact ⟨by simp, hCi0, rfl, rfl, ⟨by simp, rfl⟩, hCiD, rfl⟩
    | succ _ => simp at hi
  have hRoots : SfV2RootsIn 1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort
      [(1#64, pCi, 0#32, 0#32, 0#64)] [0#64] rest := by
    refine ⟨fun q hq => ?_,
      bagAdd_pos_left (bagSingle_pos _), bagAdd_pos_left (bagSingle_pos _),
      bagAdd_pos_left (bagSingle_pos _), fun sh hmem hne => by simp at hmem; exact absurd hmem hne⟩
    unfold sfModeVRootsBag bagOfPins bagOfOpt at hq
    simp only [List.map, ↓reduceIte, bagAdd_empty_left] at hq
    by_cases hq1 : q = 1#64
    · subst hq1; exact bagAdd_pos_right (bagAdd_pos_right (bagSingle_pos _))
    · by_cases hqc : q = pCi
      · subst hqc; exact bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))
      · exfalso; dsimp only [bagAdd] at hq
        simp [bagOfPins, bagSingle, bagEmpty, hCi0, hq1, hqc] at hq
  have hCsEmpty : SfMemSafeCachesWf H (fun _ => 0) sfuWitEmptyCaches := by
    have hMWf : UnivTcCicUnifiedWpWitness.sfuWitEmptyMap.Wf :=
      ⟨by decide, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun h => absurd rfl h⟩
    have hPWf : UnivTcCicUnifiedWpWitness.sfuWitEmptyPset.Wf :=
      ⟨by decide, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun h => absurd rfl h⟩
    exact ⟨hMWf, (fun _ h => by cases h), (fun _ h => by cases h),
      hMWf, (fun _ h => by cases h), (fun _ h => by cases h),
      hMWf, (fun _ h => by cases h), (fun _ h => by cases h),
      hMWf, (fun _ h => by cases h), (fun _ h => by cases h),
      hMWf, (fun _ h => by cases h), (fun _ h => by cases h),
      hPWf, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
      hPWf, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
      UnivTcCicUnifiedWpBase.sfCachesSlabRcWf_empty
        rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  have hCsBuf : allocMapUnion sfuWitEmptyCaches.bufLive AllocMap.empty = AllocMap.empty := by
    funext q; simp [allocMapUnion, SfTcCaches.bufLive, sfuWitEmptyCaches,
      UnivTcCicUnifiedWpWitness.sfuWitEmptyMap, UnivTcCicUnifiedWpWitness.sfuWitEmptyPset,
      AllocMap.empty]
  have hR0 : region pwHooks 704 ((List.replicate 704 0).At pwHooks) :=
    ⟨List.replicate 704 0, List.length_replicate, rfl⟩
  have hSp : (region pwHooks 48 ⋆ region pwTcSt 216 ⋆ region pwHkCfg 32 ⋆
      region pwMvTrig 48 ⋆ region pwMctx 104 ⋆ region pwNbTrig 56 ⋆
      region pwNbCtx 104 ⋆ region pwActx 16 ⋆ region pwTbl 40 ⋆
      region pwSingH 8 ⋆ region pwPins 32) ((List.replicate 704 0).At pwHooks) := by
    have a0 : (region pwHooks 704 ⋆ emp) ((List.replicate 704 0).At pwHooks) := by rwa [sep_emp]
    have a1 := FullWpBadHdr.sf_region_split (a := pwHooks) (n₁ := 48) (n₂ := 656) (by decide) a0
    have a2 := FullWpBadHdr.sf_region_split (a := pwTcSt) (n₁ := 216) (n₂ :=
      440) (by decide) (by fperm a1)
    have a3 := FullWpBadHdr.sf_region_split (a := pwHkCfg) (n₁ := 32) (n₂ :=
      408) (by decide) (by fperm a2)
    have a4 := FullWpBadHdr.sf_region_split (a := pwMvTrig) (n₁ := 48) (n₂ :=
      360) (by decide) (by fperm a3)
    have a5 := FullWpBadHdr.sf_region_split (a := pwMctx) (n₁ := 104) (n₂ :=
      256) (by decide) (by fperm a4)
    have a6 := FullWpBadHdr.sf_region_split (a := pwNbTrig) (n₁ := 56) (n₂ :=
      200) (by decide) (by fperm a5)
    have a7 := FullWpBadHdr.sf_region_split (a := pwNbCtx) (n₁ := 104) (n₂ :=
      96) (by decide) (by fperm a6)
    have a8 := FullWpBadHdr.sf_region_split (a := pwActx) (n₁ := 16) (n₂ :=
      80) (by decide) (by fperm a7)
    have a9 := FullWpBadHdr.sf_region_split (a := pwTbl) (n₁ := 40) (n₂ :=
      40) (by decide) (by fperm a8)
    have a10 := FullWpBadHdr.sf_region_split (a := pwSingH) (n₁ := 8) (n₂ :=
      32) (by decide) (by fperm a9)
    fperm a10
  have hHooks : ∃ mH, lkAccelHooksMem pwHooks pwAccelCb pwActx 0#32 1#32 0#64 0#64 0#64 mH ∧
    region pwHooks 48 mH := by
    let b1 := bytes64 [pwAccelCb, pwActx]; let b2 := bytesOf (t := i32) [0#32, 1#32]; let b3 :=
      bytes64 [0#64, 0#64, 0#64]
    have h1 : (cell64 pwHooks pwAccelCb ⋆ cell64 (pwHooks + 8#64) pwActx) (b1.At pwHooks) := by
      have h := array64_bytes pwHooks [pwAccelCb, pwActx] (by simp); simp only [array64_cons,
        array64_nil, sep_emp] at h; exact h
    have h2 := pw_i32_pair (pwHooks + 16#64) 0#32 1#32
    have h3 : (cell64 (pwHooks + 24#64) 0#64 ⋆ cell64 (pwHooks + 32#64) 0#64 ⋆
      cell64 (pwHooks + 40#64) 0#64) (b3.At (pwHooks + 24#64)) := by
      have h := array64_bytes (pwHooks + 24#64) [0#64, 0#64, 0#64] (by simp)
      simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
    have s2 := pw_at_append_sep (n1 := 8) (n2 := 24) (by decide)
      (by simp [b3, bytes64_length]) (by decide) (by decide) h2 h3
    have s1 := pw_at_append_sep (n1 := 16) (n2 := 32) (by simp [b1, bytes64_length])
      (by rw [List.length_append, show b2.length = 8 by decide,
            show b3.length = 24 by simp [b3, bytes64_length]]) (by decide) (by decide) h1 s2
    refine ⟨(b1 ++ (b2 ++ b3)).At pwHooks, ?_,
      ⟨_, by rw [List.length_append, List.length_append, show b1.length = 16 by simp [b1,
        bytes64_length],
            show b2.length = 8 by decide, show b3.length = 24 by simp [b3, bytes64_length]], rfl⟩⟩
    unfold lkAccelHooksMem; rw [show pwHooks + 16#64 + 4#64 = pwHooks + 20#64 by decide] at s1
    fperm s1
  obtain ⟨mH, hmH, hHR⟩ := hHooks
  obtain ⟨mSt, hmSt, hStR⟩ := pw_tcSt_bytes pwTcSt sfuWitRt sfuWitEnvP
  have hHkCfg : lkSfHookCfgMem pwHkCfg 1#64 1#64 pwPins 1#64 ((bytes64 [1#64, 1#64, pwPins,
    1#64]).At pwHkCfg) := by
    have h := array64_bytes pwHkCfg [1#64, 1#64, pwPins, 1#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; unfold lkSfHookCfgMem
    fperm h
  have hMvTr : ∃ mT, lkSfWpTriggerMem pwMvTrig 0#32 0#32 0#64 0#64 0#64 0#64 0#64 mT ∧
    region pwMvTrig 48 mT := by
    let b1 := bytesOf (t := i32) [0#32, 0#32]; let b2 := bytes64 [0#64, 0#64, 0#64, 0#64, 0#64]
    have h1 := pw_i32_pair pwMvTrig 0#32 0#32
    have h2 : (cell64 (pwMvTrig + 8#64) 0#64 ⋆ cell64 (pwMvTrig + 16#64) 0#64 ⋆
      cell64 (pwMvTrig + 24#64) 0#64 ⋆
        cell64 (pwMvTrig + 32#64) 0#64 ⋆
          cell64 (pwMvTrig + 40#64) 0#64) (b2.At (pwMvTrig + 8#64)) := by
      have h := array64_bytes (pwMvTrig + 8#64) [0#64, 0#64, 0#64, 0#64, 0#64] (by simp)
      simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
    have s1 := pw_at_append_sep (n1 := 8) (n2 := 40) (by decide)
      (by simp [b2, bytes64_length]) (by decide) (by decide) h1 h2
    exact ⟨(b1 ++ b2).At pwMvTrig, by unfold lkSfWpTriggerMem; fperm s1,
      ⟨_, by simp only [List.length_append, show b1.length = 8 by decide,
            show b2.length = 40 by simp [b2, bytes64_length]], rfl⟩⟩
  obtain ⟨mMvTr, hmMvTr, hMvTrR⟩ := hMvTr
  have hMctx : lkSfModeVCtxMem pwMctx pwTcSt pwHkCfg pwMvTrig 0#64 0#64 0#64 0#64 pwExecPtr
      0#64 0#64 0#64 0#64 0#64
      ((bytes64 [pwTcSt, pwHkCfg, pwMvTrig, 0#64, 0#64, 0#64, 0#64, pwExecPtr, 0#64, 0#64, 0#64,
        0#64, 0#64]).At pwMctx) := by
    have h := array64_bytes pwMctx [pwTcSt, pwHkCfg, pwMvTrig, 0#64, 0#64, 0#64, 0#64, pwExecPtr,
      0#64, 0#64, 0#64, 0#64, 0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; unfold lkSfModeVCtxMem
    fperm h
  have hNbTr : lkSfNativeBinTrigMem pwNbTrig 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      ((bytes64 [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]).At pwNbTrig) := by
    have h := array64_bytes pwNbTrig [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
    unfold lkSfNativeBinTrigMem; fperm h
  have hNbCtx : lkSfNativeBinCtxMem pwNbCtx pwTcSt pwPins 1#64 pwTbl 1#64 pwNbTrig pwSingH
      pSort pSort pSort 0#64 0#64 0#64
      ((bytes64 [pwTcSt, pwPins, 1#64, pwTbl, 1#64, pwNbTrig, pwSingH, pSort, pSort, pSort, 0#64,
        0#64, 0#64]).At pwNbCtx) := by
    have h := array64_bytes pwNbCtx [pwTcSt, pwPins, 1#64, pwTbl, 1#64, pwNbTrig, pwSingH, pSort,
      pSort, pSort, 0#64, 0#64, 0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
    unfold lkSfNativeBinCtxMem; fperm h
  have hActx : lkSfV2AccelCtxMem pwActx pwMctx pwNbCtx ((bytes64 [pwMctx, pwNbCtx]).At pwActx) := by
    have h := array64_bytes pwActx [pwMctx, pwNbCtx] (by simp)
    simp only [array64_cons, array64_nil, sep_emp] at h; unfold lkSfV2AccelCtxMem; exact h
  have hTbl : ∃ mT, SfNativeBinTableMem witPlugRo [bvSolveVerifiedBin] pwTbl mT ∧
    region pwTbl 40 mT := by
    let ent : NativeBinEntryVal :=
      ⟨0#64, 0#64, pwBvFnPtr, BitVec.ofNat 64 bvSolveVerifiedBin.maxWorkCap, 0#64⟩
    let ws := [ent.trigPtr, ent.trigLen, ent.fnPtr, ent.maxWork, ent.outLen]
    have h := array64_bytes pwTbl ws (by simp [ws])
    simp only [ws, array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h
    have hEnt : lkSfNativeBinEntryMem pwTbl ent ((bytes64 ws).At pwTbl) := by
      unfold lkSfNativeBinEntryMem; fperm h
    refine ⟨(bytes64 ws).At pwTbl, ⟨by decide, [(ent, [])], rfl, fun i hi _ => ?_, ?_⟩,
      ⟨bytes64 ws, by simp [bytes64_length, ws], rfl⟩⟩
    · have hi0 : i = 0 := by simp at hi; exact hi
      subst hi0; exact ⟨rfl, rfl, rfl, rfl, by simp [ent]⟩
    · have hEmp : (bytes 0#64 [] : Mem 64 → Prop) = emp := by
        unfold bytes; exact (eq_nil_At 0#64).symm
      simp only [List.map, lkSfNativeBinTableMem, SfNativeBinTrigsMem, sep_emp]; rw [hEmp, sep_emp]
      exact hEnt
  obtain ⟨mTbl, hmTbl, hTblR⟩ := hTbl
  have hSing : array64 pwSingH [0#64] ((bytes64 [0#64]).At pwSingH) :=
    array64_bytes pwSingH [0#64] (by simp)
  have hPins : ∃ mP, univPinArrayMem pwPins [(1#64, pCi, 0#32, 0#32, 0#64)] mP ∧
    region pwPins 32 mP := by
    let b1 := bytes64 [1#64, pCi]; let b2 := bytesOf (t := i32) [0#32, 0#32]; let b3 :=
      bytes64 [0#64]
    have h1 : (cell64 pwPins 1#64 ⋆ cell64 (pwPins + 8#64) pCi) (b1.At pwPins) := by
      have h := array64_bytes pwPins [1#64, pCi] (by simp); simp only [array64_cons, array64_nil,
        sep_emp] at h; exact h
    have h2 := pw_i32_pair (pwPins + 16#64) 0#32 0#32
    have h3 : cell64 (pwPins + 24#64) 0#64 (b3.At (pwPins + 24#64)) := by
      have h := array64_bytes (pwPins + 24#64) [0#64] (by simp); simp only [array64_cons,
        array64_nil, sep_emp] at h; exact h
    have s2 := pw_at_append_sep (n1 := 8) (n2 := 8) (by decide)
      (by simp [b3, bytes64_length]) (by decide) (by decide) h2 h3
    have s1 := pw_at_append_sep (n1 := 16) (n2 := 16) (by simp [b1, bytes64_length])
      (by rw [List.length_append, show b2.length = 8 by decide,
            show b3.length = 8 by simp [b3, bytes64_length]]) (by decide) (by decide) h1 s2
    refine ⟨(b1 ++ (b2 ++ b3)).At pwPins, ?_,
      ⟨_, by rw [List.length_append, List.length_append, show b1.length = 16 by simp [b1,
        bytes64_length],
            show b2.length = 8 by decide, show b3.length = 8 by simp [b3, bytes64_length]], rfl⟩⟩
    simp only [univPinArrayMem, univPinEntryMem, sep_emp]
    rw [show pwPins + 16#64 + 4#64 = pwPins + 20#64 by decide] at s1; fperm s1
  obtain ⟨mPins, hmPins, hPinsR⟩ := hPins
  -- Replace all 11 sub-regions inside `region pwHooks 704` keeping exact `Eq` witnesses!
  let mHkCfg : Mem 64 := (bytes64 [1#64, 1#64, pwPins, 1#64]).At pwHkCfg
  let mMctx : Mem 64 :=
    (bytes64 [pwTcSt, pwHkCfg, pwMvTrig, 0#64, 0#64, 0#64, 0#64, pwExecPtr, 0#64, 0#64, 0#64, 0#64,
    0#64]).At pwMctx
  let mNbTr : Mem 64 := (bytes64 [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]).At pwNbTrig
  let mNbCtx : Mem 64 :=
    (bytes64 [pwTcSt, pwPins, 1#64, pwTbl, 1#64, pwNbTrig, pwSingH, pSort, pSort, pSort, 0#64, 0#64,
    0#64]).At pwNbCtx
  let mActx : Mem 64 := (bytes64 [pwMctx, pwNbCtx]).At pwActx
  let mSing : Mem 64 := (bytes64 [0#64]).At pwSingH
  have hHkCfgR : region pwHkCfg 32 mHkCfg := ⟨_, by simp [bytes64_length], rfl⟩
  have hMctxR : region pwMctx 104 mMctx := ⟨_, by simp [bytes64_length], rfl⟩
  have hNbTrR : region pwNbTrig 56 mNbTr := ⟨_, by simp [bytes64_length], rfl⟩
  have hNbCtxR : region pwNbCtx 104 mNbCtx := ⟨_, by simp [bytes64_length], rfl⟩
  have hActxR : region pwActx 16 mActx := ⟨_, by simp [bytes64_length], rfl⟩
  have hSingR : region pwSingH 8 mSing := ⟨_, by simp [bytes64_length], rfl⟩
  obtain ⟨m1, hm1⟩ := region_replace_w (by fperm hSp) mH (show Eq mH mH from rfl) hHR
  obtain ⟨m2, hm2⟩ := region_replace_w (by fperm hm1) mSt (show Eq mSt mSt from rfl) hStR
  obtain ⟨m3, hm3⟩ :=
    region_replace_w (by fperm hm2) mHkCfg (show Eq mHkCfg mHkCfg from rfl) hHkCfgR
  obtain ⟨m4, hm4⟩ := region_replace_w (by fperm hm3) mMvTr (show Eq mMvTr mMvTr from rfl) hMvTrR
  obtain ⟨m5, hm5⟩ := region_replace_w (by fperm hm4) mMctx (show Eq mMctx mMctx from rfl) hMctxR
  obtain ⟨m6, hm6⟩ := region_replace_w (by fperm hm5) mNbTr (show Eq mNbTr mNbTr from rfl) hNbTrR
  obtain ⟨m7, hm7⟩ :=
    region_replace_w (by fperm hm6) mNbCtx (show Eq mNbCtx mNbCtx from rfl) hNbCtxR
  obtain ⟨m8, hm8⟩ := region_replace_w (by fperm hm7) mActx (show Eq mActx mActx from rfl) hActxR
  obtain ⟨m9, hm9⟩ := region_replace_w (by fperm hm8) mTbl (show Eq mTbl mTbl from rfl) hTblR
  obtain ⟨m10, hm10⟩ := region_replace_w (by fperm hm9) mSing (show Eq mSing mSing from rfl) hSingR
  obtain ⟨mExt, hmExt⟩ :=
    region_replace_w (by fperm hm10) mPins (show Eq mPins mPins from rfl) hPinsR
  have hExtReg : region pwHooks 704 mExt := by
    have s0 := sep_mono (fun _ h => h ▸ hHR) (by fperm hmExt : (Eq mH ⋆ _) mExt)
    have s1 := sep_mono (fun _ h => h ▸ hStR) (by fperm s0 : (Eq mSt ⋆ _) mExt)
    have s2 := sep_mono (fun _ h => h ▸ hHkCfgR) (by fperm s1 : (Eq mHkCfg ⋆ _) mExt)
    have s3 := sep_mono (fun _ h => h ▸ hMvTrR) (by fperm s2 : (Eq mMvTr ⋆ _) mExt)
    have s4 := sep_mono (fun _ h => h ▸ hMctxR) (by fperm s3 : (Eq mMctx ⋆ _) mExt)
    have s5 := sep_mono (fun _ h => h ▸ hNbTrR) (by fperm s4 : (Eq mNbTr ⋆ _) mExt)
    have s6 := sep_mono (fun _ h => h ▸ hNbCtxR) (by fperm s5 : (Eq mNbCtx ⋆ _) mExt)
    have s7 := sep_mono (fun _ h => h ▸ hActxR) (by fperm s6 : (Eq mActx ⋆ _) mExt)
    have s8 := sep_mono (fun _ h => h ▸ hTblR) (by fperm s7 : (Eq mTbl ⋆ _) mExt)
    have s9 := sep_mono (fun _ h => h ▸ hSingR) (by fperm s8 : (Eq mSing ⋆ _) mExt)
    have s10 := sep_mono (fun _ h => h ▸ hPinsR) (by fperm s9 : (Eq mPins ⋆ _) mExt)
    have m9a := FullWpBadHdr.sf_region_merge (a := pwSingH) (n₁ := 8) (n₂ :=
      32) (by decide) (by fperm s10)
    have m8a := FullWpBadHdr.sf_region_merge (a := pwTbl) (n₁ := 40) (n₂ :=
      40) (by decide) (by fperm m9a)
    have m7a := FullWpBadHdr.sf_region_merge (a := pwActx) (n₁ := 16) (n₂ :=
      80) (by decide) (by fperm m8a)
    have m6a := FullWpBadHdr.sf_region_merge (a := pwNbCtx) (n₁ := 104) (n₂ :=
      96) (by decide) (by fperm m7a)
    have m5a := FullWpBadHdr.sf_region_merge (a := pwNbTrig) (n₁ := 56) (n₂ :=
      200) (by decide) (by fperm m6a)
    have m4a := FullWpBadHdr.sf_region_merge (a := pwMctx) (n₁ := 104) (n₂ :=
      256) (by decide) (by fperm m5a)
    have m3a := FullWpBadHdr.sf_region_merge (a := pwMvTrig) (n₁ := 48) (n₂ :=
      360) (by decide) (by fperm m4a)
    have m2a := FullWpBadHdr.sf_region_merge (a := pwHkCfg) (n₁ := 32) (n₂ :=
      408) (by decide) (by fperm m3a)
    have m1a := FullWpBadHdr.sf_region_merge (a := pwTcSt) (n₁ := 216) (n₂ :=
      440) (by decide) (by fperm m2a)
    have m0a := FullWpBadHdr.sf_region_merge (a := pwHooks) (n₁ := 48) (n₂ :=
      656) (by decide) (by fperm m1a)
    simpa [sep_emp] using m0a
  -- Concrete `mCtxLive`, `mOutErr`, `mWctx`, `mTc7`
  have hCtxLive : ∃ mC, sfCtxMem pwCtxRaw sfuWitSt pwHooks 16#64 128#64 0#32 0#32 mC ∧
    region pwCtxRaw 40 mC := by
    let b1 := bytes64 [sfuWitSt, pwHooks, 16#64, 128#64]; let b2 := bytesOf (t := i32) [0#32, 0#32]
    have h1 : (cell64 pwCtxRaw sfuWitSt ⋆ cell64 (pwCtxRaw + 8#64) pwHooks ⋆
      cell64 (pwCtxRaw + 16#64) 16#64 ⋆
        cell64 (pwCtxRaw + 24#64) 128#64) (b1.At pwCtxRaw) := by
      have h := array64_bytes pwCtxRaw [sfuWitSt, pwHooks, 16#64, 128#64] (by simp)
      simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
    have h2 := pw_i32_pair (pwCtxRaw + 32#64) 0#32 0#32
    have s1 := pw_at_append_sep (n1 := 32) (n2 := 8) (by simp [b1, bytes64_length])
      (by decide) (by decide) (by decide) h1 h2
    refine ⟨(b1 ++ b2).At pwCtxRaw, ?_,
      ⟨_, by rw [List.length_append, show b1.length = 32 by simp [b1, bytes64_length],
            show b2.length = 8 by decide], rfl⟩⟩
    unfold sfCtxMem; rw [show pwCtxRaw + 32#64 + 4#64 = pwCtxRaw + 36#64 by decide] at s1; fperm s1
  obtain ⟨mCtxLive, hmCtxLive, hCtxR⟩ := hCtxLive
  have hOutErr : ∃ mO, cell (t := i32) pwOutErr 0#32 mO ∧ region pwOutErr 4 mO :=
    ⟨(scalarToBytes i32 0#32).At pwOutErr, rfl, ⟨scalarToBytes i32 0#32, by decide, rfl⟩⟩
  obtain ⟨mOutErr, hmOutErr, hOutR⟩ := hOutErr
  have hWctx : ∃ mW,
    TypeChecker.LiveAccelWp.lkWhnfCtxMem pwWctx sfuWitEnvP 0#64 0#64 0#64 0#64 0#64 0#64 128#64
      0#32 0#32 1#32 1#32 sfuWitEnvP 0#64 mW ∧ region pwWctx 96 mW := by
    let b1 := bytes64 [sfuWitEnvP, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 128#64]
    let b2 := bytesOf (t := i32) [0#32, 0#32, 1#32, 1#32]; let b3 := bytes64 [sfuWitEnvP, 0#64]
    have h1 : (cell64 pwWctx sfuWitEnvP ⋆ cell64 (pwWctx + 8#64) 0#64 ⋆
      cell64 (pwWctx + 16#64) 0#64 ⋆
        cell64 (pwWctx + 24#64) 0#64 ⋆ cell64 (pwWctx + 32#64) 0#64 ⋆ cell64 (pwWctx + 40#64) 0#64 ⋆
        cell64 (pwWctx + 48#64) 0#64 ⋆ cell64 (pwWctx + 56#64) 128#64) (b1.At pwWctx) := by
      have h := array64_bytes pwWctx [sfuWitEnvP, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
        128#64] (by simp)
      simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; fperm h
    have h2 : (cell (t := i32) (pwWctx + 64#64) 0#32 ⋆ cell (t := i32) (pwWctx + 68#64) 0#32 ⋆
        cell (t := i32) (pwWctx + 72#64) 1#32 ⋆ cell (t :=
          i32) (pwWctx + 76#64) 1#32) (b2.At (pwWctx + 64#64)) := by
      have h := array_bytes (t :=
        i32) (pwWctx + 64#64) [0#32, 0#32, 1#32, 1#32] (by simp [Ty.bytes, Ty.size])
      rw [array_cons, array_cons, array_cons, array_cons, array_nil, sep_emp] at h
      fperm h
    have h3 : (cell64 (pwWctx + 80#64) sfuWitEnvP ⋆
      cell64 (pwWctx + 88#64) 0#64) (b3.At (pwWctx + 80#64)) := by
      have h := array64_bytes (pwWctx + 80#64) [sfuWitEnvP, 0#64] (by simp)
      simp only [array64_cons, array64_nil, sep_emp] at h; fperm h
    have s2 := pw_at_append_sep (n1 := 16) (n2 := 16) (by decide)
      (by simp [b3, bytes64_length]) (by decide) (by decide) h2 h3
    have s1 := pw_at_append_sep (n1 := 64) (n2 := 32) (by simp [b1, bytes64_length])
      (by rw [List.length_append, show b2.length = 16 by decide,
            show b3.length = 16 by simp [b3, bytes64_length]]) (by decide) (by decide) h1 s2
    exact ⟨(b1 ++ (b2 ++ b3)).At pwWctx, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem; fperm s1,
      ⟨_, by rw [List.length_append, List.length_append, show b1.length = 64 by simp [b1,
        bytes64_length],
            show b2.length = 16 by decide, show b3.length = 16 by simp [b3, bytes64_length]], rfl⟩⟩
  obtain ⟨mWctx, hmWctx, hWctxR⟩ := hWctx
  obtain ⟨mTc7, hmTc7, hTc7R⟩ := pw_tc120_bytes pwTc sfuWitSt 128#64 pwHooks
  have hmExtBody : (lkAccelHooksMem pwHooks pwAccelCb pwActx 0#32 1#32 0#64 0#64 0#64 ⋆
      cell64 pwTcSt sfuWitRt ⋆ cell64 (pwTcSt + 8#64) 0#64 ⋆ cell64 (pwTcSt + 16#64) sfuWitEnvP ⋆
      lkNameGenMem (pwTcSt + 24#64) 1#64 0#64 ⋆ sfuWitEmptyCaches.mem pwTcSt ⋆
      cell64 (pwTcSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkSfHookCfgMem pwHkCfg 1#64 1#64 pwPins 1#64 ⋆
      lkSfWpTriggerMem pwMvTrig 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfModeVCtxMem pwMctx pwTcSt pwHkCfg pwMvTrig 0#64 0#64 0#64 0#64 pwExecPtr 0#64 0#64 0#64
        0#64 0#64 ⋆
      lkSfNativeBinTrigMem pwNbTrig 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfNativeBinCtxMem pwNbCtx pwTcSt pwPins 1#64 pwTbl 1#64 pwNbTrig pwSingH pSort pSort pSort
        0#64 0#64 0#64 ⋆
      lkSfV2AccelCtxMem pwActx pwMctx pwNbCtx ⋆
      SfNativeBinTableMem witPlugRo [bvSolveVerifiedBin] pwTbl ⋆ array64 pwSingH [0#64] ⋆
      univPinArrayMem pwPins [(1#64, pCi, 0#32, 0#32, 0#64)] ⋆ emp) mExt := by
    have s0 := sep_mono (fun _ h => h ▸ hmH) (by fperm hmExt : (Eq mH ⋆ _) mExt)
    have s1 := sep_mono (fun _ h => h ▸ hmSt) (by fperm s0 : (Eq mSt ⋆ _) mExt)
    have s2 := sep_mono (fun _ h => by subst h; exact hHkCfg) (by fperm s1 : (Eq mHkCfg ⋆ _) mExt)
    have s3 := sep_mono (fun _ h => h ▸ hmMvTr) (by fperm s2 : (Eq mMvTr ⋆ _) mExt)
    have s4 := sep_mono (fun _ h => by subst h; exact hMctx) (by fperm s3 : (Eq mMctx ⋆ _) mExt)
    have s5 := sep_mono (fun _ h => by subst h; exact hNbTr) (by fperm s4 : (Eq mNbTr ⋆ _) mExt)
    have s6 := sep_mono (fun _ h => by subst h; exact hNbCtx) (by fperm s5 : (Eq mNbCtx ⋆ _) mExt)
    have s7 := sep_mono (fun _ h => by subst h; exact hActx) (by fperm s6 : (Eq mActx ⋆ _) mExt)
    have s8 := sep_mono (fun _ h => h ▸ hmTbl) (by fperm s7 : (Eq mTbl ⋆ _) mExt)
    have s9 := sep_mono (fun _ h => by subst h; exact hSing) (by fperm s8 : (Eq mSing ⋆ _) mExt)
    have s10 := sep_mono (fun _ h => h ▸ hmPins) (by fperm s9 : (Eq mPins ⋆ _) mExt)
    rw [sep_emp]; fperm s10
  refine ⟨mExt, mCtxLive, mOutErr, mWctx, mTc7, hExtReg,
    ⟨lkExtFramed_empty emp, fun q hq => by
        unfold rcUnit at hq; by_cases hq1 : q = 1#64
        · subst hq1; exact bagAdd_pos_right (bagAdd_pos_right (bagSingle_pos _))
        · simp [hq1] at hq,
     hMpzCl, bagEmpty, 0#64, 0#64, 0#64, sfuWitEmptyCaches, fun _ => 0, 1#64, 0#64, .anonymous,
     0#32, 0#32, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     rfl, hCsBuf.symm, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, rfl, by decide, by decide, by decide, by decide, rfl,
     hSort0, hSort0, hSort0, by decide, hCsEmpty, rfl, by decide, hBlob,
     ⟨.sort .zero, hSortD, by decide⟩, ⟨.sort .zero, hSortD⟩, ⟨.sort .zero, hSortD⟩,
     fun sh hmem hne => by simp at hmem; exact absurd hmem hne, hRoots, hmExtBody⟩,
    hCtxR, hmCtxLive, hOutR, hmOutErr, hWctxR, hmWctx, hTc7R, hmTc7⟩

private theorem pw_mheap_add_alloc {regs : List RegionEntry} {live : AllocMap}
    {base sz : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (MultiHeapInv sfuWitRt regs live ⋆ region base 33500 ⋆ F) m)
    (hlen : regs.length < mheapMaxRegions)
    (hCapGe : initPad base + heapBytes + pageStride ≤ 33500) (hsz2k : sz.toNat ≤ 2048)
    (hDisj : ∀ r ∈ regs, DisjointInterval base 33500 r.base r.cap)
    (hfit : base.toNat + 33500 < 2 ^ 64) :
    ∃ (p : BitVec 64) (regs' : List RegionEntry) (m' : Mem 64),
      SameRegionsGeom (regs ++ [RegionEntry.mk (base + BitVec.ofNat 64 (initPad base))
        base 33500 AllocMap.empty]) regs' ∧
      p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ live p = none ∧
      (MultiHeapInv sfuWitRt regs' (live.insert p (allocCap sz.toNat)) ⋆
        region p (allocCap sz.toNat) ⋆ F) m' := by
  have hRun : ∀ {fn : Fn} (hfn : fn ∈ c0MultiHeapMod.fns) {xs : Tup Val fn.as} {m0 : Mem 64}
      {Q : Post fn.rs}, c0MultiHeapEnv fn.name fn.as fn.rs xs m0 Q (fun _ _ _ _ => False) →
      ∃ r m', Q r m' := fun {fn} hfn {xs m0 Q} hspec => by
    haveI : ModuleNoStackAlloc c0MultiHeapMod := ⟨by decide⟩
    have hsig : fn.sig ∈ c0MultiHeapMod.sigs := by
      simp only [Module.sigs, List.mem_append]; exact Or.inl (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
    obtain ⟨_, _, _, res, _, hne, hok⟩ :=
      envTerminates_of_moduleOk c0MultiHeapMod_moduleOk rfl fn.name fn.as fn.rs xs m0 Q
        (fun _ _ _ _ => False) ⟨hsig, hspec⟩
    cases res with
    | outOfFuel => exact False.elim (hne rfl)
    | ub | exit _ _ _ => exact False.elim hok
    | ok r m' => exact ⟨r, m', hok⟩
  have hSat := c0MultiHeapEnv_sat.right
  have hcap : (33500#64 : BitVec 64).toNat = 33500 := rfl
  let rNew : RegionEntry :=
    { h := base + BitVec.ofNat 64 (initPad base), base := base, cap := 33500, live :=
      AllocMap.empty }
  have hMemAdd : c0_mheap_add_region ∈ c0MultiHeapMod.fns := by
    rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ (by simp [c0_mheap_fns])
  have hMemMal : c0_mheap_malloc ∈ c0MultiHeapMod.fns := by
    rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ (by simp [c0_mheap_fns])
  obtain ⟨⟨_, ⟨⟩⟩, m1, hm1⟩ := hRun hMemAdd
    (has_c0_mheap_add_region hSat (sfuWitRt, base, 33500#64, ()) m
      (fun (_, ()) m1 => (MultiHeapInv sfuWitRt (regs ++ [rNew]) live ⋆ F) m1) _
      ⟨regs, live, F, by rw [hcap]; exact hm, fun _ m1 hres => by
        rcases hres with ⟨_, hbad, _⟩ | ⟨_, _, _, _, _, _, hm1⟩
        · exfalso; rcases hbad with h1 | h2 | h3 | h4 | ⟨r, hr, hnd⟩
          · omega
          · exact absurd h2 (by decide)
          · rw [hcap] at h3; omega
          · rw [hcap] at h4; omega
          · rw [hcap] at hnd; exact hnd (hDisj r hr)
        · rw [hcap] at hm1; exact hm1⟩)
  obtain ⟨⟨p, ⟨⟩⟩, m2, regs', hGeom, hp0, hpal, hnone, hm2⟩ := hRun hMemMal
    (has_c0_mheap_malloc hSat (sfuWitRt, sz, ()) m1
      (fun (p, ()) m2 => ∃ regs',
        SameRegionsGeom (regs ++ [rNew]) regs' ∧ p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ live p = none ∧
        (MultiHeapInv sfuWitRt regs' (live.insert p (allocCap sz.toNat)) ⋆
          region p (allocCap sz.toNat) ⋆ F) m2) _
      ⟨regs ++ [rNew], live, F, hm1, fun p m2 hres => by
        rcases hres with ⟨_, hoom, _⟩ |
            ⟨regs', cap', hGeom, hp0, hpal, _, hcapAc, _, _, _, hnone, hm2⟩
        · exact False.elim (not_mayOom_small_empty hsz2k (hoom rNew (by simp)))
        · rw [hcapAc] at hm2; exact ⟨regs', hGeom, hp0, hpal, hnone, hm2⟩⟩)
  exact ⟨p, regs', m2, hGeom, hp0, hpal, hnone, hm2⟩

private theorem pw_alloc_4regs :
    ∃ (pSort pCv pQv pCi head : BitVec 64) (regs4 : List RegionEntry) (rm : LkRtMeta)
      (dsRest : List (BitVec 64)) (dsCapBytes : Nat) (cs : SfTcCaches)
      (R_pin : BitVec 64 → Nat) (mPers m4 : Mem 64),
      let live4 : AllocMap :=
        (((AllocMap.empty.insert pSort 32).insert pCv 32).insert pQv 32).insert pCi 32
      pSort ≠ 0#64 ∧ pSort.toNat % 16 = 0 ∧ isTaggedScalar pSort = false ∧ pSort ≠ 1#64 ∧
      pCv ≠ 0#64 ∧ pCv.toNat % 16 = 0 ∧ isTaggedScalar pCv = false ∧ pCv ≠ 1#64 ∧
      pQv ≠ 0#64 ∧ pQv.toNat % 16 = 0 ∧ isTaggedScalar pQv = false ∧ pQv ≠ 1#64 ∧
      pCi ≠ 0#64 ∧ pCi.toNat % 16 = 0 ∧ isTaggedScalar pCi = false ∧ pCi ≠ 1#64 ∧
      pCv ≠ pSort ∧ pQv ≠ pCv ∧ pQv ≠ pSort ∧ pCi ≠ pQv ∧ pCi ≠ pCv ∧ pCi ≠ pSort ∧
      rm.delLen = 0 ∧ rm.delLen ≤ rm.delCap ∧ rm.delCap = 0 ∧
      rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0 ∧
      (∀ p, rcSupp (fun q => (rcUnit head q + sfTcCachesMapRc cs q + R_pin q) +
          rcFull (fun _ => 0) (fun _ => 0) q) p → LkLiveObjAtH LkHeapMap.empty p) ∧
      (∀ H, SfMemSafeCachesWf H R_pin cs) ∧ (∀ q, cs.bufLive q = none) ∧
      LkPersistMem LkPersistMap.empty mPers ∧
      (MultiHeapInv sfuWitRt regs4 live4 ⋆
        region pSort 32 ⋆ region pCv 32 ⋆ region pQv 32 ⋆ region pCi 32 ⋆
        region 0x60000#64 1280 ⋆
        lkRtMetaMem sfuWitRt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPers ⋆
        cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
        cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
        cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
        lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty) m4 := by
  have hDisjAt : ∀ {bs1 bs2 : List UInt8} {a1 a2 : BitVec 64} {n1 n2 : Nat},
      bs1.length = n1 → bs2.length = n2 → a1.toNat + n1 ≤ a2.toNat → a2.toNat + n2 < 2 ^ 64 →
      (bs1.At a1).inter (bs2.At a2) = ∅ := fun {bs1 bs2 a1 a2 n1 n2} hl1 hl2 h1 h2 => by
    apply Std.ExtHashMap.ext_getElem?; intro k; rw [getElem?_empty]
    cases hk : ((bs1.At a1).inter (bs2.At a2))[k]? with
    | none => rfl
    | some _ =>
      have hmem : k ∈ (bs1.At a1).inter (bs2.At a2) :=
        Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
      rw [inter_eq, mem_inter_iff] at hmem
      obtain ⟨i, hi, hk1⟩ := (mem_At_iff bs1 a1 k).mp hmem.1
      obtain ⟨j, hj, hk2⟩ := (mem_At_iff bs2 a2 k).mp hmem.2
      rw [hl1] at hi; rw [hl2] at hj
      have hk1n : k.toNat = a1.toNat + i := by
        rw [hk1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have hk2n : k.toNat = a2.toNat + j := by
        rw [hk2, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      omega
  have hDisjU : ∀ {m0 m1 m2 : Mem 64}, m0.inter m1 = ∅ → m0.inter m2 = ∅ →
      m0.inter (m1.union m2) = ∅ := fun {m0 m1 m2} h01 h02 => by
    apply Std.ExtHashMap.ext_getElem?; intro k; rw [getElem?_empty]
    cases hk : (m0.inter (m1.union m2))[k]? with
    | none => rfl
    | some _ =>
      have hm := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
      rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hm
      rcases hm.2 with h1 | h2
      · have hb : k ∈ m0.inter m1 := by rw [inter_eq, mem_inter_iff]; exact ⟨hm.1, h1⟩
        rw [h01] at hb; simp at hb
      · have hb : k ∈ m0.inter m2 := by rw [inter_eq, mem_inter_iff]; exact ⟨hm.1, h2⟩
        rw [h02] at hb; simp at hb
  have hAl16 : ∀ {p : BitVec 64}, p.toNat % 16 = 0 → isTaggedScalar p = false ∧ p ≠ 1#64 :=
    fun {p} hal => by
      have hns : isTaggedScalar p = false := by
        unfold isTaggedScalar; simp only [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
        change p.toNat % 2 = 0; omega
      exact ⟨hns, fun h => by subst h; exact absurd hns (by decide)⟩
  have hModeVCells : (cell64 sfuWitRt 0#64 ⋆ fun _ => True) sfuWitMemModeV ∧
      (cell64 (sfuWitRt + 1568#64) 0#64 ⋆ fun _ => True) sfuWitMemModeV := by
    have hLenSt : sfuWitStBytes.length = 216 := by simp [sfuWitStBytes, bytes64_length]
    have hLenTc : (sfuWitTcBytes sfuWitHooks).length = 120 := by
      simp [sfuWitTcBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
    have hLenEnv : sfuWitEnvBytes.length = 64 := by
      simp [sfuWitEnvBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
    have hLenHk : sfuWitHooksBytes.length = 48 := by
      simp [sfuWitHooksBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
    let tail := sfuWitStBytes ++ sfuWitTcBytes sfuWitHooks ++ sfuWitEnvBytes ++ sfuWitHooksBytes
    have hLenTail : tail.length = 448 := by simp [tail, hLenSt, hLenTc, hLenEnv, hLenHk]
    have hModeVEq : sfuWitMemModeV = (sfuWitRtBytes ++ tail).At sfuWitRt := by
      simp [sfuWitMemModeV, tail, List.append_assoc]
    rw [hModeVEq]; constructor
    · have hEq : sfuWitRtBytes ++ tail = bytes64 [0#64] ++ (bytes64 [0#64] ++
          bytes64 (List.replicate mheapMaxRegions 0#64) ++
            bytes64 (List.replicate mheapMaxRegions 0#64) ++
          bytes64 (List.replicate mheapMaxRegions 0#64) ++ bytes64 [0#64, 0#64, 0#64, 0#64, 0#64,
            0#64] ++ tail) := by
        simp [sfuWitRtBytes, bytes64, List.append_assoc]
      rw [hEq]
      have hc : cell64 sfuWitRt 0#64 ((bytes64 [0#64]).At sfuWitRt) := by
        have h := array64_bytes sfuWitRt [0#64] (by simp); rw [array64_cons, array64_nil,
          sep_emp] at h; exact h
      exact pw_at_append_sep (n1 := 8) (n2 := 2040) (by simp [bytes64_length])
        (by simp [bytes64_length, mheapMaxRegions, hLenTail]) (by decide) rfl hc trivial
    · let pfx := bytes64 [0#64, 0#64] ++ bytes64 (List.replicate mheapMaxRegions 0#64) ++
        bytes64 (List.replicate mheapMaxRegions 0#64) ++
          bytes64 (List.replicate mheapMaxRegions 0#64) ++
        bytes64 [0#64, 0#64]
      let sfx := bytes64 [0#64, 0#64, 0#64] ++ tail
      have hEq : sfuWitRtBytes ++ tail = pfx ++ (bytes64 [0#64] ++ sfx) := by
        simp [sfuWitRtBytes, pfx, sfx, bytes64, List.append_assoc]
      rw [hEq]
      have hc : cell64 (sfuWitRt + 1568#64) 0#64 ((bytes64 [0#64]).At (sfuWitRt + 1568#64)) := by
        have h := array64_bytes (sfuWitRt + 1568#64) [0#64] (by simp)
        rw [array64_cons, array64_nil, sep_emp] at h; exact h
      have hR := pw_at_append_sep (P2 := fun _ => True) (bs2 := sfx) (a2 := sfuWitRt + 1576#64)
        (n1 := 8) (n2 := 472) (by simp [bytes64_length]) (by simp [sfx, bytes64_length, hLenTail])
        (by decide) (by decide) hc trivial
      have hAll := pw_at_append_sep (P1 := fun _ => True) (bs1 := pfx) (a1 := sfuWitRt)
        (n1 := 1568) (n2 := 480) (by simp [pfx, bytes64_length, mheapMaxRegions])
        (by simp [sfx, bytes64_length, hLenTail]) (by decide) (by decide) trivial hR
      exact sep_mono_r (fun _ _ => trivial)
        (by fperm hAll : (cell64 (sfuWitRt + 1568#64) 0#64 ⋆ ((fun _ => True) ⋆ fun _ => True)) _)
  obtain ⟨budC, oc, _, hInv0⟩ := sfuWit_modeV_inv
  rcases hInv0 with ⟨_, dyn, cs, R_pin, _, _, _, _, _, _, _, _, hLive0, hcsWf, _, _, _,
    _, _, _, hMem0⟩
  dsimp only [sfuWitCfgModeV] at hLive0
  let Rest0 : Mem 64 → Prop :=
    lkTypeCheckerMem sfuWitTc sfuWitSt dyn.head dyn.numIdx 0#64 0#32 dyn.er dyn.lpP
      dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn sfuWitHooks 1024#64 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
    cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
    UnivTcCicUnifiedWpBase.SfUnifiedHooksMem (sfuWitCfgModeV budC oc)
      UnivTcCicEnvWpInv.sfMissCodeSpecEnv
  have hSplit0 : (LkTwoZoneExtInv sfuWitRt LkHeapMap.empty LkPersistMap.empty
      (allocMapUnion cs.bufLive AllocMap.empty) ⋆ Rest0) sfuWitMemModeV := by
    rw [sep_emp] at hMem0; dsimp only [Rest0, sfuWitCfgModeV] at hMem0 ⊢; fperm hMem0
  obtain ⟨mTZ, mRest, hu0, hd0, ⟨_, hmCore0⟩, hmRest⟩ := sep_iff.mp hSplit0
  obtain ⟨mCore, mPers, huP, hdP, ⟨regs, live, rm, addrs, dsRest, dsCapBytes, _, _, _, hdomA,
    _, hdl, hdlc, _, _, hdc0, hdcP, hexLive, _, _, hmCore⟩, hPers⟩ := sep_iff.mp hmCore0
  have hmCoreFull : ((MultiHeapInv sfuWitRt regs live ⋆ lkRtMetaMem sfuWitRt rm ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty addrs ⋆
      lkHeapObjsMem LkHeapMap.empty []) ⋆ (Eq mPers ⋆ Rest0)) sfuWitMemModeV := by
    have h1 := sep_iff.mpr ⟨mCore, mPers, huP, hdP, hmCore, rfl⟩
    have h2 := sep_iff.mpr ⟨mTZ, mRest, hu0, hd0, h1, hmRest⟩; fperm h2
  have hAddrsNil : addrs = [] := by
    cases addrs with
    | nil => rfl
    | cons a _ => obtain ⟨_, ho⟩ := (hdomA a).mpr List.mem_cons_self; simp [LkHeapMap.empty] at ho
  have hRegsNil : regs = [] ∧ live = AllocMap.empty := by
    obtain ⟨mMH, mOth, huM, hdM, ⟨stM, hstWf, hstRegs, hstLive, hmhMem⟩, _⟩ :=
      sep_iff.mp (by fperm hmCoreFull : (MultiHeapInv sfuWitRt regs live ⋆ _) sfuWitMemModeV)
    have hCell1 : (cell64 sfuWitRt (BitVec.ofNat 64 stM.regs.length) ⋆ fun _ =>
      True) sfuWitMemModeV := by
      unfold mheapMem at hmhMem
      have h1 : (cell64 sfuWitRt (BitVec.ofNat 64 stM.regs.length) ⋆ fun _ => True) mMH :=
        sep_mono_r (fun _ _ => trivial) (by fperm hmhMem)
      have h2 : ((cell64 sfuWitRt (BitVec.ofNat 64 stM.regs.length) ⋆ fun _ => True) ⋆ fun _ =>
        True)
          sfuWitMemModeV := sep_iff.mpr ⟨mMH, mOth, huM, hdM, h1, trivial⟩
      exact sep_mono_r (fun _ _ => trivial) (by fperm h2)
    have hEqBv : BitVec.ofNat 64 stM.regs.length = 0#64 :=
      Option.some.inj ((loadVal_cell64 hCell1).symm.trans (loadVal_cell64 hModeVCells.1))
    have hLen0 : stM.regs.length = 0 := by
      have h1 := congrArg BitVec.toNat hEqBv
      have hlt : stM.regs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hstWf.1 (by decide)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1; exact h1
    have hNil : regs = [] := by rw [← hstRegs]; exact List.eq_nil_of_length_eq_zero hLen0
    exact ⟨hNil, by rw [← hstLive, hNil]; rfl⟩
  rcases hRegsNil with ⟨hRegsEq, hLiveEq⟩; subst hRegsEq; subst hLiveEq; subst hAddrsNil
  have hDelCap0 : rm.delCap = 0 := by
    have hCellD : (cell64 (sfuWitRt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆ fun _ =>
      True) sfuWitMemModeV := by
      unfold lkRtMetaMem at hmCoreFull; exact sep_mono_r (fun _ _ => trivial) (by fperm hmCoreFull)
    have hEqBv :=
      Option.some.inj ((loadVal_cell64 hCellD).symm.trans (loadVal_cell64 hModeVCells.2))
    have h1 := congrArg BitVec.toNat hEqBv
    have hlt : rm.delCap < 2 ^ 64 := by
      by_cases hc : rm.delCap = 0; · omega
      · have ⟨h1a, h2a, _⟩ := (hdcP (Nat.pos_of_ne_zero hc)).2.2; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1; exact h1
  obtain ⟨hDelStk0, hDsRestNil, hDsCap0⟩ := hdc0 hDelCap0
  have hCsBufNone : ∀ q, cs.bufLive q = none := fun q => by
    cases h : cs.bufLive q with
    | none => rfl
    | some c =>
      have hc0 := hexLive q c (by simp [allocMapUnion, h])
      simp [AllocMap.empty] at hc0
  have hCsSafeAll : ∀ H, SfMemSafeCachesWf H R_pin cs := fun H => by
    rcases hcsWf with ⟨w1, s1, m1, w2, s2, m2, w3, s3, m3, w4, s4, m4, w5, s5, m5,
      w6, s6, m6, _, w7, s7, m7, _⟩
    have hNoEmpty : ∀ {p e}, LiveExprIn LkHeapMap.empty p e → False := fun he => by
      have ⟨_, _, o, ho⟩ := UnivTcCicRuntimeWpBase.liveExprIn_heap_some he
      simp [LkHeapMap.empty] at ho
    exact ⟨w1, s1, (fun e he hst => let ⟨_, _, hk, _⟩ := m1 e he hst; False.elim (hNoEmpty hk)),
      w2, s2, (fun e he hst => let ⟨_, _, hk, _⟩ := m2 e he hst; False.elim (hNoEmpty hk)),
      w3, s3, (fun e he hst => let ⟨_, _, hk, _⟩ := m3 e he hst; False.elim (hNoEmpty hk)),
      w4, s4, (fun e he hst => let ⟨_, _, hk, _⟩ := m4 e he hst; False.elim (hNoEmpty hk)),
      w5, s5, (fun e he hst => let ⟨_, _, hk, _⟩ := m5 e he hst; False.elim (hNoEmpty hk)),
      w6, s6, (fun e he hst => let ⟨_, _, hk, _⟩ := m6 e he hst; False.elim (hNoEmpty hk)),
      (fun e he hst => let ⟨_, _, hk, _⟩ := m6 e he hst; False.elim (hNoEmpty hk)),
      w7, s7, (fun e he hst => let ⟨_, _, hk⟩ := m7 e he hst; False.elim (hNoEmpty hk)),
      (fun e he hst => let ⟨_, _, hk⟩ := m7 e he hst; False.elim (hNoEmpty hk)),
      UnivTcCicUnifiedWpBase.sfCachesSlabRcWf_of_bufLive_empty hCsBufNone w6 w7⟩
  let mR1 := (List.replicate 33500 0).At 0x20000#64
  let mR2 := (List.replicate 33500 0).At 0x30000#64
  let mR3 := (List.replicate 33500 0).At 0x40000#64
  let mR4 := (List.replicate 33500 0).At 0x50000#64
  let mR5 := (List.replicate 1280 0).At 0x60000#64
  have hLenModeV : (sfuWitRtBytes ++ sfuWitStBytes ++ sfuWitTcBytes sfuWitHooks ++ sfuWitEnvBytes ++
      sfuWitHooksBytes).length = 2048 := by
    simp [sfuWitRtBytes, sfuWitStBytes, sfuWitTcBytes, sfuWitEnvBytes, sfuWitHooksBytes,
      bytes64_length, bytesOf_length, mheapMaxRegions, Ty.bytes, Ty.size]
  have hR15 : (region 0x20000#64 33500 ⋆ (region 0x30000#64 33500 ⋆ (region 0x40000#64 33500 ⋆
      (region 0x50000#64 33500 ⋆ region 0x60000#64 1280))))
      (mR1.union (mR2.union (mR3.union (mR4.union mR5)))) :=
    sep_iff.mpr ⟨mR1, _, rfl,
      hDisjU (hDisjAt List.length_replicate List.length_replicate (by decide) (by decide))
      (hDisjU (hDisjAt List.length_replicate List.length_replicate (by decide) (by decide))
      (hDisjU (hDisjAt List.length_replicate List.length_replicate (by decide) (by decide))
      (hDisjAt List.length_replicate List.length_replicate (by decide) (by decide)))),
      ⟨_, List.length_replicate, rfl⟩,
      sep_iff.mpr ⟨mR2, _, rfl,
        hDisjU (hDisjAt List.length_replicate List.length_replicate (by decide) (by decide))
        (hDisjU (hDisjAt List.length_replicate List.length_replicate (by decide) (by decide))
        (hDisjAt List.length_replicate List.length_replicate (by decide) (by decide))),
        ⟨_, List.length_replicate, rfl⟩,
        sep_iff.mpr ⟨mR3, _, rfl,
          hDisjU (hDisjAt List.length_replicate List.length_replicate (by decide) (by decide))
          (hDisjAt List.length_replicate List.length_replicate (by decide) (by decide)),
          ⟨_, List.length_replicate, rfl⟩,
          sep_iff.mpr ⟨mR4, mR5, rfl,
            hDisjAt List.length_replicate List.length_replicate (by decide) (by decide),
            ⟨_, List.length_replicate, rfl⟩, ⟨_, List.length_replicate, rfl⟩⟩⟩⟩⟩
  let Frame0 : Mem 64 → Prop := lkRtMetaMem sfuWitRt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPers ⋆ Rest0
  have hmBig : (MultiHeapInv sfuWitRt [] AllocMap.empty ⋆ region 0x20000#64 33500 ⋆
      (region 0x30000#64 33500 ⋆ region 0x40000#64 33500 ⋆ region 0x50000#64 33500 ⋆
       region 0x60000#64 1280 ⋆ Frame0))
      (sfuWitMemModeV.union (mR1.union (mR2.union (mR3.union (mR4.union mR5))))) := by
    have h0a : sfuWitMemModeV.inter (mR1.union (mR2.union (mR3.union (mR4.union mR5)))) = ∅ :=
      hDisjU
        (hDisjAt (a1 := sfuWitRt) (a2 := 0x20000#64) (n1 := 2048) (n2 :=
          33500) hLenModeV List.length_replicate (by decide) (by decide))
        (hDisjU
          (hDisjAt (a1 := sfuWitRt) (a2 := 0x30000#64) (n1 := 2048) (n2 :=
            33500) hLenModeV List.length_replicate (by decide) (by decide))
          (hDisjU
            (hDisjAt (a1 := sfuWitRt) (a2 := 0x40000#64) (n1 := 2048) (n2 :=
              33500) hLenModeV List.length_replicate (by decide) (by decide))
            (hDisjU
              (hDisjAt (a1 := sfuWitRt) (a2 := 0x50000#64) (n1 := 2048) (n2 :=
                33500) hLenModeV List.length_replicate (by decide) (by decide))
              (hDisjAt (a1 := sfuWitRt) (a2 := 0x60000#64) (n1 := 2048) (n2 :=
                1280) hLenModeV List.length_replicate (by decide) (by decide)))))
    have h1 := sep_iff.mpr ⟨sfuWitMemModeV, _, rfl, h0a, hmCoreFull, hR15⟩
    dsimp only [Frame0]; fperm h1
  have hAc32 : allocCap (32#64 : BitVec 64).toNat = 32 := by decide
  obtain ⟨pSort, regs1, m1, hG1, hS0, hSAl, _, hm1⟩ := pw_mheap_add_alloc (base :=
    0x20000#64) (sz := 32#64)
    hmBig (by decide) (by unfold initPad heapBytes pageStride; decide) (by decide) (fun _
      h => by cases h) (by decide)
  rw [hAc32] at hm1
  have hDj1 : ∀ r ∈ regs1, DisjointInterval 0x30000#64 33500 r.base r.cap := fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hl : regs1.length = 1 := hG1.1; have hi0 : i = 0 := by omega
    subst hi0; obtain ⟨_, hb, hc⟩ :=
      hG1.2 0 (by simp) hi; rw [hb, hc]; unfold DisjointInterval; decide
  obtain ⟨pCv, regs2, m2, hG2, hCv0, hCvAl, hCvN1, hm2⟩ := pw_mheap_add_alloc (base :=
    0x30000#64) (sz := 32#64)
    (by fperm hm1) (by rw [hG1.1]; decide) (by unfold initPad heapBytes pageStride; decide) (by
      decide) hDj1 (by decide)
  rw [hAc32] at hm2
  have hDj2 : ∀ r ∈ regs2, DisjointInterval 0x40000#64 33500 r.base r.cap := fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hl1 : regs1.length = 1 := hG1.1; have hl2 : regs2.length = 2 := by rw [hG2.1]; simp [hl1]
    obtain ⟨_, hb, hc⟩ := hG2.2 i (by rw [← hG2.1]; exact hi) hi
    by_cases h0 : i = 0
    · subst h0; rw [List.getElem_append_left (by omega)] at hb hc
      obtain ⟨_, hb0, hc0⟩ :=
        hG1.2 0 (by simp) (by omega); rw [hb, hc, hb0, hc0]; unfold DisjointInterval; decide
    · have h1 : i = 1 := by omega
      subst h1
      rw [List.getElem_append_right (Nat.le_of_eq hl1)] at hb hc
      simp only [hl1, Nat.sub_self, List.getElem_cons_zero] at hb hc
      rw [hb, hc]; unfold DisjointInterval; decide
  obtain ⟨pQv, regs3, m3, hG3, hQv0, hQvAl, hQvN2, hm3⟩ := pw_mheap_add_alloc (base :=
    0x40000#64) (sz := 32#64)
    (by fperm hm2) (by rw [hG2.1]; simp [hG1.1]; decide)
    (by unfold initPad heapBytes pageStride; decide) (by decide) hDj2 (by decide)
  rw [hAc32] at hm3
  have hDj3 : ∀ r ∈ regs3, DisjointInterval 0x50000#64 33500 r.base r.cap := fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hl1 : regs1.length = 1 := hG1.1; have hl2 : regs2.length = 2 := by rw [hG2.1]; simp [hl1]
    have hl3 : regs3.length = 3 := by rw [hG3.1]; simp [hl2]
    obtain ⟨_, hb, hc⟩ := hG3.2 i (by rw [← hG3.1]; exact hi) hi
    by_cases h2 : i < 2
    · rw [List.getElem_append_left (by omega)] at hb hc
      obtain ⟨_, hb2, hc2⟩ := hG2.2 i (by rw [← hG2.1]; omega) (by omega)
      by_cases h0 : i = 0
      · subst h0; rw [List.getElem_append_left (by omega)] at hb2 hc2
        obtain ⟨_, hb0, hc0⟩ := hG1.2 0 (by simp) (by omega)
        rw [hb, hc, hb2, hc2, hb0, hc0]; unfold DisjointInterval; decide
      · have h1 : i = 1 := by omega
        subst h1
        rw [List.getElem_append_right (Nat.le_of_eq hl1)] at hb2 hc2
        simp only [hl1, Nat.sub_self, List.getElem_cons_zero] at hb2 hc2
        rw [hb, hc, hb2, hc2]; unfold DisjointInterval; decide
    · have h2e : i = 2 := by omega
      subst h2e
      rw [List.getElem_append_right (Nat.le_of_eq hl2)] at hb hc
      simp only [hl2, Nat.sub_self, List.getElem_cons_zero] at hb hc
      rw [hb, hc]; unfold DisjointInterval; decide
  obtain ⟨pCi, regs4, m4, _, hCi0, hCiAl, hCiN3, hm4⟩ := pw_mheap_add_alloc (base :=
    0x50000#64) (sz := 32#64)
    (by fperm hm3) (by rw [hG3.1]; simp [hG2.1, hG1.1]; decide)
    (by unfold initPad heapBytes pageStride; decide) (by decide) hDj3 (by decide)
  rw [hAc32] at hm4
  have hCvNeS : pCv ≠ pSort := fun h => by subst h; simp [AllocMap.insert] at hCvN1
  have hQvNeCv : pQv ≠ pCv := fun h => by subst h; simp [AllocMap.insert] at hQvN2
  have hQvNeS : pQv ≠ pSort := fun h => by subst h; simp [AllocMap.insert, Ne.symm hCvNeS] at hQvN2
  have hCiNeQv : pCi ≠ pQv := fun h => by subst h; simp [AllocMap.insert] at hCiN3
  have hCiNeCv : pCi ≠ pCv := fun h => by subst h; simp [AllocMap.insert, Ne.symm hQvNeCv] at hCiN3
  have hCiNeS : pCi ≠ pSort :=
    fun h => by subst h; simp [AllocMap.insert, Ne.symm hQvNeS, Ne.symm hCvNeS] at hCiN3
  have ⟨hSNs, hSNe1⟩ := hAl16 hSAl; have ⟨hCvNs, hCvNe1⟩ := hAl16 hCvAl
  have ⟨hQvNs, hQvNe1⟩ := hAl16 hQvAl; have ⟨hCiNs, hCiNe1⟩ := hAl16 hCiAl
  obtain ⟨m4', _, _, _, hm4', _⟩ := sep_iff.mp (by
    dsimp only [Frame0, Rest0] at hm4; fperm hm4 :
      ((MultiHeapInv sfuWitRt regs4 _ ⋆ region pSort 32 ⋆ region pCv 32 ⋆ region pQv 32 ⋆
        region pCi 32 ⋆
        region 0x60000#64 1280 ⋆ lkRtMetaMem sfuWitRt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPers ⋆ cell64 sfuWitSt sfuWitRt ⋆
          cell64 (sfuWitSt + 8#64) 0#64 ⋆
        cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆ cs.mem sfuWitSt ⋆
        cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
        lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty) ⋆ _) m4)
  exact ⟨pSort, pCv, pQv, pCi, dyn.head, regs4, rm, dsRest, dsCapBytes, cs, R_pin, mPers, m4',
    hS0, hSAl, hSNs, hSNe1, hCv0, hCvAl, hCvNs, hCvNe1, hQv0, hQvAl, hQvNs, hQvNe1,
    hCi0, hCiAl, hCiNs, hCiNe1, hCvNeS, hQvNeCv, hQvNeS, hCiNeQv, hCiNeCv, hCiNeS,
    hdl, hdlc, hDelCap0, hDelStk0, hDsRestNil, hDsCap0, hLive0, hCsSafeAll, hCsBufNone, hPers, hm4'⟩

private theorem pw_build_hsub_base :
    ∃ (pSort pCv pQv pCi head : BitVec 64) (H_sub : LkHeapMap) (cs : SfTcCaches)
      (R_pin : BitVec 64 → Nat) (m10 : Mem 64),
      pSort ≠ 0#64 ∧ pSort.toNat % 16 = 0 ∧ isTaggedScalar pSort = false ∧ pSort ≠ 1#64 ∧
      pCv ≠ 0#64 ∧ pCv.toNat % 16 = 0 ∧ isTaggedScalar pCv = false ∧ pCv ≠ 1#64 ∧
      pQv ≠ 0#64 ∧ pQv.toNat % 16 = 0 ∧ isTaggedScalar pQv = false ∧ pQv ≠ 1#64 ∧
      pCi ≠ 0#64 ∧ pCi.toNat % 16 = 0 ∧ isTaggedScalar pCi = false ∧ pCi ≠ 1#64 ∧
      pCv ≠ pSort ∧ pQv ≠ pCv ∧ pQv ≠ pSort ∧ pCi ≠ pQv ∧ pCi ≠ pCv ∧ pCi ≠ pSort ∧
      H_sub = (((LkHeapMap.empty.insert pSort pwSortObj).insert pCv (pwCvObj pSort)).insert
        pQv (pwQvObj pCv)).insert pCi (pwCiObj pQv) ∧
      (∀ p, rcSupp (fun q => (rcUnit head q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull (fun _ => 0) (fun _ => 0) q) p → LkLiveObjAtH LkHeapMap.empty p) ∧
      (∀ Hx, SfMemSafeCachesWf Hx R_pin cs) ∧
      (∀ p, cs.bufLive p = none) ∧
      lkDecodeModel.den (H_sub, AllocMap.empty) pSort (.expr (.sort .zero)) ∧
      lkDecodeModel.denCinfo (H_sub, AllocMap.empty) pCi pwQuotCi ∧
      LkMpzAllocClosedOn H_sub
        (rcSupp (bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64)))) ∧
      (LkTwoZoneExtInv sfuWitRt H_sub LkPersistMap.empty AllocMap.empty ⋆
       region 0x60000#64 1280 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
       cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty) m10 := by
  obtain ⟨pSort, pCv, pQv, pCi, head, regs4, rm, dsRest, dsCapBytes, cs, R_pin, mPers, m4,
    hS0, hSAl, hSNs, hSNe1, hCv0, hCvAl, hCvNs, hCvNe1, hQv0, hQvAl, hQvNs, hQvNe1,
    hCi0, hCiAl, hCiNs, hCiNe1, hCvNeS, hQvNeCv, hQvNeS, hCiNeQv, hCiNeCv, hCiNeS,
    hdl, hdlc, hDelCap0, hDelStk0, hDsRestNil, hDsCap0, hLive0, hCsSafeAll, hCsBufNone, hPers,
      hm4⟩ :=
    pw_alloc_4regs
  let H_sub : LkHeapMap :=
    (((LkHeapMap.empty.insert pSort pwSortObj).insert pCv (pwCvObj pSort)).insert
      pQv (pwQvObj pCv)).insert pCi (pwCiObj pQv)
  have hH_ci : H_sub pCi = some (pwCiObj pQv) := lkHeapMap_insert_self _ _ _
  have hH_qv : H_sub pQv = some (pwQvObj pCv) := by
    dsimp only [H_sub]; rw [lkHeapMap_insert_ne _ hCiNeQv.symm]; exact lkHeapMap_insert_self _ _ _
  have hH_cv : H_sub pCv = some (pwCvObj pSort) := by
    dsimp only [H_sub]; rw [lkHeapMap_insert_ne _ hCiNeCv.symm, lkHeapMap_insert_ne _ hQvNeCv.symm]
    exact lkHeapMap_insert_self _ _ _
  have hH_s : H_sub pSort = some pwSortObj := by
    dsimp only [H_sub]
    rw [lkHeapMap_insert_ne _ hCiNeS.symm, lkHeapMap_insert_ne _ hQvNeS.symm,
      lkHeapMap_insert_ne _ hCvNeS.symm]
    exact lkHeapMap_insert_self _ _ _
  have hH_cases : ∀ q o, H_sub q = some o →
      (q = pCi ∧ o = pwCiObj pQv) ∨ (q = pQv ∧ o = pwQvObj pCv) ∨
      (q = pCv ∧ o = pwCvObj pSort) ∨ (q = pSort ∧ o = pwSortObj) := fun q o hq => by
    by_cases h1 : q = pCi
    · subst h1; rw [hH_ci] at hq; injection hq with e; exact Or.inl ⟨rfl, e.symm⟩
    · by_cases h2 : q = pQv
      · subst h2; rw [hH_qv] at hq; injection hq with e; exact Or.inr (Or.inl ⟨rfl, e.symm⟩)
      · by_cases h3 : q = pCv
        · subst h3; rw [hH_cv] at hq; injection hq with e
          exact Or.inr (Or.inr (Or.inl ⟨rfl, e.symm⟩))
        · by_cases h4 : q = pSort
          · subst h4; rw [hH_s] at hq; injection hq with e
            exact Or.inr (Or.inr (Or.inr ⟨rfl, e.symm⟩))
          · simp [H_sub, LkHeapMap.insert, LkHeapMap.empty, h1, h2, h3, h4] at hq
  have hsc8 : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 := by
    rw [scalarToBytes_length]; rfl
  obtain ⟨mOS, hOS0, hOSR⟩ := ctorObj_mem_bytes_w (p := pSort) (hdr := pwSortObj.hdr) (cap := 32)
    (objs := [1#64]) (sc := scalarToBytes i64 (LkExpr.sort .zero).data) (by simp [hsc8]) (by decide)
  obtain ⟨mOCv, hOCv0, hOCvR⟩ := ctorObj_mem_bytes_w (p := pCv) (hdr := (pwCvObj pSort).hdr) (cap :=
    32)
    (objs := [1#64, 1#64, pSort]) (sc := []) (by simp) (by decide)
  obtain ⟨mOQv, hOQv0, hOQvR⟩ := ctorObj_mem_bytes_w (p := pQv) (hdr := (pwQvObj pCv).hdr) (cap :=
    32)
    (objs := [pCv]) (sc := [0]) (by simp) (by decide)
  obtain ⟨mOCi, hOCi0, hOCiR⟩ := ctorObj_mem_bytes_w (p := pCi) (hdr := (pwCiObj pQv).hdr) (cap :=
    32)
    (objs := [pQv]) (sc := []) (by simp) (by decide)
  obtain ⟨m5, hm5⟩ := region_replace_w (by fperm hm4) mOS (hOS0 : pwSortObj.atPtr pSort mOS) hOSR
  obtain ⟨m6, hm6⟩ :=
    region_replace_w (by fperm hm5) mOCv (hOCv0 : (pwCvObj pSort).atPtr pCv mOCv) hOCvR
  obtain ⟨m7, hm7⟩ :=
    region_replace_w (by fperm hm6) mOQv (hOQv0 : (pwQvObj pCv).atPtr pQv mOQv) hOQvR
  obtain ⟨m8, hm8⟩ :=
    region_replace_w (by fperm hm7) mOCi (hOCi0 : (pwCiObj pQv).atPtr pCi mOCi) hOCiR
  have hNgM : lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ((bytes64 [1#64,
    0#64]).At (sfuWitSt + 24#64)) := by
    have h := array64_bytes (sfuWitSt + 24#64) [1#64, 0#64] (by simp)
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc] at h; unfold lkNameGenMem
    fperm h
  obtain ⟨m9, hm9⟩ := region_replace_w (by fperm hm8) _ hNgM ⟨_, by simp [bytes64_length], rfl⟩
  let rm1 : LkRtMeta := { rm with liveObjs := 4 }
  let live4 : AllocMap :=
    (((AllocMap.empty.insert pSort 32).insert pCv 32).insert pQv 32).insert pCi 32
  let F_rm : Mem 64 → Prop :=
    MultiHeapInv sfuWitRt regs4 live4 ⋆ pwSortObj.atPtr pSort ⋆ (pwCvObj pSort).atPtr pCv ⋆
    (pwQvObj pCv).atPtr pQv ⋆ (pwCiObj pQv).atPtr pCi ⋆ region 0x60000#64 1280 ⋆
    lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPers ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
    cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty
  have hm10Ex : ∃ m10, (lkRtMetaMem sfuWitRt rm1 ⋆ F_rm) m10 := by
    have hm9' : (cell64 (sfuWitRt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
        (cell64 (sfuWitRt + 1552#64) rm.delStack ⋆
         cell64 (sfuWitRt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
         cell64 (sfuWitRt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
         cell64 (sfuWitRt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
         cell64 (sfuWitRt + 1592#64) (BitVec.ofNat 64 rm.oomDrops) ⋆ F_rm)) m9 := by
      unfold lkRtMetaMem at hm9; dsimp only [F_rm, live4]; fperm hm9
    exact ⟨storeMem m9 i64 (sfuWitRt + 1576#64) (BitVec.ofNat 64 4),
      by unfold lkRtMetaMem; dsimp only [rm1]; fperm (store_cell64 (BitVec.ofNat 64 4) hm9').2⟩
  obtain ⟨m10, hm10⟩ := hm10Ex
  have hDelEq : lkDelStackMem rm [] dsRest dsCapBytes = lkDelStackMem rm1 [] dsRest dsCapBytes := by
    unfold lkDelStackMem; simp [rm1, hDelCap0]
  have hEnvLift : lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty =
      lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty := by
    funext mx; apply propext
    have go : ∀ {Ha Hb : LkHeapMap} {Ra Rb : BitVec 64 → Nat},
        lkEnvLiveMemVerCov Ha Ra sfuWitEnvP 0#64 lkEnvEmpty mx →
        lkEnvLiveMemVerCov Hb Rb sfuWitEnvP 0#64 lkEnvEmpty mx := by
      intro Ha Hb Ra Rb ⟨⟨h0, es, cap, len, tomb, ver, upGen, qi, tl, slots, h1, h2, h3, h4, h5, h6,
        h7⟩, h8, h9⟩
      refine ⟨⟨h0, es, cap, len, tomb, ver, upGen, qi, tl, slots, h1, h2, h3, h4, fun s hs hst =>
        ?_,
        fun nm ci hfind => by simp [lkEnvEmpty, LkEnv.find?] at hfind, h7⟩, h8, h9⟩
      obtain ⟨_, _, _, _, _, _, _, _, hfind⟩ := h5 s hs hst
      simp [lkEnvEmpty, LkEnv.find?] at hfind
    exact ⟨go, go⟩
  have hTZ : (LkTwoZoneExtInv sfuWitRt H_sub LkPersistMap.empty AllocMap.empty ⋆
      region 0x60000#64 1280 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
      cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty) m10 := by
    dsimp only [F_rm] at hm10
    rw [hDelEq, hEnvLift] at hm10
    have hCore : ∀ mC, (MultiHeapInv sfuWitRt regs4 live4 ⋆ lkRtMetaMem sfuWitRt rm1 ⋆
        lkDelStackMem rm1 [] dsRest dsCapBytes ⋆ pwSortObj.atPtr pSort ⋆ (pwCvObj pSort).atPtr pCv ⋆
        (pwQvObj pCv).atPtr pQv ⋆ (pwCiObj pQv).atPtr pCi ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
          Eq mPers) mC →
        LkTwoZoneExtInv sfuWitRt H_sub LkPersistMap.empty AllocMap.empty mC := fun mC hmC => by
      obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by fperm hmC : (_ ⋆ Eq mPers) mC); subst hB
      refine ⟨fun _ =>
        Or.inr rfl, sep_iff.mpr ⟨mA, mPers, hu, hd, ⟨regs4, live4, rm1, [pCi, pQv, pCv, pSort],
        dsRest, dsCapBytes,
        by simp [hCiNeQv, hCiNeCv, hCiNeS, hQvNeCv, hQvNeS, hCvNeS], List.nodup_nil,
        fun _ => Or.inr rfl,
        fun q => ⟨fun ⟨o, ho⟩ => by rcases hH_cases q o ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl,
          _⟩ | ⟨rfl, _⟩ <;> simp,
          fun hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl
                       · exact ⟨_, hH_ci⟩
                       · exact ⟨_, hH_qv⟩
                       · exact ⟨_, hH_cv⟩
                       · exact ⟨_, hH_s⟩⟩,
        fun _ => by simp [LkHeapMap.empty], hdl, hdlc, Nat.zero_le _, rfl,
        fun _ => ⟨hDelStk0, hDsRestNil, hDsCap0⟩, fun h => absurd hDelCap0 (Nat.ne_of_gt h),
        fun _ _ h => by simp [AllocMap.empty] at h,
        fun q o hqo => by
          rcases hqo with hq | hq
          · rcases hH_cases q o hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hCi0, hCiNs,
                hCiAl, by simp [pwCiObj], by dsimp only [live4]; simp [AllocMap.insert, pwCiObj],
                ⟨by dsimp only [pwCiObj]; unfold lkMaxCtorTag; decide, by simp [pwCiObj],
                 by unfold lkMaxCtorNumObjs; simp,
                 by simp [pwCiObj], by simp [pwCiObj]⟩, fun _ _ h => by cases h⟩
            · exact ⟨hQv0, hQvNs, hQvAl, by simp [pwQvObj],
                by dsimp only [live4]; simp [AllocMap.insert, hCiNeQv.symm, pwQvObj],
                ⟨by dsimp only [pwQvObj]; unfold lkMaxCtorTag; decide, by simp [pwQvObj],
                 by unfold lkMaxCtorNumObjs; simp,
                 by simp [pwQvObj], by simp [pwQvObj]⟩, fun _ _ h => by cases h⟩
            · exact ⟨hCv0, hCvNs, hCvAl, by simp [pwCvObj],
                by dsimp only [live4]; simp [AllocMap.insert, hCiNeCv.symm, hQvNeCv.symm, pwCvObj],
                ⟨by dsimp only [pwCvObj]; unfold lkMaxCtorTag; decide, by simp [pwCvObj],
                 by unfold lkMaxCtorNumObjs; simp,
                 by simp [pwCvObj], by simp [pwCvObj]⟩, fun _ _ h => by cases h⟩
            · exact ⟨hS0, hSNs, hSAl, by simp [pwSortObj],
                by
                  dsimp only [live4]
                  simp [AllocMap.insert, hCiNeS.symm, hQvNeS.symm, hCvNeS.symm, pwSortObj],
                ⟨by dsimp only [pwSortObj]; unfold lkMaxCtorTag; decide, by simp [pwSortObj],
                 by unfold lkMaxCtorNumObjs; simp,
                 by simp [pwSortObj, hsc8], by simp [pwSortObj]⟩, fun _ _ h => by cases h⟩
          · simp [LkHeapMap.empty] at hq,
        fun q => ⟨fun ⟨c, hqc⟩ => by
            by_cases h1 : q = pCi; · subst h1; exact Or.inl (by simp)
            · by_cases h2 : q = pQv; · subst h2; exact Or.inl (by simp)
              · by_cases h3 : q = pCv; · subst h3; exact Or.inl (by simp)
                · by_cases h4 : q = pSort; · subst h4; exact Or.inl (by simp)
                  · dsimp only [live4] at hqc
                    simp [AllocMap.insert, AllocMap.empty, h1, h2, h3, h4] at hqc,
          fun hq => by
            rcases hq with hm | hm | ⟨hp, _⟩ | ⟨_, hc⟩ | ⟨_, _, _, hq', hmp⟩
            · simp at hm; rcases hm with rfl | rfl | rfl | rfl
              · exact ⟨32, by dsimp only [live4]; simp [AllocMap.insert]⟩
              · exact ⟨32, by dsimp only [live4]; simp [AllocMap.insert, hCiNeQv.symm]⟩
              · exact ⟨32, by dsimp only [live4]; simp [AllocMap.insert, hCiNeCv.symm,
                  hQvNeCv.symm]⟩
              · exact ⟨32, by dsimp only [live4]; simp [AllocMap.insert, hCiNeS.symm, hQvNeS.symm,
                  hCvNeS.symm]⟩
            · cases hm
            · exact absurd hDelCap0 (Nat.ne_of_gt hp)
            · simp [AllocMap.empty] at hc
            · rcases hq' with h1 | h1
              · rcases hH_cases _ _ h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hmp
              · simp [LkHeapMap.empty] at h1⟩,
        by simp only [lkHeapObjsMem, hH_ci, hH_qv, hH_cv, hH_s, sep_emp] at hA ⊢; fperm hA⟩, hPers⟩⟩
    have h1 := sep_mono hCore (by fperm hm10 : ((MultiHeapInv sfuWitRt regs4 live4 ⋆
        lkRtMetaMem sfuWitRt rm1 ⋆ lkDelStackMem rm1 [] dsRest dsCapBytes ⋆
        pwSortObj.atPtr pSort ⋆ (pwCvObj pSort).atPtr pCv ⋆ (pwQvObj pCv).atPtr pQv ⋆
        (pwCiObj pQv).atPtr pCi ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mPers) ⋆
        (region 0x60000#64 1280 ⋆ cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
         cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
         cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
         lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty)) m10)
    fperm h1
  have hSortD : lkDecodeModel.den (H_sub, AllocMap.empty) pSort (.expr (.sort .zero)) :=
    ⟨hS0, 1#64, ⟨hS0, hSNs, Or.inl ⟨pwSortObj, hH_s, rfl, rfl, rfl⟩⟩, rfl,
      by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩
  have hCiD : lkDecodeModel.denCinfo (H_sub, AllocMap.empty) pCi pwQuotCi :=
    ⟨hCi0, pQv, ⟨hCi0, hCiNs, Or.inl ⟨pwCiObj pQv, hH_ci, rfl, rfl, rfl⟩⟩,
      pCv, ⟨hQv0, hQvNs, Or.inl ⟨pwQvObj pCv, hH_qv, rfl, rfl, rfl⟩⟩,
      1#64, 1#64, pSort, ⟨hCv0, hCvNs, Or.inl ⟨pwCvObj pSort, hH_cv, rfl, rfl, rfl⟩⟩,
      rfl, rfl, hSortD.2⟩
  have hMpzCl : LkMpzAllocClosedOn H_sub
      (rcSupp (bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64)))) := by
    let S_ok : BitVec 64 → Prop := fun q => q = pCi ∨ q = pQv ∨ q = pCv ∨ q = pSort
    have hRci : HeapReach H_sub
        (rcSupp (bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64)))) pCi :=
      TwoZoneReach.root (by dsimp only [rcSupp, bagAdd, bagSingle]; simp; omega)
    have hRqv : HeapReach H_sub
        (rcSupp (bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64)))) pQv :=
      TwoZoneReach.step hRci (Or.inl ⟨4, [pQv], [], ⟨hCi0, hCiNs, Or.inl ⟨_, hH_ci, rfl, rfl,
        rfl⟩⟩, by simp⟩)
    have hRcv : HeapReach H_sub
        (rcSupp (bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64)))) pCv :=
      TwoZoneReach.step hRqv (Or.inl ⟨0, [pCv], [0], ⟨hQv0, hQvNs, Or.inl ⟨_, hH_qv, rfl, rfl,
        rfl⟩⟩, by simp⟩)
    have hRs : HeapReach H_sub
        (rcSupp (bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64)))) pSort :=
      TwoZoneReach.root (by dsimp only [rcSupp, bagAdd, bagSingle]; simp; omega)
    refine ⟨S_ok, fun p hp => ?_, fun p hp => ?_, fun q hq => ?_⟩
    · rcases hp with rfl | rfl | rfl | rfl
      · exact hRci
      · exact hRqv
      · exact hRcv
      · exact hRs
    · rcases hp with rfl | rfl | rfl | rfl
      · refine ⟨pwCiObj pQv, hH_ci, (fun _ _ _ _ _ h => by cases h), fun q hq => ?_⟩
        rcases hq with ⟨_, os, _, ⟨_, _, ⟨o, ho, _, _, hpy⟩ | ⟨_, hP, _⟩⟩, hmem⟩ |
          ⟨es, ⟨_, _, ⟨o, _, ho, _, hpy⟩ | ⟨_, _, _, hP, _⟩⟩, _⟩
        · rw [hH_ci] at ho; cases ho; simp [pwCiObj] at hpy; rcases hpy with ⟨rfl, _⟩
          simp at hmem; subst hmem; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · cases hP
        · rw [hH_ci] at ho; cases ho; simp [pwCiObj] at hpy
        · cases hP
      · refine ⟨pwQvObj pCv, hH_qv, (fun _ _ _ _ _ h => by cases h), fun q hq => ?_⟩
        rcases hq with ⟨_, os, _, ⟨_, _, ⟨o, ho, _, _, hpy⟩ | ⟨_, hP, _⟩⟩, hmem⟩ |
          ⟨es, ⟨_, _, ⟨o, _, ho, _, hpy⟩ | ⟨_, _, _, hP, _⟩⟩, _⟩
        · rw [hH_qv] at ho; cases ho; simp [pwQvObj] at hpy; rcases hpy with ⟨rfl, _⟩
          simp at hmem; subst hmem; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · cases hP
        · rw [hH_qv] at ho; cases ho; simp [pwQvObj] at hpy
        · cases hP
      · refine ⟨pwCvObj pSort, hH_cv, (fun _ _ _ _ _ h => by cases h), fun q hq => ?_⟩
        rcases hq with ⟨_, os, _, ⟨_, _, ⟨o, ho, _, _, hpy⟩ | ⟨_, hP, _⟩⟩, hmem⟩ |
          ⟨es, ⟨_, _, ⟨o, _, ho, _, hpy⟩ | ⟨_, _, _, hP, _⟩⟩, _⟩
        · rw [hH_cv] at ho; cases ho; simp [pwCvObj] at hpy; rcases hpy with ⟨rfl, _⟩
          simp at hmem; rcases hmem with rfl | rfl
          · exact Or.inr (Or.inl (by decide))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · cases hP
        · rw [hH_cv] at ho; cases ho; simp [pwCvObj] at hpy
        · cases hP
      · refine ⟨pwSortObj, hH_s, (fun _ _ _ _ _ h => by cases h), fun q hq => ?_⟩
        rcases hq with ⟨_, os, _, ⟨_, _, ⟨o, ho, _, _, hpy⟩ | ⟨_, hP, _⟩⟩, hmem⟩ |
          ⟨es, ⟨_, _, ⟨o, _, ho, _, hpy⟩ | ⟨_, _, _, hP, _⟩⟩, _⟩
        · rw [hH_s] at ho; cases ho; simp [pwSortObj] at hpy; rcases hpy with ⟨rfl, _⟩
          simp at hmem; subst hmem; exact Or.inr (Or.inl (by decide))
        · cases hP
        · rw [hH_s] at ho; cases ho; simp [pwSortObj] at hpy
        · cases hP
    · by_cases h1 : q = pSort
      · subst h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · by_cases h2 : q = pCi
        · subst h2; exact Or.inr (Or.inr (Or.inl rfl))
        · by_cases h3 : q = 1#64
          · subst h3; exact Or.inr (Or.inl (by decide))
          · dsimp only [rcSupp, bagAdd, bagSingle] at hq; simp [h1, h2, h3] at hq
  exact ⟨pSort, pCv, pQv, pCi, head, H_sub, cs, R_pin, m10,
    hS0, hSAl, hSNs, hSNe1, hCv0, hCvAl, hCvNs, hCvNe1, hQv0, hQvAl, hQvNs, hQvNe1,
    hCi0, hCiAl, hCiNs, hCiNe1, hCvNeS, hQvNeCv, hQvNeS, hCiNeQv, hCiNeCv, hCiNeS,
    rfl, hLive0, hCsSafeAll, hCsBufNone, hSortD, hCiD, hMpzCl, hTZ⟩

private theorem pw_build_state :
    ∃ (pSort pCi : BitVec 64) (H H_sub : LkHeapMap) (mLive mTc7 mCb : Mem 64) (mEnv mExt : Mem 64),
      let rest := bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64))
      let R_ext := bagAdd bagEmpty (bagAdd (fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc sfuWitEmptyCaches p +
        (fun _ => 0) p + rcUnit 1#64 p) rest)
      let plugExt :=
        SfV2AccelPlugExtInv witPlugRo [bvSolveVerifiedBin] sfuWitRt 0#64 sfuWitEnvP 0#64
        pwHooks pwAccelCb pwActx pwTcSt pwHkCfg pwMvTrig pwMctx pwNbTrig pwNbCtx pwPins 1#64 pwTbl
        pwSingH 1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort pwExecPtr (rcUnit 1#64)
        [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] rest AllocMap.empty emp 0#32
      let cfg7 : SfTcMemSafeCfg := sfV2AdMkCfg 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt pwTc pwHooks
        0#32 lkEnvEmpty (rcUnit 1#64) (by decide) (by decide) (by decide) (Or.inl rfl)
        (fun _ _ h => by simp [lkEnvEmpty, LkEnv.find?] at h)
      pSort ≠ 0#64 ∧ pCi ≠ 0#64 ∧ LiveExprIn H pSort (.sort .zero) ∧
      LiveExprIn H_sub pSort (.sort .zero) ∧
      RcReachMs (rcUnit 1#64) (rcUnit pSort) H pSort ∧
      RcReachMs (rcUnit 1#64) (rcUnit pSort) H_sub pSort ∧
      (SfV2AdPreInv 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt pwCtxRaw pwHooks 16#64 128#64
        0#32 0#32 lkEnvEmpty (rcUnit 1#64) AllocMap.empty plugExt H (rcUnit pSort)
        AllocMap.empty emp ⋆ cell (t := i32) pwOutErr 0#32) mLive ∧
      SfTcMemSafeInvAtMemReachCleanEx cfg7 AllocMap.empty plugExt H (rcUnit pSort)
        AllocMap.empty emp 0 128 mTc7 ∧
      (LkAlgHeapInvLe 0 H_sub (fun q => (0 + R_ext q) + rcFull (rcUnit 1#64) (rcUnit pSort) q) ∧
       LkHeapMpzBoundWfOnReach H_sub (rcSupp (fun q =>
         (0 + R_ext q) + rcFull (rcUnit 1#64) (rcUnit pSort) q)) ∧
       plugExt H_sub R_ext AllocMap.empty mExt ∧
       lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty mEnv ∧
       (LkTwoZoneExtInv sfuWitRt H_sub LkPersistMap.empty AllocMap.empty ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem pwWctx sfuWitEnvP 0#64 0#64 0#64 0#64 0#64 0#64 128#64
          0#32 0#32 1#32 1#32 sfuWitEnvP 0#64 ⋆ Eq mEnv ⋆ Eq mExt ⋆ emp) mCb) := by
  obtain ⟨pSort, pCv, pQv, pCi, head, H_sub, cs, R_pin, m10,
    hS0, hSAl, hSNs, hSNe1, hCv0, hCvAl, hCvNs, hCvNe1, hQv0, hQvAl, hQvNs, hQvNe1,
    hCi0, hCiAl, hCiNs, hCiNe1, hCvNeS, hQvNeCv, hQvNeS, hCiNeQv, hCiNeCv, hCiNeS,
    hHsubEq, hLive0, hCsSafeAll, hCsBufNone, hSortD, hCiD, hMpzCl, hTZ⟩ := pw_build_hsub_base
  have hH_ci : H_sub pCi = some (pwCiObj pQv) := by
    rw [hHsubEq]; exact lkHeapMap_insert_self _ _ _
  have hH_qv : H_sub pQv = some (pwQvObj pCv) := by
    rw [hHsubEq, lkHeapMap_insert_ne _ hCiNeQv.symm]; exact lkHeapMap_insert_self _ _ _
  have hH_cv : H_sub pCv = some (pwCvObj pSort) := by
    rw [hHsubEq, lkHeapMap_insert_ne _ hCiNeCv.symm, lkHeapMap_insert_ne _ hQvNeCv.symm]
    exact lkHeapMap_insert_self _ _ _
  have hH_s : H_sub pSort = some pwSortObj := by
    rw [hHsubEq, lkHeapMap_insert_ne _ hCiNeS.symm, lkHeapMap_insert_ne _ hQvNeS.symm,
      lkHeapMap_insert_ne _ hCvNeS.symm]
    exact lkHeapMap_insert_self _ _ _
  have hH_cases : ∀ q o, H_sub q = some o →
      (q = pCi ∧ o = pwCiObj pQv) ∨ (q = pQv ∧ o = pwQvObj pCv) ∨
      (q = pCv ∧ o = pwCvObj pSort) ∨ (q = pSort ∧ o = pwSortObj) := fun q o hq => by
    by_cases h1 : q = pCi
    · subst h1; rw [hH_ci] at hq; injection hq with e; exact Or.inl ⟨rfl, e.symm⟩
    · by_cases h2 : q = pQv
      · subst h2; rw [hH_qv] at hq; injection hq with e; exact Or.inr (Or.inl ⟨rfl, e.symm⟩)
      · by_cases h3 : q = pCv
        · subst h3; rw [hH_cv] at hq; injection hq with e
          exact Or.inr (Or.inr (Or.inl ⟨rfl, e.symm⟩))
        · by_cases h4 : q = pSort
          · subst h4; rw [hH_s] at hq; injection hq with e
            exact Or.inr (Or.inr (Or.inr ⟨rfl, e.symm⟩))
          · rw [hHsubEq] at hq; simp [LkHeapMap.insert, LkHeapMap.empty, h1, h2, h3, h4] at hq
  have hsc8 : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 := by
    rw [scalarToBytes_length]; rfl
  -- Split `region 0x60000 1280` into `704 + 40 + 4 + 4 + 96 + 120 + 312`
  have hs1 := FullWpBadHdr.sf_region_split (a := pwHooks) (n₁ := 704) (n₂ :=
    576) (by decide) (by fperm hTZ)
  have hs2 := FullWpBadHdr.sf_region_split (a := pwCtxRaw) (n₁ := 40) (n₂ :=
    536) (by decide) (by fperm hs1)
  have hs3 := FullWpBadHdr.sf_region_split (a := pwOutErr) (n₁ := 4) (n₂ :=
    532) (by decide) (by fperm hs2)
  have hs4 := FullWpBadHdr.sf_region_split (a := pwOutErr + 4#64) (n₁ := 4) (n₂ :=
    528) (by decide) (by fperm hs3)
  have hs5 := FullWpBadHdr.sf_region_split (a := pwWctx) (n₁ := 96) (n₂ :=
    432) (by decide) (by fperm hs4)
  have hs6 := FullWpBadHdr.sf_region_split (a := pwTc) (n₁ := 120) (n₂ :=
    312) (by decide) (by fperm hs5)
  obtain ⟨mExt, mCtxLive, mOutErr, mWctx, mTc7, hExtR, hPlugExt, hCtxR, hmCtxL, hOutR, hmOutE,
    hWctxR, hmWctx, hTc7R, hmTc7⟩ := pw_ext_block H_sub pSort pCi hS0 hCi0 hSortD hCiD hMpzCl
  obtain ⟨mK1, hmK1⟩ := region_replace_w (by fperm hs6) mExt (show Eq mExt mExt from rfl) hExtR
  obtain ⟨mK2, hmK2⟩ := region_replace_w (by fperm hmK1) mCtxLive hmCtxL hCtxR
  obtain ⟨mK3, hmK3⟩ := region_replace_w (by fperm hmK2) mOutErr hmOutE hOutR
  obtain ⟨mK4, hmK4⟩ := region_replace_w (by fperm hmK3) mWctx hmWctx hWctxR
  obtain ⟨mK5, hmK5⟩ := region_replace_w (by fperm hmK4) mTc7 hmTc7 hTc7R
  obtain ⟨mEnv, _, _, _, hmEnv, _⟩ := sep_iff.mp (by fperm hmK5 :
    (lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty ⋆ _) mK5)
  have hDrop : ∀ {P1 P2 : Mem 64 → Prop} {mx}, (P1 ⋆ P2) mx → ∃ m1, P1 m1 :=
    fun h => let ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp h; ⟨m1, h1⟩
  obtain ⟨mLive, hmLive'⟩ := hDrop (by fperm hmK5 :
    ((LkTwoZoneExtInv sfuWitRt H_sub LkPersistMap.empty AllocMap.empty ⋆
      sfCtxMem pwCtxRaw sfuWitSt pwHooks 16#64 128#64 0#32 0#32 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
      cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty ⋆
      Eq mExt ⋆ cell (t := i32) pwOutErr 0#32) ⋆ _) mK5)
  obtain ⟨mTc7M, hmTc7M⟩ := hDrop (by fperm hmK5 :
    ((LkTwoZoneExtInv sfuWitRt H_sub LkPersistMap.empty AllocMap.empty ⋆
      lkTypeCheckerMem pwTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 128#64 0#32 0#32
        0#64 0#64 0#64 pwHooks 134217728#64 ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) 1#64 0#64 ⋆
      cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty ⋆ Eq mExt) ⋆ _) mK5)
  obtain ⟨mCbM, hmCbM⟩ := hDrop (by fperm hmK5 :
    ((LkTwoZoneExtInv sfuWitRt H_sub LkPersistMap.empty AllocMap.empty ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem pwWctx sfuWitEnvP 0#64 0#64 0#64 0#64 0#64 0#64 128#64
        0#32 0#32 1#32 1#32 sfuWitEnvP 0#64 ⋆
      lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty ⋆ Eq mExt) ⋆ _) mK5)
  obtain ⟨mEnvCb, mCbRest, huCb, hdCb, hmEnvCb, hmCbRest⟩ := sep_iff.mp (by fperm hmCbM :
    (lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty ⋆ _) mCbM)
  -- Core MR 128 invariants on `H_sub`!
  let rest := bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64))
  let R_ext := bagAdd bagEmpty (bagAdd (fun p =>
    rcUnit 1#64 p + sfTcCachesMapRc sfuWitEmptyCaches p +
    (fun _ => 0) p + rcUnit 1#64 p) rest)
  have hMap0 : ∀ p, sfTcCachesMapRc sfuWitEmptyCaches p = 0 := fun p => by
    simp [sfTcCachesMapRc, sfuWitEmptyCaches, UnivTcCicUnifiedWpWitness.sfuWitEmptyMap,
      UnivTcCicUnifiedWpBase.sfMapSlotRc]
  have hMapPin0 : ∀ p, p ∈ [pCi, pQv, pCv, pSort] → sfTcCachesMapRc cs p = 0 ∧ R_pin p = 0 := by
    intro p hp
    have h0 : ¬ rcSupp (fun q => (rcUnit head q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull (fun _ => 0) (fun _ => 0) q) p := fun hpos => by
      rcases hLive0 p hpos with h0 | hsc | ⟨_, ho⟩
      · simp at hp; rcases hp with rfl | rfl | rfl | rfl
        · exact hCi0 h0
        · exact hQv0 h0
        · exact hCv0 h0
        · exact hS0 h0
      · simp at hp; rcases hp with rfl | rfl | rfl | rfl
        · rw [hCiNs] at hsc; cases hsc
        · rw [hQvNs] at hsc; cases hsc
        · rw [hCvNs] at hsc; cases hsc
        · rw [hSNs] at hsc; cases hsc
      · simp [LkHeapMap.empty] at ho
    dsimp only [rcSupp] at h0; omega
  have hWf : LkHeapWf H_sub := fun q o hq => by
    rcases hH_cases q o hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hCi0, hCiNs⟩
    · exact ⟨hQv0, hQvNs⟩
    · exact ⟨hCv0, hCvNs⟩
    · exact ⟨hS0, hSNs⟩
  have hNd : LkHeapNoDanglingH H_sub := fun q o hq c hc => by
    rcases hH_cases q o hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [pwCiObj, LkObjPayload.children] at hc; subst hc; exact Or.inr (Or.inr ⟨_, hH_qv⟩)
    · simp [pwQvObj, LkObjPayload.children] at hc; subst hc; exact Or.inr (Or.inr ⟨_, hH_cv⟩)
    · simp [pwCvObj, LkObjPayload.children] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨_, hH_s⟩)
    · simp [pwSortObj, LkObjPayload.children] at hc; subst hc; exact Or.inr (Or.inl (by decide))
  have hMd : ∀ q e, LiveExprIn H_sub q e → lkMDataDepth e ≤ 0 ∧ LkExprEmptyMData e := by
    have hBad : ∀ {q tag objs sc}, LkTwoZoneCtor H_sub LkPersistMap.empty q tag objs sc →
        tag ≠ 0 → tag ≠ 3 → tag ≠ 4 → False := fun {q tag _ _} hc ht0 ht3 ht4 => by
      rcases hc with ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩
      · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ht4 (by simp [pwCiObj] at ht; omega)
        · exact ht0 (by simp [pwQvObj] at ht; omega)
        · exact ht0 (by simp [pwCvObj] at ht; omega)
        · exact ht3 (by simp [pwSortObj] at ht; omega)
      · simp [LkPersistMap.empty] at hp
    intro q e he; cases e with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => exact ⟨Nat.zero_le _, trivial⟩
    | app _ _ | mdata _ _ =>
        rcases he with ⟨_, _, hc, _⟩; exact False.elim (hBad hc (by decide) (by decide) (by decide))
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩
      exact False.elim (hBad hc (by decide) (by decide) (by decide))
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _⟩
      exact False.elim (hBad hc (by decide) (by decide) (by decide))
  have hMpz : LkHeapMpzWf H_sub := fun q o _ _ _ _ _ hq hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy
  have hMpzLe : LkHeapMpzBoundLe H_sub := fun q o _ _ _ _ _ hq hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy
  have hCsSz : ∀ q o, H_sub q = some o → LkObjCsSzWf o := fun q o hq => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [LkObjCsSzWf, pwCiObj, pwQvObj, pwCvObj, pwSortObj, hsc8]
  have hInDeg : lkInDeg H_sub [pCi, pQv, pCv, pSort] pCi = 0 ∧
      lkInDeg H_sub [pCi, pQv, pCv, pSort] pQv = 1 ∧
      lkInDeg H_sub [pCi, pQv, pCv, pSort] pCv = 1 ∧
      lkInDeg H_sub [pCi, pQv, pCv, pSort] pSort = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [lkInDeg, hH_ci, hH_qv, hH_cv, hH_s, pwCiObj, pwQvObj, pwCvObj, pwSortObj,
        LkObjPayload.children, List.count_cons, List.count_nil,
        beq_eq_false_iff_ne.mpr hCiNeQv.symm, beq_eq_false_iff_ne.mpr hCiNeCv.symm,
        beq_eq_false_iff_ne.mpr hCiNeS.symm, beq_eq_false_iff_ne.mpr hCiNe1.symm]; rfl
    · simp only [lkInDeg, hH_ci, hH_qv, hH_cv, hH_s, pwCiObj, pwQvObj, pwCvObj, pwSortObj,
        LkObjPayload.children, List.count_cons, List.count_nil, beq_self_eq_true,
        beq_eq_false_iff_ne.mpr hQvNeCv.symm, beq_eq_false_iff_ne.mpr hQvNeS.symm,
        beq_eq_false_iff_ne.mpr hQvNe1.symm]; rfl
    · simp only [lkInDeg, hH_ci, hH_qv, hH_cv, hH_s, pwCiObj, pwQvObj, pwCvObj, pwSortObj,
        LkObjPayload.children, List.count_cons, List.count_nil, beq_self_eq_true,
        beq_eq_false_iff_ne.mpr hQvNeCv, beq_eq_false_iff_ne.mpr hCvNeS.symm,
        beq_eq_false_iff_ne.mpr hCvNe1.symm]; rfl
    · simp only [lkInDeg, hH_ci, hH_qv, hH_cv, hH_s, pwCiObj, pwQvObj, pwCvObj, pwSortObj,
        LkObjPayload.children, List.count_cons, List.count_nil, beq_self_eq_true,
        beq_eq_false_iff_ne.mpr hQvNeS, beq_eq_false_iff_ne.mpr hCvNeS,
        beq_eq_false_iff_ne.mpr hSNe1.symm]; rfl
  have hRcGen : ∀ (Rloc : BitVec 64 → Nat), (∀ p ∈ [pCi, pQv, pCv, pSort], Rloc p = 0) →
      LkRcInv H_sub (fun p => (Rloc p + R_ext p) + rcFull (rcUnit 1#64) (rcUnit pSort) p) := by
    intro Rloc hRloc0
    refine ⟨[pCi, pQv, pCv, pSort], by simp [hCiNeQv, hCiNeCv, hCiNeS, hQvNeCv, hQvNeS, hCvNeS],
      fun q => ⟨fun ⟨o, ho⟩ => by rcases hH_cases q o ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl,
        _⟩ <;> simp,
        fun hq => by simp at hq; rcases hq with rfl | rfl | rfl | rfl
                     · exact ⟨_, hH_ci⟩
                     · exact ⟨_, hH_qv⟩
                     · exact ⟨_, hH_cv⟩
                     · exact ⟨_, hH_s⟩⟩,
      fun q o hqo => ?_⟩
    rcases hH_cases q o hqo with ⟨hq, ho⟩ | ⟨hq, ho⟩ | ⟨hq, ho⟩ | ⟨hq, ho⟩
    · rw [hq, ho]
      refine Or.inr ⟨?_, by simp [pwCiObj], by simp [pwCiObj]⟩
      dsimp only; rw [hInDeg.1, hRloc0 pCi (by simp)]
      dsimp only [R_ext, rest, bagAdd, bagEmpty, bagSingle, rcFull, rcUnit]
      rw [hMap0]; simp [pwCiObj, hCiNe1, hCiNeS]
    · rw [hq, ho]
      refine Or.inr ⟨?_, by simp [pwQvObj], by simp [pwQvObj]⟩
      dsimp only; rw [hInDeg.2.1, hRloc0 pQv (by simp)]
      dsimp only [R_ext, rest, bagAdd, bagEmpty, bagSingle, rcFull, rcUnit]
      rw [hMap0]; simp [pwQvObj, hQvNe1, hQvNeS, hCiNeQv.symm]
    · rw [hq, ho]
      refine Or.inr ⟨?_, by simp [pwCvObj], by simp [pwCvObj]⟩
      dsimp only; rw [hInDeg.2.2.1, hRloc0 pCv (by simp)]
      dsimp only [R_ext, rest, bagAdd, bagEmpty, bagSingle, rcFull, rcUnit]
      rw [hMap0]; simp [pwCvObj, hCvNe1, hCvNeS, hCiNeCv.symm]
    · rw [hq, ho]
      refine Or.inr ⟨?_, by simp [pwSortObj], by simp [pwSortObj]⟩
      dsimp only; rw [hInDeg.2.2.2, hRloc0 pSort (by simp)]
      dsimp only [R_ext, rest, bagAdd, bagEmpty, bagSingle, rcFull, rcUnit]
      rw [hMap0]; simp [pwSortObj, hSNe1, hCiNeS.symm]
  have hLiveGen : ∀ (Rloc : BitVec 64 → Nat),
      (∀ p, 0 < Rloc p → p = 1#64 ∨ LkLiveObjAtH LkHeapMap.empty p) →
      ∀ p, rcSupp (fun q => (Rloc q + R_ext q) + rcFull (rcUnit 1#64) (rcUnit pSort) q) p →
        LkLiveObjAtH H_sub p := fun Rloc hLoc p hp => by
    by_cases h1 : p = pSort; · subst h1; exact Or.inr (Or.inr ⟨_, hH_s⟩)
    by_cases h2 : p = pCi; · subst h2; exact Or.inr (Or.inr ⟨_, hH_ci⟩)
    by_cases h3 : p = 1#64; · subst h3; exact Or.inr (Or.inl (by decide))
    have hpos : 0 < Rloc p := by
      dsimp only [rcSupp, R_ext, rest, bagAdd, bagEmpty, bagSingle, rcFull, rcUnit] at hp
      rw [hMap0] at hp; simp [h1, h2, h3] at hp; omega
    rcases hLoc p hpos with rfl | hL
    · exact absurd rfl h3
    · rcases hL with h0 | hsc | ⟨_, ho⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hsc)
      · simp [LkHeapMap.empty] at ho
  let H := lkHeapMaskTwoZone H_sub
  have hSubSelf : LkHeapStrictSub H_sub H_sub (rcSupp (fun q =>
      ((rcUnit 1#64 q + sfTcCachesMapRc cs q + R_pin q + rcUnit 1#64 q) + R_ext q) +
      rcFull (rcUnit 1#64) (rcUnit pSort) q)) :=
    ⟨fun _ _ h => h,
     (fun q o _ _ _ _ _ hq hpy => by
       rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy),
     fun _ _ _ _ _ _ h => h,
     fun _ _ _ h => h⟩
  have hLiveSub : LiveExprIn H_sub pSort (.sort .zero) := hSortD.2
  have hLiveMask : LiveExprIn H pSort (.sort .zero) := liveExprIn_mask_iff.mpr hLiveSub
  have hReachMask : RcReachMs (rcUnit 1#64) (rcUnit pSort) H pSort :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcUnit]; simp)
  have hCsRloc0 : ∀ p ∈ [pCi, pQv, pCv, pSort],
      rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit 1#64 p = 0 := fun p hp => by
    have ⟨hm, hp'⟩ := hMapPin0 p hp
    have hpne1 : p ≠ 1#64 := by
      simp at hp; rcases hp with rfl | rfl | rfl | rfl
      · exact hCiNe1
      · exact hQvNe1
      · exact hCvNe1
      · exact hSNe1
    simp [rcUnit, hpne1, hm, hp']
  have hCsLive : ∀ p, 0 < rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit 1#64 p →
      p = 1#64 ∨ LkLiveObjAtH LkHeapMap.empty p := fun p hp => by
    by_cases h1 : p = 1#64; · exact Or.inl h1
    · right; exact hLive0 p (by dsimp only [rcSupp, rcUnit] at hp ⊢; simp [h1] at hp; omega)
  have hPreLive : (SfV2AdPreInv 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt pwCtxRaw pwHooks 16#64
    128#64
      0#32 0#32 lkEnvEmpty (rcUnit 1#64) AllocMap.empty
      (SfV2AccelPlugExtInv witPlugRo [bvSolveVerifiedBin] sfuWitRt 0#64 sfuWitEnvP 0#64 pwHooks
        pwAccelCb pwActx pwTcSt pwHkCfg pwMvTrig pwMctx pwNbTrig pwNbCtx pwPins 1#64 pwTbl pwSingH
        1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort pwExecPtr (rcUnit 1#64)
        [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] rest AllocMap.empty emp 0#32)
      H (rcUnit pSort) AllocMap.empty emp ⋆ cell (t := i32) pwOutErr 0#32) mLive := by
    obtain ⟨mL1, mL2, huL, hdL, hmL1, hmL2⟩ := sep_iff.mp (by fperm hmLive' :
      (_ ⋆ cell (t := i32) pwOutErr 0#32) mLive)
    refine sep_iff.mpr ⟨mL1, mL2, huL, hdL, ?_, hmL2⟩
    obtain ⟨mE, mR, huE, hdE, hE, hR⟩ := sep_iff.mp (by fperm hmL1 :
      (lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty ⋆ _) mL1)
    refine ⟨by decide, by decide, by decide, by decide, Or.inl rfl,
      (fun _ _ h => by simp [lkEnvEmpty, LkEnv.find?] at h),
      ∅, mExt, mE, H_sub, H_sub, cs, R_pin, R_ext, AllocMap.empty, 1#64, 0#64, .anonymous,
      rfl, emp_iff.mpr rfl, (fun _ _ h => by simp [AllocMap.empty] at h), lkExtFramed_empty (Eq ∅),
      hPlugExt, hE, (fun _ _ h => by simp [AllocMap.empty] at h),
      hSubSelf, (fun _ => Or.inl rfl), (fun _ => Or.inl rfl), (fun _ => Or.inl rfl), (fun _ =>
        Or.inr rfl),
      hWf, hNd, hMd, hMpz, hMpzLe, hCsSz, hRcGen _ hCsRloc0, hLiveGen _ hCsLive, hCsSafeAll H_sub,
      rfl, by decide, ?_⟩
    have h0 := sep_iff.mpr ⟨mE, mR, huE, hdE, rfl, hR⟩
    have hEqC : cs.bufLive = AllocMap.empty := funext hCsBufNone
    have hEqEmp : (Eq (∅ : Mem 64) : Mem 64 → Prop) = emp :=
      funext fun _ => propext ⟨fun h => emp_iff.mpr h.symm, fun h => (emp_iff.mp h).symm⟩
    rw [hEqC, hEqEmp]
    simp only [allocMapUnion_empty_right, sep_emp]; fperm h0
  let dyn0 : SfTcDyn := ⟨1#64, 0#64, 0#32, 1#64, 0#64, 100#64, 128#64, 0#32, 0#32, 0#64, 0#64, 0#64⟩
  have hInvTc7 : SfTcMemSafeInvAtMemReachCleanEx
      (sfV2AdMkCfg 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt pwTc pwHooks 0#32 lkEnvEmpty (rcUnit
        1#64)
        (by decide) (by decide) (by decide) (Or.inl rfl)
        (fun _ _ h => by simp [lkEnvEmpty, LkEnv.find?] at h))
      AllocMap.empty
      (SfV2AccelPlugExtInv witPlugRo [bvSolveVerifiedBin] sfuWitRt 0#64 sfuWitEnvP 0#64 pwHooks
        pwAccelCb pwActx pwTcSt pwHkCfg pwMvTrig pwMctx pwNbTrig pwNbCtx pwPins 1#64 pwTbl pwSingH
        1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort pwExecPtr (rcUnit 1#64)
        [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] rest AllocMap.empty emp 0#32)
      H (rcUnit pSort) AllocMap.empty emp 0 128 mTc7M := by
    obtain ⟨mE, mR, huE, hdE, hE, hR⟩ := sep_iff.mp (by fperm hmTc7M :
      (lkEnvLiveMemVerCov H_sub (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty ⋆ _) mTc7M)
    have hEqC : cs.bufLive = AllocMap.empty := funext hCsBufNone
    have hLocEq : ∀ q, msLocRc dyn0 cs R_pin 1#64 q =
        rcUnit 1#64 q + sfTcCachesMapRc cs q + R_pin q + rcUnit 1#64 q := fun q => by
      unfold msLocRc; rw [diagRc_zero dyn0 rfl rfl rfl]; dsimp only [dyn0]; omega
    refine ⟨H_sub, ⟨∅, mExt, mE, H_sub, dyn0, cs, R_pin, R_ext, AllocMap.empty, 1#64,
      0#64, .anonymous, [],
      emp_iff.mpr rfl, (fun _ _ h => by simp [AllocMap.empty] at h), lkExtFramed_empty (Eq ∅),
        hPlugExt, ⟨hE, trivial, trivial⟩,
      (fun _ _ h => by simp [AllocMap.empty] at h),
      (by simp only [hLocEq]; exact hSubSelf),
      (fun _ => Or.inl rfl), (fun _ => Or.inl rfl), (fun _ => Or.inl rfl), (fun _ => Or.inr rfl),
      hWf, hNd, hMd, hMpz, hMpzLe, hCsSz,
      (by simp only [hLocEq]; exact hRcGen _ hCsRloc0),
      (by simp only [hLocEq]; exact hLiveGen _ hCsLive),
      hCsSafeAll H_sub, Nat.le_refl _,
      (fun _ => ⟨rfl, rfl, rfl⟩), Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl,
      LiveLctxChainMemSafe.nil, Or.inr ⟨[], rfl, Or.inl rfl⟩, rfl, by decide, ?_⟩, rfl⟩
    have h0 := sep_iff.mpr ⟨mE, mR, huE, hdE, rfl, hR⟩
    have hEqEmp : (Eq (∅ : Mem 64) : Mem 64 → Prop) = emp :=
      funext fun _ => propext ⟨fun h => emp_iff.mpr h.symm, fun h => (emp_iff.mp h).symm⟩
    rw [hEqC, hEqEmp]
    simp only [allocMapUnion_empty_right, sep_emp]
    unfold msTcFixedMem sfV2AdMkCfg; dsimp only [dyn0]; fperm h0
  have hAlgCb : LkAlgHeapInvLe 0 H_sub (fun q =>
    (0 + R_ext q) + rcFull (rcUnit 1#64) (rcUnit pSort) q) :=
    ⟨hWf, hNd, hMd, hMpz, hMpzLe, hCsSz, hRcGen (fun _ => 0) (fun _ _ => rfl),
     hLiveGen (fun _ => 0) (fun _ h => by omega)⟩
  have hMpzCb : LkHeapMpzBoundWfOnReach H_sub
      (rcSupp (fun q => (0 + R_ext q) + rcFull (rcUnit 1#64) (rcUnit pSort) q)) :=
    ⟨hMpzLe, fun q o _ _ _ _ _ _ hq hpy => by
      rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy⟩
  have hmCbPack : (LkTwoZoneExtInv sfuWitRt H_sub LkPersistMap.empty AllocMap.empty ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem pwWctx sfuWitEnvP 0#64 0#64 0#64 0#64 0#64 0#64 128#64
        0#32 0#32 1#32 1#32 sfuWitEnvP 0#64 ⋆ Eq mEnvCb ⋆ Eq mExt ⋆ emp) mCbM := by
    have h0 := sep_iff.mpr ⟨mEnvCb, mCbRest, huCb, hdCb, rfl, hmCbRest⟩
    rw [sep_emp]; fperm h0
  exact ⟨pSort, pCi, H, H_sub, mLive, mTc7M, mCbM, mEnvCb, mExt, hS0, hCi0, hLiveMask, hLiveSub,
    hReachMask, TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcUnit]; simp),
    hPreLive, hInvTc7, ⟨hAlgCb, hMpzCb, hPlugExt, hmEnvCb, hmCbPack⟩⟩

private theorem pw_cbBaseΓ_has_29 :
    let Γ₀ := sfMpzBoundLeCompiledEnv witPlugPsiBase
    let sem := sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB Γ₀
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_pr := lkCpp0MkProdNatNatGenSpec S_ml lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec
    let S_ro := lkCpp0MkResOkPairGenSpec S_pr lkIncSpec lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    witPlugCbBaseΓ.Has "lk_ro_is_ptr" lkRoIsPtrSpec ∧
    witPlugCbBaseΓ.Has "lk_ro_obj_tag" lkRoObjTagSpec ∧
    witPlugCbBaseΓ.Has "lk_ro_ctor_get" lkRoCtorGetSpec ∧
    witPlugCbBaseΓ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec ∧
    witPlugCbBaseΓ.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec ∧
    witPlugCbBaseΓ.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec ∧
    witPlugCbBaseΓ.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec ∧
    witPlugCbBaseΓ.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec ∧
    witPlugCbBaseΓ.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec ∧
    witPlugCbBaseΓ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec ∧
    witPlugCbBaseΓ.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec ∧
    witPlugCbBaseΓ.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec ∧
    witPlugCbBaseΓ.Has "lk_env_const_proof_fastpath" S_fp ∧
    witPlugCbBaseΓ.Has "c0_mheap_malloc" c0MheapMallocSpec ∧
    witPlugCbBaseΓ.Has "c0_mheap_free" c0MheapFreeSpec ∧
    witPlugCbBaseΓ.Has "lk_tc_init" lkTcInitSpec ∧
    witPlugCbBaseΓ.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec ∧
    witPlugCbBaseΓ.Has "lk_tc_check" (fun xs m Q _ =>
      sem "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)) ∧
    witPlugCbBaseΓ.Has "lk_tc_is_def_eq" (fun xs m Q _ =>
      sem "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)) ∧
    witPlugCbBaseΓ.Has "lk_is_scalar" lkIsScalarSpec ∧
    witPlugCbBaseΓ.Has "lk_inc" lkIncSpec ∧
    witPlugCbBaseΓ.Has "lk_dec" lkDecExtCoreSpec ∧
    witPlugCbBaseΓ.Has "lk_nat_from_u64" lkNatFromU64Spec ∧
    witPlugCbBaseΓ.Has "lk_list_nil" lkSfListNilSpec ∧
    witPlugCbBaseΓ.Has "lk_expr_mk_app" lkExprMkAppExtSpec ∧
    witPlugCbBaseΓ.Has "lk_expr_mk_const" lkExprMkConstExtSpec ∧
    witPlugCbBaseΓ.Has "lk_cpp0_mk_nat_lit_expr" S_ml ∧
    witPlugCbBaseΓ.Has "lk_cpp0_mk_res_ok_pair_expr" S_ro ∧
    witPlugCbBaseΓ.Has "lk_cpp0_mk_prod_nat_nat_expr" S_pr := by
  have go : ∀ {as bs : List Ty} {nm : Sym} {S : Spec as bs} {Γ : Env},
      (witPlugAddSpec nm S Γ).Has nm S :=
    fun _ _ _ _ h => Or.inl ⟨rfl, rfl, rfl, h⟩
  have sk : ∀ {as bs as' bs' : List Ty} {nm nm' : Sym} {S : Spec as bs} {S' : Spec as' bs'} {Γ :
    Env},
      Γ.Has nm' S' → (witPlugAddSpec nm S Γ).Has nm' S' := fun h xs m Q X h' =>
        Or.inr (h xs m Q X h')
  unfold witPlugCbBaseΓ
  refine ⟨go, sk go, sk (sk go), sk (sk (sk go)), sk (sk (sk (sk go))), sk (sk (sk (sk (sk go)))),
    sk (sk (sk (sk (sk (sk go))))), sk (sk (sk (sk (sk (sk (sk go)))))),
    sk (sk (sk (sk (sk (sk (sk (sk go))))))), sk (sk (sk (sk (sk (sk (sk (sk (sk go)))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk go))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk go)))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk go))))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk go)))))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk go))))))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk go)))))))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk go))))))))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk go)))))))))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk go))))))))))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk go)))))))))))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
      go))))))))))))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
      go)))))))))))))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
      go))))))))))))))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
      go)))))))))))))))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
      go))))))))))))))))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
      (sk go)))))))))))))))))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
      (sk (sk go))))))))))))))))))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
      (sk (sk (sk go)))))))))))))))))))))))))),
    sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
      (sk (sk (sk (sk go)))))))))))))))))))))))))))⟩

/-! ## 3. Master `0`-Hypothesis (`isForall = false`) Milestone-2B Live Hit/Miss Witness -/

public section

/-- **Master `0`-Hypothesis (`isForall = false`, `<= std3`) Milestone-2B Capstone Witness:**
proves concrete finite-`Mem 64` habitability of LIVE hit/miss `lk_sf_v2_accel_cb` (**ZERO
`hCbMiss`**, **ZERO `sfMissCodeSpecEnv`**, REAL 32-function `sfV2AccelCbEnv` at `0x80000100#64`,
REAL `bvSolveVerifiedBin` + live-returning JIT executor at `0x800001B0#64`) simultaneously across:

1. **ALL `7` MR 128 TC entries** (`lk_tc_{check,ensure_sort,is_prop,is_def_eq,whnf,infer,
   ensure_sort_core}`) via `sfMpzBoundLe_budgetApi_7entries_v2Plug_live` (`hooks ≠ 0#64`).
2. **ALL `4` V2 TC adapters** (`lk_sf_v2_ad_{check,ensure_sort,is_prop,is_def_eq}`) via
   `lkSfV2Ad4_budgetApi_v2Plug_live` (`hooks ≠ 0#64`).
3. **Direct REAL compiled 32-fn `lk_sf_v2_accel_cb`** via `lkSfV2AccelCb_mr128_live_safe`
   over concrete inhabited `SfV2AccelPlugExtInv`. -/
theorem sfV2AccelTcPlug_zero_hyp_witness :
    let pwHooks : BitVec 64 := 0x60000#64
    let pwTcSt : BitVec 64 := 0x60030#64
    let pwHkCfg : BitVec 64 := 0x60108#64
    let pwMvTrig : BitVec 64 := 0x60128#64
    let pwMctx : BitVec 64 := 0x60158#64
    let pwNbTrig : BitVec 64 := 0x601C0#64
    let pwNbCtx : BitVec 64 := 0x601F8#64
    let pwActx : BitVec 64 := 0x60260#64
    let pwTbl : BitVec 64 := 0x60270#64
    let pwSingH : BitVec 64 := 0x60298#64
    let pwPins : BitVec 64 := 0x602A0#64
    let pwCtxRaw : BitVec 64 := 0x602C0#64
    let pwOutErr : BitVec 64 := 0x602E8#64
    let pwWctx : BitVec 64 := 0x602F0#64
    let pwTc : BitVec 64 := 0x60350#64
    let pwAccelCb : BitVec 64 := 0x80000100#64
    let pwExecPtr : BitVec 64 := 0x800001B0#64
    let sem := sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB (sfMpzBoundLeCompiledEnv witPlugPsi)
    let ΓAd := sfV2AdTcEnv witPlugRo witPlugPsi
      (sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB) (sfMpzBoundLeCompiledEnv witPlugPsi)
    let ΓCb := sfV2AccelCbEnv witPlugRo witPlugPsiBase witPlugCbBaseΓ
    4096 + tcMemSafeDagConst 0 * 129 * 1024 ≤ sfBudgetWitM0PlainMaxB ∧
    sfBudgetWitM0PlainMaxB ≤ 8 * 1024 * 1024 ∧
    ∃ (pSort pCi : BitVec 64) (H : LkHeapMap) (mLive mTc7 mCb : Mem 64),
      let rest := bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64))
      let plugExt :=
        SfV2AccelPlugExtInv witPlugRo [bvSolveVerifiedBin] sfuWitRt 0#64 sfuWitEnvP 0#64
        pwHooks pwAccelCb pwActx pwTcSt pwHkCfg pwMvTrig pwMctx pwNbTrig pwNbCtx pwPins 1#64 pwTbl
        pwSingH 1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort pwExecPtr (rcUnit 1#64)
        [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64] rest AllocMap.empty emp 0#32
      let cfg7 := sfV2AdMkCfg 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt pwTc pwHooks
        0#32 lkEnvEmpty (rcUnit 1#64) (by decide) (by decide) (by decide) (Or.inl rfl)
        (fun _ _ h => by simp [lkEnvEmpty, LkEnv.find?] at h)
      let inv7 := SfTcMemSafeInvAtMemReachCleanEx cfg7 AllocMap.empty plugExt
      let preLive := SfV2AdPreInv 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt pwCtxRaw pwHooks
        16#64 128#64 0#32 0#32 lkEnvEmpty (rcUnit 1#64) AllocMap.empty plugExt
      let R0 := rcUnit pSort
      pwHooks ≠ 0#64 ∧ pwAccelCb ≠ 0#64 ∧ pwExecPtr ≠ 0#64 ∧ pSort ≠ 0#64 ∧ pCi ≠ 0#64 ∧
      LiveExprIn H pSort (.sort .zero) ∧
      -- (1) ALL 7 MR 128 TC entries with LIVE hit/miss `witPlugPsi` (`hooks ≠ 0#64`, NO
      -- `hCbMiss`!):
      sem "lk_tc_check" [i64, i64, i64] [i64] (pwTc, pSort, 1#64, ()) mTc7
        (fun (r, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
          inv7 H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      sem "lk_tc_ensure_sort" [i64, i64, i64] [i64] (pwTc, pSort, 0#64, ()) mTc7
        (fun (r, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
          inv7 H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
      sem "lk_tc_is_prop" [i64, i64] [i32] (pwTc, pSort, ()) mTc7
        (fun (res, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
          inv7 H' R0 AllocMap.empty emp 0 128 m' ∧
          (res ≠ 2#32 → ∃ k' < 128, inv7 H' R0 AllocMap.empty emp 0 k' m')) (fun _ _ _ _ => False) ∧
      sem "lk_tc_is_def_eq" [i64, i64, i64] [i32] (pwTc, pSort, pSort, ()) mTc7
        (fun (_, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
          inv7 H' R0 AllocMap.empty emp 0 128 m') (fun _ _ _ _ => False) ∧
      sem "lk_tc_whnf" [i64, i64] [i64] (pwTc, pSort, ()) mTc7
        (fun (r, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
          inv7 H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      sem "lk_tc_infer" [i64, i64] [i64] (pwTc, pSort, ()) mTc7
        (fun (r, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
          inv7 H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ k' < 128, inv7 H' (rcAdd1 R0 r) AllocMap.empty emp 0 k' m' ∧
            ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      sem "lk_tc_ensure_sort_core" [i64, i64, i64] [i64] (pwTc, pSort, 0#64, ()) mTc7
        (fun (r, ()) m' => ∃ H', MsStep (rcUnit 1#64) R0 H H' ∧
          inv7 H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
      -- (2) ALL 4 V2 TC adapters with LIVE hit/miss `witPlugPsi` (`hooks ≠ 0#64`, NO `hCbMiss`!):
      ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (pwCtxRaw, sfuWitEnvP, 0#32, pSort, 1#64, pwOutErr, ()) mLive
        (fun (r, ()) m' => ∃ errOut H', MsStep (rcUnit 1#64) R0 H H' ∧
          (r ≠ 0#64 → ∃ rE : LkExpr, LiveExprIn H' r rE) ∧
          (preLive H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp ⋆
            cell (t := i32) pwOutErr errOut) m') (fun _ _ _ _ => False) ∧
      ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        (pwCtxRaw, sfuWitEnvP, 0#32, pSort, 0#64, pwOutErr, ()) mLive
        (fun (r, ()) m' => ∃ errOut H', MsStep (rcUnit 1#64) R0 H H' ∧
          (r ≠ 0#64 → ∃ uE : LkLevel, LiveExprIn H' r (.sort uE)) ∧
          (preLive H' (if r = 0#64 then R0 else rcAdd1 R0 r) AllocMap.empty emp ⋆
            cell (t := i32) pwOutErr errOut) m') (fun _ _ _ _ => False) ∧
      ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
        (pwCtxRaw, sfuWitEnvP, 0#32, pSort, pwOutErr, ()) mLive
        (fun (ret, ()) m' => (ret = 0#32 ∨ ret = 1#32) ∧ ∃ errOut H', MsStep (rcUnit 1#64) R0 H H' ∧
          (preLive H' R0 AllocMap.empty emp ⋆ cell (t := i32) pwOutErr errOut) m')
        (fun _ _ _ _ => False) ∧
      ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        (pwCtxRaw, sfuWitEnvP, 0#32, pSort, pSort, pwOutErr, ()) mLive
        (fun (ret, ()) m' => (ret = 0#32 ∨ ret = 1#32) ∧ ∃ errOut H', MsStep (rcUnit 1#64) R0 H H' ∧
          (preLive H' R0 AllocMap.empty emp ⋆ cell (t := i32) pwOutErr errOut) m')
        (fun _ _ _ _ => False) ∧
      -- (3) Direct live hit/miss execution of REAL 32-fn `lk_sf_v2_accel_cb`:
      ΓCb "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
        (sfuWitRt, pwWctx, pSort, pwActx, ()) mCb
        (fun (res, ()) m' => ∃ werr' H' R_ext' A_ext' mEnv' mExt',
          plugExt H' R_ext' A_ext' mExt' ∧
          lkEnvLiveMemVerCov H' (rcUnit 1#64) sfuWitEnvP 0#64 lkEnvEmpty mEnv' ∧
          (werr' ≠ 0#32 → res = 0#64) ∧
          (res ≠ 0#64 → ∃ outE, LiveExprIn H' res outE ∧ lkDataIsGround outE.data = true) ∧
          (LkTwoZoneExtInv sfuWitRt H' LkPersistMap.empty (allocMapUnion AllocMap.empty
            (allocMapUnion A_ext' AllocMap.empty)) ⋆
            TypeChecker.LiveAccelWp.lkWhnfCtxMem pwWctx sfuWitEnvP 0#64 0#64 0#64 0#64 0#64 0#64
              128#64
              werr' 0#32 1#32 1#32 sfuWitEnvP 0#64 ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ emp) m')
        (fun _ _ _ _ => False) := by
  have hApi := sfBudgetWitApi (stepCost := 1024) (minFloor := 4096)
    (maxB := sfBudgetWitM0PlainMaxB) (by decide)
  obtain ⟨pSort, pCi, H, H_sub, mLive, mTc7, mCb, mEnv, mExt, hS0, hCi0, hLiveS, hLiveSub,
    hReachS, hReachSub, hPreLive, hInv7, hAlgCb, hMpzCb, hPlugCb, hmEnvCb, hmCb⟩ := pw_build_state
  have hB128 : 4096 + tcMemSafeDagConst 0 * 129 * 1024 ≤ sfBudgetWitM0PlainMaxB := by decide
  obtain ⟨hIp, hTg, hGt, hGd, hEn, hNu, hSl, hSc, hRec, hNe, hS3, hPi, hFp, hMal, hFree, hInit,
    hTd, hChk, hDeq, hIsSc, hInc, hDec, hNat, hNil, hApp, hMc, hMkLit, hMkRes, hMkProd⟩ :=
    pw_cbBaseΓ_has_29
  have hCkM : SpecMono (fun xs m Q _ => sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB
      (sfMpzBoundLeCompiledEnv witPlugPsiBase) "lk_tc_check" [i64, i64, i64] [i64] xs m Q
      (fun _ _ _ _ => False)) :=
    pw_semStep_mono _ "lk_tc_check" (by decide) _ _ _
  have hDqM : SpecMono (fun xs m Q _ => sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB
      (sfMpzBoundLeCompiledEnv witPlugPsiBase) "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
      (fun _ _ _ _ => False)) :=
    pw_semStep_mono _ "lk_tc_is_def_eq" (by decide) _ _ _
  have h7 := sfMpzBoundLe_budgetApi_7entries_v2Plug_live hApi witPlugRo witPlugPsiBase witPlugPsi
    witPlugCbBaseΓ pw_cbBaseΓ_xfree pw_psiBase_mono (Env.le_refl _) (Env.le_refl _)
    (fun _ _ _ _ _ _ _ h => Or.inl h)
    hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd
    (sfV2AdMkCfg 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt pwTc pwHooks 0#32 lkEnvEmpty (rcUnit 1#64)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (fun _ _ h => by simp [lkEnvEmpty, LkEnv.find?] at h))
    AllocMap.empty (pAccelCb := pwAccelCb) (actx := pwActx) (tcSt := pwTcSt) (hkCfg := pwHkCfg)
    (mvTrig := pwMvTrig) (mctx := pwMctx) (nbTrig := pwNbTrig) (nbCtx := pwNbCtx) (pins := pwPins)
    (np := 1#64) (tbl := pwTbl) (singH := pwSingH) (rsl := 1#64) (ev := 1#64) (roH := 0#64)
    (pm := 0#64) (cw := 0#64) (csH := 0#64) (sbaH := pSort) (zbaH := pSort) (u64H := pSort)
    (pExec := pwExecPtr) (pes := [(1#64, pCi, 0#32, 0#32, 0#64)]) (mvM := witV2MvBlob)
    (shWords := [0#64]) (rest := bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64)))
    (rawOuter := AllocMap.empty) (F_outer := emp)
    (by decide) (fun _ _ _ _ h => Or.inr ⟨rfl, rfl, rfl, h⟩)
    (fun _ h => by cases h) (fun _ h => by cases h) pw_jitExec_ok (fl := 128) hB128 hB128
  have hAd4 := lkSfV2Ad4_budgetApi_v2Plug_live hApi witPlugRo witPlugPsiBase witPlugPsi
    witPlugCbBaseΓ pw_cbBaseΓ_xfree pw_psiBase_mono (Env.le_refl _) (Env.le_refl _)
    (fun _ _ _ _ _ _ _ h => Or.inl h)
    hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd
    (M := 0) (rt := sfuWitRt) (pool := 0#64) (envP := sfuWitEnvP) (envVer := 0#64)
    (stRaw := sfuWitSt) (ctxRaw := pwCtxRaw) (hooks := pwHooks) (mrd := 16#64) (fuel := 128#64)
    (pAccelCb := pwAccelCb) (actx := pwActx) (tcSt := pwTcSt) (hkCfg := pwHkCfg)
    (mvTrig := pwMvTrig) (mctx := pwMctx) (nbTrig := pwNbTrig) (nbCtx := pwNbCtx) (pins := pwPins)
    (np := 1#64) (tbl := pwTbl) (singH := pwSingH) (rsl := 1#64) (ev := 1#64) (roH := 0#64)
    (pm := 0#64) (cw := 0#64) (csH := 0#64) (sbaH := pSort) (zbaH := pSort) (u64H := pSort)
    (pExec := pwExecPtr) (le := 0#32) (pad := 0#32) (lkenv := lkEnvEmpty) (R_env := rcUnit 1#64)
    (pes := [(1#64, pCi, 0#32, 0#32, 0#64)]) (mvM := witV2MvBlob) (shWords := [0#64])
    (rest := bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64)))
    (rawBase := AllocMap.empty) (rawOuter := AllocMap.empty) (F_outer := emp)
    hB128 (by decide) (fun _ _ _ _ h => Or.inr ⟨rfl, rfl, rfl, h⟩)
    (fun _ h => by cases h) (fun _ h => by cases h) pw_jitExec_ok
    (fun _ _ h => by simp [AllocMap.empty] at h)
  have hLpNil : LiveLpsIn H 1#64 [] := rfl
  have hReachLp : HeapReach H (rcSupp (rcUnit 1#64)) 1#64 :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcUnit]; simp)
  have hOutNe : pwOutErr ≠ 0#64 := by decide
  have hmLiveI : (SfV2AdPreInv 0 sfuWitRt 0#64 sfuWitEnvP 0#64 sfuWitSt pwCtxRaw pwHooks 16#64
    128#64
      0#32 0#32 lkEnvEmpty (rcUnit 1#64) AllocMap.empty
      (SfV2AccelPlugExtInv witPlugRo [bvSolveVerifiedBin] sfuWitRt 0#64 sfuWitEnvP 0#64
        pwHooks pwAccelCb pwActx pwTcSt pwHkCfg pwMvTrig pwMctx pwNbTrig pwNbCtx pwPins 1#64 pwTbl
        pwSingH 1#64 1#64 0#64 0#64 0#64 0#64 pSort pSort pSort pwExecPtr (rcUnit 1#64)
        [(1#64, pCi, 0#32, 0#32, 0#64)] witV2MvBlob [0#64]
        (bagAdd (bagSingle pSort) (bagAdd (bagSingle pCi) (bagSingle 1#64))) AllocMap.empty emp
          0#32)
      H (rcUnit pSort) AllocMap.empty emp ⋆
      if pwOutErr = 0#64 then emp else cell (t := i32) pwOutErr 0#32) mLive := by
    rw [ite_eq_right hOutNe]; exact hPreLive
  refine ⟨hB128, by decide, pSort, pCi, H, mLive, mTc7, mCb,
    by decide, by decide, by decide, hS0, hCi0, hLiveS,
    h7.1 (Nat.le_refl _) hInv7 hLiveS hReachS hLpNil hReachLp
      (fun r H' m' hst hinv hr => ⟨H', hst, hinv, hr⟩),
    h7.2.1 (Nat.le_refl _) hInv7 hLiveS hReachS (Or.inl rfl) (Or.inl rfl)
      (fun r H' m' hst hinv hr => ⟨H', hst, hinv, hr⟩),
    h7.2.2.1 (Nat.le_refl _) hInv7 hLiveS hReachS
      (fun res H' m' hst hinv hk => ⟨H', hst, hinv, hk⟩),
    h7.2.2.2.1 (Nat.le_refl _) hInv7 hLiveS hReachS hLiveS hReachS
      (fun _ H' m' hst hinv => ⟨H', hst, hinv⟩),
    h7.2.2.2.2.1 (Nat.le_refl _) hInv7 hLiveS hReachS
      (fun r H' m' hst hinv hr => ⟨H', hst, hinv, hr⟩),
    h7.2.2.2.2.2.1 (Nat.le_refl _) hInv7 hLiveS hReachS
      (fun r H' m' hst hinv hr => ⟨H', hst, hinv, hr⟩),
    h7.2.2.2.2.2.2 (Nat.le_refl _) hInv7 hLiveS hReachS (Or.inl rfl) (Or.inl rfl)
      (fun r H' m' hst hinv hr => ⟨H', hst, hinv, hr⟩),
    hAd4.1 hmLiveI hLiveS hReachS hLpNil hReachLp
      (fun r errOut H' m' hst hr hm' => ⟨errOut, H', hst, hr,
        by rw [ite_eq_right (by decide : (393960#64 : BitVec 64) ≠ 0#64)] at hm'; exact hm'⟩),
    hAd4.2.1 hmLiveI hLiveS hReachS (Or.inl rfl) (Or.inl rfl)
      (fun r errOut H' m' hst hr hm' => ⟨errOut, H', hst, hr,
        by rw [ite_eq_right (by decide : (393960#64 : BitVec 64) ≠ 0#64)] at hm'; exact hm'⟩),
    hAd4.2.2.1 hmLiveI hLiveS hReachS
      (fun ret errOut H' m' hb hst hm' => ⟨hb, errOut, H', hst,
        by rw [ite_eq_right (by decide : (393960#64 : BitVec 64) ≠ 0#64)] at hm'; exact hm'⟩),
    hAd4.2.2.2 hmLiveI hLiveS hReachS hLiveS hReachS
      (fun ret errOut H' m' hb hst hm' => ⟨hb, errOut, H', hst,
        by rw [ite_eq_right (by decide : (393960#64 : BitVec 64) ≠ 0#64)] at hm'; exact hm'⟩),
    lkSfV2AccelCb_mr128_live_safe hApi witPlugRo witPlugPsiBase witPlugCbBaseΓ pw_cbBaseΓ_xfree
      pw_psiBase_mono (Env.le_refl _) (fun _ _ _ _ _ _ _ h => Or.inl h)
      hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM
      hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd
      hB128 (by decide) (by decide) hS0 (Or.inl rfl)
      (fun _ _ h => by simp [lkEnvEmpty, LkEnv.find?] at h)
      (fun _ h => by cases h) (fun _ h => by cases h) pw_jitExec_ok hPlugCb hmEnvCb
      (fun _ => Or.inl rfl) (fun _ => Or.inl rfl) (fun _ => Or.inl rfl)
      (fun _ _ h => by simp [allocMapUnion, AllocMap.empty] at h) hAlgCb hMpzCb hLiveSub
      (heapReach_mono_root (fun q hq => by simp only [rcSupp] at hq ⊢; omega) _ hReachSub)
      (by simp only [allocMapUnion_empty_right]; exact hmCb)
      fun res werr' H' R_ext' A_ext' mEnv' mExt' m' _ _ _ hPlug' hmEnv' _ _ _ hW' hRes' hm' =>
        ⟨werr', H', R_ext', A_ext', mEnv', mExt', hPlug', hmEnv', hW', hRes', hm'⟩⟩

end -- public section

-- Compile-time `isForall = false` (`0`-hypothesis!) verification on our Milestone-2B witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``sfV2AccelTcPlug_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#assert_std3 witPlugAddSpec
#assert_std3 witPlugRo
#assert_std3 witPlugExecSpec
#assert_std3 witPlugPsiBase
#assert_std3 witPlugCbBaseΓ
#assert_std3 witPlugPsi
#assert_std3 sfV2AccelTcPlug_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugWitness
