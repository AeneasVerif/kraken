/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapFinalTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Parametric Reachable-MPZ & 1-Leaf Convergence Adapter
(`SingleFile/UnivSafeSnapReachMpzTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) convergence adapter bridging
`UnivSafeSnapFinal*` and `UnivLeafUpdQuotSafeUpd` to any parametric reachable-preserving MPZ
invariant `invMs`:

1. **Reachable-Only MPZ Bound & Parametric `invMs` TC4 Bridge (`LkHeapMpzBoundReach`,
   `SfTcMemSafeInvPred`, `SfSnapTc4ReachMpzBridge`):**
   defines `LkHeapMpzBoundReach` (live-reachable `.mpz` `< lkMaxMpzLimbs` AND global
   `LkHeapMpzBoundLe`, with ZERO strict global `< lkMaxMpzLimbs` / `LkHeapMpzBoundWf`
   assumption!) and generalizes `SfSnapTc4RecBridge` to ANY `invMs : SfSnapTcCfg → Ix →
   SfTcMemSafeInvPred`, taking ONLY the `4` `sfCanonΓ2.Has` proofs plus the per-call
   `TcMemSafeLower` / `lkTcFullMemSafe_ind` entry/exit slot (with 1-line constructors
   `sfSnapTc4ReachMpzBridge_of_direct` and `sfSnapTc4ReachMpzBridge_of_recBridge`).
2. **Unconditional `hUpdSafe` Discharge (`SfAddDeclLeafQuotSlot`, `sfUpdQuotSlot_of_quot`,
   `sfReachMpzLeafSlot`, `sfReachMpzDeclSpec`):**
   permanently discharges BOTH `lk_expr_check_structural` (`lkExprCheckStructuralSafeSpec`) AND
   `lk_env_update_clean_single` (`lkEnvUpdateCleanSingleSafeSpec`, via
   `sfCanonΓL1_has_env_update_clean_single_safe` + `lkEnvUpdateCleanSingleSafeSpec_hUpdSafe`)
   with `@[expose]` definitional transparency, leaving ONLY the single `lk_env_add_quot` slot
   (`SfAddDeclLeafQuotSlot`).
3. **Parametric `invMs` + `quot`-Only Convergence Capstones:**
   lifts `sfTcCoreTotalSafe_of_tcTotalTerm_and_addInd`,
   `sfTcCoreTotalSafe_of_tcTotalTerm_and_glue`,
   `sfFinalMvCheckProofSpec_total_safe_of_tc_and_glue`,
   `sfFinalNbCheckProofSpec_total_safe_of_tc_and_glue`,
   `sfSafeSnap3Slots_of_lower_and_updQuot`, `sfSnapPlainStepSafeHyp_of_lower_and_updQuot`,
   `sfSnapModeVStepSafeHyp_of_lower_and_updQuot`, and
   `lk_sf_check_arena_native_modeV_hbody_safeFinal_withNb_and_kissat_domChecked` directly onto
   parametric `SfSnapTc4ReachMpzBridge invMs` + 1-leaf `SfAddDeclLeafQuotSlot`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapReachMpzTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsMpzBridgeGcdPow
open Core.Spec Core.Expr Core.ExprMap Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsDecl Env.ProofsEnvMut Env.QuotProofs
open Env.Std3CleanCacheC0 Env.Std3CleanCacheWp Env.AddDeclProofs
open Env.ProofsEnv hiding lkCinfoKindSpec_mono
open TypeChecker.AccelHook TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding SpecMono lkFieldGetSpec_mono lkListHeadSpec_mono lkCps lkCps_mono lkIncSpec_mono
open TypeChecker.LiveAccelWp TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq
open TypeChecker.EngineWpFullRec
open Accel.Qbe3WpKernelSound Accel.Hook.ProofGateSpec
open Kernel Wp Wp2 ByteSemBridge KissatWitness
open FullWpBadHdr FullWpCanon FullWpL1Env FullWpL1Env2 FullWpPlain FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivCanonAxiomsWpBase
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeBridgeWpBase
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll UnivPolicyEnforceWpArena
open UnivAddIndTotalSafeBase UnivAddIndTotalSafeWrap
open UnivTcWhnfDeepWpBase hiding LiveFootprint
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open UnivTcTotalTermBase UnivTcTotalTermEnv UnivTcTotalTermInvOps UnivTcTotalTermClose
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeEnv
open UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc UnivDeclStepTotalSafeAddDeclBase
open UnivDeclStepTotalSafeAddDeclHelpers UnivDeclStepTotalSafeAddDecl UnivDeclStepTotalSafeAll
open UnivAddDeclLeafTotalSafeStructBase UnivAddDeclLeafTotalSafeStruct
open UnivAddDeclLeafTotalSafeStructWitness
open UnivLeafUpdQuotSafeUpd
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve sfSafeTcInv_init
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates
open UnivModeVTotalSafeCb UnivModeVTotalSafeCoreVm UnivModeVTotalSafeAll
open UnivSafeAddIndGlueBase hiding sfSafeMvTcInv sfSafeMvTcInv_init
open UnivSafeAddIndGlueBaseWp UnivSafeAddIndGlueBuilders
open UnivSafeAddIndGlueInd UnivSafeAddIndGlueProofGate
open UnivSafeSnapPrepBase UnivSafeSnapPrepTop
open UnivSafeSnapTcTotalBase UnivSafeSnapTcTotalBridge UnivSafeSnapTcTotalTop
open UnivSafeSnapFinalBase UnivSafeSnapFinalTop
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSafeSnapReachMpzTop leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfNativeBinPlainΓ sfCanonΓ1bWithNb sfCanonΓ2WithNb
  sfCanonΓ3aPreWithNb sfCanonΓ3aWithNb sfCanonΓ3bPreWithNb sfCanonΓWithNb
  sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓSyncPlain lkEnvAddDeclExtSpec lkSfCheckDeclHooksSpec

private theorem heapReach_rcSupp_of_bag_rm {H : LkHeapMap} {B : Bag} {p : BitVec 64}
    (h : HeapReach H (fun q => 0 < B q) p) :
    HeapReach H (rcSupp B) p := h

private theorem rcReachMs_zero_of_bag_rm {H : LkHeapMap} {B : Bag} {p : BitVec 64}
    (h : HeapReach H (fun q => 0 < B q) p) :
    RcReachMs B (fun _ => 0) H p := by
  have hEq : rcSupp (rcFull B (fun _ => 0)) = fun q => 0 < B q := by
    funext q; simp [rcSupp, rcFull]
  simpa [RcReachMs, hEq] using h

public section

/-! ## 1. Reachable-Only MPZ Bound & Parametric `invMs` TC4 Bridge -/

/-- Reachable-only MPZ limb bound: every `.mpz` object reachable from `roots` has strictly fewer
than `lkMaxMpzLimbs` (`0x0FFFFFFF`) limbs, while every `.mpz` object in `H` globally satisfies
`LkHeapMpzBoundLe` (`≤ lkMaxMpzLimbs`, permitting `0x0FFFFFFF`-limb orphaned MPZs left on OOM
in `lk_del_push`!). -/
@[expose] def LkHeapMpzBoundReach (H : LkHeapMap) (roots : BitVec 64 → Prop) : Prop :=
  (∀ p o mpA mpS mpD limbs lcap,
    HeapReach H roots p → H p = some o → o.pay = .mpz mpA mpS mpD limbs lcap →
    limbs.length < lkMaxMpzLimbs) ∧
  LkHeapMpzBoundLe H

/-- Global strict `LkHeapMpzBoundWf` implies `LkHeapMpzBoundReach` for any root set. -/
theorem lkHeapMpzBoundReach_of_wf {H : LkHeapMap} {roots : BitVec 64 → Prop}
    (hwf : LkHeapMpzBoundWf H) : LkHeapMpzBoundReach H roots :=
  ⟨fun p o a s d ls c _ hp hpay => hwf p o a s d ls c hp hpay,
   fun p o a s d ls c hp hpay => Nat.le_of_lt (hwf p o a s d ls c hp hpay)⟩

/-- `LkHeapMpzBoundReach` is contravariant in the root set `roots`. -/
theorem lkHeapMpzBoundReach_mono_roots {H : LkHeapMap} {roots1 roots2 : BitVec 64 → Prop}
    (hsub : ∀ p, roots2 p → roots1 p) (h : LkHeapMpzBoundReach H roots1) :
    LkHeapMpzBoundReach H roots2 :=
  ⟨fun p o a s d ls c hr hp hpay =>
    h.1 p o a s d ls c (heapReach_mono_roots hsub hr) hp hpay, h.2⟩

/-- Exact predicate type of a parametric `invMs` accepted by `TcMemSafeLower` and
`lkTcFullMemSafe_ind`. -/
abbrev SfTcMemSafeInvPred : Type :=
  LkHeapMap → (BitVec 64 → Nat) → AllocMap → (Mem 64 → Prop) → Nat → Nat → Mem 64 → Prop

/-- Parametric `TcMemSafeLower` / `lkTcFullMemSafe_ind` → `SfTcCoreTotalSafe` `tc4` bridge
indexed by an arbitrary invariant family `invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred`
(with ZERO strict global `< lkMaxMpzLimbs` / `LkHeapMpzBoundWf` assumption!):
- instantiating `Ix := SfTcMemSafeCfg` and `invMs _ tcfg := ...` plugs in any reachable-only
  MPZ `TcMemSafeLower` directly without re-proving any lower-layer field;
- instantiating `Ix := Unit` and `invMs cfg _ := SfSnapTcInv cfg` recovers `SfSnapTc4RecBridge`
  via `sfSnapTc4ReachMpzBridge_of_recBridge`. -/
structure SfSnapTc4ReachMpzBridge
    {Ix : Type}
    (invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred)
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) (rt : BitVec 64) where
  Γext : Env
  hChkHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
    "lk_tc_check" (sfSnapTcRecSpec Γext lk_tc_check)
  hEsHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
    "lk_tc_ensure_sort" (sfSnapTcRecSpec Γext lk_tc_ensure_sort)
  hIpHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
    "lk_tc_is_prop" (sfSnapTcRecSpec Γext lk_tc_is_prop)
  hDeqHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
    "lk_tc_is_def_eq" (sfSnapTcRecSpec Γext lk_tc_is_def_eq)
  hEnter : ∀ (cfg : SfSnapTcCfg), cfg.rt = rt →
    ∀ (H : LkHeapMap) (k : Nat) (m : Mem 64),
      SfSnapTcInv cfg H (fun _ => 0) AllocMap.empty emp 0 k m →
      ∃ (ix : Ix) (M : Nat) (F_inv : Mem 64 → Prop),
        TcMemSafeLower (bagAdd cfg.envData.bag cfg.rest) rt 0#64 cfg.stRaw cfg.tcRaw M
          (invMs cfg ix) Γext ∧
        invMs cfg ix H (fun _ => 0) AllocMap.empty F_inv 0 k m ∧
        (∀ (H' : LkHeapMap) (R' : BitVec 64 → Nat) (m' : Mem 64),
          MsStep (bagAdd cfg.envData.bag cfg.rest) (fun _ => 0) H H' →
          (R' = (fun _ => 0) ∨ ∃ r, R' = rcAdd1 (fun _ => 0) r) →
          invMs cfg ix H' R' AllocMap.empty F_inv 0 k m' →
          SfSnapTcInv cfg H' R' AllocMap.empty emp 0 k m')

/-- Direct constructor for `SfSnapTc4ReachMpzBridge` (`Ix := Unit`) when a `SfSnapTcCfg`-indexed
invariant `invMs`, frame `F_inv`, bound `M`, lower-layer `TcMemSafeLower`, entry implication, and
exit implication are supplied separately. -/
@[expose] def sfSnapTc4ReachMpzBridge_of_direct
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (invMs : SfSnapTcCfg → SfTcMemSafeInvPred)
    (M : SfSnapTcCfg → Nat) (F_inv : SfSnapTcCfg → Mem 64 → Prop) (Γext : Env)
    (hChkHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_check" (sfSnapTcRecSpec Γext lk_tc_check))
    (hEsHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_ensure_sort" (sfSnapTcRecSpec Γext lk_tc_ensure_sort))
    (hIpHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_is_prop" (sfSnapTcRecSpec Γext lk_tc_is_prop))
    (hDeqHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_is_def_eq" (sfSnapTcRecSpec Γext lk_tc_is_def_eq))
    (hLower : ∀ cfg : SfSnapTcCfg, cfg.rt = rt →
      TcMemSafeLower (bagAdd cfg.envData.bag cfg.rest) rt 0#64 cfg.stRaw cfg.tcRaw (M cfg)
        (invMs cfg) Γext)
    (hEnter : ∀ (cfg : SfSnapTcCfg), cfg.rt = rt →
      ∀ (H : LkHeapMap) (k : Nat) (m : Mem 64),
        SfSnapTcInv cfg H (fun _ => 0) AllocMap.empty emp 0 k m →
        invMs cfg H (fun _ => 0) AllocMap.empty (F_inv cfg) 0 k m)
    (hExit : ∀ (cfg : SfSnapTcCfg), cfg.rt = rt →
      ∀ (H H' : LkHeapMap) (R' : BitVec 64 → Nat) (k : Nat) (m' : Mem 64),
        MsStep (bagAdd cfg.envData.bag cfg.rest) (fun _ => 0) H H' →
        (R' = (fun _ => 0) ∨ ∃ r, R' = rcAdd1 (fun _ => 0) r) →
        invMs cfg H' R' AllocMap.empty (F_inv cfg) 0 k m' →
        SfSnapTcInv cfg H' R' AllocMap.empty emp 0 k m') :
    SfSnapTc4ReachMpzBridge (fun cfg (_ : Unit) => invMs cfg)
      L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt where
  Γext := Γext
  hChkHas := hChkHas
  hEsHas := hEsHas
  hIpHas := hIpHas
  hDeqHas := hDeqHas
  hEnter := fun cfg hrt H k m hIn =>
    ⟨(), M cfg, F_inv cfg, hLower cfg hrt, hEnter cfg hrt H k m hIn,
     fun H' R' m' hStep hR hOut => hExit cfg hrt H H' R' k m' hStep hR hOut⟩

/-- 1-line backward-compatible lift of `SfSnapTc4RecBridge` (`invMs := SfSnapTcInv`) into
`SfSnapTc4ReachMpzBridge`. -/
@[expose] def sfSnapTc4ReachMpzBridge_of_recBridge
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt) :
    SfSnapTc4ReachMpzBridge (fun cfg (_ : Unit) => SfSnapTcInv cfg)
      L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt :=
  sfSnapTc4ReachMpzBridge_of_direct SfSnapTcInv (fun _ => 2 ^ 64) (fun _ => emp) tc4.Γext
    tc4.hChkHas tc4.hEsHas tc4.hIpHas tc4.hDeqHas tc4.hLower
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ h => h)

/-- Parametric `invMs` discharge of `SfTcCoreTotalSafe` from `SfSnapTc4ReachMpzBridge invMs`
(via `lkTcFullRec_{check,ensureSort,isProp,isDefEq}_totalMemSafe` / `lkTcFullMemSafe_ind`) plus
`addInd : SfAddIndSafeSlot`. -/
@[expose] def sfTcCoreTotalSafe_of_reachMpz_and_addInd
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addInd : SfAddIndSafeSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt) :
    SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt where
  S_tcCheck := sfSnapTcRecSpec tc4.Γext lk_tc_check
  S_tcEnsureSort := sfSnapTcRecSpec tc4.Γext lk_tc_ensure_sort
  S_tcIsProp := sfSnapTcRecSpec tc4.Γext lk_tc_is_prop
  S_tcIsDefEq := sfSnapTcRecSpec tc4.Γext lk_tc_is_def_eq
  S_envAddInd := addInd.S_envAddInd
  hChkM := sfSnapTcRecSpec_mono tc4.Γext lk_tc_check
  hEsM := sfSnapTcRecSpec_mono tc4.Γext lk_tc_ensure_sort
  hIpM := sfSnapTcRecSpec_mono tc4.Γext lk_tc_is_prop
  hDeqM := sfSnapTcRecSpec_mono tc4.Γext lk_tc_is_def_eq
  hAddIndM := addInd.hAddIndM
  hChkHas := tc4.hChkHas
  hEsHas := tc4.hEsHas
  hIpHas := tc4.hIpHas
  hDeqHas := tc4.hDeqHas
  hAddIndHas := addInd.hAddIndHas
  hChkSafe := fun {envRaw stRaw tcRaw mrd fuel e lps safety eV lpsV envData td st rest F m Q}
      hrtNe htcNe hEnv hTc hVer hE hLps hER hLR hm hQ => by
    obtain ⟨hEnter0, hKeepNone⟩ := sfSnapTcInv_enter hrtNe htcNe hEnv hTc hVer hm
    have hRawKeep : ∀ q sz cap,
        (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        lkDecodeModel.rawLive st q sz cap →
        (if lkDecodeTcCacheBufs td q = none then st.2 q else none) = some cap :=
      fun q sz cap hK hL => by rw [hKeepNone q hK]; exact hL.1
    obtain ⟨ix, M, F_inv, hLow, hEnter, hExit⟩ := tc4.hEnter _ rfl st.1 fuel.toNat m hEnter0
    exact lkTcFullRec_check_totalMemSafe hLow hEnter hE
      (rcReachMs_zero_of_bag_rm hER) hLps (heapReach_rcSupp_of_bag_rm hLR)
      fun r H' m' hStep hInv' hRes => by
        have hR : (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r) = (fun _ => 0) ∨
            ∃ p, (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r) =
              rcAdd1 (fun _ => 0) p := by
          by_cases hr : r = 0#64
          · left; simp [hr]
          · right; exact ⟨r, by simp [hr]⟩
        obtain ⟨lh, ln, lp, ds, er, lps', rd', mrd', fuel', err', pad', de1, de2, dnm,
          hooks', nms', st', ex', td', hH', hPres, hEnv', hTc', hm'⟩ :=
          sfSnapTcInv_exit_ptr hrtNe htcNe hEnv.1 hRawKeep hStep (hExit H' _ m' hStep hR hInv')
        exact hQ r lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms'
          st' ex' td' m' hPres hEnv' hTc' (fun ⟨_, hrNe⟩ => hH'.symm ▸ hRes hrNe) hm'
  hEsSafe := fun {envRaw stRaw tcRaw mrd fuel se oe safety seV oeV envData td st rest F m Q}
      hrtNe htcNe hEnv hTc hVer hSe hOe hSeR hOeR hm hQ => by
    obtain ⟨hEnter0, hKeepNone⟩ := sfSnapTcInv_enter hrtNe htcNe hEnv hTc hVer hm
    have hRawKeep : ∀ q sz cap,
        (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        lkDecodeModel.rawLive st q sz cap →
        (if lkDecodeTcCacheBufs td q = none then st.2 q else none) = some cap :=
      fun q sz cap hK hL => by rw [hKeepNone q hK]; exact hL.1
    obtain ⟨ix, M, F_inv, hLow, hEnter, hExit⟩ := tc4.hEnter _ rfl st.1 fuel.toNat m hEnter0
    exact lkTcFullRec_ensureSort_totalMemSafe hLow hEnter hSe
      (rcReachMs_zero_of_bag_rm hSeR) (liveExprIn_liveObjAtH hOe)
      (Or.inr (rcReachMs_zero_of_bag_rm hOeR))
      fun r H' m' hStep hInv' hRes => by
        have hR : (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r) = (fun _ => 0) ∨
            ∃ p, (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r) =
              rcAdd1 (fun _ => 0) p := by
          by_cases hr : r = 0#64
          · left; simp [hr]
          · right; exact ⟨r, by simp [hr]⟩
        obtain ⟨lh, ln, lp, ds, er, lps', rd', mrd', fuel', err', pad', de1, de2, dnm,
          hooks', nms', st', ex', td', hH', hPres, hEnv', hTc', hm'⟩ :=
          sfSnapTcInv_exit_ptr hrtNe htcNe hEnv.1 hRawKeep hStep (hExit H' _ m' hStep hR hInv')
        exact hQ r lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms'
          st' ex' td' m' hPres hEnv' hTc'
          (fun ⟨_, hrNe⟩ => let ⟨uE, huE⟩ := hRes hrNe; ⟨.sort uE, hH'.symm ▸ huE⟩) hm'
  hIpSafe := fun {envRaw stRaw tcRaw mrd fuel ty safety tyV envData td st rest F m Q}
      hrtNe htcNe hEnv hTc hVer hTy hTyR hm hQ => by
    obtain ⟨hEnter0, hKeepNone⟩ := sfSnapTcInv_enter hrtNe htcNe hEnv hTc hVer hm
    have hRawKeep : ∀ q sz cap,
        (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        lkDecodeModel.rawLive st q sz cap →
        (if lkDecodeTcCacheBufs td q = none then st.2 q else none) = some cap :=
      fun q sz cap hK hL => by rw [hKeepNone q hK]; exact hL.1
    obtain ⟨ix, M, F_inv, hLow, hEnter, hExit⟩ := tc4.hEnter _ rfl st.1 fuel.toNat m hEnter0
    exact lkTcFullRec_isProp_totalMemSafe hLow hEnter hTy (rcReachMs_zero_of_bag_rm hTyR)
      fun r H' m' hStep hInv' => by
        obtain ⟨lh, ln, lp, ds, er, lps', rd', mrd', fuel', err', pad', de1, de2, dnm,
          hooks', nms', st', ex', td', _, hPres, hEnv', hTc', hm'⟩ :=
          sfSnapTcInv_exit_i32 hrtNe htcNe hEnv.1 hRawKeep hStep
            (hExit H' (fun _ => 0) m' hStep (Or.inl rfl) hInv')
        exact hQ r lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms'
          st' ex' td' m' hPres hEnv' hTc' hm'
  hDeqSafe := fun {envRaw stRaw tcRaw mrd fuel t s safety tV sV envData td st rest F m Q}
      hrtNe htcNe hEnv hTc hVer hT hS hTR hSR hm hQ => by
    obtain ⟨hEnter0, hKeepNone⟩ := sfSnapTcInv_enter hrtNe htcNe hEnv hTc hVer hm
    have hRawKeep : ∀ q sz cap,
        (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        lkDecodeModel.rawLive st q sz cap →
        (if lkDecodeTcCacheBufs td q = none then st.2 q else none) = some cap :=
      fun q sz cap hK hL => by rw [hKeepNone q hK]; exact hL.1
    obtain ⟨ix, M, F_inv, hLow, hEnter, hExit⟩ := tc4.hEnter _ rfl st.1 fuel.toNat m hEnter0
    exact lkTcFullRec_isDefEq_totalMemSafe hLow hEnter hT
      (rcReachMs_zero_of_bag_rm hTR) hS (rcReachMs_zero_of_bag_rm hSR)
      fun r H' m' hStep hInv' => by
        obtain ⟨lh, ln, lp, ds, er, lps', rd', mrd', fuel', err', pad', de1, de2, dnm,
          hooks', nms', st', ex', td', _, hPres, hEnv', hTc', hm'⟩ :=
          sfSnapTcInv_exit_i32 hrtNe htcNe hEnv.1 hRawKeep hStep
            (hExit H' (fun _ => 0) m' hStep (Or.inl rfl) hInv')
        exact hQ r lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms'
          st' ex' td' m' hPres hEnv' hTc' hm'
  hAddIndSafe := fun hrt hctx hops hEnv hTc hDecl hR hm hQ =>
    addInd.hAddIndSafe hrt hctx hops hEnv hTc hDecl hR hm hQ

/-- Parametric `invMs` discharge of `SfTcCoreTotalSafe` from `SfSnapTc4ReachMpzBridge invMs`
and `SfFinalAddIndGlueSlot`. -/
@[expose] def sfTcCoreTotalSafe_of_reachMpz_and_glue
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt) :
    SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt :=
  sfTcCoreTotalSafe_of_reachMpz_and_addInd tc4 (sfAddIndSafeSlot_of_glue addIndGlue)

/-- Parametric `invMs` lift of `sfFinalMvCheckProofSpec_total_safe_of_tc_and_glue`: discharges
compiled `lk_sf_mode_v_check_proof` total safety from `SfSnapTc4ReachMpzBridge invMs` and
`SfFinalAddIndGlueSlot`. -/
theorem sfReachMpzMvCheckProofSpec_total_safe_of_tc_and_glue
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe
      (sfTcCoreTotalSafe_of_reachMpz_and_glue tc4 addIndGlue).S_tcIsDefEq rt)
    {S_eq : Spec [i64, i64, i64, i64] [i32]} (hEqM : ScSpecMono S_eq)
    (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    (hMkExp : (sfFinalMvCheckProofPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_sf_mk_expected_cs_type"
      (lkSfMkExpectedCsTypeSpec
        (lkSfMkCsApp3Spec lkIncSpec lkDecReachSpec lkCpp0MkNatLitExprReachSpec
          lkNatFromU64ReachSpec lkExprMkAppReachSpec)
        lkDecReachSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec))
    (hFp : (sfFinalMvCheckProofPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq))
    (hSync : (sfFinalMvCheckProofPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec))
    (hMal : (sfFinalMvCheckProofPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : (sfFinalMvCheckProofPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "c0_mheap_free" c0MheapFreeSpec)
    (hTcInit : (sfFinalMvCheckProofPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_tc_init" lkTcInitSpec)
    (hTcDest : (sfFinalMvCheckProofPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_tc_destroy" lkTcDestroyExtSpec)
    (hNil : (sfFinalMvCheckProofPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_list_nil" lkSfListNilSpec)
    (hChk : (sfFinalMvCheckProofPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_tc_check" (sfTcCoreTotalSafe_of_reachMpz_and_glue tc4 addIndGlue).S_tcCheck)
    (hDeq : (sfFinalMvCheckProofPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_tc_is_def_eq" (sfTcCoreTotalSafe_of_reachMpz_and_glue tc4 addIndGlue).S_tcIsDefEq)
    (hDec : (sfFinalMvCheckProofPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_dec" lkDecReachSpec)
    {wctx envP blk hkCfg trig roH pm cw cs pExec u8 u9 mrd fl u12 : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {k32 p32 : BitVec 32} {pN iN sL fu pf : BitVec 64} {mctx : BitVec 64}
    {cwE csE proofExpr : LkExpr} {progNat inBufNat : Nat}
    {envData : LkDecodeEnvData} {mvTc : LkDecodeTcStateData} {mvEnv : BitVec 64}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrtNe : rt ≠ 0#64) (hEnv : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData)
    (hMvTc : UnivSafeAddIndGlueBase.sfSafeMvTcInv st blk mvEnv mvTc)
    (hCw : cw ≠ 0#64 → LiveExprIn st.1 cw cwE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) cw)
    (hCs : cs ≠ 0#64 → LiveExprIn st.1 cs csE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) cs)
    (hProg : LiveNatIn st.1 pN progNat) (hIn : LiveNatIn st.1 iN inBufNat)
    (hPrf : LiveExprIn st.1 pf proofExpr)
    (hRPn : HeapReach st.1 (fun q => 0 < roots q) pN)
    (hRIn : HeapReach st.1 (fun q => 0 < roots q) iN)
    (hRPrf : HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q) pf)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd mvTc.bag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
             fuel0 0#32 uc pi cpi cenv cver ⋆
           envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆
           lkSfWpTriggerMem trig k32 p32 pN iN sL fu pf ⋆
           lkSfModeVCtxMem mctx blk hkCfg trig roH pm cw cs pExec u8 u9 mrd fl u12 ⋆ F) m)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' roots
        (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32 ∧
        lkDecodeModel.den st' pN (.nat progNat) ∧
        lkDecodeModel.den st' iN (.nat inBufNat)) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfWpTriggerMem trig k32 p32 pN iN sL fu pf ⋆
       lkSfModeVCtxMem mctx blk hkCfg trig roH pm cw cs pExec u8 u9 mrd fl u12 ⋆ F) m' →
      Q (prfOk, ()) m') :
    sfFinalMvCheckProofSpec L1Mod L2PlainMod semL2Plain ro (rt, wctx, mctx, ()) m Q X :=
  lk_sf_mode_v_check_proof_compiled_total_safe ro
    (sfFinalMvCheckProofPreEnv L1Mod L2PlainMod semL2Plain ro)
    (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
    (sfTcCoreTotalSafe_of_reachMpz_and_glue tc4 addIndGlue)
    hDeqPost hEqM hEqSafe hMkExp hFp hSync hMal hFree hTcInit hTcDest hNil hChk hDeq hDec
    hrtNe hEnv hMvTc hCw hCs hProg hIn hPrf hRPn hRIn hRPrf hm hQ

/-- Parametric `invMs` lift of `sfFinalNbCheckProofSpec_total_safe_of_tc_and_glue`: discharges
compiled `lk_sf_nb_check_proof` total safety from `SfSnapTc4ReachMpzBridge invMs` and
`SfFinalAddIndGlueSlot`. -/
theorem sfReachMpzNbCheckProofSpec_total_safe_of_tc_and_glue
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {bins : List VerifiedNativeBin} {ro : RoState} {rt : BitVec 64}
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe
      (sfTcCoreTotalSafe_of_reachMpz_and_glue tc4 addIndGlue).S_tcIsDefEq rt)
    {S_eq : Spec [i64, i64, i64, i64] [i32]} (hEqM : ScSpecMono S_eq)
    (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    (hMkExp : (sfFinalNbCheckProofPreEnv L1Mod L2PlainMod semL2Plain bins ro).Has
      "lk_sf_nb_mk_expected_type"
      (lkSfNbMkExpectedTypeSpec
        (lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec)
        (lkSfNbMkU64ExprSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkIncSpec
          lkExprMkAppReachSpec)
        lkIncSpec lkDecReachSpec lkExprMkAppReachSpec))
    (hFp : (sfFinalNbCheckProofPreEnv L1Mod L2PlainMod semL2Plain bins ro).Has
      "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq))
    (hSync : (sfFinalNbCheckProofPreEnv L1Mod L2PlainMod semL2Plain bins ro).Has
      "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec))
    (hMal : (sfFinalNbCheckProofPreEnv L1Mod L2PlainMod semL2Plain bins ro).Has
      "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : (sfFinalNbCheckProofPreEnv L1Mod L2PlainMod semL2Plain bins ro).Has
      "c0_mheap_free" c0MheapFreeSpec)
    (hTcInit : (sfFinalNbCheckProofPreEnv L1Mod L2PlainMod semL2Plain bins ro).Has
      "lk_tc_init" lkTcInitSpec)
    (hTcDest : (sfFinalNbCheckProofPreEnv L1Mod L2PlainMod semL2Plain bins ro).Has
      "lk_tc_destroy" lkTcDestroyExtSpec)
    (hNil : (sfFinalNbCheckProofPreEnv L1Mod L2PlainMod semL2Plain bins ro).Has
      "lk_list_nil" lkSfListNilSpec)
    (hChk : (sfFinalNbCheckProofPreEnv L1Mod L2PlainMod semL2Plain bins ro).Has
      "lk_tc_check" (sfTcCoreTotalSafe_of_reachMpz_and_glue tc4 addIndGlue).S_tcCheck)
    (hDeq : (sfFinalNbCheckProofPreEnv L1Mod L2PlainMod semL2Plain bins ro).Has
      "lk_tc_is_def_eq" (sfTcCoreTotalSafe_of_reachMpz_and_glue tc4 addIndGlue).S_tcIsDefEq)
    (hDec : (sfFinalNbCheckProofPreEnv L1Mod L2PlainMod semL2Plain bins ro).Has
      "lk_dec" lkDecReachSpec)
    {wctx cbCtx envP blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {idx : Nat} {shW : List (BitVec 64)} (hidx : idx < shW.length)
    {b0N b1N b0Sz b1Sz wc proofE t7 : BitVec 64}
    {shE sbaE zbaE proofExpr : LkExpr} {n0 n1 : Nat}
    {envData : LkDecodeEnvData} {mvTc : LkDecodeTcStateData} {mvEnv : BitVec 64}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrtNe : rt ≠ 0#64) (hEnv : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData)
    (hMvTc : UnivSafeAddIndGlueBase.sfSafeMvTcInv st blk mvEnv mvTc)
    (hSh : shW[idx]'hidx ≠ 0#64 → LiveExprIn st.1 (shW[idx]'hidx) shE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) (shW[idx]'hidx))
    (hSba : LiveExprIn st.1 sbaH sbaE)
    (hRSba : HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) sbaH)
    (hZba : LiveExprIn st.1 zbaH zbaE)
    (hRZba : HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) zbaH)
    (hB0 : LiveNatIn st.1 b0N n0) (hB1 : LiveNatIn st.1 b1N n1)
    (hPrf : LiveExprIn st.1 proofE proofExpr)
    (hRB0 : HeapReach st.1 (fun q => 0 < roots q) b0N)
    (hRB1 : HeapReach st.1 (fun q => 0 < roots q) b1N)
    (hRPrf : HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q) proofE)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd mvTc.bag roots)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
        fuel0 0#32 uc pi cpi cenv cver ⋆
      envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆
      lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
      array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, b0Sz, b1Sz, wc, proofE, t7] ⋆
      array64 singH shW ⋆ F) m)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' roots
        (fun q => q = blk ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32 ∧
        lkDecodeModel.den st' b0N (.nat n0) ∧
        lkDecodeModel.den st' b1N (.nat n1)) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
         fuel0 werr' uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
       array64 trBuf [BitVec.ofNat 64 idx, b0N, b1N, b0Sz, b1Sz, wc, proofE, t7] ⋆
       array64 singH shW ⋆ F) m' →
      Q (prfOk, ()) m') :
    sfFinalNbCheckProofSpec L1Mod L2PlainMod semL2Plain bins ro (rt, wctx, cbCtx, ()) m Q X :=
  lk_sf_nb_check_proof_compiled_total_safe ro
    (sfFinalNbCheckProofPreEnv L1Mod L2PlainMod semL2Plain bins ro)
    (lkSfNativeBinsCodeSpec ro bins)
    (sfTcCoreTotalSafe_of_reachMpz_and_glue tc4 addIndGlue)
    hDeqPost hEqM hEqSafe hMkExp hFp hSync hMal hFree hTcInit hTcDest hNil hChk hDeq hDec
    hidx hrtNe hEnv hMvTc hSh hSba hRSba hZba hRZba hB0 hB1 hPrf hRB0 hRB1 hRPrf hm hQ

/-! ## 2. Unconditional `hUpdSafe` Discharge (`SfAddDeclLeafQuotSlot`) -/

/-- Minimal 1-leaf `lk_env_add_quot` residual after BOTH `lk_expr_check_structural`
(`lkExprCheckStructuralSafeSpec`) AND `lk_env_update_clean_single`
(`lkEnvUpdateCleanSingleSafeSpec`) are unconditionally discharged from real compiled C0 inside
`sfCanonΓL1 lkSfRtLiveMod ro`! -/
structure SfAddDeclLeafQuotSlot (Γ1 : Env) (rt : BitVec 64) where
  S_quot    : Spec [i64, i64, i64] [i32]
  hQM       : SpecMono S_quot
  hQuotHas  : Γ1.Has "lk_env_add_quot" S_quot
  hQuotSafe : ∀ {pool envRaw : BitVec 64} {envData : LkDecodeEnvData}
      {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]},
    UnivDeclStepTotalSafeBase.sfSafeEnvInv st envRaw envData →
    (lkDecodeModel.inv rt st (bagAdd envData.bag rest) ⋆ envData.mem st envRaw ⋆ F) m →
    (∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envRaw envData' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag rest)) ⋆
       envData'.mem st' envRaw ⋆ F) m' → Q (rc, ()) m') →
    S_quot (rt, pool, envRaw, ()) m Q (fun _ _ _ _ => False)

/-- Transparent (`@[expose]`) discharge of `SfAddDeclLeafUpdQuotSlot` from `SfAddDeclLeafQuotSlot`
by plugging in compiled `lk_env_update_clean_single` (`lkEnvUpdateCleanSingleSafeSpec`,
`sfCanonΓL1_has_env_update_clean_single_safe`, `lkEnvUpdateCleanSingleSafeSpec_hUpdSafe`)! -/
@[expose] def sfUpdQuotSlot_of_quot (ro : RoState)
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) {rt : BitVec 64}
    (quot : SfAddDeclLeafQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt) :
    SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt where
  S_upd := lkEnvUpdateCleanSingleSafeSpec
  S_quot := quot.S_quot
  hUpdM := lkEnvUpdateCleanSingleSafeSpec_mono
  hQM := quot.hQM
  hUpdHas := sfCanonΓL1_has_env_update_clean_single_safe ro hndRt
  hQuotHas := quot.hQuotHas
  hUpdSafe := fun hEnv hCi hm hQ => lkEnvUpdateCleanSingleSafeSpec_hUpdSafe hEnv hCi hm hQ
  hQuotSafe := fun hEnv hm hQ => quot.hQuotSafe hEnv hm hQ

/-- Transparent (`@[expose]`) construction of `SfAddDeclLeafTotalSafe` with BOTH
`lkExprCheckStructuralSafeSpec` AND `lkEnvUpdateCleanSingleSafeSpec` unconditionally discharged,
leaving ONLY `quot : SfAddDeclLeafQuotSlot`! -/
@[expose] def sfReachMpzLeafSlot (ro : RoState)
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) {rt : BitVec 64}
    (quot : SfAddDeclLeafQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt) :
    SfAddDeclLeafTotalSafe (sfCanonΓL1 lkSfRtLiveMod ro) rt :=
  sfFinalLeafSlot ro hndRt (sfUpdQuotSlot_of_quot ro hndRt quot)

/-- Shorthand for the compiled `lk_sf_check_decl_hooks` spec with BOTH
`lkExprCheckStructuralSafeSpec` AND `lkEnvUpdateCleanSingleSafeSpec` permanently plugged in and
ONLY `quot.S_quot` parametric! -/
abbrev sfReachMpzDeclSpec (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (modeV : Bool) (ro : RoState) {rt : BitVec 64}
    (quot : SfAddDeclLeafQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    lkExprCheckStructuralSafeSpec lkEnvUpdateCleanSingleSafeSpec quot.S_quot

/-- Exact Mode-V split-body hook-step obligation on `sfReachMpzDeclSpec`, parameterized by BOTH
discharged oracles (`SfSnapPlainRunOracle` and `SfSnapModeVAccelOracle`). -/
abbrev SfReachMpzModeVHookHyp
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) (ra : SfSnapRoAddrs ro) {rt : BitVec 64}
    (quot : SfAddDeclLeafQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt) : Prop :=
  ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
      (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
    blk ≠ 0#64 → 1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
    SfModeVBlobSafeMeta mvM →
    SfSnapModeVAccelOracle L1Mod L2PlainMod semL2Plain ro rt blk rsl ev roH pm cw cs pins np
      ra.pCb ra.pExec pes mvM →
    ∀ (envRaw stRaw declPtr : BitVec 64) (d : LkDecl) (st : DecodeSt)
      (restRoots hBag : Bag) (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
      (hits misses rej : BitVec 64) (F_frame : Mem 64 → Prop) (m : Mem 64),
      rt ≠ 0#64 → envRaw ≠ 0#64 → stRaw ≠ 0#64 → SfSupportedDecl d →
      sfSnapEnvInv st envRaw envData → sfSnapTcInv st stRaw envRaw tcData →
      SfModeVRootsIn rsl ev roH pm cw cs pes restRoots →
      lkDecodeModel.denDecl st declPtr d → 0 < restRoots declPtr →
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
        envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
        lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np ra.pExec pes mvM
          st hBag ⋆
        lkAccelHooksMem (blk + 400#64) ra.pCb (blk + 296#64) 0#32 1#32 hits misses rej ⋆
        F_frame) m →
      SfSnapPlainRunOracle
        (sfReachMpzDeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro quot)
        rt envRaw stRaw declPtr d restRoots →
      lkCps (sfReachMpzDeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro quot)
        (rt, 0#64, stRaw, declPtr, 1#32, blk + 400#64, ())
        (fun (_, ()) m' =>
          ∃ (st' : DecodeSt) (ex' hBag' : Bag) (envData' : LkDecodeEnvData)
            (tcData' : LkDecodeTcStateData) (hits' misses' rej' : BitVec 64),
            LkDecodePreservesOn st st' restRoots
              (fun q => q = envRaw ∨ q = stRaw ∨ (q = blk ∨ q = pins) ∨
                ∀ mF, F_frame mF → q ∈ mF) ∧
            sfSnapEnvInv st' envRaw envData' ∧ sfSnapTcInv st' stRaw envRaw tcData' ∧
            (lkDecodeModel.inv rt st'
                (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
              envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆
              lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np ra.pExec
                pes mvM st' hBag' ⋆
              lkAccelHooksMem (blk + 400#64) ra.pCb (blk + 296#64) 0#32 1#32 hits' misses' rej' ⋆
              F_frame) m') m

/-! ## 3. Master Parametric `invMs` + `quot`-Only Convergence Builders & Capstones -/

/-- **Master Parametric `invMs` + `quot`-Only Convergence Builder
(`sfSafeSnap3Slots_of_reachMpz_and_quot`):** lifts `sfSafeSnap3Slots_of_lower_and_updQuot` to
ANY parametric `SfSnapTc4ReachMpzBridge invMs` with `hUpdSafe` unconditionally discharged from
`sfCanonΓL1_has_env_update_clean_single_safe`, leaving ONLY `quot : SfAddDeclLeafQuotSlot`
(`.declSpec = sfReachMpzDeclSpec ... quot` by `rfl`)! -/
@[expose] def sfSafeSnap3Slots_of_reachMpz_and_quot
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64}
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (quot : SfAddDeclLeafQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt)
    (hModeVHook : SfReachMpzModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra quot)
    (hMvSafe : SfFinalMvProofSafeHyp L1Mod L2PlainMod semL2Plain ro ra.pExec rt)
    (hNbSafe : SfFinalNbProofSafeHyp L1Mod L2PlainMod semL2Plain ro rt) :
    SfSafeSnap3Slots L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra rt where
  hLeaf := sfReachMpzLeafSlot ro hndRt quot
  hTcCore :=
    { plain := sfTcCoreTotalSafe_of_reachMpz_and_glue tc4 addIndGlue
      hModeVHook := hModeVHook }
  hProofGate := sfFinalProofGateSlot_of_compiled ro ra.pExec rt hMvSafe hNbSafe

/-- **Headline Plain-Mode Parametric `invMs` + `quot`-Only Snap
(`sfSnapPlainStepSafeHyp_of_reachMpz_and_quot`):** lifts
`sfSnapPlainStepSafeHyp_of_lower_and_updQuot` onto parametric `SfSnapTc4ReachMpzBridge invMs`
with `hUpdSafe` unconditionally discharged (`0` Mode-V / proof-gate hypotheses!). -/
theorem sfSnapPlainStepSafeHyp_of_reachMpz_and_quot
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64}
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (quot : SfAddDeclLeafQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt) :
    SfSnapPlainStepSafeHyp
      (sfReachMpzDeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro quot)
      UnivDeclStepTotalSafeBase.sfSafeEnvInv sfSnapTcInv rt :=
  sfDeclStepTotalSafe_plain_to_snapTc
    (sfCheckDeclHooksInSpec_mono lkExprCheckStructuralSafeSpec_mono
      lkEnvUpdateCleanSingleSafeSpec_mono quot.hQM)
    (sfDeclStepTotalSafe_plain_checkDeclHooks deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
      ra.ad ra.ind (sfTcCoreTotalSafe_of_reachMpz_and_glue tc4 addIndGlue)
      (sfReachMpzLeafSlot ro hndRt quot))

/-- Plain-mode parametric `invMs` + `quot`-only snap weakened onto full
`sfAdCodeSpec (sfCanonΓplain ...) (sfCanonΓ ...)`. -/
theorem sfSnapPlainStepSafeHyp_sfAdCodeSpec_of_reachMpz_and_quot
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64}
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (quot : SfAddDeclLeafQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt) :
    SfSnapPlainStepSafeHyp
      (sfCheckDeclHooksInSpec ro
        (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
          (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
        lkExprCheckStructuralSafeSpec lkEnvUpdateCleanSingleSafeSpec quot.S_quot)
      UnivDeclStepTotalSafeBase.sfSafeEnvInv sfSnapTcInv rt :=
  sfDeclStepTotalSafe_weaken_spec
    (fun _ _ _ _ h => sfCheckDeclHooksInSpec_sf3b_to_sfAdCodeSpec deps modeV ro
      lkExprCheckStructuralSafeSpec_mono lkEnvUpdateCleanSingleSafeSpec_mono quot.hQM h)
    (fun _ h => h)
    (sfSnapPlainStepSafeHyp_of_reachMpz_and_quot deps api hL2Sub modeV ro hL1Le hndRt hfl hsc ra
      tc4 addIndGlue quot)

/-- **Headline Mode-V Parametric `invMs` + `quot`-Only Snap
(`sfSnapModeVStepSafeHyp_of_reachMpz_and_quot`):** lifts
`sfSnapModeVStepSafeHyp_of_lower_and_updQuot` directly onto `sfReachMpzDeclSpec` over unified
`sfSnapEnvInv` + `sfSnapTcInv` + `lkDecodeModeVBlkInv sfSafeMvTcInv` from parametric
`SfSnapTc4ReachMpzBridge invMs`, `addIndGlue`, `quot`, `hModeVHook`, and compiled `hMvSafe`
(`0` unused NativeBin hypotheses!). -/
theorem sfSnapModeVStepSafeHyp_of_reachMpz_and_quot
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64} {mvBytes : List UInt8}
    (hMvMetaAll : ∀ mvM, univDecodeModeVBlobPure mvBytes = some mvM → SfModeVBlobSafeMeta mvM)
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (quot : SfAddDeclLeafQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt)
    (hModeVHook : SfReachMpzModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra quot)
    (hMvSafe : SfFinalMvProofSafeHyp L1Mod L2PlainMod semL2Plain ro ra.pExec rt) :
    SfSnapModeVStepSafeHyp
      (sfReachMpzDeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro quot)
      sfSnapEnvInv sfSnapTcInv sfSafeMvTcInv rt ra.pCb ra.pExec mvBytes := by
  intro blk rsl ev roH pm cw cs pins np pes mvM hblk hMvDec hnp1 hnpLe hpins hpes
  have hMvMeta := hMvMetaAll mvM hMvDec
  have hPlain := sfSnapPlainStepSafeHyp_of_reachMpz_and_quot deps api hL2Sub modeV ro hL1Le hndRt
    hfl hsc ra tc4 addIndGlue quot
  have hDeclM := sfCheckDeclHooksInSpec_mono (ro := ro)
    (Ψ := sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    lkExprCheckStructuralSafeSpec_mono lkEnvUpdateCleanSingleSafeSpec_mono quot.hQM
  have hAccel := sfSnapModeVAccelOracle_of_compiled (rsl := rsl) (ev := ev) (roH := roH) (pm := pm)
    (cw := cw) (cs := cs) deps ro hL1Le hndRt ra hMvSafe hblk hnp1 hnpLe hpins hpes hMvMeta
  intro envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m
    hrt0 henv0 hst0 hSup _ hEnv0 hTc0 hNeed hDen hRoot hm
  obtain ⟨mH, mR, huH, hdH, hHk, hRest⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np ra.pCb ra.pExec pes mvM
        st hBag ⋆
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
       envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆ F_frame)) m)
  obtain ⟨hits, misses, rej, hSplit⟩ := lkDecodeModeVBlkInv_iff_body_sep_hooks.mp hHk
  have hmSplit : (lkDecodeModel.inv rt st
      (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
      envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
      lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np ra.pExec pes mvM
        st hBag ⋆
      lkAccelHooksMem (blk + 400#64) ra.pCb (blk + 296#64) 0#32 1#32 hits misses rej ⋆
      F_frame) m := by
    have h0 := sep_iff.mpr ⟨mH, mR, huH, hdH, hSplit, hRest⟩; framecalc using h0
  have hPlainRun : SfSnapPlainRunOracle
      (sfReachMpzDeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro quot)
      rt envRaw stRaw declPtr d restRoots := by
    intro st1 envData1 tcData1 hBag1 F_hook m1 hE1 hT1 hD1 hm1
    have he : sfPlainHookInv st1 bagEmpty = emp := by
      funext mx; apply propext; exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    have hmPl : (lkDecodeModel.inv rt st1
        (bagAdd envData1.bag (bagAdd tcData1.bag (bagAdd bagEmpty (bagAdd hBag1 restRoots)))) ⋆
        envData1.mem st1 envRaw ⋆ tcData1.mem st1 stRaw rt 0#64 envRaw ⋆
        sfPlainHookInv st1 bagEmpty ⋆ F_hook) m1 := by
      rw [bagAdd_empty_left, he]; framecalc using hm1
    have hPl := hPlain envRaw stRaw declPtr d st1 (bagAdd hBag1 restRoots) bagEmpty envData1 tcData1
      F_hook m1 hrt0 henv0 hst0 hSup trivial hE1 hT1 (fun _ h => by simp [bagEmpty] at h) hD1
      (bagAdd_pos_right hRoot) hmPl
    refine lkCps_mono hDeclM hPl fun ⟨_, ⟨⟩⟩ m2 h2 => ?_
    rcases h2 with ⟨st2, ex2, hb2, envData2, tcData2, hp2, hE2, hT2, hm2⟩
    obtain ⟨mP, mO, hu2, hd2, ⟨rhb, hemp⟩, hRest2⟩ := sep_iff.mp (by fperm hm2 :
      (sfPlainHookInv st2 hb2 ⋆ _) m2)
    subst rhb
    have hm2' : (lkDecodeModel.inv rt st2
        (bagAdd ex2 (bagAdd envData2.bag (bagAdd tcData2.bag (bagAdd hBag1 restRoots)))) ⋆
        envData2.mem st2 envRaw ⋆ tcData2.mem st2 stRaw rt 0#64 envRaw ⋆ F_hook) m2 := by
      have hE := sep_iff.mpr ⟨mP, mO, hu2, hd2, hemp, hRest2⟩
      rw [emp_sep, bagAdd_empty_left] at hE; framecalc using hE
    exact ⟨st2, ex2, envData2, tcData2,
      hp2.mono (fun _ h => h) (fun q hq => by
        rcases hq with rfl | rfl | hF
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr hF))),
      hE2, hT2, hm2'⟩
  have hRes := hModeVHook blk rsl ev roH pm cw cs pins np pes mvM hblk hnp1 hnpLe
    hpins hpes hMvMeta hAccel envRaw stRaw declPtr d st restRoots hBag envData tcData hits misses
    rej F_frame m hrt0 henv0 hst0 hSup hEnv0 hTc0 hNeed hDen hRoot hmSplit hPlainRun
  refine lkCps_mono hDeclM hRes fun ⟨_, ⟨⟩⟩ m' h' => ?_
  rcases h' with ⟨st', ex', hBag', envData', tcData', hits', misses', rej', hp', hE', hT', hm'⟩
  have hmPack : (lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np ra.pCb
      ra.pExec pes mvM st' hBag' ⋆
      (lkDecodeModel.inv rt st'
         (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
       envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆ F_frame)) m' :=
    sep_mono (P := lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np
        ra.pExec pes mvM st' hBag' ⋆
      lkAccelHooksMem (blk + 400#64) ra.pCb (blk + 296#64) 0#32 1#32 hits' misses' rej')
      (fun _ h => lkDecodeModeVBlkInv_iff_body_sep_hooks.mpr ⟨hits', misses', rej', h⟩)
      (by framecalc using hm')
  exact ⟨st', ex', hBag', envData', tcData', hp', hE', hT', by framecalc using hmPack⟩

/-- Mode-V parametric `invMs` + `quot`-only snap weakened onto full
`sfAdCodeSpec (sfCanonΓplain ...) (sfCanonΓ ...)`. -/
theorem sfSnapModeVStepSafeHyp_sfAdCodeSpec_of_reachMpz_and_quot
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64} {mvBytes : List UInt8}
    (hMvMetaAll : ∀ mvM, univDecodeModeVBlobPure mvBytes = some mvM → SfModeVBlobSafeMeta mvM)
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (quot : SfAddDeclLeafQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt)
    (hModeVHook : SfReachMpzModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra quot)
    (hMvSafe : SfFinalMvProofSafeHyp L1Mod L2PlainMod semL2Plain ro ra.pExec rt) :
    SfSnapModeVStepSafeHyp
      (sfCheckDeclHooksInSpec ro
        (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
          (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
        lkExprCheckStructuralSafeSpec lkEnvUpdateCleanSingleSafeSpec quot.S_quot)
      sfSnapEnvInv sfSnapTcInv sfSafeMvTcInv rt ra.pCb ra.pExec mvBytes :=
  fun blk rsl ev roH pm cw cs pins np pes mvM hblk hMvDec hnp1 hnpLe hpins hpes =>
    sfDeclStepTotalSafe_weaken_spec
      (fun _ _ _ _ h => sfCheckDeclHooksInSpec_sf3b_to_sfAdCodeSpec deps modeV ro
        lkExprCheckStructuralSafeSpec_mono lkEnvUpdateCleanSingleSafeSpec_mono quot.hQM h)
      (fun _ h => h)
      (sfSnapModeVStepSafeHyp_of_reachMpz_and_quot deps api hL2Sub modeV ro hL1Le hndRt hfl hsc ra
        hMvMetaAll tc4 addIndGlue quot hModeVHook hMvSafe
        blk rsl ev roH pm cw cs pins np pes mvM hblk hMvDec hnp1 hnpLe hpins hpes)

/-- **Direct `UnivPolicyEnforceWpArena` Parametric `invMs` + `quot`-Only Mode-V + Plain `hbody`
Capstone (`sfCanonΓ`):** discharges `hOutM`, `hDeclOut`, `hEnvInit`, `hTcInit`, `hMvTcInit`,
`hMvTcLoc`, `hSafePlainOut`, AND `hSafeMvOut` directly from parametric
`SfSnapTc4ReachMpzBridge invMs`, `addIndGlue`, `quot` (with `hUpdSafe` unconditionally
discharged), and (only when `(inBufs[1]!).1 ≠ 0#64`) `hModeVHook` + `hMvSafe`! -/
theorem lk_sf_check_arena_native_modeV_hbody_reachMpz_domChecked
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
      (scrBufs[0]!).1)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
      (scrBufs[0]!).1)
    (quot : SfAddDeclLeafQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) (scrBufs[0]!).1)
    (hModeVHook : (inBufs[1]!).1 ≠ 0#64 →
      SfReachMpzModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra quot)
    (hMvSafe : (inBufs[1]!).1 ≠ 0#64 →
      SfFinalMvProofSafeHyp L1Mod L2PlainMod semL2Plain ro ra.pExec (scrBufs[0]!).1)
    {S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hInM : SpecMono S_declIn)
    (hDom : sfUnivModeVArenaDomChecked ins = true) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hMvMetaAll : (inBufs[1]!).1 ≠ 0#64 →
      ∀ mvM, univDecodeModeVBlobPure ins[1]! = some mvM → SfModeVBlobSafeMeta mvM)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn
        (sfReachMpzDeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro quot)
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfSnapPlainStepSafeHyp S_declIn UnivDeclStepTotalSafeBase.sfSafeEnvInv sfSnapTcInv
        (scrBufs[0]!).1)
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      SfSnapModeVStepSafeHyp S_declIn sfSnapEnvInv sfSnapTcInv sfSafeMvTcInv
        (scrBufs[0]!).1 ra.pCb ra.pExec ins[1]!) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
  have hOutM := sfCheckDeclHooksInSpec_mono (ro := ro)
    (Ψ := sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    lkExprCheckStructuralSafeSpec_mono lkEnvUpdateCleanSingleSafeSpec_mono quot.hQM
  have hDeclOut := sf3b_has_checkDeclHooksInSpec deps modeV ro hL1Le hndRt
    lkExprCheckStructuralSafeSpec_mono lkEnvUpdateCleanSingleSafeSpec_mono quot.hQM
    (sfCanonΓL1_has_expr_check_structural_safe ro hndRt)
    (sfCanonΓL1_has_env_update_clean_single_safe ro hndRt) quot.hQuotHas
  by_cases hmv0 : (inBufs[1]!).1 = 0#64
  · exact lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_total_domChecked
      (MvTcInv := sfSafeMvTcInv) deps api hL2Sub
      modeV ro hL1Le hndRt (by omega) (by omega) hInM hOutM hDeclOut hDom hin hscr hnwi
      (fun _ => ra.hCb) (fun _ => ra.hExec) hm hStep
      UnivDeclStepTotalSafeBase.sfSafeEnvInv_empty sfSnapTcInv_init
      (fun hne => absurd hmv0 hne) (fun hne => absurd hmv0 hne)
      hSafePlainIn
      (fun _ => sfSnapPlainStepSafeHyp_of_reachMpz_and_quot deps api hL2Sub modeV ro hL1Le hndRt
        hfl hsc ra tc4 addIndGlue quot)
      (fun hne => absurd hmv0 hne) (fun hne => absurd hmv0 hne)
  · exact lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_total_domChecked deps api hL2Sub
      modeV ro hL1Le hndRt (by omega) (by omega) hInM hOutM hDeclOut hDom hin hscr hnwi
      (fun _ => ra.hCb) (fun _ => ra.hExec) hm hStep
      sfSnapEnvInv_empty sfSnapTcInv_init
      (fun _ => sfSafeMvTcInv_init) (fun _ blk hblk => sfSafeMvTcInv_mvLocal _ blk hblk)
      (fun hz => absurd hz hmv0) (fun hz => absurd hz hmv0)
      hSafeMvIn
      (fun hne => sfSnapModeVStepSafeHyp_of_reachMpz_and_quot deps api hL2Sub modeV ro hL1Le hndRt
        hfl hsc ra (hMvMetaAll hne) tc4 addIndGlue quot (hModeVHook hne) (hMvSafe hne))

/-- **Headline Pass-2 NativeBin (`sfCanonΓWithNb`) Parametric `invMs` + `quot`-Only Mode-V +
Plain `hbody` Capstone:** lifts `lk_sf_check_arena_native_modeV_hbody_reachMpz_domChecked` onto
`sfCanonΓWithNb ... bins ro` via `wpRoInd_sfCanonΓ_to_withNb`. -/
theorem lk_sf_check_arena_native_modeV_hbody_reachMpz_withNb_domChecked
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (ro : RoState)
    (bins : List VerifiedNativeBin)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro
      (scrBufs[0]!).1)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro
      (scrBufs[0]!).1)
    (quot : SfAddDeclLeafQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) (scrBufs[0]!).1)
    (hModeVHook : (inBufs[1]!).1 ≠ 0#64 →
      SfReachMpzModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro ra quot)
    (hMvSafe : (inBufs[1]!).1 ≠ 0#64 →
      SfFinalMvProofSafeHyp L1Mod L2PlainMod semL2Plain ro ra.pExec (scrBufs[0]!).1)
    {S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hInM : SpecMono S_declIn)
    (hDom : sfUnivModeVArenaDomChecked ins = true) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hMvMetaAll : (inBufs[1]!).1 ≠ 0#64 →
      ∀ mvM, univDecodeModeVBlobPure ins[1]! = some mvM → SfModeVBlobSafeMeta mvM)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn
        (sfReachMpzDeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro quot)
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfSnapPlainStepSafeHyp S_declIn UnivDeclStepTotalSafeBase.sfSafeEnvInv sfSnapTcInv
        (scrBufs[0]!).1)
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      SfSnapModeVStepSafeHyp S_declIn sfSnapEnvInv sfSnapTcInv sfSafeMvTcInv
        (scrBufs[0]!).1 ra.pCb ra.pExec ins[1]!) :
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) :=
  wpRoInd_sfCanonΓ_to_withNb deps ro bins
    (lk_sf_check_arena_native_modeV_hbody_reachMpz_domChecked deps api hL2Sub true ro hL1Le
      hndRt hfl hsc ra tc4 addIndGlue quot hModeVHook hMvSafe hInM hDom hin hscr hnwi
      hMvMetaAll hm hStep hSafePlainIn hSafeMvIn)

/-- **Combined Pass-2 `sfCanonΓWithNb` Arena + Kissat (`[bvSolveVerifiedBin]`) Parametric
`invMs` + `quot`-Only Capstone via `sfSafeSnap3Slots_of_reachMpz_and_quot`:** lifts
`lk_sf_check_arena_native_modeV_hbody_safeFinal_withNb_and_kissat_domChecked` onto any
parametric reachable-preserving MPZ invariant `invMs` with `hUpdSafe` unconditionally
discharged from `sfCanonΓL1_has_env_update_clean_single_safe`, leaving ONLY `quot`! -/
theorem lk_sf_check_arena_native_modeV_hbody_reachMpz_withNb_and_kissat_domChecked
    {Ix : Type} {invMs : SfSnapTcCfg → Ix → SfTcMemSafeInvPred}
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {pNbCb : BitVec 64}
    (hNbCb : ro.codeAddr "lk_sf_native_bin_cb" = some pNbCb)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (tc4 : SfSnapTc4ReachMpzBridge invMs L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro
      (scrBufs[0]!).1)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro
      (scrBufs[0]!).1)
    (quot : SfAddDeclLeafQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) (scrBufs[0]!).1)
    (hModeVHook : SfReachMpzModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro ra quot)
    (hMvSafe : SfFinalMvProofSafeHyp L1Mod L2PlainMod semL2Plain ro ra.pExec (scrBufs[0]!).1)
    (hNbSafe : SfFinalNbProofSafeHyp L1Mod L2PlainMod semL2Plain ro (scrBufs[0]!).1)
    {S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hInM : SpecMono S_declIn)
    (hDom : sfUnivModeVArenaDomChecked ins = true) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hMvMetaAll : (inBufs[1]!).1 ≠ 0#64 →
      ∀ mvM, univDecodeModeVBlobPure ins[1]! = some mvM → SfModeVBlobSafeMeta mvM)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn
        (sfReachMpzDeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro quot)
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfSnapPlainStepSafeHyp S_declIn UnivDeclStepTotalSafeBase.sfSafeEnvInv sfSnapTcInv
        (scrBufs[0]!).1)
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      SfSnapModeVStepSafeHyp S_declIn sfSnapEnvInv sfSnapTcInv sfSafeMvTcInv
        (scrBufs[0]!).1 ra.pCb ra.pExec ins[1]!) :
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin]) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) ∧
    (∀ (cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob) (rsl ev roH pm cw cs : BitVec 64),
      SfModeVAccelCbTotalSafe
        (sfModeVAndNbCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
          (fun r => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain r [bvSolveVerifiedBin]) ro)
        (scrBufs[0]!).1 pNbCb cbCtx
        (SfNativeBinCtxInv ro [bvSolveVerifiedBin] (scrBufs[0]!).1 cbCtx blk pins np tbl trBuf
          singH sbaH zbaH u64H pes mvM rsl ev roH pm cw cs)
        (fun roots => SfModeVRootsIn rsl ev roH pm cw cs pes roots ∧ 0 < roots u64H)) := by
  let slots := sfSafeSnap3Slots_of_reachMpz_and_quot hndRt ra tc4 addIndGlue quot
    hModeVHook hMvSafe hNbSafe
  exact ⟨lk_sf_check_arena_native_modeV_hbody_snap3Slots_withNb_domChecked deps api hL2Sub ro
      [bvSolveVerifiedBin] hL1Le hndRt hfl hsc ra slots hInM hDom hin hscr hnwi hMvMetaAll hm
      hStep hSafePlainIn hSafeMvIn,
    fun cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H pes mvM rsl ev roH pm cw cs =>
      sfSnapKissatAccelCb_of_3slots deps true ro hL1Le hndRt ra hNbCb slots⟩

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 LkHeapMpzBoundReach
#assert_std3 lkHeapMpzBoundReach_of_wf
#assert_std3 lkHeapMpzBoundReach_mono_roots
#assert_std3 SfTcMemSafeInvPred
#assert_std3 SfSnapTc4ReachMpzBridge
#assert_std3 sfSnapTc4ReachMpzBridge_of_direct
#assert_std3 sfSnapTc4ReachMpzBridge_of_recBridge
#assert_std3 sfTcCoreTotalSafe_of_reachMpz_and_addInd
#assert_std3 sfTcCoreTotalSafe_of_reachMpz_and_glue
#assert_std3 sfReachMpzMvCheckProofSpec_total_safe_of_tc_and_glue
#assert_std3 sfReachMpzNbCheckProofSpec_total_safe_of_tc_and_glue
#assert_std3 SfAddDeclLeafQuotSlot
#assert_std3 sfUpdQuotSlot_of_quot
#assert_std3 sfReachMpzLeafSlot
#assert_std3 sfReachMpzDeclSpec
#assert_std3 SfReachMpzModeVHookHyp
#assert_std3 sfSafeSnap3Slots_of_reachMpz_and_quot
#assert_std3 sfSnapPlainStepSafeHyp_of_reachMpz_and_quot
#assert_std3 sfSnapPlainStepSafeHyp_sfAdCodeSpec_of_reachMpz_and_quot
#assert_std3 sfSnapModeVStepSafeHyp_of_reachMpz_and_quot
#assert_std3 sfSnapModeVStepSafeHyp_sfAdCodeSpec_of_reachMpz_and_quot
#assert_std3 lk_sf_check_arena_native_modeV_hbody_reachMpz_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_reachMpz_withNb_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_reachMpz_withNb_and_kissat_domChecked

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapReachMpzTop
