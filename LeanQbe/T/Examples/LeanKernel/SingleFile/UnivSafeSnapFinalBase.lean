/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueProofGate
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapPrepTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Final Bucket-1 Convergence Base (`#64 + #65 + #68 + #76 + #80 + #83 + #85 + #91`)
(`SingleFile/UnivSafeSnapFinalBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms,
`0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 Bucket-1 final convergence base that plugs `#83
SafeAddIndGlue` (`UnivSafeAddIndGlueInd` + `UnivSafeAddIndGlueProofGate`) directly into `#91
SafeSnapTcTotal` (`UnivSafeSnapTcTotalBridge` + `UnivSafeSnapTcTotalTop`) and `#85 SnapSafePrep`
(`UnivSafeSnapPrepTop`):

1. **Transparent `#76 + #91` 2-Leaf Discharge (`sfFinalLeafSlot`, `sfFinalDeclSpec`):**
   unconditionally discharges `lk_expr_check_structural` (`S_st := lkExprCheckStructuralSafeSpec`,
   `hStM`, `hStHas`, `hStSafe`) from `#76` with `@[expose]` transparency so `slots.declSpec`
   reduces by `rfl` to `sfFinalDeclSpec`, leaving ONLY `SfAddDeclLeafUpdQuotSlot` (`upd`/`quot`)!
2. **`#83 SafeAddIndGlue` → `#91 SafeSnapTcTotal` Snap-In (`SfFinalAddIndGlueSlot`,
   `sfAddIndSafeSlot_of_glue`, `sfTcCoreTotalSafe_of_tcTotalTerm_and_glue`):**
   plugs `#83`'s `lkEnvAddInductiveMonoSpec`, `sfCanonΓ3aIndPre_has_env_add_inductive_glue`, and
   `lkEnvAddInductiveSpec_total_safe_reach` directly into `#91`'s `SfAddIndSafeSlot` and
   `sfTcCoreTotalSafe_of_tcTotalTerm_and_addInd`, discharging ALL `5` core TC + Inductive
   obligations (`lk_tc_{check,ensure_sort,is_prop,is_def_eq}` + `lk_env_add_inductive`)!
3. **Canonical Compiled Proof-Gate Specs (`sfFinalMvCheckProofSpec`, `sfFinalNbCheckProofSpec`),
   Unconditional `SpecMono` + `.Has`, & `#83` Compiled-Total-Safety Lift:**
   instantiates `S_mvChkPrf` and `S_nbChkPrf` directly to the real compiled `Func.wpRoInd` specs
   in `sfCanonΓSyncPlain` / `sfCanonΓplain` (`nbPreCbGates`), eliminating all `6` boilerplate
   `S`/`SpecMono`/`.Has` fields of `SfSafeSnapProofGateSlot` unconditionally and lifting `#83`'s
   `lk_sf_mode_v_check_proof_compiled_total_safe` & `lk_sf_nb_check_proof_compiled_total_safe`
   straight onto those exact canonical specs (`werr0 := 0#32`)!
4. **Master Convergence Builder (`sfSafeSnap3Slots_of_lower_and_updQuot`):**
   constructs `#85`'s exact `SfSafeSnap3Slots` directly from `SfSnapTc4RecBridge` (`#80 + #91`),
   `SfFinalAddIndGlueSlot` (`#83`), `SfAddDeclLeafUpdQuotSlot` (`#76 + #91`), and the minimal
   Mode-V hook / proof-gate safety obligations!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapFinalBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Expr Core.ExprMap Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open TypeChecker.AccelHook TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.EngineProofs TypeChecker.EngineWpState
open Accel.Qbe3WpKernelSound Accel.Hook.ProofGateSpec
open Kernel Wp Wp2 ByteSemBridge KissatWitness
open FullWpBadHdr FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain FullWpL3Plain
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeBridgeWpBase
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivAddIndTotalSafeBase UnivAddIndTotalSafeWrap
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeEnv
open UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc UnivDeclStepTotalSafeAddDeclBase
open UnivDeclStepTotalSafeAddDeclHelpers UnivDeclStepTotalSafeAddDecl UnivDeclStepTotalSafeAll
open UnivAddDeclLeafTotalSafeStructBase UnivAddDeclLeafTotalSafeStruct
open UnivAddDeclLeafTotalSafeStructWitness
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
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSafeSnapFinalBase leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfNativeBinPlainΓ sfCanonΓ1bWithNb sfCanonΓ2WithNb
  sfCanonΓ3aPreWithNb sfCanonΓ3aWithNb sfCanonΓ3bPreWithNb sfCanonΓWithNb
  sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓSyncPlain lkEnvAddDeclExtSpec lkSfCheckDeclHooksSpec

public section

/-! ## 1. Transparent `#76 + #91` 2-Leaf Discharge (`sfFinalLeafSlot`, `sfFinalDeclSpec`) -/

/-- Transparent (`@[expose]`) construction of `SfAddDeclLeafTotalSafe` from `#76`
(`sfCanonΓL1_has_expr_check_structural_safe` + `lkExprCheckStructuralSafeSpec_hStSafe`) plus
`#91`'s minimal 2-leaf `SfAddDeclLeafUpdQuotSlot` (`lk_env_update_clean_single` +
`lk_env_add_quot`), so `.S_st`, `.S_upd`, and `.S_quot` reduce definitionally across modules! -/
@[expose] def sfFinalLeafSlot (ro : RoState)
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup) {rt : BitVec 64}
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt) :
    SfAddDeclLeafTotalSafe (sfCanonΓL1 lkSfRtLiveMod ro) rt where
  S_st := lkExprCheckStructuralSafeSpec
  S_upd := updQuot.S_upd
  S_quot := updQuot.S_quot
  hStM := lkExprCheckStructuralSafeSpec_mono
  hUpdM := updQuot.hUpdM
  hQM := updQuot.hQM
  hStHas := sfCanonΓL1_has_expr_check_structural_safe ro hndRt
  hUpdHas := updQuot.hUpdHas
  hQuotHas := updQuot.hQuotHas
  hStSafe := fun he hm hQ => lkExprCheckStructuralSafeSpec_hStSafe he hm hQ
  hUpdSafe := fun hEnv hCi hm hQ => updQuot.hUpdSafe hEnv hCi hm hQ
  hQuotSafe := fun hEnv hm hQ => updQuot.hQuotSafe hEnv hm hQ

/-- Shorthand for the compiled `lk_sf_check_decl_hooks` spec with `#76`'s
`lkExprCheckStructuralSafeSpec` permanently plugged in and only `upd`/`quot` parametric. -/
abbrev sfFinalDeclSpec (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (modeV : Bool) (ro : RoState) {rt : BitVec 64}
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    lkExprCheckStructuralSafeSpec updQuot.S_upd updQuot.S_quot

/-! ## 2. `#83 SafeAddIndGlue` → `#91 SafeSnapTcTotal` Core Snap-In -/

/-- Minimal `#83 SafeAddIndGlue` inductive-engine bundle: packages `#83`'s `EnvSub` embedding into
`sfIndPreAddIndFns` and `#83`'s `HeapReach`-guarded `SfAddIndReachMemSafe` witness (wrapping
`#64`'s `SfAddIndCoreMemSafe` & `lkAddInductiveCoreSpec_total_safe` verbatim!). -/
structure SfFinalAddIndGlueSlot
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) (rt : BitVec 64) where
  Γc : Env
  allowNested : Bool
  IndStMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop
  NestedStMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop
  S_st : Spec [i64, i64] [i32]
  S_noNest : Spec [i64, i64, i64] [i32]
  S_unif : Spec [i64, i64, i64] [.bool, i32]
  S_indNew : Spec [i64, i64, i64, i64, i64, i64] [i64]
  hSub : Env.InductiveNestedWp2.EnvSub Γc
    (foldFnEnv ro (sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) sfIndPreAddIndFns)
  hAddIndReach : ∀ (envRaw indSt indCtx pM pF : BitVec 64),
    envRaw ≠ 0#64 → indSt ≠ 0#64 → indCtx ≠ 0#64 →
    SfAddIndReachMemSafe Γc allowNested IndStMem NestedStMem rt envRaw indSt indCtx pM pF
      S_st S_noNest S_unif S_indNew

/-- Direct `#83 SafeAddIndGlue` → `#91 SafeSnapTcTotal` adapter: constructs `#91`'s exact
`SfAddIndSafeSlot` from `SfFinalAddIndGlueSlot` via `lkEnvAddInductiveMonoSpec`,
`sfCanonΓ3aIndPre_has_env_add_inductive_glue`, and `lkEnvAddInductiveSpec_total_safe_reach`! -/
def sfAddIndSafeSlot_of_glue
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt) :
    SfAddIndSafeSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt where
  S_envAddInd := lkEnvAddInductiveMonoSpec addIndGlue.Γc
  hAddIndM := lkEnvAddInductiveMonoSpec_mono addIndGlue.Γc
  hAddIndHas := sfCanonΓ3aIndPre_has_env_add_inductive_glue modeV ro addIndGlue.hSub
  hAddIndSafe := fun hrtNe hctxNe hopsNe hEnv hTd hDecl hReach hm hQ =>
    lkEnvAddInductiveSpec_total_safe_reach
      (addIndGlue.hAddIndReach _ _ _ _ _ hEnv.1 hTd.1 hctxNe)
      hrtNe hctxNe hopsNe hEnv hTd hDecl hReach hm hQ

/-- Master `#80 + #83 + #91` `SfTcCoreTotalSafe` builder: plugs `#83`'s `SfFinalAddIndGlueSlot`
directly into `#91`'s `sfTcCoreTotalSafe_of_tcTotalTerm_and_addInd` to discharge ALL `5` core TC
and Inductive total-safety obligations (`lk_tc_{check,ensure_sort,is_prop,is_def_eq}` and
`lk_env_add_inductive`)! -/
def sfTcCoreTotalSafe_of_tcTotalTerm_and_glue
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt) :
    SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt :=
  sfTcCoreTotalSafe_of_tcTotalTerm_and_addInd tc4 (sfAddIndSafeSlot_of_glue addIndGlue)

/-! ## 3. Canonical Compiled Proof-Gate Specs, Unconditional `SpecMono`/`.Has`, & `#83` Lift -/

/-- Exact pre-`lk_sf_mode_v_check_proof` canonical environment inside `sfCanonΓplain`. -/
@[expose] def sfFinalMvCheckProofPreEnv (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) : Env :=
  foldFnEnv ro (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
    (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro)
    [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type]

/-- Exact real compiled `Func.wpRoInd` spec (`XPost := False`) of `lk_sf_mode_v_check_proof`
in `sfFinalMvCheckProofPreEnv`. -/
@[expose] def sfFinalMvCheckProofSpec (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun xs m Q _ =>
    Func.wpRoInd ro (sfFinalMvCheckProofPreEnv L1Mod L2PlainMod semL2Plain ro)
      (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro) lk_sf_mode_v_check_proof.body xs m Q
      (fun _ _ _ _ => False)

/-- Exact prefix of `nbPreCbGates` strictly preceding `lk_sf_nb_check_proof`. -/
@[expose] def sfFinalNbPreCheckProofFns : List Fn :=
  nbPreZero ++ [lk_sf_nb_zero_bytes, lk_sf_nb_extract_args, lk_sf_nb_recognize_trigger,
    lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr, lk_sf_nb_mk_expected_type]

/-- Exact suffix of `nbPreCbGates` strictly following `lk_sf_nb_check_proof`. -/
@[expose] def sfFinalNbPostCheckProofFns : List Fn :=
  [lk_sf_nb_alloc_copy_buf, lk_sf_nb_alloc_zero_work, lk_sf_nb_run_bin]

/-- Exact pre-`lk_sf_nb_check_proof` canonical environment inside `sfNativeBinPlainΓ`. -/
@[expose] def sfFinalNbCheckProofPreEnv (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (bins : List VerifiedNativeBin) (ro : RoState) : Env :=
  foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
    (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) sfFinalNbPreCheckProofFns

/-- Exact real compiled `Func.wpRoInd` spec (`XPost := False`) of `lk_sf_nb_check_proof`
in `sfFinalNbCheckProofPreEnv`. -/
@[expose] def sfFinalNbCheckProofSpec (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (bins : List VerifiedNativeBin) (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun xs m Q _ =>
    Func.wpRoInd ro (sfFinalNbCheckProofPreEnv L1Mod L2PlainMod semL2Plain bins ro)
      (lkSfNativeBinsCodeSpec ro bins) lk_sf_nb_check_proof.body xs m Q (fun _ _ _ _ => False)

/-- Unconditional `SpecMono` for the real compiled `lk_sf_mode_v_check_proof` spec. -/
theorem sfFinalMvCheckProofSpec_mono (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) :
    SpecMono (sfFinalMvCheckProofSpec L1Mod L2PlainMod semL2Plain ro) :=
  fun _ m _ _ _ _ h hi => wpRoInd_mono hi (fun _ _ _ _ hF => False.elim hF) _ m h

/-- Unconditional `Env.Has` membership of `sfFinalMvCheckProofSpec` in the canonical Mode-V
`foldFnEnv` environment consumed by `#68`'s `lkSfModeVCb_satisfies_accelCbTotalSafe`! -/
theorem sfFinalMvCheckProof_has_compiled (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) :
    (foldFnEnv ro (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
      (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro)
      [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof]).Has
      "lk_sf_mode_v_check_proof" (sfFinalMvCheckProofSpec L1Mod L2PlainMod semL2Plain ro) := by
  intro xs m Q X hs
  have hx0 : EnvXFree (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro) := by
    unfold sfCanonΓSyncPlain; exact foldFnEnv_xFree _ _ _ _
  have hSplit :
      [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof] =
      [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type] ++ [lk_sf_mode_v_check_proof] := rfl
  rw [hSplit, foldFnEnv_append ro (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro) hx0, foldFnEnv_cons]
  dsimp only [foldFnEnv, extendFnEnv]; rw [ite_eq_left (by decide)]
  exact ⟨rfl, rfl, hs⟩

/-- Unconditional `SpecMono` for the real compiled `lk_sf_nb_check_proof` spec. -/
theorem sfFinalNbCheckProofSpec_mono (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (bins : List VerifiedNativeBin) (ro : RoState) :
    SpecMono (sfFinalNbCheckProofSpec L1Mod L2PlainMod semL2Plain bins ro) :=
  fun _ m _ _ _ _ h hi => wpRoInd_mono hi (fun _ _ _ _ hF => False.elim hF) _ m h

/-- Unconditional `Env.Has` membership of `sfFinalNbCheckProofSpec` in the canonical NativeBin
`nbPreCbGates` environment consumed by `#68`'s `lkSfNativeBinCb_satisfies_accelCbTotalSafe`! -/
theorem sfFinalNbCheckProof_has_compiled (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (bins : List VerifiedNativeBin) (ro : RoState) :
    (foldFnEnv ro (lkSfNativeBinsCodeSpec ro bins)
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreCbGates).Has
      "lk_sf_nb_check_proof" (sfFinalNbCheckProofSpec L1Mod L2PlainMod semL2Plain bins ro) := by
  intro xs m Q X hs
  have hx0 : EnvXFree (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) := by
    unfold sfCanonΓplain; exact foldFnEnv_xFree _ _ _ _
  have hSplit : nbPreCbGates =
      sfFinalNbPreCheckProofFns ++ lk_sf_nb_check_proof :: sfFinalNbPostCheckProofFns := by
    unfold nbPreCbGates nbPreRunBin nbPreAllocWork sfFinalNbPreCheckProofFns
      sfFinalNbPostCheckProofFns
    simp [List.append_assoc]
  rw [hSplit, foldFnEnv_append ro (lkSfNativeBinsCodeSpec ro bins) hx0, foldFnEnv_cons,
    foldFnEnv_eq_of_not_mem (by decide :
      "lk_sf_nb_check_proof" ∉ sfFinalNbPostCheckProofFns.map Fn.name)]
  dsimp only [extendFnEnv]; rw [ite_eq_left (by decide)]
  exact ⟨rfl, rfl, hs⟩

/-- Direct `#83 + #91` compiled total-safety theorem on `sfFinalMvCheckProofSpec` (`werr0 := 0#32`):
wires `#83`'s `lk_sf_mode_v_check_proof_compiled_total_safe` directly onto the canonical compiled
Mode-V proof-gate spec using `sfTcCoreTotalSafe_of_tcTotalTerm_and_glue`! -/
theorem sfFinalMvCheckProofSpec_total_safe_of_tc_and_glue
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe
      (sfTcCoreTotalSafe_of_tcTotalTerm_and_glue tc4 addIndGlue).S_tcIsDefEq rt)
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
      "lk_tc_check" (sfTcCoreTotalSafe_of_tcTotalTerm_and_glue tc4 addIndGlue).S_tcCheck)
    (hDeq : (sfFinalMvCheckProofPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_tc_is_def_eq" (sfTcCoreTotalSafe_of_tcTotalTerm_and_glue tc4 addIndGlue).S_tcIsDefEq)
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
    (sfTcCoreTotalSafe_of_tcTotalTerm_and_glue tc4 addIndGlue)
    hDeqPost hEqM hEqSafe hMkExp hFp hSync hMal hFree hTcInit hTcDest hNil hChk hDeq hDec
    hrtNe hEnv hMvTc hCw hCs hProg hIn hPrf hRPn hRIn hRPrf hm hQ

/-- Direct `#83 + #91` compiled total-safety theorem on `sfFinalNbCheckProofSpec` (`werr0 := 0#32`):
wires `#83`'s `lk_sf_nb_check_proof_compiled_total_safe` directly onto the canonical compiled
NativeBin proof-gate spec using `sfTcCoreTotalSafe_of_tcTotalTerm_and_glue`! -/
theorem sfFinalNbCheckProofSpec_total_safe_of_tc_and_glue
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {bins : List VerifiedNativeBin} {ro : RoState} {rt : BitVec 64}
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe
      (sfTcCoreTotalSafe_of_tcTotalTerm_and_glue tc4 addIndGlue).S_tcIsDefEq rt)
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
      "lk_tc_check" (sfTcCoreTotalSafe_of_tcTotalTerm_and_glue tc4 addIndGlue).S_tcCheck)
    (hDeq : (sfFinalNbCheckProofPreEnv L1Mod L2PlainMod semL2Plain bins ro).Has
      "lk_tc_is_def_eq" (sfTcCoreTotalSafe_of_tcTotalTerm_and_glue tc4 addIndGlue).S_tcIsDefEq)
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
    (sfTcCoreTotalSafe_of_tcTotalTerm_and_glue tc4 addIndGlue)
    hDeqPost hEqM hEqSafe hMkExp hFp hSync hMal hFree hTcInit hTcDest hNil hChk hDeq hDec
    hidx hrtNe hEnv hMvTc hSh hSba hRSba hZba hRZba hB0 hB1 hPrf hRB0 hRB1 hRPrf hm hQ

/-- Minimal Mode-V proof-gate safety obligation directly on `sfFinalMvCheckProofSpec` (eliminating
`S_mvChkPrf`, `hMvCpM`, and `hMvChkPrfHas` unconditionally!). -/
abbrev SfFinalMvProofSafeHyp (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) (pExec rt : BitVec 64) : Prop :=
  ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
      (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
    blk ≠ 0#64 → 1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
    SfModeVBlobSafeMeta mvM →
    SfModeVCheckProofSafe (sfFinalMvCheckProofSpec L1Mod L2PlainMod semL2Plain ro)
      rt blk rsl ev roH pm cw cs pins np pExec pes mvM

/-- Minimal Kissat (`[bvSolveVerifiedBin]`) NativeBin proof-gate safety obligation directly on
`sfFinalNbCheckProofSpec` (eliminating `S_nbChkPrf`, `hNbCpM`, and `hNbChkPrfHas`
unconditionally!). -/
abbrev SfFinalNbProofSafeHyp (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) (rt : BitVec 64) : Prop :=
  ∀ (cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64)
      (pes : List PinEntryTuple) (mvM : UnivModeVBlob) (rsl ev roH pm cw cs : BitVec 64),
    SfNativeBinCheckProofSafe [bvSolveVerifiedBin]
      (sfFinalNbCheckProofSpec L1Mod L2PlainMod semL2Plain [bvSolveVerifiedBin] ro)
      rt cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H pes mvM rsl ev roH pm cw cs

/-- Construct `#85`'s `SfSafeSnapProofGateSlot` directly from the two canonical compiled proof-gate
safety obligations, discharging all `6` `S`/`SpecMono`/`.Has` fields unconditionally! -/
@[expose] def sfFinalProofGateSlot_of_compiled
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (ro : RoState) (pExec rt : BitVec 64)
    (hMvSafe : SfFinalMvProofSafeHyp L1Mod L2PlainMod semL2Plain ro pExec rt)
    (hNbSafe : SfFinalNbProofSafeHyp L1Mod L2PlainMod semL2Plain ro rt) :
    SfSafeSnapProofGateSlot
      (foldFnEnv ro (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
        (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro)
        [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof])
      (foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
        (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreCbGates)
      [bvSolveVerifiedBin] pExec rt where
  S_mvChkPrf := sfFinalMvCheckProofSpec L1Mod L2PlainMod semL2Plain ro
  hMvCpM := sfFinalMvCheckProofSpec_mono L1Mod L2PlainMod semL2Plain ro
  hMvChkPrfHas := sfFinalMvCheckProof_has_compiled L1Mod L2PlainMod semL2Plain ro
  hMvProofSafe := hMvSafe
  S_nbChkPrf := sfFinalNbCheckProofSpec L1Mod L2PlainMod semL2Plain [bvSolveVerifiedBin] ro
  hNbCpM := sfFinalNbCheckProofSpec_mono L1Mod L2PlainMod semL2Plain [bvSolveVerifiedBin] ro
  hNbChkPrfHas :=
    sfFinalNbCheckProof_has_compiled L1Mod L2PlainMod semL2Plain [bvSolveVerifiedBin] ro
  hNbProofSafe := hNbSafe

/-! ## 4. Master Convergence Builder (`sfSafeSnap3Slots_of_lower_and_updQuot`) -/

/-- Exact Mode-V split-body hook-step obligation on `sfFinalDeclSpec`, parameterized by BOTH
discharged oracles (`SfSnapPlainRunOracle` from `#65 + #76 + #80 + #83` and
`SfSnapModeVAccelOracle` from `#68 + #83`). -/
abbrev SfFinalModeVHookHyp
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) (ra : SfSnapRoAddrs ro) {rt : BitVec 64}
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt) : Prop :=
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
        (sfFinalDeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro updQuot)
        rt envRaw stRaw declPtr d restRoots →
      lkCps (sfFinalDeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro updQuot)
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

/-- **Master Wave-E6 Final Convergence Builder (`sfSafeSnap3Slots_of_lower_and_updQuot`):**
plugs `#83 SafeAddIndGlue` directly into `#91 SafeSnapTcTotal` + `#76 LeafTotalSafe` +
`#85 SnapSafePrep` to inhabit `#85`'s exact `SfSafeSnap3Slots` with `@[expose]` transparency
(`.declSpec = sfFinalDeclSpec ... updQuot` by `rfl`!)! -/
@[expose] def sfSafeSnap3Slots_of_lower_and_updQuot
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64}
    (tc4 : SfSnapTc4RecBridge L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (addIndGlue : SfFinalAddIndGlueSlot L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (updQuot : SfAddDeclLeafUpdQuotSlot (sfCanonΓL1 lkSfRtLiveMod ro) rt)
    (hModeVHook : SfFinalModeVHookHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra updQuot)
    (hMvSafe : SfFinalMvProofSafeHyp L1Mod L2PlainMod semL2Plain ro ra.pExec rt)
    (hNbSafe : SfFinalNbProofSafeHyp L1Mod L2PlainMod semL2Plain ro rt) :
    SfSafeSnap3Slots L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro ra rt where
  hLeaf := sfFinalLeafSlot ro hndRt updQuot
  hTcCore :=
    { plain := sfTcCoreTotalSafe_of_tcTotalTerm_and_glue tc4 addIndGlue
      hModeVHook := hModeVHook }
  hProofGate := sfFinalProofGateSlot_of_compiled ro ra.pExec rt hMvSafe hNbSafe

end

/-! ## 5. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfFinalLeafSlot
#assert_std3 sfFinalDeclSpec
#assert_std3 SfFinalAddIndGlueSlot
#assert_std3 sfAddIndSafeSlot_of_glue
#assert_std3 sfTcCoreTotalSafe_of_tcTotalTerm_and_glue
#assert_std3 sfFinalMvCheckProofPreEnv
#assert_std3 sfFinalMvCheckProofSpec
#assert_std3 sfFinalNbPreCheckProofFns
#assert_std3 sfFinalNbPostCheckProofFns
#assert_std3 sfFinalNbCheckProofPreEnv
#assert_std3 sfFinalNbCheckProofSpec
#assert_std3 sfFinalMvCheckProofSpec_mono
#assert_std3 sfFinalMvCheckProof_has_compiled
#assert_std3 sfFinalNbCheckProofSpec_mono
#assert_std3 sfFinalNbCheckProof_has_compiled
#assert_std3 sfFinalMvCheckProofSpec_total_safe_of_tc_and_glue
#assert_std3 sfFinalNbCheckProofSpec_total_safe_of_tc_and_glue
#assert_std3 SfFinalMvProofSafeHyp
#assert_std3 SfFinalNbProofSafeHyp
#assert_std3 sfFinalProofGateSlot_of_compiled
#assert_std3 SfFinalModeVHookHyp
#assert_std3 sfSafeSnap3Slots_of_lower_and_updQuot

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapFinalBase
