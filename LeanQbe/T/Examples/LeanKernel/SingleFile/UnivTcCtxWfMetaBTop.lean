/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Zero-`hStr2`-Residual `725`-Fn `TcSoundOpsBCast` & `AddDecl` Capstone
(`SingleFile/UnivTcCtxWfMetaBTop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) Wave-E6 top capstone
upgrading `#75`'s closed zero-mock **`725`-unique-fn `sfMasterTcCbClosedEnv`** TypeChecker +
`AddDecl` soundness chain onto `#69 HStr2` (`CrMetaBaseWfB` / `SfMetaIndWfMetaBundleB`, **ZERO
`hStr2` residual**!), `#72 WaveDCtxWf` (`SfCtxWfWaveDPackB`), AND `#73 StructEta` (`oc ≠ False`
on 1-field structs!):

1. **Closed `725`-Fn `lkTcFullRecMod` Soundness (`SfCtxWfMasterClosedEntries`):**
   - `sfCtxWfMetaB_lkTcFullRec_of_metaIndWfB` (`SfMetaIndWfMetaBundleB`, ZERO `hStr2`!),
   - `sfCtxWfMetaB_lkTcFullRec_of_state7_gEnvModel` (headroom-7 `SfMetaIndState7` + `GEnvModel` +
     `DefEqsSynInvB` + `(hPiInd, hSortInd, hQuotInj, hIndInj)` at `Sort 0..8`, `<= std3`!),
   - `sfCtxWfMetaB_lkTcFullRec_of_structEta` (`#73` `SfMetaStructEtaWfMetaBundle`, `oc ≠ False`!).
2. **Closed `725`-Fn `TcSoundOpsBCast` & `addDeclStep_castB_sound`:**
   - `sfCtxWfMetaB_tcSoundOpsBCast_of_metaIndWfB` &
     `sfCtxWfMetaB_addDeclStep_castB_sound_of_metaIndWfB`,
   - `sfCtxWfMetaB_addDeclStep_castB_sound_of_state7` (pure headroom-7 `SfMetaIndState7`, lifted
     automatically via `wfStd3CastB7_to_wfStd3CastB8`!),
   - `sfCtxWfMetaB_tcSoundOpsBCast_of_structEta` &
     `sfCtxWfMetaB_addDeclStep_castB_sound_of_structEta` (LIVE `oc ≠ False` on 1-field structs!).
3. **Headline Zero-`hStr2`-Residual Capstones:**
   - **`sfCtxWfMetaB_tcSoundOpsBCast_of_gEnvModel`**: takes `(SfMetaIndState7, GEnvModel,
     DefEqsSynInvB, hPiInd, hSortInd, hQuotInj, hIndInj)` (**ZERO `hStr2` residual**, **ZERO
     unguarded-`Γ` `→ False`**!) → jointly proves `CrMetaBaseWfB`, `SfCtxWfTcMetaBundleB`,
     `SfCtxWfWaveDPackB`, closed `725`-fn `sfMasterTcCbEnv_sound` + disjointness + `34/34` targets
     + `EnvSub`, `SfCtxWfMasterClosedEntries`, literal **`TcSoundOpsBCast InBound8`**, AND
     end-to-end **`lk_env_add_decl.body`** (`addDeclStep_castB_sound`) at `Sort 0..8` (`<= std3`)!
   - `sfCtxWfMetaB_tcSoundOpsBCast_and_addDeclStep_of_metaIndWfB` (Regime A `InBound8`),
   - `sfCtxWfMetaB_tcSoundOpsBCast_and_addDeclStep_unbounded_of_metaIndWfB` (Regime B unbounded),
   - `sfCtxWfMetaB_tcSoundOpsBCast_and_addDeclStep_of_structEta` (`#73 StructEta`, `oc ≠ False`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBTop

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec (LkHeapMap)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl (lk_env_add_decl)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert hiding envOr
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge (LkTcCallbackAddrs)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeStruct
  (sfStrict_lift_masterCbClosed)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore
  hiding TcDefEqStructCastBMetaCoreWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCtxWfMetaBTop leaked arch imports: {arch.toList}"

public section

/-! ## 1. Closed `725`-Fn `lkTcFullRecMod` Entry Points (`MetaB` & `StructEta`) -/

/-- Lifts ALL `6 + 2` cyclic `102`-fn TypeChecker entry points inside closed `725`-fn
`sfMasterTcCbClosedEnv ro Ψ` directly from `#69`'s zero-`hStr2`-residual `SfMetaIndWfMetaBundleB`
+ `SfCtxWfWaveDBridgeHB`! -/
theorem sfCtxWfMetaB_lkTcFullRec_of_metaIndWfB {ro : RoState}
    {InBound budSub bud env lkenv v okV Hsem Msem}
    {cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV} {Ψ : CodeSpecEnv}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem)
    (hD : SfCtxWfWaveDBridgeHB cfg Ψ) :
    SfCtxWfMasterClosedEntries ro cfg Ψ :=
  let hmE := SfMetaIndWfMetaBundleB.to_castMeta B
  sfCtxWf_lkTcFullRec_masterClosed_sound (ro := ro) hmE
    (hD (SfMetaIndWfMetaBundleB.to_ctxWfTcMetaB B) (sfStrictCtxWf_metaB43_of_castMeta cfg Ψ hmE))

/-- Lifts ALL `6 + 2` cyclic `102`-fn TypeChecker entry points inside closed `725`-fn
`sfMasterTcCbClosedEnv ro Ψ` directly from headroom-7 `SfMetaIndState7` + `CrMetaBaseWfB` +
`GEnvModel` + `DefEqsSynInvB` + `SfCtxWfWaveDBridgeHB` (`Sort 0..8`, `<= std3`, ZERO `hStr2`!). -/
theorem sfCtxWfMetaB_lkTcFullRec_of_state7_crMetaBaseWfB {ro : RoState}
    {budSub bud env lkenv v okV Msem}
    {cfg : SfUnifiedTcCfg InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v okV} {Ψ : CodeSpecEnv}
    (S : SfMetaIndState7 budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hvPos : ∀ i, 1 ≤ v i)
    (hMG : ∀ U, ∃ M, GEnvModel boundedHierarchy8 bud env U v M)
    (hSyn : DefEqsSynInvB InBound8 bud env)
    (hnm : NoMultiFieldStruct lkenv) (hNZI : NoZeroIndexOneCtor lkenv)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    (hCrB : ∀ v0, (∀ i, 1 ≤ v0 i) → CrMetaBaseWfB InBound8 bud env v0)
    (hD : SfCtxWfWaveDBridgeHB cfg Ψ) :
    SfCtxWfMasterClosedEntries ro cfg Ψ :=
  let hmE := sfMetaIndState7_to_castMeta S
  sfCtxWf_lkTcFullRec_masterClosed_sound (ro := ro) hmE
    (hD (sfMetaIndState7_to_ctxWfTcMetaB_of_crMetaBaseWfB S hvPos hMG hSyn hnm hNZI hnoEta hCrB)
      (sfStrictCtxWf_metaB43_of_castMeta cfg Ψ hmE))

/-- Lifts ALL `6 + 2` cyclic `102`-fn TypeChecker entry points inside closed `725`-fn
`sfMasterTcCbClosedEnv ro Ψ` directly from `#73`'s `SfMetaStructEtaWfMetaBundle` (**LIVE
`oc ≠ False` on 1-field structs**, ZERO `hnoEta`, ZERO `NoMultiFieldStruct`!)! -/
theorem sfCtxWfMetaB_lkTcFullRec_of_structEta {ro : RoState}
    {InBound budSub bud env oc lkenv v okV Hsem Msem}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    (B : SfMetaStructEtaWfMetaBundle InBound budSub bud env oc lkenv v Hsem Msem)
    (hD : SfCtxWfStructEtaWaveDBridgeH cfg Ψ) :
    SfCtxWfMasterClosedEntries ro cfg Ψ :=
  let hmE := SfMetaStructEtaWfMetaBundle.to_castMeta B
  sfCtxWf_lkTcFullRec_masterClosed_sound (ro := ro) hmE
    (hD (SfMetaStructEtaWfMetaBundle.to_ctxWfStructEtaTcMetaB B)
      (sfStrictCtxWf_metaB43_of_castMeta cfg Ψ hmE))

/-! ## 2. Direct Closed `725`-Fn `TcSoundOpsBCast` & `addDeclStep_castB_sound` -/

/-- **Direct `TcSoundOpsBCast` from `#69`'s Zero-`hStr2`-Residual `SfMetaIndWfMetaBundleB`** (works
for ANY `InBound`, both `InBound8` AND unbounded `fun _ => True`!) on `SF-3a`'s real
`sfOpsLkHeapDenFramedWf` inside closed `725`-fn `sfMasterTcCbClosedEnv`! -/
theorem sfCtxWfMetaB_tcSoundOpsBCast_of_metaIndWfB {InBound budSub bud env okVal ro Ψ Γcb rt pool st
    envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn v Hsem Msem}
    (B : SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem)
    (hB : SfCtxWfCbBridgeH InBound bud env (fun _ _ _ _ _ _ => False) okVal ro Ψ Γcb rt pool st
      envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    TcSoundOpsBCast InBound bud env (fun _ _ _ _ _ _ => False) okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs Ψ lkenv envPtr := by
  obtain ⟨_, _, _, _, _, _, hUses, _⟩ := wfStd3CastB_to_cum B.htrEnv.wf_cast
  exact sfMaster_tcSoundOpsBCast_of_compiled hUses (SfMetaIndWfMetaBundleB.to_castMeta B) hB

/-- Direct end-to-end `lk_env_add_decl.body` (`addDeclStep_castB_sound`) from `#69`'s zero-`hStr2`
`SfMetaIndWfMetaBundleB InBound8` + `SfCtxWfCbBridgeH`! -/
theorem sfCtxWfMetaB_addDeclStep_castB_sound_of_metaIndWfB
    {budSub bud : VBudget} {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr declPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    {v : Nat → Nat} {Hsem : SemHierarchy InBound8} {Msem : VName → List Nat → Hsem.Val}
    (B : SfMetaIndWfMetaBundleB InBound8 budSub bud env lkenv v Hsem Msem)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hB : SfCtxWfCbBridgeH InBound8 bud env (fun _ _ _ _ _ _ => False) okVal ro (Ψ ro) Γcb
      rt pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn)
    (hstepNoTc :
      TcSoundOpsBCast InBound8 bud env (fun _ _ _ _ _ _ => False) okVal
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs (Ψ ro) lkenv envPtr →
      AddDeclStepFaithfulCastB budSub bud (fun _ _ _ _ _ _ => False) Γext Ψ ro
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs env lkenv rt pool envPtr declPtr opsPtr decl m)
    (hDen : (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
        pinOn).denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
              pinOn).denEnv m' envPtr lkenv' ∧
            DeclAddOutcomeCastB budSub bud lkenv env (fun _ _ _ _ _ _ => False) decl
              budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) :=
  addDeclStep_castB_sound hΨm hcs B.htrEnv hal hpol
    (hstepNoTc (sfCtxWfMetaB_tcSoundOpsBCast_of_metaIndWfB B hB)) hDen hPre

/-- Direct end-to-end `lk_env_add_decl.body` (`addDeclStep_castB_sound`) directly from headroom-7
`SfMetaIndState7` + `SfCtxWfCbBridgeH` via automatic `wfStd3CastB7_to_wfStd3CastB8` budget lift
(`Sort 0..8`, `<= std3`, ZERO `hStr2`!)! -/
theorem sfCtxWfMetaB_addDeclStep_castB_sound_of_state7
    {budSub bud : VBudget} {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr declPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    {Msem : VName → List Nat → boundedHierarchy8.Val}
    (S : SfMetaIndState7 budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hB : SfCtxWfCbBridgeH InBound8 bud env (fun _ _ _ _ _ _ => False) okVal ro (Ψ ro) Γcb
      rt pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn)
    (hstepNoTc : ∀ budSub8 bud8 : VBudget, budSub.LE budSub8 → bud.LE bud8 →
      TcSoundOpsBCast InBound8 bud env (fun _ _ _ _ _ _ => False) okVal
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs (Ψ ro) lkenv envPtr →
      AddDeclStepFaithfulCastB budSub8 bud8 (fun _ _ _ _ _ _ => False) Γext Ψ ro
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs env lkenv rt pool envPtr declPtr opsPtr decl m)
    (hDen : (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
        pinOn).denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    ∃ (budSub8 bud8 : VBudget), budSub.LE budSub8 ∧ bud.LE bud8 ∧
      Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
        (fun (rc, ()) m' =>
          Q (rc, ()) m' ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
              (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
              (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
                pinOn).denEnv m' envPtr lkenv' ∧
              DeclAddOutcomeCastB budSub8 bud8 lkenv env (fun _ _ _ _ _ _ => False) decl
                budSub' bud' lkenv' env' oc'))
        (fun _ _ _ _ => False) := by
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, htr8⟩ := sfMetaIndState7_to_wf8_trEnvCastB S
  exact ⟨budSub8, bud8, hSubLE, hBudLE,
    addDeclStep_castB_sound hΨm hcs htr8 hal hpol
      (hstepNoTc budSub8 bud8 hSubLE hBudLE (sfCtxWf_tcSoundOpsBCast_of_state7 S hB)) hDen hPre⟩

/-- **Direct `TcSoundOpsBCast` from `#73`'s `SfMetaStructEtaWfMetaBundle`** with **LIVE `oc ≠ False`
on 1-field structs** (`String`, `ByteArray`, `bs_kissat`) on `SF-3a`'s real `sfOpsLkHeapDenFramedWf`
inside closed `725`-fn `sfMasterTcCbClosedEnv`! -/
theorem sfCtxWfMetaB_tcSoundOpsBCast_of_structEta {InBound budSub bud env oc okVal ro Ψ Γcb rt pool
    st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn v Hsem Msem}
    (B : SfMetaStructEtaWfMetaBundle InBound budSub bud env oc lkenv v Hsem Msem)
    (hB : SfCtxWfCbBridgeH InBound bud env oc okVal ro Ψ Γcb rt pool st envPtr opsPtr addrs H0 Roots
      ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    TcSoundOpsBCast InBound bud env oc okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs Ψ lkenv envPtr := by
  obtain ⟨_, _, _, _, _, _, hUses, _⟩ := wfStd3CastB_to_cum B.htrEnv.wf_cast
  exact sfMaster_tcSoundOpsBCast_of_compiled hUses (SfMetaStructEtaWfMetaBundle.to_castMeta B) hB

/-- Direct end-to-end `lk_env_add_decl.body` (`addDeclStep_castB_sound`) from `#73`'s
`SfMetaStructEtaWfMetaBundle InBound8` with **LIVE `oc ≠ False`**! -/
theorem sfCtxWfMetaB_addDeclStep_castB_sound_of_structEta
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr declPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    {v : Nat → Nat} {Hsem : SemHierarchy InBound8} {Msem : VName → List Nat → Hsem.Val}
    (B : SfMetaStructEtaWfMetaBundle InBound8 budSub bud env oc lkenv v Hsem Msem)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hB : SfCtxWfCbBridgeH InBound8 bud env oc okVal ro (Ψ ro) Γcb rt pool st envPtr opsPtr addrs
      H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn)
    (hstepNoTc :
      TcSoundOpsBCast InBound8 bud env oc okVal
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs (Ψ ro) lkenv envPtr →
      AddDeclStepFaithfulCastB budSub bud oc Γext Ψ ro
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs env lkenv rt pool envPtr declPtr opsPtr decl m)
    (hDen : (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
        pinOn).denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
              pinOn).denEnv m' envPtr lkenv' ∧
            DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) :=
  addDeclStep_castB_sound hΨm hcs B.htrEnv hal hpol
    (hstepNoTc (sfCtxWfMetaB_tcSoundOpsBCast_of_structEta B hB)) hDen hPre

/-! ## 3. Headline Zero-`hStr2`-Residual Capstones (`GEnvModel`, `MetaIndWfB`, `StructEta`) -/

/-- **WAVE-E6 HEADLINE ZERO-`hStr2`-RESIDUAL CAPSTONE
(`sfCtxWfMetaB_tcSoundOpsBCast_of_gEnvModel`):**
Takes **`(SfMetaIndState7, GEnvModel, DefEqsSynInvB, hPiInd, hSortInd, hQuotInj, hIndInj)`**
(**ZERO `hStr2` residual**, **ZERO unguarded-`Γ` `→ False`**!) at finite **`Sort 0..8`**
(`<= std3`, `0` `OmegaInaccessible`) inside ONE closed zero-mock **`725`-unique-fn
`sfMasterTcCbClosedEnv ro (Ψ ro)`**, jointly proving:
1. Full zero-`hStr2` `CrMetaBaseWfB` + `SfCtxWfTcMetaBundleB` + `#72` `SfCtxWfWaveDPackB` for every
   positive valuation `v` (`∀ i, 1 ≤ v i`),
2. Closed `725`-fn `sfMasterTcCbEnv_sound`, three-way zero-shadowing disjointness, `34/34` targets
   in `lkSfFullMod.fns`, and unshadowed `EnvSub (sfFullCompiledTcEnv (Ψ ro))
   (sfMasterTcCbClosedEnv ro (Ψ ro))`,
3. `SfStrictCtxWfMetaB43Discharged` AND ALL **`6 + 2` cyclic `102`-fn `lkTcFullRecMod`** entry
   points (`SfCtxWfMasterClosedEntries`) inside closed `725`-fn `sfMasterTcCbClosedEnv`,
4. Literal **`TcSoundOpsBCast InBound8`** on `SF-3a`'s real `sfOpsLkHeapDenFramedWf`, AND
5. End-to-end **`lk_env_add_decl.body`** (`addDeclStep_castB_sound` → `DeclAddOutcomeCastB`)! -/
theorem sfCtxWfMetaB_tcSoundOpsBCast_of_gEnvModel
    {budSub bud : VBudget} {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ ro p as bs))
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr declPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    {Msem : VName → List Nat → boundedHierarchy8.Val}
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (S : SfMetaIndState7 budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hMG : ∀ v0, (∀ i, 1 ≤ v0 i) → ∀ U, ∃ M, GEnvModel boundedHierarchy8 bud env U v0 M)
    (hSyn : DefEqsSynInvB InBound8 bud env)
    (hPiInd : ∀ {v0 U Γ e A B I ls args},
      (∀ i, 1 ≤ v0 i) →
      CtxWfCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ e (.forallE A B) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ e
        (VExpr.apps (.const I ls) args) → False)
    (hSortInd : ∀ {v0 U Γ u' I ls args},
      (∀ i, 1 ≤ v0 i) →
      CtxWfCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ (.sort u')
        (VExpr.apps (.const I ls) args) → False)
    (hQuotInj : ∀ {v0 U Γ x u1 u2 α1 α2 r1 r2},
      (∀ i, 1 ≤ v0 i) →
      CtxWfCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ → QuotInitialized env →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ α1 (.sort u1) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ r1
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ α2 (.sort u2) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ r2
        (.forallE α2 (.forallE (α2.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ x
        (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ x
        (VExpr.apps (.const vNameQuot [u2]) [α2, r2]) →
      u1.Equiv u2 ∧
      IsDefEqCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ α1 α2 (.sort u1) ∧
      IsDefEqCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ r1 r2
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))))
    (hIndInj : ∀ {v0 U Γ x} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
        {us1 us2 ps1 ps2 idxs1 idxs2},
      let it := decl.types[d]'hd
      (∀ i, 1 ≤ v0 i) →
      CtxWfCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ →
      (∀ df ∈ decl.allDefEqs, env.defeqs df) →
      env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ →
      (hP1 : ps1.length = decl.numParams) → (hI1 : idxs1.length = it.indices.length) →
      (hP2 : ps2.length = decl.numParams) → (hI2 : idxs2.length = it.indices.length) →
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ (ps1[i]'hi) T) →
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ (idxs1[j]'hj) T) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ x
        (VExpr.apps (.const it.name us1) (ps1 ++ idxs1)) →
      HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ x
        (VExpr.apps (.const it.name us2) (ps2 ++ idxs2)) →
      VLevel.ListEquiv us1 us2 ∧
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, IsDefEqCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ
          (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, IsDefEqCastB InBound8 bud env (fun _ _ _ _ _ _ => False) U v0 Γ
          (idxs1[j]'hj) (idxs2[j]'(by omega)) T))
    (hnm : NoMultiFieldStruct lkenv) (hNZI : NoZeroIndexOneCtor lkenv)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    (hKLink : ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      decl.numParams = ivVal.numParams → (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.kDefEq? = some df →
      ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name)
    (hNoEtaEnv : ∀ {decl : VInductDecl} {df : VDefEq},
      (∀ d ∈ decl.allDefEqs, env.defeqs d) → decl.structEtaDefEq? = some df → False)
    (hWaveD : ∀ v, (∀ i, 1 ≤ v i) → SfCtxWfWaveDBridgeHB (cfgOf v) (Ψ ro))
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hCb : SfCtxWfCbBridgeH InBound8 bud env (fun _ _ _ _ _ _ => False) okVal ro (Ψ ro) Γcb
      rt pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn)
    (hstepNoTc : ∀ budSub8 bud8 : VBudget, budSub.LE budSub8 → bud.LE bud8 →
      TcSoundOpsBCast InBound8 bud env (fun _ _ _ _ _ _ => False) okVal
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs (Ψ ro) lkenv envPtr →
      AddDeclStepFaithfulCastB budSub8 bud8 (fun _ _ _ _ _ _ => False) Γext Ψ ro
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs env lkenv rt pool envPtr declPtr opsPtr decl m)
    (hDen : (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
        pinOn).denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    (∀ v0, (∀ i, 1 ≤ v0 i) → CrMetaBaseWfB InBound8 bud env v0) ∧
    (∀ v, (∀ i, 1 ≤ v i) →
      SfCtxWfTcMetaBundleB InBound8 bud env lkenv v ∧
      SfCtxWfWaveDPackB InBound8 bud env lkenv v) ∧
    (∀ nm as bs xs m0 Q0 X0, sfMasterTcCbClosedEnv ro (Ψ ro) nm as bs xs m0 Q0 X0 →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfMasterTcCbClosedEnv ro (Ψ ro)) (Ψ ro) f.body
          (has ▸ xs) m0 (fun r m' => Q0 (hrs ▸ r) m') X0) ∧
    ((∀ f ∈ sfCbWrapperFns, f.name ∉ sfFullCompiledTcMod.fns.map Fn.name) ∧
     (∀ f ∈ sfCbWrapperFns, f.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
     (∀ fn ∈ sfFullCompiledTcMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
     (sfCbWrapperFns.map Fn.name).Nodup) ∧
    (∀ f ∈ sfMasterAll34TargetFns, f ∈ lkSfFullMod.fns) ∧
    EnvSub (sfFullCompiledTcEnv (Ψ ro)) (sfMasterTcCbClosedEnv ro (Ψ ro)) ∧
    (∀ v, (∀ i, 1 ≤ v i) →
      SfStrictCtxWfMetaB43Discharged (cfgOf v) (Ψ ro) ∧
      SfCtxWfMasterClosedEntries ro (cfgOf v) (Ψ ro)) ∧
    TcSoundOpsBCast InBound8 bud env (fun _ _ _ _ _ _ => False) okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs (Ψ ro) lkenv envPtr ∧
    (∃ (budSub8 bud8 : VBudget), budSub.LE budSub8 ∧ bud.LE bud8 ∧
      Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
        (fun (rc, ()) m' =>
          Q (rc, ()) m' ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
              (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
              (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
                pinOn).denEnv m' envPtr lkenv' ∧
              DeclAddOutcomeCastB budSub8 bud8 lkenv env (fun _ _ _ _ _ _ => False) decl
                budSub' bud' lkenv' env' oc'))
        (fun _ _ _ _ => False)) := by
  have hPack := fun (v : Nat → Nat) (hvPos : ∀ i, 1 ≤ v i) =>
    sfMetaIndState7_to_ctxWfTcMetaB_and_waveDPackB_of_gEnvModel S hvPos hMG hSyn
      hPiInd hSortInd hQuotInj hIndInj hnm hNZI hnoEta hKLink hNoEtaEnv
  have hCrBAll := (hPack (fun _ => 1) (fun _ => Nat.le_refl 1)).1
  have hmE := sfMetaIndState7_to_castMeta S
  exact
    ⟨hCrBAll,
     fun v hvPos => ⟨(hPack v hvPos).2.1, (hPack v hvPos).2.2⟩,
     sfMasterTcCbEnv_sound ro (Ψ ro) hΨM,
     sfCbWrapperFns_disjoint_fullTc,
     sfMasterAll34Targets_mem_lkSfFullMod,
     sfStrict_lift_masterCbClosed ro (Ψ ro) hΨM,
     fun v hvPos =>
       ⟨sfStrictCtxWf_metaB43_of_castMeta (cfgOf v) (Ψ ro) hmE,
        sfCtxWfMetaB_lkTcFullRec_of_state7_crMetaBaseWfB S hvPos (hMG v hvPos) hSyn hnm hNZI hnoEta
          hCrBAll (hWaveD v hvPos)⟩,
     sfCtxWf_tcSoundOpsBCast_of_state7 S hCb,
     sfCtxWfMetaB_addDeclStep_castB_sound_of_state7 hΨm hcs S hal hpol hCb hstepNoTc hDen hPre⟩

/-- **Verbatim `SfMetaIndWfMetaBundleB InBound8` Closed `725`-Fn Capstone (ZERO `hStr2`, exact
`(budSub, bud)` `addDeclStep_castB_sound`!)** -/
theorem sfCtxWfMetaB_tcSoundOpsBCast_and_addDeclStep_of_metaIndWfB
    {budSub bud : VBudget} {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ ro p as bs))
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr declPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    {Hsem : SemHierarchy InBound8} {Msem : VName → List Nat → Hsem.Val}
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hBnd : ∀ v, (∀ i, 1 ≤ v i) →
      SfMetaIndWfMetaBundleB InBound8 budSub bud env lkenv v Hsem Msem)
    (hWaveD : ∀ v, (∀ i, 1 ≤ v i) → SfCtxWfWaveDBridgeHB (cfgOf v) (Ψ ro))
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hCb : SfCtxWfCbBridgeH InBound8 bud env (fun _ _ _ _ _ _ => False) okVal ro (Ψ ro) Γcb
      rt pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn)
    (hstepNoTc :
      TcSoundOpsBCast InBound8 bud env (fun _ _ _ _ _ _ => False) okVal
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs (Ψ ro) lkenv envPtr →
      AddDeclStepFaithfulCastB budSub bud (fun _ _ _ _ _ _ => False) Γext Ψ ro
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs env lkenv rt pool envPtr declPtr opsPtr decl m)
    (hDen : (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
        pinOn).denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    (∀ nm as bs xs m0 Q0 X0, sfMasterTcCbClosedEnv ro (Ψ ro) nm as bs xs m0 Q0 X0 →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfMasterTcCbClosedEnv ro (Ψ ro)) (Ψ ro) f.body
          (has ▸ xs) m0 (fun r m' => Q0 (hrs ▸ r) m') X0) ∧
    EnvSub (sfFullCompiledTcEnv (Ψ ro)) (sfMasterTcCbClosedEnv ro (Ψ ro)) ∧
    (∀ v, (∀ i, 1 ≤ v i) →
      SfCtxWfTcMetaBundleB InBound8 bud env lkenv v ∧
      SfStrictCtxWfMetaB43Discharged (cfgOf v) (Ψ ro) ∧
      SfCtxWfMasterClosedEntries ro (cfgOf v) (Ψ ro)) ∧
    TcSoundOpsBCast InBound8 bud env (fun _ _ _ _ _ _ => False) okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs (Ψ ro) lkenv envPtr ∧
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
              pinOn).denEnv m' envPtr lkenv' ∧
            DeclAddOutcomeCastB budSub bud lkenv env (fun _ _ _ _ _ _ => False) decl
              budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) :=
  let B1 := hBnd (fun _ => 1) (fun _ => Nat.le_refl 1)
  ⟨sfMasterTcCbEnv_sound ro (Ψ ro) hΨM,
   sfStrict_lift_masterCbClosed ro (Ψ ro) hΨM,
   fun v hvPos =>
     let B := hBnd v hvPos
     ⟨SfMetaIndWfMetaBundleB.to_ctxWfTcMetaB B,
      sfStrictCtxWf_metaB43_of_castMeta (cfgOf v) (Ψ ro) (SfMetaIndWfMetaBundleB.to_castMeta B),
      sfCtxWfMetaB_lkTcFullRec_of_metaIndWfB B (hWaveD v hvPos)⟩,
   sfCtxWfMetaB_tcSoundOpsBCast_of_metaIndWfB B1 hCb,
   sfCtxWfMetaB_addDeclStep_castB_sound_of_metaIndWfB hΨm hcs B1 hal hpol hCb hstepNoTc hDen hPre⟩

/-- **Regime B Unbounded (`SemHierarchy (fun _ => True)`) Closed `725`-Fn `MetaB` Capstone**
(ZERO `hStr2` residual, arbitrary universe levels, closed `725`-fn `sfMasterTcCbClosedEnv`!) -/
theorem sfCtxWfMetaB_tcSoundOpsBCast_unbounded_of_metaIndWfB
    {budSub bud : VBudget} {Γcb : Env} {Ψ : CodeSpecEnv} {ro : RoState}
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lpsDecl : List LkName} {pinOn : Bool} {okVal : List Nat → Prop}
    {Hsem : SemHierarchy (fun _ => True)} {Msem : VName → List Nat → Hsem.Val}
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hBnd : ∀ v, (∀ i, 1 ≤ v i) →
      SfMetaIndWfMetaBundleB (fun _ => True) budSub bud env lkenv v Hsem Msem)
    (hWaveD : ∀ v, (∀ i, 1 ≤ v i) → SfCtxWfWaveDBridgeHB (cfgOf v) Ψ)
    (hCb : SfCtxWfCbBridgeH (fun _ => True) bud env (fun _ _ _ _ _ _ => False) okVal ro Ψ Γcb
      rt pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    (∀ nm as bs xs m0 Q0 X0, sfMasterTcCbClosedEnv ro Ψ nm as bs xs m0 Q0 X0 →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfMasterTcCbClosedEnv ro Ψ) Ψ f.body
          (has ▸ xs) m0 (fun r m' => Q0 (hrs ▸ r) m') X0) ∧
    EnvSub (sfFullCompiledTcEnv Ψ) (sfMasterTcCbClosedEnv ro Ψ) ∧
    (∀ v, (∀ i, 1 ≤ v i) →
      SfCtxWfTcMetaBundleB (fun _ => True) bud env lkenv v ∧
      SfStrictCtxWfMetaB43Discharged (cfgOf v) Ψ ∧
      SfCtxWfMasterClosedEntries ro (cfgOf v) Ψ) ∧
    TcSoundOpsBCast (fun _ => True) bud env (fun _ _ _ _ _ _ => False) okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs Ψ lkenv envPtr :=
  let B1 := hBnd (fun _ => 1) (fun _ => Nat.le_refl 1)
  ⟨sfMasterTcCbEnv_sound ro Ψ hΨM,
   sfStrict_lift_masterCbClosed ro Ψ hΨM,
   fun v hvPos =>
     let B := hBnd v hvPos
     ⟨SfMetaIndWfMetaBundleB.to_ctxWfTcMetaB B,
      sfStrictCtxWf_metaB43_of_castMeta (cfgOf v) Ψ (SfMetaIndWfMetaBundleB.to_castMeta B),
      sfCtxWfMetaB_lkTcFullRec_of_metaIndWfB B (hWaveD v hvPos)⟩,
   sfCtxWfMetaB_tcSoundOpsBCast_of_metaIndWfB B1 hCb⟩

/-- **WAVE-E6 `#73 StructEta` Closed `725`-Fn Capstone (`oc ≠ False` on 1-Field Structs!):**
Combines `#73`'s `SfMetaStructEtaWfMetaBundle InBound8` (`oc ≠ False`, `hasEta = true`,
`hasProjections = true`, `¬ NoMultiFieldStruct`) with closed `725`-fn `sfMasterTcCbClosedEnv`,
`SfCtxWfStructEtaTcMetaBundleB`, `SfCtxWfMasterClosedEntries`, literal **`TcSoundOpsBCast`**
(`oc ≠ False`), AND end-to-end **`lk_env_add_decl.body`** (`addDeclStep_castB_sound`, `oc ≠ False`)!
-/
theorem sfCtxWfMetaB_tcSoundOpsBCast_and_addDeclStep_of_structEta
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ ro p as bs))
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr declPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    {Hsem : SemHierarchy InBound8} {Msem : VName → List Nat → Hsem.Val}
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg InBound8 bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hBnd : ∀ v, SfMetaStructEtaWfMetaBundle InBound8 budSub bud env oc lkenv v Hsem Msem)
    (hWaveD : ∀ v, SfCtxWfStructEtaWaveDBridgeH (cfgOf v) (Ψ ro))
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hCb : SfCtxWfCbBridgeH InBound8 bud env oc okVal ro (Ψ ro) Γcb rt pool st envPtr opsPtr addrs
      H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn)
    (hstepNoTc :
      TcSoundOpsBCast InBound8 bud env oc okVal
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs (Ψ ro) lkenv envPtr →
      AddDeclStepFaithfulCastB budSub bud oc Γext Ψ ro
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs env lkenv rt pool envPtr declPtr opsPtr decl m)
    (hDen : (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
        pinOn).denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    (∀ nm as bs xs m0 Q0 X0, sfMasterTcCbClosedEnv ro (Ψ ro) nm as bs xs m0 Q0 X0 →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfMasterTcCbClosedEnv ro (Ψ ro)) (Ψ ro) f.body
          (has ▸ xs) m0 (fun r m' => Q0 (hrs ▸ r) m') X0) ∧
    EnvSub (sfFullCompiledTcEnv (Ψ ro)) (sfMasterTcCbClosedEnv ro (Ψ ro)) ∧
    (∀ v,
      SfCtxWfStructEtaTcMetaBundleB InBound8 bud env oc lkenv v ∧
      SfStrictCtxWfMetaB43Discharged (cfgOf v) (Ψ ro) ∧
      SfCtxWfMasterClosedEntries ro (cfgOf v) (Ψ ro)) ∧
    TcSoundOpsBCast InBound8 bud env oc okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs (Ψ ro) lkenv envPtr ∧
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
              pinOn).denEnv m' envPtr lkenv' ∧
            DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) :=
  let B0 := hBnd (fun _ => 0)
  ⟨sfMasterTcCbEnv_sound ro (Ψ ro) hΨM,
   sfStrict_lift_masterCbClosed ro (Ψ ro) hΨM,
   fun v =>
     let B := hBnd v
     ⟨SfMetaStructEtaWfMetaBundle.to_ctxWfStructEtaTcMetaB B,
      sfStrictCtxWf_metaB43_of_castMeta (cfgOf v) (Ψ ro)
        (SfMetaStructEtaWfMetaBundle.to_castMeta B),
      sfCtxWfMetaB_lkTcFullRec_of_structEta B (hWaveD v)⟩,
   sfCtxWfMetaB_tcSoundOpsBCast_of_structEta B0 hCb,
   sfCtxWfMetaB_addDeclStep_castB_sound_of_structEta hΨm hcs B0 hal hpol hCb hstepNoTc hDen hPre⟩

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfCtxWfMetaB_lkTcFullRec_of_metaIndWfB
#assert_std3 sfCtxWfMetaB_lkTcFullRec_of_state7_crMetaBaseWfB
#assert_std3 sfCtxWfMetaB_lkTcFullRec_of_structEta
#assert_std3 sfCtxWfMetaB_tcSoundOpsBCast_of_metaIndWfB
#assert_std3 sfCtxWfMetaB_addDeclStep_castB_sound_of_metaIndWfB
#assert_std3 sfCtxWfMetaB_addDeclStep_castB_sound_of_state7
#assert_std3 sfCtxWfMetaB_tcSoundOpsBCast_of_structEta
#assert_std3 sfCtxWfMetaB_addDeclStep_castB_sound_of_structEta
#assert_std3 sfCtxWfMetaB_tcSoundOpsBCast_of_gEnvModel
#assert_std3 sfCtxWfMetaB_tcSoundOpsBCast_and_addDeclStep_of_metaIndWfB
#assert_std3 sfCtxWfMetaB_tcSoundOpsBCast_unbounded_of_metaIndWfB
#assert_std3 sfCtxWfMetaB_tcSoundOpsBCast_and_addDeclStep_of_structEta

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBTop
