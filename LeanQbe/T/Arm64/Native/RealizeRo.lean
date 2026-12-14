/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.RealizeRoCommon
public import LeanQbe.T.Arm64.Native.ByteSemRo
public import LeanQbe.T.Arm64.Native.AbiClean
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Arm64.AsmV2.CodeImageBridge

/-!
# AArch64 SLRO `.rodata` + `CallTable` + Open-Extern Realization (`Arm64.Native.RealizeRo`)

Strictly arch-isolated AArch64 realization layer (`0` Amd64 imports, `0` `@[extern]`/`unsafe`,
`<= std3`, `0` diff on `LeanQbe/Claims/*`) instantiating `LeanQbe.T.Native.RealizeRoCommon` to lift
`LinkedCertTablesRo` and `DirectCertGen` certificates onto `Arm64.Native.byteSemRo` and
`Arm64.Native.byteSemRoRel`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Native

open LeanQbe.T LeanQbe.T.Mix LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge

/-! ## 1. `PostPairOkTablesRo armTarget` & `TablesOk` on `arm64RoHostOfBuild` -/

public instance armPostPairOkTablesRo : PostPairOkTablesRo armTarget where
  label_mem := PostPairOk.label_mem (T := armTarget)
  lowerFn_tables_ro_correct := armPostPair_lowerFn_tables_ro_correct

public instance armPostPairOkGen : PostPairOkGen armTarget where
  label_mem := PostPairOk.label_mem (T := armTarget)
  lowerFn_gen_correct := armPostPair_lowerFn_gen_correct

public theorem arm64_tablesOk_of_roBuild (globals : List String) (code : _root_.Program)
    (ds : List RodataDef) (img : RoCodeImage) (ablob : Arm64RoBlob)
    (hbuild : assembleArm64RoCodeImage globals code ds = .ok (img, ablob))
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {tables : List CallTable} {k₀ : Nat}
    (hinf : (emitTables armTarget.toIsa tables).IsInfixAt code k₀) :
    armTarget.TablesOk (arm64RoHostOfBuild globals code ds img ablob hbuild baseAddr) tables := by
  cases tables with
  | nil => exact armTarget.TablesOk_nil _
  | cons t₀ ts =>
    obtain ⟨hprog, hlay, _, _, hload, _⟩ :=
      arm64RoHostOfBuild_loaded globals code ds img ablob hbuild baseAddr halign hfit
    refine arm64_tablesOk_of_v2Layout_flatMap hload.labels_unique hlay (k₀ := k₀) ?_
    have hpos : 0 < (emitTables armTarget.toIsa (t₀ :: ts)).length := by
      dsimp only [emitTables, List.flatMap_cons, armEmitTable]; exact Nat.zero_lt_succ _
    exact hprog ▸ isInfixAt_append_of_pos hpos hinf

/-! ## 2. Shared `RoHostBuildOk` Witness & Open/Closed `RealizationRo*` Builders -/

public theorem arm64_roHostBuildOk (exports : List Sym) (code : _root_.Program)
    (ds : List RodataDef) (img : RoCodeImage) (ablob : Arm64RoBlob)
    (hbuild : assembleArm64RoCodeImage exports code ds = .ok (img, ablob))
    (hnoLit : noLitAddrProgRo code = true) :
    RoHostBuildOk arm64Machine byteSemRo byteSemRoRel exports code img
      (arm64RoHostOfBuild exports code ds img ablob hbuild) := by
  obtain ⟨_, harch, _, _, _, _, hcr, hrt, hsz63, _, _, _, _, _, _, _, hnx⟩ :=
    assembleArm64RoCodeImage_spec exports code ds img ablob hbuild
  have hdo : isDataOnlyArmProg (arm64RoTailDirs ablob) = true :=
    roTailDirsAuxGen_dataOnly ablob.bytes ablob.codeEnd ablob.roEntries
  refine ⟨hnx, fun b ha hf => ?_, fun {_ _ _ _ _ nX} hb hsw hce hfn => ?_,
    fun {_ _ _ _ _ nX} hb hsw hce hfn => ?_⟩
  · obtain ⟨hprog, _, _, _, hload, hroOk⟩ :=
      arm64RoHostOfBuild_loaded exports code ds img ablob hbuild b ha hf
    exact ⟨⟨arm64RoTailDirs ablob, hprog⟩, hload.labels_unique, hroOk,
      arm64RoHostOfBuild_codeAddrOk exports code ds img ablob hbuild b ha hf⟩
  · refine arm64_spec_byteSemRo_of_fnSpecRo_noWrap (nX := nX) (tail := arm64RoTailDirs ablob)
      (hostOf := arm64RoHostOfBuild exports code ds img ablob hbuild)
      harch hcr hrt hsz63 hb hsw hnoLit hdo hce fun b ha hf => ?_
    obtain ⟨hp, hly, _, hc, hl, _⟩ :=
      arm64RoHostOfBuild_loaded exports code ds img ablob hbuild b ha hf
    exact ⟨hp, hly, hc, hl, hfn b ha hf⟩
  · refine spec_byteSemRoRel_of_fnSpecGen (nX := nX) (tail := arm64RoTailDirs ablob)
      (hostOf := arm64RoHostOfBuild exports code ds img ablob hbuild)
      harch hcr hrt hsz63 hb hsw hnoLit hdo hce fun b ha hf => ?_
    obtain ⟨hp, hly, _, hc, hl, _⟩ :=
      arm64RoHostOfBuild_loaded exports code ds img ablob hbuild b ha hf
    exact ⟨hp, hly, hc, hl, hfn b ha hf⟩

/-- **Open AArch64 SLRO `RealizationRo` builder** targeting `Arm64.Native.byteSemRo`. -/
@[expose] public def realizeRoOpen (U : QbeUnitRo) {tables : List CallTable}
    {ext₀ : List (SigEntry × Nat)} {nX maxBound : Nat}
    (cert : LinkedCertTablesRo armTarget U.mod tables ext₀ [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (code : _root_.Program) (k₀ : Nat) (hk₀ : k₀ ≤ code.length) (hinf : cert.code.IsInfixAt code k₀)
    (exports : List Sym) (img : RoCodeImage) (ablob : Arm64RoBlob)
    (hbuild : assembleArm64RoCodeImage exports code U.mod.rodata = .ok (img, ablob))
    (hroConf : RoImgConforms img U.mod) (_habi : abiClean code = true)
    (hnoLit : noLitAddrProgRo code = true)
    (hext_uniq : ExtUniqDisj U.mod.fns ext₀)
    (hext : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := arm64RoHostOfBuild exports code U.mod.rodata img ablob hbuild baseAddr
      ∀ p ∈ ext₀, armTarget.FnSpecRo h (img.roStateAt baseAddr) p.1.1
        (U.bodyEnv (img.roStateAt baseAddr) p.1.1 p.1.2.1 p.1.2.2) p.2 nX) :
    RealizationRo byteSemRo U where
  image := img
  exports := exports
  lift hfn hspec :=
    realizeRoOpen_lift (M := arm64Machine) rfl arm64LowInitOk U cert hmax code k₀ hk₀ hinf
      exports img (arm64RoHostOfBuild exports code U.mod.rodata img ablob hbuild)
      (arm64_roHostBuildOk exports code U.mod.rodata img ablob hbuild hnoLit) hroConf
      (fun b ha hf _ ht =>
        arm64_tablesOk_of_roBuild exports code U.mod.rodata img ablob hbuild b ha hf ht)
      hext_uniq hext hfn hspec

/-- **Closed AArch64 SLRO `RealizationRo` builder** (`ext₀ = []`) targeting `byteSemRo`. -/
@[expose] public def realizeRo (U : QbeUnitRo) {tables : List CallTable} {nX maxBound : Nat}
    (cert : LinkedCertTablesRo armTarget U.mod tables [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (exports : List Sym) (img : RoCodeImage) (ablob : Arm64RoBlob)
    (hbuild : assembleArm64RoCodeImage exports cert.code U.mod.rodata = .ok (img, ablob))
    (hroConf : RoImgConforms img U.mod) (habi : abiClean cert.code = true)
    (hnoLit : noLitAddrProgRo cert.code = true) :
    RealizationRo byteSemRo U :=
  realizeRoOpen U cert hmax cert.code 0 (Nat.zero_le _) ⟨[], List.append_nil _⟩ exports img ablob
    hbuild hroConf habi hnoLit ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (fun _ _ _ _ h => nomatch h)

/-- **Closed AArch64 stratified `RealizationRoAt byteSemRoRel` builder** for `DirectCertGen`. -/
@[expose] public def realizeGenStratified (M : Module) (Γ : RoState → Env)
    {ctx : CompileCtx} {nX maxBound : Nat}
    (cert : DirectCertGen armTarget ctx M [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (hindFit : ctx.indBudget + armTarget.frame.raBytes ≤ 2 ^ 64)
    (hndFns : (M.fns.map Fn.name).Nodup)
    (exports : List Sym) (img : RoCodeImage) (ablob : Arm64RoBlob)
    (hbuild : assembleArm64RoCodeImage exports cert.code M.rodata = .ok (img, ablob))
    (hroConf : RoImgConformsAt img M) (_habi : abiClean cert.code = true)
    (hnoLit : noLitAddrProgRo cert.code = true)
    (hfns : StratifiedFnsOk M Γ ctx.indBudget cert.bounds)
    (hfnBody : StratifiedBodyOk M Γ ctx.indBudget cert.bounds) :
    RealizationRoAt byteSemRoRel M Γ (stratifiedCodeSpec M Γ ctx.indBudget cert.bounds) where
  image := img
  exports := exports
  lift hfn hspec :=
    realizeGenStratified_lift (N := arm64Machine) rfl arm64LowInitOk M Γ cert hmax hindFit hndFns
      exports img (arm64RoHostOfBuild exports cert.code M.rodata img ablob hbuild)
      (arm64_roHostBuildOk exports cert.code M.rodata img ablob hbuild hnoLit) hroConf
      (fun b ha hf _ ht =>
        arm64_tablesOk_of_roBuild exports cert.code M.rodata img ablob hbuild b ha hf ht)
      hfns hfnBody hfn hspec

/-- **Closed AArch64 target-set-scoped stratified `RealizationRoAt byteSemRoRel` builder**. -/
@[expose] public def realizeGenStratifiedTargets (M : Module) (Γ : RoState → Env)
    (targets : List Sym) {ctx : CompileCtx} {nX maxBound : Nat}
    (cert : DirectCertGen armTarget ctx M [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (hindFit : ctx.indBudget + armTarget.frame.raBytes ≤ 2 ^ 64)
    (hndFns : (M.fns.map Fn.name).Nodup)
    (exports : List Sym) (img : RoCodeImage) (ablob : Arm64RoBlob)
    (hbuild : assembleArm64RoCodeImage exports cert.code M.rodata = .ok (img, ablob))
    (hroConf : RoImgConformsAt img M) (_habi : abiClean cert.code = true)
    (hnoLit : noLitAddrProgRo cert.code = true)
    (hfns : StratifiedFnsOk M Γ ctx.indBudget cert.bounds)
    (hfnBody : StratifiedBodyOkTargets M Γ targets ctx.indBudget cert.bounds) :
    RealizationRoAt byteSemRoRel M Γ
      (stratifiedCodeSpecTargets M Γ targets ctx.indBudget cert.bounds) where
  image := img
  exports := exports
  lift hfn hspec :=
    realizeGenStratifiedTargets_lift (N := arm64Machine) rfl arm64LowInitOk M Γ cert hmax hindFit
      hndFns exports img (arm64RoHostOfBuild exports cert.code M.rodata img ablob hbuild)
      (arm64_roHostBuildOk exports cert.code M.rodata img ablob hbuild hnoLit) hroConf
      (fun b ha hf _ ht =>
        arm64_tablesOk_of_roBuild exports cert.code M.rodata img ablob hbuild b ha hf ht)
      hfns targets hfnBody hfn hspec

end LeanQbe.T.Arm64.Native
