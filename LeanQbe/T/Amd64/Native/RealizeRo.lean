/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.RealizeRoCommon
public import LeanQbe.T.Amd64.Native.ByteSemRo
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.AsmV2.CodeImageBridge

/-!
# x86-64 SLRO `.rodata` + `CallTable` + Open-Extern Realization (`LeanQbe.T.Amd64.Native.RealizeRo`)

Strictly arch-isolated x86-64 realization layer (`0` Arm64 imports, `0` `@[extern]`/`unsafe`,
`<= std3`, `0` diff on `LeanQbe/Claims/*`) instantiating `LeanQbe.T.Native.RealizeRoCommon` to lift
`LinkedCertTablesRo` and `DirectCertGen` certificates onto `Amd64.Native.byteSemRo` and
`Amd64.Native.byteSemRoRel`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Mix LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge

/-! ## 1. `PostPairOkTablesRo x64Target` & `TablesOk` on `x64RoHostOfBuild` -/

public instance x64PostPairOkTablesRo : PostPairOkTablesRo x64Target where
  label_mem := PostPairOk.label_mem (T := x64Target)
  lowerFn_tables_ro_correct := x64_postPair_lowerFn_tables_ro_correct

public instance x64PostPairOkGen : PostPairOkGen x64Target where
  label_mem := PostPairOk.label_mem (T := x64Target)
  lowerFn_gen_correct := x64_postPair_lowerFn_gen_correct

public theorem x64_tablesOk_of_roBuild (globals : List String) (code : _root_.Program)
    (ds : List RodataDef) (img : RoCodeImage)
    (hbuild : assembleX64RoCodeImage {} globals code ds = .ok img)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {tables : List CallTable} {k₀ : Nat}
    (hinf : (emitTables x64Target.toIsa tables).IsInfixAt code k₀)
    (hne : ∀ tbl ∈ tables, ∀ f ∈ tbl.targets, f.isEmpty = false) :
    x64Target.TablesOk (x64RoHostOfBuild {} globals code ds img hbuild baseAddr) tables := by
  let hsp := assembleX64RoCodeImage_spec {} globals code ds img hbuild
  rcases hsp.choose_spec.choose_spec with ⟨_, ha, htxtEq, _, _, _, _, _, _, _, _⟩
  obtain ⟨hprog, hlay, hloadFull⟩ :=
    x64V2HostOfBuild_loaded {} (globals ++ img.roEntries.map (·.1)) (code ++ hsp.choose)
      hsp.choose_spec.choose ha baseAddr (by rw [htxtEq]; exact hfit)
  exact x64_tablesOk_of_pinned_v2Layout hprog hlay hloadFull.labels_unique
    (fun _ _ _ _ => rfl) fun tbl htbl =>
      ⟨hne tbl htbl, emitTable_infix_append_of_emitTables (I := x64Target.toIsa)
        (fun _ => Nat.zero_lt_succ _) hinf tbl htbl⟩

/-! ## 2. Shared `RoHostBuildOk` Witness & Open/Closed `RealizationRo*` Builders -/

public theorem x64_roHostBuildOk (rc : RelaxChoices) (exports : List Sym)
    (code : _root_.Program) (ds : List RodataDef) (img : RoCodeImage)
    (hbuild : assembleX64RoCodeImage rc exports code ds = .ok img)
    (hnoRel : noBareRelLabelProg code = true) :
    RoHostBuildOk x64Machine byteSemRo byteSemRoRel exports code img
      (x64RoHostOfBuild rc exports code ds img hbuild) := by
  have hsp := assembleX64RoCodeImage_spec rc exports code ds img hbuild
  rcases hsp.choose_spec.choose_spec with ⟨hdo, _, _, harch, hcr, hrt, hsz63, _, _, _, hnx⟩
  refine ⟨hnx, fun b _ hf => ?_, fun {_ _ _ _ _ nX} hb hsw hce hfn => ?_,
    fun {_ _ _ _ _ nX} hb hsw hce hfn => ?_⟩
  · obtain ⟨hprog, _, _, hload, hroOk⟩ :=
      x64RoHostOfBuild_loaded rc exports code ds img hbuild b hf
    exact ⟨⟨hsp.choose, hprog⟩, hload.labels_unique, hroOk,
      x64RoHostOfBuild_codeAddrOk rc exports code ds img hbuild b hf⟩
  · refine x64_spec_byteSemRo_of_fnSpecRo_noWrap (nX := nX) (roDirs := hsp.choose)
      (hostOf := x64RoHostOfBuild rc exports code ds img hbuild)
      harch hcr hrt hsz63 hb hsw hnoRel hdo hce fun b ha hf => ?_
    obtain ⟨hp, _, hc, hl, _⟩ := x64RoHostOfBuild_loaded rc exports code ds img hbuild b hf
    exact ⟨hp, hc, hl, hfn b ha hf⟩
  · refine spec_byteSemRoRel_of_fnSpecGen (nX := nX) (roDirs := hsp.choose)
      (hostOf := x64RoHostOfBuild rc exports code ds img hbuild)
      harch hcr hrt hsz63 hb hsw hnoRel hdo hce fun b ha hf => ?_
    obtain ⟨hp, _, hc, hl, _⟩ := x64RoHostOfBuild_loaded rc exports code ds img hbuild b hf
    exact ⟨hp, hc, hl, hfn b ha hf⟩

/-- **Open x86-64 SLRO `RealizationRo` builder** targeting `Amd64.Native.byteSemRo`. -/
@[expose] public def realizeRoOpen (U : QbeUnitRo) {tables : List CallTable}
    {ext₀ : List (SigEntry × Nat)} {nX maxBound : Nat}
    (cert : LinkedCertTablesRo x64Target U.mod tables ext₀ [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (code : _root_.Program) (k₀ : Nat) (hk₀ : k₀ ≤ code.length) (hinf : cert.code.IsInfixAt code k₀)
    (exports : List Sym) (img : RoCodeImage)
    (hbuild : assembleX64RoCodeImage {} exports code U.mod.rodata = .ok img)
    (hroConf : RoImgConforms img U.mod) (_habi : abiClean code = true)
    (hnoRel : noBareRelLabelProg code = true)
    (htblNe : ∀ tbl ∈ tables, ∀ f ∈ tbl.targets, f.isEmpty = false)
    (hext_uniq : ExtUniqDisj U.mod.fns ext₀)
    (hext : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := x64RoHostOfBuild {} exports code U.mod.rodata img hbuild baseAddr
      ∀ p ∈ ext₀, x64Target.FnSpecRo h (img.roStateAt baseAddr) p.1.1
        (U.bodyEnv (img.roStateAt baseAddr) p.1.1 p.1.2.1 p.1.2.2) p.2 nX) :
    RealizationRo byteSemRo U where
  image := img
  exports := exports
  lift hfn hspec :=
    realizeRoOpen_lift (M := x64Machine) rfl x64LowInitOk U cert hmax code k₀ hk₀ hinf exports img
      (x64RoHostOfBuild {} exports code U.mod.rodata img hbuild)
      (x64_roHostBuildOk {} exports code U.mod.rodata img hbuild hnoRel) hroConf
      (fun b _ hf _ ht =>
        x64_tablesOk_of_roBuild exports code U.mod.rodata img hbuild b hf ht htblNe)
      hext_uniq hext hfn hspec

/-- **Closed x86-64 SLRO `RealizationRo` builder** (`ext₀ = []`) targeting `byteSemRo`. -/
@[expose] public def realizeRo (U : QbeUnitRo) {tables : List CallTable} {nX maxBound : Nat}
    (cert : LinkedCertTablesRo x64Target U.mod tables [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack) (exports : List Sym) (img : RoCodeImage)
    (hbuild : assembleX64RoCodeImage {} exports cert.code U.mod.rodata = .ok img)
    (hroConf : RoImgConforms img U.mod) (habi : abiClean cert.code = true)
    (hnoRel : noBareRelLabelProg cert.code = true)
    (htblNe : ∀ tbl ∈ tables, ∀ f ∈ tbl.targets, f.isEmpty = false) :
    RealizationRo byteSemRo U :=
  realizeRoOpen U cert hmax cert.code 0 (Nat.zero_le _) ⟨[], List.append_nil _⟩ exports img
    hbuild hroConf habi hnoRel htblNe ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (fun _ _ _ _ h => nomatch h)

/-- **Closed x86-64 stratified `RealizationRoAt byteSemRoRel` builder** for `DirectCertGen`. -/
@[expose] public def realizeGenStratified (M : Module) (Γ : RoState → Env)
    {ctx : CompileCtx} {nX maxBound : Nat}
    (cert : DirectCertGen x64Target ctx M [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (hindFit : ctx.indBudget + x64Target.frame.raBytes ≤ 2 ^ 64)
    (hndFns : (M.fns.map Fn.name).Nodup) (exports : List Sym) (img : RoCodeImage)
    (hbuild : assembleX64RoCodeImage {} exports cert.code M.rodata = .ok img)
    (hroConf : RoImgConformsAt img M) (_habi : abiClean cert.code = true)
    (hnoRel : noBareRelLabelProg cert.code = true)
    (htblNe : ∀ tbl ∈ ctx.tables, ∀ f ∈ tbl.targets, f.isEmpty = false)
    (hfns : StratifiedFnsOk M Γ ctx.indBudget cert.bounds)
    (hfnBody : StratifiedBodyOk M Γ ctx.indBudget cert.bounds) :
    RealizationRoAt byteSemRoRel M Γ (stratifiedCodeSpec M Γ ctx.indBudget cert.bounds) where
  image := img
  exports := exports
  lift hfn hspec :=
    realizeGenStratified_lift (N := x64Machine) rfl x64LowInitOk M Γ cert hmax hindFit hndFns
      exports img (x64RoHostOfBuild {} exports cert.code M.rodata img hbuild)
      (x64_roHostBuildOk {} exports cert.code M.rodata img hbuild hnoRel) hroConf
      (fun b _ hf _ ht =>
        x64_tablesOk_of_roBuild exports cert.code M.rodata img hbuild b hf ht htblNe)
      hfns hfnBody hfn hspec

/-- **Closed x86-64 target-set-scoped stratified `RealizationRoAt byteSemRoRel` builder**. -/
@[expose] public def realizeGenStratifiedTargets (M : Module) (Γ : RoState → Env)
    (targets : List Sym) {ctx : CompileCtx} {nX maxBound : Nat}
    (cert : DirectCertGen x64Target ctx M [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (hindFit : ctx.indBudget + x64Target.frame.raBytes ≤ 2 ^ 64)
    (hndFns : (M.fns.map Fn.name).Nodup) (exports : List Sym) (img : RoCodeImage)
    (hbuild : assembleX64RoCodeImage {} exports cert.code M.rodata = .ok img)
    (hroConf : RoImgConformsAt img M) (_habi : abiClean cert.code = true)
    (hnoRel : noBareRelLabelProg cert.code = true)
    (htblNe : ∀ tbl ∈ ctx.tables, ∀ f ∈ tbl.targets, f.isEmpty = false)
    (hfns : StratifiedFnsOk M Γ ctx.indBudget cert.bounds)
    (hfnBody : StratifiedBodyOkTargets M Γ targets ctx.indBudget cert.bounds) :
    RealizationRoAt byteSemRoRel M Γ
      (stratifiedCodeSpecTargets M Γ targets ctx.indBudget cert.bounds) where
  image := img
  exports := exports
  lift hfn hspec :=
    realizeGenStratifiedTargets_lift (N := x64Machine) rfl x64LowInitOk M Γ cert hmax hindFit
      hndFns exports img (x64RoHostOfBuild {} exports cert.code M.rodata img hbuild)
      (x64_roHostBuildOk {} exports cert.code M.rodata img hbuild hnoRel) hroConf
      (fun b _ hf _ ht =>
        x64_tablesOk_of_roBuild exports cert.code M.rodata img hbuild b hf ht htblNe)
      hfns targets hfnBody hfn hspec

end LeanQbe.T.Amd64.Native
