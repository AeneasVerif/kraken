/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Mix.RoLink
public import LeanQbe.T.MainCertGen
public import LeanQbe.T.Native.RoPortable
public import LeanQbe.T.Arm64.Native.ByteSemRo
public import LeanQbe.T.Arm64.Native.AbiClean
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Arm64.AsmV2.CodeImageBridge
import LeanQbe.T.Logic.MemLemmas

/-!
# AArch64 SLRO `.rodata` + `CallTable` + Open-Extern Realization (`Arm64.Native.RealizeRo`)

Strictly arch-isolated AArch64 realization layer (`0` Amd64 imports, `0` `@[extern]`/`unsafe`,
`<= std3`, `0` diff on `LeanQbe/Claims/*`) lifting `LinkedCertTablesRo` certificates (with
non-empty `.rodata`, `.callTable` trampolines, `.stackalloc`, and open external callees `ext₀`)
onto the closed host-free NX byte-fetching semantics `Arm64.Native.byteSemRo : RoNativeSem`:

* `armPostPairOkTablesRo`: `PostPairOkTablesRo armTarget` instance from
  `armPostPair_lowerFn_tables_ro_correct`.
* `arm64_tablesOk_of_roBuild`: discharges `armTarget.TablesOk` on `arm64RoHostOfBuild` hosts.
* `realizeRoOpen`: open SLRO realization allowing `ext₀` external native callees embedded in `code`
  alongside `cert.code`.
* `realizeRo`: closed (`ext₀ = []`) SLRO realization from `LinkedCertTablesRo` +
  `assembleArm64RoCodeImage` onto `Arm64.Native.byteSemRo`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Native

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Mix LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge

/-! ## 1. `PostPairOkTablesRo armTarget` & `TablesOk` on `arm64RoHostOfBuild` -/

/-- `armTarget` satisfies `PostPairOkTablesRo` via `armPostPair_lowerFn_tables_ro_correct`. -/
public instance armPostPairOkTablesRo : PostPairOkTablesRo armTarget where
  label_mem := PostPairOk.label_mem (T := armTarget)
  lowerFn_tables_ro_correct := armPostPair_lowerFn_tables_ro_correct

/-- `armTarget` satisfies unified `PostPairOkGen` via `armPostPair_lowerFn_gen_correct`. -/
public instance armPostPairOkGen : PostPairOkGen armTarget where
  label_mem := PostPairOk.label_mem (T := armTarget)
  lowerFn_gen_correct := armPostPair_lowerFn_gen_correct

/-- Discharge `armTarget.TablesOk` on any `arm64RoHostOfBuild` host when `emitTables` is an infix
of `code`. -/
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
    rcases hinf with ⟨rest, hrest⟩
    refine ⟨rest ++ arm64RoTailDirs ablob, ?_⟩
    have hle : k₀ ≤ code.length := by
      have hlen := congrArg List.length hrest
      dsimp only [emitTables] at hlen
      simp only [List.flatMap_cons, List.length_append, List.length_drop,
        armEmitTable, List.length_cons] at hlen
      omega
    dsimp only [emitTables] at hrest
    rw [hprog, List.drop_append_of_le_length hle, ← hrest, List.append_assoc]

/-! ## 2. Host-Free `byteSemRo` Spec Lifting with `ArenaNoWrap` -/

/-- Lift per-base `armTarget.FnSpecRo` (with `ArenaNoWrap` threaded from `ConformingCall`) onto
the host-free NX `Arm64.Native.byteSemRo` specification. -/
public theorem arm64_spec_byteSemRo_of_fnSpecRo_noWrap
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    {bound nX : Nat} {code tail : _root_.Program}
    {hostOf : Int64 → _root_.Host}
    (harch : img.arch = .aarch64)
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hbound : bound ≤ maxNativeStack)
    (hscr : abi.scratchWellFormed = true)
    (hno : noLitAddrProgRo code = true)
    (hdata : isDataOnlyArmProg tail = true)
    (hconfEx : Arm64HostConfExRo img entry abi domOk maxNativeStack)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      h.prog = code ++ tail ∧
      h.layout.toSpec = mkArm64V2Layout baseAddr ∧
      Kraken.Executable.sizeBefore (@Host.exe h) code.length = img.codeSize ∧
      Arm64V2RoCodeLoaded img baseAddr h ∧
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        armTarget.FnSpecRo h (img.roStateAt baseAddr) entry spec bound nX ∧
        (∀ ins, domOk ins = true → ∀ inBufs scrBufs,
          ArenaMatchesInputs inBufs ins →
          ArenaMatchesScratch scrBufs abi.scratch →
          ArenaNoWrap inBufs →
          ArenaNoWrap scrBufs →
          ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
            (img.roMemAt baseAddr).inter m = ∅ →
            spec (nativeArgs inBufs scrBufs abi.args.toList) m
              (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs abi.outs outs ∧
                Q ins ⟨rets.1, outs⟩)
              (fun _ _ _ _ => False))) :
    img.Spec byteSemRo domOk entry abi Q := by
  refine ⟨harch, ⟨hcr, hrt, hsz63, bound, hbound, by unfold maxNativeStack; decide, hconfEx, ?_⟩⟩
  intro baseAddr hfit off hent _hoff ins hdom inBufs scrBufs s ra R ⟨halign, hconf⟩
  obtain ⟨hprog, hlay, hcodeEnd, hload, spec, hfn, hcallSpec⟩ := hspecFn baseAddr halign hfit
  obtain ⟨m, harena, hmEq0⟩ := BenchmarkCertKit.sep_extract_eq hconf.mem_sep
  have hmemEq : (arm64Machine.abi.T.mach.mem s =⋆
      Eq m ⋆ arm64Machine.abi.T.Entry (arm64Machine.abi.T.mach.getGpr s arm64Machine.abi.T.frame.sp)
        (arm64Machine.toAddr ra) bound ⋆ (Eq (img.roMemAt baseAddr) ⋆ R)) :=
    sep_mono_mid (fun _ he => arm64Machine.abi.entry_of_entryFrame he) hmEq0
  have hdisjRoM : (img.roMemAt baseAddr).inter m = ∅ := by
    have hrot : ((Eq (img.roMemAt baseAddr) ⋆ Eq m) ⋆
        (arm64Machine.abi.T.Entry (arm64Machine.abi.T.mach.getGpr s arm64Machine.abi.T.frame.sp)
          (arm64Machine.toAddr ra) bound ⋆ R)) (arm64Machine.abi.T.mach.mem s) :=
      sep_cast hmemEq (by ac_rfl)
    obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hrot
    obtain ⟨_, _, _, hdisj, rfl, rfl⟩ := sep_iff.mp hm1
    exact hdisj
  have ⟨hraReg, hspEntry⟩ := arm64Machine.abi.raReg_spEntry_of_stackPre hconf.stack_pre
  have hspSpec := hcallSpec ins hdom inBufs scrBufs hconf.matches_inputs hconf.matches_scratch
    hconf.no_wrap_in hconf.no_wrap_scr m harena hdisjRoM
  have hevHost := hfn (nativeArgs inBufs scrBufs abi.args.toList) m _ _ hspSpec s
    (arm64Machine.toAddr ra) R (hconf.argsIn_nativeArgs hscr) hraReg hspEntry hmemEq
  have hlbl := (hload.entry_label_eq hent).1
  have hevHost' : Eventually (step1 (@Host.exe (hostOf baseAddr)))
      (ReturnPost arm64Machine s ra bound (Eq (img.roMemAt baseAddr) ⋆ R) scrBufs abi.outs (Q ins))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
    change Eventually (armTarget.mach.step (hostOf baseAddr)) _
      (armTarget.mach.mkState s (arm64Machine.toAddr (baseAddr + Int64.ofNat off)))
    rw [← hlbl]
    refine eventually_weaken _ _ _ _ (fun st hst => ?_) hevHost
    rcases hst with ⟨hpc, ⟨rv, ⟨⟩⟩, m', ⟨outs, houts, hq⟩, hretsIn, hrest, hmemOut⟩ |
      ⟨_, _, _, _, hfalse, _⟩
    · have hrc := arm64Machine.abi.retGpr_eq_of_retsIn hretsIn
      have houtsBig : ArenaReadsOuts (arm64Machine.abi.T.mach.mem (arm64Machine.abi.T.mach.data st))
          scrBufs abi.outs outs :=
        houts.mono_sep (sep_cast hmemOut
          (sep_assoc (Eq m')
            (arm64Machine.abi.T.Exit (arm64Machine.abi.T.mach.getGpr s arm64Machine.abi.T.frame.sp)
              bound)
            (Eq (img.roStateAt baseAddr).mem ⋆ R)))
      exact ⟨hpc, arm64Machine.abi.calleeSavedOk_of_restored hrest,
        arm64Machine.abi.spRestored_of_restored hrest, ⟨outs, houtsBig, hrc ▸ hq⟩,
        m', sep_mono_mid (fun _ hex => arm64Machine.abi.exitFrame_of_exit hex) hmemOut⟩
    · exact False.elim hfalse
  exact eventually_byteStep1Ro_of_host hprog hlay hcodeEnd (Nat.le_trans hcr hrt) hsz63 halign
    hload hno hdata hconf.ra_outside (fun _ hr => hr.1) hevHost'

/-! ## 3. Open & Closed AArch64 `RealizationRo byteSemRo U` Builders -/

/-- **Open AArch64 SLRO `RealizationRo` builder** targeting `Arm64.Native.byteSemRo`:
lifts a `LinkedCertTablesRo` (supporting `.rodata`, `.callTable`, `.stackalloc`, and non-empty
external native callees `ext₀` embedded in `code` alongside `cert.code`) to a host-free NX
`RealizationRo byteSemRo U`. -/
@[expose] public def realizeRoOpen (U : QbeUnitRo) {tables : List CallTable}
    {ext₀ : List (SigEntry × Nat)} {nX maxBound : Nat}
    (cert : LinkedCertTablesRo armTarget U.mod tables ext₀ [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (code : _root_.Program) (k₀ : Nat) (hk₀ : k₀ ≤ code.length)
    (hinf : cert.code.IsInfixAt code k₀)
    (exports : List Sym) (img : RoCodeImage) (ablob : Arm64RoBlob)
    (hbuild : assembleArm64RoCodeImage exports code U.mod.rodata = .ok (img, ablob))
    (hroConf : RoImgConforms img U.mod)
    (_habi : abiClean code = true)
    (hnoLit : noLitAddrProgRo code = true)
    (hext_uniq : (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ ext₀, p.1.1 ∉ U.mod.fns.map Fn.name))
    (hext : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := arm64RoHostOfBuild exports code U.mod.rodata img ablob hbuild baseAddr
      ∀ p ∈ ext₀,
        armTarget.FnSpecRo h (img.roStateAt baseAddr) p.1.1
          (U.bodyEnv (img.roStateAt baseAddr) p.1.1 p.1.2.1 p.1.2.2) p.2 nX) :
    RealizationRo byteSemRo U where
  image := img
  exports := exports
  lift := by
    intro fn abi dom post hfn hspec
    obtain ⟨_, harch, _, _, _, _, hcr, hrt, hsz63, _, _, _, _, _, _, _, hnx⟩ :=
      assembleArm64RoCodeImage_spec exports code U.mod.rodata img ablob hbuild
    have hok := RoImageOk.of_nxValid hnx
    have hentEx := hok.entry_ok fn hfn
    have hconfBase := arm64_conformingCallRo_of_dom (abi := abi) (maxBytes := maxNativeArenaBytes)
      hcr hrt hsz63 hentEx (Nat.le_refl _)
    have hconfEx : Arm64HostConfExRo img fn abi dom maxNativeStack :=
      fun ins hdom => hconfBase ins (hspec.arenaDom_of_dom hdom)
    have hdo : isDataOnlyArmProg (arm64RoTailDirs ablob) = true := by
      have hloaded0 := arm64RoHostOfBuild_loaded exports code U.mod.rodata img ablob hbuild 0
        (by decide) (by change 0 + img.text.size < 2 ^ 64; omega)
      exact hloaded0.2.2.1
    have hspec0 := hspec
    obtain ⟨body, hmemFn, hsw, _, _⟩ := hspec
    refine arm64_spec_byteSemRo_of_fnSpecRo_noWrap
      (bound := cert.bound fn) (nX := nX) (code := code) (tail := arm64RoTailDirs ablob)
      (hostOf := arm64RoHostOfBuild exports code U.mod.rodata img ablob hbuild)
      harch hcr hrt hsz63 (Nat.le_trans (cert.bound_le_max fn) hmax) hsw hnoLit hdo hconfEx ?_
    intro baseAddr halign hfit
    obtain ⟨hprog, hlay, _, hcodeEnd, hload, hroOk⟩ :=
      arm64RoHostOfBuild_loaded exports code U.mod.rodata img ablob hbuild baseAddr halign hfit
    let h := arm64RoHostOfBuild exports code U.mod.rodata img ablob hbuild baseAddr
    have hinfHost : cert.code.IsInfixAt h.prog k₀ := by
      rcases hinf with ⟨rest, hrest⟩
      refine ⟨rest ++ arm64RoTailDirs ablob, ?_⟩
      rw [hprog, List.drop_append_of_le_length hk₀, ← hrest, List.append_assoc]
    have htablesOk : armTarget.TablesOk h tables :=
      arm64_tablesOk_of_roBuild exports code U.mod.rodata img ablob hbuild baseAddr halign hfit
        (cert.tables_infix hinf)
    have hconfRo : RoState.Conforms U.mod (img.roStateAt baseAddr) := hroConf baseAddr halign hfit
    have hfnSpec := (cert.fnSpecRo_of_moduleOkRo h (img.roStateAt baseAddr) U.bodyEnv
      U.bodyEnv_ok hconfRo k₀ hinfHost hload.labels_unique
      (hext baseAddr halign hfit) hext_uniq (fun _ hx => nomatch hx) htablesOk hroOk hmemFn).2
    refine ⟨hprog, hlay, hcodeEnd, hload,
      U.bodyEnv (img.roStateAt baseAddr) fn (nativeSig abi.args.toList) [i64], hfnSpec, ?_⟩
    intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj
    exact hspec0.to_bodyEnv hconfRo hdom hin hscr hnwi hnws hm hdisj

/-- **Closed AArch64 SLRO `RealizationRo` builder** (`ext₀ = []`) targeting
`Arm64.Native.byteSemRo` for any `.rodata` + `.callTable` + `.stackalloc` module. -/
@[expose] public def realizeRo (U : QbeUnitRo) {tables : List CallTable} {nX maxBound : Nat}
    (cert : LinkedCertTablesRo armTarget U.mod tables [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (exports : List Sym) (img : RoCodeImage) (ablob : Arm64RoBlob)
    (hbuild : assembleArm64RoCodeImage exports cert.code U.mod.rodata = .ok (img, ablob))
    (hroConf : RoImgConforms img U.mod)
    (habi : abiClean cert.code = true)
    (hnoLit : noLitAddrProgRo cert.code = true) :
    RealizationRo byteSemRo U :=
  realizeRoOpen U cert hmax cert.code 0 (Nat.zero_le _) ⟨[], List.append_nil _⟩ exports img ablob
    hbuild hroConf habi hnoLit ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (fun _ _ _ _ h => nomatch h)

/-! ## 4. Unified `DirectCertGen` AArch64 Relocated `.data.rel.ro` + `fnAddr` + `callInd` Builder -/

/-- **Closed AArch64 stratified `RealizationRoAt byteSemRoRel` builder** for a single-pass
`DirectCertGen` module with `.rodata`/`.data.rel.ro` vtables, `fnAddr`, and `callInd`. -/
@[expose] public def realizeGenStratified (M : Module) (Γ : RoState → Env)
    {ctx : CompileCtx} {nX maxBound : Nat}
    (cert : DirectCertGen armTarget ctx M [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (hindFit : ctx.indBudget + armTarget.frame.raBytes ≤ 2 ^ 64)
    (hndFns : (M.fns.map Fn.name).Nodup)
    (exports : List Sym) (img : RoCodeImage) (ablob : Arm64RoBlob)
    (hbuild : assembleArm64RoCodeImage exports cert.code M.rodata = .ok (img, ablob))
    (hroConf : RoImgConformsAt img M)
    (_habi : abiClean cert.code = true)
    (hnoLit : noLitAddrProgRo cert.code = true)
    (hfns : ∀ (ro : RoState), RoConformsAt M ro →
      ∀ pre f post, M.fns = pre ++ f :: post →
        f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro)
            (codeSpecOfBounds ro (Γ ro) ctx.indBudget
              (pre.zipWith (fun g b => (g.sig, b))
                (cert.bounds.take pre.length |>.map Prod.snd)).reverse
              (fun _ _ _ _ _ _ _ => False))
            f.body xs m P E)
    (hfnBody : ∀ {fn : Sym} {as : List Ty} {body : Func as [i64]},
      (⟨fn, as, [i64], body⟩ : Fn) ∈ M.fns →
      ∀ (ro : RoState), RoConformsAt M ro →
        ∀ xs m Q,
          Func.wpRoInd ro (Γ ro)
            (codeSpecOfBounds ro (Γ ro) ctx.indBudget
              (M.fns.zipWith (fun g b => (g.sig, b)) (cert.bounds.map Prod.snd)).reverse
              (fun _ _ _ _ _ _ _ => False))
            body xs m Q (fun _ _ _ _ => False) →
          Γ ro fn as [i64] xs m Q (fun _ _ _ _ => False)) :
    RealizationRoAt byteSemRoRel M Γ (fun ro =>
      codeSpecOfBounds ro (Γ ro) ctx.indBudget
        (M.fns.zipWith (fun g b => (g.sig, b)) (cert.bounds.map Prod.snd)).reverse
        (fun _ _ _ _ _ _ _ => False)) where
  image := img
  exports := exports
  lift := by
    intro fn abi dom post hfn hspec
    obtain ⟨_, harch, _, _, _, _, hcr, hrt, hsz63, _, _, _, _, _, _, _, hnx⟩ :=
      assembleArm64RoCodeImage_spec exports cert.code M.rodata img ablob hbuild
    have hok := RoImageOk.of_nxValid hnx
    have hentEx := hok.entry_ok fn hfn
    have hconfBase := arm64_conformingCallRoRel_of_dom (extAddr := fun _ => none) (abi := abi)
      (maxBytes := maxNativeArenaBytes) hcr hrt hsz63 hentEx (Nat.le_refl _)
    have hconfEx : HostConfExRoRel arm64Machine img (fun _ => none) fn abi dom maxNativeStack :=
      fun ins hdom => hconfBase ins (hspec.arenaDom_of_dom hdom)
    have hdo : isDataOnlyArmProg (arm64RoTailDirs ablob) = true := by
      have hloaded0 := arm64RoHostOfBuild_loaded exports cert.code M.rodata img ablob hbuild 0
        (by decide) (by change 0 + img.text.size < 2 ^ 64; omega)
      exact hloaded0.2.2.1
    obtain ⟨body, hmemFn, hsw, _, hbodySpec⟩ := hspec
    refine spec_byteSemRoRel_of_fnSpecGen
      (bound := cert.bound fn) (nX := nX) (code := cert.code) (tail := arm64RoTailDirs ablob)
      (hostOf := arm64RoHostOfBuild exports cert.code M.rodata img ablob hbuild)
      harch hcr hrt hsz63 (Nat.le_trans (cert.bound_le_max fn) hmax) hsw hnoLit hdo hconfEx ?_
    intro baseAddr halign hfit
    obtain ⟨hprog, hlay, _, hcodeEnd, hload, hroOk⟩ :=
      arm64RoHostOfBuild_loaded exports cert.code M.rodata img ablob hbuild baseAddr halign hfit
    let h := arm64RoHostOfBuild exports cert.code M.rodata img ablob hbuild baseAddr
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    have hcaOk : armTarget.CodeAddrOk h ro :=
      arm64RoHostOfBuild_codeAddrOk exports cert.code M.rodata img ablob hbuild baseAddr halign hfit
    have hinfHost : cert.code.IsInfixAt h.prog 0 :=
      ⟨arm64RoTailDirs ablob, by simpa using hprog.symm⟩
    have htablesOk : armTarget.TablesOk h ctx.tables :=
      arm64_tablesOk_of_roBuild exports cert.code M.rodata img ablob hbuild baseAddr halign hfit
        (cert.tables_infix (k₀ := 0) ⟨[], List.append_nil _⟩)
    have hconfRo : RoConformsAt M ro := hroConf baseAddr halign hfit
    have hfnSpec := (cert.fnSpecGen_of_stratified (ro := ro) (Γ := Γ ro)
      (Ψ_ext := fun _ _ _ _ _ _ _ => False) hindFit hinfHost hload.labels_unique hndFns
      (fun _ hx => nomatch hx) htablesOk hroOk hcaOk
      (fun _ _ _ _ _ _ _ hf => False.elim hf)
      (fun pre f post hsp => by
        simpa [List.append_nil] using hfns ro hconfRo pre f post hsp)
      (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hmemFn).2
    refine ⟨hprog, hlay, hcodeEnd, hload, Γ ro fn (nativeSig abi.args.toList) [i64], hfnSpec, ?_⟩
    intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj
    exact hfnBody hmemFn ro hconfRo _ m _
      (hbodySpec ro hconfRo ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj)

end LeanQbe.T.Arm64.Native
